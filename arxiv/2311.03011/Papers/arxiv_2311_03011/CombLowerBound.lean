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

public import Papers.arxiv_2311_03011.LatticeCycles
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comb Lower Bound Construction for Full Grid Lattice Polygons

Formalizes the Section 2.1 "comb" polygon construction $L_n$ on $\mathcal{A}_n$ for parameters
$1 \le m$ and $2m < n$, proves its validity as an `IsGridPolygon n`, evaluates its squared
edge-length sum `combFormula n m`, and derives the asymptotic lower bound
$\liminf_{n \to \infty} a(n) / n^4 \ge 8 / 27$ together with the refined $O(n^2)$ expansion at
$m = \lfloor n / 3 \rfloor$.

## Main declarations

* `Papers.arxiv_2311_03011.combVertices`, `combPolygon`, `combFormula`: vertex list, embedded
  `Polygon`, and exact squared edge-length sum $s(L_n)$.
* `Papers.arxiv_2311_03011.isGridPolygon_combPolygon`: proof that `combPolygon` is simple on
  $\mathcal{A}_n$.
* `Papers.arxiv_2311_03011.cycleSqSum_combVertices`, `combFormula_le_seqA`: exact formula and
  lower bound on `seqA n`.
* `Papers.arxiv_2311_03011.theta_mul_one_sub_sq_le`, `liminf_seqA_div_pow_four_ge`, and
  `combFormula_one_third_refined`: maximization of $\theta(1-\theta)^2$ at $1/3$,
  $\liminf_{n \to \infty} a(n)/n^4 \ge 8/27$, and refined $O(n^2)$ asymptotic.

## Source correspondence

* `full-grid.tex` Section 2.1 (`\subsection{Lower bound}`,
  lines 222–246, Eq. (2) `\label{pirmun}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### Explicit comb vertex list and exact squared-length formula -/

/-- One zigzag strip between rows `y` and `y - 1` of width `m`. -/
def stripZigzag (n m y : ℕ) : List (ℤ × ℤ) :=
  (List.range m).flatMap fun j : ℕ ↦
    [((m : ℤ) - j, (y : ℤ)), (((n - 1 - j : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))]

lemma stripZigzag_def (n m y : ℕ) :
    stripZigzag n m y = (List.range m).flatMap fun j : ℕ ↦
      [((m : ℤ) - j, (y : ℤ)), (((n - 1 - j : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))] := by rfl

/-- Horizontal return along row `y - 1` from `(n - m - 1, y - 1)` down to `(m + 1, y - 1)`. -/
def stripReturn (n m y : ℕ) : List (ℤ × ℤ) :=
  (List.range (n - 2 * m - 1)).map fun j : ℕ ↦
    (((n - m - 1 - j : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))

lemma stripReturn_def (n m y : ℕ) :
    stripReturn n m y = (List.range (n - 2 * m - 1)).map fun j : ℕ ↦
      (((n - m - 1 - j : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)) := by rfl

/-- Concatenation of all zigzag strips from `y = n` down to `y = 3`. -/
def combStrips (n m : ℕ) : List (ℤ × ℤ) :=
  (List.range (n - 2)).flatMap fun i : ℕ ↦
    let y := n - i
    if 3 < y then stripZigzag n m y ++ stripReturn n m y else stripZigzag n m y

lemma combStrips_def (n m : ℕ) :
    combStrips n m = (List.range (n - 2)).flatMap fun i : ℕ ↦
      let y := n - i
      if 3 < y then stripZigzag n m y ++ stripReturn n m y else stripZigzag n m y := by rfl

/-- Bottom-left horizontal segment on row `y = 2` from `(n - m - 1, 2)` down to `(1, 2)`. -/
def combBottomLeft (n m : ℕ) : List (ℤ × ℤ) :=
  (List.range (n - m - 1)).map fun j : ℕ ↦ (((n - m - 1 - j : ℕ) : ℤ), 2)

lemma combBottomLeft_def (n m : ℕ) :
    combBottomLeft n m =
      (List.range (n - m - 1)).map fun j : ℕ ↦ (((n - m - 1 - j : ℕ) : ℤ), 2) := by rfl

/-- Bottom horizontal row `y = 1` from `(1, 1)` to `(n, 1)`. -/
def combBottom (n : ℕ) : List (ℤ × ℤ) :=
  (List.range n).map fun j : ℕ ↦ (((j + 1 : ℕ) : ℤ), 1)

lemma combBottom_def (n : ℕ) :
    combBottom n = (List.range n).map fun j : ℕ ↦ (((j + 1 : ℕ) : ℤ), 1) := by rfl

/-- Right vertical column `x = n` from `(n, 2)` up to `(n, n)`. -/
def combRight (n : ℕ) : List (ℤ × ℤ) :=
  (List.range (n - 1)).map fun j : ℕ ↦ ((n : ℤ), ((j + 2 : ℕ) : ℤ))

lemma combRight_def (n : ℕ) :
    combRight n = (List.range (n - 1)).map fun j : ℕ ↦ ((n : ℤ), ((j + 2 : ℕ) : ℤ)) := by rfl

/-- Top horizontal row `y = n` from `(n - 1, n)` down to `(m + 1, n)`. -/
def combTop (n m : ℕ) : List (ℤ × ℤ) :=
  (List.range (n - m - 1)).map fun j : ℕ ↦ (((n - 1 - j : ℕ) : ℤ), (n : ℤ))

lemma combTop_def (n m : ℕ) :
    combTop n m =
      (List.range (n - m - 1)).map fun j : ℕ ↦ (((n - 1 - j : ℕ) : ℤ), (n : ℤ)) := by rfl

/-- Explicit vertex list of the comb polygon $L_n$ on $\mathcal{A}_n$ for parameters `n, m`. -/
def combVertices (n m : ℕ) : List (ℤ × ℤ) :=
  combStrips n m ++ combBottomLeft n m ++ combBottom n ++ combRight n ++ combTop n m

lemma combVertices_def (n m : ℕ) :
    combVertices n m =
      combStrips n m ++ combBottomLeft n m ++ combBottom n ++ combRight n ++ combTop n m := by
  rfl

/-- Embedded comb `Polygon` on $\mathcal{A}_n$. -/
noncomputable def combPolygon (n m : ℕ) (hlen : (combVertices n m).length = n * n) :
    Polygon (EuclideanSpace ℝ (Fin 2)) (n * n) :=
  gridPolygon (listToCycle (combVertices n m) hlen)

lemma combPolygon_def (n m : ℕ) (hlen : (combVertices n m).length = n * n) :
    combPolygon n m hlen = gridPolygon (listToCycle (combVertices n m) hlen) := by rfl

/-- Closed-form squared edge-length sum `combFormula n m` from Eq. (2). -/
def combFormula (n m : ℕ) : ℕ :=
  ((n - m) ^ 2 + 1) * (m - 1) * (n - 2) +
    ((n - m - 1) ^ 2 + 1) * m * (n - 2) +
    (n - 2 * m) * (n - 3) + (4 * n - 2 * m - 2)

lemma combFormula_def (n m : ℕ) :
    combFormula n m =
      ((n - m) ^ 2 + 1) * (m - 1) * (n - 2) +
        ((n - m - 1) ^ 2 + 1) * m * (n - 2) +
        (n - 2 * m) * (n - 3) + (4 * n - 2 * m - 2) := by rfl

/-! ### Generic list-range and cycle-list helpers -/

private lemma chainSqSum_map_range (f : ℕ → ℤ × ℤ) :
    ∀ k : ℕ, (∀ j, j + 1 < k → edgeSqLen (f j, f (j + 1)) = 1) →
      chainSqSum ((List.range k).map f) = k - 1
  | 0, _ | 1, _ => by simp
  | k + 2, hf => by
    have hne : ((List.range (k + 1)).map f) ≠ [] := by simp
    have hlast : (((List.range (k + 1)).map f).getLast hne) = f k := by
      rw [List.getLast_eq_getElem]; simp
    rw [List.range_succ, List.map_append, List.map_singleton,
      chainSqSum_append _ _ hne (List.cons_ne_nil _ _),
      chainSqSum_map_range f (k + 1) fun j hj ↦ hf j (by omega), hlast]
    simp [hf k (by omega)]

private lemma chainEdges_map_range (f : ℕ → ℤ × ℤ) :
    ∀ k : ℕ, ∀ {e : (ℤ × ℤ) × (ℤ × ℤ)},
      e ∈ chainEdges ((List.range k).map f) → ∃ j, j + 1 < k ∧ e = (f j, f (j + 1))
  | 0, _, he | 1, _, he => by simp at he
  | k + 2, e, he => by
    have hne : ((List.range (k + 1)).map f) ≠ [] := by simp
    have hlast : (((List.range (k + 1)).map f).getLast hne) = f k := by
      rw [List.getLast_eq_getElem]; simp
    rw [List.range_succ, List.map_append, List.map_singleton,
      chainEdges_append _ _ hne (List.cons_ne_nil _ _)] at he
    simp only [List.mem_append, List.mem_singleton, chainEdges_singleton, List.append_nil] at he
    rcases he with he | rfl
    · rcases chainEdges_map_range f (k + 1) he with ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
    · rw [hlast]; exact ⟨k, by omega, rfl⟩

private lemma mem_chainEdges_flatMap {α : Type*} (f : α → List (ℤ × ℤ)) :
    ∀ (xs : List α), (∀ x ∈ xs, f x ≠ []) →
      ∀ {e : (ℤ × ℤ) × (ℤ × ℤ)}, e ∈ chainEdges (xs.flatMap f) →
        (∃ x ∈ xs, e ∈ chainEdges (f x)) ∨
        (∃ i : ℕ, ∃ hi : i + 1 < xs.length, ∃ h1 : f xs[i] ≠ [], ∃ h2 : f xs[i + 1] ≠ [],
          e = ((f xs[i]).getLast h1, (f xs[i + 1]).head h2))
  | [], _, _, he => by simp at he
  | [x], _, _, he => Or.inl ⟨x, List.mem_cons_self, by simpa using he⟩
  | x :: y :: t, hne, e, he => by
    have hx : f x ≠ [] := hne x List.mem_cons_self
    have hy : f y ≠ [] := hne y (List.mem_cons_of_mem x List.mem_cons_self)
    have ht : (y :: t).flatMap f ≠ [] := by
      rw [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil hy _
    rw [List.flatMap_cons, chainEdges_append _ _ hx ht] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (he | rfl) | he
    · exact Or.inl ⟨x, List.mem_cons_self, he⟩
    · refine Or.inr ⟨0, by simp, hx, hy, Prod.ext rfl ?_⟩
      simp only [List.flatMap_cons]; exact List.head_append_of_ne_nil hy
    · rcases mem_chainEdges_flatMap f (y :: t)
        (fun z hz ↦ hne z (List.mem_cons_of_mem x hz)) he with ⟨z, hz, he'⟩ | ⟨i, hi, h1, h2, rfl⟩
      · exact Or.inl ⟨z, List.mem_cons_of_mem x hz, he'⟩
      · exact Or.inr ⟨i + 1, by simpa using hi, h1, h2, rfl⟩

private lemma nodup_map_range (f : ℕ → ℤ × ℤ) (k : ℕ)
    (hinj : ∀ i j, i < k → j < k → f i = f j → i = j) : ((List.range k).map f).Nodup :=
  (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hij ↦
    hinj i j (List.mem_range.mp hi) (List.mem_range.mp hj) hij

private lemma head_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (h₁ : L₁ ≠ [])
    (h₂ : L₂ ≠ []) : L₁.head h₁ = L₂.head h₂ := by subst h; rfl

private lemma getLast_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (h₁ : L₁ ≠ [])
    (h₂ : L₂ ≠ []) : L₁.getLast h₁ = L₂.getLast h₂ := by subst h; rfl

private lemma flatMap_length_eq {α β : Type*} (f : α → List β) (xs : List α) (c : ℕ)
    (h : ∀ x ∈ xs, (f x).length = c) : (xs.flatMap f).length = c * xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]
    ring

private lemma cycleEdges_eq_of_ne_nil : ∀ {xs : List (ℤ × ℤ)} (h : xs ≠ []),
    cycleEdges xs = chainEdges xs ++ [(xs.getLast h, xs.head h)]
  | [], h => absurd rfl h
  | x :: t, _ => cycleEdges_eq_chainEdges_append x t

private lemma cycleSqSum_eq_of_ne_nil : ∀ {xs : List (ℤ × ℤ)} (h : xs ≠ []),
    cycleSqSum xs = chainSqSum xs + edgeSqLen (xs.getLast h, xs.head h)
  | [], h => absurd rfl h
  | x :: t, _ => cycleSqSum_cons x t

/-! ### Strip zigzag, strip return, and comb strips properties -/

private def zzPrefix (n m y k : ℕ) : List (ℤ × ℤ) :=
  (List.range k).flatMap fun j : ℕ ↦
    [((m : ℤ) - j, (y : ℤ)), (((n - 1 - j : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))]

private lemma zzPrefix_ne_nil {n m y k : ℕ} (hk : 1 ≤ k) : zzPrefix n m y k ≠ [] := by
  rw [zzPrefix, ← List.length_pos_iff_ne_nil]
  rw [flatMap_length_eq _ _ 2 (fun _ _ ↦ rfl), List.length_range]; omega

private lemma zzPrefix_props (n m y : ℕ) (hm : 1 ≤ m) (hmn : 2 * m < n) (hy : 1 ≤ y) :
    ∀ k : ℕ, (hk1 : 1 ≤ k) → k ≤ m →
      (zzPrefix n m y k).head (zzPrefix_ne_nil hk1) = ((m : ℤ), (y : ℤ)) ∧
      (zzPrefix n m y k).getLast (zzPrefix_ne_nil hk1) =
        (((n - k : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)) ∧
      chainSqSum (zzPrefix n m y k) = ((n - m) ^ 2 + 1) * (k - 1) + ((n - m - 1) ^ 2 + 1) * k
  | 0, hk1, _ => absurd hk1 (by omega)
  | 1, _, hk => by
    have hL : zzPrefix n m y 1 = [((m : ℤ), (y : ℤ)), (((n - 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))] := by
      simp [zzPrefix]
    refine ⟨head_eq_of_eq hL _ (List.cons_ne_nil _ _),
      getLast_eq_of_eq hL _ (List.cons_ne_nil _ _), ?_⟩
    rw [hL]; simp only [chainSqSum_cons_cons, chainSqSum_singleton, add_zero, edgeSqLen_def]
    rw [show ((((n - 1 : ℕ) : ℤ) - (m : ℤ)).natAbs) = n - m - 1 by omega,
      show ((((y - 1 : ℕ) : ℤ) - (y : ℤ)).natAbs) = 1 by omega]; ring
  | k + 2, _, hk => by
    set pair : List (ℤ × ℤ) :=
      [((m : ℤ) - (k + 1 : ℕ), (y : ℤ)), (((n - 1 - (k + 1) : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))]
    have hneP := zzPrefix_ne_nil (n := n) (m := m) (y := y) (k := k + 1) (by omega)
    have hne_pair : pair ≠ [] := List.cons_ne_nil _ _
    have hEq : zzPrefix n m y (k + 2) = zzPrefix n m y (k + 1) ++ pair := by
      simp [zzPrefix, List.range_succ, pair]
    obtain ⟨hheadP, hlastP, hsumP⟩ := zzPrefix_props n m y hm hmn hy (k + 1) (by omega) (by omega)
    have hpair_sum : chainSqSum pair = (n - m - 1) ^ 2 + 1 := by
      simp only [pair, chainSqSum_cons_cons, chainSqSum_singleton, add_zero, edgeSqLen_def]
      rw [show ((((n - 1 - (k + 1) : ℕ) : ℤ) - ((m : ℤ) - ((k + 1 : ℕ) : ℤ))).natAbs) =
          n - m - 1 by omega,
        show ((((y - 1 : ℕ) : ℤ) - (y : ℤ)).natAbs) = 1 by omega]; norm_num
    have hbridge : edgeSqLen ((zzPrefix n m y (k + 1)).getLast hneP, pair.head hne_pair) =
        (n - m) ^ 2 + 1 := by
      rw [hlastP]; simp only [pair, List.head_cons, edgeSqLen_def]
      rw [show ((((m : ℤ) - ((k + 1 : ℕ) : ℤ)) - ((n - (k + 1) : ℕ) : ℤ)).natAbs) =
          n - m by omega,
        show ((y : ℤ) - ((y - 1 : ℕ) : ℤ)).natAbs = 1 by omega]; norm_num
    refine ⟨(head_eq_of_eq hEq _ (List.append_ne_nil_of_left_ne_nil hneP _)).trans
        ((List.head_append_of_ne_nil hneP).trans hheadP), ?_, ?_⟩
    · rw [getLast_eq_of_eq hEq _ (List.append_ne_nil_of_left_ne_nil hneP _),
        List.getLast_append_of_ne_nil _ hne_pair]
      simp [pair, show n - 1 - (k + 1) = n - (k + 2) by omega]
    · rw [hEq, chainSqSum_append _ _ hneP hne_pair, hsumP, hpair_sum, hbridge,
        show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega]; ring

private lemma stripZigzag_length (n m y : ℕ) : (stripZigzag n m y).length = 2 * m := by
  rw [stripZigzag_def, flatMap_length_eq _ _ 2 (fun _ _ ↦ rfl), List.length_range]

private lemma stripZigzag_ne_nil {n m y : ℕ} (hm : 1 ≤ m) : stripZigzag n m y ≠ [] :=
  zzPrefix_ne_nil hm

private lemma stripZigzag_head {n m y : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) (hy : 1 ≤ y)
    (h : stripZigzag n m y ≠ []) : (stripZigzag n m y).head h = ((m : ℤ), (y : ℤ)) :=
  (zzPrefix_props n m y hm hmn hy m hm le_rfl).1

private lemma stripZigzag_getLast {n m y : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) (hy : 1 ≤ y)
    (h : stripZigzag n m y ≠ []) :
    (stripZigzag n m y).getLast h = (((n - m : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)) :=
  (zzPrefix_props n m y hm hmn hy m hm le_rfl).2.1

private lemma stripZigzag_chainSqSum {n m y : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) (hy : 1 ≤ y) :
    chainSqSum (stripZigzag n m y) =
      ((n - m) ^ 2 + 1) * (m - 1) + ((n - m - 1) ^ 2 + 1) * m :=
  (zzPrefix_props n m y hm hmn hy m hm le_rfl).2.2

private lemma stripReturn_length (n m y : ℕ) :
    (stripReturn n m y).length = n - 2 * m - 1 := by simp [stripReturn_def]

private def combBlock (n m i : ℕ) : List (ℤ × ℤ) :=
  if 3 < n - i then stripZigzag n m (n - i) ++ stripReturn n m (n - i)
  else stripZigzag n m (n - i)

private lemma combStrips_eq_flatMap (n m : ℕ) :
    combStrips n m = (List.range (n - 2)).flatMap (combBlock n m) := rfl

private lemma combBlock_ne_nil {n m : ℕ} (hm : 1 ≤ m) (i : ℕ) : combBlock n m i ≠ [] := by
  rw [combBlock]; split_ifs
  · exact List.append_ne_nil_of_left_ne_nil (stripZigzag_ne_nil hm) _
  · exact stripZigzag_ne_nil hm

private lemma combBlock_head {n m i : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) (hi : i < n - 2) :
    (combBlock n m i).head (combBlock_ne_nil hm i) = ((m : ℤ), ((n - i : ℕ) : ℤ)) := by
  have hneZ := stripZigzag_ne_nil (n := n) (y := n - i) hm
  by_cases hy : 3 < n - i
  · have hEq : combBlock n m i = stripZigzag n m (n - i) ++ stripReturn n m (n - i) := by
      simp [combBlock, hy]
    rw [head_eq_of_eq hEq _ (List.append_ne_nil_of_left_ne_nil hneZ _),
      List.head_append_of_ne_nil hneZ, stripZigzag_head hm hmn (by omega)]
  · have hEq : combBlock n m i = stripZigzag n m (n - i) := by simp [combBlock, hy]
    rw [head_eq_of_eq hEq _ hneZ, stripZigzag_head hm hmn (by omega)]

private lemma combBlock_gt3_props {n m y : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) (hy3 : 3 < y) :
    let R := stripZigzag n m y ++ stripReturn n m y
    have hneR : R ≠ [] := List.append_ne_nil_of_left_ne_nil (stripZigzag_ne_nil hm) _
    R.length = n - 1 ∧
      R.getLast hneR =
        (if n - 2 * m - 1 = 0 then (((n - m : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))
         else (((m + 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))) ∧
      chainSqSum R + edgeSqLen (R.getLast hneR, ((m : ℤ), ((y - 1 : ℕ) : ℤ))) =
        ((n - m) ^ 2 + 1) * (m - 1) + ((n - m - 1) ^ 2 + 1) * m + (n - 2 * m) := by
  intro R hneR; have hneZ := stripZigzag_ne_nil (n := n) (y := y) hm
  refine ⟨by simp [R, stripZigzag_length, stripReturn_length]; omega, ?_, ?_⟩
  · split_ifs with hret
    · rw [getLast_eq_of_eq (show R = stripZigzag n m y by simp [R, stripReturn_def, hret]) hneR
        hneZ, stripZigzag_getLast hm hmn (by omega)]
    · have hneRet : stripReturn n m y ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, stripReturn_length]; omega
      rw [List.getLast_append_of_ne_nil hneR hneRet, List.getLast_eq_getElem]
      simp [stripReturn_def]; omega
  · by_cases hret : n - 2 * m - 1 = 0
    · have hR : R = stripZigzag n m y := by simp [R, stripReturn_def, hret]
      rw [getLast_eq_of_eq hR hneR hneZ, stripZigzag_getLast hm hmn (by omega), hR,
        stripZigzag_chainSqSum hm hmn (by omega)]; simp only [edgeSqLen_def]
      rw [show ((m : ℤ) - ((n - m : ℕ) : ℤ)).natAbs = 1 by omega]; simp; omega
    · have hneRet : stripReturn n m y ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, stripReturn_length]; omega
      have hheadRet : (stripReturn n m y).head hneRet =
          (((n - m - 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)) := by
        rw [List.head_eq_getElem]; simp [stripReturn_def]
      have hlastRet : (stripReturn n m y).getLast hneRet =
          (((m + 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)) := by
        rw [List.getLast_eq_getElem]; simp [stripReturn_def]; omega
      have hsumRet : chainSqSum (stripReturn n m y) = n - 2 * m - 2 := by
        rw [stripReturn_def, chainSqSum_map_range _ _ fun j hj ↦ by
          simp only [edgeSqLen_def]
          rw [show ((((n - m - 1 - (j + 1) : ℕ) : ℤ) -
              ((n - m - 1 - j : ℕ) : ℤ)).natAbs) = 1 by omega]; simp]; omega
      have hstep1 :
          edgeSqLen ((stripZigzag n m y).getLast hneZ, (stripReturn n m y).head hneRet) = 1 := by
        rw [stripZigzag_getLast hm hmn (by omega), hheadRet]; simp only [edgeSqLen_def]
        rw [show ((((n - m - 1 : ℕ) : ℤ) - ((n - m : ℕ) : ℤ)).natAbs) = 1 by omega]; simp
      have hstep2 :
          edgeSqLen ((((m + 1 : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)), ((m : ℤ), ((y - 1 : ℕ) : ℤ))) =
            1 := by
        simp only [edgeSqLen_def]
        rw [show (((m : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs) = 1 by omega]; simp
      rw [List.getLast_append_of_ne_nil hneR hneRet, hlastRet, hstep2]
      dsimp only [R]
      rw [chainSqSum_append _ _ hneZ hneRet, stripZigzag_chainSqSum hm hmn (by omega), hstep1,
        hsumRet]; omega

private lemma combPrefix_ne_nil {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (List.range k).flatMap (combBlock n m) ≠ [] := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [List.range_succ_eq_map, List.flatMap_cons]
  exact List.append_ne_nil_of_left_ne_nil (combBlock_ne_nil hm 0) _

private lemma combPrefix_props {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) :
    ∀ k : ℕ, (hk1 : 1 ≤ k) → k ≤ n - 3 →
      let P := (List.range k).flatMap (combBlock n m)
      P.length = (n - 1) * k ∧
      P.head (combPrefix_ne_nil hm hk1) = ((m : ℤ), (n : ℤ)) ∧
      chainSqSum P + edgeSqLen (P.getLast (combPrefix_ne_nil hm hk1),
          ((m : ℤ), ((n - k : ℕ) : ℤ))) =
        (((n - m) ^ 2 + 1) * (m - 1) + ((n - m - 1) ^ 2 + 1) * m + (n - 2 * m)) * k
  | 0, hk1, _ => absurd hk1 (by omega)
  | 1, _, hk => by
    have hEq : (List.range 1).flatMap (combBlock n m) = combBlock n m 0 := by simp
    have hblk : combBlock n m 0 = stripZigzag n m n ++ stripReturn n m n := by
      simp [combBlock, show 3 < n by omega]
    obtain ⟨hlen, _, hsum⟩ := combBlock_gt3_props (y := n) hm hmn (by omega)
    refine ⟨by rw [hEq, hblk, hlen]; ring,
      (head_eq_of_eq hEq _ (combBlock_ne_nil hm 0)).trans (combBlock_head hm hmn (by omega)), ?_⟩
    have hneBR : stripZigzag n m n ++ stripReturn n m n ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (stripZigzag_ne_nil hm) _
    rw [getLast_eq_of_eq (hEq.trans hblk) _ hneBR, hEq, hblk, Nat.mul_one]
    exact hsum
  | k + 2, _, hk => by
    have hEq : (List.range (k + 2)).flatMap (combBlock n m) =
        (List.range (k + 1)).flatMap (combBlock n m) ++ combBlock n m (k + 1) := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hneP := combPrefix_ne_nil (n := n) (m := m) hm (by omega : 1 ≤ k + 1)
    have hneB := combBlock_ne_nil (n := n) (m := m) hm (k + 1)
    have hblk : combBlock n m (k + 1) =
        stripZigzag n m (n - (k + 1)) ++ stripReturn n m (n - (k + 1)) := by
      simp [combBlock, show 3 < n - (k + 1) by omega]
    obtain ⟨hlenP, hheadP, hsumP⟩ := combPrefix_props hm hmn (k + 1) (by omega) (by omega)
    obtain ⟨hlenB, _, hsumB⟩ := combBlock_gt3_props (y := n - (k + 1)) hm hmn (by omega)
    refine ⟨by rw [hEq, List.length_append, hlenP, hblk, hlenB]; ring,
      (head_eq_of_eq hEq _ (List.append_ne_nil_of_left_ne_nil hneP _)).trans
        ((List.head_append_of_ne_nil hneP).trans hheadP), ?_⟩
    have hneBR : stripZigzag n m (n - (k + 1)) ++ stripReturn n m (n - (k + 1)) ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (stripZigzag_ne_nil hm) _
    rw [getLast_eq_of_eq hEq _ (List.append_ne_nil_of_left_ne_nil hneP _),
      List.getLast_append_of_ne_nil _ hneB, getLast_eq_of_eq hblk hneB hneBR]
    rw [hEq, chainSqSum_append _ _ hneP hneB, combBlock_head hm hmn (by omega), hblk,
      show n - (k + 2) = n - (k + 1) - 1 by omega]
    rw [show (((n - m) ^ 2 + 1) * (m - 1) + ((n - m - 1) ^ 2 + 1) * m + (n - 2 * m)) * (k + 2) =
      (((n - m) ^ 2 + 1) * (m - 1) + ((n - m - 1) ^ 2 + 1) * m + (n - 2 * m)) * (k + 1) +
      (((n - m) ^ 2 + 1) * (m - 1) + ((n - m - 1) ^ 2 + 1) * m + (n - 2 * m)) by ring]
    rw [← hsumP, ← hsumB]; ring

private lemma combStrips_props {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) :
    (combStrips n m).length = (n - 1) * (n - 3) + 2 * m ∧
    ∃ hne : combStrips n m ≠ [],
      (combStrips n m).head hne = ((m : ℤ), (n : ℤ)) ∧
      (combStrips n m).getLast hne = (((n - m : ℕ) : ℤ), 2) ∧
      chainSqSum (combStrips n m) =
        (((n - m) ^ 2 + 1) * (m - 1) + ((n - m - 1) ^ 2 + 1) * m) * (n - 2) +
          (n - 2 * m) * (n - 3) := by
  by_cases hn_eq : n = 3
  · subst hn_eq
    have hEq : combStrips 3 m = stripZigzag 3 m 3 := by simp [combStrips_def]
    have hne : combStrips 3 m ≠ [] := hEq ▸ stripZigzag_ne_nil hm
    refine ⟨by rw [hEq, stripZigzag_length]; omega, hne,
      (head_eq_of_eq hEq hne (stripZigzag_ne_nil hm)).trans (stripZigzag_head hm hmn (by omega) _),
      by rw [getLast_eq_of_eq hEq hne (stripZigzag_ne_nil hm),
           stripZigzag_getLast hm hmn (by omega)]; rfl,
      by rw [hEq, stripZigzag_chainSqSum hm hmn (by omega)]; norm_num⟩
  · have hblk : combBlock n m (n - 3) = stripZigzag n m 3 := by
      simp [combBlock, show n - (n - 3) = 3 by omega]
    have hEq : combStrips n m =
        (List.range (n - 3)).flatMap (combBlock n m) ++ stripZigzag n m 3 := by
      rw [combStrips_eq_flatMap, show n - 2 = (n - 3) + 1 by omega, List.range_succ,
        List.flatMap_append, List.flatMap_singleton, hblk]
    have hneP := combPrefix_ne_nil (n := n) (m := m) hm (by omega : 1 ≤ n - 3)
    have hneZ := stripZigzag_ne_nil (n := n) (y := 3) hm
    have hne : combStrips n m ≠ [] := by rw [hEq]; exact List.append_ne_nil_of_left_ne_nil hneP _
    obtain ⟨hlenP, hheadP, hsumP⟩ := combPrefix_props hm hmn (n - 3) (by omega) le_rfl
    refine ⟨by rw [hEq, List.length_append, hlenP, stripZigzag_length], hne,
      (head_eq_of_eq hEq hne (List.append_ne_nil_of_left_ne_nil hneP _)).trans
        ((List.head_append_of_ne_nil hneP).trans hheadP),
      by rw [getLast_eq_of_eq hEq hne (List.append_ne_nil_of_left_ne_nil hneP _),
           List.getLast_append_of_ne_nil _ hneZ, stripZigzag_getLast hm hmn (by omega)]; rfl, ?_⟩
    have h3eq : ((3 : ℕ) : ℤ) = ((n - (n - 3) : ℕ) : ℤ) := by omega
    rw [hEq, chainSqSum_append _ _ hneP hneZ, stripZigzag_head hm hmn (by omega),
      stripZigzag_chainSqSum hm hmn (by omega), h3eq]
    have hsumP' : chainSqSum ((List.range (n - 3)).flatMap (combBlock n m)) +
        edgeSqLen (((List.range (n - 3)).flatMap (combBlock n m)).getLast hneP,
          ((m : ℤ), ((n - (n - 3) : ℕ) : ℤ))) =
        (((n - m) ^ 2 + 1) * (m - 1) + ((n - m - 1) ^ 2 + 1) * m + (n - 2 * m)) * (n - 3) :=
      hsumP
    rw [show n - 2 = (n - 3) + 1 by omega]; linarith [hsumP']

theorem combVertices_length {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) :
    (combVertices n m).length = n * n := by
  have hS := (combStrips_props hm hmn).1; rw [combVertices_def]
  simp only [List.length_append, hS, combBottomLeft_def, combBottom_def, combRight_def,
    combTop_def, List.length_map, List.length_range]
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show m ≤ n by omega, show 1 ≤ n - m by omega, show m + 1 ≤ n by omega]; ring

/-! ### Grid membership and vertex distinctness (`Nodup`) -/

private lemma stripZigzag_mem_spec {n m y : ℕ} (hmn : 2 * m < n) (hy3 : 3 ≤ y)
    {p : ℤ × ℤ} (hp : p ∈ stripZigzag n m y) :
    (1 ≤ p.1 ∧ p.1 ≤ m ∧ p.2 = y) ∨ ((n - m : ℤ) ≤ p.1 ∧ p.1 ≤ n - 1 ∧ p.2 = y - 1) := by
  rw [stripZigzag_def, List.mem_flatMap] at hp; rcases hp with ⟨j, hj, hmem⟩
  rw [List.mem_range] at hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · left; exact ⟨by omega, by omega, rfl⟩
  · right; exact ⟨by omega, by omega, by dsimp; omega⟩

private lemma stripReturn_mem_spec {n m y : ℕ} (hmn : 2 * m < n) (hy3 : 3 ≤ y)
    {p : ℤ × ℤ} (hp : p ∈ stripReturn n m y) :
    (m : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) - m - 1 ∧ p.2 = (y : ℤ) - 1 := by
  rw [stripReturn_def, List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj; exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

private lemma combBlock_mem_spec {n m i : ℕ} (hmn : 2 * m < n) (hi : i < n - 2) {p : ℤ × ℤ}
    (hp : p ∈ combBlock n m i) :
    (1 ≤ p.1 ∧ p.1 ≤ m ∧ p.2 = ((n - i : ℕ) : ℤ)) ∨
      ((m : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) - m - 1 ∧ p.2 = (n : ℤ) - i - 1 ∧ 3 ≤ p.2) ∨
      ((n - m : ℤ) ≤ p.1 ∧ p.1 ≤ n - 1 ∧ p.2 = (n : ℤ) - i - 1) := by
  rw [combBlock] at hp; split_ifs at hp with hy
  · rcases List.mem_append.mp hp with hpz | hpr
    · rcases stripZigzag_mem_spec hmn (by omega) hpz with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h.1, h.2.1, by omega⟩)
    · have hr := stripReturn_mem_spec hmn (by omega) hpr
      exact Or.inr (Or.inl ⟨hr.1, hr.2.1, by omega, by omega⟩)
  · rcases stripZigzag_mem_spec hmn (by omega) hp with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h.1, h.2.1, by omega⟩)

private lemma combStrips_mem_spec {n m : ℕ} (hmn : 2 * m < n) {p : ℤ × ℤ}
    (hp : p ∈ combStrips n m) :
    (1 ≤ p.1 ∧ p.1 ≤ m ∧ 3 ≤ p.2 ∧ p.2 ≤ n) ∨
      ((m : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) - m - 1 ∧ 3 ≤ p.2 ∧ p.2 ≤ n - 1) ∨
      ((n - m : ℤ) ≤ p.1 ∧ p.1 ≤ n - 1 ∧ 2 ≤ p.2 ∧ p.2 ≤ n - 1) := by
  rw [combStrips_eq_flatMap, List.mem_flatMap] at hp; rcases hp with ⟨i, hi, hmem⟩
  have hi' : i < n - 2 := List.mem_range.mp hi
  rcases combBlock_mem_spec hmn hi' hmem with h | h | h
  · left; exact ⟨h.1, h.2.1, by omega, by omega⟩
  · right; left; exact ⟨h.1, h.2.1, h.2.2.2, by omega⟩
  · right; right; exact ⟨h.1, h.2.1, by omega, by omega⟩

private lemma combBottomLeft_mem_spec {n m : ℕ} {p : ℤ × ℤ} (hp : p ∈ combBottomLeft n m) :
    1 ≤ p.1 ∧ p.1 ≤ (n : ℤ) - m - 1 ∧ p.2 = 2 := by
  rw [combBottomLeft_def, List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj; exact ⟨by omega, by omega, rfl⟩

private lemma combBottom_mem_spec {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ combBottom n) :
    1 ≤ p.1 ∧ p.1 ≤ n ∧ p.2 = 1 := by
  rw [combBottom_def, List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj; exact ⟨by omega, by omega, rfl⟩

private lemma combRight_mem_spec {n : ℕ} {p : ℤ × ℤ} (hp : p ∈ combRight n) :
    p.1 = n ∧ 2 ≤ p.2 ∧ p.2 ≤ n := by
  rw [combRight_def, List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj; exact ⟨rfl, by omega, by omega⟩

private lemma combTop_mem_spec {n m : ℕ} {p : ℤ × ℤ} (hp : p ∈ combTop n m) :
    (m : ℤ) + 1 ≤ p.1 ∧ p.1 ≤ n - 1 ∧ p.2 = n := by
  rw [combTop_def, List.mem_map] at hp; rcases hp with ⟨j, hj, rfl⟩
  rw [List.mem_range] at hj; exact ⟨by omega, by omega, rfl⟩

theorem combVertices_mem_gridFinset {n m : ℕ} (_hm : 1 ≤ m) (hmn : 2 * m < n) :
    ∀ p ∈ combVertices n m, p ∈ gridFinset n := by
  intro p hp; rw [combVertices_def, List.mem_append] at hp
  simp only [List.mem_append, mem_gridFinset_iff] at hp ⊢
  rcases hp with (((hpS | hpBL) | hpB) | hpR) | hpT
  · rcases combStrips_mem_spec hmn hpS with h | h | h <;> omega
  · have := combBottomLeft_mem_spec hpBL; omega
  · have := combBottom_mem_spec hpB; omega
  · have := combRight_mem_spec hpR; omega
  · have := combTop_mem_spec hpT; omega

private lemma stripZigzag_nodup (n m y : ℕ) (hmn : 2 * m < n) : (stripZigzag n m y).Nodup := by
  rw [stripZigzag_def, List.nodup_flatMap]
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · simp only [List.mem_range] at hj; simp [Prod.mk.injEq]; omega
  · rw [List.pairwise_iff_getElem]; intro i j hi hj hij p hpi hpj
    simp only [List.length_range] at hi hj
    simp only [List.getElem_range, List.mem_cons, List.not_mem_nil, or_false] at hpi hpj
    rcases hpi with rfl | rfl <;> rcases hpj with heq | heq <;>
      have := congrArg Prod.fst heq <;> simp at this <;> omega

private lemma combStrips_nodup (n m : ℕ) (hmn : 2 * m < n) : (combStrips n m).Nodup := by
  rw [combStrips_eq_flatMap, List.nodup_flatMap]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [List.mem_range] at hi; rw [combBlock]; split_ifs with hy
    · rw [List.nodup_append]
      refine ⟨stripZigzag_nodup n m (n - i) hmn,
        nodup_map_range _ _ (fun _ _ _ _ h ↦ by have := congrArg Prod.fst h; simp at this; omega),
        fun p hpz q hpr heq ↦ ?_⟩
      subst heq; have hr := stripReturn_mem_spec hmn (by omega) hpr
      rcases stripZigzag_mem_spec hmn (by omega) hpz with hz | hz <;> omega
    · exact stripZigzag_nodup n m (n - i) hmn
  · rw [List.pairwise_iff_getElem]; intro i j hi hj hij p hpi hpj
    simp only [List.length_range] at hi hj; simp only [List.getElem_range] at hpi hpj
    rcases combBlock_mem_spec hmn hi hpi with h1 | h1 | h1 <;>
      rcases combBlock_mem_spec hmn hj hpj with h2 | h2 | h2 <;> omega

theorem combVertices_nodup {n m : ℕ} (_hm : 1 ≤ m) (hmn : 2 * m < n) :
    (combVertices n m).Nodup := by
  rw [combVertices_def, List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨⟨combStrips_nodup n m hmn,
    nodup_map_range _ _ (fun _ _ _ _ h ↦ by have := congrArg Prod.fst h; simp at this; omega),
    fun p hpS q hpBL heq ↦ ?_⟩,
    nodup_map_range _ _ (fun _ _ _ _ h ↦ by have := congrArg Prod.fst h; simp at this; omega),
    fun p hp q hpB heq ↦ ?_⟩,
    nodup_map_range _ _ (fun _ _ _ _ h ↦ by have := congrArg Prod.snd h; simp at this; omega),
    fun p hp q hpR heq ↦ ?_⟩,
    nodup_map_range _ _ (fun _ _ _ _ h ↦ by have := congrArg Prod.fst h; simp at this; omega),
    fun p hp q hpT heq ↦ ?_⟩
  · subst heq; have := combBottomLeft_mem_spec hpBL
    rcases combStrips_mem_spec hmn hpS with h | h | h <;> omega
  · subst heq; have := combBottom_mem_spec hpB
    rcases List.mem_append.mp hp with hpS | hpBL
    · rcases combStrips_mem_spec hmn hpS with h | h | h <;> omega
    · have := combBottomLeft_mem_spec hpBL; omega
  · subst heq; have := combRight_mem_spec hpR; simp only [List.mem_append] at hp
    rcases hp with (hpS | hpBL) | hpB
    · rcases combStrips_mem_spec hmn hpS with h | h | h <;> omega
    · have := combBottomLeft_mem_spec hpBL; omega
    · have := combBottom_mem_spec hpB; omega
  · subst heq; have := combTop_mem_spec hpT; simp only [List.mem_append] at hp
    rcases hp with ((hpS | hpBL) | hpB) | hpR
    · rcases combStrips_mem_spec hmn hpS with h | h | h <;> omega
    · have := combBottomLeft_mem_spec hpBL; omega
    · have := combBottom_mem_spec hpB; omega
    · have := combRight_mem_spec hpR; omega

/-! ### Edge classification, primitivity, and non-crossing -/

private inductive CombEdgeClass (n m : ℕ) (e : (ℤ × ℤ) × (ℤ × ℤ)) : Prop
  | downRight (y j : ℕ) : 3 ≤ y → y ≤ n → j < m →
      e = (((m : ℤ) - j, (y : ℤ)), (((n - 1 - j : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ))) →
      CombEdgeClass n m e
  | upLeft (y j : ℕ) : 3 ≤ y → y ≤ n → j + 1 < m →
      e = ((((n - 1 - j : ℕ) : ℤ), ((y - 1 : ℕ) : ℤ)), ((m : ℤ) - (j + 1), (y : ℤ))) →
      CombEdgeClass n m e
  | stripRet (y : ℕ) (x : ℤ) : 4 ≤ y → y ≤ n → (m : ℤ) + 1 ≤ x → x ≤ (n : ℤ) - m →
      e = ((x, ((y - 1 : ℕ) : ℤ)), (x - 1, ((y - 1 : ℕ) : ℤ))) → CombEdgeClass n m e
  | bottomLeft (x : ℤ) : 2 ≤ x → x ≤ (n : ℤ) - m →
      e = ((x, 2), (x - 1, 2)) → CombEdgeClass n m e
  | leftDrop : e = ((1, 2), (1, 1)) → CombEdgeClass n m e
  | bottom (x : ℤ) : 1 ≤ x → x ≤ (n : ℤ) - 1 →
      e = ((x, 1), (x + 1, 1)) → CombEdgeClass n m e
  | right (y : ℤ) : 1 ≤ y → y ≤ (n : ℤ) - 1 →
      e = (((n : ℤ), y), ((n : ℤ), y + 1)) → CombEdgeClass n m e
  | top (x : ℤ) : (m : ℤ) + 1 ≤ x → x ≤ n →
      e = ((x, (n : ℤ)), (x - 1, (n : ℤ))) → CombEdgeClass n m e

private lemma chainEdges_stripZigzag {n m y : ℕ} (hy3 : 3 ≤ y) (hyn : y ≤ n)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ chainEdges (stripZigzag n m y)) : CombEdgeClass n m e := by
  rw [stripZigzag_def] at he
  rcases mem_chainEdges_flatMap _ (List.range m) (fun _ _ ↦ by simp) he with
    ⟨j, hj, he'⟩ | ⟨j, hj, _, _, rfl⟩
  · rw [List.mem_range] at hj
    simp only [chainEdges_cons_cons, chainEdges_singleton, List.mem_singleton] at he'
    exact CombEdgeClass.downRight y j hy3 hyn hj he'
  · rw [List.length_range] at hj; simp only [List.getElem_range]
    refine CombEdgeClass.upLeft y j hy3 hyn hj ?_
    rw [List.head_cons, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨rfl, rfl⟩, ⟨by omega, rfl⟩⟩

private lemma combBorder_endpoints (n m : ℕ) (hm : 1 ≤ m) (hmn : 2 * m < n) :
    ∃ (hneBL : combBottomLeft n m ≠ []) (hneB : combBottom n ≠ [])
      (hneR : combRight n ≠ []) (hneT : combTop n m ≠ []),
      (combBottomLeft n m).head hneBL = (((n - m - 1 : ℕ) : ℤ), 2) ∧
      (combBottomLeft n m).getLast hneBL = (1, 2) ∧
      (combBottom n).head hneB = (1, 1) ∧ (combBottom n).getLast hneB = ((n : ℤ), 1) ∧
      (combRight n).head hneR = ((n : ℤ), 2) ∧ (combRight n).getLast hneR = ((n : ℤ), (n : ℤ)) ∧
      (combTop n m).head hneT = (((n - 1 : ℕ) : ℤ), (n : ℤ)) ∧
      (combTop n m).getLast hneT = (((m + 1 : ℕ) : ℤ), (n : ℤ)) := by
  refine ⟨by simp [combBottomLeft_def]; omega, by simp [combBottom_def]; omega,
    by simp [combRight_def]; omega, by simp [combTop_def]; omega,
    by rw [List.head_eq_getElem]; simp [combBottomLeft_def],
    by rw [List.getLast_eq_getElem]; simp [combBottomLeft_def]; omega,
    by rw [List.head_eq_getElem]; simp [combBottom_def],
    by rw [List.getLast_eq_getElem]; simp [combBottom_def]; omega,
    by rw [List.head_eq_getElem]; simp [combRight_def],
    by rw [List.getLast_eq_getElem]; simp [combRight_def]; omega,
    by rw [List.head_eq_getElem]; simp [combTop_def],
    by rw [List.getLast_eq_getElem]; simp [combTop_def]; omega⟩

private lemma combVertices_edges_classified {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ cycleEdges (combVertices n m)) :
    CombEdgeClass n m e := by
  obtain ⟨_, hneS, hheadS, hlastS, _⟩ := combStrips_props hm hmn
  obtain ⟨hneBL, hneB, hneR, hneT, hheadBL, hlastBL, hheadB, hlastB, hheadR, hlastR,
    hheadT, hlastT⟩ := combBorder_endpoints n m hm hmn
  have hne1 : combStrips n m ++ combBottomLeft n m ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hneBL
  have hne2 : combStrips n m ++ combBottomLeft n m ++ combBottom n ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hneB
  have hne3 : combStrips n m ++ combBottomLeft n m ++ combBottom n ++ combRight n ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hneR
  have hneV' : combStrips n m ++ combBottomLeft n m ++ combBottom n ++ combRight n ++
      combTop n m ≠ [] := List.append_ne_nil_of_right_ne_nil _ hneT
  have hneV : combVertices n m ≠ [] := by rwa [combVertices_def]
  rw [cycleEdges_eq_of_ne_nil hneV, List.mem_append, List.mem_singleton] at he
  rcases he with he | rfl
  · rw [combVertices_def, chainEdges_append _ _ hne3 hneT, chainEdges_append _ _ hne2 hneR,
      chainEdges_append _ _ hne1 hneB, chainEdges_append _ _ hneS hneBL] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with (((((((heS | rfl) | heBL) | rfl) | heB) | rfl) | heR) | rfl) | heT
    · rw [combStrips_eq_flatMap] at heS
      rcases mem_chainEdges_flatMap (combBlock n m) (List.range (n - 2))
        (fun i _ ↦ combBlock_ne_nil hm i) heS with ⟨i, hi, he'⟩ | ⟨i, hi, h1, h2, rfl⟩
      · rw [List.mem_range] at hi; rw [combBlock] at he'; split_ifs at he' with hy4
        · have hneZ := stripZigzag_ne_nil (n := n) (y := n - i) hm
          by_cases hret : n - 2 * m - 1 = 0
          · rw [show stripReturn n m (n - i) = [] by simp [stripReturn_def, hret],
              List.append_nil] at he'
            exact chainEdges_stripZigzag (by omega) (by omega) he'
          · have hneRet : stripReturn n m (n - i) ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, stripReturn_length]; omega
            rw [chainEdges_append _ _ hneZ hneRet] at he'
            simp only [List.mem_append, List.mem_singleton] at he'
            rcases he' with (he' | rfl) | he'
            · exact chainEdges_stripZigzag (by omega) (by omega) he'
            · rw [stripZigzag_getLast hm hmn (by omega),
                head_eq_of_eq (stripReturn_def n m (n - i)) hneRet (by rwa [← stripReturn_def]),
                List.head_eq_getElem]; simp only [List.getElem_map, List.getElem_range]
              exact CombEdgeClass.stripRet (n - i) ((n - m : ℕ) : ℤ) hy4 (by omega) (by omega)
                (by omega) (Prod.ext rfl (by ext <;> [dsimp; rfl]; omega))
            · rw [stripReturn_def] at he'
              rcases chainEdges_map_range _ _ he' with ⟨j, hj, rfl⟩
              exact CombEdgeClass.stripRet (n - i) (((n - m - 1 - j : ℕ) : ℤ)) hy4 (by omega)
                (by omega) (by omega) (Prod.ext rfl (by ext <;> [dsimp; rfl]; omega))
        · exact chainEdges_stripZigzag (by omega) (by omega) he'
      · rw [List.length_range] at hi; simp only [List.getElem_range] at h1 h2 ⊢
        have hblk1 : combBlock n m i = stripZigzag n m (n - i) ++ stripReturn n m (n - i) := by
          simp [combBlock, show 3 < n - i by omega]
        obtain ⟨_, hlast1, _⟩ := combBlock_gt3_props (y := n - i) hm hmn (by omega)
        rw [getLast_eq_of_eq hblk1 h1 (List.append_ne_nil_of_left_ne_nil (stripZigzag_ne_nil hm) _),
          hlast1, combBlock_head hm hmn (by omega)]
        split_ifs with hret
        · exact CombEdgeClass.stripRet (n - i) ((n - m : ℕ) : ℤ) (by omega) (by omega)
            (by omega) (by omega) (Prod.ext rfl (by ext <;> [dsimp; dsimp] <;> omega))
        · refine CombEdgeClass.stripRet (n - i) ((m : ℤ) + 1) (by omega) (by omega)
            (by omega) (by omega) ?_
          rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
          exact ⟨⟨by omega, rfl⟩, ⟨by omega, by omega⟩⟩
    · rw [hlastS, hheadBL]
      exact CombEdgeClass.bottomLeft ((n - m : ℕ) : ℤ) (by omega) (by omega)
        (Prod.ext rfl (by ext <;> [dsimp; rfl]; omega))
    · rw [combBottomLeft_def] at heBL; rcases chainEdges_map_range _ _ heBL with ⟨j, hj, rfl⟩
      exact CombEdgeClass.bottomLeft (((n - m - 1 - j : ℕ) : ℤ)) (by omega) (by omega)
        (Prod.ext rfl (by ext <;> [dsimp; rfl]; omega))
    · rw [List.getLast_append_of_ne_nil hne1 hneBL, hlastBL, hheadB]
      exact CombEdgeClass.leftDrop rfl
    · rw [combBottom_def] at heB; rcases chainEdges_map_range _ _ heB with ⟨j, hj, rfl⟩
      exact CombEdgeClass.bottom ((j : ℤ) + 1) (by omega) (by omega)
        (Prod.ext (Prod.ext (by push_cast; ring) rfl) (Prod.ext (by push_cast; ring) rfl))
    · rw [List.getLast_append_of_ne_nil hne2 hneB, hlastB, hheadR]
      exact CombEdgeClass.right 1 le_rfl (by omega) rfl
    · rw [combRight_def] at heR; rcases chainEdges_map_range _ _ heR with ⟨j, hj, rfl⟩
      exact CombEdgeClass.right ((j : ℤ) + 2) (by omega) (by omega)
        (Prod.ext (Prod.ext rfl (by push_cast; ring)) (Prod.ext rfl (by push_cast; ring)))
    · rw [List.getLast_append_of_ne_nil hne3 hneR, hlastR, hheadT]
      exact CombEdgeClass.top (n : ℤ) (by omega) le_rfl
        (Prod.ext rfl (by ext <;> [dsimp; rfl]; omega))
    · rw [combTop_def] at heT; rcases chainEdges_map_range _ _ heT with ⟨j, hj, rfl⟩
      exact CombEdgeClass.top (((n - 1 - j : ℕ) : ℤ)) (by omega) (by omega)
        (Prod.ext rfl (by ext <;> [dsimp; rfl]; omega))
  · have hlastV : (combVertices n m).getLast hneV = (((m + 1 : ℕ) : ℤ), (n : ℤ)) := by
      rw [getLast_eq_of_eq (combVertices_def n m) hneV hneV',
        List.getLast_append_of_ne_nil hneV' hneT, hlastT]
    have hheadV : (combVertices n m).head hneV = ((m : ℤ), (n : ℤ)) := by
      rw [head_eq_of_eq (combVertices_def n m) hneV hneV',
        List.head_append_of_ne_nil hne3, List.head_append_of_ne_nil hne2,
        List.head_append_of_ne_nil hne1, List.head_append_of_ne_nil hneS, hheadS]
    rw [hlastV, hheadV]
    refine CombEdgeClass.top ((m : ℤ) + 1) le_rfl (by omega) ?_
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨by omega, rfl⟩, ⟨by omega, rfl⟩⟩

private lemma isPrimitiveStep_of_combEdge {n m : ℕ}
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (hc : CombEdgeClass n m e) : IsPrimitiveStep e.1 e.2 := by
  rcases hc with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, rfl⟩ | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact isPrimitiveStep_of_abs_dy_eq_one (by dsimp; omega)
  · exact isPrimitiveStep_of_abs_dy_eq_one (by dsimp; omega)
  · exact isPrimitiveStep_of_abs_dx_eq_one (by dsimp; omega)
  · exact isPrimitiveStep_of_abs_dx_eq_one (by dsimp; omega)
  · exact isPrimitiveStep_of_abs_dy_eq_one (by decide)
  · exact isPrimitiveStep_of_abs_dx_eq_one (by dsimp; omega)
  · exact isPrimitiveStep_of_abs_dy_eq_one (by dsimp; omega)
  · exact isPrimitiveStep_of_abs_dx_eq_one (by dsimp; omega)

private lemma latticeSegmentsCross_symm {a b c d : ℤ × ℤ} :
    LatticeSegmentsCross a b c d → LatticeSegmentsCross c d a b := by
  rw [latticeSegmentsCross_def, latticeSegmentsCross_def]; exact fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩

private structure CombEdgeLin (n m : ℕ) (e : (ℤ × ℤ) × (ℤ × ℤ)) : Prop where
  hstep :
    (2 * e.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e.1.2 =
      2 * e.2.1 + (2 * (n : ℤ) - 2 * m - 1) * e.2.2 + 1) ∨
    (2 * e.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e.1.2 =
      2 * e.2.1 + (2 * (n : ℤ) - 2 * m - 1) * e.2.2 + 2 ∧
      ((m : ℤ) + 1 ≤ e.1.1 ∨ e.1.2 = 2) ∧ (e.1.2 = n ∨ e.1.1 ≤ (n : ℤ) - m))
  hx1 : 1 ≤ e.1.1
  hxn : e.1.1 ≤ n
  hx2n : e.2.1 ≤ n - 1
  hy1 : 2 ≤ e.1.2
  hy1n : e.1.2 ≤ n
  hy2 : 2 ≤ e.2.2
  hy2n : e.2.2 ≤ n
  hbot : e.1.1 = n → e.1.2 = n ∧ e.2.2 = n

private lemma combEdge_linear_val {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (hc : CombEdgeClass n m e) :
    CombEdgeLin n m e ∨
    (∃ x : ℤ, 1 ≤ x ∧ x ≤ n - 1 ∧ e = ((x, 1), (x + 1, 1))) ∨
    (∃ y : ℤ, 1 ≤ y ∧ y ≤ n - 1 ∧ e = (((n : ℤ), y), ((n : ℤ), y + 1))) ∨
    e = ((1, 2), (1, 1)) := by
  set β : ℤ := 2 * (n : ℤ) - 2 * m - 1
  rcases hc with ⟨y, j, hy3, hyn, hj, rfl⟩ | ⟨y, j, hy3, hyn, hj, rfl⟩ |
    ⟨y, x, hy4, hyn, hxm, hxn, rfl⟩ | ⟨x, hx2, hxn, rfl⟩ | rfl |
    ⟨x, hx1, hxn, rfl⟩ | ⟨y, hy1, hyn, rfl⟩ | ⟨x, hxm, hxn, rfl⟩
  · left; refine ⟨Or.inl ?_, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, fun h ↦ by dsimp at h; omega⟩
    dsimp; rw [show ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - j by omega,
      show ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 by omega]; ring
  · left; refine ⟨Or.inl ?_, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, fun h ↦ by dsimp at h; omega⟩
    dsimp; rw [show ((n - 1 - j : ℕ) : ℤ) = (n : ℤ) - 1 - j by omega,
      show ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 by omega]; ring
  · left; refine ⟨Or.inr ⟨by ring, Or.inl (by dsimp; omega), Or.inr (by dsimp; omega)⟩,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, fun h ↦ by dsimp at h; omega⟩
  · left; refine ⟨Or.inr ⟨by ring, Or.inr rfl, Or.inr (by dsimp; omega)⟩,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, fun h ↦ by dsimp at h; omega⟩
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inl ⟨x, hx1, hxn, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨y, hy1, hyn, rfl⟩))
  · left; refine ⟨Or.inr ⟨by ring, Or.inl (by dsimp; omega), Or.inl rfl⟩,
      by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega,
      by dsimp; omega, by dsimp; omega, fun _ ↦ ⟨rfl, rfl⟩⟩

private lemma linEdge_L_ne_of_y_lt {n m : ℕ} (hmn : 2 * m < n) {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)}
    (h1 : CombEdgeLin n m e₁) (h2 : CombEdgeLin n m e₂) (hy : e₁.1.2 < e₂.1.2) :
    2 * e₁.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e₁.1.2 ≠
      2 * e₂.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e₂.1.2 := by
  intro hL; set β : ℤ := 2 * (n : ℤ) - 2 * m - 1; have hβ : 1 ≤ β := by omega
  have hdiff : 2 * (e₁.1.1 - e₂.1.1) = β * (e₂.1.2 - e₁.1.2) := by linarith
  by_cases h1d : e₂.1.2 - e₁.1.2 = 1
  · rw [h1d, mul_one] at hdiff; dsimp only [β] at hdiff; omega
  · have h2d : 2 ≤ e₂.1.2 - e₁.1.2 := by omega
    have hmul : 2 * β ≤ β * (e₂.1.2 - e₁.1.2) := by nlinarith
    have h2β : 2 * β ≤ 2 * (e₁.1.1 - e₂.1.1) := by linarith
    dsimp only [β] at h2β; have := h1.hx1; have := h1.hxn; have := h2.hx1; have := h2.hxn; omega

private lemma linEdge_eq_of_L_eq {n m : ℕ} (hmn : 2 * m < n) {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)}
    (h1 : CombEdgeLin n m e₁) (h2 : CombEdgeLin n m e₂)
    (hL : 2 * e₁.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e₁.1.2 =
      2 * e₂.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e₂.1.2) : e₁.1 = e₂.1 := by
  rcases lt_trichotomy e₁.1.2 e₂.1.2 with hy | hy | hy
  · exact absurd hL (linEdge_L_ne_of_y_lt hmn h1 h2 hy)
  · rw [hy] at hL; ext <;> [linarith; exact hy]
  · exact absurd hL.symm (linEdge_L_ne_of_y_lt hmn h2 h1 hy)

private lemma linEdge_step2_no_adj {n m : ℕ} (hmn : 2 * m < n) {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)}
    (h1 : CombEdgeLin n m e₁) (h2 : CombEdgeLin n m e₂)
    (h2s : 2 * e₂.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e₂.1.2 =
      2 * e₂.2.1 + (2 * (n : ℤ) - 2 * m - 1) * e₂.2.2 + 2 ∧
      ((m : ℤ) + 1 ≤ e₂.1.1 ∨ e₂.1.2 = 2) ∧ (e₂.1.2 = n ∨ e₂.1.1 ≤ (n : ℤ) - m)) :
    2 * e₁.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e₁.1.2 ≠
      2 * e₂.1.1 + (2 * (n : ℤ) - 2 * m - 1) * e₂.1.2 - 1 := by
  intro heq; set β : ℤ := 2 * (n : ℤ) - 2 * m - 1; have hβ : 1 ≤ β := by omega
  have hdiff : 2 * (e₂.1.1 - e₁.1.1) = β * (e₁.1.2 - e₂.1.2) + 1 := by linarith
  have hy_ne : e₁.1.2 ≠ e₂.1.2 := fun hy ↦ by rw [hy] at hdiff; omega
  rcases lt_or_gt_of_ne hy_ne with hlt | hlt
  · by_cases h1d : e₂.1.2 - e₁.1.2 = 1
    · rw [show e₁.1.2 - e₂.1.2 = -1 by omega] at hdiff; dsimp only [β] at hdiff
      rcases h2s.2.1 with hxm | hy2
      · have hxn : e₁.1.1 = n := by have := h1.hxn; omega
        have := (h1.hbot hxn).1; have := h2.hy1n; omega
      · have := h1.hy1; omega
    · have h2d : 2 ≤ e₂.1.2 - e₁.1.2 := by omega
      have hmul : 2 * β ≤ β * (e₂.1.2 - e₁.1.2) := by nlinarith
      have h2β : 2 * β - 1 ≤ 2 * (e₁.1.1 - e₂.1.1) := by linarith
      dsimp only [β] at h2β; have := h1.hx1; have := h1.hxn; have := h2.hx1; have := h2.hxn; omega
  · by_cases h1d : e₁.1.2 - e₂.1.2 = 1
    · rw [h1d] at hdiff; dsimp only [β] at hdiff
      rcases h2s.2.2 with hyn | hxm
      · have := h1.hy1n; omega
      · have := h1.hx1; omega
    · have h2d : 2 ≤ e₁.1.2 - e₂.1.2 := by omega
      have hmul : 2 * β ≤ β * (e₁.1.2 - e₂.1.2) := by nlinarith
      have h2β : 2 * β + 1 ≤ 2 * (e₂.1.1 - e₁.1.1) := by linarith
      dsimp only [β] at h2β; have := h1.hx1; have := h1.hxn; have := h2.hx1; have := h2.hxn; omega

private lemma linEdge_nocross {n m : ℕ} (hmn : 2 * m < n) {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)}
    (h1 : CombEdgeLin n m e₁) (h2 : CombEdgeLin n m e₂) (hne : e₁.1 ≠ e₂.1) :
    ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  let β : ℤ := 2 * (n : ℤ) - 2 * m - 1; let L : ℤ × ℤ → ℤ := fun p ↦ 2 * p.1 + β * p.2
  have hsep : ∀ {a b : (ℤ × ℤ) × (ℤ × ℤ)},
      CombEdgeLin n m a → CombEdgeLin n m b → L a.1 < L b.1 → L a.1 ≤ L b.2 :=
    fun {a b} ha hb hlt ↦ by
      rcases hb.hstep with h1s | h2s
      · have : L b.2 = L b.1 - 1 := by dsimp [L]; linarith
        omega
      · have hne1 : L a.1 ≠ L b.1 - 1 := linEdge_step2_no_adj hmn ha hb h2s
        have : L b.2 = L b.1 - 2 := by dsimp [L]; linarith
        omega
  have ha_le : ∀ e, CombEdgeLin n m e → L e.2 ≤ L e.1 := fun e he ↦ by
    rcases he.hstep with h | h <;> dsimp [L] <;> linarith
  have hneL : L e₁.1 ≠ L e₂.1 := fun h ↦ hne (linEdge_eq_of_L_eq hmn h1 h2 h)
  rcases lt_or_gt_of_ne hneL with hlt | hlt
  · have h12 : L e₁.1 ≤ L e₂.2 := hsep h1 h2 hlt
    have h21 : L e₂.2 ≤ L e₂.1 := ha_le e₂ h2
    have h11 : L e₁.2 ≤ L e₁.1 := ha_le e₁ h1
    exact not_latticeSegmentsCross_of_linear_le 2 β (Or.inl (by decide))
      ((max_le le_rfl h11).trans (le_min (h12.trans h21) h12))
  · have h12 : L e₂.1 ≤ L e₁.2 := hsep h2 h1 hlt
    have h21 : L e₁.2 ≤ L e₁.1 := ha_le e₁ h1
    have h11 : L e₂.2 ≤ L e₂.1 := ha_le e₂ h2
    exact fun hc ↦ not_latticeSegmentsCross_of_linear_le 2 β (Or.inl (by decide))
      ((max_le le_rfl h11).trans (le_min (h12.trans h21) h12)) (latticeSegmentsCross_symm hc)

private lemma combEdge_nocross {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    {e₁ e₂ : (ℤ × ℤ) × (ℤ × ℤ)} (hc₁ : CombEdgeClass n m e₁) (hc₂ : CombEdgeClass n m e₂)
    (hne : e₁.1 ≠ e₂.1) : ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 := by
  have hright : ∀ {a : (ℤ × ℤ) × (ℤ × ℤ)} {y : ℤ}, CombEdgeLin n m a →
      1 ≤ y → y ≤ (n : ℤ) - 1 → ¬ LatticeSegmentsCross a.1 a.2 ((n : ℤ), y) ((n : ℤ), y + 1) :=
    fun {a} {y} h1 _ hy2 ↦ by
      by_cases hx : a.1.1 = n
      · have hbot := h1.hbot hx
        exact not_latticeSegmentsCross_of_y_ge
          (le_min (max_le (by dsimp; omega) (by dsimp; omega))
            (max_le (by dsimp; omega) (by dsimp; omega)))
      · exact not_latticeSegmentsCross_of_x_le
          (le_min (max_le (by have := h1.hxn; dsimp; omega) (by have := h1.hx2n; dsimp; omega))
            (max_le (by have := h1.hxn; dsimp; omega) (by have := h1.hx2n; dsimp; omega)))
  rcases combEdge_linear_val hm hmn hc₁ with
      h1 | ⟨x₁, hx1₁, hx1₂, rfl⟩ | ⟨y₁, hy1₁, hy1₂, rfl⟩ | rfl <;>
    rcases combEdge_linear_val hm hmn hc₂ with
      h2 | ⟨x₂, hx2₁, hx2₂, rfl⟩ | ⟨y₂, hy2₁, hy2₂, rfl⟩ | rfl
  · exact linEdge_nocross hmn h1 h2 hne
  · exact not_latticeSegmentsCross_of_y_ge (by have := h1.hy1; have := h1.hy2; dsimp; omega)
  · exact hright h1 hy2₁ hy2₂
  · exact not_latticeSegmentsCross_of_y_ge (by have := h1.hy1; have := h1.hy2; dsimp; omega)
  · exact not_latticeSegmentsCross_of_y_le (by have := h2.hy1; have := h2.hy2; dsimp; omega)
  · rcases lt_or_gt_of_ne (show x₁ ≠ x₂ from fun hx ↦ hne (by simp [hx])) with hlt | hlt
    · exact not_latticeSegmentsCross_of_x_le (by dsimp; omega)
    · exact not_latticeSegmentsCross_of_x_ge (by dsimp; omega)
  · exact not_latticeSegmentsCross_of_y_le (by dsimp; omega)
  · exact not_latticeSegmentsCross_of_y_le (by dsimp; omega)
  · exact fun hc ↦ hright h2 hy1₁ hy1₂ (latticeSegmentsCross_symm hc)
  · exact not_latticeSegmentsCross_of_y_ge (by dsimp; omega)
  · rcases lt_or_gt_of_ne (show y₁ ≠ y₂ from fun hy ↦ hne (by simp [hy])) with hlt | hlt
    · exact not_latticeSegmentsCross_of_y_le (by dsimp; omega)
    · exact not_latticeSegmentsCross_of_y_ge (by dsimp; omega)
  · exact not_latticeSegmentsCross_of_x_ge (by dsimp; omega)
  · exact not_latticeSegmentsCross_of_y_le (by have := h2.hy1; have := h2.hy2; dsimp; omega)
  · exact not_latticeSegmentsCross_of_y_ge (by dsimp; omega)
  · exact not_latticeSegmentsCross_of_x_le (by dsimp; omega)
  · exact absurd rfl hne

theorem combVertices_edges_primitive {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) :
    ∀ e ∈ cycleEdges (combVertices n m), IsPrimitiveStep e.1 e.2 :=
  fun _ he ↦ isPrimitiveStep_of_combEdge (combVertices_edges_classified hm hmn he)

theorem combVertices_edges_nocross {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) :
    ∀ e₁ ∈ cycleEdges (combVertices n m), ∀ e₂ ∈ cycleEdges (combVertices n m),
      e₁.1 ≠ e₂.1 → ¬ LatticeSegmentsCross e₁.1 e₁.2 e₂.1 e₂.2 :=
  fun _ he₁ _ he₂ hne ↦ combEdge_nocross hm hmn
    (combVertices_edges_classified hm hmn he₁) (combVertices_edges_classified hm hmn he₂) hne

theorem isGridPolygon_combPolygon {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n)
    (hlen : (combVertices n m).length = n * n) :
    IsGridPolygon n (combPolygon n m hlen) :=
  isGridPolygon_listToCycle (by nlinarith) (combVertices n m) hlen
    (combVertices_nodup hm hmn) (combVertices_mem_gridFinset hm hmn)
    (combVertices_edges_primitive hm hmn) (combVertices_edges_nocross hm hmn)

/-! ### Exact squared edge-length sum and `seqA` lower bound -/

theorem cycleSqSum_combVertices {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) :
    cycleSqSum (combVertices n m) = combFormula n m := by
  obtain ⟨_, hneS, hheadS, hlastS, hsumS⟩ := combStrips_props hm hmn
  obtain ⟨hneBL, hneB, hneR, hneT, hheadBL, hlastBL, hheadB, hlastB, hheadR, hlastR,
    hheadT, hlastT⟩ := combBorder_endpoints n m hm hmn
  have hne1 : combStrips n m ++ combBottomLeft n m ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hneBL
  have hne2 : combStrips n m ++ combBottomLeft n m ++ combBottom n ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hneB
  have hne3 : combStrips n m ++ combBottomLeft n m ++ combBottom n ++ combRight n ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hneR
  have hneV' : combStrips n m ++ combBottomLeft n m ++ combBottom n ++ combRight n ++
      combTop n m ≠ [] := List.append_ne_nil_of_right_ne_nil _ hneT
  have hneV : combVertices n m ≠ [] := by rwa [combVertices_def]
  have hsumBL : chainSqSum (combBottomLeft n m) = n - m - 2 := by
    rw [combBottomLeft_def, chainSqSum_map_range _ _ fun j hj ↦ by
      simp only [edgeSqLen_def]
      rw [show ((((n - m - 1 - (j + 1) : ℕ) : ℤ) - ((n - m - 1 - j : ℕ) : ℤ)).natAbs) = 1 by
        omega]; simp]; omega
  have hsumB : chainSqSum (combBottom n) = n - 1 :=
    combBottom_def n ▸ chainSqSum_map_range _ _ fun _ _ ↦ by simp [edgeSqLen_def]
  have hsumR : chainSqSum (combRight n) = n - 2 := by
    rw [combRight_def, chainSqSum_map_range _ _ fun _ _ ↦ by simp [edgeSqLen_def]]; omega
  have hsumT : chainSqSum (combTop n m) = n - m - 2 := by
    rw [combTop_def, chainSqSum_map_range _ _ fun j hj ↦ by
      simp only [edgeSqLen_def]
      rw [show ((((n - 1 - (j + 1) : ℕ) : ℤ) - ((n - 1 - j : ℕ) : ℤ)).natAbs) = 1 by omega]
      simp]; omega
  have he1 : edgeSqLen ((combStrips n m).getLast hneS, (combBottomLeft n m).head hneBL) = 1 := by
    rw [hlastS, hheadBL]; simp only [edgeSqLen_def]
    rw [show ((((n - m - 1 : ℕ) : ℤ) - ((n - m : ℕ) : ℤ)).natAbs) = 1 by omega]; simp
  have he2 : edgeSqLen ((combBottomLeft n m).getLast hneBL, (combBottom n).head hneB) = 1 := by
    rw [hlastBL, hheadB]; simp [edgeSqLen_def]
  have he3 : edgeSqLen ((combBottom n).getLast hneB, (combRight n).head hneR) = 1 := by
    rw [hlastB, hheadR]; simp [edgeSqLen_def]
  have he4 : edgeSqLen ((combRight n).getLast hneR, (combTop n m).head hneT) = 1 := by
    rw [hlastR, hheadT]; simp only [edgeSqLen_def]
    rw [show ((((n - 1 : ℕ) : ℤ) - (n : ℤ)).natAbs) = 1 by omega]; simp
  have he5 : edgeSqLen ((combTop n m).getLast hneT, (combStrips n m).head hneS) = 1 := by
    rw [hlastT, hheadS]; simp only [edgeSqLen_def]
    rw [show (((m : ℤ) - ((m + 1 : ℕ) : ℤ)).natAbs) = 1 by omega]; simp
  rw [cycleSqSum_eq_of_ne_nil hneV, getLast_eq_of_eq (combVertices_def n m) hneV hneV',
    List.getLast_append_of_ne_nil hneV' hneT, head_eq_of_eq (combVertices_def n m) hneV hneV',
    List.head_append_of_ne_nil hne3, List.head_append_of_ne_nil hne2,
    List.head_append_of_ne_nil hne1, List.head_append_of_ne_nil hneS, he5,
    combVertices_def, chainSqSum_append _ _ hne3 hneT, chainSqSum_append _ _ hne2 hneR,
    chainSqSum_append _ _ hne1 hneB, chainSqSum_append _ _ hneS hneBL,
    List.getLast_append_of_ne_nil hne3 hneR, List.getLast_append_of_ne_nil hne2 hneB,
    List.getLast_append_of_ne_nil hne1 hneBL, he1, he2, he3, he4,
    hsumS, hsumBL, hsumB, hsumR, hsumT, combFormula_def]
  rw [show 4 * n - 2 * m - 2 = (n - m - 2) + (n - 1) + (n - 2) + (n - m - 2) + 5 by omega]; ring

theorem combFormula_le_seqA {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) :
    combFormula n m ≤ seqA n := by
  rw [← cycleSqSum_combVertices hm hmn]
  exact cycleSqSum_le_seqA (by nlinarith) (combVertices n m) (combVertices_length hm hmn)
    (combVertices_nodup hm hmn) (combVertices_mem_gridFinset hm hmn)
    (combVertices_edges_primitive hm hmn) (combVertices_edges_nocross hm hmn)

/-! ### Maximization and asymptotic lower bounds (Eq. (2)) -/

theorem theta_mul_one_sub_sq_le {θ : ℝ} (_h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    θ * (1 - θ) ^ 2 ≤ 4 / 27 := by
  have hdiff : (4 / 27 : ℝ) - θ * (1 - θ) ^ 2 = (3 * θ - 1) ^ 2 * (4 - 3 * θ) / 27 := by ring
  have h4 : 0 ≤ 4 - 3 * θ := by linarith
  have hpos : 0 ≤ (3 * θ - 1) ^ 2 * (4 - 3 * θ) / 27 := by positivity
  linarith

theorem one_third_mul_one_sub_sq : (1 / 3 : ℝ) * (1 - 1 / 3) ^ 2 = 4 / 27 := by norm_num

theorem isMaxOn_theta_mul_one_sub_sq :
    IsMaxOn (fun θ : ℝ ↦ θ * (1 - θ) ^ 2) (Set.Ioo 0 (1 / 2)) (1 / 3) := fun _ hθ ↦ by
  change _ ≤ (1 / 3 : ℝ) * (1 - 1 / 3) ^ 2
  rw [one_third_mul_one_sub_sq]; exact theta_mul_one_sub_sq_le hθ.1.le hθ.2.le

private lemma combFormula_cast_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m < n) :
    (combFormula n m : ℝ) =
      (((n : ℝ) - m) ^ 2 + 1) * ((m : ℝ) - 1) * ((n : ℝ) - 2) +
        (((n : ℝ) - m - 1) ^ 2 + 1) * (m : ℝ) * ((n : ℝ) - 2) +
        ((n : ℝ) - 2 * m) * ((n : ℝ) - 3) + (4 * (n : ℝ) - 2 * m - 2) := by
  have hZ : (combFormula n m : ℤ) =
      (((n : ℤ) - m) ^ 2 + 1) * ((m : ℤ) - 1) * ((n : ℤ) - 2) +
        (((n : ℤ) - m - 1) ^ 2 + 1) * (m : ℤ) * ((n : ℤ) - 2) +
        ((n : ℤ) - 2 * m) * ((n : ℤ) - 3) + (4 * (n : ℤ) - (2 * m + 2)) := by
    rw [combFormula_def, show 4 * n - 2 * m - 2 = 4 * n - (2 * m + 2) by omega]
    zify [show m ≤ n by omega, hm, show 2 ≤ n by omega, show 1 ≤ n - m by omega,
      show 2 * m ≤ n by omega, show 3 ≤ n by omega, show 2 * m + 2 ≤ 4 * n by omega]
  calc (combFormula n m : ℝ) = ((combFormula n m : ℤ) : ℝ) := by simp
    _ = _ := by rw [hZ]; push_cast; ring

private lemma combTerm4_diff_le {n m θ : ℝ} (hn : 3 ≤ n) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2)
    (hm0 : 0 ≤ m) (hmn : m ≤ n) (hmθ : m ≤ θ * n) (hθm : θ * n ≤ m + 1) :
    |2 * (n - m) ^ 2 * m * n - 2 * n ^ 4 * (1 - θ) ^ 2 * θ| ≤ 10 * n ^ 3 := by
  let δ : ℝ := θ * n - m
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hsub : 2 * (n - m) ^ 2 * m * n - 2 * n ^ 4 * (1 - θ) ^ 2 * θ =
      2 * n * (δ * (2 * n - 2 * θ * n + δ) * m - ((1 - θ) * n) ^ 2 * δ) := by dsimp [δ]; ring
  have hpos1 : 0 ≤ 2 * n - 2 * θ * n + δ := by nlinarith
  have hA_nn : 0 ≤ δ * (2 * n - 2 * θ * n + δ) * m := by positivity
  have hA_le : δ * (2 * n - 2 * θ * n + δ) * m ≤ 3 * n ^ 2 := by
    have h2' : (2 * n - 2 * θ * n + δ) * m ≤ (2 * n + 1) * n :=
      mul_le_mul (by nlinarith) hmn hm0 (by linarith)
    have h3' : δ * ((2 * n - 2 * θ * n + δ) * m) ≤ 1 * ((2 * n + 1) * n) :=
      mul_le_mul hδ1 h2' (mul_nonneg hpos1 hm0) zero_le_one
    linarith [show δ * (2 * n - 2 * θ * n + δ) * m = δ * ((2 * n - 2 * θ * n + δ) * m) by ring,
      show (2 * n + 1) * n ≤ 3 * n ^ 2 by nlinarith]
  have h1θ : (1 - θ) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 - θ := by linarith
    have : 1 - θ ≤ 1 := by linarith
    nlinarith
  have hB_nn : 0 ≤ ((1 - θ) * n) ^ 2 * δ := by positivity
  have hB_le : ((1 - θ) * n) ^ 2 * δ ≤ n ^ 2 := by
    have hmul : (1 - θ) ^ 2 * n ^ 2 ≤ 1 * n ^ 2 := mul_le_mul_of_nonneg_right h1θ (sq_nonneg _)
    have hsq : ((1 - θ) * n) ^ 2 ≤ n ^ 2 := by
      linarith [show ((1 - θ) * n) ^ 2 = (1 - θ) ^ 2 * n ^ 2 by ring]
    exact (mul_le_mul hsq hδ1 hδ0 (sq_nonneg _)).trans_eq (mul_one _)
  have hinner : |δ * (2 * n - 2 * θ * n + δ) * m - ((1 - θ) * n) ^ 2 * δ| ≤ 5 * n ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by ring)

theorem combFormula_asymptotic {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 2) :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |(combFormula n ⌊θ * (n : ℝ)⌋₊ : ℝ) - 2 * (n : ℝ) ^ 4 * (1 - θ) ^ 2 * θ| ≤
        C * (n : ℝ) ^ 3 := by
  refine ⟨30, fun n hn ↦ ?_⟩; set m : ℕ := ⌊θ * (n : ℝ)⌋₊
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_le : (m : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (by positivity)
  have hlt_m1 : θ * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2mn : 2 * m < n := by exact_mod_cast (by nlinarith : (2 * m : ℝ) < (n : ℝ))
  have h1θ : (1 - θ) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 - θ := by linarith
    have : 1 - θ ≤ 1 := by linarith
    nlinarith
  by_cases hm0 : m = 0
  · have hθn : θ * (n : ℝ) < 1 := by simpa [hm0] using hlt_m1
    have hval : (combFormula n m : ℝ) = (n : ℝ) * ((n : ℝ) - 3) + (4 * (n : ℝ) - 2) := by
      have hZ : ((combFormula n m : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 3) + (4 * (n : ℤ) - 2) := by
        rw [combFormula_def, hm0]
        simp only [Nat.sub_zero, Nat.zero_sub, mul_zero, zero_mul, zero_add]
        zify [hn, show 2 ≤ 4 * n by omega]
      exact_mod_cast hZ
    have hmul : (n : ℝ) ^ 4 * θ ≤ (n : ℝ) ^ 3 :=
      (show (n : ℝ) ^ 4 * θ = (n : ℝ) ^ 3 * (θ * (n : ℝ)) by ring).symm ▸
        (mul_le_mul_of_nonneg_left hθn.le (by positivity)).trans_eq (mul_one _)
    have h3 : 2 * (n : ℝ) ^ 4 * (1 - θ) ^ 2 * θ ≤ 2 * (n : ℝ) ^ 3 := by
      linarith [mul_le_mul hmul h1θ (by positivity) (by positivity)]
    have h2 : 0 ≤ 2 * (n : ℝ) ^ 4 * (1 - θ) ^ 2 * θ := by positivity
    have h4 : (0 : ℝ) ≤ (combFormula n m : ℝ) := Nat.cast_nonneg _
    have h5 : (combFormula n m : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by rw [hval]; nlinarith
    rw [abs_le]; constructor <;> linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast show m ≤ n by omega
    have h2m_le_n : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast show 2 * m ≤ n by omega
    have hdiff1 : |(((n : ℝ) - m) ^ 2 + 1) * ((m : ℝ) - 1) * ((n : ℝ) - 2) -
        ((n : ℝ) - m) ^ 2 * (m : ℝ) * (n : ℝ)| ≤ 5 * (n : ℝ) ^ 3 := by
      have hid : (((n : ℝ) - m) ^ 2 + 1) * ((m : ℝ) - 1) * ((n : ℝ) - 2) -
          ((n : ℝ) - m) ^ 2 * (m : ℝ) * (n : ℝ) =
          -((n : ℝ) - m) ^ 2 * (2 * (m : ℝ) + (n : ℝ) - 2) + ((m : ℝ) - 1) * ((n : ℝ) - 2) := by
        ring
      have hsq : ((n : ℝ) - m) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have hbd : ((n : ℝ) - m) ^ 2 * (2 * (m : ℝ) + (n : ℝ) - 2) ≤ 3 * (n : ℝ) ^ 3 :=
        (mul_le_mul hsq (by linarith : 2 * (m : ℝ) + n - 2 ≤ 3 * n) (by linarith) (by positivity)
          ).trans_eq (by ring)
      have hbd_nn : 0 ≤ ((n : ℝ) - m) ^ 2 * (2 * (m : ℝ) + (n : ℝ) - 2) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      rw [hid, abs_le]; constructor <;> nlinarith
    have hdiff2 : |(((n : ℝ) - m - 1) ^ 2 + 1) * (m : ℝ) * ((n : ℝ) - 2) -
        ((n : ℝ) - m) ^ 2 * (m : ℝ) * (n : ℝ)| ≤ 6 * (n : ℝ) ^ 3 := by
      have hid : (((n : ℝ) - m - 1) ^ 2 + 1) * (m : ℝ) * ((n : ℝ) - 2) -
          ((n : ℝ) - m) ^ 2 * (m : ℝ) * (n : ℝ) =
          -2 * ((n : ℝ) - m) ^ 2 * (m : ℝ) - 2 * ((n : ℝ) - m) * (m : ℝ) * ((n : ℝ) - 2) +
            2 * (m : ℝ) * ((n : ℝ) - 2) := by ring
      have ha : 0 ≤ (n : ℝ) - m := by linarith
      have ha2 : ((n : ℝ) - m) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      rw [hid, abs_le]; constructor <;> nlinarith
    have hdiff3 : |((n : ℝ) - 2 * m) * ((n : ℝ) - 3) + (4 * (n : ℝ) - 2 * m - 2)| ≤
        5 * (n : ℝ) ^ 3 := by
      have : 0 ≤ ((n : ℝ) - 2 * m) * ((n : ℝ) - 3) := by nlinarith
      have : ((n : ℝ) - 2 * m) * ((n : ℝ) - 3) ≤ (n : ℝ) ^ 2 := by nlinarith
      have : (n : ℝ) ^ 2 + 4 * (n : ℝ) ≤ 5 * (n : ℝ) ^ 3 := by nlinarith
      rw [abs_le]; constructor <;> linarith
    have hdiff4 := combTerm4_diff_le hnR h0.le h1.le hm_nn hm_le_n hm_le hlt_m1.le
    have htot : (combFormula n m : ℝ) - 2 * (n : ℝ) ^ 4 * (1 - θ) ^ 2 * θ =
        ((((n : ℝ) - m) ^ 2 + 1) * ((m : ℝ) - 1) * ((n : ℝ) - 2) -
          ((n : ℝ) - m) ^ 2 * (m : ℝ) * (n : ℝ)) +
        ((((n : ℝ) - m - 1) ^ 2 + 1) * (m : ℝ) * ((n : ℝ) - 2) -
          ((n : ℝ) - m) ^ 2 * (m : ℝ) * (n : ℝ)) +
        (((n : ℝ) - 2 * m) * ((n : ℝ) - 3) + (4 * (n : ℝ) - 2 * m - 2)) +
        (2 * ((n : ℝ) - m) ^ 2 * (m : ℝ) * (n : ℝ) - 2 * (n : ℝ) ^ 4 * (1 - θ) ^ 2 * θ) := by
      rw [combFormula_cast_eq hm1 h2mn]; ring
    rw [htot, abs_le]; rw [abs_le] at hdiff1 hdiff2 hdiff3 hdiff4; constructor <;> linarith

theorem tendsto_combFormula_div_pow_four {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1 / 2) :
    Filter.Tendsto (fun n : ℕ ↦ (combFormula n ⌊θ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ^ 4)
      Filter.atTop (nhds (2 * (1 - θ) ^ 2 * θ)) := by
  obtain ⟨C, hC⟩ := combFormula_asymptotic h0 h1; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun n : ℕ ↦ |C| / (n : ℝ)) Filter.atTop (nhds 0))
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast show 0 < n by omega
  have heq : (combFormula n ⌊θ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ^ 4 - 2 * (1 - θ) ^ 2 * θ =
      ((combFormula n ⌊θ * (n : ℝ)⌋₊ : ℝ) - 2 * (n : ℝ) ^ 4 * (1 - θ) ^ 2 * θ) /
        (n : ℝ) ^ 4 := by field_simp [hnpos.ne']
  rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos (pow_pos hnpos 4)]
  calc |(combFormula n ⌊θ * (n : ℝ)⌋₊ : ℝ) - 2 * (n : ℝ) ^ 4 * (1 - θ) ^ 2 * θ| / (n : ℝ) ^ 4
      ≤ (C * (n : ℝ) ^ 3) / (n : ℝ) ^ 4 := div_le_div_of_nonneg_right (hC n hn) (by positivity)
    _ ≤ (|C| * (n : ℝ) ^ 3) / (n : ℝ) ^ 4 := by gcongr; exact le_abs_self C
    _ = |C| / (n : ℝ) := by field_simp [hnpos.ne']

theorem liminf_seqA_div_pow_four_ge :
    (8 / 27 : ℝ) ≤ Filter.liminf (fun n : ℕ ↦ (seqA n : ℝ) / (n : ℝ) ^ 4) Filter.atTop := by
  have hlim := tendsto_combFormula_div_pow_four (θ := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  rw [show 2 * (1 - (1 / 3 : ℝ)) ^ 2 * (1 / 3 : ℝ) = (8 / 27 : ℝ) by norm_num] at hlim
  have hfl_eq : ∀ n : ℕ, ⌊(1 / 3 : ℝ) * (n : ℝ)⌋₊ = n / 3 := fun n ↦ by
    have h1 : ((n / 3 : ℕ) : ℝ) * 3 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 3
    have h2 : (n : ℝ) < ((n / 3 + 1 : ℕ) : ℝ) * 3 := by
      exact_mod_cast (by omega : n < (n / 3 + 1) * 3)
    rw [Nat.floor_eq_iff (by positivity)]; push_cast at h2; constructor <;> linarith
  have hlim' := hlim.congr fun n ↦ by rw [hfl_eq n]
  have h_le : ∀ᶠ n in Filter.atTop,
      (combFormula n (n / 3) : ℝ) / (n : ℝ) ^ 4 ≤ (seqA n : ℝ) / (n : ℝ) ^ 4 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast combFormula_le_seqA (by omega : 1 ≤ n / 3) (by omega : 2 * (n / 3) < n))
      (by positivity)
  have hbd_lower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ (combFormula n (n / 3) : ℝ) / (n : ℝ) ^ 4) :=
    Filter.isBoundedUnder_of ⟨(0 : ℝ), fun n ↦
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) 4)⟩
  have hseq_ub : ∀ n : ℕ, (seqA n : ℝ) / (n : ℝ) ^ 4 ≤ 2 := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have hA_le : seqA n ≤ 2 * (n * n) * (n * n) :=
        seqA_le_of_forall fun L hL ↦ by
          obtain ⟨m, hm, hle⟩ := hL.exists_nat_sqEdgeSum_le; rw [← hm]; exact_mod_cast hle
      have hA_R : (seqA n : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by
        have : ((seqA n : ℕ) : ℝ) ≤ ((2 * (n * n) * (n * n) : ℕ) : ℝ) := by exact_mod_cast hA_le
        push_cast at this; linarith [show 2 * ((n : ℝ) * n) * (n * n) = 2 * (n : ℝ) ^ 4 by ring]
      exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) 4)).mpr hA_R
  have hliminf := Filter.liminf_le_liminf h_le hbd_lower
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop hseq_ub)
  rwa [hlim'.liminf_eq] at hliminf

theorem combFormula_one_third_refined :
    ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
      |(combFormula n (n / 3) : ℝ) - ((8 / 27 : ℝ) * (n : ℝ) ^ 4 - (40 / 27 : ℝ) * (n : ℝ) ^ 3)| ≤
        C * (n : ℝ) ^ 2 := by
  refine ⟨20, fun n hn ↦ ?_⟩; set m : ℕ := n / 3; set r : ℕ := n % 3
  have hm1 : 1 ≤ m := by omega
  have hmn : 2 * m < n := by omega
  have hmR : (m : ℝ) = ((n : ℝ) - (r : ℝ)) / 3 := by
    have hnrR : (n : ℝ) = 3 * (m : ℝ) + (r : ℝ) := by exact_mod_cast (Nat.div_add_mod n 3).symm
    linarith
  have hid :
      27 * ((combFormula n m : ℝ) - ((8 / 27 : ℝ) * (n : ℝ) ^ 4 - (40 / 27 : ℝ) * (n : ℝ) ^ 3)) =
        (-6 * (r : ℝ) ^ 2 - 6 * (r : ℝ) + 84) * (n : ℝ) ^ 2 +
          (-2 * (r : ℝ) ^ 3 + 15 * (r : ℝ) ^ 2 + 3 * (r : ℝ) - 18) * (n : ℝ) +
          (4 * (r : ℝ) ^ 3 - 6 * (r : ℝ) ^ 2 + 18 * (r : ℝ)) := by
    rw [combFormula_cast_eq hm1 hmn, hmR]; ring
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hr2 : (r : ℝ) ≤ 2 := by exact_mod_cast show r ≤ 2 by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_r : (r : ℝ) ^ 2 ≤ 4 := by nlinarith
  have hcb_r : (r : ℝ) ^ 3 ≤ 8 := by nlinarith
  have hr3_nn : (0 : ℝ) ≤ (r : ℝ) ^ 3 := by positivity
  have hc2 : |(-6 * (r : ℝ) ^ 2 - 6 * (r : ℝ) + 84)| ≤ 120 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (r : ℝ)]
  have hc1 : |(-2 * (r : ℝ) ^ 3 + 15 * (r : ℝ) ^ 2 + 3 * (r : ℝ) - 18)| ≤ 100 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (r : ℝ)]
  have hc0 : |(4 * (r : ℝ) ^ 3 - 6 * (r : ℝ) ^ 2 + 18 * (r : ℝ))| ≤ 100 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg (r : ℝ)]
  have h1 : |(-6 * (r : ℝ) ^ 2 - 6 * (r : ℝ) + 84) * (n : ℝ) ^ 2| ≤ 120 * (n : ℝ) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))]
    exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg (n : ℝ))
  have h2 : |(-2 * (r : ℝ) ^ 3 + 15 * (r : ℝ) ^ 2 + 3 * (r : ℝ) - 18) * (n : ℝ)| ≤
      100 * (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ))]
    exact mul_le_mul_of_nonneg_right hc1 (by linarith)
  have hbd27 :
      |27 * ((combFormula n m : ℝ) - ((8 / 27 : ℝ) * (n : ℝ) ^ 4 - (40 / 27 : ℝ) * (n : ℝ) ^ 3))| ≤
        540 * (n : ℝ) ^ 2 := by
    rw [hid]
    have h2' : 100 * (n : ℝ) ≤ 40 * (n : ℝ) ^ 2 := by nlinarith
    have h0' : 100 ≤ 20 * (n : ℝ) ^ 2 := by nlinarith
    have htri := abs_add_le
      ((-6 * (r : ℝ) ^ 2 - 6 * (r : ℝ) + 84) * (n : ℝ) ^ 2 +
        (-2 * (r : ℝ) ^ 3 + 15 * (r : ℝ) ^ 2 + 3 * (r : ℝ) - 18) * (n : ℝ))
      (4 * (r : ℝ) ^ 3 - 6 * (r : ℝ) ^ 2 + 18 * (r : ℝ))
    have htri' := abs_add_le
      ((-6 * (r : ℝ) ^ 2 - 6 * (r : ℝ) + 84) * (n : ℝ) ^ 2)
      ((-2 * (r : ℝ) ^ 3 + 15 * (r : ℝ) ^ 2 + 3 * (r : ℝ) - 18) * (n : ℝ))
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27)] at hbd27; linarith

end Papers.arxiv_2311_03011
