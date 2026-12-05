module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasish Pattanayak, Andrzej Pelc,
   "Deterministic Treasure Hunt and Rendezvous in Arbitrary Connected Graphs", arXiv:2310.01136,
   https://arxiv.org/abs/2310.01136. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01136.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# UTH Path Enumeration, Ordering, and Counting Bounds

Formalizes the finite path enumeration `Π(m, δ)`, phase type sets `Σ(j)`, total path ordering
`(π₁*, π₂*, ...)` of Section 2 (`main.tex:326-358`) and Section 3 (`main.tex:451-456`), and the
exact cardinality and cumulative traversal bounds used in Theorem 2.1 and Theorem 3.1.

As recorded in `Papers/arxiv_2310_01136/README.md` (`## Formalization Notes`), we formalize both
the repaired `x ≥ 1` enumeration (matching `main.tex:337, 383`) and the literal `x ≥ 2` variant
(`typesOfValLiteral`, `pathsUpToValLiteral`, matching `main.tex:326, 338, 351`).

## Main definitions

- `Papers.arxiv_2310_01136.ListLexLt`, `PairLexLt`, `UthLt`: Lexicographic and 3-clause UTH
  strict orders (`main.tex:453-456`).
- `Papers.arxiv_2310_01136.pathsOfType`: Lexicographically sorted list `Π(m, δ)` of all port
  sequences of type `(m, δ)`.
- `Papers.arxiv_2310_01136.typesOfVal`, `phasePaths`, `pathsUpToVal`: Phase-by-phase UTH
  enumeration for `x ≥ 1, y ≥ 1` (and literal `x ≥ 2` variants).
- `Papers.arxiv_2310_01136.uthPath`, `uthIndex`: Computable bijection between `ℕ` and nonempty
  positive port sequences in UTH order.

## Main results

- `Papers.arxiv_2310_01136.pathsOfType_length`: `|Π(m, δ)| = m^δ - (m - 1)^δ`.
- `Papers.arxiv_2310_01136.sum_traversal_cost_pathsUpToVal_le`: Cumulative traversal cost over
  all paths of value `≤ W` is at most `2 * W` (strictly `< 2 * W` for `W ≥ 1`).
- `Papers.arxiv_2310_01136.uthIndex_succ_lt_pairVal`: 1-based UTH index `k* < val(τ(π))`.
- `Papers.arxiv_2310_01136.length_le_uthIndex_succ`: Path length `|π| ≤ k*`.
-/

public section

namespace Papers.arxiv_2310_01136

/-! ### Lexicographic and UTH strict orders -/

/-- Strict lexicographic order on lists of natural numbers. -/
public inductive ListLexLt : List ℕ → List ℕ → Prop
  | nil_cons (x : ℕ) (xs : List ℕ) : ListLexLt [] (x :: xs)
  | head {x y : ℕ} (h : x < y) (xs ys : List ℕ) : ListLexLt (x :: xs) (y :: ys)
  | tail {x : ℕ} {xs ys : List ℕ} (h : ListLexLt xs ys) : ListLexLt (x :: xs) (x :: ys)

public theorem listLexLt_irrefl (l : List ℕ) : ¬ ListLexLt l l := by
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | head hlt => exact Nat.lt_irrefl x hlt
    | tail h' => exact ih h'

public theorem listLexLt_trans {a b c : List ℕ} (h₁ : ListLexLt a b) (h₂ : ListLexLt b c) :
    ListLexLt a c := by
  induction h₁ generalizing c with
  | nil_cons x xs =>
    cases h₂ with
    | head _ _ ys => exact ListLexLt.nil_cons _ ys
    | tail _ => exact ListLexLt.nil_cons _ _
  | head hlt xs ys =>
    cases h₂ with
    | head hlt2 _ zs => exact ListLexLt.head (lt_trans hlt hlt2) xs zs
    | tail _ => exact ListLexLt.head hlt xs _
  | tail htail ih =>
    cases h₂ with
    | head hlt2 _ zs => exact ListLexLt.head hlt2 _ zs
    | tail htail2 => exact ListLexLt.tail (ih htail2)

/-- Strict lexicographic order on pairs `(m, δ)` of natural numbers. -/
public def PairLexLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

public theorem pairLexLt_irrefl (a : ℕ × ℕ) : ¬ PairLexLt a a := by
  unfold PairLexLt
  omega

/-- The 3-clause UTH strict total order on port sequences from Section 3 (`main.tex:453-456`):
first by `pairVal (pathType π)`, then lexicographically by `pathType π`, then lexicographically
by `π`. -/
public def UthLt (π₁ π₂ : List ℕ) : Prop :=
  pairVal (pathType π₁) < pairVal (pathType π₂) ∨
    (pairVal (pathType π₁) = pairVal (pathType π₂) ∧ PairLexLt (pathType π₁) (pathType π₂)) ∨
    (pathType π₁ = pathType π₂ ∧ ListLexLt π₁ π₂)

public theorem uthLt_of_pairVal_lt {π₁ π₂ : List ℕ}
    (h : pairVal (pathType π₁) < pairVal (pathType π₂)) : UthLt π₁ π₂ :=
  Or.inl h

public theorem uthLt_irrefl (π : List ℕ) : ¬ UthLt π π := by
  unfold UthLt
  rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
  · exact Nat.lt_irrefl _ h
  · exact pairLexLt_irrefl _ h
  · exact listLexLt_irrefl _ h

public theorem uthLt_trans {a b c : List ℕ} (h₁ : UthLt a b) (h₂ : UthLt b c) : UthLt a c := by
  unfold UthLt PairLexLt at *
  rcases h₁ with hv1 | ⟨hv1, hp1⟩ | ⟨ht1, hl1⟩
  · rcases h₂ with hv2 | ⟨hv2, _⟩ | ⟨ht2, _⟩
    · exact Or.inl (lt_trans hv1 hv2)
    · exact Or.inl (hv2 ▸ hv1)
    · exact Or.inl (by rw [← ht2]; exact hv1)
  · rcases h₂ with hv2 | ⟨hv2, hp2⟩ | ⟨ht2, _⟩
    · exact Or.inl (hv1 ▸ hv2)
    · refine Or.inr (Or.inl ⟨hv1.trans hv2, ?_⟩)
      rcases hp1 with h1 | ⟨h1, h2⟩
      · rcases hp2 with h3 | ⟨h3, _⟩
        · exact Or.inl (lt_trans h1 h3)
        · exact Or.inl (h3 ▸ h1)
      · rcases hp2 with h3 | ⟨h3, h4⟩
        · exact Or.inl (h1 ▸ h3)
        · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
    · exact Or.inr (Or.inl ⟨by rw [← ht2]; exact hv1, by rw [← ht2]; exact hp1⟩)
  · rcases h₂ with hv2 | ⟨hv2, hp2⟩ | ⟨ht2, hl2⟩
    · exact Or.inl (by rw [ht1]; exact hv2)
    · exact Or.inr (Or.inl ⟨by rw [ht1]; exact hv2, by rw [ht1]; exact hp2⟩)
    · exact Or.inr (Or.inr ⟨ht1.trans ht2, listLexLt_trans hl1 hl2⟩)

private theorem nodup_of_pairwise_irrefl {α : Type*} {r : α → α → Prop}
    (hirr : ∀ a, ¬ r a a) {l : List α} (hp : l.Pairwise r) : l.Nodup :=
  hp.imp fun {a b} h (hab : a = b) ↦ by subst hab; exact hirr a h

private theorem list_sum_map_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private theorem list_length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.filter_cons, List.filter_cons]
    cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.length_cons] <;> omega

/-! ### Sequences of length `δ` with ports in `{1, ..., m}` and `Π(m, δ)` -/

/-- All port sequences of length `δ` with entries in `{1, ..., m}`, in lexicographic order. -/
public def seqsUpTo (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | δ + 1 =>
    ((List.range m).map (· + 1)).flatMap fun p ↦
      (seqsUpTo m δ).map (p :: ·)

@[simp]
public theorem seqsUpTo_zero (m : ℕ) : seqsUpTo m 0 = [[]] := by rfl

public theorem seqsUpTo_succ (m δ : ℕ) :
    seqsUpTo m (δ + 1) =
      ((List.range m).map (· + 1)).flatMap fun p ↦ (seqsUpTo m δ).map (p :: ·) := by rfl

public theorem seqsUpTo_length (m δ : ℕ) : (seqsUpTo m δ).length = m ^ δ := by
  induction δ with
  | zero => simp [seqsUpTo_zero]
  | succ δ ih =>
    rw [seqsUpTo_succ, List.length_flatMap]
    simp only [List.map_map, Function.comp_def, List.length_map, ih]
    rw [list_sum_map_const, List.length_range, pow_succ']

public theorem mem_seqsUpTo_iff {m δ : ℕ} {π : List ℕ} :
    π ∈ seqsUpTo m δ ↔ π.length = δ ∧ ∀ p ∈ π, 1 ≤ p ∧ p ≤ m := by
  induction δ generalizing π with
  | zero =>
    rw [seqsUpTo_zero]
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ δ ih =>
    rw [seqsUpTo_succ, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hmem⟩
      simp only [List.mem_map, List.mem_range] at hp
      rcases hp with ⟨k, hk, rfl⟩
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨ps, hps, rfl⟩
      rcases ih.1 hps with ⟨hlen, hbounds⟩
      refine ⟨by simp [hlen], ?_⟩
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hrmem
      · omega
      · exact hbounds r hrmem
    · rintro ⟨hlen, hbounds⟩
      cases π with
      | nil => simp at hlen
      | cons p ps =>
        have hp : 1 ≤ p ∧ p ≤ m := hbounds p List.mem_cons_self
        have hlen' : ps.length = δ := by
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          exact hlen
        have hps : ps ∈ seqsUpTo m δ :=
          ih.2 ⟨hlen', fun r hr ↦ hbounds r (List.mem_cons_of_mem p hr)⟩
        refine ⟨p, ?_, ?_⟩
        · simp only [List.mem_map, List.mem_range]
          exact ⟨p - 1, by omega, by omega⟩
        · exact List.mem_map.2 ⟨ps, hps, rfl⟩

private theorem pairwise_flatMap_of_order {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    {l : List α} {f : α → List β}
    (hl : l.Pairwise r)
    (hf : ∀ a ∈ l, (f a).Pairwise s)
    (hcross : ∀ a₁ ∈ l, ∀ a₂ ∈ l, r a₁ a₂ → ∀ b₁ ∈ f a₁, ∀ b₂ ∈ f a₂, s b₁ b₂) :
    (l.flatMap f).Pairwise s := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hl
    refine ⟨hf a List.mem_cons_self,
      ih hl.2 (fun x hx ↦ hf x (List.mem_cons_of_mem a hx)) (fun x hx y hy hxy ↦
        hcross x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy),
      ?_⟩
    intro b₁ hb₁ b₂ hb₂
    rcases List.mem_flatMap.1 hb₂ with ⟨a₂, ha₂, hb₂'⟩
    exact hcross a List.mem_cons_self a₂ (List.mem_cons_of_mem a ha₂) (hl.1 a₂ ha₂) b₁ hb₁ b₂ hb₂'

private theorem pairwise_range_succ (n : ℕ) :
    ((List.range n).map (· + 1)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h ↦ Nat.add_lt_add_right h 1

public theorem seqsUpTo_pairwise_lex (m δ : ℕ) : (seqsUpTo m δ).Pairwise ListLexLt := by
  induction δ with
  | zero => simp [seqsUpTo_zero]
  | succ δ ih =>
    rw [seqsUpTo_succ]
    refine pairwise_flatMap_of_order (pairwise_range_succ m) ?_ ?_
    · intro p _
      rw [List.pairwise_map]
      exact ih.imp fun h ↦ ListLexLt.tail h
    · intro p₁ _ p₂ _ hlt b₁ hb₁ b₂ hb₂
      rcases List.mem_map.1 hb₁ with ⟨xs, _, rfl⟩
      rcases List.mem_map.1 hb₂ with ⟨ys, _, rfl⟩
      exact ListLexLt.head hlt xs ys

public theorem seqsUpTo_nodup (m δ : ℕ) : (seqsUpTo m δ).Nodup :=
  nodup_of_pairwise_irrefl listLexLt_irrefl (seqsUpTo_pairwise_lex m δ)

/-- The list `Π(m, δ)` of all port sequences of type `(m, δ)`, in lexicographic order
(`main.tex:330-333`). -/
public def pathsOfType (m δ : ℕ) : List (List ℕ) :=
  (seqsUpTo m δ).filter fun π ↦ decide (maxPort π = m)

public theorem mem_pathsOfType_iff {m δ : ℕ} {π : List ℕ} :
    π ∈ pathsOfType m δ ↔ (∀ p ∈ π, 1 ≤ p) ∧ pathType π = (m, δ) := by
  unfold pathsOfType
  rw [List.mem_filter, mem_seqsUpTo_iff, decide_eq_true_eq, pathType_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hlen, hbounds⟩, hmax⟩
    exact ⟨fun p hp ↦ (hbounds p hp).1, hmax, hlen⟩
  · rintro ⟨hpos, hmax, hlen⟩
    refine ⟨⟨hlen, fun p hp ↦ ⟨hpos p hp, ?_⟩⟩, hmax⟩
    rw [← hmax]
    exact le_maxPort_of_mem hp

public theorem pathsOfType_pairwise_lex (m δ : ℕ) : (pathsOfType m δ).Pairwise ListLexLt :=
  (seqsUpTo_pairwise_lex m δ).filter _

public theorem pathsOfType_nodup (m δ : ℕ) : (pathsOfType m δ).Nodup :=
  nodup_of_pairwise_irrefl listLexLt_irrefl (pathsOfType_pairwise_lex m δ)

private theorem nodup_length_eq_of_mem_iff {α : Type*} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length := by
  classical
  have h1 : l₁.toFinset.card = l₁.length := List.toFinset_card_of_nodup h₁
  have h2 : l₂.toFinset.card = l₂.length := List.toFinset_card_of_nodup h₂
  have heq : l₁.toFinset = l₂.toFinset := by
    ext x
    simp [hmem]
  rw [← h1, ← h2, heq]

/-- Exact cardinality `|Π(m, δ)| = m^δ - (m - 1)^δ` (`main.tex:331`). -/
public theorem pathsOfType_length {m δ : ℕ} (hm : 1 ≤ m) :
    (pathsOfType m δ).length = m ^ δ - (m - 1) ^ δ := by
  let p : List ℕ → Bool := fun π ↦ decide (maxPort π = m)
  have hpart := list_length_filter_add_not (seqsUpTo m δ) p
  have hnot_eq : ((seqsUpTo m δ).filter fun π ↦ !p π).length = (seqsUpTo (m - 1) δ).length := by
    refine nodup_length_eq_of_mem_iff ((seqsUpTo_nodup m δ).filter _) (seqsUpTo_nodup (m - 1) δ) ?_
    intro π
    simp only [p, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      mem_seqsUpTo_iff]
    constructor
    · rintro ⟨⟨hlen, hbounds⟩, hne⟩
      refine ⟨hlen, fun r hr ↦ ⟨(hbounds r hr).1, ?_⟩⟩
      have hmaxle : maxPort π ≤ m := maxPort_le_iff.2 fun q hq ↦ (hbounds q hq).2
      have hrmax : r ≤ maxPort π := le_maxPort_of_mem hr
      omega
    · rintro ⟨hlen, hbounds⟩
      refine ⟨⟨hlen, fun r hr ↦ ⟨(hbounds r hr).1, by have := (hbounds r hr).2; omega⟩⟩, ?_⟩
      have hmaxle : maxPort π ≤ m - 1 := maxPort_le_iff.2 fun q hq ↦ (hbounds q hq).2
      omega
  rw [seqsUpTo_length] at hpart
  rw [seqsUpTo_length] at hnot_eq
  unfold pathsOfType
  change ((seqsUpTo m δ).filter p).length = m ^ δ - (m - 1) ^ δ
  omega

/-! ### Phase type sets `Σ(j)` and phase-by-phase path enumeration -/

/-- All types `(x, y)` with `x ≥ 1`, `y ≥ 1`, and `pairVal (x, y) = j`, sorted lexicographically.
(Repaired from literal `x ≥ 2` in `main.tex:351`.) -/
public def typesOfVal (j : ℕ) : List (ℕ × ℕ) :=
  ((List.range j).map (· + 1)).flatMap fun x ↦
    (((List.range j).map (· + 1)).filter fun y ↦ decide (pairVal (x, y) = j)).map fun y ↦ (x, y)

/-- Literal `x ≥ 2` phase type set `Σ(j)` from `main.tex:351`. -/
public def typesOfValLiteral (j : ℕ) : List (ℕ × ℕ) :=
  (typesOfVal j).filter fun p ↦ decide (2 ≤ p.1)

private theorem fst_le_pairVal {x y : ℕ} (hy : 1 ≤ y) : x ≤ pairVal (x, y) := by
  rw [pairVal_mk]
  have hxpow : x ≤ x ^ y := Nat.le_self_pow (by omega) x
  have h2 : 1 ≤ y * 2 ^ y := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  calc x = 1 * x := (one_mul x).symm
    _ ≤ (y * 2 ^ y) * x ^ y := Nat.mul_le_mul h2 hxpow

private theorem snd_le_pairVal {x y : ℕ} (hx : 1 ≤ x) : y ≤ pairVal (x, y) := by
  rw [pairVal_mk]
  have h2 : 1 ≤ 2 ^ y * x ^ y := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  calc y = y * 1 := (mul_one y).symm
    _ ≤ y * (2 ^ y * x ^ y) := Nat.mul_le_mul_left y h2
    _ = y * 2 ^ y * x ^ y := (mul_assoc _ _ _).symm

public theorem mem_typesOfVal_iff {j : ℕ} {p : ℕ × ℕ} :
    p ∈ typesOfVal j ↔ 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ pairVal p = j := by
  rcases p with ⟨x, y⟩
  unfold typesOfVal
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x', ⟨k, hk, rfl⟩, y', ⟨⟨m, hm, rfl⟩, hval⟩, heq⟩
    injection heq with hx hy
    subst hx; subst hy
    exact ⟨by omega, by omega, hval⟩
  · rintro ⟨hx, hy, hval⟩
    have hxj : x ≤ j := hval ▸ fst_le_pairVal hy
    have hyj : y ≤ j := hval ▸ snd_le_pairVal hx
    refine ⟨x, ⟨x - 1, by omega, by omega⟩, y, ⟨⟨y - 1, by omega, by omega⟩, hval⟩, rfl⟩

public theorem typesOfVal_pairwise_lex (j : ℕ) : (typesOfVal j).Pairwise PairLexLt := by
  unfold typesOfVal
  refine pairwise_flatMap_of_order (pairwise_range_succ j) ?_ ?_
  · intro x _
    rw [List.pairwise_map]
    exact ((pairwise_range_succ j).filter _).imp fun h ↦ Or.inr ⟨rfl, h⟩
  · intro x₁ _ x₂ _ hlt b₁ hb₁ b₂ hb₂
    rcases List.mem_map.1 hb₁ with ⟨y₁, _, rfl⟩
    rcases List.mem_map.1 hb₂ with ⟨y₂, _, rfl⟩
    exact Or.inl hlt

public theorem typesOfVal_nodup (j : ℕ) : (typesOfVal j).Nodup :=
  nodup_of_pairwise_irrefl pairLexLt_irrefl (typesOfVal_pairwise_lex j)

/-- All paths enumerated in phase `j` of Algorithm `UTH` (repaired `x ≥ 1, y ≥ 1`). -/
public def phasePaths (j : ℕ) : List (List ℕ) :=
  (typesOfVal j).flatMap fun p ↦ pathsOfType p.1 p.2

/-- All paths enumerated in phase `j` of literal Algorithm `UTH` (`x ≥ 2`, `main.tex:351`). -/
public def phasePathsLiteral (j : ℕ) : List (List ℕ) :=
  (typesOfValLiteral j).flatMap fun p ↦ pathsOfType p.1 p.2

/-- All paths enumerated by Algorithm `UTH` in phases `0, 1, ..., W` (effectively `2, ..., W`). -/
public def pathsUpToVal (W : ℕ) : List (List ℕ) :=
  (List.range (W + 1)).flatMap phasePaths

/-- All paths enumerated by literal Algorithm `UTH` (`x ≥ 2`) in phases `0, 1, ..., W`. -/
public def pathsUpToValLiteral (W : ℕ) : List (List ℕ) :=
  (List.range (W + 1)).flatMap phasePathsLiteral

public theorem mem_phasePaths_iff {j : ℕ} {π : List ℕ} :
    π ∈ phasePaths j ↔ π ≠ [] ∧ (∀ p ∈ π, 1 ≤ p) ∧ pairVal (pathType π) = j := by
  unfold phasePaths
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨m, δ⟩, hty, hπ⟩
    rcases mem_typesOfVal_iff.1 hty with ⟨_, hδ, hval⟩
    rcases mem_pathsOfType_iff.1 hπ with ⟨hpos, hpt⟩
    have hne : π ≠ [] := by
      intro hnil
      have : (pathType π).2 = 0 := by simp [hnil]
      rw [hpt] at this
      omega
    exact ⟨hne, hpos, by rw [hpt]; exact hval⟩
  · rintro ⟨hne, hpos, hval⟩
    have hm : 1 ≤ maxPort π := one_le_maxPort_of_pos hne hpos
    have hδ : 1 ≤ π.length := List.length_pos_of_ne_nil hne
    refine ⟨pathType π, mem_typesOfVal_iff.2 ⟨by simpa using hm, by simpa using hδ, hval⟩, ?_⟩
    exact mem_pathsOfType_iff.2 ⟨hpos, Prod.ext rfl rfl⟩

public theorem mem_pathsUpToVal_iff {W : ℕ} {π : List ℕ} :
    π ∈ pathsUpToVal W ↔ π ≠ [] ∧ (∀ p ∈ π, 1 ≤ p) ∧ pairVal (pathType π) ≤ W := by
  unfold pathsUpToVal
  simp only [List.mem_flatMap, List.mem_range, mem_phasePaths_iff]
  constructor
  · rintro ⟨j, hj, hne, hpos, hval⟩
    exact ⟨hne, hpos, by omega⟩
  · rintro ⟨hne, hpos, hle⟩
    exact ⟨pairVal (pathType π), by omega, hne, hpos, rfl⟩

public theorem mem_pathsUpToValLiteral_iff {W : ℕ} {π : List ℕ} :
    π ∈ pathsUpToValLiteral W ↔
      π ≠ [] ∧ (∀ p ∈ π, 1 ≤ p) ∧ 2 ≤ maxPort π ∧ pairVal (pathType π) ≤ W := by
  unfold pathsUpToValLiteral phasePathsLiteral typesOfValLiteral
  simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, ⟨m, δ⟩, ⟨hty, hm2⟩, hπ⟩
    rcases mem_typesOfVal_iff.1 hty with ⟨_, hδ, hval⟩
    rcases mem_pathsOfType_iff.1 hπ with ⟨hpos, hpt⟩
    rw [pathType_eq, Prod.mk.injEq] at hpt
    have hne : π ≠ [] := by intro hnil; simp [hnil] at hpt; omega
    have hvalπ : pairVal (pathType π) = j := by
      rw [pathType_eq, hpt.1, hpt.2]
      exact hval
    exact ⟨hne, hpos, by omega, by omega⟩
  · rintro ⟨hne, hpos, hm2, hle⟩
    have hδ : 1 ≤ π.length := List.length_pos_of_ne_nil hne
    refine ⟨pairVal (pathType π), by omega, pathType π,
      ⟨mem_typesOfVal_iff.2 ⟨by simp only [pathType_fst]; omega,
        by simp only [pathType_snd]; exact hδ, rfl⟩,
        by simp only [pathType_fst]; exact hm2⟩,
      mem_pathsOfType_iff.2 ⟨hpos, Prod.ext rfl rfl⟩⟩

public theorem phasePaths_pairwise_uthLt (j : ℕ) : (phasePaths j).Pairwise UthLt := by
  unfold phasePaths
  refine pairwise_flatMap_of_order (typesOfVal_pairwise_lex j) ?_ ?_
  · intro p _
    have hlex := pathsOfType_pairwise_lex p.1 p.2
    rw [List.pairwise_iff_getElem] at hlex ⊢
    intro i k hi hk hik
    have ha : pathType (pathsOfType p.1 p.2)[i] = p :=
      (mem_pathsOfType_iff.1 (List.getElem_mem hi)).2
    have hb : pathType (pathsOfType p.1 p.2)[k] = p :=
      (mem_pathsOfType_iff.1 (List.getElem_mem hk)).2
    exact Or.inr (Or.inr ⟨ha.trans hb.symm, hlex i k hi hk hik⟩)
  · intro p₁ hp₁ p₂ hp₂ hlex b₁ hb₁ b₂ hb₂
    rcases mem_typesOfVal_iff.1 hp₁ with ⟨_, _, hv₁⟩
    rcases mem_typesOfVal_iff.1 hp₂ with ⟨_, _, hv₂⟩
    have ht₁ : pathType b₁ = p₁ := (mem_pathsOfType_iff.1 hb₁).2
    have ht₂ : pathType b₂ = p₂ := (mem_pathsOfType_iff.1 hb₂).2
    exact Or.inr (Or.inl ⟨by rw [ht₁, ht₂, hv₁, hv₂], by rw [ht₁, ht₂]; exact hlex⟩)

public theorem pathsUpToVal_pairwise_uthLt (W : ℕ) : (pathsUpToVal W).Pairwise UthLt := by
  unfold pathsUpToVal
  refine pairwise_flatMap_of_order List.pairwise_lt_range ?_ ?_
  · intro j _
    exact phasePaths_pairwise_uthLt j
  · intro j₁ _ j₂ _ hlt b₁ hb₁ b₂ hb₂
    have hv₁ : pairVal (pathType b₁) = j₁ := (mem_phasePaths_iff.1 hb₁).2.2
    have hv₂ : pairVal (pathType b₂) = j₂ := (mem_phasePaths_iff.1 hb₂).2.2
    exact Or.inl (by rw [hv₁, hv₂]; exact hlt)

public theorem pathsUpToVal_nodup (W : ℕ) : (pathsUpToVal W).Nodup :=
  nodup_of_pairwise_irrefl uthLt_irrefl (pathsUpToVal_pairwise_uthLt W)

public theorem pathsUpToValLiteral_nodup (W : ℕ) : (pathsUpToValLiteral W).Nodup := by
  have hsub : ∀ j, (phasePathsLiteral j).Pairwise UthLt := by
    intro j
    unfold phasePathsLiteral typesOfValLiteral
    refine pairwise_flatMap_of_order ((typesOfVal_pairwise_lex j).filter _) ?_ ?_
    · intro p _
      have hlex := pathsOfType_pairwise_lex p.1 p.2
      rw [List.pairwise_iff_getElem] at hlex ⊢
      intro i k hi hk hik
      have ha : pathType (pathsOfType p.1 p.2)[i] = p :=
        (mem_pathsOfType_iff.1 (List.getElem_mem hi)).2
      have hb : pathType (pathsOfType p.1 p.2)[k] = p :=
        (mem_pathsOfType_iff.1 (List.getElem_mem hk)).2
      exact Or.inr (Or.inr ⟨ha.trans hb.symm, hlex i k hi hk hik⟩)
    · intro p₁ hp₁ p₂ hp₂ hlex b₁ hb₁ b₂ hb₂
      rw [List.mem_filter] at hp₁ hp₂
      rcases mem_typesOfVal_iff.1 hp₁.1 with ⟨_, _, hv₁⟩
      rcases mem_typesOfVal_iff.1 hp₂.1 with ⟨_, _, hv₂⟩
      have ht₁ : pathType b₁ = p₁ := (mem_pathsOfType_iff.1 hb₁).2
      have ht₂ : pathType b₂ = p₂ := (mem_pathsOfType_iff.1 hb₂).2
      exact Or.inr (Or.inl ⟨by rw [ht₁, ht₂, hv₁, hv₂], by rw [ht₁, ht₂]; exact hlex⟩)
  have hp : (pathsUpToValLiteral W).Pairwise UthLt := by
    unfold pathsUpToValLiteral
    refine pairwise_flatMap_of_order List.pairwise_lt_range (fun j _ ↦ hsub j) ?_
    intro j₁ _ j₂ _ hlt b₁ hb₁ b₂ hb₂
    have hv₁ : pairVal (pathType b₁) = j₁ := by
      unfold phasePathsLiteral typesOfValLiteral at hb₁
      rcases List.mem_flatMap.1 hb₁ with ⟨p, hp, hb⟩
      rw [List.mem_filter] at hp
      rcases mem_typesOfVal_iff.1 hp.1 with ⟨_, _, hv⟩
      rw [(mem_pathsOfType_iff.1 hb).2, hv]
    have hv₂ : pairVal (pathType b₂) = j₂ := by
      unfold phasePathsLiteral typesOfValLiteral at hb₂
      rcases List.mem_flatMap.1 hb₂ with ⟨p, hp, hb⟩
      rw [List.mem_filter] at hp
      rcases mem_typesOfVal_iff.1 hp.1 with ⟨_, _, hv⟩
      rw [(mem_pathsOfType_iff.1 hb).2, hv]
    exact Or.inl (by rw [hv₁, hv₂]; exact hlt)
  exact nodup_of_pairwise_irrefl uthLt_irrefl hp

public theorem pathsUpToVal_prefix {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) :
    ∃ rest, pathsUpToVal W₂ = pathsUpToVal W₁ ++ rest := by
  unfold pathsUpToVal
  have hrange : List.range (W₂ + 1) =
      List.range (W₁ + 1) ++ (List.range (W₂ - W₁)).map (· + (W₁ + 1)) := by
    have heq : W₂ + 1 = (W₁ + 1) + (W₂ - W₁) := by omega
    rw [heq, List.range_add]
    congr 1
    exact List.map_congr_left fun k _ ↦ by omega
  rw [hrange, List.flatMap_append]
  exact ⟨_, rfl⟩

public theorem pathsUpToValLiteral_prefix {W₁ W₂ : ℕ} (h : W₁ ≤ W₂) :
    ∃ rest, pathsUpToValLiteral W₂ = pathsUpToValLiteral W₁ ++ rest := by
  unfold pathsUpToValLiteral
  have hrange : List.range (W₂ + 1) =
      List.range (W₁ + 1) ++ (List.range (W₂ - W₁)).map (· + (W₁ + 1)) := by
    have heq : W₂ + 1 = (W₁ + 1) + (W₂ - W₁) := by omega
    rw [heq, List.range_add]
    congr 1
    exact List.map_congr_left fun k _ ↦ by omega
  rw [hrange, List.flatMap_append]
  exact ⟨_, rfl⟩

/-! ### Exact cumulative traversal-cost and path-count bounds -/

/-- Largest `x ≤ W` with `pairVal (x, y) ≤ W` (or `0` if `pairVal (1, y) > W`). -/
private def maxPortForLen (W y : ℕ) : ℕ :=
  maxPort ((List.range (W + 1)).filter fun x ↦ decide (pairVal (x, y) ≤ W))

private theorem pairVal_maxPortForLen_le (W y : ℕ) (hy : 1 ≤ y) :
    pairVal (maxPortForLen W y, y) ≤ W := by
  unfold maxPortForLen
  have hzero : 0 ∈ (List.range (W + 1)).filter fun x ↦ decide (pairVal (x, y) ≤ W) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [pairVal_mk, zero_pow (by omega)]
    simp
  have hne : ((List.range (W + 1)).filter fun x ↦ decide (pairVal (x, y) ≤ W)) ≠ [] :=
    List.ne_nil_of_mem hzero
  rcases exists_mem_eq_maxPort hne with ⟨x, hxmem, hxeq⟩
  rw [← hxeq]
  rw [List.mem_filter, decide_eq_true_eq] at hxmem
  exact hxmem.2

private theorem le_maxPortForLen_of_pairVal_le {W y x : ℕ} (hy : 1 ≤ y)
    (hval : pairVal (x, y) ≤ W) : x ≤ maxPortForLen W y := by
  have hxW : x ≤ W := le_trans (fst_le_pairVal hy) hval
  have hmem : x ∈ (List.range (W + 1)).filter fun z ↦ decide (pairVal (z, y) ≤ W) := by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, hval⟩
  exact le_maxPort_of_mem hmem

/-- The paths in `pathsUpToVal W` of a fixed length `y ≥ 1` have exact count
`(maxPortForLen W y) ^ y`. -/
private theorem filter_len_pathsUpToVal_length {W y : ℕ} (hy : 1 ≤ y) :
    ((pathsUpToVal W).filter fun π ↦ decide (π.length = y)).length =
      (maxPortForLen W y) ^ y := by
  rw [← seqsUpTo_length (maxPortForLen W y) y]
  refine nodup_length_eq_of_mem_iff ((pathsUpToVal_nodup W).filter _)
    (seqsUpTo_nodup (maxPortForLen W y) y) ?_
  intro π
  rw [List.mem_filter, mem_pathsUpToVal_iff, decide_eq_true_eq, mem_seqsUpTo_iff]
  constructor
  · rintro ⟨⟨_, hpos, hval⟩, hlen⟩
    have hval' : pairVal (maxPort π, y) ≤ W := by
      rw [pathType_eq, hlen] at hval
      exact hval
    have hle : maxPort π ≤ maxPortForLen W y := le_maxPortForLen_of_pairVal_le hy hval'
    exact ⟨hlen, fun p hp ↦ ⟨hpos p hp, le_trans (le_maxPort_of_mem hp) hle⟩⟩
  · rintro ⟨hlen, hbounds⟩
    have hne : π ≠ [] := by intro hnil; simp [hnil] at hlen; omega
    have hmaxle : maxPort π ≤ maxPortForLen W y :=
      maxPort_le_iff.2 fun p hp ↦ (hbounds p hp).2
    have hval : pairVal (pathType π) ≤ W := by
      rw [pathType_eq, hlen]
      exact le_trans (pairVal_mono_fst hmaxle) (pairVal_maxPortForLen_le W y hy)
    exact ⟨⟨hne, fun p hp ↦ (hbounds p hp).1, hval⟩, hlen⟩

private theorem sum_geom_pow_two_rev (n : ℕ) :
    ∑ k ∈ Finset.range n, 2 ^ (n - 1 - k) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ k ∈ Finset.range n, 2 ^ (n - (k + 1)) = 2 ^ (n - 1 - k) := by
      intro k _
      congr 1
      omega
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    rw [Finset.sum_congr rfl hshift, ih]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    rw [pow_succ']
    omega

private theorem sum_map_eq_sum_filter_len (l : List (List ℕ)) (f : ℕ → ℕ) (B : ℕ)
    (hB : ∀ π ∈ l, π.length ≤ B) :
    (l.map fun π ↦ f π.length).sum =
      ∑ y ∈ Finset.range (B + 1),
        f y * (l.filter fun π ↦ decide (π.length = y)).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have haB : a.length ≤ B := hB a List.mem_cons_self
    have hasB : ∀ π ∈ as, π.length ≤ B := fun π hπ ↦ hB π (List.mem_cons_of_mem a hπ)
    rw [List.map_cons, List.sum_cons, ih hasB]
    have hstep : ∀ y ∈ Finset.range (B + 1),
        f y * ((a :: as).filter fun π ↦ decide (π.length = y)).length =
          f y * (as.filter fun π ↦ decide (π.length = y)).length +
            (if a.length = y then f y else 0) := by
      intro y _
      rw [List.filter_cons]
      by_cases heq : a.length = y
      · simp [heq, mul_add]
      · simp [heq]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hdelta : (∑ y ∈ Finset.range (B + 1), if a.length = y then f y else 0) = f a.length := by
      rw [Finset.sum_eq_single a.length]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le haB)) hnot
    rw [hdelta, add_comm]

/-- Key arithmetic bound from the proof of Theorem 2.1 (`main.tex:382-391`):
for every `W ≥ 1`, the total traversal time `∑ 2 |π|` over all paths `π` of value `≤ W`
is strictly less than `2 * W` (hence `≤ 2 * W` for all `W`). -/
public theorem sum_traversal_cost_pathsUpToVal_lt {W : ℕ} (hW : 1 ≤ W) :
    ((pathsUpToVal W).map fun π ↦ 2 * π.length).sum < 2 * W := by
  have hB : ∀ π ∈ pathsUpToVal W, π.length ≤ W := by
    intro π hπ
    rcases mem_pathsUpToVal_iff.1 hπ with ⟨hne, hpos, hval⟩
    rw [pathType_eq] at hval
    exact le_trans (snd_le_pairVal (one_le_maxPort_of_pos hne hpos)) hval
  rw [sum_map_eq_sum_filter_len (pathsUpToVal W) (fun y ↦ 2 * y) W hB]
  have hterm : ∀ y ∈ Finset.range (W + 1),
      2 ^ (W - 1) * ((2 * y) * ((pathsUpToVal W).filter fun π ↦ decide (π.length = y)).length) ≤
        if y = 0 then 0 else 2 ^ (W - y) * W := by
    intro y hy
    rw [Finset.mem_range] at hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · simp only [hy0, ↓reduceIte]
      have hy1 : 1 ≤ y := by omega
      rw [filter_len_pathsUpToVal_length hy1]
      have hval : y * 2 ^ y * (maxPortForLen W y) ^ y ≤ W := by
        simpa only [pairVal_mk] using pairVal_maxPortForLen_le W y hy1
      have hpow : 2 ^ (W - 1) * 2 = 2 ^ (W - y) * 2 ^ y := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      calc 2 ^ (W - 1) * (2 * y * (maxPortForLen W y) ^ y)
          = (2 ^ (W - 1) * 2) * (y * (maxPortForLen W y) ^ y) := by ring
        _ = (2 ^ (W - y) * 2 ^ y) * (y * (maxPortForLen W y) ^ y) := by rw [hpow]
        _ = 2 ^ (W - y) * (y * 2 ^ y * (maxPortForLen W y) ^ y) := by ring
        _ ≤ 2 ^ (W - y) * W := Nat.mul_le_mul_left _ hval
  have hmul_sum : 2 ^ (W - 1) *
      ∑ y ∈ Finset.range (W + 1),
        (2 * y) * ((pathsUpToVal W).filter fun π ↦ decide (π.length = y)).length ≤
      ∑ y ∈ Finset.range (W + 1), if y = 0 then 0 else 2 ^ (W - y) * W := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hrhs : (∑ y ∈ Finset.range (W + 1), if y = 0 then 0 else 2 ^ (W - y) * W) =
      (2 ^ W - 1) * W := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have hshift : ∀ k ∈ Finset.range W, 2 ^ (W - (k + 1)) * W = 2 ^ (W - 1 - k) * W := by
      intro k _
      congr 2
      omega
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, sum_geom_pow_two_rev]
  rw [hrhs] at hmul_sum
  have hpowW : 2 ^ W = 2 ^ (W - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hstrict : (2 ^ W - 1) * W < 2 ^ (W - 1) * (2 * W) := by
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by omega)
    have hlt : 2 ^ W - 1 < 2 ^ W := by omega
    calc (2 ^ W - 1) * W < 2 ^ W * W := Nat.mul_lt_mul_of_pos_right hlt (by omega)
      _ = 2 ^ (W - 1) * (2 * W) := by rw [hpowW]; ring
  have hlt_mul := lt_of_le_of_lt hmul_sum hstrict
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

public theorem sum_traversal_cost_pathsUpToVal_le (W : ℕ) :
    ((pathsUpToVal W).map fun π ↦ 2 * π.length).sum ≤ 2 * W := by
  by_cases hW : 1 ≤ W
  · exact le_of_lt (sum_traversal_cost_pathsUpToVal_lt hW)
  · have hW0 : W = 0 := by omega
    subst hW0
    have hempty : pathsUpToVal 0 = [] := by
      cases h : pathsUpToVal 0 with
      | nil => rfl
      | cons π _ =>
        have hmem : π ∈ pathsUpToVal 0 := by rw [h]; exact List.mem_cons_self
        rcases mem_pathsUpToVal_iff.1 hmem with ⟨hne, hpos, hval⟩
        rw [pathType_eq] at hval
        have := two_le_pairVal (one_le_maxPort_of_pos hne hpos) (List.length_pos_of_ne_nil hne)
        omega
    simp [hempty]

private theorem list_sum_map_le {α : Type*} (l : List α) (f g : α → ℕ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- Strict path-count bound: for every `W ≥ 1`, strictly fewer than `W` paths have value `≤ W`. -/
public theorem pathsUpToVal_length_lt {W : ℕ} (hW : 1 ≤ W) : (pathsUpToVal W).length < W := by
  have hdouble : 2 * (pathsUpToVal W).length ≤
      ((pathsUpToVal W).map fun π ↦ 2 * π.length).sum := by
    have hsum := list_sum_map_le (pathsUpToVal W) (fun _ ↦ 2) (fun π ↦ 2 * π.length) fun π hπ ↦ by
      have hne := (mem_pathsUpToVal_iff.1 hπ).1
      have hlen := List.length_pos_of_ne_nil hne
      omega
    rw [list_sum_map_const, mul_comm] at hsum
    exact hsum
  have hlt := sum_traversal_cost_pathsUpToVal_lt hW
  omega

/-! ### The infinite UTH path ordering `uthPath : ℕ → List ℕ` -/

private theorem length_pathsUpToVal_ge (n : ℕ) : n + 1 ≤ (pathsUpToVal (2 * (n + 1))).length := by
  let singletons : List (List ℕ) := (List.range (n + 1)).map fun k ↦ [k + 1]
  have hnodup : singletons.Nodup := by
    refine List.Nodup.map ?_ List.nodup_range
    intro a b hab
    injection hab with h
    omega
  have hsub : ∀ π ∈ singletons, π ∈ pathsUpToVal (2 * (n + 1)) := by
    intro π hπ
    rcases List.mem_map.1 hπ with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    refine mem_pathsUpToVal_iff.2 ⟨by simp, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_singleton] at hp
      omega
    · rw [pairVal_pathType]
      simp only [maxPort_cons, maxPort_nil, Nat.max_zero, List.length_singleton, pow_one, one_mul]
      omega
  have hcard : singletons.toFinset.card ≤ (pathsUpToVal (2 * (n + 1))).toFinset.card :=
    Finset.card_le_card fun π hπ ↦ List.mem_toFinset.2 (hsub π (List.mem_toFinset.1 hπ))
  rw [List.toFinset_card_of_nodup hnodup,
    List.toFinset_card_of_nodup (pathsUpToVal_nodup _)] at hcard
  simpa [singletons] using hcard

/-- The `n`-th path (0-indexed) in the Algorithm `UTH` enumeration `(π₁*, π₂*, ...)`. -/
public def uthPath (n : ℕ) : List ℕ :=
  (pathsUpToVal (2 * (n + 1)))[n]?.getD [1]

/-- The 0-based index of a nonempty positive port sequence `π` in the UTH enumeration. -/
public def uthIndex (π : List ℕ) : ℕ :=
  (pathsUpToVal (pairVal (pathType π))).idxOf π

public theorem uthPath_eq_getElem {W n : ℕ} (hn : n < (pathsUpToVal W).length) :
    uthPath n = (pathsUpToVal W)[n] := by
  unfold uthPath
  have hlen : n < (pathsUpToVal (2 * (n + 1))).length :=
    lt_of_lt_of_le (Nat.lt_succ_self n) (length_pathsUpToVal_ge n)
  rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  rcases le_total W (2 * (n + 1)) with hle | hle
  · rcases pathsUpToVal_prefix hle with ⟨rest, hpref⟩
    simp only [hpref, List.getElem_append_left hn]
  · rcases pathsUpToVal_prefix hle with ⟨rest, hpref⟩
    simp only [hpref, List.getElem_append_left hlen]

public theorem uthPath_mem_pathsUpToVal {W n : ℕ} (hn : n < (pathsUpToVal W).length) :
    uthPath n ∈ pathsUpToVal W := by
  rw [uthPath_eq_getElem hn]
  exact List.getElem_mem hn

public theorem uthPath_ne_nil (n : ℕ) : uthPath n ≠ [] :=
  (mem_pathsUpToVal_iff.1 (uthPath_mem_pathsUpToVal
    (lt_of_lt_of_le (Nat.lt_succ_self n) (length_pathsUpToVal_ge n)))).1

public theorem uthPath_pos (n : ℕ) : ∀ p ∈ uthPath n, 1 ≤ p :=
  (mem_pathsUpToVal_iff.1 (uthPath_mem_pathsUpToVal
    (lt_of_lt_of_le (Nat.lt_succ_self n) (length_pathsUpToVal_ge n)))).2.1

public theorem uthIndex_lt_length {π : List ℕ} (hne : π ≠ []) (hpos : ∀ p ∈ π, 1 ≤ p) :
    uthIndex π < (pathsUpToVal (pairVal (pathType π))).length := by
  unfold uthIndex
  exact List.idxOf_lt_length_iff.2 (mem_pathsUpToVal_iff.2 ⟨hne, hpos, le_rfl⟩)

public theorem uthPath_uthIndex {π : List ℕ} (hne : π ≠ []) (hpos : ∀ p ∈ π, 1 ≤ p) :
    uthPath (uthIndex π) = π := by
  have hlt := uthIndex_lt_length hne hpos
  rw [uthPath_eq_getElem hlt]
  exact List.getElem_idxOf hlt

public theorem uthPath_strictMono {i j : ℕ} (h : i < j) : UthLt (uthPath i) (uthPath j) := by
  let W := 2 * (j + 1)
  have hj : j < (pathsUpToVal W).length :=
    lt_of_lt_of_le (Nat.lt_succ_self j) (length_pathsUpToVal_ge j)
  have hi : i < (pathsUpToVal W).length := lt_trans h hj
  rw [uthPath_eq_getElem hi, uthPath_eq_getElem hj]
  exact (List.pairwise_iff_getElem.1 (pathsUpToVal_pairwise_uthLt W)) i j hi hj h

public theorem uthPath_injective : Function.Injective uthPath := by
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · exfalso; exact uthLt_irrefl _ (hij ▸ uthPath_strictMono h)
  · rfl
  · exfalso; exact uthLt_irrefl _ (hij ▸ uthPath_strictMono h)

public theorem uthIndex_uthPath (n : ℕ) : uthIndex (uthPath n) = n :=
  uthPath_injective (uthPath_uthIndex (uthPath_ne_nil n) (uthPath_pos n))

/-- Exact 3-clause ordering theorem (`main.tex:453-456`): `π_i*` precedes `π_j*` if and only if
`UthLt π_i* π_j*`. -/
public theorem uthPath_lt_iff (i j : ℕ) : i < j ↔ UthLt (uthPath i) (uthPath j) := by
  constructor
  · exact uthPath_strictMono
  · intro hlt
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · exact absurd hlt (uthLt_irrefl _)
    · exact absurd (uthLt_trans hlt (uthPath_strictMono h)) (uthLt_irrefl _)

/-- 1-based UTH index bound (`main.tex:481`, repaired for character-achieving paths):
`uthIndex π + 1 < pairVal (pathType π)`. -/
public theorem uthIndex_succ_lt_pairVal {π : List ℕ} (hne : π ≠ []) (hpos : ∀ p ∈ π, 1 ≤ p) :
    uthIndex π + 1 < pairVal (pathType π) := by
  have hlt := uthIndex_lt_length hne hpos
  have hval : 2 ≤ pairVal (pathType π) := by
    rw [pathType_eq]
    exact two_le_pairVal (one_le_maxPort_of_pos hne hpos) (List.length_pos_of_ne_nil hne)
  have hlen := pathsUpToVal_length_lt (W := pairVal (pathType π)) (by omega)
  omega

/-- Path length bound in terms of 1-based UTH index: `|π| ≤ uthIndex π + 1`. -/
public theorem length_le_uthIndex_succ {π : List ℕ} (hne : π ≠ []) (hpos : ∀ p ∈ π, 1 ≤ p) :
    π.length ≤ uthIndex π + 1 := by
  by_cases h1 : π.length ≤ 1
  · omega
  · have hδ2 : 2 ≤ π.length := by omega
    have hval_ge : π.length * 2 ^ π.length ≤ pairVal (pathType π) := by
      have hm1 : 1 ≤ maxPort π := one_le_maxPort_of_pos hne hpos
      rw [pathType_eq]
      calc π.length * 2 ^ π.length
          = pairVal (1, π.length) := by simp [pairVal_mk]
        _ ≤ pairVal (maxPort π, π.length) := pairVal_mono_fst hm1
    have hpow_ge : 2 ≤ 2 ^ (π.length - 1) := by
      calc 2 = 2 ^ 1 := by omega
        _ ≤ 2 ^ (π.length - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    let f : ℕ → ℕ := fun k ↦ uthIndex [k + 1]
    have hlt_idx : ∀ k ∈ Finset.range (π.length - 1), f k < uthIndex π := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hval_k : pairVal (pathType [k + 1]) < pairVal (pathType π) := by
        have hv1 : pairVal (pathType [k + 1]) = 2 * (k + 1) := by
          rw [pairVal_pathType]
          simp only [maxPort_cons, maxPort_nil, Nat.max_zero, List.length_singleton, pow_one,
            one_mul]
        rw [hv1]
        have hpow_split : 2 ^ π.length = 2 * 2 ^ (π.length - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        have hklt : k + 1 < π.length * 2 ^ (π.length - 1) := by
          calc k + 1 < π.length := by omega
            _ ≤ π.length * 2 ^ (π.length - 1) := Nat.le_mul_of_pos_right _ (by omega)
        calc 2 * (k + 1) < 2 * (π.length * 2 ^ (π.length - 1)) := by omega
          _ = π.length * (2 * 2 ^ (π.length - 1)) := by ring
          _ = π.length * 2 ^ π.length := by rw [hpow_split]
          _ ≤ pairVal (pathType π) := hval_ge
      have huth : UthLt (uthPath (f k)) (uthPath (uthIndex π)) := by
        rw [uthPath_uthIndex (by simp) (by intro p hp; simp at hp; omega),
          uthPath_uthIndex hne hpos]
        exact Or.inl hval_k
      exact (uthPath_lt_iff _ _).2 huth
    have hinj : Set.InjOn f (Finset.range (π.length - 1) : Set ℕ) := by
      intro a _ b _ hab
      have hEq : ([a + 1] : List ℕ) = [b + 1] := by
        have h1 := uthPath_uthIndex (π := [a + 1]) (by simp) (by intro p hp; simp at hp; omega)
        have h2 := uthPath_uthIndex (π := [b + 1]) (by simp) (by intro p hp; simp at hp; omega)
        rw [← h1, ← h2]
        exact congrArg uthPath hab
      injection hEq with h
      omega
    have himg : (Finset.range (π.length - 1)).image f ⊆ Finset.range (uthIndex π) := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨k, hk, rfl⟩
      exact Finset.mem_range.2 (hlt_idx k hk)
    have hcard := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Finset.card_range] at hcard
    omega

private theorem sum_range_getElem_eq_map_sum {α : Type*} (l : List α) (g : ℕ → ℕ) (f : α → ℕ)
    (h : ∀ i (hi : i < l.length), g i = f l[i]) :
    ∑ i ∈ Finset.range l.length, g i = (l.map f).sum := by
  induction l generalizing g with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    congr 1
    · exact h 0 (Nat.zero_lt_succ _)
    · exact ih (fun i ↦ g (i + 1)) fun i hi ↦ h (i + 1) (Nat.succ_lt_succ hi)

/-- Prefix-index correspondence: all indices `< (pathsUpToVal W).length` correspond to the paths
of `pathsUpToVal W`, so their sum of `2 * |uthPath i|` is at most `2 * W`. -/
public theorem sum_two_mul_length_uthPath_le (W : ℕ) :
    ∑ i ∈ Finset.range (pathsUpToVal W).length, 2 * (uthPath i).length ≤ 2 * W := by
  have hsum_eq : ∑ i ∈ Finset.range (pathsUpToVal W).length, 2 * (uthPath i).length =
      ((pathsUpToVal W).map fun π ↦ 2 * π.length).sum := by
    refine sum_range_getElem_eq_map_sum (pathsUpToVal W) (fun i ↦ 2 * (uthPath i).length)
      (fun π ↦ 2 * π.length) fun i hi ↦ ?_
    rw [uthPath_eq_getElem hi]
  rw [hsum_eq]
  exact sum_traversal_cost_pathsUpToVal_le W

/-! ### Literal `x ≥ 2` enumeration (`main.tex:351`) -/

private theorem length_pathsUpToValLiteral_ge (n : ℕ) :
    n + 1 ≤ (pathsUpToValLiteral (2 * (n + 2))).length := by
  let singletons : List (List ℕ) := (List.range (n + 1)).map fun k ↦ [k + 2]
  have hnodup : singletons.Nodup := by
    refine List.Nodup.map ?_ List.nodup_range
    intro a b hab
    injection hab with h
    omega
  have hsub : ∀ π ∈ singletons, π ∈ pathsUpToValLiteral (2 * (n + 2)) := by
    intro π hπ
    rcases List.mem_map.1 hπ with ⟨k, hk, rfl⟩
    rw [List.mem_range] at hk
    refine mem_pathsUpToValLiteral_iff.2 ⟨by simp, ?_, ?_, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; omega
    · simp only [maxPort_cons, maxPort_nil, Nat.max_zero]; omega
    · rw [pairVal_pathType]
      simp only [maxPort_cons, maxPort_nil, Nat.max_zero, List.length_singleton, pow_one, one_mul]
      omega
  have hcard : singletons.toFinset.card ≤ (pathsUpToValLiteral (2 * (n + 2))).toFinset.card :=
    Finset.card_le_card fun π hπ ↦ List.mem_toFinset.2 (hsub π (List.mem_toFinset.1 hπ))
  rw [List.toFinset_card_of_nodup hnodup,
    List.toFinset_card_of_nodup (pathsUpToValLiteral_nodup _)] at hcard
  simpa [singletons] using hcard

/-- The `n`-th path (0-indexed) enumerated by literal Algorithm `UTH` (`x ≥ 2`, `main.tex:351`). -/
public def uthPathLiteral (n : ℕ) : List ℕ :=
  (pathsUpToValLiteral (2 * (n + 2)))[n]?.getD [2]

public theorem uthPathLiteral_eq_getElem {W n : ℕ} (hn : n < (pathsUpToValLiteral W).length) :
    uthPathLiteral n = (pathsUpToValLiteral W)[n] := by
  unfold uthPathLiteral
  have hlen : n < (pathsUpToValLiteral (2 * (n + 2))).length :=
    lt_of_lt_of_le (Nat.lt_succ_self n) (length_pathsUpToValLiteral_ge n)
  rw [List.getElem?_eq_getElem hlen, Option.getD_some]
  rcases le_total W (2 * (n + 2)) with hle | hle
  · rcases pathsUpToValLiteral_prefix hle with ⟨rest, hpref⟩
    simp only [hpref, List.getElem_append_left hn]
  · rcases pathsUpToValLiteral_prefix hle with ⟨rest, hpref⟩
    simp only [hpref, List.getElem_append_left hlen]

public theorem uthPathLiteral_two_le_maxPort (n : ℕ) : 2 ≤ maxPort (uthPathLiteral n) := by
  have hlen : n < (pathsUpToValLiteral (2 * (n + 2))).length :=
    lt_of_lt_of_le (Nat.lt_succ_self n) (length_pathsUpToValLiteral_ge n)
  rw [uthPathLiteral_eq_getElem hlen]
  exact (mem_pathsUpToValLiteral_iff.1 (List.getElem_mem hlen)).2.2.1

/-- Literal `x ≥ 2` Algorithm `UTH` (`main.tex:326, 338, 351`) never enumerates `[1]` (or any
all-port-1 sequence), contradicting `main.tex:341, 451`. -/
public theorem uthPathLiteral_omits_portOne (n : ℕ) : uthPathLiteral n ≠ [1] := by
  intro h
  have h2 := uthPathLiteral_two_le_maxPort n
  rw [h, maxPort_cons, maxPort_nil] at h2
  omega

end Papers.arxiv_2310_01136
