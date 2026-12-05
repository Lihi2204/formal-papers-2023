module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "A combinatorial proof of a
   partition perimeter inequality", arXiv:2302.00645, https://arxiv.org/abs/2302.00645. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00645.Defs
public import Papers.arxiv_2302_00645.FuTangPerimeter

import PaperLib.Combinatorics.Enumerative.RestrictedComposition.HuangIdentity

/-!
# Repaired Fu–Tang Refinement Theorem for Waldron (2023)

Defines `congruenceRuns`, `runEndIndices`, `fuTangFamily1Repaired`, `fuTangFamily1Literal`, and
`fuTangFamily2`, builds equivalences to `Composition.huangLeft` / `Composition.huangRight`, and
proves the repaired refinement (, `arXiv:2302.00645`,
standard Lean axioms).

## Source correspondence

- `draft.tex:115-135, 406-423`: `congruenceRuns`, `runEndIndices`,
  `IsFuTangFamily1Repaired`, `fuTangFamily1Repaired`, `IsFuTangFamily1Literal`,
  `fuTangFamily1Literal`, `IsFuTangFamily2`, `fuTangFamily2`, `fuTangFamily1RepairedEquiv`,
  `fuTangFamily2Equiv`, `fu_tang_generalization_repaired`.

## Formalization Notes

In `draft.tex:127`, literal Family 1 writes `\lambda_{t_i} - \lambda_{t_{i+1}} > m` (`1 ≤ i < k`)
instead of `\lambda_{t_i} - \lambda_{t_i + 1} > m` (`1 ≤ i < r`); disproofs live in
`Papers.arxiv_2302_00645.FuTangDisproofs`.
-/

public section

namespace Papers.arxiv_2302_00645

open scoped Finset

/-! ### Congruence Runs and Boundary Indices -/

/-- Partition `w : List ℕ` into maximal contiguous nonempty sublists of constant residue modulo
`m + 1`. -/
@[expose] def congruenceRuns (m : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | [a] => [[a]]
  | a :: b :: xs =>
    if a % (m + 1) = b % (m + 1) then
      match congruenceRuns m (b :: xs) with | r :: rs => (a :: r) :: rs | [] => [[a]]
    else [a] :: congruenceRuns m (b :: xs)

/-- `congruenceRuns` on `[]` is `[]`. -/
@[simp] theorem congruenceRuns_nil (m : ℕ) : congruenceRuns m [] = [] := by rfl

/-- `congruenceRuns` on a singleton `[a]` is `[[a]]`. -/
@[simp] theorem congruenceRuns_singleton (m a : ℕ) : congruenceRuns m [a] = [[a]] := by rfl

/-- Recursive step of `congruenceRuns` on `a :: b :: xs`. -/
@[simp]
theorem congruenceRuns_cons_cons (m a b : ℕ) (xs : List ℕ) :
    congruenceRuns m (a :: b :: xs) =
      if a % (m + 1) = b % (m + 1) then
        match congruenceRuns m (b :: xs) with | r :: rs => (a :: r) :: rs | [] => [[a]]
      else [a] :: congruenceRuns m (b :: xs) := by rfl

/-- When `w ≠ []`, `congruenceRuns m w` is nonempty. -/
theorem congruenceRuns_ne_nil {m : ℕ} {w : List ℕ} (hw : w ≠ []) : congruenceRuns m w ≠ [] := by
  rcases w with - | ⟨a, - | ⟨b, ys⟩⟩
  · exact absurd rfl hw
  · simp
  · rw [congruenceRuns_cons_cons]; split_ifs <;> cases congruenceRuns m (b :: ys) <;> simp

private lemma congruenceRuns_length_cons_cons (m a b : ℕ) (xs : List ℕ) :
    (congruenceRuns m (a :: b :: xs)).length =
      (if a % (m + 1) = b % (m + 1) then 0 else 1) + (congruenceRuns m (b :: xs)).length := by
  rcases List.exists_cons_of_ne_nil (congruenceRuns_ne_nil (m := m) (List.cons_ne_nil b xs))
    with ⟨r, rs, h⟩
  rw [congruenceRuns_cons_cons, h]
  by_cases heq : a % (m + 1) = b % (m + 1) <;> simp [heq, Nat.add_comm]

/-- The list of 0-based ending indices in `w` of each congruence run modulo `m + 1`. -/
@[expose] def runEndIndices (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => [0]
  | a :: b :: xs =>
    if a % (m + 1) = b % (m + 1) then (runEndIndices m (b :: xs)).map (· + 1)
    else 0 :: (runEndIndices m (b :: xs)).map (· + 1)

/-- `runEndIndices` on `[]` is `[]`. -/
@[simp] theorem runEndIndices_nil (m : ℕ) : runEndIndices m [] = [] := by rfl

/-- `runEndIndices` on a singleton `[a]` is `[0]`. -/
@[simp] theorem runEndIndices_singleton (m a : ℕ) : runEndIndices m [a] = [0] := by rfl

/-- Recursive step of `runEndIndices` on `a :: b :: xs`. -/
@[simp]
theorem runEndIndices_cons_cons (m a b : ℕ) (xs : List ℕ) :
    runEndIndices m (a :: b :: xs) =
      if a % (m + 1) = b % (m + 1) then (runEndIndices m (b :: xs)).map (· + 1)
      else 0 :: (runEndIndices m (b :: xs)).map (· + 1) := by rfl

private lemma runEndIndices_length (m : ℕ) (w : List ℕ) :
    (runEndIndices m w).length = (congruenceRuns m w).length := by
  induction w with
  | nil => simp
  | cons a xs ih => cases xs with | nil => simp | cons b ys =>
      rw [runEndIndices_cons_cons, congruenceRuns_length_cons_cons]
      by_cases heq : a % (m + 1) = b % (m + 1) <;> simp [heq, ih, Nat.add_comm]

private lemma runEndIndices_boundary_iff (m : ℕ) (w : List ℕ) :
    ∀ t (ht : t + 1 < w.length),
      (w[t]'(Nat.lt_of_succ_lt ht) % (m + 1) ≠ w[t + 1]'ht % (m + 1)) ↔
        ∃ i, ∃ hi : i + 1 < (runEndIndices m w).length, (runEndIndices m w)[i] = t := by
  induction w with
  | nil => intro t ht; simp at ht
  | cons a xs ih => cases xs with | nil => intro t ht; simp at ht | cons b ys =>
      intro t ht
      have hne : runEndIndices m (b :: ys) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, runEndIndices_length]
        exact List.length_pos_of_ne_nil (congruenceRuns_ne_nil (List.cons_ne_nil b ys))
      cases t with
      | zero =>
        by_cases heq : a % (m + 1) = b % (m + 1)
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ, ne_eq, heq, not_true_eq_false,
            runEndIndices_cons_cons, ↓reduceIte, List.length_map, List.getElem_map, false_iff,
            not_exists]; intro i hi h0; omega
        · simp only [List.getElem_cons_zero, List.getElem_cons_succ, ne_eq, heq, not_false_eq_true,
            true_iff]
          exact ⟨0, by simp [heq, List.length_pos_of_ne_nil hne], by simp [heq]⟩
      | succ t' =>
        have ih' := ih t' (by simpa using ht); simp only [List.getElem_cons_succ] at ih' ⊢
        rw [ih']; by_cases heq : a % (m + 1) = b % (m + 1)
        · simp only [runEndIndices_cons_cons, heq, ↓reduceIte, List.length_map, List.getElem_map]
          exact exists_congr fun i ↦ exists_congr fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        · simp only [runEndIndices_cons_cons, heq, ↓reduceIte, List.length_cons, List.length_map]
          exact ⟨fun ⟨i, hi, he⟩ ↦ ⟨i + 1, Nat.add_lt_add_right hi 1, by simp [he]⟩,
            fun ⟨i, hi, hv⟩ ↦ match i with
              | 0 => by simp at hv | i' + 1 => ⟨i', by omega, by simp_all⟩⟩

private lemma runEndIndices_succ_lt_length (m : ℕ) (w : List ℕ) :
    ∀ i (hi : i + 1 < (runEndIndices m w).length),
      (runEndIndices m w)[i]'(Nat.lt_of_succ_lt hi) + 1 < w.length := by
  induction w with
  | nil => intro i hi; simp at hi
  | cons a xs ih => cases xs with | nil => intro i hi; simp at hi | cons b ys =>
      intro i hi; by_cases heq : a % (m + 1) = b % (m + 1)
      · have := ih i (by simpa [runEndIndices_cons_cons, heq] using hi)
        simp only [runEndIndices_cons_cons, heq, ↓reduceIte, List.getElem_map,
          List.length_cons] at *; omega
      · cases i with
        | zero => simp [runEndIndices_cons_cons, heq]
        | succ i' =>
          have hi' : i' + 1 < (runEndIndices m (b :: ys)).length := by
            simp only [runEndIndices_cons_cons, heq, ↓reduceIte, List.length_cons,
              List.length_map] at hi; omega
          have := ih i' hi'; simp only [runEndIndices_cons_cons, heq, ↓reduceIte,
            List.getElem_cons_succ, List.getElem_map, List.length_cons] at *; omega

/-! ### Fu–Tang Refinement Families -/

/-- Repaired Family 1 from `draft.tex:120-128`:
the sorted part list `w` of `p` is nonempty, ends either in a part `≡ 1 [MOD m + 1]` with `k + 1`
congruence runs or in a part `> m + 1` not congruent to `1` with `k` runs, and has a gap `> m`
across every boundary between consecutive congruence runs. -/
def IsFuTangFamily1Repaired (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) : Prop :=
  let w := p.2.parts.sort (· ≥ ·); let runs := congruenceRuns m w; let ends := runEndIndices m w
  ∃ hne : w ≠ [],
    ((w.getLast hne ≡ 1 [MOD m + 1] ∧ runs.length = k + 1) ∨
      (¬ w.getLast hne ≡ 1 [MOD m + 1] ∧ m + 1 < w.getLast hne ∧ runs.length = k)) ∧
    ∀ i, i + 1 < runs.length →
      ∃ hi : i < ends.length, ∃ hw1 : ends[i] < w.length, ∃ hw2 : ends[i] + 1 < w.length,
        m < w[ends[i]] - w[ends[i] + 1]

/-- Definitional unfolding of `IsFuTangFamily1Repaired`. -/
theorem isFuTangFamily1Repaired_def (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) :
    IsFuTangFamily1Repaired m k p =
      (let w := p.2.parts.sort (· ≥ ·); let runs := congruenceRuns m w
      let ends := runEndIndices m w
      ∃ hne : w ≠ [], ((w.getLast hne ≡ 1 [MOD m + 1] ∧ runs.length = k + 1) ∨
          (¬ w.getLast hne ≡ 1 [MOD m + 1] ∧ m + 1 < w.getLast hne ∧ runs.length = k)) ∧
        ∀ i, i + 1 < runs.length → ∃ hi : i < ends.length, ∃ hw1 : ends[i] < w.length,
          ∃ hw2 : ends[i] + 1 < w.length, m < w[ends[i]] - w[ends[i] + 1]) := by rfl

instance instDecidableIsFuTangFamily1Repaired (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) :
    Decidable (IsFuTangFamily1Repaired m k p) :=
  let w := p.2.parts.sort (· ≥ ·); let runs := congruenceRuns m w; let ends := runEndIndices m w
  decidable_of_iff (∃ hne : w ≠ [],
      ((w.getLast hne ≡ 1 [MOD m + 1] ∧ runs.length = k + 1) ∨
        (¬ w.getLast hne ≡ 1 [MOD m + 1] ∧ m + 1 < w.getLast hne ∧ runs.length = k)) ∧
      ∀ i : Fin (runs.length - 1), ∃ hi : i.1 < ends.length, ∃ hw1 : ends[i.1] < w.length,
        ∃ hw2 : ends[i.1] + 1 < w.length, m < w[ends[i.1]] - w[ends[i.1] + 1]) (by
    rw [isFuTangFamily1Repaired_def]; exact exists_congr fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h i hi ↦ h ⟨i, Nat.lt_sub_of_add_lt hi⟩, fun h i ↦ h i.1 (Nat.add_lt_of_lt_sub i.2)⟩)

/-- The finite set of partitions with perimeter `n` satisfying `IsFuTangFamily1Repaired m k`. -/
def fuTangFamily1Repaired (n m k : ℕ) : Finset (Σ s : ℕ, Nat.Partition s) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ IsFuTangFamily1Repaired m k p

/-- Definitional unfolding of `fuTangFamily1Repaired`. -/
theorem fuTangFamily1Repaired_def (n m k : ℕ) :
    fuTangFamily1Repaired n m k =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ IsFuTangFamily1Repaired m k p := by rfl

/-- Membership characterization for `fuTangFamily1Repaired`. -/
@[simp]
theorem mem_fuTangFamily1Repaired {n m k : ℕ} {p : Σ s : ℕ, Nat.Partition s} :
    p ∈ fuTangFamily1Repaired n m k ↔ p.2.perimeter = n ∧ IsFuTangFamily1Repaired m k p := by
  simp [fuTangFamily1Repaired_def]

/-- Literal Family 1 from `draft.tex:120-128`:
identical to `IsFuTangFamily1Repaired` except that the boundary gap condition only checks
`i + 1 < k` and compares `w[ends[i]] - w[ends[i + 1]]` (`λ_{t_i} - λ_{t_{i+1}}`). -/
def IsFuTangFamily1Literal (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) : Prop :=
  let w := p.2.parts.sort (· ≥ ·); let runs := congruenceRuns m w; let ends := runEndIndices m w
  ∃ hne : w ≠ [],
    ((w.getLast hne ≡ 1 [MOD m + 1] ∧ runs.length = k + 1) ∨
      (¬ w.getLast hne ≡ 1 [MOD m + 1] ∧ m + 1 < w.getLast hne ∧ runs.length = k)) ∧
    ∀ i, i + 1 < k →
      ∃ hi1 : i < ends.length, ∃ hi2 : i + 1 < ends.length,
        ∃ hw1 : ends[i] < w.length, ∃ hw2 : ends[i + 1] < w.length,
          m < w[ends[i]] - w[ends[i + 1]]

/-- Definitional unfolding of `IsFuTangFamily1Literal`. -/
theorem isFuTangFamily1Literal_def (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) :
    IsFuTangFamily1Literal m k p =
      (let w := p.2.parts.sort (· ≥ ·); let runs := congruenceRuns m w
      let ends := runEndIndices m w
      ∃ hne : w ≠ [], ((w.getLast hne ≡ 1 [MOD m + 1] ∧ runs.length = k + 1) ∨
          (¬ w.getLast hne ≡ 1 [MOD m + 1] ∧ m + 1 < w.getLast hne ∧ runs.length = k)) ∧
        ∀ i, i + 1 < k → ∃ hi1 : i < ends.length, ∃ hi2 : i + 1 < ends.length,
          ∃ hw1 : ends[i] < w.length, ∃ hw2 : ends[i + 1] < w.length,
            m < w[ends[i]] - w[ends[i + 1]]) := by rfl

instance instDecidableIsFuTangFamily1Literal (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) :
    Decidable (IsFuTangFamily1Literal m k p) :=
  let w := p.2.parts.sort (· ≥ ·); let runs := congruenceRuns m w; let ends := runEndIndices m w
  decidable_of_iff (∃ hne : w ≠ [],
      ((w.getLast hne ≡ 1 [MOD m + 1] ∧ runs.length = k + 1) ∨
        (¬ w.getLast hne ≡ 1 [MOD m + 1] ∧ m + 1 < w.getLast hne ∧ runs.length = k)) ∧
      ∀ i : Fin (k - 1), ∃ hi1 : i.1 < ends.length, ∃ hi2 : i.1 + 1 < ends.length,
        ∃ hw1 : ends[i.1] < w.length, ∃ hw2 : ends[i.1 + 1] < w.length,
          m < w[ends[i.1]] - w[ends[i.1 + 1]]) (by
    rw [isFuTangFamily1Literal_def]; exact exists_congr fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h i hi ↦ h ⟨i, Nat.lt_sub_of_add_lt hi⟩, fun h i ↦ h i.1 (Nat.add_lt_of_lt_sub i.2)⟩)

/-- The finite set of partitions with perimeter `n` satisfying `IsFuTangFamily1Literal m k`. -/
def fuTangFamily1Literal (n m k : ℕ) : Finset (Σ s : ℕ, Nat.Partition s) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ IsFuTangFamily1Literal m k p

/-- Definitional unfolding of `fuTangFamily1Literal`. -/
theorem fuTangFamily1Literal_def (n m k : ℕ) :
    fuTangFamily1Literal n m k =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ IsFuTangFamily1Literal m k p := by rfl

/-- Membership characterization for `fuTangFamily1Literal`. -/
@[simp]
theorem mem_fuTangFamily1Literal {n m k : ℕ} {p : Σ s : ℕ, Nat.Partition s} :
    p ∈ fuTangFamily1Literal n m k ↔ p.2.perimeter = n ∧ IsFuTangFamily1Literal m k p := by
  simp [fuTangFamily1Literal_def]

/-- Family 2 from `draft.tex:129-133`: the sorted
parts `w` of `p` have exact count `k` of adjacent gaps `< m`, and every such exception `i`
satisfies `0 < i`, `m ≤ w[i - 1] - w[i]`, and `i + 1 = w.length - 1 ∨ m < w[i + 1] - w[i + 2]`. -/
def IsFuTangFamily2 (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) : Prop :=
  let w := p.2.parts.sort (· ≥ ·)
  (w.zipWith (· - ·) w.tail).countP (fun g ↦ decide (g < m)) = k ∧
    ∀ i (hi : i + 1 < w.length), w[i]'(Nat.lt_of_succ_lt hi) - w[i + 1]'hi < m →
      0 < i ∧
        ∃ hprev : i - 1 < w.length, m ≤ w[i - 1]'hprev - w[i]'(Nat.lt_of_succ_lt hi) ∧
          (i + 1 = w.length - 1 ∨ ∃ h2 : i + 2 < w.length, m < w[i + 1]'hi - w[i + 2]'h2)

/-- Definitional unfolding of `IsFuTangFamily2`. -/
theorem isFuTangFamily2_def (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) :
    IsFuTangFamily2 m k p =
      (let w := p.2.parts.sort (· ≥ ·)
      (w.zipWith (· - ·) w.tail).countP (fun g ↦ decide (g < m)) = k ∧
        ∀ i (hi : i + 1 < w.length), w[i]'(Nat.lt_of_succ_lt hi) - w[i + 1]'hi < m →
          0 < i ∧ ∃ hprev : i - 1 < w.length, m ≤ w[i - 1]'hprev - w[i]'(Nat.lt_of_succ_lt hi) ∧
            (i + 1 = w.length - 1 ∨ ∃ h2 : i + 2 < w.length, m < w[i + 1]'hi - w[i + 2]'h2)) := by
  rfl

instance instDecidableIsFuTangFamily2 (m k : ℕ) (p : Σ s : ℕ, Nat.Partition s) :
    Decidable (IsFuTangFamily2 m k p) :=
  let w := p.2.parts.sort (· ≥ ·)
  decidable_of_iff ((w.zipWith (· - ·) w.tail).countP (fun g ↦ decide (g < m)) = k ∧
      ∀ i : Fin (w.length - 1),
        w[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2)) -
          w[i.1 + 1]'(Nat.add_lt_of_lt_sub i.2) < m →
          0 < i.1 ∧ ∃ hprev : i.1 - 1 < w.length,
            m ≤ w[i.1 - 1]'hprev - w[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.2)) ∧
            (i.1 + 1 = w.length - 1 ∨ ∃ h2 : i.1 + 2 < w.length,
              m < w[i.1 + 1]'(Nat.add_lt_of_lt_sub i.2) - w[i.1 + 2]'h2)) (by
    rw [isFuTangFamily2_def]; exact and_congr_right fun _ ↦
      ⟨fun h i hi ↦ h ⟨i, Nat.lt_sub_of_add_lt hi⟩, fun h i ↦ h i.1 (Nat.add_lt_of_lt_sub i.2)⟩)

/-- The finite set of partitions with perimeter `n` satisfying `IsFuTangFamily2 m k`. -/
def fuTangFamily2 (n m k : ℕ) : Finset (Σ s : ℕ, Nat.Partition s) :=
  (Nat.Partition.perimeterFinset n).filter fun p ↦ IsFuTangFamily2 m k p

/-- Definitional unfolding of `fuTangFamily2`. -/
theorem fuTangFamily2_def (n m k : ℕ) :
    fuTangFamily2 n m k =
      (Nat.Partition.perimeterFinset n).filter fun p ↦ IsFuTangFamily2 m k p := by rfl

/-- Membership characterization for `fuTangFamily2`. -/
@[simp]
theorem mem_fuTangFamily2 {n m k : ℕ} {p : Σ s : ℕ, Nat.Partition s} :
    p ∈ fuTangFamily2 n m k ↔ p.2.perimeter = n ∧ IsFuTangFamily2 m k p := by
  simp [fuTangFamily2_def]

/-! ### Bridging Families 1 and 2 to Huang's Composition Sets -/

private lemma congruenceRuns_length_eq_countP_boundary (m : ℕ) {w : List ℕ} (hw : w ≠ []) :
    (congruenceRuns m w).length =
      1 + (w.zipWith (fun a b ↦ decide (a % (m + 1) ≠ b % (m + 1))) w.tail).countP id := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a xs ih => cases xs with | nil => simp | cons b ys =>
      have ih' := ih (List.cons_ne_nil b ys)
      rw [congruenceRuns_length_cons_cons, ih']
      simp only [List.tail_cons, List.zipWith_cons_cons, List.countP_cons, id_eq]
      split_ifs <;> simp_all; omega

private lemma blocks_dropLast_eq_zipWith_rowLens {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    c.blocks.dropLast =
      (c.toPartitionRowLens.zipWith (fun a b ↦ a - b + 1) c.toPartitionRowLens.tail) := by
  have hblocks := c.toSigmaPartition.2.toComposition_blocks
  have hcast : c.toSigmaPartition.2.toComposition.blocks = c.blocks := by
    have h := congrArg Composition.blocks c.toComposition_toSigmaPartition
    rwa [Composition.cast_blocks] at h
  rw [hcast, c.toSigmaPartition_parts_sort] at hblocks
  have hne : c.toPartitionRowLens ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, c.length_toPartitionRowLens]; exact c.length_pos_of_pos hn
  have hget : c.toPartitionRowLens.getLast?.toList = [c.toPartitionRowLens.getLast hne] := by
    rw [List.getLast?_eq_some_getLast hne]; rfl
  rw [hblocks, hget, List.dropLast_concat]

private lemma modEq_one_sub_succ_iff {a b m : ℕ} (hba : b ≤ a) :
    (a - b + 1 ≡ 1 [MOD m + 1]) ↔ a % (m + 1) = b % (m + 1) := by
  constructor
  · intro h
    have h0 : a - b ≡ 0 [MOD m + 1] := Nat.ModEq.add_right_cancel' 1 (by simpa using h)
    exact (by simpa [Nat.sub_add_cancel hba, zero_add] using h0.add_right b : a ≡ b [MOD m + 1])
  · intro h
    have hab : (a - b) + b ≡ 0 + b [MOD m + 1] := by rw [Nat.sub_add_cancel hba, zero_add]; exact h
    simpa using (Nat.ModEq.add_right_cancel' b hab).add_right 1

private lemma countP_blocks_not_modEq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : Composition n) :
    c.blocks.countP (fun x ↦ decide (¬ x ≡ 1 [MOD m + 1])) =
      (congruenceRuns m c.toPartitionRowLens).length - 1 +
        if c.toPartitionRowLens.getLast (by
            rw [← List.length_pos_iff_ne_nil, c.length_toPartitionRowLens]
            exact c.length_pos_of_pos hn) ≡ 1 [MOD m + 1]
        then 0 else 1 := by
  have hw_ne : c.toPartitionRowLens ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, c.length_toPartitionRowLens]; exact c.length_pos_of_pos hn
  have hblocks : c.blocks =
      (c.toPartitionRowLens.zipWith (fun a b ↦ a - b + 1) c.toPartitionRowLens.tail) ++
        [c.toPartitionRowLens.getLast hw_ne] := by
    rw [← List.dropLast_append_getLast (blocks_ne_nil hn c),
      blocks_dropLast_eq_zipWith_rowLens hn c]
    congr 2; rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
    simp only [c.blocks_length, c.length_toPartitionRowLens]
    exact (c.getElem_toPartitionRowLens_last hn).symm
  rw [hblocks, List.countP_append, List.countP_singleton]
  have hrun := congruenceRuns_length_eq_countP_boundary m hw_ne
  have haux : ∀ l : List ℕ, l.SortedGE →
      (l.zipWith (fun a b ↦ a - b + 1) l.tail).countP (fun x ↦ decide (¬ x ≡ 1 [MOD m + 1])) =
        (l.zipWith (fun a b ↦ decide (a % (m + 1) ≠ b % (m + 1))) l.tail).countP id := by
    intro l hl; induction l with | nil => simp | cons a xs ih =>
      rcases xs with - | ⟨b, ys⟩
      · simp
      · have hba : b ≤ a := (List.pairwise_cons.mp hl.pairwise).1 b List.mem_cons_self
        have ih' := ih (List.pairwise_cons.mp hl.pairwise).2.sortedGE
        simp only [List.tail_cons] at ih'
        simp only [List.tail_cons, List.zipWith_cons_cons, List.countP_cons, id_eq, ih',
          modEq_one_sub_succ_iff hba]
  have hsub_len : (congruenceRuns m c.toPartitionRowLens).length - 1 =
      (c.toPartitionRowLens.zipWith (fun a b ↦ decide (a % (m + 1) ≠ b % (m + 1)))
        c.toPartitionRowLens.tail).countP id := by omega
  rw [haux c.toPartitionRowLens c.toPartitionRowLens_sortedGE, hsub_len]
  congr 1; split_ifs <;> simp_all

private lemma isFuTangFamily1Repaired_toSigmaPartition_iff {n : ℕ} (hn : 1 ≤ n) (m k : ℕ)
    (c : Composition n) :
    IsFuTangFamily1Repaired m k c.toSigmaPartition ↔ c ∈ Composition.huangLeft n (m + 1) k := by
  rw [isFuTangFamily1Repaired_def, Composition.mem_huangLeft]
  simp only [Composition.toSigmaPartition_parts_sort]
  have hw_len := c.length_toPartitionRowLens; have hw_sort := c.toPartitionRowLens_sortedGE
  have hw_ne : c.toPartitionRowLens ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, hw_len]; exact c.length_pos_of_pos hn
  have hlast_eq : c.toPartitionRowLens.getLast hw_ne =
      c.blocks[c.length - 1]'(Nat.sub_lt (c.length_pos_of_pos hn) Nat.one_pos) := by
    rw [List.getLast_eq_getElem]; simp only [hw_len]; exact c.getElem_toPartitionRowLens_last hn
  have hcount := countP_blocks_not_modEq hn m c
  have hrun_pos : 0 < (congruenceRuns m c.toPartitionRowLens).length :=
    List.length_pos_of_ne_nil (congruenceRuns_ne_nil hw_ne)
  constructor
  · rintro ⟨_, hcase, hgap⟩; refine ⟨fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have hic : i < c.length := c.blocks_length ▸ hi
      by_cases hlast : i + 1 < c.length
      · have hw_le := List.pairwise_iff_getElem.mp hw_sort.pairwise i (i + 1)
          (hw_len.symm ▸ Nat.lt_of_succ_lt hlast) (hw_len.symm ▸ hlast) (Nat.lt_succ_self i)
        have hsub := c.getElem_toPartitionRowLens_sub_succ hlast
        by_cases hmod :
            c.toPartitionRowLens[i]'(hw_len.symm ▸ Nat.lt_of_succ_lt hlast) % (m + 1) =
              c.toPartitionRowLens[i + 1]'(hw_len.symm ▸ hlast) % (m + 1)
        · left; rw [← hsub, modEq_one_sub_succ_iff hw_le]; exact hmod
        · right
          rcases (runEndIndices_boundary_iff m c.toPartitionRowLens i
              (hw_len.symm ▸ hlast)).mp hmod with ⟨j, _, hj⟩
          rcases hgap j (by rwa [← runEndIndices_length m c.toPartitionRowLens]) with ⟨_, _, _, hg⟩
          simp only [hj] at hg; omega
      · obtain rfl : i = c.length - 1 := by omega
        rw [← hlast_eq]
        rcases hcase with ⟨hl, _⟩ | ⟨_, hgt, _⟩ <;> [exact Or.inl hl; exact Or.inr hgt]
    · rw [hcount]; rcases hcase with ⟨hl, _⟩ | ⟨hl, _, _⟩ <;> split_ifs with hif <;>
        first | exact absurd hl hif | exact absurd hif hl | omega
  · rintro ⟨hmem, hcnt⟩; refine ⟨hw_ne, ?_, ?_⟩
    · rw [hcount] at hcnt; split_ifs at hcnt with hl
      · left; exact ⟨hl, by omega⟩
      · right; exact ⟨hl, (hmem _ (hlast_eq ▸ List.getElem_mem _)).resolve_left hl, by omega⟩
    · intro j hj_runs
      have hj_ends : j + 1 < (runEndIndices m c.toPartitionRowLens).length := by
        rwa [runEndIndices_length m c.toPartitionRowLens]
      have hj_lt := Nat.lt_of_succ_lt hj_ends
      have hw2 := runEndIndices_succ_lt_length m c.toPartitionRowLens j hj_ends
      have hw1 := Nat.lt_of_succ_lt hw2; refine ⟨hj_lt, hw1, hw2, ?_⟩
      have hne_mod :=
        (runEndIndices_boundary_iff m c.toPartitionRowLens _ hw2).mpr ⟨j, hj_ends, rfl⟩
      have hic : (runEndIndices m c.toPartitionRowLens)[j]'hj_lt + 1 < c.length := hw_len ▸ hw2
      have hw_le := List.pairwise_iff_getElem.mp hw_sort.pairwise _ _ hw1 hw2 (Nat.lt_succ_self _)
      have hsub := c.getElem_toPartitionRowLens_sub_succ hic
      have hnot_mod : ¬ c.blocks[(runEndIndices m c.toPartitionRowLens)[j]'hj_lt]'(
          c.blocks_length ▸ Nat.lt_of_succ_lt hic) ≡ 1 [MOD m + 1] := by
        rw [← hsub, modEq_one_sub_succ_iff hw_le]; exact hne_mod
      have hgt := (hmem _ (List.getElem_mem _)).resolve_left hnot_mod; omega

private lemma countP_blocks_shiftLast {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (c : Composition n) :
    (shiftLastComp hn m c).blocks.countP (fun x ↦ decide (x < m + 1)) =
      (c.toPartitionRowLens.zipWith (· - ·) c.toPartitionRowLens.tail).countP
        (fun g ↦ decide (g < m)) := by
  rw [shiftLastComp_blocks, List.countP_append, List.countP_singleton]
  have h1 := c.one_le_blocks (List.getLast_mem (blocks_ne_nil hn c))
  simp only [decide_eq_false (by omega : ¬ c.blocks.getLast (blocks_ne_nil hn c) + m < m + 1),
    Bool.false_eq_true, ↓reduceIte, add_zero, blocks_dropLast_eq_zipWith_rowLens hn c]
  have haux : ∀ l : List ℕ,
      (l.zipWith (fun a b ↦ a - b + 1) l.tail).countP (fun x ↦ decide (x < m + 1)) =
        (l.zipWith (· - ·) l.tail).countP (fun g ↦ decide (g < m)) := by
    intro l; induction l with | nil => simp | cons a xs ih =>
      rcases xs with - | ⟨b, ys⟩
      · simp
      · simp only [List.tail_cons] at ih
        simp only [List.tail_cons, List.zipWith_cons_cons, List.countP_cons, ih]; simp
  exact haux c.toPartitionRowLens

private lemma isFuTangFamily2_toSigmaPartition_iff {n : ℕ} (hn : 1 ≤ n) (m k : ℕ)
    (c : Composition n) :
    IsFuTangFamily2 m k c.toSigmaPartition ↔
      shiftLastComp hn m c ∈ Composition.huangRight n (m + 1) k := by
  rw [isFuTangFamily2_def, Composition.mem_huangRight]
  simp only [Composition.toSigmaPartition_parts_sort, countP_blocks_shiftLast]
  have hw_len := c.length_toPartitionRowLens; have hc'_len := shiftLastComp_length hn m c
  refine and_congr_right fun _ ↦ ⟨fun h i hi hlt ↦ ?_, fun h i hi hgap_lt ↦ ?_⟩
  · have hi' : i < c.length := hc'_len ▸ hi
    have hnot_last : i + 1 < c.length := by
      by_contra hge
      have hlast_val :
          (shiftLastComp hn m c).blocks[i]'(by rw [Composition.blocks_length]; exact hi) =
            c.blocks.getLast (blocks_ne_nil hn c) + m := by
        rw [← shiftLastComp_getLast hn m c, List.getLast_eq_getElem]
        congr 1; rw [Composition.blocks_length, hc'_len]; omega
      have h1 := c.one_le_blocks (List.getLast_mem (blocks_ne_nil hn c)); omega
    have hsub_i := c.getElem_toPartitionRowLens_sub_succ hnot_last
    rw [shiftLastComp_getElem_lt hn m c hnot_last] at hlt
    rcases h i (hw_len.symm ▸ hnot_last) (by omega) with ⟨hi_pos, _, hprev_gap, hnext⟩
    rw [Composition.isHuangValidSmallIndex_iff]
    have hprev_lt : i - 1 + 1 < c.length := by omega
    have hsub_prev := c.getElem_toPartitionRowLens_sub_succ hprev_lt
    simp only [Nat.sub_add_cancel hi_pos] at hsub_prev
    have hi_c' : i + 1 < (shiftLastComp hn m c).length := by rw [hc'_len]; exact hnot_last
    refine ⟨hi_pos, hi_c', by omega, hi_c', ?_, ?_⟩
    · rw [shiftLastComp_getElem_lt hn m c hprev_lt]; omega
    · rcases hnext with hlast_w | ⟨h2, hnext_gap⟩
      · left; omega
      · right; have hnext_lt : i + 1 + 1 < c.length := hw_len ▸ h2
        have hsub_next := c.getElem_toPartitionRowLens_sub_succ hnext_lt
        simp only [Nat.add_assoc, Nat.reduceAdd] at hsub_next
        rw [shiftLastComp_getElem_lt hn m c hnext_lt]; omega
  · have hi_c : i + 1 < c.length := hw_len ▸ hi
    have hsub_i := c.getElem_toPartitionRowLens_sub_succ hi_c
    have hvalid := h i (hc'_len ▸ Nat.lt_of_succ_lt hi_c)
      (by rw [shiftLastComp_getElem_lt hn m c hi_c]; omega)
    rw [Composition.isHuangValidSmallIndex_iff] at hvalid
    rcases hvalid with ⟨hi_pos, hi_next, _, _, hprev_ge, hnext⟩
    have hprev_lt : i - 1 + 1 < c.length := by omega
    have hsub_prev := c.getElem_toPartitionRowLens_sub_succ hprev_lt
    simp only [Nat.sub_add_cancel hi_pos] at hsub_prev
    rw [shiftLastComp_getElem_lt hn m c hprev_lt] at hprev_ge
    refine ⟨hi_pos, by omega, by omega, ?_⟩
    by_cases hlast_c' : i + 1 = (shiftLastComp hn m c).length - 1
    · left; omega
    · right; have h2_c : i + 1 + 1 < c.length := by omega
      have hsub_next := c.getElem_toPartitionRowLens_sub_succ h2_c
      simp only [Nat.add_assoc, Nat.reduceAdd] at hsub_next
      have hgt_next := hnext.resolve_left hlast_c'
      rw [shiftLastComp_getElem_lt hn m c h2_c] at hgt_next; exact ⟨hw_len.symm ▸ h2_c, by omega⟩

private lemma huangRight_last_ge {n m k : ℕ} {c' : Composition (n + (m + 1) - 1)}
    (hc' : c' ∈ Composition.huangRight n (m + 1) k) (hne' : c'.blocks ≠ []) :
    m + 1 ≤ c'.blocks.getLast hne' := by
  by_contra hlt; have hpos : 0 < c'.length := List.length_pos_of_ne_nil hne'
  have hlt' : c'.blocks[c'.length - 1]'(Nat.sub_lt hpos Nat.one_pos) < m + 1 := by
    rw [← List.getLast_eq_getElem hne']; exact Nat.lt_of_not_ge hlt
  have hv :=
    (Composition.mem_huangRight.mp hc').2 (c'.length - 1) (Nat.sub_lt hpos Nat.one_pos) hlt'
  rw [Composition.isHuangValidSmallIndex_iff] at hv; omega

/-- Canonical equivalence between `fuTangFamily1Repaired n m k` and `Composition.huangLeft n
(m + 1) k` via `Composition.perimeterEquiv n` for `1 ≤ n`. -/
def fuTangFamily1RepairedEquiv (n m k : ℕ) (hn : 1 ≤ n) :
    fuTangFamily1Repaired n m k ≃ Composition.huangLeft n (m + 1) k :=
  (perimFinsetEquiv (fuTangFamily1Repaired n m k) (IsFuTangFamily1Repaired m k)
    (· ∈ Composition.huangLeft n (m + 1) k) (fun _ ↦ mem_fuTangFamily1Repaired)
    (isFuTangFamily1Repaired_toSigmaPartition_iff hn m k)).trans
    ⟨fun c ↦ ⟨c.1, c.2⟩, fun c ↦ ⟨c.1, c.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence between `fuTangFamily2 n m k` and `Composition.huangRight n (m + 1) k`
via `Composition.perimeterEquiv n` and shifting the last block by `m` for `1 ≤ n`. -/
def fuTangFamily2Equiv (n m k : ℕ) (hn : 1 ≤ n) :
    fuTangFamily2 n m k ≃ Composition.huangRight n (m + 1) k :=
  (perimFinsetEquiv (fuTangFamily2 n m k) (IsFuTangFamily2 m k)
    (fun c ↦ shiftLastComp hn m c ∈ Composition.huangRight n (m + 1) k)
    (fun _ ↦ mem_fuTangFamily2) (isFuTangFamily2_toSigmaPartition_iff hn m k)).trans
    (shiftLastSubtypeEquiv hn m
      (fun c ↦ shiftLastComp hn m c ∈ Composition.huangRight n (m + 1) k)
      (· ∈ Composition.huangRight n (m + 1) k) (fun _ ↦ Iff.rfl)
      (fun _ hc' hne' ↦ huangRight_last_ge hc' hne'))

/-- **Repaired Fu–Tang refinement** (`draft.tex:115-135, 406-423`,
): for all `n, m ≥ 1` and `k ≥ 0`,
`fuTangFamily1Repaired n m k` and `fuTangFamily2 n m k` have the same cardinality. -/
theorem fu_tang_generalization_repaired (n m k : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (fuTangFamily1Repaired n m k).card = (fuTangFamily2 n m k).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe,
    Fintype.card_congr (fuTangFamily1RepairedEquiv n m k hn),
    Fintype.card_congr (fuTangFamily2Equiv n m k hn), Fintype.card_coe, Fintype.card_coe]
  exact huang_composition_theorem n (m + 1) k hn (by omega)

end Papers.arxiv_2302_00645
