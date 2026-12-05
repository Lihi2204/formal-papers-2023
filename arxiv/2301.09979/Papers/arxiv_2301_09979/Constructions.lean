module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: János Barát, Zoltán L. Blázsik, "General
   sharp upper bounds on the total coalition number", arXiv:2301.09979,
   https://arxiv.org/abs/2301.09979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2301_09979.Basic

/-!
# Sharp Lower-Bound Constructions for the Total Coalition Number

Formalizes the sharpness constructions showing tightness of the quadratic upper bound on
`totalCoalitionNumber G` in terms of `G.maxDegree` and of the joint bound in terms of
`G.minDegree` and `G.maxDegree`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_09979.totalCoalitionNumber_top_fin_two`:
  $TC(K_2) = 2$ for $\Delta = 1$.
- `Papers.arxiv_2301_09979.totalCoalitionNumber_cycleGraph_four`:
  $TC(C_4) = 4$ for $\Delta = 2$.
- `Papers.arxiv_2301_09979.ThreeBlockVertex`, `Papers.arxiv_2301_09979.threeBlockPos`,
  `Papers.arxiv_2301_09979.threeBlockGraph`, `Papers.arxiv_2301_09979.threeBlockClassIdx`,
  `Papers.arxiv_2301_09979.threeBlockClass`, `Papers.arxiv_2301_09979.threeBlockPartition`:
  the unified three-block graph and total coalition partition with $s + sk$ classes.
- `Papers.arxiv_2301_09979.threeBlockGraph_maxDegree` and
  `Papers.arxiv_2301_09979.threeBlockGraph_minDegree`: exact maximum degree $s - 1 + k$ and
  minimum degree $s$ of the three-block graph.
- `Papers.arxiv_2301_09979.isTotalCoalitionPartition_threeBlockGraph`: verification that the
  three-block partition is a total coalition partition.
- `Papers.arxiv_2301_09979.exists_totalCoalitionNumber_ge_of_even_ge_four` and
  `Papers.arxiv_2301_09979.exists_totalCoalitionNumber_ge_of_odd_ge_three`: parity-split
  quadratic lower-bound constructions for even $\Delta \ge 4$ and odd $\Delta \ge 3$.
- `Papers.arxiv_2301_09979.exists_totalCoalitionNumber_sharp`,
  `Papers.arxiv_2301_09979.exists_totalCoalitionNumber_sharp_real`, and
  `Papers.arxiv_2301_09979.exists_totalCoalitionNumber_sharp_of_one_le`: combined sharpness
  constructions for all $\Delta \ge 3$ and all $\Delta \ge 1$.
- `Papers.arxiv_2301_09979.exists_totalCoalitionNumber_minmax_sharp` and
  `Papers.arxiv_2301_09979.exists_totalCoalitionNumber_minmax_of_two_le`: sharpness of the
  $\delta, \Delta$ bound for $\Delta \ge 2$ and $1 \le \delta < \lfloor(\Delta + 2)/2\rfloor$.

## Source correspondence

Corresponds to Section 3 ( and Remark at lines 217–219) and Section 4 of `arXiv:2301.09979`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_09979

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Small Sharp Constructions (Δ = 1 and Δ = 2) -/

section SmallCases

private lemma le_totalCoalitionNumber_of_singleton_pairs {n : ℕ} (G : SimpleGraph (Fin n))
    (hpair : ∀ i : Fin n, ∃ j : Fin n, j ≠ i ∧
      IsTotalDominatingSet G (({i} : Set (Fin n)) ∪ {j})) :
    n ≤ totalCoalitionNumber G := by
  let C : Fin n → Finset (Fin n) := fun i ↦ {i}
  have hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j) := fun _ _ hij ↦
    Finset.disjoint_singleton.mpr hij
  have hne : ∀ i : Fin n, (C i).Nonempty := fun i ↦ ⟨i, Finset.mem_singleton_self i⟩
  have hcov : ∀ v : Fin n, ∃ i : Fin n, v ∈ C i := fun v ↦ ⟨v, Finset.mem_singleton_self v⟩
  let P := finpartitionOfIndexed C hdisj hne hcov
  have hnot : ∀ A ∈ P.parts, ¬ IsTotalDominatingSet G (A : Set (Fin n)) := by
    intro A hA hdom
    obtain ⟨i, rfl⟩ := (mem_finpartitionOfIndexed_parts C hdisj hne hcov A).mp hA
    obtain ⟨u, hu, hadj⟩ := hdom i
    simp only [C, Finset.coe_singleton, Set.mem_singleton_iff] at hu
    exact G.ne_of_adj hadj hu.symm
  have hpart_pair : ∀ A ∈ P.parts, ∃ B ∈ P.parts, B ≠ A ∧
      IsTotalDominatingSet G ((A : Set (Fin n)) ∪ (B : Set (Fin n))) := by
    intro A hA
    obtain ⟨i, rfl⟩ := (mem_finpartitionOfIndexed_parts C hdisj hne hcov A).mp hA
    obtain ⟨j, hji, hdom⟩ := hpair i
    refine ⟨C j, (mem_finpartitionOfIndexed_parts C hdisj hne hcov _).mpr ⟨j, rfl⟩,
      fun h ↦ hji (Finset.singleton_injective h), ?_⟩
    simpa [C] using hdom
  have hP := isTotalCoalitionPartition_of_forall_not_dom _ P hnot hpart_pair
  have hcard : P.parts.card = n := by
    simpa using finpartitionOfIndexed_parts_card C Finset.singleton_injective hdisj hne hcov
  exact le_of_eq_of_le hcard.symm (le_totalCoalitionNumber_of_isTotalCoalitionPartition hP)

/-- For $\Delta = 1$, the complete graph $K_2$ has total coalition number $2$. -/
theorem totalCoalitionNumber_top_fin_two :
    totalCoalitionNumber (⊤ : SimpleGraph (Fin 2)) = 2 := by
  refine le_antisymm ((totalCoalitionNumber_le_card _).trans_eq (by simp)) ?_
  refine le_totalCoalitionNumber_of_singleton_pairs _ fun i ↦ ?_
  have hne : i + 1 ≠ i := fun h ↦ absurd (add_eq_left.mp h) (by decide)
  refine ⟨i + 1, hne, fun v ↦ ?_⟩
  by_cases hvi : v = i
  · exact ⟨i + 1, Set.mem_union_right _ rfl, by simp [hvi, hne.symm]⟩
  · exact ⟨i, Set.mem_union_left _ rfl, hvi⟩

private lemma cycleGraph_four_adj_or (i v : Fin 4) :
    (cycleGraph 4).Adj v i ∨ (cycleGraph 4).Adj v (i + 1) := by
  revert i v; decide

/-- For $\Delta = 2$, the $4$-cycle $C_4$ has total coalition number $4$. -/
theorem totalCoalitionNumber_cycleGraph_four :
    totalCoalitionNumber (cycleGraph 4) = 4 := by
  refine le_antisymm ((totalCoalitionNumber_le_card _).trans_eq (by simp)) ?_
  refine le_totalCoalitionNumber_of_singleton_pairs _ fun i ↦ ?_
  have hne : i + 1 ≠ i := fun h ↦ absurd (add_eq_left.mp h) (by decide)
  refine ⟨i + 1, hne, fun v ↦ ?_⟩
  rcases cycleGraph_four_adj_or i v with h | h
  · exact ⟨i, Set.mem_union_left _ rfl, h⟩
  · exact ⟨i + 1, Set.mem_union_right _ rfl, h⟩

end SmallCases

/-! ### 2. Unified Three-Block Construction -/

section ThreeBlock

/-- Vertex type for the unified three-block construction: `s` first-block clique vertices, `s * k`
second-block leaf vertices, and `2 * g * s` third-block gadget vertices. -/
abbrev ThreeBlockVertex (s k g : ℕ) : Type :=
  Fin s ⊕ (Fin s × Fin k) ⊕ (Fin g × Bool × Fin s)

/-- Linear index in `[0, (s - 1) * k)` of a second-block vertex `(i, j)` relative to a distinct
third-block class `i' ≠ i`. -/
def threeBlockPos {s : ℕ} (k : ℕ) (i i' : Fin s) (j : Fin k) : ℕ :=
  (if i.val < i'.val then i.val else i.val - 1) * k + j.val

lemma threeBlockPos_def {s : ℕ} (k : ℕ) (i i' : Fin s) (j : Fin k) :
    threeBlockPos k i i' j = (if i.val < i'.val then i.val else i.val - 1) * k + j.val :=
  rfl

private lemma threeBlockPos_lt {s k : ℕ} {i i' : Fin s} (hij : i ≠ i') (j : Fin k) :
    threeBlockPos k i i' j < (s - 1) * k := by
  have hi : (if i.val < i'.val then i.val else i.val - 1) + 1 ≤ s - 1 := by
    split_ifs with h
    · have hi' : i'.val < s := i'.isLt; omega
    · have hne : i.val ≠ i'.val := Fin.val_ne_of_ne hij
      have hi_lt : i.val < s := i.isLt
      omega
  calc
    threeBlockPos k i i' j
        = (if i.val < i'.val then i.val else i.val - 1) * k + j.val := rfl
    _ < (if i.val < i'.val then i.val else i.val - 1) * k + k := Nat.add_lt_add_left j.isLt _
    _ = ((if i.val < i'.val then i.val else i.val - 1) + 1) * k := (Nat.add_one_mul _ _).symm
    _ ≤ (s - 1) * k := Nat.mul_le_mul_right k hi

private lemma threeBlockPos_injOn {s k : ℕ} {i₁ i₂ i' : Fin s} {j₁ j₂ : Fin k}
    (h₁ : i₁ ≠ i') (h₂ : i₂ ≠ i')
    (heq : threeBlockPos k i₁ i' j₁ = threeBlockPos k i₂ i' j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  let a₁ : ℕ := if i₁.val < i'.val then i₁.val else i₁.val - 1
  let a₂ : ℕ := if i₂.val < i'.val then i₂.val else i₂.val - 1
  have hsum : a₁ * k + j₁.val = a₂ * k + j₂.val := heq
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : a₁ * k + j₁.val < (a₁ + 1) * k := by
        rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j₁.isLt _
      have h2 : (a₁ + 1) * k ≤ a₂ * k := Nat.mul_le_mul_right k hlt
      omega
    · have h1 : a₂ * k + j₂.val < (a₂ + 1) * k := by
        rw [Nat.add_one_mul]; exact Nat.add_lt_add_left j₂.isLt _
      have h2 : (a₂ + 1) * k ≤ a₁ * k := Nat.mul_le_mul_right k hgt
      omega
  rw [ha] at hsum
  have hj : j₁ = j₂ := Fin.ext (by omega)
  have hval1 : i₁.val ≠ i'.val := Fin.val_ne_of_ne h₁
  have hval2 : i₂.val ≠ i'.val := Fin.val_ne_of_ne h₂
  have hi : i₁ = i₂ := by
    apply Fin.ext
    dsimp only [a₁, a₂] at ha
    split_ifs at ha with c₁ c₂ <;> omega
  exact ⟨hi, hj⟩

/-- Unified three-block graph on `ThreeBlockVertex s k g` with capacity `cap` for second-to-third
block cross-edges per third-block vertex. -/
def threeBlockGraph (s k g cap : ℕ) : SimpleGraph (ThreeBlockVertex s k g) where
  Adj x y := match x, y with
    | .inl i, .inl i' => i ≠ i'
    | .inl i, .inr (.inl p) => i = p.1
    | .inr (.inl p), .inl i' => p.1 = i'
    | .inr (.inl p), .inr (.inr q) =>
        q.2.2 ≠ p.1 ∧ threeBlockPos k p.1 q.2.2 p.2 / cap = 2 * q.1.val + cond q.2.1 1 0
    | .inr (.inr q), .inr (.inl p) =>
        q.2.2 ≠ p.1 ∧ threeBlockPos k p.1 q.2.2 p.2 / cap = 2 * q.1.val + cond q.2.1 1 0
    | .inr (.inr q), .inr (.inr q') =>
        q.1 = q'.1 ∧ ((q.2.1 = q'.2.1 ∧ q.2.2 ≠ q'.2.2) ∨
          (q.2.1 ≠ q'.2.1 ∧ q.2.2 = q'.2.2))
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with i | p | q <;> rcases y with i' | p' | q' <;> simp only at h ⊢
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h
    · exact h
    · rcases h with ⟨ht, ⟨hb, hi⟩ | ⟨hb, hi⟩⟩
      · exact ⟨ht.symm, Or.inl ⟨hb.symm, hi.symm⟩⟩
      · exact ⟨ht.symm, Or.inr ⟨hb.symm, hi.symm⟩⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | p | q <;> simp only at h
    · exact h rfl
    · rcases h with ⟨_, ⟨_, hi⟩ | ⟨hb, _⟩⟩
      · exact hi rfl
      · exact hb rfl⟩

/-- Decidability of adjacency in `threeBlockGraph s k g cap`. -/
instance instDecidableRelThreeBlockGraph (s k g cap : ℕ) :
    DecidableRel (threeBlockGraph s k g cap).Adj
  | .inl i, .inl i' => inferInstanceAs (Decidable (i ≠ i'))
  | .inl i, .inr (.inl p) => inferInstanceAs (Decidable (i = p.1))
  | .inl _, .inr (.inr _) => inferInstanceAs (Decidable False)
  | .inr (.inl p), .inl i' => inferInstanceAs (Decidable (p.1 = i'))
  | .inr (.inl _), .inr (.inl _) => inferInstanceAs (Decidable False)
  | .inr (.inl p), .inr (.inr q) =>
      inferInstanceAs (Decidable
        (q.2.2 ≠ p.1 ∧ threeBlockPos k p.1 q.2.2 p.2 / cap = 2 * q.1.val + cond q.2.1 1 0))
  | .inr (.inr _), .inl _ => inferInstanceAs (Decidable False)
  | .inr (.inr q), .inr (.inl p) =>
      inferInstanceAs (Decidable
        (q.2.2 ≠ p.1 ∧ threeBlockPos k p.1 q.2.2 p.2 / cap = 2 * q.1.val + cond q.2.1 1 0))
  | .inr (.inr q), .inr (.inr q') =>
      inferInstanceAs (Decidable
        (q.1 = q'.1 ∧ ((q.2.1 = q'.2.1 ∧ q.2.2 ≠ q'.2.2) ∨
          (q.2.1 ≠ q'.2.1 ∧ q.2.2 = q'.2.2))))

@[simp] lemma threeBlockGraph_adj_inl_inl (s k g cap : ℕ) (i i' : Fin s) :
    (threeBlockGraph s k g cap).Adj (.inl i) (.inl i') ↔ i ≠ i' := Iff.rfl

@[simp] lemma threeBlockGraph_adj_inl_inr_inl (s k g cap : ℕ) (i : Fin s) (p : Fin s × Fin k) :
    (threeBlockGraph s k g cap).Adj (.inl i) (.inr (.inl p)) ↔ i = p.1 := Iff.rfl

@[simp] lemma threeBlockGraph_adj_inr_inl_inl (s k g cap : ℕ) (p : Fin s × Fin k) (i' : Fin s) :
    (threeBlockGraph s k g cap).Adj (.inr (.inl p)) (.inl i') ↔ p.1 = i' := Iff.rfl

@[simp] lemma threeBlockGraph_adj_inl_inr_inr (s k g cap : ℕ) (i : Fin s)
    (q : Fin g × Bool × Fin s) :
    (threeBlockGraph s k g cap).Adj (.inl i) (.inr (.inr q)) ↔ False := Iff.rfl

@[simp] lemma threeBlockGraph_adj_inr_inr_inl (s k g cap : ℕ) (q : Fin g × Bool × Fin s)
    (i : Fin s) :
    (threeBlockGraph s k g cap).Adj (.inr (.inr q)) (.inl i) ↔ False := Iff.rfl

@[simp] lemma threeBlockGraph_adj_inr_inl_inr_inl (s k g cap : ℕ) (p q : Fin s × Fin k) :
    (threeBlockGraph s k g cap).Adj (.inr (.inl p)) (.inr (.inl q)) ↔ False := Iff.rfl

@[simp] lemma threeBlockGraph_adj_inr_inl_inr_inr (s k g cap : ℕ) (p : Fin s × Fin k)
    (q : Fin g × Bool × Fin s) :
    (threeBlockGraph s k g cap).Adj (.inr (.inl p)) (.inr (.inr q)) ↔
      q.2.2 ≠ p.1 ∧ threeBlockPos k p.1 q.2.2 p.2 / cap = 2 * q.1.val + cond q.2.1 1 0 :=
  Iff.rfl

@[simp] lemma threeBlockGraph_adj_inr_inr_inr_inl (s k g cap : ℕ) (q : Fin g × Bool × Fin s)
    (p : Fin s × Fin k) :
    (threeBlockGraph s k g cap).Adj (.inr (.inr q)) (.inr (.inl p)) ↔
      q.2.2 ≠ p.1 ∧ threeBlockPos k p.1 q.2.2 p.2 / cap = 2 * q.1.val + cond q.2.1 1 0 :=
  Iff.rfl

@[simp] lemma threeBlockGraph_adj_inr_inr_inr_inr (s k g cap : ℕ)
    (q q' : Fin g × Bool × Fin s) :
    (threeBlockGraph s k g cap).Adj (.inr (.inr q)) (.inr (.inr q')) ↔
      q.1 = q'.1 ∧ ((q.2.1 = q'.2.1 ∧ q.2.2 ≠ q'.2.2) ∨ (q.2.1 ≠ q'.2.1 ∧ q.2.2 = q'.2.2)) :=
  Iff.rfl

/-- Map sending each vertex of `ThreeBlockVertex s k g` to its partition class index in
`Fin s ⊕ (Fin s × Fin k)`. -/
def threeBlockClassIdx {s k g : ℕ} : ThreeBlockVertex s k g → Fin s ⊕ (Fin s × Fin k)
  | .inl i => .inl i
  | .inr (.inl p) => .inr p
  | .inr (.inr q) => .inl q.2.2

@[simp] lemma threeBlockClassIdx_inl {s k g : ℕ} (i : Fin s) :
    (threeBlockClassIdx (.inl i : ThreeBlockVertex s k g) : Fin s ⊕ (Fin s × Fin k)) = .inl i :=
  rfl

@[simp] lemma threeBlockClassIdx_inr_inl {s k g : ℕ} (p : Fin s × Fin k) :
    (threeBlockClassIdx (.inr (.inl p) : ThreeBlockVertex s k g) :
      Fin s ⊕ (Fin s × Fin k)) = .inr p :=
  rfl

@[simp] lemma threeBlockClassIdx_inr_inr {s k g : ℕ} (q : Fin g × Bool × Fin s) :
    (threeBlockClassIdx (.inr (.inr q) : ThreeBlockVertex s k g) :
      Fin s ⊕ (Fin s × Fin k)) = .inl q.2.2 :=
  rfl

/-- The partition class of `threeBlockPartition` indexed by `a : Fin s ⊕ (Fin s × Fin k)`. -/
def threeBlockClass (s k g : ℕ) (a : Fin s ⊕ (Fin s × Fin k)) :
    Finset (ThreeBlockVertex s k g) :=
  Finset.univ.filter fun x ↦ threeBlockClassIdx x = a

@[simp] lemma mem_threeBlockClass (s k g : ℕ) (a : Fin s ⊕ (Fin s × Fin k))
    (x : ThreeBlockVertex s k g) :
    x ∈ threeBlockClass s k g a ↔ threeBlockClassIdx x = a := by
  simp [threeBlockClass]

/-- Distinct partition class indices yield disjoint `threeBlockClass` finsets. -/
lemma threeBlockClass_pairwise_disjoint (s k g : ℕ) :
    Pairwise fun a b ↦ Disjoint (threeBlockClass s k g a) (threeBlockClass s k g b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro x hxa hxb
  rw [mem_threeBlockClass] at hxa hxb
  exact hab (hxa.symm.trans hxb)

/-- Every `threeBlockClass s k g a` finset is nonempty. -/
lemma threeBlockClass_nonempty (s k g : ℕ) (a : Fin s ⊕ (Fin s × Fin k)) :
    (threeBlockClass s k g a).Nonempty := by
  rcases a with i | p
  · exact ⟨.inl i, (mem_threeBlockClass s k g (.inl i) (.inl i)).mpr rfl⟩
  · exact ⟨.inr (.inl p), (mem_threeBlockClass s k g (.inr p) (.inr (.inl p))).mpr rfl⟩

/-- Every vertex belongs to some `threeBlockClass s k g a`. -/
lemma threeBlockClass_covers (s k g : ℕ) (x : ThreeBlockVertex s k g) :
    ∃ a, x ∈ threeBlockClass s k g a :=
  ⟨threeBlockClassIdx x, (mem_threeBlockClass s k g _ _).mpr rfl⟩

private lemma threeBlockClass_injective (s k g : ℕ) :
    Function.Injective (threeBlockClass s k g) := by
  intro a b hab
  obtain ⟨x, hx⟩ := threeBlockClass_nonempty s k g a
  have hxb : x ∈ threeBlockClass s k g b := hab ▸ hx
  rw [mem_threeBlockClass] at hx hxb
  exact hx.symm.trans hxb

/-- Total coalition partition of `threeBlockGraph s k g cap` into `s` large classes and `s * k`
singleton classes. -/
noncomputable def threeBlockPartition (s k g : ℕ) :
    Finpartition (Finset.univ : Finset (ThreeBlockVertex s k g)) :=
  finpartitionOfIndexed (threeBlockClass s k g) (threeBlockClass_pairwise_disjoint s k g)
    (threeBlockClass_nonempty s k g) (threeBlockClass_covers s k g)

@[simp] lemma threeBlockPartition_parts_card (s k g : ℕ) :
    (threeBlockPartition s k g).parts.card = s + s * k := by
  rw [threeBlockPartition, finpartitionOfIndexed_parts_card _ (threeBlockClass_injective s k g)]
  simp

private lemma threeBlock_degree_split (s k g cap : ℕ) (v : ThreeBlockVertex s k g) :
    (threeBlockGraph s k g cap).degree v =
      ((threeBlockGraph s k g cap).neighborFinset v).toLeft.card +
        (((threeBlockGraph s k g cap).neighborFinset v).toRight.toLeft.card +
          ((threeBlockGraph s k g cap).neighborFinset v).toRight.toRight.card) := by
  rw [← card_neighborFinset_eq_degree,
    ← Finset.card_toLeft_add_card_toRight (u := (threeBlockGraph s k g cap).neighborFinset v),
    ← Finset.card_toLeft_add_card_toRight
      (u := ((threeBlockGraph s k g cap).neighborFinset v).toRight)]

/-- Degree of every first-block vertex `.inl i` in `threeBlockGraph s k g cap` is `s - 1 + k`. -/
theorem threeBlockGraph_degree_inl (s k g cap : ℕ) (i : Fin s) :
    (threeBlockGraph s k g cap).degree (.inl i) = s - 1 + k := by
  rw [threeBlock_degree_split]
  have h1 : ((threeBlockGraph s k g cap).neighborFinset (.inl i)).toLeft =
      Finset.univ.erase i := by
    ext a; simp [mem_neighborFinset, ne_comm]
  have h2 : ((threeBlockGraph s k g cap).neighborFinset (.inl i)).toRight.toLeft =
      Finset.univ.image (fun j : Fin k ↦ (i, j)) := by
    ext ⟨a, j⟩; simp [mem_neighborFinset, eq_comm]
  have h3 : ((threeBlockGraph s k g cap).neighborFinset (.inl i)).toRight.toRight = ∅ := by
    ext q; simp [mem_neighborFinset]
  rw [h1, h2, h3, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
    Finset.card_univ, Fintype.card_fin, Finset.card_empty, add_zero]

private lemma exists_unique_block3_match {s k g cap : ℕ}
    (hfit : (s - 1) * k ≤ 2 * g * cap) (i i' : Fin s) (hij : i' ≠ i) (j : Fin k) :
    ∃ t : Fin g, ∃ bit : Bool,
      threeBlockPos k i i' j / cap = 2 * t.val + cond bit 1 0 := by
  have hlt : threeBlockPos k i i' j < cap * (2 * g) := by
    rw [mul_comm cap (2 * g)]
    exact (threeBlockPos_lt hij.symm j).trans_le hfit
  have hdiv : threeBlockPos k i i' j / cap < 2 * g := Nat.div_lt_of_lt_mul hlt
  let q : ℕ := threeBlockPos k i i' j / cap
  let t : Fin g := ⟨q / 2, by omega⟩
  let bit : Bool := decide (q % 2 = 1)
  refine ⟨t, bit, ?_⟩
  by_cases hmod : q % 2 = 1
  · simp only [q, t, bit, hmod, decide_true, Bool.cond_true]; omega
  · simp only [q, t, bit, hmod, decide_false, Bool.cond_false]; omega

/-- Degree of every second-block vertex `.inr (.inl (i, j))` in `threeBlockGraph s k g cap` is
`s` when `(s - 1) * k ≤ 2 * g * cap`. -/
theorem threeBlockGraph_degree_inr_inl {s k g cap : ℕ}
    (hfit : (s - 1) * k ≤ 2 * g * cap) (i : Fin s) (j : Fin k) :
    (threeBlockGraph s k g cap).degree (.inr (.inl (i, j))) = s := by
  rw [threeBlock_degree_split]
  have h1 : ((threeBlockGraph s k g cap).neighborFinset (.inr (.inl (i, j)))).toLeft = {i} := by
    ext a; simp [mem_neighborFinset, eq_comm]
  have h2 :
      ((threeBlockGraph s k g cap).neighborFinset (.inr (.inl (i, j)))).toRight.toLeft = ∅ := by
    ext p; simp [mem_neighborFinset]
  have h3 :
      ((threeBlockGraph s k g cap).neighborFinset (.inr (.inl (i, j)))).toRight.toRight.card =
        s - 1 := by
    let S3 := ((threeBlockGraph s k g cap).neighborFinset (.inr (.inl (i, j)))).toRight.toRight
    have hbij : S3.card = (Finset.univ.erase i : Finset (Fin s)).card := by
      refine Finset.card_bij (fun q _ ↦ q.2.2) (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
        (fun i' hi' ↦ ?_)
      · simp only [S3, Finset.mem_toRight, mem_neighborFinset,
          threeBlockGraph_adj_inr_inl_inr_inr] at hq
        exact Finset.mem_erase.mpr ⟨hq.1, Finset.mem_univ _⟩
      · simp only [S3, Finset.mem_toRight, mem_neighborFinset,
          threeBlockGraph_adj_inr_inl_inr_inr] at hq₁ hq₂
        rcases q₁ with ⟨t₁, b₁, i₁⟩; rcases q₂ with ⟨t₂, b₂, i₂⟩
        dsimp only at heq; subst heq
        have hqeq : 2 * t₁.val + cond b₁ 1 0 = 2 * t₂.val + cond b₂ 1 0 :=
          hq₁.2.symm.trans hq₂.2
        have hb : b₁ = b₂ := by
          cases b₁ <;> cases b₂ <;> simp only [Bool.cond_true, Bool.cond_false] at hqeq <;>
            first | rfl | omega
        subst hb
        have ht : t₁ = t₂ := Fin.ext (by omega)
        subst ht; rfl
      · rw [Finset.mem_erase] at hi'
        obtain ⟨t, bit, hdiv⟩ := exists_unique_block3_match hfit i i' hi'.1 j
        refine ⟨(t, bit, i'), ?_, rfl⟩
        simp only [S3, Finset.mem_toRight, mem_neighborFinset,
          threeBlockGraph_adj_inr_inl_inr_inr]
        exact ⟨hi'.1, hdiv⟩
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hs : 1 ≤ s := i.pos
  rw [h1, h2, h3, Finset.card_singleton, Finset.card_empty, zero_add]
  omega

private lemma block3_internal_card (s k g cap : ℕ) (t : Fin g) (bit : Bool) (i' : Fin s) :
    ((threeBlockGraph s k g cap).neighborFinset (.inr (.inr (t, bit, i')))).toRight.toRight.card =
      s := by
  let S3 :=
    ((threeBlockGraph s k g cap).neighborFinset (.inr (.inr (t, bit, i')))).toRight.toRight
  have hbij : S3.card = (Finset.univ : Finset (Fin s)).card := by
    refine Finset.card_bij (fun q _ ↦ q.2.2) (fun q _ ↦ Finset.mem_univ _)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun a _ ↦ ?_)
    · simp only [S3, Finset.mem_toRight, mem_neighborFinset,
        threeBlockGraph_adj_inr_inr_inr_inr] at hq₁ hq₂
      rcases q₁ with ⟨t₁, b₁, a₁⟩; rcases q₂ with ⟨t₂, b₂, a₂⟩
      dsimp only at heq; subst heq
      obtain ⟨ht1, h1⟩ := hq₁; obtain ⟨ht2, h2⟩ := hq₂
      have ht : t₁ = t₂ := ht1.symm.trans ht2
      subst ht
      have hb : b₁ = b₂ := by
        rcases h1 with ⟨hb1, ha1⟩ | ⟨hb1, ha1⟩ <;> rcases h2 with ⟨hb2, ha2⟩ | ⟨hb2, ha2⟩
        · exact hb1.symm.trans hb2
        · exact (ha1 ha2).elim
        · exact (ha2 ha1).elim
        · cases bit <;> cases b₁ <;> cases b₂ <;> simp_all
      subst hb; rfl
    · by_cases ha : a = i'
      · subst ha
        refine ⟨(t, !bit, a), ?_, rfl⟩
        simp [S3, Ne.symm (Bool.not_ne_self bit)]
      · refine ⟨(t, bit, a), ?_, rfl⟩
        simp [S3, Ne.symm ha]
  simpa using hbij

/-- Every third-block vertex `.inr (.inr (t, bit, i'))` has degree at least `s` in
`threeBlockGraph s k g cap`. -/
theorem le_threeBlockGraph_degree_inr_inr (s k g cap : ℕ) (t : Fin g) (bit : Bool) (i' : Fin s) :
    s ≤ (threeBlockGraph s k g cap).degree (.inr (.inr (t, bit, i'))) := by
  rw [threeBlock_degree_split, block3_internal_card]; omega

/-- Every third-block vertex `.inr (.inr (t, bit, i'))` has degree at most `s + cap` in
`threeBlockGraph s k g cap` when `s = 1 ∨ 1 ≤ cap`. -/
theorem threeBlockGraph_degree_inr_inr_le {s k g cap : ℕ} (hcap : s = 1 ∨ 1 ≤ cap)
    (t : Fin g) (bit : Bool) (i' : Fin s) :
    (threeBlockGraph s k g cap).degree (.inr (.inr (t, bit, i'))) ≤ s + cap := by
  rw [threeBlock_degree_split, block3_internal_card]
  have h1 :
      ((threeBlockGraph s k g cap).neighborFinset (.inr (.inr (t, bit, i')))).toLeft = ∅ := by
    ext a; simp [mem_neighborFinset]
  have h2 :
      ((threeBlockGraph s k g cap).neighborFinset
        (.inr (.inr (t, bit, i')))).toRight.toLeft.card ≤ cap := by
    rcases hcap with rfl | hcap1
    · have hemp :
          ((threeBlockGraph 1 k g cap).neighborFinset
            (.inr (.inr (t, bit, i')))).toRight.toLeft = ∅ := by
        ext ⟨i, j⟩
        simp only [Finset.mem_toRight, Finset.mem_toLeft, mem_neighborFinset,
          threeBlockGraph_adj_inr_inr_inr_inl, Finset.notMem_empty, iff_false, not_and]
        intro hne; exact (hne (Subsingleton.elim i' i)).elim
      simp [hemp]
    · let S2 :=
        ((threeBlockGraph s k g cap).neighborFinset (.inr (.inr (t, bit, i')))).toRight.toLeft
      let m : ℕ := 2 * t.val + cond bit 1 0
      have hcard_le : S2.card ≤ (Finset.Ico (m * cap) ((m + 1) * cap)).card := by
        refine Finset.card_le_card_of_injOn (fun p ↦ threeBlockPos k p.1 i' p.2) ?_ ?_
        · intro p hp
          simp only [S2, Finset.mem_coe, Finset.mem_toRight, Finset.mem_toLeft,
            mem_neighborFinset, threeBlockGraph_adj_inr_inr_inr_inl] at hp
          rw [Finset.coe_Ico, Set.mem_Ico]
          refine ⟨?_, ?_⟩
          · dsimp only [m]; rw [← hp.2]; exact Nat.div_mul_le_self _ _
          · exact (Nat.div_lt_iff_lt_mul hcap1).mp (hp.2.symm ▸ Nat.lt_succ_self _)
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [S2, Finset.mem_coe, Finset.mem_toRight, Finset.mem_toLeft,
            mem_neighborFinset, threeBlockGraph_adj_inr_inr_inr_inl] at hp₁ hp₂
          have hij := threeBlockPos_injOn hp₁.1.symm hp₂.1.symm heq
          exact Prod.ext hij.1 hij.2
      have hIco : (Finset.Ico (m * cap) ((m + 1) * cap)).card = cap := by
        rw [Nat.card_Ico, Nat.add_one_mul]; omega
      exact hcard_le.trans_eq hIco
  rw [h1, Finset.card_empty, zero_add]; omega

/-- Under `1 ≤ k`, `threeBlockGraph s k g cap` has no isolated vertices. -/
theorem threeBlockGraph_hasNoIsolatedVertices {s k g cap : ℕ} (hk : 1 ≤ k) :
    (threeBlockGraph s k g cap).HasNoIsolatedVertices := by
  rintro (i | ⟨i, j⟩ | ⟨t, bit, i⟩)
  · exact ⟨.inr (.inl (i, ⟨0, hk⟩)), rfl⟩
  · exact ⟨.inl i, rfl⟩
  · exact ⟨.inr (.inr (t, !bit, i)), ⟨rfl, Or.inr ⟨(Bool.not_ne_self bit).symm, rfl⟩⟩⟩

/-- Exact maximum degree of `threeBlockGraph s k g cap`. -/
theorem threeBlockGraph_maxDegree {s k g cap : ℕ} (hs : 1 ≤ s)
    (hcap : s = 1 ∨ 1 ≤ cap) (hcap_ub : s + cap ≤ s - 1 + k)
    (hfit : (s - 1) * k ≤ 2 * g * cap) :
    (threeBlockGraph s k g cap).maxDegree = s - 1 + k := by
  have : Nonempty (ThreeBlockVertex s k g) := ⟨.inl ⟨0, hs⟩⟩
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_) ?_
  · rcases v with i | ⟨i, j⟩ | ⟨t, bit, i⟩
    · rw [threeBlockGraph_degree_inl]
    · rw [threeBlockGraph_degree_inr_inl hfit]; omega
    · exact (threeBlockGraph_degree_inr_inr_le hcap t bit i).trans hcap_ub
  · calc
      s - 1 + k = (threeBlockGraph s k g cap).degree (.inl ⟨0, hs⟩) :=
        (threeBlockGraph_degree_inl s k g cap ⟨0, hs⟩).symm
      _ ≤ (threeBlockGraph s k g cap).maxDegree := degree_le_maxDegree _ _

/-- Exact minimum degree of `threeBlockGraph s k g cap`. -/
theorem threeBlockGraph_minDegree {s k g cap : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hfit : (s - 1) * k ≤ 2 * g * cap) :
    (threeBlockGraph s k g cap).minDegree = s := by
  have : Nonempty (ThreeBlockVertex s k g) := ⟨.inl ⟨0, hs⟩⟩
  refine le_antisymm ?_ (le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_)
  · calc
      (threeBlockGraph s k g cap).minDegree
          ≤ (threeBlockGraph s k g cap).degree (.inr (.inl (⟨0, hs⟩, ⟨0, hk⟩))) :=
        minDegree_le_degree _ _
      _ = s := threeBlockGraph_degree_inr_inl hfit ⟨0, hs⟩ ⟨0, hk⟩
  · rcases v with i | ⟨i, j⟩ | ⟨t, bit, i⟩
    · rw [threeBlockGraph_degree_inl]; omega
    · rw [threeBlockGraph_degree_inr_inl hfit]
    · exact le_threeBlockGraph_degree_inr_inr s k g cap t bit i

private lemma threeBlock_pair_isTotalDominatingSet {s k g cap : ℕ}
    (hfit : (s - 1) * k ≤ 2 * g * cap) (i : Fin s) (j : Fin k) :
    IsTotalDominatingSet (threeBlockGraph s k g cap)
      ((threeBlockClass s k g (.inl i) : Set (ThreeBlockVertex s k g)) ∪
        (threeBlockClass s k g (.inr (i, j)) : Set (ThreeBlockVertex s k g))) := by
  rintro (i' | ⟨i', j'⟩ | ⟨t, bit, i'⟩)
  · by_cases hi : i' = i
    · subst hi
      refine ⟨.inr (.inl (i', j)), Set.mem_union_right _ ?_, rfl⟩
      exact Finset.mem_coe.mpr ((mem_threeBlockClass s k g _ _).mpr rfl)
    · refine ⟨.inl i, Set.mem_union_left _ ?_, hi⟩
      exact Finset.mem_coe.mpr ((mem_threeBlockClass s k g _ _).mpr rfl)
  · by_cases hi : i' = i
    · subst hi
      refine ⟨.inl i', Set.mem_union_left _ ?_, rfl⟩
      exact Finset.mem_coe.mpr ((mem_threeBlockClass s k g _ _).mpr rfl)
    · have hi_ne : i ≠ i' := fun h ↦ hi h.symm
      obtain ⟨t, bit, hdiv⟩ := exists_unique_block3_match hfit i' i hi_ne j'
      refine ⟨.inr (.inr (t, bit, i)), Set.mem_union_left _ ?_, ⟨hi_ne, hdiv⟩⟩
      exact Finset.mem_coe.mpr ((mem_threeBlockClass s k g _ _).mpr rfl)
  · by_cases hi : i' = i
    · subst hi
      refine ⟨.inr (.inr (t, !bit, i')), Set.mem_union_left _ ?_,
        ⟨rfl, Or.inr ⟨(Bool.not_ne_self bit).symm, rfl⟩⟩⟩
      exact Finset.mem_coe.mpr ((mem_threeBlockClass s k g _ _).mpr rfl)
    · refine ⟨.inr (.inr (t, bit, i)), Set.mem_union_left _ ?_, ⟨rfl, Or.inl ⟨rfl, hi⟩⟩⟩
      exact Finset.mem_coe.mpr ((mem_threeBlockClass s k g _ _).mpr rfl)

/-- Under `1 ≤ k` and `(s - 1) * k ≤ 2 * g * cap`, `threeBlockPartition s k g` is a total
coalition partition of `threeBlockGraph s k g cap`. -/
theorem isTotalCoalitionPartition_threeBlockGraph {s k g cap : ℕ} (hk : 1 ≤ k)
    (hfit : (s - 1) * k ≤ 2 * g * cap) :
    IsTotalCoalitionPartition (threeBlockGraph s k g cap) (threeBlockPartition s k g) := by
  refine isTotalCoalitionPartition_of_forall_not_dom _ _ ?_ ?_
  · intro A hA hdom
    obtain ⟨a, rfl⟩ := (mem_finpartitionOfIndexed_parts _ _ _ _ A).mp hA
    rcases a with i | ⟨i, j⟩
    · obtain ⟨u, hu, hadj⟩ := hdom (.inl i)
      have hidx := (mem_threeBlockClass s k g (.inl i) u).mp (Finset.mem_coe.mp hu)
      rcases u with a | ⟨a, b⟩ | ⟨t, bit, a⟩
      · simp only [threeBlockClassIdx_inl, Sum.inl.injEq] at hidx; exact hadj hidx.symm
      · simp at hidx
      · exact hadj
    · obtain ⟨u, hu, hadj⟩ := hdom (.inr (.inl (i, j)))
      have hidx := (mem_threeBlockClass s k g (.inr (i, j)) u).mp (Finset.mem_coe.mp hu)
      rcases u with a | ⟨a, b⟩ | ⟨t, bit, a⟩
      · simp at hidx
      · exact hadj
      · simp at hidx
  · intro A hA
    obtain ⟨a, rfl⟩ := (mem_finpartitionOfIndexed_parts _ _ _ _ A).mp hA
    rcases a with i | ⟨i, j⟩
    · let j₀ : Fin k := ⟨0, hk⟩
      refine ⟨threeBlockClass s k g (.inr (i, j₀)),
        (mem_finpartitionOfIndexed_parts _ _ _ _ _).mpr ⟨.inr (i, j₀), rfl⟩,
        fun h ↦ by have hc := threeBlockClass_injective s k g h; simp at hc,
        threeBlock_pair_isTotalDominatingSet hfit i j₀⟩
    · refine ⟨threeBlockClass s k g (.inl i),
        (mem_finpartitionOfIndexed_parts _ _ _ _ _).mpr ⟨.inl i, rfl⟩,
        fun h ↦ by have hc := threeBlockClass_injective s k g h; simp at hc, ?_⟩
      rw [Set.union_comm]
      exact threeBlock_pair_isTotalDominatingSet hfit i j

/-- Lower bound on the total coalition number of `threeBlockGraph s k g cap`: $s + sk \le TC(G)$.
-/
theorem le_totalCoalitionNumber_threeBlockGraph {s k g cap : ℕ} (hk : 1 ≤ k)
    (hfit : (s - 1) * k ≤ 2 * g * cap) :
    s + s * k ≤ totalCoalitionNumber (threeBlockGraph s k g cap) :=
  (threeBlockPartition_parts_card s k g) ▸
    le_totalCoalitionNumber_of_isTotalCoalitionPartition
      (isTotalCoalitionPartition_threeBlockGraph hk hfit)

end ThreeBlock

/-! ### 3. Sharpness Theorems (Sections 3 and 4) -/

section Sharpness

/-- For every even $\Delta \ge 4$, there exists an isolate-free finite simple graph `G` with
$\Delta(G) = \Delta$ and $TC(G) \ge (\Delta + 2)^2 / 4$. -/
theorem exists_totalCoalitionNumber_ge_of_even_ge_four {Δ : ℕ} (hΔ : 4 ≤ Δ) (heven : Even Δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.HasNoIsolatedVertices ∧ G.maxDegree = Δ ∧
        (Δ + 2) ^ 2 / 4 ≤ totalCoalitionNumber G := by
  obtain ⟨r, rfl⟩ := heven
  have hr2 : 2 ≤ r := by omega
  let s : ℕ := r + 1; let k : ℕ := r; let g : ℕ := (r + 3) / 2; let cap : ℕ := r - 1
  have hs : 1 ≤ s := by omega
  have hk : 1 ≤ k := by omega
  have hcap : s = 1 ∨ 1 ≤ cap := Or.inr (by omega)
  have hcap_ub : s + cap ≤ s - 1 + k := by dsimp only [s, k, cap]; omega
  have hfit : (s - 1) * k ≤ 2 * g * cap := by
    have hg2 : r + 2 ≤ 2 * g := by dsimp only [g]; omega
    calc
      (s - 1) * k = r * r := by dsimp only [s, k]; simp
      _ ≤ r * r + (r - 2) := Nat.le_add_right _ _
      _ = (r + 2) * cap := by
        dsimp only [cap]; zify [show 2 ≤ r from hr2, show 1 ≤ r by omega]; ring
      _ ≤ 2 * g * cap := Nat.mul_le_mul_right cap hg2
  have hΔ_eq : s - 1 + k = r + r := by dsimp only [s, k]; omega
  have htc_eq : (r + r + 2) ^ 2 / 4 = s + s * k := by
    have hsq : (r + r + 2) ^ 2 = 4 * (s + s * k) := by dsimp only [s, k]; ring
    omega
  refine ⟨ThreeBlockVertex s k g, inferInstance, inferInstance, threeBlockGraph s k g cap,
    inferInstance, threeBlockGraph_hasNoIsolatedVertices hk,
    (threeBlockGraph_maxDegree hs hcap hcap_ub hfit).trans hΔ_eq,
    htc_eq ▸ le_totalCoalitionNumber_threeBlockGraph hk hfit⟩

/-- For every odd $\Delta \ge 3$, there exists an isolate-free finite simple graph `G` with
$\Delta(G) = \Delta$ and $TC(G) \ge \frac{\Delta + 1}{2} \cdot \frac{\Delta + 3}{2}$. -/
theorem exists_totalCoalitionNumber_ge_of_odd_ge_three {Δ : ℕ} (hΔ : 3 ≤ Δ) (hodd : Odd Δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.HasNoIsolatedVertices ∧ G.maxDegree = Δ ∧
        ((Δ + 1) / 2) * ((Δ + 3) / 2) ≤ totalCoalitionNumber G := by
  obtain ⟨r, rfl⟩ := hodd
  have hr1 : 1 ≤ r := by omega
  let s : ℕ := r + 1; let k : ℕ := r + 1; let g : ℕ := (r + 2) / 2; let cap : ℕ := r
  have hs : 1 ≤ s := by omega
  have hk : 1 ≤ k := by omega
  have hcap : s = 1 ∨ 1 ≤ cap := Or.inr (by omega)
  have hcap_ub : s + cap ≤ s - 1 + k := by dsimp only [s, k, cap]; omega
  have hfit : (s - 1) * k ≤ 2 * g * cap := by
    have hg2 : r + 1 ≤ 2 * g := by dsimp only [g]; omega
    calc
      (s - 1) * k = (r + 1) * cap := by dsimp only [s, k, cap]; rw [Nat.add_sub_cancel]; ring
      _ ≤ 2 * g * cap := Nat.mul_le_mul_right cap hg2
  have hΔ_eq : s - 1 + k = 2 * r + 1 := by dsimp only [s, k]; omega
  have htc_eq : ((2 * r + 1 + 1) / 2) * ((2 * r + 1 + 3) / 2) = s + s * k := by
    have h1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
    have h2 : (2 * r + 1 + 3) / 2 = r + 2 := by omega
    rw [h1, h2]; dsimp only [s, k]; ring
  refine ⟨ThreeBlockVertex s k g, inferInstance, inferInstance, threeBlockGraph s k g cap,
    inferInstance, threeBlockGraph_hasNoIsolatedVertices hk,
    (threeBlockGraph_maxDegree hs hcap hcap_ub hfit).trans hΔ_eq,
    htc_eq ▸ le_totalCoalitionNumber_threeBlockGraph hk hfit⟩

/-- Sharpness of the quadratic upper bound for all $\Delta \ge 3$: there exists an isolate-free
finite simple graph `G` with $\Delta(G) = \Delta$ and $TC(G) \ge (\Delta + 2)^2 / 4$. -/
theorem exists_totalCoalitionNumber_sharp {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.HasNoIsolatedVertices ∧ G.maxDegree = Δ ∧
        (Δ + 2) ^ 2 / 4 ≤ totalCoalitionNumber G := by
  rcases Nat.even_or_odd Δ with heven | hodd
  · exact exists_totalCoalitionNumber_ge_of_even_ge_four (by
      obtain ⟨r, rfl⟩ := heven; omega) heven
  · obtain ⟨V, _, _, G, _, hG, hmax, htc⟩ := exists_totalCoalitionNumber_ge_of_odd_ge_three hΔ hodd
    have hdiv : (Δ + 2) ^ 2 / 4 = ((Δ + 1) / 2) * ((Δ + 3) / 2) := by
      obtain ⟨r, rfl⟩ := hodd
      have h1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have h2 : (2 * r + 1 + 3) / 2 = r + 2 := by omega
      have hsq : (2 * r + 1 + 2) ^ 2 = 4 * ((r + 1) * (r + 2)) + 1 := by ring
      rw [h1, h2]; omega
    exact ⟨V, inferInstance, inferInstance, G, inferInstance, hG, hmax, hdiv ▸ htc⟩

/-- Real-valued sharpness statement for all $\Delta \ge 3$, matching the piecewise bound
$\frac{\Delta^2}{4} + \Delta + 1$ (even $\Delta$) and $\frac{\Delta^2}{4} + \Delta + \frac{3}{4}$
(odd $\Delta$). -/
theorem exists_totalCoalitionNumber_sharp_real {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.HasNoIsolatedVertices ∧ G.maxDegree = Δ ∧
        (if Even Δ then (Δ : ℝ) ^ 2 / 4 + (Δ : ℝ) + 1
          else (Δ : ℝ) ^ 2 / 4 + (Δ : ℝ) + 3 / 4) ≤ (totalCoalitionNumber G : ℝ) := by
  rcases Nat.even_or_odd Δ with heven | hodd
  · obtain ⟨V, _, _, G, _, hG, hmax, htc⟩ :=
      exists_totalCoalitionNumber_ge_of_even_ge_four (by obtain ⟨r, rfl⟩ := heven; omega) heven
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, hG, hmax, ?_⟩
    simp only [heven, ↓reduceIte]
    obtain ⟨r, rfl⟩ := heven
    have hnat : (r + 1) ^ 2 ≤ totalCoalitionNumber G := by
      have hsq : (r + r + 2) ^ 2 = 4 * (r + 1) ^ 2 := by ring
      omega
    have hreal : ((r + 1 : ℕ) : ℝ) ^ 2 ≤ (totalCoalitionNumber G : ℝ) := by exact_mod_cast hnat
    have heq : (((r + r : ℕ) : ℝ) ^ 2 / 4 + ((r + r : ℕ) : ℝ) + 1) =
        ((r + 1 : ℕ) : ℝ) ^ 2 := by push_cast; ring
    exact heq ▸ hreal
  · obtain ⟨V, _, _, G, _, hG, hmax, htc⟩ := exists_totalCoalitionNumber_ge_of_odd_ge_three hΔ hodd
    refine ⟨V, inferInstance, inferInstance, G, inferInstance, hG, hmax, ?_⟩
    simp only [Nat.not_even_iff_odd.mpr hodd, ↓reduceIte]
    obtain ⟨r, rfl⟩ := hodd
    have hnat : (r + 1) * (r + 2) ≤ totalCoalitionNumber G := by
      have h1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have h2 : (2 * r + 1 + 3) / 2 = r + 2 := by omega
      rwa [h1, h2] at htc
    have hreal : ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) ≤ (totalCoalitionNumber G : ℝ) := by
      exact_mod_cast hnat
    have heq : (((2 * r + 1 : ℕ) : ℝ) ^ 2 / 4 + ((2 * r + 1 : ℕ) : ℝ) + 3 / 4) =
        ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) := by push_cast; ring
    exact heq ▸ hreal

/-- Combined sharpness of the quadratic upper bound for every $\Delta \ge 1$, joining the small
cases $\Delta = 1$ ($K_2$) and $\Delta = 2$ ($C_4$) with the three-block construction for
$\Delta \ge 3$. -/
theorem exists_totalCoalitionNumber_sharp_of_one_le {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.HasNoIsolatedVertices ∧ G.maxDegree = Δ ∧
        (Δ + 2) ^ 2 / 4 ≤ totalCoalitionNumber G := by
  rcases (by omega : Δ = 1 ∨ Δ = 2 ∨ 3 ≤ Δ) with rfl | rfl | h3
  · refine ⟨Fin 2, inferInstance, inferInstance, ⊤, inferInstance,
      PaperLib.SimpleGraph.HasNoIsolatedVertices.top, by simp, ?_⟩
    simp [totalCoalitionNumber_top_fin_two]
  · refine ⟨Fin 4, inferInstance, inferInstance, cycleGraph 4, inferInstance,
      PaperLib.SimpleGraph.HasNoIsolatedVertices.connected connected_cycleGraph_add_one, ?_, ?_⟩
    · exact IsRegularOfDegree.maxDegree_eq (cycleGraph 4) fun _ ↦ cycleGraph_degree_three_le
    · simp [totalCoalitionNumber_cycleGraph_four]
  · exact exists_totalCoalitionNumber_sharp h3

/-- Sharpness of the $(\delta, \Delta)$ upper bound: for every $\Delta \ge 2$ and every
$1 \le \delta < \lfloor(\Delta + 2)/2\rfloor$, there exists an isolate-free finite simple graph
`G` with $\Delta(G) = \Delta$, $\delta(G) = \delta$, and
$TC(G) \ge \delta(\Delta - \delta + 2)$. -/
theorem exists_totalCoalitionNumber_minmax_sharp (Δ δ : ℕ) (hΔ : 2 ≤ Δ) (hδ : 1 ≤ δ)
    (hlt : δ < (Δ + 2) / 2) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.HasNoIsolatedVertices ∧ G.maxDegree = Δ ∧ G.minDegree = δ ∧
        δ * (Δ - δ + 2) ≤ totalCoalitionNumber G := by
  have h2δ : 2 * δ ≤ Δ := by omega
  let s : ℕ := δ; let k : ℕ := Δ - δ + 1; let g : ℕ := (δ + 1) / 2; let cap : ℕ := Δ - δ
  have hs : 1 ≤ s := hδ
  have hk : 1 ≤ k := by omega
  have hcap : s = 1 ∨ 1 ≤ cap := Or.inr (by omega)
  have hcap_ub : s + cap ≤ s - 1 + k := by dsimp only [s, k, cap]; omega
  have hfit : (s - 1) * k ≤ 2 * g * cap := by
    have hg2 : δ ≤ 2 * g := by dsimp only [g]; omega
    calc
      (s - 1) * k = (δ - 1) * (Δ - δ + 1) := rfl
      _ ≤ δ * cap := by
        have h2δZ : 2 * (δ : ℤ) ≤ Δ := by exact_mod_cast h2δ
        dsimp only [cap]
        zify [show 1 ≤ δ from hδ, show δ ≤ Δ from by omega]
        nlinarith
      _ ≤ 2 * g * cap := Nat.mul_le_mul_right cap hg2
  have hΔ_eq : s - 1 + k = Δ := by dsimp only [s, k]; omega
  have htc_eq : δ * (Δ - δ + 2) = s + s * k := by dsimp only [s, k]; ring
  refine ⟨ThreeBlockVertex s k g, inferInstance, inferInstance, threeBlockGraph s k g cap,
    inferInstance, threeBlockGraph_hasNoIsolatedVertices hk,
    (threeBlockGraph_maxDegree hs hcap hcap_ub hfit).trans hΔ_eq,
    threeBlockGraph_minDegree hs hk hfit,
    htc_eq ▸ le_totalCoalitionNumber_threeBlockGraph hk hfit⟩

/-- Existential form of the $(\delta, \Delta)$ sharpness theorem for any $\Delta \ge 2$. -/
theorem exists_totalCoalitionNumber_minmax_of_two_le {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      G.HasNoIsolatedVertices ∧ G.maxDegree = Δ ∧ G.minDegree < (G.maxDegree + 2) / 2 ∧
        G.minDegree * (G.maxDegree - G.minDegree + 2) ≤ totalCoalitionNumber G := by
  obtain ⟨V, _, _, G, _, hG, hmax, hmin, htc⟩ :=
    exists_totalCoalitionNumber_minmax_sharp Δ 1 hΔ le_rfl (by omega)
  refine ⟨V, inferInstance, inferInstance, G, inferInstance, hG, hmax, ?_, ?_⟩
  · rw [hmax, hmin]; omega
  · rwa [hmax, hmin]

end Sharpness

end Papers.arxiv_2301_09979
