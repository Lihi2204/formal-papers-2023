module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Dallard, Vadim Lozin, Martin
   Milanič, Kenny Štorgel, Viktor Zamaraev, "Functionality of box intersection graphs",
   arXiv:2301.09493, https://arxiv.org/abs/2301.09493v2, DOI:
   https://doi.org/10.1007/s00025-023-02075-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HereditaryGraph.Speed

/-!
# Half Graphs and ABC Graphs

Canonical models, characterizations up to graph isomorphism, and graph-class properties for half
graphs and ABC graphs.

## Main declarations

- **Half graphs**: `Papers.arxiv_2301_09493.modelHalfGraph`,
  `Papers.arxiv_2301_09493.modelHalfGraph_def`, `Papers.arxiv_2301_09493.IsHalfGraph`,
  `Papers.arxiv_2301_09493.isHalfGraph_def`, `Papers.arxiv_2301_09493.isHalfGraph_iff`,
  `Papers.arxiv_2301_09493.isHalfGraph_modelHalfGraph`,
  `Papers.arxiv_2301_09493.iso_isHalfGraph_iff`,
  `Papers.arxiv_2301_09493.isHalfGraph_iff_exists_iso_modelHalfGraph`.
- **ABC graphs**: `Papers.arxiv_2301_09493.IsABCGraph`,
  `Papers.arxiv_2301_09493.isABCGraph_def`, `Papers.arxiv_2301_09493.isABCGraph_iff`,
  `Papers.arxiv_2301_09493.modelABCGraph`, `Papers.arxiv_2301_09493.modelABCGraph_def`,
  `Papers.arxiv_2301_09493.modelABCGraph_adj_iff_of_symm`,
  `Papers.arxiv_2301_09493.isABCGraph_modelABCGraph`,
  `Papers.arxiv_2301_09493.iso_isABCGraph_iff`,
  `Papers.arxiv_2301_09493.isABCGraph_iff_exists_iso_modelABCGraph`.
- **Graph class**: `Papers.arxiv_2301_09493.abcGraphClass`,
  `Papers.arxiv_2301_09493.abcGraphClass_def`,
  `Papers.arxiv_2301_09493.abcGraphClass_apply`,
  `Papers.arxiv_2301_09493.isGraphClass_abcGraphClass`.

## Source correspondence

Formalizes the Section 5 opening (, lines 321–333) and Definition 5.1 of Clément Dallard, Vadim
Lozin, Martin Milanič, Kenny Štorgel, and Viktor Zamaraev, *Functionality of box intersection
graphs* (`arXiv:2301.09493v2`, `main.tex`):
- Section 5 opening (half graphs): `Papers.arxiv_2301_09493.modelHalfGraph`,
  `Papers.arxiv_2301_09493.IsHalfGraph`, `Papers.arxiv_2301_09493.isHalfGraph_modelHalfGraph`,
  `Papers.arxiv_2301_09493.iso_isHalfGraph_iff`,
  `Papers.arxiv_2301_09493.isHalfGraph_iff_exists_iso_modelHalfGraph`.
- Definition 5.1: `Papers.arxiv_2301_09493.IsABCGraph`,
  `Papers.arxiv_2301_09493.modelABCGraph`,
  `Papers.arxiv_2301_09493.modelABCGraph_adj_iff_of_symm`,
  `Papers.arxiv_2301_09493.isABCGraph_modelABCGraph`,
  `Papers.arxiv_2301_09493.iso_isABCGraph_iff`,
  `Papers.arxiv_2301_09493.isABCGraph_iff_exists_iso_modelABCGraph`,
  `Papers.arxiv_2301_09493.abcGraphClass`,
  `Papers.arxiv_2301_09493.isGraphClass_abcGraphClass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_09493

open SimpleGraph

section HalfAndABC

/-- The canonical **half graph** on `Fin n ⊕ Fin n`, where `Sum.inl i` and `Sum.inr j` are
adjacent if and only if `i < j`. -/
@[expose] def modelHalfGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v := match u, v with | .inl i, .inr j | .inr j, .inl i => i < j | _, _ => False
  symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
  loopless := ⟨fun u ↦ by cases u <;> exact id⟩
lemma modelHalfGraph_def (n : ℕ) :
    modelHalfGraph n =
      { Adj := fun u v ↦ match u, v with
          | .inl i, .inr j | .inr j, .inl i => i < j
          | _, _ => False
        symm := ⟨fun u v ↦ by cases u <;> cases v <;> exact id⟩
        loopless := ⟨fun u ↦ by cases u <;> exact id⟩ } := rfl
@[simp] lemma modelHalfGraph_adj_inl_inl (n : ℕ) (i j : Fin n) :
    ¬ (modelHalfGraph n).Adj (.inl i) (.inl j) := id
@[simp] lemma modelHalfGraph_adj_inr_inr (n : ℕ) (i j : Fin n) :
    ¬ (modelHalfGraph n).Adj (.inr i) (.inr j) := id
@[simp, grind =] lemma modelHalfGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (modelHalfGraph n).Adj (.inl i) (.inr j) ↔ i < j := Iff.rfl
@[simp, grind =] lemma modelHalfGraph_adj_inr_inl (n : ℕ) (j i : Fin n) :
    (modelHalfGraph n).Adj (.inr j) (.inl i) ↔ i < j := Iff.rfl

/-- A simple graph `G` is a **half graph** if its vertex set admits a bipartition into two equally
sized independent sets `X` and `Y` of cardinality `n ≥ 1`, ordered as `x : Fin n ≃ X` and
`y : Fin n ≃ Y` so that `(x i).1` and `(y j).1` are adjacent if and only if `i < j`. -/
@[expose] def IsHalfGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (_ : 1 ≤ n) (X Y : Set V),
    Disjoint X Y ∧ X ∪ Y = Set.univ ∧ G.IsBipartiteWith X Y ∧
    ∃ (x : Fin n ≃ X) (y : Fin n ≃ Y), ∀ i j : Fin n, G.Adj (x i).1 (y j).1 ↔ i < j
lemma isHalfGraph_def {V : Type*} (G : SimpleGraph V) :
    IsHalfGraph G ↔ ∃ (n : ℕ) (_ : 1 ≤ n) (X Y : Set V),
      Disjoint X Y ∧ X ∪ Y = Set.univ ∧ G.IsBipartiteWith X Y ∧
      ∃ (x : Fin n ≃ X) (y : Fin n ≃ Y), ∀ i j : Fin n, G.Adj (x i).1 (y j).1 ↔ i < j := Iff.rfl
@[simp, grind =] lemma isHalfGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsHalfGraph G ↔ ∃ (n : ℕ) (_ : 1 ≤ n) (X Y : Set V),
      Disjoint X Y ∧ X ∪ Y = Set.univ ∧ G.IsBipartiteWith X Y ∧
      ∃ (x : Fin n ≃ X) (y : Fin n ≃ Y), ∀ i j : Fin n, G.Adj (x i).1 (y j).1 ↔ i < j := Iff.rfl

/-- For every `n ≥ 1`, `modelHalfGraph n` is a half graph. -/
theorem isHalfGraph_modelHalfGraph {n : ℕ} (hn : 1 ≤ n) : IsHalfGraph (modelHalfGraph n) := by
  refine ⟨n, hn, Set.range Sum.inl, Set.range Sum.inr,
    Set.isCompl_range_inl_range_inr.disjoint, Set.range_inl_union_range_inr,
    ⟨Set.isCompl_range_inl_range_inr.disjoint, fun u v hadj ↦ ?_⟩,
    Equiv.ofInjective Sum.inl Sum.inl_injective,
    Equiv.ofInjective Sum.inr Sum.inr_injective, fun _ _ ↦ Iff.rfl⟩
  cases u <;> cases v
  exacts [absurd hadj id, Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, absurd hadj id]

private lemma iso_isHalfGraph_imp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsHalfGraph G) : IsHalfGraph H := by
  obtain ⟨n, hn, X, Y, hdisj, huniv, hbip, x, y, hadj⟩ := hG
  refine ⟨n, hn, e '' X, e '' Y, Set.disjoint_image_of_injective e.injective hdisj,
    by rw [← Set.image_union, huniv, Set.image_univ, e.surjective.range_eq],
    ⟨Set.disjoint_image_of_injective e.injective hdisj, fun u v huv ↦ ?_⟩,
    x.trans (Equiv.Set.image e X e.injective),
    y.trans (Equiv.Set.image e Y e.injective), fun i j ↦ e.map_adj_iff.trans (hadj i j)⟩
  have huv' : G.Adj (e.symm u) (e.symm v) := by
    rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
    exact huv
  rcases hbip.mem_of_adj huv' with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  · exact Or.inr ⟨⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩

/-- Graph isomorphism invariance of `Papers.arxiv_2301_09493.IsHalfGraph`. -/
theorem iso_isHalfGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsHalfGraph G ↔ IsHalfGraph H :=
  ⟨iso_isHalfGraph_imp e, iso_isHalfGraph_imp e.symm⟩

/-- `G` is a half graph if and only if `G ≃g modelHalfGraph n` for some `n ≥ 1`. -/
theorem isHalfGraph_iff_exists_iso_modelHalfGraph {V : Type*} {G : SimpleGraph V} :
    IsHalfGraph G ↔ ∃ (n : ℕ) (_ : 1 ≤ n), Nonempty (G ≃g modelHalfGraph n) := by
  refine ⟨fun hG ↦ ?_,
    fun ⟨n, hn, ⟨e⟩⟩ ↦ iso_isHalfGraph_imp e.symm (isHalfGraph_modelHalfGraph hn)⟩
  obtain ⟨n, hn, X, Y, hdisj, huniv, hbip, x, y, hadj⟩ := hG
  let f : Fin n ⊕ Fin n → V := Sum.elim (fun i ↦ (x i).1) (fun j ↦ (y j).1)
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (i₁ | j₁) (i₂ | j₂) heq <;> dsimp only [f, Sum.elim_inl, Sum.elim_inr] at heq
      · exact congrArg Sum.inl (x.injective (Subtype.ext heq))
      · exact absurd (heq ▸ (y j₂).2) (Set.disjoint_left.mp hdisj (x i₁).2)
      · exact absurd (heq.symm ▸ (y j₁).2) (Set.disjoint_left.mp hdisj (x i₂).2)
      · exact congrArg Sum.inr (y.injective (Subtype.ext heq))
    · rcases (huniv ▸ Set.mem_univ v : v ∈ X ∪ Y) with hv | hv
      · exact ⟨.inl (x.symm ⟨v, hv⟩), congrArg Subtype.val (x.apply_symm_apply ⟨v, hv⟩)⟩
      · exact ⟨.inr (y.symm ⟨v, hv⟩), congrArg Subtype.val (y.apply_symm_apply ⟨v, hv⟩)⟩
  refine ⟨n, hn, ⟨Iso.symm
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := fun {u v} ↦ by
        rcases u with i₁ | j₁ <;> rcases v with i₂ | j₂
        · exact iff_of_false
            (fun h ↦ Set.disjoint_left.mp hdisj (x i₂).2 (hbip.mem_of_mem_adj (x i₁).2 h)) id
        · exact hadj i₁ j₂
        · exact (G.adj_comm _ _).trans (hadj i₂ j₁)
        · exact iff_of_false
            (fun h ↦ Set.disjoint_left.mp hdisj.symm (y j₂).2
              (hbip.symm.mem_of_mem_adj (y j₁).2 h)) id }⟩⟩

/-- A simple graph `G` is an **ABC graph** if its vertex set admits a partition into three pairwise
disjoint cliques `A`, `B`, `C` of equal size `n ≥ 1` with no edges between `A` and `C`, such that
both `(A, B)` and `(B, C)` form half graphs (under two possibly distinct orderings of `B`). -/
@[expose] def IsABCGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (_ : 1 ≤ n) (A B C : Set V),
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
    G.IsClique A ∧ G.IsClique B ∧ G.IsClique C ∧ (∀ u ∈ A, ∀ w ∈ C, ¬ G.Adj u w) ∧
    (∃ (a : Fin n ≃ A) (b : Fin n ≃ B), ∀ i j : Fin n, G.Adj (a i).1 (b j).1 ↔ i < j) ∧
    (∃ (b' : Fin n ≃ B) (c : Fin n ≃ C), ∀ i j : Fin n, G.Adj (b' i).1 (c j).1 ↔ i < j)
lemma isABCGraph_def {V : Type*} (G : SimpleGraph V) :
    IsABCGraph G ↔ ∃ (n : ℕ) (_ : 1 ≤ n) (A B C : Set V),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
      G.IsClique A ∧ G.IsClique B ∧ G.IsClique C ∧ (∀ u ∈ A, ∀ w ∈ C, ¬ G.Adj u w) ∧
      (∃ (a : Fin n ≃ A) (b : Fin n ≃ B), ∀ i j : Fin n, G.Adj (a i).1 (b j).1 ↔ i < j) ∧
      (∃ (b' : Fin n ≃ B) (c : Fin n ≃ C), ∀ i j : Fin n, G.Adj (b' i).1 (c j).1 ↔ i < j) :=
  Iff.rfl
@[simp, grind =] lemma isABCGraph_iff {V : Type*} {G : SimpleGraph V} :
    IsABCGraph G ↔ ∃ (n : ℕ) (_ : 1 ≤ n) (A B C : Set V),
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
      G.IsClique A ∧ G.IsClique B ∧ G.IsClique C ∧ (∀ u ∈ A, ∀ w ∈ C, ¬ G.Adj u w) ∧
      (∃ (a : Fin n ≃ A) (b : Fin n ≃ B), ∀ i j : Fin n, G.Adj (a i).1 (b j).1 ↔ i < j) ∧
      (∃ (b' : Fin n ≃ B) (c : Fin n ≃ C), ∀ i j : Fin n, G.Adj (b' i).1 (c j).1 ↔ i < j) :=
  Iff.rfl

/-- The canonical **ABC graph** `modelABCGraph n σ` on `Fin n ⊕ Fin n ⊕ Fin n` associated to
`σ : Equiv.Perm (Fin n)`, with cliques `A`, `B`, `C`, no `A`–`C` edges, `A`–`B` edges for `i < j`,
and `B`–`C` edges for `σ j < m`. -/
@[expose] def modelABCGraph (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    SimpleGraph (Fin n ⊕ Fin n ⊕ Fin n) where
  Adj u v := match u, v with
    | .inl i₁, .inl i₂ => i₁ ≠ i₂
    | .inr (.inl j₁), .inr (.inl j₂) => j₁ ≠ j₂
    | .inr (.inr m₁), .inr (.inr m₂) => m₁ ≠ m₂
    | .inl i, .inr (.inl j) | .inr (.inl j), .inl i => i < j
    | .inr (.inl j), .inr (.inr m) | .inr (.inr m), .inr (.inl j) => σ j < m
    | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => False
  symm := ⟨fun u v ↦ by
    rcases u with i₁ | (j₁ | m₁) <;> rcases v with i₂ | (j₂ | m₂) <;> simp only [ne_comm, imp_self]⟩
  loopless := ⟨fun u ↦ by rcases u with i | (j | m) <;> simp⟩
lemma modelABCGraph_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    modelABCGraph n σ =
      { Adj := fun u v ↦ match u, v with
          | .inl i₁, .inl i₂ => i₁ ≠ i₂ | .inr (.inl j₁), .inr (.inl j₂) => j₁ ≠ j₂
          | .inr (.inr m₁), .inr (.inr m₂) => m₁ ≠ m₂
          | .inl i, .inr (.inl j) | .inr (.inl j), .inl i => i < j
          | .inr (.inl j), .inr (.inr m) | .inr (.inr m), .inr (.inl j) => σ j < m
          | .inl _, .inr (.inr _) | .inr (.inr _), .inl _ => False
        symm := ⟨fun u v ↦ by
          rcases u with i₁ | (j₁ | m₁) <;> rcases v with i₂ | (j₂ | m₂) <;>
            simp only [ne_comm, imp_self]⟩
        loopless := ⟨fun u ↦ by rcases u with i | (j | m) <;> simp⟩ } := rfl
@[simp, grind =] lemma modelABCGraph_adj_inl_inl (n : ℕ) (σ : Equiv.Perm (Fin n)) (i₁ i₂ : Fin n) :
    (modelABCGraph n σ).Adj (.inl i₁) (.inl i₂) ↔ i₁ ≠ i₂ := Iff.rfl
@[simp, grind =] lemma modelABCGraph_adj_inr_inl_inr_inl (n : ℕ) (σ : Equiv.Perm (Fin n))
    (j₁ j₂ : Fin n) :
    (modelABCGraph n σ).Adj (.inr (.inl j₁)) (.inr (.inl j₂)) ↔ j₁ ≠ j₂ := Iff.rfl
@[simp, grind =] lemma modelABCGraph_adj_inr_inr_inr_inr (n : ℕ) (σ : Equiv.Perm (Fin n))
    (m₁ m₂ : Fin n) :
    (modelABCGraph n σ).Adj (.inr (.inr m₁)) (.inr (.inr m₂)) ↔ m₁ ≠ m₂ := Iff.rfl
@[simp, grind =] lemma modelABCGraph_adj_inl_inr_inl (n : ℕ) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) : (modelABCGraph n σ).Adj (.inl i) (.inr (.inl j)) ↔ i < j := Iff.rfl
@[simp, grind =] lemma modelABCGraph_adj_inr_inl_inl (n : ℕ) (σ : Equiv.Perm (Fin n))
    (j i : Fin n) : (modelABCGraph n σ).Adj (.inr (.inl j)) (.inl i) ↔ i < j := Iff.rfl
@[simp, grind =] lemma modelABCGraph_adj_inr_inl_inr_inr (n : ℕ) (σ : Equiv.Perm (Fin n))
    (j m : Fin n) : (modelABCGraph n σ).Adj (.inr (.inl j)) (.inr (.inr m)) ↔ σ j < m := Iff.rfl
@[simp, grind =] lemma modelABCGraph_adj_inr_inr_inr_inl (n : ℕ) (σ : Equiv.Perm (Fin n))
    (m j : Fin n) : (modelABCGraph n σ).Adj (.inr (.inr m)) (.inr (.inl j)) ↔ σ j < m := Iff.rfl
@[simp] lemma modelABCGraph_adj_inl_inr_inr (n : ℕ) (σ : Equiv.Perm (Fin n)) (i m : Fin n) :
    ¬ (modelABCGraph n σ).Adj (.inl i) (.inr (.inr m)) := id
@[simp] lemma modelABCGraph_adj_inr_inr_inl (n : ℕ) (σ : Equiv.Perm (Fin n)) (m i : Fin n) :
    ¬ (modelABCGraph n σ).Adj (.inr (.inr m)) (.inl i) := id

/-- Characterization of adjacency between distinct vertices of `modelABCGraph n σ` via a symmetric
relation `R` matching the clique, half-graph, and non-adjacency conditions on the three parts. -/
theorem modelABCGraph_adj_iff_of_symm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (R : (Fin n ⊕ Fin n ⊕ Fin n) → (Fin n ⊕ Fin n ⊕ Fin n) → Prop)
    (hsym : ∀ u v, R u v → R v u)
    (hAA : ∀ i₁ i₂, i₁ ≠ i₂ → R (.inl i₁) (.inl i₂))
    (hBB : ∀ j₁ j₂, j₁ ≠ j₂ → R (.inr (.inl j₁)) (.inr (.inl j₂)))
    (hCC : ∀ m₁ m₂, m₁ ≠ m₂ → R (.inr (.inr m₁)) (.inr (.inr m₂)))
    (hAB : ∀ i j, i < j ↔ R (.inl i) (.inr (.inl j)))
    (hBC : ∀ j m, σ j < m ↔ R (.inr (.inl j)) (.inr (.inr m)))
    (hAC : ∀ i m, ¬ R (.inl i) (.inr (.inr m)))
    (u v : Fin n ⊕ Fin n ⊕ Fin n) (hne : u ≠ v) :
    (modelABCGraph n σ).Adj u v ↔ R u v := by
  rcases u with i₁ | (j₁ | m₁) <;> rcases v with i₂ | (j₂ | m₂)
  · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
    exact iff_of_true hi (hAA i₁ i₂ hi)
  · exact hAB i₁ j₂
  · exact iff_of_false id (hAC i₁ m₂)
  · exact (hAB i₂ j₁).trans ⟨hsym _ _, hsym _ _⟩
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inl) h)
    exact iff_of_true hj (hBB j₁ j₂ hj)
  · exact hBC j₁ m₂
  · exact iff_of_false id fun h ↦ hAC i₂ m₁ (hsym _ _ h)
  · exact (hBC j₂ m₁).trans ⟨hsym _ _, hsym _ _⟩
  · have hm : m₁ ≠ m₂ := fun h ↦ hne (congrArg (Sum.inr ∘ Sum.inr) h)
    exact iff_of_true hm (hCC m₁ m₂ hm)

/-- For every `n ≥ 1` and `σ : Equiv.Perm (Fin n)`, `modelABCGraph n σ` is an ABC graph. -/
theorem isABCGraph_modelABCGraph {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    IsABCGraph (modelABCGraph n σ) := by
  let fA : Fin n → Fin n ⊕ Fin n ⊕ Fin n := Sum.inl
  let fB : Fin n → Fin n ⊕ Fin n ⊕ Fin n := fun j ↦ .inr (.inl j)
  let fC : Fin n → Fin n ⊕ Fin n ⊕ Fin n := fun m ↦ .inr (.inr m)
  have hfA : Function.Injective fA := Sum.inl_injective
  have hfB : Function.Injective fB := Sum.inr_injective.comp Sum.inl_injective
  have hfC : Function.Injective fC := Sum.inr_injective.comp Sum.inr_injective
  refine ⟨n, hn, Set.range fA, Set.range fB, Set.range fC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨Equiv.ofInjective fA hfA, Equiv.ofInjective fB hfB, fun _ _ ↦ Iff.rfl⟩, ?_⟩
  · exact Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ by cases hi.trans hj.symm
  · exact Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hm⟩ ↦ by cases hi.trans hm.symm
  · exact Set.disjoint_left.mpr fun _ ⟨_, hj⟩ ⟨_, hm⟩ ↦ by cases hj.trans hm.symm
  · ext u
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    rcases u with i | (j | m)
    exacts [Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr ⟨j, rfl⟩), Or.inr ⟨m, rfl⟩]
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne
    exact fun h ↦ hne (congrArg fA h)
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne
    exact fun h ↦ hne (congrArg fB h)
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ hne
    exact fun h ↦ hne (congrArg fC h)
  · rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩
    exact id
  · refine ⟨σ.symm.trans (Equiv.ofInjective fB hfB), Equiv.ofInjective fC hfC, fun r m ↦ ?_⟩
    change (modelABCGraph n σ).Adj (.inr (.inl (σ.symm r))) (.inr (.inr m)) ↔ r < m
    rw [modelABCGraph_adj_inr_inl_inr_inr, σ.apply_symm_apply]

private lemma iso_isABCGraph_imp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : IsABCGraph G) : IsABCGraph H := by
  obtain ⟨n, hn, A, B, C, hAB, hAC, hBC, huniv, hclA, hclB, hclC, hnoAC,
    ⟨a, b, hab⟩, ⟨b', c, hbc⟩⟩ := hG
  have hcl : ∀ {S : Set V}, G.IsClique S → H.IsClique (e '' S) := by
    rintro S hS _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hne
    exact e.map_adj_iff.mpr (hS hu₁ hu₂ fun h ↦ hne (congrArg e h))
  refine ⟨n, hn, e '' A, e '' B, e '' C,
    Set.disjoint_image_of_injective e.injective hAB,
    Set.disjoint_image_of_injective e.injective hAC,
    Set.disjoint_image_of_injective e.injective hBC,
    by rw [← Set.image_union, ← Set.image_union, huniv, Set.image_univ, e.surjective.range_eq],
    hcl hclA, hcl hclB, hcl hclC, ?_,
    ⟨a.trans (Equiv.Set.image e A e.injective), b.trans (Equiv.Set.image e B e.injective),
      fun i j ↦ e.map_adj_iff.trans (hab i j)⟩,
    ⟨b'.trans (Equiv.Set.image e B e.injective), c.trans (Equiv.Set.image e C e.injective),
      fun i j ↦ e.map_adj_iff.trans (hbc i j)⟩⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ hadj
  exact hnoAC u hu w hw (e.map_adj_iff.mp hadj)

/-- Graph isomorphism invariance of `Papers.arxiv_2301_09493.IsABCGraph`. -/
theorem iso_isABCGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsABCGraph G ↔ IsABCGraph H :=
  ⟨iso_isABCGraph_imp e, iso_isABCGraph_imp e.symm⟩

/-- `G` is an ABC graph iff `G ≃g modelABCGraph n σ` for some `n ≥ 1` and permutation `σ`. -/
theorem isABCGraph_iff_exists_iso_modelABCGraph {V : Type*} {G : SimpleGraph V} :
    IsABCGraph G ↔
      ∃ (n : ℕ) (_ : 1 ≤ n) (σ : Equiv.Perm (Fin n)), Nonempty (G ≃g modelABCGraph n σ) := by
  refine ⟨fun hG ↦ ?_,
    fun ⟨n, hn, σ, ⟨e⟩⟩ ↦ iso_isABCGraph_imp e.symm (isABCGraph_modelABCGraph hn σ)⟩
  obtain ⟨n, hn, A, B, C, hAB, hAC, hBC, huniv, hclA, hclB, hclC, hnoAC,
    ⟨a, b, hab⟩, ⟨b', c, hbc⟩⟩ := hG
  let σ : Equiv.Perm (Fin n) := b.trans b'.symm
  let f : Fin n ⊕ Fin n ⊕ Fin n → V :=
    Sum.elim (fun i ↦ (a i).1) (Sum.elim (fun j ↦ (b j).1) (fun m ↦ (c m).1))
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, fun v ↦ ?_⟩
    · rintro (i₁ | (j₁ | m₁)) (i₂ | (j₂ | m₂)) heq <;>
        dsimp only [f, Sum.elim_inl, Sum.elim_inr] at heq
      · exact congrArg Sum.inl (a.injective (Subtype.ext heq))
      · exact absurd (heq ▸ (b j₂).2) (Set.disjoint_left.mp hAB (a i₁).2)
      · exact absurd (heq ▸ (c m₂).2) (Set.disjoint_left.mp hAC (a i₁).2)
      · exact absurd (heq.symm ▸ (b j₁).2) (Set.disjoint_left.mp hAB (a i₂).2)
      · exact congrArg (Sum.inr ∘ Sum.inl) (b.injective (Subtype.ext heq))
      · exact absurd (heq ▸ (c m₂).2) (Set.disjoint_left.mp hBC (b j₁).2)
      · exact absurd (heq.symm ▸ (c m₁).2) (Set.disjoint_left.mp hAC (a i₂).2)
      · exact absurd (heq.symm ▸ (c m₁).2) (Set.disjoint_left.mp hBC (b j₂).2)
      · exact congrArg (Sum.inr ∘ Sum.inr) (c.injective (Subtype.ext heq))
    · rcases (huniv ▸ Set.mem_univ v : v ∈ A ∪ B ∪ C) with (hv | hv) | hv
      · exact ⟨.inl (a.symm ⟨v, hv⟩), congrArg Subtype.val (a.apply_symm_apply ⟨v, hv⟩)⟩
      · exact ⟨.inr (.inl (b.symm ⟨v, hv⟩)), congrArg Subtype.val (b.apply_symm_apply ⟨v, hv⟩)⟩
      · exact ⟨.inr (.inr (c.symm ⟨v, hv⟩)), congrArg Subtype.val (c.apply_symm_apply ⟨v, hv⟩)⟩
  refine ⟨n, hn, σ, ⟨Iso.symm
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := fun {u v} ↦ by
        by_cases huv : u = v
        · subst huv
          simp
        · exact (modelABCGraph_adj_iff_of_symm (fun x y ↦ G.Adj (f x) (f y)) (fun _ _ h ↦ h.symm)
            (fun i₁ i₂ hne ↦ hclA (a i₁).2 (a i₂).2
              ((Subtype.coe_injective.comp a.injective).ne hne))
            (fun j₁ j₂ hne ↦ hclB (b j₁).2 (b j₂).2
              ((Subtype.coe_injective.comp b.injective).ne hne))
            (fun m₁ m₂ hne ↦ hclC (c m₁).2 (c m₂).2
              ((Subtype.coe_injective.comp c.injective).ne hne))
            (fun i j ↦ (hab i j).symm)
            (fun j m ↦ by
              have hbj : b j = b' (σ j) := (b'.apply_symm_apply (b j)).symm
              change σ j < m ↔ G.Adj (b j).1 (c m).1
              rw [hbj]
              exact (hbc (σ j) m).symm)
            (fun i m ↦ hnoAC _ (a i).2 _ (c m).2) u v huv).symm }⟩⟩

/-- The graph class of ABC graphs. -/
@[expose] def abcGraphClass : GraphClass := fun ⦃_⦄ G ↦ IsABCGraph G
lemma abcGraphClass_def : abcGraphClass = fun ⦃_⦄ G ↦ IsABCGraph G := rfl
@[simp, grind =] lemma abcGraphClass_apply {V : Type} (G : SimpleGraph V) :
    abcGraphClass G ↔ IsABCGraph G := Iff.rfl
/-- `abcGraphClass` is closed under graph isomorphism. -/
theorem isGraphClass_abcGraphClass : IsGraphClass abcGraphClass :=
  (isGraphClass_def abcGraphClass).mpr fun _ _ _ _ e hG ↦ (iso_isABCGraph_iff e).mp hG

end HalfAndABC

end Papers.arxiv_2301_09493
