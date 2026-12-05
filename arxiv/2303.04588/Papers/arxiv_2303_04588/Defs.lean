module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfen Liao, Weijun Liu, "The group vertex
   magicness of unicyclic and bicyclic graphs", arXiv:2303.04588,
   https://arxiv.org/abs/2303.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GroupMagic
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Exponent

import Mathlib.Tactic.FinCases

/-!
# Definitions and Graph Families for `arXiv:2303.04588v2`

Shared definitions, group-element predicates, generalized sun graphs, and canonical `SimpleGraph`
constructions of the unicyclic and bicyclic graph families in Figures 1–4 of Qianfen Liao and
Weijun Liu, *The group vertex magicness of unicyclic graphs and bicyclic graphs*
(`arXiv:2303.04588v2`), formalized under standard Lean axioms.

## Main declarations

- **Group-element predicates**: `IsGroupSquare`, `HasGroupSquare`, `IsInvolution`.
- **Generalized sun graphs**: `IsGeneralizedSun` (Definition 2.1).
- **`attachPendants` neighborhood-sum & support API**: `neighborSum_attachPendants_inr`,
  `neighborSum_attachPendants_inl`, `isLeaf_attachPendants_inr`, `not_isLeaf_attachPendants_inl`,
  `isSupportVertex_attachPendants_inl_iff`, `isWeakSupportVertex_attachPendants_inl_iff`,
  `isStrongSupportVertex_attachPendants_inl_iff`.
- **Unicyclic graph families (Figures 1–3)**: `unicyclicG1Diam2`, `unicyclicG1`, `unicyclicG2`,
  `unicyclicG3`, `unicyclicG4`, `unicyclicH1`, `unicyclicH2`, `unicyclicH3`, `unicyclicH4`,
  `unicyclicH5`, `unicyclicH6`, `unicyclicH7`, `unicyclicH8`, `unicyclicH9`.
- **Bicyclic graph families (Figure 4)**: `bicyclicM1` through `bicyclicM14`.

## Source correspondence

Corresponds to the compiled TeX source of `arXiv:2303.04588v2`
(`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`):
- Section 1 (lines 84–115): edge/vertex group-magic labelings (imported from
  `PaperLib.Combinatorics.SimpleGraph.GroupMagic`), `IsGroupSquare`, `HasGroupSquare`,
  `IsInvolution`, and `AddMonoid.exponent`.
- Section 2, Definition 2.1 (lines 124–127): `IsGeneralizedSun`.
- Section 3, Figures 1–3: `unicyclicG1Diam2`,
  `unicyclicG1`–`unicyclicG4`, and `unicyclicH1`–`unicyclicH9`.
- Section 4, Figure 4: `bicyclicM1`–`bicyclicM14`.

## Formalization Notes

See `README.md#formalization-notes` for verified statement discrepancies in Theorem 3.3,
Proposition 3.7, Theorem 3.12, Proposition 4.1, and Proposition 4.4 of `arXiv:2303.04588v2`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2303_04588

open SimpleGraph

/-! ### 1. Group-Element Predicates and Generalized Sun Graphs -/

section GroupPredicates

variable {A : Type*} [AddCommGroup A]

/-- An element `g` of an additive abelian group `A` is a **square** in the sense of Section 1 if
`g ≠ 0` and `g = 2 • h` for some `h : A`. -/
def IsGroupSquare (g : A) : Prop :=
  g ≠ 0 ∧ ∃ h : A, g = 2 • h

theorem isGroupSquare_def (g : A) :
    IsGroupSquare g ↔ g ≠ 0 ∧ ∃ h : A, g = 2 • h := by
  rfl

@[simp, grind =]
theorem isGroupSquare_iff {g : A} :
    IsGroupSquare g ↔ g ≠ 0 ∧ ∃ h : A, g = 2 • h := by
  rfl

end GroupPredicates

/-- An additive abelian group `A` contains a square element if some `g : A` satisfies
`IsGroupSquare g`. -/
def HasGroupSquare (A : Type*) [AddCommGroup A] : Prop :=
  ∃ g : A, IsGroupSquare g

theorem hasGroupSquare_def (A : Type*) [AddCommGroup A] :
    HasGroupSquare A ↔ ∃ g : A, IsGroupSquare g := by
  rfl

@[simp, grind =]
theorem hasGroupSquare_iff {A : Type*} [AddCommGroup A] :
    HasGroupSquare A ↔ ∃ g : A, IsGroupSquare g := by
  rfl

section GroupPredicatesMore

variable {A : Type*} [AddCommGroup A]

/-- If `g = 2 • h` is a square element (`g ≠ 0`), then `h ≠ 0`. -/
theorem ne_zero_of_two_nsmul_ne_zero {h : A} (hg : (2 • h : A) ≠ 0) : h ≠ 0 := by
  rintro rfl
  exact hg (nsmul_zero 2)

/-- An element `h` of an additive abelian group `A` is an **involution** if `h ≠ 0` and
`2 • h = 0`. -/
def IsInvolution (h : A) : Prop :=
  h ≠ 0 ∧ 2 • h = 0

theorem isInvolution_def (h : A) :
    IsInvolution h ↔ h ≠ 0 ∧ 2 • h = 0 := by
  rfl

@[simp, grind =]
theorem isInvolution_iff {h : A} :
    IsInvolution h ↔ h ≠ 0 ∧ 2 • h = 0 := by
  rfl

/-- Every involution `h` satisfies `-h = h`. -/
theorem IsInvolution.neg_eq {h : A} (hh : IsInvolution h) : -h = h := by
  have h2 : h + h = 0 := by simpa [two_nsmul] using (isInvolution_iff.mp hh).2
  exact neg_eq_iff_add_eq_zero.mpr h2

/-- An element `h` is an involution if and only if `addOrderOf h = 2`. -/
theorem isInvolution_iff_addOrderOf_eq_two {h : A} :
    IsInvolution h ↔ addOrderOf h = 2 := by
  rw [isInvolution_iff]
  refine ⟨fun ⟨hne, h2⟩ ↦ ?_, fun hord ↦ ?_⟩
  · have hdvd : addOrderOf h ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
    have hle : addOrderOf h ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hpos : 0 < addOrderOf h := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hne1 : addOrderOf h ≠ 1 := fun h1 ↦
      hne (one_nsmul h ▸ h1 ▸ addOrderOf_nsmul_eq_zero h)
    omega
  · refine ⟨fun h0 ↦ ?_, hord ▸ addOrderOf_nsmul_eq_zero h⟩
    rw [h0, addOrderOf_zero] at hord
    omega

end GroupPredicatesMore

section GeneralizedSunDef

variable {V : Type*} [Fintype V]

/-- Definition 2.1: A finite unicyclic simple graph `G` is a **generalized sun** if its unique
cycle `C_k` satisfies `k < |V|` and every vertex outside `C_k` is a pendant vertex. -/
def IsGeneralizedSun (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.IsUnicyclic ∧ ∃ (v : V) (c : G.Walk v v),
    c.IsCycle ∧ c.length < Fintype.card V ∧ ∀ u : V, u ∉ c.support → G.IsPendant u

theorem isGeneralizedSun_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGeneralizedSun G ↔
      G.IsUnicyclic ∧ ∃ (v : V) (c : G.Walk v v),
        c.IsCycle ∧ c.length < Fintype.card V ∧ ∀ u : V, u ∉ c.support → G.IsPendant u := by
  rfl

@[simp, grind =]
theorem isGeneralizedSun_iff {G : SimpleGraph V} [DecidableRel G.Adj] :
    IsGeneralizedSun G ↔
      G.IsUnicyclic ∧ ∃ (v : V) (c : G.Walk v v),
        c.IsCycle ∧ c.length < Fintype.card V ∧ ∀ u : V, u ∉ c.support → G.IsPendant u := by
  rfl

end GeneralizedSunDef

/-! ### 2. Neighborhood-Sum and Support-Vertex API for `attachPendants` -/

section AttachPendantsAPI

variable {W A : Type*}

/-- Every attached vertex `Sum.inr p` is a leaf of `B.attachPendants count`. -/
theorem isLeaf_attachPendants_inr (B : SimpleGraph W) (count : W → ℕ)
    (p : Σ w : W, Fin (count w)) :
    (B.attachPendants count).IsLeaf (Sum.inr p) :=
  ⟨Sum.inl p.1, (attachPendants_adj_inr_inl B count p p.1).mpr rfl, fun y hy ↦ by
    rcases y with u | q
    · exact congrArg Sum.inl (attachPendants_adj_inr_inl B count p u |>.mp hy)
    · exact False.elim ((attachPendants_adj_inr_inr B count p q).mp hy)⟩

/-- At any attached pendant `Sum.inr ⟨w, i⟩`, the neighborhood sum in `B.attachPendants count`
equals `ℓ (Sum.inl w)`. -/
@[simp]
theorem neighborSum_attachPendants_inr [Fintype W] (B : SimpleGraph W)
    (count : W → ℕ) [DecidableRel (B.attachPendants count).Adj] [AddCommMonoid A]
    (ℓ : (W ⊕ Σ w : W, Fin (count w)) → A) (w : W) (i : Fin (count w)) :
    (B.attachPendants count).neighborSum ℓ (Sum.inr ⟨w, i⟩) = ℓ (Sum.inl w) := by
  have hadj : (B.attachPendants count).Adj (Sum.inl w) (Sum.inr ⟨w, i⟩) :=
    (attachPendants_adj_inl_inr B count w ⟨w, i⟩).mpr rfl
  exact (B.attachPendants count).neighborSum_eq_of_isLeaf ℓ hadj
    (isLeaf_attachPendants_inr B count ⟨w, i⟩)

/-- At any base vertex `Sum.inl w`, the neighborhood sum in `B.attachPendants count` splits into
the base neighborhood sum plus the sum over the `count w` attached pendants of `w`. -/
theorem neighborSum_attachPendants_inl [Fintype W] (B : SimpleGraph W) [DecidableRel B.Adj]
    (count : W → ℕ) [DecidableRel (B.attachPendants count).Adj] [AddCommMonoid A]
    (ℓ : (W ⊕ Σ w : W, Fin (count w)) → A) (w : W) :
    (B.attachPendants count).neighborSum ℓ (Sum.inl w) =
      B.neighborSum (fun u ↦ ℓ (Sum.inl u)) w +
        ∑ i : Fin (count w), ℓ (Sum.inr ⟨w, i⟩) := by
  classical
  rw [neighborSum_def, neighborSum_def]
  let embInl : W ↪ W ⊕ Σ u : W, Fin (count u) := ⟨Sum.inl, Sum.inl_injective⟩
  let embInr : Fin (count w) ↪ W ⊕ Σ u : W, Fin (count u) :=
    ⟨fun i ↦ Sum.inr ⟨w, i⟩, fun i j h ↦ by cases h; rfl⟩
  have hpart : (B.attachPendants count).neighborFinset (Sum.inl w) =
      (B.neighborFinset w).map embInl ∪ (Finset.univ : Finset (Fin (count w))).map embInr := by
    ext x
    rcases x with u | ⟨u, i⟩
    · simp [embInl, embInr, attachPendants_adj_inl_inl]
    · simp only [mem_neighborFinset, attachPendants_adj_inl_inr, Finset.mem_union, Finset.mem_map,
        Finset.mem_univ, embInl, embInr, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, true_and, false_or]
      refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · subst h
        exact ⟨i, rfl⟩
      · cases hj
        rfl
  have hdisj : Disjoint ((B.neighborFinset w).map embInl)
      ((Finset.univ : Finset (Fin (count w))).map embInr) := by
    rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    simp only [Finset.mem_map, embInl, embInr, Function.Embedding.coeFn_mk] at hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := hx₁
    obtain ⟨_, _, hcontra⟩ := hx₂
    cases hcontra
  rw [hpart, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  rfl

/-- If `2 ≤ B.degree w`, then `Sum.inl w` is not a leaf of `B.attachPendants count`. -/
theorem not_isLeaf_attachPendants_inl [Fintype W] {B : SimpleGraph W} [DecidableRel B.Adj]
    {count : W → ℕ} {w : W} (hw : 2 ≤ B.degree w) :
    ¬ (B.attachPendants count).IsLeaf (Sum.inl w) := by
  classical
  rw [isLeaf_iff_degree_eq_one, B.degree_attachPendants_inl count w]
  omega

/-- Under minimum degree `2` on `B`, `Sum.inl w` is a support vertex of `B.attachPendants count`
if and only if `0 < count w`. -/
theorem isSupportVertex_attachPendants_inl_iff [Fintype W] {B : SimpleGraph W}
    [DecidableRel B.Adj] (hMin : ∀ u : W, 2 ≤ B.degree u) (count : W → ℕ) (w : W) :
    (B.attachPendants count).IsSupportVertex (Sum.inl w) ↔ 0 < count w := by
  rw [isSupportVertex_iff]
  refine ⟨fun ⟨x, hadj, hleaf⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · rcases x with u | ⟨u, i⟩
    · exact absurd hleaf (not_isLeaf_attachPendants_inl (hMin u))
    · rw [attachPendants_adj_inl_inr] at hadj
      subst hadj
      exact i.pos
  · exact ⟨Sum.inr ⟨w, ⟨0, hpos⟩⟩, (attachPendants_adj_inl_inr B count w _).mpr rfl,
      isLeaf_attachPendants_inr B count _⟩

/-- Under minimum degree `2` on `B`, `Sum.inl w` is a weak support vertex of
`B.attachPendants count` if and only if `count w = 1`. -/
theorem isWeakSupportVertex_attachPendants_inl_iff [Fintype W] {B : SimpleGraph W}
    [DecidableRel B.Adj] (hMin : ∀ u : W, 2 ≤ B.degree u) (count : W → ℕ) (w : W) :
    (B.attachPendants count).IsWeakSupportVertex (Sum.inl w) ↔ count w = 1 := by
  rw [isWeakSupportVertex_iff]
  refine ⟨fun ⟨x, ⟨hadj, hleaf⟩, huniq⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · rcases x with u | ⟨u, i⟩
    · exact absurd hleaf (not_isLeaf_attachPendants_inl (hMin u))
    · rw [attachPendants_adj_inl_inr] at hadj
      subst hadj
      by_contra hne1
      have hpos : 0 < count w := i.pos
      have heq := huniq (Sum.inr ⟨w, ⟨0, by omega⟩⟩)
        ⟨(attachPendants_adj_inl_inr B count w _).mpr rfl, isLeaf_attachPendants_inr B count _⟩
      have heq' := huniq (Sum.inr ⟨w, ⟨1, by omega⟩⟩)
        ⟨(attachPendants_adj_inl_inr B count w _).mpr rfl, isLeaf_attachPendants_inr B count _⟩
      have h01 : (⟨w, ⟨0, by omega⟩⟩ : Σ u : W, Fin (count u)) = ⟨w, ⟨1, by omega⟩⟩ :=
        Sum.inr.inj (heq.trans heq'.symm)
      cases h01
  · refine ⟨Sum.inr ⟨w, ⟨0, by omega⟩⟩,
      ⟨(attachPendants_adj_inl_inr B count w _).mpr rfl, isLeaf_attachPendants_inr B count _⟩, ?_⟩
    rintro (u | ⟨u, i⟩) ⟨hadj, hleaf⟩
    · exact absurd hleaf (not_isLeaf_attachPendants_inl (hMin u))
    · rw [attachPendants_adj_inl_inr] at hadj
      subst hadj
      congr 2
      ext
      omega

/-- Under minimum degree `2` on `B`, `Sum.inl w` is a strong support vertex of
`B.attachPendants count` if and only if `2 ≤ count w`. -/
theorem isStrongSupportVertex_attachPendants_inl_iff [Fintype W] {B : SimpleGraph W}
    [DecidableRel B.Adj] (hMin : ∀ u : W, 2 ≤ B.degree u) (count : W → ℕ) (w : W) :
    (B.attachPendants count).IsStrongSupportVertex (Sum.inl w) ↔ 2 ≤ count w := by
  have hsup := isSupportVertex_attachPendants_inl_iff hMin count w
  have hweak := isWeakSupportVertex_attachPendants_inl_iff hMin count w
  refine ⟨fun hs ↦ ?_, fun h2 ↦ ?_⟩
  · have hpos : 0 < count w := hsup.mp hs.isSupportVertex
    have hne1 : count w ≠ 1 := fun h1 ↦ (hweak.mpr h1).not_isStrongSupportVertex hs
    omega
  · rcases isSupportVertex_iff_weak_or_strong.mp (hsup.mpr (by omega)) with hw | hs
    · have := hweak.mp hw
      omega
    · exact hs

end AttachPendantsAPI

/-! ### 3. Core Edge-List Builder and Unicyclic Graph Families (Figures 1–3) -/

/-- Builds a finite simple graph on `Fin n` from an undirected edge list `edges`. -/
@[expose]
def finEdgeListGraph (n : ℕ) (edges : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  symm := ⟨by rintro u v ⟨hne, hor⟩; exact ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency for `finEdgeListGraph n edges`. -/
instance instDecidableRelFinEdgeListGraph (n : ℕ) (edges : List (Fin n × Fin n)) :
    DecidableRel (finEdgeListGraph n edges).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges)))

@[simp]
theorem finEdgeListGraph_adj {n : ℕ} {edges : List (Fin n × Fin n)} {u v : Fin n} :
    (finEdgeListGraph n edges).Adj u v ↔ u ≠ v ∧ ((u, v) ∈ edges ∨ (v, u) ∈ edges) := Iff.rfl

/-- Builds the core graph on `Fin n ⊕ Fin k` obtained by attaching `k` stem vertices `Sum.inr i`
to a chosen hub vertex `hub : Fin n` of a base graph `B : SimpleGraph (Fin n)`. -/
@[expose]
def stemHubCore {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n) (k : ℕ) :
    SimpleGraph (Fin n ⊕ Fin k) where
  Adj
    | Sum.inl u, Sum.inl v => B.Adj u v
    | Sum.inl u, Sum.inr _ => u = hub
    | Sum.inr _, Sum.inl v => v = hub
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (u | i) (v | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (u | i) h
    · exact B.loopless.irrefl u h
    · exact h⟩

/-- Decidable adjacency for `stemHubCore B hub k`. -/
instance instDecidableRelStemHubCore {n : ℕ} (B : SimpleGraph (Fin n)) [DecidableRel B.Adj]
    (hub : Fin n) (k : ℕ) : DecidableRel (stemHubCore B hub k).Adj
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (B.Adj u v))
  | Sum.inl u, Sum.inr _ => inferInstanceAs (Decidable (u = hub))
  | Sum.inr _, Sum.inl v => inferInstanceAs (Decidable (v = hub))
  | Sum.inr _, Sum.inr _ => isFalse not_false

@[simp]
theorem stemHubCore_adj_inl_inl {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n) (k : ℕ)
    (u v : Fin n) :
    (stemHubCore B hub k).Adj (Sum.inl u) (Sum.inl v) ↔ B.Adj u v := Iff.rfl

@[simp]
theorem stemHubCore_adj_inl_inr {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n) (k : ℕ)
    (u : Fin n) (i : Fin k) :
    (stemHubCore B hub k).Adj (Sum.inl u) (Sum.inr i) ↔ u = hub := Iff.rfl

@[simp]
theorem stemHubCore_adj_inr_inl {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n) (k : ℕ)
    (i : Fin k) (v : Fin n) :
    (stemHubCore B hub k).Adj (Sum.inr i) (Sum.inl v) ↔ v = hub := Iff.rfl

@[simp]
theorem stemHubCore_adj_inr_inr {n : ℕ} (B : SimpleGraph (Fin n)) (hub : Fin n) (k : ℕ)
    (i j : Fin k) :
    (stemHubCore B hub k).Adj (Sum.inr i) (Sum.inr j) ↔ False := Iff.rfl

/-- Graph `G_1` of Figure 1: a triangle `C_3` with `p` pendant vertices attached to `v_1`. -/
abbrev unicyclicG1Diam2 (p : ℕ) :
    SimpleGraph (Fin 3 ⊕ Σ w : Fin 3, Fin (![p, 0, 0] w)) :=
  (cycleGraph 3).attachPendants ![p, 0, 0]

/-- Graph `G_1(p_1, p_2, p_3)` of Figure 2: `C_3` with `p_1, p_2, p_3` pendants on `v_1, v_2,
v_3`. -/
abbrev unicyclicG1 (p₁ p₂ p₃ : ℕ) :
    SimpleGraph (Fin 3 ⊕ Σ w : Fin 3, Fin (![p₁, p₂, p₃] w)) :=
  (cycleGraph 3).attachPendants ![p₁, p₂, p₃]

/-- Core of `G_2(p_1, p_2)` on `Fin 4`: `v_1` (`0`) joined to `v_2` (`1`) of triangle
`{v_2, v_3, v_4}` (`{1, 2, 3}`). -/
abbrev g2Core : SimpleGraph (Fin 4) :=
  finEdgeListGraph 4 [(0, 1), (1, 2), (1, 3), (2, 3)]

/-- Graph `G_2(p_1, p_2)` of Figure 2 (`p_1 ≥ 1` for diameter `3`). -/
abbrev unicyclicG2 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 4 ⊕ Σ w : Fin 4, Fin (![p₁, p₂, 0, 0] w)) :=
  g2Core.attachPendants ![p₁, p₂, 0, 0]

/-- Graph `G_3(p_1, p_2)` of Figure 2: `C_4` with `p_1, p_2` pendants on adjacent vertices `v_1,
v_2`. -/
abbrev unicyclicG3 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 4 ⊕ Σ w : Fin 4, Fin (![p₁, p₂, 0, 0] w)) :=
  (cycleGraph 4).attachPendants ![p₁, p₂, 0, 0]

/-- Graph `G_4(p_1, p_2)` of Figure 2: `C_5` with `p_1, p_2` pendants on adjacent vertices `v_1,
v_2`. -/
abbrev unicyclicG4 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 5 ⊕ Σ w : Fin 5, Fin (![p₁, p₂, 0, 0, 0] w)) :=
  (cycleGraph 5).attachPendants ![p₁, p₂, 0, 0, 0]

/-- Graph `H_1(p_1, p_2)` of Figure 3: `g2Core` (`v_1`–`v_2` attached to triangle
`{v_2, v_3, v_4}`) with `k` support neighbors `u_i` of `v_1` having `q i` pendants each, plus
`p_1` pendants on `v_1` and `p_2` pendants on `v_2`. -/
abbrev unicyclicH1 (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ : ℕ) :
    SimpleGraph ((Fin 4 ⊕ Fin k) ⊕ Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, 0, 0] q w)) :=
  (stemHubCore g2Core 0 k).attachPendants (Sum.elim ![p₁, p₂, 0, 0] q)

/-- Graph `H_2(p_1, p_2, p_3)` of Figure 3: triangle `{v_1, v_2, v_3}` with `k` support neighbors
`u_i` of `v_1` having `q i` pendants each, plus `p_1, p_2, p_3` pendants on `v_1, v_2, v_3`. -/
abbrev unicyclicH2 (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ) :
    SimpleGraph ((Fin 3 ⊕ Fin k) ⊕ Σ w : Fin 3 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃] q w)) :=
  (stemHubCore (cycleGraph 3) 0 k).attachPendants (Sum.elim ![p₁, p₂, p₃] q)

/-- Graph `H_3(p_1, p_2, p_3)` of Figure 3: `4`-cycle `v_1 - v_2 - v_3 - v_4 - v_1` with `k`
support neighbors `u_i` of `v_2` (`1`) having `q i` pendants each, plus `p_1, p_2, p_3` pendants
on `v_1, v_2, v_3`. -/
abbrev unicyclicH3 (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ) :
    SimpleGraph ((Fin 4 ⊕ Fin k) ⊕ Σ w : Fin 4 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃, 0] q w)) :=
  (stemHubCore (cycleGraph 4) 1 k).attachPendants (Sum.elim ![p₁, p₂, p₃, 0] q)

/-- Graph `H_4(p_1, p_2, p_3, p_4)` of Figure 3: `C_4` with `p_1, p_2, p_3, p_4` pendants on
`v_1, v_2, v_3, v_4`. -/
abbrev unicyclicH4 (p₁ p₂ p₃ p₄ : ℕ) :
    SimpleGraph (Fin 4 ⊕ Σ w : Fin 4, Fin (![p₁, p₂, p₃, p₄] w)) :=
  (cycleGraph 4).attachPendants ![p₁, p₂, p₃, p₄]

/-- Graph `H_5(p_1, p_2, p_3)` of Figure 3: `5`-cycle `v_1 - v_2 - v_3 - v_4 - v_5 - v_1` with `k`
support neighbors `u_i` of `v_2` (`1`) having `q i` pendants each, plus `p_1, p_2, p_3` pendants
on `v_1, v_2, v_3`. -/
abbrev unicyclicH5 (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ) :
    SimpleGraph ((Fin 5 ⊕ Fin k) ⊕ Σ w : Fin 5 ⊕ Fin k, Fin (Sum.elim ![p₁, p₂, p₃, 0, 0] q w)) :=
  (stemHubCore (cycleGraph 5) 1 k).attachPendants (Sum.elim ![p₁, p₂, p₃, 0, 0] q)

/-- Graph `H_6(p_1, p_2, p_3, p_4, p_5)` of Figure 3: `C_5` with `p_1..p_5` pendants on
`v_1..v_5`. -/
abbrev unicyclicH6 (p₁ p₂ p₃ p₄ p₅ : ℕ) :
    SimpleGraph (Fin 5 ⊕ Σ w : Fin 5, Fin (![p₁, p₂, p₃, p₄, p₅] w)) :=
  (cycleGraph 5).attachPendants ![p₁, p₂, p₃, p₄, p₅]

/-- Graph `H_7(p_1, p_2, p_3)` of Figure 3: `C_6` with pendants on `v_1, v_2, v_3`. -/
abbrev unicyclicH7 (p₁ p₂ p₃ : ℕ) :
    SimpleGraph (Fin 6 ⊕ Σ w : Fin 6, Fin (![p₁, p₂, p₃, 0, 0, 0] w)) :=
  (cycleGraph 6).attachPendants ![p₁, p₂, p₃, 0, 0, 0]

/-- Graph `H_8(p_1, p_2, p_3)` of Figure 3: `C_6` with pendants on alternating vertices
`v_1, v_3, v_5`. -/
abbrev unicyclicH8 (p₁ p₂ p₃ : ℕ) :
    SimpleGraph (Fin 6 ⊕ Σ w : Fin 6, Fin (![p₁, 0, p₂, 0, p₃, 0] w)) :=
  (cycleGraph 6).attachPendants ![p₁, 0, p₂, 0, p₃, 0]

/-- Graph `H_9(p_1, p_2, p_3)` of Figure 3: `C_7` with pendants on consecutive vertices
`v_1, v_2, v_3`. -/
abbrev unicyclicH9 (p₁ p₂ p₃ : ℕ) :
    SimpleGraph (Fin 7 ⊕ Σ w : Fin 7, Fin (![p₁, p₂, p₃, 0, 0, 0, 0] w)) :=
  (cycleGraph 7).attachPendants ![p₁, p₂, p₃, 0, 0, 0, 0]

/-! ### 4. Bicyclic Graph Families (Figure 4) -/

/-- Core of `M_1(p_1, p_2, p_3)`: bowtie of two triangles `{v_1, v_2, v_3}` and `{v_1, v_4, v_5}`
sharing `v_1` (`0`). -/
abbrev m1Core : SimpleGraph (Fin 5) :=
  finEdgeListGraph 5 [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]

/-- Graph `M_1(p_1, p_2, p_3)` of Figure 4. -/
abbrev bicyclicM1 (p₁ p₂ p₃ : ℕ) :
    SimpleGraph (Fin 5 ⊕ Σ w : Fin 5, Fin (![p₁, p₂, p₃, 0, 0] w)) :=
  m1Core.attachPendants ![p₁, p₂, p₃, 0, 0]

/-- Core of `M_2(p_1, p_2, p_3)`: diamond `K_4 - e` with chord `v_1 v_3` (`0`–`2`). -/
abbrev m2Core : SimpleGraph (Fin 4) :=
  finEdgeListGraph 4 [(0, 1), (0, 2), (1, 2), (0, 3), (2, 3)]

/-- Graph `M_2(p_1, p_2, p_3)` of Figure 4. -/
abbrev bicyclicM2 (p₁ p₂ p₃ : ℕ) :
    SimpleGraph (Fin 4 ⊕ Σ w : Fin 4, Fin (![p₁, p₂, p₃, 0] w)) :=
  m2Core.attachPendants ![p₁, p₂, p₃, 0]

/-- Core of `M_3(p_1, p_2, p_3)`: triangle `{v_1, v_2, v_3}` plus `4`-cycle
`v_1 - v_5 - v_4 - v_3 - v_1`. -/
abbrev m3Core : SimpleGraph (Fin 5) :=
  finEdgeListGraph 5 [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- Graph `M_3(p_1, p_2, p_3)` of Figure 4. -/
abbrev bicyclicM3 (p₁ p₂ p₃ : ℕ) :
    SimpleGraph (Fin 5 ⊕ Σ w : Fin 5, Fin (![p₁, p₂, p₃, 0, 0] w)) :=
  m3Core.attachPendants ![p₁, p₂, p₃, 0, 0]

/-- Core of `M_4(p_1, p_2)`: two triangles `{v_1, v_5, v_6}` and `{v_2, v_3, v_4}` joined by bridge
`v_1 v_2`. -/
abbrev m4Core : SimpleGraph (Fin 6) :=
  finEdgeListGraph 6 [(0, 1), (1, 2), (1, 3), (2, 3), (0, 4), (0, 5), (4, 5)]

/-- Graph `M_4(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM4 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 6 ⊕ Σ w : Fin 6, Fin (![p₁, p₂, 0, 0, 0, 0] w)) :=
  m4Core.attachPendants ![p₁, p₂, 0, 0, 0, 0]

/-- Core of `M_5(p_1, p_2)`: triangle `{v_3, v_4, v_5}` plus `4`-cycle
`v_3 - v_2 - v_1 - v_5 - v_3`. -/
abbrev m5Core : SimpleGraph (Fin 5) :=
  finEdgeListGraph 5 [(0, 1), (1, 2), (2, 3), (2, 4), (3, 4), (4, 0)]

/-- Graph `M_5(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM5 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 5 ⊕ Σ w : Fin 5, Fin (![p₁, p₂, 0, 0, 0] w)) :=
  m5Core.attachPendants ![p₁, p₂, 0, 0, 0]

/-- Core of `M_6(p_1, p_2)`: domino graph of two `4`-cycles `v_1 - v_4 - v_3 - v_2 - v_1` and
`v_1 - v_6 - v_5 - v_2 - v_1` sharing edge `v_1 v_2`. -/
abbrev m6Core : SimpleGraph (Fin 6) :=
  finEdgeListGraph 6 [(0, 1), (0, 3), (3, 2), (2, 1), (0, 5), (5, 4), (4, 1)]

/-- Graph `M_6(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM6 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 6 ⊕ Σ w : Fin 6, Fin (![p₁, p₂, 0, 0, 0, 0] w)) :=
  m6Core.attachPendants ![p₁, p₂, 0, 0, 0, 0]

/-- Core of `M_7(p_1, p_2)`: `4`-cycle `v_1 - v_6 - v_7 - v_2 - v_1` and `5`-cycle
`v_1 - v_5 - v_4 - v_3 - v_2 - v_1` sharing edge `v_1 v_2`. -/
abbrev m7Core : SimpleGraph (Fin 7) :=
  finEdgeListGraph 7 [(0, 1), (0, 5), (5, 6), (6, 1), (0, 4), (4, 3), (3, 2), (2, 1)]

/-- Graph `M_7(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM7 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 7 ⊕ Σ w : Fin 7, Fin (![p₁, p₂, 0, 0, 0, 0, 0] w)) :=
  m7Core.attachPendants ![p₁, p₂, 0, 0, 0, 0, 0]

/-- Core of `M_8(p_1, p_2)`: triangle `v_1 - v_5 - v_2 - v_1` and `4`-cycle
`v_1 - v_4 - v_3 - v_2 - v_1` sharing edge `v_1 v_2`. -/
abbrev m8Core : SimpleGraph (Fin 5) :=
  finEdgeListGraph 5 [(0, 1), (0, 4), (4, 1), (0, 3), (3, 2), (2, 1)]

/-- Graph `M_8(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM8 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 5 ⊕ Σ w : Fin 5, Fin (![p₁, p₂, 0, 0, 0] w)) :=
  m8Core.attachPendants ![p₁, p₂, 0, 0, 0]

/-- Core of `M_9(p_1, p_2)`: bowtie `{v_1, v_3, v_4}` and `{v_1, v_5, v_6}` at `v_1` plus edge
`v_1 v_2`. -/
abbrev m9Core : SimpleGraph (Fin 6) :=
  finEdgeListGraph 6 [(0, 1), (0, 2), (0, 3), (2, 3), (0, 4), (0, 5), (4, 5)]

/-- Graph `M_9(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM9 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 6 ⊕ Σ w : Fin 6, Fin (![p₁, p₂, 0, 0, 0, 0] w)) :=
  m9Core.attachPendants ![p₁, p₂, 0, 0, 0, 0]

/-- Core of `M_{10}(p_1, p_2)`: bowtie of `4`-cycle `v_1 - v_2 - v_3 - v_4 - v_1` and triangle
`{v_1, v_5, v_6}` sharing `v_1`. -/
abbrev m10Core : SimpleGraph (Fin 6) :=
  finEdgeListGraph 6 [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (0, 5), (4, 5)]

/-- Graph `M_{10}(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM10 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 6 ⊕ Σ w : Fin 6, Fin (![p₁, p₂, 0, 0, 0, 0] w)) :=
  m10Core.attachPendants ![p₁, p₂, 0, 0, 0, 0]

/-- Core of `M_{11}(p_1, p_2)`: bowtie of `5`-cycle `v_1 - v_2 - v_3 - v_4 - v_5 - v_1` and
triangle `{v_1, v_6, v_7}` sharing `v_1`. -/
abbrev m11Core : SimpleGraph (Fin 7) :=
  finEdgeListGraph 7 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (0, 6), (5, 6)]

/-- Graph `M_{11}(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM11 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 7 ⊕ Σ w : Fin 7, Fin (![p₁, p₂, 0, 0, 0, 0, 0] w)) :=
  m11Core.attachPendants ![p₁, p₂, 0, 0, 0, 0, 0]

/-- Core of `M_{12}(p_1, p_2)`: `v_1` (`0`) joined to `v_2` (`1`) of diamond `{v_2, v_3, v_4, v_5}`
with chord `v_2 v_4` (`1`–`3`). -/
abbrev m12Core : SimpleGraph (Fin 5) :=
  finEdgeListGraph 5 [(0, 1), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4)]

/-- Graph `M_{12}(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM12 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 5 ⊕ Σ w : Fin 5, Fin (![p₁, p₂, 0, 0, 0] w)) :=
  m12Core.attachPendants ![p₁, p₂, 0, 0, 0]

/-- Core of `M_{13}(p_1, p_2)`: `4`-cycle `v_1 - v_2 - v_4 - v_5 - v_1` and triangle
`{v_2, v_3, v_4}` sharing `v_2 v_4`. -/
abbrev m13Core : SimpleGraph (Fin 5) :=
  finEdgeListGraph 5 [(0, 1), (0, 4), (4, 3), (3, 1), (1, 2), (2, 3)]

/-- Graph `M_{13}(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM13 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 5 ⊕ Σ w : Fin 5, Fin (![p₁, p₂, 0, 0, 0] w)) :=
  m13Core.attachPendants ![p₁, p₂, 0, 0, 0]

/-- Core of `M_{14}(p_1, p_2)`: `5`-cycle `v_1 - v_2 - v_4 - v_5 - v_6 - v_1` and triangle
`{v_2, v_3, v_4}` sharing `v_2 v_4`. -/
abbrev m14Core : SimpleGraph (Fin 6) :=
  finEdgeListGraph 6 [(0, 1), (0, 5), (5, 4), (4, 3), (3, 1), (1, 2), (2, 3)]

/-- Graph `M_{14}(p_1, p_2)` of Figure 4. -/
abbrev bicyclicM14 (p₁ p₂ : ℕ) :
    SimpleGraph (Fin 6 ⊕ Σ w : Fin 6, Fin (![p₁, p₂, 0, 0, 0, 0] w)) :=
  m14Core.attachPendants ![p₁, p₂, 0, 0, 0, 0]

end Papers.arxiv_2303_04588
