module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilien Gadouleau, David C. Kutner,
   "Words fixing the kernel network and maximum independent sets in graphs", arXiv:2307.05216
   (v1), https://arxiv.org/abs/2307.05216. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Independent
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Boolean Networks, the Kernel Network, and Words Fixing the Kernel Network

Formalization of Sections 2, 3.1, and the foundational definitions of Section 4 of
Maximilien Gadouleau and David C. Kutner, *"Words fixing the kernel network and maximum
independent sets in graphs"* (`arXiv:2307.05216v1`).

Given a simple graph $G = (V, E)$, a Boolean configuration is a map $x : V \to \mathrm{Bool}$ with
support $\mathrm{ones}(x) = \{v \in V : x_v = \mathrm{true}\}$. The **kernel network**
$\mathrm{K}(G) : (V \to \mathrm{Bool}) \to (V \to \mathrm{Bool})$ updates each vertex $v$ to
$\bigwedge_{u \sim v} \neg x_u$. Its fixed points are precisely the indicator configurations of
maximal independent sets (equivalently, independent dominating sets / kernels) of $G$.

A word $w \in V^*$ acts sequentially on configurations via
$\mathrm{K}(G)^w = \mathrm{K}(G)^{w_l} \circ \dots \circ \mathrm{K}(G)^{w_1}$, and **fixes**
$\mathrm{K}(G)$ if $\mathrm{K}(G)^w(x) \in \mathrm{Fix}(\mathrm{K}(G))$ for every initial
configuration $x$. We formalize prefixing words, suffixing words, the vertex-cover
characterization of words prefixing $\mathrm{K}(G)$, the overlapping prefix-suffix criterion for
fixing words, and the notion of a **permis** (a permutation of $V$ that fixes $\mathrm{K}(G)$).

## Main declarations

- **Boolean configurations and sequential updates**:
  `Papers.arxiv_2307_05216.ones`, `Papers.arxiv_2307_05216.zeros`,
  `Papers.arxiv_2307_05216.ofSet`, `Papers.arxiv_2307_05216.updateVertex`,
  `Papers.arxiv_2307_05216.updateWord`, `Papers.arxiv_2307_05216.fixedPoints`,
  `Papers.arxiv_2307_05216.Fixes`.
- **The kernel network and maximal independent sets**:
  `Papers.arxiv_2307_05216.kernelNet`,
  `Papers.arxiv_2307_05216.mem_fixedPoints_kernelNet_iff_isIndepDominatingSet`,
  `Papers.arxiv_2307_05216.fixedPoints_kernelNet`,
  `Papers.arxiv_2307_05216.mem_fixedPoints_kernelNet_iff_maximal_isIndepSet`,
  `Papers.arxiv_2307_05216.not_fixes_kernelNet_pathGraph_three_012`,
  `Papers.arxiv_2307_05216.fixes_kernelNet_pathGraph_three_021`.
- **Visited vertices, permutations, prefixing and suffixing words**:
  `Papers.arxiv_2307_05216.visited`,
  `Papers.arxiv_2307_05216.IsPermutationWord`,
  `Papers.arxiv_2307_05216.Prefixes`,
  `Papers.arxiv_2307_05216.Suffixes`,
  `Papers.arxiv_2307_05216.isIndepSet_ones_updateWord_kernelNet`,
  `Papers.arxiv_2307_05216.ones_subset_ones_updateWord_kernelNet`,
  `Papers.arxiv_2307_05216.exists_mem_ones_updateWord_kernelNet_of_mem_visited`,
  `Papers.arxiv_2307_05216.proposition_prefix`,
  `Papers.arxiv_2307_05216.IsPermutationWord.fixes_append_self`,
  `Papers.arxiv_2307_05216.updateVertex_kernelNet_idem`,
  `Papers.arxiv_2307_05216.updateVertex_kernelNet_comm_of_not_adj`,
  `Papers.arxiv_2307_05216.updateWord_kernelNet_append_self_of_isIndepSet`,
  `Papers.arxiv_2307_05216.Fixes.of_prefixes_append_indep_append_suffixes`,
  `Papers.arxiv_2307_05216.proposition_prefix_and_suffix`.
- **Permis and graph isomorphism invariance**:
  `Papers.arxiv_2307_05216.IsPermis`,
  `Papers.arxiv_2307_05216.HasPermis`,
  `Papers.arxiv_2307_05216.isPermis_pathGraph_three_021`,
  `Papers.arxiv_2307_05216.hasPermis_pathGraph_three`,
  `Papers.arxiv_2307_05216.Iso.kernelNet_comp`,
  `Papers.arxiv_2307_05216.Iso.updateWord_kernelNet_comp`,
  `Papers.arxiv_2307_05216.Iso.isPermis_map_iff`,
  `Papers.arxiv_2307_05216.Iso.hasPermis_iff`.

## Source correspondence

- Section 2.1 (Boolean networks): `ones`, `zeros`, `ofSet`, `updateVertex`, `updateWord`,
  `fixedPoints`, `Fixes`.
- Section 2.2 (The kernel network): `kernelNet`,
  `mem_fixedPoints_kernelNet_iff_isIndepDominatingSet`, `fixedPoints_kernelNet`,
  `mem_fixedPoints_kernelNet_iff_maximal_isIndepSet`.
- Section 3 (Words fixing the kernel network):
  - $P_3$ examples: `not_fixes_kernelNet_pathGraph_three_012`,
    `fixes_kernelNet_pathGraph_three_021`.
  - Permutations and double-permutation fixing: `IsPermutationWord`,
    `IsPermutationWord.fixes_append_self`.
  - Proposition 1:
    `Fixes.of_prefixes_append_indep_append_suffixes`, `proposition_prefix_and_suffix`.
  - Proposition 2: `proposition_prefix`.
- Section 4 (Graphs with a permis): `IsPermis`, `HasPermis`, `Iso.isPermis_map_iff`,
  `Iso.hasPermis_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_05216

open SimpleGraph

variable {V W : Type*}

/-! ### 1. Configurations and Boolean Networks -/

/-- The support set $\mathrm{one}(x) = \{v \in V : x_v = 1\}$ of a Boolean configuration
`x : V → Bool`. -/
def ones (x : V → Bool) : Set V := {v | x v = true}

lemma ones_def (x : V → Bool) : ones x = {v | x v = true} := rfl

@[simp, grind =]
lemma mem_ones_iff {x : V → Bool} {v : V} : v ∈ ones x ↔ x v = true := Iff.rfl

/-- The zero set $\mathrm{zero}(x) = \{v \in V : x_v = 0\}$ of a Boolean configuration
`x : V → Bool`. -/
def zeros (x : V → Bool) : Set V := {v | x v = false}

lemma zeros_def (x : V → Bool) : zeros x = {v | x v = false} := rfl

@[simp, grind =]
lemma mem_zeros_iff {x : V → Bool} {v : V} : v ∈ zeros x ↔ x v = false := Iff.rfl

@[simp]
lemma compl_ones (x : V → Bool) : (ones x)ᶜ = zeros x := by
  ext v
  simp

@[simp]
lemma compl_zeros (x : V → Bool) : (zeros x)ᶜ = ones x := by
  ext v
  simp

lemma disjoint_ones_zeros (x : V → Bool) : Disjoint (ones x) (zeros x) := by
  rw [← compl_ones]
  exact disjoint_compl_right

@[simp]
lemma ones_union_zeros (x : V → Bool) : ones x ∪ zeros x = Set.univ := by
  rw [← compl_ones]
  exact Set.union_compl_self (ones x)

/-- The indicator Boolean configuration associated to a vertex subset `S : Set V`. -/
noncomputable def ofSet (S : Set V) : V → Bool :=
  fun v ↦ by classical exact decide (v ∈ S)

lemma ofSet_def (S : Set V) [DecidablePred (· ∈ S)] :
    ofSet S = fun v ↦ decide (v ∈ S) := by
  funext v
  simp only [ofSet]
  congr

@[simp, grind =]
lemma ofSet_apply_eq_true_iff {S : Set V} {v : V} : ofSet S v = true ↔ v ∈ S := by
  classical simp [ofSet]

@[simp, grind =]
lemma ofSet_apply_eq_false_iff {S : Set V} {v : V} : ofSet S v = false ↔ v ∉ S := by
  classical simp [ofSet]

@[simp]
lemma ones_ofSet (S : Set V) : ones (ofSet S) = S := by
  ext v
  simp

@[simp]
lemma zeros_ofSet (S : Set V) : zeros (ofSet S) = Sᶜ := by
  ext v
  simp

@[simp]
lemma ofSet_ones (x : V → Bool) : ofSet (ones x) = x := by
  funext v
  cases h : x v <;> simp [h]

/-- The single-vertex sequential update $F^v(x)$ of a Boolean network
`F : (V → Bool) → (V → Bool)` at vertex `v : V`, agreeing with `F x` at `v` and with `x` at all
other vertices. -/
noncomputable def updateVertex (F : (V → Bool) → (V → Bool)) (v : V) (x : V → Bool) : V → Bool :=
  by classical exact Function.update x v (F x v)

lemma updateVertex_def [DecidableEq V] (F : (V → Bool) → (V → Bool)) (v : V) (x : V → Bool) :
    updateVertex F v x = Function.update x v (F x v) := by
  funext u
  simp only [updateVertex]
  congr

@[simp, grind =]
lemma updateVertex_self (F : (V → Bool) → (V → Bool)) (v : V) (x : V → Bool) :
    updateVertex F v x v = F x v := by
  classical simp [updateVertex]

lemma updateVertex_of_ne (F : (V → Bool) → (V → Bool)) {v u : V} (x : V → Bool) (h : u ≠ v) :
    updateVertex F v x u = x u := by
  classical simp [updateVertex, h]

/-- The sequential update $F^w(x) = (F^{w_l} \circ \dots \circ F^{w_1})(x)$ of a Boolean network
`F` along a word `w : List V`. -/
noncomputable def updateWord (F : (V → Bool) → (V → Bool)) (w : List V) (x : V → Bool) :
    V → Bool :=
  w.foldl (fun y v ↦ updateVertex F v y) x

lemma updateWord_def (F : (V → Bool) → (V → Bool)) (w : List V) (x : V → Bool) :
    updateWord F w x = w.foldl (fun y v ↦ updateVertex F v y) x := rfl

@[simp, grind =]
lemma updateWord_nil (F : (V → Bool) → (V → Bool)) (x : V → Bool) :
    updateWord F [] x = x := rfl

@[simp, grind =]
lemma updateWord_cons (F : (V → Bool) → (V → Bool)) (v : V) (w : List V) (x : V → Bool) :
    updateWord F (v :: w) x = updateWord F w (updateVertex F v x) := rfl

@[simp]
lemma updateWord_singleton (F : (V → Bool) → (V → Bool)) (v : V) (x : V → Bool) :
    updateWord F [v] x = updateVertex F v x := rfl

@[simp]
lemma updateWord_append (F : (V → Bool) → (V → Bool)) (w₁ w₂ : List V) (x : V → Bool) :
    updateWord F (w₁ ++ w₂) x = updateWord F w₂ (updateWord F w₁ x) :=
  List.foldl_append

/-- The set $\mathrm{Fix}(F) = \{x \in \{0, 1\}^V : F(x) = x\}$ of fixed points of a Boolean
network `F`. -/
def fixedPoints (F : (V → Bool) → (V → Bool)) : Set (V → Bool) := {x | F x = x}

lemma fixedPoints_def (F : (V → Bool) → (V → Bool)) : fixedPoints F = {x | F x = x} := rfl

@[simp, grind =]
lemma mem_fixedPoints_iff {F : (V → Bool) → (V → Bool)} {x : V → Bool} :
    x ∈ fixedPoints F ↔ F x = x := Iff.rfl

/-- A word `w : List V` **fixes** a Boolean network `F` if $F^w(x) \in \mathrm{Fix}(F)$ for every
initial configuration `x : V → Bool`. -/
def Fixes (F : (V → Bool) → (V → Bool)) (w : List V) : Prop :=
  ∀ x, updateWord F w x ∈ fixedPoints F

lemma fixes_def (F : (V → Bool) → (V → Bool)) (w : List V) :
    Fixes F w = (∀ x, updateWord F w x ∈ fixedPoints F) := rfl

@[grind =]
lemma fixes_iff {F : (V → Bool) → (V → Bool)} {w : List V} :
    Fixes F w ↔ ∀ x, F (updateWord F w x) = updateWord F w x := Iff.rfl

lemma updateVertex_eq_self_of_mem_fixedPoints {F : (V → Bool) → (V → Bool)} {x : V → Bool}
    (hx : x ∈ fixedPoints F) (v : V) :
    updateVertex F v x = x := by
  funext u
  by_cases huv : u = v
  · subst huv
    rw [updateVertex_self, mem_fixedPoints_iff.mp hx]
  · exact updateVertex_of_ne F x huv

lemma updateWord_eq_self_of_mem_fixedPoints {F : (V → Bool) → (V → Bool)} {x : V → Bool}
    (hx : x ∈ fixedPoints F) (w : List V) :
    updateWord F w x = x := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    rw [updateWord_cons, updateVertex_eq_self_of_mem_fixedPoints hx v, ih]

/-! ### 2. The Kernel Network and Maximal Independent Sets -/

/-- The **kernel network** $\mathrm{K}(G)$ on a simple graph `G`: for a configuration
`x : V → Bool` and vertex `v : V`, $\mathrm{K}(G)(x)_v = \bigwedge_{u \sim v} \neg x_u$. -/
noncomputable def kernelNet (G : SimpleGraph V) (x : V → Bool) (v : V) : Bool :=
  by classical exact decide (∀ u, G.Adj u v → x u = false)

lemma kernelNet_def (G : SimpleGraph V) (x : V → Bool) (v : V)
    [Decidable (∀ u, G.Adj u v → x u = false)] :
    kernelNet G x v = decide (∀ u, G.Adj u v → x u = false) := by
  simp only [kernelNet]
  congr

@[simp, grind =]
theorem kernelNet_eq_true_iff {G : SimpleGraph V} {x : V → Bool} {v : V} :
    kernelNet G x v = true ↔ ∀ u, G.Adj v u → x u = false := by
  classical
  simp only [kernelNet, decide_eq_true_eq]
  exact forall_congr' fun u ↦ imp_congr_left (G.adj_comm u v)

theorem kernelNet_eq_true_iff' {G : SimpleGraph V} {x : V → Bool} {v : V} :
    kernelNet G x v = true ↔ ∀ u, G.Adj u v → x u = false := by
  classical simp [kernelNet]

@[simp, grind =]
theorem kernelNet_eq_false_iff {G : SimpleGraph V} {x : V → Bool} {v : V} :
    kernelNet G x v = false ↔ ∃ u, G.Adj v u ∧ x u = true := by
  rw [← Bool.not_eq_true, kernelNet_eq_true_iff]
  push Not
  simp

theorem kernelNet_eq_false_iff' {G : SimpleGraph V} {x : V → Bool} {v : V} :
    kernelNet G x v = false ↔ ∃ u, G.Adj u v ∧ x u = true := by
  rw [← Bool.not_eq_true, kernelNet_eq_true_iff']
  push Not
  simp

/-- A configuration `x` is a fixed point of the kernel network $\mathrm{K}(G)$ if and only if
its support $\mathrm{ones}(x)$ is an independent dominating set (kernel) of `G`. -/
theorem mem_fixedPoints_kernelNet_iff_isIndepDominatingSet {G : SimpleGraph V} {x : V → Bool} :
    x ∈ fixedPoints (kernelNet G) ↔ G.IsIndepDominatingSet (ones x) := by
  rw [mem_fixedPoints_iff, funext_iff, isIndepDominatingSet_iff, isDominatingSet_iff]
  constructor
  · intro hfix
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun v hv ↦ ?_⟩
    · have hkv : kernelNet G x u = true := by rw [hfix u]; exact hu
      have hfalse : x v = false := kernelNet_eq_true_iff.mp hkv v hadj
      exact Bool.false_ne_true (hfalse.symm.trans hv)
    · have hxv : x v = false := Bool.eq_false_iff.mpr hv
      have hkv : kernelNet G x v = false := by rw [hfix v, hxv]
      obtain ⟨u, hadj, hxu⟩ := kernelNet_eq_false_iff.mp hkv
      exact ⟨u, hxu, hadj⟩
  · rintro ⟨hInd, hDom⟩ v
    cases hxv : x v
    · rw [kernelNet_eq_false_iff]
      have hv : v ∉ ones x := by simp [hxv]
      obtain ⟨u, hu, hadj⟩ := hDom v hv
      exact ⟨u, hadj, hu⟩
    · rw [kernelNet_eq_true_iff]
      intro u hadj
      by_contra hxu
      have hu : u ∈ ones x := by simpa using hxu
      have hv : v ∈ ones x := hxv
      exact hInd hv hu (G.ne_of_adj hadj) hadj

/-- The set of fixed points of $\mathrm{K}(G)$ equals the set of configurations whose support is
an independent dominating set of `G`. -/
theorem fixedPoints_kernelNet (G : SimpleGraph V) :
    fixedPoints (kernelNet G) = {x | G.IsIndepDominatingSet (ones x)} := by
  ext x
  exact mem_fixedPoints_kernelNet_iff_isIndepDominatingSet

/-- A configuration `x` is a fixed point of $\mathrm{K}(G)$ if and only if its support
$\mathrm{ones}(x)$ is an inclusion-maximal independent set of `G`. -/
theorem mem_fixedPoints_kernelNet_iff_maximal_isIndepSet {G : SimpleGraph V} {x : V → Bool} :
    x ∈ fixedPoints (kernelNet G) ↔ Maximal G.IsIndepSet (ones x) := by
  rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet,
    G.isIndepDominatingSet_iff_maximal_isIndepSet]

/-! ### 3. Visited Vertices, Permutations, Prefixes, and Suffixes -/

/-- The set $[w] = \{v \in V : v \in w\}$ of vertices visited by a word `w : List V`. -/
def visited (w : List V) : Set V := {v | v ∈ w}

lemma visited_def (w : List V) : visited w = {v | v ∈ w} := rfl

@[simp, grind =]
lemma mem_visited_iff {w : List V} {v : V} : v ∈ visited w ↔ v ∈ w := Iff.rfl

@[simp]
lemma visited_nil : visited ([] : List V) = ∅ := by
  ext v
  simp

@[simp]
lemma visited_cons (v : V) (w : List V) : visited (v :: w) = insert v (visited w) := by
  ext u
  simp

@[grind =]
lemma visited_singleton (v : V) : visited [v] = {v} := by
  ext u
  simp

@[simp]
lemma visited_append (w₁ w₂ : List V) : visited (w₁ ++ w₂) = visited w₁ ∪ visited w₂ := by
  ext u
  simp

/-- If a vertex `v` is not visited by `w`, then sequential update along `w` leaves the state at
`v` unchanged. -/
theorem updateWord_apply_of_not_mem_visited {F : (V → Bool) → (V → Bool)} {w : List V}
    {x : V → Bool} {v : V} (hv : v ∉ visited w) :
    updateWord F w x v = x v := by
  induction w generalizing x with
  | nil => rfl
  | cons u w ih =>
    simp only [visited_cons, Set.mem_insert_iff, not_or] at hv
    rw [updateWord_cons, ih hv.2, updateVertex_of_ne F x hv.1]

/-- A word `w : List V` is a **permutation** of `V` if it contains no duplicate entries and visits
every vertex of `V`. -/
def IsPermutationWord (w : List V) : Prop := w.Nodup ∧ ∀ v : V, v ∈ w

lemma isPermutationWord_def (w : List V) :
    IsPermutationWord w = (w.Nodup ∧ ∀ v : V, v ∈ w) := rfl

@[grind =]
lemma isPermutationWord_iff {w : List V} :
    IsPermutationWord w ↔ w.Nodup ∧ ∀ v : V, v ∈ w := Iff.rfl

lemma IsPermutationWord.nodup {w : List V} (h : IsPermutationWord w) : w.Nodup := h.1

lemma IsPermutationWord.mem {w : List V} (h : IsPermutationWord w) (v : V) : v ∈ w := h.2 v

@[simp]
lemma IsPermutationWord.visited_eq_univ {w : List V} (h : IsPermutationWord w) :
    visited w = Set.univ :=
  Set.eq_univ_iff_forall.mpr h.2

/-- A word `w` **prefixes** the kernel network $\mathrm{K}(G)$ if $\mathrm{K}(G)^w(x)$ has
independent support for every initial configuration `x : V → Bool`. -/
def Prefixes (G : SimpleGraph V) (w : List V) : Prop :=
  ∀ x, G.IsIndepSet (ones (updateWord (kernelNet G) w x))

lemma prefixes_def (G : SimpleGraph V) (w : List V) :
    Prefixes G w = (∀ x, G.IsIndepSet (ones (updateWord (kernelNet G) w x))) := rfl

@[grind =]
lemma prefixes_iff {G : SimpleGraph V} {w : List V} :
    Prefixes G w ↔ ∀ x, G.IsIndepSet (ones (updateWord (kernelNet G) w x)) := Iff.rfl

/-- A word `w` **suffixes** the kernel network $\mathrm{K}(G)$ if $\mathrm{K}(G)^w(y)$ has
independent dominating support whenever `y : V → Bool` has independent support. -/
def Suffixes (G : SimpleGraph V) (w : List V) : Prop :=
  ∀ y, G.IsIndepSet (ones y) →
    G.IsIndepDominatingSet (ones (updateWord (kernelNet G) w y))

lemma suffixes_def (G : SimpleGraph V) (w : List V) :
    Suffixes G w =
      (∀ y, G.IsIndepSet (ones y) →
        G.IsIndepDominatingSet (ones (updateWord (kernelNet G) w y))) := rfl

@[grind =]
lemma suffixes_iff {G : SimpleGraph V} {w : List V} :
    Suffixes G w ↔
      ∀ y, G.IsIndepSet (ones y) →
        G.IsIndepDominatingSet (ones (updateWord (kernelNet G) w y)) := Iff.rfl

/-- When `ones x` is an independent set of `G`, updating any vertex `v` under $\mathrm{K}(G)$ only
grows the set of ones: no vertex in `ones x` can have a neighbor in `ones x`. -/
theorem ones_subset_ones_updateVertex_kernelNet {G : SimpleGraph V} {x : V → Bool}
    (hx : G.IsIndepSet (ones x)) (v : V) :
    ones x ⊆ ones (updateVertex (kernelNet G) v x) := by
  intro u hu
  simp only [mem_ones_iff] at hu ⊢
  by_cases huv : u = v
  · subst huv
    rw [updateVertex_self, kernelNet_eq_true_iff]
    intro w hadj
    by_contra hxw
    have hw : w ∈ ones x := by simpa using hxw
    exact hx hu hw (G.ne_of_adj hadj) hadj
  · rw [updateVertex_of_ne (kernelNet G) x huv]
    exact hu

/-- Updating any single vertex `v` under $\mathrm{K}(G)$ preserves independence of `ones x`. -/
theorem isIndepSet_ones_updateVertex_kernelNet {G : SimpleGraph V} {x : V → Bool}
    (hx : G.IsIndepSet (ones x)) (v : V) :
    G.IsIndepSet (ones (updateVertex (kernelNet G) v x)) := by
  intro a ha b hb hab hadj
  simp only [mem_ones_iff] at ha hb
  by_cases hav : a = v
  · subst hav
    rw [updateVertex_self, kernelNet_eq_true_iff] at ha
    rw [updateVertex_of_ne (kernelNet G) x hab.symm] at hb
    exact Bool.false_ne_true ((ha b hadj).symm.trans hb)
  · by_cases hbv : b = v
    · subst hbv
      rw [updateVertex_self, kernelNet_eq_true_iff] at hb
      rw [updateVertex_of_ne (kernelNet G) x hav] at ha
      exact Bool.false_ne_true ((hb a hadj.symm).symm.trans ha)
    · rw [updateVertex_of_ne (kernelNet G) x hav] at ha
      rw [updateVertex_of_ne (kernelNet G) x hbv] at hb
      exact hx ha hb hab hadj

/-- Updating along any word `w` under $\mathrm{K}(G)$ preserves independence of `ones x`. -/
theorem isIndepSet_ones_updateWord_kernelNet {G : SimpleGraph V} {x : V → Bool}
    (hx : G.IsIndepSet (ones x)) (w : List V) :
    G.IsIndepSet (ones (updateWord (kernelNet G) w x)) := by
  induction w generalizing x with
  | nil => exact hx
  | cons v w ih =>
    exact ih (isIndepSet_ones_updateVertex_kernelNet hx v)

/-- When `ones x` is independent in `G`, updating along any word `w` under $\mathrm{K}(G)$
monotonically enlarges `ones x`. -/
theorem ones_subset_ones_updateWord_kernelNet {G : SimpleGraph V} {x : V → Bool}
    (hx : G.IsIndepSet (ones x)) (w : List V) :
    ones x ⊆ ones (updateWord (kernelNet G) w x) := by
  induction w generalizing x with
  | nil => exact Set.Subset.rfl
  | cons v w ih =>
    exact (ones_subset_ones_updateVertex_kernelNet hx v).trans
      (ih (isIndepSet_ones_updateVertex_kernelNet hx v))

/-- Starting from a configuration `x` with independent support, every vertex visited by `w` is in
the closed neighborhood of $\mathrm{ones}(\mathrm{K}(G)^w(x))$. -/
theorem exists_mem_ones_updateWord_kernelNet_of_mem_visited {G : SimpleGraph V} {x : V → Bool}
    (hx : G.IsIndepSet (ones x)) {w : List V} {v : V} (hv : v ∈ visited w) :
    v ∈ ones (updateWord (kernelNet G) w x) ∨
      ∃ u ∈ ones (updateWord (kernelNet G) w x), G.Adj v u := by
  induction w generalizing x with
  | nil => simp at hv
  | cons a w ih =>
    let x' := updateVertex (kernelNet G) a x
    have hx' : G.IsIndepSet (ones x') := isIndepSet_ones_updateVertex_kernelNet hx a
    simp only [visited_cons, Set.mem_insert_iff] at hv
    rcases hv with rfl | hvw
    · have hsub : ones x' ⊆ ones (updateWord (kernelNet G) w x') :=
        ones_subset_ones_updateWord_kernelNet hx' w
      cases hka : kernelNet G x v
      · obtain ⟨u, hadj, hxu⟩ := kernelNet_eq_false_iff.mp hka
        have hu' : u ∈ ones x' := by
          simp only [x', mem_ones_iff]
          rw [updateVertex_of_ne (kernelNet G) x (G.ne_of_adj hadj).symm]
          exact hxu
        exact Or.inr ⟨u, hsub hu', hadj⟩
      · have hv' : v ∈ ones x' := by
          simp only [x', mem_ones_iff, updateVertex_self]
          exact hka
        exact Or.inl (hsub hv')
    · exact ih hx' hvw

/-- Right-concatenation preserves the prefixing property for $\mathrm{K}(G)$. -/
theorem Prefixes.append_right {G : SimpleGraph V} {wp : List V} (h : Prefixes G wp)
    (w : List V) :
    Prefixes G (wp ++ w) := by
  intro x
  rw [updateWord_append]
  exact isIndepSet_ones_updateWord_kernelNet (h x) w

/-- Left-concatenation preserves the suffixing property for $\mathrm{K}(G)$. -/
theorem Suffixes.append_left {G : SimpleGraph V} {ws : List V} (h : Suffixes G ws)
    (w : List V) :
    Suffixes G (w ++ ws) := by
  intro y hy
  rw [updateWord_append]
  exact h (updateWord (kernelNet G) w y) (isIndepSet_ones_updateWord_kernelNet hy w)

/-- Concatenating a prefixing word `wp` with a suffixing word `ws` yields a word fixing
$\mathrm{K}(G)$. -/
theorem Fixes.of_prefixes_append_suffixes {G : SimpleGraph V} {wp ws : List V}
    (hp : Prefixes G wp) (hs : Suffixes G ws) :
    Fixes (kernelNet G) (wp ++ ws) := by
  intro x
  rw [mem_fixedPoints_kernelNet_iff_isIndepDominatingSet, updateWord_append]
  exact hs (updateWord (kernelNet G) wp x) (hp x)

/-- If two adjacent vertices `u` and `v` are covered by `[w]`, they cannot both belong to
$\mathrm{ones}(\mathrm{K}(G)^w(x))$. -/
private lemma not_mem_ones_updateWord_kernelNet_of_adj_of_mem_visited
    {G : SimpleGraph V} {w : List V} {u v : V} (hadj : G.Adj u v)
    (hvis : u ∈ visited w ∨ v ∈ visited w) (x : V → Bool) :
    ¬ (u ∈ ones (updateWord (kernelNet G) w x) ∧
       v ∈ ones (updateWord (kernelNet G) w x)) := by
  induction w generalizing x with
  | nil => simp at hvis
  | cons a w ih =>
    by_cases hw : u ∈ visited w ∨ v ∈ visited w
    · exact ih hw (updateVertex (kernelNet G) a x)
    · simp only [not_or] at hw
      rcases hw with ⟨huw, hvw⟩
      simp only [visited_cons, Set.mem_insert_iff] at hvis
      rintro ⟨hu, hv⟩
      rw [mem_ones_iff, updateWord_cons,
        updateWord_apply_of_not_mem_visited huw] at hu
      rw [mem_ones_iff, updateWord_cons,
        updateWord_apply_of_not_mem_visited hvw] at hv
      have hva : u = a ∨ v = a := by tauto
      rcases hva with rfl | rfl
      · rw [updateVertex_self, kernelNet_eq_true_iff] at hu
        rw [updateVertex_of_ne (kernelNet G) x (G.ne_of_adj hadj).symm] at hv
        exact Bool.false_ne_true ((hu v hadj).symm.trans hv)
      · rw [updateVertex_self, kernelNet_eq_true_iff] at hv
        rw [updateVertex_of_ne (kernelNet G) x (G.ne_of_adj hadj)] at hu
        exact Bool.false_ne_true ((hv u hadj.symm).symm.trans hu)

/-- A word `w` prefixes the kernel network $\mathrm{K}(G)$ if and only if its visited vertex set
$[w]$ is a vertex cover of `G`. -/
theorem proposition_prefix (G : SimpleGraph V) (w : List V) :
    Prefixes G w ↔ G.IsVertexCover (visited w) := by
  constructor
  · intro hpref u v hadj
    by_contra! hnot
    rcases hnot with ⟨hu, hv⟩
    have hInd := hpref (fun _ ↦ true)
    have hu1 : u ∈ ones (updateWord (kernelNet G) w (fun _ ↦ true)) := by
      simp [updateWord_apply_of_not_mem_visited hu]
    have hv1 : v ∈ ones (updateWord (kernelNet G) w (fun _ ↦ true)) := by
      simp [updateWord_apply_of_not_mem_visited hv]
    exact hInd hu1 hv1 (G.ne_of_adj hadj) hadj
  · intro hvc x u hu v hv _ hadj
    exact not_mem_ones_updateWord_kernelNet_of_adj_of_mem_visited hadj (hvc hadj) x ⟨hu, hv⟩

/-- Any word visiting all vertices of `G` prefixes $\mathrm{K}(G)$. -/
theorem prefixes_of_visited_eq_univ {G : SimpleGraph V} {w : List V}
    (hw : visited w = Set.univ) :
    Prefixes G w := by
  rw [proposition_prefix, hw]
  exact isVertexCover_univ

/-- Any word visiting all vertices of `G` suffixes $\mathrm{K}(G)$. -/
theorem suffixes_of_visited_eq_univ {G : SimpleGraph V} {w : List V}
    (hw : visited w = Set.univ) :
    Suffixes G w := by
  intro y hy
  refine ⟨isIndepSet_ones_updateWord_kernelNet hy w, fun v hv ↦ ?_⟩
  have hmem : v ∈ visited w := by rw [hw]; trivial
  rcases exists_mem_ones_updateWord_kernelNet_of_mem_visited hy hmem with h1 | h2
  · exact absurd h1 hv
  · exact h2

/-- Every permutation word of `V` prefixes $\mathrm{K}(G)$. -/
theorem IsPermutationWord.prefixes {G : SimpleGraph V} {w : List V}
    (hw : IsPermutationWord w) :
    Prefixes G w :=
  prefixes_of_visited_eq_univ hw.visited_eq_univ

/-- Every permutation word of `V` suffixes $\mathrm{K}(G)$. -/
theorem IsPermutationWord.suffixes {G : SimpleGraph V} {w : List V}
    (hw : IsPermutationWord w) :
    Suffixes G w :=
  suffixes_of_visited_eq_univ hw.visited_eq_univ

/-- For any permutation word `w` of `G`, the doubled word `w ++ w` fixes $\mathrm{K}(G)$. -/
theorem IsPermutationWord.fixes_append_self {G : SimpleGraph V} {w : List V}
    (hw : IsPermutationWord w) :
    Fixes (kernelNet G) (w ++ w) :=
  Fixes.of_prefixes_append_suffixes hw.prefixes hw.suffixes

/-- Updating the same vertex `v` twice in a row under $\mathrm{K}(G)$ is idempotent:
$\mathrm{K}(G)^{vv} = \mathrm{K}(G)^v$. -/
theorem updateVertex_kernelNet_idem (G : SimpleGraph V) (v : V) (x : V → Bool) :
    updateVertex (kernelNet G) v (updateVertex (kernelNet G) v x) =
      updateVertex (kernelNet G) v x := by
  have hval : kernelNet G (updateVertex (kernelNet G) v x) v = kernelNet G x v := by
    rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
    refine forall_congr' fun u ↦ imp_congr_right fun hadj ↦ ?_
    rw [updateVertex_of_ne (kernelNet G) x (G.ne_of_adj hadj).symm]
  funext u
  by_cases huv : u = v
  · subst huv
    rw [updateVertex_self, updateVertex_self, hval]
  · rw [updateVertex_of_ne (kernelNet G) _ huv]

/-- Sequential updates at non-adjacent vertices `u` and `v` under $\mathrm{K}(G)$ commute:
if $u \not\sim v$, then $\mathrm{K}(G)^{uv} = \mathrm{K}(G)^{vu}$. -/
theorem updateVertex_kernelNet_comm_of_not_adj {G : SimpleGraph V} {u v : V}
    (h : ¬ G.Adj u v) (x : V → Bool) :
    updateVertex (kernelNet G) v (updateVertex (kernelNet G) u x) =
      updateVertex (kernelNet G) u (updateVertex (kernelNet G) v x) := by
  by_cases huv : u = v
  · subst huv; rfl
  · have hkv : kernelNet G (updateVertex (kernelNet G) u x) v = kernelNet G x v := by
      rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
      refine forall_congr' fun w ↦ imp_congr_right fun hadj ↦ ?_
      have hwu : w ≠ u := fun hwu ↦ h (hwu ▸ hadj.symm)
      rw [updateVertex_of_ne (kernelNet G) x hwu]
    have hku : kernelNet G (updateVertex (kernelNet G) v x) u = kernelNet G x u := by
      rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
      refine forall_congr' fun w ↦ imp_congr_right fun hadj ↦ ?_
      have hwv : w ≠ v := fun hwv ↦ h (hwv ▸ hadj)
      rw [updateVertex_of_ne (kernelNet G) x hwv]
    funext w
    by_cases hwu : w = u
    · subst hwu
      rw [updateVertex_of_ne (kernelNet G) _ huv, updateVertex_self,
        updateVertex_self, hku]
    · by_cases hwv : w = v
      · subst hwv
        rw [updateVertex_self, hkv,
          updateVertex_of_ne (kernelNet G) _ (Ne.symm huv), updateVertex_self]
      · rw [updateVertex_of_ne (kernelNet G) _ hwv,
          updateVertex_of_ne (kernelNet G) _ hwu,
          updateVertex_of_ne (kernelNet G) _ hwu,
          updateVertex_of_ne (kernelNet G) _ hwv]

private lemma updateWord_kernelNet_updateVertex_comm {G : SimpleGraph V} {m : List V} {v : V}
    (hv : ∀ u ∈ visited m, ¬ G.Adj v u) (x : V → Bool) :
    updateWord (kernelNet G) m (updateVertex (kernelNet G) v x) =
      updateVertex (kernelNet G) v (updateWord (kernelNet G) m x) := by
  induction m generalizing x with
  | nil => rfl
  | cons u m ih =>
    have hvu : ¬ G.Adj v u := hv u (by simp)
    have hm : ∀ w ∈ visited m, ¬ G.Adj v w := fun w hw ↦ hv w (by simp [hw])
    rw [updateWord_cons, updateWord_cons,
      updateVertex_kernelNet_comm_of_not_adj hvu, ih hm]

/-- If the vertices visited by a word `m` form an independent set of `G`, then repeating `m`
twice has the same effect under $\mathrm{K}(G)$ as executing `m` once:
$\mathrm{K}(G)^{mm} = \mathrm{K}(G)^m$. -/
theorem updateWord_kernelNet_append_self_of_isIndepSet {G : SimpleGraph V} {m : List V}
    (hm : G.IsIndepSet (visited m)) (x : V → Bool) :
    updateWord (kernelNet G) (m ++ m) x = updateWord (kernelNet G) m x := by
  induction m generalizing x with
  | nil => rfl
  | cons v m ih =>
    have hv : ∀ u ∈ visited m, ¬ G.Adj v u := fun u hu hadj ↦
      hm (by simp) (by simp [hu]) (G.ne_of_adj hadj) hadj
    have hm' : G.IsIndepSet (visited m) := hm.mono (by simp)
    rw [List.cons_append, updateWord_cons, updateWord_append, updateWord_cons,
      ← updateWord_kernelNet_updateVertex_comm hv, updateVertex_kernelNet_idem,
      ← updateWord_append, ih hm', updateWord_cons]

/-- Three-piece overlapping prefix-suffix criterion for fixing $\mathrm{K}(G)$: if
`wp ++ wm` prefixes $\mathrm{K}(G)$, `wm ++ ws` suffixes $\mathrm{K}(G)$, and `[wm]` is an
independent set of `G`, then `wp ++ wm ++ ws` fixes $\mathrm{K}(G)$. -/
theorem Fixes.of_prefixes_append_indep_append_suffixes {G : SimpleGraph V}
    {wp wm ws : List V} (hp : Prefixes G (wp ++ wm)) (hs : Suffixes G (wm ++ ws))
    (hm : G.IsIndepSet (visited wm)) :
    Fixes (kernelNet G) (wp ++ wm ++ ws) := by
  have hfix : Fixes (kernelNet G) ((wp ++ wm) ++ (wm ++ ws)) :=
    Fixes.of_prefixes_append_suffixes hp hs
  intro x
  have heq :
      updateWord (kernelNet G) (wp ++ wm ++ ws) x =
        updateWord (kernelNet G) ((wp ++ wm) ++ (wm ++ ws)) x := by
    simp only [updateWord_append]
    rw [← updateWord_append (kernelNet G) wm wm,
      updateWord_kernelNet_append_self_of_isIndepSet hm]
  rw [heq]
  exact hfix x

/-- Overlapping prefix-suffix criterion for a word `w` to fix $\mathrm{K}(G)$: if `w.take a`
prefixes $\mathrm{K}(G)$, `w.drop b` suffixes $\mathrm{K}(G)$, and the overlap
`[(w.take a).drop b]` is an independent set of `G`, then `w` fixes $\mathrm{K}(G)$. -/
theorem proposition_prefix_and_suffix {G : SimpleGraph V} {w : List V} {a b : ℕ}
    (hp : Prefixes G (w.take a)) (hs : Suffixes G (w.drop b))
    (hm : G.IsIndepSet (visited ((w.take a).drop b))) :
    Fixes (kernelNet G) w := by
  by_cases hab : a ≤ b
  · have htake : w.take b = w.take a ++ (w.drop a).take (b - a) := by
      rw [← List.take_append_drop a (w.take b), List.take_take, Nat.min_eq_left hab,
        List.drop_take]
    have hpb : Prefixes G (w.take b) := by
      rw [htake]
      exact hp.append_right _
    rw [← List.take_append_drop b w]
    exact Fixes.of_prefixes_append_suffixes hpb hs
  · have hba : b ≤ a := Nat.le_of_not_ge hab
    let wp := w.take b
    let wm := (w.take a).drop b
    let ws := w.drop a
    have h1 : wp ++ wm = w.take a := by
      dsimp [wp, wm]
      have htb : (w.take a).take b = w.take b := by
        rw [List.take_take, Nat.min_eq_left hba]
      rw [← htb, List.take_append_drop]
    have h2 : wm ++ ws = w.drop b := by
      dsimp [wm, ws]
      rw [List.drop_take]
      have hda : (w.drop b).drop (a - b) = w.drop a := by
        rw [List.drop_drop, Nat.add_sub_of_le hba]
      rw [← hda, List.take_append_drop]
    have h3 : wp ++ wm ++ ws = w := by
      rw [h1, List.take_append_drop]
    rw [← h3]
    exact Fixes.of_prefixes_append_indep_append_suffixes (h1.symm ▸ hp) (h2.symm ▸ hs) hm

/-! ### 4. Concrete Examples on the 3-Vertex Path $P_3$ and Permis Invariance -/

/-- On the $3$-vertex path $P_3$, updating the all-one configuration along `[0, 1, 2]` yields
`![false, false, true]`. -/
theorem updateWord_kernelNet_pathGraph_three_012_all_true :
    updateWord (kernelNet (SimpleGraph.pathGraph 3)) [0, 1, 2] (fun _ ↦ true) =
      ![false, false, true] := by
  let G := SimpleGraph.pathGraph 3
  let x₀ : Fin 3 → Bool := fun _ ↦ true
  let x₁ := updateVertex (kernelNet G) 0 x₀
  let x₂ := updateVertex (kernelNet G) 1 x₁
  let x₃ := updateVertex (kernelNet G) 2 x₂
  have hk0 : kernelNet G x₀ 0 = false :=
    kernelNet_eq_false_iff.mpr ⟨1, by decide, rfl⟩
  have hx1_0 : x₁ 0 = false := by
    dsimp [x₁]; rw [updateVertex_self, hk0]
  have hx1_2 : x₁ 2 = true := by
    dsimp [x₁]; rw [updateVertex_of_ne _ _ (by decide)]
  have hk1 : kernelNet G x₁ 1 = false :=
    kernelNet_eq_false_iff.mpr ⟨2, by decide, hx1_2⟩
  have hx2_0 : x₂ 0 = false := by
    dsimp [x₂]; rw [updateVertex_of_ne _ _ (by decide), hx1_0]
  have hx2_1 : x₂ 1 = false := by
    dsimp [x₂]; rw [updateVertex_self, hk1]
  have hk2 : kernelNet G x₂ 2 = true := by
    rw [kernelNet_eq_true_iff]
    intro u hadj
    fin_cases u
    · exact False.elim ((by decide : ¬ G.Adj 2 0) hadj)
    · exact hx2_1
    · exact False.elim ((by decide : ¬ G.Adj 2 2) hadj)
  have hx3_0 : x₃ 0 = false := by
    dsimp [x₃]; rw [updateVertex_of_ne _ _ (by decide), hx2_0]
  have hx3_1 : x₃ 1 = false := by
    dsimp [x₃]; rw [updateVertex_of_ne _ _ (by decide), hx2_1]
  have hx3_2 : x₃ 2 = true := by
    dsimp [x₃]; rw [updateVertex_self, hk2]
  funext i
  fin_cases i
  · exact hx3_0
  · exact hx3_1
  · exact hx3_2

/-- On the $3$-vertex path $P_3$, updating the all-one configuration along `[0, 1, 2]` produces
`![false, false, true]`, which is not a fixed point of $\mathrm{K}(P_3)$; hence `[0, 1, 2]` does
not fix $\mathrm{K}(P_3)$. -/
theorem not_fixes_kernelNet_pathGraph_three_012 :
    ¬ Fixes (kernelNet (SimpleGraph.pathGraph 3)) [0, 1, 2] := by
  intro hfix
  have hfp := mem_fixedPoints_iff.mp (hfix (fun _ ↦ true))
  rw [updateWord_kernelNet_pathGraph_three_012_all_true] at hfp
  have hk0 :
      kernelNet (SimpleGraph.pathGraph 3) ![false, false, true] 0 = true := by
    rw [kernelNet_eq_true_iff]
    intro u hadj
    fin_cases u
    · exact False.elim ((by decide : ¬ (SimpleGraph.pathGraph 3).Adj 0 0) hadj)
    · rfl
    · exact False.elim ((by decide : ¬ (SimpleGraph.pathGraph 3).Adj 0 2) hadj)
  have h0 : (![false, false, true] : Fin 3 → Bool) 0 = false := rfl
  exact Bool.false_ne_true (h0.symm.trans (congrFun hfp 0 |>.symm.trans hk0))

/-- On the $3$-vertex path $P_3$, the word `[0, 2, 1]` fixes $\mathrm{K}(P_3)$. -/
theorem fixes_kernelNet_pathGraph_three_021 :
    Fixes (kernelNet (SimpleGraph.pathGraph 3)) [0, 2, 1] := by
  have hp : Prefixes (SimpleGraph.pathGraph 3) ([0, 2, 1].take 2) := by
    rw [proposition_prefix]
    intro u v hadj
    simp only [mem_visited_iff]
    revert u v hadj
    decide
  have hs : Suffixes (SimpleGraph.pathGraph 3) ([0, 2, 1].drop 0) :=
    suffixes_of_visited_eq_univ (by ext v; fin_cases v <;> simp)
  have hm : (SimpleGraph.pathGraph 3).IsIndepSet (visited (([0, 2, 1].take 2).drop 0)) := by
    intro u hu v hv huv hadj
    simp only [mem_visited_iff] at hu hv
    revert u v hu hv huv hadj
    decide
  exact proposition_prefix_and_suffix hp hs hm

/-- A **permis** for a simple graph `G` is a permutation word of `V` that fixes the kernel network
$\mathrm{K}(G)$. -/
def IsPermis (G : SimpleGraph V) (w : List V) : Prop :=
  IsPermutationWord w ∧ Fixes (kernelNet G) w

lemma isPermis_def (G : SimpleGraph V) (w : List V) :
    IsPermis G w = (IsPermutationWord w ∧ Fixes (kernelNet G) w) := rfl

@[grind =]
lemma isPermis_iff {G : SimpleGraph V} {w : List V} :
    IsPermis G w ↔ IsPermutationWord w ∧ Fixes (kernelNet G) w := Iff.rfl

lemma IsPermis.isPermutationWord {G : SimpleGraph V} {w : List V} (h : IsPermis G w) :
    IsPermutationWord w := h.1

lemma IsPermis.fixes {G : SimpleGraph V} {w : List V} (h : IsPermis G w) :
    Fixes (kernelNet G) w := h.2

/-- A simple graph `G` **has a permis** if there exists a permutation word `w` of `V` fixing
$\mathrm{K}(G)$. -/
def HasPermis (G : SimpleGraph V) : Prop := ∃ w : List V, IsPermis G w

lemma hasPermis_def (G : SimpleGraph V) :
    HasPermis G = (∃ w : List V, IsPermis G w) := rfl

@[grind =]
lemma hasPermis_iff {G : SimpleGraph V} :
    HasPermis G ↔ ∃ w : List V, IsPermis G w := Iff.rfl

/-- The word `[0, 2, 1]` is a permis for the $3$-vertex path $P_3$. -/
theorem isPermis_pathGraph_three_021 :
    IsPermis (SimpleGraph.pathGraph 3) [0, 2, 1] :=
  ⟨⟨by decide, fun v ↦ by fin_cases v <;> decide⟩, fixes_kernelNet_pathGraph_three_021⟩

/-- The $3$-vertex path $P_3$ has a permis. -/
theorem hasPermis_pathGraph_three : HasPermis (SimpleGraph.pathGraph 3) :=
  ⟨[0, 2, 1], isPermis_pathGraph_three_021⟩

/-- Equivariance of the kernel network under a graph isomorphism `e : G ≃g H`. -/
theorem Iso.kernelNet_comp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : W → Bool) (v : V) :
    kernelNet G (x ∘ e) v = kernelNet H x (e v) := by
  rw [Bool.eq_iff_iff, kernelNet_eq_true_iff, kernelNet_eq_true_iff]
  constructor
  · intro h w hadj
    simpa using h (e.symm w) (by simpa using e.map_adj_iff.mp (by simpa using hadj))
  · intro h u hadj
    exact h (e u) (e.map_adj_iff.mpr hadj)

/-- Equivariance of single-vertex kernel-network updates under a graph isomorphism `e : G ≃g H`. -/
theorem Iso.updateVertex_kernelNet_comp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (x : W → Bool) :
    updateVertex (kernelNet G) v (x ∘ e) = updateVertex (kernelNet H) (e v) x ∘ e := by
  funext u
  by_cases huv : u = v
  · subst huv
    simp [Iso.kernelNet_comp]
  · simp [updateVertex_of_ne, huv, e.injective.ne huv]

/-- Equivariance of sequential kernel-network updates along a word `w` under a graph isomorphism
`e : G ≃g H`. -/
theorem Iso.updateWord_kernelNet_comp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : List V) (x : W → Bool) :
    updateWord (kernelNet G) w (x ∘ e) = updateWord (kernelNet H) (w.map e) x ∘ e := by
  induction w generalizing x with
  | nil => rfl
  | cons v w ih =>
    rw [List.map_cons, updateWord_cons, updateWord_cons,
      Iso.updateVertex_kernelNet_comp, ih]

/-- A graph isomorphism `e : G ≃g H` preserves and reflects words fixing the kernel network. -/
theorem Iso.fixes_kernelNet_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : List V) :
    Fixes (kernelNet H) (w.map e) ↔ Fixes (kernelNet G) w := by
  simp only [fixes_iff]
  constructor
  · intro h x
    have hx : x = (x ∘ e.symm) ∘ e := by
      funext u
      simp
    rw [hx, Iso.updateWord_kernelNet_comp]
    funext u
    simp only [Function.comp_apply, Iso.kernelNet_comp]
    exact congrFun (h (x ∘ e.symm)) (e u)
  · intro h y
    funext w'
    obtain ⟨u, rfl⟩ := e.surjective w'
    have hcomp := congrFun (h (y ∘ e)) u
    rw [Iso.updateWord_kernelNet_comp, Iso.kernelNet_comp] at hcomp
    exact hcomp

/-- A bijection (in particular a graph isomorphism `e : G ≃g H`) preserves and reflects
permutation words. -/
theorem Iso.isPermutationWord_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : List V) :
    IsPermutationWord (w.map e) ↔ IsPermutationWord w := by
  simp only [isPermutationWord_iff, List.nodup_map_iff e.injective]
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h w' ↦ ?_⟩
  · simpa [e.injective.eq_iff] using h (e v)
  · obtain ⟨v, rfl⟩ := e.surjective w'
    exact List.mem_map_of_mem (h v)

/-- A graph isomorphism `e : G ≃g H` preserves and reflects permis words. -/
theorem Iso.isPermis_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : List V) :
    IsPermis H (w.map e) ↔ IsPermis G w :=
  and_congr (Iso.isPermutationWord_map_iff e w) (Iso.fixes_kernelNet_map_iff e w)

/-- The existence of a permis is invariant under graph isomorphism. -/
theorem Iso.hasPermis_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    HasPermis G ↔ HasPermis H := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.map e, (Iso.isPermis_map_iff e w).mpr hw⟩,
    fun ⟨w, hw⟩ ↦ ⟨w.map e.symm, (Iso.isPermis_map_iff e.symm w).mpr hw⟩⟩

end Papers.arxiv_2307_05216
