module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Linda Cook, Meike Hatzel,
   Claire Hilaire, Freddie Illingworth, Rose McCarty, "On tree decompositions whose trees are
   minors", arXiv:2302.12106, https://arxiv.org/abs/2302.12106, DOI:
   https://doi.org/10.1002/jgt.23083. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12106.SubtreeView
public import Papers.arxiv_2302_12106.MinorSpanning
public import Papers.arxiv_2302_12106.LongPath
public import Papers.arxiv_2302_12106.CompleteAryTree
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import PaperLib.Combinatorics.GraphMinor.TreeAttachment

/-!
# Spanning-Tree to Grounded-Spanning-Tree Reduction

Formalization of Section 3 of
`arXiv_20230223.tex`:

* **Definition 3.2**: `reductionHeight`, `reductionWidthRev`,
  `reductionWidth`, `AttachedTreesVertex`, `attachedTreesGraph`, `attachedTreesBaseEmb`,
  `attachedTreesBranchEmb`, `ReductionVertex`, `reductionGraph`, `connected_attachedTreesGraph`,
  and `treewidth_attachedTreesGraph`.
* **Claims 3.3.1–3.3.3**:
  `vertexSubtree_inter_left_nonempty_of_not_isLeaf`, `IsFreeVertex`, `ncard_setOf_isFreeVertex_le`,
  `verts_vertexSubtree_subset_of_not_isFreeVertex`, `exists_child_verts_vertexSubtree_subset`,
  and `verts_vertexSubtree_and_adj_of_not_grounded`.
* **Lemma 3.3 & Conjecture Equivalence**:
  `exists_grounded_spanning_tree_isTreeDecompositionOfWidthLe_of_attachedTreesGraph`,
  `groundedSpanningTreeDecompositionConjecture_of_spanningTreeDecompositionConjecture`, and
  `spanningTreeDecompositionConjecture_iff_groundedSpanningTreeDecompositionConjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12106

open SimpleGraph

/-! ### 1. Definition 3.2: Heights, Widths, and Attached-Trees Graph -/

section AttachedTreesConstruction

/-- Recursive tower of tree heights `h_0 = 2`, `h_{m+1} = (k + 2) ^ (2 * h_m) + 1`. -/
def reductionHeight (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | m + 1 => (k + 2) ^ (2 * reductionHeight k m) + 1

@[simp, grind =] theorem reductionHeight_zero (k : ℕ) : reductionHeight k 0 = 2 := rfl

@[simp, grind =] theorem reductionHeight_succ (k m : ℕ) :
    reductionHeight k (m + 1) = (k + 2) ^ (2 * reductionHeight k m) + 1 := rfl

/-- Definitional expansion of `reductionHeight`. -/
theorem reductionHeight_def (k : ℕ) :
    reductionHeight k = fun | 0 => 2 | m + 1 => (k + 2) ^ (2 * reductionHeight k m) + 1 := by
  ext m; cases m <;> rfl

/-- Every height `reductionHeight k m` is at least `2`. -/
theorem two_le_reductionHeight (k m : ℕ) : 2 ≤ reductionHeight k m := by
  cases m with
  | zero => exact le_rfl
  | succ m =>
    rw [reductionHeight_succ]
    have hpow : 1 ≤ (k + 2) ^ (2 * reductionHeight k m) := Nat.one_le_pow _ _ (by omega)
    omega

/-- One-step strict increase of `reductionHeight k`. -/
theorem reductionHeight_lt_succ (k m : ℕ) : reductionHeight k m < reductionHeight k (m + 1) := by
  rw [reductionHeight_succ]
  have hlt : 2 * reductionHeight k m < (k + 2) ^ (2 * reductionHeight k m) :=
    Nat.lt_pow_self (by omega : 1 < k + 2)
  have h2 := two_le_reductionHeight k m; omega

/-- `reductionHeight k` is strictly monotone. -/
theorem reductionHeight_strictMono (k : ℕ) : StrictMono (reductionHeight k) :=
  strictMono_nat_of_lt_succ (reductionHeight_lt_succ k)

/-- Strict monotonicity of `reductionHeight k` on `i < j`. -/
theorem reductionHeight_lt_of_lt {k i j : ℕ} (hij : i < j) :
    reductionHeight k i < reductionHeight k j := reductionHeight_strictMono k hij

/-- Monotonicity of `reductionHeight k` on `i ≤ j`. -/
theorem reductionHeight_le_of_le {k i j : ℕ} (hij : i ≤ j) :
    reductionHeight k i ≤ reductionHeight k j := (reductionHeight_strictMono k).monotone hij

/-- Reverse-indexed arities `w_{n - 1 - d}` defined by recursion on `d`. -/
def reductionWidthRev (k n : ℕ) : ℕ → ℕ
  | 0 => (k + 1) * n + 1
  | d + 1 =>
    (k + 1) * (n + ∑ r ∈ (Finset.range (d + 1)).attach,
      Fintype.card (CompleteAryTreeVertex (reductionWidthRev k n r.1)
        (reductionHeight k (n - 1 - r.1)))) + 1
termination_by d => d
decreasing_by have := Finset.mem_range.mp r.2; omega

@[simp, grind =]
theorem reductionWidthRev_zero (k n : ℕ) : reductionWidthRev k n 0 = (k + 1) * n + 1 := by
  rw [reductionWidthRev]

@[simp, grind =]
theorem reductionWidthRev_succ (k n d : ℕ) :
    reductionWidthRev k n (d + 1) =
      (k + 1) * (n + ∑ r ∈ Finset.range (d + 1),
        Fintype.card (CompleteAryTreeVertex (reductionWidthRev k n r)
          (reductionHeight k (n - 1 - r)))) + 1 := by
  rw [reductionWidthRev]; congr 2; congr 1
  exact Finset.sum_attach (Finset.range (d + 1)) fun r ↦
    Fintype.card (CompleteAryTreeVertex (reductionWidthRev k n r)
      (reductionHeight k (n - 1 - r)))

/-- Definitional expansion of `reductionWidthRev`. -/
theorem reductionWidthRev_def (k n : ℕ) :
    reductionWidthRev k n = fun
      | 0 => (k + 1) * n + 1
      | d + 1 =>
        (k + 1) * (n + ∑ r ∈ Finset.range (d + 1),
          Fintype.card (CompleteAryTreeVertex (reductionWidthRev k n r)
            (reductionHeight k (n - 1 - r)))) + 1 := by
  ext d; cases d with
  | zero => exact reductionWidthRev_zero k n | succ d => exact reductionWidthRev_succ k n d

/-- Forward-indexed arity `w_j := reductionWidthRev k n (n - 1 - j)` for vertex `j < n`. -/
def reductionWidth (k n j : ℕ) : ℕ := reductionWidthRev k n (n - 1 - j)

/-- Definitional expansion of `reductionWidth`. -/
theorem reductionWidth_def (k n j : ℕ) :
    reductionWidth k n j = reductionWidthRev k n (n - 1 - j) := rfl

/-- Every arity `reductionWidth k n j` is at least `(k + 1) * n + 1`. -/
theorem le_reductionWidth (k n j : ℕ) : (k + 1) * n + 1 ≤ reductionWidth k n j := by
  rw [reductionWidth_def]
  cases h : n - 1 - j with
  | zero => rw [reductionWidthRev_zero] | succ d => rw [reductionWidthRev_succ, Nat.mul_add]; omega

/-- Exact backward recurrence for `reductionWidth k n j` when `j < n`. -/
theorem reductionWidth_eq {k n j : ℕ} (hj : j < n) :
    reductionWidth k n j =
      (k + 1) * (n + ∑ i ∈ Finset.Ico (j + 1) n,
        Fintype.card (CompleteAryTreeVertex (reductionWidth k n i)
          (reductionHeight k i))) + 1 := by
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
  · have hsub : n - 1 - (n - 1) = 0 := Nat.sub_self _
    have hico : Finset.Ico (n - 1 + 1) n = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp only [reductionWidth_def, hsub, reductionWidthRev_zero, hico, Finset.sum_empty,
      Nat.add_zero]
  · set d := n - 1 - (j + 1)
    have hd_succ : n - 1 - j = d + 1 := by omega
    rw [reductionWidth_def, hd_succ, reductionWidthRev_succ]; congr 2; congr 1
    refine Finset.sum_bij (fun r _ ↦ n - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_range] at hr₁ hr₂; omega
    · intro i hi; rw [Finset.mem_Ico] at hi
      exact ⟨n - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr; rw [Finset.mem_range] at hr
      have hrw : reductionWidth k n (n - 1 - r) = reductionWidthRev k n r := by
        rw [reductionWidth_def]; congr 1; omega
      rw [hrw]

/-- Vertex type of `attachedTreesGraph G a w h`: disjoint union of `CompleteAryTreeVertex (w j)
(h j)` indexed by `j : Fin n`. -/
abbrev AttachedTreesVertex (n : ℕ) (w h : Fin n → ℕ) : Type :=
  Σ j : Fin n, CompleteAryTreeVertex (w j) (h j)

/-- The graph `\widetilde{G}` obtained from `G` (ordered by `a : Fin n ≃ V`) by attaching the
complete rooted `w j`-ary tree of height `h j` to each vertex `a j`. -/
def attachedTreesGraph {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V)
    (w h : Fin n → ℕ) : SimpleGraph (AttachedTreesVertex n w h) where
  Adj x y :=
    (∃ (j : Fin n) (u v : CompleteAryTreeVertex (w j) (h j)),
      x = ⟨j, u⟩ ∧ y = ⟨j, v⟩ ∧ (completeAryTree (w j) (h j)).Adj u v) ∨
    (x.2 = completeAryTreeRoot (w x.1) (h x.1) ∧
      y.2 = completeAryTreeRoot (w y.1) (h y.1) ∧ G.Adj (a x.1) (a y.1))
  symm := ⟨by
    rintro x y (⟨j, u, v, hx, hy, hadj⟩ | ⟨hx, hy, hadj⟩)
    · exact Or.inl ⟨j, v, u, hy, hx, hadj.symm⟩
    · exact Or.inr ⟨hy, hx, hadj.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨j, u, v, hx, hy, hadj⟩ | ⟨_, _, hadj⟩)
    · have huv : u = v := eq_of_heq (Sigma.mk.inj_iff.mp (hx.symm.trans hy)).2
      exact (completeAryTree (w j) (h j)).loopless.irrefl u (huv ▸ hadj)
    · exact G.loopless.irrefl (a x.1) hadj⟩

/-- Definitional expansion of `attachedTreesGraph`. -/
theorem attachedTreesGraph_def {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V)
    (w h : Fin n → ℕ) :
    (attachedTreesGraph G a w h).Adj = fun x y ↦
      (∃ (j : Fin n) (u v : CompleteAryTreeVertex (w j) (h j)),
        x = ⟨j, u⟩ ∧ y = ⟨j, v⟩ ∧ (completeAryTree (w j) (h j)).Adj u v) ∨
      (x.2 = completeAryTreeRoot (w x.1) (h x.1) ∧
        y.2 = completeAryTreeRoot (w y.1) (h y.1) ∧ G.Adj (a x.1) (a y.1)) := rfl

@[simp, grind =]
theorem attachedTreesGraph_adj {V : Type*} {n : ℕ} {G : SimpleGraph V} {a : Fin n ≃ V}
    {w h : Fin n → ℕ} {x y : AttachedTreesVertex n w h} :
    (attachedTreesGraph G a w h).Adj x y ↔
      (∃ (j : Fin n) (u v : CompleteAryTreeVertex (w j) (h j)),
        x = ⟨j, u⟩ ∧ y = ⟨j, v⟩ ∧ (completeAryTree (w j) (h j)).Adj u v) ∨
      (x.2 = completeAryTreeRoot (w x.1) (h x.1) ∧
        y.2 = completeAryTreeRoot (w y.1) (h y.1) ∧ G.Adj (a x.1) (a y.1)) := Iff.rfl

/-- Canonical graph embedding of `G` into `attachedTreesGraph G a w h` sending `v` to the root of
the tree attached at `a.symm v`. -/
def attachedTreesBaseEmb {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V)
    (w h : Fin n → ℕ) : G ↪g attachedTreesGraph G a w h where
  toFun := fun v ↦ ⟨a.symm v, completeAryTreeRoot (w (a.symm v)) (h (a.symm v))⟩
  inj' := fun _ _ heq ↦ a.symm.injective (Sigma.mk.inj_iff.mp heq).1
  map_rel_iff' := by
    intro u v
    change (attachedTreesGraph G a w h).Adj
        ⟨a.symm u, completeAryTreeRoot (w (a.symm u)) (h (a.symm u))⟩
        ⟨a.symm v, completeAryTreeRoot (w (a.symm v)) (h (a.symm v))⟩ ↔ G.Adj u v
    simp only [attachedTreesGraph_adj, Equiv.apply_symm_apply, true_and]
    refine ⟨?_, fun hadj ↦ Or.inr hadj⟩
    rintro (⟨j, u', v', hu, hv, hadj⟩ | hadj)
    · have hj1 : a.symm u = j := (Sigma.mk.inj_iff.mp hu).1
      have huv : u = v := a.symm.injective (hj1.trans (Sigma.mk.inj_iff.mp hv).1.symm)
      subst huv hj1
      have hu' : completeAryTreeRoot (w (a.symm u)) (h (a.symm u)) = u' :=
        eq_of_heq (Sigma.mk.inj_iff.mp hu).2
      have hv' : completeAryTreeRoot (w (a.symm u)) (h (a.symm u)) = v' :=
        eq_of_heq (Sigma.mk.inj_iff.mp hv).2
      subst hu' hv'
      exact ((completeAryTree (w (a.symm u)) (h (a.symm u))).loopless.irrefl _ hadj).elim
    · exact hadj

@[simp, grind =]
theorem attachedTreesBaseEmb_apply {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V)
    (w h : Fin n → ℕ) (v : V) :
    attachedTreesBaseEmb G a w h v =
      ⟨a.symm v, completeAryTreeRoot (w (a.symm v)) (h (a.symm v))⟩ := rfl

theorem attachedTreesBaseEmb_apply_eq {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V)
    (w h : Fin n → ℕ) (j : Fin n) :
    attachedTreesBaseEmb G a w h (a j) = ⟨j, completeAryTreeRoot (w j) (h j)⟩ := by
  simp only [attachedTreesBaseEmb_apply]
  generalize hj : a.symm (a j) = j'
  have hj' : j' = j := hj ▸ a.symm_apply_apply j
  subst hj'; rfl

private lemma attachedTreesBaseEmb_eq_root_of_symm_eq {V : Type*} {n : ℕ} (G : SimpleGraph V)
    (a : Fin n ≃ V) (w h : Fin n → ℕ) {v : V} {j : Fin n} (hv : a.symm v = j) :
    attachedTreesBaseEmb G a w h v = ⟨j, completeAryTreeRoot (w j) (h j)⟩ := by
  have hv' : v = a j := a.symm_apply_eq.mp hv
  subst hv'; exact attachedTreesBaseEmb_apply_eq G a w h j

/-- Canonical graph embedding of the `j`-th branch tree `completeAryTree (w j) (h j)` into
`attachedTreesGraph G a w h`. -/
def attachedTreesBranchEmb {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V)
    (w h : Fin n → ℕ) (j : Fin n) :
    completeAryTree (w j) (h j) ↪g attachedTreesGraph G a w h where
  toFun u := ⟨j, u⟩
  inj' _ _ heq := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  map_rel_iff' := by
    intro u v; simp only [attachedTreesGraph_adj]
    refine ⟨?_, fun hadj ↦ Or.inl ⟨j, u, v, rfl, rfl, hadj⟩⟩
    rintro (⟨j', u', v', hu, hv, hadj⟩ | ⟨_, _, hadjG⟩)
    · have hj : j = j' := (Sigma.mk.inj_iff.mp hu).1
      subst hj
      have hu' : u = u' := eq_of_heq (Sigma.mk.inj_iff.mp hu).2
      have hv' : v = v' := eq_of_heq (Sigma.mk.inj_iff.mp hv).2
      rwa [hu', hv']
    · exact (G.loopless.irrefl (a j) hadjG).elim

@[simp, grind =]
theorem attachedTreesBranchEmb_apply {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V)
    (w h : Fin n → ℕ) (j : Fin n) (u : CompleteAryTreeVertex (w j) (h j)) :
    attachedTreesBranchEmb G a w h j u = ⟨j, u⟩ := rfl

/-- Canonical vertex type for the reduction construction with `n` vertices and parameter `k`. -/
abbrev ReductionVertex (k n : ℕ) : Type :=
  AttachedTreesVertex n (fun j : Fin n ↦ reductionWidth k n j) (fun j : Fin n ↦ reductionHeight k j)

/-- Canonical attached-trees graph `\widetilde{G}` for `G`, ordering `a : Fin n ≃ V`, and `k`. -/
def reductionGraph {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V) (k : ℕ) :
    SimpleGraph (ReductionVertex k n) :=
  attachedTreesGraph G a (fun j : Fin n ↦ reductionWidth k n j)
    (fun j : Fin n ↦ reductionHeight k j)

/-- Definitional expansion of `reductionGraph`. -/
theorem reductionGraph_def {V : Type*} {n : ℕ} (G : SimpleGraph V) (a : Fin n ≃ V) (k : ℕ) :
    reductionGraph G a k =
      attachedTreesGraph G a (fun j : Fin n ↦ reductionWidth k n j)
        (fun j : Fin n ↦ reductionHeight k j) := rfl

private lemma eq_roots_of_adj_of_fst_ne {V : Type*} {n : ℕ} {G : SimpleGraph V} {a : Fin n ≃ V}
    {w h : Fin n → ℕ} {x y : AttachedTreesVertex n w h}
    (hadj : (attachedTreesGraph G a w h).Adj x y) (hne : x.1 ≠ y.1) :
    x.2 = completeAryTreeRoot (w x.1) (h x.1) ∧
      y.2 = completeAryTreeRoot (w y.1) (h y.1) ∧ G.Adj (a x.1) (a y.1) := by
  rcases attachedTreesGraph_adj.mp hadj with ⟨j, u, v, rfl, rfl, _⟩ | hroots
  · exact (hne rfl).elim
  · exact hroots

private lemma adj_completeAryTree_of_adj_of_fst_eq {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {w h : Fin n → ℕ} {j : Fin n}
    {u v : CompleteAryTreeVertex (w j) (h j)}
    (hadj : (attachedTreesGraph G a w h).Adj ⟨j, u⟩ ⟨j, v⟩) :
    (completeAryTree (w j) (h j)).Adj u v :=
  (attachedTreesBranchEmb G a w h j).map_rel_iff.mp hadj

/-- `attachedTreesGraph G a w h` is connected whenever `G` is connected. -/
theorem connected_attachedTreesGraph {V : Type*} {n : ℕ} {G : SimpleGraph V} (hG : G.Connected)
    (a : Fin n ≃ V) (w h : Fin n → ℕ) : (attachedTreesGraph G a w h).Connected := by
  have to_root : ∀ x : AttachedTreesVertex n w h,
      (attachedTreesGraph G a w h).Reachable ⟨x.1, completeAryTreeRoot (w x.1) (h x.1)⟩ x := by
    rintro ⟨j, u⟩
    exact ((isTree_completeAryTree (w j) (h j)).connected _ u).map
      (attachedTreesBranchEmb G a w h j).toHom
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ?_⟩
  · have hbase : (attachedTreesGraph G a w h).Reachable
        (attachedTreesBaseEmb G a w h (a x.1)) (attachedTreesBaseEmb G a w h (a y.1)) :=
      (hG (a x.1) (a y.1)).map (attachedTreesBaseEmb G a w h).toHom
    rw [attachedTreesBaseEmb_apply_eq, attachedTreesBaseEmb_apply_eq] at hbase
    exact (to_root x).symm.trans (hbase.trans (to_root y))
  · obtain ⟨v₀⟩ := hG.nonempty; exact ⟨attachedTreesBaseEmb G a w h v₀⟩

private def attachLeafOption {I : Type*} (T : SimpleGraph I) (t₀ : I) :
    SimpleGraph (Option I) where
  Adj | some x, some y => T.Adj x y | some x, none => x = t₀
      | none, some y => y = t₀ | none, none => False
  symm := ⟨fun a b ↦ by cases a <;> cases b <;> simp [adj_comm]⟩
  loopless := ⟨fun a ↦ by cases a <;> simp⟩

private lemma isTree_attachLeafOption {I : Type*} {T : SimpleGraph I} (hT : T.IsTree) (t₀ : I) :
    (attachLeafOption T t₀).IsTree := by
  classical
  refine ⟨?_, ?_⟩
  · have to_t₀ : ∀ a : Option I, (attachLeafOption T t₀).Reachable (some t₀) a
      | none => Adj.reachable (rfl : (attachLeafOption T t₀).Adj (some t₀) none)
      | some x => let ⟨p⟩ := hT.connected t₀ x; ⟨p.map { toFun := some, map_rel' := id }⟩
    exact (connected_iff _).mpr ⟨fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b), ⟨none⟩⟩
  · intro a c hc
    by_cases hnone : none ∈ c.support
    · have hc' := hc.rotate hnone
      let cr := c.rotate none hnone
      have hadj1 := cr.adj_snd hc'.not_nil
      have hadj2 := cr.adj_penultimate hc'.not_nil
      have hsnd : cr.snd = some t₀ := by
        rcases hs : cr.snd with _ | y <;> rw [hs] at hadj1
        exacts [hadj1.elim, congrArg some hadj1]
      have hpen : cr.penultimate = some t₀ := by
        rcases hp : cr.penultimate with _ | x <;> rw [hp] at hadj2
        exacts [hadj2.elim, congrArg some hadj2]
      exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    · let S : Set (Option I) := {z | z.isSome}
      have hsub : ∀ z ∈ c.support, z ∈ S := fun z hz ↦ by
        cases z with | none => exact (hnone hz).elim | some _ => rfl
      let cS := c.induce S hsub
      have hcS : cS.IsCycle := Walk.IsCycle.of_map ((Walk.map_induce c hsub).symm ▸ hc)
      let f : (attachLeafOption T t₀).induce S →g T :=
        { toFun := fun z ↦ z.1.get z.2
          map_rel' := fun {z₁ z₂} hadj ↦ by
            rcases z₁ with ⟨_ | _, h₁⟩ <;> rcases z₂ with ⟨_ | _, h₂⟩ <;>
              cases h₁ <;> cases h₂; exact hadj }
      have hfinj : Function.Injective f := fun ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ heq ↦ by
        cases a₁ <;> cases a₂ <;> cases h₁ <;> cases h₂; exact Subtype.ext (congrArg some heq)
      exact hT.isAcyclic (cS.map f) (hcS.map hfinj)

private lemma hasTreewidthLe_of_pendant {U : Type*} [Finite U] {H : SimpleGraph U} {u v : U}
    (huv : u ≠ v) (hnei : H.neighborSet v = {u}) {m : ℕ} (hm : 1 ≤ m)
    (hH : (H.induce {x | x ≠ v}).HasTreewidthLe m) : H.HasTreewidthLe m := by
  classical
  obtain ⟨k₀, T', X', hTD', hbags'⟩ := hH
  let S : Set U := {x | x ≠ v}
  obtain ⟨t₀, ht₀⟩ := hTD'.exists_mem_of_vertex (⟨u, huv⟩ : S)
  let T : SimpleGraph (Option (Fin k₀)) := attachLeafOption T' t₀
  let X : Option (Fin k₀) → Set U := fun | some t => Subtype.val '' X' t | none => {u, v}
  apply HasTreewidthLe.of_finite (T := T) (X := X)
  refine ⟨⟨isTree_attachLeafOption hTD'.isTree t₀, ?_, ?_, ?_⟩, ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxv : x = v
    · exact ⟨none, by simp [X, hxv]⟩
    · obtain ⟨t, ht⟩ := hTD'.exists_mem_of_vertex (⟨x, hxv⟩ : S)
      exact ⟨some t, ⟨x, hxv⟩, ht, rfl⟩
  · intro x y hadj
    by_cases hxv : x = v
    · subst hxv
      have hyu : y = u := Set.mem_singleton_iff.mp (hnei ▸ (hadj : y ∈ H.neighborSet x))
      exact ⟨none, by simp [X], by simp [X, hyu]⟩
    · by_cases hyv : y = v
      · subst hyv
        have hxu : x = u := Set.mem_singleton_iff.mp (hnei ▸ (hadj.symm : x ∈ H.neighborSet y))
        exact ⟨none, by simp [X, hxu], by simp [X]⟩
      · obtain ⟨t, htx, hty⟩ := hTD'.exists_bag_of_adj (u := ⟨x, hxv⟩) (v := ⟨y, hyv⟩) hadj
        exact ⟨some t, ⟨⟨x, hxv⟩, htx, rfl⟩, ⟨⟨y, hyv⟩, hty, rfl⟩⟩
  · intro x
    by_cases hxv : x = v
    · subst hxv
      have hset : {o : Option (Fin k₀) | x ∈ X o} = {none} := by
        ext (_ | t)
        · simp [X]
        · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, reduceCtorEq, iff_false, X,
            Set.mem_image, not_exists, not_and]
          exact fun y _ hyx ↦ y.2 hyx
      rw [hset]; exact Preconnected.of_subsingleton
    · have hmem_some (t : Fin k₀) : x ∈ X (some t) ↔ (⟨x, hxv⟩ : S) ∈ X' t := by
        simp only [X, Set.mem_image]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
            have heq : y = ⟨x, hxv⟩ := Subtype.ext hyx; exact heq ▸ hy,
          fun h ↦ ⟨⟨x, hxv⟩, h, rfl⟩⟩
      let liftReach {t₁ t₂ : Fin k₀} {hx₁ : x ∈ X (some t₁)} {hx₂ : x ∈ X (some t₂)} :
          (T.induce {o | x ∈ X o}).Reachable ⟨some t₁, hx₁⟩ ⟨some t₂, hx₂⟩ := by
        obtain ⟨p⟩ := hTD'.preconnected_fiber ⟨x, hxv⟩
          ⟨t₁, (hmem_some t₁).mp hx₁⟩ ⟨t₂, (hmem_some t₂).mp hx₂⟩
        let φ : T'.induce {t | (⟨x, hxv⟩ : S) ∈ X' t} →g T.induce {o | x ∈ X o} :=
          { toFun := fun z ↦ ⟨some z.1, (hmem_some z.1).mpr z.2⟩, map_rel' := fun h ↦ h }
        exact ⟨p.map φ⟩
      by_cases hxu : x = u
      · subst hxu
        have ht₀_mem : x ∈ X (some t₀) := (hmem_some t₀).mpr ht₀
        have hadj_leaf : (T.induce {o | x ∈ X o}).Adj ⟨some t₀, ht₀_mem⟩ ⟨none, by simp [X]⟩ := rfl
        have to_t₀ : ∀ o : {o | x ∈ X o},
            (T.induce {o | x ∈ X o}).Reachable ⟨some t₀, ht₀_mem⟩ o := by
          rintro ⟨_ | _, _⟩; exacts [hadj_leaf.reachable, liftReach]
        exact fun a b ↦ (to_t₀ a).symm.trans (to_t₀ b)
      · have hnone_not : x ∉ X none := by simp [X, hxu, hxv]
        rintro ⟨_ | _, ho₁⟩ ⟨_ | _, ho₂⟩
        exacts [(hnone_not ho₁).elim, (hnone_not ho₁).elim, (hnone_not ho₂).elim, liftReach]
  · rintro (_ | t)
    · refine ⟨Set.toFinite _, ?_⟩
      change ({u, v} : Set U).ncard ≤ m + 1
      have hle := Set.ncard_insert_le u ({v} : Set U); rw [Set.ncard_singleton] at hle; omega
    · refine ⟨Set.toFinite _, ?_⟩
      change (Subtype.val '' X' t).ncard ≤ m + 1
      rw [Set.ncard_image_of_injective _ Subtype.coe_injective]; exact (hbags' t).2

private def PrefixClosedBranchSet {n : ℕ} {w h : Fin n → ℕ}
    (S : Set (AttachedTreesVertex n w h)) : Prop :=
  (∀ j : Fin n, ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∈ S) ∧
    ∀ (j : Fin n) (c : Fin (w j)) (xs : List (Fin (w j))) (hl : (c :: xs).length ≤ h j),
      (⟨j, ⟨c :: xs, hl⟩⟩ : AttachedTreesVertex n w h) ∈ S →
        (⟨j, ⟨xs, Nat.le_of_succ_le hl⟩⟩ : AttachedTreesVertex n w h) ∈ S

private lemma hasTreewidthLe_induce_prefixClosed {V : Type*} [Finite V] {n : ℕ}
    {G : SimpleGraph V} {a : Fin n ≃ V} {w h : Fin n → ℕ} :
    ∀ k : ℕ, ∀ (S : Set (AttachedTreesVertex n w h)),
      PrefixClosedBranchSet S →
      Nat.card { z : S // z.1.2 ≠ completeAryTreeRoot (w z.1.1) (h z.1.1) } = k →
      ((attachedTreesGraph G a w h).induce S).HasTreewidthLe (max G.treewidth 1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS hk0
    let _ : Fintype S := Fintype.ofFinite S
    have hroots : ∀ z : S, z.1.2 = completeAryTreeRoot (w z.1.1) (h z.1.1) := by
      intro z; by_contra hne
      have hpos : 0 < Nat.card { z : S // z.1.2 ≠ completeAryTreeRoot (w z.1.1) (h z.1.1) } :=
        Nat.card_pos_iff.mpr ⟨⟨⟨z, hne⟩⟩, inferInstance⟩
      omega
    let φ : G ≃g (attachedTreesGraph G a w h).induce S :=
      { toFun := fun v ↦ ⟨attachedTreesBaseEmb G a w h v, hS.1 (a.symm v)⟩
        invFun := fun z ↦ a z.1.1, left_inv := fun v ↦ a.apply_symm_apply v
        right_inv := fun z ↦ by
          rcases z with ⟨⟨j, u⟩, hzS⟩
          have hz_eq : u = completeAryTreeRoot (w j) (h j) := hroots ⟨⟨j, u⟩, hzS⟩
          subst hz_eq; exact Subtype.ext (attachedTreesBaseEmb_apply_eq G a w h j)
        map_rel_iff' := fun {u v} ↦ (attachedTreesBaseEmb G a w h).map_rel_iff }
    exact (φ.hasTreewidthLe_iff).mp (G.hasTreewidthLe_treewidth.mono (Nat.le_max_left _ _))
  | succ k ih =>
    intro S hS hk_succ
    let _ : Fintype S := Fintype.ofFinite S
    let NonRoots := { z : S // z.1.2 ≠ completeAryTreeRoot (w z.1.1) (h z.1.1) }
    rw [Nat.card_eq_fintype_card] at hk_succ
    change Fintype.card NonRoots = k + 1 at hk_succ
    have hpos : 0 < Fintype.card NonRoots := by omega
    have hne_nr : Nonempty NonRoots := Fintype.card_pos_iff.mp hpos
    obtain ⟨z₀, -, hz₀_max⟩ := Finset.univ.exists_max_image
      (fun z : NonRoots ↦ z.1.1.2.1.length) ⟨hne_nr.some, Finset.mem_univ _⟩
    have hv_ne : z₀.1.1.2 ≠ completeAryTreeRoot (w z₀.1.1.1) (h z₀.1.1.1) := z₀.2
    rcases hv_eq : z₀.1 with ⟨⟨j, ⟨_ | ⟨c, xs⟩, hl⟩⟩, hvS⟩
    · rw [hv_eq] at hv_ne; exact (hv_ne rfl).elim
    · let u_tree : CompleteAryTreeVertex (w j) (h j) := ⟨xs, Nat.le_of_succ_le hl⟩
      let v_tree : CompleteAryTreeVertex (w j) (h j) := ⟨c :: xs, hl⟩
      let v' : S := ⟨⟨j, v_tree⟩, hvS⟩
      have hv_eq' : z₀.1 = v' := hv_eq
      let u : S := ⟨⟨j, u_tree⟩, hS.2 j c xs hl hvS⟩
      have huv : u ≠ v' := fun heq ↦ by
        have hlen := congrArg (fun x : S ↦ x.1.2.1.length) heq
        simp only [u, v', u_tree, v_tree, List.length_cons] at hlen; omega
      have hnei : ((attachedTreesGraph G a w h).induce S).neighborSet v' = {u} := by
        ext y; simp only [mem_neighborSet, comap_adj, Set.mem_singleton_iff]
        refine ⟨fun hadj ↦ ?_, fun hy ↦ ?_⟩
        · by_cases hyj : y.1.1 = j
          · rcases y with ⟨⟨j', y_tree⟩, hyS⟩; dsimp only at hyj; obtain ⟨rfl⟩ := hyj
            rcases completeAryTree_adj.mp (adj_completeAryTree_of_adj_of_fst_eq hadj) with
              ⟨c', hy_eq⟩ | ⟨c', hv_eq_cons⟩
            · by_cases hy_root : y_tree = completeAryTreeRoot (w j) (h j)
              · have hlen := congrArg List.length hy_eq
                rw [hy_root, val_completeAryTreeRoot] at hlen; simp [v_tree] at hlen
              · have hle_max := hz₀_max ⟨⟨⟨j, y_tree⟩, hyS⟩, hy_root⟩ (Finset.mem_univ _)
                have hlen := congrArg List.length hy_eq; rw [hv_eq'] at hle_max
                simp only [v', v_tree, List.length_cons] at hle_max hlen; omega
            · exact Subtype.ext (Sigma.ext rfl
                (heq_of_eq (Subtype.ext (List.cons.inj hv_eq_cons).2.symm)))
          · have hroots := eq_roots_of_adj_of_fst_ne hadj (Ne.symm hyj)
            rw [hv_eq'] at hv_ne; exact (hv_ne hroots.1).elim
        · subst hy; exact (attachedTreesBranchEmb G a w h j).map_rel_iff.mpr
            (completeAryTree_adj.mpr (Or.inr ⟨c, rfl⟩))
      let S' : Set (AttachedTreesVertex n w h) := S \ {v'.1}
      have hS' : PrefixClosedBranchSet S' := by
        refine ⟨fun j' ↦ ⟨hS.1 j', fun heq ↦ ?_⟩, ?_⟩
        · rw [hv_eq'] at hv_ne; exact hv_ne (by rw [← heq])
        · intro j' c' xs' hl' ⟨hmem, _⟩
          refine ⟨hS.2 j' c' xs' hl' hmem, fun heq ↦ ?_⟩
          have hlen := congrArg (fun x : AttachedTreesVertex n w h ↦ x.2.1.length) heq
          simp only [v', v_tree, List.length_cons] at hlen
          have hne_root : (⟨j', ⟨c' :: xs', hl'⟩⟩ : AttachedTreesVertex n w h).2 ≠
              completeAryTreeRoot (w j') (h j') := fun hroot ↦ by
            have := congrArg Subtype.val hroot; simp at this
          have hle_max := hz₀_max ⟨⟨⟨j', ⟨c' :: xs', hl'⟩⟩, hmem⟩, hne_root⟩ (Finset.mem_univ _)
          rw [hv_eq'] at hle_max; simp only [v', v_tree, List.length_cons] at hle_max; omega
      let eSub : ((attachedTreesGraph G a w h).induce S).induce {x : S | x ≠ v'} ≃g
          (attachedTreesGraph G a w h).induce S' :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun hxv ↦ x.2 (Subtype.ext hxv)⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, fun hxv ↦ x.2.2 (congrArg Subtype.val hxv)⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
      let eNR : { z : S' // z.1.2 ≠ completeAryTreeRoot (w z.1.1) (h z.1.1) } ≃
          { z : NonRoots // z ≠ z₀ } :=
        { toFun := fun z ↦ ⟨⟨⟨z.1.1, z.1.2.1⟩, z.2⟩, fun hzz ↦ z.1.2.2 (by
            have heq1 : (⟨z.1.1, z.1.2.1⟩ : S) = z₀.1 := congrArg Subtype.val hzz
            rw [hv_eq'] at heq1; exact congrArg Subtype.val heq1)⟩
          invFun := fun z ↦ ⟨⟨z.1.1.1, z.1.1.2, fun hzv ↦ z.2 (Subtype.ext
            ((Subtype.ext (Set.mem_singleton_iff.mp hzv)).trans hv_eq'.symm))⟩, z.1.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hcard_opt : Fintype.card { z : NonRoots // z ≠ z₀ } + 1 = Fintype.card NonRoots := by
        rw [← Fintype.card_option]; exact Fintype.card_congr (Equiv.optionSubtypeNe z₀)
      have hk' : Nat.card { z : S' // z.1.2 ≠ completeAryTreeRoot (w z.1.1) (h z.1.1) } = k := by
        rw [Nat.card_eq_fintype_card, Fintype.card_congr eNR]; omega
      exact hasTreewidthLe_of_pendant huv hnei (Nat.le_max_right _ _)
        ((eSub.hasTreewidthLe_iff).mpr (ih S' hS' hk'))

/-- Treewidth formula for `attachedTreesGraph G a w h`: when at least one branch tree has
positive arity and positive height, `(attachedTreesGraph G a w h).treewidth = max G.treewidth 1`. -/
theorem treewidth_attachedTreesGraph {V : Type*} [Finite V] {n : ℕ} (G : SimpleGraph V)
    (a : Fin n ≃ V) (w h : Fin n → ℕ) (hbranch : ∃ j : Fin n, 0 < w j ∧ 1 ≤ h j) :
    (attachedTreesGraph G a w h).treewidth = max G.treewidth 1 := by
  classical
  have hle : (attachedTreesGraph G a w h).treewidth ≤ max G.treewidth 1 := by
    rw [treewidth_le_iff]
    let eUniv : attachedTreesGraph G a w h ≃g (attachedTreesGraph G a w h).induce Set.univ :=
      { toFun := fun x ↦ ⟨x, trivial⟩, invFun := Subtype.val
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    have hS : PrefixClosedBranchSet (Set.univ : Set (AttachedTreesVertex n w h)) :=
      ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩
    exact (eUniv.hasTreewidthLe_iff).mpr
      (hasTreewidthLe_induce_prefixClosed (G := G) (a := a) (w := w) (h := h) _ Set.univ hS rfl)
  have hge1 : G.treewidth ≤ (attachedTreesGraph G a w h).treewidth :=
    (IsMinor.of_injective_of_adj (attachedTreesBaseEmb G a w h).injective
      (fun _ _ hadj ↦ (attachedTreesBaseEmb G a w h).map_rel_iff.mpr hadj)).treewidth_le
  have hge2 : 1 ≤ (attachedTreesGraph G a w h).treewidth := by
    obtain ⟨j₀, hw₀, hh₀⟩ := hbranch
    by_contra! hlt
    have hbot := treewidth_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hlt))
    have hadj : (attachedTreesGraph G a w h).Adj
        ⟨j₀, completeAryTreeRoot (w j₀) (h j₀)⟩ ⟨j₀, completeAryTreeChild hh₀ ⟨0, hw₀⟩⟩ :=
      (attachedTreesBranchEmb G a w h j₀).map_rel_iff.mpr
        (isChild_completeAryTreeChild hh₀ ⟨0, hw₀⟩).adj
    rw [hbot] at hadj; exact hadj
  omega

end AttachedTreesConstruction

/-! ### 2. Lemma 3.3 and Internal Subtree Claims -/

section ReductionLemma

private lemma ncard_biUnion_le {α β : Type*} (s : Finset α) (f : α → Set β)
    (hf : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s ha ih =>
    have hunion : (⋃ x ∈ Finset.cons a s ha, f x) = f a ∪ ⋃ x ∈ s, f x := by ext y; simp
    rw [hunion, Finset.sum_cons]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (ih fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)) _)

/-- **Claim 3.3.1**: in any width-`≤ k` tree decomposition `(T, B)` of
`reductionGraph G a k`, for every `j : Fin n` and every non-leaf vertex `v` of
`completeAryTree (reductionWidth k n j) (reductionHeight k j)`, `vertexSubtree T B ⟨j, v⟩` meets
`{ z | z.1 ≤ j ∧ z.2 ≠ root }`. -/
theorem vertexSubtree_inter_left_nonempty_of_not_isLeaf {V : Type*} {k n : ℕ}
    {G : SimpleGraph V} {a : Fin n ≃ V} {T : SimpleGraph (ReductionVertex k n)}
    {B : ReductionVertex k n → Set (ReductionVertex k n)}
    (hTD : (reductionGraph G a k).IsTreeDecompositionOfWidthLe T B k)
    (j : Fin n) {v : CompleteAryTreeVertex (reductionWidth k n j) (reductionHeight k j)}
    (hv : ¬ (isTree_completeAryTree (reductionWidth k n j) (reductionHeight k j)).IsLeaf
      (completeAryTreeRoot (reductionWidth k n j) (reductionHeight k j)) v) :
    ((vertexSubtree T B ⟨j, v⟩).verts ∩
      { z : ReductionVertex k n | z.1 ≤ j ∧ z.2 ≠ completeAryTreeRoot _ _ }).Nonempty := by
  classical
  let w : Fin n → ℕ := fun j ↦ reductionWidth k n j
  let h : Fin n → ℕ := fun j ↦ reductionHeight k j
  let u₀ : ReductionVertex k n := ⟨j, v⟩
  let N : Set (ReductionVertex k n) := (reductionGraph G a k).neighborSet u₀
  have hw_le_N : w j ≤ N.ncard := by
    let emb := attachedTreesBranchEmb G a w h j
    have himg : emb '' ((completeAryTree (w j) (h j)).neighborSet v) ⊆ N := by
      rintro _ ⟨y, hy, rfl⟩; exact emb.map_rel_iff.mpr hy
    calc w j ≤ ((completeAryTree (w j) (h j)).neighborSet v).ncard :=
          le_ncard_neighborSet_completeAryTree_of_not_isLeaf hv
      _ = (emb '' ((completeAryTree (w j) (h j)).neighborSet v)).ncard :=
          (Set.ncard_image_of_injective _ emb.injective).symm
      _ ≤ N.ncard := Set.ncard_le_ncard himg (Set.toFinite N)
  let Sv : Set (ReductionVertex k n) := (vertexSubtree T B u₀).verts
  have hN_sub : N ⊆ ⋃ x ∈ Sv, B x := fun y hy ↦ by
    obtain ⟨x, hxu, hxy⟩ := hTD.1.exists_bag_of_adj hy; exact Set.mem_iUnion₂.mpr ⟨x, hxu, hxy⟩
  have hSv_fin : Sv.Finite := Set.toFinite Sv
  have hN_le_Sv : N.ncard ≤ (k + 1) * Sv.ncard := by
    have h1 : N.ncard ≤ (⋃ x ∈ hSv_fin.toFinset, B x).ncard := by
      have heq : (⋃ x ∈ hSv_fin.toFinset, B x) = ⋃ x ∈ Sv, B x := by
        ext y; simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      rw [heq]; exact Set.ncard_le_ncard hN_sub (Set.toFinite _)
    have h3 : ∑ x ∈ hSv_fin.toFinset, (B x).ncard ≤ ∑ _x ∈ hSv_fin.toFinset, (k + 1) :=
      Finset.sum_le_sum fun x _ ↦ (hTD.2 x).2
    rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, hSv_fin.coe_toFinset, mul_comm] at h3
    exact h1.trans ((ncard_biUnion_le hSv_fin.toFinset B fun x _ ↦ (hTD.2 x).1).trans h3)
  by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
  let Roots : Set (ReductionVertex k n) :=
    Set.range fun i : Fin n ↦ (⟨i, completeAryTreeRoot (w i) (h i)⟩ : ReductionVertex k n)
  let Right : Set (ReductionVertex k n) := { z : ReductionVertex k n | j < z.1 }
  have hSv_sub : Sv ⊆ Roots ∪ Right := by
    intro z hz
    by_cases hzr : z.2 = completeAryTreeRoot (w z.1) (h z.1)
    · exact Or.inl ⟨z.1, Sigma.ext rfl (heq_of_eq hzr.symm)⟩
    · refine Or.inr ?_; change j < z.1; by_contra hle
      have hmem : z ∈ Sv ∩ { z : ReductionVertex k n | z.1 ≤ j ∧ z.2 ≠ completeAryTreeRoot _ _ } :=
        ⟨hz, not_lt.mp hle, hzr⟩
      rw [hempty] at hmem; exact hmem
  have hRoots_le : Roots.ncard ≤ n := by
    dsimp only [Roots]; rw [← Set.image_univ]
    exact (Set.ncard_image_le).trans (by rw [Set.ncard_univ, Nat.card_fin])
  have hRight_le : Right.ncard ≤ ∑ i ∈ Finset.Ico (j.1 + 1) n,
      Fintype.card (CompleteAryTreeVertex (reductionWidth k n i) (reductionHeight k i)) := by
    let sFilter : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ j.1 < i.1)
    let SigmaRight := Σ i : sFilter, CompleteAryTreeVertex (w i.1) (h i.1)
    let f : SigmaRight → ReductionVertex k n := fun p ↦ ⟨p.1.1, p.2⟩
    have hsubR : Right ⊆ Set.range f := fun z hz ↦
      ⟨⟨⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩, z.2⟩, rfl⟩
    have hsum_eq : ∑ i ∈ sFilter, Fintype.card (CompleteAryTreeVertex (w i) (h i)) =
        ∑ i ∈ Finset.Ico (j.1 + 1) n,
          Fintype.card (CompleteAryTreeVertex (reductionWidth k n i) (reductionHeight k i)) := by
      refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_Ico]; exact ⟨hi.2, i.isLt⟩
      · intro _ _ _ _ heq; exact Fin.ext heq
      · intro i hi; rw [Finset.mem_Ico] at hi
        exact ⟨⟨i, hi.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.1⟩, rfl⟩
      · intro _ _; rfl
    calc Right.ncard ≤ (Set.range f).ncard := Set.ncard_le_ncard hsubR (Set.toFinite _)
      _ = (f '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set SigmaRight).ncard := Set.ncard_image_le
      _ = Fintype.card SigmaRight := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = ∑ i : sFilter, Fintype.card (CompleteAryTreeVertex (w i.1) (h i.1)) := Fintype.card_sigma
      _ = ∑ i ∈ sFilter, Fintype.card (CompleteAryTreeVertex (w i) (h i)) :=
          Finset.sum_coe_sort sFilter (fun i ↦ Fintype.card (CompleteAryTreeVertex (w i) (h i)))
      _ = _ := hsum_eq
  have hSv_le : Sv.ncard ≤ n + ∑ i ∈ Finset.Ico (j.1 + 1) n,
      Fintype.card (CompleteAryTreeVertex (reductionWidth k n i) (reductionHeight k i)) :=
    (Set.ncard_le_ncard hSv_sub (Set.toFinite _)).trans
      ((Set.ncard_union_le Roots Right).trans (Nat.add_le_add hRoots_le hRight_le))
  have hrec := reductionWidth_eq (k := k) j.isLt
  have hmul := Nat.mul_le_mul_left (k + 1) hSv_le
  change reductionWidth k n j.1 ≤ N.ncard at hw_le_N; omega

/-- A vertex `z` of `attachedTreesGraph G a w h` is *free* (with respect to a bag family `B`) if
`z` lies in the bag of at least one root vertex `⟨i, completeAryTreeRoot (w i) (h i)⟩`. -/
def IsFreeVertex {n : ℕ} {w h : Fin n → ℕ}
    (B : AttachedTreesVertex n w h → Set (AttachedTreesVertex n w h))
    (z : AttachedTreesVertex n w h) : Prop :=
  ∃ i : Fin n, z ∈ B ⟨i, completeAryTreeRoot (w i) (h i)⟩

/-- Definitional expansion of `IsFreeVertex`. -/
theorem isFreeVertex_def {n : ℕ} {w h : Fin n → ℕ}
    (B : AttachedTreesVertex n w h → Set (AttachedTreesVertex n w h))
    (z : AttachedTreesVertex n w h) :
    IsFreeVertex B z = ∃ i : Fin n, z ∈ B ⟨i, completeAryTreeRoot (w i) (h i)⟩ := rfl

@[simp, grind =]
theorem isFreeVertex_iff {n : ℕ} {w h : Fin n → ℕ}
    {B : AttachedTreesVertex n w h → Set (AttachedTreesVertex n w h)}
    {z : AttachedTreesVertex n w h} :
    IsFreeVertex B z ↔ ∃ i : Fin n, z ∈ B ⟨i, completeAryTreeRoot (w i) (h i)⟩ := Iff.rfl

/-- In a width-`≤ k` tree decomposition, at most `(k + 1) * n` vertices are free. -/
theorem ncard_setOf_isFreeVertex_le {V : Type*} {n k : ℕ} {G : SimpleGraph V} {a : Fin n ≃ V}
    {w h : Fin n → ℕ} {T : SimpleGraph (AttachedTreesVertex n w h)}
    {B : AttachedTreesVertex n w h → Set (AttachedTreesVertex n w h)}
    (hTD : (attachedTreesGraph G a w h).IsTreeDecompositionOfWidthLe T B k) :
    { z : AttachedTreesVertex n w h | IsFreeVertex B z }.ncard ≤ (k + 1) * n := by
  classical
  have heq : { z : AttachedTreesVertex n w h | IsFreeVertex B z } =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)), B ⟨i, completeAryTreeRoot (w i) (h i)⟩ := by
    ext z; simp [IsFreeVertex]
  rw [heq]
  calc (⋃ i ∈ (Finset.univ : Finset (Fin n)), B ⟨i, completeAryTreeRoot (w i) (h i)⟩).ncard ≤
        ∑ i ∈ (Finset.univ : Finset (Fin n)), (B ⟨i, completeAryTreeRoot (w i) (h i)⟩).ncard :=
      ncard_biUnion_le Finset.univ _ (fun i _ ↦ (hTD.2 ⟨i, completeAryTreeRoot (w i) (h i)⟩).1)
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), (k + 1) :=
      Finset.sum_le_sum fun i _ ↦ (hTD.2 ⟨i, completeAryTreeRoot (w i) (h i)⟩).2
    _ = (k + 1) * n := by simp [mul_comm]

private lemma subset_branch_nonroot_of_walk_notMem_root {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {w h : Fin n → ℕ} {j : Fin n} {x y : AttachedTreesVertex n w h}
    (p : (attachedTreesGraph G a w h).Walk x y)
    (hroot : ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∉ p.support)
    (hx : x ≠ ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∧ x.1 = j) :
    y ≠ ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∧ y.1 = j := by
  induction p with
  | nil => exact hx
  | @cons u mid z hadj rest ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hroot
    have hmid_ne_root : mid ≠ ⟨j, completeAryTreeRoot (w j) (h j)⟩ :=
      fun heq ↦ hroot.2 (heq ▸ rest.start_mem_support)
    have hmid_fst : mid.1 = j := by
      by_contra hne
      have hr := eq_roots_of_adj_of_fst_ne hadj (hx.2.symm ▸ Ne.symm hne)
      rcases u with ⟨ju, uu⟩; dsimp only at hx hr; obtain ⟨rfl⟩ := hx.2
      exact hx.1 (Sigma.ext rfl (heq_of_eq hr.1))
    exact ih hroot.2 ⟨hmid_ne_root, hmid_fst⟩

private lemma subset_branch_nonroot_of_isSubtree_le {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {w h : Fin n → ℕ} {T : SimpleGraph (AttachedTreesVertex n w h)}
    (hTG : T ≤ attachedTreesGraph G a w h) {F : T.Subgraph} (hF : F.IsSubtree)
    {j : Fin n} {x₀ : AttachedTreesVertex n w h} (hx₀F : x₀ ∈ F.verts)
    (hx₀ : x₀ ≠ ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∧ x₀.1 = j)
    (hroot : ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∉ F.verts) :
    F.verts ⊆ { z : AttachedTreesVertex n w h |
      z ≠ ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∧ z.1 = j } := by
  intro y hyF
  obtain ⟨q⟩ := hF.connected ⟨x₀, hx₀F⟩ ⟨y, hyF⟩
  let ι : F.coe →g attachedTreesGraph G a w h :=
    { toFun := fun z ↦ z.1, map_rel' := fun hadj ↦ hTG (F.adj_sub hadj) }
  have hnot : ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∉ (q.map ι).support := by
    intro hmem; rw [Walk.support_map] at hmem
    rcases List.mem_map.mp hmem with ⟨z, -, hzr⟩; exact hroot (hzr ▸ z.2)
  exact subset_branch_nonroot_of_walk_notMem_root (q.map ι) hnot hx₀

private lemma fst_eq_of_isSubtree_le_of_forall_ne_root {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {w h : Fin n → ℕ} {T : SimpleGraph (AttachedTreesVertex n w h)}
    (hTG : T ≤ attachedTreesGraph G a w h) {F : T.Subgraph} (hF : F.IsSubtree)
    (hno_root : ∀ z ∈ F.verts, z.2 ≠ completeAryTreeRoot (w z.1) (h z.1))
    {x y : AttachedTreesVertex n w h} (hx : x ∈ F.verts) (hy : y ∈ F.verts) :
    x.1 = y.1 := by
  have hnot : ⟨x.1, completeAryTreeRoot (w x.1) (h x.1)⟩ ∉ F.verts := fun hmem ↦ hno_root _ hmem rfl
  have hx_ne : x ≠ ⟨x.1, completeAryTreeRoot (w x.1) (h x.1)⟩ :=
    fun heq ↦ hno_root x hx (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  exact (subset_branch_nonroot_of_isSubtree_le hTG hF hx ⟨hx_ne, rfl⟩ hnot hy).2.symm

/-- For every constrained vertex `z` (`¬ IsFreeVertex B z`), its vertex subtree
`vertexSubtree T B z` is contained in `{ u | u ≠ ⟨i, root⟩ ∧ u.1 = i }` for some `i : Fin n`. -/
theorem verts_vertexSubtree_subset_of_not_isFreeVertex {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {w h : Fin n → ℕ} {T : SimpleGraph (AttachedTreesVertex n w h)}
    {B : AttachedTreesVertex n w h → Set (AttachedTreesVertex n w h)}
    (hTG : T ≤ attachedTreesGraph G a w h)
    (hTD : (attachedTreesGraph G a w h).IsTreeDecomposition T B)
    {z : AttachedTreesVertex n w h} (hfree : ¬ IsFreeVertex B z) :
    ∃ i : Fin n, (vertexSubtree T B z).verts ⊆
      { u : AttachedTreesVertex n w h |
        u ≠ ⟨i, completeAryTreeRoot (w i) (h i)⟩ ∧ u.1 = i } := by
  have hsub := (isTreeDecomposition_iff_isSubtreeDecomposition.mp hTD).2.1 z
  obtain ⟨t₀, ht₀⟩ := hTD.exists_mem_of_vertex z
  have hno_root : ∀ t ∈ (vertexSubtree T B z).verts,
      t.2 ≠ completeAryTreeRoot (w t.1) (h t.1) := by
    intro t ht htr; apply hfree ⟨t.1, ?_⟩
    have hteq : t = ⟨t.1, completeAryTreeRoot (w t.1) (h t.1)⟩ := Sigma.ext rfl (heq_of_eq htr)
    rwa [← hteq]
  refine ⟨t₀.1, fun t ht ↦ ?_⟩
  have htfst : t.1 = t₀.1 := fst_eq_of_isSubtree_le_of_forall_ne_root hTG hsub hno_root ht ht₀
  refine ⟨fun heq ↦ hno_root t ht ?_, htfst⟩
  rcases t with ⟨jt, ut⟩; dsimp only at htfst; subst htfst
  exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2

/-- **Claim 3.3.2**: for every `j : Fin n`, there exists `i : Fin (w j)`
such that for the root child `b_j := completeAryTreeChild _ i`, `vertexSubtree T B ⟨j, b_j⟩` is
contained in `{ z | z.1 = j ∧ z.2 ≠ root }`. -/
theorem exists_child_verts_vertexSubtree_subset {V : Type*} {k n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {T : SimpleGraph (ReductionVertex k n)}
    {B : ReductionVertex k n → Set (ReductionVertex k n)}
    (hTG : T ≤ reductionGraph G a k)
    (hTD : (reductionGraph G a k).IsTreeDecompositionOfWidthLe T B k) (j : Fin n) :
    ∃ i : Fin (reductionWidth k n j),
      (vertexSubtree T B ⟨j, completeAryTreeChild
        (Nat.one_le_of_lt (two_le_reductionHeight k j.1)) i⟩).verts ⊆
        { z : ReductionVertex k n | z.1 = j ∧ z.2 ≠ completeAryTreeRoot _ _ } := by
  classical
  let w : Fin n → ℕ := fun j ↦ reductionWidth k n j
  let h : Fin n → ℕ := fun j ↦ reductionHeight k j
  have hn_pos : 0 < n := j.pos
  have hw_gt : (k + 1) * n < w j := by
    have := le_reductionWidth k n j.1; change (k + 1) * n + 1 ≤ reductionWidth k n j.1 at this
    dsimp only [w]; omega
  have hw_pos : 0 < w j := by omega
  have hh_two : 2 ≤ h j := two_le_reductionHeight k j.1
  have hex_branch : ∃ i : Fin (w j), ∀ v ∈ (completeAryTreeBranchPath hw_pos hh_two i).support,
      ¬ IsFreeVertex B ⟨j, v⟩ := by
    by_contra hno; push Not at hno
    let pick : Fin (w j) → ReductionVertex k n := fun i ↦ ⟨j, (hno i).choose⟩
    have hpick_inj : Function.Injective pick := fun i₁ i₂ heq ↦ by
      by_contra hne
      have hv_eq : (hno i₁).choose = (hno i₂).choose := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      exact Set.disjoint_left.mp (disjoint_support_completeAryTreeBranchPath hw_pos hh_two hne)
        (hno i₁).choose_spec.1 (hv_eq ▸ (hno i₂).choose_spec.1)
    have hsub_free : Set.range pick ⊆ { z : ReductionVertex k n | IsFreeVertex B z } := by
      rintro _ ⟨i, rfl⟩; exact (hno i).choose_spec.2
    have hcard_le : w j ≤ { z : ReductionVertex k n | IsFreeVertex B z }.ncard := by
      calc w j = (Set.univ : Set (Fin (w j))).ncard := by rw [Set.ncard_univ, Nat.card_fin]
        _ = (pick '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hpick_inj).symm
        _ = (Set.range pick).ncard := by rw [Set.image_univ]
        _ ≤ _ := Set.ncard_le_ncard hsub_free (Set.toFinite _)
    have hle_free : w j ≤ (k + 1) * n := hcard_le.trans (ncard_setOf_isFreeVertex_le hTD)
    omega
  obtain ⟨i₀, hi₀⟩ := hex_branch
  let p₀ := completeAryTreeBranchPath hw_pos hh_two i₀
  let emb := attachedTreesBranchEmb G a w h j
  let p : (reductionGraph G a k).Walk (emb (completeAryTreeChild (Nat.one_le_of_lt hh_two) i₀))
      (emb (completeAryTreeLeafParent hw_pos hh_two i₀)) := p₀.map emb.toHom
  have hp : p.IsPath := (isPath_completeAryTreeBranchPath hw_pos hh_two i₀).map emb.injective
  let P : Set (ReductionVertex k n) := { z | z ∈ p.support }
  have hP_eq : P = { z | ∃ v ∈ p₀.support, z = ⟨j, v⟩ } := by
    ext z; change z ∈ (p₀.map emb.toHom).support ↔ _
    rw [Walk.support_map, List.mem_map]
    exact ⟨fun ⟨v, hv, hzv⟩ ↦ ⟨v, hv, hzv.symm⟩, fun ⟨v, hv, hzv⟩ ↦ ⟨v, hv, hzv.symm⟩⟩
  have hP_conn : ((reductionGraph G a k).induce P).Connected := by
    refine (connected_iff _).mpr ⟨?_, ⟨⟨_, p.start_mem_support⟩⟩⟩
    have to_start (z : P) :
        ((reductionGraph G a k).induce P).Reachable ⟨_, p.start_mem_support⟩ z :=
      ⟨(p.takeUntil z.1 z.2).induce P fun u hu ↦ (p.isSubwalk_takeUntil z.2).support_subset hu⟩
    exact fun a b ↦ (to_start a).symm.trans (to_start b)
  let F : T.Subgraph := (⊤ : T.Subgraph).induce (bagFiber B P)
  have hF_tree : F.IsSubtree := by
    rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hTD.1.isTree.isAcyclic,
      Subgraph.connected_iff']
    let ψ : T.induce (bagFiber B P) ≃g F.coe :=
      { toFun := fun z ↦ ⟨z.1, z.2⟩, invFun := fun z ↦ ⟨z.1, z.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := by intro a b; simp [F] }
    exact ψ.connected_iff.mp (hTD.1.connected_bagFiber hP_conn)
  have hF_no_root : ∀ z ∈ F.verts, z.2 ≠ completeAryTreeRoot (w z.1) (h z.1) := by
    intro z hz; change z ∈ bagFiber B P at hz; rw [mem_bagFiber_iff] at hz
    obtain ⟨u, hzu, huP⟩ := hz; rw [hP_eq] at huP; rcases huP with ⟨v, hv, rfl⟩
    intro hzr; apply hi₀ v hv ⟨z.1, ?_⟩
    have hzeq : z = ⟨z.1, completeAryTreeRoot (w z.1) (h z.1)⟩ := Sigma.ext rfl (heq_of_eq hzr)
    rwa [← hzeq]
  let bj := completeAryTreeChild (Nat.one_le_of_lt hh_two) i₀
  have hbj_sub_F : (vertexSubtree T B ⟨j, bj⟩).verts ⊆ F.verts := fun z hz ↦
    ⟨⟨j, bj⟩, hz, p.start_mem_support⟩
  obtain ⟨t₀, ht₀⟩ :=
    (isTreeDecomposition_iff_isSubtreeDecomposition.mp hTD.1).2.1 ⟨j, bj⟩ |>.nonempty_verts
  let i : Fin n := t₀.1
  have hF_fst : ∀ z ∈ F.verts, z.1 = i := fun z hz ↦
    fst_eq_of_isSubtree_le_of_forall_ne_root hTG hF_tree hF_no_root hz (hbj_sub_F ht₀)
  have hbj_not_leaf : ¬ (isTree_completeAryTree (w j) (h j)).IsLeaf
      (completeAryTreeRoot (w j) (h j)) bj :=
    (ne_root_and_not_isLeaf_of_mem_completeAryTreeBranchPath hw_pos hh_two i₀
      p₀.start_mem_support).2
  have hi_le_j : i ≤ j := by
    obtain ⟨z, hz_bj, hz_le, _⟩ :=
      vertexSubtree_inter_left_nonempty_of_not_isLeaf hTD j hbj_not_leaf
    have hzi : z.1 = i := hF_fst z (hbj_sub_F hz_bj); rwa [hzi] at hz_le
  have hj_le_i : j ≤ i := by
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · exact Fin.le_iff_val_le_val.mpr (by omega)
    · let j' : Fin n := ⟨j.1 - 1, by omega⟩
      have hj_eq : j.1 = j'.1 + 1 := by dsimp only [j']; omega
      have hlen_p : (k + 2) ^ (2 * h j') ≤ p.support.length := by
        have h1 : (p₀.map emb.toHom).support.length = p₀.support.length := by
          rw [Walk.support_map, List.length_map]
        change (p₀.map emb.toHom).support.length ≥ _
        rw [h1, length_support_completeAryTreeBranchPath]
        have hh_eq : h j = (k + 2) ^ (2 * h j') + 1 := by
          change reductionHeight k j.1 = (k + 2) ^ (2 * reductionHeight k j'.1) + 1
          rw [hj_eq, reductionHeight_succ]
        omega
      obtain ⟨x, y, q, hq_path, hq_len⟩ :=
        exists_isPath_bagFiber_of_isPath_of_isTreeDecompositionOfWidthLe hp hlen_p hTD
      let φ : T.induce (bagFiber B P) →g completeAryTree (w i) (h i) :=
        { toFun := fun z ↦ (hF_fst z.1 z.2) ▸ z.1.2
          map_rel' := by
            intro z₁ z₂ hadj
            have h1 := hF_fst z₁.1 z₁.2; have h2 := hF_fst z₂.1 z₂.2
            have hadjG : (reductionGraph G a k).Adj z₁.1 z₂.1 := hTG hadj
            rcases z₁ with ⟨⟨j₁, u₁⟩, hz₁⟩; rcases z₂ with ⟨⟨j₂, u₂⟩, hz₂⟩
            dsimp only at h1 h2; subst h1 h2; exact adj_completeAryTree_of_adj_of_fst_eq hadjG }
      have hφ_inj : Function.Injective φ := by
        rintro ⟨⟨j₁, u₁⟩, hz₁⟩ ⟨⟨j₂, u₂⟩, hz₂⟩ heq
        have h1 : j₁ = i := hF_fst ⟨j₁, u₁⟩ hz₁; have h2 : j₂ = i := hF_fst ⟨j₂, u₂⟩ hz₂
        subst h1 h2; dsimp only [φ] at heq; subst heq; rfl
      have hq_not_root : completeAryTreeRoot (w i) (h i) ∉ (q.map φ).support := by
        intro hmem; rw [Walk.support_map] at hmem
        rcases List.mem_map.mp hmem with ⟨z, -, hzr⟩
        have hzi := hF_fst z.1 z.2; have hno_r := hF_no_root z.1 z.2
        rcases z with ⟨⟨j₁, u₁⟩, hz₁⟩; dsimp only at hzi; subst hzi; exact hno_r hzr
      have hq_lt := length_lt_two_mul_of_isPath_completeAryTree_notMem_root
        (Nat.one_le_of_lt (two_le_reductionHeight k i.1)) (hq_path.map hφ_inj) hq_not_root
      rw [Walk.length_map, hq_len] at hq_lt; dsimp only [h] at hq_lt
      have hj'_lt_i : j'.1 < i.1 := (reductionHeight_strictMono k).lt_iff_lt.mp (by omega)
      rw [Fin.le_iff_val_le_val]; dsimp only [j'] at hj'_lt_i; omega
  have hij : i = j := le_antisymm hi_le_j hj_le_i
  refine ⟨i₀, fun z hz ↦ ?_⟩
  have hzj : z.1 = j := (hF_fst z (hbj_sub_F hz)).trans hij
  refine ⟨hzj, fun hzr ↦ hF_no_root z (hbj_sub_F hz) ?_⟩
  subst hzj; exact hzr

private lemma mem_root_of_walk_of_fst_ne_of_eq {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {w h : Fin n → ℕ} {u y : AttachedTreesVertex n w h}
    (p : (attachedTreesGraph G a w h).Walk u y) {j : Fin n} (hu : u.1 ≠ j)
    (hy : y ≠ ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∧ y.1 = j) :
    ⟨j, completeAryTreeRoot (w j) (h j)⟩ ∈ p.support := by
  induction p with
  | nil => exact (hu hy.2).elim
  | @cons x mid z hadj rest ih =>
    rw [Walk.support_cons, List.mem_cons]
    by_cases hmid : mid.1 = j
    · by_cases hmid_eq : mid = ⟨j, completeAryTreeRoot (w j) (h j)⟩
      · exact Or.inr (hmid_eq ▸ rest.start_mem_support)
      · have hr := eq_roots_of_adj_of_fst_ne hadj (hmid.symm ▸ hu)
        rcases mid with ⟨j', u'⟩; dsimp only at hmid hr; subst hmid
        exact (hmid_eq (Sigma.ext rfl (heq_of_eq hr.2.1))).elim
    · exact Or.inr (ih hmid hy)

/-- **Claim 3.3.3**: if vertex `a j` is not grounded
(`⟨j, root⟩ ∉ B ⟨j, root⟩`), then `vertexSubtree T B ⟨j, root⟩` is contained in
`{ z | z.1 = j ∧ z.2 ≠ root }`, and for every neighbor `a i` of `a j` in `G`, `a i` is grounded
(`⟨i, root⟩ ∈ B ⟨i, root⟩`) and `⟨i, root⟩ ∈ B ⟨j, root⟩`. -/
theorem verts_vertexSubtree_and_adj_of_not_grounded {V : Type*} {k n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {T : SimpleGraph (ReductionVertex k n)}
    {B : ReductionVertex k n → Set (ReductionVertex k n)}
    (hTG : T ≤ reductionGraph G a k)
    (hTD : (reductionGraph G a k).IsTreeDecompositionOfWidthLe T B k) {j : Fin n}
    (hnot : ⟨j, completeAryTreeRoot (reductionWidth k n j) (reductionHeight k j)⟩ ∉
      B ⟨j, completeAryTreeRoot (reductionWidth k n j) (reductionHeight k j)⟩) :
    (vertexSubtree T B
      ⟨j, completeAryTreeRoot (reductionWidth k n j) (reductionHeight k j)⟩).verts ⊆
        { z : ReductionVertex k n | z.1 = j ∧ z.2 ≠ completeAryTreeRoot _ _ } ∧
      ∀ i : Fin n, G.Adj (a i) (a j) →
        ⟨i, completeAryTreeRoot (reductionWidth k n i) (reductionHeight k i)⟩ ∈
          B ⟨i, completeAryTreeRoot (reductionWidth k n i) (reductionHeight k i)⟩ ∧
        ⟨i, completeAryTreeRoot (reductionWidth k n i) (reductionHeight k i)⟩ ∈
          B ⟨j, completeAryTreeRoot (reductionWidth k n j) (reductionHeight k j)⟩ := by
  let w : Fin n → ℕ := fun j ↦ reductionWidth k n j
  let h : Fin n → ℕ := fun j ↦ reductionHeight k j
  have sub_of_ungrounded : ∀ (m : Fin n),
      ⟨m, completeAryTreeRoot (w m) (h m)⟩ ∉ B ⟨m, completeAryTreeRoot (w m) (h m)⟩ →
      (vertexSubtree T B ⟨m, completeAryTreeRoot (w m) (h m)⟩).verts ⊆
        { z : ReductionVertex k n | z.1 = m ∧ z.2 ≠ completeAryTreeRoot _ _ } := by
    intro m hm_not
    let am : ReductionVertex k n := ⟨m, completeAryTreeRoot (w m) (h m)⟩
    obtain ⟨c, hbm_sub⟩ := exists_child_verts_vertexSubtree_subset hTG hTD m
    let bm : ReductionVertex k n :=
      ⟨m, completeAryTreeChild (Nat.one_le_of_lt (two_le_reductionHeight k m.1)) c⟩
    have hadj_mb : (reductionGraph G a k).Adj am bm :=
      (attachedTreesBranchEmb G a w h m).map_rel_iff.mpr
        (isChild_completeAryTreeChild (Nat.one_le_of_lt (two_le_reductionHeight k m.1)) c).adj
    obtain ⟨x₀, hx₀_am, hx₀_bm⟩ :=
      (isTreeDecomposition_iff_isSubtreeDecomposition.mp hTD.1).2.2 hadj_mb
    obtain ⟨hx₀_fst, hx₀_snd⟩ := hbm_sub hx₀_bm
    have hsub₀ := subset_branch_nonroot_of_isSubtree_le hTG
      ((isTreeDecomposition_iff_isSubtreeDecomposition.mp hTD.1).2.1 am)
      hx₀_am ⟨fun heq ↦ hx₀_snd (by rw [heq]), hx₀_fst⟩ hm_not
    intro z hz; obtain ⟨hz_ne, hz_fst⟩ := hsub₀ hz
    refine ⟨hz_fst, fun hzr ↦ hz_ne ?_⟩
    rcases z with ⟨jz, uz⟩; dsimp only at hz_fst hzr; subst hz_fst hzr; rfl
  have hsub_aj := sub_of_ungrounded j hnot
  refine ⟨hsub_aj, fun i hadjG ↦ ?_⟩
  have hij : i ≠ j := fun heq ↦ G.loopless.irrefl (a j) (heq ▸ hadjG)
  let ai : ReductionVertex k n := ⟨i, completeAryTreeRoot (w i) (h i)⟩
  let aj : ReductionVertex k n := ⟨j, completeAryTreeRoot (w j) (h j)⟩
  obtain ⟨y, hy_ai, hy_aj⟩ := (isTreeDecomposition_iff_isSubtreeDecomposition.mp hTD.1).2.2
    (Or.inr ⟨rfl, rfl, hadjG⟩ : (reductionGraph G a k).Adj ai aj)
  obtain ⟨hy_fst, hy_snd⟩ := hsub_aj hy_aj
  have hai_grounded : ai ∈ B ai := by
    by_contra hnot_i; exact hij ((sub_of_ungrounded i hnot_i hy_ai).1.symm.trans hy_fst)
  refine ⟨hai_grounded, ?_⟩
  have hsub_i := (isTreeDecomposition_iff_isSubtreeDecomposition.mp hTD.1).2.1 ai
  obtain ⟨q⟩ := hsub_i.connected ⟨ai, hai_grounded⟩ ⟨y, hy_ai⟩
  let ι : (vertexSubtree T B ai).coe →g reductionGraph G a k :=
    { toFun := fun z ↦ z.1, map_rel' := fun hadj ↦ hTG ((vertexSubtree T B ai).adj_sub hadj) }
  have haj_mem : aj ∈ (q.map ι).support := mem_root_of_walk_of_fst_ne_of_eq (q.map ι) hij
    ⟨fun heq ↦ hy_snd (by change y = aj at heq; rw [heq]), hy_fst⟩
  rw [Walk.support_map] at haj_mem; rcases List.mem_map.mp haj_mem with ⟨z, -, hzaj⟩
  have hz_mem : ai ∈ B z.1 := z.2; change z.1 = aj at hzaj; rwa [hzaj] at hz_mem

private lemma mem_range_base_of_isPath_of_mem_range_base {V : Type*} {n : ℕ} {G : SimpleGraph V}
    {a : Fin n ≃ V} {w h : Fin n → ℕ} {T : SimpleGraph (AttachedTreesVertex n w h)}
    (hTG : T ≤ attachedTreesGraph G a w h) {x y : AttachedTreesVertex n w h}
    (hx : x ∈ Set.range (attachedTreesBaseEmb G a w h))
    (hy : y ∈ Set.range (attachedTreesBaseEmb G a w h))
    {p : T.Walk x y} (hp : p.IsPath) {z : AttachedTreesVertex n w h} (hz : z ∈ p.support) :
    z ∈ Set.range (attachedTreesBaseEmb G a w h) := by
  by_contra hnot_base; rcases z with ⟨jz, uz⟩
  have hzr : uz ≠ completeAryTreeRoot (w jz) (h jz) := fun heq ↦ hnot_base ⟨a jz, by
    subst heq; exact attachedTreesBaseEmb_apply_eq G a w h jz⟩
  obtain ⟨ux, rfl⟩ := hx; obtain ⟨uy, rfl⟩ := hy
  let r : AttachedTreesVertex n w h := ⟨jz, completeAryTreeRoot (w jz) (h jz)⟩
  have hzr_ne : (⟨jz, uz⟩ : AttachedTreesVertex n w h) ≠ r :=
    fun heq ↦ hzr (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  let ι : T →g attachedTreesGraph G a w h := ⟨id, fun hadj ↦ hTG hadj⟩
  let p₁ := p.takeUntil ⟨jz, uz⟩ hz; let p₂ := p.dropUntil ⟨jz, uz⟩ hz
  have hr_p₁ : r ∈ p₁.support := by
    by_cases hux_j : a.symm ux = jz
    · dsimp only [r]; rw [← attachedTreesBaseEmb_eq_root_of_symm_eq G a w h hux_j]
      exact p₁.start_mem_support
    · have hmem := mem_root_of_walk_of_fst_ne_of_eq (p₁.map ι) hux_j ⟨hzr_ne, rfl⟩
      rw [Walk.support_map] at hmem; rcases List.mem_map.mp hmem with ⟨u, hu, rfl⟩; exact hu
  have hr_p₂ : r ∈ p₂.support := by
    by_cases huy_j : a.symm uy = jz
    · dsimp only [r]; rw [← attachedTreesBaseEmb_eq_root_of_symm_eq G a w h huy_j]
      exact p₂.end_mem_support
    · have hmem := mem_root_of_walk_of_fst_ne_of_eq (p₂.reverse.map ι) huy_j ⟨hzr_ne, rfl⟩
      rw [Walk.support_map, List.mem_map] at hmem
      rcases hmem with ⟨u, hu, rfl⟩; rwa [Walk.support_reverse, List.mem_reverse] at hu
  have hnodup : (p₁.append p₂).support.Nodup := (p.take_spec hz) ▸ hp.support_nodup
  rw [Walk.support_append, List.nodup_append] at hnodup
  have hr_tail : r ∈ p₂.support.tail := by
    rw [← p₂.cons_tail_support, List.mem_cons] at hr_p₂
    rcases hr_p₂ with hreq | hr_t; exacts [(hzr_ne hreq.symm).elim, hr_t]
  exact hnodup.2.2 r hr_p₁ r hr_tail rfl

/-- **Lemma 3.3**: if `G` is connected and `reductionGraph G a k` admits
a tree decomposition `(T, B)` of width at most `k` indexed by a spanning tree `T`, then `G` admits
a spanning tree `T' ≤ G` and a grounded tree decomposition `(T', B')` of width at most `k + 1`
(`∀ v, v ∈ B' v`). -/
theorem exists_grounded_spanning_tree_isTreeDecompositionOfWidthLe_of_attachedTreesGraph
    {V : Type*} {k n : ℕ} {G : SimpleGraph V} (hG : G.Connected) (a : Fin n ≃ V)
    {T : SimpleGraph (ReductionVertex k n)} {B : ReductionVertex k n → Set (ReductionVertex k n)}
    (hTG : T ≤ reductionGraph G a k) (hTree : T.IsTree)
    (hTD : (reductionGraph G a k).IsTreeDecompositionOfWidthLe T B k) :
    ∃ (T' : SimpleGraph V) (B' : V → Set V),
      T' ≤ G ∧ T'.IsTree ∧ G.IsTreeDecompositionOfWidthLe T' B' (k + 1) ∧ ∀ v : V, v ∈ B' v := by
  let w : Fin n → ℕ := fun j ↦ reductionWidth k n j
  let h : Fin n → ℕ := fun j ↦ reductionHeight k j
  let base : G ↪g attachedTreesGraph G a w h := attachedTreesBaseEmb G a w h
  let T' : SimpleGraph V := T.comap base
  have hT'_le : T' ≤ G := fun u v hadj ↦ base.map_rel_iff.mp (hTG hadj)
  let φT : T' ≃g T.induce (Set.range base) :=
    { toFun := fun v ↦ ⟨base v, v, rfl⟩, invFun := fun z ↦ a z.1.1
      left_inv := fun v ↦ a.apply_symm_apply v
      right_inv := fun z ↦ by rcases z with ⟨_, v, rfl⟩; simp [base]
      map_rel_iff' := Iff.rfl }
  have hT'_tree : T'.IsTree := by
    rw [φT.isTree_iff, isTree_iff]
    refine ⟨(connected_iff _).mpr ⟨?_, ?_⟩,
      hTree.isAcyclic.comap (Embedding.induce _).toHom Subtype.val_injective⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩; obtain ⟨p, hp, -⟩ := hTree.existsUnique_path x y
      exact ⟨p.induce (Set.range base)
        (fun z hz ↦ mem_range_base_of_isPath_of_mem_range_base hTG hx hy hp hz)⟩
    · obtain ⟨v₀⟩ := hG.nonempty; exact ⟨⟨base v₀, v₀, rfl⟩⟩
  let B' : V → Set V := fun x ↦ insert x (base ⁻¹' B (base x))
  refine ⟨T', B', hT'_le, hT'_tree, ?_, fun v ↦ Set.mem_insert v _⟩
  rw [isTreeDecompositionOfWidthLe_iff, isTreeDecomposition_iff]
  refine ⟨⟨hT'_tree, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨v, Set.mem_insert v _⟩
  · intro u v hadjG
    let i : Fin n := a.symm u; let j : Fin n := a.symm v
    have hau : a i = u := a.apply_symm_apply u; have hav : a j = v := a.apply_symm_apply v
    have hadj_ij : G.Adj (a i) (a j) := by rwa [hau, hav]
    by_cases hv_gr : base v ∈ B (base v)
    · by_cases hu_gr : base u ∈ B (base u)
      · obtain ⟨z, hzu, hzv⟩ := hTD.1.exists_bag_of_adj (base.map_rel_iff.mpr hadjG)
        let ℓ : Fin n := z.1; let x : V := a ℓ
        have hx_base : base x = ⟨ℓ, completeAryTreeRoot (w ℓ) (h ℓ)⟩ :=
          attachedTreesBaseEmb_apply_eq G a w h ℓ
        have mem_Bx : ∀ {y : V}, base y ∈ B (base y) → base y ∈ B z → y ∈ B' x := by
          intro y hy_gr hy_z; apply Set.mem_insert_of_mem; change base y ∈ B (base x)
          by_cases hyℓ : a.symm y = ℓ
          · have hbeq := (attachedTreesBaseEmb_eq_root_of_symm_eq G a w h hyℓ).trans hx_base.symm
            rwa [← hbeq]
          · by_cases hzr : z.2 = completeAryTreeRoot (w ℓ) (h ℓ)
            · have hzeq : z = base x := by rw [hx_base]; exact Sigma.ext rfl (heq_of_eq hzr)
              rwa [← hzeq]
            · have hsub_y := (isTreeDecomposition_iff_isSubtreeDecomposition.mp hTD.1).2.1 (base y)
              obtain ⟨q⟩ := hsub_y.connected ⟨base y, hy_gr⟩ ⟨z, hy_z⟩
              let ι : (vertexSubtree T B (base y)).coe →g attachedTreesGraph G a w h :=
                { toFun := fun w' ↦ w'.1
                  map_rel' := fun hadj ↦ hTG ((vertexSubtree T B (base y)).adj_sub hadj) }
              have hmem := mem_root_of_walk_of_fst_ne_of_eq (q.map ι) hyℓ
                ⟨fun heq ↦ hzr (eq_of_heq (Sigma.mk.inj_iff.mp heq).2), rfl⟩
              rw [Walk.support_map] at hmem; rcases List.mem_map.mp hmem with ⟨w', -, hw'⟩
              rw [hx_base, ← hw']; exact w'.2
        exact ⟨x, mem_Bx hu_gr hzu, mem_Bx hv_gr hzv⟩
      · obtain ⟨-, hadj_info⟩ := verts_vertexSubtree_and_adj_of_not_grounded hTG hTD hu_gr
        exact ⟨u, Set.mem_insert u _, Set.mem_insert_of_mem u (hadj_info j hadj_ij.symm).2⟩
    · obtain ⟨-, hadj_info⟩ := verts_vertexSubtree_and_adj_of_not_grounded hTG hTD hv_gr
      exact ⟨v, Set.mem_insert_of_mem v (hadj_info i hadj_ij).2, Set.mem_insert v _⟩
  · intro v
    by_cases hv_gr : base v ∈ B (base v)
    · have hfib_eq : {x : V | v ∈ B' x} = base ⁻¹' {z | base v ∈ B z} := by
        ext x; simp only [B', Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_preimage]
        exact ⟨fun h ↦ h.elim (fun hxv ↦ hxv ▸ hv_gr) id, Or.inr⟩
      rw [hfib_eq]; rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      obtain ⟨p, hp, -⟩ := hTree.existsUnique_path (base x₁) (base x₂)
      have hp_fib : ∀ z ∈ p.support, base v ∈ B z :=
        (hTree.preconnected_induce_iff_forall_isPath_subset.mp
          (hTD.1.preconnected_fiber (base v))) hx₁ hx₂ hp
      have hp_base : ∀ z ∈ p.support, z ∈ Set.range base := fun z hz ↦
        mem_range_base_of_isPath_of_mem_range_base hTG ⟨x₁, rfl⟩ ⟨x₂, rfl⟩ hp hz
      let q := p.induce (Set.range base) hp_base
      have hq_fib : ∀ w' ∈ q.support, (φT.symm w') ∈ base ⁻¹' {z | base v ∈ B z} := by
        intro w' hw'
        have hw'_p : w'.1 ∈ p.support := by
          have hmem_map :
              w'.1 ∈ List.map (Embedding.induce (G := T) (Set.range base)).toHom q.support :=
            List.mem_map_of_mem hw'
          rwa [← Walk.support_map, Walk.map_induce] at hmem_map
        have hbase_eq : base (φT.symm w') = w'.1 := by
          rcases w' with ⟨_, y, rfl⟩; simp [φT, base]
        change base v ∈ B (base (φT.symm w')); rw [hbase_eq]; exact hp_fib w'.1 hw'_p
      let q' : T'.Walk x₁ x₂ :=
        (q.map φT.symm.toHom).copy (by simp [φT, base]) (by simp [φT, base])
      have hq'_fib : ∀ x ∈ q'.support, x ∈ base ⁻¹' {z | base v ∈ B z} := by
        intro x hx; rw [Walk.support_copy, Walk.support_map] at hx
        rcases List.mem_map.mp hx with ⟨w', hw', rfl⟩; exact hq_fib w' hw'
      exact ⟨q'.induce (base ⁻¹' {z | base v ∈ B z}) hq'_fib⟩
    · obtain ⟨hsub_j, -⟩ := verts_vertexSubtree_and_adj_of_not_grounded hTG hTD
        (hv_gr : ⟨a.symm v, completeAryTreeRoot (w (a.symm v)) (h (a.symm v))⟩ ∉
          B ⟨a.symm v, completeAryTreeRoot (w (a.symm v)) (h (a.symm v))⟩)
      have hfib_eq : {x : V | v ∈ B' x} = {v} := by
        ext x; simp only [B', Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim Eq.symm (fun hx ↦ ((hsub_j hx).2 rfl).elim), fun h ↦ Or.inl h.symm⟩
      rw [hfib_eq]; exact Preconnected.of_subsingleton
  · have hpre_fin : (base ⁻¹' B (base x)).Finite :=
      (hTD.2 (base x)).1.preimage base.injective.injOn
    have hpre_le : (base ⁻¹' B (base x)).ncard ≤ k + 1 := by
      calc (base ⁻¹' B (base x)).ncard = (base '' (base ⁻¹' B (base x))).ncard :=
            (Set.ncard_image_of_injective _ base.injective).symm
        _ ≤ (B (base x)).ncard :=
            Set.ncard_le_ncard (Set.image_preimage_subset base _) (hTD.2 (base x)).1
        _ ≤ k + 1 := (hTD.2 (base x)).2
    exact ⟨hpre_fin.insert x, (Set.ncard_insert_le x _).trans (Nat.add_le_add_right hpre_le 1)⟩

/-- `spanningTreeDecompositionConjecture` implies `groundedSpanningTreeDecompositionConjecture`
via the attached-trees construction. -/
theorem groundedSpanningTreeDecompositionConjecture_of_spanningTreeDecompositionConjecture
    (h : spanningTreeDecompositionConjecture) : groundedSpanningTreeDecompositionConjecture := by
  rcases spanningTreeDecompositionConjecture_iff.mp h with ⟨f, hf⟩
  let g : ℕ → ℕ := fun m ↦ max (f (max m 1)) 1 + 1
  refine groundedSpanningTreeDecompositionConjecture_iff.mpr ⟨g, fun V _ G hG ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr hG.nonempty
  let a : Fin n ≃ V := (Fintype.equivFin V).symm
  let k : ℕ := max (f (max G.treewidth 1)) 1
  let w : Fin n → ℕ := fun j ↦ reductionWidth k n j
  let h : Fin n → ℕ := fun j ↦ reductionHeight k j
  have hbranch : ∃ j : Fin n, 0 < w j ∧ 1 ≤ h j := by
    refine ⟨⟨0, hn_pos⟩, ?_, ?_⟩
    · have hw0 := le_reductionWidth k n 0; dsimp only [w]; omega
    · have hh0 := two_le_reductionHeight k 0; dsimp only [h]; omega
  obtain ⟨T, B, hTG, hTree, hTD₀⟩ :=
    hf (ReductionVertex k n) (reductionGraph G a k) (connected_attachedTreesGraph hG a w h)
  have htw : (reductionGraph G a k).treewidth = max G.treewidth 1 :=
    treewidth_attachedTreesGraph G a w h hbranch
  rw [htw] at hTD₀
  have hTD : (reductionGraph G a k).IsTreeDecompositionOfWidthLe T B k :=
    isTreeDecompositionOfWidthLe_iff.mpr
      ⟨hTD₀.1, fun x ↦ ⟨(hTD₀.2 x).1, (hTD₀.2 x).2.trans (by omega)⟩⟩
  exact exists_grounded_spanning_tree_isTreeDecompositionOfWidthLe_of_attachedTreesGraph
    hG a hTG hTree hTD

/-- Equivalence between `spanningTreeDecompositionConjecture` and
`groundedSpanningTreeDecompositionConjecture`. -/
theorem spanningTreeDecompositionConjecture_iff_groundedSpanningTreeDecompositionConjecture :
    spanningTreeDecompositionConjecture ↔ groundedSpanningTreeDecompositionConjecture :=
  ⟨groundedSpanningTreeDecompositionConjecture_of_spanningTreeDecompositionConjecture,
    spanningTreeDecompositionConjecture_of_groundedSpanningTreeDecompositionConjecture⟩

end ReductionLemma

end Papers.arxiv_2302_12106

end
