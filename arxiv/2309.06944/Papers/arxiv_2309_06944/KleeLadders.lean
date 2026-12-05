module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Kardoš, Edita Máčajová, Jean Paul
   Zerafa, "Three-Cuts are a Charm: Acyclicity in 3-Connected Cubic Graphs", arXiv:2309.06944,
   https://arxiv.org/abs/2309.06944, DOI: https://doi.org/10.1007/s00493-024-00126-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06944.BaseCases
public import Papers.arxiv_2309_06944.Klee
public import Papers.arxiv_2309_06944.LaddersBasic

import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_06944.ThreeCutOps

/-!
# Klee Ladders and Two-Triangle Structure of Klee-Graphs

Formalization of Klee ladders $KL_{2k+2}$ ($k \ge 1$), uniqueness of a perfect matching containing
an end-triangle edge (showing `¬ HasCircuitHitting`), uniqueness of the 6- and 8-vertex Klee-graphs
($KL_6$ and $KL_8$), the 6-vertex cyclically 3-edge-connected cubic classification ($KL_6$ or
$K_{3,3}$), and the 4-cycle / adjacency characterization of Klee-graphs with exactly two triangles.

## Main declarations
- `kleeLadderGraph`, `kleeLadder4IsoTop`, `isTriangleExpansion_kleeLadderGraph`,
  `isKleeGraph_kleeLadderGraph`, `IsKleeLadder`, `kleeLadderGraph_has_fourCycle_in_grid`
- `kleeLadderGraph_unique_pm_containing_end_edge`, `kleeLadderGraph_exists_edge_unique_pm`,
  `not_hasCircuitHitting_kleeLadderGraph`, `IsKleeLadder.not_hasCircuitHitting`
- `isKleeGraph_card_six_iso_kleeLadder2`, `isKleeGraph_card_eight_iso_kleeLadder3`,
  `isKleeGraph_or_iso_K33_of_isCubic_card_six`
- `IsKleeGraph.existsUnique_fourCycle_edge_of_two_triangles`,
  `IsKleeGraph.exists_iso_kleeLadderGraph_of_adj_two_triangles`,
  `IsKleeGraph.isKleeLadder_of_adj_two_triangles`

## Source correspondence
In `Manuscript.tex`:
- Section 2 (lines 126, 163–167): `kleeLadderGraph`, `IsKleeLadder`,
  `isTriangleExpansion_kleeLadderGraph`, `kleeLadderGraph_unique_pm_containing_end_edge`,
  `not_hasCircuitHitting_kleeLadderGraph`, `isKleeGraph_card_six_iso_kleeLadder2`,
  `isKleeGraph_card_eight_iso_kleeLadder3`.
- Section 2.1 (, lines 180–192):
  `IsKleeGraph.existsUnique_fourCycle_edge_of_two_triangles`,
  `IsKleeGraph.isKleeLadder_of_adj_two_triangles`,
  `IsKleeGraph.exists_iso_kleeLadderGraph_of_adj_two_triangles`.
- Section 3 (6-vertex classification, line 197): `isKleeGraph_or_iso_K33_of_isCubic_card_six`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2309_06944

open SimpleGraph

/-! ### 1. Four-Cycle and Expansion Helpers -/

section Helpers

variable {U V W : Type*}

private lemma simpleCycle_verts_of_edges_four {G : SimpleGraph V} {C : SimpleCycle G}
    {a b c d : V} (he : ∀ e, e ∈ C.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a)) :
    cycleVerts C = {a, b, c, d} := by
  ext v; simp only [mem_cycleVerts_iff, he, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨e, h, hve⟩ ↦ ?_, ?_⟩
  · rcases h with rfl | rfl | rfl | rfl <;> simp only [Sym2.mem_iff] at hve <;> tauto
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, Or.inl rfl, Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Or.inl rfl, Sym2.mem_mk_right _ _⟩
    · exact ⟨_, Or.inr (Or.inl rfl), Sym2.mem_mk_right _ _⟩
    · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), Sym2.mem_mk_right _ _⟩

private lemma cycle_of_four_adj {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ C : SimpleCycle G, C.length = 4 ∧
      (∀ e, e ∈ C.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a)) ∧
        cycleVerts C = {a, b, c, d} := by
  classical
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨?_, by simp [w], by simp [w, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]⟩
    simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab.ne h1
      · exact hac h1
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hac h1
      · exact hda.ne h1.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hda.ne h1.symm
      · exact hbd h2
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc.ne h1
      · exact hbd h1
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbd h1
      · exact hab.ne h1.symm
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hcd.ne h1
      · exact hac h1.symm
  let C : SimpleCycle G := SimpleCycle.ofWalk w hw_cyc
  have he : ∀ e, e ∈ C.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a) := fun e ↦ by
    simp [C, w, SimpleCycle.mem_edges_ofWalk_iff]
  exact ⟨C, by simp [C, w], he, simpleCycle_verts_of_edges_four he⟩

private lemma cycle_exists_four_vertices_of_length_four {G : SimpleGraph V} {C : SimpleCycle G}
    (hC : C.length = 4) :
    ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      (∀ e, e ∈ C.edges ↔ e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a)) := by
  classical
  obtain ⟨a, w, hw, rfl⟩ := C.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hC
  match w with
  | @Walk.cons _ _ _ b _ hab
      (@Walk.cons _ _ _ c _ hbc (@Walk.cons _ _ _ d _ hcd (.cons hda .nil))) =>
    have hnd := hw.support_nodup
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have he : ∀ e, e ∈ (SimpleCycle.ofWalk
        (Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))) hw).edges ↔
        e = s(a, b) ∨ e = s(b, c) ∨ e = s(c, d) ∨ e = s(d, a) := fun e ↦ by
      simp [SimpleCycle.mem_edges_ofWalk_iff]
    exact ⟨a, b, c, d, Ne.symm hnd.2.1.2, hnd.1.2.1, hab, hbc, hcd, hda, he⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil) | .cons _ (.cons _ (.cons _ .nil))
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))) => simp at hC

private lemma exists_fourCycle_containing_iff {G : SimpleGraph V} {a b : V} :
    (∃ C : SimpleCycle G, C.length = 4 ∧ s(a, b) ∈ C.edges) ↔
      ∃ c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a := by
  refine ⟨fun ⟨C, hC4, hab⟩ ↦ ?_, fun ⟨c, d, hac, hbd, hab, hbc, hcd, hda⟩ ↦ ?_⟩
  · obtain ⟨x, y, z, w, hxz, hyw, hxy, hyz, hzw, hwx, he⟩ :=
      cycle_exists_four_vertices_of_length_four hC4
    rcases (he s(a, b)).mp hab with h | h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨z, w, hxz, hyw, hxy, hyz, hzw, hwx⟩
    · exact ⟨w, z, hyw, hxz, hxy.symm, hwx.symm, hzw.symm, hyz.symm⟩
    · exact ⟨w, x, hyw, hxz.symm, hyz, hzw, hwx, hxy⟩
    · exact ⟨x, w, hxz.symm, hyw, hyz.symm, hxy.symm, hwx.symm, hzw.symm⟩
    · exact ⟨x, y, hxz.symm, hyw.symm, hzw, hwx, hxy, hyz⟩
    · exact ⟨y, x, hyw.symm, hxz.symm, hzw.symm, hyz.symm, hxy.symm, hwx.symm⟩
    · exact ⟨y, z, hyw.symm, hxz, hwx, hxy, hyz, hzw⟩
    · exact ⟨z, y, hxz, hyw.symm, hwx.symm, hzw.symm, hyz.symm, hxy.symm⟩
  · obtain ⟨C, hC4, he, _⟩ := cycle_of_four_adj hab hbc hcd hda hac hbd
    exact ⟨C, hC4, (he s(a, b)).mpr (Or.inl rfl)⟩

private lemma expandVertex_iso_of_iso {G₀ : SimpleGraph W} {H₀ : SimpleGraph U} (e : G₀ ≃g H₀)
    {v₀ : W} {nbr₁ : Fin 3 → W} {nbr₂ : Fin 3 → U}
    (hinj₁ : Function.Injective nbr₁) (hN₁ : G₀.neighborSet v₀ = Set.range nbr₁)
    (hN₂ : H₀.neighborSet (e v₀) = Set.range nbr₂) :
    Nonempty (expandVertex G₀ v₀ nbr₁ ≃g expandVertex H₀ (e v₀) nbr₂) := by
  have hmem : ∀ i : Fin 3, ∃ j : Fin 3, nbr₂ j = e (nbr₁ i) := fun i ↦ by
    have hi : e (nbr₁ i) ∈ Set.range nbr₂ := by
      rw [← hN₂, mem_neighborSet, e.map_adj_iff, ← mem_neighborSet, hN₁]; exact ⟨i, rfl⟩
    exact hi
  choose f hf using hmem
  have hfinj : Function.Injective f := fun i j hij ↦
    hinj₁ (e.injective ((hf i).symm.trans (hij ▸ hf j)))
  let σ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective f ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  have hcomp : e ∘ nbr₁ = nbr₂ ∘ σ := funext fun i ↦ (hf i).symm
  exact ⟨(expandVertexIso e v₀ nbr₁).trans
    (hcomp ▸ expandVertexPerm H₀ (e v₀) nbr₂ σ)⟩

private lemma isCubic_card_four_iso_top [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h4 : Fintype.card V = 4) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  classical
  let e : V ≃ Fin 4 := Fintype.equivFinOfCardEq h4
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  simp only [top_adj, e.injective.ne_iff]
  refine ⟨fun huv ↦ ?_, fun huv ↦ huv.ne⟩
  have hsub : G.neighborFinset u ⊆ ({u}ᶜ : Finset V) := fun w hw ↦
    Finset.mem_compl.mpr (Finset.notMem_singleton.mpr ((mem_neighborFinset G u w).mp hw).ne.symm)
  have hcard : ({u}ᶜ : Finset V).card = (G.neighborFinset u).card := by
    rw [Finset.card_compl, Finset.card_singleton, h4, card_neighborFinset_eq_degree, hG.degree_eq u]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.le
  have hv : v ∈ G.neighborFinset u := heq.symm ▸ Finset.mem_compl.mpr
    (Finset.notMem_singleton.mpr huv.symm)
  exact (mem_neighborFinset G u v).mp hv

private lemma nbr_ne_self {G₀ : SimpleGraph W} {v₀ : W} {nbr : Fin 3 → W}
    (hN : G₀.neighborSet v₀ = Set.range nbr) (i : Fin 3) : nbr i ≠ v₀ := fun h ↦
  G₀.loopless.irrefl v₀
    (h ▸ (by rw [← mem_neighborSet, hN]; exact ⟨i, rfl⟩ : G₀.Adj v₀ (nbr i)))

end Helpers

/-! ### 2. Klee Ladders -/

section KleeLadders

variable {V W : Type*}

/-- The Klee ladder $KL_{2k+2}$ ($k \ge 1$): the $2 \times k$ grid $P_2 \square P_k$ together with
two adjacent end vertices `Sum.inr false` (joined to column `0`) and `Sum.inr true` (joined to
column `k - 1`). -/
def kleeLadderGraph (k : ℕ) : SimpleGraph ((Fin 2 × Fin k) ⊕ Bool) where
  Adj
    | Sum.inl p, Sum.inl q => (gridGraph k).Adj p q
    | Sum.inr b₁, Sum.inr b₂ => b₁ ≠ b₂
    | Sum.inl p, Sum.inr b => (b = false ∧ p.2.1 = 0) ∨ (b = true ∧ p.2.1 + 1 = k)
    | Sum.inr b, Sum.inl p => (b = false ∧ p.2.1 = 0) ∨ (b = true ∧ p.2.1 + 1 = k)
  symm := ⟨by rintro (p | b₁) (q | b₂) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x ↦ match x with
    | Sum.inl p => (gridGraph k).loopless.irrefl p
    | Sum.inr _ => (· rfl)⟩

lemma kleeLadderGraph_def (k : ℕ) : (kleeLadderGraph k).Adj = fun x y ↦ match x, y with
    | Sum.inl p, Sum.inl q => (gridGraph k).Adj p q
    | Sum.inr b₁, Sum.inr b₂ => b₁ ≠ b₂
    | Sum.inl p, Sum.inr b => (b = false ∧ p.2.1 = 0) ∨ (b = true ∧ p.2.1 + 1 = k)
    | Sum.inr b, Sum.inl p => (b = false ∧ p.2.1 = 0) ∨ (b = true ∧ p.2.1 + 1 = k) := by
  funext x y; rcases x with p | b₁ <;> rcases y with q | b₂ <;> rfl

@[simp] lemma kleeLadderGraph_adj_inl_inl (k : ℕ) (p q : Fin 2 × Fin k) :
    (kleeLadderGraph k).Adj (Sum.inl p) (Sum.inl q) ↔ (gridGraph k).Adj p q := Iff.rfl

@[simp] lemma kleeLadderGraph_adj_inr_inr (k : ℕ) (b₁ b₂ : Bool) :
    (kleeLadderGraph k).Adj (Sum.inr b₁) (Sum.inr b₂) ↔ b₁ ≠ b₂ := Iff.rfl

@[simp] lemma kleeLadderGraph_adj_inl_inr (k : ℕ) (p : Fin 2 × Fin k) (b : Bool) :
    (kleeLadderGraph k).Adj (Sum.inl p) (Sum.inr b) ↔
      (b = false ∧ p.2.1 = 0) ∨ (b = true ∧ p.2.1 + 1 = k) := Iff.rfl

@[simp] lemma kleeLadderGraph_adj_inr_inl (k : ℕ) (b : Bool) (p : Fin 2 × Fin k) :
    (kleeLadderGraph k).Adj (Sum.inr b) (Sum.inl p) ↔
      (b = false ∧ p.2.1 = 0) ∨ (b = true ∧ p.2.1 + 1 = k) := Iff.rfl

private def kleeLadderRev (k : ℕ) : kleeLadderGraph k ≃g kleeLadderGraph k where
  toEquiv :=
    { toFun := Sum.map (fun (r, j) ↦ (r, ⟨k - 1 - j.1, by omega⟩)) (!·)
      invFun := Sum.map (fun (r, j) ↦ (r, ⟨k - 1 - j.1, by omega⟩)) (!·)
      left_inv := fun x ↦ by
        rcases x with ⟨r, ⟨j, hj⟩⟩ | b
        · exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · simp
      right_inv := fun x ↦ by
        rcases x with ⟨r, ⟨j, hj⟩⟩ | b
        · exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · simp }
  map_rel_iff' := by
    rintro (⟨r₁, ⟨j₁, hj₁⟩⟩ | b₁) (⟨r₂, ⟨j₂, hj₂⟩⟩ | b₂)
    · simp only [Equiv.coe_fn_mk, Sum.map_inl, kleeLadderGraph_adj_inl_inl, gridGraph_adj]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
      · exact Or.inl ⟨h1, Fin.ext (by have := congrArg Fin.val h2; dsimp at this ⊢; omega)⟩
      · exact Or.inr ⟨h1, Or.inr (by omega)⟩
      · exact Or.inr ⟨h1, Or.inl (by omega)⟩
      · exact Or.inl ⟨h1, Fin.ext (by have := congrArg Fin.val h2; dsimp at this ⊢; omega)⟩
      · exact Or.inr ⟨h1, Or.inr (by omega)⟩
      · exact Or.inr ⟨h1, Or.inl (by omega)⟩
    · cases b₂ <;> simp <;> omega
    · cases b₁ <;> simp <;> omega
    · cases b₁ <;> cases b₂ <;> simp

/-- Explicit isomorphism between $KL_4$ (`kleeLadderGraph 1`) and the complete graph $K_4$. -/
def kleeLadder4IsoTop : kleeLadderGraph 1 ≃g (⊤ : SimpleGraph (Fin 4)) where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | Sum.inl (r, _) => if r = 0 then 0 else 1
        | Sum.inr false => 2
        | Sum.inr true => 3
      invFun := fun i ↦ match i with
        | ⟨0, _⟩ => Sum.inl (0, ⟨0, by omega⟩)
        | ⟨1, _⟩ => Sum.inl (1, ⟨0, by omega⟩)
        | ⟨2, _⟩ => Sum.inr false
        | ⟨3, _⟩ => Sum.inr true
      left_inv := fun x ↦ by
        rcases x with ⟨r, j⟩ | b
        · fin_cases r <;> fin_cases j <;> rfl
        · cases b <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  map_rel_iff' := by
    rintro (⟨r₁, j₁⟩ | b₁) (⟨r₂, j₂⟩ | b₂)
    · fin_cases r₁ <;> fin_cases j₁ <;> fin_cases r₂ <;> fin_cases j₂ <;> simp [gridGraph_adj]
    · fin_cases r₁ <;> fin_cases j₁ <;> cases b₂ <;> simp
    · cases b₁ <;> fin_cases r₂ <;> fin_cases j₂ <;> simp
    · cases b₁ <;> cases b₂ <;> simp

private def kleeLadderFalseNbr (k : ℕ) (hk : 1 ≤ k) : Fin 3 → (Fin 2 × Fin k) ⊕ Bool :=
  ![Sum.inl (0, ⟨0, by omega⟩), Sum.inl (1, ⟨0, by omega⟩), Sum.inr true]

private lemma kleeLadderFalseNbr_inj {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (kleeLadderFalseNbr k hk) := fun i j h ↦ by
  fin_cases i <;> fin_cases j <;> simp [kleeLadderFalseNbr] at h ⊢

private lemma kleeLadderGraph_neighborSet_false {k : ℕ} (hk : 1 ≤ k) :
    (kleeLadderGraph k).neighborSet (Sum.inr false) = Set.range (kleeLadderFalseNbr k hk) := by
  ext x; simp only [mem_neighborSet, Set.mem_range]
  rcases x with ⟨r, ⟨j, hj⟩⟩ | b
  · simp only [kleeLadderGraph_adj_inr_inl, true_and, reduceCtorEq, false_and, or_false]
    refine ⟨fun hj0 ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · fin_cases r
      · exact ⟨0, by simp [kleeLadderFalseNbr, hj0]⟩
      · exact ⟨1, by simp [kleeLadderFalseNbr, hj0]⟩
    · fin_cases i
      · dsimp [kleeLadderFalseNbr] at hi; cases hi; rfl
      · dsimp [kleeLadderFalseNbr] at hi; cases hi; rfl
      · dsimp [kleeLadderFalseNbr] at hi; cases hi
  · cases b
    · simp only [kleeLadderGraph_adj_inr_inr, ne_eq, not_true_eq_false, false_iff, not_exists]
      intro i; fin_cases i <;> simp [kleeLadderFalseNbr]
    · exact ⟨fun _ ↦ ⟨2, rfl⟩, fun _ ↦ by simp⟩

private def kleeLadderExpandIso {k : ℕ} (hk : 1 ≤ k) :
    kleeLadderGraph (k + 1) ≃g
      expandVertex (kleeLadderGraph k) (Sum.inr false) (kleeLadderFalseNbr k hk) where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | Sum.inl (r, j) =>
          if hj : j.1 = 0 then Sum.inr (if r = 0 then 0 else 1)
          else Sum.inl ⟨Sum.inl (r, ⟨j.1 - 1, by omega⟩), by simp⟩
        | Sum.inr false => Sum.inr 2
        | Sum.inr true => Sum.inl ⟨Sum.inr true, by simp⟩
      invFun := fun y ↦ match y with
        | Sum.inl ⟨Sum.inl (r, j), _⟩ => Sum.inl (r, ⟨j.1 + 1, by omega⟩)
        | Sum.inl ⟨Sum.inr false, h⟩ => (h rfl).elim
        | Sum.inl ⟨Sum.inr true, _⟩ => Sum.inr true
        | Sum.inr ⟨0, _⟩ => Sum.inl (0, ⟨0, by omega⟩)
        | Sum.inr ⟨1, _⟩ => Sum.inl (1, ⟨0, by omega⟩)
        | Sum.inr ⟨2, _⟩ => Sum.inr false
      left_inv := fun x ↦ by
        rcases x with ⟨r, ⟨j, hj⟩⟩ | b
        · by_cases h0 : j = 0
          · subst h0; fin_cases r <;> simp
          · simp only [h0, ↓reduceDIte]
            exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
        · cases b <;> rfl
      right_inv := fun y ↦ by
        rcases y with ⟨⟨r, ⟨j, hj⟩⟩ | b, hb⟩ | i
        · simp
        · cases b
          · exact (hb rfl).elim
          · rfl
        · fin_cases i <;> rfl }
  map_rel_iff' := by
    rintro (⟨r₁, ⟨j₁, hj₁⟩⟩ | b₁) (⟨r₂, ⟨j₂, hj₂⟩⟩ | b₂)
    · by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0
      · subst h1; subst h2
        fin_cases r₁ <;> fin_cases r₂ <;> simp [gridGraph_adj]
      · subst h1
        have hj : (j₂ - 1 = 0) ↔ (1 = j₂) := by omega
        fin_cases r₁ <;> fin_cases r₂ <;> simp [h2, kleeLadderFalseNbr, gridGraph_adj, hj]
      · subst h2
        have hj : (j₁ - 1 = 0) ↔ (1 = j₁) := by omega
        fin_cases r₁ <;> fin_cases r₂ <;> simp [h1, kleeLadderFalseNbr, gridGraph_adj, hj]
      · simp only [Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, expandVertex_adj_inl_inl,
          kleeLadderGraph_adj_inl_inl, gridGraph_adj]
        constructor <;> rintro (⟨hr, hj⟩ | ⟨hr, hj | hj⟩)
        · exact Or.inl ⟨hr, Fin.ext (by have := congrArg Fin.val hj; dsimp at this ⊢; omega)⟩
        · exact Or.inr ⟨hr, Or.inl (by omega)⟩
        · exact Or.inr ⟨hr, Or.inr (by omega)⟩
        · exact Or.inl ⟨hr, Fin.ext (by have := congrArg Fin.val hj; dsimp at this ⊢; omega)⟩
        · exact Or.inr ⟨hr, Or.inl (by omega)⟩
        · exact Or.inr ⟨hr, Or.inr (by omega)⟩
    · cases b₂
      · by_cases h1 : j₁ = 0
        · subst h1; fin_cases r₁ <;> simp
        · simp [h1, kleeLadderFalseNbr]
      · by_cases h1 : j₁ = 0
        · subst h1; fin_cases r₁ <;> (simp [kleeLadderFalseNbr]; omega)
        · simp only [Equiv.coe_fn_mk, h1, ↓reduceDIte, expandVertex_adj_inl_inl,
            kleeLadderGraph_adj_inl_inr, reduceCtorEq, false_and, true_and, false_or]
          omega
    · cases b₁
      · by_cases h2 : j₂ = 0
        · subst h2; fin_cases r₂ <;> simp
        · simp [h2, kleeLadderFalseNbr]
      · by_cases h2 : j₂ = 0
        · subst h2; fin_cases r₂ <;> (simp [kleeLadderFalseNbr]; omega)
        · simp only [Equiv.coe_fn_mk, h2, ↓reduceDIte, expandVertex_adj_inl_inl,
            kleeLadderGraph_adj_inr_inl, reduceCtorEq, false_and, true_and, false_or]
          omega
    · cases b₁ <;> cases b₂ <;> simp [kleeLadderFalseNbr]

/-- For every `k ≥ 1`, $KL_{2(k+1)+2}$ is obtained from $KL_{2k+2}$ by expanding `Sum.inr false`
into a triangle. -/
theorem isTriangleExpansion_kleeLadderGraph {k : ℕ} (hk : 1 ≤ k) :
    IsTriangleExpansion (kleeLadderGraph k) (kleeLadderGraph (k + 1)) :=
  ⟨Sum.inr false, kleeLadderFalseNbr k hk, kleeLadderFalseNbr_inj hk,
    kleeLadderGraph_neighborSet_false hk, ⟨kleeLadderExpandIso hk⟩⟩

/-- Every Klee ladder $KL_{2k+2}$ ($k \ge 1$) is a Klee-graph. -/
theorem isKleeGraph_kleeLadderGraph {k : ℕ} (hk : 1 ≤ k) : IsKleeGraph (kleeLadderGraph k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact (iso_isKleeGraph_iff kleeLadder4IsoTop).mpr isKleeGraph_top_fin4
    · exact (ih (by omega)).expand (isTriangleExpansion_kleeLadderGraph (by omega))

/-- A graph `G` is a Klee ladder if it is isomorphic to `kleeLadderGraph k` for some `k ≥ 1`. -/
def IsKleeLadder (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g kleeLadderGraph k)

lemma isKleeLadder_def (G : SimpleGraph V) :
    IsKleeLadder G = ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g kleeLadderGraph k) :=
  propext Iff.rfl

@[simp, grind =] lemma isKleeLadder_iff (G : SimpleGraph V) :
    IsKleeLadder G ↔ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃g kleeLadderGraph k) := Iff.rfl

/-- Graph isomorphisms preserve `IsKleeLadder`. -/
lemma iso_isKleeLadder_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsKleeLadder G ↔ IsKleeLadder H :=
  ⟨fun ⟨k, hk, ⟨φ⟩⟩ ↦ ⟨k, hk, ⟨e.symm.trans φ⟩⟩, fun ⟨k, hk, ⟨φ⟩⟩ ↦ ⟨k, hk, ⟨e.trans φ⟩⟩⟩

/-- Every Klee ladder is a Klee-graph. -/
theorem IsKleeLadder.isKleeGraph [Fintype V] {G : SimpleGraph V} (hG : IsKleeLadder G) :
    IsKleeGraph G :=
  let ⟨_, hk, ⟨φ⟩⟩ := hG; (iso_isKleeGraph_iff φ).mpr (isKleeGraph_kleeLadderGraph hk)

/-- For every `k ≥ 2`, `kleeLadderGraph k` contains a 4-cycle completely contained in the
$P_2 \square P_k$ grid (avoiding both end vertices `Sum.inr false` and `Sum.inr true`). -/
theorem kleeLadderGraph_has_fourCycle_in_grid {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : SimpleCycle (kleeLadderGraph k),
      C.length = 4 ∧ ∀ v ∈ cycleVerts C, ∃ p, v = Sum.inl p := by
  let a : (Fin 2 × Fin k) ⊕ Bool := Sum.inl (0, ⟨0, by omega⟩)
  let b : (Fin 2 × Fin k) ⊕ Bool := Sum.inl (1, ⟨0, by omega⟩)
  let c : (Fin 2 × Fin k) ⊕ Bool := Sum.inl (1, ⟨1, by omega⟩)
  let d : (Fin 2 × Fin k) ⊕ Bool := Sum.inl (0, ⟨1, by omega⟩)
  obtain ⟨C, hC4, _, hCv⟩ := cycle_of_four_adj (G := kleeLadderGraph k) (a := a) (b := b)
    (c := c) (d := d)
    (by simp [a, b, gridGraph_adj]) (by simp [b, c, gridGraph_adj])
    (by simp [c, d, gridGraph_adj]) (by simp [d, a, gridGraph_adj])
    (by simp [a, c]) (by simp [b, d])
  refine ⟨C, hC4, fun v hv ↦ ?_⟩
  rw [hCv] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

end KleeLadders

/-! ### 3. Unique Perfect Matching and Failure of Circuit-Hitting -/

section UniquePM

private def zigzagRow (j : ℕ) : Fin 2 := if j % 2 = 0 then 0 else 1

private lemma zigzagRow_succ (j : ℕ) : zigzagRow (j + 1) = 1 - zigzagRow j := by
  unfold zigzagRow; split_ifs with h1 h2 <;> first | decide | omega

private lemma zigzagRow_ne_one_sub (j : ℕ) : zigzagRow j ≠ 1 - zigzagRow j := by
  unfold zigzagRow; split_ifs <;> decide

private def zigzagPartner (k : ℕ) (hk : 1 ≤ k) :
    (Fin 2 × Fin k) ⊕ Bool → (Fin 2 × Fin k) ⊕ Bool
  | Sum.inr false => Sum.inl (0, ⟨0, by omega⟩)
  | Sum.inr true => Sum.inl (1 - zigzagRow (k - 1), ⟨k - 1, by omega⟩)
  | Sum.inl (r, j) =>
    if r = zigzagRow j.1 then
      if j.1 = 0 then Sum.inr false else Sum.inl (r, ⟨j.1 - 1, by omega⟩)
    else
      if hj : j.1 + 1 < k then Sum.inl (r, ⟨j.1 + 1, hj⟩) else Sum.inr true

private lemma zigzagPartner_adj {k : ℕ} (hk : 1 ≤ k) (v : (Fin 2 × Fin k) ⊕ Bool) :
    (kleeLadderGraph k).Adj v (zigzagPartner k hk v) := by
  rcases v with ⟨r, ⟨j, hj⟩⟩ | b
  · dsimp only [zigzagPartner]; split_ifs with h1 h2 h3
    · simp [h2]
    · simp [gridGraph_adj]; omega
    · simp [gridGraph_adj]
    · simp; omega
  · cases b
    · simp [zigzagPartner]
    · simp [zigzagPartner]; omega

private lemma zigzagPartner_invol {k : ℕ} (hk : 1 ≤ k) (v : (Fin 2 × Fin k) ⊕ Bool) :
    zigzagPartner k hk (zigzagPartner k hk v) = v := by
  rcases v with ⟨r, ⟨j, hj⟩⟩ | b
  · by_cases hr : r = zigzagRow j
    · by_cases h0 : j = 0
      · subst h0; simp [zigzagPartner, hr, zigzagRow]
      · have hne : r ≠ zigzagRow (j - 1) := by
          rw [hr, show j = (j - 1) + 1 by omega, zigzagRow_succ]
          exact (zigzagRow_ne_one_sub _).symm
        have hstep : zigzagPartner k hk (Sum.inl (r, ⟨j, hj⟩)) =
            Sum.inl (r, ⟨j - 1, by omega⟩) := by simp [zigzagPartner, hr, h0]
        rw [hstep]
        simp only [zigzagPartner, hne, ↓reduceIte, show j - 1 + 1 < k by omega, ↓reduceDIte]
        exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
    · by_cases hjk : j + 1 < k
      · have heq : r = zigzagRow (j + 1) := by
          rw [zigzagRow_succ]; revert hr; generalize zigzagRow j = r₀
          fin_cases r <;> fin_cases r₀ <;> simp
        have hstep : zigzagPartner k hk (Sum.inl (r, ⟨j, hj⟩)) =
            Sum.inl (r, ⟨j + 1, hjk⟩) := by simp [zigzagPartner, hr, hjk]
        rw [hstep]
        simp [zigzagPartner, heq]
      · have hjm : j = k - 1 := by omega
        subst hjm
        have heq : 1 - zigzagRow (k - 1) = r := by
          revert hr; generalize zigzagRow (k - 1) = r₀
          fin_cases r <;> fin_cases r₀ <;> simp
        have hstep : zigzagPartner k hk (Sum.inl (r, ⟨k - 1, hj⟩)) = Sum.inr true := by
          simp [zigzagPartner, hr, hjk]
        rw [hstep]; simp [zigzagPartner, heq]
  · cases b
    · simp [zigzagPartner, zigzagRow]
    · have hne : 1 - zigzagRow (k - 1) ≠ zigzagRow (k - 1) := (zigzagRow_ne_one_sub _).symm
      simp [zigzagPartner, hne, show ¬ k - 1 + 1 < k by omega]

/-- In the Klee ladder $KL_{2k+2}$ ($k \ge 1$), the end-triangle edge joining `Sum.inr false` to
`Sum.inl (0, 0)` belongs to a unique perfect matching. -/
theorem kleeLadderGraph_unique_pm_containing_end_edge {k : ℕ} (hk : 1 ≤ k) :
    ∃! M : Set (Sym2 ((Fin 2 × Fin k) ⊕ Bool)),
      IsPerfectMatchingSet (kleeLadderGraph k) M ∧
        s(Sum.inr false, Sum.inl (0, ⟨0, by omega⟩)) ∈ M := by
  let p := zigzagPartner k hk
  let M₀ : Set (Sym2 ((Fin 2 × Fin k) ⊕ Bool)) := {e | ∃ v, e = s(v, p v)}
  refine ⟨M₀, ⟨isPerfectMatchingSet_of_invol p (zigzagPartner_adj hk) (zigzagPartner_invol hk),
    ⟨Sum.inr false, rfl⟩⟩, fun M ⟨hM, heM⟩ ↦ ?_⟩
  have hcol : ∀ j : ℕ, ∀ hj : j < k,
      s(Sum.inl (zigzagRow j, ⟨j, hj⟩), p (Sum.inl (zigzagRow j, ⟨j, hj⟩))) ∈ M ∧
      s(Sum.inl (1 - zigzagRow j, ⟨j, hj⟩), p (Sum.inl (1 - zigzagRow j, ⟨j, hj⟩))) ∈ M := by
    intro j; induction j with
    | zero =>
      intro hj
      have h1 : s(Sum.inl (zigzagRow 0, ⟨0, hj⟩), p (Sum.inl (zigzagRow 0, ⟨0, hj⟩))) ∈ M := by
        simp only [p, zigzagPartner, zigzagRow, ↓reduceIte]; exact Sym2.eq_swap ▸ heM
      refine ⟨h1, ?_⟩
      obtain ⟨w, hw, _⟩ := hM.2 (Sum.inl (1, ⟨0, hj⟩))
      have hadj : (kleeLadderGraph k).Adj (Sum.inl (1, ⟨0, hj⟩)) w := hM.1 hw
      have hw_eq : w = p (Sum.inl (1, ⟨0, hj⟩)) := by
        rcases w with ⟨r', ⟨j', hj'⟩⟩ | b
        · simp only [kleeLadderGraph_adj_inl_inl, gridGraph_adj] at hadj
          rcases hadj with ⟨hr', hj0⟩ | ⟨hr', hj1 | hj1⟩
          · have hr0 : r' = 0 := by fin_cases r' <;> simp_all
            subst hr0; have hj'0 : j' = 0 := (congrArg Fin.val hj0).symm; subst hj'0
            have := hM.eq_of_mem_left (Sym2.eq_swap ▸ hw) (Sym2.eq_swap ▸ heM)
            cases this
          · have hlt : 0 + 1 < k := by omega
            simp only [p, zigzagPartner, zigzagRow, hlt, ↓reduceDIte]
            exact congrArg Sum.inl (Prod.ext hr'.symm (Fin.ext (by dsimp; omega)))
          · omega
        · cases b
          · have := hM.eq_of_mem_left (Sym2.eq_swap ▸ hw) heM
            have h01 : (1 : Fin 2) = 0 := congrArg Prod.fst (Sum.inl.inj this)
            exact absurd h01 (by decide)
          · simp only [kleeLadderGraph_adj_inl_inr, reduceCtorEq, false_and, true_and,
              false_or] at hadj
            simp [p, zigzagPartner, zigzagRow, show ¬ 0 + 1 < k by omega]
      simpa [zigzagRow, ← hw_eq] using hw
    | succ m ih =>
      intro hmk
      obtain ⟨ih₁, ih₂⟩ := ih (by omega)
      have hne_m : 1 - zigzagRow m ≠ zigzagRow m := (zigzagRow_ne_one_sub m).symm
      have hstep_m : s(Sum.inl (1 - zigzagRow m, ⟨m, by omega⟩),
          Sum.inl (1 - zigzagRow m, ⟨m + 1, hmk⟩)) ∈ M := by
        simpa [p, zigzagPartner, hne_m, hmk] using ih₂
      have h1 : s(Sum.inl (zigzagRow (m + 1), ⟨m + 1, hmk⟩),
          p (Sum.inl (zigzagRow (m + 1), ⟨m + 1, hmk⟩))) ∈ M := by
        simp only [p, zigzagPartner, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel, zigzagRow_succ]
        exact Sym2.eq_swap ▸ hstep_m
      refine ⟨h1, ?_⟩
      let r₁ : Fin 2 := 1 - zigzagRow (m + 1)
      have hr₁_eq : r₁ = zigzagRow m := by
        dsimp only [r₁]; rw [zigzagRow_succ]; generalize zigzagRow m = r₀; fin_cases r₀ <;> rfl
      have hr₁_ne : r₁ ≠ zigzagRow (m + 1) := (zigzagRow_ne_one_sub (m + 1)).symm
      obtain ⟨w, hw, _⟩ := hM.2 (Sum.inl (r₁, ⟨m + 1, hmk⟩))
      have hadj : (kleeLadderGraph k).Adj (Sum.inl (r₁, ⟨m + 1, hmk⟩)) w := hM.1 hw
      have hw_eq : w = p (Sum.inl (r₁, ⟨m + 1, hmk⟩)) := by
        rcases w with ⟨r', ⟨j', hj'⟩⟩ | b
        · simp only [kleeLadderGraph_adj_inl_inl, gridGraph_adj] at hadj
          rcases hadj with ⟨hr', hj'eq⟩ | ⟨hr', hj1 | hj1⟩
          · have hr'eq : r' = zigzagRow (m + 1) := by
              have hfin2 : ∀ a b c : Fin 2, a ≠ b → a ≠ c → c = b := by decide
              exact hfin2 r₁ (zigzagRow (m + 1)) r' hr₁_ne hr'
            subst hr'eq
            have hj'm : j' = m + 1 := (congrArg Fin.val hj'eq).symm; subst hj'm
            have heq := hM.eq_of_mem_left (Sym2.eq_swap ▸ hw) h1
            simp only [p, zigzagPartner, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel] at heq
            have hval := congrArg (fun x : Fin 2 × Fin k ↦ x.2.1) (Sum.inl.inj heq)
            dsimp at hval; omega
          · have hlt : m + 1 + 1 < k := by omega
            simp only [p, zigzagPartner, hr₁_ne, ↓reduceIte, hlt, ↓reduceDIte]
            exact congrArg Sum.inl (Prod.ext hr'.symm (Fin.ext (by dsimp; omega)))
          · have hj'm : j' = m := by omega
            subst hj'm; subst hr'
            have heq := hM.eq_of_mem_left (Sym2.eq_swap ▸ hw) (hr₁_eq ▸ ih₁)
            by_cases hm0 : j' = 0
            · subst hm0; simp [p, zigzagPartner, hr₁_eq] at heq
            · simp only [p, zigzagPartner, hr₁_eq, ↓reduceIte, hm0] at heq
              have hval := congrArg (fun x : Fin 2 × Fin k ↦ x.2.1) (Sum.inl.inj heq)
              dsimp at hval; omega
        · cases b
          · simp at hadj
          · simp only [kleeLadderGraph_adj_inl_inr, reduceCtorEq, false_and, true_and,
              false_or] at hadj
            simp [p, zigzagPartner, hr₁_ne, show ¬ m + 1 + 1 < k by omega]
      exact hw_eq ▸ hw
  have hall : ∀ v : (Fin 2 × Fin k) ⊕ Bool, s(v, p v) ∈ M := fun v ↦ by
    rcases v with ⟨r, ⟨j, hj⟩⟩ | b
    · by_cases hr : r = zigzagRow j
      · exact hr ▸ (hcol j hj).1
      · have hr' : r = 1 - zigzagRow j := by
          revert hr; generalize zigzagRow j = r₀; fin_cases r <;> fin_cases r₀ <;> simp
        exact hr' ▸ (hcol j hj).2
    · cases b
      · exact heM
      · have hne_last : 1 - zigzagRow (k - 1) ≠ zigzagRow (k - 1) := (zigzagRow_ne_one_sub _).symm
        have hlast := (hcol (k - 1) (by omega)).2
        simpa [p, zigzagPartner, hne_last, show ¬ k - 1 + 1 < k by omega, Sym2.eq_swap] using hlast
  ext e; induction e using Sym2.inductionOn with
  | _ u v =>
    refine ⟨fun huv ↦ ⟨u, by rw [hM.eq_of_mem_left huv (hall u)]⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    rcases Sym2.eq_iff.mp hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hall u
    · exact Sym2.eq_swap ▸ hall v

/-- Every Klee ladder $KL_{2k+2}$ ($k \ge 1$) has an edge belonging to a unique perfect matching. -/
theorem kleeLadderGraph_exists_edge_unique_pm {k : ℕ} (hk : 1 ≤ k) :
    ∃ e ∈ (kleeLadderGraph k).edgeSet,
      ∃! M : Set (Sym2 ((Fin 2 × Fin k) ⊕ Bool)),
        IsPerfectMatchingSet (kleeLadderGraph k) M ∧ e ∈ M :=
  ⟨s(Sum.inr false, Sum.inl (0, ⟨0, by omega⟩)), by simp,
    kleeLadderGraph_unique_pm_containing_end_edge hk⟩

/-- No Klee ladder $KL_{2k+2}$ ($k \ge 1$) satisfies `HasCircuitHitting`. -/
theorem not_hasCircuitHitting_kleeLadderGraph {k : ℕ} (hk : 1 ≤ k) :
    ¬ HasCircuitHitting (kleeLadderGraph k) := by
  let N := 2 * k - 1
  have hN3 : N + 3 = 2 * k + 2 := by omega
  let toF : Fin (N + 3) → (Fin 2 × Fin k) ⊕ Bool := fun t ↦
    if t.1 = 0 then Sum.inr false
    else if ht : t.1 < 2 * k + 1 then
      let j : ℕ := (t.1 - 1) / 2
      if (t.1 - 1) % 2 = 0 then Sum.inl (1 - zigzagRow j, ⟨j, by omega⟩)
      else Sum.inl (zigzagRow j, ⟨j, by omega⟩)
    else Sum.inr true
  let invF : (Fin 2 × Fin k) ⊕ Bool → Fin (N + 3) := fun v ↦ match v with
    | Sum.inr false => ⟨0, by omega⟩
    | Sum.inr true => ⟨2 * k + 1, by omega⟩
    | Sum.inl (r, j) =>
      if r = zigzagRow j.1 then ⟨2 * j.1 + 2, by omega⟩ else ⟨2 * j.1 + 1, by omega⟩
  let φ : Fin (N + 3) ≃ (Fin 2 × Fin k) ⊕ Bool :=
    { toFun := toF, invFun := invF
      left_inv := fun ⟨t, ht⟩ ↦ Fin.ext (by
        by_cases h0 : t = 0
        · subst h0; simp [toF, invF]
        · by_cases hlt : t < 2 * k + 1
          · by_cases hpar : (t - 1) % 2 = 0
            · have hne : 1 - zigzagRow ((t - 1) / 2) ≠ zigzagRow ((t - 1) / 2) :=
                (zigzagRow_ne_one_sub _).symm
              simp only [toF, invF, h0, ↓reduceIte, hlt, ↓reduceDIte, hpar, hne]; omega
            · simp only [toF, invF, h0, ↓reduceIte, hlt, ↓reduceDIte, hpar]; omega
          · simp only [toF, invF, h0, ↓reduceIte, hlt, ↓reduceDIte]; omega)
      right_inv := fun v ↦ by
        rcases v with ⟨r, ⟨j, hj⟩⟩ | b
        · by_cases hr : r = zigzagRow j
          · simp only [invF, toF, hr, ↓reduceIte, show 2 * j + 2 ≠ 0 by omega,
              show 2 * j + 2 < 2 * k + 1 by omega, ↓reduceDIte,
              show (2 * j + 2 - 1) % 2 ≠ 0 by omega,
              show (2 * j + 2 - 1) / 2 = j by omega]
          · have hr' : 1 - zigzagRow j = r := by
              revert hr; generalize zigzagRow j = r₀; fin_cases r <;> fin_cases r₀ <;> simp
            simp only [invF, toF, hr, ↓reduceIte, show 2 * j + 1 ≠ 0 by omega,
              show 2 * j + 1 < 2 * k + 1 by omega, ↓reduceDIte,
              show (2 * j + 1 - 1) % 2 = 0 by omega,
              show (2 * j + 1 - 1) / 2 = j by omega, hr']
        · cases b
          · simp [invF, toF]
          · simp [invF, toF] }
  have hadj : ∀ t : Fin (N + 3), (kleeLadderGraph k).Adj (φ t) (φ (t + 1)) :=
    forall_succ_adj_of_nat (N := N + 1) φ (fun t ht ↦ by
      by_cases h0 : t = 0
      · subst h0; simp [φ, toF, zigzagRow, show 1 ≤ 2 * k by omega]
      · by_cases hlt1 : t + 1 < 2 * k + 1
        · have hlt0 : t < 2 * k + 1 := by omega
          by_cases hpar : (t - 1) % 2 = 0
          · have hpar1 : (t + 1 - 1) % 2 ≠ 0 := by omega
            have hdiv : (t + 1 - 1) / 2 = (t - 1) / 2 := by omega
            simp only [φ, toF, Equiv.coe_fn_mk, h0, ↓reduceIte, hlt0, hlt1, ↓reduceDIte,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, hpar, hpar1, hdiv,
              kleeLadderGraph_adj_inl_inl]
            rw [gridGraph_adj]; exact Or.inl ⟨(zigzagRow_ne_one_sub _).symm, rfl⟩
          · have hpar1 : (t + 1 - 1) % 2 = 0 := by omega
            have hdiv : (t + 1 - 1) / 2 = (t - 1) / 2 + 1 := by omega
            have hrow : 1 - zigzagRow ((t - 1) / 2 + 1) = zigzagRow ((t - 1) / 2) := by
              rw [zigzagRow_succ]; generalize zigzagRow ((t - 1) / 2) = r₀; fin_cases r₀ <;> rfl
            simp only [φ, toF, Equiv.coe_fn_mk, h0, ↓reduceIte, hlt0, hlt1, ↓reduceDIte,
              Nat.add_eq_zero_iff, one_ne_zero, and_false, hpar, hpar1, hdiv, hrow,
              kleeLadderGraph_adj_inl_inl]
            rw [gridGraph_adj]; exact Or.inr ⟨rfl, Or.inl rfl⟩
        · have ht2k : t = 2 * k := by omega
          subst ht2k
          simp only [φ, toF, Equiv.coe_fn_mk, show 2 * k ≠ 0 by omega,
            show 2 * k < 2 * k + 1 by omega, show ¬ 2 * k + 1 < 2 * k + 1 by omega,
            show 2 * k + 1 ≠ 0 by omega, show (2 * k - 1) % 2 ≠ 0 by omega, ↓reduceIte,
            ↓reduceDIte, kleeLadderGraph_adj_inl_inr]
          right; exact ⟨trivial, by omega⟩)
      (by
        simp only [φ, toF, Equiv.coe_fn_mk, show N + 1 + 1 = 2 * k + 1 by omega,
          show 2 * k + 1 ≠ 0 by omega, show ¬ 2 * k + 1 < 2 * k + 1 by omega,
          ↓reduceIte, ↓reduceDIte, kleeLadderGraph_adj_inr_inr]
        decide)
  obtain ⟨C, M₁, hM₁, hC_eq, _, hM₁_mem⟩ :=
    isPerfectMatchingSet_of_hamiltonian_bij (isKleeGraph_kleeLadderGraph hk).isCubic φ hadj
  let e₀ : Sym2 ((Fin 2 × Fin k) ⊕ Bool) := s(Sum.inr false, Sum.inl (0, ⟨0, by omega⟩))
  have he₀_off : ¬ (cycleGraph (N + 3)).Adj (φ.symm (Sum.inr false))
      (φ.symm (Sum.inl (0, ⟨0, by omega⟩))) :=
    not_cyc_adj_of_lt (N := N + 1) φ (a := 0) (b := 2) (by rfl)
      (by simp [φ, invF, zigzagRow]) (by omega) (Or.inl (by omega))
  have he₀_M₁ : e₀ ∈ M₁ := (hM₁_mem _ _).mpr ⟨by simp, he₀_off⟩
  intro hhit
  obtain ⟨M, hM, he₀_M, hMhit⟩ :=
    hhit e₀ (by simp [e₀]) {C} (Set.pairwise_singleton C _)
  have hMeq : M = M₁ := (kleeLadderGraph_unique_pm_containing_end_edge hk).unique
    ⟨hM, he₀_M⟩ ⟨hM₁, he₀_M₁⟩
  obtain ⟨f, hfM, hfC⟩ := hMhit C rfl
  have hfC' : f ∈ (kleeLadderGraph k).edgeSet \ M₁ := hC_eq ▸ hfC
  exact hfC'.2 (hMeq ▸ hfM)

/-- No Klee ladder satisfies `HasCircuitHitting`. -/
theorem IsKleeLadder.not_hasCircuitHitting {V : Type*} {G : SimpleGraph V}
    (hG : IsKleeLadder G) : ¬ HasCircuitHitting G := by
  obtain ⟨k, hk, ⟨φ⟩⟩ := hG
  rw [iso_hasCircuitHitting_iff φ]
  exact not_hasCircuitHitting_kleeLadderGraph hk

end UniquePM

/-! ### 4. Uniqueness of $KL_6$, $KL_8$, and 6-Vertex Cubic Classification -/

section SmallOrders

variable {V : Type*}

private def triPrismGraph : SimpleGraph (Fin 3 × Bool) where
  Adj p q := (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, h2.symm⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, _⟩ ↦ h1 rfl) (fun ⟨_, h2⟩ ↦ h2 rfl)⟩

private def kl6IsoTriPrism : kleeLadderGraph 2 ≃g triPrismGraph where
  toEquiv :=
    { toFun := fun x ↦ match x with
        | Sum.inr b => (0, b)
        | Sum.inl (r, j) => (if r = 0 then 1 else 2, j.1 ≠ 0)
      invFun := fun (i, b) ↦ match i with
        | ⟨0, _⟩ => Sum.inr b
        | ⟨1, _⟩ => Sum.inl (0, if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
        | ⟨2, _⟩ => Sum.inl (1, if b then ⟨1, by omega⟩ else ⟨0, by omega⟩)
      left_inv := fun x ↦ by
        rcases x with ⟨r, j⟩ | b
        · fin_cases r <;> fin_cases j <;> rfl
        · cases b <;> rfl
      right_inv := fun ⟨i, b⟩ ↦ by fin_cases i <;> cases b <;> rfl }
  map_rel_iff' := by
    rintro (⟨r₁, j₁⟩ | b₁) (⟨r₂, j₂⟩ | b₂)
    · fin_cases r₁ <;> fin_cases j₁ <;> fin_cases r₂ <;> fin_cases j₂ <;>
        simp [triPrismGraph, gridGraph_adj]
    · fin_cases r₁ <;> fin_cases j₁ <;> cases b₂ <;> simp [triPrismGraph]
    · cases b₁ <;> fin_cases r₂ <;> fin_cases j₂ <;> simp [triPrismGraph]
    · cases b₁ <;> cases b₂ <;> simp [triPrismGraph]

private def triPrismAut (σ : Equiv.Perm (Fin 3)) (flip : Bool) :
    triPrismGraph ≃g triPrismGraph where
  toEquiv :=
    { toFun := fun (i, b) ↦ (σ i, xor b flip)
      invFun := fun (i, b) ↦ (σ.symm i, xor b flip)
      left_inv := fun ⟨i, b⟩ ↦ by cases b <;> cases flip <;> simp
      right_inv := fun ⟨i, b⟩ ↦ by cases b <;> cases flip <;> simp }
  map_rel_iff' := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    cases b₁ <;> cases b₂ <;> cases flip <;> simp [triPrismGraph, σ.injective.eq_iff]

/-- Every Klee-graph on 6 vertices is isomorphic to $KL_6$ (`kleeLadderGraph 2`). -/
theorem isKleeGraph_card_six_iso_kleeLadder2 [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) (h6 : Fintype.card V = 6) :
    Nonempty (G ≃g kleeLadderGraph 2) := by
  rcases isKleeGraph_iff.mp hG with hφ | ⟨m, G₀, hG₀, hexp⟩
  · obtain ⟨φ⟩ := hφ; have := Fintype.card_congr φ.toEquiv; rw [Fintype.card_fin] at this; omega
  · have hm : m = 4 := by have := hexp.card_eq; rw [Fintype.card_fin] at this; omega
    subst hm
    obtain ⟨e₀⟩ := isCubic_card_four_iso_top hG₀.isCubic (Fintype.card_fin 4)
    obtain ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ := hexp
    let σ : Equiv.Perm (Fin 4) := Equiv.swap (e₀ v₀) (kleeLadder4IsoTop (Sum.inr false))
    let eTop : (⊤ : SimpleGraph (Fin 4)) ≃g (⊤ : SimpleGraph (Fin 4)) :=
      ⟨σ, fun {_ _} ↦ by simp [σ.injective.ne_iff]⟩
    let e₁ : G₀ ≃g kleeLadderGraph 1 := (e₀.trans eTop).trans kleeLadder4IsoTop.symm
    have he₁v : e₁ v₀ = Sum.inr false := by simp [e₁, eTop, σ]
    obtain ⟨ψ⟩ := expandVertex_iso_of_iso e₁ hinj hN
      (he₁v ▸ kleeLadderGraph_neighborSet_false (k := 1) le_rfl)
    exact ⟨φ.trans (ψ.trans ((he₁v ▸ kleeLadderExpandIso (k := 1) le_rfl).symm))⟩

/-- Every Klee-graph on 8 vertices is isomorphic to $KL_8$ (`kleeLadderGraph 3`). -/
theorem isKleeGraph_card_eight_iso_kleeLadder3 [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) (h8 : Fintype.card V = 8) :
    Nonempty (G ≃g kleeLadderGraph 3) := by
  rcases isKleeGraph_iff.mp hG with hφ | ⟨m, G₀, hG₀, hexp⟩
  · obtain ⟨φ⟩ := hφ; have := Fintype.card_congr φ.toEquiv; rw [Fintype.card_fin] at this; omega
  · have hm : m = 6 := by have := hexp.card_eq; rw [Fintype.card_fin] at this; omega
    subst hm
    obtain ⟨e₀⟩ := isKleeGraph_card_six_iso_kleeLadder2 hG₀ (Fintype.card_fin 6)
    obtain ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ := hexp
    let p := kl6IsoTriPrism (e₀ v₀)
    let e₁ : G₀ ≃g kleeLadderGraph 2 :=
      ((e₀.trans kl6IsoTriPrism).trans (triPrismAut (Equiv.swap p.1 0) p.2)).trans
        kl6IsoTriPrism.symm
    have he₁v : e₁ v₀ = Sum.inr false := by
      change kl6IsoTriPrism.symm (Equiv.swap p.1 0 p.1, xor p.2 p.2) = Sum.inr false
      simp [kl6IsoTriPrism]
    obtain ⟨ψ⟩ := expandVertex_iso_of_iso e₁ hinj hN
      (he₁v ▸ kleeLadderGraph_neighborSet_false (k := 2) (by omega))
    exact ⟨φ.trans (ψ.trans ((he₁v ▸ kleeLadderExpandIso (k := 2) (by omega)).symm))⟩

/-- Every cyclically 3-edge-connected cubic graph on 6 vertices is either a Klee-graph (hence
isomorphic to $KL_6$) or isomorphic to $K_{3,3}$. -/
theorem isKleeGraph_or_iso_K33_of_isCubic_card_six [Fintype V] {G : SimpleGraph V}
    (hG : IsCubic G) (h3 : IsCyclicallyEdgeConnected G 3) (h6 : Fintype.card V = 6) :
    IsKleeGraph G ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  by_cases htri : ∃ T : SimpleCycle G, T.length = 3
  · left
    obtain ⟨T, hT⟩ := htri
    obtain ⟨v', v'', hv'_inj, _, _, hv''_adj, hv'v''_adj, _, _⟩ :=
      hG.exists_triangle_threeCut_endpoints h3 (by omega) hT
    obtain ⟨G₀, hexp⟩ := hG.exists_isTriangleExpansion_of_triangle
      (t := fun i ↦ (v'' i).1) (w := fun i ↦ (v' i).1) hv''_adj
      (Subtype.val_injective.comp hv'_inj)
      (fun i j h ↦ (v' j).2 (h ▸ (v'' i).2))
      (fun i ↦ (hv'v''_adj i).symm)
    classical
    have hcard₀ : Fintype.card (Option {v : V // v ∉ Set.range fun i ↦ (v'' i).1}) = 4 := by
      have := hexp.card_eq; omega
    obtain ⟨e₀⟩ := isCubic_card_four_iso_top (hexp.isCubic_iff.mpr hG) hcard₀
    exact ((iso_isKleeGraph_iff e₀).mpr isKleeGraph_top_fin4).expand hexp
  · push Not at htri
    exact Or.inr
      (exists_iso_completeBipartiteGraph_fin3_of_isCubic_card_six_triangleFree hG h6 htri)

end SmallOrders

/-! ### 5. Four-Cycles and Two-Triangle Structure of Klee-Graphs -/

section TwoTriangleStructure

variable {V W : Type*}

private lemma gridGraph_no_triangle {k : ℕ} {p q r : Fin 2 × Fin k}
    (hpq : (gridGraph k).Adj p q) (hqr : (gridGraph k).Adj q r) : ¬ (gridGraph k).Adj r p := by
  have hflip : ∀ {x y : Fin 2 × Fin k}, (gridGraph k).Adj x y →
      (x.1.1 + x.2.1) % 2 ≠ (y.1.1 + y.2.1) % 2 := fun {x y} h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · have hx : x.1.1 < 2 := x.1.2; have hy : y.1.1 < 2 := y.1.2
      have hne : x.1.1 ≠ y.1.1 := fun heq ↦ h1 (Fin.ext heq)
      rw [h2]; omega
    · rw [h1]; omega
    · rw [h1]; omega
  intro hrp
  have h1 := hflip hpq; have h2 := hflip hqr; have h3 := hflip hrp; omega

private lemma kleeLadderGraph_triangle_verts {k : ℕ} (hk : 2 ≤ k)
    {T : SimpleCycle (kleeLadderGraph k)} (hT : T.length = 3) :
    cycleVerts T = {Sum.inr false, Sum.inl (0, ⟨0, by omega⟩), Sum.inl (1, ⟨0, by omega⟩)} ∨
      cycleVerts T =
        {Sum.inr true, Sum.inl (0, ⟨k - 1, by omega⟩), Sum.inl (1, ⟨k - 1, by omega⟩)} := by
  obtain ⟨a, b, c, hab, hbc, hca, _, hTv⟩ := cycle_exists_three_vertices_of_length_three hT
  have hcase : ∀ (b₀ : Bool) (p q : Fin 2 × Fin k),
      (kleeLadderGraph k).Adj (Sum.inr b₀) (Sum.inl p) →
      (kleeLadderGraph k).Adj (Sum.inl p) (Sum.inl q) →
      (kleeLadderGraph k).Adj (Sum.inl q) (Sum.inr b₀) →
      ({Sum.inr b₀, Sum.inl p, Sum.inl q} : Set ((Fin 2 × Fin k) ⊕ Bool)) =
        {Sum.inr false, Sum.inl (0, ⟨0, by omega⟩), Sum.inl (1, ⟨0, by omega⟩)} ∨
      ({Sum.inr b₀, Sum.inl p, Sum.inl q} : Set ((Fin 2 × Fin k) ⊕ Bool)) =
        {Sum.inr true, Sum.inl (0, ⟨k - 1, by omega⟩), Sum.inl (1, ⟨k - 1, by omega⟩)} := by
    intro b₀ ⟨r₁, ⟨j₁, hj₁⟩⟩ ⟨r₂, ⟨j₂, hj₂⟩⟩ h1 h2 h3
    have hne : r₁ ≠ r₂ ∨ j₁ ≠ j₂ := by
      by_contra h; push Not at h
      exact h2.ne (congrArg Sum.inl (Prod.ext h.1 (Fin.ext h.2)))
    cases b₀
    · left
      simp only [kleeLadderGraph_adj_inr_inl, kleeLadderGraph_adj_inl_inr, true_and, reduceCtorEq,
        false_and, or_false] at h1 h3
      subst h1; subst h3
      have hr : r₁ ≠ r₂ := hne.resolve_right (not_not.mpr rfl)
      fin_cases r₁ <;> fin_cases r₂
      · exact (hr rfl).elim
      · rfl
      · ext x; simp; tauto
      · exact (hr rfl).elim
    · right
      simp only [kleeLadderGraph_adj_inr_inl, kleeLadderGraph_adj_inl_inr, reduceCtorEq, false_and,
        true_and, false_or] at h1 h3
      have hj1' : j₁ = k - 1 := by omega
      have hj2' : j₂ = k - 1 := by omega
      subst hj1'; subst hj2'
      have hr : r₁ ≠ r₂ := hne.resolve_right (not_not.mpr rfl)
      fin_cases r₁ <;> fin_cases r₂
      · exact (hr rfl).elim
      · rfl
      · ext x; simp; tauto
      · exact (hr rfl).elim
  have htwo_inr : ∀ (b₁ b₂ : Bool) (p : Fin 2 × Fin k),
      b₁ ≠ b₂ → (kleeLadderGraph k).Adj (Sum.inr b₁) (Sum.inl p) →
      (kleeLadderGraph k).Adj (Sum.inl p) (Sum.inr b₂) → False := by
    intro b₁ b₂ ⟨_, ⟨j, hj⟩⟩ hne h1 h2
    cases b₁ <;> cases b₂ <;> simp at hne h1 h2 <;> omega
  rw [hTv]
  rcases a with p | b₁ <;> rcases b with q | b₂ <;> rcases c with r | b₃
  · exact (gridGraph_no_triangle hab hbc hca).elim
  · rw [show ({Sum.inl p, Sum.inl q, Sum.inr b₃} : Set _) = {Sum.inr b₃, Sum.inl p, Sum.inl q} by
      ext; simp; tauto]
    exact hcase b₃ p q hca hab hbc
  · rw [show ({Sum.inl p, Sum.inr b₂, Sum.inl r} : Set _) = {Sum.inr b₂, Sum.inl r, Sum.inl p} by
      ext; simp; tauto]
    exact hcase b₂ r p hbc hca hab
  · exact (htwo_inr b₂ b₃ p hbc hab.symm hca.symm).elim
  · exact hcase b₁ q r hab hbc hca
  · exact (htwo_inr b₃ b₁ q hca hbc.symm hab.symm).elim
  · exact (htwo_inr b₁ b₂ r hab hca.symm hbc.symm).elim
  · cases b₁ <;> cases b₂ <;> cases b₃ <;> simp at hab hbc hca

private lemma kleeLadderGraph_adj_between_triangles {k : ℕ} (hk : 3 ≤ k)
    {u v : (Fin 2 × Fin k) ⊕ Bool}
    (hu : u ∈ ({Sum.inr false, Sum.inl (0, ⟨0, by omega⟩), Sum.inl (1, ⟨0, by omega⟩)} : Set _))
    (hv : v ∈ ({Sum.inr true, Sum.inl (0, ⟨k - 1, by omega⟩),
      Sum.inl (1, ⟨k - 1, by omega⟩)} : Set _))
    (huv : (kleeLadderGraph k).Adj u v) :
    u = Sum.inr false ∧ v = Sum.inr true := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  all_goals
    simp only [kleeLadderGraph_adj_inr_inl, kleeLadderGraph_adj_inl_inr,
      kleeLadderGraph_adj_inl_inl, gridGraph_adj, Fin.ext_iff, reduceCtorEq, false_and,
      true_and, or_false, false_or] at huv
    omega

private lemma kleeLadderGraph_false_tri_unique_fourCycle_edge {k : ℕ} (hk : 3 ≤ k)
    {T : SimpleCycle (kleeLadderGraph k)} (hT : T.length = 3)
    (hTv : cycleVerts T =
      {Sum.inr false, Sum.inl (0, ⟨0, by omega⟩), Sum.inl (1, ⟨0, by omega⟩)}) :
    ∃! e ∈ T.edges, ∃ C : SimpleCycle (kleeLadderGraph k), C.length = 4 ∧ e ∈ C.edges := by
  let u₀ : (Fin 2 × Fin k) ⊕ Bool := Sum.inr false
  let a₀ : (Fin 2 × Fin k) ⊕ Bool := Sum.inl (0, ⟨0, by omega⟩)
  let b₀ : (Fin 2 × Fin k) ⊕ Bool := Sum.inl (1, ⟨0, by omega⟩)
  obtain ⟨T', hT'3, hT'e, hT'v⟩ := cycle_of_three_adj (G := kleeLadderGraph k) (a := u₀)
    (b := a₀) (c := b₀) (by simp [u₀, a₀]) (by simp [a₀, b₀, gridGraph_adj]) (by simp [b₀, u₀])
  have hTeq : T = T' := cycle_ext_of_verts_eq_of_length_three hT hT'3 (hTv.trans hT'v.symm)
  subst hTeq
  refine ⟨s(a₀, b₀), ⟨(hT'e _).mpr (Or.inr (Or.inl rfl)),
    exists_fourCycle_containing_iff.mpr ⟨Sum.inl (1, ⟨1, by omega⟩), Sum.inl (0, ⟨1, by omega⟩),
      by simp [a₀], by simp [b₀], by simp [a₀, b₀, gridGraph_adj], by simp [b₀, gridGraph_adj],
      by simp [gridGraph_adj], by simp [a₀, gridGraph_adj]⟩⟩, fun e ⟨he, h4⟩ ↦ ?_⟩
  have hno_end : ∀ r : Fin 2, ¬ ∃ C : SimpleCycle (kleeLadderGraph k), C.length = 4 ∧
      s(Sum.inr false, Sum.inl (r, ⟨0, by omega⟩)) ∈ C.edges := fun r hC ↦ by
    obtain ⟨c, d, hac, hbd, _, hbc, hcd, hda⟩ := exists_fourCycle_containing_iff.mp hC
    have hd_cases : d = Sum.inr true ∨ d = Sum.inl (1 - r, ⟨0, by omega⟩) := by
      rcases d with ⟨r', ⟨j', hj'⟩⟩ | b
      · simp only [kleeLadderGraph_adj_inl_inr, true_and, reduceCtorEq, false_and, or_false] at hda
        subst hda; right
        have hr' : r' ≠ r := fun h ↦ hbd (congrArg Sum.inl (Prod.ext h.symm rfl))
        exact congrArg Sum.inl (Prod.ext (by fin_cases r <;> fin_cases r' <;> simp_all) rfl)
      · cases b
        · simp at hda
        · exact Or.inl rfl
    have hc_cases : c = Sum.inl (1 - r, ⟨0, by omega⟩) ∨ c = Sum.inl (r, ⟨1, by omega⟩) := by
      rcases c with ⟨r', ⟨j', hj'⟩⟩ | b
      · simp only [kleeLadderGraph_adj_inl_inl, gridGraph_adj] at hbc
        rcases hbc with ⟨hr', hj0⟩ | ⟨hr', hj1 | hj1⟩
        · have hj'0 : j' = 0 := (congrArg Fin.val hj0).symm; subst hj'0; left
          exact congrArg Sum.inl (Prod.ext (by fin_cases r <;> fin_cases r' <;> simp_all) rfl)
        · right
          exact congrArg Sum.inl (Prod.ext hr'.symm (Fin.ext (by dsimp; omega)))
        · omega
      · cases b
        · exact (hac rfl).elim
        · simp only [kleeLadderGraph_adj_inl_inr, reduceCtorEq, false_and, true_and,
            false_or] at hbc
          omega
    rcases hd_cases with rfl | rfl <;> rcases hc_cases with rfl | rfl
    · simp only [kleeLadderGraph_adj_inl_inr, reduceCtorEq, false_and, true_and, false_or] at hcd
      omega
    · simp only [kleeLadderGraph_adj_inl_inr, reduceCtorEq, false_and, true_and, false_or] at hcd
      omega
    · exact hcd.ne rfl
    · simp only [kleeLadderGraph_adj_inl_inl, gridGraph_adj] at hcd
      have hrne : r ≠ 1 - r := by fin_cases r <;> decide
      rcases hcd with ⟨_, h0⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h0; dsimp at this; omega
      · exact hrne h1
  rcases (hT'e e).mp he with rfl | rfl | rfl
  · exact (hno_end 0 h4).elim
  · rfl
  · exact (hno_end 1 (by simpa [Sym2.eq_swap, u₀, b₀] using h4)).elim

private def TwoTriProp (G : SimpleGraph V) : Prop :=
  (∀ T : SimpleCycle G, T.length = 3 →
    ∃! e ∈ T.edges, ∃ C : SimpleCycle G, C.length = 4 ∧ e ∈ C.edges) ∧
  (∀ T₁ T₂ : SimpleCycle G, T₁.length = 3 → T₂.length = 3 → T₁ ≠ T₂ →
    ∀ u ∈ cycleVerts T₁, ∀ v ∈ cycleVerts T₂, G.Adj u v →
      ∃ (k : ℕ) (_ : 3 ≤ k) (φ : G ≃g kleeLadderGraph k),
        φ u = Sum.inr false ∧ φ v = Sum.inr true)

private lemma iso_existsUnique_fourCycle_edge {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T : SimpleCycle G}
    (hH : ∃! f ∈ (cycleMap e T).edges, ∃ C : SimpleCycle H, C.length = 4 ∧ f ∈ C.edges) :
    ∃! x ∈ T.edges, ∃ C : SimpleCycle G, C.length = 4 ∧ x ∈ C.edges := by
  obtain ⟨f, ⟨hfT, hf4⟩, hf_uniq⟩ := hH
  have h4_iff : ∀ x : Sym2 V, (∃ C : SimpleCycle G, C.length = 4 ∧ x ∈ C.edges) ↔
      (∃ C : SimpleCycle H, C.length = 4 ∧ Sym2.map e x ∈ C.edges) := fun x ↦
    ⟨fun ⟨C, hC4, hxC⟩ ↦ ⟨cycleMap e C, by simpa using hC4,
        (mem_edges_cycleMap_iff e C _).mpr ⟨x, hxC, rfl⟩⟩,
     fun ⟨C, hC4, hxC⟩ ↦ ⟨cycleMap e.symm C, by simpa using hC4,
        (mem_edges_cycleMap_iff e.symm C _).mpr ⟨Sym2.map e x, hxC, by simp [Sym2.map_map]⟩⟩⟩
  obtain ⟨x₀, hx₀T, hx₀f⟩ := (mem_edges_cycleMap_iff e T f).mp hfT
  refine ⟨x₀, ⟨hx₀T, (h4_iff x₀).mpr (hx₀f ▸ hf4)⟩, fun x ⟨hxT, hx4⟩ ↦ ?_⟩
  have hmap := hf_uniq (Sym2.map e x) ⟨(mem_edges_cycleMap_iff e T _).mpr ⟨x, hxT, rfl⟩,
    (h4_iff x).mp hx4⟩
  exact Sym2.map.injective e.injective (hmap.trans hx₀f.symm)

private lemma twoTriProp_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hH : TwoTriProp H) : TwoTriProp G := by
  refine ⟨fun T hT ↦ iso_existsUnique_fourCycle_edge e (hH.1 (cycleMap e T) (by simpa using hT)),
    fun T₁ T₂ hT₁ hT₂ hne u hu v hv huv ↦ ?_⟩
  have hne' : cycleMap e T₁ ≠ cycleMap e T₂ := fun h ↦
    hne (by simpa using congrArg (cycleMap e.symm) h)
  obtain ⟨k, hk, φ, hφu, hφv⟩ := hH.2 (cycleMap e T₁) (cycleMap e T₂)
    (by simpa using hT₁) (by simpa using hT₂) hne' (e u)
    (by rw [cycleVerts_cycleMap]; exact ⟨u, hu, rfl⟩)
    (e v) (by rw [cycleVerts_cycleMap]; exact ⟨v, hv, rfl⟩) (e.map_adj_iff.mpr huv)
  exact ⟨k, hk, e.trans φ, hφu, hφv⟩

private lemma twoTriProp_kleeLadderGraph {k : ℕ} (hk : 3 ≤ k) :
    TwoTriProp (kleeLadderGraph k) := by
  refine ⟨fun T hT ↦ ?_, fun T₁ T₂ hT₁ hT₂ hne u hu v hv huv ↦ ?_⟩
  · rcases kleeLadderGraph_triangle_verts (by omega) hT with hTv | hTv
    · exact kleeLadderGraph_false_tri_unique_fourCycle_edge hk hT hTv
    · let rev := kleeLadderRev k
      have hrev_v : cycleVerts (cycleMap rev T) =
          {Sum.inr false, Sum.inl (0, ⟨0, by omega⟩), Sum.inl (1, ⟨0, by omega⟩)} := by
        rw [cycleVerts_cycleMap, hTv]
        ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, ?_⟩
        · subst hxy
          rcases hy with rfl | rfl | rfl
          · left; rfl
          · right; left
            exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp [rev, kleeLadderRev]; omega)))
          · right; right
            exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp [rev, kleeLadderRev]; omega)))
        · rintro (rfl | rfl | rfl)
          · exact ⟨Sum.inr true, Or.inl rfl, rfl⟩
          · exact ⟨Sum.inl (0, ⟨k - 1, by omega⟩), Or.inr (Or.inl rfl),
              congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp [rev, kleeLadderRev]; omega)))⟩
          · exact ⟨Sum.inl (1, ⟨k - 1, by omega⟩), Or.inr (Or.inr rfl),
              congrArg Sum.inl (Prod.ext rfl (Fin.ext (by dsimp [rev, kleeLadderRev]; omega)))⟩
      exact iso_existsUnique_fourCycle_edge rev
        (kleeLadderGraph_false_tri_unique_fourCycle_edge hk (by simpa using hT) hrev_v)
  · rcases kleeLadderGraph_triangle_verts (by omega) hT₁ with hv₁ | hv₁ <;>
      rcases kleeLadderGraph_triangle_verts (by omega) hT₂ with hv₂ | hv₂
    · exact (hne (cycle_ext_of_verts_eq_of_length_three hT₁ hT₂ (hv₁.trans hv₂.symm))).elim
    · obtain ⟨rfl, rfl⟩ := kleeLadderGraph_adj_between_triangles hk (hv₁ ▸ hu) (hv₂ ▸ hv) huv
      exact ⟨k, hk, Iso.refl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ :=
        kleeLadderGraph_adj_between_triangles hk (hv₂ ▸ hv) (hv₁ ▸ hu) huv.symm
      exact ⟨k, hk, kleeLadderRev k, rfl, rfl⟩
    · exact (hne (cycle_ext_of_verts_eq_of_length_three hT₁ hT₂ (hv₁.trans hv₂.symm))).elim

private lemma expandVertex_two_triangles_decomp [Fintype W] {G₀ : SimpleGraph W}
    (hG₀ : IsKleeGraph G₀) (h6 : 6 ≤ Fintype.card W)
    {v₀ : W} {nbr : Fin 3 → W} (hinj : Function.Injective nbr)
    (h2H : {T : SimpleCycle (expandVertex G₀ v₀ nbr) | T.length = 3}.ncard = 2) :
    {T : SimpleCycle G₀ | T.length = 3}.ncard = 2 ∧
    ∃ T₀ T₁ : SimpleCycle G₀, T₀.length = 3 ∧ T₁.length = 3 ∧ T₀ ≠ T₁ ∧
      v₀ ∈ cycleVerts T₀ ∧ v₀ ∉ cycleVerts T₁ ∧
      (∀ T : SimpleCycle (expandVertex G₀ v₀ nbr), T.length = 3 →
        cycleVerts T = Set.range Sum.inr ∨
          cycleVerts T =
            (fun x : {w : W // w ≠ v₀} ↦ Sum.inl x) '' {x | x.1 ∈ cycleVerts T₁}) := by
  classical
  let H := expandVertex G₀ v₀ nbr
  obtain ⟨h2₀, hdisj₀⟩ := hG₀.two_le_card_triangles_and_disjoint h6
  obtain ⟨hchar1, hchar2⟩ := expandVertex_triangle_characterization (G₀ := G₀) (v₀ := v₀) hinj
  obtain ⟨Tnew, hTnew3, _, hTnewv⟩ := cycle_of_three_adj (G := H)
    (a := Sum.inr 0) (b := Sum.inr 1) (c := Sum.inr 2)
    (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide)
    (show (2 : Fin 3) ≠ 0 by decide)
  have hTnew_range : cycleVerts Tnew = Set.range Sum.inr := by
    rw [hTnewv]; ext (_ | r)
    · simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Sum.inr.injEq]
      fin_cases r <;> decide
  let S_H : Set (SimpleCycle H) := {T | T.length = 3}
  let S₀ : Set (SimpleCycle G₀) := {T | T.length = 3}
  let S_in : Set (SimpleCycle G₀) := {T | T.length = 3 ∧ v₀ ∈ cycleVerts T}
  let S_out : Set (SimpleCycle G₀) := {T | T.length = 3 ∧ v₀ ∉ cycleVerts T}
  have hS_out_eq : S_out.ncard = (S_H \ {Tnew}).ncard := by
    have hbij : ∀ T₀ ∈ S_out, ∃! T ∈ S_H \ {Tnew},
        cycleVerts T = (fun x : {w : W // w ≠ v₀} ↦ Sum.inl x) '' {x | x.1 ∈ cycleVerts T₀} := by
      intro T₀ ⟨hT₀3, hv₀⟩
      obtain ⟨T, ⟨hT3, hTv⟩, hTuniq⟩ := hchar2 T₀ hT₀3 hv₀
      have hne : T ≠ Tnew := fun h ↦ by
        have : Sum.inr 0 ∈ cycleVerts T := h ▸ hTnew_range ▸ ⟨0, rfl⟩
        rw [hTv] at this; obtain ⟨x, _, hx⟩ := this; cases hx
      exact ⟨T, ⟨⟨hT3, hne⟩, hTv⟩, fun T' ⟨⟨hT'3, _⟩, hT'v⟩ ↦ hTuniq T' ⟨hT'3, hT'v⟩⟩
    choose f hf_mem hf_v using fun x : S_out ↦ (hbij x.1 x.2).exists
    have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
      apply Subtype.ext
      apply cycle_ext_of_verts_eq_of_length_three x₁.2.1 x₂.2.1
      have hv_eq : (fun x : {w : W // w ≠ v₀} ↦ Sum.inl x) '' {x | x.1 ∈ cycleVerts x₁.1} =
          (fun x : {w : W // w ≠ v₀} ↦ Sum.inl x) '' {x | x.1 ∈ cycleVerts x₂.1} :=
        (hf_v x₁).symm.trans ((congrArg cycleVerts h).trans (hf_v x₂))
      ext w
      by_cases hw : w = v₀
      · subst hw; exact iff_of_false x₁.2.2 x₂.2.2
      · have := congrArg (Sum.inl ⟨w, hw⟩ ∈ ·) hv_eq
        simpa [Subtype.ext_iff, hw] using this
    have hf_surj : ∀ T ∈ S_H \ {Tnew}, ∃ x : S_out, f x = T := fun T ⟨hT3, hTne⟩ ↦ by
      rcases hchar1 T hT3 with hv | ⟨T₀, hT₀3, hv₀, hv⟩
      · exact (hTne (cycle_ext_of_verts_eq_of_length_three hT3 hTnew3
          (hv.trans hTnew_range.symm))).elim
      · refine ⟨⟨T₀, hT₀3, hv₀⟩, ?_⟩
        exact cycle_ext_of_verts_eq_of_length_three (hf_mem ⟨T₀, hT₀3, hv₀⟩).1 hT3
          ((hf_v ⟨T₀, hT₀3, hv₀⟩).trans hv.symm)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective (fun x ↦ ⟨f x, hf_mem x⟩)
      ⟨fun a b h ↦ hf_inj (congrArg Subtype.val h), fun ⟨T, hT⟩ ↦
        let ⟨x, hx⟩ := hf_surj T hT; ⟨x, Subtype.ext hx⟩⟩)
  have hS_H2 : S_H.ncard = 2 := h2H
  have hS_out_1 : S_out.ncard = 1 := by
    have hsdiff := Set.ncard_sdiff_singleton_add_one (a := Tnew) (s := S_H) hTnew3 (Set.toFinite _)
    omega
  have hS_in_le : S_in.ncard ≤ 1 := by
    by_contra! hgt
    obtain ⟨A, B, hA, hB, hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite S_in)).mp hgt
    exact Set.disjoint_left.mp (hdisj₀ hA.1 hB.1 hne) hA.2 hB.2
  have hpart : S₀ = S_in ∪ S_out := by
    ext T; simp only [S₀, S_in, S_out, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj_io : Disjoint S_in S_out := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hS₀_sum : S₀.ncard = S_in.ncard + S_out.ncard := by
    rw [hpart, Set.ncard_union_eq hdisj_io (Set.toFinite _) (Set.toFinite _)]
  have hS₀_ge2 : 2 ≤ S₀.ncard := h2₀
  have hS₀_2 : S₀.ncard = 2 := by omega
  have hS_in_1 : S_in.ncard = 1 := by omega
  obtain ⟨T₀, hT₀_eq⟩ := Set.ncard_eq_one.mp hS_in_1
  obtain ⟨T₁, hT₁_eq⟩ := Set.ncard_eq_one.mp hS_out_1
  have hT₀_mem : T₀ ∈ S_in := hT₀_eq ▸ Set.mem_singleton T₀
  have hT₁_mem : T₁ ∈ S_out := hT₁_eq ▸ Set.mem_singleton T₁
  refine ⟨hS₀_2, T₀, T₁, hT₀_mem.1, hT₁_mem.1, fun h ↦ hT₁_mem.2 (h ▸ hT₀_mem.2),
    hT₀_mem.2, hT₁_mem.2, fun T hT3 ↦ ?_⟩
  rcases hchar1 T hT3 with hv | ⟨T', hT'3, hv', hv⟩
  · exact Or.inl hv
  · have hT'_eq : T' = T₁ := by
      have : T' ∈ ({T₁} : Set (SimpleCycle G₀)) := hT₁_eq ▸ ⟨hT'3, hv'⟩
      exact Set.mem_singleton_iff.mp this
    exact Or.inr (hT'_eq ▸ hv)

private lemma expandVertex_twoTriProp_step [Fintype W] {G₀ : SimpleGraph W}
    (hG₀ : IsKleeGraph G₀) (h8 : 8 ≤ Fintype.card W)
    {v₀ : W} {nbr : Fin 3 → W} (hinj : Function.Injective nbr)
    (hN : G₀.neighborSet v₀ = Set.range nbr)
    (h2H : {T : SimpleCycle (expandVertex G₀ v₀ nbr) | T.length = 3}.ncard = 2)
    (ih : {T : SimpleCycle G₀ | T.length = 3}.ncard = 2 → TwoTriProp G₀) :
    TwoTriProp (expandVertex G₀ v₀ nbr) := by
  classical
  let H := expandVertex G₀ v₀ nbr
  obtain ⟨h2₀, T₀, T₁, hT₀3, hT₁3, hne01, hv₀T₀, hv₀T₁, hH_tris⟩ :=
    expandVertex_two_triangles_decomp hG₀ (by omega) hinj h2H
  have hIH : TwoTriProp G₀ := ih h2₀
  obtain ⟨_, hdisj₀⟩ := hG₀.two_le_card_triangles_and_disjoint (by omega)
  by_cases hadjT₁ : ∃ w ∈ cycleVerts T₁, G₀.Adj v₀ w
  · obtain ⟨w, hwT₁, hv₀w⟩ := hadjT₁
    obtain ⟨k, hk3, ψ, hψv₀, _⟩ := hIH.2 T₀ T₁ hT₀3 hT₁3 hne01 v₀ hv₀T₀ w hwT₁ hv₀w
    obtain ⟨χ⟩ := expandVertex_iso_of_iso ψ hinj hN
      (hψv₀ ▸ kleeLadderGraph_neighborSet_false (k := k) (by omega))
    let eH : H ≃g kleeLadderGraph (k + 1) :=
      χ.trans (hψv₀ ▸ kleeLadderExpandIso (k := k) (by omega)).symm
    exact twoTriProp_of_iso eH (twoTriProp_kleeLadderGraph (by omega))
  · push Not at hadjT₁
    refine ⟨fun T hT3 ↦ ?_, fun A B hA3 hB3 hneAB u hu v hv huv ↦ ?_⟩
    · rcases hH_tris T hT3 with hTv | hTv
      · obtain ⟨a, b, c, hab, hbc, hca, _, hT₀v⟩ :=
          cycle_exists_three_vertices_of_length_three hT₀3
        have hv₀_mem : v₀ = a ∨ v₀ = b ∨ v₀ = c := by simpa [hT₀v] using hv₀T₀
        obtain ⟨x, y, hvx, hvy, hxy, hT₀v'⟩ :
            ∃ x y : W, G₀.Adj v₀ x ∧ G₀.Adj v₀ y ∧ G₀.Adj x y ∧ cycleVerts T₀ = {v₀, x, y} := by
          rcases hv₀_mem with rfl | rfl | rfl
          · exact ⟨b, c, hab, hca.symm, hbc, hT₀v⟩
          · exact ⟨c, a, hbc, hab.symm, hca, by rw [hT₀v]; ext; simp; tauto⟩
          · exact ⟨a, b, hca, hbc.symm, hab, by rw [hT₀v]; ext; simp; tauto⟩
        obtain ⟨i₀, hi₀⟩ := (show x ∈ Set.range nbr by rw [← hN]; exact hvx)
        obtain ⟨i₁, hi₁⟩ := (show y ∈ Set.range nbr by rw [← hN]; exact hvy)
        have hi01 : i₀ ≠ i₁ := fun h ↦ hxy.ne (hi₀.symm.trans (h ▸ hi₁))
        obtain ⟨i₂, hi20, hi21⟩ : ∃ i₂ : Fin 3, i₂ ≠ i₀ ∧ i₂ ≠ i₁ := by
          fin_cases i₀ <;> fin_cases i₁ <;> first | exact (hi01 rfl).elim | decide
        have hno_z : ∀ j : Fin 3, j = i₀ ∨ j = i₁ → ¬ G₀.Adj (nbr j) (nbr i₂) := by
          intro j hj hadj_jz
          have hvj : G₀.Adj v₀ (nbr j) := by rw [← mem_neighborSet, hN]; exact ⟨j, rfl⟩
          have hv2 : G₀.Adj v₀ (nbr i₂) := by rw [← mem_neighborSet, hN]; exact ⟨i₂, rfl⟩
          obtain ⟨T', hT'3, _, hT'v⟩ := cycle_of_three_adj hvj hadj_jz hv2.symm
          have hT'eq : T' = T₀ := by
            by_contra hne'
            exact Set.disjoint_left.mp (hdisj₀ hT'3 hT₀3 hne') (by rw [hT'v]; simp) hv₀T₀
          have hz_in : nbr i₂ ∈ ({v₀, x, y} : Set W) := by
            rw [← hT₀v', ← hT'eq, hT'v]; simp
          rcases hz_in with hz | hz | hz
          · exact nbr_ne_self hN i₂ hz
          · exact hi20 (hinj (hz.trans hi₀.symm))
          · exact hi21 (hinj (hz.trans hi₁.symm))
        obtain ⟨Tnew, hTnew3, hTnewe, hTnewv⟩ := cycle_of_three_adj (G := H)
          (a := Sum.inr i₀) (b := Sum.inr i₁) (c := Sum.inr i₂) hi01 hi21.symm hi20
        have hTeq : T = Tnew := cycle_ext_of_verts_eq_of_length_three hT3 hTnew3 <| by
          rw [hTv, hTnewv]; ext (_ | r)
          · simp
          · simp only [Set.mem_range, Sum.inr.injEq, Set.mem_insert_iff, Set.mem_singleton_iff]
            have hall3 : ∀ a b c r : Fin 3, a ≠ b → c ≠ a → c ≠ b →
                r = a ∨ r = b ∨ r = c := by decide
            exact ⟨fun ⟨r', hr'⟩ ↦ hr' ▸ hall3 i₀ i₁ i₂ r hi01 hi20 hi21, fun _ ↦ ⟨r, rfl⟩⟩
        subst hTeq
        let x' : {w : W // w ≠ v₀} := ⟨x, hi₀ ▸ nbr_ne_self hN i₀⟩
        let y' : {w : W // w ≠ v₀} := ⟨y, hi₁ ▸ nbr_ne_self hN i₁⟩
        refine ⟨s(Sum.inr i₀, Sum.inr i₁), ⟨(hTnewe _).mpr (Or.inl rfl),
          exists_fourCycle_containing_iff.mpr ⟨Sum.inl y', Sum.inl x', by simp, by simp, hi01,
            hi₁.symm, hxy.symm, hi₀.symm⟩⟩, fun e ⟨he, h4⟩ ↦ ?_⟩
        have hno_i2 : ∀ j : Fin 3, j = i₀ ∨ j = i₁ →
            ¬ ∃ C : SimpleCycle H, C.length = 4 ∧ s(Sum.inr i₂, Sum.inr j) ∈ C.edges := by
          intro j hj hC
          have hjne : i₂ ≠ j := hj.elim (fun h ↦ h ▸ hi20) (fun h ↦ h ▸ hi21)
          obtain ⟨k, hki2, hkj⟩ : ∃ k : Fin 3, k ≠ i₂ ∧ k ≠ j := by
            fin_cases i₂ <;> fin_cases j <;> first | exact (hjne rfl).elim | decide
          obtain ⟨c, d, hac, hbd, _, hbc, hcd, hda⟩ := exists_fourCycle_containing_iff.mp hC
          have hall : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b →
              d ≠ a → d ≠ b → d = c := by decide
          have hd_c : d = Sum.inr k ∨ d = Sum.inl ⟨nbr i₂, nbr_ne_self hN i₂⟩ := by
            rcases d with u' | m
            · exact Or.inr (congrArg Sum.inl (Subtype.ext hda))
            · have hm1 : m ≠ i₂ := hda
              have hm2 : m ≠ j := fun h ↦ hbd (congrArg Sum.inr h.symm)
              exact Or.inl (congrArg Sum.inr (hall i₂ j k m hjne hki2 hkj hm1 hm2))
          have hc_c : c = Sum.inr k ∨ c = Sum.inl ⟨nbr j, nbr_ne_self hN j⟩ := by
            rcases c with u' | m
            · exact Or.inr (congrArg Sum.inl (Subtype.ext hbc))
            · have hm1 : m ≠ j := hbc.symm
              have hm2 : m ≠ i₂ := fun h ↦ hac (congrArg Sum.inr h.symm)
              exact Or.inl (congrArg Sum.inr (hall i₂ j k m hjne hki2 hkj hm2 hm1))
          rcases hd_c with rfl | rfl <;> rcases hc_c with rfl | rfl
          · exact hcd.ne rfl
          · exact hkj (hinj (hcd : nbr j = nbr k)).symm
          · exact hki2 (hinj (hcd : nbr i₂ = nbr k)).symm
          · exact hno_z j hj hcd
        rcases (hTnewe e).mp he with rfl | rfl | rfl
        · rfl
        · exact (hno_i2 i₁ (Or.inr rfl) (by simpa [Sym2.eq_swap] using h4)).elim
        · exact (hno_i2 i₀ (Or.inl rfl) h4).elim
      · obtain ⟨a, b, c, hab, hbc, hca, hT₁e, hT₁v⟩ :=
          cycle_exists_three_vertices_of_length_three hT₁3
        let a' : {w : W // w ≠ v₀} := ⟨a, fun h ↦ hv₀T₁ (hT₁v ▸ h ▸ Or.inl rfl)⟩
        let b' : {w : W // w ≠ v₀} := ⟨b, fun h ↦ hv₀T₁ (hT₁v ▸ h ▸ Or.inr (Or.inl rfl))⟩
        let c' : {w : W // w ≠ v₀} := ⟨c, fun h ↦ hv₀T₁ (hT₁v ▸ h ▸ Or.inr (Or.inr rfl))⟩
        obtain ⟨T₁', hT₁'3, hT₁'e, hT₁'v⟩ := cycle_of_three_adj (G := H)
          (a := Sum.inl a') (b := Sum.inl b') (c := Sum.inl c') hab hbc hca
        have hTeq : T = T₁' := cycle_ext_of_verts_eq_of_length_three hT3 hT₁'3 <| by
          rw [hTv, hT₁'v, hT₁v]; ext (u | r)
          · simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff,
              Set.mem_singleton_iff, Sum.inl.injEq, Subtype.ext_iff]
            exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx, fun hu ↦ ⟨u, hu, rfl⟩⟩
          · simp
        rcases hTeq with rfl
        have hlift4 : ∀ (x y : {w : W // w ≠ v₀}), x.1 ∈ cycleVerts T₁ → y.1 ∈ cycleVerts T₁ →
            ((∃ C : SimpleCycle H, C.length = 4 ∧ s(Sum.inl x, Sum.inl y) ∈ C.edges) ↔
              (∃ C : SimpleCycle G₀, C.length = 4 ∧ s(x.1, y.1) ∈ C.edges)) := by
          intro x y hx hy
          rw [exists_fourCycle_containing_iff, exists_fourCycle_containing_iff]
          refine ⟨fun ⟨p, q, hxp, hyq, hxy, hyp, hpq, hqx⟩ ↦ ?_,
            fun ⟨p, q, hxp, hyq, hxy, hyp, hpq, hqx⟩ ↦ ?_⟩
          · rcases p with p' | i
            · rcases q with q' | j
              · exact ⟨p'.1, q'.1, fun h ↦ hxp (congrArg Sum.inl (Subtype.ext h)),
                  fun h ↦ hyq (congrArg Sum.inl (Subtype.ext h)), hxy, hyp, hpq, hqx⟩
              · exact (hadjT₁ x.1 hx ((show x.1 = nbr j from hqx) ▸
                  (by rw [← mem_neighborSet, hN]; exact ⟨j, rfl⟩))).elim
            · exact (hadjT₁ y.1 hy ((show y.1 = nbr i from hyp) ▸
                (by rw [← mem_neighborSet, hN]; exact ⟨i, rfl⟩))).elim
          · have hpne : p ≠ v₀ := fun h ↦ hadjT₁ y.1 hy (h ▸ hyp.symm)
            have hqne : q ≠ v₀ := fun h ↦ hadjT₁ x.1 hx (h ▸ hqx)
            exact ⟨Sum.inl ⟨p, hpne⟩, Sum.inl ⟨q, hqne⟩,
              fun h ↦ hxp (congrArg Subtype.val (Sum.inl.inj h)),
              fun h ↦ hyq (congrArg Subtype.val (Sum.inl.inj h)), hxy, hyp, hpq, hqx⟩
        let liftEdge : Sym2 W → Sym2 ({w : W // w ≠ v₀} ⊕ Fin 3) :=
          Sym2.map fun w ↦ if h : w = v₀ then Sum.inr 0 else Sum.inl ⟨w, h⟩
        have hlift_mk : ∀ x y : {w : W // w ≠ v₀},
            liftEdge s(x.1, y.1) = s(Sum.inl x, Sum.inl y) := fun x y ↦ by
          simp [liftEdge, x.2, y.2]
        obtain ⟨e₀, ⟨he₀T₁, he₀4⟩, he₀_uniq⟩ := hIH.1 T₁ hT₁3
        have haT₁ : a'.1 ∈ cycleVerts T₁ := by rw [hT₁v]; simp [a']
        have hbT₁ : b'.1 ∈ cycleVerts T₁ := by rw [hT₁v]; simp [b']
        have hcT₁ : c'.1 ∈ cycleVerts T₁ := by rw [hT₁v]; simp [c']
        have he₀_ex : liftEdge e₀ ∈ T.edges ∧
            ∃ C : SimpleCycle H, C.length = 4 ∧ liftEdge e₀ ∈ C.edges := by
          rcases (hT₁e e₀).mp he₀T₁ with rfl | rfl | rfl
          · rw [hlift_mk a' b']
            exact ⟨(hT₁'e _).mpr (Or.inl rfl), (hlift4 a' b' haT₁ hbT₁).mpr he₀4⟩
          · rw [hlift_mk b' c']
            exact ⟨(hT₁'e _).mpr (Or.inr (Or.inl rfl)), (hlift4 b' c' hbT₁ hcT₁).mpr he₀4⟩
          · rw [hlift_mk c' a']
            exact ⟨(hT₁'e _).mpr (Or.inr (Or.inr rfl)), (hlift4 c' a' hcT₁ haT₁).mpr he₀4⟩
        refine ⟨liftEdge e₀, he₀_ex, fun e ⟨heT, he4⟩ ↦ ?_⟩
        rcases (hT₁'e e).mp heT with rfl | rfl | rfl
        · rw [← hlift_mk a' b', he₀_uniq s(a, b) ⟨(hT₁e _).mpr (Or.inl rfl),
            (hlift4 a' b' haT₁ hbT₁).mp he4⟩]
        · rw [← hlift_mk b' c', he₀_uniq s(b, c) ⟨(hT₁e _).mpr (Or.inr (Or.inl rfl)),
            (hlift4 b' c' hbT₁ hcT₁).mp he4⟩]
        · rw [← hlift_mk c' a', he₀_uniq s(c, a) ⟨(hT₁e _).mpr (Or.inr (Or.inr rfl)),
            (hlift4 c' a' hcT₁ haT₁).mp he4⟩]
    · exfalso
      rcases hH_tris A hA3 with hvA | hvA <;> rcases hH_tris B hB3 with hvB | hvB
      · exact hneAB (cycle_ext_of_verts_eq_of_length_three hA3 hB3 (hvA.trans hvB.symm))
      · obtain ⟨i, rfl⟩ := (hvA ▸ hu : u ∈ Set.range Sum.inr)
        obtain ⟨x, hx, rfl⟩ := (hvB ▸ hv)
        exact hadjT₁ x.1 hx ((show x.1 = nbr i from huv) ▸
          (by rw [← mem_neighborSet, hN]; exact ⟨i, rfl⟩))
      · obtain ⟨x, hx, rfl⟩ := (hvA ▸ hu)
        obtain ⟨i, rfl⟩ := (hvB ▸ hv : v ∈ Set.range Sum.inr)
        exact hadjT₁ x.1 hx ((show x.1 = nbr i from huv) ▸
          (by rw [← mem_neighborSet, hN]; exact ⟨i, rfl⟩))
      · exact hneAB (cycle_ext_of_verts_eq_of_length_three hA3 hB3 (hvA.trans hvB.symm))

private lemma IsKleeGraphFin.twoTriProp {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsKleeGraphFin G) (h8 : 8 ≤ n) (h2 : {T : SimpleCycle G | T.length = 3}.ncard = 2) :
    TwoTriProp G := by
  induction hG with
  | base _ => omega
  | @step m G₀ G hG₀ hexp ih =>
    by_cases hm6 : m = 6
    · subst hm6
      obtain ⟨e⟩ := isKleeGraph_card_eight_iso_kleeLadder3
        (IsKleeGraphFin.step hG₀ hexp).isKleeGraph (Fintype.card_fin 8)
      exact twoTriProp_of_iso e (twoTriProp_kleeLadderGraph le_rfl)
    · have hm8 : 8 ≤ m := by
        obtain ⟨k, hk⟩ := hG₀.isCubic.even_card; rw [Fintype.card_fin] at hk; omega
      obtain ⟨v₀, nbr, hinj, hN, ⟨φ⟩⟩ := hexp
      refine twoTriProp_of_iso φ ?_
      rw [iso_ncard_triangles_eq φ] at h2
      exact expandVertex_twoTriProp_step hG₀.isKleeGraph (by rw [Fintype.card_fin]; exact hm8)
        hinj hN h2 (ih hm8)

/-- In a Klee-graph on at least 8 vertices with exactly two triangles, each triangle has a unique
edge lying on a 4-cycle. -/
theorem IsKleeGraph.existsUnique_fourCycle_edge_of_two_triangles [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) (h8 : 8 ≤ Fintype.card V)
    (h2 : {T : SimpleCycle G | T.length = 3}.ncard = 2)
    {T : SimpleCycle G} (hT : T.length = 3) :
    ∃! e ∈ T.edges, ∃ C : SimpleCycle G, C.length = 4 ∧ e ∈ C.edges := by
  obtain ⟨_, ⟨e⟩, hfin⟩ := hG
  rw [iso_ncard_triangles_eq e] at h2
  exact (twoTriProp_of_iso e (hfin.twoTriProp h8 h2)).1 T hT

/-- If a Klee-graph on at least 6 vertices has exactly two triangles joined by an edge `u ~ v`,
then it is isomorphic to `kleeLadderGraph k` (`k ≥ 2`) via an isomorphism sending
`u ↦ Sum.inr false` and `v ↦ Sum.inr true`. -/
theorem IsKleeGraph.exists_iso_kleeLadderGraph_of_adj_two_triangles [Fintype V]
    {G : SimpleGraph V} (hG : IsKleeGraph G) (h6 : 6 ≤ Fintype.card V)
    (h2 : {T : SimpleCycle G | T.length = 3}.ncard = 2)
    {T₁ T₂ : SimpleCycle G} (hT₁ : T₁.length = 3) (hT₂ : T₂.length = 3) (hne : T₁ ≠ T₂)
    {u v : V} (hu : u ∈ cycleVerts T₁) (hv : v ∈ cycleVerts T₂) (huv : G.Adj u v) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (φ : G ≃g kleeLadderGraph k),
      φ u = Sum.inr false ∧ φ v = Sum.inr true := by
  by_cases hcard6 : Fintype.card V = 6
  · obtain ⟨e⟩ := isKleeGraph_card_six_iso_kleeLadder2 hG hcard6
    have hT₁' :=
      kleeLadderGraph_triangle_verts (k := 2) le_rfl (T := cycleMap e T₁) (by simpa using hT₁)
    have hT₂' :=
      kleeLadderGraph_triangle_verts (k := 2) le_rfl (T := cycleMap e T₂) (by simpa using hT₂)
    have hne' : cycleMap e T₁ ≠ cycleMap e T₂ := fun h ↦
      hne (by simpa using congrArg (cycleMap e.symm) h)
    have hu' : e u ∈ cycleVerts (cycleMap e T₁) := by rw [cycleVerts_cycleMap]; exact ⟨u, hu, rfl⟩
    have hv' : e v ∈ cycleVerts (cycleMap e T₂) := by rw [cycleVerts_cycleMap]; exact ⟨v, hv, rfl⟩
    let p := kl6IsoTriPrism (e u)
    let q := kl6IsoTriPrism (e v)
    have hpq : triPrismGraph.Adj p q :=
      kl6IsoTriPrism.map_adj_iff.mpr (e.map_adj_iff.mpr huv)
    have hb_ne : p.2 ≠ q.2 := by
      have hsnd : ∀ (w : (Fin 2 × Fin 2) ⊕ Bool),
          (w ∈ ({Sum.inr false, Sum.inl (0, ⟨0, by omega⟩),
            Sum.inl (1, ⟨0, by omega⟩)} : Set _) → (kl6IsoTriPrism w).2 = false) ∧
          (w ∈ ({Sum.inr true, Sum.inl (0, ⟨1, by omega⟩),
            Sum.inl (1, ⟨1, by omega⟩)} : Set _) → (kl6IsoTriPrism w).2 = true) := fun w ↦ by
        constructor <;> rintro (rfl | rfl | rfl) <;> rfl
      rcases hT₁' with hv₁ | hv₁ <;> rcases hT₂' with hv₂ | hv₂
      · exact (hne' (cycle_ext_of_verts_eq_of_length_three (by simpa using hT₁)
          (by simpa using hT₂) (hv₁.trans hv₂.symm))).elim
      · rw [(hsnd (e u)).1 (hv₁ ▸ hu'), (hsnd (e v)).2 (hv₂ ▸ hv')]; decide
      · rw [(hsnd (e u)).2 (hv₁ ▸ hu'), (hsnd (e v)).1 (hv₂ ▸ hv')]; decide
      · exact (hne' (cycle_ext_of_verts_eq_of_length_three (by simpa using hT₁)
          (by simpa using hT₂) (hv₁.trans hv₂.symm))).elim
    have hfst : p.1 = q.1 := by
      rcases hpq with ⟨_, h⟩ | ⟨h, _⟩
      · exact (hb_ne h).elim
      · exact h
    let φ : G ≃g kleeLadderGraph 2 :=
      ((e.trans kl6IsoTriPrism).trans (triPrismAut (Equiv.swap p.1 0) p.2)).trans
        kl6IsoTriPrism.symm
    refine ⟨2, le_rfl, φ, ?_, ?_⟩
    · change kl6IsoTriPrism.symm (Equiv.swap p.1 0 p.1, xor p.2 p.2) = Sum.inr false
      simp [kl6IsoTriPrism]
    · change kl6IsoTriPrism.symm (Equiv.swap p.1 0 q.1, xor q.2 p.2) = Sum.inr true
      rw [← hfst]
      have hxor : xor q.2 p.2 = true := by cases hq : q.2 <;> cases hp : p.2 <;> simp_all
      simp [hxor, kl6IsoTriPrism]
  · have h8 : 8 ≤ Fintype.card V := by obtain ⟨m, hm⟩ := hG.even_card; omega
    obtain ⟨_, ⟨e⟩, hfin⟩ := hG
    rw [iso_ncard_triangles_eq e] at h2
    obtain ⟨k, hk3, φ, hφu, hφv⟩ :=
      (twoTriProp_of_iso e (hfin.twoTriProp h8 h2)).2 T₁ T₂ hT₁ hT₂ hne u hu v hv huv
    exact ⟨k, by omega, φ, hφu, hφv⟩

/-- If a Klee-graph on at least 8 vertices has exactly two triangles joined by an edge, then it is
a Klee ladder. -/
theorem IsKleeGraph.isKleeLadder_of_adj_two_triangles [Fintype V] {G : SimpleGraph V}
    (hG : IsKleeGraph G) (h8 : 8 ≤ Fintype.card V)
    (h2 : {T : SimpleCycle G | T.length = 3}.ncard = 2)
    {T₁ T₂ : SimpleCycle G} (hT₁ : T₁.length = 3) (hT₂ : T₂.length = 3) (hne : T₁ ≠ T₂)
    {u v : V} (hu : u ∈ cycleVerts T₁) (hv : v ∈ cycleVerts T₂) (huv : G.Adj u v) :
    IsKleeLadder G :=
  let ⟨k, hk, φ, _, _⟩ :=
    hG.exists_iso_kleeLadderGraph_of_adj_two_triangles (by omega) h2 hT₁ hT₂ hne hu hv huv
  ⟨k, by omega, ⟨φ⟩⟩

end TwoTriangleStructure

end Papers.arxiv_2309_06944
