module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Yang, Robert Calderbank,
   "Spatially-Coupled QLDPC Codes", arXiv:2305.00137 (v6), https://arxiv.org/abs/2305.00137,
   DOI: https://doi.org/10.22331/q-2025-04-07-1693. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00137.FlexibleCyclesHGP44
public import Papers.arxiv_2305_00137.FlexibleCyclesHGP62
public import Papers.arxiv_2305_00137.FlexibleCycles
public import Papers.arxiv_2305_00137.GradientOptimizationExpectation
public import Papers.arxiv_2305_00137.CodeConstructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# General Lemma 2 HGP Cycle-Counting Formula and Double-Counting Counterexample

Complete formalization of Lemma 2 (`eq. (61)`, `eqn: count cycles sc HGP`) for 2D spatially
coupled hypergraph product codes with base matrices `A, B` and no zero-sum 4-cycles in `A` or
`B`:

1. `hgpFlexZeroCycles`: the `Finset` of zero-modular-sum flexible simple cycles of length
   `len` in `(tannerGraph A) □ (tannerGraph B)`.
2. Exact factor-length slice counts for `(2, 6)` via swap isomorphism, `(2g, 0)` and `(0, 2g)`
   for `g ≥ 2`, and emptiness of `(4, 2)` and `(2, 4)`.
3. `lemma2_count_cycles_sc_hgp` and `lemma2_count_cycles_sc_hgp_eq_repaired` bridging to
   `lemma2N6` and `lemma2N8Repaired`.
4. `hgpFlexZeroCycles_lifted2D_card`: 2D-SC `L₁ * L₂` lifted multiplicity of base-simple cycles.
5. `counterexample_lemma2_eq19_double_count`: concrete `1_{2×2}` counterexample with
   `L₁ = L₂ = 3` showing `lemma2N8Literal = 248 ≠ 124 = lemma2N8Repaired` for eq. (61).

All proofs use only standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_00137

section Lemma2Slices

/-- The `Finset` of flexible zero-2D-modular-sum simple cycles of length `len` in
`(tannerGraph A) □ (tannerGraph B)`. -/
noncomputable def hgpFlexZeroCycles {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    (L₁ L₂ : ℕ) (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (len : ℕ) :
    Finset (SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B))) :=
  let toHGP := simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
    (hgpTannerIsoBoxProd_symm_injective A B)
  @Finset.filter _ (fun γ ↦
    γ.length = len ∧
    SimpleCycle.HasAltSum2DModGen L₁ L₂
      (hgpPartition2D m₁ m₂ Pa Pb) (toHGP γ) (0, 0) ∧
    ∃ (m : ℕ) (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
      (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
      (u : (Fin n₂ × Fin r₁ ⊕ Fin r₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₁ ⊕ Fin r₂ × Fin r₁))
      (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) (hW : W.IsCycle),
      SimpleGraph.SimpleCycle.ofWalk W hW = toHGP γ ∧
      walkAltSum (hgpPartition m Pa' Pb') W ≠ 0) (Classical.decPred _)
    ((tannerGraph A) □ (tannerGraph B)).allSimpleCycles

/-- Membership characterization for `hgpFlexZeroCycles`. -/
@[simp]
theorem mem_hgpFlexZeroCycles_iff {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    (L₁ L₂ : ℕ) (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (len : ℕ) (γ : SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B))) :
    γ ∈ hgpFlexZeroCycles L₁ L₂ A B Pa Pb len ↔
      γ.length = len ∧
      SimpleCycle.HasAltSum2DModGen L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
        (simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
          (hgpTannerIsoBoxProd_symm_injective A B) γ) (0, 0) ∧
      ∃ (m : ℕ) (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
        (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
        (u : (Fin n₂ × Fin r₁ ⊕ Fin r₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₁ ⊕ Fin r₂ × Fin r₁))
        (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) (hW : W.IsCycle),
        SimpleGraph.SimpleCycle.ofWalk W hW =
          simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
            (hgpTannerIsoBoxProd_symm_injective A B) γ ∧
        walkAltSum (hgpPartition m Pa' Pb') W ≠ 0 := by
  rw [hgpFlexZeroCycles]
  simp only [Finset.mem_filter, SimpleGraph.mem_allSimpleCycles, true_and]

/-- Left box-product length of any cycle in `(tannerGraph A) □ (tannerGraph B)` is even. -/
theorem boxLeftLength_even {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B))) :
    Even (boxLeftLength γ) := by
  obtain ⟨_, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [boxLeftLength_ofWalk]
  exact tannerWalk_even_length w.ofBoxProdLeft

/-- Right box-product length of any cycle in `(tannerGraph A) □ (tannerGraph B)` is even. -/
theorem boxRightLength_even {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B))) :
    Even (boxRightLength γ) := by
  obtain ⟨_, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [boxRightLength_ofWalk]
  exact tannerWalk_even_length w.ofBoxProdRight

private def boxProdSwapIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H) ≃g (H □ G) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [SimpleGraph.boxProd_adj, Equiv.coe_fn_mk]
    tauto

private theorem ofBoxProdLeft_map_swap {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      (w.map (boxProdSwapIso G H).toHom).ofBoxProdLeft = w.ofBoxProdRight
  | _, _, .nil => rfl
  | (a, b), (c, d), .cons (v := (y₁, y₂)) h rest => by
    have ih := ofBoxProdLeft_map_swap rest
    rcases SimpleGraph.boxProd_adj.mp h with ⟨_, h2⟩ | ⟨hH, h1⟩
    · dsimp only at h2; subst h2
      have hL := ofBoxProdLeft_cons_right (G := H) (H := G) (a := b) (b₁ := a) (b₂ := y₁)
        (z := (d, c)) ((boxProdSwapIso G H).toHom.map_rel h) (rest.map (boxProdSwapIso G H).toHom)
      rw [SimpleGraph.Walk.map_cons]
      exact hL.trans (ih.trans (ofBoxProdRight_cons_left h rest).symm)
    · dsimp only at h1; subst h1
      have hL := ofBoxProdLeft_cons_left (G := H) (H := G) (a₁ := b) (a₂ := y₂) (b := a)
        (z := (d, c)) ((boxProdSwapIso G H).toHom.map_rel h) hH
        (rest.map (boxProdSwapIso G H).toHom)
      rw [SimpleGraph.Walk.map_cons]
      exact hL.trans ((congrArg (SimpleGraph.Walk.cons hH) ih).trans
        (ofBoxProdRight_cons_right h hH rest).symm)

private theorem ofBoxProdRight_map_swap {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q),
      (w.map (boxProdSwapIso G H).toHom).ofBoxProdRight = w.ofBoxProdLeft
  | _, _, .nil => rfl
  | (a, b), (c, d), .cons (v := (y₁, y₂)) h rest => by
    have ih := ofBoxProdRight_map_swap rest
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h2⟩ | ⟨_, h1⟩
    · dsimp only at h2; subst h2
      have hL := ofBoxProdRight_cons_right (G := H) (H := G) (a := b) (b₁ := a) (b₂ := y₁)
        (z := (d, c)) ((boxProdSwapIso G H).toHom.map_rel h) hG
        (rest.map (boxProdSwapIso G H).toHom)
      rw [SimpleGraph.Walk.map_cons]
      exact hL.trans ((congrArg (SimpleGraph.Walk.cons hG) ih).trans
        (ofBoxProdLeft_cons_left h hG rest).symm)
    · dsimp only at h1; subst h1
      have hL := ofBoxProdRight_cons_left (G := H) (H := G) (a₁ := b) (a₂ := y₂) (b := a)
        (z := (d, c)) ((boxProdSwapIso G H).toHom.map_rel h)
        (rest.map (boxProdSwapIso G H).toHom)
      rw [SimpleGraph.Walk.map_cons]
      exact hL.trans (ih.trans (ofBoxProdLeft_cons_right h rest).symm)

private theorem mem_hgpFlexZeroCycles_swap_iff {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    (L₁ L₂ : ℕ) (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (len : ℕ) (γ : SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B))) :
    simpleCycleMap (boxProdSwapIso (tannerGraph A) (tannerGraph B)).toHom
        (boxProdSwapIso (tannerGraph A) (tannerGraph B)).injective γ ∈
      hgpFlexZeroCycles L₁ L₂ B A Pb Pa len ↔
    γ ∈ hgpFlexZeroCycles L₁ L₂ A B Pa Pb len := by
  classical
  obtain ⟨q, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  let sw := boxProdSwapIso (tannerGraph A) (tannerGraph B)
  have hsw_inj : Function.Injective sw.toHom := sw.injective
  have hcyc_eq : simpleCycleMap sw.toHom hsw_inj (SimpleGraph.SimpleCycle.ofWalk w hw) =
      SimpleGraph.SimpleCycle.ofWalk (w.map sw.toHom) (hw.map hsw_inj) :=
    simpleCycleMap_ofWalk sw.toHom hsw_inj w hw
  have hof_AB : simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
      (hgpTannerIsoBoxProd_symm_injective A B) (SimpleGraph.SimpleCycle.ofWalk w hw) =
      SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw) := by
    rw [simpleCycleMap_ofWalk]; rfl
  have hof_BA : simpleCycleMap (hgpTannerIsoBoxProd B A).symm.toHom
      (hgpTannerIsoBoxProd_symm_injective B A)
      (SimpleGraph.SimpleCycle.ofWalk (w.map sw.toHom) (hw.map hsw_inj)) =
      SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk (w.map sw.toHom))
        (ofBoxWalk_isCycle (hw.map hsw_inj)) := by
    rw [simpleCycleMap_ofWalk]; rfl
  have halt_eq : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pb Pa) (ofBoxWalk (w.map sw.toHom)) =
      walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) (ofBoxWalk w) := by
    ext <;>
    · simp only [walkAltSum2DMod_def, hgpPartition2D_map_fst, hgpPartition2D_map_snd,
        walkAltSum_ofBoxWalk]
      dsimp only [sw]
      rw [ofBoxProdLeft_map_swap, ofBoxProdRight_map_swap, add_comm]
      congr 2
  have hmod_iff :
      SimpleCycle.HasAltSum2DModGen L₁ L₂ (hgpPartition2D m₁ m₂ Pb Pa)
        (SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk (w.map sw.toHom))
          (ofBoxWalk_isCycle (hw.map hsw_inj))) (0, 0) ↔
      SimpleCycle.HasAltSum2DModGen L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
        (SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw)) (0, 0) := by
    constructor <;> intro h
    · rcases hasAltSum2DModGen_unique L₁ L₂ _ (hasAltSum2DModGen_of_ofWalk L₁ L₂ _
        (ofBoxWalk (w.map sw.toHom)) (ofBoxWalk_isCycle (hw.map hsw_inj))) h with h0 | h0
      · rw [← h0.symm, halt_eq]
        exact hasAltSum2DModGen_of_ofWalk L₁ L₂ _ (ofBoxWalk w) (ofBoxWalk_isCycle hw)
      · have hw0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pb Pa)
            (ofBoxWalk (w.map sw.toHom)) = (0, 0) := neg_eq_zero.mp h0.symm
        rw [← hw0, halt_eq]
        exact hasAltSum2DModGen_of_ofWalk L₁ L₂ _ (ofBoxWalk w) (ofBoxWalk_isCycle hw)
    · rcases hasAltSum2DModGen_unique L₁ L₂ _ (hasAltSum2DModGen_of_ofWalk L₁ L₂ _
        (ofBoxWalk w) (ofBoxWalk_isCycle hw)) h with h0 | h0
      · rw [← h0.symm, ← halt_eq]
        exact hasAltSum2DModGen_of_ofWalk L₁ L₂ _ (ofBoxWalk (w.map sw.toHom))
          (ofBoxWalk_isCycle (hw.map hsw_inj))
      · have hw0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
            (ofBoxWalk w) = (0, 0) := neg_eq_zero.mp h0.symm
        rw [← hw0, ← halt_eq]
        exact hasAltSum2DModGen_of_ofWalk L₁ L₂ _ (ofBoxWalk (w.map sw.toHom))
          (ofBoxWalk_isCycle (hw.map hsw_inj))
  have hflex_iff :
      (∃ (m : ℕ) (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
        (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
        (u : (Fin n₁ × Fin r₂ ⊕ Fin r₁ × Fin n₂) ⊕ (Fin n₁ × Fin n₂ ⊕ Fin r₁ × Fin r₂))
        (W : (tannerGraph (hgpBaseMatrix B A)).Walk u u) (hW : W.IsCycle),
        SimpleGraph.SimpleCycle.ofWalk W hW =
          SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk (w.map sw.toHom))
            (ofBoxWalk_isCycle (hw.map hsw_inj)) ∧ walkAltSum (hgpPartition m Pb' Pa') W ≠ 0) ↔
      (∃ (m : ℕ) (Pa' : Matrix (Fin r₁) (Fin n₁) (Fin (m + 1)))
        (Pb' : Matrix (Fin r₂) (Fin n₂) (Fin (m + 1)))
        (u : (Fin n₂ × Fin r₁ ⊕ Fin r₂ × Fin n₁) ⊕ (Fin n₂ × Fin n₁ ⊕ Fin r₂ × Fin r₁))
        (W : (tannerGraph (hgpBaseMatrix A B)).Walk u u) (hW : W.IsCycle),
        SimpleGraph.SimpleCycle.ofWalk W hW =
          SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw) ∧
          walkAltSum (hgpPartition m Pa' Pb') W ≠ 0) := by
    constructor
    · rintro ⟨m, Pb', Pa', u, W, hW, heq, hne⟩
      have hW0 : walkAltSum (hgpPartition m Pb' Pa') (ofBoxWalk (w.map sw.toHom)) ≠ 0 := by
        rcases walkAltSum_eq_or_neg_of_ofWalk_eq (hgpPartition m Pb' Pa') hW
          (ofBoxWalk_isCycle (hw.map hsw_inj)) heq with h | h <;> intro hz
        · rw [hz] at h; exact hne h.symm
        · rw [hz] at h; exact hne (neg_eq_zero.mp h.symm)
      refine ⟨m, Pa', Pb', _, ofBoxWalk w, ofBoxWalk_isCycle hw, rfl, ?_⟩
      rw [walkAltSum_ofBoxWalk]
      rw [walkAltSum_ofBoxWalk] at hW0
      dsimp only [sw] at hW0
      rw [ofBoxProdLeft_map_swap, ofBoxProdRight_map_swap, add_comm] at hW0
      exact hW0
    · rintro ⟨m, Pa', Pb', u, W, hW, heq, hne⟩
      have hW0 : walkAltSum (hgpPartition m Pa' Pb') (ofBoxWalk w) ≠ 0 := by
        rcases walkAltSum_eq_or_neg_of_ofWalk_eq (hgpPartition m Pa' Pb') hW
          (ofBoxWalk_isCycle hw) heq with h | h <;> intro hz
        · rw [hz] at h; exact hne h.symm
        · rw [hz] at h; exact hne (neg_eq_zero.mp h.symm)
      refine ⟨m, Pb', Pa', _, ofBoxWalk (w.map sw.toHom), ofBoxWalk_isCycle (hw.map hsw_inj), rfl,
        ?_⟩
      rw [walkAltSum_ofBoxWalk]
      dsimp only [sw]
      rw [ofBoxProdLeft_map_swap, ofBoxProdRight_map_swap, add_comm]
      rwa [walkAltSum_ofBoxWalk] at hW0
  rw [hcyc_eq, mem_hgpFlexZeroCycles_iff, mem_hgpFlexZeroCycles_iff, hof_AB, hof_BA,
    SimpleGraph.SimpleCycle.length_ofWalk, SimpleGraph.SimpleCycle.length_ofWalk,
    SimpleGraph.Walk.length_map, hmod_iff, hflex_iff]

private theorem swap_boxLeftLength {r₁ n₁ r₂ n₂ : ℕ}
    {A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (γ : SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B))) :
    boxLeftLength (simpleCycleMap (boxProdSwapIso (tannerGraph A) (tannerGraph B)).toHom
      (boxProdSwapIso (tannerGraph A) (tannerGraph B)).injective γ) = boxRightLength γ := by
  classical
  obtain ⟨_, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  rw [simpleCycleMap_ofWalk, boxLeftLength_ofWalk, boxRightLength_ofWalk]
  exact congrArg SimpleGraph.Walk.length (ofBoxProdLeft_map_swap w)

private theorem card_filter_swap_eq {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    (L₁ L₂ : ℕ) (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (len k : ℕ) (hk : k ≤ len) :
    ((hgpFlexZeroCycles L₁ L₂ A B Pa Pb len).filter fun γ ↦ boxLeftLength γ = k).card =
    ((hgpFlexZeroCycles L₁ L₂ B A Pb Pa len).filter fun γ ↦ boxLeftLength γ = len - k).card := by
  classical
  let sw := boxProdSwapIso (tannerGraph A) (tannerGraph B)
  let sw' := boxProdSwapIso (tannerGraph B) (tannerGraph A)
  refine Finset.card_bij (fun γ _ ↦ simpleCycleMap sw.toHom sw.injective γ) ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.mem_filter] at hγ ⊢
    refine ⟨(mem_hgpFlexZeroCycles_swap_iff L₁ L₂ A B Pa Pb len γ).mpr hγ.1, ?_⟩
    have hsum := boxLeftLength_add_boxRightLength γ
    have hlen : γ.length = len := (mem_hgpFlexZeroCycles_iff _ _ _ _ _ _ _ _ |>.mp hγ.1).1
    dsimp only [sw]
    rw [swap_boxLeftLength]
    rw [hlen, hγ.2] at hsum; omega
  · exact fun _ _ _ _ h ↦ simpleCycleMap_injective _ _ h
  · intro δ hδ
    simp only [Finset.mem_filter] at hδ
    refine ⟨simpleCycleMap sw'.toHom sw'.injective δ, ?_, ?_⟩
    · have hmem := (mem_hgpFlexZeroCycles_swap_iff L₁ L₂ B A Pb Pa len δ).mpr hδ.1
      have hsum := boxLeftLength_add_boxRightLength δ
      have hlen : δ.length = len := (mem_hgpFlexZeroCycles_iff _ _ _ _ _ _ _ _ |>.mp hδ.1).1
      rw [Finset.mem_filter]
      refine ⟨hmem, ?_⟩
      dsimp only [sw']
      rw [swap_boxLeftLength]; omega
    · obtain ⟨_, w, hw, rfl⟩ := δ.exists_ofWalk_eq
      rw [simpleCycleMap_ofWalk, simpleCycleMap_ofWalk]
      ext e
      simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.Walk.edges_map,
        List.mem_map]
      constructor
      · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
        induction e₀ using Sym2.ind with
        | _ a b => exact he₀
      · intro he
        refine ⟨Sym2.map sw'.toHom e, ⟨e, he, rfl⟩, ?_⟩
        induction e using Sym2.ind with
        | _ a b => rfl

/-- Exact `(2, 6)` zero-modular-sum flexible 8-cycle count in `(tannerGraph A) □ (tannerGraph B)`
under `hno4B`. -/
theorem hgp26Lift_card {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hno4B : ∀ δ ∈ tannerSimpleCycles B 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pb δ (0, 0)) :
    ((hgpFlexZeroCycles L₁ L₂ A B Pa Pb 8).filter fun γ ↦ boxLeftLength γ = 2).card =
      30 * numSimpleCyclesAltSum L₁ L₂ Pb B 3 (0, 0) * numEdges A := by
  classical
  rw [card_filter_swap_eq L₁ L₂ A B Pa Pb 8 2 (by decide)]
  convert hgp62Lift_card L₁ L₂ B A Pb Pa hno4B using 1
  congr 1
  ext γ
  simp only [Finset.mem_filter, mem_hgpFlexZeroCycles_iff, SimpleGraph.mem_allSimpleCycles,
    true_and]
  tauto

private def leftFiberHom {V W : Type*} (G : SimpleGraph V) {H : SimpleGraph W} (v₀ : W) :
    G →g (G □ H) where
  toFun a := (a, v₀)
  map_rel' h := SimpleGraph.boxProd_adj_left.mpr h

private theorem leftFiberHom_injective {V W : Type*} (G : SimpleGraph V) {H : SimpleGraph W}
    (v₀ : W) : Function.Injective (leftFiberHom G (H := H) v₀) :=
  fun _ _ h ↦ (Prod.mk.inj h).1

private theorem ofBoxProdLeft_copy {V W : Type*} [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] {p q p' q' : V × W}
    (w : (G □ H).Walk p q) (hp : p = p') (hq : q = q') :
    (w.copy hp hq).ofBoxProdLeft =
      w.ofBoxProdLeft.copy (congrArg Prod.fst hp) (congrArg Prod.fst hq) := by
  subst hp; subst hq; rfl

private theorem ofBoxProdLeft_boxProdLeft {V W : Type*} [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] (v₀ : W) :
    ∀ {a₁ a₂ : V} (w : G.Walk a₁ a₂), (w.boxProdLeft H v₀).ofBoxProdLeft = w
  | _, _, .nil => rfl
  | _, _, .cons h rest => by
    change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_left.mpr h)
      (rest.boxProdLeft H v₀)).ofBoxProdLeft = SimpleGraph.Walk.cons h rest
    rw [ofBoxProdLeft_cons_left _ h, ofBoxProdLeft_boxProdLeft v₀ rest]

private theorem walk_length_boxProdLeft {V W : Type*} {G : SimpleGraph V} (H : SimpleGraph W)
    (v₀ : W) : ∀ {a₁ a₂ : V} (w : G.Walk a₁ a₂), (w.boxProdLeft H v₀).length = w.length
  | _, _, .nil => rfl
  | _, _, .cons h rest => by
    change (SimpleGraph.Walk.cons (SimpleGraph.boxProd_adj_left.mpr h)
      (rest.boxProdLeft H v₀)).length = (SimpleGraph.Walk.cons h rest).length
    simp [walk_length_boxProdLeft H v₀ rest]

private theorem walk_map_leftFiberHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (v₀ : W) : ∀ {a₁ a₂ : V} (w : G.Walk a₁ a₂),
      w.map (leftFiberHom G (H := H) v₀) = w.boxProdLeft H v₀
  | _, _, .nil => rfl
  | _, _, .cons h rest => by
    rw [SimpleGraph.Walk.map_cons, walk_map_leftFiberHom v₀ rest]
    rfl

private theorem boxProdRight_const_of_length_zero {V W : Type*} [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] :
    ∀ {p q : V × W} (w : (G □ H).Walk p q), w.ofBoxProdRight.length = 0 →
      ∃ (hpq : p.2 = q.2) (wL : G.Walk p.1 q.1),
        w = (wL.boxProdLeft H p.2).copy rfl (Prod.ext (rfl : q.1 = q.1) hpq)
  | (_, _), (_, _), .nil => fun _ ↦ ⟨rfl, .nil, rfl⟩
  | (a₁, b₁), (a₃, b₃), .cons h rest => fun h0 ↦ by
    rcases SimpleGraph.boxProd_adj.mp h with ⟨hG, h12⟩ | ⟨hH, h12⟩
    · dsimp only at h12; subst h12
      rw [ofBoxProdRight_cons_left] at h0
      obtain ⟨h23, wL, hw_eq⟩ := boxProdRight_const_of_length_zero rest h0
      refine ⟨h23, .cons hG wL, ?_⟩
      cases h23
      rw [hw_eq]
      rfl
    · dsimp only at h12; subst h12
      rw [ofBoxProdRight_cons_right h hH] at h0
      simp at h0

/-- Exact `(2g, 0)` zero-modular-sum flexible `(2g)`-cycle count (`g ≥ 2`). -/
theorem hgpFiberLeftLift_card {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (g : ℕ) (hg : 2 ≤ g) :
    ((hgpFlexZeroCycles L₁ L₂ A B Pa Pb (2 * g)).filter
        fun γ ↦ boxLeftLength γ = 2 * g).card =
      numSimpleCyclesAltSum L₁ L₂ Pa A g (0, 0) * (n₂ + r₂) := by
  classical
  let S := (tannerSimpleCycles A g).filter (fun γA ↦ SimpleCycle.HasAltSum2DMod L₁ L₂ Pa γA (0, 0))
  have hS_card : S.card = numSimpleCyclesAltSum L₁ L₂ Pa A g (0, 0) := by
    rw [numSimpleCyclesAltSum_def]
    congr 1; ext γA
    simp only [S, Finset.mem_filter, SimpleCycle.hasAltSum2DMod_zero_iff_canonAltSum2DMod]
  rw [← hS_card, show n₂ + r₂ = Fintype.card (Fin r₂ ⊕ Fin n₂) by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm]]
  rw [show S.card * Fintype.card (Fin r₂ ⊕ Fin n₂) =
      (S ×ˢ (Finset.univ : Finset (Fin r₂ ⊕ Fin n₂))).card by
    rw [Finset.card_product, Finset.card_univ]]
  refine (Finset.card_bij
    (fun (p : SimpleGraph.SimpleCycle (tannerGraph A) × (Fin r₂ ⊕ Fin n₂)) _ ↦
      simpleCycleMap (leftFiberHom (tannerGraph A) p.2)
        (leftFiberHom_injective (tannerGraph A) p.2) p.1)
    ?_ ?_ ?_).symm
  · rintro ⟨γA, v₀⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, mem_tannerSimpleCycles_iff, Finset.mem_univ,
      and_true, S] at hp
    rcases hp with ⟨hγA_len, hγA_zero⟩
    obtain ⟨u, w, hw, rfl⟩ := γA.exists_ofWalk_eq
    have hw_len : w.length = 2 * g := by simpa using hγA_len
    let wB := w.boxProdLeft (tannerGraph B) v₀
    have hwB : wB.IsCycle := by
      dsimp only [wB]
      rw [← walk_map_leftFiberHom v₀ w]
      exact hw.map (leftFiberHom_injective (tannerGraph A) v₀)
    have hmap_eq : simpleCycleMap (leftFiberHom (tannerGraph A) v₀)
        (leftFiberHom_injective (tannerGraph A) v₀) (SimpleGraph.SimpleCycle.ofWalk w hw) =
        SimpleGraph.SimpleCycle.ofWalk wB hwB := by
      rw [simpleCycleMap_ofWalk (leftFiberHom (tannerGraph A) v₀)
        (leftFiberHom_injective (tannerGraph A) v₀) w hw]
      ext e
      rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
        SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, walk_map_leftFiberHom]
      rfl
    have hbox_eq : simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B) (SimpleGraph.SimpleCycle.ofWalk wB hwB) =
        SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk wB) (ofBoxWalk_isCycle hwB) := by
      rw [simpleCycleMap_ofWalk]; rfl
    rw [Finset.mem_filter, mem_hgpFlexZeroCycles_iff, hmap_eq, hbox_eq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.SimpleCycle.length_ofWalk]
      dsimp only [wB]
      rw [walk_length_boxProdLeft, hw_len]
    · have h0 : walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) (ofBoxWalk wB) = (0, 0) := by
        have hW0 : walkAltSum2DMod L₁ L₂ Pa w = (0, 0) := by
          rcases SimpleCycle.hasAltSum2DMod_unique L₁ L₂ Pa
            (SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ Pa w hw) hγA_zero with h | h
          · exact h.symm
          · exact neg_eq_zero.mp h.symm
        ext <;>
        · simp only [walkAltSum2DMod_def, hgpPartition2D_map_fst, hgpPartition2D_map_snd,
            walkAltSum_ofBoxWalk]
          dsimp only [wB]
          rw [ofBoxProdLeft_boxProdLeft, ofBoxProdRight_boxProdLeft, walkAltSum_nil, add_zero]
          first | exact congrArg Prod.fst hW0 | exact congrArg Prod.snd hW0
      rw [← h0]; exact hasAltSum2DModGen_of_ofWalk L₁ L₂ _ (ofBoxWalk wB) (ofBoxWalk_isCycle hwB)
    · obtain ⟨e, he⟩ := walkSignedEdgeCount_ne_zero_of_isCycle hw
      let Pa' : Matrix (Fin r₁) (Fin n₁) (Fin 2) := Matrix.of fun i j ↦ if (i, j) = e then 1 else 0
      refine ⟨1, Pa', 0, _, ofBoxWalk wB, ofBoxWalk_isCycle hwB, rfl, ?_⟩
      dsimp only [wB]
      rw [walkAltSum_ofBoxWalk, ofBoxProdLeft_boxProdLeft, ofBoxProdRight_boxProdLeft,
        walkAltSum_nil, add_zero, walkAltSum_eq_sum_signedEdgeCount, Finset.sum_eq_single e]
      · simp [Pa', he]
      · intro q _ hqe; simp [Pa', hqe]
      · exact fun hm ↦ absurd (Finset.mem_univ e) hm
    · rw [boxLeftLength_ofWalk]
      dsimp only [wB]
      rw [ofBoxProdLeft_boxProdLeft, hw_len]
  · rintro ⟨γA, v₀⟩ hp₁ ⟨γA', v₀'⟩ hp₂ heq
    simp only [Finset.mem_product, Finset.mem_filter, mem_tannerSimpleCycles_iff, Finset.mem_univ,
      and_true, S] at hp₁ hp₂
    obtain ⟨u, w, hw, rfl⟩ := γA.exists_ofWalk_eq
    obtain ⟨u', w', hw', rfl⟩ := γA'.exists_ofWalk_eq
    have hw_len : w.length = 2 * g := by simpa using hp₁.1
    have hw_ne : w.edges ≠ [] := by
      intro hnil
      have h0 : w.edges.length = 0 := by rw [hnil]; rfl
      rw [SimpleGraph.Walk.length_edges, hw_len] at h0; omega
    obtain ⟨e₀, he₀_mem⟩ := List.exists_mem_of_ne_nil w.edges hw_ne
    have he_img : Sym2.map (leftFiberHom (tannerGraph A) (H := tannerGraph B) v₀) e₀ ∈
        (simpleCycleMap (leftFiberHom (tannerGraph A) (H := tannerGraph B) v₀)
          (leftFiberHom_injective (tannerGraph A) (H := tannerGraph B) v₀)
          (SimpleGraph.SimpleCycle.ofWalk w hw)).edges := by
      rw [simpleCycleMap_edges, Finset.mem_map]
      exact ⟨e₀, (SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff w hw _).mpr he₀_mem, rfl⟩
    rw [heq, simpleCycleMap_edges, Finset.mem_map] at he_img
    rcases he_img with ⟨e₁, _, he_eq⟩
    have hv : v₀ = v₀' := by
      have hsnd := congrArg (Sym2.map Prod.snd) he_eq
      induction e₀ using Sym2.ind with
      | _ x y => induction e₁ using Sym2.ind with
        | _ x' y' =>
          change s(v₀', v₀') = s(v₀, v₀) at hsnd
          rw [Sym2.eq_iff] at hsnd
          rcases hsnd with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.symm
    subst hv
    exact Prod.ext (simpleCycleMap_injective _ _ heq) rfl
  · intro γ hγ
    simp only [Finset.mem_filter, mem_hgpFlexZeroCycles_iff] at hγ
    obtain ⟨⟨hlen, hzero, _⟩, hL⟩ := hγ
    obtain ⟨⟨u, v₀⟩, w, hw, rfl⟩ := γ.exists_ofWalk_eq
    have hw_len : w.length = 2 * g := by simpa using hlen
    have hwR0 : w.ofBoxProdRight.length = 0 := by
      have hsum := boxLeftLength_add_boxRightLength (SimpleGraph.SimpleCycle.ofWalk w hw)
      rw [hL, hlen, boxRightLength_ofWalk] at hsum; omega
    obtain ⟨_, wL, hw_eq⟩ := boxProdRight_const_of_length_zero w hwR0
    have hwL_len : wL.length = 2 * g := by
      have := congrArg SimpleGraph.Walk.length hw_eq
      rw [SimpleGraph.Walk.length_copy, walk_length_boxProdLeft] at this
      omega
    have hwL_cyc : wL.IsCycle := by
      have hmap : (wL.map (leftFiberHom (tannerGraph A) (H := tannerGraph B) v₀)).IsCycle := by
        rw [walk_map_leftFiberHom]
        have hcp : wL.boxProdLeft (tannerGraph B) v₀ = w := by rw [hw_eq]; simp
        rw [hcp]; exact hw
      exact isCycle_of_three_le_length_nodup wL (by omega) (List.Nodup.of_map _
        (by rw [List.map_tail, ← SimpleGraph.Walk.support_map]; exact hmap.support_nodup))
    let γA := SimpleGraph.SimpleCycle.ofWalk wL hwL_cyc
    have hγA_zero : SimpleCycle.HasAltSum2DMod L₁ L₂ Pa γA (0, 0) := by
      have hof : simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
          (hgpTannerIsoBoxProd_symm_injective A B) (SimpleGraph.SimpleCycle.ofWalk w hw) =
          SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw) := by
        rw [simpleCycleMap_ofWalk]; rfl
      rw [hof] at hzero
      have hofL : w.ofBoxProdLeft = wL := by
        rw [hw_eq, ofBoxProdLeft_copy]; exact ofBoxProdLeft_boxProdLeft v₀ wL
      have hzR : ∀ p : Fin r₂ × Fin n₂, walkSignedEdgeCount w.ofBoxProdRight p = 0 := by
        intro p
        cases hwr : w.ofBoxProdRight with
        | nil => exact walkSignedEdgeCount_nil _ p
        | cons _ _ => simp [hwr] at hwR0
      have hres := hasAltSum2DMod_left_of_right_zero L₁ L₂ Pa Pb w hw
        (hofL ▸ hwL_cyc) hzR hzero
      have hcyc_eq : γA = SimpleGraph.SimpleCycle.ofWalk w.ofBoxProdLeft (hofL ▸ hwL_cyc) := by
        ext e; simp [γA, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hofL]
      rw [hcyc_eq]; exact hres
    refine ⟨(γA, v₀), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨(mem_tannerSimpleCycles_iff A g γA).mpr (by simpa [γA] using hwL_len), hγA_zero⟩,
      Finset.mem_univ _⟩, ?_⟩
    rw [simpleCycleMap_ofWalk (leftFiberHom (tannerGraph A) v₀)
      (leftFiberHom_injective (tannerGraph A) v₀) wL hwL_cyc]
    ext e
    rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
      walk_map_leftFiberHom, hw_eq, SimpleGraph.Walk.edges_copy]
    rfl

/-- Exact `(0, 2g)` zero-modular-sum flexible `(2g)`-cycle count (`g ≥ 2`). -/
theorem hgpFiberRightLift_card {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (g : ℕ) (hg : 2 ≤ g) :
    ((hgpFlexZeroCycles L₁ L₂ A B Pa Pb (2 * g)).filter fun γ ↦ boxLeftLength γ = 0).card =
      numSimpleCyclesAltSum L₁ L₂ Pb B g (0, 0) * (n₁ + r₁) := by
  rw [card_filter_swap_eq L₁ L₂ A B Pa Pb (2 * g) 0 (Nat.zero_le _), Nat.sub_zero]
  exact hgpFiberLeftLift_card L₁ L₂ B A Pb Pa g hg

/-- No zero-sum flexible 6-cycle in `(tannerGraph A) □ (tannerGraph B)` has `(4, 2)` factor
lengths under `hno4A`. -/
theorem hgp42_empty {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hno4A : ∀ δ ∈ tannerSimpleCycles A 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pa δ (0, 0)) :
    (hgpFlexZeroCycles L₁ L₂ A B Pa Pb 6).filter (fun γ ↦ boxLeftLength γ = 4) = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro γ hγ
  simp only [Finset.mem_filter, mem_hgpFlexZeroCycles_iff] at hγ
  rcases hγ with ⟨⟨h6, hzero, m, Pa', Pb', u, W, hW, hW_cyc, hW_ne⟩, hL4⟩
  obtain ⟨q, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  have hwL4 : w.ofBoxProdLeft.length = 4 := by rw [boxLeftLength_ofWalk] at hL4; exact hL4
  have hwR2 : w.ofBoxProdRight.length = 2 := by
    have hsum := SimpleGraph.Walk.length_boxProd w
    have hlen : w.length = 6 := by simpa using h6
    omega
  have hzR : ∀ p : Fin r₂ × Fin n₂, walkSignedEdgeCount w.ofBoxProdRight p = 0 :=
    fun p ↦ walkSignedEdgeCount_eq_zero_of_length_two w.ofBoxProdRight hwR2 p
  have hbox_of : simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
      (hgpTannerIsoBoxProd_symm_injective A B) (SimpleGraph.SimpleCycle.ofWalk w hw) =
      SimpleGraph.SimpleCycle.ofWalk (ofBoxWalk w) (ofBoxWalk_isCycle hw) := by
    rw [simpleCycleMap_ofWalk]; rfl
  rcases bipartite_closedWalk_length_four w.ofBoxProdLeft hwL4 with hwL | hzL
  · rw [hbox_of] at hzero
    exact hno4A _ ((mem_tannerSimpleCycles_iff A 2 _).mpr (by simpa using hwL4))
      (hasAltSum2DMod_left_of_right_zero L₁ L₂ Pa Pb w hw hwL hzR hzero)
  · have hW0 : walkAltSum (hgpPartition m Pa' Pb') (ofBoxWalk w) = 0 := by
      rw [walkAltSum_ofBoxWalk, walkAltSum_eq_sum_signedEdgeCount,
        walkAltSum_eq_sum_signedEdgeCount]
      simp_rw [hzL, hzR]; simp
    rcases walkAltSum_eq_or_neg_of_ofWalk_eq (hgpPartition m Pa' Pb') (ofBoxWalk_isCycle hw) hW
      (hW_cyc.trans hbox_of).symm with hsum | hsum
    · exact hW_ne (by rw [hsum, hW0])
    · exact hW_ne (by rw [hsum, hW0, neg_zero])

/-- No zero-sum flexible 6-cycle in `(tannerGraph A) □ (tannerGraph B)` has `(2, 4)` factor
lengths under `hno4B`. -/
theorem hgp24_empty {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ)
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hno4B : ∀ δ ∈ tannerSimpleCycles B 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pb δ (0, 0)) :
    (hgpFlexZeroCycles L₁ L₂ A B Pa Pb 6).filter (fun γ ↦ boxLeftLength γ = 2) = ∅ := by
  rw [← Finset.card_eq_zero, card_filter_swap_eq L₁ L₂ A B Pa Pb 6 2 (by decide),
    hgp42_empty L₁ L₂ B A Pb Pa hno4B, Finset.card_empty]

end Lemma2Slices

section Lemma2Main

/-- **Lemma 2 (`eq. (61)`, `eqn: count cycles sc HGP`)**: exact count of flexible
zero-2D-modular-sum simple cycles of lengths `6` and `8` in `(tannerGraph A) □ (tannerGraph B)`
under the no-zero-4-cycle assumptions on `A` and `B`. -/
theorem lemma2_count_cycles_sc_hgp {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ} (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hno4A : ∀ δ ∈ tannerSimpleCycles A 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pa δ (0, 0))
    (hno4B : ∀ δ ∈ tannerSimpleCycles B 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ Pb δ (0, 0)) :
    (hgpFlexZeroCycles L₁ L₂ A B Pa Pb 6).card =
      numSimpleCyclesAltSum L₁ L₂ Pa A 3 (0, 0) * (n₂ + r₂) +
      numSimpleCyclesAltSum L₁ L₂ Pb B 3 (0, 0) * (n₁ + r₁) ∧
    (hgpFlexZeroCycles L₁ L₂ A B Pa Pb 8).card =
      numSimpleCyclesAltSum L₁ L₂ Pa A 4 (0, 0) * (n₂ + r₂) +
      numSimpleCyclesAltSum L₁ L₂ Pb B 4 (0, 0) * (n₁ + r₁) +
      30 * (numSimpleCyclesAltSum L₁ L₂ Pa A 3 (0, 0) * numEdges B +
        numSimpleCyclesAltSum L₁ L₂ Pb B 3 (0, 0) * numEdges A) +
      124 * ∑ v : ZMod L₁ × ZMod L₂,
        numSimpleCyclesAltSum L₁ L₂ Pa A 2 v *
          (numSimpleCyclesAltSum L₁ L₂ Pb B 2 v + numSimpleCyclesAltSum L₁ L₂ Pb B 2 (-v)) := by
  classical
  constructor
  · have hpart : ∀ γ ∈ hgpFlexZeroCycles L₁ L₂ A B Pa Pb 6,
        boxLeftLength γ ∈ ({0, 2, 4, 6} : Finset ℕ) := by
      intro γ hγ
      have hlen : γ.length = 6 := ((mem_hgpFlexZeroCycles_iff _ _ _ _ _ _ _ _).mp hγ).1
      have hsum := boxLeftLength_add_boxRightLength γ
      rcases boxLeftLength_even γ with ⟨a, ha⟩
      rcases boxRightLength_even γ with ⟨b, hb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [Finset.card_eq_sum_card_fiberwise (t := ({0, 2, 4, 6} : Finset ℕ)) hpart]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff]
    rw [hgpFiberRightLift_card L₁ L₂ A B Pa Pb 3 (by decide),
      hgp24_empty L₁ L₂ A B Pa Pb hno4B, hgp42_empty L₁ L₂ A B Pa Pb hno4A,
      hgpFiberLeftLift_card L₁ L₂ A B Pa Pb 3 (by decide), Finset.card_empty]
    ring
  · have hpart : ∀ γ ∈ hgpFlexZeroCycles L₁ L₂ A B Pa Pb 8,
        boxLeftLength γ ∈ ({0, 2, 4, 6, 8} : Finset ℕ) := by
      intro γ hγ
      have hlen : γ.length = 8 := ((mem_hgpFlexZeroCycles_iff _ _ _ _ _ _ _ _).mp hγ).1
      have hsum := boxLeftLength_add_boxRightLength γ
      rcases boxLeftLength_even γ with ⟨a, ha⟩
      rcases boxRightLength_even γ with ⟨b, hb⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [Finset.card_eq_sum_card_fiberwise (t := ({0, 2, 4, 6, 8} : Finset ℕ)) hpart]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
      or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff]
    have h44 : ((hgpFlexZeroCycles L₁ L₂ A B Pa Pb 8).filter fun γ ↦ boxLeftLength γ = 4).card =
        124 * ∑ v : ZMod L₁ × ZMod L₂,
          numSimpleCyclesAltSum L₁ L₂ Pa A 2 v *
            (numSimpleCyclesAltSum L₁ L₂ Pb B 2 v + numSimpleCyclesAltSum L₁ L₂ Pb B 2 (-v)) := by
      convert hgp44Lift_card L₁ L₂ A B Pa Pb hno4A hno4B using 1
      congr 1; ext γ
      simp only [Finset.mem_filter, mem_hgpFlexZeroCycles_iff, SimpleGraph.mem_allSimpleCycles,
        true_and]
      tauto
    have h62 : ((hgpFlexZeroCycles L₁ L₂ A B Pa Pb 8).filter fun γ ↦ boxLeftLength γ = 6).card =
        30 * numSimpleCyclesAltSum L₁ L₂ Pa A 3 (0, 0) * numEdges B := by
      convert hgp62Lift_card L₁ L₂ A B Pa Pb hno4A using 1
      congr 1; ext γ
      simp only [Finset.mem_filter, mem_hgpFlexZeroCycles_iff, SimpleGraph.mem_allSimpleCycles,
        true_and]
      tauto
    rw [hgpFiberRightLift_card L₁ L₂ A B Pa Pb 4 (by decide),
      hgp26Lift_card L₁ L₂ A B Pa Pb hno4B, h44, h62,
      hgpFiberLeftLift_card L₁ L₂ A B Pa Pb 4 (by decide)]
    ring

/-- Any base-simple `CycleCandidate` induces a simple cycle walk `C.baseWalk`. -/
theorem cycleCandidate_baseWalk_isCycle {r n g : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
    (C : CycleCandidate H g) (hsimple : C.IsBaseSimple) : C.baseWalk.IsCycle := by
  refine tannerClosedWalk_isCycle H g C.hg C.colAt C.rows
    (fun k ↦ by rw [C.colAt_castSucc]; exact C.edge_left k)
    (fun k ↦ by rw [C.colAt_succ]; exact C.edge_right k)
    rfl (by rw [C.colAt_last, C.colAt_zero]) hsimple.2 ?_
  intro i j hij
  dsimp only at hij
  rw [C.colAt_castSucc, C.colAt_castSucc] at hij
  exact hsimple.1 hij

private theorem cycleCandidate_altSum2DMod_eq_walkAltSum2DMod {r n g m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (C : CycleCandidate H g) (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1))) :
    walkAltSum2DMod L₁ L₂ P C.baseWalk = C.altSum2DMod L₁ L₂ P := by
  rw [walkAltSum2DMod_def, walkAltSum_baseWalk_eq_altSumInt, walkAltSum_baseWalk_eq_altSumInt]
  rfl

private theorem countAltModZero_eq_numSimpleCyclesAltSum {r n g m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Cset : Finset (CycleCandidate H g))
    (hsimple : ∀ C ∈ Cset, C.IsBaseSimple)
    (hinj : ∀ C₁ (h₁ : C₁ ∈ Cset) C₂ (h₂ : C₂ ∈ Cset),
      SimpleGraph.SimpleCycle.ofWalk C₁.baseWalk
          (cycleCandidate_baseWalk_isCycle C₁ (hsimple C₁ h₁)) =
        SimpleGraph.SimpleCycle.ofWalk C₂.baseWalk
          (cycleCandidate_baseWalk_isCycle C₂ (hsimple C₂ h₂)) →
      C₁ = C₂)
    (hsurj : ∀ γ ∈ tannerSimpleCycles H g, ∃ C, ∃ (hC : C ∈ Cset),
      SimpleGraph.SimpleCycle.ofWalk C.baseWalk
          (cycleCandidate_baseWalk_isCycle C (hsimple C hC)) = γ) :
    countAltModZero Cset L₁ L₂ P = numSimpleCyclesAltSum L₁ L₂ P H g (0, 0) := by
  classical
  rw [countAltModZero_def, numSimpleCyclesAltSum_def]
  refine Finset.card_bij
    (fun C hC ↦ SimpleGraph.SimpleCycle.ofWalk C.baseWalk
      (cycleCandidate_baseWalk_isCycle C (hsimple C (Finset.mem_filter.mp hC).1))) ?_ ?_ ?_
  · intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCm, hCz⟩
    rw [Finset.mem_filter, mem_tannerSimpleCycles_iff, SimpleGraph.SimpleCycle.length_ofWalk,
      C.baseWalk_length, ← SimpleCycle.hasAltSum2DMod_zero_iff_canonAltSum2DMod]
    refine ⟨rfl, ?_⟩
    have h0 : walkAltSum2DMod L₁ L₂ P C.baseWalk = (0, 0) :=
      (cycleCandidate_altSum2DMod_eq_walkAltSum2DMod L₁ L₂ C P).trans hCz
    have hcyc := SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ P C.baseWalk
      (cycleCandidate_baseWalk_isCycle C (hsimple C hCm))
    rw [h0] at hcyc
    exact hcyc
  · intro C₁ h₁ C₂ h₂ heq
    exact hinj C₁ (Finset.mem_filter.mp h₁).1 C₂ (Finset.mem_filter.mp h₂).1 heq
  · intro γ hγ
    rcases Finset.mem_filter.mp hγ with ⟨hγm, hγc⟩
    obtain ⟨C, hCm, hCeq⟩ := hsurj γ hγm
    refine ⟨C, Finset.mem_filter.mpr ⟨hCm, ?_⟩, hCeq⟩
    have h0 : SimpleCycle.HasAltSum2DMod L₁ L₂ P γ (0, 0) :=
      (SimpleCycle.hasAltSum2DMod_zero_iff_canonAltSum2DMod L₁ L₂ P γ).mpr hγc
    rw [← hCeq] at h0
    rcases SimpleCycle.hasAltSum2DMod_unique L₁ L₂ P
      (SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ P C.baseWalk _) h0 with h | h
    · rw [← cycleCandidate_altSum2DMod_eq_walkAltSum2DMod L₁ L₂ C P]; exact h.symm
    · rw [← cycleCandidate_altSum2DMod_eq_walkAltSum2DMod L₁ L₂ C P]; exact neg_eq_zero.mp h.symm

private theorem countAltModVal_eq_filter_of_equiv {r n m₁ m₂ : ℕ}
    {H : Matrix (Fin r) (Fin n) (ZMod 2)} (L₁ L₂ : ℕ)
    (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Cset : Finset (CycleCandidate H 2))
    (e : {C : CycleCandidate H 2 // C ∈ Cset} ≃
      {γ : SimpleGraph.SimpleCycle (tannerGraph H) // γ ∈ tannerSimpleCycles H 2})
    (he : ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
      SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx)) :
    let o : SimpleGraph.SimpleCycle (tannerGraph H) → ZMod L₁ × ZMod L₂ :=
      fun γ ↦ if h : γ ∈ tannerSimpleCycles H 2 then (e.symm ⟨γ, h⟩).1.altSum2DMod L₁ L₂ P
        else SimpleCycle.canonAltSum2DMod L₁ L₂ P γ
    (∀ γ, SimpleCycle.HasAltSum2DMod L₁ L₂ P γ (o γ)) ∧
    (∀ s, countAltModVal Cset L₁ L₂ P s =
      ((tannerSimpleCycles H 2).filter fun γ ↦ o γ = s).card) := by
  classical
  intro o
  refine ⟨?_, ?_⟩
  · intro γ
    by_cases h : γ ∈ tannerSimpleCycles H 2
    · rw [show o γ = (e.symm ⟨γ, h⟩).1.altSum2DMod L₁ L₂ P from dite_eq_left h]
      let C := e.symm ⟨γ, h⟩
      obtain ⟨hx, hspec⟩ := he C
      have h0 : SimpleCycle.HasAltSum2DMod L₁ L₂ P (e C).1 (C.1.altSum2DMod L₁ L₂ P) := by
        rw [hspec, ← cycleCandidate_altSum2DMod_eq_walkAltSum2DMod L₁ L₂ C.1 P]
        exact SimpleCycle.hasAltSum2DMod_of_ofWalk L₁ L₂ P _ _
      have h1 : (e C).1 = γ := congrArg Subtype.val (e.apply_symm_apply ⟨γ, h⟩)
      rw [h1] at h0
      exact h0
    · rw [show o γ = SimpleCycle.canonAltSum2DMod L₁ L₂ P γ from dite_eq_right h]
      exact SimpleCycle.hasAltSum2DMod_canonAltSum2DMod L₁ L₂ P γ
  · intro s
    rw [countAltModVal_def]
    refine Finset.card_bij (fun C hC ↦ (e ⟨C, (Finset.mem_filter.mp hC).1⟩).1) ?_ ?_ ?_
    · intro C hC
      have hCm := (Finset.mem_filter.mp hC).1
      have hCs := (Finset.mem_filter.mp hC).2
      have hm := (e ⟨C, hCm⟩).2
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      rw [show o (e ⟨C, hCm⟩).1 =
          (e.symm ⟨(e ⟨C, hCm⟩).1, hm⟩).1.altSum2DMod L₁ L₂ P from dite_eq_left hm]
      have hinv : e.symm ⟨(e ⟨C, hCm⟩).1, hm⟩ = ⟨C, hCm⟩ := by
        convert e.symm_apply_apply ⟨C, hCm⟩
      rw [hinv]; exact hCs
    · intro C₁ h₁ C₂ h₂ heq
      exact congrArg Subtype.val (e.injective (Subtype.ext heq))
    · intro γ hγ
      rcases Finset.mem_filter.mp hγ with ⟨hγm, hγo⟩
      refine ⟨(e.symm ⟨γ, hγm⟩).1, Finset.mem_filter.mpr ⟨(e.symm ⟨γ, hγm⟩).2, ?_⟩, ?_⟩
      · have hval : o γ = (e.symm ⟨γ, hγm⟩).1.altSum2DMod L₁ L₂ P := dite_eq_left hγm
        rw [← hval]; exact hγo
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨γ, hγm⟩)

/-- Bridge equating `lemma2_count_cycles_sc_hgp` with `lemma2N6` and `lemma2N8Repaired` when
given canonical `CycleCandidate` finsets in bijection with `tannerSimpleCycles`. -/
theorem lemma2_count_cycles_sc_hgp_eq_repaired {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    (L₁ L₂ : ℕ) [NeZero L₁] [NeZero L₂]
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (PA : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (PB : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (C4A : Finset (CycleCandidate A 2)) (C6A : Finset (CycleCandidate A 3))
    (C8A : Finset (CycleCandidate A 4))
    (C4B : Finset (CycleCandidate B 2)) (C6B : Finset (CycleCandidate B 3))
    (C8B : Finset (CycleCandidate B 4))
    (h4A : ∃ e : {C : CycleCandidate A 2 // C ∈ C4A} ≃
        {γ : SimpleGraph.SimpleCycle (tannerGraph A) // γ ∈ tannerSimpleCycles A 2},
      ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
        SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx))
    (h6A : ∃ e : {C : CycleCandidate A 3 // C ∈ C6A} ≃
        {γ : SimpleGraph.SimpleCycle (tannerGraph A) // γ ∈ tannerSimpleCycles A 3},
      ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
        SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx))
    (h8A : ∃ e : {C : CycleCandidate A 4 // C ∈ C8A} ≃
        {γ : SimpleGraph.SimpleCycle (tannerGraph A) // γ ∈ tannerSimpleCycles A 4},
      ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
        SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx))
    (h4B : ∃ e : {C : CycleCandidate B 2 // C ∈ C4B} ≃
        {γ : SimpleGraph.SimpleCycle (tannerGraph B) // γ ∈ tannerSimpleCycles B 2},
      ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
        SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx))
    (h6B : ∃ e : {C : CycleCandidate B 3 // C ∈ C6B} ≃
        {γ : SimpleGraph.SimpleCycle (tannerGraph B) // γ ∈ tannerSimpleCycles B 3},
      ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
        SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx))
    (h8B : ∃ e : {C : CycleCandidate B 4 // C ∈ C8B} ≃
        {γ : SimpleGraph.SimpleCycle (tannerGraph B) // γ ∈ tannerSimpleCycles B 4},
      ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
        SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx))
    (hno4A : ∀ δ ∈ tannerSimpleCycles A 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ PA δ (0, 0))
    (hno4B : ∀ δ ∈ tannerSimpleCycles B 2, ¬ SimpleCycle.HasAltSum2DMod L₁ L₂ PB δ (0, 0)) :
    (hgpFlexZeroCycles L₁ L₂ A B PA PB 6).card = lemma2N6 C6A C6B L₁ L₂ PA PB ∧
    (hgpFlexZeroCycles L₁ L₂ A B PA PB 8).card =
      lemma2N8Repaired C4A C6A C8A C4B C6B C8B L₁ L₂ PA PB := by
  classical
  have countZero_eq : ∀ {r n g : ℕ} {H : Matrix (Fin r) (Fin n) (ZMod 2)}
      (P : Matrix (Fin r) (Fin n) (Fin (m₁ + 1) × Fin (m₂ + 1)))
      (Cset : Finset (CycleCandidate H g)),
      (∃ e : {C : CycleCandidate H g // C ∈ Cset} ≃
          {γ : SimpleGraph.SimpleCycle (tannerGraph H) // γ ∈ tannerSimpleCycles H g},
        ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
          SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx)) →
      countAltModZero Cset L₁ L₂ P = numSimpleCyclesAltSum L₁ L₂ P H g (0, 0) := by
    intro r n g H P Cset ⟨e, he⟩
    have hs : ∀ C ∈ Cset, C.IsBaseSimple := fun C hC ↦ (he ⟨C, hC⟩).choose
    refine countAltModZero_eq_numSimpleCyclesAltSum L₁ L₂ P Cset hs ?_ ?_
    · intro C₁ h₁ C₂ h₂ hwalk
      have h1 := (he ⟨C₁, h₁⟩).choose_spec
      have h2 := (he ⟨C₂, h₂⟩).choose_spec
      have he_eq : e ⟨C₁, h₁⟩ = e ⟨C₂, h₂⟩ := Subtype.ext (by rw [h1, h2]; exact hwalk)
      exact congrArg Subtype.val (e.injective he_eq)
    · intro γ hγ
      obtain ⟨⟨C, hCm⟩, hCe⟩ := e.surjective ⟨γ, hγ⟩
      refine ⟨C, hCm, ?_⟩
      rw [← (he ⟨C, hCm⟩).choose_spec]
      exact congrArg Subtype.val hCe
  obtain ⟨eA, heA⟩ := h4A
  obtain ⟨eB, heB⟩ := h4B
  obtain ⟨hoA, hvalA⟩ := countAltModVal_eq_filter_of_equiv L₁ L₂ PA C4A eA heA
  obtain ⟨hoB, hvalB⟩ := countAltModVal_eq_filter_of_equiv L₁ L₂ PB C4B eB heB
  have hcross : ∑ v : ZMod L₁ × ZMod L₂, countAltModVal C4A L₁ L₂ PA v *
        (countAltModVal C4B L₁ L₂ PB v + countAltModVal C4B L₁ L₂ PB (-v)) =
      ∑ v : ZMod L₁ × ZMod L₂, numSimpleCyclesAltSum L₁ L₂ PA A 2 v *
        (numSimpleCyclesAltSum L₁ L₂ PB B 2 v + numSimpleCyclesAltSum L₁ L₂ PB B 2 (-v)) := by
    simp_rw [hvalA, hvalB]
    exact sum_numSimpleCyclesAltSum_pair_eq_of_orientation L₁ L₂ PA PB A B 2 2 _ hoA _ hoB
  have hmain := lemma2_count_cycles_sc_hgp L₁ L₂ A B PA PB hno4A hno4B
  refine ⟨?_, ?_⟩
  · rw [hmain.1, lemma2N6_def, countZero_eq PA C6A h6A, countZero_eq PB C6B h6B]
  · rw [hmain.2, lemma2N8Repaired_def, countZero_eq PA C8A h8A, countZero_eq PB C8B h8B,
      countZero_eq PA C6A h6A, countZero_eq PB C6B h6B, hcross]

end Lemma2Main

section Lifted2DMultiplicity

/-- Graph isomorphism between `tannerGraph (Matrix.reindex eR eC H)` and `tannerGraph H`. -/
def tannerReindexIso {ι₁ ι₂ κ₁ κ₂ : Type*} (eR : ι₁ ≃ ι₂) (eC : κ₁ ≃ κ₂)
    (H : Matrix ι₁ κ₁ (ZMod 2)) :
    tannerGraph (Matrix.reindex eR eC H) ≃g tannerGraph H where
  toFun := Sum.map eR.symm eC.symm
  invFun := Sum.map eR eC
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' := by
    intro u v
    cases u <;> cases v <;>
      simp [tannerGraph_adj_inl_inr, tannerGraph_adj_inr_inl,
        tannerGraph_adj_inl_inl, tannerGraph_adj_inr_inr]

private theorem walkAltSum_map_tannerReindexIso {ι₁ ι₂ κ₁ κ₂ : Type*} {m : ℕ}
    (eR : ι₁ ≃ ι₂) (eC : κ₁ ≃ κ₂) (H : Matrix ι₁ κ₁ (ZMod 2))
    (P : Matrix ι₁ κ₁ (Fin (m + 1))) :
    ∀ {u v : ι₂ ⊕ κ₂} (w : (tannerGraph (Matrix.reindex eR eC H)).Walk u v),
      walkAltSum P (w.map (tannerReindexIso eR eC H).toHom) =
        walkAltSum (Matrix.reindex eR eC P) w
  | _, _, .nil => rfl
  | u, _, .cons (v := x) h rest => by
    rw [SimpleGraph.Walk.map_cons, walkAltSum_cons, walkAltSum_cons,
      walkAltSum_map_tannerReindexIso eR eC H P rest]
    congr 1
    cases u <;> cases x
    · exact (tannerEdgeWeight_inl_inl P _ _).trans (tannerEdgeWeight_inl_inl _ _ _).symm
    · change tannerEdgeWeight P (Sum.inl (eR.symm _)) (Sum.inr (eC.symm _)) =
        tannerEdgeWeight (Matrix.reindex eR eC P) (Sum.inl _) (Sum.inr _)
      rw [tannerEdgeWeight_inl_inr, tannerEdgeWeight_inl_inr]; rfl
    · change tannerEdgeWeight P (Sum.inr (eC.symm _)) (Sum.inl (eR.symm _)) =
        tannerEdgeWeight (Matrix.reindex eR eC P) (Sum.inr _) (Sum.inl _)
      rw [tannerEdgeWeight_inr_inl, tannerEdgeWeight_inr_inl]; rfl
    · exact (tannerEdgeWeight_inr_inr P _ _).trans (tannerEdgeWeight_inr_inr _ _ _).symm

private theorem walk_getVert_eq_support_getElem {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (k : ℕ) (hk : k ≤ w.length),
      w.getVert k = w.support[k]'(by rw [SimpleGraph.Walk.length_support]; omega)
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ rest, k + 1, hk => walk_getVert_eq_support_getElem rest k (by simpa using hk)

private theorem getVert_inj_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {w : G.Walk u u} (hw : w.IsCycle) {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    (heq : w.getVert i = w.getVert j) : i = j := by
  have hnd : w.support.tail.Nodup := hw.support_nodup
  have hget_tail : ∀ k (hk : 0 < k) (hkle : k ≤ w.length),
      w.support.tail[k - 1]'(by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega) =
        w.getVert k := by
    intro k hk hkle
    rw [walk_getVert_eq_support_getElem w k hkle, List.getElem_tail]
    congr 1; omega
  have h0 : w.getVert 0 = u := SimpleGraph.Walk.getVert_zero w
  have hL : w.getVert w.length = u := SimpleGraph.Walk.getVert_length w
  rw [List.nodup_iff_injective_getElem] at hnd
  rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rfl
  · have heq' : w.getVert w.length = w.getVert j := by
      calc w.getVert w.length = u := hL
        _ = w.getVert 0 := h0.symm
        _ = w.getVert j := heq
    rw [← hget_tail w.length (by omega) le_rfl, ← hget_tail j hj0 hj.le] at heq'
    have hinj := hnd (a₁ :=
      ⟨w.length - 1, by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨j - 1, by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩) heq'
    have := congrArg Fin.val hinj
    dsimp only at this; omega
  · have heq' : w.getVert i = w.getVert w.length := by
      calc w.getVert i = w.getVert 0 := heq
        _ = u := h0
        _ = w.getVert w.length := hL.symm
    rw [← hget_tail i hi0 hi.le, ← hget_tail w.length (by omega) le_rfl] at heq'
    have hinj := hnd (a₁ :=
      ⟨i - 1, by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨w.length - 1, by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩) heq'
    have := congrArg Fin.val hinj
    dsimp only at this; omega
  · rw [← hget_tail i hi0 hi.le, ← hget_tail j hj0 hj.le] at heq
    have hinj := hnd (a₁ :=
      ⟨i - 1, by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩)
      (a₂ := ⟨j - 1, by rw [List.length_tail, SimpleGraph.Walk.length_support]; omega⟩) heq
    have := congrArg Fin.val hinj
    dsimp only at this; omega

private theorem tannerWalk_getVert_parity {ι κ : Type*} {H : Matrix ι κ (ZMod 2)} :
    ∀ {u v : ι ⊕ κ} (w : (tannerGraph H).Walk u v) (t : ℕ),
      t ≤ w.length → (w.getVert t).isRight = if Even t then u.isRight else !u.isRight
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, ht => by simp at ht
  | u, _, .cons _ _, 0, _ => rfl
  | u, _, .cons (v := y) h rest, k + 1, ht => by
    have hflip : y.isRight = !u.isRight := by
      cases u <;> cases y
      · exact absurd h (tannerGraph_adj_inl_inl H _ _)
      · rfl
      · rfl
      · exact absurd h (tannerGraph_adj_inr_inr H _ _)
    rw [SimpleGraph.Walk.getVert_cons_succ, tannerWalk_getVert_parity rest k (by simpa using ht),
      hflip]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by rw [Nat.even_add_one]; simp [hk]
      simp [hk, hk1]
    · have hk1 : Even (k + 1) := by rw [Nat.even_add_one]; exact hk
      simp [hk, hk1]

private theorem tannerWalk_getVert_even {ι κ : Type*} {H : Matrix ι κ (ZMod 2)} :
    ∀ (k : ℕ) (u : Fin (k + 1) → κ) (v : Fin k → ι)
      (hl : ∀ i : Fin k, H (v i) (u i.castSucc) = 1)
      (hr : ∀ i : Fin k, H (v i) (u i.succ) = 1) (t : Fin (k + 1)),
      (tannerWalk H k u v hl hr).getVert (2 * t.val) = Sum.inr (u t)
  | 0, u, _, _, _, t => by fin_cases t; rfl
  | k + 1, u, v, hl, hr, t => by
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
    · rfl
    · simp only [Fin.val_succ]
      rw [show 2 * (j.val + 1) = (2 * j.val) + 2 by omega]
      exact tannerWalk_getVert_even k (fun i ↦ u i.succ) (fun i ↦ v i.succ)
        (fun i ↦ hl i.succ) (fun i ↦ hr i.succ) j

private theorem tannerWalk_getVert_odd {ι κ : Type*} {H : Matrix ι κ (ZMod 2)} :
    ∀ (k : ℕ) (u : Fin (k + 1) → κ) (v : Fin k → ι)
      (hl : ∀ i : Fin k, H (v i) (u i.castSucc) = 1)
      (hr : ∀ i : Fin k, H (v i) (u i.succ) = 1) (t : Fin k),
      (tannerWalk H k u v hl hr).getVert (2 * t.val + 1) = Sum.inl (v t)
  | 0, _, _, _, _, t => Fin.elim0 t
  | k + 1, u, v, hl, hr, t => by
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨j, rfl⟩
    · rfl
    · simp only [Fin.val_succ]
      rw [show 2 * (j.val + 1) + 1 = (2 * j.val + 1) + 2 by omega]
      exact tannerWalk_getVert_odd k (fun i ↦ u i.succ) (fun i ↦ v i.succ)
        (fun i ↦ hl i.succ) (fun i ↦ hr i.succ) j

private theorem walk_mem_edges_iff_getVert {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (e : Sym2 V),
      e ∈ w.edges ↔ ∃ t < w.length, e = s(w.getVert t, w.getVert (t + 1))
  | _, _, .nil, _ => by simp
  | u, _, .cons h rest, e => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, walk_mem_edges_iff_getVert rest e]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by simp, by simp [SimpleGraph.Walk.getVert_cons_succ]⟩
      · exact ⟨t + 1, by simp; omega, by simp [SimpleGraph.Walk.getVert_cons_succ]⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => left; simp [SimpleGraph.Walk.getVert_cons_succ]
      | succ t' => right; exact ⟨t', by simpa using ht,
        by simp [SimpleGraph.Walk.getVert_cons_succ]⟩

private def getRightIdx {ι κ : Type*} : ∀ (x : ι ⊕ κ), x.isRight = true → κ
  | Sum.inr j, _ => j
  | Sum.inl _, h => by simp at h

private def getLeftIdx {ι κ : Type*} : ∀ (x : ι ⊕ κ), x.isRight = false → ι
  | Sum.inl i, _ => i
  | Sum.inr _, h => by simp at h

private theorem sum_inr_getRightIdx {ι κ : Type*} :
    ∀ (x : ι ⊕ κ) (h : x.isRight = true), Sum.inr (getRightIdx x h) = x
  | Sum.inr _, _ => rfl
  | Sum.inl _, h => by simp at h

private theorem sum_inl_getLeftIdx {ι κ : Type*} :
    ∀ (x : ι ⊕ κ) (h : x.isRight = false), Sum.inl (getLeftIdx x h) = x
  | Sum.inl _, _ => rfl
  | Sum.inr _, h => by simp at h

/-- Injectivity of the composite isomorphism from `(tannerGraph A) □ (tannerGraph B)` to the
reindexed finite HGP Tanner graph. -/
theorem hgpToFin_injective {r₁ n₁ r₂ n₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2)) (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2)) :
    Function.Injective
      ((tannerReindexIso (hgpRowEquiv r₁ n₁ r₂ n₂) (hgpColEquiv r₁ n₁ r₂ n₂)
        (hgpBaseMatrix A B)).symm.toHom.comp (hgpTannerIsoBoxProd A B).symm.toHom) := by
  intro x y hxy
  exact hgpTannerIsoBoxProd_symm_injective A B
    ((tannerReindexIso _ _ (hgpBaseMatrix A B)).symm.injective hxy)

/-- Every simple cycle `γ ∈ hgpFlexZeroCycles L₁ L₂ A B Pa Pb (2 * g)` (`2 ≤ g`) yields a
base-simple `CycleCandidate` on the reindexed HGP matrix with zero 2D modular alternating sum,
lifting to `L₁ * L₂` distinct simple cycles in the 2D tail-biting spatially coupled Tanner graph
whenever `m₁ < L₁` and `m₂ < L₂`. -/
theorem hgpFlexZeroCycles_lifted2D_card {r₁ n₁ r₂ n₂ m₁ m₂ : ℕ}
    (L₁ L₂ : ℕ) (A : Matrix (Fin r₁) (Fin n₁) (ZMod 2))
    (B : Matrix (Fin r₂) (Fin n₂) (ZMod 2))
    (Pa : Matrix (Fin r₁) (Fin n₁) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (Pb : Matrix (Fin r₂) (Fin n₂) (Fin (m₁ + 1) × Fin (m₂ + 1)))
    (hm₁ : m₁ < L₁) (hm₂ : m₂ < L₂) (g : ℕ) (hg : 2 ≤ g)
    (γ : SimpleGraph.SimpleCycle ((tannerGraph A) □ (tannerGraph B)))
    (hγ : γ ∈ hgpFlexZeroCycles L₁ L₂ A B Pa Pb (2 * g)) :
    let eR := hgpRowEquiv r₁ n₁ r₂ n₂
    let eC := hgpColEquiv r₁ n₁ r₂ n₂
    let H_fin := Matrix.reindex eR eC (hgpBaseMatrix A B)
    let P_fin := Matrix.reindex eR eC (hgpPartition2D m₁ m₂ Pa Pb)
    let toFin := simpleCycleMap
      ((tannerReindexIso eR eC (hgpBaseMatrix A B)).symm.toHom.comp
        (hgpTannerIsoBoxProd A B).symm.toHom)
      (hgpToFin_injective A B)
    ∃ (C : CycleCandidate H_fin g) (hsimple : C.IsBaseSimple)
      (hsum : C.altSum2DMod L₁ L₂ P_fin = (0, 0)),
      SimpleGraph.SimpleCycle.ofWalk C.baseWalk (cycleCandidate_baseWalk_isCycle C hsimple) =
        toFin γ ∧
      (Finset.image (fun b : Fin L₁ × Fin L₂ ↦
        SimpleGraph.SimpleCycle.ofWalk
          (liftedClosedWalk2DTB C L₁ L₂ P_fin hm₁ hm₂ b.1 b.2 hsum)
          (liftedWalk2DTB_isCycle_of_baseSimple C L₁ L₂ P_fin hm₁ hm₂ b.1 b.2 hsimple hsum).1)
        Finset.univ).card = L₁ * L₂ := by
  classical
  intro eR eC H_fin P_fin toFin
  obtain ⟨hγ_len, hzero, _⟩ := (mem_hgpFlexZeroCycles_iff _ _ _ _ _ _ _ _).mp hγ
  let γ_fin := toFin γ
  have hγ_fin_len : γ_fin.length = 2 * g := by
    dsimp only [γ_fin, toFin]; rw [simpleCycleMap_length, hγ_len]
  have h_ex := exists_vn_walk_of_simpleCycle γ_fin
  rcases h_ex with ⟨j₀, w, hw, hof⟩
  have hlen_w : w.length = 2 * g := by
    rw [← SimpleGraph.SimpleCycle.length_ofWalk w hw, hof, hγ_fin_len]
  have heven_r : ∀ k : Fin g, (w.getVert (2 * k.val)).isRight = true := fun k ↦ by
    have hp := tannerWalk_getVert_parity w (2 * k.val) (by omega)
    simpa [Nat.even_mul] using hp
  have hodd_l : ∀ k : Fin g, (w.getVert (2 * k.val + 1)).isRight = false := fun k ↦ by
    have hp := tannerWalk_getVert_parity w (2 * k.val + 1) (by omega)
    have hno : ¬ Even (2 * k.val + 1) := fun ⟨m, hm⟩ ↦ by omega
    simpa [hno] using hp
  let cols : Fin g → Fin (r₁ * r₂ + n₁ * n₂) :=
    fun k ↦ getRightIdx (w.getVert (2 * k.val)) (heven_r k)
  let rows : Fin g → Fin (r₁ * n₂ + r₂ * n₁) :=
    fun k ↦ getLeftIdx (w.getVert (2 * k.val + 1)) (hodd_l k)
  have hcols_spec : ∀ k : Fin g, Sum.inr (cols k) = w.getVert (2 * k.val) := fun k ↦
    sum_inr_getRightIdx (w.getVert (2 * k.val)) (heven_r k)
  have hrows_spec : ∀ k : Fin g, Sum.inl (rows k) = w.getVert (2 * k.val + 1) := fun k ↦
    sum_inl_getLeftIdx (w.getVert (2 * k.val + 1)) (hodd_l k)
  have hcols_inj : Function.Injective cols := fun a b hab ↦ Fin.ext (by
    have heq : w.getVert (2 * a.val) = w.getVert (2 * b.val) := by
      rw [← hcols_spec a, ← hcols_spec b, hab]
    have := getVert_inj_of_isCycle hw (by omega) (by omega) heq; omega)
  have hrows_inj : Function.Injective rows := fun a b hab ↦ Fin.ext (by
    have heq : w.getVert (2 * a.val + 1) = w.getVert (2 * b.val + 1) := by
      rw [← hrows_spec a, ← hrows_spec b, hab]
    have := getVert_inj_of_isCycle hw (by omega) (by omega) heq; omega)
  have hnext_getVert : ∀ k : Fin g,
      Sum.inr (cols ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩) = w.getVert (2 * k.val + 2) := by
    intro k
    by_cases hlt : k.val + 1 < g
    · have hmod : (⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) =
          ⟨k.val + 1, hlt⟩ := Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hmod, hcols_spec]
      congr 1
    · have hlast : k.val + 1 = g := by omega
      have hmod : (⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) =
          ⟨0, by omega⟩ := Fin.ext (by simp [hlast])
      rw [hmod, hcols_spec, show 2 * (⟨0, by omega⟩ : Fin g).val = 0 by rfl,
        show 2 * k.val + 2 = w.length by omega, SimpleGraph.Walk.getVert_length,
        SimpleGraph.Walk.getVert_zero]
  have hne_mod : ∀ k : Fin g, k ≠ ⟨(k.val + 1) % g, Nat.mod_lt _ (by omega)⟩ := fun k h ↦ by
    have hval := congrArg Fin.val h; dsimp only at hval
    rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr k.isLt) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · rw [heq, Nat.mod_self] at hval; omega
  let C : CycleCandidate H_fin g :=
    { hg := hg
      cols := cols
      rows := rows
      cols_ne_next := fun k h ↦ hne_mod k (hcols_inj h)
      rows_ne_next := fun k h ↦ hne_mod k (hrows_inj h)
      edge_left := fun k ↦ by
        have hadj := w.adj_getVert_succ (by omega : 2 * k.val < w.length)
        rw [← hcols_spec k, ← hrows_spec k] at hadj
        exact (tannerGraph_adj_inr_inl H_fin _ _).mp hadj
      edge_right := fun k ↦ by
        have hadj := w.adj_getVert_succ (by omega : 2 * k.val + 1 < w.length)
        rw [← hrows_spec k, ← hnext_getVert k] at hadj
        exact (tannerGraph_adj_inl_inr H_fin _ _).mp hadj }
  have hsimple : C.IsBaseSimple := ⟨hcols_inj, hrows_inj⟩
  have hgetVert_eq : ∀ t : ℕ, t ≤ 2 * g → C.baseWalk.getVert t = w.getVert t := by
    let hl : ∀ k : Fin g, H_fin (C.rows k) (C.colAt k.castSucc) = 1 :=
      fun k ↦ by rw [C.colAt_castSucc]; exact C.edge_left k
    let hr : ∀ k : Fin g, H_fin (C.rows k) (C.colAt k.succ) = 1 :=
      fun k ↦ by rw [C.colAt_succ]; exact C.edge_right k
    let tW := tannerWalk H_fin g C.colAt C.rows hl hr
    intro t ht
    rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · have hm : m < g + 1 := by omega
      have h1 : C.baseWalk.getVert (2 * m) = Sum.inr (C.colAt ⟨m, hm⟩) :=
        (walk_getVert_copy tW rfl (by rw [C.colAt_last]) (2 * m)).trans
          (tannerWalk_getVert_even g C.colAt C.rows hl hr ⟨m, hm⟩)
      rw [h1]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmlt | hmeq
      · have hcast : (⟨m, hm⟩ : Fin (g + 1)) = (⟨m, hmlt⟩ : Fin g).castSucc := rfl
        rw [hcast, C.colAt_castSucc]; exact hcols_spec ⟨m, hmlt⟩
      · have hlast : (⟨m, hm⟩ : Fin (g + 1)) = Fin.last g := Fin.ext hmeq
        rw [hlast, C.colAt_last, hcols_spec ⟨0, by omega⟩,
          show 2 * (⟨0, by omega⟩ : Fin g).val = 0 by rfl,
          show 2 * m = w.length by omega, SimpleGraph.Walk.getVert_length,
          SimpleGraph.Walk.getVert_zero]
    · have hm : m < g := by omega
      have h1 : C.baseWalk.getVert (2 * m + 1) = Sum.inl (C.rows ⟨m, hm⟩) :=
        (walk_getVert_copy tW rfl (by rw [C.colAt_last]) (2 * m + 1)).trans
          (tannerWalk_getVert_odd g C.colAt C.rows hl hr ⟨m, hm⟩)
      rw [h1]; exact hrows_spec ⟨m, hm⟩
  have heq_cyc : SimpleGraph.SimpleCycle.ofWalk C.baseWalk
      (cycleCandidate_baseWalk_isCycle C hsimple) = γ_fin := by
    rw [← hof]
    ext e
    simp only [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, walk_mem_edges_iff_getVert,
      C.baseWalk_length, hlen_w]
    constructor <;> rintro ⟨t, ht, rfl⟩ <;> refine ⟨t, ht, ?_⟩
    · rw [hgetVert_eq t (by omega), hgetVert_eq (t + 1) (by omega)]
    · rw [← hgetVert_eq t (by omega), ← hgetVert_eq (t + 1) (by omega)]
  have halt_eq : walkAltSum2DMod L₁ L₂ P_fin C.baseWalk = walkAltSum2DMod L₁ L₂ P_fin w := by
    ext <;>
    · simp only [walkAltSum2DMod_def, walkAltSum_eq_sum_range_getVert, C.baseWalk_length, hlen_w]
      exact congrArg Int.cast (Finset.sum_congr rfl fun t ht ↦ by
        have := Finset.mem_range.mp ht
        rw [hgetVert_eq t (by omega), hgetVert_eq (t + 1) (by omega)])
  let iso := tannerReindexIso eR eC (hgpBaseMatrix A B)
  have hmap_w : SimpleGraph.SimpleCycle.ofWalk (w.map iso.toHom) (hw.map iso.injective) =
      simpleCycleMap (hgpTannerIsoBoxProd A B).symm.toHom
        (hgpTannerIsoBoxProd_symm_injective A B) γ := by
    rw [← simpleCycleMap_ofWalk iso.toHom iso.injective w hw, hof]
    dsimp only [γ_fin, toFin]
    apply SimpleGraph.SimpleCycle.ext
    rw [simpleCycleMap_edges, simpleCycleMap_edges _ (hgpToFin_injective A B) γ,
      simpleCycleMap_edges, Finset.map_map]
    congr 1; apply Function.Embedding.ext; intro e
    induction e using Sym2.ind with
    | _ a b =>
      dsimp only [iso]
      simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Sym2.map_mk]
      apply Sym2.eq_iff.mpr; left
      exact ⟨(tannerReindexIso eR eC (hgpBaseMatrix A B)).apply_symm_apply _,
        (tannerReindexIso eR eC (hgpBaseMatrix A B)).apply_symm_apply _⟩
  have hw_alt : walkAltSum2DMod L₁ L₂ P_fin w =
      walkAltSum2DMod L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb) (w.map iso.toHom) := by
    ext <;>
    · simp only [walkAltSum2DMod_def]; congr 1
      exact (walkAltSum_map_tannerReindexIso eR eC (hgpBaseMatrix A B) _ w).symm
  have hsum : C.altSum2DMod L₁ L₂ P_fin = (0, 0) := by
    rw [← cycleCandidate_altSum2DMod_eq_walkAltSum2DMod, halt_eq, hw_alt]
    have hgen := hasAltSum2DModGen_of_ofWalk L₁ L₂ (hgpPartition2D m₁ m₂ Pa Pb)
      (w.map iso.toHom) (hw.map iso.injective)
    rw [hmap_w] at hgen
    rcases hasAltSum2DModGen_unique L₁ L₂ _ hgen hzero with h0 | h0
    · exact h0.symm
    · exact neg_eq_zero.mp h0.symm
  exact ⟨C, hsimple, hsum, heq_cyc,
    baseSimple_liftedClosedWalk2DTB_card C L₁ L₂ P_fin hm₁ hm₂ hsimple hsum⟩

end Lifted2DMultiplicity

section Counterexample

/-- The unique 4-cycle candidate on `ex12aBase = 1_{2×2}`. -/
def ex12aCand : CycleCandidate ex12aBase 2 where
  hg := le_rfl
  cols := ![0, 1]
  rows := ![0, 1]
  cols_ne_next := by decide
  rows_ne_next := by decide
  edge_left := by decide
  edge_right := by decide

private theorem ex12aCand_isBaseSimple : ex12aCand.IsBaseSimple := by
  constructor <;> intro a b h <;> fin_cases a <;> fin_cases b <;> simp_all [ex12aCand]

private theorem ex12a_tannerSimpleCycles_two :
    tannerSimpleCycles ex12aBase 2 =
      {SimpleGraph.SimpleCycle.ofWalk (c4FwdPath 0 4) c4FwdPath_four_isCycle} := by
  classical
  have hedge_eq : ∀ {u} (w : (tannerGraph ex12aBase).Walk u u) (hw : w.IsCycle),
      w.length = 4 → (SimpleGraph.SimpleCycle.ofWalk w hw).edges =
        (tannerGraph ex12aBase).edgeFinset := fun w hw hw4 ↦ by
    refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
    · rw [SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff] at he
      induction e using Sym2.ind with
      | _ x y => exact SimpleGraph.mem_edgeFinset.mpr (w.adj_of_mem_edges he)
    · rw [SimpleGraph.SimpleCycle.edges_ofWalk_eq_toFinset,
        List.toFinset_card_of_nodup hw.edges_nodup, SimpleGraph.Walk.length_edges, hw4,
        tannerGraph_edgeFinset_card]; decide
  ext γ
  simp only [mem_tannerSimpleCycles_iff, Finset.mem_singleton]
  constructor
  · intro hlen
    obtain ⟨u, w, hw, rfl⟩ := γ.exists_ofWalk_eq
    apply SimpleGraph.SimpleCycle.ext
    rw [hedge_eq w hw (by simpa using hlen),
      hedge_eq (c4FwdPath 0 4) c4FwdPath_four_isCycle (c4FwdPath_length 0 4)]
  · rintro rfl; simp [c4FwdPath_length]

private theorem ex12a_tannerSimpleCycles_gt_two (g : ℕ) (hg : 2 < g) :
    tannerSimpleCycles ex12aBase g = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro γ hγ
  obtain ⟨u, w, hw, rfl⟩ := γ.exists_ofWalk_eq
  have hlen : w.length = 2 * g := by simpa [mem_tannerSimpleCycles_iff] using hγ
  have hle : w.support.tail.length ≤ Fintype.card (Fin 2 ⊕ Fin 2) := by
    have h1 := Finset.card_le_univ w.support.tail.toFinset
    rwa [List.toFinset_card_of_nodup hw.support_nodup] at h1
  rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel, hlen,
    Fintype.card_sum, Fintype.card_fin] at hle; omega

/-- Concrete counterexample to the literal double-counted eq. (61) formula
(`eqn: count cycles sc HGP`, `SC_QLDPC_QuantumJournal.tex:1108-1118`; named `eq19` from an earlier
draft) in Lemma 2: for `A = B = ex12aBase` (`1_{2×2}`), `L₁ = L₂ = 3`, `m₁ = 1, m₂ = 0`, and
`PA = PB = ![![(1, 0), (0, 0)], ![(0, 0), (0, 0)]]`, `hno4A` and `hno4B` hold,
`(hgpFlexZeroCycles 3 3 ex12aBase ex12aBase PA PA 8).card = 124 = lemma2N8Repaired ...`,
whereas `lemma2N8Literal ... = 248 ≠ 124`. -/
theorem counterexample_lemma2_eq19_double_count :
    let PA : Matrix (Fin 2) (Fin 2) (Fin 2 × Fin 1) :=
      Matrix.of ![![(1, 0), (0, 0)], ![(0, 0), (0, 0)]]
    let C4A : Finset (CycleCandidate ex12aBase 2) := {ex12aCand}
    (∀ δ ∈ tannerSimpleCycles ex12aBase 2, ¬ SimpleCycle.HasAltSum2DMod 3 3 PA δ (0, 0)) ∧
    (hgpFlexZeroCycles 3 3 ex12aBase ex12aBase PA PA 8).card = 124 ∧
    lemma2N8Repaired C4A ∅ ∅ C4A ∅ ∅ 3 3 PA PA = 124 ∧
    lemma2N8Literal C4A ∅ ∅ C4A ∅ ∅ 3 3 PA PA = 248 ∧
    lemma2N8Literal C4A ∅ ∅ C4A ∅ ∅ 3 3 PA PA ≠
      lemma2N8Repaired C4A ∅ ∅ C4A ∅ ∅ 3 3 PA PA := by
  intro PA C4A
  let γ₀ := SimpleGraph.SimpleCycle.ofWalk (c4FwdPath 0 4) c4FwdPath_four_isCycle
  have hPA_fst : PA.map Prod.fst = ex12aPart 1 0 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hPA_snd : PA.map Prod.snd = ex12aPart 0 0 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hw_alt : walkAltSum2DMod 3 3 PA (c4FwdPath 0 4) = ((1 : ZMod 3), (0 : ZMod 3)) := by
    ext <;> simp [walkAltSum2DMod_def, hPA_fst, hPA_snd, walkAltSum_c4FwdPath_four]
  have hno4 : ∀ δ ∈ tannerSimpleCycles ex12aBase 2,
      ¬ SimpleCycle.HasAltSum2DMod 3 3 PA δ (0, 0) := by
    intro δ hδ h0
    rw [ex12a_tannerSimpleCycles_two, Finset.mem_singleton] at hδ; subst hδ
    rcases SimpleCycle.hasAltSum2DMod_unique 3 3 PA
      (SimpleCycle.hasAltSum2DMod_of_ofWalk 3 3 PA (c4FwdPath 0 4) c4FwdPath_four_isCycle)
      h0 with h | h
    · rw [hw_alt] at h; exact absurd h (by decide)
    · rw [hw_alt] at h; exact absurd h (by decide)
  have hcand_alt : ex12aCand.altSum2DMod 3 3 PA = ((1 : ZMod 3), (0 : ZMod 3)) := by decide
  have h4A : ∃ e : {C : CycleCandidate ex12aBase 2 // C ∈ C4A} ≃
      {γ : SimpleGraph.SimpleCycle (tannerGraph ex12aBase) // γ ∈ tannerSimpleCycles ex12aBase 2},
      ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
        SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx) := by
    have hmem_cand : SimpleGraph.SimpleCycle.ofWalk ex12aCand.baseWalk
        (cycleCandidate_baseWalk_isCycle ex12aCand ex12aCand_isBaseSimple) = γ₀ := by
      have hm : SimpleGraph.SimpleCycle.ofWalk ex12aCand.baseWalk
          (cycleCandidate_baseWalk_isCycle ex12aCand ex12aCand_isBaseSimple) ∈
          tannerSimpleCycles ex12aBase 2 := by
        simp [mem_tannerSimpleCycles_iff, ex12aCand.baseWalk_length]
      rw [ex12a_tannerSimpleCycles_two, Finset.mem_singleton] at hm; exact hm
    refine ⟨⟨fun _ ↦ ⟨γ₀, by rw [ex12a_tannerSimpleCycles_two]; exact Finset.mem_singleton_self _⟩,
      fun _ ↦ ⟨ex12aCand, Finset.mem_singleton_self _⟩,
      fun ⟨_, hx⟩ ↦ Subtype.ext (by
        dsimp only [C4A] at hx; rw [Finset.mem_singleton] at hx; exact hx.symm),
      fun ⟨_, hy⟩ ↦ Subtype.ext (by
        rw [ex12a_tannerSimpleCycles_two, Finset.mem_singleton] at hy; exact hy.symm)⟩, ?_⟩
    rintro ⟨x, hx⟩; dsimp only [C4A] at hx; rw [Finset.mem_singleton] at hx; subst hx
    exact ⟨ex12aCand_isBaseSimple, hmem_cand.symm⟩
  have hempty : ∀ g, 2 < g →
      ∃ e : {C : CycleCandidate ex12aBase g // C ∈ (∅ : Finset (CycleCandidate ex12aBase g))} ≃
        {γ : SimpleGraph.SimpleCycle (tannerGraph ex12aBase) //
          γ ∈ tannerSimpleCycles ex12aBase g},
        ∀ x, ∃ (hx : x.1.IsBaseSimple), (e x).1 =
          SimpleGraph.SimpleCycle.ofWalk x.1.baseWalk (cycleCandidate_baseWalk_isCycle x.1 hx) := by
    intro g hg
    have hem : ∀ γ ∈ tannerSimpleCycles ex12aBase g, False := fun γ hy ↦ by
      rw [ex12a_tannerSimpleCycles_gt_two g hg] at hy; exact Finset.notMem_empty _ hy
    exact ⟨⟨fun ⟨_, hx⟩ ↦ False.elim (Finset.notMem_empty _ hx), fun ⟨γ,
      hy⟩ ↦ False.elim (hem γ hy),
      fun ⟨_, hx⟩ ↦ False.elim (Finset.notMem_empty _ hx), fun ⟨γ, hy⟩ ↦ False.elim (hem γ hy)⟩,
      fun ⟨_, hx⟩ ↦ False.elim (Finset.notMem_empty _ hx)⟩
  have hbridge := (lemma2_count_cycles_sc_hgp_eq_repaired 3 3 ex12aBase ex12aBase PA PA
    C4A ∅ ∅ C4A ∅ ∅ h4A (hempty 3 (by decide)) (hempty 4 (by decide))
    h4A (hempty 3 (by decide)) (hempty 4 (by decide)) hno4 hno4).2
  have hrep : lemma2N8Repaired C4A ∅ ∅ C4A ∅ ∅ 3 3 PA PA = 124 := by
    rw [lemma2N8Repaired_def]
    simp only [countAltModZero_def, countAltModVal_def, C4A, Finset.filter_empty,
      Finset.card_empty, zero_mul, add_zero, mul_zero, zero_add, Finset.filter_singleton,
      hcand_alt, apply_ite Finset.card, Finset.card_singleton]
    decide
  have hlit : lemma2N8Literal C4A ∅ ∅ C4A ∅ ∅ 3 3 PA PA = 248 := by
    rw [lemma2N8Literal_def]
    simp only [countAltModZero_def, countAltModVal_def, C4A, Finset.filter_empty,
      Finset.card_empty, zero_mul, add_zero, mul_zero, zero_add, Finset.filter_singleton,
      hcand_alt, apply_ite Finset.card, Finset.card_singleton]
    decide
  exact ⟨hno4, hbridge.trans hrep, hrep, hlit, by rw [hrep, hlit]; decide⟩

end Counterexample

end Papers.arxiv_2305_00137
