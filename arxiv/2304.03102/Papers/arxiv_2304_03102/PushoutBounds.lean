module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Henning, Christof Külske, Niklas
   Schubert, "Gibbs Properties of the Bernoulli field on inhomogeneous trees under the removal
   of isolated sites", arXiv:2304.03102, https://arxiv.org/abs/2304.03102, DOI:
   https://doi.org/10.61102/1024-2953-mprf.2023.29.5.002. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03102.CutsetDefs
public import PaperLib.Combinatorics.SimpleGraph.ConnectedSubgraphEntropy
public import PaperLib.Probability.RandomWalk.TreeRegeneration.RegularTree

/-!
# Pushout Cardinality, Net-Replacement, and Subtree Entropy Bounds

Net replacements `netReplacements` of a finite subtree, the repaired pushout cutset-edge count
formula `pushout_cutsetEdges_card` together with a counterexample
`exists_pushout_cutsetEdges_prod_ne` refuting the printed product formula on the `4`-regular tree,
step-wise cardinality and net-replacement estimates `pushoutDerives_card_le` and
`pushoutDerives_card_and_netReplacements_bounds`, the tree edge-vertex identity
`card_connectedFinset_eq_edgeCard_add_one`, and the connected-subtree entropy upper bound
`card_pushoutDerives_le` under standard Lean axioms.

## Main declarations

- `netReplacements`, `netReplacements_eq_sum`, `netReplacements_initialCutsetSubtree`: signed
  ground-state spin balance inside a cutset subtree.
- `pushout_cutsetEdges_card`: repaired additive cutset-edge formula under a single pushout.
- `exists_pushout_cutsetEdges_prod_ne`: counterexample on `SimpleGraph.regularTree 4` showing
  the product formula in the source fails (`12 ≠ 30`).
- `pushout_card_and_netReplacements`, `pushoutDerives_card_le`,
  `pushoutDerives_card_and_netReplacements_bounds`: interior cardinality and net-replacement
  bounds along pushout derivations.
- `card_connectedFinset_eq_edgeCard_add_one`, `finite_pushoutDerives`, `card_pushoutDerives_le`:
  tree vertex-edge identity and exponential bound on the number of `n`-step pushout subtrees.

## Source correspondence

Formalizes Section 4 (`sec: Counting cutsets and replacements`, `def: Pushout method`,
`rk: Pushout relevant quantities`, `lemma: Properies of cutset`, `rk: Relation edges and bonds`,
and `eq: Combinatorial weights`) of `main.tex` (`arXiv:2304.03102`).

## Formalization Notes

In `main.tex`, `def: Pushout method` writes the cutset-edge update as
a product `∏_{z ∈ children(y)} deg_children(z)` rather than the sum `∑_{z ∈ children(y)}
deg_children(z)`. Theorem `exists_pushout_cutsetEdges_prod_ne` constructs an explicit
counterexample on the `4`-regular tree (`SimpleGraph.regularTree 4`) where pushing out any
root-incident edge from the initial type-`0` cutset yields `12` cutset edges rather than `30`, and
`pushout_cutsetEdges_card` establishes the repaired sum formula.
-/

public section

namespace Papers.arxiv_2304_03102

open MeasureTheory Set Filter

section PushoutQuantitativeBounds

variable {V : Type*} {G : SimpleGraph V}

/-- Net replacements `N^L_repl = |{x ∈ Λ : ω^s_x = 0}| - |{x ∈ Λ : ω^s_x = 1}|`. -/
noncomputable def netReplacements (G : SimpleGraph V) (o : V) (s : Fin 2) (Λ : Finset V) : ℤ :=
  by
    classical
    exact ((Λ.filter fun x ↦
      (if s.val = 0 then groundState0 G o x else groundState1 G o x) = false).card : ℤ) -
      ((Λ.filter fun x ↦
        (if s.val = 0 then groundState0 G o x else groundState1 G o x) = true).card : ℤ)

/-- Definitional unfolding of `netReplacements`. -/
theorem netReplacements_def (G : SimpleGraph V) (o : V) (s : Fin 2) (Λ : Finset V) :
    netReplacements G o s Λ =
      ((Λ.filter fun x ↦
        (if s.val = 0 then groundState0 G o x else groundState1 G o x) = false).card : ℤ) -
        ((Λ.filter fun x ↦
          (if s.val = 0 then groundState0 G o x else groundState1 G o x) = true).card : ℤ) := by
  classical
  rfl

private lemma sum_filter_bool_eq {α : Type*} (Λ : Finset α) (g : α → Bool) :
    ((Λ.filter fun x ↦ g x = false).card : ℤ) -
      ((Λ.filter fun x ↦ g x = true).card : ℤ) =
      ∑ x ∈ Λ, if g x = false then (1 : ℤ) else -1 := by
  classical
  induction Λ using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, ← ih, Finset.filter_insert, Finset.filter_insert]
    cases h : g a <;>
      simp [Finset.card_insert_of_notMem (fun hm ↦ ha (Finset.mem_filter.mp hm).1)] <;> ring

/-- Signed-sum expression for `netReplacements`. -/
theorem netReplacements_eq_sum (G : SimpleGraph V) (o : V) (s : Fin 2) (Λ : Finset V) :
    netReplacements G o s Λ = ∑ x ∈ Λ,
      if (if s.val = 0 then groundState0 G o x else groundState1 G o x) = false then (1 : ℤ)
      else -1 := by
  classical
  rw [netReplacements_def]
  exact sum_filter_bool_eq Λ _

/-- Additivity of `netReplacements` over disjoint finite vertex sets. -/
theorem netReplacements_union [DecidableEq V] (G : SimpleGraph V) (o : V) (s : Fin 2)
    {Λ₁ Λ₂ : Finset V} (hdisj : Disjoint Λ₁ Λ₂) :
    netReplacements G o s (Λ₁ ∪ Λ₂) = netReplacements G o s Λ₁ + netReplacements G o s Λ₂ := by
  simp only [netReplacements_eq_sum, Finset.sum_union hdisj]

/-- Net replacements on the initial cutset subtree `initialCutsetSubtree hG o s`. -/
theorem netReplacements_initialCutsetSubtree (hG : G.IsTree) [G.LocallyFinite] (o : V)
    (s : Fin 2) :
    netReplacements G o s (initialCutsetSubtree hG o s) =
      if s.val = 0 then 1 else ((hG.childrenFinset o o).card : ℤ) - 1 := by
  classical
  rcases fin2_cases s with rfl | rfl
  · simp [netReplacements_eq_sum, initialCutsetSubtree_zero]
  · have ho : o ∉ hG.childrenFinset o o := fun h ↦ ((hG.mem_childrenFinset_iff).mp h).ne rfl
    rw [initialCutsetSubtree_one_eq_insert, netReplacements_eq_sum, Finset.sum_insert ho]
    have h1 : ∀ x ∈ hG.childrenFinset o o,
        (if groundState1 G o x = false then (1 : ℤ) else -1) = 1 := fun x hx ↦ by
      have hdx := dist_child_eq ((hG.mem_childrenFinset_iff).mp hx)
      simp [groundState1_apply_eq_false, hdx]
    have hsum : ∑ x ∈ hG.childrenFinset o o,
        (if groundState1 G o x = false then (1 : ℤ) else -1) =
        ((hG.childrenFinset o o).card : ℤ) := by
      rw [Finset.sum_congr rfl h1]; simp
    simp only [Fin.val_one, one_ne_zero, ↓reduceIte, groundState1_root, Bool.true_eq_false]
    rw [hsum]; ring

/-- Corrected cutset-edge count under pushout (fixing the product-to-sum typo): pushing out
`(x, y)` removes `(x, y)` and adds `∑ z ∈ children(y), deg_children(z)` new cutset edges. -/
theorem pushout_cutsetEdges_card (hG : G.IsTree) [G.LocallyFinite] {o : V} {Λ : Finset V}
    {x y : V} (hΛ : IsRootedSubtree hG o Λ) (he : (x, y) ∈ cutsetEdges hG o Λ) :
    (cutsetEdges hG o (pushoutSubtree hG o Λ y)).card + 1 =
      (cutsetEdges hG o Λ).card + ∑ z ∈ hG.childrenFinset o y, (hG.childrenFinset o z).card := by
  classical
  obtain ⟨_, hxy, hyΛ⟩ := (mem_cutsetEdges_iff hG).mp he
  have hpe : (hG.treeParent o y, y) ∈ cutsetEdges hG o Λ :=
    (hG.isAncestor_treeParent_of_isChild hxy) ▸ he
  let f : V → Finset (V × V) := fun z ↦
    (hG.childrenFinset o z).map ⟨fun v ↦ (z, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let newEdges : Finset (V × V) := (hG.childrenFinset o y).biUnion f
  have hdisj_ins := disjoint_insert_childrenFinset_of_mem_cutsetEdges hΛ he
  have hset_eq : cutsetEdges hG o (pushoutSubtree hG o Λ y) =
      (cutsetEdges hG o Λ).erase (x, y) ∪ newEdges := by
    ext ⟨u, v⟩; simp only [mem_cutsetEdges_iff, Finset.mem_union, Finset.mem_erase, newEdges, f,
      Finset.mem_biUnion, Finset.mem_map, hG.mem_childrenFinset_iff, pushoutSubtree_of_mem hG hpe]
    constructor
    · rintro ⟨huΛ' | huI, huv, hvΛ'⟩
      · exact Or.inl ⟨fun h ↦ by cases h; exact hvΛ' (Or.inr (Finset.mem_insert_self _ _)),
          huΛ', huv, fun h ↦ hvΛ' (Or.inl h)⟩
      · rcases Finset.mem_insert.mp huI with rfl | huc
        · exact absurd huv fun h ↦
            hvΛ' (Or.inr (Finset.mem_insert_of_mem ((hG.mem_childrenFinset_iff).mpr h)))
        · exact Or.inr ⟨u, (hG.mem_childrenFinset_iff).mp huc, v, huv, rfl⟩
    · rintro (⟨hne, huΛ, huv, hvΛ⟩ | ⟨z, hzy, v', hzv', heqv⟩)
      · refine ⟨Or.inl huΛ, huv, fun hvΛ' ↦ hvΛ'.elim hvΛ fun hvI ↦ ?_⟩
        rcases Finset.mem_insert.mp hvI with rfl | hvc
        · exact hne (Prod.ext ((hG.isAncestor_treeParent_of_isChild huv).symm.trans
            (hG.isAncestor_treeParent_of_isChild hxy)) rfl)
        · exact hyΛ (((hG.isAncestor_treeParent_of_isChild huv).symm.trans
            (hG.isAncestor_treeParent_of_isChild ((hG.mem_childrenFinset_iff).mp hvc))) ▸ huΛ)
      · cases heqv; have huy_ch := (hG.mem_childrenFinset_iff).mpr hzy
        refine ⟨Or.inr (Finset.mem_insert_of_mem huy_ch), hzv', fun hvΛ' ↦ hvΛ'.elim
          (fun hv ↦ ?_) (fun hvI ↦ ?_)⟩
        · have huΛ := hΛ.treeParent_mem hv hzv'.ne_root
          rw [hG.isAncestor_treeParent_of_isChild hzv'] at huΛ
          exact (Finset.disjoint_left.mp hdisj_ins huΛ) (Finset.mem_insert_of_mem huy_ch)
        · have hdu := dist_child_eq hzy; have hdv := dist_child_eq hzv'
          rcases Finset.mem_insert.mp hvI with rfl | hvc
          · omega
          · have := dist_child_eq ((hG.mem_childrenFinset_iff).mp hvc); omega
  have hdisj_edges : Disjoint ((cutsetEdges hG o Λ).erase (x, y)) newEdges :=
    Finset.disjoint_left.mpr fun ⟨u, v⟩ hu1 hu2 ↦ by
      have huΛ := ((mem_cutsetEdges_iff hG).mp (Finset.mem_of_mem_erase hu1)).1
      obtain ⟨z, hzy, _, _, heq⟩ := by simpa [newEdges, f] using hu2
      cases heq
      exact (Finset.disjoint_left.mp hdisj_ins huΛ)
        (Finset.mem_insert_of_mem ((hG.mem_childrenFinset_iff).mpr hzy))
  have hnew_card : newEdges.card =
      ∑ z ∈ hG.childrenFinset o y, (hG.childrenFinset o z).card := by
    have hdisj_f : (hG.childrenFinset o y : Set V).PairwiseDisjoint f :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ by
        obtain ⟨_, _, e1⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, e2⟩ := Finset.mem_map.mp h2
        exact hne (Prod.mk.inj (e1.trans e2.symm)).1
    rw [Finset.card_biUnion hdisj_f]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
  rw [hset_eq, Finset.card_union_of_disjoint hdisj_edges, hnew_card]
  have := Finset.card_erase_add_one he; omega

/-- Counterexample refuting the printed product formula for pushout cutset-edge counts: on the
`4`-regular tree rooted at `reducedTreeRoot 4`, every vertex has degree `4` (in `[3, 4]`), and
pushing out any child `y` of the root from the initial type-`0` cutset `Λ₀ = {ρ}` yields `12`
cutset edges whereas the product formula gives `4 - 1 + 27 = 30`. -/
theorem exists_pushout_cutsetEdges_prod_ne :
    let G := SimpleGraph.regularTree 4
    let hG : G.IsTree := SimpleGraph.isTree_regularTree 4
    let ρ := SimpleGraph.reducedTreeRoot 4
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 4) ∧
      ∃ Λ₀ : Finset (SimpleGraph.ReducedTreeWord 4), ∃ y : SimpleGraph.ReducedTreeWord 4,
        IsTypeChangingSubtree hG ρ 0 Λ₀ ∧
        (ρ, y) ∈ cutsetEdges hG ρ Λ₀ ∧
        (cutsetEdges hG ρ (pushoutSubtree hG ρ Λ₀ y)).card ≠
          (cutsetEdges hG ρ Λ₀).card - 1 +
            ∏ z ∈ hG.childrenFinset ρ y, (hG.childrenFinset ρ z).card := by
  classical
  let G := SimpleGraph.regularTree 4
  have hG : G.IsTree := SimpleGraph.isTree_regularTree 4
  let ρ := SimpleGraph.reducedTreeRoot 4
  have hdeg : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 4 := fun v ↦ by
    have hv : G.degree v = 4 := SimpleGraph.degree_regularTree 4 v
    exact ⟨by omega, by omega⟩
  let Λ₀ := initialCutsetSubtree hG ρ 0
  have hΛ₀ : IsTypeChangingSubtree hG ρ 0 Λ₀ :=
    isTypeChangingSubtree_initialCutsetSubtree hG ρ 0
  have hΛ₀_root : IsRootedSubtree hG ρ Λ₀ := ((isTypeChangingSubtree_def hG ρ 0 Λ₀).mp hΛ₀).1
  have hρ_ch_card : (hG.childrenFinset ρ ρ).card = 4 := by
    rw [childrenFinset_card_root hG ρ, show G.degree ρ = 4 from SimpleGraph.degree_regularTree 4 ρ]
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (hG.childrenFinset ρ ρ).card)
  have hy_ch : hG.IsChild ρ ρ y := (hG.mem_childrenFinset_iff).mp hy
  have hy_notMem : y ∉ Λ₀ := fun h ↦ by
    dsimp [Λ₀] at h
    rw [initialCutsetSubtree_zero, Finset.mem_singleton] at h; exact hy_ch.ne_root h
  have he : (ρ, y) ∈ cutsetEdges hG ρ Λ₀ :=
    (mem_cutsetEdges_iff hG).mpr ⟨hΛ₀_root.mem_root, hy_ch, hy_notMem⟩
  have hcut0_eq : cutsetEdges hG ρ Λ₀ =
      (hG.childrenFinset ρ ρ).map ⟨fun v ↦ (ρ, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨u, v⟩; simp only [mem_cutsetEdges_iff, Λ₀, initialCutsetSubtree_zero,
      Finset.mem_singleton, Finset.mem_map, hG.mem_childrenFinset_iff]
    constructor
    · rintro ⟨rfl, huv, _⟩; exact ⟨v, huv, rfl⟩
    · rintro ⟨w, hρw, heqv⟩; cases heqv
      exact ⟨rfl, hρw, fun h ↦ hρw.ne_root h⟩
  have hcut0_card : (cutsetEdges hG ρ Λ₀).card = 4 := by
    rw [hcut0_eq, Finset.card_map, hρ_ch_card]
  have hy_ch_card : (hG.childrenFinset ρ y).card = 3 := by
    rw [childrenFinset_card_ne_root hG hy_ch.ne_root,
      show G.degree y = 4 from SimpleGraph.degree_regularTree 4 y]
  have hz_ch_card : ∀ z ∈ hG.childrenFinset ρ y, (hG.childrenFinset ρ z).card = 3 := fun z hz ↦ by
    rw [childrenFinset_card_ne_root hG ((hG.mem_childrenFinset_iff).mp hz).ne_root,
      show G.degree z = 4 from SimpleGraph.degree_regularTree 4 z]
  have hsum : ∑ z ∈ hG.childrenFinset ρ y, (hG.childrenFinset ρ z).card = 9 := by
    rw [Finset.sum_congr rfl hz_ch_card, Finset.sum_const, hy_ch_card]; norm_num
  have hprod : ∏ z ∈ hG.childrenFinset ρ y, (hG.childrenFinset ρ z).card = 27 := by
    rw [Finset.prod_congr rfl hz_ch_card, Finset.prod_const, hy_ch_card]; norm_num
  have hpush := pushout_cutsetEdges_card hG hΛ₀_root he
  have hne : (cutsetEdges hG ρ (pushoutSubtree hG ρ Λ₀ y)).card ≠
      (cutsetEdges hG ρ Λ₀).card - 1 +
        ∏ z ∈ hG.childrenFinset ρ y, (hG.childrenFinset ρ z).card := by
    rw [hcut0_card, hsum] at hpush; rw [hcut0_card, hprod]; omega
  exact ⟨hdeg, Λ₀, y, hΛ₀, he, hne⟩

/-- Pushing out `(x, y) ∈ cutsetEdges` increases the interior cardinality by `d_y + 1` and the
net replacements by `d_y - 1`. -/
theorem pushout_card_and_netReplacements (hG : G.IsTree) [G.LocallyFinite] {o : V} {s : Fin 2}
    {Λ : Finset V} {x y : V} (hΛ : IsTypeChangingSubtree hG o s Λ)
    (he : (x, y) ∈ cutsetEdges hG o Λ) :
    (pushoutSubtree hG o Λ y).card = Λ.card + (hG.childrenFinset o y).card + 1 ∧
      netReplacements G o s (pushoutSubtree hG o Λ y) =
        netReplacements G o s Λ + (hG.childrenFinset o y).card - 1 := by
  classical
  obtain ⟨_, hxy, _⟩ := (mem_cutsetEdges_iff hG).mp he
  have hpe : (hG.treeParent o y, y) ∈ cutsetEdges hG o Λ :=
    (hG.isAncestor_treeParent_of_isChild hxy) ▸ he
  have hΛ_root : IsRootedSubtree hG o Λ := ((isTypeChangingSubtree_def hG o s Λ).mp hΛ).1
  have hdisj := disjoint_insert_childrenFinset_of_mem_cutsetEdges hΛ_root he
  have hy_notCh : y ∉ hG.childrenFinset o y := fun h ↦ ((hG.mem_childrenFinset_iff).mp h).ne rfl
  rw [pushoutSubtree_of_mem hG hpe, Finset.card_union_of_disjoint hdisj,
    Finset.card_insert_of_notMem hy_notCh]
  refine ⟨by omega, ?_⟩
  rw [netReplacements_union G o s hdisj,
    netReplacements_eq_sum G o s (insert y (hG.childrenFinset o y)), Finset.sum_insert hy_notCh]
  have hx_par : G.dist o x % 2 = s.val := by
    simpa using ((isTypeChangingSubtree_iff_cutset_parity hG o s Λ).mp hΛ).2 (x, y) he
  have hdy : G.dist o y = G.dist o x + 1 := dist_child_eq hxy
  have hy_val : (if (if s.val = 0 then groundState0 G o y else groundState1 G o y) = false
      then (1 : ℤ) else -1) = -1 := ite_eq_right_iff.mpr fun h ↦
    absurd ((groundState_eq_false_iff G o y s).mp h) (by
      have hs : s.val < 2 := s.isLt
      omega)
  have h1 : ∀ z ∈ hG.childrenFinset o y,
      (if (if s.val = 0 then groundState0 G o z else groundState1 G o z) = false
        then (1 : ℤ) else -1) = 1 := fun z hz ↦ by
    have hdz := dist_child_eq ((hG.mem_childrenFinset_iff).mp hz)
    have hdz_par : G.dist o z % 2 = s.val := by
      rw [hdz, hdy, Nat.add_assoc, Nat.add_mod_right, hx_par]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ((groundState_eq_false_iff G o z s).mpr hdz_par) h
  have hch_sum : ∑ z ∈ hG.childrenFinset o y,
      (if (if s.val = 0 then groundState0 G o z else groundState1 G o z) = false
        then (1 : ℤ) else -1) = ((hG.childrenFinset o y).card : ℤ) := by
    rw [Finset.sum_congr rfl h1]; simp
  rw [hy_val, hch_sum]; ring

/-- Upper bound `|Λ| ≤ 1 + (n + s) * (dMax + 1)` for an `n`-step pushout derivation of type `s`
when all degrees are at most `dMax + 1`. -/
theorem pushoutDerives_card_le (hG : G.IsTree) [G.LocallyFinite] {o : V} {s : Fin 2}
    {n : ℕ} {Λ : Finset V} {dMax : ℕ} (hdeg_hi : ∀ v, G.degree v ≤ dMax + 1)
    (hder : PushoutDerives hG o s n Λ) : Λ.card ≤ 1 + (n + s.val) * (dMax + 1) := by
  induction hder with
  | base =>
    rcases fin2_cases s with rfl | rfl
    · rw [initialCutsetSubtree_card_zero]; simp
    · rw [initialCutsetSubtree_card_one, childrenFinset_card_root hG o]
      have := hdeg_hi o; simp; omega
  | @step n Λ x y hder he ih =>
    obtain ⟨hcard, _⟩ := pushout_card_and_netReplacements hG hder.isTypeChangingSubtree he
    obtain ⟨_, hxy, _⟩ := (mem_cutsetEdges_iff hG).mp he
    have hch : (hG.childrenFinset o y).card ≤ dMax := card_childrenFinset_le hG hdeg_hi hxy.ne_root
    have hmul : (n + 1 + s.val) * (dMax + 1) = (n + s.val) * (dMax + 1) + (dMax + 1) := by ring
    calc (pushoutSubtree hG o Λ y).card
        = Λ.card + (hG.childrenFinset o y).card + 1 := hcard
      _ ≤ (1 + (n + s.val) * (dMax + 1)) + dMax + 1 := by omega
      _ = 1 + (n + 1 + s.val) * (dMax + 1) := by omega

/-- Combined interior cardinality upper bound and net-replacement lower bound for an `n`-step
pushout derivation of type `s`. -/
theorem pushoutDerives_card_and_netReplacements_bounds (hG : G.IsTree) [G.LocallyFinite]
    {o : V} {s : Fin 2} {n : ℕ} {Λ : Finset V} {dMax : ℕ}
    (hdeg_lo : ∀ v, 1 ≤ G.degree v) (hdeg_hi : ∀ v, G.degree v ≤ dMax + 1)
    (hder : PushoutDerives hG o s n Λ) :
    Λ.card ≤ 1 + (n + s.val) * (dMax + 1) ∧
      (1 : ℤ) + (n + s.val) * ((dMin G : ℤ) - 1) ≤ netReplacements G o s Λ := by
  refine ⟨pushoutDerives_card_le hG hdeg_hi hder, ?_⟩
  induction hder with
  | base =>
    rcases fin2_cases s with rfl | rfl
    · rw [netReplacements_initialCutsetSubtree]; simp
    · rw [netReplacements_initialCutsetSubtree, childrenFinset_card_root hG o]
      have := hdeg_lo o; have := dMin_le_degree_sub_one (G := G) o
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte]; omega
  | @step n Λ x y hder he ih =>
    obtain ⟨_, hnr⟩ := pushout_card_and_netReplacements hG hder.isTypeChangingSubtree he
    obtain ⟨_, hxy, _⟩ := (mem_cutsetEdges_iff hG).mp he
    have : (dMin G : ℤ) ≤ ((hG.childrenFinset o y).card : ℤ) :=
      Int.ofNat_le.mpr (dMin_le_card_childrenFinset hG hxy.ne_root)
    push_cast at ih ⊢; linarith

/-- For any finite connected vertex set `W` in a tree `G`, `|W| = |E(G[W])| + 1`. -/
theorem card_connectedFinset_eq_edgeCard_add_one (hG : G.IsTree) {W : Finset V}
    (hconn : (G.induce (W : Set V)).Connected) [Fintype (G.induce (W : Set V)).edgeSet] :
    W.card = (G.induce (W : Set V)).edgeFinset.card + 1 := by
  have htree : (G.induce (W : Set V)).IsTree := ⟨hconn, hG.isAcyclic.induce (W : Set V)⟩
  simpa [Fintype.card_coe] using htree.card_edgeFinset.symm

private lemma pushoutDerives_subset_connectedSubgraph (hG : G.IsTree) [G.LocallyFinite]
    (o : V) (s : Fin 2) (n : ℕ) {dMax : ℕ} (hdeg : ∀ v, G.degree v ≤ dMax + 1) :
    {Λ : Finset V | PushoutDerives hG o s n Λ} ⊆
      {W : Finset V | o ∈ W ∧ (G.induce (W : Set V)).Connected ∧
        W.card ≤ 1 + (n + s.val) * (dMax + 1)} := fun Λ hder ↦
  have hroot : IsRootedSubtree hG o Λ :=
    ((isTypeChangingSubtree_def hG o s Λ).mp hder.isTypeChangingSubtree).1
  ⟨hroot.mem_root, hroot.induce_connected, pushoutDerives_card_le hG hdeg hder⟩

/-- Finiteness of the family of `n`-step type-`s` cutset subtrees rooted at `o`. -/
theorem finite_pushoutDerives (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2)
    (n : ℕ) {dMax : ℕ} (hdeg : ∀ v, G.degree v ≤ dMax + 1) :
    ({Λ : Finset V | PushoutDerives hG o s n Λ}).Finite :=
  (SimpleGraph.finite_connectedSubgraphFinset_le hdeg o ((n + s.val) * (dMax + 1))).subset
    (pushoutDerives_subset_connectedSubgraph hG o s n hdeg)

/-- The number of `n`-step type-`s` cutset subtrees rooted at `o` in a tree of maximum degree
`dMax + 1` (`1 ≤ dMax`) is at most `(dMax + 1) ^ (2 * (n + s) * (dMax + 1))`. -/
theorem card_pushoutDerives_le (hG : G.IsTree) [G.LocallyFinite] (o : V) (s : Fin 2)
    (n : ℕ) {dMax : ℕ} (hdeg : ∀ v, G.degree v ≤ dMax + 1) (hdMax : 1 ≤ dMax) :
    ({Λ : Finset V | PushoutDerives hG o s n Λ}).ncard ≤
      (dMax + 1) ^ (2 * (n + s.val) * (dMax + 1)) := by
  have hfin := SimpleGraph.finite_connectedSubgraphFinset_le hdeg o ((n + s.val) * (dMax + 1))
  have hbound := SimpleGraph.card_connectedSubgraphFinset_le hdeg (by omega : 2 ≤ dMax + 1) o
    ((n + s.val) * (dMax + 1))
  rw [← mul_assoc] at hbound
  exact (Set.ncard_le_ncard (pushoutDerives_subset_connectedSubgraph hG o s n hdeg) hfin).trans
    hbound

end PushoutQuantitativeBounds

end Papers.arxiv_2304_03102

end
