module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquin Diaz Boils, Orlando Galdames Bravo,
   "A lattice-ordered monoid on multilayer networks", arXiv:2308.16630,
   https://arxiv.org/abs/2308.16630. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16630.PartialMonoid

import Mathlib.Tactic.FinCases

/-!
# Counterexamples and Source Discrepancy Witnesses

This module proves compiling Lean counterexamples on genuine carriers for the compiled-TeX
statement discrepancies documented in `README.md#formalization-notes` for
*A lattice-ordered monoid on multilayer networks* (`arXiv:2308.16630`).

## Main declarations

- `Papers.arxiv_2308_16630.erratum_order_inversion`: lines 318–319 verbally invert $\otimes$
  and $\odot$ in the definition of $\le$, conflicting with line 302
  ($G \otimes H \otimes K \le G \odot H \otimes K$).
- `Papers.arxiv_2308_16630.erratum_ex2_khg_arrow_label`: line 355 labels both outgoing
  arrows from $K \otimes H \otimes G$ with $f_2$, whereas $f_1$ gives $H \odot K \otimes G$ and
  $f_2$ gives $K \otimes G \odot H$.
- `Papers.arxiv_2308_16630.erratum_mergeAt_foldl_index_bound`: lines 366–367 index
  $f_{i_1} \cdots f_{i_k}$ up to $k$ instead of $k - 1$.
- `Papers.arxiv_2308_16630.erratum_modality_axiom1`: line 515 Modality Axiom (1)
  $\diamondsuit_\alpha (x \wedge y) = x \wedge \diamondsuit_\alpha y$ fails at $k = 2$.
- `Papers.arxiv_2308_16630.erratum_interior_idempotence`,
  `Papers.arxiv_2308_16630.erratum_mergeAt_not_interior`,
  `Papers.arxiv_2308_16630.erratum_cover_collapse`,
  `Papers.arxiv_2308_16630.erratum_cover_proposition_interior`,
  `Papers.arxiv_2308_16630.erratum_cover_proposition_closure`: Section 3 idempotence typo
  (line 557), non-interior `mergeAt` ($f_{\vec{a}_j, \vec{b}_j}$, line 590), degenerate covering
  condition (line 593), reversed tuple cover equivalence (line 597), and false covering
  propositions (lines 599–603 and 646–650) refuted on genuine carriers.
- `Papers.arxiv_2308_16630.erratum_concat_unique_min`,
  `Papers.arxiv_2308_16630.erratum_permConcat_not_lattice`: lines 728–736 attribute $k!$
  minimal elements $m_\pi$ of $MG^{\otimes C}$ to $\bigcirc G(k)$, whereas $\bigcirc G(k)$ has
  unique minimum `botConcat` and $MG^{\otimes C}$ lacks binary meets and joins for $k = 3$.
- `Papers.arxiv_2308_16630.erratum_prop1_inconsistent`,
  `Papers.arxiv_2308_16630.erratum_prop1_implication_counterexample`,
  `Papers.arxiv_2308_16630.erratum_monoid_prop_inconsistent`,
  `Papers.arxiv_2308_16630.erratum_monoid_prop_counterexample`: Section 4 Proposition `prop1`
  (lines 782–792) and Section 5 monoid-homomorphism proposition (lines 955–959) are jointly
  inconsistent and fail even under the one-way non-absorption implication.
- `Papers.arxiv_2308_16630.erratum_ideal_def_not_lowerSet`,
  `Papers.arxiv_2308_16630.erratum_example42_second_diagram_not_directed`: Section 4.2 ideal
  definition at line 842 omits downward closure, and Example 4.11's second diagram in
  Subsection 4.2 (lines 868–870) is not upward directed inside the 5-element set.
- `Papers.arxiv_2308_16630.erratum_drl_pmin_failure`: Section 5 DRl-partial monoid claim
  (lines 1027–1042) fails under partial minimum $+$ with identity $0 = 1_\odot$.
- `Papers.arxiv_2308_16630.erratum_order_pmin_eq_right`: line 1070 characterization
  $x \le y \iff x + y = y$ fails under partial minimum $+$ at $k = 2$.

## Source correspondence

Each declaration corresponds directly to its matching item in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2308_16630

/-! ### Helper two-layer network -/

/-- A concrete two-layer network on `Fin 2` nodes and `Fin 2` colors for $k = 2$ witnesses. -/
def exTwoLayerNetwork : Fin 2 → ColoredLayer (Fin 2) (Fin 2)
  | 0 =>
    { verts := {0, 1}
      edges := {s(0, 1)}
      mult e := if e = s(0, 1) then 1 else 0
      col e := if e = s(0, 1) then {0} else ∅
      mem_edges_iff e := by simp only [Finset.mem_singleton]; split_ifs <;> simp_all
      ends_mem_verts e he v hv := by
        rw [Finset.mem_singleton] at he
        subst he
        revert v hv; decide
      col_eq_empty_of_not_mem e he := by
        rw [Finset.mem_singleton] at he
        simp [he] }
  | 1 =>
    { verts := {0, 1}
      edges := {s(0, 1)}
      mult e := if e = s(0, 1) then 1 else 0
      col e := if e = s(0, 1) then {1} else ∅
      mem_edges_iff e := by simp only [Finset.mem_singleton]; split_ifs <;> simp_all
      ends_mem_verts e he v hv := by
        rw [Finset.mem_singleton] at he
        subst he
        revert v hv; decide
      col_eq_empty_of_not_mem e he := by
        rw [Finset.mem_singleton] at he
        simp [he] }

/-! ### Decidable `PermConcat` order helper on `Fin 3` -/

private def decBlockRel3 (L₁ L₂ : List (Finset (Fin 3))) : Prop :=
  ∃ (f : Fin L₁.length → Fin L₂.length),
    Monotone f ∧ Function.Surjective f ∧
      ∀ q : Fin L₂.length,
        L₂[q] = (Finset.univ.filter (fun p ↦ f p = q)).biUnion (fun p ↦ L₁[p])

private instance (L₁ L₂ : List (Finset (Fin 3))) : Decidable (decBlockRel3 L₁ L₂) :=
  inferInstanceAs <| Decidable
    (∃ (f : Fin L₁.length → Fin L₂.length),
      Monotone f ∧ Function.Surjective f ∧
        ∀ q : Fin L₂.length,
          L₂[q] = (Finset.univ.filter (fun p ↦ f p = q)).biUnion (fun p ↦ L₁[p]))

private theorem blocks_le_iff_decBlockRel3 {V C : Type*} {G : Fin 3 → ColoredLayer V C}
    {x y : PermConcat G} : x ≤ y ↔ decBlockRel3 x.blocks y.blocks := by
  constructor
  · rintro ⟨f, hfm, hfs, hfb⟩
    exact ⟨f, hfm, hfs, hfb⟩
  · rintro ⟨f, hfm, hfs, hfb⟩
    exact ⟨f, hfm, hfs, hfb⟩

/-! ### Discrepancies 1 & 2: Section 2 verbal order inversion & index bound -/

/-- Lines 318–319 state that $x \le y$ iff there is no $i$ with $\oslash^i = \otimes$ and
$\ominus^i = \odot$, which defines the reverse order $\ge$ and rejects
$G \otimes H \le G \odot H$ (conflicting with line 302 $G \otimes H \otimes K \le
G \odot H \otimes K$). -/
theorem erratum_order_inversion :
    let bot2 : MultilayerConcat exTwoLayerNetwork := MultilayerConcat.botConcat exTwoLayerNetwork
    let top2 : MultilayerConcat exTwoLayerNetwork := MultilayerConcat.topConcat exTwoLayerNetwork
    bot2 ≤ top2 ∧
      ¬ (∀ i : Fin 1, ¬ (bot2.ops i = LayerOp.tensor ∧ top2.ops i = LayerOp.odot)) := by
  refine ⟨MultilayerConcat.botConcat_le _, ?_⟩
  intro h
  exact h 0 ⟨rfl, rfl⟩

/-- Lines 366–367 write $f_{i_1} \cdots f_{i_k}$ for $i_1 < \dots < i_k$ a permutation of
$\{1, \dots, k\}$, whereas $\bigcirc G(k)$ only has $k - 1$ operator positions ($f_k$ is not
indexed; `Fin (2 - 1)` has cardinality $1 < 2$). -/
theorem erratum_mergeAt_foldl_index_bound :
    Fintype.card (Fin (2 - 1)) = 1 ∧ 1 < 2 := by
  decide

/-- Line 355 labels both outgoing arrows from $K \otimes H \otimes G$ with `f_2` (`\ar[ulll]|{f_2}`
and `\ar[u]|{f_2}`), whereas on the `(K, H, G)`-ordered tuple of `exThreeLayerNetwork`,
`mergeAt 0` ($f_1$) yields `H ⊙ K ⊗ G` (used colors `[{1, 2}, {0}]`) and `mergeAt 1` ($f_2$)
yields the distinct concatenation `K ⊗ G ⊙ H` (used colors `[{2}, {0, 1}]`), with both lying
above `K ⊗ H ⊗ G`. -/
theorem erratum_ex2_khg_arrow_label :
    let khgLayers : Fin 3 → ColoredLayer (Fin 4) (Fin 3) := fun i ↦
      match i with
      | 0 => exThreeLayerNetwork 2
      | 1 => exThreeLayerNetwork 1
      | 2 => exThreeLayerNetwork 0
    let khg : PermConcat exThreeLayerNetwork := ⟨[{2}, {1}, {0}], by decide, by decide, by decide⟩
    let hk_g : PermConcat exThreeLayerNetwork := ⟨[{1, 2}, {0}], by decide, by decide, by decide⟩
    let k_gh : PermConcat exThreeLayerNetwork := ⟨[{2}, {0, 1}], by decide, by decide, by decide⟩
    let f1Res := MultilayerConcat.mergeAt (0 : Fin 2) (MultilayerConcat.botConcat khgLayers)
    let f2Res := MultilayerConcat.mergeAt (1 : Fin 2) (MultilayerConcat.botConcat khgLayers)
    f1Res.eval.map ColoredLayer.usedColors = [{1, 2}, {0}] ∧
      f2Res.eval.map ColoredLayer.usedColors = [{2}, {0, 1}] ∧
      f1Res.eval ≠ f2Res.eval ∧ hk_g ≠ k_gh ∧ khg ≤ hk_g ∧ khg ≤ k_gh := by
  intro khgLayers khg hk_g k_gh f1Res f2Res
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro hev
    have hcol := congrArg (List.map ColoredLayer.usedColors) hev
    revert hcol
    decide
  · intro h
    have hb := congrArg PermConcat.blocks h
    revert hb
    decide
  · have h : decBlockRel3 khg.blocks hk_g.blocks := by decide
    exact blocks_le_iff_decBlockRel3.mpr h
  · have h : decBlockRel3 khg.blocks k_gh.blocks := by decide
    exact blocks_le_iff_decBlockRel3.mpr h

/-! ### Discrepancy 3: Section 2.2 Modality Axiom (1) -/

/-- Modality Axiom (1) at line 515
($\diamondsuit_\alpha(x \wedge y) = x \wedge \diamondsuit_\alpha y$)
fails at $k = 2$ for $\alpha = \{0\}$, $x = G_0 \otimes G_1$, $y = G_0 \otimes G_1$: LHS is
$1_\odot$ while RHS is $G_0 \otimes G_1$. -/
theorem erratum_modality_axiom1 :
    let bot2 : MultilayerConcat exTwoLayerNetwork := MultilayerConcat.botConcat exTwoLayerNetwork
    MultilayerConcat.diamond ({0} : Finset (Fin 1)) (bot2 ⊓ bot2) ≠
      bot2 ⊓ MultilayerConcat.diamond ({0} : Finset (Fin 1)) bot2 := by
  intro bot2 h
  have h0 := congrArg (fun z : MultilayerConcat exTwoLayerNetwork ↦ z.ops 0) h
  cases h0

/-! ### Discrepancy 4: Section 3 idempotence typo & covering propositions -/

/-- Line 557 prints idempotence as $f(f(x)) = x$ instead of $f(f(x)) = f(x)$; a genuine
interior mapping on `Bool × Bool` (witnessed by `ex_unique_pred_interior_witness`) satisfies
$f(f(x)) = f(x)$ and violates $f(f((true, false))) = (true, false)$. -/
theorem erratum_interior_idempotence :
    let f := tupleReplace (fun _ : Fin 1 ↦ (true, false)) (fun _ ↦ (false, false))
    IsInteriorMap f ∧ f (f (true, false)) ≠ (true, false) := by
  intro f
  refine ⟨ex_unique_pred_interior_witness, ?_⟩
  have hf : f (true, false) = (false, false) :=
    tupleReplace_apply_eq (fun _ _ _ ↦ rfl) 0
  have hf0 : f (false, false) = (false, false) := by
    apply tupleReplace_eq_self_of_notMem
    rintro ⟨_, h⟩
    cases h
  rw [hf, hf0]
  decide

/-- Line 590 claims $f_{\vec{a}_j, \vec{b}_j}$ (`mergeAt`) is an interior mapping, whereas for
$k \ge 2$ (`exTwoLayerNetwork`) it is a closure mapping (`isClosureMap_mergeAt`) and not interior
because `mergeAt 0 bot2 = top2 ≰ bot2`. -/
theorem erratum_mergeAt_not_interior :
    IsClosureMap (MultilayerConcat.mergeAt (0 : Fin 1) (G := exTwoLayerNetwork)) ∧
      ¬ IsInteriorMap (MultilayerConcat.mergeAt (0 : Fin 1) (G := exTwoLayerNetwork)) := by
  refine ⟨MultilayerConcat.isClosureMap_mergeAt 0, fun hf ↦ ?_⟩
  have hle := (isInteriorMap_iff_isIdempotentPosetComonad _).mp hf |>.2.1
    (MultilayerConcat.botConcat exTwoLayerNetwork)
  exact LayerOp.not_odot_le_tensor (hle 0)

/-- Line 593 formalizes covering $b \preceq a$ as "$b \le a$ and $\forall x \le a,\, x \le b$".
In any partial order, taking $x = a$ forces $a \le b$, hence $b = a$. -/
theorem erratum_cover_collapse {P : Type*} [PartialOrder P] {a b : P}
    (hle : b ≤ a) (hcov : ∀ x : P, x ≤ a → x ≤ b) : b = a :=
  le_antisymm hle (hcov a le_rfl)

/-- Under standard covering $b_i \lessdot a_i$ (`b i ⋖ a i`), the Section 3 interior covering
proposition (lines 599–603) fails on `Bool × Bool`: taking $a = ((true, true))$,
$b = ((true, false))$ satisfies $b \lessdot a$ and $\{b\} \cap \{a\} = \emptyset$, yet
$f_{a,b}$ is not monotone because $(false, true) \le (true, true)$ while
$f_{a,b}(false, true) = (false, true) \not\le (true, false) = f_{a,b}(true, true)$. -/
theorem erratum_cover_proposition_interior :
    let a : Fin 1 → Bool × Bool := fun _ ↦ (true, true)
    let b : Fin 1 → Bool × Bool := fun _ ↦ (true, false)
    Disjoint (Set.range a) (Set.range b) ∧ (∀ i, b i ⋖ a i) ∧
      ¬ IsInteriorMap (tupleReplace a b) := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro x ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    cases h
  · intro _
    refine ⟨by simp [a, b, Prod.lt_iff], fun z hbz hza ↦ ?_⟩
    rcases z with ⟨z₁, z₂⟩
    have hz1 := hbz.le.1
    cases z₁ <;> cases z₂
    · exact absurd hz1 (by decide)
    · exact absurd hz1 (by decide)
    · exact absurd hbz.ne (by decide)
    · exact absurd hza.ne (by decide)
  · intro hf
    have hmono := (isInteriorMap_iff_isIdempotentPosetComonad _).mp hf |>.1
    have hle : (false, true) ≤ (true, true) := by decide
    have hfle := hmono hle
    have hfa : tupleReplace a b (true, true) = (true, false) :=
      tupleReplace_apply_eq (fun _ _ _ ↦ rfl) 0
    have hf0 : tupleReplace a b (false, true) = (false, true) := by
      apply tupleReplace_eq_self_of_notMem
      rintro ⟨_, h⟩
      cases h
    rw [hfa, hf0] at hfle
    exact absurd hfle (by decide)

/-- Dual failure of the Section 3 closure covering proposition (lines 646–650) on
`Bool × Bool`: $a = ((false, false)) \lessdot ((true, false)) = b$, yet $(false, false) \le
(false, true)$ maps to $(true, false) \not\le (false, true)$. -/
theorem erratum_cover_proposition_closure :
    let a : Fin 1 → Bool × Bool := fun _ ↦ (false, false)
    let b : Fin 1 → Bool × Bool := fun _ ↦ (true, false)
    Disjoint (Set.range a) (Set.range b) ∧ (∀ i, a i ⋖ b i) ∧
      ¬ IsClosureMap (tupleReplace a b) := by
  intro a b
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro x ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    cases h
  · intro _
    refine ⟨by simp [a, b, Prod.lt_iff], fun z haz hzb ↦ ?_⟩
    rcases z with ⟨z₁, z₂⟩
    have hz2 := hzb.le.2
    cases z₁ <;> cases z₂
    · exact absurd haz.ne (by decide)
    · exact absurd hz2 (by decide)
    · exact absurd hzb.ne (by decide)
    · exact absurd hz2 (by decide)
  · intro hf
    have hmono := (isClosureMap_iff_isIdempotentPosetMonad _).mp hf |>.1
    have hle : (false, false) ≤ (false, true) := by decide
    have hfle := hmono hle
    have hfa : tupleReplace a b (false, false) = (true, false) :=
      tupleReplace_apply_eq (fun _ _ _ ↦ rfl) 0
    have hf0 : tupleReplace a b (false, true) = (false, true) := by
      apply tupleReplace_eq_self_of_notMem
      rintro ⟨_, h⟩
      cases h
    rw [hfa, hf0] at hfle
    exact absurd hfle (by decide)

/-! ### Discrepancy 5: Section 4 minimal elements $m_\pi$ and $MG^{\otimes C}$ not a lattice -/

private theorem perm3_no_common_lb_ghk_hgk :
    ¬ ∃ z ∈ perm3Blocks,
      decBlockRel3 z [({0} : Finset (Fin 3)), {1}, {2}] ∧
      decBlockRel3 z [({1} : Finset (Fin 3)), {0}, {2}] := by
  decide

/-- Lines 728–736 attribute $k!$ minimal elements $m_\pi$ to $\bigcirc G(k)$, conflating
$\bigcirc G(k)$ with $MG^{\otimes C}$: in $\bigcirc G(k)$ ($k = 3$), `botConcat` is the unique
minimal element. -/
theorem erratum_concat_unique_min :
    ∀ x : MultilayerConcat exThreeLayerNetwork,
      IsMin x → x = MultilayerConcat.botConcat exThreeLayerNetwork :=
  fun _ hx ↦ le_antisymm (hx bot_le) bot_le

/-- Moreover, for $k = 3$, $MG^{\otimes C}$ (`PermConcat exThreeLayerNetwork`) is not a
meet-semilattice (hence not a lattice): `G ⊗ H ⊗ K` and `H ⊗ G ⊗ K` are distinct minimal
elements with no common lower bound in $MG^{\otimes C}$. -/
theorem erratum_permConcat_not_lattice :
    let ghk : PermConcat exThreeLayerNetwork := ⟨[{0}, {1}, {2}], by decide, by decide, by decide⟩
    let hgk : PermConcat exThreeLayerNetwork := ⟨[{1}, {0}, {2}], by decide, by decide, by decide⟩
    IsMin ghk ∧ IsMin hgk ∧ ghk ≠ hgk ∧
      ¬ ∃ z : PermConcat exThreeLayerNetwork, z ≤ ghk ∧ z ≤ hgk := by
  intro ghk hgk
  have hmin1 : ∀ l ∈ perm3Blocks,
      decBlockRel3 l [({0} : Finset (Fin 3)), {1}, {2}] →
        l = [({0} : Finset (Fin 3)), {1}, {2}] := by
    decide
  have hmin2 : ∀ l ∈ perm3Blocks,
      decBlockRel3 l [({1} : Finset (Fin 3)), {0}, {2}] →
        l = [({1} : Finset (Fin 3)), {0}, {2}] := by
    decide
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, ?_, ?_⟩
  · have hz' : z.blocks = ghk.blocks :=
      hmin1 z.blocks (mem_perm3Blocks_of_blocks z) (blocks_le_iff_decBlockRel3.mp hz)
    exact (PermConcat.ext hz').symm ▸ le_rfl
  · have hz' : z.blocks = hgk.blocks :=
      hmin2 z.blocks (mem_perm3Blocks_of_blocks z) (blocks_le_iff_decBlockRel3.mp hz)
    exact (PermConcat.ext hz').symm ▸ le_rfl
  · intro h
    have hb := congrArg PermConcat.blocks h
    revert hb
    decide
  · rintro ⟨z, hz1, hz2⟩
    exact perm3_no_common_lb_ghk_hgk ⟨z.blocks, mem_perm3Blocks_of_blocks z,
      blocks_le_iff_decBlockRel3.mp hz1, blocks_le_iff_decBlockRel3.mp hz2⟩

/-! ### Discrepancy 6: Section 4 Proposition `prop1` and Section 5 monoid proposition -/

/-- Lines 782–792 assume simultaneously that $n \ge 1$, $\{\vec{a}\} \cap \{\vec{b}\} =
\emptyset$, $\vec{b}$ is bottom in $L^n$, and $\vec{a}$ is strictly not absorbing for $\wedge$
($\forall x\, y,\, x \ne \vec{a}_0 \wedge y \ne \vec{a}_0 \iff x \wedge y \ne \vec{a}_0$). On any
lower-bounded lattice, taking $x = a_0$ and $y = \bot$ produces $a_0 \sqcap \bot = \bot \ne a_0$
while $x = a_0$, yielding a contradiction. -/
theorem erratum_prop1_inconsistent {L : Type*} [Lattice L] [OrderBot L] {n : ℕ} (hn : 0 < n)
    (a b : Fin n → L) (hdisj : Disjoint (Set.range a) (Set.range b))
    (hb : ∀ i : Fin n, b i = ⊥)
    (hsna : ∀ i : Fin n, ∀ x y : L, (x ≠ a i ∧ y ≠ a i) ↔ x ⊓ y ≠ a i) : False := by
  let i0 : Fin n := ⟨0, hn⟩
  have hne : a i0 ≠ ⊥ := by
    intro heq
    have hmem : a i0 ∈ Set.range a := ⟨i0, rfl⟩
    have hmemB : a i0 ∈ Set.range b := ⟨i0, by rw [hb i0, heq]⟩
    exact Set.disjoint_left.mp hdisj hmem hmemB
  have hmeet : a i0 ⊓ ⊥ ≠ a i0 := by
    rw [inf_bot_eq]
    exact hne.symm
  exact ((hsna i0 (a i0) ⊥).mpr hmeet).1 rfl

/-- When only the one-way non-absorption implication
$(x \ne a \land y \ne a \implies x \sqcap y \ne a)$ is assumed, $f_{\vec{a},\vec{\bot}}$ need
not preserve meets on `Bool × Bool`: taking $a = ((true, true))$ leaves $(true, true) \sqcap
(true, false) = (true, false)$ fixed whereas
$f((true, true)) \sqcap f((true, false)) = \bot \sqcap (true, false) = \bot$. -/
theorem erratum_prop1_implication_counterexample :
    let a : Fin 1 → Bool × Bool := fun _ ↦ (true, true)
    let f := tupleReplace a (fun _ ↦ (⊥ : Bool × Bool))
    Disjoint (Set.range a) (Set.range (fun _ : Fin 1 ↦ (⊥ : Bool × Bool))) ∧
      (∀ x y : Bool × Bool, x ≠ a 0 → y ≠ a 0 → x ⊓ y ≠ a 0) ∧
      f ((true, true) ⊓ (true, false)) ≠ f (true, true) ⊓ f (true, false) := by
  intro a f
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro x ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    cases h
  · intro x y hx hy hxy
    exact hx (top_unique ((le_inf_iff.mp hxy.ge).1))
  · have hftt : f (true, true) = (false, false) :=
      tupleReplace_apply_eq (fun _ _ _ ↦ rfl) 0
    have hftf : f (true, false) = (true, false) := by
      apply tupleReplace_eq_self_of_notMem
      rintro ⟨_, h⟩
      cases h
    have hinf : ((true, true) : Bool × Bool) ⊓ (true, false) = (true, false) := by decide
    rw [hinf, hftt, hftf]
    decide

/-- Section 5 monoid-homomorphism proposition (lines 955–959) assumes simultaneously that
$n \ge 1$, $\{\vec{a}\} \cap \{\vec{b}\} = \emptyset$, $\vec{b}$ is absorbing
($b_0 + x = b_0 = x + b_0$), and $\vec{a}$ is strictly not absorbing
($\forall x\, y,\, x \ne a_0 \wedge y \ne a_0 \iff x + y \ne a_0$). Taking $x = a_0$ and
$y = b_0$ yields $a_0 + b_0 = b_0 \ne a_0$ (contradicting $x \ne a_0 \wedge y \ne a_0$). -/
theorem erratum_monoid_prop_inconsistent {M : Type*} [AddMonoid M] {n : ℕ} (hn : 0 < n)
    (a b : Fin n → M) (hdisj : Disjoint (Set.range a) (Set.range b))
    (hb : ∀ i : Fin n, ∀ x : M, b i + x = b i ∧ x + b i = b i)
    (hsna : ∀ i : Fin n, ∀ x y : M, (x ≠ a i ∧ y ≠ a i) ↔ x + y ≠ a i) : False := by
  let i0 : Fin n := ⟨0, hn⟩
  have hne : a i0 ≠ b i0 := fun heq ↦
    Set.disjoint_left.mp hdisj ⟨i0, rfl⟩ ⟨i0, heq.symm⟩
  have hadd : a i0 + b i0 ≠ a i0 := by
    rw [(hb i0 (a i0)).2]
    exact hne.symm
  exact ((hsna i0 (a i0) (b i0)).mpr hadd).1 rfl

/-- Moreover, under the one-way non-absorption implication
$(x \ne a_0 \wedge y \ne a_0 \implies x * y \ne a_0)$ on $(\mathbb{N}, *, 1)$, taking $a = (1)$ and
absorbing $b = (0)$ satisfies $\{1\} \cap \{0\} = \emptyset$, $0 * x = x * 0 = 0$, and
$x \ne 1 \wedge y \ne 1 \implies x * y \ne 1$, yet $f_{1,0}(1) = 0 \ne 1$. -/
theorem erratum_monoid_prop_counterexample :
    let f := tupleReplace (fun _ : Fin 1 ↦ (1 : ℕ)) (fun _ ↦ (0 : ℕ))
    Disjoint (Set.range (fun _ : Fin 1 ↦ (1 : ℕ))) (Set.range (fun _ : Fin 1 ↦ (0 : ℕ))) ∧
      (∀ x : ℕ, 0 * x = 0 ∧ x * 0 = 0) ∧
      (∀ x y : ℕ, (x ≠ 1 ∧ y ≠ 1) → x * y ≠ 1) ∧
      f 1 ≠ 1 := by
  intro f
  refine ⟨?_, fun x ↦ ⟨Nat.zero_mul x, Nat.mul_zero x⟩, fun x y h hm ↦ ?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro x ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
    cases h
  · exact h.1 (Nat.eq_one_of_mul_eq_one_right hm)
  · have hf1 : f 1 = 0 := tupleReplace_apply_eq (fun _ _ _ ↦ rfl) 0
    rw [hf1]
    decide

/-! ### Discrepancy 7: Section 4.2 ideal definition & Example 4.11 second diagram -/

/-- Line 842 defines an ideal $I \subseteq L$ solely by closure under binary joins
($x, y \in I \implies x \vee y \in I$), omitting downward closure: in `Bool`, `{true}` is closed
under joins (`⊔`) yet is not a lower set (`false ≤ true`, `false ∉ {true}`). -/
theorem erratum_ideal_def_not_lowerSet :
    (∀ x y : Bool, x ∈ ({true} : Set Bool) → y ∈ ({true} : Set Bool) →
      x ⊔ y ∈ ({true} : Set Bool)) ∧
      ¬ Order.IsIdeal ({true} : Set Bool) := by
  refine ⟨?_, ?_⟩
  · rintro _ _ rfl rfl
    rfl
  · rintro ⟨hlow, _, _⟩
    have hmem : false ∈ ({true} : Set Bool) := hlow (by decide) rfl
    cases hmem

/-- Example 4.11's second diagram in Subsection 4.2 (lines 868–870) in $MG^{\otimes C}$ ($k = 3$):
the 5-element set $\{K \otimes G \otimes H,\, K \otimes H \otimes G,\, H \otimes K \otimes G,\,
K \otimes G \odot H,\, K \odot H \otimes G\}$ is a lower set (`ex_five_subgraph_is_lower_set`),
yet `K ⊗ G ⊙ H` and `K ⊙ H ⊗ G` have no common upper bound inside this 5-element set, so it is
not an `Order.IsIdeal`. -/
theorem erratum_example42_second_diagram_not_directed :
    let kgh : PermConcat exThreeLayerNetwork :=
      ⟨[{2}, {0}, {1}], by decide, by decide, by decide⟩
    let khg : PermConcat exThreeLayerNetwork :=
      ⟨[{2}, {1}, {0}], by decide, by decide, by decide⟩
    let hkg : PermConcat exThreeLayerNetwork :=
      ⟨[{1}, {2}, {0}], by decide, by decide, by decide⟩
    let k_gh : PermConcat exThreeLayerNetwork :=
      ⟨[{2}, {0, 1}], by decide, by decide, by decide⟩
    let kh_g : PermConcat exThreeLayerNetwork :=
      ⟨[{2, 1}, {0}], by decide, by decide, by decide⟩
    let S : Set (PermConcat exThreeLayerNetwork) := {kgh, khg, hkg, k_gh, kh_g}
    ¬ Order.IsIdeal S := by
  rintro kgh khg hkg k_gh kh_g S ⟨_, _, hdir⟩
  have hk_gh : k_gh ∈ S := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hkh_g : kh_g ∈ S := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  rcases hdir k_gh hk_gh kh_g hkh_g with ⟨u, huS, hu1, hu2⟩
  have hdec1 := blocks_le_iff_decBlockRel3.mp hu1
  have hdec2 := blocks_le_iff_decBlockRel3.mp hu2
  have hmem := mem_perm3Blocks_of_blocks u
  have hall : ∀ l ∈ perm3Blocks,
      (decBlockRel3 [{2}, {0, 1}] l ∧ decBlockRel3 [{2, 1}, {0}] l) →
        l = [({0, 1, 2} : Finset (Fin 3))] := by
    decide
  have htop := hall u.blocks hmem ⟨hdec1, hdec2⟩
  rcases huS with rfl | rfl | rfl | rfl | rfl <;> revert htop <;> decide

/-! ### Discrepancy 8 & 9: Section 5 DRl-partial monoid & partial-minimum order characterization -/

/-- Section 5 (lines 1027–1042) proposes a DRl-partial monoid on $\bigcirc G(k)$ using
partial minimum `padd`, identity $0 = 1_\odot$, and difference `y - x` (`sdiff y x`). Under that
choice at $k = 2$, $x - x = \bot < 1_\odot = 0$ (violating $x - x \ge 0$), and $1_\odot +
(x - 1_\odot) \ge x$ fails because $1_\odot \ge x - 1_\odot$ yields $x - 1_\odot = \bot \not\ge
1_\odot$. -/
theorem erratum_drl_pmin_failure :
    let bot2 : MultilayerConcat exTwoLayerNetwork := MultilayerConcat.botConcat exTwoLayerNetwork
    let top2 : MultilayerConcat exTwoLayerNetwork := MultilayerConcat.topConcat exTwoLayerNetwork
    ¬ (top2 ≤ bot2 \ bot2) ∧
      (MultilayerConcat.padd bot2 (top2 \ bot2) = some bot2 ∧ ¬ (top2 ≤ bot2)) := by
  intro bot2 top2
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := h 0
    have heq : (bot2 \ bot2).ops 0 = LayerOp.tensor := by simp [bot2]
    rw [heq] at h0
    exact LayerOp.not_odot_le_tensor h0
  · apply MultilayerConcat.padd_of_le
    intro i
    fin_cases i
    simp [bot2, top2]
  · intro h
    exact LayerOp.not_odot_le_tensor (h 0)

/-- Line 1070 states that the order on $\bigcirc G(k)$ satisfies `x ≤ y ↔ x + y = y` for partial
minimum `+`. At $k = 2$, `bot2 ≤ top2` holds, whereas `padd bot2 top2 = some bot2 ≠ some top2`. -/
theorem erratum_order_pmin_eq_right :
    let bot2 : MultilayerConcat exTwoLayerNetwork := MultilayerConcat.botConcat exTwoLayerNetwork
    let top2 : MultilayerConcat exTwoLayerNetwork := MultilayerConcat.topConcat exTwoLayerNetwork
    bot2 ≤ top2 ∧ MultilayerConcat.padd bot2 top2 ≠ some top2 := by
  intro bot2 top2
  refine ⟨MultilayerConcat.botConcat_le _, ?_⟩
  rw [MultilayerConcat.padd_of_le (MultilayerConcat.botConcat_le _)]
  intro h
  have h0 := congrArg (fun z : MultilayerConcat exTwoLayerNetwork ↦ z.ops 0) (Option.some.inj h)
  cases h0

end Papers.arxiv_2308_16630
