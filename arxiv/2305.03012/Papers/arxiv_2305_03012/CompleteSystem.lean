module

/- Source paper attribution (adapted work):
   Adapted from: Davi Castro-Silva, "Quasirandom additive sets and Cayley hypergraphs",
   arXiv:2305.03012 (v1), https://arxiv.org/abs/2305.03012. Copyright (c) 2023 Davi Castro-Silva,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied.
-/

public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.Quasirandom
public import Papers.arxiv_2305_03012.CayleyBase

/-!
# Complete Linear Systems, `(d + 1)`-Simple Counting, and Squashed Octahedra Reduction

This module formalizes Section 4 (`equiv.tex`) of Davi Castro-Silva, *Quasirandom additive sets and
Cayley hypergraphs* (`arXiv:2305.03012v1`), proved entirely under standard Lean axioms:

1. **Connected two-edge separation example (`equiv.tex`, Example 1)**:
   `twoEdgeOverlapHypergraph_connected_and_spanning` and `twoEdgeOverlapHypergraph_example`,
   showing that for `1 ≤ d < k`, the two-edge `k`-graph on `2k - d` vertices with overlap `d` is
   spanning, connected, `d`-linear, not `(d - 1)`-linear, and `1`-simple.
2. **Counting `(d + 1)`-simple hypergraphs in Cayley hypergraphs**:
   `abs_homDensity_cayleyHypergraph_sub_pow_le_of_isSimpleOfOrder`, bounding
   `|t(F, Γ^{(k)}_A) - δ^{e(F)}|` by `e(F) ‖A - δ‖_{U^{d+1}}` for `(d + 1)`-simple `k`-graphs `F`.
3. **Complete linear system `Φ_{k, d}`**: `evalCompleteForm`, `completeLinearSystem`,
   `forall_mem_completeLinearSystem_evalLinearForm_mem_iff_evalCompleteForm`,
   `forall_mem_completeLinearSystem_evalLinearForm_mem_iff`, `completeSystemProb`, and
   `completeSystemProb_eq_homDensity_towsnerGraph`.
4. **Squashed octahedra reduction, `M^{(d+1)}_d ≃ Oct^{(d+1)}` isomorphism, and deviation bounds**:
   `towsnerGraphSuccIsoSquashedOctahedron`, `weightedHomDensity_squashedOctahedron_cayleyWeight`,
   `weightedHomDensity_squashedOctahedron_cayleyWeight_eq`,
   `homDensity_squashedOctahedron_cayleyHypergraph`, `deviation_cayleyHypergraph`,
   `deviation_cayleyHypergraph_le_of_homDensity_squashedOctahedron_le`, and
   `isUniformSet_of_deviation_cayleyHypergraph_le`.

## Source correspondence

* `equiv.tex` (`arXiv:2305.03012v1`):
  Example 1 (`equiv.tex:20-23`), complete linear system $\Phi_{k, d}$ (`equiv.tex:46-58`), and
  `\label{thm:Cayley_equiv}` (`equiv.tex:68-153`).
-/

public section

namespace Papers.arxiv_2305_03012

open Finset
open scoped BigOperators

/-! ### Connectedness and Spanning Property of the Two-Edge Overlap Hypergraph -/

section TwoEdgeExample

/-- For `1 ≤ d < k`, every vertex of `Fin (2 * k - d)` lies in an edge of
`TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk` and its induced hypergraph is
connected. -/
theorem twoEdgeOverlapHypergraph_connected_and_spanning {k d : ℕ} (hd : 1 ≤ d) (hdk : d < k) :
    (∀ v : Fin (2 * k - d),
      ∃ e ∈ (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).edges, v ∈ e) ∧
      (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).toHypergraph.IsConnected := by
  let e₁ := TauCeti.UniformHypergraph.twoEdgeFirst k d hdk
  let e₂ := TauCeti.UniformHypergraph.twoEdgeSecond k d hdk
  have he₁ : e₁ ∈ (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).edges := by
    rw [TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph_def]
    exact Finset.mem_insert_self _ _
  have he₂ : e₂ ∈ (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).edges := by
    rw [TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph_def]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨fun v ↦ ?_, ?_⟩
  · by_cases hv : v.1 < k
    · exact ⟨e₁, he₁, TauCeti.UniformHypergraph.mem_twoEdgeFirst_iff.mpr hv⟩
    · exact ⟨e₂, he₂, TauCeti.UniformHypergraph.mem_twoEdgeSecond_iff.mpr (by omega)⟩
  · rw [Hypergraph.isConnected_def]
    let w : Fin (2 * k - d) := ⟨k - d, by omega⟩
    have hw₁ : w ∈ e₁ := TauCeti.UniformHypergraph.mem_twoEdgeFirst_iff.mpr (by dsimp [w]; omega)
    have hw₂ : w ∈ e₂ := TauCeti.UniformHypergraph.mem_twoEdgeSecond_iff.mpr (by dsimp [w]; omega)
    have hreach (u : Fin (2 * k - d)) :
        (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).toHypergraph.VertReachable
          u w := by
      by_cases hu : u.1 < k
      · exact Hypergraph.VertReachable.of_mem_edgeSet
          (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he₁)
          (TauCeti.UniformHypergraph.mem_twoEdgeFirst_iff.mpr hu) hw₁
      · exact Hypergraph.VertReachable.of_mem_edgeSet
          (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he₂)
          (TauCeti.UniformHypergraph.mem_twoEdgeSecond_iff.mpr (by omega)) hw₂
    exact ⟨⟨w, by simp⟩, fun u _ v _ ↦ (hreach u).trans (hreach v).symm⟩

/-- Complete Example 1 from `equiv.tex`: for `1 ≤ d < k`, the connected `k`-graph on `2k - d`
vertices formed by two edges intersecting in `d` vertices is spanning, connected, `d`-linear,
not `(d - 1)`-linear, and `1`-simple. -/
theorem twoEdgeOverlapHypergraph_example {k d : ℕ} (hd : 1 ≤ d) (hdk : d < k) :
    #(TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).edges = 2 ∧
      #(TauCeti.UniformHypergraph.twoEdgeFirst k d hdk ∩
          TauCeti.UniformHypergraph.twoEdgeSecond k d hdk) = d ∧
      (∀ v : Fin (2 * k - d),
        ∃ e ∈ (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).edges, v ∈ e) ∧
      (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).toHypergraph.IsConnected ∧
      (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).IsLinearOfOrder d ∧
      ¬ (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).IsLinearOfOrder (d - 1) ∧
      (TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph k d hdk).IsSimpleOfOrder 1 := by
  obtain ⟨h2, hinter, hlin, hnlin, hsimp⟩ :=
    TauCeti.UniformHypergraph.twoEdgeOverlapHypergraph_spec hd hdk
  obtain ⟨hspan, hconn⟩ := twoEdgeOverlapHypergraph_connected_and_spanning hd hdk
  exact ⟨h2, hinter, hspan, hconn, hlin, hnlin, hsimp⟩

end TwoEdgeExample

/-! ### Counting `(d + 1)`-Simple Hypergraphs in Cayley Hypergraphs -/

section SimpleCounting

private lemma evalOnFinset_cayleyWeight_eq {k : ℕ} {U G : Type*} [AddCommMonoid G]
    (f : G → ℝ) {e : Finset U} (he : #e = k) (ϕ : U → G) :
    Hypergraph.evalOnFinset (cayleyWeight k f) e ϕ = f (∑ u ∈ e, ϕ u) := by
  let α : Fin k ≃ ↥e := (Fintype.equivFinOfCardEq (by simp [he])).symm
  rw [Hypergraph.evalOnFinset_eq_of_equiv (isSymmetricTupleFun_cayleyWeight k f) α ϕ,
    cayleyWeight_def, sumOp_def]
  exact congrArg f ((Fintype.sum_equiv α (fun i ↦ ϕ (α i).1) (fun u : ↥e ↦ ϕ u.1)
    fun _ ↦ rfl).trans (Finset.sum_coe_sort e ϕ))

private lemma evalOnFinset_cayleyHypergraph_indicator {k : ℕ} {U G : Type*} [AddCommMonoid G]
    (A : Set G) {e : Finset U} (he : #e = k) (ϕ : U → G) :
    Hypergraph.evalOnFinset (cayleyHypergraph k A).indicator e ϕ =
      setIndicator A (∑ u ∈ e, ϕ u) := by
  rw [indicator_cayleyHypergraph]; exact evalOnFinset_cayleyWeight_eq (setIndicator A) he ϕ

private lemma abs_expect_cayley_simple_step_le {d k : ℕ} (hd : 1 ≤ d)
    {U G : Type*} [Fintype U] [DecidableEq U] [AddCommGroup G] [Fintype G]
    {F : TauCeti.UniformHypergraph k U} (hF : F.IsSimpleOfOrder (d + 1))
    {S : Finset (Finset U)} {e₀ : Finset U} (he₀ : e₀ ∈ F.edges) (hS : S ⊆ F.edges)
    (he₀S : e₀ ∉ S) (A : Set G) :
    |𝔼 ϕ : U → G, (setIndicator A (∑ u ∈ e₀, ϕ u) - setDensity A) *
        ∏ e ∈ S, setIndicator A (∑ u ∈ e, ϕ u)| ≤
      realGowersNorm (d + 1) (balancedIndicator A) := by
  obtain ⟨f₀, hf₀e₀, hf₀_card, hf₀_uniq⟩ :=
    TauCeti.UniformHypergraph.isSimpleOfOrder_iff.mp hF he₀
  let α₀ : Fin (d + 1) ≃ ↥f₀ := (f₀.equivFin.trans (Fin.castOrderIso hf₀_card).toEquiv).symm
  let Out := ↥(Finset.univ \ f₀) → G
  let glue : (Fin (d + 1) → G) → Out → U → G := fun x y u ↦
    if hu : u ∈ f₀ then x (α₀.symm ⟨u, hu⟩)
    else y ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let eSplit : ((Fin (d + 1) → G) × Out) ≃ (U → G) :=
    { toFun p := glue p.1 p.2
      invFun ϕ := (fun i ↦ ϕ (α₀ i).1, fun w ↦ ϕ w.1)
      left_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext fun i ↦ by simp [glue, (α₀ i).2])
        (funext fun w ↦ by have hw : w.1 ∉ f₀ := (Finset.mem_sdiff.mp w.2).2; simp [glue, hw])
      right_inv ϕ := funext fun u ↦ by by_cases hu : u ∈ f₀ <;> simp [glue, hu] }
  have hsum_e₀ (x : Fin (d + 1) → G) (y : Out) :
      (∑ u ∈ e₀, glue x y u) =
        sumOp (d + 1) x + ∑ u ∈ (e₀ \ f₀).attach,
          y ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u.1, (Finset.mem_sdiff.mp u.2).2⟩⟩ := by
    rw [← Finset.sum_sdiff hf₀e₀, add_comm, sumOp_def]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_coe_sort f₀ (glue x y)]
      exact Fintype.sum_equiv α₀.symm (fun u : ↥f₀ ↦ glue x y u.1) x fun u ↦ by simp [glue, u.2]
    · rw [← Finset.sum_attach (e₀ \ f₀)]
      exact Finset.sum_congr rfl fun u _ ↦ by
        have hu : u.1 ∉ f₀ := (Finset.mem_sdiff.mp u.2).2; simp [glue, hu]
  have hexp :
      (𝔼 ϕ : U → G, (setIndicator A (∑ u ∈ e₀, ϕ u) - setDensity A) *
          ∏ e ∈ S, setIndicator A (∑ u ∈ e, ϕ u)) =
        𝔼 y : Out, 𝔼 x : Fin (d + 1) → G,
          cayleyWeight (d + 1)
            (translateOp (∑ u ∈ (e₀ \ f₀).attach,
              y ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u.1,
                (Finset.mem_sdiff.mp u.2).2⟩⟩) (balancedIndicator A)) x *
            ∏ e ∈ S, setIndicator A (∑ u ∈ e, glue x y u) := by
    rw [← Fintype.expect_equiv eSplit _ _ fun _ ↦ rfl,
      ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    refine Finset.expect_congr rfl fun y _ ↦ Finset.expect_congr rfl fun x _ ↦ ?_
    dsimp only [eSplit, Equiv.coe_fn_mk]
    rw [hsum_e₀ x y, cayleyWeight_def, translateOp_apply, balancedIndicator_apply]
  rw [hexp]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_)
  have hcover (e : ↥S) : ∃ D : {D : Finset (Fin (d + 1)) // D.card = d},
      ∀ (u : ↥e.1) (hu : u.1 ∈ f₀), α₀.symm ⟨u.1, hu⟩ ∈ D.1 := by
    have hne : e.1 ≠ e₀ := fun heq ↦ he₀S (heq ▸ e.2)
    have hssub : f₀ ∩ e.1 ⊂ f₀ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun heq ↦ hf₀_uniq (hS e.2) hne (Finset.inter_eq_left.mp heq)⟩
    have hlt : #(f₀ ∩ e.1) < d + 1 := (Finset.card_lt_card hssub).trans_eq hf₀_card
    let I₀ : Finset (Fin (d + 1)) :=
      (f₀ ∩ e.1).attach.image fun v ↦ α₀.symm ⟨v.1, (Finset.mem_inter.mp v.2).1⟩
    have hI₀ : #I₀ ≤ d := Finset.card_image_le.trans (by rw [Finset.card_attach]; omega)
    obtain ⟨D₀, hID, _, hDc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ I₀) hI₀
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨⟨D₀, hDc⟩, fun u hu ↦ hID (Finset.mem_image.mpr
      ⟨⟨u.1, Finset.mem_inter.mpr ⟨hu, u.2⟩⟩, Finset.mem_attach _ _, rfl⟩)⟩
  choose D_of hD_of using hcover
  let u_y : ∀ D : {D : Finset (Fin (d + 1)) // D.card = d}, (↥D.1 → G) → ℝ := fun D w ↦
    ∏ e ∈ Finset.univ.filter (fun e : ↥S ↦ D_of e = D),
      if heD : D_of e = D then
        setIndicator A (∑ u : ↥e.1,
          if hu : u.1 ∈ f₀ then w ⟨α₀.symm ⟨u.1, hu⟩, heD ▸ hD_of e u hu⟩
          else y ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u.1, hu⟩⟩)
      else 1
  have hu_icc : ∀ D w, u_y D w ∈ Set.Icc 0 1 := fun D w ↦ by
    dsimp only [u_y]
    refine ⟨Finset.prod_nonneg fun _ _ ↦ ?_, Finset.prod_le_one₀ (fun _ _ ↦ ?_) fun _ _ ↦ ?_⟩
    · split_ifs <;> [exact setIndicator_nonneg _ _; norm_num]
    · split_ifs <;> [exact setIndicator_nonneg _ _; norm_num]
    · split_ifs <;> [exact setIndicator_le_one _ _; norm_num]
  have hprod_eq (x : Fin (d + 1) → G) :
      (∏ e ∈ S, setIndicator A (∑ u ∈ e, glue x y u)) =
        ∏ D : {D : Finset (Fin (d + 1)) // D.card = d}, u_y D (fun i ↦ x i.1) := by
    rw [← Finset.prod_coe_sort S]
    have hfib := Finset.prod_fiberwise (s := (Finset.univ : Finset ↥S)) (g := D_of)
      (f := fun e : ↥S ↦ setIndicator A (∑ u ∈ e.1, glue x y u))
    rw [← hfib]
    refine Finset.prod_congr rfl fun D _ ↦ ?_; dsimp only [u_y]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    rw [dite_eq_left (Finset.mem_filter.mp he).2, ← Finset.sum_coe_sort e.1 (glue x y)]
  simp_rw [hprod_eq]
  set c₀ : G := ∑ u ∈ (e₀ \ f₀).attach,
    y ⟨u.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u.1, (Finset.mem_sdiff.mp u.2).2⟩⟩
  have hcut := Hypergraph.abs_expect_mul_prod_Icc_zero_one_le_cutNorm d
    (cayleyWeight (d + 1) (translateOp c₀ (balancedIndicator A))) u_y hu_icc
  have htrans := cutNorm_cayleyWeight_translateOp (Nat.le_add_left 1 d) d c₀ (balancedIndicator A)
  have hoct : Hypergraph.cutNorm d (cayleyWeight (d + 1) (balancedIndicator A)) ≤
      realGowersNorm (d + 1) (balancedIndicator A) := by
    have hc := Hypergraph.cutNorm_pred_le_octNorm (by omega : 2 ≤ d + 1)
      (cayleyWeight (d + 1) (balancedIndicator A))
    simpa [octNorm_cayleyWeight (Nat.le_add_left 1 d)] using hc
  exact hcut.trans (htrans.le.trans hoct)

/-- Counting lemma for `(d + 1)`-simple `k`-uniform hypergraphs in Cayley hypergraphs: for
`1 ≤ d`, any `(d + 1)`-simple `k`-uniform hypergraph `F`, and any `A ⊆ G`,
`|(cayleyHypergraph k A).homDensity F - setDensity A ^ #F.edges| ≤
  #F.edges * realGowersNorm (d + 1) (balancedIndicator A)`. -/
theorem abs_homDensity_cayleyHypergraph_sub_pow_le_of_isSimpleOfOrder {d k : ℕ} (hd : 1 ≤ d)
    {U G : Type*} [Fintype U] [AddCommGroup G] [Fintype G]
    (F : TauCeti.UniformHypergraph k U) (hF : F.IsSimpleOfOrder (d + 1)) (A : Set G) :
    |(cayleyHypergraph k A).homDensity F - setDensity A ^ #F.edges| ≤
      (#F.edges : ℝ) * realGowersNorm (d + 1) (balancedIndicator A) := by
  classical
  have hne : Nonempty G := ⟨0⟩
  let δ := setDensity A
  have hδ0 : 0 ≤ δ := setDensity_nonneg A; have hδ1 : δ ≤ 1 := setDensity_le_one A
  suffices hind : ∀ (S : Finset (Finset U)), S ⊆ F.edges →
      |(𝔼 ϕ : U → G, ∏ e ∈ S, setIndicator A (∑ u ∈ e, ϕ u)) - δ ^ #S| ≤
        (#S : ℝ) * realGowersNorm (d + 1) (balancedIndicator A) by
    rw [Hypergraph.SymUniform.homDensity_def, Hypergraph.weightedHomDensity_eq_expect]
    have hcongr : (𝔼 ϕ : U → G, ∏ e ∈ F.edges,
          Hypergraph.evalOnFinset (cayleyHypergraph k A).indicator e ϕ) =
        𝔼 ϕ : U → G, ∏ e ∈ F.edges, setIndicator A (∑ u ∈ e, ϕ u) :=
      Finset.expect_congr rfl fun ϕ _ ↦ Finset.prod_congr rfl fun e he ↦
        evalOnFinset_cayleyHypergraph_indicator A (F.edge_card e he) ϕ
    rw [hcongr]; exact hind F.edges Finset.Subset.rfl
  intro S; refine Finset.induction_on S ?_ ?_
  · intro _
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Fintype.expect_one, sub_self,
      abs_zero, Nat.cast_zero, zero_mul, le_rfl]
  · intro e₀ S he₀S ih hsub
    have he₀ : e₀ ∈ F.edges := hsub (Finset.mem_insert_self e₀ S)
    have hS : S ⊆ F.edges := (Finset.subset_insert e₀ S).trans hsub
    have hcard_ins : #(insert e₀ S) = #S + 1 := Finset.card_insert_of_notMem he₀S
    have htele :
        (𝔼 ϕ : U → G, ∏ e ∈ insert e₀ S, setIndicator A (∑ u ∈ e, ϕ u)) - δ ^ #(insert e₀ S) =
          (𝔼 ϕ : U → G, (setIndicator A (∑ u ∈ e₀, ϕ u) - δ) *
              ∏ e ∈ S, setIndicator A (∑ u ∈ e, ϕ u)) +
            δ * ((𝔼 ϕ : U → G, ∏ e ∈ S, setIndicator A (∑ u ∈ e, ϕ u)) - δ ^ #S) := by
      symm
      rw [← Fintype.expect_const (ι := U → G) (δ ^ #S), ← Finset.expect_sub_distrib,
        Finset.mul_expect, ← Finset.expect_add_distrib, hcard_ins, pow_succ',
        ← Fintype.expect_const (ι := U → G) (δ * δ ^ #S), ← Finset.expect_sub_distrib]
      exact Finset.expect_congr rfl fun ϕ _ ↦ by rw [Finset.prod_insert he₀S]; ring
    have hhead := abs_expect_cayley_simple_step_le hd hF he₀ hS he₀S A
    have htail : |δ * ((𝔼 ϕ : U → G, ∏ e ∈ S, setIndicator A (∑ u ∈ e, ϕ u)) - δ ^ #S)| ≤
        (#S : ℝ) * realGowersNorm (d + 1) (balancedIndicator A) := by
      rw [abs_mul, abs_of_nonneg hδ0]
      exact (mul_le_mul hδ1 (ih hS) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    rw [htele, hcard_ins, Nat.cast_add, Nat.cast_one]
    exact (abs_add_le _ _).trans ((add_le_add hhead htail).trans_eq (by ring))

end SimpleCounting

/-! ### The Complete Linear System $\Phi_{k, d}$ -/

section CompleteLinearSystem

/-- Evaluation $\phi_\sigma(x) = \sum_{j=0}^{k-1} x_{(j, \sigma|_{\binom{[k] \setminus \{j\}}{d}})}$
of the $\sigma$-indexed linear form in $\Phi_{k, d}$ on $x : \mathcal{I}_{k, d} \to G$. -/
def evalCompleteForm (k d : ℕ) {G : Type*} [AddCommMonoid G]
    (σ : {B : Finset (Fin k) // B.card = d} → Bool)
    (x : TauCeti.UniformHypergraph.towsnerVertex k d → G) : G :=
  ∑ j : Fin k, x ⟨j, fun B ↦ σ ⟨B.1, B.2.1⟩⟩

/-- Definitional unfolding of `evalCompleteForm`. -/
lemma evalCompleteForm_def (k d : ℕ) {G : Type*} [AddCommMonoid G]
    (σ : {B : Finset (Fin k) // B.card = d} → Bool)
    (x : TauCeti.UniformHypergraph.towsnerVertex k d → G) :
    evalCompleteForm k d σ x = ∑ j : Fin k, x ⟨j, fun B ↦ σ ⟨B.1, B.2.1⟩⟩ := by rfl

/-- Evaluation of `evalCompleteForm` via `evalLinearForm` on `towsnerEdge`. -/
@[simp, grind =]
theorem evalCompleteForm_eq_evalLinearForm_towsnerEdge (k d : ℕ)
    {G : Type*} [AddCommMonoid G] (σ : {B : Finset (Fin k) // B.card = d} → Bool)
    (x : TauCeti.UniformHypergraph.towsnerVertex k d → G) :
    evalCompleteForm k d σ x =
      evalLinearForm (TauCeti.UniformHypergraph.towsnerEdge k d σ) x := by
  rw [evalCompleteForm_def, evalLinearForm_def, TauCeti.UniformHypergraph.towsnerEdge_def,
    Finset.sum_map]; rfl

/-- `evalCompleteForm k d σ x` agrees with `sumOp k (Hypergraph.towsnerTuple x σ)`. -/
theorem evalCompleteForm_eq_sumOp_towsnerTuple (k d : ℕ) {G : Type*} [AddCommMonoid G]
    (σ : {B : Finset (Fin k) // B.card = d} → Bool)
    (x : TauCeti.UniformHypergraph.towsnerVertex k d → G) :
    evalCompleteForm k d σ x = sumOp k (Hypergraph.towsnerTuple x σ) := by
  rw [evalCompleteForm_def, sumOp_def, Hypergraph.towsnerTuple_def]

/-- The complete $\{0, 1\}$-linear system $\Phi_{k, d}$ on variable index type
`TauCeti.UniformHypergraph.towsnerVertex k d`, consisting of the $2^{\binom{k}{d}}$ hyperedge
supports of `TauCeti.UniformHypergraph.towsnerGraph k d`. -/
def completeLinearSystem (k d : ℕ) :
    Finset (Finset (TauCeti.UniformHypergraph.towsnerVertex k d)) :=
  (TauCeti.UniformHypergraph.towsnerGraph k d).edges

/-- Definitional unfolding of `completeLinearSystem`. -/
lemma completeLinearSystem_def (k d : ℕ) :
    completeLinearSystem k d = (TauCeti.UniformHypergraph.towsnerGraph k d).edges := by rfl

/-- Membership characterization for `completeLinearSystem`. -/
@[simp, grind =]
theorem mem_completeLinearSystem_iff {k d : ℕ}
    {φ : Finset (TauCeti.UniformHypergraph.towsnerVertex k d)} :
    φ ∈ completeLinearSystem k d ↔
      ∃ σ : {B : Finset (Fin k) // B.card = d} → Bool,
        TauCeti.UniformHypergraph.towsnerEdge k d σ = φ := by
  rw [completeLinearSystem_def, TauCeti.UniformHypergraph.mem_edges_towsnerGraph_iff]

/-- For `d < k`, `completeLinearSystem k d` consists of `2 ^ (k.choose d)` distinct linear forms. -/
theorem card_completeLinearSystem {k d : ℕ} (hdk : d < k) :
    #(completeLinearSystem k d) = 2 ^ (k.choose d) := by
  rw [completeLinearSystem_def]; exact TauCeti.UniformHypergraph.card_edges_towsnerGraph hdk

/-- Characterization of $\Phi_{k, d}(x) \subseteq A$ via `evalCompleteForm`. -/
theorem forall_mem_completeLinearSystem_evalLinearForm_mem_iff_evalCompleteForm {k d : ℕ}
    {G : Type*} [AddCommMonoid G] {A : Set G}
    {x : TauCeti.UniformHypergraph.towsnerVertex k d → G} :
    (∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A) ↔
      ∀ σ : {B : Finset (Fin k) // B.card = d} → Bool, evalCompleteForm k d σ x ∈ A := by
  simp only [mem_completeLinearSystem_iff, forall_exists_index, forall_apply_eq_imp_iff,
    evalCompleteForm_eq_evalLinearForm_towsnerEdge]

/-- Arithmetic-to-hypergraph correspondence for $\Phi_{k, d}$: a tuple
$x \in G^{\mathcal{I}_{k, d}}$ satisfies $\phi(x) \in A$ for all $\phi \in \Phi_{k, d}$ iff every
$\sigma$-tuple `Hypergraph.towsnerTuple x σ` is an edge of $\Gamma^{(k)}_A$. -/
theorem forall_mem_completeLinearSystem_evalLinearForm_mem_iff {k d : ℕ}
    {G : Type*} [AddCommMonoid G] {A : Set G}
    {x : TauCeti.UniformHypergraph.towsnerVertex k d → G} :
    (∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A) ↔
      ∀ σ : {B : Finset (Fin k) // B.card = d} → Bool,
        Hypergraph.towsnerTuple x σ ∈ (cayleyHypergraph k A).edgeSet := by
  rw [forall_mem_completeLinearSystem_evalLinearForm_mem_iff_evalCompleteForm]
  simp only [evalCompleteForm_eq_sumOp_towsnerTuple, mem_cayleyHypergraph_edgeSet]

/-- Uniform probability $\mathbb{P}_{x \in G^{\mathcal{I}_{k, d}}}(\Phi_{k, d}(x) \subseteq A)$
that a uniformly random assignment sends all linear forms in $\Phi_{k, d}$ into $A$. -/
noncomputable def completeSystemProb (k d : ℕ) {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Set G) : ℝ :=
  (Nat.card {x : TauCeti.UniformHypergraph.towsnerVertex k d → G |
      ∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A} : ℝ) /
    (Fintype.card (TauCeti.UniformHypergraph.towsnerVertex k d → G) : ℝ)

/-- Definitional unfolding of `completeSystemProb`. -/
lemma completeSystemProb_def (k d : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) :
    completeSystemProb k d A =
      (Nat.card {x : TauCeti.UniformHypergraph.towsnerVertex k d → G |
          ∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A} : ℝ) /
        (Fintype.card (TauCeti.UniformHypergraph.towsnerVertex k d → G) : ℝ) := by rfl

/-- For `d < k`, the uniform pattern probability `completeSystemProb k d A` equals the homomorphism
density of `towsnerGraph k d` in `cayleyHypergraph k A`. -/
theorem completeSystemProb_eq_homDensity_towsnerGraph {k d : ℕ} (hdk : d < k)
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) :
    completeSystemProb k d A =
      (cayleyHypergraph k A).homDensity (TauCeti.UniformHypergraph.towsnerGraph k d) := by
  classical
  rw [← Hypergraph.towsnerDiag_indicator_eq_homDensity hdk (cayleyHypergraph k A),
    Hypergraph.towsnerDiag_def, Hypergraph.towsnerInner_def, Fintype.expect_eq_sum_div_card,
    completeSystemProb_def]
  congr 1
  let Sfin := Finset.univ.filter fun x : TauCeti.UniformHypergraph.towsnerVertex k d → G ↦
    ∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A
  have hmem (x : TauCeti.UniformHypergraph.towsnerVertex k d → G) :
      x ∈ Sfin ↔ x ∈ {x | ∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A} := by simp [Sfin]
  let _ : Fintype {x : TauCeti.UniformHypergraph.towsnerVertex k d → G |
      ∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A} := Fintype.ofFinset Sfin hmem
  have hprod (x : TauCeti.UniformHypergraph.towsnerVertex k d → G) :
      (∏ σ : {B : Finset (Fin k) // B.card = d} → Bool,
          (cayleyHypergraph k A).indicator (Hypergraph.towsnerTuple x σ)) =
        if ∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A then 1 else 0 := by
    by_cases hx : ∀ φ ∈ completeLinearSystem k d, evalLinearForm φ x ∈ A
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hx hn]
      exact Finset.prod_eq_one fun σ _ ↦ Hypergraph.SymUniform.indicator_of_mem
        (forall_mem_completeLinearSystem_evalLinearForm_mem_iff.mp hx σ)
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hx]
      have hnot := mt forall_mem_completeLinearSystem_evalLinearForm_mem_iff.mpr hx
      push Not at hnot; obtain ⟨σ₀, hσ₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ σ₀)
        (Hypergraph.SymUniform.indicator_of_notMem hσ₀)
  simp_rw [hprod]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_ofFinset Sfin hmem]

end CompleteLinearSystem

/-! ### Squashed Octahedra Reduction, Isomorphism, and Deviation Bounds -/

section SquashedOctahedraAndDeviation

private lemma eq_univ_erase_of_card_eq {d : ℕ} (j : Fin (d + 1))
    (B : {B : Finset (Fin (d + 1)) // B.card = d ∧ j ∉ B.1}) :
    B = ⟨Finset.univ.erase j, by simp [Finset.card_erase_of_mem], Finset.notMem_erase j _⟩ := by
  have hsub : B.1 ⊆ Finset.univ.erase j := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun hxj ↦ B.2.2 (hxj ▸ hx), Finset.mem_univ x⟩
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hsub
    (by simp [Finset.card_erase_of_mem, B.2.1]))

/-- Explicit isomorphism between Towsner's complete `d`-linear `(d + 1)`-graph
`towsnerGraph (d + 1) d` and the `(d + 1)`-uniform octahedron
`squashedOctahedron (d + 1) (d + 1) le_rfl`. -/
def towsnerGraphSuccIsoSquashedOctahedron (d : ℕ) :
    (TauCeti.UniformHypergraph.towsnerGraph (d + 1) d).Iso
      (TauCeti.UniformHypergraph.squashedOctahedron (d + 1) (d + 1) le_rfl) where
  toEquiv :=
    { toFun v := Sum.inl (v.1, v.2 ⟨Finset.univ.erase v.1,
        by simp [Finset.card_erase_of_mem], Finset.notMem_erase v.1 _⟩)
      invFun s := match s with
        | Sum.inl (j, b) => ⟨j, fun _ ↦ b⟩
        | Sum.inr r => False.elim (by have := r.isLt; omega)
      left_inv := fun ⟨j, τ⟩ ↦ by
        exact Sigma.ext rfl
          (heq_of_eq (funext fun B ↦ congrArg τ (eq_univ_erase_of_card_eq j B).symm))
      right_inv s := by
        rcases s with ⟨_, _⟩ | r
        · rfl
        · exact False.elim (by have := r.isLt; omega) }
  mem_edges_iff e _ := by
    let φFun : TauCeti.UniformHypergraph.towsnerVertex (d + 1) d →
        (Fin (d + 1) × Bool) ⊕ Fin ((d + 1) - (d + 1)) :=
      fun v ↦ Sum.inl (v.1, v.2 ⟨Finset.univ.erase v.1,
        by simp [Finset.card_erase_of_mem], Finset.notMem_erase v.1 _⟩)
    have hmap_edge (σ : {B : Finset (Fin (d + 1)) // B.card = d} → Bool) :
        (TauCeti.UniformHypergraph.towsnerEdge (d + 1) d σ).image φFun =
          TauCeti.UniformHypergraph.squashedOctEdge (d + 1) (d + 1)
            (fun j ↦ σ ⟨Finset.univ.erase j, by simp [Finset.card_erase_of_mem]⟩) := by
      ext s
      simp only [TauCeti.UniformHypergraph.towsnerEdge_def, Finset.mem_image, Finset.mem_map,
        Finset.mem_univ, true_and, exists_exists_eq_and,
        TauCeti.UniformHypergraph.mem_squashedOctEdge_iff, φFun]
      refine ⟨fun ⟨j, hj⟩ ↦ Or.inl ⟨j, hj⟩, ?_⟩
      rintro (⟨j, hj⟩ | ⟨r, _⟩)
      · exact ⟨j, hj⟩
      · exact False.elim (by have := r.isLt; omega)
    rw [Finset.map_eq_image, TauCeti.UniformHypergraph.mem_edges_towsnerGraph_iff,
      TauCeti.UniformHypergraph.mem_edges_squashedOctahedron_iff]
    change (∃ σ, TauCeti.UniformHypergraph.towsnerEdge (d + 1) d σ = e) ↔
      ∃ ω, TauCeti.UniformHypergraph.squashedOctEdge (d + 1) (d + 1) ω = e.image φFun
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨fun j ↦ σ ⟨Finset.univ.erase j, by simp [Finset.card_erase_of_mem]⟩,
        (hmap_edge σ).symm⟩
    · rintro ⟨ω, hω⟩
      have hcompl (B : {B : Finset (Fin (d + 1)) // B.card = d}) :
          (Finset.univ \ B.1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ B.1),
          Finset.card_univ, Fintype.card_fin, B.2]; omega
      let σ : {B : Finset (Fin (d + 1)) // B.card = d} → Bool :=
        fun B ↦ ω ((Finset.univ \ B.1).min' (hcompl B))
      have hσ (j : Fin (d + 1)) :
          σ ⟨Finset.univ.erase j, by simp [Finset.card_erase_of_mem]⟩ = ω j := by
        dsimp only [σ]
        have hmem := Finset.min'_mem (Finset.univ \ Finset.univ.erase j)
          (hcompl ⟨Finset.univ.erase j, by simp [Finset.card_erase_of_mem]⟩)
        have hmin_eq :
            (Finset.univ \ Finset.univ.erase j).min'
              (hcompl ⟨Finset.univ.erase j, by simp [Finset.card_erase_of_mem]⟩) = j := by
          by_contra hxj
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_erase.mpr ⟨hxj, Finset.mem_univ _⟩)
        rw [hmin_eq]
      have himg_eq : (TauCeti.UniformHypergraph.towsnerEdge (d + 1) d σ).image φFun =
          e.image φFun := by
        rw [hmap_edge σ, funext hσ, hω]
      have hinj : Function.Injective φFun := by
        intro ⟨j₁, τ₁⟩ ⟨j₂, τ₂⟩ h
        rcases Prod.mk.inj (Sum.inl.inj h) with ⟨rfl, hval⟩
        refine Sigma.ext rfl (heq_of_eq (funext fun B ↦ ?_))
        rw [eq_univ_erase_of_card_eq j₁ B, hval]
      exact ⟨σ, Finset.image_injective hinj himg_eq⟩

private lemma cayleyHypergraph_indicator_sub_edgeDensity {m : ℕ} (hm : 1 ≤ m)
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) :
    (fun x : Fin m → G ↦ (cayleyHypergraph m A).indicator x - (cayleyHypergraph m A).edgeDensity) =
      cayleyWeight m (balancedIndicator A) := by
  ext x
  rw [indicator_cayleyHypergraph, edgeDensity_cayleyHypergraph hm,
    cayleyWeight_def, cayleyWeight_def, balancedIndicator_apply]

/-- For `1 ≤ s ≤ k`, the weighted homomorphism density of `squashedOctahedron k s hsk` in
`cayleyWeight k f` equals `realGowersDiag s f`. -/
theorem weightedHomDensity_squashedOctahedron_cayleyWeight {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    Hypergraph.weightedHomDensity (TauCeti.UniformHypergraph.squashedOctahedron k s hsk)
        (cayleyWeight k f) =
      realGowersDiag s f := by
  have hne : Nonempty G := ⟨0⟩
  rw [Hypergraph.weightedHomDensity_eq_expect, TauCeti.UniformHypergraph.squashedOctahedron_def]
  let U := (Fin s × Bool) ⊕ Fin (k - s)
  let eMap : ((Fin (k - s) → G) × (Fin s → G) × (Fin s → G)) ≃ (U → G) :=
    { toFun p u := match u with
        | Sum.inl (j, b) => if b then p.2.2 j else p.2.1 j
        | Sum.inr r => p.1 r
      invFun ϕ := (fun r ↦ ϕ (Sum.inr r),
        fun j ↦ ϕ (Sum.inl (j, false)), fun j ↦ ϕ (Sum.inl (j, true)))
      left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> rfl
      right_inv ϕ := by funext u; rcases u with ⟨_, _ | _⟩ | _ <;> rfl }
  rw [← Fintype.expect_equiv eMap _ _ fun _ ↦ rfl]
  simp_rw [← Finset.univ_product_univ, Finset.expect_product]
  have hinner (y : Fin (k - s) → G) :
      (𝔼 x₀ : Fin s → G, 𝔼 x₁ : Fin s → G,
          ∏ e ∈ Finset.univ.image (TauCeti.UniformHypergraph.squashedOctEdge k s),
            Hypergraph.evalOnFinset (cayleyWeight k f) e (eMap (y, x₀, x₁))) =
        realGowersDiag s f := by
    rw [← realGowersDiag_translateOp s (sumOp (k - s) y) f,
      ← octDiag_cayleyWeight hs (translateOp (sumOp (k - s) y) f),
      Hypergraph.octDiag_def, Hypergraph.octInner_def]
    refine Finset.expect_congr rfl fun x₀ _ ↦ Finset.expect_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.prod_image fun _ _ _ _ h ↦
      TauCeti.UniformHypergraph.squashedOctEdge_injective k s h]
    refine Finset.prod_congr rfl fun ω _ ↦ ?_
    rw [evalOnFinset_cayleyWeight_eq f
      (TauCeti.UniformHypergraph.card_squashedOctEdge hsk ω) (eMap (y, x₀, x₁)),
      TauCeti.UniformHypergraph.squashedOctEdge_def, Finset.sum_union]
    · have hinj₁ : Function.Injective
          (fun i : Fin s ↦ (Sum.inl (i, ω i) : (Fin s × Bool) ⊕ Fin (k - s))) :=
        fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).1
      rw [Finset.sum_image fun _ _ _ _ h ↦ hinj₁ h,
        Finset.sum_image fun _ _ _ _ h ↦ Sum.inr_injective h,
        cayleyWeight_def, translateOp_apply, sumOp_def, sumOp_def]
      simp only [eMap, Equiv.coe_fn_mk, Hypergraph.octTuple_apply]
    · rw [Finset.disjoint_left]; rintro u hu₁ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨_, _, hr⟩; simp at hr
  simp_rw [hinner]; exact Fintype.expect_const _

/-- Dimension reduction for squashed octahedra in weighted Cayley hypergraphs (`1 ≤ s ≤ k`). -/
theorem weightedHomDensity_squashedOctahedron_cayleyWeight_eq {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    Hypergraph.weightedHomDensity (TauCeti.UniformHypergraph.squashedOctahedron k s hsk)
        (cayleyWeight k f) =
      Hypergraph.weightedHomDensity (TauCeti.UniformHypergraph.squashedOctahedron s s le_rfl)
        (cayleyWeight s f) := by
  rw [weightedHomDensity_squashedOctahedron_cayleyWeight hs hsk f,
    weightedHomDensity_squashedOctahedron_cayleyWeight hs le_rfl f]

/-- Dimension reduction for squashed octahedra in unweighted Cayley hypergraphs (`1 ≤ s ≤ k`). -/
theorem homDensity_squashedOctahedron_cayleyHypergraph {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) :
    (cayleyHypergraph k A).homDensity (TauCeti.UniformHypergraph.squashedOctahedron k s hsk) =
      (cayleyHypergraph s A).homDensity
        (TauCeti.UniformHypergraph.squashedOctahedron s s le_rfl) := by
  rw [Hypergraph.SymUniform.homDensity_def, Hypergraph.SymUniform.homDensity_def,
    indicator_cayleyHypergraph, indicator_cayleyHypergraph]
  exact weightedHomDensity_squashedOctahedron_cayleyWeight_eq hs hsk (setIndicator A)

/-- Exact `s`-deviation formula for Cayley hypergraphs (`1 ≤ s ≤ k`):
`(cayleyHypergraph k A).deviation s hsk = realGowersNorm s (balancedIndicator A) ^ (2 ^ s)`. -/
theorem deviation_cayleyHypergraph {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    {G : Type*} [AddCommGroup G] [Fintype G] (A : Set G) :
    (cayleyHypergraph k A).deviation s hsk =
      realGowersNorm s (balancedIndicator A) ^ (2 ^ s) := by
  rw [Hypergraph.SymUniform.deviation_eq_weightedHomDensity_squashedOctahedron hsk,
    realGowersNorm_pow_two_pow hs, cayleyHypergraph_indicator_sub_edgeDensity (by omega : 1 ≤ k)]
  exact weightedHomDensity_squashedOctahedron_cayleyWeight hs hsk (balancedIndicator A)

/-- Quantitative squashed-octahedron-to-deviation bound for Cayley hypergraphs: for `d + 1 ≤ k`,
if `(cayleyHypergraph k A).homDensity (squashedOctahedron k (d + 1) hk) ≤
  setDensity A ^ (2 ^ (d + 1)) + c`, then
`(cayleyHypergraph k A).deviation (d + 1) hk ≤
  2 ^ (2 ^ (d + 2)) * c ^ (1 / 2 ^ (d + 1))`. -/
theorem deviation_cayleyHypergraph_le_of_homDensity_squashedOctahedron_le {d k : ℕ}
    (hk : d + 1 ≤ k) {G : Type*} [AddCommGroup G] [Fintype G] {A : Set G} {c : ℝ}
    (hA : (cayleyHypergraph k A).homDensity
        (TauCeti.UniformHypergraph.squashedOctahedron k (d + 1) hk) ≤
      setDensity A ^ (2 ^ (d + 1)) + c) :
    (cayleyHypergraph k A).deviation (d + 1) hk ≤
      (2 : ℝ) ^ (2 ^ (d + 2)) * c ^ ((1 : ℝ) / ((2 ^ (d + 1) : ℕ) : ℝ)) := by
  have hne : Nonempty G := ⟨0⟩
  let iso := towsnerGraphSuccIsoSquashedOctahedron d
  have hhom_eq :
      (cayleyHypergraph k A).homDensity
          (TauCeti.UniformHypergraph.squashedOctahedron k (d + 1) hk) =
        (cayleyHypergraph (d + 1) A).homDensity
          (TauCeti.UniformHypergraph.towsnerGraph (d + 1) d) := by
    rw [homDensity_squashedOctahedron_cayleyHypergraph (Nat.le_add_left 1 d) hk A,
      ← iso.mapEquiv_eq, Hypergraph.SymUniform.homDensity_mapEquiv]
  have hchoose : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
  have hH : (cayleyHypergraph (d + 1) A).homDensity
      (TauCeti.UniformHypergraph.towsnerGraph (d + 1) d) ≤
        (cayleyHypergraph (d + 1) A).edgeDensity ^ (2 ^ ((d + 1).choose d)) + c := by
    rwa [edgeDensity_cayleyHypergraph (Nat.le_add_left 1 d) A, hchoose, ← hhom_eq]
  have hsub := Hypergraph.SymUniform.weightedHomDensity_towsnerGraph_sub_le (Nat.lt_succ_self d)
    (cayleyHypergraph (d + 1) A) hH
  have hdev_eq :
      (cayleyHypergraph k A).deviation (d + 1) hk =
        Hypergraph.weightedHomDensity (TauCeti.UniformHypergraph.towsnerGraph (d + 1) d)
          (fun x ↦ (cayleyHypergraph (d + 1) A).indicator x -
            (cayleyHypergraph (d + 1) A).edgeDensity) := by
    rw [Hypergraph.SymUniform.deviation_eq_weightedHomDensity_squashedOctahedron hk,
      cayleyHypergraph_indicator_sub_edgeDensity (by omega : 1 ≤ k),
      weightedHomDensity_squashedOctahedron_cayleyWeight_eq (Nat.le_add_left 1 d) hk,
      ← iso.mapEquiv_eq,
      Hypergraph.weightedHomDensity_mapEquiv iso.toEquiv _
        (isSymmetricTupleFun_cayleyWeight (d + 1) _),
      cayleyHypergraph_indicator_sub_edgeDensity (Nat.le_add_left 1 d)]
  rw [hdev_eq]; simpa only [hchoose] using hsub

/-- Quantitative deviation-to-uniformity bound for Cayley hypergraphs: for `d + 1 ≤ k`, if
`(cayleyHypergraph k A).deviation (d + 1) hk ≤ c`, then `A` is `c ^ (1 / 2 ^ (d + 1))`-uniform of
degree `d`. -/
theorem isUniformSet_of_deviation_cayleyHypergraph_le {d k : ℕ} (hk : d + 1 ≤ k)
    {G : Type*} [AddCommGroup G] [Fintype G] {A : Set G} {c : ℝ}
    (hdev : (cayleyHypergraph k A).deviation (d + 1) hk ≤ c) :
    IsUniformSet d (c ^ ((1 : ℝ) / ((2 ^ (d + 1) : ℕ) : ℝ))) A := by
  rw [isUniformSet_iff]; rw [deviation_cayleyHypergraph (Nat.le_add_left 1 d) hk A] at hdev
  have hu0 : 0 ≤ realGowersNorm (d + 1) (balancedIndicator A) :=
    realGowersNorm_nonneg (Nat.le_add_left 1 d) _
  let a : ℝ := (1 : ℝ) / ((2 ^ (d + 1) : ℕ) : ℝ)
  have hr : (realGowersNorm (d + 1) (balancedIndicator A) ^ (2 ^ (d + 1))) ^ a ≤ c ^ a :=
    Real.rpow_le_rpow (pow_nonneg hu0 _) hdev (by positivity)
  dsimp only [a] at hr
  rwa [one_div, Real.pow_rpow_inv_natCast hu0 (pow_ne_zero (d + 1) two_ne_zero), ← one_div] at hr

end SquashedOctahedraAndDeviation

end Papers.arxiv_2305_03012
