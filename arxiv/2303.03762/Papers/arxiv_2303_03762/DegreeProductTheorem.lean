module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, Shoichi Tsuchiya, "A New
   Strategy for Finding Spanning Trees without Small Degree Stems", arXiv:2303.03762v4,
   https://arxiv.org/abs/2303.03762, DOI: https://doi.org/10.37236/13074. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03762.Defs
public import Papers.arxiv_2303_03762.Thresholds
public import Papers.arxiv_2303_03762.KeyLemmas

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-Product Criterion for `[2, k]`-Spanning Trees (Theorem 4)

Formalization of the degree-product existence theorem for `[2, k]`-spanning trees (`[2, k]`-STs)
and its `k = 2` homeomorphically irreducible spanning tree (HIST) specialization:

1. **Low-degree clique `S` (`degProdLowDegSet`)**: when `δ(G) < c_k √n` and `π₂(G) ≥ p_k n`, the
   subset `S = {u ∈ V | d_G(u) < √(p_k n)}` is a nonempty clique of size `< c_k √n + 1`, and
   each connected component `Q` of `G - S` has `δ(Q) > √(p_k n) - (c_k √n + 1)`.
2. **Component non-adjacency, component count, and dominating core bounds**: Claim 4.0
   (`exists_not_adj_supp_of_mem_degProdLowDegSet`), Claim 4.1
   (`card_connectedComponent_compl_degProdLowDegSet_lt`), and Claim 4.3
   (`le_ncard_neighborSet_of_degProd`).
3. **Disjoint neighbor sets `W_1, ..., W_s`, core tree `H_S`, and gluing**: construction of
   pairwise disjoint neighbor sets `W_i` meeting minimality-witness components `D_i`, augmentation
   by `v_Q` for components missed by `W`, verification of the spanning good-forest threshold on
   every component `Q`, and assembly via
   `exists_isSpanningStemFreeTree_of_coreTree_and_componentForests`.
4. **Main theorem (`exists_isSpanningStemFreeTree_of_degProdConst_mul_le_piTwo`)** and its `k = 2`
   HIST corollary (`exists_isHIST_of_degProdConst_two_mul_le_piTwo`).

## Main declarations

- `Papers.arxiv_2303_03762.degProdLowDegSet`,
  `Papers.arxiv_2303_03762.degProdLowDegSet_def`,
  `Papers.arxiv_2303_03762.mem_degProdLowDegSet_iff`
- `Papers.arxiv_2303_03762.isClique_degProdLowDegSet`,
  `Papers.arxiv_2303_03762.degProdLowDegSet_nonempty_of_minDegree_lt`,
  `Papers.arxiv_2303_03762.ncard_degProdLowDegSet_lt_of_minDegree_lt`,
  `Papers.arxiv_2303_03762.lt_minDegree_induce_supp_of_degProd`
- `Papers.arxiv_2303_03762.exists_not_adj_supp_of_mem_degProdLowDegSet`,
  `Papers.arxiv_2303_03762.card_connectedComponent_compl_degProdLowDegSet_lt`,
  `Papers.arxiv_2303_03762.le_ncard_neighborSet_of_degProd`
- `Papers.arxiv_2303_03762.exists_isSpanningStemFreeTree_of_degProdConst_mul_le_piTwo`,
  `Papers.arxiv_2303_03762.exists_isHIST_of_degProdConst_two_mul_le_piTwo`

## Source correspondence

Corresponds to `arXiv:2303.03762v4` (`Part2_202412.tex`):
- `\label{thm4}` (lines 300–305): `exists_isSpanningStemFreeTree_of_degProdConst_mul_le_piTwo`.
- `\label{sec-pf-thm4}` (lines 1115–1242): `\label{cond-4-1}`
  (`ncard_degProdLowDegSet_lt_of_minDegree_lt`), `\label{cond-4-Q1}`
  (`lt_minDegree_induce_supp_of_degProd`), `\label{cl-4-0}`
  (`exists_not_adj_supp_of_mem_degProdLowDegSet`), `\label{cl-4-1}`
  (`card_connectedComponent_compl_degProdLowDegSet_lt`), `\label{cl-4-3}`
  (`le_ncard_neighborSet_of_degProd`), and the core-to-forest gluing argument (lines 1200–1242).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_03762

open SimpleGraph

/-! ### 1. Low-Degree Clique `S` and Component Setup -/

section SetupAndClaims

variable {V : Type*}

/-- The vertex subset `S = {u ∈ V | d_G(u) < √(p_k |V|)}` used in the proof of Theorem 4. -/
def degProdLowDegSet [Fintype V] (k : ℕ) (G : SimpleGraph V) : Set V :=
  {u : V | ((G.neighborSet u).ncard : ℝ) < Real.sqrt (degProdConst k * (Fintype.card V : ℝ))}

/-- Definitional unfolding of `degProdLowDegSet`. -/
theorem degProdLowDegSet_def [Fintype V] (k : ℕ) (G : SimpleGraph V) :
    degProdLowDegSet k G =
      {u : V | ((G.neighborSet u).ncard : ℝ) <
        Real.sqrt (degProdConst k * (Fintype.card V : ℝ))} := by rfl

/-- Membership characterization for `degProdLowDegSet`. -/
@[simp, grind =]
theorem mem_degProdLowDegSet_iff [Fintype V] {k : ℕ} {G : SimpleGraph V} {u : V} :
    u ∈ degProdLowDegSet k G ↔
      ((G.neighborSet u).ncard : ℝ) < Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) := by
  rfl

private lemma stemFreeConst_lt_sqrt_degProdConst {k : ℕ} (hk : 2 ≤ k) :
    stemFreeConst k < Real.sqrt (degProdConst k) := by
  have hc4 : 4 ≤ stemFreeConst k := four_le_stemFreeConst hk
  have h2c := two_mul_stemFreeConst_lt_sqrt_degProdConst k
  linarith

private lemma stemFreeConst_mul_sqrt_lt_sqrt_degProdConst_mul [Fintype V] [Nonempty V] {k : ℕ}
    (hk : 2 ≤ k) :
    stemFreeConst k * Real.sqrt (Fintype.card V) <
      Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) := by
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Real.sqrt_mul (degProdConst_pos k).le]
  exact mul_lt_mul_of_pos_right (stemFreeConst_lt_sqrt_degProdConst hk) hsqrt_pos

private lemma disjoint_supp_of_ne {W : Type*} {H : SimpleGraph W} {C D : H.ConnectedComponent}
    (hne : C ≠ D) : Disjoint C.supp D.supp :=
  Set.disjoint_left.mpr fun _ hxC hxD ↦ hne
    (((ConnectedComponent.mem_supp_iff C _).mp hxC).symm.trans
      ((ConnectedComponent.mem_supp_iff D _).mp hxD))

private lemma reachable_induce_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : ∀ {a b : W} (ha : a ∈ C.supp) (hb : b ∈ C.supp),
      H.Walk a b → (H.induce C.supp).Reachable ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, .nil => Reachable.rfl
  | a, _, ha, hb, .cons (v := w) hadj q => by
    let hw : w ∈ C.supp := C.mem_supp_of_adj_mem_supp ha hadj
    exact (Adj.reachable (G := H.induce C.supp) (u := ⟨a, ha⟩) (v := ⟨w, hw⟩) hadj).trans
      (reachable_induce_supp C hw hb q)

private lemma connected_induce_supp {W : Type*} {H : SimpleGraph W}
    (C : H.ConnectedComponent) : (H.induce C.supp).Connected := by
  have : Nonempty C.supp := C.nonempty_supp.to_subtype
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact
    (((ConnectedComponent.mem_supp_iff C x.1).mp x.2).trans
      ((ConnectedComponent.mem_supp_iff C y.1).mp y.2).symm)
  exact reachable_induce_supp C x.2 y.2 p

private lemma sum_card_supp_connectedComponent (G : SimpleGraph V) (S : Set V)
    [Fintype ↥(Sᶜ : Set V)] [Fintype (G.induce Sᶜ).ConnectedComponent]
    [∀ Q : (G.induce Sᶜ).ConnectedComponent, Fintype Q.supp] :
    ∑ Q : (G.induce Sᶜ).ConnectedComponent, Fintype.card Q.supp = Fintype.card ↥(Sᶜ : Set V) := by
  let e : (Σ Q : (G.induce Sᶜ).ConnectedComponent, Q.supp) ≃ ↥(Sᶜ : Set V) :=
    { toFun := fun ⟨_, x⟩ ↦ x.1
      invFun := fun x ↦ ⟨(G.induce Sᶜ).connectedComponentMk x,
        ⟨x, ConnectedComponent.connectedComponentMk_mem⟩⟩
      left_inv := fun ⟨Q, ⟨x, hx⟩⟩ ↦ by
        have hQ : (G.induce Sᶜ).connectedComponentMk x = Q :=
          (ConnectedComponent.mem_supp_iff Q x).mp hx
        refine Sigma.ext hQ ?_
        exact (Subtype.heq_iff_coe_eq fun y ↦ by dsimp only; rw [hQ]).mpr rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_sigma, Fintype.card_congr e]

private lemma ncard_neighborSet_supp_le [Finite V] (G : SimpleGraph V) {S : Set V}
    {Q : (G.induce Sᶜ).ConnectedComponent} (v : Q.supp) :
    (G.neighborSet v.1.1).ncard ≤ Q.supp.ncard - 1 + S.ncard := by
  have hsub : G.neighborSet v.1.1 ⊆
      (Subtype.val '' (Q.supp \ ({v.1} : Set ↥(Sᶜ : Set V)))) ∪ S := by
    intro w hw
    by_cases hwS : w ∈ S
    · exact Or.inr hwS
    · have hadj : (G.induce Sᶜ).Adj v.1 ⟨w, hwS⟩ := hw
      have hwQ : (⟨w, hwS⟩ : ↥(Sᶜ : Set V)) ∈ Q.supp := Q.mem_supp_of_adj_mem_supp v.2 hadj
      have hwne : (⟨w, hwS⟩ : ↥(Sᶜ : Set V)) ≠ v.1 := fun h ↦
        G.ne_of_adj hw (congrArg Subtype.val h).symm
      exact Or.inl ⟨⟨w, hwS⟩, ⟨hwQ, hwne⟩, rfl⟩
  have hcard := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_sdiff_singleton_of_mem v.2] at hcard
  exact hcard

private lemma exists_min_card_supp (G : SimpleGraph V) (S : Set V)
    [Nonempty (G.induce Sᶜ).ConnectedComponent]
    [Finite (G.induce Sᶜ).ConnectedComponent]
    [∀ Q : (G.induce Sᶜ).ConnectedComponent, Fintype Q.supp] :
    ∃ Q₁ : (G.induce Sᶜ).ConnectedComponent,
      ∀ Q : (G.induce Sᶜ).ConnectedComponent, Fintype.card Q₁.supp ≤ Fintype.card Q.supp := by
  classical
  let _ : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨Q₁, _, hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (G.induce Sᶜ).ConnectedComponent)
    (fun Q ↦ Fintype.card Q.supp) Finset.univ_nonempty
  exact ⟨Q₁, fun Q ↦ hmin Q (Finset.mem_univ Q)⟩

private lemma mul_card_supp_le_card_sub_ncard [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Finite (G.induce Sᶜ).ConnectedComponent]
    [∀ Q : (G.induce Sᶜ).ConnectedComponent, Fintype Q.supp]
    {Q₁ : (G.induce Sᶜ).ConnectedComponent}
    (hmin : ∀ Q : (G.induce Sᶜ).ConnectedComponent, Fintype.card Q₁.supp ≤ Fintype.card Q.supp) :
    Nat.card (G.induce Sᶜ).ConnectedComponent * Fintype.card Q₁.supp ≤
      Fintype.card V - S.ncard := by
  classical
  let _ : Fintype ↥(Sᶜ : Set V) := Fintype.ofFinite _
  let _ : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
  have hsum := sum_card_supp_connectedComponent G S
  have hle : ∑ _Q : (G.induce Sᶜ).ConnectedComponent, Fintype.card Q₁.supp ≤
      ∑ Q : (G.induce Sᶜ).ConnectedComponent, Fintype.card Q.supp :=
    Finset.sum_le_sum fun Q _ ↦ hmin Q
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hsum,
    ← Nat.card_eq_fintype_card (α := ↥(Sᶜ : Set V)), Nat.card_coe_set_eq, Set.ncard_compl,
    Nat.card_eq_fintype_card] at hle
  rwa [Nat.card_eq_fintype_card]

/-- Under `π₂(G) ≥ p_k n`, `degProdLowDegSet k G` is a clique of `G`. -/
theorem isClique_degProdLowDegSet [Fintype V] {k : ℕ} {G : SimpleGraph V}
    (hpi : ((degProdConst k * (Fintype.card V : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo) :
    G.IsClique (degProdLowDegSet k G) := by
  intro u hu v hv hne
  by_contra hnadj
  have hbound := le_piTwo_iff_ncard.mp hpi u v hne hnadj
  have hu' : ((G.neighborSet u).ncard : ℝ) <
      Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) := mem_degProdLowDegSet_iff.mp hu
  have hv' : ((G.neighborSet v).ncard : ℝ) <
      Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) := mem_degProdLowDegSet_iff.mp hv
  have hmul : ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v).ncard : ℝ) <
      Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) *
        Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) :=
    mul_lt_mul'' hu' hv' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Real.mul_self_sqrt (mul_nonneg (degProdConst_pos k).le (Nat.cast_nonneg _))] at hmul
  linarith

/-- When `2 ≤ k` and `δ(G) < c_k √n`, `degProdLowDegSet k G` is nonempty. -/
theorem degProdLowDegSet_nonempty_of_minDegree_lt [Fintype V] [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    (degProdLowDegSet k G).Nonempty := by
  obtain ⟨u₀, hu₀⟩ := G.exists_minimal_degree_vertex
  refine ⟨u₀, mem_degProdLowDegSet_iff.mpr ?_⟩
  rw [G.ncard_neighborSet, ← hu₀]
  exact hδ.trans (stemFreeConst_mul_sqrt_lt_sqrt_degProdConst_mul hk)

/-- Condition : `|S| < c_k √n + 1` whenever `π₂(G) ≥ p_k n` and
`δ(G) < c_k √n`. -/
theorem ncard_degProdLowDegSet_lt_of_minDegree_lt [Fintype V] [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpi : ((degProdConst k * (Fintype.card V : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    ((degProdLowDegSet k G).ncard : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V) + 1 := by
  obtain ⟨u₀, hu₀⟩ := G.exists_minimal_degree_vertex
  have hu₀_S : u₀ ∈ degProdLowDegSet k G := by
    rw [mem_degProdLowDegSet_iff, G.ncard_neighborSet, ← hu₀]
    exact hδ.trans (stemFreeConst_mul_sqrt_lt_sqrt_degProdConst_mul hk)
  have hclique := isClique_degProdLowDegSet hpi
  have hsub : degProdLowDegSet k G ⊆ insert u₀ (G.neighborSet u₀) := fun v hv ↦ by
    by_cases hvu : v = u₀
    · exact Set.mem_insert_iff.mpr (Or.inl hvu)
    · exact Set.mem_insert_of_mem u₀ (hclique hu₀_S hv (Ne.symm hvu))
  have hle : (degProdLowDegSet k G).ncard ≤ G.minDegree + 1 := by
    have hnc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    rwa [G.ncard_neighborSet, ← hu₀] at hnc
  have hle_r : ((degProdLowDegSet k G).ncard : ℝ) ≤ (G.minDegree : ℝ) + 1 := by exact_mod_cast hle
  linarith

/-- Condition : every connected component `Q` of `G - S` has
`√(p_k n) - (c_k √n + 1) < δ(Q)`. -/
theorem lt_minDegree_induce_supp_of_degProd [Fintype V] [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpi : ((degProdConst k * (Fintype.card V : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    (Q : (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent)
    [Fintype Q.supp] [DecidableRel ((G.induce (degProdLowDegSet k G)ᶜ).induce Q.supp).Adj] :
    Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) -
      (stemFreeConst k * Real.sqrt (Fintype.card V) + 1) <
      (((G.induce (degProdLowDegSet k G)ᶜ).induce Q.supp).minDegree : ℝ) := by
  classical
  let S := degProdLowDegSet k G
  let H := (G.induce Sᶜ).induce Q.supp
  have : Nonempty Q.supp := Q.nonempty_supp.to_subtype
  obtain ⟨v₀, hv₀⟩ := H.exists_minimal_degree_vertex
  have hv₀_notS : v₀.1.1 ∉ S := v₀.1.2
  have hv₀_ge : Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) ≤
      ((G.neighborSet v₀.1.1).ncard : ℝ) := by
    by_contra! hlt
    exact hv₀_notS (mem_degProdLowDegSet_iff.mpr hlt)
  have hinj : Function.Injective (fun x : Q.supp ↦ x.1.1) := fun _ _ h ↦
    Subtype.ext (Subtype.ext h)
  have hsub : G.neighborSet v₀.1.1 ⊆
      S ∪ (fun x : Q.supp ↦ x.1.1) '' H.neighborSet v₀ := fun w hw ↦ by
    by_cases hwS : w ∈ S
    · exact Or.inl hwS
    · have hwQ : (⟨w, hwS⟩ : ↥(Sᶜ : Set V)) ∈ Q.supp := Q.mem_supp_of_adj_mem_supp v₀.2 hw
      exact Or.inr ⟨⟨⟨w, hwS⟩, hwQ⟩, hw, rfl⟩
  have hnc : (G.neighborSet v₀.1.1).ncard ≤ S.ncard + H.minDegree := by
    have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rwa [Set.ncard_image_of_injective _ hinj, H.ncard_neighborSet, ← hv₀] at h1
  have hnc_r : ((G.neighborSet v₀.1.1).ncard : ℝ) ≤ (S.ncard : ℝ) + (H.minDegree : ℝ) := by
    exact_mod_cast hnc
  have hS_lt := ncard_degProdLowDegSet_lt_of_minDegree_lt hk hpi hδ
  linarith

/-- **Claim 4.0**: every `u ∈ S` has a non-neighbor in every component `Q`
of `G - S`. -/
theorem exists_not_adj_supp_of_mem_degProdLowDegSet [Fintype V] {k : ℕ} {G : SimpleGraph V}
    (hpi : ((degProdConst k * (Fintype.card V : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo)
    {u : V} (hu : u ∈ degProdLowDegSet k G)
    (Q : (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent) :
    ∃ v ∈ Q.supp, ¬ G.Adj u v.1 := by
  by_contra! hall
  let S := degProdLowDegSet k G
  have hclique := isClique_degProdLowDegSet hpi
  have hsub_u : (Subtype.val '' Q.supp : Set V) ∪ (S \ {u}) ⊆ G.neighborSet u := by
    rintro w (⟨y, hyQ, rfl⟩ | ⟨hwS, hwu⟩)
    · exact hall y hyQ
    · exact hclique hu hwS (Ne.symm (Set.mem_singleton_iff.not.mp hwu))
  have hdisj : Disjoint (Subtype.val '' Q.supp : Set V) (S \ {u}) :=
    Set.disjoint_left.mpr fun _ ⟨y, _, hyw⟩ ⟨hwS, _⟩ ↦ y.2 (hyw ▸ hwS)
  have hu_pos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩
  have hcard_u : Q.supp.ncard + (S.ncard - 1) ≤ (G.neighborSet u).ncard := by
    have h1 := Set.ncard_le_ncard hsub_u (Set.toFinite _)
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_sdiff_singleton_of_mem hu] at h1
    exact h1
  obtain ⟨v₀, hv₀⟩ := Q.nonempty_supp
  have hcard_v : (G.neighborSet v₀.1).ncard ≤ Q.supp.ncard - 1 + S.ncard :=
    ncard_neighborSet_supp_le G ⟨v₀, hv₀⟩
  have hQ_pos : 1 ≤ Q.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀⟩
  have hv₀_ge : Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) ≤
      ((G.neighborSet v₀.1).ncard : ℝ) := by
    by_contra! hlt
    exact v₀.2 (mem_degProdLowDegSet_iff.mpr hlt)
  have hu_lt : ((G.neighborSet u).ncard : ℝ) < Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) :=
    mem_degProdLowDegSet_iff.mp hu
  have hcu_r : (Q.supp.ncard : ℝ) + ((S.ncard : ℝ) - 1) ≤ ((G.neighborSet u).ncard : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hu_pos]; exact_mod_cast hcard_u
  have hcv_r : ((G.neighborSet v₀.1).ncard : ℝ) ≤ (Q.supp.ncard : ℝ) - 1 + (S.ncard : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub hQ_pos]; exact_mod_cast hcard_v
  linarith

/-- **Claim 4.1**: the number of components of `G - S` satisfies
`|ℚ| < √n / (√p_k - c_k)`, and in particular `√p_k - c_k < √n`. -/
theorem card_connectedComponent_compl_degProdLowDegSet_lt [Fintype V] [Nonempty V] {k : ℕ}
    (hk : 2 ≤ k) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpi : ((degProdConst k * (Fintype.card V : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    (hcomp : Nonempty (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent) :
    (Nat.card (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent : ℝ) <
      Real.sqrt (Fintype.card V) / (Real.sqrt (degProdConst k) - stemFreeConst k) ∧
      Real.sqrt (degProdConst k) - stemFreeConst k < Real.sqrt (Fintype.card V) := by
  classical
  let S := degProdLowDegSet k G
  let G_R := G.induce Sᶜ
  let _ : Fintype G_R.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ Q : G_R.ConnectedComponent, Fintype Q.supp := fun _ ↦ Fintype.ofFinite _
  obtain ⟨Q₁, hQ₁_min⟩ := exists_min_card_supp G S
  have hprod_le : Nat.card G_R.ConnectedComponent * Fintype.card Q₁.supp ≤
      Fintype.card V - S.ncard := mul_card_supp_le_card_sub_ncard G S hQ₁_min
  obtain ⟨u₀, hu₀⟩ := degProdLowDegSet_nonempty_of_minDegree_lt hk hδ
  obtain ⟨v, hvQ₁, hnadj⟩ := exists_not_adj_supp_of_mem_degProdLowDegSet hpi hu₀ Q₁
  have hsub : insert v.1 (insert u₀ (G.neighborSet v.1)) ⊆
      (Subtype.val '' Q₁.supp : Set V) ∪ S := by
    rintro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw'
    · exact Or.inl ⟨v, hvQ₁, rfl⟩
    · rcases Set.mem_insert_iff.mp hw' with rfl | hw''
      · exact Or.inr hu₀
      · by_cases hwS : w ∈ S
        · exact Or.inr hwS
        · exact Or.inl ⟨⟨w, hwS⟩, Q₁.mem_supp_of_adj_mem_supp hvQ₁ hw'', rfl⟩
  have hv_notMem : v.1 ∉ insert u₀ (G.neighborSet v.1) := by
    rintro (hvu | hadj)
    · exact v.2 (hvu ▸ hu₀)
    · exact G.ne_of_adj hadj rfl
  have hu₀_notMem : u₀ ∉ G.neighborSet v.1 := fun hadj ↦ hnadj hadj.symm
  have hdisj : Disjoint (Subtype.val '' Q₁.supp : Set V) S :=
    Set.disjoint_left.mpr fun _ ⟨y, _, hyw⟩ hwS ↦ y.2 (hyw ▸ hwS)
  have hcard_ins : (G.neighborSet v.1).ncard + 2 ≤ Fintype.card Q₁.supp + S.ncard := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem hv_notMem (Set.toFinite _),
      Set.ncard_insert_of_notMem hu₀_notMem (Set.toFinite _),
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Subtype.val_injective,
      ← Nat.card_coe_set_eq Q₁.supp, Nat.card_eq_fintype_card] at h1
    omega
  have hv_ge : Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) ≤
      ((G.neighborSet v.1).ncard : ℝ) := by
    by_contra! hlt
    exact v.2 (mem_degProdLowDegSet_iff.mpr hlt)
  have hsum_ge : Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) + 2 ≤
      (Fintype.card Q₁.supp : ℝ) + (S.ncard : ℝ) := by
    have hcast : ((G.neighborSet v.1).ncard : ℝ) + 2 ≤
        (Fintype.card Q₁.supp : ℝ) + (S.ncard : ℝ) := by exact_mod_cast hcard_ins
    linarith
  have hdiff_pos : 0 < Real.sqrt (degProdConst k) - stemFreeConst k :=
    sub_pos.mpr (stemFreeConst_lt_sqrt_degProdConst hk)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hn_pos
  have hS_pos : 1 ≤ S.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₀, hu₀⟩
  have hS_le : S.ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ S)
  have hQ_pos : (0 : ℝ) < (Nat.card G_R.ConnectedComponent : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hprod_lt : (Nat.card G_R.ConnectedComponent : ℝ) * (Fintype.card Q₁.supp : ℝ) <
      (Fintype.card V : ℝ) := by
    have h1 : (Nat.card G_R.ConnectedComponent : ℝ) * (Fintype.card Q₁.supp : ℝ) ≤
        (Fintype.card V : ℝ) - (S.ncard : ℝ) := by
      rw [← Nat.cast_sub hS_le]; exact_mod_cast hprod_le
    have h2 : (1 : ℝ) ≤ (S.ncard : ℝ) := Nat.one_le_cast.mpr hS_pos
    linarith
  have hcl : (Nat.card G_R.ConnectedComponent : ℝ) <
      Real.sqrt (Fintype.card V) / (Real.sqrt (degProdConst k) - stemFreeConst k) := by
    by_contra! hge
    rw [div_le_iff₀ hdiff_pos] at hge
    have hmul_lt : (Nat.card G_R.ConnectedComponent : ℝ) * (Fintype.card Q₁.supp : ℝ) <
        (Nat.card G_R.ConnectedComponent : ℝ) *
          ((Real.sqrt (degProdConst k) - stemFreeConst k) * Real.sqrt (Fintype.card V)) := by
      calc (Nat.card G_R.ConnectedComponent : ℝ) * (Fintype.card Q₁.supp : ℝ)
          < (Fintype.card V : ℝ) := hprod_lt
        _ = Real.sqrt (Fintype.card V) * Real.sqrt (Fintype.card V) :=
            (Real.mul_self_sqrt hn_pos.le).symm
        _ ≤ ((Nat.card G_R.ConnectedComponent : ℝ) *
              (Real.sqrt (degProdConst k) - stemFreeConst k)) * Real.sqrt (Fintype.card V) :=
            mul_le_mul_of_nonneg_right hge hsqrt_pos.le
        _ = (Nat.card G_R.ConnectedComponent : ℝ) *
              ((Real.sqrt (degProdConst k) - stemFreeConst k) * Real.sqrt (Fintype.card V)) := by
            ring
    have hQ1_lt : (Fintype.card Q₁.supp : ℝ) <
        (Real.sqrt (degProdConst k) - stemFreeConst k) * Real.sqrt (Fintype.card V) :=
      lt_of_mul_lt_mul_left hmul_lt hQ_pos.le
    have hS_lt := ncard_degProdLowDegSet_lt_of_minDegree_lt hk hpi hδ
    have hsqrt_eq : Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) =
        Real.sqrt (degProdConst k) * Real.sqrt (Fintype.card V) :=
      Real.sqrt_mul (degProdConst_pos k).le _
    linarith
  refine ⟨hcl, ?_⟩
  have hQ_ge1 : (1 : ℝ) ≤ (Nat.card G_R.ConnectedComponent : ℝ) :=
    Nat.one_le_cast.mpr Nat.card_pos
  have hlt1 : (1 : ℝ) < Real.sqrt (Fintype.card V) /
      (Real.sqrt (degProdConst k) - stemFreeConst k) := lt_of_le_of_lt hQ_ge1 hcl
  exact (one_lt_div hdiff_pos).mp hlt1

/-- **Claim 4.3**: for every `1 ≤ s ≤ |ℚ|` and `u ∈ S`, `s * k + 1 ≤ d_G(u)`. -/
theorem le_ncard_neighborSet_of_degProd [Fintype V] [Nonempty V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpi : ((degProdConst k * (Fintype.card V : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    (hcomp : Nonempty (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent)
    {s : ℕ} (hs1 : 1 ≤ s)
    (hsQ : s ≤ Nat.card (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent)
    {u : V} (hu : u ∈ degProdLowDegSet k G) :
    s * k + 1 ≤ (G.neighborSet u).ncard := by
  classical
  by_contra! hlt
  have hle_sk : (G.neighborSet u).ncard ≤ s * k := Nat.le_of_lt_succ hlt
  let S := degProdLowDegSet k G
  let G_R := G.induce Sᶜ
  let _ : Fintype G_R.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ Q : G_R.ConnectedComponent, Fintype Q.supp := fun _ ↦ Fintype.ofFinite _
  obtain ⟨Q₁, hQ₁_min⟩ := exists_min_card_supp G S
  obtain ⟨v, hvQ₁, hnadj⟩ := exists_not_adj_supp_of_mem_degProdLowDegSet hpi hu Q₁
  have hcard_v : (G.neighborSet v.1).ncard ≤ Q₁.supp.ncard - 1 + S.ncard :=
    ncard_neighborSet_supp_le G ⟨v, hvQ₁⟩
  have hQ1_pos : 1 ≤ Q₁.supp.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hvQ₁⟩
  have hlt_v : (G.neighborSet v.1).ncard < Fintype.card Q₁.supp + S.ncard := by
    have hcard_eq : Q₁.supp.ncard = Fintype.card Q₁.supp := by
      rw [← Nat.card_coe_set_eq Q₁.supp, Nat.card_eq_fintype_card]
    omega
  have hprod_le := mul_card_supp_le_card_sub_ncard G S hQ₁_min
  have hS_le : S.ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ S)
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card V) := Real.sqrt_pos.mpr hn_pos
  have hS_pos : (0 : ℝ) < (S.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩)
  have hS_lt := ncard_degProdLowDegSet_lt_of_minDegree_lt hk hpi hδ
  have ⟨hQ_lt, hrc_lt⟩ := card_connectedComponent_compl_degProdLowDegSet_lt hk hpi hδ hcomp
  have hs_Q_r : (s : ℝ) ≤ (Nat.card G_R.ConnectedComponent : ℝ) := by exact_mod_cast hsQ
  have hprod_s : (s : ℝ) * (Fintype.card Q₁.supp : ℝ) ≤ (Fintype.card V : ℝ) - (S.ncard : ℝ) := by
    have h1 : (s : ℝ) * (Fintype.card Q₁.supp : ℝ) ≤
        (Nat.card G_R.ConnectedComponent : ℝ) * (Fintype.card Q₁.supp : ℝ) :=
      mul_le_mul_of_nonneg_right hs_Q_r (Nat.cast_nonneg _)
    have h2 : (Nat.card G_R.ConnectedComponent : ℝ) * (Fintype.card Q₁.supp : ℝ) ≤
        (Fintype.card V : ℝ) - (S.ncard : ℝ) := by
      rw [← Nat.cast_sub hS_le]; exact_mod_cast hprod_le
    exact h1.trans h2
  have hsv_lt : (s : ℝ) * ((G.neighborSet v.1).ncard : ℝ) <
      (Fintype.card V : ℝ) + ((s : ℝ) - 1) * (S.ncard : ℝ) := by
    have hlt_vr : ((G.neighborSet v.1).ncard : ℝ) <
        (Fintype.card Q₁.supp : ℝ) + (S.ncard : ℝ) := by exact_mod_cast hlt_v
    have hmul := mul_lt_mul_of_pos_left hlt_vr hs_pos
    linarith
  have huv_ne : u ≠ v.1 := fun h ↦ v.2 (h ▸ hu)
  have hpi_uv : degProdConst k * (Fintype.card V : ℝ) ≤
      ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v.1).ncard : ℝ) := by
    simpa using le_piTwo_iff_ncard.mp hpi u v.1 huv_ne hnadj
  have hle_sk_r : ((G.neighborSet u).ncard : ℝ) ≤ (s : ℝ) * (k : ℝ) := by exact_mod_cast hle_sk
  have hprod_lt : degProdConst k * (Fintype.card V : ℝ) <
      (k : ℝ) * ((Fintype.card V : ℝ) + ((s : ℝ) - 1) * (S.ncard : ℝ)) := by
    have h1 : ((G.neighborSet u).ncard : ℝ) * ((G.neighborSet v.1).ncard : ℝ) ≤
        (k : ℝ) * ((s : ℝ) * ((G.neighborSet v.1).ncard : ℝ)) := by
      have hv_nn : (0 : ℝ) ≤ ((G.neighborSet v.1).ncard : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hle_sk_r hv_nn
      linarith
    have h2 : (k : ℝ) * ((s : ℝ) * ((G.neighborSet v.1).ncard : ℝ)) <
        (k : ℝ) * ((Fintype.card V : ℝ) + ((s : ℝ) - 1) * (S.ncard : ℝ)) :=
      mul_lt_mul_of_pos_left hsv_lt hk_pos
    linarith
  let r := Real.sqrt (degProdConst k)
  let c := stemFreeConst k
  let x := Real.sqrt (Fintype.card V)
  have hrc_pos : 0 < r - c := sub_pos.mpr (stemFreeConst_lt_sqrt_degProdConst hk)
  have hs_rc_lt : (s : ℝ) * (r - c) < x :=
    (lt_div_iff₀ hrc_pos).mp (lt_of_le_of_lt hs_Q_r hQ_lt)
  have hx_sq : x * x = (Fintype.card V : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hM1 : 0 < c * (r - c) - 1 := stemFreeConst_mul_sub_sub_one_pos hk
  have hM2 : (k : ℝ) * r < degProdConst k * (r - c) :=
    (div_lt_iff₀ hrc_pos).mp (div_lt_degProdConst k)
  have hs1_rc : ((s : ℝ) - 1) * (r - c) < x - (r - c) := by linarith
  have hterm_lt : ((s : ℝ) - 1) * (r - c) * (S.ncard : ℝ) < (x - (r - c)) * (c * x + 1) := by
    have hcx_nn : 0 ≤ x - (r - c) := sub_nonneg.mpr hrc_lt.le
    have h1 : ((s : ℝ) - 1) * (r - c) * (S.ncard : ℝ) < (x - (r - c)) * (S.ncard : ℝ) :=
      mul_lt_mul_of_pos_right hs1_rc hS_pos
    have h2 : (x - (r - c)) * (S.ncard : ℝ) ≤ (x - (r - c)) * (c * x + 1) :=
      mul_le_mul_of_nonneg_left hS_lt.le hcx_nn
    exact h1.trans_le h2
  have hlin_lt : (r - c) * ((Fintype.card V : ℝ) + ((s : ℝ) - 1) * (S.ncard : ℝ)) <
      r * (Fintype.card V : ℝ) := by
    have hid : (r - c) * (x * x) + (x - (r - c)) * (c * x + 1) =
        r * (x * x) - (c * (r - c) - 1) * x - (r - c) := by ring
    have hpos_drop : 0 < (c * (r - c) - 1) * x := mul_pos hM1 hsqrt_pos
    nlinarith
  have hfinal1 : (r - c) * (degProdConst k * (Fintype.card V : ℝ)) <
      (k : ℝ) * (r * (Fintype.card V : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_left hprod_lt hrc_pos
    have h2 := mul_lt_mul_of_pos_left hlin_lt hk_pos
    linarith
  have hfinal2 : (k : ℝ) * (r * (Fintype.card V : ℝ)) <
      (r - c) * (degProdConst k * (Fintype.card V : ℝ)) := by
    have := mul_lt_mul_of_pos_right hM2 hn_pos
    linarith
  linarith

end SetupAndClaims

/-! ### 2. Disjoint Neighbor-Set Construction and Core-to-Forest Gluing -/

section MainTheorem

private lemma exists_adj_of_walk_to_set {V : Type*} {G : SimpleGraph V} {S : Set V}
    (Q : (G.induce Sᶜ).ConnectedComponent) :
    ∀ {a b : V} (ha : a ∉ S), (⟨a, ha⟩ : ↥(Sᶜ : Set V)) ∈ Q.supp →
      b ∈ S → G.Walk a b → ∃ u ∈ S, ∃ v ∈ Q.supp, G.Adj u v.1
  | _, _, ha, _, hb, .nil => absurd hb ha
  | a, _, ha, haQ, hb, .cons (v := c) hadj q => by
    by_cases hc : c ∈ S
    · exact ⟨c, hc, ⟨a, ha⟩, haQ, hadj.symm⟩
    · exact exists_adj_of_walk_to_set Q hc
        (Q.mem_supp_of_adj_mem_supp haQ hadj) hb q

private lemma dominates_degProdLowDegSet {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
    (hk : 2 ≤ k) {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V))
    (Q : (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent) :
    ∃ u ∈ degProdLowDegSet k G, ∃ v ∈ Q.supp, G.Adj u v.1 := by
  obtain ⟨u₀, hu₀⟩ := degProdLowDegSet_nonempty_of_minDegree_lt hk hδ
  obtain ⟨v₀, hv₀⟩ := Q.nonempty_supp
  obtain ⟨p⟩ := hconn v₀.1 u₀
  exact exists_adj_of_walk_to_set Q v₀.2 hv₀ hu₀ p

private lemma exists_min_dominatingSubset {V : Type*} [Fintype V] [Nonempty V] {k : ℕ}
    (hk : 2 ≤ k) {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hδ : (G.minDegree : ℝ) < stemFreeConst k * Real.sqrt (Fintype.card V)) :
    ∃ S_tilde : Finset V,
      (S_tilde : Set V) ⊆ degProdLowDegSet k G ∧
      (∀ Q : (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent,
        ∃ u ∈ S_tilde, ∃ v ∈ Q.supp, G.Adj u v.1) ∧
      ∀ S' : Finset V, (S' : Set V) ⊆ degProdLowDegSet k G →
        (∀ Q : (G.induce (degProdLowDegSet k G)ᶜ).ConnectedComponent,
          ∃ u ∈ S', ∃ v ∈ Q.supp, G.Adj u v.1) →
        S_tilde.card ≤ S'.card := by
  classical
  let S := degProdLowDegSet k G
  let _ : Fintype S := Fintype.ofFinite _
  let fam : Finset (Finset V) := Finset.univ.filter fun S' : Finset V ↦
    (S' : Set V) ⊆ S ∧
      ∀ Q : (G.induce Sᶜ).ConnectedComponent, ∃ u ∈ S', ∃ v ∈ Q.supp, G.Adj u v.1
  have hS_mem : S.toFinset ∈ fam := by
    simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and, Set.coe_toFinset]
    refine ⟨Set.Subset.rfl, fun Q ↦ ?_⟩
    obtain ⟨u, hu, v, hv, hadj⟩ := dominates_degProdLowDegSet hk hconn hδ Q
    exact ⟨u, (Set.mem_toFinset).mpr hu, v, hv, hadj⟩
  obtain ⟨S_tilde, hmem, hmin⟩ := Finset.exists_min_image fam Finset.card ⟨S.toFinset, hS_mem⟩
  rw [Finset.mem_filter] at hmem
  refine ⟨S_tilde, hmem.2.1, hmem.2.2, fun S' hsub hdom ↦ hmin S' ?_⟩
  simp only [fam, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hsub, hdom⟩

private lemma exists_disjoint_neighborSets_seq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s k : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    {u : Fin s → V} (S_tilde W_seed : Finset V)
    (hS_card : S_tilde.card = s) (hW_card : W_seed.card = s)
    (hu_mem : ∀ i : Fin s, u i ∈ S_tilde)
    (hdeg : ∀ i : Fin s, s * k + 1 ≤ (G.neighborFinset (u i)).card)
    (target : Fin s → ℕ) (htarg_ge : ∀ i : Fin s, 1 ≤ target i)
    (htarg_sum : ∑ i : Fin s, target i = s * k - s + 2) :
    ∀ m ≤ s, ∃ extra : ℕ → Finset V,
      (∀ j < m, ∀ hj : j < s,
        extra j ⊆ G.neighborFinset (u ⟨j, hj⟩) ∧
        Disjoint (extra j) S_tilde ∧
        Disjoint (extra j) W_seed ∧
        (extra j).card = target ⟨j, hj⟩ - 1) ∧
      (∀ j₁ < m, ∀ j₂ < m, j₁ ≠ j₂ → Disjoint (extra j₁) (extra j₂)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨fun _ ↦ ∅, fun j hj ↦ absurd hj (Nat.not_lt_zero j),
      fun j₁ hj₁ ↦ absurd hj₁ (Nat.not_lt_zero j₁)⟩
  | succ m ih =>
    intro hm1
    obtain ⟨extra, hex_prop, hex_disj⟩ := ih (Nat.le_of_succ_le hm1)
    let i_m : Fin s := ⟨m, hm1⟩
    let B : Finset V := S_tilde ∪ W_seed ∪ Finset.biUnion (Finset.range m) extra
    let A : Finset V := G.neighborFinset (u i_m) \ B
    have h2s : 2 * s ≤ s * k := by rw [Nat.mul_comm s k]; exact Nat.mul_le_mul_right s hk
    have hsum_le : (∑ j ∈ Finset.range m, (extra j).card) + (target i_m - 1) ≤
        s * k - 2 * s + 2 := by
      let f : Fin s → ℕ := fun i ↦ target i - 1
      have hsum_fin : ∑ i : Fin s, f i = s * k - 2 * s + 2 := by
        have h1 : (∑ i : Fin s, (f i + 1)) = ∑ i : Fin s, target i :=
          Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (htarg_ge i)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
          htarg_sum] at h1
        omega
      let S_m : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ i.val < m
      let S_m1 : Finset (Fin s) := Finset.univ.filter fun i : Fin s ↦ i.val < m + 1
      have hsum_Sm : ∑ j ∈ Finset.range m, (extra j).card = ∑ i ∈ S_m, f i := by
        refine Finset.sum_bij (fun j hj ↦ ⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj)
          (Nat.le_of_succ_le hm1)⟩) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by
            exact congrArg Fin.val h) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
        · simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Finset.mem_range.mp hj
        · simp only [S_m, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨i.val, Finset.mem_range.mpr hi, rfl⟩
        · exact (hex_prop j (Finset.mem_range.mp hj)
            (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_succ_le hm1))).2.2.2
      have hSm1 : insert i_m S_m = S_m1 := by
        ext i; simp only [Finset.mem_insert, S_m, S_m1, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.ext_iff, i_m]
        omega
      have hi_notMem : i_m ∉ S_m := by
        simp [S_m, i_m]
      have hsum_Sm1 : (∑ i ∈ S_m, f i) + f i_m = ∑ i ∈ S_m1, f i := by
        rw [← hSm1, Finset.sum_insert hi_notMem, Nat.add_comm]
      have hle_univ : ∑ i ∈ S_m1, f i ≤ ∑ i : Fin s, f i :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ S_m1)
      have hfi : f i_m = target i_m - 1 := rfl
      rw [hsum_Sm, ← hfi]; omega
    have hB_inter : G.neighborFinset (u i_m) ∩ B ⊆
        S_tilde.erase (u i_m) ∪ W_seed ∪ Finset.biUnion (Finset.range m) extra := by
      intro x hx
      obtain ⟨hx_nbr, hxB⟩ := Finset.mem_inter.mp hx
      rcases Finset.mem_union.mp hxB with hxSW | hxU
      · rcases Finset.mem_union.mp hxSW with hxS | hxW
        · have hx_ne : x ≠ u i_m := fun h ↦ G.notMem_neighborFinset_self (u i_m) (h ▸ hx_nbr)
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hx_ne, hxS⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxW)
      · exact Finset.mem_union_right _ hxU
    have hinter_card : (G.neighborFinset (u i_m) ∩ B).card ≤
        (s - 1) + s + ∑ j ∈ Finset.range m, (extra j).card := by
      have h1 : (G.neighborFinset (u i_m) ∩ B).card ≤
          (S_tilde.erase (u i_m) ∪ W_seed ∪ Finset.biUnion (Finset.range m) extra).card :=
        Finset.card_le_card hB_inter
      have h2 : (S_tilde.erase (u i_m) ∪ W_seed ∪ Finset.biUnion (Finset.range m) extra).card ≤
          (S_tilde.erase (u i_m)).card + W_seed.card +
            (Finset.biUnion (Finset.range m) extra).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have h3 : (Finset.biUnion (Finset.range m) extra).card ≤
          ∑ j ∈ Finset.range m, (extra j).card := Finset.card_biUnion_le
      rw [Finset.card_erase_of_mem (hu_mem i_m), hS_card, hW_card] at h2
      omega
    have hA_ge : target i_m - 1 ≤ A.card := by
      have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset (u i_m)) B
      have hdeg_m := hdeg i_m
      change A.card + (G.neighborFinset (u i_m) ∩ B).card = (G.neighborFinset (u i_m)).card at hpart
      omega
    obtain ⟨E_m, hEm_sub, hEm_card⟩ := Finset.exists_subset_card_eq hA_ge
    refine ⟨fun j ↦ if j = m then E_m else extra j, fun j hj1 hjs ↦ ?_, fun j₁ hj₁ j₂ hj₂ hne ↦ ?_⟩
    · by_cases hjm : j = m
      · have him_eq : (⟨j, hjs⟩ : Fin s) = i_m := Fin.ext hjm
        have hu_eq : u ⟨j, hjs⟩ = u i_m := congrArg u him_eq
        have ht_eq : target ⟨j, hjs⟩ = target i_m := congrArg target him_eq
        have hfun : (if j = m then E_m else extra j) = E_m :=
          ite_eq_left_iff.mpr fun h ↦ absurd hjm h
        dsimp only
        rw [hfun, hu_eq, ht_eq]
        refine ⟨hEm_sub.trans Finset.sdiff_subset, ?_, ?_, hEm_card⟩
        · exact Finset.disjoint_left.mpr fun x hxE hxS ↦
            (Finset.mem_sdiff.mp (hEm_sub hxE)).2
              (Finset.mem_union_left _ (Finset.mem_union_left _ hxS))
        · exact Finset.disjoint_left.mpr fun x hxE hxW ↦
            (Finset.mem_sdiff.mp (hEm_sub hxE)).2
              (Finset.mem_union_left _ (Finset.mem_union_right _ hxW))
      · have hj_lt : j < m := by omega
        simp only [hjm, ↓reduceIte]
        exact hex_prop j hj_lt hjs
    · by_cases hj1m : j₁ = m <;> by_cases hj2m : j₂ = m
      · exact absurd (hj1m.trans hj2m.symm) hne
      · have hj2_lt : j₂ < m := by omega
        rw [hj1m]; simp only [↓reduceIte, hj2m]
        exact Finset.disjoint_left.mpr fun x hxE hx2 ↦
          (Finset.mem_sdiff.mp (hEm_sub hxE)).2
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_range.mpr hj2_lt, hx2⟩))
      · have hj1_lt : j₁ < m := by omega
        rw [hj2m]; simp only [↓reduceIte, hj1m]
        exact Finset.disjoint_right.mpr fun x hxE hx1 ↦
          (Finset.mem_sdiff.mp (hEm_sub hxE)).2
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_range.mpr hj1_lt, hx1⟩))
      · simp only [hj1m, hj2m, ↓reduceIte]
        exact hex_disj j₁ (by omega) j₂ (by omega) hne

private lemma sum_target_eq {s k : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (target : Fin s → ℕ)
    (htarg : ∀ i : Fin s, target i =
      if s = 1 then k + 1 else if i.val = 0 ∨ i.val = s - 1 then k else k - 1) :
    ∑ i : Fin s, target i = s * k - s + 2 := by
  by_cases hs1 : s = 1
  · subst hs1
    have h0 : (∑ i : Fin 1, target i) = target (0 : Fin 1) :=
      Finset.sum_eq_single (0 : Fin 1)
        (fun i _ hi ↦ absurd (Fin.ext (by omega)) hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [h0, htarg]
    simp; omega
  · have hs2 : 2 ≤ s := by omega
    have hsplit : ∀ i : Fin s, target i =
        (k - 1) + (if i.val = 0 then 1 else 0) + (if i.val = s - 1 then 1 else 0) := by
      intro i
      rw [htarg i]
      simp only [hs1, ↓reduceIte]
      split_ifs with h0 h1 <;> omega
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hsplit i
    rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      smul_eq_mul]
    have h0_sum : (∑ i : Fin s, if i.val = 0 then 1 else 0) = 1 := by
      have heq : (∑ i : Fin s, if i.val = 0 then 1 else 0) =
          ∑ i : Fin s, if i = ⟨0, by omega⟩ then 1 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Fin.ext_iff]
      rw [heq, Finset.sum_ite_eq']
      simp
    have h1_sum : (∑ i : Fin s, if i.val = s - 1 then 1 else 0) = 1 := by
      have heq : (∑ i : Fin s, if i.val = s - 1 then 1 else 0) =
          ∑ i : Fin s, if i = ⟨s - 1, by omega⟩ then 1 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Fin.ext_iff]
      rw [heq, Finset.sum_ite_eq']
      simp
    rw [h0_sum, h1_sum]
    have hk_le : s ≤ s * k := Nat.le_mul_of_pos_right s (by omega)
    have hmul : s * (k - 1) = s * k - s := Nat.mul_sub_one s k
    omega

/-- **Theorem 4 (Degree-Product Criterion for `[2, k]`-Spanning Trees)**: let `k ≥ 2` and let
`G` be a finite connected graph of order `n ≥ k + 2` satisfying `π₂(G) ≥ p_k n`. Then `G` admits
a `[2, k]`-spanning tree. -/
theorem exists_isSpanningStemFreeTree_of_degProdConst_mul_le_piTwo
    {V : Type*} [Fintype V] {k : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hpi : ((degProdConst k * (Fintype.card V : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo) :
    ∃ T : SimpleGraph V, G.IsSpanningStemFreeTree k T := by
  classical
  have : Nonempty V := hconn.nonempty
  by_cases hdeg : stemFreeConst k * Real.sqrt (Fintype.card V) ≤ (G.minDegree : ℝ)
  · exact exists_isSpanningStemFreeTree_of_stemFreeConst_mul_sqrt_le_minDegree hk G hconn hdeg
  push Not at hdeg
  let S := degProdLowDegSet k G
  have hS_ne : S.Nonempty := degProdLowDegSet_nonempty_of_minDegree_lt hk hdeg
  have hclique : G.IsClique S := isClique_degProdLowDegSet hpi
  by_cases hSc : IsEmpty ↥(Sᶜ : Set V)
  · have hG_top : G = ⊤ := by
      ext x y
      simp only [top_adj]
      refine ⟨G.ne_of_adj, fun hne ↦ ?_⟩
      have hxS : x ∈ S := by_contra fun hx ↦ hSc.false ⟨x, hx⟩
      have hyS : y ∈ S := by_contra fun hy ↦ hSc.false ⟨y, hy⟩
      exact hclique hxS hyS hne
    exact hG_top ▸ exists_isSpanningStemFreeTree_top hn
  rw [not_isEmpty_iff] at hSc
  let G_R := G.induce Sᶜ
  have hcomp : Nonempty G_R.ConnectedComponent := ⟨G_R.connectedComponentMk hSc.some⟩
  let _ : Fintype G_R.ConnectedComponent := Fintype.ofFinite _
  let _ : ∀ Q : G_R.ConnectedComponent, Fintype Q.supp := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ Q : G_R.ConnectedComponent, DecidableRel (G_R.induce Q.supp).Adj :=
    fun _ ↦ inferInstance
  obtain ⟨S_tilde, hSt_sub, hSt_dom, hSt_min⟩ := exists_min_dominatingSubset hk hconn hdeg
  let s := S_tilde.card
  have hs1 : 1 ≤ s := by
    obtain ⟨Q₀⟩ := hcomp
    obtain ⟨u₀, hu₀, _⟩ := hSt_dom Q₀
    exact Finset.card_pos.mpr ⟨u₀, hu₀⟩
  have hmin_wit : ∀ x ∈ S_tilde, ∃ D_x : G_R.ConnectedComponent,
      (∃ v ∈ D_x.supp, G.Adj x v.1) ∧
      ∀ u ∈ S_tilde, ∀ v ∈ D_x.supp, G.Adj u v.1 → u = x := by
    intro x hx
    have hlt_card : ¬ S_tilde.card ≤ (S_tilde.erase x).card := by
      rw [Finset.card_erase_of_mem hx]; omega
    have hnot_dom : ¬ ∀ Q : G_R.ConnectedComponent,
        ∃ u ∈ S_tilde.erase x, ∃ v ∈ Q.supp, G.Adj u v.1 := fun hdom ↦
      hlt_card (hSt_min (S_tilde.erase x)
        ((Finset.coe_subset.mpr (Finset.erase_subset x S_tilde)).trans hSt_sub) hdom)
    push Not at hnot_dom
    obtain ⟨D_x, hD_x⟩ := hnot_dom
    obtain ⟨u, hu, v, hv, hadj⟩ := hSt_dom D_x
    have hux : u = x := by_contra fun hne ↦ hD_x u (Finset.mem_erase.mpr ⟨hne, hu⟩) v hv hadj
    refine ⟨D_x, ⟨v, hv, hux ▸ hadj⟩, fun u' hu' v' hv' hadj' ↦ ?_⟩
    by_contra hne
    exact hD_x u' (Finset.mem_erase.mpr ⟨hne, hu'⟩) v' hv' hadj'
  let eS : Fin s ≃ S_tilde := (Finset.equivFin S_tilde).symm
  let u : Fin s → V := fun i ↦ (eS i).1
  have hu_inj : Function.Injective u := fun i j h ↦ eS.injective (Subtype.ext h)
  have hu_mem : ∀ i : Fin s, u i ∈ S_tilde := fun i ↦ (eS i).2
  have hu_S : ∀ i : Fin s, u i ∈ S := fun i ↦ hSt_sub (hu_mem i)
  let D : Fin s → G_R.ConnectedComponent := fun i ↦ (hmin_wit (u i) (hu_mem i)).choose
  have hD_adj : ∀ i : Fin s, ∃ v ∈ (D i).supp, G.Adj (u i) v.1 := fun i ↦
    (hmin_wit (u i) (hu_mem i)).choose_spec.1
  have hD_uniq : ∀ i j : Fin s, ∀ v ∈ (D i).supp, G.Adj (u j) v.1 → j = i := fun i j v hv hadj ↦
    hu_inj ((hmin_wit (u i) (hu_mem i)).choose_spec.2 (u j) (hu_mem j) v hv hadj)
  have hD_inj : Function.Injective D := fun i j hij ↦ by
    obtain ⟨v, hv, hadj⟩ := hD_adj i
    exact hD_uniq j i v (hij ▸ hv) hadj
  have hsQ : s ≤ Nat.card G_R.ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_fin s]
    exact Fintype.card_le_of_injective D hD_inj
  let w_pt : ∀ i : Fin s, (D i).supp := fun i ↦ ⟨(hD_adj i).choose, (hD_adj i).choose_spec.1⟩
  let w : Fin s → V := fun i ↦ (w_pt i).1.1
  have hw_supp : ∀ i : Fin s, (w_pt i).1 ∈ (D i).supp := fun i ↦ (hD_adj i).choose_spec.1
  have hw_adj : ∀ i : Fin s, G.Adj (u i) (w i) := fun i ↦ (hD_adj i).choose_spec.2
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    by_contra hne
    have hdisj := disjoint_supp_of_ne (hD_inj.ne hne)
    exact hdisj.le_bot ⟨hw_supp i, (Subtype.ext hij : (w_pt i).1 = (w_pt j).1) ▸ hw_supp j⟩
  let W_seed : Finset V := Finset.univ.image w
  have hW_seed_card : W_seed.card = s := by
    rw [Finset.card_image_of_injective _ hw_inj, Finset.card_fin]
  let target : Fin s → ℕ := fun i ↦
    if s = 1 then k + 1 else if i.val = 0 ∨ i.val = s - 1 then k else k - 1
  have htarg_ge : ∀ i : Fin s, 1 ≤ target i := fun i ↦ by
    dsimp [target]; split_ifs <;> omega
  have htarg_sum : ∑ i : Fin s, target i = s * k - s + 2 := sum_target_eq hk hs1 target fun _ ↦ rfl
  have hdeg_u : ∀ i : Fin s, s * k + 1 ≤ (G.neighborFinset (u i)).card := fun i ↦ by
    rw [G.card_neighborFinset_eq_degree, ← G.ncard_neighborSet]
    exact le_ncard_neighborSet_of_degProd hk hpi hdeg hcomp hs1 hsQ (hu_S i)
  obtain ⟨extra, hex_prop, hex_disj⟩ := exists_disjoint_neighborSets_seq hk hs1 S_tilde W_seed
    rfl hW_seed_card hu_mem hdeg_u target htarg_ge htarg_sum s le_rfl
  let W_fin : Fin s → Finset V := fun i ↦ insert (w i) (extra i.val)
  have hW_sub_nbr : ∀ i : Fin s, W_fin i ⊆ G.neighborFinset (u i) := fun i x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx_ex
    · exact (G.mem_neighborFinset _ _).mpr (hw_adj i)
    · exact (hex_prop i.val i.isLt i.isLt).1 hx_ex
  have hW_disj_St : ∀ i : Fin s, Disjoint (W_fin i) S_tilde := fun i ↦ by
    rw [Finset.disjoint_insert_left]
    refine ⟨fun hwS ↦ (w_pt i).1.2 (hSt_sub hwS), (hex_prop i.val i.isLt i.isLt).2.1⟩
  have hW_card : ∀ i : Fin s, (W_fin i).card = target i := fun i ↦ by
    have hnot : w i ∉ extra i.val := fun hw ↦
      Finset.disjoint_left.mp (hex_prop i.val i.isLt i.isLt).2.2.1 hw
        (Finset.mem_image_of_mem w (Finset.mem_univ i))
    rw [Finset.card_insert_of_notMem hnot, (hex_prop i.val i.isLt i.isLt).2.2.2]
    exact Nat.sub_add_cancel (htarg_ge i)
  have hW_disj : ∀ i j : Fin s, i ≠ j → Disjoint (W_fin i) (W_fin j) := fun i j hne ↦ by
    simp only [W_fin, Finset.disjoint_insert_left, Finset.disjoint_insert_right,
      Finset.mem_insert, not_or]
    refine ⟨⟨hw_inj.ne hne.symm, fun hw ↦
        Finset.disjoint_left.mp (hex_prop i.val i.isLt i.isLt).2.2.1 hw
          (Finset.mem_image_of_mem w (Finset.mem_univ j))⟩,
      fun hw ↦ Finset.disjoint_left.mp (hex_prop j.val j.isLt j.isLt).2.2.1 hw
        (Finset.mem_image_of_mem w (Finset.mem_univ i)),
      hex_disj i.val i.isLt j.val j.isLt (fun h ↦ hne (Fin.ext h))⟩
  let W_set : Finset V := Finset.univ.biUnion W_fin
  let W : Set V := (W_set : Set V)
  have hW_tot_card : W.ncard = s * k - s + 2 := by
    rw [Set.ncard_coe_finset]
    change (Finset.univ.biUnion W_fin).card = _
    rw [Finset.card_biUnion (fun i _ j _ hne ↦ hW_disj i j hne)]
    rw [Finset.sum_congr rfl fun i _ ↦ hW_card i, htarg_sum]
  have hWD_nonempty : ∀ i : Fin s, (Subtype.val '' (D i).supp ∩ W).Nonempty := fun i ↦
    ⟨w i, ⟨(w_pt i).1, hw_supp i, rfl⟩, Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_insert_self _ _⟩)⟩
  let Q₁_set : Set G_R.ConnectedComponent := {Q | Q.supp ∩ (Subtype.val ⁻¹' W) = ∅}
  have hQ₁_adj : ∀ Q : Q₁_set, ∃ u_q : S_tilde, ∃ v_q : Q.1.supp, G.Adj u_q.1 v_q.1.1 := by
    intro Q
    obtain ⟨u_q, hu_q, v_q, hv_q, hadj⟩ := hSt_dom Q.1
    exact ⟨⟨u_q, hu_q⟩, ⟨v_q, hv_q⟩, hadj⟩
  let u_Q : Q₁_set → S_tilde := fun Q ↦ (hQ₁_adj Q).choose
  let v_Q : ∀ Q : Q₁_set, Q.1.supp := fun Q ↦ (hQ₁_adj Q).choose_spec.choose
  have hvQ_adj : ∀ Q : Q₁_set, G.Adj (u_Q Q).1 (v_Q Q).1.1 := fun Q ↦
    (hQ₁_adj Q).choose_spec.choose_spec
  let W' : Set V := W ∪ Set.range fun Q : Q₁_set ↦ (v_Q Q).1.1
  let U : Set V := W' ∩ Sᶜ
  have hUS : U ⊆ Sᶜ := Set.inter_subset_right
  have hW'_sub_Q : ∀ Q : G_R.ConnectedComponent,
      1 ≤ {z : Q.supp | z.1.1 ∈ U}.ncard ∧
      {z : Q.supp | z.1.1 ∈ U}.ncard ≤ s * k - 2 * s + 3 := by
    intro Q
    have hU_eq : {z : Q.supp | z.1.1 ∈ U} = {z : Q.supp | z.1.1 ∈ W'} := by
      ext z; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, z.1.2⟩⟩
    rw [hU_eq]
    have h2s : 2 * s ≤ s * k := by rw [Nat.mul_comm s k]; exact Nat.mul_le_mul_right s hk
    by_cases hQ1 : Q ∈ Q₁_set
    · have heq : {z : Q.supp | z.1.1 ∈ W'} = {v_Q ⟨Q, hQ1⟩} := by
        ext z; simp only [Set.mem_ofPred, Set.mem_singleton_iff, W', Set.mem_union, Set.mem_range]
        refine ⟨fun hz ↦ ?_, fun hz ↦ Or.inr ⟨⟨Q, hQ1⟩, by rw [hz]⟩⟩
        rcases hz with hzW | ⟨Q', hQ'⟩
        · exact absurd ⟨z.2, hzW⟩ ((Set.eq_empty_iff_forall_notMem.mp hQ1) z.1)
        · have hQQ' : Q'.1 = Q := by
            by_contra hne
            exact (disjoint_supp_of_ne hne).le_bot
              ⟨(v_Q Q').2, (Subtype.ext hQ' : (v_Q Q').1 = z.1) ▸ z.2⟩
          have hQsub : Q' = ⟨Q, hQ1⟩ := Subtype.ext hQQ'
          subst hQsub
          exact Subtype.ext (Subtype.ext hQ'.symm)
      rw [heq, Set.ncard_singleton]
      omega
    · have hinter_ne : (Q.supp ∩ (Subtype.val ⁻¹' W)).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hQ1
      have heq : Subtype.val '' (Subtype.val '' {z : Q.supp | z.1.1 ∈ W'} : Set ↥(Sᶜ : Set V)) =
          Subtype.val '' Q.supp ∩ W := by
        ext x; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_inter_iff, W', Set.mem_union,
          Set.mem_range]
        refine ⟨fun ⟨y, ⟨z, hzW', hzy⟩, hyx⟩ ↦
            ⟨⟨z.1, z.2, (congrArg Subtype.val hzy).trans hyx⟩, ?_⟩,
          fun ⟨⟨y, hyQ, hyx⟩, hxW⟩ ↦ ⟨y, ⟨⟨y, hyQ⟩, Or.inl (hyx.symm ▸ hxW), rfl⟩, hyx⟩⟩
        rcases hzW' with hzW | ⟨Q', hQ'⟩
        · exact ((congrArg Subtype.val hzy).trans hyx) ▸ hzW
        · have hQQ' : Q = Q'.1 := by
            by_contra hne
            exact (disjoint_supp_of_ne hne).le_bot
              ⟨z.2, (Subtype.ext hQ'.symm : z.1 = (v_Q Q').1) ▸ (v_Q Q').2⟩
          exact absurd (hQQ' ▸ Q'.2) hQ1
      have hcard_eq : {z : Q.supp | z.1.1 ∈ W'}.ncard = (Subtype.val '' Q.supp ∩ W).ncard := by
        rw [← heq, Set.ncard_image_of_injective _ Subtype.val_injective,
          Set.ncard_image_of_injective _ Subtype.val_injective]
      rw [hcard_eq]
      have hpos : 1 ≤ (Subtype.val '' Q.supp ∩ W).ncard := by
        obtain ⟨y, hyQ, hyW⟩ := hinter_ne
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨y.1, ⟨y, hyQ, rfl⟩, hyW⟩
      refine ⟨hpos, ?_⟩
      by_cases hQ_D : ∃ i : Fin s, D i = Q
      · obtain ⟨i₀, rfl⟩ := hQ_D
        have hsub_Wi0 : Subtype.val '' (D i₀).supp ∩ W ⊆ (W_fin i₀ : Set V) := by
          rintro x ⟨⟨y, hyD, rfl⟩, hxW⟩
          simp only [W, W_set, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ,
            Set.mem_iUnion, exists_true_left] at hxW
          obtain ⟨j, hjW⟩ := hxW
          have hadj : G.Adj (u j) y.1 := (G.mem_neighborFinset _ _).mp (hW_sub_nbr j hjW)
          have hji : j = i₀ := hD_uniq i₀ j y hyD hadj
          exact hji ▸ hjW
        have hle_Wi0 : (Subtype.val '' (D i₀).supp ∩ W).ncard ≤ k + 1 := by
          have h1 := Set.ncard_le_ncard hsub_Wi0 (Set.toFinite _)
          rw [Set.ncard_coe_finset, hW_card i₀] at h1
          have ht_le : target i₀ ≤ k + 1 := by dsimp [target]; split_ifs <;> omega
          exact h1.trans ht_le
        have hbound : k + 1 ≤ s * k - 2 * s + 3 := by
          have hquad : (s - 1 : ℤ) * (k - 2 : ℤ) ≥ 0 :=
            mul_nonneg (by omega) (by omega)
          zify [h2s]; nlinarith
        exact hle_Wi0.trans hbound
      · have hnotD : ∀ i : Fin s, Q ≠ D i := fun i h ↦ hQ_D ⟨i, h.symm⟩
        let pieces : Fin s → Finset V := fun i ↦ (Subtype.val '' (D i).supp ∩ W).toFinset
        have hpieces_nc : ∀ i : Fin s, (pieces i).card = (Subtype.val '' (D i).supp ∩ W).ncard :=
          fun i ↦ by rw [← Set.ncard_coe_finset]; simp [pieces]
        have hsum_pieces : s ≤ ∑ i : Fin s, (pieces i).card := by
          have h1 : ∀ i : Fin s, 1 ≤ (pieces i).card := fun i ↦ by
            rw [hpieces_nc]
            exact (Set.ncard_pos (Set.toFinite _)).mpr (hWD_nonempty i)
          calc s = ∑ _i : Fin s, 1 := by simp
            _ ≤ ∑ i : Fin s, (pieces i).card := Finset.sum_le_sum fun i _ ↦ h1 i
        have hdisj_pieces : ∀ i ∈ (Finset.univ : Finset (Fin s)),
            ∀ j ∈ (Finset.univ : Finset (Fin s)), i ≠ j → Disjoint (pieces i) (pieces j) := by
          intro i _ j _ hij
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [pieces, Set.mem_toFinset, Set.mem_inter_iff, Set.mem_image] at hx₁ hx₂
          obtain ⟨⟨y₁, hy₁, rfl⟩, _⟩ := hx₁
          obtain ⟨⟨y₂, hy₂, hy21⟩, _⟩ := hx₂
          exact (disjoint_supp_of_ne (hD_inj.ne hij)).le_bot
            ⟨hy₁, (Subtype.ext hy21.symm : y₁ = y₂) ▸ hy₂⟩
        have hdisj_Q : Disjoint (Subtype.val '' Q.supp ∩ W)
            ((Finset.univ.biUnion pieces : Finset V) : Set V) := by
          rw [Set.disjoint_left]
          rintro x ⟨⟨y, hyQ, rfl⟩, _⟩ hxU
          simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.mem_iUnion,
            exists_true_left, pieces, Set.mem_toFinset, Set.mem_inter_iff, Set.mem_image] at hxU
          obtain ⟨i, ⟨y', hy'D, hy'y⟩, _⟩ := hxU
          exact (disjoint_supp_of_ne (hnotD i)).le_bot
            ⟨hyQ, (Subtype.ext hy'y.symm : y = y') ▸ hy'D⟩
        have hunion_sub : (Subtype.val '' Q.supp ∩ W) ∪
            ((Finset.univ.biUnion pieces : Finset V) : Set V) ⊆ W := by
          rintro x (⟨_, hxW⟩ | hxU)
          · exact hxW
          · simp only [Finset.coe_biUnion, Finset.mem_coe, Finset.mem_univ, Set.mem_iUnion,
              exists_true_left, pieces, Set.mem_toFinset, Set.mem_inter_iff] at hxU
            obtain ⟨i, _, hxW⟩ := hxU
            exact hxW
        have hnc_U : ((Finset.univ.biUnion pieces : Finset V) : Set V).ncard =
            ∑ i : Fin s, (pieces i).card := by
          rw [Set.ncard_coe_finset, Finset.card_biUnion hdisj_pieces]
        have hle_W := (Set.ncard_le_ncard hunion_sub (Set.toFinite _))
        rw [Set.ncard_union_eq hdisj_Q (Set.toFinite _) (Set.toFinite _), hnc_U,
          hW_tot_card] at hle_W
        omega
  have hQ_forest : ∀ Q : G_R.ConnectedComponent,
      ∃ F_Q : SimpleGraph Q.supp, F_Q ≤ G_R.induce Q.supp ∧
        ∀ C : F_Q.ConnectedComponent,
          (C.supp ∩ {z : Q.supp | z.1.1 ∈ U}).ncard = 1 ∧
          IsGoodTree k {x : C.supp | x.1.1.1 ∈ U} (F_Q.induce C.supp) := by
    intro Q
    let U_Q : Set Q.supp := {z : Q.supp | z.1.1 ∈ U}
    have hUQ_ne : U_Q.Nonempty := (Set.ncard_pos (Set.toFinite _)).mp (hW'_sub_Q Q).1
    have hUQ_le : (U_Q.ncard : ℝ) ≤ (s : ℝ) * ((k : ℝ) - 2) + 3 := by
      have h2s : 2 * s ≤ s * k := by rw [Nat.mul_comm s k]; exact Nat.mul_le_mul_right s hk
      have hcast : ((s * k - 2 * s + 3 : ℕ) : ℝ) = (s : ℝ) * ((k : ℝ) - 2) + 3 := by
        rw [Nat.cast_add, Nat.cast_sub h2s]; push_cast; ring
      rw [← hcast]
      exact_mod_cast (hW'_sub_Q Q).2
    have hmd_Q := lt_minDegree_induce_supp_of_degProd hk hpi hdeg Q
    have hcard_Q_le : Fintype.card Q.supp ≤ Fintype.card V :=
      Fintype.card_le_of_injective (fun z : Q.supp ↦ z.1.1) fun _ _ h ↦
        Subtype.ext (Subtype.ext h)
    have hsqrt_Q : Real.sqrt (Fintype.card Q.supp) ≤ Real.sqrt (Fintype.card V) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hcard_Q_le)
    let r := Real.sqrt (degProdConst k)
    let c := stemFreeConst k
    let x := Real.sqrt (Fintype.card V)
    have hrc_pos : 0 < r - c := sub_pos.mpr (stemFreeConst_lt_sqrt_degProdConst hk)
    have ⟨hQ_lt, hrc_lt⟩ := card_connectedComponent_compl_degProdLowDegSet_lt hk hpi hdeg hcomp
    have hs_Q_r : (s : ℝ) ≤ (Nat.card G_R.ConnectedComponent : ℝ) := by exact_mod_cast hsQ
    have hs_rc_lt : (s : ℝ) * (r - c) < x :=
      (lt_div_iff₀ hrc_pos).mp (lt_of_le_of_lt hs_Q_r hQ_lt)
    have hM3 : (r - 2 * c) * (r - c) = ((k : ℝ) + 1) ^ 2 := by
      rw [sqrt_degProdConst_sub_mul_sub k]; ring
    have hk2 : (0 : ℝ) ≤ (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep1 : ((k : ℝ) - 2) * ((s : ℝ) * (r - c)) + 3 * (r - c) <
        ((k : ℝ) - 2) * x + 3 * x := by
      have h1 := mul_le_mul_of_nonneg_left hs_rc_lt.le hk2
      linarith
    have hstep2 : ((k : ℝ) + 1) * ((s : ℝ) * ((k : ℝ) - 2) + 3) * (r - c) <
        ((r - 2 * c) * x) * (r - c) := by
      calc ((k : ℝ) + 1) * ((s : ℝ) * ((k : ℝ) - 2) + 3) * (r - c)
          = ((k : ℝ) + 1) * (((k : ℝ) - 2) * ((s : ℝ) * (r - c)) + 3 * (r - c)) := by ring
        _ < ((k : ℝ) + 1) * (((k : ℝ) - 2) * x + 3 * x) :=
            mul_lt_mul_of_pos_left hstep1 hk1_pos
        _ = ((k : ℝ) + 1) ^ 2 * x := by ring
        _ = ((r - 2 * c) * (r - c)) * x := by rw [hM3]
        _ = ((r - 2 * c) * x) * (r - c) := by ring
    have hstep3 : ((k : ℝ) + 1) * ((s : ℝ) * ((k : ℝ) - 2) + 3) < (r - 2 * c) * x :=
      lt_of_mul_lt_mul_right hstep2 hrc_pos.le
    have hsqrt_eq : Real.sqrt (degProdConst k * (Fintype.card V : ℝ)) = r * x :=
      Real.sqrt_mul (degProdConst_pos k).le _
    have hdeg_Q : stemFreeConst k * Real.sqrt (Fintype.card Q.supp) +
        ((k : ℝ) + 1) * (U_Q.ncard : ℝ) - 1 ≤ ((G_R.induce Q.supp).minDegree : ℝ) := by
      have h1 : stemFreeConst k * Real.sqrt (Fintype.card Q.supp) ≤ c * x :=
        mul_le_mul_of_nonneg_left hsqrt_Q (stemFreeConst_nonneg k)
      have h2 : ((k : ℝ) + 1) * (U_Q.ncard : ℝ) ≤ ((k : ℝ) + 1) * ((s : ℝ) * ((k : ℝ) - 2) + 3) :=
        mul_le_mul_of_nonneg_left hUQ_le hk1_pos.le
      rw [hsqrt_eq] at hmd_Q
      linarith
    obtain ⟨F_Q, hFQ_le, _, _, hFQ_comp⟩ :=
      exists_spanningGoodForest hk (connected_induce_supp Q) hUQ_ne hdeg_Q
    exact ⟨F_Q, hFQ_le, hFQ_comp⟩
  let F_Q : ∀ Q : G_R.ConnectedComponent, SimpleGraph Q.supp := fun Q ↦ (hQ_forest Q).choose
  have hFQ_le : ∀ Q, F_Q Q ≤ G_R.induce Q.supp := fun Q ↦ (hQ_forest Q).choose_spec.1
  have hFQ_comp : ∀ Q (C : (F_Q Q).ConnectedComponent),
      (C.supp ∩ {z : Q.supp | z.1.1 ∈ U}).ncard = 1 ∧
        IsGoodTree k {x : C.supp | x.1.1.1 ∈ U} ((F_Q Q).induce C.supp) :=
    fun Q ↦ (hQ_forest Q).choose_spec.2
  let uS : Fin s → S := fun i ↦ ⟨u i, hu_S i⟩
  have huS_inj : Function.Injective uS := fun i j h ↦ hu_inj (congrArg (Subtype.val : S → V) h)
  let r₀ : S := uS ⟨0, hs1⟩
  let p_S : S → S := fun x ↦
    if hx : ∃ i : Fin s, uS i = x then
      let i := hx.choose
      if hi : i.val = 0 then r₀ else uS ⟨i.val - 1, by omega⟩
    else if hw : ∃ i : Fin s, x.1 ∈ W_fin i then
      uS hw.choose
    else
      r₀
  let ρ_S : S → ℕ := fun x ↦
    if hx : ∃ i : Fin s, uS i = x then hx.choose.val else s
  have hρ_uS : ∀ i : Fin s, ρ_S (uS i) = i.val := fun i ↦ by
    have hx : ∃ j : Fin s, uS j = uS i := ⟨i, rfl⟩
    simp only [ρ_S, hx, ↓reduceDIte]
    exact congrArg Fin.val (huS_inj hx.choose_spec)
  have hρ_not_uS : ∀ x : S, (¬ ∃ i : Fin s, uS i = x) → ρ_S x = s := fun x hx ↦ by
    simp only [ρ_S, hx, ↓reduceDIte]
  have hp_uS_root : p_S r₀ = r₀ := by
    have hx : ∃ i : Fin s, uS i = r₀ := ⟨⟨0, hs1⟩, rfl⟩
    have h0 : hx.choose.val = 0 := congrArg Fin.val (huS_inj hx.choose_spec)
    dsimp only [p_S]
    simp only [hx, ↓reduceDIte, h0, ↓reduceDIte]
  have hp_uS_succ : ∀ {i : Fin s} (hi : i.val ≠ 0),
      p_S (uS i) = uS ⟨i.val - 1, by omega⟩ := fun {i} hi ↦ by
    have hx : ∃ j : Fin s, uS j = uS i := ⟨i, rfl⟩
    have hch : hx.choose = i := huS_inj hx.choose_spec
    dsimp only [p_S]
    simp only [hx, ↓reduceDIte, hch]
    split_ifs with h0
    · exact absurd h0 hi
    · rfl
  have hp_mem_range : ∀ x : S, ∃ j : Fin s, uS j = p_S x := fun x ↦ by
    dsimp only [p_S]
    split_ifs
    · exact ⟨⟨0, hs1⟩, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨⟨0, hs1⟩, rfl⟩
  have hρ_S : ∀ x ≠ r₀, ρ_S (p_S x) < ρ_S x := fun x hxr ↦ by
    by_cases hx : ∃ i : Fin s, uS i = x
    · obtain ⟨i, rfl⟩ := hx
      have hi0 : i.val ≠ 0 := fun h0 ↦ hxr (congrArg uS (Fin.ext h0))
      rw [hp_uS_succ hi0, hρ_uS, hρ_uS]
      dsimp; omega
    · rw [hρ_not_uS x hx]
      obtain ⟨j, hj⟩ := hp_mem_range x
      rw [← hj, hρ_uS]
      exact j.isLt
  let H_S : SimpleGraph S := parentTree r₀ p_S
  have hHS_tree : H_S.IsTree := isTree_parentTree_of_lt hρ_S
  have hHS_le : H_S ≤ G.induce S := parentTree_le fun x hxr ↦ by
    have hne : x ≠ p_S x := fun h ↦ by
      have hlt := hρ_S x hxr
      rw [← h] at hlt
      exact lt_irrefl _ hlt
    exact hclique x.2 (p_S x).2 (fun h ↦ hne (Subtype.ext h))
  have hU_mem : ∀ z : U, z.1 ∈ W ∨ ∃ Q : Q₁_set, (v_Q Q).1.1 = z.1 := fun z ↦ z.2.1
  let attach : U → S := fun z ↦
    if hz : z.1 ∈ W then
      have hex : ∃ i : Fin s, z.1 ∈ W_fin i := by
        simpa [W, W_set] using hz
      uS hex.choose
    else
      ⟨(u_Q ((hU_mem z).resolve_left hz).choose).1,
        hSt_sub (u_Q ((hU_mem z).resolve_left hz).choose).2⟩
  have hattach_range : ∀ z : U, ∃ j : Fin s, uS j = attach z := fun z ↦ by
    dsimp only [attach]
    split_ifs with hz
    · exact ⟨_, rfl⟩
    · exact ⟨eS.symm ⟨(u_Q ((hU_mem z).resolve_left hz).choose).1,
        (u_Q ((hU_mem z).resolve_left hz).choose).2⟩, Subtype.ext (by simp [u, uS])⟩
  have hadj : ∀ z : U, G.Adj z.1 (attach z).1 := fun z ↦ by
    dsimp only [attach]
    split_ifs with hz
    · have hex : ∃ i : Fin s, z.1 ∈ W_fin i := by simpa [W, W_set] using hz
      exact ((G.mem_neighborFinset _ _).mp (hW_sub_nbr hex.choose hex.choose_spec)).symm
    · have hadj_v := (hvQ_adj ((hU_mem z).resolve_left hz).choose).symm
      rwa [((hU_mem z).resolve_left hz).choose_spec] at hadj_v
  have hcore : ∀ x : S, (H_S.neighborSet x).ncard + {z : U | attach z = x}.ncard = 1 ∨
      k + 1 ≤ (H_S.neighborSet x).ncard + {z : U | attach z = x}.ncard := fun x ↦ by
    by_cases hx : ∃ i : Fin s, uS i = x
    · obtain ⟨i, rfl⟩ := hx
      let W_S : Set S := {y : S | y.1 ∈ W_fin i}
      let W_U : Set U := {z : U | z.1 ∈ W_fin i}
      have hpart_W : W_S.ncard + W_U.ncard = (W_fin i).card := by
        have himg_S : Subtype.val '' W_S = (W_fin i : Set V) ∩ S := by
          ext a; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_inter_iff, Finset.mem_coe,
            W_S]
          exact ⟨fun ⟨y, hy, hya⟩ ↦ hya ▸ ⟨hy, y.2⟩, fun ⟨haW, haS⟩ ↦ ⟨⟨a, haS⟩, haW, rfl⟩⟩
        have himg_U : Subtype.val '' W_U = (W_fin i : Set V) ∩ Sᶜ := by
          ext a; simp only [Set.mem_image, Set.mem_ofPred, Set.mem_inter_iff, Finset.mem_coe,
            W_U]
          refine ⟨fun ⟨z, hz, hza⟩ ↦ hza ▸ ⟨hz, hUS z.2⟩, fun ⟨haW, haSc⟩ ↦ ?_⟩
          have haW_set : a ∈ W := Finset.mem_coe.mpr
            (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, haW⟩)
          exact ⟨⟨a, Or.inl haW_set, haSc⟩, haW, rfl⟩
        have hdisj_SU : Disjoint ((W_fin i : Set V) ∩ S) ((W_fin i : Set V) ∩ Sᶜ) :=
          Set.disjoint_left.mpr fun _ ⟨_, haS⟩ ⟨_, haSc⟩ ↦ haSc haS
        have hunion_SU :
            ((W_fin i : Set V) ∩ S) ∪ ((W_fin i : Set V) ∩ Sᶜ) = (W_fin i : Set V) := by
          ext a; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
          tauto
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg_S,
          ← Set.ncard_image_of_injective _ Subtype.val_injective, himg_U,
          ← Set.ncard_union_eq hdisj_SU (Set.toFinite _) (Set.toFinite _), hunion_SU,
          Set.ncard_coe_finset]
      have hWU_sub : W_U ⊆ {z : U | attach z = uS i} := fun z hz ↦ by
        have hzW : z.1 ∈ W := Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)
        change attach z = uS i
        dsimp only [attach]
        simp only [hzW, ↓reduceDIte]
        have hex : ∃ j : Fin s, z.1 ∈ W_fin j := by simpa [W, W_set] using hzW
        have hji : hex.choose = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hW_disj hex.choose i hne) hex.choose_spec hz
        rw [hji]
      have hWU_le : W_U.ncard ≤ {z : U | attach z = uS i}.ncard :=
        Set.ncard_le_ncard hWU_sub (Set.toFinite _)
      have hWS_sub : W_S ⊆ {y : S | y ≠ r₀ ∧ p_S y = uS i} := fun y hy ↦ by
        have hy_not_uS : ¬ ∃ j : Fin s, uS j = y := by
          rintro ⟨j, hj⟩
          exact Finset.disjoint_left.mp (hW_disj_St i) hy (hj ▸ hu_mem j)
        have hy_ne_r₀ : y ≠ r₀ := fun h ↦ hy_not_uS ⟨⟨0, hs1⟩, h.symm⟩
        have hy_W : ∃ j : Fin s, y.1 ∈ W_fin j := ⟨i, hy⟩
        have hji : hy_W.choose = i := by
          by_contra hne
          exact Finset.disjoint_left.mp (hW_disj hy_W.choose i hne) hy_W.choose_spec hy
        refine ⟨hy_ne_r₀, ?_⟩
        dsimp only [p_S]
        simp only [hy_not_uS, ↓reduceDIte, hy_W, hji]
      have hHS_ge : (if i.val = 0 then 0 else 1) + W_S.ncard + (if i.val + 1 < s then 1 else 0) ≤
          (H_S.neighborSet (uS i)).ncard := by
        have hch_ge : W_S.ncard + (if i.val + 1 < s then 1 else 0) ≤
            {y : S | y ≠ r₀ ∧ p_S y = uS i}.ncard := by
          by_cases hnext : i.val + 1 < s
          · let y_next : S := uS ⟨i.val + 1, hnext⟩
            have hyn_mem : y_next ∈ {y : S | y ≠ r₀ ∧ p_S y = uS i} :=
              ⟨fun h ↦ by
                have := congrArg Fin.val (huS_inj h)
                dsimp at this; omega,
               hp_uS_succ (by dsimp; omega)⟩
            have hyn_not_WS : y_next ∉ W_S := fun hy ↦
              Finset.disjoint_left.mp (hW_disj_St i) hy (hu_mem ⟨i.val + 1, hnext⟩)
            have hle := Set.ncard_le_ncard (Set.insert_subset hyn_mem hWS_sub) (Set.toFinite _)
            rw [Set.ncard_insert_of_notMem hyn_not_WS (Set.toFinite _)] at hle
            simpa [hnext] using hle
          · simpa [hnext] using Set.ncard_le_ncard hWS_sub (Set.toFinite _)
        by_cases hi0 : i.val = 0
        · have hir : uS i = r₀ := congrArg uS (Fin.ext hi0)
          rw [hir, ncard_neighborSet_parentTree_root]
          simp only [hi0, ↓reduceIte, zero_add]
          simpa only [hir, hi0, zero_add] using hch_ge
        · have hir : uS i ≠ r₀ := fun h ↦ hi0 (congrArg Fin.val (huS_inj h))
          rw [ncard_neighborSet_parentTree_of_ne hρ_S hir]
          simp only [hi0, ↓reduceIte]
          omega
      have hsum_ge : k + 1 ≤ (H_S.neighborSet (uS i)).ncard + {z : U | attach z = uS i}.ncard := by
        have htot : (if i.val = 0 then 0 else 1) + (if i.val + 1 < s then 1 else 0) +
            (W_fin i).card ≤
            (H_S.neighborSet (uS i)).ncard + {z : U | attach z = uS i}.ncard := by omega
        have htarg_i := hW_card i
        dsimp [target] at htarg_i
        split_ifs at htarg_i htot <;> omega
      exact Or.inr hsum_ge
    · have hxr : x ≠ r₀ := fun h ↦ hx ⟨⟨0, hs1⟩, h.symm⟩
      have hemp_H : {y : S | y ≠ r₀ ∧ p_S y = x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y ⟨_, hpy⟩ ↦
          hx (let ⟨j, hj⟩ := hp_mem_range y; ⟨j, hj.trans hpy⟩)
      have hemp_U : {z : U | attach z = x} = ∅ :=
        Set.eq_empty_of_forall_notMem fun z hz ↦
          hx (let ⟨j, hj⟩ := hattach_range z; ⟨j, hj.trans hz⟩)
      rw [ncard_neighborSet_parentTree_of_ne hρ_S hxr, hemp_H, hemp_U, Set.ncard_empty,
        Set.ncard_empty]
      exact Or.inl rfl
  exact exists_isSpanningStemFreeTree_of_coreTree_and_componentForests hS_ne hHS_le hHS_tree hUS
    attach hadj F_Q hFQ_le hFQ_comp hcore

/-- Specialization of Theorem 4 to `k = 2`: every finite connected graph `G` of order `n ≥ 4`
satisfying `π₂(G) ≥ p_2 n` admits a homeomorphically irreducible spanning tree (HIST). -/
theorem exists_isHIST_of_degProdConst_two_mul_le_piTwo
    {V : Type*} [Fintype V] (hn : 4 ≤ Fintype.card V)
    (G : SimpleGraph V) (hconn : G.Connected)
    (hpi : ((degProdConst 2 * (Fintype.card V : ℝ) : ℝ) : WithTop ℝ) ≤ G.piTwo) :
    ∃ T : SimpleGraph V, G.IsHIST T := by
  simp_rw [← isSpanningStemFreeTree_two_iff_isHIST]
  exact exists_isSpanningStemFreeTree_of_degProdConst_mul_le_piTwo (by decide) hn G hconn hpi

end MainTheorem

end Papers.arxiv_2303_03762
