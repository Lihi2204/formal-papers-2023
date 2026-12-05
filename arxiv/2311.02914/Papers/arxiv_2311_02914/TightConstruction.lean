module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seog-Jin Kim, Xiaopan Lian, "Tight Upper
   Bound on the Clique Size in the Square of 2-Degenerate Graphs", arXiv:2311.02914,
   https://arxiv.org/abs/2311.02914, DOI: https://doi.org/10.1002/jgt.23201. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02914.Defs
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

import Mathlib.Algebra.BigOperators.Fin

/-!
# Maximum Average Degree Remark and Tightness Construction of Hocquard–Kim–Pierron

Formalization of the introduction remark that every nonempty finite $2$-degenerate graph satisfies
$\mathrm{mad}(G) < 4$, together with the explicit extremal family $G_D$ (`hkpGraph D`) of
Hocquard, Kim, and Pierron showing that for every $D \ge 8$ there exists a finite $2$-degenerate
graph of maximum degree $\Delta(G_D) = D$ with $\omega(G_D^2) = \lfloor \frac{5}{2} D \rfloor$,
attained on a nice clique `hkpClique D` of size $\lfloor \frac{5}{2} D \rfloor$.

## Main declarations

- `isDegenerate_two_maxAverageDegree_lt_four`
- `K5Edge`, `K5Edge.Disjoint`, `hkpEdgeMult`, `MidVertex`, `BridgeVertex`, `HKPVertex`
- `hkpGraph`, `hkpGraph_def`, `hkpClique`, `hkpClique_def`, `mem_hkpClique`, `card_hkpClique`
- `hkpGraph_isIndepSet_hkpClique`, `hkpGraph_isClique_graphPower_two_hkpClique`,
  `hkpGraph_isDegenerate_two`, `hkpGraph_isNice`, `hkpGraph_maxAverageDegree_lt_four`
- `hkpGraph_degree_bridge`, `hkpGraph_degree_base_zero`, `hkpGraph_degree_le`,
  `hkpGraph_maxDegree_eq`, `hkpGraph_cliqueNum_graphPower_two_eq`

## Source correspondence

Corresponds to `Clique-bound-2-generate-graph-Nov6.tex`:
- Introduction remark (line 138): `isDegenerate_two_maxAverageDegree_lt_four`.
- Section 2, Construction `\cite{HKP}` (lines 200–220): `K5Edge`, `hkpEdgeMult`,
  `MidVertex`, `BridgeVertex`, `HKPVertex`, `hkpGraph`, `hkpClique`, `card_hkpClique`,
  `hkpGraph_isDegenerate_two`, `hkpGraph_isNice`, `hkpGraph_degree_le`, `hkpGraph_maxDegree_eq`,
  `hkpGraph_cliqueNum_graphPower_two_eq`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2311_02914

open SimpleGraph

/-! ### 1. Maximum Average Degree of 2-Degenerate Graphs -/

/-- Every nonempty finite $2$-degenerate simple graph has maximum average degree strictly less
than $4$. -/
theorem isDegenerate_two_maxAverageDegree_lt_four {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsDegenerate 2) : G.maxAverageDegree < 4 := by
  have h := hG.isSubgraphDegenerate.maxAverageDegree_lt (by decide : 0 < 2)
  norm_num at h; exact h

/-! ### 2. Base Edges, Multiplicities, and Vertex Types of `hkpGraph D` -/

/-- An unordered edge $\{i, j\}$ of $K_5$, canonically oriented with `fst < snd`. -/
@[ext]
structure K5Edge where
  /-- The smaller endpoint in `Fin 5`. -/
  fst : Fin 5
  /-- The larger endpoint in `Fin 5`. -/
  snd : Fin 5
  /-- Canonical orientation `fst < snd`. -/
  lt : fst < snd
deriving DecidableEq

/-- `K5Edge` is finite (having $10$ elements). -/
instance instFintypeK5Edge : Fintype K5Edge :=
  Fintype.ofEquiv {p : Fin 5 × Fin 5 // p.1 < p.2}
    { toFun p := ⟨p.1.1, p.1.2, p.2⟩, invFun e := ⟨(e.fst, e.snd), e.lt⟩,
      left_inv _ := rfl, right_inv _ := rfl }

/-- Two edges of $K_5$ are disjoint if they share no common endpoint. -/
def K5Edge.Disjoint (e₁ e₂ : K5Edge) : Prop :=
  e₁.fst ≠ e₂.fst ∧ e₁.fst ≠ e₂.snd ∧ e₁.snd ≠ e₂.fst ∧ e₁.snd ≠ e₂.snd

/-- Definitional unfolding of `K5Edge.Disjoint`. -/
theorem K5Edge.disjoint_def (e₁ e₂ : K5Edge) :
    e₁.Disjoint e₂ = (e₁.fst ≠ e₂.fst ∧ e₁.fst ≠ e₂.snd ∧ e₁.snd ≠ e₂.fst ∧ e₁.snd ≠ e₂.snd) := by
  rfl

/-- Logical characterization of `K5Edge.Disjoint`. -/
@[simp, grind =] theorem K5Edge.disjoint_iff {e₁ e₂ : K5Edge} :
    e₁.Disjoint e₂ ↔ e₁.fst ≠ e₂.fst ∧ e₁.fst ≠ e₂.snd ∧ e₁.snd ≠ e₂.fst ∧ e₁.snd ≠ e₂.snd := by
  rfl

/-- Decidability of `K5Edge.Disjoint`. -/
instance instDecidableK5EdgeDisjoint (e₁ e₂ : K5Edge) : Decidable (e₁.Disjoint e₂) :=
  decidable_of_iff _ K5Edge.disjoint_iff.symm

/-- Symmetry of `K5Edge.Disjoint`. -/
theorem K5Edge.Disjoint.symm {e₁ e₂ : K5Edge} (h : e₁.Disjoint e₂) : e₂.Disjoint e₁ := by
  rw [K5Edge.disjoint_iff] at h ⊢
  exact ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- Edge multiplicity $|V_e|$ of each edge $e \in E(K_5)$ in `hkpGraph D`, following the four
residue classes of $D = 4k + r$ ($0 \le r \le 3$). -/
def hkpEdgeMult (D : ℕ) (e : K5Edge) : ℕ :=
  let k := D / 4
  let inMatching : Bool := (e.fst == 0 && e.snd == 1) || (e.fst == 2 && e.snd == 3)
  let inCycleRest : Bool :=
    (e.fst == 1 && e.snd == 2) || (e.fst == 3 && e.snd == 4) || (e.fst == 0 && e.snd == 4)
  match D % 4 with
  | 0 => k
  | 1 => if inMatching then k + 1 else k
  | 2 => if inMatching || inCycleRest then k + 1 else k
  | _ => if inMatching then k + 2 else if inCycleRest then k + 1 else k

/-- Definitional unfolding of `hkpEdgeMult`. -/
theorem hkpEdgeMult_def (D : ℕ) (e : K5Edge) :
    hkpEdgeMult D e =
      let k := D / 4
      let inMatching : Bool := (e.fst == 0 && e.snd == 1) || (e.fst == 2 && e.snd == 3)
      let inCycleRest : Bool :=
        (e.fst == 1 && e.snd == 2) || (e.fst == 3 && e.snd == 4) || (e.fst == 0 && e.snd == 4)
      match D % 4 with
      | 0 => k
      | 1 => if inMatching then k + 1 else k
      | 2 => if inMatching || inCycleRest then k + 1 else k
      | _ => if inMatching then k + 2 else if inCycleRest then k + 1 else k := by rfl

private def hkpExtra (r : Fin 4) (e : K5Edge) : ℕ :=
  let inMatching : Bool := (e.fst == 0 && e.snd == 1) || (e.fst == 2 && e.snd == 3)
  let inCycleRest : Bool :=
    (e.fst == 1 && e.snd == 2) || (e.fst == 3 && e.snd == 4) || (e.fst == 0 && e.snd == 4)
  match r.val with
  | 0 => 0
  | 1 => if inMatching then 1 else 0
  | 2 => if inMatching || inCycleRest then 1 else 0
  | _ => if inMatching then 2 else if inCycleRest then 1 else 0

private lemma hkpEdgeMult_eq_add_extra (D : ℕ) (e : K5Edge) :
    hkpEdgeMult D e = D / 4 + hkpExtra ⟨D % 4, Nat.mod_lt D (by decide)⟩ e := by
  rw [hkpEdgeMult_def]; dsimp only [hkpExtra]
  have hr : D % 4 < 4 := Nat.mod_lt D (by decide)
  generalize D % 4 = r at hr ⊢
  rcases r with _ | _ | _ | _ | r
  · simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · split_ifs <;> simp
  · omega

private lemma card_k5Edge : Fintype.card K5Edge = 10 := by decide
private lemma sum_hkpExtra (r : Fin 4) : ∑ e : K5Edge, hkpExtra r e = 5 * r.val / 2 := by
  revert r; decide
private lemma card_incident_k5Edge (i : Fin 5) :
    #(Finset.univ.filter fun e : K5Edge ↦ i = e.fst ∨ i = e.snd) = 4 := by revert i; decide
private lemma sum_incident_hkpExtra_le (r : Fin 4) (i : Fin 5) :
    ∑ e ∈ Finset.univ.filter (fun e : K5Edge ↦ i = e.fst ∨ i = e.snd), hkpExtra r e ≤ r.val := by
  revert r i; decide
private lemma sum_incident_hkpExtra_zero (r : Fin 4) :
    ∑ e ∈ Finset.univ.filter (fun e : K5Edge ↦ (0 : Fin 5) = e.fst ∨ (0 : Fin 5) = e.snd),
      hkpExtra r e = r.val := by revert r; decide
private lemma card_disjoint_k5Edge (e : K5Edge) :
    #(Finset.univ.filter fun e' : K5Edge ↦ e.Disjoint e') = 3 := by revert e; decide
private lemma sum_disjoint_hkpExtra_le (r : Fin 4) (e : K5Edge) :
    ∑ e' ∈ Finset.univ.filter (fun e' : K5Edge ↦ e.Disjoint e'), hkpExtra r e' ≤ r.val := by
  revert r e; decide

/-- A subdivision vertex in $V_e$ replacing an edge $e \in E(K_5)$ in `hkpGraph D`. -/
structure MidVertex (D : ℕ) where
  /-- The edge of $K_5$ subdivided by this vertex. -/
  edge : K5Edge
  /-- Index within the `hkpEdgeMult D edge` parallel subdivision vertices. -/
  idx : Fin (hkpEdgeMult D edge)

private def midVertexEquiv (D : ℕ) : MidVertex D ≃ (e : K5Edge) × Fin (hkpEdgeMult D e) where
  toFun x := ⟨x.edge, x.idx⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `MidVertex D`. -/
instance instDecidableEqMidVertex (D : ℕ) : DecidableEq (MidVertex D) :=
  Equiv.decidableEq
    { toFun (x : MidVertex D) := (⟨x.edge, x.idx⟩ : (e : K5Edge) × Fin (hkpEdgeMult D e)),
      invFun p := ⟨p.1, p.2⟩, left_inv _ := rfl, right_inv _ := rfl }

/-- `MidVertex D` is finite. -/
instance instFintypeMidVertex (D : ℕ) : Fintype (MidVertex D) :=
  Fintype.ofEquiv ((e : K5Edge) × Fin (hkpEdgeMult D e))
    { toFun p := ⟨p.1, p.2⟩, invFun x := ⟨x.edge, x.idx⟩, left_inv _ := rfl, right_inv _ := rfl }

/-- A bridge vertex $z_{xy}$ adjacent to two subdivision vertices $x, y$ whose underlying $K_5$
edges are disjoint, canonically ordered by `fst.edge.fst < snd.edge.fst`. -/
@[ext]
structure BridgeVertex (D : ℕ) where
  /-- Subdivision vertex on the edge with smaller first endpoint. -/
  fst : MidVertex D
  /-- Subdivision vertex on the edge with larger first endpoint. -/
  snd : MidVertex D
  /-- Disjointness of the underlying $K_5$ edges. -/
  disjoint : fst.edge.Disjoint snd.edge
  /-- Canonical orientation ensuring uniqueness per unordered pair `{fst, snd}`. -/
  lt : fst.edge.fst < snd.edge.fst
deriving DecidableEq

/-- `BridgeVertex D` is finite. -/
instance instFintypeBridgeVertex (D : ℕ) : Fintype (BridgeVertex D) :=
  Fintype.ofEquiv
    {p : MidVertex D × MidVertex D // p.1.edge.Disjoint p.2.edge ∧ p.1.edge.fst < p.2.edge.fst}
    { toFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩, invFun b := ⟨(b.fst, b.snd), b.disjoint, b.lt⟩,
      left_inv _ := rfl, right_inv _ := rfl }

private lemma BridgeVertex.fst_ne_snd {D : ℕ} (b : BridgeVertex D) : b.fst ≠ b.snd :=
  fun h ↦ b.lt.ne (congrArg (fun x : MidVertex D ↦ x.edge.fst) h)

/-- Vertex type of the Hocquard–Kim–Pierron graph `hkpGraph D`: the $5$ base vertices of $K_5$
(`base`), the edge-subdivision vertices $V_e$ (`mid`), and the bridge vertices $z_{xy}$
(`bridge`). -/
inductive HKPVertex (D : ℕ) where
  /-- One of the $5$ base vertices $u_1, \dots, u_5$ of $K_5$. -/
  | base (i : Fin 5)
  /-- A subdivision vertex in $\bigcup_{e \in E(K_5)} V_e$. -/
  | mid (x : MidVertex D)
  /-- A bridge vertex $z_{xy}$ joining `mid b.fst` and `mid b.snd`. -/
  | bridge (b : BridgeVertex D)
deriving DecidableEq

/-- `HKPVertex D` is finite. -/
noncomputable instance instFintypeHKPVertex (D : ℕ) : Fintype (HKPVertex D) :=
  @Fintype.ofFinite _ (Finite.of_equiv (Fin 5 ⊕ MidVertex D ⊕ BridgeVertex D)
    { toFun
        | Sum.inl i => .base i
        | Sum.inr (Sum.inl x) => .mid x
        | Sum.inr (Sum.inr b) => .bridge b
      invFun
        | .base i => Sum.inl i
        | .mid x => Sum.inr (Sum.inl x)
        | .bridge b => Sum.inr (Sum.inr b)
      left_inv v := by rcases v with i | x | b <;> rfl
      right_inv v := by cases v <;> rfl })

/-- `HKPVertex D` is nonempty (containing the $5$ base vertices). -/
instance instNonemptyHKPVertex (D : ℕ) : Nonempty (HKPVertex D) := ⟨.base 0⟩

/-! ### 3. The Graph `hkpGraph D` and the Subdivision Clique `hkpClique D` -/

/-- The $2$-degenerate graph $G_D$ of Hocquard, Kim, and Pierron attaining $\Delta(G_D) = D$ and
$\omega(G_D^2) = \lfloor \frac{5}{2} D \rfloor$ for all $D \ge 8$. -/
def hkpGraph (D : ℕ) : SimpleGraph (HKPVertex D) where
  Adj u v := match u, v with
    | .base i, .mid x => i = x.edge.fst ∨ i = x.edge.snd
    | .mid x, .base i => i = x.edge.fst ∨ i = x.edge.snd
    | .mid x, .bridge b => x = b.fst ∨ x = b.snd
    | .bridge b, .mid x => x = b.fst ∨ x = b.snd
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro u h; cases u <;> exact h⟩

/-- Definitional unfolding of `(hkpGraph D).Adj`. -/
theorem hkpGraph_def (D : ℕ) :
    (hkpGraph D).Adj = fun u v ↦ match u, v with
      | .base i, .mid x => i = x.edge.fst ∨ i = x.edge.snd
      | .mid x, .base i => i = x.edge.fst ∨ i = x.edge.snd
      | .mid x, .bridge b => x = b.fst ∨ x = b.snd
      | .bridge b, .mid x => x = b.fst ∨ x = b.snd
      | _, _ => False := by rfl

/-- No two base vertices are adjacent in `hkpGraph D`. -/
@[simp] theorem hkpGraph_adj_base_base {D : ℕ} (i j : Fin 5) :
    ¬ (hkpGraph D).Adj (.base i) (.base j) := by intro h; exact h
/-- Base-to-mid adjacency in `hkpGraph D`. -/
@[simp, grind =] theorem hkpGraph_adj_base_mid {D : ℕ} (i : Fin 5) (x : MidVertex D) :
    (hkpGraph D).Adj (.base i) (.mid x) ↔ i = x.edge.fst ∨ i = x.edge.snd := by rfl
/-- Mid-to-base adjacency in `hkpGraph D`. -/
@[simp, grind =] theorem hkpGraph_adj_mid_base {D : ℕ} (x : MidVertex D) (i : Fin 5) :
    (hkpGraph D).Adj (.mid x) (.base i) ↔ i = x.edge.fst ∨ i = x.edge.snd := by rfl
/-- No base vertex is adjacent to a bridge vertex in `hkpGraph D`. -/
@[simp] theorem hkpGraph_adj_base_bridge {D : ℕ} (i : Fin 5) (b : BridgeVertex D) :
    ¬ (hkpGraph D).Adj (.base i) (.bridge b) := by intro h; exact h
/-- No bridge vertex is adjacent to a base vertex in `hkpGraph D`. -/
@[simp] theorem hkpGraph_adj_bridge_base {D : ℕ} (b : BridgeVertex D) (i : Fin 5) :
    ¬ (hkpGraph D).Adj (.bridge b) (.base i) := by intro h; exact h
/-- No two subdivision vertices are adjacent in `hkpGraph D`. -/
@[simp] theorem hkpGraph_adj_mid_mid {D : ℕ} (x y : MidVertex D) :
    ¬ (hkpGraph D).Adj (.mid x) (.mid y) := by intro h; exact h
/-- Mid-to-bridge adjacency in `hkpGraph D`. -/
@[simp, grind =] theorem hkpGraph_adj_mid_bridge {D : ℕ} (x : MidVertex D) (b : BridgeVertex D) :
    (hkpGraph D).Adj (.mid x) (.bridge b) ↔ x = b.fst ∨ x = b.snd := by rfl
/-- Bridge-to-mid adjacency in `hkpGraph D`. -/
@[simp, grind =] theorem hkpGraph_adj_bridge_mid {D : ℕ} (b : BridgeVertex D) (x : MidVertex D) :
    (hkpGraph D).Adj (.bridge b) (.mid x) ↔ x = b.fst ∨ x = b.snd := by rfl
/-- No two bridge vertices are adjacent in `hkpGraph D`. -/
@[simp] theorem hkpGraph_adj_bridge_bridge {D : ℕ} (b₁ b₂ : BridgeVertex D) :
    ¬ (hkpGraph D).Adj (.bridge b₁) (.bridge b₂) := by intro h; exact h

/-- Decidability of adjacency in `hkpGraph D`. -/
instance instDecidableRelHKPGraphAdj (D : ℕ) : DecidableRel (hkpGraph D).Adj
  | .base i, .mid x => decidable_of_iff _ (hkpGraph_adj_base_mid i x).symm
  | .mid x, .base i => decidable_of_iff _ (hkpGraph_adj_mid_base x i).symm
  | .mid x, .bridge b => decidable_of_iff _ (hkpGraph_adj_mid_bridge x b).symm
  | .bridge b, .mid x => decidable_of_iff _ (hkpGraph_adj_bridge_mid b x).symm
  | .base i, .base j => isFalse (hkpGraph_adj_base_base i j)
  | .base i, .bridge b => isFalse (hkpGraph_adj_base_bridge i b)
  | .mid x, .mid y => isFalse (hkpGraph_adj_mid_mid x y)
  | .bridge b, .base i => isFalse (hkpGraph_adj_bridge_base b i)
  | .bridge b₁, .bridge b₂ => isFalse (hkpGraph_adj_bridge_bridge b₁ b₂)

/-- The finset $\bigcup_{e \in E(K_5)} V_e$ of all subdivision vertices in `hkpGraph D`. -/
def hkpClique (D : ℕ) : Finset (HKPVertex D) := Finset.univ.image HKPVertex.mid
/-- Definitional unfolding of `hkpClique`. -/
theorem hkpClique_def (D : ℕ) : hkpClique D = Finset.univ.image HKPVertex.mid := by rfl
/-- Membership characterization of `hkpClique D`. -/
@[simp, grind =] theorem mem_hkpClique {D : ℕ} {v : HKPVertex D} :
    v ∈ hkpClique D ↔ ∃ x : MidVertex D, v = .mid x := by simp [hkpClique_def, eq_comm]

/-- The subdivision vertex set `hkpClique D` has cardinality $\lfloor \frac{5}{2} D \rfloor$ for
every $D \in \mathbb{N}$. -/
theorem card_hkpClique (D : ℕ) : #(hkpClique D) = 5 * D / 2 := by
  rw [hkpClique_def, Finset.card_image_of_injective _ fun _ _ h ↦ HKPVertex.mid.inj h,
    Finset.card_univ, Fintype.card_congr (midVertexEquiv D), Fintype.card_sigma]
  simp only [Fintype.card_fin, hkpEdgeMult_eq_add_extra, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, card_k5Edge, smul_eq_mul, sum_hkpExtra]
  omega

/-! ### 4. Degeneracy Ordering, Niceness, and Maximum Average Degree -/

private noncomputable def hkpOrdering (D : ℕ) :
    Fin (Fintype.card (BridgeVertex D) + Fintype.card (MidVertex D) + 5) ≃ HKPVertex D :=
  let eb := (Fintype.equivFin (BridgeVertex D)).symm
  let em := (Fintype.equivFin (MidVertex D)).symm
  let eSum : (BridgeVertex D ⊕ MidVertex D) ⊕ Fin 5 ≃ HKPVertex D :=
    { toFun
        | Sum.inl (Sum.inl b) => .bridge b
        | Sum.inl (Sum.inr x) => .mid x
        | Sum.inr i => .base i
      invFun
        | .bridge b => Sum.inl (Sum.inl b)
        | .mid x => Sum.inl (Sum.inr x)
        | .base i => Sum.inr i
      left_inv v := by rcases v with (b | x) | i <;> rfl
      right_inv v := by cases v <;> rfl }
  (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (finSumFinEquiv.symm.trans (Equiv.sumCongr eb em)) (Equiv.refl (Fin 5)))).trans
    eSum

private lemma hkpOrdering_symm_bridge_lt {D : ℕ} (b : BridgeVertex D) :
    ((hkpOrdering D).symm (.bridge b)).val < Fintype.card (BridgeVertex D) := by
  simp [hkpOrdering, finSumFinEquiv_apply_left]

private lemma hkpOrdering_symm_mid_bounds {D : ℕ} (x : MidVertex D) :
    Fintype.card (BridgeVertex D) ≤ ((hkpOrdering D).symm (.mid x)).val ∧
      ((hkpOrdering D).symm (.mid x)).val <
        Fintype.card (BridgeVertex D) + Fintype.card (MidVertex D) := by
  simp [hkpOrdering, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private lemma hkpOrdering_symm_base_ge {D : ℕ} (i : Fin 5) :
    Fintype.card (BridgeVertex D) + Fintype.card (MidVertex D) ≤
      ((hkpOrdering D).symm (.base i)).val := by
  simp [hkpOrdering, finSumFinEquiv_apply_right]

private lemma hkpOrdering_isLaterDegeneracyOrdering (D : ℕ) :
    IsLaterDegeneracyOrdering (hkpGraph D) 2 (hkpOrdering D) := by
  rw [isLaterDegeneracyOrdering_iff_card_laterNeighborFinset_le]
  intro i
  set ord := hkpOrdering D
  rcases hv : ord i with a | x | b
  · have hempty : laterNeighborFinset (hkpGraph D) ord i = ∅ := by
      ext j
      simp only [mem_laterNeighborFinset, Finset.notMem_empty, iff_false, not_and, hv]
      intro hij hadj
      rcases hw : ord j with a' | y | b'
      · exact hkpGraph_adj_base_base a a' (hw ▸ hadj)
      · have hi : Fintype.card (BridgeVertex D) + Fintype.card (MidVertex D) ≤ i.val := by
          simpa [ord, ← hv] using hkpOrdering_symm_base_ge (D := D) a
        have hj : j.val < Fintype.card (BridgeVertex D) + Fintype.card (MidVertex D) := by
          simpa [ord, ← hw] using (hkpOrdering_symm_mid_bounds (D := D) y).2
        exact not_lt.mpr (hj.le.trans hi) hij
      · exact hkpGraph_adj_base_bridge a b' (hw ▸ hadj)
    simp [hempty]
  · have hsub : laterNeighborFinset (hkpGraph D) ord i ⊆
        {ord.symm (.base x.edge.fst), ord.symm (.base x.edge.snd)} := by
      intro j hj
      rcases mem_laterNeighborFinset.mp hj with ⟨hij, hadj⟩
      rw [hv] at hadj
      rcases hw : ord j with a' | y | b'
      · rw [hw, hkpGraph_adj_mid_base] at hadj
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hadj with rfl | rfl
        · exact Or.inl (ord.eq_symm_apply.mpr hw)
        · exact Or.inr (ord.eq_symm_apply.mpr hw)
      · exact (hkpGraph_adj_mid_mid x y (hw ▸ hadj)).elim
      · have hi : Fintype.card (BridgeVertex D) ≤ i.val := by
          simpa [ord, ← hv] using (hkpOrdering_symm_mid_bounds (D := D) x).1
        have hj' : j.val < Fintype.card (BridgeVertex D) := by
          simpa [ord, ← hw] using hkpOrdering_symm_bridge_lt (D := D) b'
        exact (not_lt.mpr (hj'.le.trans hi) hij).elim
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · have hsub : laterNeighborFinset (hkpGraph D) ord i ⊆
        {ord.symm (.mid b.fst), ord.symm (.mid b.snd)} := by
      intro j hj
      have hadj := (mem_laterNeighborFinset.mp hj).2
      rw [hv] at hadj
      rcases hw : ord j with a' | y | b'
      · exact (hkpGraph_adj_bridge_base b a' (hw ▸ hadj)).elim
      · rw [hw, hkpGraph_adj_bridge_mid] at hadj
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases hadj with rfl | rfl
        · exact Or.inl (ord.eq_symm_apply.mpr hw)
        · exact Or.inr (ord.eq_symm_apply.mpr hw)
      · exact (hkpGraph_adj_bridge_bridge b b' (hw ▸ hadj)).elim
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- The subdivision vertices form an independent set in `hkpGraph D`. -/
theorem hkpGraph_isIndepSet_hkpClique (D : ℕ) :
    (hkpGraph D).IsIndepSet (hkpClique D : Set (HKPVertex D)) := by
  intro u hu v hv _
  rcases mem_hkpClique.mp (Finset.mem_coe.mp hu) with ⟨x, rfl⟩
  rcases mem_hkpClique.mp (Finset.mem_coe.mp hv) with ⟨y, rfl⟩
  exact hkpGraph_adj_mid_mid x y

/-- The subdivision vertices form a clique in `(hkpGraph D).graphPower 2`. -/
theorem hkpGraph_isClique_graphPower_two_hkpClique (D : ℕ) :
    ((hkpGraph D).graphPower 2).IsClique (hkpClique D : Set (HKPVertex D)) := by
  rw [isClique_graphPower_two_of_isIndepSet_iff (hkpGraph_isIndepSet_hkpClique D)]
  intro u hu v hv _
  rcases mem_hkpClique.mp (Finset.mem_coe.mp hu) with ⟨x, rfl⟩
  rcases mem_hkpClique.mp (Finset.mem_coe.mp hv) with ⟨y, rfl⟩
  by_cases hdisj : x.edge.Disjoint y.edge
  · rcases lt_or_gt_of_ne hdisj.1 with hlt | hgt
    · exact ⟨.bridge ⟨x, y, hdisj, hlt⟩, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨.bridge ⟨y, x, hdisj.symm, hgt⟩, Or.inr rfl, Or.inl rfl⟩
  · rw [K5Edge.disjoint_iff] at hdisj; push Not at hdisj
    by_cases h1 : x.edge.fst = y.edge.fst
    · exact ⟨.base x.edge.fst, Or.inl rfl, Or.inl h1⟩
    · by_cases h2 : x.edge.fst = y.edge.snd
      · exact ⟨.base x.edge.fst, Or.inl rfl, Or.inr h2⟩
      · by_cases h3 : x.edge.snd = y.edge.fst
        · exact ⟨.base x.edge.snd, Or.inr rfl, Or.inl h3⟩
        · exact ⟨.base x.edge.snd, Or.inr rfl, Or.inr (hdisj h1 h2 h3)⟩

/-- `hkpGraph D` is $2$-degenerate for every $D \in \mathbb{N}$. -/
theorem hkpGraph_isDegenerate_two (D : ℕ) : (hkpGraph D).IsDegenerate 2 :=
  (hkpOrdering_isLaterDegeneracyOrdering D).isDegenerate

/-- `hkpGraph D` has maximum average degree strictly less than $4$. -/
theorem hkpGraph_maxAverageDegree_lt_four (D : ℕ) : (hkpGraph D).maxAverageDegree < 4 :=
  isDegenerate_two_maxAverageDegree_lt_four (hkpGraph_isDegenerate_two D)

/-- `hkpGraph D` is nice with respect to `hkpClique D` for every $D \in \mathbb{N}$. -/
theorem hkpGraph_isNice (D : ℕ) :
    IsNice (hkpGraph D) (hkpClique D : Set (HKPVertex D)) := by
  refine IsNiceWithOrder.isNice (ord := hkpOrdering D) (isNiceWithOrder_iff.mpr
    ⟨hkpGraph_isClique_graphPower_two_hkpClique D, hkpGraph_isIndepSet_hkpClique D,
      hkpOrdering_isLaterDegeneracyOrdering D, isConsecutiveInOrder_iff.mpr ?_⟩)
  intro i j k hij hjk hi hk
  rcases mem_hkpClique.mp (Finset.mem_coe.mp hi) with ⟨x, hx⟩
  rcases mem_hkpClique.mp (Finset.mem_coe.mp hk) with ⟨y, hy⟩
  have hlo : Fintype.card (BridgeVertex D) ≤ i.val := by
    simpa [← hx] using (hkpOrdering_symm_mid_bounds (D := D) x).1
  have hhi : k.val < Fintype.card (BridgeVertex D) + Fintype.card (MidVertex D) := by
    simpa [← hy] using (hkpOrdering_symm_mid_bounds (D := D) y).2
  rw [Finset.mem_coe, mem_hkpClique]
  rcases hj : hkpOrdering D j with a | z | b
  · have hge : Fintype.card (BridgeVertex D) + Fintype.card (MidVertex D) ≤ j.val := by
      simpa [← hj] using hkpOrdering_symm_base_ge (D := D) a
    have : j.val ≤ k.val := hjk; omega
  · exact ⟨z, rfl⟩
  · have hlt : j.val < Fintype.card (BridgeVertex D) := by
      simpa [← hj] using hkpOrdering_symm_bridge_lt (D := D) b
    have : i.val ≤ j.val := hij; omega

/-! ### 5. Exact Vertex Degrees and Maximum Degree of `hkpGraph D` -/

/-- Every bridge vertex in `hkpGraph D` has degree $2$. -/
theorem hkpGraph_degree_bridge (D : ℕ) (b : BridgeVertex D) :
    (hkpGraph D).degree (.bridge b) = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (hkpGraph D).neighborFinset (.bridge b) = {.mid b.fst, .mid b.snd} := by
    ext w; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; cases w <;> simp
  rw [hset, Finset.card_pair fun h ↦ b.fst_ne_snd (HKPVertex.mid.inj h)]

private lemma hkpGraph_degree_base_eq (D : ℕ) (i : Fin 5) :
    (hkpGraph D).degree (.base i) =
      4 * (D / 4) +
        ∑ e ∈ Finset.univ.filter (fun e : K5Edge ↦ i = e.fst ∨ i = e.snd),
          hkpExtra ⟨D % 4, Nat.mod_lt D (by decide)⟩ e := by
  rw [← card_neighborFinset_eq_degree]
  let S : Finset ((e : K5Edge) × Fin (hkpEdgeMult D e)) :=
    (Finset.univ.filter fun e : K5Edge ↦ i = e.fst ∨ i = e.snd).sigma fun _ ↦ Finset.univ
  have hcard : #((hkpGraph D).neighborFinset (.base i)) = #S := by
    symm
    refine Finset.card_bij (fun p _ ↦ HKPVertex.mid ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp; rw [mem_neighborFinset, hkpGraph_adj_base_mid]
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
    · intro p₁ _ p₂ _ heq
      have hmid := HKPVertex.mid.inj heq
      exact Sigma.ext (congrArg MidVertex.edge hmid) (by cases p₁; cases p₂; cases hmid; rfl)
    · intro w hw; rw [mem_neighborFinset] at hw
      cases w with
      | base j => exact (hkpGraph_adj_base_base i j hw).elim
      | mid x =>
        exact ⟨⟨x.edge, x.idx⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, Finset.mem_univ _⟩,
          rfl⟩
      | bridge b => exact (hkpGraph_adj_base_bridge i b hw).elim
  rw [hcard, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin, hkpEdgeMult_eq_add_extra, Finset.sum_add_distrib,
    Finset.sum_const, card_incident_k5Edge, smul_eq_mul]

/-- The base vertex `base 0` ($u_1$) has degree exactly $D$ in `hkpGraph D`. -/
theorem hkpGraph_degree_base_zero (D : ℕ) : (hkpGraph D).degree (.base 0) = D := by
  rw [hkpGraph_degree_base_eq, sum_incident_hkpExtra_zero]; exact Nat.div_add_mod D 4

private lemma hkpGraph_degree_base_le (D : ℕ) (i : Fin 5) : (hkpGraph D).degree (.base i) ≤ D := by
  rw [hkpGraph_degree_base_eq]
  have hle : ∑ e ∈ Finset.univ.filter (fun e : K5Edge ↦ i = e.fst ∨ i = e.snd),
      hkpExtra ⟨D % 4, Nat.mod_lt D (by decide)⟩ e ≤ D % 4 :=
    sum_incident_hkpExtra_le ⟨D % 4, Nat.mod_lt D (by decide)⟩ i
  omega

private def bridgesAt (D : ℕ) (x : MidVertex D) : Finset (BridgeVertex D) :=
  Finset.univ.filter fun b ↦ x = b.fst ∨ x = b.snd

private lemma card_bridgesAt_le (D : ℕ) (x : MidVertex D) :
    #(bridgesAt D x) ≤ 3 * (D / 4) + D % 4 := by
  let S : Finset ((e' : K5Edge) × Fin (hkpEdgeMult D e')) :=
    (Finset.univ.filter fun e' : K5Edge ↦ x.edge.Disjoint e').sigma fun _ ↦ Finset.univ
  have hcard : #(bridgesAt D x) = #S := by
    symm
    refine Finset.card_bij
      (fun p hp ↦
        let hdisj : x.edge.Disjoint p.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
        let y : MidVertex D := ⟨p.1, p.2⟩
        if hlt : x.edge.fst < y.edge.fst then ⟨x, y, hdisj, hlt⟩
        else ⟨y, x, hdisj.symm, (lt_or_gt_of_ne hdisj.1).resolve_left hlt⟩)
      ?_ ?_ ?_
    · intro p hp; rw [bridgesAt, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only; split_ifs <;> simp
    · intro p₁ hp₁ p₂ hp₂ heq
      have hd₁ : x.edge.Disjoint p₁.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).2
      have hd₂ : x.edge.Disjoint p₂.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).2
      dsimp only at heq
      have hmid : (⟨p₁.1, p₁.2⟩ : MidVertex D) = ⟨p₂.1, p₂.2⟩ := by
        split_ifs at heq with h1 h2 h2
        · exact congrArg BridgeVertex.snd heq
        · exact (hd₂.1 (congrArg (fun m : MidVertex D ↦ m.edge.fst)
            (congrArg BridgeVertex.fst heq))).elim
        · exact (hd₁.1 (congrArg (fun m : MidVertex D ↦ m.edge.fst)
            (congrArg BridgeVertex.fst heq)).symm).elim
        · exact congrArg BridgeVertex.fst heq
      exact Sigma.ext (congrArg MidVertex.edge hmid) (by cases p₁; cases p₂; cases hmid; rfl)
    · intro b hb
      rcases (Finset.mem_filter.mp hb).2 with hfst | hsnd
      · refine ⟨⟨b.snd.edge, b.snd.idx⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst ▸ b.disjoint⟩, Finset.mem_univ _⟩, ?_⟩
        dsimp only; rw [dite_eq_left (hfst ▸ b.lt)]; exact BridgeVertex.ext hfst rfl
      · refine ⟨⟨b.fst.edge, b.fst.idx⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsnd ▸ b.disjoint.symm⟩, Finset.mem_univ _⟩,
          ?_⟩
        dsimp only; rw [dite_eq_right (not_lt.mpr (hsnd ▸ b.lt).le)]
        exact BridgeVertex.ext rfl hsnd
  rw [hcard, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin, hkpEdgeMult_eq_add_extra, Finset.sum_add_distrib,
    Finset.sum_const, card_disjoint_k5Edge, smul_eq_mul]
  have hle : ∑ e' ∈ Finset.univ.filter (fun e' : K5Edge ↦ x.edge.Disjoint e'),
      hkpExtra ⟨D % 4, Nat.mod_lt D (by decide)⟩ e' ≤ D % 4 :=
    sum_disjoint_hkpExtra_le ⟨D % 4, Nat.mod_lt D (by decide)⟩ x.edge
  omega

private lemma hkpGraph_degree_mid_le {D : ℕ} (hD : 8 ≤ D) (x : MidVertex D) :
    (hkpGraph D).degree (.mid x) ≤ D := by
  rw [← card_neighborFinset_eq_degree]
  have hsplit : (hkpGraph D).neighborFinset (.mid x) =
      ({.base x.edge.fst, .base x.edge.snd} : Finset (HKPVertex D)) ∪
        (bridgesAt D x).image HKPVertex.bridge := by
    ext w
    rw [mem_neighborFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image]
    cases w with
    | base i => simp [hkpGraph_adj_mid_base]
    | mid y => simp [hkpGraph_adj_mid_mid]
    | bridge b => simp [bridgesAt, hkpGraph_adj_mid_bridge]
  have hcard_le : #((hkpGraph D).neighborFinset (.mid x)) ≤ 2 + #(bridgesAt D x) := by
    rw [hsplit]
    exact (Finset.card_union_le _ _).trans (add_le_add Finset.card_le_two Finset.card_image_le)
  have hbr := card_bridgesAt_le D x; omega

/-- For $D \ge 8$, every vertex of `hkpGraph D` has degree at most $D$. -/
theorem hkpGraph_degree_le {D : ℕ} (hD : 8 ≤ D) (v : HKPVertex D) :
    (hkpGraph D).degree v ≤ D := by
  cases v with
  | base i => exact hkpGraph_degree_base_le D i
  | mid x => exact hkpGraph_degree_mid_le hD x
  | bridge b => rw [hkpGraph_degree_bridge]; omega

/-- For $D \ge 8$, the maximum degree of `hkpGraph D` equals $D$. -/
theorem hkpGraph_maxDegree_eq {D : ℕ} (hD : 8 ≤ D) : (hkpGraph D).maxDegree = D :=
  le_antisymm
    ((hkpGraph D).maxDegree_le_of_forall_degree_le D (hkpGraph_degree_le hD))
    ((hkpGraph_degree_base_zero D).symm.trans_le ((hkpGraph D).degree_le_maxDegree (.base 0)))

/-! ### 6. Exact Clique Number of `(hkpGraph D).graphPower 2` -/

private lemma not_three_disjoint_k5Edge {e₁ e₂ e₃ : K5Edge}
    (h12 : e₁.Disjoint e₂) (h13 : e₁.Disjoint e₃) (h23 : e₂.Disjoint e₃) : False := by
  let s : Finset (Fin 5) := {e₁.fst, e₁.snd, e₂.fst, e₂.snd, e₃.fst, e₃.snd}
  have hle : #s ≤ 5 := (Finset.card_le_univ s).trans (by simp)
  have h1 := e₁.lt.ne; have h2 := e₂.lt.ne; have h3 := e₃.lt.ne
  have heq : #s = 6 := by
    simp only [s, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
      Finset.card_singleton, not_or, h1, h2, h3, h12.1, h12.2.1, h12.2.2.1, h12.2.2.2,
      h13.1, h13.2.1, h13.2.2.1, h13.2.2.2, h23.1, h23.2.1, h23.2.2.1, h23.2.2.2,
      not_false_eq_true, and_self]
  omega

private lemma hkpGraph_sq_adj_bridge_mid {D : ℕ} {b : BridgeVertex D} {z : MidVertex D}
    (h : ((hkpGraph D).graphPower 2).Adj (.bridge b) (.mid z)) : z = b.fst ∨ z = b.snd := by
  rcases (graphPower_two_adj_iff.mp h).2 with hadj | ⟨w, hbw, hwz⟩
  · exact hadj
  · cases w with
    | base i => exact (hkpGraph_adj_bridge_base b i hbw).elim
    | mid y => exact (hkpGraph_adj_mid_mid y z hwz).elim
    | bridge b' => exact (hkpGraph_adj_bridge_bridge b b' hbw).elim

private lemma hkpGraph_sq_adj_bridge_bridge {D : ℕ} {b₁ b₂ : BridgeVertex D}
    (h : ((hkpGraph D).graphPower 2).Adj (.bridge b₁) (.bridge b₂)) :
    ∃ z : MidVertex D, (z = b₁.fst ∨ z = b₁.snd) ∧ (z = b₂.fst ∨ z = b₂.snd) := by
  rcases (graphPower_two_adj_iff.mp h).2 with hadj | ⟨w, h1w, hw2⟩
  · exact (hkpGraph_adj_bridge_bridge b₁ b₂ hadj).elim
  · cases w with
    | base i => exact (hkpGraph_adj_bridge_base b₁ i h1w).elim
    | mid z => exact ⟨z, h1w, hw2⟩
    | bridge b' => exact (hkpGraph_adj_bridge_bridge b₁ b' h1w).elim

private lemma hkpGraph_sq_adj_base_mid {D : ℕ} {i : Fin 5} {x : MidVertex D}
    (h : ((hkpGraph D).graphPower 2).Adj (.base i) (.mid x)) :
    (hkpGraph D).Adj (.base i) (.mid x) := by
  rcases (graphPower_two_adj_iff.mp h).2 with hadj | ⟨w, hiw, hwx⟩
  · exact hadj
  · cases w with
    | base j => exact (hkpGraph_adj_base_base i j hiw).elim
    | mid y => exact (hkpGraph_adj_mid_mid y x hwx).elim
    | bridge b => exact (hkpGraph_adj_base_bridge i b hiw).elim

private lemma exists_other_endpoint {D : ℕ} {b : BridgeVertex D} {u : MidVertex D}
    (h : u = b.fst ∨ u = b.snd) :
    ∃ w : MidVertex D, u.edge.Disjoint w.edge ∧ ∀ z, z = b.fst ∨ z = b.snd → z = u ∨ z = w := by
  rcases h with rfl | rfl
  · exact ⟨b.snd, b.disjoint, fun _ hz ↦ hz⟩
  · exact ⟨b.fst, b.disjoint.symm, fun _ hz ↦ hz.symm⟩

private lemma bridge_clique_common_endpoint {D : ℕ} {C : Finset (HKPVertex D)}
    (hC : ((hkpGraph D).graphPower 2).IsClique (C : Set (HKPVertex D)))
    {S_bridge : Finset (BridgeVertex D)}
    (hS : ∀ b ∈ S_bridge, HKPVertex.bridge b ∈ C)
    {b₀ : BridgeVertex D} (hb₀ : b₀ ∈ S_bridge) :
    S_bridge ⊆ bridgesAt D b₀.fst ∨ S_bridge ⊆ bridgesAt D b₀.snd := by
  by_contra hnot
  rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
  rcases hnot with ⟨⟨b₁, hb₁, hb₁_not⟩, ⟨b₂, hb₂, hb₂_not⟩⟩
  simp only [bridgesAt, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hb₁_not hb₂_not
  have hne₁ : b₀ ≠ b₁ := fun h ↦ hb₁_not.1 (congrArg BridgeVertex.fst h)
  have hne₂ : b₀ ≠ b₂ := fun h ↦ hb₂_not.2 (congrArg BridgeVertex.snd h)
  obtain ⟨z₁, hz₁₀, hz₁₁⟩ := hkpGraph_sq_adj_bridge_bridge
    (hC (hS b₀ hb₀) (hS b₁ hb₁) fun h ↦ hne₁ (HKPVertex.bridge.inj h))
  obtain ⟨z₂, hz₂₀, hz₂₂⟩ := hkpGraph_sq_adj_bridge_bridge
    (hC (hS b₀ hb₀) (hS b₂ hb₂) fun h ↦ hne₂ (HKPVertex.bridge.inj h))
  have hb₁_snd : b₀.snd = b₁.fst ∨ b₀.snd = b₁.snd := by
    rcases hz₁₀ with rfl | rfl
    · exact (hz₁₁.elim hb₁_not.1 hb₁_not.2).elim
    · exact hz₁₁
  have hb₂_fst : b₀.fst = b₂.fst ∨ b₀.fst = b₂.snd := by
    rcases hz₂₀ with rfl | rfl
    · exact hz₂₂
    · exact (hz₂₂.elim hb₂_not.1 hb₂_not.2).elim
  have hne₁₂ : b₁ ≠ b₂ := fun h ↦ (h ▸ hb₂_fst).elim hb₁_not.1 hb₁_not.2
  obtain ⟨w₁, hd₁, hw₁⟩ := exists_other_endpoint hb₁_snd
  obtain ⟨w₂, hd₂, hw₂⟩ := exists_other_endpoint hb₂_fst
  obtain ⟨z, hz₁, hz₂⟩ := hkpGraph_sq_adj_bridge_bridge
    (hC (hS b₁ hb₁) (hS b₂ hb₂) fun h ↦ hne₁₂ (HKPVertex.bridge.inj h))
  have hzw₁ : z = w₁ := (hw₁ z hz₁).resolve_left fun h ↦ (h ▸ hz₂).elim hb₂_not.1 hb₂_not.2
  have hzw₂ : z = w₂ := (hw₂ z hz₂).resolve_left fun h ↦ (h ▸ hz₁).elim hb₁_not.1 hb₁_not.2
  have hw : w₂ = w₁ := hzw₂.symm.trans hzw₁
  exact not_three_disjoint_k5Edge b₀.disjoint (hw ▸ hd₂) hd₁

/-- For $D \ge 8$, the clique number of `(hkpGraph D).graphPower 2` is exactly
$\lfloor \frac{5}{2} D \rfloor$. -/
theorem hkpGraph_cliqueNum_graphPower_two_eq {D : ℕ} (hD : 8 ≤ D) :
    ((hkpGraph D).graphPower 2).cliqueNum = 5 * D / 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC⟩ := ((hkpGraph D).graphPower 2).exists_isNClique_cliqueNum
    rw [← hC.card_eq]
    let S_base : Finset (Fin 5) := Finset.univ.filter fun i ↦ HKPVertex.base i ∈ C
    let S_mid : Finset (MidVertex D) := Finset.univ.filter fun x ↦ HKPVertex.mid x ∈ C
    let S_bridge : Finset (BridgeVertex D) := Finset.univ.filter fun b ↦ HKPVertex.bridge b ∈ C
    have hpart : #C = #S_base + #S_mid + #S_bridge := by
      have hunion : C = (S_base.image HKPVertex.base ∪ S_mid.image HKPVertex.mid) ∪
          S_bridge.image HKPVertex.bridge := by
        ext v
        simp only [Finset.mem_union, Finset.mem_image, S_base, S_mid, S_bridge,
          Finset.mem_filter, Finset.mem_univ, true_and]
        cases v <;> simp
      have hd1 : Disjoint (S_base.image HKPVertex.base) (S_mid.image HKPVertex.mid) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨x, _, h⟩; cases h
      have hd2 : Disjoint (S_base.image HKPVertex.base ∪ S_mid.image HKPVertex.mid)
          (S_bridge.image HKPVertex.bridge) := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv2 with ⟨b, _, rfl⟩
        rcases Finset.mem_union.mp hv1 with hv | hv
        · rcases Finset.mem_image.mp hv with ⟨i, _, h⟩; cases h
        · rcases Finset.mem_image.mp hv with ⟨x, _, h⟩; cases h
      rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_image_of_injective _ (fun _ _ h ↦ HKPVertex.base.inj h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ HKPVertex.mid.inj h),
        Finset.card_image_of_injective _ (fun _ _ h ↦ HKPVertex.bridge.inj h)]
    have hbase_le : #S_base ≤ 5 := (Finset.card_le_univ S_base).trans (by simp)
    rw [hpart]
    rcases S_bridge.eq_empty_or_nonempty with hbr_empty | ⟨b₀, hb₀⟩
    · rcases S_base.eq_empty_or_nonempty with hba_empty | ⟨i₀, hi₀⟩
      · have hmid_le : #S_mid ≤ 5 * D / 2 := by
          rw [← card_hkpClique D, hkpClique_def,
            Finset.card_image_of_injective _ fun _ _ h ↦ HKPVertex.mid.inj h]
          exact Finset.card_le_univ S_mid
        rw [hbr_empty, hba_empty]; simp only [Finset.card_empty, zero_add, add_zero]; exact hmid_le
      · have hmid_le : #S_mid ≤ D := by
          have hsub : S_mid.image HKPVertex.mid ⊆ (hkpGraph D).neighborFinset (.base i₀) := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
            rw [mem_neighborFinset]
            exact hkpGraph_sq_adj_base_mid (hC.isClique
              (Finset.mem_filter.mp hi₀).2 (Finset.mem_filter.mp hx).2 fun h ↦ by cases h)
          have hcard : #S_mid ≤ #((hkpGraph D).neighborFinset (.base i₀)) :=
            (Finset.card_image_of_injective S_mid fun _ _ h ↦ HKPVertex.mid.inj h).symm.trans_le
              (Finset.card_le_card hsub)
          rw [card_neighborFinset_eq_degree] at hcard
          exact hcard.trans (hkpGraph_degree_base_le D i₀)
        rw [hbr_empty]; simp only [Finset.card_empty, add_zero]; omega
    · have hmid_le : #S_mid ≤ 2 := by
        have hsub : S_mid ⊆ {b₀.fst, b₀.snd} := fun z hz ↦ by
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact hkpGraph_sq_adj_bridge_mid (hC.isClique
            (Finset.mem_filter.mp hb₀).2 (Finset.mem_filter.mp hz).2 fun h ↦ by cases h)
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hbr_le : #S_bridge ≤ 3 * (D / 4) + D % 4 := by
        rcases bridge_clique_common_endpoint hC.isClique
          (fun b hb ↦ (Finset.mem_filter.mp hb).2) hb₀ with hsub | hsub
        · exact (Finset.card_le_card hsub).trans (card_bridgesAt_le D b₀.fst)
        · exact (Finset.card_le_card hsub).trans (card_bridgesAt_le D b₀.snd)
      omega
  · rw [← card_hkpClique D]
    exact (hkpGraph_isClique_graphPower_two_hkpClique D).card_le_cliqueNum

end Papers.arxiv_2311_02914
