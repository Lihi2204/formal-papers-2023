module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirou Qiu, Chen Chen, Madhav V. Marathe, S.
   S. Ravi, Daniel J. Rosenkrantz, Richard E. Stearns, Anil Vullikanti, "Finding Nontrivial
   Minimum Fixed Points in Discrete Dynamical Systems", arXiv:2301.04090,
   https://arxiv.org/abs/2301.04090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2301_04090.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abstract MVC-to-`NMIN-FPE` Reduction and Gap Inequality (Theorem 4.1)

This module contains the graph-theoretic core of Theorem 4.1 (`thm:hard-to-approx`,
`main.tex:338-413`):
- Isomorphism transport for `ThreshSyDS` fixed points and bipartiteness.
- The bipartite reduction graph `inapproxGraph G β` and threshold SyDS `inapproxSyDS G β k` built
  from any finite simple graph `G` (`main.tex:349-360`).
- Bipartiteness (`inapproxGraph_isBipartite`) and vertex count (`card_inapproxVertex`).
- Forward fixed point of Hamming weight `|E(G)| + |S| + 1` (`inapproxSyDS_has_small_fp_of_vc`).
- **Claim 3.1.1** (`claim_3_1_1`, `claim:y_must_one`, `main.tex:373-376`).
- **Claim 3.1.2** (`claim_3_1_2`, `main.tex:378-383`).
- Real-exponent gap inequality `n_S ^ (1 - ε) * α < β` (`inapprox_gap_lt`, `main.tex:384-406`).
-/

public section

namespace Papers.arxiv_2301_04090

/-! ### Isomorphism Transport for `ThreshSyDS` -/

/-- Isomorphic simple graphs preserve bipartiteness. -/
theorem SimpleGraph.isBipartite_of_equiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (hadj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (hH : H.IsBipartite) :
    G.IsBipartite := by
  obtain ⟨c⟩ := hH
  exact ⟨SimpleGraph.Coloring.mk (fun v => c (e v)) fun h => c.valid ((hadj _ _).1 h)⟩

section Iso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Transport of `activeCount` across a graph isomorphism `e : V ≃ W`. -/
theorem ThreshSyDS.activeCount_equiv {S : ThreshSyDS V} {T : ThreshSyDS W}
    [DecidableRel S.graph.Adj] [DecidableRel T.graph.Adj]
    (e : V ≃ W) (hadj : ∀ u v, S.graph.Adj u v ↔ T.graph.Adj (e u) (e v))
    (C : W → Bool) (v : V) :
    S.activeCount (C ∘ e) v = T.activeCount C (e v) := by
  rw [ThreshSyDS.activeCount_eq_card_filter, ThreshSyDS.activeCount_eq_card_filter]
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, ThreshSyDS.mem_closedNbhd, Function.comp_apply] at hu ⊢
    refine ⟨?_, hu.2⟩
    rcases hu.1 with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ((hadj u v).1 h)
  · intro _ _ _ _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, ThreshSyDS.mem_closedNbhd] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_filter, ThreshSyDS.mem_closedNbhd, Function.comp_apply,
      e.apply_symm_apply]
    refine ⟨?_, hw.2⟩
    rcases hw.1 with rfl | h
    · exact Or.inl (e.symm_apply_apply v)
    · exact Or.inr ((hadj _ _).2 (by simpa [e.apply_symm_apply] using h))

/-- Isomorphic `ThreshSyDS` systems have the same fixed points under composition with `e`. -/
theorem ThreshSyDS.isFixedPoint_comp_equiv_iff {S : ThreshSyDS V} {T : ThreshSyDS W}
    [DecidableRel S.graph.Adj] [DecidableRel T.graph.Adj]
    (e : V ≃ W) (hadj : ∀ u v, S.graph.Adj u v ↔ T.graph.Adj (e u) (e v))
    (hthr : ∀ v, S.threshold v = T.threshold (e v)) (C : W → Bool) :
    S.IsFixedPoint (C ∘ e) ↔ T.IsFixedPoint C := by
  rw [ThreshSyDS.isFixedPoint_iff, ThreshSyDS.isFixedPoint_iff]
  constructor
  · intro h w
    have := h (e.symm w)
    rw [Function.comp_apply, e.apply_symm_apply, hthr, e.apply_symm_apply,
      ThreshSyDS.activeCount_equiv e hadj, e.apply_symm_apply] at this
    exact this
  · intro h v
    rw [Function.comp_apply, hthr, ThreshSyDS.activeCount_equiv e hadj]
    exact h (e v)

/-- Isomorphic `ThreshSyDS` systems preserve nontrivial fixed points. -/
theorem ThreshSyDS.isNontrivialFixedPoint_comp_equiv_iff {S : ThreshSyDS V} {T : ThreshSyDS W}
    [DecidableRel S.graph.Adj] [DecidableRel T.graph.Adj]
    (e : V ≃ W) (hadj : ∀ u v, S.graph.Adj u v ↔ T.graph.Adj (e u) (e v))
    (hthr : ∀ v, S.threshold v = T.threshold (e v)) (C : W → Bool) :
    S.IsNontrivialFixedPoint (C ∘ e) ↔ T.IsNontrivialFixedPoint C := by
  simp only [ThreshSyDS.isNontrivialFixedPoint_iff, isNontrivial_iff_one_le,
    hammingWeight_comp_equiv, ThreshSyDS.isFixedPoint_comp_equiv_iff e hadj hthr]

end Iso

/-! ### Abstract MVC-to-`NMIN-FPE` Reduction (`main.tex:349-409`) -/

/-- The five vertex classes `X ∪ Y ∪ {w, z} ∪ R` of the bipartite reduction graph `G_S`
(`main.tex:351-353`). -/
inductive InapproxVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℕ) where
  /-- Vertex `x_u ∈ X` corresponding to `u ∈ V(G)`. -/
  | x (u : V)
  /-- Vertex `y_e ∈ Y` corresponding to edge `e ∈ E(G)`. -/
  | y (e : {e : Sym2 V // e ∈ G.edgeFinset})
  /-- Auxiliary vertex `w` adjacent to all `X` and to `r_0`. -/
  | w
  /-- Auxiliary vertex `z` adjacent to all `Y`. -/
  | z
  /-- Path vertex `r_i ∈ R` for `0 ≤ i < β`. -/
  | r (i : Fin β)

section AbstractReduction

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℕ)

/-- Equivalence witnessing finiteness and decidable equality of `InapproxVertex G β`. -/
@[expose]
def inapproxVertexEquiv :
    InapproxVertex G β ≃ V ⊕ {e : Sym2 V // e ∈ G.edgeFinset} ⊕ Bool ⊕ Fin β where
  toFun
    | .x u => Sum.inl u
    | .y e => Sum.inr (Sum.inl e)
    | .w => Sum.inr (Sum.inr (Sum.inl false))
    | .z => Sum.inr (Sum.inr (Sum.inl true))
    | .r i => Sum.inr (Sum.inr (Sum.inr i))
  invFun
    | Sum.inl u => .x u
    | Sum.inr (Sum.inl e) => .y e
    | Sum.inr (Sum.inr (Sum.inl false)) => .w
    | Sum.inr (Sum.inr (Sum.inl true)) => .z
    | Sum.inr (Sum.inr (Sum.inr i)) => .r i
  left_inv a := by cases a <;> rfl
  right_inv b := by
    rcases b with u | e | b | i
    · rfl
    · rfl
    · cases b <;> rfl
    · rfl

instance instDecidableEqInapproxVertex : DecidableEq (InapproxVertex G β) :=
  (inapproxVertexEquiv G β).decidableEq

instance instFintypeInapproxVertex : Fintype (InapproxVertex G β) :=
  Fintype.ofEquiv _ (inapproxVertexEquiv G β).symm

/-- Exact vertex count `n_S = n_M + m_M + β + 2` (`main.tex:360`). -/
theorem card_inapproxVertex :
    Fintype.card (InapproxVertex G β) = Fintype.card V + G.edgeFinset.card + β + 2 := by
  rw [Fintype.card_congr (inapproxVertexEquiv G β)]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Adjacency predicate for the bipartite reduction graph `G_S` (`main.tex:355`). -/
@[expose]
def inapproxAdj : InapproxVertex G β → InapproxVertex G β → Prop
  | .x u, .y e => u ∈ e.1
  | .y e, .x u => u ∈ e.1
  | .y _, .z => True
  | .z, .y _ => True
  | .x _, .w => True
  | .w, .x _ => True
  | .r i, .r j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .w, .r i => i.1 = 0
  | .r i, .w => i.1 = 0
  | _, _ => False

/-- Decidability of `inapproxAdj`. -/
instance instDecidableRelInapproxAdj : DecidableRel (inapproxAdj G β) := fun a b => by
  cases a <;> cases b <;> dsimp only [inapproxAdj] <;> infer_instance

/-- The bipartite reduction graph `G_S` (`main.tex:351-355`). -/
@[expose]
def inapproxGraph : SimpleGraph (InapproxVertex G β) where
  Adj := inapproxAdj G β
  symm := ⟨fun a b h => by
    cases a <;> cases b <;> simp only [inapproxAdj] at h ⊢
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun a h => by cases a <;> simp only [inapproxAdj] at h; omega⟩

instance instDecidableRelInapproxGraphAdj : DecidableRel (inapproxGraph G β).Adj :=
  instDecidableRelInapproxAdj G β

/-- Characterization of adjacency in `inapproxGraph G β`. -/
theorem inapproxGraph_adj_iff (a b : InapproxVertex G β) :
    (inapproxGraph G β).Adj a b ↔
      (∃ u e, (a = .x u ∧ b = .y e ∨ a = .y e ∧ b = .x u) ∧ u ∈ e.1) ∨
      (∃ e, a = .y e ∧ b = .z ∨ a = .z ∧ b = .y e) ∨
      (∃ u, a = .x u ∧ b = .w ∨ a = .w ∧ b = .x u) ∨
      (∃ i j, a = .r i ∧ b = .r j ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)) ∨
      (∃ i, (a = .w ∧ b = .r i ∨ a = .r i ∧ b = .w) ∧ i.1 = 0) := by
  cases a <;> cases b <;> simp [-Subtype.exists, inapproxGraph, inapproxAdj]

/-- The reduction graph `G_S` is always bipartite (`main.tex:360`). -/
theorem inapproxGraph_isBipartite : (inapproxGraph G β).IsBipartite := by
  let col : InapproxVertex G β → Fin 2
    | .x _ => 0
    | .y _ => 1
    | .w => 1
    | .z => 0
    | .r i => ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨SimpleGraph.Coloring.mk col fun {a b} h => ?_⟩
  cases a <;> cases b <;> simp only [inapproxGraph, inapproxAdj] at h
  all_goals intro heq; have hval := congrArg Fin.val heq; dsimp only [col] at hval; omega

/-- The threshold SyDS `S = (G_S, τ)` of the MVC reduction (`main.tex:357`). -/
@[expose]
def inapproxSyDS (k : ℕ) : ThreshSyDS (InapproxVertex G β) where
  graph := inapproxGraph G β
  threshold
    | .x u => G.degree u + 1
    | .y _ => 3
    | .w => k + 1
    | .z => G.edgeFinset.card + 1
    | .r _ => 1

instance instDecidableRelInapproxSyDSAdj (k : ℕ) : DecidableRel (inapproxSyDS G β k).graph.Adj :=
  instDecidableRelInapproxAdj G β

/-- Threshold of `x_u` in `inapproxSyDS G β k` is `deg(u) + 1`. -/
theorem inapproxSyDS_threshold_x (k : ℕ) (u : V) :
    (inapproxSyDS G β k).threshold (.x u) = G.degree u + 1 := rfl

/-- Threshold of `y_e` in `inapproxSyDS G β k` is `3`. -/
theorem inapproxSyDS_threshold_y (k : ℕ) (e : {e : Sym2 V // e ∈ G.edgeFinset}) :
    (inapproxSyDS G β k).threshold (.y e) = 3 := rfl

/-- Threshold of `w` in `inapproxSyDS G β k` is `k + 1`. -/
theorem inapproxSyDS_threshold_w (k : ℕ) :
    (inapproxSyDS G β k).threshold .w = k + 1 := rfl

/-- Threshold of `z` in `inapproxSyDS G β k` is `|E(G)| + 1`. -/
theorem inapproxSyDS_threshold_z (k : ℕ) :
    (inapproxSyDS G β k).threshold .z = G.edgeFinset.card + 1 := rfl

/-- Threshold of `r_i` in `inapproxSyDS G β k` is `1`. -/
theorem inapproxSyDS_threshold_r (k : ℕ) (i : Fin β) :
    (inapproxSyDS G β k).threshold (.r i) = 1 := rfl

/-- Helper: every element of `Sym2 V` is of the form `s(u, v)`. -/
private theorem sym2_exists_eq {α : Type*} (e : Sym2 α) : ∃ u v : α, e = s(u, v) :=
  Sym2.ind (fun u v => ⟨u, v, rfl⟩) e

/-- Helper: number of edges in `G.edgeFinset` incident to `u` equals `G.degree u`. -/
private theorem card_incident_edges (u : V) :
    (Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1).card =
      G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun e he => (Finset.mem_filter.1 he).2.other)
    ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_neighborFinset]
    have hmem : e.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.1 e.2
    have heq : s(u, he.other) = e.1 := Sym2.other_spec he
    rw [← heq] at hmem
    exact G.mem_edgeSet.1 hmem
  · intro e₁ he₁ e₂ he₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    apply Subtype.ext
    rw [← Sym2.other_spec he₁, ← Sym2.other_spec he₂, h]
  · intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    have he : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hv
    refine ⟨⟨s(u, v), he⟩, by simp, ?_⟩
    have hspec : s(u, (Sym2.mem_mk_left u v).other) = s(u, v) :=
      Sym2.other_spec (Sym2.mem_mk_left u v)
    rw [Sym2.eq_iff] at hspec
    rcases hspec with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd h1 (G.ne_of_adj hv)

/-- Closed neighborhood of `x_u` in `inapproxSyDS` has size `G.degree u + 2`. -/
private theorem card_closedNbhd_x (k : ℕ) (u : V) :
    ((inapproxSyDS G β k).closedNbhd (.x u)).card = G.degree u + 2 := by
  have h1 : (inapproxSyDS G β k).closedNbhd (.x u) =
      insert (.x u) (insert .w ((Finset.univ.filter
        fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1).image InapproxVertex.y)) := by
    ext a
    cases a <;> simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj]
  rw [h1, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h => by injection h), card_incident_edges]

/-- Closed neighborhood of `y_e` for `e = s(u, v)` consists of `{y_e, z, x_u, x_v}`. -/
private theorem closedNbhd_y_eq (k : ℕ) (e : {e : Sym2 V // e ∈ G.edgeFinset})
    {u v : V} (he : e.1 = s(u, v)) :
    (inapproxSyDS G β k).closedNbhd (.y e) =
      ({.y e, .z, .x u, .x v} : Finset (InapproxVertex G β)) := by
  ext a
  cases a <;> simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, he]

/-- Closed neighborhood of `z` consists of `{z} ∪ Y`. -/
private theorem closedNbhd_z_eq (k : ℕ) :
    (inapproxSyDS G β k).closedNbhd .z =
      insert .z (Finset.univ.image (InapproxVertex.y (G := G) (β := β))) := by
  ext a
  cases a <;> simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj]

/-- All-ones is always a nontrivial fixed point of `inapproxSyDS G β k` whenever `k ≤ |V| + 1`
and `β ≥ 1`. -/
theorem inapproxSyDS_allOnes_isNontrivialFixedPoint {k : ℕ} (hk : k ≤ Fintype.card V + 1)
    (hβ : 1 ≤ β) :
    (inapproxSyDS G β k).IsNontrivialFixedPoint (fun _ => true) := by
  refine ⟨?_, ?_⟩
  · rw [ThreshSyDS.isFixedPoint_iff]
    intro a
    simp only [true_iff, ThreshSyDS.activeCount_eq_card_filter, Finset.filter_true]
    cases a with
    | x u =>
      rw [card_closedNbhd_x]
      dsimp only [inapproxSyDS]
      omega
    | y e =>
      obtain ⟨u, v, he⟩ := sym2_exists_eq e.1
      have huv : u ≠ v := G.ne_of_adj (SimpleGraph.mem_edgeFinset.1 (he ▸ e.2))
      rw [closedNbhd_y_eq G β k e he]
      have hcard : ({.y e, .z, .x u, .x v} : Finset (InapproxVertex G β)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
      rw [hcard]
      dsimp only [inapproxSyDS]
      omega
    | w =>
      have hsub : (Finset.univ.image (InapproxVertex.x (G := G) (β := β))) ⊆
          (inapproxSyDS G β k).closedNbhd .w := by
        intro a ha
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
        obtain ⟨u, rfl⟩ := ha
        simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj]
      have hsub2 : insert (InapproxVertex.w (G := G) (β := β))
          (Finset.univ.image InapproxVertex.x) ⊆ (inapproxSyDS G β k).closedNbhd .w := by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | h
        · simp [ThreshSyDS.mem_closedNbhd]
        · exact hsub h
      have hr0 : (InapproxVertex.r (G := G) ⟨0, hβ⟩) ∈ (inapproxSyDS G β k).closedNbhd .w := by
        simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj]
      have hsub3 : insert (InapproxVertex.r (G := G) ⟨0, hβ⟩)
          (insert (InapproxVertex.w (G := G) (β := β)) (Finset.univ.image InapproxVertex.x)) ⊆
          (inapproxSyDS G β k).closedNbhd .w := by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | h
        · exact hr0
        · exact hsub2 (Finset.mem_insert.2 h)
      have hle3 := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ] at hle3
      rw [inapproxSyDS_threshold_w]
      omega
    | z =>
      rw [closedNbhd_z_eq, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ,
        Fintype.card_coe, inapproxSyDS_threshold_z]
    | r i =>
      have hmem : InapproxVertex.r (G := G) i ∈ (inapproxSyDS G β k).closedNbhd (.r i) := by
        simp [ThreshSyDS.mem_closedNbhd]
      rw [inapproxSyDS_threshold_r]
      exact Finset.one_le_card.2 ⟨_, hmem⟩
  · rw [isNontrivial_iff_exists]
    exact ⟨.z, rfl⟩

/-- **Forward direction of Theorem 4.1 (`main.tex:363-369`)**: if `S` is a vertex cover of `G`
with `S.card ≤ k`, then `inapproxSyDS G β k` admits a nontrivial fixed point of Hamming weight
`G.edgeFinset.card + S.card + 1`. -/
theorem inapproxSyDS_has_small_fp_of_vc {k : ℕ} {S : Finset V}
    (hvc : G.IsVertexCover (S : Set V)) (hcard : S.card ≤ k) :
    ∃ C, (inapproxSyDS G β k).IsNontrivialFixedPoint C ∧
      hammingWeight C = G.edgeFinset.card + S.card + 1 := by
  let C : InapproxVertex G β → Bool
    | .x u => decide (u ∈ S)
    | .y _ => true
    | .w => false
    | .z => true
    | .r _ => false
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · rw [ThreshSyDS.isFixedPoint_iff]
    intro a
    cases a with
    | x u =>
      have hfilt : ((inapproxSyDS G β k).closedNbhd (.x u)).filter (fun a => C a = true) =
          (if u ∈ S then insert (.x u) else id)
            ((Finset.univ.filter fun e : {e : Sym2 V // e ∈ G.edgeFinset} => u ∈ e.1).image
              InapproxVertex.y) := by
        split_ifs with hu
        · ext a
          cases a with
          | x u' =>
            by_cases h : u' = u <;>
              simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, C, h, hu]
          | _ => simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, C]
        · ext a
          cases a with
          | x u' =>
            by_cases h : u' = u <;>
              simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, C, h, hu]
          | _ => simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, C]
      rw [ThreshSyDS.activeCount_eq_card_filter]
      dsimp only [C]
      rw [inapproxSyDS_threshold_x, hfilt]
      split_ifs with hu
      · rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (fun _ _ h => by injection h), card_incident_edges]
        simp [hu]
      · rw [id_eq, Finset.card_image_of_injective _ (fun _ _ h => by injection h),
          card_incident_edges]
        simp [hu]
    | y e =>
      obtain ⟨u, v, he⟩ := sym2_exists_eq e.1
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.1 (he ▸ e.2)
      have hcov : u ∈ S ∨ v ∈ S := hvc hadj
      rw [ThreshSyDS.activeCount_eq_card_filter]
      dsimp only [C]
      rw [inapproxSyDS_threshold_y, closedNbhd_y_eq G β k e he]
      simp only [true_iff]
      rcases hcov with hu | hv
      · have hsub : ({.y e, .z, .x u} : Finset (InapproxVertex G β)) ⊆
            ({.y e, .z, .x u, .x v} : Finset (InapproxVertex G β)).filter
              (fun a => C a = true) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          rcases ha with rfl | rfl | rfl <;> simp [C, hu]
        have h3 : ({.y e, .z, .x u} : Finset (InapproxVertex G β)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_singleton]
        exact h3 ▸ Finset.card_le_card hsub
      · have hsub : ({.y e, .z, .x v} : Finset (InapproxVertex G β)) ⊆
            ({.y e, .z, .x u, .x v} : Finset (InapproxVertex G β)).filter
              (fun a => C a = true) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          rcases ha with rfl | rfl | rfl <;> simp [C, hv]
        have h3 : ({.y e, .z, .x v} : Finset (InapproxVertex G β)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
            Finset.card_singleton]
        exact h3 ▸ Finset.card_le_card hsub
    | w =>
      have hfilt : ((inapproxSyDS G β k).closedNbhd .w).filter (fun a => C a = true) =
          S.image InapproxVertex.x := by
        ext a
        cases a <;> simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, C]
      rw [ThreshSyDS.activeCount_eq_card_filter]
      dsimp only [C]
      rw [inapproxSyDS_threshold_w, hfilt,
        Finset.card_image_of_injective _ (fun _ _ h => by injection h)]
      simp only [Bool.false_eq_true, false_iff, not_le]
      omega
    | z =>
      have hfilt : ((inapproxSyDS G β k).closedNbhd .z).filter (fun a => C a = true) =
          insert .z (Finset.univ.image InapproxVertex.y) := by
        ext a
        cases a <;> simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, C]
      rw [ThreshSyDS.activeCount_eq_card_filter]
      dsimp only [C]
      rw [inapproxSyDS_threshold_z, hfilt, Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ,
        Fintype.card_coe]
      simp
    | r i =>
      have hfilt : ((inapproxSyDS G β k).closedNbhd (.r i)).filter (fun a => C a = true) = ∅ := by
        ext a
        cases a <;> simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, C]
      rw [ThreshSyDS.activeCount_eq_card_filter]
      dsimp only [C]
      rw [inapproxSyDS_threshold_r, hfilt]
      simp
  · rw [isNontrivial_iff_exists]
    exact ⟨.z, rfl⟩
  · have hfilt : (Finset.univ.filter fun a : InapproxVertex G β => C a = true) =
        insert .z ((Finset.univ.image InapproxVertex.y) ∪ (S.image InapproxVertex.x)) := by
      ext a
      cases a <;> simp [C]
    rw [hammingWeight_eq_card_filter]
    rw [hfilt, Finset.card_insert_of_notMem (by simp),
      Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun a ha hb => by
        simp only [Finset.mem_image] at ha hb
        obtain ⟨_, _, rfl⟩ := ha
        obtain ⟨_, _, h⟩ := hb
        cases h),
      Finset.card_image_of_injective _ (fun _ _ h => by injection h),
      Finset.card_image_of_injective _ (fun _ _ h => by injection h),
      Finset.card_univ, Fintype.card_coe]

/-- **Claim 3.1.1 (`claim:y_must_one`, `main.tex:373-376`)**: assuming `G` is connected with at
least one edge, under any fixed point `C` of `inapproxSyDS G β k` with `C .w = false`, there
exists a state-`1` vertex in `X ∪ Y ∪ {z}` iff every `y_e ∈ Y` has state `1`. -/
theorem claim_3_1_1 {k : ℕ} (hconn : G.Connected) (hedge : Nonempty {e // e ∈ G.edgeFinset})
    {C : InapproxVertex G β → Bool} (hfp : (inapproxSyDS G β k).IsFixedPoint C)
    (hw : C .w = false) :
    ((∃ u, C (.x u) = true) ∨ (∃ e, C (.y e) = true) ∨ C .z = true) ↔
      ∀ e : {e // e ∈ G.edgeFinset}, C (.y e) = true := by
  rw [ThreshSyDS.isFixedPoint_iff] at hfp
  constructor
  · intro hex
    by_contra hnotall
    push Not at hnotall
    obtain ⟨e₀, he₀⟩ := hnotall
    have he₀f : C (.y e₀) = false := Bool.eq_false_iff.2 he₀
    -- Step 1: `z` must be `false` because `y_{e₀}` is `false` in `N(z)`.
    have hz : C .z = false := by
      by_contra hzt
      have hzt' : C .z = true := Bool.eq_true_of_not_eq_false hzt
      have hle := (hfp .z).1 hzt'
      rw [inapproxSyDS_threshold_z] at hle
      rw [ThreshSyDS.activeCount_eq_card_filter] at hle
      have hss : ((inapproxSyDS G β k).closedNbhd .z).filter (fun a => C a = true) ⊂
          (inapproxSyDS G β k).closedNbhd .z := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨.y e₀, ?_, ?_⟩
        · simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj]
        · simp [he₀f]
      have hlt := Finset.card_lt_card hss
      have hcard_z : ((inapproxSyDS G β k).closedNbhd .z).card = G.edgeFinset.card + 1 := by
        rw [closedNbhd_z_eq, Finset.card_insert_of_notMem (by simp),
          Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ,
          Fintype.card_coe]
      rw [hcard_z] at hlt
      omega
    -- Step 2: if any `y_e` is `false`, both of its endpoints in `X` are `false`.
    have hx_of_y : ∀ e : {e // e ∈ G.edgeFinset}, C (.y e) = false →
        ∀ u, u ∈ e.1 → C (.x u) = false := by
      intro e hef u hu
      by_contra hxt
      have hxt' : C (.x u) = true := Bool.eq_true_of_not_eq_false hxt
      have hle := (hfp (.x u)).1 hxt'
      rw [inapproxSyDS_threshold_x] at hle
      rw [ThreshSyDS.activeCount_eq_card_filter] at hle
      have hsub : ((inapproxSyDS G β k).closedNbhd (.x u)).filter (fun a => C a = true) ⊆
          (((inapproxSyDS G β k).closedNbhd (.x u)).erase .w).erase (.y e) := by
        intro a ha
        simp only [Finset.mem_filter] at ha
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, ha.1⟩⟩
        · rintro rfl; simp [hef] at ha
        · rintro rfl; simp [hw] at ha
      have hwmem : InapproxVertex.w (G := G) (β := β) ∈ (inapproxSyDS G β k).closedNbhd (.x u) := by
        simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj]
      have hymem : InapproxVertex.y e ∈ ((inapproxSyDS G β k).closedNbhd (.x u)).erase .w := by
        refine Finset.mem_erase.2 ⟨by simp, ?_⟩
        simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj, hu]
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hymem, Finset.card_erase_of_mem hwmem,
        card_closedNbhd_x] at hcard
      omega
    -- Step 3: if `x_u` is `false` (and `z` is `false`), every incident `y_e` is `false`.
    have hy_of_x : ∀ e : {e // e ∈ G.edgeFinset}, ∀ u, u ∈ e.1 →
        C (.x u) = false → C (.y e) = false := by
      intro e u hu hxu
      by_contra hyt
      have hyt' : C (.y e) = true := Bool.eq_true_of_not_eq_false hyt
      have hle := (hfp (.y e)).1 hyt'
      rw [inapproxSyDS_threshold_y] at hle
      rw [ThreshSyDS.activeCount_eq_card_filter] at hle
      obtain ⟨a, b, he⟩ := sym2_exists_eq e.1
      have hu_ab : u = a ∨ u = b := by
        rw [he, Sym2.mem_iff] at hu
        exact hu
      rw [closedNbhd_y_eq G β k e he] at hle
      have hcard2 : (({.y e, .z, .x a, .x b} : Finset (InapproxVertex G β)).filter
          (fun p => C p = true)).card ≤ 2 := by
        rcases hu_ab with rfl | rfl
        · have hsub : (({.y e, .z, .x u, .x b} : Finset (InapproxVertex G β)).filter
              (fun p => C p = true)) ⊆ {.y e, .x b} := by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
            rcases hp.1 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · simp [hz] at hp
            · simp [hxu] at hp
            · exact Or.inr rfl
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        · have hsub : (({.y e, .z, .x a, .x u} : Finset (InapproxVertex G β)).filter
              (fun p => C p = true)) ⊆ {.y e, .x a} := by
            intro p hp
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
            rcases hp.1 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · simp [hz] at hp
            · exact Or.inr rfl
            · simp [hxu] at hp
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    -- Step 4: by connectedness of `G`, propagate `false` across all vertices `X` and edges `Y`.
    obtain ⟨u₀, v₀, he₀eq⟩ := sym2_exists_eq e₀.1
    have hu₀ : C (.x u₀) = false := hx_of_y e₀ he₀f u₀ (by rw [he₀eq]; simp)
    have hstep : ∀ {p q : V}, G.Adj p q → C (.x p) = false → C (.x q) = false := by
      intro p q hpq hxp
      have he : s(p, q) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 hpq
      have hy := hy_of_x ⟨s(p, q), he⟩ p (by simp) hxp
      exact hx_of_y ⟨s(p, q), he⟩ hy q (by simp)
    have hwalk : ∀ {s t : V}, G.Walk s t → C (.x s) = false → C (.x t) = false := by
      intro s t w
      induction w with
      | nil => intro hs; exact hs
      | cons hadj _ ihw => intro hs; exact ihw (hstep hadj hs)
    have hall_x : ∀ u : V, C (.x u) = false := by
      intro u
      obtain ⟨p⟩ := hconn u₀ u
      exact hwalk p hu₀
    have hall_y : ∀ e : {e // e ∈ G.edgeFinset}, C (.y e) = false := by
      intro e
      obtain ⟨a, b, he⟩ := sym2_exists_eq e.1
      exact hy_of_x e a (by rw [he]; simp) (hall_x a)
    rcases hex with ⟨u, hu⟩ | ⟨e, he⟩ | hzt
    · rw [hall_x u] at hu; cases hu
    · rw [hall_y e] at he; cases he
    · rw [hz] at hzt; cases hzt
  · intro hall
    obtain ⟨e⟩ := hedge
    exact Or.inr (Or.inl ⟨e, hall e⟩)

/-- **Claim 3.1.2 (`main.tex:378-383`)**: assuming `G` is connected with at least one edge and
has no vertex cover of size at most `k`, every nontrivial fixed point `C` of `inapproxSyDS G β k`
sets every `r_i ∈ R` to state `1` (hence `β ≤ H(C)`). -/
theorem claim_3_1_2 {k : ℕ} (hconn : G.Connected) (hedge : Nonempty {e // e ∈ G.edgeFinset})
    (hnovc : ∀ S : Finset V, G.IsVertexCover (S : Set V) → k < S.card)
    {C : InapproxVertex G β → Bool} (hnt : (inapproxSyDS G β k).IsNontrivialFixedPoint C) :
    (∀ i : Fin β, C (.r i) = true) ∧ β ≤ hammingWeight C := by
  have hfp := hnt.1
  have hfp_iff := (ThreshSyDS.isFixedPoint_iff _ _).1 hfp
  have hall_r : ∀ i : Fin β, C (.r i) = true := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, hi₀⟩ := hnot
    have hi₀f : C (.r i₀) = false := Bool.eq_false_iff.2 hi₀
    have hnb_false : ∀ i : Fin β, C (.r i) = false → ∀ a : InapproxVertex G β,
        (inapproxGraph G β).Adj a (.r i) → C a = false := by
      intro i hif a hadj
      by_contra hat
      have hat' : C a = true := Bool.eq_true_of_not_eq_false hat
      have hpos : 1 ≤ (inapproxSyDS G β k).activeCount C (.r i) := by
        apply Finset.one_le_card.2
        exact ⟨a, Finset.mem_filter.2 ⟨(ThreshSyDS.mem_closedNbhd _).2 (Or.inr hadj), hat'⟩⟩
      have htrue := (hfp_iff (.r i)).2 hpos
      rw [hif] at htrue
      cases htrue
    have hr_down : ∀ d, ∀ hi : i₀.1 - d < β, C (.r ⟨i₀.1 - d, hi⟩) = false := by
      intro d
      induction d with
      | zero => intro hi; simpa using hi₀f
      | succ d ih =>
        intro hi
        by_cases h0 : i₀.1 ≤ d
        · have heq : i₀.1 - (d + 1) = i₀.1 - d := by omega
          simpa [heq] using ih (by omega)
        · have hprev := ih (by omega)
          apply hnb_false ⟨i₀.1 - d, by omega⟩ hprev
          simp only [inapproxGraph, inapproxAdj]
          left; omega
    have hβpos : 0 < β := lt_of_le_of_lt (Nat.zero_le _) i₀.2
    have hr0 : C (.r ⟨0, hβpos⟩) = false := by
      have := hr_down i₀.1 (by omega)
      simpa using this
    have hall_rf : ∀ i : Fin β, C (.r i) = false := by
      intro ⟨i, hi⟩
      induction i with
      | zero => exact hr0
      | succ i ih =>
        apply hnb_false ⟨i, by omega⟩ (ih (by omega))
        exact Or.inr rfl
    have hw : C .w = false := by
      apply hnb_false ⟨0, hβpos⟩ hr0
      simp only [inapproxGraph, inapproxAdj]
    let S : Finset V := Finset.univ.filter fun u => C (.x u) = true
    have hScard : S.card ≤ k := by
      by_contra hgt
      push Not at hgt
      have hsub : S.image InapproxVertex.x ⊆
          ((inapproxSyDS G β k).closedNbhd .w).filter (fun a => C a = true) := by
        intro a ha
        simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨u, hu, rfl⟩ := ha
        refine Finset.mem_filter.2 ⟨?_, hu⟩
        simp [ThreshSyDS.mem_closedNbhd, inapproxSyDS, inapproxGraph, inapproxAdj]
      have hle : k + 1 ≤ (inapproxSyDS G β k).activeCount C .w := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h)] at h1
        exact (Nat.succ_le_of_lt hgt).trans h1
      have hwt := (hfp_iff .w).2 hle
      rw [hw] at hwt
      cases hwt
    have hnotvc : ¬G.IsVertexCover (S : Set V) := fun hvc => absurd (hnovc S hvc) (not_lt.2 hScard)
    simp only [SimpleGraph.IsVertexCover, Finset.mem_coe, not_forall, not_or] at hnotvc
    obtain ⟨u, v, hadj, huS, hvS⟩ := hnotvc
    have hxu : C (.x u) = false := by simpa [S] using huS
    have hxv : C (.x v) = false := by simpa [S] using hvS
    let e : {e // e ∈ G.edgeFinset} := ⟨s(u, v), SimpleGraph.mem_edgeFinset.2 hadj⟩
    have hye : C (.y e) = false := by
      by_contra hyt
      have hyt' : C (.y e) = true := Bool.eq_true_of_not_eq_false hyt
      have hle := (hfp_iff (.y e)).1 hyt'
      rw [inapproxSyDS_threshold_y] at hle
      rw [ThreshSyDS.activeCount_eq_card_filter] at hle
      rw [closedNbhd_y_eq G β k e rfl] at hle
      have hsub : (({.y e, .z, .x u, .x v} : Finset (InapproxVertex G β)).filter
          (fun a => C a = true)) ⊆ {.y e, .z} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha.1 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp [hxu] at ha
        · simp [hxv] at ha
      have h2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    have hclaim := claim_3_1_1 G β hconn hedge hfp hw
    obtain ⟨a, ha⟩ := (isNontrivial_iff_exists C).1 hnt.2
    cases a with
    | x u' =>
      have := hclaim.1 (Or.inl ⟨u', ha⟩) e
      rw [hye] at this; cases this
    | y e' =>
      have := hclaim.1 (Or.inr (Or.inl ⟨e', ha⟩)) e
      rw [hye] at this; cases this
    | w =>
      rw [hw] at ha; cases ha
    | z =>
      have := hclaim.1 (Or.inr (Or.inr ha)) e
      rw [hye] at this; cases this
    | r i =>
      rw [hall_rf i] at ha; cases ha
  refine ⟨hall_r, ?_⟩
  have hsub : (Finset.univ.image (InapproxVertex.r (G := G))) ⊆
      Finset.univ.filter fun a : InapproxVertex G β => C a = true := by
    intro a ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨i, rfl⟩ := ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hall_r i⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => by injection h), Finset.card_univ,
    Fintype.card_fin] at hle
  exact hle

end AbstractReduction

/-! ### Real-Exponent Gap Inequality (`main.tex:384-406`) -/

/-- **Gap inequality (`main.tex:384-406`)**: for `0 < ε < 1`, `α ≥ 2`, `t = ⌈2 / ε⌉₊`,
`β = α ^ t`, and `n_S = α + β + 1`, we have `n_S ^ (1 - ε) * α < β`. -/
theorem inapprox_gap_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {α : ℕ} (hα : 2 ≤ α) :
    let t := Nat.ceil (2 / ε)
    let β := α ^ t
    let nS := α + β + 1
    ((nS : ℝ) ^ (1 - ε)) * (α : ℝ) < (β : ℝ) := by
  intro t β nS
  have h2ε : (2 : ℝ) < 2 / ε := by
    rw [lt_div_iff₀ hε0]
    linarith
  have ht_real : 2 / ε ≤ (t : ℝ) := Nat.le_ceil (2 / ε)
  have ht3 : 3 ≤ t := by
    have : (2 : ℝ) < (t : ℝ) := h2ε.trans_le ht_real
    have : (2 : ℕ) < t := by exact_mod_cast this
    omega
  have hα1 : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  have hα0 : (0 : ℝ) < (α : ℝ) := by positivity
  have hnS_lt_nat : nS < α ^ (t + 1) := by
    have hpow3 : α ^ 3 ≤ α ^ t := Nat.pow_le_pow_right (by omega) ht3
    have hsq : 4 ≤ α * α := by nlinarith
    have hcube : α ^ 3 = α * (α * α) := by ring
    have hα3 : α + 1 < α ^ 3 := by nlinarith
    have hα_sub : α ^ t ≤ (α - 1) * α ^ t := Nat.le_mul_of_pos_left _ (by omega)
    have hmul : (α - 1) * α ^ t + α ^ t = α ^ (t + 1) := by
      rw [pow_succ']
      have := Nat.sub_add_cancel (show 1 ≤ α by omega)
      calc (α - 1) * α ^ t + α ^ t = (α - 1 + 1) * α ^ t := by ring
        _ = α * α ^ t := by rw [this]
    have : α + 1 < α ^ t := lt_of_lt_of_le hα3 hpow3
    dsimp only [nS, β]
    omega
  have hnS_lt : (nS : ℝ) < (α : ℝ) ^ (t + 1) := by exact_mod_cast hnS_lt_nat
  have h1mε : 0 < 1 - ε := by linarith
  have hpow_lt : (nS : ℝ) ^ (1 - ε) < ((α : ℝ) ^ (t + 1)) ^ (1 - ε) :=
    Real.rpow_lt_rpow (by positivity) hnS_lt h1mε
  calc ((nS : ℝ) ^ (1 - ε)) * (α : ℝ)
      < (((α : ℝ) ^ (t + 1)) ^ (1 - ε)) * (α : ℝ) := by nlinarith
    _ = ((α : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (1 - ε))) * ((α : ℝ) ^ (1 : ℝ)) := by
        rw [← Real.rpow_natCast (α : ℝ) (t + 1), ← Real.rpow_mul hα0.le, Real.rpow_one]
    _ = (α : ℝ) ^ ((((t + 1 : ℕ) : ℝ) * (1 - ε)) + 1) := by
        rw [← Real.rpow_add hα0]
    _ < (α : ℝ) ^ (t : ℝ) := by
        apply Real.rpow_lt_rpow_of_exponent_lt hα1
        have hte : 2 ≤ (t : ℝ) * ε := by
          have := mul_le_mul_of_nonneg_right ht_real hε0.le
          rwa [div_mul_cancel₀ _ hε0.ne'] at this
        push_cast
        nlinarith
    _ = (β : ℝ) := by
        rw [Real.rpow_natCast]
        norm_cast

end Papers.arxiv_2301_04090
