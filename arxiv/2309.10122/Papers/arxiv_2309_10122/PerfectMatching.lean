module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik D. Demaine, Yael Kirkpatrick, Rebecca
   Lin, "Graph Threading", arXiv:2309.10122, https://arxiv.org/abs/2309.10122, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.38. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10122.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Threading: Perfect Threading via Perfect Matching

Formalization of Section 4.1 of *Graph Threading*
(Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`):

- **Lemma 4.1 (`lm:perfect-c1-c4*`)** (`isPerfectLocalThreading_iff_c1_c4Star`): a local threading
  is perfect if and only if it satisfies `(C1)` and `(C*4)`.
- **Auxiliary graph `H`** (`PerfVert`, `perfectGraph`, `phi`): for each edge `uv ∈ E(G)` we create
  `d_{uv} = min(d(u), d(v)) - 2` matched black edges `(u\overline{v}_j, \overline{u}v_j)`, and for
  each vertex `v` we create `d(v) - 2` hub vertices `v_i` joined by blue edges to all stubs
  `u\overline{v}_j` incident to `v`.
- **Claim 4.3 (`clm:perfectthread`)** (`isPerfectLocalThreading_phi`): if `M` is a perfect matching
  in `H`, then `φ(M)` is a perfect local threading of `G`.
- **Claim 4.4 (`clm:perfectthreadreverse`)** (`exists_perfectMatching_phi_eq`): every perfect local
  threading `x` of `G` arises as `φ(M)` for some perfect matching `M` of `H`.
- **Theorem 4.2 (`thm:perfectgtoh`)** (`exists_isPerfectLocalThreading_iff_exists_perfectMatching`,
  `exists_isPerfectThreading_iff_exists_perfectMatching`): `G` has a perfect threading if and only
  if `H` has a perfect matching.
- **Size bounds (`main.tex:576–592`)** (`card_perfVert_le`, `card_edgeFinset_perfectGraph_le`,
  `sum_min_degree_le_of_forest_cover`): `|V(H)| ≤ 2m - 2n + 2mΔ`, `|E(H)| ≤ 2mΔ + nΔ³`, and the
  Chiba–Nishizeki arboricity refinement `∑_{uv ∈ E} min(d(u), d(v)) ≤ 2m k` for any `k`-forest
  cover.
-/

public section

namespace Papers.arxiv_2309_10122

section InvolutionMatching

/-- A fixed-point-free involution `f` on `W` whose orbits are edges of `H` defines a spanning
subgraph of `H` with `M.Adj a b ↔ f a = b`. -/
def subgraphOfInvolution {W : Type*} (H : SimpleGraph W) (f : W → W)
    (hinv : ∀ w, f (f w) = w) (hadj : ∀ w, H.Adj w (f w)) : H.Subgraph where
  verts := Set.univ
  Adj a b := f a = b
  adj_sub h := h ▸ hadj _
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h ↦ by rw [← h, hinv]⟩

/-- Adjacency characterization for `subgraphOfInvolution`. -/
theorem subgraphOfInvolution_adj_iff {W : Type*} (H : SimpleGraph W) (f : W → W)
    (hinv : ∀ w, f (f w) = w) (hadj : ∀ w, H.Adj w (f w)) (a b : W) :
    (subgraphOfInvolution H f hinv hadj).Adj a b ↔ f a = b := by
  rfl

/-- Every involution whose orbits are edges of `H` induces a perfect matching of `H`. -/
theorem subgraphOfInvolution_isPerfectMatching {W : Type*} (H : SimpleGraph W) (f : W → W)
    (hinv : ∀ w, f (f w) = w) (hadj : ∀ w, H.Adj w (f w)) :
    (subgraphOfInvolution H f hinv hadj).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro w
  exact ⟨f w, rfl, fun _ hw ↦ Eq.symm hw⟩

end InvolutionMatching

section PerfectGraphDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Cast an index in `Fin (min a b - 2)` to `Fin (min b a - 2)` preserving its value. -/
def swapMinIdx {a b : ℕ} (j : Fin (min a b - 2)) : Fin (min b a - 2) :=
  ⟨j.val, by have := j.isLt; omega⟩

/-- The underlying natural value of `swapMinIdx j` equals `j.val`. -/
theorem swapMinIdx_val {a b : ℕ} (j : Fin (min a b - 2)) : (swapMinIdx j).val = j.val := by
  rfl

/-- `swapMinIdx` is an involution. -/
theorem swapMinIdx_swapMinIdx {a b : ℕ} (j : Fin (min a b - 2)) :
    swapMinIdx (swapMinIdx j) = j := by
  ext; rfl

/-- Vertex type of the auxiliary graph `H` for perfect threading (Section 4.1, `main.tex:520–522`):
- `hub v i` represents `v_i` (`1 ≤ i ≤ d(v) - 2`, 0-indexed);
- `stub v u h j` represents `u\overline{v}_j` (`1 ≤ j ≤ min(d(u), d(v)) - 2`, 0-indexed), the
  endpoint of the `j`-th edge copy of `uv` adjacent to the hub vertices of `v`. -/
inductive PerfVert : Type _
  | hub (v : V) (i : Fin (G.degree v - 2))
  | stub (v u : V) (h : G.Adj v u) (j : Fin (min (G.degree v) (G.degree u) - 2))

/-- Explicit equivalence between `PerfVert G` and its sigma-sum decomposition. -/
def perfVertEquiv :
    PerfVert G ≃
      ((v : V) × Fin (G.degree v - 2)) ⊕
      ((v : V) × (u : {u : V // G.Adj v u}) × Fin (min (G.degree v) (G.degree u.1) - 2)) where
  toFun
    | .hub v i => Sum.inl ⟨v, i⟩
    | .stub v u h j => Sum.inr ⟨v, ⟨u, h⟩, j⟩
  invFun
    | Sum.inl ⟨v, i⟩ => .hub v i
    | Sum.inr ⟨v, ⟨u, h⟩, j⟩ => .stub v u h j
  left_inv
    | .hub _ _ => rfl
    | .stub _ _ _ _ => rfl
  right_inv
    | Sum.inl ⟨_, _⟩ => rfl
    | Sum.inr ⟨_, ⟨_, _⟩, _⟩ => rfl

/-- Decidable equality on `PerfVert G`. -/
instance instDecidableEqPerfVert [DecidableEq V] : DecidableEq (PerfVert G) :=
  (perfVertEquiv G).decidableEq

/-- `Fintype` instance on `PerfVert G`. -/
noncomputable instance instFintypePerfVert : Fintype (PerfVert G) :=
  Fintype.ofEquiv _ (perfVertEquiv G).symm

/-- Adjacency predicate of the auxiliary graph `H` (Section 4.1):
- **Black edges**: `stub v u h j` is adjacent to `stub u v h.symm j'` whenever `j.val = j'.val`;
- **Blue edges**: `hub v i` is adjacent to `stub v u h j` for all `i`, `u ∈ N(v)`, and `j`. -/
def perfectGraphAdj : PerfVert G → PerfVert G → Prop
  | .hub v _, .stub v' _ _ _ => v = v'
  | .stub v' _ _ _, .hub v _ => v = v'
  | .stub v u _ j, .stub v' u' _ j' => v = u' ∧ u = v' ∧ j.val = j'.val
  | .hub _ _, .hub _ _ => False

/-- The auxiliary graph `H` of Section 4.1 (`main.tex:520–522`). -/
def perfectGraph : SimpleGraph (PerfVert G) where
  Adj := perfectGraphAdj G
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only [perfectGraphAdj] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.2.1.symm, h.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | hub v i => exact h
    | stub v u hadj j => exact G.ne_of_adj hadj h.1⟩

/-- No two hub vertices are adjacent in `perfectGraph G`. -/
theorem perfectGraph_adj_hub_hub (v₁ v₂ : V) (i₁ : Fin (G.degree v₁ - 2))
    (i₂ : Fin (G.degree v₂ - 2)) :
    ¬ (perfectGraph G).Adj (.hub v₁ i₁) (.hub v₂ i₂) := by
  intro h; exact h

/-- A hub vertex `v₁` is adjacent to a stub at `v₂` iff `v₁ = v₂`. -/
theorem perfectGraph_adj_hub_stub (v₁ v₂ u : V) (i : Fin (G.degree v₁ - 2))
    (h : G.Adj v₂ u) (j : Fin (min (G.degree v₂) (G.degree u) - 2)) :
    (perfectGraph G).Adj (.hub v₁ i) (.stub v₂ u h j) ↔ v₁ = v₂ := by
  rfl

/-- Two stubs are adjacent iff they are opposite endpoints of the same edge copy
(`j.val = j'.val`). -/
theorem perfectGraph_adj_stub_stub (v₁ u₁ v₂ u₂ : V) (h₁ : G.Adj v₁ u₁) (h₂ : G.Adj v₂ u₂)
    (j₁ : Fin (min (G.degree v₁) (G.degree u₁) - 2))
    (j₂ : Fin (min (G.degree v₂) (G.degree u₂) - 2)) :
    (perfectGraph G).Adj (.stub v₁ u₁ h₁ j₁) (.stub v₂ u₂ h₂ j₂) ↔
      v₁ = u₂ ∧ u₁ = v₂ ∧ j₁.val = j₂.val := by
  rfl

/-- Decidable adjacency instance for `perfectGraph G`. -/
instance instDecidableRelPerfectGraph [DecidableEq V] : DecidableRel (perfectGraph G).Adj := by
  intro a b
  cases a with
  | hub v₁ i₁ =>
    cases b with
    | hub v₂ i₂ => exact isFalse (perfectGraph_adj_hub_hub G v₁ v₂ i₁ i₂)
    | stub v₂ u₂ h₂ j₂ =>
      exact decidable_of_iff (v₁ = v₂) (perfectGraph_adj_hub_stub G v₁ v₂ u₂ i₁ h₂ j₂).symm
  | stub v₁ u₁ h₁ j₁ =>
    cases b with
    | hub v₂ i₂ =>
      exact decidable_of_iff (v₂ = v₁)
        ((perfectGraph_adj_hub_stub G v₂ v₁ u₁ i₂ h₁ j₁).symm.trans
          ((perfectGraph G).adj_comm _ _))
    | stub v₂ u₂ h₂ j₂ =>
      exact decidable_of_iff (v₁ = u₂ ∧ u₁ = v₂ ∧ j₁.val = j₂.val)
        (perfectGraph_adj_stub_stub G v₁ u₁ v₂ u₂ h₁ h₂ j₁ j₂).symm

/-- Translation map `φ(M)` (Section 4.1, `main.tex:536–537`): for each edge `uv ∈ E(G)`,
`φ(M)(uv)` is `1` plus the number of black edges `(\overline{u}v_j, u\overline{v}_j)` NOT
included in `M`. -/
noncomputable def phi (M : (perfectGraph G).Subgraph) (e : Sym2 V) : ℕ := by
  classical
  exact Sym2.lift
    ⟨fun u v ↦
      if h : G.Adj u v then
        1 + ({j : Fin (min (G.degree u) (G.degree v) - 2) |
          ¬ M.Adj (.stub u v h j) (.stub v u h.symm (swapMinIdx j))}).ncard
      else 0,
    fun u v ↦ by
      by_cases h : G.Adj u v
      · have h' : G.Adj v u := h.symm
        simp only [h, h', ↓reduceDIte]
        congr 1
        rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
        simp only [Set.toFinset_ofPred]
        refine Finset.card_bij (fun j _ ↦ swapMinIdx j)
          (fun j hj ↦ ?_)
          (fun j₁ _ j₂ _ hEq ↦ Fin.ext (by simpa [swapMinIdx_val] using congrArg Fin.val hEq))
          (fun j hj ↦ ⟨swapMinIdx j, ?_, swapMinIdx_swapMinIdx j⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro hadj
          rw [swapMinIdx_swapMinIdx] at hadj
          exact hj hadj.symm
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro hadj
          rw [swapMinIdx_swapMinIdx] at hadj
          exact hj hadj.symm
      · have h' : ¬ G.Adj v u := fun hv ↦ h hv.symm
        simp [h, h']⟩ e

/-- Explicit formula for `phi G M` on an edge `s(u, v)` of `G`. -/
theorem phi_mk_eq (M : (perfectGraph G).Subgraph) {u v : V} (h : G.Adj u v) :
    phi G M s(u, v) =
      1 + ({j : Fin (min (G.degree u) (G.degree v) - 2) |
        ¬ M.Adj (.stub u v h j) (.stub v u h.symm (swapMinIdx j))}).ncard := by
  classical
  unfold phi
  simp [h]

end PerfectGraphDefs

section PerfectMatchingReduction

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Lemma 4.1 (`lm:perfect-c1-c4*`)**: A map `x : Sym2 V → ℕ` is a perfect local threading of
`G` (with `δ(G) ≥ 2`) if and only if it satisfies `(C1)` and `(C*4)`. -/
theorem isPerfectLocalThreading_iff_c1_c4Star (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) :
    IsPerfectLocalThreading G x ↔
      (∀ u v : V, G.Adj u v → 1 ≤ x s(u, v)) ∧ SatisfiesC4Star G x := by
  constructor
  · intro hperf
    have hx : IsLocalThreading G x := ((isPerfectLocalThreading_iff G x).1 hperf).1
    exact ⟨hx.c1, (isPerfectLocalThreading_iff_satisfiesC4Star G hmin x hx).1 hperf⟩
  · rintro ⟨hc1, hc4s⟩
    have hc4s' := (satisfiesC4Star_iff G x).1 hc4s
    have hx : IsLocalThreading G x :=
      { c1 := hc1
        c2 := fun v ↦ ⟨G.degree v - 1, by rw [hc4s' v]; omega⟩
        c3 := fun u v huv ↦ by
          have hu : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).2 huv.symm
          have htot : x s(u, v) + ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) =
              ∑ w ∈ G.neighborFinset v, x s(w, v) :=
            Finset.add_sum_erase (G.neighborFinset v) (fun w ↦ x s(w, v)) hu
          have hrem : G.degree v - 1 ≤ ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) := by
            have hcard : ((G.neighborFinset v).erase u).card = G.degree v - 1 := by
              rw [Finset.card_erase_of_mem hu, SimpleGraph.card_neighborFinset_eq_degree]
            calc
              G.degree v - 1 = ∑ _w ∈ (G.neighborFinset v).erase u, 1 := by simp [hcard]
              _ ≤ ∑ w ∈ (G.neighborFinset v).erase u, x s(w, v) :=
                Finset.sum_le_sum fun w hw ↦
                  hc1 w v ((SimpleGraph.mem_neighborFinset G v w).1
                    (Finset.mem_of_mem_erase hw)).symm
          have hdv := hc4s' v
          omega
        c4 := fun v ↦ le_of_eq (hc4s' v).symm }
    exact (isPerfectLocalThreading_iff_satisfiesC4Star G hmin x hx).2 hc4s

/-- **Claim 4.3 (`clm:perfectthread`)**: If `M` is a perfect matching in `H`, then `φ(M)` is a
perfect local threading of `G`. -/
theorem isPerfectLocalThreading_phi (hmin : ∀ v : V, 2 ≤ G.degree v)
    (M : (perfectGraph G).Subgraph) (hM : M.IsPerfectMatching) :
    IsPerfectLocalThreading G (phi G M) := by
  classical
  rw [isPerfectLocalThreading_iff_c1_c4Star G hmin]
  refine ⟨fun u v huv ↦ by rw [phi_mk_eq G M huv]; omega, ?_⟩
  rw [satisfiesC4Star_iff]
  intro v
  have hmatch := (SimpleGraph.Subgraph.isPerfectMatching_iff).1 hM
  -- Every hub `hub v i` is matched to a unique stub `stub v u h j` whose black edge is not in `M`.
  have hhub_match : ∀ i : Fin (G.degree v - 2),
      ∃ (u : {u : V // G.Adj v u}) (j : Fin (min (G.degree v) (G.degree u.1) - 2)),
        M.Adj (.hub v i) (.stub v u.1 u.2 j) := by
    intro i
    obtain ⟨w, hmw, _⟩ := hmatch (.hub v i)
    have hadj : (perfectGraph G).Adj (.hub v i) w := M.adj_sub hmw
    cases w with
    | hub v' i' => exact absurd hadj (perfectGraph_adj_hub_hub G v v' i i')
    | stub v' u h j =>
      have hv : v = v' := (perfectGraph_adj_hub_stub G v v' u i h j).1 hadj
      subst hv
      exact ⟨⟨u, h⟩, j, hmw⟩
  let U : Finset ((u : {u : V // G.Adj v u}) × Fin (min (G.degree v) (G.degree u.1) - 2)) :=
    Finset.univ.filter fun p ↦
      ¬ M.Adj (.stub v p.1.1 p.1.2 p.2) (.stub p.1.1 v p.1.2.symm (swapMinIdx p.2))
  have hU_card : U.card = G.degree v - 2 := by
    choose uOf jOf hOf using hhub_match
    symm
    have hfin : (Finset.univ : Finset (Fin (G.degree v - 2))).card = G.degree v - 2 := by simp
    rw [← hfin]
    refine Finset.card_bij (fun i _ ↦ ⟨uOf i, jOf i⟩) ?_ ?_ ?_
    · intro i _
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hblack
      have huniq := hM.1.eq_of_adj_left (hOf i).symm hblack
      cases huniq
    · intro i₁ _ i₂ _ hEq
      have hstub : PerfVert.stub (G := G) v (uOf i₁).1 (uOf i₁).2 (jOf i₁) =
          PerfVert.stub (G := G) v (uOf i₂).1 (uOf i₂).2 (jOf i₂) :=
        congrArg (fun p : (u : {u : V // G.Adj v u}) × Fin (min (G.degree v) (G.degree u.1) - 2) ↦
          PerfVert.stub (G := G) v p.1.1 p.1.2 p.2) hEq
      have hadj2 : M.Adj (.stub v (uOf i₁).1 (uOf i₁).2 (jOf i₁)) (.hub v i₂) := by
        rw [hstub]; exact (hOf i₂).symm
      have hhub_eq := hM.1.eq_of_adj_left (hOf i₁).symm hadj2
      injection hhub_eq with _ hi_eq
    · intro p hp
      have hnot_black : ¬ M.Adj (.stub v p.1.1 p.1.2 p.2)
          (.stub p.1.1 v p.1.2.symm (swapMinIdx p.2)) := (Finset.mem_filter.1 hp).2
      obtain ⟨w, hmw, _⟩ := hmatch (.stub v p.1.1 p.1.2 p.2)
      have hadj : (perfectGraph G).Adj (.stub v p.1.1 p.1.2 p.2) w := M.adj_sub hmw
      cases w with
      | hub v' i =>
        have hv : v' = v := (perfectGraph_adj_hub_stub G v' v p.1.1 i p.1.2 p.2).1 hadj.symm
        subst hv
        refine ⟨i, Finset.mem_univ i, ?_⟩
        have hstub_eq := hM.1.eq_of_adj_left (hOf i) hmw.symm
        injection hstub_eq with _ hu_eq hj_eq
        refine Sigma.ext (Subtype.ext hu_eq) hj_eq
      | stub v' u' h' j' =>
        rcases (perfectGraph_adj_stub_stub G v p.1.1 v' u' p.1.2 h' p.2 j').1 hadj with
          ⟨hv', hu', hj'⟩
        subst hv'
        subst hu'
        have hj_eq : j' = swapMinIdx p.2 := Fin.ext hj'.symm
        subst hj_eq
        exact absurd hmw hnot_black
  have hU_sum : U.card = ∑ u ∈ G.neighborFinset v, (phi G M s(u, v) - 1) := by
    have h1 : U.card = ∑ u : {u : V // G.Adj v u},
        (Finset.univ.filter fun j : Fin (min (G.degree v) (G.degree u.1) - 2) ↦
          ¬ M.Adj (.stub v u.1 u.2 j) (.stub u.1 v u.2.symm (swapMinIdx j))).card := by
      simp only [U, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
    rw [h1]
    refine Finset.sum_bij (fun u _ ↦ u.1)
      (fun u _ ↦ (SimpleGraph.mem_neighborFinset G v u.1).2 u.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ ?_)
    rw [Sym2.eq_swap, phi_mk_eq G M u.2]
    have hnc : ({j : Fin (min (G.degree v) (G.degree u.1) - 2) |
        ¬ M.Adj (.stub v u.1 u.2 j) (.stub u.1 v u.2.symm (swapMinIdx j))}).ncard =
        (Finset.univ.filter fun j : Fin (min (G.degree v) (G.degree u.1) - 2) ↦
          ¬ M.Adj (.stub v u.1 u.2 j) (.stub u.1 v u.2.symm (swapMinIdx j))).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext j
      simp
    rw [hnc]
    omega
  have hsum_split : ∑ u ∈ G.neighborFinset v, phi G M s(u, v) =
      G.degree v + ∑ u ∈ G.neighborFinset v, (phi G M s(u, v) - 1) := by
    have hge1 : ∀ u ∈ G.neighborFinset v, 1 ≤ phi G M s(u, v) := fun u hu ↦ by
      rw [phi_mk_eq G M ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm]
      omega
    have hadd : ∑ u ∈ G.neighborFinset v, (1 + (phi G M s(u, v) - 1)) =
        ∑ u ∈ G.neighborFinset v, phi G M s(u, v) :=
      Finset.sum_congr rfl fun u hu ↦ by have := hge1 u hu; omega
    rw [← hadd, Finset.sum_add_distrib, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
  have hdv := hmin v
  omega

/-- **Claim 4.4 (`clm:perfectthreadreverse`)**: For any perfect local threading `x` of `G`
(with `δ(G) ≥ 2`), there exists a perfect matching `M` of `H` such that `φ(M) = x` on `E(G)`. -/
theorem exists_perfectMatching_phi_eq (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) (hx : IsPerfectLocalThreading G x) :
    ∃ M : (perfectGraph G).Subgraph,
      M.IsPerfectMatching ∧ ∀ e ∈ G.edgeSet, phi G M e = x e := by
  classical
  have hx_loc : IsLocalThreading G x := ((isPerfectLocalThreading_iff G x).1 hx).1
  have hc4s : ∀ v : V, ∑ u ∈ G.neighborFinset v, x s(u, v) = 2 * (G.degree v - 1) :=
    (satisfiesC4Star_iff G x).1 ((isPerfectLocalThreading_iff_satisfiesC4Star G hmin x hx_loc).1 hx)
  -- For every edge `uv`, `x_{uv} ≤ min(d(u), d(v)) - 1`, so `x_{uv} - 1 ≤ min(d(u), d(v)) - 2`.
  have hx_le : ∀ u v : V, G.Adj u v → x s(u, v) ≤ min (G.degree u) (G.degree v) - 1 := by
    intro u v huv
    have hle_side : ∀ a b : V, G.Adj a b → x s(a, b) ≤ G.degree b - 1 := by
      intro a b hab
      have ha : a ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b a).2 hab.symm
      have htot : x s(a, b) + ∑ w ∈ (G.neighborFinset b).erase a, x s(w, b) =
          2 * (G.degree b - 1) := by
        rw [Finset.add_sum_erase (G.neighborFinset b) (fun w ↦ x s(w, b)) ha, hc4s b]
      have hrem : G.degree b - 1 ≤ ∑ w ∈ (G.neighborFinset b).erase a, x s(w, b) := by
        have hcard : ((G.neighborFinset b).erase a).card = G.degree b - 1 := by
          rw [Finset.card_erase_of_mem ha, SimpleGraph.card_neighborFinset_eq_degree]
        calc
          G.degree b - 1 = ∑ _w ∈ (G.neighborFinset b).erase a, 1 := by simp [hcard]
          _ ≤ ∑ w ∈ (G.neighborFinset b).erase a, x s(w, b) :=
            Finset.sum_le_sum fun w hw ↦
              hx_loc.c1 w b
                ((SimpleGraph.mem_neighborFinset G b w).1 (Finset.mem_of_mem_erase hw)).symm
      omega
    have h1 := hle_side u v huv
    have h2 : x s(u, v) ≤ G.degree u - 1 := by
      rw [Sym2.eq_swap]; exact hle_side v u huv.symm
    omega
  -- At each vertex `v`, build a bijection between `Fin (d(v) - 2)` and the blue stubs at `v`.
  let BlueStub (v : V) :=
    { p : (u : {u : V // G.Adj v u}) × Fin (min (G.degree v) (G.degree u.1) - 2) //
      p.2.val < x s(v, p.1.1) - 1 }
  have hblue_equiv : ∀ v : V, Nonempty (Fin (G.degree v - 2) ≃ BlueStub v) := by
    intro v
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_fin]
    have hcard_blue : Fintype.card (BlueStub v) =
        ∑ u : {u : V // G.Adj v u}, (x s(v, u.1) - 1) := by
      have h1 : Fintype.card (BlueStub v) =
          (Finset.univ.filter fun
            p : (u : {u : V // G.Adj v u}) × Fin (min (G.degree v) (G.degree u.1) - 2) ↦
              p.2.val < x s(v, p.1.1) - 1).card := by
        rw [Fintype.card_subtype]
      rw [h1, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hle : x s(v, u.1) - 1 ≤ min (G.degree v) (G.degree u.1) - 2 := by
        have h := hx_le v u.1 u.2
        have hdv := hmin v
        have hdu := hmin u.1
        omega
      have hfilt_card :
          ∑ j : Fin (min (G.degree v) (G.degree u.1) - 2),
            (if j.val < x s(v, u.1) - 1 then 1 else 0) =
          (Finset.univ.filter fun j : Fin (min (G.degree v) (G.degree u.1) - 2) ↦
            j.val < x s(v, u.1) - 1).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hfilt_card]
      exact (Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
        (fun _ _ _ _ hEq ↦ Fin.ext hEq)
        (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.1 hk) hle⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩)).trans
        (Finset.card_range _)
    have hsum_nb : ∑ u : {u : V // G.Adj v u}, (x s(v, u.1) - 1) =
        ∑ u ∈ G.neighborFinset v, (x s(u, v) - 1) := by
      refine Finset.sum_bij (fun u _ ↦ u.1)
        (fun u _ ↦ (SimpleGraph.mem_neighborFinset G v u.1).2 u.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ ↦ by rw [Sym2.eq_swap])
    have hsum_add : G.degree v + ∑ u ∈ G.neighborFinset v, (x s(u, v) - 1) =
        ∑ u ∈ G.neighborFinset v, x s(u, v) := by
      have hadd : ∑ u ∈ G.neighborFinset v, (1 + (x s(u, v) - 1)) =
          ∑ u ∈ G.neighborFinset v, x s(u, v) :=
        Finset.sum_congr rfl fun u hu ↦ by
          have := hx_loc.c1 u v ((SimpleGraph.mem_neighborFinset G v u).1 hu).symm
          omega
      rw [← hadd, Finset.sum_add_distrib, Finset.sum_const,
        SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
    have hdv := hmin v
    have hc4v := hc4s v
    omega
  let eBlue : (v : V) → Fin (G.degree v - 2) ≃ BlueStub v := fun v ↦ (hblue_equiv v).some
  let f : PerfVert G → PerfVert G
    | .hub v i =>
      let p := (eBlue v i).1
      .stub v p.1.1 p.1.2 p.2
    | .stub v u h j =>
      if hj : j.val < x s(v, u) - 1 then
        .hub v ((eBlue v).symm ⟨⟨⟨u, h⟩, j⟩, hj⟩)
      else
        .stub u v h.symm (swapMinIdx j)
  have hf_inv : ∀ w : PerfVert G, f (f w) = w := by
    intro w
    cases w with
    | hub v i =>
      dsimp only [f]
      have hj : (eBlue v i).1.2.val < x s(v, (eBlue v i).1.1.1) - 1 := (eBlue v i).2
      simp only [hj, ↓reduceDIte]
      have hback : (eBlue v).symm ⟨⟨⟨(eBlue v i).1.1.1, (eBlue v i).1.1.2⟩, (eBlue v i).1.2⟩, hj⟩ =
          i :=
        (eBlue v).symm_apply_apply i
      rw [hback]
    | stub v u h j =>
      dsimp only [f]
      by_cases hj : j.val < x s(v, u) - 1
      · simp only [hj, ↓reduceDIte]
        have hback := (eBlue v).apply_symm_apply ⟨⟨⟨u, h⟩, j⟩, hj⟩
        have hfst : ((eBlue v ((eBlue v).symm ⟨⟨⟨u, h⟩, j⟩, hj⟩)).1) = ⟨⟨u, h⟩, j⟩ :=
          congrArg Subtype.val hback
        rw [hfst]
      · simp only [hj, ↓reduceDIte]
        have hj' : ¬ (swapMinIdx j).val < x s(u, v) - 1 := by
          rw [swapMinIdx_val, Sym2.eq_swap]; exact hj
        simp only [hj', ↓reduceDIte, swapMinIdx_swapMinIdx]
  have hf_adj : ∀ w : PerfVert G, (perfectGraph G).Adj w (f w) := by
    intro w
    cases w with
    | hub v i =>
      dsimp only [f]
      exact (perfectGraph_adj_hub_stub G v v _ i _ _).2 rfl
    | stub v u h j =>
      dsimp only [f]
      split_ifs with hj
      · exact ((perfectGraph_adj_hub_stub G v v u _ h j).2 rfl).symm
      · exact (perfectGraph_adj_stub_stub G v u u v h h.symm j _).2 ⟨rfl, rfl, rfl⟩
  let M : (perfectGraph G).Subgraph := subgraphOfInvolution (perfectGraph G) f hf_inv hf_adj
  refine ⟨M, subgraphOfInvolution_isPerfectMatching (perfectGraph G) f hf_inv hf_adj, ?_⟩
  intro e he
  obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  have huv : G.Adj u v := he
  rw [phi_mk_eq G M huv]
  have hset_eq : ({j : Fin (min (G.degree u) (G.degree v) - 2) |
      ¬ M.Adj (.stub u v huv j) (.stub v u huv.symm (swapMinIdx j))}) =
      {j : Fin (min (G.degree u) (G.degree v) - 2) | j.val < x s(u, v) - 1} := by
    ext j
    simp only [Set.mem_ofPred_eq, M, subgraphOfInvolution_adj_iff, f]
    by_cases hj : j.val < x s(u, v) - 1
    · simp only [hj, ↓reduceDIte, iff_true]
      intro hEq
      cases hEq
    · simp only [hj, ↓reduceDIte, not_true_eq_false]
  rw [hset_eq, Set.ncard_eq_toFinset_card']
  have hle : x s(u, v) - 1 ≤ min (G.degree u) (G.degree v) - 2 := by
    have h := hx_le u v huv
    have hdu := hmin u
    have hdv := hmin v
    omega
  have hcard : ({j : Fin (min (G.degree u) (G.degree v) - 2) |
      j.val < x s(u, v) - 1}).toFinset.card = x s(u, v) - 1 := by
    refine (Finset.card_bij (fun j _ ↦ j.val)
      (fun j hj ↦ Finset.mem_range.2 (Set.mem_toFinset.1 hj))
      (fun _ _ _ _ hEq ↦ Fin.ext hEq)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.1 hk) hle⟩,
        Set.mem_toFinset.2 (Finset.mem_range.1 hk), rfl⟩)).trans
      (Finset.card_range _)
  rw [hcard]
  have h1 := hx_loc.c1 u v huv
  omega

/-- **Theorem 4.2 (`thm:perfectgtoh`)**, local form: a graph `G` (with `δ(G) ≥ 2`) has a perfect
local threading if and only if `H = perfectGraph G` has a perfect matching. -/
theorem exists_isPerfectLocalThreading_iff_exists_perfectMatching
    (hmin : ∀ v : V, 2 ≤ G.degree v) :
    (∃ x : Sym2 V → ℕ, IsPerfectLocalThreading G x) ↔
      ∃ M : (perfectGraph G).Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨M, hM, _⟩ := exists_perfectMatching_phi_eq G hmin x hx
    exact ⟨M, hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨phi G M, isPerfectLocalThreading_phi G hmin M hM⟩

omit [DecidableEq V] in
/-- **Theorem 4.2 (`thm:perfectgtoh`)**, global form: a connected graph `G` (with `δ(G) ≥ 2`) has
a perfect graph threading if and only if `H = perfectGraph G` has a perfect matching. -/
theorem exists_isPerfectThreading_iff_exists_perfectMatching
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v) :
    (∃ T : GraphThreading G, IsPerfectThreading G T) ↔
      ∃ M : (perfectGraph G).Subgraph, M.IsPerfectMatching := by
  classical
  rw [← exists_isPerfectLocalThreading_iff_exists_perfectMatching G hmin]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨walkEdgeCount T.walk, (isPerfectLocalThreading_iff G _).2 ⟨T.isLocalThreading G, ?_⟩⟩
    rw [T.localLength_walkEdgeCount G]
    exact (isPerfectThreading_iff G T).1 hT
  · rintro ⟨x, hx⟩
    rcases (isPerfectLocalThreading_iff G x).1 hx with ⟨hx_loc, hlen⟩
    obtain ⟨T, _, hTlen, _⟩ := exists_graphThreading_of_isLocalThreading G hconn hmin x hx_loc
    exact ⟨T, (isPerfectThreading_iff G T).2 (hTlen.trans hlen)⟩

end PerfectMatchingReduction

section PerfectGraphSizeBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact vertex count of `H = perfectGraph G` (`main.tex:576–578`). -/
theorem card_perfVert_eq :
    Fintype.card (PerfVert G) =
      (∑ v : V, (G.degree v - 2)) +
        ∑ v : V, ∑ u ∈ G.neighborFinset v, (min (G.degree v) (G.degree u) - 2) := by
  classical
  rw [Fintype.card_congr (perfVertEquiv G), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ by simp
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.card_sigma]
    refine Finset.sum_bij (fun u _ ↦ u.1)
      (fun u _ ↦ (SimpleGraph.mem_neighborFinset G v u.1).2 u.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ by simp)

/-- Vertex-count upper bound for `H = perfectGraph G` (`main.tex:578`):
`|V(H)| ≤ 2m - 2n + 2mΔ`. -/
theorem card_perfVert_le (hmin : ∀ v : V, 2 ≤ G.degree v) :
    Fintype.card (PerfVert G) ≤
      2 * G.edgeFinset.card - 2 * Fintype.card V + 2 * G.edgeFinset.card * G.maxDegree := by
  classical
  rw [card_perfVert_eq]
  have h1 : ∑ v : V, (G.degree v - 2) = 2 * G.edgeFinset.card - 2 * Fintype.card V := by
    have hadd : ∑ v : V, (G.degree v - 2) + 2 * Fintype.card V = 2 * G.edgeFinset.card := by
      have hcongr : ∑ v : V, ((G.degree v - 2) + 2) = ∑ v : V, G.degree v :=
        Finset.sum_congr rfl fun v _ ↦ by have := hmin v; omega
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
        SimpleGraph.sum_degrees_eq_twice_card_edges] at hcongr
      exact hcongr
    omega
  have h2 : ∑ v : V, ∑ u ∈ G.neighborFinset v, (min (G.degree v) (G.degree u) - 2) ≤
      2 * G.edgeFinset.card * G.maxDegree := by
    calc
      ∑ v : V, ∑ u ∈ G.neighborFinset v, (min (G.degree v) (G.degree u) - 2)
        ≤ ∑ v : V, ∑ _u ∈ G.neighborFinset v, G.maxDegree := by
          refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
          have hdv : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
          omega
      _ = ∑ v : V, G.degree v * G.maxDegree := by
          refine Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul]
      _ = (∑ v : V, G.degree v) * G.maxDegree := (Finset.sum_mul ..).symm
      _ = 2 * G.edgeFinset.card * G.maxDegree := by
          rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
  omega

/-- Edge-count upper bound for `H = perfectGraph G` (`main.tex:582`):
`|E(H)| ≤ 2mΔ + nΔ³`. -/
theorem card_edgeFinset_perfectGraph_le [DecidableEq V] :
    (perfectGraph G).edgeFinset.card ≤
      2 * G.edgeFinset.card * G.maxDegree + Fintype.card V * G.maxDegree ^ 3 := by
  classical
  have hhs := (perfectGraph G).sum_degrees_eq_twice_card_edges
  have hcard_adj : ∀ v : V, Fintype.card {u : V // G.Adj v u} = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ ↦ u.1)
      (fun u _ ↦ (SimpleGraph.mem_neighborFinset G v u.1).2 u.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun u hu ↦ ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩)
  have hsum_deg : ∑ w : PerfVert G, (perfectGraph G).degree w =
      (∑ v : V, ∑ i : Fin (G.degree v - 2), (perfectGraph G).degree (.hub v i)) +
      ∑ v : V, ∑ u : {u : V // G.Adj v u}, ∑ j : Fin (min (G.degree v) (G.degree u.1) - 2),
        (perfectGraph G).degree (.stub v u.1 u.2 j) := by
    have h1 := Fintype.sum_equiv (perfVertEquiv G) (fun w ↦ (perfectGraph G).degree w)
      (fun x ↦ (perfectGraph G).degree ((perfVertEquiv G).symm x))
      (fun w ↦ by rw [Equiv.symm_apply_apply])
    rw [h1, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_sigma]
    rfl
  have hhub_deg : ∀ (v : V) (i : Fin (G.degree v - 2)),
      (perfectGraph G).degree (.hub v i) ≤ G.maxDegree ^ 2 := by
    intro v i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hle : ((perfectGraph G).neighborFinset (.hub v i)).card ≤
        ((G.neighborFinset v) ×ˢ Finset.range G.maxDegree).card := by
      refine Finset.card_le_card_of_injOn
        (fun w ↦ match w with
          | .hub _ _ => (v, 0)
          | .stub _ u _ j => (u, j.val)) ?_ ?_
      · intro w hw
        have hadj := (SimpleGraph.mem_neighborFinset (perfectGraph G) (.hub v i) w).1 hw
        cases w with
        | hub v' i' => exact absurd hadj (perfectGraph_adj_hub_hub G v v' i i')
        | stub v' u h j =>
          have hv : v = v' := (perfectGraph_adj_hub_stub G v v' u i h j).1 hadj
          subst hv
          refine Finset.mem_product.2 ⟨(SimpleGraph.mem_neighborFinset G v u).2 h,
            Finset.mem_range.2 ?_⟩
          dsimp only
          have hj := j.isLt
          have hdv := G.degree_le_maxDegree v
          omega
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hadj₁ := (SimpleGraph.mem_neighborFinset (perfectGraph G) (.hub v i) w₁).1 hw₁
        have hadj₂ := (SimpleGraph.mem_neighborFinset (perfectGraph G) (.hub v i) w₂).1 hw₂
        cases w₁ with
        | hub v' i' => exact absurd hadj₁ (perfectGraph_adj_hub_hub G v v' i i')
        | stub v₁ u₁ h₁ j₁ =>
          cases w₂ with
          | hub v' i' => exact absurd hadj₂ (perfectGraph_adj_hub_hub G v v' i i')
          | stub v₂ u₂ h₂ j₂ =>
            have hv₁ : v = v₁ := (perfectGraph_adj_hub_stub G v v₁ u₁ i h₁ j₁).1 hadj₁
            have hv₂ : v = v₂ := (perfectGraph_adj_hub_stub G v v₂ u₂ i h₂ j₂).1 hadj₂
            subst hv₁
            subst hv₂
            dsimp only at hEq
            have hu : u₁ = u₂ := congrArg Prod.fst hEq
            subst hu
            have hj : j₁ = j₂ := Fin.ext (congrArg Prod.snd hEq)
            subst hj
            rfl
    rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_range] at hle
    have hdv := G.degree_le_maxDegree v
    calc
      ((perfectGraph G).neighborFinset (.hub v i)).card ≤ G.degree v * G.maxDegree := hle
      _ ≤ G.maxDegree * G.maxDegree := Nat.mul_le_mul_right _ hdv
      _ = G.maxDegree ^ 2 := by ring
  have hstub_deg : ∀ (v : V) (u : {u : V // G.Adj v u})
      (j : Fin (min (G.degree v) (G.degree u.1) - 2)),
      (perfectGraph G).degree (.stub v u.1 u.2 j) ≤ 1 + (G.degree v - 2) := by
    intro v u j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let black : PerfVert G := .stub u.1 v u.2.symm (swapMinIdx j)
    have hsub : (perfectGraph G).neighborFinset (.stub v u.1 u.2 j) ⊆
        insert black (Finset.univ.image fun i : Fin (G.degree v - 2) ↦ PerfVert.hub v i) := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset (perfectGraph G) _ w).1 hw
      cases w with
      | hub v' i =>
        have hv : v' = v := (perfectGraph_adj_hub_stub G v' v u.1 i u.2 j).1 hadj.symm
        subst hv
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      | stub v' u' h' j' =>
        rcases (perfectGraph_adj_stub_stub G v u.1 v' u' u.2 h' j j').1 hadj with ⟨hv', hu', hj'⟩
        subst hv'
        subst hu'
        have hj_eq : j' = swapMinIdx j := Fin.ext hj'.symm
        subst hj_eq
        exact Finset.mem_insert_self _ _
    have hc := Finset.card_le_card hsub
    calc
      ((perfectGraph G).neighborFinset (.stub v u.1 u.2 j)).card
        ≤ (insert black (Finset.univ.image fun i : Fin (G.degree v - 2) ↦
            PerfVert.hub v i)).card := hc
      _ ≤ 1 + (Finset.univ.image fun i : Fin (G.degree v - 2) ↦ PerfVert.hub v i).card := by
          have := Finset.card_insert_le black
            (Finset.univ.image fun i : Fin (G.degree v - 2) ↦ PerfVert.hub v i)
          omega
      _ ≤ 1 + (Finset.univ : Finset (Fin (G.degree v - 2))).card :=
          Nat.add_le_add_left Finset.card_image_le 1
      _ = 1 + (G.degree v - 2) := by simp
  have hsum_hub : ∑ v : V, ∑ i : Fin (G.degree v - 2), (perfectGraph G).degree (.hub v i) ≤
      Fintype.card V * G.maxDegree ^ 3 := by
    calc
      ∑ v : V, ∑ i : Fin (G.degree v - 2), (perfectGraph G).degree (.hub v i)
        ≤ ∑ v : V, ∑ _i : Fin (G.degree v - 2), G.maxDegree ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun i _ ↦ hhub_deg v i
      _ = ∑ v : V, (G.degree v - 2) * G.maxDegree ^ 2 := by
          refine Finset.sum_congr rfl fun v _ ↦ by simp
      _ ≤ ∑ _v : V, G.maxDegree * G.maxDegree ^ 2 := by
          refine Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ ?_
          have := G.degree_le_maxDegree v; omega
      _ = Fintype.card V * G.maxDegree ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hsum_stub :
      ∑ v : V, ∑ u : {u : V // G.Adj v u}, ∑ j : Fin (min (G.degree v) (G.degree u.1) - 2),
        (perfectGraph G).degree (.stub v u.1 u.2 j) ≤
        2 * G.edgeFinset.card * G.maxDegree + Fintype.card V * G.maxDegree ^ 3 := by
    calc
      ∑ v : V, ∑ u : {u : V // G.Adj v u}, ∑ j : Fin (min (G.degree v) (G.degree u.1) - 2),
          (perfectGraph G).degree (.stub v u.1 u.2 j)
        ≤ ∑ v : V, ∑ u : {u : V // G.Adj v u}, ∑ _j : Fin (min (G.degree v) (G.degree u.1) - 2),
            (1 + (G.degree v - 2)) :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦
            Finset.sum_le_sum fun j _ ↦ hstub_deg v u j
      _ = (∑ v : V, ∑ u : {u : V // G.Adj v u}, (min (G.degree v) (G.degree u.1) - 2)) +
          ∑ v : V, ∑ u : {u : V // G.Adj v u},
            (min (G.degree v) (G.degree u.1) - 2) * (G.degree v - 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            ring
      _ ≤ 2 * G.edgeFinset.card * G.maxDegree + Fintype.card V * G.maxDegree ^ 3 := by
          refine Nat.add_le_add ?_ ?_
          · calc
              ∑ v : V, ∑ u : {u : V // G.Adj v u}, (min (G.degree v) (G.degree u.1) - 2)
                ≤ ∑ v : V, ∑ _u : {u : V // G.Adj v u}, G.maxDegree := by
                  refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
                  have := G.degree_le_maxDegree v; omega
              _ = ∑ v : V, G.degree v * G.maxDegree := by
                  refine Finset.sum_congr rfl fun v _ ↦ by
                    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_adj v]
              _ = (∑ v : V, G.degree v) * G.maxDegree := (Finset.sum_mul ..).symm
              _ = 2 * G.edgeFinset.card * G.maxDegree := by
                  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
          · calc
              ∑ v : V, ∑ u : {u : V // G.Adj v u},
                  (min (G.degree v) (G.degree u.1) - 2) * (G.degree v - 2)
                ≤ ∑ v : V, ∑ _u : {u : V // G.Adj v u}, G.maxDegree * G.maxDegree := by
                  refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
                  have hdv := G.degree_le_maxDegree v
                  exact Nat.mul_le_mul (by omega) (by omega)
              _ = ∑ v : V, G.degree v * (G.maxDegree * G.maxDegree) := by
                  refine Finset.sum_congr rfl fun v _ ↦ by
                    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_adj v]
              _ ≤ ∑ _v : V, G.maxDegree * (G.maxDegree * G.maxDegree) :=
                  Finset.sum_le_sum fun v _ ↦
                    Nat.mul_le_mul_right _ (G.degree_le_maxDegree v)
              _ = Fintype.card V * G.maxDegree ^ 3 := by
                  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  omega

/-- Minimum endpoint degree of an undirected pair `s(u, v)`. -/
def edgeMinDeg (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v ↦ min (G.degree u) (G.degree v), fun _ _ ↦ min_comm _ _⟩ e

/-- Every finite forest (acyclic graph) admits an orientation of its edges with out-degree at most
`1` at every vertex. -/
private lemma exists_outdeg_le_one_of_isAcyclic_aux.{u} :
    ∀ n : ℕ, ∀ {U : Type u} [Fintype U] [DecidableEq U]
      (F : SimpleGraph U) [DecidableRel F.Adj], F.IsAcyclic → Fintype.card U = n →
      ∃ dir : Sym2 U → U,
        (∀ e ∈ F.edgeFinset, dir e ∈ e) ∧
        (∀ v : U, (F.edgeFinset.filter fun e ↦ dir e = v).card ≤ 1) := by
  intro n
  induction n with
  | zero =>
    intro U _ _ F _ _ hcard
    have hempty : IsEmpty U := Fintype.card_eq_zero_iff.1 hcard
    have hemptyE : IsEmpty (Sym2 U) := ⟨fun e ↦ by rcases e with ⟨a, _⟩; exact isEmptyElim a⟩
    exact ⟨fun e ↦ isEmptyElim e, fun e _ ↦ isEmptyElim e, fun v ↦ isEmptyElim v⟩
  | succ n ih =>
    intro U _ _ F _ hF hcard
    classical
    have hne : Nonempty U := Fintype.card_pos_iff.1 (by omega)
    have hex_low : ∃ v₀ : U, F.degree v₀ ≤ 1 := by
      by_contra hall
      push Not at hall
      obtain ⟨v, p, hp⟩ := exists_isCycle_of_minDegree_two F (fun v ↦ hall v)
      exact hF p hp
    obtain ⟨v₀, hv₀⟩ := hex_low
    let U' := {u : U // u ≠ v₀}
    let F' : SimpleGraph U' := F.induce {u : U | u ≠ v₀}
    have hF' : F'.IsAcyclic := by
      intro u p hp
      have hmap : (p.map (SimpleGraph.Embedding.induce (G := F) {u : U | u ≠ v₀}).toHom).IsCycle :=
        hp.map (SimpleGraph.Embedding.induce (G := F) {u : U | u ≠ v₀}).injective
      exact hF _ hmap
    have hcard' : Fintype.card U' = n := by
      change Fintype.card {u : U // ¬ u = v₀} = n
      rw [Fintype.card_subtype_compl (fun u : U ↦ u = v₀), Fintype.card_subtype_eq v₀, hcard]
      omega
    obtain ⟨dir', hdir'_mem, hdir'_deg⟩ := ih F' hF' hcard'
    let liftEdge (e : Sym2 U) (h : v₀ ∉ e) : Sym2 U' :=
      Sym2.pmap (fun u hu ↦ (⟨u, fun hEq ↦ h (hEq ▸ hu)⟩ : U')) e (fun _ hu ↦ hu)
    have hlift_map : ∀ (e : Sym2 U) (h : v₀ ∉ e), Sym2.map Subtype.val (liftEdge e h) = e := by
      intro e h
      obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
      rfl
    have hlift_edge :
        ∀ (e : Sym2 U) (h : v₀ ∉ e), e ∈ F.edgeFinset → liftEdge e h ∈ F'.edgeFinset := by
      intro e h he
      obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
      have hab : F.Adj a b := (SimpleGraph.mem_edgeFinset).1 he
      change s((⟨a, _⟩ : U'), (⟨b, _⟩ : U')) ∈ F'.edgeFinset
      exact (SimpleGraph.mem_edgeFinset).2 hab
    let dir : Sym2 U → U := fun e ↦
      if h : v₀ ∈ e then v₀ else (dir' (liftEdge e h)).1
    refine ⟨dir, ?_, ?_⟩
    · intro e he
      dsimp only [dir]
      split_ifs with h
      · exact h
      · have hmem := hdir'_mem (liftEdge e h) (hlift_edge e h he)
        have hmem' : (dir' (liftEdge e h)).1 ∈ Sym2.map Subtype.val (liftEdge e h) :=
          Sym2.mem_map.2 ⟨_, hmem, rfl⟩
        rwa [hlift_map e h] at hmem'
    · intro v
      by_cases hv : v = v₀
      · subst hv
        have hsub : (F.edgeFinset.filter fun e ↦ dir e = v) ⊆
            (F.neighborFinset v).image (fun u ↦ s(u, v)) := by
          intro e he
          rcases Finset.mem_filter.1 he with ⟨heF, hdir⟩
          have hv_mem : v ∈ e := by
            by_contra hnot
            simp only [dir, hnot, ↓reduceDIte] at hdir
            exact (dir' (liftEdge e hnot)).2 hdir
          obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
          have hab : F.Adj a b := (SimpleGraph.mem_edgeFinset).1 heF
          rcases Sym2.mem_iff.1 hv_mem with hEq | hEq
          · subst hEq
            exact Finset.mem_image.2
              ⟨b, (SimpleGraph.mem_neighborFinset F v b).2 hab, Sym2.eq_swap⟩
          · subst hEq
            exact Finset.mem_image.2
              ⟨a, (SimpleGraph.mem_neighborFinset F v a).2 hab.symm, rfl⟩
        calc
          (F.edgeFinset.filter fun e ↦ dir e = v).card
            ≤ ((F.neighborFinset v).image (fun u ↦ s(u, v))).card := Finset.card_le_card hsub
          _ ≤ (F.neighborFinset v).card := Finset.card_image_le
          _ = F.degree v := SimpleGraph.card_neighborFinset_eq_degree F v
          _ ≤ 1 := hv₀
      · let v' : U' := ⟨v, hv⟩
        have hle : (F.edgeFinset.filter fun e ↦ dir e = v).card ≤
            (F'.edgeFinset.filter fun e' ↦ dir' e' = v').card := by
          refine Finset.card_le_card_of_injOn
            (fun e ↦ if h : v₀ ∈ e then s(v', v') else liftEdge e h) ?_ ?_
          · intro e he
            rcases Finset.mem_filter.1 he with ⟨heF, hdir⟩
            have hnot : v₀ ∉ e := fun hmem ↦ by
              simp only [dir, hmem, ↓reduceDIte] at hdir
              exact hv hdir.symm
            simp only [hnot, ↓reduceDIte]
            refine Finset.mem_filter.2 ⟨hlift_edge e hnot heF, ?_⟩
            simp only [dir, hnot, ↓reduceDIte] at hdir
            exact Subtype.ext hdir
          · intro e₁ he₁ e₂ he₂ hEq
            have h1 : v₀ ∉ e₁ := fun hm ↦ by
              have hdir := (Finset.mem_filter.1 he₁).2
              simp only [dir, hm, ↓reduceDIte] at hdir
              exact hv hdir.symm
            have h2 : v₀ ∉ e₂ := fun hm ↦ by
              have hdir := (Finset.mem_filter.1 he₂).2
              simp only [dir, hm, ↓reduceDIte] at hdir
              exact hv hdir.symm
            simp only [h1, h2, ↓reduceDIte] at hEq
            have hmap := congrArg (Sym2.map Subtype.val) hEq
            rwa [hlift_map e₁ h1, hlift_map e₂ h2] at hmap
        exact hle.trans (hdir'_deg v')

/-- **Chiba–Nishizeki arboricity bound (`main.tex:592`)**: if `G` is covered by `k` spanning
forests `F 0, …, F (k - 1)`, then `∑_{uv ∈ E(G)} min(d(u), d(v)) ≤ 2 m k`. -/
theorem sum_min_degree_le_of_forest_cover (k : ℕ) (F : Fin k → SimpleGraph V)
    (hF : ∀ i, (F i).IsAcyclic)
    (hcov : ∀ u v : V, G.Adj u v → ∃ i : Fin k, (F i).Adj u v) :
    ∑ e ∈ G.edgeFinset, edgeMinDeg G e ≤ 2 * G.edgeFinset.card * k := by
  classical
  choose dir hdir_mem hdir_deg using fun i ↦
    exists_outdeg_le_one_of_isAcyclic_aux (Fintype.card V) (F i) (hF i) rfl
  have hcovE : ∀ e ∈ G.edgeFinset, ∃ i : Fin k, e ∈ (F i).edgeFinset := by
    intro e he
    obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
    obtain ⟨i, hi⟩ := hcov a b ((SimpleGraph.mem_edgeFinset).1 he)
    exact ⟨i, (SimpleGraph.mem_edgeFinset).2 hi⟩
  choose idx hidx using hcovE
  have hle_dir : ∀ e (he : e ∈ G.edgeFinset), edgeMinDeg G e ≤ G.degree (dir (idx e he) e) := by
    intro e he
    obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
    have hmem := hdir_mem (idx s(a, b) he) s(a, b) (hidx s(a, b) he)
    rcases Sym2.mem_iff.1 hmem with hEq | hEq
    · rw [hEq]; exact min_le_left _ _
    · rw [hEq]; exact min_le_right _ _
  calc
    ∑ e ∈ G.edgeFinset, edgeMinDeg G e
      ≤ ∑ e ∈ G.edgeFinset.attach, G.degree (dir (idx e.1 e.2) e.1) := by
        rw [← Finset.sum_attach G.edgeFinset (edgeMinDeg G)]
        exact Finset.sum_le_sum fun e _ ↦ hle_dir e.1 e.2
    _ = ∑ v : V, (G.edgeFinset.attach.filter fun e ↦ dir (idx e.1 e.2) e.1 = v).card *
          G.degree v := by
        have h1 : ∀ e ∈ G.edgeFinset.attach,
            G.degree (dir (idx e.1 e.2) e.1) =
              ∑ v : V, if dir (idx e.1 e.2) e.1 = v then G.degree v else 0 := fun e _ ↦ by simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v : V, k * G.degree v := by
        refine Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ ?_
        calc
          (G.edgeFinset.attach.filter fun e ↦ dir (idx e.1 e.2) e.1 = v).card
            ≤ ∑ i : Fin k, ((F i).edgeFinset.filter fun e ↦ dir i e = v).card := by
              have hcard_part :
                  (G.edgeFinset.attach.filter fun e ↦ dir (idx e.1 e.2) e.1 = v).card =
                    ∑ i : Fin k,
                      (G.edgeFinset.attach.filter fun e ↦
                        idx e.1 e.2 = i ∧ dir (idx e.1 e.2) e.1 = v).card := by
                rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                have h2 : ∀ e ∈ G.edgeFinset.attach,
                    (if dir (idx e.1 e.2) e.1 = v then (1 : ℕ) else 0) =
                      ∑ i : Fin k,
                        if idx e.1 e.2 = i ∧ dir (idx e.1 e.2) e.1 = v then 1 else 0 := by
                  intro e _
                  rw [Finset.sum_eq_single (idx e.1 e.2)]
                  · simp
                  · intro i _ hi; simp [hi.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
                rw [Finset.sum_congr rfl h2, Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ by
                  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              rw [hcard_part]
              refine Finset.sum_le_sum fun i _ ↦ ?_
              refine Finset.card_le_card_of_injOn (fun e ↦ e.1) ?_
                (fun _ _ _ _ h ↦ Subtype.ext h)
              intro e he
              rcases Finset.mem_filter.1 he with ⟨_, hi, hv⟩
              rw [hi] at hv
              exact Finset.mem_filter.2 ⟨hi ▸ hidx e.1 e.2, hv⟩
          _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ ↦ hdir_deg i v
          _ = k := by simp
    _ = k * ∑ v : V, G.degree v := (Finset.mul_sum ..).symm
    _ = 2 * G.edgeFinset.card * k := by
        rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; ring

end PerfectGraphSizeBounds

end Papers.arxiv_2309_10122
