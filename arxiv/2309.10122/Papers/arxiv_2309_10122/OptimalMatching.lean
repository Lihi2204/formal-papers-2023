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

public import Papers.arxiv_2309_10122.PerfectMatching
public import Papers.arxiv_2309_10122.MaxVisits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Threading: Optimal Threading via Minimum-Weight Perfect Matching

Formalization of Section 4.2 of *Graph Threading*
(Demaine, Kirkpatrick, and Lin, `arXiv:2309.10122`), covering both the unweighted auxiliary graph
`\hat{H}` and its weighted generalization `\tilde{H}`:

- **Auxiliary weighted graph `\hat{H}` / `\tilde{H}`** (`OptVert`, `optGraph`, `optWeight`,
  `matchingWeight`, `psi`): `d(v) - 2` hub vertices `v_i` per vertex `v` and `2(Δ - 2)` stub
  vertices per edge `uv`, connected by weight-`0` black edges, weight-`ℓ(uv)/2` blue edges, and
  weight-`(ℓ(uv) + ℓ(wv))/2` green edges (with `ℓ ≡ 1` recovering `\hat{H}`).
- **Claim 4.6 (`lm:matching-to-threading`)** (`weighted_matching_to_threading`,
  `matching_to_threading`): every perfect matching `M` of weight `W` induces a local threading
  `ψ(M)` with `ψ(M)(e) ≤ Δ - 1` and weighted length `W + ∑_{e ∈ E} ℓ(e)` (unweighted: `W + m`).
- **Claim 4.7 (`main.tex:680–697`)** (`exists_perfectMatching_psi_eq`): every local threading `x`
  with `x_e ≤ Δ - 1` arises as `ψ(M)` for a perfect matching `M` of `\tilde{H}` (hence with
  matching weight `∑_e ℓ(e) x_e - ∑_e ℓ(e)`).
- **Theorem 4.8 (`thm:weightoptimalgtoh`) & Theorem 4.5 (`thm:optimalgtoh`)**
  (`exists_weighted_localThreading_iff_exists_perfectMatching`,
  `exists_weighted_graphThreading_iff_exists_perfectMatching`,
  `exists_localThreading_iff_exists_perfectMatching`,
  `exists_graphThreading_iff_exists_perfectMatching`): exact correspondence between threadings with
  `max x_e ≤ Δ - 1` and perfect matchings of `\tilde{H}` / `\hat{H}`.
- **Optimality reduction (`main.tex:700, 728`)** (`exists_optGraph_perfectMatching`,
  `isWeightedOptimalLocalThreading_psi_of_minWeight`, `isOptimalLocalThreading_psi_of_minWeight`):
  `\tilde{H}` always admits a perfect matching, and any minimum-weight perfect matching yields an
  optimal threading.
- **Size bounds (`main.tex:710`)** (`card_optVert_eq`, `card_optVert_le`,
  `card_edgeFinset_optGraph_le`): `|V(\hat{H})| ≤ n(Δ - 2) + 2m(Δ - 2)` and
  `|E(\hat{H})| ≤ mΔ + nΔ⁴`.
-/

public section

namespace Papers.arxiv_2309_10122

section MatchingWeightHelper

/-- In any finite graph `H`, if a perfect matching `M` has edge weights decomposing across
endpoints as `wt s(a, b) = cost a + cost b` for all `M.Adj a b`, then the total weight of `M`
equals `∑ w, cost w`. -/
theorem sum_edgeSet_eq_sum_verts_of_isPerfectMatching {W : Type*} [Fintype W]
    {H : SimpleGraph W} (M : H.Subgraph) [Fintype M.edgeSet] (hM : M.IsPerfectMatching)
    (wt : Sym2 W → ℝ) (cost : W → ℝ)
    (hdecomp : ∀ a b : W, M.Adj a b → wt s(a, b) = cost a + cost b) :
    ∑ e ∈ M.edgeSet.toFinset, wt e = ∑ w : W, cost w := by
  classical
  have hmatch := (SimpleGraph.Subgraph.isPerfectMatching_iff).1 hM
  choose mate hmate_adj hmate_uniq using hmatch
  have hmate_inv : ∀ w : W, mate (mate w) = w := fun w ↦
    (hmate_uniq (mate w) w (hmate_adj w).symm).symm
  have hmate_bij : Function.Bijective mate :=
    Function.Involutive.bijective hmate_inv
  have hdouble : 2 * ∑ e ∈ M.edgeSet.toFinset, wt e = ∑ w : W, wt s(w, mate w) := by
    have hfiber : ∀ e ∈ M.edgeSet.toFinset,
        (Finset.univ.filter fun w : W ↦ s(w, mate w) = e).card = 2 := by
      intro e he
      have heM : e ∈ M.edgeSet := Set.mem_toFinset.1 he
      obtain ⟨a, b, rfl⟩ : ∃ a b, e = s(a, b) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
      have hab : M.Adj a b := heM
      have hma : mate a = b := (hmate_uniq a b hab).symm
      have hmb : mate b = a := (hmate_uniq b a hab.symm).symm
      have hab_ne : a ≠ b := fun hEq ↦ H.loopless.irrefl a (M.adj_sub (hEq ▸ hab))
      have hset : (Finset.univ.filter fun w : W ↦ s(w, mate w) = s(a, b)) = {a, b} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hEq
          rcases Sym2.eq_iff.1 hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · rw [hma]
          · rw [hmb, Sym2.eq_swap]
      rw [hset, Finset.card_pair hab_ne]
    have hsplit : ∑ w : W, wt s(w, mate w) =
        ∑ e ∈ M.edgeSet.toFinset,
          ∑ _w ∈ Finset.univ.filter (fun w : W ↦ s(w, mate w) = e), wt e := by
      have h1 : ∀ w : W, wt s(w, mate w) =
          ∑ e ∈ M.edgeSet.toFinset, if s(w, mate w) = e then wt e else 0 := by
        intro w
        have hw_mem : s(w, mate w) ∈ M.edgeSet.toFinset := Set.mem_toFinset.2 (hmate_adj w)
        rw [Finset.sum_eq_single s(w, mate w)]
        · simp
        · intro e _ hne; simp [hne.symm]
        · intro h; exact absurd hw_mem h
      calc
        ∑ w : W, wt s(w, mate w)
          = ∑ w : W, ∑ e ∈ M.edgeSet.toFinset, if s(w, mate w) = e then wt e else 0 :=
            Finset.sum_congr rfl fun w _ ↦ h1 w
        _ = ∑ e ∈ M.edgeSet.toFinset, ∑ w : W, if s(w, mate w) = e then wt e else 0 :=
            Finset.sum_comm
        _ = ∑ e ∈ M.edgeSet.toFinset,
              ∑ _w ∈ Finset.univ.filter (fun w : W ↦ s(w, mate w) = e), wt e :=
            Finset.sum_congr rfl fun e _ ↦ (Finset.sum_filter ..).symm
    rw [hsplit]
    have h2 : ∑ e ∈ M.edgeSet.toFinset,
        ∑ _w ∈ Finset.univ.filter (fun w : W ↦ s(w, mate w) = e), wt e =
        ∑ e ∈ M.edgeSet.toFinset, (2 : ℝ) * wt e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.sum_const, hfiber e he, nsmul_eq_mul]
      norm_num
    rw [h2, ← Finset.mul_sum]
  have hrhs : ∑ w : W, wt s(w, mate w) = 2 * ∑ w : W, cost w := by
    have hcongr : ∑ w : W, wt s(w, mate w) = ∑ w : W, (cost w + cost (mate w)) :=
      Finset.sum_congr rfl fun w _ ↦ hdecomp w (mate w) (hmate_adj w)
    rw [hcongr, Finset.sum_add_distrib, Fintype.sum_bijective mate hmate_bij _ _ fun _ ↦ rfl]
    ring
  linarith

/-- Any finite type with a fixed-point-free involution has even cardinality. -/
theorem even_card_of_fixedPointFree_involution {α : Type*} [Fintype α]
    (f : α → α) (hinv : ∀ a, f (f a) = a) (hne : ∀ a, f a ≠ a) :
    Even (Fintype.card α) := by
  classical
  let H : SimpleGraph α :=
    { Adj := fun a b ↦ f a = b
      symm := ⟨fun _ _ h ↦ by rw [← h, hinv]⟩
      loopless := ⟨fun a h ↦ hne a h⟩ }
  let M : H.Subgraph := subgraphOfInvolution H f hinv (fun _ ↦ rfl)
  have hM : M.IsPerfectMatching := subgraphOfInvolution_isPerfectMatching H f hinv (fun _ ↦ rfl)
  exact hM.even_card

end MatchingWeightHelper

section OptGraphDefs

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertex type of the auxiliary graph `\hat{H}` / `\tilde{H}` for optimal threading (Section 4.2,
`main.tex:604–611`):
- `hub v i` represents `v_i` (`1 ≤ i ≤ d(v) - 2`, 0-indexed);
- `stub v u h j` represents `u\overline{v}_j` (`1 ≤ j ≤ Δ - 2`, 0-indexed). -/
inductive OptVert : Type _
  | hub (v : V) (i : Fin (G.degree v - 2))
  | stub (v u : V) (h : G.Adj v u) (j : Fin (G.maxDegree - 2))

/-- Explicit equivalence between `OptVert G` and its sigma-sum decomposition. -/
def optVertEquiv :
    OptVert G ≃
      ((v : V) × Fin (G.degree v - 2)) ⊕
      ((v : V) × {u : V // G.Adj v u} × Fin (G.maxDegree - 2)) where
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

/-- Decidable equality on `OptVert G`. -/
instance instDecidableEqOptVert [DecidableEq V] : DecidableEq (OptVert G) :=
  (optVertEquiv G).decidableEq

/-- `Fintype` instance on `OptVert G`. -/
noncomputable instance instFintypeOptVert : Fintype (OptVert G) :=
  Fintype.ofEquiv _ (optVertEquiv G).symm

/-- Adjacency predicate of `\hat{H}` / `\tilde{H}` (Section 4.2):
- **Black edges**: `stub v u h j` ~ `stub u v h.symm j'` with `j = j'`;
- **Blue edges**: `hub v i` ~ `stub v u h j`;
- **Green edges**: `stub v u h₁ j₁` ~ `stub v w h₂ j₂` with `u ≠ w`. -/
def optGraphAdj : OptVert G → OptVert G → Prop
  | .hub v _, .stub v' _ _ _ => v = v'
  | .stub v' _ _ _, .hub v _ => v = v'
  | .stub v u _ j, .stub v' u' _ j' =>
      (v = u' ∧ u = v' ∧ j = j') ∨ (v = v' ∧ u ≠ u')
  | .hub _ _, .hub _ _ => False

/-- The auxiliary graph `\hat{H}` / `\tilde{H}` of Section 4.2 (`main.tex:604–611`). -/
def optGraph : SimpleGraph (OptVert G) where
  Adj := optGraphAdj G
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only [optGraphAdj] at h ⊢
    · exact h
    · exact h
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2.symm, h1.symm, h3.symm⟩
      · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | hub _ _ => exact h
    | stub v u hadj _ =>
      rcases h with ⟨h1, _, _⟩ | ⟨_, h2⟩
      · exact G.ne_of_adj hadj h1
      · exact h2 rfl⟩

/-- No two hub vertices are adjacent in `optGraph G`. -/
theorem optGraph_adj_hub_hub (v₁ v₂ : V) (i₁ : Fin (G.degree v₁ - 2))
    (i₂ : Fin (G.degree v₂ - 2)) :
    ¬ (optGraph G).Adj (.hub v₁ i₁) (.hub v₂ i₂) := by
  intro h; exact h

/-- A hub at `v₁` is adjacent to a stub at `v₂` iff `v₁ = v₂` (blue edges). -/
theorem optGraph_adj_hub_stub (v₁ v₂ u : V) (i : Fin (G.degree v₁ - 2))
    (h : G.Adj v₂ u) (j : Fin (G.maxDegree - 2)) :
    (optGraph G).Adj (.hub v₁ i) (.stub v₂ u h j) ↔ v₁ = v₂ := by
  rfl

/-- Two stubs are adjacent iff they form a black edge (`v₁ = u₂ ∧ u₁ = v₂ ∧ j₁ = j₂`) or a green
edge (`v₁ = v₂ ∧ u₁ ≠ u₂`). -/
theorem optGraph_adj_stub_stub (v₁ u₁ v₂ u₂ : V) (h₁ : G.Adj v₁ u₁) (h₂ : G.Adj v₂ u₂)
    (j₁ j₂ : Fin (G.maxDegree - 2)) :
    (optGraph G).Adj (.stub v₁ u₁ h₁ j₁) (.stub v₂ u₂ h₂ j₂) ↔
      (v₁ = u₂ ∧ u₁ = v₂ ∧ j₁ = j₂) ∨ (v₁ = v₂ ∧ u₁ ≠ u₂) := by
  rfl

/-- Decidable adjacency instance for `optGraph G`. -/
instance instDecidableRelOptGraph [DecidableEq V] : DecidableRel (optGraph G).Adj := by
  intro a b
  cases a with
  | hub v₁ i₁ =>
    cases b with
    | hub v₂ i₂ => exact isFalse (optGraph_adj_hub_hub G v₁ v₂ i₁ i₂)
    | stub v₂ u₂ h₂ j₂ =>
      exact decidable_of_iff (v₁ = v₂) (optGraph_adj_hub_stub G v₁ v₂ u₂ i₁ h₂ j₂).symm
  | stub v₁ u₁ h₁ j₁ =>
    cases b with
    | hub v₂ i₂ =>
      exact decidable_of_iff (v₂ = v₁)
        ((optGraph_adj_hub_stub G v₂ v₁ u₁ i₂ h₁ j₁).symm.trans ((optGraph G).adj_comm _ _))
    | stub v₂ u₂ h₂ j₂ =>
      exact decidable_of_iff ((v₁ = u₂ ∧ u₁ = v₂ ∧ j₁ = j₂) ∨ (v₁ = v₂ ∧ u₁ ≠ u₂))
        (optGraph_adj_stub_stub G v₁ u₁ v₂ u₂ h₁ h₂ j₁ j₂).symm

/-- Edge-weight function on `\tilde{H}` (`main.tex:605–611, 725–726`):
- black edges (`stub v u` — `stub u v`) have weight `0`;
- blue edges (`hub v i` — `stub v u h j`) have weight `ℓ(uv) / 2`;
- green edges (`stub v u h₁ i` — `stub v w h₂ j`) have weight `(ℓ(uv) + ℓ(wv)) / 2`.
Setting `ℓ ≡ 1` recovers the edge weights `0`, `1/2`, `1` of `\hat{H}`. -/
noncomputable def optWeight (ℓ : Sym2 V → ℝ) (e : Sym2 (OptVert G)) : ℝ := by
  classical
  exact Sym2.lift
    ⟨fun a b ↦
      match a, b with
      | .hub _ _, .stub v u _ _ => ℓ s(u, v) / 2
      | .stub v u _ _, .hub _ _ => ℓ s(u, v) / 2
      | .stub v u _ _, .stub v' w _ _ =>
          if v = v' then (ℓ s(u, v) + ℓ s(w, v')) / 2 else 0
      | .hub _ _, .hub _ _ => 0,
    fun a b ↦ by
      cases a with
      | hub _ _ => cases b <;> rfl
      | stub v₁ u₁ _ _ =>
        cases b with
        | hub _ _ => rfl
        | stub v₂ u₂ _ _ =>
          dsimp only
          by_cases h : v₁ = v₂
          · subst h; simp [add_comm]
          · have h' : v₂ ≠ v₁ := Ne.symm h
            simp [h, h']⟩ e

/-- Weight of a blue edge `(hub v i, stub v' u h j)` in `\tilde{H}` is `ℓ(u, v') / 2`. -/
theorem optWeight_hub_stub (ℓ : Sym2 V → ℝ) (v v' u : V) (i : Fin (G.degree v - 2))
    (h : G.Adj v' u) (j : Fin (G.maxDegree - 2)) :
    optWeight G ℓ s(.hub v i, .stub v' u h j) = ℓ s(u, v') / 2 := by
  classical
  unfold optWeight
  rfl

/-- Weight of a black edge `(stub v u h j, stub u v h.symm j')` in `\tilde{H}` is `0`. -/
theorem optWeight_stub_black (ℓ : Sym2 V → ℝ) {v u : V} (h : G.Adj v u)
    (j j' : Fin (G.maxDegree - 2)) :
    optWeight G ℓ s(.stub v u h j, .stub u v h.symm j') = 0 := by
  classical
  unfold optWeight
  have hne : v ≠ u := G.ne_of_adj h
  simp [hne]

/-- Weight of a green edge `(stub v u h₁ j₁, stub v w h₂ j₂)` in `\tilde{H}` is
`(ℓ(u, v) + ℓ(w, v)) / 2`. -/
theorem optWeight_stub_green (ℓ : Sym2 V → ℝ) {v u w : V} (h₁ : G.Adj v u) (h₂ : G.Adj v w)
    (j₁ j₂ : Fin (G.maxDegree - 2)) :
    optWeight G ℓ s(.stub v u h₁ j₁, .stub v w h₂ j₂) = (ℓ s(u, v) + ℓ s(w, v)) / 2 := by
  classical
  unfold optWeight
  simp

/-- Total weight of a subgraph (matching) `M` in `\tilde{H}` with respect to edge lengths `ℓ`. -/
noncomputable def matchingWeight (ℓ : Sym2 V → ℝ) (M : (optGraph G).Subgraph) : ℝ := by
  classical
  exact ∑ e ∈ M.edgeSet.toFinset, optWeight G ℓ e

/-- Unfolding formula for `matchingWeight`. -/
theorem matchingWeight_eq (ℓ : Sym2 V → ℝ) (M : (optGraph G).Subgraph)
    [Fintype M.edgeSet] :
    matchingWeight G ℓ M = ∑ e ∈ M.edgeSet.toFinset, optWeight G ℓ e := by
  classical
  unfold matchingWeight
  congr 1
  ext e
  simp

/-- Translation map `ψ(M)` (Section 4.2, `main.tex:619–620`): for each edge `uv ∈ E(G)`,
`ψ(M)(uv)` is `1` plus the number of black edges `(\overline{u}v_j, u\overline{v}_j)` NOT
included in `M`. -/
noncomputable def psi (M : (optGraph G).Subgraph) (e : Sym2 V) : ℕ := by
  classical
  exact Sym2.lift
    ⟨fun u v ↦
      if h : G.Adj u v then
        1 + ({j : Fin (G.maxDegree - 2) |
          ¬ M.Adj (.stub u v h j) (.stub v u h.symm j)}).ncard
      else 0,
    fun u v ↦ by
      by_cases h : G.Adj u v
      · have h' : G.Adj v u := h.symm
        simp only [h, h', ↓reduceDIte]
        congr 2
        ext j
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun hn ha ↦ hn ha.symm, fun hn ha ↦ hn ha.symm⟩
      · have h' : ¬ G.Adj v u := fun hv ↦ h hv.symm
        simp [h, h']⟩ e

/-- Explicit formula for `psi G M` on an edge `s(u, v)` of `G`. -/
theorem psi_mk_eq (M : (optGraph G).Subgraph) {u v : V} (h : G.Adj u v) :
    psi G M s(u, v) =
      1 + ({j : Fin (G.maxDegree - 2) |
        ¬ M.Adj (.stub u v h j) (.stub v u h.symm j)}).ncard := by
  classical
  unfold psi
  simp [h]

end OptGraphDefs

/-- Cardinality of `{u : V // G.Adj v u}` equals `G.degree v`. -/
private lemma card_adj_subtype_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Fintype.card {u : V // G.Adj v u} = G.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ ↦ u.1)
    (fun u _ ↦ (SimpleGraph.mem_neighborFinset G v u.1).2 u.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩)

section OptimalMatchingReduction

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Claim 4.6 (`lm:matching-to-threading`), weighted form (`main.tex:623–671, 728–734`)**:
If `M` is a perfect matching of `\tilde{H}`, then `ψ(M)` is a valid local threading of `G` with
`ψ(M)(e) ≤ Δ - 1` on every edge and weighted length `matchingWeight G ℓ M + ∑_{e ∈ E} ℓ(e)`. -/
theorem weighted_matching_to_threading (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ℓ : Sym2 V → ℝ) (M : (optGraph G).Subgraph) (hM : M.IsPerfectMatching) :
    IsLocalThreading G (psi G M) ∧
    (∀ e ∈ G.edgeSet, psi G M e ≤ G.maxDegree - 1) ∧
    weightedLocalLength G ℓ (psi G M) = matchingWeight G ℓ M + ∑ e ∈ G.edgeFinset, ℓ e := by
  classical
  have hmatch := (SimpleGraph.Subgraph.isPerfectMatching_iff).1 hM
  choose mate hmate_adj hmate_uniq using hmatch
  have hmate_inv : ∀ w : OptVert G, mate (mate w) = w := fun w ↦
    (hmate_uniq (mate w) w (hmate_adj w).symm).symm
  -- Classify the mate of every stub `stub v u h j`: black, blue, or green.
  let aCount (v : V) (u : {u : V // G.Adj v u}) : ℕ :=
    (Finset.univ.filter fun j : Fin (G.maxDegree - 2) ↦
      ∃ i : Fin (G.degree v - 2), mate (.stub v u.1 u.2 j) = .hub v i).card
  let bCount (v : V) (u : {u : V // G.Adj v u}) : ℕ :=
    (Finset.univ.filter fun j : Fin (G.maxDegree - 2) ↦
      ∃ (w : V) (hw : G.Adj v w) (j' : Fin (G.maxDegree - 2)),
        w ≠ u.1 ∧ mate (.stub v u.1 u.2 j) = .stub v w hw j').card
  have hpsi_decomp : ∀ (v : V) (u : {u : V // G.Adj v u}),
      psi G M s(u.1, v) = 1 + aCount v u + bCount v u := by
    intro v u
    rw [Sym2.eq_swap, psi_mk_eq G M u.2, Set.ncard_eq_toFinset_card']
    let S := ({j : Fin (G.maxDegree - 2) |
      ¬ M.Adj (.stub v u.1 u.2 j) (.stub u.1 v u.2.symm j)}).toFinset
    let SA := Finset.univ.filter fun j : Fin (G.maxDegree - 2) ↦
      ∃ i : Fin (G.degree v - 2), mate (.stub v u.1 u.2 j) = .hub v i
    let SB := Finset.univ.filter fun j : Fin (G.maxDegree - 2) ↦
      ∃ (w : V) (hw : G.Adj v w) (j' : Fin (G.maxDegree - 2)),
        w ≠ u.1 ∧ mate (.stub v u.1 u.2 j) = .stub v w hw j'
    have hdisj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      rcases (Finset.mem_filter.1 hjA).2 with ⟨i, hi⟩
      rcases (Finset.mem_filter.1 hjB).2 with ⟨w, hw, j', _, hw'⟩
      rw [hi] at hw'
      cases hw'
    have hunion : S = SA ∪ SB := by
      ext j
      simp only [S, SA, SB, Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hnot
        have hadj : (optGraph G).Adj (.stub v u.1 u.2 j) (mate (.stub v u.1 u.2 j)) :=
          M.adj_sub (hmate_adj _)
        cases hm : mate (.stub v u.1 u.2 j) with
        | hub v' i =>
          rw [hm] at hadj
          have hv : v' = v := (optGraph_adj_hub_stub G v' v u.1 i u.2 j).1 hadj.symm
          subst hv
          exact Or.inl ⟨i, rfl⟩
        | stub v' w hw j' =>
          rw [hm] at hadj
          rcases (optGraph_adj_stub_stub G v u.1 v' w u.2 hw j j').1 hadj with
            ⟨hv', hu', hj'⟩ | ⟨hv', hne⟩
          · subst hv'
            subst hu'
            subst hj'
            exact absurd (hm ▸ hmate_adj (.stub v u.1 u.2 j)) hnot
          · subst hv'
            exact Or.inr ⟨w, hw, j', hne.symm, rfl⟩
      · rintro (⟨i, hi⟩ | ⟨w, hw, j', _, hw'⟩) hblack
        · have hEq := hmate_uniq _ _ hblack
          rw [hi] at hEq
          cases hEq
        · have hEq := hmate_uniq _ _ hblack
          rw [hw'] at hEq
          injection hEq with hv_eq
          exact G.ne_of_adj u.2 hv_eq.symm
    have hcard : S.card = SA.card + SB.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    change 1 + S.card = 1 + SA.card + SB.card
    omega
  -- Sum of `aCount` over `u ∈ N(v)` equals `d(v) - 2`.
  have hsum_a : ∀ v : V, ∑ u : {u : V // G.Adj v u}, aCount v u = G.degree v - 2 := by
    intro v
    let Aset : Finset ((u : {u : V // G.Adj v u}) × Fin (G.maxDegree - 2)) :=
      Finset.univ.filter fun p ↦
        ∃ i : Fin (G.degree v - 2), mate (.stub v p.1.1 p.1.2 p.2) = .hub v i
    have hA_sum : Aset.card = ∑ u : {u : V // G.Adj v u}, aCount v u := by
      simp only [Aset, aCount, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
    rw [← hA_sum]
    have hfin : (Finset.univ : Finset (Fin (G.degree v - 2))).card = G.degree v - 2 := by simp
    rw [← hfin]
    have hhub_mate : ∀ i : Fin (G.degree v - 2),
        ∃ (u : {u : V // G.Adj v u}) (j : Fin (G.maxDegree - 2)),
          mate (.hub v i) = .stub v u.1 u.2 j := by
      intro i
      have hadj : (optGraph G).Adj (.hub v i) (mate (.hub v i)) := M.adj_sub (hmate_adj _)
      cases hm : mate (.hub v i) with
      | hub v' i' =>
        rw [hm] at hadj
        exact absurd hadj (optGraph_adj_hub_hub G v v' i i')
      | stub v' u h j =>
        rw [hm] at hadj
        have hv : v = v' := (optGraph_adj_hub_stub G v v' u i h j).1 hadj
        subst hv
        exact ⟨⟨u, h⟩, j, rfl⟩
    choose uOf jOf hOf using hhub_mate
    symm
    refine Finset.card_bij (fun i _ ↦ ⟨uOf i, jOf i⟩) ?_ ?_ ?_
    · intro i _
      simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨i, ?_⟩
      rw [← hOf i, hmate_inv]
    · intro i₁ _ i₂ _ hEq
      have hstub : OptVert.stub (G := G) v (uOf i₁).1 (uOf i₁).2 (jOf i₁) =
          OptVert.stub (G := G) v (uOf i₂).1 (uOf i₂).2 (jOf i₂) :=
        congrArg (fun p : (u : {u : V // G.Adj v u}) × Fin (G.maxDegree - 2) ↦
          OptVert.stub (G := G) v p.1.1 p.1.2 p.2) hEq
      have hEq' : mate (.hub v i₁) = mate (.hub v i₂) := by rw [hOf i₁, hOf i₂, hstub]
      have hhub_eq := congrArg mate hEq'
      rw [hmate_inv, hmate_inv] at hhub_eq
      injection hhub_eq with _ hi_eq
    · intro p hp
      rcases (Finset.mem_filter.1 hp).2 with ⟨i, hi⟩
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have hEq : mate (.hub v i) = .stub v p.1.1 p.1.2 p.2 := by rw [← hi, hmate_inv]
      rw [hOf i] at hEq
      injection hEq with _ hu_eq hj_eq
      exact Sigma.ext (Subtype.ext hu_eq) (heq_of_eq hj_eq)
  -- Sum of `bCount` over `u ∈ N(v)` is even (green stubs at `v` are paired by `mate`).
  have hsum_b_even : ∀ v : V, Even (∑ u : {u : V // G.Adj v u}, bCount v u) := by
    intro v
    let Bset : Finset ((u : {u : V // G.Adj v u}) × Fin (G.maxDegree - 2)) :=
      Finset.univ.filter fun p ↦
        ∃ (w : V) (hw : G.Adj v w) (j' : Fin (G.maxDegree - 2)),
          w ≠ p.1.1 ∧ mate (.stub v p.1.1 p.1.2 p.2) = .stub v w hw j'
    have hB_sum : Bset.card = ∑ u : {u : V // G.Adj v u}, bCount v u := by
      simp only [Bset, bCount, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
    rw [← hB_sum, ← Fintype.card_coe]
    have hmateB : ∀ p : Bset,
        ∃ q : Bset, mate (.stub v p.1.1.1 p.1.1.2 p.1.2) = .stub v q.1.1.1 q.1.1.2 q.1.2 ∧
          q ≠ p := by
      intro p
      rcases (Finset.mem_filter.1 p.2).2 with ⟨w, hw, j', hne, hm⟩
      have hq_mem : (⟨⟨w, hw⟩, j'⟩ : (u : {u : V // G.Adj v u}) × Fin (G.maxDegree - 2)) ∈
          Bset := by
        simp only [Bset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨p.1.1.1, p.1.1.2, p.1.2, hne.symm, by rw [← hm, hmate_inv]⟩
      refine ⟨⟨⟨⟨w, hw⟩, j'⟩, hq_mem⟩, hm, ?_⟩
      intro hEq
      have hfst : w = p.1.1.1 := congrArg (fun x : Bset ↦ x.1.1.1) hEq
      exact hne hfst
    choose g hg_eq hg_ne using hmateB
    refine even_card_of_fixedPointFree_involution g (fun p ↦ ?_) hg_ne
    have h1 := hg_eq (g p)
    rw [← hg_eq p, hmate_inv] at h1
    injection h1 with _ hu_eq hj_eq
    exact Subtype.ext (Sigma.ext (Subtype.ext hu_eq.symm) (heq_of_eq hj_eq.symm))
  -- For every neighbor `u` of `v`, `bCount v u ≤ ∑_{w ≠ u} bCount v w`.
  have hb_dom : ∀ (v : V) (u : {u : V // G.Adj v u}),
      bCount v u ≤ ∑ w ∈ Finset.univ.erase u, bCount v w := by
    intro v u
    let Bu : Finset (Fin (G.maxDegree - 2)) :=
      Finset.univ.filter fun j : Fin (G.maxDegree - 2) ↦
        ∃ (w : V) (hw : G.Adj v w) (j' : Fin (G.maxDegree - 2)),
          w ≠ u.1 ∧ mate (.stub v u.1 u.2 j) = .stub v w hw j'
    let Bother : Finset ((w : {w : V // G.Adj v w}) × Fin (G.maxDegree - 2)) :=
      Finset.univ.filter fun p ↦
        p.1 ≠ u ∧
        ∃ (z : V) (hz : G.Adj v z) (j' : Fin (G.maxDegree - 2)),
          z ≠ p.1.1 ∧ mate (.stub v p.1.1 p.1.2 p.2) = .stub v z hz j'
    have hBother_card : Bother.card = ∑ w ∈ Finset.univ.erase u, bCount v w := by
      simp only [Bother, bCount, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
      have hinner : ∀ w : {w : V // G.Adj v w},
          (∑ j : Fin (G.maxDegree - 2),
            if w ≠ u ∧ ∃ z, ∃ (hz : G.Adj v z), ∃ j',
              z ≠ w.1 ∧ mate (.stub v w.1 w.2 j) = .stub v z hz j' then (1 : ℕ) else 0) =
          if w ≠ u then
            ∑ j : Fin (G.maxDegree - 2),
              if ∃ z, ∃ (hz : G.Adj v z), ∃ j',
                z ≠ w.1 ∧ mate (.stub v w.1 w.2 j) = .stub v z hz j' then 1 else 0
          else 0 := fun w ↦ by
        by_cases hwu : w = u
        · simp [hwu]
        · simp [hwu]
      rw [Finset.sum_congr rfl fun w _ ↦ hinner w, ← Finset.sum_filter]
      congr 1
      ext w; simp
    change Bu.card ≤ ∑ w ∈ Finset.univ.erase u, bCount v w
    rw [← hBother_card]
    have hmap : ∀ j ∈ Bu,
        ∃ p ∈ Bother, mate (.stub v u.1 u.2 j) = .stub v p.1.1 p.1.2 p.2 := by
      intro j hj
      rcases (Finset.mem_filter.1 hj).2 with ⟨w, hw, j', hne, hm⟩
      refine ⟨⟨⟨w, hw⟩, j'⟩, ?_, hm⟩
      simp only [Bother, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hEq ↦ hne (congrArg Subtype.val hEq), u.1, u.2, j, hne.symm, ?_⟩
      rw [← hm, hmate_inv]
    choose f hf_mem hf_eq using fun j : Bu ↦ hmap j.1 j.2
    calc
      Bu.card = Bu.attach.card := Finset.card_attach.symm
      _ ≤ Bother.card := by
        refine Finset.card_le_card_of_injOn (fun j ↦ f ⟨j.1, j.2⟩)
          (fun j _ ↦ hf_mem ⟨j.1, j.2⟩) ?_
        intro j₁ _ j₂ _ hEq
        have hstub : OptVert.stub (G := G) v (f ⟨j₁.1, j₁.2⟩).1.1 (f ⟨j₁.1, j₁.2⟩).1.2
              (f ⟨j₁.1, j₁.2⟩).2 =
            OptVert.stub (G := G) v (f ⟨j₂.1, j₂.2⟩).1.1 (f ⟨j₂.1, j₂.2⟩).1.2
              (f ⟨j₂.1, j₂.2⟩).2 :=
          congrArg (fun p : (w : {w : V // G.Adj v w}) × Fin (G.maxDegree - 2) ↦
            OptVert.stub (G := G) v p.1.1 p.1.2 p.2) hEq
        have hmEq : mate (.stub v u.1 u.2 j₁.1) = mate (.stub v u.1 u.2 j₂.1) := by
          rw [hf_eq ⟨j₁.1, j₁.2⟩, hf_eq ⟨j₂.1, j₂.2⟩, hstub]
        have hback := congrArg mate hmEq
        rw [hmate_inv, hmate_inv] at hback
        injection hback with _ _ hj_eq
        exact Subtype.ext hj_eq
  -- Helper reindexing sum over `G.neighborFinset v` to `{u : V // G.Adj v u}`.
  have hsum_reindex : ∀ (v : V),
      ∑ u ∈ G.neighborFinset v, psi G M s(u, v) =
        G.degree v + (∑ u : {u : V // G.Adj v u}, aCount v u) +
          ∑ u : {u : V // G.Adj v u}, bCount v u := by
    intro v
    have hbij : ∑ u ∈ G.neighborFinset v, psi G M s(u, v) =
        ∑ u : {u : V // G.Adj v u}, (1 + aCount v u + bCount v u) := by
      refine Finset.sum_bij (fun u hu ↦ ⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun u _ ↦ ⟨u.1, (SimpleGraph.mem_neighborFinset G v u.1).2 u.2, rfl⟩)
        (fun u hu ↦ hpsi_decomp v ⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩)
    rw [hbij, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one]
    rw [card_adj_subtype_eq_degree G v]
  -- Assemble `IsLocalThreading G (psi G M)`.
  have hloc : IsLocalThreading G (psi G M) :=
    { c1 := fun u v huv ↦ by rw [psi_mk_eq G M huv]; omega
      c2 := fun v ↦ by
        rw [hsum_reindex v, hsum_a v]
        rcases hsum_b_even v with ⟨k, hk⟩
        have hdv := hmin v
        exact ⟨G.degree v - 1 + k, by omega⟩
      c3 := fun u v huv ↦ by
        let u' : {w : V // G.Adj v w} := ⟨u, huv.symm⟩
        have hpsi_u : psi G M s(u, v) = 1 + aCount v u' + bCount v u' := hpsi_decomp v u'
        have hsum_er : ∑ w ∈ (G.neighborFinset v).erase u, psi G M s(w, v) =
            (G.degree v - 1) + (∑ w ∈ Finset.univ.erase u', aCount v w) +
              ∑ w ∈ Finset.univ.erase u', bCount v w := by
          have hbij : ∑ w ∈ (G.neighborFinset v).erase u, psi G M s(w, v) =
              ∑ w ∈ Finset.univ.erase u', (1 + aCount v w + bCount v w) := by
            refine Finset.sum_bij
              (fun w hw ↦ ⟨w, (SimpleGraph.mem_neighborFinset G v w).1
                (Finset.mem_of_mem_erase hw)⟩)
              (fun w hw ↦ Finset.mem_erase.2
                ⟨fun hEq ↦ (Finset.mem_erase.1 hw).1 (congrArg Subtype.val hEq),
                  Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun w hw ↦ ⟨w.1, Finset.mem_erase.2
                ⟨fun hEq ↦ (Finset.mem_erase.1 hw).1 (Subtype.ext hEq),
                  (SimpleGraph.mem_neighborFinset G v w.1).2 w.2⟩, rfl⟩)
              (fun w hw ↦ hpsi_decomp v
                ⟨w, (SimpleGraph.mem_neighborFinset G v w).1 (Finset.mem_of_mem_erase hw)⟩)
          rw [hbij, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
            smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ u'),
            Finset.card_univ]
          rw [card_adj_subtype_eq_degree G v]
        have ha_le : aCount v u' ≤ G.degree v - 2 := by
          rw [← hsum_a v]
          exact Finset.single_le_sum (f := aCount v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u')
        have hb_le : bCount v u' ≤ ∑ w ∈ Finset.univ.erase u', bCount v w := hb_dom v u'
        have hdv := hmin v
        rw [hpsi_u, hsum_er]
        omega
      c4 := fun v ↦ by
        rw [hsum_reindex v, hsum_a v]
        have hdv := hmin v
        omega }
  -- Bound `psi G M e ≤ G.maxDegree - 1`.
  have hmax : ∀ e ∈ G.edgeSet, psi G M e ≤ G.maxDegree - 1 := by
    intro e he
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
    have huv : G.Adj u v := he
    rw [psi_mk_eq G M huv, Set.ncard_eq_toFinset_card']
    have hcard_le : ({j : Fin (G.maxDegree - 2) |
        ¬ M.Adj (.stub u v huv j) (.stub v u huv.symm j)}).toFinset.card ≤ G.maxDegree - 2 := by
      calc
        ({j : Fin (G.maxDegree - 2) |
            ¬ M.Adj (.stub u v huv j) (.stub v u huv.symm j)}).toFinset.card
          ≤ (Finset.univ : Finset (Fin (G.maxDegree - 2))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = G.maxDegree - 2 := by simp
    have hΔ : 2 ≤ G.maxDegree := (hmin u).trans (G.degree_le_maxDegree u)
    omega
  -- Compute `matchingWeight G ℓ M` via `sum_edgeSet_eq_sum_verts_of_isPerfectMatching`.
  have hwt : weightedLocalLength G ℓ (psi G M) =
      matchingWeight G ℓ M + ∑ e ∈ G.edgeFinset, ℓ e := by
    let cost : OptVert G → ℝ
      | .hub _ _ => 0
      | .stub v u h j =>
          if M.Adj (.stub v u h j) (.stub u v h.symm j) then 0 else ℓ s(u, v) / 2
    have hdecomp : ∀ a b : OptVert G, M.Adj a b → optWeight G ℓ s(a, b) = cost a + cost b := by
      intro a b hab
      have hGadj : (optGraph G).Adj a b := M.adj_sub hab
      cases a with
      | hub v₁ i₁ =>
        cases b with
        | hub v₂ i₂ => exact absurd hGadj (optGraph_adj_hub_hub G v₁ v₂ i₁ i₂)
        | stub v₂ u₂ h₂ j₂ =>
          rw [optWeight_hub_stub]
          have hnot_black : ¬ M.Adj (.stub v₂ u₂ h₂ j₂) (.stub u₂ v₂ h₂.symm j₂) := by
            intro hbl
            have hEq := hM.1.eq_of_adj_left hab.symm hbl
            cases hEq
          simp [cost, hnot_black]
      | stub v₁ u₁ h₁ j₁ =>
        cases b with
        | hub v₂ i₂ =>
          rw [Sym2.eq_swap, optWeight_hub_stub]
          have hnot_black : ¬ M.Adj (.stub v₁ u₁ h₁ j₁) (.stub u₁ v₁ h₁.symm j₁) := by
            intro hbl
            have hEq := hM.1.eq_of_adj_left hab hbl
            cases hEq
          simp [cost, hnot_black]
        | stub v₂ u₂ h₂ j₂ =>
          rcases (optGraph_adj_stub_stub G v₁ u₁ v₂ u₂ h₁ h₂ j₁ j₂).1 hGadj with
            ⟨hv, hu, hj⟩ | ⟨hv, hne⟩
          · subst hv
            subst hu
            subst hj
            rw [optWeight_stub_black]
            have h1 : M.Adj (.stub v₁ u₁ h₁ j₁) (.stub u₁ v₁ h₁.symm j₁) := hab
            have h2 : M.Adj (.stub u₁ v₁ h₁.symm j₁) (.stub v₁ u₁ h₁ j₁) := hab.symm
            simp [cost, h1, h2]
          · subst hv
            rw [optWeight_stub_green]
            have hnot1 : ¬ M.Adj (.stub v₁ u₁ h₁ j₁) (.stub u₁ v₁ h₁.symm j₁) := by
              intro hbl
              have hEq := hM.1.eq_of_adj_left hab hbl
              injection hEq with hEqV
              exact G.ne_of_adj h₁ hEqV
            have hnot2 : ¬ M.Adj (.stub v₁ u₂ h₂ j₂) (.stub u₂ v₁ h₂.symm j₂) := by
              intro hbl
              have hEq := hM.1.eq_of_adj_left hab.symm hbl
              injection hEq with hEqV
              exact G.ne_of_adj h₂ hEqV
            simp only [cost, hnot1, hnot2, ↓reduceIte]
            ring
    have hMwt : matchingWeight G ℓ M = ∑ w : OptVert G, cost w := by
      rw [matchingWeight_eq]
      exact sum_edgeSet_eq_sum_verts_of_isPerfectMatching M hM (optWeight G ℓ) cost hdecomp
    have hsum_cost : ∑ w : OptVert G, cost w =
        ∑ v : V, ∑ u ∈ G.neighborFinset v,
          (ℓ s(u, v) / 2) * ((psi G M s(u, v) - 1 : ℕ) : ℝ) := by
      have h1 := Fintype.sum_equiv (optVertEquiv G) cost
        (fun x ↦ cost ((optVertEquiv G).symm x)) (fun w ↦ by rw [Equiv.symm_apply_apply])
      rw [h1, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
      have hhub_zero :
          ∑ v : V, ∑ i : Fin (G.degree v - 2), cost ((optVertEquiv G).symm (Sum.inl ⟨v, i⟩)) =
            0 := by
        simp [optVertEquiv, cost]
      rw [hhub_zero, zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_bij (fun u _ ↦ u.1)
        (fun u _ ↦ (SimpleGraph.mem_neighborFinset G v u.1).2 u.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩)
        (fun u _ ↦ ?_)
      change ∑ j : Fin (G.maxDegree - 2),
          (if M.Adj (.stub v u.1 u.2 j) (.stub u.1 v u.2.symm j) then (0 : ℝ)
            else ℓ s(u.1, v) / 2) =
        (ℓ s(u.1, v) / 2) * ((psi G M s(u.1, v) - 1 : ℕ) : ℝ)
      have hite :
          ∑ j : Fin (G.maxDegree - 2),
            (if M.Adj (.stub v u.1 u.2 j) (.stub u.1 v u.2.symm j) then (0 : ℝ)
              else ℓ s(u.1, v) / 2) =
          ∑ j : Fin (G.maxDegree - 2),
            (if ¬ M.Adj (.stub v u.1 u.2 j) (.stub u.1 v u.2.symm j) then ℓ s(u.1, v) / 2
              else (0 : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
      rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      rw [Sym2.eq_swap, psi_mk_eq G M u.2, Set.ncard_eq_toFinset_card', Nat.add_sub_cancel_left]
      congr 1
      ext j
      simp
    have h2 : 2 * matchingWeight G ℓ M =
        ∑ v : V, ∑ u ∈ G.neighborFinset v, ℓ s(u, v) * ((psi G M s(u, v) - 1 : ℕ) : ℝ) := by
      rw [hMwt, hsum_cost, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    have h3 : ∑ v : V, ∑ u ∈ G.neighborFinset v, ℓ s(u, v) * ((psi G M s(u, v) - 1 : ℕ) : ℝ) =
        2 * ∑ e ∈ G.edgeFinset, ℓ e * ((psi G M e - 1 : ℕ) : ℝ) := by
      have h := sum_neighborFinset_weighted_eq_two_mul G
        (fun e ↦ ℓ e * ((psi G M e - 1 : ℕ) : ℝ)) (fun _ ↦ 1)
      simpa only [Nat.cast_one, mul_one, weightedLocalLength_eq] using h
    have h4 : ∑ e ∈ G.edgeFinset, ℓ e * ((psi G M e - 1 : ℕ) : ℝ) + ∑ e ∈ G.edgeFinset, ℓ e =
        weightedLocalLength G ℓ (psi G M) := by
      rw [weightedLocalLength_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hge1 : 1 ≤ psi G M e := by
        obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
        exact hloc.c1 u v ((SimpleGraph.mem_edgeFinset).1 he)
      have hcast : ((psi G M e - 1 : ℕ) : ℝ) + 1 = (psi G M e : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hge1
      calc
        ℓ e * ((psi G M e - 1 : ℕ) : ℝ) + ℓ e = ℓ e * (((psi G M e - 1 : ℕ) : ℝ) + 1) := by ring
        _ = ℓ e * (psi G M e : ℝ) := by rw [hcast]
    linarith
  exact ⟨hloc, hmax, hwt⟩

/-- **Claim 4.6 (`lm:matching-to-threading`), unweighted form (`main.tex:623–671`)**:
If `M` is a perfect matching of `\hat{H}`, then `ψ(M)` is a valid local threading of `G` with
`ψ(M)(e) ≤ Δ - 1` and length `matchingWeight G (fun _ ↦ 1) M + m`. -/
theorem matching_to_threading (hmin : ∀ v : V, 2 ≤ G.degree v)
    (M : (optGraph G).Subgraph) (hM : M.IsPerfectMatching) :
    IsLocalThreading G (psi G M) ∧
    (∀ e ∈ G.edgeSet, psi G M e ≤ G.maxDegree - 1) ∧
    (localLength G (psi G M) : ℝ) = matchingWeight G (fun _ ↦ 1) M + (G.edgeFinset.card : ℝ) := by
  obtain ⟨hloc, hmax, hwt⟩ := weighted_matching_to_threading G hmin (fun _ ↦ (1 : ℝ)) M hM
  refine ⟨hloc, hmax, ?_⟩
  rw [weightedLocalLength_eq] at hwt
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hwt
  rwa [← localLength_eq] at hwt

/-- **Claim 4.7 (`main.tex:680–697`)**: For every local threading `x` of `G` (with `δ(G) ≥ 2`)
satisfying `x_e ≤ Δ - 1` on every edge, there exists a perfect matching `M` of `\tilde{H}` such
that `ψ(M) = x` on `E(G)` (and consequently `matchingWeight G ℓ M + ∑_{e ∈ E} ℓ(e) =
weightedLocalLength G ℓ x` for every weight function `ℓ`). -/
theorem exists_perfectMatching_psi_eq (hmin : ∀ v : V, 2 ≤ G.degree v)
    (x : Sym2 V → ℕ) (hx : IsLocalThreading G x)
    (hmax : ∀ e ∈ G.edgeSet, x e ≤ G.maxDegree - 1) :
    ∃ M : (optGraph G).Subgraph,
      M.IsPerfectMatching ∧
      (∀ e ∈ G.edgeSet, psi G M e = x e) ∧
      (∀ ℓ : Sym2 V → ℝ,
        weightedLocalLength G ℓ x = matchingWeight G ℓ M + ∑ e ∈ G.edgeFinset, ℓ e) := by
  classical
  -- Step 1: At each vertex `v`, invoke Algorithm 1 (`exists_redundant_edges_and_tree_degrees`) on
  -- `{u : V // G.Adj v u}` to split `x s(u, v) = x'_v(u) + pairListDeg R_v u`.
  have hdecomp : ∀ v : V,
      ∃ (R : List ({u : V // G.Adj v u} × {u : V // G.Adj v u}))
        (x' : {u : V // G.Adj v u} → ℕ),
        (∀ p ∈ R, p.1 ≠ p.2) ∧
        (∀ u, 1 ≤ x' u) ∧
        (∑ u, x' u = 2 * (G.degree v - 1)) ∧
        (∀ u, x' u + pairListDeg R u = x s(u.1, v)) := by
    intro v
    have hcard : Fintype.card {u : V // G.Adj v u} = G.degree v := card_adj_subtype_eq_degree G v
    have hsum_eq : ∑ u : {u : V // G.Adj v u}, x s(u.1, v) =
        ∑ u ∈ G.neighborFinset v, x s(u, v) :=
      Finset.sum_bij (fun u _ ↦ u.1)
        (fun u _ ↦ (SimpleGraph.mem_neighborFinset G v u.1).2 u.2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun u hu ↦ ⟨⟨u, (SimpleGraph.mem_neighborFinset G v u).1 hu⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    obtain ⟨R, x', hRne, hx'1, hx'sum, hx'deg, _⟩ :=
      exists_redundant_edges_and_tree_degrees (ι := {u : V // G.Adj v u})
        (by rw [hcard]; exact hmin v)
        (fun u ↦ x s(u.1, v))
        (fun u ↦ hx.c1 u.1 v u.2.symm)
        (by rw [hsum_eq]; exact hx.c2 v)
        (fun u ↦ by
          have her : ∑ w ∈ Finset.univ.erase u, x s(w.1, v) =
              ∑ w ∈ (G.neighborFinset v).erase u.1, x s(w, v) :=
            Finset.sum_bij (fun w _ ↦ w.1)
              (fun w hw ↦ Finset.mem_erase.2
                ⟨fun hEq ↦ (Finset.mem_erase.1 hw).1 (Subtype.ext hEq),
                  (SimpleGraph.mem_neighborFinset G v w.1).2 w.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun w hw ↦ ⟨⟨w, (SimpleGraph.mem_neighborFinset G v w).1
                (Finset.mem_of_mem_erase hw)⟩,
                Finset.mem_erase.2
                  ⟨fun hEq ↦ (Finset.mem_erase.1 hw).1 (congrArg Subtype.val hEq),
                    Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [her]
          exact hx.c3 u.1 v u.2.symm)
        (by rw [hsum_eq, hcard]; exact hx.c4 v)
    rw [hcard] at hx'sum
    exact ⟨R, x', hRne, hx'1, hx'sum, hx'deg⟩
  choose R x' hRne hx'1 hx'sum hx'deg using hdecomp
  let aVal (v : V) (u : {u : V // G.Adj v u}) : ℕ := x' v u - 1
  let bVal (v : V) (u : {u : V // G.Adj v u}) : ℕ := pairListDeg (R v) u
  have hab_sum : ∀ (v : V) (u : {u : V // G.Adj v u}),
      aVal v u + bVal v u = x s(v, u.1) - 1 := by
    intro v u
    have h1 := hx'1 v u
    have h2 := hx'deg v u
    rw [Sym2.eq_swap] at h2
    dsimp only [aVal, bVal]
    omega
  have hx_bound : ∀ (v : V) (u : {u : V // G.Adj v u}),
      x s(v, u.1) - 1 ≤ G.maxDegree - 2 := by
    intro v u
    have h1 := hmax s(v, u.1) u.2
    have hΔ : 2 ≤ G.maxDegree := (hmin v).trans (G.degree_le_maxDegree v)
    omega
  -- Step 2: Blue bijection at each `v` between `Fin (d(v) - 2)` and `{ (u, j) | j < aVal v u }`.
  let BlueStub (v : V) :=
    { p : (u : {u : V // G.Adj v u}) × Fin (G.maxDegree - 2) // p.2.val < aVal v p.1 }
  have hblue_equiv : ∀ v : V, Nonempty (Fin (G.degree v - 2) ≃ BlueStub v) := by
    intro v
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_fin]
    have hcard_blue : Fintype.card (BlueStub v) =
        ∑ u : {u : V // G.Adj v u}, aVal v u := by
      rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hle : aVal v u ≤ G.maxDegree - 2 := by
        have h1 := hab_sum v u; have h2 := hx_bound v u; omega
      have hfilt : ∑ j : Fin (G.maxDegree - 2), (if j.val < aVal v u then 1 else 0) =
          (Finset.univ.filter fun j : Fin (G.maxDegree - 2) ↦ j.val < aVal v u).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [hfilt]
      exact (Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
        (fun _ _ _ _ hEq ↦ Fin.ext hEq)
        (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.1 hk) hle⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩)).trans
        (Finset.card_range _)
    have hcard_nb : Fintype.card {u : V // G.Adj v u} = G.degree v := card_adj_subtype_eq_degree G v
    have hsum_a : ∑ u : {u : V // G.Adj v u}, aVal v u + G.degree v =
        ∑ u : {u : V // G.Adj v u}, x' v u := by
      have hadd : ∑ u : {u : V // G.Adj v u}, (aVal v u + 1) =
          ∑ u : {u : V // G.Adj v u}, x' v u :=
        Finset.sum_congr rfl fun u _ ↦ by have := hx'1 v u; dsimp [aVal]; omega
      rw [← hadd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one, hcard_nb]
    have hdv := hmin v
    have hxs := hx'sum v
    omega
  let eBlue : (v : V) → Fin (G.degree v - 2) ≃ BlueStub v := fun v ↦ (hblue_equiv v).some
  -- Step 3: Green bijection at each `(v, u)` between `[aVal v u, x s(v, u) - 1)` and
  -- half-edges of `R v` incident to `u`.
  let rEnd (v : V) (p : Fin (R v).length × Bool) : {u : V // G.Adj v u} :=
    if p.2 then (R v)[p.1.val].2 else (R v)[p.1.val].1
  let GreenStub (v : V) (u : {u : V // G.Adj v u}) :=
    { j : Fin (G.maxDegree - 2) // aVal v u ≤ j.val ∧ j.val < x s(v, u.1) - 1 }
  let GreenHalf (v : V) (u : {u : V // G.Adj v u}) :=
    { p : Fin (R v).length × Bool // rEnd v p = u }
  have hgreen_equiv : ∀ (v : V) (u : {u : V // G.Adj v u}),
      Nonempty (GreenStub v u ≃ GreenHalf v u) := by
    intro v u
    refine ⟨Fintype.equivOfCardEq ?_⟩
    have hcard_stub : Fintype.card (GreenStub v u) = bVal v u := by
      rw [Fintype.card_subtype]
      have h1 := hab_sum v u
      have h2 := hx_bound v u
      exact (Finset.card_bij (fun j _ ↦ j.val - aVal v u)
        (fun j hj ↦ by
          have := (Finset.mem_filter.1 hj).2
          exact Finset.mem_range.2 (by omega))
        (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
          have h1' := (Finset.mem_filter.1 hj₁).2
          have h2' := (Finset.mem_filter.1 hj₂).2
          exact Fin.ext (by omega))
        (fun k hk ↦ by
          have hk' := Finset.mem_range.1 hk
          exact ⟨⟨aVal v u + k, by omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
            by dsimp only; omega⟩)).trans
        (Finset.card_range _)
    have hcard_half : Fintype.card (GreenHalf v u) = bVal v u := by
      rw [Fintype.card_subtype]
      have hpart :
          (Finset.univ.filter fun p : Fin (R v).length × Bool ↦ rEnd v p = u).card =
            (Finset.univ.filter fun k : Fin (R v).length ↦ (R v)[k.val].1 = u).card +
            (Finset.univ.filter fun k : Fin (R v).length ↦ (R v)[k.val].2 = u).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, rEnd, ↓reduceIte, Bool.false_eq_true, Finset.sum_add_distrib,
          Finset.card_eq_sum_ones, Finset.sum_filter]
        omega
      have hfilt_len : ∀ (P : ({u : V // G.Adj v u} × {u : V // G.Adj v u}) → Bool),
          (Finset.univ.filter fun k : Fin (R v).length ↦ P (R v)[k.val] = true).card =
            ((R v).filter P).length := by
        intro P
        suffices ∀ (L : List ({u : V // G.Adj v u} × {u : V // G.Adj v u})),
            (Finset.univ.filter fun k : Fin L.length ↦ P L[k.val] = true).card =
              (L.filter P).length from this (R v)
        intro L
        induction L with
        | nil => simp
        | cons a tl ih =>
          rw [List.filter_cons]
          have hsplit : (Finset.univ.filter fun k : Fin (a :: tl).length ↦
              P (a :: tl)[k.val] = true).card =
              (if P a = true then 1 else 0) +
                (Finset.univ.filter fun k : Fin tl.length ↦ P tl[k.val] = true).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            change (∑ k : Fin (tl.length + 1), if P (a :: tl)[k.val] = true then 1 else 0) = _
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
              Finset.card_eq_sum_ones, Finset.sum_filter]
            rfl
          rw [hsplit, ih]
          cases hPa : P a <;> simp; omega
      have h1 := hfilt_len (fun p ↦ decide (p.1 = u))
      have h2 := hfilt_len (fun p ↦ decide (p.2 = u))
      simp only [decide_eq_true_eq] at h1 h2
      rw [hpart, h1, h2]
      dsimp only [bVal]
      rw [pairListDeg_eq]
    rw [hcard_stub, hcard_half]
  let eGreen : (v : V) → (u : {u : V // G.Adj v u}) → GreenStub v u ≃ GreenHalf v u :=
    fun v u ↦ (hgreen_equiv v u).some
  -- Package `eGreen v` as a single bijection `eG v` between all green stubs at `v` and half-edges.
  let eG (v : V) : ((u : {w : V // G.Adj v w}) × GreenStub v u) ≃ Fin (R v).length × Bool :=
    { toFun := fun ⟨u, j⟩ ↦ (eGreen v u j).1
      invFun := fun p ↦ ⟨rEnd v p, (eGreen v (rEnd v p)).symm ⟨p, rfl⟩⟩
      left_inv := fun ⟨u, j⟩ ↦ by
        have hp : rEnd v (eGreen v u j).1 = u := (eGreen v u j).2
        have haux : ∀ (z : {w : V // G.Adj v w}) (hz : z = u) (hq : rEnd v (eGreen v u j).1 = z),
            (⟨z, (eGreen v z).symm ⟨(eGreen v u j).1, hq⟩⟩ :
              (w : {w : V // G.Adj v w}) × GreenStub v w) = ⟨u, j⟩ := by
          rintro z rfl hq
          have hsub : (⟨(eGreen v z j).1, hq⟩ : GreenHalf v z) = eGreen v z j := Subtype.ext rfl
          rw [hsub, (eGreen v z).symm_apply_apply]
        exact haux (rEnd v (eGreen v u j).1) hp rfl
      right_inv := fun p ↦ congrArg Subtype.val ((eGreen v (rEnd v p)).apply_symm_apply ⟨p, rfl⟩) }
  let greenFlip (v : V) (s : (u : {w : V // G.Adj v w}) × GreenStub v u) :
      (u : {w : V // G.Adj v w}) × GreenStub v u :=
    (eG v).symm ((eG v s).1, !(eG v s).2)
  have hgreenFlip_inv : ∀ (v : V) (s : (u : {w : V // G.Adj v w}) × GreenStub v u),
      greenFlip v (greenFlip v s) = s := by
    intro v s
    dsimp only [greenFlip]
    rw [(eG v).apply_symm_apply]
    have hbool : (((eG v s).1, !(eG v s).2).1, !((eG v s).1, !(eG v s).2).2) = eG v s := by
      cases eG v s; simp
    rw [hbool, (eG v).symm_apply_apply]
  have hgreenFlip_ne : ∀ (v : V) (s : (u : {w : V // G.Adj v w}) × GreenStub v u),
      (greenFlip v s).1 ≠ s.1 := by
    intro v s
    dsimp only [greenFlip, eG]
    have hp_end : rEnd v (eGreen v s.1 s.2).1 = s.1 := (eGreen v s.1 s.2).2
    have hne_pair := hRne v (R v)[(eGreen v s.1 s.2).1.1.val]
      (List.getElem_mem (eGreen v s.1 s.2).1.1.isLt)
    rw [← hp_end]
    cases hb : (eGreen v s.1 s.2).1.2 <;> simp [rEnd, hb, hne_pair, hne_pair.symm]
  -- Step 4: Define the fixed-point-free involution `f : OptVert G → OptVert G`.
  let f : OptVert G → OptVert G
    | .hub v i =>
      let p := (eBlue v i).1
      .stub v p.1.1 p.1.2 p.2
    | .stub v u h j =>
      if h1 : j.val < aVal v ⟨u, h⟩ then
        .hub v ((eBlue v).symm ⟨⟨⟨u, h⟩, j⟩, h1⟩)
      else if h2 : j.val < x s(v, u) - 1 then
        let s' := greenFlip v ⟨⟨u, h⟩, ⟨j, Nat.le_of_not_lt h1, h2⟩⟩
        .stub v s'.1.1 s'.1.2 s'.2.1
      else
        .stub u v h.symm j
  have hf_inv : ∀ w : OptVert G, f (f w) = w := by
    intro w
    cases w with
    | hub v i =>
      dsimp only [f]
      have h1 : (eBlue v i).1.2.val < aVal v (eBlue v i).1.1 := (eBlue v i).2
      simp only [h1, ↓reduceDIte]
      have hback : (eBlue v).symm ⟨⟨⟨(eBlue v i).1.1.1, (eBlue v i).1.1.2⟩, (eBlue v i).1.2⟩, h1⟩ =
          i := (eBlue v).symm_apply_apply i
      rw [hback]
    | stub v u h j =>
      dsimp only [f]
      by_cases h1 : j.val < aVal v ⟨u, h⟩
      · simp only [h1, ↓reduceDIte]
        have hfst : (eBlue v ((eBlue v).symm ⟨⟨⟨u, h⟩, j⟩, h1⟩)).1 = ⟨⟨u, h⟩, j⟩ :=
          congrArg Subtype.val ((eBlue v).apply_symm_apply ⟨⟨⟨u, h⟩, j⟩, h1⟩)
        rw [hfst]
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : j.val < x s(v, u) - 1
        · simp only [h2, ↓reduceDIte]
          let s : (w : {w : V // G.Adj v w}) × GreenStub v w :=
            ⟨⟨u, h⟩, ⟨j, Nat.le_of_not_lt h1, h2⟩⟩
          let s' := greenFlip v s
          have hnot1 : ¬ s'.2.1.val < aVal v s'.1 := Nat.not_lt.2 s'.2.2.1
          have hlt2 : s'.2.1.val < x s(v, s'.1.1) - 1 := s'.2.2.2
          change f (.stub v s'.1.1 s'.1.2 s'.2.1) = .stub v u h j
          dsimp only [f]
          simp only [Subtype.eta, hnot1, hlt2, ↓reduceDIte]
          have hinv := hgreenFlip_inv v s
          have hres : greenFlip v ⟨s'.1, ⟨s'.2.1, Nat.le_of_not_lt hnot1, hlt2⟩⟩ = s := hinv
          exact congrArg (fun t : (w : {w : V // G.Adj v w}) × GreenStub v w ↦
            OptVert.stub (G := G) v t.1.1 t.1.2 t.2.1) hres
        · simp only [h2, ↓reduceDIte]
          have h2' : ¬ j.val < x s(u, v) - 1 := by rwa [Sym2.eq_swap]
          have h1' : ¬ j.val < aVal u ⟨v, h.symm⟩ := by
            have := hab_sum u ⟨v, h.symm⟩; dsimp only at this; omega
          simp only [h1', h2', ↓reduceDIte]
  have hf_adj : ∀ w : OptVert G, (optGraph G).Adj w (f w) := by
    intro w
    cases w with
    | hub v i =>
      dsimp only [f]
      exact (optGraph_adj_hub_stub G v v _ i _ _).2 rfl
    | stub v u h j =>
      dsimp only [f]
      by_cases h1 : j.val < aVal v ⟨u, h⟩
      · simp only [h1, ↓reduceDIte]
        exact ((optGraph_adj_hub_stub G v v u _ h j).2 rfl).symm
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : j.val < x s(v, u) - 1
        · simp only [h2, ↓reduceDIte]
          have hne := hgreenFlip_ne v ⟨⟨u, h⟩, ⟨j, Nat.le_of_not_lt h1, h2⟩⟩
          have hne_u : u ≠ (greenFlip v ⟨⟨u, h⟩, ⟨j, Nat.le_of_not_lt h1, h2⟩⟩).1.1 :=
            fun hEq ↦ hne (Subtype.ext hEq.symm)
          exact (optGraph_adj_stub_stub G v u v _ h _ j _).2 (Or.inr ⟨rfl, hne_u⟩)
        · simp only [h2, ↓reduceDIte]
          exact (optGraph_adj_stub_stub G v u u v h h.symm j j).2 (Or.inl ⟨rfl, rfl, rfl⟩)
  let M : (optGraph G).Subgraph := subgraphOfInvolution (optGraph G) f hf_inv hf_adj
  have hM : M.IsPerfectMatching :=
    subgraphOfInvolution_isPerfectMatching (optGraph G) f hf_inv hf_adj
  have hpsi_eq : ∀ e ∈ G.edgeSet, psi G M e = x e := by
    intro e he
    obtain ⟨u, v, rfl⟩ : ∃ u v, e = s(u, v) := by rcases e with ⟨a, b⟩; exact ⟨a, b, rfl⟩
    have huv : G.Adj u v := he
    rw [psi_mk_eq G M huv]
    have hset : ({j : Fin (G.maxDegree - 2) |
        ¬ M.Adj (.stub u v huv j) (.stub v u huv.symm j)}) =
        {j : Fin (G.maxDegree - 2) | j.val < x s(u, v) - 1} := by
      ext j
      simp only [Set.mem_ofPred_eq, M, subgraphOfInvolution_adj_iff, f]
      by_cases h1 : j.val < aVal u ⟨v, huv⟩
      · have hlt : j.val < x s(u, v) - 1 := by
          have := hab_sum u ⟨v, huv⟩; dsimp only at this; omega
        simp only [h1, ↓reduceDIte, hlt, iff_true]
        intro hEq; cases hEq
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : j.val < x s(u, v) - 1
        · simp only [h2, ↓reduceDIte, iff_true]
          intro hEq
          injection hEq with huv_eq
          exact G.ne_of_adj huv huv_eq
        · simp only [h2, ↓reduceDIte, not_true_eq_false]
    rw [hset, Set.ncard_eq_toFinset_card']
    have hle : x s(u, v) - 1 ≤ G.maxDegree - 2 := hx_bound u ⟨v, huv⟩
    have hcard : ({j : Fin (G.maxDegree - 2) | j.val < x s(u, v) - 1}).toFinset.card =
        x s(u, v) - 1 := by
      exact (Finset.card_bij (fun j _ ↦ j.val)
        (fun j hj ↦ Finset.mem_range.2 (Set.mem_toFinset.1 hj))
        (fun _ _ _ _ hEq ↦ Fin.ext hEq)
        (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.1 hk) hle⟩,
          Set.mem_toFinset.2 (Finset.mem_range.1 hk), rfl⟩)).trans
        (Finset.card_range _)
    rw [hcard]
    have h1 := hx.c1 u v huv
    omega
  refine ⟨M, hM, hpsi_eq, fun ℓ ↦ ?_⟩
  have hwt := (weighted_matching_to_threading G hmin ℓ M hM).2.2
  have hlen_eq : weightedLocalLength G ℓ (psi G M) = weightedLocalLength G ℓ x := by
    rw [weightedLocalLength_eq, weightedLocalLength_eq]
    exact Finset.sum_congr rfl fun e he ↦ by rw [hpsi_eq e ((SimpleGraph.mem_edgeFinset).1 he)]
  rw [← hlen_eq, hwt]

/-- **Theorem 4.8 (`thm:weightoptimalgtoh`), local form**: `G` (with `δ(G) ≥ 2`) has a local
threading of weighted length `W + ∑_{e ∈ E} ℓ(e)` with `x_e ≤ Δ - 1` on every edge if and only if
`\tilde{H}` has a perfect matching of weight `W`. -/
theorem exists_weighted_localThreading_iff_exists_perfectMatching
    (hmin : ∀ v : V, 2 ≤ G.degree v) (ℓ : Sym2 V → ℝ) (W : ℝ) :
    (∃ x : Sym2 V → ℕ,
      IsLocalThreading G x ∧
      (∀ e ∈ G.edgeSet, x e ≤ G.maxDegree - 1) ∧
      weightedLocalLength G ℓ x = W + ∑ e ∈ G.edgeFinset, ℓ e) ↔
    (∃ M : (optGraph G).Subgraph,
      M.IsPerfectMatching ∧ matchingWeight G ℓ M = W) := by
  constructor
  · rintro ⟨x, hx, hmax, hlen⟩
    obtain ⟨M, hM, _, hwt⟩ := exists_perfectMatching_psi_eq G hmin x hx hmax
    have hW := hwt ℓ
    exact ⟨M, hM, by linarith⟩
  · rintro ⟨M, hM, hW⟩
    obtain ⟨hloc, hmax, hwt⟩ := weighted_matching_to_threading G hmin ℓ M hM
    exact ⟨psi G M, hloc, hmax, by linarith⟩

/-- **Theorem 4.8 (`thm:weightoptimalgtoh`), global form**: a connected graph `G` (with `δ(G) ≥ 2`)
has a global graph threading of weighted length `W + ∑_{e ∈ E} ℓ(e)` traversing every edge at most
`Δ - 1` times if and only if `\tilde{H}` has a perfect matching of weight `W`. -/
theorem exists_weighted_graphThreading_iff_exists_perfectMatching
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v) (ℓ : Sym2 V → ℝ) (W : ℝ) :
    (∃ T : GraphThreading G,
      (∀ e ∈ G.edgeSet, walkEdgeCount T.walk e ≤ G.maxDegree - 1) ∧
      walkWeightedLength T.walk ℓ = W + ∑ e ∈ G.edgeFinset, ℓ e) ↔
    (∃ M : (optGraph G).Subgraph,
      M.IsPerfectMatching ∧ matchingWeight G ℓ M = W) := by
  rw [← exists_weighted_localThreading_iff_exists_perfectMatching G hmin ℓ W]
  constructor
  · rintro ⟨T, hmax, hlen⟩
    refine ⟨walkEdgeCount T.walk, T.isLocalThreading G, hmax, ?_⟩
    rw [T.weightedLocalLength_walkEdgeCount G ℓ, hlen]
  · rintro ⟨x, hx, hmax, hlen⟩
    obtain ⟨T, hcount, _, hwt⟩ := exists_graphThreading_of_isLocalThreading G hconn hmin x hx
    refine ⟨T, fun e he ↦ by rw [hcount e he]; exact hmax e he, ?_⟩
    rw [hwt ℓ, hlen]

/-- **Theorem 4.5 (`thm:optimalgtoh`), local form**: `G` (with `δ(G) ≥ 2`) has a local threading of
length `W + m` with `x_e ≤ Δ - 1` on every edge if and only if `\hat{H}` has a perfect matching of
weight `W`. -/
theorem exists_localThreading_iff_exists_perfectMatching
    (hmin : ∀ v : V, 2 ≤ G.degree v) (W : ℝ) :
    (∃ x : Sym2 V → ℕ,
      IsLocalThreading G x ∧
      (∀ e ∈ G.edgeSet, x e ≤ G.maxDegree - 1) ∧
      (localLength G x : ℝ) = W + (G.edgeFinset.card : ℝ)) ↔
    (∃ M : (optGraph G).Subgraph,
      M.IsPerfectMatching ∧ matchingWeight G (fun _ ↦ 1) M = W) := by
  have h := exists_weighted_localThreading_iff_exists_perfectMatching G hmin (fun _ ↦ (1 : ℝ)) W
  have hrew : ∀ x : Sym2 V → ℕ,
      weightedLocalLength G (fun _ ↦ (1 : ℝ)) x = (localLength G x : ℝ) := fun x ↦ by
    rw [weightedLocalLength_eq, localLength_eq]
    simp
  have hsum : ∑ _e ∈ G.edgeFinset, (1 : ℝ) = (G.edgeFinset.card : ℝ) := by simp
  simpa only [hrew, hsum] using h

/-- **Theorem 4.5 (`thm:optimalgtoh`), global form**: a connected graph `G` (with `δ(G) ≥ 2`) has a
global graph threading of length `W + m` traversing every edge at most `Δ - 1` times if and only if
`\hat{H}` has a perfect matching of weight `W`. -/
theorem exists_graphThreading_iff_exists_perfectMatching
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v) (W : ℝ) :
    (∃ T : GraphThreading G,
      (∀ e ∈ G.edgeSet, walkEdgeCount T.walk e ≤ G.maxDegree - 1) ∧
      (T.walk.length : ℝ) = W + (G.edgeFinset.card : ℝ)) ↔
    (∃ M : (optGraph G).Subgraph,
      M.IsPerfectMatching ∧ matchingWeight G (fun _ ↦ 1) M = W) := by
  rw [← exists_localThreading_iff_exists_perfectMatching G hmin W]
  constructor
  · rintro ⟨T, hmax, hlen⟩
    refine ⟨walkEdgeCount T.walk, T.isLocalThreading G, hmax, ?_⟩
    rw [T.localLength_walkEdgeCount G, hlen]
  · rintro ⟨x, hx, hmax, hlen⟩
    obtain ⟨T, hcount, hTlen, _⟩ := exists_graphThreading_of_isLocalThreading G hconn hmin x hx
    exact ⟨T, fun e he ↦ by rw [hcount e he]; exact hmax e he, by rw [hTlen, hlen]⟩

omit [DecidableEq V] in
/-- For every connected graph `G` with `δ(G) ≥ 2`, the auxiliary graph `\hat{H}` / `\tilde{H}`
always admits a perfect matching (`main.tex:700`). -/
theorem exists_optGraph_perfectMatching
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ∃ M : (optGraph G).Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨xOpt, hOpt, _⟩ := exists_isOptimalLocalThreading G hmin
  have hloc := ((isOptimalLocalThreading_iff G xOpt).1 hOpt).1
  have hmax := optimal_max_visits_le G hconn hmin xOpt hOpt
  obtain ⟨M, hM, _, _⟩ := exists_perfectMatching_psi_eq G hmin xOpt hloc hmax
  exact ⟨M, hM⟩

/-- **Weighted Optimal Threading reduction (`main.tex:728`)**: if `M` is a minimum-weight perfect
matching of `\tilde{H}` (for positive edge lengths `ℓ`), then `ψ(M)` is a weighted optimal local
threading of `G`. -/
theorem isWeightedOptimalLocalThreading_psi_of_minWeight
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (ℓ : Sym2 V → ℝ) (hℓ : ∀ e ∈ G.edgeSet, 0 < ℓ e)
    (M : (optGraph G).Subgraph) (hM : M.IsPerfectMatching)
    (hminM : ∀ M' : (optGraph G).Subgraph, M'.IsPerfectMatching →
      matchingWeight G ℓ M ≤ matchingWeight G ℓ M') :
    IsWeightedOptimalLocalThreading G ℓ (psi G M) := by
  obtain ⟨hloc, _, hwt⟩ := weighted_matching_to_threading G hmin ℓ M hM
  rw [isWeightedOptimalLocalThreading_iff]
  refine ⟨hloc, fun y hy ↦ ?_⟩
  obtain ⟨xOpt, hxOpt⟩ := exists_isWeightedOptimalLocalThreading G hmin ℓ hℓ
  have hopt_loc := ((isWeightedOptimalLocalThreading_iff G ℓ xOpt).1 hxOpt).1
  have hopt_max := weighted_optimal_max_visits_le G hconn hmin ℓ hℓ xOpt hxOpt
  obtain ⟨MOpt, hMOpt, _, hwtOpt⟩ := exists_perfectMatching_psi_eq G hmin xOpt hopt_loc hopt_max
  have hle_M := hminM MOpt hMOpt
  have hle_y := ((isWeightedOptimalLocalThreading_iff G ℓ xOpt).1 hxOpt).2 y hy
  have hOpt_eq := hwtOpt ℓ
  linarith

/-- **Optimal Threading reduction (`main.tex:700`)**: if `M` is a minimum-weight perfect matching
of `\hat{H}`, then `ψ(M)` is an optimal unweighted local threading of `G`. -/
theorem isOptimalLocalThreading_psi_of_minWeight
    (hconn : G.Connected) (hmin : ∀ v : V, 2 ≤ G.degree v)
    (M : (optGraph G).Subgraph) (hM : M.IsPerfectMatching)
    (hminM : ∀ M' : (optGraph G).Subgraph, M'.IsPerfectMatching →
      matchingWeight G (fun _ ↦ 1) M ≤ matchingWeight G (fun _ ↦ 1) M') :
    IsOptimalLocalThreading G (psi G M) := by
  have hw := isWeightedOptimalLocalThreading_psi_of_minWeight G hconn hmin
    (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_lt_one) M hM hminM
  rw [isOptimalLocalThreading_iff]
  refine ⟨((isWeightedOptimalLocalThreading_iff G _ _).1 hw).1, fun y hy ↦ ?_⟩
  have hle := ((isWeightedOptimalLocalThreading_iff G _ _).1 hw).2 y hy
  rw [weightedLocalLength_eq, weightedLocalLength_eq] at hle
  simp only [one_mul, ← Nat.cast_sum] at hle
  rw [← localLength_eq, ← localLength_eq] at hle
  exact Nat.cast_le.1 hle

end OptimalMatchingReduction

section OptGraphSizeBounds

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact vertex count of `\hat{H}` / `\tilde{H}` (`main.tex:710`):
`|V(\hat{H})| = ∑_v (d(v) - 2) + 2m(Δ - 2)`. -/
theorem card_optVert_eq :
    Fintype.card (OptVert G) =
      (∑ v : V, (G.degree v - 2)) + 2 * G.edgeFinset.card * (G.maxDegree - 2) := by
  classical
  rw [Fintype.card_congr (optVertEquiv G), Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sigma]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ by simp
  · have h1 : ∀ v : V,
        Fintype.card ({u : V // G.Adj v u} × Fin (G.maxDegree - 2)) =
          G.degree v * (G.maxDegree - 2) := by
      intro v
      rw [Fintype.card_prod, Fintype.card_fin, card_adj_subtype_eq_degree G v]
    rw [Finset.sum_congr rfl fun v _ ↦ h1 v, ← Finset.sum_mul,
      SimpleGraph.sum_degrees_eq_twice_card_edges]

/-- Vertex-count upper bound for `\hat{H}` / `\tilde{H}` (`main.tex:710`):
`|V(\hat{H})| ≤ n(Δ - 2) + 2m(Δ - 2)`. -/
theorem card_optVert_le :
    Fintype.card (OptVert G) ≤
      Fintype.card V * (G.maxDegree - 2) + 2 * G.edgeFinset.card * (G.maxDegree - 2) := by
  rw [card_optVert_eq]
  refine Nat.add_le_add_right ?_ _
  calc
    ∑ v : V, (G.degree v - 2) ≤ ∑ _v : V, (G.maxDegree - 2) :=
      Finset.sum_le_sum fun v _ ↦ Nat.sub_le_sub_right (G.degree_le_maxDegree v) 2
    _ = Fintype.card V * (G.maxDegree - 2) := by simp

/-- Edge-count upper bound for `\hat{H}` / `\tilde{H}` (`main.tex:710`):
`|E(\hat{H})| ≤ mΔ + nΔ⁴`. -/
theorem card_edgeFinset_optGraph_le [DecidableEq V] :
    (optGraph G).edgeFinset.card ≤
      G.edgeFinset.card * G.maxDegree + Fintype.card V * G.maxDegree ^ 4 := by
  classical
  have hhs := (optGraph G).sum_degrees_eq_twice_card_edges
  have hcard_adj : ∀ v : V, Fintype.card {u : V // G.Adj v u} = G.degree v :=
    card_adj_subtype_eq_degree G
  have hsum_deg : ∑ w : OptVert G, (optGraph G).degree w =
      (∑ v : V, ∑ i : Fin (G.degree v - 2), (optGraph G).degree (.hub v i)) +
      ∑ v : V, ∑ u : {u : V // G.Adj v u}, ∑ j : Fin (G.maxDegree - 2),
        (optGraph G).degree (.stub v u.1 u.2 j) := by
    have h1 := Fintype.sum_equiv (optVertEquiv G) (fun w ↦ (optGraph G).degree w)
      (fun x ↦ (optGraph G).degree ((optVertEquiv G).symm x))
      (fun w ↦ by rw [Equiv.symm_apply_apply])
    rw [h1, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_prod_type]
    rfl
  -- Degree of a hub `v_i` is at most `d(v) * (Δ - 2) ≤ Δ²`.
  have hhub_deg : ∀ (v : V) (i : Fin (G.degree v - 2)),
      (optGraph G).degree (.hub v i) ≤ G.maxDegree ^ 2 := by
    intro v i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hle : ((optGraph G).neighborFinset (.hub v i)).card ≤
        ((G.neighborFinset v) ×ˢ Finset.range G.maxDegree).card := by
      refine Finset.card_le_card_of_injOn
        (fun w ↦ match w with
          | .hub _ _ => (v, 0)
          | .stub _ u _ j => (u, j.val)) ?_ ?_
      · intro w hw
        have hadj := (SimpleGraph.mem_neighborFinset (optGraph G) (.hub v i) w).1 hw
        cases w with
        | hub v' i' => exact absurd hadj (optGraph_adj_hub_hub G v v' i i')
        | stub v' u h j =>
          have hv : v = v' := (optGraph_adj_hub_stub G v v' u i h j).1 hadj
          subst hv
          refine Finset.mem_product.2 ⟨(SimpleGraph.mem_neighborFinset G v u).2 h,
            Finset.mem_range.2 ?_⟩
          dsimp only
          have hj := j.isLt
          omega
      · intro w₁ hw₁ w₂ hw₂ hEq
        have hadj₁ := (SimpleGraph.mem_neighborFinset (optGraph G) (.hub v i) w₁).1 hw₁
        have hadj₂ := (SimpleGraph.mem_neighborFinset (optGraph G) (.hub v i) w₂).1 hw₂
        cases w₁ with
        | hub v' i' => exact absurd hadj₁ (optGraph_adj_hub_hub G v v' i i')
        | stub v₁ u₁ h₁ j₁ =>
          cases w₂ with
          | hub v' i' => exact absurd hadj₂ (optGraph_adj_hub_hub G v v' i i')
          | stub v₂ u₂ h₂ j₂ =>
            have hv₁ : v = v₁ := (optGraph_adj_hub_stub G v v₁ u₁ i h₁ j₁).1 hadj₁
            have hv₂ : v = v₂ := (optGraph_adj_hub_stub G v v₂ u₂ i h₂ j₂).1 hadj₂
            subst hv₁
            subst hv₂
            dsimp only at hEq
            have hu : u₁ = u₂ := congrArg Prod.fst hEq
            subst hu
            have hj : j₁ = j₂ := Fin.ext (congrArg Prod.snd hEq)
            subst hj
            rfl
    rw [Finset.card_product, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_range] at hle
    calc
      ((optGraph G).neighborFinset (.hub v i)).card ≤ G.degree v * G.maxDegree := hle
      _ ≤ G.maxDegree * G.maxDegree := Nat.mul_le_mul_right _ (G.degree_le_maxDegree v)
      _ = G.maxDegree ^ 2 := by ring
  -- Degree of a stub `stub v u h j` is at most `1 + (d(v) - 2) + (d(v) - 1) * (Δ - 2) ≤ 1 + Δ²`.
  have hstub_deg : ∀ (v : V) (u : {u : V // G.Adj v u}) (j : Fin (G.maxDegree - 2)),
      (optGraph G).degree (.stub v u.1 u.2 j) ≤ 1 + G.maxDegree ^ 2 := by
    intro v u j
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let black : OptVert G := .stub u.1 v u.2.symm j
    let blues : Finset (OptVert G) := Finset.univ.image fun i : Fin (G.degree v - 2) ↦ .hub v i
    let greens : Finset (OptVert G) :=
      (Finset.univ.filter fun p : (w : {w : V // G.Adj v w}) × Fin (G.maxDegree - 2) ↦
        p.1 ≠ u).image fun p ↦ .stub v p.1.1 p.1.2 p.2
    have hsub : (optGraph G).neighborFinset (.stub v u.1 u.2 j) ⊆
        insert black (blues ∪ greens) := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset (optGraph G) _ w).1 hw
      cases w with
      | hub v' i =>
        have hv : v' = v := (optGraph_adj_hub_stub G v' v u.1 i u.2 j).1 hadj.symm
        subst hv
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩))
      | stub v' w' hw' j' =>
        rcases (optGraph_adj_stub_stub G v u.1 v' w' u.2 hw' j j').1 hadj with
          ⟨hv', hu', hj'⟩ | ⟨hv', hne⟩
        · subst hv'; subst hu'; subst hj'
          exact Finset.mem_insert_self _ _
        · subst hv'
          refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
          exact Finset.mem_image.2 ⟨⟨⟨w', hw'⟩, j'⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hEq ↦ hne (congrArg Subtype.val hEq).symm⟩,
            rfl⟩
    have hblues : blues.card ≤ G.degree v - 2 := by
      calc
        blues.card ≤ (Finset.univ : Finset (Fin (G.degree v - 2))).card := Finset.card_image_le
        _ = G.degree v - 2 := by simp
    have hgreens : greens.card ≤ (G.degree v - 1) * (G.maxDegree - 2) := by
      calc
        greens.card ≤ (Finset.univ.filter fun
            p : (w : {w : V // G.Adj v w}) × Fin (G.maxDegree - 2) ↦ p.1 ≠ u).card :=
          Finset.card_image_le
        _ = (G.degree v - 1) * (G.maxDegree - 2) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sigma]
          have h1 : ∀ w : {w : V // G.Adj v w},
              ∑ _j : Fin (G.maxDegree - 2), (if w ≠ u then (1 : ℕ) else 0) =
                if w ≠ u then G.maxDegree - 2 else 0 := fun w ↦ by
            split_ifs <;> simp
          rw [Finset.sum_congr rfl fun w _ ↦ h1 w, ← Finset.sum_filter, Finset.sum_const,
            smul_eq_mul]
          have hfilt : (Finset.univ.filter fun w : {w : V // G.Adj v w} ↦ w ≠ u) =
              Finset.univ.erase u := by ext w; simp
          rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard_adj v]
    have hdv : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    have hΔ : 2 ≤ G.maxDegree := by have := j.isLt; omega
    have hcard_le : ((optGraph G).neighborFinset (.stub v u.1 u.2 j)).card ≤
        1 + (G.degree v - 2) + (G.degree v - 1) * (G.maxDegree - 2) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le black (blues ∪ greens)
      have h3 := Finset.card_union_le blues greens
      omega
    have hbound : (G.degree v - 2) + (G.degree v - 1) * (G.maxDegree - 2) ≤ G.maxDegree ^ 2 := by
      calc
        (G.degree v - 2) + (G.degree v - 1) * (G.maxDegree - 2)
          ≤ G.maxDegree + (G.maxDegree - 1) * G.maxDegree := by
            refine Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
        _ = G.maxDegree ^ 2 := by
            cases hΔm : G.maxDegree with
            | zero => omega
            | succ k => simp; ring
    omega
  have hsum_hub : ∑ v : V, ∑ i : Fin (G.degree v - 2), (optGraph G).degree (.hub v i) ≤
      Fintype.card V * G.maxDegree ^ 4 := by
    calc
      ∑ v : V, ∑ i : Fin (G.degree v - 2), (optGraph G).degree (.hub v i)
        ≤ ∑ v : V, ∑ _i : Fin (G.degree v - 2), G.maxDegree ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun i _ ↦ hhub_deg v i
      _ = ∑ v : V, (G.degree v - 2) * G.maxDegree ^ 2 :=
          Finset.sum_congr rfl fun v _ ↦ by simp
      _ ≤ ∑ _v : V, G.maxDegree ^ 4 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hdv : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
          by_cases h0 : G.maxDegree = 0
          · rw [h0] at hdv ⊢; simp [Nat.le_zero.1 hdv]
          · have h1 : G.degree v - 2 ≤ G.maxDegree ^ 2 := by
              have hle1 : 1 ≤ G.maxDegree := by omega
              have hsq : G.maxDegree ≤ G.maxDegree * G.maxDegree :=
                Nat.le_mul_of_pos_right _ hle1
              rw [sq]; omega
            calc
              (G.degree v - 2) * G.maxDegree ^ 2 ≤ G.maxDegree ^ 2 * G.maxDegree ^ 2 :=
                Nat.mul_le_mul_right _ h1
              _ = G.maxDegree ^ 4 := by ring
      _ = Fintype.card V * G.maxDegree ^ 4 := by simp
  have hsum_stub :
      ∑ v : V, ∑ u : {u : V // G.Adj v u}, ∑ j : Fin (G.maxDegree - 2),
        (optGraph G).degree (.stub v u.1 u.2 j) ≤
        2 * G.edgeFinset.card * G.maxDegree + Fintype.card V * G.maxDegree ^ 4 := by
    calc
      ∑ v : V, ∑ u : {u : V // G.Adj v u}, ∑ j : Fin (G.maxDegree - 2),
          (optGraph G).degree (.stub v u.1 u.2 j)
        ≤ ∑ v : V, ∑ u : {u : V // G.Adj v u}, ∑ _j : Fin (G.maxDegree - 2),
            (1 + G.maxDegree ^ 2) :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun u _ ↦
            Finset.sum_le_sum fun j _ ↦ hstub_deg v u j
      _ = (∑ v : V, G.degree v * (G.maxDegree - 2)) +
          ∑ v : V, G.degree v * (G.maxDegree - 2) * G.maxDegree ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
              hcard_adj v]
            ring
      _ ≤ 2 * G.edgeFinset.card * G.maxDegree + Fintype.card V * G.maxDegree ^ 4 := by
          refine Nat.add_le_add ?_ ?_
          · calc
              ∑ v : V, G.degree v * (G.maxDegree - 2)
                ≤ ∑ v : V, G.degree v * G.maxDegree :=
                  Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              _ = (∑ v : V, G.degree v) * G.maxDegree := (Finset.sum_mul ..).symm
              _ = 2 * G.edgeFinset.card * G.maxDegree := by
                  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]
          · calc
              ∑ v : V, G.degree v * (G.maxDegree - 2) * G.maxDegree ^ 2
                ≤ ∑ _v : V, G.maxDegree * G.maxDegree * G.maxDegree ^ 2 := by
                  refine Finset.sum_le_sum fun v _ ↦ Nat.mul_le_mul_right _ ?_
                  exact Nat.mul_le_mul (G.degree_le_maxDegree v) (Nat.sub_le _ _)
              _ = Fintype.card V * G.maxDegree ^ 4 := by
                  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hmul2 : 2 * G.edgeFinset.card * G.maxDegree = 2 * (G.edgeFinset.card * G.maxDegree) := by
    ring
  omega

end OptGraphSizeBounds

end Papers.arxiv_2309_10122
