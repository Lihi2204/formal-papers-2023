module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Sonar, Ravi Srivastava, "On spectrum
   of corona product of duplication signed graph and its application", arXiv:2312.12843,
   https://arxiv.org/abs/2312.12843. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_12843.Basic

/-!
# Structural Properties of Duplication Add-Vertex Corona Signed Graphs

Structural combinatorics of `Γ₁ ⊛ Γ₂` (`dupAddVertexCoronaGraph G₁ G₂` and
`dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂`) from Sonar and Srivastava (`arXiv:2312.12843`):
- **Vertex counts and degrees**: `card_coronaVertex`, `degree_duplicationGraph_inl`,
  `degree_duplicationGraph_inr`, `degree_dupAddVertexCoronaGraph_u`,
  `degree_dupAddVertexCoronaGraph_a`, `degree_dupAddVertexCoronaGraph_w`.
- **Marked vertex and edge counts**: `posVertexCount`, `negVertexCount`,
  `posVertexCount_duplication`, `negVertexCount_duplication`, `posEdgeFinset`, `posEdgeCount`,
  `edgeCount`, `posEdgeCount_add_negEdgeCount`, `posEdgeCount_duplication`,
  `negEdgeCount_duplication`, `posEdgeCount_duplication_add_negEdgeCount`, `edgeCount_duplication`.
- **Table 1 edge counts and erratum repair**: `edgeCount_dupAddVertexCorona`, sharp repaired counts
  `posEdgeCount_dupAddVertexCorona` and `negEdgeCount_dupAddVertexCorona`, and concrete
  counterexamples `table1_posEdgeCount_counterexample` and `table1_negEdgeCount_counterexample`.
- **Triads and Table 2 counts**: `triadFinset`, `triadCount`, `triadNegCount`,
  `signedTriadFinset`, `signedTriadCount`, `sum_signedTriadCount`, `edgeByVertexSignsFinset`,
  `edgeCountByVertexSigns`, `signedTriadCount_dupAddVertexCorona_zero`, `_one`, `_two`, `_three`,
  and `triadCount_dupAddVertexCorona`.
- **Structural unbalance and balance criterion**: `HasUnbalancedCrossEdge`,
  `not_isBalanced_dupAddVertexCoronaSig_iff`, `not_isBalanced_canonicalDupAddVertexCoronaSig_iff`,
  and `not_isBalanced_dupAddVertexCoronaSig_of_not_isBalanced`. -/

@[expose] public section

open Finset SimpleGraph
namespace Papers.arxiv_2312_12843
/-! ### 1. Vertex Count and Vertex Degrees -/

section VertexCountAndDegrees
/-- Order of the duplication corona product: `|V(Γ₁ ⊛ Γ₂)| = |V₁| (2 + |V₂|)`. -/
theorem card_coronaVertex (V₁ V₂ : Type*) [Fintype V₁] [Fintype V₂] :
    Fintype.card (CoronaVertex V₁ V₂) = Fintype.card V₁ * (2 + Fintype.card V₂) := by
  change Fintype.card ((V₁ ⊕ V₁) ⊕ (V₂ × V₁)) = _
  simp only [Fintype.card_sum, Fintype.card_prod]; ring

/-- Degree of a first-copy vertex `.inl u` in `duplicationGraph G`. -/
theorem degree_duplicationGraph_inl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : (duplicationGraph G).degree (.inl u) = G.degree u := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ match x with | .inl v => v | .inr v => v) ?_ ?_
    (fun v hv ↦ ⟨.inr v, by simpa using hv, rfl⟩)
  · intro x hx; rw [(duplicationGraph G).mem_neighborFinset] at hx; rw [G.mem_neighborFinset]
    rcases x with v | v <;> [exact absurd hx (not_duplicationGraph_inl_inl G u v); exact hx]
  · intro x hx y hy hxy; rw [(duplicationGraph G).mem_neighborFinset] at hx hy
    rcases x with x | x <;> rcases y with y | y <;>
      first | exact absurd hx (not_duplicationGraph_inl_inl G u x) |
        exact absurd hy (not_duplicationGraph_inl_inl G u y) | exact congrArg Sum.inr hxy

/-- Degree of a duplicated vertex `.inr a` in `duplicationGraph G`. -/
theorem degree_duplicationGraph_inr {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) : (duplicationGraph G).degree (.inr a) = G.degree a :=
  let e : duplicationGraph G ≃g duplicationGraph G :=
    ⟨Equiv.sumComm V V, fun {x y} ↦ by rcases x with u | u <;> rcases y with v | v <;> simp⟩
  (e.degree_eq (.inr a)).symm.trans (degree_duplicationGraph_inl G a)

section CoronaDegrees
variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- Degree of an original vertex `u_i` in `G₁ ⊛ G₂`: `deg(u_i) = deg_{DG₁}(u_i)`. -/
theorem degree_dupAddVertexCoronaGraph_u (u : V₁) : (dupAddVertexCoronaGraph G₁ G₂).degree
    (.inl (.inl u)) = (duplicationGraph G₁).degree (.inl u) := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  rw [show (dupAddVertexCoronaGraph G₁ G₂).neighborFinset (.inl (.inl u)) =
      ((duplicationGraph G₁).neighborFinset (.inl u)).map ⟨Sum.inl, Sum.inl_injective⟩ by
    ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
    rcases x with (u' | a') | ⟨j, i⟩ <;> simp, Finset.card_map]

/-- Degree of an original vertex `u_i` in `G₁ ⊛ G₂` equals `G₁.degree u_i`. -/
theorem degree_dupAddVertexCoronaGraph_u_eq_degree (u : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).degree (.inl (.inl u)) = G₁.degree u :=
  (degree_dupAddVertexCoronaGraph_u G₁ G₂ u).trans (degree_duplicationGraph_inl G₁ u)

/-- Degree of an added vertex `a_i` in `G₁ ⊛ G₂`: `deg(a_i) = |V₂| + deg_{DG₁}(a_i)`. -/
theorem degree_dupAddVertexCoronaGraph_a (a : V₁) : (dupAddVertexCoronaGraph G₁ G₂).degree
    (.inl (.inr a)) = Fintype.card V₂ + (duplicationGraph G₁).degree (.inr a) := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  let A : Finset (CoronaVertex V₁ V₂) :=
    Finset.univ.map ⟨fun j ↦ .inr (j, a), fun _ _ h ↦ by simpa using h⟩
  let B : Finset (CoronaVertex V₁ V₂) :=
    ((duplicationGraph G₁).neighborFinset (.inr a)).map ⟨Sum.inl, Sum.inl_injective⟩
  rw [show (dupAddVertexCoronaGraph G₁ G₂).neighborFinset (.inl (.inr a)) = A ∪ B by
      ext x; simp only [A, B, SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_map,
        Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
      rcases x with (u' | a') | ⟨j, i⟩
      · simp
      · simp
      · exact ⟨fun h ↦ by cases h; exact Or.inl ⟨j, rfl⟩,
          fun h ↦ by rcases h with ⟨_, h'⟩ | ⟨_, _, h'⟩ <;> cases h'; rfl⟩,
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hx hy ↦ by
      rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨_, _, h⟩; cases h),
    Finset.card_map, Finset.card_map, Finset.card_univ]

/-- Degree of an added vertex `a_i` in `G₁ ⊛ G₂` equals `|V₂| + G₁.degree a_i`. -/
theorem degree_dupAddVertexCoronaGraph_a_eq_degree (a : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).degree (.inl (.inr a)) = Fintype.card V₂ + G₁.degree a := by
  rw [degree_dupAddVertexCoronaGraph_a, degree_duplicationGraph_inr]

/-- Degree of a copy vertex `v_j^i` in `G₁ ⊛ G₂`: `deg(v_j^i) = deg_{G₂}(v_j) + 1`. -/
theorem degree_dupAddVertexCoronaGraph_w (j : V₂) (i : V₁) :
    (dupAddVertexCoronaGraph G₁ G₂).degree (.inr (j, i)) = G₂.degree j + 1 := by
  classical
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  let copyNbrs : Finset (CoronaVertex V₁ V₂) :=
    (G₂.neighborFinset j).map ⟨fun j' ↦ .inr (j', i), fun _ _ h ↦ by simpa using h⟩
  rw [show (dupAddVertexCoronaGraph G₁ G₂).neighborFinset (.inr (j, i)) =
      insert (.inl (.inr i)) copyNbrs by
      ext x; simp only [copyNbrs, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
      rcases x with (u' | a') | ⟨j', i'⟩
      · simp
      · exact ⟨fun h ↦ by cases h; exact Or.inl rfl,
          fun h ↦ by rcases h with h | ⟨_, _, h⟩ <;> cases h; rfl⟩
      · exact ⟨fun ⟨hi, hj⟩ ↦ Or.inr ⟨j', hj, by simp [hi]⟩,
          fun h ↦ by rcases h with h | ⟨_, hk, h⟩ <;> cases h; exact ⟨rfl, hk⟩⟩,
    Finset.card_insert_of_notMem (by simp [copyNbrs]), Finset.card_map]
end CoronaDegrees
end VertexCountAndDegrees

/-! ### 2. Marked Vertex Counts and Edge Counts -/

section VertexAndEdgeCounts
section VertexMarks
variable {V : Type*} [Fintype V] (μ : V → ℤˣ)
/-- Number of positively marked vertices (`μ v = 1`). -/
def posVertexCount : ℕ := (Finset.univ.filter fun v ↦ μ v = 1).card
theorem posVertexCount_def : posVertexCount μ = (Finset.univ.filter fun v ↦ μ v = 1).card := rfl
/-- Number of negatively marked vertices (`μ v = -1`). -/
def negVertexCount : ℕ := (Finset.univ.filter fun v ↦ μ v = -1).card
theorem negVertexCount_def : negVertexCount μ = (Finset.univ.filter fun v ↦ μ v = -1).card := rfl
/-- Positive and negative vertex counts partition `V`. -/
theorem posVertexCount_add_negVertexCount :
    posVertexCount μ + negVertexCount μ = Fintype.card V := by
  rw [posVertexCount_def, negVertexCount_def, ← show (Finset.univ.filter fun v ↦ ¬ μ v = 1) =
      Finset.univ.filter fun v ↦ μ v = -1 by
      ext v; rcases Int.units_eq_one_or (μ v) with h | h <;> simp [h],
    Finset.card_filter_add_card_filter_not, Finset.card_univ]
private lemma card_filter_sumElim_eq (c : ℤˣ) :
    (Finset.univ.filter fun x : V ⊕ V ↦ Sum.elim μ μ x = c).card =
      2 * (Finset.univ.filter fun v ↦ μ v = c).card := by
  classical
  let s := Finset.univ.filter fun v ↦ μ v = c
  let s₁ : Finset (V ⊕ V) := s.map ⟨Sum.inl, Sum.inl_injective⟩
  let s₂ : Finset (V ⊕ V) := s.map ⟨Sum.inr, Sum.inr_injective⟩
  rw [show (Finset.univ.filter fun x : V ⊕ V ↦ Sum.elim μ μ x = c) = s₁ ∪ s₂ by
      ext (v | v) <;> simp [s, s₁, s₂],
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hx hy ↦ by
      rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨_, _, h⟩; cases h),
    Finset.card_map, Finset.card_map, two_mul]
/-- In `DΓ`, the count of positive vertices doubles: `N_1^+ = 2 N_u^+`. -/
theorem posVertexCount_duplication : posVertexCount (Sum.elim μ μ) = 2 * posVertexCount μ :=
  card_filter_sumElim_eq μ 1
/-- In `DΓ`, the count of negative vertices doubles: `N_1^- = 2 N_u^-`. -/
theorem negVertexCount_duplication : negVertexCount (Sum.elim μ μ) = 2 * negVertexCount μ :=
  card_filter_sumElim_eq μ (-1)
end VertexMarks

section EdgeCounts
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Finset of positive edges (`σ e = 1`) in `(G, σ)`. -/
def posEdgeFinset (σ : G.EdgeLabeling ℤˣ) : Finset (Sym2 V) :=
  (G.edgeFinset.attach.filter fun e ↦ σ ⟨e.1, mem_edgeFinset.mp e.2⟩ = 1).map
    ⟨Subtype.val, Subtype.val_injective⟩
theorem posEdgeFinset_def (σ : G.EdgeLabeling ℤˣ) : posEdgeFinset G σ =
    (G.edgeFinset.attach.filter fun e ↦ σ ⟨e.1, mem_edgeFinset.mp e.2⟩ = 1).map
      ⟨Subtype.val, Subtype.val_injective⟩ := rfl
@[simp, grind =] theorem mem_posEdgeFinset_iff {σ : G.EdgeLabeling ℤˣ} {e : Sym2 V} :
    e ∈ posEdgeFinset G σ ↔ ∃ h : e ∈ G.edgeSet, σ ⟨e, h⟩ = 1 := by
  simp only [posEdgeFinset_def, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, mem_edgeFinset]
  exact ⟨fun ⟨a, ha, hσ, hae⟩ ↦ hae ▸ ⟨ha, hσ⟩, fun ⟨he, hσ⟩ ↦ ⟨e, he, hσ, rfl⟩⟩
theorem sym2_mem_posEdgeFinset_iff {σ : G.EdgeLabeling ℤˣ} {u v : V} :
    s(u, v) ∈ posEdgeFinset G σ ↔ ∃ h : G.Adj u v, σ.get u v h = 1 := by
  simp only [mem_posEdgeFinset_iff, mem_edgeSet, EdgeLabeling.get_eq]
private lemma posEdgeFinset_subset (σ : G.EdgeLabeling ℤˣ) : posEdgeFinset G σ ⊆ G.edgeFinset :=
  fun _ h ↦ by rw [mem_posEdgeFinset_iff] at h; exact mem_edgeFinset.mpr h.1
private lemma negEdgeFinset_subset {σ : G.EdgeLabeling ℤˣ} : negEdgeFinset σ ⊆ G.edgeFinset :=
  fun _ h ↦ by rw [mem_negEdgeFinset_iff] at h; exact mem_edgeFinset.mpr h.1
private lemma sym2_mem_posEdgeFinset_of_adj {σ : G.EdgeLabeling ℤˣ} {u v : V} (h : G.Adj u v) :
    s(u, v) ∈ posEdgeFinset G σ ↔ σ.get u v h = 1 := by
  rw [sym2_mem_posEdgeFinset_iff]; exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨h, hs⟩⟩
private lemma sym2_mem_negEdgeFinset_of_adj {σ : G.EdgeLabeling ℤˣ} {u v : V} (h : G.Adj u v) :
    s(u, v) ∈ negEdgeFinset σ ↔ σ.get u v h = -1 := by
  rw [sym2_mem_negEdgeFinset_iff]; exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨h, hs⟩⟩
/-- Number of positive edges `|E^+ (G, σ)|`. -/
def posEdgeCount (σ : G.EdgeLabeling ℤˣ) : ℕ := (posEdgeFinset G σ).card
theorem posEdgeCount_def (σ : G.EdgeLabeling ℤˣ) :
    posEdgeCount G σ = (posEdgeFinset G σ).card := rfl
/-- Total number of edges `|E(G)|`. -/
def edgeCount : ℕ := G.edgeFinset.card
theorem edgeCount_def : edgeCount G = G.edgeFinset.card := rfl
/-- Positive and negative edge counts sum to the total edge count: `|E^+| + |E^-| = |E|`. -/
theorem posEdgeCount_add_negEdgeCount (σ : G.EdgeLabeling ℤˣ) :
    posEdgeCount G σ + negEdgeCount σ = edgeCount G := by
  rw [posEdgeCount_def, posEdgeFinset_def, negEdgeCount_def, negEdgeFinset_def, edgeCount_def,
    Finset.card_map, Finset.card_map, ← show (G.edgeFinset.attach.filter fun e ↦
        ¬ σ ⟨e.1, mem_edgeFinset.mp e.2⟩ = 1) =
      G.edgeFinset.attach.filter fun e ↦ σ ⟨e.1, mem_edgeFinset.mp e.2⟩ = -1 by
      ext e; simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      rcases Int.units_eq_one_or (σ ⟨e.1, mem_edgeFinset.mp e.2⟩) with h | h <;> simp [h],
    Finset.card_filter_add_card_filter_not, Finset.card_attach]
private lemma card_duplication_edge_subset (S : Finset (Sym2 (V ⊕ V))) (T : Finset (Sym2 V))
    (hS : S ⊆ (duplicationGraph G).edgeFinset) (hT : T ⊆ G.edgeFinset)
    (hiff : ∀ u v : V, G.Adj u v → (s((.inl u : V ⊕ V), .inr v) ∈ S ↔ s(u, v) ∈ T)) :
    S.card = 2 * T.card := by
  classical
  let f : Sym2 (V ⊕ V) → Sym2 V := Sym2.map (Sum.elim id id)
  have hmaps : ∀ e ∈ S, f e ∈ T := fun e he ↦ by
    have he' := mem_edgeFinset.mp (hS he); induction e using Sym2.ind with | _ x y =>
    rcases x with u | u <;> rcases y with v | v
    · exact absurd he' (not_duplicationGraph_inl_inl G u v)
    · exact (hiff u v he').mp he
    · rw [Sym2.eq_swap] at he; have h1 := (hiff v u he'.symm).mp he; rwa [Sym2.eq_swap] at h1
    · exact absurd he' (not_duplicationGraph_inr_inr G u v)
  have hfiber : ∀ e₀ ∈ T, (S.filter fun e ↦ f e = e₀).card = 2 := fun e₀ he₀ ↦ by
    have hadj₀ := mem_edgeFinset.mp (hT he₀); induction e₀ using Sym2.ind with | _ u v =>
    change G.Adj u v at hadj₀
    rw [show S.filter (fun e ↦ f e = s(u, v)) =
        {s((.inl u : V ⊕ V), .inr v), s((.inl v : V ⊕ V), .inr u)} by
      ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨he, hfe⟩ ↦ ?_, fun h ↦ ?_⟩
      · have he' := mem_edgeFinset.mp (hS he); induction e using Sym2.ind with | _ x y =>
        rcases x with a | a <;> rcases y with b | b
        · exact absurd he' (not_duplicationGraph_inl_inl G a b)
        · rcases (by simpa [f, Sym2.eq_iff] using hfe : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
        · rcases (by simpa [f, Sym2.eq_iff] using hfe : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inr Sym2.eq_swap; exact Or.inl Sym2.eq_swap]
        · exact absurd he' (not_duplicationGraph_inr_inr G a b)
      · rcases h with rfl | rfl <;> [exact ⟨(hiff u v hadj₀).mpr he₀, rfl⟩;
          exact ⟨(hiff v u hadj₀.symm).mpr (by rw [Sym2.eq_swap]; exact he₀),
            by simp [f, Sym2.eq_swap]⟩], Finset.card_pair (fun h ↦ by {
          rw [Sym2.eq_iff] at h; rcases h with ⟨h₁, _⟩ | ⟨h₁, _⟩ <;>
            [exact G.ne_of_adj hadj₀ (Sum.inl.inj h₁); cases h₁] })]
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber, Finset.sum_const,
    smul_eq_mul, mul_comm]
/-- Edge count of the duplication graph: `|E(DG)| = 2 |E(G)|`. -/
theorem edgeCount_duplication : edgeCount (duplicationGraph G) = 2 * edgeCount G :=
  card_duplication_edge_subset G _ _ Subset.rfl Subset.rfl fun u v h ↦ by simp [h]
/-- Positive edge count of `DΓ` doubles that of `Γ_μ`: `|DE^+| = 2 |E(Γ_μ)^+|`. -/
theorem posEdgeCount_duplication (μ : V → ℤˣ) : posEdgeCount (duplicationGraph G)
    (duplicationSignature G μ) = 2 * posEdgeCount G (muSignature G μ) :=
  card_duplication_edge_subset G _ _ (posEdgeFinset_subset _ _) (posEdgeFinset_subset _ _)
    fun _ _ h ↦ by rw [sym2_mem_posEdgeFinset_of_adj G h, sym2_mem_posEdgeFinset_of_adj
      (duplicationGraph G) (show (duplicationGraph G).Adj (.inl _) (.inr _) from h)]; simp
/-- Negative edge count of `DΓ` doubles that of `Γ_μ`: `|DE^-| = 2 |E(Γ_μ)^-|`. -/
theorem negEdgeCount_duplication (μ : V → ℤˣ) :
    negEdgeCount (duplicationSignature G μ) = 2 * negEdgeCount (muSignature G μ) :=
  card_duplication_edge_subset G _ _ (negEdgeFinset_subset _) (negEdgeFinset_subset _)
    fun _ _ h ↦ by rw [sym2_mem_negEdgeFinset_of_adj G h, sym2_mem_negEdgeFinset_of_adj
      (duplicationGraph G) (show (duplicationGraph G).Adj (.inl _) (.inr _) from h)]; simp
/-- In `DΓ`, positive and negative edge counts sum to `|DE|` (and `2 |E|`). -/
theorem posEdgeCount_duplication_add_negEdgeCount (μ : V → ℤˣ) :
    posEdgeCount (duplicationGraph G) (duplicationSignature G μ) +
      negEdgeCount (duplicationSignature G μ) = edgeCount (duplicationGraph G) :=
  posEdgeCount_add_negEdgeCount (duplicationGraph G) (duplicationSignature G μ)
end EdgeCounts
end VertexAndEdgeCounts

/-! ### 3. Table 1 Edge Counts and Erratum Counterexamples -/

section Table1
section CoronaEdgePartition
private def coronaDupEdgeEmb (V₁ V₂ : Type*) : Sym2 (V₁ ⊕ V₁) ↪ Sym2 (CoronaVertex V₁ V₂) :=
  ⟨Sym2.map Sum.inl, fun e₁ e₂ h ↦ by
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
    change s((Sum.inl a : CoronaVertex V₁ V₂), Sum.inl b) = s(Sum.inl c, Sum.inl d) at h
    rw [Sym2.eq_iff] at h ⊢; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp_all⟩
private def coronaCopyEdgeEmb (V₁ V₂ : Type*) : V₁ × Sym2 V₂ ↪ Sym2 (CoronaVertex V₁ V₂) :=
  ⟨fun p ↦ Sym2.map (fun j ↦ .inr (j, p.1)) p.2, fun ⟨i₁, e₁⟩ ⟨i₂, e₂⟩ h ↦ by
    induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
    change s((.inr (a, i₁) : CoronaVertex V₁ V₂), .inr (b, i₁)) = s(.inr (c, i₂), .inr (d, i₂)) at h
    rw [Sym2.eq_iff] at h; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> cases h₁ <;> cases h₂ <;> simp⟩
private def coronaCrossEdgeEmb (V₁ V₂ : Type*) : V₁ × V₂ ↪ Sym2 (CoronaVertex V₁ V₂) :=
  ⟨fun p ↦ s(.inl (.inr p.1), .inr (p.2, p.1)), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩ <;> cases h₁; cases h₂; rfl⟩
private lemma card_dupAddVertexCorona_edge_subset {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (S : Finset (Sym2 (CoronaVertex V₁ V₂)))
    (S₁ : Finset (Sym2 (V₁ ⊕ V₁))) (S₂ : Finset (Sym2 V₂)) (S₃ : Finset (V₁ × V₂))
    (hS : S ⊆ (dupAddVertexCoronaGraph G₁ G₂).edgeFinset) (h₁ : ∀ x y : V₁ ⊕ V₁,
      (duplicationGraph G₁).Adj x y → (coronaDupEdgeEmb V₁ V₂ s(x, y) ∈ S ↔ s(x, y) ∈ S₁))
    (h₁sub : S₁ ⊆ (duplicationGraph G₁).edgeFinset) (h₂ : ∀ i : V₁, ∀ j₁ j₂ : V₂, G₂.Adj j₁ j₂ →
      (coronaCopyEdgeEmb V₁ V₂ (i, s(j₁, j₂)) ∈ S ↔ s(j₁, j₂) ∈ S₂))
    (h₂sub : S₂ ⊆ G₂.edgeFinset) (h₃ : ∀ p : V₁ × V₂, coronaCrossEdgeEmb V₁ V₂ p ∈ S ↔ p ∈ S₃) :
    S.card = S₁.card + Fintype.card V₁ * S₂.card + S₃.card := by
  classical
  let A₁ := S₁.map (coronaDupEdgeEmb V₁ V₂)
  let A₂ := ((Finset.univ : Finset V₁) ×ˢ S₂).map (coronaCopyEdgeEmb V₁ V₂)
  let A₃ := S₃.map (coronaCrossEdgeEmb V₁ V₂)
  have h12 : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun _ ha hb ↦ by
    rcases Finset.mem_map.mp ha with ⟨e₁, _, rfl⟩; rcases Finset.mem_map.mp hb with ⟨⟨_, e₂⟩, _, he⟩
    induction e₁ using Sym2.ind with | _ _ _ => induction e₂ using Sym2.ind with | _ _ _ =>
    change s(.inr _, .inr _) = s((Sum.inl _ : CoronaVertex V₁ V₂), .inl _) at he
    rw [Sym2.eq_iff] at he; rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have h13 : Disjoint A₁ A₃ := Finset.disjoint_left.mpr fun _ ha hc ↦ by
    rcases Finset.mem_map.mp ha with ⟨e₁, _, rfl⟩; rcases Finset.mem_map.mp hc with ⟨⟨_, _⟩, _, he⟩
    induction e₁ using Sym2.ind with | _ _ _ =>
    change s(.inl (.inr _), .inr _) = s((Sum.inl _ : CoronaVertex V₁ V₂), .inl _) at he
    rw [Sym2.eq_iff] at he; rcases he with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have h23 : Disjoint A₂ A₃ := Finset.disjoint_left.mpr fun _ hb hc ↦ by
    rcases Finset.mem_map.mp hb with ⟨⟨_, e₂⟩, _, rfl⟩
    rcases Finset.mem_map.mp hc with ⟨⟨_, _⟩, _, he⟩; induction e₂ using Sym2.ind with | _ _ _ =>
    change s((.inl (.inr _) : CoronaVertex V₁ V₂), .inr _) = s(.inr _, .inr _) at he
    rw [Sym2.eq_iff] at he; rcases he with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  rw [show S = A₁ ∪ A₂ ∪ A₃ by
      ext e; simp only [A₁, A₂, A₃, Finset.mem_union, Finset.mem_map, Finset.mem_product,
        Finset.mem_univ, true_and]; refine ⟨fun he ↦ ?_, ?_⟩
      · have hadj := mem_edgeFinset.mp (hS he); induction e using Sym2.ind with | _ x y =>
        change (dupAddVertexCoronaGraph G₁ G₂).Adj x y at hadj
        rcases x with x | ⟨j₁, i₁⟩ <;> rcases y with y | ⟨j₂, i₂⟩
        · exact Or.inl <| Or.inl ⟨s(x, y), (h₁ x y hadj).mp he, rfl⟩
        · rcases x with u | a; · exact False.elim hadj
          change a = i₂ at hadj; subst hadj; exact Or.inr ⟨(a, j₂), (h₃ (a, j₂)).mp he, rfl⟩
        · rcases y with u' | a'; · exact False.elim hadj
          change i₁ = a' at hadj; subst hadj; rw [Sym2.eq_swap] at he
          exact Or.inr ⟨(i₁, j₁), (h₃ (i₁, j₁)).mp he, Sym2.eq_swap⟩
        · rcases hadj with ⟨hi, hj⟩; subst hi
          exact Or.inl <| Or.inr ⟨(i₁, s(j₁, j₂)), (h₂ i₁ j₁ j₂ hj).mp he, rfl⟩
      · rintro ((⟨e₁, he₁, rfl⟩ | ⟨⟨i, e₂⟩, he₂, rfl⟩) | ⟨p, hp, rfl⟩)
        · induction e₁ using Sym2.ind with | _ x y =>
            exact (h₁ x y (mem_edgeFinset.mp (h₁sub he₁))).mpr he₁
        · induction e₂ using Sym2.ind with | _ j₁ j₂ =>
            exact (h₂ i j₁ j₂ (mem_edgeFinset.mp (h₂sub he₂))).mpr he₂
        · exact (h₃ p).mpr hp,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12, Finset.card_map, Finset.card_map, Finset.card_map,
    Finset.card_product, Finset.card_univ]
private lemma card_prod_filter_mul_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (μ₁ : V₁ → ℤˣ) (μ₂ : V₂ → ℤˣ) (c : ℤˣ) :
    (Finset.univ.filter fun p : V₁ × V₂ ↦ μ₁ p.1 * μ₂ p.2 = c).card =
      if c = 1 then posVertexCount μ₁ * posVertexCount μ₂ + negVertexCount μ₁ * negVertexCount μ₂
      else posVertexCount μ₁ * negVertexCount μ₂ + negVertexCount μ₁ * posVertexCount μ₂ := by
  classical
  let P₁ := Finset.univ.filter fun i : V₁ ↦ μ₁ i = 1
  let N₁ := Finset.univ.filter fun i : V₁ ↦ μ₁ i = -1
  let P₂ := Finset.univ.filter fun j : V₂ ↦ μ₂ j = 1
  let N₂ := Finset.univ.filter fun j : V₂ ↦ μ₂ j = -1
  have hcalc : ∀ (c₀ : ℤˣ) (A B : Finset V₂),
      (∀ j : V₂, (μ₂ j = c₀ ↔ j ∈ A) ∧ (-μ₂ j = c₀ ↔ j ∈ B)) →
      (Finset.univ.filter fun p : V₁ × V₂ ↦ μ₁ p.1 * μ₂ p.2 = c₀).card =
        P₁.card * A.card + N₁.card * B.card := fun c₀ A B hAB ↦ by
    rw [show (Finset.univ.filter fun p : V₁ × V₂ ↦ μ₁ p.1 * μ₂ p.2 = c₀) = P₁ ×ˢ A ∪ N₁ ×ˢ B by
        ext ⟨i, j⟩; simp only [P₁, N₁, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rcases Int.units_eq_one_or (μ₁ i) with hi | hi <;>
          [simp [hi, (hAB j).1]; (rw [hi, neg_one_mul]; simp [(hAB j).2])],
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ by
        simp only [P₁, N₁, Finset.mem_product, Finset.mem_filter,
          Finset.mem_univ, true_and] at h₁ h₂
        exact absurd (h₁.1.symm.trans h₂.1) (by decide)), Finset.card_product, Finset.card_product]
  rcases Int.units_eq_one_or c with rfl | rfl <;> [
    rw [hcalc 1 P₂ N₂ (fun j ↦ by rcases Int.units_eq_one_or (μ₂ j) with hj | hj <;>
      simp [P₂, N₂, hj])];
    rw [hcalc (-1) N₂ P₂ (fun j ↦ by rcases Int.units_eq_one_or (μ₂ j) with hj | hj <;>
      simp [P₂, N₂, hj])]] <;> simp [posVertexCount_def, negVertexCount_def, P₁, N₁, P₂, N₂]
end CoronaEdgePartition

section Table1Theorems
variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
  (G₁ : SimpleGraph V₁) (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) (σ₂ : G₂.EdgeLabeling ℤˣ)
  (μ₂ : V₂ → ℤˣ) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
/-- Total edge count in `Γ₁ ⊛ Γ₂`: `|E| = |DE| + |V₁| |E₂| + |V₁| |V₂|`. -/
theorem edgeCount_dupAddVertexCorona : edgeCount (dupAddVertexCoronaGraph G₁ G₂) =
    edgeCount (duplicationGraph G₁) + Fintype.card V₁ * edgeCount G₂ +
      Fintype.card V₁ * Fintype.card V₂ := by
  simpa [edgeCount_def, Fintype.card_prod] using card_dupAddVertexCorona_edge_subset G₁ G₂
    (dupAddVertexCoronaGraph G₁ G₂).edgeFinset (duplicationGraph G₁).edgeFinset G₂.edgeFinset
    Finset.univ Subset.rfl
    (fun x y _ ↦ by change s((Sum.inl x : CoronaVertex V₁ V₂), Sum.inl y) ∈ _ ↔ _; simp)
    Subset.rfl (fun i j₁ j₂ _ ↦ by
      change s((.inr (j₁, i) : CoronaVertex V₁ V₂), .inr (j₂, i)) ∈ _ ↔ _; simp) Subset.rfl
    (fun ⟨i, j⟩ ↦ by change s((.inl (.inr i) : CoronaVertex V₁ V₂), .inr (j, i)) ∈ _ ↔ _; simp)
private lemma card_corona_signEdge_subset (c : ℤˣ)
    (S : Finset (Sym2 (CoronaVertex V₁ V₂))) (S₁ : Finset (Sym2 (V₁ ⊕ V₁))) (S₂ : Finset (Sym2 V₂))
    (hS : S ⊆ (dupAddVertexCoronaGraph G₁ G₂).edgeFinset)
    (hS₁ : S₁ ⊆ (duplicationGraph G₁).edgeFinset) (hS₂ : S₂ ⊆ G₂.edgeFinset)
    (hS_iff : ∀ u v (h : (dupAddVertexCoronaGraph G₁ G₂).Adj u v),
      s(u, v) ∈ S ↔ (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂).get u v h = c)
    (hS₁_iff : ∀ x y (h : (duplicationGraph G₁).Adj x y),
      s(x, y) ∈ S₁ ↔ (duplicationSignature G₁ μ₁).get x y h = c)
    (hS₂_iff : ∀ j₁ j₂ (h : G₂.Adj j₁ j₂), s(j₁, j₂) ∈ S₂ ↔ σ₂.get j₁ j₂ h = c) :
    S.card = S₁.card + Fintype.card V₁ * S₂.card +
      (if c = 1 then posVertexCount μ₁ * posVertexCount μ₂ + negVertexCount μ₁ * negVertexCount μ₂
       else posVertexCount μ₁ * negVertexCount μ₂ + negVertexCount μ₁ * posVertexCount μ₂) := by
  classical
  have h := card_dupAddVertexCorona_edge_subset G₁ G₂ S S₁ S₂
    (Finset.univ.filter fun p : V₁ × V₂ ↦ μ₁ p.1 * μ₂ p.2 = c) hS
    (fun x y hx ↦ by
      change s((Sum.inl x : CoronaVertex V₁ V₂), Sum.inl y) ∈ S ↔ s(x, y) ∈ S₁
      rw [hS_iff (.inl x) (.inl y) hx, hS₁_iff x y hx]; rfl) hS₁
    (fun i j₁ j₂ hj ↦ by
      change s((.inr (j₁, i) : CoronaVertex V₁ V₂), .inr (j₂, i)) ∈ S ↔ s(j₁, j₂) ∈ S₂
      rw [hS_iff (.inr (j₁, i)) (.inr (j₂, i)) ⟨rfl, hj⟩, hS₂_iff j₁ j₂ hj]; rfl) hS₂
    (fun ⟨i, j⟩ ↦ by
      change s((.inl (.inr i) : CoronaVertex V₁ V₂), .inr (j, i)) ∈ S ↔ _
      rw [hS_iff (.inl (.inr i)) (.inr (j, i)) (show (dupAddVertexCoronaGraph G₁ G₂).Adj
        (.inl (.inr i)) (.inr (j, i)) from rfl), dupAddVertexCoronaSig_get_inl_inr_inr]; simp)
  rwa [card_prod_filter_mul_eq] at h
/-- Sharp repaired positive edge count in `Γ₁ ⊛ Γ₂`, using single-copy vertex counts
`posVertexCount μ₁` and `negVertexCount μ₁`. -/
theorem posEdgeCount_dupAddVertexCorona :
    posEdgeCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) =
      posEdgeCount (duplicationGraph G₁) (duplicationSignature G₁ μ₁) +
        Fintype.card V₁ * posEdgeCount G₂ σ₂ +
        posVertexCount μ₁ * posVertexCount μ₂ + negVertexCount μ₁ * negVertexCount μ₂ := by
  simpa [posEdgeCount_def, add_assoc] using card_corona_signEdge_subset G₁ μ₁ G₂ σ₂ μ₂ 1
    (posEdgeFinset _ _) (posEdgeFinset _ _) (posEdgeFinset G₂ σ₂) (posEdgeFinset_subset _ _)
    (posEdgeFinset_subset _ _) (posEdgeFinset_subset _ _)
    (fun _ _ ↦ sym2_mem_posEdgeFinset_of_adj _) (fun _ _ ↦ sym2_mem_posEdgeFinset_of_adj _)
    (fun _ _ ↦ sym2_mem_posEdgeFinset_of_adj _)
/-- Sharp repaired negative edge count in `Γ₁ ⊛ Γ₂`, using single-copy vertex counts
`posVertexCount μ₁` and `negVertexCount μ₁`. -/
theorem negEdgeCount_dupAddVertexCorona : negEdgeCount (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) =
    negEdgeCount (duplicationSignature G₁ μ₁) + Fintype.card V₁ * negEdgeCount σ₂ +
      posVertexCount μ₁ * negVertexCount μ₂ + negVertexCount μ₁ * posVertexCount μ₂ := by
  simpa [negEdgeCount_def, show (-1 : ℤˣ) ≠ 1 by decide, add_assoc] using
    card_corona_signEdge_subset G₁ μ₁ G₂ σ₂ μ₂ (-1) (negEdgeFinset _) (negEdgeFinset _)
      (negEdgeFinset σ₂) (negEdgeFinset_subset _) (negEdgeFinset_subset _) (negEdgeFinset_subset _)
      (fun _ _ ↦ sym2_mem_negEdgeFinset_of_adj _) (fun _ _ ↦ sym2_mem_negEdgeFinset_of_adj _)
      (fun _ _ ↦ sym2_mem_negEdgeFinset_of_adj _)
end Table1Theorems

/-- Counterexample showing that the positive edge count formula using `N₁^±` on `DΓ₁` instead
of `N_u^±` on `U(Γ₁)` fails on `Γ₁ = K₂^+`, `Γ₂ = K₂^+` (`8 ≠ 12`). -/
theorem table1_posEdgeCount_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤; let σ : G.EdgeLabeling ℤˣ := allPositiveSignature G
    let μ : Fin 2 → ℤˣ := canonicalMarking G σ
    posEdgeCount (dupAddVertexCoronaGraph G G) (canonicalDupAddVertexCoronaSig G σ G σ) ≠
      posEdgeCount (duplicationGraph G) (canonicalDuplicationSignature G σ) +
        Fintype.card (Fin 2) * posEdgeCount G σ + posVertexCount (Sum.elim μ μ) * posVertexCount μ +
        negVertexCount (Sum.elim μ μ) * negVertexCount μ := by
  intro G σ μ; have hμ : μ = fun _ ↦ 1 := by ext v; fin_cases v <;> decide
  have hV : posVertexCount μ = 2 ∧ negVertexCount μ = 0 ∧ posEdgeCount G σ = 1 := by rw [hμ]; decide
  have hposDup : posEdgeCount (duplicationGraph G) (canonicalDuplicationSignature G σ) = 2 := by
    rw [canonicalDuplicationSignature_def, posEdgeCount_duplication, show posEdgeCount G
      (muSignature G (canonicalMarking G σ)) = 1 from by
        change posEdgeCount G (muSignature G μ) = 1; rw [hμ]; decide]
  rw [canonicalDupAddVertexCoronaSig_def, posEdgeCount_dupAddVertexCorona,
    ← canonicalDuplicationSignature_def, posVertexCount_duplication, negVertexCount_duplication,
    hposDup, hV.1, hV.2.1, hV.2.2]; omega
/-- Counterexample showing that the negative edge count formula using `N₁^±` on `DΓ₁` instead
of `N_u^±` on `U(Γ₁)` fails on `Γ₁ = K₂^+`, `Γ₂ = K₂^-` (`6 ≠ 10`). -/
theorem table1_negEdgeCount_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤; let σ₁ : G.EdgeLabeling ℤˣ := allPositiveSignature G
    let σ₂ : G.EdgeLabeling ℤˣ := fun _ ↦ -1; let μ₁ : Fin 2 → ℤˣ := canonicalMarking G σ₁
    let μ₂ : Fin 2 → ℤˣ := canonicalMarking G σ₂
    negEdgeCount (canonicalDupAddVertexCoronaSig G σ₁ G σ₂) ≠
      negEdgeCount (canonicalDuplicationSignature G σ₁) + Fintype.card (Fin 2) * negEdgeCount σ₂ +
        posVertexCount (Sum.elim μ₁ μ₁) * negVertexCount μ₂ +
        negVertexCount (Sum.elim μ₁ μ₁) * posVertexCount μ₂ := by
  intro G σ₁ σ₂ μ₁ μ₂; have hμ₁ : μ₁ = fun _ ↦ 1 := by ext v; fin_cases v <;> decide
  have hμ₂ : μ₂ = fun _ ↦ -1 := by ext v; fin_cases v <;> decide
  have hV₁ : posVertexCount μ₁ = 2 ∧ negVertexCount μ₁ = 0 := by rw [hμ₁]; decide
  have hV₂ : posVertexCount μ₂ = 0 ∧ negVertexCount μ₂ = 2 ∧ negEdgeCount σ₂ = 1 := by
    rw [hμ₂]; decide
  have hnegDup : negEdgeCount (canonicalDuplicationSignature G σ₁) = 0 := by
    rw [canonicalDuplicationSignature_def, negEdgeCount_duplication, show negEdgeCount
      (muSignature G (canonicalMarking G σ₁)) = 0 from by
        change negEdgeCount (muSignature G μ₁) = 0; rw [hμ₁]; decide]
  rw [canonicalDupAddVertexCoronaSig_def, negEdgeCount_dupAddVertexCorona,
    ← canonicalDuplicationSignature_def, posVertexCount_duplication, negVertexCount_duplication,
    hnegDup, hV₁.1, hV₁.2, hV₂.1, hV₂.2.1, hV₂.2.2]; omega
end Table1

/-! ### 4. Triads and Table 2 Counts -/

section TriadsAndTable2
section TriadDefs
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Finset of 3-cliques (triads) in `G`. -/
def triadFinset : Finset (Finset V) :=
  (Finset.univ.powersetCard 3).filter fun t ↦ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b
theorem triadFinset_def : triadFinset G =
    (Finset.univ.powersetCard 3).filter fun t ↦ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b := rfl
@[simp, grind =] theorem mem_triadFinset_iff {t : Finset V} :
    t ∈ triadFinset G ↔ t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → G.Adj a b := by
  simp [triadFinset_def]
/-- Total number of triads `|T(G)|`. -/
def triadCount : ℕ := (triadFinset G).card
theorem triadCount_def : triadCount G = (triadFinset G).card := rfl
/-- Number of negative edges contained in a vertex subset `t`. -/
def triadNegCount (σ : G.EdgeLabeling ℤˣ) (t : Finset V) : ℕ :=
  ((negEdgeFinset σ).filter fun e ↦ ∀ v ∈ e, v ∈ t).card
theorem triadNegCount_def (σ : G.EdgeLabeling ℤˣ) (t : Finset V) :
    triadNegCount G σ t = ((negEdgeFinset σ).filter fun e ↦ ∀ v ∈ e, v ∈ t).card := rfl
/-- Finset of triads in `(G, σ)` containing exactly `k` negative edges (`T_k`). -/
def signedTriadFinset (σ : G.EdgeLabeling ℤˣ) (k : ℕ) : Finset (Finset V) :=
  (triadFinset G).filter fun t ↦ triadNegCount G σ t = k
theorem signedTriadFinset_def (σ : G.EdgeLabeling ℤˣ) (k : ℕ) :
    signedTriadFinset G σ k = (triadFinset G).filter fun t ↦ triadNegCount G σ t = k := rfl
@[simp, grind =] theorem mem_signedTriadFinset_iff {σ : G.EdgeLabeling ℤˣ} {k : ℕ} {t : Finset V} :
    t ∈ signedTriadFinset G σ k ↔ t ∈ triadFinset G ∧ triadNegCount G σ t = k := by
  simp [signedTriadFinset_def]
/-- Number of triads `|T_k(G, σ)|` containing `k` negative edges. -/
def signedTriadCount (σ : G.EdgeLabeling ℤˣ) (k : ℕ) : ℕ := (signedTriadFinset G σ k).card
theorem signedTriadCount_def (σ : G.EdgeLabeling ℤˣ) (k : ℕ) :
    signedTriadCount G σ k = (signedTriadFinset G σ k).card := rfl
private lemma triadNegCount_triple (σ : G.EdgeLabeling ℤˣ) {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (e₁ : G.Adj a b) (e₂ : G.Adj a c) (e₃ : G.Adj b c) :
    triadNegCount G σ {a, b, c} = (if σ.get a b e₁ = -1 then 1 else 0) +
      (if σ.get a c e₂ = -1 then 1 else 0) + (if σ.get b c e₃ = -1 then 1 else 0) := by
  classical
  have h12 : s(a, b) ≠ s(a, c) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact hbc h; exact hab h.symm]
  have h13 : s(a, b) ≠ s(b, c) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hab h; exact hac h]
  have h23 : s(a, c) ≠ s(b, c) := fun h ↦ by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hab h; exact hbc h.symm]
  rw [triadNegCount_def, show (negEdgeFinset σ).filter
      (fun e ↦ ∀ v ∈ e, v ∈ ({a, b, c} : Finset V)) =
      ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)).filter (fun e ↦ e ∈ negEdgeFinset σ) by
      ext e; simp only [Finset.mem_filter, mem_negEdgeFinset_iff, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨heG, hσ⟩, hv⟩ ↦ ⟨?_, heG, hσ⟩, fun ⟨hE, heG, hσ⟩ ↦ ⟨⟨heG, hσ⟩, ?_⟩⟩
      · induction e using Sym2.ind with | _ x y =>
        have hx : x = a ∨ x = b ∨ x = c := by simpa using hv x (by simp)
        have hy : y = a ∨ y = b ∨ y = c := by simpa using hv y (by simp)
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first | exact absurd rfl (G.ne_of_adj heG) | exact Or.inl rfl |
            exact Or.inl Sym2.eq_swap | exact Or.inr (Or.inl rfl) |
            exact Or.inr (Or.inl Sym2.eq_swap) | exact Or.inr (Or.inr rfl) |
            exact Or.inr (Or.inr Sym2.eq_swap)
      · rcases hE with rfl | rfl | rfl <;>
          exact fun v hv ↦ by simp only [Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> simp,
    Finset.card_filter, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  simp only [sym2_mem_negEdgeFinset_of_adj G e₁, sym2_mem_negEdgeFinset_of_adj G e₂,
    sym2_mem_negEdgeFinset_of_adj G e₃]; ring
theorem triadNegCount_le_three (σ : G.EdgeLabeling ℤˣ) {t : Finset V} (ht : t ∈ triadFinset G) :
    triadNegCount G σ t ≤ 3 := by
  rw [mem_triadFinset_iff] at ht
  rcases Finset.card_eq_three.mp ht.1 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [triadNegCount_triple G σ hab hac hbc (ht.2 a (by simp) b (by simp) hab)
    (ht.2 a (by simp) c (by simp) hac) (ht.2 b (by simp) c (by simp) hbc)]; split_ifs <;> omega
/-- Signed triad counts `T_0..T_3` partition all triads: `∑_{k=0}^3 |T_k| = |T|`. -/
theorem sum_signedTriadCount (σ : G.EdgeLabeling ℤˣ) :
    ∑ k ∈ Finset.range 4, signedTriadCount G σ k = triadCount G := by
  rw [triadCount_def, Finset.card_eq_sum_card_fiberwise (f := triadNegCount G σ)
    (t := Finset.range 4) (fun t ht ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (triadNegCount_le_three G σ ht)))]; rfl
/-- Finset of edges in `(G, σ)` of sign `s` connecting vertices marked `e₁` and `e₂`. -/
def edgeByVertexSignsFinset (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (s e₁ e₂ : ℤˣ) :
    Finset (Sym2 V) := (G.edgeFinset.attach.filter fun e ↦ σ ⟨e.1, mem_edgeFinset.mp e.2⟩ = s ∧
  ∃ u v : V, s(u, v) = e.1 ∧ μ u = e₁ ∧ μ v = e₂).map ⟨Subtype.val, Subtype.val_injective⟩
theorem edgeByVertexSignsFinset_def (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (s e₁ e₂ : ℤˣ) :
    edgeByVertexSignsFinset G σ μ s e₁ e₂ = (G.edgeFinset.attach.filter fun e ↦
      σ ⟨e.1, mem_edgeFinset.mp e.2⟩ = s ∧ ∃ u v : V, s(u, v) = e.1 ∧ μ u = e₁ ∧ μ v = e₂).map
      ⟨Subtype.val, Subtype.val_injective⟩ := rfl
@[simp, grind =] theorem mem_edgeByVertexSignsFinset_iff {σ : G.EdgeLabeling ℤˣ} {μ : V → ℤˣ}
    {s e₁ e₂ : ℤˣ} {e : Sym2 V} : e ∈ edgeByVertexSignsFinset G σ μ s e₁ e₂ ↔
      ∃ h : e ∈ G.edgeSet, σ ⟨e, h⟩ = s ∧ ∃ u v : V, s(u, v) = e ∧ μ u = e₁ ∧ μ v = e₂ := by
  simp only [edgeByVertexSignsFinset_def, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
    true_and, Function.Embedding.coeFn_mk, Subtype.exists, mem_edgeFinset]
  exact ⟨fun ⟨a, ha, ⟨hσ, huv⟩, hae⟩ ↦ hae ▸ ⟨ha, hσ, huv⟩,
    fun ⟨he, hσ, huv⟩ ↦ ⟨e, he, ⟨hσ, huv⟩, rfl⟩⟩
theorem sym2_mem_edgeByVertexSignsFinset_iff {σ : G.EdgeLabeling ℤˣ} {μ : V → ℤˣ} {s e₁ e₂ : ℤˣ}
    {u v : V} : s(u, v) ∈ edgeByVertexSignsFinset G σ μ s e₁ e₂ ↔
      ∃ h : G.Adj u v, σ.get u v h = s ∧ ((μ u = e₁ ∧ μ v = e₂) ∨ (μ u = e₂ ∧ μ v = e₁)) := by
  rw [mem_edgeByVertexSignsFinset_iff]; simp only [mem_edgeSet, EdgeLabeling.get_eq, Sym2.eq_iff]
  refine ⟨fun ⟨h, hσ, x, y, hxy, hx, hy⟩ ↦ ⟨h, hσ, ?_⟩, fun ⟨h, hσ, hμ⟩ ↦ ⟨h, hσ, ?_⟩⟩
  · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact Or.inl ⟨hx, hy⟩; exact Or.inr ⟨hy, hx⟩]
  · rcases hμ with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      [exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, hu, hv⟩; exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, hv, hu⟩]
/-- Count `|E^s|^{e₁ e₂}` of edges of sign `s` between vertices marked `e₁` and `e₂`. -/
def edgeCountByVertexSigns (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (s e₁ e₂ : ℤˣ) : ℕ :=
  (edgeByVertexSignsFinset G σ μ s e₁ e₂).card
theorem edgeCountByVertexSigns_def (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (s e₁ e₂ : ℤˣ) :
    edgeCountByVertexSigns G σ μ s e₁ e₂ = (edgeByVertexSignsFinset G σ μ s e₁ e₂).card := rfl
theorem edgeCountByVertexSigns_comm (σ : G.EdgeLabeling ℤˣ) (μ : V → ℤˣ) (s e₁ e₂ : ℤˣ) :
    edgeCountByVertexSigns G σ μ s e₁ e₂ = edgeCountByVertexSigns G σ μ s e₂ e₁ := by
  rw [edgeCountByVertexSigns_def, edgeCountByVertexSigns_def]
  apply congrArg Finset.card; ext e; induction e using Sym2.ind with | _ u v =>
  simp only [sym2_mem_edgeByVertexSignsFinset_iff, or_comm]
end TriadDefs

section Table2Partition
private def copyEmb (V₁ : Type*) {V₂ : Type*} (i : V₁) : V₂ ↪ CoronaVertex V₁ V₂ :=
  ⟨fun j ↦ .inr (j, i), fun _ _ h ↦ by cases h; rfl⟩
@[simp] private lemma copyEmb_apply (V₁ : Type*) {V₂ : Type*} (i : V₁) (j : V₂) :
    copyEmb V₁ i j = .inr (j, i) := rfl
private def crossTriad {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂] (i : V₁) :
    Sym2 V₂ → Finset (CoronaVertex V₁ V₂) := Sym2.lift ⟨fun j₁ j₂ ↦
  {.inl (.inr i), .inr (j₁, i), .inr (j₂, i)}, fun j₁ j₂ ↦ by dsimp only; rw [Finset.pair_comm]⟩
@[simp] private lemma crossTriad_mk {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (i : V₁) (j₁ j₂ : V₂) :
    crossTriad i s(j₁, j₂) = {.inl (.inr i), .inr (j₁, i), .inr (j₂, i)} := rfl
/-- The bipartite duplication graph `duplicationGraph G₁` has no triads. -/
theorem triadFinset_duplicationGraph {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] : triadFinset (duplicationGraph G₁) = ∅ := by
  ext t; simp only [Finset.notMem_empty, iff_false]; intro ht; rw [mem_triadFinset_iff] at ht
  rcases Finset.card_eq_three.mp ht.1 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have h1 := ht.2 a (by simp) b (by simp) hab; have h2 := ht.2 a (by simp) c (by simp) hac
  have h3 := ht.2 b (by simp) c (by simp) hbc
  rcases a with u₁ | a₁ <;> rcases b with u₂ | a₂ <;> rcases c with u₃ | a₃ <;> simp at h1 h2 h3
theorem triadCount_duplicationGraph {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] : triadCount (duplicationGraph G₁) = 0 := by
  rw [triadCount_def, triadFinset_duplicationGraph, Finset.card_empty]
theorem signedTriadCount_duplicationGraph {V₁ : Type*} [Fintype V₁] [DecidableEq V₁]
    (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (σ : (duplicationGraph G₁).EdgeLabeling ℤˣ)
    (k : ℕ) : signedTriadCount (duplicationGraph G₁) σ k = 0 := by
  rw [signedTriadCount_def, signedTriadFinset_def, triadFinset_duplicationGraph,
    Finset.filter_empty, Finset.card_empty]
private lemma copyTriadMap_injOn {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] : Set.InjOn
      (fun p : V₁ × Finset V₂ ↦ p.2.map (copyEmb V₁ p.1))
      (Finset.univ ×ˢ triadFinset G₂ : Finset (V₁ × Finset V₂)) := by
  rintro ⟨i₁, t₁⟩ h₁ ⟨i₂, t₂⟩ h₂ heq; dsimp only at heq
  simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
    Finset.mem_coe, mem_triadFinset_iff] at h₁ h₂
  rcases Finset.card_pos.mp (by omega : 0 < t₁.card) with ⟨j₁, hj₁⟩
  rcases Finset.mem_map.mp (show (Sum.inr (j₁, i₁) : CoronaVertex V₁ V₂) ∈
    t₂.map (copyEmb V₁ i₂) from heq ▸ Finset.mem_map.mpr ⟨j₁, hj₁, rfl⟩) with ⟨_, _, hj'⟩
  cases hj'; cases (show t₁ = t₂ by
    ext j; simpa [Finset.mem_map] using Finset.ext_iff.mp heq (Sum.inr (j, i₁))); rfl
private lemma crossTriad_injOn {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    Set.InjOn (fun p : V₁ × Sym2 V₂ ↦ crossTriad p.1 p.2)
      (Finset.univ ×ˢ G₂.edgeFinset : Finset (V₁ × Sym2 V₂)) := by
  rintro ⟨i₁, e₁⟩ h₁ ⟨i₂, e₂⟩ h₂ heq; dsimp only at heq
  simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
    Finset.mem_coe, mem_edgeFinset] at h₁ h₂
  induction e₁ using Sym2.ind with | _ a b => induction e₂ using Sym2.ind with | _ c d =>
  rw [mem_edgeSet] at h₁
  have hi : i₁ = i₂ := by
    have hm₁ := Finset.ext_iff.mp heq (Sum.inl (Sum.inr i₁))
    simp only [crossTriad_mk, Finset.mem_insert, Finset.mem_singleton, true_or, true_iff] at hm₁
    rcases hm₁ with h | h | h <;> cases h; rfl
  subst hi; have hne := G₂.ne_of_adj h₁
  have hmem : ∀ v : V₂, (v = a ∨ v = b) ↔ (v = c ∨ v = d) := fun v ↦ by
    simpa [crossTriad_mk] using Finset.ext_iff.mp heq (Sum.inr (v, i₁))
  rcases (hmem a).mp (Or.inl rfl) with rfl | rfl <;> rcases (hmem b).mp (Or.inr rfl) with h1 | h2
  · exact absurd h1.symm hne
  · subst h2; rfl
  · subst h1; rw [Sym2.eq_swap]
  · exact absurd h2.symm hne
private lemma triad_copy_cross_disjoint {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] :
    Disjoint ((Finset.univ ×ˢ triadFinset G₂).image fun p ↦ p.2.map (copyEmb V₁ p.1))
      ((Finset.univ ×ˢ G₂.edgeFinset).image fun p ↦ crossTriad p.1 p.2) :=
  Finset.disjoint_left.mpr fun _ h₂ h₃ ↦ by
    rcases Finset.mem_image.mp h₂ with ⟨⟨i₂, t₂⟩, _, rfl⟩
    rcases Finset.mem_image.mp h₃ with ⟨⟨i, e⟩, _, heq⟩; induction e using Sym2.ind with | _ _ _ =>
    rcases Finset.mem_map.mp (show (Sum.inl (Sum.inr i) : CoronaVertex V₁ V₂) ∈
      t₂.map (copyEmb V₁ i₂) from heq ▸ by simp [crossTriad_mk]) with ⟨_, _, h⟩; cases h
private lemma triadFinset_dupAddVertexCorona_eq_union {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : triadFinset (dupAddVertexCoronaGraph G₁ G₂) =
      (Finset.univ ×ˢ triadFinset G₂).image (fun p ↦ p.2.map (copyEmb V₁ p.1)) ∪
        (Finset.univ ×ˢ G₂.edgeFinset).image (fun p ↦ crossTriad p.1 p.2) := by
  ext t; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and]; constructor
  · intro ht; rw [mem_triadFinset_iff] at ht
    rcases Finset.card_eq_three.mp ht.1 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    have e₁ := ht.2 x (by simp) y (by simp) hxy; have e₂ := ht.2 x (by simp) z (by simp) hxz
    have e₃ := ht.2 y (by simp) z (by simp) hyz
    rcases x with (u₁ | a₁) | ⟨j₁, i₁⟩ <;> rcases y with (u₂ | a₂) | ⟨j₂, i₂⟩ <;>
      rcases z with (u₃ | a₃) | ⟨j₃, i₃⟩
    all_goals try (first | exact False.elim e₁ | exact False.elim e₂ | exact False.elim e₃)
    · change a₁ = i₂ at e₁; change a₁ = i₃ at e₂; subst e₁ e₂
      exact Or.inr ⟨(a₁, s(j₂, j₃)), by simpa using e₃.2, rfl⟩
    · change i₁ = a₂ at e₁; change a₂ = i₃ at e₃; subst e₁ e₃
      exact Or.inr ⟨(i₁, s(j₁, j₃)), by simpa using e₂.2, by rw [crossTriad_mk, Finset.insert_comm]⟩
    · change i₁ = a₃ at e₂; change i₂ = a₃ at e₃; subst e₂; cases e₃
      refine Or.inr ⟨(i₁, s(j₁, j₂)), by simpa using e₁.2, ?_⟩
      simp only [crossTriad_mk, Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton]; tauto
    · rcases e₁ with ⟨h12, a12⟩; rcases e₂ with ⟨h13, a13⟩; rcases e₃ with ⟨h23, a23⟩; subst h12 h13
      refine Or.inl ⟨(i₁, {j₁, j₂, j₃}), ?_, by simp [Finset.map_insert, Finset.map_singleton]⟩
      rw [mem_triadFinset_iff]
      refine ⟨by rw [Finset.card_insert_of_notMem (by simp [G₂.ne_of_adj a12, G₂.ne_of_adj a13]),
        Finset.card_pair (G₂.ne_of_adj a23)], fun p hp q hq hpq ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact absurd rfl hpq | exact a12 | exact a13 | exact a23 |
          exact a12.symm | exact a13.symm | exact a23.symm
  · rintro (⟨⟨i, t₂⟩, ht₂, rfl⟩ | ⟨⟨i, e⟩, he, rfl⟩)
    · rw [mem_triadFinset_iff] at ht₂ ⊢
      refine ⟨by rw [Finset.card_map]; exact ht₂.1, fun x hx y hy hxy ↦ ?_⟩
      rcases Finset.mem_map.mp hx with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨j₂, hj₂, rfl⟩
      exact ⟨rfl, ht₂.2 j₁ hj₁ j₂ hj₂ (fun h ↦ hxy (congrArg (copyEmb V₁ i) h))⟩
    · rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ j₁ j₂ =>
      rw [mem_edgeSet] at he; rw [crossTriad_mk, mem_triadFinset_iff]
      refine ⟨by rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair
        (by simpa using G₂.ne_of_adj he)], fun x hx y hy hxy ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | exact rfl | exact ⟨rfl, he⟩ | exact ⟨rfl, he.symm⟩
/-- Total number of triads in `G₁ ⊛ G₂`: `|T(G₁ ⊛ G₂)| = |T(DG₁)| + |V₁| (|T(G₂)| + |E₂|)`. -/
theorem triadCount_dupAddVertexCorona {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] : triadCount (dupAddVertexCoronaGraph G₁ G₂) =
      triadCount (duplicationGraph G₁) + Fintype.card V₁ * (triadCount G₂ + edgeCount G₂) := by
  rw [triadCount_duplicationGraph, zero_add, triadCount_def,
    triadFinset_dupAddVertexCorona_eq_union,
    Finset.card_union_of_disjoint (triad_copy_cross_disjoint G₂),
    Finset.card_image_of_injOn (copyTriadMap_injOn G₂), Finset.card_image_of_injOn
      (crossTriad_injOn G₂), Finset.card_product, Finset.card_product, Finset.card_univ,
    triadCount_def, edgeCount_def]; ring
end Table2Partition

section Table2Signed
variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  (G₁ : SimpleGraph V₁) (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) (σ₂ : G₂.EdgeLabeling ℤˣ)
  (μ₂ : V₂ → ℤˣ) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
private lemma triadNegCount_copyMap (i : V₁) {t₂ : Finset V₂} (ht₂ : t₂ ∈ triadFinset G₂) :
    triadNegCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂)
        (t₂.map (copyEmb V₁ i)) = triadNegCount G₂ σ₂ t₂ := by
  rw [mem_triadFinset_iff] at ht₂
  rcases Finset.card_eq_three.mp ht₂.1 with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have e₁ := ht₂.2 a (by simp) b (by simp) hab; have e₂ := ht₂.2 a (by simp) c (by simp) hac
  have e₃ := ht₂.2 b (by simp) c (by simp) hbc
  rw [show ({a, b, c} : Finset V₂).map (copyEmb V₁ i) = {Sum.inr (a, i), Sum.inr (b, i),
      Sum.inr (c, i)} by simp [Finset.map_insert, Finset.map_singleton],
    triadNegCount_triple (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂)
      (a := Sum.inr (a, i)) (b := Sum.inr (b, i)) (c := Sum.inr (c, i)) (by simpa using hab)
      (by simpa using hac) (by simpa using hbc) ⟨rfl, e₁⟩ ⟨rfl, e₂⟩ ⟨rfl, e₃⟩,
    triadNegCount_triple G₂ σ₂ hab hac hbc e₁ e₂ e₃]; rfl
private lemma triadNegCount_crossTriad (i : V₁) {j₁ j₂ : V₂} (h : G₂.Adj j₁ j₂) :
    triadNegCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂)
        (crossTriad i s(j₁, j₂)) = (if μ₁ i * μ₂ j₁ = -1 then 1 else 0) +
      (if μ₁ i * μ₂ j₂ = -1 then 1 else 0) + (if σ₂.get j₁ j₂ h = -1 then 1 else 0) := by
  rw [crossTriad_mk, triadNegCount_triple (dupAddVertexCoronaGraph G₁ G₂)
    (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) (a := .inl (.inr i)) (b := .inr (j₁, i))
    (c := .inr (j₂, i)) (by simp) (by simp) (by simpa using G₂.ne_of_adj h) rfl rfl ⟨rfl, h⟩]; rfl
private lemma disjoint_ebvs_one_neg_one (a₁ a₂ b₁ b₂ : ℤˣ) :
    Disjoint (edgeByVertexSignsFinset G₂ σ₂ μ₂ 1 a₁ a₂)
      (edgeByVertexSignsFinset G₂ σ₂ μ₂ (-1) b₁ b₂) := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
  rw [mem_edgeByVertexSignsFinset_iff] at h₁ h₂; exact absurd (h₁.2.1.symm.trans h₂.2.1) (by decide)
private lemma ebvs_subset (s e₁ e₂ : ℤˣ) :
    edgeByVertexSignsFinset G₂ σ₂ μ₂ s e₁ e₂ ⊆ G₂.edgeFinset := fun _ he ↦ by
  rw [mem_edgeByVertexSignsFinset_iff] at he; exact mem_edgeFinset.mpr he.1
private lemma forall_units_three {P : ℤˣ → ℤˣ → ℤˣ → Prop} (h111 : P 1 1 1 := by decide)
    (h11n : P 1 1 (-1) := by decide) (h1n1 : P 1 (-1) 1 := by decide)
    (h1nn : P 1 (-1) (-1) := by decide) (hn11 : P (-1) 1 1 := by decide)
    (hn1n : P (-1) 1 (-1) := by decide) (hnn1 : P (-1) (-1) 1 := by decide)
    (hnnn : P (-1) (-1) (-1) := by decide) (s a b : ℤˣ) : P s a b := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> assumption
private lemma mem_ebvs_iff_of_adj {s₀ e₁ e₂ : ℤˣ} {j₁ j₂ : V₂} (h : G₂.Adj j₁ j₂) :
    s(j₁, j₂) ∈ edgeByVertexSignsFinset G₂ σ₂ μ₂ s₀ e₁ e₂ ↔
      σ₂.get j₁ j₂ h = s₀ ∧ ((μ₂ j₁ = e₁ ∧ μ₂ j₂ = e₂) ∨ (μ₂ j₁ = e₂ ∧ μ₂ j₂ = e₁)) := by
  rw [sym2_mem_edgeByVertexSignsFinset_iff]; exact ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨h, h'.1, h'.2⟩⟩
private abbrev crossNeg (c s a b : ℤˣ) : ℕ :=
  (if c * a = -1 then 1 else 0) + (if c * b = -1 then 1 else 0) + (if s = -1 then 1 else 0)
private lemma signedTriadCount_dupAddVertexCorona_aux (k : ℕ) (Fpos Fneg : Finset (Sym2 V₂))
    (hsubPos : Fpos ⊆ G₂.edgeFinset) (hsubNeg : Fneg ⊆ G₂.edgeFinset)
    (hcpos : ∀ {j₁ j₂ : V₂} (h : G₂.Adj j₁ j₂),
      crossNeg 1 (σ₂.get j₁ j₂ h) (μ₂ j₁) (μ₂ j₂) = k ↔ s(j₁, j₂) ∈ Fpos)
    (hcneg : ∀ {j₁ j₂ : V₂} (h : G₂.Adj j₁ j₂),
      crossNeg (-1) (σ₂.get j₁ j₂ h) (μ₂ j₁) (μ₂ j₂) = k ↔ s(j₁, j₂) ∈ Fneg) :
    signedTriadCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) k =
      signedTriadCount (duplicationGraph G₁) (duplicationSignature G₁ μ₁) k +
        Fintype.card V₁ * signedTriadCount G₂ σ₂ k +
        posVertexCount μ₁ * Fpos.card + negVertexCount μ₁ * Fneg.card := by
  let N := triadNegCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂)
  have hc_iff : ∀ (c : ℤˣ) (F : Finset (Sym2 V₂)), (∀ {j₁ j₂ : V₂} (h : G₂.Adj j₁ j₂),
      crossNeg c (σ₂.get j₁ j₂ h) (μ₂ j₁) (μ₂ j₂) = k ↔ s(j₁, j₂) ∈ F) →
      ∀ e ∈ G₂.edgeFinset, ∀ i : V₁, μ₁ i = c → (N (crossTriad i e) = k ↔ e ∈ F) :=
    fun c F hF e he i hi ↦ by
      rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ j₁ j₂ =>
      rw [mem_edgeSet] at he; rw [show N _ = _ from triadNegCount_crossTriad G₁ μ₁ G₂ σ₂ μ₂ i he,
        hi]; exact hF he
  let P₁ := Finset.univ.filter fun i : V₁ ↦ μ₁ i = 1
  let N₁ := Finset.univ.filter fun i : V₁ ↦ μ₁ i = -1
  rw [signedTriadCount_duplicationGraph, zero_add, signedTriadCount_def, signedTriadFinset_def,
    triadFinset_dupAddVertexCorona_eq_union, Finset.filter_union, Finset.card_union_of_disjoint
      ((triad_copy_cross_disjoint G₂).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    show ((Finset.univ ×ˢ triadFinset G₂).image (fun p ↦ p.2.map (copyEmb V₁ p.1))).filter
        (fun t ↦ N t = k) = (Finset.univ ×ˢ signedTriadFinset G₂ σ₂ k).image
        (fun p ↦ p.2.map (copyEmb V₁ p.1)) by
      ext t; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
        true_and, mem_signedTriadFinset_iff]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨i, t₂⟩, ht₂, rfl⟩, hneg⟩
        exact ⟨(i, t₂), ⟨ht₂, by rwa [← triadNegCount_copyMap G₁ μ₁ G₂ σ₂ μ₂ i ht₂]⟩, rfl⟩
      · rintro ⟨⟨i, t₂⟩, ⟨ht₂, hneg⟩, rfl⟩
        exact ⟨⟨(i, t₂), ht₂, rfl⟩, (triadNegCount_copyMap G₁ μ₁ G₂ σ₂ μ₂ i ht₂).trans hneg⟩,
    show ((Finset.univ ×ˢ G₂.edgeFinset).image (fun p ↦ crossTriad p.1 p.2)).filter
        (fun t ↦ N t = k) = (P₁ ×ˢ Fpos ∪ N₁ ×ˢ Fneg).image (fun p ↦ crossTriad p.1 p.2) by
      ext t; simp only [P₁, N₁, Finset.mem_filter, Finset.mem_image, Finset.mem_union,
        Finset.mem_product, Finset.mem_univ, true_and]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨i, e⟩, he, rfl⟩, hneg⟩; rcases Int.units_eq_one_or (μ₁ i) with hi | hi
        · exact ⟨(i, e), Or.inl ⟨hi, (hc_iff 1 Fpos hcpos e he i hi).mp hneg⟩, rfl⟩
        · exact ⟨(i, e), Or.inr ⟨hi, (hc_iff (-1) Fneg hcneg e he i hi).mp hneg⟩, rfl⟩
      · rintro ⟨⟨i, e⟩, ⟨hi, heF⟩ | ⟨hi, heF⟩, rfl⟩
        · exact ⟨⟨(i, e), hsubPos heF, rfl⟩, (hc_iff 1 Fpos hcpos e (hsubPos heF) i hi).mpr heF⟩
        · exact ⟨⟨(i, e), hsubNeg heF, rfl⟩, (hc_iff (-1) Fneg hcneg e (hsubNeg heF) i hi).mpr heF⟩,
    signedTriadFinset_def, Finset.card_image_of_injOn ((copyTriadMap_injOn G₂).mono
      (Finset.product_subset_product le_rfl (Finset.filter_subset _ _))), Finset.card_image_of_injOn
      ((crossTriad_injOn G₂).mono (Finset.union_subset (Finset.product_subset_product
        (Finset.subset_univ _) hsubPos) (Finset.product_subset_product
        (Finset.subset_univ _) hsubNeg))),
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun ⟨_, _⟩ h₁ h₂ ↦ by
      simp only [P₁, N₁, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact absurd (h₁.1.symm.trans h₂.1) (by decide)),
    Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_univ]
  change _ * (signedTriadFinset G₂ σ₂ k).card + (posVertexCount μ₁ * _ + negVertexCount μ₁ * _) = _
  rw [← signedTriadCount_def]; omega
private lemma signedTriadCount_dupAddVertexCorona_single (k : ℕ) (s₀ a₁ b₁ : ℤˣ)
    (h1 : ∀ s a b : ℤˣ, crossNeg 1 s a b = k ↔ s = s₀ ∧ a = a₁ ∧ b = a₁)
    (h2 : ∀ s a b : ℤˣ, crossNeg (-1) s a b = k ↔ s = s₀ ∧ a = b₁ ∧ b = b₁) :
    signedTriadCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) k =
      signedTriadCount (duplicationGraph G₁) (duplicationSignature G₁ μ₁) k +
        Fintype.card V₁ * signedTriadCount G₂ σ₂ k +
        posVertexCount μ₁ * edgeCountByVertexSigns G₂ σ₂ μ₂ s₀ a₁ a₁ +
        negVertexCount μ₁ * edgeCountByVertexSigns G₂ σ₂ μ₂ s₀ b₁ b₁ := by
  simpa only [edgeCountByVertexSigns_def, add_assoc] using
    signedTriadCount_dupAddVertexCorona_aux G₁ μ₁ G₂ σ₂ μ₂ k
      (edgeByVertexSignsFinset G₂ σ₂ μ₂ s₀ a₁ a₁) (edgeByVertexSignsFinset G₂ σ₂ μ₂ s₀ b₁ b₁)
      (ebvs_subset G₂ σ₂ μ₂ _ _ _) (ebvs_subset G₂ σ₂ μ₂ _ _ _)
      (fun h ↦ by rw [mem_ebvs_iff_of_adj G₂ σ₂ μ₂ h, or_self]; exact h1 _ _ _)
      (fun h ↦ by rw [mem_ebvs_iff_of_adj G₂ σ₂ μ₂ h, or_self]; exact h2 _ _ _)
private lemma signedTriadCount_dupAddVertexCorona_union (k : ℕ) (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℤˣ)
    (h1 : ∀ s a b : ℤˣ, crossNeg 1 s a b = k ↔
      (s = 1 ∧ ((a = a₁ ∧ b = a₂) ∨ (a = a₂ ∧ b = a₁))) ∨
        (s = -1 ∧ ((a = b₁ ∧ b = b₂) ∨ (a = b₂ ∧ b = b₁))))
    (h2 : ∀ s a b : ℤˣ, crossNeg (-1) s a b = k ↔
      (s = 1 ∧ ((a = c₁ ∧ b = c₂) ∨ (a = c₂ ∧ b = c₁))) ∨
        (s = -1 ∧ ((a = d₁ ∧ b = d₂) ∨ (a = d₂ ∧ b = d₁)))) :
    signedTriadCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) k =
      signedTriadCount (duplicationGraph G₁) (duplicationSignature G₁ μ₁) k +
        Fintype.card V₁ * signedTriadCount G₂ σ₂ k +
        posVertexCount μ₁ * (edgeCountByVertexSigns G₂ σ₂ μ₂ 1 a₁ a₂ +
          edgeCountByVertexSigns G₂ σ₂ μ₂ (-1) b₁ b₂) +
        negVertexCount μ₁ * (edgeCountByVertexSigns G₂ σ₂ μ₂ 1 c₁ c₂ +
          edgeCountByVertexSigns G₂ σ₂ μ₂ (-1) d₁ d₂) := by
  have h := signedTriadCount_dupAddVertexCorona_aux G₁ μ₁ G₂ σ₂ μ₂ k
    (edgeByVertexSignsFinset G₂ σ₂ μ₂ 1 a₁ a₂ ∪ edgeByVertexSignsFinset G₂ σ₂ μ₂ (-1) b₁ b₂)
    (edgeByVertexSignsFinset G₂ σ₂ μ₂ 1 c₁ c₂ ∪ edgeByVertexSignsFinset G₂ σ₂ μ₂ (-1) d₁ d₂)
    (Finset.union_subset (ebvs_subset G₂ σ₂ μ₂ _ _ _) (ebvs_subset G₂ σ₂ μ₂ _ _ _))
    (Finset.union_subset (ebvs_subset G₂ σ₂ μ₂ _ _ _) (ebvs_subset G₂ σ₂ μ₂ _ _ _))
    (fun h ↦ by simp only [Finset.mem_union, mem_ebvs_iff_of_adj G₂ σ₂ μ₂ h]; exact h1 _ _ _)
    (fun h ↦ by simp only [Finset.mem_union, mem_ebvs_iff_of_adj G₂ σ₂ μ₂ h]; exact h2 _ _ _)
  rw [Finset.card_union_of_disjoint (disjoint_ebvs_one_neg_one G₂ σ₂ μ₂ a₁ a₂ b₁ b₂),
    Finset.card_union_of_disjoint (disjoint_ebvs_one_neg_one G₂ σ₂ μ₂ c₁ c₂ d₁ d₂)] at h
  simpa only [edgeCountByVertexSigns_def, add_assoc] using h
/-- Signed triad count formula for `|T_0(Γ₁ ⊛ Γ₂)|` (triads with zero negative edges). -/
theorem signedTriadCount_dupAddVertexCorona_zero :
    signedTriadCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) 0 =
      signedTriadCount (duplicationGraph G₁) (duplicationSignature G₁ μ₁) 0 +
        Fintype.card V₁ * signedTriadCount G₂ σ₂ 0 +
        posVertexCount μ₁ * edgeCountByVertexSigns G₂ σ₂ μ₂ 1 1 1 +
        negVertexCount μ₁ * edgeCountByVertexSigns G₂ σ₂ μ₂ 1 (-1) (-1) :=
  signedTriadCount_dupAddVertexCorona_single G₁ μ₁ G₂ σ₂ μ₂ 0 1 1 (-1)
    forall_units_three forall_units_three
/-- Signed triad count formula for `|T_1(Γ₁ ⊛ Γ₂)|` (triads with one negative edge). -/
theorem signedTriadCount_dupAddVertexCorona_one :
    signedTriadCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) 1 =
      signedTriadCount (duplicationGraph G₁) (duplicationSignature G₁ μ₁) 1 +
        Fintype.card V₁ * signedTriadCount G₂ σ₂ 1 +
        posVertexCount μ₁ * (edgeCountByVertexSigns G₂ σ₂ μ₂ 1 1 (-1) +
          edgeCountByVertexSigns G₂ σ₂ μ₂ (-1) 1 1) +
        negVertexCount μ₁ * (edgeCountByVertexSigns G₂ σ₂ μ₂ 1 1 (-1) +
          edgeCountByVertexSigns G₂ σ₂ μ₂ (-1) (-1) (-1)) :=
  signedTriadCount_dupAddVertexCorona_union G₁ μ₁ G₂ σ₂ μ₂ 1 1 (-1) 1 1 1 (-1) (-1) (-1)
    forall_units_three forall_units_three
/-- Signed triad count formula for `|T_2(Γ₁ ⊛ Γ₂)|` (triads with two negative edges). -/
theorem signedTriadCount_dupAddVertexCorona_two :
    signedTriadCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) 2 =
      signedTriadCount (duplicationGraph G₁) (duplicationSignature G₁ μ₁) 2 +
        Fintype.card V₁ * signedTriadCount G₂ σ₂ 2 +
        posVertexCount μ₁ * (edgeCountByVertexSigns G₂ σ₂ μ₂ 1 (-1) (-1) +
          edgeCountByVertexSigns G₂ σ₂ μ₂ (-1) 1 (-1)) +
        negVertexCount μ₁ * (edgeCountByVertexSigns G₂ σ₂ μ₂ 1 1 1 +
          edgeCountByVertexSigns G₂ σ₂ μ₂ (-1) 1 (-1)) :=
  signedTriadCount_dupAddVertexCorona_union G₁ μ₁ G₂ σ₂ μ₂ 2 (-1) (-1) 1 (-1) 1 1 1 (-1)
    forall_units_three forall_units_three
/-- Signed triad count formula for `|T_3(Γ₁ ⊛ Γ₂)|` (triads with three negative edges). -/
theorem signedTriadCount_dupAddVertexCorona_three :
    signedTriadCount (dupAddVertexCoronaGraph G₁ G₂) (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) 3 =
      signedTriadCount (duplicationGraph G₁) (duplicationSignature G₁ μ₁) 3 +
        Fintype.card V₁ * signedTriadCount G₂ σ₂ 3 +
        posVertexCount μ₁ * edgeCountByVertexSigns G₂ σ₂ μ₂ (-1) (-1) (-1) +
        negVertexCount μ₁ * edgeCountByVertexSigns G₂ σ₂ μ₂ (-1) 1 1 :=
  signedTriadCount_dupAddVertexCorona_single G₁ μ₁ G₂ σ₂ μ₂ 3 (-1) (-1) 1
    forall_units_three forall_units_three
end Table2Signed
end TriadsAndTable2

/-! ### 5. Structural Unbalance and Balance Criterion -/

section BalanceCriterion
/-- Condition characterizing when `Γ₁ ⊛ Γ₂` becomes unbalanced due to cross-triads formed
with edges of `Γ₂`: `Γ₂` has a positive edge between oppositely marked vertices, or a negative
edge between two positively marked vertices, or a negative edge between two negatively marked
vertices. -/
def HasUnbalancedCrossEdge {V₂ : Type*} (G₂ : SimpleGraph V₂) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₂ : V₂ → ℤˣ) : Prop :=
  (∃ u v, ∃ h : G₂.Adj u v, σ₂.get u v h = 1 ∧ μ₂ u ≠ μ₂ v) ∨
    (∃ u v, ∃ h : G₂.Adj u v, σ₂.get u v h = -1 ∧ μ₂ u = 1 ∧ μ₂ v = 1) ∨
      (∃ u v, ∃ h : G₂.Adj u v, σ₂.get u v h = -1 ∧ μ₂ u = -1 ∧ μ₂ v = -1)
theorem hasUnbalancedCrossEdge_def {V₂ : Type*} (G₂ : SimpleGraph V₂) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₂ : V₂ → ℤˣ) : HasUnbalancedCrossEdge G₂ σ₂ μ₂ ↔
      (∃ u v, ∃ h : G₂.Adj u v, σ₂.get u v h = 1 ∧ μ₂ u ≠ μ₂ v) ∨
        (∃ u v, ∃ h : G₂.Adj u v, σ₂.get u v h = -1 ∧ μ₂ u = 1 ∧ μ₂ v = 1) ∨
          (∃ u v, ∃ h : G₂.Adj u v, σ₂.get u v h = -1 ∧ μ₂ u = -1 ∧ μ₂ v = -1) := Iff.rfl
theorem not_hasUnbalancedCrossEdge_iff_eq_muSignature {V₂ : Type*} (G₂ : SimpleGraph V₂)
    (σ₂ : G₂.EdgeLabeling ℤˣ) (μ₂ : V₂ → ℤˣ) :
    ¬ HasUnbalancedCrossEdge G₂ σ₂ μ₂ ↔ σ₂ = muSignature G₂ μ₂ := by
  refine ⟨fun hnot ↦ EdgeLabeling.ext_get fun u v h ↦ ?_, ?_⟩
  · rw [muSignature_get]; rcases Int.units_eq_one_or (σ₂.get u v h) with hs | hs <;>
      rcases Int.units_eq_one_or (μ₂ u) with hu | hu <;>
      rcases Int.units_eq_one_or (μ₂ v) with hv | hv <;> (rw [hs, hu, hv]; try decide)
    all_goals exact absurd (by
      first | exact Or.inl ⟨u, v, h, hs, by rw [hu, hv]; decide⟩ |
        exact Or.inr (Or.inl ⟨u, v, h, hs, hu, hv⟩) |
        exact Or.inr (Or.inr ⟨u, v, h, hs, hu, hv⟩)) hnot
  · rintro rfl hcross
    rcases hcross with ⟨u, v, h, hs, _⟩ | ⟨u, v, h, hs, hu, hv⟩ | ⟨u, v, h, hs, hu, hv⟩
    · rw [muSignature_get] at hs; rcases Int.units_eq_one_or (μ₂ u) with hu | hu <;>
        rcases Int.units_eq_one_or (μ₂ v) with hv | hv <;> simp_all
    all_goals rw [muSignature_get, hu, hv] at hs; exact absurd hs (by decide)
/-- General unbalance criterion for `dupAddVertexCoronaSig` (requiring no balance assumption
on `σ₁` or `σ₂`): `Γ₁ ⊛ Γ₂` is unbalanced iff `Γ₂` contains an unbalanced cross edge. -/
theorem not_isBalanced_dupAddVertexCoronaSig_iff {V₁ V₂ : Type*} [Nonempty V₁]
    (G₁ : SimpleGraph V₁) (μ₁ : V₁ → ℤˣ) (G₂ : SimpleGraph V₂) (σ₂ : G₂.EdgeLabeling ℤˣ)
    (μ₂ : V₂ → ℤˣ) : ¬ IsBalanced (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) ↔
      HasUnbalancedCrossEdge G₂ σ₂ μ₂ := by
  refine ⟨fun hunbal ↦ ?_, fun hcross hbal ↦ ?_⟩
  · by_contra hnot; have hσ₂ := (not_hasUnbalancedCrossEdge_iff_eq_muSignature G₂ σ₂ μ₂).mp hnot
    let M : CoronaVertex V₁ V₂ → ℤˣ
      | .inl (.inl u) => μ₁ u | .inl (.inr a) => μ₁ a | .inr (j, _) => μ₂ j
    have hsig : dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂ =
        muSignature (dupAddVertexCoronaGraph G₁ G₂) M := by
      refine EdgeLabeling.ext_get fun x y h ↦ ?_; rw [muSignature_get]
      rcases x with (u | a) | ⟨j₁, i₁⟩ <;> rcases y with (u' | a') | ⟨j₂, i₂⟩ <;>
        first | exact absurd h id | (simp only [M, hσ₂]; rfl)
    exact hunbal (hsig ▸ isBalanced_muSignature (dupAddVertexCoronaGraph G₁ G₂) M)
  · obtain ⟨i⟩ := ‹Nonempty V₁›; let x₀ : CoronaVertex V₁ V₂ := .inl (.inr i)
    have hsign_neg : ∀ {u v : V₂} (h : G₂.Adj u v), μ₂ u * μ₂ v * σ₂.get u v h = -1 → False := by
      intro u v h hprod
      let c : (dupAddVertexCoronaGraph G₁ G₂).Walk x₀ x₀ :=
        Walk.cons (show (dupAddVertexCoronaGraph G₁ G₂).Adj x₀ (.inr (u, i)) from rfl) (Walk.cons
          (show (dupAddVertexCoronaGraph G₁ G₂).Adj (.inr (u, i)) (.inr (v, i)) from ⟨rfl, h⟩)
          (Walk.cons (show (dupAddVertexCoronaGraph G₁ G₂).Adj (.inr (v, i)) x₀ from rfl) .nil))
      have hcyc : c.IsCycle := by
        rw [Walk.cons_isCycle_iff]; refine ⟨Walk.IsPath.mk'
          (by simp [x₀, by simpa using G₂.ne_of_adj h]), ?_⟩
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro (h' | h') <;> simp [x₀, G₂.ne_of_adj h] at h'
      have hcalc : c.sign (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) = -1 := by
        simp only [c, x₀, Walk.sign_cons, Walk.sign_nil, mul_one,
          dupAddVertexCoronaSig_get_inl_inr_inr, dupAddVertexCoronaSig_get_inr_inr,
          dupAddVertexCoronaSig_get_inr_inl_inr]
        rw [show (μ₁ i * μ₂ u) * (σ₂.get u v h * (μ₂ v * μ₁ i)) =
            (μ₁ i * μ₁ i) * (μ₂ u * μ₂ v * σ₂.get u v h) by ac_rfl, hprod]
        rcases Int.units_eq_one_or (μ₁ i) with hi | hi <;> simp [hi]
      exact absurd ((hbal c hcyc).symm.trans hcalc) (by decide)
    rcases hcross with ⟨u, v, h, hs, _⟩ | ⟨u, v, h, hs, hu, hv⟩ | ⟨u, v, h, hs, hu, hv⟩
    · refine hsign_neg h ?_; rcases Int.units_eq_one_or (μ₂ u) with hu | hu <;>
        rcases Int.units_eq_one_or (μ₂ v) with hv | hv <;> simp_all
    all_goals exact hsign_neg h (by simp [hu, hv, hs])
/-- Specialization of the unbalance criterion to `canonicalDupAddVertexCoronaSig`. -/
theorem not_isBalanced_canonicalDupAddVertexCoronaSig_iff {V₁ V₂ : Type*} [Nonempty V₁]
    (G₁ : SimpleGraph V₁) [G₁.LocallyFinite] (σ₁ : G₁.EdgeLabeling ℤˣ)
    (G₂ : SimpleGraph V₂) [G₂.LocallyFinite] (σ₂ : G₂.EdgeLabeling ℤˣ) :
    ¬ IsBalanced (canonicalDupAddVertexCoronaSig G₁ σ₁ G₂ σ₂) ↔
      HasUnbalancedCrossEdge G₂ σ₂ (canonicalMarking G₂ σ₂) :=
  not_isBalanced_dupAddVertexCoronaSig_iff G₁ (canonicalMarking G₁ σ₁) _ σ₂ _
/-- If `Γ₂` is unbalanced, then `Γ₁ ⊛ Γ₂` is unbalanced whenever `V₁` is nonempty. -/
theorem not_isBalanced_dupAddVertexCoronaSig_of_not_isBalanced {V₁ V₂ : Type*} [Nonempty V₁]
    (G₁ : SimpleGraph V₁) (μ₁ : V₁ → ℤˣ) {G₂ : SimpleGraph V₂} {σ₂ : G₂.EdgeLabeling ℤˣ}
    (μ₂ : V₂ → ℤˣ) (hunbal : ¬ IsBalanced σ₂) :
    ¬ IsBalanced (dupAddVertexCoronaSig G₁ μ₁ G₂ σ₂ μ₂) := by
  rw [not_isBalanced_dupAddVertexCoronaSig_iff]; by_contra hnot
  exact hunbal ((not_hasUnbalancedCrossEdge_iff_eq_muSignature G₂ σ₂ μ₂).mp hnot ▸
    isBalanced_muSignature G₂ μ₂)
end BalanceCriterion
end Papers.arxiv_2312_12843
