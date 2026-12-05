module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Čada, Michitaka Furuya, Kenji Kimura,
   Kenta Ozeki, Christopher Purcell, Takamasa Yashima, "A necessary and sufficient condition for
   the existence of a properly coloured $f$-factor in an edge-coloured graph", arXiv:2311.09042,
   https://arxiv.org/abs/2311.09042. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09042.TutteBlowup

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Classical Degree-Sum Formulation of Tutte's $f$-Factor Theorem (Theorem C)

Formalizes the classical degree-sum formulation of Tutte's $f$-factor theorem (Theorem C) from
Section 1 (`main.tex:229-242`) of Čada, Furuya, Kimura, Ozeki,
Purcell, and Yashima (`arXiv:2311.09042`), including a counterexample on $K_2$ to the
sign-omitted inequality printed in the source and the sharp repaired characterization in `ℕ` and
`ℤ`.

## Main declarations

- `Papers.arxiv_2311_09042.crossEdgeSet`, `Papers.arxiv_2311_09042.tutteCompWeight`,
  `Papers.arxiv_2311_09042.tutteOddCompCount`: cross-edge sets $E_G(A, B)$, component parity
  weights, and the classical Tutte odd-component count $h(S, T)$.
- `Papers.arxiv_2311_09042.theoremC_paper_formula_counterexample`: refutation on $K_2$ with
  $f \equiv 1$ of the literal Theorem C inequality printed in `main.tex:240`.
- `Papers.arxiv_2311_09042.hasFFactor_iff_tutte_classical`,
  `Papers.arxiv_2311_09042.hasFFactor_iff_tutte_classical_int`: sharp repaired classical Tutte
  $f$-factor characterization (Theorem C) in `ℕ` and `ℤ`.

## Source correspondence

- Section 1 (`main.tex:229-242`): definition of $h(S, T)$ and Theorem C.

## Formalization Notes

- In `arXiv:2311.09042v1` (`main.tex:240`), Theorem C writes
  $\sum_{u \in S} f(u) - \sum_{u \in T} (f(u) + d_S(u)) \ge h(S, T)$, omitting the positive term
  $+\sum_{u \in T} d_G(u)$ from Tutte (1952). `theoremC_paper_formula_counterexample` refutes the
  literal formula on $K_2$ with $f \equiv 1$, and `hasFFactor_iff_tutte_classical` /
  `hasFFactor_iff_tutte_classical_int` formalize the sharp repaired Tutte inequality
  $\sum_{u \in S} f(u) + \sum_{u \in T} (d_G(u) - f(u) - d_S(u)) \ge h(S, T)$.
-/

public section

namespace Papers.arxiv_2311_09042

open SimpleGraph Finset

/-! ### Classical Tutte $f$-Factor Characterization (Theorem C) -/

section ClassicalTutte

variable {V : Type*}

/-- The set $E_G(A, B)$ of edges of `G` having one endpoint in `A` and the other in `B`. -/
def crossEdgeSet (G : SimpleGraph V) (A B : Set V) : Set G.edgeSet :=
  {e : G.edgeSet | ∃ x ∈ A, ∃ y ∈ B, e.1 = s(x, y)}

/-- Definitional unfolding of `crossEdgeSet`. -/
theorem crossEdgeSet_def (G : SimpleGraph V) (A B : Set V) :
    crossEdgeSet G A B = {e : G.edgeSet | ∃ x ∈ A, ∃ y ∈ B, e.1 = s(x, y)} := by
  rw [crossEdgeSet]

/-- Membership characterization of `crossEdgeSet`. -/
@[simp, grind =]
theorem mem_crossEdgeSet_iff {G : SimpleGraph V} {A B : Set V} {e : G.edgeSet} :
    e ∈ crossEdgeSet G A B ↔ ∃ x ∈ A, ∃ y ∈ B, e.1 = s(x, y) := by
  rw [crossEdgeSet_def]; rfl

/-- Symmetry of `crossEdgeSet`: $E_G(A, B) = E_G(B, A)$. -/
theorem crossEdgeSet_comm (G : SimpleGraph V) (A B : Set V) :
    crossEdgeSet G A B = crossEdgeSet G B A := by
  ext e; simp only [mem_crossEdgeSet_iff]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h.trans Sym2.eq_swap⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, h.trans Sym2.eq_swap⟩⟩

private lemma ncard_crossEdgeSet_eq_sum [Finite V] (G : SimpleGraph V) {A B : Finset V}
    (hAB : Disjoint A B) :
    (crossEdgeSet G (A : Set V) (B : Set V)).ncard =
      ∑ x ∈ A, (G.neighborSet x ∩ (B : Set V)).ncard := by
  classical
  let φ : (Σ x : A, {y : B // G.Adj x.1 y.1}) → crossEdgeSet G (A : Set V) (B : Set V) :=
    fun ⟨x, y, hxy⟩ ↦ ⟨⟨s(x.1, y.1), hxy⟩, x.1, x.2, y.1, y.2, rfl⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, y₁, _⟩ ⟨x₂, y₂, _⟩ heq
      have hsym : s(x₁.1, y₁.1) = s(x₂.1, y₂.1) := congrArg (fun z ↦ z.1.1) heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hx, hy⟩ | ⟨hx, _⟩
      · obtain rfl : x₁ = x₂ := Subtype.ext hx
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hy)))
      · exact absurd (hx ▸ x₁.2) ((Finset.disjoint_right.mp hAB) y₂.2)
    · rintro ⟨⟨e, he⟩, x, hx, y, hy, heq⟩
      exact ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, by rwa [← mem_edgeSet, ← heq]⟩, Subtype.ext (Subtype.ext heq.symm)⟩
  have hfinA : ∀ x : A, Finite {y : B // G.Adj x.1 y.1} := fun _ ↦ Subtype.finite
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
    Nat.card_eq_fintype_card, Fintype.card_sigma,
    Finset.sum_coe_sort A (fun x ↦ Fintype.card {y : B // G.Adj x y.1})]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let ψ : {y : B // G.Adj x y.1} ≃ ↑(G.neighborSet x ∩ (B : Set V)) :=
    ⟨fun ⟨y, hy⟩ ↦ ⟨y.1, hy, y.2⟩, fun ⟨y, hyG, hyB⟩ ↦ ⟨⟨y, hyB⟩, hyG⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_congr ψ, Nat.card_coe_set_eq]

/-- The parity weight $\sum_{v \in V(C)} f(v) + |E_G(C, T)|$ of a connected component `C` of
$G - (S \cup T)$. -/
noncomputable def tutteCompWeight [Finite V] (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V)
    (C : (delGraph G ((S : Set V) ∪ (T : Set V))).ConnectedComponent) : ℕ := by
  classical
  exact (∑ v ∈ (Set.toFinite (Subtype.val '' C.supp)).toFinset, f v) +
    (crossEdgeSet G (Subtype.val '' C.supp) (T : Set V)).ncard

/-- The classical Tutte odd-component count $h(S, T)$ (`main.tex:229-233`): the number of
connected components `C` of $G - (S \cup T)$ for which $\sum_{v \in V(C)} f(v) + |E_G(C, T)|$ is
odd. -/
noncomputable def tutteOddCompCount [Finite V] (G : SimpleGraph V) (f : V → ℕ)
    (S T : Finset V) : ℕ :=
  {C : (delGraph G ((S : Set V) ∪ (T : Set V))).ConnectedComponent |
    Odd (tutteCompWeight G f S T C)}.ncard

/-- Definitional unfolding of `tutteOddCompCount`. -/
theorem tutteOddCompCount_def [Finite V] (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) :
    tutteOddCompCount G f S T =
      {C : (delGraph G ((S : Set V) ∪ (T : Set V))).ConnectedComponent |
        Odd (tutteCompWeight G f S T C)}.ncard := by
  rw [tutteOddCompCount]

/-- **Erratum 1 Counterexample**: the literal formula printed in `main.tex:240` for Theorem C,
$\sum_{u \in S} f(u) - \sum_{u \in T} (f(u) + d_S(u)) \ge h(S, T)$, omits the positive term
$+\sum_{u \in T} d_G(u)$ and fails already for $G = K_2$, $f \equiv 1$, $S = \emptyset$, and
$T = V(K_2)$ (where $K_2$ is connected and is its own `1`-factor, yet $-2 < 0$). -/
theorem theoremC_paper_formula_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (f : Fin 2 → ℕ) (S T : Finset (Fin 2)),
      G.Connected ∧ HasFFactor G f ∧ Disjoint S T ∧
        (∑ u ∈ S, (f u : ℤ)) -
          ∑ u ∈ T, ((f u : ℤ) + ((G.neighborSet u ∩ (S : Set (Fin 2))).ncard : ℤ)) <
          (tutteOddCompCount G f S T : ℤ) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let f : Fin 2 → ℕ := fun _ ↦ 1
  let S : Finset (Fin 2) := ∅
  let T : Finset (Fin 2) := Finset.univ
  refine ⟨G, f, S, T, ?_, ?_, Finset.disjoint_empty_left T, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv; exact Reachable.refl u
    · exact (show G.Adj u v from huv).reachable
  · refine ⟨G, isFFactor_iff_degree.mpr ⟨le_rfl, fun v ↦ ?_⟩⟩
    fin_cases v <;> decide
  · have hemp :
        IsEmpty ((delGraph G ((S : Set (Fin 2)) ∪ (T : Set (Fin 2)))).ConnectedComponent) :=
      ⟨fun C ↦ by
        obtain ⟨v, _⟩ := C.nonempty_supp
        exact delVert_notMem v (Or.inr (Finset.mem_coe.mpr (Finset.mem_univ v.1)))⟩
    have hemp_set :
        {C : (delGraph G ((S : Set (Fin 2)) ∪ (T : Set (Fin 2)))).ConnectedComponent |
          Odd (tutteCompWeight G f S T C)} = ∅ := Set.eq_empty_of_isEmpty _
    rw [tutteOddCompCount_def, hemp_set, Set.ncard_empty]
    simp [S, T, f]

private lemma comp_verts_mem_iff [Finite V] {G : SimpleGraph V} {S T : Finset V}
    {C : (delGraph G ((S : Set V) ∪ (T : Set V))).ConnectedComponent} {v : V} :
    v ∈ (Set.toFinite (Subtype.val '' C.supp)).toFinset ↔
      ∃ hv : v ∉ ((S : Set V) ∪ (T : Set V)),
        mkDelVert G ((S : Set V) ∪ (T : Set V)) hv ∈ C.supp := by
  simp only [Set.Finite.mem_toFinset, Set.mem_image]
  exact ⟨fun ⟨w, hwC, hw⟩ ↦
      ⟨hw ▸ delVert_notMem w, by subst hw; simpa [mkDelVert_self] using hwC⟩,
    fun ⟨hv, hmk⟩ ↦ ⟨mkDelVert G ((S : Set V) ∪ (T : Set V)) hv, hmk, mkDelVert_val ..⟩⟩

private lemma hasFFactor_implies_tutte_classical [Finite V] {G : SimpleGraph V} {f : V → ℕ}
    (hFF : HasFFactor G f) {S T : Finset V} (hST : Disjoint S T) :
    tutteOddCompCount G f S T +
        ∑ u ∈ T, (f u + (G.neighborSet u ∩ (S : Set V)).ncard) ≤
      ∑ u ∈ S, f u + ∑ u ∈ T, (G.neighborSet u).ncard := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨F, hF⟩ := hFF
  obtain ⟨hFG, hFdeg⟩ := isFFactor_iff.mp hF
  let STs : Set V := (S : Set V) ∪ (T : Set V)
  let U : Finset V := Finset.univ \ (S ∪ T)
  let H := delGraph G STs
  let V_C (C : H.ConnectedComponent) : Finset V := (Set.toFinite (Subtype.val '' C.supp)).toFinset
  have hVC_sub_U : ∀ C : H.ConnectedComponent, V_C C ⊆ U := fun C v hv ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h ↦
      (comp_verts_mem_iff.mp hv).1
        ((Finset.mem_union.mp h).elim (fun hS ↦ Or.inl hS) (fun hT ↦ Or.inr hT))⟩
  have hVC_disj : Pairwise (fun C₁ C₂ ↦ Disjoint (V_C C₁) (V_C C₂)) := fun _ _ hne ↦
    Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne (ConnectedComponent.eq_of_common_vertex
      (comp_verts_mem_iff.mp hv₁).2 (comp_verts_mem_iff.mp hv₂).2)
  have hVC_biUnion : Finset.univ.biUnion V_C = U := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, U, Finset.mem_sdiff]
    refine ⟨fun ⟨C, hv⟩ ↦ (Finset.mem_sdiff.mp (hVC_sub_U C hv)).2, fun hvST ↦ ?_⟩
    have hv' : v ∉ STs := fun h ↦
      hvST (h.elim (Finset.mem_union_left T) (Finset.mem_union_right S))
    exact ⟨H.connectedComponentMk (mkDelVert G STs hv'),
      comp_verts_mem_iff.mpr ⟨hv', (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩⟩
  have hdisj_US : Disjoint U S := Finset.disjoint_left.mpr fun _ hU hS ↦
    (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_left T hS)
  have hdisj_UT : Disjoint U T := Finset.disjoint_left.mpr fun _ hU hT ↦
    (Finset.mem_sdiff.mp hU).2 (Finset.mem_union_right S hT)
  have hsum_biUnion_cross : ∀ (K : SimpleGraph V) {B : Finset V}, Disjoint U B →
      ∑ C : H.ConnectedComponent, (crossEdgeSet K (V_C C : Set V) (B : Set V)).ncard =
        (crossEdgeSet K (U : Set V) (B : Set V)).ncard := fun K B hUB ↦ by
    rw [Finset.sum_congr rfl fun C _ ↦
        ncard_crossEdgeSet_eq_sum K (hUB.mono_left (hVC_sub_U C)),
      ← Finset.sum_biUnion (fun _ _ _ _ hne ↦ hVC_disj hne), hVC_biUnion,
      ← ncard_crossEdgeSet_eq_sum K hUB]
  have hFG_T_all : ∀ C : H.ConnectedComponent,
      (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard ≤
        (crossEdgeSet G (V_C C : Set V) (T : Set V)).ncard := fun C ↦
    Set.ncard_le_ncard_of_injOn (fun e ↦ ⟨e.1, SimpleGraph.edgeSet_mono hFG e.2⟩)
      (fun _ ⟨x, hx, y, hy, he⟩ ↦ ⟨x, hx, y, hy, he⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : G.edgeSet → _) h)) (Set.toFinite _)
  have hcomp_bound : ∀ C : H.ConnectedComponent, Odd (tutteCompWeight G f S T C) →
      1 ≤ (crossEdgeSet F (V_C C : Set V) (S : Set V)).ncard +
        ((crossEdgeSet G (V_C C : Set V) (T : Set V)).ncard -
          (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard) := by
    intro C hCodd
    have hVC_S := hdisj_US.mono_left (hVC_sub_U C)
    have hVC_T := hdisj_UT.mono_left (hVC_sub_U C)
    have hF_split : ∑ v ∈ V_C C, f v =
        (∑ v ∈ V_C C, (F.neighborSet v ∩ (V_C C : Set V)).ncard) +
          (crossEdgeSet F (V_C C : Set V) (S : Set V)).ncard +
          (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard := by
      have hdeg_split : ∀ v ∈ V_C C, f v = (F.neighborSet v ∩ (V_C C : Set V)).ncard +
          (F.neighborSet v ∩ (S : Set V)).ncard + (F.neighborSet v ∩ (T : Set V)).ncard := by
        intro v hvC
        have hv_eq : F.neighborSet v = (F.neighborSet v ∩ (V_C C : Set V)) ∪
            ((F.neighborSet v ∩ (S : Set V)) ∪ (F.neighborSet v ∩ (T : Set V))) := by
          ext w; simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe]
          refine ⟨fun hw ↦ ?_, fun h ↦ h.elim (·.1) (fun h2 ↦ h2.elim (·.1) (·.1))⟩
          by_cases hwS : w ∈ S
          · exact Or.inr (Or.inl ⟨hw, hwS⟩)
          · by_cases hwT : w ∈ T
            · exact Or.inr (Or.inr ⟨hw, hwT⟩)
            · obtain ⟨_, hvsupp⟩ := comp_verts_mem_iff.mp hvC
              have hwST : w ∉ STs := fun h ↦ h.elim hwS hwT
              exact Or.inl ⟨hw, comp_verts_mem_iff.mpr ⟨hwST, C.mem_supp_of_adj_mem_supp hvsupp
                (by rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact hFG hw)⟩⟩
        have hd1 : Disjoint (F.neighborSet v ∩ (S : Set V)) (F.neighborSet v ∩ (T : Set V)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.disjoint_left.mp hST) h1.2 h2.2
        have hd2 : Disjoint (F.neighborSet v ∩ (V_C C : Set V))
            ((F.neighborSet v ∩ (S : Set V)) ∪ (F.neighborSet v ∩ (T : Set V))) :=
          Set.disjoint_union_right.mpr
            ⟨Set.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.disjoint_left.mp hVC_S) h1.2 h2.2,
             Set.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.disjoint_left.mp hVC_T) h1.2 h2.2⟩
        conv_lhs =>
          rw [← hFdeg v, hv_eq, Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
            Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _), ← add_assoc]
      rw [Finset.sum_congr rfl hdeg_split, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ncard_crossEdgeSet_eq_sum F hVC_S, ncard_crossEdgeSet_eq_sum F hVC_T]
    have hVC_even : Even (∑ v ∈ V_C C, (F.neighborSet v ∩ (V_C C : Set V)).ncard) := by
      let FC : SimpleGraph (V_C C) := F.comap Subtype.val
      have hdeg_ind : ∀ v : V_C C, (F.neighborSet v.1 ∩ (V_C C : Set V)).ncard = FC.degree v :=
        fun v ↦ by
          rw [← FC.ncard_neighborSet, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
          exact Nat.card_congr ⟨fun ⟨w, hwF, hwC⟩ ↦ ⟨⟨w, hwC⟩, hwF⟩,
            fun ⟨w, hw⟩ ↦ ⟨w.1, hw, w.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Finset.sum_coe_sort (V_C C) (fun v ↦ (F.neighborSet v ∩ (V_C C : Set V)).ncard),
        Finset.sum_congr rfl fun v _ ↦ hdeg_ind v, FC.sum_degrees_eq_twice_card_edges]
      exact even_two_mul _
    have hcrossC : (crossEdgeSet G (Subtype.val '' C.supp) (T : Set V)).ncard =
        (crossEdgeSet G (V_C C : Set V) (T : Set V)).ncard := by rw [Set.Finite.coe_toFinset]
    have hV_eq : (Set.toFinite (Subtype.val '' C.supp)).toFinset = V_C C := by ext v; simp [V_C]
    have hFG_T := hFG_T_all C
    obtain ⟨k, hk⟩ := hVC_even.add (even_two_mul (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard)
    have hW_eq : tutteCompWeight G f S T C =
        ((∑ v ∈ V_C C, (F.neighborSet v ∩ (V_C C : Set V)).ncard) +
          2 * (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard) +
          ((crossEdgeSet F (V_C C : Set V) (S : Set V)).ncard +
            ((crossEdgeSet G (V_C C : Set V) (T : Set V)).ncard -
              (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard)) := by
      rw [tutteCompWeight, hcrossC, hV_eq, hF_split]; omega
    by_contra hlt
    have h0 : (crossEdgeSet F (V_C C : Set V) (S : Set V)).ncard +
        ((crossEdgeSet G (V_C C : Set V) (T : Set V)).ncard -
          (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard) = 0 := by omega
    rw [hW_eq, hk, h0, add_zero] at hCodd
    exact absurd hCodd (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩)
  let oddComps : Finset H.ConnectedComponent :=
    Finset.univ.filter fun C ↦ Odd (tutteCompWeight G f S T C)
  have hodd_card : tutteOddCompCount G f S T = oddComps.card := by
    rw [tutteOddCompCount_def, ← Set.ncard_coe_finset oddComps]; congr 1; ext C
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, oddComps, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hsum_odd : oddComps.card ≤
      ∑ C : H.ConnectedComponent, ((crossEdgeSet F (V_C C : Set V) (S : Set V)).ncard +
        ((crossEdgeSet G (V_C C : Set V) (T : Set V)).ncard -
          (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard)) :=
    calc oddComps.card = ∑ _C ∈ oddComps, 1 := by simp
      _ ≤ ∑ C ∈ oddComps, _ :=
        Finset.sum_le_sum fun C hC ↦ hcomp_bound C (Finset.mem_filter.mp hC).2
      _ ≤ ∑ C : H.ConnectedComponent, _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hsum_F_S := hsum_biUnion_cross F hdisj_US
  have hsum_G_T := hsum_biUnion_cross G hdisj_UT
  have hsum_F_T := hsum_biUnion_cross F hdisj_UT
  have hodd_ineq : tutteOddCompCount G f S T + (crossEdgeSet F (U : Set V) (T : Set V)).ncard ≤
      (crossEdgeSet F (U : Set V) (S : Set V)).ncard +
        (crossEdgeSet G (U : Set V) (T : Set V)).ncard := by
    have hadd : ∑ C : H.ConnectedComponent,
        ((crossEdgeSet G (V_C C : Set V) (T : Set V)).ncard -
          (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard) +
        ∑ C : H.ConnectedComponent, (crossEdgeSet F (V_C C : Set V) (T : Set V)).ncard =
        ∑ C : H.ConnectedComponent, (crossEdgeSet G (V_C C : Set V) (T : Set V)).ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun C _ ↦ Nat.sub_add_cancel (hFG_T_all C)
    rw [Finset.sum_add_distrib] at hsum_odd; rw [hodd_card]; omega
  have hS_bound : (crossEdgeSet F (S : Set V) (U : Set V)).ncard +
      (crossEdgeSet F (S : Set V) (T : Set V)).ncard ≤ ∑ u ∈ S, f u := by
    rw [ncard_crossEdgeSet_eq_sum F hdisj_US.symm, ncard_crossEdgeSet_eq_sum F hST,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hdu : Disjoint (F.neighborSet u ∩ (U : Set V)) (F.neighborSet u ∩ (T : Set V)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.disjoint_left.mp hdisj_UT) h1.2 h2.2
    rw [← Set.ncard_union_eq hdu (Set.toFinite _) (Set.toFinite _), ← hFdeg u]
    exact Set.ncard_le_ncard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      (Set.toFinite _)
  have hT_bound : ∑ u ∈ T, f u + (crossEdgeSet G (T : Set V) (U : Set V)).ncard +
      (crossEdgeSet G (T : Set V) (S : Set V)).ncard ≤
      ∑ u ∈ T, (G.neighborSet u).ncard + (crossEdgeSet F (T : Set V) (U : Set V)).ncard +
        (crossEdgeSet F (T : Set V) (S : Set V)).ncard := by
    rw [ncard_crossEdgeSet_eq_sum G hdisj_UT.symm, ncard_crossEdgeSet_eq_sum G hST.symm,
      ncard_crossEdgeSet_eq_sum F hdisj_UT.symm, ncard_crossEdgeSet_eq_sum F hST.symm]
    have hper : ∀ u ∈ T,
        f u + (G.neighborSet u ∩ (U : Set V)).ncard + (G.neighborSet u ∩ (S : Set V)).ncard ≤
          (G.neighborSet u).ncard + (F.neighborSet u ∩ (U : Set V)).ncard +
            (F.neighborSet u ∩ (S : Set V)).ncard := by
      intro u _; let US : Set V := (U : Set V) ∪ (S : Set V)
      have split_card : ∀ K : SimpleGraph V,
          (K.neighborSet u).ncard = (K.neighborSet u ∩ (U : Set V)).ncard +
            (K.neighborSet u ∩ (S : Set V)).ncard + (K.neighborSet u \ US).ncard := fun K ↦ by
        have hd : Disjoint (K.neighborSet u ∩ (U : Set V)) (K.neighborSet u ∩ (S : Set V)) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.disjoint_left.mp hdisj_US) h1.2 h2.2
        rw [← Set.ncard_inter_add_ncard_sdiff_eq_ncard (K.neighborSet u) US (Set.toFinite _),
          Set.inter_union_distrib_left, Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
      have hcard_rem : (F.neighborSet u \ US).ncard ≤ (G.neighborSet u \ US).ncard :=
        Set.ncard_le_ncard (fun _ hw ↦ ⟨hFG hw.1, hw.2⟩) (Set.toFinite _)
      have hFc := split_card F; rw [hFdeg u] at hFc; have hGc := split_card G; omega
    simpa only [Finset.sum_add_distrib] using Finset.sum_le_sum hper
  have hG_TS_eq : (crossEdgeSet G (T : Set V) (S : Set V)).ncard =
      ∑ u ∈ T, (G.neighborSet u ∩ (S : Set V)).ncard := ncard_crossEdgeSet_eq_sum G hST.symm
  rw [crossEdgeSet_comm F U S, crossEdgeSet_comm F T S, crossEdgeSet_comm F T U,
    crossEdgeSet_comm G T U] at *
  rw [Finset.sum_add_distrib]; omega

private lemma oddCompCount_tutteBlowupSet_eq [Finite V] (G : SimpleGraph V) (f : V → ℕ)
    (S T : Finset V) (hST : Disjoint S T) (hle : ∀ u, f u ≤ (G.neighborSet u).ncard)
    (hstrict : ∀ y, y ∉ S → y ∉ T → f y < (G.neighborSet y).ncard) :
    oddCompCount (tutteFactorGraph G f) (tutteBlowupSet G f S T) =
      tutteOddCompCount G f S T +
        ∑ u ∈ S, ((G.neighborSet u).ncard - f u) +
        ∑ u ∈ T, (G.neighborSet u ∩ (S : Set V)).ncard := by
  classical
  have := Fintype.ofFinite V
  have : Finite (TutteFactorVert G f) := finite_tutteFactorVert G f
  let X := tutteBlowupSet G f S T
  let H := delGraph (tutteFactorGraph G f) X
  let V_H := ((⊤ : (tutteFactorGraph G f).Subgraph).deleteVerts X).verts
  let STs : Set V := (S : Set V) ∪ (T : Set V)
  let HG := delGraph G STs
  let V_C (C : HG.ConnectedComponent) : Finset V := (Set.toFinite (Subtype.val '' C.supp)).toFinset
  have hVC_notST : ∀ {C u}, u ∈ V_C C → u ∉ STs := fun h ↦ (comp_verts_mem_iff.mp h).1
  have hVC_supp : ∀ {C u} (hu : u ∉ STs), u ∈ V_C C ↔ mkDelVert G STs hu ∈ C.supp := by
    intro C u hu; constructor
    · intro h; obtain ⟨hu', hm⟩ := comp_verts_mem_iff.mp h
      rwa [show mkDelVert G STs hu = mkDelVert G STs hu' from Subtype.ext (by simp)]
    · exact fun h ↦ comp_verts_mem_iff.mpr ⟨hu, h⟩
  let IsoIdx := (Σ u : S, Fin ((G.neighborSet u.1).ncard - f u.1)) ⊕
    (Σ u : T, ↑(G.neighborSet u.1 ∩ (S : Set V)))
  let isoVert : IsoIdx → V_H
    | .inl p => mkDelVert (tutteFactorGraph G f) X
        (by simp [X, Finset.disjoint_left.mp hST p.1.2]) (w := .inr ⟨p.1.1, p.2⟩)
    | .inr p => mkDelVert (tutteFactorGraph G f) X
        (by simp [X, Finset.disjoint_right.mp hST p.1.2]) (w := .inl ⟨p.1.1, ⟨p.2.1, p.2.2.1⟩⟩)
  have hisoVert_inj : Function.Injective isoVert := by
    rintro (⟨⟨u₁, _⟩, j₁⟩ | ⟨⟨u₁, _⟩, w₁, _, _⟩) (⟨⟨u₂, _⟩, j₂⟩ | ⟨⟨u₂, _⟩, w₂, _, _⟩) heq
    · obtain ⟨rfl, hj⟩ := by simpa [isoVert] using congrArg Subtype.val heq
      cases eq_of_heq hj; rfl
    · have := congrArg Subtype.val heq; simp [isoVert] at this
    · have := congrArg Subtype.val heq; simp [isoVert] at this
    · obtain ⟨rfl, hw⟩ := by simpa [isoVert] using congrArg Subtype.val heq
      have hw_eq : w₁ = w₂ := congrArg Subtype.val (eq_of_heq hw)
      subst hw_eq; rfl
  have hisoVert_iso : ∀ p b, ¬ H.Adj (isoVert p) b := by
    rintro (⟨⟨u, huS⟩, j⟩ | ⟨⟨u, huT⟩, w, _, hwS⟩) b hab
    · rw [delGraph_adj, mkDelVert_val] at hab
      rcases hb1 : b.1 with ⟨u', w'⟩ | ⟨u', j'⟩
      · rw [hb1, tutteFactorGraph_adj_inr_inl] at hab; dsimp only at hab
        exact delVert_notMem b (hb1 ▸ (inl_mem_tutteBlowupSet_iff G f S T u' w').mpr (hab ▸ huS))
      · rw [hb1] at hab; exact (tutteFactorGraph_adj_inr_inr G f _ _) hab
    · rw [delGraph_adj, mkDelVert_val] at hab
      rcases hb1 : b.1 with ⟨u', w'⟩ | ⟨u', j'⟩
      · rw [hb1, tutteFactorGraph_adj_inl_inl] at hab; dsimp only at hab
        exact delVert_notMem b (hb1 ▸ (inl_mem_tutteBlowupSet_iff G f S T u' w').mpr (hab.2 ▸ hwS))
      · rw [hb1, tutteFactorGraph_adj_inl_inr] at hab; dsimp only at hab
        exact delVert_notMem b (hb1 ▸ (inr_mem_tutteBlowupSet_iff G f S T u' j').mpr (hab ▸ huT))
  have hisPairTT_even : ∀ (v : V_H) (u w : V), u ∈ T → w ∈ T → ∀ huw : G.Adj u w,
      v.1 = .inl ⟨u, ⟨w, huw⟩⟩ → ¬ Odd (H.connectedComponentMk v).supp.ncard := by
    intro v u w huT hwT huw hv1 hodd
    let v' : V_H := mkDelVert (tutteFactorGraph G f) X
      (by simp [X, Finset.disjoint_right.mp hST hwT]) (w := .inl ⟨w, ⟨u, huw.symm⟩⟩)
    have hadj_vv' : H.Adj v v' := by
      rw [delGraph_adj, hv1, mkDelVert_val, tutteFactorGraph_adj_inl_inl]; exact ⟨rfl, rfl⟩
    have uniq_nbr : ∀ (a₀ : V_H) (u₀ w₀ : V) (h₀ : G.Adj u₀ w₀), u₀ ∈ T →
        a₀.1 = .inl ⟨u₀, ⟨w₀, h₀⟩⟩ → ∀ b, H.Adj a₀ b → b.1 = .inl ⟨w₀, ⟨u₀, h₀.symm⟩⟩ := by
      intro a₀ u₀ w₀ _ hu₀T ha₀ b hab; rw [delGraph_adj, ha₀] at hab
      rcases b with ⟨⟨u', w'⟩ | ⟨u', j'⟩, hb⟩
      · rw [tutteFactorGraph_adj_inl_inl] at hab; rcases hab with ⟨h1, h2⟩; dsimp only at h1 h2
        have hsub : ∀ x : V, x ∈ G.neighborSet u' ↔ x ∈ G.neighborSet w₀ := fun x ↦ by rw [h2]
        exact congrArg Sum.inl (Sigma.ext h2.symm ((Subtype.heq_iff_coe_eq hsub).mpr h1.symm))
      · rw [tutteFactorGraph_adj_inl_inr] at hab; dsimp only at hab
        exact absurd ((inr_mem_tutteBlowupSet_iff G f S T u' j').mpr (hab ▸ hu₀T)) hb.2
    have hv_uniq : ∀ b, H.Adj v b → b = v' := fun b hvb ↦
      Subtype.ext ((uniq_nbr v u w huw huT hv1 b hvb).trans (mkDelVert_val ..).symm)
    have hv'_uniq : ∀ b, H.Adj v' b → b = v := fun b hv'b ↦
      Subtype.ext ((uniq_nbr v' w u huw.symm hwT (mkDelVert_val ..) b hv'b).trans hv1.symm)
    have hsupp_vv' : (H.connectedComponentMk v).supp = {v, v'} := by
      ext b; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ Reachable.refl _)
        (fun h ↦ h ▸ hadj_vv'.symm.reachable)⟩
      obtain ⟨p⟩ := h
      have hwalk : ∀ {a c : V_H} (q : H.Walk a c), c = v ∨ c = v' → a = v ∨ a = v' := by
        intro a c q; induction q with
        | nil => exact id
        | cons hac _ ih =>
          intro hc
          exact (ih hc).elim (fun h ↦ Or.inr (hv_uniq _ (h ▸ hac.symm)))
            (fun h ↦ Or.inl (hv'_uniq _ (h ▸ hac.symm)))
      exact hwalk p (Or.inl rfl)
    have hne : v ≠ v' := fun h ↦ by
      have h1 : (v.1 : TutteFactorVert G f) = v'.1 := congrArg Subtype.val h
      rw [hv1, mkDelVert_val] at h1
      have h2 : u = w := (Sigma.mk.inj (Sum.inl.inj h1)).1
      exact G.loopless.irrefl u (h2 ▸ huw)
    rw [hsupp_vv', Set.ncard_pair hne] at hodd
    exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hodd
  let bodyVert (C : HG.ConnectedComponent) : Set V_H :=
    {a : V_H |
      (∃ u ∈ V_C C, ∃ j, a.1 = .inr ⟨u, j⟩) ∨
      (∃ u ∈ V_C C, ∃ w : G.neighborSet u, a.1 = .inl ⟨u, w⟩) ∨
      (∃ u ∈ T, ∃ w ∈ V_C C, ∃ huw : G.Adj u w, a.1 = .inl ⟨u, ⟨w, huw⟩⟩)}
  let repVert (y : ((⊤ : G.Subgraph).deleteVerts STs).verts) : V_H :=
    have hyST := delVert_notMem y
    mkDelVert (tutteFactorGraph G f) X (by simpa [X] using fun h ↦ hyST (Or.inr h))
      (w := .inr ⟨y.1, ⟨0, Nat.sub_pos_of_lt
        (hstrict y.1 (fun h ↦ hyST (Or.inl h)) (fun h ↦ hyST (Or.inr h)))⟩⟩)
  have hrep_mem : ∀ {C : HG.ConnectedComponent} {y}, y ∈ C.supp → repVert y ∈ bodyVert C :=
    fun {C y} hy ↦ Or.inl ⟨y.1,
      (hVC_supp (delVert_notMem y)).mpr (by simpa [mkDelVert_self] using hy), _, mkDelVert_val ..⟩
  have hbody_adj : ∀ {C : HG.ConnectedComponent} {a b : V_H},
      H.Adj a b → a ∈ bodyVert C → b ∈ bodyVert C := by
    intro C a b hab ha; rw [delGraph_adj] at hab
    rcases hb1 : b.1 with ⟨u₂, w₂⟩ | ⟨u₂, j₂⟩
    · rcases ha with ⟨u₁, hu₁, j₁, ha1⟩ | ⟨u₁, hu₁, w₁, ha1⟩ | ⟨u₁, _, w₁, hw₁, _, ha1⟩
      · rw [ha1, hb1, tutteFactorGraph_adj_inr_inl] at hab; dsimp only at hab
        exact Or.inr (Or.inl ⟨u₂, hab ▸ hu₁, w₂, hb1⟩)
      · rw [ha1, hb1, tutteFactorGraph_adj_inl_inl] at hab; dsimp only at hab
        have hu₂S : u₂ ∉ S :=
          fun h ↦ delVert_notMem b (hb1 ▸ (inl_mem_tutteBlowupSet_iff G f S T u₂ w₂).mpr h)
        by_cases hu₂T : u₂ ∈ T
        · exact Or.inr (Or.inr ⟨u₂, hu₂T, u₁, hu₁, hab.1 ▸ w₂.2, hb1.trans (congrArg
            (fun z : G.neighborSet u₂ ↦ (Sum.inl ⟨u₂, z⟩ : TutteFactorVert G f))
            (Subtype.ext hab.1.symm))⟩)
        · have hu₂ST : u₂ ∉ STs := fun h ↦ h.elim hu₂S hu₂T
          have hsupp₁ := (hVC_supp (hVC_notST hu₁)).mp hu₁
          have hadj : HG.Adj (mkDelVert G STs (hVC_notST hu₁)) (mkDelVert G STs hu₂ST) := by
            rw [delGraph_adj, mkDelVert_val, mkDelVert_val]; exact hab.2 ▸ w₁.2
          exact Or.inr (Or.inl ⟨u₂, (hVC_supp hu₂ST).mpr (C.mem_supp_of_adj_mem_supp hsupp₁ hadj),
            w₂, hb1⟩)
      · rw [ha1, hb1, tutteFactorGraph_adj_inl_inl] at hab; dsimp only at hab
        exact Or.inr (Or.inl ⟨u₂, hab.2 ▸ hw₁, w₂, hb1⟩)
    · rcases ha with ⟨u₁, hu₁, j₁, ha1⟩ | ⟨u₁, hu₁, w₁, ha1⟩ | ⟨u₁, hu₁T, _, _, _, ha1⟩
      · rw [ha1, hb1] at hab; exact ((tutteFactorGraph_adj_inr_inr G f _ _) hab).elim
      · rw [ha1, hb1, tutteFactorGraph_adj_inl_inr] at hab; dsimp only at hab
        exact Or.inl ⟨u₂, hab ▸ hu₁, j₂, hb1⟩
      · rw [ha1, hb1, tutteFactorGraph_adj_inl_inr] at hab; dsimp only at hab
        exact absurd (hb1 ▸ (inr_mem_tutteBlowupSet_iff G f S T u₂ j₂).mpr (hab ▸ hu₁T))
          (delVert_notMem b)
  have hHG_adj_rep : ∀ {y₁ y₂ : ((⊤ : G.Subgraph).deleteVerts STs).verts},
      HG.Adj y₁ y₂ → H.Reachable (repVert y₁) (repVert y₂) := by
    intro y₁ y₂ hy; have hG : G.Adj y₁.1 y₂.1 := delGraph_adj.mp hy
    let m₁ : V_H := mkDelVert (tutteFactorGraph G f) X
      (by simpa [X] using fun h ↦ delVert_notMem y₁ (Or.inl h)) (w := .inl ⟨y₁.1, ⟨y₂.1, hG⟩⟩)
    let m₂ : V_H := mkDelVert (tutteFactorGraph G f) X
      (by simpa [X] using fun h ↦ delVert_notMem y₂ (Or.inl h)) (w := .inl ⟨y₂.1, ⟨y₁.1, hG.symm⟩⟩)
    have h1 : H.Adj (repVert y₁) m₁ := by
      dsimp only [repVert]; rw [delGraph_adj, mkDelVert_val, mkDelVert_val,
        tutteFactorGraph_adj_inr_inl]
    have h2 : H.Adj m₁ m₂ := by
      rw [delGraph_adj, mkDelVert_val, mkDelVert_val, tutteFactorGraph_adj_inl_inl]
      exact ⟨rfl, rfl⟩
    have h3 : H.Adj m₂ (repVert y₂) := by
      dsimp only [repVert]; rw [delGraph_adj, mkDelVert_val, mkDelVert_val,
        tutteFactorGraph_adj_inl_inr]
    exact h1.reachable.trans (h2.reachable.trans h3.reachable)
  have hHG_reach_rep : ∀ {y₁ y₂ : ((⊤ : G.Subgraph).deleteVerts STs).verts},
      HG.Reachable y₁ y₂ → H.Reachable (repVert y₁) (repVert y₂) := fun h ↦ by
    obtain ⟨p⟩ := h
    induction p with
    | nil => exact Reachable.refl _
    | cons hab _ ih => exact (hHG_adj_rep hab).trans ih
  have hbody_reach : ∀ {C : HG.ConnectedComponent} {a : V_H},
      a ∈ bodyVert C → ∃ y ∈ C.supp, H.Reachable a (repVert y) := by
    intro C a ha
    rcases ha with ⟨u, huC, j, ha1⟩ | ⟨u, huC, w, ha1⟩ | ⟨u, _, w, hwC, huw, ha1⟩
    · have huST := hVC_notST huC
      obtain ⟨w₀, hw₀⟩ := (Set.ncard_pos (Set.toFinite (G.neighborSet u))).mp
        (lt_of_le_of_lt (Nat.zero_le _) (hstrict u (fun h ↦ huST (Or.inl h))
          (fun h ↦ huST (Or.inr h))))
      let m : V_H := mkDelVert (tutteFactorGraph G f) X
        (by simpa [X] using fun h ↦ huST (Or.inl h)) (w := .inl ⟨u, ⟨w₀, hw₀⟩⟩)
      have ham : H.Adj a m := by
        rw [delGraph_adj, ha1, mkDelVert_val, tutteFactorGraph_adj_inr_inl]
      have hmr : H.Adj m (repVert (mkDelVert G STs huST)) := by
        dsimp only [repVert]; rw [delGraph_adj, mkDelVert_val, mkDelVert_val,
          tutteFactorGraph_adj_inl_inr]; dsimp only; rw [mkDelVert_val]
      exact ⟨_, (hVC_supp huST).mp huC, ham.reachable.trans hmr.reachable⟩
    · refine ⟨mkDelVert G STs (hVC_notST huC), (hVC_supp (hVC_notST huC)).mp huC, ?_⟩
      exact (show H.Adj a (repVert (mkDelVert G STs (hVC_notST huC))) by
        dsimp only [repVert]; rw [delGraph_adj, ha1, mkDelVert_val,
          tutteFactorGraph_adj_inl_inr]; dsimp only; rw [mkDelVert_val]).reachable
    · have hwST := hVC_notST hwC
      let m : V_H := mkDelVert (tutteFactorGraph G f) X
        (by simpa [X] using fun h ↦ hwST (Or.inl h)) (w := .inl ⟨w, ⟨u, huw.symm⟩⟩)
      have ham : H.Adj a m := by
        rw [delGraph_adj, ha1, mkDelVert_val, tutteFactorGraph_adj_inl_inl]; exact ⟨rfl, rfl⟩
      have hmr : H.Adj m (repVert (mkDelVert G STs hwST)) := by
        dsimp only [repVert]; rw [delGraph_adj, mkDelVert_val, mkDelVert_val,
          tutteFactorGraph_adj_inl_inr]; dsimp only; rw [mkDelVert_val]
      exact ⟨_, (hVC_supp hwST).mp hwC, ham.reachable.trans hmr.reachable⟩
  let K_of (C : HG.ConnectedComponent) : H.ConnectedComponent :=
    C.lift (fun y ↦ H.connectedComponentMk (repVert y))
      (fun _ _ p _ ↦ ConnectedComponent.sound (hHG_reach_rep ⟨p⟩))
  have hK_of_supp : ∀ C : HG.ConnectedComponent, (K_of C).supp = bodyVert C := by
    intro C; ext a; obtain ⟨y₀, hy₀C⟩ := C.nonempty_supp
    have hy₀ := (ConnectedComponent.mem_supp_iff C y₀).mp hy₀C
    have hK_eq : K_of C = H.connectedComponentMk (repVert y₀) := by rw [← hy₀]; rfl
    rw [hK_eq, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; constructor
    · intro h; obtain ⟨q⟩ := h
      have hwalk : ∀ {x y : V_H} (_ : H.Walk x y), x ∈ bodyVert C → y ∈ bodyVert C := by
        intro x y p; induction p with
        | nil => exact id
        | cons hxz _ ih => exact fun hx ↦ ih (hbody_adj hxz hx)
      exact hwalk q.reverse (hrep_mem hy₀C)
    · intro ha; obtain ⟨y, hyC, hya⟩ := hbody_reach ha
      have hyy₀ : HG.Reachable y y₀ := ConnectedComponent.eq.mp
        (((ConnectedComponent.mem_supp_iff C y).mp hyC).trans hy₀.symm)
      exact hya.trans (hHG_reach_rep hyy₀)
  have hK_of_odd_iff : ∀ C : HG.ConnectedComponent,
      Odd (K_of C).supp.ncard ↔ Odd (tutteCompWeight G f S T C) := by
    intro C
    have hVC_coe : ((V_C C) : Set V) = Subtype.val '' C.supp := Set.Finite.coe_toFinset _
    have hVC_disjT : Disjoint (V_C C) T :=
      Finset.disjoint_left.mpr fun _ hv hvT ↦ hVC_notST hv (Or.inr hvT)
    let bodyIdx := (Σ y : V_C C, Fin ((G.neighborSet y.1).ncard - f y.1)) ⊕
      (Σ y : V_C C, G.neighborSet y.1) ⊕ (Σ y : V_C C, ↑(G.neighborSet y.1 ∩ (T : Set V)))
    let bodyEquiv : bodyIdx ≃ bodyVert C :=
      { toFun := fun
          | .inl ⟨y, j⟩ =>
            ⟨⟨.inr ⟨y.1, j⟩, Set.mem_univ _,
              by simpa [X] using fun h ↦ hVC_notST y.2 (Or.inr h)⟩,
              Or.inl ⟨y.1, y.2, j, rfl⟩⟩
          | .inr (.inl ⟨y, w⟩) =>
            ⟨⟨.inl ⟨y.1, w⟩, Set.mem_univ _,
              by simpa [X] using fun h ↦ hVC_notST y.2 (Or.inl h)⟩,
              Or.inr (Or.inl ⟨y.1, y.2, w, rfl⟩)⟩
          | .inr (.inr ⟨y, u, hyu, huT⟩) =>
            ⟨⟨.inl ⟨u, ⟨y.1, (hyu : G.Adj y.1 u).symm⟩⟩, Set.mem_univ _,
              by simp [X, Finset.disjoint_right.mp hST huT]⟩,
              Or.inr (Or.inr ⟨u, huT, y.1, y.2, (hyu : G.Adj y.1 u).symm, rfl⟩)⟩
        invFun := fun ⟨a, ha⟩ ↦ match hval : a.1 with
          | .inr ⟨u, j⟩ =>
            have hu : u ∈ V_C C := by
              rcases ha with ⟨v, hv, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, _, he⟩ <;>
                rw [hval] at he
              · obtain ⟨rfl, _⟩ := (by simpa using he : u = v ∧ _); exact hv
              · simp at he
              · simp at he
            Sum.inl ⟨⟨u, hu⟩, j⟩
          | .inl ⟨u, w⟩ =>
            if hu : u ∈ V_C C then Sum.inr (Sum.inl ⟨⟨u, hu⟩, w⟩)
            else
              have huT : u ∈ T ∧ w.1 ∈ V_C C := by
                rcases ha with ⟨_, _, _, he⟩ | ⟨v, hv, _, he⟩ | ⟨v, hvT, z, hz, _, he⟩ <;>
                  rw [hval] at he
                · simp at he
                · obtain ⟨rfl, _⟩ := (by simpa using he : u = v ∧ _); exact absurd hv hu
                · obtain ⟨rfl, hw⟩ := (by simpa using he : u = v ∧ _)
                  exact ⟨hvT, (congrArg Subtype.val (eq_of_heq hw)) ▸ hz⟩
              Sum.inr (Sum.inr ⟨⟨w.1, huT.2⟩, ⟨u, w.2.symm, huT.1⟩⟩)
        left_inv := by
          rintro (⟨⟨y, hy⟩, j⟩ | ⟨⟨y, hy⟩, w⟩ | ⟨⟨y, hy⟩, u, hyu, huT⟩)
          · rfl
          · dsimp only; split_ifs; rfl
          · dsimp only; split_ifs with h
            · exact absurd (hVC_notST h) (fun hh ↦ hh (Or.inr huT))
            · rfl
        right_inv := by
          rintro ⟨⟨a, ha_univ, ha_X⟩, ha⟩; apply Subtype.ext; apply Subtype.ext
          rcases a with ⟨u, w⟩ | ⟨u, j⟩
          · dsimp only; split_ifs <;> rfl
          · rfl }
    have hcard_body : (K_of C).supp.ncard =
        ∑ y ∈ V_C C, ((G.neighborSet y).ncard - f y) +
          ∑ y ∈ V_C C, (G.neighborSet y).ncard +
          ∑ y ∈ V_C C, (G.neighborSet y ∩ (T : Set V)).ncard := by
      rw [hK_of_supp, ← Nat.card_coe_set_eq, ← Nat.card_congr bodyEquiv, Nat.card_eq_fintype_card,
        Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma,
        Fintype.card_sigma,
        Finset.sum_coe_sort (V_C C) (fun y ↦ Fintype.card (Fin ((G.neighborSet y).ncard - f y))),
        Finset.sum_coe_sort (V_C C) (fun y ↦ Fintype.card (G.neighborSet y)),
        Finset.sum_coe_sort (V_C C) (fun y ↦ Fintype.card ↑(G.neighborSet y ∩ (T : Set V))),
        ← add_assoc]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_fin _
        · exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      · exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hcross_eq : ∑ y ∈ V_C C, (G.neighborSet y ∩ (T : Set V)).ncard =
        (crossEdgeSet G (Subtype.val '' C.supp) (T : Set V)).ncard := by
      rw [← hVC_coe]; exact (ncard_crossEdgeSet_eq_sum G hVC_disjT).symm
    have hsum_deg : ∑ y ∈ V_C C, ((G.neighborSet y).ncard - f y) + ∑ y ∈ V_C C, f y =
        ∑ y ∈ V_C C, (G.neighborSet y).ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ Nat.sub_add_cancel (hle y)
    have hV_eq : (Set.toFinite (Subtype.val '' C.supp)).toFinset = V_C C := by ext v; simp [V_C]
    have hW_eq : tutteCompWeight G f S T C =
        ∑ y ∈ V_C C, f y + (crossEdgeSet G (Subtype.val '' C.supp) (T : Set V)).ncard := by
      rw [tutteCompWeight, hV_eq]
    have hev : Even ((K_of C).supp.ncard + tutteCompWeight G f S T C) :=
      ⟨∑ y ∈ V_C C, (G.neighborSet y).ncard +
        (crossEdgeSet G (Subtype.val '' C.supp) (T : Set V)).ncard, by omega⟩
    rw [Nat.even_add] at hev
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]; exact not_congr hev
  let O₁ : Set H.ConnectedComponent := Set.range fun p ↦ H.connectedComponentMk (isoVert p)
  let O₂ : Set H.ConnectedComponent :=
    K_of '' {C : HG.ConnectedComponent | Odd (tutteCompWeight G f S T C)}
  have hO₁_inj : Function.Injective (fun p ↦ H.connectedComponentMk (isoVert p)) := by
    intro p₁ p₂ heq; dsimp only at heq
    have hmem : isoVert p₂ ∈ (H.connectedComponentMk (isoVert p₁)).supp := by
      rw [heq, ConnectedComponent.mem_supp_iff]
    rw [supp_connectedComponentMk_singleton _ (hisoVert_iso _), Set.mem_singleton_iff] at hmem
    exact hisoVert_inj hmem.symm
  have hK_of_inj : Function.Injective K_of := fun C₁ C₂ heq ↦ by
    obtain ⟨y₁, hy₁C⟩ := C₁.nonempty_supp
    have hy₁_mem : repVert y₁ ∈ (K_of C₂).supp := by
      rw [← heq, hK_of_supp C₁]; exact hrep_mem hy₁C
    rw [hK_of_supp C₂] at hy₁_mem
    rcases hy₁_mem with ⟨u, huC, _, hu1⟩ | ⟨u, huC, _, hu1⟩ | ⟨u, _, _, _, _, hu1⟩
    · obtain ⟨hu_eq, _⟩ := by simpa [repVert] using hu1
      exact ConnectedComponent.eq_of_common_vertex hy₁C
        (by simpa [mkDelVert_self] using (hVC_supp (delVert_notMem y₁)).mp (hu_eq ▸ huC))
    · simp [repVert] at hu1
    · simp [repVert] at hu1
  have hdisj12 : Disjoint O₁ O₂ := Set.disjoint_left.mpr fun _ ⟨p, h1⟩ ⟨C, _, h2⟩ ↦ by
    dsimp only at h1
    obtain ⟨y, hyC⟩ := C.nonempty_supp
    have hmem : repVert y ∈ (H.connectedComponentMk (isoVert p)).supp := by
      rw [h1, ← h2, hK_of_supp C]; exact hrep_mem hyC
    rw [supp_connectedComponentMk_singleton _ (hisoVert_iso _), Set.mem_singleton_iff] at hmem
    rcases p with ⟨⟨u, huS⟩, j⟩ | ⟨⟨u, huT⟩, w, _, _⟩
    · obtain ⟨hy_eq, _⟩ := by simpa [isoVert, repVert] using congrArg Subtype.val hmem
      exact delVert_notMem y (Or.inl (hy_eq ▸ huS))
    · have := congrArg Subtype.val hmem; simp [isoVert, repVert] at this
  have hpart : H.oddComponents = O₁ ∪ O₂ := by
    ext K; constructor
    · intro hKodd
      obtain ⟨v, hvK⟩ := K.nonempty_supp
      have hKv : K = H.connectedComponentMk v := ((ConnectedComponent.mem_supp_iff K v).mp hvK).symm
      have of_body : ∀ C : HG.ConnectedComponent, v ∈ bodyVert C → K ∈ O₁ ∪ O₂ := fun C hvC ↦ by
        have hKC : K = K_of C :=
          ConnectedComponent.eq_of_common_vertex hvK (by rw [hK_of_supp]; exact hvC)
        exact Or.inr ⟨C, (hK_of_odd_iff C).mp (hKC ▸ hKodd), hKC.symm⟩
      rcases hv' : v.1 with ⟨u, ⟨w, huw⟩⟩ | ⟨u, j⟩
      · have huS : u ∉ S := fun h ↦
          delVert_notMem v (hv' ▸ (inl_mem_tutteBlowupSet_iff G f S T u ⟨w, huw⟩).mpr h)
        by_cases huT : u ∈ T
        · by_cases hwS : w ∈ S
          · refine Or.inl ⟨.inr ⟨⟨u, huT⟩, ⟨w, ⟨huw, hwS⟩⟩⟩, ?_⟩
            rw [hKv]
            exact congrArg H.connectedComponentMk
              (Subtype.ext (by dsimp only [isoVert]; rw [mkDelVert_val]; exact hv'.symm))
          · by_cases hwT : w ∈ T
            · exact absurd hKodd (hKv ▸ hisPairTT_even v u w huT hwT huw hv')
            · have hwST : w ∉ STs := fun h ↦ h.elim hwS hwT
              exact of_body (HG.connectedComponentMk (mkDelVert G STs hwST))
                (Or.inr (Or.inr ⟨u, huT, w, (hVC_supp hwST).mpr rfl, huw, hv'⟩))
        · have huST : u ∉ STs := fun h ↦ h.elim huS huT
          exact of_body (HG.connectedComponentMk (mkDelVert G STs huST))
            (Or.inr (Or.inl ⟨u, (hVC_supp huST).mpr rfl, ⟨w, huw⟩, hv'⟩))
      · have huT : u ∉ T := fun h ↦
          delVert_notMem v (hv' ▸ (inr_mem_tutteBlowupSet_iff G f S T u j).mpr h)
        by_cases huS : u ∈ S
        · refine Or.inl ⟨.inl ⟨⟨u, huS⟩, j⟩, ?_⟩
          rw [hKv]
          exact congrArg H.connectedComponentMk
            (Subtype.ext (by dsimp only [isoVert]; rw [mkDelVert_val]; exact hv'.symm))
        · have huST : u ∉ STs := fun h ↦ h.elim huS huT
          exact of_body (HG.connectedComponentMk (mkDelVert G STs huST))
            (Or.inl ⟨u, (hVC_supp huST).mpr rfl, j, hv'⟩)
    · rintro (⟨p, rfl⟩ | ⟨C, hCodd, rfl⟩)
      · change Odd (H.connectedComponentMk (isoVert p)).supp.ncard
        rw [supp_connectedComponentMk_singleton _ (hisoVert_iso p), Set.ncard_singleton]
        exact odd_one
      · exact (hK_of_odd_iff C).mpr hCodd
  have hO₁_card : O₁.ncard = ∑ u ∈ S, ((G.neighborSet u).ncard - f u) +
      ∑ u ∈ T, (G.neighborSet u ∩ (S : Set V)).ncard := by
    rw [Set.ncard_range_of_injective hO₁_inj, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_sigma, Fintype.card_sigma,
      Finset.sum_coe_sort S (fun u ↦ Fintype.card (Fin ((G.neighborSet u).ncard - f u))),
      Finset.sum_coe_sort T (fun u ↦ Fintype.card ↑(G.neighborSet u ∩ (S : Set V)))]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Fintype.card_fin _
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hO₂_card : O₂.ncard = tutteOddCompCount G f S T := by
    rw [show O₂ = _ from rfl, Set.ncard_image_of_injective _ hK_of_inj, tutteOddCompCount_def]
  rw [oddCompCount_def, hpart, Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _),
    hO₁_card, hO₂_card]
  omega

/-- **Theorem C** (`\label{thm:tuttefb}`, sharp repaired Tutte $f$-factor characterization): a
finite simple graph `G` has an `f`-factor if and only if for every pair of disjoint vertex subsets
`S, T`, $h(S, T) + \sum_{u \in T} (f(u) + d_S(u)) \le \sum_{u \in S} f(u) + \sum_{u \in T} d_G(u)$.
-/
theorem hasFFactor_iff_tutte_classical [Finite V] (G : SimpleGraph V) (f : V → ℕ) :
    HasFFactor G f ↔
      ∀ S T : Finset V, Disjoint S T →
        tutteOddCompCount G f S T +
            ∑ u ∈ T, (f u + (G.neighborSet u ∩ (S : Set V)).ncard) ≤
          ∑ u ∈ S, f u + ∑ u ∈ T, (G.neighborSet u).ncard := by
  classical
  have := Fintype.ofFinite V
  constructor
  · exact fun hFF S T hST ↦ hasFFactor_implies_tutte_classical hFF hST
  · intro hTutte
    have hle : ∀ u : V, f u ≤ (G.neighborSet u).ncard := fun u ↦ by
      have hu := hTutte ∅ {u} (Finset.disjoint_empty_left {u})
      simp only [Finset.coe_empty, Set.inter_empty, Set.ncard_empty, add_zero,
        Finset.sum_singleton, Finset.sum_empty, zero_add] at hu
      omega
    rw [hasFFactor_iff_satisfiesTutteC1, satisfiesTutteC1_iff]
    refine ⟨hle, fun S T hST ↦ ?_⟩
    let T' : Finset V :=
      T ∪ Finset.univ.filter fun y ↦ y ∉ S ∧ y ∉ T ∧ f y = (G.neighborSet y).ncard
    have hST' : Disjoint S T' := Finset.disjoint_union_right.mpr
      ⟨hST, Finset.disjoint_left.mpr fun _ hxS hy ↦ (Finset.mem_filter.mp hy).2.1 hxS⟩
    have hX_eq : tutteBlowupSet G f S T' = tutteBlowupSet G f S T := by
      ext (⟨u, w⟩ | ⟨u, j⟩)
      · simp
      · simp only [inr_mem_tutteBlowupSet_iff, T', Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, or_iff_left_iff_imp]
        rintro ⟨_, _, hfeq⟩; have := j.isLt; omega
    have hstrict : ∀ y, y ∉ S → y ∉ T' → f y < (G.neighborSet y).ncard := fun y hyS hyT' ↦
      lt_of_le_of_ne (hle y) fun h ↦ hyT' (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ y, hyS, fun hT ↦ hyT' (Finset.mem_union_left _ hT), h⟩))
    have hodd_eq := oddCompCount_tutteBlowupSet_eq G f S T' hST' hle hstrict
    have hcard_eq := ncard_tutteBlowupSet G f S T'
    have hT'_ineq := hTutte S T' hST'
    have hS_sum : (∑ u ∈ S, f u) + ∑ u ∈ S, ((G.neighborSet u).ncard - f u) =
        ∑ u ∈ S, (G.neighborSet u).ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.add_sub_of_le (hle u)
    have hT'_sum : (∑ u ∈ T', f u) + ∑ u ∈ T', ((G.neighborSet u).ncard - f u) =
        ∑ u ∈ T', (G.neighborSet u).ncard := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Nat.add_sub_of_le (hle u)
    rw [Finset.sum_add_distrib] at hT'_ineq
    rw [hX_eq] at hodd_eq hcard_eq
    omega

/-- **Theorem C (integer difference form)**:
`HasFFactor G f` holds if and only if for all disjoint `S, T`,
$h(S, T) \le \sum_{u \in S} f(u) + \sum_{u \in T} d_G(u) - \sum_{u \in T} (f(u) + d_S(u))$ in `ℤ`.
-/
theorem hasFFactor_iff_tutte_classical_int [Finite V] (G : SimpleGraph V) (f : V → ℕ) :
    HasFFactor G f ↔
      ∀ S T : Finset V, Disjoint S T →
        (tutteOddCompCount G f S T : ℤ) ≤
          ∑ u ∈ S, (f u : ℤ) + ∑ u ∈ T, ((G.neighborSet u).ncard : ℤ) -
            ∑ u ∈ T, ((f u : ℤ) + ((G.neighborSet u ∩ (S : Set V)).ncard : ℤ)) := by
  rw [hasFFactor_iff_tutte_classical]
  refine forall_congr' fun S ↦ forall_congr' fun T ↦ forall_congr' fun _ ↦ ?_
  have hcast :
      ((tutteOddCompCount G f S T +
          ∑ u ∈ T, (f u + (G.neighborSet u ∩ (S : Set V)).ncard) : ℕ) : ℤ) ≤
        ((∑ u ∈ S, f u + ∑ u ∈ T, (G.neighborSet u).ncard : ℕ) : ℤ) ↔
      tutteOddCompCount G f S T +
          ∑ u ∈ T, (f u + (G.neighborSet u ∩ (S : Set V)).ncard) ≤
        ∑ u ∈ S, f u + ∑ u ∈ T, (G.neighborSet u).ncard := Int.ofNat_le
  rw [← hcast]
  push_cast
  omega

end ClassicalTutte

end Papers.arxiv_2311_09042
