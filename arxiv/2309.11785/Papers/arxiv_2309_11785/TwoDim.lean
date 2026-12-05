module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoshi Kamei, "Cheeger type inequalities
   for high dimensional simplicial complexes", arXiv:2309.11785,
   https://arxiv.org/abs/2309.11785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11785.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2309_11785.GraphCheeger

/-!
# Two-Dimensional Simplicial Complex Cheeger Inequality

Formalization of Section 3 and Theorem 1.2 of Satoshi Kamei, *Cheeger type inequalities for high
dimensional simplicial complexes* (`arXiv:2309.11785`), proving:

* `lemma_3_1` (**Lemma 3.1**): Any nonempty proper vertex subset `A` minimizing the `2`-dimensional
  simplicial cut ratio induces a connected subgraph of the `1`-skeleton of `X`.
* `lemma_3_2` (**Lemma 3.2**): Any minimizing vertex subset `A` induces a nonempty proper subset
  `B` of the embedded graph vertices `W` satisfying `|E(B, W \ B)| / 2 ≤ |F(A, V \ A)|`,
  `|A| ≤ |B|`, and `|V \ A| ≤ 2 |W \ B| / δ_min`.
* `theorem_1_2` (**Theorem 1.2**):
  `(|V| * δ_min * (2 * D - λ)) / (4 * |W|) ≤ H(X)`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_11785

open SimpleGraph

/-! ### Auxiliary Connectivity and Algebraic Lemmas -/

/-- Along any walk from a vertex in `A` to a vertex outside `A`, there is a crossing edge. -/
private theorem exists_crossing_edge_of_walk {V : Type*}
    {G : SimpleGraph V} {A : Finset V} {a b : V} (p : G.Walk a b)
    (ha : a ∈ A) (hb : b ∉ A) :
    ∃ u ∈ A, ∃ v ∉ A, G.Adj u v := by
  induction p with
  | nil => exact absurd ha hb
  | cons hadj p' ih =>
    rename_i x y z
    by_cases hy : y ∈ A
    · exact ih hy hb
    · exact ⟨x, ha, y, hy, hadj⟩

/-- In a connected graph, any nonempty proper vertex subset `A` admits a crossing edge. -/
private theorem exists_crossing_edge_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {A : Finset V}
    (hA_pos : 0 < A.card) (hA_lt : A.card < Fintype.card V) :
    ∃ u ∈ A, ∃ v ∉ A, G.Adj u v := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hA_pos
  have hAc_pos : 0 < Aᶜ.card := by
    have := Finset.card_add_card_compl A
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hAc_pos
  have hb' : b ∉ A := Finset.mem_compl.mp hb
  exact exists_crossing_edge_of_walk (hconn a b).some ha hb'

/-- In a connected pure `2`-dimensional simplicial complex, every nonempty proper vertex subset
has at least one crossing `2`-face. -/
private theorem crossingFaces_pos_of_connected_pure {V : Type*} [Fintype V] [DecidableEq V]
    {X : AbstractSimplicialComplex V}
    (hconn : X.oneSkeleton.Connected)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure 2)
    {A : Finset V} (hA_pos : 0 < A.card) (hA_lt : A.card < Fintype.card V) :
    0 < (crossingFaces X 2 A).card := by
  obtain ⟨u, hu, v, hv, hadj⟩ := exists_crossing_edge_of_connected hconn hA_pos hA_lt
  have ⟨_, hmem⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hadj
  obtain ⟨ρ, hρ_mem, hsub, hρ_card⟩ := hpure.exists_coface hmem
  refine Finset.card_pos.mpr ⟨ρ, mem_crossingFaces.mpr ?_⟩
  refine ⟨mem_facesOfDim.mpr ⟨hρ_mem, hρ_card⟩, ?_, ?_⟩
  · exact ⟨u, hsub (by simp), hu⟩
  · exact ⟨v, hsub (by simp), hv⟩

/-- Core algebraic inequality from the proof of Lemma 3.1: when a cut splits into two disjoint
parts `A₁, A₂` with additive crossing count `f₁ + f₂` and `f₁ / (a₁(v - a₁)) ≤ f₂ / (a₂(v - a₂))`,
the combined cut ratio is strictly larger than that of `A₁`. -/
private theorem cutRatio_split_gt {v a₁ a₂ f₁ f₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hsum : a₁ + a₂ < v)
    (hf₁ : 0 < f₁) (hcmp : f₁ / (a₁ * (v - a₁)) ≤ f₂ / (a₂ * (v - a₂))) :
    (v * f₁) / (a₁ * (v - a₁)) <
      (v * (f₁ + f₂)) / ((a₁ + a₂) * (v - (a₁ + a₂))) := by
  have hv : 0 < v := by linarith
  have h1 : 0 < a₁ * (v - a₁) := mul_pos ha₁ (by linarith)
  have h2 : 0 < a₂ * (v - a₂) := mul_pos ha₂ (by linarith)
  have h12 : 0 < (a₁ + a₂) * (v - (a₁ + a₂)) := mul_pos (by linarith) (by linarith)
  have hcross : f₁ * (a₂ * (v - a₂)) ≤ f₂ * (a₁ * (v - a₁)) := by
    have := (div_le_div_iff₀ h1 h2).mp hcmp
    linarith
  rw [div_lt_div_iff₀ h1 h12]
  have hpos : 0 < 2 * v * f₁ * a₁ * a₂ := by positivity
  have hmul : v * (f₁ * (a₂ * (v - a₂))) ≤ v * (f₂ * (a₁ * (v - a₁))) :=
    mul_le_mul_of_nonneg_left hcross hv.le
  have hident :
      v * (f₁ + f₂) * (a₁ * (v - a₁)) - v * f₁ * ((a₁ + a₂) * (v - (a₁ + a₂))) =
        (v * (f₂ * (a₁ * (v - a₁))) - v * (f₁ * (a₂ * (v - a₂)))) +
          2 * v * f₁ * a₁ * a₂ := by
    ring
  linarith

/-! ### Lemma 3.1 -/

/-- **Lemma 3.1**: Let `X` be a finite connected pure `2`-dimensional simplicial complex. If a
nonempty proper vertex subset `A` minimizes the `2`-dimensional simplicial cut ratio (realizes
`H(X)`), then the subgraph of the `1`-skeleton of `X` induced by `A` is connected. -/
theorem lemma_3_1 {V : Type*} [Fintype V] [DecidableEq V]
    {X : AbstractSimplicialComplex V}
    (hconn : X.oneSkeleton.Connected)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure 2)
    {A : Finset V} (hA_pos : 0 < A.card) (hA_lt : A.card < Fintype.card V)
    (hA_min : simplicialCutRatio X 2 A = simplicialCheegerConst X 2) :
    (X.oneSkeleton.induce (A : Set V)).Connected := by
  classical
  let G_A := X.oneSkeleton.induce (A : Set V)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hA_pos
  have hneA : Nonempty (A : Set V) := ⟨⟨a₀, ha₀⟩⟩
  by_contra hnc
  have hex_unreach : ∃ b : (A : Set V), ¬ G_A.Reachable ⟨a₀, ha₀⟩ b := by
    by_contra hall
    push Not at hall
    apply hnc
    refine ⟨fun x y ↦ (hall x).symm.trans (hall y)⟩
  obtain ⟨b, hb_unreach⟩ := hex_unreach
  let A₁ : Finset V := A.filter fun u ↦ ∃ hu : u ∈ A, G_A.Reachable ⟨a₀, ha₀⟩ ⟨u, hu⟩
  let A₂ : Finset V := A \ A₁
  have hA₁_sub : A₁ ⊆ A := Finset.filter_subset _ _
  have hA₂_sub : A₂ ⊆ A := Finset.sdiff_subset
  have ha₀_mem : a₀ ∈ A₁ :=
    Finset.mem_filter.mpr ⟨ha₀, ha₀, SimpleGraph.Reachable.refl _⟩
  have hb_mem : b.1 ∈ A₂ := by
    refine Finset.mem_sdiff.mpr ⟨b.2, ?_⟩
    intro hmem
    obtain ⟨_, _, hreach⟩ := Finset.mem_filter.mp hmem
    exact hb_unreach hreach
  have hA₁_pos : 0 < A₁.card := Finset.card_pos.mpr ⟨a₀, ha₀_mem⟩
  have hA₂_pos : 0 < A₂.card := Finset.card_pos.mpr ⟨b.1, hb_mem⟩
  have hdisjA : Disjoint A₁ A₂ := Finset.disjoint_sdiff
  have hunionA : A₁ ∪ A₂ = A := Finset.union_sdiff_of_subset hA₁_sub
  have hcardA : A₁.card + A₂.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisjA, hunionA]
  have hA₁_lt : A₁.card < Fintype.card V := by omega
  have hA₂_lt : A₂.card < Fintype.card V := by omega
  have hno_edge : ∀ u ∈ A₁, ∀ v ∈ A₂, ¬ X.oneSkeleton.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huA, _, hreach⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvA, hvnot⟩ := Finset.mem_sdiff.mp hv
    have hadj_ind : G_A.Adj ⟨u, huA⟩ ⟨v, hvA⟩ := hadj
    exact hvnot (Finset.mem_filter.mpr ⟨hvA, hvA, hreach.trans hadj_ind.reachable⟩)
  have hno_face : ∀ ρ ∈ facesOfDim X 2, ∀ u ∈ ρ, u ∈ A₁ → ∀ v ∈ ρ, v ∈ A₂ → False := by
    intro ρ hρ u huρ hu₁ v hvρ hv₂
    have huv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisjA hu₁ (heq ▸ hv₂)
    have hρ_mem : ρ ∈ X := (mem_facesOfDim.mp hρ).1
    have hsub : ({u, v} : Finset V) ⊆ ρ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair_mem : ({u, v} : Finset V) ∈ X :=
      (X.isRelLowerSet_faces hρ_mem).2 hsub ⟨u, by simp⟩
    exact hno_edge u hu₁ v hv₂ (AbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨huv, hpair_mem⟩)
  have hcross_eq : crossingFaces X 2 A = crossingFaces X 2 A₁ ∪ crossingFaces X 2 A₂ := by
    ext ρ
    simp only [Finset.mem_union, mem_crossingFaces]
    constructor
    · rintro ⟨hρ, ⟨u, huρ, huA⟩, ⟨v, hvρ, hvA⟩⟩
      have hu_union : u ∈ A₁ ∪ A₂ := hunionA.symm ▸ huA
      rcases Finset.mem_union.mp hu_union with hu₁ | hu₂
      · left
        exact ⟨hρ, ⟨u, huρ, hu₁⟩, ⟨v, hvρ, fun hv₁ ↦ hvA (hA₁_sub hv₁)⟩⟩
      · right
        exact ⟨hρ, ⟨u, huρ, hu₂⟩, ⟨v, hvρ, fun hv₂ ↦ hvA (hA₂_sub hv₂)⟩⟩
    · rintro (⟨hρ, ⟨u, huρ, hu₁⟩, ⟨v, hvρ, hv₁⟩⟩ | ⟨hρ, ⟨u, huρ, hu₂⟩, ⟨v, hvρ, hv₂⟩⟩)
      · refine ⟨hρ, ⟨u, huρ, hA₁_sub hu₁⟩, ⟨v, hvρ, ?_⟩⟩
        intro hvA
        have hv₂ : v ∈ A₂ := Finset.mem_sdiff.mpr ⟨hvA, hv₁⟩
        exact hno_face ρ hρ u huρ hu₁ v hvρ hv₂
      · refine ⟨hρ, ⟨u, huρ, hA₂_sub hu₂⟩, ⟨v, hvρ, ?_⟩⟩
        intro hvA
        have hv₁ : v ∈ A₁ := by
          have := hunionA.symm ▸ hvA
          exact (Finset.mem_union.mp this).resolve_right hv₂
        exact hno_face ρ hρ v hvρ hv₁ u huρ hu₂
  have hcross_disj : Disjoint (crossingFaces X 2 A₁) (crossingFaces X 2 A₂) := by
    refine Finset.disjoint_left.mpr fun ρ hρ₁ hρ₂ ↦ ?_
    obtain ⟨hρ, ⟨u, huρ, hu₁⟩, _⟩ := mem_crossingFaces.mp hρ₁
    obtain ⟨_, ⟨v, hvρ, hv₂⟩, _⟩ := mem_crossingFaces.mp hρ₂
    exact hno_face ρ hρ u huρ hu₁ v hvρ hv₂
  have hf_add :
      ((crossingFaces X 2 A).card : ℝ) =
        ((crossingFaces X 2 A₁).card : ℝ) + ((crossingFaces X 2 A₂).card : ℝ) := by
    rw [hcross_eq, Finset.card_union_of_disjoint hcross_disj]
    push_cast
    rfl
  have hf₁_pos : (0 : ℝ) < ((crossingFaces X 2 A₁).card : ℝ) := by
    exact_mod_cast crossingFaces_pos_of_connected_pure hconn hpure hA₁_pos hA₁_lt
  have hf₂_pos : (0 : ℝ) < ((crossingFaces X 2 A₂).card : ℝ) := by
    exact_mod_cast crossingFaces_pos_of_connected_pure hconn hpure hA₂_pos hA₂_lt
  have hcompl_eq : ∀ S : Finset V, (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) := by
    intro S
    have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    have hsumR : (S.card : ℝ) + (Sᶜ.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hsum
    linarith
  have hA_cardR : (A.card : ℝ) = (A₁.card : ℝ) + (A₂.card : ℝ) := by exact_mod_cast hcardA.symm
  have ha₁_pos : (0 : ℝ) < (A₁.card : ℝ) := by exact_mod_cast hA₁_pos
  have ha₂_pos : (0 : ℝ) < (A₂.card : ℝ) := by exact_mod_cast hA₂_pos
  have hsum_lt : (A₁.card : ℝ) + (A₂.card : ℝ) < (Fintype.card V : ℝ) := by
    rw [← hA_cardR]
    exact_mod_cast hA_lt
  rcases le_total
    (((crossingFaces X 2 A₁).card : ℝ) / ((A₁.card : ℝ) * ((Fintype.card V : ℝ) - (A₁.card : ℝ))))
    (((crossingFaces X 2 A₂).card : ℝ) / ((A₂.card : ℝ) * ((Fintype.card V : ℝ) - (A₂.card : ℝ))))
    with hle | hle
  · have hlt := cutRatio_split_gt ha₁_pos ha₂_pos hsum_lt hf₁_pos hle
    have hratio : simplicialCutRatio X 2 A₁ < simplicialCutRatio X 2 A := by
      rw [simplicialCutRatio_def, simplicialCutRatio_def, hcompl_eq A₁, hcompl_eq A,
        hf_add, hA_cardR]
      exact hlt
    have hmin_le := simplicialCheegerConst_le_simplicialCutRatio X 2 hA₁_pos hA₁_lt
    linarith
  · have hsum_lt' : (A₂.card : ℝ) + (A₁.card : ℝ) < (Fintype.card V : ℝ) := by linarith
    have hlt := cutRatio_split_gt ha₂_pos ha₁_pos hsum_lt' hf₂_pos hle
    have hratio : simplicialCutRatio X 2 A₂ < simplicialCutRatio X 2 A := by
      rw [simplicialCutRatio_def, simplicialCutRatio_def, hcompl_eq A₂, hcompl_eq A,
        hf_add, hA_cardR, add_comm ((crossingFaces X 2 A₁).card : ℝ),
        add_comm (A₁.card : ℝ)]
      exact hlt
    have hmin_le := simplicialCheegerConst_le_simplicialCutRatio X 2 hA₂_pos hA₂_lt
    linarith

/-! ### Auxiliary Helpers for Lemma 3.2 -/

/-- Product of two natural numbers summing to at most `3` is at most `2`. -/
private theorem mul_le_two_of_add_le_three {a b : ℕ} (h : a + b ≤ 3) : a * b ≤ 2 := by
  match a with
  | 0 => simp
  | 1 => omega
  | 2 => omega
  | _ + 3 =>
    have hb : b = 0 := by omega
    subst hb
    simp

/-- For each vertex `v`, `vertexCodimOneDegree X 2 v` equals the number of embedded vertices
`e : EmbeddedVertex X 2` containing `v`. -/
private theorem vertexCodimOneDegree_two_eq_card_embeddedVertex {V : Type*} [Fintype V]
    [DecidableEq V] (X : AbstractSimplicialComplex V) (v : V) :
    vertexCodimOneDegree X 2 v =
      (Finset.univ.filter fun e : EmbeddedVertex X 2 ↦ v ∈ e.1).card := by
  rw [vertexCodimOneDegree_def]
  symm
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
  · intro e₁ _ e₂ _ heq
    exact Subtype.ext heq
  · intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσ_face, hv⟩
    exact ⟨⟨σ, hσ_face⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-! ### Lemma 3.2 -/

/-- **Lemma 3.2**: Let `X` be a finite connected pure `2`-dimensional simplicial complex and let
`A ⊆ V` be a nonempty proper vertex subset realizing `H(X)`. Then there exists a nonempty proper
subset `B` of the embedded graph vertices `W` satisfying
`|E(B, W \ B)| / 2 ≤ |F(A, V \ A)|`, `|A| ≤ |B|`, and `|V \ A| ≤ 2 |W \ B| / δ_min`. -/
theorem lemma_3_2 {V : Type*} [Fintype V] [DecidableEq V]
    {X : AbstractSimplicialComplex V}
    (hconn : X.oneSkeleton.Connected)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure 2)
    {A : Finset V} (hA_pos : 0 < A.card) (hA_lt : A.card < Fintype.card V)
    (hA_min : simplicialCutRatio X 2 A = simplicialCheegerConst X 2)
    [DecidableRel (embeddedGraph X 2).Adj] :
    ∃ B : Finset (EmbeddedVertex X 2),
      0 < B.card ∧ B.card < Fintype.card (EmbeddedVertex X 2) ∧
      (((embeddedGraph X 2).edgeBoundaryFinset B).card : ℝ) / 2 ≤
        ((crossingFaces X 2 A).card : ℝ) ∧
      A.card ≤ B.card ∧
      (Aᶜ.card : ℝ) ≤ (2 * (Bᶜ.card : ℝ)) / (minVertexCodimOneDegree X 2 : ℝ) := by
  classical
  -- Step 1: Pick a crossing edge `e₀ = {u₀, v₀}` with `u₀ ∈ A` and `v₀ ∉ A`.
  obtain ⟨u₀, hu₀, v₀, hv₀, hadj₀⟩ := exists_crossing_edge_of_connected hconn hA_pos hA_lt
  obtain ⟨hne₀, hmem₀⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hadj₀
  have he₀_face : ({u₀, v₀} : Finset V) ∈ facesOfDim X 1 :=
    mem_facesOfDim.mpr ⟨hmem₀, Finset.card_pair hne₀⟩
  let e₀ : EmbeddedVertex X 2 := ⟨{u₀, v₀}, he₀_face⟩
  have he₀_not_sub : ¬ e₀.1 ⊆ A := by
    intro hsub
    exact hv₀ (hsub (by simp [e₀]))
  -- Step 2: Define `B = {e ∈ W | e ⊆ A} ∪ {e₀}`.
  let B : Finset (EmbeddedVertex X 2) := Finset.univ.filter fun e ↦ e.1 ⊆ A ∨ e = e₀
  have hmemB : ∀ e : EmbeddedVertex X 2, e ∈ B ↔ e.1 ⊆ A ∨ e = e₀ := by
    intro e
    simp [B]
  have he₀_memB : e₀ ∈ B := (hmemB e₀).mpr (Or.inr rfl)
  have hB_pos : 0 < B.card := Finset.card_pos.mpr ⟨e₀, he₀_memB⟩
  -- Step 3: Extend `e₀` to a `2`-face `ρ` and extract a second crossing edge `e₁ ∈ Bᶜ`
  -- incident to a vertex `u₁ ∈ A`.
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_sub, hρ₀_card⟩ := hpure.exists_coface hmem₀
  have hsdiff_card : (ρ₀ \ ({u₀, v₀} : Finset V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hρ₀_sub, hρ₀_card, Finset.card_pair hne₀]
  obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < (ρ₀ \ ({u₀, v₀} : Finset V)).card)
  have hw_ρ₀ : w ∈ ρ₀ := (Finset.mem_sdiff.mp hw_mem).1
  have hw_not_e₀ : w ∉ ({u₀, v₀} : Finset V) := (Finset.mem_sdiff.mp hw_mem).2
  have hwu₀ : w ≠ u₀ := fun h ↦ hw_not_e₀ (by simp [h])
  have hwv₀ : w ≠ v₀ := fun h ↦ hw_not_e₀ (by simp [h])
  have hex_e₁ : ∃ (e₁ : EmbeddedVertex X 2) (u₁ : V), e₁ ∈ Bᶜ ∧ u₁ ∈ e₁.1 ∧ u₁ ∈ A := by
    by_cases hwA : w ∈ A
    · have hsub₁ : ({w, v₀} : Finset V) ⊆ ρ₀ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hw_ρ₀
        · exact hρ₀_sub (by simp)
      have hface₁ : ({w, v₀} : Finset V) ∈ facesOfDim X 1 :=
        mem_facesOfDim.mpr
          ⟨(X.isRelLowerSet_faces hρ₀_mem).2 hsub₁ ⟨w, by simp⟩, Finset.card_pair hwv₀⟩
      let e₁ : EmbeddedVertex X 2 := ⟨{w, v₀}, hface₁⟩
      have he₁_notB : e₁ ∉ B := by
        rw [hmemB]
        rintro (hsub | heq)
        · exact hv₀ (hsub (by simp [e₁]))
        · have : w ∈ ({u₀, v₀} : Finset V) := by
            have hval : ({w, v₀} : Finset V) = {u₀, v₀} := congr_arg Subtype.val heq
            rw [← hval]
            simp
          exact hw_not_e₀ this
      exact ⟨e₁, w, Finset.mem_compl.mpr he₁_notB, by simp [e₁], hwA⟩
    · have hsub₁ : ({u₀, w} : Finset V) ⊆ ρ₀ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hρ₀_sub (by simp)
        · exact hw_ρ₀
      have hface₁ : ({u₀, w} : Finset V) ∈ facesOfDim X 1 :=
        mem_facesOfDim.mpr
          ⟨(X.isRelLowerSet_faces hρ₀_mem).2 hsub₁ ⟨u₀, by simp⟩, Finset.card_pair hwu₀.symm⟩
      let e₁ : EmbeddedVertex X 2 := ⟨{u₀, w}, hface₁⟩
      have he₁_notB : e₁ ∉ B := by
        rw [hmemB]
        rintro (hsub | heq)
        · exact hwA (hsub (by simp [e₁]))
        · have : w ∈ ({u₀, v₀} : Finset V) := by
            have hval : ({u₀, w} : Finset V) = {u₀, v₀} := congr_arg Subtype.val heq
            rw [← hval]
            simp
          exact hw_not_e₀ this
      exact ⟨e₁, u₀, Finset.mem_compl.mpr he₁_notB, by simp [e₁], hu₀⟩
  obtain ⟨e₁, u₁, he₁_Bc, hu₁_e₁, hu₁_A⟩ := hex_e₁
  have hB_lt : B.card < Fintype.card (EmbeddedVertex X 2) := by
    have hBc_pos : 0 < Bᶜ.card := Finset.card_pos.mpr ⟨e₁, he₁_Bc⟩
    have hsum := Finset.card_add_card_compl B
    omega
  -- Step 4: Prove `A.card ≤ B.card` via Lemma 3.1 and a spanning tree of `G_A`.
  have hA_le_B : A.card ≤ B.card := by
    let G_A := X.oneSkeleton.induce (A : Set V)
    have hGA_conn : G_A.Connected := lemma_3_1 hconn hpure hA_pos hA_lt hA_min
    have hpack : G_A.HasSpanningTreePacking 1 :=
      (SimpleGraph.hasSpanningTreePacking_one_iff_connected G_A).mpr hGA_conn
    have htree_bound : A.card - 1 ≤ G_A.edgeFinset.card := by
      have h := hpack.mul_pred_card_le_card_edgeFinset
      simpa [Fintype.card_coe] using h
    let toPair : Sym2 (A : Set V) → Finset V :=
      Sym2.lift ⟨fun x y ↦ ({x.1, y.1} : Finset V), fun x y ↦ Finset.pair_comm x.1 y.1⟩
    have hedge_le : G_A.edgeFinset.card ≤ (B.erase e₀).card := by
      refine Finset.card_le_card_of_injOn
        (fun s ↦ if hs : s ∈ G_A.edgeFinset then
          (⟨toPair s, by
            induction s using Sym2.ind with
            | _ x y =>
              have hadj : X.oneSkeleton.Adj x.1 y.1 :=
                (SimpleGraph.mem_edgeFinset.mp hs)
              obtain ⟨hne, hmem⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hadj
              exact mem_facesOfDim.mpr ⟨hmem, Finset.card_pair hne⟩⟩ : EmbeddedVertex X 2)
        else e₀) ?_ ?_
      · intro s hs
        simp only [Finset.mem_coe] at hs ⊢
        simp only [hs, ↓reduceDIte]
        induction s using Sym2.ind with
        | _ x y =>
          have hsub : ({x.1, y.1} : Finset V) ⊆ A := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact x.2
            · exact y.2
          refine Finset.mem_erase.mpr ⟨?_, (hmemB _).mpr (Or.inl hsub)⟩
          intro heq
          have hval : ({x.1, y.1} : Finset V) = e₀.1 := congr_arg Subtype.val heq
          exact he₀_not_sub (hval ▸ hsub)
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_coe] at hs₁ hs₂
        simp only [hs₁, hs₂, ↓reduceDIte] at heq
        have hval : toPair s₁ = toPair s₂ := congr_arg Subtype.val heq
        induction s₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction s₂ using Sym2.ind with
          | _ x₂ y₂ =>
            have hadj₁ : X.oneSkeleton.Adj x₁.1 y₁.1 := SimpleGraph.mem_edgeFinset.mp hs₁
            have hne₁ : x₁.1 ≠ y₁.1 := hadj₁.ne
            have hpair_eq : ({x₁.1, y₁.1} : Finset V) = {x₂.1, y₂.1} := hval
            have hx₁_in : x₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := by rw [← hpair_eq]; simp
            have hy₁_in : y₁.1 ∈ ({x₂.1, y₂.1} : Finset V) := by rw [← hpair_eq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁_in hy₁_in
            rcases hx₁_in with hx | hx
            · rcases hy₁_in with hy | hy
              · exact absurd (hx.trans hy.symm) hne₁
              · rw [Subtype.ext hx, Subtype.ext hy]
            · rcases hy₁_in with hy | hy
              · rw [Subtype.ext hx, Subtype.ext hy, Sym2.eq_swap]
              · exact absurd (hx.trans hy.symm) hne₁
    have herase_card : (B.erase e₀).card = B.card - 1 := Finset.card_erase_of_mem he₀_memB
    omega
  -- Step 5: Prove `|V \ A| ≤ 2 |W \ B| / δ_min` by double-counting incident pairs.
  have hAc_bound :
      (Aᶜ.card : ℝ) ≤ (2 * (Bᶜ.card : ℝ)) / (minVertexCodimOneDegree X 2 : ℝ) := by
    let I₁ : Finset (V × EmbeddedVertex X 2) :=
      (Aᶜ ×ˢ (Finset.univ : Finset (EmbeddedVertex X 2))).filter fun p ↦ p.1 ∈ p.2.1
    let I₂ : Finset (V × EmbeddedVertex X 2) :=
      ((Finset.univ : Finset V) ×ˢ Bᶜ).filter fun p ↦ p.1 ∈ p.2.1
    have hI₁_card : I₁.card = ∑ v ∈ Aᶜ, vertexCodimOneDegree X 2 v := by
      simp only [I₁, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [vertexCodimOneDegree_two_eq_card_embeddedVertex, Finset.card_filter]
    have hI₂_card : I₂.card = 2 * Bᶜ.card := by
      simp only [I₂, Finset.card_filter, Finset.sum_product_right]
      have hinner : ∀ e ∈ Bᶜ,
          (∑ v : V, if v ∈ e.1 then 1 else 0) = 2 := by
        intro e _
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        exact (mem_facesOfDim.mp e.2).2
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
    have hp₀_mem : (v₀, e₀) ∈ I₁ :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hv₀, Finset.mem_univ e₀⟩, by simp [e₀]⟩
    have hp₁_mem : (u₁, e₁) ∈ I₂ :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ u₁, he₁_Bc⟩, hu₁_e₁⟩
    have hI_sub : I₁.erase (v₀, e₀) ⊆ I₂.erase (u₁, e₁) := by
      intro p hp
      obtain ⟨hp_ne, hp_mem⟩ := Finset.mem_erase.mp hp
      obtain ⟨hp_prod, hp_inc⟩ := Finset.mem_filter.mp hp_mem
      have hp1_notA : p.1 ∉ A := Finset.mem_compl.mp (Finset.mem_product.mp hp_prod).1
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ p.1, ?_⟩, hp_inc⟩⟩
      · intro heq
        have : p.1 = u₁ := congr_arg Prod.fst heq
        exact hp1_notA (this ▸ hu₁_A)
      · refine Finset.mem_compl.mpr fun hp2_B ↦ ?_
        rcases (hmemB p.2).mp hp2_B with hsub | heq2
        · exact hp1_notA (hsub hp_inc)
        · have hp1_in : p.1 ∈ ({u₀, v₀} : Finset V) := by
            have hval : p.2.1 = {u₀, v₀} := congr_arg Subtype.val heq2
            exact hval ▸ hp_inc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_in
          have hp1_eq : p.1 = v₀ := hp1_in.resolve_left fun h ↦ hp1_notA (h ▸ hu₀)
          exact hp_ne (Prod.ext hp1_eq heq2)
    have hI₁_le_I₂ : I₁.card ≤ I₂.card := by
      have h1 : (I₁.erase (v₀, e₀)).card ≤ (I₂.erase (u₁, e₁)).card := Finset.card_le_card hI_sub
      rw [Finset.card_erase_of_mem hp₀_mem, Finset.card_erase_of_mem hp₁_mem] at h1
      have hp0_pos : 0 < I₁.card := Finset.card_pos.mpr ⟨(v₀, e₀), hp₀_mem⟩
      have hp1_pos : 0 < I₂.card := Finset.card_pos.mpr ⟨(u₁, e₁), hp₁_mem⟩
      omega
    have hnat_bound : minVertexCodimOneDegree X 2 * Aᶜ.card ≤ 2 * Bᶜ.card := by
      calc minVertexCodimOneDegree X 2 * Aᶜ.card
          = ∑ _v ∈ Aᶜ, minVertexCodimOneDegree X 2 := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Aᶜ, vertexCodimOneDegree X 2 v :=
              Finset.sum_le_sum fun v _ ↦ minVertexCodimOneDegree_le X 2 v
        _ = I₁.card := hI₁_card.symm
        _ ≤ I₂.card := hI₁_le_I₂
        _ = 2 * Bᶜ.card := hI₂_card
    have : Nonempty V := ⟨u₀⟩
    have hδ_pos : (0 : ℝ) < (minVertexCodimOneDegree X 2 : ℝ) := by
      have h2 := le_minVertexCodimOneDegree_of_isPure (X := X) (n := 2) (by omega) hpure
      have hpos : 0 < minVertexCodimOneDegree X 2 := by omega
      exact_mod_cast hpos
    rw [le_div_iff₀ hδ_pos]
    have hreal : (Aᶜ.card : ℝ) * (minVertexCodimOneDegree X 2 : ℝ) ≤ 2 * (Bᶜ.card : ℝ) := by
      have : Aᶜ.card * minVertexCodimOneDegree X 2 ≤ 2 * Bᶜ.card := by
        simpa [mul_comm] using hnat_bound
      exact_mod_cast this
    exact hreal
  -- Step 6: Prove `|E(B, W \ B)| / 2 ≤ |F(A, V \ A)|` by fiber-counting over crossing `2`-faces.
  have hcut_bound :
      (((embeddedGraph X 2).edgeBoundaryFinset B).card : ℝ) / 2 ≤
        ((crossingFaces X 2 A).card : ℝ) := by
    let E_B := (embeddedGraph X 2).edgeBoundaryFinset B
    let cofaceOfEdge : Sym2 (EmbeddedVertex X 2) → Finset V :=
      Sym2.lift ⟨fun σ τ ↦ σ.1 ∪ τ.1, fun σ τ ↦ Finset.union_comm σ.1 τ.1⟩
    have hmaps : ∀ s ∈ E_B, cofaceOfEdge s ∈ crossingFaces X 2 A := by
      intro s hs
      induction s using Sym2.ind with
      | _ σ τ =>
        obtain ⟨hadj, hcross⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp hs
        have hface : σ.1 ∪ τ.1 ∈ facesOfDim X 2 :=
          ((embeddedGraph_adj_iff_union_mem (by omega)).mp hadj).2
        have hhasA : ∀ e : EmbeddedVertex X 2, e ∈ B → ∃ u ∈ e.1, u ∈ A := by
          intro e he
          rcases (hmemB e).mp he with hsub | rfl
          · have hcard : e.1.card = 2 := (mem_facesOfDim.mp e.2).2
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.1.card)
            exact ⟨u, hu, hsub hu⟩
          · exact ⟨u₀, by simp [e₀], hu₀⟩
        have hhasAc : ∀ e : EmbeddedVertex X 2, e ∉ B → ∃ v ∈ e.1, v ∉ A := by
          intro e he
          have hnot_sub : ¬ e.1 ⊆ A := fun hsub ↦ he ((hmemB e).mpr (Or.inl hsub))
          exact Finset.not_subset.mp hnot_sub
        refine mem_crossingFaces.mpr ⟨hface, ?_, ?_⟩
        · rcases hcross with ⟨hσB, _⟩ | ⟨hτB, _⟩
          · obtain ⟨u, hu, huA⟩ := hhasA σ hσB
            exact ⟨u, Finset.mem_union_left _ hu, huA⟩
          · obtain ⟨u, hu, huA⟩ := hhasA τ hτB
            exact ⟨u, Finset.mem_union_right _ hu, huA⟩
        · rcases hcross with ⟨_, hτnotB⟩ | ⟨_, hσnotB⟩
          · obtain ⟨v, hv, hvA⟩ := hhasAc τ hτnotB
            exact ⟨v, Finset.mem_union_right _ hv, hvA⟩
          · obtain ⟨v, hv, hvA⟩ := hhasAc σ hσnotB
            exact ⟨v, Finset.mem_union_left _ hv, hvA⟩
    have hfiber_le : ∀ ρ ∈ crossingFaces X 2 A,
        (E_B.filter fun s ↦ cofaceOfEdge s = ρ).card ≤ 2 := by
      intro ρ hρ
      have hρ_card : ρ.card = 3 := (mem_facesOfDim.mp (mem_crossingFaces.mp hρ).1).2
      let F_ρ : Finset (EmbeddedVertex X 2) := Finset.univ.filter fun e ↦ e.1 ⊆ ρ
      let F_in : Finset (EmbeddedVertex X 2) := F_ρ.filter fun e ↦ e ∈ B
      let F_out : Finset (EmbeddedVertex X 2) := F_ρ.filter fun e ↦ e ∉ B
      have hF_card : F_ρ.card ≤ 3 := by
        have hsub_pow : F_ρ.image Subtype.val ⊆ ρ.powersetCard 2 := by
          intro σ hσ
          rcases Finset.mem_image.mp hσ with ⟨e, he, rfl⟩
          exact Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_filter.mp he).2, (mem_facesOfDim.mp e.2).2⟩
        calc F_ρ.card = (F_ρ.image Subtype.val).card :=
              (Finset.card_image_of_injective F_ρ Subtype.val_injective).symm
          _ ≤ (ρ.powersetCard 2).card := Finset.card_le_card hsub_pow
          _ = ρ.card.choose 2 := Finset.card_powersetCard 2 ρ
          _ = 3 := by rw [hρ_card]; decide
      have hsum_F : F_in.card + F_out.card ≤ 3 := by
        have hdisjF : Disjoint F_in F_out :=
          Finset.disjoint_left.mpr fun e h1 h2 ↦
            (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        have hunionF : F_in ∪ F_out = F_ρ := by
          ext e
          simp only [F_in, F_out, Finset.mem_union, Finset.mem_filter]
          tauto
        have hcardF : F_in.card + F_out.card = F_ρ.card := by
          rw [← Finset.card_union_of_disjoint hdisjF, hunionF]
        omega
      have hsub_img :
          E_B.filter (fun s ↦ cofaceOfEdge s = ρ) ⊆
            (F_in ×ˢ F_out).image (fun p ↦ s(p.1, p.2)) := by
        intro s hs
        obtain ⟨hs_EB, hs_eq⟩ := Finset.mem_filter.mp hs
        induction s using Sym2.ind with
        | _ σ τ =>
          have hunion_eq : σ.1 ∪ τ.1 = ρ := hs_eq
          have hσ_F : σ ∈ F_ρ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hunion_eq ▸ Finset.subset_union_left⟩
          have hτ_F : τ ∈ F_ρ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hunion_eq ▸ Finset.subset_union_right⟩
          obtain ⟨_, hcross⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp hs_EB
          rcases hcross with ⟨hσB, hτnotB⟩ | ⟨hτB, hσnotB⟩
          · exact Finset.mem_image.mpr
              ⟨(σ, τ), Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hσ_F, hσB⟩, Finset.mem_filter.mpr ⟨hτ_F, hτnotB⟩⟩, rfl⟩
          · exact Finset.mem_image.mpr
              ⟨(τ, σ), Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨hτ_F, hτB⟩, Finset.mem_filter.mpr ⟨hσ_F, hσnotB⟩⟩,
                Sym2.eq_swap⟩
      calc (E_B.filter fun s ↦ cofaceOfEdge s = ρ).card
          ≤ ((F_in ×ˢ F_out).image fun p ↦ s(p.1, p.2)).card := Finset.card_le_card hsub_img
        _ ≤ (F_in ×ˢ F_out).card := Finset.card_image_le
        _ = F_in.card * F_out.card := Finset.card_product F_in F_out
        _ ≤ 2 := mul_le_two_of_add_le_three hsum_F
    have hnat_cut : E_B.card ≤ 2 * (crossingFaces X 2 A).card := by
      calc E_B.card
          = ∑ ρ ∈ crossingFaces X 2 A, (E_B.filter fun s ↦ cofaceOfEdge s = ρ).card :=
              Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ _ρ ∈ crossingFaces X 2 A, 2 := Finset.sum_le_sum hfiber_le
        _ = 2 * (crossingFaces X 2 A).card := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hreal_cut : (E_B.card : ℝ) ≤ 2 * ((crossingFaces X 2 A).card : ℝ) := by
      exact_mod_cast hnat_cut
    linarith
  exact ⟨B, hB_pos, hB_lt, hcut_bound, hA_le_B, hAc_bound⟩

/-- **Theorem 1.2**: Let `X` be a finite connected pure `2`-dimensional simplicial complex whose
`1`-faces all have constant degree `D`. Let `V` be its vertex set, `W` the vertex set of its
embedded graph, `δ_min` the minimum number of `1`-faces containing a vertex, and `λ` the second
largest eigenvalue of the adjacency matrix of the embedded graph. Then
`(|V| * δ_min * (2 * D - λ)) / (4 * |W|) ≤ H(X)`. -/
theorem theorem_1_2 {V : Type*} [Fintype V]
    {X : AbstractSimplicialComplex V} {D : ℕ}
    (hconn : X.oneSkeleton.Connected)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure 2)
    (hreg : IsCodimOneRegular X 2 D) :
    ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ) *
        (2 * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X 2))) /
      (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ)) ≤
      simplicialCheegerConst X 2 := by
  classical
  have : Nonempty V := hconn.nonempty
  have hV_ge3 : 3 ≤ Fintype.card V := le_card_of_isPure hpure
  have hV_ge2 : 2 ≤ Fintype.card V := by omega
  have hW_ge3 : 3 ≤ Fintype.card (EmbeddedVertex X 2) :=
    le_card_embeddedVertex_of_isPure (by omega) hpure
  have hW_ge2 : 2 ≤ Fintype.card (EmbeddedVertex X 2) := by omega
  have hW_pos : (0 : ℝ) < (Fintype.card (EmbeddedVertex X 2) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card (EmbeddedVertex X 2))
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hδ_ge2 : 2 ≤ minVertexCodimOneDegree X 2 :=
    le_minVertexCodimOneDegree_of_isPure (by omega) hpure
  have hδ_pos : (0 : ℝ) < (minVertexCodimOneDegree X 2 : ℝ) := by
    exact_mod_cast (by omega : 0 < minVertexCodimOneDegree X 2)
  have hG_reg : (embeddedGraph X 2).IsRegularOfDegree (2 * D) :=
    isRegularOfDegree_embeddedGraph (by omega) hreg
  have hCheeger :
      ((2 * D : ℕ) : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X 2) ≤
        graphCheegerConst (embeddedGraph X 2) :=
    graphCheeger_lower_bound_of_regular hW_ge2 hG_reg
  obtain ⟨A, hA_pos, hA_lt, hA_min⟩ :=
    exists_minimizer_simplicialCheegerConst X 2 hV_ge2
  obtain ⟨B, hB_pos, hB_lt, hcut, hAB, hAcB⟩ :=
    lemma_3_2 hconn hpure hA_pos hA_lt hA_min
  have hA_rpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hAc_rpos : (0 : ℝ) < (Aᶜ.card : ℝ) := by
    have : 0 < Aᶜ.card := by
      have := Finset.card_add_card_compl A
      omega
    exact Nat.cast_pos.mpr this
  have hB_rpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hBc_rpos : (0 : ℝ) < (Bᶜ.card : ℝ) := by
    have : 0 < Bᶜ.card := by
      have := Finset.card_add_card_compl B
      omega
    exact Nat.cast_pos.mpr this
  have hEB_nonneg : (0 : ℝ) ≤ (((embeddedGraph X 2).edgeBoundaryFinset B).card : ℝ) :=
    Nat.cast_nonneg _
  have hAB_r : (A.card : ℝ) ≤ (B.card : ℝ) := Nat.cast_le.mpr hAB
  have hCheegerB :
      graphCheegerConst (embeddedGraph X 2) ≤ graphCutRatio (embeddedGraph X 2) B :=
    graphCheegerConst_le_graphCutRatio (embeddedGraph X 2) hB_pos hB_lt
  have hstep1 :
      ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ) *
          (2 * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X 2))) /
        (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ)) ≤
      ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ)) /
        (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ)) *
        graphCutRatio (embeddedGraph X 2) B := by
    have hcoeff :
        0 ≤ ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ)) /
          (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ)) := by
      positivity
    have h2D :
        2 * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X 2) ≤
          graphCutRatio (embeddedGraph X 2) B := by
      have hcast : ((2 * D : ℕ) : ℝ) = 2 * (D : ℝ) := by push_cast; ring
      linarith
    calc ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ) *
            (2 * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X 2))) /
          (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ))
        = ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ)) /
            (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ)) *
            (2 * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X 2)) := by ring
      _ ≤ ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ)) /
            (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ)) *
            graphCutRatio (embeddedGraph X 2) B :=
          mul_le_mul_of_nonneg_left h2D hcoeff
  have hstep2 :
      ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ)) /
        (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ)) *
        graphCutRatio (embeddedGraph X 2) B ≤
      simplicialCutRatio X 2 A := by
    rw [graphCutRatio_def, simplicialCutRatio_def]
    have hEq :
        ((Fintype.card V : ℝ) * (minVertexCodimOneDegree X 2 : ℝ)) /
          (4 * (Fintype.card (EmbeddedVertex X 2) : ℝ)) *
          (((Fintype.card (EmbeddedVertex X 2) : ℝ) *
            (((embeddedGraph X 2).edgeBoundaryFinset B).card : ℝ)) /
            ((B.card : ℝ) * (Bᶜ.card : ℝ))) =
        ((Fintype.card V : ℝ) *
          ((((embeddedGraph X 2).edgeBoundaryFinset B).card : ℝ) / 2)) /
          ((B.card : ℝ) * (2 * (Bᶜ.card : ℝ) / (minVertexCodimOneDegree X 2 : ℝ))) := by
      field_simp
      ring
    rw [hEq]
    have hden_le :
        (A.card : ℝ) * (Aᶜ.card : ℝ) ≤
          (B.card : ℝ) * (2 * (Bᶜ.card : ℝ) / (minVertexCodimOneDegree X 2 : ℝ)) :=
      mul_le_mul hAB_r hAcB (le_of_lt hAc_rpos) (le_of_lt hB_rpos)
    have hnum_le :
        (Fintype.card V : ℝ) *
            ((((embeddedGraph X 2).edgeBoundaryFinset B).card : ℝ) / 2) ≤
          (Fintype.card V : ℝ) * ((crossingFaces X 2 A).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcut (le_of_lt hV_pos)
    calc ((Fintype.card V : ℝ) *
            ((((embeddedGraph X 2).edgeBoundaryFinset B).card : ℝ) / 2)) /
            ((B.card : ℝ) * (2 * (Bᶜ.card : ℝ) / (minVertexCodimOneDegree X 2 : ℝ)))
        ≤ ((Fintype.card V : ℝ) *
            ((((embeddedGraph X 2).edgeBoundaryFinset B).card : ℝ) / 2)) /
            ((A.card : ℝ) * (Aᶜ.card : ℝ)) := by
          exact div_le_div_of_nonneg_left (by positivity) (mul_pos hA_rpos hAc_rpos) hden_le
      _ ≤ ((Fintype.card V : ℝ) * ((crossingFaces X 2 A).card : ℝ)) /
            ((A.card : ℝ) * (Aᶜ.card : ℝ)) := by
          exact div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hA_rpos hAc_rpos))
  linarith

end Papers.arxiv_2309_11785
