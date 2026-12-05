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
import Papers.arxiv_2309_11785.GraphCheeger

/-!
# High-Dimensional Simplicial Complex Cheeger Inequality

Formalization of Section 4 and Theorem 1.3 of Satoshi Kamei, *Cheeger type inequalities for high
dimensional simplicial complexes* (`arXiv:2309.11785`), proving:

* `claim_4_1` (**Claim 4.1**): Any partition of the vertices of an `n`-simplex (`n ≥ 2`) into two
  nonempty disjoint sets `P` and `Q` produces either `n` or `n + 1` codimension-one faces meeting
  both `P` and `Q`.
* `lemma_4_2` (**Lemma 4.2**): Any nonempty proper vertex subset `A` of a finite connected pure
  `n`-dimensional simplicial complex (`n ≥ 2`) induces a nonempty proper subset `B` of the embedded
  graph vertex set `W` satisfying `|E(B, W \ B)| ≤ k (n + 1 - k) |F(A, V \ A)|` (where
  `k = ⌊(n + 1) / 2⌋`) and `|V \ A| ≤ n |W \ B| / δ_min`.
* `theorem_1_3` (**Theorem 1.3**): For `n > 2`,
  `(2 * δ_min * (n * D - λ)) / (|W| * n * k * (n + 1 - k)) ≤ H(X)`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_11785

open SimpleGraph

/-! ### Auxiliary Connectivity and Combinatorial Lemmas -/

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

/-- For natural numbers `a + b ≤ m`, `a * b ≤ ⌊m / 2⌋ * (m - ⌊m / 2⌋)`. -/
private theorem mul_le_half_mul_of_add_le {m a b : ℕ} (h : a + b ≤ m) :
    a * b ≤ (m / 2) * (m - m / 2) := by
  have hb : b ≤ m - a := by omega
  have h1 : a * b ≤ a * (m - a) := Nat.mul_le_mul_left a hb
  suffices h2 : a * (m - a) ≤ (m / 2) * (m - m / 2) by exact le_trans h1 h2
  set k := m / 2
  set r := m % 2
  have hm : m = 2 * k + r := (Nat.div_add_mod m 2).symm
  have hr : r = 0 ∨ r = 1 := by omega
  have ha_le : a ≤ m := by omega
  have hk_le : k ≤ m := by omega
  zify [ha_le, hk_le]
  have hmZ : (m : ℤ) = 2 * (k : ℤ) + (r : ℤ) := by exact_mod_cast hm
  rw [hmZ]
  rcases hr with hr0 | hr1
  · have hrZ : (r : ℤ) = 0 := by exact_mod_cast hr0
    rw [hrZ]
    nlinarith [sq_nonneg ((a : ℤ) - (k : ℤ))]
  · have hrZ : (r : ℤ) = 1 := by exact_mod_cast hr1
    rw [hrZ]
    rcases le_or_gt (a : ℤ) (k : ℤ) with hle | hgt
    · nlinarith
    · have : (k : ℤ) + 1 ≤ (a : ℤ) := by omega
      nlinarith

/-- For each vertex `v`, `vertexCodimOneDegree X n v` equals the number of embedded vertices
`σ : EmbeddedVertex X n` containing `v`. -/
private theorem vertexCodimOneDegree_eq_card_embeddedVertex {V : Type*} [Fintype V]
    [DecidableEq V] (X : AbstractSimplicialComplex V) (n : ℕ) (v : V) :
    vertexCodimOneDegree X n v =
      (Finset.univ.filter fun σ : EmbeddedVertex X n ↦ v ∈ σ.1).card := by
  rw [vertexCodimOneDegree_def]
  symm
  refine Finset.card_bij (fun σ _ ↦ σ.1) ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr ⟨σ.2, (Finset.mem_filter.mp hσ).2⟩
  · intro σ₁ _ σ₂ _ heq
    exact Subtype.ext heq
  · intro τ hτ
    rcases Finset.mem_filter.mp hτ with ⟨hτ_face, hv⟩
    exact ⟨⟨τ, hτ_face⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩

/-! ### Claim 4.1 -/

/-- **Claim 4.1**: If the vertices of an `n`-simplex (`n ≥ 2`) are partitioned into two nonempty
disjoint sets `P` and `Q`, then the number of `(n - 1)`-faces of the simplex containing vertices of
both `P` and `Q` is either `n` or `n + 1`. -/
theorem claim_4_1 {V : Type*} [DecidableEq V] {n : ℕ} (hn : 2 ≤ n)
    {ρ P Q : Finset V} (hρ : ρ.card = n + 1)
    (hP : P.Nonempty) (hQ : Q.Nonempty) (hdisj : Disjoint P Q) (hunion : P ∪ Q = ρ) :
    ((ρ.powersetCard n).filter fun σ ↦ (σ ∩ P).Nonempty ∧ (σ ∩ Q).Nonempty).card = n ∨
      ((ρ.powersetCard n).filter fun σ ↦ (σ ∩ P).Nonempty ∧ (σ ∩ Q).Nonempty).card = n + 1 := by
  have hP_sub : P ⊆ ρ := hunion ▸ Finset.subset_union_left
  have hQ_sub : Q ⊆ ρ := hunion ▸ Finset.subset_union_right
  have hcardPQ : P.card + Q.card = n + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hρ]
  let S : Finset (Finset V) :=
    (ρ.powersetCard n).filter fun σ ↦ (σ ∩ P).Nonempty ∧ (σ ∩ Q).Nonempty
  let T : Finset V :=
    ρ.filter fun x ↦ (ρ.erase x ∩ P).Nonempty ∧ (ρ.erase x ∩ Q).Nonempty
  have hST : S.card = T.card := by
    symm
    refine Finset.card_bij (fun x _ ↦ ρ.erase x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxρ, hxP, hxQ⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.erase_subset x ρ, ?_⟩,
        hxP, hxQ⟩
      rw [Finset.card_erase_of_mem hxρ, hρ]
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : x₁ ∈ ρ := (Finset.mem_filter.mp hx₁).1
      by_contra hne
      have : x₁ ∈ ρ.erase x₂ := Finset.mem_erase.mpr ⟨hne, h1⟩
      rw [← heq] at this
      exact (Finset.mem_erase.mp this).1 rfl
    · intro σ hσ
      obtain ⟨hσ_pow, hσP, hσQ⟩ := Finset.mem_filter.mp hσ
      obtain ⟨hσ_sub, hσ_card⟩ := Finset.mem_powersetCard.mp hσ_pow
      have hsdiff_card : (ρ \ σ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hσ_sub, hρ, hσ_card]
        omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff_card
      have hx_sdiff : x ∈ ρ \ σ := by rw [hx_eq]; simp
      have hxρ : x ∈ ρ := (Finset.mem_sdiff.mp hx_sdiff).1
      have hxnot : x ∉ σ := (Finset.mem_sdiff.mp hx_sdiff).2
      have herase : ρ.erase x = σ := by
        ext y
        by_cases hyx : y = x
        · subst hyx
          simp [hxnot]
        · simp only [Finset.mem_erase, hyx, ne_eq, not_false_eq_true, true_and]
          constructor
          · intro hyρ
            by_contra hynot
            have : y ∈ ρ \ σ := Finset.mem_sdiff.mpr ⟨hyρ, hynot⟩
            rw [hx_eq, Finset.mem_singleton] at this
            exact hyx this
          · intro hyσ
            exact hσ_sub hyσ
      refine ⟨x, Finset.mem_filter.mpr ⟨hxρ, herase.symm ▸ hσP, herase.symm ▸ hσQ⟩, herase⟩
  have herase_inter : ∀ {R : Finset V}, R ⊆ ρ → ∀ x : V, ρ.erase x ∩ R = R.erase x := by
    intro R hR x
    ext y
    simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨⟨hne, _⟩, hyR⟩ ↦ ⟨hne, hyR⟩, fun ⟨hne, hyR⟩ ↦ ⟨⟨hne, hR hyR⟩, hyR⟩⟩
  have hnonempty_of_two : ∀ {R : Finset V}, R ⊆ ρ → 2 ≤ R.card →
      ∀ x : V, (ρ.erase x ∩ R).Nonempty := by
    intro R hR hcard x
    rw [herase_inter hR x]
    apply Finset.card_pos.mp
    by_cases hxR : x ∈ R
    · rw [Finset.card_erase_of_mem hxR]
      omega
    · rw [Finset.erase_eq_of_notMem hxR]
      omega
  rw [hST]
  by_cases hP1 : P.card = 1
  · left
    have hQ2 : 2 ≤ Q.card := by omega
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hP1
    have hx₀_ρ : x₀ ∈ ρ := hP_sub (by rw [hx₀]; simp)
    have hT_eq : T = ρ.erase x₀ := by
      ext x
      simp only [T, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxρ, hxP, _⟩
        refine ⟨?_, hxρ⟩
        rintro rfl
        rw [herase_inter hP_sub x, hx₀, Finset.erase_singleton] at hxP
        exact Finset.not_nonempty_empty hxP
      · rintro ⟨hne, hxρ⟩
        refine ⟨hxρ, ?_, hnonempty_of_two hQ_sub hQ2 x⟩
        rw [herase_inter hP_sub x, hx₀]
        exact ⟨x₀, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_singleton_self x₀⟩⟩
    rw [hT_eq, Finset.card_erase_of_mem hx₀_ρ, hρ]
    omega
  · by_cases hQ1 : Q.card = 1
    · left
      have hP2 : 2 ≤ P.card := by omega
      obtain ⟨y₀, hy₀⟩ := Finset.card_eq_one.mp hQ1
      have hy₀_ρ : y₀ ∈ ρ := hQ_sub (by rw [hy₀]; simp)
      have hT_eq : T = ρ.erase y₀ := by
        ext x
        simp only [T, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hxρ, _, hxQ⟩
          refine ⟨?_, hxρ⟩
          rintro rfl
          rw [herase_inter hQ_sub x, hy₀, Finset.erase_singleton] at hxQ
          exact Finset.not_nonempty_empty hxQ
        · rintro ⟨hne, hxρ⟩
          refine ⟨hxρ, hnonempty_of_two hP_sub hP2 x, ?_⟩
          rw [herase_inter hQ_sub x, hy₀]
          exact ⟨y₀, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_singleton_self y₀⟩⟩
      rw [hT_eq, Finset.card_erase_of_mem hy₀_ρ, hρ]
      omega
    · right
      have hP_pos : 0 < P.card := Finset.card_pos.mpr hP
      have hQ_pos : 0 < Q.card := Finset.card_pos.mpr hQ
      have hP2 : 2 ≤ P.card := by omega
      have hQ2 : 2 ≤ Q.card := by omega
      have hT_eq : T = ρ := by
        ext x
        simp only [T, Finset.mem_filter]
        exact ⟨fun h ↦ h.1,
          fun hxρ ↦ ⟨hxρ, hnonempty_of_two hP_sub hP2 x, hnonempty_of_two hQ_sub hQ2 x⟩⟩
      rw [hT_eq, hρ]

/-- Consequence of Claim 4.1 for embedded vertices: every crossing `n`-face (`n ≥ 2`) of `X`
contains at least `n` crossing `(n - 1)`-faces. -/
private theorem le_card_crossing_facets_of_mem_crossingFaces {V : Type*} [Fintype V] [DecidableEq V]
    {X : AbstractSimplicialComplex V} {n : ℕ} (hn : 2 ≤ n)
    {A ρ : Finset V} (hρ : ρ ∈ crossingFaces X n A) :
    n ≤ (Finset.univ.filter fun σ : EmbeddedVertex X n ↦
      σ.1 ⊆ ρ ∧ (σ.1 ∩ A).Nonempty ∧ (σ.1 ∩ Aᶜ).Nonempty).card := by
  obtain ⟨hρ_face, ⟨u, huρ, huA⟩, ⟨v, hvρ, hvA⟩⟩ := mem_crossingFaces.mp hρ
  obtain ⟨hρ_mem, hρ_card⟩ := mem_facesOfDim.mp hρ_face
  let P : Finset V := ρ ∩ A
  let Q : Finset V := ρ ∩ Aᶜ
  have hP : P.Nonempty := ⟨u, Finset.mem_inter.mpr ⟨huρ, huA⟩⟩
  have hQ : Q.Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvρ, Finset.mem_compl.mpr hvA⟩⟩
  have hdisj : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun x hxP hxQ ↦ ?_
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp hxQ).2) (Finset.mem_inter.mp hxP).2
  have hunion : P ∪ Q = ρ := by
    ext x
    simp only [P, Q, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hclaim := claim_4_1 hn hρ_card hP hQ hdisj hunion
  have hge : n ≤ ((ρ.powersetCard n).filter fun σ ↦ (σ ∩ P).Nonempty ∧ (σ ∩ Q).Nonempty).card := by
    rcases hclaim with h | h <;> omega
  have hbij :
      ((ρ.powersetCard n).filter fun σ ↦ (σ ∩ P).Nonempty ∧ (σ ∩ Q).Nonempty).card =
        (Finset.univ.filter fun σ : EmbeddedVertex X n ↦
          σ.1 ⊆ ρ ∧ (σ.1 ∩ A).Nonempty ∧ (σ.1 ∩ Aᶜ).Nonempty).card := by
    symm
    refine Finset.card_bij (fun σ _ ↦ σ.1) ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨_, hsub, hσA, hσAc⟩ := Finset.mem_filter.mp hσ
      have hσ_card : σ.1.card = n := by
        have := (mem_facesOfDim.mp σ.2).2
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hσ_card⟩, ?_, ?_⟩
      · obtain ⟨x, hx⟩ := hσA
        obtain ⟨hxσ, hxA⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hxσ, Finset.mem_inter.mpr ⟨hsub hxσ, hxA⟩⟩⟩
      · obtain ⟨x, hx⟩ := hσAc
        obtain ⟨hxσ, hxAc⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hxσ, Finset.mem_inter.mpr ⟨hsub hxσ, hxAc⟩⟩⟩
    · intro σ₁ _ σ₂ _ heq
      exact Subtype.ext heq
    · intro τ hτ
      obtain ⟨hτ_pow, hτP, hτQ⟩ := Finset.mem_filter.mp hτ
      obtain ⟨hτ_sub, hτ_card⟩ := Finset.mem_powersetCard.mp hτ_pow
      have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
      have hτ_face : τ ∈ facesOfDim X (n - 1) :=
        mem_facesOfDim.mpr ⟨(X.isRelLowerSet_faces hρ_mem).2 hτ_sub hτ_ne, by omega⟩
      refine ⟨⟨τ, hτ_face⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_sub, ?_, ?_⟩, rfl⟩
      · obtain ⟨x, hx⟩ := hτP
        obtain ⟨hxτ, hxP⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hxτ, (Finset.mem_inter.mp hxP).2⟩⟩
      · obtain ⟨x, hx⟩ := hτQ
        obtain ⟨hxτ, hxQ⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨hxτ, (Finset.mem_inter.mp hxQ).2⟩⟩
  omega

/-! ### Lemma 4.2 -/

/-- **Lemma 4.2**: Let `X` be a finite connected pure `n`-dimensional simplicial complex (`n ≥ 2`)
and let `A ⊂ V` satisfy `0 < |A| < |V|`. Set `k = (n + 1) / 2`. Then there exists a subset `B` of
the embedded graph vertex set `W` satisfying `1 ≤ |B|` (and `|B| < |W|`),
`|E(B, W \ B)| ≤ k * (n + 1 - k) * |F(A, V \ A)|`, and
`|V \ A| ≤ n * |W \ B| / δ_min`. -/
theorem lemma_4_2 {V : Type*} [Fintype V] [DecidableEq V]
    {X : AbstractSimplicialComplex V} {n : ℕ} (hn : 2 ≤ n)
    (hconn : X.oneSkeleton.Connected)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure n)
    {A : Finset V} (hA_pos : 0 < A.card) (hA_lt : A.card < Fintype.card V)
    [DecidableRel (embeddedGraph X n).Adj] :
    let k := (n + 1) / 2
    ∃ B : Finset (EmbeddedVertex X n),
      1 ≤ B.card ∧ B.card < Fintype.card (EmbeddedVertex X n) ∧
      ((embeddedGraph X n).edgeBoundaryFinset B).card ≤
        k * (n + 1 - k) * (crossingFaces X n A).card ∧
      (Aᶜ.card : ℝ) ≤ ((n : ℝ) * (Bᶜ.card : ℝ)) / (minVertexCodimOneDegree X n : ℝ) := by
  classical
  dsimp only
  -- Step 1: Find a crossing `n`-face `ρ₀` and a crossing `(n - 1)`-face `σ₀ ⊆ ρ₀`.
  obtain ⟨u₀, hu₀, v₀, hv₀, hadj₀⟩ := exists_crossing_edge_of_connected hconn hA_pos hA_lt
  obtain ⟨_, hmem₀⟩ := AbstractSimplicialComplex.oneSkeleton_adj.mp hadj₀
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_sub, hρ₀_card⟩ := hpure.exists_coface hmem₀
  have hρ₀_cross : ρ₀ ∈ crossingFaces X n A := by
    refine mem_crossingFaces.mpr ⟨mem_facesOfDim.mpr ⟨hρ₀_mem, hρ₀_card⟩, ?_, ?_⟩
    · exact ⟨u₀, hρ₀_sub (by simp), hu₀⟩
    · exact ⟨v₀, hρ₀_sub (by simp), hv₀⟩
  let crossFacets : Finset (EmbeddedVertex X n) :=
    Finset.univ.filter fun σ : EmbeddedVertex X n ↦
      σ.1 ⊆ ρ₀ ∧ (σ.1 ∩ A).Nonempty ∧ (σ.1 ∩ Aᶜ).Nonempty
  have hcf_ge : n ≤ crossFacets.card :=
    le_card_crossing_facets_of_mem_crossingFaces hn hρ₀_cross
  obtain ⟨σ₀, hσ₀_mem⟩ := Finset.card_pos.mp (by omega : 0 < crossFacets.card)
  have hσ₀_A : (σ₀.1 ∩ A).Nonempty := (Finset.mem_filter.mp hσ₀_mem).2.2.1
  have hσ₀_Ac : (σ₀.1 ∩ Aᶜ).Nonempty := (Finset.mem_filter.mp hσ₀_mem).2.2.2
  -- Step 2: Define `B = {σ ∈ W | σ ⊆ A} ∪ {σ₀}`.
  let B : Finset (EmbeddedVertex X n) := Finset.univ.filter fun σ ↦ σ.1 ⊆ A ∨ σ = σ₀
  have hmemB : ∀ σ : EmbeddedVertex X n, σ ∈ B ↔ σ.1 ⊆ A ∨ σ = σ₀ := by
    intro σ
    simp [B]
  have hσ₀_memB : σ₀ ∈ B := (hmemB σ₀).mpr (Or.inr rfl)
  have hB_one_le : 1 ≤ B.card := Finset.card_pos.mpr ⟨σ₀, hσ₀_memB⟩
  -- Step 3: Extract `≥ n - 1` crossing `(n - 1)`-faces of `ρ₀` lying in `Bᶜ`.
  let C : Finset (EmbeddedVertex X n) := crossFacets.erase σ₀
  have hC_card : n - 1 ≤ C.card := by
    rw [Finset.card_erase_of_mem hσ₀_mem]
    omega
  have hC_sub_Bc : C ⊆ Bᶜ := by
    intro σ hσ
    obtain ⟨hσ_ne, hσ_cf⟩ := Finset.mem_erase.mp hσ
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hσ_cf).2.2.2
    obtain ⟨hvσ, hvAc⟩ := Finset.mem_inter.mp hv
    refine Finset.mem_compl.mpr fun hσB ↦ ?_
    rcases (hmemB σ).mp hσB with hsub | heq
    · exact (Finset.mem_compl.mp hvAc) (hsub hvσ)
    · exact hσ_ne heq
  have hB_lt : B.card < Fintype.card (EmbeddedVertex X n) := by
    have hC_pos : 0 < C.card := by omega
    have hBc_pos : 0 < Bᶜ.card := lt_of_lt_of_le hC_pos (Finset.card_le_card hC_sub_Bc)
    have hsum := Finset.card_add_card_compl B
    omega
  -- Step 4: Bound `|V \ A| ≤ n * |W \ B| / δ_min` by double-counting contained pairs.
  have hAc_bound :
      (Aᶜ.card : ℝ) ≤ ((n : ℝ) * (Bᶜ.card : ℝ)) / (minVertexCodimOneDegree X n : ℝ) := by
    let I₁ : Finset (V × EmbeddedVertex X n) :=
      (Aᶜ ×ˢ (Finset.univ : Finset (EmbeddedVertex X n))).filter fun p ↦ p.1 ∈ p.2.1
    let I₂ : Finset (V × EmbeddedVertex X n) :=
      ((Finset.univ : Finset V) ×ˢ Bᶜ).filter fun p ↦ p.1 ∈ p.2.1
    have hI₁_card : I₁.card = ∑ v ∈ Aᶜ, vertexCodimOneDegree X n v := by
      simp only [I₁, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [vertexCodimOneDegree_eq_card_embeddedVertex, Finset.card_filter]
    have hI₂_card : I₂.card = n * Bᶜ.card := by
      simp only [I₂, Finset.card_filter, Finset.sum_product_right]
      have hinner : ∀ σ ∈ Bᶜ, (∑ v : V, if v ∈ σ.1 then 1 else 0) = n := by
        intro σ _
        rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have := (mem_facesOfDim.mp σ.2).2
        omega
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
    let I₁_out : Finset (V × EmbeddedVertex X n) := I₁.filter fun p ↦ p.2 ∈ Bᶜ
    let I₁_in : Finset (V × EmbeddedVertex X n) := I₁.filter fun p ↦ p.2 ∈ B
    let I₂_out : Finset (V × EmbeddedVertex X n) := I₂.filter fun p ↦ p.1 ∈ Aᶜ
    let I₂_in : Finset (V × EmbeddedVertex X n) := I₂.filter fun p ↦ p.1 ∈ A
    have hI₁_split : I₁.card = I₁_out.card + I₁_in.card := by
      have hdisj : Disjoint I₁_out I₁_in :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦
          (Finset.mem_compl.mp (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
      have hunion : I₁_out ∪ I₁_in = I₁ := by
        ext p
        simp only [I₁_out, I₁_in, Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hI₂_split : I₂.card = I₂_out.card + I₂_in.card := by
      have hdisj : Disjoint I₂_out I₂_in :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦
          (Finset.mem_compl.mp (Finset.mem_filter.mp h1).2) (Finset.mem_filter.mp h2).2
      have hunion : I₂_out ∪ I₂_in = I₂ := by
        ext p
        simp only [I₂_out, I₂_in, Finset.mem_union, Finset.mem_filter, Finset.mem_compl]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hout_eq : I₁_out = I₂_out := by
      ext p
      simp only [I₁_out, I₂_out, I₁, I₂, Finset.mem_filter, Finset.mem_product, Finset.mem_univ]
      tauto
    have hI₁_in_le : I₁_in.card ≤ n - 1 := by
      obtain ⟨u_σ₀, hu_σ₀⟩ := hσ₀_A
      obtain ⟨hu_in_σ₀, hu_in_A⟩ := Finset.mem_inter.mp hu_σ₀
      have hsub : I₁_in ⊆ (σ₀.1.erase u_σ₀) ×ˢ ({σ₀} : Finset (EmbeddedVertex X n)) := by
        intro p hp
        obtain ⟨hp_I₁, hp2_B⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp_prod, hp_inc⟩ := Finset.mem_filter.mp hp_I₁
        have hp1_notA : p.1 ∉ A := Finset.mem_compl.mp (Finset.mem_product.mp hp_prod).1
        have hp2_eq : p.2 = σ₀ := by
          rcases (hmemB p.2).mp hp2_B with hsub | heq
          · exact absurd (hsub hp_inc) hp1_notA
          · exact heq
        refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, hp2_eq ▸ hp_inc⟩,
          Finset.mem_singleton.mpr hp2_eq⟩
        intro heq
        exact hp1_notA (heq ▸ hu_in_A)
      have hσ₀_card : σ₀.1.card = n := by
        have := (mem_facesOfDim.mp σ₀.2).2
        omega
      calc I₁_in.card
          ≤ ((σ₀.1.erase u_σ₀) ×ˢ ({σ₀} : Finset (EmbeddedVertex X n))).card :=
              Finset.card_le_card hsub
        _ = (σ₀.1.erase u_σ₀).card := by rw [Finset.card_product, Finset.card_singleton, mul_one]
        _ = n - 1 := by rw [Finset.card_erase_of_mem hu_in_σ₀, hσ₀_card]
    have hI₂_in_ge : n - 1 ≤ I₂_in.card := by
      have hex_u : ∀ σ ∈ C, ∃ u ∈ A, u ∈ σ.1 := by
        intro σ hσ
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hσ).2).2.2.1
        obtain ⟨huσ, huA⟩ := Finset.mem_inter.mp hu
        exact ⟨u, huA, huσ⟩
      let f : EmbeddedVertex X n → V × EmbeddedVertex X n := fun σ ↦
        if hσ : σ ∈ C then ((hex_u σ hσ).choose, σ) else (u₀, σ)
      have hC_le : C.card ≤ I₂_in.card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro σ hσ
          simp only [Finset.mem_coe] at hσ ⊢
          simp only [f, hσ, ↓reduceDIte]
          have hspec := (hex_u σ hσ).choose_spec
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hC_sub_Bc hσ⟩, hspec.2⟩, hspec.1⟩
        · intro σ₁ hσ₁ σ₂ hσ₂ heq
          simp only [Finset.mem_coe] at hσ₁ hσ₂
          simp only [f, hσ₁, hσ₂, ↓reduceDIte] at heq
          exact congr_arg Prod.snd heq
      omega
    have hI₁_le_I₂ : I₁.card ≤ I₂.card := by
      rw [hI₁_split, hI₂_split, hout_eq]
      omega
    have hnat_bound : minVertexCodimOneDegree X n * Aᶜ.card ≤ n * Bᶜ.card := by
      calc minVertexCodimOneDegree X n * Aᶜ.card
          = ∑ _v ∈ Aᶜ, minVertexCodimOneDegree X n := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Aᶜ, vertexCodimOneDegree X n v :=
              Finset.sum_le_sum fun v _ ↦ minVertexCodimOneDegree_le X n v
        _ = I₁.card := hI₁_card.symm
        _ ≤ I₂.card := hI₁_le_I₂
        _ = n * Bᶜ.card := hI₂_card
    have : Nonempty V := ⟨u₀⟩
    have hδ_pos : (0 : ℝ) < (minVertexCodimOneDegree X n : ℝ) := by
      have hn_le := le_minVertexCodimOneDegree_of_isPure (X := X) (n := n) (by omega) hpure
      have hpos : 0 < minVertexCodimOneDegree X n := by omega
      exact_mod_cast hpos
    rw [le_div_iff₀ hδ_pos]
    have hnat_comm : Aᶜ.card * minVertexCodimOneDegree X n ≤ n * Bᶜ.card := by
      simpa [mul_comm] using hnat_bound
    exact_mod_cast hnat_comm
  -- Step 5: Bound `|E(B, W \ B)| ≤ k * (n + 1 - k) * |F(A, V \ A)|` by fiber-counting.
  have hcut_bound :
      ((embeddedGraph X n).edgeBoundaryFinset B).card ≤
        ((n + 1) / 2) * (n + 1 - (n + 1) / 2) * (crossingFaces X n A).card := by
    let E_B := (embeddedGraph X n).edgeBoundaryFinset B
    let cofaceOfEdge : Sym2 (EmbeddedVertex X n) → Finset V :=
      Sym2.lift ⟨fun σ τ ↦ σ.1 ∪ τ.1, fun σ τ ↦ Finset.union_comm σ.1 τ.1⟩
    have hmaps : ∀ s ∈ E_B, cofaceOfEdge s ∈ crossingFaces X n A := by
      intro s hs
      induction s using Sym2.ind with
      | _ σ τ =>
        obtain ⟨hadj, hcross⟩ := SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp hs
        have hface : σ.1 ∪ τ.1 ∈ facesOfDim X n :=
          ((embeddedGraph_adj_iff_union_mem (by omega)).mp hadj).2
        have hhasA : ∀ e : EmbeddedVertex X n, e ∈ B → ∃ u ∈ e.1, u ∈ A := by
          intro e he
          rcases (hmemB e).mp he with hsub | rfl
          · have hcard : e.1.card = n := by
              have := (mem_facesOfDim.mp e.2).2
              omega
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < e.1.card)
            exact ⟨u, hu, hsub hu⟩
          · obtain ⟨u, hu⟩ := hσ₀_A
            obtain ⟨huσ, huA⟩ := Finset.mem_inter.mp hu
            exact ⟨u, huσ, huA⟩
        have hhasAc : ∀ e : EmbeddedVertex X n, e ∉ B → ∃ v ∈ e.1, v ∉ A := by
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
    have hfiber_le : ∀ ρ ∈ crossingFaces X n A,
        (E_B.filter fun s ↦ cofaceOfEdge s = ρ).card ≤
          ((n + 1) / 2) * (n + 1 - (n + 1) / 2) := by
      intro ρ hρ
      have hρ_card : ρ.card = n + 1 := (mem_facesOfDim.mp (mem_crossingFaces.mp hρ).1).2
      let F_ρ : Finset (EmbeddedVertex X n) := Finset.univ.filter fun e ↦ e.1 ⊆ ρ
      let F_in : Finset (EmbeddedVertex X n) := F_ρ.filter fun e ↦ e ∈ B
      let F_out : Finset (EmbeddedVertex X n) := F_ρ.filter fun e ↦ e ∉ B
      have hF_card : F_ρ.card ≤ n + 1 := by
        have hsub_pow : F_ρ.image Subtype.val ⊆ ρ.powersetCard n := by
          intro σ hσ
          rcases Finset.mem_image.mp hσ with ⟨e, he, rfl⟩
          have he_card : e.1.card = n := by
            have := (mem_facesOfDim.mp e.2).2
            omega
          exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2, he_card⟩
        calc F_ρ.card = (F_ρ.image Subtype.val).card :=
              (Finset.card_image_of_injective F_ρ Subtype.val_injective).symm
          _ ≤ (ρ.powersetCard n).card := Finset.card_le_card hsub_pow
          _ = ρ.card.choose n := Finset.card_powersetCard n ρ
          _ = (n + 1).choose n := by rw [hρ_card]
          _ = n + 1 := Nat.choose_succ_self_right n
      have hsum_F : F_in.card + F_out.card ≤ n + 1 := by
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
        _ ≤ ((n + 1) / 2) * (n + 1 - (n + 1) / 2) := mul_le_half_mul_of_add_le hsum_F
    calc E_B.card
        = ∑ ρ ∈ crossingFaces X n A, (E_B.filter fun s ↦ cofaceOfEdge s = ρ).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _ρ ∈ crossingFaces X n A, ((n + 1) / 2) * (n + 1 - (n + 1) / 2) :=
            Finset.sum_le_sum hfiber_le
      _ = ((n + 1) / 2) * (n + 1 - (n + 1) / 2) * (crossingFaces X n A).card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨B, hB_one_le, hB_lt, hcut_bound, hAc_bound⟩

/-- **Theorem 1.3**: Let `X` be a finite connected pure `n`-dimensional simplicial complex with
`n > 2` whose `(n - 1)`-faces all have constant degree `D`. Let `W` be the vertex set of its
embedded graph, `δ_min` the minimum number of `(n - 1)`-faces containing a vertex,
`k = ⌊(n + 1) / 2⌋`, and `λ` the second largest eigenvalue of the adjacency matrix of the embedded
graph. Then
`(2 * δ_min * (n * D - λ)) / (|W| * n * k * (n + 1 - k)) ≤ H(X)`. -/
theorem theorem_1_3 {V : Type*} [Fintype V]
    {X : AbstractSimplicialComplex V} {n D : ℕ} (hn : 2 < n)
    (hconn : X.oneSkeleton.Connected)
    (hpure : X.toPreAbstractSimplicialComplex.IsPure n)
    (hreg : IsCodimOneRegular X n D) :
    let k : ℕ := (n + 1) / 2
    (2 * (minVertexCodimOneDegree X n : ℝ) *
        ((n : ℝ) * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X n))) /
      ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
        ((n + 1 - k : ℕ) : ℝ)) ≤
      simplicialCheegerConst X n := by
  classical
  intro k
  have : Nonempty V := hconn.nonempty
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hV_ge2 : 2 ≤ Fintype.card V := by
    have := le_card_of_isPure hpure
    omega
  have hW_ge2 : 2 ≤ Fintype.card (EmbeddedVertex X n) := by
    have := le_card_embeddedVertex_of_isPure hn1 hpure
    omega
  have hW_pos : (0 : ℝ) < (Fintype.card (EmbeddedVertex X n) : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card (EmbeddedVertex X n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by dsimp [k]; omega
    exact Nat.cast_pos.mpr this
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by dsimp [k]; omega
    exact Nat.cast_pos.mpr this
  have hδ_pos : (0 : ℝ) < (minVertexCodimOneDegree X n : ℝ) := by
    have := le_minVertexCodimOneDegree_of_isPure hn1 hpure
    exact_mod_cast (by omega : 0 < minVertexCodimOneDegree X n)
  have hG_reg : (embeddedGraph X n).IsRegularOfDegree (n * D) :=
    isRegularOfDegree_embeddedGraph hn1 hreg
  have hCheeger :
      ((n * D : ℕ) : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X n) ≤
        graphCheegerConst (embeddedGraph X n) :=
    graphCheeger_lower_bound_of_regular hW_ge2 hG_reg
  obtain ⟨A₀, hA₀_pos, hA₀_lt, hA₀_min⟩ :=
    exists_minimizer_simplicialCheegerConst X n hV_ge2
  let A : Finset V := if A₀.card ≤ A₀ᶜ.card then A₀ else A₀ᶜ
  have hA_card_sum : A₀.card + A₀ᶜ.card = Fintype.card V := Finset.card_add_card_compl A₀
  have hA_pos : 0 < A.card := by
    dsimp [A]
    split_ifs <;> omega
  have hA_lt : A.card < Fintype.card V := by
    dsimp [A]
    split_ifs <;> omega
  have hA_le_Ac : A.card ≤ Aᶜ.card := by
    dsimp [A]
    split_ifs with hle
    · exact hle
    · rw [compl_compl]; omega
  have hA_min : simplicialCutRatio X n A = simplicialCheegerConst X n := by
    dsimp [A]
    split_ifs
    · exact hA₀_min
    · rw [simplicialCutRatio_compl, hA₀_min]
  have h2A_le_V : 2 * (A.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    have hsum : A.card + Aᶜ.card = Fintype.card V := Finset.card_add_card_compl A
    exact_mod_cast (by omega : 2 * A.card ≤ Fintype.card V)
  obtain ⟨B, hB_one, hB_lt, hcut_nat, hAc_bound⟩ :=
    lemma_4_2 hn2 hconn hpure hA_pos hA_lt
  have hB_pos : 0 < B.card := by omega
  have hB_rpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos
  have hB_ge1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_one
  have hBc_rpos : (0 : ℝ) < (Bᶜ.card : ℝ) := by
    have : 0 < Bᶜ.card := by
      have := Finset.card_add_card_compl B
      omega
    exact Nat.cast_pos.mpr this
  have hA_rpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
  have hAc_rpos : (0 : ℝ) < (Aᶜ.card : ℝ) := by
    have : 0 < Aᶜ.card := by
      have := Finset.card_add_card_compl A
      omega
    exact Nat.cast_pos.mpr this
  have hCheegerB :
      graphCheegerConst (embeddedGraph X n) ≤ graphCutRatio (embeddedGraph X n) B :=
    graphCheegerConst_le_graphCutRatio (embeddedGraph X n) hB_pos hB_lt
  have hstep1 :
      (2 * (minVertexCodimOneDegree X n : ℝ) *
          ((n : ℝ) * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X n))) /
        ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
          ((n + 1 - k : ℕ) : ℝ)) ≤
      (2 * (minVertexCodimOneDegree X n : ℝ)) /
        ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
          ((n + 1 - k : ℕ) : ℝ)) *
        graphCutRatio (embeddedGraph X n) B := by
    have hcoeff :
        0 ≤ (2 * (minVertexCodimOneDegree X n : ℝ)) /
          ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
            ((n + 1 - k : ℕ) : ℝ)) := by
      positivity
    have hnD :
        (n : ℝ) * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X n) ≤
          graphCutRatio (embeddedGraph X n) B := by
      have hcast : ((n * D : ℕ) : ℝ) = (n : ℝ) * (D : ℝ) := by push_cast; ring
      linarith
    calc (2 * (minVertexCodimOneDegree X n : ℝ) *
            ((n : ℝ) * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X n))) /
          ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
            ((n + 1 - k : ℕ) : ℝ))
        = (2 * (minVertexCodimOneDegree X n : ℝ)) /
            ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
              ((n + 1 - k : ℕ) : ℝ)) *
            ((n : ℝ) * (D : ℝ) - adjSecondLargestEigenvalue (embeddedGraph X n)) := by ring
      _ ≤ (2 * (minVertexCodimOneDegree X n : ℝ)) /
            ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
              ((n + 1 - k : ℕ) : ℝ)) *
            graphCutRatio (embeddedGraph X n) B :=
          mul_le_mul_of_nonneg_left hnD hcoeff
  have hstep2 :
      (2 * (minVertexCodimOneDegree X n : ℝ)) /
        ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
          ((n + 1 - k : ℕ) : ℝ)) *
        graphCutRatio (embeddedGraph X n) B ≤
      (2 * ((crossingFaces X n A).card : ℝ)) / (Aᶜ.card : ℝ) := by
    rw [graphCutRatio_def]
    have hEq :
        (2 * (minVertexCodimOneDegree X n : ℝ)) /
          ((Fintype.card (EmbeddedVertex X n) : ℝ) * (n : ℝ) * (k : ℝ) *
            ((n + 1 - k : ℕ) : ℝ)) *
          (((Fintype.card (EmbeddedVertex X n) : ℝ) *
            (((embeddedGraph X n).edgeBoundaryFinset B).card : ℝ)) /
            ((B.card : ℝ) * (Bᶜ.card : ℝ))) =
        (2 * ((((embeddedGraph X n).edgeBoundaryFinset B).card : ℝ) /
            ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)))) /
          ((B.card : ℝ) * ((n : ℝ) * (Bᶜ.card : ℝ) / (minVertexCodimOneDegree X n : ℝ))) := by
      have hW0 : (Fintype.card (EmbeddedVertex X n) : ℝ) ≠ 0 := hW_pos.ne'
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hk0 : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hnk0 : ((n + 1 - k : ℕ) : ℝ) ≠ 0 := hnk_pos.ne'
      have hδ0 : (minVertexCodimOneDegree X n : ℝ) ≠ 0 := hδ_pos.ne'
      have hB0 : (B.card : ℝ) ≠ 0 := hB_rpos.ne'
      have hBc0 : (Bᶜ.card : ℝ) ≠ 0 := hBc_rpos.ne'
      generalize (minVertexCodimOneDegree X n : ℝ) = rδ at hδ0 ⊢
      generalize (Fintype.card (EmbeddedVertex X n) : ℝ) = rW at hW0 ⊢
      generalize (n : ℝ) = rn at hn0 ⊢
      generalize (k : ℝ) = rk at hk0 ⊢
      generalize ((n + 1 - k : ℕ) : ℝ) = rnk at hnk0 ⊢
      generalize (((embeddedGraph X n).edgeBoundaryFinset B).card : ℝ) = rE
      generalize (B.card : ℝ) = rB at hB0 ⊢
      generalize (Bᶜ.card : ℝ) = rBc at hBc0 ⊢
      field_simp
    rw [hEq]
    have hcut_r :
        ((((embeddedGraph X n).edgeBoundaryFinset B).card : ℝ) /
            ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ))) ≤
          ((crossingFaces X n A).card : ℝ) := by
      rw [div_le_iff₀ (mul_pos hk_pos hnk_pos)]
      have hcast :
          (((embeddedGraph X n).edgeBoundaryFinset B).card : ℝ) ≤
            (k : ℝ) * ((n + 1 - k : ℕ) : ℝ) * ((crossingFaces X n A).card : ℝ) := by
        exact_mod_cast hcut_nat
      linarith
    have hden_le :
        (Aᶜ.card : ℝ) ≤
          (B.card : ℝ) * ((n : ℝ) * (Bᶜ.card : ℝ) / (minVertexCodimOneDegree X n : ℝ)) := by
      calc (Aᶜ.card : ℝ)
          = 1 * (Aᶜ.card : ℝ) := (one_mul _).symm
        _ ≤ (B.card : ℝ) * ((n : ℝ) * (Bᶜ.card : ℝ) / (minVertexCodimOneDegree X n : ℝ)) :=
            mul_le_mul hB_ge1 hAc_bound (le_of_lt hAc_rpos) (le_of_lt hB_rpos)
    have hnum_nn :
        0 ≤ 2 * ((((embeddedGraph X n).edgeBoundaryFinset B).card : ℝ) /
            ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ))) :=
      mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos hk_pos hnk_pos)))
    calc (2 * ((((embeddedGraph X n).edgeBoundaryFinset B).card : ℝ) /
            ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)))) /
          ((B.card : ℝ) * ((n : ℝ) * (Bᶜ.card : ℝ) / (minVertexCodimOneDegree X n : ℝ)))
        ≤ (2 * ((((embeddedGraph X n).edgeBoundaryFinset B).card : ℝ) /
            ((k : ℝ) * ((n + 1 - k : ℕ) : ℝ)))) / (Aᶜ.card : ℝ) :=
          div_le_div_of_nonneg_left hnum_nn hAc_rpos hden_le
      _ ≤ (2 * ((crossingFaces X n A).card : ℝ)) / (Aᶜ.card : ℝ) := by
          exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hAc_rpos)
  have hstep3 :
      (2 * ((crossingFaces X n A).card : ℝ)) / (Aᶜ.card : ℝ) ≤
        simplicialCutRatio X n A := by
    rw [simplicialCutRatio_def]
    have hF_nonneg : (0 : ℝ) ≤ ((crossingFaces X n A).card : ℝ) := Nat.cast_nonneg _
    rw [div_le_div_iff₀ hAc_rpos (mul_pos hA_rpos hAc_rpos)]
    have hmul :
        2 * ((crossingFaces X n A).card : ℝ) * ((A.card : ℝ) * (Aᶜ.card : ℝ)) =
          (2 * (A.card : ℝ)) * (((crossingFaces X n A).card : ℝ) * (Aᶜ.card : ℝ)) := by ring
    have hmul2 :
        (Fintype.card V : ℝ) * ((crossingFaces X n A).card : ℝ) * (Aᶜ.card : ℝ) =
          (Fintype.card V : ℝ) * (((crossingFaces X n A).card : ℝ) * (Aᶜ.card : ℝ)) := by ring
    rw [hmul, hmul2]
    exact mul_le_mul_of_nonneg_right h2A_le_V (mul_nonneg hF_nonneg (le_of_lt hAc_rpos))
  exact le_trans hstep1 (le_trans hstep2 (le_trans hstep3 (le_of_eq hA_min)))

end Papers.arxiv_2309_11785
