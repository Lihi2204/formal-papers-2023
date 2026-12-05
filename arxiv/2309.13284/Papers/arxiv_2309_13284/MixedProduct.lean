module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Dodongeh, A. Moussavi, R. Nikandish,
   "Strong resolving graph of the intersection graph in commutative rings", arXiv:2309.13284 (v1),
   https://arxiv.org/abs/2309.13284. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13284.MixedProductSupport

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Strong Resolving Graph of the Ideal Intersection Graph: Mixed Product Case

This module formalizes Section 3 (Part 2: mixed products of non-field local principal ideal
rings and fields) of Dodongeh, Moussavi, and Nikandish, *"Strong resolving graph of the
intersection graph in commutative rings"* (`arXiv:2309.13284v1`), under standard Lean axioms
(building on the factor-support and general local PIR product infrastructure in
`Papers.arxiv_2309_13284.MixedProductSupport`).

For positive integers $m, n \ge 1$ and a commutative ring
$$R \cong \Bigl(\prod_{i=1}^m S_i\Bigr) \times \Bigl(\prod_{j=1}^n F_j\Bigr),$$
where each $S_i$ is a commutative local Artinian principal ideal ring that is not a field (with
$n_{S,i} := |\mathrm{Id}^*(S_i)| \ge 1$) and each $F_j$ is a field:

1. **Strong resolving graph structure (`dimprod7`, `dimprod8`)**:
   - Distinct vertices with identical zero-support are always adjacent in $G(R)_{SR}$
     (`dimprod7_adj_of_sameSupport`), while distinct vertices with different zero-supports are
     adjacent in $G(R)_{SR}$ if and only if they are non-adjacent in $G(R)$
     (`dimprod7_adj_of_not_sameSupport`).
   - The induced subgraph `mixedNonZeroCompSubgraph e` on proper nonzero ideals having at least one
     zero component is always connected (`dimprod8_connected`).
   - When $\prod_{i=1}^m (n_{S,i} + 1) \ge 3$ (equivalently $m \ge 2$ or $n_{S,0} \ge 2$), the
     zero-free component $A_0$ has cardinality $\prod_{i=1}^m (n_{S,i} + 1) - 1 \ge 2$, so
     $V(G(R)_{SR}) = V(G(R))$ (`dimprod7_vertex_of_two_le`) and
     $G(R)_{SR} \simeq K_{\prod_i (n_{S,i} + 1) - 1} \oplus H$ (`dimprod8_iso_of_two_le`,
     `dimprod8_of_two_le`).
   - In the boundary case $\prod_{i=1}^m (n_{S,i} + 1) = 2$ (namely $m = 1$ and $n_{S,0} = 1$),
     $|A_0| = 1$ and its unique element has no mutually maximally distant partner, so
     $V(G(R)_{SR}) = V(G(R)) \setminus A_0$ (`dimprod7_vertex_of_eq_one`) and
     $G(R)_{SR} \simeq H$ (`dimprod8_iso_of_eq_one`, `dimprod8_of_eq_one`).
2. **Independence number and strong metric dimension (`dimprod9`, `isomorphism4`)**:
   - $\beta(G(R)_{SR}) = 2^{m+n-1}$ when $\prod_i (n_{S,i} + 1) \ge 3$ (`dimprod9_of_two_le`), and
     $\beta(G(R)_{SR}) = 2^{m+n-1} - 1$ when $\prod_i (n_{S,i} + 1) = 2$ (`dimprod9_of_eq_one`).
   - Unconditionally for all $m, n \ge 1$:
     $$\mathrm{sdim}(G(R)) = \Bigl(\prod_{i=1}^m (n_{S,i} + 2)\Bigr) 2^n - 2^{m+n-1} - 2$$
     (`isomorphism4`).

## Main declarations

- `Papers.arxiv_2309_13284.dimprod7_adj_of_sameSupport`,
  `Papers.arxiv_2309_13284.dimprod7_adj_of_not_sameSupport`,
  `Papers.arxiv_2309_13284.dimprod7_vertex_of_two_le`,
  `Papers.arxiv_2309_13284.dimprod7_vertex_of_eq_one`.
- `Papers.arxiv_2309_13284.dimprod8_connected`,
  `Papers.arxiv_2309_13284.dimprod8_iso_of_two_le`,
  `Papers.arxiv_2309_13284.dimprod8_of_two_le`,
  `Papers.arxiv_2309_13284.dimprod8_iso_of_eq_one`,
  `Papers.arxiv_2309_13284.dimprod8_of_eq_one`.
- `Papers.arxiv_2309_13284.dimprod9_of_two_le`,
  `Papers.arxiv_2309_13284.dimprod9_of_eq_one`.
- `Papers.arxiv_2309_13284.isomorphism4`.

## Source correspondence

- `\label{dimprod7}`: `dimprod7_vertex_of_two_le`, `dimprod7_vertex_of_eq_one`,
  `dimprod7_adj_of_sameSupport`, `dimprod7_adj_of_not_sameSupport`.
- `\label{dimprod8}`: `dimprod8_iso_of_two_le`, `dimprod8_of_two_le`,
  `dimprod8_iso_of_eq_one`, `dimprod8_of_eq_one`, `dimprod8_connected`.
- `\label{dimprod9}`: `dimprod9_of_two_le`, `dimprod9_of_eq_one`.
- `\label{isomorphism4}`: `isomorphism4`.

## Formalization Notes

1. In Lemma `\label{dimprod8}`, the order of the complete summand $A_0$ (proper nonzero ideals
   with no zero components) is stated as $\prod_{i=1}^m (n_i + 1) 2^n$, whereas each field
   factor $F_j$ has only $1$ nonzero ideal ($F_j$ itself) and $R$ itself is excluded, so
   $|A_0| = \prod_{i=1}^m (n_i + 1) - 1$.
2. In Lemmas `\label{dimprod7}`, and `\label{dimprod9}`, the assertions
   $V(G(R)_{SR}) = V(G(R))$, $G(R)_{SR} = K_{|A_0|} + H$, and $\beta(G(R)_{SR}) = 2^{m+n-1}$
   require $\prod_{i=1}^m (n_i + 1) \ge 3$ ($m \ge 2$ or $n_1 \ge 2$, so $|A_0| \ge 2$). When
   $m = 1$ and $n_1 = 1$ (e.g., $R = (\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/2\mathbb{Z})$),
   $|A_0| = 1$ and its unique element is adjacent to every other vertex of $G(R)$ while $G(R)$ has
   non-adjacent pairs at distance $2$, so it has no mutually maximally distant partner; hence
   $V(G(R)_{SR}) = V(G(R)) \setminus A_0$, $G(R)_{SR} \simeq H$, and
   $\beta(G(R)_{SR}) = 2^{m+n-1} - 1$.
3. In the proof of Theorem `\label{isomorphism4}`, the intermediate vertex count is written as
   $|V(G(R)_{SR})| = \prod_{i=1}^m (n_i + 1) 2^n - 2$ rather than
   $\prod_{i=1}^m (n_i + 2) 2^n - 2$ (when $|A_0| \ge 2$) or
   $\prod_{i=1}^m (n_i + 2) 2^n - 3$ (when $|A_0| = 1$). Because the unit shifts in
   $|V(G(R)_{SR})|$ and $\beta(G(R)_{SR})$ cancel in Gallai's identity, the stated formula
   $\mathrm{sdim}(G(R)) = \prod_{i=1}^m (n_i + 2) 2^n - 2^{m+n-1} - 2$ in Theorem
   `\label{isomorphism4}` holds unconditionally for all $m, n \ge 1$.
-/

public section

namespace Papers.arxiv_2309_13284

universe u v w

/-! ### 1. Bridge Between Mixed Products and `Fin m ⊕ Fin n` Product Ideals -/

section MixedBridge

private def uliftRingEquiv (A : Type u) [CommRing A] : ULift.{v} A ≃+* A where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private abbrev MixedFactor {m n : ℕ} (S : Fin m → Type u) (F : Fin n → Type v) :
    Fin m ⊕ Fin n → Type (max u v)
  | Sum.inl i => ULift.{v} (S i)
  | Sum.inr j => ULift.{u} (F j)

private instance mixedFactorCommRing {m n : ℕ} (S : Fin m → Type u) (F : Fin n → Type v)
    [∀ i, CommRing (S i)] [∀ j, Field (F j)] (k : Fin m ⊕ Fin n) :
    CommRing (MixedFactor S F k) :=
  match k with
  | Sum.inl _ => ULift.commRing
  | Sum.inr _ => ULift.commRing

private instance mixedFactorNontrivial {m n : ℕ} (S : Fin m → Type u) (F : Fin n → Type v)
    [∀ i, Nontrivial (S i)] [∀ j, Field (F j)] (k : Fin m ⊕ Fin n) :
    Nontrivial (MixedFactor S F k) :=
  match k with
  | Sum.inl i => (Equiv.ulift : ULift.{v} (S i) ≃ S i).nontrivial
  | Sum.inr j => (Equiv.ulift : ULift.{u} (F j) ≃ F j).nontrivial

private instance mixedFactorIsLocalRing {m n : ℕ} (S : Fin m → Type u) (F : Fin n → Type v)
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ j, Field (F j)] (k : Fin m ⊕ Fin n) :
    IsLocalRing (MixedFactor S F k) :=
  match k with
  | Sum.inl i => IsLocalRing.of_surjective'
      ((uliftRingEquiv.{u, v} (S i)).symm : S i →+* _) (uliftRingEquiv.{u, v} (S i)).symm.surjective
  | Sum.inr j => IsLocalRing.of_surjective'
      ((uliftRingEquiv.{v, u} (F j)).symm : F j →+* _) (uliftRingEquiv.{v, u} (F j)).symm.surjective

private instance mixedFactorIsPrincipalIdealRing {m n : ℕ} (S : Fin m → Type u)
    (F : Fin n → Type v) [∀ i, CommRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    [∀ j, Field (F j)] (k : Fin m ⊕ Fin n) :
    IsPrincipalIdealRing (MixedFactor S F k) :=
  match k with
  | Sum.inl i => IsPrincipalIdealRing.of_surjective
      ((uliftRingEquiv.{u, v} (S i)).symm : S i →+* _) (uliftRingEquiv.{u, v} (S i)).symm.surjective
  | Sum.inr j => IsPrincipalIdealRing.of_surjective
      ((uliftRingEquiv.{v, u} (F j)).symm : F j →+* _) (uliftRingEquiv.{v, u} (F j)).symm.surjective

private lemma finite_ideal_field (K : Type*) [Field K] : Finite (Ideal K) := by
  refine Finite.of_surjective (fun b : Bool ↦ if b then (⊤ : Ideal K) else ⊥) fun I ↦ ?_
  rcases Ideal.eq_bot_or_top I with rfl | rfl <;> [exact ⟨false, rfl⟩; exact ⟨true, rfl⟩]

private lemma mixedFactor_finite_ideal {m n : ℕ} (S : Fin m → Type u) (F : Fin n → Type v)
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] [∀ j, Field (F j)] (k : Fin m ⊕ Fin n) :
    Finite (Ideal (MixedFactor S F k)) :=
  match k with
  | Sum.inl i =>
      have := IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing (R := S i)
      Finite.of_equiv _ (uliftRingEquiv.{u, v} (S i)).idealComapOrderIso.toEquiv
  | Sum.inr j =>
      have := finite_ideal_field (F j)
      Finite.of_equiv _ (uliftRingEquiv.{v, u} (F j)).idealComapOrderIso.toEquiv

private def mixedProdRingEquiv {m n : ℕ} (S : Fin m → Type u) (F : Fin n → Type v)
    [∀ i, CommRing (S i)] [∀ j, Field (F j)] :
    (((i : Fin m) → S i) × ((j : Fin n) → F j)) ≃+*
      ((k : Fin m ⊕ Fin n) → MixedFactor S F k) where
  toFun p := Sum.rec (fun i ↦ ULift.up (p.1 i)) (fun j ↦ ULift.up (p.2 j))
  invFun q := (fun i ↦ (q (Sum.inl i)).down, fun j ↦ (q (Sum.inr j)).down)
  left_inv _ := rfl
  right_inv q := by ext k; rcases k with i | j <;> rfl
  map_mul' _ _ := by ext k; rcases k with i | j <;> rfl
  map_add' _ _ := by ext k; rcases k with i | j <;> rfl

private lemma mixed_hcard {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : Fin m → Type u) [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) (F : Fin n → Type v) [∀ j, Field (F j)] :
    3 ≤ Fintype.card (Fin m ⊕ Fin n) ∨
      (2 ≤ Fintype.card (Fin m ⊕ Fin n) ∧
        ∃ k : Fin m ⊕ Fin n, (Ideal.nonTrivialIdeals (MixedFactor S F k)).Nonempty) := by
  refine Or.inr ⟨by simp; omega, Sum.inl ⟨0, hm⟩, ?_⟩
  let m0 := IsLocalRing.maximalIdeal (S ⟨0, hm⟩)
  have hm0 := IsLocalRing.maximalIdeal_mem_nonTrivialIdeals (hnotfield ⟨0, hm⟩)
  let g := Ideal.ringEquivIntersectionGraphCongr (uliftRingEquiv.{u, v} (S ⟨0, hm⟩))
  exact ⟨g.symm ⟨m0, hm0⟩, (g.symm ⟨m0, hm0⟩).2⟩

private def mixedGraphIso {m n : ℕ} {S : Fin m → Type u} [∀ i, CommRing (S i)]
    {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    Ideal.intersectionGraph R ≃g
      Ideal.intersectionGraph ((k : Fin m ⊕ Fin n) → MixedFactor S F k) :=
  Ideal.ringEquivIntersectionGraphCongr (e.trans (mixedProdRingEquiv S F))

private lemma map_ulift_eq_bot_iff {U : Type u} [CommRing U] (J : Ideal U) :
    J.map ((uliftRingEquiv.{u, v} U).symm : U →+* ULift.{v} U) = ⊥ ↔ J = ⊥ :=
  Ideal.map_eq_bot_iff_of_injective (uliftRingEquiv.{u, v} U).symm.injective

private lemma piComp_mixedGraphIso_inl_eq_bot_iff {m n : ℕ} {S : Fin m → Type u}
    [∀ i, CommRing (S i)] {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) (i : Fin m) :
    piComp (mixedGraphIso e I) (Sum.inl i) = ⊥ ↔ mixedLeftComp e I i = ⊥ := by
  have h1 : (mixedGraphIso e I).1 = I.1.map (e.trans (mixedProdRingEquiv S F) :
      R →+* ((k : Fin m ⊕ Fin n) → MixedFactor S F k)) := rfl
  have heq : piComp (mixedGraphIso e I) (Sum.inl i) =
      (mixedLeftComp e I i).map ((uliftRingEquiv.{u, v} (S i)).symm : S i →+* ULift.{v} (S i)) := by
    rw [piComp_def, mixedLeftComp_def, h1, Ideal.piOrderIso_apply, Ideal.piOrderIso_apply,
      Ideal.map_map, Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1
  rw [heq]; exact map_ulift_eq_bot_iff.{u, v} _

private lemma piComp_mixedGraphIso_inr_eq_bot_iff {m n : ℕ} {S : Fin m → Type u}
    [∀ i, CommRing (S i)] {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I : Ideal.nonTrivialIdeals R) (j : Fin n) :
    piComp (mixedGraphIso e I) (Sum.inr j) = ⊥ ↔ mixedRightComp e I j = ⊥ := by
  have h1 : (mixedGraphIso e I).1 = I.1.map (e.trans (mixedProdRingEquiv S F) :
      R →+* ((k : Fin m ⊕ Fin n) → MixedFactor S F k)) := rfl
  have heq : piComp (mixedGraphIso e I) (Sum.inr j) = (mixedRightComp e I j).map
      ((uliftRingEquiv.{v, u} (F j)).symm : F j →+* ULift.{u} (F j)) := by
    rw [piComp_def, mixedRightComp_def, h1, Ideal.piOrderIso_apply, Ideal.piOrderIso_apply,
      Ideal.map_map, Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1
  rw [heq]; exact map_ulift_eq_bot_iff.{v, u} _

private lemma mixedSameSupport_iff_piSameSupport {m n : ℕ} {S : Fin m → Type u}
    [∀ i, CommRing (S i)] {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) (I J : Ideal.nonTrivialIdeals R) :
    mixedSameSupport e I J ↔ piSameSupport (mixedGraphIso e I) (mixedGraphIso e J) := by
  rw [mixedSameSupport_iff, piSameSupport_def, Sum.forall]
  simp_rw [piComp_mixedGraphIso_inl_eq_bot_iff (F := F),
    piComp_mixedGraphIso_inr_eq_bot_iff (S := S)]

private lemma mixedZeroCompCount_pos_iff_piZeroCount_pos {m n : ℕ} {S : Fin m → Type u}
    [∀ i, CommRing (S i)] {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) (I : Ideal.nonTrivialIdeals R) :
    0 < mixedZeroCompCount e I ↔ 0 < piZeroCount (mixedGraphIso e I) := by
  rw [mixedZeroCompCount_pos_iff, piZeroCount_pos_iff, Sum.exists]
  simp_rw [piComp_mixedGraphIso_inl_eq_bot_iff (F := F),
    piComp_mixedGraphIso_inr_eq_bot_iff (S := S)]

private lemma mixedZeroCompCount_eq_zero_iff_piZeroCount_eq_zero {m n : ℕ} {S : Fin m → Type u}
    [∀ i, CommRing (S i)] {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) (I : Ideal.nonTrivialIdeals R) :
    mixedZeroCompCount e I = 0 ↔ piZeroCount (mixedGraphIso e I) = 0 := by
  rw [← Nat.le_zero, ← not_lt, ← Nat.le_zero, ← not_lt,
    mixedZeroCompCount_pos_iff_piZeroCount_pos]

private lemma mixed_not_mmd_of_zero_of_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S : Fin m → Type u} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    {I J : (Ideal.intersectionGraph R).strongResolvingVertex}
    (hI : mixedZeroCompCount e I.1 = 0) (hJ : 0 < mixedZeroCompCount e J.1) :
    ¬ (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj I J := by
  intro hadj
  rw [SimpleGraph.strongResolvingVertexGraph_adj,
    ← (mixedGraphIso e).mutuallyMaximallyDistant_iff] at hadj
  exact pi_not_mutuallyMaximallyDistant_of_zero_of_pos (mixed_hcard hm hn S hnotfield F)
    ((mixedZeroCompCount_eq_zero_iff_piZeroCount_eq_zero e I.1).mp hI)
    ((mixedZeroCompCount_pos_iff_piZeroCount_pos e J.1).mp hJ) hadj

private noncomputable def mixedSubgraphIso {m n : ℕ} {S : Fin m → Type u} [∀ i, CommRing (S i)]
    {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    (mixedNonZeroCompSubgraph e).coe ≃g (piNonZeroCompSubgraph (MixedFactor S F)).coe := by
  let g := (mixedGraphIso e).strongResolvingVertexGraphCongr
  refine
    { toFun := fun u ↦ ⟨g u.1, by
        have hu : 0 < mixedZeroCompCount e u.1.1 := u.2
        change 0 < piZeroCount (g u.1).1
        rw [SimpleGraph.Iso.strongResolvingVertexGraphCongr_apply]
        exact (mixedZeroCompCount_pos_iff_piZeroCount_pos e u.1.1).mp hu⟩
      invFun := fun v ↦ ⟨g.symm v.1, by
        have hv : 0 < piZeroCount v.1.1 := v.2
        change 0 < mixedZeroCompCount e (g.symm v.1).1
        rw [SimpleGraph.Iso.strongResolvingVertexGraphCongr_symm_apply,
          mixedZeroCompCount_pos_iff_piZeroCount_pos, (mixedGraphIso e).apply_symm_apply]
        exact hv⟩
      left_inv := fun u ↦ Subtype.ext (g.left_inv u.1)
      right_inv := fun v ↦ Subtype.ext (g.right_inv v.1)
      map_rel_iff' := fun {u v} ↦ by
        rw [mixedNonZeroCompSubgraph_coe_adj, piNonZeroCompSubgraph_coe_adj]
        exact g.map_rel_iff }

private noncomputable def nonzeroIdealSumUnitEquiv (U : Type*) [Semiring U] [Nontrivial U] :
    {M : Ideal U // M ≠ ⊥} ≃ Ideal.nonTrivialIdeals U ⊕ Unit where
  toFun M := by classical exact if h : M.1 = ⊤ then Sum.inr () else Sum.inl ⟨M.1, M.2, h⟩
  invFun | Sum.inl M => ⟨M.1, M.2.1⟩ | Sum.inr () => ⟨⊤, top_ne_bot⟩
  left_inv M := by classical by_cases h : M.1 = ⊤ <;> simp [h, Subtype.ext_iff]
  right_inv := by
    classical
    rintro (⟨M, hbot, htop⟩ | ⟨⟩)
    · simp [htop]
    · simp

private lemma card_nonzeroIdeal {U : Type*} [Semiring U] [Nontrivial U] [Finite (Ideal U)] :
    Nat.card {M : Ideal U // M ≠ ⊥} = Nat.card (Ideal.nonTrivialIdeals U) + 1 := by
  have : Finite (Ideal.nonTrivialIdeals U) := Subtype.finite
  rw [Nat.card_congr (nonzeroIdealSumUnitEquiv U), Nat.card_sum]; simp

private noncomputable def mixedZeroFreeEquiv {m n : ℕ} {S : Fin m → Type u}
    [∀ i, CommRing (S i)] [∀ i, Nontrivial (S i)]
    {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R] (hm : 1 ≤ m)
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    {I : Ideal.nonTrivialIdeals R // mixedZeroCompCount e I = 0} ≃
      {f : (k : Fin m ⊕ Fin n) → {M : Ideal (MixedFactor S F k) // M ≠ ⊥} //
        f ≠ fun _ ↦ ⟨⊤, top_ne_bot⟩} := by
  let f := mixedGraphIso e
  refine
    { toFun := fun ⟨I, h0⟩ ↦
        have hpi0 : ∀ k, piComp (f I) k ≠ ⊥ :=
          (piZeroCount_eq_zero_iff (f I)).mp
            ((mixedZeroCompCount_eq_zero_iff_piZeroCount_eq_zero e I).mp h0)
        ⟨fun k ↦ ⟨piComp (f I) k, hpi0 k⟩, fun heq ↦ (f I).2.2 (by
          rw [← pi_piComp (f I), Ideal.pi_eq_top_iff]
          funext k; exact congrArg Subtype.val (congrFun heq k))⟩
      invFun := fun ⟨g, hne⟩ ↦
        let Ipi : Ideal ((k : Fin m ⊕ Fin n) → MixedFactor S F k) := Ideal.pi fun k ↦ (g k).1
        have hbot : Ipi ≠ ⊥ := by
          rw [ne_eq, Ideal.pi_eq_bot_iff]; intro h
          exact (g (Sum.inl ⟨0, hm⟩)).2 (congrFun h (Sum.inl ⟨0, hm⟩))
        have htop : Ipi ≠ ⊤ := by
          rw [ne_eq, Ideal.pi_eq_top_iff]; intro h
          exact hne (funext fun k ↦ Subtype.ext (congrFun h k))
        let J : Ideal.nonTrivialIdeals ((k : Fin m ⊕ Fin n) → MixedFactor S F k) :=
          ⟨Ipi, hbot, htop⟩
        have hJ0 : piZeroCount J = 0 := by
          rw [piZeroCount_eq_zero_iff]; intro k
          change Ideal.piOrderIso Ipi k ≠ ⊥
          dsimp only [Ipi]
          rw [← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply]
          exact (g k).2
        ⟨f.symm J, (mixedZeroCompCount_eq_zero_iff_piZeroCount_eq_zero e (f.symm J)).mpr
          (by simpa [f] using hJ0)⟩
      left_inv := fun ⟨I, _⟩ ↦ by
        apply Subtype.ext; apply f.injective; rw [f.apply_symm_apply]
        exact Subtype.ext (pi_piComp (f I))
      right_inv := fun ⟨g, _⟩ ↦ by
        apply Subtype.ext; funext k; apply Subtype.ext
        dsimp only
        rw [(mixedGraphIso e).apply_symm_apply]
        change Ideal.piOrderIso (Ideal.pi fun x ↦ (g x).1) k = (g k).1
        rw [← Ideal.piOrderIso_symm_apply, Ideal.piOrderIso.apply_symm_apply] }

private lemma card_mixedZeroFree {m n : ℕ} (hm : 1 ≤ m)
    {S : Fin m → Type u} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    Nat.card {I : Ideal.nonTrivialIdeals R // mixedZeroCompCount e I = 0} =
      (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1 := by
  let AllNZ := (k : Fin m ⊕ Fin n) → {M : Ideal (MixedFactor S F k) // M ≠ ⊥}
  let topTup : AllNZ := fun _ ↦ ⟨⊤, top_ne_bot⟩
  have hfinAll : Finite AllNZ :=
    have : ∀ k, Finite {M : Ideal (MixedFactor S F k) // M ≠ ⊥} := fun k ↦
      have := mixedFactor_finite_ideal S F k; Subtype.finite
    Pi.finite
  have hsum : Nat.card {f : AllNZ // f ≠ topTup} + 1 = Nat.card AllNZ := by
    have hfinSub : Finite {f : AllNZ // f ≠ topTup} := Subtype.finite
    have heq : Nat.card ({f : AllNZ // f ≠ topTup} ⊕ Unit) = Nat.card AllNZ :=
      Nat.card_congr
        { toFun := Sum.elim Subtype.val (fun _ ↦ topTup)
          invFun := fun f ↦ by
            classical exact if h : f = topTup then Sum.inr () else Sum.inl ⟨f, h⟩
          left_inv := by
            classical
            rintro (⟨f, hf⟩ | ⟨⟩)
            · simp [hf]
            · simp
          right_inv := fun f ↦ by classical by_cases h : f = topTup <;> simp [h] }
    rw [Nat.card_sum] at heq; simpa using heq
  have hcardAll : Nat.card AllNZ =
      ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) := by
    rw [Nat.card_pi]
    have hfac : ∀ k : Fin m ⊕ Fin n,
        Nat.card {M : Ideal (MixedFactor S F k) // M ≠ ⊥} =
          Nat.card (Ideal.nonTrivialIdeals (MixedFactor S F k)) + 1 := fun k ↦
      have := mixedFactor_finite_ideal S F k; card_nonzeroIdeal
    simp_rw [hfac, Fintype.prod_sum_type]
    have hL : (∏ i : Fin m,
        (Nat.card (Ideal.nonTrivialIdeals (MixedFactor S F (Sum.inl i))) + 1)) =
        ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [Nat.card_congr (Ideal.ringEquivIntersectionGraphCongr
          (uliftRingEquiv.{u, v} (S i))).toEquiv]
    have hR : (∏ j : Fin n,
        (Nat.card (Ideal.nonTrivialIdeals (MixedFactor S F (Sum.inr j))) + 1)) = 1 := by
      have hj : ∀ j : Fin n,
          Nat.card (Ideal.nonTrivialIdeals (MixedFactor S F (Sum.inr j))) = 0 := fun j ↦ by
        rw [Nat.card_congr (Ideal.ringEquivIntersectionGraphCongr
          (uliftRingEquiv.{v, u} (F j))).toEquiv]; simp
      simp [hj]
    rw [hL, hR, mul_one]
  rw [Nat.card_congr (mixedZeroFreeEquiv hm e)]
  change Nat.card {f : AllNZ // f ≠ topTup} = _
  rw [hcardAll] at hsum
  omega

private lemma two_le_prod_nS_add_one {m : ℕ} (hm : 1 ≤ m)
    {S : Fin m → Type*} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i)) :
    2 ≤ ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) := by
  have hpow : (∏ _i : Fin m, 2) ≤ ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) :=
    Finset.prod_le_prod fun i _ ↦ by
      have := IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing (R := S i)
      have := IsLocalRing.one_le_card_nonTrivialIdeals_of_not_isField (hnotfield i)
      omega
  rw [Finset.prod_const, Finset.card_fin] at hpow
  have h2m : 2 ≤ 2 ^ m :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

private lemma finite_ideal_mixed {m n : ℕ} {S : Fin m → Type u}
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) : Finite (Ideal R) :=
  have : ∀ k, Finite (Ideal (MixedFactor S F k)) := mixedFactor_finite_ideal S F
  have : Finite (Ideal ((k : Fin m ⊕ Fin n) → MixedFactor S F k)) :=
    Finite.of_equiv _ Ideal.piOrderIso.symm.toEquiv
  Finite.of_equiv (Ideal ((k : Fin m ⊕ Fin n) → MixedFactor S F k))
    (e.trans (mixedProdRingEquiv S F)).idealComapOrderIso.toEquiv

private lemma card_nonTrivialIdeals_mixed {m n : ℕ} (hn : 1 ≤ n)
    {S : Fin m → Type u} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    {F : Fin n → Type v} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    Nat.card (Ideal.nonTrivialIdeals R) =
      (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ n - 2 := by
  have : ∀ k, Finite (Ideal (MixedFactor S F k)) := mixedFactor_finite_ideal S F
  have hprod : (∏ k : Fin m ⊕ Fin n, Nat.card (Ideal (MixedFactor S F k))) =
      (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ n := by
    rw [Fintype.prod_sum_type]
    have hL : (∏ i : Fin m, Nat.card (Ideal (MixedFactor S F (Sum.inl i)))) =
        ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2) :=
      Finset.prod_congr rfl fun i _ ↦ by
        have := IsLocalRing.finite_ideal_of_isArtinianRing_of_isPrincipalIdealRing (R := S i)
        rw [Nat.card_congr (uliftRingEquiv.{u, v} (S i)).idealComapOrderIso.symm.toEquiv]
        exact IsLocalRing.card_ideal_eq_nonTrivial_add_two
    have hR : (∏ j : Fin n, Nat.card (Ideal (MixedFactor S F (Sum.inr j)))) = 2 ^ n := by
      have hj : ∀ j : Fin n, Nat.card (Ideal (MixedFactor S F (Sum.inr j))) = 2 := fun j ↦ by
        have := finite_ideal_field (F j)
        rw [Nat.card_congr (uliftRingEquiv.{v, u} (F j)).idealComapOrderIso.symm.toEquiv,
          Ideal.card_ideal_eq_nonTrivial_add_two_of_nontrivial (F j)]
        simp
      simp [hj]
    rw [hL, hR]
  have hge2 : 2 ≤ ∏ k : Fin m ⊕ Fin n, Nat.card (Ideal (MixedFactor S F k)) := by
    rw [hprod]
    have hS_pos : 1 ≤ ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2) :=
      Finset.one_le_prod fun _ _ ↦ by omega
    have h2n : 2 ≤ 2 ^ n :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    nlinarith
  rw [Nat.card_congr (mixedGraphIso e).toEquiv,
    Ideal.card_nonTrivialIdeals_pi (MixedFactor S F) hge2, hprod]

end MixedBridge

/-! ### 4. Structure of $G(R)_{SR}$ and $\beta(G(R)_{SR})$ (`dimprod7`, `dimprod8`, `dimprod9`) -/

section MainStructure

/-- Distinct vertices of $G(R)_{SR}$ with the same factor support are adjacent in $G(R)_{SR}$. -/
theorem dimprod7_adj_of_sameSupport {m n : ℕ}
    {S : Fin m → Type*} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)]
    {F : Fin n → Type*} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I J : (Ideal.intersectionGraph R).strongResolvingVertex)
    (hIJ : I ≠ J) (hsupp : mixedSameSupport e I.1 J.1) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj I J := by
  let g := (mixedGraphIso e).strongResolvingVertexGraphCongr
  rw [← g.map_rel_iff, SimpleGraph.strongResolvingVertexGraph_adj]
  exact pi_mutuallyMaximallyDistant_of_sameSupport
    (fun h ↦ hIJ (g.injective (Subtype.ext h)))
    ((mixedSameSupport_iff_piSameSupport e I.1 J.1).mp hsupp)

/-- Distinct vertices of $G(R)_{SR}$ with different factor supports are adjacent in $G(R)_{SR}$
if and only if they are non-adjacent in $G(R)$. -/
theorem dimprod7_adj_of_not_sameSupport {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S : Fin m → Type*} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    {F : Fin n → Type*} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (I J : (Ideal.intersectionGraph R).strongResolvingVertex)
    (hsupp : ¬ mixedSameSupport e I.1 J.1) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj I J ↔
      ¬ (Ideal.intersectionGraph R).Adj I.1 J.1 := by
  let f := mixedGraphIso e
  let g := f.strongResolvingVertexGraphCongr
  rw [← g.map_rel_iff, SimpleGraph.strongResolvingVertexGraph_adj,
    SimpleGraph.Iso.strongResolvingVertexGraphCongr_apply,
    SimpleGraph.Iso.strongResolvingVertexGraphCongr_apply,
    pi_mutuallyMaximallyDistant_iff (mixed_hcard hm hn S hnotfield F)]
  have hps : ¬ piSameSupport (f I) (f J) :=
    fun h ↦ hsupp ((mixedSameSupport_iff_piSameSupport e I.1 J.1).mpr h)
  have hne : f I ≠ f J := fun heq ↦ hps (heq ▸ fun _ ↦ Iff.rfl)
  rw [iff_true_intro hne, true_and, iff_false_intro hps, false_or]
  exact not_congr f.map_rel_iff

/-- When $\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) \ge 3$ (equivalently $|A_0| \ge 2$), every
proper nonzero ideal of $R$ is a strong resolving vertex of $G(R)$. -/
theorem dimprod7_vertex_of_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : Fin m → Type*) [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    (F : Fin n → Type*) [∀ j, Field (F j)] (R : Type*) [CommRing R]
    (hR : Nonempty (R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))
    (h3 : 3 ≤ ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) :
    (Ideal.intersectionGraph R).strongResolvingVertex = Set.univ := by
  obtain ⟨e⟩ := hR
  let f := mixedGraphIso e
  have hcardA0 : Nat.card {I : Ideal.nonTrivialIdeals R // mixedZeroCompCount e I = 0} =
      (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1 :=
    card_mixedZeroFree hm e
  have hfinR : Finite (Ideal.nonTrivialIdeals R) :=
    have := finite_ideal_mixed e; Subtype.finite
  ext I
  simp only [Set.mem_univ, iff_true]
  by_cases hpos : 0 < mixedZeroCompCount e I
  · rw [← f.mem_strongResolvingVertex_iff]
    exact pi_mem_strongResolvingVertex_of_pos (mixed_hcard hm hn S hnotfield F)
      ((mixedZeroCompCount_pos_iff_piZeroCount_pos e I).mp hpos)
  · have h0 : mixedZeroCompCount e I = 0 := Nat.eq_zero_of_not_pos hpos
    have h2le : 2 ≤ Nat.card {X : Ideal.nonTrivialIdeals R // mixedZeroCompCount e X = 0} := by
      omega
    have hnontriv : Nontrivial {X : Ideal.nonTrivialIdeals R // mixedZeroCompCount e X = 0} :=
      Finite.one_lt_card_iff_nontrivial.mp h2le
    obtain ⟨⟨J, hJ0⟩, hIJ⟩ := exists_ne (⟨I, h0⟩ : {X // mixedZeroCompCount e X = 0})
    have hIJ' : I ≠ J := by rintro rfl; exact hIJ rfl
    rw [← f.mem_strongResolvingVertex_iff, SimpleGraph.mem_strongResolvingVertex]
    refine ⟨f J, pi_mutuallyMaximallyDistant_of_sameSupport (f.injective.ne hIJ') ?_⟩
    rw [← mixedSameSupport_iff_piSameSupport]
    rw [mixedZeroCompCount_eq_zero_iff] at h0 hJ0
    exact ⟨fun i ↦ by simp [h0.1 i, hJ0.1 i], fun j ↦ by simp [h0.2 j, hJ0.2 j]⟩

/-- When $\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) = 2$ (namely $m = 1$ and
$|\mathrm{Id}^*(S_0)| = 1$), $|A_0| = 1$ and the strong resolving vertices of $G(R)$ are precisely
those proper nonzero ideals having at least one zero factor component. -/
theorem dimprod7_vertex_of_eq_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S : Fin m → Type*} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    {F : Fin n → Type*} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (h2 : ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2) :
    (Ideal.intersectionGraph R).strongResolvingVertex =
      {I | 0 < mixedZeroCompCount e I} := by
  have hcardA0 : Nat.card {I : Ideal.nonTrivialIdeals R // mixedZeroCompCount e I = 0} = 1 := by
    rw [card_mixedZeroFree hm e, h2]
  have hfinR : Finite (Ideal.nonTrivialIdeals R) :=
    have := finite_ideal_mixed e; Subtype.finite
  have hsub : Subsingleton {I : Ideal.nonTrivialIdeals R // mixedZeroCompCount e I = 0} :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  ext I
  change I ∈ (Ideal.intersectionGraph R).strongResolvingVertex ↔ 0 < mixedZeroCompCount e I
  rw [← (mixedGraphIso e).mem_strongResolvingVertex_iff]
  refine ⟨fun hsrv ↦ ?_, fun hpos ↦ ?_⟩
  · by_contra hnot
    have hI0 : mixedZeroCompCount e I = 0 := Nat.eq_zero_of_not_pos hnot
    rw [SimpleGraph.mem_strongResolvingVertex] at hsrv
    obtain ⟨J', hJ'⟩ := hsrv
    obtain ⟨J, rfl⟩ := (mixedGraphIso e).surjective J'
    by_cases hJpos : 0 < mixedZeroCompCount e J
    · exact pi_not_mutuallyMaximallyDistant_of_zero_of_pos (mixed_hcard hm hn S hnotfield F)
        ((mixedZeroCompCount_eq_zero_iff_piZeroCount_eq_zero e I).mp hI0)
        ((mixedZeroCompCount_pos_iff_piZeroCount_pos e J).mp hJpos) hJ'
    · have hJ0 : mixedZeroCompCount e J = 0 := Nat.eq_zero_of_not_pos hJpos
      have heq : (⟨I, hI0⟩ : {X // mixedZeroCompCount e X = 0}) = ⟨J, hJ0⟩ :=
        Subsingleton.elim _ _
      exact hJ'.ne (congrArg (mixedGraphIso e) (Subtype.ext_iff.mp heq))
  · exact pi_mem_strongResolvingVertex_of_pos (mixed_hcard hm hn S hnotfield F)
      ((mixedZeroCompCount_pos_iff_piZeroCount_pos e I).mp hpos)

/-- The induced subgraph `(mixedNonZeroCompSubgraph e).coe` on proper nonzero ideals with at
least one zero component is connected for all $m, n \ge 1$. -/
theorem dimprod8_connected {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S : Fin m → Type*} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    {F : Fin n → Type*} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)) :
    (mixedNonZeroCompSubgraph e).coe.Connected := by
  rw [SimpleGraph.Iso.connected_iff (mixedSubgraphIso e)]
  exact piNonZeroCompSubgraph_connected (MixedFactor S F) (mixed_hcard hm hn S hnotfield F)

/-- When $\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) \ge 3$, $G(R)_{SR}$ is isomorphic to the
disjoint sum of a complete graph on $\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) - 1$ vertices and
`(mixedNonZeroCompSubgraph e).coe`. -/
noncomputable def dimprod8_iso_of_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S : Fin m → Type*} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    {F : Fin n → Type*} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (h3 : 3 ≤ ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
      (⊤ : SimpleGraph
        (Fin (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) - 1))) ⊕g
        (mixedNonZeroCompSubgraph e).coe := by
  classical
  have hfinR : Finite (Ideal.nonTrivialIdeals R) :=
    have := finite_ideal_mixed e; Subtype.finite
  let Left := {I : Ideal.nonTrivialIdeals R // mixedZeroCompCount e I = 0}
  have hfinLeft : Fintype Left := Fintype.ofFinite Left
  have hcardLeft : Fintype.card Left =
      (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) - 1 := by
    rw [Fintype.card_eq_nat_card]; exact card_mixedZeroFree hm e
  have hsrv : ∀ I : Ideal.nonTrivialIdeals R,
      I ∈ (Ideal.intersectionGraph R).strongResolvingVertex := fun I ↦ by
    rw [dimprod7_vertex_of_two_le hm hn S hnotfield F R ⟨e⟩ h3]; exact Set.mem_univ I
  let isoSum : (Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
      (⊤ : SimpleGraph Left) ⊕g (mixedNonZeroCompSubgraph e).coe :=
    { toFun := fun I ↦
        if h : mixedZeroCompCount e I.1 = 0 then Sum.inl ⟨I.1, h⟩
        else Sum.inr ⟨I, Nat.pos_of_ne_zero h⟩
      invFun := Sum.elim (fun I ↦ ⟨I.1, hsrv I.1⟩) Subtype.val
      left_inv := fun I ↦ by by_cases h : mixedZeroCompCount e I.1 = 0 <;> simp [h]
      right_inv := by
        rintro (⟨I, h0⟩ | ⟨I, hpos⟩)
        · simp [h0]
        · simp [Nat.ne_of_gt hpos]
      map_rel_iff' := by
        rintro ⟨I, hI⟩ ⟨J, hJ⟩
        change (⊤ ⊕g (mixedNonZeroCompSubgraph e).coe).Adj
            (if h : mixedZeroCompCount e I = 0 then Sum.inl (⟨I, h⟩ : Left)
              else Sum.inr ⟨⟨I, hI⟩, Nat.pos_of_ne_zero h⟩)
            (if h : mixedZeroCompCount e J = 0 then Sum.inl (⟨J, h⟩ : Left)
              else Sum.inr ⟨⟨J, hJ⟩, Nat.pos_of_ne_zero h⟩) ↔
          (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj ⟨I, hI⟩ ⟨J, hJ⟩
        split_ifs with hI0 hJ0 hJ0
        · simp only [SimpleGraph.sum_adj_inl, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
          refine ⟨fun hne ↦ dimprod7_adj_of_sameSupport e ⟨I, hI⟩ ⟨J, hJ⟩
            (Subtype.coe_ne_coe.mp hne) ?_, fun hadj ↦ Subtype.coe_ne_coe.mpr hadj.ne⟩
          rw [mixedZeroCompCount_eq_zero_iff] at hI0 hJ0
          exact ⟨fun i ↦ by simp [hI0.1 i, hJ0.1 i], fun j ↦ by simp [hI0.2 j, hJ0.2 j]⟩
        · simp only [SimpleGraph.sum_adj, false_iff]
          exact mixed_not_mmd_of_zero_of_pos hm hn hnotfield e (I := ⟨I, hI⟩) (J := ⟨J, hJ⟩)
            hI0 (Nat.pos_of_ne_zero hJ0)
        · simp only [SimpleGraph.sum_adj, false_iff]
          exact fun hadj ↦ mixed_not_mmd_of_zero_of_pos hm hn hnotfield e
            (I := ⟨J, hJ⟩) (J := ⟨I, hI⟩) hJ0 (Nat.pos_of_ne_zero hI0) hadj.symm
        · simp only [SimpleGraph.sum_adj_inr, mixedNonZeroCompSubgraph_coe_adj] }
  let eFin : Left ≃ Fin (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) - 1) :=
    Fintype.equivFinOfCardEq hcardLeft
  let isoTop : (⊤ : SimpleGraph Left) ≃g
      (⊤ : SimpleGraph (Fin (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) - 1))) :=
    { toEquiv := eFin
      map_rel_iff' := fun {a b} ↦ by simp only [SimpleGraph.top_adj, ne_eq, eFin.injective.eq_iff] }
  exact isoSum.trans (SimpleGraph.Iso.sumCongr isoTop SimpleGraph.Iso.refl)

/-- When $\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) = 2$, $G(R)_{SR}$ is isomorphic to
`(mixedNonZeroCompSubgraph e).coe`. -/
noncomputable def dimprod8_iso_of_eq_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {S : Fin m → Type*} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    {F : Fin n → Type*} [∀ j, Field (F j)] {R : Type*} [CommRing R]
    (e : R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))
    (h2 : ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
      (mixedNonZeroCompSubgraph e).coe := by
  have hvert := dimprod7_vertex_of_eq_one hm hn hnotfield e h2
  refine
    { toFun := fun I ↦ ⟨I, by
        have hmem : I.1 ∈ {X | 0 < mixedZeroCompCount e X} := by rw [← hvert]; exact I.2
        exact Set.mem_ofPred_eq.mp hmem⟩
      invFun := Subtype.val
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := by
        rintro ⟨I, hI⟩ ⟨J, hJ⟩
        change (mixedNonZeroCompSubgraph e).coe.Adj ⟨⟨I, hI⟩, _⟩ ⟨⟨J, hJ⟩, _⟩ ↔
          (Ideal.intersectionGraph R).strongResolvingVertexGraph.Adj ⟨I, hI⟩ ⟨J, hJ⟩
        rw [mixedNonZeroCompSubgraph_coe_adj] }

/-- Existence form of `dimprod8_iso_of_two_le` and `dimprod8_connected` under
`Nonempty (R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))` when
$\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) \ge 3$. -/
theorem dimprod8_of_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : Fin m → Type u) [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    (F : Fin n → Type v) [∀ j, Field (F j)] (R : Type w) [CommRing R]
    (hR : Nonempty (R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))
    (h3 : 3 ≤ ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) :
    ∃ (V : Type w) (H : SimpleGraph V),
      Nonempty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g
        (⊤ : SimpleGraph
          (Fin (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) - 1))) ⊕g H) ∧
        H.Connected := by
  obtain ⟨e⟩ := hR
  exact ⟨(mixedNonZeroCompSubgraph e).verts, (mixedNonZeroCompSubgraph e).coe,
    ⟨dimprod8_iso_of_two_le hm hn hnotfield e h3⟩, dimprod8_connected hm hn hnotfield e⟩

/-- Existence form of `dimprod8_iso_of_eq_one` and `dimprod8_connected` under
`Nonempty (R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))` when
$\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) = 2$. -/
theorem dimprod8_of_eq_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : Fin m → Type u) [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    (F : Fin n → Type v) [∀ j, Field (F j)] (R : Type w) [CommRing R]
    (hR : Nonempty (R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))
    (h2 : ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2) :
    ∃ (V : Type w) (H : SimpleGraph V),
      Nonempty ((Ideal.intersectionGraph R).strongResolvingVertexGraph ≃g H) ∧ H.Connected := by
  obtain ⟨e⟩ := hR
  exact ⟨(mixedNonZeroCompSubgraph e).verts, (mixedNonZeroCompSubgraph e).coe,
    ⟨dimprod8_iso_of_eq_one hm hn hnotfield e h2⟩, dimprod8_connected hm hn hnotfield e⟩

/-- When $\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) \ge 3$, the independence number of $G(R)_{SR}$
equals $2^{m+n-1}$. -/
theorem dimprod9_of_two_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : Fin m → Type*) [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    (F : Fin n → Type*) [∀ j, Field (F j)] (R : Type*) [CommRing R]
    (hR : Nonempty (R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))
    (h3 : 3 ≤ ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1)) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 2 ^ (m + n - 1) := by
  obtain ⟨e⟩ := hR
  have hfinR : Finite (Ideal.nonTrivialIdeals R) :=
    have := finite_ideal_mixed e; Subtype.finite
  have hfinSub : Finite (mixedNonZeroCompSubgraph e).verts := Subtype.finite
  have hneTop : Nonempty (Fin (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) - 1)) :=
    Fin.pos_iff_nonempty.mp (by omega)
  have : ∀ k, Finite (Ideal (MixedFactor S F k)) := mixedFactor_finite_ideal S F
  have hindSub : (mixedNonZeroCompSubgraph e).coe.indepNum = 2 ^ (m + n - 1) - 1 := by
    rw [SimpleGraph.indepNum_eq_of_iso (mixedSubgraphIso e),
      piNonZeroCompSubgraph_indepNum (MixedFactor S F) (mixed_hcard hm hn S hnotfield F)]
    simp
  rw [SimpleGraph.indepNum_eq_one_add_of_iso_top_sum (mixedNonZeroCompSubgraph e).coe
    (dimprod8_iso_of_two_le hm hn hnotfield e h3), hindSub]
  have hpow : 1 ≤ 2 ^ (m + n - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- When $\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 1) = 2$, the independence number of $G(R)_{SR}$
equals $2^{m+n-1} - 1$. -/
theorem dimprod9_of_eq_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (S : Fin m → Type*) [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    [∀ i, IsArtinianRing (S i)] [∀ i, IsPrincipalIdealRing (S i)]
    (hnotfield : ∀ i, ¬ IsField (S i))
    (F : Fin n → Type*) [∀ j, Field (F j)] (R : Type*) [CommRing R]
    (hR : Nonempty (R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j)))
    (h2 : ∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2) :
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 2 ^ (m + n - 1) - 1 := by
  obtain ⟨e⟩ := hR
  have : ∀ k, Finite (Ideal (MixedFactor S F k)) := mixedFactor_finite_ideal S F
  rw [SimpleGraph.indepNum_eq_of_iso (dimprod8_iso_of_eq_one hm hn hnotfield e h2),
    SimpleGraph.indepNum_eq_of_iso (mixedSubgraphIso e),
    piNonZeroCompSubgraph_indepNum (MixedFactor S F) (mixed_hcard hm hn S hnotfield F)]
  simp

end MainStructure

/-! ### 5. Strong Metric Dimension of Mixed Products (`isomorphism4`) -/

section MainTheorem

/-- **Main Theorem (Mixed Product Strong Metric Dimension)**: for $m, n \ge 1$ and
$$R \cong \Bigl(\prod_{i=1}^m S_i\Bigr) \times \Bigl(\prod_{j=1}^n F_j\Bigr),$$
where each $S_i$ is a commutative local Artinian principal ideal ring that is not a field and each
$F_j$ is a field, the strong metric dimension of $G(R)$ is
$$\mathrm{sdim}(G(R)) =
  \Bigl(\prod_{i=1}^m (|\mathrm{Id}^*(S_i)| + 2)\Bigr) 2^n - 2^{m+n-1} - 2.$$ -/
theorem isomorphism4 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (S : Fin m → Type*)
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)] [∀ i, IsArtinianRing (S i)]
    [∀ i, IsPrincipalIdealRing (S i)] (hnotfield : ∀ i, ¬ IsField (S i))
    (F : Fin n → Type*) [∀ j, Field (F j)] (R : Type*) [CommRing R]
    (hR : Nonempty (R ≃+* ((i : Fin m) → S i) × ((j : Fin n) → F j))) :
    (Ideal.intersectionGraph R).strongMetricDim =
      (∏ i, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ n - 2 ^ (m + n - 1) - 2 := by
  classical
  obtain ⟨e⟩ := hR
  have hconn : (Ideal.intersectionGraph R).Connected :=
    (mixedGraphIso e).symm.connected_iff.mp
      (Ideal.intersectionGraph_pi_connected_and_edist_le_two (MixedFactor S F)
        (mixed_hcard hm hn S hnotfield F)).1
  have hfinR : Finite (Ideal.nonTrivialIdeals R) :=
    have := finite_ideal_mixed e; Subtype.finite
  have hfinV : Fintype (Ideal.intersectionGraph R).strongResolvingVertex := Fintype.ofFinite _
  rw [hconn.strongMetricDim_eq_vertexCoverNum_toNat]
  have hgallai :=
    (Ideal.intersectionGraph R).strongResolvingVertexGraph.vertexCoverNum_toNat_add_indepNum_eq_card
  have hcardR : Nat.card (Ideal.nonTrivialIdeals R) =
      (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ n - 2 :=
    card_nonTrivialIdeals_mixed hn e
  have hprod_ge2 : 2 ≤ ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) :=
    two_le_prod_nS_add_one hm hnotfield
  rcases lt_or_eq_of_le hprod_ge2 with h3 | h2
  · have h3' : 3 ≤ ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) := h3
    have hvert : (Ideal.intersectionGraph R).strongResolvingVertex = Set.univ :=
      dimprod7_vertex_of_two_le hm hn S hnotfield F R ⟨e⟩ h3'
    have hind : (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum = 2 ^ (m + n - 1) :=
      dimprod9_of_two_le hm hn S hnotfield F R ⟨e⟩ h3'
    have hcardV : Fintype.card (Ideal.intersectionGraph R).strongResolvingVertex =
        (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ n - 2 := by
      rw [Fintype.card_eq_nat_card, hvert, Nat.card_coe_set_eq, Set.ncard_univ, hcardR]
    omega
  · have h2' : ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2 := h2.symm
    have hvert : (Ideal.intersectionGraph R).strongResolvingVertex =
        {I | 0 < mixedZeroCompCount e I} := dimprod7_vertex_of_eq_one hm hn hnotfield e h2'
    have hind : (Ideal.intersectionGraph R).strongResolvingVertexGraph.indepNum =
        2 ^ (m + n - 1) - 1 := dimprod9_of_eq_one hm hn S hnotfield F R ⟨e⟩ h2'
    have hpart : Nat.card {I : Ideal.nonTrivialIdeals R // mixedZeroCompCount e I = 0} +
        Nat.card (Ideal.intersectionGraph R).strongResolvingVertex =
        Nat.card (Ideal.nonTrivialIdeals R) := by
      have heq : Nat.card (Ideal.intersectionGraph R).strongResolvingVertex =
          Nat.card {I : Ideal.nonTrivialIdeals R // ¬ (mixedZeroCompCount e I = 0)} := by
        rw [hvert]
        exact Nat.card_congr
          { toFun := fun ⟨I, hI⟩ ↦ ⟨I, Nat.ne_of_gt hI⟩
            invFun := fun ⟨I, hI⟩ ↦ ⟨I, Nat.pos_of_ne_zero hI⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [heq, ← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl fun I : Ideal.nonTrivialIdeals R ↦
        mixedZeroCompCount e I = 0)
    have hcardA0 : Nat.card {I : Ideal.nonTrivialIdeals R // mixedZeroCompCount e I = 0} = 1 := by
      rw [card_mixedZeroFree hm e, h2']
    have hcardV : Fintype.card (Ideal.intersectionGraph R).strongResolvingVertex =
        (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ n - 2 - 1 := by
      rw [Fintype.card_eq_nat_card]; omega
    have hpow2 : 2 ≤ 2 ^ (m + n - 1) :=
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (m + n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hprod2 : (∏ i : Fin m, 2) ≤
        ∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2) :=
      Finset.prod_le_prod fun _ _ ↦ by omega
    rw [Finset.prod_const, Finset.card_fin] at hprod2
    have hmul : 2 ^ (m + n - 1) + 2 ≤
        (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ n := by
      calc 2 ^ (m + n - 1) + 2 ≤ 2 ^ (m + n - 1) + 2 ^ (m + n - 1) := by omega
        _ = 2 ^ (m + n - 1 + 1) := by rw [pow_succ']; ring
        _ = 2 ^ m * 2 ^ n := by rw [Nat.sub_add_cancel (by omega), pow_add]
        _ ≤ (∏ i : Fin m, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 2)) * 2 ^ n :=
          Nat.mul_le_mul_right (2 ^ n) hprod2
    omega

end MainTheorem

/-! ### 6. Non-Vacuity Benchmarks and Boundary Witness -/
section Benchmarks

private def ZMod4 : Type := ZMod 4
private instance : CommRing ZMod4 := inferInstanceAs (CommRing (ZMod 4))
private instance : Nontrivial ZMod4 := (⟨⟨0, 1, by decide⟩⟩ : Nontrivial (Fin 4))
private instance : Fintype ZMod4 := inferInstanceAs (Fintype (ZMod 4))
private instance : DecidableEq ZMod4 := inferInstanceAs (DecidableEq (ZMod 4))
private instance : IsArtinianRing ZMod4 := inferInstanceAs (IsArtinianRing (ZMod 4))

private instance : IsLocalRing ZMod4 := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  fin_cases a
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl ⟨1, rfl⟩
  · exact Or.inr ⟨⟨3, 3, rfl, rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨3, 3, rfl, rfl⟩, rfl⟩

private instance : IsPrincipalIdealRing ZMod4 :=
  IsPrincipalIdealRing.of_surjective (Int.castRingHom ZMod4) ZMod.intCast_surjective

private lemma zmod4_not_isField : ¬ IsField ZMod4 := fun hF ↦ by
  obtain ⟨x, hx⟩ := hF.mul_inv_cancel (show (2 : ZMod4) ≠ 0 by decide)
  revert hx; fin_cases x <;> decide

private lemma zmod4_card_nonTrivialIdeals : Nat.card (Ideal.nonTrivialIdeals ZMod4) = 1 := by
  have h1 := IsLocalRing.one_le_card_nonTrivialIdeals_of_not_isField zmod4_not_isField
  let m0 := IsLocalRing.maximalIdeal ZMod4
  have hsub : Subsingleton (Ideal.nonTrivialIdeals ZMod4) := by
    refine ⟨fun ⟨I, hI1, hI2⟩ ⟨J, hJ1, hJ2⟩ ↦ Subtype.ext ?_⟩
    have heq : ∀ K : Ideal ZMod4, K ≠ ⊥ → K ≠ ⊤ → K = m0 := fun K hK1 hK2 ↦ by
      refine le_antisymm (IsLocalRing.le_maximalIdeal hK2) fun y hy ↦ ?_
      obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK1
      have hxu : ¬ IsUnit x := fun hu ↦ hK2 (Ideal.eq_top_of_isUnit_mem K hxK hu)
      have hyu : ¬ IsUnit y := fun hu ↦
        (IsLocalRing.maximalIdeal.isMaximal ZMod4).ne_top (Ideal.eq_top_of_isUnit_mem m0 hy hu)
      have hx2 : x = 2 := by
        fin_cases x <;> first | exact (hx0 rfl).elim | exact (hxu ⟨1, rfl⟩).elim | rfl |
          exact (hxu ⟨⟨3, 3, rfl, rfl⟩, rfl⟩).elim
      have hy02 : y = 0 ∨ y = 2 := by
        fin_cases y <;> first | exact Or.inl rfl | exact (hyu ⟨1, rfl⟩).elim | exact Or.inr rfl |
          exact (hyu ⟨⟨3, 3, rfl, rfl⟩, rfl⟩).elim
      rcases hy02 with rfl | rfl
      · exact K.zero_mem
      · rw [← hx2]; exact hxK
    exact (heq I hI1 hI2).trans (heq J hJ1 hJ2).symm
  exact Nat.le_antisymm (Finite.card_le_one_iff_subsingleton.mpr hsub) h1

/-- Boundary benchmark on `R = ZMod4 × ZMod 2` (`m = 1`, `n = 1`, `nS 0 = 1`, `∏ (nS i + 1) = 2`):
`strongResolvingVertex ≠ Set.univ`, `indepNum = 1` (not `2`), and `strongMetricDim = 2`. -/
private theorem boundary_benchmark_zmod4_prod_zmod2 :
    (Ideal.intersectionGraph (ZMod4 × ZMod 2)).strongResolvingVertex ≠ Set.univ ∧
      (Ideal.intersectionGraph (ZMod4 × ZMod 2)).strongResolvingVertexGraph.indepNum = 1 ∧
      (Ideal.intersectionGraph (ZMod4 × ZMod 2)).strongMetricDim = 2 := by
  let S : Fin 1 → Type := fun _ ↦ ZMod4
  let F : Fin 1 → Type := fun _ ↦ ZMod 2
  have hnotf : ∀ i, ¬ IsField (S i) := fun _ ↦ zmod4_not_isField
  let e : (ZMod4 × ZMod 2) ≃+* ((i : Fin 1) → S i) × ((j : Fin 1) → F j) :=
    { toFun := fun p ↦ (fun _ ↦ p.1, fun _ ↦ p.2), invFun := fun q ↦ (q.1 0, q.2 0)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by fin_cases i; rfl)
        (funext fun j ↦ by fin_cases j; rfl)
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl, map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl }
  have h2 : ∏ i : Fin 1, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) = 2 := by
    simp only [S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]; decide
  refine ⟨?_, dimprod9_of_eq_one (by omega) (by omega) S hnotf F _ ⟨e⟩ h2, ?_⟩
  · rw [dimprod7_vertex_of_eq_one (by omega) (by omega) hnotf e h2]
    intro huniv
    let m0 := IsLocalRing.maximalIdeal ZMod4
    have hm0 : m0 ∈ Ideal.nonTrivialIdeals ZMod4 :=
      IsLocalRing.maximalIdeal_mem_nonTrivialIdeals zmod4_not_isField
    let I0 : Ideal.nonTrivialIdeals (ZMod4 × ZMod 2) :=
      ⟨Ideal.prod m0 ⊤,
        fun h ↦ hm0.1 (by
          simpa [Ideal.map_fst_prod] using congrArg (Ideal.map (RingHom.fst ZMod4 (ZMod 2))) h),
        fun h ↦ hm0.2 (by
          simpa [Ideal.map_fst_prod, Ideal.map_top] using
            congrArg (Ideal.map (RingHom.fst ZMod4 (ZMod 2))) h)⟩
    have hmem : I0 ∈ {I | 0 < mixedZeroCompCount e I} := huniv ▸ Set.mem_univ I0
    rw [Set.mem_ofPred_eq, mixedZeroCompCount_pos_iff] at hmem
    rcases hmem with ⟨i, hi⟩ | ⟨j, hj⟩
    · fin_cases i
      have hL : mixedLeftComp e I0 0 = m0 := by
        rw [mixedLeftComp_def, Ideal.piOrderIso_apply, Ideal.map_map, Ideal.map_map]
        have hc : ((Pi.evalRingHom S 0).comp (RingHom.fst ((i : Fin 1) → S i)
            ((j : Fin 1) → F j))).comp (e : ZMod4 × ZMod 2 →+* ((i : Fin 1) → S i) ×
            ((j : Fin 1) → F j)) = RingHom.fst ZMod4 (ZMod 2) := by ext; rfl
        rw [hc]; exact Ideal.map_fst_prod m0 ⊤
      exact hm0.1 (hL ▸ hi)
    · fin_cases j
      have hR : mixedRightComp e I0 0 = ⊤ := by
        rw [mixedRightComp_def, Ideal.piOrderIso_apply, Ideal.map_map, Ideal.map_map]
        have hc : ((Pi.evalRingHom F 0).comp (RingHom.snd ((i : Fin 1) → S i)
            ((j : Fin 1) → F j))).comp (e : ZMod4 × ZMod 2 →+* ((i : Fin 1) → S i) ×
            ((j : Fin 1) → F j)) = RingHom.snd ZMod4 (ZMod 2) := by ext; rfl
        rw [hc]; exact Ideal.map_snd_prod m0 ⊤
      exact top_ne_bot (hR ▸ hj)
  · rw [isomorphism4 (by omega) (by omega) S hnotf F _ ⟨e⟩]
    simp only [S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]; decide

/-- Generic-branch benchmark on `R = (Fin 2 → ZMod4) × ZMod 2` (`m = 2`, `n = 1`,
`∏ (nS i + 1) = 4 ≥ 3`): `strongResolvingVertex = Set.univ`, `indepNum = 4`, and
`strongMetricDim = 12`. -/
private theorem generic_benchmark_zmod4_sq_prod_zmod2 :
    (Ideal.intersectionGraph ((Fin 2 → ZMod4) × ZMod 2)).strongResolvingVertex = Set.univ ∧
      (Ideal.intersectionGraph
        ((Fin 2 → ZMod4) × ZMod 2)).strongResolvingVertexGraph.indepNum = 4 ∧
      (Ideal.intersectionGraph ((Fin 2 → ZMod4) × ZMod 2)).strongMetricDim = 12 := by
  let S : Fin 2 → Type := fun _ ↦ ZMod4
  let F : Fin 1 → Type := fun _ ↦ ZMod 2
  have hnotf : ∀ i, ¬ IsField (S i) := fun _ ↦ zmod4_not_isField
  let e : ((Fin 2 → ZMod4) × ZMod 2) ≃+* ((i : Fin 2) → S i) × ((j : Fin 1) → F j) :=
    { toFun := fun p ↦ (p.1, fun _ ↦ p.2), invFun := fun q ↦ (q.1, q.2 0)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun j ↦ by fin_cases j; rfl)
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl, map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl }
  have h3 : 3 ≤ ∏ i : Fin 2, (Nat.card (Ideal.nonTrivialIdeals (S i)) + 1) := by
    simp only [S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]; decide
  refine ⟨dimprod7_vertex_of_two_le (by omega) (by omega) S hnotf F _ ⟨e⟩ h3,
    dimprod9_of_two_le (by omega) (by omega) S hnotf F _ ⟨e⟩ h3, ?_⟩
  rw [isomorphism4 (by omega) (by omega) S hnotf F _ ⟨e⟩]
  simp only [S, Finset.prod_const, Finset.card_fin, zmod4_card_nonTrivialIdeals]; decide

end Benchmarks
end Papers.arxiv_2309_13284
