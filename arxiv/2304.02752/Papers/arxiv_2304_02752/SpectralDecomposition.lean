module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuly Billig, "Dense clusters in
   hypergraphs", arXiv:2304.02752, https://arxiv.org/abs/2304.02752. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2304_02752.MinimaxLP
public import Papers.arxiv_2304_02752.WeightedHypergraph

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Decomposition and Eigenvalue Characterization of Optimal Support Matrices

Section 4 (`\label{spect}`, `L385–489`) and Section 1 (`L89–93`) of Yuly Billig, *"Dense clusters
in hypergraphs"* (`arXiv:2304.02752`): boolean closure and unique maximality of densest
subhypergraphs, standing preservation, spectral decomposition, block-decomposed optimal support
matrices, spectral-norm minimax (weighted and unweighted), and the equal-density factor lattice.

## Main declarations & source correspondence (`main.tex`)

- Section 4 `\label{boolean}` & Corollary (`L411–426`): `wtE_union_inter_eq_of_le`,
  `pairAlpha_union_eq_of_le`, `pairAlpha_inter_eq_of_le`, `maxDensestVerts`, `maxDensestEdges`,
  `existsUnique_maximal_pairAlpha_eq_maxSubhypergraphAlpha`, `isStanding_restrict_maxDensest`,
  `isStanding_restrict_sdiff_maxDensest`, `maxSubhypergraphAlpha_restrict_sdiff_maxDensest_lt`.
- Section 4 Definition & `\label{colsum}` (`L427–446`): `spectralDecomposition`,
  `IsSpectralDecomposition`, `spectralDecomposition_pairAlpha_pairwise_gt`,
  `exists_isSupportMatrix_spectral_colSum`,
  `IsSupportMatrix.block_decomposition_of_spectral_colSum`.
- Section 1 (`L91–93`), Section 4 `\label{eigen}` (`L397–408, 447–486`) & lattice (`L488`):
  `weightDiagV`..`scaledSupportMatrix_eq_mul`, `pairAlpha_le_l2_opNorm_scaled`,
  `exists_isSupportMatrix_l2_opNorm_scaled_eq_maxSubhypergraphAlpha`,
  `isLeast_l2_opNorm_scaled_maxSubhypergraphAlpha`,
  `sInf_l2_opNorm_scaled_eq_maxSubhypergraphAlpha`,
  `sInf_l2_opNorm_transpose_mul_self_eq_maxSubhypergraphAlpha`, `MaxDensitySubhypergraph`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2304_02752

namespace WeightedHypergraph

section PrivateHelpers

variable {V E : Type*}

private lemma sum_filter_of_eq_zero {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (f : ι → ℝ) (hzero : ∀ x, ¬ P x → f x = 0) :
    ∑ x : ι, f x = ∑ x ∈ Finset.univ.filter P, f x := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> [rfl; exact hzero x ‹_›]

private lemma sum_restrict_verts_pred (H : WeightedHypergraph V E) (V₁ : Finset V) (E₁ : Finset E)
    (P : V → Prop) [DecidablePred P] (hP : ∀ v ∈ H.verts, v ∈ V₁ ↔ P v) (f : H.verts → ℝ) :
    ∑ j : (H.restrict V₁ E₁).verts, f ⟨j.1, (mem_restrict_verts_iff.mp j.2).1⟩ =
      ∑ j ∈ Finset.univ.filter (fun j : H.verts ↦ P j.1), f j :=
  Finset.sum_bij (fun j _ ↦ ⟨j.1, (mem_restrict_verts_iff.mp j.2).1⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hP j.1 (mem_restrict_verts_iff.mp j.2).1).mp (mem_restrict_verts_iff.mp j.2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H.verts → V) h)) (fun j hj ↦ ⟨⟨j.1,
      mem_restrict_verts_iff.mpr ⟨j.2, (hP j.1 j.2).mpr (Finset.mem_filter.mp hj).2⟩⟩,
      Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma sum_restrict_edges_pred (H : WeightedHypergraph V E) (V₁ : Finset V) (E₁ : Finset E)
    (P : E → Prop) [DecidablePred P] (hP : ∀ e ∈ H.edges, e ∈ E₁ ↔ P e) (f : H.edges → ℝ) :
    ∑ i : (H.restrict V₁ E₁).edges, f ⟨i.1, (mem_restrict_edges_iff.mp i.2).1⟩ =
      ∑ i ∈ Finset.univ.filter (fun i : H.edges ↦ P i.1), f i :=
  Finset.sum_bij (fun i _ ↦ ⟨i.1, (mem_restrict_edges_iff.mp i.2).1⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hP i.1 (mem_restrict_edges_iff.mp i.2).1).mp (mem_restrict_edges_iff.mp i.2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H.edges → E) h)) (fun i hi ↦ ⟨⟨i.1,
      mem_restrict_edges_iff.mpr ⟨i.2, (hP i.1 i.2).mpr (Finset.mem_filter.mp hi).2⟩⟩,
      Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma pairAlpha_restrict (H : WeightedHypergraph V E) (V' : Finset V) (E' : Finset E)
    (A : Finset V) (B : Finset E) : (H.restrict V' E').pairAlpha A B = H.pairAlpha A B := by
  rw [pairAlpha_def, pairAlpha_def, wtE_def, wtE_def, wtV_def, wtV_def, restrict_eWeight,
    restrict_vWeight]

end PrivateHelpers

/-! ### Boolean lattice of densest subhypergraphs and quotient preservation -/

section BooleanLattice

variable {V E : Type*}

/-- A subhypergraph pair with empty vertex set has empty edge set when supports are nonempty. -/
lemma eq_empty_of_isSubhypergraphPair_empty {H : WeightedHypergraph V E}
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {E' : Finset E}
    (hsub : H.IsSubhypergraphPair ∅ E') : E' = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦
    let ⟨v, hv⟩ := hinc e (hsub.2.1 he); Finset.notMem_empty v (hsub.2.2 e he hv)

/-- Under positive weights, nonempty supports, and `α` upper bound, `H.wtE E' ≤ α * H.wtV V'`.
-/
lemma wtE_le_mul_wtV_of_isSubhypergraphPair {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {α : ℝ}
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ α)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') :
    H.wtE E' ≤ α * H.wtV V' := by
  by_cases hV' : V'.Nonempty
  · exact (div_le_iff₀ (wtV_pos hpos hsub.1 hV')).mp (hmax V' E' hsub hV')
  · rw [Finset.not_nonempty_iff_eq_empty] at hV'; subst hV'
    rw [eq_empty_of_isSubhypergraphPair_empty hinc hsub]; simp

private lemma wtE_eq_mul_wtV_of_pairAlpha {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') (hV' : V'.Nonempty)
    {α : ℝ} (hα : H.pairAlpha V' E' = α) : H.wtE E' = α * H.wtV V' := by
  rw [← hα, pairAlpha_def, div_mul_cancel₀ _ (wtV_pos hpos hsub.1 hV').ne']

/-- Union and intersection weight identities for subhypergraph pairs attaining `α`. -/
theorem wtE_union_inter_eq_of_le [DecidableEq V] [DecidableEq E] {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {α : ℝ}
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ α)
    {V₁ V₂ : Finset V} {E₁ E₂ : Finset E} (hsub₁ : H.IsSubhypergraphPair V₁ E₁)
    (hsub₂ : H.IsSubhypergraphPair V₂ E₂) (h₁ : H.wtE E₁ = α * H.wtV V₁)
    (h₂ : H.wtE E₂ = α * H.wtV V₂) :
    H.wtE (E₁ ∪ E₂) = α * H.wtV (V₁ ∪ V₂) ∧ H.wtE (E₁ ∩ E₂) = α * H.wtV (V₁ ∩ V₂) := by
  have hu := wtE_le_mul_wtV_of_isSubhypergraphPair hpos hinc hmax (hsub₁.union hsub₂)
  have hi := wtE_le_mul_wtV_of_isSubhypergraphPair hpos hinc hmax (hsub₁.inter hsub₂)
  have hE := wtE_union_add_wtE_inter H E₁ E₂
  have hV : α * H.wtV (V₁ ∪ V₂) + α * H.wtV (V₁ ∩ V₂) = α * H.wtV V₁ + α * H.wtV V₂ := by
    rw [← mul_add, wtV_union_add_wtV_inter, mul_add]
  constructor <;> linarith

/-- Union density closure for two subhypergraph pairs attaining `α`. -/
theorem pairAlpha_union_eq_of_le [DecidableEq V] [DecidableEq E] {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {α : ℝ}
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ α)
    {V₁ V₂ : Finset V} {E₁ E₂ : Finset E} (hsub₁ : H.IsSubhypergraphPair V₁ E₁)
    (hsub₂ : H.IsSubhypergraphPair V₂ E₂) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (hα₁ : H.pairAlpha V₁ E₁ = α) (hα₂ : H.pairAlpha V₂ E₂ = α) :
    H.pairAlpha (V₁ ∪ V₂) (E₁ ∪ E₂) = α := by
  rw [pairAlpha_def, (wtE_union_inter_eq_of_le hpos hinc hmax hsub₁ hsub₂
      (wtE_eq_mul_wtV_of_pairAlpha hpos hsub₁ hV₁ hα₁)
      (wtE_eq_mul_wtV_of_pairAlpha hpos hsub₂ hV₂ hα₂)).1,
    mul_div_cancel_right₀ _ (wtV_pos hpos (Finset.union_subset hsub₁.1 hsub₂.1) hV₁.inl).ne']

/-- Intersection density closure for two subhypergraph pairs attaining `α`. -/
theorem pairAlpha_inter_eq_of_le [DecidableEq V] [DecidableEq E] {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {α : ℝ}
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ α)
    {V₁ V₂ : Finset V} {E₁ E₂ : Finset E} (hsub₁ : H.IsSubhypergraphPair V₁ E₁)
    (hsub₂ : H.IsSubhypergraphPair V₂ E₂) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (hα₁ : H.pairAlpha V₁ E₁ = α) (hα₂ : H.pairAlpha V₂ E₂ = α)
    (hinter : (V₁ ∩ V₂).Nonempty) : H.pairAlpha (V₁ ∩ V₂) (E₁ ∩ E₂) = α := by
  rw [pairAlpha_def, (wtE_union_inter_eq_of_le hpos hinc hmax hsub₁ hsub₂
      (wtE_eq_mul_wtV_of_pairAlpha hpos hsub₁ hV₁ hα₁)
      (wtE_eq_mul_wtV_of_pairAlpha hpos hsub₂ hV₂ hα₂)).2,
    mul_div_cancel_right₀ _ (wtV_pos hpos (Finset.inter_subset_left.trans hsub₁.1) hinter).ne']

/-- Vertex set of the union of all nonempty-vertex densest subhypergraphs of `H`. -/
noncomputable def maxDensestVerts (H : WeightedHypergraph V E) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ p ∈ H.subhypergraphPairs,
    H.pairAlpha p.1 p.2 = H.maxSubhypergraphAlpha ∧ v ∈ p.1) (Classical.decPred _) H.verts

/-- Definitional unfolding of `H.maxDensestVerts`. -/
lemma maxDensestVerts_def (H : WeightedHypergraph V E) : H.maxDensestVerts = @Finset.filter V
    (fun v ↦ ∃ p ∈ H.subhypergraphPairs, H.pairAlpha p.1 p.2 = H.maxSubhypergraphAlpha ∧ v ∈ p.1)
    (Classical.decPred _) H.verts := rfl

/-- Membership characterization of `H.maxDensestVerts`. -/
@[simp, grind =] lemma mem_maxDensestVerts_iff {H : WeightedHypergraph V E} {v : V} :
    v ∈ H.maxDensestVerts ↔ ∃ V' E', H.IsSubhypergraphPair V' E' ∧ V'.Nonempty ∧
      H.pairAlpha V' E' = H.maxSubhypergraphAlpha ∧ v ∈ V' := by
  rw [maxDensestVerts_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, _, hp, hα, hv⟩ ↦ ⟨_, _, (mem_subhypergraphPairs_iff.mp hp).1,
      (mem_subhypergraphPairs_iff.mp hp).2, hα, hv⟩,
    fun ⟨V', E', h1, h2, hα, hv⟩ ↦
      ⟨h1.1 hv, (V', E'), mem_subhypergraphPairs_iff.mpr ⟨h1, h2⟩, hα, hv⟩⟩

/-- Every element of `H.maxDensestVerts` lies in `H.verts`. -/
lemma maxDensestVerts_subset_verts (H : WeightedHypergraph V E) : H.maxDensestVerts ⊆ H.verts :=
  fun _ hv ↦ let ⟨_, _, hsub, _, _, h⟩ := mem_maxDensestVerts_iff.mp hv; hsub.1 h

/-- Hyperedge set of the union of all nonempty-vertex densest subhypergraphs of `H`. -/
noncomputable def maxDensestEdges (H : WeightedHypergraph V E) : Finset E :=
  @Finset.filter E (fun e ↦ ∃ p ∈ H.subhypergraphPairs,
    H.pairAlpha p.1 p.2 = H.maxSubhypergraphAlpha ∧ e ∈ p.2) (Classical.decPred _) H.edges

/-- Definitional unfolding of `H.maxDensestEdges`. -/
lemma maxDensestEdges_def (H : WeightedHypergraph V E) : H.maxDensestEdges = @Finset.filter E
    (fun e ↦ ∃ p ∈ H.subhypergraphPairs, H.pairAlpha p.1 p.2 = H.maxSubhypergraphAlpha ∧ e ∈ p.2)
    (Classical.decPred _) H.edges := rfl

/-- Membership characterization of `H.maxDensestEdges`. -/
@[simp, grind =] lemma mem_maxDensestEdges_iff {H : WeightedHypergraph V E} {e : E} :
    e ∈ H.maxDensestEdges ↔ ∃ V' E', H.IsSubhypergraphPair V' E' ∧ V'.Nonempty ∧
      H.pairAlpha V' E' = H.maxSubhypergraphAlpha ∧ e ∈ E' := by
  rw [maxDensestEdges_def, @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨_, _, hp, hα, he⟩ ↦ ⟨_, _, (mem_subhypergraphPairs_iff.mp hp).1,
      (mem_subhypergraphPairs_iff.mp hp).2, hα, he⟩,
    fun ⟨V', E', h1, h2, hα, he⟩ ↦
      ⟨h1.2.1 he, (V', E'), mem_subhypergraphPairs_iff.mpr ⟨h1, h2⟩, hα, he⟩⟩

/-- Every element of `H.maxDensestEdges` lies in `H.edges`. -/
lemma maxDensestEdges_subset_edges (H : WeightedHypergraph V E) : H.maxDensestEdges ⊆ H.edges :=
  fun _ he ↦ let ⟨_, _, hsub, _, _, h⟩ := mem_maxDensestEdges_iff.mp he; hsub.2.1 h

/-- `(H.maxDensestVerts, H.maxDensestEdges)` is a subhypergraph pair of `H`. -/
lemma isSubhypergraphPair_maxDensest (H : WeightedHypergraph V E) :
    H.IsSubhypergraphPair H.maxDensestVerts H.maxDensestEdges :=
  ⟨H.maxDensestVerts_subset_verts, H.maxDensestEdges_subset_edges, fun _ he _ hv ↦
    let ⟨V', E', hsub, hV', hα, he'⟩ := mem_maxDensestEdges_iff.mp he
    mem_maxDensestVerts_iff.mpr ⟨V', E', hsub, hV', hα, hsub.2.2 _ he' hv⟩⟩

/-- When `H.verts` is nonempty, `H.maxDensestVerts` is nonempty. -/
lemma maxDensestVerts_nonempty {H : WeightedHypergraph V E} (hV : H.verts.Nonempty) :
    H.maxDensestVerts.Nonempty :=
  let ⟨V', E', hsub, ⟨v, hv⟩, hα⟩ := exists_subhypergraphPair_alpha_eq_maxSubhypergraphAlpha hV
  ⟨v, mem_maxDensestVerts_iff.mpr ⟨V', E', hsub, ⟨v, hv⟩, hα, hv⟩⟩

/-- Every nonempty-vertex densest pair lies inside `(H.maxDensestVerts, H.maxDensestEdges)`. -/
lemma subset_maxDensest_of_pairAlpha_eq {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') (hV' : V'.Nonempty)
    (hα : H.pairAlpha V' E' = H.maxSubhypergraphAlpha) :
    V' ⊆ H.maxDensestVerts ∧ E' ⊆ H.maxDensestEdges :=
  ⟨fun _ hv ↦ mem_maxDensestVerts_iff.mpr ⟨V', E', hsub, hV', hα, hv⟩,
   fun _ he ↦ mem_maxDensestEdges_iff.mpr ⟨V', E', hsub, hV', hα, he⟩⟩

/-- `(H.maxDensestVerts, H.maxDensestEdges)` attains density `H.maxSubhypergraphAlpha`. -/
theorem pairAlpha_maxDensest_eq {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) (hV : H.verts.Nonempty) :
    H.pairAlpha H.maxDensestVerts H.maxDensestEdges = H.maxSubhypergraphAlpha := by
  classical
  let S := H.subhypergraphPairs.filter (fun p ↦ H.pairAlpha p.1 p.2 = H.maxSubhypergraphAlpha)
  have hT : ∀ T ⊆ S, T.Nonempty → H.IsSubhypergraphPair (T.biUnion Prod.fst) (T.biUnion Prod.snd) ∧
      (T.biUnion Prod.fst).Nonempty ∧
      H.pairAlpha (T.biUnion Prod.fst) (T.biUnion Prod.snd) = H.maxSubhypergraphAlpha := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _ hne; exact False.elim (Finset.not_nonempty_empty hne)
    | @insert p T _ ih =>
      intro hsubT _; have hpS := Finset.mem_filter.mp (hsubT (Finset.mem_insert_self p T))
      rcases mem_subhypergraphPairs_iff.mp hpS.1 with ⟨hp_sub, hp_ne⟩
      rw [Finset.biUnion_insert, Finset.biUnion_insert]; by_cases hTne : T.Nonempty
      · obtain ⟨hTU_sub, hTU_ne, hTU_α⟩ := ih ((Finset.subset_insert p T).trans hsubT) hTne
        exact ⟨hp_sub.union hTU_sub, Finset.Nonempty.inl hp_ne, pairAlpha_union_eq_of_le hpos hinc
          (fun _ _ ↦ pairAlpha_le_maxSubhypergraphAlpha) hp_sub hTU_sub hp_ne hTU_ne hpS.2 hTU_α⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hTne, Finset.biUnion_empty, Finset.biUnion_empty,
          Finset.union_empty, Finset.union_empty]; exact ⟨hp_sub, hp_ne, hpS.2⟩
  obtain ⟨V₀, E₀, hsub₀, hV₀, hα₀⟩ := exists_subhypergraphPair_alpha_eq_maxSubhypergraphAlpha hV
  obtain ⟨_, _, hα⟩ := hT S (Finset.Subset.refl S)
    ⟨(V₀, E₀), Finset.mem_filter.mpr ⟨mem_subhypergraphPairs_iff.mpr ⟨hsub₀, hV₀⟩, hα₀⟩⟩
  have hV_eq : S.biUnion Prod.fst = H.maxDensestVerts := by
    ext v; rw [Finset.mem_biUnion, mem_maxDensestVerts_iff]
    exact ⟨fun ⟨p, hpS, hv⟩ ↦ let hpm := Finset.mem_filter.mp hpS
        let ⟨hsub, hV'⟩ := mem_subhypergraphPairs_iff.mp hpm.1; ⟨p.1, p.2, hsub, hV', hpm.2, hv⟩,
      fun ⟨V', E', hsub, hV', hα', hv⟩ ↦
        ⟨(V', E'), Finset.mem_filter.mpr ⟨mem_subhypergraphPairs_iff.mpr ⟨hsub, hV'⟩, hα'⟩, hv⟩⟩
  have hE_eq : S.biUnion Prod.snd = H.maxDensestEdges := by
    ext e; rw [Finset.mem_biUnion, mem_maxDensestEdges_iff]
    exact ⟨fun ⟨p, hpS, he⟩ ↦ let hpm := Finset.mem_filter.mp hpS
        let ⟨hsub, hV'⟩ := mem_subhypergraphPairs_iff.mp hpm.1; ⟨p.1, p.2, hsub, hV', hpm.2, he⟩,
      fun ⟨V', E', hsub, hV', hα', he⟩ ↦
        ⟨(V', E'), Finset.mem_filter.mpr ⟨mem_subhypergraphPairs_iff.mpr ⟨hsub, hV'⟩, hα'⟩, he⟩⟩
  rwa [hV_eq, hE_eq] at hα

/-- Under positive weights and `IsStanding`, `H.maxDensestEdges` is nonempty whenever `H.verts` is.
-/
lemma maxDensestEdges_nonempty {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hs : H.IsStanding) (hV : H.verts.Nonempty) : H.maxDensestEdges.Nonempty := by
  by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
  have hα := pairAlpha_maxDensest_eq hpos (fun _ he ↦ hs.inc_nonempty he) hV
  rw [hE, pairAlpha_empty_edges] at hα; exact (maxSubhypergraphAlpha_pos hpos hs hV).ne hα

/-- Unique maximal subhypergraph pair attaining `H.maxSubhypergraphAlpha`. -/
theorem existsUnique_maximal_pairAlpha_eq_maxSubhypergraphAlpha {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) (hV : H.verts.Nonempty) :
    ∃! p : Finset V × Finset E, H.IsSubhypergraphPair p.1 p.2 ∧ p.1.Nonempty ∧
        H.pairAlpha p.1 p.2 = H.maxSubhypergraphAlpha ∧
        ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty →
          H.pairAlpha V' E' = H.maxSubhypergraphAlpha →
          p.1 ⊆ V' → p.2 ⊆ E' → V' = p.1 ∧ E' = p.2 := by
  classical
  refine ⟨(H.maxDensestVerts, H.maxDensestEdges), ⟨H.isSubhypergraphPair_maxDensest,
    maxDensestVerts_nonempty hV, pairAlpha_maxDensest_eq hpos hinc hV, fun _ _ hsub hV' hα h1 h2 ↦
      let ⟨hV's, hE's⟩ := subset_maxDensest_of_pairAlpha_eq hsub hV' hα
      ⟨Finset.Subset.antisymm hV's h1, Finset.Subset.antisymm hE's h2⟩⟩, ?_⟩
  rintro ⟨V₁, E₁⟩ ⟨hsub₁, hV₁, hα₁, hmax₁⟩
  obtain ⟨hV_s, hE_s⟩ := subset_maxDensest_of_pairAlpha_eq hsub₁ hV₁ hα₁
  have hUnion := pairAlpha_union_eq_of_le hpos hinc
    (fun _ _ ↦ pairAlpha_le_maxSubhypergraphAlpha) hsub₁ H.isSubhypergraphPair_maxDensest hV₁
    (maxDensestVerts_nonempty hV) hα₁ (pairAlpha_maxDensest_eq hpos hinc hV)
  obtain ⟨hUV, hUE⟩ := hmax₁ (V₁ ∪ H.maxDensestVerts) (E₁ ∪ H.maxDensestEdges)
    (hsub₁.union H.isSubhypergraphPair_maxDensest) (Finset.Nonempty.inl hV₁) hUnion
    Finset.subset_union_left Finset.subset_union_left
  dsimp only at hUV hUE
  exact Prod.ext (Finset.Subset.antisymm hV_s fun _ hv ↦ hUV ▸ Finset.mem_union_right V₁ hv)
    (Finset.Subset.antisymm hE_s fun _ he ↦ hUE ▸ Finset.mem_union_right E₁ he)

/-- **Edge saturation:** every hyperedge in `H.edges` supported in `H.maxDensestVerts` lies in
`H.maxDensestEdges`. -/
lemma mem_maxDensestEdges_of_inc_subset {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) (hV : H.verts.Nonempty)
    {e : E} (he : e ∈ H.edges) (hsupp : H.inc e ⊆ H.maxDensestVerts) :
    e ∈ H.maxDensestEdges := by
  classical
  by_contra hnot
  have hsub : H.IsSubhypergraphPair H.maxDensestVerts (insert e H.maxDensestEdges) :=
    ⟨H.maxDensestVerts_subset_verts, Finset.insert_subset_iff.mpr
      ⟨he, H.maxDensestEdges_subset_edges⟩, fun e' he' ↦ (Finset.mem_insert.mp he').elim
        (fun h ↦ h ▸ hsupp) (H.isSubhypergraphPair_maxDensest.2.2 e')⟩
  have hle := pairAlpha_le_maxSubhypergraphAlpha hsub (maxDensestVerts_nonempty hV)
  have hwtE_ins : H.wtE (insert e H.maxDensestEdges) = H.wtE H.maxDensestEdges + H.eWeight e := by
    rw [wtE_def, wtE_def, Finset.sum_insert hnot, add_comm]
  have hlt : H.pairAlpha H.maxDensestVerts H.maxDensestEdges <
      H.pairAlpha H.maxDensestVerts (insert e H.maxDensestEdges) := by
    rw [pairAlpha_def, pairAlpha_def, hwtE_ins, div_lt_div_iff_of_pos_right
      (wtV_pos hpos H.maxDensestVerts_subset_verts (maxDensestVerts_nonempty hV))]
    linarith [hpos.eWeight_pos he]
  linarith [pairAlpha_maxDensest_eq hpos hinc hV]

/-- If `H.maxDensestVerts = H.verts`, then `H.maxDensestEdges = H.edges`. -/
lemma maxDensestEdges_eq_edges_of_maxDensestVerts_eq_verts {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hV : H.verts.Nonempty) (hverts : H.maxDensestVerts = H.verts) :
    H.maxDensestEdges = H.edges :=
  Finset.Subset.antisymm H.maxDensestEdges_subset_edges fun _ he ↦
    mem_maxDensestEdges_of_inc_subset hpos hinc hV he (hverts ▸ H.inc_subset_verts he)

/-- The maximal densest factor `H.restrict H.maxDensestVerts H.maxDensestEdges` satisfies
`IsStanding`. -/
lemma isStanding_restrict_maxDensest {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding) (hV : H.verts.Nonempty) :
    (H.restrict H.maxDensestVerts H.maxDensestEdges).IsStanding := by
  classical
  let V₁ := H.maxDensestVerts; let E₁ := H.maxDensestEdges
  have hsub₁ := H.isSubhypergraphPair_maxDensest
  have hE₁_eq : (H.restrict V₁ E₁).edges = E₁ := restrict_edges_eq hsub₁.2.1
  refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
  · rw [restrict_verts_eq hsub₁.1] at hv; by_contra hnone; push Not at hnone
    have hnone' : ∀ e ∈ E₁, v ∉ H.inc e := fun e he₁ hvinc ↦ hnone e
      (hE₁_eq ▸ he₁) (mem_restrict_inc_iff.mpr ⟨hsub₁.2.1 he₁, he₁, hvinc, hv⟩)
    have hV_diff_ne : (V₁.erase v).Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨e₀, he₀⟩ := maxDensestEdges_nonempty hpos hs hV
      obtain ⟨u, hu⟩ := hs.inc_nonempty (hsub₁.2.1 he₀)
      exact hnone' e₀ he₀ ((by_contra fun hne ↦ Finset.notMem_empty u
        (hempty ▸ Finset.mem_erase.mpr ⟨hne, hsub₁.2.2 e₀ he₀ hu⟩) : u = v) ▸ hu)
    have hsub_diff : H.IsSubhypergraphPair (V₁.erase v) E₁ :=
      ⟨(Finset.erase_subset v V₁).trans hsub₁.1, hsub₁.2.1, fun e he u hu ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hnone' e he (h ▸ hu), hsub₁.2.2 e he hu⟩⟩
    have hle := pairAlpha_le_maxSubhypergraphAlpha hsub_diff hV_diff_ne
    have hwtV_eq : H.wtV (V₁.erase v) + H.vWeight v = H.wtV V₁ := by
      rw [wtV_def, wtV_def, Finset.sum_erase_add _ _ hv]
    have hwtV_pos₁ := wtV_pos hpos hsub₁.1 (maxDensestVerts_nonempty hV)
    have hwtE_pos := wtE_pos hpos hsub₁.2.1 (maxDensestEdges_nonempty hpos hs hV)
    have hv_pos := hpos.vWeight_pos (hsub₁.1 hv)
    have hlt : H.pairAlpha V₁ E₁ < H.pairAlpha (V₁.erase v) E₁ := by
      rw [pairAlpha_def, pairAlpha_def,
        div_lt_div_iff₀ hwtV_pos₁ (wtV_pos hpos hsub_diff.1 hV_diff_ne)]; nlinarith
    linarith [pairAlpha_maxDensest_eq hpos (fun _ he ↦ hs.inc_nonempty he) hV]
  · rw [hE₁_eq] at he; obtain ⟨v, hv⟩ := hs.inc_nonempty (hsub₁.2.1 he)
    exact ⟨v, by rwa [restrict_inc_of_isSubhypergraphPair hsub₁ he]⟩

/-- Every subhypergraph of `H.restrict V' E'` (when `H.IsSubhypergraphPair V' E'`) is a
subhypergraph of `H`. -/
lemma isSubhypergraphPair_of_isSubhypergraphPair_restrict {H : WeightedHypergraph V E}
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E')
    {V₀ : Finset V} {E₀ : Finset E} (hsub₀ : (H.restrict V' E').IsSubhypergraphPair V₀ E₀) :
    H.IsSubhypergraphPair V₀ E₀ := by
  refine ⟨hsub₀.1.trans ((restrict_verts_eq hsub.1).symm ▸ hsub.1),
    hsub₀.2.1.trans ((restrict_edges_eq hsub.2.1).symm ▸ hsub.2.1), fun e he ↦ ?_⟩
  rw [← restrict_inc_of_isSubhypergraphPair hsub ((restrict_edges_eq hsub.2.1) ▸ hsub₀.2.1 he)]
  exact hsub₀.2.2 e he

/-- Every nonempty-vertex subhypergraph of `H.restrict H.maxDensestVerts H.maxDensestEdges` has
density at most the factor's own density. -/
lemma restrict_maxDensest_pairAlpha_le_alpha {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) (hV : H.verts.Nonempty)
    {V₀ : Finset V} {E₀ : Finset E}
    (hsub₀ : (H.restrict H.maxDensestVerts H.maxDensestEdges).IsSubhypergraphPair V₀ E₀)
    (hV₀ : V₀.Nonempty) :
    (H.restrict H.maxDensestVerts H.maxDensestEdges).pairAlpha V₀ E₀ ≤
      (H.restrict H.maxDensestVerts H.maxDensestEdges).alpha := by
  have hsub₁ := H.isSubhypergraphPair_maxDensest
  rw [pairAlpha_restrict, restrict_alpha_eq_pairAlpha hsub₁.1 hsub₁.2.1,
    pairAlpha_maxDensest_eq hpos hinc hV]
  exact pairAlpha_le_maxSubhypergraphAlpha
    (isSubhypergraphPair_of_isSubhypergraphPair_restrict hsub₁ hsub₀) hV₀

/-- The quotient `H.restrict (H.verts \ H.maxDensestVerts) (H.edges \ H.maxDensestEdges)`
preserves `IsStanding`. -/
lemma isStanding_restrict_sdiff_maxDensest [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    (hV : H.verts.Nonempty) :
    (H.restrict (H.verts \ H.maxDensestVerts) (H.edges \ H.maxDensestEdges)).IsStanding := by
  have hsub₁ := H.isSubhypergraphPair_maxDensest
  have hquot := (isSubhypergraphPair_iff_isQuotientPair_sdiff hsub₁.1 hsub₁.2.1).mp hsub₁
  refine ⟨fun v hv ↦ hquot.exists_edge_mem_restrict hs hv, fun e he ↦ ?_⟩
  rcases mem_restrict_edges_iff.mp he with ⟨heH, he_diff⟩
  obtain ⟨v, hv_inc, hv_not⟩ := Finset.not_subset.mp fun hsub ↦ (Finset.mem_sdiff.mp he_diff).2
    (mem_maxDensestEdges_of_inc_subset hpos (fun _ he' ↦ hs.inc_nonempty he') hV heH hsub)
  exact ⟨v, mem_restrict_inc_iff.mpr
    ⟨heH, he_diff, hv_inc, Finset.mem_sdiff.mpr ⟨H.inc_subset_verts heH hv_inc, hv_not⟩⟩⟩

/-- Lifting subhypergraph pairs from a complement quotient to `H` via union with `(V₁, E₁)`. -/
lemma isSubhypergraphPair_union_of_restrict_sdiff [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {V₁ V₀ : Finset V} {E₁ E₀ : Finset E}
    (hsub₁ : H.IsSubhypergraphPair V₁ E₁)
    (hsub₀ : (H.restrict (H.verts \ V₁) (H.edges \ E₁)).IsSubhypergraphPair V₀ E₀) :
    H.IsSubhypergraphPair (V₁ ∪ V₀) (E₁ ∪ E₀) := by
  have hV₀_sub : V₀ ⊆ H.verts \ V₁ :=
    (restrict_verts_eq (V' := H.verts \ V₁) (E' := H.edges \ E₁) Finset.sdiff_subset) ▸ hsub₀.1
  have hE₀_sub : E₀ ⊆ H.edges \ E₁ :=
    (restrict_edges_eq (V' := H.verts \ V₁) (E' := H.edges \ E₁) Finset.sdiff_subset) ▸ hsub₀.2.1
  refine ⟨Finset.union_subset hsub₁.1 (hV₀_sub.trans Finset.sdiff_subset),
    Finset.union_subset hsub₁.2.1 (hE₀_sub.trans Finset.sdiff_subset), fun e he ↦ ?_⟩
  rcases Finset.mem_union.mp he with he₁ | he₀
  · exact (hsub₁.2.2 e he₁).trans Finset.subset_union_left
  · intro v hv; by_cases hv₁ : v ∈ V₁
    · exact Finset.mem_union_left V₀ hv₁
    · have he_diff := hE₀_sub he₀; have heH := (Finset.mem_sdiff.mp he_diff).1
      exact Finset.mem_union_right V₁ (hsub₀.2.2 e he₀ (mem_restrict_inc_iff.mpr
        ⟨heH, he_diff, hv, Finset.mem_sdiff.mpr ⟨H.inc_subset_verts heH hv, hv₁⟩⟩))

/-- Strict decrease of maximum subhypergraph density on any nontrivial complement quotient. -/
theorem maxSubhypergraphAlpha_restrict_sdiff_maxDensest_lt [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) (hV : H.verts.Nonempty)
    (hQne : (H.verts \ H.maxDensestVerts).Nonempty) :
    (H.restrict (H.verts \ H.maxDensestVerts)
      (H.edges \ H.maxDensestEdges)).maxSubhypergraphAlpha < H.maxSubhypergraphAlpha := by
  let V₁ := H.maxDensestVerts; let E₁ := H.maxDensestEdges
  let Q := H.restrict (H.verts \ V₁) (H.edges \ E₁)
  have hQ_verts : Q.verts = H.verts \ V₁ := restrict_verts_eq Finset.sdiff_subset
  have hQ_edges : Q.edges = H.edges \ E₁ := restrict_edges_eq Finset.sdiff_subset
  obtain ⟨V₀, E₀, hsub₀, hV₀, hQα⟩ :=
    exists_subhypergraphPair_alpha_eq_maxSubhypergraphAlpha (hQ_verts ▸ hQne)
  have hV₀_sub : V₀ ⊆ H.verts \ V₁ := hQ_verts ▸ hsub₀.1
  have hE₀_sub : E₀ ⊆ H.edges \ E₁ := hQ_edges ▸ hsub₀.2.1
  have hsub₁ := H.isSubhypergraphPair_maxDensest
  have hV_disj : Disjoint V₁ V₀ :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp (hV₀_sub h₂)).2 h₁
  have hE_disj : Disjoint E₁ E₀ :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp (hE₀_sub h₂)).2 h₁
  by_contra hge; rw [not_lt] at hge
  have hwtV₁ := wtV_pos hpos hsub₁.1 (maxDensestVerts_nonempty hV)
  have hwtV₀ := wtV_pos hpos (hV₀_sub.trans Finset.sdiff_subset) hV₀
  have hwtV_u : H.wtV (V₁ ∪ V₀) = H.wtV V₁ + H.wtV V₀ := by
    rw [wtV_def, wtV_def, wtV_def, Finset.sum_union hV_disj]
  have hwtE_u : H.wtE (E₁ ∪ E₀) = H.wtE E₁ + H.wtE E₀ := by
    rw [wtE_def, wtE_def, wtE_def, Finset.sum_union hE_disj]
  have hE₁_eq := wtE_eq_mul_wtV_of_pairAlpha hpos hsub₁ (maxDensestVerts_nonempty hV)
    (pairAlpha_maxDensest_eq hpos hinc hV)
  have hE₀_ge : H.maxSubhypergraphAlpha * H.wtV V₀ ≤ H.wtE E₀ := by
    have hle : H.maxSubhypergraphAlpha ≤ H.pairAlpha V₀ E₀ :=
      ((pairAlpha_restrict H _ _ V₀ E₀) ▸ hQα) ▸ hge
    rwa [pairAlpha_def, le_div_iff₀ hwtV₀] at hle
  have hUnion_sub := isSubhypergraphPair_union_of_restrict_sdiff hsub₁ hsub₀
  have hUnion_ge : H.maxSubhypergraphAlpha ≤ H.pairAlpha (V₁ ∪ V₀) (E₁ ∪ E₀) := by
    rw [pairAlpha_def, le_div_iff₀ (by linarith : 0 < H.wtV (V₁ ∪ V₀)), hwtV_u, hwtE_u]; linarith
  have hUnion_eq := le_antisymm (pairAlpha_le_maxSubhypergraphAlpha hUnion_sub
    (Finset.Nonempty.inl (maxDensestVerts_nonempty hV))) hUnion_ge
  obtain ⟨v₀, hv₀⟩ := hV₀
  exact Finset.disjoint_left.mp hV_disj ((subset_maxDensest_of_pairAlpha_eq hUnion_sub
    (Finset.Nonempty.inl (maxDensestVerts_nonempty hV)) hUnion_eq).1
    (Finset.mem_union_right V₁ hv₀)) hv₀

/-- Characterization of `(H.maxDensestVerts, H.maxDensestEdges)` via strict quotient density drop.
-/
theorem eq_maxDensest_of_quotient_lt [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty) {V₁ : Finset V} {E₁ : Finset E}
    (hsub₁ : H.IsSubhypergraphPair V₁ E₁) (hV₁ : V₁.Nonempty)
    (hα₁ : H.pairAlpha V₁ E₁ = H.maxSubhypergraphAlpha)
    (hdrop : (H.verts \ V₁).Nonempty →
      (H.restrict (H.verts \ V₁) (H.edges \ E₁)).maxSubhypergraphAlpha < H.maxSubhypergraphAlpha) :
    V₁ = H.maxDensestVerts ∧ E₁ = H.maxDensestEdges := by
  have hsub_le := subset_maxDensest_of_pairAlpha_eq hsub₁ hV₁ hα₁
  have hV : H.verts.Nonempty := ⟨hV₁.choose, hsub₁.1 hV₁.choose_spec⟩
  let Vstar := H.maxDensestVerts; let Estar := H.maxDensestEdges
  have hsubStar := H.isSubhypergraphPair_maxDensest
  have hVstar := maxDensestVerts_nonempty hV; have hαStar := pairAlpha_maxDensest_eq hpos hinc hV
  have hV_sub : Vstar ⊆ V₁ := by
    by_contra hnot; have hdiff_ne := Finset.sdiff_nonempty.mpr hnot
    have hunion := pairAlpha_union_eq_of_le hpos hinc
      (fun _ _ ↦ pairAlpha_le_maxSubhypergraphAlpha) hsub₁ hsubStar hV₁ hVstar hα₁ hαStar
    have hdisjV : Disjoint V₁ (Vstar \ V₁) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 h₁
    have hdisjE : Disjoint E₁ (Estar \ E₁) :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₂).2 h₁
    have hwtV_u : H.wtV (V₁ ∪ Vstar) = H.wtV V₁ + H.wtV (Vstar \ V₁) := by
      rw [wtV_def, wtV_def, wtV_def, ← Finset.sum_union hdisjV, Finset.union_sdiff_self_eq_union]
    have hwtE_u : H.wtE (E₁ ∪ Estar) = H.wtE E₁ + H.wtE (Estar \ E₁) := by
      rw [wtE_def, wtE_def, wtE_def, ← Finset.sum_union hdisjE, Finset.union_sdiff_self_eq_union]
    have hwtE₁ := wtE_eq_mul_wtV_of_pairAlpha hpos hsub₁ hV₁ hα₁
    have hwtE_union := wtE_eq_mul_wtV_of_pairAlpha hpos (hsub₁.union hsubStar)
      (Finset.Nonempty.inl hV₁) hunion
    have hwtE_diff : H.wtE (Estar \ E₁) = H.maxSubhypergraphAlpha * H.wtV (Vstar \ V₁) := by
      rw [hwtV_u, mul_add] at hwtE_union; linarith
    let Q := H.restrict (H.verts \ V₁) (H.edges \ E₁)
    have hQ_sub : Q.IsSubhypergraphPair (Vstar \ V₁) (Estar \ E₁) :=
      ⟨(restrict_verts_eq (V' := H.verts \ V₁) (E' := H.edges \ E₁) Finset.sdiff_subset).symm ▸
        Finset.sdiff_subset_sdiff hsubStar.1 (Finset.Subset.refl V₁),
       (restrict_edges_eq (V' := H.verts \ V₁) (E' := H.edges \ E₁) Finset.sdiff_subset).symm ▸
        Finset.sdiff_subset_sdiff hsubStar.2.1 (Finset.Subset.refl E₁),
       fun e he v hv ↦ let ⟨_, _, hv_inc, hv_sdiff⟩ := mem_restrict_inc_iff.mp hv
        Finset.mem_sdiff.mpr ⟨hsubStar.2.2 e (Finset.mem_sdiff.mp he).1 hv_inc,
          (Finset.mem_sdiff.mp hv_sdiff).2⟩⟩
    have hQ_le := pairAlpha_le_maxSubhypergraphAlpha hQ_sub hdiff_ne; obtain ⟨v, hv⟩ := hdiff_ne
    rw [pairAlpha_restrict, pairAlpha_def, hwtE_diff, mul_div_cancel_right₀ _
      (wtV_pos hpos (Finset.sdiff_subset.trans hsubStar.1) ⟨v, hv⟩).ne'] at hQ_le
    linarith [hdrop ⟨v, Finset.mem_sdiff.mpr
      ⟨hsubStar.1 (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩⟩]
  have hE_sub : Estar ⊆ E₁ := by
    by_contra hnot; obtain ⟨e, he⟩ := Finset.sdiff_nonempty.mpr hnot
    have he_mem := Finset.mem_sdiff.mp he
    have hsub_ins : H.IsSubhypergraphPair V₁ (insert e E₁) :=
      ⟨hsub₁.1, Finset.insert_subset_iff.mpr ⟨hsubStar.2.1 he_mem.1, hsub₁.2.1⟩, fun e' he' ↦
        (Finset.mem_insert.mp he').elim (fun h ↦ h ▸ (hsubStar.2.2 e he_mem.1).trans hV_sub)
          (hsub₁.2.2 e')⟩
    have hle := pairAlpha_le_maxSubhypergraphAlpha hsub_ins hV₁
    have hwtE_ins : H.wtE (insert e E₁) = H.wtE E₁ + H.eWeight e := by
      rw [wtE_def, wtE_def, Finset.sum_insert he_mem.2, add_comm]
    have hlt : H.pairAlpha V₁ E₁ < H.pairAlpha V₁ (insert e E₁) := by
      rw [pairAlpha_def, pairAlpha_def, hwtE_ins,
        div_lt_div_iff_of_pos_right (wtV_pos hpos hsub₁.1 hV₁)]
      linarith [hpos.eWeight_pos (hsubStar.2.1 he_mem.1)]
    linarith
  exact ⟨Finset.Subset.antisymm hsub_le.1 hV_sub, Finset.Subset.antisymm hsub_le.2 hE_sub⟩

end BooleanLattice

/-! ### Spectral decomposition of a weighted hypergraph -/

section SpectralDecomp

variable {V E : Type*}

/-- Iterated restriction intersects the restricting vertex and hyperedge sets. -/
theorem restrict_restrict [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) (V₁ V₂ : Finset V) (E₁ E₂ : Finset E) :
    (H.restrict V₁ E₁).restrict V₂ E₂ = H.restrict (V₁ ∩ V₂) (E₁ ∩ E₂) := by
  refine WeightedHypergraph.ext (MultiHypergraph.ext ?_ ?_ ?_)
    (by rw [restrict_vWeight, restrict_vWeight, restrict_vWeight])
    (by rw [restrict_eWeight, restrict_eWeight, restrict_eWeight])
  · change ((H.restrict V₁ E₁).restrict V₂ E₂).verts = (H.restrict (V₁ ∩ V₂) (E₁ ∩ E₂)).verts
    ext v; simp only [mem_restrict_verts_iff, Finset.mem_inter]; tauto
  · change ((H.restrict V₁ E₁).restrict V₂ E₂).edges = (H.restrict (V₁ ∩ V₂) (E₁ ∩ E₂)).edges
    ext e; simp only [mem_restrict_edges_iff, Finset.mem_inter]; tauto
  · ext e v; change v ∈ ((H.restrict V₁ E₁).restrict V₂ E₂).inc e ↔
      v ∈ (H.restrict (V₁ ∩ V₂) (E₁ ∩ E₂)).inc e
    simp only [mem_restrict_inc_iff, mem_restrict_edges_iff, Finset.mem_inter]; tauto

/-- **Spectral decomposition** of `H`, defined inductively by peeling
`(H.maxDensestVerts, H.maxDensestEdges)` and recursing on the complement quotient. -/
noncomputable def spectralDecomposition [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) : List (Finset V × Finset E) :=
  if H.verts.Nonempty then
    (H.maxDensestVerts, H.maxDensestEdges) ::
      spectralDecomposition (H.restrict (H.verts \ H.maxDensestVerts)
        (H.edges \ H.maxDensestEdges))
  else []
termination_by H.verts.card
decreasing_by
  rename_i hV; rw [restrict_verts_eq Finset.sdiff_subset]
  exact Finset.card_lt_card
    (Finset.sdiff_ssubset H.maxDensestVerts_subset_verts (maxDensestVerts_nonempty hV))

/-- When `H.verts` is not nonempty, `H.spectralDecomposition = []`. -/
lemma spectralDecomposition_of_not_nonempty [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hV : ¬ H.verts.Nonempty) : H.spectralDecomposition = [] := by
  rw [spectralDecomposition, ite_eq_right_iff.mpr fun h ↦ False.elim (hV h)]

/-- When `H.verts = ∅`, `H.spectralDecomposition = []`. -/
@[simp] lemma spectralDecomposition_eq_empty [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hV : H.verts = ∅) : H.spectralDecomposition = [] :=
  spectralDecomposition_of_not_nonempty (by rw [hV]; exact Finset.not_nonempty_empty)

/-- Unfolding of `H.spectralDecomposition` when `H.verts` is nonempty. -/
lemma spectralDecomposition_of_nonempty [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hV : H.verts.Nonempty) :
    H.spectralDecomposition = (H.maxDensestVerts, H.maxDensestEdges) ::
      (H.restrict (H.verts \ H.maxDensestVerts)
        (H.edges \ H.maxDensestEdges)).spectralDecomposition := by
  rw [spectralDecomposition, ite_eq_left_iff.mpr fun h ↦ False.elim (h hV)]

/-- Structural predicate characterizing the inductive spectral decomposition of `H`. -/
def IsSpectralDecomposition [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) : List (Finset V × Finset E) → Prop
  | [] => H.verts = ∅ ∧ H.edges = ∅
  | p :: rest => H.verts.Nonempty ∧ p = (H.maxDensestVerts, H.maxDensestEdges) ∧
      IsSpectralDecomposition (H.restrict (H.verts \ p.1) (H.edges \ p.2)) rest

/-- Characterization of `IsSpectralDecomposition H []`. -/
@[simp, grind =] lemma isSpectralDecomposition_nil_iff [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} :
    IsSpectralDecomposition H [] ↔ H.verts = ∅ ∧ H.edges = ∅ := Iff.rfl

/-- Characterization of `IsSpectralDecomposition H (p :: rest)`. -/
@[simp, grind =] lemma isSpectralDecomposition_cons_iff [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {p : Finset V × Finset E} {rest : List (Finset V × Finset E)} :
    IsSpectralDecomposition H (p :: rest) ↔ H.verts.Nonempty ∧
      p = (H.maxDensestVerts, H.maxDensestEdges) ∧
      IsSpectralDecomposition (H.restrict (H.verts \ p.1) (H.edges \ p.2)) rest := Iff.rfl

/-- Under positive weights and `IsStanding`, `H.spectralDecomposition` satisfies
`IsSpectralDecomposition`. -/
theorem isSpectralDecomposition_spectralDecomposition [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    IsSpectralDecomposition H H.spectralDecomposition := by
  have hind : ∀ n (H : WeightedHypergraph V E), H.verts.card ≤ n → H.HasPosWeights →
      H.IsStanding → IsSpectralDecomposition H H.spectralDecomposition := fun n ↦ by
    induction n with
    | zero =>
      intro H hcard _ hsH; have he := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      rw [spectralDecomposition_eq_empty he, isSpectralDecomposition_nil_iff]
      exact ⟨he, Finset.eq_empty_iff_forall_notMem.mpr fun e h ↦
        Finset.not_nonempty_empty (he ▸ hsH.verts_nonempty_of_edges_nonempty ⟨e, h⟩)⟩
    | succ n ih =>
      intro H hcard hposH hsH; by_cases hV : H.verts.Nonempty
      · rw [spectralDecomposition_of_nonempty hV, isSpectralDecomposition_cons_iff]
        have hlt : (H.restrict (H.verts \ H.maxDensestVerts)
            (H.edges \ H.maxDensestEdges)).verts.card ≤ n := by
          rw [restrict_verts_eq Finset.sdiff_subset]; exact Nat.le_of_lt_succ ((Finset.card_lt_card
            (Finset.sdiff_ssubset H.maxDensestVerts_subset_verts
              (maxDensestVerts_nonempty hV))).trans_le hcard)
        exact ⟨hV, rfl, ih _ hlt (hasPosWeights_restrict hposH _ _)
          (isStanding_restrict_sdiff_maxDensest hposH hsH hV)⟩
      · rw [spectralDecomposition_of_not_nonempty hV, isSpectralDecomposition_nil_iff]
        exact ⟨Finset.not_nonempty_iff_eq_empty.mp hV, Finset.eq_empty_iff_forall_notMem.mpr
          fun e h ↦ hV (hsH.verts_nonempty_of_edges_nonempty ⟨e, h⟩)⟩
  exact hind H.verts.card H le_rfl hpos hs

/-- Any list satisfying `IsSpectralDecomposition H factors` equals `H.spectralDecomposition`. -/
theorem eq_spectralDecomposition_of_isSpectralDecomposition [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} {factors : List (Finset V × Finset E)}
    (hf : IsSpectralDecomposition H factors) : factors = H.spectralDecomposition := by
  induction factors generalizing H with
  | nil => rw [isSpectralDecomposition_nil_iff] at hf; rw [spectralDecomposition_eq_empty hf.1]
  | cons p rest ih =>
    rw [isSpectralDecomposition_cons_iff] at hf; rcases hf with ⟨hV, hp, hrest⟩
    rw [hp] at hrest; rw [spectralDecomposition_of_nonempty hV, hp]; exact congrArg _ (ih hrest)

/-- Characterization of `IsSpectralDecomposition` as equality to `H.spectralDecomposition`. -/
theorem isSpectralDecomposition_iff_eq_spectralDecomposition [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {factors : List (Finset V × Finset E)} :
    IsSpectralDecomposition H factors ↔ factors = H.spectralDecomposition :=
  ⟨eq_spectralDecomposition_of_isSpectralDecomposition,
   fun h ↦ h ▸ isSpectralDecomposition_spectralDecomposition hpos hs⟩

private lemma spectralDecomposition_props_bundle [DecidableEq V] [DecidableEq E]
    (factors : List (Finset V × Finset E)) (H : WeightedHypergraph V E)
    (hpos : H.HasPosWeights) (hs : H.IsStanding) (hspec : IsSpectralDecomposition H factors) :
    (∀ p ∈ factors, p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ⊆ H.verts ∧ p.2 ⊆ H.edges) ∧
      (factors.map Prod.fst).Pairwise Disjoint ∧ (factors.map Prod.snd).Pairwise Disjoint ∧
      (∀ v : V, v ∈ H.verts ↔ ∃ p ∈ factors, v ∈ p.1) ∧
      (∀ e : E, e ∈ H.edges ↔ ∃ p ∈ factors, e ∈ p.2) ∧
      (∀ p ∈ factors, 0 < H.pairAlpha p.1 p.2 ∧ H.pairAlpha p.1 p.2 ≤ H.maxSubhypergraphAlpha) ∧
      (factors.map (fun p ↦ H.pairAlpha p.1 p.2)).Pairwise (· > ·) := by
  induction factors generalizing H with
  | nil =>
    rw [isSpectralDecomposition_nil_iff] at hspec
    exact ⟨fun _ hp ↦ by simp at hp, by simp, by simp, fun _ ↦ by simp [hspec.1],
      fun _ ↦ by simp [hspec.2], fun _ hp ↦ by simp at hp, by simp⟩
  | cons q rest ih =>
    rw [isSpectralDecomposition_cons_iff] at hspec; rcases hspec with ⟨hV, rfl, hrest⟩
    let V₁ := H.maxDensestVerts; let E₁ := H.maxDensestEdges
    let Q := H.restrict (H.verts \ V₁) (H.edges \ E₁)
    obtain ⟨ih_mem, ih_dV, ih_dE, ih_cV, ih_cE, ih_a, ih_gt⟩ := ih Q
      (hasPosWeights_restrict hpos _ _) (isStanding_restrict_sdiff_maxDensest hpos hs hV) hrest
    have hQ_verts : Q.verts = H.verts \ V₁ := restrict_verts_eq Finset.sdiff_subset
    have hQ_edges : Q.edges = H.edges \ E₁ := restrict_edges_eq Finset.sdiff_subset
    have hα₁ := pairAlpha_maxDensest_eq hpos (fun _ he ↦ hs.inc_nonempty he) hV
    refine ⟨fun p hp ↦ ?_, ?_, ?_, fun v ↦ ?_, fun e ↦ ?_, fun p hp ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact ⟨maxDensestVerts_nonempty hV, maxDensestEdges_nonempty hpos hs hV,
          H.maxDensestVerts_subset_verts, H.maxDensestEdges_subset_edges⟩
      · obtain ⟨h1, h2, h3, h4⟩ := ih_mem p hp_rest
        exact ⟨h1, h2, (hQ_verts ▸ h3).trans Finset.sdiff_subset,
          (hQ_edges ▸ h4).trans Finset.sdiff_subset⟩
    · rw [List.map_cons, List.pairwise_cons]; refine ⟨fun V' hV' ↦ ?_, ih_dV⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hV'
      exact Finset.disjoint_left.mpr fun _ _ hv₂ ↦
        (Finset.mem_sdiff.mp ((hQ_verts ▸ (ih_mem p hp).2.2.1) hv₂)).2 (by assumption)
    · rw [List.map_cons, List.pairwise_cons]; refine ⟨fun E' hE' ↦ ?_, ih_dE⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hE'
      exact Finset.disjoint_left.mpr fun _ _ he₂ ↦
        (Finset.mem_sdiff.mp ((hQ_edges ▸ (ih_mem p hp).2.2.2) he₂)).2 (by assumption)
    · have hv_ih := ih_cV v; rw [hQ_verts, Finset.mem_sdiff] at hv_ih
      refine ⟨fun hv ↦ if hv₁ : v ∈ V₁ then ⟨(V₁, E₁), List.mem_cons_self, hv₁⟩ else
          let ⟨p, hp, hvp⟩ := hv_ih.mp ⟨hv, hv₁⟩; ⟨p, List.mem_cons_of_mem _ hp, hvp⟩,
        fun ⟨p, hp, hvp⟩ ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ by rw [h] at hvp; exact H.maxDensestVerts_subset_verts hvp)
          fun hr ↦ (hv_ih.mpr ⟨p, hr, hvp⟩).1⟩
    · have he_ih := ih_cE e; rw [hQ_edges, Finset.mem_sdiff] at he_ih
      refine ⟨fun he ↦ if he₁ : e ∈ E₁ then ⟨(V₁, E₁), List.mem_cons_self, he₁⟩ else
          let ⟨p, hp, hep⟩ := he_ih.mp ⟨he, he₁⟩; ⟨p, List.mem_cons_of_mem _ hp, hep⟩,
        fun ⟨p, hp, hep⟩ ↦ (List.mem_cons.mp hp).elim
          (fun h ↦ by rw [h] at hep; exact H.maxDensestEdges_subset_edges hep)
          fun hr ↦ (he_ih.mpr ⟨p, hr, hep⟩).1⟩
    · rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact ⟨hα₁ ▸ maxSubhypergraphAlpha_pos hpos hs hV, hα₁.le⟩
      · obtain ⟨hpos_p, hle_p⟩ := ih_a p hp_rest; obtain ⟨v, hv⟩ := (ih_mem p hp_rest).1
        have hlt := maxSubhypergraphAlpha_restrict_sdiff_maxDensest_lt hpos
          (fun _ he ↦ hs.inc_nonempty he) hV ⟨v, (hQ_verts ▸ (ih_mem p hp_rest).2.2.1) hv⟩
        rw [pairAlpha_restrict] at hpos_p hle_p; exact ⟨hpos_p, hle_p.trans hlt.le⟩
    · rw [show rest.map (fun p ↦ Q.pairAlpha p.1 p.2) = rest.map (fun p ↦ H.pairAlpha p.1 p.2) from
        List.map_congr_left fun p _ ↦ pairAlpha_restrict H _ _ p.1 p.2] at ih_gt
      rw [List.map_cons, List.pairwise_cons]; refine ⟨fun α hα ↦ ?_, ih_gt⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hα; obtain ⟨v, hv⟩ := (ih_mem p hp).1
      have hlt := maxSubhypergraphAlpha_restrict_sdiff_maxDensest_lt hpos
        (fun _ he ↦ hs.inc_nonempty he) hV ⟨v, (hQ_verts ▸ (ih_mem p hp).2.2.1) hv⟩
      have hle_p := (ih_a p hp).2; rw [pairAlpha_restrict] at hle_p
      exact hα₁ ▸ lt_of_le_of_lt hle_p hlt

private lemma spectral_props [DecidableEq V] [DecidableEq E] {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    (∀ p ∈ H.spectralDecomposition,
        p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ⊆ H.verts ∧ p.2 ⊆ H.edges) ∧
      (H.spectralDecomposition.map Prod.fst).Pairwise Disjoint ∧
      (H.spectralDecomposition.map Prod.snd).Pairwise Disjoint ∧
      (∀ v : V, v ∈ H.verts ↔ ∃ p ∈ H.spectralDecomposition, v ∈ p.1) ∧
      (∀ e : E, e ∈ H.edges ↔ ∃ p ∈ H.spectralDecomposition, e ∈ p.2) ∧
      (∀ p ∈ H.spectralDecomposition,
        0 < H.pairAlpha p.1 p.2 ∧ H.pairAlpha p.1 p.2 ≤ H.maxSubhypergraphAlpha) ∧
      (H.spectralDecomposition.map (fun p ↦ H.pairAlpha p.1 p.2)).Pairwise (· > ·) :=
  spectralDecomposition_props_bundle H.spectralDecomposition H hpos hs
    (isSpectralDecomposition_spectralDecomposition hpos hs)

/-- Every spectral factor `(V_r, E_r)` of `H` is nonempty on both vertices and hyperedges. -/
lemma mem_spectralDecomposition_nonempty [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {p : Finset V × Finset E} (hp : p ∈ H.spectralDecomposition) : p.1.Nonempty ∧ p.2.Nonempty :=
  let h := (spectral_props hpos hs).1 p hp; ⟨h.1, h.2.1⟩

/-- Every spectral factor `(V_r, E_r)` has `V_r ⊆ H.verts` and `E_r ⊆ H.edges`. -/
lemma mem_spectralDecomposition_subset [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {p : Finset V × Finset E} (hp : p ∈ H.spectralDecomposition) : p.1 ⊆ H.verts ∧ p.2 ⊆ H.edges :=
  ((spectral_props hpos hs).1 p hp).2.2

/-- The vertex sets in `H.spectralDecomposition` are pairwise disjoint. -/
theorem spectralDecomposition_verts_pairwise_disjoint [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    (H.spectralDecomposition.map Prod.fst).Pairwise Disjoint := (spectral_props hpos hs).2.1

/-- The hyperedge sets in `H.spectralDecomposition` are pairwise disjoint. -/
theorem spectralDecomposition_edges_pairwise_disjoint [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    (H.spectralDecomposition.map Prod.snd).Pairwise Disjoint := (spectral_props hpos hs).2.2.1

/-- The vertex sets of `H.spectralDecomposition` cover `H.verts` exactly. -/
theorem mem_verts_iff_exists_mem_spectralDecomposition [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) (v : V) :
    v ∈ H.verts ↔ ∃ p ∈ H.spectralDecomposition, v ∈ p.1 := (spectral_props hpos hs).2.2.2.1 v

/-- The hyperedge sets of `H.spectralDecomposition` cover `H.edges` exactly. -/
theorem mem_edges_iff_exists_mem_spectralDecomposition [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) (e : E) :
    e ∈ H.edges ↔ ∃ p ∈ H.spectralDecomposition, e ∈ p.2 := (spectral_props hpos hs).2.2.2.2.1 e

/-- Every factor in `H.spectralDecomposition` has strictly positive density. -/
theorem spectralDecomposition_pairAlpha_pos [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {p : Finset V × Finset E} (hp : p ∈ H.spectralDecomposition) : 0 < H.pairAlpha p.1 p.2 :=
  ((spectral_props hpos hs).2.2.2.2.2.1 p hp).1

/-- Every factor in `H.spectralDecomposition` has density at most `H.maxSubhypergraphAlpha`. -/
theorem spectralDecomposition_pairAlpha_le_maxSubhypergraphAlpha [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {p : Finset V × Finset E} (hp : p ∈ H.spectralDecomposition) :
    H.pairAlpha p.1 p.2 ≤ H.maxSubhypergraphAlpha :=
  ((spectral_props hpos hs).2.2.2.2.2.1 p hp).2

/-- Factor densities `\alpha_1 > \dots > \alpha_k` along `H.spectralDecomposition` strictly
decrease. -/
theorem spectralDecomposition_pairAlpha_pairwise_gt [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    (H.spectralDecomposition.map (fun p ↦ H.pairAlpha p.1 p.2)).Pairwise (· > ·) :=
  (spectral_props hpos hs).2.2.2.2.2.2

/-- Every prefix union `(⋃_{r ≤ t} V_r, ⋃_{r ≤ t} E_r)` of `H.spectralDecomposition` is a
subhypergraph pair. -/
theorem isSubhypergraphPair_take_spectralDecomposition [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) (t : ℕ) :
    H.IsSubhypergraphPair (((H.spectralDecomposition.take t).map Prod.fst).foldr (· ∪ ·) ∅)
      (((H.spectralDecomposition.take t).map Prod.snd).foldr (· ∪ ·) ∅) := by
  have hind : ∀ (factors : List (Finset V × Finset E)) (H : WeightedHypergraph V E) (t : ℕ),
      H.HasPosWeights → H.IsStanding → IsSpectralDecomposition H factors → H.IsSubhypergraphPair
        (((factors.take t).map Prod.fst).foldr (· ∪ ·) ∅)
        (((factors.take t).map Prod.snd).foldr (· ∪ ·) ∅) := fun factors ↦ by
    induction factors with
    | nil => intro H _ _ _ _; simpa using isSubhypergraphPair_empty H
    | cons p rest ih =>
      intro H t hposH hsH hspec; cases t with
      | zero => simpa using isSubhypergraphPair_empty H
      | succ t =>
        rw [isSpectralDecomposition_cons_iff] at hspec; rcases hspec with ⟨hV, rfl, hrest⟩
        simpa only [List.take_succ_cons, List.map_cons, List.foldr_cons] using
          isSubhypergraphPair_union_of_restrict_sdiff H.isSubhypergraphPair_maxDensest
            (ih _ t (hasPosWeights_restrict hposH _ _)
              (isStanding_restrict_sdiff_maxDensest hposH hsH hV) hrest)
  exact hind _ H t hpos hs (isSpectralDecomposition_spectralDecomposition hpos hs)

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] (L : List (Finset α)) (x : α) :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by
  induction L with | nil => simp | cons _ _ ih => simp [ih]

/-- Union of all vertex sets in `H.spectralDecomposition` equals `H.verts`. -/
theorem foldr_union_spectralDecomposition_verts [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    (H.spectralDecomposition.map Prod.fst).foldr (· ∪ ·) ∅ = H.verts := by
  ext v; rw [mem_foldr_union_iff, mem_verts_iff_exists_mem_spectralDecomposition hpos hs]
  exact ⟨fun ⟨_, hp, hv⟩ ↦ let ⟨p, hpm, hpeq⟩ := List.mem_map.mp hp; ⟨p, hpm, hpeq ▸ hv⟩,
    fun ⟨p, hp, hv⟩ ↦ ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hv⟩⟩

/-- Union of all hyperedge sets in `H.spectralDecomposition` equals `H.edges`. -/
theorem foldr_union_spectralDecomposition_edges [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    (H.spectralDecomposition.map Prod.snd).foldr (· ∪ ·) ∅ = H.edges := by
  ext e; rw [mem_foldr_union_iff, mem_edges_iff_exists_mem_spectralDecomposition hpos hs]
  exact ⟨fun ⟨_, hp, he⟩ ↦ let ⟨p, hpm, hpeq⟩ := List.mem_map.mp hp; ⟨p, hpm, hpeq ▸ he⟩,
    fun ⟨p, hp, he⟩ ↦ ⟨p.2, List.mem_map.mpr ⟨p, hp, rfl⟩, he⟩⟩

/-- `H.spectralDecomposition` is nonempty if and only if `H.verts` is nonempty. -/
lemma spectralDecomposition_nonempty_iff [DecidableEq V] [DecidableEq E]
    (H : WeightedHypergraph V E) : H.spectralDecomposition ≠ [] ↔ H.verts.Nonempty := by
  by_cases hV : H.verts.Nonempty <;>
    simp [spectralDecomposition_of_nonempty, spectralDecomposition_of_not_nonempty, hV]

end SpectralDecomp

/-! ### Theorem `\label{colsum}`: block-decomposed spectral support matrices -/

section SpectralColSum

variable {V E : Type*}

/-- Any support matrix `A` of `H` whose column sums match `H.pairAlpha p.1 p.2` on every spectral
factor `p ∈ H.spectralDecomposition` automatically has block-diagonal structure across factors. -/
theorem IsSupportMatrix.block_decomposition_of_spectral_colSum [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding)
    {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (hcol : ∀ p ∈ H.spectralDecomposition, ∀ j : H.verts, (j : V) ∈ p.1 →
      colSum A j = H.pairAlpha p.1 p.2) :
    ∀ p ∈ H.spectralDecomposition, ∀ (i : H.edges) (j : H.verts),
      ((i : E) ∈ p.2 → (j : V) ∉ p.1 → A i j = 0) ∧
      ((i : E) ∉ p.2 → (j : V) ∈ p.1 → A i j = 0) := by
  classical
  have hind : ∀ (factors : List (Finset V × Finset E)) (H : WeightedHypergraph V E)
      (A : Matrix H.edges H.verts ℝ), H.HasPosWeights → H.IsStanding →
      IsSpectralDecomposition H factors → H.IsSupportMatrix A →
      (∀ p ∈ factors, ∀ j : H.verts, (j : V) ∈ p.1 → colSum A j = H.pairAlpha p.1 p.2) →
      ∀ p ∈ factors, ∀ (i : H.edges) (j : H.verts),
        ((i : E) ∈ p.2 → (j : V) ∉ p.1 → A i j = 0) ∧
        ((i : E) ∉ p.2 → (j : V) ∈ p.1 → A i j = 0) := by
    intro factors; induction factors with
    | nil => intro _ _ _ _ _ _ _ _ hp; simp at hp
    | cons q rest ih =>
      intro H A hposH hsH hspec hA hcolF p hp i j
      rw [isSpectralDecomposition_cons_iff] at hspec; rcases hspec with ⟨hV, rfl, hrest⟩
      let V₁ := H.maxDensestVerts; let E₁ := H.maxDensestEdges
      have hblock₁ := hA.block_decomposition_of_colSum_eq hposH H.isSubhypergraphPair_maxDensest
        rfl (hcolF (V₁, E₁) List.mem_cons_self)
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact ⟨fun hi hj ↦ hblock₁.2 i j hi hj, fun hi hj ↦ hblock₁.1 i j hi hj⟩
      · let Q := H.restrict (H.verts \ V₁) (H.edges \ E₁)
        have hQ_pos := hasPosWeights_restrict hposH (H.verts \ V₁) (H.edges \ E₁)
        have hQ_stand := isStanding_restrict_sdiff_maxDensest hposH hsH hV
        let AQ : Matrix Q.edges Q.verts ℝ := Matrix.of fun iQ jQ ↦
          A ⟨iQ.1, (mem_restrict_edges_iff.mp iQ.2).1⟩
            ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩
        have hAQ : Q.IsSupportMatrix AQ := by
          refine ⟨fun _ _ ↦ hA.nonneg _ _, fun iQ jQ hj_not ↦
            hA.eq_zero_of_notMem _ _ fun hinc ↦ hj_not (mem_restrict_inc_iff.mpr
              ⟨(mem_restrict_edges_iff.mp iQ.2).1, (mem_restrict_edges_iff.mp iQ.2).2,
                hinc, (mem_restrict_verts_iff.mp jQ.2).2⟩), fun iQ ↦ ?_⟩
          have hiQ_not := (Finset.mem_sdiff.mp (mem_restrict_edges_iff.mp iQ.2).2).2
          let iH : H.edges := ⟨iQ.1, (mem_restrict_edges_iff.mp iQ.2).1⟩
          rw [show (∑ jQ : Q.verts, Q.vWeight jQ * AQ iQ jQ) =
              ∑ jH : H.verts, H.vWeight jH * A iH jH from by
            rw [sum_filter_of_eq_zero (fun jH : H.verts ↦ (jH : V) ∉ V₁) _ fun jH hjH ↦ by
                rw [not_not] at hjH; rw [hblock₁.1 iH jH hiQ_not hjH, mul_zero],
              ← sum_restrict_verts_pred H (H.verts \ V₁) (H.edges \ E₁) (· ∉ V₁)
                (fun v hv ↦ by simp [hv])]; rfl,
            hA.weighted_row_sum iH, restrict_eWeight]
        have hcolQ : ∀ q ∈ rest, ∀ jQ : Q.verts, (jQ : V) ∈ q.1 →
            colSum AQ jQ = Q.pairAlpha q.1 q.2 := fun q hq jQ hjQ ↦ by
          have hjQ_not := (Finset.mem_sdiff.mp (mem_restrict_verts_iff.mp jQ.2).2).2
          let jH : H.verts := ⟨jQ.1, (mem_restrict_verts_iff.mp jQ.2).1⟩
          rw [show colSum AQ jQ = colSum A jH from by
            rw [colSum_def, colSum_def, sum_filter_of_eq_zero (fun iH : H.edges ↦ (iH : E) ∉ E₁)
                _ fun iH hiH ↦ by rw [not_not] at hiH; exact hblock₁.2 iH jH hiH hjQ_not,
              ← sum_restrict_edges_pred H (H.verts \ V₁) (H.edges \ E₁) (· ∉ E₁)
                (fun e he ↦ by simp [he])]; rfl,
            pairAlpha_restrict]
          exact hcolF q (List.mem_cons_of_mem _ hq) jH hjQ
        have hQ_sub := mem_spectralDecomposition_subset hQ_pos hQ_stand
          ((eq_spectralDecomposition_of_isSpectralDecomposition hrest) ▸ hp_rest)
        rw [restrict_verts_eq Finset.sdiff_subset, restrict_edges_eq Finset.sdiff_subset] at hQ_sub
        refine ⟨fun hi hj ↦ if hj₁ : (j : V) ∈ V₁ then
            hblock₁.1 i j (Finset.mem_sdiff.mp (hQ_sub.2 hi)).2 hj₁
          else (ih Q AQ hQ_pos hQ_stand hrest hAQ hcolQ p hp_rest
            ⟨i.1, mem_restrict_edges_iff.mpr ⟨i.2, hQ_sub.2 hi⟩⟩
            ⟨j.1, mem_restrict_verts_iff.mpr ⟨j.2, Finset.mem_sdiff.mpr ⟨j.2, hj₁⟩⟩⟩).1 hi hj,
          fun hi hj ↦ if hi₁ : (i : E) ∈ E₁ then
            hblock₁.2 i j hi₁ (Finset.mem_sdiff.mp (hQ_sub.1 hj)).2
          else (ih Q AQ hQ_pos hQ_stand hrest hAQ hcolQ p hp_rest
            ⟨i.1, mem_restrict_edges_iff.mpr ⟨i.2, Finset.mem_sdiff.mpr ⟨i.2, hi₁⟩⟩⟩
            ⟨j.1, mem_restrict_verts_iff.mpr ⟨j.2, hQ_sub.1 hj⟩⟩).2 hi hj⟩
  exact hind H.spectralDecomposition H A hpos hs
    (isSpectralDecomposition_spectralDecomposition hpos hs) hA hcol

/-- Under positive weights and `IsStanding`, there exists a support matrix `A` for `H` whose
column sums equal `\alpha_r` on every factor `(V_r, E_r)`, with block decomposition across
factors. -/
theorem exists_isSupportMatrix_spectral_colSum [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧
      (∀ p ∈ H.spectralDecomposition, ∀ j : H.verts, (j : V) ∈ p.1 →
        colSum A j = H.pairAlpha p.1 p.2) ∧
      (∀ p ∈ H.spectralDecomposition, ∀ (i : H.edges) (j : H.verts),
        ((i : E) ∈ p.2 → (j : V) ∉ p.1 → A i j = 0) ∧
        ((i : E) ∉ p.2 → (j : V) ∈ p.1 → A i j = 0)) := by
  classical
  have hind : ∀ (factors : List (Finset V × Finset E)) (H : WeightedHypergraph V E),
      H.HasPosWeights → H.IsStanding → IsSpectralDecomposition H factors →
      ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧
        (∀ p ∈ factors, ∀ j : H.verts, (j : V) ∈ p.1 → colSum A j = H.pairAlpha p.1 p.2) := by
    intro factors; induction factors with
    | nil =>
      intro H _ _ hspec; rw [isSpectralDecomposition_nil_iff] at hspec
      exact ⟨0, ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl,
        fun i ↦ False.elim (Finset.notMem_empty i.1 (hspec.2 ▸ i.2))⟩, fun _ hp ↦ by simp at hp⟩
    | cons q rest ih =>
      intro H hposH hsH hspec
      rw [isSpectralDecomposition_cons_iff] at hspec; rcases hspec with ⟨hV, rfl, hrest⟩
      let V₁ := H.maxDensestVerts; let E₁ := H.maxDensestEdges
      let H₁ := H.restrict V₁ E₁; let Q := H.restrict (H.verts \ V₁) (H.edges \ E₁)
      have hsub₁ := H.isSubhypergraphPair_maxDensest
      obtain ⟨A₁, hA₁, hcol₁⟩ := exists_isSupportMatrix_colSum_eq
        (hasPosWeights_restrict hposH V₁ E₁) (isStanding_restrict_maxDensest hposH hsH hV)
        fun _ _ hsub hne ↦ restrict_maxDensest_pairAlpha_le_alpha hposH
          (fun _ he ↦ hsH.inc_nonempty he) hV hsub hne
      have hQ_pos := hasPosWeights_restrict hposH (H.verts \ V₁) (H.edges \ E₁)
      have hQ_stand := isStanding_restrict_sdiff_maxDensest hposH hsH hV
      obtain ⟨AQ, hAQ, hcolQ⟩ := ih Q hQ_pos hQ_stand hrest
      let A : Matrix H.edges H.verts ℝ := Matrix.of fun i j ↦
        if hi : (i : E) ∈ E₁ then
          if hj : (j : V) ∈ V₁ then A₁ ⟨i.1, mem_restrict_edges_iff.mpr ⟨i.2, hi⟩⟩
            ⟨j.1, mem_restrict_verts_iff.mpr ⟨j.2, hj⟩⟩ else 0
        else if hj : (j : V) ∈ V₁ then 0 else AQ
          ⟨i.1, mem_restrict_edges_iff.mpr ⟨i.2, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩⟩
          ⟨j.1, mem_restrict_verts_iff.mpr ⟨j.2, Finset.mem_sdiff.mpr ⟨j.2, hj⟩⟩⟩
      have hA_supp : H.IsSupportMatrix A := ⟨fun i j ↦ by
          dsimp [A]; split_ifs
            <;> first | exact hA₁.nonneg _ _ | exact hAQ.nonneg _ _ | exact le_rfl,
        fun i j hj_inc ↦ by
          dsimp [A]; split_ifs <;> first
            | exact hA₁.eq_zero_of_notMem _ _ fun h ↦ hj_inc (mem_restrict_inc_iff.mp h).2.2.1
            | exact hAQ.eq_zero_of_notMem _ _ fun h ↦ hj_inc (mem_restrict_inc_iff.mp h).2.2.1
            | rfl,
        fun i ↦ by
          by_cases hi : (i : E) ∈ E₁
          · let i₁ : H₁.edges := ⟨i.1, mem_restrict_edges_iff.mpr ⟨i.2, hi⟩⟩
            rw [sum_filter_of_eq_zero (fun j : H.verts ↦ (j : V) ∈ V₁) _ fun j hj ↦ by
                simp only [A, Matrix.of_apply, hi, hj, ↓reduceDIte, mul_zero],
              ← sum_restrict_verts_pred H V₁ E₁ (· ∈ V₁) (fun _ _ ↦ Iff.rfl),
              show (∑ j₁ : H₁.verts, H.vWeight j₁.1 * A i ⟨j₁.1, _⟩) =
                ∑ j₁ : H₁.verts, H₁.vWeight j₁ * A₁ i₁ j₁ from Finset.sum_congr rfl fun j₁ _ ↦ by
                  have hj₁ := (mem_restrict_verts_iff.mp j₁.2).2
                  simp only [A, Matrix.of_apply, hi, hj₁, ↓reduceDIte]; rfl,
              hA₁.weighted_row_sum i₁, restrict_eWeight]
          · let iQ : Q.edges :=
              ⟨i.1, mem_restrict_edges_iff.mpr ⟨i.2, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩⟩
            rw [sum_filter_of_eq_zero (fun j : H.verts ↦ (j : V) ∉ V₁) _ fun j hj ↦ by
                rw [not_not] at hj; simp only [A, Matrix.of_apply, hi, hj, ↓reduceDIte, mul_zero],
              ← sum_restrict_verts_pred H (H.verts \ V₁) (H.edges \ E₁) (· ∉ V₁)
                (fun v hv ↦ by simp [hv]),
              show (∑ jQ : Q.verts, H.vWeight jQ.1 * A i ⟨jQ.1, _⟩) =
                ∑ jQ : Q.verts, Q.vWeight jQ * AQ iQ jQ from Finset.sum_congr rfl fun jQ _ ↦ by
                  have hjQ := (Finset.mem_sdiff.mp (mem_restrict_verts_iff.mp jQ.2).2).2
                  simp only [A, Matrix.of_apply, hi, hjQ, ↓reduceDIte]; rfl,
              hAQ.weighted_row_sum iQ, restrict_eWeight]⟩
      refine ⟨A, hA_supp, fun p hp j hj ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · change (j : V) ∈ V₁ at hj
        let j₁ : H₁.verts := ⟨j.1, mem_restrict_verts_iff.mpr ⟨j.2, hj⟩⟩
        rw [colSum_def, sum_filter_of_eq_zero (fun i : H.edges ↦ (i : E) ∈ E₁) _ fun i hi ↦ by
            simp only [A, Matrix.of_apply, hi, hj, ↓reduceDIte],
          ← sum_restrict_edges_pred H V₁ E₁ (· ∈ E₁) (fun _ _ ↦ Iff.rfl),
          show (∑ i₁ : H₁.edges, A ⟨i₁.1, _⟩ j) = colSum A₁ j₁ from by
            rw [colSum_def]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
            have hi₁ := (mem_restrict_edges_iff.mp i₁.2).2
            simp only [A, Matrix.of_apply, hi₁, hj, ↓reduceDIte]; rfl,
          hcol₁ j₁, restrict_alpha_eq_pairAlpha hsub₁.1 hsub₁.2.1]
      · have hQ_sub := mem_spectralDecomposition_subset hQ_pos hQ_stand
          ((eq_spectralDecomposition_of_isSpectralDecomposition hrest) ▸ hp_rest)
        rw [restrict_verts_eq Finset.sdiff_subset] at hQ_sub
        have hj_sdiff := hQ_sub.1 hj; have hj_not := (Finset.mem_sdiff.mp hj_sdiff).2
        let jQ : Q.verts := ⟨j.1, mem_restrict_verts_iff.mpr ⟨j.2, hj_sdiff⟩⟩
        rw [colSum_def, sum_filter_of_eq_zero (fun i : H.edges ↦ (i : E) ∉ E₁) _ fun i hi ↦ by
            rw [not_not] at hi; simp only [A, Matrix.of_apply, hi, hj_not, ↓reduceDIte],
          ← sum_restrict_edges_pred H (H.verts \ V₁) (H.edges \ E₁) (· ∉ E₁)
            (fun e he ↦ by simp [he]),
          show (∑ iQ : Q.edges, A ⟨iQ.1, _⟩ j) = colSum AQ jQ from by
            rw [colSum_def]; refine Finset.sum_congr rfl fun iQ _ ↦ ?_
            have hiQ := (Finset.mem_sdiff.mp (mem_restrict_edges_iff.mp iQ.2).2).2
            simp only [A, Matrix.of_apply, hiQ, hj_not, ↓reduceDIte]; rfl,
          hcolQ p hp_rest jQ hj, pairAlpha_restrict]
  obtain ⟨A, hA, hcol⟩ := hind H.spectralDecomposition H hpos hs
    (isSpectralDecomposition_spectralDecomposition hpos hs)
  exact ⟨A, hA, hcol, hA.block_decomposition_of_spectral_colSum hpos hs hcol⟩

end SpectralColSum

/-! ### Weight scaling and Theorem `\label{eigen}` -/

section EigenvalueTheorem

variable {V E : Type*}

/-- Diagonal matrix `W` of vertex weights `w_j` on `H.verts`. -/
noncomputable def weightDiagV [DecidableEq V] (H : WeightedHypergraph V E) :
    Matrix H.verts H.verts ℝ := Matrix.diagonal fun j ↦ H.vWeight j

/-- Diagonal matrix `W^{1/2}` with diagonal entries `\sqrt{w_j}`. -/
noncomputable def weightSqrtDiagV [DecidableEq V] (H : WeightedHypergraph V E) :
    Matrix H.verts H.verts ℝ := Matrix.diagonal fun j ↦ Real.sqrt (H.vWeight j)

/-- Diagonal matrix `U` of hyperedge weights `u_i` on `H.edges`. -/
noncomputable def weightDiagE [DecidableEq E] (H : WeightedHypergraph V E) :
    Matrix H.edges H.edges ℝ := Matrix.diagonal fun i ↦ H.eWeight i

/-- Diagonal matrix `U^{1/2}` with diagonal entries `\sqrt{u_i}`. -/
noncomputable def weightSqrtDiagE [DecidableEq E] (H : WeightedHypergraph V E) :
    Matrix H.edges H.edges ℝ := Matrix.diagonal fun i ↦ Real.sqrt (H.eWeight i)

/-- Diagonal matrix `U^{-1/2}` with diagonal entries `1 / \sqrt{u_i}`. -/
noncomputable def invSqrtWeightDiagE [DecidableEq E] (H : WeightedHypergraph V E) :
    Matrix H.edges H.edges ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (H.eWeight i))⁻¹

/-- Rescaled support matrix `\widetilde{A} = U^{-1/2} A W^{1/2}`. -/
noncomputable def scaledSupportMatrix (H : WeightedHypergraph V E) (A : Matrix H.edges H.verts ℝ) :
    Matrix H.edges H.verts ℝ :=
  Matrix.of fun i j ↦ (Real.sqrt (H.eWeight i))⁻¹ * A i j * Real.sqrt (H.vWeight j)

/-- Definitional entry formula for `scaledSupportMatrix H A`. -/
@[simp, grind =] lemma scaledSupportMatrix_apply (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) (i : H.edges) (j : H.verts) : scaledSupportMatrix H A i j =
      (Real.sqrt (H.eWeight i))⁻¹ * A i j * Real.sqrt (H.vWeight j) := rfl

/-- `scaledSupportMatrix H A = invSqrtWeightDiagE H * A * weightSqrtDiagV H`. -/
theorem scaledSupportMatrix_eq_mul [DecidableEq V] [DecidableEq E] (H : WeightedHypergraph V E)
    (A : Matrix H.edges H.verts ℝ) :
    scaledSupportMatrix H A = invSqrtWeightDiagE H * A * weightSqrtDiagV H := by
  ext i j; rw [scaledSupportMatrix_apply, invSqrtWeightDiagE, weightSqrtDiagV, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

/-- Entrywise nonnegativity of `scaledSupportMatrix H A` for a support matrix `A`. -/
lemma scaledSupportMatrix_nonneg {H : WeightedHypergraph V E} {A : Matrix H.edges H.verts ℝ}
    (hA : H.IsSupportMatrix A) (i : H.edges) (j : H.verts) : 0 ≤ scaledSupportMatrix H A i j :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hA.nonneg i j))
    (Real.sqrt_nonneg _)

/-- On an unweighted hypergraph `ofMultiHypergraph base`, `scaledSupportMatrix` is the identity. -/
@[simp, grind =] lemma scaledSupportMatrix_ofMultiHypergraph (base : MultiHypergraph V E)
    (A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ) :
    scaledSupportMatrix (ofMultiHypergraph base) A = A := by ext i j; simp

private lemma scaled_mulVec_indicator_eq_sqrt [DecidableEq V] {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (V' : Finset V) (i : H.edges) (hzero : ∀ j : H.verts, (j : V) ∉ V' → A i j = 0) :
    (scaledSupportMatrix H A *ᵥ
        fun j : H.verts ↦ if (j : V) ∈ V' then Real.sqrt (H.vWeight j) else 0) i =
      Real.sqrt (H.eWeight i) := by
  rw [Matrix.mulVec, dotProduct, show (∑ j : H.verts, scaledSupportMatrix H A i j *
      (if (j : V) ∈ V' then Real.sqrt (H.vWeight j) else 0)) =
      (Real.sqrt (H.eWeight i))⁻¹ * ∑ j : H.verts, H.vWeight j * A i j from by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [scaledSupportMatrix_apply]; split_ifs with hj
    · rw [mul_assoc _ (Real.sqrt _), Real.mul_self_sqrt (hpos.vWeight_nonneg j.2)]; ring
    · rw [hzero j hj]; ring, hA.weighted_row_sum i]
  have hue := hpos.eWeight_pos i.2; have hsq := Real.mul_self_sqrt hue.le
  calc (Real.sqrt (H.eWeight i))⁻¹ * H.eWeight i
      = (Real.sqrt (H.eWeight i))⁻¹ * (Real.sqrt (H.eWeight i) * Real.sqrt (H.eWeight i)) := by
        rw [hsq]
    _ = Real.sqrt (H.eWeight i) := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hue).ne' _

/-- Rayleigh-quotient lower bound `H.pairAlpha V' E' ≤ ‖\widetilde{A}^T \widetilde{A}‖`. -/
theorem pairAlpha_le_l2_opNorm_scaled {H : WeightedHypergraph V E} [DecidableEq V]
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {V' : Finset V} {E' : Finset E} (hsub : H.IsSubhypergraphPair V' E') (hV' : V'.Nonempty) :
    H.pairAlpha V' E' ≤ ‖(scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A‖ := by
  classical
  let tA := scaledSupportMatrix H A
  let x : H.verts → ℝ := fun j ↦ if (j : V) ∈ V' then Real.sqrt (H.vWeight j) else 0
  let xLp : EuclideanSpace ℝ H.verts := WithLp.toLp 2 x
  have hnorm_x : ‖xLp‖ ^ 2 = H.wtV V' := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ j : H.verts, ‖xLp j‖ ^ 2 = if (j : V) ∈ V' then H.vWeight j else 0 from
      fun j ↦ by
        change ‖x j‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]; dsimp [x]
        split_ifs <;> simp [Real.sq_sqrt (hpos.vWeight_nonneg j.2)], ← Finset.sum_filter, wtV_def]
    exact Finset.sum_bij (fun j _ ↦ j.1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hsub.1 hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hnorm_tAx : H.wtE E' ≤ ‖(EuclideanSpace.equiv H.edges ℝ).symm (tA *ᵥ xLp)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun i : H.edges ↦
        (i : E) ∈ E'))
      (f := fun i : H.edges ↦ ‖((EuclideanSpace.equiv H.edges ℝ).symm (tA *ᵥ xLp)) i‖ ^ 2)
      fun _ ↦ sq_nonneg _
    have hfilter_eq : ∑ i ∈ Finset.univ.filter (fun i : H.edges ↦ (i : E) ∈ E'),
        ‖((EuclideanSpace.equiv H.edges ℝ).symm (tA *ᵥ xLp)) i‖ ^ 2 = H.wtE E' := by
      rw [Finset.sum_congr rfl fun i hi ↦ (by
        change ‖(tA *ᵥ x) i‖ ^ 2 = H.eWeight i
        rw [Real.norm_eq_abs, sq_abs, scaled_mulVec_indicator_eq_sqrt hpos hA V' i fun j hj ↦
          hA.eq_zero_of_notMem i j fun hinc ↦ hj (hsub.2.2 i.1 (Finset.mem_filter.mp hi).2 hinc)]
        exact Real.sq_sqrt (hpos.eWeight_nonneg i.2)), wtE_def]
      exact Finset.sum_bij (fun i _ ↦ i.1) (fun i hi ↦ (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun e he ↦ ⟨⟨e, hsub.2.1 he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
        fun _ _ ↦ rfl
    exact hfilter_eq ▸ hle
  have hop : ‖(EuclideanSpace.equiv H.edges ℝ).symm (tA *ᵥ xLp)‖ ^ 2 ≤ ‖tA‖ ^ 2 * ‖xLp‖ ^ 2 := by
    simpa [mul_pow] using (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg tA) (norm_nonneg xLp))).mpr (Matrix.l2_opNorm_mulVec tA xLp)
  rw [pairAlpha_def, div_le_iff₀ (wtV_pos hpos hsub.1 hV'), ← hnorm_x, mul_comm,
    show ‖tAᵀ * tA‖ = ‖tA‖ ^ 2 by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose_mul_self,
        sq]]
  exact hnorm_tAx.trans (hop.trans_eq (mul_comm _ _))

/-- Global lower bound
`H.maxSubhypergraphAlpha ≤ ‖(scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A‖`. -/
theorem maxSubhypergraphAlpha_le_l2_opNorm_scaled {H : WeightedHypergraph V E} [DecidableEq V]
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A) :
    H.maxSubhypergraphAlpha ≤ ‖(scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A‖ := by
  by_cases hV : H.verts.Nonempty
  · exact (maxSubhypergraphAlpha_le_iff hV).mpr fun _ _ hsub hV' ↦
      pairAlpha_le_l2_opNorm_scaled hpos hA hsub hV'
  · rw [maxSubhypergraphAlpha_of_not_nonempty hV]; exact norm_nonneg _

/-- Exact eigenvector relation for factor indicator vectors `x^{(p)}` under block-decomposed
optimal support matrices `A`. -/
lemma scaled_transpose_mul_self_mulVec_indicator [DecidableEq V] {H : WeightedHypergraph V E}
    (hpos : H.HasPosWeights) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    {p : Finset V × Finset E}
    (hcol : ∀ j : H.verts, (j : V) ∈ p.1 → colSum A j = H.pairAlpha p.1 p.2)
    (hblock : ∀ (i : H.edges) (j : H.verts),
      ((i : E) ∈ p.2 → (j : V) ∉ p.1 → A i j = 0) ∧
      ((i : E) ∉ p.2 → (j : V) ∈ p.1 → A i j = 0)) :
    ((scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A) *ᵥ
        (fun j : H.verts ↦ if (j : V) ∈ p.1 then Real.sqrt (H.vWeight j) else 0) =
      H.pairAlpha p.1 p.2 •
        (fun j : H.verts ↦ if (j : V) ∈ p.1 then Real.sqrt (H.vWeight j) else 0) := by
  classical
  let x : H.verts → ℝ := fun j ↦ if (j : V) ∈ p.1 then Real.sqrt (H.vWeight j) else 0
  have htAx : ∀ i : H.edges, (scaledSupportMatrix H A *ᵥ x) i =
      if (i : E) ∈ p.2 then Real.sqrt (H.eWeight i) else 0 := fun i ↦ by
    split_ifs with hi
    · exact scaled_mulVec_indicator_eq_sqrt hpos hA p.1 i fun j hj ↦ (hblock i j).1 hi hj
    · rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [scaledSupportMatrix_apply]; dsimp only [x]; split_ifs with hj
      · rw [(hblock i j).2 hi hj]; ring
      · ring
  rw [← Matrix.mulVec_mulVec x (scaledSupportMatrix H A)ᵀ (scaledSupportMatrix H A)]
  ext k; rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  change (∑ i : H.edges, (scaledSupportMatrix H A)ᵀ k i * (scaledSupportMatrix H A *ᵥ x) i) =
    H.pairAlpha p.1 p.2 * (if (k : V) ∈ p.1 then Real.sqrt (H.vWeight k) else 0)
  rw [Fintype.sum_congr _ (fun i : H.edges ↦
        if (i : E) ∈ p.2 then Real.sqrt (H.vWeight k) * A i k else 0) fun i ↦ by
    rw [Matrix.transpose_apply, htAx i, scaledSupportMatrix_apply]; split_ifs with hi
    · rw [show (Real.sqrt (H.eWeight i))⁻¹ * A i k * Real.sqrt (H.vWeight k) *
          Real.sqrt (H.eWeight i) = ((Real.sqrt (H.eWeight i))⁻¹ * Real.sqrt (H.eWeight i)) *
          (Real.sqrt (H.vWeight k) * A i k) from by ring,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos.eWeight_pos i.2)).ne', one_mul]
    · rw [mul_zero]]
  split_ifs with hk
  · rw [show (∑ i : H.edges, if (i : E) ∈ p.2 then Real.sqrt (H.vWeight k) * A i k else 0) =
        Real.sqrt (H.vWeight k) * colSum A k from by
      rw [colSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi <;> [rfl; rw [(hblock i k).2 hi hk, mul_zero]], hcol k hk, mul_comm]
  · rw [mul_zero]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with hi <;> [rw [(hblock i k).1 hi hk, mul_zero]; rfl]

/-- Any support matrix `A` whose column sums match the spectral factor densities attains
`\|\widetilde{A}^T \widetilde{A}\| = H.\mathrm{maxSubhypergraphAlpha}`. -/
theorem l2_opNorm_scaled_eq_maxSubhypergraphAlpha_of_spectral_colSum
    {H : WeightedHypergraph V E} [DecidableEq V] [DecidableEq E] (hpos : H.HasPosWeights)
    (hs : H.IsStanding) {A : Matrix H.edges H.verts ℝ} (hA : H.IsSupportMatrix A)
    (hcol : ∀ p ∈ H.spectralDecomposition,
      ∀ j : H.verts, (j : V) ∈ p.1 → colSum A j = H.pairAlpha p.1 p.2) :
    ‖(scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A‖ = H.maxSubhypergraphAlpha := by
  classical
  by_cases hV : H.verts.Nonempty
  · have hblock := hA.block_decomposition_of_spectral_colSum hpos hs hcol
    let tA := scaledSupportMatrix H A; let B : Matrix H.verts H.verts ℝ := tAᵀ * tA
    refine le_antisymm ?_ (maxSubhypergraphAlpha_le_l2_opNorm_scaled hpos hA)
    have hne : Nonempty H.verts := ⟨⟨hV.choose, hV.choose_spec⟩⟩
    obtain ⟨r, hr_nn, hspecRad, v, hv_nn, hv_ne, hBv⟩ :=
      Matrix.exists_mulVec_eq_smul_of_nonneg (A := B) fun j k ↦ by
        dsimp [B]; rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (scaledSupportMatrix_nonneg hA i j) (scaledSupportMatrix_nonneg hA i k)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
    obtain ⟨p, hp_mem, hj₀_p⟩ :=
      (mem_verts_iff_exists_mem_spectralDecomposition hpos hs j₀.1).mp j₀.2
    let xp : H.verts → ℝ := fun j ↦ if (j : V) ∈ p.1 then Real.sqrt (H.vWeight j) else 0
    have hdot_pos : 0 < v ⬝ᵥ xp := Finset.sum_pos' (fun j _ ↦ mul_nonneg (hv_nn j) (by
        dsimp [xp]; split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (lt_of_le_of_ne (hv_nn j₀) (Ne.symm hj₀)) (by
        dsimp [xp]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hj₀_p)]
        exact Real.sqrt_pos.mpr (hpos.vWeight_pos j₀.2))⟩
    have hBT : Bᵀ = B := by dsimp [B]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hr_eq : r = H.pairAlpha p.1 p.2 := mul_right_cancel₀ hdot_pos.ne' (calc
      r * (v ⬝ᵥ xp) = (B *ᵥ v) ⬝ᵥ xp := by rw [hBv, smul_dotProduct, smul_eq_mul]
      _ = v ⬝ᵥ (Bᵀ *ᵥ xp) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = H.pairAlpha p.1 p.2 * (v ⬝ᵥ xp) := by
        rw [hBT, scaled_transpose_mul_self_mulVec_indicator hpos hA (hcol p hp_mem)
          (hblock p hp_mem), dotProduct_smul, smul_eq_mul])
    have hr_le : r ≤ H.maxSubhypergraphAlpha :=
      hr_eq ▸ spectralDecomposition_pairAlpha_le_maxSubhypergraphAlpha hpos hs hp_mem
    obtain ⟨w, hw_norm, hw_eig, _⟩ := Matrix.exists_unit_eigenvector_conjTranspose_mul_self tA
    have hw_ne : w.ofLp ≠ 0 := fun h ↦ by
      have hw0 : w = 0 := by ext i; exact congrFun h i
      rw [hw0, norm_zero] at hw_norm; norm_num at hw_norm
    have hct : tAᴴ = tAᵀ := Matrix.conjTranspose_eq_transpose_of_trivial tA
    have hBw : B *ᵥ w.ofLp = (‖tA‖ ^ 2) • w.ofLp := congrArg WithLp.ofLp (by
      change (tAᵀ * tA).toEuclideanLin w = (‖tA‖ ^ 2) • w; rw [← hct]
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hw_eig :
        WithLp.toLp 2 (B *ᵥ w.ofLp) = (‖tA‖ ^ 2) • w)
    let wC : H.verts → ℂ := fun j ↦ (w.ofLp j : ℂ)
    have hwC_ne : wC ≠ 0 :=
      let ⟨j, hj⟩ := Function.ne_iff.mp hw_ne; Function.ne_iff.mpr ⟨j, by simpa [wC] using hj⟩
    have hBCw : (B.map (↑) : Matrix H.verts H.verts ℂ) *ᵥ wC = ((‖tA‖ ^ 2 : ℝ) : ℂ) • wC := by
      ext j; simpa [wC, Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hBw j)
    have hnorm_le_rad : ENNReal.ofReal (‖tA‖ ^ 2) ≤
        spectralRadius ℂ (B.map (↑) : Matrix H.verts H.verts ℂ) := by
      rw [spectralRadius_eq_of_unital]
      refine le_iSup₂_of_le ((‖tA‖ ^ 2 : ℝ) : ℂ)
        (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨wC, hwC_ne, hBCw⟩) ?_
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    rw [hspecRad, ENNReal.ofReal_le_ofReal_iff hr_nn] at hnorm_le_rad
    have hB_norm : ‖B‖ = ‖tA‖ ^ 2 := by
      dsimp [B]; rw [← hct, Matrix.l2_opNorm_conjTranspose_mul_self tA, sq]
    exact hB_norm.symm ▸ hnorm_le_rad.trans hr_le
  · have hempty : IsEmpty H.verts := ⟨fun j ↦ hV ⟨j.1, j.2⟩⟩
    have hzero : (scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero, maxSubhypergraphAlpha_of_not_nonempty hV]

/-- Attainment of `H.maxSubhypergraphAlpha` by `‖\widetilde{A}^T \widetilde{A}‖`. -/
theorem exists_isSupportMatrix_l2_opNorm_scaled_eq_maxSubhypergraphAlpha
    {H : WeightedHypergraph V E} [DecidableEq V] (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧
      ‖(scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A‖ = H.maxSubhypergraphAlpha := by
  classical
  obtain ⟨A, hA, hcol, _⟩ := exists_isSupportMatrix_spectral_colSum hpos hs
  exact ⟨A, hA, l2_opNorm_scaled_eq_maxSubhypergraphAlpha_of_spectral_colSum hpos hs hA hcol⟩

/-- Least value of `‖\widetilde{A}^T \widetilde{A}‖` over all support matrices `A`. -/
theorem isLeast_l2_opNorm_scaled_maxSubhypergraphAlpha {H : WeightedHypergraph V E} [DecidableEq V]
    (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    IsLeast {s : ℝ | ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧
      ‖(scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A‖ = s} H.maxSubhypergraphAlpha :=
  ⟨exists_isSupportMatrix_l2_opNorm_scaled_eq_maxSubhypergraphAlpha hpos hs,
    fun _ ⟨_, hA, hs'⟩ ↦ hs' ▸ maxSubhypergraphAlpha_le_l2_opNorm_scaled hpos hA⟩

/-- Infimum of `‖\widetilde{A}^T \widetilde{A}‖` over all support matrices `A`. -/
theorem sInf_l2_opNorm_scaled_eq_maxSubhypergraphAlpha {H : WeightedHypergraph V E} [DecidableEq V]
    (hpos : H.HasPosWeights) (hs : H.IsStanding) :
    sInf {s : ℝ | ∃ A : Matrix H.edges H.verts ℝ, H.IsSupportMatrix A ∧
      ‖(scaledSupportMatrix H A)ᵀ * scaledSupportMatrix H A‖ = s} = H.maxSubhypergraphAlpha :=
  (isLeast_l2_opNorm_scaled_maxSubhypergraphAlpha hpos hs).csInf_eq

/-- Unweighted attainment of `maxSubhypergraphAlpha` by `‖A^T A‖`. -/
theorem exists_isSupportMatrix_l2_opNorm_transpose_mul_self_eq_maxSubhypergraphAlpha
    {base : MultiHypergraph V E} [DecidableEq V] (hs : (ofMultiHypergraph base).IsStanding) :
    ∃ A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ,
      (ofMultiHypergraph base).IsSupportMatrix A ∧
        ‖Aᵀ * A‖ = (ofMultiHypergraph base).maxSubhypergraphAlpha := by
  obtain ⟨A, hA, hnorm⟩ := exists_isSupportMatrix_l2_opNorm_scaled_eq_maxSubhypergraphAlpha
    (ofMultiHypergraph_hasPosWeights base) hs
  rw [scaledSupportMatrix_ofMultiHypergraph] at hnorm; exact ⟨A, hA, hnorm⟩

/-- Least-element eigenvalue characterization on unweighted hypergraphs. -/
theorem isLeast_l2_opNorm_transpose_mul_self_maxSubhypergraphAlpha
    {base : MultiHypergraph V E} [DecidableEq V] (hs : (ofMultiHypergraph base).IsStanding) :
    IsLeast {s : ℝ | ∃ A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ,
      (ofMultiHypergraph base).IsSupportMatrix A ∧ ‖Aᵀ * A‖ = s}
      (ofMultiHypergraph base).maxSubhypergraphAlpha := by
  simpa only [scaledSupportMatrix_ofMultiHypergraph] using
    isLeast_l2_opNorm_scaled_maxSubhypergraphAlpha (ofMultiHypergraph_hasPosWeights base) hs

/-- Infimum eigenvalue characterization on unweighted hypergraphs. -/
theorem sInf_l2_opNorm_transpose_mul_self_eq_maxSubhypergraphAlpha
    {base : MultiHypergraph V E} [DecidableEq V] (hs : (ofMultiHypergraph base).IsStanding) :
    sInf {s : ℝ | ∃ A : Matrix (ofMultiHypergraph base).edges (ofMultiHypergraph base).verts ℝ,
      (ofMultiHypergraph base).IsSupportMatrix A ∧ ‖Aᵀ * A‖ = s} =
      (ofMultiHypergraph base).maxSubhypergraphAlpha :=
  (isLeast_l2_opNorm_transpose_mul_self_maxSubhypergraphAlpha hs).csInf_eq

end EigenvalueTheorem

/-! ### Distributive lattice of equal-density subhypergraphs in a factor (`main.tex` L488) -/

section SimpleFactorLattice

variable {V E : Type*}

/-- Subhypergraph pairs `(V', E')` of `H` satisfying `H.wtE E' = H.alpha * H.wtV V'`. -/
@[ext] structure MaxDensitySubhypergraph (H : WeightedHypergraph V E) where
  /-- Vertex subset `V'`. -/
  verts : Finset V
  /-- Hyperedge subset `E'`. -/
  edges : Finset E
  /-- Subhypergraph closure property in `H`. -/
  isSub : H.IsSubhypergraphPair verts edges
  /-- Exact weight-balance equation `wt(E') = \alpha(H) \cdot wt(V')`. -/
  wt_eq : H.wtE edges = H.alpha * H.wtV verts

namespace MaxDensitySubhypergraph

/-- Partial order on `MaxDensitySubhypergraph H` by componentwise subset inclusion. -/
instance (H : WeightedHypergraph V E) : PartialOrder (MaxDensitySubhypergraph H) where
  le p q := p.verts ⊆ q.verts ∧ p.edges ⊆ q.edges
  le_refl p := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := MaxDensitySubhypergraph.ext
    (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₁.2 h₂.2)

/-- Every nonempty element of `MaxDensitySubhypergraph H` has density `H.alpha`. -/
lemma pairAlpha_eq {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (p : MaxDensitySubhypergraph H) (hne : p.verts.Nonempty) :
    H.pairAlpha p.verts p.edges = H.alpha := by
  rw [pairAlpha_def, p.wt_eq, mul_div_cancel_right₀ _ (wtV_pos hpos p.isSub.1 hne).ne']

/-- Bounded distributive lattice structure on `MaxDensitySubhypergraph H`. -/
@[instance_reducible] noncomputable def boundedDistribLattice [DecidableEq V] [DecidableEq E]
    {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hinc : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    (hmax : ∀ V' E', H.IsSubhypergraphPair V' E' → V'.Nonempty → H.pairAlpha V' E' ≤ H.alpha) :
    DistribLattice (MaxDensitySubhypergraph H) :=
  { (inferInstance : PartialOrder (MaxDensitySubhypergraph H)) with
    sup p q := ⟨p.verts ∪ q.verts, p.edges ∪ q.edges, p.isSub.union q.isSub,
      (wtE_union_inter_eq_of_le hpos hinc hmax p.isSub q.isSub p.wt_eq q.wt_eq).1⟩
    le_sup_left _ _ := ⟨Finset.subset_union_left, Finset.subset_union_left⟩
    le_sup_right _ _ := ⟨Finset.subset_union_right, Finset.subset_union_right⟩
    sup_le _ _ _ h₁ h₂ := ⟨Finset.union_subset h₁.1 h₂.1, Finset.union_subset h₁.2 h₂.2⟩
    inf p q := ⟨p.verts ∩ q.verts, p.edges ∩ q.edges, p.isSub.inter q.isSub,
      (wtE_union_inter_eq_of_le hpos hinc hmax p.isSub q.isSub p.wt_eq q.wt_eq).2⟩
    inf_le_left _ _ := ⟨Finset.inter_subset_left, Finset.inter_subset_left⟩
    inf_le_right _ _ := ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    le_inf _ _ _ h₁ h₂ := ⟨Finset.subset_inter h₁.1 h₂.1, Finset.subset_inter h₁.2 h₂.2⟩
    le_sup_inf p q r := by
      change (p.verts ∪ q.verts) ∩ (p.verts ∪ r.verts) ⊆ p.verts ∪ (q.verts ∩ r.verts) ∧
        (p.edges ∪ q.edges) ∩ (p.edges ∪ r.edges) ⊆ p.edges ∪ (q.edges ∩ r.edges)
      refine ⟨fun _ hx ↦ ?_, fun _ hx ↦ ?_⟩ <;>
        · simp only [Finset.mem_inter, Finset.mem_union] at hx ⊢; tauto }

/-- Bottom element `(∅, ∅)` of `MaxDensitySubhypergraph H`. -/
def bot (H : WeightedHypergraph V E) : MaxDensitySubhypergraph H :=
  ⟨∅, ∅, isSubhypergraphPair_empty H, by simp⟩

/-- Top element `(H.verts, H.edges)` of `MaxDensitySubhypergraph H`. -/
noncomputable def top {H : WeightedHypergraph V E} (hpos : H.HasPosWeights)
    (hV : H.verts.Nonempty) : MaxDensitySubhypergraph H :=
  ⟨H.verts, H.edges, isSubhypergraphPair_self H,
    by rw [alpha_def, div_mul_cancel₀ _ (wtV_pos hpos (Finset.Subset.refl _) hV).ne']⟩

end MaxDensitySubhypergraph

end SimpleFactorLattice

/-! ### Non-degenerate witness verification for spectral decomposition and eigenvalues -/

section Witness

/-- Concrete verification of `spectralDecomposition`, `MaxDensitySubhypergraph`, and
`\|\widetilde{A}^T \widetilde{A}\| = 7 / 4` on `nonuniformWeightedWitness`. -/
theorem nonuniformWeightedWitness_spectral_spec :
    nonuniformWeightedWitness.spectralDecomposition =
        [(({0, 1, 2} : Finset (Fin 4)), ({0, 1} : Finset (Fin 3))),
         (({3} : Finset (Fin 4)), ({2} : Finset (Fin 3)))] ∧
      ‖(scaledSupportMatrix nonuniformWeightedWitness nonuniformWitnessOptimalMatrix)ᵀ *
          scaledSupportMatrix nonuniformWeightedWitness nonuniformWitnessOptimalMatrix‖ = 7 / 4 ∧
      ∃ x : MaxDensitySubhypergraph
          (nonuniformWeightedWitness.restrict ({0, 1, 2} : Finset (Fin 4))
            ({0, 1} : Finset (Fin 3))),
        x.verts.Nonempty := by
  have hspec := nonuniformWeightedWitness_spec; have hmin := nonuniformWeightedWitness_minimax_spec
  have hpos := hspec.1; have hstand := hspec.2.1; have hsub₁ := hmin.1
  let Q₁ := nonuniformWeightedWitness.restrict
    (nonuniformWeightedWitness.verts \ ({0, 1, 2} : Finset (Fin 4)))
    (nonuniformWeightedWitness.edges \ ({0, 1} : Finset (Fin 3)))
  have hQ₁V : Q₁.verts = {3} := by
    rw [restrict_verts_eq Finset.sdiff_subset,
      (by decide : nonuniformWeightedWitness.verts = Finset.univ)]; decide
  have hQ₁E : Q₁.edges = {2} := by
    rw [restrict_edges_eq Finset.sdiff_subset,
      (by decide : nonuniformWeightedWitness.edges = Finset.univ)]; decide
  have hQ₁_le : ∀ V' E', Q₁.IsSubhypergraphPair V' E' → V'.Nonempty →
      Q₁.pairAlpha V' E' ≤ 1 / 3 := by
    intro V' E' hsub' ⟨v, hv⟩
    have hV'_eq : V' = {3} := Finset.Subset.antisymm (hQ₁V ▸ hsub'.1)
      (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp ((hQ₁V ▸ hsub'.1) hv)).symm ▸ hv))
    have hE'_le := wtE_le_wtE_of_subset (hasPosWeights_restrict hpos _ _) hsub'.2.1
      (Finset.Subset.refl Q₁.edges)
    rw [hQ₁E, show Q₁.wtE {2} = 1 from by
      rw [wtE_def, restrict_eWeight, Finset.sum_singleton,
        nonuniformWeightedWitness_def.2.2.2.2.2.2.2]] at hE'_le
    rw [pairAlpha_def, hV'_eq, wtV_def, restrict_vWeight, Finset.sum_singleton,
      nonuniformWeightedWitness_def.2.2.2.2.1]; linarith
  have hmax₁ := eq_maxDensest_of_quotient_lt hpos (fun _ he ↦ hstand.inc_nonempty he)
    hsub₁ ⟨0, by decide⟩ (hmin.2.1.trans hmin.2.2.1.symm) fun _ ↦ by
      have hle := (maxSubhypergraphAlpha_le_iff (by rw [hQ₁V]; exact ⟨3, by decide⟩)).mpr hQ₁_le
      rw [hmin.2.2.1]; linarith
  have hQ₁_sub2 : Q₁.IsSubhypergraphPair {3} {2} := by
    rw [← hQ₁V, ← hQ₁E]; exact isSubhypergraphPair_self Q₁
  have hQ₁_alpha2 : Q₁.pairAlpha {3} {2} = 1 / 3 := by
    rw [pairAlpha_def, wtE_def, wtV_def, restrict_eWeight, restrict_vWeight, Finset.sum_singleton,
      Finset.sum_singleton, nonuniformWeightedWitness_def.2.2.2.2.2.2.2,
      nonuniformWeightedWitness_def.2.2.2.2.1]
  have hmax₂ := eq_maxDensest_of_quotient_lt (hasPosWeights_restrict hpos _ _) (fun _ he ↦ (by
    have hsq := isStanding_restrict_sdiff_maxDensest hpos hstand ⟨0, by decide⟩
    rwa [← hmax₁.1, ← hmax₁.2] at hsq : Q₁.IsStanding).inc_nonempty he) hQ₁_sub2 ⟨3, by decide⟩
    (hQ₁_alpha2.trans (le_antisymm ((maxSubhypergraphAlpha_le_iff (by
      rw [hQ₁V]; exact ⟨3, by decide⟩)).mpr hQ₁_le) (hQ₁_alpha2 ▸
      pairAlpha_le_maxSubhypergraphAlpha hQ₁_sub2 ⟨3, by decide⟩)).symm) fun hne ↦ by
      rw [hQ₁V, Finset.sdiff_self] at hne; exact False.elim (Finset.not_nonempty_empty hne)
  have hsd_eq : nonuniformWeightedWitness.spectralDecomposition =
      [(({0, 1, 2} : Finset (Fin 4)), ({0, 1} : Finset (Fin 3))),
       (({3} : Finset (Fin 4)), ({2} : Finset (Fin 3)))] := by
    symm; rw [← isSpectralDecomposition_iff_eq_spectralDecomposition hpos hstand,
      isSpectralDecomposition_cons_iff]
    refine ⟨⟨0, by decide⟩, Prod.ext hmax₁.1 hmax₁.2, isSpectralDecomposition_cons_iff.mpr
      ⟨by rw [hQ₁V]; exact ⟨3, by decide⟩, Prod.ext hmax₂.1 hmax₂.2,
        isSpectralDecomposition_nil_iff.mpr
          ⟨by rw [restrict_verts_eq Finset.sdiff_subset, hQ₁V, Finset.sdiff_self],
           by rw [restrict_edges_eq Finset.sdiff_subset, hQ₁E, Finset.sdiff_self]⟩⟩⟩
  have hcol_opt : ∀ p ∈ nonuniformWeightedWitness.spectralDecomposition,
      ∀ j : nonuniformWeightedWitness.verts, (j : Fin 4) ∈ p.1 →
        colSum nonuniformWitnessOptimalMatrix j = nonuniformWeightedWitness.pairAlpha p.1 p.2 := by
    rw [hsd_eq]; intro p hp j hj
    have hE : nonuniformWeightedWitness.edges = Finset.univ := by decide
    have hsumE : colSum nonuniformWitnessOptimalMatrix j =
        ∑ i : Fin 3, nonuniformWitnessOptimalMatrix ⟨i, hE ▸ Finset.mem_univ i⟩ j := by
      rw [colSum_def]; exact Finset.sum_bij (fun i _ ↦ i.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun i _ ↦ ⟨⟨i, hE ▸ Finset.mem_univ i⟩,
          Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hmin.2.1, hsumE, Fin.sum_univ_three]; rcases j with ⟨j, _⟩; dsimp only at hj
      fin_cases j <;> first
        | exact False.elim ((by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4))) hj)
        | norm_num [nonuniformWitnessOptimalMatrix_apply]
    · obtain rfl : p = (({3} : Finset (Fin 4)), ({2} : Finset (Fin 3))) := by simpa using hp'
      rw [pairAlpha_def, wtE_def, wtV_def, Finset.sum_singleton, Finset.sum_singleton,
        nonuniformWeightedWitness_def.2.2.2.2.2.2.2, nonuniformWeightedWitness_def.2.2.2.2.1,
        hsumE, Fin.sum_univ_three]; rcases j with ⟨j, _⟩; dsimp only at hj
      fin_cases j <;> first | exact False.elim ((by decide :
        _ ∉ ({3} : Finset (Fin 4))) hj) | norm_num [nonuniformWitnessOptimalMatrix_apply]
  exact ⟨hsd_eq, (l2_opNorm_scaled_eq_maxSubhypergraphAlpha_of_spectral_colSum hpos hstand
    hmin.2.2.2.2.1 hcol_opt).trans hmin.2.2.1, MaxDensitySubhypergraph.top
    (hasPosWeights_restrict hpos _ _) (by rw [restrict_verts_eq hsub₁.1]; exact ⟨0, by decide⟩),
    by simp [MaxDensitySubhypergraph.top, restrict_verts_eq hsub₁.1]⟩

end Witness

end WeightedHypergraph

end Papers.arxiv_2304_02752
