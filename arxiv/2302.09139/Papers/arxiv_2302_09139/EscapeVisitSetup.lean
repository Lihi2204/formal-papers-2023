module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "A Class of Algorithms for
   Quadratic Minimization", arXiv:2302.09139, https://arxiv.org/abs/2302.09139v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09139.EscapeAlgorithm

/-!
# Face Stratification, Visit Counts, and Face-Consistent Enumeration Schemes

Foundational definitions and structural lemmas for the face-visit-count analysis in Section 1 of
Marc Stromberg, *A Class of Algorithms for Quadratic Minimization* (`arXiv:2302.09139v1`,
lines 370–381): codimension-$k$ face strata (`codimFaces`), proper superfaces
(`properSuperfacesAbove`), proper-face counters (`numProperFaces`, `numProperSuperfacesIn`),
visit counts (`visitCount`), vertex visit bound (`visitCount_le_one_of_affineDim_zero`),
face-consistent C1E schemes (`IsFaceConsistentScheme`), and proper ascent schemes
(`IsProperAscentScheme`).

## Main declarations

- `codimFaces`, `mem_codimFaces_iff`, `codimFaces_eq_empty_zero`, `properSuperfacesAbove`,
  `mem_properSuperfacesAbove_iff`, `numProperFaces`, `numProperSuperfacesIn`, `visitTimeSet`,
  `mem_visitTimeSet_iff`, `visitCount`, `visitCount_eq_card_visitTimeSet`, `visitCount_pair_eq_two`,
  `visitCount_le_one_of_affineDim_zero`.
- `IsFaceConsistentScheme`, `isFaceConsistentScheme_iff`,
  `isFaceConsistentScheme_efficientC1EScheme`, `IsProperAscentScheme`,
  `IsFaceConsistentScheme.isProperAscentScheme`, `isProperAscentScheme_rankRefinedSimpleEnumerator`.
- `ascent_superface_of_properAscent`, `minimalFace_ne_polyhedron_of_algStep_next`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- Lines 370–381: `codimFaces`, `codimFaces_eq_empty_zero`, `properSuperfacesAbove`,
  `numProperFaces`, `numProperSuperfacesIn`, `visitCount`, `visitCount_le_one_of_affineDim_zero`,
  `IsFaceConsistentScheme`, `isFaceConsistentScheme_efficientC1EScheme`, `IsProperAscentScheme`,
  `IsFaceConsistentScheme.isProperAscentScheme`, `isProperAscentScheme_rankRefinedSimpleEnumerator`.
-/

public section

open Convex Matrix Set Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2302_09139

section VisitSetup

variable {m n : ℕ}

/-- Proper nonempty faces $\Gamma_k$ of codimension $k$ in $P$ (line 372). -/
@[expose] def codimFaces (P : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {F | IsProperNonemptyFace P F ∧ faceCodim F P = k}

theorem mem_codimFaces_iff {P : Set (EuclideanSpace ℝ (Fin n))} {k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} :
    F ∈ codimFaces P k ↔ IsProperNonemptyFace P F ∧ faceCodim F P = k := by
  exact Iff.rfl

/-- For a convex polyhedron `P`, `codimFaces P 0` is empty. -/
theorem codimFaces_eq_empty_zero {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : TauCeti.IsConvexPolyhedron P) : codimFaces P 0 = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨hF, h0⟩ ↦ by
    have := hP.affineDim_lt_of_isFace_ne hF.isFace hF.nonempty hF.ne
    rw [faceCodim_def] at h0; omega

/-- Finite set of proper superfaces $G \in \bigcup_{j < k} \Gamma_j$ of `P` strictly containing
`F`. -/
noncomputable def properSuperfacesAbove (P : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (F : Set (EuclideanSpace ℝ (Fin n))) : Finset (Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact if hP : TauCeti.IsConvexPolyhedron P then
    hP.finite_faces.toFinset.filter fun G ↦ (∃ j < k, G ∈ codimFaces P j) ∧ F ⊂ G
  else ∅

theorem mem_properSuperfacesAbove_iff {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : TauCeti.IsConvexPolyhedron P) {k : ℕ} {F G : Set (EuclideanSpace ℝ (Fin n))} :
    G ∈ properSuperfacesAbove P k F ↔
      IsFace P G ∧ (∃ j < k, G ∈ codimFaces P j) ∧ F ⊂ G := by
  classical
  simp only [properSuperfacesAbove, hP, ↓reduceDIte, Finset.mem_filter,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Number $f_G$ of proper nonempty faces of $G$ (line 377). -/
@[expose] noncomputable def numProperFaces (G : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  ({H : Set (EuclideanSpace ℝ (Fin n)) | IsProperNonemptyFace G H}).ncard

/-- Number $\sigma_{F, G}$ of proper nonempty faces of $G$ containing $F$ (line 379). -/
@[expose] noncomputable def numProperSuperfacesIn (F G : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  ({G₀ : Set (EuclideanSpace ℝ (Fin n)) | IsProperNonemptyFace G G₀ ∧ F ⊆ G₀}).ncard

/-- Time-index set of iterates in `seq` lying in $F^\circ$. -/
noncomputable def visitTimeSet (seq : List (EuclideanSpace ℝ (Fin n)))
    (F : Set (EuclideanSpace ℝ (Fin n))) : Finset ℕ := by
  classical
  exact (Finset.range seq.length).filter fun t ↦
    ∃ ht : t < seq.length, seq[t] ∈ intrinsicInterior ℝ F

theorem mem_visitTimeSet_iff {seq : List (EuclideanSpace ℝ (Fin n))}
    {F : Set (EuclideanSpace ℝ (Fin n))} {t : ℕ} :
    t ∈ visitTimeSet seq F ↔ ∃ ht : t < seq.length, seq[t] ∈ intrinsicInterior ℝ F := by
  classical
  simp only [visitTimeSet, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Visit count $i_F$: number of iterates in `seq` contained in $F^\circ$ (line 372). -/
noncomputable def visitCount (seq : List (EuclideanSpace ℝ (Fin n)))
    (F : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  (visitTimeSet seq F).card

theorem visitCount_eq_card_visitTimeSet (seq : List (EuclideanSpace ℝ (Fin n)))
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    visitCount seq F = (visitTimeSet seq F).card := by rfl

theorem visitCount_pair_eq_two {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {e₀ e₁ : EuclideanSpace ℝ (Fin n)}
    (he₀ : e₀ ∈ polyhedronOfMatrix A b) (he₁ : e₁ ∈ polyhedronOfMatrix A b)
    (ha₀ : pointActiveRows A b e₀ = I) (ha₁ : pointActiveRows A b e₁ = I) :
    visitCount [e₀, e₁] (polyhedronOfMatrix A b ∩ affineRowLocus A b I) = 2 := by
  classical
  have hint (e : EuclideanSpace ℝ (Fin n)) (he : e ∈ polyhedronOfMatrix A b)
      (ha : pointActiveRows A b e = I) :
      e ∈ intrinsicInterior ℝ (polyhedronOfMatrix A b ∩ affineRowLocus A b I) := by
    rw [← ha, ← minimalFace_polyhedronOfMatrix_eq A b he]
    exact (isConvexPolyhedron_polyhedronOfMatrix A b).mem_intrinsicInterior_minimalFace he
  rw [visitCount_eq_card_visitTimeSet]
  dsimp only [visitTimeSet, List.length_cons, List.length_nil]
  rw [Finset.filter_true_of_mem fun t ht ↦ by
    have ht' := Finset.mem_range.mp ht
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
    · exact ⟨ht', hint e₀ he₀ ha₀⟩
    · exact ⟨ht', hint e₁ he₁ ha₁⟩]
  simp

/-- **Vertex visit-count bound (line 381)**: any zero-dimensional face $F$ is visited at most
once ($i_F \le 1$). -/
theorem visitCount_le_one_of_affineDim_zero {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} (hℰ : IsC1EScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hdim0 : affineDim F = 0) : visitCount seq F ≤ 1 := by
  classical
  rw [visitCount_eq_card_visitTimeSet, Finset.card_le_one]
  intro t₁ ht₁ t₂ ht₂; simp only [mem_visitTimeSet_iff] at ht₁ ht₂
  obtain ⟨h1, h1int⟩ := ht₁; obtain ⟨h2, h2int⟩ := ht₂
  have hsub : Subsingleton F := by
    rw [affineDim_eq_finrank_direction_affineSpan, Submodule.finrank_eq_zero] at hdim0
    refine ⟨fun a b ↦ Subtype.ext (vsub_eq_zero_iff_eq.mp ?_)⟩
    simpa [hdim0] using AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ F a.2) (subset_affineSpan ℝ F b.2)
  have heq : seq[t₁] = seq[t₂] := congrArg Subtype.val
    (hsub.elim ⟨seq[t₁], intrinsicInterior_subset h1int⟩ ⟨seq[t₂], intrinsicInterior_subset h2int⟩)
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (IsAlgTrace.strictAnti_norm_sub hℰ hseq hlt h2).ne (by rw [heq])
  · exact (IsAlgTrace.strictAnti_norm_sub hℰ hseq hgt h1).ne (by rw [heq])

/-- A C1E scheme $\mathcal{E}$ is **face-consistent** if every enumerated subsystem
$I \in \mathcal{E}_K$ represents a proper nonempty face $G$ of $\mathcal{P}$ (line 375). -/
@[expose] def IsFaceConsistentScheme (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))) : Prop :=
  IsC1EScheme A b ℰ ∧
    ∀ K, IsProperNonemptyFace (polyhedronOfMatrix A b) K →
      ∀ I ∈ ℰ K, ∃ G, IsProperNonemptyFace (polyhedronOfMatrix A b) G ∧ RepresentsFace A b G I

theorem isFaceConsistentScheme_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))} :
    IsFaceConsistentScheme A b ℰ ↔
      IsC1EScheme A b ℰ ∧
        ∀ K, IsProperNonemptyFace (polyhedronOfMatrix A b) K →
          ∀ I ∈ ℰ K, ∃ G, IsProperNonemptyFace (polyhedronOfMatrix A b) G ∧
            RepresentsFace A b G I := by
  exact Iff.rfl

/-- The efficient C1E scheme is face-consistent. -/
theorem isFaceConsistentScheme_efficientC1EScheme (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsFaceConsistentScheme A b (efficientC1EScheme A b) :=
  ⟨isC1EScheme_efficientC1EScheme A b, fun _ _ _ hI ↦ efficientC1EScheme_spec_proper hI⟩

/-- A C1E scheme $\mathcal{E}$ is a **proper ascent scheme** if whenever $K < \mathcal{P}$ has
$\mathrm{rank}(\mathcal{S}(K)) > 1$, no $I \in \mathcal{E}_K$ cuts out all of $\mathcal{P}$. -/
@[expose] def IsProperAscentScheme (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))) : Prop :=
  IsC1EScheme A b ℰ ∧
    ∀ K, IsProperNonemptyFace (polyhedronOfMatrix A b) K →
      1 < (subMatrix A (maximalRowSystem A b K)).rank →
      ∀ I ∈ ℰ K, ¬ (polyhedronOfMatrix A b ⊆ affineRowLocus A b I)

/-- Every face-consistent C1E scheme is a proper ascent scheme. -/
theorem IsFaceConsistentScheme.isProperAscentScheme {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsFaceConsistentScheme A b ℰ) : IsProperAscentScheme A b ℰ := by
  refine ⟨hℰ.1, fun K hK _ I hI hPsub ↦ ?_⟩
  obtain ⟨G, hG, hGrep⟩ := hℰ.2 K hK I hI; apply hG.ne
  rw [← (isConvexPolyhedron_polyhedronOfMatrix A b).inter_affineSpan_eq_of_isFace
    hG.isFace hG.nonempty]
  exact Set.inter_eq_self_of_subset_left fun x hxP ↦ by
    change x ∈ (affineSpan ℝ G : Set _); rw [representsFace_iff.mp hGrep]; exact hPsub hxP

/-- In the full-dimensional case $\dim(\mathcal{P}) = n$, `rankRefinedSimpleEnumerator` is a
proper ascent scheme. -/
theorem isProperAscentScheme_rankRefinedSimpleEnumerator {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hfull : affineDim (polyhedronOfMatrix A b) = n) :
    IsProperAscentScheme A b (rankRefinedSimpleEnumerator A b) := by
  refine ⟨isC1EScheme_rankRefinedSimpleEnumerator A b, fun K hK _ I hI hPsub ↦ ?_⟩
  obtain ⟨x₀, hx₀K⟩ := hK.nonempty; have hx₀P := hK.isNonemptyFace.subset hx₀K
  have hrep : RepresentsFace A b (polyhedronOfMatrix A b) I :=
    representsFace_iff.mpr (Subset.antisymm (fun x hx ↦
      (coe_affineSpan_affineRowLocus A b I ▸ SetLike.coe_subset_coe.mpr
        (affineSpan_mono ℝ hPsub)) hx)
      fun _ _ ↦ coe_affineSpan_eq_univ_of_affineDim_eq_n hfull hx₀P ▸ Set.mem_univ _)
  have hdim := affineDim_add_rank_eq_of_representsFace ⟨x₀, hx₀P⟩ hrep
  have hrk_I := rank_eq_of_mem_rankRefinedSimpleEnumerator hI
  rw [hfull] at hdim; omega

theorem ascent_superface_of_properAscent {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ) {p : EuclideanSpace ℝ (Fin n)}
    {seq : List (EuclideanSpace ℝ (Fin n))} (hseq : IsAlgTrace A b ℰ p seq)
    {s : ℕ} (hs1 : s + 1 < seq.length)
    (hasc : IsAscentStep A b ℰ p seq[s] seq[s + 1]) :
    ∃ G, IsProperNonemptyFace (polyhedronOfMatrix A b) G ∧
      minimalFace (polyhedronOfMatrix A b) seq[s] ⊂ G ∧
      minimalFace (polyhedronOfMatrix A b) seq[s + 1] ⊆ G := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  have hesP := IsAlgTrace.mem_polyhedron hℰ.1 hseq (Nat.lt_of_succ_lt hs1)
  have hes1P := IsAlgTrace.mem_polyhedron hℰ.1 hseq hs1
  obtain ⟨hKneP, hrk, I, hI_mem, hstep, _⟩ := algStep_ascent_witness hasc.1 (hseq.2.2.2 s hs1)
  have hesI : seq[s] ∈ affineRowLocus A b I := mem_affineRowLocus_iff.mpr fun _ hi ↦
    mem_pointActiveRows_iff.mp ((hℰ.1.spec_minimalFace hesP hKneP).1 I hI_mem hi)
  have hnot_sub := hℰ.2 _ ⟨hP.isFace_minimalFace hesP, minimalFace_nonempty _ seq[s], hKneP⟩
    ((claim_minimalFace_activeSystem A b hesP).1 ▸ hrk) I hI_mem
  let G := polyhedronOfMatrix A b ∩ affineRowLocus A b I
  have hGFace := isFace_inter_affineRowLocus A b I
  have hes1I : seq[s + 1] ∈ affineRowLocus A b I := by
    rw [← hstep, escStep_eq_escapeStep ⟨seq[s], hesI⟩ (coe_affineSpan_affineRowLocus A b I) hesI p]
    exact lineMap_affineHullProj_mem_affineRowLocus _ hesI
  have hKs_ne_G : minimalFace (polyhedronOfMatrix A b) seq[s] ≠ G := fun hEq ↦
    not_mem_minimalFace_of_isAscentStep hℰ.1 hseq hs1 hasc (Nat.lt_succ_self s) hs1
      (hEq ▸ ⟨hes1P, hes1I⟩)
  exact ⟨G, ⟨hGFace, ⟨seq[s], hesP, hesI⟩, fun hEq ↦ hnot_sub (hEq ▸ Set.inter_subset_right)⟩,
    (minimalFace_subset hGFace ⟨hesP, hesI⟩).ssubset_of_ne hKs_ne_G,
    minimalFace_subset hGFace ⟨hes1P, hes1I⟩⟩

theorem minimalFace_ne_polyhedron_of_algStep_next {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsC1EScheme A b ℰ) {p e₀ e₁ e₂ : EuclideanSpace ℝ (Fin n)}
    (he₀ : e₀ ∈ polyhedronOfMatrix A b) (hstep0 : algStep A b ℰ p e₀ = some e₁)
    (hstep1 : algStep A b ℰ p e₁ = some e₂) :
    minimalFace (polyhedronOfMatrix A b) e₁ ≠ polyhedronOfMatrix A b := fun hKP ↦ by
  have he₁ := algStep_mem_polyhedron hℰ he₀ hstep0
  have hprojP := eq_affineHullProj_of_step_to_intrinsicInterior hℰ he₀ hstep0 (isFace_self _) he₀
    (hKP ▸ (isConvexPolyhedron_polyhedronOfMatrix A b).mem_intrinsicInterior_minimalFace he₁)
  have hK1rep := (claim_minimalFace_activeSystem A b he₁).2.1; rw [hKP] at hK1rep
  have hesc1 : escStep A b (pointActiveRows A b e₁) e₁ p = e₁ := by
    rw [escStep_eq_escapeStep ⟨e₁, he₁⟩ (representsFace_iff.mp hK1rep)
      (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp hi) p, ← hprojP]; simp
  rw [algStep_eq_none_of_minimalFace_eq ℰ hesc1 hKP] at hstep1; cases hstep1

end VisitSetup

end Papers.arxiv_2302_09139
