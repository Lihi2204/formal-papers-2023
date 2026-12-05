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

public import Papers.arxiv_2302_09139.EscapeVisitPartitions

/-!
# Face Visit-Count Recursion (`eq:qm1p7`) and Facet Bound for Algorithm 1.1

Formalization of the recursive visit-count bound `\label{eq:qm1p7}` and facet visit-count bound
$i_F \le 2$ from Section 1 of Marc Stromberg, *A Class of Algorithms for Quadratic Minimization*
(`arXiv:2302.09139v1`, lines 370–381).

## Main declarations

- `visitCount_le_recursive_bound_of_properAscent`, `visitCount_le_recursive_bound`,
  `visitCount_le_recursive_bound_of_rankRefinedSimpleEnumerator`.
- `visitCount_le_two_of_isFacet_of_properAscent`, `visitCount_le_two_of_isFacet`,
  `visitCount_le_two_of_isFacet_of_rankRefinedSimpleEnumerator`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- Lines 370–381 and `\label{eq:qm1p7}`: `visitCount_le_recursive_bound_of_properAscent`,
  `visitCount_le_recursive_bound`, `visitCount_le_recursive_bound_of_rankRefinedSimpleEnumerator`,
  `visitCount_le_two_of_isFacet_of_properAscent`, `visitCount_le_two_of_isFacet`,
  `visitCount_le_two_of_isFacet_of_rankRefinedSimpleEnumerator`.
-/

public section

open Convex Matrix Set Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2302_09139

section VisitBounds

variable {m n : ℕ}

private lemma visitAscSet_step {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {k : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ codimFaces (polyhedronOfMatrix A b) k)
    {t : ℕ} (ht : t ∈ visitAscSet A b p seq F) :
    ∃ G : Set (EuclideanSpace ℝ (Fin n)),
      ∃ _ : t - 1 + 1 < seq.length,
        IsAscentStep A b ℰ p seq[t - 1] seq[t - 1 + 1] ∧
        G ∈ properSuperfacesAbove (polyhedronOfMatrix A b) k F ∧
        IsProperNonemptyFace G (prevFace A b seq t) ∧
        ¬ (F ⊆ prevFace A b seq t) ∧ ¬ (prevFace A b seq t ⊆ F) := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  obtain ⟨hFprop, hFcodim⟩ := hF
  have hFface : IsFace (polyhedronOfMatrix A b) F := hFprop.isFace
  obtain ⟨htExt, hnot_desc⟩ := mem_visitAscSet_iff.mp ht
  have hge2 := visitExtSet_two_le hℰ hseq hFface htExt
  obtain ⟨htV, _, hnot_sub⟩ := mem_visitExtSet_iff.mp htExt
  obtain ⟨ht_lt, hint⟩ := mem_visitTimeSet_iff.mp htV
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hesP := IsAlgTrace.mem_polyhedron hℰ.1 hseq (Nat.lt_of_succ_lt ht_lt)
  have hmin_s1 : minimalFace (polyhedronOfMatrix A b) seq[s + 1] = F :=
    ((hP.eq_minimalFace_iff_mem_intrinsicInterior hFface
      (IsAlgTrace.mem_polyhedron hℰ.1 hseq ht_lt)).mpr hint).symm
  rcases algStep_cases hesP (hseq.2.2.2 s ht_lt) with hdesc | hproj | hasc
  · exact False.elim (hnot_desc ⟨s, rfl, ht_lt, hdesc⟩)
  · exact False.elim (hnot_sub ⟨s, rfl, ht_lt, by rw [← hproj.2.2, hmin_s1]⟩)
  · have hnotF_rev : ¬ (minimalFace (polyhedronOfMatrix A b) seq[s] ⊆ F) :=
      fun hsub ↦ hnot_sub ⟨s, rfl, ht_lt, hsub⟩
    have hnotF : ¬ (F ⊆ minimalFace (polyhedronOfMatrix A b) seq[s]) := fun hsub ↦
      not_mem_minimalFace_of_isAscentStep hℰ.1 hseq ht_lt hasc (Nat.lt_succ_self s) ht_lt
        (hsub (intrinsicInterior_subset hint))
    obtain ⟨G, hG, hKs_G, hmin_G⟩ := ascent_superface_of_properAscent hℰ hseq ht_lt hasc
    rw [hmin_s1] at hmin_G
    have hFG_ne : F ≠ G := fun hEq ↦ hnotF_rev (hEq ▸ hKs_G.subset)
    have hdim_lt := affineDim_lt_of_subset_ne hP hFface hG.1 hFprop.nonempty hmin_G hFG_ne
    have hdim_le := affineDim_mono hG.isNonemptyFace.subset
    rw [faceCodim_def] at hFcodim; rw [prevFace_succ A b seq ht_lt]
    exact ⟨G, ht_lt, hasc, (mem_properSuperfacesAbove_iff hP).mpr
      ⟨hG.1, ⟨faceCodim G _, by rw [faceCodim_def]; omega, hG, rfl⟩,
        hmin_G.ssubset_of_ne hFG_ne⟩,
      ⟨isFace_of_subset (hP.isFace_minimalFace hesP) hG.1 hKs_G.subset,
        minimalFace_nonempty _ seq[s], hKs_G.ne⟩, hnotF, hnotF_rev⟩

private lemma visitAscSet_card_bound {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {k : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ codimFaces (polyhedronOfMatrix A b) k)
    {v : Set (EuclideanSpace ℝ (Fin n))} (hv : IsProperNonemptyFace F v) :
    ∃ gTot : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ t ∈ (visitAscSet A b p seq F : Set ℕ),
        gTot t ∈ properSuperfacesAbove (polyhedronOfMatrix A b) k F) ∧
      ∀ G ∈ properSuperfacesAbove (polyhedronOfMatrix A b) k F,
        ((visitAscSet A b p seq F).filter fun t ↦ gTot t = G).card ≤
          numProperFaces G - numProperSuperfacesIn F G - 1 ∧
        1 ≤ numProperFaces G - numProperSuperfacesIn F G := by
  classical
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  have hFface : IsFace (polyhedronOfMatrix A b) F := hF.1.isFace
  let gTot (t : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
    if ht : t ∈ visitAscSet A b p seq F then
      Classical.choose (visitAscSet_step hℰ hseq hF ht)
    else ∅
  have hgSpec {t : ℕ} (ht : t ∈ visitAscSet A b p seq F) :=
    Classical.choose_spec (visitAscSet_step hℰ hseq hF ht)
  have hgEq {t : ℕ} (ht : t ∈ visitAscSet A b p seq F) :
      gTot t = Classical.choose (visitAscSet_step hℰ hseq hF ht) := by
    simp only [gTot, ht, ↓reduceDIte]
  refine ⟨gTot, fun t ht ↦ ?_, fun G hG ↦ ?_⟩
  · simp only [Finset.mem_coe] at ht; rw [hgEq ht]; exact (hgSpec ht).2.2.1
  · let fiber := (visitAscSet A b p seq F).filter fun t ↦ gTot t = G
    let targetSet := {G₀ : Set (EuclideanSpace ℝ (Fin n)) |
      IsProperNonemptyFace G G₀ ∧ ¬ (F ⊆ G₀)}
    rw [mem_properSuperfacesAbove_iff hP] at hG
    obtain ⟨hG_face, _, hFG⟩ := hG; have hG_poly := hP.of_isFace hG_face
    have htarget_fin : targetSet.Finite := hG_poly.finite_faces.subset fun _ h ↦ h.1.isFace
    have hv_mem : v ∈ htarget_fin.toFinset := htarget_fin.mem_toFinset.mpr
      ⟨⟨hG_poly.isFace_trans (isFace_of_subset hFface hG_face hFG.subset) hv.isFace,
        hv.nonempty, fun hEq ↦ hFG.not_subset (hEq ▸ hv.isNonemptyFace.subset)⟩,
        fun hsub ↦ hv.ne (Subset.antisymm hv.isNonemptyFace.subset hsub)⟩
    have hmaps_target : ∀ t ∈ fiber, prevFace A b seq t ∈ htarget_fin.toFinset.erase v :=
      fun t ht ↦ by
        obtain ⟨ht_asc, hg_eq⟩ := Finset.mem_filter.mp ht
        have ⟨_, _, _, hKsProp, hnotF, hnotFrev⟩ := hgSpec ht_asc
        rw [hgEq ht_asc] at hg_eq
        refine Finset.mem_erase.mpr
          ⟨fun hEq ↦ hnotFrev (hEq ▸ hv.isNonemptyFace.subset), ?_⟩
        rw [Set.Finite.mem_toFinset]; dsimp only [targetSet, Set.mem_ofPred_eq]; rw [← hg_eq]
        exact ⟨hKsProp, hnotF⟩
    have hinj_prev : Set.InjOn (prevFace A b seq) fiber := fun t₁ ht₁ t₂ ht₂ heq ↦ by
      obtain ⟨ht₁_asc, _⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨ht₂_asc, _⟩ := Finset.mem_filter.mp ht₂
      have hge1 := visitExtSet_two_le hℰ hseq hFface (mem_visitAscSet_iff.mp ht₁_asc).1
      have hge2 := visitExtSet_two_le hℰ hseq hFface (mem_visitAscSet_iff.mp ht₂_asc).1
      obtain ⟨hs1, hasc1, _⟩ := hgSpec ht₁_asc
      obtain ⟨hs2, hasc2, _⟩ := hgSpec ht₂_asc
      rw [prevFace_eq A b seq (Nat.lt_of_succ_lt hs1),
        prevFace_eq A b seq (Nat.lt_of_succ_lt hs2)] at heq
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact not_mem_minimalFace_of_isAscentStep hℰ.1 hseq hs1 hasc1
          (by omega) (Nat.lt_of_succ_lt hs2) (heq ▸ mem_minimalFace _ seq[t₂ - 1])
      · exact not_mem_minimalFace_of_isAscentStep hℰ.1 hseq hs2 hasc2
          (by omega) (Nat.lt_of_succ_lt hs1) (heq.symm ▸ mem_minimalFace _ seq[t₁ - 1])
    have hcard_target : htarget_fin.toFinset.card =
        numProperFaces G - numProperSuperfacesIn F G := by
      have hall_fin : {G₀ | IsProperNonemptyFace G G₀}.Finite :=
        hG_poly.finite_faces.subset fun _ h ↦ h.isFace
      have hsub_fin : {G₀ | IsProperNonemptyFace G G₀ ∧ F ⊆ G₀}.Finite :=
        hall_fin.subset fun _ h ↦ h.1
      rw [show htarget_fin.toFinset = hall_fin.toFinset \ hsub_fin.toFinset by
          ext G₀; simp only [Set.Finite.mem_toFinset, Finset.mem_sdiff, targetSet,
            Set.mem_ofPred_eq]; tauto,
        Finset.card_sdiff_of_subset fun G₀ hG₀ ↦
          hall_fin.mem_toFinset.mpr (hsub_fin.mem_toFinset.mp hG₀).1,
        ← Set.ncard_eq_toFinset_card _ hall_fin, ← Set.ncard_eq_toFinset_card _ hsub_fin]; rfl
    refine ⟨(Finset.card_le_card_of_injOn (prevFace A b seq) hmaps_target hinj_prev).trans
      (by rw [Finset.card_erase_of_mem hv_mem, hcard_target]),
      hcard_target ▸ Finset.card_pos.mpr ⟨v, hv_mem⟩⟩

/-- **Recursive visit-count bound (`\label{eq:qm1p7}`, lines 379–381)** for proper ascent schemes:
for any proper face $F \in \Gamma_k$ ($k \ge 1$) of $\mathcal{P}$, the number $i_F$ of iterates in
$F^\circ$ satisfies the exact recursive bound over proper superfaces $G \in \bigcup_{j < k}
\Gamma_j$ with $F < G$. -/
theorem visitCount_le_recursive_bound_of_properAscent {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {k : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ codimFaces (polyhedronOfMatrix A b) k) :
    visitCount seq F ≤ 2 + ∑ G ∈ properSuperfacesAbove (polyhedronOfMatrix A b) k F,
      (numProperFaces G - numProperSuperfacesIn F G + visitCount seq G - 1) := by
  classical
  by_cases hprop : ∃ v, IsProperNonemptyFace F v
  · obtain ⟨v, hv⟩ := hprop
    let superfaces := properSuperfacesAbove (polyhedronOfMatrix A b) k F
    obtain ⟨hmaps_desc, hdesc_card⟩ := visitDescSet_card_bound hℰ hseq hF
    obtain ⟨gTot, hmaps_asc, hasc_card⟩ := visitAscSet_card_bound hℰ hseq hF hv
    have hsplit_ext : visitExtSet A b seq F ⊆
        visitDescSet A b p seq F ∪ visitAscSet A b p seq F := fun t ht ↦ by
      simp only [Finset.mem_union, mem_visitDescSet_iff, mem_visitAscSet_iff]
      by_cases hd : ∃ s, t = s + 1 ∧ ∃ hs : s + 1 < seq.length,
          IsDescentStep A b p seq[s] seq[s + 1]
      · exact Or.inl ⟨ht, hd⟩
      · exact Or.inr ⟨ht, hd⟩
    have hVext_le : (visitExtSet A b seq F).card ≤ ∑ G ∈ superfaces,
        (numProperFaces G - numProperSuperfacesIn F G + visitCount seq G - 1) := by
      calc (visitExtSet A b seq F).card
          ≤ (visitDescSet A b p seq F ∪ visitAscSet A b p seq F).card :=
              Finset.card_le_card hsplit_ext
        _ ≤ (visitDescSet A b p seq F).card + (visitAscSet A b p seq F).card :=
              Finset.card_union_le _ _
        _ = ∑ G ∈ superfaces,
              (((visitDescSet A b p seq F).filter fun t ↦ prevFace A b seq t = G).card +
                ((visitAscSet A b p seq F).filter fun t ↦ gTot t = G).card) := by
            rw [Finset.card_eq_sum_card_fiberwise hmaps_desc,
              Finset.card_eq_sum_card_fiberwise hmaps_asc, ← Finset.sum_add_distrib]
        _ ≤ _ := Finset.sum_le_sum fun G hG ↦ by
            have hd := hdesc_card G hG; obtain ⟨ha1, ha2⟩ := hasc_card G hG; omega
    calc visitCount seq F = (visitTimeSet seq F).card := visitCount_eq_card_visitTimeSet seq F
      _ ≤ 2 + (visitExtSet A b seq F).card :=
          visitTimeSet_card_le_two_add_visitExtSet hℰ hseq hF.1.isFace
      _ ≤ _ := by linarith
  · exact (visitCount_le_two_of_no_properFace hℰ hseq hF.1.isFace hprop).trans
      (Nat.le_add_right _ _)

/-- **Recursive visit-count bound (`\label{eq:qm1p7}`, lines 379–381)** for face-consistent
C1E schemes. -/
theorem visitCount_le_recursive_bound {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsFaceConsistentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {k : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ codimFaces (polyhedronOfMatrix A b) k) :
    visitCount seq F ≤ 2 + ∑ G ∈ properSuperfacesAbove (polyhedronOfMatrix A b) k F,
      (numProperFaces G - numProperSuperfacesIn F G + visitCount seq G - 1) :=
  visitCount_le_recursive_bound_of_properAscent hℰ.isProperAscentScheme hseq hF

/-- **Recursive visit-count bound (`\label{eq:qm1p7}`, lines 379–381)** for
`rankRefinedSimpleEnumerator` when $\dim(\mathcal{P}) = n$. -/
theorem visitCount_le_recursive_bound_of_rankRefinedSimpleEnumerator
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hfull : affineDim (polyhedronOfMatrix A b) = n)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b (rankRefinedSimpleEnumerator A b) p seq) {k : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : F ∈ codimFaces (polyhedronOfMatrix A b) k) :
    visitCount seq F ≤ 2 + ∑ G ∈ properSuperfacesAbove (polyhedronOfMatrix A b) k F,
      (numProperFaces G - numProperSuperfacesIn F G + visitCount seq G - 1) :=
  visitCount_le_recursive_bound_of_properAscent
    (isProperAscentScheme_rankRefinedSimpleEnumerator hfull) hseq hF

/-- **Facet visit-count bound (line 377)** for proper ascent schemes: for any facet
$F \in \Gamma_1$ of $\mathcal{P}$, $i_F \le 2$. -/
theorem visitCount_le_two_of_isFacet_of_properAscent {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsFacet (polyhedronOfMatrix A b) F) : visitCount seq F ≤ 2 := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  obtain ⟨hFface, hFne, hFneP, hFdim⟩ := isFacet_iff.mp hF
  have hrec := visitCount_le_recursive_bound_of_properAscent hℰ hseq
    (⟨⟨hFface, hFne, hFneP⟩, by rw [faceCodim_def]; omega⟩ : F ∈ codimFaces _ 1)
  rw [Finset.sum_eq_zero fun G hG ↦ False.elim (by
    rw [mem_properSuperfacesAbove_iff hP] at hG
    obtain ⟨_, ⟨j, hj, hGj⟩, _⟩ := hG
    rw [show j = 0 by omega, codimFaces_eq_empty_zero hP] at hGj; exact hGj), add_zero] at hrec
  exact hrec

/-- **Facet visit-count bound (line 377)** for face-consistent C1E schemes. -/
theorem visitCount_le_two_of_isFacet {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsFaceConsistentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsFacet (polyhedronOfMatrix A b) F) : visitCount seq F ≤ 2 :=
  visitCount_le_two_of_isFacet_of_properAscent hℰ.isProperAscentScheme hseq hF

/-- **Facet visit-count bound (line 377)** for `rankRefinedSimpleEnumerator` when
$\dim(\mathcal{P}) = n$. -/
theorem visitCount_le_two_of_isFacet_of_rankRefinedSimpleEnumerator
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hfull : affineDim (polyhedronOfMatrix A b) = n)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b (rankRefinedSimpleEnumerator A b) p seq)
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsFacet (polyhedronOfMatrix A b) F) :
    visitCount seq F ≤ 2 :=
  visitCount_le_two_of_isFacet_of_properAscent
    (isProperAscentScheme_rankRefinedSimpleEnumerator hfull) hseq hF

end VisitBounds

end Papers.arxiv_2302_09139
