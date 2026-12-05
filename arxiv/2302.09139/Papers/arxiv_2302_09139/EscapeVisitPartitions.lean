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

public import Papers.arxiv_2302_09139.EscapeVisitSetup

/-!
# Face-Visit Partitions and Descent Visit Bounds

Auxiliary time-index partitions (`visitTimeSet`, `visitExtSet`, `visitDescSet`, `visitAscSet`),
no-proper-subface bound (`visitCount_le_two_of_no_properFace`), base/projection collapse
(`visitTimeSet_card_le_two_add_visitExtSet`), and descent-step fiber bound
(`visitDescSet_card_bound`) for the visit-count recursion in Section 1 of Marc Stromberg,
*A Class of Algorithms for Quadratic Minimization* (`arXiv:2302.09139v1`, lines 370–381).

## Main declarations

- `visitExtSet`, `mem_visitExtSet_iff`, `visitDescSet`, `visitAscSet`, `mem_visitDescSet_iff`,
  `mem_visitAscSet_iff`, `prevFace`, `prevFace_succ`, `prevFace_eq`.
- `visitCount_le_two_of_no_properFace`, `visitTimeSet_card_le_two_add_visitExtSet`,
  `visitExtSet_two_le`, `visitDescSet_card_bound`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- Lines 370–381: visit-index partition and descent-fiber bounds feeding into `\label{eq:qm1p7}`.
-/

public section

open Convex Matrix Set Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2302_09139

section VisitPartitions

variable {m n : ℕ}

/-- External-entry visit indices in `visitTimeSet seq F`: iterates `t ≥ 2` (or `t = 1` when
$e^{(0)} \in F^\circ$) whose predecessor $e^{(t-1)}$ does not lie in $F$. -/
noncomputable def visitExtSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (seq : List (EuclideanSpace ℝ (Fin n))) (F : Set (EuclideanSpace ℝ (Fin n))) : Finset ℕ := by
  classical
  let V := visitTimeSet seq F
  exact V.filter fun t ↦
    ¬ (t = 0 ∨ (t = 1 ∧ 0 ∉ V)) ∧
      ¬ ∃ s, t = s + 1 ∧ ∃ hs : s + 1 < seq.length, minimalFace (polyhedronOfMatrix A b) seq[s] ⊆ F

theorem mem_visitExtSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {seq : List (EuclideanSpace ℝ (Fin n))} {F : Set (EuclideanSpace ℝ (Fin n))} {t : ℕ} :
    t ∈ visitExtSet A b seq F ↔
      t ∈ visitTimeSet seq F ∧
      ¬ (t = 0 ∨ (t = 1 ∧ 0 ∉ visitTimeSet seq F)) ∧
      ¬ ∃ s, t = s + 1 ∧ ∃ hs : s + 1 < seq.length,
        minimalFace (polyhedronOfMatrix A b) seq[s] ⊆ F := by
  classical
  simp [visitExtSet]

/-- External-entry indices of `F` reached via a descent step from a proper superface. -/
noncomputable def visitDescSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (seq : List (EuclideanSpace ℝ (Fin n)))
    (F : Set (EuclideanSpace ℝ (Fin n))) : Finset ℕ := by
  classical
  exact (visitExtSet A b seq F).filter fun t ↦
    ∃ s, t = s + 1 ∧ ∃ hs : s + 1 < seq.length, IsDescentStep A b p seq[s] seq[s + 1]

/-- External-entry indices of `F` reached via an ascent step. -/
noncomputable def visitAscSet (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (seq : List (EuclideanSpace ℝ (Fin n)))
    (F : Set (EuclideanSpace ℝ (Fin n))) : Finset ℕ := by
  classical
  exact (visitExtSet A b seq F).filter fun t ↦
    ¬ ∃ s, t = s + 1 ∧ ∃ hs : s + 1 < seq.length, IsDescentStep A b p seq[s] seq[s + 1]

theorem mem_visitDescSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    {F : Set (EuclideanSpace ℝ (Fin n))} {t : ℕ} :
    t ∈ visitDescSet A b p seq F ↔
      t ∈ visitExtSet A b seq F ∧
      ∃ s, t = s + 1 ∧ ∃ hs : s + 1 < seq.length, IsDescentStep A b p seq[s] seq[s + 1] := by
  classical
  simp [visitDescSet]

theorem mem_visitAscSet_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    {F : Set (EuclideanSpace ℝ (Fin n))} {t : ℕ} :
    t ∈ visitAscSet A b p seq F ↔
      t ∈ visitExtSet A b seq F ∧
      ¬ ∃ s, t = s + 1 ∧ ∃ hs : s + 1 < seq.length, IsDescentStep A b p seq[s] seq[s + 1] := by
  classical
  simp [visitAscSet]

/-- Minimal face containing the predecessor iterate $e^{(t-1)}$ of `seq` at step `t`. -/
noncomputable def prevFace (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (seq : List (EuclideanSpace ℝ (Fin n))) (t : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  minimalFace (polyhedronOfMatrix A b) (seq[t - 1]?.getD 0)

theorem prevFace_succ (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (seq : List (EuclideanSpace ℝ (Fin n))) {s : ℕ} (hs1 : s + 1 < seq.length) :
    prevFace A b seq (s + 1) = minimalFace (polyhedronOfMatrix A b) seq[s] := by
  simp [prevFace, List.getElem?_eq_getElem (Nat.lt_of_succ_lt hs1)]

theorem prevFace_eq (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (seq : List (EuclideanSpace ℝ (Fin n))) {t : ℕ} (ht : t - 1 < seq.length) :
    prevFace A b seq t = minimalFace (polyhedronOfMatrix A b) seq[t - 1] := by
  simp [prevFace, List.getElem?_eq_getElem ht]

theorem visitCount_le_two_of_no_properFace {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hFface : IsFace (polyhedronOfMatrix A b) F)
    (hprop : ¬ ∃ v, IsProperNonemptyFace F v) :
    visitCount seq F ≤ 2 := by
  classical
  rw [visitCount_eq_card_visitTimeSet]
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  let V := visitTimeSet seq F
  have hmin_eq {t : ℕ} (ht : t < seq.length) (hint : seq[t] ∈ intrinsicInterior ℝ F) :
      minimalFace (polyhedronOfMatrix A b) seq[t] = F :=
    ((hP.eq_minimalFace_iff_mem_intrinsicInterior hFface
      (IsAlgTrace.mem_polyhedron hℰ.1 hseq ht)).mpr hint).symm
  rcases V.eq_empty_or_nonempty with hVemp | hVne
  · change V.card ≤ 2; rw [hVemp, Finset.card_empty]; exact Nat.zero_le _
  · let t₀ := V.min' hVne
    obtain ⟨ht₀_lt, ht₀_int⟩ := mem_visitTimeSet_iff.mp (V.min'_mem hVne)
    have ht₀P := IsAlgTrace.mem_polyhedron hℰ.1 hseq ht₀_lt
    have hmin_t₀ := hmin_eq ht₀_lt ht₀_int
    have hV_sub : V ⊆ {t₀, t₀ + 1} := fun t ht ↦ by
      obtain ⟨ht_lt, ht_int⟩ := mem_visitTimeSet_iff.mp ht
      have ht₀_le := V.min'_le t ht; by_contra hnot
      have hlt1 : t₀ + 1 < t := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot; omega
      have ht₀1_lt : t₀ + 1 < seq.length := by omega
      rcases algStep_cases ht₀P (hseq.2.2.2 t₀ ht₀1_lt) with hdesc | hproj | hasc
      · obtain ⟨_, _, hssub⟩ := hdesc; rw [hmin_t₀] at hssub
        exact hprop ⟨_, isFace_of_subset (hP.isFace_minimalFace
          (IsAlgTrace.mem_polyhedron hℰ.1 hseq ht₀1_lt)) hFface hssub.subset,
          minimalFace_nonempty _ seq[t₀ + 1], hssub.ne⟩
      · have ht₀2_lt : (t₀ + 1) + 1 < seq.length := by omega
        have hno_self := (hproj.eq_affineHullProj_and_no_self_escape ht₀P).2
        rcases algStep_cases (IsAlgTrace.mem_polyhedron hℰ.1 hseq ht₀1_lt)
            (hseq.2.2.2 (t₀ + 1) ht₀2_lt) with hdesc1 | hproj1 | hasc1
        · exact absurd hdesc1.1 (by rw [hno_self]; exact hdesc1.2.1.symm)
        · exact absurd hproj1.1 (by rw [hno_self]; exact hproj1.2.1.symm)
        · have hnot_mem := not_mem_minimalFace_of_isAscentStep hℰ.1 hseq ht₀2_lt hasc1
            hlt1 ht_lt
          rw [hproj.2.2, hmin_t₀] at hnot_mem; exact hnot_mem (intrinsicInterior_subset ht_int)
      · have hnot_mem := not_mem_minimalFace_of_isAscentStep hℰ.1 hseq ht₀1_lt hasc
          (by omega) ht_lt
        rw [hmin_t₀] at hnot_mem; exact hnot_mem (intrinsicInterior_subset ht_int)
    exact (Finset.card_le_card hV_sub).trans ((Finset.card_insert_le _ _).trans (by simp))

theorem visitTimeSet_card_le_two_add_visitExtSet {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hFface : IsFace (polyhedronOfMatrix A b) F) :
    (visitTimeSet seq F).card ≤ 2 + (visitExtSet A b seq F).card := by
  classical
  let V := visitTimeSet seq F
  let isBase (t : ℕ) := t = 0 ∨ (t = 1 ∧ 0 ∉ V)
  let isProj (t : ℕ) :=
    ∃ s, t = s + 1 ∧ ∃ hs : s + 1 < seq.length,
      minimalFace (polyhedronOfMatrix A b) seq[s] ⊆ F
  let V_base := V.filter isBase
  let V_proj := V.filter isProj
  have hV_split : V ⊆ V_base ∪ V_proj ∪ visitExtSet A b seq F := fun t ht ↦ by
    simp only [V_base, V_proj, Finset.mem_union, Finset.mem_filter, mem_visitExtSet_iff]
    by_cases h1 : isBase t
    · exact Or.inl (Or.inl ⟨ht, h1⟩)
    · by_cases h2 : isProj t <;> [exact Or.inl (Or.inr ⟨ht, h2⟩); exact Or.inr ⟨ht, h1, h2⟩]
  have hVbase_le : V_base.card ≤ 1 := Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ by
    obtain ⟨ht1, h1⟩ := Finset.mem_filter.mp ht₁; obtain ⟨ht2, h2⟩ := Finset.mem_filter.mp ht₂
    rcases h1 with rfl | ⟨rfl, h0⟩ <;> rcases h2 with rfl | ⟨rfl, h0'⟩ <;>
      first | rfl | exact absurd ht1 h0' | exact absurd ht2 h0
  have hVproj_le : V_proj.card ≤ 1 := Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ by
    simp only [V_proj, V, Finset.mem_filter, mem_visitTimeSet_iff] at ht₁ ht₂
    obtain ⟨⟨_, hint₁⟩, s₁, rfl, hs₁, hsub₁⟩ := ht₁
    obtain ⟨⟨_, hint₂⟩, s₂, rfl, hs₂, hsub₂⟩ := ht₂
    have hp (s : ℕ) (hs : s + 1 < seq.length)
        (hsub : minimalFace (polyhedronOfMatrix A b) seq[s] ⊆ F)
        (hint : seq[s + 1] ∈ intrinsicInterior ℝ F) :=
      eq_affineHullProj_of_step_to_intrinsicInterior hℰ.1
        (IsAlgTrace.mem_polyhedron hℰ.1 hseq (Nat.lt_of_succ_lt hs)) (hseq.2.2.2 s hs)
        hFface (hsub (mem_minimalFace _ seq[s])) hint
    have heq₁ := hp s₁ hs₁ hsub₁ hint₁; have heq₂ := hp s₂ hs₂ hsub₂ hint₂
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (IsAlgTrace.strictAnti_norm_sub hℰ.1 hseq hlt hs₂).ne (by rw [heq₁, heq₂])
    · exact (IsAlgTrace.strictAnti_norm_sub hℰ.1 hseq hgt hs₁).ne (by rw [heq₁, heq₂])
  calc V.card ≤ (V_base ∪ V_proj ∪ visitExtSet A b seq F).card := Finset.card_le_card hV_split
    _ ≤ V_base.card + V_proj.card + (visitExtSet A b seq F).card := by
        linarith [Finset.card_union_le (V_base ∪ V_proj) (visitExtSet A b seq F),
          Finset.card_union_le V_base V_proj]
    _ ≤ 2 + (visitExtSet A b seq F).card := by linarith

theorem visitExtSet_two_le {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {F : Set (EuclideanSpace ℝ (Fin n))}
    (hFface : IsFace (polyhedronOfMatrix A b) F)
    {t : ℕ} (ht : t ∈ visitExtSet A b seq F) : 2 ≤ t := by
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  obtain ⟨htV, hnot_base, hnot_proj⟩ := mem_visitExtSet_iff.mp ht
  by_contra hlt; rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  · exact hnot_base (Or.inl rfl)
  · have h0V : 0 ∈ visitTimeSet seq F := by
      by_contra h0n; exact hnot_base (Or.inr ⟨rfl, h0n⟩)
    obtain ⟨h0_lt, h0_int⟩ := mem_visitTimeSet_iff.mp h0V
    have hmin0 : minimalFace (polyhedronOfMatrix A b) seq[0] = F :=
      ((hP.eq_minimalFace_iff_mem_intrinsicInterior hFface
        (IsAlgTrace.mem_polyhedron hℰ.1 hseq h0_lt)).mpr h0_int).symm
    exact hnot_proj ⟨0, rfl, (mem_visitTimeSet_iff.mp htV).1, hmin0.subset⟩

theorem visitDescSet_card_bound {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {ℰ : Set (EuclideanSpace ℝ (Fin n)) → List (Finset (Fin m))}
    (hℰ : IsProperAscentScheme A b ℰ)
    {p : EuclideanSpace ℝ (Fin n)} {seq : List (EuclideanSpace ℝ (Fin n))}
    (hseq : IsAlgTrace A b ℰ p seq) {k : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : F ∈ codimFaces (polyhedronOfMatrix A b) k) :
    (∀ t ∈ (visitDescSet A b p seq F : Set ℕ),
      prevFace A b seq t ∈ properSuperfacesAbove (polyhedronOfMatrix A b) k F) ∧
    ∀ G ∈ properSuperfacesAbove (polyhedronOfMatrix A b) k F,
      ((visitDescSet A b p seq F).filter fun t ↦ prevFace A b seq t = G).card ≤
        visitCount seq G := by
  classical
  have hP := isConvexPolyhedron_polyhedronOfMatrix A b
  obtain ⟨hFprop, hFcodim⟩ := hF
  have hFface : IsFace (polyhedronOfMatrix A b) F := hFprop.isFace
  refine ⟨fun t ht ↦ ?_, fun G _ ↦ ?_⟩
  · simp only [Finset.mem_coe, mem_visitDescSet_iff] at ht
    have hge2 := visitExtSet_two_le hℰ hseq hFface ht.1
    obtain ⟨htV, _, _⟩ := mem_visitExtSet_iff.mp ht.1
    obtain ⟨_, hint⟩ := mem_visitTimeSet_iff.mp htV
    obtain ⟨s, rfl, hs1, _, _, hssub⟩ := ht.2
    have hesP := IsAlgTrace.mem_polyhedron hℰ.1 hseq (Nat.lt_of_succ_lt hs1)
    have hmin_s1 : minimalFace (polyhedronOfMatrix A b) seq[s + 1] = F :=
      ((hP.eq_minimalFace_iff_mem_intrinsicInterior hFface
        (IsAlgTrace.mem_polyhedron hℰ.1 hseq hs1)).mpr hint).symm
    rw [hmin_s1] at hssub; obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
    have hKs_prop : IsProperNonemptyFace (polyhedronOfMatrix A b)
        (minimalFace (polyhedronOfMatrix A b) seq[u + 1]) :=
      ⟨hP.isFace_minimalFace hesP, minimalFace_nonempty _ seq[u + 1],
        minimalFace_ne_polyhedron_of_algStep_next hℰ.1 (IsAlgTrace.mem_polyhedron hℰ.1 hseq
          (by omega)) (hseq.2.2.2 u (by omega)) (hseq.2.2.2 (u + 1) hs1)⟩
    have hdim_lt := affineDim_lt_of_subset_ne hP hFface hKs_prop.isFace hFprop.nonempty
      hssub.subset hssub.ne
    have hdim_le := affineDim_mono hKs_prop.isNonemptyFace.subset
    rw [faceCodim_def] at hFcodim; rw [prevFace_succ A b seq hs1]
    exact (mem_properSuperfacesAbove_iff hP).mpr ⟨hKs_prop.isFace,
      ⟨faceCodim _ _, by rw [faceCodim_def]; omega, hKs_prop, rfl⟩, hssub⟩
  · have hinj : Set.InjOn (fun t ↦ t - 1)
        ((visitDescSet A b p seq F).filter fun t ↦ prevFace A b seq t = G) :=
      fun t₁ ht₁ t₂ ht₂ heq ↦ by
        obtain ⟨_, rfl, _⟩ := (mem_visitDescSet_iff.mp (Finset.mem_filter.mp ht₁).1).2
        obtain ⟨_, rfl, _⟩ := (mem_visitDescSet_iff.mp (Finset.mem_filter.mp ht₂).1).2
        dsimp only at heq; omega
    rw [visitCount_eq_card_visitTimeSet, ← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun s hs ↦ ?_
    rcases Finset.mem_image.mp hs with ⟨t, ht, rfl⟩
    obtain ⟨htD, hprevG⟩ := Finset.mem_filter.mp ht
    obtain ⟨_, s₀, rfl, hs1, _⟩ := mem_visitDescSet_iff.mp htD
    rw [prevFace_succ A b seq hs1] at hprevG
    exact mem_visitTimeSet_iff.mpr ⟨Nat.lt_of_succ_lt hs1,
      hprevG ▸ hP.mem_intrinsicInterior_minimalFace
        (IsAlgTrace.mem_polyhedron hℰ.1 hseq (Nat.lt_of_succ_lt hs1))⟩

end VisitPartitions

end Papers.arxiv_2302_09139
