module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03163.TriangleSchemes

import Papers.arxiv_2305_03163.AmalgamationProperties
import Papers.arxiv_2305_03163.BinaryExpSpaces

/-!
# Amalgamation Classes Associated to Homogeneous Isosceles-Free Spaces

This module formalizes the amalgamation-class characterization from Section 4 of Christian Bargetz,
Adam Bartoš, Wiesław Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces*
(`arXiv:2305.03163`, `main.tex`, lines 987–1048), together with
counterexamples demonstrating the necessity of finiteness and nonemptiness hypotheses, under
standard Lean axioms.

## Main declarations

- `triangle_unique_of_hereditary_AP`: uniqueness of the third side length of triangles in a
  hereditary class of isosceles-free spaces with the amalgamation property.
- `amalgamationClass_closure_eq_isInAge`, `amalgamationClass_limit_unique`,
  `isoscelesFree_amalgamation_class`, `amalgamationClass_closure_unique`: characterization of
  coherent isosceles-free classes, $\overline{\mathcal{F}} = \mathrm{Age}(X_{\mathcal{F}})$, and
  uniqueness of $\overline{\mathcal{F}}$ and $X_{\mathcal{F}}$.
- `exists_infinite_coherent_not_in_age`, `exists_empty_class_nonunique_hereditary_AP`:
  counterexamples demonstrating the necessity of the finite-class and nonemptiness hypotheses.

## Source correspondence

- `\label{thm:isosceles-free_amalgamation_class}` (`main.tex` lines 987–1048):
  `triangle_unique_of_hereditary_AP`, `amalgamationClass_closure_eq_isInAge`,
  `amalgamationClass_limit_unique`, `isoscelesFree_amalgamation_class`,
  `amalgamationClass_closure_unique`.

## Formalization Notes

- Statement discrepancies in `\label{thm:isosceles-free_amalgamation_class}` (`arXiv:2305.03163`,
  `main.tex` lines 987–1043):
  1. The proposition does not explicitly require members of $\mathcal{F}$ (or
     $\overline{\mathcal{F}}$) to be finite, whereas $\mathrm{Age}(X_{\mathcal{F}})$ (`main.tex`
     line 209) contains only finite spaces; without finiteness on $\mathcal{F}$, the subspaces of
     $2^{(\omega)}$ with binary norm $\sum_{n \in s} 2^n$ violate $\mathrm{Age}(X_{\mathcal{F}})
     \supseteq \mathcal{F}$ (`exists_infinite_coherent_not_in_age`).
  2. When $\mathcal{F} = \emptyset$, $\overline{\mathcal{F}}$ is not unique, as both $\emptyset$
     and $\mathrm{Age}(\emptyset)$ satisfy (1) (`exists_empty_class_nonunique_hereditary_AP`).
  Adding finite-class hypotheses on $\mathcal{F}, \overline{\mathcal{F}}$ and nonemptiness of
  $\mathcal{F}$ recovers the full equivalence and uniqueness claims.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

universe u v w

/-! ### Amalgamation closure equivalence, limit uniqueness, and counterexamples -/

section AmalgamationClassTheorem

@[ext] private structure SchemeSpace (R : Set ℝ) (t : R → R → R) : Type v where
  val : ULift.{v} R

@[instance_reducible]
private noncomputable def schemeMetricSpace (R : Set ℝ) (t : R → R → R)
    (ht_symm : ∀ p q : R, t p q = t q p) (ht_le : ∀ p q : R, (t p q : ℝ) ≤ p + q)
    (ht_diag : ∀ p : R, (t p p : ℝ) = 0) (ht_zero : ∀ p q : R, (t p q : ℝ) = 0 → p = q)
    (ht_inv : ∀ p q : R, t (t p q) q = p)
    (ht_coh : ∀ p q p' q' : R, t p q = t p' q' → t p p' = t q q') :
    MetricSpace (SchemeSpace.{v} R t) where
  dist x y := (t x.val.down y.val.down : ℝ)
  dist_self x := ht_diag x.val.down
  dist_comm x y := congrArg Subtype.val (ht_symm x.val.down y.val.down)
  dist_triangle x y z := by
    have hinv_l : ∀ a b : R, t a (t a b) = b := fun a b ↦
      ((ht_symm a (t a b)).trans (by rw [ht_symm a b])).trans (ht_inv b a)
    have hassoc : ∀ a b c : R, t a (t b c) = t (t a b) c := fun a b c ↦
      ht_coh a (t a b) (t b c) c ((hinv_l a b).trans (ht_inv b c).symm)
    rw [← show t (t x.val.down y.val.down) (t y.val.down z.val.down) = t x.val.down z.val.down by
      rw [← hassoc, hinv_l]]
    exact ht_le (t x.val.down y.val.down) (t y.val.down z.val.down)
  eq_of_dist_eq_zero {x y} hxy :=
    SchemeSpace.ext (ULift.down_injective (ht_zero x.val.down y.val.down hxy))

private lemma schemeMetricSpace_iso_hom (R : Set ℝ) (t : R → R → R)
    (ht_symm : ∀ p q : R, t p q = t q p) (ht_le : ∀ p q : R, (t p q : ℝ) ≤ p + q)
    (ht_diag : ∀ p : R, (t p p : ℝ) = 0) (ht_zero : ∀ p q : R, (t p q : ℝ) = 0 → p = q)
    (ht_inv : ∀ p q : R, t (t p q) q = p)
    (ht_coh : ∀ p q p' q' : R, t p q = t p' q' → t p p' = t q q') :
    let _ := schemeMetricSpace.{v} R t ht_symm ht_le ht_diag ht_zero ht_inv ht_coh
    IsIsoscelesFree (SchemeSpace.{v} R t) ∧ IsHomogeneousOfDegree (SchemeSpace.{v} R t) 1 := by
  let _ := schemeMetricSpace.{v} R t ht_symm ht_le ht_diag ht_zero ht_inv ht_coh
  refine ⟨⟨fun {x y z} hd ↦ SchemeSpace.ext (ULift.down_injective ?_)⟩,
    isHomogeneousOfDegree_one_iff.mpr fun x y ↦ ?_⟩
  · calc y.val.down = t (t y.val.down x.val.down) x.val.down := (ht_inv y.val.down x.val.down).symm
      _ = t (t x.val.down y.val.down) x.val.down := by rw [ht_symm y.val.down x.val.down]
      _ = t (t x.val.down z.val.down) x.val.down := by rw [Subtype.ext hd]
      _ = z.val.down := by rw [ht_symm x.val.down z.val.down, ht_inv]
  · let c : R := t x.val.down y.val.down
    have hinv_l : ∀ a b : R, t a (t a b) = b := fun a b ↦
      ((ht_symm a (t a b)).trans (by rw [ht_symm a b])).trans (ht_inv b a)
    have hassoc : ∀ a b d : R, t a (t b d) = t (t a b) d := fun a b d ↦
      ht_coh a (t a b) (t b d) d ((hinv_l a b).trans (ht_inv b d).symm)
    refine ⟨⟨⟨fun z ↦ ⟨⟨t z.val.down c⟩⟩, fun z ↦ ⟨⟨t z.val.down c⟩⟩,
        fun z ↦ SchemeSpace.ext (ULift.down_injective (ht_inv z.val.down c)),
        fun z ↦ SchemeSpace.ext (ULift.down_injective (ht_inv z.val.down c))⟩,
      Isometry.of_dist_eq fun u v ↦ ?_⟩,
      SchemeSpace.ext (ULift.down_injective (hinv_l x.val.down y.val.down))⟩
    change (t (t u.val.down c) (t v.val.down c) : ℝ) = (t u.val.down v.val.down : ℝ)
    congr 1; rw [← hassoc u.val.down c (t v.val.down c), ht_symm c (t v.val.down c), ht_inv]

/-- In a hereditary class `Fbar` of isosceles-free spaces with AP, two triangles in `Fbar` sharing
two side lengths `p` and `q` must have equal third side `r = r'`. -/
theorem triangle_unique_of_hereditary_AP
    {Fbar : ∀ (A : Type u) [MetricSpace A], Prop}
    (h_iso : ∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A)
    (h_hered : IsHereditary Fbar) (h_ap : HasAP Fbar)
    {p q r r' : ℝ} (hr : IsTriangle p q r) (hr' : IsTriangle p q r')
    (hT : Fbar (ULift.{u} (TriangleSpace p q r hr)))
    (hT' : Fbar (ULift.{u} (TriangleSpace p q r' hr'))) : r = r' := by
  have hp0 : IsTriangle p 0 p :=
    ⟨hr.1, le_rfl, hr.1, by linarith, by linarith [hr.1], by linarith⟩
  let φ₁ := uliftEmb.{u} (TriangleSpace.embedOfDist hp0 (TriangleSpace.dist_ptA_ptB hr)
    (dist_self _) (by rw [dist_comm]; simp))
  let φ₂ := uliftEmb.{u} (TriangleSpace.embedOfDist hp0 (TriangleSpace.dist_ptA_ptB hr')
    (dist_self _) (by rw [dist_comm]; simp))
  obtain ⟨Z, _, hZ, ψ₁, ψ₂, hcomm⟩ := h_ap _ (h_hered hT ⟨φ₁⟩) _ hT _ hT' φ₁ φ₂
  have _ := h_iso Z hZ
  have hA : ψ₁ ⟨TriangleSpace.ptA hr⟩ = ψ₂ ⟨TriangleSpace.ptA hr'⟩ :=
    DFunLike.congr_fun hcomm ⟨TriangleSpace.ptA hp0⟩
  have hB : ψ₁ ⟨TriangleSpace.ptB hr⟩ = ψ₂ ⟨TriangleSpace.ptB hr'⟩ :=
    DFunLike.congr_fun hcomm ⟨TriangleSpace.ptB hp0⟩
  have hC : ψ₁ ⟨TriangleSpace.ptC hr⟩ = ψ₂ ⟨TriangleSpace.ptC hr'⟩ :=
    IsIsoscelesFree.eq_of_dist_eq (x := ψ₁ ⟨TriangleSpace.ptA hr⟩) <| by
      rw [ψ₁.dist_eq, hA, ψ₂.dist_eq]
      change dist (TriangleSpace.ptA hr) (TriangleSpace.ptC hr) =
        dist (TriangleSpace.ptA hr') (TriangleSpace.ptC hr')
      simp
  calc r = dist (⟨TriangleSpace.ptB hr⟩ : ULift.{u} (TriangleSpace p q r hr))
        ⟨TriangleSpace.ptC hr⟩ := (TriangleSpace.dist_ptB_ptC hr).symm
    _ = dist (ψ₁ ⟨TriangleSpace.ptB hr⟩) (ψ₁ ⟨TriangleSpace.ptC hr⟩) := (ψ₁.dist_eq _ _).symm
    _ = dist (ψ₂ ⟨TriangleSpace.ptB hr'⟩) (ψ₂ ⟨TriangleSpace.ptC hr'⟩) := by rw [hB, hC]
    _ = r' := by rw [ψ₂.dist_eq]; exact TriangleSpace.dist_ptB_ptC hr'

private lemma scheme_eq_of_hereditary_AP
    {F Fbar : ∀ (A : Type u) [MetricSpace A], Prop}
    (h_ext : ∀ (A : Type u) [MetricSpace A], F A → Fbar A)
    (h_iso : ∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A)
    (h_hered : IsHereditary Fbar) (h_ap : HasAP Fbar)
    (h_dist : classDistSet Fbar = classDistSet F)
    (t : classDistSet F → classDistSet F → classDistSet F)
    (ht : ∀ p q : classDistSet F, ∃ h : IsTriangle (p : ℝ) q (t p q),
      ∃ (A : Type u) (_ : MetricSpace A), F A ∧
        Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t p q) h) A))
    {A : Type u} [MetricSpace A] (hA : Fbar A) (a b c : A) :
    ∃ (ha : dist a b ∈ classDistSet F) (hb : dist a c ∈ classDistSet F),
      (t ⟨dist a b, ha⟩ ⟨dist a c, hb⟩ : ℝ) = dist b c := by
  have ha : dist a b ∈ classDistSet F := h_dist ▸ dist_mem_class hA a b
  have hb : dist a c ∈ classDistSet F := h_dist ▸ dist_mem_class hA a c
  obtain ⟨ht_tri, B, _, hB, ⟨eB⟩⟩ := ht ⟨dist a b, ha⟩ ⟨dist a c, hb⟩
  exact ⟨ha, hb, triangle_unique_of_hereditary_AP h_iso h_hered h_ap ht_tri (isTriangle_dist a b c)
    (h_hered (h_ext B hB) ⟨eB.comp (uliftDownEmb _)⟩)
    (h_hered hA ⟨(TriangleSpace.embedOfDist (isTriangle_dist a b c)
      rfl rfl rfl).comp (uliftDownEmb _)⟩)⟩

private lemma one_to_two_core
    {F Fbar : ∀ (A : Type u) [MetricSpace A], Prop}
    (h_pair : ∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
      ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q)
    (h_ext : ∀ (A : Type u) [MetricSpace A], F A → Fbar A)
    (h_iso : ∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A)
    (h_hered : IsHereditary Fbar) (h_ap : HasAP Fbar)
    (h_dist : classDistSet Fbar = classDistSet F) :
    ∃ t : classDistSet F → classDistSet F → classDistSet F,
      (∀ p q : classDistSet F,
        (∃ h : IsTriangle (p : ℝ) q (t p q),
          ∃ (A : Type u) (_ : MetricSpace A), F A ∧
            Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t p q) h) A)) ∧
        ∀ r : classDistSet F, ∀ h : IsTriangle (p : ℝ) q r,
          (∃ (A : Type u) (_ : MetricSpace A), F A ∧
            Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q r h) A)) → r = t p q) ∧
      (∀ p q p' q' : classDistSet F, t p q = t p' q' → t p p' = t q q') := by
  classical
  have hex : ∀ p q : classDistSet F, ∃! r : classDistSet F, ∃ h : IsTriangle (p : ℝ) q r,
      ∃ (A : Type u) (_ : MetricSpace A), F A ∧
        Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q r h) A) := by
    intro p q; obtain ⟨A, _, hA, a, b, c, hab, hac⟩ := h_pair p.2 q.2
    have htri : IsTriangle (p : ℝ) q (dist b c) := hab ▸ hac ▸ isTriangle_dist a b c
    refine ⟨⟨dist b c, dist_mem_class hA b c⟩,
      ⟨htri, A, inferInstance, hA, ⟨TriangleSpace.embedOfDist htri hab hac rfl⟩⟩,
      fun r ⟨hr_tri, B, _, hB, ⟨eB⟩⟩ ↦ Subtype.ext (triangle_unique_of_hereditary_AP h_iso
        h_hered h_ap hr_tri htri (h_hered (h_ext B hB) ⟨eB.comp (uliftDownEmb _)⟩)
        (h_hered (h_ext A hA) ⟨(TriangleSpace.embedOfDist htri hab hac rfl).comp
          (uliftDownEmb _)⟩))⟩
  let t : classDistSet F → classDistSet F → classDistSet F := fun p q ↦ (hex p q).choose
  have ht_spec : ∀ p q : classDistSet F, ∃ h : IsTriangle (p : ℝ) q (t p q),
      ∃ (A : Type u) (_ : MetricSpace A), F A ∧
        Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t p q) h) A) :=
    fun p q ↦ (hex p q).choose_spec.1
  refine ⟨t, fun p q ↦ ⟨ht_spec p q, fun r h hr ↦ (hex p q).choose_spec.2 r ⟨h, hr⟩⟩,
    fun p q p' q' hteq ↦ ?_⟩
  let r : classDistSet F := t p q
  obtain ⟨ht1_tri, A₁, _, hA₁, ⟨e₁⟩⟩ := ht_spec p q
  obtain ⟨ht2_tri, A₂, _, hA₂, ⟨e₂⟩⟩ := ht_spec p' q'
  have ht2_tri' : IsTriangle (p' : ℝ) q' r := by
    change IsTriangle (p' : ℝ) q' (t p q); rw [hteq]; exact ht2_tri
  have hT₁ := h_hered (h_ext A₁ hA₁) ⟨e₁.comp (uliftDownEmb _)⟩
  have hT₂ := h_hered (h_ext A₂ hA₂)
    ⟨(TriangleSpace.embedOfDist ht2_tri' (a := e₂ (TriangleSpace.ptA ht2_tri))
      (b := e₂ (TriangleSpace.ptB ht2_tri)) (c := e₂ (TriangleSpace.ptC ht2_tri))
      (by rw [e₂.dist_eq, TriangleSpace.dist_ptA_ptB])
      (by rw [e₂.dist_eq, TriangleSpace.dist_ptA_ptC])
      (by rw [e₂.dist_eq, TriangleSpace.dist_ptB_ptC]; exact congrArg Subtype.val hteq.symm)).comp
        (uliftDownEmb _)⟩
  have h0rr : IsTriangle 0 (r : ℝ) r :=
    ⟨le_rfl, ht1_tri.2.2.1, ht1_tri.2.2.1, by linarith [ht1_tri.2.2.1], by linarith, by linarith⟩
  let φ₁ := uliftEmb.{u} (TriangleSpace.embedOfDist h0rr (dist_self (TriangleSpace.ptB ht1_tri))
    (TriangleSpace.dist_ptB_ptC ht1_tri) (TriangleSpace.dist_ptB_ptC ht1_tri))
  let φ₂ := uliftEmb.{u} (TriangleSpace.embedOfDist h0rr (dist_self (TriangleSpace.ptB ht2_tri'))
    (TriangleSpace.dist_ptB_ptC ht2_tri') (TriangleSpace.dist_ptB_ptC ht2_tri'))
  obtain ⟨Z, _, hZ, ψ₁, ψ₂, hcomm⟩ := h_ap _ (h_hered hT₁ ⟨φ₁⟩) _ hT₁ _ hT₂ φ₁ φ₂
  let a₁ : Z := ψ₁ ⟨TriangleSpace.ptA ht1_tri⟩; let a₂ : Z := ψ₂ ⟨TriangleSpace.ptA ht2_tri'⟩
  let b₀ : Z := ψ₁ ⟨TriangleSpace.ptB ht1_tri⟩; let c₀ : Z := ψ₁ ⟨TriangleSpace.ptC ht1_tri⟩
  have hb₀ : ψ₂ ⟨TriangleSpace.ptB ht2_tri'⟩ = b₀ :=
    (DFunLike.congr_fun hcomm ⟨TriangleSpace.ptA h0rr⟩).symm
  have hc₀ : ψ₂ ⟨TriangleSpace.ptC ht2_tri'⟩ = c₀ :=
    (DFunLike.congr_fun hcomm ⟨TriangleSpace.ptC h0rr⟩).symm
  obtain ⟨hbp1, hbp2, htp⟩ :=
    scheme_eq_of_hereditary_AP h_ext h_iso h_hered h_ap h_dist t ht_spec hZ b₀ a₁ a₂
  obtain ⟨hcq1, hcq2, htq⟩ :=
    scheme_eq_of_hereditary_AP h_ext h_iso h_hered h_ap h_dist t ht_spec hZ c₀ a₁ a₂
  have hba1 : dist b₀ a₁ = p := by rw [ψ₁.dist_eq, dist_comm]; exact TriangleSpace.dist_ptA_ptB _
  have hba2 : dist b₀ a₂ = p' := by
    rw [← hb₀, ψ₂.dist_eq, dist_comm]; exact TriangleSpace.dist_ptA_ptB _
  have hca1 : dist c₀ a₁ = q := by rw [ψ₁.dist_eq, dist_comm]; exact TriangleSpace.dist_ptA_ptC _
  have hca2 : dist c₀ a₂ = q' := by
    rw [← hc₀, ψ₂.dist_eq, dist_comm]; exact TriangleSpace.dist_ptA_ptC _
  apply Subtype.ext
  calc (t p p' : ℝ)
      = (t ⟨dist b₀ a₁, hbp1⟩ ⟨dist b₀ a₂, hbp2⟩ : ℝ) := by
          congr 1; exact congrArg₂ t (Subtype.ext hba1.symm) (Subtype.ext hba2.symm)
    _ = dist a₁ a₂ := htp
    _ = (t ⟨dist c₀ a₁, hcq1⟩ ⟨dist c₀ a₂, hcq2⟩ : ℝ) := htq.symm
    _ = (t q q' : ℝ) := by
          congr 1; exact congrArg₂ t (Subtype.ext hca1) (Subtype.ext hca2)

private lemma two_to_three
    {F : ∀ (A : Type u) [MetricSpace A], Prop}
    (h_fin : ∀ (A : Type u) [MetricSpace A], F A → Finite A)
    (h2 : ∃ t : classDistSet F → classDistSet F → classDistSet F,
      (∀ p q : classDistSet F,
        (∃ h : IsTriangle (p : ℝ) q (t p q),
          ∃ (A : Type u) (_ : MetricSpace A), F A ∧
            Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t p q) h) A)) ∧
        ∀ r : classDistSet F, ∀ h : IsTriangle (p : ℝ) q r,
          (∃ (A : Type u) (_ : MetricSpace A), F A ∧
            Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q r h) A)) → r = t p q) ∧
      (∀ p q p' q' : classDistSet F, t p q = t p' q' → t p p' = t q q')) :
    ∃ (X : Type v) (_ : MetricSpace X),
      IsHomogeneousOfDegree X 1 ∧ IsIsoscelesFree X ∧
        distSet X = classDistSet F ∧ ∀ (A : Type u) [MetricSpace A], F A → IsInAge X A := by
  obtain ⟨t, ht_tri, ht_coh⟩ := h2
  have ht_le : ∀ p q : classDistSet F, (t p q : ℝ) ≤ p + q := fun p q ↦
    (ht_tri p q).1.choose.2.2.2.2.2
  have ht_symm : ∀ p q : classDistSet F, t p q = t q p := fun p q ↦ by
    obtain ⟨h_pq, A, _, hA, ⟨e⟩⟩ := (ht_tri p q).1
    exact (ht_tri q p).2 (t p q) h_pq.swap₁₂ ⟨A, inferInstance, hA,
      ⟨TriangleSpace.embedOfDist h_pq.swap₁₂
        ((e.dist_eq _ _).trans (TriangleSpace.dist_ptA_ptC h_pq))
        ((e.dist_eq _ _).trans (TriangleSpace.dist_ptA_ptB h_pq))
        ((e.dist_eq _ _).trans (by rw [dist_comm]; exact TriangleSpace.dist_ptB_ptC h_pq))⟩⟩
  have ht_inv : ∀ p q : classDistSet F, t (t p q) q = p := fun p q ↦ by
    obtain ⟨h_pq, A, _, hA, ⟨e⟩⟩ := (ht_tri p q).1
    have h_sw : IsTriangle (t p q : ℝ) q p :=
      ⟨h_pq.2.2.1, h_pq.2.1, h_pq.1, by linarith [h_pq.2.2.2.2.2],
        by linarith [h_pq.2.2.2.2.1], by linarith [h_pq.2.2.2.1]⟩
    exact ((ht_tri (t p q) q).2 p h_sw ⟨A, inferInstance, hA,
      ⟨TriangleSpace.embedOfDist h_sw
        ((e.dist_eq _ _).trans (by rw [dist_comm]; exact TriangleSpace.dist_ptB_ptC h_pq))
        ((e.dist_eq _ _).trans (by rw [dist_comm]; exact TriangleSpace.dist_ptA_ptC h_pq))
        ((e.dist_eq _ _).trans (by rw [dist_comm]; exact TriangleSpace.dist_ptA_ptB h_pq))⟩⟩).symm
  have ht_diag : ∀ p : classDistSet F, (t p p : ℝ) = 0 := fun p ↦ by
    obtain ⟨A, _, hA, hrA⟩ := mem_classDistSet.mp p.2
    obtain ⟨x, y, hxy⟩ := mem_distSet.mp hrA
    have hpp0 : IsTriangle (p : ℝ) p 0 :=
      ⟨nonneg_of_mem_classDistSet p.2, nonneg_of_mem_classDistSet p.2, le_rfl,
        by linarith [nonneg_of_mem_classDistSet p.2],
        by linarith [nonneg_of_mem_classDistSet p.2],
        by linarith [nonneg_of_mem_classDistSet p.2]⟩
    exact congrArg Subtype.val ((ht_tri p p).2 ⟨0, dist_self y ▸ dist_mem_class hA y y⟩ hpp0
      ⟨A, inferInstance, hA, ⟨TriangleSpace.embedOfDist hpp0 hxy hxy (dist_self y)⟩⟩).symm
  have ht_zero : ∀ p q : classDistSet F, (t p q : ℝ) = 0 → p = q := fun p q h0 ↦ by
    have htri := (ht_tri p q).1.choose
    exact Subtype.ext (by linarith [h0, htri.2.2.2.1, htri.2.2.2.2.1])
  let _ := schemeMetricSpace.{v} (classDistSet F) t ht_symm ht_le ht_diag ht_zero ht_inv ht_coh
  obtain ⟨hiso, hhom⟩ := schemeMetricSpace_iso_hom.{v} (classDistSet F) t
    ht_symm ht_le ht_diag ht_zero ht_inv ht_coh
  refine ⟨SchemeSpace.{v} (classDistSet F) t, inferInstance, hhom, hiso, ?_, fun A _ hA ↦
    ⟨h_fin A hA, ?_⟩⟩
  · ext r; rw [mem_distSet]
    refine ⟨fun ⟨x, y, h⟩ ↦ h ▸ (t x.val.down y.val.down).2, fun hr ↦ ?_⟩
    obtain ⟨B, _, hB, hrB⟩ := mem_classDistSet.mp hr
    obtain ⟨b₁, b₂, hb⟩ := mem_distSet.mp hrB
    have h0 : (0 : ℝ) ∈ classDistSet F := dist_self b₁ ▸ dist_mem_class hB b₁ b₁
    have h0rr : IsTriangle 0 r r :=
      ⟨le_rfl, nonneg_of_mem_classDistSet hr, nonneg_of_mem_classDistSet hr,
        by linarith [nonneg_of_mem_classDistSet hr], by linarith, by linarith⟩
    exact ⟨⟨⟨⟨0, h0⟩⟩⟩, ⟨⟨⟨r, hr⟩⟩⟩, congrArg Subtype.val ((ht_tri ⟨0, h0⟩ ⟨r, hr⟩).2 ⟨r, hr⟩ h0rr
      ⟨B, inferInstance, hB, ⟨TriangleSpace.embedOfDist h0rr (dist_self b₁) hb hb⟩⟩).symm⟩
  · rcases isEmpty_or_nonempty A with hA_empty | hne
    · exact ⟨⟨fun a ↦ hA_empty.elim a, Isometry.of_dist_eq fun a ↦ hA_empty.elim a⟩⟩
    · obtain ⟨a₀⟩ := hne
      refine ⟨⟨fun a ↦ ⟨⟨⟨dist a₀ a, dist_mem_class hA a₀ a⟩⟩⟩, Isometry.of_dist_eq fun a b ↦ ?_⟩⟩
      exact congrArg Subtype.val ((ht_tri ⟨dist a₀ a, dist_mem_class hA a₀ a⟩
        ⟨dist a₀ b, dist_mem_class hA a₀ b⟩).2 ⟨dist a b, dist_mem_class hA a b⟩
        (isTriangle_dist a₀ a b) ⟨A, inferInstance, hA,
          ⟨TriangleSpace.embedOfDist (isTriangle_dist a₀ a b) rfl rfl rfl⟩⟩).symm

private lemma exists_scheme_of_limit
    {F : ∀ (A : Type u) [MetricSpace A], Prop}
    {X : Type v} [MetricSpace X] [IsIsoscelesFree X] (hX1 : IsHomogeneousOfDegree X 1)
    (hX_dist : distSet X = classDistSet F)
    (hX_age : ∀ (A : Type u) [MetricSpace A], F A → IsInAge X A)
    (h_pair : ∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
      ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q) :
    ∃ t : classDistSet F → classDistSet F → classDistSet F,
      (∀ p q : classDistSet F, ∃ h : IsTriangle (p : ℝ) q (t p q),
        ∃ (A : Type u) (_ : MetricSpace A), F A ∧
          Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t p q) h) A)) ∧
      (∀ (a b c : X), ∃ (ha : dist a b ∈ classDistSet F) (hb : dist a c ∈ classDistSet F),
        (t ⟨dist a b, ha⟩ ⟨dist a c, hb⟩ : ℝ) = dist b c) := by
  classical
  have hex : ∀ p q : classDistSet F, ∃ r : classDistSet F,
      (∃ h : IsTriangle (p : ℝ) q r, ∃ (A : Type u) (_ : MetricSpace A), F A ∧
        Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q r h) A)) ∧
      (∀ a b c : X, dist a b = p → dist a c = q → dist b c = r) := by
    intro p q; obtain ⟨A, _, hA, a₀, b₀, c₀, hab, hac⟩ := h_pair p.2 q.2
    obtain ⟨_, ⟨eA⟩⟩ := hX_age A hA
    have hpX : (p : ℝ) ∈ distSet X := hX_dist.symm ▸ p.2
    have hqX : (q : ℝ) ∈ distSet X := hX_dist.symm ▸ q.2
    obtain ⟨r, ⟨hr_mem, hr_all⟩, _⟩ :=
      existsUnique_third_dist_of_homogeneous_isoscelesFree hX1 hpX hqX
    have hr_bc : dist b₀ c₀ = r := by
      have h1 := hr_all (eA a₀) (eA b₀) (eA c₀) (by rw [eA.dist_eq, hab])
        (by rw [eA.dist_eq, hac])
      rwa [eA.dist_eq] at h1
    have htri : IsTriangle (p : ℝ) q r := hab ▸ hac ▸ hr_bc ▸ isTriangle_dist a₀ b₀ c₀
    exact ⟨⟨r, hX_dist ▸ hr_mem⟩,
      ⟨htri, A, inferInstance, hA, ⟨TriangleSpace.embedOfDist htri hab hac hr_bc⟩⟩, hr_all⟩
  let t : classDistSet F → classDistSet F → classDistSet F := fun p q ↦ (hex p q).choose
  refine ⟨t, fun p q ↦ (hex p q).choose_spec.1, fun a b c ↦ ?_⟩
  have ha : dist a b ∈ classDistSet F := hX_dist ▸ dist_mem_distSet a b
  have hb : dist a c ∈ classDistSet F := hX_dist ▸ dist_mem_distSet a c
  exact ⟨ha, hb, ((hex ⟨dist a b, ha⟩ ⟨dist a c, hb⟩).choose_spec.2 a b c rfl rfl).symm⟩

private lemma finite_scheme_mem_closure
    {F Fbar : ∀ (A : Type u) [MetricSpace A], Prop}
    (h_ne : ∃ (A : Type u) (_ : MetricSpace A), F A)
    (h_ext : ∀ (A : Type u) [MetricSpace A], F A → Fbar A)
    (h_iso : ∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A)
    (h_hered : IsHereditary Fbar) (h_ap : HasAP Fbar)
    (h_dist : classDistSet Fbar = classDistSet F)
    (t : classDistSet F → classDistSet F → classDistSet F)
    (ht : ∀ p q : classDistSet F, ∃ h : IsTriangle (p : ℝ) q (t p q),
      ∃ (A : Type u) (_ : MetricSpace A), F A ∧
        Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t p q) h) A))
    {A : Type u} [MetricSpace A] (hA_fin : Finite A) (hA_dist : distSet A ⊆ classDistSet F)
    (hA_scheme : ∀ a b c : A, ∃ (ha : dist a b ∈ classDistSet F)
      (hb : dist a c ∈ classDistSet F), (t ⟨dist a b, ha⟩ ⟨dist a c, hb⟩ : ℝ) = dist b c) :
    Fbar A := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  suffices h : ∀ (n : ℕ) (A : Type u) [MetricSpace A] [Fintype A],
      Fintype.card A = n → distSet A ⊆ classDistSet F →
      (∀ a b c : A, ∃ (ha : dist a b ∈ classDistSet F) (hb : dist a c ∈ classDistSet F),
        (t ⟨dist a b, ha⟩ ⟨dist a c, hb⟩ : ℝ) = dist b c) → Fbar A from
    h (Fintype.card A) A rfl hA_dist hA_scheme
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro A _ _ hn hdist hsch
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hA_empty : IsEmpty A := Fintype.card_eq_zero_iff.mp (by omega)
    obtain ⟨A₀, _, hA₀⟩ := h_ne
    exact h_hered (h_ext A₀ hA₀)
      ⟨⟨fun a ↦ hA_empty.elim a, Isometry.of_dist_eq fun a ↦ hA_empty.elim a⟩⟩
  · obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
    have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨B, _, hB, hrB⟩ := mem_classDistSet.mp (hdist (dist_self a ▸ dist_mem_distSet a a))
    obtain ⟨x, _, _⟩ := mem_distSet.mp hrB
    exact h_hered (h_ext B hB) ⟨⟨fun _ ↦ x, Isometry.of_dist_eq fun u v ↦ by
      rw [Subsingleton.elim u v, dist_self, dist_self]⟩⟩
  · by_cases hn2_eq : n = 2
    · obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp
        (show (Finset.univ : Finset A).card = 2 by rw [Finset.card_univ, hn, hn2_eq])
      obtain ⟨B, _, hB, hrB⟩ := mem_classDistSet.mp (hdist (dist_mem_distSet a b))
      obtain ⟨x, y, hxy⟩ := mem_distSet.mp hrB
      refine h_hered (h_ext B hB) ⟨⟨fun z ↦ if z = a then x else y,
        Isometry.of_dist_eq fun u v ↦ ?_⟩⟩
      have hcov : ∀ z : A, z = a ∨ z = b := fun z ↦ by simpa [huniv] using Finset.mem_univ z
      rcases hcov u with rfl | rfl <;> rcases hcov v with rfl | rfl <;>
        simp [hab.symm, hxy, dist_comm]
    · obtain ⟨x⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
      obtain ⟨y, hy⟩ : (Finset.univ.erase x : Finset A).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
        omega
      have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
      obtain ⟨b, hb⟩ : ((Finset.univ.erase x).erase y : Finset A).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hy,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega
      have hby : b ≠ y := (Finset.mem_erase.mp hb).1
      have hbx : b ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      let hsub : ∀ p : A, Fbar {z : A // z ≠ p} := fun p ↦ ih _ (hn ▸
        Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.coe_injective
          (by rintro ⟨⟨_, hne⟩, rfl⟩; exact hne rfl)) _ rfl
        (fun r hr ↦ by
          obtain ⟨u, v, rfl⟩ := mem_distSet.mp hr; exact hdist (dist_mem_distSet u.1 v.1))
        (fun u v w ↦ hsch u.1 v.1 w.1)
      let A₁ := {z : A // z ≠ y}; let A₂ := {z : A // z ≠ x}; let A₀ := {z : A // z ≠ x ∧ z ≠ y}
      have hA₁ : Fbar A₁ := hsub y; have hA₂ : Fbar A₂ := hsub x
      let φ₁ : IsometryEmbedding A₀ A₁ := ⟨fun z ↦ ⟨z.1, z.2.2⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
      let φ₂ : IsometryEmbedding A₀ A₂ := ⟨fun z ↦ ⟨z.1, z.2.1⟩, Isometry.of_dist_eq fun _ _ ↦ rfl⟩
      obtain ⟨Z, _, hZ, ψ₁, ψ₂, hcomm⟩ := h_ap A₀ (h_hered hA₁ ⟨φ₁⟩) A₁ hA₁ A₂ hA₂ φ₁ φ₂
      let ι : A → Z := fun z ↦ if hz : z ≠ y then ψ₁ ⟨z, hz⟩ else ψ₂ ⟨y, hyx⟩
      refine h_hered hZ ⟨⟨ι, Isometry.of_dist_eq fun u v ↦ ?_⟩⟩
      have h_cross : ∀ w : A, ∀ hwy : w ≠ y, dist (ψ₁ ⟨w, hwy⟩) (ψ₂ ⟨y, hyx⟩) = dist w y := by
        intro w hwy; by_cases hwx : w = x
        · subst hwx
          have hb_eq : ψ₁ ⟨b, hby⟩ = ψ₂ ⟨b, hbx⟩ := DFunLike.congr_fun hcomm ⟨b, hbx, hby⟩
          obtain ⟨h1, h2, htZ⟩ := scheme_eq_of_hereditary_AP h_ext h_iso h_hered h_ap h_dist t ht
            hZ (ψ₁ ⟨b, hby⟩) (ψ₁ ⟨w, hwy⟩) (ψ₂ ⟨y, hyx⟩)
          obtain ⟨h1', h2', htA⟩ := hsch b w y
          have hd2 : dist (ψ₁ ⟨b, hby⟩) (ψ₂ ⟨y, hyx⟩) = dist b y := by
            rw [hb_eq, ψ₂.dist_eq]; rfl
          calc dist (ψ₁ ⟨w, hwy⟩) (ψ₂ ⟨y, hyx⟩)
              = (t ⟨dist (ψ₁ ⟨b, hby⟩) (ψ₁ ⟨w, hwy⟩), h1⟩
                  ⟨dist (ψ₁ ⟨b, hby⟩) (ψ₂ ⟨y, hyx⟩), h2⟩ : ℝ) := htZ.symm
            _ = (t ⟨dist b w, h1'⟩ ⟨dist b y, h2'⟩ : ℝ) := by
                congr 1; exact congrArg₂ t (Subtype.ext (ψ₁.dist_eq _ _)) (Subtype.ext hd2)
            _ = dist w y := htA
        · have hw_eq : ψ₁ ⟨w, hwy⟩ = ψ₂ ⟨w, hwx⟩ := DFunLike.congr_fun hcomm ⟨w, hwx, hwy⟩
          rw [hw_eq]; exact ψ₂.dist_eq ⟨w, hwx⟩ ⟨y, hyx⟩
      dsimp only [ι]; split_ifs with hu hv hv
      · exact ψ₁.dist_eq ⟨u, hu⟩ ⟨v, hv⟩
      · obtain rfl := not_not.mp hv; exact h_cross u hu
      · obtain rfl := not_not.mp hu; rw [dist_comm, h_cross v hv, dist_comm]
      · obtain rfl := not_not.mp hu; obtain rfl := not_not.mp hv; simp

/-- Uniqueness and identification of the amalgamation closure: any hereditary class `Fbar` of finite
isosceles-free spaces extending `F` with AP and the same distance set equals `IsInAge X`. -/
theorem amalgamationClass_closure_eq_isInAge
    (F : ∀ (A : Type u) [MetricSpace A], Prop)
    (h_ne : ∃ (A : Type u) (_ : MetricSpace A), F A)
    (h_pair : ∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
      ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q)
    {Fbar : ∀ (A : Type u) [MetricSpace A], Prop}
    (h_ext : ∀ (A : Type u) [MetricSpace A], F A → Fbar A)
    (h_fin : ∀ (A : Type u) [MetricSpace A], Fbar A → Finite A)
    (h_iso : ∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A)
    (h_hered : IsHereditary Fbar) (h_ap : HasAP Fbar)
    (h_dist : classDistSet Fbar = classDistSet F)
    {X : Type v} [MetricSpace X] [IsIsoscelesFree X] (hX1 : IsHomogeneousOfDegree X 1)
    (hX_dist : distSet X = classDistSet F)
    (hX_age : ∀ (A : Type u) [MetricSpace A], F A → IsInAge X A) :
    Fbar = IsInAge.{u, v} X := by
  classical
  obtain ⟨t, ht_tri, ht_X⟩ := exists_scheme_of_limit hX1 hX_dist hX_age h_pair
  funext A mA; apply propext; constructor
  · intro hA; refine ⟨h_fin A hA, ?_⟩
    rcases isEmpty_or_nonempty A with hA_empty | hne
    · exact ⟨⟨fun a ↦ hA_empty.elim a, Isometry.of_dist_eq fun a ↦ hA_empty.elim a⟩⟩
    · obtain ⟨a₀⟩ := hne
      obtain ⟨x₀, _, _⟩ := mem_distSet.mp
        (hX_dist ▸ h_dist ▸ dist_self a₀ ▸ dist_mem_class hA a₀ a₀ : (0 : ℝ) ∈ distSet X)
      let eqv := Equiv.ofBijective (distMap x₀)
        (homogeneous_isoscelesFree_iff_bijective_distMap_evalMap.mp ⟨hX1, ‹_›⟩ x₀).1
      let f : A → X := fun a ↦ eqv.symm ⟨dist a₀ a, hX_dist ▸ h_dist ▸ dist_mem_class hA a₀ a⟩
      have hf : ∀ a : A, dist x₀ (f a) = dist a₀ a := fun a ↦ by
        rw [dist_comm x₀]; exact congrArg Subtype.val (eqv.apply_symm_apply _)
      refine ⟨⟨f, Isometry.of_dist_eq fun a b ↦ ?_⟩⟩
      obtain ⟨haX, hbX, htX⟩ := ht_X x₀ (f a) (f b)
      obtain ⟨haA, hbA, htA⟩ :=
        scheme_eq_of_hereditary_AP h_ext h_iso h_hered h_ap h_dist t ht_tri hA a₀ a b
      calc dist (f a) (f b) = (t ⟨dist x₀ (f a), haX⟩ ⟨dist x₀ (f b), hbX⟩ : ℝ) := htX.symm
        _ = (t ⟨dist a₀ a, haA⟩ ⟨dist a₀ b, hbA⟩ : ℝ) := by
            congr 1; exact congrArg₂ t (Subtype.ext (hf a)) (Subtype.ext (hf b))
        _ = dist a b := htA
  · rintro ⟨hA_fin, ⟨e⟩⟩
    refine finite_scheme_mem_closure h_ne h_ext h_iso h_hered h_ap h_dist t ht_tri hA_fin
      (fun r hr ↦ by obtain ⟨a, b, rfl⟩ := mem_distSet.mp hr; exact hX_dist ▸
        (e.dist_eq a b ▸ dist_mem_distSet (e a) (e b))) fun a b c ↦ ?_
    obtain ⟨ha, hb, ht_eq⟩ := ht_X (e a) (e b) (e c)
    refine ⟨e.dist_eq a b ▸ ha, e.dist_eq a c ▸ hb, ?_⟩
    calc (t ⟨dist a b, e.dist_eq a b ▸ ha⟩ ⟨dist a c, e.dist_eq a c ▸ hb⟩ : ℝ)
        = (t ⟨dist (e a) (e b), ha⟩ ⟨dist (e a) (e c), hb⟩ : ℝ) := by
          congr 1; exact congrArg₂ t (Subtype.ext (e.dist_eq a b).symm)
            (Subtype.ext (e.dist_eq a c).symm)
      _ = dist (e b) (e c) := ht_eq
      _ = dist b c := e.dist_eq b c

/-- Uniqueness of the homogeneous isosceles-free limit space `X_F` up to bijective isometry. -/
theorem amalgamationClass_limit_unique
    (F : ∀ (A : Type u) [MetricSpace A], Prop)
    (h_pair : ∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
      ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q)
    {X₁ : Type v} [MetricSpace X₁] [IsIsoscelesFree X₁] (h1₁ : IsHomogeneousOfDegree X₁ 1)
    (h_dist₁ : distSet X₁ = classDistSet F)
    (h_age₁ : ∀ (A : Type u) [MetricSpace A], F A → IsInAge X₁ A)
    {X₂ : Type w} [MetricSpace X₂] [IsIsoscelesFree X₂] (h1₂ : IsHomogeneousOfDegree X₂ 1)
    (h_dist₂ : distSet X₂ = classDistSet F)
    (h_age₂ : ∀ (A : Type u) [MetricSpace A], F A → IsInAge X₂ A) :
    Nonempty (X₁ ≃ᵢ X₂) := by
  classical
  rcases isEmpty_or_nonempty X₁ with hX₁_empty | hX₁_ne
  · have hX₂_empty : IsEmpty X₂ := by
      by_contra hne; rw [not_isEmpty_iff] at hne; obtain ⟨y₀⟩ := hne
      have h0 : (0 : ℝ) ∈ distSet X₁ := h_dist₁.trans h_dist₂.symm ▸ @zero_mem_distSet X₂ _ ⟨y₀⟩
      obtain ⟨x, _, _⟩ := mem_distSet.mp h0
      exact hX₁_empty.elim x
    exact ⟨⟨Equiv.equivOfIsEmpty X₁ X₂, Isometry.of_dist_eq fun x ↦ hX₁_empty.elim x⟩⟩
  · obtain ⟨x₀⟩ := hX₁_ne
    have h0 : (0 : ℝ) ∈ distSet X₂ := h_dist₂.trans h_dist₁.symm ▸ @zero_mem_distSet X₁ _ ⟨x₀⟩
    obtain ⟨y₀, _, _⟩ := mem_distSet.mp h0
    let eqv₁ := Equiv.ofBijective (distMap x₀)
      (homogeneous_isoscelesFree_iff_bijective_distMap_evalMap.mp ⟨h1₁, ‹_›⟩ x₀).1
    let eqv₂ := Equiv.ofBijective (distMap y₀)
      (homogeneous_isoscelesFree_iff_bijective_distMap_evalMap.mp ⟨h1₂, ‹_›⟩ y₀).1
    let eDist : distSet X₁ ≃ distSet X₂ :=
      ⟨fun r ↦ ⟨r.1, by rw [h_dist₂, ← h_dist₁]; exact r.2⟩,
       fun r ↦ ⟨r.1, by rw [h_dist₁, ← h_dist₂]; exact r.2⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
    let e : X₁ ≃ X₂ := (eqv₁.trans eDist).trans eqv₂.symm
    have he : ∀ x : X₁, dist y₀ (e x) = dist x₀ x := fun x ↦ by
      have happ : distMap y₀ (e x) = eDist (distMap x₀ x) := eqv₂.apply_symm_apply _
      rw [dist_comm y₀, dist_comm x₀]; exact congrArg Subtype.val happ
    refine ⟨⟨e, Isometry.of_dist_eq fun x₁ x₂ ↦ ?_⟩⟩
    obtain ⟨A, _, hA, a, b, c, hab, hac⟩ := h_pair
      (h_dist₁ ▸ dist_mem_distSet x₀ x₁) (h_dist₁ ▸ dist_mem_distSet x₀ x₂)
    obtain ⟨_, ⟨ι₁⟩⟩ := h_age₁ A hA; obtain ⟨_, ⟨ι₂⟩⟩ := h_age₂ A hA
    obtain ⟨r₁, ⟨_, hr₁⟩, _⟩ := existsUnique_third_dist_of_homogeneous_isoscelesFree h1₁
      (dist_mem_distSet x₀ x₁) (dist_mem_distSet x₀ x₂)
    obtain ⟨r₂, ⟨_, hr₂⟩, _⟩ := existsUnique_third_dist_of_homogeneous_isoscelesFree h1₂
      (dist_mem_distSet y₀ (e x₁)) (dist_mem_distSet y₀ (e x₂))
    have hbc₁ : dist b c = r₁ := by
      rw [← ι₁.dist_eq b c]
      exact hr₁ (ι₁ a) (ι₁ b) (ι₁ c) (by rw [ι₁.dist_eq, hab]) (by rw [ι₁.dist_eq, hac])
    have hbc₂ : dist b c = r₂ := by
      rw [← ι₂.dist_eq b c]
      exact hr₂ (ι₂ a) (ι₂ b) (ι₂ c) (by rw [ι₂.dist_eq, hab, he]) (by rw [ι₂.dist_eq, hac, he])
    calc dist (e x₁) (e x₂) = r₂ := hr₂ y₀ (e x₁) (e x₂) rfl rfl
      _ = dist b c := hbc₂.symm
      _ = r₁ := hbc₁
      _ = dist x₁ x₂ := (hr₁ x₀ x₁ x₂ rfl rfl).symm

/-- For a nonempty class `F` of finite metric spaces realizing every pair of distances from a
common basepoint, establishes the three-way equivalence between having a finite isosceles-free
hereditary amalgamation closure `Fbar`, admitting a coherent distance-completing function `t` on
`classDistSet F`, and realizing `classDistSet F` as the distance set of a $1$-homogeneous
isosceles-free limit `X` containing `F` in its age, together with uniqueness of `Fbar` and `X`. -/
theorem isoscelesFree_amalgamation_class
    (F : ∀ (A : Type u) [MetricSpace A], Prop)
    (h_fin : ∀ (A : Type u) [MetricSpace A], F A → Finite A)
    (h_ne : ∃ (A : Type u) (_ : MetricSpace A), F A)
    (h_pair : ∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
      ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q) :
    List.TFAE [
      ∃ Fbar : ∀ (A : Type u) [MetricSpace A], Prop,
        (∀ (A : Type u) [MetricSpace A], F A → Fbar A) ∧
        (∀ (A : Type u) [MetricSpace A], Fbar A → Finite A) ∧
        (∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A) ∧
        IsHereditary Fbar ∧ HasAP Fbar ∧ classDistSet Fbar = classDistSet F,
      ∃ t : classDistSet F → classDistSet F → classDistSet F,
        (∀ p q : classDistSet F,
          (∃ h : IsTriangle (p : ℝ) q (t p q),
            ∃ (A : Type u) (_ : MetricSpace A), F A ∧
              Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t p q) h) A)) ∧
          ∀ r : classDistSet F, ∀ h : IsTriangle (p : ℝ) q r,
            (∃ (A : Type u) (_ : MetricSpace A), F A ∧
              Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q r h) A)) → r = t p q) ∧
        (∀ p q p' q' : classDistSet F, t p q = t p' q' → t p p' = t q q'),
      ∃ (X : Type v) (_ : MetricSpace X),
        IsHomogeneousOfDegree X 1 ∧ IsIsoscelesFree X ∧
          distSet X = classDistSet F ∧ ∀ (A : Type u) [MetricSpace A], F A → IsInAge X A
    ] ∧
    (∀ (Fbar : ∀ (A : Type u) [MetricSpace A], Prop),
      (∀ (A : Type u) [MetricSpace A], F A → Fbar A) →
      (∀ (A : Type u) [MetricSpace A], Fbar A → Finite A) →
      (∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A) →
      IsHereditary Fbar → HasAP Fbar → classDistSet Fbar = classDistSet F →
      ∀ (X : Type v) [MetricSpace X] [IsIsoscelesFree X],
        IsHomogeneousOfDegree X 1 → distSet X = classDistSet F →
        (∀ (A : Type u) [MetricSpace A], F A → IsInAge X A) → Fbar = IsInAge.{u, v} X) ∧
    (∀ (X₁ : Type v) (X₂ : Type w) [MetricSpace X₁] [MetricSpace X₂]
        [IsIsoscelesFree X₁] [IsIsoscelesFree X₂],
      IsHomogeneousOfDegree X₁ 1 → distSet X₁ = classDistSet F →
      (∀ (A : Type u) [MetricSpace A], F A → IsInAge X₁ A) →
      IsHomogeneousOfDegree X₂ 1 → distSet X₂ = classDistSet F →
      (∀ (A : Type u) [MetricSpace A], F A → IsInAge X₂ A) → Nonempty (X₁ ≃ᵢ X₂)) := by
  refine ⟨?_,
    fun _ h_ext h_fb h_iso h_her h_ap h_d _ _ _ h1 hd hage ↦
      amalgamationClass_closure_eq_isInAge F h_ne h_pair h_ext h_fb h_iso h_her h_ap h_d h1 hd hage,
    fun _ _ _ _ _ _ h1₁ hd₁ hage₁ h1₂ hd₂ hage₂ ↦
      amalgamationClass_limit_unique F h_pair h1₁ hd₁ hage₁ h1₂ hd₂ hage₂⟩
  tfae_have 1 → 2 := fun ⟨_, h_ext, _, h_iso, h_hered, h_ap, h_dist⟩ ↦
    one_to_two_core h_pair h_ext h_iso h_hered h_ap h_dist
  tfae_have 2 → 3 := two_to_three.{u, v} h_fin
  tfae_have 3 → 1 := fun ⟨X, _, hX1, _, hX_dist, hX_age⟩ ↦
    ⟨IsInAge.{u, v} X, hX_age, fun _ _ h ↦ h.1, fun A _ ⟨_, ⟨e⟩⟩ ↦ ⟨fun hd ↦
      e.injective (IsIsoscelesFree.eq_of_dist_eq (by rw [e.dist_eq, e.dist_eq, hd]))⟩,
      isHereditary_isInAge X, hasAP_isInAge_of_homogeneous_isoscelesFree X hX1,
      (classDistSet_isInAge X).trans hX_dist⟩
  tfae_finish

/-- Uniqueness of the amalgamation closure `Fbar`. -/
theorem amalgamationClass_closure_unique
    (F : ∀ (A : Type u) [MetricSpace A], Prop)
    (h_finF : ∀ (A : Type u) [MetricSpace A], F A → Finite A)
    (h_ne : ∃ (A : Type u) (_ : MetricSpace A), F A)
    (h_pair : ∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
      ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q)
    {Fbar₁ Fbar₂ : ∀ (A : Type u) [MetricSpace A], Prop}
    (h_ext₁ : ∀ (A : Type u) [MetricSpace A], F A → Fbar₁ A)
    (h_fin₁ : ∀ (A : Type u) [MetricSpace A], Fbar₁ A → Finite A)
    (h_iso₁ : ∀ (A : Type u) [MetricSpace A], Fbar₁ A → IsIsoscelesFree A)
    (h_hered₁ : IsHereditary Fbar₁) (h_ap₁ : HasAP Fbar₁)
    (h_dist₁ : classDistSet Fbar₁ = classDistSet F)
    (h_ext₂ : ∀ (A : Type u) [MetricSpace A], F A → Fbar₂ A)
    (h_fin₂ : ∀ (A : Type u) [MetricSpace A], Fbar₂ A → Finite A)
    (h_iso₂ : ∀ (A : Type u) [MetricSpace A], Fbar₂ A → IsIsoscelesFree A)
    (h_hered₂ : IsHereditary Fbar₂) (h_ap₂ : HasAP Fbar₂)
    (h_dist₂ : classDistSet Fbar₂ = classDistSet F) : Fbar₁ = Fbar₂ := by
  have h1 : ∃ Fbar : ∀ (A : Type u) [MetricSpace A], Prop,
      (∀ (A : Type u) [MetricSpace A], F A → Fbar A) ∧
      (∀ (A : Type u) [MetricSpace A], Fbar A → Finite A) ∧
      (∀ (A : Type u) [MetricSpace A], Fbar A → IsIsoscelesFree A) ∧
      IsHereditary Fbar ∧ HasAP Fbar ∧ classDistSet Fbar = classDistSet F :=
    ⟨Fbar₁, h_ext₁, h_fin₁, h_iso₁, h_hered₁, h_ap₁, h_dist₁⟩
  obtain ⟨X, _, hX1, _, hX_dist, hX_age⟩ :=
    ((isoscelesFree_amalgamation_class.{u, 0, 0} F h_finF h_ne h_pair).1.out 1 3).mp h1
  exact (amalgamationClass_closure_eq_isInAge F h_ne h_pair h_ext₁ h_fin₁ h_iso₁ h_hered₁ h_ap₁
    h_dist₁ hX1 hX_dist hX_age).trans (amalgamationClass_closure_eq_isInAge F h_ne h_pair h_ext₂
    h_fin₂ h_iso₂ h_hered₂ h_ap₂ h_dist₂ hX1 hX_dist hX_age).symm

/-- Counterexample showing finiteness of members of `F` is essential: the subspaces of
`Z2NormedSpace ℕ (additiveNorm (2 ^ ·))` satisfy (2) while violating `IsInAge X A`. -/
theorem exists_infinite_coherent_not_in_age :
    ∃ F : ∀ (A : Type u) [MetricSpace A], Prop,
      (∃ (A : Type u) (_ : MetricSpace A), F A) ∧
      (∀ (A : Type u) [MetricSpace A], F A → IsIsoscelesFree A) ∧
      (∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
        ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q) ∧
      IsHereditary F ∧ HasAP F ∧
      (∃ t : classDistSet F → classDistSet F → classDistSet F,
        (∀ p q : classDistSet F,
          (∃ h : IsTriangle (p : ℝ) q (t p q),
            ∃ (A : Type u) (_ : MetricSpace A), F A ∧
              Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q (t p q) h) A)) ∧
          ∀ r : classDistSet F, ∀ h : IsTriangle (p : ℝ) q r,
            (∃ (A : Type u) (_ : MetricSpace A), F A ∧
              Nonempty (IsometryEmbedding (TriangleSpace (p : ℝ) q r h) A)) → r = t p q) ∧
        (∀ p q p' q' : classDistSet F, t p q = t p' q' → t p p' = t q q')) ∧
      ∀ (X : Type v) [MetricSpace X], ¬ ∀ (A : Type u) [MetricSpace A], F A → IsInAge X A := by
  let n₂ := additiveNorm (fun n : ℕ ↦ (2 : ℝ) ^ n) (fun _ ↦ by positivity)
  have hn₂ : Function.Injective n₂ := fun a b hab ↦ by
    have h : ∀ w : FinsetVec ℕ, n₂ w = ((∑ n ∈ w.supp, 2 ^ n : ℕ) : ℝ) := fun w ↦ by
      rw [additiveNorm_apply]; push_cast; rfl
    rw [h a, h b] at hab
    exact FinsetVec.ext (sum_two_pow_injective (Nat.cast_injective hab))
  let X₀ := ULift.{u} (Z2NormedSpace ℕ n₂)
  have hX₀_iso : IsIsoscelesFree X₀ :=
    (isIsoscelesFree_congr ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ ↦ rfl⟩).mpr
      (Z2NormedSpace.isIsoscelesFree_of_injective hn₂)
  have hX₀_hom : IsHomogeneousOfDegree X₀ 1 :=
    (isHomogeneousOfDegree_congr ⟨Equiv.ulift, Isometry.of_dist_eq fun _ _ ↦ rfl⟩).mpr
      (Z2NormedSpace.isHomogeneousOfDegree_one n₂)
  let F : ∀ (A : Type u) [MetricSpace A], Prop := fun A _ ↦ Nonempty (IsometryEmbedding A X₀)
  have hF_iso : ∀ (A : Type u) [MetricSpace A], F A → IsIsoscelesFree A := by
    rintro A _ ⟨e⟩
    exact ⟨fun hd ↦ e.injective (hX₀_iso.eq_of_dist_eq (by rw [e.dist_eq, e.dist_eq, hd]))⟩
  have hF_dist : classDistSet F = distSet X₀ := by
    ext r; simp only [mem_classDistSet, mem_distSet]
    exact ⟨fun ⟨_, _, ⟨e⟩, a, b, h⟩ ↦ ⟨e a, e b, (e.dist_eq a b).trans h⟩,
      fun ⟨x, y, h⟩ ↦ ⟨X₀, inferInstance, ⟨IsometryEmbedding.id X₀⟩, x, y, h⟩⟩
  have hF_pair : ∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
      ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q := by
    intro p q hp hq; rw [hF_dist] at hp hq; obtain ⟨x₀, _, _⟩ := mem_distSet.mp hp
    obtain ⟨b₀, hb₀⟩ := hX₀_hom.surjective_distMap x₀ ⟨p, hp⟩
    obtain ⟨c₀, hc₀⟩ := hX₀_hom.surjective_distMap x₀ ⟨q, hq⟩
    exact ⟨X₀, inferInstance, ⟨IsometryEmbedding.id X₀⟩, x₀, b₀, c₀,
      by rw [dist_comm]; exact congrArg Subtype.val hb₀,
      by rw [dist_comm]; exact congrArg Subtype.val hc₀⟩
  have hF_hered : IsHereditary F := fun ⟨eB⟩ ⟨φ⟩ ↦ ⟨eB.comp φ⟩
  have hF_ap : HasAP F := by
    intro A _ _ B _ ⟨eB⟩ C _ ⟨eC⟩ φB φC
    rcases isEmpty_or_nonempty A with hA | hne
    · refine ⟨X₀, inferInstance, ⟨IsometryEmbedding.id X₀⟩, eB, eC, ?_⟩
      exact IsometryEmbedding.ext (funext fun a ↦ hA.elim a)
    · obtain ⟨a₀⟩ := hne
      obtain ⟨g, hg⟩ := isHomogeneousOfDegree_one_iff.mp hX₀_hom (eB (φB a₀)) (eC (φC a₀))
      have h_eq := hX₀_iso.isometry_eq_of_eq_at
        (g.isometry.comp (eB.comp φB).isometry) (eC.comp φC).isometry hg
      refine ⟨X₀, inferInstance, ⟨IsometryEmbedding.id X₀⟩,
        (toIsometryEmbedding g).comp eB, eC, ?_⟩
      exact IsometryEmbedding.ext (funext fun a ↦ congrFun h_eq a)
  have hX₀_inf : Infinite X₀ := Infinite.of_injective (fun k : ℕ ↦ (⟨⟨⟨{k}⟩⟩⟩ : X₀))
    fun k₁ k₂ hk ↦ Finset.singleton_injective (congrArg (fun x : X₀ ↦ x.down.toFinsetVec.supp) hk)
  exact ⟨F, ⟨X₀, inferInstance, ⟨IsometryEmbedding.id X₀⟩⟩, hF_iso, hF_pair, hF_hered, hF_ap,
    one_to_two_core hF_pair (fun _ _ h ↦ h) hF_iso hF_hered hF_ap rfl,
    fun X _ hage ↦ hX₀_inf.not_finite (hage X₀ ⟨IsometryEmbedding.id X₀⟩).1⟩

/-- Counterexample showing nonemptiness of `F` is essential for uniqueness of `Fbar`. -/
theorem exists_empty_class_nonunique_hereditary_AP :
    ∃ (F Fbar₁ Fbar₂ : ∀ (A : Type u) [MetricSpace A], Prop),
      (∀ (A : Type u) [MetricSpace A], F A → Finite A) ∧
      (∀ (A : Type u) [MetricSpace A], F A → IsIsoscelesFree A) ∧
      (∀ {p q : ℝ}, p ∈ classDistSet F → q ∈ classDistSet F →
        ∃ (A : Type u) (_ : MetricSpace A) (_ : F A) (a b c : A), dist a b = p ∧ dist a c = q) ∧
      ((∀ (A : Type u) [MetricSpace A], F A → Fbar₁ A) ∧
        (∀ (A : Type u) [MetricSpace A], Fbar₁ A → Finite A) ∧
        (∀ (A : Type u) [MetricSpace A], Fbar₁ A → IsIsoscelesFree A) ∧
        IsHereditary Fbar₁ ∧ HasAP Fbar₁ ∧ classDistSet Fbar₁ = classDistSet F) ∧
      ((∀ (A : Type u) [MetricSpace A], F A → Fbar₂ A) ∧
        (∀ (A : Type u) [MetricSpace A], Fbar₂ A → Finite A) ∧
        (∀ (A : Type u) [MetricSpace A], Fbar₂ A → IsIsoscelesFree A) ∧
        IsHereditary Fbar₂ ∧ HasAP Fbar₂ ∧ classDistSet Fbar₂ = classDistSet F) ∧
      Fbar₁ ≠ Fbar₂ := by
  let F : ∀ (A : Type u) [MetricSpace A], Prop := fun _ _ ↦ False
  let Fbar₂ : ∀ (A : Type u) [MetricSpace A], Prop := IsInAge.{u, 0} Empty
  let _ : IsIsoscelesFree Empty := ⟨fun {x _ _} _ ↦ x.elim⟩
  refine ⟨F, F, Fbar₂, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim,
    fun hr ↦ by rcases mem_classDistSet.mp hr with ⟨_, _, h, _⟩; exact h.elim,
    ⟨fun _ _ h ↦ h, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim,
      fun h _ ↦ h, fun _ _ h ↦ h.elim, rfl⟩,
    ⟨fun _ _ h ↦ h.elim, fun _ _ h ↦ h.1,
      fun A _ ⟨_, ⟨e⟩⟩ ↦ ⟨fun {x _ _} _ ↦ Empty.elim (e x)⟩, isHereditary_isInAge Empty,
      hasAP_isInAge_of_homogeneous_isoscelesFree Empty
        (isHomogeneousOfDegree_one_iff.mpr fun x ↦ x.elim),
      by rw [classDistSet_isInAge Empty]; ext r; simp [mem_distSet, mem_classDistSet, F]⟩,
    fun h ↦ ?_⟩
  have h2 : Fbar₂ (ULift.{u} Empty) :=
    ⟨inferInstance, ⟨⟨fun x ↦ x.down.elim, Isometry.of_dist_eq fun x ↦ x.down.elim⟩⟩⟩
  rw [← h] at h2; exact h2

end AmalgamationClassTheorem

end Papers.arxiv_2305_03163
