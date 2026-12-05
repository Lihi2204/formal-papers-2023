module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Gärtner, Manuel Wettstein, "A Note on
   the Faces of the Dual Koch Arrangement", arXiv:2302.14125 (v1),
   https://arxiv.org/abs/2302.14125v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14125.ProjectiveArrangement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projective Faces of the Dual Koch Arrangement: Theorem 2, Small-$s$ Cases, and Welzl's Question

This module formalizes the exhaustive projective face parameterization, **Theorem 2**
(`thm:facesprojective`), the $s = 2$ tetragon exception, the $s = 1$ case, and the affirmative
$k = 5$ resolution of Emo Welzl's GWOP 2022 bounded-face question from Bernd Gärtner and Manuel
Wettstein, *A Note on the Faces of the Dual Koch Arrangement* (`arXiv:2302.14125v1`, lines
266–286).

## Main declarations

- `Papers.arxiv_2302_14125.projFaceEquivParam`
- `Papers.arxiv_2302_14125.theorem_2_faces_projective`
- `Papers.arxiv_2302_14125.theorem_2_canonical_faces_projective`
- `Papers.arxiv_2302_14125.projective_faces_two_exception`
- `Papers.arxiv_2302_14125.projective_faces_one`
- `Papers.arxiv_2302_14125.projFaceEdgeCount_mem_of_one_le`
- `Papers.arxiv_2302_14125.not_exists_projFace_edgeCount_gt_five`
- `Papers.arxiv_2302_14125.dualLine_locus_injective`
- `Papers.arxiv_2302_14125.welzl_bounded_face_size_five`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14125v1`,
, lines 266–286).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_14125

open HyperplaneArrangement Set
open scoped LinearAlgebra.Projectivization

/-! ### 1. Disjoint canonical parameterization of `ProjFace (projDualKochArrangement ε s)` -/

/-- Canonical parameter type indexing the projective 2D faces of $K^*_s$:
- `Sum.inl ()`: the projective face merging `topSign s` and `botSign s`;
- `Sum.inr (Sum.inl k)`: the projective face merging `leftUnboundedSign s k` and
  `rightUnboundedSign s k` across the line at infinity;
- `Sum.inr (Sum.inr σ)`: the bounded affine face with sign vector `σ` (`IsFiniteFaceSign s σ`). -/
abbrev ProjFaceParam (s : ℕ) : Type :=
  Unit ⊕ KochCut s ⊕ {σ : KochIndex s → SignType // IsFiniteFaceSign s σ}

/-- Representative strict sign vector attached to each parameter in `ProjFaceParam s`. -/
def paramSign (s : ℕ) : ProjFaceParam s → KochIndex s → SignType
  | Sum.inl () => topSign s
  | Sum.inr (Sum.inl k) => leftUnboundedSign s k
  | Sum.inr (Sum.inr σ) => σ.1

@[simp]
lemma paramSign_inl (s : ℕ) : paramSign s (Sum.inl ()) = topSign s := rfl

@[simp]
lemma paramSign_inr_inl (s : ℕ) (k : KochCut s) :
    paramSign s (Sum.inr (Sum.inl k)) = leftUnboundedSign s k := rfl

@[simp]
lemma paramSign_inr_inr (s : ℕ) (σ : {σ : KochIndex s → SignType // IsFiniteFaceSign s σ}) :
    paramSign s (Sum.inr (Sum.inr σ)) = σ.1 := rfl

lemma isStrictSignVector_paramSign (s : ℕ) (p : ProjFaceParam s) :
    IsStrictSignVector (paramSign s p) := by
  rcases p with ⟨⟩ | k | σ
  · exact isStrictSignVector_topSign s
  · exact isStrictSignVector_leftUnboundedSign s k
  · exact σ.2.1

lemma edgeFinset_paramSign_nonempty {s : ℕ} (hs : 1 ≤ s) (p : ProjFaceParam s) :
    (edgeFinset (paramSign s p)).Nonempty := by
  rcases p with ⟨⟩ | k | σ
  · exact ⟨leftEndpoint s, by rw [paramSign_inl, edgeFinset_topSign hs]; simp⟩
  · exact ⟨cutLeftIndex k,
      (mem_edgeFinset_iff _ _).mpr (hasEdgeAlong_leftUnboundedSign_cutLeftIndex s k)⟩
  · exact σ.2.2.1

private lemma nonempty_homogenized_paramSign (ε : ℕ → ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (p : ProjFaceParam s) :
    (faceOfSign (homogenizedKochArrangement ε s) (paramSign s p)).Nonempty := by
  rw [nonempty_faceOfSign_homogenized_iff_strict ε s (isStrictSignVector_paramSign s p)]
  exact Or.inl ((nonempty_faceOfSign_iff_edgeFinset_nonempty hs hflat
    (isStrictSignVector_paramSign s p)).mpr (edgeFinset_paramSign_nonempty hs p))

private lemma paramSign_ne_zero (s : ℕ) (p : ProjFaceParam s) : paramSign s p ≠ 0 :=
  fun h ↦ isStrictSignVector_paramSign s p (leftEndpoint s) (congrFun h (leftEndpoint s))

/-- Map sending each canonical parameter `p : ProjFaceParam s` to its projective 2D face in
`ProjFace (projDualKochArrangement ε s)`. -/
noncomputable def projFaceOfParam {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (p : ProjFaceParam s) :
    ProjFace (projDualKochArrangement ε s) :=
  ⟨projCell ε s (paramSign s p), (isProjFace_iff_exists_strictSignVector hs hflat _).mpr
    ⟨paramSign s p, isStrictSignVector_paramSign s p,
      Or.inl (edgeFinset_paramSign_nonempty hs p), rfl⟩⟩

@[simp]
lemma coe_projFaceOfParam {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s) (hflat : IsSufficientlyFlat ε s)
    (p : ProjFaceParam s) :
    (projFaceOfParam hs hflat p).1 = projCell ε s (paramSign s p) := rfl

private lemma not_paramSign_eq_or_neg_inl_inr_inl (s : ℕ) (k : KochCut s) :
    ¬ (topSign s = leftUnboundedSign s k ∨ topSign s = -leftUnboundedSign s k) := by
  rintro (h | h)
  · exact leftUnboundedSign_ne_topSign s k h.symm
  · rw [neg_leftUnboundedSign] at h
    exact rightUnboundedSign_ne_topSign s k h.symm

private lemma not_paramSign_eq_or_neg_inl_inr_inr (s : ℕ)
    (σ : {σ : KochIndex s → SignType // IsFiniteFaceSign s σ}) :
    ¬ (topSign s = σ.1 ∨ topSign s = -σ.1) := by
  rintro (h | h)
  · exact σ.2.2.2.1 h.symm
  · exact σ.2.2.2.2.1 (by rw [← neg_topSign, h, neg_neg])

private lemma not_paramSign_eq_or_neg_inr_inl_inr_inr (s : ℕ) (k : KochCut s)
    (σ : {σ : KochIndex s → SignType // IsFiniteFaceSign s σ}) :
    ¬ (leftUnboundedSign s k = σ.1 ∨ leftUnboundedSign s k = -σ.1) := by
  rintro (h | h)
  · exact σ.2.2.2.2.2.1 k h.symm
  · exact σ.2.2.2.2.2.2 k (by rw [← neg_leftUnboundedSign, h, neg_neg])

/-- Distinct cut indices `k₁, k₂ : KochCut s` yield distinct projective faces. -/
theorem projCell_leftUnboundedSign_eq_iff {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (k₁ k₂ : KochCut s) :
    projCell ε s (leftUnboundedSign s k₁) = projCell ε s (leftUnboundedSign s k₂) ↔ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hiff := (projCell_eq_projCell_iff (paramSign_ne_zero s (Sum.inr (Sum.inl k₁)))
    (nonempty_homogenized_paramSign ε hs hflat (Sum.inr (Sum.inl k₁)))).mp h
  rcases hiff with heq | hneg
  · exact leftUnboundedSign_injective s heq
  · rw [paramSign_inr_inl, neg_leftUnboundedSign] at hneg
    exact (leftUnboundedSign_ne_rightUnboundedSign s k₁ k₂ hneg).elim

/-- Distinct finite-face sign vectors yield distinct projective faces. -/
theorem projCell_isFiniteFaceSign_eq_iff {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) {σ₁ σ₂ : KochIndex s → SignType}
    (h₁ : IsFiniteFaceSign s σ₁) (h₂ : IsFiniteFaceSign s σ₂) :
    projCell ε s σ₁ = projCell ε s σ₂ ↔ σ₁ = σ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hiff := (projCell_eq_projCell_iff (paramSign_ne_zero s (Sum.inr (Sum.inr ⟨σ₁, h₁⟩)))
    (nonempty_homogenized_paramSign ε hs hflat (Sum.inr (Sum.inr ⟨σ₁, h₁⟩)))).mp h
  rcases hiff with heq | hneg
  · exact heq
  · exfalso
    obtain ⟨x, hx⟩ := h₁.2.1
    change σ₁ = -σ₂ at hneg
    rw [hneg, edgeFinset_neg_eq_empty_of_isFiniteFaceSign hs h₂] at hx
    exact Finset.notMem_empty x hx

/-- `projFaceOfParam` is bijective onto `ProjFace (projDualKochArrangement ε s)`. -/
theorem bijective_projFaceOfParam {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    Function.Bijective (projFaceOfParam hs hflat) := by
  refine ⟨fun p₁ p₂ heq ↦ ?_, fun R ↦ ?_⟩
  · have hcell : projCell ε s (paramSign s p₁) = projCell ε s (paramSign s p₂) :=
      congrArg Subtype.val heq
    have hrel := (projCell_eq_projCell_iff (paramSign_ne_zero s p₁)
      (nonempty_homogenized_paramSign ε hs hflat p₁)).mp hcell
    have hrel_symm : paramSign s p₂ = paramSign s p₁ ∨ paramSign s p₂ = -paramSign s p₁ :=
      hrel.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, neg_neg]))
    rcases p₁ with ⟨⟩ | k₁ | σ₁ <;> rcases p₂ with ⟨⟩ | k₂ | σ₂
    · rfl
    · exact (not_paramSign_eq_or_neg_inl_inr_inl s k₂ hrel).elim
    · exact (not_paramSign_eq_or_neg_inl_inr_inr s σ₂ hrel).elim
    · exact (not_paramSign_eq_or_neg_inl_inr_inl s k₁ hrel_symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl)
        ((projCell_leftUnboundedSign_eq_iff hs hflat k₁ k₂).mp hcell)
    · exact (not_paramSign_eq_or_neg_inr_inl_inr_inr s k₁ σ₂ hrel).elim
    · exact (not_paramSign_eq_or_neg_inl_inr_inr s σ₁ hrel_symm).elim
    · exact (not_paramSign_eq_or_neg_inr_inl_inr_inr s k₂ σ₁ hrel_symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext
        ((projCell_isFiniteFaceSign_eq_iff hs hflat σ₁.2 σ₂.2).mp hcell))
  · obtain ⟨σ, hσ, hedge, hR⟩ := (isProjFace_iff_exists_strictSignVector hs hflat R.1).mp R.2
    have hex_strict : ∃ τ : KochIndex s → SignType,
        IsStrictSignVector τ ∧ (edgeFinset τ).Nonempty ∧ R.1 = projCell ε s τ := by
      rcases hedge with h1 | h2
      · exact ⟨σ, hσ, h1, hR⟩
      · exact ⟨-σ, hσ.neg, h2, hR.trans (projCell_neg ε s σ).symm⟩
    obtain ⟨τ, hτ, hne_τ, hR_τ⟩ := hex_strict
    by_cases htop : τ = topSign s
    · exact ⟨Sum.inl (), ProjFace.ext (by rw [coe_projFaceOfParam, paramSign_inl, ← htop, hR_τ])⟩
    · by_cases hbot : τ = botSign s
      · refine ⟨Sum.inl (), ProjFace.ext ?_⟩
        rw [coe_projFaceOfParam, paramSign_inl, ← projCell_neg, neg_topSign, ← hbot, hR_τ]
      · by_cases hexL : ∃ k : KochCut s, τ = leftUnboundedSign s k
        · obtain ⟨k, hk⟩ := hexL
          exact ⟨Sum.inr (Sum.inl k),
            ProjFace.ext (by rw [coe_projFaceOfParam, paramSign_inr_inl, ← hk, hR_τ])⟩
        · by_cases hexR : ∃ k : KochCut s, τ = rightUnboundedSign s k
          · obtain ⟨k, hk⟩ := hexR
            refine ⟨Sum.inr (Sum.inl k), ProjFace.ext ?_⟩
            rw [coe_projFaceOfParam, paramSign_inr_inl, ← projCell_neg, neg_leftUnboundedSign,
              ← hk, hR_τ]
          · push Not at hexL hexR
            have hfin : IsFiniteFaceSign s τ := ⟨hτ, hne_τ, htop, hbot, hexL, hexR⟩
            exact ⟨Sum.inr (Sum.inr ⟨τ, hfin⟩),
              ProjFace.ext (by rw [coe_projFaceOfParam, paramSign_inr_inr, hR_τ])⟩

/-- Canonical equivalence between `ProjFaceParam s` and `ProjFace (projDualKochArrangement ε s)` for
$s \ge 1$ under a sufficiently flat schedule. -/
noncomputable def projFaceEquivParam {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    ProjFaceParam s ≃ ProjFace (projDualKochArrangement ε s) :=
  Equiv.ofBijective (projFaceOfParam hs hflat) (bijective_projFaceOfParam hs hflat)

/-- Projective edge count of the merged top/bottom face (`Sum.inl ()`) is $3$. -/
theorem projFaceEdgeCount_inl {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    projFaceEdgeCount (projDualKochArrangement ε s) (projFaceOfParam hs hflat (Sum.inl ())) = 3 :=
  by
  rw [projFaceEdgeCount_projCell_eq hs hflat (isStrictSignVector_topSign s) _ rfl, neg_topSign]
  have hsub : edgeFinset (botSign s) ⊆ edgeFinset (topSign s) := by
    rw [edgeFinset_botSign hs, edgeFinset_topSign hs]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  rw [Finset.union_eq_left.mpr hsub, ← edgeCount_def, edgeCount_topSign hs]

/-- Projective edge count of the $k$-th merged left/right unbounded face (`Sum.inr (Sum.inl k)`) is
`edgeCount (leftUnboundedSign s k) + edgeCount (rightUnboundedSign s k) - 2`. -/
theorem projFaceEdgeCount_inr_inl {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (k : KochCut s) :
    projFaceEdgeCount (projDualKochArrangement ε s)
        (projFaceOfParam hs hflat (Sum.inr (Sum.inl k))) =
      edgeCount (leftUnboundedSign s k) + edgeCount (rightUnboundedSign s k) - 2 := by
  rw [projFaceEdgeCount_projCell_eq hs hflat (isStrictSignVector_leftUnboundedSign s k) _ rfl,
    neg_leftUnboundedSign, card_edgeFinset_leftUnboundedSign_union_rightUnboundedSign hs k]

/-- Projective edge count of a bounded face (`Sum.inr (Sum.inr σ)`) equals its affine `edgeCount`.
-/
theorem projFaceEdgeCount_inr_inr {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s)
    (σ : {σ : KochIndex s → SignType // IsFiniteFaceSign s σ}) :
    projFaceEdgeCount (projDualKochArrangement ε s)
        (projFaceOfParam hs hflat (Sum.inr (Sum.inr σ))) =
      edgeCount σ.1 := by
  rw [projFaceEdgeCount_projCell_eq hs hflat σ.2.1 _ rfl,
    edgeFinset_neg_eq_empty_of_isFiniteFaceSign hs σ.2, Finset.union_empty, ← edgeCount_def]

private lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (fun a : α ↦ P (Sum.inl a))).card +
      (Finset.univ.filter (fun b : β ↦ P (Sum.inr b))).card := by
  classical
  have huniv : (Finset.univ : Finset (α ⊕ β)) =
      Finset.univ.image Sum.inl ∪ Finset.univ.image Sum.inr := by
    ext x
    rcases x with a | b <;> simp
  have hdisj : Disjoint ((Finset.univ.image Sum.inl).filter P)
      ((Finset.univ.image Sum.inr).filter P) :=
    Finset.disjoint_left.mpr (by
      rintro x hx₁ hx₂
      rcases (Finset.mem_image.mp (Finset.mem_filter.mp hx₁).1) with ⟨a, -, rfl⟩
      rcases (Finset.mem_image.mp (Finset.mem_filter.mp hx₂).1) with ⟨b, -, h⟩
      nomatch h)
  have h1 : ((Finset.univ.image Sum.inl).filter P) =
      (Finset.univ.filter (fun a : α ↦ P (Sum.inl a))).image Sum.inl := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hP⟩; exact ⟨a, hP, rfl⟩
    · rintro ⟨a, hP, rfl⟩; exact ⟨⟨a, rfl⟩, hP⟩
  have h2 : ((Finset.univ.image Sum.inr).filter P) =
      (Finset.univ.filter (fun b : β ↦ P (Sum.inr b))).image Sum.inr := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨b, rfl⟩, hP⟩; exact ⟨b, hP, rfl⟩
    · rintro ⟨b, hP, rfl⟩; exact ⟨⟨b, rfl⟩, hP⟩
  rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint hdisj, h1, h2,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

private lemma ncard_projFace_pentagons_eq {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    {R : ProjFace (projDualKochArrangement ε s) |
        projFaceEdgeCount (projDualKochArrangement ε s) R = 5}.ncard =
      (Finset.univ.filter (fun k : KochCut s ↦
        edgeCount (leftUnboundedSign s k) + edgeCount (rightUnboundedSign s k) - 2 = 5)).card +
      (finitePentagonFinset s).card := by
  classical
  let e := projFaceEquivParam hs hflat
  let P : ProjFaceParam s → Prop := fun p ↦
    projFaceEdgeCount (projDualKochArrangement ε s) (e p) = 5
  have himg : {R : ProjFace (projDualKochArrangement ε s) |
        projFaceEdgeCount (projDualKochArrangement ε s) R = 5} =
      e '' {p : ProjFaceParam s | P p} := by
    ext R
    simp only [Set.mem_image, P]
    exact ⟨fun hR ↦ ⟨e.symm R, by simpa [e] using hR, e.apply_symm_apply R⟩,
      fun ⟨p, hp, hpR⟩ ↦ hpR ▸ hp⟩
  have hcoe : (↑(Finset.univ.filter P) : Set (ProjFaceParam s)) = {p : ProjFaceParam s | P p} := by
    ext p; simp
  rw [himg, Set.ncard_image_of_injective _ e.injective, ← hcoe, Set.ncard_coe_finset,
    card_filter_sum, card_filter_sum]
  have hunit : (Finset.univ.filter (fun u : Unit ↦ P (Sum.inl u))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨⟩ _
    dsimp [P, e, projFaceEquivParam]
    rw [projFaceEdgeCount_inl hs hflat]
    decide
  have hcut : (Finset.univ.filter (fun k : KochCut s ↦ P (Sum.inr (Sum.inl k)))).card =
      (Finset.univ.filter (fun k : KochCut s ↦
        edgeCount (leftUnboundedSign s k) + edgeCount (rightUnboundedSign s k) - 2 = 5)).card := by
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, e, projFaceEquivParam,
      Equiv.ofBijective_apply, projFaceEdgeCount_inr_inl hs hflat k]
  have hfin : (Finset.univ.filter (fun σ : {σ // IsFiniteFaceSign s σ} ↦
        P (Sum.inr (Sum.inr σ)))).card = (finitePentagonFinset s).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1; ext σ
    have hmem_fp : σ ∈ finitePentagonFinset s ↔ IsFiniteFaceSign s σ ∧ edgeCount σ = 5 :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ σ))
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hmem_fp, P, e,
      projFaceEquivParam, Equiv.ofBijective_apply, projFaceEdgeCount_inr_inr hs hflat]
    exact ⟨fun ⟨τ, h5, hval⟩ ↦ ⟨hval ▸ τ.2, hval ▸ h5⟩, fun ⟨hfin, h5⟩ ↦ ⟨⟨σ, hfin⟩, h5, rfl⟩⟩
  rw [hunit, zero_add, hcut, hfin]

/-! ### 2. Projective faces and pentagons for $s \ge 3$ (`thm:facesprojective`) -/

/-- For every $s \ge 3$ and every sufficiently flat schedule $\varepsilon$, the projective dual
Koch arrangement `projDualKochArrangement ε s` has $3 \cdot 2^{s-1} - 3$ pentagons, and every
projective face has $3$, $4$, or $5$ edges. -/
theorem theorem_2_faces_projective {ε : ℕ → ℝ} {s : ℕ} (hs : 3 ≤ s)
    (hflat : IsSufficientlyFlat ε s) :
    ({R : ProjFace (projDualKochArrangement ε s) |
        projFaceEdgeCount (projDualKochArrangement ε s) R = 5}.ncard =
      3 * 2 ^ (s - 1) - 3) ∧
    (∀ R : ProjFace (projDualKochArrangement ε s),
      projFaceEdgeCount (projDualKochArrangement ε s) R = 3 ∨
      projFaceEdgeCount (projDualKochArrangement ε s) R = 4 ∨
      projFaceEdgeCount (projDualKochArrangement ε s) R = 5) := by
  have hs1 : 1 ≤ s := by omega
  have hcut_mem : ∀ k : KochCut s,
      let c := edgeCount (leftUnboundedSign s k) + edgeCount (rightUnboundedSign s k) - 2
      c = 3 ∨ c = 4 ∨ c = 5 := by
    intro k
    have h3 := edgeCount_leftUnboundedSign_or_rightUnboundedSign_eq_three hs k
    have hL := edgeCount_leftUnboundedSign_mem hs1 k
    have hR := edgeCount_rightUnboundedSign_mem hs1 k
    omega
  have hcut_five_iff : ∀ k : KochCut s,
      edgeCount (leftUnboundedSign s k) + edgeCount (rightUnboundedSign s k) - 2 = 5 ↔
        edgeCount (leftUnboundedSign s k) = 4 ∨ edgeCount (rightUnboundedSign s k) = 4 := by
    intro k
    have h3 := edgeCount_leftUnboundedSign_or_rightUnboundedSign_eq_three hs k
    have hL := edgeCount_leftUnboundedSign_mem hs1 k
    have hR := edgeCount_rightUnboundedSign_mem hs1 k
    omega
  refine ⟨?_, fun R ↦ ?_⟩
  · rw [ncard_projFace_pentagons_eq hs1 hflat, card_finitePentagonFinset hs1]
    have hfilt_eq : Finset.univ.filter (fun k : KochCut s ↦
          edgeCount (leftUnboundedSign s k) + edgeCount (rightUnboundedSign s k) - 2 = 5) =
        Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 4) ∪
        Finset.univ.filter (fun k : KochCut s ↦ edgeCount (rightUnboundedSign s k) = 4) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, hcut_five_iff k]
    have hdisj : Disjoint
        (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (leftUnboundedSign s k) = 4))
        (Finset.univ.filter (fun k : KochCut s ↦ edgeCount (rightUnboundedSign s k) = 4)) := by
      refine Finset.disjoint_filter.mpr fun k _ hL4 hR4 ↦ ?_
      have h3 := edgeCount_leftUnboundedSign_or_rightUnboundedSign_eq_three hs k
      omega
    rw [hfilt_eq, Finset.card_union_of_disjoint hdisj, card_leftUnbounded_four_edges hs1,
      card_rightUnbounded_four_edges hs1]
    have hnum := numFinitePentagons_eq hs1
    omega
  · obtain ⟨p, rfl⟩ := (bijective_projFaceOfParam hs1 hflat).2 R
    rcases p with ⟨⟩ | k | σ
    · exact Or.inl (projFaceEdgeCount_inl hs1 hflat)
    · rw [projFaceEdgeCount_inr_inl hs1 hflat k]
      exact hcut_mem k
    · rw [projFaceEdgeCount_inr_inr hs1 hflat σ]
      exact edgeCount_mem_of_isFiniteFaceSign hs1 σ.2

/-- For all $s \ge 3$, `canonicalProjDualKochArrangement s` is a projective line arrangement of
$2^s + 1$ lines in `ℙ ℝ (Fin 3 → ℝ)` having $3 \cdot 2^{s-1} - 3$ pentagons and only faces with
$3$, $4$, or $5$ edges. -/
theorem theorem_2_canonical_faces_projective {s : ℕ} (hs : 3 ≤ s) :
    Projectivization.IsProjectiveLineArrangement (canonicalProjDualKochArrangement s) ∧
    (canonicalProjDualKochArrangement s).card = 2 ^ s + 1 ∧
    ({R : ProjFace (canonicalProjDualKochArrangement s) |
        projFaceEdgeCount (canonicalProjDualKochArrangement s) R = 5}.ncard =
      3 * 2 ^ (s - 1) - 3) ∧
    (∀ R : ProjFace (canonicalProjDualKochArrangement s),
      projFaceEdgeCount (canonicalProjDualKochArrangement s) R = 3 ∨
      projFaceEdgeCount (canonicalProjDualKochArrangement s) R = 4 ∨
      projFaceEdgeCount (canonicalProjDualKochArrangement s) R = 5) := by
  have hs1 : 1 ≤ s := by omega
  have hthm := theorem_2_faces_projective hs (isSufficientlyFlat_defaultKochSchedule s)
  exact ⟨isProjectiveLineArrangement_canonicalProjDualKochArrangement s,
    card_canonicalProjDualKochArrangement hs1, hthm.1, hthm.2⟩

/-! ### 3. The $s = 2$ tetragon exception and the $s = 1$ lucky case -/

private lemma cut_edge_sum_two (k : KochCut 2) :
    edgeCount (leftUnboundedSign 2 k) + edgeCount (rightUnboundedSign 2 k) - 2 = 4 := by
  have hs1 : 1 ≤ 1 := le_rfl
  have hs2 : 2 ≤ 2 := le_rfl
  have hlo : -2 ≤ k.1 := k.2.1
  have hhi : k.1 < 2 := k.2.2
  rcases (show k.1 = -2 ∨ k.1 = -1 ∨ k.1 = 0 ∨ k.1 = 1 by omega) with h | h | h | h
  · have hk : k = leftmostCut 2 := Subtype.ext h
    rw [hk, edgeCount_leftUnboundedSign_leftmost hs2, edgeCount_rightUnboundedSign_leftmost
      (by decide)]
  · have hk : k = leftEmbedCut hs1 (rightmostCut 1) := Subtype.ext h
    have hnk : (negCut k).1 = 0 := by simp [h]
    rw [edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut,
      edgeCount_leftUnboundedSign_of_cut_zero hs1 hnk, hk,
      edgeCount_leftUnboundedSign_leftEmbedCut hs1,
      edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut, negCut_rightmostCut,
      edgeCount_leftUnboundedSign_one_neg_one]
  · have hnk : negCut k = leftEmbedCut hs1 (rightmostCut 1) := Subtype.ext (by simp [h])
    rw [edgeCount_leftUnboundedSign_of_cut_zero hs1 h,
      edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut, hnk,
      edgeCount_leftUnboundedSign_leftEmbedCut hs1,
      edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut, negCut_rightmostCut,
      edgeCount_leftUnboundedSign_one_neg_one]
  · have hk : k = rightmostCut 2 := Subtype.ext h
    rw [hk, edgeCount_leftUnboundedSign_rightmost (by decide),
      edgeCount_rightUnboundedSign_rightmost hs2]

/-- At level $s = 2$ under any sufficiently flat schedule $\varepsilon$, every pair of opposite
unbounded faces merges into a $4$-gon (`edgeCount L_k + edgeCount R_k - 2 = 4`), so the projective
arrangement $K^*_2$ has $1$ pentagon (rather than $3 \cdot 2^{2-1} - 3 = 3$) while all other faces
have $3$ or $4$ edges. -/
theorem projective_faces_two_exception {ε : ℕ → ℝ} (hflat : IsSufficientlyFlat ε 2) :
    (∀ k : KochCut 2,
      edgeCount (leftUnboundedSign 2 k) + edgeCount (rightUnboundedSign 2 k) - 2 = 4) ∧
    ({R : ProjFace (projDualKochArrangement ε 2) |
        projFaceEdgeCount (projDualKochArrangement ε 2) R = 5}.ncard = 1) ∧
    3 * 2 ^ (2 - 1) - 3 = 3 ∧
    (∀ R : ProjFace (projDualKochArrangement ε 2),
      projFaceEdgeCount (projDualKochArrangement ε 2) R = 3 ∨
      projFaceEdgeCount (projDualKochArrangement ε 2) R = 4 ∨
      projFaceEdgeCount (projDualKochArrangement ε 2) R = 5) := by
  have hs1 : 1 ≤ 2 := by decide
  refine ⟨cut_edge_sum_two, ?_, by decide, fun R ↦ ?_⟩
  · rw [ncard_projFace_pentagons_eq hs1 hflat, card_finitePentagonFinset hs1]
    have hempty : (Finset.univ.filter (fun k : KochCut 2 ↦
        edgeCount (leftUnboundedSign 2 k) +
          edgeCount (rightUnboundedSign 2 k) - 2 = 5)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _
      rw [cut_edge_sum_two k]
      decide
    rw [hempty]
    decide
  · obtain ⟨p, rfl⟩ := (bijective_projFaceOfParam hs1 hflat).2 R
    rcases p with ⟨⟩ | k | σ
    · exact Or.inl (projFaceEdgeCount_inl hs1 hflat)
    · rw [projFaceEdgeCount_inr_inl hs1 hflat k, cut_edge_sum_two k]
      exact Or.inr (Or.inl rfl)
    · rw [projFaceEdgeCount_inr_inr hs1 hflat σ]
      exact edgeCount_mem_of_isFiniteFaceSign hs1 σ.2

/-- Canonical $s = 2$ exception specialized to `canonicalProjDualKochArrangement 2`. -/
theorem canonical_projective_faces_two_exception :
    ({R : ProjFace (canonicalProjDualKochArrangement 2) |
        projFaceEdgeCount (canonicalProjDualKochArrangement 2) R = 5}.ncard = 1) ∧
    (∀ R : ProjFace (canonicalProjDualKochArrangement 2),
      projFaceEdgeCount (canonicalProjDualKochArrangement 2) R = 3 ∨
      projFaceEdgeCount (canonicalProjDualKochArrangement 2) R = 4 ∨
      projFaceEdgeCount (canonicalProjDualKochArrangement 2) R = 5) := by
  have h := projective_faces_two_exception (isSufficientlyFlat_defaultKochSchedule 2)
  exact ⟨h.2.1, h.2.2.2⟩

/-- At level $s = 1$ under any sufficiently flat schedule $\varepsilon$, every projective face of
$K^*_1$ is a triangle (`projFaceEdgeCount = 3`), so the pentagon count is
$0 = 3 \cdot 2^{1-1} - 3$. -/
theorem projective_faces_one {ε : ℕ → ℝ} (hflat : IsSufficientlyFlat ε 1) :
    (∀ R : ProjFace (projDualKochArrangement ε 1),
      projFaceEdgeCount (projDualKochArrangement ε 1) R = 3) ∧
    ({R : ProjFace (projDualKochArrangement ε 1) |
        projFaceEdgeCount (projDualKochArrangement ε 1) R = 5}.ncard = 0) ∧
    3 * 2 ^ (1 - 1) - 3 = 0 := by
  have hs1 : 1 ≤ 1 := le_rfl
  have hall : ∀ R : ProjFace (projDualKochArrangement ε 1),
      projFaceEdgeCount (projDualKochArrangement ε 1) R = 3 := by
    intro R
    obtain ⟨p, rfl⟩ := (bijective_projFaceOfParam hs1 hflat).2 R
    rcases p with ⟨⟩ | k | σ
    · exact projFaceEdgeCount_inl hs1 hflat
    · rw [projFaceEdgeCount_inr_inl hs1 hflat k]
      rcases eq_leftmostCut_or_rightmostCut_one k with rfl | rfl
      · rw [edgeCount_leftUnboundedSign_one_neg_one, edgeCount_rightUnboundedSign_leftmost hs1]
      · rw [edgeCount_leftUnboundedSign_one_zero,
          edgeCount_rightUnboundedSign_eq_leftUnboundedSign_negCut, negCut_rightmostCut,
          edgeCount_leftUnboundedSign_one_neg_one]
    · rw [projFaceEdgeCount_inr_inr hs1 hflat σ, (isFiniteFaceSign_one_iff σ.1).mp σ.2,
        edgeCount_finiteTriangleSignOne]
  refine ⟨hall, ?_, by decide⟩
  have hempty : {R : ProjFace (projDualKochArrangement ε 1) |
      projFaceEdgeCount (projDualKochArrangement ε 1) R = 5} = ∅ := by
    ext R
    simp only [Set.mem_empty_iff_false, iff_false]
    change projFaceEdgeCount (projDualKochArrangement ε 1) R ≠ 5
    rw [hall R]
    decide
  rw [hempty, Set.ncard_empty]

/-- Canonical $s = 1$ case specialized to `canonicalProjDualKochArrangement 1`. -/
theorem canonical_projective_faces_one :
    (∀ R : ProjFace (canonicalProjDualKochArrangement 1),
      projFaceEdgeCount (canonicalProjDualKochArrangement 1) R = 3) ∧
    ({R : ProjFace (canonicalProjDualKochArrangement 1) |
        projFaceEdgeCount (canonicalProjDualKochArrangement 1) R = 5}.ncard = 0) := by
  have h := projective_faces_one (isSufficientlyFlat_defaultKochSchedule 1)
  exact ⟨h.1, h.2.1⟩

/-- Unified projective face-size bound across all $s \ge 1$: under any sufficiently flat schedule
$\varepsilon$, every projective face of $K^*_s$ has $3$, $4$, or $5$ edges. -/
theorem projFaceEdgeCount_mem_of_one_le {ε : ℕ → ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (R : ProjFace (projDualKochArrangement ε s)) :
    projFaceEdgeCount (projDualKochArrangement ε s) R = 3 ∨
    projFaceEdgeCount (projDualKochArrangement ε s) R = 4 ∨
    projFaceEdgeCount (projDualKochArrangement ε s) R = 5 := by
  rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | hs3
  · exact Or.inl ((projective_faces_one hflat).1 R)
  · exact (projective_faces_two_exception hflat).2.2.2 R
  · exact (theorem_2_faces_projective hs3 hflat).2 R

/-- For all $s \ge 1$, all $k > 5$, and any sufficiently flat schedule $\varepsilon$, the
projective dual Koch arrangement $K^*_s$ contains no $k$-gon. -/
theorem not_exists_projFace_edgeCount_gt_five {ε : ℕ → ℝ} {s k : ℕ} (hs : 1 ≤ s)
    (hflat : IsSufficientlyFlat ε s) (hk : 5 < k) :
    ¬ ∃ R : ProjFace (projDualKochArrangement ε s),
      projFaceEdgeCount (projDualKochArrangement ε s) R = k := by
  rintro ⟨R, rfl⟩
  rcases projFaceEdgeCount_mem_of_one_le hs hflat R with h3 | h4 | h5 <;> omega

/-- Canonical specialization: for all $s \ge 1$ and all $k > 5$,
`canonicalProjDualKochArrangement s` contains no $k$-gon. -/
theorem canonical_not_exists_projFace_edgeCount_gt_five {s k : ℕ} (hs : 1 ≤ s) (hk : 5 < k) :
    ¬ ∃ R : ProjFace (canonicalProjDualKochArrangement s),
      projFaceEdgeCount (canonicalProjDualKochArrangement s) R = k :=
  not_exists_projFace_edgeCount_gt_five hs (isSufficientlyFlat_defaultKochSchedule s) hk

/-- Point-line duality $p = (a, b) \mapsto \{q \in \mathbb{R}^2 \mid y = a x - b\}$ is injective on
the Euclidean plane, so every finite planar point set corresponds to a dual line arrangement of the
exact same cardinality. -/
theorem dualLine_locus_injective :
    Function.Injective (fun p : EuclideanSpace ℝ (Fin 2) ↦
      {q : EuclideanSpace ℝ (Fin 2) | eval (dualLine p) q = 0}) := by
  intro p₁ p₂ hset
  dsimp only at hset
  have hmem₁ : mkPoint2 0 (-p₁ 1) ∈ {q | eval (dualLine p₂) q = 0} := by
    rw [← hset]; simp
  have hmem₂ : mkPoint2 1 (p₁ 0 - p₁ 1) ∈ {q | eval (dualLine p₂) q = 0} := by
    rw [← hset]; simp
  simp only [Set.mem_ofPred, eval_dualLine, mkPoint2_zero, mkPoint2_one] at hmem₁ hmem₂
  exact point2_ext (by linarith) (by linarith)

/-- `dualLine` is injective on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dualLine_injective : Function.Injective dualLine := fun p₁ p₂ h ↦
  dualLine_locus_injective (by simp [h])

/-! ### 4. Emo Welzl's GWOP 2022 bounded-face question for $k = 5$ -/

/-- For every threshold $N \in \mathbb{N}$, there exists a projective line arrangement
$\mathcal{A}$ in `ℙ ℝ (Fin 3 → ℝ)` of size at least $N$, with finitely many projective faces and
edges, whose projective faces all have between $3$ and $5$ edges and in which $5$-gons occur. -/
theorem welzl_bounded_face_size_five :
    ∀ N : ℕ, ∃ 𝒜 : Finset (Projectivization.Subspace ℝ (Fin 3 → ℝ)),
      Projectivization.IsProjectiveLineArrangement 𝒜 ∧
      N ≤ 𝒜.card ∧
      Finite (ProjFace 𝒜) ∧
      Finite (ProjEdge 𝒜) ∧
      (∀ R : ProjFace 𝒜, 3 ≤ projFaceEdgeCount 𝒜 R ∧ projFaceEdgeCount 𝒜 R ≤ 5) ∧
      (∃ R : ProjFace 𝒜, projFaceEdgeCount 𝒜 R = 5) := by
  intro N
  let s := max 3 N
  have hs3 : 3 ≤ s := le_max_left 3 N
  have hs1 : 1 ≤ s := by omega
  have hNs : N ≤ s := le_max_right 3 N
  have hflat := isSufficientlyFlat_defaultKochSchedule s
  obtain ⟨harr, hcard, hpent, hall⟩ := theorem_2_canonical_faces_projective hs3
  have hfin_face : Finite (ProjFace (canonicalProjDualKochArrangement s)) :=
    Finite.of_equiv (ProjFaceParam s) (projFaceEquivParam hs1 hflat)
  refine ⟨canonicalProjDualKochArrangement s, harr, ?_, hfin_face,
    finite_projEdge_projDualKochArrangement hs1 hflat, fun R ↦ ?_, ?_⟩
  · have hlt : s < 2 ^ s := s.lt_two_pow_self
    omega
  · rcases hall R with h3 | h4 | h5 <;> omega
  · have hpos_pow : 4 ≤ 2 ^ (s - 1) := by
      have h2 : 2 ≤ s - 1 := by omega
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by norm_num) h2
    have hncard_pos : 0 < {R : ProjFace (canonicalProjDualKochArrangement s) |
        projFaceEdgeCount (canonicalProjDualKochArrangement s) R = 5}.ncard := by
      rw [hpent]
      omega
    obtain ⟨R, hR⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
    exact ⟨R, hR⟩

end Papers.arxiv_2302_14125
