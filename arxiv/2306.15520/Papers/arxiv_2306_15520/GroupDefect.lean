module

/- Source paper attribution (adapted work):
Petr Kiyashko, "Bases for counting functions on free monoids and groups",
arXiv:2306.15520 (2023-06-27), https://arxiv.org/abs/2306.15520.
Copyright © 2023 Petr Kiyashko.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_15520.GroupSpaces

/-!
# Free Group Extension Span, Preliminary Relation, and Defect Metric

The free group extension-relation submodule `groupExtSpan`, the basis submodule
`groupBasisSubmodule`, the preliminary relation `prelimGroupRel` eliminating `of a₂`, and the
group defect metric `groupDefect` with its monotonicity and splitting lemmas.

## Main declarations

- `Papers.arxiv_2306_15520.FreeGroup.groupExtSpan`,
  `Papers.arxiv_2306_15520.FreeGroup.groupBasisSubmodule`,
  `Papers.arxiv_2306_15520.FreeGroup.groupExtSpan_le_boundedKernel`.
- `Papers.arxiv_2306_15520.FreeGroup.prelimGroupRel`,
  `Papers.arxiv_2306_15520.FreeGroup.prelimGroupRel_mem_groupExtSpan`,
  `Papers.arxiv_2306_15520.FreeGroup.prelimGroupRel_mem_boundedKernel`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCountFun_of_mem_groupBasisSubmodule_sup_groupExtSpan`.
- `Papers.arxiv_2306_15520.FreeGroup.groupDefectK`,
  `Papers.arxiv_2306_15520.FreeGroup.groupDefectM`,
  `Papers.arxiv_2306_15520.FreeGroup.groupDefectLeft`,
  `Papers.arxiv_2306_15520.FreeGroup.groupDefect`,
  `Papers.arxiv_2306_15520.FreeGroup.mem_basisPreWords_of_groupDefect_eq_zero`.

## Source correspondence

- `\label{sec:bas}`, `\label{lemm:fspan}` (`main.tex`):
  `FreeGroup.prelimGroupRel_mem_groupExtSpan`,
  `FreeGroup.elemCountFun_of_mem_groupBasisSubmodule_sup_groupExtSpan`, `FreeGroup.groupDefect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

namespace FreeGroup

section Defect

variable {α : Type*}

/-- Submodule of `FreeGroup.countingSubmodule 𝕜 α` spanned by all left and right extension
relations. -/
noncomputable def groupExtSpan (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    Submodule 𝕜 (countingSubmodule 𝕜 α) :=
  Submodule.span 𝕜 (Set.range (leftExt 𝕜 (α := α)) ∪ Set.range (rightExt 𝕜 (α := α)))

/-- Definitional unfolding of `FreeGroup.groupExtSpan`. -/
theorem groupExtSpan_def (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    groupExtSpan 𝕜 α =
      Submodule.span 𝕜 (Set.range (leftExt 𝕜 (α := α)) ∪ Set.range (rightExt 𝕜 (α := α))) := by
  rfl

/-- Submodule of `FreeGroup.countingSubmodule 𝕜 α` spanned by elementary counting functions of
elements in `basisWords a₁ a₂`. -/
noncomputable def groupBasisSubmodule (𝕜 α : Type*) [Field 𝕜] (a₁ a₂ : α) :
    Submodule 𝕜 (countingSubmodule 𝕜 α) :=
  Submodule.span 𝕜 (Set.range fun w : basisWords a₁ a₂ ↦ elemCountFun 𝕜 α w.1)

/-- Definitional unfolding of `FreeGroup.groupBasisSubmodule`. -/
theorem groupBasisSubmodule_def (𝕜 α : Type*) [Field 𝕜] (a₁ a₂ : α) :
    groupBasisSubmodule 𝕜 α a₁ a₂ =
      Submodule.span 𝕜 (Set.range fun w : basisWords a₁ a₂ ↦ elemCountFun 𝕜 α w.1) := by
  rfl

/-- Every extension relation in `groupExtSpan 𝕜 α` lies in `FreeGroup.boundedKernel 𝕜 α`. -/
theorem groupExtSpan_le_boundedKernel (𝕜 α : Type*) [NormedField 𝕜] [Fintype α] :
    groupExtSpan 𝕜 α ≤ boundedKernel 𝕜 α := by
  rw [groupExtSpan_def, Submodule.span_le]
  refine Set.union_subset ?_ ?_
  · rintro _ ⟨w, rfl⟩; exact leftExt_mem_boundedKernel 𝕜 w
  · rintro _ ⟨w, rfl⟩; exact rightExt_mem_boundedKernel 𝕜 w

/-- Every left extension relation `leftExt 𝕜 w` lies in `groupExtSpan 𝕜 α`. -/
theorem leftExt_mem_groupExtSpan {𝕜 : Type*} [Field 𝕜] [Fintype α] (w : _root_.FreeGroup α) :
    leftExt 𝕜 w ∈ groupExtSpan 𝕜 α := by
  exact Submodule.subset_span (Or.inl ⟨w, rfl⟩)

/-- Every right extension relation `rightExt 𝕜 w` lies in `groupExtSpan 𝕜 α`. -/
theorem rightExt_mem_groupExtSpan {𝕜 : Type*} [Field 𝕜] [Fintype α] (w : _root_.FreeGroup α) :
    rightExt 𝕜 w ∈ groupExtSpan 𝕜 α := by
  exact Submodule.subset_span (Or.inr ⟨w, rfl⟩)

/-- Cast characterization of `leftExt` using an explicit `[DecidableEq α]` instance. -/
theorem leftExt_eq_cast [Fintype α] [DecidableEq α] (𝕜 : Type*) [Field 𝕜]
    (w : _root_.FreeGroup α) :
    leftExt 𝕜 w = elemCountFun 𝕜 α w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
        elemCountFun 𝕜 α (_root_.FreeGroup.mk [s] * w) := by
  rw [leftExt_def]; congr!

/-- Cast characterization of `rightExt` using an explicit `[DecidableEq α]` instance. -/
theorem rightExt_eq_cast [Fintype α] [DecidableEq α] (𝕜 : Type*) [Field 𝕜]
    (w : _root_.FreeGroup α) :
    rightExt 𝕜 w = elemCountFun 𝕜 α w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.getLast? ≠ some (s.1, !s.2)),
        elemCountFun 𝕜 α (w * _root_.FreeGroup.mk [s]) := by
  rw [rightExt_def]; congr!

/-- Preliminary relation eliminating `of a₂` modulo `basisWords a₁ a₂` and extension relations:
`∑_{s ≠ a₁, a₁⁻¹} p_s - ∑_{s₁ ≠ a₁, s₂ ≠ a₁⁻¹, s₁⁻¹} p_{s₁ s₂}` in `countingSubmodule 𝕜 α`. -/
noncomputable def prelimGroupRel (𝕜 : Type*) [Field 𝕜] {α : Type*} [Fintype α] (a₁ : α) :
    countingSubmodule 𝕜 α := by
  classical exact
    ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
      elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) -
    ∑ p ∈ Finset.univ.filter (fun p : (α × Bool) × (α × Bool) ↦
        p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)),
      elemCountFun 𝕜 α (_root_.FreeGroup.mk [p.1] * _root_.FreeGroup.mk [p.2])

/-- Definitional unfolding of `FreeGroup.prelimGroupRel`. -/
theorem prelimGroupRel_def (𝕜 : Type*) [Field 𝕜] {α : Type*} [Fintype α] (a₁ : α) :
    prelimGroupRel 𝕜 a₁ = by
      classical exact
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
          elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) -
        ∑ p ∈ Finset.univ.filter (fun p : (α × Bool) × (α × Bool) ↦
            p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)),
          elemCountFun 𝕜 α (_root_.FreeGroup.mk [p.1] * _root_.FreeGroup.mk [p.2]) := by
  rfl

private lemma prelimGroupRel_eq_cast (𝕜 : Type*) [Field 𝕜] [Fintype α] [DecidableEq α]
    (a₁ : α) :
    prelimGroupRel 𝕜 a₁ =
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
        elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) -
      ∑ p ∈ Finset.univ.filter (fun p : (α × Bool) × (α × Bool) ↦
          p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)),
        elemCountFun 𝕜 α (_root_.FreeGroup.mk [p.1] * _root_.FreeGroup.mk [p.2]) := by
  rw [prelimGroupRel_def]; congr!

private lemma sum_filter_split_point {β M : Type*} [Fintype β] [DecidableEq β] [AddCommMonoid M]
    (p : β → Prop) [DecidablePred p] {x : β} (hx : p x) (f : β → M) :
    ∑ s ∈ Finset.univ.filter p, f s =
      f x + ∑ s ∈ Finset.univ.filter (fun s ↦ s ≠ x ∧ p s), f s := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)]
  congr 1; exact Finset.sum_congr (by ext s; simp [Finset.mem_erase]) (fun _ _ ↦ rfl)

/-- Inverting the sign on the left of an inequality between signed letters is equivalent to
inverting the sign on the right. -/
theorem flip_ne_iff {α : Type*} (s t : α × Bool) :
    (s.1, !s.2) ≠ t ↔ s ≠ (t.1, !t.2) := by
  rcases s with ⟨_, b₁⟩; rcases t with ⟨_, b₂⟩
  cases b₁ <;> cases b₂ <;> simp [ne_eq, Prod.mk.injEq]

private lemma sum_leftExt_mk_filter (𝕜 : Type*) [Field 𝕜] [Fintype α] [DecidableEq α] (a₁ : α) :
    (∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
        leftExt 𝕜 (_root_.FreeGroup.mk [s])) =
      (∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
          elemCountFun 𝕜 α (_root_.FreeGroup.mk [s])) -
        ((∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
            elemCountFun 𝕜 α (_root_.FreeGroup.mk [(a₁, true)] * _root_.FreeGroup.mk [s])) +
          ∑ p ∈ Finset.univ.filter (fun p : (α × Bool) × (α × Bool) ↦
              p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)),
            elemCountFun 𝕜 α (_root_.FreeGroup.mk [p.1] * _root_.FreeGroup.mk [p.2])) := by
  let F₁ : Finset (α × Bool) :=
    Finset.univ.filter fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)
  let G : α × Bool → α × Bool → countingSubmodule 𝕜 α :=
    fun s₁ s₂ ↦ elemCountFun 𝕜 α (_root_.FreeGroup.mk [s₁] * _root_.FreeGroup.mk [s₂])
  have hleft_s : ∀ s ∈ F₁, leftExt 𝕜 (_root_.FreeGroup.mk [s]) =
      elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) - (G (a₁, true) s +
        ∑ t ∈ Finset.univ.filter (fun t : α × Bool ↦ t ≠ (a₁, true) ∧ t ≠ (s.1, !s.2)),
          G t s) := fun s hs ↦ by
    have hhead : (_root_.FreeGroup.mk [s]).toWord.head? = some s := by simp
    have hfilt : (Finset.univ.filter fun t : α × Bool ↦
        (_root_.FreeGroup.mk [s]).toWord.head? ≠ some (t.1, !t.2)) =
        Finset.univ.filter fun t : α × Bool ↦ t ≠ (s.1, !s.2) := by
      rw [hhead]; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Option.some.injEq]
      rw [← ne_eq, ← ne_eq, ne_comm, flip_ne_iff, ne_comm]
    have hmem : (a₁, true) ≠ (s.1, !s.2) := by
      rw [ne_comm, flip_ne_iff]; exact (Finset.mem_filter.mp hs).2.2
    rw [leftExt_eq_cast, hfilt, sum_filter_split_point (fun t : α × Bool ↦ t ≠ (s.1, !s.2)) hmem]
  have hcommon : (∑ s ∈ F₁, ∑ t ∈ Finset.univ.filter (fun t : α × Bool ↦
      t ≠ (a₁, true) ∧ t ≠ (s.1, !s.2)), G t s) =
      ∑ p ∈ Finset.univ.filter (fun p : (α × Bool) × (α × Bool) ↦
          p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)),
        G p.1 p.2 := by
    have h1 : (∑ s ∈ F₁, ∑ t ∈ Finset.univ.filter (fun t ↦
        t ≠ (a₁, true) ∧ t ≠ (s.1, !s.2)), G t s) =
        ∑ s : α × Bool, ∑ t : α × Bool,
          if s ≠ (a₁, true) ∧ s ≠ (a₁, false) ∧ t ≠ (a₁, true) ∧ t ≠ (s.1, !s.2)
          then G t s else 0 := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_filter]
      by_cases hs1 : s = (a₁, true)
      · simp [hs1]
      · by_cases hs2 : s = (a₁, false) <;> simp [hs1, hs2]
    have h2 : ∑ p ∈ Finset.univ.filter (fun p : (α × Bool) × (α × Bool) ↦
        p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)),
        G p.1 p.2 = ∑ t : α × Bool, ∑ s : α × Bool,
          if t ≠ (a₁, true) ∧ s ≠ (a₁, true) ∧ s ≠ (a₁, false) ∧ s ≠ (t.1, !t.2)
          then G t s else 0 := by rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [h1, Finset.sum_comm, h2]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hswap : t ≠ (s.1, !s.2) ↔ s ≠ (t.1, !t.2) := by rw [ne_comm, flip_ne_iff, ne_comm]
    have hiff : (s ≠ (a₁, true) ∧ s ≠ (a₁, false) ∧ t ≠ (a₁, true) ∧ t ≠ (s.1, !s.2)) ↔
        (t ≠ (a₁, true) ∧ s ≠ (a₁, true) ∧ s ≠ (a₁, false) ∧ s ≠ (t.1, !t.2)) := by
      rw [hswap]; tauto
    simp only [hiff]
  change (∑ s ∈ F₁, leftExt 𝕜 (_root_.FreeGroup.mk [s])) =
    (∑ s ∈ F₁, elemCountFun 𝕜 α (_root_.FreeGroup.mk [s])) - ((∑ s ∈ F₁, G (a₁, true) s) +
      ∑ p ∈ Finset.univ.filter (fun p : (α × Bool) × (α × Bool) ↦
          p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)),
        G p.1 p.2)
  rw [Finset.sum_congr rfl hleft_s, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcommon]

private lemma leftExt_sub_rightExt_of (𝕜 : Type*) [Field 𝕜] [Fintype α] [DecidableEq α] (a₁ : α) :
    leftExt 𝕜 (_root_.FreeGroup.of a₁) - rightExt 𝕜 (_root_.FreeGroup.of a₁) =
      (∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
          elemCountFun 𝕜 α (_root_.FreeGroup.mk [(a₁, true)] * _root_.FreeGroup.mk [s])) -
        ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
          elemCountFun 𝕜 α (_root_.FreeGroup.mk [s] * _root_.FreeGroup.mk [(a₁, true)]) := by
  let F₁ : Finset (α × Bool) :=
    Finset.univ.filter fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)
  let G : α × Bool → α × Bool → countingSubmodule 𝕜 α :=
    fun s₁ s₂ ↦ elemCountFun 𝕜 α (_root_.FreeGroup.mk [s₁] * _root_.FreeGroup.mk [s₂])
  have hfil_l : (Finset.univ.filter fun s : α × Bool ↦
      (_root_.FreeGroup.of a₁).toWord.head? ≠ some (s.1, !s.2)) =
      Finset.univ.filter fun s : α × Bool ↦ s ≠ (a₁, false) := by
    ext ⟨s₁, s₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, _root_.FreeGroup.toWord_of,
      List.head?_cons, Option.some.injEq, Prod.mk.injEq, ne_eq, not_and]
    cases s₂ <;> simp [eq_comm]
  have hfil_r : (Finset.univ.filter fun s : α × Bool ↦
      (_root_.FreeGroup.of a₁).toWord.getLast? ≠ some (s.1, !s.2)) =
      Finset.univ.filter fun s : α × Bool ↦ s ≠ (a₁, false) := by
    ext ⟨s₁, s₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, _root_.FreeGroup.toWord_of,
      List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq, ne_eq, not_and]
    cases s₂ <;> simp [eq_comm]
  have hsplit : ∀ H : α × Bool → countingSubmodule 𝕜 α,
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, false)), H s =
        H (a₁, true) + ∑ s ∈ F₁, H s := fun H ↦ by
    simpa [F₁] using sum_filter_split_point (fun s : α × Bool ↦ s ≠ (a₁, false)) (by simp) H
  rw [leftExt_eq_cast, rightExt_eq_cast, hfil_l, hfil_r]
  have hof_mk : _root_.FreeGroup.of a₁ = _root_.FreeGroup.mk [(a₁, true)] := rfl
  change _ = ∑ s ∈ F₁, G (a₁, true) s - ∑ s ∈ F₁, G s (a₁, true)
  rw [show (∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, false)),
      elemCountFun 𝕜 α (_root_.FreeGroup.mk [s] * _root_.FreeGroup.of a₁)) =
      G (a₁, true) (a₁, true) + ∑ s ∈ F₁, G s (a₁, true)
    by rw [hof_mk]; exact hsplit (fun s ↦ G s (a₁, true)),
    show (∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, false)),
      elemCountFun 𝕜 α (_root_.FreeGroup.of a₁ * _root_.FreeGroup.mk [s])) =
      G (a₁, true) (a₁, true) + ∑ s ∈ F₁, G (a₁, true) s
    by rw [hof_mk]; exact hsplit (fun s ↦ G (a₁, true) s)]
  abel

private lemma prelimGroupRel_eq_sum_leftExt (𝕜 : Type*) [Field 𝕜] [Fintype α] [DecidableEq α]
    (a₁ : α) :
    prelimGroupRel 𝕜 a₁ =
      (∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
        leftExt 𝕜 (_root_.FreeGroup.mk [s])) +
        leftExt 𝕜 (_root_.FreeGroup.of a₁) - rightExt 𝕜 (_root_.FreeGroup.of a₁) := by
  let F₁ : Finset (α × Bool) :=
    Finset.univ.filter fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)
  let F₂ : Finset ((α × Bool) × (α × Bool)) :=
    Finset.univ.filter fun p : (α × Bool) × (α × Bool) ↦
      p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)
  let G : α × Bool → α × Bool → countingSubmodule 𝕜 α :=
    fun s₁ s₂ ↦ elemCountFun 𝕜 α (_root_.FreeGroup.mk [s₁] * _root_.FreeGroup.mk [s₂])
  have hsum_F₂ : ∑ p ∈ F₂, G p.1 p.2 = ∑ s ∈ F₁, G s (a₁, true) +
      ∑ p ∈ Finset.univ.filter (fun p : (α × Bool) × (α × Bool) ↦
          p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)),
        G p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not F₂ (fun p ↦ p.2 = (a₁, true))]
    have hpart2 : F₂.filter (fun p ↦ ¬p.2 = (a₁, true)) = Finset.univ.filter (fun p ↦
        p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)) := by
      ext p; simp only [F₂, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]; tauto
    have hfil : F₂.filter (fun p ↦ p.2 = (a₁, true)) =
        Finset.univ.filter fun p : (α × Bool) × (α × Bool) ↦ p.1 ∈ F₁ ∧ p.2 = (a₁, true) := by
      ext ⟨s₁, s₂⟩; simp only [F₂, F₁, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      constructor
      · rintro ⟨⟨h1, _, h3⟩, rfl⟩; refine ⟨⟨h1, fun h ↦ h3 (by rw [h]; rfl)⟩, rfl⟩
      · rintro ⟨⟨h1, h2⟩, rfl⟩; refine ⟨⟨h1, by simp, fun h ↦ ?_⟩, rfl⟩
        rcases s₁ with ⟨_, b⟩
        cases b with
        | false => simp only [Bool.not_false, Prod.mk.injEq, and_true] at h; exact h2 (by rw [h])
        | true => simp at h
    rw [hfil, hpart2, Finset.sum_filter, Fintype.sum_prod_type]
    have hsum1 : ∑ s₁ : α × Bool, ∑ s₂ : α × Bool,
        (if s₁ ∈ F₁ ∧ s₂ = (a₁, true) then G s₁ s₂ else 0) = ∑ s ∈ F₁, G s (a₁, true) := by
      dsimp only [F₁]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      by_cases hs₁ : s₁ ≠ (a₁, true) ∧ s₁ ≠ (a₁, false) <;> simp [F₁, hs₁]
    rw [hsum1]
  rw [prelimGroupRel_eq_cast]
  change ∑ s ∈ F₁, elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) - ∑ p ∈ F₂, G p.1 p.2 =
    (∑ s ∈ F₁, leftExt 𝕜 (_root_.FreeGroup.mk [s])) +
      leftExt 𝕜 (_root_.FreeGroup.of a₁) - rightExt 𝕜 (_root_.FreeGroup.of a₁)
  have hL := sum_leftExt_mk_filter 𝕜 a₁
  have hD := leftExt_sub_rightExt_of 𝕜 a₁
  dsimp only [F₁, F₂, G] at hsum_F₂ ⊢
  rw [show (∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
        leftExt 𝕜 (_root_.FreeGroup.mk [s])) + leftExt 𝕜 (_root_.FreeGroup.of a₁) -
        rightExt 𝕜 (_root_.FreeGroup.of a₁) =
      (∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)),
        leftExt 𝕜 (_root_.FreeGroup.mk [s])) +
        (leftExt 𝕜 (_root_.FreeGroup.of a₁) - rightExt 𝕜 (_root_.FreeGroup.of a₁)) by abel,
    hL, hD, hsum_F₂]
  abel

/-- The preliminary relation `prelimGroupRel 𝕜 a₁` lies in `groupExtSpan 𝕜 α`. -/
theorem prelimGroupRel_mem_groupExtSpan (𝕜 : Type*) [Field 𝕜] {α : Type*} [Fintype α]
    (a₁ : α) : prelimGroupRel 𝕜 a₁ ∈ groupExtSpan 𝕜 α := by
  classical
  rw [prelimGroupRel_eq_sum_leftExt]
  exact Submodule.sub_mem _
    (Submodule.add_mem _
      (Submodule.sum_mem _ fun s _ ↦ leftExt_mem_groupExtSpan (_root_.FreeGroup.mk [s]))
      (leftExt_mem_groupExtSpan (_root_.FreeGroup.of a₁)))
    (rightExt_mem_groupExtSpan (_root_.FreeGroup.of a₁))

/-- The preliminary relation `prelimGroupRel 𝕜 a₁` lies in `FreeGroup.boundedKernel 𝕜 α`. -/
theorem prelimGroupRel_mem_boundedKernel (𝕜 : Type*) [NormedField 𝕜] {α : Type*} [Fintype α]
    (a₁ : α) : prelimGroupRel 𝕜 a₁ ∈ boundedKernel 𝕜 α := by
  exact groupExtSpan_le_boundedKernel 𝕜 α (prelimGroupRel_mem_groupExtSpan 𝕜 a₁)

/-- For distinct letters `a₁ ≠ a₂`, `elemCountFun 𝕜 α (of a₂)` lies in
`groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α`. -/
theorem elemCountFun_of_mem_groupBasisSubmodule_sup_groupExtSpan (𝕜 : Type*) [Field 𝕜]
    {α : Type*} [Fintype α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂) :
    elemCountFun 𝕜 α (_root_.FreeGroup.of a₂) ∈
      groupBasisSubmodule 𝕜 α a₁ a₂ ⊔ groupExtSpan 𝕜 α := by
  classical
  let F₁ : Finset (α × Bool) :=
    Finset.univ.filter fun s : α × Bool ↦ s ≠ (a₁, true) ∧ s ≠ (a₁, false)
  let F₂ : Finset ((α × Bool) × (α × Bool)) :=
    Finset.univ.filter fun p : (α × Bool) × (α × Bool) ↦
      p.1 ≠ (a₁, true) ∧ p.2 ≠ (a₁, false) ∧ p.2 ≠ (p.1.1, !p.1.2)
  have ha₂_mem : (a₂, true) ∈ F₁ := by simp [F₁, h₁₂.symm]
  have hs_basis : ∀ s ∈ F₁.erase (a₂, true), _root_.FreeGroup.mk [s] ∈ basisWords a₁ a₂ := by
    intro s hs
    obtain ⟨hs_ne2, hs_mem⟩ := Finset.mem_erase.mp hs
    obtain ⟨hs1, hs2⟩ := (Finset.mem_filter.mp hs_mem).2
    refine (mem_basisWords_iff a₁ a₂ (_root_.FreeGroup.mk [s])).mpr ⟨Or.inl ?_, fun heq ↦ ?_⟩
    · refine (mem_basisPreWords_iff a₁ a₂ (_root_.FreeGroup.mk [s])).mpr ?_
      rw [_root_.FreeGroup.toWord_mk, _root_.FreeGroup.reduce_singleton]
      exact ⟨by simpa using hs1, fun h ↦ by have := h.length_le; simp at this,
        by simpa using hs2, fun h ↦ by have := h.length_le; simp at this⟩
    · have := congrArg _root_.FreeGroup.toWord heq
      simp only [_root_.FreeGroup.toWord_mk, _root_.FreeGroup.reduce_singleton,
        _root_.FreeGroup.toWord_of, List.cons.injEq, and_true] at this
      exact hs_ne2 this
  have hp_basis : ∀ p ∈ F₂,
      _root_.FreeGroup.mk [p.1] * _root_.FreeGroup.mk [p.2] ∈ basisWords a₁ a₂ := by
    rintro ⟨s₁, s₂⟩ hp
    obtain ⟨hp1, hp2, hpne⟩ := (Finset.mem_filter.mp hp).2
    have hword : (_root_.FreeGroup.mk [s₁] * _root_.FreeGroup.mk [s₂]).toWord = [s₁, s₂] := by
      rw [_root_.FreeGroup.toWord_mk_mul_eq, _root_.FreeGroup.toWord_mk,
        _root_.FreeGroup.reduce_singleton]
      split_ifs with h
      · simp only [List.head?_cons, Option.some.injEq] at h
        dsimp only at hpne; exact (hpne h).elim
      · rfl
    refine (mem_basisWords_iff a₁ a₂ _).mpr ⟨Or.inl ?_, fun heq ↦ ?_⟩
    · refine (mem_basisPreWords_iff a₁ a₂ _).mpr ?_
      rw [hword]; refine ⟨by simpa using hp1, ?_, by simpa using hp2, ?_⟩
      · rintro ⟨t, ht⟩
        cases t with
        | nil => simp only [List.append_nil, List.cons.injEq] at ht; exact hp2 ht.2.1.symm
        | cons _ _ => have := congrArg List.length ht; simp at this
      · rintro ⟨t, ht⟩
        cases t with
        | nil => simp only [List.nil_append, List.cons.injEq] at ht; exact hp1 ht.1.symm
        | cons _ _ => have := congrArg List.length ht; simp at this
    · have := congrArg (fun x : _root_.FreeGroup α ↦ x.toWord.length) heq
      rw [hword, _root_.FreeGroup.toWord_of] at this; simp at this
  have hdecomp : elemCountFun 𝕜 α (_root_.FreeGroup.of a₂) = prelimGroupRel 𝕜 a₁ +
      ∑ p ∈ F₂, elemCountFun 𝕜 α (_root_.FreeGroup.mk [p.1] * _root_.FreeGroup.mk [p.2]) -
      ∑ s ∈ F₁.erase (a₂, true), elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) := by
    rw [prelimGroupRel_eq_cast]
    change elemCountFun 𝕜 α (_root_.FreeGroup.of a₂) =
      (∑ s ∈ F₁, elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) -
        ∑ p ∈ F₂, elemCountFun 𝕜 α (_root_.FreeGroup.mk [p.1] * _root_.FreeGroup.mk [p.2])) +
      ∑ p ∈ F₂, elemCountFun 𝕜 α (_root_.FreeGroup.mk [p.1] * _root_.FreeGroup.mk [p.2]) -
      ∑ s ∈ F₁.erase (a₂, true), elemCountFun 𝕜 α (_root_.FreeGroup.mk [s])
    rw [← Finset.add_sum_erase F₁ (fun s ↦ elemCountFun 𝕜 α (_root_.FreeGroup.mk [s])) ha₂_mem]
    have hof : _root_.FreeGroup.of a₂ = _root_.FreeGroup.mk [(a₂, true)] := rfl
    rw [hof]; abel
  rw [hdecomp]
  exact Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.mem_sup_right (prelimGroupRel_mem_groupExtSpan 𝕜 a₁))
      (Submodule.sum_mem _ fun p hp ↦
        Submodule.mem_sup_left (Submodule.subset_span ⟨⟨_, hp_basis p hp⟩, rfl⟩)))
    (Submodule.sum_mem _ fun s hs ↦
      Submodule.mem_sup_left (Submodule.subset_span ⟨⟨_, hs_basis s hs⟩, rfl⟩))

/-- Length of the longest leading run of `(a₁, true)` in a signed word `L`. -/
def groupDefectK [DecidableEq α] (a₁ : α) : List (α × Bool) → ℕ
  | [] => 0
  | x :: xs => if x = (a₁, true) then groupDefectK a₁ xs + 1 else 0

/-- Number of consecutive leading `[(a₂, true), (a₁, false)]` pairs in a signed word `L`. -/
def groupDefectM [DecidableEq α] (a₁ a₂ : α) : List (α × Bool) → ℕ
  | x :: y :: xs =>
    if x = (a₂, true) ∧ y = (a₁, false) then groupDefectM a₁ a₂ xs + 1 else 0
  | _ => 0

/-- Left-hand group defect `k + m` of a signed word `L` relative to `(a₁, a₂)`. -/
def groupDefectLeft [DecidableEq α] (a₁ a₂ : α) (L : List (α × Bool)) : ℕ :=
  groupDefectK a₁ L + groupDefectM a₁ a₂ (L.drop (groupDefectK a₁ L))

/-- Definitional unfolding of `FreeGroup.groupDefectLeft`. -/
theorem groupDefectLeft_def [DecidableEq α] (a₁ a₂ : α) (L : List (α × Bool)) :
    groupDefectLeft a₁ a₂ L =
      groupDefectK a₁ L + groupDefectM a₁ a₂ (L.drop (groupDefectK a₁ L)) := by
  rfl

/-- Total group defect `||w|| = k_w + m_w + k'_w + m'_w` of `w : _root_.FreeGroup α` relative to
`(a₁, a₂)`. -/
noncomputable def groupDefect (a₁ a₂ : α) (w : _root_.FreeGroup α) : ℕ := by
  classical exact
    groupDefectLeft a₁ a₂ w.toWord + groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev w.toWord)

/-- Definitional unfolding of `FreeGroup.groupDefect`. -/
theorem groupDefect_def (a₁ a₂ : α) (w : _root_.FreeGroup α) :
    groupDefect a₁ a₂ w = by
      classical exact
        groupDefectLeft a₁ a₂ w.toWord +
          groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev w.toWord) := by
  rfl

/-- Evaluation of `FreeGroup.groupDefect` under an explicit `[DecidableEq α]` instance. -/
theorem groupDefect_eq [DecidableEq α] (a₁ a₂ : α) (w : _root_.FreeGroup α) :
    groupDefect a₁ a₂ w =
      groupDefectLeft a₁ a₂ w.toWord +
        groupDefectLeft a₁ a₂ (_root_.FreeGroup.invRev w.toWord) := by
  rw [groupDefect_def]; congr!

@[simp] theorem groupDefectK_nil [DecidableEq α] (a₁ : α) : groupDefectK a₁ [] = 0 := by rfl

@[simp] theorem groupDefectK_cons [DecidableEq α] (a₁ : α) (x : α × Bool) (xs : List (α × Bool)) :
    groupDefectK a₁ (x :: xs) = if x = (a₁, true) then groupDefectK a₁ xs + 1 else 0 := by
  rfl

@[simp] theorem groupDefectM_nil [DecidableEq α] (a₁ a₂ : α) : groupDefectM a₁ a₂ [] = 0 := by rfl

@[simp] theorem groupDefectM_singleton [DecidableEq α] (a₁ a₂ : α) (x : α × Bool) :
    groupDefectM a₁ a₂ [x] = 0 := by rfl

@[simp] theorem groupDefectM_cons_cons [DecidableEq α] (a₁ a₂ : α) (x y : α × Bool)
    (xs : List (α × Bool)) :
    groupDefectM a₁ a₂ (x :: y :: xs) =
      if x = (a₂, true) ∧ y = (a₁, false) then groupDefectM a₁ a₂ xs + 1 else 0 := by
  rfl

private lemma invRev_cons_eq (x : α × Bool) (L : List (α × Bool)) :
    _root_.FreeGroup.invRev (x :: L) = _root_.FreeGroup.invRev L ++ [(x.1, !x.2)] := by
  simp [_root_.FreeGroup.invRev]

private lemma invRev_ne_nil_iff {L : List (α × Bool)} :
    _root_.FreeGroup.invRev L ≠ [] ↔ L ≠ [] := by
  simp [_root_.FreeGroup.invRev]

/-- The head of `invRev L` is `some (a, b)` iff the last element of `L` is `some (a, !b)`. -/
theorem invRev_head?_eq_some_iff {L : List (α × Bool)} {a : α} {b : Bool} :
    (_root_.FreeGroup.invRev L).head? = some (a, b) ↔ L.getLast? = some (a, !b) := by
  rw [_root_.FreeGroup.invRev, List.head?_reverse, List.getLast?_map]
  cases L.getLast? with
  | none => simp
  | some p => rcases p with ⟨_, p₂⟩; cases p₂ <;> cases b <;> simp

/-- The head of `invRev L` is not `some (a, b)` iff the last element of `L` is not `some (a, !b)`.
-/
theorem invRev_head?_ne_iff {L : List (α × Bool)} {a : α} {b : Bool} :
    (_root_.FreeGroup.invRev L).head? ≠ some (a, b) ↔ L.getLast? ≠ some (a, !b) := by
  constructor
  · intro h heq; exact h (invRev_head?_eq_some_iff.mpr heq)
  · intro h heq; exact h (invRev_head?_eq_some_iff.mp heq)

/-- The last element of `invRev L` is not `some (a, b)` iff the head of `L` is not `some (a, !b)`.
-/
theorem invRev_getLast?_ne_iff {L : List (α × Bool)} {a : α} {b : Bool} :
    (_root_.FreeGroup.invRev L).getLast? ≠ some (a, b) ↔ L.head? ≠ some (a, !b) := by
  rw [ne_eq, _root_.FreeGroup.invRev, List.getLast?_reverse, List.head?_map]
  cases L.head? with
  | none => simp
  | some p => rcases p with ⟨_, p₂⟩; cases p₂ <;> cases b <;> simp

private lemma groupDefectK_le_length [DecidableEq α] (a₁ : α) :
    ∀ L : List (α × Bool), groupDefectK a₁ L ≤ L.length
  | [] => le_rfl
  | x :: xs => by
    simp only [groupDefectK_cons, List.length_cons]; split_ifs
    · exact Nat.succ_le_succ (groupDefectK_le_length a₁ xs)
    · exact Nat.zero_le _

/-- `groupDefectK a₁ L = 0` iff `L.head? ≠ some (a₁, true)`. -/
theorem groupDefectK_eq_zero_iff [DecidableEq α] (a₁ : α) :
    ∀ L : List (α × Bool), groupDefectK a₁ L = 0 ↔ L.head? ≠ some (a₁, true) := by
  intro L
  cases L with
  | nil => simp
  | cons x xs =>
    simp only [groupDefectK_cons, List.head?_cons, Option.some.injEq, ne_eq]
    split_ifs with h <;> simp [h]

private lemma groupDefectM_eq_zero_iff [DecidableEq α] (a₁ a₂ : α) :
    ∀ L : List (α × Bool), groupDefectM a₁ a₂ L = 0 ↔ ¬([(a₂, true), (a₁, false)] <+: L)
  | [] => by simp
  | [_] => by
    simp only [groupDefectM_singleton, true_iff]; intro h; have := h.length_le; simp at this
  | x :: y :: xs => by
    simp only [groupDefectM_cons_cons]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp
    · simp only [true_iff]; rintro ⟨t, ht⟩
      simp only [List.cons_append, List.cons.injEq] at ht; exact h ⟨ht.1.symm, ht.2.1.symm⟩

/-- `groupDefectLeft a₁ a₂ L = 0` iff `L` neither starts with `(a₁, true)` nor with
`[(a₂, true), (a₁, false)]`. -/
theorem groupDefectLeft_eq_zero_iff [DecidableEq α] (a₁ a₂ : α) (L : List (α × Bool)) :
    groupDefectLeft a₁ a₂ L = 0 ↔
      L.head? ≠ some (a₁, true) ∧ ¬([(a₂, true), (a₁, false)] <+: L) := by
  rw [groupDefectLeft_def, Nat.add_eq_zero_iff]
  constructor
  · rintro ⟨hk, hm⟩; rw [hk, List.drop_zero] at hm
    exact ⟨(groupDefectK_eq_zero_iff a₁ L).mp hk, (groupDefectM_eq_zero_iff a₁ a₂ L).mp hm⟩
  · rintro ⟨hhead, hpre⟩
    have hk : groupDefectK a₁ L = 0 := (groupDefectK_eq_zero_iff a₁ L).mpr hhead
    refine ⟨hk, ?_⟩; rw [hk, List.drop_zero]; exact (groupDefectM_eq_zero_iff a₁ a₂ L).mpr hpre

/-- Element `w : _root_.FreeGroup α` with `groupDefect a₁ a₂ w = 0` lies in `basisPreWords a₁ a₂`.
-/
theorem mem_basisPreWords_of_groupDefect_eq_zero {a₁ a₂ : α} {w : _root_.FreeGroup α}
    (hw : groupDefect a₁ a₂ w = 0) : w ∈ basisPreWords a₁ a₂ := by
  classical
  rw [groupDefect_eq, Nat.add_eq_zero_iff, groupDefectLeft_eq_zero_iff,
    groupDefectLeft_eq_zero_iff] at hw
  rcases hw with ⟨⟨hhead, hpre⟩, ⟨hhead_inv, hpre_inv⟩⟩
  refine (mem_basisPreWords_iff a₁ a₂ w).mpr
    ⟨hhead, hpre, invRev_head?_ne_iff.mp hhead_inv, ?_⟩
  rintro ⟨t, ht⟩; apply hpre_inv; refine ⟨_root_.FreeGroup.invRev t, ?_⟩
  have hinv12 : _root_.FreeGroup.invRev [(a₁, true), (a₂, false)] =
      [(a₂, true), (a₁, false)] := rfl
  simpa [_root_.FreeGroup.invRev_append, hinv12] using congrArg _root_.FreeGroup.invRev ht

private lemma groupDefectK_eq_length_iff [DecidableEq α] (a₁ : α) :
    ∀ L : List (α × Bool), groupDefectK a₁ L = L.length ↔ ∀ x ∈ L, x = (a₁, true)
  | [] => by simp
  | x :: xs => by
    simp only [groupDefectK_cons, List.length_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with h <;> simp [h, groupDefectK_eq_length_iff a₁ xs]

private lemma groupDefectK_append_of_lt [DecidableEq α] (a₁ : α) :
    ∀ L B : List (α × Bool),
      groupDefectK a₁ L < L.length → groupDefectK a₁ (L ++ B) = groupDefectK a₁ L
  | [], _, h => by simp at h
  | x :: xs, B, h => by
    simp only [List.cons_append, groupDefectK_cons] at h ⊢
    split_ifs with hx
    · exact congrArg (· + 1) (groupDefectK_append_of_lt a₁ xs B (by simpa [hx] using h))
    · rfl

private lemma groupDefectK_append_of_head?_ne [DecidableEq α] {a₁ : α} {B : List (α × Bool)}
    (hB : B.head? ≠ some (a₁, true)) :
    ∀ L : List (α × Bool), groupDefectK a₁ (L ++ B) = groupDefectK a₁ L
  | [] => by simpa using (groupDefectK_eq_zero_iff a₁ B).mpr hB
  | x :: xs => by
    simp only [List.cons_append, groupDefectK_cons]
    split_ifs <;> simp [groupDefectK_append_of_head?_ne hB xs]

private lemma groupDefectM_le_append [DecidableEq α] (a₁ a₂ : α) :
    ∀ U B : List (α × Bool), groupDefectM a₁ a₂ U ≤ groupDefectM a₁ a₂ (U ++ B)
  | [], _ => Nat.zero_le _
  | [_], _ => Nat.zero_le _
  | x :: y :: xs, B => by
    simp only [List.cons_append, groupDefectM_cons_cons]; split_ifs
    · exact Nat.succ_le_succ (groupDefectM_le_append a₁ a₂ xs B)
    · exact Nat.zero_le _

private lemma groupDefectM_append_of_head?_eq [DecidableEq α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂)
    {B : List (α × Bool)} (hB : B.head? = some (a₁, true)) :
    ∀ U : List (α × Bool), groupDefectM a₁ a₂ (U ++ B) = groupDefectM a₁ a₂ U
  | [] => by
    cases B with
    | nil => simp at hB
    | cons b bs => rw [List.head?_cons, Option.some.injEq] at hB; subst b; cases bs <;> simp [h₁₂]
  | [_] => by
    cases B with
    | nil => simp at hB
    | cons b bs => rw [List.head?_cons, Option.some.injEq] at hB; subst b; simp
  | x :: y :: xs => by
    simp only [List.cons_append, groupDefectM_cons_cons]; split_ifs
    · rw [groupDefectM_append_of_head?_eq h₁₂ hB xs]
    · rfl

private lemma groupDefectM_append_singleton_of_ne [DecidableEq α] (a₁ a₂ : α) {s : α × Bool}
    (hs : s ≠ (a₁, false)) :
    ∀ U : List (α × Bool), groupDefectM a₁ a₂ (U ++ [s]) = groupDefectM a₁ a₂ U
  | [] => by simp
  | [_] => by simp [hs]
  | x :: y :: xs => by
    simp only [List.cons_append, groupDefectM_cons_cons]; split_ifs
    · rw [groupDefectM_append_singleton_of_ne a₁ a₂ hs xs]
    · rfl

/-- Prepending `(a₁, true)` increases `groupDefectLeft a₁ a₂` by `1`. -/
theorem groupDefectLeft_cons_self [DecidableEq α] (a₁ a₂ : α) (V : List (α × Bool)) :
    groupDefectLeft a₁ a₂ ((a₁, true) :: V) = groupDefectLeft a₁ a₂ V + 1 := by
  simp only [groupDefectLeft_def, groupDefectK_cons, ↓reduceIte, List.drop_succ_cons]; omega

/-- Prepending `s ≠ (a₁, true)` to `V` whose head is not `(a₁, false)` gives zero left defect. -/
theorem groupDefectLeft_cons_of_ne [DecidableEq α] {a₁ a₂ : α} {s : α × Bool}
    (hs : s ≠ (a₁, true)) {V : List (α × Bool)} (hV : V.head? ≠ some (a₁, false)) :
    groupDefectLeft a₁ a₂ (s :: V) = 0 := by
  rw [groupDefectLeft_eq_zero_iff]; refine ⟨by simpa using hs, ?_⟩
  rintro ⟨t, ht⟩
  cases V with
  | nil => have := congrArg List.length ht; simp at this
  | cons _ _ => simp only [List.cons_append, List.cons.injEq] at ht; exact hV (by simp [ht.2.1])

/-- Appending `B` whose head is not `(a₁, true)` does not decrease `groupDefectLeft a₁ a₂`. -/
theorem groupDefectLeft_append_of_head?_ne [DecidableEq α] (a₁ a₂ : α)
    {B : List (α × Bool)} (hB : B.head? ≠ some (a₁, true)) (L : List (α × Bool)) :
    groupDefectLeft a₁ a₂ L ≤ groupDefectLeft a₁ a₂ (L ++ B) := by
  rw [groupDefectLeft_def, groupDefectLeft_def, groupDefectK_append_of_head?_ne hB L,
    List.drop_append_of_le_length (groupDefectK_le_length a₁ L)]
  exact Nat.add_le_add_left (groupDefectM_le_append a₁ a₂ _ B) _

/-- Replacing a trailing `(a₁, false)` on a nonempty word whose last letter is not `(a₁, true)` by
any `s ≠ (a₁, false)` does not increase `groupDefectLeft a₁ a₂`. -/
theorem groupDefectLeft_append_singleton_of_getLast?_ne [DecidableEq α] (a₁ a₂ : α)
    {V : List (α × Bool)} (hV_ne : V ≠ []) (hV_last : V.getLast? ≠ some (a₁, true))
    {s : α × Bool} (hs : s ≠ (a₁, false)) :
    groupDefectLeft a₁ a₂ (V ++ [s]) ≤ groupDefectLeft a₁ a₂ (V ++ [(a₁, false)]) := by
  have hlt : groupDefectK a₁ V < V.length := by
    refine lt_of_le_of_ne (groupDefectK_le_length a₁ V) ?_
    rw [ne_eq, groupDefectK_eq_length_iff]; intro hall
    rcases List.eq_nil_or_concat V with rfl | ⟨U, x, hU⟩
    · exact hV_ne rfl
    · rw [List.concat_eq_append] at hU
      exact hV_last (by rw [hU, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton, hall x (by rw [hU]; simp)])
  rw [groupDefectLeft_def, groupDefectLeft_def, groupDefectK_append_of_lt a₁ V [s] hlt,
    groupDefectK_append_of_lt a₁ V [(a₁, false)] hlt, List.drop_append_of_le_length hlt.le,
    List.drop_append_of_le_length hlt.le, groupDefectM_append_singleton_of_ne a₁ a₂ hs]
  exact Nat.add_le_add_left (groupDefectM_le_append a₁ a₂ _ [(a₁, false)]) _

/-- For `a₁ ≠ a₂`, appending `B` starting with `(a₁, true)` to nonempty `U` not starting with
`(a₁, true)` yields `groupDefectLeft a₁ a₂ (U ++ B) = groupDefectM a₁ a₂ U`. -/
theorem groupDefectLeft_append_of_head?_eq_of_ne [DecidableEq α] {a₁ a₂ : α} (h₁₂ : a₁ ≠ a₂)
    {U B : List (α × Bool)} (hU_ne : U ≠ []) (hU_head : U.head? ≠ some (a₁, true))
    (hB : B.head? = some (a₁, true)) :
    groupDefectLeft a₁ a₂ (U ++ B) = groupDefectM a₁ a₂ U := by
  have hhead_UB : (U ++ B).head? ≠ some (a₁, true) := by
    cases U with
    | nil => exact (hU_ne rfl).elim
    | cons _ _ => simpa using hU_head
  rw [groupDefectLeft_def, (groupDefectK_eq_zero_iff a₁ (U ++ B)).mpr hhead_UB, List.drop_zero,
    zero_add, groupDefectM_append_of_head?_eq h₁₂ hB U]

/-- Expresses `elemCountFun 𝕜 α (mk [a] * v)` via `elemCountFun 𝕜 α v`, `leftExt 𝕜 v`, and the
remaining reduced left extensions. -/
theorem elemCountFun_mk_mul_eq_sub_leftExt (𝕜 : Type*) [Field 𝕜] [DecidableEq α]
    [Fintype α] (a : α × Bool) (v : _root_.FreeGroup α) (hred : v.toWord.head? ≠ some (a.1, !a.2)) :
    elemCountFun 𝕜 α (_root_.FreeGroup.mk [a] * v) = elemCountFun 𝕜 α v - leftExt 𝕜 v -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦
          s ≠ a ∧ v.toWord.head? ≠ some (s.1, !s.2)),
        elemCountFun 𝕜 α (_root_.FreeGroup.mk [s] * v) := by
  rw [leftExt_eq_cast,
    sum_filter_split_point (fun s : α × Bool ↦ v.toWord.head? ≠ some (s.1, !s.2)) hred]
  abel

/-- Expresses `elemCountFun 𝕜 α (v * mk [a])` via `elemCountFun 𝕜 α v`, `rightExt 𝕜 v`, and the
remaining reduced right extensions. -/
theorem elemCountFun_mul_mk_eq_sub_rightExt (𝕜 : Type*) [Field 𝕜] [DecidableEq α]
    [Fintype α] (a : α × Bool) (v : _root_.FreeGroup α)
    (hred : v.toWord.getLast? ≠ some (a.1, !a.2)) :
    elemCountFun 𝕜 α (v * _root_.FreeGroup.mk [a]) = elemCountFun 𝕜 α v - rightExt 𝕜 v -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦
          s ≠ a ∧ v.toWord.getLast? ≠ some (s.1, !s.2)),
        elemCountFun 𝕜 α (v * _root_.FreeGroup.mk [s]) := by
  rw [rightExt_eq_cast,
    sum_filter_split_point (fun s : α × Bool ↦ v.toWord.getLast? ≠ some (s.1, !s.2)) hred]
  abel

/-- Any infix `V` of `w.toWord` is already reduced, so `(mk V).toWord = V`. -/
theorem toWord_mk_of_infix [DecidableEq α] (w : _root_.FreeGroup α) {V : List (α × Bool)}
    (hinf : V <:+: w.toWord) : (_root_.FreeGroup.mk V).toWord = V := by
  rw [_root_.FreeGroup.toWord_mk]
  exact ((_root_.FreeGroup.isReduced_toWord (x := w)).infix hinf).reduce_eq

end Defect

end FreeGroup

end Papers.arxiv_2306_15520
