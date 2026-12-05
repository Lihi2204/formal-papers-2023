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

public import Papers.arxiv_2306_15520.GroupWordCount
public import Papers.arxiv_2306_15520.MonoidSpaces

/-!
# Free Group Counting Function Spaces, Bounded Kernels, and Extension Relations

The free group counting function vector space `C(F)`, the bounded-function kernel `K(F)`, the
quotient space `Ĉ(F) = C(F) ⧸ K(F)`, left and right extension relations `l_w` and `r_w` on reduced
words, and the canonical basis word sets `W̄'` and `W̄` for free groups.

## Main declarations

- `Papers.arxiv_2306_15520.FreeGroup.countingSubmodule`,
  `Papers.arxiv_2306_15520.FreeGroup.elemCountFun`,
  `Papers.arxiv_2306_15520.FreeGroup.linearIndependent_elemCount_ne_one`,
  `Papers.arxiv_2306_15520.FreeGroup.countingBasis`,
  `Papers.arxiv_2306_15520.FreeGroup.boundedKernel`,
  `Papers.arxiv_2306_15520.FreeGroup.mem_boundedKernel_iff_memℓp`,
  `Papers.arxiv_2306_15520.FreeGroup.quotCounting`,
  `Papers.arxiv_2306_15520.FreeGroup.quotElemCount`.
- `Papers.arxiv_2306_15520.FreeGroup.leftExtFun`,
  `Papers.arxiv_2306_15520.FreeGroup.rightExtFun`,
  `Papers.arxiv_2306_15520.FreeGroup.leftExt`,
  `Papers.arxiv_2306_15520.FreeGroup.rightExt`,
  `Papers.arxiv_2306_15520.FreeGroup.leftExt_mem_boundedKernel`,
  `Papers.arxiv_2306_15520.FreeGroup.rightExt_mem_boundedKernel`.
- `Papers.arxiv_2306_15520.FreeGroup.basisPreWords`,
  `Papers.arxiv_2306_15520.FreeGroup.basisWords`.

## Source correspondence

- `\label{eq:cdef}` (`main.tex`):
  `FreeGroup.countingSubmodule`.
- `\label{teor:ker}` (`main.tex`):
  `FreeGroup.leftExt`, `FreeGroup.rightExt`.
- `\label{teor:bas}` (`main.tex`):
  `FreeGroup.basisPreWords`, `FreeGroup.basisWords`.
- `\label{lemm:cbas}` (`main.tex`):
  `FreeGroup.linearIndependent_elemCount_ne_one`, `FreeGroup.countingBasis`.
- `\label{lem:ext}` (`main.tex`):
  `FreeGroup.leftExt_mem_boundedKernel`, `FreeGroup.rightExt_mem_boundedKernel`.
- `\label{def:ind}` (`main.tex`):
  `FreeGroup.leftExtFun_eq_prefixInd`, `FreeGroup.rightExtFun_eq_suffixInd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15520

open scoped ENNReal

namespace FreeGroup

section CountingSpace

variable {α : Type*}

/-- The `𝕜`-vector space `C(F)` of counting functions on `_root_.FreeGroup α`. -/
@[expose] noncomputable def countingSubmodule (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    Submodule 𝕜 (_root_.FreeGroup α → 𝕜) :=
  Submodule.span 𝕜 (Set.range (elemCount 𝕜 (α := α)))

/-- Definitional unfolding of `FreeGroup.countingSubmodule`. -/
theorem countingSubmodule_def (𝕜 : Type*) [Field 𝕜] (α : Type*) :
    countingSubmodule 𝕜 α = Submodule.span 𝕜 (Set.range (elemCount 𝕜 (α := α))) := by rfl

/-- The elementary counting function `elemCount 𝕜 w` in `FreeGroup.countingSubmodule 𝕜 α`. -/
noncomputable def elemCountFun (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    countingSubmodule 𝕜 α :=
  ⟨elemCount 𝕜 w, Submodule.subset_span ⟨w, rfl⟩⟩

/-- Definitional unfolding of `FreeGroup.elemCountFun`. -/
theorem elemCountFun_def (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    elemCountFun 𝕜 α w = ⟨elemCount 𝕜 w, Submodule.subset_span ⟨w, rfl⟩⟩ := by rfl

@[simp] theorem coe_elemCountFun (𝕜 : Type*) [Field 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    (elemCountFun 𝕜 α w : _root_.FreeGroup α → 𝕜) = elemCount 𝕜 w := by rfl

/-- Over a finite alphabet `α`, `elemCountFun 𝕜 α 1` equals the sum of signed-letter counts. -/
theorem elemCountFun_one_eq_sum (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    elemCountFun 𝕜 α 1 = ∑ s : α × Bool, elemCountFun 𝕜 α (_root_.FreeGroup.mk [s]) := by
  ext v; simp only [coe_elemCountFun, Submodule.coe_sum, Finset.sum_apply]
  exact elemCount_one_eq_sum v

/-- Elementary counting functions for non-identity words in `_root_.FreeGroup α` are linearly
independent over any field `𝕜`. -/
theorem linearIndependent_elemCount_ne_one {𝕜 α : Type*} [Field 𝕜] :
    LinearIndependent 𝕜 fun w : {w : _root_.FreeGroup α // w ≠ 1} ↦ elemCount 𝕜 w.1 := by
  classical
  refine linearIndependent_of_min_length_eval (X := _root_.FreeGroup α)
    (ι := {w : _root_.FreeGroup α // w ≠ 1}) _ Subtype.val (fun w ↦ w.1.toWord.length) ?_ ?_
  · intro w; exact elemCount_self w.2
  · intro i j hlen hij
    exact elemCount_eq_zero_of_length_le_of_ne hlen (fun h ↦ hij (Subtype.ext h))

/-- `elemCountFun` restricted to non-identity elements is linearly independent in
`FreeGroup.countingSubmodule 𝕜 α`. -/
theorem linearIndependent_elemCountFun_ne_one {𝕜 α : Type*} [Field 𝕜] :
    LinearIndependent 𝕜 fun w : {w : _root_.FreeGroup α // w ≠ 1} ↦ elemCountFun 𝕜 α w.1 := by
  exact LinearIndependent.of_comp (countingSubmodule 𝕜 α).subtype linearIndependent_elemCount_ne_one

/-- Over a finite alphabet `α`, non-identity `elemCountFun` vectors span
`FreeGroup.countingSubmodule 𝕜 α`. -/
theorem span_elemCountFun_ne_one (𝕜 α : Type*) [Field 𝕜] [Finite α] :
    Submodule.span 𝕜 (Set.range fun w : {w : _root_.FreeGroup α // w ≠ 1} ↦
      elemCountFun 𝕜 α w.1) = ⊤ := by
  classical
  have := Fintype.ofFinite α
  rw [Submodule.eq_top_iff']
  intro f
  have hmem : ∀ w : _root_.FreeGroup α, elemCountFun 𝕜 α w ∈
      Submodule.span 𝕜 (Set.range fun u : {u : _root_.FreeGroup α // u ≠ 1} ↦
        elemCountFun 𝕜 α u.1) := fun w ↦ by
    by_cases hw : w = 1
    · subst hw; rw [elemCountFun_one_eq_sum]
      refine Submodule.sum_mem _ fun s _ ↦
        Submodule.subset_span ⟨⟨_root_.FreeGroup.mk [s], fun h ↦ ?_⟩, rfl⟩
      simpa [_root_.FreeGroup.reduce_singleton] using congrArg _root_.FreeGroup.toWord h
    · exact Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩
  have hsub : f.1 ∈ Submodule.map (countingSubmodule 𝕜 α).subtype
      (Submodule.span 𝕜 (Set.range fun u : {u : _root_.FreeGroup α // u ≠ 1} ↦
        elemCountFun 𝕜 α u.1)) :=
    Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ ⟨elemCountFun 𝕜 α w, hmem w, rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _)
      (fun c _ _ ↦ Submodule.smul_mem _ c) f.2
  obtain ⟨g, hg, hgf⟩ := hsub; exact Subtype.ext hgf ▸ hg

/-- Over a finite alphabet `α`, the canonical basis of `FreeGroup.countingSubmodule 𝕜 α` indexed
by non-identity elements. -/
noncomputable def countingBasis (𝕜 α : Type*) [Field 𝕜] [Fintype α] :
    Module.Basis {w : _root_.FreeGroup α // w ≠ 1} 𝕜 (countingSubmodule 𝕜 α) :=
  Module.Basis.mk linearIndependent_elemCountFun_ne_one (span_elemCountFun_ne_one 𝕜 α).ge

@[simp] theorem countingBasis_apply (𝕜 α : Type*) [Field 𝕜] [Fintype α]
    (w : {w : _root_.FreeGroup α // w ≠ 1}) : countingBasis 𝕜 α w = elemCountFun 𝕜 α w.1 := by
  exact Module.Basis.mk_apply _ _ w

/-- The kernel submodule `K(F)` of bounded counting functions in
`FreeGroup.countingSubmodule 𝕜 α`. -/
noncomputable def boundedKernel (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    Submodule 𝕜 (countingSubmodule 𝕜 α) :=
  (boundedFunctions 𝕜 (_root_.FreeGroup α)).comap (countingSubmodule 𝕜 α).subtype

/-- Definitional unfolding of `FreeGroup.boundedKernel`. -/
theorem boundedKernel_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :
    boundedKernel 𝕜 α =
      (boundedFunctions 𝕜 (_root_.FreeGroup α)).comap (countingSubmodule 𝕜 α).subtype := by
  rfl

/-- Membership in `boundedKernel 𝕜 α` is equivalent to `Memℓp f.1 ∞`. -/
theorem mem_boundedKernel_iff_memℓp {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    {f : countingSubmodule 𝕜 α} : f ∈ boundedKernel 𝕜 α ↔ Memℓp f.1 ∞ := by
  exact mem_boundedFunctions_iff_memℓp

@[simp, grind =] theorem mem_boundedKernel_iff {𝕜 : Type*} [NormedField 𝕜] {α : Type*}
    {f : countingSubmodule 𝕜 α} :
    f ∈ boundedKernel 𝕜 α ↔ ∃ C : ℝ, ∀ v : _root_.FreeGroup α, ‖f.1 v‖ ≤ C := by
  exact mem_boundedFunctions_iff

/-- The quotient space `Ĉ(F) = C(F) ⧸ K(F)` of counting functions modulo bounded functions. -/
abbrev quotCounting (𝕜 : Type*) [NormedField 𝕜] (α : Type*) :=
  (countingSubmodule 𝕜 α) ⧸ (boundedKernel 𝕜 α)

/-- Equivalence class `p̂_w` of an elementary counting function in `FreeGroup.quotCounting 𝕜 α`. -/
noncomputable def quotElemCount (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeGroup α) : quotCounting 𝕜 α :=
  (boundedKernel 𝕜 α).mkQ (elemCountFun 𝕜 α w)

/-- Definitional unfolding of `FreeGroup.quotElemCount`. -/
theorem quotElemCount_def (𝕜 : Type*) [NormedField 𝕜] (α : Type*) (w : _root_.FreeGroup α) :
    quotElemCount 𝕜 α w = (boundedKernel 𝕜 α).mkQ (elemCountFun 𝕜 α w) := by rfl

/-- `quotElemCount 𝕜 α w = 0` if and only if `elemCountFun 𝕜 α w` lies in `boundedKernel 𝕜 α`. -/
theorem quotElemCount_eq_zero_iff (𝕜 : Type*) [NormedField 𝕜] (α : Type*)
    (w : _root_.FreeGroup α) :
    quotElemCount 𝕜 α w = 0 ↔ elemCountFun 𝕜 α w ∈ boundedKernel 𝕜 α := by
  exact Submodule.Quotient.mk_eq_zero (boundedKernel 𝕜 α)

end CountingSpace

section Extensions

variable {α : Type*}

/-- The left extension relation `l_w` on `_root_.FreeGroup α` as a function
`_root_.FreeGroup α → 𝕜`. -/
noncomputable def leftExtFun [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    _root_.FreeGroup α → 𝕜 := by
  classical exact
    elemCount 𝕜 w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
        elemCount 𝕜 (_root_.FreeGroup.mk [s] * w)

/-- Definitional unfolding of `FreeGroup.leftExtFun`. -/
theorem leftExtFun_def [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    leftExtFun 𝕜 w = by
      classical exact
        elemCount 𝕜 w -
          ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
            elemCount 𝕜 (_root_.FreeGroup.mk [s] * w) := by rfl

private lemma leftExtFun_eq_cast [Fintype α] [DecidableEq α] (𝕜 : Type*) [Ring 𝕜]
    (w : _root_.FreeGroup α) :
    leftExtFun 𝕜 w = elemCount 𝕜 w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
        elemCount 𝕜 (_root_.FreeGroup.mk [s] * w) := by rw [leftExtFun_def]; congr!

/-- The right extension relation `r_w` on `_root_.FreeGroup α` as a function
`_root_.FreeGroup α → 𝕜`. -/
noncomputable def rightExtFun [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    _root_.FreeGroup α → 𝕜 := by
  classical exact
    elemCount 𝕜 w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.getLast? ≠ some (s.1, !s.2)),
        elemCount 𝕜 (w * _root_.FreeGroup.mk [s])

/-- Definitional unfolding of `FreeGroup.rightExtFun`. -/
theorem rightExtFun_def [Fintype α] (𝕜 : Type*) [Ring 𝕜] (w : _root_.FreeGroup α) :
    rightExtFun 𝕜 w = by
      classical exact
        elemCount 𝕜 w -
          ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.getLast? ≠ some (s.1, !s.2)),
            elemCount 𝕜 (w * _root_.FreeGroup.mk [s]) := by rfl

private lemma rightExtFun_eq_cast [Fintype α] [DecidableEq α] (𝕜 : Type*) [Ring 𝕜]
    (w : _root_.FreeGroup α) :
    rightExtFun 𝕜 w = elemCount 𝕜 w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.getLast? ≠ some (s.1, !s.2)),
        elemCount 𝕜 (w * _root_.FreeGroup.mk [s]) := by rw [rightExtFun_def]; congr!

/-- The left extension relation `l_w` on `_root_.FreeGroup α` in `countingSubmodule 𝕜 α`. -/
noncomputable def leftExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    countingSubmodule 𝕜 α := by
  classical exact
    elemCountFun 𝕜 α w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
        elemCountFun 𝕜 α (_root_.FreeGroup.mk [s] * w)

/-- Definitional unfolding of `FreeGroup.leftExt`. -/
theorem leftExt_def [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    leftExt 𝕜 w = by
      classical exact
        elemCountFun 𝕜 α w -
          ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.head? ≠ some (s.1, !s.2)),
            elemCountFun 𝕜 α (_root_.FreeGroup.mk [s] * w) := by rfl

@[simp] theorem coe_leftExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    (leftExt 𝕜 w : _root_.FreeGroup α → 𝕜) = leftExtFun 𝕜 w := by
  classical
  rw [leftExt_def, leftExtFun_eq_cast]
  simp only [Submodule.coe_sub, Submodule.coe_sum, coe_elemCountFun]

/-- The right extension relation `r_w` on `_root_.FreeGroup α` in `countingSubmodule 𝕜 α`. -/
noncomputable def rightExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    countingSubmodule 𝕜 α := by
  classical exact
    elemCountFun 𝕜 α w -
      ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.getLast? ≠ some (s.1, !s.2)),
        elemCountFun 𝕜 α (w * _root_.FreeGroup.mk [s])

/-- Definitional unfolding of `FreeGroup.rightExt`. -/
theorem rightExt_def [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    rightExt 𝕜 w = by
      classical exact
        elemCountFun 𝕜 α w -
          ∑ s ∈ Finset.univ.filter (fun s : α × Bool ↦ w.toWord.getLast? ≠ some (s.1, !s.2)),
            elemCountFun 𝕜 α (w * _root_.FreeGroup.mk [s]) := by rfl

@[simp] theorem coe_rightExt [Fintype α] (𝕜 : Type*) [Field 𝕜] (w : _root_.FreeGroup α) :
    (rightExt 𝕜 w : _root_.FreeGroup α → 𝕜) = rightExtFun 𝕜 w := by
  classical
  rw [rightExt_def, rightExtFun_eq_cast]
  simp only [Submodule.coe_sub, Submodule.coe_sum, coe_elemCountFun]

@[simp] theorem leftExt_one [Fintype α] (𝕜 : Type*) [Field 𝕜] :
    leftExt 𝕜 (1 : _root_.FreeGroup α) = 0 := by
  classical rw [leftExt_def, elemCountFun_one_eq_sum]; simp

@[simp] theorem rightExt_one [Fintype α] (𝕜 : Type*) [Field 𝕜] :
    rightExt 𝕜 (1 : _root_.FreeGroup α) = 0 := by
  classical rw [rightExt_def, elemCountFun_one_eq_sum]; simp

/-- For `w ≠ 1`, `leftExtFun 𝕜 w v` equals the prefix indicator `[w.toWord <+: v.toWord]`. -/
theorem leftExtFun_eq_prefixInd [Fintype α] [DecidableEq α] (𝕜 : Type*) [Ring 𝕜]
    {w : _root_.FreeGroup α} (hw : w ≠ 1) (v : _root_.FreeGroup α) :
    leftExtFun 𝕜 w v = if w.toWord <+: v.toWord then 1 else 0 := by
  rw [leftExtFun_eq_cast]; simpa using elemCount_left_ext_identity (R := 𝕜) hw v

/-- For `w ≠ 1`, `rightExtFun 𝕜 w v` equals the suffix indicator `[w.toWord <:+ v.toWord]`. -/
theorem rightExtFun_eq_suffixInd [Fintype α] [DecidableEq α] (𝕜 : Type*) [Ring 𝕜]
    {w : _root_.FreeGroup α} (hw : w ≠ 1) (v : _root_.FreeGroup α) :
    rightExtFun 𝕜 w v = if w.toWord <:+ v.toWord then 1 else 0 := by
  rw [rightExtFun_eq_cast]; simpa using elemCount_right_ext_identity (R := 𝕜) hw v

/-- Every left extension relation `leftExt 𝕜 w` lies in `boundedKernel 𝕜 α`. -/
theorem leftExt_mem_boundedKernel [Fintype α] (𝕜 : Type*) [NormedField 𝕜]
    (w : _root_.FreeGroup α) :
    leftExt 𝕜 w ∈ boundedKernel 𝕜 α := by
  classical
  by_cases hw : w = 1
  · subst hw; rw [leftExt_one]; exact Submodule.zero_mem _
  · refine mem_boundedKernel_iff.mpr ⟨1, fun v ↦ ?_⟩
    change ‖(leftExt 𝕜 w : _root_.FreeGroup α → 𝕜) v‖ ≤ 1
    rw [coe_leftExt, leftExtFun_eq_prefixInd 𝕜 hw v]; split_ifs <;> simp

/-- Every right extension relation `rightExt 𝕜 w` lies in `boundedKernel 𝕜 α`. -/
theorem rightExt_mem_boundedKernel [Fintype α] (𝕜 : Type*) [NormedField 𝕜]
    (w : _root_.FreeGroup α) :
    rightExt 𝕜 w ∈ boundedKernel 𝕜 α := by
  classical
  by_cases hw : w = 1
  · subst hw; rw [rightExt_one]; exact Submodule.zero_mem _
  · refine mem_boundedKernel_iff.mpr ⟨1, fun v ↦ ?_⟩
    change ‖(rightExt 𝕜 w : _root_.FreeGroup α → 𝕜) v‖ ≤ 1
    rw [coe_rightExt, rightExtFun_eq_suffixInd 𝕜 hw v]; split_ifs <;> simp

end Extensions

section BasisSets

variable {α : Type*}

/-- The pre-basis set `W̄'` of reduced words `w ∈ _root_.FreeGroup α` (including `1`) satisfying
`w₁ ≠ a₁`, `w₁ w₂ ≠ a₂ a₁⁻¹`, `w_fin ≠ a₁⁻¹`, and `w_{fin-1} w_fin ≠ a₁ a₂⁻¹`. -/
def basisPreWords (a₁ a₂ : α) : Set (_root_.FreeGroup α) := by
  classical exact
    {w | w.toWord.head? ≠ some (a₁, true) ∧ ¬([(a₂, true), (a₁, false)] <+: w.toWord) ∧
      w.toWord.getLast? ≠ some (a₁, false) ∧ ¬([(a₁, true), (a₂, false)] <:+ w.toWord)}

/-- Definitional unfolding of `FreeGroup.basisPreWords`. -/
theorem basisPreWords_def (a₁ a₂ : α) :
    basisPreWords a₁ a₂ = by
      classical exact
        {w | w.toWord.head? ≠ some (a₁, true) ∧ ¬([(a₂, true), (a₁, false)] <+: w.toWord) ∧
          w.toWord.getLast? ≠ some (a₁, false) ∧ ¬([(a₁, true), (a₂, false)] <:+ w.toWord)} := by
  rfl

@[simp, grind =] theorem mem_basisPreWords_iff [DecidableEq α] (a₁ a₂ : α)
    (w : _root_.FreeGroup α) :
    w ∈ basisPreWords a₁ a₂ ↔
      w.toWord.head? ≠ some (a₁, true) ∧ ¬([(a₂, true), (a₁, false)] <+: w.toWord) ∧
      w.toWord.getLast? ≠ some (a₁, false) ∧ ¬([(a₁, true), (a₂, false)] <:+ w.toWord) := by
  rw [basisPreWords_def, Set.mem_ofPred_eq]; congr!

/-- The free-group basis set `W̄ = (W̄' ∪ {a₁⁻¹}) \ {a₂}`. -/
def basisWords (a₁ a₂ : α) : Set (_root_.FreeGroup α) :=
  (basisPreWords a₁ a₂ ∪ {(_root_.FreeGroup.of a₁)⁻¹}) \ {_root_.FreeGroup.of a₂}

/-- Definitional unfolding of `FreeGroup.basisWords`. -/
theorem basisWords_def (a₁ a₂ : α) :
    basisWords a₁ a₂ =
      (basisPreWords a₁ a₂ ∪ {(_root_.FreeGroup.of a₁)⁻¹}) \ {_root_.FreeGroup.of a₂} := by rfl

@[simp, grind =] theorem mem_basisWords_iff (a₁ a₂ : α) (w : _root_.FreeGroup α) :
    w ∈ basisWords a₁ a₂ ↔
      (w ∈ basisPreWords a₁ a₂ ∨ w = (_root_.FreeGroup.of a₁)⁻¹) ∧
        w ≠ _root_.FreeGroup.of a₂ := by
  rfl

private lemma invRev_prefix_invRev_iff {u L : List (α × Bool)} :
    _root_.FreeGroup.invRev u <+: _root_.FreeGroup.invRev L ↔ u <:+ L := by
  constructor
  · rintro ⟨t, ht⟩; refine ⟨_root_.FreeGroup.invRev t, ?_⟩
    simpa [_root_.FreeGroup.invRev_append] using congrArg _root_.FreeGroup.invRev ht
  · rintro ⟨s, hs⟩; refine ⟨_root_.FreeGroup.invRev s, ?_⟩
    simpa [_root_.FreeGroup.invRev_append] using congrArg _root_.FreeGroup.invRev hs

private lemma invRev_suffix_invRev_iff {u L : List (α × Bool)} :
    _root_.FreeGroup.invRev u <:+ _root_.FreeGroup.invRev L ↔ u <+: L := by
  rw [← invRev_prefix_invRev_iff, _root_.FreeGroup.invRev_invRev, _root_.FreeGroup.invRev_invRev]

@[simp] theorem inv_mem_basisPreWords_iff {a₁ a₂ : α} (w : _root_.FreeGroup α) :
    w⁻¹ ∈ basisPreWords a₁ a₂ ↔ w ∈ basisPreWords a₁ a₂ := by
  classical
  have hhead : (_root_.FreeGroup.invRev w.toWord).head? = some (a₁, true) ↔
      w.toWord.getLast? = some (a₁, false) := by
    simp only [_root_.FreeGroup.invRev, List.head?_reverse, List.getLast?_map]
    cases w.toWord.getLast? with
    | none => simp
    | some p => rcases p with ⟨x, b⟩; cases b <;> simp
  have hlast : (_root_.FreeGroup.invRev w.toWord).getLast? = some (a₁, false) ↔
      w.toWord.head? = some (a₁, true) := by
    simp only [_root_.FreeGroup.invRev, List.getLast?_reverse, List.head?_map]
    cases w.toWord.head? with
    | none => simp
    | some p => rcases p with ⟨x, b⟩; cases b <;> simp
  have hpre : ([(a₂, true), (a₁, false)] <+: _root_.FreeGroup.invRev w.toWord) ↔
      ([(a₁, true), (a₂, false)] <:+ w.toWord) := by
    simpa only [show _root_.FreeGroup.invRev [(a₁, true), (a₂, false)] =
        [(a₂, true), (a₁, false)] from rfl] using
      invRev_prefix_invRev_iff (u := [(a₁, true), (a₂, false)]) (L := w.toWord)
  have hsuf : ([(a₁, true), (a₂, false)] <:+ _root_.FreeGroup.invRev w.toWord) ↔
      ([(a₂, true), (a₁, false)] <+: w.toWord) := by
    simpa only [show _root_.FreeGroup.invRev [(a₂, true), (a₁, false)] =
        [(a₁, true), (a₂, false)] from rfl] using
      invRev_suffix_invRev_iff (u := [(a₂, true), (a₁, false)]) (L := w.toWord)
  simp only [mem_basisPreWords_iff, _root_.FreeGroup.toWord_inv, ne_eq, hhead, hlast, hpre, hsuf]
  tauto

/-- The identity `1` belongs to `basisPreWords a₁ a₂`. -/
theorem one_mem_basisPreWords (a₁ a₂ : α) : (1 : _root_.FreeGroup α) ∈ basisPreWords a₁ a₂ := by
  classical simp

/-- The identity `1` belongs to `basisWords a₁ a₂`. -/
theorem one_mem_basisWords (a₁ a₂ : α) : (1 : _root_.FreeGroup α) ∈ basisWords a₁ a₂ := by
  exact ⟨Or.inl (one_mem_basisPreWords a₁ a₂), _root_.FreeGroup.one_ne_of a₂⟩

/-- If `a₂ ≠ a₁`, then `_root_.FreeGroup.of a₂` belongs to `basisPreWords a₁ a₂`. -/
theorem of_mem_basisPreWords_of_ne {a₁ a₂ : α} (h : a₂ ≠ a₁) :
    _root_.FreeGroup.of a₂ ∈ basisPreWords a₁ a₂ := by
  classical
  simp only [mem_basisPreWords_iff, _root_.FreeGroup.toWord_of, List.head?_cons,
    Option.some.injEq, Prod.mk.injEq, List.getLast?_singleton, ne_eq, not_and]
  exact ⟨fun h1 _ ↦ h h1, fun hpre ↦ by have := hpre.length_le; simp at this,
    fun _ h2 ↦ by simp at h2, fun hsuf ↦ by have := hsuf.length_le; simp at this⟩

end BasisSets

end FreeGroup

end Papers.arxiv_2306_15520
