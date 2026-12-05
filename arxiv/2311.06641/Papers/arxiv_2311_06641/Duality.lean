module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "Best Complete
   Approximations of Preference Relations", arXiv:2311.06641 (v1),
   https://arxiv.org/abs/2311.06641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06641.CompletionTheorem
public import Papers.arxiv_2311_06641.DualityCore

/-!
# The Duality Theorem (Theorem 4)

This module proves Theorem 4 of Nishimura and Ok, "Best Complete Approximations of Preference
Relations" (`arXiv:2311.06641v1`, Section 4.3), combining Theorem 2 and Lemma 3 to characterize the
best complete approximations of a finite preorder as precisely its maximal completions attaining the
maximum index.

## Main declarations

- `Papers.arxiv_2311_06641.isBestCompleteApprox_iff_isCompletion_and_completeIndex_eq`
- `Papers.arxiv_2311_06641.isBestCompleteApprox_iff_isMaximalCompletion_and_completeIndex_eq`
  (Theorem 4)
- `Papers.arxiv_2311_06641.bcaSet_eq_maximalCompletion_index`
- `Papers.arxiv_2311_06641.isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le`

## Source correspondence

- `main.tex` (Section 4.3, Theorem 4, lines 1276–1341):
  `isBestCompleteApprox_iff_isCompletion_and_completeIndex_eq`,
  `isBestCompleteApprox_iff_isMaximalCompletion_and_completeIndex_eq`,
  `bcaSet_eq_maximalCompletion_index`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2311_06641

section DualityTheorem

variable {X : Type*} [Fintype X]

/-- A complete preference relation $R'$ is a best complete approximation of a preorder $R$ iff
$R'$ is a completion of $R$ whose index equals $\mathbb{I}(R)$. -/
theorem isBestCompleteApprox_iff_isCompletion_and_completeIndex_eq {R R' : X → X → Prop}
    (hR : IsPreorder X R) :
    IsBestCompleteApprox R R' ↔ IsCompletion R R' ∧ completeIndex R' = preorderIndex R := by
  constructor
  · intro h0
    have hcomp : IsCompletion R R' := h0.isCompletion hR
    obtain ⟨R₁, hcomp1, heq1⟩ := exists_isCompletion_completeIndex_eq hR
    have hdist : topDiffDist R R' ≤ topDiffDist R R₁ := h0.dist_le hcomp1.isPreferenceRel
    have hle1 : completeIndex R₁ ≤ completeIndex R' :=
      (topDiffDist_le_iff_completeIndex_le hcomp hcomp1).mp hdist
    have hle2 : completeIndex R' ≤ preorderIndex R := completeIndex_le_preorderIndex hcomp
    exact ⟨hcomp, le_antisymm hle2 (heq1 ▸ hle1)⟩
  · rintro ⟨hcomp, heq⟩
    obtain ⟨R₀, hbca⟩ := bcaSet_nonempty R
    have hbca' : IsBestCompleteApprox R R₀ := (mem_bcaSet_iff).mp hbca
    have hcomp0 : IsCompletion R R₀ := hbca'.isCompletion hR
    have hidx : completeIndex R₀ ≤ completeIndex R' := by
      rw [heq]
      exact completeIndex_le_preorderIndex hcomp0
    have hdist : topDiffDist R R' ≤ topDiffDist R R₀ :=
      (topDiffDist_le_iff_completeIndex_le hcomp hcomp0).mpr hidx
    refine isBestCompleteApprox_iff.mpr
      ⟨hcomp.isPreferenceRel, fun R'' hR'' ↦ hdist.trans (hbca'.dist_le hR'')⟩

/-- **Theorem 4 (Duality Theorem)** (`main.tex` line 1334): A binary relation $R'$ is a best
complete approximation of a preorder $R$ on finite $X$ iff $R'$ is a maximal completion of $R$
whose index equals $\mathbb{I}(R)$. -/
theorem isBestCompleteApprox_iff_isMaximalCompletion_and_completeIndex_eq {R R' : X → X → Prop}
    (hR : IsPreorder X R) :
    IsBestCompleteApprox R R' ↔ IsMaximalCompletion R R' ∧ completeIndex R' = preorderIndex R := by
  constructor
  · intro h0
    exact ⟨h0.isMaximalCompletion hR,
      ((isBestCompleteApprox_iff_isCompletion_and_completeIndex_eq hR).mp h0).2⟩
  · rintro ⟨hmax, heq⟩
    exact (isBestCompleteApprox_iff_isCompletion_and_completeIndex_eq hR).mpr
      ⟨hmax.isCompletion, heq⟩

/-- Set-equality form of **Theorem 4** (`main.tex` lines 1337–1340):
$\mathrm{bca}(R) = \{R' \in \mathbb{P}_C^*(X, R) \mid \mathbb{I}(R') = \mathbb{I}(R)\}$. -/
theorem bcaSet_eq_maximalCompletion_index {R : X → X → Prop} (hR : IsPreorder X R) :
    bcaSet R =
      {R' : X → X → Prop | IsMaximalCompletion R R' ∧ completeIndex R' = preorderIndex R} := by
  ext R'
  rw [mem_bcaSet_iff, isBestCompleteApprox_iff_isMaximalCompletion_and_completeIndex_eq hR]
  rfl

/-- Equivalent index-maximality form over completions: $R' \in \mathrm{bca}(R)$ iff $R'$ is a
completion of $R$ maximizing `completeIndex` over all completions of $R$. -/
theorem isBestCompleteApprox_iff_forall_isCompletion_completeIndex_le {R R' : X → X → Prop}
    (hR : IsPreorder X R) :
    IsBestCompleteApprox R R' ↔
      IsCompletion R R' ∧ ∀ R'' : X → X → Prop, IsCompletion R R'' →
        completeIndex R'' ≤ completeIndex R' := by
  rw [isBestCompleteApprox_iff_isCompletion_and_completeIndex_eq hR]
  refine and_congr_right fun hcomp ↦ ⟨fun heq R'' hcomp'' ↦ ?_, fun hmax ↦ ?_⟩
  · rw [heq]
    exact completeIndex_le_preorderIndex hcomp''
  · obtain ⟨R₁, hcomp1, heq1⟩ := exists_isCompletion_completeIndex_eq hR
    exact le_antisymm (completeIndex_le_preorderIndex hcomp) (heq1 ▸ hmax R₁ hcomp1)

/-- Equivalent index-maximality form over maximal completions: $R' \in \mathrm{bca}(R)$ iff $R'$ is
a maximal completion of $R$ maximizing `completeIndex` over all maximal completions of $R$. -/
theorem isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le
    {R R' : X → X → Prop} (hR : IsPreorder X R) :
    IsBestCompleteApprox R R' ↔
      IsMaximalCompletion R R' ∧ ∀ R'' : X → X → Prop, IsMaximalCompletion R R'' →
        completeIndex R'' ≤ completeIndex R' := by
  rw [isBestCompleteApprox_iff_isMaximalCompletion_and_completeIndex_eq hR]
  refine and_congr_right fun hmax ↦ ⟨fun heq R'' hmax'' ↦ ?_, fun hmax' ↦ ?_⟩
  · rw [heq]
    exact completeIndex_le_preorderIndex hmax''.isCompletion
  · apply le_antisymm (completeIndex_le_preorderIndex hmax.isCompletion)
    rw [preorderIndex_eq_sSup_maximal hR]
    exact csSup_le ⟨completeIndex R', R', hmax, rfl⟩ fun _ ⟨R'', hmax'', heq''⟩ ↦
      heq'' ▸ hmax' R'' hmax''

end DualityTheorem

end Papers.arxiv_2311_06641
