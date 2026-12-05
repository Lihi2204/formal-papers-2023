module

public import Papers.arxiv_2309_03123.SocialChoiceBasic

/-!
# Equivalence of Maskin Monotonicity + Unanimity and Surjectivity + Strategy-Proofness

Local equivalence module under `Papers.arxiv_2309_03123.SocialChoice` replacing the removed
`PaperLib.Combinatorics.SocialChoice.Equivalence`, proved via
`Cslib.GameTheory.SocialChoice.SocialChoiceFunction.isStrategyProof_iff_isMaskinMonotone`.
-/

@[expose] public section

namespace Papers.arxiv_2309_03123.SocialChoice

open Cslib.GameTheory.SocialChoice

private theorem isMonotonic_iff_isMaskinMonotone {α : Type*} {N : ℕ} (f : Profile α N → α) :
    IsMonotonic f ↔ SocialChoiceFunction.IsMaskinMonotone f := by
  constructor
  · intro h P Q hPQ
    exact h P Q (f P) rfl hPQ
  · intro h P Q a hfa hPQ
    subst hfa
    exact h hPQ

/-- A social choice function `f : Profile α N → α` on a finite nonempty alternative set is
Maskin monotonic and unanimous if and only if it is surjective and strategy-proof. -/
theorem isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof {α : Type*} [Finite α]
    [Nonempty α] {N : ℕ} (f : Profile α N → α) :
    (IsMonotonic f ∧ IsUnanimous f) ↔ (Function.Surjective f ∧ IsStrategyProof f) := by
  have hsp_iff : IsStrategyProof f ↔ IsMonotonic f := by
    rw [isMonotonic_iff_isMaskinMonotone]
    exact SocialChoiceFunction.isStrategyProof_iff_isMaskinMonotone
  constructor
  · rintro ⟨hmono, hunan⟩
    refine ⟨fun a ↦ ?_, hsp_iff.mpr hmono⟩
    let P₀ : LinearPreference α := Classical.arbitrary (LinearPreference α)
    exact ⟨fun _ ↦ P₀.moveToTop a,
      hunan _ a fun _ ↦ LinearPreference.top_moveToTop P₀ a⟩
  · rintro ⟨hsurj, hsp⟩
    have hmono : IsMonotonic f := hsp_iff.mp hsp
    refine ⟨hmono, fun P a htop ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := hsurj a
    refine hmono Q P a hQ fun l b hQb ↦ ?_
    have hba : b ≠ (P l).top := by
      rw [htop l]
      exact ((Q l).ne_of_rel hQb).symm
    have hrel := (P l).top_rel_of_ne hba
    rwa [htop l] at hrel

/-- Witness properties of `dictatorRule (Fin 3) (0 : Fin 2)`. -/
theorem dictatorFinThree_properties :
    IsDictatorial (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      IsMonotonic (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      IsUnanimous (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      IsStrategyProof (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      Function.Surjective (dictatorRule (Fin 3) (0 : Fin 2)) := by
  have hdict : IsDictatorial (dictatorRule (Fin 3) (0 : Fin 2)) := ⟨0, fun _ ↦ rfl⟩
  have hmono : IsMonotonic (dictatorRule (Fin 3) (0 : Fin 2)) := hdict.isMonotonic
  have hunan : IsUnanimous (dictatorRule (Fin 3) (0 : Fin 2)) := hdict.isUnanimous
  have hss :=
    (isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof _).mp ⟨hmono, hunan⟩
  exact ⟨hdict, hmono, hunan, hss.2, hss.1⟩

end Papers.arxiv_2309_03123.SocialChoice
