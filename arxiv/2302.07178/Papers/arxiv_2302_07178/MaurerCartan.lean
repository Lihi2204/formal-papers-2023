module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanshan Liu, Liangyun Chen, "Deformations
   and abelian extensions of compatible pre-Lie algebras", arXiv:2302.07178,
   https://arxiv.org/abs/2302.07178v1, DOI: https://doi.org/10.1016/j.geomphys.2024.105335.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.PreLie.GradedLie
public import PaperLib.Algebra.NonAssociative.PreLie.ChevalleyEilenberg
public import Papers.arxiv_2302_07178.FormalDeformation

/-!
# Maurer--Cartan Characterization and Cohomology Complex of Compatible Pre-Lie Algebras

This module formalizes the end of Section 2 and Section 3.1 of Liu--Chen (`arXiv:2302.07178`),
proving every result under standard Lean axioms:

1. **Maurer--Cartan characterization of compatible pre-Lie structures**:
   `mnCircle_ofBilin_self_eq_zero_iff`, `mnBracket_ofBilin_eq_zero_iff`,
   `isCompatiblePreLie_iff_mnCircle_eq_zero`, `isCompatiblePreLie_iff_bidiffMaurerCartan_zero`,
   `IsCompatiblePreLie.isBidiffGradedLieAlgebra_mnBracket`,
   `isCompatiblePreLie_add_iff_mnCircle_mc`, and `isCompatiblePreLie_add_iff_bidiffMaurerCartan`.
2. **Pre-Lie coboundary operator and compatible pre-Lie cohomology complex**:
   `preLieSelfCoboundary`, `preLieSelfCoboundary_apply`, `preLieSelfCoboundary_zero_apply`,
   `preLieSelfCoboundary_one_apply`, `preLieSelfCoboundary_comp_self`,
   `CompatPreLieSelfCochain`, `compatPreLieSelfCoboundary`, `compatPreLieSelfCoboundary_comp_self`,
   `CompatPreLieSelfCohomology`, `mem_ker_compatPreLieSelfCoboundary_one_iff`,
   `mem_range_compatPreLieSelfCoboundary_zero_iff`,
   `subsingleton_compatPreLieSelfCohomology_one_iff`,
   `isRigid_of_subsingleton_compatPreLieSelfCohomology_one`,
   `IsInfinitesimalDeformation.compatPreLieSelfCochain_mem_ker`,
   `IsInfinitesimalDeformation.cohomologyClass`, and
   `IsEquivInfinitesimalDeformation.cohomologyClass_eq`.

## Main declarations

- `Papers.arxiv_2302_07178.mnCircle_ofBilin_self_eq_zero_iff`,
  `Papers.arxiv_2302_07178.mnBracket_ofBilin_eq_zero_iff`,
  `Papers.arxiv_2302_07178.isCompatiblePreLie_iff_mnCircle_eq_zero`,
  `Papers.arxiv_2302_07178.isCompatiblePreLie_iff_bidiffMaurerCartan_zero`,
  `Papers.arxiv_2302_07178.IsCompatiblePreLie.isBidiffGradedLieAlgebra_mnBracket`,
  `Papers.arxiv_2302_07178.isCompatiblePreLie_add_iff_mnCircle_mc`,
  `Papers.arxiv_2302_07178.isCompatiblePreLie_add_iff_bidiffMaurerCartan`.
- `Papers.arxiv_2302_07178.preLieSelfCoboundary`,
  `Papers.arxiv_2302_07178.preLieSelfCoboundary_apply`,
  `Papers.arxiv_2302_07178.preLieSelfCoboundary_zero_apply`,
  `Papers.arxiv_2302_07178.preLieSelfCoboundary_one_apply`,
  `Papers.arxiv_2302_07178.preLieSelfCoboundary_comp_self`,
  `Papers.arxiv_2302_07178.CompatPreLieSelfCochain`,
  `Papers.arxiv_2302_07178.compatPreLieSelfCoboundary`,
  `Papers.arxiv_2302_07178.compatPreLieSelfCoboundary_comp_self`,
  `Papers.arxiv_2302_07178.CompatPreLieSelfCohomology`,
  `Papers.arxiv_2302_07178.subsingleton_compatPreLieSelfCohomology_one_iff`,
  `Papers.arxiv_2302_07178.isRigid_of_subsingleton_compatPreLieSelfCohomology_one`,
  `Papers.arxiv_2302_07178.IsInfinitesimalDeformation.compatPreLieSelfCochain_mem_ker`,
  `Papers.arxiv_2302_07178.IsInfinitesimalDeformation.cohomologyClass`,
  `Papers.arxiv_2302_07178.IsEquivInfinitesimalDeformation.cohomologyClass_eq`.

## Source correspondence

- `main.tex`:
  - Section 2, Theorem `\ref{thm-MC}`: `mnCircle_ofBilin_self_eq_zero_iff`,
    `mnBracket_ofBilin_eq_zero_iff`, `isCompatiblePreLie_iff_mnCircle_eq_zero`,
    `isCompatiblePreLie_iff_bidiffMaurerCartan_zero`.
  - Section 2, Proposition (bidifferential DGLA controlling deformations of compatible pre-Lie
    algebras): `IsCompatiblePreLie.isBidiffGradedLieAlgebra_mnBracket`,
    `isCompatiblePreLie_add_iff_mnCircle_mc`, `isCompatiblePreLie_add_iff_bidiffMaurerCartan`.
  - Section 3.1, pre-Lie coboundary `δ_π`: `preLieSelfCoboundary`, `preLieSelfCoboundary_apply`,
    `preLieSelfCoboundary_zero_apply`, `preLieSelfCoboundary_one_apply`,
    `preLieSelfCoboundary_comp_self`.
  - Section 3.1, Theorem `\ref{coboundary-operaor}` and compatible pre-Lie cohomology
    `\huaH^n(\g; \g)`: `CompatPreLieSelfCochain`, `compatPreLieSelfCoboundary`,
    `compatPreLieSelfCoboundary_comp_self`, `CompatPreLieSelfCohomology`,
    `mem_ker_compatPreLieSelfCoboundary_one_iff`,
    `mem_range_compatPreLieSelfCoboundary_zero_iff`,
    `subsingleton_compatPreLieSelfCohomology_one_iff`,
    `isRigid_of_subsingleton_compatPreLieSelfCohomology_one`.
  - Section 3.2 (lines 641--659), `2`-cocycle property and cohomology-class invariance of
    equivalent infinitesimal deformations in `\huaH^2(\g; \g)`:
    `IsInfinitesimalDeformation.compatPreLieSelfCochain_mem_ker`,
    `IsInfinitesimalDeformation.cohomologyClass`,
    `IsEquivInfinitesimalDeformation.cohomologyClass_eq`.
-/

public section

open scoped DirectSum

namespace Papers.arxiv_2302_07178

/-! ### 1. Maurer--Cartan Characterization of Compatible Pre-Lie Algebras -/

section MaurerCartan

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma directSum_of_eq_zero_iff {p : ℕ} (P : PreLie.PreLieCochain R g g p) :
    DirectSum.of (PreLie.PreLieCochain R g g) p P = 0 ↔ P = 0 :=
  ⟨fun h ↦ DirectSum.of_injective p (h.trans (DirectSum.of _ p).map_zero.symm),
   fun h ↦ by simp [h]⟩

private lemma unshuffle3_one_one_zero :
    PreLie.unshuffle3Finset 1 1 0 = ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
  ext σ
  simp only [PreLie.mem_unshuffle3Finset_iff, PreLie.isUnshuffle3_def, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h0 : σ 0 = 0
    · left
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · exact h0
      · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0] at h1
        have hlt : (σ 1).1 < 2 := (σ 1).2
        have hne : (σ 1).1 ≠ 0 := fun h ↦ h1 (Fin.ext h)
        exact Fin.ext (by change (σ 1).1 = 1; omega)
    · right
      have h0' : σ 0 = 1 := by
        have hlt : (σ 0).1 < 2 := (σ 0).2
        have hne : (σ 0).1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        exact Fin.ext (by change (σ 0).1 = 1; omega)
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · exact h0'
      · have h1 : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
        rw [h0'] at h1
        have hlt : (σ 1).1 < 2 := (σ 1).2
        have hne : (σ 1).1 ≠ 1 := fun h ↦ h1 (Fin.ext (by rw [h]; rfl))
        exact Fin.ext (by change (σ 1).1 = 0; omega)
  · rcases h with rfl | rfl <;>
      exact ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
        fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
        fun i ↦ Fin.elim0 i⟩

private lemma unshuffle2_one_one :
    PreLie.unshuffle2Finset 1 1 = ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) := by
  ext σ
  simp only [PreLie.mem_unshuffle2Finset_iff, PreLie.isUnshuffle2_def, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · have hmem : σ ∈ PreLie.unshuffle3Finset 1 1 0 := by
      rw [PreLie.mem_unshuffle3Finset_iff, PreLie.isUnshuffle3_def]
      exact ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
        fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
        fun i ↦ Fin.elim0 i⟩
    rw [unshuffle3_one_one_zero, Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem
  · rcases h with rfl | rfl <;>
      exact ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij,
        fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩

/-- Pointwise evaluation of `mnCircle (ofBilin mul₁) (ofBilin mul₂)` at `(xs : Fin 2 → g)` and
`z : g`. -/
theorem mnCircle_ofBilin_apply (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (xs : Fin 2 → g) (z : g) :
    (PreLie.mnCircle (PreLie.PreLieCochain.ofBilin mul₁)
        (PreLie.PreLieCochain.ofBilin mul₂)).apply xs z =
      mul₁ (mul₂ (xs 0) (xs 1)) z - mul₁ (mul₂ (xs 1) (xs 0)) z -
        mul₁ (xs 0) (mul₂ (xs 1) z) + mul₁ (xs 1) (mul₂ (xs 0) z) := by
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h; have := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h; simp at this
  have hca1 : (Fin.castAdd 1 (0 : Fin 1) : Fin 2) = 0 := rfl
  have hna1 : (Fin.natAdd 1 (0 : Fin 1) : Fin 2) = 1 := rfl
  rw [PreLie.mnCircle_apply, PreLie.mnCircle1_succ_apply, PreLie.mnCircle2_apply,
    unshuffle3_one_one_zero, unshuffle2_one_one, Finset.sum_pair hne, Finset.sum_pair hne]
  simp only [Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1),
    Units.smul_def, Units.val_one, Units.val_neg, neg_smul, one_smul,
    Equiv.Perm.one_apply, PreLie.PreLieCochain.ofBilin_apply, Fin.cons_zero, mul_one, pow_one,
    hca1, hna1, Function.comp_apply]
  have h1 : xs (finCongr (by omega : 1 + 1 + 0 = 0 + 1 + 1)
      (Fin.castAdd 0 (0 : Fin (1 + 1)))) = xs 0 := congrArg xs (by decide)
  have h2 : xs (finCongr (by omega : 1 + 1 + 0 = 0 + 1 + 1)
      (Fin.castAdd 0 (1 : Fin (1 + 1)))) = xs 1 := congrArg xs (by decide)
  have h3 : xs (finCongr (by omega : 1 + 1 + 0 = 0 + 1 + 1)
      ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 0 (0 : Fin (1 + 1))))) = xs 1 :=
    congrArg xs (by decide)
  have h4 : xs (finCongr (by omega : 1 + 1 + 0 = 0 + 1 + 1)
      ((Equiv.swap (0 : Fin 2) 1) (Fin.castAdd 0 (1 : Fin (1 + 1))))) = xs 0 :=
    congrArg xs (by decide)
  have h5 : xs ((Equiv.swap (0 : Fin 2) 1) 0) = xs 1 :=
    congrArg xs (Equiv.swap_apply_left 0 1)
  have h6 : xs ((Equiv.swap (0 : Fin 2) 1) 1) = xs 0 :=
    congrArg xs (Equiv.swap_apply_right 0 1)
  rw [h1, h2, h3, h4, h5, h6, neg_add, neg_neg]
  abel

/-- Over any commutative ring `R`, `mnCircle (ofBilin mul) (ofBilin mul) = 0` if and only if
`mul` is left-symmetric. -/
theorem mnCircle_ofBilin_self_eq_zero_iff {mul : g →ₗ[R] g →ₗ[R] g} :
    PreLie.mnCircle (PreLie.PreLieCochain.ofBilin mul) (PreLie.PreLieCochain.ofBilin mul) = 0 ↔
      LinearMap.IsLeftSymmetric mul := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have hz := congrArg
      (fun P : PreLie.PreLieCochain R g g 2 ↦ P.apply ![x, y] z) h
    rw [mnCircle_ofBilin_apply, PreLie.PreLieCochain.zero_apply] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.mulAssociator_apply] at hz ⊢
    exact sub_eq_zero.mp (by rw [← hz]; abel)
  · ext xs z
    rw [mnCircle_ofBilin_apply, PreLie.PreLieCochain.zero_apply]
    have ha := sub_eq_zero.mpr (h (xs 0) (xs 1) z)
    simp only [LinearMap.mulAssociator_apply] at ha
    rw [← ha]; abel

/-- Over any commutative ring `R`, `mnBracket (ofBilin mul₁) (ofBilin mul₂) = 0` if and only if
`mul₁` and `mul₂` satisfy the mixed left-symmetric compatibility identity. -/
theorem mnBracket_ofBilin_eq_zero_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} :
    PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₁)
        (PreLie.PreLieCochain.ofBilin mul₂) = 0 ↔
      ∀ x y z : g,
        mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z - mul₁ x (mul₂ y z) - mul₂ x (mul₁ y z) -
          mul₁ (mul₂ y x) z - mul₂ (mul₁ y x) z + mul₁ y (mul₂ x z) + mul₂ y (mul₁ x z) = 0 := by
  refine ⟨fun h x y z ↦ ?_, fun h ↦ ?_⟩
  · have hz := congrArg
      (fun P : PreLie.PreLieCochain R g g 2 ↦ P.apply ![x, y] z) h
    rw [PreLie.mnBracket_ofBilin_ofBilin_apply, PreLie.PreLieCochain.zero_apply] at hz
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hz
  · ext xs z
    rw [PreLie.mnBracket_ofBilin_ofBilin_apply, PreLie.PreLieCochain.zero_apply]
    exact h (xs 0) (xs 1) z

/-- Circle-and-bracket characterization of compatible pre-Lie structures over any commutative ring
`R`: `(mul₁, mul₂)` is a compatible pre-Lie pair if and only if `π₁ ∘ π₁ = 0`, `π₂ ∘ π₂ = 0`,
and `[π₁, π₂]^{MN} = 0`. -/
theorem isCompatiblePreLie_iff_mnCircle_eq_zero {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLie mul₁ mul₂ ↔
      PreLie.mnCircle (PreLie.PreLieCochain.ofBilin mul₁)
        (PreLie.PreLieCochain.ofBilin mul₁) = 0 ∧
      PreLie.mnCircle (PreLie.PreLieCochain.ofBilin mul₂)
        (PreLie.PreLieCochain.ofBilin mul₂) = 0 ∧
      PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₁)
        (PreLie.PreLieCochain.ofBilin mul₂) = 0 := by
  rw [isCompatiblePreLie_iff, mnCircle_ofBilin_self_eq_zero_iff, mnCircle_ofBilin_self_eq_zero_iff,
    mnBracket_ofBilin_eq_zero_iff]

/-- **Theorem (`\ref{thm-MC}`)**: over a `2`-torsion-free `R`-module `g`, `(mul₁, mul₂)` is a
compatible pre-Lie algebra structure if and only if `(π₁, π₂)` is a Maurer--Cartan element of
the bidifferential graded Lie algebra `(C^*(g; g), [·, ·]^{MN}, 0, 0)`. -/
theorem isCompatiblePreLie_iff_bidiffMaurerCartan_zero [IsAddTorsionFree g]
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLie mul₁ mul₂ ↔
      IsBidiffMaurerCartan (PreLie.mnCochainSubmodule R g) (PreLie.mnTotalBracket R g)
        0 0
        (DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₁))
        (DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₂)) := by
  rw [isCompatiblePreLie_iff_mnCircle_eq_zero, isBidiffMaurerCartan_iff]
  have hm₁ : DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₁) ∈
      PreLie.mnCochainSubmodule R g 1 := PreLie.of_mem_mnCochainSubmodule 1 _
  have hm₂ : DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₂) ∈
      PreLie.mnCochainSubmodule R g 1 := PreLie.of_mem_mnCochainSubmodule 1 _
  simp only [hm₁, hm₂, true_and, LinearMap.zero_apply, nsmul_zero, zero_add,
    PreLie.mnTotalBracket_of_of, directSum_of_eq_zero_iff]
  have hself (π : PreLie.PreLieCochain R g g 1) :
      PreLie.mnBracket π π = 0 ↔ PreLie.mnCircle π π = 0 := by
    refine ⟨fun hb ↦ ?_, fun hc ↦ by simp [PreLie.mnBracket_def, hc]⟩
    have h2 : (2 : ℕ) • PreLie.mnCircle π π = 0 := by
      have hdef : PreLie.mnBracket π π =
          PreLie.mnCircle π π - (-1 : ℤ) ^ (1 * 1) • (PreLie.mnCircle π π).domCongr rfl :=
        PreLie.mnBracket_def π π
      rw [hb, mul_one, pow_one, neg_one_zsmul, PreLie.PreLieCochain.domCongr_rfl,
        sub_neg_eq_add, ← two_nsmul (PreLie.mnCircle π π)] at hdef
      exact hdef.symm
    ext xs z
    have hz : (2 : ℕ) • (PreLie.mnCircle π π).apply xs z = (2 : ℕ) • (0 : g) := by
      simpa only [PreLie.PreLieCochain.nsmul_apply, PreLie.PreLieCochain.zero_apply,
        nsmul_zero] using congrArg (fun P : PreLie.PreLieCochain R g g 2 ↦ P.apply xs z) h2
    exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : 2 ≠ 0) (add_comm _ _) hz
  rw [hself, hself]

/-- **Theorem (`\ref{thm-MC}`, invertible `2` variant)**: when `2` is invertible in `R`,
`(mul₁, mul₂)` is a compatible pre-Lie structure if and only if `(π₁, π₂)` is a Maurer--Cartan
element of `(C^*(g; g), [·, ·]^{MN}, 0, 0)`. -/
theorem isCompatiblePreLie_iff_bidiffMaurerCartan_zero_of_invertibleTwo (h2 : IsUnit (2 : R))
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} :
    IsCompatiblePreLie mul₁ mul₂ ↔
      IsBidiffMaurerCartan (PreLie.mnCochainSubmodule R g) (PreLie.mnTotalBracket R g)
        0 0
        (DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₁))
        (DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₂)) := by
  rw [isCompatiblePreLie_iff_mnCircle_eq_zero, isBidiffMaurerCartan_iff]
  have hm₁ : DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₁) ∈
      PreLie.mnCochainSubmodule R g 1 := PreLie.of_mem_mnCochainSubmodule 1 _
  have hm₂ : DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₂) ∈
      PreLie.mnCochainSubmodule R g 1 := PreLie.of_mem_mnCochainSubmodule 1 _
  simp only [hm₁, hm₂, true_and, LinearMap.zero_apply, nsmul_zero, zero_add,
    PreLie.mnTotalBracket_of_of, directSum_of_eq_zero_iff]
  have hinv : ((h2.unit⁻¹ : Rˣ) : R) * (2 : R) = 1 :=
    (congrArg (((h2.unit⁻¹ : Rˣ) : R) * ·) h2.unit_spec.symm).trans
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  have hself (π : PreLie.PreLieCochain R g g 1) :
      PreLie.mnBracket π π = 0 ↔ PreLie.mnCircle π π = 0 := by
    refine ⟨fun hb ↦ ?_, fun hc ↦ by simp [PreLie.mnBracket_def, hc]⟩
    have h2ns : (2 : ℕ) • PreLie.mnCircle π π = 0 := by
      have hdef : PreLie.mnBracket π π =
          PreLie.mnCircle π π - (-1 : ℤ) ^ (1 * 1) • (PreLie.mnCircle π π).domCongr rfl :=
        PreLie.mnBracket_def π π
      rw [hb, mul_one, pow_one, neg_one_zsmul, PreLie.PreLieCochain.domCongr_rfl,
        sub_neg_eq_add, ← two_nsmul (PreLie.mnCircle π π)] at hdef
      exact hdef.symm
    have h2s : (2 : R) • PreLie.mnCircle π π = 0 := by
      rwa [← Nat.cast_smul_eq_nsmul R 2 _, Nat.cast_ofNat] at h2ns
    calc
      PreLie.mnCircle π π = (((h2.unit⁻¹ : Rˣ) : R) * (2 : R)) • PreLie.mnCircle π π := by
        rw [hinv, one_smul]
      _ = ((h2.unit⁻¹ : Rˣ) : R) • ((2 : R) • PreLie.mnCircle π π) := mul_smul _ _ _
      _ = 0 := by rw [h2s, smul_zero]
  rw [hself, hself]

/-- **Bidifferential graded Lie algebra of a compatible pre-Lie algebra** (Section 2,
Proposition): for any compatible pre-Lie structure `(mul₁, mul₂)` over a `2`-torsion-free
`R`-module `g`, `(C^*(g; g), [·, ·]^{MN}, d_{π₁}, d_{π₂})` is a bidifferential graded Lie
algebra. -/
theorem IsCompatiblePreLie.isBidiffGradedLieAlgebra_mnBracket [IsAddTorsionFree g]
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} (h : IsCompatiblePreLie mul₁ mul₂) :
    IsBidiffGradedLieAlgebra (PreLie.mnCochainSubmodule R g) 0
      (PreLie.mnTotalBracket R g)
      (PreLie.mnAdjointDiff (PreLie.PreLieCochain.ofBilin mul₁))
      (PreLie.mnAdjointDiff (PreLie.PreLieCochain.ofBilin mul₂)) := by
  obtain ⟨hc₁, hc₂, hb₁₂⟩ := isCompatiblePreLie_iff_mnCircle_eq_zero.mp h
  refine isBidiffGradedLieAlgebra_iff.mpr
    ⟨PreLie.isDGLieAlgebra_mnAdjointDiff hc₁, PreLie.isDGLieAlgebra_mnAdjointDiff hc₂,
      fun x ↦ ?_⟩
  induction x using DirectSum.induction_on with
  | zero => simp
  | of p P =>
    simp only [PreLie.mnAdjointDiff_of, ← map_add, directSum_of_eq_zero_iff]
    exact PreLie.mnBracket_anticomm_of_mnBracket_eq_zero hb₁₂ P
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy, add_zero]

/-- Invertible-`2` variant of `IsCompatiblePreLie.isBidiffGradedLieAlgebra_mnBracket`. -/
theorem IsCompatiblePreLie.isBidiffGradedLieAlgebra_mnBracket_of_invertibleTwo
    (h2 : IsUnit (2 : R)) {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} (h : IsCompatiblePreLie mul₁ mul₂) :
    IsBidiffGradedLieAlgebra (PreLie.mnCochainSubmodule R g) 0
      (PreLie.mnTotalBracket R g)
      (PreLie.mnAdjointDiff (PreLie.PreLieCochain.ofBilin mul₁))
      (PreLie.mnAdjointDiff (PreLie.PreLieCochain.ofBilin mul₂)) := by
  obtain ⟨hc₁, hc₂, hb₁₂⟩ := isCompatiblePreLie_iff_mnCircle_eq_zero.mp h
  refine isBidiffGradedLieAlgebra_iff.mpr
    ⟨PreLie.isDGLieAlgebra_mnAdjointDiff_of_invertibleTwo h2 hc₁,
      PreLie.isDGLieAlgebra_mnAdjointDiff_of_invertibleTwo h2 hc₂, fun x ↦ ?_⟩
  induction x using DirectSum.induction_on with
  | zero => simp
  | of p P =>
    simp only [PreLie.mnAdjointDiff_of, ← map_add, directSum_of_eq_zero_iff]
    exact PreLie.mnBracket_anticomm_of_mnBracket_eq_zero hb₁₂ P
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy, add_zero]

private lemma ofBilin_add (mul mul' : g →ₗ[R] g →ₗ[R] g) :
    PreLie.PreLieCochain.ofBilin (mul + mul') =
      PreLie.PreLieCochain.ofBilin mul + PreLie.PreLieCochain.ofBilin mul' := by
  ext xs z; simp

/-- Circle-and-bracket Maurer--Cartan deformation criterion over any commutative ring `R`:
for a compatible pre-Lie structure `(mul₁, mul₂)`, `(mul₁ + mul₁', mul₂ + mul₂')` is a compatible
pre-Lie structure if and only if `(π₁', π₂')` satisfies the Maurer--Cartan equations with
respect to `(π₁, π₂)`. -/
theorem isCompatiblePreLie_add_iff_mnCircle_mc {mul₁ mul₂ mul₁' mul₂' : g →ₗ[R] g →ₗ[R] g}
    (h : IsCompatiblePreLie mul₁ mul₂) :
    IsCompatiblePreLie (mul₁ + mul₁') (mul₂ + mul₂') ↔
      PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₁)
          (PreLie.PreLieCochain.ofBilin mul₁') +
        PreLie.mnCircle (PreLie.PreLieCochain.ofBilin mul₁')
          (PreLie.PreLieCochain.ofBilin mul₁') = 0 ∧
      PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₂)
          (PreLie.PreLieCochain.ofBilin mul₂') +
        PreLie.mnCircle (PreLie.PreLieCochain.ofBilin mul₂')
          (PreLie.PreLieCochain.ofBilin mul₂') = 0 ∧
      PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₁)
          (PreLie.PreLieCochain.ofBilin mul₂') +
        PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₂)
          (PreLie.PreLieCochain.ofBilin mul₁') +
        PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₁')
          (PreLie.PreLieCochain.ofBilin mul₂') = 0 := by
  obtain ⟨hc₁, hc₂, hb₁₂⟩ := isCompatiblePreLie_iff_mnCircle_eq_zero.mp h
  rw [isCompatiblePreLie_iff_mnCircle_eq_zero]
  let π₁ := PreLie.PreLieCochain.ofBilin mul₁
  let π₂ := PreLie.PreLieCochain.ofBilin mul₂
  let π₁' := PreLie.PreLieCochain.ofBilin mul₁'
  let π₂' := PreLie.PreLieCochain.ofBilin mul₂'
  have h1 : PreLie.mnCircle (π₁ + π₁') (π₁ + π₁') =
      PreLie.mnBracket π₁ π₁' + PreLie.mnCircle π₁' π₁' := by
    rw [PreLie.mnCircle_add_left, PreLie.mnCircle_add_right, PreLie.mnCircle_add_right, hc₁,
      zero_add, PreLie.mnBracket_def, mul_one, pow_one, neg_one_zsmul,
      PreLie.PreLieCochain.domCongr_rfl, sub_neg_eq_add, add_assoc]
  have h2 : PreLie.mnCircle (π₂ + π₂') (π₂ + π₂') =
      PreLie.mnBracket π₂ π₂' + PreLie.mnCircle π₂' π₂' := by
    rw [PreLie.mnCircle_add_left, PreLie.mnCircle_add_right, PreLie.mnCircle_add_right, hc₂,
      zero_add, PreLie.mnBracket_def, mul_one, pow_one, neg_one_zsmul,
      PreLie.PreLieCochain.domCongr_rfl, sub_neg_eq_add, add_assoc]
  have hsymm : PreLie.mnBracket π₁' π₂ = PreLie.mnBracket π₂ π₁' := by
    have hsk := PreLie.mnBracket_skew π₂ π₁'
    rw [mul_one, pow_one, neg_one_zsmul, PreLie.PreLieCochain.domCongr_rfl, neg_neg] at hsk
    exact hsk
  have h12 : PreLie.mnBracket (π₁ + π₁') (π₂ + π₂') =
      PreLie.mnBracket π₁ π₂' + PreLie.mnBracket π₂ π₁' + PreLie.mnBracket π₁' π₂' := by
    rw [PreLie.mnBracket_add_left, PreLie.mnBracket_add_right, PreLie.mnBracket_add_right,
      hb₁₂, zero_add, hsymm, add_assoc]
  simp only [ofBilin_add, h1, h2, h12, π₁, π₂, π₁', π₂']

/-- **Maurer--Cartan deformation theorem** (Section 2, Proposition): for a compatible pre-Lie
algebra `(mul₁, mul₂)` over a `2`-torsion-free `R`-module `g`, `(mul₁ + mul₁', mul₂ + mul₂')` is a
compatible pre-Lie structure if and only if `(π₁', π₂')` is a Maurer--Cartan element of the
bidifferential graded Lie algebra `(C^*(g; g), [·, ·]^{MN}, d_{π₁}, d_{π₂})`. -/
theorem isCompatiblePreLie_add_iff_bidiffMaurerCartan [IsAddTorsionFree g]
    {mul₁ mul₂ mul₁' mul₂' : g →ₗ[R] g →ₗ[R] g} (h : IsCompatiblePreLie mul₁ mul₂) :
    IsCompatiblePreLie (mul₁ + mul₁') (mul₂ + mul₂') ↔
      IsBidiffMaurerCartan (PreLie.mnCochainSubmodule R g) (PreLie.mnTotalBracket R g)
        (PreLie.mnAdjointDiff (PreLie.PreLieCochain.ofBilin mul₁))
        (PreLie.mnAdjointDiff (PreLie.PreLieCochain.ofBilin mul₂))
        (DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₁'))
        (DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₂')) := by
  rw [isCompatiblePreLie_add_iff_mnCircle_mc h, isBidiffMaurerCartan_iff]
  have hm₁ : DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₁') ∈
      PreLie.mnCochainSubmodule R g 1 := PreLie.of_mem_mnCochainSubmodule 1 _
  have hm₂ : DirectSum.of (PreLie.PreLieCochain R g g) 1 (PreLie.PreLieCochain.ofBilin mul₂') ∈
      PreLie.mnCochainSubmodule R g 1 := PreLie.of_mem_mnCochainSubmodule 1 _
  simp only [hm₁, hm₂, true_and, PreLie.mnAdjointDiff_of, PreLie.mnTotalBracket_of_of,
    ← map_nsmul, ← map_add, directSum_of_eq_zero_iff]
  have hmc (π π' : PreLie.PreLieCochain R g g 1) :
      PreLie.mnBracket π π' + PreLie.mnCircle π' π' = 0 ↔
        (2 : ℕ) • PreLie.mnBracket π π' + PreLie.mnBracket π' π' = 0 := by
    have hbr : PreLie.mnBracket π' π' = (2 : ℕ) • PreLie.mnCircle π' π' := by
      rw [PreLie.mnBracket_def, mul_one, pow_one, neg_one_zsmul,
        PreLie.PreLieCochain.domCongr_rfl, sub_neg_eq_add, ← two_nsmul (PreLie.mnCircle π' π')]
    rw [hbr, ← nsmul_add]
    refine ⟨fun h0 ↦ by rw [h0, nsmul_zero], fun h0 ↦ ?_⟩
    ext xs z
    have hz : (2 : ℕ) • (PreLie.mnBracket π π' + PreLie.mnCircle π' π').apply xs z =
        (2 : ℕ) • (0 : g) := by
      simpa only [PreLie.PreLieCochain.nsmul_apply, PreLie.PreLieCochain.zero_apply,
        nsmul_zero] using congrArg (fun P : PreLie.PreLieCochain R g g 2 ↦ P.apply xs z) h0
    exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : 2 ≠ 0) (add_comm _ _) hz
  rw [hmc, hmc]

end MaurerCartan

/-! ### 2. Pre-Lie Coboundary Operator and Compatible Pre-Lie Cohomology -/

section PreLieSelf

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

/-- The pre-Lie coboundary operator
`δ_π : PreLieCochain R g g p →ₗ[R] PreLieCochain R g g (p + 1)` defined by
`δ_π f = (-1)^p • [π, f]^{MN}`. -/
def preLieSelfCoboundary (mul : g →ₗ[R] g →ₗ[R] g) (p : ℕ) :
    PreLie.PreLieCochain R g g p →ₗ[R] PreLie.PreLieCochain R g g (p + 1) where
  toFun f :=
    ((-1 : ℤ) ^ p • PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul) f).domCongr
      (Nat.add_comm 1 p)
  map_add' f₁ f₂ := by simp [PreLie.mnBracket_add_right, smul_add]
  map_smul' c f := by simp [PreLie.mnBracket_smul_right, smul_comm c]

/-- Definitional unfolding of `preLieSelfCoboundary`. -/
theorem preLieSelfCoboundary_def (mul : g →ₗ[R] g →ₗ[R] g) (p : ℕ)
    (f : PreLie.PreLieCochain R g g p) :
    preLieSelfCoboundary mul p f =
      ((-1 : ℤ) ^ p • PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul) f).domCongr
        (Nat.add_comm 1 p) := by
  simp only [preLieSelfCoboundary, LinearMap.coe_mk, AddHom.coe_mk]

/-- Explicit Chevalley--Eilenberg alternating-sum formula for `preLieSelfCoboundary` (`main.tex`
Section 3.1). -/
theorem preLieSelfCoboundary_apply (mul : g →ₗ[R] g →ₗ[R] g) (p : ℕ)
    (f : PreLie.PreLieCochain R g g p) (xs : Fin (p + 1) → g) (z : g) :
    (preLieSelfCoboundary mul p f).apply xs z =
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • mul (xs i) (f.apply (Fin.removeNth i xs) z)) +
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • mul (f.apply (Fin.removeNth i xs) (xs i)) z) -
      (∑ i : Fin (p + 1), (-1 : ℤ) ^ (i : ℕ) • f.apply (Fin.removeNth i xs) (mul (xs i) z)) +
      (match p, f, xs with
       | 0, _, _ => 0
       | p' + 1, f, xs =>
         ∑ i : Fin (p' + 2), ∑ j : Fin (p' + 2),
           if hij : i < j then
             (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
               f.apply (Fin.cons (mul (xs i) (xs j) - mul (xs j) (xs i))
                 (Fin.removeNth
                   ⟨(i : ℕ), Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
                   (Fin.removeNth j xs))) z
           else 0) :=
  PreLie.mnBracket_ofBilin_apply mul f xs z

/-- Pointwise degree-`1` coboundary formula for `N : Module.End R g`:
`(δ_π N)(x, y) = x · N(y) + N(x) · y - N(x · y)`. -/
theorem preLieSelfCoboundary_zero_apply (mul : g →ₗ[R] g →ₗ[R] g) (N : Module.End R g)
    (x y : g) :
    (preLieSelfCoboundary mul 0 (PreLie.PreLieCochain.ofLinearMap N)).apply ![x] y =
      mul x (N y) + mul (N x) y - N (mul x y) := by
  rw [preLieSelfCoboundary_apply]
  simp

/-- Pointwise degree-`2` coboundary formula for `ω : g →ₗ[R] g →ₗ[R] g`. -/
theorem preLieSelfCoboundary_one_apply (mul ω : g →ₗ[R] g →ₗ[R] g)
    (xs : Fin 2 → g) (z : g) :
    (preLieSelfCoboundary mul 1 (PreLie.PreLieCochain.ofBilin ω)).apply xs z =
      -(mul (ω (xs 0) (xs 1)) z + ω (mul (xs 0) (xs 1)) z - mul (xs 0) (ω (xs 1) z) -
        ω (xs 0) (mul (xs 1) z) - mul (ω (xs 1) (xs 0)) z - ω (mul (xs 1) (xs 0)) z +
        mul (xs 1) (ω (xs 0) z) + ω (xs 1) (mul (xs 0) z)) := by
  have hxs : xs ∘ finCongr (Nat.add_comm 1 1) = xs := by ext i; rfl
  rw [preLieSelfCoboundary_def, PreLie.PreLieCochain.domCongr_apply, hxs,
    PreLie.PreLieCochain.zsmul_apply, pow_one, neg_one_zsmul,
    PreLie.mnBracket_ofBilin_ofBilin_apply]

private lemma directSum_of_preLieSelfCoboundary (mul : g →ₗ[R] g →ₗ[R] g) (p : ℕ)
    (f : PreLie.PreLieCochain R g g p) :
    DirectSum.of (PreLie.PreLieCochain R g g) (p + 1) (preLieSelfCoboundary mul p f) =
      (-1 : ℤ) ^ p •
        PreLie.mnAdjointDiff (PreLie.PreLieCochain.ofBilin mul)
          (DirectSum.of (PreLie.PreLieCochain R g g) p f) := by
  have hdom : ∀ {m n : ℕ} (h : m = n) (P : PreLie.PreLieCochain R g g m),
      DirectSum.of (PreLie.PreLieCochain R g g) n (P.domCongr h) =
        DirectSum.of (PreLie.PreLieCochain R g g) m P := by
    intro m n h P; subst h; rfl
  rw [preLieSelfCoboundary_def, hdom, map_zsmul, PreLie.mnAdjointDiff_of]

/-- Over any commutative ring `R`, `2 • δ_π(δ_π f) = 0` whenever `mul` is left-symmetric. -/
theorem two_nsmul_preLieSelfCoboundary_comp_self {mul : g →ₗ[R] g →ₗ[R] g}
    (hmul : LinearMap.IsLeftSymmetric mul) (p : ℕ) (f : PreLie.PreLieCochain R g g p) :
    (2 : ℕ) • (preLieSelfCoboundary mul (p + 1) (preLieSelfCoboundary mul p f)) = 0 := by
  have hc := mnCircle_ofBilin_self_eq_zero_iff.mpr hmul
  rw [← directSum_of_eq_zero_iff (p := p + 2),
    map_nsmul, directSum_of_preLieSelfCoboundary, directSum_of_preLieSelfCoboundary,
    map_zsmul, PreLie.mnAdjointDiff_of, PreLie.mnAdjointDiff_of, ← map_zsmul, ← map_zsmul,
    ← map_nsmul, directSum_of_eq_zero_iff, smul_comm (2 : ℕ), smul_comm (2 : ℕ),
    PreLie.two_nsmul_mnBracket_self_mnBracket_of_mnCircle_eq_zero hc f, smul_zero, smul_zero]

/-- **Square-zero property of the pre-Lie coboundary** (`δ_π^2 = 0`, `main.tex` Section 3.1):
over a `2`-torsion-free `R`-module `g`,
`preLieSelfCoboundary mul (p + 1) ∘ₗ preLieSelfCoboundary mul p = 0`. -/
theorem preLieSelfCoboundary_comp_self [IsAddTorsionFree g] {mul : g →ₗ[R] g →ₗ[R] g}
    (hmul : LinearMap.IsLeftSymmetric mul) (p : ℕ) :
    preLieSelfCoboundary mul (p + 1) ∘ₗ preLieSelfCoboundary mul p = 0 := by
  ext f xs z
  have hz :
      (2 : ℕ) • (preLieSelfCoboundary mul (p + 1) (preLieSelfCoboundary mul p f)).apply xs z =
        (2 : ℕ) • (0 : g) := by
    simpa only [PreLie.PreLieCochain.nsmul_apply, PreLie.PreLieCochain.zero_apply, nsmul_zero] using
      congrArg (fun P : PreLie.PreLieCochain R g g (p + 2) ↦ P.apply xs z)
        (two_nsmul_preLieSelfCoboundary_comp_self hmul p f)
  exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : 2 ≠ 0) (add_comm _ _) hz

/-- Invertible-`2` variant of `preLieSelfCoboundary_comp_self`. -/
theorem preLieSelfCoboundary_comp_self_of_invertibleTwo (h2 : IsUnit (2 : R))
    {mul : g →ₗ[R] g →ₗ[R] g} (hmul : LinearMap.IsLeftSymmetric mul) (p : ℕ) :
    preLieSelfCoboundary mul (p + 1) ∘ₗ preLieSelfCoboundary mul p = 0 := by
  refine LinearMap.ext fun f ↦ ?_
  have h2ns := two_nsmul_preLieSelfCoboundary_comp_self hmul p f
  have h2s : (2 : R) • (preLieSelfCoboundary mul (p + 1) (preLieSelfCoboundary mul p f)) = 0 := by
    rwa [← Nat.cast_smul_eq_nsmul R 2 _, Nat.cast_ofNat] at h2ns
  have hinv : ((h2.unit⁻¹ : Rˣ) : R) * (2 : R) = 1 :=
    (congrArg (((h2.unit⁻¹ : Rˣ) : R) * ·) h2.unit_spec.symm).trans
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  calc
    preLieSelfCoboundary mul (p + 1) (preLieSelfCoboundary mul p f) =
        (((h2.unit⁻¹ : Rˣ) : R) * (2 : R)) •
          preLieSelfCoboundary mul (p + 1) (preLieSelfCoboundary mul p f) := by
      rw [hinv, one_smul]
    _ = ((h2.unit⁻¹ : Rˣ) : R) •
          ((2 : R) • preLieSelfCoboundary mul (p + 1) (preLieSelfCoboundary mul p f)) :=
      mul_smul _ _ _
    _ = 0 := by rw [h2s, smul_zero]

/-- Over any commutative ring `R`, if `[π₁, π₂]^{MN} = 0`, then `δ_{π₁}` and `δ_{π₂}`
anticommute: `δ_{π₂}(δ_{π₁} f) + δ_{π₁}(δ_{π₂} f) = 0`. -/
theorem preLieSelfCoboundary_anticomm {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (hb : PreLie.mnBracket (PreLie.PreLieCochain.ofBilin mul₁)
      (PreLie.PreLieCochain.ofBilin mul₂) = 0)
    (p : ℕ) (f : PreLie.PreLieCochain R g g p) :
    preLieSelfCoboundary mul₂ (p + 1) (preLieSelfCoboundary mul₁ p f) +
      preLieSelfCoboundary mul₁ (p + 1) (preLieSelfCoboundary mul₂ p f) = 0 := by
  rw [← directSum_of_eq_zero_iff (p := p + 2),
    map_add, directSum_of_preLieSelfCoboundary, directSum_of_preLieSelfCoboundary,
    directSum_of_preLieSelfCoboundary, directSum_of_preLieSelfCoboundary]
  simp only [map_zsmul, PreLie.mnAdjointDiff_of]
  rw [← smul_add, ← smul_add, ← map_add]
  have hac := (add_comm _ _).trans (PreLie.mnBracket_anticomm_of_mnBracket_eq_zero hb f)
  rw [hac, map_zero, smul_zero, smul_zero]

end PreLieSelf

/-- Space of `(m + 1)`-cochains `ℭ^{m+1}(g; g) = ⨁_{i=0}^m C^{m+1}(g; g)` of a compatible
pre-Lie algebra (`n = m + 1 ≥ 1`). -/
abbrev CompatPreLieSelfCochain (R g : Type*) [CommRing R] [AddCommGroup g] [Module R g]
    (m : ℕ) :=
  Fin (m + 1) → PreLie.PreLieCochain R g g m

section Cohomology

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

/-- Coboundary operator `δ^{m+1} : ℭ^{m+1}(g; g) →ₗ[R] ℭ^{m+2}(g; g)` of a compatible
pre-Lie structure `(mul₁, mul₂)` (`main.tex`, Section 3.1):
`(δ f)_0 = δ_{π₁}(f_0)`, `(δ f)_i = δ_{π₂}(f_{i-1}) + δ_{π₁}(f_i)` for `0 < i < m + 1`, and
`(δ f)_{m+1} = δ_{π₂}(f_m)`. -/
def compatPreLieSelfCoboundary (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (m : ℕ) :
    CompatPreLieSelfCochain R g m →ₗ[R] CompatPreLieSelfCochain R g (m + 1) where
  toFun f i :=
    if hi0 : (i : ℕ) = 0 then
      preLieSelfCoboundary mul₁ m (f 0)
    else if hilast : (i : ℕ) = m + 1 then
      preLieSelfCoboundary mul₂ m (f (Fin.last m))
    else
      preLieSelfCoboundary mul₂ m (f ⟨(i : ℕ) - 1, by omega⟩) +
        preLieSelfCoboundary mul₁ m (f ⟨(i : ℕ), by omega⟩)
  map_add' f₁ f₂ := by
    ext i
    simp only [Pi.add_apply, map_add]
    split_ifs <;> abel_nf
  map_smul' c f := by
    ext i
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    split_ifs <;> simp [smul_add]

@[simp]
theorem compatPreLieSelfCoboundary_apply_zero (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (m : ℕ)
    (f : CompatPreLieSelfCochain R g m) :
    compatPreLieSelfCoboundary mul₁ mul₂ m f 0 = preLieSelfCoboundary mul₁ m (f 0) := by
  simp [compatPreLieSelfCoboundary]

@[simp]
theorem compatPreLieSelfCoboundary_apply_last (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (m : ℕ)
    (f : CompatPreLieSelfCochain R g m) :
    compatPreLieSelfCoboundary mul₁ mul₂ m f (Fin.last (m + 1)) =
      preLieSelfCoboundary mul₂ m (f (Fin.last m)) := by
  simp [compatPreLieSelfCoboundary]

theorem compatPreLieSelfCoboundary_apply_mid (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (m : ℕ)
    (f : CompatPreLieSelfCochain R g m) (i : Fin (m + 2)) (hi0 : (i : ℕ) ≠ 0)
    (hilast : (i : ℕ) ≠ m + 1) :
    compatPreLieSelfCoboundary mul₁ mul₂ m f i =
      preLieSelfCoboundary mul₂ m (f ⟨(i : ℕ) - 1, by omega⟩) +
        preLieSelfCoboundary mul₁ m (f ⟨(i : ℕ), by omega⟩) := by
  dsimp only [compatPreLieSelfCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dite_eq_right hi0, dite_eq_right hilast]

private lemma compatPreLieSelfCoboundary_comp_self_aux
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h1 : ∀ p f, preLieSelfCoboundary mul₁ (p + 1) (preLieSelfCoboundary mul₁ p f) = 0)
    (h2 : ∀ p f, preLieSelfCoboundary mul₂ (p + 1) (preLieSelfCoboundary mul₂ p f) = 0)
    (h12 : ∀ p f,
      preLieSelfCoboundary mul₂ (p + 1) (preLieSelfCoboundary mul₁ p f) +
        preLieSelfCoboundary mul₁ (p + 1) (preLieSelfCoboundary mul₂ p f) = 0)
    (m : ℕ) :
    compatPreLieSelfCoboundary mul₁ mul₂ (m + 1) ∘ₗ compatPreLieSelfCoboundary mul₁ mul₂ m = 0 := by
  refine LinearMap.ext fun f ↦ funext fun i ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  have hi_lt : (i : ℕ) < m + 3 := i.isLt
  by_cases hi0 : (i : ℕ) = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    rw [compatPreLieSelfCoboundary_apply_zero, compatPreLieSelfCoboundary_apply_zero]
    exact h1 m (f 0)
  · by_cases hilast : (i : ℕ) = m + 2
    · have hi : i = Fin.last (m + 2) := Fin.ext hilast
      subst hi
      rw [compatPreLieSelfCoboundary_apply_last, compatPreLieSelfCoboundary_apply_last]
      exact h2 m (f (Fin.last m))
    · rw [compatPreLieSelfCoboundary_apply_mid _ _ _ _ i hi0 hilast]
      by_cases hm0 : m = 0
      · subst hm0
        have hi1 : (⟨(i : ℕ) - 1, by omega⟩ : Fin 2) = 0 := by ext; simp; omega
        have hi2 : (⟨(i : ℕ), by omega⟩ : Fin 2) = Fin.last 1 := by ext; simp; omega
        rw [hi1, hi2, compatPreLieSelfCoboundary_apply_zero, compatPreLieSelfCoboundary_apply_last]
        exact h12 0 (f 0)
      · by_cases hi_one : (i : ℕ) = 1
        · have hi1 : (⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 2)) = 0 := by ext; simp [hi_one]
          have hi2_0 : ((⟨(i : ℕ), by omega⟩ : Fin (m + 2)) : ℕ) ≠ 0 := by simp [hi_one]
          have hi2_last : ((⟨(i : ℕ), by omega⟩ : Fin (m + 2)) : ℕ) ≠ m + 1 := by
            simp [hi_one]; omega
          rw [hi1, compatPreLieSelfCoboundary_apply_zero,
            compatPreLieSelfCoboundary_apply_mid _ _ _ _ _ hi2_0 hi2_last, map_add]
          have hf0 : (⟨((⟨(i : ℕ), by omega⟩ : Fin (m + 2)) : ℕ) - 1, by omega⟩ :
              Fin (m + 1)) = 0 := by ext; simp [hi_one]
          rw [hf0, ← add_assoc, h12 m (f 0), zero_add]
          exact h1 m _
        · by_cases hi_pen : (i : ℕ) = m + 1
          · have hi1_0 : ((⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ) ≠ 0 := by
              simp [hi_pen]; omega
            have hi1_last : ((⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ) ≠ m + 1 := by
              simp [hi_pen]
            have hi2 : (⟨(i : ℕ), by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
              ext; simp [hi_pen]
            rw [hi2, compatPreLieSelfCoboundary_apply_last,
              compatPreLieSelfCoboundary_apply_mid _ _ _ _ _ hi1_0 hi1_last, map_add]
            have hfl : (⟨((⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ), by omega⟩ :
                Fin (m + 1)) = Fin.last m := by ext; simp [hi_pen]
            rw [hfl]
            calc
              preLieSelfCoboundary mul₂ (m + 1)
                  (preLieSelfCoboundary mul₂ m (f ⟨(i : ℕ) - 1 - 1, by omega⟩)) +
                preLieSelfCoboundary mul₂ (m + 1)
                  (preLieSelfCoboundary mul₁ m (f (Fin.last m))) +
                preLieSelfCoboundary mul₁ (m + 1)
                  (preLieSelfCoboundary mul₂ m (f (Fin.last m)))
                = preLieSelfCoboundary mul₂ (m + 1)
                    (preLieSelfCoboundary mul₂ m (f ⟨(i : ℕ) - 1 - 1, by omega⟩)) +
                  (preLieSelfCoboundary mul₂ (m + 1)
                    (preLieSelfCoboundary mul₁ m (f (Fin.last m))) +
                   preLieSelfCoboundary mul₁ (m + 1)
                    (preLieSelfCoboundary mul₂ m (f (Fin.last m)))) := add_assoc _ _ _
              _ = 0 := by rw [h2 m _, h12 m _, add_zero]
          · have hi1_0 : ((⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ) ≠ 0 := by
              change (i : ℕ) - 1 ≠ 0; omega
            have hi1_last : ((⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ) ≠ m + 1 := by
              change (i : ℕ) - 1 ≠ m + 1; omega
            have hi2_0 : ((⟨(i : ℕ), by omega⟩ : Fin (m + 2)) : ℕ) ≠ 0 := hi0
            have hi2_last : ((⟨(i : ℕ), by omega⟩ : Fin (m + 2)) : ℕ) ≠ m + 1 := hi_pen
            rw [compatPreLieSelfCoboundary_apply_mid _ _ _ _ _ hi1_0 hi1_last,
              compatPreLieSelfCoboundary_apply_mid _ _ _ _ _ hi2_0 hi2_last, map_add, map_add]
            have hmid :
                (⟨((⟨(i : ℕ), by omega⟩ : Fin (m + 2)) : ℕ) - 1, by omega⟩ : Fin (m + 1)) =
                ⟨((⟨(i : ℕ) - 1, by omega⟩ : Fin (m + 2)) : ℕ), by omega⟩ := by ext; simp
            rw [hmid]
            calc
              preLieSelfCoboundary mul₂ (m + 1)
                  (preLieSelfCoboundary mul₂ m (f ⟨(i : ℕ) - 1 - 1, by omega⟩)) +
                preLieSelfCoboundary mul₂ (m + 1)
                  (preLieSelfCoboundary mul₁ m (f ⟨(i : ℕ) - 1, by omega⟩)) +
                (preLieSelfCoboundary mul₁ (m + 1)
                  (preLieSelfCoboundary mul₂ m (f ⟨(i : ℕ) - 1, by omega⟩)) +
                 preLieSelfCoboundary mul₁ (m + 1)
                  (preLieSelfCoboundary mul₁ m (f ⟨(i : ℕ), by omega⟩)))
                = preLieSelfCoboundary mul₂ (m + 1)
                    (preLieSelfCoboundary mul₂ m (f ⟨(i : ℕ) - 1 - 1, by omega⟩)) +
                  (preLieSelfCoboundary mul₂ (m + 1)
                    (preLieSelfCoboundary mul₁ m (f ⟨(i : ℕ) - 1, by omega⟩)) +
                   preLieSelfCoboundary mul₁ (m + 1)
                    (preLieSelfCoboundary mul₂ m (f ⟨(i : ℕ) - 1, by omega⟩))) +
                  preLieSelfCoboundary mul₁ (m + 1)
                    (preLieSelfCoboundary mul₁ m (f ⟨(i : ℕ), by omega⟩)) := by abel
              _ = 0 := by
                  rw [h2 m _, h12 m _, h1 m _, add_zero, add_zero]

/-- **Theorem (`\ref{coboundary-operaor}`)**: for any compatible pre-Lie structure `(mul₁, mul₂)`
over a `2`-torsion-free `R`-module `g`, the coboundary operator `δ` satisfies `δ ∘ δ = 0`. -/
theorem compatPreLieSelfCoboundary_comp_self [IsAddTorsionFree g]
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} (h : IsCompatiblePreLie mul₁ mul₂) (m : ℕ) :
    compatPreLieSelfCoboundary mul₁ mul₂ (m + 1) ∘ₗ compatPreLieSelfCoboundary mul₁ mul₂ m = 0 :=
  compatPreLieSelfCoboundary_comp_self_aux
    (fun p f ↦ LinearMap.congr_fun (preLieSelfCoboundary_comp_self h.isLeftSymmetric_left p) f)
    (fun p f ↦ LinearMap.congr_fun (preLieSelfCoboundary_comp_self h.isLeftSymmetric_right p) f)
    (fun p f ↦ preLieSelfCoboundary_anticomm
      (isCompatiblePreLie_iff_mnCircle_eq_zero.mp h).2.2 p f) m

/-- Invertible-`2` variant of `compatPreLieSelfCoboundary_comp_self`. -/
theorem compatPreLieSelfCoboundary_comp_self_of_invertibleTwo (h2 : IsUnit (2 : R))
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} (h : IsCompatiblePreLie mul₁ mul₂) (m : ℕ) :
    compatPreLieSelfCoboundary mul₁ mul₂ (m + 1) ∘ₗ compatPreLieSelfCoboundary mul₁ mul₂ m = 0 :=
  compatPreLieSelfCoboundary_comp_self_aux
    (fun p f ↦ LinearMap.congr_fun
      (preLieSelfCoboundary_comp_self_of_invertibleTwo h2 h.isLeftSymmetric_left p) f)
    (fun p f ↦ LinearMap.congr_fun
      (preLieSelfCoboundary_comp_self_of_invertibleTwo h2 h.isLeftSymmetric_right p) f)
    (fun p f ↦ preLieSelfCoboundary_anticomm
      (isCompatiblePreLie_iff_mnCircle_eq_zero.mp h).2.2 p f) m

/-- The `(m + 1)`-th cohomology module `ℌ^{m+1}(g; g)` (`m = 0` gives `ℌ^1`, `m = 1` gives `ℌ^2`)
of the compatible pre-Lie cochain complex `(ℭ^*(g; g), δ)`. -/
def CompatPreLieSelfCohomology (mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g) (m : ℕ) : Type _ :=
  match m with
  | 0 => LinearMap.ker (compatPreLieSelfCoboundary mul₁ mul₂ 0)
  | k + 1 =>
    (LinearMap.ker (compatPreLieSelfCoboundary mul₁ mul₂ (k + 1))) ⧸
      ((LinearMap.range (compatPreLieSelfCoboundary mul₁ mul₂ k)).comap
        (LinearMap.ker (compatPreLieSelfCoboundary mul₁ mul₂ (k + 1))).subtype)

/-- Canonical `R`-linear equivalence `CompatPreLieSelfCochain R g 0 ≃ₗ[R] Module.End R g`. -/
def compatPreLieSelfCochainZeroEquiv :
    CompatPreLieSelfCochain R g 0 ≃ₗ[R] Module.End R g where
  toFun f :=
    { toFun := fun z ↦ (f 0).apply Fin.elim0 z
      map_add' := fun z₁ z₂ ↦ (f 0).apply_add_right _ z₁ z₂
      map_smul' := fun r z ↦ (f 0).apply_smul_right _ r z }
  invFun N _ := PreLie.PreLieCochain.ofLinearMap N
  left_inv f := by
    ext i xs z
    fin_cases i
    have hxs : xs = Fin.elim0 := Subsingleton.elim _ _
    subst hxs; rfl
  right_inv N := by ext z; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma update_fin1_zero (a : g) :
    Function.update (![0] : Fin 1 → g) 0 a = ![a] := by
  ext i
  fin_cases i
  simp

/-- Canonical `R`-linear equivalence
`CompatPreLieSelfCochain R g 1 ≃ₗ[R] (g →ₗ[R] g →ₗ[R] g) × (g →ₗ[R] g →ₗ[R] g)`. -/
def compatPreLieSelfCochainOneEquiv :
    CompatPreLieSelfCochain R g 1 ≃ₗ[R] (g →ₗ[R] g →ₗ[R] g) × (g →ₗ[R] g →ₗ[R] g) where
  toFun ω :=
    (LinearMap.mk₂ R (fun x z ↦ (ω 0).apply ![x] z)
      (fun x₁ x₂ z ↦ by
        have h := (ω 0).apply_update_add ![0] 0 x₁ x₂ z
        rwa [update_fin1_zero, update_fin1_zero, update_fin1_zero] at h)
      (fun r x z ↦ by
        have h := (ω 0).apply_update_smul ![0] 0 r x z
        rwa [update_fin1_zero, update_fin1_zero] at h)
      (fun x z₁ z₂ ↦ (ω 0).apply_add_right ![x] z₁ z₂)
      (fun r x z ↦ (ω 0).apply_smul_right ![x] r z),
     LinearMap.mk₂ R (fun x z ↦ (ω 1).apply ![x] z)
      (fun x₁ x₂ z ↦ by
        have h := (ω 1).apply_update_add ![0] 0 x₁ x₂ z
        rwa [update_fin1_zero, update_fin1_zero, update_fin1_zero] at h)
      (fun r x z ↦ by
        have h := (ω 1).apply_update_smul ![0] 0 r x z
        rwa [update_fin1_zero, update_fin1_zero] at h)
      (fun x z₁ z₂ ↦ (ω 1).apply_add_right ![x] z₁ z₂)
      (fun r x z ↦ (ω 1).apply_smul_right ![x] r z))
  invFun p i :=
    if i = 0 then PreLie.PreLieCochain.ofBilin p.1 else PreLie.PreLieCochain.ofBilin p.2
  left_inv ω := by
    ext i xs z
    fin_cases i
    · have hxs : xs = ![xs 0] := by ext k; fin_cases k; rfl
      rw [hxs]; rfl
    · have hxs : xs = ![xs 0] := by ext k; fin_cases k; rfl
      rw [hxs]; rfl
  right_inv p := by ext x z <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A `2`-cochain `ω : CompatPreLieSelfCochain R g 1` lies in `ker (δ^2)` if and only if its
two components satisfy `IsCompatiblePreLieTwoCocycle`. -/
theorem mem_ker_compatPreLieSelfCoboundary_one_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (ω : CompatPreLieSelfCochain R g 1) :
    ω ∈ LinearMap.ker (compatPreLieSelfCoboundary mul₁ mul₂ 1) ↔
      IsCompatiblePreLieTwoCocycle mul₁ mul₂
        (compatPreLieSelfCochainOneEquiv ω).1 (compatPreLieSelfCochainOneEquiv ω).2 := by
  have hω0 : ω 0 = PreLie.PreLieCochain.ofBilin (compatPreLieSelfCochainOneEquiv ω).1 := by
    ext xs z
    have hxs : xs = ![xs 0] := by ext k; fin_cases k; rfl
    rw [hxs]; rfl
  have hω1 : ω 1 = PreLie.PreLieCochain.ofBilin (compatPreLieSelfCochainOneEquiv ω).2 := by
    ext xs z
    have hxs : xs = ![xs 0] := by ext k; fin_cases k; rfl
    rw [hxs]; rfl
  have hmid1 : compatPreLieSelfCoboundary mul₁ mul₂ 1 ω 1 =
      preLieSelfCoboundary mul₂ 1 (ω 0) + preLieSelfCoboundary mul₁ 1 (ω 1) := by
    rw [compatPreLieSelfCoboundary_apply_mid _ _ _ _ (1 : Fin 3) (by decide) (by decide)]
    congr 2
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have hfin3 : ∀ P : Fin 3 → Prop, (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P (Fin.last 2) :=
    fun P ↦ ⟨fun h ↦ ⟨h 0, h 1, h (Fin.last 2)⟩,
      fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [LinearMap.mem_ker, funext_iff, hfin3]
  simp only [Pi.zero_apply, compatPreLieSelfCoboundary_apply_zero,
    compatPreLieSelfCoboundary_apply_last, hmid1, hlast1, hω0, hω1,
    PreLie.PreLieCochain.ext_iff, PreLie.PreLieCochain.zero_apply,
    PreLie.PreLieCochain.add_apply, preLieSelfCoboundary_one_apply,
    isCompatiblePreLieTwoCocycle_iff]
  refine ⟨fun ⟨h1, h12, h2⟩ ↦ ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    fun ⟨h1, h2, h12⟩ ↦ ⟨fun xs z ↦ ?_, fun xs z ↦ ?_, fun xs z ↦ ?_⟩⟩
  · exact neg_eq_zero.mp (h1 ![x, y] z)
  · exact neg_eq_zero.mp (h2 ![x, y] z)
  · have h := h12 ![x, y] z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [← neg_add, neg_eq_zero, add_comm] at h
    exact h
  · rw [h1, neg_zero]
  · rw [← neg_add, neg_eq_zero]
    exact (add_comm _ _).trans (h12 (xs 0) (xs 1) z)
  · rw [h2, neg_zero]

/-- A `2`-cochain `ω : CompatPreLieSelfCochain R g 1` lies in `range (δ^1)` if and only if its
two components satisfy `IsCompatiblePreLieTwoCoboundary`. -/
theorem mem_range_compatPreLieSelfCoboundary_zero_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (ω : CompatPreLieSelfCochain R g 1) :
    ω ∈ LinearMap.range (compatPreLieSelfCoboundary mul₁ mul₂ 0) ↔
      IsCompatiblePreLieTwoCoboundary mul₁ mul₂
        (compatPreLieSelfCochainOneEquiv ω).1 (compatPreLieSelfCochainOneEquiv ω).2 := by
  rw [LinearMap.mem_range, isCompatiblePreLieTwoCoboundary_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨compatPreLieSelfCochainZeroEquiv f, ?_, ?_⟩,
    fun ⟨N, h1, h2⟩ ↦ ⟨compatPreLieSelfCochainZeroEquiv.symm N, ?_⟩⟩
  · ext x z
    have h0 := congrArg (fun g' : CompatPreLieSelfCochain R g 1 ↦ (g' 0).apply ![x] z) hf
    have hf0 : f 0 = PreLie.PreLieCochain.ofLinearMap (compatPreLieSelfCochainZeroEquiv f) := by
      ext ys w; have hys : ys = Fin.elim0 := Subsingleton.elim _ _; subst hys; rfl
    rw [compatPreLieSelfCoboundary_apply_zero, hf0, preLieSelfCoboundary_zero_apply] at h0
    simp only [LinearMap.nijenhuisBilin_apply]
    change (ω 0).apply ![x] z = _
    rw [← h0]; abel
  · ext x z
    have h1' := congrArg (fun g' : CompatPreLieSelfCochain R g 1 ↦ (g' 1).apply ![x] z) hf
    have hf0 : f 0 = PreLie.PreLieCochain.ofLinearMap (compatPreLieSelfCochainZeroEquiv f) := by
      ext ys w; have hys : ys = Fin.elim0 := Subsingleton.elim _ _; subst hys; rfl
    rw [show (1 : Fin 2) = Fin.last 1 from rfl, compatPreLieSelfCoboundary_apply_last,
      Fin.last_zero, hf0, preLieSelfCoboundary_zero_apply] at h1'
    change _ = (ω 1).apply ![x] z at h1'
    simp only [LinearMap.nijenhuisBilin_apply]
    change (ω 1).apply ![x] z = _
    rw [← h1']; abel
  · ext i xs z
    have hxs : xs = ![xs 0] := by ext k; fin_cases k; rfl
    rw [hxs]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [compatPreLieSelfCoboundary_apply_zero]
      change (preLieSelfCoboundary mul₁ 0 (PreLie.PreLieCochain.ofLinearMap N)).apply ![xs 0] z =
        (compatPreLieSelfCochainOneEquiv ω).1 (xs 0) z
      rw [preLieSelfCoboundary_zero_apply, h1, LinearMap.nijenhuisBilin_apply]; abel
    · rw [show (1 : Fin 2) = Fin.last 1 from rfl, compatPreLieSelfCoboundary_apply_last,
        Fin.last_zero]
      change (preLieSelfCoboundary mul₂ 0 (PreLie.PreLieCochain.ofLinearMap N)).apply ![xs 0] z =
        (compatPreLieSelfCochainOneEquiv ω).2 (xs 0) z
      rw [preLieSelfCoboundary_zero_apply, h2, LinearMap.nijenhuisBilin_apply]; abel

/-- Triviality of the second cohomology module `ℌ^2(g; g)`
(`Subsingleton (CompatPreLieSelfCohomology mul₁ mul₂ 1)`) is equivalent to every compatible
pre-Lie `2`-cocycle being a `2`-coboundary. -/
theorem subsingleton_compatPreLieSelfCohomology_one_iff {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g} :
    Subsingleton (CompatPreLieSelfCohomology mul₁ mul₂ 1) ↔
      ∀ ω₁ ω₂ : g →ₗ[R] g →ₗ[R] g,
        IsCompatiblePreLieTwoCocycle mul₁ mul₂ ω₁ ω₂ →
          IsCompatiblePreLieTwoCoboundary mul₁ mul₂ ω₁ ω₂ := by
  unfold CompatPreLieSelfCohomology
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  refine ⟨fun h ω₁ ω₂ hcoc ↦ ?_, fun h ω hker ↦ ?_⟩
  · let ω := compatPreLieSelfCochainOneEquiv.symm (ω₁, ω₂)
    have hker : ω ∈ LinearMap.ker (compatPreLieSelfCoboundary mul₁ mul₂ 1) := by
      rw [mem_ker_compatPreLieSelfCoboundary_one_iff]
      simpa [ω] using hcoc
    have hr := h hker
    rw [mem_range_compatPreLieSelfCoboundary_zero_iff] at hr
    simpa [ω] using hr
  · rw [mem_range_compatPreLieSelfCoboundary_zero_iff]
    exact h _ _ ((mem_ker_compatPreLieSelfCoboundary_one_iff ω).mp hker)

/-- **Cohomological rigidity theorem (cohomology-module form, Section 3)**: if the second
cohomology `ℌ^2(g; g)` vanishes (`Subsingleton (CompatPreLieSelfCohomology mul₁ mul₂ 1)`), then
`(mul₁, mul₂)` is rigid. -/
theorem isRigid_of_subsingleton_compatPreLieSelfCohomology_one
    {mul₁ mul₂ : g →ₗ[R] g →ₗ[R] g}
    (h : Subsingleton (CompatPreLieSelfCohomology mul₁ mul₂ 1)) :
    IsRigid mul₁ mul₂ :=
  isRigid_of_trivial_second_cohomology (subsingleton_compatPreLieSelfCohomology_one_iff.mp h)

/-- Over an infinite field `𝕂`, the `2`-cochain associated to an infinitesimal deformation
`(ω₁, ω₂)` of `(mul₁, mul₂)` lies in `ker (δ^2)`. -/
theorem IsInfinitesimalDeformation.compatPreLieSelfCochain_mem_ker {𝕂 : Type*} [Field 𝕂]
    [Infinite 𝕂] [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ : g →ₗ[𝕂] g →ₗ[𝕂] g}
    (h : IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂) :
    (compatPreLieSelfCochainOneEquiv (R := 𝕂) (g := g)).symm (ω₁, ω₂) ∈
      LinearMap.ker (compatPreLieSelfCoboundary mul₁ mul₂ 1) := by
  rw [mem_ker_compatPreLieSelfCoboundary_one_iff]
  simpa using h.isCompatiblePreLieTwoCocycle

/-- Second cohomology class `[(ω₁, ω₂)] ∈ ℌ^2(g; g)` associated to an infinitesimal deformation
`(ω₁, ω₂)` over an infinite field `𝕂`. -/
def IsInfinitesimalDeformation.cohomologyClass {𝕂 : Type*} [Field 𝕂] [Infinite 𝕂]
    [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ : g →ₗ[𝕂] g →ₗ[𝕂] g}
    (h : IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂) :
    CompatPreLieSelfCohomology mul₁ mul₂ 1 :=
  (Submodule.Quotient.mk
    ⟨(compatPreLieSelfCochainOneEquiv (R := 𝕂) (g := g)).symm (ω₁, ω₂),
      h.compatPreLieSelfCochain_mem_ker⟩ :
    (LinearMap.ker (compatPreLieSelfCoboundary mul₁ mul₂ 1)) ⧸
      ((LinearMap.range (compatPreLieSelfCoboundary mul₁ mul₂ 0)).comap
        (LinearMap.ker (compatPreLieSelfCoboundary mul₁ mul₂ 1)).subtype))

/-- **Cohomology-class invariance of equivalent infinitesimal deformations** (`main.tex`
Section 3.2): equivalent infinitesimal deformations `(ω₁, ω₂)` and `(ω₁', ω₂')` over an
infinite field `𝕂` represent the same cohomology class in `ℌ^2(g; g)`. -/
theorem IsEquivInfinitesimalDeformation.cohomologyClass_eq {𝕂 : Type*} [Field 𝕂] [Infinite 𝕂]
    [Module 𝕂 g] {mul₁ mul₂ ω₁ ω₂ ω₁' ω₂' : g →ₗ[𝕂] g →ₗ[𝕂] g}
    (h₁ : IsInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂)
    (h₂ : IsInfinitesimalDeformation mul₁ mul₂ ω₁' ω₂')
    (heq : IsEquivInfinitesimalDeformation mul₁ mul₂ ω₁ ω₂ ω₁' ω₂') :
    h₁.cohomologyClass = h₂.cohomologyClass := by
  unfold IsInfinitesimalDeformation.cohomologyClass CompatPreLieSelfCohomology
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  change (compatPreLieSelfCochainOneEquiv (R := 𝕂) (g := g)).symm (ω₁, ω₂) -
      (compatPreLieSelfCochainOneEquiv (R := 𝕂) (g := g)).symm (ω₁', ω₂') ∈
    LinearMap.range (compatPreLieSelfCoboundary mul₁ mul₂ 0)
  rw [← neg_mem_iff, neg_sub, ← map_sub, mem_range_compatPreLieSelfCoboundary_zero_iff]
  simpa using heq.isCompatiblePreLieTwoCoboundary_sub

end Cohomology

end Papers.arxiv_2302_07178
