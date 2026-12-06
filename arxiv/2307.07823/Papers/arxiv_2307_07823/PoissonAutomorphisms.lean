module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhyt Aitzhanova, Leonid Makar-Limanov,
   Ualbai Umirbaev, "Automorphisms of Veronese subalgebras of polynomial algebras and free
   Poisson algebras", arXiv:2307.07823, https://arxiv.org/abs/2307.07823, DOI:
   https://doi.org/10.1142/s0219498825500951. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Poisson.Free
public import Papers.arxiv_2307_07823.PoissonDerivations
public import Papers.arxiv_2307_07823.WeightedVeroneseLift

import Mathlib.Algebra.MvPolynomial.Division

/-!
# Automorphism Groups and Scalar Kernel of Free Poisson Veronese Subalgebras

This module formalizes the automorphism groups, scalar `d`-th-root-of-unity kernel, and power
bracket identities for Section 4 of Bakhyt Aitzhanova, Leonid Makar-Limanov, and Ualbai Umirbaev,
*Automorphisms of Veronese subalgebras of polynomial algebras and free Poisson algebras*
(`arXiv:2307.07823v1`):

1. **Poisson algebra automorphisms and `d`-graded Poisson automorphisms (`\mathrm{Aut}\,P_0`,
   `\mathrm{Aut}_d P`)**:
   `IsPoissonAlgEquiv`, `IsVeronesePoissonAlgEquiv`, `poissonVeroneseAutSubgroup`,
   `IsModGradedPoissonAlgEquiv`, `modGradedPoissonAlgEquivSubgroup`, and the restriction
   homomorphism `poissonVeroneseRestrictHom`.
2. **Scalar `d`-th-root-of-unity subgroup `E = {λ id : λ^d = 1}`**:
   `poissonScalarAlgEquiv`, `poissonScalarAutHom`, `poissonScalarAutHom_injective`, and
   `ker_poissonVeroneseRestrictHom_eq_range`.
3. **Power bracket formulas**:
   `bracket_one_left`, `bracket_one_right`, `bracket_pow_left`, `bracket_pow_right`, and
   `bracket_pow_pow`.

## Source correspondence

Cites `main.tex` (`arXiv:2307.07823v1`):

- Section 4 (Corollary 1, `main.tex:560`, kernel setup): `poissonVeroneseAutSubgroup`,
  `modGradedPoissonAlgEquivSubgroup`, `poissonVeroneseRestrictHom`, `poissonScalarAutHom`,
  `ker_poissonVeroneseRestrictHom_eq_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07823

open scoped DirectSum

/-! ### 1. Poisson algebra automorphisms and `d`-graded Poisson automorphisms -/

/-- A `K`-algebra automorphism `β` of `FreePoissonAlgebra K σ` is a Poisson automorphism if it
preserves the canonical Lie-Poisson bracket `FreePoissonAlgebra.bracket K σ`. -/
@[expose]
def IsPoissonAlgEquiv (K σ : Type*) [Field K]
    (β : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ) : Prop :=
  LinearMap.IsPoissonAlgHom (FreePoissonAlgebra.bracket K σ) (FreePoissonAlgebra.bracket K σ)
    (β : FreePoissonAlgebra K σ →ₐ[K] FreePoissonAlgebra K σ)

/-- Characterization of `IsPoissonAlgEquiv` in terms of the bracket on all pairs of elements. -/
@[simp]
theorem isPoissonAlgEquiv_iff (K σ : Type*) [Field K]
    (β : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ) :
    IsPoissonAlgEquiv K σ β ↔
      ∀ a b : FreePoissonAlgebra K σ,
        β (FreePoissonAlgebra.bracket K σ a b) =
          FreePoissonAlgebra.bracket K σ (β a) (β b) :=
  LinearMap.isPoissonAlgHom_iff _ _ _

/-- A `K`-algebra automorphism `α` of the `d`-th Veronese subalgebra of `FreePoissonAlgebra K σ`
is a Poisson automorphism if it preserves `FreePoissonAlgebra.veroneseBracket K σ d`. -/
@[expose]
def IsVeronesePoissonAlgEquiv (K σ : Type*) [Field K] (d : ℕ)
    (α : GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d ≃ₐ[K]
      GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d) : Prop :=
  LinearMap.IsPoissonAlgHom (FreePoissonAlgebra.veroneseBracket K σ d)
    (FreePoissonAlgebra.veroneseBracket K σ d)
    (α : GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d →ₐ[K]
      GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d)

/-- Characterization of `IsVeronesePoissonAlgEquiv` in terms of `veroneseBracket`. -/
@[simp]
theorem isVeronesePoissonAlgEquiv_iff (K σ : Type*) [Field K] (d : ℕ)
    (α : GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d ≃ₐ[K]
      GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d) :
    IsVeronesePoissonAlgEquiv K σ d α ↔
      ∀ a b : GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d,
        α (FreePoissonAlgebra.veroneseBracket K σ d a b) =
          FreePoissonAlgebra.veroneseBracket K σ d (α a) (α b) :=
  LinearMap.isPoissonAlgHom_iff _ _ _

/-- The group `\mathrm{Aut}\,P_0` of Poisson `K`-algebra automorphisms of the `d`-th Veronese
subalgebra `P_0` of `FreePoissonAlgebra K σ`. -/
@[expose]
def poissonVeroneseAutSubgroup (K σ : Type*) [Field K] (d : ℕ) :
    Subgroup
      (GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d ≃ₐ[K]
        GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d) where
  carrier := {α | IsVeronesePoissonAlgEquiv K σ d α}
  one_mem' := by
    change IsVeronesePoissonAlgEquiv K σ d 1
    rw [isVeronesePoissonAlgEquiv_iff]
    intro a b; rfl
  mul_mem' {α₁ α₂} h₁ h₂ := by
    change IsVeronesePoissonAlgEquiv K σ d _ at h₁ h₂ ⊢
    rw [isVeronesePoissonAlgEquiv_iff] at h₁ h₂ ⊢
    intro a b
    change α₁ (α₂ (FreePoissonAlgebra.veroneseBracket K σ d a b)) =
      FreePoissonAlgebra.veroneseBracket K σ d (α₁ (α₂ a)) (α₁ (α₂ b))
    rw [h₂, h₁]
  inv_mem' {α} h := by
    change IsVeronesePoissonAlgEquiv K σ d _ at h ⊢
    rw [isVeronesePoissonAlgEquiv_iff] at h ⊢
    intro a b
    apply α.injective
    change α (α.symm (FreePoissonAlgebra.veroneseBracket K σ d a b)) =
      α (FreePoissonAlgebra.veroneseBracket K σ d (α.symm a) (α.symm b))
    rw [AlgEquiv.apply_symm_apply, h, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- A `K`-algebra automorphism `β` of `FreePoissonAlgebra K σ` is a `d`-graded Poisson
automorphism if it preserves `FreePoissonAlgebra.bracket K σ` and maps every canonical generator
`FreePoissonAlgebra.of K i` into `FreePoissonAlgebra.modSubmodule K σ d 1`. -/
@[expose]
def IsModGradedPoissonAlgEquiv (K σ : Type*) [Field K] (d : ℕ)
    (β : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ) : Prop :=
  IsPoissonAlgEquiv K σ β ∧
    ∀ i : σ, β (FreePoissonAlgebra.of K i) ∈ FreePoissonAlgebra.modSubmodule K σ d 1

private lemma isModGradedPoissonAlgEquiv_apply_ι_word {K σ : Type*} [Field K] {d : ℕ}
    {β : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ}
    (hβ : IsModGradedPoissonAlgEquiv K σ d β) (w : FreeMagma σ) :
    β (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (TauCeti.FreeLieAlgebra.word K w)) ∈
      FreePoissonAlgebra.modSubmodule K σ d (w.length : ZMod d) := by
  induction w with
  | ih1 i =>
    rw [TauCeti.FreeLieAlgebra.word_of, ← FreePoissonAlgebra.of_def, FreeMagma.length,
      Nat.cast_one]
    exact hβ.2 i
  | ih2 u v ihu ihv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, ← SymmetricAlgebra.liePoissonBracket_ι_ι]
    change β (FreePoissonAlgebra.bracket K σ _ _) ∈ _
    rw [(isPoissonAlgEquiv_iff K σ β).mp hβ.1]
    have hlen : ((u * v).length : ZMod d) = (u.length : ZMod d) + (v.length : ZMod d) := by
      simp [FreeMagma.length]
    rw [hlen]
    exact FreePoissonAlgebra.bracket_mem_modSubmodule ihu ihv

/-- Every `d`-graded Poisson automorphism preserves every mod-`d` homogeneous piece
`FreePoissonAlgebra.modSubmodule K σ d r`. -/
theorem IsModGradedPoissonAlgEquiv.apply_mem_modSubmodule {K σ : Type*} [Field K] {d : ℕ}
    {β : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ}
    (hβ : IsModGradedPoissonAlgEquiv K σ d β) {r : ZMod d}
    {a : FreePoissonAlgebra K σ} (ha : a ∈ FreePoissonAlgebra.modSubmodule K σ d r) :
    β a ∈ FreePoissonAlgebra.modSubmodule K σ d r := by
  refine TauCeti.coarsenGrading_induction ha
    (fun n hn x hx ↦ ?_) (by rw [map_zero]; exact zero_mem _) fun x y hx hy ↦ by
      rw [map_add]; exact Submodule.add_mem _ hx hy
  have hn' : (n : ZMod d) = r := by simpa only [Nat.coe_castAddMonoidHom] using hn
  rw [FreePoissonAlgebra.homogeneousSubmodule_def] at hx
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l, hl, rfl⟩ := hp
    have hprod : ∀ l : List (FreeMagma σ),
        β (l.map fun w ↦ SymmetricAlgebra.ι K (FreeLieAlgebra K σ)
            (TauCeti.FreeLieAlgebra.word K w)).prod ∈
          FreePoissonAlgebra.modSubmodule K σ d ((l.map FreeMagma.length).sum : ZMod d) := by
      intro l
      induction l with
      | nil =>
        simp only [List.map_nil, List.prod_nil, map_one, List.sum_nil, Nat.cast_zero]
        exact SetLike.algebraMap_mem_graded (FreePoissonAlgebra.modSubmodule K σ d) (1 : K)
      | cons w ws ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons, Nat.cast_add]
        exact FreePoissonAlgebra.mul_mem_modSubmodule
          (isModGradedPoissonAlgEquiv_apply_ι_word hβ w) ih
    rw [← hn', ← hl]
    exact hprod l
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Every `d`-graded Poisson automorphism preserves the `d`-th Veronese subalgebra of
`FreePoissonAlgebra K σ`. -/
theorem IsModGradedPoissonAlgEquiv.apply_mem_veroneseSubalgebra {K σ : Type*} [Field K] {d : ℕ}
    {β : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ}
    (hβ : IsModGradedPoissonAlgEquiv K σ d β) {a : FreePoissonAlgebra K σ}
    (ha : a ∈ GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d) :
    β a ∈ GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d := by
  rw [FreePoissonAlgebra.mem_veroneseSubalgebra_iff_mem_modSubmodule_zero] at ha ⊢
  exact hβ.apply_mem_modSubmodule ha

/-- The inverse of a `d`-graded Poisson automorphism is again a `d`-graded Poisson automorphism. -/
theorem IsModGradedPoissonAlgEquiv.symm {K σ : Type*} [Field K] {d : ℕ}
    {β : FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ}
    (hβ : IsModGradedPoissonAlgEquiv K σ d β) :
    IsModGradedPoissonAlgEquiv K σ d β.symm := by
  classical
  refine ⟨?_, fun i ↦ ?_⟩
  · have hβ_p := (isPoissonAlgEquiv_iff K σ β).mp hβ.1
    rw [isPoissonAlgEquiv_iff]
    intro a b
    apply β.injective
    rw [AlgEquiv.apply_symm_apply, hβ_p, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  · by_cases hd0 : d = 0
    · subst hd0
      let x := β.symm (FreePoissonAlgebra.of K i)
      have hdecomp := (DirectSum.sum_support_decompose
        (FreePoissonAlgebra.modSubmodule K σ 0) x).symm
      have hβx : FreePoissonAlgebra.of K i =
          ∑ r ∈ (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x).support,
            β (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x r :
              FreePoissonAlgebra K σ) := by
        conv_lhs => rw [← β.apply_symm_apply (FreePoissonAlgebra.of K i)]
        change β x = _
        conv_lhs => rw [hdecomp]
        exact map_sum β _ _
      have hcomp_eq : ∀ r : ZMod 0,
          (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x r :
            FreePoissonAlgebra K σ) = 0 ∨ r = 1 := by
        intro r
        by_cases hr1 : r = 1
        · exact Or.inr hr1
        · left
          apply β.injective
          rw [map_zero]
          have h1 : (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0)
              (FreePoissonAlgebra.of K i) r : FreePoissonAlgebra K σ) = 0 :=
            DirectSum.decompose_of_mem_ne (FreePoissonAlgebra.modSubmodule K σ 0)
              (FreePoissonAlgebra.of_mem_modSubmodule_one i) (Ne.symm hr1)
          have h2 : (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0)
              (FreePoissonAlgebra.of K i) r : FreePoissonAlgebra K σ) =
              β (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x r :
                FreePoissonAlgebra K σ) := by
            let decompL :=
              (DirectSum.decomposeLinearEquiv (FreePoissonAlgebra.modSubmodule K σ 0)).toLinearMap
            have hsum_d : decompL (FreePoissonAlgebra.of K i) =
                ∑ s ∈ (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x).support,
                  decompL (β (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x s :
                    FreePoissonAlgebra K σ)) := by
              conv_lhs => rw [hβx]
              exact map_sum decompL _ _
            have hval_r : (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0)
                (FreePoissonAlgebra.of K i) r : FreePoissonAlgebra K σ) =
                ∑ s ∈ (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x).support,
                  (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0)
                    (β (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x s :
                      FreePoissonAlgebra K σ)) r : FreePoissonAlgebra K σ) := by
              change (decompL (FreePoissonAlgebra.of K i) r : FreePoissonAlgebra K σ) = _
              rw [hsum_d, DirectSum.sum_apply, Submodule.coe_sum]; rfl
            rw [hval_r]
            by_cases hr_supp :
                r ∈ (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x).support
            · rw [Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (fun h ↦ absurd hr_supp h)]
              · exact DirectSum.decompose_of_mem_same (FreePoissonAlgebra.modSubmodule K σ 0)
                  (hβ.apply_mem_modSubmodule
                    (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x r).2)
              · exact DirectSum.decompose_of_mem_ne (FreePoissonAlgebra.modSubmodule K σ 0)
                  (hβ.apply_mem_modSubmodule
                    (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x s).2) hsr
            · rw [Finset.sum_eq_zero (fun s hs ↦ ?_)]
              · have hzero_r := DFinsupp.notMem_support_iff.mp hr_supp
                simp [hzero_r]
              · have hsr : s ≠ r := fun h ↦ hr_supp (h ▸ hs)
                exact DirectSum.decompose_of_mem_ne (FreePoissonAlgebra.modSubmodule K σ 0)
                  (hβ.apply_mem_modSubmodule
                    (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x s).2) hsr
          exact h2.symm.trans h1
      change x ∈ _
      rw [hdecomp]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      rcases hcomp_eq r with h0 | rfl
      · rw [h0]; exact zero_mem _
      · exact (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ 0) x 1).2
    · have : NeZero d := ⟨hd0⟩
      let x := β.symm (FreePoissonAlgebra.of K i)
      have hdecomp := (DirectSum.sum_support_decompose
        (FreePoissonAlgebra.modSubmodule K σ d) x).symm
      have hβx : FreePoissonAlgebra.of K i =
          ∑ r ∈ (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x).support,
            β (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x r :
              FreePoissonAlgebra K σ) := by
        conv_lhs => rw [← β.apply_symm_apply (FreePoissonAlgebra.of K i)]
        change β x = _
        conv_lhs => rw [hdecomp]
        exact map_sum β _ _
      have hcomp_eq : ∀ r : ZMod d,
          (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x r :
            FreePoissonAlgebra K σ) = 0 ∨ r = 1 := by
        intro r
        by_cases hr1 : r = 1
        · exact Or.inr hr1
        · left
          apply β.injective
          rw [map_zero]
          have h1 : (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d)
              (FreePoissonAlgebra.of K i) r : FreePoissonAlgebra K σ) = 0 :=
            DirectSum.decompose_of_mem_ne (FreePoissonAlgebra.modSubmodule K σ d)
              (FreePoissonAlgebra.of_mem_modSubmodule_one i) (Ne.symm hr1)
          have h2 : (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d)
              (FreePoissonAlgebra.of K i) r : FreePoissonAlgebra K σ) =
              β (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x r :
                FreePoissonAlgebra K σ) := by
            let decompL :=
              (DirectSum.decomposeLinearEquiv (FreePoissonAlgebra.modSubmodule K σ d)).toLinearMap
            have hsum_d : decompL (FreePoissonAlgebra.of K i) =
                ∑ s ∈ (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x).support,
                  decompL (β (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x s :
                    FreePoissonAlgebra K σ)) := by
              conv_lhs => rw [hβx]
              exact map_sum decompL _ _
            have hval_r : (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d)
                (FreePoissonAlgebra.of K i) r : FreePoissonAlgebra K σ) =
                ∑ s ∈ (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x).support,
                  (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d)
                    (β (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x s :
                      FreePoissonAlgebra K σ)) r : FreePoissonAlgebra K σ) := by
              change (decompL (FreePoissonAlgebra.of K i) r : FreePoissonAlgebra K σ) = _
              rw [hsum_d, DirectSum.sum_apply, Submodule.coe_sum]; rfl
            rw [hval_r]
            by_cases hr_supp :
                r ∈ (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x).support
            · rw [Finset.sum_eq_single r (fun s _ hsr ↦ ?_) (fun h ↦ absurd hr_supp h)]
              · exact DirectSum.decompose_of_mem_same (FreePoissonAlgebra.modSubmodule K σ d)
                  (hβ.apply_mem_modSubmodule
                    (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x r).2)
              · exact DirectSum.decompose_of_mem_ne (FreePoissonAlgebra.modSubmodule K σ d)
                  (hβ.apply_mem_modSubmodule
                    (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x s).2) hsr
            · rw [Finset.sum_eq_zero (fun s hs ↦ ?_)]
              · have hzero_r := DFinsupp.notMem_support_iff.mp hr_supp
                simp [hzero_r]
              · have hsr : s ≠ r := fun h ↦ hr_supp (h ▸ hs)
                exact DirectSum.decompose_of_mem_ne (FreePoissonAlgebra.modSubmodule K σ d)
                  (hβ.apply_mem_modSubmodule
                    (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x s).2) hsr
          exact h2.symm.trans h1
      change x ∈ _
      rw [hdecomp]
      refine Submodule.sum_mem _ fun r _ ↦ ?_
      rcases hcomp_eq r with h0 | rfl
      · rw [h0]; exact zero_mem _
      · exact (DirectSum.decompose (FreePoissonAlgebra.modSubmodule K σ d) x 1).2

/-- The group `\mathrm{Aut}_d P` of `d`-graded Poisson `K`-algebra automorphisms of
`FreePoissonAlgebra K σ`. -/
@[expose]
def modGradedPoissonAlgEquivSubgroup (K σ : Type*) [Field K] (d : ℕ) :
    Subgroup (FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ) where
  carrier := {β | IsModGradedPoissonAlgEquiv K σ d β}
  one_mem' := ⟨by rw [isPoissonAlgEquiv_iff]; intro a b; rfl,
    fun i ↦ FreePoissonAlgebra.of_mem_modSubmodule_one i⟩
  mul_mem' {β₁ β₂} h₁ h₂ := by
    have h₁_p := (isPoissonAlgEquiv_iff K σ β₁).mp h₁.1
    have h₂_p := (isPoissonAlgEquiv_iff K σ β₂).mp h₂.1
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [isPoissonAlgEquiv_iff]
      intro a b
      change β₁ (β₂ (FreePoissonAlgebra.bracket K σ a b)) =
        FreePoissonAlgebra.bracket K σ (β₁ (β₂ a)) (β₁ (β₂ b))
      rw [h₂_p, h₁_p]
    · exact h₁.apply_mem_modSubmodule (h₂.2 i)
  inv_mem' h := h.symm

/-- The restriction group homomorphism `\psi : \mathrm{Aut}_d P \to \mathrm{Aut}\,P_0` mapping
each `d`-graded Poisson automorphism of `FreePoissonAlgebra K σ` to its restriction on the `d`-th
Veronese subalgebra. -/
@[expose]
noncomputable def poissonVeroneseRestrictHom (K σ : Type*) [Field K] (d : ℕ) :
    modGradedPoissonAlgEquivSubgroup K σ d →* poissonVeroneseAutSubgroup K σ d where
  toFun β :=
    ⟨algEquivRestrictSubalgebra β.1
        (GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d)
        (fun _ ha ↦ (β.2 : IsModGradedPoissonAlgEquiv K σ d β.1).apply_mem_veroneseSubalgebra ha)
        (fun _ ha ↦
          (β.2 : IsModGradedPoissonAlgEquiv K σ d β.1).symm.apply_mem_veroneseSubalgebra ha),
      by
        change IsVeronesePoissonAlgEquiv K σ d _
        rw [isVeronesePoissonAlgEquiv_iff]
        intro a b
        apply Subtype.ext
        simp only [coe_algEquivRestrictSubalgebra_apply,
          FreePoissonAlgebra.coe_veroneseBracket_apply]
        exact (isPoissonAlgEquiv_iff K σ β.1).mp
          (β.2 : IsModGradedPoissonAlgEquiv K σ d β.1).1 a.1 b.1⟩
  map_one' := by
    apply Subtype.ext; apply AlgEquiv.ext; intro a; rfl
  map_mul' β₁ β₂ := by
    apply Subtype.ext; apply AlgEquiv.ext; intro a; rfl

/-- Evaluating the restriction of a `d`-graded Poisson automorphism `β` to the `d`-th Veronese
subalgebra agrees with applying `β.1` on the ambient free Poisson algebra. -/
@[simp]
theorem coe_poissonVeroneseRestrictHom_apply (K σ : Type*) [Field K] (d : ℕ)
    (β : modGradedPoissonAlgEquivSubgroup K σ d)
    (a : GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d) :
    (((poissonVeroneseRestrictHom K σ d β).1 a :
      GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d) :
        FreePoissonAlgebra K σ) = β.1 a.1 := by
  rfl

/-! ### 2. Scalar `d`-th-root-of-unity subgroup `E = {λ id : λ^d = 1}` -/

/-- The scalar `d`-graded Poisson automorphism `\lambda\,\mathrm{id}` of `FreePoissonAlgebra K σ`
associated to a `d`-th root of unity `u : rootUnitSubgroup K d`, sending `of K i ↦ u • of K i`. -/
noncomputable def poissonScalarAlgEquiv (K σ : Type*) [Field K] (d : ℕ)
    (u : rootUnitSubgroup K d) :
    FreePoissonAlgebra K σ ≃ₐ[K] FreePoissonAlgebra K σ :=
  let f : FreePoissonAlgebra K σ →ₐ[K] FreePoissonAlgebra K σ :=
    FreePoissonAlgebra.lift (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
      (fun i : σ ↦ u.1.1 • FreePoissonAlgebra.of K i)
  let g : FreePoissonAlgebra K σ →ₐ[K] FreePoissonAlgebra K σ :=
    FreePoissonAlgebra.lift (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
      (fun i : σ ↦ u.1.1⁻¹ • FreePoissonAlgebra.of K i)
  have hfg : f.comp g = AlgHom.id K (FreePoissonAlgebra K σ) :=
    FreePoissonAlgebra.poissonAlgHom_ext (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
      ((FreePoissonAlgebra.isPoissonAlgHom_lift _ _).comp
        (FreePoissonAlgebra.isPoissonAlgHom_lift _ _))
      (LinearMap.isPoissonAlgHom_id _) fun i ↦ by
        simp only [f, g, AlgHom.coe_comp, Function.comp_apply, FreePoissonAlgebra.lift_of,
          map_smul, smul_smul, inv_mul_cancel₀ (Units.ne_zero u.1), one_smul,
          AlgHom.coe_id, id_eq]
  have hgf : g.comp f = AlgHom.id K (FreePoissonAlgebra K σ) :=
    FreePoissonAlgebra.poissonAlgHom_ext (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
      ((FreePoissonAlgebra.isPoissonAlgHom_lift _ _).comp
        (FreePoissonAlgebra.isPoissonAlgHom_lift _ _))
      (LinearMap.isPoissonAlgHom_id _) fun i ↦ by
        simp only [f, g, AlgHom.coe_comp, Function.comp_apply, FreePoissonAlgebra.lift_of,
          map_smul, smul_smul, mul_inv_cancel₀ (Units.ne_zero u.1), one_smul,
          AlgHom.coe_id, id_eq]
  AlgEquiv.ofAlgHom f g hfg hgf

/-- `poissonScalarAlgEquiv K σ d u` sends every generator `of K i` to `u • of K i`. -/
@[simp]
theorem poissonScalarAlgEquiv_of (K σ : Type*) [Field K] (d : ℕ)
    (u : rootUnitSubgroup K d) (i : σ) :
    poissonScalarAlgEquiv K σ d u (FreePoissonAlgebra.of K i) =
      u.1.1 • FreePoissonAlgebra.of K i := by
  rw [poissonScalarAlgEquiv, AlgEquiv.ofAlgHom_apply, FreePoissonAlgebra.lift_of]

/-- `poissonScalarAlgEquiv K σ d u` is a `d`-graded Poisson automorphism of
`FreePoissonAlgebra K σ`. -/
theorem poissonScalarAlgEquiv_isModGraded (K σ : Type*) [Field K] (d : ℕ)
    (u : rootUnitSubgroup K d) :
    IsModGradedPoissonAlgEquiv K σ d (poissonScalarAlgEquiv K σ d u) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · have hcoe : (poissonScalarAlgEquiv K σ d u : FreePoissonAlgebra K σ →ₐ[K]
        FreePoissonAlgebra K σ) =
        FreePoissonAlgebra.lift (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
          (fun i : σ ↦ u.1.1 • FreePoissonAlgebra.of K i) :=
      AlgHom.ext fun x ↦ by
        rw [AlgEquiv.coe_toAlgHom, poissonScalarAlgEquiv, AlgEquiv.ofAlgHom_apply]
    unfold IsPoissonAlgEquiv
    rw [hcoe]
    exact FreePoissonAlgebra.isPoissonAlgHom_lift
      (FreePoissonAlgebra.isPoissonBracket_bracket K σ) _
  · rw [poissonScalarAlgEquiv_of]
    exact Submodule.smul_mem _ _ (FreePoissonAlgebra.of_mem_modSubmodule_one i)

/-- Group homomorphism embedding the `d`-th roots of unity `rootUnitSubgroup K d` into
`modGradedPoissonAlgEquivSubgroup K σ d` as `E = {λ id : λ^d = 1}`. -/
@[expose]
noncomputable def poissonScalarAutHom (K σ : Type*) [Field K] (d : ℕ) :
    rootUnitSubgroup K d →* modGradedPoissonAlgEquivSubgroup K σ d where
  toFun u := ⟨poissonScalarAlgEquiv K σ d u, poissonScalarAlgEquiv_isModGraded K σ d u⟩
  map_one' := by
    apply Subtype.ext; apply AlgEquiv.ext
    refine AlgHom.congr_fun (FreePoissonAlgebra.poissonAlgHom_ext
      (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
      (poissonScalarAlgEquiv_isModGraded K σ d 1).1
      (LinearMap.isPoissonAlgHom_id _) fun i ↦ ?_)
    simp only [AlgEquiv.coe_toAlgHom, poissonScalarAlgEquiv_of, Units.val_one,
      OneMemClass.coe_one, one_smul, AlgHom.coe_id, id_eq]
  map_mul' u₁ u₂ := by
    apply Subtype.ext; apply AlgEquiv.ext
    refine AlgHom.congr_fun (FreePoissonAlgebra.poissonAlgHom_ext
      (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
      (poissonScalarAlgEquiv_isModGraded K σ d (u₁ * u₂)).1
      ((poissonScalarAlgEquiv_isModGraded K σ d u₁).1.comp
        (poissonScalarAlgEquiv_isModGraded K σ d u₂).1) fun i ↦ ?_)
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      poissonScalarAlgEquiv_of, map_smul, Subgroup.coe_mul, Units.val_mul, smul_smul, mul_comm]

/-- When `Nonempty σ`, `poissonScalarAutHom K σ d` is injective. -/
theorem poissonScalarAutHom_injective (K σ : Type*) [Field K] [Nonempty σ] (d : ℕ) :
    Function.Injective (poissonScalarAutHom K σ d) := by
  intro u₁ u₂ h
  obtain ⟨i₀⟩ := ‹Nonempty σ›
  have h1 := congrArg (fun β : modGradedPoissonAlgEquivSubgroup K σ d ↦
    FreePoissonAlgebra.equivMvPolynomial K σ (β.1 (FreePoissonAlgebra.of K i₀))) h
  dsimp only [poissonScalarAutHom, MonoidHom.coe_mk, OneHom.coe_mk] at h1
  rw [poissonScalarAlgEquiv_of, poissonScalarAlgEquiv_of, map_smul, map_smul,
    FreePoissonAlgebra.equivMvPolynomial_of] at h1
  have hc : u₁.1.1 = u₂.1.1 := by
    have hcoeff := congrArg
      (fun p : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K ↦
        p.coeff (Finsupp.single (Sum.inl i₀) 1)) h1
    simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_X] using hcoeff
  exact Subtype.ext (Units.ext hc)

/-- When `1 ≤ d` and `Nonempty σ`, the kernel of `poissonVeroneseRestrictHom K σ d` equals the
scalar `d`-th-root-of-unity subgroup `(poissonScalarAutHom K σ d).range`. -/
theorem ker_poissonVeroneseRestrictHom_eq_range (K σ : Type*) [Field K] [Nonempty σ]
    {d : ℕ} (hd : 1 ≤ d) :
    (poissonVeroneseRestrictHom K σ d).ker = (poissonScalarAutHom K σ d).range := by
  ext β
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hker
    have hfix : ∀ a : GradedAlgebra.veroneseSubalgebra
        (FreePoissonAlgebra.homogeneousSubmodule K σ) d, β.1 a.1 = a.1 := fun a ↦
      congrArg (fun α : poissonVeroneseAutSubgroup K σ d ↦ (α.1 a).1) hker
    obtain ⟨i₀⟩ := ‹Nonempty σ›
    let φ := FreePoissonAlgebra.equivMvPolynomial K σ
    have hxi₀_d_mem : (FreePoissonAlgebra.of K i₀) ^ d ∈
        GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d :=
      GradedAlgebra.mem_veroneseSubalgebra_of_mem (dvd_mul_right d 1) <| by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded d
          (FreePoissonAlgebra.of_mem_homogeneousSubmodule_one (R := K) i₀)
    have hpow_eq : φ (β.1 (FreePoissonAlgebra.of K i₀)) ^ d =
        MvPolynomial.X (Sum.inl i₀) ^ d := by
      calc φ (β.1 (FreePoissonAlgebra.of K i₀)) ^ d
          = φ (β.1 (FreePoissonAlgebra.of K i₀ ^ d)) := by rw [← map_pow, ← map_pow]
        _ = φ (FreePoissonAlgebra.of K i₀ ^ d) := congrArg φ (hfix ⟨_, hxi₀_d_mem⟩)
        _ = MvPolynomial.X (Sum.inl i₀) ^ d := by
          rw [map_pow, FreePoissonAlgebra.equivMvPolynomial_of]
    have hdvd1 : φ (β.1 (FreePoissonAlgebra.of K i₀)) ∣ MvPolynomial.X (Sum.inl i₀) :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by omega : d ≠ 0)).mp
        ⟨1, by rw [hpow_eq, mul_one]⟩
    have hdvd2 : MvPolynomial.X (Sum.inl i₀) ∣ φ (β.1 (FreePoissonAlgebra.of K i₀)) :=
      (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by omega : d ≠ 0)).mp
        ⟨1, by rw [hpow_eq, mul_one]⟩
    obtain ⟨u_unit, hu_eq⟩ := dvd_dvd_iff_associated.mp ⟨hdvd1, hdvd2⟩
    have hu_supp0 : ∀ m ∈ u_unit.val.support, m = 0 := by
      classical
      let vars := u_unit.val.support.biUnion Finsupp.support
      let e : vars ≃ Fin vars.card := vars.equivFin
      let B : ℕ := (u_unit.val.support.sup fun n ↦ n.sum fun _ c ↦ c) + 1
      have hB_pos : 1 ≤ B := Nat.succ_le_succ (Nat.zero_le _)
      have hbase_inj : ∀ (N : ℕ) (f g : Fin N → ℕ),
          (∀ i, f i < B) → (∀ i, g i < B) →
          (∑ i : Fin N, f i * B ^ i.val) = (∑ i : Fin N, g i * B ^ i.val) → f = g := by
        intro N
        induction N with
        | zero => intro f g _ _ _; ext i; exact Fin.elim0 i
        | succ n ih =>
          intro f g hf hg hsum
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
          simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', ← mul_assoc,
            mul_comm (f _) B, mul_comm (g _) B] at hsum
          simp only [mul_assoc, ← Finset.mul_sum] at hsum
          have h0_mod := congrArg (· % B) hsum
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at h0_mod
          have htail_mul : B * ∑ i : Fin n, f i.succ * B ^ i.val =
              B * ∑ i : Fin n, g i.succ * B ^ i.val := by
            have hsub := hsum
            rw [h0_mod] at hsub
            exact add_left_cancel hsub
          have htail := ih (fun i ↦ f i.succ) (fun i ↦ g i.succ)
            (fun i ↦ hf i.succ) (fun i ↦ hg i.succ)
            (mul_left_cancel₀ (by omega : B ≠ 0) htail_mul)
          ext i
          refine Fin.cases h0_mod (fun j ↦ congrFun htail j) i
      let degCode : (FreeLieAlgebra.HomogeneousBasisIndex K σ →₀ ℕ) → ℕ :=
        fun m ↦ ∑ i : Fin vars.card, m (e.symm i).1 * B ^ i.val
      let ev : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K →+* Polynomial K :=
        MvPolynomial.eval₂Hom (algebraMap K (Polynomial K))
          (fun k ↦ if hk : k ∈ vars then Polynomial.X ^ (B ^ (e ⟨k, hk⟩).val) else 1)
      have hev_mul : ev u_unit.val * ev u_unit.inv = 1 := by
        rw [← map_mul, u_unit.val_inv, map_one]
      have hdeg_sum := Polynomial.natDegree_mul
        (left_ne_zero_of_mul_eq_one hev_mul) (right_ne_zero_of_mul_eq_one hev_mul)
      rw [hev_mul, Polynomial.natDegree_one] at hdeg_sum
      have hdeg0 : (ev u_unit.val).natDegree = 0 := by omega
      have hX_prod : ∀ (s : Finset (Fin vars.card)) (g : Fin vars.card → ℕ),
          (∏ i ∈ s, (Polynomial.X : Polynomial K) ^ g i) = Polynomial.X ^ (∑ i ∈ s, g i) := by
        intro s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]
      have hev_mon : ∀ m ∈ u_unit.val.support,
          (∏ k ∈ m.support,
            (if hk : k ∈ vars then (Polynomial.X : Polynomial K) ^ (B ^ (e ⟨k, hk⟩).val) else 1) ^
              m k) =
          Polynomial.X ^ degCode m := by
        intro m hm
        have hm_sub : m.support ⊆ vars := fun k hk ↦
          Finset.mem_biUnion.mpr ⟨m, hm, hk⟩
        have hprod1 : (∏ k ∈ vars,
            (if hk : k ∈ vars then (Polynomial.X : Polynomial K) ^ (B ^ (e ⟨k, hk⟩).val) else 1) ^
              m k) =
            ∏ i : Fin vars.card, (Polynomial.X : Polynomial K) ^ (m (e.symm i).1 * B ^ i.val) := by
          refine Finset.prod_bij (fun k hk ↦ e ⟨k, hk⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun k₁ hk₁ k₂ hk₂ h ↦ Subtype.ext_iff.mp (e.injective h))
            (fun i _ ↦ ⟨(e.symm i).1, (e.symm i).2, by simp⟩)
            (fun k hk ↦ ?_)
          split_ifs
          rw [← pow_mul, mul_comm]
          have hsymm : (e.symm (e ⟨k, hk⟩)).1 = k := by simp
          rw [hsymm]
        rw [Finset.prod_subset hm_sub (fun k _ hkn ↦ by
          rw [Finsupp.notMem_support_iff.mp hkn, pow_zero]), hprod1, hX_prod]
      have hm_lt_B : ∀ m ∈ u_unit.val.support, ∀ i : Fin vars.card, m (e.symm i).1 < B := by
        intro m hm i
        have hle1 : m (e.symm i).1 ≤ m.sum (fun _ c ↦ c) := by
          by_cases hmem : (e.symm i).1 ∈ m.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
          · rw [Finsupp.notMem_support_iff.mp hmem]; exact Nat.zero_le _
        have hle2 : m.sum (fun _ c ↦ c) ≤ u_unit.val.support.sup (fun n ↦ n.sum fun _ c ↦ c) :=
          Finset.le_sup (f := fun n : FreeLieAlgebra.HomogeneousBasisIndex K σ →₀ ℕ ↦
            n.sum fun _ c ↦ c) hm
        omega
      have hsum_coeff : ∀ (s : Finset (FreeLieAlgebra.HomogeneousBasisIndex K σ →₀ ℕ))
          (F : (FreeLieAlgebra.HomogeneousBasisIndex K σ →₀ ℕ) → Polynomial K) (d₀ : ℕ),
          (∑ n ∈ s, F n).coeff d₀ = ∑ n ∈ s, (F n).coeff d₀ := by
        intro s F d₀
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]
      intro m hm
      have hcoeff_ev : (ev u_unit.val).coeff (degCode m) = u_unit.val.coeff m := by
        rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, hsum_coeff]
        simp only [← Polynomial.C_eq_algebraMap]
        have hterm : ∀ n ∈ u_unit.val.support,
            (Polynomial.C (u_unit.val.coeff n) *
              ∏ k ∈ n.support,
                (if hk : k ∈ vars then
                    (Polynomial.X : Polynomial K) ^ (B ^ (e ⟨k, hk⟩).val)
                  else 1) ^ n k).coeff (degCode m) =
              if n = m then u_unit.val.coeff m else 0 := by
          intro n hn
          rw [hev_mon n hn, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with hcode hnm1 hnm2
          · subst hnm1; simp
          · exfalso; apply hnm1
            have hfn := hbase_inj vars.card
              (fun i ↦ n (e.symm i).1) (fun i ↦ m (e.symm i).1)
              (hm_lt_B n hn) (hm_lt_B m hm) hcode.symm
            ext k
            by_cases hk : k ∈ vars
            · have hi := congrFun hfn (e ⟨k, hk⟩)
              simpa using hi
            · have hn0 : k ∉ n.support := fun hkn ↦ hk (Finset.mem_biUnion.mpr ⟨n, hn, hkn⟩)
              have hm0 : k ∉ m.support := fun hkm ↦ hk (Finset.mem_biUnion.mpr ⟨m, hm, hkm⟩)
              rw [Finsupp.notMem_support_iff.mp hn0, Finsupp.notMem_support_iff.mp hm0]
          · subst hnm2; exact absurd rfl hcode
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [hm]
      have hcode_zero : degCode m = 0 := by
        by_contra hne0
        have hle :=
          Polynomial.le_natDegree_of_ne_zero (hcoeff_ev ▸ MvPolynomial.mem_support_iff.mp hm)
        omega
      ext k
      rw [Finsupp.zero_apply]
      by_cases hk : k ∈ vars
      · have hsum0 : ∑ i : Fin vars.card, m (e.symm i).1 * B ^ i.val = 0 := hcode_zero
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hsum0
          (e ⟨k, hk⟩) (Finset.mem_univ _)
        have hpow_ne0 : B ^ (e ⟨k, hk⟩).val ≠ 0 := pow_ne_zero _ (by omega)
        have hm_eq := (mul_eq_zero.mp hterm0).resolve_right hpow_ne0
        simpa using hm_eq
      · exact Finsupp.notMem_support_iff.mp fun hkm ↦ hk (Finset.mem_biUnion.mpr ⟨m, hm, hkm⟩)
    let c : K := u_unit.val.coeff 0
    have hc_eq : MvPolynomial.C c = u_unit.val := by
      classical
      ext m
      by_cases hm : m = 0
      · subst hm; simp [c]
      · rw [MvPolynomial.coeff_C, ite_eq_right (fun h ↦ absurd h (Ne.symm hm))]
        by_contra hcoeff
        exact hm (hu_supp0 m (MvPolynomial.mem_support_iff.mpr (Ne.symm hcoeff)))
    have hc_unit : IsUnit c := by
      refine Ne.isUnit fun h0 ↦ u_unit.ne_zero ?_
      rw [← hc_eq, h0, map_zero]
    rw [← hc_eq, mul_comm] at hu_eq
    let X₀ : MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K :=
      MvPolynomial.X (Sum.inl i₀)
    have hcd : c ^ d = 1 := by
      have h1 : (MvPolynomial.C c * φ (β.1 (FreePoissonAlgebra.of K i₀))) ^ d = X₀ ^ d := by
        simpa only [X₀] using congrArg (· ^ d) hu_eq
      rw [mul_pow, ← MvPolynomial.C_pow] at h1
      have h2 : MvPolynomial.C (c ^ d) * X₀ ^ d = MvPolynomial.C 1 * X₀ ^ d := by
        simpa only [hpow_eq, X₀, map_one, one_mul] using h1
      exact MvPolynomial.C_injective (R := K) (σ := FreeLieAlgebra.HomogeneousBasisIndex K σ)
        (mul_right_cancel₀ (pow_ne_zero d (MvPolynomial.X_ne_zero _)) h2)
    have hcd_inv : (c⁻¹) ^ d = 1 := by
      rw [inv_pow, hcd, inv_one]
    let u : rootUnitSubgroup K d := ⟨hc_unit.unit⁻¹, Units.ext (by simp [hcd])⟩
    have hu_val : u.1.1 = c⁻¹ := by simp [u]
    refine ⟨u, Subtype.ext (AlgEquiv.ext (AlgHom.congr_fun
      (FreePoissonAlgebra.poissonAlgHom_ext (FreePoissonAlgebra.isPoissonBracket_bracket K σ)
        (poissonScalarAlgEquiv_isModGraded K σ d u).1 β.2.1 fun j ↦ ?_)))⟩
    rw [AlgEquiv.coe_toAlgHom, poissonScalarAlgEquiv_of]
    have hmon_mem : FreePoissonAlgebra.of K j * FreePoissonAlgebra.of K i₀ ^ (d - 1) ∈
        GradedAlgebra.veroneseSubalgebra (FreePoissonAlgebra.homogeneousSubmodule K σ) d := by
      have hdeg : 1 + (d - 1) * 1 = d := by omega
      have hpow_mem : FreePoissonAlgebra.of K i₀ ^ (d - 1) ∈
          FreePoissonAlgebra.homogeneousSubmodule K σ ((d - 1) * 1) := by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded (d - 1)
          (FreePoissonAlgebra.of_mem_homogeneousSubmodule_one (R := K) i₀)
      have hmul_mem : FreePoissonAlgebra.of K j * FreePoissonAlgebra.of K i₀ ^ (d - 1) ∈
          FreePoissonAlgebra.homogeneousSubmodule K σ d := by
        convert SetLike.GradedMul.mul_mem (i := 1) (j := (d - 1) * 1)
          (FreePoissonAlgebra.of_mem_homogeneousSubmodule_one (R := K) j) hpow_mem using 1
        exact congrArg (FreePoissonAlgebra.homogeneousSubmodule K σ) hdeg.symm
      exact GradedAlgebra.mem_veroneseSubalgebra_of_mem dvd_rfl hmul_mem
    have hprod_eq := hfix ⟨_, hmon_mem⟩
    change β.1 (FreePoissonAlgebra.of K j * FreePoissonAlgebra.of K i₀ ^ (d - 1)) =
      FreePoissonAlgebra.of K j * FreePoissonAlgebra.of K i₀ ^ (d - 1) at hprod_eq
    rw [map_mul, map_pow] at hprod_eq
    have hβi₀ : β.1 (FreePoissonAlgebra.of K i₀) = c⁻¹ • FreePoissonAlgebra.of K i₀ := by
      apply φ.injective
      refine mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hc_unit.ne_zero) ?_
      calc MvPolynomial.C c * φ (β.1 (FreePoissonAlgebra.of K i₀))
          = MvPolynomial.X (Sum.inl i₀) := hu_eq
        _ = (MvPolynomial.C c * MvPolynomial.C c⁻¹) * MvPolynomial.X (Sum.inl i₀) := by
            rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc_unit.ne_zero, map_one, one_mul]
        _ = MvPolynomial.C c * φ (c⁻¹ • FreePoissonAlgebra.of K i₀) := by
            rw [map_smul, FreePoissonAlgebra.equivMvPolynomial_of, Algebra.smul_def,
              MvPolynomial.algebraMap_eq, mul_assoc]
    rw [hβi₀, smul_pow] at hprod_eq
    have hφ_prod := congrArg φ hprod_eq
    rw [map_mul, map_smul, map_pow, FreePoissonAlgebra.equivMvPolynomial_of,
      map_mul, map_pow, FreePoissonAlgebra.equivMvPolynomial_of,
      FreePoissonAlgebra.equivMvPolynomial_of, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      at hφ_prod
    have hcancel : φ (β.1 (FreePoissonAlgebra.of K j)) * MvPolynomial.C ((c⁻¹) ^ (d - 1)) =
        MvPolynomial.X (Sum.inl j) := by
      refine mul_right_cancel₀ (pow_ne_zero (d - 1)
        (MvPolynomial.X_ne_zero (Sum.inl i₀) :
          (MvPolynomial.X (Sum.inl i₀) :
            MvPolynomial (FreeLieAlgebra.HomogeneousBasisIndex K σ) K) ≠ 0)) ?_
      calc φ (β.1 (FreePoissonAlgebra.of K j)) * MvPolynomial.C ((c⁻¹) ^ (d - 1)) *
            MvPolynomial.X (Sum.inl i₀) ^ (d - 1)
          = φ (β.1 (FreePoissonAlgebra.of K j)) *
              (MvPolynomial.C ((c⁻¹) ^ (d - 1)) * MvPolynomial.X (Sum.inl i₀) ^ (d - 1)) := by ring
        _ = MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inl i₀) ^ (d - 1) := hφ_prod
    apply φ.injective
    have hφ_j : φ (β.1 (FreePoissonAlgebra.of K j)) =
        MvPolynomial.C c⁻¹ * MvPolynomial.X (Sum.inl j) := by
      calc φ (β.1 (FreePoissonAlgebra.of K j))
          = φ (β.1 (FreePoissonAlgebra.of K j)) * MvPolynomial.C ((c⁻¹) ^ (d - 1)) *
              MvPolynomial.C c⁻¹ := by
            rw [mul_assoc, ← MvPolynomial.C_mul, ← pow_succ, Nat.sub_add_cancel hd, hcd_inv,
              map_one, mul_one]
        _ = MvPolynomial.X (Sum.inl j) * MvPolynomial.C c⁻¹ := by rw [hcancel]
        _ = MvPolynomial.C c⁻¹ * MvPolynomial.X (Sum.inl j) := by ring
    change φ (u.1.1 • FreePoissonAlgebra.of K j) = φ (β.1 (FreePoissonAlgebra.of K j))
    rw [hu_val, hφ_j, map_smul, FreePoissonAlgebra.equivMvPolynomial_of, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
  · rintro ⟨u, rfl⟩
    classical
    apply Subtype.ext; apply AlgEquiv.ext; rintro ⟨a, ha⟩
    apply Subtype.ext
    rw [coe_poissonVeroneseRestrictHom_apply]
    dsimp only [poissonScalarAutHom, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_one,
      AlgEquiv.one_apply]
    have hscale_word : ∀ w : FreeMagma σ,
        poissonScalarAlgEquiv K σ d u
            (SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (TauCeti.FreeLieAlgebra.word K w)) =
          u.1.1 ^ w.length •
            SymmetricAlgebra.ι K (FreeLieAlgebra K σ) (TauCeti.FreeLieAlgebra.word K w) := by
      intro w
      induction w with
      | ih1 i =>
        rw [TauCeti.FreeLieAlgebra.word_of, ← FreePoissonAlgebra.of_def, FreeMagma.length.eq_def,
          pow_one, poissonScalarAlgEquiv_of]
      | ih2 w₁ w₂ ih₁ ih₂ =>
        rw [TauCeti.FreeLieAlgebra.word_mul, ← SymmetricAlgebra.liePoissonBracket_ι_ι]
        change poissonScalarAlgEquiv K σ d u (FreePoissonAlgebra.bracket K σ _ _) =
          u.1.1 ^ (w₁.length + w₂.length) • _
        rw [(isPoissonAlgEquiv_iff K σ _).mp
          (poissonScalarAlgEquiv_isModGraded K σ d u).1, ih₁, ih₂,
          map_smul, map_smul, LinearMap.smul_apply, smul_smul, pow_add,
          mul_comm (u.1.1 ^ w₁.length)]
    have hscale_hom : ∀ (n : ℕ) (x : FreePoissonAlgebra K σ),
        x ∈ FreePoissonAlgebra.homogeneousSubmodule K σ n →
        poissonScalarAlgEquiv K σ d u x = u.1.1 ^ n • x := by
      intro n x hx
      rw [FreePoissonAlgebra.homogeneousSubmodule_def] at hx
      induction hx using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨l, hl, rfl⟩ := hp
        rw [← hl]
        induction l generalizing n with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.prod_cons, map_mul, List.sum_cons, pow_add]
          rw [hscale_word w, ih _ rfl, smul_mul_smul_comm]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, smul_add, hx, hy]
      | smul c x _ hx => rw [map_smul, hx, smul_comm]
    rw [← DirectSum.sum_support_decompose (FreePoissonAlgebra.homogeneousSubmodule K σ) a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hdvd : d ∣ n := by
      by_contra hndvd
      have h0 := (GradedAlgebra.mem_veroneseSubalgebra_iff
        (FreePoissonAlgebra.homogeneousSubmodule K σ)).mp ha n hndvd
      exact DFinsupp.mem_support_iff.mp hn (Subtype.ext h0)
    obtain ⟨k, rfl⟩ := hdvd
    have hud : u.1.1 ^ d = 1 := Units.ext_iff.mp u.2
    have hcomp_mem :=
      (DirectSum.decompose (FreePoissonAlgebra.homogeneousSubmodule K σ) a (d * k)).2
    rw [hscale_hom _ _ hcomp_mem, pow_mul, hud, one_pow, one_smul]

/-! ### 3. Power bracket formulas -/

/-- Bracketing `1` on the left with any element gives `0`. -/
theorem bracket_one_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (a : A) :
    B 1 a = 0 := by
  have h1 := hB.leibniz_left 1 1 a
  rw [one_mul, mul_one, one_mul] at h1
  exact add_right_cancel (b := B 1 a) (by simpa using h1.symm)

/-- Bracketing `1` on the right with any element gives `0`. -/
theorem bracket_one_right {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (a : A) :
    B a 1 = 0 := by
  have h1 := hB.leibniz_right a 1 1
  rw [one_mul, mul_one] at h1
  exact add_right_cancel (b := B a 1) (by simpa using h1.symm)

/-- Skew-symmetry of any algebraic Poisson bracket. -/
theorem bracket_antisymm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (a b : A) :
    B a b = -B b a := by
  have h := hB.apply_self (a + b)
  simp only [map_add, LinearMap.add_apply, hB.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Leibniz power rule on the left: `B (a ^ m) b = m • (a ^ (m - 1) * B a b)`. -/
theorem bracket_pow_left {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (m : ℕ) (a b : A) :
    B (a ^ m) b = (m : R) • (a ^ (m - 1) * B a b) := by
  induction m with
  | zero => simp [bracket_one_left hB]
  | succ m ih =>
    rw [pow_succ', hB.leibniz_left, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      have hpow : a * a ^ m = a ^ (m + 1) := by rw [pow_succ']
      calc a * (((m + 1 : ℕ) : R) • (a ^ m * B a b)) + B a b * a ^ (m + 1)
          = (m + 1 : ℕ) • ((a * a ^ m) * B a b) + (1 : ℕ) • (a ^ (m + 1) * B a b) := by
            rw [Nat.cast_smul_eq_nsmul, one_nsmul, mul_comm (B a b), mul_comm a, smul_mul_assoc,
              mul_comm (a ^ m * B a b) a, mul_assoc]
        _ = (m + 2 : ℕ) • (a ^ (m + 1) * B a b) := by
            rw [hpow, ← add_nsmul]
        _ = ((m + 2 : ℕ) : R) • (a ^ (m + 1) * B a b) := by
            rw [Nat.cast_smul_eq_nsmul]

/-- Leibniz power rule on the right: `B a (b ^ m) = m • (b ^ (m - 1) * B a b)`. -/
theorem bracket_pow_right {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (m : ℕ) (a b : A) :
    B a (b ^ m) = (m : R) • (b ^ (m - 1) * B a b) := by
  rw [bracket_antisymm hB a (b ^ m), bracket_pow_left hB m b a,
    bracket_antisymm hB b a, mul_neg, smul_neg, neg_neg]

/-- Simultaneous power bracket rule:
`B (a ^ m) (b ^ m) = (m ^ 2) • (a ^ (m - 1) * b ^ (m - 1) * B a b)`. -/
theorem bracket_pow_pow {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (m : ℕ) (a b : A) :
    B (a ^ m) (b ^ m) = ((m : R) ^ 2) • (a ^ (m - 1) * b ^ (m - 1) * B a b) := by
  rw [bracket_pow_left hB m a (b ^ m), bracket_pow_right hB m a b, mul_smul_comm, smul_smul,
    sq, mul_assoc]

end Papers.arxiv_2307_07823
