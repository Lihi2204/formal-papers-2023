module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Bahayou, "Bialgebra Structures on
   Flat Lie Algebras and Their Poisson-Lie Groups", arXiv:2310.12966v2,
   https://arxiv.org/abs/2310.12966. Original paper copyright (c) 2023 Amine Bahayou, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.Abelian
public import Papers.arxiv_2310_12966.WeightSpaces
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normal Form for `1`-Cocycles on Flat Lie Algebras

This module formalizes Section 4 of Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and
Their Poisson-Lie Groups* (`arXiv:2310.12966v2`, lines 337–465), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_12966.IsNormalizedCocycle`: `1`-cocycle normal-form predicate matching
  conditions (1)–(2) and Equation `(22)` (`eq:R-expansion`) of Theorem 4.1.
* `Papers.arxiv_2310_12966.IsJNormalizedCocycle`: `J_ℓ`-normalized cocycle predicate matching
  Step 4 (`eq:R-absorbed`) of Theorem 4.1.

## Main results

* `Papers.arxiv_2310_12966.lem_abelian_cohom`: **Lemma 4.2** (`lem:abelian-cohom`) splitting
  `1`-cocycles of an abelian Lie algebra with values in a weight-decomposed module into
  coboundaries plus homomorphisms into the invariants.
* `Papers.arxiv_2310_12966.lem_abelian_cohom_skew_pair`: real `2`-plane rotation version of
  Lemma 4.2 for skew-symmetric weight actions.
* `Papers.arxiv_2310_12966.thm_cocycle_normal_form_exists`,
  `Papers.arxiv_2310_12966.thm_cocycle_normal_form_unique`,
  `Papers.arxiv_2310_12966.thm_cocycle_normal_form`: **Theorem 4.1** (`thm:cocycle-normal-form`)
  under `IsCharacteristicMatrix Λ` and `IsStrictlyNonresonant Λ`.
* `Papers.arxiv_2310_12966.thm_cocycle_normal_form_counterexample_2resonance`: Case-1 sharpness
  counterexample showing `2`-resonance `λ_2 = 2 λ_1` breaks Theorem 4.1 under
  `IsV2Nondegenerate` alone.
* `Papers.arxiv_2310_12966.thm_cocycle_normal_form_nonunique_without_J_norm`: Case-1 sharpness
  counterexample showing uniqueness fails without Step-4 `J_ℓ`-normalization.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 4.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 1. Lemma 4.2: Cohomology of Abelian Lie Algebras on Semisimple Modules -/

section AbelianCohomology

/-- **Lemma 4.2** (`lem:abelian-cohom`, `eq:abelian-split`): if `A` is an abelian Lie algebra over
a field `K` and `M` is an `A`-module admitting a finite weight-space direct-sum decomposition
`M = ⨁_{i : ι} W i` where `⁅a, m⁆ = w i a • m` on `W i`, then every `1`-cocycle `φ : A →ₗ[K] M`
decomposes into a coboundary `a ↦ ⁅a, m⁆` plus a linear map `ψ : A →ₗ[K] M` taking values in the
`A`-invariant submodule `M^A`, and both `ψ` and the coboundary `a ↦ ⁅a, m⁆` are unique. -/
theorem lem_abelian_cohom {K A M ι : Type*} [Field K] [LieRing A] [LieAlgebra K A]
    [IsLieAbelian A] [AddCommGroup M] [Module K M] [LieRingModule A M]
    [Finite ι] [DecidableEq ι]
    (W : ι → Submodule K M) (w : ι → A →ₗ[K] K)
    (hW : ∀ i (a : A), ∀ m ∈ W i, ⁅a, m⁆ = w i a • m)
    (hds : DirectSum.IsInternal W)
    (φ : A →ₗ[K] M) (hφ : ∀ a b : A, φ ⁅a, b⁆ = ⁅a, φ b⁆ - ⁅b, φ a⁆) :
    (∃ (m : M) (ψ : A →ₗ[K] M),
      (∀ a b : A, ⁅a, ψ b⁆ = 0) ∧ ∀ a : A, φ a = ⁅a, m⁆ + ψ a) ∧
    (∀ (m₁ m₂ : M) (ψ₁ ψ₂ : A →ₗ[K] M),
      (∀ a b : A, ⁅a, ψ₁ b⁆ = 0) → (∀ a b : A, ⁅a, ψ₂ b⁆ = 0) →
      (∀ a : A, ⁅a, m₁⁆ + ψ₁ a = ⁅a, m₂⁆ + ψ₂ a) →
      ψ₁ = ψ₂ ∧ ∀ a : A, ⁅a, m₁⁆ = ⁅a, m₂⁆) := by
  classical
  have := Fintype.ofFinite ι
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hds
  let comp (i : ι) : M →ₗ[K] M :=
    (W i).subtype ∘ₗ DirectSum.component K ι (fun j ↦ W j) i ∘ₗ e.symm
  have hcomp_mem : ∀ i (x : M), comp i x ∈ W i := fun i x ↦ (e.symm x i).2
  have hcomp_sum : ∀ x : M, ∑ i : ι, comp i x = x := fun x ↦ by
    have hds_eq : ∑ i : ι, DirectSum.lof K ι (fun j ↦ W j) i (e.symm x i) = e.symm x := by
      apply DirectSum.ext_component K; intro j
      rw [map_sum, Finset.sum_eq_single j]
      · rw [DirectSum.component.lof_self]; rfl
      · intro i _ hij; rw [DirectSum.component.of, dite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hcoe := congrArg (DirectSum.coeLinearMap W) hds_eq
    rw [map_sum] at hcoe
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (hcoe.trans (e.apply_symm_apply x))
    rw [DirectSum.coeLinearMap_lof]; rfl
  have hcomp_eq_of_mem : ∀ i (x : M), x ∈ W i → comp i x = x := fun i x hx ↦ by
    change ((e.symm x i : W i) : M) = x; rw [hds.ofBijective_coeLinearMap_of_mem hx]
  have hcomp_eq_zero_of_ne : ∀ {i j : ι}, i ≠ j → ∀ (x : M), x ∈ W i → comp j x = 0 :=
    fun hij x hx ↦ by
      change ((e.symm x _ : W _) : M) = 0; rw [hds.ofBijective_coeLinearMap_of_mem_ne hij hx]; rfl
  have hcomp_lie : ∀ i (a : A) (x : M), comp i ⁅a, x⁆ = w i a • comp i x := fun i a x ↦ by
    conv_lhs => rw [← hcomp_sum x, lie_sum, map_sum]
    rw [Finset.sum_eq_single i]
    · rw [hW i a _ (hcomp_mem i x), map_smul, hcomp_eq_of_mem i _ (hcomp_mem i x)]
    · intro j _ hji
      rw [hW j a _ (hcomp_mem j x), map_smul, hcomp_eq_zero_of_ne hji _ (hcomp_mem j x), smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hinv_comp : ∀ i (x : M), (∀ a : A, ⁅a, x⁆ = 0) → w i ≠ 0 → comp i x = 0 := by
    intro i x hx hwi
    obtain ⟨a, ha⟩ : ∃ a : A, w i a ≠ 0 := by
      by_contra h; push Not at h; exact hwi (LinearMap.ext h)
    exact (smul_eq_zero.mp (by rw [← hcomp_lie i a x, hx a, map_zero])).resolve_left ha
  constructor
  · let mComp : ι → M := fun i ↦
      if h : w i = 0 then 0
      else (w i (Classical.choose (show ∃ a : A, w i a ≠ 0 by
        by_contra h0; push Not at h0; exact h (LinearMap.ext h0))))⁻¹ •
        comp i (φ (Classical.choose (show ∃ a : A, w i a ≠ 0 by
          by_contra h0; push Not at h0; exact h (LinearMap.ext h0))))
    let ψ : A →ₗ[K] M := ∑ i : ι, if w i = 0 then (comp i).comp φ else 0
    refine ⟨∑ i : ι, mComp i, ψ, ?_, ?_⟩
    · intro a b; simp only [ψ, LinearMap.sum_apply, lie_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hwi
      · simp only [LinearMap.comp_apply]
        rw [hW i a _ (hcomp_mem i _), hwi, LinearMap.zero_apply, zero_smul]
      · simp
    · intro b; rw [← hcomp_sum (φ b)]
      simp only [ψ, lie_sum, LinearMap.sum_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hwi : w i = 0
      · simp only [mComp, hwi, ↓reduceDIte, ↓reduceIte, lie_zero, zero_add, LinearMap.comp_apply]
      · have hex : ∃ a : A, w i a ≠ 0 := by
          by_contra h0; push Not at h0; exact hwi (LinearMap.ext h0)
        set a₀ := Classical.choose hex
        have ha₀ : w i a₀ ≠ 0 := Classical.choose_spec hex
        have hc : w i a₀ • comp i (φ b) = w i b • comp i (φ a₀) := by
          have h0 : ⁅a₀, φ b⁆ - ⁅b, φ a₀⁆ = 0 := by
            rw [← hφ a₀ b, trivial_lie_zero, map_zero]
          have h1 := congrArg (comp i) h0
          rw [map_sub, hcomp_lie, hcomp_lie, map_zero, sub_eq_zero] at h1; exact h1
        simp only [mComp, hwi, ↓reduceDIte, ↓reduceIte, LinearMap.zero_apply, add_zero]
        rw [hW i b _ (Submodule.smul_mem _ _ (hcomp_mem i _)), smul_comm, ← hc, inv_smul_smul₀ ha₀]
  · intro m₁ m₂ ψ₁ ψ₂ hψ₁ hψ₂ heq
    have hψ : ψ₁ = ψ₂ := by
      ext b
      have hdiff : ∀ a : A, ⁅a, m₁ - m₂⁆ = ψ₂ a - ψ₁ a := fun a ↦ by
        rw [lie_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (ψ₂ a)]; exact heq a)
      rw [← sub_eq_zero, ← hcomp_sum (ψ₁ b - ψ₂ b)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hwi : w i = 0
      · have h0 : comp i (ψ₂ b - ψ₁ b) = 0 := by
          rw [← hdiff b, hcomp_lie, hwi, LinearMap.zero_apply, zero_smul]
        rw [show ψ₁ b - ψ₂ b = -(ψ₂ b - ψ₁ b) by abel, map_neg, h0, neg_zero]
      · rw [map_sub, hinv_comp i (ψ₁ b) (fun a ↦ hψ₁ a b) hwi,
          hinv_comp i (ψ₂ b) (fun a ↦ hψ₂ a b) hwi, sub_self]
    refine ⟨hψ, fun a ↦ ?_⟩; have ha := heq a; rw [hψ] at ha; exact add_right_cancel ha

/-- Real `2`-plane skew-rotation version of Lemma 4.2: if `(f₁, f₂) : Fin k₀ → ℝ × ℝ` obeys the
skew-rotation cocycle identities with nonzero weight `w : Fin k₀ → ℝ`, then there exist
`(u, v) ∈ ℝ × ℝ` with `f₁ l = -w l * v` and `f₂ l = w l * u` for all `l : Fin k₀`. -/
theorem lem_abelian_cohom_skew_pair {k₀ : ℕ} (w : Fin k₀ → ℝ) (hw : w ≠ 0)
    (f₁ f₂ : Fin k₀ → ℝ)
    (h1 : ∀ l r : Fin k₀, -w l * f₂ r + w r * f₂ l = 0)
    (h2 : ∀ l r : Fin k₀, w l * f₁ r - w r * f₁ l = 0) :
    ∃ u v : ℝ, ∀ l : Fin k₀, f₁ l = -w l * v ∧ f₂ l = w l * u := by
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ : Fin k₀, w l₀ ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  refine ⟨f₂ l₀ / w l₀, -(f₁ l₀ / w l₀), fun l ↦ ⟨?_, ?_⟩⟩
  · have h := h2 l₀ l; field_simp [hl₀]; linarith
  · have h := h1 l₀ l; field_simp [hl₀]; linarith

end AbelianCohomology

/-! ### 2. Normal-Form and `J_ℓ`-Normalized Cocycle Predicates -/

section NormalFormDefs

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- Normal-form predicate for a `1`-cocycle `R : g → ⋀^2 g` (Theorem 4.1, conditions (1)–(2) and
Equation `(22)` `eq:R-expansion`): `R` is a `1`-cocycle, maps `a = s ⊕ z` into `(⋀^2 g)^g`, and
on each weight plane `P_ℓ` takes the `s`-equivariant form
`R(u) = X_ℓ ∧ u + Y_ℓ ∧ J_ℓ u + Z_ℓ ∧ u + W_ℓ ∧ J_ℓ u` for `X_ℓ, Y_ℓ ∈ s` and `Z_ℓ, W_ℓ ∈ z`. -/
def IsNormalizedCocycle
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) : Prop :=
  IsLieOneCocycleWedge2 R ∧
  (∀ x ∈ aSubspace k₀ l₀ m Λ, R x ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) ∧
  ∀ ℓ : Fin m, ∃ X Y Z W : FlatLieAlgebra k₀ l₀ m Λ,
    X ∈ sSubspace k₀ l₀ m Λ ∧ Y ∈ sSubspace k₀ l₀ m Λ ∧
    Z ∈ zSubspace k₀ l₀ m Λ ∧ W ∈ zSubspace k₀ l₀ m Λ ∧
    ∀ u ∈ weightPlane k₀ l₀ m Λ ℓ,
      R u = wedge2 (R := ℝ) X u +
            wedge2 (R := ℝ) Y (planeComplexStruct k₀ l₀ m Λ ℓ u) +
            wedge2 (R := ℝ) Z u +
            wedge2 (R := ℝ) W (planeComplexStruct k₀ l₀ m Λ ℓ u)

/-- `J_ℓ`-normalized cocycle predicate (Theorem 4.1, Step 4, `eq:R-absorbed`): `R` is a `1`-cocycle
mapping `a = s ⊕ z` into `(⋀^2 g)^g`, with vanishing `s ∧ J_ℓ u` terms for all `ℓ : Fin m` and
vanishing `z ∧ J_ℓ u` terms for the first `k₀` planes `ℓ = Fin.castLE hkm i`. -/
def IsJNormalizedCocycle (hkm : k₀ ≤ m)
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) : Prop :=
  IsLieOneCocycleWedge2 R ∧
  (∀ x ∈ aSubspace k₀ l₀ m Λ, R x ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) ∧
  ∀ ℓ : Fin m, ∃ X Z W : FlatLieAlgebra k₀ l₀ m Λ,
    X ∈ sSubspace k₀ l₀ m Λ ∧ Z ∈ zSubspace k₀ l₀ m Λ ∧ W ∈ zSubspace k₀ l₀ m Λ ∧
    ((∃ i : Fin k₀, ℓ = Fin.castLE hkm i) → W = 0) ∧
    ∀ u ∈ weightPlane k₀ l₀ m Λ ℓ,
      R u = wedge2 (R := ℝ) X u +
            wedge2 (R := ℝ) Z u +
            wedge2 (R := ℝ) W (planeComplexStruct k₀ l₀ m Λ ℓ u)

theorem IsNormalizedCocycle.isLieOneCocycle
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsNormalizedCocycle R) : IsLieOneCocycleWedge2 R := hR.1

theorem IsNormalizedCocycle.map_aSubspace_mem
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsNormalizedCocycle R) {x : FlatLieAlgebra k₀ l₀ m Λ}
    (hx : x ∈ aSubspace k₀ l₀ m Λ) : R x ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  hR.2.1 x hx

theorem IsJNormalizedCocycle.isNormalizedCocycle {hkm : k₀ ≤ m}
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsJNormalizedCocycle hkm R) : IsNormalizedCocycle R := by
  refine ⟨hR.1, hR.2.1, fun ℓ ↦ ?_⟩
  obtain ⟨X, Z, W, hX, hZ, hW, _, hEq⟩ := hR.2.2 ℓ
  exact ⟨X, 0, Z, W, hX, Submodule.zero_mem _, hZ, hW,
    fun u hu ↦ by rw [hEq u hu, wedge2_zero_left, add_zero]⟩

theorem IsJNormalizedCocycle.isLieOneCocycle {hkm : k₀ ≤ m}
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsJNormalizedCocycle hkm R) : IsLieOneCocycleWedge2 R := hR.1

theorem IsJNormalizedCocycle.map_aSubspace_mem {hkm : k₀ ≤ m}
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsJNormalizedCocycle hkm R) {x : FlatLieAlgebra k₀ l₀ m Λ}
    (hx : x ∈ aSubspace k₀ l₀ m Λ) : R x ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) :=
  hR.2.1 x hx

theorem IsNormalizedCocycle.on_weightPlane
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsNormalizedCocycle R) (ℓ : Fin m) :
    ∃ X Y Z W : FlatLieAlgebra k₀ l₀ m Λ,
      X ∈ sSubspace k₀ l₀ m Λ ∧ Y ∈ sSubspace k₀ l₀ m Λ ∧
      Z ∈ zSubspace k₀ l₀ m Λ ∧ W ∈ zSubspace k₀ l₀ m Λ ∧
      ∀ u ∈ weightPlane k₀ l₀ m Λ ℓ,
        R u = wedge2 (R := ℝ) X u + wedge2 (R := ℝ) Y (planeComplexStruct k₀ l₀ m Λ ℓ u) +
              wedge2 (R := ℝ) Z u + wedge2 (R := ℝ) W (planeComplexStruct k₀ l₀ m Λ ℓ u) :=
  hR.2.2 ℓ

theorem IsJNormalizedCocycle.on_weightPlane {hkm : k₀ ≤ m}
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsJNormalizedCocycle hkm R) (ℓ : Fin m) :
    ∃ X Z W : FlatLieAlgebra k₀ l₀ m Λ,
      X ∈ sSubspace k₀ l₀ m Λ ∧ Z ∈ zSubspace k₀ l₀ m Λ ∧ W ∈ zSubspace k₀ l₀ m Λ ∧
      ((∃ i : Fin k₀, ℓ = Fin.castLE hkm i) → W = 0) ∧
      ∀ u ∈ weightPlane k₀ l₀ m Λ ℓ,
        R u = wedge2 (R := ℝ) X u + wedge2 (R := ℝ) Z u +
              wedge2 (R := ℝ) W (planeComplexStruct k₀ l₀ m Λ ℓ u) :=
  hR.2.2 ℓ

end NormalFormDefs

/-! ### 3. Proof of Theorem 4.1 (Steps 1–4 and Uniqueness) -/

section Theorem41Proof

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

private lemma isLieOneCocycleWedge2_sub
    {ξ₁ ξ₂ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (h₁ : IsLieOneCocycleWedge2 ξ₁) (h₂ : IsLieOneCocycleWedge2 ξ₂) :
    IsLieOneCocycleWedge2 (ξ₁ - ξ₂) := by
  rw [isLieOneCocycleWedge2_def] at h₁ h₂ ⊢
  intro x y; simp only [LinearMap.sub_apply, h₁ x y, h₂ x y, map_sub]; abel

private lemma wedge2_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → FlatLieAlgebra k₀ l₀ m Λ) (v : FlatLieAlgebra k₀ l₀ m Λ) :
    wedge2 (R := ℝ) (∑ i ∈ s, f i) v = ∑ i ∈ s, wedge2 (R := ℝ) (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, wedge2_add_left, ih]

private lemma eq_sum_sVec_of_mem_sSubspace {x : FlatLieAlgebra k₀ l₀ m Λ}
    (hx : x ∈ sSubspace k₀ l₀ m Λ) :
    x = ∑ i : Fin k₀, x (Sum.inl i) • sVec k₀ l₀ m Λ i := by
  refine Submodule.span_induction ?_ ?_
    (fun a b _ _ ha hb ↦ by
      conv_lhs => rw [ha, hb]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm)
    (fun c a _ ha ↦ by
      conv_lhs => rw [ha]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [FlatLieAlgebra.smul_apply, mul_smul]) hx
  · rintro _ ⟨i, rfl⟩; simp [sVec_apply]
  · symm; exact Finset.sum_eq_zero fun i _ ↦ by
      change (0 : FlatLieIndex k₀ l₀ m → ℝ) (Sum.inl i) • _ = 0; simp

private lemma eq_sum_zVec_of_mem_zSubspace {x : FlatLieAlgebra k₀ l₀ m Λ}
    (hx : x ∈ zSubspace k₀ l₀ m Λ) :
    x = ∑ j : Fin l₀, x (Sum.inr (Sum.inl j)) • zVec k₀ l₀ m Λ j := by
  refine Submodule.span_induction ?_ ?_
    (fun a b _ _ ha hb ↦ by
      conv_lhs => rw [ha, hb]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm)
    (fun c a _ ha ↦ by
      conv_lhs => rw [ha]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [FlatLieAlgebra.smul_apply, mul_smul]) hx
  · rintro _ ⟨j, rfl⟩; simp [zVec_apply]
  · symm; exact Finset.sum_eq_zero fun j _ ↦ by
      change (0 : FlatLieIndex k₀ l₀ m → ℝ) (Sum.inr (Sum.inl j)) • _ = 0; simp

private lemma sSubspace_apply_not_inl {x : FlatLieAlgebra k₀ l₀ m Λ}
    (hx : x ∈ sSubspace k₀ l₀ m Λ) (idx : FlatLieIndex k₀ l₀ m)
    (hidx : ∀ i : Fin k₀, Sum.inl i ≠ idx) : x idx = 0 := by
  refine Submodule.span_induction ?_ rfl
    (fun a b _ _ ha hb ↦ by change a idx + b idx = 0; rw [ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [FlatLieAlgebra.smul_apply, ha, mul_zero]) hx
  rintro _ ⟨i, rfl⟩
  rw [sVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hidx i))]

private lemma zSubspace_apply_not_z {x : FlatLieAlgebra k₀ l₀ m Λ}
    (hx : x ∈ zSubspace k₀ l₀ m Λ) (idx : FlatLieIndex k₀ l₀ m)
    (hidx : ∀ j : Fin l₀, Sum.inr (Sum.inl j) ≠ idx) : x idx = 0 := by
  refine Submodule.span_induction ?_ rfl
    (fun a b _ _ ha hb ↦ by change a idx + b idx = 0; rw [ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [FlatLieAlgebra.smul_apply, ha, mul_zero]) hx
  rintro _ ⟨j, rfl⟩
  rw [zVec_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (hidx j))]

private lemma mem_sInvariantWedge2_of_coords_zero
    {r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hc : ∀ i j, pairWedge2 (sDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0)
    (he : ∀ i j, pairWedge2 (sDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0)
    (hg : ∀ i j, pairWedge2 (zDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0)
    (hh : ∀ i j, pairWedge2 (zDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0)
    (hmpn : ∀ i j : Fin m, i < j →
      pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0 ∧
      pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0 ∧
      pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0 ∧
      pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) r = 0) :
    r ∈ sInvariantWedge2 k₀ l₀ m Λ := by
  rw [mem_sInvariantWedge2_iff]; intro l
  rw [wedge2_eq_iff_coeffsOfWedge2_eq, coeffsOfWedge2_def, coeffsOfWedge2_def]
  ext a b <;> dsimp only <;> rw [map_zero]
  · by_cases hab : a < b <;> simp [hab, pairWedge2_adWedge2]
  · simp [pairWedge2_adWedge2]
  · simp [pairWedge2_adWedge2, pairWedge2_neg_right, pairWedge2_smul_right, he a b]
  · simp [pairWedge2_adWedge2, hc a b]
  · by_cases hab : a < b <;> simp [hab, pairWedge2_adWedge2]
  · simp [pairWedge2_adWedge2, pairWedge2_neg_right, pairWedge2_smul_right, hh a b]
  · simp [pairWedge2_adWedge2, hg a b]
  · by_cases hab : a < b
    · simp only [hab, ↓reduceIte, pairWedge2_adWedge2, dOddDual_comp_ad_sVec,
        pairWedge2_smul_left, pairWedge2_smul_right,
        pairWedge2_swap (dOddDual k₀ l₀ m Λ b) (dEvenDual k₀ l₀ m Λ a),
        (hmpn a b hab).2.2.1, (hmpn a b hab).2.2.2, mul_zero, neg_zero, add_zero]
    · simp [hab]
  · rcases lt_trichotomy a b with hab | rfl | hba
    · simp only [pairWedge2_adWedge2, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge2_smul_left, pairWedge2_smul_right,
        (hmpn a b hab).1, (hmpn a b hab).2.1, mul_zero, add_zero]
    · simp [pairWedge2_adWedge2]
    · simp only [pairWedge2_adWedge2, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge2_smul_left, pairWedge2_smul_right]
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ b) (dOddDual k₀ l₀ m Λ a),
        pairWedge2_swap (dEvenDual k₀ l₀ m Λ b) (dEvenDual k₀ l₀ m Λ a),
        (hmpn b a hba).1, (hmpn b a hba).2.1]; simp
  · by_cases hab : a < b
    · simp only [hab, ↓reduceIte, pairWedge2_adWedge2, dEvenDual_comp_ad_sVec,
        pairWedge2_smul_left, pairWedge2_smul_right,
        pairWedge2_swap (dOddDual k₀ l₀ m Λ b) (dEvenDual k₀ l₀ m Λ a),
        (hmpn a b hab).2.2.1, (hmpn a b hab).2.2.2, mul_zero, neg_zero, add_zero]
    · simp [hab]

private lemma mem_invariantWedge2_of_sInvariant
    (hΛ : IsCharacteristicMatrix Λ) (hnd : IsMultiplicityFreeWeights Λ)
    {r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hs : r ∈ sInvariantWedge2 k₀ l₀ m Λ)
    (ha : ∀ p q : Fin k₀, pairWedge2 (sDual k₀ l₀ m Λ p) (sDual k₀ l₀ m Λ q) r = 0)
    (hb : ∀ p : Fin k₀, ∀ q : Fin l₀, pairWedge2 (sDual k₀ l₀ m Λ p) (zDual k₀ l₀ m Λ q) r = 0) :
    r ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  rw [mem_sInvariantWedge2_iff] at hs
  have ha_u : ∀ α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ),
      (∀ l, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0) → ∀ j : Fin m,
      pairWedge2 α (dOddDual k₀ l₀ m Λ j) r = 0 ∧ pairWedge2 α (dEvenDual k₀ l₀ m Λ j) r = 0 := by
    intro α hα j; obtain ⟨l, hl⟩ := charMatrix_row_nonzero hΛ j
    have h1 := congrArg (pairWedge2 α (dOddDual k₀ l₀ m Λ j)) (hs l)
    have h2 := congrArg (pairWedge2 α (dEvenDual k₀ l₀ m Λ j)) (hs l)
    simp only [pairWedge2_adWedge2, hα, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
      pairWedge2_zero_left, pairWedge2_smul_right, zero_add, map_zero, neg_mul,
      neg_eq_zero] at h1 h2
    exact ⟨(mul_eq_zero.mp h2).resolve_left hl, (mul_eq_zero.mp h1).resolve_left hl⟩
  have hmpn : ∀ i j : Fin m, i < j →
      pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r = 0 ∧
      pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0 ∧
      pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r = 0 ∧
      pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) r = 0 := by
    intro i j hij
    have hneP : Λ j ≠ Λ i := by simpa [one_smul] using hnd i j (ne_of_lt hij) 1 (Or.inl rfl)
    have hneN : Λ j ≠ -Λ i := by simpa [neg_one_smul] using hnd i j (ne_of_lt hij) (-1) (Or.inr rfl)
    have hn1 : ∀ l, Λ j l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r +
        Λ i l * (-pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) r) = 0 := fun l ↦ by
      have h0 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hs l)
      rw [pairWedge2_adWedge2] at h0
      simp only [dOddDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right,
        pairWedge2_swap (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i), map_zero] at h0; linarith
    have hn2 : ∀ l, Λ i l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r +
        Λ j l * (-pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) r) = 0 := fun l ↦ by
      have h0 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hs l)
      rw [pairWedge2_adWedge2] at h0
      simp only [dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right,
        pairWedge2_swap (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i), map_zero] at h0; linarith
    have hm1 : ∀ l, Λ j l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r +
        Λ i l * (-pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r) = 0 := fun l ↦ by
      have h0 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hs l)
      rw [pairWedge2_adWedge2] at h0
      simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
        pairWedge2_smul_right, map_zero] at h0; linarith
    have hm2 : ∀ l, Λ i l * pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r +
        Λ j l * (-pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r) = 0 := fun l ↦ by
      have h0 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hs l)
      rw [pairWedge2_adWedge2] at h0
      simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
        pairWedge2_smul_right, map_zero] at h0; linarith
    exact ⟨(two_weight_system_zero hm1 hm2 hneP hneN).1,
      neg_eq_zero.mp (two_weight_system_zero hm1 hm2 hneP hneN).2,
      (two_weight_system_zero hn1 hn2 hneP hneN).1,
      neg_eq_zero.mp (two_weight_system_zero hn1 hn2 hneP hneN).2⟩
  rw [lemma_invariantWedge2_nondegenerate hΛ hnd]
  refine ⟨fun p q ↦ by by_cases h : p < q <;> simp [coeffsOfWedge2_def, h, ha p q], hb,
    fun p q ↦ (ha_u _ (sDual_comp_ad_sVec p) q).1, fun p q ↦ (ha_u _ (sDual_comp_ad_sVec p) q).2,
    fun p q ↦ (ha_u _ (zDual_comp_ad_sVec p) q).1, fun p q ↦ (ha_u _ (zDual_comp_ad_sVec p) q).2,
    fun p q hpq ↦ ⟨by simp [coeffsOfWedge2_def, hpq, (hmpn p q hpq).1],
      by simp [coeffsOfWedge2_def, hpq, (hmpn p q hpq).2.1],
      (hmpn p q hpq).2.2.1, (hmpn p q hpq).2.2.2⟩⟩

/-- Helper evaluating `pairWedge2` on a strict upper-triangular sum `∑ a < b, f a b • v a ∧ v b`. -/
private lemma pairWedge2_strict_sum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (α : ι → Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (v : ι → FlatLieAlgebra k₀ l₀ m Λ)
    (hdual : ∀ a b, α a (v b) = if b = a then 1 else 0)
    (f : ι → ι → ℝ) {i j : ι} (hij : i < j) :
    pairWedge2 (α i) (α j)
      (∑ a : ι, ∑ b : ι, if a < b then f a b • wedge2 (R := ℝ) (v a) (v b) else 0) = f i j := by
  simp only [map_sum, apply_ite (pairWedge2 (α i) (α j)), map_zero, map_smul, smul_eq_mul,
    pairWedge2_wedge2, hdual]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [hij, ne_of_lt hij, ne_of_gt hij]
    · intro b _ hbj; by_cases hib : i < b <;> simp [hib, hbj, ne_of_lt hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hab : a < b
    · by_cases haj : a = j
      · have hbi : b ≠ i := fun hbi ↦ not_lt.mpr (le_of_lt hij) (haj ▸ hbi ▸ hab)
        subst haj; simp [hab, hai, hbi]
      · simp [hab, hai, haj]
    · simp [hab]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Step 1 of Theorem 4.1: split off a coboundary `adCoboundary r₀` so that
`(ξ - adCoboundary r₀)(s) ⊆ (⋀^2 g)^s`. -/
private lemma step1_sInvariant
    (hrow : ∀ j : Fin m, Λ j ≠ 0) (hnd : IsMultiplicityFreeWeights Λ)
    (ξ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hξ : IsLieOneCocycleWedge2 ξ) :
    ∃ r₀ : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ),
      ∀ i : Fin k₀,
        (ξ - adCoboundary (R := ℝ) r₀) (sVec k₀ l₀ m Λ i) ∈ sInvariantWedge2 k₀ l₀ m Λ := by
  have hcomm : ∀ l r : Fin k₀,
      adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ l) (ξ (sVec k₀ l₀ m Λ r)) =
      adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ r) (ξ (sVec k₀ l₀ m Λ l)) := fun l r ↦ by
    have h := (isLieOneCocycleWedge2_def ξ).mp hξ (sVec k₀ l₀ m Λ l) (sVec k₀ l₀ m Λ r)
    rw [bracket_sVec_sVec, map_zero] at h; exact sub_eq_zero.mp h.symm
  have h_au : ∀ (α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)),
      (∀ l, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0) → ∀ j : Fin m,
      ∃ u v : ℝ, ∀ l : Fin k₀,
        pairWedge2 α (dOddDual k₀ l₀ m Λ j) (ξ (sVec k₀ l₀ m Λ l)) = -Λ j l * v ∧
        pairWedge2 α (dEvenDual k₀ l₀ m Λ j) (ξ (sVec k₀ l₀ m Λ l)) = Λ j l * u := by
    intro α hα j
    refine lem_abelian_cohom_skew_pair (Λ j) (hrow j) _ _ (fun l r ↦ ?_) (fun l r ↦ ?_)
    · have h := congrArg (pairWedge2 α (dOddDual k₀ l₀ m Λ j)) (hcomm l r)
      simp only [pairWedge2_adWedge2, hα, dOddDual_comp_ad_sVec,
        pairWedge2_zero_left, pairWedge2_smul_right, zero_add] at h; linarith
    · have h := congrArg (pairWedge2 α (dEvenDual k₀ l₀ m Λ j)) (hcomm l r)
      simp only [pairWedge2_adWedge2, hα, dEvenDual_comp_ad_sVec,
        pairWedge2_zero_left, pairWedge2_smul_right, zero_add] at h; linarith
  have h_uu : ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → ∀ i j : Fin m, i < j →
      ∃ u v : ℝ, ∀ l : Fin k₀,
        (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) (ξ (sVec k₀ l₀ m Λ l)) +
         ε * pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) (ξ (sVec k₀ l₀ m Λ l))) =
          -(Λ j l - ε * Λ i l) * v ∧
        (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) (ξ (sVec k₀ l₀ m Λ l)) +
         ε * pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i) (ξ (sVec k₀ l₀ m Λ l))) =
          (Λ j l - ε * Λ i l) * u := by
    intro ε hε i j hij
    have hw : (fun l ↦ Λ j l - ε * Λ i l) ≠ 0 := by
      intro h0
      refine hnd i j (ne_of_lt hij) ε hε (funext fun l ↦ ?_)
      have hl := congrFun h0 l; dsimp at hl; simp only [Pi.smul_apply, smul_eq_mul]; linarith
    refine lem_abelian_cohom_skew_pair (fun l ↦ Λ j l - ε * Λ i l) hw _ _
      (fun l r ↦ ?_) (fun l r ↦ ?_)
    · have h1 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j)) (hcomm l r)
      have h2 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hcomm l r)
      simp only [pairWedge2_adWedge2, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge2_smul_left, pairWedge2_smul_right] at h1 h2
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i),
        pairWedge2_swap (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i)] at h1 h2
      rcases hε with rfl | rfl <;> linarith
    · have h1 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)) (hcomm l r)
      have h2 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i)) (hcomm l r)
      simp only [pairWedge2_adWedge2, dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec,
        pairWedge2_smul_left, pairWedge2_smul_right] at h1 h2
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j),
        pairWedge2_swap (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j),
        pairWedge2_swap (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j),
        pairWedge2_swap (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j)] at h2
      rcases hε with rfl | rfl <;> linarith
  choose cU cV hcSpec using fun i j ↦ h_au (sDual k₀ l₀ m Λ i) (sDual_comp_ad_sVec i) j
  choose gU gV hgSpec using fun i j ↦ h_au (zDual k₀ l₀ m Λ i) (zDual_comp_ad_sVec i) j
  choose mSU mSV hmSSpec using fun i j hij ↦ h_uu 1 (Or.inl rfl) i j hij
  choose mAU mAV hmASpec using fun i j hij ↦ h_uu (-1) (Or.inr rfl) i j hij
  let mF : Fin m → Fin m → ℝ := fun i j ↦ if hij : i < j then (mSU i j hij + mAU i j hij) / 2 else 0
  let pF : Fin m → Fin m → ℝ := fun i j ↦ if hij : i < j then (mSU i j hij - mAU i j hij) / 2 else 0
  let nF : Fin m → Fin m → ℝ := fun i j ↦
    if hij : i < j then (mSV i j hij + mAV i j hij) / 2
    else if hji : j < i then (mSV j i hji - mAV j i hji) / 2 else 0
  let r₀ : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
    (∑ i : Fin k₀, ∑ j : Fin m, cU i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j)) +
    (∑ i : Fin k₀, ∑ j : Fin m, cV i j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
    (∑ i : Fin l₀, ∑ j : Fin m, gU i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j)) +
    (∑ i : Fin l₀, ∑ j : Fin m, gV i j • wedge2 (R := ℝ) (zVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
    (∑ i : Fin m, ∑ j : Fin m, if i < j then
      mF i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ j) else 0) +
    (∑ i : Fin m, ∑ j : Fin m, nF i j • wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j)) +
    (∑ i : Fin m, ∑ j : Fin m, if i < j then
      pF i j • wedge2 (R := ℝ) (dEven k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ j) else 0)
  have hzero_ite : ∀ (α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ)) (f : Fin m → Fin m → ℝ)
      (v : Fin m → FlatLieAlgebra k₀ l₀ m Λ),
      (∀ a b, pairWedge2 α β (wedge2 (R := ℝ) (v a) (v b)) = 0) →
      pairWedge2 α β (∑ a : Fin m, ∑ b : Fin m, if a < b then
        f a b • wedge2 (R := ℝ) (v a) (v b) else 0) = 0 := fun α β f v hv ↦ by
    simp only [map_sum, apply_ite (pairWedge2 α β), map_zero, map_smul, hv, smul_zero, ite_self,
      Finset.sum_const_zero]
  have hr₀_c : ∀ i j, pairWedge2 (sDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r₀ = cU i j := fun i j ↦
    by simp [r₀, hzero_ite, Finset.sum_ite_eq']
  have hr₀_e : ∀ i j, pairWedge2 (sDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r₀ = cV i j :=
    fun i j ↦
    by simp [r₀, hzero_ite, Finset.sum_ite_eq']
  have hr₀_g : ∀ i j, pairWedge2 (zDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r₀ = gU i j := fun i j ↦
    by simp [r₀, hzero_ite, Finset.sum_ite_eq']
  have hr₀_h : ∀ i j, pairWedge2 (zDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r₀ = gV i j :=
    fun i j ↦
    by simp [r₀, hzero_ite, Finset.sum_ite_eq']
  have hr₀_n : ∀ i j, pairWedge2 (dOddDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r₀ = nF i j :=
    fun i j ↦ by simp [r₀, hzero_ite, Finset.sum_ite_eq']
  have hr₀_m : ∀ i j (hij : i < j),
      pairWedge2 (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) r₀ =
        (mSU i j hij + mAU i j hij) / 2 := fun i j hij ↦ by
    have h1 := pairWedge2_strict_sum (dOddDual k₀ l₀ m Λ) (dOdd k₀ l₀ m Λ)
      (by intro _ _; simp) mF hij
    have h2 := hzero_ite (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j) pF (dEven k₀ l₀ m Λ)
      (by intro _ _; simp)
    simp only [r₀, map_add, h1, h2]
    simp [mF, hij]
  have hr₀_p : ∀ i j (hij : i < j),
      pairWedge2 (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) r₀ =
        (mSU i j hij - mAU i j hij) / 2 := fun i j hij ↦ by
    have h1 := pairWedge2_strict_sum (dEvenDual k₀ l₀ m Λ) (dEven k₀ l₀ m Λ)
      (by intro _ _; simp) pF hij
    have h2 := hzero_ite (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j) mF (dOdd k₀ l₀ m Λ)
      (by intro _ _; simp)
    simp only [r₀, map_add, h1, h2]
    simp [pF, hij]
  refine ⟨r₀, fun l ↦ mem_sInvariantWedge2_of_coords_zero ?_ ?_ ?_ ?_ ?_⟩
  · intro i j
    simp only [LinearMap.sub_apply, adCoboundary_apply, map_sub, pairWedge2_adWedge2,
      sDual_comp_ad_sVec, dOddDual_comp_ad_sVec, pairWedge2_zero_left, pairWedge2_smul_right,
      zero_add, hr₀_e, (hcSpec i j l).1]; ring
  · intro i j
    simp only [LinearMap.sub_apply, adCoboundary_apply, map_sub, pairWedge2_adWedge2,
      sDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_zero_left, pairWedge2_smul_right,
      zero_add, hr₀_c, (hcSpec i j l).2]; ring
  · intro i j
    simp only [LinearMap.sub_apply, adCoboundary_apply, map_sub, pairWedge2_adWedge2,
      zDual_comp_ad_sVec, dOddDual_comp_ad_sVec, pairWedge2_zero_left, pairWedge2_smul_right,
      zero_add, hr₀_h, (hgSpec i j l).1]; ring
  · intro i j
    simp only [LinearMap.sub_apply, adCoboundary_apply, map_sub, pairWedge2_adWedge2,
      zDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_zero_left, pairWedge2_smul_right,
      zero_add, hr₀_g, (hgSpec i j l).2]; ring
  · intro i j hij
    have hji : ¬(j < i) := not_lt.mpr (le_of_lt hij)
    have hS1 := (hmSSpec i j hij l).1; have hA1 := (hmASpec i j hij l).1
    have hS2 := (hmSSpec i j hij l).2; have hA2 := (hmASpec i j hij l).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [LinearMap.sub_apply, adCoboundary_apply, map_sub, pairWedge2_adWedge2,
        dOddDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right]
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i), hr₀_n, hr₀_n]
      simp only [nF, hij, hji, ↓reduceDIte]; linarith
    · simp only [LinearMap.sub_apply, adCoboundary_apply, map_sub, pairWedge2_adWedge2,
        dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right]
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ i), hr₀_n, hr₀_n]
      simp only [nF, hij, hji, ↓reduceDIte]; linarith
    · simp only [LinearMap.sub_apply, adCoboundary_apply, map_sub, pairWedge2_adWedge2,
        dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
        pairWedge2_smul_right, hr₀_m i j hij, hr₀_p i j hij]; linarith
    · simp only [LinearMap.sub_apply, adCoboundary_apply, map_sub, pairWedge2_adWedge2,
        dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
        pairWedge2_smul_right]
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ j),
        pairWedge2_swap (dEvenDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ j),
        hr₀_m i j hij, hr₀_p i j hij]; linarith

/-- Step 2 of Theorem 4.1: if `R₁` is a `1`-cocycle with `R₁(s) ⊆ (⋀^2 g)^s`, then `R₁(a)` lies
in `(⋀^2 g)^g`. -/
private lemma step2_aInvariant
    (hΛ : IsCharacteristicMatrix Λ) (hnd : IsMultiplicityFreeWeights Λ)
    (R₁ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hR₁ : IsLieOneCocycleWedge2 R₁)
    (hs : ∀ i : Fin k₀, R₁ (sVec k₀ l₀ m Λ i) ∈ sInvariantWedge2 k₀ l₀ m Λ) :
    ∀ x ∈ aSubspace k₀ l₀ m Λ, R₁ x ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  have hinj := charMatrix_mulVec_injective hΛ
  have hs_inv : ∀ i : Fin k₀,
    R₁ (sVec k₀ l₀ m Λ i) ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
    intro i
    have hvan : ∀ α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ),
        (∀ l, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0) →
        (∀ ℓ, α ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ ℓ) = 0) →
        (∀ ℓ, α ∘ₗ LieModule.toEnd ℝ _ _ (dEven k₀ l₀ m Λ ℓ) = 0) →
        ∀ r : Fin k₀, pairWedge2 α (sDual k₀ l₀ m Λ r) (R₁ (sVec k₀ l₀ m Λ i)) = 0 := by
      intro α hαs hαo hαe r
      have hv : Λ.mulVecLin (fun q : Fin k₀ ↦
          pairWedge2 α (sDual k₀ l₀ m Λ q) (R₁ (sVec k₀ l₀ m Λ i))) = Λ.mulVecLin 0 := by
        ext ℓ
        have h1 := congrArg (pairWedge2 α (dEvenDual k₀ l₀ m Λ ℓ))
          ((isLieOneCocycleWedge2_def R₁).mp hR₁ (sVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ ℓ))
        have h2 := congrArg (pairWedge2 α (dOddDual k₀ l₀ m Λ ℓ))
          ((isLieOneCocycleWedge2_def R₁).mp hR₁ (sVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ ℓ))
        simp only [bracket_sVec_dOdd, bracket_sVec_dEven, map_smul, map_sub,
          pairWedge2_adWedge2, hαs, hαo, hαe, dEvenDual_comp_ad_sVec, dOddDual_comp_ad_sVec,
          dEvenDual_comp_ad_dOdd, dOddDual_comp_ad_dEven, ↓reduceIte, pairWedge2_zero_left,
          pairWedge2_smul_right, pairWedge2_neg_right, pairWedge2_sum_right, zero_add,
          smul_eq_mul] at h1 h2
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
          mul_zero, Finset.sum_const_zero]
        linarith
      exact congrFun (hinj hv) r
    exact mem_invariantWedge2_of_sInvariant hΛ hnd (hs i)
      (fun p q ↦ hvan _ (sDual_comp_ad_sVec p) (sDual_comp_ad_dOdd p) (sDual_comp_ad_dEven p) q)
      (fun p q ↦ by
        rw [pairWedge2_swap]
        simp [hvan _ (zDual_comp_ad_sVec q) (zDual_comp_ad_dOdd q) (zDual_comp_ad_dEven q) p])
  have hz_inv : ∀ j : Fin l₀,
    R₁ (zVec k₀ l₀ m Λ j) ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
    intro j; rw [mem_invariantWedge2_iff]; intro x
    have h := (isLieOneCocycleWedge2_def R₁).mp hR₁ x (zVec k₀ l₀ m Λ j)
    have hadz : adWedge2 (R := ℝ) (zVec k₀ l₀ m Λ j) = 0 := by
      apply linearMap_wedge2_ext; intro u v; simp
    rw [bracket_zVec_right, map_zero, hadz, LinearMap.zero_apply, sub_zero] at h; exact h.symm
  intro x hx
  rw [mem_aSubspace_iff, Submodule.mem_sup] at hx
  rcases hx with ⟨s, hs', z, hz', rfl⟩
  rw [map_add]
  refine Submodule.add_mem _ ?_ ?_
  · rw [eq_sum_sVec_of_mem_sSubspace hs', map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ (hs_inv i)
  · rw [eq_sum_zVec_of_mem_zSubspace hz', map_sum]
    exact Submodule.sum_mem _ fun j _ ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ (hz_inv j)

private lemma equivariant_skew_pair_zero {k₀ : ℕ} {w v : Fin k₀ → ℝ} {x₁ x₂ y₁ y₂ : ℝ}
    (h1 : ∀ l, v l * y₁ = -w l * x₂) (h2 : ∀ l, v l * y₂ = w l * x₁)
    (h3 : ∀ l, -v l * x₁ = -w l * y₂) (h4 : ∀ l, -v l * x₂ = w l * y₁)
    (hneP : w ≠ v) (hneN : w ≠ -v) : x₁ = 0 ∧ x₂ = 0 ∧ y₁ = 0 ∧ y₂ = 0 := by
  obtain ⟨l₁, hl₁⟩ : ∃ l, v l + w l ≠ 0 := by
    by_contra h; push Not at h; exact hneN (funext fun l ↦ eq_neg_of_add_eq_zero_right (h l))
  obtain ⟨l₂, hl₂⟩ : ∃ l, v l - w l ≠ 0 := by
    by_contra h; push Not at h; exact hneP (funext fun l ↦ (sub_eq_zero.mp (h l)).symm)
  have hA : x₁ - y₂ = 0 := (mul_eq_zero.mp (show (v l₁ + w l₁) * (x₁ - y₂) = 0 by
    linear_combination -(h2 l₁) - h3 l₁)).resolve_left hl₁
  have hB : x₁ + y₂ = 0 := (mul_eq_zero.mp (show (v l₂ - w l₂) * (x₁ + y₂) = 0 by
    linear_combination h2 l₂ - h3 l₂)).resolve_left hl₂
  have hC : x₂ + y₁ = 0 := (mul_eq_zero.mp (show (v l₁ + w l₁) * (x₂ + y₁) = 0 by
    linear_combination h1 l₁ - h4 l₁)).resolve_left hl₁
  have hD : x₂ - y₁ = 0 := (mul_eq_zero.mp (show (v l₂ - w l₂) * (x₂ - y₁) = 0 by
    linear_combination -(h1 l₂) - h4 l₂)).resolve_left hl₂
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Helper reconstructing a bivector supported strictly on `a ∧ P_ℓ`. -/
private lemma eq_plane_bivector_of_coords_zero
    {r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)} {ℓ : Fin m}
    (ha : ∀ a b, pairWedge2 (sDual k₀ l₀ m Λ a) (sDual k₀ l₀ m Λ b) r = 0)
    (hb : ∀ a b, pairWedge2 (sDual k₀ l₀ m Λ a) (zDual k₀ l₀ m Λ b) r = 0)
    (hf : ∀ a b, pairWedge2 (zDual k₀ l₀ m Λ a) (zDual k₀ l₀ m Λ b) r = 0)
    (hc : ∀ a b, b ≠ ℓ → pairWedge2 (sDual k₀ l₀ m Λ a) (dOddDual k₀ l₀ m Λ b) r = 0)
    (he : ∀ a b, b ≠ ℓ → pairWedge2 (sDual k₀ l₀ m Λ a) (dEvenDual k₀ l₀ m Λ b) r = 0)
    (hg : ∀ a b, b ≠ ℓ → pairWedge2 (zDual k₀ l₀ m Λ a) (dOddDual k₀ l₀ m Λ b) r = 0)
    (hh : ∀ a b, b ≠ ℓ → pairWedge2 (zDual k₀ l₀ m Λ a) (dEvenDual k₀ l₀ m Λ b) r = 0)
    (hm : ∀ a b, a < b → pairWedge2 (dOddDual k₀ l₀ m Λ a) (dOddDual k₀ l₀ m Λ b) r = 0)
    (hp : ∀ a b, a < b → pairWedge2 (dEvenDual k₀ l₀ m Λ a) (dEvenDual k₀ l₀ m Λ b) r = 0)
    (hn : ∀ a b, pairWedge2 (dOddDual k₀ l₀ m Λ a) (dEvenDual k₀ l₀ m Λ b) r = 0) :
    r = wedge2 (R := ℝ) (∑ i : Fin k₀, pairWedge2 (sDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ ℓ) r •
            sVec k₀ l₀ m Λ i) (dOdd k₀ l₀ m Λ ℓ) +
        wedge2 (R := ℝ) (∑ i : Fin k₀, pairWedge2 (sDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ ℓ) r •
            sVec k₀ l₀ m Λ i) (dEven k₀ l₀ m Λ ℓ) +
        wedge2 (R := ℝ) (∑ j : Fin l₀, pairWedge2 (zDual k₀ l₀ m Λ j) (dOddDual k₀ l₀ m Λ ℓ) r •
            zVec k₀ l₀ m Λ j) (dOdd k₀ l₀ m Λ ℓ) +
        wedge2 (R := ℝ) (∑ j : Fin l₀, pairWedge2 (zDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ ℓ) r •
            zVec k₀ l₀ m Λ j) (dEven k₀ l₀ m Λ ℓ) := by
  conv_lhs => rw [← toWedge2_coeffsOfWedge2 r, BivectorCoeffs.toWedge2_def, coeffsOfWedge2_def]
  dsimp only
  have hm0 : ∀ a b, (if a < b then (if a < b then pairWedge2 (dOddDual k₀ l₀ m Λ a)
      (dOddDual k₀ l₀ m Λ b) r else 0) •
      wedge2 (R := ℝ) (dOdd k₀ l₀ m Λ a) (dOdd k₀ l₀ m Λ b) else 0) = 0 := fun a b ↦ by
    by_cases hab : a < b <;> simp [hab, fun h ↦ hm a b h]
  have hp0 : ∀ a b, (if a < b then (if a < b then pairWedge2 (dEvenDual k₀ l₀ m Λ a)
      (dEvenDual k₀ l₀ m Λ b) r else 0) •
      wedge2 (R := ℝ) (dEven k₀ l₀ m Λ a) (dEven k₀ l₀ m Λ b) else 0) = 0 := fun a b ↦ by
    by_cases hab : a < b <;> simp [hab, fun h ↦ hp a b h]
  simp only [ha, hb, hf, hn, hm0, hp0, ite_self, zero_smul, Finset.sum_const_zero, zero_add,
    add_zero, wedge2_sum_left, wedge2_smul_left]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single ℓ
      (fun b _ h ↦ by rw [hc i b h, zero_smul]) (fun h ↦ absurd (Finset.mem_univ ℓ) h)
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single ℓ
      (fun b _ h ↦ by rw [he i b h, zero_smul]) (fun h ↦ absurd (Finset.mem_univ ℓ) h)
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_eq_single ℓ
      (fun b _ h ↦ by rw [hg j b h, zero_smul]) (fun h ↦ absurd (Finset.mem_univ ℓ) h)
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_eq_single ℓ
      (fun b _ h ↦ by rw [hh j b h, zero_smul]) (fun h ↦ absurd (Finset.mem_univ ℓ) h)

/-- Step 3 of Theorem 4.1: under `IsCharacteristicMatrix Λ` and `IsStrictlyNonresonant Λ`, any
`1`-cocycle `R₁` with `R₁(a) ⊆ (⋀^2 g)^g` takes the form `eq:R-expansion` on every plane `P_ℓ`. -/
private lemma step3_planes
    (hΛ : IsCharacteristicMatrix Λ) (hsnr : IsStrictlyNonresonant Λ)
    (R₁ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hR₁ : IsLieOneCocycleWedge2 R₁)
    (haInv : ∀ x ∈ aSubspace k₀ l₀ m Λ, R₁ x ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) :
    ∀ ℓ : Fin m, ∃ X Y Z W : FlatLieAlgebra k₀ l₀ m Λ,
      X ∈ sSubspace k₀ l₀ m Λ ∧ Y ∈ sSubspace k₀ l₀ m Λ ∧
      Z ∈ zSubspace k₀ l₀ m Λ ∧ W ∈ zSubspace k₀ l₀ m Λ ∧
      ∀ u ∈ weightPlane k₀ l₀ m Λ ℓ,
        R₁ u = wedge2 (R := ℝ) X u +
              wedge2 (R := ℝ) Y (planeComplexStruct k₀ l₀ m Λ ℓ u) +
              wedge2 (R := ℝ) Z u +
              wedge2 (R := ℝ) W (planeComplexStruct k₀ l₀ m Λ ℓ u) := by
  have heqO : ∀ (l : Fin k₀) (ℓ : Fin m),
      Λ ℓ l • R₁ (dEven k₀ l₀ m Λ ℓ) = adWedge2 (R :=
        ℝ) (sVec k₀ l₀ m Λ l) (R₁ (dOdd k₀ l₀ m Λ ℓ)) :=
    fun l ℓ ↦ by
      have h := (isLieOneCocycleWedge2_def R₁).mp hR₁ (sVec k₀ l₀ m Λ l) (dOdd k₀ l₀ m Λ ℓ)
      have h0 := (mem_invariantWedge2_iff.mp (haInv _ (sVec_mem_aSubspace l))) (dOdd k₀ l₀ m Λ ℓ)
      rw [bracket_sVec_dOdd, map_smul, h0, sub_zero] at h; exact h
  have heqE : ∀ (l : Fin k₀) (ℓ : Fin m),
      -Λ ℓ l • R₁ (dOdd k₀ l₀ m Λ ℓ) = adWedge2 (R :=
        ℝ) (sVec k₀ l₀ m Λ l) (R₁ (dEven k₀ l₀ m Λ ℓ)) :=
    fun l ℓ ↦ by
      have h := (isLieOneCocycleWedge2_def R₁).mp hR₁ (sVec k₀ l₀ m Λ l) (dEven k₀ l₀ m Λ ℓ)
      have h0 := (mem_invariantWedge2_iff.mp (haInv _ (sVec_mem_aSubspace l))) (dEven k₀ l₀ m Λ ℓ)
      rw [bracket_sVec_dEven, map_smul, h0, sub_zero] at h; exact h
  intro ℓ
  obtain ⟨l₀', hl₀'⟩ := charMatrix_row_nonzero hΛ ℓ
  have htriv : ∀ α β : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ),
      (∀ l, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0) →
      (∀ l, β ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0) →
      pairWedge2 α β (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧ pairWedge2 α β (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0 := by
    intro α β hα hβ
    have h1 := congrArg (pairWedge2 α β) (heqO l₀' ℓ)
    have h2 := congrArg (pairWedge2 α β) (heqE l₀' ℓ)
    simp only [map_smul, smul_eq_mul, pairWedge2_adWedge2, hα, hβ, pairWedge2_zero_left,
      pairWedge2_zero_right, add_zero, neg_mul, neg_eq_zero] at h1 h2
    exact ⟨(mul_eq_zero.mp h2).resolve_left hl₀', (mul_eq_zero.mp h1).resolve_left hl₀'⟩
  have hdiag : ∀ k : Fin m,
      pairWedge2 (dOddDual k₀ l₀ m Λ k) (dEvenDual k₀ l₀ m Λ k) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧
      pairWedge2 (dOddDual k₀ l₀ m Λ k) (dEvenDual k₀ l₀ m Λ k) (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0 := by
    intro k
    have h1 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ k) (dEvenDual k₀ l₀ m Λ k)) (heqO l₀' ℓ)
    have h2 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ k) (dEvenDual k₀ l₀ m Λ k)) (heqE l₀' ℓ)
    simp only [map_smul, smul_eq_mul, pairWedge2_adWedge2, dOddDual_comp_ad_sVec,
      dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right, pairWedge2_self,
      mul_zero, add_zero, neg_mul, neg_eq_zero] at h1 h2
    exact ⟨(mul_eq_zero.mp h2).resolve_left hl₀', (mul_eq_zero.mp h1).resolve_left hl₀'⟩
  have h_au : ∀ α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ),
      (∀ l, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0) → ∀ k : Fin m, k ≠ ℓ →
      pairWedge2 α (dOddDual k₀ l₀ m Λ k) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧
      pairWedge2 α (dEvenDual k₀ l₀ m Λ k) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧
      pairWedge2 α (dOddDual k₀ l₀ m Λ k) (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0 ∧
      pairWedge2 α (dEvenDual k₀ l₀ m Λ k) (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0 := by
    intro α hα k hk
    refine equivariant_skew_pair_zero ?_ ?_ ?_ ?_
      (by simpa [one_smul] using hsnr.1.1 ℓ k hk.symm 1 (Or.inl rfl))
      (by simpa [neg_one_smul] using hsnr.1.1 ℓ k hk.symm (-1) (Or.inr rfl))
    all_goals intro l
    · simpa [map_smul, smul_eq_mul, pairWedge2_adWedge2, hα, dOddDual_comp_ad_sVec,
        pairWedge2_neg_right, pairWedge2_smul_right] using
        congrArg (pairWedge2 α (dOddDual k₀ l₀ m Λ k)) (heqO l ℓ)
    · simpa [map_smul, smul_eq_mul, pairWedge2_adWedge2, hα, dEvenDual_comp_ad_sVec] using
        congrArg (pairWedge2 α (dEvenDual k₀ l₀ m Λ k)) (heqO l ℓ)
    · have h := congrArg (pairWedge2 α (dOddDual k₀ l₀ m Λ k)) (heqE l ℓ)
      simp only [map_smul, smul_eq_mul, pairWedge2_adWedge2, hα, dOddDual_comp_ad_sVec,
        pairWedge2_zero_left, pairWedge2_smul_right, zero_add] at h
      linarith
    · simpa [map_smul, smul_eq_mul, pairWedge2_adWedge2, hα, dEvenDual_comp_ad_sVec] using
        congrArg (pairWedge2 α (dEvenDual k₀ l₀ m Λ k)) (heqE l ℓ)
  have h_au_same : ∀ α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ),
      (∀ l, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ l) = 0) →
      pairWedge2 α (dEvenDual k₀ l₀ m Λ ℓ) (R₁ (dEven k₀ l₀ m Λ ℓ)) =
        pairWedge2 α (dOddDual k₀ l₀ m Λ ℓ) (R₁ (dOdd k₀ l₀ m Λ ℓ)) ∧
      pairWedge2 α (dOddDual k₀ l₀ m Λ ℓ) (R₁ (dEven k₀ l₀ m Λ ℓ)) =
        -pairWedge2 α (dEvenDual k₀ l₀ m Λ ℓ) (R₁ (dOdd k₀ l₀ m Λ ℓ)) := by
    intro α hα
    have h1 := congrArg (pairWedge2 α (dOddDual k₀ l₀ m Λ ℓ)) (heqO l₀' ℓ)
    have h2 := congrArg (pairWedge2 α (dEvenDual k₀ l₀ m Λ ℓ)) (heqO l₀' ℓ)
    simp only [map_smul, smul_eq_mul, pairWedge2_adWedge2, hα, dOddDual_comp_ad_sVec,
      dEvenDual_comp_ad_sVec, pairWedge2_zero_left, pairWedge2_smul_right, zero_add] at h1 h2
    exact ⟨mul_left_cancel₀ hl₀' h2, mul_left_cancel₀ hl₀' (by linarith)⟩
  have h_uu_eps : ∀ (ε : ℝ), (ε = 1 ∨ ε = -1) → ∀ p q : Fin m, p < q →
      (pairWedge2 (dOddDual k₀ l₀ m Λ p) (dOddDual k₀ l₀ m Λ q) (R₁ (dOdd k₀ l₀ m Λ ℓ)) +
       ε * pairWedge2 (dEvenDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dOddDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q) (R₁ (dOdd k₀ l₀ m Λ ℓ)) +
       ε * pairWedge2 (dOddDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ p) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dOddDual k₀ l₀ m Λ p) (dOddDual k₀ l₀ m Λ q) (R₁ (dEven k₀ l₀ m Λ ℓ)) +
       ε * pairWedge2 (dEvenDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q) (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dOddDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q) (R₁ (dEven k₀ l₀ m Λ ℓ)) +
       ε * pairWedge2 (dOddDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ p) (R₁ (dEven k₀ l₀ m Λ ℓ)) =
         0) := by
    intro ε hε p q hpq
    have hne_comb : ∀ (s₁ s₂ : ℝ), (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
        (fun l ↦ s₁ * Λ p l + s₂ * Λ q l) ≠ Λ ℓ := by
      intro s₁ s₂ hs₁ hs₂ heq
      have hvec : Λ ℓ = s₁ • Λ p + s₂ • Λ q := funext fun l ↦ (congrFun heq l).symm
      by_cases hpℓ : p = ℓ
      · subst hpℓ; rcases hs₁ with rfl | rfl
        · refine hΛ.2.1 q (funext fun l ↦ ?_)
          have hl := congrFun hvec l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            one_mul] at hl
          simp only [Pi.zero_apply]; rcases hs₂ with rfl | rfl <;> linarith
        · refine hsnr.2 p q (ne_of_lt hpq) s₂ hs₂ (funext fun l ↦ ?_)
          have hl := congrFun hvec l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢
          rcases hs₂ with rfl | rfl <;> linarith
      · by_cases hqℓ : q = ℓ
        · subst hqℓ; rcases hs₂ with rfl | rfl
          · refine hΛ.2.1 p (funext fun l ↦ ?_)
            have hl := congrFun hvec l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              one_mul] at hl
            simp only [Pi.zero_apply]; rcases hs₁ with rfl | rfl <;> linarith
          · refine hsnr.2 q p (ne_of_gt hpq) s₁ hs₁ (funext fun l ↦ ?_)
            have hl := congrFun hvec l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hl ⊢
            rcases hs₁ with rfl | rfl <;> linarith
        · exact hsnr.1.2 p q ℓ (ne_of_lt hpq) hpℓ hqℓ s₁ s₂
            (hs₁.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl)
            (hs₂.elim (fun h ↦ Or.inr (Or.inr h)) Or.inl) hvec
    have hneP : (fun l ↦ Λ q l - ε * Λ p l) ≠ Λ ℓ := by
      rcases hε with rfl | rfl
      · intro h; exact hne_comb (-1) 1 (Or.inr rfl) (Or.inl rfl)
          (funext fun l ↦ by have := congrFun h l; linarith)
      · intro h; exact hne_comb 1 1 (Or.inl rfl) (Or.inl rfl)
          (funext fun l ↦ by have := congrFun h l; linarith)
    have hneN : (fun l ↦ Λ q l - ε * Λ p l) ≠ -Λ ℓ := by
      rcases hε with rfl | rfl
      · intro h; exact hne_comb 1 (-1) (Or.inl rfl) (Or.inr rfl)
          (funext fun l ↦ by have := congrFun h l; simp only [Pi.neg_apply] at this; linarith)
      · intro h; exact hne_comb (-1) (-1) (Or.inr rfl) (Or.inr rfl)
          (funext fun l ↦ by have := congrFun h l; simp only [Pi.neg_apply] at this; linarith)
    refine equivariant_skew_pair_zero (w := fun l ↦ Λ q l - ε * Λ p l) (v := Λ ℓ)
      ?_ ?_ ?_ ?_ hneP hneN
    · intro l
      have h1 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ p) (dOddDual k₀ l₀ m Λ q)) (heqO l ℓ)
      have h2 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q)) (heqO l ℓ)
      simp only [map_smul, smul_eq_mul, pairWedge2_adWedge2, dOddDual_comp_ad_sVec,
        dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right] at h1 h2
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ p)] at h1 h2
      rcases hε with rfl | rfl <;> linarith
    · intro l
      have h1 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q)) (heqO l ℓ)
      have h2 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ p)) (heqO l ℓ)
      simp only [map_smul, smul_eq_mul, pairWedge2_adWedge2, dOddDual_comp_ad_sVec,
        dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right] at h1 h2
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ p) (dOddDual k₀ l₀ m Λ q),
        pairWedge2_swap (dEvenDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q)] at h2
      rcases hε with rfl | rfl <;> linarith
    · intro l
      have h1 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ p) (dOddDual k₀ l₀ m Λ q)) (heqE l ℓ)
      have h2 := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q)) (heqE l ℓ)
      simp only [map_smul, smul_eq_mul, pairWedge2_adWedge2, dOddDual_comp_ad_sVec,
        dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right] at h1 h2
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ p)] at h1 h2
      rcases hε with rfl | rfl <;> linarith
    · intro l
      have h1 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q)) (heqE l ℓ)
      have h2 := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ p)) (heqE l ℓ)
      simp only [map_smul, smul_eq_mul, pairWedge2_adWedge2, dOddDual_comp_ad_sVec,
        dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right] at h1 h2
      rw [pairWedge2_swap (dOddDual k₀ l₀ m Λ p) (dOddDual k₀ l₀ m Λ q),
        pairWedge2_swap (dEvenDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q)] at h2
      rcases hε with rfl | rfl <;> linarith
  have h_uu : ∀ p q : Fin m, p < q →
      (pairWedge2 (dOddDual k₀ l₀ m Λ p) (dOddDual k₀ l₀ m Λ q) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dEvenDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dOddDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dOddDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ p) (R₁ (dOdd k₀ l₀ m Λ ℓ)) = 0) ∧
      (pairWedge2 (dOddDual k₀ l₀ m Λ p) (dOddDual k₀ l₀ m Λ q) (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dEvenDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q) (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dOddDual k₀ l₀ m Λ p) (dEvenDual k₀ l₀ m Λ q) (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0 ∧
       pairWedge2 (dOddDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ p) (R₁ (dEven k₀ l₀ m Λ ℓ)) = 0) :=
    fun p q hpq ↦ by
      have hP := h_uu_eps 1 (Or.inl rfl) p q hpq; have hN := h_uu_eps (-1) (Or.inr rfl) p q hpq
      exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩,
             ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
  let X : FlatLieAlgebra k₀ l₀ m Λ :=
    ∑ i : Fin k₀, pairWedge2 (sDual k₀ l₀ m Λ i) (dOddDual k₀ l₀ m Λ ℓ) (R₁ (dOdd k₀ l₀ m Λ ℓ)) •
      sVec k₀ l₀ m Λ i
  let Y : FlatLieAlgebra k₀ l₀ m Λ :=
    ∑ i : Fin k₀, pairWedge2 (sDual k₀ l₀ m Λ i) (dEvenDual k₀ l₀ m Λ ℓ) (R₁ (dOdd k₀ l₀ m Λ ℓ)) •
      sVec k₀ l₀ m Λ i
  let Z : FlatLieAlgebra k₀ l₀ m Λ :=
    ∑ j : Fin l₀, pairWedge2 (zDual k₀ l₀ m Λ j) (dOddDual k₀ l₀ m Λ ℓ) (R₁ (dOdd k₀ l₀ m Λ ℓ)) •
      zVec k₀ l₀ m Λ j
  let W : FlatLieAlgebra k₀ l₀ m Λ :=
    ∑ j : Fin l₀, pairWedge2 (zDual k₀ l₀ m Λ j) (dEvenDual k₀ l₀ m Λ ℓ) (R₁ (dOdd k₀ l₀ m Λ ℓ)) •
      zVec k₀ l₀ m Λ j
  have hR_odd : R₁ (dOdd k₀ l₀ m Λ ℓ) =
      wedge2 (R := ℝ) X (dOdd k₀ l₀ m Λ ℓ) + wedge2 (R := ℝ) Y (dEven k₀ l₀ m Λ ℓ) +
      wedge2 (R := ℝ) Z (dOdd k₀ l₀ m Λ ℓ) + wedge2 (R := ℝ) W (dEven k₀ l₀ m Λ ℓ) :=
    eq_plane_bivector_of_coords_zero
      (fun a b ↦ (htriv _ _ (sDual_comp_ad_sVec a) (sDual_comp_ad_sVec b)).1)
      (fun a b ↦ (htriv _ _ (sDual_comp_ad_sVec a) (zDual_comp_ad_sVec b)).1)
      (fun a b ↦ (htriv _ _ (zDual_comp_ad_sVec a) (zDual_comp_ad_sVec b)).1)
      (fun a b hb ↦ (h_au _ (sDual_comp_ad_sVec a) b hb).1)
      (fun a b hb ↦ (h_au _ (sDual_comp_ad_sVec a) b hb).2.1)
      (fun a b hb ↦ (h_au _ (zDual_comp_ad_sVec a) b hb).1)
      (fun a b hb ↦ (h_au _ (zDual_comp_ad_sVec a) b hb).2.1)
      (fun a b hab ↦ (h_uu a b hab).1.1) (fun a b hab ↦ (h_uu a b hab).1.2.1)
      (fun a b ↦ by
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact (h_uu a b hab).1.2.2.1
        · exact (hdiag a).1
        · exact (h_uu b a hba).1.2.2.2)
  have hR_even : R₁ (dEven k₀ l₀ m Λ ℓ) =
      wedge2 (R := ℝ) X (dEven k₀ l₀ m Λ ℓ) + wedge2 (R := ℝ) Y (-dOdd k₀ l₀ m Λ ℓ) +
      wedge2 (R := ℝ) Z (dEven k₀ l₀ m Λ ℓ) + wedge2 (R := ℝ) W (-dOdd k₀ l₀ m Λ ℓ) := by
    have h0 := eq_plane_bivector_of_coords_zero (r := R₁ (dEven k₀ l₀ m Λ ℓ)) (ℓ := ℓ)
      (fun a b ↦ (htriv _ _ (sDual_comp_ad_sVec a) (sDual_comp_ad_sVec b)).2)
      (fun a b ↦ (htriv _ _ (sDual_comp_ad_sVec a) (zDual_comp_ad_sVec b)).2)
      (fun a b ↦ (htriv _ _ (zDual_comp_ad_sVec a) (zDual_comp_ad_sVec b)).2)
      (fun a b hb ↦ (h_au _ (sDual_comp_ad_sVec a) b hb).2.2.1)
      (fun a b hb ↦ (h_au _ (sDual_comp_ad_sVec a) b hb).2.2.2)
      (fun a b hb ↦ (h_au _ (zDual_comp_ad_sVec a) b hb).2.2.1)
      (fun a b hb ↦ (h_au _ (zDual_comp_ad_sVec a) b hb).2.2.2)
      (fun a b hab ↦ (h_uu a b hab).2.1) (fun a b hab ↦ (h_uu a b hab).2.2.1)
      (fun a b ↦ by
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact (h_uu a b hab).2.2.2.1
        · exact (hdiag a).2
        · exact (h_uu b a hba).2.2.2.2)
    rw [h0]
    simp only [fun i ↦ (h_au_same _ (sDual_comp_ad_sVec i)).1,
      fun i ↦ (h_au_same _ (sDual_comp_ad_sVec i)).2,
      fun j ↦ (h_au_same _ (zDual_comp_ad_sVec j)).1,
      fun j ↦ (h_au_same _ (zDual_comp_ad_sVec j)).2, neg_smul, Finset.sum_neg_distrib,
      wedge2_neg_left, wedge2_neg_right]
    change -wedge2 Y (dOdd k₀ l₀ m Λ ℓ) + wedge2 X (dEven k₀ l₀ m Λ ℓ) +
        -wedge2 W (dOdd k₀ l₀ m Λ ℓ) + wedge2 Z (dEven k₀ l₀ m Λ ℓ) =
      wedge2 X (dEven k₀ l₀ m Λ ℓ) + -wedge2 Y (dOdd k₀ l₀ m Λ ℓ) +
        wedge2 Z (dEven k₀ l₀ m Λ ℓ) + -wedge2 W (dOdd k₀ l₀ m Λ ℓ)
    abel
  refine ⟨X, Y, Z, W,
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (sVec_mem_sSubspace i),
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (sVec_mem_sSubspace i),
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (zVec_mem_zSubspace j),
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (zVec_mem_zSubspace j),
    fun u hu ↦ ?_⟩
  refine Submodule.span_induction ?_
    (by rw [map_zero, map_zero, wedge2_zero_right, wedge2_zero_right, wedge2_zero_right,
          wedge2_zero_right, add_zero, add_zero, add_zero])
    (fun a b _ _ ha hb ↦ by
      rw [map_add, map_add, ha, hb, wedge2_add_right, wedge2_add_right, wedge2_add_right,
        wedge2_add_right]; abel)
    (fun c a _ ha ↦ by
      rw [map_smul, map_smul, ha, smul_add, smul_add, smul_add, wedge2_smul_right,
        wedge2_smul_right, wedge2_smul_right, wedge2_smul_right]) hu
  rintro x (rfl | rfl)
  · simpa using hR_odd
  · simpa using hR_even

/-- Step 4 of Theorem 4.1: absorb all `Y_ℓ` (`ℓ : Fin m`) and the first `k₀` terms `W_i` into a
coboundary `adCoboundary (r₁ + r₂)` with `r₁ ∈ ⋀^2 s` and `r₂ ∈ s ∧ z`. -/
private lemma step4_absorb_J
    (hΛ : IsCharacteristicMatrix Λ)
    (R₁ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hR₁ : IsNormalizedCocycle R₁) :
    ∃ r₁₂ : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ),
      IsJNormalizedCocycle hΛ.1 (R₁ - adCoboundary (R := ℝ) r₁₂) := by
  rcases hΛ with ⟨hkm, _, _, hlinRows⟩
  choose X Y Z W hX hY hZ hW hEq using hR₁.2.2
  have hbr_z : ∀ z ∈ zSubspace k₀ l₀ m Λ, ∀ v : FlatLieAlgebra k₀ l₀ m Λ, ⁅v, z⁆ = 0 :=
    fun z hz v ↦ by
      rw [eq_sum_zVec_of_mem_zSubspace hz, lie_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [lie_smul, bracket_zVec_right, smul_zero]
  have hskew : ∀ k ℓ : Fin m,
      weightFunctional Λ k (Y ℓ) + weightFunctional Λ ℓ (Y k) = 0 := by
    intro k ℓ
    by_cases hkl : k = ℓ
    · subst hkl
      have h0 := (isLieOneCocycleWedge2_def R₁).mp hR₁.1 (dOdd k₀ l₀ m Λ k) (dEven k₀ l₀ m Λ k)
      rw [bracket_dOdd_dEven, map_zero,
        hEq k _ (dOdd_mem_weightPlane k), hEq k _ (dEven_mem_weightPlane k)] at h0
      have hp := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ k) (dEvenDual k₀ l₀ m Λ k)) h0
      have hbr_s : ∀ s ∈ sSubspace k₀ l₀ m Λ, ∀ v ∈ weightPlane k₀ l₀ m Λ k,
          ⁅v, s⁆ = -weightFunctional Λ k s • planeComplexStruct k₀ l₀ m Λ k v :=
        fun s hs v hv ↦ by rw [← lie_skew, bracket_s_weightPlane k hs hv, neg_smul]
      simp only [planeComplexStruct_dOdd, planeComplexStruct_dEven, ↓reduceIte, map_zero,
        map_sub, map_add, adWedge2_wedge2, hbr_s _ (hX k) _ (dOdd_mem_weightPlane k),
        hbr_s _ (hY k) _ (dOdd_mem_weightPlane k), hbr_s _ (hX k) _ (dEven_mem_weightPlane k),
        hbr_s _ (hY k) _ (dEven_mem_weightPlane k), hbr_z _ (hZ k), hbr_z _ (hW k),
        bracket_dOdd_dOdd, bracket_dEven_dEven, bracket_dOdd_dEven,
        show ⁅dEven k₀ l₀ m Λ k, dOdd k₀ l₀ m Λ k⁆ = 0 by
          rw [← lie_skew, bracket_dOdd_dEven, neg_zero],
        wedge2_neg_right, wedge2_zero_left, wedge2_zero_right, wedge2_smul_left,
        wedge2_neg_left, wedge2_self, smul_zero, add_zero, zero_add, neg_zero, map_neg,
        map_smul, pairWedge2_wedge2, dOddDual_apply, dEvenDual_apply, dOdd_apply, dEven_apply,
        Sum.inr.injEq, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_false,
        smul_eq_mul] at hp
      linarith
    · have h0 := (isLieOneCocycleWedge2_def R₁).mp hR₁.1 (dOdd k₀ l₀ m Λ k) (dOdd k₀ l₀ m Λ ℓ)
      rw [bracket_dOdd_dOdd, map_zero,
        hEq k _ (dOdd_mem_weightPlane k), hEq ℓ _ (dOdd_mem_weightPlane ℓ)] at h0
      have hp := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ k) (dEvenDual k₀ l₀ m Λ ℓ)) h0
      have hbr_s : ∀ s ∈ sSubspace k₀ l₀ m Λ, ∀ j : Fin m,
          ⁅dOdd k₀ l₀ m Λ j, s⁆ = -weightFunctional Λ j s • dEven k₀ l₀ m Λ j :=
        fun s hs j ↦ by
          rw [← lie_skew, bracket_s_weightPlane j hs (dOdd_mem_weightPlane j)]
          simp [neg_smul]
      simp only [planeComplexStruct_dOdd, ↓reduceIte, map_zero, map_sub, map_add,
        adWedge2_wedge2, hbr_s _ (hX k), hbr_s _ (hY k), hbr_s _ (hX ℓ), hbr_s _ (hY ℓ),
        hbr_z _ (hZ k), hbr_z _ (hW k), hbr_z _ (hZ ℓ), hbr_z _ (hW ℓ),
        bracket_dOdd_dOdd, bracket_dOdd_dEven, wedge2_zero_left, wedge2_zero_right,
        wedge2_smul_left, add_zero, zero_add, map_smul, pairWedge2_wedge2, dEvenDual_apply,
        dOdd_apply, dEven_apply, Sum.inr.injEq, Prod.mk.injEq, Fin.isValue, zero_ne_one,
        and_false, and_true, hkl, Ne.symm hkl, ↓reduceIte, mul_zero, zero_mul, sub_zero, zero_sub,
        smul_eq_mul] at hp
      linarith
  let Λ₀ : Matrix (Fin k₀) (Fin k₀) ℝ := Matrix.of fun i p ↦ Λ (Fin.castLE hkm i) p
  have hunit : IsUnit Λ₀ := Matrix.linearIndependent_row_iff_isUnit.mp hlinRows
  have hdet : IsUnit Λ₀.det := (Matrix.isUnit_iff_isUnit_det Λ₀).mp hunit
  let M : Matrix (Fin k₀) (Fin k₀) ℝ := Λ₀⁻¹
  have hMΛ : M * Λ₀ = 1 := Matrix.nonsing_inv_mul Λ₀ hdet
  have hΛM : Λ₀ * M = 1 := Matrix.mul_nonsing_inv Λ₀ hdet
  let Y₀ : Matrix (Fin k₀) (Fin k₀) ℝ := Matrix.of fun i q ↦ (Y (Fin.castLE hkm i)) (Sum.inl q)
  let A : Matrix (Fin k₀) (Fin k₀) ℝ := M * Y₀
  have hΛ₀Y₀ : Λ₀ * Y₀.transpose + Y₀ * Λ₀.transpose = 0 := by
    ext i j; have h := hskew (Fin.castLE hkm i) (Fin.castLE hkm j)
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
      weightFunctional_apply] at h ⊢; simpa [Λ₀, Y₀, mul_comm] using h
  have hAskew : A.transpose = -A := by
    have h1 : M * (Λ₀ * Y₀.transpose + Y₀ * Λ₀.transpose) * M.transpose = 0 := by
      rw [hΛ₀Y₀, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc M Λ₀, hMΛ, Matrix.one_mul,
      Matrix.mul_assoc M (Y₀ * Λ₀.transpose), Matrix.mul_assoc Y₀, ← Matrix.transpose_mul M Λ₀,
      hMΛ, Matrix.transpose_one, Matrix.mul_one, ← Matrix.transpose_mul M Y₀] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have hΛA : ∀ (ℓ : Fin m) (q : Fin k₀), ∑ p : Fin k₀, Λ ℓ p * A p q = (Y ℓ) (Sum.inl q) := by
    intro ℓ q
    have hker : Λ₀.mulVec (fun r ↦ (∑ p : Fin k₀, Λ ℓ p * A p r) - (Y ℓ) (Sum.inl r)) = 0 := by
      ext j; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
      have hΛ₀A : Λ₀ * A = Y₀ := by dsimp only [A]; rw [← Matrix.mul_assoc, hΛM, Matrix.one_mul]
      have h1 : ∑ r : Fin k₀, Λ₀ j r * (∑ p : Fin k₀, Λ ℓ p * A p r) =
          ∑ p : Fin k₀, Λ ℓ p * (∑ r : Fin k₀, Λ₀ j r * A p r) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
      have h2 : ∀ p, ∑ r : Fin k₀, Λ₀ j r * A p r = -(Y₀ j p) := fun p ↦ by
        have := congrFun (congrFun hΛ₀A j) p; simp only [Matrix.mul_apply] at this
        have hsq : ∀ r, A p r = -A r p := fun r ↦ by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hAskew r) p
        simp_rw [hsq, mul_neg, Finset.sum_neg_distrib, neg_inj]; exact this
      have h3 := hskew (Fin.castLE hkm j) ℓ; simp only [weightFunctional_apply] at h3
      rw [h1]; simp_rw [h2, mul_neg]; rw [Finset.sum_neg_distrib]
      simp only [Λ₀, Y₀, Matrix.of_apply]; linarith
    have h0 := congrFun
      ((Matrix.mulVec_injective_iff_isUnit.mpr hunit) (hker.trans (Matrix.mulVec_zero Λ₀).symm)) q
    exact sub_eq_zero.mp h0
  let W₀ : Matrix (Fin k₀) (Fin l₀) ℝ :=
    Matrix.of fun i j ↦ (W (Fin.castLE hkm i)) (Sum.inr (Sum.inl j))
  let B : Matrix (Fin k₀) (Fin l₀) ℝ := M * W₀
  let r₁ : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
    ∑ p : Fin k₀, ∑ q : Fin k₀, ((1 / 2 : ℝ) * A p q) •
      wedge2 (R := ℝ) (sVec k₀ l₀ m Λ p) (sVec k₀ l₀ m Λ q)
  let r₂ : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) :=
    ∑ p : Fin k₀, ∑ j : Fin l₀, B p j • wedge2 (R := ℝ) (sVec k₀ l₀ m Λ p) (zVec k₀ l₀ m Λ j)
  let r₁₂ := r₁ + r₂
  have had_r₁₂_a : ∀ x ∈ aSubspace k₀ l₀ m Λ, adWedge2 (R := ℝ) x r₁₂ = 0 := fun x hx ↦ by
    simp only [r₁₂, r₁, r₂, map_add, map_sum, map_smul, adWedge2_wedge2,
      bracket_eq_zero_of_mem_aSubspace hx (sVec_mem_aSubspace _),
      bracket_eq_zero_of_mem_aSubspace hx (zVec_mem_aSubspace _),
      wedge2_zero_left, wedge2_zero_right, add_zero, smul_zero, Finset.sum_const_zero]
  have had_r₁_u : ∀ (ℓ : Fin m) (u : FlatLieAlgebra k₀ l₀ m Λ), u ∈ weightPlane k₀ l₀ m Λ ℓ →
      adWedge2 (R := ℝ) u r₁ = wedge2 (R := ℝ) (Y ℓ) (planeComplexStruct k₀ l₀ m Λ ℓ u) := by
    intro ℓ u hu
    have hbr : ∀ p : Fin k₀,
        ⁅u, sVec k₀ l₀ m Λ p⁆ = -Λ ℓ p • planeComplexStruct k₀ l₀ m Λ ℓ u := fun p ↦ by
      rw [← lie_skew, bracket_s_weightPlane ℓ (sVec_mem_sSubspace p) hu,
        weightFunctional_sVec, neg_smul]
    simp only [r₁, map_sum, map_smul, adWedge2_wedge2, hbr, neg_smul, wedge2_neg_left,
      wedge2_neg_right, wedge2_smul_left, wedge2_smul_right, smul_add, Finset.sum_add_distrib]
    have ht1 : (∑ p : Fin k₀, ∑ q : Fin k₀, ((1 / 2 : ℝ) * A p q) • -(Λ ℓ p •
        wedge2 (R := ℝ) (planeComplexStruct k₀ l₀ m Λ ℓ u) (sVec k₀ l₀ m Λ q))) =
        ∑ q : Fin k₀, ((1 / 2 : ℝ) * (Y ℓ) (Sum.inl q)) •
          wedge2 (R := ℝ) (sVec k₀ l₀ m Λ q) (planeComplexStruct k₀ l₀ m Λ ℓ u) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [wedge2_swap (sVec k₀ l₀ m Λ q) (planeComplexStruct k₀ l₀ m Λ ℓ u),
        smul_neg, neg_neg, smul_smul, ← Finset.sum_smul]
      congr 1; rw [← hΛA ℓ q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have ht2 : (∑ p : Fin k₀, ∑ q : Fin k₀, ((1 / 2 : ℝ) * A p q) • -(Λ ℓ q •
        wedge2 (R := ℝ) (sVec k₀ l₀ m Λ p) (planeComplexStruct k₀ l₀ m Λ ℓ u))) =
        ∑ p : Fin k₀, ((1 / 2 : ℝ) * (Y ℓ) (Sum.inl p)) •
          wedge2 (R := ℝ) (sVec k₀ l₀ m Λ p) (planeComplexStruct k₀ l₀ m Λ ℓ u) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp_rw [smul_neg, ← neg_smul, smul_smul, ← Finset.sum_smul]
      congr 1; rw [← hΛA ℓ p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hsq : A p q = -A q p := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hAskew q) p
      rw [hsq]; ring
    rw [ht1, ht2, ← Finset.sum_add_distrib]
    conv_rhs => rw [eq_sum_sVec_of_mem_sSubspace (hY ℓ), wedge2_sum_left]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← add_smul, wedge2_smul_left]; congr 1; ring
  let W' : Fin m → FlatLieAlgebra k₀ l₀ m Λ := fun ℓ ↦
    W ℓ - ∑ j : Fin l₀, (∑ p : Fin k₀, Λ ℓ p * B p j) • zVec k₀ l₀ m Λ j
  have had_r₂_u : ∀ (ℓ : Fin m) (u : FlatLieAlgebra k₀ l₀ m Λ), u ∈ weightPlane k₀ l₀ m Λ ℓ →
      adWedge2 (R := ℝ) u r₂ =
        wedge2 (R := ℝ) (∑ j : Fin l₀, (∑ p : Fin k₀, Λ ℓ p * B p j) • zVec k₀ l₀ m Λ j)
          (planeComplexStruct k₀ l₀ m Λ ℓ u) := fun ℓ u hu ↦ by
    have hbr : ∀ p : Fin k₀,
        ⁅u, sVec k₀ l₀ m Λ p⁆ = -Λ ℓ p • planeComplexStruct k₀ l₀ m Λ ℓ u := fun p ↦ by
      rw [← lie_skew, bracket_s_weightPlane ℓ (sVec_mem_sSubspace p) hu,
        weightFunctional_sVec, neg_smul]
    simp only [r₂, map_sum, map_smul, adWedge2_wedge2, hbr, bracket_zVec_right,
      wedge2_zero_right, add_zero, neg_smul, wedge2_neg_left, wedge2_smul_left, wedge2_sum_left]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [wedge2_swap (zVec k₀ l₀ m Λ j) (planeComplexStruct k₀ l₀ m Λ ℓ u),
      smul_neg, neg_neg, smul_smul, ← Finset.sum_smul]
    congr 1; exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
  refine ⟨r₁₂, isLieOneCocycleWedge2_sub hR₁.1 (isLieOneCocycleWedge2_adCoboundary r₁₂), ?_, ?_⟩
  · intro x hx
    simp only [LinearMap.sub_apply, adCoboundary_apply, had_r₁₂_a x hx,
      sub_zero]; exact hR₁.2.1 x hx
  · intro ℓ
    refine ⟨X ℓ, Z ℓ, W' ℓ, hX ℓ, hZ ℓ,
      Submodule.sub_mem _ (hW ℓ) (Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (zVec_mem_zSubspace j)), ?_, ?_⟩
    · rintro ⟨i, rfl⟩; dsimp only [W']; rw [sub_eq_zero]
      conv_lhs => rw [eq_sum_zVec_of_mem_zSubspace (hW (Fin.castLE hkm i))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      have hΛB : Λ₀ * B = W₀ := by dsimp only [B]; rw [← Matrix.mul_assoc, hΛM, Matrix.one_mul]
      simpa [Matrix.mul_apply, Λ₀, W₀] using (congrFun (congrFun hΛB i) j).symm
    · intro u hu
      rw [LinearMap.sub_apply, adCoboundary_apply, show r₁₂ = r₁ + r₂ from rfl, map_add,
        hEq ℓ u hu, had_r₁_u ℓ u hu, had_r₂_u ℓ u hu]
      dsimp only [W']
      rw [sub_eq_add_neg (W ℓ), wedge2_add_left, wedge2_neg_left]
      abel

/-- Existence half of **Theorem 4.1** (`thm:cocycle-normal-form`). -/
theorem thm_cocycle_normal_form_exists
    (hΛ : IsCharacteristicMatrix Λ) (hsnr : IsStrictlyNonresonant Λ)
    (ξ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hξ : IsLieOneCocycleWedge2 ξ) :
    ∃ (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
      (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)),
      ξ = adCoboundary (R := ℝ) r + R ∧ IsJNormalizedCocycle hΛ.1 R := by
  obtain ⟨r₀, hr₀⟩ := step1_sInvariant hΛ.2.1 hsnr.1.1 ξ hξ
  let R₁ := ξ - adCoboundary (R := ℝ) r₀
  have hR₁_coc : IsLieOneCocycleWedge2 R₁ :=
    isLieOneCocycleWedge2_sub hξ (isLieOneCocycleWedge2_adCoboundary r₀)
  have hR₁_a := step2_aInvariant hΛ hsnr.1.1 R₁ hR₁_coc hr₀
  obtain ⟨r₁₂, hR⟩ := step4_absorb_J hΛ R₁ ⟨hR₁_coc, hR₁_a, step3_planes hΛ hsnr R₁ hR₁_coc hR₁_a⟩
  refine ⟨r₀ + r₁₂, R₁ - adCoboundary (R := ℝ) r₁₂, ?_, hR⟩
  refine LinearMap.ext fun x ↦ ?_
  simp only [R₁, LinearMap.add_apply, LinearMap.sub_apply, adCoboundary_apply, map_add]; abel

/-- Uniqueness half of **Theorem 4.1** (`thm:cocycle-normal-form`): under
`IsCharacteristicMatrix Λ` and `IsMultiplicityFreeWeights Λ`, any two `J_ℓ`-normalized
decompositions agree on `R` and differ on `r` by a `g`-invariant bivector. -/
theorem thm_cocycle_normal_form_unique
    (hΛ : IsCharacteristicMatrix Λ) (hnd : IsMultiplicityFreeWeights Λ)
    {ξ R R' : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    {r r' : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (h1 : ξ = adCoboundary (R := ℝ) r + R) (h2 : ξ = adCoboundary (R := ℝ) r' + R')
    (hR : IsJNormalizedCocycle hΛ.1 R) (hR' : IsJNormalizedCocycle hΛ.1 R') :
    R = R' ∧ r - r' ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  let δ := r - r'
  have hδ_eq : ∀ x : FlatLieAlgebra k₀ l₀ m Λ, adWedge2 (R := ℝ) x δ = R' x - R x := fun x ↦ by
    have hx := congrArg (fun f : _ →ₗ[ℝ] _ ↦ f x) (h1.symm.trans h2)
    simp only [LinearMap.add_apply, adCoboundary_apply] at hx
    rw [map_sub]; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (R' x)]; exact hx)
  have hδ_s : δ ∈ sInvariantWedge2 k₀ l₀ m Λ := by
    rw [mem_sInvariantWedge2_iff]; intro i
    have hinv : adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) δ ∈
        invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
      rw [hδ_eq]
      exact Submodule.sub_mem _ (hR'.2.1 _ (sVec_mem_aSubspace i)) (hR.2.1 _ (sVec_mem_aSubspace i))
    rw [lemma_invariantWedge2_nondegenerate hΛ hnd] at hinv
    simp only [coeffsOfWedge2_def] at hinv
    rw [wedge2_eq_iff_coeffsOfWedge2_eq, coeffsOfWedge2_def, coeffsOfWedge2_def]
    ext a b <;> dsimp only <;> rw [map_zero]
    · by_cases hab : a < b <;> simp [hab, pairWedge2_adWedge2]
    · simp [pairWedge2_adWedge2]
    · exact hinv.2.2.1 a b
    · exact hinv.2.2.2.1 a b
    · by_cases hab : a < b <;> simp [hab, pairWedge2_adWedge2]
    · exact hinv.2.2.2.2.1 a b
    · exact hinv.2.2.2.2.2.1 a b
    · by_cases hab : a < b
      · simpa [hab] using (hinv.2.2.2.2.2.2 a b hab).1
      · simp [hab]
    · rcases lt_trichotomy a b with hab | rfl | hab
      · exact (hinv.2.2.2.2.2.2 a b hab).2.2.1
      · simp [pairWedge2_adWedge2]
      · exact (hinv.2.2.2.2.2.2 b a hab).2.2.2
    · by_cases hab : a < b
      · simpa [hab] using (hinv.2.2.2.2.2.2 a b hab).2.1
      · simp [hab]
  let Λ₀ : Matrix (Fin k₀) (Fin k₀) ℝ := Matrix.of fun i p ↦ Λ (Fin.castLE hΛ.1 i) p
  have hΛ₀_unit : IsUnit Λ₀ := Matrix.linearIndependent_row_iff_isUnit.mp hΛ.2.2.2
  have hδ_a : ∀ p q : Fin k₀, pairWedge2 (sDual k₀ l₀ m Λ p) (sDual k₀ l₀ m Λ q) δ = 0 := by
    intro p q
    have hmul : Λ₀.mulVec (fun t ↦ pairWedge2 (sDual k₀ l₀ m Λ t) (sDual k₀ l₀ m Λ q) δ) =
        Λ₀.mulVec 0 := by
      ext i; let ℓ := Fin.castLE hΛ.1 i
      obtain ⟨X, Z, W, hX, hZ, hW, _, hEq⟩ := hR.2.2 ℓ
      obtain ⟨X', Z', W', hX', hZ', hW', _, hEq'⟩ := hR'.2.2 ℓ
      have hp := congrArg (pairWedge2 (sDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ ℓ))
        (hδ_eq (dOdd k₀ l₀ m Λ ℓ))
      rw [hEq _ (dOdd_mem_weightPlane ℓ), hEq' _ (dOdd_mem_weightPlane ℓ),
        pairWedge2_adWedge2] at hp
      have hX1 : X (Sum.inr (Sum.inr (ℓ, 1))) = 0 := sSubspace_apply_not_inl hX _ (by simp)
      have hX'1 : X' (Sum.inr (Sum.inr (ℓ, 1))) = 0 := sSubspace_apply_not_inl hX' _ (by simp)
      have hZq : Z (Sum.inl q) = 0 := zSubspace_apply_not_z hZ _ (by simp)
      have hZ'q : Z' (Sum.inl q) = 0 := zSubspace_apply_not_z hZ' _ (by simp)
      have hWq : W (Sum.inl q) = 0 := zSubspace_apply_not_z hW _ (by simp)
      have hW'q : W' (Sum.inl q) = 0 := zSubspace_apply_not_z hW' _ (by simp)
      simp only [sDual_comp_ad_dOdd, dEvenDual_comp_ad_dOdd, ↓reduceIte, pairWedge2_zero_left,
        pairWedge2_neg_right, pairWedge2_sum_right, pairWedge2_smul_right, zero_add,
        planeComplexStruct_dOdd, map_sub, map_add, pairWedge2_wedge2, sDual_apply,
        dEvenDual_apply, dOdd_apply, dEven_apply, Sum.inr.injEq, Prod.mk.injEq, Fin.isValue,
        zero_ne_one, and_false, reduceCtorEq, hX1, hX'1, hZq, hZ'q, hWq, hW'q, mul_zero,
        zero_mul, sub_self, add_zero] at hp
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Λ₀, Matrix.of_apply, mul_zero,
        Finset.sum_const_zero]
      have hp' := neg_eq_zero.mp hp
      have hsum : ∑ t : Fin k₀, Λ ℓ t * pairWedge2 (sDual k₀ l₀ m Λ t) (sDual k₀ l₀ m Λ q) δ =
          -(∑ t : Fin k₀, Λ ℓ t * pairWedge2 (sDual k₀ l₀ m Λ q) (sDual k₀ l₀ m Λ t) δ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [pairWedge2_swap (sDual k₀ l₀ m Λ q) (sDual k₀ l₀ m Λ t)]; ring
      rw [hsum, hp', neg_zero]
    exact congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr hΛ₀_unit) hmul) p
  have hδ_b : ∀ p : Fin k₀, ∀ q : Fin l₀,
      pairWedge2 (sDual k₀ l₀ m Λ p) (zDual k₀ l₀ m Λ q) δ = 0 := by
    intro p q
    have hmul : Λ₀.mulVec (fun t ↦ pairWedge2 (sDual k₀ l₀ m Λ t) (zDual k₀ l₀ m Λ q) δ) =
        Λ₀.mulVec 0 := by
      ext i; let ℓ := Fin.castLE hΛ.1 i
      obtain ⟨X, Z, W, hX, hZ, _, hW0, hEq⟩ := hR.2.2 ℓ
      obtain ⟨X', Z', W', hX', hZ', _, hW0', hEq'⟩ := hR'.2.2 ℓ
      have hp := congrArg (pairWedge2 (zDual k₀ l₀ m Λ q) (dEvenDual k₀ l₀ m Λ ℓ))
        (hδ_eq (dOdd k₀ l₀ m Λ ℓ))
      rw [hEq _ (dOdd_mem_weightPlane ℓ), hEq' _ (dOdd_mem_weightPlane ℓ),
        hW0 ⟨i, rfl⟩, hW0' ⟨i, rfl⟩, pairWedge2_adWedge2] at hp
      have hX1 : X (Sum.inr (Sum.inr (ℓ, 1))) = 0 := sSubspace_apply_not_inl hX _ (by simp)
      have hX'1 : X' (Sum.inr (Sum.inr (ℓ, 1))) = 0 := sSubspace_apply_not_inl hX' _ (by simp)
      have hZ1 : Z (Sum.inr (Sum.inr (ℓ, 1))) = 0 := zSubspace_apply_not_z hZ _ (by simp)
      have hZ'1 : Z' (Sum.inr (Sum.inr (ℓ, 1))) = 0 := zSubspace_apply_not_z hZ' _ (by simp)
      simp only [zDual_comp_ad_dOdd, dEvenDual_comp_ad_dOdd, ↓reduceIte, pairWedge2_zero_left,
        pairWedge2_neg_right, pairWedge2_sum_right, pairWedge2_smul_right, zero_add,
        wedge2_zero_left, add_zero, map_sub, map_add, pairWedge2_wedge2, zDual_apply,
        dEvenDual_apply, dOdd_apply, Sum.inr.injEq, Prod.mk.injEq, Fin.isValue, zero_ne_one,
        and_false, reduceCtorEq, hX1, hX'1, hZ1, hZ'1, mul_zero, sub_self] at hp
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Λ₀, Matrix.of_apply, mul_zero,
        Finset.sum_const_zero]
      have hp' := neg_eq_zero.mp hp
      have hsum : ∑ t : Fin k₀, Λ ℓ t * pairWedge2 (sDual k₀ l₀ m Λ t) (zDual k₀ l₀ m Λ q) δ =
          -(∑ t : Fin k₀, Λ ℓ t * pairWedge2 (zDual k₀ l₀ m Λ q) (sDual k₀ l₀ m Λ t) δ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by
          rw [pairWedge2_swap (zDual k₀ l₀ m Λ q) (sDual k₀ l₀ m Λ t)]; ring
      rw [hsum, hp', neg_zero]
    exact congrFun ((Matrix.mulVec_injective_iff_isUnit.mpr hΛ₀_unit) hmul) p
  have hδ_inv := mem_invariantWedge2_of_sInvariant hΛ hnd hδ_s hδ_a hδ_b
  refine ⟨LinearMap.ext fun x ↦ ?_, hδ_inv⟩
  have h0 := (mem_invariantWedge2_iff.mp hδ_inv) x
  rw [hδ_eq x] at h0; exact (sub_eq_zero.mp h0).symm

/-- **Theorem 4.1** (`thm:cocycle-normal-form`): under `IsCharacteristicMatrix Λ` and
`IsStrictlyNonresonant Λ`, every `1`-cocycle `ξ : g → ⋀^2 g` decomposes as `ξ = ad r + R` with
`R` `J_ℓ`-normalized, where `R` is unique and `r` is unique modulo `(⋀^2 g)^g`. -/
theorem thm_cocycle_normal_form
    (hΛ : IsCharacteristicMatrix Λ) (hsnr : IsStrictlyNonresonant Λ)
    (ξ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hξ : IsLieOneCocycleWedge2 ξ) :
    (∃ (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
      (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)),
      ξ = adCoboundary (R := ℝ) r + R ∧ IsJNormalizedCocycle hΛ.1 R) ∧
    (∀ (r r' : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
      (R R' : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)),
      ξ = adCoboundary (R := ℝ) r + R → ξ = adCoboundary (R := ℝ) r' + R' →
      IsJNormalizedCocycle hΛ.1 R → IsJNormalizedCocycle hΛ.1 R' →
      R = R' ∧ r - r' ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) :=
  ⟨thm_cocycle_normal_form_exists hΛ hsnr ξ hξ,
   fun _ _ _ _ h1 h2 hR hR' ↦ thm_cocycle_normal_form_unique hΛ hsnr.1.1 h1 h2 hR hR'⟩

end Theorem41Proof

/-! ### 4. Case-1 Source Discrepancy Counterexamples -/

section Counterexamples

/-- Sharpness counterexample for the `2`-resonance hypothesis in Theorem 4.1: for
`k₀ = 1, l₀ = 0, m = 2` and `Λ = !![1; 2]`, `Λ` satisfies `IsCharacteristicMatrix Λ` and
`IsV2Nondegenerate Λ` (Definition 2.3), yet there exists a `1`-cocycle `ξ` that admits no
decomposition `ξ = adCoboundary r + R` with `IsNormalizedCocycle R`. -/
theorem thm_cocycle_normal_form_counterexample_2resonance :
    let Λ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]
    IsCharacteristicMatrix Λ ∧ IsV2Nondegenerate Λ ∧
    ∃ ξ : FlatLieAlgebra 1 0 2 Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 0 2 Λ),
      IsLieOneCocycleWedge2 ξ ∧
      ∀ (r : ⋀[ℝ]^2 (FlatLieAlgebra 1 0 2 Λ))
        (R : FlatLieAlgebra 1 0 2 Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 0 2 Λ)),
        ξ = adCoboundary (R := ℝ) r + R → ¬IsNormalizedCocycle R := by
  intro Λ
  have hChar : IsCharacteristicMatrix Λ := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro j h0; have := congrFun h0 0; fin_cases j <;> simp [Λ] at this
    · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i; simpa [Λ] using congrFun hg 0
    · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i; simpa [Λ] using congrFun hg 0
  have hV2 : IsV2Nondegenerate Λ := by
    refine ⟨fun i j hij ε hε hEq ↦ ?_, fun i j k hij hik hjk ↦ by omega⟩
    have h0 := congrFun hEq 0
    fin_cases i <;> fin_cases j <;> rcases hε with rfl | rfl <;>
      simp [Λ] at hij h0 <;> linarith
  let v₁ : ⋀[ℝ]^2 (FlatLieAlgebra 1 0 2 Λ) :=
    wedge2 (R := ℝ) (dOdd 1 0 2 Λ 0) (dOdd 1 0 2 Λ 1) +
    wedge2 (R := ℝ) (dEven 1 0 2 Λ 0) (dEven 1 0 2 Λ 1)
  let v₂ : ⋀[ℝ]^2 (FlatLieAlgebra 1 0 2 Λ) :=
    wedge2 (R := ℝ) (dOdd 1 0 2 Λ 0) (dEven 1 0 2 Λ 1) -
    wedge2 (R := ℝ) (dEven 1 0 2 Λ 0) (dOdd 1 0 2 Λ 1)
  let ξ : FlatLieAlgebra 1 0 2 Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 0 2 Λ) :=
    (dOddDual 1 0 2 Λ 0).smulRight v₁ + (dEvenDual 1 0 2 Λ 0).smulRight v₂
  have hbr_x_u : ∀ (x : FlatLieAlgebra 1 0 2 Λ) (k : Fin 2),
      ⁅x, dOdd 1 0 2 Λ k⁆ = (x (Sum.inl 0) * Λ k 0) • dEven 1 0 2 Λ k ∧
      ⁅x, dEven 1 0 2 Λ k⁆ = -(x (Sum.inl 0) * Λ k 0) • dOdd 1 0 2 Λ k := fun x k ↦ by
    constructor <;> refine FlatLieAlgebra.ext 1 0 2 Λ fun idx ↦ ?_
    · rcases idx with i | j | ⟨a, p⟩
      · simp [flatLieAlgebra_bracket]
      · exact Fin.elim0 j
      · fin_cases p
        · simp [flatLieAlgebra_bracket, dOdd_apply]
        · by_cases hka : k = a
          · subst hka; simp [flatLieAlgebra_bracket, dOdd_apply, dEven_apply, mul_comm]
          · simp [flatLieAlgebra_bracket, dOdd_apply, dEven_apply, hka]
    · rcases idx with i | j | ⟨a, p⟩
      · simp [flatLieAlgebra_bracket]
      · exact Fin.elim0 j
      · fin_cases p
        · by_cases hka : k = a
          · subst hka; simp [flatLieAlgebra_bracket, dOdd_apply, dEven_apply, mul_comm]
          · simp [flatLieAlgebra_bracket, dOdd_apply, dEven_apply, hka]
        · simp [flatLieAlgebra_bracket, dEven_apply]
  have had_v1 : ∀ x : FlatLieAlgebra 1 0 2 Λ, adWedge2 (R := ℝ) x v₁ = x (Sum.inl 0) • v₂ := by
    intro x
    simp only [v₁, v₂, map_add, adWedge2_wedge2, (hbr_x_u x 0).1, (hbr_x_u x 0).2,
      (hbr_x_u x 1).1, (hbr_x_u x 1).2, Λ, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, wedge2_smul_left, wedge2_smul_right]; module
  have had_v2 : ∀ x : FlatLieAlgebra 1 0 2 Λ, adWedge2 (R := ℝ) x v₂ = -(x (Sum.inl 0)) • v₁ := by
    intro x
    simp only [v₁, v₂, map_sub, adWedge2_wedge2, (hbr_x_u x 0).1, (hbr_x_u x 0).2,
      (hbr_x_u x 1).1, (hbr_x_u x 1).2, Λ, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, wedge2_smul_left, wedge2_smul_right]; module
  have hξ_coc : IsLieOneCocycleWedge2 ξ := by
    rw [isLieOneCocycleWedge2_def]; intro x y
    set xs : ℝ := x (Sum.inl 0); set ys : ℝ := y (Sum.inl 0)
    set xo : ℝ := x (Sum.inr (Sum.inr (0, 0))); set xe : ℝ := x (Sum.inr (Sum.inr (0, 1)))
    set yo : ℝ := y (Sum.inr (Sum.inr (0, 0))); set ye : ℝ := y (Sum.inr (Sum.inr (0, 1)))
    simp only [ξ, LinearMap.add_apply, LinearMap.smulRight_apply, dOddDual_apply, dEvenDual_apply,
      map_add, map_smul, had_v1, had_v2, flatLieAlgebra_bracket, flatLieBracket_dOdd,
      flatLieBracket_dEven, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Λ,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, one_mul, smul_smul]
    change (-(xs * ye - ys * xe)) • v₁ + (xs * yo - ys * xo) • v₂ =
      ((yo * xs) • v₂ + (ye * (-xs)) • v₁) - ((xo * ys) • v₂ + (xe * (-ys)) • v₁)
    module
  refine ⟨hChar, hV2, ξ, hξ_coc, fun r R hDecomp hNorm ↦ ?_⟩
  obtain ⟨X, Y, Z, W, hX, hY, hZ, hW, hEq⟩ := hNorm.2.2 0
  have h1 := congrArg (fun f : _ →ₗ[ℝ] _ ↦
    pairWedge2 (dOddDual 1 0 2 Λ 0) (dOddDual 1 0 2 Λ 1) (f (dOdd 1 0 2 Λ 0))) hDecomp
  simp only [LinearMap.add_apply, adCoboundary_apply, map_add, pairWedge2_adWedge2,
    dOddDual_comp_ad_dOdd, pairWedge2_zero_left, pairWedge2_zero_right, add_zero, zero_add] at h1
  rw [hEq (dOdd 1 0 2 Λ 0) (dOdd_mem_weightPlane 0)] at h1
  have hX0 : X (Sum.inr (Sum.inr (0, 0))) = 0 := sSubspace_apply_not_inl hX _ (by simp)
  have hX1 : X (Sum.inr (Sum.inr (1, 0))) = 0 := sSubspace_apply_not_inl hX _ (by simp)
  have hY0 : Y (Sum.inr (Sum.inr (0, 0))) = 0 := sSubspace_apply_not_inl hY _ (by simp)
  have hY1 : Y (Sum.inr (Sum.inr (1, 0))) = 0 := sSubspace_apply_not_inl hY _ (by simp)
  have hZ0 : Z (Sum.inr (Sum.inr (0, 0))) = 0 := zSubspace_apply_not_z hZ _ (by simp)
  have hZ1 : Z (Sum.inr (Sum.inr (1, 0))) = 0 := zSubspace_apply_not_z hZ _ (by simp)
  have hW0 : W (Sum.inr (Sum.inr (0, 0))) = 0 := zSubspace_apply_not_z hW _ (by simp)
  have hW1 : W (Sum.inr (Sum.inr (1, 0))) = 0 := zSubspace_apply_not_z hW _ (by simp)
  simp only [ξ, v₁, v₂, LinearMap.add_apply, LinearMap.smulRight_apply, dOddDual_apply,
    dEvenDual_apply, dOdd_apply, dEven_apply, Sum.inr.injEq, Prod.mk.injEq, Fin.isValue,
    zero_ne_one, one_ne_zero, and_false, and_true, ↓reduceIte, one_smul, zero_smul, add_zero,
    map_add, pairWedge2_wedge2, planeComplexStruct_dOdd, hX0, hX1, hY0, hY1, hZ0, hZ1, hW0, hW1,
    mul_zero, sub_self, sub_zero] at h1
  norm_num at h1

/-- Sharpness counterexample for Step-4 `J_ℓ`-normalization in Theorem 4.1: for
`k₀ = 1, l₀ = 1, m = 1` and `Λ = !![1]`, the zero cocycle admits two distinct normalized
decompositions `0 = ad 0 + 0` and `0 = ad (s_0 ∧ z_0) + (-ad (s_0 ∧ z_0))` if Step-4
`J_ℓ`-normalization is omitted. -/
theorem thm_cocycle_normal_form_nonunique_without_J_norm :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    IsCharacteristicMatrix Λ ∧ IsStrictlyNonresonant Λ ∧
    ∃ (r : ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 Λ))
      (R : FlatLieAlgebra 1 1 1 Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 Λ)),
      (0 : FlatLieAlgebra 1 1 1 Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 Λ)) =
        adCoboundary (R := ℝ) r + R ∧
      IsNormalizedCocycle (0 : FlatLieAlgebra 1 1 1 Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 Λ)) ∧
      IsNormalizedCocycle R ∧ R ≠ 0 := by
  intro Λ
  have hChar : IsCharacteristicMatrix Λ := by
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · intro j h0; fin_cases j; have := congrFun h0 0; simp [Λ] at this
    · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i; simpa [Λ] using congrFun hg 0
    · rw [Fintype.linearIndependent_iff]; intro g hg i; fin_cases i; simpa [Λ] using congrFun hg 0
  have hSnr : IsStrictlyNonresonant Λ :=
    ⟨⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun i j _ hij ↦ absurd (Subsingleton.elim i j) hij⟩,
     fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
  let r : ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 Λ) :=
    wedge2 (R := ℝ) (sVec 1 1 1 Λ 0) (zVec 1 1 1 Λ 0)
  let R : FlatLieAlgebra 1 1 1 Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 Λ) := -adCoboundary (R := ℝ) r
  have h0_norm : IsNormalizedCocycle
      (0 : FlatLieAlgebra 1 1 1 Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 Λ)) :=
    ⟨by rw [isLieOneCocycleWedge2_def]; intro _ _; simp, fun _ _ ↦ Submodule.zero_mem _,
     fun _ ↦ ⟨0, 0, 0, 0, Submodule.zero_mem _, Submodule.zero_mem _, Submodule.zero_mem _,
       Submodule.zero_mem _, fun _ _ ↦ by simp⟩⟩
  have hR_norm : IsNormalizedCocycle R := by
    refine ⟨?_, ?_, ?_⟩
    · rw [isLieOneCocycleWedge2_def]; intro x y
      simp only [R, LinearMap.neg_apply, adCoboundary_apply, map_neg, adWedge2_bracket]; abel
    · intro x hx; rw [mem_invariantWedge2_iff]; intro y
      have hx0 : adWedge2 (R := ℝ) x r = 0 := by
        simp only [r, adWedge2_wedge2, bracket_eq_zero_of_mem_aSubspace hx (sVec_mem_aSubspace 0),
          bracket_eq_zero_of_mem_aSubspace hx (zVec_mem_aSubspace 0), wedge2_zero_left,
          wedge2_zero_right, add_zero]
      simp [R, hx0]
    · intro ℓ; fin_cases ℓ
      refine ⟨0, 0, 0, -zVec 1 1 1 Λ 0, Submodule.zero_mem _, Submodule.zero_mem _,
        Submodule.zero_mem _, Submodule.neg_mem _ (zVec_mem_zSubspace 0), fun u hu ↦ ?_⟩
      simp only [R, r, LinearMap.neg_apply, adCoboundary_apply, adWedge2_wedge2,
        bracket_zVec_right, wedge2_zero_left, wedge2_zero_right, add_zero, zero_add]
      rw [← lie_skew, bracket_s_weightPlane 0 (sVec_mem_sSubspace 0) hu, weightFunctional_sVec]
      simp only [Λ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, one_smul,
        wedge2_neg_left, neg_neg]
      rw [wedge2_swap (zVec 1 1 1 Λ 0) (planeComplexStruct 1 1 1 Λ 0 u)]; rfl
  have hR_ne : R ≠ 0 := by
    intro h0
    have hp := congrArg (fun f : _ →ₗ[ℝ] _ ↦
      pairWedge2 (zDual 1 1 1 Λ 0) (dEvenDual 1 1 1 Λ 0) (f (dOdd 1 1 1 Λ 0))) h0
    simp only [R, r, LinearMap.neg_apply, LinearMap.zero_apply, adCoboundary_apply,
      adWedge2_wedge2, bracket_zVec_right, wedge2_zero_right, add_zero, map_neg, map_zero,
      neg_eq_zero] at hp
    rw [← lie_skew, bracket_sVec_dOdd] at hp
    simp [Λ, wedge2_swap (zVec 1 1 1 Λ 0) (dEven 1 1 1 Λ 0)] at hp
  exact ⟨hChar, hSnr, r, R, LinearMap.ext fun x ↦ by simp [R], h0_norm, hR_norm, hR_ne⟩

end Counterexamples

end Papers.arxiv_2310_12966
