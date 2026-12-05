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

public import Papers.arxiv_2310_12966.SplittingTheorem
public import Papers.arxiv_2310_12966.YangBaxter
public import Papers.arxiv_2310_12966.PoissonLieGroups
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Overview and Resonant Examples

This module formalizes Section 8 (Table 1 `tab:low_dim_summary`, `manuscript.tex:866–941`) and
Remark 4.3 (`manuscript.tex:463–465`) of Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras
and Their Poisson-Lie Groups* (`arXiv:2310.12966v2`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2310_12966.dim4IdentityCocycle`: the `4`-parameter family of identity-type
  `1`-cocycles on `ℝs ⊕ ℝz ⊕ P₁` (`k₀ = 1, l₀ = 1, m = 1, Λ = e2Λ`).
* `Papers.arxiv_2310_12966.dim5ResonantΛ`: characteristic matrix `!![1; 1]` of the `5`-dimensional
  resonant flat Lie algebra `ℝs ⊕ P₁ ⊕ P₂` (`λ₁ = λ₂`).
* `Papers.arxiv_2310_12966.dim5ResonantMixedCocycle`: pure-`R` mixed-plane `P₁ ∧ P₂` Lie
  bialgebra cocycle `R(x) = s^*(x) (d₁ ∧ d₃ + d₂ ∧ d₄)` on the `5`-dimensional resonant model.

## Main results

* `Papers.arxiv_2310_12966.e2Λ_isCharacteristicMatrix`,
  `Papers.arxiv_2310_12966.e2Λ_isV2Nondegenerate`,
  `Papers.arxiv_2310_12966.dim3_invariantWedge3_eq`,
  `Papers.arxiv_2310_12966.dim3_jNormalized_isIdentityType`: **Table 1, Row 1**
  (`dim g = 3`, `e(2) = ℝs ⊕ P₁`).
* `Papers.arxiv_2310_12966.dim4_invariantWedge2_eq`,
  `Papers.arxiv_2310_12966.dim4_invariantWedge3_eq`,
  `Papers.arxiv_2310_12966.dim4_jNormalized_isIdentityType`,
  `Papers.arxiv_2310_12966.dim4_identityType_cobrackSquare_on_plane_eq_zero`,
  `Papers.arxiv_2310_12966.dim4_identityType_isLieBialgebra_iff`,
  `Papers.arxiv_2310_12966.dim4_table1_cojacobi_typo_counterexample`: **Table 1, Row 2**
  (`dim g = 4`, `ℝs ⊕ ℝz ⊕ P₁`), including the exact co-Jacobi criterion and counterexample to the
  plane-obstruction remark at `manuscript.tex:925`.
* `Papers.arxiv_2310_12966.dim5Resonant_not_nondeg`,
  `Papers.arxiv_2310_12966.dim5Resonant_mixed_plane_invariantWedge2`,
  `Papers.arxiv_2310_12966.dim5Resonant_mixed_plane_cocycle`: **Remark 4.3** and
  **Table 1, Row 3** (`dim g = 5`, resonant `ℝs ⊕ P₁ ⊕ P₂`), exhibiting mixed-plane `P₁ ∧ P₂`
  invariants and a genuine Lie bialgebra cocycle whose dual bracket is `2`-step nilpotent
  (Heisenberg-type).

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Remark 4.3 and Section 8 (Table 1).
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### Private Structural Helpers -/

section Helpers

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

private lemma flat_add_apply (x y : FlatLieAlgebra k₀ l₀ m Λ) (idx : FlatLieIndex k₀ l₀ m) :
    (x + y) idx = x idx + y idx := rfl

private lemma bracket_dEven_dOdd (p ℓ : Fin m) :
    ⁅dEven k₀ l₀ m Λ p, dOdd k₀ l₀ m Λ ℓ⁆ = 0 := by
  rw [← lie_skew]; simp

private lemma sDual_bracket_eq_zero (i : Fin k₀) (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    sDual k₀ l₀ m Λ i ⁅x, y⁆ = 0 := by
  simp [flatLieAlgebra_bracket, sDual_apply, flatLieBracket_inl]

private lemma flat_sum_apply {ι : Type} (s : Finset ι) (f : ι → FlatLieAlgebra k₀ l₀ m Λ)
    (idx : FlatLieIndex k₀ l₀ m) :
    (∑ t ∈ s, f t) idx = ∑ t ∈ s, f t idx := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert u s hu ih =>
      rw [Finset.sum_insert hu, Finset.sum_insert hu, flat_add_apply, ih]

private lemma flat_expand_basis (x : FlatLieAlgebra k₀ l₀ m Λ) :
    x = (∑ i : Fin k₀, sDual k₀ l₀ m Λ i x • sVec k₀ l₀ m Λ i) +
        (∑ j : Fin l₀, zDual k₀ l₀ m Λ j x • zVec k₀ l₀ m Λ j) +
        (∑ ℓ : Fin m, (dOddDual k₀ l₀ m Λ ℓ x • dOdd k₀ l₀ m Λ ℓ +
          dEvenDual k₀ l₀ m Λ ℓ x • dEven k₀ l₀ m Λ ℓ)) := by
  ext idx
  rw [flat_add_apply, flat_add_apply, flat_sum_apply, flat_sum_apply, flat_sum_apply]
  rcases idx with i | j | ⟨ℓ, p⟩
  · simp [flat_add_apply, FlatLieAlgebra.smul_apply]
  · simp [flat_add_apply, FlatLieAlgebra.smul_apply]
  · fin_cases p
    · change x (Sum.inr (Sum.inr (ℓ, 0))) = _
      simp [flat_add_apply, FlatLieAlgebra.smul_apply]
    · change x (Sum.inr (Sum.inr (ℓ, 1))) = _
      simp [flat_add_apply, FlatLieAlgebra.smul_apply]

private lemma adWedge2_eq_zero_of_basis {r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hs : ∀ i : Fin k₀, adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) r = 0)
    (hz : ∀ j : Fin l₀, adWedge2 (R := ℝ) (zVec k₀ l₀ m Λ j) r = 0)
    (ho : ∀ ℓ : Fin m, adWedge2 (R := ℝ) (dOdd k₀ l₀ m Λ ℓ) r = 0)
    (he : ∀ ℓ : Fin m, adWedge2 (R := ℝ) (dEven k₀ l₀ m Λ ℓ) r = 0) :
    r ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  rw [mem_invariantWedge2_iff]
  intro x
  have had_lin : ∀ a b : FlatLieAlgebra k₀ l₀ m Λ,
      adWedge2 (R := ℝ) (a + b) r = adWedge2 (R := ℝ) a r + adWedge2 (R := ℝ) b r := by
    intro a b
    have h : adWedge2 (R := ℝ) (a + b) = adWedge2 (R := ℝ) a + adWedge2 (R := ℝ) b := by
      apply linearMap_wedge2_ext; intro u v; simp [add_lie]; abel
    exact congrArg (fun f : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ]
        ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) ↦ f r) h
  have had_smul : ∀ (c : ℝ) (a : FlatLieAlgebra k₀ l₀ m Λ),
      adWedge2 (R := ℝ) (c • a) r = c • adWedge2 (R := ℝ) a r := by
    intro c a
    have h : adWedge2 (R := ℝ) (c • a) = c • adWedge2 (R := ℝ) a := by
      apply linearMap_wedge2_ext; intro u v; simp [smul_lie, smul_add]
    exact congrArg (fun f : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ]
        ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) ↦ f r) h
  have had_sum : ∀ {ι : Type} [Fintype ι] (f : ι → FlatLieAlgebra k₀ l₀ m Λ),
      adWedge2 (R := ℝ) (∑ t : ι, f t) r = ∑ t : ι, adWedge2 (R := ℝ) (f t) r := by
    intro ι _ f
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
        have h0 : adWedge2 (R := ℝ) (0 : FlatLieAlgebra k₀ l₀ m Λ) = 0 := by
          apply linearMap_wedge2_ext; intro u v; simp
        exact congrArg (fun g : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ]
            ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) ↦ g r) h0
    | insert u s hu ih =>
        rw [Finset.sum_insert hu, Finset.sum_insert hu, had_lin, ih]
  conv_lhs => rw [flat_expand_basis x]
  rw [had_lin, had_lin, had_sum, had_sum, had_sum]
  simp [had_lin, had_smul, hs, hz, ho, he]

private lemma areaBivector_mem_invariantWedge2 (ℓ : Fin m) :
    areaBivector k₀ l₀ m Λ ℓ ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  refine adWedge2_eq_zero_of_basis (fun i ↦ ?_) (fun j ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)
  · simp [areaBivector_eq, adWedge2_wedge2, bracket_sVec_dOdd, bracket_sVec_dEven,
      wedge2_smul_left, wedge2_smul_right, wedge2_neg_right, wedge2_self]
  · simp [areaBivector_eq, adWedge2_wedge2]
  · simp [areaBivector_eq, adWedge2_wedge2]
  · simp [areaBivector_eq, adWedge2_wedge2, bracket_dEven_dOdd]

private lemma isLieOneCocycleWedge2_add
    {ξ₁ ξ₂ : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (h₁ : IsLieOneCocycleWedge2 ξ₁) (h₂ : IsLieOneCocycleWedge2 ξ₂) :
    IsLieOneCocycleWedge2 (ξ₁ + ξ₂) := by
  rw [isLieOneCocycleWedge2_def] at h₁ h₂ ⊢
  intro x y
  simp only [LinearMap.add_apply, map_add, h₁ x y, h₂ x y]
  abel

private lemma isLieOneCocycleWedge2_smulRight_invariant
    (φ : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (hφ : ∀ x y : FlatLieAlgebra k₀ l₀ m Λ, φ ⁅x, y⁆ = 0)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hr : r ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) :
    IsLieOneCocycleWedge2 (φ.smulRight r) := by
  rw [isLieOneCocycleWedge2_def]
  intro x y
  have hinv := mem_invariantWedge2_iff.mp hr
  simp [LinearMap.smulRight_apply, hφ x y, hinv x, hinv y]

private lemma isIdentityTypeCocycle_of_jNormalized_diag {Λ₀ : Matrix (Fin k₀) (Fin k₀) ℝ}
    {R : FlatLieAlgebra k₀ l₀ k₀ Λ₀ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ k₀ Λ₀)}
    (hR : IsJNormalizedCocycle (le_refl k₀) R) :
    IsIdentityTypeCocycle R := by
  refine ⟨hR.isLieOneCocycle, fun a ha ↦ hR.map_aSubspace_mem ha, fun ℓ ↦ ?_⟩
  obtain ⟨X, Z, W, hX, hZ, _, hW0, hEq⟩ := hR.on_weightPlane ℓ
  have hW : W = 0 := hW0 ⟨ℓ, rfl⟩
  refine ⟨X + Z, Submodule.add_mem _ (Submodule.mem_sup_left hX) (Submodule.mem_sup_right hZ),
    fun u hu ↦ ?_⟩
  rw [hEq u hu, hW, wedge2_zero_left, add_zero, wedge2_add_left]

private lemma e2Λ_apply_zero : e2Λ 0 0 = 1 := rfl

private lemma sEllWedgeAreaSubspace_e2_eq (l₀ : ℕ) :
    sEllWedgeAreaSubspace 1 l₀ 1 e2Λ =
      Submodule.span ℝ {(wedge3 (R := ℝ) (sVec 1 l₀ 1 e2Λ 0) (dOdd 1 l₀ 1 e2Λ 0)
        (dEven 1 l₀ 1 e2Λ 0))} := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨ℓ, s, hs, rfl⟩
    have hℓ : ℓ = 0 := Subsingleton.elim ℓ 0
    subst hℓ
    have hs' : s ∈ sSubspace 1 l₀ 1 e2Λ := (mem_sEllSubspace_iff 0).mp hs |>.1
    refine Submodule.span_induction
      (p := fun v _ ↦ wedge3 (R := ℝ) v (dOdd 1 l₀ 1 e2Λ 0) (dEven 1 l₀ 1 e2Λ 0) ∈
        Submodule.span ℝ {(wedge3 (R := ℝ) (sVec 1 l₀ 1 e2Λ 0) (dOdd 1 l₀ 1 e2Λ 0)
          (dEven 1 l₀ 1 e2Λ 0))})
      (by
        rintro _ ⟨i, rfl⟩
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        exact Submodule.subset_span (Set.mem_singleton _))
      (by rw [wedge3_zero_left]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [wedge3_add_left]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha ↦ by rw [wedge3_smul_left]; exact Submodule.smul_mem _ c ha) hs'
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ⟨0, sVec 1 l₀ 1 e2Λ 0, ?_, rfl⟩
    rw [mem_sEllSubspace_iff]
    exact ⟨sVec_mem_sSubspace 0, fun ℓ' hne ↦ absurd (Subsingleton.elim ℓ' 0) hne⟩

private lemma linearMap_flatLie_eq_zero_of_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] V)
    (hs : ∀ i : Fin k₀, f (sVec k₀ l₀ m Λ i) = 0)
    (hz : ∀ j : Fin l₀, f (zVec k₀ l₀ m Λ j) = 0)
    (ho : ∀ ℓ : Fin m, f (dOdd k₀ l₀ m Λ ℓ) = 0)
    (he : ∀ ℓ : Fin m, f (dEven k₀ l₀ m Λ ℓ) = 0) :
    f = 0 := by
  ext x
  rw [LinearMap.zero_apply]
  conv_lhs => rw [flat_expand_basis x]
  simp [hs, hz, ho, he]

end Helpers

/-! ### 1. Dimension 3: `e(2) = ℝs ⊕ P₁` (Table 1, Row 1) -/

section Dim3E2

/-- `e2Λ = !![1]` is a valid characteristic matrix (`k₀ = m = 1`). -/
theorem e2Λ_isCharacteristicMatrix : IsCharacteristicMatrix e2Λ := by
  refine ⟨le_refl 1, ?_, ?_, ?_⟩
  · intro j h
    rw [Subsingleton.elim j 0] at h
    have h0 := congrFun h 0
    simp only [Pi.zero_apply, e2Λ_apply_zero] at h0
    norm_num at h0
  · refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    rw [Subsingleton.elim i 0]
    have h0 := congrFun hg 0
    simpa [e2Λ_apply_zero] using h0
  · refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    rw [Subsingleton.elim i 0]
    have h0 := congrFun hg 0
    simpa [e2Λ_apply_zero] using h0

/-- `e2Λ = !![1]` is nondegenerate in the sense of Definition 2.3 (`IsV2Nondegenerate`). -/
theorem e2Λ_isV2Nondegenerate : IsV2Nondegenerate e2Λ :=
  ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
   fun i j _ hij ↦ absurd (Subsingleton.elim i j) hij⟩

/-- **Table 1, Row 1** (`manuscript.tex:914`): on `e(2) = ℝs ⊕ P₁`, the space of invariant
trivectors is `1`-dimensional: `(⋀^3 e(2))^{e(2)} = ℝ (s ∧ ω₁)`. -/
theorem dim3_invariantWedge3_eq :
    invariantWedge3 ℝ (FlatLieAlgebra 1 0 1 e2Λ) =
      Submodule.span ℝ {(wedge3 (R := ℝ) (sVec 1 0 1 e2Λ 0) (dOdd 1 0 1 e2Λ 0)
        (dEven 1 0 1 e2Λ 0))} := by
  rw [prop_inv3_v2 e2Λ_isCharacteristicMatrix e2Λ_isV2Nondegenerate]
  have hz3 : wedge3ZSubspace 1 0 1 e2Λ = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, _, _, _⟩
    exact Fin.elim0 i
  have hza : zWedgeAreaSubspace 1 0 1 e2Λ = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, _, _⟩
    exact Fin.elim0 j
  rw [hz3, hza, bot_sup_eq, bot_sup_eq, sEllWedgeAreaSubspace_e2_eq 0]

/-- **Table 1, Row 1** (`manuscript.tex:915–916`): on `e(2) = ℝs ⊕ P₁`, every `J`-normalized
`1`-cocycle automatically satisfies the identity-type normalization `(H2)`, acting on `P₁` as
`R(u) = A₁ ∧ u`. -/
theorem dim3_jNormalized_isIdentityType
    {R : FlatLieAlgebra 1 0 1 e2Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 0 1 e2Λ)}
    (hR : IsJNormalizedCocycle (le_refl 1) R) :
    IsIdentityTypeCocycle R :=
  isIdentityTypeCocycle_of_jNormalized_diag hR

end Dim3E2

/-! ### 2. Dimension 4: `ℝs ⊕ ℝz ⊕ P₁` (Table 1, Row 2) -/

section Dim4CentralExtension

/-- **Table 1, Row 2** (`manuscript.tex:924`): on `g = ℝs ⊕ ℝz ⊕ P₁`, the space of invariant
bivectors is `(⋀^2 g)^g = ℝ ω₁` (since `dim z = 1` makes `⋀^2 z = 0`). -/
theorem dim4_invariantWedge2_eq :
    invariantWedge2 ℝ (FlatLieAlgebra 1 1 1 e2Λ) =
      Submodule.span ℝ {areaBivector 1 1 1 e2Λ 0} := by
  rw [prop_inv2_v2 e2Λ_isCharacteristicMatrix e2Λ_isV2Nondegenerate.1,
    wedge2ZSubspace_eq_bot_of_l0_le_one (le_refl 1), bot_sup_eq]
  refine le_antisymm ?_ ?_
  · rw [areaBivectorSpan_le_iff]
    intro ℓ
    rw [Subsingleton.elim ℓ 0]
    exact Submodule.subset_span (Set.mem_singleton _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact areaBivector_mem_areaBivectorSpan 0

/-- **Table 1, Row 2** (`manuscript.tex:923`): on `g = ℝs ⊕ ℝz ⊕ P₁`, the space of invariant
trivectors is `2`-dimensional: `(⋀^3 g)^g = ℝ(s ∧ ω₁) ⊕ ℝ(z ∧ ω₁)`. -/
theorem dim4_invariantWedge3_eq :
    invariantWedge3 ℝ (FlatLieAlgebra 1 1 1 e2Λ) =
      Submodule.span ℝ
        {(wedge3 (R := ℝ) (sVec 1 1 1 e2Λ 0) (dOdd 1 1 1 e2Λ 0) (dEven 1 1 1 e2Λ 0)),
         (wedge3 (R := ℝ) (zVec 1 1 1 e2Λ 0) (dOdd 1 1 1 e2Λ 0) (dEven 1 1 1 e2Λ 0))} := by
  rw [prop_inv3_v2 e2Λ_isCharacteristicMatrix e2Λ_isV2Nondegenerate]
  have hz3 : wedge3ZSubspace 1 1 1 e2Λ = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, j, k, rfl⟩
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp
  have hza : zWedgeAreaSubspace 1 1 1 e2Λ =
      Submodule.span ℝ {(wedge3 (R := ℝ) (zVec 1 1 1 e2Λ 0) (dOdd 1 1 1 e2Λ 0)
        (dEven 1 1 1 e2Λ 0))} := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, ℓ, rfl⟩
      rw [Subsingleton.elim j 0, Subsingleton.elim ℓ 0]
      exact Submodule.subset_span (Set.mem_singleton _)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨0, 0, rfl⟩
  rw [hz3, bot_sup_eq, hza, sEllWedgeAreaSubspace_e2_eq 1, ← Submodule.span_union,
    Set.singleton_union, Set.pair_comm]

/-- **Table 1, Row 2**: on `g = ℝs ⊕ ℝz ⊕ P₁` (`k₀ = m = 1`), every `J`-normalized `1`-cocycle is
automatically of identity type `(H2)`. -/
theorem dim4_jNormalized_isIdentityType
    {R : FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ)}
    (hR : IsJNormalizedCocycle (le_refl 1) R) :
    IsIdentityTypeCocycle R :=
  isIdentityTypeCocycle_of_jNormalized_diag hR

/-- On `g = ℝs ⊕ ℝz ⊕ P₁`, for EVERY identity-type `1`-cocycle `R` and every `u ∈ P₁`, the
co-Jacobi obstruction `{R, R}(u)` vanishes identically: `R(A₁) ∈ (⋀^2 g)^g = ℝ ω₁`, and
`ω₁ ∧ u = 0` for all `u ∈ P₁`. -/
theorem dim4_identityType_cobrackSquare_on_plane_eq_zero
    {R : FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ)}
    (hR : IsIdentityTypeCocycle R) {u : FlatLieAlgebra 1 1 1 e2Λ}
    (hu : u ∈ weightPlane 1 1 1 e2Λ 0) :
    cobrackSquare R u = 0 := by
  obtain ⟨A, hA, hRu⟩ := hR.2.2 0
  rw [cobrackSquare_on_weightPlane 0 hRu hu]
  have hRA : R A ∈ Submodule.span ℝ {areaBivector 1 1 1 e2Λ 0} := by
    rw [← dim4_invariantWedge2_eq]
    exact hR.2.1 A hA
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hRA
  rw [← hc, map_smul, LinearMap.smul_apply]
  have hωu : bivectorWedgeVec (areaBivector 1 1 1 e2Λ 0) u = 0 := by
    refine Submodule.span_induction
      (p := fun v _ ↦ bivectorWedgeVec (areaBivector 1 1 1 e2Λ 0) v = 0)
      (by
        rintro v (rfl | rfl)
        · simp [areaBivector_eq]
        · simp [areaBivector_eq])
      (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun t a _ ha ↦ by rw [map_smul, ha, smul_zero]) hu
  rw [hωu, smul_zero, smul_zero]

/-- The general `4`-parameter family of identity-type `1`-cocycles on `ℝs ⊕ ℝz ⊕ P₁`, defined by
`R(s) = α • ω₁`, `R(z) = β • ω₁`, and `R(u) = (c • s + d • z) ∧ u` for `u ∈ P₁`. -/
noncomputable def dim4IdentityCocycle (α β c d : ℝ) :
    FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) :=
  let s := sVec 1 1 1 e2Λ 0
  let z := zVec 1 1 1 e2Λ 0
  let d1 := dOdd 1 1 1 e2Λ 0
  let d2 := dEven 1 1 1 e2Λ 0
  let A := c • s + d • z
  (sDual 1 1 1 e2Λ 0).smulRight (α • areaBivector 1 1 1 e2Λ 0) +
  (zDual 1 1 1 e2Λ 0).smulRight (β • areaBivector 1 1 1 e2Λ 0) +
  (dOddDual 1 1 1 e2Λ 0).smulRight (wedge2 (R := ℝ) A d1) +
  (dEvenDual 1 1 1 e2Λ 0).smulRight (wedge2 (R := ℝ) A d2)

@[simp] theorem dim4IdentityCocycle_sVec (α β c d : ℝ) :
    dim4IdentityCocycle α β c d (sVec 1 1 1 e2Λ 0) = α • areaBivector 1 1 1 e2Λ 0 := by
  simp [dim4IdentityCocycle]

@[simp] theorem dim4IdentityCocycle_zVec (α β c d : ℝ) :
    dim4IdentityCocycle α β c d (zVec 1 1 1 e2Λ 0) = β • areaBivector 1 1 1 e2Λ 0 := by
  simp [dim4IdentityCocycle]

@[simp] theorem dim4IdentityCocycle_dOdd (α β c d : ℝ) :
    dim4IdentityCocycle α β c d (dOdd 1 1 1 e2Λ 0) =
      wedge2 (R := ℝ) (c • sVec 1 1 1 e2Λ 0 + d • zVec 1 1 1 e2Λ 0) (dOdd 1 1 1 e2Λ 0) := by
  simp [dim4IdentityCocycle]

@[simp] theorem dim4IdentityCocycle_dEven (α β c d : ℝ) :
    dim4IdentityCocycle α β c d (dEven 1 1 1 e2Λ 0) =
      wedge2 (R := ℝ) (c • sVec 1 1 1 e2Λ 0 + d • zVec 1 1 1 e2Λ 0) (dEven 1 1 1 e2Λ 0) := by
  simp [dim4IdentityCocycle]

theorem dim4IdentityCocycle_on_weightPlane (α β c d : ℝ) {u : FlatLieAlgebra 1 1 1 e2Λ}
    (hu : u ∈ weightPlane 1 1 1 e2Λ 0) :
    dim4IdentityCocycle α β c d u =
      wedge2 (R := ℝ) (c • sVec 1 1 1 e2Λ 0 + d • zVec 1 1 1 e2Λ 0) u := by
  refine Submodule.span_induction
    (p := fun v _ ↦ dim4IdentityCocycle α β c d v =
      wedge2 (R := ℝ) (c • sVec 1 1 1 e2Λ 0 + d • zVec 1 1 1 e2Λ 0) v)
    (by
      rintro v (rfl | rfl)
      · exact dim4IdentityCocycle_dOdd α β c d
      · exact dim4IdentityCocycle_dEven α β c d)
    (by rw [map_zero, wedge2_zero_right])
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, wedge2_add_right])
    (fun t a _ ha ↦ by rw [map_smul, ha, wedge2_smul_right]) hu

private lemma dim4IdentityCocycle_action_isCocycle (c d : ℝ) :
    let s := sVec 1 1 1 e2Λ 0
    let z := zVec 1 1 1 e2Λ 0
    let d1 := dOdd 1 1 1 e2Λ 0
    let d2 := dEven 1 1 1 e2Λ 0
    let A := c • s + d • z
    IsLieOneCocycleWedge2
      ((dOddDual 1 1 1 e2Λ 0).smulRight (wedge2 (R := ℝ) A d1) +
       (dEvenDual 1 1 1 e2Λ 0).smulRight (wedge2 (R := ℝ) A d2)) := by
  intro s z d1 d2 A
  let R₀ : FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) :=
    (dOddDual 1 1 1 e2Λ 0).smulRight (wedge2 (R := ℝ) A d1) +
    (dEvenDual 1 1 1 e2Λ 0).smulRight (wedge2 (R := ℝ) A d2)
  have h1 : e2Λ 0 0 = 1 := e2Λ_apply_zero
  have hA_s : ⁅s, A⁆ = 0 := by simp [A, s, z, lie_add, lie_smul]
  have hA_z : ⁅z, A⁆ = 0 := by simp [A, s, z, lie_add, lie_smul]
  have hA_d1 : ⁅d1, A⁆ = (-c) • d2 := by
    rw [← lie_skew]
    simp [A, s, z, d1, d2, add_lie, smul_lie, bracket_sVec_dOdd, h1]
  have hA_d2 : ⁅d2, A⁆ = c • d1 := by
    rw [← lie_skew]
    simp [A, s, z, d1, d2, add_lie, smul_lie, bracket_sVec_dEven, h1]
  have hR₀_0 : R₀ 0 = 0 := map_zero R₀
  have hR₀_s : R₀ s = 0 := by simp [R₀, s]
  have hR₀_z : R₀ z = 0 := by simp [R₀, z]
  have hR₀_d1 : R₀ d1 = wedge2 (R := ℝ) A d1 := by simp [R₀, d1]
  have hR₀_d2 : R₀ d2 = wedge2 (R := ℝ) A d2 := by simp [R₀, d2]
  have hpair : ∀ x y : FlatLieAlgebra 1 1 1 e2Λ,
      R₀ ⁅x, y⁆ - (adWedge2 (R := ℝ) x (R₀ y) - adWedge2 (R := ℝ) y (R₀ x)) = 0 := by
    let B : FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ] FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ]
        ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) :=
      { toFun := fun x ↦
          { toFun := fun y ↦
              R₀ ⁅x, y⁆ - (adWedge2 (R := ℝ) x (R₀ y) - adWedge2 (R := ℝ) y (R₀ x))
            map_add' := fun y₁ y₂ ↦ by
              have had : adWedge2 (R := ℝ) (y₁ + y₂) (R₀ x) =
                  adWedge2 (R := ℝ) y₁ (R₀ x) + adWedge2 (R := ℝ) y₂ (R₀ x) := by
                have h : adWedge2 (R := ℝ) (y₁ + y₂) =
                    adWedge2 (R := ℝ) y₁ + adWedge2 (R := ℝ) y₂ := by
                  apply linearMap_wedge2_ext; intro u v; simp [add_lie]; abel
                exact congrArg (fun f : ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) →ₗ[ℝ]
                    ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) ↦ f (R₀ x)) h
              simp only [lie_add, map_add, had]; abel
            map_smul' := fun t y ↦ by
              have had : adWedge2 (R := ℝ) (t • y) (R₀ x) =
                  t • adWedge2 (R := ℝ) y (R₀ x) := by
                have h : adWedge2 (R := ℝ) (t • y) = t • adWedge2 (R := ℝ) y := by
                  apply linearMap_wedge2_ext; intro u v; simp [smul_lie, smul_add]
                exact congrArg (fun f : ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) →ₗ[ℝ]
                    ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) ↦ f (R₀ x)) h
              simp only [lie_smul, map_smul, had, RingHom.id_apply, smul_sub] }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
          have had : adWedge2 (R := ℝ) (x₁ + x₂) (R₀ y) =
              adWedge2 (R := ℝ) x₁ (R₀ y) + adWedge2 (R := ℝ) x₂ (R₀ y) := by
            have h : adWedge2 (R := ℝ) (x₁ + x₂) =
                adWedge2 (R := ℝ) x₁ + adWedge2 (R := ℝ) x₂ := by
              apply linearMap_wedge2_ext; intro u v; simp [add_lie]; abel
            exact congrArg (fun f : ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) →ₗ[ℝ]
                ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) ↦ f (R₀ y)) h
          simp only [add_lie, map_add, had, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          abel
        map_smul' := fun t x ↦ LinearMap.ext fun y ↦ by
          have had : adWedge2 (R := ℝ) (t • x) (R₀ y) = t • adWedge2 (R := ℝ) x (R₀ y) := by
            have h : adWedge2 (R := ℝ) (t • x) = t • adWedge2 (R := ℝ) x := by
              apply linearMap_wedge2_ext; intro u v; simp [smul_lie, smul_add]
            exact congrArg (fun f : ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) →ₗ[ℝ]
                ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) ↦ f (R₀ y)) h
          simp only [smul_lie, map_smul, had, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
            RingHom.id_apply, smul_sub] }
    have hB0 : B = 0 := by
      refine linearMap_flatLie_eq_zero_of_basis B ?_ ?_ ?_ ?_
      · intro i; rw [Subsingleton.elim i 0]
        refine linearMap_flatLie_eq_zero_of_basis (B s) ?_ ?_ ?_ ?_
        · intro i'; rw [Subsingleton.elim i' 0]
          change R₀ ⁅s, s⁆ - _ = 0; simp [s, hR₀_s]
        · intro j; rw [Subsingleton.elim j 0]
          change R₀ ⁅s, z⁆ - _ = 0; simp [s, z, hR₀_s, hR₀_z]
        · intro ℓ; rw [Subsingleton.elim ℓ 0]
          change R₀ ⁅s, d1⁆ - _ = 0
          simp [s, d1, d2, bracket_sVec_dOdd, h1, hR₀_s, hR₀_d1, hR₀_d2, adWedge2_wedge2, hA_s]
        · intro ℓ; rw [Subsingleton.elim ℓ 0]
          change R₀ ⁅s, d2⁆ - _ = 0
          simp [s, d1, d2, bracket_sVec_dEven, h1, hR₀_s, hR₀_d1, hR₀_d2, adWedge2_wedge2, hA_s]
      · intro j; rw [Subsingleton.elim j 0]
        refine linearMap_flatLie_eq_zero_of_basis (B z) ?_ ?_ ?_ ?_
        · intro i; rw [Subsingleton.elim i 0]
          change R₀ ⁅z, s⁆ - _ = 0; simp [s, z, hR₀_s, hR₀_z]
        · intro j'; rw [Subsingleton.elim j' 0]
          change R₀ ⁅z, z⁆ - _ = 0; simp [z, hR₀_z]
        · intro ℓ; rw [Subsingleton.elim ℓ 0]
          change R₀ ⁅z, d1⁆ - _ = 0
          simp [z, d1, hR₀_z, hR₀_d1, adWedge2_wedge2, hA_z]
        · intro ℓ; rw [Subsingleton.elim ℓ 0]
          change R₀ ⁅z, d2⁆ - _ = 0
          simp [z, d2, hR₀_z, hR₀_d2, adWedge2_wedge2, hA_z]
      · intro ℓ; rw [Subsingleton.elim ℓ 0]
        refine linearMap_flatLie_eq_zero_of_basis (B d1) ?_ ?_ ?_ ?_
        · intro i; rw [Subsingleton.elim i 0]
          change R₀ ⁅d1, s⁆ - _ = 0
          rw [← lie_skew d1 s]
          simp [s, d1, d2, bracket_sVec_dOdd, h1, hR₀_s, hR₀_d1, hR₀_d2, adWedge2_wedge2, hA_s]
        · intro j; rw [Subsingleton.elim j 0]
          change R₀ ⁅d1, z⁆ - _ = 0
          simp [z, d1, hR₀_z, hR₀_d1, adWedge2_wedge2, hA_z]
        · intro ℓ'; rw [Subsingleton.elim ℓ' 0]
          change R₀ ⁅d1, d1⁆ - _ = 0; simp [d1, hR₀_0]
        · intro ℓ'; rw [Subsingleton.elim ℓ' 0]
          change R₀ ⁅d1, d2⁆ - _ = 0
          simp [d1, d2, hR₀_d1, hR₀_d2, adWedge2_wedge2, hA_d1, hA_d2, bracket_dEven_dOdd]
      · intro ℓ; rw [Subsingleton.elim ℓ 0]
        refine linearMap_flatLie_eq_zero_of_basis (B d2) ?_ ?_ ?_ ?_
        · intro i; rw [Subsingleton.elim i 0]
          change R₀ ⁅d2, s⁆ - _ = 0
          rw [← lie_skew d2 s]
          simp [s, d1, d2, bracket_sVec_dEven, h1, hR₀_s, hR₀_d1, hR₀_d2, adWedge2_wedge2, hA_s]
        · intro j; rw [Subsingleton.elim j 0]
          change R₀ ⁅d2, z⁆ - _ = 0
          simp [z, d2, hR₀_z, hR₀_d2, adWedge2_wedge2, hA_z]
        · intro ℓ'; rw [Subsingleton.elim ℓ' 0]
          change R₀ ⁅d2, d1⁆ - _ = 0
          simp [d1, d2, hR₀_d1, hR₀_d2, adWedge2_wedge2, hA_d1, hA_d2, bracket_dEven_dOdd]
        · intro ℓ'; rw [Subsingleton.elim ℓ' 0]
          change R₀ ⁅d2, d2⁆ - _ = 0; simp [d2, hR₀_0]
    intro x y
    exact congrArg (fun f : FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ] FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ]
        ⋀[ℝ]^2 (FlatLieAlgebra 1 1 1 e2Λ) ↦ f x y) hB0
  rw [isLieOneCocycleWedge2_def]
  intro x y
  exact sub_eq_zero.mp (hpair x y)

private lemma dim4IdentityCocycle_cobrackSquare_sVec (α β c d : ℝ) :
    cobrackSquare (dim4IdentityCocycle α β c d) (sVec 1 1 1 e2Λ 0) =
      (-4 * α * c) • wedge3 (R := ℝ) (sVec 1 1 1 e2Λ 0) (dOdd 1 1 1 e2Λ 0) (dEven 1 1 1 e2Λ 0) +
      (-4 * α * d) • wedge3 (R := ℝ) (zVec 1 1 1 e2Λ 0) (dOdd 1 1 1 e2Λ 0) (dEven 1 1 1 e2Λ 0) := by
  set s := sVec 1 1 1 e2Λ 0
  set z := zVec 1 1 1 e2Λ 0
  set d1 := dOdd 1 1 1 e2Λ 0
  set d2 := dEven 1 1 1 e2Λ 0
  set A := c • s + d • z
  rw [cobrackSquare_apply, dim4IdentityCocycle_sVec, areaBivector_eq, map_smul,
    LinearMap.smul_apply, bivectorCocycleBracket_wedge2, dim4IdentityCocycle_dEven,
    dim4IdentityCocycle_dOdd, bivectorWedgeVec_wedge2, bivectorWedgeVec_wedge2,
    wedge3_swap_right A d1 d2]
  simp only [A, wedge3_add_left, wedge3_smul_left]
  module

private lemma dim4IdentityCocycle_cobrackSquare_zVec (α β c d : ℝ) :
    cobrackSquare (dim4IdentityCocycle α β c d) (zVec 1 1 1 e2Λ 0) =
      (-4 * β * c) • wedge3 (R := ℝ) (sVec 1 1 1 e2Λ 0) (dOdd 1 1 1 e2Λ 0) (dEven 1 1 1 e2Λ 0) +
      (-4 * β * d) • wedge3 (R := ℝ) (zVec 1 1 1 e2Λ 0) (dOdd 1 1 1 e2Λ 0) (dEven 1 1 1 e2Λ 0) := by
  set s := sVec 1 1 1 e2Λ 0
  set z := zVec 1 1 1 e2Λ 0
  set d1 := dOdd 1 1 1 e2Λ 0
  set d2 := dEven 1 1 1 e2Λ 0
  set A := c • s + d • z
  rw [cobrackSquare_apply, dim4IdentityCocycle_zVec, areaBivector_eq, map_smul,
    LinearMap.smul_apply, bivectorCocycleBracket_wedge2, dim4IdentityCocycle_dEven,
    dim4IdentityCocycle_dOdd, bivectorWedgeVec_wedge2, bivectorWedgeVec_wedge2,
    wedge3_swap_right A d1 d2]
  simp only [A, wedge3_add_left, wedge3_smul_left]
  module

/-- **Table 1, Row 2** (exact co-Jacobi classification on `ℝs ⊕ ℝz ⊕ P₁`): for all `α, β, c, d : ℝ`,
`dim4IdentityCocycle α β c d` is an identity-type `1`-cocycle, and it defines a Lie bialgebra
if and only if either `A₁ = 0` (`c = d = 0`) or `R|_a = 0` (`α = β = 0`). -/
theorem dim4_identityType_isLieBialgebra_iff (α β c d : ℝ) :
    IsIdentityTypeCocycle (dim4IdentityCocycle α β c d) ∧
      (IsLieBialgebra (dim4IdentityCocycle α β c d) ↔ (c = 0 ∧ d = 0) ∨ (α = 0 ∧ β = 0)) := by
  have hcoc : IsLieOneCocycleWedge2 (dim4IdentityCocycle α β c d) := by
    have hsplit : dim4IdentityCocycle α β c d =
        ((sDual 1 1 1 e2Λ 0).smulRight (α • areaBivector 1 1 1 e2Λ 0) +
         (zDual 1 1 1 e2Λ 0).smulRight (β • areaBivector 1 1 1 e2Λ 0)) +
        ((dOddDual 1 1 1 e2Λ 0).smulRight
            (wedge2 (R := ℝ) (c • sVec 1 1 1 e2Λ 0 + d • zVec 1 1 1 e2Λ 0)
              (dOdd 1 1 1 e2Λ 0)) +
         (dEvenDual 1 1 1 e2Λ 0).smulRight
            (wedge2 (R := ℝ) (c • sVec 1 1 1 e2Λ 0 + d • zVec 1 1 1 e2Λ 0)
              (dEven 1 1 1 e2Λ 0))) := by
      ext x; simp [dim4IdentityCocycle, add_assoc]
    rw [hsplit]
    exact isLieOneCocycleWedge2_add
      (isLieOneCocycleWedge2_add
        (isLieOneCocycleWedge2_smulRight_invariant (sDual 1 1 1 e2Λ 0)
          (sDual_bracket_eq_zero 0) _
          (Submodule.smul_mem _ α (areaBivector_mem_invariantWedge2 0)))
        (isLieOneCocycleWedge2_smulRight_invariant (zDual 1 1 1 e2Λ 0)
          (zDual_bracket_eq_zero 0) _
          (Submodule.smul_mem _ β (areaBivector_mem_invariantWedge2 0))))
      (dim4IdentityCocycle_action_isCocycle c d)
  have hId : IsIdentityTypeCocycle (dim4IdentityCocycle α β c d) := by
    refine ⟨hcoc, fun a ha ↦ ?_, fun ℓ ↦ ?_⟩
    · rw [mem_aSubspace_iff, Submodule.mem_sup] at ha
      rcases ha with ⟨x, hx, y, hy, rfl⟩
      rw [map_add]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_induction
          (p := fun v _ ↦ dim4IdentityCocycle α β c d v ∈
            invariantWedge2 ℝ (FlatLieAlgebra 1 1 1 e2Λ))
          (by
            rintro _ ⟨i, rfl⟩
            rw [Subsingleton.elim i 0, dim4IdentityCocycle_sVec]
            exact Submodule.smul_mem _ α (areaBivector_mem_invariantWedge2 0))
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
          (fun t a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ t ha) hx
      · refine Submodule.span_induction
          (p := fun v _ ↦ dim4IdentityCocycle α β c d v ∈
            invariantWedge2 ℝ (FlatLieAlgebra 1 1 1 e2Λ))
          (by
            rintro _ ⟨j, rfl⟩
            rw [Subsingleton.elim j 0, dim4IdentityCocycle_zVec]
            exact Submodule.smul_mem _ β (areaBivector_mem_invariantWedge2 0))
          (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
          (fun t a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ t ha) hy
    · rw [Subsingleton.elim ℓ 0]
      exact ⟨c • sVec 1 1 1 e2Λ 0 + d • zVec 1 1 1 e2Λ 0,
        Submodule.add_mem _ (Submodule.smul_mem _ c (sVec_mem_aSubspace 0))
          (Submodule.smul_mem _ d (zVec_mem_aSubspace 0)),
        fun u hu ↦ dim4IdentityCocycle_on_weightPlane α β c d hu⟩
  refine ⟨hId, ?_⟩
  rw [isLieBialgebra_iff, ← cobrackSquare_eq_zero_iff]
  constructor
  · rintro ⟨_, hsq⟩
    have hs0 : cobrackSquare (dim4IdentityCocycle α β c d) (sVec 1 1 1 e2Λ 0) = 0 :=
      congrArg (fun f : FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ]
        ⋀[ℝ]^3 (FlatLieAlgebra 1 1 1 e2Λ) ↦ f (sVec 1 1 1 e2Λ 0)) hsq
    have hz0 : cobrackSquare (dim4IdentityCocycle α β c d) (zVec 1 1 1 e2Λ 0) = 0 :=
      congrArg (fun f : FlatLieAlgebra 1 1 1 e2Λ →ₗ[ℝ]
        ⋀[ℝ]^3 (FlatLieAlgebra 1 1 1 e2Λ) ↦ f (zVec 1 1 1 e2Λ 0)) hsq
    have hαc : α = 0 ∨ c = 0 := by
      have hp := congrArg (pairWedge3 (sDual 1 1 1 e2Λ 0) (dOddDual 1 1 1 e2Λ 0)
        (dEvenDual 1 1 1 e2Λ 0)) hs0
      rw [dim4IdentityCocycle_cobrackSquare_sVec] at hp
      simpa using hp
    have hαd : α = 0 ∨ d = 0 := by
      have hp := congrArg (pairWedge3 (zDual 1 1 1 e2Λ 0) (dOddDual 1 1 1 e2Λ 0)
        (dEvenDual 1 1 1 e2Λ 0)) hs0
      rw [dim4IdentityCocycle_cobrackSquare_sVec] at hp
      simpa using hp
    have hβc : β = 0 ∨ c = 0 := by
      have hp := congrArg (pairWedge3 (sDual 1 1 1 e2Λ 0) (dOddDual 1 1 1 e2Λ 0)
        (dEvenDual 1 1 1 e2Λ 0)) hz0
      rw [dim4IdentityCocycle_cobrackSquare_zVec] at hp
      simpa using hp
    have hβd : β = 0 ∨ d = 0 := by
      have hp := congrArg (pairWedge3 (zDual 1 1 1 e2Λ 0) (dOddDual 1 1 1 e2Λ 0)
        (dEvenDual 1 1 1 e2Λ 0)) hz0
      rw [dim4IdentityCocycle_cobrackSquare_zVec] at hp
      simpa using hp
    by_cases hα : α = 0
    · by_cases hβ : β = 0
      · exact Or.inr ⟨hα, hβ⟩
      · exact Or.inl ⟨hβc.resolve_left hβ, hβd.resolve_left hβ⟩
    · exact Or.inl ⟨hαc.resolve_left hα, hαd.resolve_left hα⟩
  · intro hpar
    refine ⟨hcoc, linearMap_flatLie_eq_zero_of_basis (cobrackSquare (dim4IdentityCocycle α β c d))
      (fun i ↦ ?_) (fun j ↦ ?_) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_)⟩
    · rw [Subsingleton.elim i 0, dim4IdentityCocycle_cobrackSquare_sVec]
      rcases hpar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [Subsingleton.elim j 0, dim4IdentityCocycle_cobrackSquare_zVec]
      rcases hpar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rw [Subsingleton.elim ℓ 0]
      exact dim4_identityType_cobrackSquare_on_plane_eq_zero hId (dOdd_mem_weightPlane 0)
    · rw [Subsingleton.elim ℓ 0]
      exact dim4_identityType_cobrackSquare_on_plane_eq_zero hId (dEven_mem_weightPlane 0)

/-- Case-1 discrepancy counterexample for **Table 1, Row 2** (`manuscript.tex:925`): the
identity-type `1`-cocycle `R = dim4IdentityCocycle 1 0 1 0` on `ℝs ⊕ ℝz ⊕ P₁` (`R(s) = ω₁`,
`R(z) = 0`, `R(u) = s ∧ u` with `A₁ = s`) has `R(A₁) ≠ 0` yet satisfies `{R, R}(u) = 0` identically
for all `u ∈ P₁`, while the actual co-Jacobi failure occurs on `s` (`{R, R}(s) ≠ 0`, so `R` is not
a Lie bialgebra). -/
theorem dim4_table1_cojacobi_typo_counterexample :
    let R := dim4IdentityCocycle 1 0 1 0
    IsIdentityTypeCocycle R ∧
    R (sVec 1 1 1 e2Λ 0) ≠ 0 ∧
    (∀ u ∈ weightPlane 1 1 1 e2Λ 0, cobrackSquare R u = 0) ∧
    cobrackSquare R (sVec 1 1 1 e2Λ 0) ≠ 0 ∧
    ¬ IsLieBialgebra R := by
  intro R
  have hiff := dim4_identityType_isLieBialgebra_iff 1 0 1 0
  refine ⟨hiff.1, ?_, fun u hu ↦ dim4_identityType_cobrackSquare_on_plane_eq_zero hiff.1 hu, ?_, ?_⟩
  · intro h0
    have hp := congrArg (pairWedge2 (dOddDual 1 1 1 e2Λ 0) (dEvenDual 1 1 1 e2Λ 0)) h0
    simp [R, areaBivector_eq] at hp
  · intro h0
    have hp := congrArg (pairWedge3 (sDual 1 1 1 e2Λ 0) (dOddDual 1 1 1 e2Λ 0)
      (dEvenDual 1 1 1 e2Λ 0)) h0
    rw [dim4IdentityCocycle_cobrackSquare_sVec] at hp
    simp at hp
  · intro hlb
    have hfalse := hiff.2.mp hlb
    norm_num at hfalse

end Dim4CentralExtension

/-! ### 3. Dimension 5 Resonant Model: `ℝs ⊕ P₁ ⊕ P₂` (Remark 4.3 & Table 1, Row 3) -/

section Dim5Resonant

/-- Characteristic matrix `Λ = !![1; 1]` of the `5`-dimensional resonant flat Lie algebra
`ℝs ⊕ P₁ ⊕ P₂` with coincident weights `λ₁ = λ₂` (`manuscript.tex:931`). -/
@[expose] def dim5ResonantΛ : Matrix (Fin 2) (Fin 1) ℝ := !![(1 : ℝ); 1]

/-- **Table 1, Row 3** (`manuscript.tex:932`): `dim5ResonantΛ = !![1; 1]` is a valid characteristic
matrix, but weight separation fails (`¬ IsMultiplicityFreeWeights` and `¬ IsV2Nondegenerate`). -/
theorem dim5Resonant_not_nondeg :
    IsCharacteristicMatrix dim5ResonantΛ ∧
    ¬ IsMultiplicityFreeWeights dim5ResonantΛ ∧
    ¬ IsV2Nondegenerate dim5ResonantΛ := by
  have hchar : IsCharacteristicMatrix dim5ResonantΛ := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro j h
      fin_cases j
      · have h0 := congrFun h 0; simp [dim5ResonantΛ] at h0
      · have h0 := congrFun h 0; simp [dim5ResonantΛ] at h0
    · refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
      fin_cases i
      have h0 := congrFun hg 0
      simpa [dim5ResonantΛ] using h0
    · refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
      fin_cases i
      have h0 := congrFun hg 0
      simpa [dim5ResonantΛ] using h0
  have hnotmf : ¬ IsMultiplicityFreeWeights dim5ResonantΛ := by
    intro h
    exact h 0 1 (by decide) 1 (Or.inl rfl) (by ext i; fin_cases i; simp [dim5ResonantΛ])
  exact ⟨hchar, hnotmf, fun h ↦ hnotmf h.1⟩

/-- **Remark 4.3 & Table 1, Row 3**: on the `5`-dimensional resonant flat Lie algebra
`ℝs ⊕ P₁ ⊕ P₂` (`λ₁ = λ₂`), the two mixed-plane bivectors `ω₁₂ = d₁ ∧ d₃ + d₂ ∧ d₄` and
`η₁₂ = d₁ ∧ d₄ - d₂ ∧ d₃` are nonzero `g`-invariant bivectors lying strictly outside
`⋀^2 z ⊕ (⊕_ℓ ℝ ω_ℓ)`. -/
theorem dim5Resonant_mixed_plane_invariantWedge2 :
    let g := FlatLieAlgebra 1 0 2 dim5ResonantΛ
    let d1 := dOdd 1 0 2 dim5ResonantΛ 0
    let d2 := dEven 1 0 2 dim5ResonantΛ 0
    let d3 := dOdd 1 0 2 dim5ResonantΛ 1
    let d4 := dEven 1 0 2 dim5ResonantΛ 1
    let ω₁₂ : ⋀[ℝ]^2 g := wedge2 (R := ℝ) d1 d3 + wedge2 (R := ℝ) d2 d4
    let η₁₂ : ⋀[ℝ]^2 g := wedge2 (R := ℝ) d1 d4 - wedge2 (R := ℝ) d2 d3
    ω₁₂ ∈ invariantWedge2 ℝ g ∧
    η₁₂ ∈ invariantWedge2 ℝ g ∧
    ω₁₂ ≠ 0 ∧
    η₁₂ ≠ 0 ∧
    ω₁₂ ∉ wedge2ZSubspace 1 0 2 dim5ResonantΛ ⊔ areaBivectorSpan 1 0 2 dim5ResonantΛ ∧
    η₁₂ ∉ wedge2ZSubspace 1 0 2 dim5ResonantΛ ⊔ areaBivectorSpan 1 0 2 dim5ResonantΛ := by
  intro g d1 d2 d3 d4 ω₁₂ η₁₂
  have hΛ0 : dim5ResonantΛ 0 0 = 1 := by simp [dim5ResonantΛ]
  have hΛ1 : dim5ResonantΛ 1 0 = 1 := by simp [dim5ResonantΛ]
  have hω_inv : ω₁₂ ∈ invariantWedge2 ℝ g := by
    refine adWedge2_eq_zero_of_basis (fun i ↦ ?_) (fun j ↦ Fin.elim0 j) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_)
    · rw [Subsingleton.elim i 0]
      simp only [ω₁₂, map_add, adWedge2_wedge2, d1, d2, d3, d4, bracket_sVec_dOdd,
        bracket_sVec_dEven, hΛ0, hΛ1, one_smul, neg_smul, wedge2_neg_left, wedge2_neg_right]
      abel
    · fin_cases ℓ <;> simp [ω₁₂, d1, d2, d3, d4, adWedge2_wedge2]
    · fin_cases ℓ <;> simp [ω₁₂, d1, d2, d3, d4, adWedge2_wedge2, bracket_dEven_dOdd]
  have hη_inv : η₁₂ ∈ invariantWedge2 ℝ g := by
    refine adWedge2_eq_zero_of_basis (fun i ↦ ?_) (fun j ↦ Fin.elim0 j) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_)
    · rw [Subsingleton.elim i 0]
      simp only [η₁₂, map_sub, adWedge2_wedge2, d1, d2, d3, d4, bracket_sVec_dOdd,
        bracket_sVec_dEven, hΛ0, hΛ1, one_smul, neg_smul, wedge2_neg_left, wedge2_neg_right]
      abel
    · fin_cases ℓ <;> simp [η₁₂, d1, d2, d3, d4, adWedge2_wedge2]
    · fin_cases ℓ <;> simp [η₁₂, d1, d2, d3, d4, adWedge2_wedge2, bracket_dEven_dOdd]
  have hω_pair : pairWedge2 (dOddDual 1 0 2 dim5ResonantΛ 0)
      (dOddDual 1 0 2 dim5ResonantΛ 1) ω₁₂ = 1 := by
    simp [ω₁₂, d1, d2, d3, d4]
  have hη_pair : pairWedge2 (dOddDual 1 0 2 dim5ResonantΛ 0)
      (dEvenDual 1 0 2 dim5ResonantΛ 1) η₁₂ = 1 := by
    simp [η₁₂, d1, d2, d3, d4]
  have hω_ne : ω₁₂ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hω_pair; norm_num at hω_pair
  have hη_ne : η₁₂ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hη_pair; norm_num at hη_pair
  have hbot : wedge2ZSubspace 1 0 2 dim5ResonantΛ ⊔ areaBivectorSpan 1 0 2 dim5ResonantΛ =
      areaBivectorSpan 1 0 2 dim5ResonantΛ := by
    rw [wedge2ZSubspace_eq_bot_of_l0_le_one (by omega), bot_sup_eq]
  have hω_not : ω₁₂ ∉ wedge2ZSubspace 1 0 2 dim5ResonantΛ ⊔
      areaBivectorSpan 1 0 2 dim5ResonantΛ := by
    rw [hbot]
    intro hmem
    have h0 := pairWedge2_dOddDual_dOddDual_eq_zero_of_mem_areaBivectorSpan hmem 0 1
    linarith
  have hη_not : η₁₂ ∉ wedge2ZSubspace 1 0 2 dim5ResonantΛ ⊔
      areaBivectorSpan 1 0 2 dim5ResonantΛ := by
    rw [hbot]
    intro hmem
    have hle : areaBivectorSpan 1 0 2 dim5ResonantΛ ≤
        LinearMap.ker (pairWedge2 (dOddDual 1 0 2 dim5ResonantΛ 0)
          (dEvenDual 1 0 2 dim5ResonantΛ 1)) := by
      rw [areaBivectorSpan_le_iff]
      intro ℓ
      rw [LinearMap.mem_ker]
      fin_cases ℓ <;> simp [areaBivector_eq]
    have h0 : pairWedge2 (dOddDual 1 0 2 dim5ResonantΛ 0)
        (dEvenDual 1 0 2 dim5ResonantΛ 1) η₁₂ = 0 := LinearMap.mem_ker.mp (hle hmem)
    linarith
  exact ⟨hω_inv, hη_inv, hω_ne, hη_ne, hω_not, hη_not⟩

/-- Pure-`R` mixed-plane `1`-cocycle `R(x) = s^*(x) (d₁ ∧ d₃ + d₂ ∧ d₄)` on the `5`-dimensional
resonant flat Lie algebra `ℝs ⊕ P₁ ⊕ P₂` (`Remark 4.3` & `Table 1, Row 3`). -/
noncomputable def dim5ResonantMixedCocycle :
    FlatLieAlgebra 1 0 2 dim5ResonantΛ →ₗ[ℝ]
      ⋀[ℝ]^2 (FlatLieAlgebra 1 0 2 dim5ResonantΛ) :=
  (sDual 1 0 2 dim5ResonantΛ 0).smulRight
    (wedge2 (R := ℝ) (dOdd 1 0 2 dim5ResonantΛ 0) (dOdd 1 0 2 dim5ResonantΛ 1) +
     wedge2 (R := ℝ) (dEven 1 0 2 dim5ResonantΛ 0) (dEven 1 0 2 dim5ResonantΛ 1))

@[simp] theorem dim5ResonantMixedCocycle_apply (x : FlatLieAlgebra 1 0 2 dim5ResonantΛ) :
    dim5ResonantMixedCocycle x =
      sDual 1 0 2 dim5ResonantΛ 0 x •
        (wedge2 (R := ℝ) (dOdd 1 0 2 dim5ResonantΛ 0) (dOdd 1 0 2 dim5ResonantΛ 1) +
         wedge2 (R := ℝ) (dEven 1 0 2 dim5ResonantΛ 0) (dEven 1 0 2 dim5ResonantΛ 1)) := by
  rfl

/-- **Remark 4.3 & Table 1, Row 3** (`manuscript.tex:463–465, 933–935`): on the `5`-dimensional
resonant model `ℝs ⊕ P₁ ⊕ P₂`, `dim5ResonantMixedCocycle` is a genuine Lie bialgebra `1`-cocycle
with nonzero mixed-plane `P₁ ∧ P₂` image outside `⋀^2 z ⊕ (⊕_ℓ ℝ ω_ℓ)`, whose dual bracket on
`g*` is non-abelian and `2`-step nilpotent (Heisenberg-type). -/
theorem dim5Resonant_mixed_plane_cocycle :
    let R := dim5ResonantMixedCocycle
    IsLieOneCocycleWedge2 R ∧
    IsLieBialgebra R ∧
    R (sVec 1 0 2 dim5ResonantΛ 0) ≠ 0 ∧
    R (sVec 1 0 2 dim5ResonantΛ 0) ∉
      wedge2ZSubspace 1 0 2 dim5ResonantΛ ⊔ areaBivectorSpan 1 0 2 dim5ResonantΛ ∧
    (∀ α β γ : Module.Dual ℝ (FlatLieAlgebra 1 0 2 dim5ResonantΛ),
      dualBracketOfCocycle R α (dualBracketOfCocycle R β γ) = 0) ∧
    dualBracketOfCocycle R (dOddDual 1 0 2 dim5ResonantΛ 0)
      (dOddDual 1 0 2 dim5ResonantΛ 1) = sDual 1 0 2 dim5ResonantΛ 0 ∧
    dualBracketOfCocycle R (dEvenDual 1 0 2 dim5ResonantΛ 0)
      (dEvenDual 1 0 2 dim5ResonantΛ 1) = sDual 1 0 2 dim5ResonantΛ 0 := by
  intro R
  have hinv := dim5Resonant_mixed_plane_invariantWedge2
  set ω₁₂ : ⋀[ℝ]^2 (FlatLieAlgebra 1 0 2 dim5ResonantΛ) :=
    wedge2 (R := ℝ) (dOdd 1 0 2 dim5ResonantΛ 0) (dOdd 1 0 2 dim5ResonantΛ 1) +
    wedge2 (R := ℝ) (dEven 1 0 2 dim5ResonantΛ 0) (dEven 1 0 2 dim5ResonantΛ 1)
  have hcoc : IsLieOneCocycleWedge2 R :=
    isLieOneCocycleWedge2_smulRight_invariant (sDual 1 0 2 dim5ResonantΛ 0)
      (sDual_bracket_eq_zero 0) ω₁₂ hinv.1
  have hdual_eq : ∀ β γ : Module.Dual ℝ (FlatLieAlgebra 1 0 2 dim5ResonantΛ),
      dualBracketOfCocycle R β γ = pairWedge2 β γ ω₁₂ • sDual 1 0 2 dim5ResonantΛ 0 := by
    intro β γ
    ext x
    simp only [R, ω₁₂, dualBracketOfCocycle_apply, dim5ResonantMixedCocycle_apply, map_smul,
      smul_eq_mul, LinearMap.smul_apply, map_add, pairWedge2_wedge2]
    ring
  have hnilp : ∀ α β γ : Module.Dual ℝ (FlatLieAlgebra 1 0 2 dim5ResonantΛ),
      dualBracketOfCocycle R α (dualBracketOfCocycle R β γ) = 0 := by
    intro α β γ
    rw [hdual_eq β γ, map_smul, hdual_eq α (sDual 1 0 2 dim5ResonantΛ 0)]
    have hzero : pairWedge2 α (sDual 1 0 2 dim5ResonantΛ 0) ω₁₂ = 0 := by
      simp [ω₁₂]
    rw [hzero, zero_smul, smul_zero]
  have hdualLie : IsDualLieBracket R := by
    rw [isDualLieBracket_iff]
    intro α β γ
    rw [hnilp α β γ, hnilp β γ α, hnilp γ α β, add_zero, add_zero]
  have hRs : R (sVec 1 0 2 dim5ResonantΛ 0) = ω₁₂ := by
    simp [R, ω₁₂]
  have hbr1 : dualBracketOfCocycle R (dOddDual 1 0 2 dim5ResonantΛ 0)
      (dOddDual 1 0 2 dim5ResonantΛ 1) = sDual 1 0 2 dim5ResonantΛ 0 := by
    rw [hdual_eq]
    simp [ω₁₂]
  have hbr2 : dualBracketOfCocycle R (dEvenDual 1 0 2 dim5ResonantΛ 0)
      (dEvenDual 1 0 2 dim5ResonantΛ 1) = sDual 1 0 2 dim5ResonantΛ 0 := by
    rw [hdual_eq]
    simp [ω₁₂]
  exact ⟨hcoc, (isLieBialgebra_iff R).mpr ⟨hcoc, hdualLie⟩, hRs.symm ▸ hinv.2.2.1,
    hRs.symm ▸ hinv.2.2.2.2.1, hnilp, hbr1, hbr2⟩

end Dim5Resonant

end Papers.arxiv_2310_12966
