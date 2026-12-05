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

public import Papers.arxiv_2310_12966.SchoutenBracket
public import Papers.arxiv_2310_12966.WeightInvariants
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Yang–Baxter Loci on Flat Lie Algebras

This module formalizes Section 6 of Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and
Their Poisson-Lie Groups* (`arXiv:2310.12966v2`, lines 759–779), under standard Lean axioms.

## Main results

* `Papers.arxiv_2310_12966.pairWedge3_zDual_schoutenBracket_eq_zero`: every Schouten bracket
  `[r₁, r₂]` on a flat Lie algebra has vanishing `⋀^3 z` projection.
* `Papers.arxiv_2310_12966.thm_invariantSchouten`: **Theorem 6.1** (`thm:invariantSchouten`,
  `eq:SchoutenInv`) characterizing invariant Schouten squares `[r, r] ∈ (⋀^3 g)^g` as those lying
  in `(⊕_ℓ s_ℓ ∧ ℝ ω_ℓ) ⊔ (⊕_ℓ z ∧ ℝ ω_ℓ)`.
* `Papers.arxiv_2310_12966.isQuasiTriangular_iff_schoutenBracket_mem`: characterization of the
  quasi-triangular Yang–Baxter locus on nondegenerate flat Lie algebras.
* `Papers.arxiv_2310_12966.exists_nontrivial_quasiTriangular_e2`: non-vacuity witness showing
  a genuine non-triangular quasi-triangular `r`-matrix on `e(2)`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Section 6.
-/

public section

namespace Papers.arxiv_2310_12966

section YangBaxterLoci

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- Every Lie bracket in `FlatLieAlgebra k₀ l₀ m Λ` has zero `z`-coordinates. -/
theorem zDual_bracket_eq_zero (j : Fin l₀) (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    zDual k₀ l₀ m Λ j ⁅x, y⁆ = 0 := by
  simp [flatLieAlgebra_bracket, zDual_apply, flatLieBracket_inr_inl]

/-- Every Schouten bracket `[r₁, r₂]` of bivectors on a flat Lie algebra pairs to zero against any
triple `(z_i^*, z_j^*, z_k^*)` of central dual functionals. -/
theorem pairWedge3_zDual_schoutenBracket_eq_zero (i j k : Fin l₀)
    (r₁ r₂ : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    pairWedge3 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) (zDual k₀ l₀ m Λ k)
      (schoutenBracket (R := ℝ) r₁ r₂) = 0 := by
  let F : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ]
      ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ] ℝ :=
    { toFun := fun X ↦
        (pairWedge3 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) (zDual k₀ l₀ m Λ k)).comp
          (schoutenBracket (R := ℝ) X)
      map_add' := fun X₁ X₂ ↦ LinearMap.ext fun Y ↦ by
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun c X ↦ LinearMap.ext fun Y ↦ by
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  have hF : F = 0 := by
    apply linearMap_wedge2_ext; intro x₁ x₂
    apply linearMap_wedge2_ext; intro y₁ y₂
    change pairWedge3 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) (zDual k₀ l₀ m Λ k)
      (schoutenBracket (R := ℝ) (wedge2 (R := ℝ) x₁ x₂) (wedge2 (R := ℝ) y₁ y₂)) = 0
    rw [schoutenBracket_wedge2_wedge2, map_add, map_sub, map_sub,
      pairWedge3_wedge3, pairWedge3_wedge3, pairWedge3_wedge3, pairWedge3_wedge3]
    simp only [zDual_bracket_eq_zero, zero_mul, mul_zero, sub_self, add_zero]
  exact congrArg (fun g : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ]
      ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ) →ₗ[ℝ] ℝ ↦ g r₁ r₂) hF

private lemma pairWedge3_zDual_mem_area_eq_zero (i j k : Fin l₀)
    {Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hΘ : Θ ∈ zWedgeAreaSubspace k₀ l₀ m Λ ⊔ sEllWedgeAreaSubspace k₀ l₀ m Λ) :
    pairWedge3 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) (zDual k₀ l₀ m Λ k) Θ = 0 := by
  rw [Submodule.mem_sup] at hΘ
  rcases hΘ with ⟨Θ₁, hΘ₁, Θ₂, hΘ₂, rfl⟩
  rw [map_add]
  have h1 : pairWedge3 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) (zDual k₀ l₀ m Λ k) Θ₁ = 0 :=
    Submodule.span_induction
      (by rintro _ ⟨p, ℓ, rfl⟩; simp [pairWedge3_wedge3])
      (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hΘ₁
  have h2 : pairWedge3 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) (zDual k₀ l₀ m Λ k) Θ₂ = 0 :=
    Submodule.span_induction
      (by rintro _ ⟨ℓ, s, _, rfl⟩; simp [pairWedge3_wedge3])
      (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hΘ₂
  rw [h1, h2, add_zero]

private lemma coordDual_zVec_eq_zero_of_not_z (a : FlatLieIndex k₀ l₀ m)
    (ha : match a with | Sum.inr (Sum.inl _) => False | _ => True) (j : Fin l₀) :
    coordDual k₀ l₀ m Λ a (zVec k₀ l₀ m Λ j) = 0 := by
  rw [coordDual_apply]
  rcases a with i | l | ⟨ℓ, p⟩
  · simp [zVec_apply]
  · exact False.elim ha
  · fin_cases p <;> simp [zVec_apply]

private lemma pairWedge3_mem_wedge3Z_eq_zero_of_not_z
    {α : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)} (hα : α ∈ wedge3ZSubspace k₀ l₀ m Λ)
    (a b c : FlatLieIndex k₀ l₀ m)
    (hnot : (match a with | Sum.inr (Sum.inl _) => False | _ => True) ∨
            (match b with | Sum.inr (Sum.inl _) => False | _ => True) ∨
            (match c with | Sum.inr (Sum.inl _) => False | _ => True)) :
    pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) α = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
    (fun _ _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) hα
  rintro _ ⟨i, j, k, rfl⟩
  rw [pairWedge3_wedge3]
  rcases hnot with ha | hb | hc
  · simp [coordDual_zVec_eq_zero_of_not_z a ha]
  · simp [coordDual_zVec_eq_zero_of_not_z b hb]
  · simp [coordDual_zVec_eq_zero_of_not_z c hc]

private lemma eq_zero_of_mem_wedge3ZSubspace_of_pairWedge3_zDual_eq_zero
    {α : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)} (hα : α ∈ wedge3ZSubspace k₀ l₀ m Λ)
    (hpair : ∀ i j k : Fin l₀,
      pairWedge3 (zDual k₀ l₀ m Λ i) (zDual k₀ l₀ m Λ j) (zDual k₀ l₀ m Λ k) α = 0) :
    α = 0 := by
  rw [← wedge3_reconstruct α]
  have hsum : ∀ a b c : FlatLieIndex k₀ l₀ m,
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) α = 0 := by
    intro a b c
    rcases a with _ | i | ⟨_, _⟩
    · exact pairWedge3_mem_wedge3Z_eq_zero_of_not_z hα _ _ _ (Or.inl trivial)
    · rcases b with _ | j | ⟨_, _⟩
      · exact pairWedge3_mem_wedge3Z_eq_zero_of_not_z hα _ _ _ (Or.inr (Or.inl trivial))
      · rcases c with _ | k | ⟨_, _⟩
        · exact pairWedge3_mem_wedge3Z_eq_zero_of_not_z hα _ _ _ (Or.inr (Or.inr trivial))
        · have heq : ∀ l : Fin l₀,
              coordDual k₀ l₀ m Λ (Sum.inr (Sum.inl l)) = zDual k₀ l₀ m Λ l :=
            fun l ↦ LinearMap.ext fun _ ↦ rfl
          rw [heq i, heq j, heq k]
          exact hpair i j k
        · exact pairWedge3_mem_wedge3Z_eq_zero_of_not_z hα _ _ _ (Or.inr (Or.inr trivial))
      · exact pairWedge3_mem_wedge3Z_eq_zero_of_not_z hα _ _ _ (Or.inr (Or.inl trivial))
    · exact pairWedge3_mem_wedge3Z_eq_zero_of_not_z hα _ _ _ (Or.inl trivial)
  simp [hsum]

/-- **Theorem 6.1** (`thm:invariantSchouten`, `eq:SchoutenInv` of `arXiv:2310.12966v2`): on a
nondegenerate flat Lie algebra, the Schouten square `[r, r]` of any bivector `r ∈ ⋀^2 g` is
`g`-invariant if and only if it lies in `(⊕_ℓ s_ℓ ∧ ℝ ω_ℓ) ⊔ (⊕_ℓ z ∧ ℝ ω_ℓ)`. -/
theorem thm_invariantSchouten (hΛ : IsCharacteristicMatrix Λ) (hnd : IsV2Nondegenerate Λ)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    schoutenBracket (R := ℝ) r r ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ) ↔
      schoutenBracket (R := ℝ) r r ∈
        sEllWedgeAreaSubspace k₀ l₀ m Λ ⊔ zWedgeAreaSubspace k₀ l₀ m Λ := by
  rw [prop_inv3_v2 hΛ hnd]
  constructor
  · intro hmem
    rw [sup_assoc, Submodule.mem_sup] at hmem
    rcases hmem with ⟨α, hα, β, hβ, hsum⟩
    have hα_zero : α = 0 := by
      refine eq_zero_of_mem_wedge3ZSubspace_of_pairWedge3_zDual_eq_zero hα fun i j k ↦ ?_
      have htot := pairWedge3_zDual_schoutenBracket_eq_zero (Λ := Λ) i j k r r
      rw [← hsum, map_add, pairWedge3_zDual_mem_area_eq_zero i j k hβ, add_zero] at htot
      exact htot
    rw [hα_zero, zero_add] at hsum
    rw [← hsum, sup_comm]
    exact hβ
  · intro hmem
    rw [sup_comm] at hmem
    rw [sup_assoc]
    exact Submodule.mem_sup_right hmem

/-- Quasi-triangularity of a coboundary structure `ad r` on a nondegenerate flat Lie algebra is
equivalent to `[r, r] ∈ (⊕_ℓ s_ℓ ∧ ℝ ω_ℓ) ⊔ (⊕_ℓ z ∧ ℝ ω_ℓ)`. -/
theorem isQuasiTriangular_iff_schoutenBracket_mem (hΛ : IsCharacteristicMatrix Λ)
    (hnd : IsV2Nondegenerate Λ) (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) :
    IsLieBialgebra (adCoboundary (R := ℝ) r) ↔
      schoutenBracket (R := ℝ) r r ∈
        sEllWedgeAreaSubspace k₀ l₀ m Λ ⊔ zWedgeAreaSubspace k₀ l₀ m Λ := by
  rw [isLieBialgebra_adCoboundary_iff_mem_invariantWedge3, thm_invariantSchouten hΛ hnd]

/-- Concrete non-vacuity witness on `e(2) = FlatLieAlgebra 1 0 1 !![1]`: the bivector
`r = s_0 ∧ d_1` satisfies `[r, r] = 2 • (s_0 ∧ d_1 ∧ d_2) ≠ 0`, yielding a non-triangular
quasi-triangular Lie bialgebra structure in the invariant Schouten locus. -/
theorem exists_nontrivial_quasiTriangular_e2 :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    IsCharacteristicMatrix Λ ∧ IsV2Nondegenerate Λ ∧
    ∃ r : ⋀[ℝ]^2 (FlatLieAlgebra 1 0 1 Λ),
      schoutenBracket (R := ℝ) r r ≠ 0 ∧
      schoutenBracket (R := ℝ) r r ∈
        sEllWedgeAreaSubspace 1 0 1 Λ ⊔ zWedgeAreaSubspace 1 0 1 Λ ∧
      IsQuasiTriangularBialgebra (adCoboundary (R := ℝ) r) := by
  intro Λ
  have hchar : IsCharacteristicMatrix Λ :=
    ⟨by omega,
     fun j h0 ↦ by fin_cases j; simpa [Λ] using congrFun h0 0,
     Fintype.linearIndependent_iff.mpr fun g hg i ↦ by fin_cases i; simpa [Λ] using congrFun hg 0,
     Fintype.linearIndependent_iff.mpr fun g hg i ↦ by fin_cases i; simpa [Λ] using congrFun hg 0⟩
  have hnd : IsV2Nondegenerate Λ :=
    ⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
     fun i j _ hij ↦ absurd (Subsingleton.elim i j) hij⟩
  let r : ⋀[ℝ]^2 (FlatLieAlgebra 1 0 1 Λ) := wedge2 (R := ℝ) (sVec 1 0 1 Λ 0) (dOdd 1 0 1 Λ 0)
  have hrr : schoutenBracket (R := ℝ) r r =
      (2 : ℝ) • wedge3 (R := ℝ) (sVec 1 0 1 Λ 0) (dOdd 1 0 1 Λ 0) (dEven 1 0 1 Λ 0) := by
    have hneg_l : ∀ x y z : FlatLieAlgebra 1 0 1 Λ,
        wedge3 (R := ℝ) (-x) y z = -wedge3 (R := ℝ) x y z := fun x y z ↦ by
      rw [← neg_one_smul ℝ x, wedge3_smul_left, neg_one_smul ℝ]
    simp only [r, schoutenBracket_wedge2_wedge2, bracket_sVec_sVec, bracket_sVec_dOdd,
      bracket_dOdd_dOdd, show Λ 0 0 = 1 by simp [Λ], one_smul,
      show ⁅dOdd 1 0 1 Λ 0, sVec 1 0 1 Λ 0⁆ = -(dEven 1 0 1 Λ 0) by
        rw [← lie_skew, bracket_sVec_dOdd, show Λ 0 0 = 1 by simp [Λ], one_smul],
      wedge3_zero_left, hneg_l, zero_sub, add_zero]
    rw [wedge3_swap_left (R := ℝ) (dOdd 1 0 1 Λ 0) (dEven 1 0 1 Λ 0) (sVec 1 0 1 Λ 0),
      wedge3_swap_right (R := ℝ) (dOdd 1 0 1 Λ 0) (sVec 1 0 1 Λ 0) (dEven 1 0 1 Λ 0),
      wedge3_swap_left (R := ℝ) (sVec 1 0 1 Λ 0) (dOdd 1 0 1 Λ 0) (dEven 1 0 1 Λ 0),
      wedge3_swap_left (R := ℝ) (sVec 1 0 1 Λ 0) (dEven 1 0 1 Λ 0) (dOdd 1 0 1 Λ 0),
      wedge3_swap_right (R := ℝ) (sVec 1 0 1 Λ 0) (dOdd 1 0 1 Λ 0) (dEven 1 0 1 Λ 0)]
    have h2 : ∀ x : ⋀[ℝ]^3 (FlatLieAlgebra 1 0 1 Λ),
        - - -(-x) - - -(-x) = (2 : ℝ) • x := fun x ↦ by
      rw [neg_neg, neg_neg, sub_neg_eq_add, show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact h2 _
  have hne : schoutenBracket (R := ℝ) r r ≠ 0 := by
    intro h0
    have hp := congrArg (pairWedge3 (sDual 1 0 1 Λ 0) (dOddDual 1 0 1 Λ 0) (dEvenDual 1 0 1 Λ 0)) h0
    rw [hrr, map_smul, pairWedge3_wedge3] at hp
    simp at hp
  have hmem : schoutenBracket (R := ℝ) r r ∈
      sEllWedgeAreaSubspace 1 0 1 Λ ⊔ zWedgeAreaSubspace 1 0 1 Λ := by
    rw [hrr]
    refine Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨0, sVec 1 0 1 Λ 0, (mem_sEllSubspace_iff 0).mpr ⟨sVec_mem_sSubspace 0, fun ℓ' hne' ↦
        absurd (Subsingleton.elim ℓ' 0) hne'⟩, rfl⟩))
  have hqt : IsQuasiTriangularBialgebra (adCoboundary (R := ℝ) r) :=
    (isQuasiTriangularBialgebra_def _).mpr ⟨r, rfl, (thm_invariantSchouten hchar hnd r).mpr hmem⟩
  exact ⟨hchar, hnd, r, hne, hmem, hqt⟩

end YangBaxterLoci

end Papers.arxiv_2310_12966
