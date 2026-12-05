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

public import Papers.arxiv_2310_12966.BigBracketMC
public import Papers.arxiv_2310_12966.WeightInvariants
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Splitting Theorem for Lie Bialgebras on Flat Lie Algebras

This module formalizes Sections 5.2–5.3 of Amine Bahayou, *Bialgebra Structures on Flat Lie
Algebras and Their Poisson-Lie Groups* (`arXiv:2310.12966v2`, lines 560–756), under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2310_12966.IsIdentityTypeCocycle`: Hypothesis `(H2)` (identity-type
  normalization of a `1`-cocycle `R` on a flat Lie algebra).

## Main results

* `Papers.arxiv_2310_12966.cobrackSquare_on_weightPlane`: exact obstruction formula
  `cobrackSquare R u = (-2) • bivectorWedgeVec (R A) u` on weight planes `P_ℓ`.
* `Papers.arxiv_2310_12966.thm_splitting`, `thm_splitting_bialgebra`: **Theorem 5.6**
  (`thm:splitting`), decoupling the Maurer–Cartan condition `{ξ, ξ} = 0` for `ξ = ad r + R`
  under `(H1)` and `(H2)` into `{R, R} = 0` and `δΨ = 0` (equivalently `Ψ ∈ (⋀^3 g)^g`).
* `Papers.arxiv_2310_12966.cor_splitting`: **Corollary 5.7** (`cor:splitting`), including the
  `R = 0` specialization recovering the quasi-triangular condition `[r, r] ∈ (⋀^3 g)^g`.
* `Papers.arxiv_2310_12966.rem_counterexample_without_H2`: **Remark 5.5** (`rem:counterexample`),
  showing that the splitting fails when `R` carries a `J_2`-type component violating `(H2)`.
* `Papers.arxiv_2310_12966.exists_splitting_witness`: non-vacuity witness exhibiting nonzero
  `r` and `R` satisfying `(H1)`, `(H2)`, and `IsLieBialgebra (adCoboundary r + R)`.

## References

* Amine Bahayou, *Bialgebra Structures on Flat Lie Algebras and Their Poisson-Lie Groups*,
  `arXiv:2310.12966v2`, Sections 5.2–5.3.
-/

public section

namespace Papers.arxiv_2310_12966

/-! ### 1. Chevalley–Eilenberg Kernel and Exterior Derivation Identities -/

section ExteriorHelpers

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The Chevalley–Eilenberg differential `δ` vanishes on `encodeTrivector Θ` if and only if
`Θ ∈ (⋀^3 L)^L`. -/
theorem ceDiff_encodeTrivector_eq_zero_iff [FiniteDimensional ℝ L] (Θ : ⋀[ℝ]^3 L) :
    ceDiff (encodeTrivector Θ) = 0 ↔ Θ ∈ invariantWedge3 ℝ L := by
  rw [ceDiff_encodeTrivector, ← map_zero (encodeTrivectorMap (V := L)),
    encodeTrivectorMap_injective.eq_iff, LinearMap.ext_iff, mem_invariantWedge3_iff]
  simp only [adCoboundaryWedge3_apply, LinearMap.zero_apply]

/-- Adjoint derivation rule for `bivectorWedgeVec`:
`ad_x (ω ∧ u) = (ad_x ω) ∧ u + ω ∧ [x, u]`. -/
theorem adWedge3_bivectorWedgeVec (x u : L) (ω : ⋀[ℝ]^2 L) :
    adWedge3 (R := ℝ) x (bivectorWedgeVec ω u) =
      bivectorWedgeVec (adWedge2 (R := ℝ) x ω) u + bivectorWedgeVec ω ⁅x, u⁆ := by
  have h : (adWedge3 (R := ℝ) x).comp ((bivectorWedgeVec (V := L)).flip u) =
      ((bivectorWedgeVec (V := L)).flip u).comp (adWedge2 (R := ℝ) x) +
        (bivectorWedgeVec (V := L)).flip ⁅x, u⁆ := by
    apply linearMap_wedge2_ext; intro a b
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply,
      bivectorWedgeVec_wedge2, adWedge3_wedge3, adWedge2_wedge2, map_add]
  exact congrArg (fun f : ⋀[ℝ]^2 L →ₗ[ℝ] ⋀[ℝ]^3 L ↦ f ω) h

/-- Equivariance of `bivectorCocycleBracket`: if `R` intertwines `ad_x`, then
`ad_x {r, R} = {ad_x r, R}`. -/
theorem adWedge3_bivectorCocycleBracket_of_equivariant (x : L) (R : L →ₗ[ℝ] ⋀[ℝ]^2 L)
    (heq : ∀ y : L, R ⁅x, y⁆ = adWedge2 (R := ℝ) x (R y)) (r : ⋀[ℝ]^2 L) :
    adWedge3 (R := ℝ) x (bivectorCocycleBracket r R) =
      bivectorCocycleBracket (adWedge2 (R := ℝ) x r) R := by
  have h : (adWedge3 (R := ℝ) x).comp ((bivectorCocycleBracket (V := L)).flip R) =
      ((bivectorCocycleBracket (V := L)).flip R).comp (adWedge2 (R := ℝ) x) := by
    apply linearMap_wedge2_ext; intro y₁ y₂
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, bivectorCocycleBracket_wedge2,
      map_sub, adWedge3_bivectorWedgeVec, adWedge2_wedge2, map_add, ← heq]
    abel
  exact congrArg (fun f : ⋀[ℝ]^2 L →ₗ[ℝ] ⋀[ℝ]^3 L ↦ f r) h

end ExteriorHelpers

/-! ### 2. Hypothesis (H2): Identity-Type Normalization -/

section IdentityTypeCocycle

/-- Hypothesis `(H2)` (`manuscript.tex:571–579`): a `1`-cocycle `R ∈ Z^1(g, ⋀^2 g)` of
identity type sends `a` into `(⋀^2 g)^g` and acts on each weight plane `P_ℓ` as
`R u = A_ℓ ∧ u` for some `A_ℓ ∈ a`. -/
@[expose] def IsIdentityTypeCocycle {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) : Prop :=
  IsLieOneCocycleWedge2 R ∧
  (∀ a ∈ aSubspace k₀ l₀ m Λ, R a ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) ∧
  ∀ ℓ : Fin m, ∃ A ∈ aSubspace k₀ l₀ m Λ,
    ∀ u ∈ weightPlane k₀ l₀ m Λ ℓ, R u = wedge2 (R := ℝ) A u

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- The zero cocycle satisfies `(H2)`. -/
theorem isIdentityTypeCocycle_zero :
    IsIdentityTypeCocycle (0 : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ]
      ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) := by
  refine ⟨?_, fun _ _ ↦ Submodule.zero_mem _, fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ ?_⟩⟩
  · rw [isLieOneCocycleWedge2_def]; intro x y; simp
  · simp

/-- Under `(H2)`, `R` is `s`-equivariant: `R [s, x] = ad_s (R x)` for all `s ∈ s` and `x ∈ g`. -/
theorem isIdentityTypeCocycle_s_equivariant
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsIdentityTypeCocycle R) {s : FlatLieAlgebra k₀ l₀ m Λ}
    (hs : s ∈ sSubspace k₀ l₀ m Λ) (x : FlatLieAlgebra k₀ l₀ m Λ) :
    R ⁅s, x⁆ = adWedge2 (R := ℝ) s (R x) := by
  have hcoc := hR.1
  rw [isLieOneCocycleWedge2_def] at hcoc
  have hinv := mem_invariantWedge2_iff.mp (hR.2.1 s (Submodule.mem_sup_left hs)) x
  rw [hcoc s x, hinv, sub_zero]

/-- Under `(H2)`, `{R, R}(s)` is `s`-invariant for every `s ∈ s`. -/
theorem cobrackSquare_mem_sInvariantWedge3_of_mem_sSubspace
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hR : IsIdentityTypeCocycle R) {s : FlatLieAlgebra k₀ l₀ m Λ}
    (hs : s ∈ sSubspace k₀ l₀ m Λ) :
    cobrackSquare R s ∈ sInvariantWedge3 k₀ l₀ m Λ := by
  rw [mem_sInvariantWedge3_iff]
  intro i
  rw [cobrackSquare_apply, map_smul,
    adWedge3_bivectorCocycleBracket_of_equivariant (sVec k₀ l₀ m Λ i) R
      (fun y ↦ isIdentityTypeCocycle_s_equivariant hR (sVec_mem_sSubspace i) y)]
  have hRs : adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (R s) = 0 :=
    mem_invariantWedge2_iff.mp (hR.2.1 s (Submodule.mem_sup_left hs)) (sVec k₀ l₀ m Λ i)
  rw [hRs, map_zero, LinearMap.zero_apply, smul_zero]

/-- Obstruction formula on weight planes (`manuscript.tex:686`): if `R u = A ∧ u` on `P_ℓ`,
then `cobrackSquare R u = (-2) • (R A ∧ u)` for every `u ∈ P_ℓ`. -/
theorem cobrackSquare_on_weightPlane
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (ℓ : Fin m) {A : FlatLieAlgebra k₀ l₀ m Λ}
    (hRu : ∀ u ∈ weightPlane k₀ l₀ m Λ ℓ, R u = wedge2 (R := ℝ) A u)
    {u : FlatLieAlgebra k₀ l₀ m Λ} (hu : u ∈ weightPlane k₀ l₀ m Λ ℓ) :
    cobrackSquare R u = (-2 : ℝ) • bivectorWedgeVec (R A) u := by
  rw [cobrackSquare_apply, hRu u hu, bivectorCocycleBracket_wedge2, hRu u hu,
    bivectorWedgeVec_wedge2, wedge3_self_outer, zero_sub, smul_neg, ← neg_smul]

end IdentityTypeCocycle

/-! ### 3. Steps 1–4 of the Splitting Theorem (Theorem 5.6) -/

section SplittingSteps

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

private noncomputable def trivectorInner (X Y : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) : ℝ :=
  ∑ a : FlatLieIndex k₀ l₀ m, ∑ b : FlatLieIndex k₀ l₀ m, ∑ c : FlatLieIndex k₀ l₀ m,
    pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
    pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y

private lemma sum_coordDual_ad_sVec_skew (i : Fin k₀)
    (F G : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ) → ℝ)
    (hF0 : F 0 = 0) (hFsmul : ∀ (c : ℝ) α, F (c • α) = c * F α)
    (hG0 : G 0 = 0) (hGsmul : ∀ (c : ℝ) α, G (c • α) = c * G α) :
    ∑ a : FlatLieIndex k₀ l₀ m,
      F (coordDual k₀ l₀ m Λ a ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i)) *
        G (coordDual k₀ l₀ m Λ a) =
    - ∑ a : FlatLieIndex k₀ l₀ m,
      F (coordDual k₀ l₀ m Λ a) *
        G (coordDual k₀ l₀ m Λ a ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i)) := by
  have hs : ∀ r : Fin k₀,
      coordDual k₀ l₀ m Λ (Sum.inl r) ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i) = 0 :=
    fun r ↦ sDual_comp_ad_sVec r i
  have hz : ∀ j : Fin l₀,
      coordDual k₀ l₀ m Λ (Sum.inr (Sum.inl j)) ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i) =
        0 := fun j ↦ zDual_comp_ad_sVec j i
  have ho : ∀ ℓ : Fin m,
      coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, 0))) ∘ₗ
          LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i) =
        -(Λ ℓ i) • coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, 1))) :=
    fun ℓ ↦ dOddDual_comp_ad_sVec ℓ i
  have he : ∀ ℓ : Fin m,
      coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, 1))) ∘ₗ
          LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i) =
        (Λ ℓ i) • coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, 0))) :=
    fun ℓ ↦ dEvenDual_comp_ad_sVec ℓ i
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    hs, hz, ho, he, hF0, hG0, hFsmul, hGsmul, zero_mul, mul_zero,
    Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  ring

private lemma trivectorInner_adWedge3_sVec_skew (i : Fin k₀)
    (X Y : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :
    trivectorInner (adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) X) Y =
      - trivectorInner X (adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) Y) := by
  unfold trivectorInner
  have hexpand : ∀ a b c : FlatLieIndex k₀ l₀ m,
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c)
        (adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) X) *
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y =
      pairWedge3 (coordDual k₀ l₀ m Λ a ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i))
        (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y +
      pairWedge3 (coordDual k₀ l₀ m Λ a)
        (coordDual k₀ l₀ m Λ b ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i))
        (coordDual k₀ l₀ m Λ c) X *
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y +
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b)
        (coordDual k₀ l₀ m Λ c ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i)) X *
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y := by
    intro a b c; rw [pairWedge3_adWedge3]; ring
  have hexpandR : ∀ a b c : FlatLieIndex k₀ l₀ m,
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c)
        (adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) Y) =
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
      pairWedge3 (coordDual k₀ l₀ m Λ a ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i))
        (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y +
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
      pairWedge3 (coordDual k₀ l₀ m Λ a)
        (coordDual k₀ l₀ m Λ b ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i))
        (coordDual k₀ l₀ m Λ c) Y +
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b)
        (coordDual k₀ l₀ m Λ c ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i)) Y := by
    intro a b c; rw [pairWedge3_adWedge3]; ring
  simp_rw [hexpand, hexpandR, Finset.sum_add_distrib]
  have h1 :
      (∑ a : FlatLieIndex k₀ l₀ m, ∑ b, ∑ c,
        pairWedge3 (coordDual k₀ l₀ m Λ a ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i))
          (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y) =
      -(∑ a : FlatLieIndex k₀ l₀ m, ∑ b, ∑ c,
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
        pairWedge3 (coordDual k₀ l₀ m Λ a ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i))
          (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    conv_rhs => arg 1; rw [Finset.sum_comm]; arg 2; ext b; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact sum_coordDual_ad_sVec_skew i
      (fun α ↦ pairWedge3 α (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X)
      (fun α ↦ pairWedge3 α (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y)
      (pairWedge3_zero_left _ _ X) (fun d α ↦ pairWedge3_smul_left d α _ _ X)
      (pairWedge3_zero_left _ _ Y) (fun d α ↦ pairWedge3_smul_left d α _ _ Y)
  have h2 :
      (∑ a : FlatLieIndex k₀ l₀ m, ∑ b, ∑ c,
        pairWedge3 (coordDual k₀ l₀ m Λ a)
          (coordDual k₀ l₀ m Λ b ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i))
          (coordDual k₀ l₀ m Λ c) X *
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y) =
      -(∑ a : FlatLieIndex k₀ l₀ m, ∑ b, ∑ c,
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
        pairWedge3 (coordDual k₀ l₀ m Λ a)
          (coordDual k₀ l₀ m Λ b ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i))
          (coordDual k₀ l₀ m Λ c) Y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    conv_rhs => arg 1; rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    exact sum_coordDual_ad_sVec_skew i
      (fun β ↦ pairWedge3 (coordDual k₀ l₀ m Λ a) β (coordDual k₀ l₀ m Λ c) X)
      (fun β ↦ pairWedge3 (coordDual k₀ l₀ m Λ a) β (coordDual k₀ l₀ m Λ c) Y)
      (pairWedge3_zero_mid _ _ X) (fun d β ↦ pairWedge3_smul_mid d _ β _ X)
      (pairWedge3_zero_mid _ _ Y) (fun d β ↦ pairWedge3_smul_mid d _ β _ Y)
  have h3 :
      (∑ a : FlatLieIndex k₀ l₀ m, ∑ b, ∑ c,
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b)
          (coordDual k₀ l₀ m Λ c ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i)) X *
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Y) =
      -(∑ a : FlatLieIndex k₀ l₀ m, ∑ b, ∑ c,
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) X *
        pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b)
          (coordDual k₀ l₀ m Λ c ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i)) Y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    exact sum_coordDual_ad_sVec_skew i
      (fun γ ↦ pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) γ X)
      (fun γ ↦ pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) γ Y)
      (pairWedge3_zero_right _ _ X) (fun d γ ↦ pairWedge3_smul_right d _ _ γ X)
      (pairWedge3_zero_right _ _ Y) (fun d γ ↦ pairWedge3_smul_right d _ _ γ Y)
  rw [h1, h2, h3]
  ring

private lemma eq_zero_of_trivectorInner_self_eq_zero {Z : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hZ : trivectorInner Z Z = 0) : Z = 0 := by
  have hall : ∀ a b c : FlatLieIndex k₀ l₀ m,
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Z = 0 := by
    unfold trivectorInner at hZ
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ mul_self_nonneg _).mp hZ
    intro a b c
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Finset.sum_nonneg fun c _ ↦ mul_self_nonneg _).mp (ha a (Finset.mem_univ a))
    have hc := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ mul_self_nonneg _).mp
      (hb b (Finset.mem_univ b))
    exact mul_self_eq_zero.mp (hc c (Finset.mem_univ c))
  rw [← wedge3_reconstruct Z]
  simp [hall]

private lemma eq_zero_of_forall_coordDual_pairWedge3_eq_zero
    {Z : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hZ : ∀ a b c : FlatLieIndex k₀ l₀ m,
      pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c) Z = 0) :
    Z = 0 := by
  rw [← wedge3_reconstruct Z]
  simp [hZ]

/-- Step 1 of Theorem 5.6 (evaluation on `s`): if `R` satisfies `(H2)` and
`cobrackSquare R x + ad_x Ψ = 0` on `s`, then `Ψ ∈ (⋀^3 g)^s` and `{R, R}(s_i) = 0`. -/
private lemma splitting_step1_sVec
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hH2 : IsIdentityTypeCocycle R)
    {Ψ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hMC : ∀ x : FlatLieAlgebra k₀ l₀ m Λ,
      cobrackSquare R x + adWedge3 (R := ℝ) x Ψ = 0) :
    (∀ i : Fin k₀, adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) Ψ = 0) ∧
    (∀ i : Fin k₀, cobrackSquare R (sVec k₀ l₀ m Λ i) = 0) := by
  have had : ∀ i : Fin k₀, adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) Ψ = 0 := by
    intro i
    have hsq : adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i)
        (adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) Ψ) = 0 := by
      have h0 := congrArg (adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i)) (hMC (sVec k₀ l₀ m Λ i))
      rw [map_add, map_zero] at h0
      have hR0 : adWedge3 (R := ℝ) (sVec k₀ l₀ m Λ i) (cobrackSquare R (sVec k₀ l₀ m Λ i)) = 0 :=
        (mem_sInvariantWedge3_iff.mp
          (cobrackSquare_mem_sInvariantWedge3_of_mem_sSubspace hH2 (sVec_mem_sSubspace i))) i
      rwa [hR0, zero_add] at h0
    refine eq_zero_of_trivectorInner_self_eq_zero ?_
    rw [trivectorInner_adWedge3_sVec_skew i Ψ _, hsq]
    simp [trivectorInner]
  refine ⟨had, fun i ↦ ?_⟩
  have h0 := hMC (sVec k₀ l₀ m Λ i)
  rwa [had i, add_zero] at h0

private lemma adWedge3_zVec_eq_zero (j : Fin l₀) (Θ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)) :
    adWedge3 (R := ℝ) (zVec k₀ l₀ m Λ j) Θ = 0 := by
  have h : adWedge3 (R := ℝ) (zVec k₀ l₀ m Λ j) = 0 :=
    linearMap_wedge3_ext fun _ _ _ ↦ by
      simp [adWedge3_wedge3, wedge3_zero_left, wedge3_zero_mid, wedge3_zero_right]
  exact congrArg (fun f : ⋀[ℝ]^3 _ →ₗ[ℝ] ⋀[ℝ]^3 _ ↦ f Θ) h

private lemma pairWedge2_weightPlane_other_eq_zero
    (hrow : ∀ j : Fin m, Λ j ≠ 0) (hH1 : IsMultiplicityFreeWeights Λ)
    {ω : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hω : ∀ i : Fin k₀, adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) ω = 0)
    (ℓ : Fin m) (p : Fin 2) {idx : FlatLieIndex k₀ l₀ m}
    (h0 : idx ≠ Sum.inr (Sum.inr (ℓ, 0))) (h1 : idx ≠ Sum.inr (Sum.inr (ℓ, 1))) :
    pairWedge2 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, p))))
      (coordDual k₀ l₀ m Λ idx) ω = 0 := by
  have h_with_a : ∀ α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ),
      (∀ i : Fin k₀, α ∘ₗ LieModule.toEnd ℝ _ _ (sVec k₀ l₀ m Λ i) = 0) →
      pairWedge2 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, p)))) α ω = 0 := by
    intro α hα
    obtain ⟨i, hi⟩ := row_nonzero_exists hrow ℓ
    fin_cases p
    · have h := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ ℓ) α) (hω i)
      rw [pairWedge2_adWedge2, dEvenDual_comp_ad_sVec, hα i, pairWedge2_zero_right,
        pairWedge2_smul_left, add_zero, map_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hi
    · have h := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ ℓ) α) (hω i)
      rw [pairWedge2_adWedge2, dOddDual_comp_ad_sVec, hα i, pairWedge2_zero_right,
        pairWedge2_smul_left, add_zero, map_zero, neg_mul, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hi
  rcases idx with r | j | ⟨k, q⟩
  · exact h_with_a _ (sDual_comp_ad_sVec r)
  · exact h_with_a _ (zDual_comp_ad_sVec j)
  · have hlk : ℓ ≠ k := fun heq ↦ by
      subst heq; fin_cases q
      · exact h0 rfl
      · exact h1 rfl
    have hneP : Λ k ≠ Λ ℓ := by simpa [one_smul] using hH1 ℓ k hlk 1 (Or.inl rfl)
    have hneN : Λ k ≠ -Λ ℓ := by simpa [neg_one_smul] using hH1 ℓ k hlk (-1) (Or.inr rfl)
    have hn1 : ∀ i, Λ k i * pairWedge2 (dOddDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ k) ω +
        Λ ℓ i * pairWedge2 (dEvenDual k₀ l₀ m Λ ℓ) (dOddDual k₀ l₀ m Λ k) ω = 0 := fun i ↦ by
      have h := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ ℓ) (dOddDual k₀ l₀ m Λ k)) (hω i)
      rw [pairWedge2_adWedge2] at h
      simp only [dOddDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right,
        map_zero] at h
      linarith
    have hn2 : ∀ i, Λ ℓ i * pairWedge2 (dOddDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ k) ω +
        Λ k i * pairWedge2 (dEvenDual k₀ l₀ m Λ ℓ) (dOddDual k₀ l₀ m Λ k) ω = 0 := fun i ↦ by
      have h := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ k)) (hω i)
      rw [pairWedge2_adWedge2] at h
      simp only [dEvenDual_comp_ad_sVec, pairWedge2_smul_left, pairWedge2_smul_right,
        map_zero] at h
      linarith
    have hm1 : ∀ i, Λ k i * pairWedge2 (dOddDual k₀ l₀ m Λ ℓ) (dOddDual k₀ l₀ m Λ k) ω +
        Λ ℓ i * (-pairWedge2 (dEvenDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ k) ω) = 0 := fun i ↦ by
      have h := congrArg (pairWedge2 (dOddDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ k)) (hω i)
      rw [pairWedge2_adWedge2] at h
      simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
        pairWedge2_smul_right, map_zero] at h
      linarith
    have hm2 : ∀ i, Λ ℓ i * pairWedge2 (dOddDual k₀ l₀ m Λ ℓ) (dOddDual k₀ l₀ m Λ k) ω +
        Λ k i * (-pairWedge2 (dEvenDual k₀ l₀ m Λ ℓ) (dEvenDual k₀ l₀ m Λ k) ω) = 0 := fun i ↦ by
      have h := congrArg (pairWedge2 (dEvenDual k₀ l₀ m Λ ℓ) (dOddDual k₀ l₀ m Λ k)) (hω i)
      rw [pairWedge2_adWedge2] at h
      simp only [dOddDual_comp_ad_sVec, dEvenDual_comp_ad_sVec, pairWedge2_smul_left,
        pairWedge2_smul_right, map_zero] at h
      linarith
    have hn := two_weight_system_zero hn1 hn2 hneP hneN
    have hm := two_weight_system_zero hm1 hm2 hneP hneN
    fin_cases p <;> fin_cases q
    · exact hm.1
    · exact hn.1
    · exact hn.2
    · exact neg_eq_zero.mp hm.2

private lemma pairWedge3_orth_bivectorWedgeVec_weightPlane_eq_zero
    (hrow : ∀ j : Fin m, Λ j ≠ 0) (hH1 : IsMultiplicityFreeWeights Λ)
    {ω : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hω : ∀ i : Fin k₀, adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) ω = 0)
    (ℓ : Fin m) (p q : Fin 2) (hpq : p ≠ q) (b c : FlatLieIndex k₀ l₀ m) :
    pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, p))))
      (coordDual k₀ l₀ m Λ b) (coordDual k₀ l₀ m Λ c)
      (bivectorWedgeVec ω (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, q))))) = 0 := by
  by_cases hbc : b = c
  · subst hbc; exact pairWedge3_self_right _ _ _
  rw [pairWedge3_bivectorWedgeVec]
  have hmid : coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, p)))
      (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, q)))) = 0 := by
    simp [flatLieBasis_apply, hpq.symm]
  have hterm : ∀ x y : FlatLieIndex k₀ l₀ m, x ≠ y →
      pairWedge2 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, p)))) (coordDual k₀ l₀ m Λ x) ω *
        coordDual k₀ l₀ m Λ y (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, q)))) = 0 := by
    intro x y hxy
    by_cases hy : y = Sum.inr (Sum.inr (ℓ, q))
    · subst hy
      by_cases hx : x = Sum.inr (Sum.inr (ℓ, p))
      · subst hx; rw [pairWedge2_self, zero_mul]
      · have hx0 : x ≠ Sum.inr (Sum.inr (ℓ, 0)) := by
          intro h; fin_cases p <;> fin_cases q <;> simp_all
        have hx1 : x ≠ Sum.inr (Sum.inr (ℓ, 1)) := by
          intro h; fin_cases p <;> fin_cases q <;> simp_all
        rw [pairWedge2_weightPlane_other_eq_zero hrow hH1 hω ℓ p hx0 hx1, zero_mul]
    · have hy0 : coordDual k₀ l₀ m Λ y
          (flatLieBasis k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, q)))) = 0 := by
        simp [flatLieBasis_apply, Ne.symm hy]
      rw [hy0, mul_zero]
  rw [hmid, mul_zero, add_zero, hterm b c hbc, zero_add, pairWedge2_swap, neg_mul,
    hterm c b (Ne.symm hbc), neg_zero]

private lemma coordDual_comp_ad_dOdd_eq_zero (ℓ : Fin m) {idx : FlatLieIndex k₀ l₀ m}
    (hne : idx ≠ Sum.inr (Sum.inr (ℓ, 1))) :
    coordDual k₀ l₀ m Λ idx ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ ℓ) = 0 := by
  rcases idx with r | j | ⟨k, p⟩
  · exact sDual_comp_ad_dOdd r ℓ
  · exact zDual_comp_ad_dOdd j ℓ
  · fin_cases p
    · exact dOddDual_comp_ad_dOdd k ℓ
    · have hkl : k ≠ ℓ := fun h ↦ hne (by subst h; rfl)
      change dEvenDual k₀ l₀ m Λ k ∘ₗ LieModule.toEnd ℝ _ _ (dOdd k₀ l₀ m Λ ℓ) = 0
      rw [dEvenDual_comp_ad_dOdd, ite_eq_right_iff.mpr fun h ↦ absurd h hkl]

private lemma coordDual_comp_ad_dEven_eq_zero (ℓ : Fin m) {idx : FlatLieIndex k₀ l₀ m}
    (hne : idx ≠ Sum.inr (Sum.inr (ℓ, 0))) :
    coordDual k₀ l₀ m Λ idx ∘ₗ LieModule.toEnd ℝ _ _ (dEven k₀ l₀ m Λ ℓ) = 0 := by
  rcases idx with r | j | ⟨k, p⟩
  · exact sDual_comp_ad_dEven r ℓ
  · exact zDual_comp_ad_dEven j ℓ
  · fin_cases p
    · have hkl : k ≠ ℓ := fun h ↦ hne (by subst h; rfl)
      change dOddDual k₀ l₀ m Λ k ∘ₗ LieModule.toEnd ℝ _ _ (dEven k₀ l₀ m Λ ℓ) = 0
      rw [dOddDual_comp_ad_dEven, ite_eq_right_iff.mpr fun h ↦ absurd h hkl]
    · exact dEvenDual_comp_ad_dEven k ℓ

/-- Step 3 of Theorem 5.6 (evaluation on `P_ℓ`): under `∀ j, Λ j ≠ 0`, `(H1)`, and `(H2)`,
the coupled Maurer–Cartan equation forces `{R, R}` and `ad_· Ψ` to vanish separately on
`d_{2ℓ-1}` and `d_{2ℓ}`. -/
private lemma splitting_step3_weightPlane
    (hrow : ∀ j : Fin m, Λ j ≠ 0) (hH1 : IsMultiplicityFreeWeights Λ)
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hH2 : IsIdentityTypeCocycle R)
    {Ψ : ⋀[ℝ]^3 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hMC : ∀ x : FlatLieAlgebra k₀ l₀ m Λ,
      cobrackSquare R x + adWedge3 (R := ℝ) x Ψ = 0)
    (ℓ : Fin m) :
    cobrackSquare R (dOdd k₀ l₀ m Λ ℓ) = 0 ∧
    adWedge3 (R := ℝ) (dOdd k₀ l₀ m Λ ℓ) Ψ = 0 ∧
    cobrackSquare R (dEven k₀ l₀ m Λ ℓ) = 0 ∧
    adWedge3 (R := ℝ) (dEven k₀ l₀ m Λ ℓ) Ψ = 0 := by
  obtain ⟨A, hA_mem, hRu⟩ := hH2.2.2 ℓ
  have hRA_sinv : ∀ i : Fin k₀, adWedge2 (R := ℝ) (sVec k₀ l₀ m Λ i) (R A) = 0 :=
    fun i ↦ mem_invariantWedge2_iff.mp (hH2.2.1 A hA_mem) (sVec k₀ l₀ m Λ i)
  have hR_odd : cobrackSquare R (dOdd k₀ l₀ m Λ ℓ) = 0 := by
    refine eq_zero_of_forall_coordDual_pairWedge3_eq_zero fun a b c ↦ ?_
    have horth : ∀ x y : FlatLieIndex k₀ l₀ m,
        pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, 1))))
          (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ y)
          (bivectorWedgeVec (R A) (dOdd k₀ l₀ m Λ ℓ)) = 0 := fun x y ↦
      pairWedge3_orth_bivectorWedgeVec_weightPlane_eq_zero hrow hH1 hRA_sinv ℓ 1 0
        (by decide) x y
    by_cases ha : a = Sum.inr (Sum.inr (ℓ, 1))
    · subst ha
      rw [cobrackSquare_on_weightPlane ℓ hRu (dOdd_mem_weightPlane ℓ), map_smul, smul_eq_mul,
        horth b c, mul_zero]
    · by_cases hb : b = Sum.inr (Sum.inr (ℓ, 1))
      · subst hb
        rw [pairWedge3_swap_left, cobrackSquare_on_weightPlane ℓ hRu (dOdd_mem_weightPlane ℓ),
          map_smul, smul_eq_mul, horth a c, mul_zero, neg_zero]
      · by_cases hc : c = Sum.inr (Sum.inr (ℓ, 1))
        · subst hc
          rw [pairWedge3_swap_right, pairWedge3_swap_left,
            cobrackSquare_on_weightPlane ℓ hRu (dOdd_mem_weightPlane ℓ), map_smul, smul_eq_mul,
            horth a b, mul_zero, neg_zero, neg_zero]
        · have h0 := congrArg (pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b)
            (coordDual k₀ l₀ m Λ c)) (hMC (dOdd k₀ l₀ m Λ ℓ))
          rw [map_add, map_zero, pairWedge3_adWedge3, coordDual_comp_ad_dOdd_eq_zero ℓ ha,
            coordDual_comp_ad_dOdd_eq_zero ℓ hb, coordDual_comp_ad_dOdd_eq_zero ℓ hc,
            pairWedge3_zero_left, pairWedge3_zero_mid, pairWedge3_zero_right, add_zero,
            add_zero, add_zero] at h0
          exact h0
  have hR_even : cobrackSquare R (dEven k₀ l₀ m Λ ℓ) = 0 := by
    refine eq_zero_of_forall_coordDual_pairWedge3_eq_zero fun a b c ↦ ?_
    have horth : ∀ x y : FlatLieIndex k₀ l₀ m,
        pairWedge3 (coordDual k₀ l₀ m Λ (Sum.inr (Sum.inr (ℓ, 0))))
          (coordDual k₀ l₀ m Λ x) (coordDual k₀ l₀ m Λ y)
          (bivectorWedgeVec (R A) (dEven k₀ l₀ m Λ ℓ)) = 0 := fun x y ↦
      pairWedge3_orth_bivectorWedgeVec_weightPlane_eq_zero hrow hH1 hRA_sinv ℓ 0 1
        (by decide) x y
    by_cases ha : a = Sum.inr (Sum.inr (ℓ, 0))
    · subst ha
      rw [cobrackSquare_on_weightPlane ℓ hRu (dEven_mem_weightPlane ℓ), map_smul, smul_eq_mul,
        horth b c, mul_zero]
    · by_cases hb : b = Sum.inr (Sum.inr (ℓ, 0))
      · subst hb
        rw [pairWedge3_swap_left, cobrackSquare_on_weightPlane ℓ hRu (dEven_mem_weightPlane ℓ),
          map_smul, smul_eq_mul, horth a c, mul_zero, neg_zero]
      · by_cases hc : c = Sum.inr (Sum.inr (ℓ, 0))
        · subst hc
          rw [pairWedge3_swap_right, pairWedge3_swap_left,
            cobrackSquare_on_weightPlane ℓ hRu (dEven_mem_weightPlane ℓ), map_smul, smul_eq_mul,
            horth a b, mul_zero, neg_zero, neg_zero]
        · have h0 := congrArg (pairWedge3 (coordDual k₀ l₀ m Λ a) (coordDual k₀ l₀ m Λ b)
            (coordDual k₀ l₀ m Λ c)) (hMC (dEven k₀ l₀ m Λ ℓ))
          rw [map_add, map_zero, pairWedge3_adWedge3, coordDual_comp_ad_dEven_eq_zero ℓ ha,
            coordDual_comp_ad_dEven_eq_zero ℓ hb, coordDual_comp_ad_dEven_eq_zero ℓ hc,
            pairWedge3_zero_left, pairWedge3_zero_mid, pairWedge3_zero_right, add_zero,
            add_zero, add_zero] at h0
          exact h0
  have hΨ_odd : adWedge3 (R := ℝ) (dOdd k₀ l₀ m Λ ℓ) Ψ = 0 := by
    have h0 := hMC (dOdd k₀ l₀ m Λ ℓ)
    rwa [hR_odd, zero_add] at h0
  have hΨ_even : adWedge3 (R := ℝ) (dEven k₀ l₀ m Λ ℓ) Ψ = 0 := by
    have h0 := hMC (dEven k₀ l₀ m Λ ℓ)
    rwa [hR_even, zero_add] at h0
  exact ⟨hR_odd, hΨ_odd, hR_even, hΨ_even⟩

private lemma linearMap_flatLie_eq_zero_of_basis {N : Type*} [AddCommGroup N] [Module ℝ N]
    (f : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] N)
    (hs : ∀ i : Fin k₀, f (sVec k₀ l₀ m Λ i) = 0)
    (hz : ∀ j : Fin l₀, f (zVec k₀ l₀ m Λ j) = 0)
    (ho : ∀ ℓ : Fin m, f (dOdd k₀ l₀ m Λ ℓ) = 0)
    (he : ∀ ℓ : Fin m, f (dEven k₀ l₀ m Λ ℓ) = 0) : f = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.zero_apply, ← (flatLieBasis k₀ l₀ m Λ).sum_repr x, map_sum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [map_smul]
  suffices h0 : f (flatLieBasis k₀ l₀ m Λ idx) = 0 by rw [h0, smul_zero]
  rcases idx with i | j | ⟨ℓ, p⟩
  · exact hs i
  · exact hz j
  · fin_cases p
    · exact ho ℓ
    · exact he ℓ

end SplittingSteps

/-! ### 4. Theorem 5.6 (Splitting Theorem) and Corollary 5.7 -/

section MainTheorems

variable {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}

/-- **Theorem 5.6** (`thm:splitting`, `manuscript.tex:620–630`): under nonzero weight rows,
`(H1)` (`IsMultiplicityFreeWeights Λ`), and `(H2)` (`IsIdentityTypeCocycle R`), for
`ξ = ad r + R` and `Ψ = [r, r] + 2{r, R}`, the following are equivalent:
(i) `ξ` defines a Lie bialgebra structure on `g` (equivalently `{ξ, ξ} = 0`),
(ii) `{R, R} = 0` and `δΨ = 0`,
(iii) `{R, R} = 0` and `Ψ ∈ (⋀^3 g)^g`. -/
theorem thm_splitting
    (hrow : ∀ j : Fin m, Λ j ≠ 0) (hH1 : IsMultiplicityFreeWeights Λ)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hH2 : IsIdentityTypeCocycle R) :
    let ξ := adCoboundary (R := ℝ) r + R
    let Ψ := couplingTrivector r R
    (IsLieBialgebra ξ ↔ bigBracket (encodeCocycle ξ) (encodeCocycle ξ) = 0) ∧
    (IsLieBialgebra ξ ↔
      bigBracket (encodeCocycle R) (encodeCocycle R) = 0 ∧
        ceDiff (encodeTrivector Ψ) = 0) ∧
    (bigBracket (encodeCocycle R) (encodeCocycle R) = 0 ∧
        ceDiff (encodeTrivector Ψ) = 0 ↔
      bigBracket (encodeCocycle R) (encodeCocycle R) = 0 ∧
        Ψ ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) := by
  dsimp only
  set ξ := adCoboundary (R := ℝ) r + R
  set Ψ := couplingTrivector r R
  have hξ_coc : IsLieOneCocycleWedge2 ξ := by
    have hRcoc := hH2.1
    rw [isLieOneCocycleWedge2_def] at hRcoc ⊢
    intro x y
    simp only [ξ, LinearMap.add_apply, map_add, adCoboundary_apply,
      adWedge2_bracket (R := ℝ) x y r, hRcoc x y]
    abel
  have h_i_big : IsLieBialgebra ξ ↔ bigBracket (encodeCocycle ξ) (encodeCocycle ξ) = 0 := by
    rw [isLieBialgebra_iff, bigBracket_encodeCocycle_self_eq_zero_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hξ_coc, h⟩⟩
  have h_ii_iii :
      (bigBracket (encodeCocycle R) (encodeCocycle R) = 0 ∧
        ceDiff (encodeTrivector Ψ) = 0) ↔
      (bigBracket (encodeCocycle R) (encodeCocycle R) = 0 ∧
        Ψ ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) := by
    rw [ceDiff_encodeTrivector_eq_zero_iff]
  have h_i_ii :
      IsLieBialgebra ξ ↔
        bigBracket (encodeCocycle R) (encodeCocycle R) = 0 ∧
          ceDiff (encodeTrivector Ψ) = 0 := by
    refine ⟨fun hbia ↦ ?_, fun ⟨hRR, hdΨ⟩ ↦ ?_⟩
    · have hMC : ∀ x : FlatLieAlgebra k₀ l₀ m Λ,
          cobrackSquare R x + adWedge3 (R := ℝ) x Ψ = 0 := fun x ↦ by
        have hx := (isLieBialgebra_adCoboundary_add_iff_cobrackSquare r hH2.1).mp hbia x
        rw [hx, neg_add_cancel]
      obtain ⟨hΨ_s, hR_s⟩ := splitting_step1_sVec hH2 hMC
      have hΨ_z : ∀ j : Fin l₀, adWedge3 (R := ℝ) (zVec k₀ l₀ m Λ j) Ψ = 0 :=
        fun j ↦ adWedge3_zVec_eq_zero j Ψ
      have hR_z : ∀ j : Fin l₀, cobrackSquare R (zVec k₀ l₀ m Λ j) = 0 := fun j ↦ by
        have h0 := hMC (zVec k₀ l₀ m Λ j)
        rwa [hΨ_z j, add_zero] at h0
      have hP := fun ℓ ↦ splitting_step3_weightPlane hrow hH1 hH2 hMC ℓ
      have hR0 : cobrackSquare R = 0 :=
        linearMap_flatLie_eq_zero_of_basis (cobrackSquare R)
          hR_s hR_z (fun ℓ ↦ (hP ℓ).1) (fun ℓ ↦ (hP ℓ).2.2.1)
      have hΨ0 : adCoboundaryWedge3 Ψ = 0 :=
        linearMap_flatLie_eq_zero_of_basis (adCoboundaryWedge3 Ψ)
          (fun i ↦ by rw [adCoboundaryWedge3_apply]; exact hΨ_s i)
          (fun j ↦ by rw [adCoboundaryWedge3_apply]; exact hΨ_z j)
          (fun ℓ ↦ by rw [adCoboundaryWedge3_apply]; exact (hP ℓ).2.1)
          (fun ℓ ↦ by rw [adCoboundaryWedge3_apply]; exact (hP ℓ).2.2.2)
      refine ⟨?_, ?_⟩
      · rw [← encodeTrivectorMap_cobrackSquare, hR0, map_zero]
      · rw [ceDiff_encodeTrivector, hΨ0, map_zero]
    · rw [isLieBialgebra_adCoboundary_add_iff r hH2.1, hRR, hdΨ, neg_zero]
  exact ⟨h_i_big, h_i_ii, h_ii_iii⟩

/-- Lie bialgebra formulation of **Theorem 5.6** (`thm:splitting`): under `∀ j, Λ j ≠ 0`, `(H1)`,
and `(H2)`, `ad r + R` defines a Lie bialgebra if and only if `R` defines a Lie bialgebra and
`couplingTrivector r R ∈ (⋀^3 g)^g`. -/
theorem thm_splitting_bialgebra
    (hrow : ∀ j : Fin m, Λ j ≠ 0) (hH1 : IsMultiplicityFreeWeights Λ)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hH2 : IsIdentityTypeCocycle R) :
    IsLieBialgebra (adCoboundary (R := ℝ) r + R) ↔
      IsLieBialgebra R ∧
        couplingTrivector r R ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  have h := thm_splitting hrow hH1 r hH2
  dsimp only at h
  rw [h.2.1, h.2.2, isLieBialgebra_iff, bigBracket_encodeCocycle_self_eq_zero_iff]
  exact ⟨fun ⟨hdual, hinv⟩ ↦ ⟨⟨hH2.1, hdual⟩, hinv⟩, fun ⟨hR, hinv⟩ ↦ ⟨hR.2, hinv⟩⟩

/-- **Corollary 5.7** (`cor:splitting`, `manuscript.tex:734–745`): under `(H1)` and `(H2)`, the
Lie bialgebra classification problem for `ξ = ad r + R` decouples into classifying identity-type
Lie bialgebra cocycles `R` and solving `[r, r] + 2{r, R} ∈ (⋀^3 g)^g`; when `R = 0`, this
recovers `IsLieBialgebra (ad r) ↔ [r, r] ∈ (⋀^3 g)^g`. -/
theorem cor_splitting
    (hrow : ∀ j : Fin m, Λ j ≠ 0) (hH1 : IsMultiplicityFreeWeights Λ)
    (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    {R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)}
    (hH2 : IsIdentityTypeCocycle R) :
    (IsLieBialgebra (adCoboundary (R := ℝ) r + R) ↔
      IsLieBialgebra R ∧
        couplingTrivector r R ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) ∧
    (IsLieBialgebra (adCoboundary (R := ℝ) r) ↔
      schoutenBracket (R := ℝ) r r ∈ invariantWedge3 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) := by
  refine ⟨thm_splitting_bialgebra hrow hH1 r hH2, ?_⟩
  have h0 := thm_splitting_bialgebra hrow hH1 r (isIdentityTypeCocycle_zero (k₀ := k₀) (l₀ := l₀)
    (m := m) (Λ := Λ))
  have hR0_bia : IsLieBialgebra (0 : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ]
      ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) := by
    rw [isLieBialgebra_iff, ← cobrackSquare_eq_zero_iff]
    refine ⟨isIdentityTypeCocycle_zero.1, LinearMap.ext fun x ↦ ?_⟩
    simp [cobrackSquare_apply]
  have hΨ0 : couplingTrivector r (0 : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ]
      ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)) = schoutenBracket (R := ℝ) r r := by
    rw [couplingTrivector_def, map_zero, smul_zero, add_zero]
  rw [add_zero, hΨ0] at h0
  exact h0.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hR0_bia, h⟩⟩

end MainTheorems

/-! ### 5. Remark 5.5 (Counterexample Without (H2)) and Non-Vacuity Witness -/

section CounterexampleAndWitness

private lemma isLieOneCocycleWedge2_add {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {R₁ R₂ : L →ₗ[ℝ] ⋀[ℝ]^2 L} (h₁ : IsLieOneCocycleWedge2 R₁)
    (h₂ : IsLieOneCocycleWedge2 R₂) : IsLieOneCocycleWedge2 (R₁ + R₂) := by
  rw [isLieOneCocycleWedge2_def] at h₁ h₂ ⊢
  intro x y
  simp only [LinearMap.add_apply, map_add, h₁ x y, h₂ x y]
  abel

private lemma isLieOneCocycleWedge2_smulRight_invariant {k₀ l₀ m : ℕ}
    {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (α : Module.Dual ℝ (FlatLieAlgebra k₀ l₀ m Λ))
    (hα : ∀ x y : FlatLieAlgebra k₀ l₀ m Λ, α ⁅x, y⁆ = 0)
    (ω : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hω : ω ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ)) :
    IsLieOneCocycleWedge2 (α.smulRight ω) := by
  rw [isLieOneCocycleWedge2_def]
  intro x y
  simp only [LinearMap.smulRight_apply, hα x y, zero_smul, map_smul,
    mem_invariantWedge2_iff.mp hω x, mem_invariantWedge2_iff.mp hω y, smul_zero, sub_self]

private lemma areaBivector_mem_invariantWedge2_local {k₀ l₀ m : ℕ}
    {Λ : Matrix (Fin m) (Fin k₀) ℝ} (ℓ : Fin m) :
    areaBivector k₀ l₀ m Λ ℓ ∈ invariantWedge2 ℝ (FlatLieAlgebra k₀ l₀ m Λ) := by
  rw [mem_invariantWedge2_iff]
  intro x
  rw [← adCoboundary_apply, ← (flatLieBasis k₀ l₀ m Λ).sum_repr x, map_sum]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  rw [map_smul, adCoboundary_apply]
  suffices h0 : adWedge2 (R := ℝ) (flatLieBasis k₀ l₀ m Λ idx) (areaBivector k₀ l₀ m Λ ℓ) = 0 by
    rw [h0, smul_zero]
  rcases idx with i | j | ⟨k, p⟩
  · change adWedge2 (sVec k₀ l₀ m Λ i) (wedge2 (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0; simp
  · change adWedge2 (zVec k₀ l₀ m Λ j) (wedge2 (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0; simp
  · fin_cases p
    · change adWedge2 (dOdd k₀ l₀ m Λ k) (wedge2 (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0; simp
    · change adWedge2 (dEven k₀ l₀ m Λ k) (wedge2 (dOdd k₀ l₀ m Λ ℓ) (dEven k₀ l₀ m Λ ℓ)) = 0
      have hdo : ⁅dEven k₀ l₀ m Λ k, dOdd k₀ l₀ m Λ ℓ⁆ = 0 := by
        rw [← lie_skew, bracket_dOdd_dEven, neg_zero]
      simp [hdo]

private lemma isLieOneCocycleWedge2_zWedge_of_deriv {k₀ l₀ m : ℕ}
    {Λ : Matrix (Fin m) (Fin k₀) ℝ} (j : Fin l₀)
    (T : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] FlatLieAlgebra k₀ l₀ m Λ)
    (hT : ∀ x y : FlatLieAlgebra k₀ l₀ m Λ, T ⁅x, y⁆ = ⁅x, T y⁆ - ⁅y, T x⁆)
    (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
    (hR : ∀ x, R x = wedge2 (R := ℝ) (zVec k₀ l₀ m Λ j) (T x)) :
    IsLieOneCocycleWedge2 R := by
  rw [isLieOneCocycleWedge2_def]
  intro x y
  rw [hR ⁅x, y⁆, hR y, hR x, hT x y, adWedge2_wedge2, adWedge2_wedge2,
    bracket_zVec_right, bracket_zVec_right, wedge2_zero_left, wedge2_zero_left, zero_add, zero_add,
    sub_eq_add_neg, wedge2_add_right, wedge2_neg_right, sub_eq_add_neg]

private lemma bracket_a_dOdd {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (a : FlatLieAlgebra k₀ l₀ m Λ) (ℓ : Fin m) :
    ⁅a, dOdd k₀ l₀ m Λ ℓ⁆ = (∑ i, Λ ℓ i * a (Sum.inl i)) • dEven k₀ l₀ m Λ ℓ := by
  ext idx
  rw [flatLieAlgebra_bracket, FlatLieAlgebra.smul_apply]
  rcases idx with r | j | ⟨k, p⟩
  · simp [flatLieBracket_inl, dEven_apply]
  · simp [flatLieBracket_inr_inl, dEven_apply]
  · fin_cases p
    · simp [flatLieBracket_dOdd, dOdd_apply, dEven_apply]
    · by_cases hkl : k = ℓ
      · subst hkl; simp [flatLieBracket_dEven, dOdd_apply, dEven_apply]
      · simp [flatLieBracket_dEven, dOdd_apply, dEven_apply, Ne.symm hkl]

private lemma bracket_a_dEven {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (a : FlatLieAlgebra k₀ l₀ m Λ) (ℓ : Fin m) :
    ⁅a, dEven k₀ l₀ m Λ ℓ⁆ = (-(∑ i, Λ ℓ i * a (Sum.inl i))) • dOdd k₀ l₀ m Λ ℓ := by
  ext idx
  rw [flatLieAlgebra_bracket, FlatLieAlgebra.smul_apply]
  rcases idx with r | j | ⟨k, p⟩
  · simp [flatLieBracket_inl, dOdd_apply]
  · simp [flatLieBracket_inr_inl, dOdd_apply]
  · fin_cases p
    · by_cases hkl : k = ℓ
      · subst hkl; simp [flatLieBracket_dOdd, dOdd_apply, dEven_apply]
      · simp [flatLieBracket_dOdd, dOdd_apply, dEven_apply, Ne.symm hkl]
    · simp [flatLieBracket_dEven, dOdd_apply, dEven_apply]

private lemma planeComplexStruct_deriv_eq {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (ℓ : Fin m) (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    planeComplexStruct k₀ l₀ m Λ ℓ ⁅x, y⁆ =
      ⁅x, planeComplexStruct k₀ l₀ m Λ ℓ y⁆ - ⁅y, planeComplexStruct k₀ l₀ m Λ ℓ x⁆ := by
  have h0 : ∑ i, Λ ℓ i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (ℓ, 1))) -
      y (Sum.inl i) * x (Sum.inr (Sum.inr (ℓ, 1)))) =
      y (Sum.inr (Sum.inr (ℓ, 1))) * (∑ i, Λ ℓ i * x (Sum.inl i)) -
      x (Sum.inr (Sum.inr (ℓ, 1))) * (∑ i, Λ ℓ i * y (Sum.inl i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : ∑ i, Λ ℓ i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (ℓ, 0))) -
      y (Sum.inl i) * x (Sum.inr (Sum.inr (ℓ, 0)))) =
      y (Sum.inr (Sum.inr (ℓ, 0))) * (∑ i, Λ ℓ i * x (Sum.inl i)) -
      x (Sum.inr (Sum.inr (ℓ, 0))) * (∑ i, Λ ℓ i * y (Sum.inl i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [planeComplexStruct_apply, planeComplexStruct_apply, planeComplexStruct_apply]
  simp only [lie_sub, lie_smul, bracket_a_dEven, bracket_a_dOdd]
  rw [flatLieAlgebra_bracket, flatLieBracket_dOdd, flatLieBracket_dEven, h0, h1]
  module

private lemma weightPlaneProj_deriv_eq {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (ℓ : Fin m) (x y : FlatLieAlgebra k₀ l₀ m Λ) :
    let P : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] FlatLieAlgebra k₀ l₀ m Λ :=
      (dOddDual k₀ l₀ m Λ ℓ).smulRight (dOdd k₀ l₀ m Λ ℓ) +
      (dEvenDual k₀ l₀ m Λ ℓ).smulRight (dEven k₀ l₀ m Λ ℓ)
    P ⁅x, y⁆ = ⁅x, P y⁆ - ⁅y, P x⁆ := by
  intro P
  have h0 : ∑ i, Λ ℓ i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (ℓ, 1))) -
      y (Sum.inl i) * x (Sum.inr (Sum.inr (ℓ, 1)))) =
      y (Sum.inr (Sum.inr (ℓ, 1))) * (∑ i, Λ ℓ i * x (Sum.inl i)) -
      x (Sum.inr (Sum.inr (ℓ, 1))) * (∑ i, Λ ℓ i * y (Sum.inl i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 : ∑ i, Λ ℓ i * (x (Sum.inl i) * y (Sum.inr (Sum.inr (ℓ, 0))) -
      y (Sum.inl i) * x (Sum.inr (Sum.inr (ℓ, 0)))) =
      y (Sum.inr (Sum.inr (ℓ, 0))) * (∑ i, Λ ℓ i * x (Sum.inl i)) -
      x (Sum.inr (Sum.inr (ℓ, 0))) * (∑ i, Λ ℓ i * y (Sum.inl i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [P, LinearMap.add_apply, LinearMap.smulRight_apply, dOddDual_apply, dEvenDual_apply,
    lie_add, lie_smul, bracket_a_dEven, bracket_a_dOdd]
  rw [flatLieAlgebra_bracket, flatLieBracket_dOdd, flatLieBracket_dEven, h0, h1]
  module

/-- **Remark 5.5** (`rem:counterexample`, `manuscript.tex:602–614`): on
`g = ℝ s ⊕ ℝ z ⊕ P_1 ⊕ P_2` with `Λ = !![1; 1]`, the cocycle `R` defined by `R(s) = 0`,
`R(z) = ω_1`, `R|_{P_1} = 0`, `R(u) = z ∧ J_2 u` (`u ∈ P_2`) violates `(H2)` and satisfies
`{R, R} ≠ 0`, yet `ξ = ad (-s ∧ z) + R` defines a Lie bialgebra (`{ξ, ξ} = 0`). -/
theorem rem_counterexample_without_H2 :
    let Λ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    let g := FlatLieAlgebra 1 1 2 Λ
    let s := sVec 1 1 2 Λ 0
    let z := zVec 1 1 2 Λ 0
    let d3 := dOdd 1 1 2 Λ 1
    let d4 := dEven 1 1 2 Λ 1
    let R : g →ₗ[ℝ] ⋀[ℝ]^2 g :=
      (zDual 1 1 2 Λ 0).smulRight (areaBivector 1 1 2 Λ 0) +
      (dOddDual 1 1 2 Λ 1).smulRight (wedge2 (R := ℝ) z d4) -
      (dEvenDual 1 1 2 Λ 1).smulRight (wedge2 (R := ℝ) z d3)
    let r : ⋀[ℝ]^2 g := -wedge2 (R := ℝ) s z
    let ξ : g →ₗ[ℝ] ⋀[ℝ]^2 g := adCoboundary (R := ℝ) r + R
    IsLieOneCocycleWedge2 R ∧
    ¬ IsIdentityTypeCocycle R ∧
    cobrackSquare R d3 ≠ 0 ∧
    bigBracket (encodeCocycle R) (encodeCocycle R) ≠ 0 ∧
    IsLieBialgebra ξ ∧
    bigBracket (encodeCocycle ξ) (encodeCocycle ξ) = 0 := by
  intro Λ g s z d3 d4 R r ξ
  set d1 := dOdd 1 1 2 Λ 0
  set d2 := dEven 1 1 2 Λ 0
  have hR_s : R s = 0 := by simp [R, g, s]
  have hR_z : R z = wedge2 (R := ℝ) d1 d2 := by simp [R, g, z, d1, d2, areaBivector_eq]
  have hR_d1 : R d1 = 0 := by simp [R, g, d1]
  have hR_d2 : R d2 = 0 := by simp [R, g, d2]
  have hR_d3 : R d3 = wedge2 (R := ℝ) z d4 := by simp [R, g, d3, d4]
  have hR_d4 : R d4 = -wedge2 (R := ℝ) z d3 := by simp [R, g, d3, d4]
  have hΛ0 : Λ 0 0 = 1 := by simp [Λ]
  have hΛ1 : Λ 1 0 = 1 := by simp [Λ]
  have hR_coc : IsLieOneCocycleWedge2 R := by
    let R₁ : g →ₗ[ℝ] ⋀[ℝ]^2 g := (zDual 1 1 2 Λ 0).smulRight (areaBivector 1 1 2 Λ 0)
    let R₂ : g →ₗ[ℝ] ⋀[ℝ]^2 g :=
      (dOddDual 1 1 2 Λ 1).smulRight (wedge2 (R := ℝ) z d4) -
      (dEvenDual 1 1 2 Λ 1).smulRight (wedge2 (R := ℝ) z d3)
    have hR_eq : R = R₁ + R₂ := by ext x; simp [R, R₁, R₂, add_sub_assoc]
    rw [hR_eq]
    refine isLieOneCocycleWedge2_add
      (isLieOneCocycleWedge2_smulRight_invariant (zDual 1 1 2 Λ 0)
        (fun x y ↦ by simp [flatLieAlgebra_bracket, flatLieBracket_inr_inl])
        (areaBivector 1 1 2 Λ 0) (areaBivector_mem_invariantWedge2_local 0)) ?_
    refine isLieOneCocycleWedge2_zWedge_of_deriv 0 (planeComplexStruct 1 1 2 Λ 1)
      (planeComplexStruct_deriv_eq 1) R₂ (fun x ↦ ?_)
    simp [R₂, planeComplexStruct_apply, z, d3, d4, sub_eq_add_neg, wedge2_add_right,
      wedge2_neg_right, wedge2_smul_right]
  have hnotH2 : ¬ IsIdentityTypeCocycle R := by
    intro hH2
    obtain ⟨A, _, hRu⟩ := hH2.2.2 1
    have hEq := hRu d3 (dOdd_mem_weightPlane 1)
    rw [hR_d3] at hEq
    have hp := congrArg (pairWedge2 (zDual 1 1 2 Λ 0) (dEvenDual 1 1 2 Λ 1)) hEq
    simp [z, d3, d4, zVec_apply, dOdd_apply, dEven_apply] at hp
  have hsqR_d3 : cobrackSquare R d3 ≠ 0 := by
    intro h0
    have hp := congrArg (pairWedge3 (dOddDual 1 1 2 Λ 0) (dEvenDual 1 1 2 Λ 0)
      (dEvenDual 1 1 2 Λ 1)) h0
    rw [cobrackSquare_apply, hR_d3, bivectorCocycleBracket_wedge2, hR_d4, hR_z,
      map_neg, LinearMap.neg_apply, bivectorWedgeVec_wedge2, bivectorWedgeVec_wedge2,
      wedge3_self_outer, neg_zero, zero_sub] at hp
    simp [d1, d2, d4, dOdd_apply, dEven_apply] at hp
  have hbigR : bigBracket (encodeCocycle R) (encodeCocycle R) ≠ 0 := by
    intro h0
    rw [← encodeTrivectorMap_cobrackSquare, ← map_zero (encodeTrivectorMap (V := g)),
      encodeTrivectorMap_injective.eq_iff] at h0
    exact hsqR_d3 (congrArg (fun f : g →ₗ[ℝ] ⋀[ℝ]^3 g ↦ f d3) h0)
  have hξ_s : ξ s = 0 := by simp [ξ, r, hR_s, s, z, g]
  have hξ_z : ξ z = wedge2 (R := ℝ) d1 d2 := by simp [ξ, r, hR_z, s, z, g]
  have hξ_d1 : ξ d1 = -wedge2 (R := ℝ) z d2 := by
    have hbr : ⁅d1, s⁆ = -d2 := by rw [← lie_skew]; simp [s, d1, d2, hΛ0]
    simp [ξ, r, hR_d1, hbr, z, g, wedge2_swap (R := ℝ) d2 z]
  have hξ_d2 : ξ d2 = wedge2 (R := ℝ) z d1 := by
    have hbr : ⁅d2, s⁆ = d1 := by rw [← lie_skew]; simp [s, d1, d2, hΛ0]
    simp [ξ, r, hR_d2, hbr, z, g, wedge2_swap (R := ℝ) d1 z]
  have hξ_d3 : ξ d3 = 0 := by
    have hbr : ⁅d3, s⁆ = -d4 := by rw [← lie_skew]; simp [s, d3, d4, hΛ1]
    simp [ξ, r, hR_d3, hbr, z, g, wedge2_swap (R := ℝ) d4 z]
  have hξ_d4 : ξ d4 = 0 := by
    have hbr : ⁅d4, s⁆ = d3 := by rw [← lie_skew]; simp [s, d3, d4, hΛ1]
    simp [ξ, r, hR_d4, hbr, z, g, wedge2_swap (R := ℝ) d3 z]
  have hsqξ : cobrackSquare ξ = 0 := by
    refine linearMap_flatLie_eq_zero_of_basis (cobrackSquare ξ)
      (fun i ↦ by fin_cases i; change cobrackSquare ξ s = 0; simp [cobrackSquare_apply, hξ_s])
      (fun j ↦ by
        fin_cases j; change cobrackSquare ξ z = 0
        rw [cobrackSquare_apply, hξ_z, bivectorCocycleBracket_wedge2, hξ_d2, hξ_d1]
        simp [wedge3_self_right])
      (fun ℓ ↦ by
        fin_cases ℓ
        · change cobrackSquare ξ d1 = 0
          rw [cobrackSquare_apply, hξ_d1, map_neg, LinearMap.neg_apply,
            bivectorCocycleBracket_wedge2, hξ_d2, hξ_z]
          simp [wedge3_self_outer, wedge3_self_right]
        · change cobrackSquare ξ d3 = 0; simp [cobrackSquare_apply, hξ_d3])
      (fun ℓ ↦ by
        fin_cases ℓ
        · change cobrackSquare ξ d2 = 0
          rw [cobrackSquare_apply, hξ_d2, bivectorCocycleBracket_wedge2, hξ_d1, hξ_z]
          simp [wedge3_self_outer]
        · change cobrackSquare ξ d4 = 0; simp [cobrackSquare_apply, hξ_d4])
  have hξ_coc : IsLieOneCocycleWedge2 ξ := by
    rw [isLieOneCocycleWedge2_def] at hR_coc ⊢
    intro x y
    simp only [ξ, LinearMap.add_apply, map_add, adCoboundary_apply,
      adWedge2_bracket (R := ℝ) x y r, hR_coc x y]
    abel
  have hξ_bia : IsLieBialgebra ξ :=
    (isLieBialgebra_iff ξ).mpr ⟨hξ_coc, (cobrackSquare_eq_zero_iff ξ).mp hsqξ⟩
  have hξ_big : bigBracket (encodeCocycle ξ) (encodeCocycle ξ) = 0 := by
    rw [← encodeTrivectorMap_cobrackSquare, hsqξ, map_zero]
  exact ⟨hR_coc, hnotH2, hsqR_d3, hbigR, hξ_bia, hξ_big⟩

private lemma dOddDual_eq_zero_of_mem_aSubspace {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (ℓ : Fin m) {a : FlatLieAlgebra k₀ l₀ m Λ} (ha : a ∈ aSubspace k₀ l₀ m Λ) :
    dOddDual k₀ l₀ m Λ ℓ a = 0 := by
  rw [mem_aSubspace_iff, Submodule.mem_sup] at ha
  rcases ha with ⟨s, hs, z, hz, rfl⟩
  rw [map_add]
  have hs0 : dOddDual k₀ l₀ m Λ ℓ s = 0 :=
    Submodule.span_induction (by rintro _ ⟨i, rfl⟩; simp [sVec_apply]) (by rw [map_zero])
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) hs
  have hz0 : dOddDual k₀ l₀ m Λ ℓ z = 0 :=
    Submodule.span_induction (by rintro _ ⟨j, rfl⟩; simp [zVec_apply]) (by rw [map_zero])
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) hz
  rw [hs0, hz0, add_zero]

private lemma dEvenDual_eq_zero_of_mem_aSubspace {k₀ l₀ m : ℕ} {Λ : Matrix (Fin m) (Fin k₀) ℝ}
    (ℓ : Fin m) {a : FlatLieAlgebra k₀ l₀ m Λ} (ha : a ∈ aSubspace k₀ l₀ m Λ) :
    dEvenDual k₀ l₀ m Λ ℓ a = 0 := by
  rw [mem_aSubspace_iff, Submodule.mem_sup] at ha
  rcases ha with ⟨s, hs, z, hz, rfl⟩
  rw [map_add]
  have hs0 : dEvenDual k₀ l₀ m Λ ℓ s = 0 :=
    Submodule.span_induction (by rintro _ ⟨i, rfl⟩; simp [sVec_apply]) (by rw [map_zero])
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) hs
  have hz0 : dEvenDual k₀ l₀ m Λ ℓ z = 0 :=
    Submodule.span_induction (by rintro _ ⟨j, rfl⟩; simp [zVec_apply]) (by rw [map_zero])
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) hz
  rw [hs0, hz0, add_zero]

/-- Non-vacuity witness for **Theorem 5.6**: on `FlatLieAlgebra 1 1 2 !![1; 2]`, there exist
nonzero `r` and nonzero `R` satisfying nonzero weight rows, `(H1)`, `(H2)`, nontrivial coupling
trivector `Ψ ≠ 0`, and `IsLieBialgebra (ad r + R)`. -/
theorem exists_splitting_witness :
    ∃ (k₀ l₀ m : ℕ) (Λ : Matrix (Fin m) (Fin k₀) ℝ)
      (r : ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ))
      (R : FlatLieAlgebra k₀ l₀ m Λ →ₗ[ℝ] ⋀[ℝ]^2 (FlatLieAlgebra k₀ l₀ m Λ)),
      (∀ j : Fin m, Λ j ≠ 0) ∧
      IsMultiplicityFreeWeights Λ ∧
      IsIdentityTypeCocycle R ∧
      r ≠ 0 ∧ R ≠ 0 ∧
      couplingTrivector r R ≠ 0 ∧
      IsLieBialgebra (adCoboundary (R := ℝ) r + R) := by
  let Λ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 2]
  let g := FlatLieAlgebra 1 1 2 Λ
  let s := sVec 1 1 2 Λ 0
  let z := zVec 1 1 2 Λ 0
  let d1 := dOdd 1 1 2 Λ 0
  let d2 := dEven 1 1 2 Λ 0
  let d3 := dOdd 1 1 2 Λ 1
  let d4 := dEven 1 1 2 Λ 1
  let r : ⋀[ℝ]^2 g := wedge2 (R := ℝ) s z
  let R : g →ₗ[ℝ] ⋀[ℝ]^2 g :=
    (sDual 1 1 2 Λ 0).smulRight (areaBivector 1 1 2 Λ 1) +
    (dOddDual 1 1 2 Λ 0).smulRight (wedge2 (R := ℝ) z d1) +
    (dEvenDual 1 1 2 Λ 0).smulRight (wedge2 (R := ℝ) z d2)
  have hrow : ∀ j : Fin 2, Λ j ≠ 0 := fun j h0 ↦ by
    have hj := congrFun h0 0; fin_cases j <;> simp [Λ] at hj
  have hH1 : IsMultiplicityFreeWeights Λ := fun i j hij ε hε heq ↦ by
    have h0 := congrFun heq 0
    fin_cases i <;> fin_cases j <;> rcases hε with rfl | rfl <;>
      simp_all [Λ, Matrix.of_apply] <;> norm_num at h0
  have hΛ1 : Λ 1 0 = 2 := by simp [Λ]
  have hdo : ∀ k l : Fin 2, ⁅dEven 1 1 2 Λ k, dOdd 1 1 2 Λ l⁆ = 0 := fun k l ↦ by
    rw [← lie_skew, bracket_dOdd_dEven, neg_zero]
  have hR_s : R s = wedge2 (R := ℝ) d3 d4 := by simp [R, g, s, d3, d4, areaBivector_eq]
  have hR_z : R z = 0 := by simp [R, g, z]
  have hR_d1 : R d1 = wedge2 (R := ℝ) z d1 := by simp [R, g, d1]
  have hR_d2 : R d2 = wedge2 (R := ℝ) z d2 := by simp [R, g, d2]
  have hR_d3 : R d3 = 0 := by simp [R, g, d3]
  have hR_d4 : R d4 = 0 := by simp [R, g, d4]
  have hR_coc : IsLieOneCocycleWedge2 R := by
    let R₁ : g →ₗ[ℝ] ⋀[ℝ]^2 g := (sDual 1 1 2 Λ 0).smulRight (areaBivector 1 1 2 Λ 1)
    let R₂ : g →ₗ[ℝ] ⋀[ℝ]^2 g :=
      (dOddDual 1 1 2 Λ 0).smulRight (wedge2 (R := ℝ) z d1) +
      (dEvenDual 1 1 2 Λ 0).smulRight (wedge2 (R := ℝ) z d2)
    have hR_eq : R = R₁ + R₂ := by ext x; simp [R, R₁, R₂, add_assoc]
    rw [hR_eq]
    refine isLieOneCocycleWedge2_add
      (isLieOneCocycleWedge2_smulRight_invariant (sDual 1 1 2 Λ 0)
        (fun x y ↦ by simp [flatLieAlgebra_bracket, flatLieBracket_inl])
        (areaBivector 1 1 2 Λ 1) (areaBivector_mem_invariantWedge2_local 1)) ?_
    let P : g →ₗ[ℝ] g :=
      (dOddDual 1 1 2 Λ 0).smulRight d1 + (dEvenDual 1 1 2 Λ 0).smulRight d2
    refine isLieOneCocycleWedge2_zWedge_of_deriv 0 P (weightPlaneProj_deriv_eq 0) R₂ (fun x ↦ ?_)
    simp [R₂, P, z, d1, d2, wedge2_add_right, wedge2_smul_right]
  have hH2 : IsIdentityTypeCocycle R := by
    refine ⟨hR_coc, fun a ha ↦ ?_, fun ℓ ↦ ?_⟩
    · have hRa : R a = (sDual 1 1 2 Λ 0 a) • areaBivector 1 1 2 Λ 1 := by
        simp only [R, LinearMap.add_apply, LinearMap.smulRight_apply,
          dOddDual_eq_zero_of_mem_aSubspace 0 ha, dEvenDual_eq_zero_of_mem_aSubspace 0 ha,
          zero_smul, add_zero]
      rw [hRa]
      exact Submodule.smul_mem _ _ (areaBivector_mem_invariantWedge2_local 1)
    · fin_cases ℓ
      · refine ⟨z, zVec_mem_aSubspace 0, fun u hu ↦ ?_⟩
        refine Submodule.span_induction (by rintro x (rfl | rfl) <;> simp [hR_d1, hR_d2, d1, d2])
          (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, wedge2_add_right])
          (fun _ _ _ ha ↦ by rw [map_smul, ha, wedge2_smul_right]) hu
      · refine ⟨0, Submodule.zero_mem _, fun u hu ↦ ?_⟩
        refine Submodule.span_induction (by rintro x (rfl | rfl) <;> simp [hR_d3, hR_d4, d3, d4])
          (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, wedge2_add_right])
          (fun _ _ _ ha ↦ by rw [map_smul, ha, wedge2_smul_right]) hu
  have hr_ne : r ≠ 0 := fun h0 ↦ by
    have hp := congrArg (pairWedge2 (sDual 1 1 2 Λ 0) (zDual 1 1 2 Λ 0)) h0
    simp [r, s, z, sVec_apply, zVec_apply] at hp
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have hp := congrArg (fun f : g →ₗ[ℝ] ⋀[ℝ]^2 g ↦
      pairWedge2 (dOddDual 1 1 2 Λ 1) (dEvenDual 1 1 2 Λ 1) (f s)) h0
    simp [hR_s, d3, d4, dOdd_apply, dEven_apply] at hp
  have hsqR : cobrackSquare R = 0 := by
    refine linearMap_flatLie_eq_zero_of_basis (cobrackSquare R)
      (fun i ↦ by
        fin_cases i; change cobrackSquare R s = 0
        rw [cobrackSquare_apply, hR_s, bivectorCocycleBracket_wedge2, hR_d4, hR_d3]; simp)
      (fun j ↦ by fin_cases j; change cobrackSquare R z = 0; simp [cobrackSquare_apply, hR_z])
      (fun ℓ ↦ by
        fin_cases ℓ
        · change cobrackSquare R d1 = 0
          rw [cobrackSquare_apply, hR_d1, bivectorCocycleBracket_wedge2, hR_d1, hR_z]
          simp [wedge3_self_outer]
        · change cobrackSquare R d3 = 0; simp [cobrackSquare_apply, hR_d3])
      (fun ℓ ↦ by
        fin_cases ℓ
        · change cobrackSquare R d2 = 0
          rw [cobrackSquare_apply, hR_d2, bivectorCocycleBracket_wedge2, hR_d2, hR_z]
          simp [wedge3_self_outer]
        · change cobrackSquare R d4 = 0; simp [cobrackSquare_apply, hR_d4])
  have hΨ_eq : couplingTrivector r R = (-2 : ℝ) • wedge3 (R := ℝ) d3 d4 z := by
    rw [couplingTrivector_def, bivectorCocycleBracket_wedge2, hR_z, hR_s,
      map_zero, LinearMap.zero_apply, zero_sub, bivectorWedgeVec_wedge2, smul_neg, ← neg_smul]
    have hsch : schoutenBracket (R := ℝ) r r = 0 := by
      rw [show r = wedge2 (R := ℝ) s z from rfl, schoutenBracket_wedge2_wedge2]
      simp [g, s, z, wedge3_zero_left]
    rw [hsch, zero_add]
  have hΨ_ne : couplingTrivector r R ≠ 0 := by
    rw [hΨ_eq]
    intro h0
    have hp := congrArg (pairWedge3 (dOddDual 1 1 2 Λ 1) (dEvenDual 1 1 2 Λ 1)
      (zDual 1 1 2 Λ 0)) h0
    simp [d3, d4, z, dOdd_apply, dEven_apply, zVec_apply] at hp
  have hΨ_inv : couplingTrivector r R ∈ invariantWedge3 ℝ g := by
    rw [hΨ_eq, mem_invariantWedge3_iff]
    intro x
    have h0 : adCoboundaryWedge3 (wedge3 (R := ℝ) d3 d4 z) = 0 :=
      linearMap_flatLie_eq_zero_of_basis (adCoboundaryWedge3 (wedge3 (R := ℝ) d3 d4 z))
        (fun i ↦ by
          fin_cases i
          rw [adCoboundaryWedge3_apply]
          change adWedge3 s (wedge3 d3 d4 z) = 0
          rw [adWedge3_wedge3]
          dsimp only [s, z, d3, d4]
          rw [bracket_sVec_dOdd, bracket_sVec_dEven, bracket_zVec_right, hΛ1,
            wedge3_zero_right, add_zero, wedge3_smul_left, wedge3_self_left, smul_zero, zero_add,
            wedge3_smul_mid, wedge3_self_left, smul_zero])
        (fun j ↦ by rw [adCoboundaryWedge3_apply]; exact adWedge3_zVec_eq_zero j _)
        (fun ℓ ↦ by
          rw [adCoboundaryWedge3_apply]
          change adWedge3 (dOdd 1 1 2 Λ ℓ) (wedge3 d3 d4 z) = 0
          simp [adWedge3_wedge3, z, d3, d4, wedge3_zero_left, wedge3_zero_mid, wedge3_zero_right])
        (fun ℓ ↦ by
          rw [adCoboundaryWedge3_apply]
          change adWedge3 (dEven 1 1 2 Λ ℓ) (wedge3 d3 d4 z) = 0
          simp [adWedge3_wedge3, z, d3, d4, hdo, wedge3_zero_left, wedge3_zero_mid,
            wedge3_zero_right])
    rw [map_smul]
    have hx := congrArg (fun f : g →ₗ[ℝ] ⋀[ℝ]^3 g ↦ f x) h0
    simp only [adCoboundaryWedge3_apply, LinearMap.zero_apply] at hx
    rw [hx, smul_zero]
  have hR_bia : IsLieBialgebra R :=
    (isLieBialgebra_iff R).mpr ⟨hR_coc, (cobrackSquare_eq_zero_iff R).mp hsqR⟩
  have hξ_bia : IsLieBialgebra (adCoboundary (R := ℝ) r + R) :=
    (thm_splitting_bialgebra hrow hH1 r hH2).mpr ⟨hR_bia, hΨ_inv⟩
  exact ⟨1, 1, 2, Λ, r, R, hrow, hH1, hH2, hr_ne, hR_ne, hΨ_ne, hξ_bia⟩

end CounterexampleAndWitness

end Papers.arxiv_2310_12966

end
