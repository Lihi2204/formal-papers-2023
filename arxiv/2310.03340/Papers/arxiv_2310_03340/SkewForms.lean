module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Gupta, Sugata Mandal, "Constant rank
   subspaces of alternating bilinear forms from Galois Theory", arXiv:2310.03340,
   https://arxiv.org/abs/2310.03340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Alternating.Basis
public import PaperLib.LinearAlgebra.BilinearMap.Multilinear
public import Mathlib.RingTheory.Trace.Defs
public import TauCeti.FieldTheory.Galois.FixedField

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import TauCeti.FieldTheory.Galois.Hilbert90

/-!
# Alternating Skew-Forms from Galois Automorphisms

This module provides the foundational theory of constant-rank subspaces of alternating bilinear
forms and the skew-forms $f_{b,\sigma}$ from Sections 1 and 2 of Ashish Gupta and Sugata Mandal,
*Constant rank subspaces of alternating bilinear forms from Galois Theory* (`arXiv:2310.03340v1`).

## Main declarations

* `Papers.«arxiv-2310.03340».bilinRank`, `Papers.«arxiv-2310.03340».IsConstRankSubspace`,
  `Papers.«arxiv-2310.03340».finrank_altSubmodule_eq_choose`
* `Papers.«arxiv-2310.03340».skewForm`, `Papers.«arxiv-2310.03340».skewFormMap`,
  `Papers.«arxiv-2310.03340».skewSubspace`, `Papers.«arxiv-2310.03340».skewForm_inv`,
  `Papers.«arxiv-2310.03340».skewSubspace_inv`,
  `Papers.«arxiv-2310.03340».skewForm_apply_eq_traceForm`,
  `Papers.«arxiv-2310.03340».mem_ker_skewForm_iff`,
  `Papers.«arxiv-2310.03340».skewForm_eq_zero_iff`
* `Papers.«arxiv-2310.03340».not_nondegenerate_skewForm_iff`,
  `Papers.«arxiv-2310.03340».bilinRank_skewForm_of_exists_sq_div`,
  `Papers.«arxiv-2310.03340».bilinRank_skewForm_of_forall_sq_div_ne`,
  `Papers.«arxiv-2310.03340».exists_units_apply_div_ne_sq_div_of_even_orderOf`,
  `Papers.«arxiv-2310.03340».exists_nondegenerate_skewForm_of_even_orderOf`,
  `Papers.«arxiv-2310.03340».skewFormEquivOfSqNeOne`,
  `Papers.«arxiv-2310.03340».finrank_skewSubspace_of_sq_ne_one`,
  `Papers.«arxiv-2310.03340».ker_skewFormMap_of_orderOf_eq_two`,
  `Papers.«arxiv-2310.03340».finrank_skewSubspace_of_orderOf_eq_two`,
  `Papers.«arxiv-2310.03340».isConstRankSubspace_skewSubspace_of_orderOf_eq_two`,
  `Papers.«arxiv-2310.03340».bilinRank_skewForm_of_odd_orderOf`,
  `Papers.«arxiv-2310.03340».isConstRankSubspace_skewSubspace_of_odd_orderOf`,
  `Papers.«arxiv-2310.03340».bilinRank_skewForm_of_orderOf_eq_two_mul`,
  `Papers.«arxiv-2310.03340».bilinRank_skewForm_eq_sub_iff_not_nondegenerate`

## Source correspondence

* Section 1 (`\eqref{defn-sk-frm}`): `bilinRank`, `IsConstRankSubspace`,
  `finrank_altSubmodule_eq_choose`, `skewForm`, `skewFormMap`, `skewSubspace`.
* Section 2 (`\label{GQ degeneracy condition}`, `\label{existance a non degenarate}`,
  `\label{isomorphism}`, `\label{rank of f b sigma for odd case }`,
  `\label{rank of f b sigma for even case }`): `not_nondegenerate_skewForm_iff`,
  `bilinRank_skewForm_of_exists_sq_div`, `bilinRank_skewForm_of_forall_sq_div_ne`,
  `exists_units_apply_div_ne_sq_div_of_even_orderOf`,
  `exists_nondegenerate_skewForm_of_even_orderOf`, `skewFormEquivOfSqNeOne`,
  `finrank_skewSubspace_of_sq_ne_one`, `ker_skewFormMap_of_orderOf_eq_two`,
  `finrank_skewSubspace_of_orderOf_eq_two`,
  `isConstRankSubspace_skewSubspace_of_orderOf_eq_two`, `bilinRank_skewForm_of_odd_orderOf`,
  `isConstRankSubspace_skewSubspace_of_odd_orderOf`, `bilinRank_skewForm_of_orderOf_eq_two_mul`,
  `bilinRank_skewForm_eq_sub_iff_not_nondegenerate`.

-/

public section

namespace Papers.arxiv_2310_03340

/-! ### 1. Constant-Rank Subspaces of Alternating Bilinear Forms -/

section ConstantRank

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The rank of a $K$-bilinear form `B : LinearMap.BilinForm K V`, defined as the $K$-dimension
of the range of the associated linear map `B : V →ₗ[K] V →ₗ[K] K`. -/
@[expose] noncomputable def bilinRank (B : LinearMap.BilinForm K V) : ℕ :=
  Module.finrank K (LinearMap.range B)

/-- Definitional unfolding of `bilinRank`. -/
theorem bilinRank_def (B : LinearMap.BilinForm K V) :
    bilinRank B = Module.finrank K (LinearMap.range B) :=
  rfl

/-- Rank–nullity identity for a bilinear form on a finite-dimensional vector space. -/
theorem bilinRank_add_finrank_ker [FiniteDimensional K V] (B : LinearMap.BilinForm K V) :
    bilinRank B + Module.finrank K (LinearMap.ker B) = Module.finrank K V :=
  LinearMap.finrank_range_add_finrank_ker B

/-- The rank of a bilinear form on a finite-dimensional vector space is at most the dimension. -/
theorem bilinRank_le_finrank [FiniteDimensional K V] (B : LinearMap.BilinForm K V) :
    bilinRank B ≤ Module.finrank K V := by
  rw [← bilinRank_add_finrank_ker B]
  exact Nat.le_add_right _ _

/-- A bilinear form on a finite-dimensional vector space is nondegenerate if and only if its rank
equals the dimension of the space. -/
theorem bilinRank_eq_finrank_iff_nondegenerate [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) :
    bilinRank B = Module.finrank K V ↔ B.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, ← Submodule.finrank_eq_zero,
    ← bilinRank_add_finrank_ker B]
  omega

/-- A bilinear form on a finite-dimensional vector space has rank zero if and only if it is the
zero form. -/
theorem bilinRank_eq_zero_iff [FiniteDimensional K V] (B : LinearMap.BilinForm K V) :
    bilinRank B = 0 ↔ B = 0 := by
  rw [bilinRank_def, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]

/-- A subspace `W` of alternating $K$-bilinear forms on `V` is a constant-rank subspace of rank
`r` (an $r$-subspace) if every nonzero form in `W` has rank `r`. -/
@[expose] def IsConstRankSubspace (r : ℕ)
    (W : Submodule K (LinearMap.BilinMap.altSubmodule K V K)) : Prop :=
  ∀ f ∈ W, f ≠ 0 → bilinRank (f : LinearMap.BilinForm K V) = r

/-- Definitional unfolding of `IsConstRankSubspace`. -/
theorem isConstRankSubspace_def (r : ℕ)
    (W : Submodule K (LinearMap.BilinMap.altSubmodule K V K)) :
    IsConstRankSubspace r W =
      ∀ f ∈ W, f ≠ 0 → bilinRank (f : LinearMap.BilinForm K V) = r :=
  rfl

/-- Characterization of `IsConstRankSubspace`. -/
theorem isConstRankSubspace_iff {r : ℕ}
    {W : Submodule K (LinearMap.BilinMap.altSubmodule K V K)} :
    IsConstRankSubspace r W ↔
      ∀ f ∈ W, f ≠ 0 → bilinRank (f : LinearMap.BilinForm K V) = r :=
  Iff.rfl

/-- Over a finite-dimensional vector space `V`, a subspace of alternating forms has constant rank
`Module.finrank K V` if and only if every nonzero form in it is nondegenerate. -/
theorem isConstRankSubspace_finrank_iff_nondegenerate [FiniteDimensional K V]
    {W : Submodule K (LinearMap.BilinMap.altSubmodule K V K)} :
    IsConstRankSubspace (Module.finrank K V) W ↔
      ∀ f ∈ W, f ≠ 0 → (f : LinearMap.BilinForm K V).Nondegenerate :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ bilinRank_eq_finrank_iff_nondegenerate _

/-- Passing to a sub-submodule preserves `IsConstRankSubspace`. -/
theorem IsConstRankSubspace.mono {r : ℕ}
    {W₁ W₂ : Submodule K (LinearMap.BilinMap.altSubmodule K V K)}
    (h : W₁ ≤ W₂) (hW₂ : IsConstRankSubspace r W₂) :
    IsConstRankSubspace r W₁ :=
  fun f hf hne ↦ hW₂ f (h hf) hne

/-- The trivial subspace `⊥` is an $r$-subspace for every `r`. -/
theorem isConstRankSubspace_bot (r : ℕ) :
    IsConstRankSubspace r (⊥ : Submodule K (LinearMap.BilinMap.altSubmodule K V K)) :=
  fun _ hf hne ↦ absurd ((Submodule.mem_bot K).mp hf) hne

end ConstantRank

/-- The space of alternating $K$-bilinear forms on a finite-dimensional vector space `V` has
dimension `(Module.finrank K V).choose 2`. -/
theorem finrank_altSubmodule_eq_choose (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] :
    Module.finrank K (LinearMap.BilinMap.altSubmodule K V K) = (Module.finrank K V).choose 2 :=
  (AlternatingMap.altBilinSubmoduleEquiv K V K).symm.finrank_eq.trans
    (AlternatingMap.finrank_eq_choose K V 2)

/-! ### 2. Skew-Forms `f_{b,\sigma}` and Subspaces `A^\sigma` -/

section SkewForms

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The alternating $K$-bilinear form $f_{b,\sigma}(x, y) = \mathrm{Tr}_{L/K}(b(x\sigma(y) -
\sigma(x)y))$ on a field extension `L / K` for $\sigma \in \mathrm{Aut}_K(L)$ and $b \in L$. -/
@[expose] noncomputable def skewForm (σ : L ≃ₐ[K] L) (b : L) :
    LinearMap.BilinMap.altSubmodule K L K :=
  ⟨LinearMap.mk₂ K (fun x y ↦ Algebra.trace K L (b * (x * σ y - σ x * y)))
      (fun x₁ x₂ y ↦ by
        have h : b * ((x₁ + x₂) * σ y - σ (x₁ + x₂) * y) =
            b * (x₁ * σ y - σ x₁ * y) + b * (x₂ * σ y - σ x₂ * y) := by
          rw [map_add]
          ring
        rw [h, map_add])
      (fun c x y ↦ by
        have h : b * ((c • x) * σ y - σ (c • x) * y) =
            c • (b * (x * σ y - σ x * y)) := by
          simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes]
          ring
        rw [h, map_smul])
      (fun x y₁ y₂ ↦ by
        have h : b * (x * σ (y₁ + y₂) - σ x * (y₁ + y₂)) =
            b * (x * σ y₁ - σ x * y₁) + b * (x * σ y₂ - σ x * y₂) := by
          rw [map_add]
          ring
        rw [h, map_add])
      (fun c x y ↦ by
        have h : b * (x * σ (c • y) - σ x * (c • y)) =
            c • (b * (x * σ y - σ x * y)) := by
          simp only [Algebra.smul_def, map_mul, AlgEquiv.commutes]
          ring
        rw [h, map_smul]),
    fun x ↦ by simp [mul_comm x (σ x)]⟩

/-- Evaluating `skewForm K L σ b` as a bilinear form at `(x, y)`. -/
@[simp, grind =]
theorem coe_skewForm_apply (σ : L ≃ₐ[K] L) (b x y : L) :
    (skewForm K L σ b : LinearMap.BilinForm K L) x y =
      Algebra.trace K L (b * (x * σ y - σ x * y)) :=
  rfl

/-- The $K$-linear map $b \mapsto f_{b,\sigma}$ from `L` into `altSubmodule K L K`. -/
@[expose] noncomputable def skewFormMap (σ : L ≃ₐ[K] L) :
    L →ₗ[K] LinearMap.BilinMap.altSubmodule K L K where
  toFun := skewForm K L σ
  map_add' b₁ b₂ := by
    ext x y
    simp [add_mul]
  map_smul' c b := by
    ext x y
    simp [Algebra.smul_mul_assoc]

/-- Evaluating `skewFormMap K L σ` at `b` yields `skewForm K L σ b`. -/
@[simp, grind =]
theorem skewFormMap_apply (σ : L ≃ₐ[K] L) (b : L) :
    skewFormMap K L σ b = skewForm K L σ b :=
  rfl

/-- The $K$-subspace $A^\sigma = \{f_{b,\sigma} \mid b \in L\}$ of alternating $K$-bilinear
forms on `L`. -/
@[expose] noncomputable def skewSubspace (σ : L ≃ₐ[K] L) :
    Submodule K (LinearMap.BilinMap.altSubmodule K L K) :=
  LinearMap.range (skewFormMap K L σ)

/-- Definitional unfolding of `skewSubspace`. -/
theorem skewSubspace_def (σ : L ≃ₐ[K] L) :
    skewSubspace K L σ = LinearMap.range (skewFormMap K L σ) :=
  rfl

/-- Membership characterization for `skewSubspace K L σ`. -/
@[simp, grind =]
theorem mem_skewSubspace_iff (σ : L ≃ₐ[K] L) (f : LinearMap.BilinMap.altSubmodule K L K) :
    f ∈ skewSubspace K L σ ↔ ∃ b : L, skewForm K L σ b = f :=
  Iff.rfl

/-- Every `skewForm K L σ b` lies in `skewSubspace K L σ`. -/
theorem skewForm_mem_skewSubspace (σ : L ≃ₐ[K] L) (b : L) :
    skewForm K L σ b ∈ skewSubspace K L σ :=
  ⟨b, rfl⟩

/-- Inverting $\sigma$ negates and twists the parameter:
$f_{b,\sigma^{-1}} = f_{-\sigma(b),\sigma}$. -/
theorem skewForm_inv (σ : L ≃ₐ[K] L) (b : L) :
    skewForm K L σ⁻¹ b = skewForm K L σ (-σ b) := by
  ext x y
  simp only [coe_skewForm_apply, AlgEquiv.aut_inv]
  rw [← Algebra.trace_eq_of_algEquiv σ (b * (x * σ.symm y - σ.symm x * y))]
  congr 1
  simp only [map_mul, map_sub, AlgEquiv.apply_symm_apply]
  ring

/-- The subspace $A^\sigma$ depends only on the inverse pair $\{\sigma, \sigma^{-1}\}$:
$A^{\sigma^{-1}} = A^\sigma$. -/
@[simp]
theorem skewSubspace_inv (σ : L ≃ₐ[K] L) :
    skewSubspace K L σ⁻¹ = skewSubspace K L σ := by
  ext f
  simp only [mem_skewSubspace_iff]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨-σ b, (skewForm_inv K L σ b).symm⟩
  · rintro ⟨b, rfl⟩
    refine ⟨-σ⁻¹ b, ?_⟩
    rw [skewForm_inv, map_neg, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, neg_neg]

/-- Fundamental trace-form identity: $f_{b,\sigma}(x, y) =
\mathrm{Tr}_{L/K}((\sigma^{-1}(b)\sigma^{-1}(x) - b\sigma(x))y)$. -/
theorem skewForm_apply_eq_traceForm (σ : L ≃ₐ[K] L) (b x y : L) :
    (skewForm K L σ b : LinearMap.BilinForm K L) x y =
      Algebra.traceForm K L (σ⁻¹ b * σ⁻¹ x - b * σ x) y := by
  simp only [coe_skewForm_apply, Algebra.traceForm_apply, AlgEquiv.aut_inv]
  have h1 : Algebra.trace K L (b * x * σ y) = Algebra.trace K L (σ.symm b * σ.symm x * y) := by
    rw [← Algebra.trace_eq_of_algEquiv σ (σ.symm b * σ.symm x * y)]
    congr 1
    simp only [map_mul, AlgEquiv.apply_symm_apply]
  calc Algebra.trace K L (b * (x * σ y - σ x * y))
      = Algebra.trace K L (b * x * σ y - b * σ x * y) := by congr 1; ring
    _ = Algebra.trace K L (b * x * σ y) - Algebra.trace K L (b * σ x * y) := map_sub _ _ _
    _ = Algebra.trace K L (σ.symm b * σ.symm x * y) - Algebra.trace K L (b * σ x * y) := by rw [h1]
    _ = Algebra.trace K L ((σ.symm b * σ.symm x - b * σ x) * y) := by
        rw [← map_sub]; congr 1; ring

variable {K L}

/-- An element $x \in L$ belongs to the radical of $f_{b,\sigma}$ if and only if
$bx = \sigma(b)\sigma^2(x)$. -/
theorem mem_ker_skewForm_iff [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (σ : L ≃ₐ[K] L) (b x : L) :
    x ∈ LinearMap.ker (skewForm K L σ b : LinearMap.BilinForm K L) ↔ b * x = σ b * σ (σ x) := by
  rw [LinearMap.mem_ker]
  have hiff : ((skewForm K L σ b : LinearMap.BilinForm K L) x = 0) ↔
      σ⁻¹ b * σ⁻¹ x - b * σ x = 0 := by
    constructor
    · intro hx
      refine (_root_.traceForm_nondegenerate K L).1 _ fun y ↦ ?_
      rw [← skewForm_apply_eq_traceForm, hx, LinearMap.zero_apply]
    · intro h0
      ext y
      rw [skewForm_apply_eq_traceForm, h0, Algebra.traceForm_apply, zero_mul, map_zero]
      rfl
  rw [hiff, sub_eq_zero, AlgEquiv.aut_inv]
  constructor
  · intro h
    have hσ := congrArg σ h
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using hσ
  · intro h
    have hσ := congrArg σ.symm h
    simpa only [map_mul, AlgEquiv.symm_apply_apply] using hσ

/-- Vanishing criterion for $f_{b,\sigma}$: $f_{b,\sigma} = 0$ if and only if either $b = 0$ or
$\sigma^2 = 1$ and $\sigma(b) = b$. -/
theorem skewForm_eq_zero_iff [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (σ : L ≃ₐ[K] L) (b : L) :
    skewForm K L σ b = 0 ↔ b = 0 ∨ (σ ^ 2 = 1 ∧ σ b = b) := by
  constructor
  · intro h0
    have hker : ∀ x : L, b * x = σ b * σ (σ x) := fun x ↦ by
      rw [← mem_ker_skewForm_iff, h0]
      simp
    rcases eq_or_ne (σ ^ 2) 1 with hsq | hsq
    · right
      refine ⟨hsq, ?_⟩
      have h1 := hker 1
      have hsq1 : σ (σ 1) = 1 := by simp
      simpa [hsq1] using h1.symm
    · left
      let γ : Bool → (L →ₐ[K] L) := fun t ↦ if t then AlgHom.id K L else (σ ^ 2 : L ≃ₐ[K] L)
      have hγ_inj : Function.Injective γ := by
        rintro (_ | _) (_ | _) ht
        · rfl
        · exfalso
          change (σ ^ 2 : L ≃ₐ[K] L).toAlgHom = AlgHom.id K L at ht
          exact hsq (AlgEquiv.ext fun x ↦ DFunLike.congr_fun ht x)
        · exfalso
          change AlgHom.id K L = (σ ^ 2 : L ≃ₐ[K] L).toAlgHom at ht
          exact hsq (AlgEquiv.ext fun x ↦ DFunLike.congr_fun ht.symm x)
        · rfl
      have hli := (linearIndependent_algHom_toLinearMap K L L).comp γ hγ_inj
      let c : Bool → L := fun t ↦ if t then b else -σ b
      have hsum : (∑ t : Bool, c t • (γ t).toLinearMap) = 0 := by
        ext x
        have hx := hker x
        simp only [Fintype.sum_bool, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          c, γ, ite_true, Bool.false_eq_true, ite_false, AlgHom.toLinearMap_apply,
          AlgHom.id_apply, AlgEquiv.coe_toAlgHom, LinearMap.zero_apply]
        rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero]
        exact hx
      have hcoeff := Fintype.linearIndependent_iff.mp hli c hsum
      simpa [c] using hcoeff true
  · rintro (rfl | ⟨hsq, hfix⟩)
    · ext x y
      simp
    · ext x y
      have hker : ∀ z : L, b * z = σ b * σ (σ z) := fun z ↦ by
        have hz : σ (σ z) = z := by
          have := AlgEquiv.congr_fun hsq z
          simpa [sq, AlgEquiv.mul_apply] using this
        rw [hfix, hz]
      have hmem : ∀ z : L, z ∈ LinearMap.ker (skewForm K L σ b : LinearMap.BilinForm K L) :=
        fun z ↦ (mem_ker_skewForm_iff σ b z).mpr (hker z)
      have hxy := hmem x
      rw [LinearMap.mem_ker] at hxy
      simpa using LinearMap.congr_fun hxy y

/-- When $\sigma^2 \neq 1$, the map $b \mapsto f_{b,\sigma}$ is injective. -/
theorem skewForm_eq_zero_iff_of_sq_ne_one [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {σ : L ≃ₐ[K] L} (hsq : σ ^ 2 ≠ 1) (b : L) :
    skewForm K L σ b = 0 ↔ b = 0 := by
  rw [skewForm_eq_zero_iff]
  simp [hsq]

/-- When $\sigma^2 = 1$, $f_{b,\sigma} = 0$ if and only if $\sigma(b) = b$. -/
theorem skewForm_eq_zero_iff_of_sq_eq_one [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {σ : L ≃ₐ[K] L} (hsq : σ ^ 2 = 1) (b : L) :
    skewForm K L σ b = 0 ↔ σ b = b := by
  rw [skewForm_eq_zero_iff]
  constructor
  · rintro (rfl | ⟨_, hfix⟩)
    · simp
    · exact hfix
  · intro hfix
    exact Or.inr ⟨hsq, hfix⟩

end SkewForms

/-! ### 3. Section 2 Results (`[GQ09]`) -/

section GaloisSkewForms

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] [IsGalois K L] in
private lemma sigma_not_mem_zpowers_sq_of_even_orderOf {σ : L ≃ₐ[K] L}
    (heven : Even (orderOf σ)) : σ ∉ Subgroup.zpowers (σ ^ 2) := by
  rintro ⟨k, hk⟩
  change (σ ^ 2) ^ k = σ at hk
  have h1 : σ ^ (2 * k - 1) = 1 := by
    rw [zpow_sub, zpow_mul, show σ ^ (2 : ℤ) = σ ^ (2 : ℕ) from zpow_natCast σ 2, hk, zpow_one,
      mul_inv_cancel]
  have hpow : σ ^ (2 * k - 1).natAbs = 1 := by
    have hfin := orderOf_dvd_iff_zpow_eq_one.mpr h1
    exact orderOf_dvd_iff_pow_eq_one.mp ((Int.natCast_dvd).mp hfin)
  have hdvd : orderOf σ ∣ (2 * k - 1).natAbs := orderOf_dvd_of_pow_eq_one hpow
  have hodd : Odd (2 * k - 1).natAbs := by
    rw [Nat.odd_iff]
    omega
  exact (Nat.not_odd_iff_even.mpr heven) (hodd.of_dvd_nat hdvd)

omit [IsGalois K L] in
private lemma algebraMap_norm_fixedField_zpowers_sq_apply (σ : L ≃ₐ[K] L) (x : L) :
    (Algebra.norm (IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))) (σ x) : L) =
      σ (Algebra.norm (IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))) x : L) := by
  let F := IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))
  have hF : ∀ θ : L ≃ₐ[F] L, θ.restrictScalars K ∈ Subgroup.zpowers (σ ^ 2) := by
    intro θ
    rw [← IntermediateField.fixingSubgroup_fixedField_of_finite (Subgroup.zpowers (σ ^ 2)),
      IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact θ.commutes ⟨y, hy⟩
  have hcomm : ∀ θ : L ≃ₐ[F] L, σ (θ x) = θ (σ x) := by
    intro θ
    obtain ⟨k, hk⟩ := hF θ
    have hcomm_aut : σ * θ.restrictScalars K = θ.restrictScalars K * σ := by
      rw [← hk]
      exact (Commute.zpow_right (Commute.pow_right rfl 2) k).eq
    simpa [AlgEquiv.mul_apply] using AlgEquiv.congr_fun hcomm_aut x
  change algebraMap F L (Algebra.norm F (σ x)) = σ (algebraMap F L (Algebra.norm F x))
  simp only [Algebra.norm_eq_prod_automorphisms, map_prod]
  exact Finset.prod_congr rfl fun θ _ ↦ (hcomm θ).symm

private lemma ker_skewForm_eq_map_mulLeft_fixedField {σ : L ≃ₐ[K] L} {b : L} (hb : b ≠ 0)
    {c : Lˣ} (hc : σ b / b = (σ ^ 2) c / c) :
    LinearMap.ker (skewForm K L σ b : LinearMap.BilinForm K L) =
      Submodule.map (LinearMap.mulLeft K (c⁻¹ : L))
        (IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))).toSubalgebra.toSubmodule := by
  ext x
  rw [mem_ker_skewForm_iff, Submodule.mem_map]
  have hbc : σ b * (c : L) = b * (σ ^ 2) c := by
    field_simp [hb, c.ne_zero] at hc
    exact hc
  constructor
  · intro hx
    refine ⟨(c : L) * x, ?_, by simp⟩
    rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
      IntermediateField.mem_fixedField_zpowers_iff]
    have hmul : b * ((σ ^ 2) ((c : L) * x)) = b * ((c : L) * x) := by
      calc b * ((σ ^ 2) ((c : L) * x))
          = b * ((σ ^ 2) c * (σ ^ 2) x) := by rw [map_mul]
        _ = (b * (σ ^ 2) c) * (σ ^ 2) x := by ring
        _ = (σ b * (c : L)) * (σ ^ 2) x := by rw [hbc]
        _ = (c : L) * (σ b * σ (σ x)) := by simp only [sq, AlgEquiv.mul_apply]; ring
        _ = (c : L) * (b * x) := by rw [← hx]
        _ = b * ((c : L) * x) := by ring
    exact mul_left_cancel₀ hb hmul
  · rintro ⟨f, hf, rfl⟩
    rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
      IntermediateField.mem_fixedField_zpowers_iff] at hf
    simp only [LinearMap.mulLeft_apply]
    have hmul : b * ((c⁻¹ : L) * f) = σ b * (σ ^ 2) ((c⁻¹ : L) * f) := by
      have hcinv : (σ ^ 2) (c⁻¹ : L) * (σ ^ 2) (c : L) = 1 := by
        rw [← map_mul, mul_comm, mul_inv_cancel₀ c.ne_zero, map_one]
      have hbc_inv : b * (c⁻¹ : L) = σ b * (σ ^ 2) (c⁻¹ : L) := by
        apply mul_right_cancel₀ (b := (c : L)) c.ne_zero
        calc b * (c⁻¹ : L) * (c : L) = b * 1 := by simp
          _ = b * ((σ ^ 2) (c⁻¹ : L) * (σ ^ 2) (c : L)) := by rw [hcinv]
          _ = (b * (σ ^ 2) c) * (σ ^ 2) (c⁻¹ : L) := by ring
          _ = (σ b * (c : L)) * (σ ^ 2) (c⁻¹ : L) := by rw [hbc]
          _ = σ b * (σ ^ 2) (c⁻¹ : L) * (c : L) := by ring
      calc b * ((c⁻¹ : L) * f)
          = (b * (c⁻¹ : L)) * f := by ring
        _ = (σ b * (σ ^ 2) (c⁻¹ : L)) * (σ ^ 2) f := by rw [hbc_inv, hf]
        _ = σ b * ((σ ^ 2) (c⁻¹ : L) * (σ ^ 2) f) := by ring
        _ = σ b * (σ ^ 2) ((c⁻¹ : L) * f) := by rw [map_mul]
    simpa [sq, AlgEquiv.mul_apply] using hmul

/-- **Gow–Quinlan degeneracy criterion**: for `b ≠ 0`, $f_{b,\sigma}$ is degenerate if and only
if $\sigma(b)/b = \sigma^2(c)/c$ for some $c \in L^\times$. -/
theorem not_nondegenerate_skewForm_iff (σ : L ≃ₐ[K] L) {b : L} (hb : b ≠ 0) :
    (∃ c : Lˣ, σ b / b = (σ ^ 2) c / c) ↔
      ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate := by
  have hnd : (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate ↔
      LinearMap.ker (skewForm K L σ b : LinearMap.BilinForm K L) = ⊥ :=
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot
  rw [hnd]
  constructor
  · rintro ⟨c, hc⟩ hbot
    have hker := ker_skewForm_eq_map_mulLeft_fixedField hb hc
    rw [hbot] at hker
    have hmem : (c⁻¹ : L) ∈ (⊥ : Submodule K L) := by
      rw [hker]
      exact ⟨1, (IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))).one_mem, by simp⟩
    rw [Submodule.mem_bot] at hmem
    exact inv_ne_zero c.ne_zero hmem
  · intro hne
    have hex : ∃ x : L, x ∈ LinearMap.ker (skewForm K L σ b : LinearMap.BilinForm K L) ∧ x ≠ 0 := by
      by_contra! hzero
      apply hne
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      by_contra hx0
      exact hx0 (hzero x hx)
    rcases hex with ⟨x, hx, hx0⟩
    rw [mem_ker_skewForm_iff] at hx
    refine ⟨(Units.mk0 x hx0)⁻¹, ?_⟩
    have hx' : b * x = σ b * (σ ^ 2) x := by simpa [sq, AlgEquiv.mul_apply] using hx
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, div_inv_eq_mul]
    field_simp [hb, hx0, (σ ^ 2).map_ne_zero_iff.mpr hx0]
    exact hx'.symm

/-- Rank of a degenerate skew-form $f_{b,\sigma}$ ($b \neq 0$): when $\sigma(b)/b = \sigma^2(c)/c$,
$\mathrm{rk}(f_{b,\sigma}) = n - n / [L : L^{\langle\sigma^2\rangle}]$. -/
theorem bilinRank_skewForm_of_exists_sq_div (σ : L ≃ₐ[K] L) {b : L} (hb : b ≠ 0)
    (hc : ∃ c : Lˣ, σ b / b = (σ ^ 2) c / c) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) =
      Module.finrank K L -
        Module.finrank K L /
          Module.finrank (IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))) L := by
  rcases hc with ⟨c, hc⟩
  let F := IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))
  have hker := ker_skewForm_eq_map_mulLeft_fixedField hb hc
  have hfin_ker : Module.finrank K (LinearMap.ker (skewForm K L σ b : LinearMap.BilinForm K L)) =
      Module.finrank K F := by
    rw [hker]
    exact (Submodule.equivMapOfInjective (LinearMap.mulLeft K (c⁻¹ : L))
      (mul_right_injective₀ (inv_ne_zero c.ne_zero)) F.toSubalgebra.toSubmodule).symm.finrank_eq
  have hmul := Module.finrank_mul_finrank K F L
  have hpos : 0 < Module.finrank F L := Module.finrank_pos
  have hF : Module.finrank K F = Module.finrank K L / Module.finrank F L := by
    rw [← hmul, Nat.mul_div_cancel _ hpos]
  have hrk := bilinRank_add_finrank_ker (skewForm K L σ b : LinearMap.BilinForm K L)
  rw [hfin_ker, hF] at hrk
  exact (Nat.sub_eq_of_eq_add hrk.symm).symm

/-- Rank of a nondegenerate skew-form $f_{b,\sigma}$ ($b \neq 0$). -/
theorem bilinRank_skewForm_of_forall_sq_div_ne (σ : L ≃ₐ[K] L) {b : L} (hb : b ≠ 0)
    (hc : ∀ c : Lˣ, σ b / b ≠ (σ ^ 2) c / c) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) = Module.finrank K L := by
  rw [bilinRank_eq_finrank_iff_nondegenerate]
  by_contra hdeg
  obtain ⟨c, hc'⟩ := (not_nondegenerate_skewForm_iff σ hb).mpr hdeg
  exact hc c hc'

private lemma coeff_one_prod_one_add_C_mul_X {R ι : Type*} [CommRing R] (s : Finset ι)
    (c : ι → R) :
    (∏ i ∈ s, (1 + Polynomial.C (c i) * Polynomial.X)).coeff 1 = ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h0 : (∏ i ∈ s, (1 + Polynomial.C (c i) * Polynomial.X)).coeff 0 = 1 := by
        simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      rw [add_mul, one_mul, Polynomial.coeff_add, ih, Polynomial.C_mul_X_eq_monomial,
        Polynomial.coeff_monomial_mul, h0, mul_one, add_comm]

/-- **Gow–Quinlan existence of nondegenerate skew-forms**: if $\mathrm{ord}(\sigma)$ is even,
then there exists $b \in L^\times$ such that $\sigma(b)/b \neq \sigma^2(c)/c$ for all
$c \in L^\times$. -/
theorem exists_units_apply_div_ne_sq_div_of_even_orderOf (σ : L ≃ₐ[K] L)
    (heven : Even (orderOf σ)) :
    ∃ b : Lˣ, ∀ c : Lˣ, σ b / b ≠ (σ ^ 2) c / c := by
  let F := IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))
  have hnot : σ ∉ Subgroup.zpowers (σ ^ 2) := sigma_not_mem_zpowers_sq_of_even_orderOf heven
  have hfix : ∃ y : F, σ (y : L) ≠ (y : L) := by
    by_contra! hall
    apply hnot
    rw [← IntermediateField.fixingSubgroup_fixedField_of_finite (Subgroup.zpowers (σ ^ 2)),
      IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact hall ⟨y, hy⟩
  rcases hfix with ⟨y, hy⟩
  have hnorm_ne : ∃ b : Lˣ, (Algebra.norm F (σ (b : L)) : L) ≠ (Algebra.norm F (b : L) : L) := by
    by_cases hfin : Finite K
    · have : Finite L := Module.finite_of_finite K
      have : Finite F := Finite.of_injective _ F.val.injective
      have hy0 : y ≠ 0 := fun h0 ↦ hy (by simp [h0])
      obtain ⟨b, hb⟩ := FiniteField.unitsMap_norm_surjective F L (Units.mk0 y hy0)
      refine ⟨b, ?_⟩
      have hbval : (Algebra.norm F (b : L) : L) = (y : L) := by
        have := congrArg (fun u : Fˣ ↦ ((u : F) : L)) hb
        simpa using this
      rw [algebraMap_norm_fixedField_zpowers_sq_apply, hbval]
      exact hy
    · have hinf : Infinite K := not_finite_iff_infinite.mp hfin
      obtain ⟨a, ha⟩ := Algebra.trace_surjective F L y
      let P : Polynomial L :=
        ∏ θ : L ≃ₐ[F] L, (1 + Polynomial.C (θ a) * Polynomial.X) -
          ∏ θ : L ≃ₐ[F] L, (1 + Polynomial.C (σ (θ a)) * Polynomial.X)
      have hP1 : P.coeff 1 = (y : L) - σ (y : L) := by
        have htr : ∑ θ : L ≃ₐ[F] L, θ a = (y : L) := by
          rw [← trace_eq_sum_automorphisms (K := F) (L := L) a, ha]
          rfl
        have htr2 : ∑ θ : L ≃ₐ[F] L, σ (θ a) = σ (y : L) := by
          rw [← map_sum, htr]
        simp only [P, Polynomial.coeff_sub, coeff_one_prod_one_add_C_mul_X, htr, htr2]
      have hPne : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun q : Polynomial L ↦ q.coeff 1) h0
        rw [hP1, Polynomial.coeff_zero, sub_eq_zero] at hc
        exact hy hc.symm
      classical
      let S : Finset K := P.roots.toFinset.preimage (algebraMap K L)
        (algebraMap K L).injective.injOn
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
      have hne_eval : P.eval (algebraMap K L t) ≠ 0 := by
        intro hev
        apply ht
        rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
        exact hev
      let b₀ : L := 1 + a * algebraMap K L t
      have heval : P.eval (algebraMap K L t) =
          (Algebra.norm F b₀ : L) - σ (Algebra.norm F b₀ : L) := by
        have h1 : ∀ θ : L ≃ₐ[F] L, 1 + θ a * algebraMap K L t = θ b₀ := by
          intro θ
          have hkt : θ (algebraMap K L t) = algebraMap K L t := by
            have := θ.commutes (algebraMap K F t)
            change θ (algebraMap F L (algebraMap K F t)) = algebraMap F L (algebraMap K F t) at this
            rwa [← IsScalarTower.algebraMap_apply K F L t] at this
          simp [b₀, map_add, map_mul, hkt]
        have h2 : ∀ θ : L ≃ₐ[F] L, 1 + σ (θ a) * algebraMap K L t = σ (θ b₀) := by
          intro θ
          rw [← h1 θ, map_add, map_one, map_mul, σ.commutes]
        change P.eval (algebraMap K L t) =
          algebraMap F L (Algebra.norm F b₀) - σ (algebraMap F L (Algebra.norm F b₀))
        rw [Algebra.norm_eq_prod_automorphisms, map_prod]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_add,
          Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        congr 1 <;> exact Finset.prod_congr rfl fun θ _ ↦ by
          first | exact h1 θ | exact h2 θ
      have hb₀ : b₀ ≠ 0 := by
        intro h0
        apply hne_eval
        rw [heval, h0]
        change (algebraMap F L (Algebra.norm F 0)) - σ (algebraMap F L (Algebra.norm F 0)) = 0
        rw [Algebra.norm_zero, map_zero, map_zero, sub_self]
      refine ⟨Units.mk0 b₀ hb₀, ?_⟩
      rw [algebraMap_norm_fixedField_zpowers_sq_apply]
      intro hEq
      apply hne_eval
      rw [heval, sub_eq_zero]
      exact hEq.symm
  rcases hnorm_ne with ⟨b, hb⟩
  refine ⟨b, fun c hc ↦ ?_⟩
  have hnorm_eq : Algebra.norm F (σ (b : L) / (b : L)) = Algebra.norm F ((σ ^ 2) (c : L) / c) :=
    congrArg (Algebra.norm F) hc
  have hrhs : Algebra.norm F ((σ ^ 2) (c : L) / c) = 1 := by
    let g : L ≃ₐ[F] L := (σ ^ 2).toFixedFieldAlgEquiv
    have hg : ∀ x : L, (σ ^ 2) x = g x := fun x ↦ (AlgEquiv.toFixedFieldAlgEquiv_apply _ x).symm
    simp_rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, hg, Algebra.norm_eq_of_algEquiv g]
    exact mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.2 c.ne_zero)
  rw [hrhs, div_eq_mul_inv, map_mul, Algebra.norm_inv, ← div_eq_mul_inv,
    div_eq_one_iff_eq (Algebra.norm_ne_zero_iff.2 b.ne_zero)] at hnorm_eq
  exact hb (congrArg (algebraMap F L) hnorm_eq)

/-- If $\mathrm{ord}(\sigma)$ is even, then there exists $b \in L^\times$ such that $f_{b,\sigma}$
is nondegenerate. -/
theorem exists_nondegenerate_skewForm_of_even_orderOf (σ : L ≃ₐ[K] L)
    (heven : Even (orderOf σ)) :
    ∃ b : Lˣ, (skewForm K L σ (b : L) : LinearMap.BilinForm K L).Nondegenerate := by
  obtain ⟨b, hb⟩ := exists_units_apply_div_ne_sq_div_of_even_orderOf σ heven
  refine ⟨b, ?_⟩
  by_contra hdeg
  obtain ⟨c, hc⟩ := (not_nondegenerate_skewForm_iff σ b.ne_zero).mpr hdeg
  exact hb c hc

variable (K L)

/-- When $\sigma^2 \neq 1$, $b \mapsto f_{b,\sigma}$ induces a $K$-linear equivalence
$L \simeq_K A^\sigma$. -/
@[expose] noncomputable def skewFormEquivOfSqNeOne (σ : L ≃ₐ[K] L) (hsq : σ ^ 2 ≠ 1) :
    L ≃ₗ[K] skewSubspace K L σ where
  toLinearMap := (skewFormMap K L σ).rangeRestrict
  invFun f := Classical.choose f.2
  left_inv b := by
    have hb : skewFormMap K L σ (Classical.choose (⟨skewForm K L σ b, ⟨b, rfl⟩⟩ :
        skewSubspace K L σ).2) = skewFormMap K L σ b :=
      Classical.choose_spec (⟨skewForm K L σ b, ⟨b, rfl⟩⟩ : skewSubspace K L σ).2
    have hsub : skewForm K L σ (Classical.choose (⟨skewForm K L σ b, ⟨b, rfl⟩⟩ :
        skewSubspace K L σ).2 - b) = 0 := by
      rw [← skewFormMap_apply, map_sub, hb, sub_self]
    exact sub_eq_zero.mp ((skewForm_eq_zero_iff_of_sq_ne_one hsq _).mp hsub)
  right_inv f := Subtype.ext (Classical.choose_spec f.2)

/-- Applying `skewFormEquivOfSqNeOne` to `b` recovers `skewForm K L σ b`. -/
@[simp]
theorem coe_skewFormEquivOfSqNeOne_apply (σ : L ≃ₐ[K] L) (hsq : σ ^ 2 ≠ 1) (b : L) :
    (skewFormEquivOfSqNeOne K L σ hsq b : LinearMap.BilinMap.altSubmodule K L K) =
      skewForm K L σ b :=
  rfl

/-- Applying the inverse of `skewFormEquivOfSqNeOne` to `skewForm K L σ b` returns `b`. -/
@[simp]
theorem skewFormEquivOfSqNeOne_symm_skewForm (σ : L ≃ₐ[K] L) (hsq : σ ^ 2 ≠ 1) (b : L) :
    (skewFormEquivOfSqNeOne K L σ hsq).symm ⟨skewForm K L σ b, ⟨b, rfl⟩⟩ = b :=
  (skewFormEquivOfSqNeOne K L σ hsq).symm_apply_apply b

variable {K L}

/-- When $\sigma^2 \neq 1$, $\dim_K A^\sigma = [L : K]$. -/
theorem finrank_skewSubspace_of_sq_ne_one (σ : L ≃ₐ[K] L) (hsq : σ ^ 2 ≠ 1) :
    Module.finrank K (skewSubspace K L σ) = Module.finrank K L :=
  (skewFormEquivOfSqNeOne K L σ hsq).symm.finrank_eq

/-- When $\mathrm{ord}(\sigma) = 2$, the kernel of $b \mapsto f_{b,\sigma}$ is the fixed field
$L^{\langle \sigma \rangle}$. -/
theorem ker_skewFormMap_of_orderOf_eq_two (σ : L ≃ₐ[K] L) (hord : orderOf σ = 2) :
    LinearMap.ker (skewFormMap K L σ) =
      (IntermediateField.fixedField (Subgroup.zpowers σ)).toSubalgebra.toSubmodule := by
  have hsq : σ ^ 2 = 1 := hord ▸ pow_orderOf_eq_one σ
  ext b
  rw [LinearMap.mem_ker, skewFormMap_apply, skewForm_eq_zero_iff_of_sq_eq_one hsq,
    Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra,
    IntermediateField.mem_fixedField_zpowers_iff]

/-- When $\mathrm{ord}(\sigma) = 2$, $\dim_K A^\sigma = [L : K] / 2$. -/
theorem finrank_skewSubspace_of_orderOf_eq_two (σ : L ≃ₐ[K] L) (hord : orderOf σ = 2) :
    Module.finrank K (skewSubspace K L σ) = Module.finrank K L / 2 := by
  let F := IntermediateField.fixedField (Subgroup.zpowers σ)
  have hdeg : Module.finrank F L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord]
  have hmul : Module.finrank K F * 2 = Module.finrank K L := by
    rw [← hdeg, Module.finrank_mul_finrank]
  have hker : Module.finrank K (LinearMap.ker (skewFormMap K L σ)) = Module.finrank K F := by
    rw [ker_skewFormMap_of_orderOf_eq_two σ hord]
    rfl
  have hrk := LinearMap.finrank_range_add_finrank_ker (skewFormMap K L σ)
  rw [← skewSubspace_def, hker] at hrk
  omega

/-- When $\mathrm{ord}(\sigma) = 2$, every nonzero skew-form in $A^\sigma$ is nondegenerate, so
$A^\sigma$ is an $n$-subspace. -/
theorem isConstRankSubspace_skewSubspace_of_orderOf_eq_two (σ : L ≃ₐ[K] L)
    (hord : orderOf σ = 2) :
    IsConstRankSubspace (Module.finrank K L) (skewSubspace K L σ) := by
  rw [isConstRankSubspace_finrank_iff_nondegenerate]
  rintro _ ⟨b, rfl⟩ hne
  have hsq : σ ^ 2 = 1 := hord ▸ pow_orderOf_eq_one σ
  have hb : b ≠ 0 := by
    rintro rfl
    exact hne (map_zero (skewFormMap K L σ))
  have hfix : σ b ≠ b := fun h ↦ hne ((skewForm_eq_zero_iff_of_sq_eq_one hsq b).mpr h)
  by_contra hdeg
  obtain ⟨c, hc⟩ := (not_nondegenerate_skewForm_iff σ hb).mpr hdeg
  have h1 : (σ ^ 2) (c : L) / (c : L) = 1 := by simp [hsq]
  rw [h1, div_eq_one_iff_eq hb] at hc
  exact hfix hc

/-- **Gow–Quinlan odd-order rank formula**: if $\mathrm{ord}(\sigma)$ is odd (in particular
$\mathrm{ord}(\sigma) = 2r + 1 > 1$) and $b \neq 0$, then
$\mathrm{rk}(f_{b,\sigma}) = n - n / \mathrm{ord}(\sigma)$. -/
theorem bilinRank_skewForm_of_odd_orderOf (σ : L ≃ₐ[K] L) (hodd : Odd (orderOf σ))
    {b : L} (hb : b ≠ 0) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) =
      Module.finrank K L - Module.finrank K L / orderOf σ := by
  have hcop : Nat.Coprime (orderOf σ) 2 := hodd.coprime_two_left.symm
  have hord2 : orderOf (σ ^ 2) = orderOf σ := hcop.orderOf_pow
  have hzpow : Subgroup.zpowers (σ ^ 2) = Subgroup.zpowers σ := by
    refine le_antisymm (Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers σ) 2))
      (Subgroup.zpowers_le.mpr ?_)
    obtain ⟨m, hm⟩ := hodd
    have hpow : (σ ^ 2) ^ (m + 1) = σ := by
      calc (σ ^ 2) ^ (m + 1) = σ ^ (2 * (m + 1)) := (pow_mul _ _ _).symm
        _ = σ ^ (orderOf σ + 1) := by rw [hm, mul_add, mul_one]
        _ = σ ^ orderOf σ * σ := pow_succ _ _
        _ = σ := by rw [pow_orderOf_eq_one, one_mul]
    have hmem : (σ ^ 2) ^ (m + 1) ∈ Subgroup.zpowers (σ ^ 2) :=
      pow_mem (Subgroup.mem_zpowers (σ ^ 2)) (m + 1)
    rwa [hpow] at hmem
  let F := IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))
  have hnorm1 : Algebra.norm F (σ b / b) = 1 := by
    have hσ_mem : σ ∈ Subgroup.zpowers (σ ^ 2) := hzpow ▸ Subgroup.mem_zpowers σ
    have hσ_fix : ∀ x : F, σ (x : L) = (x : L) := fun x ↦ x.2 ⟨σ, hσ_mem⟩
    let σF : L ≃ₐ[F] L := { σ with commutes' := fun x ↦ hσ_fix x }
    have hnormσ : Algebra.norm F (σ b) = Algebra.norm F b := by
      simpa [σF] using Algebra.norm_eq_of_algEquiv σF b
    rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, hnormσ,
      mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.2 hb)]
  let u : Lˣ := Units.mk0 (σ b / b) (div_ne_zero (σ.map_ne_zero_iff.mpr hb) hb)
  have hgen : ∀ θ : L ≃ₐ[F] L, θ ∈ Subgroup.zpowers (σ ^ 2).toFixedFieldAlgEquiv := by
    intro θ
    rw [AlgEquiv.zpowers_toFixedFieldAlgEquiv_eq_top]
    exact Subgroup.mem_top θ
  obtain ⟨c, hc⟩ :=
    (TauCeti.exists_smul_div_eq_iff_norm_eq_one (K := F) (L := L) (x := u) hgen).mpr hnorm1
  have hc' : σ b / b = (σ ^ 2) c / c := by
    have := congrArg (fun v : Lˣ ↦ (v : L)) hc.symm
    simpa [u, AlgEquiv.smul_units_def, Units.val_div_eq_div_val] using this
  have hfin : Module.finrank F L = orderOf σ := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord2]
  rw [bilinRank_skewForm_of_exists_sq_div σ hb ⟨c, hc'⟩, hfin]

/-- When $\mathrm{ord}(\sigma)$ is odd (in particular $\mathrm{ord}(\sigma) > 1$),
$A^\sigma$ is an $(n - n/\mathrm{ord}(\sigma))$-subspace. -/
theorem isConstRankSubspace_skewSubspace_of_odd_orderOf (σ : L ≃ₐ[K] L)
    (hodd : Odd (orderOf σ)) :
    IsConstRankSubspace (Module.finrank K L - Module.finrank K L / orderOf σ)
      (skewSubspace K L σ) := by
  rintro _ ⟨b, rfl⟩ hne
  have hb : b ≠ 0 := by
    rintro rfl
    exact hne (map_zero (skewFormMap K L σ))
  exact bilinRank_skewForm_of_odd_orderOf σ hodd hb

/-- **Gow–Quinlan even-order rank dichotomy**: if $\mathrm{ord}(\sigma) = 2r$ (so $r \ge 1$) and
$b \neq 0$, then $\mathrm{rk}(f_{b,\sigma}) \in \{n - n/r, n\}$. -/
theorem bilinRank_skewForm_of_orderOf_eq_two_mul (σ : L ≃ₐ[K] L) {r : ℕ}
    (hord : orderOf σ = 2 * r) {b : L} (hb : b ≠ 0) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) =
        Module.finrank K L - Module.finrank K L / r ∨
      bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) = Module.finrank K L := by
  have hord2 : orderOf (σ ^ 2) = r := by
    rw [orderOf_pow, hord, Nat.gcd_eq_right (dvd_mul_right 2 r), Nat.mul_div_cancel_left _ two_pos]
  have hfin : Module.finrank (IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))) L = r := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord2]
  by_cases hc : ∃ c : Lˣ, σ b / b = (σ ^ 2) c / c
  · left
    rw [bilinRank_skewForm_of_exists_sq_div σ hb hc, hfin]
  · right
    push Not at hc
    exact bilinRank_skewForm_of_forall_sq_div_ne σ hb hc

/-- For $\mathrm{ord}(\sigma) = 2r$ (so $r \ge 1$) and $b \neq 0$, $f_{b,\sigma}$ has rank
$n - n/r$ if and only if it is degenerate. -/
theorem bilinRank_skewForm_eq_sub_iff_not_nondegenerate (σ : L ≃ₐ[K] L) {r : ℕ}
    (hord : orderOf σ = 2 * r) {b : L} (hb : b ≠ 0) :
    bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) =
        Module.finrank K L - Module.finrank K L / r ↔
      ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate := by
  have hr : 1 ≤ r := by
    have hpos := orderOf_pos σ
    omega
  have hord2 : orderOf (σ ^ 2) = r := by
    rw [orderOf_pow, hord, Nat.gcd_eq_right (dvd_mul_right 2 r), Nat.mul_div_cancel_left _ two_pos]
  have hdvd : r ∣ Module.finrank K L := by
    have hmul := Module.finrank_mul_finrank K
      (IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))) L
    have hfin : Module.finrank (IntermediateField.fixedField (Subgroup.zpowers (σ ^ 2))) L = r := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hord2]
    rw [← hmul, hfin]
    exact dvd_mul_left r _
  have hdiv_pos : 0 < Module.finrank K L / r :=
    Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hdvd) hr
  have hlt : Module.finrank K L - Module.finrank K L / r < Module.finrank K L :=
    Nat.sub_lt Module.finrank_pos hdiv_pos
  have hnd : bilinRank (skewForm K L σ b : LinearMap.BilinForm K L) = Module.finrank K L ↔
      (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate :=
    bilinRank_eq_finrank_iff_nondegenerate _
  rw [← hnd]
  constructor
  · intro heq htop
    omega
  · intro hne
    exact (bilinRank_skewForm_of_orderOf_eq_two_mul σ hord hb).resolve_right hne

end GaloisSkewForms

end Papers.arxiv_2310_03340
