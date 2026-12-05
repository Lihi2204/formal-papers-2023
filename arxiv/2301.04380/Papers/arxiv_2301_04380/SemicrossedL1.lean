module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalampos Magiatis, "Ideals with
   approximate unit in semicrossed products", arXiv:2301.04380,
   https://arxiv.org/abs/2301.04380v1, DOI: https://doi.org/10.4153/s0008439523000711. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Cocompact.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Dynamical Pullbacks, Twisted $\ell^1$ Algebra, and Orbit Representations

Foundational dynamical pullbacks, twisted $\ell^1(\mathbb{Z}_+, C_0(X, \mathbb{C}))$ Banach
algebra, orbit representations, and atomic representation for the semicrossed product
$C_0(X) \times_\phi \mathbb{Z}_+$ associated to a continuous proper map $\phi : X \to X$,
formalized in Lean with standard axioms:

1. Dynamical pullbacks $\alpha_n(f) = f \circ \phi^n$ (`shiftEndo`, `shiftLinearIsometry`).
2. Twisted $\ell^1(\mathbb{Z}_+, C_0(X, \mathbb{C}))$ Banach algebra (`SemicrossedL1`,
   `monomialL1`, `monomialL1_mul_monomialL1`, `tendsto_sum_monomialL1`).
3. Contractive and faithful orbit representations `orbitRep` on $\ell^2(\mathbb{Z}_+, H_0)$ and
   canonical isometric atomic realization `atomicRep` on `BaseHilbert X`.

## Main declarations
- `Papers.arxiv_2301_04380.SemicrossedProduct.isProperMap_iterate`
- `Papers.arxiv_2301_04380.SemicrossedProduct.shiftEndo`
- `Papers.arxiv_2301_04380.SemicrossedProduct.shiftLinearIsometry`
- `Papers.arxiv_2301_04380.SemicrossedProduct.SemicrossedL1`
- `Papers.arxiv_2301_04380.SemicrossedProduct.SemicrossedL1.monomialL1`
- `Papers.arxiv_2301_04380.SemicrossedProduct.SemicrossedL1.monomialL1_mul_monomialL1`
- `Papers.arxiv_2301_04380.SemicrossedProduct.SemicrossedL1.tendsto_sum_monomialL1`
- `Papers.arxiv_2301_04380.SemicrossedProduct.monomialCLM`
- `Papers.arxiv_2301_04380.SemicrossedProduct.orbitRep`
- `Papers.arxiv_2301_04380.SemicrossedProduct.orbitRep_injective`
- `Papers.arxiv_2301_04380.SemicrossedProduct.BaseHilbert`
- `Papers.arxiv_2301_04380.SemicrossedProduct.atomicRep`
- `Papers.arxiv_2301_04380.SemicrossedProduct.atomicRep_injective`
- `Papers.arxiv_2301_04380.SemicrossedProduct.norm_atomicRep`

## Source correspondence
`main.tex` (`arXiv:2301.04380v1`), Section 1 (`lines 48–58`):
`lines 48–52` (`shiftEndo`, `shiftLinearIsometry`, `SemicrossedL1`, `monomialL1`,
`monomialL1_mul_monomialL1`, `tendsto_sum_monomialL1`) and `lines 54–57` (`monomialCLM`,
`orbitRep`, `orbitRep_injective`, `BaseHilbert`, `atomicRep`, `atomicRep_injective`,
`norm_atomicRep`).

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2301_04380

open Filter Set
open scoped Topology ZeroAtInfty ENNReal NNReal

universe u v

namespace SemicrossedProduct

/-! ### 1. Dynamical pullbacks `αₙ(f) = f ∘ φ^[n]` on `C₀(X, ℂ)` -/
section DynamicalPullbacks
variable {X : Type u} [TopologicalSpace X] {φ : X → X}
/-- Every iterate `φ^[n]` of a proper map `φ : X → X` is proper. -/
theorem isProperMap_iterate (hφ : IsProperMap φ) (n : ℕ) : IsProperMap (φ^[n]) :=
  Nat.rec (by simpa only [Function.iterate_zero] using isProperMap_id)
    (fun _ ih ↦ by rw [Function.iterate_succ]; exact ih.comp hφ) n
/-- The dynamical pullback `αₙ(f) = f ∘ φ^[n]` as a non-unital `⋆`-endomorphism of `C₀(X, ℂ)`. -/
def shiftEndo (hφ : IsProperMap φ) (n : ℕ) : C₀(X, ℂ) →⋆ₙₐ[ℂ] C₀(X, ℂ) :=
  ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ ℂ
    (isProperMap_iterate hφ n).toCocompactMap
/-- Definitional unfolding of `shiftEndo`. -/
lemma shiftEndo_def (hφ : IsProperMap φ) (n : ℕ) :
    shiftEndo hφ n = ZeroAtInftyContinuousMap.compNonUnitalStarAlgHom ℂ ℂ
      (isProperMap_iterate hφ n).toCocompactMap := rfl
@[simp, grind =] theorem shiftEndo_apply (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) (x : X) :
    shiftEndo hφ n f x = f (φ^[n] x) := rfl
@[simp, grind =] theorem shiftEndo_zero (hφ : IsProperMap φ) (f : C₀(X, ℂ)) :
    shiftEndo hφ 0 f = f := by ext x; simp
/-- Composition law `α_{m + k}(f) = α_k(α_m(f))` for dynamical pullbacks. -/
theorem shiftEndo_add (hφ : IsProperMap φ) (m k : ℕ) (f : C₀(X, ℂ)) :
    shiftEndo hφ (m + k) f = shiftEndo hφ k (shiftEndo hφ m f) := by
  ext x; simp [Function.iterate_add_apply]
/-- Every dynamical pullback `shiftEndo hφ n` is norm-contractive on `C₀(X, ℂ)`. -/
theorem norm_shiftEndo_le (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) :
    ‖shiftEndo hφ n f‖ ≤ ‖f‖ :=
  ZeroAtInftyContinuousMap.norm_comp_le f (isProperMap_iterate hφ n).toCocompactMap
/-- When `φ` is surjective, `shiftEndo hφ n` is isometric on `C₀(X, ℂ)`. -/
theorem norm_shiftEndo_eq (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ) (n : ℕ)
    (f : C₀(X, ℂ)) : ‖shiftEndo hφ n f‖ = ‖f‖ :=
  ZeroAtInftyContinuousMap.norm_comp_of_surjective f
    (g := (isProperMap_iterate hφ n).toCocompactMap) (hφ_surj.iterate n)
/-- When `φ` is surjective, `shiftEndo hφ n` bundled as a `ℂ`-linear isometry on `C₀(X, ℂ)`. -/
def shiftLinearIsometry (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ) (n : ℕ) :
    C₀(X, ℂ) →ₗᵢ[ℂ] C₀(X, ℂ) :=
  ZeroAtInftyContinuousMap.compLinearIsometry ℂ ℂ
    (isProperMap_iterate hφ n).toCocompactMap (hφ_surj.iterate n).denseRange
/-- Definitional unfolding of `shiftLinearIsometry`. -/
lemma shiftLinearIsometry_def (hφ : IsProperMap φ) (hφ_surj : Function.Surjective φ) (n : ℕ) :
    shiftLinearIsometry hφ hφ_surj n = ZeroAtInftyContinuousMap.compLinearIsometry ℂ ℂ
      (isProperMap_iterate hφ n).toCocompactMap (hφ_surj.iterate n).denseRange := rfl
@[simp, grind =] theorem shiftLinearIsometry_apply (hφ : IsProperMap φ)
    (hφ_surj : Function.Surjective φ) (n : ℕ) (f : C₀(X, ℂ)) :
    shiftLinearIsometry hφ hφ_surj n f = shiftEndo hφ n f := by
  ext x; exact congrArg (fun g : C₀(X, ℂ) ↦ g x)
    (ZeroAtInftyContinuousMap.compLinearIsometry_apply ℂ ℂ
      (isProperMap_iterate hφ n).toCocompactMap (hφ_surj.iterate n).denseRange f)
end DynamicalPullbacks

/-! ### 2. Twisted `ℓ¹(ℤ₊, C₀(X, ℂ))` Banach algebra `SemicrossedL1` -/

/-- The twisted `ℓ¹(ℤ₊, C₀(X, ℂ))` Banach algebra of formal series `∑ n, Uⁿ fₙ` with
`∑ n, ‖fₙ‖ < ∞` and multiplication `(Uⁿ f)(Uᵐ g) = U^{n + m}(αₘ(f) g)`. -/
@[ext, nolint unusedArguments]
structure SemicrossedL1 (X : Type u) [TopologicalSpace X] (φ : X → X) (_hφ : IsProperMap φ) :
    Type u where
  /-- The underlying `ℓ¹(ℕ, C₀(X, ℂ))` coefficient sequence. -/
  toLp : lp (fun _ : ℕ ↦ C₀(X, ℂ)) 1

namespace SemicrossedL1
section BanachSpace
variable {X : Type u} [TopologicalSpace X] {φ : X → X} {hφ : IsProperMap φ}
instance : Zero (SemicrossedL1 X φ hφ) := ⟨⟨0⟩⟩
instance : Add (SemicrossedL1 X φ hφ) := ⟨fun A B ↦ ⟨A.toLp + B.toLp⟩⟩
instance : Neg (SemicrossedL1 X φ hφ) := ⟨fun A ↦ ⟨-A.toLp⟩⟩
instance : Sub (SemicrossedL1 X φ hφ) := ⟨fun A B ↦ ⟨A.toLp - B.toLp⟩⟩
instance : SMul ℂ (SemicrossedL1 X φ hφ) := ⟨fun c A ↦ ⟨c • A.toLp⟩⟩
@[simp] theorem toLp_zero : (0 : SemicrossedL1 X φ hφ).toLp = 0 := rfl
@[simp] theorem toLp_add (A B : SemicrossedL1 X φ hφ) : (A + B).toLp = A.toLp + B.toLp := rfl
@[simp] theorem toLp_neg (A : SemicrossedL1 X φ hφ) : (-A).toLp = -A.toLp := rfl
@[simp] theorem toLp_sub (A B : SemicrossedL1 X φ hφ) : (A - B).toLp = A.toLp - B.toLp := rfl
@[simp] theorem toLp_smul (c : ℂ) (A : SemicrossedL1 X φ hφ) : (c • A).toLp = c • A.toLp := rfl

/-- Additive group structure on `SemicrossedL1 X φ hφ` induced from `ℓ¹`. -/
instance instAddCommGroup : AddCommGroup (SemicrossedL1 X φ hφ) where
  add_assoc _ _ _ := SemicrossedL1.ext (add_assoc _ _ _)
  zero_add _ := SemicrossedL1.ext (zero_add _); add_zero _ := SemicrossedL1.ext (add_zero _)
  nsmul n A := ⟨n • A.toLp⟩; nsmul_zero _ := SemicrossedL1.ext (zero_nsmul _)
  nsmul_succ n _ := SemicrossedL1.ext (succ_nsmul _ n); zsmul n A := ⟨n • A.toLp⟩
  zsmul_zero' _ := SemicrossedL1.ext (zero_zsmul _)
  zsmul_succ' n _ := SemicrossedL1.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := SemicrossedL1.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := SemicrossedL1.ext (neg_add_cancel _)
  add_comm _ _ := SemicrossedL1.ext (add_comm _ _)
/-- Normed additive group structure on `SemicrossedL1 X φ hφ`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (SemicrossedL1 X φ hφ) :=
  NormedAddCommGroup.induced (SemicrossedL1 X φ hφ) (lp (fun _ : ℕ ↦ C₀(X, ℂ)) 1)
    ({ toFun := toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      SemicrossedL1 X φ hφ →+ lp (fun _ : ℕ ↦ C₀(X, ℂ)) 1) (fun _ _ ↦ SemicrossedL1.ext)
@[simp] theorem norm_toLp (A : SemicrossedL1 X φ hφ) : ‖A.toLp‖ = ‖A‖ := rfl
/-- Complex normed vector space structure on `SemicrossedL1 X φ hφ`. -/
instance instNormedSpace : NormedSpace ℂ (SemicrossedL1 X φ hφ) where
  one_smul _ := SemicrossedL1.ext (one_smul ℂ _)
  mul_smul _ _ _ := SemicrossedL1.ext (mul_smul _ _ _)
  smul_zero _ := SemicrossedL1.ext (smul_zero _)
  smul_add _ _ _ := SemicrossedL1.ext (smul_add _ _ _)
  add_smul _ _ _ := SemicrossedL1.ext (add_smul _ _ _)
  zero_smul _ := SemicrossedL1.ext (zero_smul ℂ _)
  norm_smul_le c A := norm_smul_le c A.toLp
/-- Isometric `ℂ`-linear equivalence between `SemicrossedL1 X φ hφ` and
`lp (fun _ : ℕ ↦ C₀(X, ℂ)) 1`. -/
def toLpLinearIsometryEquiv : SemicrossedL1 X φ hφ ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ C₀(X, ℂ)) 1 where
  toFun := toLp; invFun y := ⟨y⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' _ := rfl
@[simp, grind =] theorem toLpLinearIsometryEquiv_apply (A : SemicrossedL1 X φ hφ) :
    toLpLinearIsometryEquiv A = A.toLp := rfl
@[simp, grind =] theorem toLpLinearIsometryEquiv_symm_apply (y : lp (fun _ : ℕ ↦ C₀(X, ℂ)) 1) :
    (toLpLinearIsometryEquiv (X := X) (φ := φ) (hφ := hφ)).symm y = ⟨y⟩ := rfl
/-- Completeness of `SemicrossedL1 X φ hφ`. -/
instance instCompleteSpace : CompleteSpace (SemicrossedL1 X φ hφ) :=
  ((toLpLinearIsometryEquiv (X := X) (φ := φ)
    (hφ := hφ)).isometry.isUniformInducing.completeSpace_congr
    toLpLinearIsometryEquiv.surjective).mpr
      (inferInstance : CompleteSpace (lp (fun _ : ℕ ↦ C₀(X, ℂ)) 1))
@[simp] theorem toLp_sum {ι : Type*} (s : Finset ι) (F : ι → SemicrossedL1 X φ hφ) :
    (∑ i ∈ s, F i).toLp = ∑ i ∈ s, (F i).toLp :=
  map_sum ({ toFun := toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    SemicrossedL1 X φ hφ →+ lp (fun _ : ℕ ↦ C₀(X, ℂ)) 1) F s
end BanachSpace

section TwistedMultiplication
variable {X : Type u} [TopologicalSpace X] {φ : X → X} {hφ : IsProperMap φ}
private lemma norm_mulSeq_le (A B : SemicrossedL1 X φ hφ) (n : ℕ) :
    ‖∑ pq ∈ Finset.antidiagonal n, shiftEndo hφ pq.2 (A.toLp pq.1) * B.toLp pq.2‖ ≤
      ∑ pq ∈ Finset.antidiagonal n, ‖A.toLp pq.1‖ * ‖B.toLp pq.2‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun pq _ ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_shiftEndo_le hφ pq.2 (A.toLp pq.1)) (norm_nonneg _)))
private lemma summable_antidiagonal_norm_mul (A B : SemicrossedL1 X φ hφ) :
    Summable fun n ↦ ∑ pq ∈ Finset.antidiagonal n, ‖A.toLp pq.1‖ * ‖B.toLp pq.2‖ :=
  summable_sum_mul_antidiagonal_of_summable_mul (f := fun n ↦ ‖A.toLp n‖)
    (g := fun n ↦ ‖B.toLp n‖) (Summable.mul_of_nonneg (lp.hasSum_norm_one A.toLp).summable
      (lp.hasSum_norm_one B.toLp).summable (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
private lemma memℓp_mulSeq (A B : SemicrossedL1 X φ hφ) :
    Memℓp (fun n ↦ ∑ pq ∈ Finset.antidiagonal n,
      shiftEndo hφ pq.2 (A.toLp pq.1) * B.toLp pq.2) 1 := by
  refine memℓp_gen ?_; rw [ENNReal.toReal_one]; simp_rw [Real.rpow_one]
  exact (summable_antidiagonal_norm_mul A B).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_mulSeq_le A B)
/-- Twisted convolution multiplication on `SemicrossedL1 X φ hφ`. -/
instance instMul : Mul (SemicrossedL1 X φ hφ) where
  mul A B := ⟨⟨fun n ↦ ∑ pq ∈ Finset.antidiagonal n,
    shiftEndo hφ pq.2 (A.toLp pq.1) * B.toLp pq.2, by exact memℓp_mulSeq A B⟩⟩

@[simp, grind =] theorem toLp_mul_apply (A B : SemicrossedL1 X φ hφ) (n : ℕ) :
    (A * B).toLp n =
      ∑ pq ∈ Finset.antidiagonal n, shiftEndo hφ pq.2 (A.toLp pq.1) * B.toLp pq.2 := rfl
private lemma norm_mul_le_aux (A B : SemicrossedL1 X φ hφ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have ha := (lp.hasSum_norm_one A.toLp).summable; have hb := (lp.hasSum_norm_one B.toLp).summable
  calc ‖A * B‖ = ∑' n, ‖(A * B).toLp n‖ := (lp.hasSum_norm_one (A * B).toLp).tsum_eq.symm
    _ ≤ ∑' n, ∑ pq ∈ Finset.antidiagonal n, ‖A.toLp pq.1‖ * ‖B.toLp pq.2‖ :=
        (lp.hasSum_norm_one (A * B).toLp).summable.tsum_le_tsum (norm_mulSeq_le A B)
          (summable_antidiagonal_norm_mul A B)
    _ = (∑' n, ‖A.toLp n‖) * (∑' n, ‖B.toLp n‖) :=
        (ha.tsum_mul_tsum_eq_tsum_sum_antidiagonal (f := fun n ↦ ‖A.toLp n‖)
          (g := fun n ↦ ‖B.toLp n‖) hb (Summable.mul_of_nonneg ha hb (fun _ ↦ norm_nonneg _)
            (fun _ ↦ norm_nonneg _))).symm
    _ = ‖A‖ * ‖B‖ := by
        rw [(lp.hasSum_norm_one A.toLp).tsum_eq, (lp.hasSum_norm_one B.toLp).tsum_eq]; rfl
private lemma mul_assoc_aux (A B C : SemicrossedL1 X φ hφ) : (A * B) * C = A * (B * C) := by
  refine SemicrossedL1.ext (lp.ext (funext fun n ↦ ?_))
  change ((A * B) * C).toLp n = (A * (B * C)).toLp n; rw [toLp_mul_apply, toLp_mul_apply]
  simp_rw [toLp_mul_apply, map_sum, map_mul, ← shiftEndo_add, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [← Finset.sum_sigma (Finset.antidiagonal n) (fun rs ↦ Finset.antidiagonal rs.1)
      (fun x : Σ rs : ℕ × ℕ, ℕ × ℕ ↦ shiftEndo hφ (x.2.2 + x.1.2) (A.toLp x.2.1) *
        (shiftEndo hφ x.1.2 (B.toLp x.2.2) * C.toLp x.1.2)),
    ← Finset.sum_sigma (Finset.antidiagonal n) (fun pt ↦ Finset.antidiagonal pt.2)
      (fun y : Σ pt : ℕ × ℕ, ℕ × ℕ ↦ shiftEndo hφ y.1.2 (A.toLp y.1.1) *
        (shiftEndo hφ y.2.2 (B.toLp y.2.1) * C.toLp y.2.2))]
  refine Finset.sum_bij' (fun x _ ↦ ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun y _ ↦ ⟨(y.1.1 + y.2.1, y.2.2), (y.1.1, y.2.1)⟩)
    (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢; exact ⟨by omega, trivial⟩
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy ⊢; exact ⟨by omega, trivial⟩
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx; ext <;> simp [hx.2]
  · simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy; ext <;> simp [hy.2]
/-- Non-unital normed ring structure on `SemicrossedL1 X φ hφ`. -/
instance instNonUnitalNormedRing : NonUnitalNormedRing (SemicrossedL1 X φ hφ) where
  __ := instNormedAddCommGroup
  left_distrib A B C := SemicrossedL1.ext (lp.ext (funext fun n ↦ by
    change (A * (B + C)).toLp n = (A * B + A * C).toLp n
    simp [toLp_mul_apply, mul_add, Finset.sum_add_distrib]))
  right_distrib A B C := SemicrossedL1.ext (lp.ext (funext fun n ↦ by
    change ((A + B) * C).toLp n = (A * C + B * C).toLp n
    simp [toLp_mul_apply, add_mul, Finset.sum_add_distrib]))
  zero_mul A := SemicrossedL1.ext (lp.ext (funext fun n ↦ by
    change (0 * A).toLp n = (0 : SemicrossedL1 X φ hφ).toLp n; simp [toLp_mul_apply]))
  mul_zero A := SemicrossedL1.ext (lp.ext (funext fun n ↦ by
    change (A * 0).toLp n = (0 : SemicrossedL1 X φ hφ).toLp n; simp [toLp_mul_apply]))
  mul_assoc := by exact mul_assoc_aux
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := by exact norm_mul_le_aux
/-- Left scalar compatibility for multiplication in `SemicrossedL1 X φ hφ`. -/
instance instIsScalarTower :
    IsScalarTower ℂ (SemicrossedL1 X φ hφ) (SemicrossedL1 X φ hφ) where
  smul_assoc c A B := SemicrossedL1.ext (lp.ext (funext fun n ↦ by
    change ((c • A) * B).toLp n = (c • (A * B)).toLp n
    simp [toLp_mul_apply, Finset.smul_sum, smul_mul_assoc]))
/-- Right scalar compatibility for multiplication in `SemicrossedL1 X φ hφ`. -/
instance instSMulCommClass :
    SMulCommClass ℂ (SemicrossedL1 X φ hφ) (SemicrossedL1 X φ hφ) where
  smul_comm c A B := SemicrossedL1.ext (lp.ext (funext fun n ↦ by
    dsimp only [smul_eq_mul]; change (c • (A * B)).toLp n = (A * (c • B)).toLp n
    simp [toLp_mul_apply, Finset.smul_sum, mul_smul_comm]))
/-- The monomial `Uⁿ f` inside the twisted `ℓ¹` algebra `SemicrossedL1 X φ hφ`. -/
def monomialL1 (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) : SemicrossedL1 X φ hφ :=
  ⟨lp.single 1 n f⟩
/-- Definitional unfolding of `monomialL1`. -/
lemma monomialL1_def (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) :
    monomialL1 hφ n f = ⟨lp.single 1 n f⟩ := rfl
@[simp, grind =] theorem toLp_monomialL1 (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) :
    (monomialL1 hφ n f).toLp = lp.single 1 n f := rfl
@[simp] theorem monomialL1_zero_right (hφ : IsProperMap φ) (n : ℕ) :
    monomialL1 hφ n (0 : C₀(X, ℂ)) = 0 := by ext m; simp
theorem monomialL1_add (hφ : IsProperMap φ) (n : ℕ) (f g : C₀(X, ℂ)) :
    monomialL1 hφ n (f + g) = monomialL1 hφ n f + monomialL1 hφ n g := by ext m; simp
theorem monomialL1_smul (hφ : IsProperMap φ) (n : ℕ) (c : ℂ) (f : C₀(X, ℂ)) :
    monomialL1 hφ n (c • f) = c • monomialL1 hφ n f := by ext m; simp
/-- The `ℓ¹` norm of a monomial `monomialL1 hφ n f` equals `‖f‖`. -/
@[simp, grind =] theorem norm_monomialL1 (hφ : IsProperMap φ) (n : ℕ) (f : C₀(X, ℂ)) :
    ‖monomialL1 hφ n f‖ = ‖f‖ := by
  rw [← norm_toLp, toLp_monomialL1]
  exact lp.norm_single (E := fun _ : ℕ ↦ C₀(X, ℂ)) zero_lt_one n f
/-- Twisted multiplication law `(Uⁿ f)(Uᵐ g) = U^{n + m}(αₘ(f) g)` in `SemicrossedL1`. -/
theorem monomialL1_mul_monomialL1 (hφ : IsProperMap φ) (n m : ℕ) (f g : C₀(X, ℂ)) :
    monomialL1 hφ n f * monomialL1 hφ m g = monomialL1 hφ (n + m) (shiftEndo hφ m f * g) := by
  refine SemicrossedL1.ext (lp.ext (funext fun k ↦ ?_))
  change ∑ pq ∈ Finset.antidiagonal k,
      shiftEndo hφ pq.2 ((monomialL1 hφ n f).toLp pq.1) * (monomialL1 hφ m g).toLp pq.2 =
    (monomialL1 hφ (n + m) (shiftEndo hφ m f * g)).toLp k
  have hsingle (j : ℕ) (h : C₀(X, ℂ)) (i : ℕ) :
      (monomialL1 hφ j h).toLp i = if i = j then h else 0 := by
    rw [toLp_monomialL1, lp.single_apply, Pi.single_apply]
  simp_rw [hsingle]; by_cases hk : k = n + m
  · subst hk; rw [Finset.sum_eq_single (n, m)]
    · simp
    · intro pq hpq hne; rw [Finset.mem_antidiagonal] at hpq
      by_cases hp : pq.1 = n
      · simp [show pq.2 ≠ m from fun h ↦ hne (Prod.ext hp h)]
      · simp [hp]
    · intro hmem; exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))
  · simp only [hk, ↓reduceIte]; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    by_cases hp : pq.1 = n
    · simp [show pq.2 ≠ m from fun h ↦ hk (by omega)]
    · simp [hp]
/-- Finite partial sums `∑ n ≤ M, Uⁿ fₙ` converge in `ℓ¹`-norm to `A`. -/
theorem tendsto_sum_monomialL1 (A : SemicrossedL1 X φ hφ) :
    Tendsto (fun M ↦ ∑ n ∈ Finset.range (M + 1), monomialL1 hφ n (A.toLp n)) atTop (𝓝 A) := by
  have hmap := ((toLpLinearIsometryEquiv (X := X) (φ := φ)
    (hφ := hφ)).symm.continuous.continuousAt.tendsto.comp
    ((lp.hasSum_single (by simp) A.toLp).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
  have hlim : (toLpLinearIsometryEquiv (X := X) (φ := φ) (hφ := hφ)).symm A.toLp = A := rfl
  rw [hlim] at hmap
  simpa only [Function.comp_def, map_sum, toLpLinearIsometryEquiv_symm_apply,
    ← monomialL1_def] using hmap
end TwistedMultiplication
end SemicrossedL1

/-! ### 3. Orbit representations and atomic realization -/

section OrbitRepresentation
variable {X : Type u} [TopologicalSpace X] {φ : X → X}
variable {H₀ : Type v} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
private lemma norm_shift_rep_apply_le (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (k : ℕ) (f : C₀(X, ℂ)) (v : H₀) :
    ‖ρ₀ (shiftEndo hφ k f) v‖ ≤ ‖f‖ * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul_of_nonneg_right
    ((NonUnitalStarAlgHom.norm_apply_le ρ₀ _).trans (norm_shiftEndo_le hφ k f)) (norm_nonneg _)
private lemma memℓp_monomialCLMFun (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (n : ℕ) (f : C₀(X, ℂ))
    (Ψ : lp (fun _ : ℕ ↦ H₀) 2) :
    Memℓp (fun m ↦ if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) (Ψ (m - n)) else 0) 2 := by
  refine memℓp_gen ?_; rw [ENNReal.toReal_ofNat]
  have hΨ : Summable fun k ↦ ‖Ψ k‖ ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using (lp.memℓp Ψ).summable (by norm_num)
  have hbound : Summable fun m ↦ (if n ≤ m then ‖f‖ * ‖Ψ (m - n)‖ else 0) ^ (2 : ℝ) :=
    (summable_nat_add_iff n).mp <| by
      simpa only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Real.mul_rpow (norm_nonneg f)
        (norm_nonneg _)] using hΨ.mul_left (‖f‖ ^ (2 : ℝ))
  refine hbound.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  split_ifs
  · exact Real.rpow_le_rpow (norm_nonneg _) (norm_shift_rep_apply_le hφ ρ₀ _ f _) (by norm_num)
  · simp
private lemma norm_monomialCLMFun_le (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (n : ℕ) (f : C₀(X, ℂ))
    (Ψ : lp (fun _ : ℕ ↦ H₀) 2) :
    ‖(⟨fun m ↦ if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) (Ψ (m - n)) else 0,
      memℓp_monomialCLMFun hφ ρ₀ n f Ψ⟩ : lp (fun _ : ℕ ↦ H₀) 2)‖ ≤ ‖f‖ * ‖Ψ‖ := by
  set g : lp (fun _ : ℕ ↦ H₀) 2 := ⟨fun m ↦ if n ≤ m then
    ρ₀ (shiftEndo hφ (m - n) f) (Ψ (m - n)) else 0, memℓp_monomialCLMFun hφ ρ₀ n f Ψ⟩
  refine lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (mul_nonneg (norm_nonneg f) (norm_nonneg Ψ)) ?_
  have hg_sum : Summable fun m ↦ ‖g m‖ ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using (lp.memℓp g).summable (by norm_num)
  have hΨ_sum : Summable fun k ↦ ‖Ψ k‖ ^ (2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using (lp.memℓp Ψ).summable (by norm_num)
  have hhead : ∑ m ∈ Finset.range n, ‖g m‖ ^ (2 : ℝ) = 0 := Finset.sum_eq_zero fun m hm ↦ by
    simp [show g m = 0 by simp [g, Nat.not_le.mpr (Finset.mem_range.mp hm)]]
  have hk_le (k : ℕ) : ‖g (k + n)‖ ^ (2 : ℝ) ≤ ‖f‖ ^ (2 : ℝ) * ‖Ψ k‖ ^ (2 : ℝ) := by
    rw [show g (k + n) = ρ₀ (shiftEndo hφ k f) (Ψ k) by simp [g],
      ← Real.mul_rpow (norm_nonneg f) (norm_nonneg (Ψ k))]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_shift_rep_apply_le hφ ρ₀ k f (Ψ k)) (by norm_num)
  have hΨ_norm := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) Ψ
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at hΨ_norm
  rw [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
  calc ∑' m, ‖g m‖ ^ (2 : ℝ) = ∑' k, ‖g (k + n)‖ ^ (2 : ℝ) := by
        rw [← hg_sum.sum_add_tsum_nat_add n, hhead, zero_add]
    _ ≤ ∑' k, ‖f‖ ^ (2 : ℝ) * ‖Ψ k‖ ^ (2 : ℝ) :=
        ((summable_nat_add_iff n).2 hg_sum).tsum_le_tsum hk_le (hΨ_sum.mul_left _)
    _ = ‖f‖ ^ 2 * ‖Ψ‖ ^ 2 := by rw [tsum_mul_left, ← hΨ_norm, Real.rpow_two]
/-- The shifted multiplication operator `π(Uⁿ f)` on `lp (fun _ : ℕ ↦ H₀) 2`. -/
def monomialCLM (hφ : IsProperMap φ) (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (n : ℕ) (f : C₀(X, ℂ)) : lp (fun _ : ℕ ↦ H₀) 2 →L[ℂ] lp (fun _ : ℕ ↦ H₀) 2 :=
  LinearMap.mkContinuous
    { toFun Ψ := ⟨fun m ↦ if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) (Ψ (m - n)) else 0,
        by exact memℓp_monomialCLMFun hφ ρ₀ n f Ψ⟩
      map_add' Ψ₁ Ψ₂ := lp.ext (funext fun m ↦ by
        change (if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) ((Ψ₁ + Ψ₂) (m - n)) else 0) =
          (if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) (Ψ₁ (m - n)) else 0) +
          (if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) (Ψ₂ (m - n)) else 0)
        by_cases hm : n ≤ m <;> simp [hm])
      map_smul' c Ψ := lp.ext (funext fun m ↦ by
        change (if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) ((c • Ψ) (m - n)) else 0) =
          c • (if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) (Ψ (m - n)) else 0)
        by_cases hm : n ≤ m <;> simp [hm]) }
    ‖f‖ (by exact norm_monomialCLMFun_le hφ ρ₀ n f)
@[simp, grind =] theorem monomialCLM_apply_coord (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (n : ℕ) (f : C₀(X, ℂ))
    (Ψ : lp (fun _ : ℕ ↦ H₀) 2) (m : ℕ) :
    monomialCLM hφ ρ₀ n f Ψ m =
      if n ≤ m then ρ₀ (shiftEndo hφ (m - n) f) (Ψ (m - n)) else 0 := rfl
@[simp, grind =] theorem monomialCLM_apply_single (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (n k : ℕ) (f : C₀(X, ℂ)) (ξ : H₀) :
    monomialCLM hφ ρ₀ n f (lp.single 2 k ξ) = lp.single 2 (k + n) (ρ₀ (shiftEndo hφ k f) ξ) := by
  ext m; rw [monomialCLM_apply_coord, lp.single_apply, lp.single_apply]
  by_cases hm : m = k + n
  · subst hm; simp
  · simp only [Pi.single_eq_of_ne hm]; split_ifs
    · simp [Pi.single_eq_of_ne (show m - n ≠ k by omega)]
    · rfl
/-- Operator norm bound `‖monomialCLM hφ ρ₀ n f‖ ≤ ‖f‖`. -/
theorem norm_monomialCLM_le (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (n : ℕ) (f : C₀(X, ℂ)) :
    ‖monomialCLM hφ ρ₀ n f‖ ≤ ‖f‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
private lemma monomialCLM_mul (hφ : IsProperMap φ) (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (n m : ℕ) (f g : C₀(X, ℂ)) :
    monomialCLM hφ ρ₀ n f * monomialCLM hφ ρ₀ m g =
      monomialCLM hφ ρ₀ (n + m) (shiftEndo hφ m f * g) := by
  refine lp.ext_continuousLinearMap (p := (2 : ℝ≥0∞)) (by norm_num) fun k ↦ ?_
  ext ξ r; simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    mul_apply_eq_comp, monomialCLM_apply_single]
  have hshift : shiftEndo hφ (k + m) f = shiftEndo hφ k (shiftEndo hφ m f) := by
    rw [Nat.add_comm k m, shiftEndo_add]
  rw [show k + m + n = k + (n + m) by omega, hshift]; simp
private lemma summable_norm_monomialCLM (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (A : SemicrossedL1 X φ hφ) :
    Summable fun n ↦ ‖monomialCLM hφ ρ₀ n (A.toLp n)‖ :=
  ((lp.hasSum_norm_one A.toLp).summable).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_monomialCLM_le hφ ρ₀ n (A.toLp n))
/-- Contractive representation of `SemicrossedL1 X φ hφ` on `lp (fun _ : ℕ ↦ H₀) 2` induced by a
non-unital `⋆`-representation `ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)`. -/
def orbitRep (hφ : IsProperMap φ) (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) :
    SemicrossedL1 X φ hφ →ₙₐ[ℂ] (lp (fun _ : ℕ ↦ H₀) 2 →L[ℂ] lp (fun _ : ℕ ↦ H₀) 2) where
  toFun A := ∑' n, monomialCLM hφ ρ₀ n (A.toLp n)
  map_zero' := by simp [show ∀ n, monomialCLM hφ ρ₀ n 0 = 0 from fun n ↦ by ext Ψ m; simp]
  map_add' A B := by
    have hadd : ∀ n, monomialCLM hφ ρ₀ n ((A + B).toLp n) =
        monomialCLM hφ ρ₀ n (A.toLp n) + monomialCLM hφ ρ₀ n (B.toLp n) := fun n ↦ by
      ext Ψ m; by_cases hm : n ≤ m <;> simp [hm]
    simp_rw [hadd]
    exact (summable_norm_monomialCLM hφ ρ₀ A).of_norm.tsum_add
      (summable_norm_monomialCLM hφ ρ₀ B).of_norm
  map_smul' c A := by
    have hsmul : ∀ n, monomialCLM hφ ρ₀ n ((c • A).toLp n) =
        c • monomialCLM hφ ρ₀ n (A.toLp n) := fun n ↦ by
      ext Ψ m; by_cases hm : n ≤ m <;> simp [hm]
    simp_rw [hsmul]
    exact (summable_norm_monomialCLM hφ ρ₀ A).of_norm.tsum_const_smul c
  map_mul' A B := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_monomialCLM hφ ρ₀ A) (summable_norm_monomialCLM hφ ρ₀ B)]
    refine tsum_congr fun n ↦ ?_; simp only [SemicrossedL1.toLp_mul_apply]
    have hterm : ∀ pq ∈ Finset.antidiagonal n,
        monomialCLM hφ ρ₀ pq.1 (A.toLp pq.1) * monomialCLM hφ ρ₀ pq.2 (B.toLp pq.2) =
          monomialCLM hφ ρ₀ n (shiftEndo hφ pq.2 (A.toLp pq.1) * B.toLp pq.2) := fun pq hpq ↦ by
      rw [Finset.mem_antidiagonal] at hpq; rw [monomialCLM_mul, hpq]
    rw [Finset.sum_congr rfl hterm]; clear hterm
    induction Finset.antidiagonal n using Finset.induction with
    | empty => ext Ψ m; simp
    | insert pq s hpq ih =>
      rw [Finset.sum_insert hpq, Finset.sum_insert hpq, ← ih]
      ext Ψ m; by_cases hm : n ≤ m <;> simp [hm]
/-- Definitional unfolding of `orbitRep`. -/
lemma orbitRep_def (hφ : IsProperMap φ) (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (A : SemicrossedL1 X φ hφ) : orbitRep hφ ρ₀ A = ∑' n, monomialCLM hφ ρ₀ n (A.toLp n) := rfl
@[simp, grind =] theorem orbitRep_monomialL1 (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (n : ℕ) (f : C₀(X, ℂ)) :
    orbitRep hφ ρ₀ (SemicrossedL1.monomialL1 hφ n f) = monomialCLM hφ ρ₀ n f := by
  rw [orbitRep_def, tsum_eq_single n]; · simp
  · intro m hm
    have h0 : (SemicrossedL1.monomialL1 hφ n f).toLp m = 0 := by
      simp [SemicrossedL1.toLp_monomialL1, Pi.single_eq_of_ne hm]
    rw [h0]; ext Ψ k; simp
@[grind =] theorem orbitRep_monomialL1_single (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (n k : ℕ) (f : C₀(X, ℂ)) (ξ : H₀) :
    orbitRep hφ ρ₀ (SemicrossedL1.monomialL1 hφ n f) (lp.single 2 k ξ) =
      lp.single 2 (k + n) (ρ₀ (shiftEndo hφ k f) ξ) := by
  rw [orbitRep_monomialL1, monomialCLM_apply_single]
/-- Contractivity `‖orbitRep hφ ρ₀ A‖ ≤ ‖A‖`. -/
theorem norm_orbitRep_le (hφ : IsProperMap φ) (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀))
    (A : SemicrossedL1 X φ hφ) : ‖orbitRep hφ ρ₀ A‖ ≤ ‖A‖ := by
  rw [orbitRep_def]
  calc ‖∑' n, monomialCLM hφ ρ₀ n (A.toLp n)‖
      ≤ ∑' n, ‖monomialCLM hφ ρ₀ n (A.toLp n)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_monomialCLM hφ ρ₀ A)
    _ ≤ ∑' n, ‖A.toLp n‖ := (summable_norm_monomialCLM hφ ρ₀ A).tsum_le_tsum
        (fun n ↦ norm_monomialCLM_le hφ ρ₀ n (A.toLp n)) (lp.hasSum_norm_one A.toLp).summable
    _ = ‖A‖ := (lp.hasSum_norm_one A.toLp).tsum_eq
/-- Continuity of the orbit representation `orbitRep hφ ρ₀`. -/
theorem continuous_orbitRep (hφ : IsProperMap φ) (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) :
    Continuous (orbitRep hφ ρ₀) :=
  AddMonoidHomClass.continuous_of_bound (orbitRep hφ ρ₀) 1 fun A ↦ by
    simpa only [one_mul] using norm_orbitRep_le hφ ρ₀ A
/-- Block matrix entry formula for `orbitRep hφ ρ₀ A` on basis tensors `lp.single 2 k ξ`. -/
theorem orbitRep_apply_single (hφ : IsProperMap φ)
    (ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)) (A : SemicrossedL1 X φ hφ) (j k : ℕ) (ξ : H₀) :
    (orbitRep hφ ρ₀ A (lp.single 2 k ξ)) j =
      if k ≤ j then ρ₀ (shiftEndo hφ k (A.toLp (j - k))) ξ else 0 := by
  let eval : (lp (fun _ : ℕ ↦ H₀) 2 →L[ℂ] lp (fun _ : ℕ ↦ H₀) 2) →L[ℂ] H₀ :=
    (lp.evalCLM ℂ (fun _ : ℕ ↦ H₀) 2 j).comp
      (ContinuousLinearMap.apply ℂ (lp (fun _ : ℕ ↦ H₀) 2) (lp.single 2 k ξ))
  have heval_sum := (summable_norm_monomialCLM hφ ρ₀ A).of_norm.hasSum.map eval eval.continuous
  change eval (orbitRep hφ ρ₀ A) = _; rw [orbitRep_def, ← heval_sum.tsum_eq]
  have hterm (n : ℕ) : (eval ∘ fun m ↦ monomialCLM hφ ρ₀ m (A.toLp m)) n =
      if k + n = j then ρ₀ (shiftEndo hφ k (A.toLp n)) ξ else 0 := by
    simp only [Function.comp_apply, eval, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, lp.evalCLM_apply, monomialCLM_apply_single,
      lp.single_apply, Pi.single_apply]
    split_ifs <;> first | rfl | omega
  simp_rw [hterm]; split_ifs with hkj
  · rw [tsum_eq_single (j - k)]
    · split_ifs <;> first | rfl | omega
    · intro n hn; split_ifs <;> first | rfl | omega
  · simp_rw [show ∀ n, (if k + n = j then ρ₀ (shiftEndo hφ k (A.toLp n)) ξ else 0) = 0 from
      fun n ↦ ite_eq_right fun h ↦ absurd h (by omega)]
    exact tsum_zero
/-- Faithfulness of `orbitRep hφ ρ₀` whenever `ρ₀` is injective. -/
theorem orbitRep_injective (hφ : IsProperMap φ)
    {ρ₀ : C₀(X, ℂ) →⋆ₙₐ[ℂ] (H₀ →L[ℂ] H₀)} (hρ₀ : Function.Injective ρ₀) :
    Function.Injective (orbitRep hφ ρ₀) := by
  rw [injective_iff_map_eq_zero]; intro A hA; refine SemicrossedL1.ext (lp.ext (funext fun n ↦ ?_))
  have hρ_eq : ρ₀ (A.toLp n) = 0 := by
    ext ξ; have h0 := congrArg (fun T : lp (fun _ : ℕ ↦ H₀) 2 →L[ℂ] lp (fun _ : ℕ ↦ H₀) 2 ↦
      (T (lp.single 2 0 ξ)) n) hA
    rw [orbitRep_apply_single] at h0
    simpa only [Nat.zero_le, ↓reduceIte, shiftEndo_zero, Nat.sub_zero,
      zero_apply, lp.coeFn_zero, Pi.zero_apply] using h0
  exact hρ₀ (hρ_eq.trans (map_zero ρ₀).symm)
end OrbitRepresentation

section AtomicRep
/-- Canonical atomic Hilbert space `ℓ²(X, ℂ)`. -/
abbrev BaseHilbert (X : Type u) : Type u := lp (fun _ : X ↦ ℂ) 2

private lemma memℓp_atomicMul {X : Type u} [TopologicalSpace X] (f : C₀(X, ℂ))
    (ξ : BaseHilbert X) : Memℓp (fun x ↦ f x * ξ x) 2 := by
  refine ((lp.memℓp ξ).norm.const_mul ‖f‖ |>.mono fun x ↦ ?_).of_norm
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
  exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)

private lemma norm_atomicMul_le {X : Type u} [TopologicalSpace X] (f : C₀(X, ℂ))
    (ξ : BaseHilbert X) :
    ‖(⟨fun x ↦ f x * ξ x, memℓp_atomicMul f ξ⟩ : BaseHilbert X)‖ ≤ ‖f‖ * ‖ξ‖ := by
  rw [← lp.norm_toNorm, ← abs_of_nonneg (norm_nonneg f), ← Real.norm_eq_abs,
    ← lp.norm_toNorm (x := ξ), ← norm_smul]
  refine lp.norm_mono (p := 2) (by simp) fun x ↦ ?_
  change ‖‖f x * ξ x‖‖ ≤ ‖‖f‖ • ‖ξ x‖‖
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg f) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (ZeroAtInftyContinuousMap.norm_coe_le_norm f x) (norm_nonneg _)
/-- Canonical faithful atomic diagonal representation of `C₀(X, ℂ)` on `BaseHilbert X`. -/
def atomicRep (X : Type u) [TopologicalSpace X] :
    C₀(X, ℂ) →⋆ₙₐ[ℂ] (BaseHilbert X →L[ℂ] BaseHilbert X) where
  toFun f := LinearMap.mkContinuous
    { toFun ξ := ⟨fun x ↦ f x * ξ x, by exact memℓp_atomicMul f ξ⟩
      map_add' ξ₁ ξ₂ := lp.ext (funext fun x ↦ by
        change f x * (ξ₁ + ξ₂) x = f x * ξ₁ x + f x * ξ₂ x; simp [mul_add])
      map_smul' c ξ := lp.ext (funext fun x ↦ by
        change f x * (c • ξ) x = c * (f x * ξ x); simp [mul_left_comm]) }
    ‖f‖ (by exact norm_atomicMul_le f)
  map_smul' c f := ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun x ↦ by
    change (c • f) x * ξ x = c * (f x * ξ x); simp [mul_assoc])
  map_zero' := ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun x ↦ by
    change (0 : C₀(X, ℂ)) x * ξ x = 0; simp)
  map_add' f g := ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun x ↦ by
    change (f + g) x * ξ x = f x * ξ x + g x * ξ x; simp [add_mul])
  map_mul' f g := ContinuousLinearMap.ext fun ξ ↦ lp.ext (funext fun x ↦ by
    change (f * g) x * ξ x = f x * (g x * ξ x); simp [mul_assoc])
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]; intro ξ η
    simp only [lp.inner_eq_tsum, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.mkContinuous_apply, ZeroAtInftyContinuousMap.star_apply]
    refine tsum_congr fun x ↦ ?_
    simp only [RCLike.inner_apply, map_mul, starRingEnd_apply, star_star]; ring
@[simp, grind =] theorem atomicRep_apply {X : Type u} [TopologicalSpace X] (f : C₀(X, ℂ))
    (ξ : BaseHilbert X) (x : X) : (atomicRep X f ξ) x = f x * ξ x := rfl
/-- The canonical atomic representation `atomicRep X` is injective. -/
theorem atomicRep_injective (X : Type u) [TopologicalSpace X] :
    Function.Injective (atomicRep X) := by
  classical
  intro f g h; ext x
  simpa [atomicRep_apply] using
    congrArg (fun T : BaseHilbert X →L[ℂ] BaseHilbert X ↦ (T (lp.single 2 x (1 : ℂ))) x) h
/-- The canonical atomic representation `atomicRep X` is isometric. -/
@[simp, grind =] theorem norm_atomicRep {X : Type u} [TopologicalSpace X] (f : C₀(X, ℂ)) :
    ‖atomicRep X f‖ = ‖f‖ :=
  NonUnitalStarAlgHom.norm_map (atomicRep X) (atomicRep_injective X) f
end AtomicRep

end SemicrossedProduct

end Papers.arxiv_2301_04380
