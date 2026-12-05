module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara and Khadija Mabrouk,
"Bessel sequences in Hilbert C*-modules", arXiv:2312.17618 (v1),
https://arxiv.org/abs/2312.17618. Original paper copyright (c) 2023 Abdelilah Karara and
Khadija Mabrouk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.GapInverse
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Standard Hilbert `C*`-Modules and Positivity of Adjointable Operators

This module develops the foundational Hilbert `C*`-module infrastructure and operator-order API
used throughout the formalization of Karara and Mabrouk, *Bessel sequences in Hilbert `C*`-modules*
(arXiv:2312.17618v1):

1. Unital left scalar action `(1 : A) • x = x` on `CStarModule A H` and the general Paschke
   positivity inequality `⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A` for adjointable operators
   `T : AdjointableMap A H K` between two Hilbert `C*`-modules.
2. Inner-product positivity `IsPositive` on `AdjointableEnd A H`, its equivalence with spectral
   nonnegativity `0 ≤ T`, scalar order comparisons against `algebraMap ℝ _ c`, and lower-bound
   spectral gap and invertibility criteria (`IsBoundedBelowBy`).
3. The standard Hilbert `A`-module `StandardModule A ι` (`ℓ²(ι, A)`) of square-summable `A`-valued
   families `{ξ_k}_{k ∈ ι}` with `A`-valued inner product `⟪ξ, η⟫_A = ∑' k, η k * star (ξ k)`,
   completeness, coordinate inclusions `single`, standard basis vectors `stdBasis`, unconditionally
   convergent coordinate expansion `hasSum_stdBasis`, and the unilateral shift endomorphism `shift`
   on `StandardModule A ℕ`.

## Main declarations

* `Papers.arxiv_2312_17618.one_op_smul`: unital module law `(1 : A) • x = x` on any
  `CStarModule A H`.
* `Papers.arxiv_2312_17618.inner_map_self_le_general`: general Paschke inequality
  `⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A` for `T : AdjointableMap A H K`.
* `Papers.arxiv_2312_17618.IsPositive`, `Papers.arxiv_2312_17618.instPartialOrder`,
  `Papers.arxiv_2312_17618.instStarOrderedRing`, and
  `Papers.arxiv_2312_17618.isPositive_iff_nonneg`: inner-product characterization of positive
  adjointable endomorphisms (`T = T*` and `∀ x, 0 ≤ ⟪x, T x⟫_A` iff `0 ≤ T` in the spectral order),
  together with `forall_smul_inner_le_iff` and `forall_inner_le_smul_iff`.
* `Papers.arxiv_2312_17618.IsBoundedBelowBy`,
  `Papers.arxiv_2312_17618.le_abs_of_mem_spectrum_of_isBoundedBelowBy`,
  `Papers.arxiv_2312_17618.isUnit_and_norm_ringInverse_le_of_isBoundedBelowBy`, and
  `Papers.arxiv_2312_17618.smul_inner_self_le_of_le_sqrt_norm_inner`: spectral gap, invertibility
  with inverse norm bound `‖Ring.inverse T‖ ≤ ρ⁻¹`, and positive lower bound transfer from norm
  lower bounds on `√‖⟪x, S x⟫_A‖`.
* `Papers.arxiv_2312_17618.StandardModule`: the complete Hilbert `A`-module `ℓ²(ι, A)` with
  `StandardModule.single`, `StandardModule.norm_apply_le`, `StandardModule.stdBasis`,
  `StandardModule.hasSum_stdBasis`, and `StandardModule.shift`.

## Source correspondence

* Section 1, standard module `ℓ²` and unilateral shift (lines 66–67) —
  `StandardModule`, `StandardModule.instCStarModule`,
  `Papers.arxiv_2312_17618.StandardModule.instCompleteSpace`,
  `Papers.arxiv_2312_17618.StandardModule.single`,
  `Papers.arxiv_2312_17618.StandardModule.stdBasis`,
  `Papers.arxiv_2312_17618.StandardModule.hasSum_stdBasis`,
  `Papers.arxiv_2312_17618.StandardModule.shift`.
* Section 1, Definition 1.1 (lines 72–82) — Mathlib's `CStarModule A H` together with
  `Papers.arxiv_2312_17618.one_op_smul`.
* Section 1, Lemma 1.2 (lines 84–86) — `CStarModule.AdjointableMap.inner_map_self_le` and
  `Papers.arxiv_2312_17618.inner_map_self_le_general`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology CStarModule

namespace Papers.arxiv_2312_17618

/-! ### Unital Left Action and General Paschke Inequality -/

section UnitalAction
variable {A H : Type*} [Ring A] [StarRing A] [Module ℂ A] [StarModule ℂ A] [PartialOrder A]
  [Norm A] [AddCommGroup H] [Module ℂ H] [SMul A H] [Norm H] [CStarModule A H]

/-- Over a unital ring `A`, the multiplicative identity acts trivially on any `CStarModule A H`. -/
@[simp, grind =]
theorem one_op_smul (x : H) : (1 : A) • x = x :=
  ext_inner_left A fun _ ↦ by simp

end UnitalAction

section AlgebraMapReal
variable {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

/-- Action of `algebraMap ℝ (AdjointableEnd A H) c` on vectors is real scalar multiplication. -/
@[simp, grind =]
lemma algebraMap_real_apply (c : ℝ) (x : H) :
    algebraMap ℝ (AdjointableEnd A H) c x = c • x := by
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, AdjointableMap.smul_apply',
    AdjointableMap.one_apply, Complex.coe_smul]

end AlgebraMapReal

section PaschkeGeneral
variable {A H K : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul A K] [CStarModule A K]

/-- Paschke's `A`-valued Cauchy–Schwarz inequality `⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A` for any
bundled adjointable operator `T : AdjointableMap A H K` from a complete Hilbert `C*`-module `H`. -/
theorem inner_map_self_le_general [CompleteSpace H]
    (T : AdjointableMap A H K) (x : H) : ⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A := by
  let _ : PartialOrder (AdjointableEnd A H) := CStarAlgebra.spectralOrder (AdjointableEnd A H)
  have _ : StarOrderedRing (AdjointableEnd A H) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A H)
  let P : AdjointableEnd A H := T.symm.comp T
  have hP : IsSelfAdjoint P := AdjointableMap.ext fun _ ↦ rfl
  have hP_norm : ‖P‖ ≤ ‖T‖ ^ 2 :=
    (T.symm.norm_comp_le T).trans (by rw [T.norm_symm, sq])
  have hspec : spectrum ℝ P ⊆ Set.Icc (-(‖T‖ ^ 2)) (‖T‖ ^ 2) :=
    (hP.norm_le_iff_spectrum_subset_Icc (sq_nonneg ‖T‖)).mp hP_norm
  have hle : P ≤ algebraMap ℝ (AdjointableEnd A H) (‖T‖ ^ 2) :=
    (le_algebraMap_iff_spectrum_le hP).mpr fun r hr ↦ (hspec hr).2
  have hnonneg : (0 : AdjointableEnd A H) ≤
      algebraMap ℝ (AdjointableEnd A H) (‖T‖ ^ 2) - P := sub_nonneg.mpr hle
  let S : AdjointableEnd A H := CFC.sqrt (algebraMap ℝ (AdjointableEnd A H) (‖T‖ ^ 2) - P)
  have hS : star S * S = algebraMap ℝ (AdjointableEnd A H) (‖T‖ ^ 2) - P := by
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq, CFC.sqrt_mul_sqrt_self _ hnonneg]
  have hdiff : ‖T‖ ^ 2 • ⟪x, x⟫_A - ⟪T x, T x⟫_A = ⟪S x, S x⟫_A := by
    calc ‖T‖ ^ 2 • ⟪x, x⟫_A - ⟪T x, T x⟫_A
        = ⟪x, (algebraMap ℝ (AdjointableEnd A H) (‖T‖ ^ 2) - P) x⟫_A := by
          rw [AdjointableMap.sub_apply', algebraMap_real_apply, CStarModule.inner_sub_right,
            inner_smul_right_real]
          simp [P, ← T.inner_map_left]
      _ = ⟪S x, S x⟫_A := by
          rw [← hS, AdjointableMap.mul_apply, AdjointableMap.star_apply, ← S.inner_map_left]
  exact sub_nonneg.mp (hdiff.symm ▸ inner_self_nonneg)

end PaschkeGeneral

/-! ### Boundedness from Below -/

/-- A map `T : E → F` between normed carriers is bounded from below by `ρ : ℝ` if `0 ≤ ρ` and
`ρ * ‖x‖ ≤ ‖T x‖` for every `x : E`. -/
def IsBoundedBelowBy {E F : Type*} [Norm E] [Norm F] (T : E → F) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ x : E, ρ * ‖x‖ ≤ ‖T x‖

lemma isBoundedBelowBy_def {E F : Type*} [Norm E] [Norm F] (T : E → F) (ρ : ℝ) :
    IsBoundedBelowBy T ρ = (0 ≤ ρ ∧ ∀ x : E, ρ * ‖x‖ ≤ ‖T x‖) := rfl

@[simp, grind =]
lemma isBoundedBelowBy_iff {E F : Type*} [Norm E] [Norm F] {T : E → F} {ρ : ℝ} :
    IsBoundedBelowBy T ρ ↔ 0 ≤ ρ ∧ ∀ x : E, ρ * ‖x‖ ≤ ‖T x‖ := Iff.rfl

/-! ### Positivity, Order Bounds, and Lower-Bound Spectral Gap in `AdjointableEnd A H` -/

section IsPositiveDef
variable {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

/-- An adjointable endomorphism `T : AdjointableEnd A H` is positive in the inner-product sense if
it is self-adjoint (`star T = T`) and `0 ≤ ⟪x, T x⟫_A` for every `x : H`. -/
def IsPositive (T : AdjointableEnd A H) : Prop :=
  IsSelfAdjoint T ∧ ∀ x : H, 0 ≤ ⟪x, T x⟫_A

lemma isPositive_def (T : AdjointableEnd A H) :
    IsPositive T = (IsSelfAdjoint T ∧ ∀ x : H, 0 ≤ ⟪x, T x⟫_A) := rfl

@[simp, grind =]
lemma isPositive_iff {T : AdjointableEnd A H} :
    IsPositive T ↔ IsSelfAdjoint T ∧ ∀ x : H, 0 ≤ ⟪x, T x⟫_A := Iff.rfl

/-- Every inner-product positive adjointable endomorphism is self-adjoint. -/
lemma IsPositive.isSelfAdjoint {T : AdjointableEnd A H} (hT : IsPositive T) : IsSelfAdjoint T :=
  hT.1

/-- Every inner-product positive adjointable endomorphism satisfies `0 ≤ ⟪x, T x⟫_A`. -/
lemma IsPositive.inner_nonneg {T : AdjointableEnd A H} (hT : IsPositive T) (x : H) :
    0 ≤ ⟪x, T x⟫_A :=
  hT.2 x

/-- Real scalars embedded via `algebraMap ℝ (AdjointableEnd A H)` are self-adjoint. -/
lemma isSelfAdjoint_algebraMap_real (c : ℝ) :
    IsSelfAdjoint (algebraMap ℝ (AdjointableEnd A H) c) := by
  rw [IsSelfAdjoint, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul, star_smul, star_one,
    Complex.star_def, Complex.conj_ofReal]

end IsPositiveDef

section SpectralPositivity
variable {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]

/-- Canonical spectral partial order on the unital `C*`-algebra `AdjointableEnd A H`. -/
noncomputable instance instPartialOrder : PartialOrder (AdjointableEnd A H) :=
  CStarAlgebra.spectralOrder (AdjointableEnd A H)

/-- Canonical `⋆`-ordered ring structure on `AdjointableEnd A H` associated with its spectral
partial order. -/
instance instStarOrderedRing : StarOrderedRing (AdjointableEnd A H) :=
  CStarAlgebra.spectralOrderedRing (AdjointableEnd A H)

/-- Characterization of positive adjointable operators on a complete Hilbert `C*`-module:
`T : AdjointableEnd A H` satisfies `IsSelfAdjoint T` and `∀ x, 0 ≤ ⟪x, T x⟫_A` if and only if
`0 ≤ T` in the `C*`-algebra `AdjointableEnd A H`. -/
theorem isPositive_iff_nonneg {T : AdjointableEnd A H} : IsPositive T ↔ 0 ≤ T := by
  refine ⟨?_, fun hT ↦ ⟨.of_nonneg hT, fun x ↦ ?_⟩⟩
  · rintro ⟨hsa, hpos⟩
    let N : AdjointableEnd A H := T⁻
    have hN0 : 0 ≤ N := CFC.negPart_nonneg T
    have hN_sa : IsSelfAdjoint N := .of_nonneg hN0
    let Q : AdjointableEnd A H := N * N * N
    have hQ0 : 0 ≤ Q := conjugate_nonneg_of_nonneg hN0 hN0
    let S : AdjointableEnd A H := CFC.sqrt Q
    have hS_sq : star S * S = Q := by
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg Q)).star_eq, CFC.sqrt_mul_sqrt_self Q hQ0]
    have hNTN : N * T * N = -Q := by
      calc N * T * N
          = N * (T⁺ - N) * N := by rw [CFC.posPart_sub_negPart T hsa]
        _ = (N * T⁺ - N * N) * N := by rw [mul_sub]
        _ = (0 - N * N) * N := by rw [CFC.negPart_mul_posPart]
        _ = -Q := by simp [Q]
    have hS_zero : S = 0 := by
      ext x
      have hle0 : ⟪S x, S x⟫_A ≤ 0 := by
        have h1 : 0 ≤ ⟪N x, T (N x)⟫_A := hpos (N x)
        have h2 : ⟪N x, T (N x)⟫_A = -⟪S x, S x⟫_A := by
          calc ⟪N x, T (N x)⟫_A
              = ⟪x, N.adjoint (T (N x))⟫_A := N.inner_map_left x (T (N x))
            _ = ⟪x, (N * T * N) x⟫_A := by
                have hNadj : N.adjoint (T (N x)) = N (T (N x)) := by
                  rw [← AdjointableMap.star_apply, hN_sa.star_eq]
                rw [hNadj, AdjointableMap.mul_apply, AdjointableMap.mul_apply]
            _ = ⟪x, (-Q) x⟫_A := by rw [hNTN]
            _ = -⟪x, (star S * S) x⟫_A := by
              rw [hS_sq, AdjointableMap.neg_apply, CStarModule.inner_neg_right]
            _ = -⟪S x, S x⟫_A := by
                rw [AdjointableMap.mul_apply, AdjointableMap.star_apply, ← S.inner_map_left]
        exact neg_nonneg.mp (h2 ▸ h1)
      exact inner_self.mp (le_antisymm hle0 inner_self_nonneg)
    have hQ_zero : Q = 0 := by rw [← hS_sq, hS_zero, mul_zero]
    have hN4_zero : (N * N) * (N * N) = 0 := by
      calc (N * N) * (N * N) = Q * N := by simp [Q, mul_assoc]
        _ = 0 := by rw [hQ_zero, zero_mul]
    have hNN_sa : IsSelfAdjoint (N * N) := by
      rw [IsSelfAdjoint, star_mul, hN_sa.star_eq]
    have h0 : ‖(N * N) * (N * N)‖ = 0 := by rw [hN4_zero, norm_zero]
    have h1 : ‖(N * N) * (N * N)‖ = ‖N * N‖ * ‖N * N‖ := by
      nth_rw 1 [← hNN_sa.star_eq]
      exact CStarRing.norm_star_mul_self
    have h2 : ‖N * N‖ = ‖N‖ * ‖N‖ := by
      nth_rw 1 [← hN_sa.star_eq]
      exact CStarRing.norm_star_mul_self
    have hNN_norm : ‖N * N‖ = 0 := mul_self_eq_zero.mp (h1.symm.trans h0)
    have hN_zero : N = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp (h2.symm.trans hNN_norm))
    have hT_eq : T = T⁺ := by
      nth_rw 1 [← CFC.posPart_sub_negPart T hsa]
      change T⁺ - N = T⁺
      rw [hN_zero, sub_zero]
    rw [hT_eq]
    exact CFC.posPart_nonneg T
  · let S : AdjointableEnd A H := CFC.sqrt T
    have hS : star S * S = T := by
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq, CFC.sqrt_mul_sqrt_self T hT]
    have heq : ⟪x, T x⟫_A = ⟪S x, S x⟫_A := by
      rw [← hS, AdjointableMap.mul_apply, AdjointableMap.star_apply, ← S.inner_map_left]
    rw [heq]
    exact inner_self_nonneg

/-- For a self-adjoint operator `T : AdjointableEnd A H` and `c : ℝ`, the `A`-valued lower bound
`∀ x, c • ⟪x, x⟫_A ≤ ⟪x, T x⟫_A` is equivalent to `algebraMap ℝ (AdjointableEnd A H) c ≤ T`. -/
theorem forall_smul_inner_le_iff {T : AdjointableEnd A H} (hT : IsSelfAdjoint T) (c : ℝ) :
    (∀ x : H, c • ⟪x, x⟫_A ≤ ⟪x, T x⟫_A) ↔ algebraMap ℝ (AdjointableEnd A H) c ≤ T := by
  have hsc : IsSelfAdjoint (T - algebraMap ℝ (AdjointableEnd A H) c) :=
    hT.sub (isSelfAdjoint_algebraMap_real c)
  rw [← sub_nonneg, ← isPositive_iff_nonneg, isPositive_iff, and_iff_right hsc]
  refine forall_congr' fun x ↦ ?_
  rw [AdjointableMap.sub_apply', algebraMap_real_apply, CStarModule.inner_sub_right,
    inner_smul_right_real, sub_nonneg]

/-- For a self-adjoint operator `T : AdjointableEnd A H` and `c : ℝ`, the `A`-valued upper bound
`∀ x, ⟪x, T x⟫_A ≤ c • ⟪x, x⟫_A` is equivalent to `T ≤ algebraMap ℝ (AdjointableEnd A H) c`. -/
theorem forall_inner_le_smul_iff {T : AdjointableEnd A H} (hT : IsSelfAdjoint T) (c : ℝ) :
    (∀ x : H, ⟪x, T x⟫_A ≤ c • ⟪x, x⟫_A) ↔ T ≤ algebraMap ℝ (AdjointableEnd A H) c := by
  have hsc : IsSelfAdjoint (algebraMap ℝ (AdjointableEnd A H) c - T) :=
    (isSelfAdjoint_algebraMap_real c).sub hT
  rw [← sub_nonneg, ← isPositive_iff_nonneg, isPositive_iff, and_iff_right hsc]
  refine forall_congr' fun x ↦ ?_
  rw [AdjointableMap.sub_apply', algebraMap_real_apply, CStarModule.inner_sub_right,
    inner_smul_right_real, sub_nonneg]

/-- Spectral bound from lower boundedness: if `T : AdjointableEnd A H` is self-adjoint and bounded
from below by `ρ`, then every `μ ∈ spectrum ℝ T` satisfies `ρ ≤ |μ|`. -/
theorem le_abs_of_mem_spectrum_of_isBoundedBelowBy {T : AdjointableEnd A H} {ρ : ℝ}
    (hT : IsSelfAdjoint T) (hlow : IsBoundedBelowBy T ρ)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ T) : ρ ≤ |μ| := by
  by_contra! hlt
  let δ : ℝ := (ρ - |μ|) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let g : ℝ → ℝ := fun t ↦ max 0 (1 - |t - μ| / δ)
  have hg_cont : Continuous g := by
    dsimp [g]; fun_prop
  have hg_mu : g μ = 1 := by simp [g]
  have hnorm_ge : 1 ≤ ‖cfc g T‖ := by
    have h1 : ‖g μ‖ ≤ ‖cfc g T‖ := norm_apply_le_norm_cfc g T hμ hg_cont.continuousOn hT
    simpa [hg_mu] using h1
  have hex : ∃ y : H, (1 / 2 : ℝ) * ‖y‖ < ‖cfc g T y‖ := by
    by_contra! hall
    have hle : ‖cfc g T‖ ≤ 1 / 2 := AdjointableMap.opNorm_le_bound (cfc g T) (by norm_num) hall
    linarith
  obtain ⟨y, hy⟩ := hex
  let z : H := cfc g T y
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hy
  have hmul_cfc : (T - algebraMap ℝ (AdjointableEnd A H) μ) * cfc g T =
      cfc (fun t : ℝ ↦ (t - μ) * g t) T := by
    have hsub_cont : Continuous (fun t : ℝ ↦ t - μ) := by fun_prop
    calc (T - algebraMap ℝ (AdjointableEnd A H) μ) * cfc g T
        = cfc (fun t : ℝ ↦ t - μ) T * cfc g T := by
            rw [cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ μ) T continuousOn_id continuousOn_const,
              cfc_id' ℝ T hT, cfc_const μ T hT]
      _ = cfc (fun t : ℝ ↦ (t - μ) * g t) T :=
            (cfc_mul (fun t : ℝ ↦ t - μ) g T hsub_cont.continuousOn hg_cont.continuousOn).symm
  have hprod_le : ‖cfc (fun t : ℝ ↦ (t - μ) * g t) T‖ ≤ δ := by
    refine norm_cfc_le hδ.le fun t _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    by_cases ht : δ ≤ |t - μ|
    · have hdiv : 1 ≤ |t - μ| / δ := (one_le_div hδ).mpr ht
      have hg0 : g t = 0 := max_eq_left (by linarith)
      rw [hg0, abs_zero, mul_zero]
      exact hδ.le
    · push Not at ht
      have hg_nonneg : 0 ≤ g t := le_max_left _ _
      have hg_le_one : g t ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
      rw [abs_of_nonneg hg_nonneg]
      nlinarith [abs_nonneg (t - μ)]
  have hdiff_z : ‖T z - μ • z‖ ≤ δ * ‖y‖ := by
    have heval : T z - μ • z = cfc (fun t : ℝ ↦ (t - μ) * g t) T y := by
      calc T z - μ • z
          = (T - algebraMap ℝ (AdjointableEnd A H) μ) z := by
              rw [AdjointableMap.sub_apply', algebraMap_real_apply]
        _ = ((T - algebraMap ℝ (AdjointableEnd A H) μ) * cfc g T) y := rfl
        _ = cfc (fun t : ℝ ↦ (t - μ) * g t) T y := by rw [hmul_cfc]
    rw [heval]
    exact ((cfc (fun t : ℝ ↦ (t - μ) * g t) T).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg y))
  have hTz_upper : ‖T z‖ ≤ (2 * δ + |μ|) * ‖z‖ := by
    calc ‖T z‖ = ‖(T z - μ • z) + μ • z‖ := by rw [sub_add_cancel]
      _ ≤ ‖T z - μ • z‖ + ‖μ • z‖ := norm_add_le _ _
      _ ≤ δ * ‖y‖ + |μ| * ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          gcongr
      _ ≤ δ * (2 * ‖z‖) + |μ| * ‖z‖ := by
          have hy2 : ‖y‖ ≤ 2 * ‖z‖ := by linarith
          gcongr
      _ = (2 * δ + |μ|) * ‖z‖ := by ring
  have hTz_lower : ρ * ‖z‖ ≤ ‖T z‖ := hlow.2 z
  have h2δ : 2 * δ + |μ| = (ρ + |μ|) / 2 := by dsimp [δ]; ring
  rw [h2δ] at hTz_upper
  nlinarith

/-- If a self-adjoint operator `T : AdjointableEnd A H` on a complete Hilbert `C*`-module is
bounded from below by `ρ > 0`, then `T` is invertible in `AdjointableEnd A H` and
`‖Ring.inverse T‖ ≤ ρ⁻¹`. -/
theorem isUnit_and_norm_ringInverse_le_of_isBoundedBelowBy {T : AdjointableEnd A H} {ρ : ℝ}
    (hT : IsSelfAdjoint T) (hlow : IsBoundedBelowBy T ρ) (hρ : 0 < ρ) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ ρ⁻¹ := by
  let g : ℝ → ℝ := fun t ↦ t / max (t ^ 2) (ρ ^ 2)
  have hmax_pos : ∀ t : ℝ, 0 < max (t ^ 2) (ρ ^ 2) := fun t ↦
    lt_of_lt_of_le (sq_pos_of_pos hρ) (le_max_right _ _)
  have hg_cont : Continuous g :=
    continuous_id.div ((continuous_pow 2).max continuous_const) fun t ↦ (hmax_pos t).ne'
  let S : AdjointableEnd A H := cfc g T
  have hspec_eq : ∀ t ∈ spectrum ℝ T, t * g t = 1 := fun t ht ↦ by
    have hρt : ρ ≤ |t| := le_abs_of_mem_spectrum_of_isBoundedBelowBy hT hlow ht
    have hsq : ρ ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ hρ.le hρt 2
    have ht_ne : t ≠ 0 := abs_pos.mp (hρ.trans_le hρt)
    dsimp [g]
    rw [max_eq_left hsq]
    field_simp [ht_ne]
  have hTS : T * S = 1 := by
    calc T * S = cfc id T * cfc g T := by rw [cfc_id ℝ T hT]
      _ = cfc (fun t ↦ t * g t) T := (cfc_mul id g T continuousOn_id hg_cont.continuousOn).symm
      _ = cfc (fun _ : ℝ ↦ (1 : ℝ)) T := cfc_congr hspec_eq
      _ = 1 := by rw [cfc_const (1 : ℝ) T hT, map_one]
  have hST : S * T = 1 := by
    calc S * T = cfc g T * cfc id T := by rw [cfc_id ℝ T hT]
      _ = cfc (fun t ↦ g t * t) T := (cfc_mul g id T hg_cont.continuousOn continuousOn_id).symm
      _ = cfc (fun _ : ℝ ↦ (1 : ℝ)) T := cfc_congr fun t ht ↦ by rw [mul_comm, hspec_eq t ht]
      _ = 1 := by rw [cfc_const (1 : ℝ) T hT, map_one]
  let u : (AdjointableEnd A H)ˣ := ⟨T, S, hTS, hST⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  rw [Ring.inverse_unit u]
  refine norm_cfc_le (inv_nonneg.mpr hρ.le) fun t _ ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hmax_pos t), div_le_iff₀ (hmax_pos t), inv_mul_eq_div,
    le_div_iff₀ hρ]
  rcases le_total |t| ρ with h | h
  · calc |t| * ρ ≤ ρ * ρ := mul_le_mul_of_nonneg_right h hρ.le
      _ = ρ ^ 2 := (sq ρ).symm
      _ ≤ max (t ^ 2) (ρ ^ 2) := le_max_right _ _
  · calc |t| * ρ ≤ |t| * |t| := mul_le_mul_of_nonneg_left h (abs_nonneg t)
      _ = t ^ 2 := by rw [← sq, sq_abs]
      _ ≤ max (t ^ 2) (ρ ^ 2) := le_max_left _ _

/-- Lower square-root transfer for positive adjointable operators: if `S : AdjointableEnd A H` is
positive, `0 < c`, and `c * ‖x‖ ≤ √‖⟪x, S x⟫_A‖` for all `x : H`, then
`c ^ 2 • ⟪x, x⟫_A ≤ ⟪x, S x⟫_A` for all `x : H`. -/
theorem smul_inner_self_le_of_le_sqrt_norm_inner {S : AdjointableEnd A H} {c : ℝ}
    (hS : IsPositive S) (hc : 0 < c) (hlow : ∀ x : H, c * ‖x‖ ≤ √‖⟪x, S x⟫_A‖) (x : H) :
    c ^ 2 • ⟪x, x⟫_A ≤ ⟪x, S x⟫_A := by
  have hS0 : 0 ≤ S := isPositive_iff_nonneg.mp hS
  let R : AdjointableEnd A H := CFC.sqrt S
  have hR_sa : IsSelfAdjoint R := .of_nonneg (CFC.sqrt_nonneg S)
  have hR_sq : R * R = S := CFC.sqrt_mul_sqrt_self S hS0
  have hR_low : IsBoundedBelowBy R c := by
    refine ⟨hc.le, fun y ↦ (hlow y).trans_eq ?_⟩
    have hinner : ⟪y, S y⟫_A = ⟪R y, R y⟫_A := by
      calc ⟪y, S y⟫_A = ⟪y, (R * R) y⟫_A := by rw [hR_sq]
        _ = ⟪y, R.adjoint (R y)⟫_A := by
            rw [AdjointableMap.mul_apply, ← AdjointableMap.star_apply, hR_sa.star_eq]
        _ = ⟪R y, R y⟫_A := (R.inner_map_left y (R y)).symm
    rw [hinner, ← CStarModule.norm_eq_sqrt_norm_inner_self (A := A)]
  have hR_gap : ∀ μ ∈ spectrum ℝ R, c ^ 2 ≤ μ * μ := fun μ hμ ↦ by
    have hμ_ge : c ≤ |μ| := le_abs_of_mem_spectrum_of_isBoundedBelowBy hR_sa hR_low hμ
    calc c ^ 2 ≤ |μ| ^ 2 := pow_le_pow_left₀ hc.le hμ_ge 2
      _ = μ * μ := by rw [sq_abs, sq]
  have hcfc_sq : cfc (fun t : ℝ ↦ t * t) R = S := by
    calc cfc (fun t : ℝ ↦ t * t) R
        = cfc id R * cfc id R := cfc_mul id id R continuousOn_id continuousOn_id
      _ = S := by rw [cfc_id ℝ R hR_sa, hR_sq]
  have halg_le : algebraMap ℝ (AdjointableEnd A H) (c ^ 2) ≤ S := by
    rw [← hcfc_sq]
    exact (algebraMap_le_cfc_iff (fun t : ℝ ↦ t * t) (c ^ 2) R
      (continuous_id.mul continuous_id).continuousOn hR_sa).mpr hR_gap
  exact (forall_smul_inner_le_iff hS.isSelfAdjoint (c ^ 2)).mpr halg_le x

end SpectralPositivity

/-! ### Standard Hilbert `C*`-Module `StandardModule A ι` (`ℓ²(ι, A)`) -/

/-- The standard Hilbert `C*`-module `ℓ²(ι, A)` over a `C*`-algebra `A`, consisting of families
`ξ : ι → A` such that the series `∑' k, ξ k * star (ξ k)` converges unconditionally in `A`. -/
structure StandardModule (A ι : Type*) [CStarAlgebra A] where
  /-- Underlying coordinate family `ι → A`. -/
  toFun : ι → A
  /-- Unconditional summability of `k ↦ ξ k * star (ξ k)` in `A`. -/
  summable_mul_star' : Summable (fun k ↦ toFun k * star (toFun k))

namespace StandardModule

section Basic
variable {A ι : Type*} [CStarAlgebra A]

/-- Pointwise function coercion `StandardModule A ι → (ι → A)`. -/
instance instFunLike : FunLike (StandardModule A ι) ι A where
  coe := toFun
  coe_injective ξ η h := by cases ξ; cases η; congr

@[ext]
lemma ext {ξ η : StandardModule A ι} (h : ∀ k, ξ k = η k) : ξ = η :=
  DFunLike.ext ξ η h

@[simp, grind =]
lemma toFun_eq_coe (ξ : StandardModule A ι) : ξ.toFun = ⇑ξ := rfl

@[simp, grind =]
lemma mk_apply (f : ι → A) (hf : Summable (fun k ↦ f k * star (f k))) (k : ι) :
    (⟨f, hf⟩ : StandardModule A ι) k = f k := rfl

/-- For every `ξ : StandardModule A ι`, the self-inner-product series `∑' k, ξ k * star (ξ k)` is
summable in `A`. -/
theorem summable_mul_star (ξ : StandardModule A ι) :
    Summable (fun k ↦ ξ k * star (ξ k)) := ξ.summable_mul_star'

open WithCStarModule in
/-- Finite Cauchy–Schwarz inequality in `A` for arbitrary families `u, v : ι → A` over any
`s : Finset ι`, proved via the finite direct-sum module `C⋆ᵐᵒᵈ(A, s → A)`. -/
private lemma norm_sum_mul_star_le (s : Finset ι) (u v : ι → A) :
    ‖∑ k ∈ s, v k * star (u k)‖ ≤
      √‖∑ k ∈ s, u k * star (u k)‖ * √‖∑ k ∈ s, v k * star (v k)‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let U : C⋆ᵐᵒᵈ(A, s → A) := (WithCStarModule.equiv A (s → A)).symm (fun k ↦ u k.1)
  let V : C⋆ᵐᵒᵈ(A, s → A) := (WithCStarModule.equiv A (s → A)).symm (fun k ↦ v k.1)
  have hUV : ⟪U, V⟫_A = ∑ k ∈ s, v k * star (u k) := by
    change (∑ k : s, v k.1 * star (u k.1)) = ∑ k ∈ s, v k * star (u k)
    exact Finset.sum_coe_sort s (fun k ↦ v k * star (u k))
  have hU : ‖U‖ = √‖∑ k ∈ s, u k * star (u k)‖ := by
    rw [WithCStarModule.pi_norm]
    congr 2
    exact Finset.sum_coe_sort s (fun k ↦ u k * star (u k))
  have hV : ‖V‖ = √‖∑ k ∈ s, v k * star (v k)‖ := by
    rw [WithCStarModule.pi_norm]
    congr 2
    exact Finset.sum_coe_sort s (fun k ↦ v k * star (v k))
  rw [← hUV, ← hU, ← hV]
  exact CStarModule.norm_inner_le C⋆ᵐᵒᵈ(A, s → A)

open WithCStarModule in
/-- Finite Minkowski inequality for `√‖∑ k ∈ s, u k * star (u k)‖` over any `s : Finset ι`. -/
private lemma sqrt_norm_sum_add_le (s : Finset ι) (u v : ι → A) :
    √‖∑ k ∈ s, (u k + v k) * star (u k + v k)‖ ≤
      √‖∑ k ∈ s, u k * star (u k)‖ + √‖∑ k ∈ s, v k * star (v k)‖ := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let U : C⋆ᵐᵒᵈ(A, s → A) := (WithCStarModule.equiv A (s → A)).symm (fun k ↦ u k.1)
  let V : C⋆ᵐᵒᵈ(A, s → A) := (WithCStarModule.equiv A (s → A)).symm (fun k ↦ v k.1)
  have hUV : ‖U + V‖ = √‖∑ k ∈ s, (u k + v k) * star (u k + v k)‖ := by
    rw [WithCStarModule.pi_norm]
    congr 2
    exact Finset.sum_coe_sort s (fun k ↦ (u k + v k) * star (u k + v k))
  have hU : ‖U‖ = √‖∑ k ∈ s, u k * star (u k)‖ := by
    rw [WithCStarModule.pi_norm]
    congr 2
    exact Finset.sum_coe_sort s (fun k ↦ u k * star (u k))
  have hV : ‖V‖ = √‖∑ k ∈ s, v k * star (v k)‖ := by
    rw [WithCStarModule.pi_norm]
    congr 2
    exact Finset.sum_coe_sort s (fun k ↦ v k * star (v k))
  rw [← hUV, ← hU, ← hV]
  exact norm_add_le U V

/-- For all `ξ, η : StandardModule A ι`, the cross-inner-product series `∑' k, η k * star (ξ k)` is
unconditionally summable in `A`. -/
theorem summable_mul_star_right (ξ η : StandardModule A ι) :
    Summable (fun k ↦ η k * star (ξ k)) := by
  classical
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨s₁, hs₁⟩ := summable_iff_vanishing_norm.mp ξ.summable_mul_star (ε / 2) hε2
  obtain ⟨s₂, hs₂⟩ := summable_iff_vanishing_norm.mp η.summable_mul_star (ε / 2) hε2
  refine ⟨s₁ ∪ s₂, fun t ht ↦ ?_⟩
  have ht₁ : Disjoint t s₁ := ht.mono_right Finset.subset_union_left
  have ht₂ : Disjoint t s₂ := ht.mono_right Finset.subset_union_right
  calc ‖∑ k ∈ t, η k * star (ξ k)‖
      ≤ √‖∑ k ∈ t, ξ k * star (ξ k)‖ * √‖∑ k ∈ t, η k * star (η k)‖ :=
        norm_sum_mul_star_le t ξ η
    _ ≤ √(ε / 2) * √(ε / 2) :=
        mul_le_mul (Real.sqrt_le_sqrt (hs₁ t ht₁).le) (Real.sqrt_le_sqrt (hs₂ t ht₂).le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ε / 2 := Real.mul_self_sqrt hε2.le
    _ < ε := half_lt_self hε

/-- Summability of `(ξ k + η k) * star (ξ k + η k)` for `ξ, η : StandardModule A ι`. -/
lemma summable_add_mul_star (ξ η : StandardModule A ι) :
    Summable (fun k ↦ (ξ k + η k) * star (ξ k + η k)) := by
  have heq : (fun k ↦ (ξ k + η k) * star (ξ k + η k)) =
      fun k ↦ (ξ k * star (ξ k) + ξ k * star (η k)) +
        (η k * star (ξ k) + η k * star (η k)) := by
    funext k; simp only [star_add, add_mul, mul_add]; abel
  rw [heq]
  exact (ξ.summable_mul_star.add (summable_mul_star_right η ξ)).add
    ((summable_mul_star_right ξ η).add η.summable_mul_star)

/-- Summability of `(ξ k - η k) * star (ξ k - η k)` for `ξ, η : StandardModule A ι`. -/
lemma summable_sub_mul_star (ξ η : StandardModule A ι) :
    Summable (fun k ↦ (ξ k - η k) * star (ξ k - η k)) := by
  have heq : (fun k ↦ (ξ k - η k) * star (ξ k - η k)) =
      fun k ↦ (ξ k * star (ξ k) - ξ k * star (η k)) -
        (η k * star (ξ k) - η k * star (η k)) := by
    funext k; simp only [star_sub, sub_mul, mul_sub]; abel
  rw [heq]
  exact (ξ.summable_mul_star.sub (summable_mul_star_right η ξ)).sub
    ((summable_mul_star_right ξ η).sub η.summable_mul_star)

/-- Summability of `(a * ξ k) * star (a * ξ k)` for `a : A` and `ξ : StandardModule A ι`. -/
lemma summable_op_smul_mul_star (a : A) (ξ : StandardModule A ι) :
    Summable (fun k ↦ (a * ξ k) * star (a * ξ k)) := by
  let φ : A →+ A := AddMonoidHom.mk' (fun x ↦ a * x * star a) fun x y ↦ by
    simp [mul_add, add_mul]
  have hcont : Continuous φ := show Continuous fun x : A ↦ a * x * star a by fun_prop
  have hsum : HasSum (fun k ↦ φ (ξ k * star (ξ k))) (φ (∑' k, ξ k * star (ξ k))) :=
    ξ.summable_mul_star.hasSum.map φ hcont
  have heq : (fun k ↦ (a * ξ k) * star (a * ξ k)) = fun k ↦ φ (ξ k * star (ξ k)) := by
    funext k; simp [φ, mul_assoc]
  rw [heq]
  exact hsum.summable

/-- Zero element of `StandardModule A ι`. -/
instance instZero : Zero (StandardModule A ι) where zero := ⟨0, by simp⟩
/-- Pointwise addition on `StandardModule A ι`. -/
instance instAdd : Add (StandardModule A ι) where
  add ξ η := ⟨fun k ↦ ξ k + η k, summable_add_mul_star ξ η⟩
/-- Pointwise negation on `StandardModule A ι`. -/
instance instNeg : Neg (StandardModule A ι) where
  neg ξ := ⟨fun k ↦ -ξ k, by simpa using ξ.summable_mul_star⟩
/-- Pointwise subtraction on `StandardModule A ι`. -/
instance instSub : Sub (StandardModule A ι) where
  sub ξ η := ⟨fun k ↦ ξ k - η k, summable_sub_mul_star ξ η⟩
/-- Natural-number scalar action on `StandardModule A ι`. -/
instance instSMulNat : SMul ℕ (StandardModule A ι) where
  smul n ξ := ⟨fun k ↦ n • ξ k, by
    have heq : (fun k ↦ (n • ξ k) * star (n • ξ k)) =
        fun k ↦ ((n : ℂ) * star (n : ℂ)) • (ξ k * star (ξ k)) := by
      funext k; rw [← Nat.cast_smul_eq_nsmul ℂ, star_smul, smul_mul_smul_comm]
    rw [heq]; exact ξ.summable_mul_star.const_smul _⟩
/-- Integer scalar action on `StandardModule A ι`. -/
instance instSMulInt : SMul ℤ (StandardModule A ι) where
  smul n ξ := ⟨fun k ↦ n • ξ k, by
    have heq : (fun k ↦ (n • ξ k) * star (n • ξ k)) =
        fun k ↦ ((n : ℂ) * star (n : ℂ)) • (ξ k * star (ξ k)) := by
      funext k; rw [← Int.cast_smul_eq_zsmul ℂ, star_smul, smul_mul_smul_comm]
    rw [heq]; exact ξ.summable_mul_star.const_smul _⟩
/-- Complex scalar multiplication on `StandardModule A ι`. -/
instance instSMulComplex : SMul ℂ (StandardModule A ι) where
  smul c ξ := ⟨fun k ↦ c • ξ k, by
    have heq : (fun k ↦ (c • ξ k) * star (c • ξ k)) =
        fun k ↦ (c * star c) • (ξ k * star (ξ k)) := by
      funext k; rw [star_smul, smul_mul_smul_comm]
    rw [heq]; exact ξ.summable_mul_star.const_smul _⟩
/-- Left coordinatewise `A`-module action `(a • ξ) k = a * ξ k` on `StandardModule A ι`. -/
instance instSMulCStar : SMul A (StandardModule A ι) where
  smul a ξ := ⟨fun k ↦ a * ξ k, summable_op_smul_mul_star a ξ⟩

@[simp, grind =] lemma zero_apply (k : ι) : (0 : StandardModule A ι) k = 0 := rfl
@[simp, grind =] lemma add_apply (ξ η : StandardModule A ι) (k : ι) : (ξ + η) k = ξ k + η k := rfl
@[simp, grind =] lemma neg_apply (ξ : StandardModule A ι) (k : ι) : (-ξ) k = -ξ k := rfl
@[simp, grind =] lemma sub_apply (ξ η : StandardModule A ι) (k : ι) : (ξ - η) k = ξ k - η k := rfl
@[simp, grind =] lemma smul_apply (c : ℂ) (ξ : StandardModule A ι) (k : ι) :
    (c • ξ) k = c • ξ k := rfl
@[simp, grind =] lemma op_smul_apply (a : A) (ξ : StandardModule A ι) (k : ι) :
    (a • ξ) k = a * ξ k := rfl

/-- Additive commutative group structure on `StandardModule A ι`. -/
instance instAddCommGroup : AddCommGroup (StandardModule A ι) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Forgetful additive homomorphism `StandardModule A ι →+ (ι → A)`. -/
def coeAddHom : StandardModule A ι →+ (ι → A) := ⟨⟨(⇑·), rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] lemma coeAddHom_apply (ξ : StandardModule A ι) : coeAddHom ξ = ⇑ξ := rfl

/-- Complex vector space structure on `StandardModule A ι`. -/
noncomputable instance instModuleComplex : Module ℂ (StandardModule A ι) :=
  Function.Injective.module ℂ coeAddHom DFunLike.coe_injective fun _ _ ↦ rfl

/-- `ℓ²`-norm `‖ξ‖ = √‖∑' k, ξ k * star (ξ k)‖` on `StandardModule A ι`. -/
noncomputable instance instNorm : Norm (StandardModule A ι) where
  norm ξ := √‖∑' k, ξ k * star (ξ k)‖
/-- `A`-valued inner product `⟪ξ, η⟫_A = ∑' k, η k * star (ξ k)` on `StandardModule A ι`. -/
noncomputable instance instInner : Inner A (StandardModule A ι) where
  inner ξ η := ∑' k, η k * star (ξ k)

lemma norm_def (ξ : StandardModule A ι) : ‖ξ‖ = √‖∑' k, ξ k * star (ξ k)‖ := rfl
lemma inner_def (ξ η : StandardModule A ι) : ⟪ξ, η⟫_A = ∑' k, η k * star (ξ k) := rfl

/-- Unconditional convergence of the inner-product series `∑' k, η k * star (ξ k)` to `⟪ξ, η⟫_A`. -/
theorem hasSum_inner (ξ η : StandardModule A ι) :
    HasSum (fun k ↦ η k * star (ξ k)) ⟪ξ, η⟫_A :=
  (summable_mul_star_right ξ η).hasSum

/-- Hilbert `C*`-module structure on `StandardModule A ι` over `A`. -/
noncomputable instance instCStarModule [PartialOrder A] [StarOrderedRing A] :
    CStarModule A (StandardModule A ι) where
  toInner := instInner
  inner_add_right {ξ η ζ} := by
    simp only [inner_def, add_apply, add_mul]
    exact (summable_mul_star_right ξ η).tsum_add (summable_mul_star_right ξ ζ)
  inner_self_nonneg {ξ} := tsum_nonneg fun k ↦ mul_star_self_nonneg (ξ k)
  inner_self {ξ} := by
    refine ⟨fun h ↦ ext fun k ↦ ?_, fun h ↦ by simp [h, inner_def]⟩
    rw [inner_def] at h
    have hk : ξ k * star (ξ k) ≤ ∑' j, ξ j * star (ξ j) :=
      le_hasSum ξ.summable_mul_star.hasSum k fun j _ ↦ mul_star_self_nonneg (ξ j)
    rw [h] at hk
    rw [zero_apply]
    exact mul_star_self_eq_zero.mp (le_antisymm hk (mul_star_self_nonneg (ξ k)))
  inner_op_smul_right {a ξ η} := by
    simp only [inner_def, op_smul_apply, mul_assoc]
    exact ((summable_mul_star_right ξ η).hasSum.map (AddMonoidHom.mulLeft a)
      (continuous_const.mul continuous_id)).tsum_eq
  inner_smul_right_complex {z ξ η} := by
    have h : HasSum (fun k ↦ (z • η) k * star (ξ k)) (z • ⟪ξ, η⟫_A) := by
      simpa only [smul_apply, smul_mul_assoc] using (hasSum_inner ξ η).const_smul z
    exact h.tsum_eq
  star_inner ξ η := by
    have h1 := (hasSum_inner ξ η).map (starAddEquiv : A ≃+ A).toAddMonoidHom continuous_star
    have h2 : (⇑(starAddEquiv : A ≃+ A).toAddMonoidHom ∘ fun k ↦ η k * star (ξ k)) =
        fun k ↦ ξ k * star (η k) := by
      funext k; simp
    rw [h2] at h1
    exact h1.tsum_eq.symm
  norm_eq_sqrt_norm_inner_self _ := rfl

/-- `NormedSpace.Core` witness for `StandardModule A ι` over `ℂ`. -/
lemma normedSpaceCore : NormedSpace.Core ℂ (StandardModule A ι) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact CStarModule.normedSpaceCore A

/-- Normed additive commutative group structure on `StandardModule A ι`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (StandardModule A ι) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Normed complex vector space structure on `StandardModule A ι`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (StandardModule A ι) :=
  NormedSpace.ofCore normedSpaceCore

/-- Partial sums of `ξ k * star (ξ k)` are bounded in norm by `‖ξ‖ ^ 2`. -/
private lemma norm_sum_mul_star_self_le (ξ : StandardModule A ι) (s : Finset ι) :
    ‖∑ k ∈ s, ξ k * star (ξ k)‖ ≤ ‖ξ‖ ^ 2 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  rw [CStarModule.norm_sq_eq A, inner_def]
  refine CStarAlgebra.norm_le_norm_of_le_of_nonneg ?_
    (Finset.sum_nonneg fun k _ ↦ mul_star_self_nonneg (ξ k))
  exact sum_le_hasSum s (fun k _ ↦ mul_star_self_nonneg (ξ k)) ξ.summable_mul_star.hasSum

/-- Coordinate evaluation is norm-contractive: `‖ξ k‖ ≤ ‖ξ‖` for all `ξ : StandardModule A ι` and
`k : ι`. -/
theorem norm_apply_le (ξ : StandardModule A ι) (k : ι) : ‖ξ k‖ ≤ ‖ξ‖ := by
  have hsq : ‖ξ k‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    calc ‖ξ k‖ ^ 2 = ‖ξ k * star (ξ k)‖ := by rw [CStarRing.norm_self_mul_star, sq]
      _ = ‖∑ j ∈ ({k} : Finset ι), ξ j * star (ξ j)‖ := by simp
      _ ≤ ‖ξ‖ ^ 2 := norm_sum_mul_star_self_le ξ {k}
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- Completeness of `StandardModule A ι` (`ℓ²(ι, A)` is a Banach space, hence a complete Hilbert
`C*`-module over `A`). -/
instance instCompleteSpace : CompleteSpace (StandardModule A ι) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord_cauchy : ∀ k : ι, CauchySeq (fun n ↦ u n k) := fun k ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← sub_apply]
    exact (norm_apply_le (u m - u n) k).trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)
  choose ξ₀ hξ₀ using fun k ↦ cauchySeq_tendsto_of_complete (hcoord_cauchy k)
  have hfin_lim : ∀ {δ : ℝ} {N : ℕ}, 0 ≤ δ →
      (∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ ≤ δ) →
      ∀ n ≥ N, ∀ s : Finset ι, ‖∑ k ∈ s, (ξ₀ k - u n k) * star (ξ₀ k - u n k)‖ ≤ δ ^ 2 := by
    intro δ N _ hN n hn s
    have hsum_lim : Tendsto
        (fun m ↦ ∑ k ∈ s, (u m k - u n k) * star (u m k - u n k)) atTop
        (𝓝 (∑ k ∈ s, (ξ₀ k - u n k) * star (ξ₀ k - u n k))) := by
      classical
      refine Finset.induction_on s (by simp) fun k t hkt ih ↦ ?_
      simp only [Finset.sum_insert hkt]
      exact (((hξ₀ k).sub tendsto_const_nhds).mul
        (((hξ₀ k).sub tendsto_const_nhds).star)).add ih
    refine le_of_tendsto hsum_lim.norm (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    exact (norm_sum_mul_star_self_le (u m - u n) s).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hN m hm n hn) 2)
  have hsum_ξ₀ : Summable (fun k ↦ ξ₀ k * star (ξ₀ k)) := by
    refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
    let δ : ℝ := √ε / 3
    have hδ : 0 < δ := div_pos (Real.sqrt_pos.mpr hε) three_pos
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu δ hδ
    have hN' : ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ ≤ δ := fun m hm n hn ↦ by
      rw [← dist_eq_norm]; exact (hN m hm n hn).le
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (u N).summable_mul_star (δ ^ 2)
      (sq_pos_of_pos hδ)
    refine ⟨s, fun t ht ↦ ?_⟩
    have hsqrt_diff : √‖∑ k ∈ t, (ξ₀ k - u N k) * star (ξ₀ k - u N k)‖ ≤ δ := by
      rw [← Real.sqrt_sq hδ.le]
      exact Real.sqrt_le_sqrt (hfin_lim hδ.le hN' N le_rfl t)
    have hsqrt_uN : √‖∑ k ∈ t, u N k * star (u N k)‖ ≤ δ := by
      rw [← Real.sqrt_sq hδ.le]
      exact Real.sqrt_le_sqrt (hs t ht).le
    have hsqrt_ξ₀ : √‖∑ k ∈ t, ξ₀ k * star (ξ₀ k)‖ ≤ 2 * δ := by
      have heq : (fun k ↦ ξ₀ k * star (ξ₀ k)) =
          fun k ↦ ((ξ₀ k - u N k) + u N k) * star ((ξ₀ k - u N k) + u N k) := by
        funext k; rw [sub_add_cancel]
      rw [heq]
      linarith [sqrt_norm_sum_add_le t (fun k ↦ ξ₀ k - u N k) (u N)]
    have hsq_le : ‖∑ k ∈ t, ξ₀ k * star (ξ₀ k)‖ ≤ (2 * δ) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_ξ₀ 2
      rwa [Real.sq_sqrt (norm_nonneg _)] at h
    have h49 : (2 * δ) ^ 2 = (4 / 9 : ℝ) * ε := by
      dsimp [δ]
      rw [show (2 * (√ε / 3)) ^ 2 = (4 / 9 : ℝ) * (√ε) ^ 2 by ring, Real.sq_sqrt hε.le]
    linarith
  let ξ : StandardModule A ι := ⟨ξ₀, hsum_ξ₀⟩
  refine ⟨ξ, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) hε2
  have hN' : ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ ≤ ε / 2 := fun m hm n hn ↦ by
    rw [← dist_eq_norm]; exact (hN m hm n hn).le
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have htsum_le : ‖∑' k, (ξ k - u n k) * star (ξ k - u n k)‖ ≤ (ε / 2) ^ 2 := by
    refine le_of_tendsto (ξ - u n).summable_mul_star.hasSum.norm
      (Eventually.of_forall fun s ↦ hfin_lim hε2.le hN' n hn s)
  have hnorm_le : ‖ξ - u n‖ ≤ ε / 2 := by
    rw [norm_def, ← Real.sqrt_sq hε2.le]
    exact Real.sqrt_le_sqrt htsum_le
  exact lt_of_le_of_lt hnorm_le (half_lt_self hε)

/-- Coordinate inclusion `single k a : StandardModule A ι` placing `a : A` in slot `k` and `0`
elsewhere, defined without requiring `[DecidableEq ι]` from callers. -/
noncomputable def single (k : ι) (a : A) : StandardModule A ι :=
  let _ := Classical.decEq ι
  { toFun := Pi.single k a
    summable_mul_star' := summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
      rw [Finset.mem_singleton] at hj
      simp [Pi.single_eq_of_ne hj] }

lemma single_def (k : ι) (a : A) :
    ⇑(single k a) = (let _ := Classical.decEq ι; Pi.single k a) := rfl

@[simp, grind =] lemma single_apply_self (k : ι) (a : A) : single k a k = a := by
  let _ := Classical.decEq ι; simp [single]

lemma single_apply_of_ne {k j : ι} (a : A) (hjk : j ≠ k) : single k a j = 0 := by
  let _ := Classical.decEq ι; simp [single, Pi.single_eq_of_ne hjk]

@[simp, grind =] lemma single_zero (k : ι) : single k (0 : A) = 0 := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · rw [single_apply_of_ne (0 : A) hjk, zero_apply]

/-- Additivity of `StandardModule.single` in the `A`-argument. -/
lemma single_add (k : ι) (a b : A) : single k (a + b) = single k a + single k b := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · simp [single_apply_of_ne _ hjk]

/-- Left `A`-linearity `a • single k b = single k (a * b)` of coordinate inclusions. -/
@[simp, grind =] lemma op_smul_single (a : A) (k : ι) (b : A) :
    a • single k b = single k (a * b) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · simp [single_apply_of_ne _ hjk]

/-- Complex linearity `c • single k a = single k (c • a)` of coordinate inclusions. -/
@[simp, grind =] lemma smul_single (c : ℂ) (k : ι) (a : A) :
    c • single k a = single k (c • a) := by
  ext j; by_cases hjk : j = k
  · subst hjk; simp
  · simp [single_apply_of_ne _ hjk]

@[simp, grind =] lemma inner_single_left (k : ι) (a : A) (ξ : StandardModule A ι) :
    ⟪single k a, ξ⟫_A = ξ k * star a := by
  rw [inner_def, tsum_eq_single k]; · simp
  intro j hjk; simp [single_apply_of_ne a hjk]

@[simp, grind =] lemma inner_single_right (ξ : StandardModule A ι) (k : ι) (a : A) :
    ⟪ξ, single k a⟫_A = a * star (ξ k) := by
  rw [inner_def, tsum_eq_single k]; · simp
  intro j hjk; simp [single_apply_of_ne a hjk]

@[simp, grind =] lemma norm_single (k : ι) (a : A) : ‖single k a‖ = ‖a‖ := by
  rw [norm_def, tsum_eq_single k]
  · rw [single_apply_self, CStarRing.norm_self_mul_star, Real.sqrt_mul_self (norm_nonneg a)]
  · intro j hjk; simp [single_apply_of_ne a hjk]

variable (A ι) in
/-- The `k`-th standard basis vector `e_k := single k 1` of `StandardModule A ι`. -/
noncomputable def stdBasis (k : ι) : StandardModule A ι := single k 1

variable (A ι) in
lemma stdBasis_def (k : ι) : stdBasis A ι k = single k 1 := rfl

@[simp, grind =] lemma stdBasis_apply_self (k : ι) : stdBasis A ι k k = 1 :=
  single_apply_self k 1

lemma stdBasis_apply_of_ne {k j : ι} (hjk : j ≠ k) : stdBasis A ι k j = 0 :=
  single_apply_of_ne 1 hjk

@[simp, grind =] lemma inner_stdBasis_left (k : ι) (ξ : StandardModule A ι) :
    ⟪stdBasis A ι k, ξ⟫_A = ξ k := by simp [stdBasis]

@[simp, grind =] lemma inner_stdBasis_right (ξ : StandardModule A ι) (k : ι) :
    ⟪ξ, stdBasis A ι k⟫_A = star (ξ k) := by simp [stdBasis]

@[simp, grind =] lemma op_smul_stdBasis (a : A) (k : ι) :
    a • stdBasis A ι k = single k a := by simp [stdBasis]

/-- Every element `ξ : StandardModule A ι` is the unconditional norm-convergent sum of its
coordinate vectors `single k (ξ k)`. -/
theorem hasSum_single (ξ : StandardModule A ι) :
    HasSum (fun k ↦ single k (ξ k)) ξ := by
  classical
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hsum_apply : ∀ (s : Finset ι) (j : ι),
      (∑ k ∈ s, single k (ξ k)) j = if j ∈ s then ξ j else 0 := fun s j ↦ by
    have hcoe : (∑ k ∈ s, single k (ξ k)) j = ∑ k ∈ s, single k (ξ k) j := by
      simpa only [coeAddHom_apply, Finset.sum_apply] using
        congrFun (map_sum coeAddHom (fun k ↦ single k (ξ k)) s) j
    rw [hcoe]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · exact single_apply_self j (ξ j)
      · intro k _ hkj
        exact single_apply_of_ne (ξ k) hkj.symm
      · intro hj'; exact absurd hj hj'
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun k hk ↦ single_apply_of_ne (ξ k) ?_
      rintro rfl; exact hj hk
  have hnorm_eq : ∀ s : Finset ι,
      ‖(∑ k ∈ s, single k (ξ k)) - ξ‖ =
        √‖(∑' j, ξ j * star (ξ j)) - ∑ j ∈ s, ξ j * star (ξ j)‖ := fun s ↦ by
    rw [norm_def]
    congr 2
    have hterm : (fun j ↦ ((∑ k ∈ s, single k (ξ k)) - ξ) j *
          star (((∑ k ∈ s, single k (ξ k)) - ξ) j)) =
        fun j ↦ if j ∈ s then 0 else ξ j * star (ξ j) := by
      funext j
      rw [sub_apply, hsum_apply]
      split_ifs <;> simp
    rw [hterm]
    let g : ι → A := fun j ↦ if j ∈ s then ξ j * star (ξ j) else 0
    have hg : HasSum g (∑ j ∈ s, ξ j * star (ξ j)) := by
      have heq : ∑ j ∈ s, ξ j * star (ξ j) = ∑ j ∈ s, g j :=
        Finset.sum_congr rfl fun j hj ↦ (ite_eq_left hj).symm
      rw [heq]
      exact hasSum_sum_of_ne_finset_zero fun j hj ↦ ite_eq_right hj
    have hdiff := ξ.summable_mul_star.hasSum.sub hg
    have hsub_eq : (fun j ↦ ξ j * star (ξ j) - g j) =
        fun j ↦ if j ∈ s then 0 else ξ j * star (ξ j) := by
      funext j; dsimp [g]; split_ifs <;> simp
    rw [hsub_eq] at hdiff
    exact hdiff.tsum_eq
  simp_rw [hnorm_eq]
  have hlim_sub : Tendsto (fun s : Finset ι ↦ (∑' j, ξ j * star (ξ j)) - ∑ j ∈ s, ξ j * star (ξ j))
      atTop (𝓝 0) := by
    rw [← sub_self (∑' j, ξ j * star (ξ j))]
    exact tendsto_const_nhds.sub ξ.summable_mul_star.hasSum
  have hlim_norm : Tendsto
      (fun s : Finset ι ↦ ‖(∑' j, ξ j * star (ξ j)) - ∑ j ∈ s, ξ j * star (ξ j)‖)
      atTop (𝓝 0) := by
    simpa using hlim_sub.norm
  have hlim_sqrt := (Real.continuous_sqrt.tendsto 0).comp hlim_norm
  rwa [Real.sqrt_zero] at hlim_sqrt

/-- Unconditional coordinate expansion `ξ = ∑' k, ⟪stdBasis A ι k, ξ⟫_A • stdBasis A ι k` in
`StandardModule A ι`. -/
theorem hasSum_stdBasis (ξ : StandardModule A ι) :
    HasSum (fun k ↦ ⟪stdBasis A ι k, ξ⟫_A • stdBasis A ι k) ξ := by
  have heq : (fun k ↦ ⟪stdBasis A ι k, ξ⟫_A • stdBasis A ι k) = fun k ↦ single k (ξ k) := by
    funext k
    rw [inner_stdBasis_left, op_smul_stdBasis]
  rw [heq]
  exact hasSum_single ξ

end Basic

section Shift
variable {A : Type*} [CStarAlgebra A]

/-- Summability of `k ↦ ξ (k + 1) * star (ξ (k + 1))` for `ξ : StandardModule A ℕ`. -/
lemma summable_shift (ξ : StandardModule A ℕ) :
    Summable (fun k ↦ ξ (k + 1) * star (ξ (k + 1))) :=
  ((hasSum_nat_add_iff' 1 (f := fun k ↦ ξ k * star (ξ k))).mpr
    (by simpa using ξ.summable_mul_star.hasSum)).summable

/-- Summability of the right-shifted coordinate series for `η : StandardModule A ℕ`. -/
lemma summable_shiftAdj (η : StandardModule A ℕ) :
    Summable (fun k ↦
      (match k with | 0 => (0 : A) | k + 1 => η k) *
        star (match k with | 0 => (0 : A) | k + 1 => η k)) := by
  let G : ℕ → A := fun k ↦
    (match k with | 0 => (0 : A) | k + 1 => η k) *
      star (match k with | 0 => (0 : A) | k + 1 => η k)
  have hG : HasSum G (∑' k, η k * star (η k)) := by
    refine (hasSum_nat_add_iff' 1 (f := G)).mp ?_
    simpa [G] using η.summable_mul_star.hasSum
  exact hG.summable

/-- Underlying function of the left unilateral shift `(shift ξ) k = ξ (k + 1)` on
`StandardModule A ℕ`. -/
def shiftFun (ξ : StandardModule A ℕ) : StandardModule A ℕ :=
  ⟨fun k ↦ ξ (k + 1), summable_shift ξ⟩

/-- Underlying function of the right unilateral shift (adjoint of `shift`) sending `η` to
`(0, η 0, η 1, ...)` on `StandardModule A ℕ`. -/
def shiftAdjFun (η : StandardModule A ℕ) : StandardModule A ℕ :=
  ⟨fun k ↦ match k with | 0 => 0 | k + 1 => η k, summable_shiftAdj η⟩

/-- `shiftFun` and `shiftAdjFun` form an `A`-adjoint pair on `StandardModule A ℕ`. -/
lemma isAdjointPair_shiftFun :
    IsAdjointPair A (shiftFun : StandardModule A ℕ → StandardModule A ℕ) shiftAdjFun := by
  intro ξ η
  rw [inner_def, inner_def]
  let F : ℕ → A := fun k ↦ shiftAdjFun η k * star (ξ k)
  have hF0 : ∑ i ∈ Finset.range 1, F i = 0 := by simp [F, shiftAdjFun]
  have hstep : HasSum (fun k ↦ F (k + 1)) (∑' k, η k * star (shiftFun ξ k)) :=
    (summable_mul_star_right (shiftFun ξ) η).hasSum
  have hF : HasSum F (∑' k, η k * star (shiftFun ξ k)) := by
    refine (hasSum_nat_add_iff' 1 (f := F)).mp ?_
    rwa [hF0, sub_zero]
  exact hF.tsum_eq.symm

variable [PartialOrder A] [StarOrderedRing A]

/-- The left unilateral shift operator `shift : AdjointableEnd A (StandardModule A ℕ)` given by
`(shift ξ) k = ξ (k + 1)`, with right-shift adjoint `(0, η 0, η 1, ...)`. -/
noncomputable def shift : AdjointableEnd A (StandardModule A ℕ) :=
  AdjointableMap.ofIsAdjointPair shiftFun shiftAdjFun isAdjointPair_shiftFun

lemma shift_def :
    (shift : AdjointableEnd A (StandardModule A ℕ)) =
      AdjointableMap.ofIsAdjointPair shiftFun shiftAdjFun isAdjointPair_shiftFun := rfl
@[simp, grind =] lemma shift_apply (ξ : StandardModule A ℕ) (k : ℕ) :
    (shift : AdjointableEnd A (StandardModule A ℕ)) ξ k = ξ (k + 1) := rfl
@[simp, grind =] lemma shift_adjoint_apply_zero (η : StandardModule A ℕ) :
    (shift : AdjointableEnd A (StandardModule A ℕ)).adjoint η 0 = 0 := rfl
@[simp, grind =] lemma shift_adjoint_apply_succ (η : StandardModule A ℕ) (k : ℕ) :
    (shift : AdjointableEnd A (StandardModule A ℕ)).adjoint η (k + 1) = η k := rfl

/-- Coisometry identity `shift * star shift = 1` in `AdjointableEnd A (StandardModule A ℕ)`. -/
@[simp, grind =] theorem shift_mul_star_self :
    (shift : AdjointableEnd A (StandardModule A ℕ)) *
      star (shift : AdjointableEnd A (StandardModule A ℕ)) = 1 :=
  AdjointableMap.ext fun _ ↦ ext fun _ ↦ rfl

/-- The unilateral shift `shift : AdjointableEnd A (StandardModule A ℕ)` is a contraction:
`‖shift‖ ≤ 1`. -/
theorem norm_shift_le : ‖(shift : AdjointableEnd A (StandardModule A ℕ))‖ ≤ 1 := by
  have hsq : ‖(shift : AdjointableEnd A (StandardModule A ℕ))‖ ^ 2 ≤ 1 := by
    rw [sq, ← CStarRing.norm_self_mul_star, shift_mul_star_self]
    exact AdjointableMap.opNorm_le_bound 1 zero_le_one fun _ ↦ by simp
  nlinarith [norm_nonneg (shift : AdjointableEnd A (StandardModule A ℕ))]

end Shift

end StandardModule

end Papers.arxiv_2312_17618
