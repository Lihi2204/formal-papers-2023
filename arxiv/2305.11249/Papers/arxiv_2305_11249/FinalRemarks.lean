module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2305_11249.CyclicPowerSpectrum
public import Papers.arxiv_2305_11249.ParticleBox

import Mathlib.Algebra.Group.TypeTags.Finite
import Papers.arxiv_2305_11249.SymmetricGroup

/-!
# Nested Kernels, Observable Families, and Compatible Probabilities

Formalization of Section 6.3 (`\label{sec.nested_kernels}`) and Section 6.4
(`\label{sec.observable-compatible}`) of Bernat Bassols-Cornudella and Francesco Viganò,
*Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
(`accepted_arxiv.tex`), over Mathlib, `TauCeti`,
`Papers.«arxiv-2305.11249».CyclicPowerSpectrum`, and `Papers.«arxiv-2305.11249».ParticleBox`.

## Main declarations

- Section 6.3 spectral kernel bases & nested kernels:
  `ker_rightWalkMatrix_fixedPointWeight_eq_span`, `ker_rightWalkMatrix_fixedPointWeight_succ_le`,
  `ker_realRightWalkMatrix_fixedPointWeight_succ_le`,
  `ker_rightWalkMatrix_zeroCoordWeight_eq_span`,
  `ker_rightWalkMatrix_zeroCoordWeight_eq_span_char`,
  `ker_rightWalkMatrix_zeroCoordWeight_succ_le`,
  `ker_realRightWalkMatrix_zeroCoordWeight_succ_le`.
- Section 6.3 transition-matrix factorizations & boundary failure at `k = max ω`:
  `restrictionTransitionMatrix`, `restrictionMatrix_eq_transition_mul`,
  `ker_restrictionMatrix_succ_le`, `bijTransitionMatrix`,
  `bijRestrictionMatrix_eq_transition_mul`, `ker_bijRestrictionMatrix_succ_le`,
  `not_ker_realRightWalkMatrix_fixedPointWeight_succ_le_self`,
  `not_ker_realRightWalkMatrix_zeroCoordWeight_succ_le_self`.
- Example 6.1 (`\mathbb{Z}_4` non-nested kernel witness before `max ω`):
  `zmodFourCounterexampleWeight`, `instIsNormalWeightZmodFourCounterexampleWeight`,
  `det_realRightWalkMatrix_zmodFourCounterexample_one`,
  `ker_realRightWalkMatrix_zmodFourCounterexample_one`,
  `det_realRightWalkMatrix_zmodFourCounterexample_two`,
  `ker_realRightWalkMatrix_zmodFourCounterexample_two_ne_bot`,
  `not_ker_realRightWalkMatrix_zmodFourCounterexample_two_le_one`.
- Section 6.4 compatible & observable families and Remark 6.5:
  `subMarginalSum`, `IsCompatibleFamily`, `IsObservableFamily`,
  `subMarginalSum_restrictionMatrix_mulVec`, `isCompatibleFamily_of_mulVec_eq`,
  `isCompatibleFamily_of_signedMeasure`, `IsObservableFamily.isCompatibleFamily`.
- Example 6.4 (`\label{ex:compatible-non-observable}`, `k = 2, n = 3, m = 2`):
  `ex64Family`, `ex64SignedMeasure`, `ex64KernelVec`, `sum_ex64SignedMeasure`,
  `restrictionMatrix_mulVec_ex64SignedMeasure`, `subMarginalSum_ex64Family_one`,
  `isCompatibleFamily_ex64Family`, `ker_restrictionMatrix_three_two_eq_span`,
  `finrank_ker_restrictionMatrix_three_two`, `solutionSet_ex64SignedMeasure_eq_empty`,
  `not_isObservableFamily_ex64Family`, `exists_compatible_not_observable`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 6.3 (`\label{sec.nested_kernels}`, lines 959–975):
    `ker_rightWalkMatrix_fixedPointWeight_eq_span`,
    `ker_rightWalkMatrix_fixedPointWeight_succ_le`,
    `ker_realRightWalkMatrix_fixedPointWeight_succ_le`,
    `ker_rightWalkMatrix_zeroCoordWeight_eq_span`,
    `ker_rightWalkMatrix_zeroCoordWeight_eq_span_char`,
    `ker_rightWalkMatrix_zeroCoordWeight_succ_le`,
    `ker_realRightWalkMatrix_zeroCoordWeight_succ_le`.
  - Section 6.3 transition matrices & `k = max ω` boundary (lines 976–978):
    `restrictionTransitionMatrix`, `restrictionMatrix_eq_transition_mul`,
    `ker_restrictionMatrix_succ_le`, `bijTransitionMatrix`,
    `bijRestrictionMatrix_eq_transition_mul`, `ker_bijRestrictionMatrix_succ_le`,
    `not_ker_realRightWalkMatrix_fixedPointWeight_succ_le_self`,
    `not_ker_realRightWalkMatrix_zeroCoordWeight_succ_le_self`.
  - Example 6.1 (lines 979–990): `zmodFourCounterexampleWeight`,
    `instIsNormalWeightZmodFourCounterexampleWeight`,
    `det_realRightWalkMatrix_zmodFourCounterexample_one`,
    `ker_realRightWalkMatrix_zmodFourCounterexample_one`,
    `det_realRightWalkMatrix_zmodFourCounterexample_two`,
    `ker_realRightWalkMatrix_zmodFourCounterexample_two_ne_bot`,
    `not_ker_realRightWalkMatrix_zmodFourCounterexample_two_le_one`.
  - Section 6.4 Definitions 6.2–6.3 & Remark 6.5 (lines 992–1003, 1172–1174):
    `subMarginalSum`, `IsCompatibleFamily`, `IsObservableFamily`,
    `subMarginalSum_restrictionMatrix_mulVec`, `isCompatibleFamily_of_mulVec_eq`,
    `isCompatibleFamily_of_signedMeasure`, `IsObservableFamily.isCompatibleFamily`.
  - Example 6.4 (`\label{ex:compatible-non-observable}`, lines 1005–1169):
    `ex64Family`, `ex64SignedMeasure`, `ex64KernelVec`, `sum_ex64SignedMeasure`,
    `restrictionMatrix_mulVec_ex64SignedMeasure`, `subMarginalSum_ex64Family_one`,
    `isCompatibleFamily_ex64Family`, `ker_restrictionMatrix_three_two_eq_span`,
    `finrank_ker_restrictionMatrix_three_two`, `solutionSet_ex64SignedMeasure_eq_empty`,
    `not_isObservableFamily_ex64Family`, `exists_compatible_not_observable`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11249

open RepresentationTheory TopologicalSpace

open scoped BigOperators Matrix Pointwise

/-! ### 1. Spectral Kernel Bases and Nested Kernels (Section 6.3) -/

section SpectralNestedKernels

private lemma ker_rightWalkMatrix_eq_span_rockmorePeterWeylBasis {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {ω : G → ℂ} (hconj : ∀ s t : G, ω (t * s * t⁻¹) = ω s) :
    LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix ω)) =
      Submodule.span ℂ
        {rockmorePeterWeylBasis ρ hind hcard ⟨i, a, c⟩ |
          (i : ι) (_ : cayleyEigenvalue ω (ρ i) = 0)
          (a : Fin (Module.finrank ℂ (V i))) (c : Fin (Module.finrank ℂ (V i)))} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [← Module.End.eigenspace_zero]
  apply le_antisymm
  · intro v hv
    have hsum := congrArg Subtype.val
      ((eigenspaceBasisRightWalkMatrix ρ hind hcard hconj (0 : ℂ)).sum_repr ⟨v, hv⟩).symm
    simp only [Submodule.coe_sum, SetLike.val_smul,
      eigenspaceBasisRightWalkMatrix_apply] at hsum
    rw [hsum]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    rcases x with ⟨⟨i, a, c⟩, hx⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hx, a, c, rfl⟩)
  · rw [Submodule.span_le]
    rintro v ⟨i, h0, a, c, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff,
      rockmorePeterWeylBasis_apply_rightWalkMatrix ρ hind hcard hconj i a c, h0]

private lemma mem_ker_toLin'_iff_ofReal {G : Type*} [Fintype G] [DecidableEq G]
    (A : Matrix G G ℝ) (v : G → ℝ) :
    v ∈ LinearMap.ker (Matrix.toLin' A) ↔
      (fun g ↦ (v g : ℂ)) ∈ LinearMap.ker (Matrix.toLin' (A.map Complex.ofReal)) := by
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply, funext_iff, Pi.zero_apply]
  refine forall_congr' fun g ↦ ?_
  have h : (A.map Complex.ofReal *ᵥ fun x ↦ (v x : ℂ)) g = ((A *ᵥ v) g : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [h, Complex.ofReal_eq_zero]

private lemma symBinomialEigenvalue_eq_zero_iff_rowLen {m k : ℕ} (hk : k ≤ m)
    (μ : m.Partition) :
    symBinomialEigenvalue m k μ = 0 ↔ (YoungDiagram.ofPartition μ).rowLen 0 < m - k := by
  rw [← ofReal_symBinomialEigenvalueReal, Complex.ofReal_eq_zero, symBinomialEigenvalueReal_def,
    div_eq_zero_iff]
  have hdeg : ((TauCeti.spechtChar μ 1 : ℤ) : ℝ) ≠ 0 :=
    (Int.cast_pos.mpr (TauCeti.spechtChar_one_pos μ)).ne'
  have hch : (Nat.choose m k * Nat.factorial (m - k) : ℝ) ≠ 0 := by
    positivity [Nat.choose_pos hk, Nat.factorial_pos (m - k)]
  rw [or_iff_left hdeg]
  push_cast
  rw [mul_eq_zero, or_iff_right hch, Nat.cast_eq_zero, crop_eq_zero_iff μ hk]

local instance instIsIrreducibleSpechtModuleℂLocal (m : ℕ) (μ : m.Partition) :
    Representation.IsIrreducible (TauCeti.spechtModuleℂ μ).ρ :=
  spechtModuleℂ_isIrreducible μ

/-- Spectral kernel characterization for $(S_m, \mathsf{F})$ (`k ≤ m`): the kernel of the complex
binomial Cayley adjacency matrix is spanned by the Rockmore–Peter–Weyl matrix coefficients
indexed by partitions `μ` of `m` with `μ_1 < m - k`. -/
theorem ker_rightWalkMatrix_fixedPointWeight_eq_span {m k : ℕ} (hk : k ≤ m) :
    LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ)))) =
      Submodule.span ℂ
        {rockmorePeterWeylBasis (fun μ : m.Partition ↦ (TauCeti.spechtModuleℂ μ).ρ)
            (pairwise_isEmpty_equiv_spechtModuleℂ m) (card_partition_eq_card_conjClasses m)
            ⟨μ, a, c⟩ |
          (μ : m.Partition) (_ : (YoungDiagram.ofPartition μ).rowLen 0 < m - k)
          (a : Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ μ)))
          (c : Fin (Module.finrank ℂ (TauCeti.spechtModuleℂ μ)))} := by
  have hbin := (instIsNormalWeightFixedPointWeight m).binomialWeight k
  rw [ker_rightWalkMatrix_eq_span_rockmorePeterWeylBasis
    (fun μ : m.Partition ↦ (TauCeti.spechtModuleℂ μ).ρ)
    (pairwise_isEmpty_equiv_spechtModuleℂ m) (card_partition_eq_card_conjClasses m)
    (fun s t ↦ congrArg Nat.cast (hbin.conj_eq s t))]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, cayleyEigenvalue_fixedPointWeight_binomial,
    symBinomialEigenvalue_eq_zero_iff_rowLen hk]

/-- Complex nested-kernel inclusion for $(S_m, \mathsf{F})$ when `k + 1 ≤ m`. -/
theorem ker_rightWalkMatrix_fixedPointWeight_succ_le {m k : ℕ} (hk : k + 1 ≤ m) :
    LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) (k + 1) σ : ℂ)))) ≤
      LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℂ)))) := by
  rw [ker_rightWalkMatrix_fixedPointWeight_eq_span hk,
    ker_rightWalkMatrix_fixedPointWeight_eq_span (by omega : k ≤ m)]
  refine Submodule.span_mono ?_
  rintro v ⟨μ, hlt, a, c, rfl⟩
  exact ⟨μ, by omega, a, c, rfl⟩

/-- Real nested-kernel inclusion for $(S_m, \mathsf{F})$ when `k + 1 ≤ m`. -/
theorem ker_realRightWalkMatrix_fixedPointWeight_succ_le {m k : ℕ} (hk : k + 1 ≤ m) :
    LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) (k + 1) σ : ℝ)))) ≤
      LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) k σ : ℝ)))) := by
  intro v hv
  rw [mem_ker_toLin'_iff_ofReal, map_realRightWalkMatrix_ofReal] at hv ⊢
  simp only [Complex.ofReal_natCast] at hv ⊢
  exact ker_rightWalkMatrix_fixedPointWeight_succ_le hk hv

/-- Spectral kernel characterization for $((\mathbb{Z}_m)^n, \mathsf{Z})$ (`[NeZero m]`, `k ≤ n`)
in the `rockmorePeterWeylBasis` of `cyclicPowerRep n m`. -/
theorem ker_rightWalkMatrix_zeroCoordWeight_eq_span (n m : ℕ) [NeZero m] {k : ℕ} (hk : k ≤ n) :
    LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ)))) =
      Submodule.span ℂ
        {rockmorePeterWeylBasis (cyclicPowerRep n m)
            (pairwise_isEmpty_equiv_cyclicPowerRep n m) (card_fin_zmod_eq_card_conjClasses n m)
            ⟨y, a, c⟩ |
          (y : Fin n → ZMod m) (_ : zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k)
          (a : Fin (Module.finrank ℂ ℂ)) (c : Fin (Module.finrank ℂ ℂ))} := by
  have hbin := (instIsNormalWeightZeroCoordWeight n m).binomialWeight k
  rw [ker_rightWalkMatrix_eq_span_rockmorePeterWeylBasis (cyclicPowerRep n m)
    (pairwise_isEmpty_equiv_cyclicPowerRep n m) (card_fin_zmod_eq_card_conjClasses n m)
    (fun s t ↦ congrArg Nat.cast (hbin.conj_eq s t))]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, cayleyEigenvalue_zeroCoordWeight_binomial n m hk,
    Nat.cast_eq_zero, cyclicPowerBinomialEigenvalue_def, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (NeZero.ne m)), Nat.choose_eq_zero_iff]

/-- Explicit conjugate-character basis description of the complex kernel for
$((\mathbb{Z}_m)^n, \mathsf{Z})$ (`[NeZero m]`, `k ≤ n`): equals the `ℂ`-span of
`{x ↦ star (cyclicPowerChar n m y x : ℂ) | Z(y) < n - k}`. -/
theorem ker_rightWalkMatrix_zeroCoordWeight_eq_span_char (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k ≤ n) :
    LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ)))) =
      Submodule.span ℂ
        {fun x : Multiplicative (Fin n → ZMod m) ↦ star (cyclicPowerChar n m y x : ℂ) |
          (y : Fin n → ZMod m) (_ : zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k)} := by
  classical
  let φ : (Fin n → ZMod m) → Multiplicative (Fin n → ZMod m) → ℂ :=
    fun y x ↦ star (cyclicPowerChar n m y x : ℂ)
  have hφ_neg : ∀ y : Fin n → ZMod m, φ y = (cyclicPowerRep n m (-y)).character := by
    intro y
    funext x
    dsimp only [φ]
    rw [← character_cyclicPowerRep, RCLike.star_def, Representation.conj_char,
      character_cyclicPowerRep, character_cyclicPowerRep]
    have hadd : cyclicPowerChar n m (-y) * cyclicPowerChar n m y = 1 := by
      rw [← cyclicPowerChar_add, neg_add_cancel, cyclicPowerChar_zero]
    have hinv : cyclicPowerChar n m (-y) x = (cyclicPowerChar n m y x)⁻¹ :=
      mul_eq_one_iff_eq_inv.mp (by simpa using congrArg (fun f ↦ f x) hadd)
    rw [map_inv, ← hinv]
  have hli : LinearIndependent ℂ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    have h0 : cayleyInner (∑ z : Fin n → ZMod m, c z • φ z) (φ y) = 0 := by
      rw [hc, cayleyInner_zero_left]
    rw [cayleyInner_sum_left] at h0
    have hterm : ∀ z : Fin n → ZMod m,
        cayleyInner (c z • φ z) (φ y) = if z = y then c y else 0 := fun z ↦ by
      rw [cayleyInner_smul_left, hφ_neg z, hφ_neg y]
      by_cases hzy : z = y
      · subst hzy; simp [cayleyInner_character_self]
      · have hne : -z ≠ -y := neg_injective.ne hzy
        rw [cayleyInner_character_eq_zero _ _ (pairwise_isEmpty_equiv_cyclicPowerRep n m hne),
          mul_zero, ite_eq_right hzy]
    simpa [hterm] using h0
  let S : Finset (Fin n → ZMod m) :=
    Finset.univ.filter fun y ↦ zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k
  have hset : {fun x : Multiplicative (Fin n → ZMod m) ↦ star (cyclicPowerChar n m y x : ℂ) |
      (y : Fin n → ZMod m) (_ : zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k)} =
      Set.range (fun y : ↥S ↦ φ y.1) := by
    ext v
    simp [S, φ]
  rw [hset]
  have hle : Submodule.span ℂ (Set.range (fun y : ↥S ↦ φ y.1)) ≤
      LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ)))) := by
    rw [Submodule.span_le]
    rintro v ⟨⟨y, hy⟩, rfl⟩
    have hy' : zeroCoordWeight n m (Multiplicative.ofAdd y) < n - k :=
      (Finset.mem_filter.mp hy).2
    rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply]
    funext s
    rw [TauCeti.rightWalkMatrix_mulVec, Pi.zero_apply]
    have hmul : ∑ r : Multiplicative (Fin n → ZMod m),
          (binomialWeight (zeroCoordWeight n m) k r : ℂ) * φ y (r * s) =
        (∑ r : Multiplicative (Fin n → ZMod m),
          (binomialWeight (zeroCoordWeight n m) k r : ℂ) *
            (cyclicPowerRep n m (-y)).character r) * φ y s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmap : φ y (r * s) = φ y r * φ y s := by simp [φ, map_mul]
      rw [hmap, ← hφ_neg y, mul_assoc]
    have hwt_neg : zeroCoordWeight n m (Multiplicative.ofAdd (-y)) < n - k := by
      have hinv : Multiplicative.ofAdd (-y) = (Multiplicative.ofAdd y)⁻¹ := rfl
      rwa [hinv, zeroCoordWeight_inv]
    have heig := cayleyEigenvalue_zeroCoordWeight_binomial n m hk (-y)
    rw [cayleyEigenvalue_def, Module.finrank_self, Nat.cast_one, div_one,
      cyclicPowerBinomialEigenvalue_def, Nat.choose_eq_zero_of_lt hwt_neg, mul_zero,
      Nat.cast_zero] at heig
    rw [hmul, heig, zero_mul]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  change Module.finrank ℂ ↥(Submodule.span ℂ (Set.range (φ ∘ Subtype.val))) = _
  rw [finrank_span_eq_card (hli.comp Subtype.val Subtype.coe_injective), Fintype.card_coe,
    finrank_ker_rightWalkMatrix_zeroCoordWeight n m hk]
  rw [Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to
      (g := fun y : Fin n → ZMod m ↦ zeroCoordWeight n m (Multiplicative.ofAdd y))
      (t := Finset.range (n - k))
      (fun y hy ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hy).2)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hsub : S.filter (fun y ↦ zeroCoordWeight n m (Multiplicative.ofAdd y) = t) =
      Finset.univ.filter (fun y : Fin n → ZMod m ↦
        zeroCoordWeight n m (Multiplicative.ofAdd y) = t) := by
    ext y; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ Finset.mem_range.mp ht, h⟩⟩
  rw [← Finset.card_eq_sum_ones, hsub, card_fin_zmod_zeroCoordWeight_eq n m t]

/-- Complex nested-kernel inclusion for $((\mathbb{Z}_m)^n, \mathsf{Z})$ when `k + 1 ≤ n`. -/
theorem ker_rightWalkMatrix_zeroCoordWeight_succ_le (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k + 1 ≤ n) :
    LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) (k + 1) x : ℂ)))) ≤
      LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℂ)))) := by
  rw [ker_rightWalkMatrix_zeroCoordWeight_eq_span n m hk,
    ker_rightWalkMatrix_zeroCoordWeight_eq_span n m (by omega : k ≤ n)]
  refine Submodule.span_mono ?_
  rintro v ⟨y, hlt, a, c, rfl⟩
  exact ⟨y, by omega, a, c, rfl⟩

/-- Real nested-kernel inclusion for $((\mathbb{Z}_m)^n, \mathsf{Z})$ when `k + 1 ≤ n`. -/
theorem ker_realRightWalkMatrix_zeroCoordWeight_succ_le (n m : ℕ) [NeZero m] {k : ℕ}
    (hk : k + 1 ≤ n) :
    LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) (k + 1) x : ℝ)))) ≤
      LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) k x : ℝ)))) := by
  intro v hv
  rw [mem_ker_toLin'_iff_ofReal, map_realRightWalkMatrix_ofReal] at hv ⊢
  simp only [Complex.ofReal_natCast] at hv ⊢
  exact ker_rightWalkMatrix_zeroCoordWeight_succ_le n m hk hv

end SpectralNestedKernels

/-! ### 2. Transition-Matrix Factorizations $M^k = P_{k+1}^k M^{k+1}$ and Boundary Failure -/

section TransitionMatrices

private lemma exists_orderEmb_comp_eq_iff {n k s : ℕ} (i_s : Fin s ↪o Fin n)
    (i_k : Fin k ↪o Fin n) :
    (∃ e : Fin s ↪o Fin k, (fun r ↦ i_k (e r)) = i_s) ↔
      Finset.univ.image i_s ⊆ Finset.univ.image i_k := by
  constructor
  · rintro ⟨e, he⟩ x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    have hr : i_s r = i_k (e r) := (congrFun he r).symm
    rw [hr]
    exact Finset.mem_image_of_mem i_k (Finset.mem_univ (e r))
  · intro hsub
    have hex : ∀ r : Fin s, ∃ t : Fin k, i_k t = i_s r := fun r ↦ by
      rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem i_s (Finset.mem_univ r))) with
        ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    choose g hg using hex
    refine ⟨OrderEmbedding.ofMapLEIff g fun r₁ r₂ ↦ ?_, funext hg⟩
    rw [← i_k.le_iff_le, hg r₁, hg r₂, i_s.le_iff_le]

private lemma card_image_orderEmb {a b : ℕ} (f : Fin a ↪o Fin b) :
    (Finset.univ.image f).card = a := by
  rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]

private lemma card_orderEmb_extending {n k : ℕ} (_hk : k < n) (i : Fin k ↪o Fin n) :
    (Finset.univ.filter fun i' : Fin (k + 1) ↪o Fin n ↦
      ∃ e : Fin k ↪o Fin (k + 1), (fun r ↦ i' (e r)) = i).card = n - k := by
  classical
  let s : Finset (Fin n) := Finset.univ.image i
  have hs_card : s.card = k := card_image_orderEmb i
  have hcompl_card : sᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, hs_card]
  rw [← hcompl_card]
  symm
  refine Finset.card_bij
    (fun (x : Fin n) (hx : x ∈ sᶜ) ↦
      (insert x s).orderEmbOfFin
        (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx), hs_card]))
    ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (exists_orderEmb_comp_eq_iff i _).mpr ?_⟩
    rw [Finset.image_orderEmbOfFin_univ]
    exact Finset.subset_insert x s
  · intro x₁ hx₁ x₂ hx₂ heq
    have himg : insert x₁ s = insert x₂ s := by
      rw [← Finset.image_orderEmbOfFin_univ (insert x₁ s)
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx₁), hs_card]),
          ← Finset.image_orderEmbOfFin_univ (insert x₂ s)
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx₂), hs_card]),
          heq]
    have hmem : x₁ ∈ insert x₂ s := himg ▸ Finset.mem_insert_self x₁ s
    rcases Finset.mem_insert.mp hmem with rfl | hxs
    · rfl
    · exact absurd hxs (Finset.mem_compl.mp hx₁)
  · intro i' hi'
    have hsub : s ⊆ Finset.univ.image i' :=
      (exists_orderEmb_comp_eq_iff i i').mp (Finset.mem_filter.mp hi').2
    have hcard1 : (Finset.univ.image i' \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, card_image_orderEmb i', hs_card,
        Nat.add_sub_cancel_left]
    obtain ⟨x, hx_sing⟩ := Finset.card_eq_one.mp hcard1
    have hx_mem : x ∈ Finset.univ.image i' \ s := hx_sing ▸ Finset.mem_singleton_self x
    have hx_compl : x ∈ sᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx_mem).2
    refine ⟨x, hx_compl, ?_⟩
    have hins : insert x s = Finset.univ.image i' := by
      rw [← Finset.singleton_union, ← hx_sing, Finset.sdiff_union_of_subset hsub]
    apply (orderEmbFinEquivPowersetCard n (k + 1)).injective
    apply Subtype.ext
    change Finset.univ.image ((insert x s).orderEmbOfFin _) = Finset.univ.image i'
    rw [Finset.image_orderEmbOfFin_univ, hins]

/-- The `(k, k + 1)` transition matrix $P_{k+1}^k$ for general particle-box systems on `n`
particles and box alphabet `M`, with entry `1 / (n - k)` when `row'.1` extends `row.1` and
`row'.2` restricts to `row.2`, and `0` otherwise. -/
noncomputable def restrictionTransitionMatrix (n k : ℕ) (M : Type*) [DecidableEq M] :
    Matrix ((Fin k ↪o Fin n) × (Fin k → M))
      ((Fin (k + 1) ↪o Fin n) × (Fin (k + 1) → M)) ℝ :=
  Matrix.of fun row row' ↦
    if ∃ e : Fin k ↪o Fin (k + 1),
        (fun r ↦ row'.1 (e r)) = row.1 ∧ (fun r ↦ row'.2 (e r)) = row.2 then
      1 / ((n - k : ℕ) : ℝ)
    else 0

theorem restrictionTransitionMatrix_def (n k : ℕ) (M : Type*) [DecidableEq M] :
    restrictionTransitionMatrix n k M =
      Matrix.of fun row row' ↦
        if ∃ e : Fin k ↪o Fin (k + 1),
            (fun r ↦ row'.1 (e r)) = row.1 ∧ (fun r ↦ row'.2 (e r)) = row.2 then
          1 / ((n - k : ℕ) : ℝ)
        else 0 := (rfl)

/-- Transition-matrix factorization $M^k = P_{k+1}^k M^{k+1}$ for `k < n` and any particle-box
family `eval : S → (Fin n → M)`. -/
theorem restrictionMatrix_eq_transition_mul {n k : ℕ} (hk : k < n) {M S : Type*}
    [DecidableEq M] [Fintype M] (eval : S → (Fin n → M)) :
    restrictionMatrix n k eval =
      restrictionTransitionMatrix n k M * restrictionMatrix n (k + 1) eval := by
  ext ⟨i, j⟩ f
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ i' : Fin (k + 1) ↪o Fin n,
      (∑ j' : Fin (k + 1) → M,
          restrictionTransitionMatrix n k M (i, j) (i', j') *
            restrictionMatrix n (k + 1) eval (i', j') f) =
        if (∃ e : Fin k ↪o Fin (k + 1), (fun r ↦ i' (e r)) = i) ∧
            (fun r ↦ eval f (i r)) = j then
          1 / ((n - k : ℕ) : ℝ)
        else 0 := fun i' ↦ by
    rw [Finset.sum_eq_single (fun r ↦ eval f (i' r))]
    · simp only [restrictionTransitionMatrix_def, Matrix.of_apply, restrictionMatrix_apply,
        ↓reduceIte, mul_one]
      have hiff : (∃ e : Fin k ↪o Fin (k + 1),
            (fun r ↦ i' (e r)) = i ∧ (fun r ↦ eval f (i' (e r))) = j) ↔
          (∃ e : Fin k ↪o Fin (k + 1), (fun r ↦ i' (e r)) = i) ∧
            (fun r ↦ eval f (i r)) = j := by
        constructor
        · rintro ⟨e, he1, he2⟩
          refine ⟨⟨e, he1⟩, ?_⟩
          rw [← he2]
          exact funext fun r ↦ congrArg (eval f) (congrFun he1 r).symm
        · rintro ⟨⟨e, he1⟩, hj⟩
          refine ⟨e, he1, ?_⟩
          rw [← hj]
          exact funext fun r ↦ congrArg (eval f) (congrFun he1 r)
      exact if_congr hiff rfl rfl
    · intro j' _ hj'
      rw [restrictionMatrix_apply, ite_eq_right hj'.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [restrictionMatrix_apply]
  by_cases hj : (fun r ↦ eval f (i r)) = j
  · simp only [hj, and_true, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_orderEmb_extending hk i]
    have hne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  · simp [hj]

private lemma ker_mulVecLin_le_of_eq_mul {ι₁ ι₂ κ : Type*} [Fintype ι₂] [Fintype κ]
    (A : Matrix ι₁ κ ℝ) (P : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ κ ℝ) (h : A = P * B) :
    LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  rw [h, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- Nested-kernel inclusion $\ker(M^{k+1}) \subseteq \ker(M^k)$ for `k < n` and any particle-box
family `eval : S → (Fin n → M)`. -/
theorem ker_restrictionMatrix_succ_le {n k : ℕ} (hk : k < n) {M S : Type*}
    [DecidableEq M] [Finite M] [Fintype S] (eval : S → (Fin n → M)) :
    LinearMap.ker (restrictionMatrix n (k + 1) eval).mulVecLin ≤
      LinearMap.ker (restrictionMatrix n k eval).mulVecLin := by
  let _ : Fintype M := Fintype.ofFinite M
  exact ker_mulVecLin_le_of_eq_mul _ _ _ (restrictionMatrix_eq_transition_mul hk eval)

/-- The `(k, k + 1)` reduced transition matrix $P_{k+1}^k$ for random bijections `Σ_bij = S_m`,
indexed by injective box tuples `Fin k ↪ Fin m` and `Fin (k + 1) ↪ Fin m`. -/
noncomputable def bijTransitionMatrix (m k : ℕ) :
    Matrix ((Fin k ↪o Fin m) × (Fin k ↪ Fin m))
      ((Fin (k + 1) ↪o Fin m) × (Fin (k + 1) ↪ Fin m)) ℝ :=
  Matrix.of fun row row' ↦
    if ∃ e : Fin k ↪o Fin (k + 1),
        (fun r ↦ row'.1 (e r)) = row.1 ∧ (fun r ↦ row'.2 (e r)) = (row.2 : Fin k → Fin m) then
      1 / ((m - k : ℕ) : ℝ)
    else 0

theorem bijTransitionMatrix_def (m k : ℕ) :
    bijTransitionMatrix m k =
      Matrix.of fun row row' ↦
        if ∃ e : Fin k ↪o Fin (k + 1),
            (fun r ↦ row'.1 (e r)) = row.1 ∧
              (fun r ↦ row'.2 (e r)) = (row.2 : Fin k → Fin m) then
          1 / ((m - k : ℕ) : ℝ)
        else 0 := (rfl)

/-- Reduced transition-matrix factorization $M_{\mathrm{bij}}^k = P_{k+1}^k M_{\mathrm{bij}}^{k+1}$
on `S_m` for `k < m`. -/
theorem bijRestrictionMatrix_eq_transition_mul {m k : ℕ} (hk : k < m) :
    bijRestrictionMatrix m k = bijTransitionMatrix m k * bijRestrictionMatrix m (k + 1) := by
  ext ⟨i, j⟩ σ
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hinner : ∀ i' : Fin (k + 1) ↪o Fin m,
      (∑ j' : Fin (k + 1) ↪ Fin m,
          bijTransitionMatrix m k (i, j) (i', j') *
            bijRestrictionMatrix m (k + 1) (i', j') σ) =
        if (∃ e : Fin k ↪o Fin (k + 1), (fun r ↦ i' (e r)) = i) ∧
            (fun r ↦ σ (i r)) = (j : Fin k → Fin m) then
          1 / ((m - k : ℕ) : ℝ)
        else 0 := fun i' ↦ by
    let j₀ : Fin (k + 1) ↪ Fin m := i'.toEmbedding.trans σ.toEmbedding
    have hj₀ : (j₀ : Fin (k + 1) → Fin m) = fun r ↦ σ (i' r) := rfl
    rw [Finset.sum_eq_single j₀]
    · simp only [bijTransitionMatrix_def, Matrix.of_apply, bijRestrictionMatrix_apply, hj₀,
        ↓reduceIte, mul_one]
      have hiff : (∃ e : Fin k ↪o Fin (k + 1),
            (fun r ↦ i' (e r)) = i ∧ (fun r ↦ σ (i' (e r))) = (j : Fin k → Fin m)) ↔
          (∃ e : Fin k ↪o Fin (k + 1), (fun r ↦ i' (e r)) = i) ∧
            (fun r ↦ σ (i r)) = (j : Fin k → Fin m) := by
        constructor
        · rintro ⟨e, he1, he2⟩
          refine ⟨⟨e, he1⟩, ?_⟩
          rw [← he2]
          exact funext fun r ↦ congrArg σ (congrFun he1 r).symm
        · rintro ⟨⟨e, he1⟩, hj⟩
          refine ⟨e, he1, ?_⟩
          rw [← hj]
          exact funext fun r ↦ congrArg σ (congrFun he1 r)
      exact if_congr hiff rfl rfl
    · intro j' _ hj'
      have hne : (fun r ↦ σ (i' r)) ≠ (j' : Fin (k + 1) → Fin m) := fun h ↦
        hj' (DFunLike.ext' (hj₀.trans h)).symm
      rw [bijRestrictionMatrix_apply, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [bijRestrictionMatrix_apply]
  by_cases hj : (fun r ↦ σ (i r)) = (j : Fin k → Fin m)
  · simp only [hj, and_true, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, card_orderEmb_extending hk i]
    have hne : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hne]
  · simp [hj]

/-- Nested-kernel inclusion for `bijRestrictionMatrix` when `k < m`. -/
theorem ker_bijRestrictionMatrix_succ_le {m k : ℕ} (hk : k < m) :
    LinearMap.ker (bijRestrictionMatrix m (k + 1)).mulVecLin ≤
      LinearMap.ker (bijRestrictionMatrix m k).mulVecLin :=
  ker_mulVecLin_le_of_eq_mul _ _ _ (bijRestrictionMatrix_eq_transition_mul hk)

/-- Failure of nested kernels at `k = m` (`max F = m`) on $(S_m, \mathsf{F})$: at `k = m` the
adjacency matrix is `1` (`ker = ⊥`), whereas at `k = m + 1` it is `0` (`ker = ⊤`). -/
theorem not_ker_realRightWalkMatrix_fixedPointWeight_succ_le_self (m : ℕ) :
    realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) m σ : ℝ)) = 1 ∧
      realRightWalkMatrix
        (fun σ : Equiv.Perm (Fin m) ↦
          (binomialWeight (fixedPointWeight m) (m + 1) σ : ℝ)) = 0 ∧
      ¬ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
            (fun σ : Equiv.Perm (Fin m) ↦
              (binomialWeight (fixedPointWeight m) (m + 1) σ : ℝ)))) ≤
          LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
            (fun σ : Equiv.Perm (Fin m) ↦
              (binomialWeight (fixedPointWeight m) m σ : ℝ))))) := by
  have hm1 : realRightWalkMatrix
      (fun σ : Equiv.Perm (Fin m) ↦ (binomialWeight (fixedPointWeight m) m σ : ℝ)) = 1 := by
    ext σ τ
    rw [realRightWalkMatrix_apply, binomialWeight_apply, Matrix.one_apply]
    by_cases h : σ = τ
    · subst h; simp
    · have hne : τ * σ⁻¹ ≠ 1 := fun h1 ↦ h (eq_of_mul_inv_eq_one h1).symm
      have hlt : fixedPointWeight m (τ * σ⁻¹) < m :=
        lt_of_le_of_ne (fixedPointWeight_le m _) (mt (fixedPointWeight_eq_m_iff m _).mp hne)
      rw [ite_eq_right h, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hm0 : realRightWalkMatrix
      (fun σ : Equiv.Perm (Fin m) ↦
        (binomialWeight (fixedPointWeight m) (m + 1) σ : ℝ)) = 0 := by
    ext σ τ
    rw [realRightWalkMatrix_apply,
      binomialWeight_eq_zero_of_lt ((fixedPointWeight_le m _).trans_lt (Nat.lt_succ_self m))]
    simp
  refine ⟨hm1, hm0, fun hle ↦ ?_⟩
  rw [hm1, hm0, Matrix.toLin'_one, map_zero Matrix.toLin', LinearMap.ker_id,
    LinearMap.ker_zero] at hle
  have hmem : (fun _ : Equiv.Perm (Fin m) ↦ (1 : ℝ)) ∈ (⊥ : Submodule ℝ _) := hle trivial
  rw [Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem 1)

/-- Failure of nested kernels at `k = n` (`max Z = n`) on $((\mathbb{Z}_m)^n, \mathsf{Z})$. -/
theorem not_ker_realRightWalkMatrix_zeroCoordWeight_succ_le_self (n m : ℕ) [NeZero m] :
    realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) n x : ℝ)) = 1 ∧
      realRightWalkMatrix
        (fun x : Multiplicative (Fin n → ZMod m) ↦
          (binomialWeight (zeroCoordWeight n m) (n + 1) x : ℝ)) = 0 ∧
      ¬ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
            (fun x : Multiplicative (Fin n → ZMod m) ↦
              (binomialWeight (zeroCoordWeight n m) (n + 1) x : ℝ)))) ≤
          LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
            (fun x : Multiplicative (Fin n → ZMod m) ↦
              (binomialWeight (zeroCoordWeight n m) n x : ℝ))))) := by
  have hn1 : realRightWalkMatrix
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) n x : ℝ)) = 1 := by
    ext x y
    rw [realRightWalkMatrix_apply, binomialWeight_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · have hne : y * x⁻¹ ≠ 1 := fun h1 ↦ h (eq_of_mul_inv_eq_one h1).symm
      have hlt : zeroCoordWeight n m (y * x⁻¹) < n := by
        refine lt_of_le_of_ne (zeroCoordWeight_le n m _) fun heq ↦ hne ?_
        rw [zeroCoordWeight_def] at heq
        have huniv : Finset.univ.filter
            (fun i : Fin n ↦ Multiplicative.toAdd (y * x⁻¹) i = 0) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (by rw [Finset.card_univ, Fintype.card_fin, heq])
        apply Multiplicative.toAdd.injective
        funext i
        have hi : i ∈ Finset.univ.filter
            (fun j : Fin n ↦ Multiplicative.toAdd (y * x⁻¹) j = 0) := by
          rw [huniv]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      rw [ite_eq_right h, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hn0 : realRightWalkMatrix
      (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) (n + 1) x : ℝ)) = 0 := by
    ext x y
    rw [realRightWalkMatrix_apply,
      binomialWeight_eq_zero_of_lt ((zeroCoordWeight_le n m _).trans_lt (Nat.lt_succ_self n))]
    simp
  refine ⟨hn1, hn0, fun hle ↦ ?_⟩
  rw [hn1, hn0, Matrix.toLin'_one, map_zero Matrix.toLin', LinearMap.ker_id,
    LinearMap.ker_zero] at hle
  have hmem : (fun _ : Multiplicative (Fin n → ZMod m) ↦ (1 : ℝ)) ∈ (⊥ : Submodule ℝ _) :=
    hle trivial
  rw [Submodule.mem_bot] at hmem
  exact one_ne_zero (congrFun hmem 1)

end TransitionMatrices

/-! ### 3. Example 6.1: Non-Nested Kernels on $\mathbb{Z}_4$ Below $\max \omega$ -/

section ExampleZModFour

/-- Symmetric weight function $\omega : \mathbb{Z}_4 \to \mathbb{N}$ given by $\omega(0) = 4$,
$\omega(\pm 1) = 7$, and $\omega(2) = 9$. -/
def zmodFourCounterexampleWeight (g : Multiplicative (ZMod 4)) : ℕ :=
  match (Multiplicative.toAdd g).val with
  | 0 => 4
  | 1 => 7
  | 2 => 9
  | _ => 7

theorem zmodFourCounterexampleWeight_def (g : Multiplicative (ZMod 4)) :
    zmodFourCounterexampleWeight g =
      match (Multiplicative.toAdd g).val with
      | 0 => 4
      | 1 => 7
      | 2 => 9
      | _ => 7 := (rfl)

@[simp]
theorem zmodFourCounterexampleWeight_one :
    zmodFourCounterexampleWeight 1 = 4 := rfl

/-- Value of `zmodFourCounterexampleWeight` at `0 : ZMod 4`. -/
theorem zmodFourCounterexampleWeight_ofAdd_zero :
    zmodFourCounterexampleWeight (Multiplicative.ofAdd 0) = 4 := rfl

@[simp]
theorem zmodFourCounterexampleWeight_ofAdd_one :
    zmodFourCounterexampleWeight (Multiplicative.ofAdd 1) = 7 := rfl

/-- Value of `zmodFourCounterexampleWeight` at `-1 : ZMod 4`. -/
theorem zmodFourCounterexampleWeight_ofAdd_neg_one :
    zmodFourCounterexampleWeight (Multiplicative.ofAdd (-1)) = 7 := rfl

@[simp]
theorem zmodFourCounterexampleWeight_ofAdd_two :
    zmodFourCounterexampleWeight (Multiplicative.ofAdd 2) = 9 := rfl

/-- The maximal value of `zmodFourCounterexampleWeight` is `9`, attained at `2`. -/
theorem zmodFourCounterexampleWeight_le_nine (g : Multiplicative (ZMod 4)) :
    zmodFourCounterexampleWeight g ≤ 9 := by
  have hx : ∀ x : ZMod 4, zmodFourCounterexampleWeight (Multiplicative.ofAdd x) ≤ 9 := by decide
  simpa using hx (Multiplicative.toAdd g)

/-- `zmodFourCounterexampleWeight` is a normal weight on `Multiplicative (ZMod 4)`. -/
instance instIsNormalWeightZmodFourCounterexampleWeight :
    IsNormalWeight zmodFourCounterexampleWeight where
  inv_eq g := by
    have hx : ∀ x : ZMod 4, zmodFourCounterexampleWeight (Multiplicative.ofAdd (-x)) =
        zmodFourCounterexampleWeight (Multiplicative.ofAdd x) := by decide
    simpa using hx (Multiplicative.toAdd g)
  conj_eq s t := by rw [mul_comm t s, mul_inv_cancel_right]

private def finFourEquivMulZModFour : Fin 4 ≃ Multiplicative (ZMod 4) where
  toFun i := Multiplicative.ofAdd (i.val : ZMod 4)
  invFun g := ⟨(Multiplicative.toAdd g).val, ZMod.val_lt _⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv g := by
    change Multiplicative.ofAdd (((Multiplicative.toAdd g).val : ℕ) : ZMod 4) = g
    rw [ZMod.natCast_zmod_val, ofAdd_toAdd]

private lemma zmodFour_vals :
    (0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1 ∧ (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 ∧
      (-1 : ZMod 4).val = 3 ∧ (-2 : ZMod 4).val = 2 ∧ (-3 : ZMod 4).val = 1 := by decide

/-- For `k = 1`, the binomial Cayley adjacency matrix of `zmodFourCounterexampleWeight` has
determinant `-675` (in particular, it is non-singular). -/
theorem det_realRightWalkMatrix_zmodFourCounterexample_one :
    (realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
      (binomialWeight zmodFourCounterexampleWeight 1 g : ℝ))).det = -675 := by
  let A := realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
    (binomialWeight zmodFourCounterexampleWeight 1 g : ℝ))
  rw [← Matrix.det_reindex_self finFourEquivMulZModFour.symm A,
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    finFourEquivMulZModFour, Equiv.coe_fn_mk, A, realRightWalkMatrix_apply, binomialWeight_one,
    ← ofAdd_neg, ← ofAdd_add]
  norm_num [zmodFourCounterexampleWeight_def, Fin.succAbove, toAdd_ofAdd, zmodFour_vals]

/-- For `k = 1`, the binomial Cayley adjacency matrix of `zmodFourCounterexampleWeight` has trivial
real kernel `⊥`. -/
theorem ker_realRightWalkMatrix_zmodFourCounterexample_one :
    LinearMap.ker (Matrix.toLin' (realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
      (binomialWeight zmodFourCounterexampleWeight 1 g : ℝ)))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv
  let A := realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
    (binomialWeight zmodFourCounterexampleWeight 1 g : ℝ))
  have hdet : IsUnit A.det := by
    rw [det_realRightWalkMatrix_zmodFourCounterexample_one]
    norm_num
  have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr hdet)
  exact hinj (hv.trans A.mulVec_zero.symm)

/-- For `k = 2`, the binomial Cayley adjacency matrix of `zmodFourCounterexampleWeight` is singular
(`det = 0`). -/
theorem det_realRightWalkMatrix_zmodFourCounterexample_two :
    (realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
      (binomialWeight zmodFourCounterexampleWeight 2 g : ℝ))).det = 0 := by
  let A := realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
    (binomialWeight zmodFourCounterexampleWeight 2 g : ℝ))
  rw [← Matrix.det_reindex_self finFourEquivMulZModFour.symm A,
    Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    finFourEquivMulZModFour, Equiv.coe_fn_mk, A, realRightWalkMatrix_apply, binomialWeight_apply,
    ← ofAdd_neg, ← ofAdd_add]
  norm_num [zmodFourCounterexampleWeight_def, Fin.succAbove, Nat.choose, toAdd_ofAdd,
    zmodFour_vals]

/-- Explicit alternating kernel vector `g ↦ (-1)^g` witnessing that the `k = 2` binomial Cayley
adjacency matrix of `zmodFourCounterexampleWeight` has non-trivial kernel. -/
theorem ker_realRightWalkMatrix_zmodFourCounterexample_two_ne_bot :
    LinearMap.ker (Matrix.toLin' (realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
      (binomialWeight zmodFourCounterexampleWeight 2 g : ℝ)))) ≠ ⊥ := by
  let v : Multiplicative (ZMod 4) → ℝ := fun g ↦ (-1 : ℝ) ^ (Multiplicative.toAdd g).val
  have hv_row : ∀ x : ZMod 4,
      (realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
        (binomialWeight zmodFourCounterexampleWeight 2 g : ℝ)) *ᵥ v)
        (Multiplicative.ofAdd x) = 0 := by
    intro x
    have hZ : ∀ y : ZMod 4,
        ((binomialWeight zmodFourCounterexampleWeight 2 (Multiplicative.ofAdd 0) : ℤ) *
            (-1 : ℤ) ^ (0 + y).val +
          (binomialWeight zmodFourCounterexampleWeight 2 (Multiplicative.ofAdd 1) : ℤ) *
            (-1 : ℤ) ^ (1 + y).val +
          (binomialWeight zmodFourCounterexampleWeight 2 (Multiplicative.ofAdd 2) : ℤ) *
            (-1 : ℤ) ^ (2 + y).val +
          (binomialWeight zmodFourCounterexampleWeight 2 (Multiplicative.ofAdd 3) : ℤ) *
            (-1 : ℤ) ^ (3 + y).val) = 0 := by decide
    rw [realRightWalkMatrix_mulVec,
      ← Fintype.sum_equiv finFourEquivMulZModFour _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
    simp only [finFourEquivMulZModFour, Equiv.coe_fn_mk, v, ← ofAdd_add, toAdd_ofAdd]
    exact_mod_cast hZ x
  have hv_mem : v ∈ LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
      (fun g : Multiplicative (ZMod 4) ↦
        (binomialWeight zmodFourCounterexampleWeight 2 g : ℝ)))) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    funext s
    simpa using hv_row (Multiplicative.toAdd s)
  intro hbot
  rw [hbot, Submodule.mem_bot] at hv_mem
  have h1 : v (Multiplicative.ofAdd 0) = 0 := congrFun hv_mem _
  simp [v] at h1

/-- Non-nested kernel witness on $\mathbb{Z}_4$: for `zmodFourCounterexampleWeight`, the inclusion
$\ker(\mathcal{A}_{\mathrm{Bin}}(G, \omega, 2)) \subseteq
\ker(\mathcal{A}_{\mathrm{Bin}}(G, \omega, 1))$ fails at $k = 1 < 2 < 9 = \max \omega$ (both over
`ℝ` and over `ℂ`). -/
theorem not_ker_realRightWalkMatrix_zmodFourCounterexample_two_le_one :
    2 < zmodFourCounterexampleWeight (Multiplicative.ofAdd 2) ∧
      ¬ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
            (binomialWeight zmodFourCounterexampleWeight 2 g : ℝ)))) ≤
          LinearMap.ker (Matrix.toLin' (realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
            (binomialWeight zmodFourCounterexampleWeight 1 g : ℝ))))) ∧
      ¬ (LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
            (binomialWeight zmodFourCounterexampleWeight 2 g : ℂ)))) ≤
          LinearMap.ker (Matrix.toLin' (TauCeti.rightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
            (binomialWeight zmodFourCounterexampleWeight 1 g : ℂ))))) := by
  have hnotℝ : ¬ (LinearMap.ker (Matrix.toLin' (realRightWalkMatrix
        (fun g : Multiplicative (ZMod 4) ↦
          (binomialWeight zmodFourCounterexampleWeight 2 g : ℝ)))) ≤
      LinearMap.ker (Matrix.toLin' (realRightWalkMatrix (fun g : Multiplicative (ZMod 4) ↦
        (binomialWeight zmodFourCounterexampleWeight 1 g : ℝ))))) := by
    rw [ker_realRightWalkMatrix_zmodFourCounterexample_one, le_bot_iff]
    exact ker_realRightWalkMatrix_zmodFourCounterexample_two_ne_bot
  refine ⟨by decide, hnotℝ, fun hleℂ ↦ hnotℝ fun v hv ↦ ?_⟩
  rw [mem_ker_toLin'_iff_ofReal, map_realRightWalkMatrix_ofReal] at hv ⊢
  simp only [Complex.ofReal_natCast] at hv ⊢
  exact hleℂ hv

end ExampleZModFour

/-! ### 4. Observable and Compatible Families of Probabilities (Section 6.4) -/

section ObservableAndCompatible

/-- The `s`-particle sub-marginal sum $\sum_{\mathbf{j}_k : {\mathbf{j}_k}_{|\mathbf{i}_s} =
\mathbf{j}_s} q_{(\mathbf{i}_k, \mathbf{j}_k)}$ obtained by marginalizing `q` at `i_k` along an
order embedding `e : Fin s ↪o Fin k`. -/
def subMarginalSum {n k s : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    (q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ) (i_k : Fin k ↪o Fin n)
    (e : Fin s ↪o Fin k) (j_s : Fin s → M) : ℝ :=
  ∑ j_k ∈ Finset.univ.filter (fun j_k : Fin k → M ↦ (j_k ∘ e) = j_s), q (i_k, j_k)

theorem subMarginalSum_def {n k s : ℕ} {M : Type*} [Fintype M] [DecidableEq M]
    (q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ) (i_k : Fin k ↪o Fin n)
    (e : Fin s ↪o Fin k) (j_s : Fin s → M) :
    subMarginalSum q i_k e j_s =
      ∑ j_k ∈ Finset.univ.filter (fun j_k : Fin k → M ↦ (j_k ∘ e) = j_s), q (i_k, j_k) := (rfl)

/-- A family `q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ` of `k`-particle probability distributions
`{q(i_k, ·)}_{i_k}` is *compatible* if each slice lies in `stdSimplexSet (Fin k → M)` and, for all
`1 ≤ s ≤ k` and `i_s : Fin s ↪o Fin n`, the marginalized quantity `subMarginalSum q i_k e j_s` is
independent of `(i_k, e)` satisfying `i_k ∘ e = i_s`. -/
def IsCompatibleFamily (n k : ℕ) {M : Type*} [Fintype M] [DecidableEq M]
    (q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ) : Prop :=
  (∀ i_k : Fin k ↪o Fin n, (fun j_k ↦ q (i_k, j_k)) ∈ stdSimplexSet (Fin k → M)) ∧
    ∀ ⦃s : ℕ⦄, 1 ≤ s → s ≤ k →
      ∀ (i_s : Fin s ↪o Fin n) (i_k₁ i_k₂ : Fin k ↪o Fin n) (e₁ e₂ : Fin s ↪o Fin k),
        (i_k₁ ∘ e₁ = (i_s : Fin s → Fin n)) → (i_k₂ ∘ e₂ = (i_s : Fin s → Fin n)) →
        ∀ j_s : Fin s → M, subMarginalSum q i_k₁ e₁ j_s = subMarginalSum q i_k₂ e₂ j_s

/-- A family `q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ` is *observable* with respect to
`eval : S → (Fin n → M)` if `q = restrictionMatrix n k eval *ᵥ p` for some probability
distribution `p ∈ stdSimplexSet S`. -/
def IsObservableFamily (n k : ℕ) {M S : Type*} [DecidableEq M] [Fintype S]
    (eval : S → (Fin n → M)) (q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ) : Prop :=
  ∃ p ∈ stdSimplexSet S, restrictionMatrix n k eval *ᵥ p = q

/-- Marginalizing `restrictionMatrix n k eval *ᵥ p` along `e : Fin s ↪o Fin k` yields entry
`(e.trans i_k, j_s)` of `restrictionMatrix n s eval *ᵥ p` for any signed vector `p : S → ℝ`. -/
theorem subMarginalSum_restrictionMatrix_mulVec (n k s : ℕ) {M S : Type*}
    [Fintype M] [DecidableEq M] [Fintype S] (eval : S → (Fin n → M))
    (p : S → ℝ) (i_k : Fin k ↪o Fin n) (e : Fin s ↪o Fin k) (j_s : Fin s → M) :
    subMarginalSum (restrictionMatrix n k eval *ᵥ p) i_k e j_s =
      (restrictionMatrix n s eval *ᵥ p) (e.trans i_k, j_s) := by
  rw [subMarginalSum_def]
  have hlhs :
      ∑ j_k ∈ Finset.univ.filter (fun j_k : Fin k → M ↦ (j_k ∘ e) = j_s),
          (restrictionMatrix n k eval *ᵥ p) (i_k, j_k) =
        ∑ j_k ∈ Finset.univ.filter (fun j_k : Fin k → M ↦ (j_k ∘ e) = j_s),
          ∑ f : S, if (fun r ↦ eval f (i_k r)) = j_k then p f else 0 :=
    Finset.sum_congr rfl fun j_k _ ↦ by rw [restrictionMatrix_mulVec, Finset.sum_filter]
  rw [hlhs, Finset.sum_comm, restrictionMatrix_mulVec, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- Summing a slice `(restrictionMatrix n k eval *ᵥ p) (i_k, ·)` over all box assignments
`j_k : Fin k → M` recovers the total mass `∑ f : S, p f`. -/
theorem sum_restrictionMatrix_mulVec_slice (n k : ℕ) {M S : Type*}
    [Fintype M] [DecidableEq M] [Fintype S] (eval : S → (Fin n → M))
    (p : S → ℝ) (i_k : Fin k ↪o Fin n) :
    ∑ j_k : Fin k → M, (restrictionMatrix n k eval *ᵥ p) (i_k, j_k) = ∑ f : S, p f := by
  simp_rw [restrictionMatrix_mulVec, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- Any family of probability distributions in the image of `restrictionMatrix n k eval` (on
`S → ℝ`) is compatible. -/
theorem isCompatibleFamily_of_mulVec_eq (n k : ℕ) {M S : Type*}
    [Fintype M] [DecidableEq M] [Fintype S] (eval : S → (Fin n → M))
    {q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ}
    (hq : ∀ i_k : Fin k ↪o Fin n, (fun j_k ↦ q (i_k, j_k)) ∈ stdSimplexSet (Fin k → M))
    (hp : ∃ p : S → ℝ, restrictionMatrix n k eval *ᵥ p = q) :
    IsCompatibleFamily n k q := by
  rcases hp with ⟨p, rfl⟩
  refine ⟨hq, fun s _ _ i_s i_k₁ i_k₂ e₁ e₂ h₁ h₂ j_s ↦ ?_⟩
  rw [subMarginalSum_restrictionMatrix_mulVec, subMarginalSum_restrictionMatrix_mulVec]
  have ht₁ : e₁.trans i_k₁ = i_s := DFunLike.coe_injective h₁
  have ht₂ : e₂.trans i_k₂ = i_s := DFunLike.coe_injective h₂
  rw [ht₁, ht₂]

/-- If a pointwise nonnegative family `q` is the image under `restrictionMatrix n k eval` of a
signed probability measure `p : S → ℝ` with `∑ f : S, p f = 1`, then `q` is a compatible family of
probability distributions. -/
theorem isCompatibleFamily_of_signedMeasure (n k : ℕ) {M S : Type*}
    [Fintype M] [DecidableEq M] [Fintype S] (eval : S → (Fin n → M))
    {q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ} (hq_nonneg : ∀ row, 0 ≤ q row)
    (hp : ∃ p : S → ℝ, (∑ f : S, p f = 1) ∧ restrictionMatrix n k eval *ᵥ p = q) :
    IsCompatibleFamily n k q := by
  rcases hp with ⟨p, hsum, rfl⟩
  refine isCompatibleFamily_of_mulVec_eq n k eval (fun i_k ↦ ?_) ⟨p, rfl⟩
  exact ⟨fun j_k ↦ hq_nonneg (i_k, j_k),
    (sum_restrictionMatrix_mulVec_slice n k eval p i_k).trans hsum⟩

/-- Necessity of compatibility: every observable family of probabilities is compatible. -/
theorem IsObservableFamily.isCompatibleFamily {n k : ℕ} {M S : Type*}
    [Fintype M] [DecidableEq M] [Fintype S] {eval : S → (Fin n → M)}
    {q : (Fin k ↪o Fin n) × (Fin k → M) → ℝ} (h : IsObservableFamily n k eval q) :
    IsCompatibleFamily n k q := by
  rcases h with ⟨p, hp, rfl⟩
  refine isCompatibleFamily_of_signedMeasure n k eval (fun ⟨i_k, j_k⟩ ↦ ?_) ⟨p, hp.2, rfl⟩
  rw [restrictionMatrix_mulVec]
  exact Finset.sum_nonneg fun f _ ↦ hp.1 f

end ObservableAndCompatible

/-! ### 5. Example 6.4: Compatible Non-Observable Family (`k = 2`, `n = 3`, `m = 2`) -/

section ExampleCompatibleNonObservable

/-- Explicit `2`-particle family of probabilities on `3` particles and `2` boxes assigning `1/12`
to `(A, A)`, `11/30` to `(A, B)` and `(B, A)`, and `11/60` to `(B, B)`. -/
noncomputable def ex64Family (row : (Fin 2 ↪o Fin 3) × (Fin 2 → Fin 2)) : ℝ :=
  match (row.2 0).val, (row.2 1).val with
  | 0, 0 => 1 / 12
  | 0, 1 => 11 / 30
  | 1, 0 => 11 / 30
  | _, _ => 11 / 60

theorem ex64Family_def (row : (Fin 2 ↪o Fin 3) × (Fin 2 → Fin 2)) :
    ex64Family row =
      match (row.2 0).val, (row.2 1).val with
      | 0, 0 => 1 / 12
      | 0, 1 => 11 / 30
      | 1, 0 => 11 / 30
      | _, _ => 11 / 60 := (rfl)

/-- The signed probability measure $p^* = (-6/60, 11/60, 11/60, 11/60, 11/60, 11/60, 11/60, 0)$
on `Fin 3 → Fin 2`. -/
noncomputable def ex64SignedMeasure (f : Fin 3 → Fin 2) : ℝ :=
  if f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 then -6 / 60
  else if f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 1 then 0
  else 11 / 60

theorem ex64SignedMeasure_def (f : Fin 3 → Fin 2) :
    ex64SignedMeasure f =
      if f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 then -6 / 60
      else if f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 1 then 0
      else 11 / 60 := (rfl)

/-- Alternating parity vector $(1, -1, -1, 1, -1, 1, 1, -1)$ generating the kernel of
`restrictionMatrix 3 2 id` on `Fin 3 → Fin 2`. -/
def ex64KernelVec (f : Fin 3 → Fin 2) : ℝ :=
  (-1 : ℝ) ^ ((f 0).val + (f 1).val + (f 2).val)

theorem ex64KernelVec_def (f : Fin 3 → Fin 2) :
    ex64KernelVec f = (-1 : ℝ) ^ ((f 0).val + (f 1).val + (f 2).val) := (rfl)

private lemma fin3_fin2_cases (f : Fin 3 → Fin 2) :
    f = ![0, 0, 0] ∨ f = ![0, 0, 1] ∨ f = ![0, 1, 0] ∨ f = ![0, 1, 1] ∨
      f = ![1, 0, 0] ∨ f = ![1, 0, 1] ∨ f = ![1, 1, 0] ∨ f = ![1, 1, 1] := by
  have h0 : f 0 = 0 ∨ f 0 = 1 := by omega
  have h1 : f 1 = 0 ∨ f 1 = 1 := by omega
  have h2 : f 2 = 0 ∨ f 2 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; funext r; fin_cases r <;> simp [h0, h1, h2]
  · right; left; funext r; fin_cases r <;> simp [h0, h1, h2]
  · right; right; left; funext r; fin_cases r <;> simp [h0, h1, h2]
  · right; right; right; left; funext r; fin_cases r <;> simp [h0, h1, h2]
  · right; right; right; right; left; funext r; fin_cases r <;> simp [h0, h1, h2]
  · right; right; right; right; right; left; funext r; fin_cases r <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; left; funext r; fin_cases r <;> simp [h0, h1, h2]
  · right; right; right; right; right; right; right; funext r; fin_cases r <;> simp [h0, h1, h2]

private lemma sum_fin3_fin2 (g : (Fin 3 → Fin 2) → ℝ) :
    ∑ f : Fin 3 → Fin 2, g f =
      g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 1, 0] + g ![0, 1, 1] +
        g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 1, 0] + g ![1, 1, 1] := by
  let e : Fin 8 ≃ (Fin 3 → Fin 2) :=
    { toFun := ![ ![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
                  ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1] ]
      invFun f := ⟨4 * (f 0).val + 2 * (f 1).val + (f 2).val, by
        have := (f 0).isLt; have := (f 1).isLt; have := (f 2).isLt; omega⟩
      left_inv i := by fin_cases i <;> rfl
      right_inv f := by
        rcases fin3_fin2_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (funext r; fin_cases r <;> rfl) }
  rw [← Fintype.sum_equiv e (fun i ↦ g (e i)) g (fun _ ↦ rfl), Fin.sum_univ_eight]
  simp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_assoc]

private lemma orderEmb_fin2_fin3_cases (i : Fin 2 ↪o Fin 3) :
    (i 0 = 0 ∧ i 1 = 1) ∨ (i 0 = 0 ∧ i 1 = 2) ∨ (i 0 = 1 ∧ i 1 = 2) := by
  have hlt : (i 0).val < (i 1).val := i.lt_iff_lt.mpr (by decide)
  have h0 := (i 0).isLt
  have h1 := (i 1).isLt
  have hv : ((i 0).val = 0 ∧ (i 1).val = 1) ∨ ((i 0).val = 0 ∧ (i 1).val = 2) ∨
      ((i 0).val = 1 ∧ (i 1).val = 2) := by omega
  rcases hv with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
  · exact Or.inr (Or.inl ⟨Fin.ext ha, Fin.ext hb⟩)
  · exact Or.inr (Or.inr ⟨Fin.ext ha, Fin.ext hb⟩)

private lemma fun_fin2_eq_iff {α : Type*} (f g : Fin 2 → α) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ funext fun r ↦ by
    fin_cases r <;> [exact h0; exact h1]⟩

/-- The signed measure `ex64SignedMeasure` has total mass `1`. -/
theorem sum_ex64SignedMeasure : ∑ f : Fin 3 → Fin 2, ex64SignedMeasure f = 1 := by
  rw [sum_fin3_fin2]
  norm_num [ex64SignedMeasure_def]

/-- `restrictionMatrix 3 2 id` maps `ex64SignedMeasure` to `ex64Family`. -/
theorem restrictionMatrix_mulVec_ex64SignedMeasure :
    restrictionMatrix 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2)) *ᵥ ex64SignedMeasure =
      ex64Family := by
  funext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, sum_fin3_fin2]
  simp only [restrictionMatrix_apply, id_eq, fun_fin2_eq_iff]
  have hj0 : j 0 = 0 ∨ j 0 = 1 := by omega
  have hj1 : j 1 = 0 ∨ j 1 = 1 := by omega
  rcases orderEmb_fin2_fin3_cases i with ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩ <;>
    rcases hj0 with hj0 | hj0 <;> rcases hj1 with hj1 | hj1 <;>
    simp only [hi0, hi1, hj0, hj1, ex64Family_def, ex64SignedMeasure_def] <;>
    norm_num

/-- Explicit `1`-particle marginals of `ex64Family`: `1/12 + 11/30` (`9/20`) on `A = 0` and
`11/30 + 11/60` (`11/20`) on `B = 1`, independent of `(i_2, e)`. -/
theorem subMarginalSum_ex64Family_one (i_2 : Fin 2 ↪o Fin 3) (e : Fin 1 ↪o Fin 2)
    (j_1 : Fin 1 → Fin 2) :
    subMarginalSum ex64Family i_2 e j_1 =
      if j_1 0 = 0 then 1 / 12 + 11 / 30 else 11 / 30 + 11 / 60 := by
  rw [subMarginalSum_def, Finset.sum_filter]
  let equiv2 : Fin 4 ≃ (Fin 2 → Fin 2) :=
    { toFun := ![ ![0, 0], ![0, 1], ![1, 0], ![1, 1] ]
      invFun f := ⟨2 * (f 0).val + (f 1).val, by have := (f 0).isLt; have := (f 1).isLt; omega⟩
      left_inv k := by fin_cases k <;> rfl
      right_inv f := by
        have h0 : f 0 = 0 ∨ f 0 = 1 := by omega
        have h1 : f 1 = 0 ∨ f 1 = 1 := by omega
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
          (funext r; fin_cases r <;> simp [h0, h1]) }
  rw [← Fintype.sum_equiv equiv2 _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
  have he : e 0 = 0 ∨ e 0 = 1 := by omega
  have hj : j_1 0 = 0 ∨ j_1 0 = 1 := by omega
  have hcond : ∀ f : Fin 2 → Fin 2, ((f ∘ e) = j_1) ↔ f (e 0) = j_1 0 := fun f ↦
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun r ↦ by rw [Fin.eq_zero r]; exact h⟩
  simp_rw [hcond]
  rcases he with he | he <;> rcases hj with hj | hj <;>
    simp only [equiv2, Equiv.coe_fn_mk, he, hj, ex64Family_def] <;>
    norm_num

/-- `ex64Family` is a compatible family of probabilities. -/
theorem isCompatibleFamily_ex64Family : IsCompatibleFamily 3 2 ex64Family := by
  refine isCompatibleFamily_of_signedMeasure 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2))
    (fun ⟨_, j⟩ ↦ ?_)
    ⟨ex64SignedMeasure, sum_ex64SignedMeasure, restrictionMatrix_mulVec_ex64SignedMeasure⟩
  have hj0 : j 0 = 0 ∨ j 0 = 1 := by omega
  have hj1 : j 1 = 0 ∨ j 1 = 1 := by omega
  rcases hj0 with hj0 | hj0 <;> rcases hj1 with hj1 | hj1 <;>
    simp only [ex64Family_def, hj0, hj1] <;> norm_num

private lemma ex64KernelVec_mem_ker :
    ex64KernelVec ∈
      LinearMap.ker (restrictionMatrix 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2))).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  funext ⟨i, j⟩
  rw [Matrix.mulVec, dotProduct, sum_fin3_fin2]
  simp only [restrictionMatrix_apply, id_eq, fun_fin2_eq_iff]
  have hj0 : j 0 = 0 ∨ j 0 = 1 := by omega
  have hj1 : j 1 = 0 ∨ j 1 = 1 := by omega
  rcases orderEmb_fin2_fin3_cases i with ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩ | ⟨hi0, hi1⟩ <;>
    rcases hj0 with hj0 | hj0 <;> rcases hj1 with hj1 | hj1 <;>
    simp only [hi0, hi1, hj0, hj1, ex64KernelVec_def] <;>
    norm_num

/-- Explicit kernel characterization for `restrictionMatrix 3 2 id` on `Fin 3 → Fin 2`:
`ker M^2 = ℝ ∙ (1, -1, -1, 1, -1, 1, 1, -1)`. -/
theorem ker_restrictionMatrix_three_two_eq_span :
    LinearMap.ker (restrictionMatrix 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2))).mulVecLin =
      ℝ ∙ ex64KernelVec := by
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    let i01 : Fin 2 ↪o Fin 3 :=
      OrderEmbedding.ofMapLEIff ![0, 1] fun a b ↦ by fin_cases a <;> fin_cases b <;> decide
    let i02 : Fin 2 ↪o Fin 3 :=
      OrderEmbedding.ofMapLEIff ![0, 2] fun a b ↦ by fin_cases a <;> fin_cases b <;> decide
    let i12 : Fin 2 ↪o Fin 3 :=
      OrderEmbedding.ofMapLEIff ![1, 2] fun a b ↦ by fin_cases a <;> fin_cases b <;> decide
    have hrow : ∀ (i : Fin 2 ↪o Fin 3) (a b : Fin 2),
        (∑ f : Fin 3 → Fin 2,
          (if f (i 0) = a ∧ f (i 1) = b then (1 : ℝ) else 0) * w f) = 0 := fun i a b ↦ by
      have h := congrFun hw (i, ![a, b])
      rw [Matrix.mulVec, dotProduct] at h
      simpa only [restrictionMatrix_apply, id_eq, fun_fin2_eq_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply] using h
    have r1 := hrow i01 0 0
    have r2 := hrow i02 0 0
    have r3 := hrow i12 0 0
    have r4 := hrow i01 0 1
    have r5 := hrow i12 0 1
    have r6 := hrow i12 1 0
    have r7 := hrow i01 1 1
    rw [sum_fin3_fin2] at r1 r2 r3 r4 r5 r6 r7
    simp only [i01, i02, i12, OrderEmbedding.coe_ofMapLEIff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, and_self, ↓reduceIte, zero_ne_one,
      one_ne_zero, and_false, false_and, one_mul, zero_mul, add_zero,
      zero_add] at r1 r2 r3 r4 r5 r6 r7
    rw [Submodule.mem_span_singleton]
    refine ⟨w ![0, 0, 0], funext fun f ↦ ?_⟩
    rcases fin3_fin2_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul, ex64KernelVec_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero, Fin.val_one] <;>
      norm_num <;> linarith
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ex64KernelVec_mem_ker

/-- The kernel of `restrictionMatrix 3 2 id` on `Fin 3 → Fin 2` has real dimension `1`. -/
theorem finrank_ker_restrictionMatrix_three_two :
    Module.finrank ℝ
      (LinearMap.ker (restrictionMatrix 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2))).mulVecLin) =
      1 := by
  rw [ker_restrictionMatrix_three_two_eq_span]
  refine finrank_span_singleton fun h ↦ ?_
  have h0 : ex64KernelVec ![0, 0, 0] = 0 := congrFun h ![0, 0, 0]
  norm_num [ex64KernelVec_def] at h0

/-- First and last coordinate values `(p^* + α • v)_1 = -6/60 + α` and `(p^* + α • v)_8 = -α`
along the fiber `ex64SignedMeasure + ℝ ∙ ex64KernelVec`. -/
theorem ex64SignedMeasure_add_smul_endpoints (α : ℝ) :
    (ex64SignedMeasure + α • ex64KernelVec) ![0, 0, 0] = -6 / 60 + α ∧
      (ex64SignedMeasure + α • ex64KernelVec) ![1, 1, 1] = -α := by
  constructor <;> norm_num [ex64SignedMeasure_def, ex64KernelVec_def]

/-- Empty simplex intersection $(p^* + \ker M^2) \cap \Delta = \emptyset$ for
`ex64SignedMeasure`. -/
theorem solutionSet_ex64SignedMeasure_eq_empty :
    solutionSet 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2)) ex64SignedMeasure = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq
  rw [solutionSet_def, ker_restrictionMatrix_three_two_eq_span, Set.mem_inter_iff,
    Set.mem_vadd_set] at hq
  rcases hq with ⟨⟨w, hw, rfl⟩, hsimp⟩
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨α, rfl⟩
  rw [vadd_eq_add] at hsimp
  have h000 := hsimp.1 ![0, 0, 0]
  have h111 := hsimp.1 ![1, 1, 1]
  have hend := ex64SignedMeasure_add_smul_endpoints α
  rw [hend.1] at h000
  rw [hend.2] at h111
  linarith

/-- `ex64Family` is not observable: no probability distribution on `Fin 3 → Fin 2` maps to
`ex64Family` under `restrictionMatrix 3 2 id`. -/
theorem not_isObservableFamily_ex64Family :
    ¬ IsObservableFamily 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2)) ex64Family := by
  rintro ⟨p, hp, hmul⟩
  have hmem : p ∈ solutionSet 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2)) ex64SignedMeasure :=
    (mem_solutionSet_iff 3 2 id ex64SignedMeasure p).mpr
      ⟨hp, hmul.trans restrictionMatrix_mulVec_ex64SignedMeasure.symm⟩
  rw [solutionSet_ex64SignedMeasure_eq_empty] at hmem
  exact hmem

/-- Compatibility is necessary for observability, but strictly weaker (witnessed by `ex64Family` at
`k = 2, n = 3, m = 2`). -/
theorem exists_compatible_not_observable :
    (∀ q : (Fin 2 ↪o Fin 3) × (Fin 2 → Fin 2) → ℝ,
        IsObservableFamily 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2)) q →
          IsCompatibleFamily 3 2 q) ∧
      ∃ q : (Fin 2 ↪o Fin 3) × (Fin 2 → Fin 2) → ℝ,
        IsCompatibleFamily 3 2 q ∧
          ¬ IsObservableFamily 3 2 (id : (Fin 3 → Fin 2) → (Fin 3 → Fin 2)) q :=
  ⟨fun _ h ↦ h.isCompatibleFamily,
    ex64Family, isCompatibleFamily_ex64Family, not_isObservableFamily_ex64Family⟩

end ExampleCompatibleNonObservable

end Papers.arxiv_2305_11249
