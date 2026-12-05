module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2310_02856.SpectralLowEnergy

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Index-Polymorphic `ℓ²(ι)` Lattice Operator Infrastructure and Perturbation Bridges

This module provides index-polymorphic Hilbert-space operator constructions on
`ℓ²(ι) = lp (fun _ : ι ↦ ℂ) 2` and self-adjoint perturbation helpers in Lean under standard Lean
axioms, shared across the single-particle lattice (Section 3), many-body lattice (Section 4), and
canonical thermal locality (Appendix A) developments of `arXiv:2310.02856v1`.

## Main declarations

* **Orthonormal site kets**: `lpKet`, `lpKet_apply`, `inner_lpKet_left`, `inner_lpKet_right`,
  `norm_lpKet`, `orthonormal_lpKet`, `dense_span_lpKet`.
* **Bounded real diagonal multipliers**: `lpBoundedDiag`, `lpBoundedDiag_apply`,
  `isSelfAdjoint_lpBoundedDiag`, `isPositive_lpBoundedDiag`, `re_inner_lpBoundedDiag_bounds`,
  `norm_inner_lpBoundedDiag_le_sqrt`.
* **Unitary permutation shifts**: `lpShiftEquiv`, `lpShiftEquiv_apply`, `norm_lpShiftEquiv_apply`,
  `adjoint_lpShiftEquiv`.
* **Maximal unbounded real diagonal operators**: `lpRealDiag`, `lpKet_mem_lpRealDiag_domain`,
  `dense_lpRealDiag_domain`, `isSelfAdjoint_lpRealDiag`, `isClosed_lpRealDiag`,
  `re_inner_lpRealDiag_eq_tsum`, `isNonnegative_lpRealDiag`.
* **Ehrenfest and normal-operator moment bridges**: `timeEvolution_toPMap_top_eq_exp`,
  `timeEvolution_mem_lpRealDiag_domain`, `hasDerivAt_inner_timeEvolution_lpRealDiag`,
  `re_inner_normal_pow_sub_le_of_mul_le`.
* **Bounded-plus-unbounded self-adjoint perturbation and spectral tail bound**:
  `boundedAddUnbounded`, `isSelfAdjoint_boundedAddUnbounded`,
  `isNonnegative_boundedAddUnbounded`, `re_inner_boundedAddUnbounded_ge`,
  `norm_sq_sub_lowEnergyProj_le`.

## Source correspondence

Supports Sections 3–4 (`\label{sec:lattice}`, lines 370–650) and Appendix A (lines 665–762) of
`main.tex` (`arXiv:2310.02856v1`).

## Formalization Notes

None.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Reusable `ℓ²(ι)` Operator Infrastructure and Ehrenfest Bridge -/

section LpInfrastructure

private lemma ennreal_two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma ennreal_two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private lemma memℓp_two_iff_summable_norm_sq {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable fun n : ι ↦ ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff ennreal_two_toReal_pos]
  exact summable_congr fun n ↦ by rw [ennreal_two_toReal, Real.rpow_two]

private lemma lp_norm_sq_eq_tsum {ι : Type*} (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    ‖ψ‖ ^ 2 = ∑' n : ι, ‖ψ n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum ennreal_two_toReal_pos ψ
  rw [ennreal_two_toReal, Real.rpow_two] at h
  exact h.trans (tsum_congr fun n ↦ by rw [Real.rpow_two])

/-- Standard orthonormal basis ket `|n⟩` in `ℓ²(ι) = lp (fun _ : ι ↦ ℂ) 2`, supported at index `n`
with amplitude `1`. -/
def lpKet (ι : Type*) (n : ι) : lp (fun _ : ι ↦ ℂ) 2 :=
  have : DecidableEq ι := Classical.decEq ι
  lp.single 2 n (1 : ℂ)

/-- Identification of `lpKet ι n` with `lp.single 2 n (1 : ℂ)` when `DecidableEq ι` is present. -/
theorem lpKet_eq_single {ι : Type*} [DecidableEq ι] (n : ι) :
    lpKet ι n = lp.single 2 n (1 : ℂ) := by
  ext m
  dsimp [lpKet]
  simp only [Pi.single_apply]
  congr 1

/-- Coordinate evaluation of the basis ket `lpKet ι n`. -/
@[simp]
theorem lpKet_apply {ι : Type*} [DecidableEq ι] (n m : ι) :
    lpKet ι n m = if m = n then (1 : ℂ) else 0 := by
  rw [lpKet_eq_single, lp.single_apply, Pi.single_apply]

/-- Diagonal coordinate evaluation `lpKet ι n n = 1`. -/
theorem lpKet_apply_self (ι : Type*) (n : ι) : lpKet ι n n = 1 := by
  classical simp

/-- Off-diagonal coordinate evaluation `lpKet ι n m = 0` for `m ≠ n`. -/
theorem lpKet_apply_ne {ι : Type*} {n m : ι} (h : m ≠ n) : lpKet ι n m = 0 := by
  classical simp [h]

/-- Left inner product against a basis ket extracts the `n`-th coordinate: `⟪|n⟩, ψ⟫ = ψ n`. -/
@[simp]
theorem inner_lpKet_left {ι : Type*} (n : ι) (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    ⟪lpKet ι n, ψ⟫_ℂ = ψ n := by
  classical
  rw [lpKet_eq_single, lp.inner_single_left]
  simp

/-- Right inner product against a basis ket extracts the conjugated coordinate:
`⟪ψ, |n⟩⟫ = conj (ψ n)`. -/
@[simp]
theorem inner_lpKet_right {ι : Type*} (n : ι) (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    ⟪ψ, lpKet ι n⟫_ℂ = conj (ψ n) := by
  rw [← inner_conj_symm, inner_lpKet_left]

/-- Inner product of two basis kets is the Kronecker delta. -/
theorem inner_lpKet_lpKet {ι : Type*} [DecidableEq ι] (n m : ι) :
    ⟪lpKet ι n, lpKet ι m⟫_ℂ = if n = m then 1 else 0 := by
  rw [inner_lpKet_left, lpKet_apply]

/-- Every basis ket `lpKet ι n` has unit norm. -/
@[simp]
theorem norm_lpKet (ι : Type*) (n : ι) : ‖lpKet ι n‖ = 1 := by
  classical
  rw [lpKet_eq_single,
    lp.norm_single (E := fun _ : ι ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2) n (1 : ℂ), norm_one]

/-- Every basis ket `lpKet ι n` is nonzero. -/
theorem lpKet_ne_zero (ι : Type*) (n : ι) : lpKet ι n ≠ 0 := by
  intro h
  have hn := norm_lpKet ι n
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- The family `lpKet ι` of site kets is orthonormal in `ℓ²(ι)`. -/
theorem orthonormal_lpKet (ι : Type*) : Orthonormal ℂ (lpKet ι) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  exact inner_lpKet_lpKet i j

/-- Unconditional expansion `ψ = ∑' n, ψ n • |n⟩` of any state `ψ` in `ℓ²(ι)`. -/
theorem hasSum_lpKet {ι : Type*} (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    HasSum (fun n : ι ↦ (ψ n) • lpKet ι n) ψ := by
  classical
  refine (lp.hasSum_single (p := 2) (by norm_num) ψ).congr_fun fun n ↦ ?_
  rw [lpKet_eq_single, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The `ℂ`-linear span of the basis kets `lpKet ι` is dense in `ℓ²(ι)`. -/
theorem dense_span_lpKet (ι : Type*) :
    Dense ((Submodule.span ℂ (Set.range (lpKet ι)) : Submodule ℂ (lp (fun _ : ι ↦ ℂ) 2)) :
      Set (lp (fun _ : ι ↦ ℂ) 2)) := by
  intro ψ
  refine mem_closure_of_tendsto (hasSum_lpKet ψ) (Eventually.of_forall fun s ↦ ?_)
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Bounded real-valued diagonal multiplication operator `(ψ ↦ (n ↦ f n * ψ n))` on `ℓ²(ι)` for a
profile `f : ι → ℝ` satisfying `0 ≤ a ≤ f n ≤ b`. -/
def lpBoundedDiag {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n : ι ↦ (f n : ℂ) * ψ n, by
        change Memℓp (E := fun _ : ι ↦ ℂ) (fun n : ι ↦ (f n : ℂ) * ψ n) 2
        refine Memℓp.mono (g := fun n ↦ max b 0 * ‖ψ n‖)
          ((lp.memℓp ψ).norm.const_smul (max b 0)) fun n ↦ ?_
        have hfn0 : 0 ≤ f n := ha.trans (hfa n)
        have hfnb : f n ≤ max b 0 := (hfb n).trans (le_max_left b 0)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfn0]
        exact mul_le_mul_of_nonneg_right hfnb (norm_nonneg _)⟩
      map_add' := fun ψ φ ↦ by ext n; exact mul_add (f n : ℂ) (ψ n) (φ n)
      map_smul' := fun c ψ ↦ by ext n; exact mul_left_comm (f n : ℂ) c (ψ n) }
    (max b 0)
    (fun ψ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖(⟨fun n : ι ↦ (f n : ℂ) * ψ n, _⟩ : lp (fun _ : ι ↦ ℂ) 2)‖
          ≤ ‖((max b 0 : ℝ) : ℂ) • ψ‖ := by
            refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_
            have hfn0 : 0 ≤ f n := ha.trans (hfa n)
            have hfnb : f n ≤ max b 0 := (hfb n).trans (le_max_left b 0)
            simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hfn0, Real.norm_of_nonneg (le_max_right b 0)]
            exact mul_le_mul_of_nonneg_right hfnb (norm_nonneg _)
        _ = max b 0 * ‖ψ‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_max_right b 0)])

/-- Pointwise coordinate action of `lpBoundedDiag`. -/
@[simp]
theorem lpBoundedDiag_apply {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (ψ : lp (fun _ : ι ↦ ℂ) 2) (n : ι) :
    lpBoundedDiag f ha hfa hfb ψ n = (f n : ℂ) * ψ n := (rfl)

/-- Action of `lpBoundedDiag` on a basis ket `lpKet ι n`. -/
theorem lpBoundedDiag_lpKet {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (n : ι) :
    lpBoundedDiag f ha hfa hfb (lpKet ι n) = (f n : ℂ) • lpKet ι n := by
  classical
  ext m
  simp only [lpBoundedDiag_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpKet_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- The Hilbert-space adjoint of `lpBoundedDiag` is itself. -/
@[simp]
theorem adjoint_lpBoundedDiag {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    ContinuousLinearMap.adjoint (lpBoundedDiag f ha hfa hfb) = lpBoundedDiag f ha hfa hfb := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_right ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [lpBoundedDiag_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- `lpBoundedDiag` is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_lpBoundedDiag {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    IsSelfAdjoint (lpBoundedDiag f ha hfa hfb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  exact adjoint_lpBoundedDiag f ha hfa hfb

/-- Series formula for the quadratic form of `lpBoundedDiag`. -/
theorem re_inner_lpBoundedDiag_eq_tsum {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    (⟪ψ, lpBoundedDiag f ha hfa hfb ψ⟫_ℂ).re = ∑' n : ι, f n * ‖ψ n‖ ^ 2 := by
  have hsum := Complex.reCLM.hasSum
    (lp.hasSum_inner (𝕜 := ℂ) ψ (lpBoundedDiag f ha hfa hfb ψ))
  refine hsum.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  simp only [Complex.reCLM_apply, RCLike.inner_apply, lpBoundedDiag_apply]
  have hsq : conj (ψ n) * ψ n = ((‖ψ n‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.star_def] using Complex.conj_mul' (ψ n)
  calc ((f n : ℂ) * ψ n * conj (ψ n)).re
      = ((f n : ℂ) * (conj (ψ n) * ψ n)).re := by ring_nf
    _ = (((f n * ‖ψ n‖ ^ 2 : ℝ) : ℂ)).re := by rw [hsq, Complex.ofReal_mul]
    _ = f n * ‖ψ n‖ ^ 2 := Complex.ofReal_re _

/-- `lpBoundedDiag` is a positive operator on `ℓ²(ι)`. -/
theorem isPositive_lpBoundedDiag {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) :
    (lpBoundedDiag f ha hfa hfb).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨isSelfAdjoint_lpBoundedDiag f ha hfa hfb, fun ψ ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm, RCLike.re_to_complex,
    re_inner_lpBoundedDiag_eq_tsum]
  exact tsum_nonneg fun n ↦ mul_nonneg (ha.trans (hfa n)) (sq_nonneg _)

/-- Two-sided quadratic-form sandwich `a * ‖ψ‖ ^ 2 ≤ Re ⟪ψ, F ψ⟫ ≤ b * ‖ψ‖ ^ 2` for
`F = lpBoundedDiag f ha hfa hfb`. -/
theorem re_inner_lpBoundedDiag_bounds {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    a * ‖ψ‖ ^ 2 ≤ (⟪ψ, lpBoundedDiag f ha hfa hfb ψ⟫_ℂ).re ∧
      (⟪ψ, lpBoundedDiag f ha hfa hfb ψ⟫_ℂ).re ≤ b * ‖ψ‖ ^ 2 := by
  have hsum_norm : Summable (fun n : ι ↦ ‖ψ n‖ ^ 2) :=
    memℓp_two_iff_summable_norm_sq.mp (lp.memℓp ψ)
  have hsum_f : Summable (fun n : ι ↦ f n * ‖ψ n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (ha.trans (hfa n)) (sq_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right ((hfb n).trans (le_max_left b 0)) (sq_nonneg _))
      (hsum_norm.mul_left (max b 0))
  rw [re_inner_lpBoundedDiag_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
  exact ⟨(hsum_norm.mul_left a).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_right (hfa n) (sq_nonneg _)) hsum_f,
    hsum_f.tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_right (hfb n) (sq_nonneg _)) (hsum_norm.mul_left b)⟩

/-- Positive square-root Cauchy-Schwarz inequality for `F = lpBoundedDiag f ha hfa hfb`:
`‖⟪u, F w⟫_ℂ‖ ≤ √(Re ⟪u, F u⟫ * Re ⟪w, F w⟫)`. -/
theorem norm_inner_lpBoundedDiag_le_sqrt {ι : Type*} (f : ι → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (u w : lp (fun _ : ι ↦ ℂ) 2) :
    ‖⟪u, lpBoundedDiag f ha hfa hfb w⟫_ℂ‖ ≤
      Real.sqrt ((⟪u, lpBoundedDiag f ha hfa hfb u⟫_ℂ).re *
        (⟪w, lpBoundedDiag f ha hfa hfb w⟫_ℂ).re) := by
  let S := lpBoundedDiag (fun n : ι ↦ Real.sqrt (f n)) le_rfl
    (fun n ↦ Real.sqrt_nonneg (f n)) (fun n ↦ Real.sqrt_le_sqrt (hfb n))
  have hS_sq (v : lp (fun _ : ι ↦ ℂ) 2) : S (S v) = lpBoundedDiag f ha hfa hfb v := by
    ext n; simp only [S, lpBoundedDiag_apply, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (ha.trans (hfa n))]
  have hS_inner (v₁ v₂ : lp (fun _ : ι ↦ ℂ) 2) :
      ⟪v₁, lpBoundedDiag f ha hfa hfb v₂⟫_ℂ = ⟪S v₁, S v₂⟫_ℂ := by
    rw [← hS_sq v₂, ← ContinuousLinearMap.adjoint_inner_left, adjoint_lpBoundedDiag]
  have hS_re (v : lp (fun _ : ι ↦ ℂ) 2) :
      (⟪v, lpBoundedDiag f ha hfa hfb v⟫_ℂ).re = ‖S v‖ ^ 2 := by
    rw [hS_inner, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hS_inner u w, hS_re u, hS_re w, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact norm_inner_le_norm (S u) (S w)

private lemma memℓp_shift {ι : Type*} (e : ι ≃ ι) (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    Memℓp (E := fun _ : ι ↦ ℂ) (fun n : ι ↦ ψ (e n)) 2 :=
  memℓp_two_iff_summable_norm_sq.mpr
    (e.summable_iff.mpr (memℓp_two_iff_summable_norm_sq.mp (lp.memℓp ψ)))

/-- Unitary coordinate-permutation operator `ψ ↦ (n ↦ ψ (e n))` on `ℓ²(ι)` induced by an
equivalence `e : ι ≃ ι`. -/
def lpShiftEquiv {ι : Type*} (e : ι ≃ ι) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun n : ι ↦ ψ (e n), memℓp_shift e ψ⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun ψ ↦ by
      change ‖(⟨fun n : ι ↦ ψ (e n), memℓp_shift e ψ⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ≤ 1 * ‖ψ‖
      have hsq : ‖(⟨fun n : ι ↦ ψ (e n), memℓp_shift e ψ⟩ : lp (fun _ : ι ↦ ℂ) 2)‖ ^ 2 =
          ‖ψ‖ ^ 2 := by
        rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
        exact e.tsum_eq fun n ↦ ‖ψ n‖ ^ 2
      rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg ψ)).mp hsq, one_mul])

/-- Pointwise coordinate evaluation of `lpShiftEquiv e`. -/
@[simp]
theorem lpShiftEquiv_apply {ι : Type*} (e : ι ≃ ι) (ψ : lp (fun _ : ι ↦ ℂ) 2) (n : ι) :
    lpShiftEquiv e ψ n = ψ (e n) := (rfl)

/-- Action of `lpShiftEquiv e` on a basis ket `lpKet ι n`. -/
theorem lpShiftEquiv_lpKet {ι : Type*} (e : ι ≃ ι) (n : ι) :
    lpShiftEquiv e (lpKet ι n) = lpKet ι (e.symm n) := by
  classical
  ext m
  simp only [lpShiftEquiv_apply, lpKet_apply]
  rw [show (e m = n) = (m = e.symm n) from propext e.eq_symm_apply.symm]

/-- `lpShiftEquiv e` is an isometry on `ℓ²(ι)`. -/
@[simp]
theorem norm_lpShiftEquiv_apply {ι : Type*} (e : ι ≃ ι) (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    ‖lpShiftEquiv e ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
  exact e.tsum_eq fun n ↦ ‖ψ n‖ ^ 2

/-- `lpShiftEquiv e` preserves inner products. -/
theorem inner_lpShiftEquiv_apply {ι : Type*} (e : ι ≃ ι) (ψ φ : lp (fun _ : ι ↦ ℂ) 2) :
    ⟪lpShiftEquiv e ψ, lpShiftEquiv e φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact e.tsum_eq fun n ↦ ⟪ψ n, φ n⟫_ℂ

/-- At `Equiv.refl ι`, `lpShiftEquiv` is the identity operator. -/
@[simp]
theorem lpShiftEquiv_refl (ι : Type*) :
    lpShiftEquiv (Equiv.refl ι) = ContinuousLinearMap.id ℂ (lp (fun _ : ι ↦ ℂ) 2) := by
  ext ψ n; rfl

/-- Contravariant composition law:
`(lpShiftEquiv e₁).comp (lpShiftEquiv e₂) = lpShiftEquiv (e₁.trans e₂)`. -/
theorem lpShiftEquiv_comp_lpShiftEquiv {ι : Type*} (e₁ e₂ : ι ≃ ι) :
    (lpShiftEquiv e₁).comp (lpShiftEquiv e₂) = lpShiftEquiv (e₁.trans e₂) := by
  ext ψ n; rfl

/-- Right inverse law `(lpShiftEquiv e).comp (lpShiftEquiv e.symm) = id`. -/
@[simp]
theorem lpShiftEquiv_comp_symm {ι : Type*} (e : ι ≃ ι) :
    (lpShiftEquiv e).comp (lpShiftEquiv e.symm) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ι ↦ ℂ) 2) := by
  rw [lpShiftEquiv_comp_lpShiftEquiv, Equiv.self_trans_symm, lpShiftEquiv_refl]

/-- Left inverse law `(lpShiftEquiv e.symm).comp (lpShiftEquiv e) = id`. -/
@[simp]
theorem lpShiftEquiv_symm_comp {ι : Type*} (e : ι ≃ ι) :
    (lpShiftEquiv e.symm).comp (lpShiftEquiv e) =
      ContinuousLinearMap.id ℂ (lp (fun _ : ι ↦ ℂ) 2) := by
  rw [lpShiftEquiv_comp_lpShiftEquiv, Equiv.symm_trans_self, lpShiftEquiv_refl]

/-- `lpShiftEquiv e` commutes with `lpShiftEquiv e.symm`. -/
theorem commute_lpShiftEquiv_symm {ι : Type*} (e : ι ≃ ι) :
    Commute (lpShiftEquiv e) (lpShiftEquiv e.symm) := by
  change (lpShiftEquiv e).comp (lpShiftEquiv e.symm) =
    (lpShiftEquiv e.symm).comp (lpShiftEquiv e)
  rw [lpShiftEquiv_comp_symm, lpShiftEquiv_symm_comp]

/-- The Hilbert-space adjoint of `lpShiftEquiv e` is `lpShiftEquiv e.symm`. -/
@[simp]
theorem adjoint_lpShiftEquiv {ι : Type*} (e : ι ≃ ι) :
    ContinuousLinearMap.adjoint (lpShiftEquiv e) = lpShiftEquiv e.symm := by
  refine ContinuousLinearMap.ext fun ψ ↦ ext_inner_right ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left,
    ← inner_lpShiftEquiv_apply e (lpShiftEquiv e.symm ψ) φ]
  have h : lpShiftEquiv e (lpShiftEquiv e.symm ψ) = ψ :=
    congrArg (fun T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 ↦ T ψ)
      (lpShiftEquiv_comp_symm e)
  rw [h]

/-- Maximal unbounded real diagonal multiplication operator `ψ ↦ (n ↦ g n * ψ n)` on `ℓ²(ι)` with
domain `{ψ | Memℓp (fun n ↦ (g n : ℂ) * ψ n) 2}`. -/
def lpRealDiag {ι : Type*} (g : ι → ℝ) :
    lp (fun _ : ι ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  domain :=
    { carrier := {ψ : lp (fun _ : ι ↦ ℂ) 2 | Memℓp (fun n : ι ↦ (g n : ℂ) * ψ n) 2}
      zero_mem' := (zero_memℓp (α := ι) (E := fun _ ↦ ℂ) (p := 2)).mono' fun n ↦ by simp
      add_mem' := fun {u v} hu hv ↦
        (hu.add hv).mono' fun n ↦ le_of_eq (by simp [mul_add])
      smul_mem' := fun c {u} hu ↦ by
        refine (hu.const_smul c).mono' fun n ↦ le_of_eq ?_
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm] }
  toFun :=
    { toFun := fun ψ ↦ ⟨fun n : ι ↦ (g n : ℂ) * ψ.1 n, ψ.2⟩
      map_add' := fun u v ↦ by ext n; exact mul_add (g n : ℂ) (u.1 n) (v.1 n)
      map_smul' := fun c u ↦ by ext n; exact mul_left_comm (g n : ℂ) c (u.1 n) }

/-- Domain membership criterion for `lpRealDiag g`. -/
theorem mem_lpRealDiag_domain_iff {ι : Type*} (g : ι → ℝ) (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    ψ ∈ (lpRealDiag g).domain ↔ Memℓp (fun n : ι ↦ (g n : ℂ) * ψ n) 2 :=
  Iff.rfl

/-- Pointwise coordinate action of `lpRealDiag g` on its domain. -/
@[simp]
theorem lpRealDiag_apply {ι : Type*} (g : ι → ℝ) (ψ : (lpRealDiag g).domain) (n : ι) :
    lpRealDiag g ψ n = (g n : ℂ) * (ψ : lp (fun _ : ι ↦ ℂ) 2) n := (rfl)

/-- Every basis ket `lpKet ι n` belongs to `(lpRealDiag g).domain`. -/
theorem lpKet_mem_lpRealDiag_domain {ι : Type*} (g : ι → ℝ) (n : ι) :
    lpKet ι n ∈ (lpRealDiag g).domain := by
  classical
  rw [mem_lpRealDiag_domain_iff]
  refine (memℓp_zero ?_).of_exponent_ge zero_le_two
  refine (Set.finite_singleton n).subset fun m hm ↦ ?_
  rw [Set.mem_ofPred_eq] at hm
  by_contra hmn
  exact hm (by rw [lpKet_apply_ne hmn, mul_zero])

/-- Eigenket equation `lpRealDiag g |n⟩ = g n • |n⟩`. -/
theorem lpRealDiag_lpKet {ι : Type*} (g : ι → ℝ) (n : ι) :
    lpRealDiag g ⟨lpKet ι n, lpKet_mem_lpRealDiag_domain g n⟩ = (g n : ℂ) • lpKet ι n := by
  classical
  ext m
  simp only [lpRealDiag_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpKet_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- The domain of `lpRealDiag g` is dense in `ℓ²(ι)`. -/
theorem dense_lpRealDiag_domain {ι : Type*} (g : ι → ℝ) :
    Dense ((lpRealDiag g).domain : Set (lp (fun _ : ι ↦ ℂ) 2)) := by
  refine Dense.mono ?_ (dense_span_lpKet ι)
  change Submodule.span ℂ (Set.range (lpKet ι)) ≤ (lpRealDiag g).domain
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact lpKet_mem_lpRealDiag_domain g n

/-- `lpRealDiag g` is formally self-adjoint (symmetric) on its domain. -/
theorem isFormalAdjoint_lpRealDiag {ι : Type*} (g : ι → ℝ) :
    (lpRealDiag g).IsFormalAdjoint (lpRealDiag g) := by
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [lpRealDiag_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- The maximal real diagonal operator `lpRealDiag g` is self-adjoint on `ℓ²(ι)`. -/
theorem isSelfAdjoint_lpRealDiag {ι : Type*} (g : ι → ℝ) :
    IsSelfAdjoint (lpRealDiag g) := by
  have hdense := dense_lpRealDiag_domain g
  have hle : lpRealDiag g ≤ (lpRealDiag g)† :=
    (isFormalAdjoint_lpRealDiag g).le_adjoint hdense
  have hsub : ∀ y : lp (fun _ : ι ↦ ℂ) 2,
      y ∈ ((lpRealDiag g)†).domain → y ∈ (lpRealDiag g).domain := by
    intro y hy
    let k : lp (fun _ : ι ↦ ℂ) 2 := (lpRealDiag g)† ⟨y, hy⟩
    have hk_coord (n : ι) : k n = (g n : ℂ) * y n := by
      have hpair := LinearPMap.adjoint_isFormalAdjoint hdense ⟨y, hy⟩
        ⟨lpKet ι n, lpKet_mem_lpRealDiag_domain g n⟩
      change ⟪k, lpKet ι n⟫_ℂ = ⟪y, lpRealDiag g ⟨lpKet ι n, _⟩⟫_ℂ at hpair
      rw [inner_lpKet_right, lpRealDiag_lpKet, inner_smul_right, inner_lpKet_right,
        ← Complex.conj_ofReal, ← map_mul] at hpair
      exact star_injective hpair
    rw [mem_lpRealDiag_domain_iff]
    exact (lp.memℓp k).mono' fun n ↦ le_of_eq (congrArg norm (hk_coord n).symm)
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hsub)).symm

/-- Every `lpRealDiag g` is a closed operator on `ℓ²(ι)`. -/
theorem isClosed_lpRealDiag {ι : Type*} (g : ι → ℝ) :
    (lpRealDiag g).IsClosed :=
  (isSelfAdjoint_lpRealDiag g).isClosed

/-- Series formula for the quadratic form of `lpRealDiag g` on its domain. -/
theorem re_inner_lpRealDiag_eq_tsum {ι : Type*} (g : ι → ℝ) (u : (lpRealDiag g).domain) :
    (⟪(u : lp (fun _ : ι ↦ ℂ) 2), lpRealDiag g u⟫_ℂ).re =
      ∑' n : ι, g n * ‖(u : lp (fun _ : ι ↦ ℂ) 2) n‖ ^ 2 := by
  have hsum := Complex.reCLM.hasSum
    (lp.hasSum_inner (𝕜 := ℂ) (u : lp (fun _ : ι ↦ ℂ) 2) (lpRealDiag g u))
  refine hsum.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  simp only [Complex.reCLM_apply, RCLike.inner_apply, lpRealDiag_apply]
  have hsq : conj ((u : lp (fun _ : ι ↦ ℂ) 2) n) * (u : lp (fun _ : ι ↦ ℂ) 2) n =
      ((‖(u : lp (fun _ : ι ↦ ℂ) 2) n‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.star_def] using Complex.conj_mul' ((u : lp (fun _ : ι ↦ ℂ) 2) n)
  calc ((g n : ℂ) * (u : lp (fun _ : ι ↦ ℂ) 2) n * conj ((u : lp (fun _ : ι ↦ ℂ) 2) n)).re
      = ((g n : ℂ) * (conj ((u : lp (fun _ : ι ↦ ℂ) 2) n) *
          (u : lp (fun _ : ι ↦ ℂ) 2) n)).re := by ring_nf
    _ = (((g n * ‖(u : lp (fun _ : ι ↦ ℂ) 2) n‖ ^ 2 : ℝ) : ℂ)).re := by
          rw [hsq, Complex.ofReal_mul]
    _ = g n * ‖(u : lp (fun _ : ι ↦ ℂ) 2) n‖ ^ 2 := Complex.ofReal_re _

/-- For any nonnegative profile `g : ι → ℝ`, `lpRealDiag g` is nonnegative (`IsNonnegative`). -/
theorem isNonnegative_lpRealDiag {ι : Type*} {g : ι → ℝ} (hg : ∀ n, 0 ≤ g n) :
    (lpRealDiag g).IsNonnegative := by
  intro u
  rw [zero_mul]
  change 0 ≤ (⟪(u : lp (fun _ : ι ↦ ℂ) 2), lpRealDiag g u⟫_ℂ).re
  rw [re_inner_lpRealDiag_eq_tsum]
  exact tsum_nonneg fun n ↦ mul_nonneg (hg n) (sq_nonneg _)

/-- Every bounded diagonal operator `lpBoundedDiag` preserves `(lpRealDiag g).domain`. -/
theorem lpBoundedDiag_mem_lpRealDiag_domain {ι : Type*} (g : ι → ℝ) (f : ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) {ψ : lp (fun _ : ι ↦ ℂ) 2}
    (hψ : ψ ∈ (lpRealDiag g).domain) :
    lpBoundedDiag f ha hfa hfb ψ ∈ (lpRealDiag g).domain := by
  rw [mem_lpRealDiag_domain_iff]
  have h1 := lp.memℓp (lpBoundedDiag f ha hfa hfb (lpRealDiag g ⟨ψ, hψ⟩))
  refine h1.mono' fun n ↦ le_of_eq ?_
  simp only [lpBoundedDiag_apply, lpRealDiag_apply]
  rw [mul_left_comm]

/-- Every bounded diagonal operator `lpBoundedDiag` commutes with `lpRealDiag g` on
`(lpRealDiag g).domain`. -/
theorem lpRealDiag_lpBoundedDiag_eq {ι : Type*} (g : ι → ℝ) (f : ι → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ n, a ≤ f n) (hfb : ∀ n, f n ≤ b) (ψ : (lpRealDiag g).domain) :
    lpRealDiag g ⟨lpBoundedDiag f ha hfa hfb (ψ : lp (fun _ : ι ↦ ℂ) 2),
      lpBoundedDiag_mem_lpRealDiag_domain g f ha hfa hfb ψ.2⟩ =
      lpBoundedDiag f ha hfa hfb (lpRealDiag g ψ) := by
  ext n
  simp only [lpRealDiag_apply, lpBoundedDiag_apply]
  ring

/-- If `e : ι ≃ ι` shifts `g` by uniformly bounded increments `|g (e n) - g n| ≤ C`, then
`lpShiftEquiv e` preserves `(lpRealDiag g).domain`. -/
theorem lpShiftEquiv_mem_lpRealDiag_domain {ι : Type*} (g : ι → ℝ) (e : ι ≃ ι) {C : ℝ}
    (hC : ∀ n, |g (e n) - g n| ≤ C) {ψ : lp (fun _ : ι ↦ ℂ) 2}
    (hψ : ψ ∈ (lpRealDiag g).domain) :
    lpShiftEquiv e ψ ∈ (lpRealDiag g).domain := by
  rw [mem_lpRealDiag_domain_iff]
  have hshift : Memℓp (fun n : ι ↦ (g (e n) : ℂ) * ψ (e n)) 2 :=
    lp.memℓp (lpShiftEquiv e (lpRealDiag g ⟨ψ, hψ⟩))
  have hdiff : Memℓp (fun n : ι ↦ ((g n - g (e n) : ℝ) : ℂ) * ψ (e n)) 2 := by
    refine Memℓp.mono (g := fun n ↦ max C 0 * ‖(lpShiftEquiv e ψ) n‖)
      ((lp.memℓp (lpShiftEquiv e ψ)).norm.const_smul (max C 0)) fun n ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0)) (norm_nonneg _)
  refine (hshift.add hdiff).mono' fun n ↦ le_of_eq ?_
  change ‖(g n : ℂ) * ψ (e n)‖ =
    ‖(g (e n) : ℂ) * ψ (e n) + ((g n - g (e n) : ℝ) : ℂ) * ψ (e n)‖
  congr 1
  push_cast
  ring

/-- Commutator of `lpRealDiag g` with `lpShiftEquiv e` when `g (e n) - g n = c` is constant:
`[lpRealDiag g, lpShiftEquiv e] ψ = (-c) • lpShiftEquiv e ψ`. -/
theorem lpRealDiag_lpShiftEquiv_sub_of_const_diff {ι : Type*} (g : ι → ℝ) (e : ι ≃ ι) (c : ℝ)
    (hc : ∀ n, g (e n) - g n = c) (ψ : (lpRealDiag g).domain) :
    lpRealDiag g ⟨lpShiftEquiv e ψ.1,
      lpShiftEquiv_mem_lpRealDiag_domain g e (C := |c|) (fun n ↦ by rw [hc n]) ψ.2⟩ -
      lpShiftEquiv e (lpRealDiag g ψ) =
      ((-c : ℝ) : ℂ) • lpShiftEquiv e ψ.1 := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, lpRealDiag_apply, lpShiftEquiv_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  have hgn : (g (e n) : ℂ) = (g n : ℂ) + (c : ℂ) := by
    have h : g (e n) = g n + c := by linarith [hc n]
    exact_mod_cast h
  rw [hgn]
  push_cast
  ring

/-- Compatibility of `timeEvolution` on `H.toPMap ⊤` with the Banach-algebra exponential
`NormedSpace.exp ((-i * t) • H)` for any bounded self-adjoint operator `H`. -/
theorem timeEvolution_toPMap_top_eq_exp {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {H : ℋ →L[ℂ] ℋ} (hH : IsSelfAdjoint H)
    (hH_sa : IsSelfAdjoint ((H : ℋ →ₗ[ℂ] ℋ).toPMap ⊤)) (t : ℝ) :
    timeEvolution ((H : ℋ →ₗ[ℂ] ℋ).toPMap ⊤) hH_sa t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) := by
  have := hH.isStarNormal
  have hH_sa_eq : hH_sa = LinearPMap.isSelfAdjoint_toPMap_top hH := Subsingleton.elim _ _
  subst hH_sa_eq
  have h_int : timeEvolution ((H : ℋ →ₗ[ℂ] ℋ).toPMap ⊤)
      (LinearPMap.isSelfAdjoint_toPMap_top hH) t =
      (((H : ℋ →ₗ[ℂ] ℋ).toPMap ⊤).realSpectralPVM
        (LinearPMap.isSelfAdjoint_toPMap_top hH)).integral
        (TauCeti.ProjValMeasure.expISymbol (-t)) := by
    ext ψ
    rw [timeEvolution_def, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]
  rw [h_int, LinearPMap.realSpectralPVM_toPMap_top hH, H.integral_realSpectralPVM hH]
  let f : ℂ → ℂ := fun z ↦ Complex.exp ((-Complex.I * (t : ℂ)) * z)
  have hf_cont : ContinuousOn f (_root_.spectrum ℂ H) :=
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hcomp : TauCeti.BoundedBorelFunction.compStarAlgHom'
      (fun z : _root_.spectrum ℂ H ↦ (z : ℂ).re)
      (Complex.continuous_re.measurable.comp measurable_subtype_coe)
      (TauCeti.ProjValMeasure.expISymbol (-t)) =
      TauCeti.BoundedBorelFunction.ofContinuousMap
        ⟨(_root_.spectrum ℂ H).domRestrict f, hf_cont.domRestrict⟩ := by
    ext z
    simp only [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
      TauCeti.ProjValMeasure.expISymbol_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk,
      Set.domRestrict_apply, f]
    have hz_real : ((z : ℂ).re : ℂ) = (z : ℂ) := (hH.mem_spectrum_eq_re z.2).symm
    congr 1
    rw [hz_real, Complex.ofReal_neg]
    ring
  rw [hcomp, H.borelCalculus_ofContinuousMap_domRestrict f hf_cont]
  have hid : (-Complex.I * (t : ℂ)) • H = cfc (fun z : ℂ ↦ (-Complex.I * (t : ℂ)) * z) H := by
    conv_lhs => rw [← cfc_id' ℂ H]
    exact (cfc_const_mul (-Complex.I * (t : ℂ)) (fun z : ℂ ↦ z) H).symm
  have hcfc : cfc f H = cfc Complex.exp ((-Complex.I * (t : ℂ)) • H) := by
    have hc := cfc_comp' Complex.exp (fun z : ℂ ↦ (-Complex.I * (t : ℂ)) * z) H
      Complex.continuous_exp.continuousOn (continuous_const.mul continuous_id).continuousOn
    rwa [← hid] at hc
  rw [hcfc, CFC.complex_exp_eq_normedSpace_exp]

private lemma pow_mem_lpRealDiag_domain {ι : Type*} {H : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (ψ₀ : (lpRealDiag g).domain) (k : ℕ) :
    (H ^ k) ψ₀.1 ∈ (lpRealDiag g).domain := by
  induction k with
  | zero => simpa only [pow_zero, one_apply_eq_self] using ψ₀.2
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact hdom _ ih

private lemma lpRealDiag_pow_comm {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (k : ℕ) :
    lpRealDiag g ⟨(H ^ k) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ k⟩ -
      (H ^ k) (lpRealDiag g ψ₀) =
      Complex.I • ∑ j ∈ Finset.range k, (H ^ j) (V_op ((H ^ (k - 1 - j)) ψ₀.1)) := by
  have hcomm' (ψ : (lpRealDiag g).domain) :
      lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ) = Complex.I • V_op ψ.1 := by
    have h1 := congrArg (fun v ↦ Complex.I • v) (hcomm ψ)
    simpa [smul_smul, Complex.I_mul_I] using h1
  induction k with
  | zero =>
    have hsub0 : (⟨(H ^ 0) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ 0⟩ : (lpRealDiag g).domain) =
        ψ₀ := Subtype.ext (by simp)
    rw [hsub0]
    simp only [pow_zero, one_apply_eq_self, Finset.range_zero, Finset.sum_empty, smul_zero,
      sub_self]
  | succ k ih =>
    let uk : (lpRealDiag g).domain := ⟨(H ^ k) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ k⟩
    have hsub_succ : (⟨(H ^ (k + 1)) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ (k + 1)⟩ :
        (lpRealDiag g).domain) = ⟨H uk.1, hdom _ uk.2⟩ := by
      apply Subtype.ext
      dsimp only
      rw [pow_succ', mul_apply_eq_comp]
    have hpow_succ_X : (H ^ (k + 1)) (lpRealDiag g ψ₀) = H ((H ^ k) (lpRealDiag g ψ₀)) := by
      rw [pow_succ', mul_apply_eq_comp]
    have hstep :
        lpRealDiag g ⟨(H ^ (k + 1)) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ (k + 1)⟩ -
          (H ^ (k + 1)) (lpRealDiag g ψ₀) =
        (lpRealDiag g ⟨H uk.1, hdom _ uk.2⟩ - H (lpRealDiag g uk)) +
          H (lpRealDiag g uk - (H ^ k) (lpRealDiag g ψ₀)) := by
      rw [hsub_succ, hpow_succ_X, map_sub]
      abel
    rw [hstep, hcomm' uk, ih, map_smul, map_sum, ← smul_add, Finset.sum_range_succ']
    congr 1
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_apply_eq_self]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub_idx : k - (j + 1) = k - 1 - j := by omega
    rw [hsub_idx, pow_succ', mul_apply_eq_comp]

private lemma norm_clm_pow_apply_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (m : ℕ) (x : E) :
    ‖(T ^ m) x‖ ≤ ‖T‖ ^ m * ‖x‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc ‖(T ^ (m + 1)) x‖
        = ‖T ((T ^ m) x)‖ := by rw [pow_succ', mul_apply_eq_comp]
      _ ≤ ‖T‖ * ‖(T ^ m) x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖T‖ ^ m * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg T)
      _ = ‖T‖ ^ (m + 1) * ‖x‖ := by rw [pow_succ', mul_assoc]

private lemma norm_lpRealDiag_pow_comm_le {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (k : ℕ) :
    ‖lpRealDiag g ⟨(H ^ k) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ k⟩ -
        (H ^ k) (lpRealDiag g ψ₀)‖ ≤
      (k : ℝ) * ‖H‖ ^ (k - 1) * ‖V_op‖ * ‖ψ₀.1‖ := by
  rw [lpRealDiag_pow_comm hdom hcomm ψ₀ k, norm_smul, Complex.norm_I, one_mul]
  refine (norm_sum_le (Finset.range k) _).trans ?_
  calc ∑ j ∈ Finset.range k, ‖(H ^ j) (V_op ((H ^ (k - 1 - j)) ψ₀.1))‖
      ≤ ∑ _ ∈ Finset.range k, ‖H‖ ^ (k - 1) * ‖V_op‖ * ‖ψ₀.1‖ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        calc ‖(H ^ j) (V_op ((H ^ (k - 1 - j)) ψ₀.1))‖
            ≤ ‖H‖ ^ j * ‖V_op ((H ^ (k - 1 - j)) ψ₀.1)‖ := norm_clm_pow_apply_le H j _
          _ ≤ ‖H‖ ^ j * (‖V_op‖ * (‖H‖ ^ (k - 1 - j) * ‖ψ₀.1‖)) :=
              mul_le_mul_of_nonneg_left
                ((V_op.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (norm_clm_pow_apply_le H _ _) (norm_nonneg V_op)))
                (pow_nonneg (norm_nonneg H) j)
          _ = ‖H‖ ^ (j + (k - 1 - j)) * ‖V_op‖ * ‖ψ₀.1‖ := by rw [pow_add]; ring
          _ = ‖H‖ ^ (k - 1) * ‖V_op‖ * ‖ψ₀.1‖ := by
              rw [show j + (k - 1 - j) = k - 1 by omega]
    _ = (k : ℝ) * ‖H‖ ^ (k - 1) * ‖V_op‖ * ‖ψ₀.1‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private def ehrenfestSeriesTerm {ι : Type*}
    {H : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (ψ₀ : (lpRealDiag g).domain) (t : ℝ) (k : ℕ) : lp (fun _ : ι ↦ ℂ) 2 :=
  (((k.factorial : ℂ)⁻¹ * (-Complex.I * (t : ℂ)) ^ k)) •
    (lpRealDiag g ⟨(H ^ k) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ k⟩ -
      (H ^ k) (lpRealDiag g ψ₀))

private lemma norm_ehrenfestSeriesTerm_succ_le {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (t : ℝ) (m : ℕ) :
    ‖ehrenfestSeriesTerm hdom ψ₀ t (m + 1)‖ ≤
      |t| * ‖V_op‖ * ‖ψ₀.1‖ * ((|t| * ‖H‖) ^ m / (m.factorial : ℝ)) := by
  dsimp only [ehrenfestSeriesTerm]
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hcomm_le := norm_lpRealDiag_pow_comm_le hdom hcomm ψ₀ (m + 1)
  simp only [Nat.add_sub_cancel] at hcomm_le
  have hfac : (((m + 1).factorial : ℝ))⁻¹ * |t| ^ (m + 1) * ((m + 1 : ℕ) : ℝ) =
      |t| * (|t| ^ m / (m.factorial : ℝ)) := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    field_simp [hm1, (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m.factorial : ℝ) ≠ 0)]
  calc (((m + 1).factorial : ℝ)⁻¹ * |t| ^ (m + 1)) *
        ‖lpRealDiag g ⟨(H ^ (m + 1)) ψ₀.1, _⟩ - (H ^ (m + 1)) (lpRealDiag g ψ₀)‖
      ≤ (((m + 1).factorial : ℝ)⁻¹ * |t| ^ (m + 1)) *
          (((m + 1 : ℕ) : ℝ) * ‖H‖ ^ m * ‖V_op‖ * ‖ψ₀.1‖) :=
        mul_le_mul_of_nonneg_left hcomm_le (by positivity)
    _ = ((((m + 1).factorial : ℝ))⁻¹ * |t| ^ (m + 1) * ((m + 1 : ℕ) : ℝ)) *
          (‖H‖ ^ m * ‖V_op‖ * ‖ψ₀.1‖) := by ring
    _ = |t| * ‖V_op‖ * ‖ψ₀.1‖ * ((|t| * ‖H‖) ^ m / (m.factorial : ℝ)) := by
        rw [hfac, mul_pow]; ring

private lemma summable_ehrenfestSeriesTerm {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (t : ℝ) :
    Summable (ehrenfestSeriesTerm hdom ψ₀ t) := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|t| * ‖H‖)).mul_left (|t| * ‖V_op‖ * ‖ψ₀.1‖))
    (norm_ehrenfestSeriesTerm_succ_le hdom hcomm ψ₀ t)

private lemma hasSum_exp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (H : E →L[ℂ] E) (z : ℂ) (v : E) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * z ^ k) • ((H ^ k) v))
      (NormedSpace.exp (z • H) v) := by
  have hev : ContinuousLinearMap.apply ℂ E v ∘ (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (z • H) ^ k) =
      fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * z ^ k) • ((H ^ k) v) := by
    ext k; simp [smul_pow, smul_smul]
  rw [← hev]
  exact (ContinuousLinearMap.apply ℂ E v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (z • H))

private lemma exists_lpRealDiag_timeEvolution_eq {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hH : IsSelfAdjoint H)
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (t : ℝ) :
    let U_t := timeEvolution ((H : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤)
      (LinearPMap.isSelfAdjoint_toPMap_top hH) t
    ∃ hmem : U_t ψ₀.1 ∈ (lpRealDiag g).domain,
      lpRealDiag g ⟨U_t ψ₀.1, hmem⟩ =
        U_t (lpRealDiag g ψ₀) + ∑' k : ℕ, ehrenfestSeriesTerm hdom ψ₀ t k := by
  intro U_t
  set z : ℂ := -Complex.I * (t : ℂ)
  have hU_eq : U_t = NormedSpace.exp (z • H) :=
    timeEvolution_toPMap_top_eq_exp hH (LinearPMap.isSelfAdjoint_toPMap_top hH) t
  have hψ_sum : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * z ^ k) • ((H ^ k) ψ₀.1))
      (U_t ψ₀.1) := by
    rw [hU_eq]; exact hasSum_exp_apply H z ψ₀.1
  have hX_sum : HasSum (fun k : ℕ ↦
      ((k.factorial : ℂ)⁻¹ * z ^ k) • ((H ^ k) (lpRealDiag g ψ₀)) +
        ehrenfestSeriesTerm hdom ψ₀ t k)
      (U_t (lpRealDiag g ψ₀) + ∑' k : ℕ, ehrenfestSeriesTerm hdom ψ₀ t k) := by
    rw [hU_eq]
    exact (hasSum_exp_apply H z (lpRealDiag g ψ₀)).add
      (summable_ehrenfestSeriesTerm hdom hcomm ψ₀ t).hasSum
  let W_t : lp (fun _ : ι ↦ ℂ) 2 :=
    U_t (lpRealDiag g ψ₀) + ∑' k : ℕ, ehrenfestSeriesTerm hdom ψ₀ t k
  have hW_coord (n : ι) : W_t n = (g n : ℂ) * (U_t ψ₀.1) n := by
    have heval_W := (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 n).hasSum hX_sum
    have heval_ψ := ((lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 n).hasSum hψ_sum).const_smul (g n : ℂ)
    refine heval_W.unique (heval_ψ.congr_fun fun k ↦ ?_)
    change (((k.factorial : ℂ)⁻¹ * z ^ k) • ((H ^ k) (lpRealDiag g ψ₀)) +
        ehrenfestSeriesTerm hdom ψ₀ t k) n =
      (g n : ℂ) * (((k.factorial : ℂ)⁻¹ * z ^ k) • ((H ^ k) ψ₀.1)) n
    dsimp only [ehrenfestSeriesTerm]
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub,
      Pi.sub_apply, lpRealDiag_apply, smul_eq_mul]
    ring
  have hmem : U_t ψ₀.1 ∈ (lpRealDiag g).domain := by
    rw [mem_lpRealDiag_domain_iff]
    exact (lp.memℓp W_t).mono' fun n ↦ le_of_eq (congrArg norm (hW_coord n).symm)
  refine ⟨hmem, ?_⟩
  ext n
  exact (hW_coord n).symm

/-- **Domain invariance of `lpRealDiag` under bounded self-adjoint unitary evolution**: if bounded
self-adjoint `H` preserves `(lpRealDiag g).domain` and `-i • [lpRealDiag g, H] = V_op` on
`(lpRealDiag g).domain` for a bounded operator `V_op`, then `timeEvolution` preserves
`(lpRealDiag g).domain` for all `t : ℝ`. -/
theorem timeEvolution_mem_lpRealDiag_domain {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hH : IsSelfAdjoint H)
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (t : ℝ) :
    timeEvolution ((H : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤)
      (LinearPMap.isSelfAdjoint_toPMap_top hH) t ψ₀.1 ∈
      (lpRealDiag g).domain :=
  (exists_lpRealDiag_timeEvolution_eq hH hdom hcomm ψ₀ t).1

private lemma lpRealDiag_timeEvolution_eq {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hH : IsSelfAdjoint H)
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (t : ℝ) :
    lpRealDiag g ⟨timeEvolution ((H : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤)
        (LinearPMap.isSelfAdjoint_toPMap_top hH) t ψ₀.1,
      timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ t⟩ =
      timeEvolution ((H : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤)
        (LinearPMap.isSelfAdjoint_toPMap_top hH) t (lpRealDiag g ψ₀) +
        ∑' k : ℕ, ehrenfestSeriesTerm hdom ψ₀ t k :=
  (exists_lpRealDiag_timeEvolution_eq hH hdom hcomm ψ₀ t).2

private lemma norm_tsum_ehrenfestSeriesTerm_sub_le {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (h : ℝ) :
    ‖(∑' k : ℕ, ehrenfestSeriesTerm hdom ψ₀ h k) - (h : ℂ) • V_op ψ₀.1‖ ≤
      |h| ^ 2 * ‖H‖ * ‖V_op‖ * ‖ψ₀.1‖ * Real.exp (|h| * ‖H‖) := by
  have hsum := summable_ehrenfestSeriesTerm hdom hcomm ψ₀ h
  have hsum1 : Summable (fun m : ℕ ↦ ehrenfestSeriesTerm hdom ψ₀ h (m + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hterm0 : ehrenfestSeriesTerm hdom ψ₀ h 0 = 0 := by
    dsimp only [ehrenfestSeriesTerm]
    have hsub_zero : (⟨(H ^ 0) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ 0⟩ :
        (lpRealDiag g).domain) = ψ₀ := Subtype.ext (by simp)
    rw [hsub_zero]
    simp only [pow_zero, one_apply_eq_self, sub_self, smul_zero]
  have hterm1 : ehrenfestSeriesTerm hdom ψ₀ h 1 = (h : ℂ) • V_op ψ₀.1 := by
    dsimp only [ehrenfestSeriesTerm]
    have hsub_one : (⟨(H ^ 1) ψ₀.1, pow_mem_lpRealDiag_domain hdom ψ₀ 1⟩ :
        (lpRealDiag g).domain) = ⟨H ψ₀.1, hdom _ ψ₀.2⟩ := Subtype.ext (by simp)
    rw [hsub_one]
    have hcomm1 : lpRealDiag g ⟨H ψ₀.1, hdom _ ψ₀.2⟩ - H (lpRealDiag g ψ₀) =
        Complex.I • V_op ψ₀.1 := by
      have h1 := congrArg (fun v ↦ Complex.I • v) (hcomm ψ₀)
      simpa [smul_smul, Complex.I_mul_I] using h1
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one, hcomm1, smul_smul]
    congr 1
    ring_nf
    simp [Complex.I_sq]
  have hsplit : (∑' k : ℕ, ehrenfestSeriesTerm hdom ψ₀ h k) - (h : ℂ) • V_op ψ₀.1 =
      ∑' m : ℕ, ehrenfestSeriesTerm hdom ψ₀ h (m + 2) := by
    rw [hsum.tsum_eq_zero_add, hterm0, zero_add, hsum1.tsum_eq_zero_add, zero_add, hterm1,
      add_sub_cancel_left]
  rw [hsplit]
  have hbound_m (m : ℕ) :
      ‖ehrenfestSeriesTerm hdom ψ₀ h (m + 2)‖ ≤
        (|h| ^ 2 * ‖H‖ * ‖V_op‖ * ‖ψ₀.1‖) * ((|h| * ‖H‖) ^ m / (m.factorial : ℝ)) := by
    refine (norm_ehrenfestSeriesTerm_succ_le hdom hcomm ψ₀ h (m + 1)).trans ?_
    have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    have hdiv_le : (|h| * ‖H‖) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤
        (|h| * ‖H‖) * ((|h| * ‖H‖) ^ m / (m.factorial : ℝ)) := by
      rw [pow_succ', mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity)
          (Nat.cast_pos.mpr m.factorial_pos) hfac_le)
        (by positivity)
    calc |h| * ‖V_op‖ * ‖ψ₀.1‖ * ((|h| * ‖H‖) ^ (m + 1) / ((m + 1).factorial : ℝ))
        ≤ |h| * ‖V_op‖ * ‖ψ₀.1‖ * ((|h| * ‖H‖) * ((|h| * ‖H‖) ^ m / (m.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv_le (by positivity)
      _ = (|h| ^ 2 * ‖H‖ * ‖V_op‖ * ‖ψ₀.1‖) * ((|h| * ‖H‖) ^ m / (m.factorial : ℝ)) := by ring
  have hsum_rhs : Summable (fun m : ℕ ↦
      (|h| ^ 2 * ‖H‖ * ‖V_op‖ * ‖ψ₀.1‖) * ((|h| * ‖H‖) ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (|h| * ‖H‖)).mul_left _
  have hsum2_norm : Summable (fun m : ℕ ↦ ‖ehrenfestSeriesTerm hdom ψ₀ h (m + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_m hsum_rhs
  calc ‖∑' m : ℕ, ehrenfestSeriesTerm hdom ψ₀ h (m + 2)‖
      ≤ ∑' m : ℕ, ‖ehrenfestSeriesTerm hdom ψ₀ h (m + 2)‖ := norm_tsum_le_tsum_norm hsum2_norm
    _ ≤ ∑' m : ℕ, (|h| ^ 2 * ‖H‖ * ‖V_op‖ * ‖ψ₀.1‖) *
          ((|h| * ‖H‖) ^ m / (m.factorial : ℝ)) :=
        hsum2_norm.tsum_le_tsum hbound_m hsum_rhs
    _ = |h| ^ 2 * ‖H‖ * ‖V_op‖ * ‖ψ₀.1‖ * Real.exp (|h| * ‖H‖) := by
        rw [tsum_mul_left]
        congr 1
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private lemma hasDerivAt_inner_timeEvolution_lpRealDiag_zero {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hH : IsSelfAdjoint H)
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) :
    HasDerivAt
      (fun s : ℝ ↦
        ⟪timeEvolution ((H : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤)
          (LinearPMap.isSelfAdjoint_toPMap_top hH) s ψ₀.1,
          lpRealDiag g
            ⟨timeEvolution ((H : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤)
              (LinearPMap.isSelfAdjoint_toPMap_top hH) s ψ₀.1,
              timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ s⟩⟫_ℂ)
      ⟪ψ₀.1, V_op ψ₀.1⟫_ℂ 0 := by
  let H_pmap := (H : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤
  have hH_sa := LinearPMap.isSelfAdjoint_toPMap_top hH
  rw [hasDerivAt_iff_tendsto_slope]
  let R : ℝ → lp (fun _ : ι ↦ ℂ) 2 := fun h ↦
    (∑' k : ℕ, ehrenfestSeriesTerm hdom ψ₀ h k) - (h : ℂ) • V_op ψ₀.1
  have hslope_eq : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      slope (fun s : ℝ ↦ ⟪timeEvolution H_pmap hH_sa s ψ₀.1,
        lpRealDiag g ⟨timeEvolution H_pmap hH_sa s ψ₀.1,
          timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ s⟩⟫_ℂ) 0 h =
        ⟪timeEvolution H_pmap hH_sa h ψ₀.1, V_op ψ₀.1⟫_ℂ +
          (h : ℂ)⁻¹ * ⟪timeEvolution H_pmap hH_sa h ψ₀.1, R h⟫_ℂ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [slope_def_module, sub_zero]
    have h0_eq : ⟪timeEvolution H_pmap hH_sa 0 ψ₀.1,
        lpRealDiag g ⟨timeEvolution H_pmap hH_sa 0 ψ₀.1,
          timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ 0⟩⟫_ℂ =
        ⟪ψ₀.1, lpRealDiag g ψ₀⟫_ℂ := by
      have hu0 : timeEvolution H_pmap hH_sa 0 ψ₀.1 = ψ₀.1 := by simp
      have hsub : (⟨timeEvolution H_pmap hH_sa 0 ψ₀.1,
          timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ 0⟩ : (lpRealDiag g).domain) = ψ₀ :=
        Subtype.ext hu0
      rw [hsub, hu0]
    have hh_eq := lpRealDiag_timeEvolution_eq hH hdom hcomm ψ₀ h
    have hsum_split : ∑' k : ℕ, ehrenfestSeriesTerm hdom ψ₀ h k =
        (h : ℂ) • V_op ψ₀.1 + R h := (add_sub_cancel _ _).symm
    rw [h0_eq, hh_eq, hsum_split, inner_add_right, inner_add_right, inner_timeEvolution_apply,
      inner_smul_right, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_inv,
      mul_add, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh), one_mul]
  refine Filter.Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_
  rw [← add_zero ⟪ψ₀.1, V_op ψ₀.1⟫_ℂ]
  refine Tendsto.add ?_ ?_
  · have hcont_u : ContinuousAt (fun s : ℝ ↦ timeEvolution H_pmap hH_sa s ψ₀.1) 0 :=
      (hasDerivAt_timeEvolution hH_sa ⟨ψ₀.1, trivial⟩ 0).continuousAt
    have hcont_in : ContinuousAt
        (fun s : ℝ ↦ ⟪timeEvolution H_pmap hH_sa s ψ₀.1, V_op ψ₀.1⟫_ℂ) 0 :=
      ContinuousAt.inner hcont_u continuousAt_const
    simpa using hcont_in.tendsto.mono_left nhdsWithin_le_nhds
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    let B : ℝ → ℝ := fun h ↦ |h| * (‖ψ₀.1‖ ^ 2 * ‖H‖ * ‖V_op‖ * Real.exp (|h| * ‖H‖))
    have hB0 : Tendsto B (𝓝[≠] 0) (𝓝 0) := by
      have hcontB : Continuous B := by dsimp only [B]; fun_prop
      have ht : Tendsto B (𝓝 0) (𝓝 (B 0)) := hcontB.continuousAt.tendsto
      have hB_at0 : B 0 = 0 := by simp [B]
      rw [hB_at0] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hB0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hpos : 0 < |h| := abs_pos.mpr hh
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    calc |h|⁻¹ * ‖⟪timeEvolution H_pmap hH_sa h ψ₀.1, R h⟫_ℂ‖
        ≤ |h|⁻¹ * (‖timeEvolution H_pmap hH_sa h ψ₀.1‖ * ‖R h‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.mpr hpos.le)
      _ = |h|⁻¹ * (‖ψ₀.1‖ * ‖R h‖) := by rw [norm_timeEvolution_apply]
      _ ≤ |h|⁻¹ * (‖ψ₀.1‖ * (|h| ^ 2 * ‖H‖ * ‖V_op‖ * ‖ψ₀.1‖ * Real.exp (|h| * ‖H‖))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_tsum_ehrenfestSeriesTerm_sub_le hdom hcomm ψ₀ h)
              (norm_nonneg _))
            (inv_nonneg.mpr hpos.le)
      _ = B h := by dsimp only [B]; field_simp [hpos.ne']

/-- **Reusable Ehrenfest theorem for unbounded real diagonal operators `lpRealDiag g`**: if
bounded self-adjoint `H` preserves `(lpRealDiag g).domain` and satisfies
`-i • [lpRealDiag g, H] = V_op` on `(lpRealDiag g).domain` for a bounded operator `V_op`, then
for every `ψ₀ : (lpRealDiag g).domain` and `t : ℝ`, the expectation value
`s ↦ ⟪ψ_s, lpRealDiag g ψ_s⟫_ℂ` is differentiable at `t` with derivative `⟪ψ_t, V_op ψ_t⟫_ℂ`. -/
theorem hasDerivAt_inner_timeEvolution_lpRealDiag {ι : Type*}
    {H V_op : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2} {g : ι → ℝ}
    (hH : IsSelfAdjoint H)
    (hdom : ∀ ψ ∈ (lpRealDiag g).domain, H ψ ∈ (lpRealDiag g).domain)
    (hcomm : ∀ ψ : (lpRealDiag g).domain,
      (-Complex.I) • (lpRealDiag g ⟨H ψ.1, hdom _ ψ.2⟩ - H (lpRealDiag g ψ)) = V_op ψ.1)
    (ψ₀ : (lpRealDiag g).domain) (t : ℝ) :
    let H_pmap := (H : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2).toPMap ⊤
    let hH_sa := LinearPMap.isSelfAdjoint_toPMap_top hH
    let ψ_t := timeEvolution H_pmap hH_sa t ψ₀.1
    HasDerivAt
      (fun s : ℝ ↦ ⟪timeEvolution H_pmap hH_sa s ψ₀.1,
        lpRealDiag g ⟨timeEvolution H_pmap hH_sa s ψ₀.1,
          timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ s⟩⟫_ℂ)
      ⟪ψ_t, V_op ψ_t⟫_ℂ t := by
  intro H_pmap hH_sa ψ_t
  let φ_t : (lpRealDiag g).domain := ⟨ψ_t, timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ t⟩
  have hd0 := hasDerivAt_inner_timeEvolution_lpRealDiag_zero hH hdom hcomm φ_t
  have hsub_zero : (t - t : ℝ) = 0 := sub_self t
  rw [← hsub_zero] at hd0
  have hcomp : HasDerivAt
      ((fun s : ℝ ↦
        ⟪timeEvolution H_pmap hH_sa s φ_t.1,
          lpRealDiag g ⟨timeEvolution H_pmap hH_sa s φ_t.1,
            timeEvolution_mem_lpRealDiag_domain hH hdom hcomm φ_t s⟩⟫_ℂ) ∘ (fun s : ℝ ↦ s - t))
      ((1 : ℝ) • ⟪φ_t.1, V_op φ_t.1⟫_ℂ) t :=
    HasDerivAt.scomp t hd0 ((hasDerivAt_id t).sub_const t)
  rw [one_smul] at hcomp
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv rfl
  dsimp only [Function.comp_apply]
  have hevol : timeEvolution H_pmap hH_sa (s - t) φ_t.1 = timeEvolution H_pmap hH_sa s ψ₀.1 := by
    change timeEvolution H_pmap hH_sa (s - t) (timeEvolution H_pmap hH_sa t ψ₀.1) = _
    rw [← ContinuousLinearMap.comp_apply, ← timeEvolution_add, sub_add_cancel]
  have hsub : (⟨timeEvolution H_pmap hH_sa (s - t) φ_t.1,
      timeEvolution_mem_lpRealDiag_domain hH hdom hcomm φ_t (s - t)⟩ : (lpRealDiag g).domain) =
      ⟨timeEvolution H_pmap hH_sa s ψ₀.1,
        timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ s⟩ :=
    Subtype.ext hevol
  rw [hsub, hevol]

private lemma log_convex_seq_one_pow_le {α : ℕ} (hα : 1 ≤ α) :
    ∀ {c : ℕ → ℝ}, (∀ j, 0 ≤ c j) → (∀ j, c (j + 1) ^ 2 ≤ c j * c (j + 2)) →
      c 1 ^ α ≤ c 0 ^ (α - 1) * c α := by
  induction α, hα using Nat.le_induction with
  | base => intro c _ _; simp
  | succ m hm ih =>
    intro c hc0 hconv
    by_cases hc1 : c 1 = 0
    · rw [hc1, zero_pow (by omega)]
      exact mul_nonneg (pow_nonneg (hc0 0) _) (hc0 _)
    have hc1_pos : 0 < c 1 := lt_of_le_of_ne (hc0 1) (Ne.symm hc1)
    have ih_s := ih (c := fun j ↦ c (j + 1)) (fun j ↦ hc0 _)
      (fun j ↦ by simpa only [Nat.add_assoc] using hconv (j + 1))
    have hmul : c 1 ^ (m - 1) * c 1 ^ (m + 1) ≤ c 1 ^ (m - 1) * (c 0 ^ m * c (m + 1)) := calc
      c 1 ^ (m - 1) * c 1 ^ (m + 1)
          = (c 1 ^ 2) ^ m := by
            rw [← pow_add, ← pow_mul, show (m - 1) + (m + 1) = 2 * m by omega]
        _ ≤ (c 0 * c 2) ^ m := pow_le_pow_left₀ (sq_nonneg _) (hconv 0) m
        _ = c 0 ^ m * c 2 ^ m := mul_pow _ _ _
        _ ≤ c 0 ^ m * (c 1 ^ (m - 1) * c (m + 1)) :=
            mul_le_mul_of_nonneg_left ih_s (pow_nonneg (hc0 0) m)
        _ = c 1 ^ (m - 1) * (c 0 ^ m * c (m + 1)) := by ring
    simpa only [Nat.add_sub_cancel] using le_of_mul_le_mul_left hmul (pow_pos hc1_pos (m - 1))

private lemma log_convex_seq_pow_le {c : ℕ → ℝ} (hc0 : ∀ j, 0 ≤ c j)
    (hconv : ∀ j, c (j + 1) ^ 2 ≤ c j * c (j + 2)) {k α : ℕ} (hkα : k ≤ α) :
    c k ^ α ≤ c 0 ^ (α - k) * c α ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have ih_m := ih (by omega)
    have h1 := log_convex_seq_one_pow_le (by omega : 1 ≤ α - m) (c := fun j ↦ c (m + j))
      (fun j ↦ hc0 _) (fun j ↦ by simpa only [Nat.add_assoc] using hconv (m + j))
    set d := α - (m + 1)
    have hα_eq : α = m + 1 + d := by omega
    have hsub1 : α - m = d + 1 := by omega
    rw [show m + 0 = m by omega, show m + (α - m) = α by omega, hsub1, Nat.add_sub_cancel] at h1
    rw [hsub1] at ih_m
    refine (pow_le_pow_iff_left₀ (pow_nonneg (hc0 _) α)
      (mul_nonneg (pow_nonneg (hc0 0) _) (pow_nonneg (hc0 α) _))
      (Nat.succ_ne_zero d)).mp ?_
    calc (c (m + 1) ^ α) ^ (d + 1)
        = (c (m + 1) ^ (d + 1)) ^ α := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (c m ^ d * c α) ^ α := pow_le_pow_left₀ (pow_nonneg (hc0 _) _) h1 α
      _ = (c m ^ α) ^ d * c α ^ α := by rw [mul_pow, ← pow_mul, mul_comm d α, pow_mul]
      _ ≤ (c 0 ^ (d + 1) * c α ^ m) ^ d * c α ^ α :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (pow_nonneg (hc0 _) α) ih_m d) (pow_nonneg (hc0 α) α)
      _ = (c 0 ^ d * c α ^ (m + 1)) ^ (d + 1) := by
          rw [hα_eq]; ring

/-- **Normal-operator Laplacian power interpolation**: if `D : ℋ →L[ℂ] ℋ` is normal
(`Commute D† D`), `1 ≤ α`, `n ≤ α`, `0 < a`, `0 ≤ ε`, and
`a * Re ⟪ψ, ((D† ∘ D) ^ α) ψ⟫ ≤ ε * ‖ψ‖ ^ 2`, then
`Re ⟪ψ, ((D† ∘ D) ^ (α - n)) ψ⟫ ≤ (ε / a) ^ (1 - n / α) * ‖ψ‖ ^ 2`. -/
theorem re_inner_normal_pow_sub_le_of_mul_le {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {D : ℋ →L[ℂ] ℋ}
    (hnorm : Commute (ContinuousLinearMap.adjoint D) D) {α n : ℕ} (hα : 1 ≤ α) (hn : n ≤ α)
    {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (ψ : ℋ)
    (hdom : a * (⟪ψ, (((ContinuousLinearMap.adjoint D).comp D) ^ α) ψ⟫_ℂ).re ≤ ε * ‖ψ‖ ^ 2) :
    (⟪ψ, (((ContinuousLinearMap.adjoint D).comp D) ^ (α - n)) ψ⟫_ℂ).re ≤
      (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * ‖ψ‖ ^ 2 := by
  have hadj_norm (u : ℋ) : ‖ContinuousLinearMap.adjoint D u‖ = ‖D u‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right]
    have hcomm_u : D (ContinuousLinearMap.adjoint D u) = ContinuousLinearMap.adjoint D (D u) :=
      congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T u) hnorm.symm.eq
    rw [hcomm_u]
  have hlap_pow (m : ℕ) :
      (⟪ψ, (((ContinuousLinearMap.adjoint D).comp D) ^ m) ψ⟫_ℂ).re = ‖(D ^ m) ψ‖ ^ 2 := by
    have hmpow : ((ContinuousLinearMap.adjoint D).comp D) ^ m =
        ((ContinuousLinearMap.adjoint D) ^ m).comp (D ^ m) := hnorm.mul_pow m
    have hadj_pow : ContinuousLinearMap.adjoint (D ^ m) = (ContinuousLinearMap.adjoint D) ^ m := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
    rw [hmpow, ContinuousLinearMap.comp_apply, ← hadj_pow,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  let c : ℕ → ℝ := fun j ↦ ‖(D ^ j) ψ‖
  have hc_conv (j : ℕ) : c (j + 1) ^ 2 ≤ c j * c (j + 2) := by
    dsimp only [c]
    calc ‖(D ^ (j + 1)) ψ‖ ^ 2
        = ‖⟪(D ^ (j + 1)) ψ, (D ^ (j + 1)) ψ⟫_ℂ‖ := by simp [inner_self_eq_norm_sq_to_K]
      _ = ‖⟪D ((D ^ j) ψ), (D ^ (j + 1)) ψ⟫_ℂ‖ := by
          congr 2; rw [pow_succ', mul_apply_eq_comp]
      _ = ‖⟪(D ^ j) ψ, ContinuousLinearMap.adjoint D ((D ^ (j + 1)) ψ)⟫_ℂ‖ := by
          rw [ContinuousLinearMap.adjoint_inner_right]
      _ ≤ ‖(D ^ j) ψ‖ * ‖ContinuousLinearMap.adjoint D ((D ^ (j + 1)) ψ)‖ :=
          norm_inner_le_norm _ _
      _ = ‖(D ^ j) ψ‖ * ‖(D ^ (j + 2)) ψ‖ := by
          rw [hadj_norm]
          conv_rhs => rw [show j + 2 = (j + 1) + 1 by omega, pow_succ', mul_apply_eq_comp]
  have hck := log_convex_seq_pow_le (c := c) (fun j ↦ norm_nonneg _) hc_conv (Nat.sub_le α n)
  have hbk : (c (α - n) ^ 2) ^ α ≤ (c 0 ^ 2) ^ n * (c α ^ 2) ^ (α - n) := by
    have hsq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) α) hck 2
    have heq1 : (c (α - n) ^ α) ^ 2 = (c (α - n) ^ 2) ^ α := by ring
    have heq2 : (c 0 ^ (α - (α - n)) * c α ^ (α - n)) ^ 2 =
        (c 0 ^ 2) ^ n * (c α ^ 2) ^ (α - n) := by
      rw [Nat.sub_sub_self hn]; ring
    rwa [heq1, heq2] at hsq
  have hb0 : c 0 ^ 2 = ‖ψ‖ ^ 2 := by simp [c]
  have hbα_le : c α ^ 2 ≤ (ε / a) * ‖ψ‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀' ha]
    simpa only [hlap_pow α] using hdom
  have hdiv_nn : 0 ≤ ε / a := div_nonneg hε ha.le
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hlap_pow (α - n)]
  change c (α - n) ^ 2 ≤ (ε / a) ^ (1 - (n : ℝ) / (α : ℝ)) * ‖ψ‖ ^ 2
  refine (pow_le_pow_iff_left₀ (sq_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hdiv_nn _) (sq_nonneg _)) (by omega : α ≠ 0)).mp ?_
  have hrpow_pow : ((ε / a) ^ (1 - (n : ℝ) / (α : ℝ))) ^ α = (ε / a) ^ (α - n) := by
    rw [← Real.rpow_natCast ((ε / a) ^ (1 - (n : ℝ) / (α : ℝ))) α, ← Real.rpow_mul hdiv_nn]
    have hexp_eq : (1 - (n : ℝ) / (α : ℝ)) * (α : ℝ) = ((α - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn]
      field_simp [hα_pos.ne']
    rw [hexp_eq, Real.rpow_natCast]
  calc (c (α - n) ^ 2) ^ α
      ≤ (‖ψ‖ ^ 2) ^ n * (c α ^ 2) ^ (α - n) := by rwa [hb0] at hbk
    _ ≤ (‖ψ‖ ^ 2) ^ n * ((ε / a) * ‖ψ‖ ^ 2) ^ (α - n) :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sq_nonneg _) hbα_le (α - n))
          (pow_nonneg (sq_nonneg _) n)
    _ = (ε / a) ^ (α - n) * (‖ψ‖ ^ 2) ^ (n + (α - n)) := by
        rw [mul_pow, pow_add]; ring
    _ = (((ε / a) ^ (1 - (n : ℝ) / (α : ℝ))) * ‖ψ‖ ^ 2) ^ α := by
        rw [Nat.add_sub_of_le hn, mul_pow, hrpow_pow]

end LpInfrastructure

/-! ### 2. Bounded Perturbations of Unbounded Self-Adjoint Operators & Spectral Tail Bound -/

section PerturbationAndSpectralTail

section NoCompleteSpace

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]

/-- Sum `K + A` of an everywhere-defined bounded linear operator `K : ℋ →L[ℂ] ℋ` and a partial
linear operator `A : ℋ →ₗ.[ℂ] ℋ` on `A.domain`. -/
@[expose] def boundedAddUnbounded (K : ℋ →L[ℂ] ℋ) (A : ℋ →ₗ.[ℂ] ℋ) : ℋ →ₗ.[ℂ] ℋ where
  domain := A.domain
  toFun :=
    { toFun := fun u ↦ K (u : ℋ) + A u
      map_add' := fun u v ↦ by
        change K ((u : ℋ) + (v : ℋ)) + A (u + v) = (K (u : ℋ) + A u) + (K (v : ℋ) + A v)
        rw [map_add, A.map_add]
        abel
      map_smul' := fun c u ↦ by
        change K (c • (u : ℋ)) + A (c • u) = c • (K (u : ℋ) + A u)
        rw [map_smul, A.map_smul, smul_add] }

/-- Domain of `boundedAddUnbounded K A` is `A.domain`. -/
@[simp]
theorem boundedAddUnbounded_domain (K : ℋ →L[ℂ] ℋ) (A : ℋ →ₗ.[ℂ] ℋ) :
    (boundedAddUnbounded K A).domain = A.domain := rfl

/-- Evaluation of `boundedAddUnbounded K A` on `u : A.domain`. -/
@[simp]
theorem boundedAddUnbounded_apply (K : ℋ →L[ℂ] ℋ) (A : ℋ →ₗ.[ℂ] ℋ) (u : A.domain) :
    boundedAddUnbounded K A u = K (u : ℋ) + A u := rfl

/-- If `K` has nonnegative real quadratic form and `A` is nonnegative (`HasLowerBound 0`), then
`boundedAddUnbounded K A` is nonnegative. -/
theorem isNonnegative_boundedAddUnbounded {K : ℋ →L[ℂ] ℋ} {A : ℋ →ₗ.[ℂ] ℋ}
    (hK0 : ∀ ψ : ℋ, 0 ≤ (⟪ψ, K ψ⟫_ℂ).re) (hA0 : A.IsNonnegative) :
    (boundedAddUnbounded K A).IsNonnegative := by
  intro u
  rw [zero_mul]
  change 0 ≤ (⟪(u : ℋ), K (u : ℋ) + A u⟫_ℂ).re
  rw [inner_add_right, Complex.add_re]
  have hAu : 0 ≤ (⟪(u : ℋ), A u⟫_ℂ).re := by
    have h := hA0 u
    rwa [zero_mul] at h
  exact add_nonneg (hK0 (u : ℋ)) hAu

/-- Quadratic form dominance `Re ⟪u, K u⟫ ≤ Re ⟪u, (K + A) u⟫` when `A` is nonnegative. -/
theorem re_inner_boundedAddUnbounded_ge {K : ℋ →L[ℂ] ℋ} {A : ℋ →ₗ.[ℂ] ℋ}
    (hA0 : A.IsNonnegative) (u : A.domain) :
    (⟪(u : ℋ), K (u : ℋ)⟫_ℂ).re ≤ (⟪(u : ℋ), boundedAddUnbounded K A u⟫_ℂ).re := by
  change (⟪(u : ℋ), K (u : ℋ)⟫_ℂ).re ≤ (⟪(u : ℋ), K (u : ℋ) + A u⟫_ℂ).re
  rw [inner_add_right, Complex.add_re]
  have hAu : 0 ≤ (⟪(u : ℋ), A u⟫_ℂ).re := by
    have h := hA0 u
    rwa [zero_mul] at h
  linarith

end NoCompleteSpace

section WithCompleteSpace

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Perturbation of a densely defined self-adjoint operator `A` by a bounded self-adjoint operator
`K` is self-adjoint on `A.domain` (zero-relative-bound Kato–Rellich identity). -/
theorem isSelfAdjoint_boundedAddUnbounded {K : ℋ →L[ℂ] ℋ} {A : ℋ →ₗ.[ℂ] ℋ}
    (hK : IsSelfAdjoint K) (hA : IsSelfAdjoint A) (hdense : Dense (A.domain : Set ℋ)) :
    IsSelfAdjoint (boundedAddUnbounded K A) := by
  have hK_adj : ContinuousLinearMap.adjoint K = K := ContinuousLinearMap.isSelfAdjoint_iff'.mp hK
  have hK_sym (x y : ℋ) : ⟪K x, y⟫_ℂ = ⟪x, K y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hK_adj]
  have hA_sym := hA.isFormalAdjoint
  have hsym : (boundedAddUnbounded K A).IsFormalAdjoint (boundedAddUnbounded K A) := by
    intro u v
    change ⟪K (u : ℋ) + A u, (v : ℋ)⟫_ℂ = ⟪(u : ℋ), K (v : ℋ) + A v⟫_ℂ
    rw [inner_add_left, inner_add_right, hK_sym (u : ℋ) (v : ℋ), hA_sym u v]
  have hle : boundedAddUnbounded K A ≤ (boundedAddUnbounded K A)† :=
    hsym.le_adjoint hdense
  have hsub : ∀ y : ℋ, y ∈ ((boundedAddUnbounded K A)†).domain → y ∈ A.domain := by
    intro y hy
    let z : ℋ := (boundedAddUnbounded K A)† ⟨y, hy⟩
    have hmem : y ∈ (A†).domain := by
      refine LinearPMap.mem_adjoint_domain_of_exists y ⟨z - K y, fun u ↦ ?_⟩
      have hpair := LinearPMap.adjoint_isFormalAdjoint (T := boundedAddUnbounded K A)
        hdense ⟨y, hy⟩ u
      change ⟪z, (u : ℋ)⟫_ℂ = ⟪y, K (u : ℋ) + A u⟫_ℂ at hpair
      rw [inner_sub_left, hpair, inner_add_right, hK_sym y (u : ℋ)]
      ring
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hmem
  rw [LinearPMap.isSelfAdjoint_def]
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hsub)).symm

/-- Spectral Chebyshev high-energy tail bound: for any self-adjoint operator `H : ℋ →ₗ.[ℂ] ℋ`,
`u : H.domain`, and `c < ε`,
`‖u - lowEnergyProj H hH ε u‖ ^ 2 ≤ ‖H u - (c : ℂ) • u‖ ^ 2 / (ε - c) ^ 2`. -/
theorem norm_sq_sub_lowEnergyProj_le {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {c ε : ℝ} (hcε : c < ε) (u : H.domain) :
    ‖(u : ℋ) - lowEnergyProj H hH ε (u : ℋ)‖ ^ 2 ≤
      ‖H u - (c : ℂ) • (u : ℋ)‖ ^ 2 / (ε - c) ^ 2 := by
  set P := H.realSpectralPVM hH
  have hint_sq : Integrable (fun t : ℝ ↦ t ^ 2) (P.diag (u : ℋ)) :=
    (H.mem_domain_iff_integrable_sq_realSpectralPVM hH (u : ℋ)).mp u.2
  have hint_lin : Integrable (fun t : ℝ ↦ t) (P.diag (u : ℋ)) := by
    refine ((integrable_const (1 : ℝ)).add hint_sq).mono' measurable_id.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have hint_sub : Integrable (fun t : ℝ ↦ (t - c) ^ 2) (P.diag (u : ℋ)) := by
    have heq : (fun t : ℝ ↦ (t - c) ^ 2) = fun t : ℝ ↦ t ^ 2 - 2 * c * t + c ^ 2 := by
      ext t; ring
    rw [heq]
    exact (hint_sq.sub (hint_lin.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hint_eq : ∫ t : ℝ, (t - c) ^ 2 ∂(P.diag (u : ℋ)) = ‖H u - (c : ℂ) • (u : ℋ)‖ ^ 2 := by
    have hnorm_H : ∫ t : ℝ, t ^ 2 ∂(P.diag (u : ℋ)) = ‖H u‖ ^ 2 :=
      (H.norm_sq_apply_eq_integral_realSpectralPVM hH u).symm
    have hinner_H : ∫ t : ℝ, t ∂(P.diag (u : ℋ)) = (⟪(u : ℋ), H u⟫_ℂ).re := by
      have hre := congrArg Complex.re (H.inner_self_apply_eq_integral_realSpectralPVM hH u)
      rw [integral_complex_ofReal, Complex.ofReal_re] at hre
      exact hre.symm
    have hexp : ‖H u - (c : ℂ) • (u : ℋ)‖ ^ 2 =
        ‖H u‖ ^ 2 - 2 * c * (⟪(u : ℋ), H u⟫_ℂ).re + c ^ 2 * ‖(u : ℋ)‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_smul_right, hH.isFormalAdjoint u u, RCLike.re_to_complex,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    calc ∫ t : ℝ, (t - c) ^ 2 ∂(P.diag (u : ℋ))
        = ∫ t : ℝ, ((t ^ 2 - 2 * c * t) + c ^ 2) ∂(P.diag (u : ℋ)) :=
          integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
      _ = ∫ t : ℝ, (t ^ 2 - 2 * c * t) ∂(P.diag (u : ℋ)) + ∫ _ : ℝ, c ^ 2 ∂(P.diag (u : ℋ)) :=
          integral_add (hint_sq.sub (hint_lin.const_mul (2 * c))) (integrable_const (c ^ 2))
      _ = (∫ t : ℝ, t ^ 2 ∂(P.diag (u : ℋ)) - ∫ t : ℝ, 2 * c * t ∂(P.diag (u : ℋ))) +
            ∫ _ : ℝ, c ^ 2 ∂(P.diag (u : ℋ)) := by
          rw [integral_sub hint_sq (hint_lin.const_mul (2 * c))]
      _ = ‖H u - (c : ℂ) • (u : ℋ)‖ ^ 2 := by
          rw [integral_const_mul, integral_const, smul_eq_mul, P.diag_real_univ, hnorm_H,
            hinner_H, hexp]
          ring
  have hcompl :
      (u : ℋ) - lowEnergyProj H hH ε (u : ℋ) =
        P.proj (Set.Ioi ε) measurableSet_Ioi (u : ℋ) := by
    have hunion : (Set.univ : Set ℝ) = Set.Iic ε ∪ Set.Ioi ε := (Set.Iic_union_Ioi).symm
    have hdisj : Disjoint (Set.Iic ε) (Set.Ioi ε) := Set.Iic_disjoint_Ioi le_rfl
    have hsum := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T (u : ℋ))
      (P.proj_union measurableSet_Iic measurableSet_Ioi hdisj)
    have huniv :
        P.proj (Set.Iic ε ∪ Set.Ioi ε) (measurableSet_Iic.union measurableSet_Ioi) (u : ℋ) =
          (u : ℋ) := by
      rw [P.proj_congr hunion.symm (measurableSet_Iic.union measurableSet_Ioi) MeasurableSet.univ,
        P.proj_univ, ContinuousLinearMap.id_apply]
    rw [huniv, add_apply, ← lowEnergyProj_def] at hsum
    exact sub_eq_of_eq_add' hsum
  have hproj_norm : ‖P.proj (Set.Ioi ε) measurableSet_Ioi (u : ℋ)‖ ^ 2 =
      (P.diag (u : ℋ)).real (Set.Ioi ε) :=
    P.norm_sq_proj_apply (Set.Ioi ε) measurableSet_Ioi (u : ℋ)
  have hsub_set : Set.Ioi ε ⊆ {t : ℝ | (ε - c) ^ 2 ≤ (t - c) ^ 2} := fun t (ht : ε < t) ↦ by
    change (ε - c) ^ 2 ≤ (t - c) ^ 2
    exact pow_le_pow_left₀ (sub_nonneg.mpr hcε.le) (by linarith) 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P.diag (u : ℋ))
    (Eventually.of_forall fun t ↦ sq_nonneg (t - c)) hint_sub ((ε - c) ^ 2)
  have hmeas_mono : (P.diag (u : ℋ)).real (Set.Ioi ε) ≤
      (P.diag (u : ℋ)).real {t : ℝ | (ε - c) ^ 2 ≤ (t - c) ^ 2} :=
    measureReal_mono hsub_set
  have hpos : 0 < (ε - c) ^ 2 := sq_pos_of_pos (sub_pos.mpr hcε)
  rw [hcompl, hproj_norm, le_div_iff₀ hpos, mul_comm, ← hint_eq]
  exact (mul_le_mul_of_nonneg_left hmeas_mono hpos.le).trans hmarkov

end WithCompleteSpace

end PerturbationAndSpectralTail

end Papers.arxiv_2310_02856
end
