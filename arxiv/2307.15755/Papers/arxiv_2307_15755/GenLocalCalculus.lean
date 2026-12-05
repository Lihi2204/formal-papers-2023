module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hector Carmenate, Paul Bosch, Juan E.
   Nápoles, José M. Sigarreta, "Generalized Bernoulli Differential Equation", arXiv:2307.15755
   (v1), https://arxiv.org/abs/2307.15755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Generalized Local Fractional Derivative and Calculus Rules

Formalizes the generalized local derivative $G_T^\alpha f$ with kernel $T(t, \alpha)$, its
interval-endpoint limit filters, its specialization to the conformable and related fractional
kernels, its comparison with classical iterated and first-order derivatives, the algebraic calculus
rules (linearity, product, quotient, constants, real and negative-integer powers), and the chain
rule for `arXiv:2307.15755v1`.

## Main declarations

* `genLocalDiffQuot`, `genLocalFilter`, `HasGenLocalDerivWithinAt`,
  `GenLocalDifferentiableWithinAt`, `genLocalDerivWithin`:
  generalized local difference quotient, punctured-within filter on intervals (supporting interior
  and endpoint one-sided limits), differentiability predicates, and totalized derivative operator.
* `conformableKernel`, `khalilKernel`, `almeidaKernel`, `nonconformableExpKernel`,
  `atanganaBetaKernel`, `hasGenLocalDerivWithinAt_conformableKernel_iff_hasConformableDerivAt`:
  standard kernels and equivalence with `HasConformableDerivAt` for `0 < α ≤ 1` on `(0, ∞)`.
* `hasGenLocalDerivWithinAt_of_contDiffOn`, `hasGenLocalDerivWithinAt_of_contDiffAt`,
  `hasGenLocalDerivWithinAt_iff_hasDerivWithinAt`, `genLocalDerivWithin_eq_smul_derivWithin`:
  higher-order `C^⌈α⌉` Taylor comparison and first-order equivalence for `0 < α ≤ 1`.
* `HasGenLocalDerivWithinAt.linear_comb`, `HasGenLocalDerivWithinAt.mul`,
  `HasGenLocalDerivWithinAt.div`, `hasGenLocalDerivWithinAt_const`,
  `hasGenLocalDerivWithinAt_rpow_pochhammer`, `hasGenLocalDerivWithinAt_rpow_gamma`,
  `hasGenLocalDerivWithinAt_zpow_neg`, `HasDerivAt.comp_hasGenLocalDerivWithinAt`:
  linearity, product, quotient, constant, real-power, negative-integer-power, and chain rules.

## Source correspondence

* `main.tex` (`arXiv:2307.15755v1`, Section 2, lines 142–236):
  * `\label{d:g0}`: `genLocalDiffQuot`, `genLocalFilter`, `genLocalFilter_Icc_left`,
    `genLocalFilter_Icc_right`, `genLocalFilter_Ici_left`, `HasGenLocalDerivWithinAt`,
    `GenLocalDifferentiableWithinAt`, `genLocalDerivWithin`.
  * `\label{d:g}` and lines 143–148: `conformableKernel`, `khalilKernel`, `almeidaKernel`,
    `nonconformableExpKernel`, `atanganaBetaKernel`,
    `hasGenLocalDerivWithinAt_conformableKernel_iff_hasConformableDerivAt`.
  * `\label{t:comp}`: `hasGenLocalDerivWithinAt_of_contDiffOn`,
    `hasGenLocalDerivWithinAt_of_contDiffAt`, `hasGenLocalDerivWithinAt_iff_hasDerivWithinAt`,
    `hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real`,
    `genLocalDifferentiableWithinAt_iff_differentiableWithinAt`,
    `genLocalDerivWithin_eq_smul_derivWithin`, `genLocalDerivWithin_eq_mul_derivWithin`.
  * `\label{t:prop}`: `HasGenLocalDerivWithinAt.linear_comb`, `HasGenLocalDerivWithinAt.mul`,
    `HasGenLocalDerivWithinAt.div`, `hasGenLocalDerivWithinAt_const`,
    `hasGenLocalDerivWithinAt_rpow_pochhammer`, `hasGenLocalDerivWithinAt_rpow_gamma`,
    `hasGenLocalDerivWithinAt_zpow_neg`.
  * `\label{t:chain}`: `HasDerivAt.comp_hasGenLocalDerivWithinAt`,
    `HasDerivAt.comp_hasGenLocalDerivWithinAt_real`.

## Notes

Routine domain hypotheses (`I ⊆ Set.Ioi 0` for real powers, `ContDiffOn` for the higher-order
Taylor comparison, and non-pole side conditions `p - ⌈α⌉ + 1 ∉ ℤ≤0` for the Gamma-ratio power law,
alongside the universally valid Pochhammer form `hasGenLocalDerivWithinAt_rpow_pochhammer`) are
stated explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2307_15755

open Filter Set
open scoped ContDiff Nat Topology

/-! ### 1. Generalized Local Difference Quotient, Filter, and Derivative Operator -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Generalized local difference quotient of order `α` for `f : ℝ → E` with kernel `T` at base
point `t` and step `h`. At `h = 0` with `0 < α`, totalized inversion yields `0`. -/
noncomputable def genLocalDiffQuot (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t h : ℝ) : E :=
  (h ^ Nat.ceil α)⁻¹ • ∑ k ∈ Finset.range (Nat.ceil α + 1),
    ((-1 : ℝ) ^ k * (Nat.choose (Nat.ceil α) k : ℝ)) • f (t - (k : ℝ) * h * T t α)

/-- Definitional unfolding formula for `genLocalDiffQuot`. -/
theorem genLocalDiffQuot_def (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t h : ℝ) :
    genLocalDiffQuot T α f t h =
      (h ^ Nat.ceil α)⁻¹ • ∑ k ∈ Finset.range (Nat.ceil α + 1),
        ((-1 : ℝ) ^ k * (Nat.choose (Nat.ceil α) k : ℝ)) • f (t - (k : ℝ) * h * T t α) := rfl

/-- Pointwise evaluation formula for `genLocalDiffQuot`. -/
@[simp, grind =]
theorem genLocalDiffQuot_apply (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (t h : ℝ) :
    genLocalDiffQuot T α f t h =
      (h ^ Nat.ceil α)⁻¹ • ∑ k ∈ Finset.range (Nat.ceil α + 1),
        ((-1 : ℝ) ^ k * (Nat.choose (Nat.ceil α) k : ℝ)) • f (t - (k : ℝ) * h * T t α) := rfl

/-- Scalar division form of `genLocalDiffQuot` for real-valued functions. -/
theorem genLocalDiffQuot_real_apply (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ) (t h : ℝ) :
    genLocalDiffQuot T α f t h =
      (∑ k ∈ Finset.range (Nat.ceil α + 1),
        (-1 : ℝ) ^ k * (Nat.choose (Nat.ceil α) k : ℝ) * f (t - (k : ℝ) * h * T t α)) /
        h ^ Nat.ceil α := by
  simp only [genLocalDiffQuot_apply, smul_eq_mul, div_eq_inv_mul]

/-- Punctured neighborhood filter at `0` for steps `h` keeping all stencil nodes
`t - k * h * T t α` (`0 ≤ k ≤ Nat.ceil α`) inside `I`. -/
def genLocalFilter (T : ℝ → ℝ → ℝ) (α : ℝ) (I : Set ℝ) (t : ℝ) : Filter ℝ :=
  nhdsWithin 0
    {h : ℝ | h ≠ 0 ∧ ∀ k ∈ Finset.range (Nat.ceil α + 1), t - (k : ℝ) * h * T t α ∈ I}

/-- Definitional characterization of `genLocalFilter`. -/
theorem genLocalFilter_def (T : ℝ → ℝ → ℝ) (α : ℝ) (I : Set ℝ) (t : ℝ) :
    genLocalFilter T α I t =
      nhdsWithin 0
        {h : ℝ | h ≠ 0 ∧ ∀ k ∈ Finset.range (Nat.ceil α + 1), t - (k : ℝ) * h * T t α ∈ I} :=
  rfl

private lemma genLocalFilter_le_nhds (T : ℝ → ℝ → ℝ) (α : ℝ) (I : Set ℝ) (t : ℝ) :
    genLocalFilter T α I t ≤ 𝓝 0 := by
  rw [genLocalFilter_def]
  exact nhdsWithin_le_nhds

private lemma self_mem_genLocalFilter (T : ℝ → ℝ → ℝ) (α : ℝ) (I : Set ℝ) (t : ℝ) :
    {h : ℝ | h ≠ 0 ∧ ∀ k ∈ Finset.range (Nat.ceil α + 1), t - (k : ℝ) * h * T t α ∈ I} ∈
      genLocalFilter T α I t := by
  rw [genLocalFilter_def]
  exact self_mem_nhdsWithin

/-- At an interior point `t ∈ interior I`, the generalized local filter coincides with the
punctured neighborhood filter `𝓝[≠] 0`. -/
theorem genLocalFilter_eq_nhdsNE_of_mem_interior {T : ℝ → ℝ → ℝ} {α : ℝ} {I : Set ℝ} {t : ℝ}
    (ht : t ∈ interior I) :
    genLocalFilter T α I t = nhdsWithin 0 {0}ᶜ := by
  have hI : I ∈ 𝓝 t := mem_interior_iff_mem_nhds.mp ht
  have hstencil :
      {h : ℝ | ∀ k ∈ Finset.range (Nat.ceil α + 1), t - (k : ℝ) * h * T t α ∈ I} ∈
        𝓝 (0 : ℝ) := by
    rw [← Filter.eventually_iff, Finset.eventually_all]
    intro k _
    have hcont : Continuous (fun h : ℝ ↦ t - (k : ℝ) * h * T t α) := by fun_prop
    have htend : Tendsto (fun h : ℝ ↦ t - (k : ℝ) * h * T t α) (𝓝 0) (𝓝 t) := by
      simpa using hcont.tendsto 0
    exact htend.eventually hI
  rw [genLocalFilter_def]
  have hset :
      {h : ℝ | h ≠ 0 ∧ ∀ k ∈ Finset.range (Nat.ceil α + 1), t - (k : ℝ) * h * T t α ∈ I} =
        {0}ᶜ ∩
          {h : ℝ | ∀ k ∈ Finset.range (Nat.ceil α + 1), t - (k : ℝ) * h * T t α ∈ I} := by
    ext h
    simp
  rw [hset, inter_comm]
  exact nhdsWithin_inter_of_mem (nhdsWithin_le_nhds hstencil)

private lemma stencil_bound {k : ℕ} {M T y L : ℝ} (hk : (k : ℝ) ≤ M) (hM : 0 < M)
    (hT : 0 < T) (hy0 : 0 ≤ y) (hyL : y ≤ L / (M * T)) :
    0 ≤ (k : ℝ) * y * T ∧ (k : ℝ) * y * T ≤ L := by
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  refine ⟨mul_nonneg (mul_nonneg hk0 hy0) hT.le, ?_⟩
  calc
    (k : ℝ) * y * T ≤ M * y * T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hy0) hT.le
    _ = y * (M * T) := by ring
    _ ≤ (L / (M * T)) * (M * T) := mul_le_mul_of_nonneg_right hyL (mul_pos hM hT).le
    _ = L := div_mul_cancel₀ _ (mul_pos hM hT).ne'

/-- At the left endpoint `a` of a nondegenerate closed interval `[a, b]` (`0 < α`, `0 < T a α`),
the generalized local filter specializes to the left-hand limit `h → 0⁻`. -/
theorem genLocalFilter_Icc_left {T : ℝ → ℝ → ℝ} {α a b : ℝ} (hα : 0 < α) (hab : a < b)
    (hT : 0 < T a α) :
    genLocalFilter T α (Set.Icc a b) a = nhdsWithin 0 (Set.Iio 0) := by
  set m := Nat.ceil α
  have hm : 0 < m := Nat.ceil_pos.mpr hα
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let δ := (b - a) / ((m : ℝ) * T a α)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (mul_pos hm_pos hT)
  rw [genLocalFilter_def, nhdsWithin_eq_iff_eventuallyEqSet]
  filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hδ)] with h hh
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hmem⟩
    have h1 := (hmem 1 (Finset.mem_range.mpr (Nat.succ_le_succ hm))).1
    simp only [Nat.cast_one, one_mul] at h1
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left (by linarith only [h1]) hT) hne
  · intro hlt
    have hlt' : h < 0 := Set.mem_Iio.mp hlt
    refine ⟨hlt'.ne, fun k hk ↦ ?_⟩
    have hkm : (k : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hb := stencil_bound hkm hm_pos hT (neg_nonneg.mpr hlt'.le)
      (neg_lt.mp (Set.mem_Ioi.mp hh)).le
    exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩

/-- At the right endpoint `b` of a nondegenerate closed interval `[a, b]` (`0 < α`, `0 < T b α`),
the generalized local filter specializes to the right-hand limit `h → 0⁺`. -/
theorem genLocalFilter_Icc_right {T : ℝ → ℝ → ℝ} {α a b : ℝ} (hα : 0 < α) (hab : a < b)
    (hT : 0 < T b α) :
    genLocalFilter T α (Set.Icc a b) b = nhdsWithin 0 (Set.Ioi 0) := by
  set m := Nat.ceil α
  have hm : 0 < m := Nat.ceil_pos.mpr hα
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let δ := (b - a) / ((m : ℝ) * T b α)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (mul_pos hm_pos hT)
  rw [genLocalFilter_def, nhdsWithin_eq_iff_eventuallyEqSet]
  filter_upwards [Iio_mem_nhds hδ] with h hh
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, hmem⟩
    have h1 := (hmem 1 (Finset.mem_range.mpr (Nat.succ_le_succ hm))).2
    simp only [Nat.cast_one, one_mul] at h1
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left (by linarith only [h1]) hT) hne.symm
  · intro hgt
    have hgt' : 0 < h := Set.mem_Ioi.mp hgt
    refine ⟨hgt'.ne', fun k hk ↦ ?_⟩
    have hkm : (k : ℝ) ≤ (m : ℝ) :=
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hb := stencil_bound hkm hm_pos hT hgt'.le (le_of_lt (Set.mem_Iio.mp hh))
    exact ⟨by linarith only [hb.2], by linarith only [hb.1]⟩

/-- At the left endpoint `a` of `[a, ∞)` (`0 < α`, `0 < T a α`), the generalized local filter
coincides with the left-hand limit `h → 0⁻`. -/
theorem genLocalFilter_Ici_left {T : ℝ → ℝ → ℝ} {α a : ℝ} (hα : 0 < α) (hT : 0 < T a α) :
    genLocalFilter T α (Set.Ici a) a = nhdsWithin 0 (Set.Iio 0) := by
  set m := Nat.ceil α
  have hm : 0 < m := Nat.ceil_pos.mpr hα
  rw [genLocalFilter_def]
  congr 1
  ext h
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_Iio]
  constructor
  · rintro ⟨hne, hmem⟩
    have h1 := hmem 1 (Finset.mem_range.mpr (Nat.succ_le_succ hm))
    simp only [Nat.cast_one, one_mul] at h1
    exact lt_of_le_of_ne (nonpos_of_mul_nonpos_left (by linarith only [h1]) hT) hne
  · intro hlt
    refine ⟨hlt.ne, fun k _ ↦ ?_⟩
    have hnonpos : (k : ℝ) * h * T a α ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hlt.le)
        hT.le
    linarith only [hnonpos]

/-- On a nontrivial interval `I` with `t ∈ I` and `0 < T t α`, the generalized local filter at
`t` is nontrivial (`NeBot`). -/
theorem genLocalFilter_neBot {T : ℝ → ℝ → ℝ} {α : ℝ} {I : Set ℝ} {t : ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (ht : t ∈ I) (hT : 0 < T t α) :
    (genLocalFilter T α I t).NeBot := by
  obtain ⟨s, hs, hst⟩ := hIn.exists_ne t
  set m := Nat.ceil α
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [genLocalFilter_def, ← mem_closure_iff_nhdsWithin_neBot]
  rcases hst.lt_or_gt with hlt | hgt
  · let δ := (t - s) / (((m : ℝ) + 1) * T t α)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (mul_pos hm1 hT)
    have hsub : Set.Ioo 0 δ ⊆
        {h : ℝ | h ≠ 0 ∧ ∀ k ∈ Finset.range (m + 1), t - (k : ℝ) * h * T t α ∈ I} := by
      intro h hh
      refine ⟨hh.1.ne', fun k hk ↦ hI.out hs ht ?_⟩
      have hk_le : (k : ℝ) ≤ (m : ℝ) + 1 := by
        have hk' : k ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
        exact_mod_cast hk'
      have hb := stencil_bound hk_le hm1 hT hh.1.le hh.2.le
      exact ⟨by linarith only [hb.2], by linarith only [hb.1]⟩
    exact closure_mono hsub (by rw [closure_Ioo hδ.ne]; exact ⟨le_rfl, hδ.le⟩)
  · let δ := (s - t) / (((m : ℝ) + 1) * T t α)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) (mul_pos hm1 hT)
    have hsub : Set.Ioo (-δ) 0 ⊆
        {h : ℝ | h ≠ 0 ∧ ∀ k ∈ Finset.range (m + 1), t - (k : ℝ) * h * T t α ∈ I} := by
      intro h hh
      refine ⟨hh.2.ne, fun k hk ↦ hI.out ht hs ?_⟩
      have hk_le : (k : ℝ) ≤ (m : ℝ) + 1 := by
        have hk' : k ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
        exact_mod_cast hk'
      have hb := stencil_bound hk_le hm1 hT (neg_nonneg.mpr hh.2.le) (neg_lt.mp hh.1).le
      exact ⟨by linarith only [hb.1], by linarith only [hb.2]⟩
    exact closure_mono hsub
      (by rw [closure_Ioo (neg_lt_zero.mpr hδ).ne]; exact ⟨neg_nonpos.mpr hδ.le, le_rfl⟩)

/-- `f : ℝ → E` has generalized local derivative `f'` of order `α` within `I` at `t` with kernel
`T` when the generalized local difference quotient tends to `f'` along `genLocalFilter T α I t`. -/
def HasGenLocalDerivWithinAt (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (I : Set ℝ) (f' : E)
    (t : ℝ) : Prop :=
  Filter.Tendsto (genLocalDiffQuot T α f t) (genLocalFilter T α I t) (nhds f')

/-- Definitional characterization of `HasGenLocalDerivWithinAt`. -/
theorem hasGenLocalDerivWithinAt_def {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {I : Set ℝ} {f' : E}
    {t : ℝ} :
    HasGenLocalDerivWithinAt T α f I f' t ↔
      Filter.Tendsto (genLocalDiffQuot T α f t) (genLocalFilter T α I t) (𝓝 f') :=
  Iff.rfl

/-- Uniqueness of the generalized local derivative on a nontrivial interval `I` when `t ∈ I`
and `0 < T t α`. -/
theorem HasGenLocalDerivWithinAt.unique {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {I : Set ℝ}
    {f₁' f₂' : E} {t : ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial) (ht : t ∈ I)
    (hT : 0 < T t α) (h₁ : HasGenLocalDerivWithinAt T α f I f₁' t)
    (h₂ : HasGenLocalDerivWithinAt T α f I f₂' t) : f₁' = f₂' := by
  have : (genLocalFilter T α I t).NeBot := genLocalFilter_neBot hI hIn ht hT
  exact tendsto_nhds_unique h₁ h₂

/-- Congruence of `HasGenLocalDerivWithinAt` under eventual equality within `I` at `t`. -/
theorem HasGenLocalDerivWithinAt.congr_of_eventuallyEq {T : ℝ → ℝ → ℝ} {α : ℝ} {f₁ f₂ : ℝ → E}
    {I : Set ℝ} {f' : E} {t : ℝ} (hf : f₁ =ᶠ[𝓝[I] t] f₂)
    (h : HasGenLocalDerivWithinAt T α f₁ I f' t) :
    HasGenLocalDerivWithinAt T α f₂ I f' t := by
  refine h.congr' ?_
  have hmem := eventually_nhdsWithin_iff.mp hf
  have hcont : ∀ k ∈ Finset.range (Nat.ceil α + 1),
      ∀ᶠ h in genLocalFilter T α I t,
        t - (k : ℝ) * h * T t α ∈ I →
          f₁ (t - (k : ℝ) * h * T t α) = f₂ (t - (k : ℝ) * h * T t α) :=
    fun k _ ↦ by
      have hc : Continuous (fun h : ℝ ↦ t - (k : ℝ) * h * T t α) := by fun_prop
      have htend : Tendsto (fun h : ℝ ↦ t - (k : ℝ) * h * T t α) (𝓝 0) (𝓝 t) := by
        simpa using hc.tendsto 0
      exact (htend.mono_left (genLocalFilter_le_nhds T α I t)).eventually hmem
  rw [← Finset.eventually_all] at hcont
  filter_upwards [self_mem_genLocalFilter T α I t, hcont] with h hh heq
  simp only [genLocalDiffQuot_apply]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [heq k hk (hh.2 k hk)]

/-- Monotonicity of `HasGenLocalDerivWithinAt` under shrinking the domain `J ⊆ I`. -/
theorem HasGenLocalDerivWithinAt.mono {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {I J : Set ℝ} {f' : E}
    {t : ℝ} (h : HasGenLocalDerivWithinAt T α f I f' t) (hJI : J ⊆ I) :
    HasGenLocalDerivWithinAt T α f J f' t := by
  rw [hasGenLocalDerivWithinAt_def, genLocalFilter_def] at h ⊢
  refine h.mono_left (nhdsWithin_mono 0 ?_)
  rintro h ⟨hne, hmem⟩
  exact ⟨hne, fun k hk ↦ hJI (hmem k hk)⟩

/-- `f : ℝ → E` is `G_T^α`-differentiable within `I` at `t` if it admits a generalized local
derivative within `I` at `t`. -/
def GenLocalDifferentiableWithinAt (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (I : Set ℝ)
    (t : ℝ) : Prop :=
  ∃ f' : E, HasGenLocalDerivWithinAt T α f I f' t

/-- Definitional characterization of `GenLocalDifferentiableWithinAt`. -/
theorem genLocalDifferentiableWithinAt_def {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E} {I : Set ℝ}
    {t : ℝ} :
    GenLocalDifferentiableWithinAt T α f I t ↔
      ∃ f' : E, HasGenLocalDerivWithinAt T α f I f' t :=
  Iff.rfl

/-- Witness constructor for `GenLocalDifferentiableWithinAt`. -/
theorem HasGenLocalDerivWithinAt.genLocalDifferentiableWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → E} {I : Set ℝ} {f' : E} {t : ℝ} (h : HasGenLocalDerivWithinAt T α f I f' t) :
    GenLocalDifferentiableWithinAt T α f I t :=
  ⟨f', h⟩

/-- The generalized local derivative of order `α` of `f : ℝ → E` within `I` at `t`, with
totalized fallback `0` when `f` is not `G_T^α`-differentiable within `I` at `t`. -/
noncomputable def genLocalDerivWithin (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (I : Set ℝ)
    (t : ℝ) : E := by
  classical exact if h : GenLocalDifferentiableWithinAt T α f I t then h.choose else 0

/-- Explicit `if`-`then`-`else` unfolding formula for `genLocalDerivWithin`. -/
theorem genLocalDerivWithin_def (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E) (I : Set ℝ) (t : ℝ)
    [Decidable (GenLocalDifferentiableWithinAt T α f I t)] :
    genLocalDerivWithin T α f I t =
      if h : GenLocalDifferentiableWithinAt T α f I t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `genLocalDerivWithin T α f I t` satisfies `HasGenLocalDerivWithinAt` whenever
`GenLocalDifferentiableWithinAt T α f I t` holds. -/
theorem GenLocalDifferentiableWithinAt.hasGenLocalDerivWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → E} {I : Set ℝ} {t : ℝ} (h : GenLocalDifferentiableWithinAt T α f I t) :
    HasGenLocalDerivWithinAt T α f I (genLocalDerivWithin T α f I t) t := by
  classical
  rw [genLocalDerivWithin_def, dite_eq_left h]
  exact h.choose_spec

/-- Any generalized local derivative `f'` of `f` within a nontrivial interval `I` at `t ∈ I`
with `0 < T t α` equals `genLocalDerivWithin T α f I t`. -/
theorem HasGenLocalDerivWithinAt.genLocalDerivWithin {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E}
    {I : Set ℝ} {f' : E} {t : ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial) (ht : t ∈ I)
    (hT : 0 < T t α) (h : HasGenLocalDerivWithinAt T α f I f' t) :
    genLocalDerivWithin T α f I t = f' :=
  h.genLocalDifferentiableWithinAt.hasGenLocalDerivWithinAt.unique hI hIn ht hT h

/-- Totalized fallback: `genLocalDerivWithin T α f I t = 0` when `f` is not
`G_T^α`-differentiable within `I` at `t`. -/
theorem genLocalDerivWithin_zero_of_not_genLocalDifferentiableWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → E} {I : Set ℝ} {t : ℝ} (h : ¬ GenLocalDifferentiableWithinAt T α f I t) :
    genLocalDerivWithin T α f I t = 0 := by
  classical
  rw [genLocalDerivWithin_def, dite_eq_right h]

end Defs

/-! ### 2. Standard Kernels and Conformable Specialization -/

section Kernels

/-- Conformable kernel `T(t, α) = t ^ (⌈α⌉ - α)` defining the higher-order conformable
derivative `G^α`. -/
noncomputable def conformableKernel (t α : ℝ) : ℝ :=
  t ^ ((Nat.ceil α : ℝ) - α)

/-- Unfolding formula for `conformableKernel`. -/
theorem conformableKernel_def (t α : ℝ) :
    conformableKernel t α = t ^ ((Nat.ceil α : ℝ) - α) := rfl

/-- Khalil conformable kernel `T(t, α) = t ^ (1 - α)` (`0 < α ≤ 1`). -/
noncomputable def khalilKernel (t α : ℝ) : ℝ :=
  t ^ (1 - α)

/-- Unfolding formula for `khalilKernel`. -/
theorem khalilKernel_def (t α : ℝ) :
    khalilKernel t α = t ^ (1 - α) := rfl

/-- Almeida general conformable kernel `T(t, α) = k(t) ^ (1 - α)`. -/
noncomputable def almeidaKernel (k : ℝ → ℝ) (t α : ℝ) : ℝ :=
  k t ^ (1 - α)

/-- Unfolding formula for `almeidaKernel`. -/
theorem almeidaKernel_def (k : ℝ → ℝ) (t α : ℝ) :
    almeidaKernel k t α = k t ^ (1 - α) := rfl

/-- Non-conformable exponential kernel `T(t, α) = exp (t ^ (-α))`. -/
noncomputable def nonconformableExpKernel (t α : ℝ) : ℝ :=
  Real.exp (t ^ (-α))

/-- Unfolding formula for `nonconformableExpKernel`. -/
theorem nonconformableExpKernel_def (t α : ℝ) :
    nonconformableExpKernel t α = Real.exp (t ^ (-α)) := rfl

/-- Atangana beta kernel `T(t, α) = (t + (Γ α)⁻¹) ^ (1 - α)`. -/
noncomputable def atanganaBetaKernel (t α : ℝ) : ℝ :=
  (t + (Real.Gamma α)⁻¹) ^ (1 - α)

/-- Unfolding formula for `atanganaBetaKernel`. -/
theorem atanganaBetaKernel_def (t α : ℝ) :
    atanganaBetaKernel t α = (t + (Real.Gamma α)⁻¹) ^ (1 - α) := rfl

/-- For `0 < α ≤ 1`, `conformableKernel t α` agrees with `khalilKernel t α`. -/
theorem conformableKernel_eq_khalilKernel {t α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    conformableKernel t α = khalilKernel t α := by
  have hceil : Nat.ceil α = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hα1)) (Nat.ceil_pos.mpr hα0)
  simp [conformableKernel_def, khalilKernel_def, hceil]

/-- Positivity of `conformableKernel t α` for `0 < t`. -/
theorem conformableKernel_pos {t : ℝ} (ht : 0 < t) (α : ℝ) : 0 < conformableKernel t α :=
  Real.rpow_pos_of_pos ht _

/-- Positivity of `khalilKernel t α` for `0 < t`. -/
theorem khalilKernel_pos {t : ℝ} (ht : 0 < t) (α : ℝ) : 0 < khalilKernel t α :=
  Real.rpow_pos_of_pos ht _

/-- Positivity of `nonconformableExpKernel t α` for all `t α : ℝ`. -/
theorem nonconformableExpKernel_pos (t α : ℝ) : 0 < nonconformableExpKernel t α :=
  Real.exp_pos _

/-- Positivity of `atanganaBetaKernel t α` for `0 < t` and `0 < α`. -/
theorem atanganaBetaKernel_pos {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    0 < atanganaBetaKernel t α :=
  Real.rpow_pos_of_pos (add_pos ht (inv_pos.mpr (Real.Gamma_pos_of_pos hα))) _

end Kernels

/-! ### 3. Comparison with Classical Iterated and First-Order Derivatives -/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sum_neg_one_pow_choose_mul_pow (m j : ℕ) (hj : j ≤ m) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (k : ℝ) ^ j =
      if j = m then (-1 : ℝ) ^ m * (m ! : ℝ) else 0 := by
  induction m generalizing j with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp
  | succ m ih =>
    have hsplit : ∀ P : ℕ → ℝ,
        ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ k * (Nat.choose (m + 1) k : ℝ) * P k =
          -∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (P (k + 1) - P k) := by
      intro P
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, mul_one]
      have hR1 :
          ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * P k =
            (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) * P (k + 1)) +
              P 0 := by
        rw [Finset.sum_range_succ']
        simp
      have hR2 :
          ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * P (k + 1) =
            (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * P (k + 1)) +
              (-1 : ℝ) ^ m * P (m + 1) := by
        rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
      have hR :
          -∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (P (k + 1) - P k) =
            (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * P k) -
              ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * P (k + 1) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hR, hR1, hR2]
      have hmid :
          ∑ k ∈ Finset.range m,
              (-1 : ℝ) ^ (k + 1) * (Nat.choose (m + 1) (k + 1) : ℝ) * P (k + 1) =
            (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) * P (k + 1)) -
              ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * P (k + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
        ring
      rw [hmid, pow_succ]
      ring
    rw [hsplit (fun k ↦ (k : ℝ) ^ j)]
    rcases j with _ | j'
    · simp
    · have hdiff : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (j' + 1) - (k : ℝ) ^ (j' + 1) =
          ∑ i ∈ Finset.range (j' + 1), (Nat.choose (j' + 1) i : ℝ) * (k : ℝ) ^ i := by
        intro k
        have hp : ((k + 1 : ℕ) : ℝ) ^ (j' + 1) =
            ∑ i ∈ Finset.range (j' + 2), (k : ℝ) ^ i * (1 : ℝ) ^ (j' + 1 - i) *
              (Nat.choose (j' + 1) i : ℝ) := by
          push_cast
          exact add_pow (k : ℝ) 1 (j' + 1)
        rw [hp, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
          Nat.cast_one, mul_one, add_sub_cancel_right]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
      have hsum :
          -∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
              (((k + 1 : ℕ) : ℝ) ^ (j' + 1) - (k : ℝ) ^ (j' + 1)) =
            -∑ i ∈ Finset.range (j' + 1), (Nat.choose (j' + 1) i : ℝ) *
              ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (k : ℝ) ^ i := by
        congr 1
        simp_rw [hdiff, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum]
      have hj'm : j' ≤ m := Nat.succ_le_succ_iff.mp hj
      rcases lt_or_eq_of_le hj'm with hlt | heq
      · have hzero : ∀ i ∈ Finset.range (j' + 1), (Nat.choose (j' + 1) i : ℝ) *
            ∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (k : ℝ) ^ i = 0 := by
          intro i hi
          have him : i < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hlt
          rw [ih i him.le]
          simp [him.ne]
        rw [Finset.sum_eq_zero hzero, neg_zero]
        simp [hlt.ne]
      · rw [heq]
        have hterm :
            ∑ i ∈ Finset.range (m + 1), (Nat.choose (m + 1) i : ℝ) *
                ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (k : ℝ) ^ i =
              (Nat.choose (m + 1) m : ℝ) * ((-1 : ℝ) ^ m * (m ! : ℝ)) := by
          rw [Finset.sum_eq_single m]
          · rw [ih m le_rfl]
            simp
          · intro i hi him
            rw [ih i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
            simp [him]
          · intro hm_not
            exact False.elim (hm_not (Finset.mem_range.mpr (Nat.lt_succ_self m)))
        rw [hterm, Nat.choose_succ_self_right, Nat.factorial_succ]
        simp only [↓reduceIte, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        ring

/-- For an interval (`I.OrdConnected`) containing `t`, `0 < T t α`, and `f` of class `C^⌈α⌉` on
`I`, `f` is `G_T^α`-differentiable within `I` at `t` with derivative
`T t α ^ ⌈α⌉ • iteratedDerivWithin ⌈α⌉ f I t`. -/
theorem hasGenLocalDerivWithinAt_of_contDiffOn {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E}
    {I : Set ℝ} {t : ℝ} (hI : I.OrdConnected) (ht : t ∈ I) (hT : 0 < T t α)
    (hf : ContDiffOn ℝ (Nat.ceil α) f I) :
    HasGenLocalDerivWithinAt T α f I
      (T t α ^ Nat.ceil α • iteratedDerivWithin (Nat.ceil α) f I t) t := by
  set m := Nat.ceil α
  have htay := taylor_tendsto hI.convex ht hf
  let P : ℝ → E := fun x ↦ taylorWithinEval f m I t x
  let R : ℝ → E := fun x ↦ f x - P x
  have hpoly : ∀ h : ℝ, h ≠ 0 →
      (h ^ m)⁻¹ • ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) • P (t - (k : ℝ) * h * T t α) =
        T t α ^ m • iteratedDerivWithin m f I t := by
    intro h hne
    have hsum1 :
        ∑ k ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) • P (t - (k : ℝ) * h * T t α) =
          ∑ j ∈ Finset.range (m + 1),
            (((j ! : ℝ)⁻¹ * (-1 : ℝ) ^ j * h ^ j * T t α ^ j) *
              ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (k : ℝ) ^ j) •
              iteratedDerivWithin j f I t := by
      simp_rw [P, taylor_within_apply, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsub : t - (k : ℝ) * h * T t α - t = -((k : ℝ) * h * T t α) := by ring
      rw [hsub]
      have hpow : (-((k : ℝ) * h * T t α)) ^ j =
          (-1 : ℝ) ^ j * (k : ℝ) ^ j * h ^ j * T t α ^ j := by
        rw [show -((k : ℝ) * h * T t α) = (-1 : ℝ) * (k : ℝ) * h * T t α by ring]
        simp only [mul_pow]
      rw [hpow]
      ring
    rw [hsum1, Finset.sum_eq_single m]
    · rw [sum_neg_one_pow_choose_mul_pow m m le_rfl]
      simp only [↓reduceIte, smul_smul]
      congr 1
      have hmfact : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hhpow : h ^ m ≠ 0 := pow_ne_zero m hne
      have hneg1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← mul_pow]
        simp
      calc
        (h ^ m)⁻¹ * (((m ! : ℝ)⁻¹ * (-1 : ℝ) ^ m * h ^ m * T t α ^ m) *
            ((-1 : ℝ) ^ m * (m ! : ℝ)))
          = ((h ^ m)⁻¹ * h ^ m) * (((m ! : ℝ)⁻¹ * (m ! : ℝ)) *
              ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * T t α ^ m) := by ring
        _ = T t α ^ m := by rw [inv_mul_cancel₀ hhpow, inv_mul_cancel₀ hmfact, hneg1]; ring
    · intro j hj hjm
      rw [sum_neg_one_pow_choose_mul_pow m j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      simp [hjm]
    · intro hm_not
      exact False.elim (hm_not (Finset.mem_range.mpr (Nat.lt_succ_self m)))
  have hrem_k : ∀ k ∈ Finset.range (m + 1),
      Filter.Tendsto (fun h : ℝ ↦ ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) •
          ((h ^ m)⁻¹ • R (t - (k : ℝ) * h * T t α)))
        (genLocalFilter T α I t) (𝓝 0) := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · refine tendsto_const_nhds.congr fun h ↦ ?_
      simp [R, P]
    · let c : ℝ := -((k : ℝ) * T t α)
      have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hk0) hT.ne')
      have hmap : Filter.Tendsto (fun h : ℝ ↦ t - (k : ℝ) * h * T t α)
          (genLocalFilter T α I t) (𝓝[I] t) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hcont : Continuous (fun h : ℝ ↦ t - (k : ℝ) * h * T t α) := by fun_prop
          have htend : Tendsto (fun h : ℝ ↦ t - (k : ℝ) * h * T t α) (𝓝 0) (𝓝 t) := by
            simpa using hcont.tendsto 0
          exact htend.mono_left (genLocalFilter_le_nhds T α I t)
        · filter_upwards [self_mem_genLocalFilter T α I t] with h hh
          exact hh.2 k hk
      have htend := ((continuous_const_smul
          (((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) * c ^ m)).tendsto 0).comp
        (htay.comp hmap)
      rw [smul_zero] at htend
      refine htend.congr fun h ↦ ?_
      simp only [Function.comp_def, R, P, smul_smul]
      congr 1
      have hsub : t - (k : ℝ) * h * T t α - t = c * h := by simp only [c]; ring
      rw [hsub, mul_pow, mul_inv]
      calc
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * c ^ m * ((c ^ m)⁻¹ * (h ^ m)⁻¹)
          = (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (c ^ m * (c ^ m)⁻¹) * (h ^ m)⁻¹ := by ring
        _ = (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * (h ^ m)⁻¹ := by
          rw [mul_inv_cancel₀ (pow_ne_zero m hc), mul_one]
  have hrem :
      Filter.Tendsto
        (fun h : ℝ ↦ (h ^ m)⁻¹ • ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) • R (t - (k : ℝ) * h * T t α))
        (genLocalFilter T α I t) (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.range (m + 1)) hrem_k
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr fun h ↦ ?_
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact smul_comm _ (h ^ m)⁻¹ _
  have hadd := (tendsto_const_nhds (x := T t α ^ m • iteratedDerivWithin m f I t)).add hrem
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_genLocalFilter T α I t] with h hh
  have hf_eq : ∀ k, f (t - (k : ℝ) * h * T t α) =
      P (t - (k : ℝ) * h * T t α) + R (t - (k : ℝ) * h * T t α) := fun k ↦ by
    simp [R]
  simp only [genLocalDiffQuot_apply]
  calc
    T t α ^ m • iteratedDerivWithin m f I t +
        (h ^ m)⁻¹ • ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) • R (t - (k : ℝ) * h * T t α)
      = (h ^ m)⁻¹ • ∑ k ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) • P (t - (k : ℝ) * h * T t α) +
          (h ^ m)⁻¹ • ∑ k ∈ Finset.range (m + 1),
            ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) • R (t - (k : ℝ) * h * T t α) := by
          rw [hpoly h hh.1]
    _ = (h ^ m)⁻¹ • ∑ k ∈ Finset.range (m + 1),
          ((-1 : ℝ) ^ k * (Nat.choose m k : ℝ)) • f (t - (k : ℝ) * h * T t α) := by
          rw [← smul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← smul_add, hf_eq k]

/-- Interior `ContDiffAt` version of the higher-order comparison theorem: for `t ∈ interior I`,
`0 < T t α`, and `ContDiffAt ℝ ⌈α⌉ f t`, `f` has generalized local derivative
`T t α ^ ⌈α⌉ • iteratedDeriv ⌈α⌉ f t` within `I` at `t`. -/
theorem hasGenLocalDerivWithinAt_of_contDiffAt {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E}
    {I : Set ℝ} {t : ℝ} (ht : t ∈ interior I) (hT : 0 < T t α)
    (hf : ContDiffAt ℝ (Nat.ceil α) f t) :
    HasGenLocalDerivWithinAt T α f I (T t α ^ Nat.ceil α • iteratedDeriv (Nat.ceil α) f t) t := by
  have hev : (I ∩ {y : ℝ | ContDiffAt ℝ (Nat.ceil α) f y}) ∈ 𝓝 t :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp ht) (hf.eventually (by simp))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  let B := Metric.ball t r
  have hB_cont : ContDiffOn ℝ (Nat.ceil α) f B := fun y hy ↦ (hball hy).2.contDiffWithinAt
  have hB_deriv := hasGenLocalDerivWithinAt_of_contDiffOn (convex_ball t r).ordConnected
    (Metric.mem_ball_self hr) hT hB_cont
  have hB_int : t ∈ interior B := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hr
  have hid : iteratedDerivWithin (Nat.ceil α) f B t = iteratedDeriv (Nat.ceil α) f t :=
    iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn hf
      (Metric.mem_ball_self hr)
  rw [hid] at hB_deriv
  rw [hasGenLocalDerivWithinAt_def, genLocalFilter_eq_nhdsNE_of_mem_interior ht]
  rwa [hasGenLocalDerivWithinAt_def, genLocalFilter_eq_nhdsNE_of_mem_interior hB_int] at hB_deriv

/-- For `0 < α ≤ 1`, `t ∈ I`, and `0 < T t α`, `HasGenLocalDerivWithinAt T α f I f' t` holds if
and only if `f` has ordinary within-domain derivative `(T t α)⁻¹ • f'` at `t`. -/
theorem hasGenLocalDerivWithinAt_iff_hasDerivWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E}
    {I : Set ℝ} {f' : E} {t : ℝ} (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T t α) :
    HasGenLocalDerivWithinAt T α f I f' t ↔ HasDerivWithinAt f ((T t α)⁻¹ • f') I t := by
  have hceil : Nat.ceil α = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast hα1)) (Nat.ceil_pos.mpr hα0)
  have hquot : ∀ h : ℝ, genLocalDiffQuot T α f t h = T t α • slope f t (t - h * T t α) := by
    intro h
    simp only [genLocalDiffQuot_apply, hceil, pow_one, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
      zero_mul, sub_zero, one_smul, Nat.choose_self, neg_one_smul, slope_def_module, smul_smul]
    have hsub : t - h * T t α - t = -(h * T t α) := by ring
    rw [hsub, one_mul, ← sub_eq_add_neg, inv_neg, mul_neg, mul_inv_rev,
      mul_inv_cancel_left₀ hT.ne', neg_smul, ← smul_neg, neg_sub]
  have hphi :
      Filter.Tendsto (fun h : ℝ ↦ t - h * T t α) (genLocalFilter T α I t) (𝓝[I \ {t}] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun h : ℝ ↦ t - h * T t α) := by fun_prop
      have htend : Tendsto (fun h : ℝ ↦ t - h * T t α) (𝓝 0) (𝓝 t) := by
        simpa using hcont.tendsto 0
      exact htend.mono_left (genLocalFilter_le_nhds T α I t)
    · filter_upwards [self_mem_genLocalFilter T α I t] with h hh
      refine ⟨by simpa using hh.2 1 (by simp [hceil]), ?_⟩
      intro heq
      rw [Set.mem_singleton_iff] at heq
      have hmul : h * T t α = 0 := by linarith
      exact hh.1 ((mul_eq_zero.mp hmul).resolve_right hT.ne')
  have hpsi :
      Filter.Tendsto (fun y : ℝ ↦ (t - y) / T t α) (𝓝[I \ {t}] t) (genLocalFilter T α I t) := by
    rw [genLocalFilter_def]
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun y : ℝ ↦ (t - y) / T t α) := by fun_prop
      have h0 : (t - t) / T t α = 0 := by simp
      simpa [h0] using (hcont.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hne : (t - y) / T t α ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hy.2)) hT.ne'
      refine ⟨hne, fun k hk ↦ ?_⟩
      rw [hceil, Finset.mem_range] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk0 | hk1
      · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk0
        simpa using ht
      · obtain rfl : k = 1 := hk1
        have heq : t - (1 : ℝ) * ((t - y) / T t α) * T t α = y := by
          rw [one_mul, div_mul_cancel₀ _ hT.ne']
          ring
        simpa only [Nat.cast_one, heq] using hy.1
  rw [hasGenLocalDerivWithinAt_def, hasDerivWithinAt_iff_tendsto_slope]
  constructor
  · intro h
    have hcomp := ((continuous_const_smul (T t α)⁻¹).tendsto f').comp (h.comp hpsi)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp only [Function.comp_def, hquot, smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
    have heq : t - (t - y) / T t α * T t α = y := by
      rw [div_mul_cancel₀ _ hT.ne']
      ring
    rw [heq]
  · intro h
    have hcomp := ((continuous_const_smul (T t α)).tendsto ((T t α)⁻¹ • f')).comp (h.comp hphi)
    rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_genLocalFilter T α I t] with h _
    simp only [Function.comp_def, hquot]

/-- Scalar version of `hasGenLocalDerivWithinAt_iff_hasDerivWithinAt` for `f : ℝ → ℝ`. -/
theorem hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → ℝ}
    {I : Set ℝ} {f' t : ℝ} (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T t α) :
    HasGenLocalDerivWithinAt T α f I f' t ↔ HasDerivWithinAt f (f' / T t α) I t := by
  simpa [smul_eq_mul, inv_mul_eq_div] using
    hasGenLocalDerivWithinAt_iff_hasDerivWithinAt (E := ℝ) ht hα0 hα1 hT

/-- For `0 < α ≤ 1`, `I ⊆ (0, ∞)`, and an interior point `t ∈ interior I`, the generalized local
derivative with `conformableKernel` coincides with `HasConformableDerivAt`. -/
theorem hasGenLocalDerivWithinAt_conformableKernel_iff_hasConformableDerivAt
    {α : ℝ} {f : ℝ → E} {I : Set ℝ} {f' : E} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hI : I ⊆ Set.Ioi 0) (ht : t ∈ interior I) :
    HasGenLocalDerivWithinAt conformableKernel α f I f' t ↔ HasConformableDerivAt α f f' t := by
  have ht_pos : 0 < t := hI (interior_subset ht)
  have hT : 0 < conformableKernel t α := conformableKernel_pos ht_pos α
  have hk : (conformableKernel t α)⁻¹ = t ^ (α - 1) := by
    rw [conformableKernel_eq_khalilKernel hα0 hα1, khalilKernel_def,
      ← Real.rpow_neg ht_pos.le, neg_sub]
  rw [hasGenLocalDerivWithinAt_iff_hasDerivWithinAt (interior_subset ht) hα0 hα1 hT, hk,
    hasConformableDerivAt_iff_hasDerivAt ht_pos]
  exact ⟨fun h ↦ h.hasDerivAt (mem_interior_iff_mem_nhds.mp ht), fun h ↦ h.hasDerivWithinAt⟩

/-- For `0 < α ≤ 1` with `t ∈ I` and `0 < T t α`, `G_T^α`-differentiability within `I` at `t`
coincides with `DifferentiableWithinAt ℝ f I t`. -/
theorem genLocalDifferentiableWithinAt_iff_differentiableWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ}
    {f : ℝ → E} {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT : 0 < T t α) :
    GenLocalDifferentiableWithinAt T α f I t ↔ DifferentiableWithinAt ℝ f I t := by
  constructor
  · rintro ⟨f', hf'⟩
    exact ((hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 hT).mp
      hf').differentiableWithinAt
  · intro hf
    refine ⟨T t α • derivWithin f I t, ?_⟩
    refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 hT).mpr ?_
    rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
    exact hf.hasDerivWithinAt

/-- For `0 < α ≤ 1` on a nontrivial interval `I` with `t ∈ I` and `0 < T t α`,
`genLocalDerivWithin T α f I t = T t α • derivWithin f I t` (including the `0`-fallback case). -/
theorem genLocalDerivWithin_eq_smul_derivWithin (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → E)
    (I : Set ℝ) {t : ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial) (ht : t ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T t α) :
    genLocalDerivWithin T α f I t = T t α • derivWithin f I t := by
  by_cases hf : DifferentiableWithinAt ℝ f I t
  · have hg : HasGenLocalDerivWithinAt T α f I (T t α • derivWithin f I t) t := by
      refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 hT).mpr ?_
      rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul]
      exact hf.hasDerivWithinAt
    exact hg.genLocalDerivWithin hI hIn ht hT
  · have hng : ¬ GenLocalDifferentiableWithinAt T α f I t := fun hg ↦
      hf ((genLocalDifferentiableWithinAt_iff_differentiableWithinAt ht hα0 hα1 hT).mp hg)
    rw [genLocalDerivWithin_zero_of_not_genLocalDifferentiableWithinAt hng,
      derivWithin_zero_of_not_differentiableWithinAt hf, smul_zero]

/-- Scalar version of `genLocalDerivWithin_eq_smul_derivWithin` for `f : ℝ → ℝ`. -/
theorem genLocalDerivWithin_eq_mul_derivWithin (T : ℝ → ℝ → ℝ) (α : ℝ) (f : ℝ → ℝ)
    (I : Set ℝ) {t : ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial) (ht : t ∈ I)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T t α) :
    genLocalDerivWithin T α f I t = T t α * derivWithin f I t := by
  simpa [smul_eq_mul] using
    genLocalDerivWithin_eq_smul_derivWithin T α f I hI hIn ht hα0 hα1 hT

end Comparison

/-! ### 4. Algebraic Calculus Rules and Power Laws -/

section AlgebraicRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ℝ`-linearity of `HasGenLocalDerivWithinAt` on combinations `a • f s + b • g s`. -/
theorem HasGenLocalDerivWithinAt.linear_comb {T : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → E} {I : Set ℝ}
    {f' g' : E} {t : ℝ} (a b : ℝ) (hf : HasGenLocalDerivWithinAt T α f I f' t)
    (hg : HasGenLocalDerivWithinAt T α g I g' t) :
    HasGenLocalDerivWithinAt T α (fun s ↦ a • f s + b • g s) I (a • f' + b • g') t := by
  refine ((Filter.Tendsto.const_smul hf a).add (Filter.Tendsto.const_smul hg b)).congr fun h ↦ ?_
  simp only [genLocalDiffQuot_apply, smul_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Product rule for `HasGenLocalDerivWithinAt` (`0 < α ≤ 1`, `t ∈ I`, `0 < T t α`). -/
theorem HasGenLocalDerivWithinAt.mul {T : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ} {I : Set ℝ}
    {df dg t : ℝ} (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T t α)
    (hf : HasGenLocalDerivWithinAt T α f I df t) (hg : HasGenLocalDerivWithinAt T α g I dg t) :
    HasGenLocalDerivWithinAt T α (fun s ↦ f s * g s) I (f t * dg + g t * df) t := by
  have hf' := (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 hT).mp hf
  have hg' := (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 hT).mp hg
  refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 hT).mpr ?_
  convert hf'.mul hg' using 1
  ring

/-- Quotient rule for `HasGenLocalDerivWithinAt` (`0 < α ≤ 1`, `t ∈ I`, `0 < T t α`,
`g t ≠ 0`). -/
theorem HasGenLocalDerivWithinAt.div {T : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ} {I : Set ℝ}
    {df dg t : ℝ} (ht : t ∈ I) (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T t α)
    (hf : HasGenLocalDerivWithinAt T α f I df t) (hg : HasGenLocalDerivWithinAt T α g I dg t)
    (hg0 : g t ≠ 0) :
    HasGenLocalDerivWithinAt T α (fun s ↦ f s / g s) I
      ((g t * df - f t * dg) / (g t) ^ 2) t := by
  have hf' := (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 hT).mp hf
  have hg' := (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 hT).mp hg
  refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt_real ht hα0 hα1 hT).mpr ?_
  convert hf'.div hg' hg0 using 1
  ring

/-- Constant functions have `G_T^α`-derivative `0` for every order `α > 0`. -/
theorem hasGenLocalDerivWithinAt_const {T : ℝ → ℝ → ℝ} {α : ℝ} (hα : 0 < α) (c : E)
    (I : Set ℝ) (t : ℝ) :
    HasGenLocalDerivWithinAt T α (fun _ ↦ c) I 0 t := by
  have hm : 0 < Nat.ceil α := Nat.ceil_pos.mpr hα
  have hzero : ∑ k ∈ Finset.range (Nat.ceil α + 1),
      ((-1 : ℝ) ^ k * (Nat.choose (Nat.ceil α) k : ℝ)) = 0 := by
    have hp := add_pow (-1 : ℝ) 1 (Nat.ceil α)
    rw [neg_add_cancel, zero_pow hm.ne'] at hp
    simpa [one_pow, mul_one] using hp.symm
  rw [hasGenLocalDerivWithinAt_def]
  refine tendsto_const_nhds.congr fun h ↦ ?_
  simp only [genLocalDiffQuot_apply, ← Finset.sum_smul, hzero, zero_smul, smul_zero]

private lemma descPochhammer_eval_eq_prod (m : ℕ) (p : ℝ) :
    (descPochhammer ℝ m).eval p = ∏ j ∈ Finset.range m, (p - (j : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma gamma_div_gamma_sub_eq_prod (m : ℕ) (p : ℝ)
    (hp : ∀ k : ℕ, p - (m : ℝ) + 1 ≠ -(k : ℝ)) :
    Real.Gamma (p + 1) / Real.Gamma (p - (m : ℝ) + 1) =
      ∏ j ∈ Finset.range m, (p - (j : ℝ)) := by
  induction m with
  | zero =>
    simp only [CharP.cast_eq_zero, sub_zero, Finset.range_zero, Finset.prod_empty]
    have hne : Real.Gamma (p + 1) ≠ 0 := Real.Gamma_ne_zero (by simpa using hp)
    exact div_self hne
  | succ m ih =>
    have hm : ∀ k : ℕ, p - (m : ℝ) + 1 ≠ -(k : ℝ) := by
      intro k hk
      have hbad : p - ((m + 1 : ℕ) : ℝ) + 1 = -((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact hp (k + 1) hbad
    have hrec_ih := ih hm
    have hs_ne : p - (m : ℝ) ≠ 0 := by
      intro heq
      apply hp 0
      push_cast
      linarith
    have hgs_ne : Real.Gamma (p - (m : ℝ)) ≠ 0 := by
      refine Real.Gamma_ne_zero fun k hk ↦ hp k ?_
      push_cast
      linarith
    have hadd : Real.Gamma (p - (m : ℝ) + 1) = (p - (m : ℝ)) * Real.Gamma (p - (m : ℝ)) :=
      Real.Gamma_add_one hs_ne
    rw [Finset.prod_range_succ, ← hrec_ih]
    push_cast
    rw [show p - ((m : ℝ) + 1) + 1 = p - (m : ℝ) by ring, hadd]
    field_simp [hgs_ne, hs_ne]

private lemma gamma_nat_add_div_gamma_eq_prod {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Real.Gamma ((n : ℝ) + (m : ℝ)) / Real.Gamma (n : ℝ) =
      ∏ j ∈ Finset.range m, ((n : ℝ) + (j : ℝ)) := by
  induction m with
  | zero =>
    simp only [CharP.cast_eq_zero, add_zero, Finset.range_zero, Finset.prod_empty]
    exact div_self (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hn)).ne'
  | succ m ih =>
    have hpos : (0 : ℝ) < (n : ℝ) + (m : ℝ) := by positivity
    have hadd : Real.Gamma ((n : ℝ) + ((m + 1 : ℕ) : ℝ)) =
        ((n : ℝ) + (m : ℝ)) * Real.Gamma ((n : ℝ) + (m : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one hpos.ne']
    rw [hadd, Finset.prod_range_succ, ← ih]
    ring

/-- Power rule (falling-factorial Pochhammer form) for `s ↦ s ^ p` on a nontrivial interval
`I ⊆ (0, ∞)` and any exponent `p : ℝ`. -/
theorem hasGenLocalDerivWithinAt_rpow_pochhammer {T : ℝ → ℝ → ℝ} {α : ℝ} {I : Set ℝ} {t : ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hIpos : I ⊆ Set.Ioi 0)
    (ht : t ∈ I) (hT : 0 < T t α) (p : ℝ) :
    HasGenLocalDerivWithinAt T α (fun s : ℝ ↦ s ^ p) I
      ((∏ j ∈ Finset.range (Nat.ceil α), (p - (j : ℝ))) *
        t ^ (p - (Nat.ceil α : ℝ)) * T t α ^ Nat.ceil α) t := by
  set m := Nat.ceil α
  have hcont : ContDiffOn ℝ m (fun s : ℝ ↦ s ^ p) I := fun s hs ↦
    (Real.contDiffAt_rpow_const (Or.inl (Set.mem_Ioi.mp (hIpos hs)).ne')).contDiffWithinAt
  have hd := hasGenLocalDerivWithinAt_of_contDiffOn hI ht hT hcont
  have hU : UniqueDiffOn ℝ I :=
    uniqueDiffOn_convex hI.convex (hI.convex.nontrivial_iff_nonempty_interior.mp hIn)
  have hcd_at : ContDiffAt ℝ m (fun s : ℝ ↦ s ^ p) t :=
    Real.contDiffAt_rpow_const (Or.inl (Set.mem_Ioi.mp (hIpos ht)).ne')
  have hid : iteratedDerivWithin m (fun s : ℝ ↦ s ^ p) I t =
      (∏ j ∈ Finset.range m, (p - (j : ℝ))) * t ^ (p - (m : ℝ)) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hU hcd_at ht, iteratedDeriv_eq_iterate,
      Real.iter_deriv_rpow_const, descPochhammer_eval_eq_prod]
  convert hd using 1
  rw [hid, smul_eq_mul]
  ring

/-- Power rule (Gamma-quotient form) for `s ↦ s ^ p` on a nontrivial interval `I ⊆ (0, ∞)`
when `p - ⌈α⌉ + 1` avoids non-positive integer poles of `Real.Gamma`. -/
theorem hasGenLocalDerivWithinAt_rpow_gamma {T : ℝ → ℝ → ℝ} {α : ℝ} {I : Set ℝ} {t : ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hIpos : I ⊆ Set.Ioi 0)
    (ht : t ∈ I) (hT : 0 < T t α) {p : ℝ}
    (hp : ∀ k : ℕ, p - (Nat.ceil α : ℝ) + 1 ≠ -(k : ℝ)) :
    HasGenLocalDerivWithinAt T α (fun s : ℝ ↦ s ^ p) I
      ((Real.Gamma (p + 1) / Real.Gamma (p - (Nat.ceil α : ℝ) + 1)) *
        t ^ (p - (Nat.ceil α : ℝ)) * T t α ^ Nat.ceil α) t := by
  have hpoch := hasGenLocalDerivWithinAt_rpow_pochhammer hI hIn hIpos ht hT p
  rwa [← gamma_div_gamma_sub_eq_prod (Nat.ceil α) p hp] at hpoch

/-- Negative integer power rule for `s ↦ s ^ (-(n : ℤ))` (`0 < n`) on a nontrivial interval
`I ⊆ (0, ∞)`. -/
theorem hasGenLocalDerivWithinAt_zpow_neg {T : ℝ → ℝ → ℝ} {α : ℝ} {I : Set ℝ} {t : ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) (hIpos : I ⊆ Set.Ioi 0)
    (ht : t ∈ I) (hT : 0 < T t α) {n : ℕ} (hn : 0 < n) :
    HasGenLocalDerivWithinAt T α (fun s : ℝ ↦ s ^ (-(n : ℤ))) I
      ((-1 : ℝ) ^ Nat.ceil α *
        (Real.Gamma ((n : ℝ) + (Nat.ceil α : ℝ)) / Real.Gamma (n : ℝ)) *
        t ^ (-(n : ℝ) - (Nat.ceil α : ℝ)) * T t α ^ Nat.ceil α) t := by
  have hpoch := hasGenLocalDerivWithinAt_rpow_pochhammer hI hIn hIpos ht hT (-(n : ℝ))
  have heq : (fun s : ℝ ↦ s ^ (-(n : ℝ))) =ᶠ[𝓝[I] t] fun s : ℝ ↦ s ^ (-(n : ℤ)) :=
    Eventually.of_forall fun s ↦ by simp
  have hconv := hpoch.congr_of_eventuallyEq heq
  convert hconv using 1
  have hprod : ∏ j ∈ Finset.range (Nat.ceil α), (-(n : ℝ) - (j : ℝ)) =
      (-1 : ℝ) ^ Nat.ceil α * (Real.Gamma ((n : ℝ) + (Nat.ceil α : ℝ)) / Real.Gamma (n : ℝ)) := by
    rw [gamma_nat_add_div_gamma_eq_prod hn (Nat.ceil α)]
    calc
      ∏ j ∈ Finset.range (Nat.ceil α), (-(n : ℝ) - (j : ℝ))
        = ∏ j ∈ Finset.range (Nat.ceil α), (-1 : ℝ) * ((n : ℝ) + (j : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ by ring
      _ = (-1 : ℝ) ^ Nat.ceil α * ∏ j ∈ Finset.range (Nat.ceil α), ((n : ℝ) + (j : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod]

end AlgebraicRules

/-! ### 5. Chain Rule -/

section ChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Chain rule** for `G_T^α` (`0 < α ≤ 1`, `t ∈ I`, `0 < T t α`): if `g : ℝ → ℝ` has
generalized local derivative `g'` within `I` at `t` and `f : ℝ → E` has ordinary derivative `f'`
at `g t`, then `f ∘ g` has generalized local derivative `g' • f'` within `I` at `t`. -/
theorem HasDerivAt.comp_hasGenLocalDerivWithinAt {T : ℝ → ℝ → ℝ} {α : ℝ} {f : ℝ → E}
    {g : ℝ → ℝ} {I : Set ℝ} {f' : E} {g' t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : t ∈ I) (hT : 0 < T t α)
    (hg : HasGenLocalDerivWithinAt T α g I g' t) (hf : HasDerivAt f f' (g t)) :
    HasGenLocalDerivWithinAt T α (f ∘ g) I (g' • f') t := by
  have hg' := (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 hT).mp hg
  rw [smul_eq_mul] at hg'
  refine (hasGenLocalDerivWithinAt_iff_hasDerivWithinAt ht hα0 hα1 hT).mpr ?_
  simpa [mul_smul] using hf.scomp_hasDerivWithinAt t hg'

/-- Scalar chain rule for `G_T^α` (`0 < α ≤ 1`, `t ∈ I`, `0 < T t α`) when `f g : ℝ → ℝ`. -/
theorem HasDerivAt.comp_hasGenLocalDerivWithinAt_real {T : ℝ → ℝ → ℝ} {α : ℝ} {f g : ℝ → ℝ}
    {I : Set ℝ} {f' g' t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ht : t ∈ I) (hT : 0 < T t α)
    (hg : HasGenLocalDerivWithinAt T α g I g' t) (hf : HasDerivAt f f' (g t)) :
    HasGenLocalDerivWithinAt T α (f ∘ g) I (f' * g') t := by
  simpa [smul_eq_mul, mul_comm] using
    HasDerivAt.comp_hasGenLocalDerivWithinAt hα0 hα1 ht hT hg hf

end ChainRule

end Papers.arxiv_2307_15755
