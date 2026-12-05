/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rich\'ard Gr\"unwald and Zsolt P\'ales, "On
   the invariance of the arithmetic mean with respect to generalized Bajraktarevi\'c means",
   arXiv:2303.10997 (v1), https://arxiv.org/abs/2303.10997v1 (DOI:
   https://doi.org/10.1007/s10474-022-01230-5). Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Schwarzian
public import Papers.arxiv_2303_10997.SliceCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First- Through Third-Order Partial Derivatives of Generalized Bajraktarević Means

Formalization of the first-, second-, and third-order partial derivative formulas along the
diagonal for $2$-variable generalized Bajraktarević means `bajraktarevicMean2 I f p` on nonempty
open real intervals `Real.IsOpenInterval` (Theorem 5, parts (i)–(iii) of
`arXiv:2303.10997v1`), together with the slice differentiability and diagonal derivative helpers
used in the fourth-order derivative computation.

## Main declarations

- **First-order diagonal partial derivatives (Theorem 5(i))**:
  `theorem5_part_i_fst`, `theorem5_part_i_snd`, `theorem5_part_i`.
- **Slice differentiability and diagonal derivative helpers**:
  `bajraktarevicMean2_diag_self`, `hasPartialOrdOn_prod_iff`, `diffOrderOn_mean_fst`,
  `diffOrderOn_mean_snd`, `hasDerivAt_f_mean_fst`, `hasDerivAt_f_mean_snd`,
  `hasDerivAt_deriv_f_mean_fst`, `hasDerivAt_deriv_f_mean_snd`,
  `hasDerivAt_iteratedDeriv_comp_fst`, `hasDerivAt_iteratedDeriv_two_f_mean_fst`,
  `mul_apply_mean_sub_eq_zero`, `y1_prod_eq_zero`, `partialSnd_mean_eq`,
  `diffOrderOn_partialSnd_mean_fst`, `partialFst_two_mean_diag`,
  `partialFst_partialSnd_mean_diag`, `partialFst_two_partialSnd_mean_diag_raw`,
  `hasDerivAt_p_sub_div_weightSum`, `hasDerivAt_weightProd_div_weightSum_sq`,
  `hasDerivAt_logDeriv_combo`.
- **Second- and third-order mixed partial derivatives (Theorem 5(ii)–(iii))**:
  `theorem5_part_ii`, `theorem5_part_iii`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 5 (Theorem 5, ):
    - Part (i): `theorem5_part_i_fst`, `theorem5_part_i_snd`, `theorem5_part_i`.
    - Part (ii): `theorem5_part_ii`.
    - Part (iii): `theorem5_part_iii`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter Set Topology
open scoped Nat

public section

/-! ### 1. First-Order Diagonal Partial Derivatives -/

/-- First-order horizontal partial derivative of `bajraktarevicMean2 I f p` along the diagonal,
assuming only `DiffOrderOn 1 f I`, nonvanishing `deriv f`, positivity of `p`, and continuity of
`p 0` on `I`. -/
theorem theorem5_part_i_fst {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 1 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hp0 : ContinuousOn (p 0) I) :
    ∀ x ∈ I,
      HasPartialFstAt (bajraktarevicMean2 I f p) (diagMap x) ∧
        _root_.partialFst (bajraktarevicMean2 I f p) (diagMap x) = p 0 x / weightSum p x := by
  intro x₀ hx₀
  have hfm : StrictMonoOn f I ∨ StrictAntiOn f I :=
    PaperLib.Real.IsOpenInterval.strictMonoOn_or_strictAntiOn hI (hf.differentiableOn le_rfl) hf'
  let M := bajraktarevicMean2 I f p
  have hm_mem : ∀ x ∈ I, M (x, x₀) ∈ I := fun x hx ↦
    bajraktarevicMean2_mem hI hf.continuousOn hp hx hx₀
  have hm_self : M (x₀, x₀) = x₀ :=
    bajraktarevicMean2_self (PaperLib.Real.injOn_of_strictMono_or_strictAnti hfm) hp hx₀
  let g : ℝ → ℝ := fun x ↦ f (M (x, x₀))
  have hsub : ∀ x ∈ I, g x - g x₀ = (p 0 x / (p 0 x + p 1 x₀)) * (f x - f x₀) := by
    intro x hx
    have hfM := apply_bajraktarevicMean2 hI hf.continuousOn hp hx hx₀
    have hden : p 0 x + p 1 x₀ ≠ 0 := (add_pos (hp 0 x hx) (hp 1 x₀ hx₀)).ne'
    dsimp only [g]
    rw [hm_self, hfM]
    field_simp
    ring
  have hslope_eq : slope g x₀ =ᶠ[𝓝[≠] x₀]
      fun x ↦ (p 0 x / (p 0 x + p 1 x₀)) * slope f x₀ x := by
    filter_upwards [nhdsWithin_le_nhds (isOpenInterval_mem_nhds hI hx₀)] with x hx
    rw [slope_def_field, slope_def_field, hsub x hx]
    ring
  have hp0_at : ContinuousAt (p 0) x₀ := hp0.continuousAt (isOpenInterval_mem_nhds hI hx₀)
  have hcoef : Tendsto (fun x ↦ p 0 x / (p 0 x + p 1 x₀)) (𝓝[≠] x₀)
      (𝓝 (p 0 x₀ / (p 0 x₀ + p 1 x₀))) :=
    (hp0_at.div (hp0_at.add continuousAt_const)
      (add_pos (hp 0 x₀ hx₀) (hp 1 x₀ hx₀)).ne').tendsto.mono_left nhdsWithin_le_nhds
  have hf_slope : Tendsto (slope f x₀) (𝓝[≠] x₀) (𝓝 (deriv f x₀)) :=
    hasDerivAt_iff_tendsto_slope.mp (hf.hasDerivAt hI le_rfl hx₀)
  have hg : HasDerivAt g ((p 0 x₀ / (p 0 x₀ + p 1 x₀)) * deriv f x₀) x₀ :=
    hasDerivAt_iff_tendsto_slope.mpr ((hcoef.mul hf_slope).congr' hslope_eq.symm)
  have hinv := PaperLib.Real.hasDerivAt_intervalInv hI (hf.differentiableOn le_rfl) hf' hx₀
  have hgx₀ : g x₀ = f x₀ := by
    dsimp only [g]
    rw [hm_self]
  have hcomp := (hgx₀ ▸ hinv).comp x₀ hg
  have hev :
      (fun x ↦ PaperLib.Real.intervalInv I f (g x)) =ᶠ[𝓝 x₀] fun x ↦ M (x, x₀) := by
    filter_upwards [isOpenInterval_mem_nhds hI hx₀] with x hx
    exact PaperLib.Real.intervalInv_apply_eq
      (PaperLib.Real.injOn_of_strictMono_or_strictAnti hfm) (hm_mem x hx)
  have hM_deriv : HasDerivAt (fun x ↦ M (x, x₀)) (p 0 x₀ / weightSum p x₀) x₀ := by
    refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hdf : deriv f x₀ ≠ 0 := hf' x₀ hx₀
    have hws : weightSum p x₀ ≠ 0 := weightSum_ne_zero hp hx₀
    rw [weightSum_apply] at hws ⊢
    field_simp
  refine ⟨(hasPartialFstAt_iff _ _).mpr hM_deriv.differentiableAt, ?_⟩
  rw [diagMap_apply, _root_.partialFst_def]
  exact hM_deriv.deriv

/-- First-order vertical partial derivative of `bajraktarevicMean2 I f p` along the diagonal,
assuming only `DiffOrderOn 1 f I`, nonvanishing `deriv f`, positivity of `p`, and continuity of
`p 1` on `I`. -/
theorem theorem5_part_i_snd {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 1 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (hp1 : ContinuousOn (p 1) I) :
    ∀ x ∈ I,
      HasPartialSndAt (bajraktarevicMean2 I f p) (diagMap x) ∧
        _root_.partialSnd (bajraktarevicMean2 I f p) (diagMap x) = p 1 x / weightSum p x := by
  intro x hx
  obtain ⟨hdiff, hval⟩ := theorem5_part_i_fst hI hf hf' (p := ![p 1, p 0])
    (fun k z hz ↦ by fin_cases k <;> exact hp _ z hz) hp1 x hx
  have heq : (fun y ↦ bajraktarevicMean2 I f p (x, y)) =
      fun y ↦ bajraktarevicMean2 I f ![p 1, p 0] (y, x) := by
    ext y
    exact (bajraktarevicMean2_swap I f p x y).symm
  refine ⟨?_, ?_⟩
  · rw [hasPartialSndAt_iff, diagMap_apply, heq]
    exact (hasPartialFstAt_iff _ _).mp hdiff
  · rw [diagMap_apply, _root_.partialSnd_def, heq]
    simpa only [diagMap_apply, _root_.partialFst_def, weightSum_swap,
      Matrix.cons_val_zero] using hval

/-- Unified first-order partial derivative of `bajraktarevicMean2 I f p` along the diagonal for
coordinate index `i : Fin 2`. -/
theorem theorem5_part_i {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 1 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) (i : Fin 2)
    (hpi : ContinuousOn (p i) I) :
    ∀ x ∈ I,
      (if i = 0 then HasPartialFstAt (bajraktarevicMean2 I f p) (diagMap x)
        else HasPartialSndAt (bajraktarevicMean2 I f p) (diagMap x)) ∧
      (if i = 0 then _root_.partialFst (bajraktarevicMean2 I f p) (diagMap x)
        else _root_.partialSnd (bajraktarevicMean2 I f p) (diagMap x)) =
        p i x / weightSum p x := by
  fin_cases i
  · simpa using theorem5_part_i_fst hI hf hf' hp hpi
  · simpa using theorem5_part_i_snd hI hf hf' hp hpi

/-! ### 2. Closed-Form Vertical Slices and Mixed `DiffOrderOn` Regularity -/

/-- Reflexivity of `bajraktarevicMean2 I f p` at `(x, x)` under nonvanishing derivative of `f`. -/
theorem bajraktarevicMean2_diag_self {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfd : DifferentiableOn ℝ f I)
    (hf' : ∀ z ∈ I, deriv f z ≠ 0) {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    {x : ℝ} (hx : x ∈ I) :
    bajraktarevicMean2 I f p (x, x) = x :=
  bajraktarevicMean2_self
    (PaperLib.Real.injOn_of_strictMono_or_strictAnti
      (PaperLib.Real.IsOpenInterval.strictMonoOn_or_strictAntiOn hI hfd hf')) hp hx

/-- Characterization of `HasPartialOrdOn i j F (I ×ˢ I)` via slice `DiffOrderOn` regularity on
`I`. -/
theorem hasPartialOrdOn_prod_iff (i j : ℕ) (F : ℝ × ℝ → ℝ) (I : Set ℝ) :
    HasPartialOrdOn i j F (I ×ˢ I) ↔
      (∀ x ∈ I, DiffOrderOn j (fun y ↦ F (x, y)) I) ∧
        (∀ y ∈ I, DiffOrderOn i (fun x ↦ (_root_.partialSnd^[j] F) (x, y)) I) := by
  rw [hasPartialOrdOn_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hslice : {y : ℝ | (x, y) ∈ I ×ˢ I} = I := by ext y; simp [hx]
      have hx1 := h1 x
      rwa [hslice] at hx1
    · have hslice : {x : ℝ | (x, y) ∈ I ×ˢ I} = I := by ext x; simp [hy]
      have hy2 := h2 y
      rwa [hslice] at hy2
  · rintro ⟨h1, h2⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · by_cases hx : x ∈ I
      · have hslice : {y : ℝ | (x, y) ∈ I ×ˢ I} = I := by ext y; simp [hx]
        rw [hslice]
        exact h1 x hx
      · have hslice : {y : ℝ | (x, y) ∈ I ×ˢ I} = ∅ := by ext y; simp [hx]
        rw [hslice]
        exact diffOrderOn_empty j _
    · by_cases hy : y ∈ I
      · have hslice : {x : ℝ | (x, y) ∈ I ×ˢ I} = I := by ext x; simp [hy]
        rw [hslice]
        exact h2 y hy
      · have hslice : {x : ℝ | (x, y) ∈ I ×ˢ I} = ∅ := by ext x; simp [hy]
        rw [hslice]
        exact diffOrderOn_empty i _

/-- Horizontal slice `k`-times differentiability (`1 ≤ k`) of `bajraktarevicMean2 I f p` on
`I`. -/
theorem diffOrderOn_mean_fst {k : ℕ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ} {I : Set ℝ}
    (hI : Real.IsOpenInterval I) (hk : 1 ≤ k) (hf : DiffOrderOn k f I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hp0 : DiffOrderOn k (p 0) I) (hp1 : DiffOrderOn k (p 1) I) {y : ℝ} (hy : y ∈ I) :
    DiffOrderOn k (fun x ↦ bajraktarevicMean2 I f p (x, y)) I := by
  have hsep := (isSeparatelyDiffOrderOn_iff k _ _).mp
    (isSeparatelyDiffOrderOn_bajraktarevicMean2 hI hk hf hf' hp hp0 hp1)
  have hslice : {x : ℝ | (x, y) ∈ I ×ˢ I} = I := by ext x; simp [hy]
  have hy1 := hsep.1 y
  rwa [hslice] at hy1

/-- Vertical slice `k`-times differentiability (`1 ≤ k`) of `bajraktarevicMean2 I f p` on `I`. -/
theorem diffOrderOn_mean_snd {k : ℕ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ} {I : Set ℝ}
    (hI : Real.IsOpenInterval I) (hk : 1 ≤ k) (hf : DiffOrderOn k f I)
    (hf' : ∀ x ∈ I, deriv f x ≠ 0) (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hp0 : DiffOrderOn k (p 0) I) (hp1 : DiffOrderOn k (p 1) I) {x : ℝ} (hx : x ∈ I) :
    DiffOrderOn k (fun y ↦ bajraktarevicMean2 I f p (x, y)) I := by
  have hsep := (isSeparatelyDiffOrderOn_iff k _ _).mp
    (isSeparatelyDiffOrderOn_bajraktarevicMean2 hI hk hf hf' hp hp0 hp1)
  have hslice : {y : ℝ | (x, y) ∈ I ×ˢ I} = I := by ext y; simp [hx]
  have hx2 := hsep.2 x
  rwa [hslice] at hx2

/-- Horizontal derivative of `t ↦ f (bajraktarevicMean2 I f p (t, y))` at `x ∈ I`. -/
theorem hasDerivAt_f_mean_fst {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 1 f I) {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hM1 : ∀ b ∈ I, DiffOrderOn 1 (fun t ↦ bajraktarevicMean2 I f p (t, b)) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasDerivAt (fun t ↦ f (bajraktarevicMean2 I f p (t, y)))
      (deriv f (bajraktarevicMean2 I f p (x, y)) *
        _root_.partialFst (bajraktarevicMean2 I f p) (x, y)) x :=
  (hf.hasDerivAt hI le_rfl (bajraktarevicMean2_mem hI hf.continuousOn hp hx hy)).comp x
    (hasDerivAt_slice_fst hI (hM1 y hy) hx)

/-- Vertical derivative of `t ↦ f (bajraktarevicMean2 I f p (x, t))` at `y ∈ I`. -/
theorem hasDerivAt_f_mean_snd {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 1 f I) {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hM2 : ∀ a ∈ I, DiffOrderOn 1 (fun t ↦ bajraktarevicMean2 I f p (a, t)) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasDerivAt (fun t ↦ f (bajraktarevicMean2 I f p (x, t)))
      (deriv f (bajraktarevicMean2 I f p (x, y)) *
        _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) y :=
  (hf.hasDerivAt hI le_rfl (bajraktarevicMean2_mem hI hf.continuousOn hp hx hy)).comp y
    (hasDerivAt_slice_snd hI (hM2 x hx) hy)

/-- Horizontal derivative of `t ↦ deriv f (bajraktarevicMean2 I f p (t, y))` at `x ∈ I`. -/
theorem hasDerivAt_deriv_f_mean_fst {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 2 f I) {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hM1 : ∀ b ∈ I, DiffOrderOn 1 (fun t ↦ bajraktarevicMean2 I f p (t, b)) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasDerivAt (fun t ↦ deriv f (bajraktarevicMean2 I f p (t, y)))
      (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
        _root_.partialFst (bajraktarevicMean2 I f p) (x, y)) x := by
  simpa only [Function.comp_def] using
    (hasDerivAt_deriv_on hI hf (bajraktarevicMean2_mem hI hf.continuousOn hp hx hy)).comp x
      (hasDerivAt_slice_fst hI (hM1 y hy) hx)

/-- Vertical derivative of `t ↦ deriv f (bajraktarevicMean2 I f p (x, t))` at `y ∈ I`. -/
theorem hasDerivAt_deriv_f_mean_snd {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 2 f I) {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hM2 : ∀ a ∈ I, DiffOrderOn 1 (fun t ↦ bajraktarevicMean2 I f p (a, t)) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasDerivAt (fun t ↦ deriv f (bajraktarevicMean2 I f p (x, t)))
      (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
        _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) y := by
  simpa only [Function.comp_def] using
    (hasDerivAt_deriv_on hI hf (bajraktarevicMean2_mem hI hf.continuousOn hp hx hy)).comp y
      (hasDerivAt_slice_snd hI (hM2 x hx) hy)

/-- Horizontal derivative of `t ↦ iteratedDeriv k f (bajraktarevicMean2 I f p (t, y))` for
`k < n`. -/
theorem hasDerivAt_iteratedDeriv_comp_fst {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ} (hp : ∀ j, ∀ z ∈ I, 0 < p j z)
    {n k : ℕ} (hf : DiffOrderOn n f I) (hk : k < n)
    (hM1 : ∀ y ∈ I, DiffOrderOn 1 (fun t ↦ bajraktarevicMean2 I f p (t, y)) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasDerivAt (fun t ↦ iteratedDeriv k f (bajraktarevicMean2 I f p (t, y)))
      (iteratedDeriv (k + 1) f (bajraktarevicMean2 I f p (x, y)) *
        _root_.partialFst (bajraktarevicMean2 I f p) (x, y)) x := by
  have hg := hf.iteratedDeriv_succ hI hk (bajraktarevicMean2_mem hI hf.continuousOn hp hx hy)
  exact hg.comp x (hasDerivAt_slice_fst hI (hM1 y hy) hx)

/-- Horizontal derivative of `t ↦ iteratedDeriv 2 f (bajraktarevicMean2 I f p (t, y))` at
`x ∈ I`. -/
theorem hasDerivAt_iteratedDeriv_two_f_mean_fst {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hM1 : ∀ b ∈ I, DiffOrderOn 1 (fun t ↦ bajraktarevicMean2 I f p (t, b)) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    HasDerivAt (fun t ↦ iteratedDeriv 2 f (bajraktarevicMean2 I f p (t, y)))
      (iteratedDeriv 3 f (bajraktarevicMean2 I f p (x, y)) *
        _root_.partialFst (bajraktarevicMean2 I f p) (x, y)) x :=
  hasDerivAt_iteratedDeriv_comp_fst hI hp hf (k := 2) (by omega) hM1 hx hy

/-- Cleared defining identity `(p 0 x + p 1 y) * f (M (x, y)) - (p 0 x * f x + p 1 y * f y) = 0`
for `x, y ∈ I`. -/
theorem mul_apply_mean_sub_eq_zero {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (p 0 x + p 1 y) * f (bajraktarevicMean2 I f p (x, y)) - (p 0 x * f x + p 1 y * f y) = 0 := by
  have hfM := apply_bajraktarevicMean2 hI hfc hp hx hy
  have hden : p 0 x + p 1 y ≠ 0 := (add_pos (hp 0 x hx) (hp 1 y hy)).ne'
  rw [hfM, mul_div_cancel₀ _ hden, sub_self]

/-- First vertical derivative of the cleared defining identity for `bajraktarevicMean2 I f p`. -/
theorem y1_prod_eq_zero {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 1 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 1 (p 0) I) (hp1 : DiffOrderOn 1 (p 1) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    deriv (p 1) y * f (bajraktarevicMean2 I f p (x, y)) +
        (p 0 x + p 1 y) *
          (deriv f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) -
        (deriv (p 1) y * f y + p 1 y * deriv f y) = 0 := by
  let M := bajraktarevicMean2 I f p
  have hM2 : ∀ a ∈ I, DiffOrderOn 1 (fun t ↦ M (a, t)) I := fun a ha ↦
    diffOrderOn_mean_snd hI le_rfl hf hf' hp hp0 hp1 ha
  have hden : HasDerivAt (fun t ↦ p 0 x + p 1 t) (deriv (p 1) y) y := by
    simpa using (hasDerivAt_const y (p 0 x)).fun_add (hp1.hasDerivAt hI le_rfl hy)
  have hfM : HasDerivAt (fun t ↦ f (M (x, t)))
      (deriv f (M (x, y)) * _root_.partialSnd M (x, y)) y :=
    hasDerivAt_f_mean_snd hI hf hp hM2 hx hy
  have hrhs : HasDerivAt (fun t ↦ p 0 x * f x + p 1 t * f t)
      (deriv (p 1) y * f y + p 1 y * deriv f y) y := by
    have hprod := (hp1.hasDerivAt hI le_rfl hy).fun_mul (hf.hasDerivAt hI le_rfl hy)
    simpa using (hasDerivAt_const y (p 0 x * f x)).fun_add hprod
  exact eq_zero_of_hasDerivAt_eq_zero_on hI
    (fun t ht ↦ mul_apply_mean_sub_eq_zero hI hf.continuousOn hp hx ht) hy
    ((hden.fun_mul hfM).fun_sub hrhs)

/-- Closed-form expression for `_root_.partialSnd (bajraktarevicMean2 I f p) (x, y)` on
`I ×ˢ I`. -/
theorem partialSnd_mean_eq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 1 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 1 (p 0) I) (hp1 : DiffOrderOn 1 (p 1) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) =
      (deriv (p 1) y * (f y - f (bajraktarevicMean2 I f p (x, y))) + p 1 y * deriv f y) /
        ((p 0 x + p 1 y) * deriv f (bajraktarevicMean2 I f p (x, y))) := by
  have hy1 := y1_prod_eq_zero hI hf hf' hp hp0 hp1 hx hy
  have hden : (p 0 x + p 1 y) * deriv f (bajraktarevicMean2 I f p (x, y)) ≠ 0 :=
    mul_ne_zero (add_pos (hp 0 x hx) (hp 1 y hy)).ne'
      (hf' _ (bajraktarevicMean2_mem hI hf.continuousOn hp hx hy))
  rw [eq_div_iff hden]
  linear_combination hy1

/-- Horizontal slice `k`-times differentiability (`1 ≤ k`) of
`_root_.partialSnd (bajraktarevicMean2 I f p)` on `I`. -/
theorem diffOrderOn_partialSnd_mean_fst {k : ℕ} {I : Set ℝ} (hI : Real.IsOpenInterval I)
    (hk : 1 ≤ k) {f : ℝ → ℝ} (hf : DiffOrderOn (k + 1) f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ j, ∀ z ∈ I, 0 < p j z)
    (hp0 : DiffOrderOn k (p 0) I) (hp1 : DiffOrderOn k (p 1) I) {y : ℝ} (hy : y ∈ I) :
    DiffOrderOn k (fun x ↦ _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) I := by
  rcases k with _ | k'
  · omega
  have hf_le : DiffOrderOn (k' + 1) f I := hf.of_le (by omega)
  have hM1 : DiffOrderOn (k' + 1) (fun x ↦ bajraktarevicMean2 I f p (x, y)) I :=
    diffOrderOn_mean_fst hI hk hf_le hf' hp hp0 hp1 hy
  have hmaps : MapsTo (fun x ↦ bajraktarevicMean2 I f p (x, y)) I I := fun x hx ↦
    bajraktarevicMean2_mem hI hf.continuousOn hp hx hy
  have hfM : DiffOrderOn (k' + 1) (fun x ↦ f (bajraktarevicMean2 I f p (x, y))) I :=
    hf_le.comp hI hM1 hI hmaps
  have hdfM : DiffOrderOn (k' + 1) (fun x ↦ deriv f (bajraktarevicMean2 I f p (x, y))) I :=
    hf.deriv.comp hI hM1 hI hmaps
  have hnum : DiffOrderOn (k' + 1)
      (fun x ↦ deriv (p 1) y * (f y - f (bajraktarevicMean2 I f p (x, y))) +
        p 1 y * deriv f y) I :=
    (((DiffOrderOn.const (k' + 1) (f y) I).sub hI hfM).smul (deriv (p 1) y)).add hI
      (DiffOrderOn.const (k' + 1) (p 1 y * deriv f y) I)
  have hden : DiffOrderOn (k' + 1)
      (fun x ↦ (p 0 x + p 1 y) * deriv f (bajraktarevicMean2 I f p (x, y))) I :=
    (hp0.add hI (DiffOrderOn.const (k' + 1) (p 1 y) I)).mul hI hdfM
  have hquot := hnum.div hI hden fun x hx ↦
    mul_ne_zero (add_pos (hp 0 x hx) (hp 1 y hy)).ne' (hf' _ (hmaps hx))
  refine hquot.congrOn hI fun x hx ↦ ?_
  exact (partialSnd_mean_eq hI (hf.of_le (by omega)) hf' hp (hp0.of_le hk) (hp1.of_le hk)
    hx hy).symm

/-! ### 3. Diagonal Evaluations of Second and Third Partial Derivatives -/

/-- Second-order pure horizontal partial derivative `∂₁²` of `bajraktarevicMean2 I f p` along the
diagonal. -/
theorem partialFst_two_mean_diag {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 2 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    (_root_.partialFst^[2] (bajraktarevicMean2 I f p)) (diagMap x) =
      (2 * deriv (p 0) x * p 1 x * deriv f x + p 0 x * p 1 x * iteratedDeriv 2 f x) /
        (weightSum p x ^ 2 * deriv f x) := by
  let M := bajraktarevicMean2 I f p
  have hM2 : ∀ b ∈ I, DiffOrderOn 2 (fun t ↦ M (t, b)) I := fun b hb ↦
    diffOrderOn_mean_fst hI (by omega) hf hf' hp hp0 hp1 hb
  have hM1 : ∀ b ∈ I, DiffOrderOn 1 (fun t ↦ M (t, b)) I := fun b hb ↦
    (hM2 b hb).of_le (by omega)
  have h1 : ∀ a ∈ I, ∀ b ∈ I,
      deriv (p 0) a * f (M (a, b)) +
        (p 0 a + p 1 b) * (deriv f (M (a, b)) * _root_.partialFst M (a, b)) -
        (deriv (p 0) a * f a + p 0 a * deriv f a) = 0 := by
    intro a ha b hb
    have hden : HasDerivAt (fun t ↦ p 0 t + p 1 b) (deriv (p 0) a) a := by
      simpa using (hp0.hasDerivAt hI (by omega) ha).fun_add (hasDerivAt_const a (p 1 b))
    have hfM : HasDerivAt (fun t ↦ f (M (t, b)))
        (deriv f (M (a, b)) * _root_.partialFst M (a, b)) a :=
      hasDerivAt_f_mean_fst hI (hf.of_le (by omega)) hp hM1 ha hb
    have hrhs : HasDerivAt (fun t ↦ p 0 t * f t + p 1 b * f b)
        (deriv (p 0) a * f a + p 0 a * deriv f a) a := by
      have hprod := (hp0.hasDerivAt hI (by omega) ha).fun_mul (hf.hasDerivAt hI (by omega) ha)
      simpa using hprod.fun_add (hasDerivAt_const a (p 1 b * f b))
    exact eq_zero_of_hasDerivAt_eq_zero_on hI
      (fun t ht ↦ mul_apply_mean_sub_eq_zero hI hf.continuousOn hp ht hb) ha
      ((hden.fun_mul hfM).fun_sub hrhs)
  have h2 :
      iteratedDeriv 2 (p 0) x * f (M (x, x)) +
        2 * deriv (p 0) x * (deriv f (M (x, x)) * _root_.partialFst M (x, x)) +
        (p 0 x + p 1 x) *
          (iteratedDeriv 2 f (M (x, x)) * _root_.partialFst M (x, x) ^ 2 +
            deriv f (M (x, x)) * (_root_.partialFst^[2] M) (x, x)) -
        (iteratedDeriv 2 (p 0) x * f x + 2 * deriv (p 0) x * deriv f x +
          p 0 x * iteratedDeriv 2 f x) = 0 := by
    have hdp0 := hasDerivAt_deriv_on hI hp0 hx
    have hfM : HasDerivAt (fun t ↦ f (M (t, x)))
        (deriv f (M (x, x)) * _root_.partialFst M (x, x)) x :=
      hasDerivAt_f_mean_fst hI (hf.of_le (by omega)) hp hM1 hx hx
    have hdfM : HasDerivAt (fun t ↦ deriv f (M (t, x)))
        (iteratedDeriv 2 f (M (x, x)) * _root_.partialFst M (x, x)) x :=
      hasDerivAt_deriv_f_mean_fst hI hf hp hM1 hx hx
    have hM1d := hasDerivAt_partialFst_slice hI (hM2 x hx) hx
    have hden : HasDerivAt (fun t ↦ p 0 t + p 1 x) (deriv (p 0) x) x := by
      simpa using (hp0.hasDerivAt hI (by omega) hx).fun_add (hasDerivAt_const x (p 1 x))
    have ht1 := hdp0.fun_mul hfM
    have ht2 := hden.fun_mul (hdfM.fun_mul hM1d)
    have hrhs := (hdp0.fun_mul (hf.hasDerivAt hI (by omega) hx)).fun_add
      ((hp0.hasDerivAt hI (by omega) hx).fun_mul (hasDerivAt_deriv_on hI hf hx))
    have hd := eq_zero_of_hasDerivAt_eq_zero_on hI (fun t ht ↦ h1 t ht x hx) hx
      ((ht1.fun_add ht2).fun_sub hrhs)
    linear_combination hd
  have hm_self := bajraktarevicMean2_diag_self hI
    (hf.differentiableOn (by omega)) hf' hp hx
  have hf1 := (theorem5_part_i_fst hI (hf.of_le (by omega)) hf' hp hp0.continuousOn x hx).2
  rw [diagMap_apply] at hf1 ⊢
  dsimp only [M] at h2
  rw [hm_self, hf1, weightSum_apply] at h2
  have hdf : deriv f x ≠ 0 := hf' x hx
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  rw [weightSum_apply] at hws ⊢
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hws) hdf)]
  field_simp at h2
  linear_combination h2

private lemma xy_prod_eq_zero {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 2 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 1 (p 0) I) (hp1 : DiffOrderOn 1 (p 1) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    deriv (p 1) y * (deriv f (bajraktarevicMean2 I f p (x, y)) *
        _root_.partialFst (bajraktarevicMean2 I f p) (x, y)) +
      deriv (p 0) x * (deriv f (bajraktarevicMean2 I f p (x, y)) *
        _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) +
      (p 0 x + p 1 y) *
        (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y)) = 0 := by
  let M := bajraktarevicMean2 I f p
  have hM1 : ∀ b ∈ I, DiffOrderOn 1 (fun t ↦ M (t, b)) I := fun b hb ↦
    diffOrderOn_mean_fst hI le_rfl (hf.of_le (by omega)) hf' hp hp0 hp1 hb
  have hS1 : DiffOrderOn 1 (fun t ↦ _root_.partialSnd M (t, y)) I :=
    diffOrderOn_partialSnd_mean_fst hI le_rfl hf hf' hp hp0 hp1 hy
  have hfM : HasDerivAt (fun t ↦ f (M (t, y)))
      (deriv f (M (x, y)) * _root_.partialFst M (x, y)) x :=
    hasDerivAt_f_mean_fst hI (hf.of_le (by omega)) hp hM1 hx hy
  have hdfM : HasDerivAt (fun t ↦ deriv f (M (t, y)))
      (iteratedDeriv 2 f (M (x, y)) * _root_.partialFst M (x, y)) x :=
    hasDerivAt_deriv_f_mean_fst hI hf hp hM1 hx hy
  have hS1d := hasDerivAt_slice_fst hI hS1 hx
  have hden : HasDerivAt (fun t ↦ p 0 t + p 1 y) (deriv (p 0) x) x := by
    simpa using (hp0.hasDerivAt hI le_rfl hx).fun_add (hasDerivAt_const x (p 1 y))
  have ht1 := hfM.const_mul (deriv (p 1) y)
  have ht2 := hden.fun_mul (hdfM.fun_mul hS1d)
  have hrhs := hasDerivAt_const x (deriv (p 1) y * f y + p 1 y * deriv f y)
  have hd := eq_zero_of_hasDerivAt_eq_zero_on hI
    (fun t ht ↦ y1_prod_eq_zero hI (hf.of_le (by omega)) hf' hp hp0 hp1 ht hy) hx
    ((ht1.fun_add ht2).fun_sub hrhs)
  linear_combination hd

/-- Unfactored second-order mixed partial derivative `∂₁∂₂` of `bajraktarevicMean2 I f p` along the
diagonal. -/
theorem partialFst_partialSnd_mean_diag {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 2 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 1 (p 0) I) (hp1 : DiffOrderOn 1 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) =
      -((deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) * deriv f x +
          p 0 x * p 1 x * iteratedDeriv 2 f x) /
        (weightSum p x ^ 2 * deriv f x) := by
  have hm_self := bajraktarevicMean2_diag_self hI
    (hf.differentiableOn (by omega)) hf' hp hx
  have hf1 := (theorem5_part_i_fst hI (hf.of_le (by omega)) hf' hp hp0.continuousOn x hx).2
  have hs1 := (theorem5_part_i_snd hI (hf.of_le (by omega)) hf' hp hp1.continuousOn x hx).2
  have hxy := xy_prod_eq_zero hI hf hf' hp hp0 hp1 hx hx
  rw [diagMap_apply] at hf1 hs1 ⊢
  rw [hm_self, hf1, hs1, weightSum_apply] at hxy
  have hdf : deriv f x ≠ 0 := hf' x hx
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  rw [weightSum_apply] at hws ⊢
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero 2 hws) hdf)]
  field_simp at hxy
  linear_combination hxy

/-- Second-order mixed partial derivative `∂₁∂₂` of `bajraktarevicMean2 I f p` along the diagonal
(Theorem 5(ii), ). -/
theorem theorem5_part_ii {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 2 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp0 : DifferentiableOn ℝ (p 0) I) (hp1 : DifferentiableOn ℝ (p 1) I) :
    HasPartialOrdOn 1 1 (bajraktarevicMean2 I f p) (I ×ˢ I) ∧
      ∀ x ∈ I,
        _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) =
          -(p 0 x * p 1 x / weightSum p x ^ 2) *
            (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
              iteratedDeriv 2 f x / deriv f x) := by
  have hp0' : DiffOrderOn 1 (p 0) I := (diffOrderOn_one_iff (p 0) I).mpr hp0
  have hp1' : DiffOrderOn 1 (p 1) I := (diffOrderOn_one_iff (p 1) I).mpr hp1
  refine ⟨(hasPartialOrdOn_prod_iff 1 1 (bajraktarevicMean2 I f p) I).mpr ⟨?_, ?_⟩,
    fun x hx ↦ ?_⟩
  · intro x hx
    exact diffOrderOn_mean_snd hI le_rfl (hf.of_le (by omega)) hf' hp hp0' hp1' hx
  · intro y hy
    simpa only [Function.iterate_one] using
      diffOrderOn_partialSnd_mean_fst hI le_rfl hf hf' hp hp0' hp1' hy
  · have hq := ((hp0'.hasDerivAt hI le_rfl hx).fun_mul (hp1'.hasDerivAt hI le_rfl hx)).deriv
    rw [partialFst_partialSnd_mean_diag hI hf hf' hp hp0' hp1' hx, hq]
    have hp00 : p 0 x ≠ 0 := (hp 0 x hx).ne'
    have hp10 : p 1 x ≠ 0 := (hp 1 x hx).ne'
    have hdf : deriv f x ≠ 0 := hf' x hx
    have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
    field_simp

private lemma xxy_prod_eq_zero {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    deriv (p 1) y *
        (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) ^ 2 +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            (_root_.partialFst^[2] (bajraktarevicMean2 I f p)) (x, y)) +
      (iteratedDeriv 2 (p 0) x *
          (deriv f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y)) +
        2 * deriv (p 0) x *
          (iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
              _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
              _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) +
            deriv f (bajraktarevicMean2 I f p (x, y)) *
              _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y))) +
      (p 0 x + p 1 y) *
        (iteratedDeriv 3 f (bajraktarevicMean2 I f p (x, y)) *
            _root_.partialFst (bajraktarevicMean2 I f p) (x, y) ^ 2 *
            _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) +
          iteratedDeriv 2 f (bajraktarevicMean2 I f p (x, y)) *
            ((_root_.partialFst^[2] (bajraktarevicMean2 I f p)) (x, y) *
                _root_.partialSnd (bajraktarevicMean2 I f p) (x, y) +
              2 * _root_.partialFst (bajraktarevicMean2 I f p) (x, y) *
                _root_.partialFst (_root_.partialSnd (bajraktarevicMean2 I f p)) (x, y)) +
          deriv f (bajraktarevicMean2 I f p (x, y)) *
            (_root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p))) (x, y)) = 0 := by
  let M := bajraktarevicMean2 I f p
  have hM2 : ∀ b ∈ I, DiffOrderOn 2 (fun t ↦ M (t, b)) I := fun b hb ↦
    diffOrderOn_mean_fst hI (by omega) (hf.of_le (by omega)) hf' hp hp0 hp1 hb
  have hM1 : ∀ b ∈ I, DiffOrderOn 1 (fun t ↦ M (t, b)) I := fun b hb ↦
    (hM2 b hb).of_le (by omega)
  have hS1 : DiffOrderOn 2 (fun t ↦ _root_.partialSnd M (t, y)) I :=
    diffOrderOn_partialSnd_mean_fst hI (by omega) hf hf' hp hp0 hp1 hy
  have hdp0 := hasDerivAt_deriv_on hI hp0 hx
  have hdfM := hasDerivAt_deriv_f_mean_fst hI (hf.of_le (by omega)) hp hM1 hx hy
  have hddfM := hasDerivAt_iteratedDeriv_two_f_mean_fst hI hf hp hM1 hx hy
  have hM1d := hasDerivAt_partialFst_slice hI (hM2 y hy) hx
  have hS1d := hasDerivAt_slice_fst hI (hS1.of_le (by omega)) hx
  have hS1dd := hasDerivAt_partialFst_slice hI hS1 hx
  have hden : HasDerivAt (fun t ↦ p 0 t + p 1 y) (deriv (p 0) x) x := by
    simpa using (hp0.hasDerivAt hI (by omega) hx).fun_add (hasDerivAt_const x (p 1 y))
  have ht1 := (hdfM.fun_mul hM1d).const_mul (deriv (p 1) y)
  have ht2 := hdp0.fun_mul (hdfM.fun_mul hS1d)
  have hprod_mid := ((hddfM.fun_mul hM1d).fun_mul hS1d).fun_add (hdfM.fun_mul hS1dd)
  have ht3 := hden.fun_mul hprod_mid
  have hd := eq_zero_of_hasDerivAt_eq_zero_on hI
    (fun t ht ↦ xy_prod_eq_zero hI (hf.of_le (by omega)) hf' hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) ht hy) hx
    ((ht1.fun_add ht2).fun_add ht3)
  linear_combination hd

/-- Expanded third-order mixed partial derivative `∂₁²∂₂` of `bajraktarevicMean2 I f p` along the
diagonal prior to grouping into symmetric weight combinations. -/
theorem partialFst_two_partialSnd_mean_diag_raw {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    (_root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p))) (diagMap x) =
      ((2 * deriv (p 0) x * (deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x -
          deriv (p 1) x * p 1 x) -
          iteratedDeriv 2 (p 0) x * p 1 x * weightSum p x) / weightSum p x ^ 3) -
        ((2 * deriv (p 0) x * p 1 x + deriv (p 1) x * p 0 x) * (p 1 x - p 0 x) /
          weightSum p x ^ 3) * (iteratedDeriv 2 f x / deriv f x) -
        (p 0 x * p 1 x * (p 1 x - 2 * p 0 x) / weightSum p x ^ 3) *
          (iteratedDeriv 2 f x / deriv f x) ^ 2 -
        (p 0 x ^ 2 * p 1 x / weightSum p x ^ 3) * (iteratedDeriv 3 f x / deriv f x) := by
  have hm_self := bajraktarevicMean2_diag_self hI
    (hf.differentiableOn (by omega)) hf' hp hx
  have hf1 := (theorem5_part_i_fst hI (hf.of_le (by omega)) hf' hp hp0.continuousOn x hx).2
  have hs1 := (theorem5_part_i_snd hI (hf.of_le (by omega)) hf' hp hp1.continuousOn x hx).2
  have hf2 := partialFst_two_mean_diag hI (hf.of_le (by omega)) hf' hp hp0 hp1 hx
  have h12 := partialFst_partialSnd_mean_diag hI (hf.of_le (by omega)) hf' hp
    (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx
  have h21 := xxy_prod_eq_zero hI hf hf' hp hp0 hp1 hx hx
  rw [diagMap_apply] at hf1 hs1 hf2 h12 ⊢
  rw [hm_self, hf1, hs1, hf2, h12, weightSum_apply] at h21
  have hdf : deriv f x ≠ 0 := hf' x hx
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  rw [weightSum_apply] at hws ⊢
  field_simp at h21 ⊢
  linear_combination h21

/-- First derivative of `(p 0 t - p 1 t) / weightSum p t` at `x ∈ I`. -/
theorem hasDerivAt_p_sub_div_weightSum {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 1 (p 0) I) (hp1 : DiffOrderOn 1 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun t ↦ (p 0 t - p 1 t) / weightSum p t)
      (2 * (deriv (p 0) x * p 1 x - p 0 x * deriv (p 1) x) / weightSum p x ^ 2) x := by
  have hnum := (hp0.hasDerivAt hI le_rfl hx).fun_sub (hp1.hasDerivAt hI le_rfl hx)
  have hden : HasDerivAt (weightSum p) (deriv (p 0) x + deriv (p 1) x) x := by
    rw [weightSum_def]
    exact (hp0.hasDerivAt hI le_rfl hx).fun_add (hp1.hasDerivAt hI le_rfl hx)
  refine (hnum.fun_div hden (weightSum_ne_zero hp hx)).congr_deriv ?_
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  rw [weightSum_apply] at hws ⊢
  field_simp
  ring

private lemma iteratedDeriv_two_p_sub_div_weightSum {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    iteratedDeriv 2 (fun t ↦ (p 0 t - p 1 t) / weightSum p t) x =
      (2 * (iteratedDeriv 2 (p 0) x * p 1 x - p 0 x * iteratedDeriv 2 (p 1) x) * weightSum p x -
          4 * (deriv (p 0) x * p 1 x - p 0 x * deriv (p 1) x) * (deriv (p 0) x + deriv (p 1) x)) /
        weightSum p x ^ 3 := by
  have hev : deriv (fun t ↦ (p 0 t - p 1 t) / weightSum p t) =ᶠ[𝓝 x]
      fun t ↦ 2 * (deriv (p 0) t * p 1 t - p 0 t * deriv (p 1) t) / weightSum p t ^ 2 := by
    filter_upwards [isOpenInterval_mem_nhds hI hx] with t ht
    exact (hasDerivAt_p_sub_div_weightSum hI hp (hp0.of_le (by omega)) (hp1.of_le (by omega))
      ht).deriv
  have hdp0 := hasDerivAt_deriv_on hI hp0 hx
  have hdp1 := hasDerivAt_deriv_on hI hp1 hx
  have hp0d := hp0.hasDerivAt hI (by omega) hx
  have hp1d := hp1.hasDerivAt hI (by omega) hx
  have hnum : HasDerivAt (fun t ↦ 2 * (deriv (p 0) t * p 1 t - p 0 t * deriv (p 1) t))
      (2 * (iteratedDeriv 2 (p 0) x * p 1 x - p 0 x * iteratedDeriv 2 (p 1) x)) x := by
    refine (((hdp0.fun_mul hp1d).fun_sub (hp0d.fun_mul hdp1)).const_mul 2).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun t ↦ weightSum p t ^ 2)
      (2 * weightSum p x * (deriv (p 0) x + deriv (p 1) x)) x := by
    have hws : HasDerivAt (weightSum p) (deriv (p 0) x + deriv (p 1) x) x := by
      rw [weightSum_def]
      exact hp0d.fun_add hp1d
    simpa using hws.fun_pow 2
  have hq := hnum.fun_div hden (pow_ne_zero 2 (weightSum_ne_zero hp hx))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hq.deriv]
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  field_simp
  ring

/-- First derivative of `p 0 t * p 1 t / weightSum p t ^ 2` at `x ∈ I`. -/
theorem hasDerivAt_weightProd_div_weightSum_sq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 1 (p 0) I) (hp1 : DiffOrderOn 1 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun t ↦ p 0 t * p 1 t / weightSum p t ^ 2)
      (((deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) * weightSum p x -
          2 * (p 0 x * p 1 x) * (deriv (p 0) x + deriv (p 1) x)) / weightSum p x ^ 3) x := by
  have hp0d := hp0.hasDerivAt hI le_rfl hx
  have hp1d := hp1.hasDerivAt hI le_rfl hx
  have hnum := hp0d.fun_mul hp1d
  have hden : HasDerivAt (fun t ↦ weightSum p t ^ 2)
      (2 * weightSum p x * (deriv (p 0) x + deriv (p 1) x)) x := by
    have hws : HasDerivAt (weightSum p) (deriv (p 0) x + deriv (p 1) x) x := by
      rw [weightSum_def]
      exact hp0d.fun_add hp1d
    simpa using hws.fun_pow 2
  refine (hnum.fun_div hden (pow_ne_zero 2 (weightSum_ne_zero hp hx))).congr_deriv ?_
  have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
  field_simp

/-- First derivative of the logarithmic-derivative combination
`deriv (p 0 * p 1) / (p 0 * p 1) + iteratedDeriv 2 f / deriv f` at `x ∈ I`. -/
theorem hasDerivAt_logDeriv_combo {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hf' : ∀ z ∈ I, deriv f z ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt
      (fun t ↦ deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
        iteratedDeriv 2 f t / deriv f t)
      ((((iteratedDeriv 2 (p 0) x * p 1 x + 2 * deriv (p 0) x * deriv (p 1) x +
            p 0 x * iteratedDeriv 2 (p 1) x) * (p 0 x * p 1 x) -
          (deriv (p 0) x * p 1 x + p 0 x * deriv (p 1) x) ^ 2) / (p 0 x * p 1 x) ^ 2) +
        ((iteratedDeriv 3 f x * deriv f x - iteratedDeriv 2 f x ^ 2) / deriv f x ^ 2)) x := by
  have hev : (fun t ↦ deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
        iteratedDeriv 2 f t / deriv f t) =ᶠ[𝓝 x]
      fun t ↦ (deriv (p 0) t * p 1 t + p 0 t * deriv (p 1) t) / (p 0 t * p 1 t) +
        iteratedDeriv 2 f t / deriv f t := by
    filter_upwards [isOpenInterval_mem_nhds hI hx] with t ht
    have hm := ((hp0.hasDerivAt hI (by omega) ht).fun_mul
      (hp1.hasDerivAt hI (by omega) ht)).deriv
    rw [hm]
  have hdp0 := hasDerivAt_deriv_on hI hp0 hx
  have hdp1 := hasDerivAt_deriv_on hI hp1 hx
  have hp0d := hp0.hasDerivAt hI (by omega) hx
  have hp1d := hp1.hasDerivAt hI (by omega) hx
  have hnum_p : HasDerivAt (fun t ↦ deriv (p 0) t * p 1 t + p 0 t * deriv (p 1) t)
      (iteratedDeriv 2 (p 0) x * p 1 x + 2 * deriv (p 0) x * deriv (p 1) x +
        p 0 x * iteratedDeriv 2 (p 1) x) x := by
    refine ((hdp0.fun_mul hp1d).fun_add (hp0d.fun_mul hdp1)).congr_deriv ?_
    ring
  have hp_at := hnum_p.fun_div (hp0d.fun_mul hp1d)
    (mul_ne_zero (hp 0 x hx).ne' (hp 1 x hx).ne')
  have hf_at : HasDerivAt (fun t ↦ iteratedDeriv 2 f t / deriv f t)
      ((iteratedDeriv 3 f x * deriv f x - iteratedDeriv 2 f x ^ 2) / deriv f x ^ 2) x := by
    refine ((hf.iteratedDeriv_succ hI (k := 2) (by omega) hx).fun_div
      (hasDerivAt_deriv_on hI (hf.of_le (by omega)) hx) (hf' x hx)).congr_deriv ?_
    ring
  refine ((hp_at.fun_add hf_at).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Third-order mixed partial derivative `∂₁²∂₂` of `bajraktarevicMean2 I f p` along the diagonal
(Theorem 5(iii), ). -/
theorem theorem5_part_iii {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DiffOrderOn 3 f I) (hf' : ∀ x ∈ I, deriv f x ≠ 0)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp0 : DiffOrderOn 2 (p 0) I) (hp1 : DiffOrderOn 2 (p 1) I) :
    HasPartialOrdOn 2 1 (bajraktarevicMean2 I f p) (I ×ˢ I) ∧
      ∀ x ∈ I,
        _root_.partialFst^[2] (_root_.partialSnd (bajraktarevicMean2 I f p)) (diagMap x) =
          -(1 / 4 : ℝ) * iteratedDeriv 2 (fun t ↦ (p 0 t - p 1 t) / weightSum p t) x -
            (3 * weightSum p x * (p 0 x - p 1 x) / (16 * (p 0 x * p 1 x))) *
              (deriv (fun t ↦ (p 0 t - p 1 t) / weightSum p t) x) ^ 2 -
            (1 / 2 : ℝ) * deriv (fun t ↦ (p 0 t * p 1 t / weightSum p t ^ 2) *
              (deriv (fun s ↦ p 0 s * p 1 s) t / (p 0 t * p 1 t) +
                iteratedDeriv 2 f t / deriv f t)) x +
            (3 * (p 0 x * p 1 x) / (4 * weightSum p x ^ 2)) *
              ((p 0 x - p 1 x) / weightSum p x) *
              (deriv (fun t ↦ p 0 t * p 1 t) x / (p 0 x * p 1 x) +
                iteratedDeriv 2 f x / deriv f x) ^ 2 -
            (p 0 x * p 1 x / (2 * weightSum p x ^ 2)) * ((p 0 x - p 1 x) / weightSum p x) *
              Dynamics.schwarzian f x := by
  refine ⟨(hasPartialOrdOn_prod_iff 2 1 (bajraktarevicMean2 I f p) I).mpr ⟨?_, ?_⟩,
    fun x hx ↦ ?_⟩
  · intro x hx
    exact diffOrderOn_mean_snd hI (by omega) (hf.of_le (by omega)) hf' hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx
  · intro y hy
    simpa only [Function.iterate_one] using
      diffOrderOn_partialSnd_mean_fst hI (by omega) hf hf' hp hp0 hp1 hy
  · have h_lhs := partialFst_two_partialSnd_mean_diag_raw hI hf hf' hp hp0 hp1 hx
    have hd_sub := (hasDerivAt_p_sub_div_weightSum hI hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx).deriv
    have hdd_sub := iteratedDeriv_two_p_sub_div_weightSum hI hp hp0 hp1 hx
    have hw := hasDerivAt_weightProd_div_weightSum_sq hI hp
      (hp0.of_le (by omega)) (hp1.of_le (by omega)) hx
    have hr := hasDerivAt_logDeriv_combo hI hf hf' hp hp0 hp1 hx
    have hd_prod := ((hp0.hasDerivAt hI (by omega) hx).fun_mul
      (hp1.hasDerivAt hI (by omega) hx)).deriv
    have hd_wr := (hw.fun_mul hr).deriv
    rw [h_lhs, hd_sub, hdd_sub, hd_wr, hd_prod, Dynamics.schwarzian_def, weightSum_apply]
    have hp00 : p 0 x ≠ 0 := (hp 0 x hx).ne'
    have hp10 : p 1 x ≠ 0 := (hp 1 x hx).ne'
    have hdf : deriv f x ≠ 0 := hf' x hx
    have hws : weightSum p x ≠ 0 := weightSum_ne_zero hp hx
    rw [weightSum_apply] at hws
    field_simp
    ring

end

end Papers.arxiv_2303_10997
