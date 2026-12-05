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

public import Papers.arxiv_2303_10997.IntervalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Generalized Bajraktarević Means, Separate Regularity, and Weight Regularity

Regularity theory for $2$-variable generalized Bajraktarević means `bajraktarevicMean2 I f p`
built on canonical `Real.bajraktarevicMean`, `Real.IsOpenInterval`, and `Real.IsStrictMeanOn`:
weight-sum properties, $2$-variable evaluation and strict-mean bounds, separate continuity and
$k$-times (continuous) differentiability, Lemma 1 transferring separate regularity
from a matching strict mean near the diagonal to the weight functions, and forward joint and
separate regularity of `bajraktarevicMean2`.

## Main declarations

- **Weight sums and 2-variable `Real.bajraktarevicMean` lemmas**: `weightSum_pos`,
  `weightSum_ne_zero`, `continuousOn_weightSum`, `diffOrderOn_weightSum`,
  `contDiffOn_weightSum`, `bajraktarevicMean2_apply`, `apply_bajraktarevicMean2`,
  `bajraktarevicMean2_mem`, `bajraktarevicMean2_self`, `bajraktarevicMean2_eq_iff`,
  `bajraktarevicMean2_swap`, `bajraktarevicMean2_congr`, `strictBetween_of_isStrictMeanOn`,
  `isStrictMeanOn_bajraktarevicMean_two`, `strictBetween_bajraktarevicMean2`.
- **Separate regularity API**: `IsSeparatelyContinuousOn.mono`, `IsSeparatelyContinuousOn.swap`,
  `IsSeparatelyContinuousOn.congrOn`, `isSeparatelyContinuousOn_of_continuousOn`,
  `IsSeparatelyDiffOrderOn.continuousOn`, `IsSeparatelyDiffOrderOn.of_le`,
  `IsSeparatelyDiffOrderOn.mono`, `IsSeparatelyDiffOrderOn.swap`,
  `IsSeparatelyDiffOrderOn.congrOn`, `IsSeparatelyContDiffOn.continuousOn`,
  `IsSeparatelyContDiffOn.of_le`, `IsSeparatelyContDiffOn.mono`, `IsSeparatelyContDiffOn.swap`,
  `IsSeparatelyContDiffOn.congrOn`, `IsSeparatelyContDiffOn.isSeparatelyDiffOrderOn`,
  `isSeparatelyContDiffOn_of_contDiffOn`, `isSeparatelyDiffOrderOn_of_contDiffOn`.
- **Weight regularity from strict means (Lemma 1 )**:
  `continuousOn_weights_of_eqOn_strictMeanOn`, `diffOrderOn_weights_of_eqOn_strictMeanOn`,
  `contDiffOn_weights_of_eqOn_strictMeanOn`, `lemma1_part_i`, `lemma1_part_ii_diffOrderOn`,
  `lemma1_part_ii_contDiffOn`.
- **Forward regularity of `bajraktarevicMean2`**: `continuousOn_bajraktarevicMean2`,
  `contDiffOn_bajraktarevicMean2`, `isSeparatelyContDiffOn_bajraktarevicMean2`,
  `isSeparatelyDiffOrderOn_bajraktarevicMean2`.

## Source correspondence

- `main.tex` (`arXiv:2303.10997v1`):
  - Section 1: `bajraktarevicMean2_apply`,
    `isStrictMeanOn_bajraktarevicMean_two`, `strictBetween_bajraktarevicMean2`.
  - Section 2:
    `continuousOn_weights_of_eqOn_strictMeanOn`, `diffOrderOn_weights_of_eqOn_strictMeanOn`,
    `contDiffOn_weights_of_eqOn_strictMeanOn`, `lemma1_part_i`, `lemma1_part_ii_diffOrderOn`,
    `lemma1_part_ii_contDiffOn`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2303_10997

open Filter PaperLib Set Topology

public section

/-! ### 1. Weight Sums and 2-Variable `Real.bajraktarevicMean` Lemmas -/

/-- Positivity of `weightSum p x = p 0 x + p 1 x` for `x ∈ I`. -/
theorem weightSum_pos {p : Fin 2 → ℝ → ℝ} {I : Set ℝ}
    (hp : ∀ k, ∀ x ∈ I, 0 < p k x) {x : ℝ} (hx : x ∈ I) :
    0 < weightSum p x :=
  add_pos (hp 0 x hx) (hp 1 x hx)

/-- Nonvanishing of `weightSum p x` for `x ∈ I`. -/
theorem weightSum_ne_zero {p : Fin 2 → ℝ → ℝ} {I : Set ℝ}
    (hp : ∀ k, ∀ x ∈ I, 0 < p k x) {x : ℝ} (hx : x ∈ I) :
    weightSum p x ≠ 0 :=
  (weightSum_pos hp hx).ne'

/-- Continuity of `weightSum p` on `I`. -/
theorem continuousOn_weightSum {p : Fin 2 → ℝ → ℝ} {I : Set ℝ}
    (hp0 : ContinuousOn (p 0) I) (hp1 : ContinuousOn (p 1) I) :
    ContinuousOn (weightSum p) I := by
  rw [weightSum_def]
  exact hp0.add hp1

/-- `k`-times differentiability of `weightSum p` on an open interval `I`. -/
theorem diffOrderOn_weightSum {k : ℕ} {p : Fin 2 → ℝ → ℝ} {I : Set ℝ}
    (hI : Real.IsOpenInterval I) (hp0 : DiffOrderOn k (p 0) I) (hp1 : DiffOrderOn k (p 1) I) :
    DiffOrderOn k (weightSum p) I := by
  rw [weightSum_def]
  exact hp0.add hI hp1

/-- `C^k` regularity of `weightSum p` on `I`. -/
theorem contDiffOn_weightSum {k : WithTop ℕ∞} {p : Fin 2 → ℝ → ℝ} {I : Set ℝ}
    (hp0 : ContDiffOn ℝ k (p 0) I) (hp1 : ContDiffOn ℝ k (p 1) I) :
    ContDiffOn ℝ k (weightSum p) I := by
  rw [weightSum_def]
  exact hp0.add hp1

/-- Explicit 2-variable evaluation of `bajraktarevicMean2 I f p (x, y)`. -/
theorem bajraktarevicMean2_apply (I : Set ℝ) (f : ℝ → ℝ) (p : Fin 2 → ℝ → ℝ) (x y : ℝ) :
    bajraktarevicMean2 I f p (x, y) =
      Real.intervalInv I f ((p 0 x * f x + p 1 y * f y) / (p 0 x + p 1 y)) := by
  rw [bajraktarevicMean2_def, Real.bajraktarevicMean_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

private lemma weightedAvg_mem_image_two {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) {p : Fin 2 → ℝ → ℝ}
    (hp : ∀ k, ∀ z ∈ I, 0 < p k z) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (p 0 x * f x + p 1 y * f y) / (p 0 x + p 1 y) ∈ f '' I := by
  have h := Real.weightedAvg_mem_image hI hfc (p := p) (x := ![x, y])
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
    (Fin.forall_fin_two.mpr ⟨(hp 0 x hx).le, (hp 1 y hy).le⟩)
    (by rw [Fin.sum_univ_two]; exact add_pos (hp 0 x hx) (hp 1 y hy))
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

/-- Evaluating `f` on `bajraktarevicMean2 I f p (x, y)` recovers the weighted average of `f x` and
`f y` for `x, y ∈ I`. -/
theorem apply_bajraktarevicMean2 {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) {p : Fin 2 → ℝ → ℝ}
    (hp : ∀ k, ∀ z ∈ I, 0 < p k z) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f (bajraktarevicMean2 I f p (x, y)) = (p 0 x * f x + p 1 y * f y) / (p 0 x + p 1 y) := by
  have h := Real.apply_bajraktarevicMean hI hfc (p := p) (x := ![x, y])
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
    (Fin.forall_fin_two.mpr ⟨(hp 0 x hx).le, (hp 1 y hy).le⟩)
    (by rw [Fin.sum_univ_two]; exact add_pos (hp 0 x hx) (hp 1 y hy))
  simpa only [bajraktarevicMean2_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

/-- Values of `bajraktarevicMean2 I f p` on `I ×ˢ I` remain in `I`. -/
theorem bajraktarevicMean2_mem {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) {p : Fin 2 → ℝ → ℝ}
    (hp : ∀ k, ∀ z ∈ I, 0 < p k z) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    bajraktarevicMean2 I f p (x, y) ∈ I :=
  Real.bajraktarevicMean_mem hI hfc (p := p) (x := ![x, y])
    (Fin.forall_fin_two.mpr ⟨hx, hy⟩)
    (Fin.forall_fin_two.mpr ⟨(hp 0 x hx).le, (hp 1 y hy).le⟩)
    (by rw [Fin.sum_univ_two]; exact add_pos (hp 0 x hx) (hp 1 y hy))

/-- Reflexivity on the diagonal: `bajraktarevicMean2 I f p (x, x) = x`. -/
theorem bajraktarevicMean2_self {I : Set ℝ} {f : ℝ → ℝ} (hf : InjOn f I)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z) {x : ℝ} (hx : x ∈ I) :
    bajraktarevicMean2 I f p (x, x) = x := by
  have hv : (![x, x] : Fin 2 → ℝ) = fun _ ↦ x := by
    ext i
    fin_cases i <;> rfl
  rw [bajraktarevicMean2_def, hv]
  exact Real.bajraktarevicMean_diag hf p hx
    (by rw [Fin.sum_univ_two]; exact (add_pos (hp 0 x hx) (hp 1 x hx)).ne')

/-- Characterization of `bajraktarevicMean2 I f p (x, y) = m` for `x, y, m ∈ I`. -/
theorem bajraktarevicMean2_eq_iff {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) (hf : InjOn f I) {p : Fin 2 → ℝ → ℝ}
    (hp : ∀ k, ∀ z ∈ I, 0 < p k z) {x y m : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hm : m ∈ I) :
    bajraktarevicMean2 I f p (x, y) = m ↔
      (p 0 x * f x + p 1 y * f y) / (p 0 x + p 1 y) = f m := by
  constructor
  · intro h
    rw [← h]
    exact (apply_bajraktarevicMean2 hI hfc hp hx hy).symm
  · intro h
    rw [bajraktarevicMean2_apply, h]
    exact Real.intervalInv_apply_eq hf hm

/-- Symmetry of `bajraktarevicMean2` under swapping arguments and weight components. -/
theorem bajraktarevicMean2_swap (I : Set ℝ) (f : ℝ → ℝ) (p : Fin 2 → ℝ → ℝ) (x y : ℝ) :
    bajraktarevicMean2 I f ![p 1, p 0] (y, x) = bajraktarevicMean2 I f p (x, y) := by
  simp only [bajraktarevicMean2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [add_comm (p 1 y * f y) (p 0 x * f x), add_comm (p 1 y) (p 0 x)]

/-- Congruence of `bajraktarevicMean2` on `I ×ˢ I` under agreement of generators and weights on
`I`. -/
theorem bajraktarevicMean2_congr {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf : EqOn f₁ f₂ I)
    {p₁ p₂ : Fin 2 → ℝ → ℝ} (hp : ∀ k, EqOn (p₁ k) (p₂ k) I) :
    EqOn (bajraktarevicMean2 I f₁ p₁) (bajraktarevicMean2 I f₂ p₂) (I ×ˢ I) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact Real.bajraktarevicMean_congr hf hp (Fin.forall_fin_two.mpr ⟨hx, hy⟩)

/-- A 2-variable strict mean `M` on `I` satisfies `min x y < M ![x, y] < max x y` for `x ≠ y`. -/
theorem strictBetween_of_isStrictMeanOn {I : Set ℝ} {M : (Fin 2 → ℝ) → ℝ}
    (hM : Real.IsStrictMeanOn I 2 M) :
    ∀ x ∈ I, ∀ y ∈ I, x ≠ y → min x y < M ![x, y] ∧ M ![x, y] < max x y := by
  intro x hx y hy hne
  have hv : ∀ i : Fin 2, (![x, y] : Fin 2 → ℝ) i ∈ I := Fin.forall_fin_two.mpr ⟨hx, hy⟩
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := (Real.isStrictMeanOn_iff.mp hM).2 ![x, y] hv ⟨0, 1, hxy⟩
    rw [min_eq_left hxy.le, max_eq_right hxy.le]
    fin_cases i <;> fin_cases j <;> dsimp only at hi hj
    · exact ⟨hi, hj.trans hxy⟩
    · exact ⟨hi, hj⟩
    · exact ⟨hxy.trans hi, hj.trans hxy⟩
    · exact ⟨hxy.trans hi, hj⟩
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := (Real.isStrictMeanOn_iff.mp hM).2 ![x, y] hv ⟨1, 0, hyx⟩
    rw [min_eq_right hyx.le, max_eq_left hyx.le]
    fin_cases i <;> fin_cases j <;> dsimp only at hi hj
    · exact ⟨hyx.trans hi, hj⟩
    · exact ⟨hyx.trans hi, hj.trans hyx⟩
    · exact ⟨hi, hj⟩
    · exact ⟨hi, hj.trans hyx⟩

/-- Every $2$-variable generalized Bajraktarević mean with a continuous strictly monotone generator
and positive weights on an open interval `I` is a strict mean on `I`. -/
theorem isStrictMeanOn_bajraktarevicMean_two {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x) :
    Real.IsStrictMeanOn I 2 (Real.bajraktarevicMean I f p) :=
  Real.isStrictMeanOn_bajraktarevicMean hI hfc hfm Nat.zero_lt_two hp

/-- Strict betweenness `min x y < bajraktarevicMean2 I f p (x, y) < max x y` for `x ≠ y` in `I`. -/
theorem strictBetween_bajraktarevicMean2 {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    {p : Fin 2 → ℝ → ℝ} (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) :
    min x y < bajraktarevicMean2 I f p (x, y) ∧
      bajraktarevicMean2 I f p (x, y) < max x y :=
  strictBetween_of_isStrictMeanOn (isStrictMeanOn_bajraktarevicMean_two hI hfc hfm hp)
    x hx y hy hne

/-! ### 2. Separate Regularity API -/

namespace IsSeparatelyContinuousOn

variable {M M₁ M₂ : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}

/-- Restrict separate continuity to a subset. -/
theorem mono (hM : IsSeparatelyContinuousOn M U) (hVU : V ⊆ U) :
    IsSeparatelyContinuousOn M V := by
  rw [isSeparatelyContinuousOn_iff] at hM ⊢
  exact ⟨fun y ↦ (hM.1 y).mono (fun _ hx ↦ hVU hx), fun x ↦ (hM.2 x).mono (fun _ hy ↦ hVU hy)⟩

/-- Swap arguments in separate continuity. -/
theorem swap (hM : IsSeparatelyContinuousOn M U) :
    IsSeparatelyContinuousOn (M ∘ Prod.swap) (Prod.swap ⁻¹' U) := by
  rw [isSeparatelyContinuousOn_iff] at hM ⊢
  exact ⟨hM.2, hM.1⟩

/-- Transport separate continuity along pointwise equality on `U`. -/
theorem congrOn (hM : IsSeparatelyContinuousOn M₁ U) (heq : EqOn M₁ M₂ U) :
    IsSeparatelyContinuousOn M₂ U := by
  rw [isSeparatelyContinuousOn_iff] at hM ⊢
  exact ⟨fun y ↦ (hM.1 y).congr (fun _ hx ↦ (heq hx).symm),
    fun x ↦ (hM.2 x).congr (fun _ hy ↦ (heq hy).symm)⟩

end IsSeparatelyContinuousOn

/-- Joint continuity on `U` implies separate continuity on `U`. -/
theorem isSeparatelyContinuousOn_of_continuousOn {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hM : ContinuousOn M U) : IsSeparatelyContinuousOn M U :=
  (isSeparatelyContinuousOn_iff M U).mpr
    ⟨fun _ ↦ hM.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ hx,
      fun _ ↦ hM.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ hy⟩

private lemma eqOn_iteratedDeriv_of_isOpen {S : Set ℝ} (hS : IsOpen S) {f g : ℝ → ℝ}
    (heq : EqOn f g S) (k : ℕ) : EqOn (iteratedDeriv k f) (iteratedDeriv k g) S := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using heq
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hS.mem_nhds hx) ih)

private lemma diffOrderOn_congrOn_of_isOpen {k : ℕ} {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : DiffOrderOn k f S) (hS : IsOpen S) (heq : EqOn f g S) : DiffOrderOn k g S := by
  rw [diffOrderOn_iff] at hf ⊢
  exact ⟨hf.1.congr (fun _ hx ↦ (heq hx).symm),
    fun j hj ↦ (hf.2 j hj).congr (fun _ hx ↦ (eqOn_iteratedDeriv_of_isOpen hS heq j hx).symm)⟩

private lemma diffOrderOn_of_contDiffOn_isOpen {k : ℕ} {g : ℝ → ℝ} {S : Set ℝ}
    (hS : IsOpen S) (hg : ContDiffOn ℝ k g S) : DiffOrderOn k g S := by
  have hcd := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hS.uniqueDiffOn).mp hg
  refine (diffOrderOn_iff k g S).mpr ⟨hg.continuousOn, fun j hj ↦ ?_⟩
  exact (differentiableOn_congr (iteratedDerivWithin_of_isOpen hS)).mp (hcd.2 j hj)

namespace IsSeparatelyDiffOrderOn

variable {m k : ℕ} {M M₁ M₂ : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}

/-- Separate `DiffOrderOn` implies separate continuity. -/
theorem continuousOn (hM : IsSeparatelyDiffOrderOn k M U) : IsSeparatelyContinuousOn M U := by
  rw [isSeparatelyDiffOrderOn_iff] at hM
  exact (isSeparatelyContinuousOn_iff M U).mpr
    ⟨fun y ↦ (hM.1 y).continuousOn, fun x ↦ (hM.2 x).continuousOn⟩

/-- Weaken separate differentiability order from `k` to `m ≤ k`. -/
theorem of_le (hM : IsSeparatelyDiffOrderOn k M U) (hmk : m ≤ k) :
    IsSeparatelyDiffOrderOn m M U := by
  rw [isSeparatelyDiffOrderOn_iff] at hM ⊢
  exact ⟨fun y ↦ (hM.1 y).of_le hmk, fun x ↦ (hM.2 x).of_le hmk⟩

/-- Restrict separate `DiffOrderOn` to a subset. -/
theorem mono (hM : IsSeparatelyDiffOrderOn k M U) (hVU : V ⊆ U) :
    IsSeparatelyDiffOrderOn k M V := by
  rw [isSeparatelyDiffOrderOn_iff] at hM ⊢
  exact ⟨fun y ↦ (hM.1 y).mono (fun _ hx ↦ hVU hx), fun x ↦ (hM.2 x).mono (fun _ hy ↦ hVU hy)⟩

/-- Swap arguments in separate `DiffOrderOn`. -/
theorem swap (hM : IsSeparatelyDiffOrderOn k M U) :
    IsSeparatelyDiffOrderOn k (M ∘ Prod.swap) (Prod.swap ⁻¹' U) := by
  rw [isSeparatelyDiffOrderOn_iff] at hM ⊢
  exact ⟨hM.2, hM.1⟩

/-- Transport separate `DiffOrderOn` along pointwise equality on an open set `U`. -/
theorem congrOn (hM : IsSeparatelyDiffOrderOn k M₁ U) (hU : IsOpen U) (heq : EqOn M₁ M₂ U) :
    IsSeparatelyDiffOrderOn k M₂ U := by
  rw [isSeparatelyDiffOrderOn_iff] at hM ⊢
  refine ⟨fun y ↦ diffOrderOn_congrOn_of_isOpen (hM.1 y) ?_ (fun x hx ↦ heq hx),
    fun x ↦ diffOrderOn_congrOn_of_isOpen (hM.2 x) ?_ (fun y hy ↦ heq hy)⟩
  · exact hU.preimage (continuous_id.prodMk continuous_const)
  · exact hU.preimage (continuous_const.prodMk continuous_id)

end IsSeparatelyDiffOrderOn

namespace IsSeparatelyContDiffOn

variable {m k : ℕ} {M M₁ M₂ : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}

/-- Separate `C^k` regularity implies separate continuity. -/
theorem continuousOn (hM : IsSeparatelyContDiffOn k M U) : IsSeparatelyContinuousOn M U := by
  rw [isSeparatelyContDiffOn_iff] at hM
  exact (isSeparatelyContinuousOn_iff M U).mpr
    ⟨fun y ↦ (hM.1 y).continuousOn, fun x ↦ (hM.2 x).continuousOn⟩

/-- Weaken separate `C^k` regularity from `k` to `m ≤ k`. -/
theorem of_le (hM : IsSeparatelyContDiffOn k M U) (hmk : m ≤ k) :
    IsSeparatelyContDiffOn m M U := by
  rw [isSeparatelyContDiffOn_iff] at hM ⊢
  exact ⟨fun y ↦ (hM.1 y).of_le (by exact_mod_cast hmk),
    fun x ↦ (hM.2 x).of_le (by exact_mod_cast hmk)⟩

/-- Restrict separate `C^k` regularity to a subset. -/
theorem mono (hM : IsSeparatelyContDiffOn k M U) (hVU : V ⊆ U) :
    IsSeparatelyContDiffOn k M V := by
  rw [isSeparatelyContDiffOn_iff] at hM ⊢
  exact ⟨fun y ↦ (hM.1 y).mono (fun _ hx ↦ hVU hx), fun x ↦ (hM.2 x).mono (fun _ hy ↦ hVU hy)⟩

/-- Swap arguments in separate `C^k` regularity. -/
theorem swap (hM : IsSeparatelyContDiffOn k M U) :
    IsSeparatelyContDiffOn k (M ∘ Prod.swap) (Prod.swap ⁻¹' U) := by
  rw [isSeparatelyContDiffOn_iff] at hM ⊢
  exact ⟨hM.2, hM.1⟩

/-- Transport separate `C^k` regularity along pointwise equality on `U`. -/
theorem congrOn (hM : IsSeparatelyContDiffOn k M₁ U) (heq : EqOn M₁ M₂ U) :
    IsSeparatelyContDiffOn k M₂ U := by
  rw [isSeparatelyContDiffOn_iff] at hM ⊢
  exact ⟨fun y ↦ (hM.1 y).congr (fun _ hx ↦ (heq hx).symm),
    fun x ↦ (hM.2 x).congr (fun _ hy ↦ (heq hy).symm)⟩

/-- On an open set `U`, separate `C^k` regularity implies separate `DiffOrderOn k`. -/
theorem isSeparatelyDiffOrderOn (hM : IsSeparatelyContDiffOn k M U) (hU : IsOpen U) :
    IsSeparatelyDiffOrderOn k M U := by
  rw [isSeparatelyContDiffOn_iff] at hM
  refine (isSeparatelyDiffOrderOn_iff k M U).mpr
    ⟨fun y ↦ diffOrderOn_of_contDiffOn_isOpen ?_ (hM.1 y),
      fun x ↦ diffOrderOn_of_contDiffOn_isOpen ?_ (hM.2 x)⟩
  · exact hU.preimage (continuous_id.prodMk continuous_const)
  · exact hU.preimage (continuous_const.prodMk continuous_id)

end IsSeparatelyContDiffOn

/-- Joint `C^k` regularity on `U` implies separate `C^k` regularity on `U`. -/
theorem isSeparatelyContDiffOn_of_contDiffOn {k : ℕ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hM : ContDiffOn ℝ k M U) : IsSeparatelyContDiffOn k M U :=
  (isSeparatelyContDiffOn_iff k M U).mpr
    ⟨fun _ ↦ hM.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) fun _ hx ↦ hx,
      fun _ ↦ hM.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun _ hy ↦ hy⟩

/-- Joint `C^k` regularity on an open set `U` implies separate `DiffOrderOn k` on `U`. -/
theorem isSeparatelyDiffOrderOn_of_contDiffOn {k : ℕ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hM : ContDiffOn ℝ k M U) (hU : IsOpen U) : IsSeparatelyDiffOrderOn k M U :=
  (isSeparatelyContDiffOn_of_contDiffOn hM).isSeparatelyDiffOrderOn hU

/-! ### 3. Weight Regularity from Strict Means (Lemma 1 ) -/

private lemma mem_of_between_of_ne {I : Set ℝ} (hI : Real.IsOpenInterval I) {x y z : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hbtw : min x y < z ∧ z < max x y) : z ∈ I := by
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle] at hbtw
    rw [max_eq_right hle] at hbtw
    exact isOpenInterval_Icc_subset hI hx hy ⟨hbtw.1.le, hbtw.2.le⟩
  · rw [min_eq_right hle] at hbtw
    rw [max_eq_left hle] at hbtw
    exact isOpenInterval_Icc_subset hI hy hx ⟨hbtw.1.le, hbtw.2.le⟩

private lemma ne_right_of_between {x y z : ℝ}
    (hbtw : min x y < z ∧ z < max x y) : z ≠ y := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy] at hbtw
    exact hbtw.2.ne
  · rw [min_eq_right hyx] at hbtw
    exact hbtw.1.ne'

private lemma sub_apply_strictMeanOn_ne_zero
    {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {f : ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    (hU_sub : U ⊆ I ×ˢ I) {x y : ℝ} (hxy : (x, y) ∈ U) (hne : x ≠ y) :
    f y - f (M (x, y)) ≠ 0 := by
  have hxI : x ∈ I := (hU_sub hxy).1
  have hyI : y ∈ I := (hU_sub hxy).2
  have hbtw := hM x y hxy hne
  have hM_mem : M (x, y) ∈ I := mem_of_between_of_ne hI hxI hyI hbtw
  have hM_ne : M (x, y) ≠ y := ne_right_of_between hbtw
  exact sub_ne_zero.mpr fun h ↦
    hM_ne (Real.injOn_of_strictMono_or_strictAnti hfm hyI hM_mem h).symm

private lemma snd_eq_of_eqOn_strictMeanOn
    {p : Fin 2 → ℝ → ℝ} {I : Set ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    {f : ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hU_sub : U ⊆ I ×ˢ I) (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    {x y : ℝ} (hxy : (x, y) ∈ U) (hne : x ≠ y) :
    p 1 y = p 0 x * ((f (M (x, y)) - f x) / (f y - f (M (x, y)))) := by
  have hxI : x ∈ I := (hU_sub hxy).1
  have hyI : y ∈ I := (hU_sub hxy).2
  have hf_ne : f y - f (M (x, y)) ≠ 0 :=
    sub_apply_strictMeanOn_ne_zero hI hfm hM hU_sub hxy hne
  have havg : (p 0 x * f x + p 1 y * f y) / (p 0 x + p 1 y) = f (M (x, y)) := by
    rw [← heq hxy]
    exact (apply_bajraktarevicMean2 hI hfc hp hxI hyI).symm
  have hmul : p 0 x * f x + p 1 y * f y = f (M (x, y)) * (p 0 x + p 1 y) :=
    (div_eq_iff (add_pos (hp 0 x hxI) (hp 1 y hyI)).ne').mp havg
  field_simp [hf_ne]
  linarith

private lemma mapsTo_mean_ball {M : ℝ × ℝ → ℝ} {I : Set ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    (hU_sub : U ⊆ I ×ˢ I) {x : ℝ} {B : Set ℝ}
    (hx_not : x ∉ B) (hUball : {x} ×ˢ B ⊆ U) : MapsTo (fun y ↦ M (x, y)) B I := by
  intro y hy
  have hxyU := hUball (mk_mem_prod (mem_singleton x) hy)
  have hxy := hU_sub hxyU
  exact mem_of_between_of_ne hI hxy.1 hxy.2 (hM x y hxyU fun h ↦ hx_not (h ▸ hy))

private lemma snd_continuousOn_of_eqOn_strictMeanOn
    {p : Fin 2 → ℝ → ℝ} {I : Set ℝ} (hp : ∀ k, ∀ z ∈ I, 0 < p k z)
    {f : ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I)
    (hdiag : diag I ⊆ U) (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    (hMc : IsSeparatelyContinuousOn M U) :
    ContinuousOn (p 1) I := by
  intro x₀ hx₀
  obtain ⟨x, -, -, ε, hε, hball_sub, hx_not, hUball⟩ :=
    exists_open_ball_prod_subset_ne hI hU_open (fun x hx ↦ hdiag (diagMap_mem_diag hx)) hx₀
  let B : Set ℝ := Metric.ball x₀ ε
  have hM_cont : ContinuousOn (fun y ↦ M (x, y)) B :=
    ((isSeparatelyContinuousOn_iff M U).mp hMc).2 x |>.mono
      fun _ hy ↦ hUball (mk_mem_prod (mem_singleton x) hy)
  have hfM_cont : ContinuousOn (fun y ↦ f (M (x, y))) B :=
    hfc.comp hM_cont (mapsTo_mean_ball hI hM hU_sub hx_not hUball)
  have hrhs_cont : ContinuousOn
      (fun y ↦ p 0 x * ((f (M (x, y)) - f x) / (f y - f (M (x, y))))) B :=
    continuousOn_const.mul ((hfM_cont.sub continuousOn_const).div
      ((hfc.mono hball_sub).sub hfM_cont) fun _ hy ↦
        sub_apply_strictMeanOn_ne_zero hI hfm hM hU_sub
          (hUball (mk_mem_prod (mem_singleton x) hy)) (fun h ↦ hx_not (h ▸ hy)))
  have hp1_cont : ContinuousOn (p 1) B := hrhs_cont.congr fun _ hy ↦
    snd_eq_of_eqOn_strictMeanOn hp hI hfc hfm hU_sub heq hM
      (hUball (mk_mem_prod (mem_singleton x) hy)) (fun h ↦ hx_not (h ▸ hy))
  exact (hp1_cont.continuousAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).continuousWithinAt

private lemma diffOrderOn_of_forall_mem_isOpen {k : ℕ} {g : ℝ → ℝ} {I : Set ℝ}
    (hloc : ∀ x₀ ∈ I, ∃ B : Set ℝ, IsOpen B ∧ x₀ ∈ B ∧ DiffOrderOn k g B) :
    DiffOrderOn k g I := by
  refine (diffOrderOn_iff k g I).mpr ⟨fun x₀ hx₀ ↦ ?_, fun j hj x₀ hx₀ ↦ ?_⟩
  · obtain ⟨B, hB_open, hx₀B, hBg⟩ := hloc x₀ hx₀
    exact (hBg.continuousOn.continuousAt (hB_open.mem_nhds hx₀B)).continuousWithinAt
  · obtain ⟨B, hB_open, hx₀B, hBg⟩ := hloc x₀ hx₀
    exact ((hBg.differentiableOn_iteratedDeriv hj).differentiableAt
      (hB_open.mem_nhds hx₀B)).differentiableWithinAt

private lemma snd_diffOrderOn_of_eqOn_strictMeanOn
    {k : ℕ} {p : Fin 2 → ℝ → ℝ} {I : Set ℝ} (hp : ∀ j, ∀ z ∈ I, 0 < p j z)
    {f : ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I) (hf : DiffOrderOn k f I)
    (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I)
    (hdiag : diag I ⊆ U) (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    (hMd : IsSeparatelyDiffOrderOn k M U) :
    DiffOrderOn k (p 1) I := by
  refine diffOrderOn_of_forall_mem_isOpen fun x₀ hx₀ ↦ ?_
  obtain ⟨x, -, -, ε, hε, hball_sub, hx_not, hUball⟩ :=
    exists_open_ball_prod_subset_ne hI hU_open (fun x hx ↦ hdiag (diagMap_mem_diag hx)) hx₀
  let B : Set ℝ := Metric.ball x₀ ε
  have hB : Real.IsOpenInterval B :=
    Real.isOpenInterval_iff.mpr ⟨⟨x₀, Metric.mem_ball_self hε⟩, Metric.isOpen_ball,
      (convex_ball x₀ ε).ordConnected⟩
  have hM_diff : DiffOrderOn k (fun y ↦ M (x, y)) B :=
    ((isSeparatelyDiffOrderOn_iff k M U).mp hMd).2 x |>.mono
      fun _ hy ↦ hUball (mk_mem_prod (mem_singleton x) hy)
  have hfM_diff : DiffOrderOn k (fun y ↦ f (M (x, y))) B :=
    hf.comp hI hM_diff hB (mapsTo_mean_ball hI hM hU_sub hx_not hUball)
  have hrhs_diff : DiffOrderOn k
      (fun y ↦ p 0 x * ((f (M (x, y)) - f x) / (f y - f (M (x, y))))) B :=
    ((hfM_diff.sub hB (DiffOrderOn.const k (f x) B)).div hB
      ((hf.mono hball_sub).sub hB hfM_diff) fun _ hy ↦
        sub_apply_strictMeanOn_ne_zero hI hfm hM hU_sub
          (hUball (mk_mem_prod (mem_singleton x) hy)) (fun h ↦ hx_not (h ▸ hy))).smul (p 0 x)
  have hp1_diff : DiffOrderOn k (p 1) B :=
    hrhs_diff.congrOn hB fun _ hy ↦ (snd_eq_of_eqOn_strictMeanOn hp hI hf.continuousOn hfm
      hU_sub heq hM (hUball (mk_mem_prod (mem_singleton x) hy))
      (fun h ↦ hx_not (h ▸ hy))).symm
  exact ⟨B, Metric.isOpen_ball, Metric.mem_ball_self hε, hp1_diff⟩

private lemma snd_contDiffOn_of_eqOn_strictMeanOn
    {k : ℕ} {p : Fin 2 → ℝ → ℝ} {I : Set ℝ} (hp : ∀ j, ∀ z ∈ I, 0 < p j z)
    {f : ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I) (hf : ContDiffOn ℝ k f I)
    (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I)
    (hdiag : diag I ⊆ U) (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    (hMc : IsSeparatelyContDiffOn k M U) :
    ContDiffOn ℝ k (p 1) I := by
  intro x₀ hx₀
  obtain ⟨x, -, -, ε, hε, hball_sub, hx_not, hUball⟩ :=
    exists_open_ball_prod_subset_ne hI hU_open (fun x hx ↦ hdiag (diagMap_mem_diag hx)) hx₀
  let B : Set ℝ := Metric.ball x₀ ε
  have hM_cd : ContDiffOn ℝ k (fun y ↦ M (x, y)) B :=
    ((isSeparatelyContDiffOn_iff k M U).mp hMc).2 x |>.mono
      fun _ hy ↦ hUball (mk_mem_prod (mem_singleton x) hy)
  have hfM_cd : ContDiffOn ℝ k (fun y ↦ f (M (x, y))) B :=
    hf.comp hM_cd (mapsTo_mean_ball hI hM hU_sub hx_not hUball)
  have hrhs_cd : ContDiffOn ℝ k
      (fun y ↦ p 0 x * ((f (M (x, y)) - f x) / (f y - f (M (x, y))))) B :=
    contDiffOn_const.mul ((hfM_cd.sub contDiffOn_const).div
      ((hf.mono hball_sub).sub hfM_cd) fun _ hy ↦
        sub_apply_strictMeanOn_ne_zero hI hfm hM hU_sub
          (hUball (mk_mem_prod (mem_singleton x) hy)) (fun h ↦ hx_not (h ▸ hy)))
  have hp1_cd : ContDiffOn ℝ k (p 1) B := hrhs_cd.congr fun _ hy ↦
    snd_eq_of_eqOn_strictMeanOn hp hI hf.continuousOn hfm hU_sub heq hM
      (hUball (mk_mem_prod (mem_singleton x) hy)) (fun h ↦ hx_not (h ▸ hy))
  exact (hp1_cd.contDiffAt (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hε))).contDiffWithinAt

private lemma pos_weights_swap {p : Fin 2 → ℝ → ℝ} {I : Set ℝ}
    (hp : ∀ k, ∀ x ∈ I, 0 < p k x) :
    ∀ k, ∀ x ∈ I, 0 < (![p 1, p 0]) k x := by
  intro k x hx
  fin_cases k <;> exact hp _ x hx

private lemma swap_eqOn_bajraktarevicMean2 {I : Set ℝ} {f : ℝ → ℝ}
    {p : Fin 2 → ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (heq : EqOn (bajraktarevicMean2 I f p) M U) :
    EqOn (bajraktarevicMean2 I f ![p 1, p 0]) (M ∘ Prod.swap) (Prod.swap ⁻¹' U) := by
  rintro ⟨x, y⟩ hxy
  dsimp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [bajraktarevicMean2_swap]
  exact heq hxy

private lemma swap_preimage_diag_subset {I : Set ℝ} {U : Set (ℝ × ℝ)} (hdiag : diag I ⊆ U) :
    diag I ⊆ Prod.swap ⁻¹' U := by
  rintro ⟨x, y⟩ hz
  rw [mem_diag_iff] at hz
  dsimp only at hz
  rw [hz.2]
  exact hdiag (diagMap_mem_diag hz.1)

private lemma swap_preimage_subset_prod {I : Set ℝ} {U : Set (ℝ × ℝ)} (hU_sub : U ⊆ I ×ˢ I) :
    Prod.swap ⁻¹' U ⊆ I ×ˢ I := by
  rintro ⟨x, y⟩ hxy
  exact ⟨(hU_sub hxy).2, (hU_sub hxy).1⟩

private lemma swap_strictMean_on {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y) :
    ∀ x y : ℝ, (x, y) ∈ Prod.swap ⁻¹' U → x ≠ y →
      min x y < (M ∘ Prod.swap) (x, y) ∧ (M ∘ Prod.swap) (x, y) < max x y := by
  intro x y hxy hne
  simpa only [Function.comp_apply, Prod.swap_prod_mk, min_comm, max_comm] using
    hM y x hxy hne.symm

/-- Local-on-`U` Lemma 1(i): if `bajraktarevicMean2 I f p` agrees on an open
neighborhood `U ⊆ I ×ˢ I` of the diagonal with a separately continuous function `M` satisfying
strict-mean betweenness on `U`, then both weight functions `p 0` and `p 1` are continuous on `I`. -/
theorem continuousOn_weights_of_eqOn_strictMeanOn
    {I : Set ℝ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I) (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hfc : ContinuousOn f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I)
    (hdiag : diag I ⊆ U) (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    (hMc : IsSeparatelyContinuousOn M U) :
    ContinuousOn (p 0) I ∧ ContinuousOn (p 1) I :=
  ⟨snd_continuousOn_of_eqOn_strictMeanOn (pos_weights_swap hp) hI hfc hfm
      (hU_open.preimage continuous_swap) (swap_preimage_subset_prod hU_sub)
      (swap_preimage_diag_subset hdiag) (swap_eqOn_bajraktarevicMean2 heq)
      (swap_strictMean_on hM) hMc.swap,
    snd_continuousOn_of_eqOn_strictMeanOn hp hI hfc hfm hU_open hU_sub hdiag heq hM hMc⟩

/-- Local-on-`U` Lemma 1(ii) (, differentiability order `k`): if
`bajraktarevicMean2 I f p` agrees on an open neighborhood `U ⊆ I ×ˢ I` of the diagonal with a
separately `k`-times differentiable function `M` satisfying strict-mean betweenness on `U` and `f`
is `k`-times differentiable on `I`, then `p 0` and `p 1` are `k`-times differentiable on `I`. -/
theorem diffOrderOn_weights_of_eqOn_strictMeanOn
    {k : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I) (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hf : DiffOrderOn k f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I)
    (hdiag : diag I ⊆ U) (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    (hMd : IsSeparatelyDiffOrderOn k M U) :
    DiffOrderOn k (p 0) I ∧ DiffOrderOn k (p 1) I :=
  ⟨snd_diffOrderOn_of_eqOn_strictMeanOn (pos_weights_swap hp) hI hf hfm
      (hU_open.preimage continuous_swap) (swap_preimage_subset_prod hU_sub)
      (swap_preimage_diag_subset hdiag) (swap_eqOn_bajraktarevicMean2 heq)
      (swap_strictMean_on hM) hMd.swap,
    snd_diffOrderOn_of_eqOn_strictMeanOn hp hI hf hfm hU_open hU_sub hdiag heq hM hMd⟩

/-- Local-on-`U` Lemma 1(ii) (, continuous differentiability `C^k`): if
`bajraktarevicMean2 I f p` agrees on an open neighborhood `U ⊆ I ×ˢ I` of the diagonal with a
separately `C^k` function `M` satisfying strict-mean betweenness on `U` and `f` is `C^k` on `I`,
then `p 0` and `p 1` are `C^k` on `I`. -/
theorem contDiffOn_weights_of_eqOn_strictMeanOn
    {k : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ} {M : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I) (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hf : ContDiffOn ℝ k f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I)
    (hdiag : diag I ⊆ U) (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hM : ∀ x y : ℝ, (x, y) ∈ U → x ≠ y → min x y < M (x, y) ∧ M (x, y) < max x y)
    (hMc : IsSeparatelyContDiffOn k M U) :
    ContDiffOn ℝ k (p 0) I ∧ ContDiffOn ℝ k (p 1) I :=
  ⟨snd_contDiffOn_of_eqOn_strictMeanOn (pos_weights_swap hp) hI hf hfm
      (hU_open.preimage continuous_swap) (swap_preimage_subset_prod hU_sub)
      (swap_preimage_diag_subset hdiag) (swap_eqOn_bajraktarevicMean2 heq)
      (swap_strictMean_on hM) hMc.swap,
    snd_contDiffOn_of_eqOn_strictMeanOn hp hI hf hfm hU_open hU_sub hdiag heq hM hMc⟩

/-- Lemma 1(i): if `M` is a strict mean on `I` agreeing with
`bajraktarevicMean2 I f p` on an open neighborhood `U ⊆ I ×ˢ I` of `diag I` and `M` is separately
continuous on `U`, then `p 0` and `p 1` are continuous on `I`. -/
theorem lemma1_part_i {I : Set ℝ} {M : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    {p : Fin 2 → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I)
    (hM : Real.IsStrictMeanOn I 2 (fun v ↦ M (v 0, v 1)))
    (hfc : ContinuousOn f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I) (hdiag : diag I ⊆ U)
    (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hMc : IsSeparatelyContinuousOn M U) :
    ContinuousOn (p 0) I ∧ ContinuousOn (p 1) I :=
  continuousOn_weights_of_eqOn_strictMeanOn hI hp hfc hfm hU_open hU_sub hdiag heq
    (fun x y hxy hne ↦ strictBetween_of_isStrictMeanOn hM x (hU_sub hxy).1 y (hU_sub hxy).2 hne)
    hMc

/-- Lemma 1(ii) (, $k$-times differentiability): if `M` is a strict mean on `I`
agreeing with `bajraktarevicMean2 I f p` on an open neighborhood `U ⊆ I ×ˢ I` of `diag I`, `M` is
separately `k`-times differentiable on `U`, and `f` is `k`-times differentiable on `I`, then `p 0`
and `p 1` are `k`-times differentiable on `I`. -/
theorem lemma1_part_ii_diffOrderOn {k : ℕ} {I : Set ℝ} {M : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    {p : Fin 2 → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I)
    (hM : Real.IsStrictMeanOn I 2 (fun v ↦ M (v 0, v 1)))
    (hf : DiffOrderOn k f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I) (hdiag : diag I ⊆ U)
    (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hMd : IsSeparatelyDiffOrderOn k M U) :
    DiffOrderOn k (p 0) I ∧ DiffOrderOn k (p 1) I :=
  diffOrderOn_weights_of_eqOn_strictMeanOn hI hp hf hfm hU_open hU_sub hdiag heq
    (fun x y hxy hne ↦ strictBetween_of_isStrictMeanOn hM x (hU_sub hxy).1 y (hU_sub hxy).2 hne)
    hMd

/-- Lemma 1(ii) (, $k$-times continuous differentiability): if `M` is a strict mean
on `I` agreeing with `bajraktarevicMean2 I f p` on an open neighborhood `U ⊆ I ×ˢ I` of `diag I`,
`M` is separately `C^k` on `U`, and `f` is `C^k` on `I`, then `p 0` and `p 1` are `C^k` on `I`. -/
theorem lemma1_part_ii_contDiffOn {k : ℕ} {I : Set ℝ} {M : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    {p : Fin 2 → ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hI : Real.IsOpenInterval I)
    (hM : Real.IsStrictMeanOn I 2 (fun v ↦ M (v 0, v 1)))
    (hf : ContDiffOn ℝ k f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hU_open : IsOpen U) (hU_sub : U ⊆ I ×ˢ I) (hdiag : diag I ⊆ U)
    (heq : EqOn (bajraktarevicMean2 I f p) M U)
    (hMc : IsSeparatelyContDiffOn k M U) :
    ContDiffOn ℝ k (p 0) I ∧ ContDiffOn ℝ k (p 1) I :=
  contDiffOn_weights_of_eqOn_strictMeanOn hI hp hf hfm hU_open hU_sub hdiag heq
    (fun x y hxy hne ↦ strictBetween_of_isStrictMeanOn hM x (hU_sub hxy).1 y (hU_sub hxy).2 hne)
    hMc

/-! ### 4. Joint and Separate Forward Regularity of `bajraktarevicMean2` -/

/-- Joint continuity of `bajraktarevicMean2 I f p` on `I ×ˢ I` when `f`, `p 0`, and `p 1` are
continuous on `I`, `f` is strictly monotone on `I`, and `p` is positive on `I`. -/
theorem continuousOn_bajraktarevicMean2
    {I : Set ℝ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hfc : ContinuousOn f I)
    (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hp : ∀ k, ∀ x ∈ I, 0 < p k x)
    (hp0 : ContinuousOn (p 0) I) (hp1 : ContinuousOn (p 1) I) :
    ContinuousOn (bajraktarevicMean2 I f p) (I ×ˢ I) := by
  have hinv : ContinuousOn (Real.intervalInv I f) (f '' I) :=
    Real.continuousOn_intervalInv hI hfc hfm
  have hp0' : ContinuousOn (fun z : ℝ × ℝ ↦ p 0 z.1) (I ×ˢ I) :=
    hp0.comp continuousOn_fst fun _ hz ↦ hz.1
  have hp1' : ContinuousOn (fun z : ℝ × ℝ ↦ p 1 z.2) (I ×ˢ I) :=
    hp1.comp continuousOn_snd fun _ hz ↦ hz.2
  have hf0' : ContinuousOn (fun z : ℝ × ℝ ↦ f z.1) (I ×ˢ I) :=
    hfc.comp continuousOn_fst fun _ hz ↦ hz.1
  have hf1' : ContinuousOn (fun z : ℝ × ℝ ↦ f z.2) (I ×ˢ I) :=
    hfc.comp continuousOn_snd fun _ hz ↦ hz.2
  have havg : ContinuousOn
      (fun z : ℝ × ℝ ↦ (p 0 z.1 * f z.1 + p 1 z.2 * f z.2) / (p 0 z.1 + p 1 z.2)) (I ×ˢ I) :=
    ((hp0'.mul hf0').add (hp1'.mul hf1')).div (hp0'.add hp1') fun z hz ↦
      (add_pos (hp 0 z.1 hz.1) (hp 1 z.2 hz.2)).ne'
  exact (hinv.comp havg fun z hz ↦ weightedAvg_mem_image_two hI hfc hp hz.1 hz.2).congr
    fun z _ ↦ bajraktarevicMean2_apply I f p z.1 z.2

/-- Joint `C^k` regularity (`1 ≤ k`) of `bajraktarevicMean2 I f p` on `I ×ˢ I` when `f`, `p 0`, and
`p 1` are `C^k` on `I`, `deriv f` does not vanish on `I`, and `p` is positive on `I`. -/
theorem contDiffOn_bajraktarevicMean2
    {k : WithTop ℕ∞} {I : Set ℝ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hk : 1 ≤ k) (hf : ContDiffOn ℝ k f I)
    (hderiv : ∀ x ∈ I, deriv f x ≠ 0)
    (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hp0 : ContDiffOn ℝ k (p 0) I) (hp1 : ContDiffOn ℝ k (p 1) I) :
    ContDiffOn ℝ k (bajraktarevicMean2 I f p) (I ×ˢ I) := by
  have hinv : ContDiffOn ℝ k (Real.intervalInv I f) (f '' I) :=
    Real.contDiffOn_intervalInv hI hk hf hderiv
  have hp0' : ContDiffOn ℝ k (fun z : ℝ × ℝ ↦ p 0 z.1) (I ×ˢ I) :=
    hp0.comp contDiffOn_fst fun _ hz ↦ hz.1
  have hp1' : ContDiffOn ℝ k (fun z : ℝ × ℝ ↦ p 1 z.2) (I ×ˢ I) :=
    hp1.comp contDiffOn_snd fun _ hz ↦ hz.2
  have hf0' : ContDiffOn ℝ k (fun z : ℝ × ℝ ↦ f z.1) (I ×ˢ I) :=
    hf.comp contDiffOn_fst fun _ hz ↦ hz.1
  have hf1' : ContDiffOn ℝ k (fun z : ℝ × ℝ ↦ f z.2) (I ×ˢ I) :=
    hf.comp contDiffOn_snd fun _ hz ↦ hz.2
  have havg : ContDiffOn ℝ k
      (fun z : ℝ × ℝ ↦ (p 0 z.1 * f z.1 + p 1 z.2 * f z.2) / (p 0 z.1 + p 1 z.2)) (I ×ˢ I) :=
    ((hp0'.mul hf0').add (hp1'.mul hf1')).div (hp0'.add hp1') fun z hz ↦
      (add_pos (hp 0 z.1 hz.1) (hp 1 z.2 hz.2)).ne'
  exact (hinv.comp havg fun z hz ↦ weightedAvg_mem_image_two hI hf.continuousOn hp hz.1 hz.2).congr
    fun z _ ↦ bajraktarevicMean2_apply I f p z.1 z.2

/-- Separate `C^k` regularity of `bajraktarevicMean2 I f p` on `I ×ˢ I` for every `k : ℕ`. -/
theorem isSeparatelyContDiffOn_bajraktarevicMean2
    {k : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hf : ContDiffOn ℝ k f I)
    (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hderiv : 1 ≤ k → ∀ x ∈ I, deriv f x ≠ 0)
    (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hp0 : ContDiffOn ℝ k (p 0) I) (hp1 : ContDiffOn ℝ k (p 1) I) :
    IsSeparatelyContDiffOn k (bajraktarevicMean2 I f p) (I ×ˢ I) := by
  rcases k with _ | m
  · have hsep := isSeparatelyContinuousOn_of_continuousOn
      (continuousOn_bajraktarevicMean2 hI hf.continuousOn hfm hp
        hp0.continuousOn hp1.continuousOn)
    rw [isSeparatelyContinuousOn_iff] at hsep
    exact (isSeparatelyContDiffOn_iff 0 _ _).mpr
      ⟨fun y ↦ contDiffOn_zero.mpr (hsep.1 y), fun x ↦ contDiffOn_zero.mpr (hsep.2 x)⟩
  · exact isSeparatelyContDiffOn_of_contDiffOn
      (contDiffOn_bajraktarevicMean2 hI (by norm_num) hf (hderiv (Nat.succ_pos m)) hp hp0 hp1)

private lemma diffOrderOn_bajraktarevicMean2_fst_slice
    {k : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hk : 1 ≤ k) (hf : DiffOrderOn k f I)
    (hderiv : ∀ x ∈ I, deriv f x ≠ 0)
    (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hp0 : DiffOrderOn k (p 0) I) (y : ℝ) :
    DiffOrderOn k (fun x ↦ bajraktarevicMean2 I f p (x, y)) {x : ℝ | (x, y) ∈ I ×ˢ I} := by
  by_cases hy : y ∈ I
  · have hslice : {x : ℝ | (x, y) ∈ I ×ˢ I} = I := by
      ext x
      simp [hy]
    rw [hslice]
    have hfm : StrictMonoOn f I ∨ StrictAntiOn f I :=
      hI.strictMonoOn_or_strictAntiOn (hf.differentiableOn hk) hderiv
    have hinv : DiffOrderOn k (Real.intervalInv I f) (f '' I) :=
      hf.intervalInv hI hk hderiv
    have himg : Real.IsOpenInterval (f '' I) := hI.image hf.continuousOn hfm
    have hnum : DiffOrderOn k (fun x ↦ p 0 x * f x + p 1 y * f y) I :=
      (hp0.mul hI hf).add hI (DiffOrderOn.const k (p 1 y * f y) I)
    have hden : DiffOrderOn k (fun x ↦ p 0 x + p 1 y) I :=
      hp0.add hI (DiffOrderOn.const k (p 1 y) I)
    have havg : DiffOrderOn k (fun x ↦ (p 0 x * f x + p 1 y * f y) / (p 0 x + p 1 y)) I :=
      hnum.div hI hden fun x hx ↦ (add_pos (hp 0 x hx) (hp 1 y hy)).ne'
    have hmaps : MapsTo (fun x ↦ (p 0 x * f x + p 1 y * f y) / (p 0 x + p 1 y)) I (f '' I) :=
      fun x hx ↦ weightedAvg_mem_image_two hI hf.continuousOn hp hx hy
    exact (hinv.comp himg havg hI hmaps).congrOn hI fun x _ ↦
      (bajraktarevicMean2_apply I f p x y).symm
  · have hslice : {x : ℝ | (x, y) ∈ I ×ˢ I} = ∅ := by
      ext x
      simp [hy]
    rw [hslice]
    exact diffOrderOn_empty k _

/-- Separate `k`-times differentiability (`1 ≤ k`) of `bajraktarevicMean2 I f p` on `I ×ˢ I`. -/
theorem isSeparatelyDiffOrderOn_bajraktarevicMean2
    {k : ℕ} {I : Set ℝ} {f : ℝ → ℝ} {p : Fin 2 → ℝ → ℝ}
    (hI : Real.IsOpenInterval I) (hk : 1 ≤ k) (hf : DiffOrderOn k f I)
    (hderiv : ∀ x ∈ I, deriv f x ≠ 0)
    (hp : ∀ j, ∀ x ∈ I, 0 < p j x)
    (hp0 : DiffOrderOn k (p 0) I) (hp1 : DiffOrderOn k (p 1) I) :
    IsSeparatelyDiffOrderOn k (bajraktarevicMean2 I f p) (I ×ˢ I) := by
  refine (isSeparatelyDiffOrderOn_iff k _ _).mpr
    ⟨fun y ↦ diffOrderOn_bajraktarevicMean2_fst_slice hI hk hf hderiv hp hp0 y, fun x ↦ ?_⟩
  by_cases hx : x ∈ I
  · have hslice₁ : {y : ℝ | (x, y) ∈ I ×ˢ I} = I := by
      ext y
      simp [hx]
    have hslice₂ : {y : ℝ | (y, x) ∈ I ×ˢ I} = I := by
      ext y
      simp [hx]
    have hswap := diffOrderOn_bajraktarevicMean2_fst_slice hI hk hf hderiv
      (pos_weights_swap hp) hp1 x
    rw [hslice₂] at hswap
    rw [hslice₁]
    exact hswap.congrOn hI fun y _ ↦ bajraktarevicMean2_swap I f p x y
  · have hslice : {y : ℝ | (x, y) ∈ I ×ˢ I} = ∅ := by
      ext y
      simp [hx]
    rw [hslice]
    exact diffOrderOn_empty k _

end

end Papers.arxiv_2303_10997
