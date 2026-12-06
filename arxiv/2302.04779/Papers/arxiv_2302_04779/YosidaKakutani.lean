module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Constantin P. Niculescu,
   "Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
   theorems", arXiv:2302.04779 (v1), https://arxiv.org/abs/2302.04779, DOI:
   https://doi.org/10.1007/s40574-023-00397-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2302_04779.WeaklyNonlinear

/-!
# Yosida–Kakutani Cesàro–Supremum Operators and $L^p(\mu)$ Counterexample

Formalization of the Yosida–Kakutani operator example from Section 1 of Gal and Niculescu,
*Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's theorems*
(`arXiv:2302.04779v1`, `main.tex` lines 146–168): finite Cesàro averages and truncations $YK_n$,
untruncated supremum operator $YK$ on conditionally complete vector lattices (including its
identification with $\sup_{n \in \mathbb{N}} YK_{n+1}(f)$, automatic boundedness for
$f \le C \cdot 1$, and a genuinely nonlinear finite-dimensional witness), and the geometric-measure
$L^p(\mu)$ counterexample both on sequences and inside Mathlib's canonical $L^p(\mu)$ space.
-/

public section

namespace Papers.arxiv_2302_04779

open MeasureTheory
open scoped ENNReal

/-! ### 1. Finite Cesàro averages and truncations $YK_n$ -/

section CesaroAndTrunc

/-- The $m$-step Cesàro average $\frac{1}{m} \sum_{k=0}^{m-1} U^k(f)$ (`0` at `m = 0`). -/
noncomputable def yosidaKakutaniCesaro {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (U : E → E) (m : ℕ) (f : E) : E :=
  (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, (U^[k]) f

/-- Definitional equality for `yosidaKakutaniCesaro`. -/
theorem yosidaKakutaniCesaro_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (U : E → E) (m : ℕ)
    (f : E) : yosidaKakutaniCesaro U m f = (m : ℝ)⁻¹ • ∑ k ∈ Finset.range m, (U^[k]) f := by
  unfold yosidaKakutaniCesaro; rfl

/-- At `m = 0`, `yosidaKakutaniCesaro U 0 f = 0`. -/
@[simp, grind =]
theorem yosidaKakutaniCesaro_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] (U : E → E) (f : E) :
    yosidaKakutaniCesaro U 0 f = 0 := by simp [yosidaKakutaniCesaro_def]

/-- At `m = 1`, `yosidaKakutaniCesaro U 1 f = f`. -/
@[simp, grind =]
theorem yosidaKakutaniCesaro_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (U : E → E) (f : E) :
    yosidaKakutaniCesaro U 1 f = f := by simp [yosidaKakutaniCesaro_def]

/-- At `m = 2`, `yosidaKakutaniCesaro U 2 f = (2 : ℝ)⁻¹ • (f + U f)`. -/
theorem yosidaKakutaniCesaro_two {E : Type*} [AddCommMonoid E] [Module ℝ E] (U : E → E) (f : E) :
    yosidaKakutaniCesaro U 2 f = (2 : ℝ)⁻¹ • (f + U f) := by
  rw [yosidaKakutaniCesaro_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- The $n$-th Yosida–Kakutani truncation $YK_n(f)$ (`f` at `0`). -/
noncomputable def yosidaKakutaniTrunc {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [Module ℝ E]
    (U : E → E) (n : ℕ) (f : E) : E :=
  if hn : 1 ≤ n then
    (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) fun m ↦ yosidaKakutaniCesaro U m f
  else f

/-- Definitional equality for `yosidaKakutaniTrunc`. -/
theorem yosidaKakutaniTrunc_def {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [Module ℝ E]
    (U : E → E) (n : ℕ) (f : E) : yosidaKakutaniTrunc U n f = if hn : 1 ≤ n then
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) fun m ↦ yosidaKakutaniCesaro U m f
    else f := by unfold yosidaKakutaniTrunc; rfl

/-- Explicit finite-supremum formula for `yosidaKakutaniTrunc U n f` when `1 ≤ n`. -/
theorem yosidaKakutaniTrunc_of_one_le {E : Type*} [AddCommMonoid E] [SemilatticeSup E]
    [Module ℝ E] (U : E → E) {n : ℕ} (hn : 1 ≤ n) (f : E) : yosidaKakutaniTrunc U n f =
      (Finset.Icc 1 n).sup' (Finset.nonempty_Icc.mpr hn) fun m ↦ yosidaKakutaniCesaro U m f := by
  rw [yosidaKakutaniTrunc_def]; split_ifs; rfl

/-- At `n = 0`, `yosidaKakutaniTrunc U 0 f = f`. -/
@[simp, grind =]
theorem yosidaKakutaniTrunc_zero {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [Module ℝ E]
    (U : E → E) (f : E) : yosidaKakutaniTrunc U 0 f = f := by simp [yosidaKakutaniTrunc_def]

/-- At `n = 1`, `yosidaKakutaniTrunc U 1 f = f`. -/
@[simp, grind =]
theorem yosidaKakutaniTrunc_one {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [Module ℝ E]
    (U : E → E) (f : E) : yosidaKakutaniTrunc U 1 f = f := by
  simp [yosidaKakutaniTrunc_of_one_le U le_rfl f]

private lemma cesaro_le_trunc {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [Module ℝ E]
    (U : E → E) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (f : E) :
    yosidaKakutaniCesaro U m f ≤ yosidaKakutaniTrunc U n f := by
  rw [yosidaKakutaniTrunc_of_one_le U (hm.trans hmn) f]
  exact Finset.le_sup' (fun k ↦ yosidaKakutaniCesaro U k f) (Finset.mem_Icc.mpr ⟨hm, hmn⟩)

/-- At `n = 2`, `yosidaKakutaniTrunc U 2 f = f ⊔ (2 : ℝ)⁻¹ • (f + U f)`. -/
theorem yosidaKakutaniTrunc_two {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [Module ℝ E]
    (U : E → E) (f : E) : yosidaKakutaniTrunc U 2 f = f ⊔ (2 : ℝ)⁻¹ • (f + U f) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [yosidaKakutaniTrunc_of_one_le U (by decide) f]
    exact Finset.sup'_le _ _ fun m hmem ↦ by
      obtain ⟨h1, h2⟩ :=
        Finset.mem_Icc.mp hmem; interval_cases m <;> simp [yosidaKakutaniCesaro_two]
  · simpa only [yosidaKakutaniCesaro_one] using cesaro_le_trunc U le_rfl (by decide : 1 ≤ 2) f
  · simpa only [yosidaKakutaniCesaro_two] using cesaro_le_trunc U (by decide : 1 ≤ 2) le_rfl f

end CesaroAndTrunc

section Preservation

/-- Monotonicity is preserved under operator iteration `U^[k]`. -/
theorem monotone_iterate {E : Type*} [Preorder E] {U : E → E} (hm : Monotone U) (k : ℕ) :
    Monotone (U^[k]) := hm.iterate k

/-- Sublinearity is preserved under iteration `U^[k]` when `U` is sublinear and monotone. -/
theorem isSublinearMap_iterate {E : Type*} [AddCommMonoid E] [Preorder E] [Module ℝ E]
    {U : E → E} (hU : Subadditive.IsSublinearMap U) (hm : Monotone U) (k : ℕ) :
    Subadditive.IsSublinearMap (U^[k]) :=
  Nat.rec Subadditive.IsSublinearMap.id
    (fun m ih ↦ (Function.iterate_succ U m).symm ▸ ih.comp_of_monotone (monotone_iterate hm m) hU) k

/-- Unitality is preserved under operator iteration `U^[k]`. -/
theorem isUnital_iterate {E : Type*} [One E] {U : E → E} (hu : IsUnital U) (k : ℕ) :
    IsUnital (U^[k]) :=
  Nat.rec IsUnital.id (fun m ih ↦ (Function.iterate_succ U m).symm ▸ ih.comp hu) k

/-- Translatability `(TR)` is preserved under iteration `U^[k]` when `U` is unital. -/
theorem isTranslatable_iterate {E : Type*} [Add E] [One E] [SMul ℝ E] {U : E → E}
    (hT : IsTranslatable U) (hu : IsUnital U) (k : ℕ) : IsTranslatable (U^[k]) :=
  Nat.rec IsTranslatable.id (fun m ih ↦ (Function.iterate_succ U m).symm ▸ ih.comp hT hu) k

/-- Strong translatability `(TR*)` is preserved under iteration `U^[k]` when `U` is unital. -/
theorem isStronglyTranslatable_iterate {E : Type*} [Add E] [One E] [SMul ℝ E] {U : E → E}
    (hT : IsStronglyTranslatable U) (hu : IsUnital U) (k : ℕ) : IsStronglyTranslatable (U^[k]) :=
  Nat.rec IsStronglyTranslatable.id (fun m ih ↦ (Function.iterate_succ U m).symm ▸ ih.comp hT hu) k

/-- Weak nonlinearity is preserved under iteration `U^[k]` when `U` is monotone and unital. -/
theorem isWeaklyNonlinear_iterate {E : Type*} [AddCommMonoid E] [One E] [Preorder E] [Module ℝ E]
    {U : E → E} (hU : IsWeaklyNonlinear U) (hm : Monotone U) (hu : IsUnital U) (k : ℕ) :
    IsWeaklyNonlinear (U^[k]) :=
  isWeaklyNonlinear_iff.mpr
    ⟨isSublinearMap_iterate hU.isSublinearMap hm k, isTranslatable_iterate hU.isTranslatable hu k⟩

/-- Monotonicity is preserved by `yosidaKakutaniCesaro U m`. -/
theorem monotone_yosidaKakutaniCesaro {E : Type*} [AddCommMonoid E] [Preorder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {U : E → E} (hm : Monotone U) (m : ℕ) :
    Monotone (yosidaKakutaniCesaro U m) := fun _ _ hfg ↦ by
  simp only [yosidaKakutaniCesaro_def]
  exact smul_le_smul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ monotone_iterate hm k hfg) (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- Sublinearity is preserved by `yosidaKakutaniCesaro U m` when `U` is sublinear and monotone. -/
theorem isSublinearMap_yosidaKakutaniCesaro {E : Type*} [AddCommMonoid E] [Preorder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {U : E → E}
    (hU : Subadditive.IsSublinearMap U) (hm : Monotone U) (m : ℕ) :
    Subadditive.IsSublinearMap (yosidaKakutaniCesaro U m) := by
  refine ⟨fun f g ↦ ?_, fun α hα f ↦ ?_⟩
  · simp only [yosidaKakutaniCesaro_def, ← smul_add]
    refine smul_le_smul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ (isSublinearMap_iterate hU hm k).subadditive f g
  · rw [yosidaKakutaniCesaro_def, yosidaKakutaniCesaro_def, Finset.sum_congr rfl fun k _ ↦
      (isSublinearMap_iterate hU hm k).map_smul_of_nonneg hα f, ← Finset.smul_sum, smul_comm]

/-- Unitality is preserved by `yosidaKakutaniCesaro U m` for `1 ≤ m`. -/
theorem isUnital_yosidaKakutaniCesaro {E : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    {U : E → E} (hu : IsUnital U) {m : ℕ} (hm : 1 ≤ m) : IsUnital (yosidaKakutaniCesaro U m) := by
  rw [isUnital_iff, yosidaKakutaniCesaro_def, Finset.sum_congr rfl fun k _ ↦
    (isUnital_iterate hu k).map_one, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ m (1 : E), smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

private lemma cesaro_add_smul {E : Type*} [AddCommMonoid E] [One E] [Module ℝ E] {U : E → E}
    (m : ℕ) (f : E) (α : ℝ) (h : ∀ k : ℕ, (U^[k]) (f + α • (1 : E)) = (U^[k]) f + α • (U^[k]) 1) :
    yosidaKakutaniCesaro U m (f + α • (1 : E)) =
      yosidaKakutaniCesaro U m f + α • yosidaKakutaniCesaro U m 1 := by
  rw [yosidaKakutaniCesaro_def, yosidaKakutaniCesaro_def, yosidaKakutaniCesaro_def,
    Finset.sum_congr rfl fun k _ ↦ h k, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add,
    smul_comm (m : ℝ)⁻¹ α]

/-- Translatability `(TR)` is preserved by `yosidaKakutaniCesaro U m` when `U` is unital. -/
theorem isTranslatable_yosidaKakutaniCesaro {E : Type*} [AddCommMonoid E] [One E] [Module ℝ E]
    {U : E → E} (hT : IsTranslatable U) (hu : IsUnital U) (m : ℕ) :
    IsTranslatable (yosidaKakutaniCesaro U m) := fun f α hα ↦
  cesaro_add_smul m f α fun k ↦ isTranslatable_iterate hT hu k f α hα

/-- Strong translatability `(TR*)` is preserved by `yosidaKakutaniCesaro U m` when `U` is unital. -/
theorem isStronglyTranslatable_yosidaKakutaniCesaro {E : Type*} [AddCommMonoid E] [One E]
    [Module ℝ E] {U : E → E} (hT : IsStronglyTranslatable U) (hu : IsUnital U) (m : ℕ) :
    IsStronglyTranslatable (yosidaKakutaniCesaro U m) := fun f α ↦
  cesaro_add_smul m f α fun k ↦ (isStronglyTranslatable_iterate hT hu k).map_add_smul_one f α

/-- Weak nonlinearity is preserved by `yosidaKakutaniCesaro U m` when `U` is monotone and unital. -/
theorem isWeaklyNonlinear_yosidaKakutaniCesaro {E : Type*} [AddCommMonoid E] [One E] [Preorder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {U : E → E} (hU : IsWeaklyNonlinear U)
    (hm : Monotone U) (hu : IsUnital U) (m : ℕ) : IsWeaklyNonlinear (yosidaKakutaniCesaro U m) :=
  isWeaklyNonlinear_iff.mpr ⟨isSublinearMap_yosidaKakutaniCesaro hU.isSublinearMap hm m,
    isTranslatable_yosidaKakutaniCesaro hU.isTranslatable hu m⟩

private lemma posHom_of_smul_le {E : Type*} [AddCommMonoid E] [PartialOrder E] [Module ℝ E]
    [PosSMulMono ℝ E] {T : E → E} (h0 : T 0 = 0)
    (hle : ∀ c : ℝ, 0 ≤ c → ∀ x : E, T (c • x) ≤ c • T x) :
    Subadditive.IsPosHomogeneousMap T := fun α hα f ↦ by
  rcases eq_or_lt_of_le hα with rfl | hαpos
  · rw [zero_smul, zero_smul, h0]
  · refine le_antisymm (hle α hα f) ?_
    have hinv := hle α⁻¹ (inv_nonneg.mpr hα) (α • f)
    rw [smul_smul, inv_mul_cancel₀ hαpos.ne', one_smul] at hinv
    exact (smul_le_smul_of_nonneg_left hinv hα).trans_eq
      (by rw [smul_smul, mul_inv_cancel₀ hαpos.ne', one_smul])

private lemma strongTrans_of_shift_le {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [One E] [Module ℝ E] {T : E → E} (h1 : T 1 = 1)
    (hle : ∀ (g : E) (β : ℝ), T (g + β • (1 : E)) ≤ T g + β • (1 : E)) :
    IsStronglyTranslatable T := fun f α ↦ by
  rw [h1]; refine le_antisymm (hle f α) ?_
  simpa only [add_assoc, ← add_smul, add_neg_cancel, neg_add_cancel, zero_smul, add_zero] using
    add_le_add_left (hle (f + α • (1 : E)) (-α)) (α • (1 : E))

private lemma trunc_le_of {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [Module ℝ E]
    (U : E → E) {n : ℕ} (hn : 1 ≤ n) (f b : E)
    (h : ∀ m ∈ Finset.Icc 1 n, yosidaKakutaniCesaro U m f ≤ b) : yosidaKakutaniTrunc U n f ≤ b := by
  rw [yosidaKakutaniTrunc_of_one_le U hn f]; exact Finset.sup'_le _ _ h

private lemma mem_trunc_le {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [Module ℝ E]
    (U : E → E) {m n : ℕ} (hmem : m ∈ Finset.Icc 1 n) (f : E) :
    yosidaKakutaniCesaro U m f ≤ yosidaKakutaniTrunc U n f :=
  cesaro_le_trunc U (Finset.mem_Icc.mp hmem).1 (Finset.mem_Icc.mp hmem).2 f

/-- Monotonicity is preserved by `yosidaKakutaniTrunc U n` for `1 ≤ n`. -/
theorem monotone_yosidaKakutaniTrunc {E : Type*} [AddCommMonoid E] [SemilatticeSup E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {U : E → E} (hm : Monotone U)
    {n : ℕ} (hn : 1 ≤ n) : Monotone (yosidaKakutaniTrunc U n) := fun _ g hfg ↦
  trunc_le_of U hn _ _ fun m hmem ↦
    (monotone_yosidaKakutaniCesaro hm m hfg).trans (mem_trunc_le U hmem g)

/-- Sublinearity is preserved by `yosidaKakutaniTrunc U n` (`1 ≤ n`). -/
theorem isSublinearMap_yosidaKakutaniTrunc {E : Type*} [AddCommMonoid E] [SemilatticeSup E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {U : E → E}
    (hU : Subadditive.IsSublinearMap U) (hm : Monotone U) {n : ℕ} (hn : 1 ≤ n) :
    Subadditive.IsSublinearMap (yosidaKakutaniTrunc U n) := by
  refine ⟨fun f g ↦ trunc_le_of U hn (f + g) _ fun m hmem ↦ ?_,
    posHom_of_smul_le ?_ fun c hc x ↦ trunc_le_of U hn (c • x) _ fun m hmem ↦ ?_⟩
  · exact ((isSublinearMap_yosidaKakutaniCesaro hU hm m).subadditive f g).trans
      (add_le_add (mem_trunc_le U hmem f) (mem_trunc_le U hmem g))
  · rw [yosidaKakutaniTrunc_of_one_le U hn 0, Finset.sup'_congr (Finset.nonempty_Icc.mpr hn) rfl
      fun m _ ↦ (isSublinearMap_yosidaKakutaniCesaro hU hm m).map_zero, Finset.sup'_const]
  · rw [(isSublinearMap_yosidaKakutaniCesaro hU hm m).map_smul_of_nonneg hc x]
    exact smul_le_smul_of_nonneg_left (mem_trunc_le U hmem x) hc

/-- Unitality is preserved by `yosidaKakutaniTrunc U n` for `1 ≤ n`. -/
theorem isUnital_yosidaKakutaniTrunc {E : Type*} [AddCommMonoid E] [SemilatticeSup E] [One E]
    [Module ℝ E] {U : E → E} (hu : IsUnital U) {n : ℕ} (hn : 1 ≤ n) :
    IsUnital (yosidaKakutaniTrunc U n) := by
  rw [isUnital_iff, yosidaKakutaniTrunc_of_one_le U hn 1,
    Finset.sup'_congr (Finset.nonempty_Icc.mpr hn) rfl
      fun m hmem ↦ (isUnital_yosidaKakutaniCesaro hu (Finset.mem_Icc.mp hmem).1).map_one,
    Finset.sup'_const]

/-- Strong translatability `(TR*)` is preserved by `yosidaKakutaniTrunc U n` (`1 ≤ n`). -/
theorem isStronglyTranslatable_yosidaKakutaniTrunc {E : Type*} [AddCommGroup E] [SemilatticeSup E]
    [IsOrderedAddMonoid E] [One E] [Module ℝ E] {U : E → E} (hT : IsStronglyTranslatable U)
    (hu : IsUnital U) {n : ℕ} (hn : 1 ≤ n) : IsStronglyTranslatable (yosidaKakutaniTrunc U n) :=
  strongTrans_of_shift_le (isUnital_yosidaKakutaniTrunc hu hn).map_one fun g β ↦
    trunc_le_of U hn (g + β • (1 : E)) _ fun m hmem ↦ by
      rw [(isStronglyTranslatable_yosidaKakutaniCesaro hT hu m).map_add_smul_one g β,
        (isUnital_yosidaKakutaniCesaro hu (Finset.mem_Icc.mp hmem).1).map_one]
      exact add_le_add_left (mem_trunc_le U hmem g) _

/-- Translatability `(TR)` is preserved by `yosidaKakutaniTrunc U n` (`1 ≤ n`). -/
theorem isTranslatable_yosidaKakutaniTrunc {E : Type*} [AddCommGroup E] [SemilatticeSup E]
    [IsOrderedAddMonoid E] [One E] [Module ℝ E] {U : E → E} (hT : IsTranslatable U)
    (hu : IsUnital U) {n : ℕ} (hn : 1 ≤ n) : IsTranslatable (yosidaKakutaniTrunc U n) :=
  (isStronglyTranslatable_yosidaKakutaniTrunc
    (isStronglyTranslatable_iff_isTranslatable.mpr hT) hu hn).isTranslatable

/-- Weak nonlinearity is preserved by `yosidaKakutaniTrunc U n` (`1 ≤ n`). -/
theorem isWeaklyNonlinear_yosidaKakutaniTrunc {E : Type*} [AddCommGroup E] [SemilatticeSup E]
    [IsOrderedAddMonoid E] [One E] [Module ℝ E] [PosSMulMono ℝ E] {U : E → E}
    (hU : IsWeaklyNonlinear U) (hm : Monotone U) (hu : IsUnital U) {n : ℕ} (hn : 1 ≤ n) :
    IsWeaklyNonlinear (yosidaKakutaniTrunc U n) :=
  isWeaklyNonlinear_iff.mpr ⟨isSublinearMap_yosidaKakutaniTrunc hU.isSublinearMap hm hn,
    isTranslatable_yosidaKakutaniTrunc hU.isTranslatable hu hn⟩

end Preservation

/-! ### 2. Untruncated Yosida–Kakutani operator $YK$ -/

section UntruncatedOperator

/-- The untruncated Yosida–Kakutani operator $YK(f) = \sup_{n \in \mathbb{N}} YK_{n+1}(f)$. -/
noncomputable def yosidaKakutaniOp {E : Type*} [AddCommMonoid E] [SupSet E] [Module ℝ E]
    (U : E → E) (f : E) : E :=
  ⨆ n : ℕ, yosidaKakutaniCesaro U (n + 1) f

/-- Definitional equality for `yosidaKakutaniOp`. -/
theorem yosidaKakutaniOp_def {E : Type*} [AddCommMonoid E] [SupSet E] [Module ℝ E] (U : E → E)
    (f : E) : yosidaKakutaniOp U f = ⨆ n : ℕ, yosidaKakutaniCesaro U (n + 1) f := by
  unfold yosidaKakutaniOp; rfl

private lemma op_le_of {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E]
    [Module ℝ E] (U : E → E) (f b : E)
    (h : ∀ n : ℕ, yosidaKakutaniCesaro U (n + 1) f ≤ b) : yosidaKakutaniOp U f ≤ b := by
  rw [yosidaKakutaniOp_def]; exact ciSup_le h

/-- Each truncation $YK_n(f)$ ($n \ge 1$) is bounded above by $YK(f)$ under `BddAbove`. -/
theorem yosidaKakutaniTrunc_le_yosidaKakutaniOp {E : Type*} [AddCommGroup E]
    [ConditionallyCompleteLattice E] [Module ℝ E] {U : E → E} {n : ℕ}
    (hn : 1 ≤ n) (f : E)
    (hBdd : BddAbove (Set.range fun m : ℕ ↦ yosidaKakutaniCesaro U (m + 1) f)) :
    yosidaKakutaniTrunc U n f ≤ yosidaKakutaniOp U f :=
  trunc_le_of U hn f _ fun m hmem ↦ by
    rw [yosidaKakutaniOp_def, ← Nat.sub_add_cancel (Finset.mem_Icc.mp hmem).1]
    exact le_ciSup hBdd (m - 1)

/-- Monotonicity of `yosidaKakutaniOp U`. -/
theorem monotone_yosidaKakutaniOp {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {U : E → E} (hm : Monotone U)
    (hBdd : ∀ f : E, BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro U (n + 1) f)) :
    Monotone (yosidaKakutaniOp U) := fun _ g hfg ↦ by
  simp only [yosidaKakutaniOp_def]
  exact ciSup_mono (hBdd g) fun n ↦ monotone_yosidaKakutaniCesaro hm (n + 1) hfg

/-- Sublinearity of `yosidaKakutaniOp U`. -/
theorem isSublinearMap_yosidaKakutaniOp {E : Type*} [AddCommGroup E]
    [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {U : E → E} (hU : Subadditive.IsSublinearMap U) (hm : Monotone U)
    (hBdd : ∀ f : E, BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro U (n + 1) f)) :
    Subadditive.IsSublinearMap (yosidaKakutaniOp U) := by
  refine ⟨fun f g ↦ op_le_of U (f + g) _ fun n ↦ ?_,
    posHom_of_smul_le ?_ fun c hc x ↦ op_le_of U (c • x) _ fun n ↦ ?_⟩
  · rw [yosidaKakutaniOp_def]
    exact ((isSublinearMap_yosidaKakutaniCesaro hU hm (n + 1)).subadditive f g).trans
      (add_le_add (le_ciSup (hBdd f) n) (le_ciSup (hBdd g) n))
  · simp only [yosidaKakutaniOp_def, (isSublinearMap_yosidaKakutaniCesaro hU hm _).map_zero,
      ciSup_const]
  · rw [yosidaKakutaniOp_def,
      (isSublinearMap_yosidaKakutaniCesaro hU hm (n + 1)).map_smul_of_nonneg hc x]
    exact smul_le_smul_of_nonneg_left (le_ciSup (hBdd x) n) hc

/-- Unitality of `yosidaKakutaniOp U`. -/
theorem isUnital_yosidaKakutaniOp {E : Type*} [AddCommGroup E] [ConditionallyCompleteLattice E]
    [One E] [Module ℝ E] {U : E → E} (hu : IsUnital U) :
    IsUnital (yosidaKakutaniOp U) := by
  simp only [isUnital_iff, yosidaKakutaniOp_def,
    fun n : ℕ ↦ (isUnital_yosidaKakutaniCesaro hu (Nat.succ_pos n)).map_one, ciSup_const]

/-- Strong translatability `(TR*)` of `yosidaKakutaniOp U`. -/
theorem isStronglyTranslatable_yosidaKakutaniOp {E : Type*} [AddCommGroup E]
    [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [One E] [Module ℝ E]
    {U : E → E} (hT : IsStronglyTranslatable U) (hu : IsUnital U)
    (hBdd : ∀ f : E, BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro U (n + 1) f)) :
    IsStronglyTranslatable (yosidaKakutaniOp U) :=
  strongTrans_of_shift_le (isUnital_yosidaKakutaniOp hu).map_one fun g β ↦
    op_le_of U (g + β • (1 : E)) _ fun n ↦ by
      rw [yosidaKakutaniOp_def,
        (isStronglyTranslatable_yosidaKakutaniCesaro hT hu (n + 1)).map_add_smul_one g β,
        (isUnital_yosidaKakutaniCesaro hu (Nat.succ_pos n)).map_one]
      exact add_le_add_left (le_ciSup (hBdd g) n) _

/-- Translatability `(TR)` of `yosidaKakutaniOp U`. -/
theorem isTranslatable_yosidaKakutaniOp {E : Type*} [AddCommGroup E]
    [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [One E] [Module ℝ E]
    {U : E → E} (hT : IsTranslatable U) (hu : IsUnital U)
    (hBdd : ∀ f : E, BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro U (n + 1) f)) :
    IsTranslatable (yosidaKakutaniOp U) :=
  (isStronglyTranslatable_yosidaKakutaniOp
    (isStronglyTranslatable_iff_isTranslatable.mpr hT) hu hBdd).isTranslatable

/-- Weak nonlinearity of `yosidaKakutaniOp U`. -/
theorem isWeaklyNonlinear_yosidaKakutaniOp {E : Type*} [AddCommGroup E]
    [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E] [One E] [Module ℝ E] [PosSMulMono ℝ E]
    {U : E → E} (hU : IsWeaklyNonlinear U) (hm : Monotone U) (hu : IsUnital U)
    (hBdd : ∀ f : E, BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro U (n + 1) f)) :
    IsWeaklyNonlinear (yosidaKakutaniOp U) :=
  isWeaklyNonlinear_iff.mpr ⟨isSublinearMap_yosidaKakutaniOp hU.isSublinearMap hm hBdd,
    isTranslatable_yosidaKakutaniOp hU.isTranslatable hu hBdd⟩

/-- Automatic order-boundedness of Cesàro averages for any `f : E` satisfying `f ≤ C • 1`. -/
theorem bddAbove_yosidaKakutaniCesaro_of_bdd {E : Type*} [AddCommGroup E] [Preorder E]
    [IsOrderedAddMonoid E] [One E] [Module ℝ E] [PosSMulMono ℝ E] {U : E → E}
    (hU : IsWeaklyNonlinear U) (hm : Monotone U) (hu : IsUnital U) (f : E)
    (hf : ∃ C : ℝ, f ≤ C • (1 : E)) :
    BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro U (n + 1) f) := by
  obtain ⟨C, hfC⟩ := hf
  refine ⟨C • (1 : E), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hsum : ∑ k ∈ Finset.range (n + 1), (U^[k]) f ≤ ((n + 1 : ℕ) : ℝ) • (C • (1 : E)) :=
    (Finset.sum_le_sum fun k _ ↦ (monotone_iterate hm k hfC).trans_eq (by
      rw [(isWeaklyNonlinear_iterate hU hm hu k).map_smul_one_real C,
        (isUnital_iterate hu k).map_one])).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul])
  dsimp only; rw [yosidaKakutaniCesaro_def]
  exact (smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))).trans_eq
    (by rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul])

/-- On `Fin d → ℝ`, `yosidaKakutaniOp U` is unconditionally weakly nonlinear. -/
theorem isWeaklyNonlinear_yosidaKakutaniOp_fin {d : ℕ} {U : (Fin d → ℝ) → (Fin d → ℝ)}
    (hU : IsWeaklyNonlinear U) (hm : Monotone U) (hu : IsUnital U) :
    IsWeaklyNonlinear (yosidaKakutaniOp U) :=
  isWeaklyNonlinear_yosidaKakutaniOp hU hm hu fun f ↦
    bddAbove_yosidaKakutaniCesaro_of_bdd hU hm hu f ⟨∑ j : Fin d, |f j|, fun i ↦ by
      simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using (le_abs_self (f i)).trans
        (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i))⟩

/-- Under `BddAbove`, $YK(f) = \sup_{n \in \mathbb{N}} YK_{n+1}(f)$. -/
theorem iSup_yosidaKakutaniTrunc_eq_yosidaKakutaniOp {E : Type*} [AddCommGroup E]
    [ConditionallyCompleteLattice E] [Module ℝ E] {U : E → E} (f : E)
    (hBdd : BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro U (n + 1) f)) :
    (⨆ n : ℕ, yosidaKakutaniTrunc U (n + 1) f) = yosidaKakutaniOp U f := by
  refine le_antisymm
    (ciSup_le fun n ↦ yosidaKakutaniTrunc_le_yosidaKakutaniOp (Nat.succ_pos n) f hBdd) ?_
  obtain ⟨B, hB⟩ := hBdd
  have hBddTrunc : BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniTrunc U (n + 1) f) :=
    ⟨B, by
      rintro _ ⟨n, rfl⟩
      exact trunc_le_of U (Nat.succ_pos n) f B fun m hmem ↦ by
        rw [← Nat.sub_add_cancel (Finset.mem_Icc.mp hmem).1]
        exact hB ⟨m - 1, rfl⟩⟩
  rw [yosidaKakutaniOp_def]
  exact ciSup_mono hBddTrunc fun n ↦ cesaro_le_trunc U (Nat.succ_pos n) le_rfl f

/-- Concrete genuinely nonlinear witness on `Fin 2 → ℝ` for `yosidaKakutaniOp`. -/
theorem exists_nonlinear_yosidaKakutaniOp :
    ∃ U : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      IsWeaklyNonlinear U ∧ Monotone U ∧ IsUnital U ∧ (∃ f g, U (f + g) ≠ U f + U g) ∧
        IsWeaklyNonlinear (yosidaKakutaniOp U) ∧ Monotone (yosidaKakutaniOp U) ∧
          IsUnital (yosidaKakutaniOp U) := by
  let U : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x _ ↦ max (x 0) (x 1)
  have hm : Monotone U := fun _ _ hfg _ ↦ max_le_max (hfg 0) (hfg 1)
  have hu : IsUnital U := by rw [isUnital_iff]; ext i; simp [U]
  have hU : IsWeaklyNonlinear U := by
    rw [isWeaklyNonlinear_iff]
    refine ⟨⟨fun f g _ ↦ ?_, fun α hα f ↦ ?_⟩, fun f α _ ↦ ?_⟩
    · simp only [U, Pi.add_apply]
      exact max_le (add_le_add (le_max_left (f 0) (f 1)) (le_max_left (g 0) (g 1)))
        (add_le_add (le_max_right (f 0) (f 1)) (le_max_right (g 0) (g 1)))
    · ext i
      simp only [U, Pi.smul_apply, smul_eq_mul]
      rcases le_total (f 0) (f 1) with h | h
      · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h hα)]
      · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h hα)]
    · ext i
      simp only [U, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      rcases le_total (f 0) (f 1) with h | h
      · rw [max_eq_right h, max_eq_right (by linarith), max_self, mul_one]
      · rw [max_eq_left h, max_eq_left (by linarith), max_self, mul_one]
  refine ⟨U, hU, hm, hu, ⟨![1, 0], ![0, 1], fun h ↦ ?_⟩,
    isWeaklyNonlinear_yosidaKakutaniOp_fin hU hm hu,
    monotone_yosidaKakutaniOp hm fun f ↦
      bddAbove_yosidaKakutaniCesaro_of_bdd hU hm hu f ⟨max (f 0) (f 1), fun i ↦ by
        fin_cases i <;> simp⟩,
    isUnital_yosidaKakutaniOp hu⟩
  have h0 := congr_fun h 0
  norm_num [U] at h0

end UntruncatedOperator

/-! ### 3. Concrete $L^p(\mu)$ counterexample for `main.tex` lines 154–166 -/

section LpCounterexample

/-- The geometric probability measure $\sum_{k=0}^\infty 2^{-(k+1)} \delta_k$ on `ℕ`. -/
noncomputable def geometricProbMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) • Measure.dirac k

/-- Definitional equality for `geometricProbMeasure`. -/
theorem geometricProbMeasure_def : geometricProbMeasure =
    Measure.sum fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) • Measure.dirac k := by
  unfold geometricProbMeasure; rfl

/-- `geometricProbMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_geometricProbMeasure :
    IsProbabilityMeasure geometricProbMeasure := by
  rw [isProbabilityMeasure_iff, geometricProbMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hsum : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) 1 :=
    (((by simpa only [one_div] using hasSum_geometric_two :
      HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) 2).mul_left (2 : ℝ)⁻¹).congr_fun
      fun k ↦ pow_succ' (2 : ℝ)⁻¹ k).trans_eq (by norm_num)
  rw [show ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) • Measure.dirac k) Set.univ =
      ENNReal.ofReal (∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1)) by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (by norm_num) (k + 1)) hsum.summable]
    simp, hsum.tsum_eq, ENNReal.ofReal_one]

/-- The unilateral shift operator $(Uf)(k) = f(k + 1)$ on sequences `ℕ → ℝ`. -/
def shiftOp (f : ℕ → ℝ) (k : ℕ) : ℝ := f (k + 1)

/-- Definitional equality for `shiftOp`. -/
theorem shiftOp_def (f : ℕ → ℝ) (k : ℕ) : shiftOp f k = f (k + 1) := by unfold shiftOp; rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply (f : ℕ → ℝ) (k : ℕ) : shiftOp f k = f (k + 1) := by unfold shiftOp; rfl

private lemma shiftOp_iterate_apply (n : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    (shiftOp^[n]) f k = f (k + n) := by
  induction n generalizing f k with
  | zero => simp | succ n ih => rw [Function.iterate_succ_apply, ih, shiftOp_apply]; ring_nf

/-- `shiftOp` is monotone. -/
theorem monotone_shiftOp : Monotone shiftOp := fun _ _ hfg k ↦ hfg (k + 1)

/-- `shiftOp` is unital. -/
theorem isUnital_shiftOp : IsUnital shiftOp := by rw [isUnital_iff]; ext k; simp

/-- `shiftOp` is strongly translatable `(TR*)`. -/
theorem isStronglyTranslatable_shiftOp : IsStronglyTranslatable shiftOp := fun _ _ ↦ rfl

/-- `shiftOp` is weakly nonlinear. -/
theorem isWeaklyNonlinear_shiftOp : IsWeaklyNonlinear shiftOp :=
  isWeaklyNonlinear_iff.mpr ⟨⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩, fun _ _ _ ↦ rfl⟩

private lemma geometricProbMeasure_integrable_iff {g : ℕ → ℝ} (hg : ∀ k : ℕ, 0 ≤ g k) :
    Integrable g geometricProbMeasure ↔ Summable fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * g k := by
  rw [geometricProbMeasure_def, integrable_sum_dirac_iff (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact summable_congr fun k ↦ by
    rw [ENNReal.toReal_ofReal (pow_nonneg (by norm_num) (k + 1)), Real.norm_eq_abs,
      abs_of_nonneg (hg k)]

private lemma geometricProbMeasure_integral_eq {g : ℕ → ℝ} :
    ∫ k, g k ∂geometricProbMeasure = ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * g k := by
  rw [geometricProbMeasure_def, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k ↦ by
    rw [ENNReal.toReal_ofReal (pow_nonneg (by norm_num) (k + 1)), smul_eq_mul]

/-- `shiftOp` preserves `geometricProbMeasure`-integrability of `|f k| ^ p` for every `p : ℝ`. -/
theorem integrable_shiftOp_rpow {p : ℝ} {f : ℕ → ℝ}
    (hf : Integrable (fun k ↦ |f k| ^ p) geometricProbMeasure) :
    Integrable (fun k ↦ |shiftOp f k| ^ p) geometricProbMeasure := by
  rw [geometricProbMeasure_integrable_iff fun k ↦ Real.rpow_nonneg (abs_nonneg (f k)) p] at hf
  rw [geometricProbMeasure_integrable_iff fun k ↦ Real.rpow_nonneg (abs_nonneg (shiftOp f k)) p,
    show (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1) * |shiftOp f k| ^ p) =
      fun k : ℕ ↦ 2 * ((2 : ℝ)⁻¹ ^ (k + 1 + 1) * |f (k + 1)| ^ p) from
    funext fun k ↦ by rw [shiftOp_apply, pow_succ' (2 : ℝ)⁻¹ (k + 1)]; ring]
  exact ((summable_nat_add_iff 1).mpr hf).mul_left 2

/-- `shiftOp` satisfies $\int |Uf|^p \, d\mu \le 2 \int |f|^p \, d\mu$ for every `p : ℝ`. -/
theorem integral_shiftOp_rpow_le {p : ℝ} {f : ℕ → ℝ}
    (hf : Integrable (fun k ↦ |f k| ^ p) geometricProbMeasure) :
    ∫ k, |shiftOp f k| ^ p ∂geometricProbMeasure ≤ 2 * ∫ k, |f k| ^ p ∂geometricProbMeasure := by
  have hsum :=
    (geometricProbMeasure_integrable_iff (fun k ↦ Real.rpow_nonneg (abs_nonneg (f k)) p)).mp hf
  rw [geometricProbMeasure_integral_eq, geometricProbMeasure_integral_eq, show
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) * |shiftOp f k| ^ p =
      2 * ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1 + 1) * |f (k + 1)| ^ p by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦ by rw [shiftOp_apply, pow_succ' (2 : ℝ)⁻¹ (k + 1)]; ring]
  exact mul_le_mul_of_nonneg_left (by
    linarith [hsum.tsum_eq_zero_add,
      mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) 1)
        (Real.rpow_nonneg (abs_nonneg (f 0)) p)]) (by norm_num)

/-- For every `p > 0`, `shiftOp` preserves `MemLp f (ENNReal.ofReal p) geometricProbMeasure`. -/
theorem memLp_shiftOp {p : ℝ} (hp : 0 < p) {f : ℕ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) geometricProbMeasure) :
    MemLp (shiftOp f) (ENNReal.ofReal p) geometricProbMeasure := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hptoreal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  refine (integrable_norm_rpow_iff (measurable_of_countable (shiftOp f)).aestronglyMeasurable
    hp0 ENNReal.ofReal_ne_top).mp ?_
  simpa only [Real.norm_eq_abs, hptoreal] using integrable_shiftOp_rpow
    (by simpa only [Real.norm_eq_abs,
      hptoreal] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top)

/-- The exponentially growing counterexample sequence $f_p(k) = 2^{k/(2p)}$ on `ℕ`. -/
noncomputable def expGrowthFun (p : ℝ) (k : ℕ) : ℝ := (2 : ℝ) ^ ((k : ℝ) / (2 * p))

/-- Definitional equality for `expGrowthFun`. -/
theorem expGrowthFun_def (p : ℝ) (k : ℕ) :
    expGrowthFun p k = (2 : ℝ) ^ ((k : ℝ) / (2 * p)) := by unfold expGrowthFun; rfl

/-- Pointwise evaluation of `expGrowthFun`. -/
@[simp, grind =]
theorem expGrowthFun_apply (p : ℝ) (k : ℕ) :
    expGrowthFun p k = (2 : ℝ) ^ ((k : ℝ) / (2 * p)) := by unfold expGrowthFun; rfl

/-- For every `1 ≤ p`, `|expGrowthFun p k| ^ p` is integrable against `geometricProbMeasure`. -/
theorem integrable_expGrowthFun_rpow {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun k ↦ |expGrowthFun p k| ^ p) geometricProbMeasure := by
  have hp0 : p ≠ 0 := by linarith
  rw [geometricProbMeasure_integrable_iff
    fun k ↦ Real.rpow_nonneg (abs_nonneg (expGrowthFun p k)) p]
  have hr1 : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (2 : ℝ)⁻¹ < 1 := by
    have h :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ)⁻¹ < 1)
    rw [Real.rpow_one] at h; linarith
  refine ((summable_geometric_of_lt_one (by positivity) hr1).mul_left (2 : ℝ)⁻¹).congr fun k ↦ ?_
  have hpow : |expGrowthFun p k| ^ p = ((2 : ℝ) ^ (2 : ℝ)⁻¹) ^ k := by
    rw [expGrowthFun_apply, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num)]
    symm; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; field_simp [hp0]
  rw [hpow, pow_succ' (2 : ℝ)⁻¹ k, mul_pow]; ring

/-- For every `1 ≤ p`, `expGrowthFun p` belongs to $L^p(\mathrm{geometricProbMeasure})$. -/
theorem memLp_expGrowthFun {p : ℝ} (hp : 1 ≤ p) :
    MemLp (expGrowthFun p) (ENNReal.ofReal p) geometricProbMeasure := by
  have hppos : 0 < p := by linarith
  refine (integrable_norm_rpow_iff (measurable_of_countable (expGrowthFun p)).aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hppos) ENNReal.ofReal_ne_top).mp ?_
  simpa only [Real.norm_eq_abs,
    ENNReal.toReal_ofReal hppos.le] using integrable_expGrowthFun_rpow hp

private lemma nat_succ_le_two_pow (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with | zero => decide | succ r ih => rw [pow_succ']; omega

/-- At every `m : ℕ`, Cesàro averages of `shiftOp` on `expGrowthFun p` (`1 ≤ p`) are unbounded. -/
theorem not_bddAbove_yosidaKakutaniCesaro_expGrowthFun {p : ℝ} (hp : 1 ≤ p) (m : ℕ) :
    ¬ BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro shiftOp (n + 1) (expGrowthFun p) m) := by
  rintro ⟨B, hB⟩
  let q : ℕ := Nat.ceil (2 * p)
  have hq_ge : 2 * p ≤ q := Nat.le_ceil (2 * p)
  have hq_pos : (0 : ℝ) < q := by linarith
  let r : ℕ := Nat.ceil (max B 0 * (2 * (q : ℝ))) + 1
  have hr_lt : max B 0 * (2 * (q : ℝ)) < (2 : ℝ) ^ r := (Nat.le_ceil _).trans_lt (by
    change ((Nat.ceil (max B 0 * (2 * (q : ℝ))) : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.ceil _ + 1)
    exact_mod_cast (Nat.lt_succ_self _).trans Nat.lt_two_pow_self)
  let n : ℕ := 2 * q * r
  have hexp_ge : (2 : ℝ) ^ (2 * r) ≤ expGrowthFun p (m + n) := by
    rw [expGrowthFun_apply, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [le_div_iff₀ (by linarith)]
    calc ((2 * r : ℕ) : ℝ) * (2 * p) = 2 * (2 * p) * (r : ℝ) := by push_cast; ring
      _ ≤ 2 * (q : ℝ) * (r : ℝ) := by gcongr
      _ ≤ ((m + n : ℕ) : ℝ) := by dsimp [n]; exact_mod_cast Nat.le_add_left (2 * q * r) m
  have hsingle : expGrowthFun p (m + n) ≤
      ∑ k ∈ Finset.range (n + 1), (shiftOp^[k]) (expGrowthFun p) m := by
    simpa only [shiftOp_iterate_apply] using Finset.single_le_sum (s := Finset.range (n + 1))
      (f := fun k ↦ (shiftOp^[k]) (expGrowthFun p) m)
      (fun k _ ↦ by rw [shiftOp_iterate_apply, expGrowthFun_apply]; positivity)
      (Finset.self_mem_range_succ n)
  have hcesaro_ge : (2 * (q : ℝ))⁻¹ * (2 : ℝ) ^ r ≤
      yosidaKakutaniCesaro shiftOp (n + 1) (expGrowthFun p) m := by
    have hden_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) * ((r : ℝ) + 1) := by
      have h2q : (1 : ℝ) ≤ 2 * (q : ℝ) := by linarith
      dsimp [n]; push_cast; linarith
    have hnum_ge : ((r : ℝ) + 1) * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (2 * r) := by
      rw [show (2 : ℝ) ^ (2 * r) = (2 : ℝ) ^ r * (2 : ℝ) ^ r by rw [two_mul, pow_add]]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast nat_succ_le_two_pow r) (by positivity)
    simp only [yosidaKakutaniCesaro_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    calc (2 * (q : ℝ))⁻¹ * (2 : ℝ) ^ r
        = (2 * (q : ℝ) * ((r : ℝ) + 1))⁻¹ * (((r : ℝ) + 1) * (2 : ℝ) ^ r) := by
          have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hq_pos.ne', hr1]
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (2 * r) :=
        mul_le_mul (inv_anti₀ (by positivity) hden_le) hnum_ge (by positivity) (by positivity)
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), (shiftOp^[k]) (expGrowthFun p) m :=
        mul_le_mul_of_nonneg_left (hexp_ge.trans hsingle) (by positivity)
  have hmul : (2 : ℝ) ^ r ≤ max B 0 * (2 * (q : ℝ)) := by
    have h1 :=
      mul_le_mul_of_nonneg_left (hcesaro_ge.trans (hB ⟨n, rfl⟩)) (by positivity : (0 : ℝ) ≤ 2 * q)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
    exact h1.trans
      ((mul_le_mul_of_nonneg_left (le_max_left B 0) (by positivity)).trans_eq (mul_comm _ _))
  linarith

/-- No `g : ℕ → ℝ` dominates `yosidaKakutaniCesaro shiftOp (n + 1) (expGrowthFun p)` a.e. -/
theorem not_exists_ae_upperBound_yosidaKakutaniCesaro_expGrowthFun {p : ℝ} (hp : 1 ≤ p) :
    ¬ ∃ g : ℕ → ℝ, ∀ n : ℕ, ∀ᵐ m ∂geometricProbMeasure,
      yosidaKakutaniCesaro shiftOp (n + 1) (expGrowthFun p) m ≤ g m := by
  rintro ⟨g, hg⟩
  have hzero_pos : (0 : ℝ≥0∞) < geometricProbMeasure {0} := by
    have hle :=
      Measure.le_sum (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) • Measure.dirac k) 0 {0}
    rw [← geometricProbMeasure_def, show (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (0 + 1)) •
      Measure.dirac (0 : ℕ)) {0} = ENNReal.ofReal (2 : ℝ)⁻¹ by simp] at hle
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hle
  refine not_bddAbove_yosidaKakutaniCesaro_expGrowthFun hp 0 ⟨g 0, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_contra! hgt
  have hsub : ({0} : Set ℕ) ⊆
      {m : ℕ | ¬ yosidaKakutaniCesaro shiftOp (n + 1) (expGrowthFun p) m ≤ g m} := fun m hm ↦ by
    rw [Set.mem_singleton_iff.mp hm]; exact not_le_of_gt hgt
  exact absurd (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq (ae_iff.mp (hg n))))
    hzero_pos.ne'

private lemma ae_eq_geometricProbMeasure_imp_eq {f g : ℕ → ℝ}
    (h : f =ᵐ[geometricProbMeasure] g) : f = g := by
  ext k
  by_contra hne
  have hpos : (0 : ℝ≥0∞) < geometricProbMeasure {k} := by
    have hle := Measure.le_sum
      (fun j : ℕ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (j + 1)) • Measure.dirac j) k {k}
    rw [← geometricProbMeasure_def,
      show (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) • Measure.dirac k) {k} =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) by simp] at hle
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) hle
  have hsub : ({k} : Set ℕ) ⊆ {m : ℕ | f m ≠ g m} := fun m hm ↦ by
    rw [Set.mem_singleton_iff.mp hm]; exact hne
  exact absurd (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq (ae_iff.mp h))) hpos.ne'

private lemma lp_finset_sum_coeFn {p : ℝ} {s : Finset ℕ}
    (u : ℕ → Lp ℝ (ENNReal.ofReal p) geometricProbMeasure) :
    ((∑ k ∈ s, u k : Lp ℝ (ENNReal.ofReal p) geometricProbMeasure) : ℕ → ℝ)
      =ᵐ[geometricProbMeasure] ∑ k ∈ s, (u k : ℕ → ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ (ENNReal.ofReal p) geometricProbMeasure
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ k ∈ s, u k), ih] with m hm1 hm2
    simp only [Pi.add_apply] at hm1 hm2 ⊢
    rw [hm1, hm2]

/-- In Mathlib's `Lp ℝ (ENNReal.ofReal p) geometricProbMeasure` (`1 ≤ p`), the Cesàro averages of
the lifted shift operator on `(memLp_expGrowthFun hp).toLp (expGrowthFun p)` are not bounded
above. -/
theorem not_bddAbove_yosidaKakutaniCesaro_lp {p : ℝ} (hp : 1 ≤ p) :
    let fLp : Lp ℝ (ENNReal.ofReal p) geometricProbMeasure :=
      (memLp_expGrowthFun hp).toLp (expGrowthFun p)
    let shiftOpLp : Lp ℝ (ENNReal.ofReal p) geometricProbMeasure →
        Lp ℝ (ENNReal.ofReal p) geometricProbMeasure :=
      fun u ↦ (memLp_shiftOp (by linarith) (Lp.memLp u)).toLp (shiftOp u)
    ¬ BddAbove (Set.range fun n : ℕ ↦ yosidaKakutaniCesaro shiftOpLp (n + 1) fLp) := by
  intro fLp shiftOpLp
  rintro ⟨g, hg⟩
  have hf_coe : (fLp : ℕ → ℝ) = expGrowthFun p :=
    ae_eq_geometricProbMeasure_imp_eq ((memLp_expGrowthFun hp).coeFn_toLp)
  have hshift_coe : ∀ u : Lp ℝ (ENNReal.ofReal p) geometricProbMeasure,
      (shiftOpLp u : ℕ → ℝ) = shiftOp (u : ℕ → ℝ) := fun u ↦
    ae_eq_geometricProbMeasure_imp_eq ((memLp_shiftOp (by linarith) (Lp.memLp u)).coeFn_toLp)
  have hiter_coe : ∀ k : ℕ, (((shiftOpLp^[k]) fLp : Lp ℝ (ENNReal.ofReal p) geometricProbMeasure) :
      ℕ → ℝ) = (shiftOp^[k]) (expGrowthFun p) := fun k ↦ by
    induction k with
    | zero => simpa only [Function.iterate_zero, id_eq] using hf_coe
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hshift_coe, ih]
  refine not_exists_ae_upperBound_yosidaKakutaniCesaro_expGrowthFun hp ⟨(g : ℕ → ℝ), fun n ↦ ?_⟩
  let cesLp : Lp ℝ (ENNReal.ofReal p) geometricProbMeasure :=
    yosidaKakutaniCesaro shiftOpLp (n + 1) fLp
  have hle_ae : (cesLp : ℕ → ℝ) ≤ᵐ[geometricProbMeasure] (g : ℕ → ℝ) :=
    (Lp.coeFn_le cesLp g).2 (hg ⟨n, rfl⟩)
  have hces_ae : (cesLp : ℕ → ℝ) =ᵐ[geometricProbMeasure]
      yosidaKakutaniCesaro shiftOp (n + 1) (expGrowthFun p) := by
    dsimp [cesLp]
    rw [yosidaKakutaniCesaro_def, yosidaKakutaniCesaro_def]
    filter_upwards [Lp.coeFn_smul (((n + 1 : ℕ) : ℝ)⁻¹)
      (∑ k ∈ Finset.range (n + 1), (shiftOpLp^[k]) fLp),
      lp_finset_sum_coeFn (s := Finset.range (n + 1)) fun k ↦ (shiftOpLp^[k]) fLp] with m hm1 hm2
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hiter_coe] at hm1 hm2 ⊢
    rw [hm1, hm2]
  filter_upwards [hces_ae, hle_ae] with m hm1 hm2
  rw [← hm1]
  exact hm2

end LpCounterexample

attribute [nolint defsWithUnderscore]
  yosidaKakutaniCesaro yosidaKakutaniTrunc yosidaKakutaniOp
  geometricProbMeasure shiftOp expGrowthFun

end Papers.arxiv_2302_04779
