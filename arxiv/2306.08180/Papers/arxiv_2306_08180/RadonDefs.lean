module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James W. Webber, "Generalized Abel
   equations and applications to translation invariant Radon transforms", arXiv:2306.08180 (v1),
   https://arxiv.org/abs/2306.08180v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import PaperLib.Analysis.Fourier.BochnerPlancherel
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Bases
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Section 4 Radon Transform Definitions, Slab Spaces, and Partial Fourier Bridge

This module sets up the Euclidean coordinate decompositions, compactly supported $L^2$ slab
domains, partial Fourier slice Plancherel uniqueness bridge, and Section 4 Radon transforms
($\mathcal{R}_j$, $\mathcal{E}_j$, $\mathcal{R}$) from `arXiv:2306.08180v1`:

1. **Euclidean coordinate split & reflection** (`1 ≤ n`): `lastCoord`, `initCoords`, `snocVec`,
   `splitLastCLE`, `measurePreserving_splitLastCLE`, `measurePreserving_splitLastCLE_symm`,
   `reflectLast`, `measurePreserving_reflectLast`, `finOneEquivReal`,
   `measurePreserving_finOneEquivReal`.
2. **Slab domains & $L^2_c$ spaces**: `slabSet`, `doubleSlabSet`, `IsL2CompactSupportOn`,
   integrability, cube/ball support bounds, difference, and reflection stability.
3. **Partial Fourier transform & Plancherel uniqueness bridge**: `partialFourierSlice`,
   slice integrability and $L^2$ regularity, continuity in frequency, and countable-dense
   uniqueness `ae_eq_zero_of_forall_partialFourierSlice_ae_eq_zero`.
4. **Section 4 Radon transforms**: `ellipsoidHyperboloidHeight`, `ellipsoidHyperboloidWeight`,
   `radonEllipsoidDomain`, `radonEllipsoidRadiusDomain`, `radonEllipsoidHyperboloid`
   ($\mathcal{R}_j$), `twoSidedRadon` ($\mathcal{E}_j$) with reflection decomposition
   `twoSidedRadon_eq_radon_add_reflect`, and `generalizedRadon` ($\mathcal{R}$).

## Main declarations

* `Papers.arxiv_2306_08180.lastCoord`, `Papers.arxiv_2306_08180.initCoords`,
  `Papers.arxiv_2306_08180.snocVec`, `Papers.arxiv_2306_08180.splitLastCLE`,
  `Papers.arxiv_2306_08180.reflectLast`, `Papers.arxiv_2306_08180.finOneEquivReal`.
* `Papers.arxiv_2306_08180.slabSet`, `Papers.arxiv_2306_08180.doubleSlabSet`,
  `Papers.arxiv_2306_08180.IsL2CompactSupportOn`.
* `Papers.arxiv_2306_08180.partialFourierSlice`,
  `Papers.arxiv_2306_08180.ae_eq_zero_of_forall_partialFourierSlice_ae_eq_zero`,
  `Papers.arxiv_2306_08180.ae_eq_zero_of_forall_partialFourierSlice_re_im_ae_eq_zero`.
* `Papers.arxiv_2306_08180.radonEllipsoidHyperboloid`,
  `Papers.arxiv_2306_08180.twoSidedRadon`,
  `Papers.arxiv_2306_08180.twoSidedRadon_eq_radon_add_reflect`,
  `Papers.arxiv_2306_08180.generalizedRadon`.

## Source correspondence

* `paper_5.tex` (`arXiv:2306.08180v1`, Section 4):
  - Ellipsoid/hyperboloid Radon transform $\mathcal{R}_j$: `radonEllipsoidHyperboloid`.
  - Two-sided ellipsoid/hyperboloid Radon transform $\mathcal{E}_j$: `twoSidedRadon`.
  - Generalized Radon transform $\mathcal{R}$: `generalizedRadon`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_08180

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Euclidean coordinate split and reflection -/

/-- The last coordinate `x ⟨n - 1, _⟩` of `x : EuclideanSpace ℝ (Fin n)` for `1 ≤ n`. -/
def lastCoord {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x ⟨n - 1, by omega⟩

/-- Definitional unfolding of `lastCoord`. -/
theorem lastCoord_def {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord hn x = x ⟨n - 1, by omega⟩ := by rfl

/-- The leading `n - 1` coordinates of `x : EuclideanSpace ℝ (Fin n)`. -/
def initCoords {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 (fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩)

/-- Definitional unfolding of `initCoords`. -/
theorem initCoords_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    initCoords x = WithLp.toLp 2 (fun i : Fin (n - 1) ↦ x ⟨i.1, by omega⟩) := by rfl

/-- Coordinate evaluation of `initCoords`. -/
@[simp, grind =]
theorem initCoords_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 1)) :
    initCoords x i = x ⟨i.1, by omega⟩ := by rfl

/-- Append a last coordinate `ω : ℝ` to `y : EuclideanSpace ℝ (Fin (n - 1))` for `1 ≤ n`. -/
def snocVec {n : ℕ} (_hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 < n - 1 then y ⟨i.1, h⟩ else ω)

/-- Definitional unfolding of `snocVec`. -/
theorem snocVec_def {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    snocVec hn y ω =
      WithLp.toLp 2 (fun i : Fin n ↦ if h : i.1 < n - 1 then y ⟨i.1, h⟩ else ω) := by rfl

/-- Coordinate evaluation of `snocVec`. -/
@[simp]
theorem snocVec_apply {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ)
    (i : Fin n) :
    snocVec hn y ω i = if h : i.1 < n - 1 then y ⟨i.1, h⟩ else ω := by rfl

/-- Taking `lastCoord` of `snocVec hn y ω` recovers `ω`. -/
@[simp, grind =]
theorem lastCoord_snocVec {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    lastCoord hn (snocVec hn y ω) = ω := by
  simp [lastCoord_def, snocVec_def]

/-- Taking `initCoords` of `snocVec hn y ω` recovers `y`. -/
@[simp, grind =]
theorem initCoords_snocVec {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    initCoords (snocVec hn y ω) = y := by ext i; simp [i.isLt]

/-- Reassembling `initCoords x` and `lastCoord hn x` recovers `x`. -/
@[simp]
theorem snocVec_initCoords_lastCoord {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    snocVec hn (initCoords x) (lastCoord hn x) = x := by
  ext i
  by_cases hi : i.1 < n - 1
  · simp [hi]
  · have hi_eq : i = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    simp [lastCoord_def, hi_eq]

/-- Squared Euclidean norm of `snocVec hn y ω`. -/
theorem norm_sq_snocVec {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    ‖snocVec hn y ω‖ ^ 2 = ‖y‖ ^ 2 + ω ^ 2 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  · simp

/-- Norm of `y` is bounded above by `‖snocVec hn y ω‖`. -/
theorem norm_le_norm_snocVec {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    ‖y‖ ≤ ‖snocVec hn y ω‖ := by
  rw [← sq_le_sq₀ (norm_nonneg y) (norm_nonneg _), norm_sq_snocVec]; linarith [sq_nonneg ω]

/-- `lastCoord hn` is continuous. -/
theorem continuous_lastCoord {n : ℕ} (hn : 1 ≤ n) : Continuous (lastCoord hn) :=
  PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨n - 1, by omega⟩

/-- `initCoords` is continuous. -/
theorem continuous_initCoords {n : ℕ} : Continuous (@initCoords n) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (n - 1) ↦ ℝ)).comp <| continuous_pi fun i ↦
    PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨i.1, by omega⟩

/-- `snocVec hn` is continuous in `(y, ω)`. -/
theorem continuous_snocVec {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ snocVec hn p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  by_cases hi : i.1 < n - 1
  · simp only [hi, ↓reduceDIte]
    exact (PiLp.continuous_apply 2 (fun _ : Fin (n - 1) ↦ ℝ) ⟨i.1, hi⟩).comp continuous_fst
  · simp only [hi, ↓reduceDIte]
    exact continuous_snd

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin n)` into its first `n - 1`
coordinates and its last coordinate (`1 ≤ n`). -/
def splitLastCLE {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) × ℝ where
  toFun x := (initCoords x, lastCoord hn x)
  map_add' x y := by refine Prod.ext ?_ (by simp [lastCoord_def]); ext i; simp
  map_smul' c x := by refine Prod.ext ?_ (by simp [lastCoord_def]); ext i; simp
  invFun p := snocVec hn p.1 p.2
  left_inv := snocVec_initCoords_lastCoord hn
  right_inv p := Prod.ext (initCoords_snocVec hn p.1 p.2) (lastCoord_snocVec hn p.1 p.2)
  continuous_toFun := continuous_initCoords.prodMk (continuous_lastCoord hn)
  continuous_invFun := continuous_snocVec hn

/-- Evaluation formula for `splitLastCLE`. -/
@[simp, grind =]
theorem splitLastCLE_apply {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    splitLastCLE hn x = (initCoords x, lastCoord hn x) := by rfl

/-- Evaluation formula for `(splitLastCLE hn).symm`. -/
@[simp, grind =]
theorem splitLastCLE_symm_apply {n : ℕ} (hn : 1 ≤ n) (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    (splitLastCLE hn).symm p = snocVec hn p.1 p.2 := by rfl

/-- Splitting off the last coordinate preserves Lebesgue measure. -/
theorem measurePreserving_splitLastCLE {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (splitLastCLE hn) volume volume := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin (m + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)) volume
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have h3 : MeasurePreserving Prod.swap
      ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ)))
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have h4 : MeasurePreserving (fun p : (Fin m → ℝ) × ℝ ↦ (WithLp.toLp 2 p.1, p.2))
      ((volume : Measure (Fin m → ℝ)).prod (volume : Measure ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin m)).prod (MeasurePreserving.id volume)
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  have hfun : (fun p : (Fin m → ℝ) × ℝ ↦ (WithLp.toLp 2 p.1, p.2)) ∘ Prod.swap ∘
      ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)) ∘
      (@WithLp.ofLp 2 (Fin (m + 1) → ℝ)) = ⇑(splitLastCLE hn) := by
    ext x : 1
    simp only [splitLastCLE_apply, Function.comp_apply]
    refine Prod.ext ?_ ?_
    · ext i; simp [Fin.init]; rfl
    · simp [lastCoord_def, Fin.last]
  have hmp : MeasurePreserving (splitLastCLE hn) volume
      (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) := by rw [← hfun]; exact hcomp
  exact hmp

/-- The inverse of `splitLastCLE` preserves Lebesgue measure. -/
theorem measurePreserving_splitLastCLE_symm {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (splitLastCLE hn).symm volume volume := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n - 1)) × ℝ :=
    (splitLastCLE hn).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume :=
    ⟨e.measurable, (measurePreserving_splitLastCLE hn).map_eq⟩
  exact ⟨(splitLastCLE hn).symm.continuous.measurable, he.symm.map_eq⟩

/-- Reflection across the hyperplane `{x_n = 0}` negating the last coordinate of
`EuclideanSpace ℝ (Fin n)`. -/
def reflectLast {n : ℕ} (_hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < n - 1 then x i else -x i)
  map_add' x y := by ext i; by_cases hi : i.1 < n - 1 <;> simp [hi, add_comm]
  map_smul' c x := by ext i; by_cases hi : i.1 < n - 1 <;> simp [hi]
  invFun x := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < n - 1 then x i else -x i)
  left_inv x := by ext i; by_cases hi : i.1 < n - 1 <;> simp [hi]
  right_inv x := by ext i; by_cases hi : i.1 < n - 1 <;> simp [hi]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < n - 1 <;> simp [hi]

/-- Definitional coordinate evaluation of `reflectLast`. -/
theorem reflectLast_def {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    reflectLast hn x =
      WithLp.toLp 2 (fun i : Fin n ↦ if i.1 < n - 1 then x i else -x i) := by rfl

/-- Coordinate evaluation of `reflectLast`. -/
@[simp, grind =]
theorem reflectLast_apply {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    reflectLast hn x i = if i.1 < n - 1 then x i else -x i := by rfl

/-- `reflectLast hn` preserves Lebesgue measure. -/
theorem measurePreserving_reflectLast {n : ℕ} (hn : 1 ≤ n) :
    MeasurePreserving (reflectLast hn) volume volume :=
  (reflectLast hn).measurePreserving

/-- `reflectLast hn` negates the last coordinate of `snocVec hn y ω`. -/
@[simp, grind =]
theorem reflectLast_snocVec {n : ℕ} (hn : 1 ≤ n) (y : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    reflectLast hn (snocVec hn y ω) = snocVec hn y (-ω) := by
  ext i; by_cases hi : i.1 < n - 1 <;> simp [hi]

/-- `reflectLast hn` negates `lastCoord hn`. -/
@[simp, grind =]
theorem lastCoord_reflectLast {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord hn (reflectLast hn x) = -lastCoord hn x := by
  simp [lastCoord_def]

/-- `reflectLast hn` is an involution. -/
theorem reflectLast_involutive {n : ℕ} (hn : 1 ≤ n) : Function.Involutive (reflectLast hn) := by
  intro x; ext i; by_cases hi : i.1 < n - 1 <;> simp [hi]

/-- Applying `reflectLast hn` twice is the identity. -/
@[simp]
theorem reflectLast_reflectLast {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    reflectLast hn (reflectLast hn x) = x :=
  reflectLast_involutive hn x

/-- `(reflectLast hn).symm` equals `reflectLast hn`. -/
@[simp]
theorem reflectLast_symm {n : ℕ} (hn : 1 ≤ n) : (reflectLast hn).symm = reflectLast hn := by rfl

/-- Isometric equivalence identifying `EuclideanSpace ℝ (Fin 1)` with `ℝ`. -/
def finOneEquivReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun y := y 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 (fun _ ↦ t)
  left_inv y := by ext i; simp [Fin.eq_zero i]
  right_inv _ := rfl
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, Fin.isValue, Real.norm_eq_abs, sq_abs]
    rfl

/-- Evaluation formula for `finOneEquivReal`. -/
@[simp, grind =]
theorem finOneEquivReal_apply (y : EuclideanSpace ℝ (Fin 1)) : finOneEquivReal y = y 0 := by rfl

/-- Definitional unfolding of `finOneEquivReal.symm`. -/
theorem finOneEquivReal_symm_def (t : ℝ) :
    finOneEquivReal.symm t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by rfl

/-- Coordinate evaluation formula for `finOneEquivReal.symm`. -/
@[simp, grind =]
theorem finOneEquivReal_symm_apply (t : ℝ) (i : Fin 1) : finOneEquivReal.symm t i = t := by rfl

/-- `finOneEquivReal` preserves Lebesgue measure. -/
theorem measurePreserving_finOneEquivReal :
    MeasurePreserving finOneEquivReal volume volume :=
  TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)

/-- `finOneEquivReal.symm` preserves Lebesgue measure. -/
theorem measurePreserving_finOneEquivReal_symm :
    MeasurePreserving finOneEquivReal.symm volume volume :=
  finOneEquivReal.symm.measurePreserving

/-! ### 2. Slab domains and compactly supported `L^2` functions -/

/-- Closed horizontal slab `{x : a ≤ x_n ≤ b}` in `ℝ^n` (`1 ≤ n`). -/
def slabSet {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lastCoord hn x ∈ Icc a b}

/-- Definitional unfolding of `slabSet`. -/
theorem slabSet_def {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    slabSet hn a b = {x | lastCoord hn x ∈ Icc a b} := by rfl

/-- Membership characterization for `slabSet`. -/
@[simp, grind =]
theorem mem_slabSet_iff {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ slabSet hn a b ↔ lastCoord hn x ∈ Icc a b := by rfl

/-- `slabSet hn a b` is closed. -/
theorem isClosed_slabSet {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) : IsClosed (slabSet hn a b) :=
  isClosed_Icc.preimage (continuous_lastCoord hn)

/-- `slabSet hn a b` is Borel measurable. -/
theorem measurableSet_slabSet {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) : MeasurableSet (slabSet hn a b) :=
  (isClosed_slabSet hn a b).measurableSet

/-- `reflectLast hn` swaps `slabSet hn a b` and `slabSet hn (-b) (-a)`. -/
@[simp]
theorem reflectLast_preimage_slabSet {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    reflectLast hn ⁻¹' slabSet hn a b = slabSet hn (-b) (-a) := by
  ext x
  simp only [mem_preimage, mem_slabSet_iff, lastCoord_reflectLast, mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Symmetric double-slab domain `Δ_{a,b} = {a ≤ x_n ≤ b} ∪ {-b ≤ x_n ≤ -a}` in `ℝ^n`. -/
def doubleSlabSet {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | lastCoord hn x ∈ Icc a b ∪ Icc (-b) (-a)}

/-- Definitional unfolding of `doubleSlabSet`. -/
theorem doubleSlabSet_def {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    doubleSlabSet hn a b = {x | lastCoord hn x ∈ Icc a b ∪ Icc (-b) (-a)} := by rfl

/-- Membership characterization for `doubleSlabSet`. -/
@[simp, grind =]
theorem mem_doubleSlabSet_iff {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ doubleSlabSet hn a b ↔ lastCoord hn x ∈ Icc a b ∪ Icc (-b) (-a) := by rfl

/-- `doubleSlabSet hn a b` is closed. -/
theorem isClosed_doubleSlabSet {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    IsClosed (doubleSlabSet hn a b) :=
  (isClosed_Icc.union isClosed_Icc).preimage (continuous_lastCoord hn)

/-- `doubleSlabSet hn a b` is Borel measurable. -/
theorem measurableSet_doubleSlabSet {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) :
    MeasurableSet (doubleSlabSet hn a b) :=
  (isClosed_doubleSlabSet hn a b).measurableSet

/-- A real-valued function on `ℝ^n` belongs to `L^2_c(S)` (`IsL2CompactSupportOn S f`) if it is
square-integrable, has compact support, and has `Function.support f ⊆ S`. -/
def IsL2CompactSupportOn {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp f 2 volume ∧ HasCompactSupport f ∧ Function.support f ⊆ S

/-- Definitional unfolding of `IsL2CompactSupportOn`. -/
theorem isL2CompactSupportOn_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsL2CompactSupportOn S f ↔
      MemLp f 2 volume ∧ HasCompactSupport f ∧ Function.support f ⊆ S := by rfl

/-- Equivalence characterizing `IsL2CompactSupportOn`. -/
@[simp]
theorem isL2CompactSupportOn_iff {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsL2CompactSupportOn S f ↔
      MemLp f 2 volume ∧ HasCompactSupport f ∧ Function.support f ⊆ S := by rfl

namespace IsL2CompactSupportOn

/-- Extract `MemLp f 2 volume` from `IsL2CompactSupportOn S f`. -/
theorem memLp {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn S f) : MemLp f 2 volume := hf.1

/-- Extract `HasCompactSupport f` from `IsL2CompactSupportOn S f`. -/
theorem hasCompactSupport {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    HasCompactSupport f := hf.2.1

/-- Extract `Function.support f ⊆ S` from `IsL2CompactSupportOn S f`. -/
theorem support_subset {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    Function.support f ⊆ S := hf.2.2

/-- Monotonicity of `IsL2CompactSupportOn` in the domain set. -/
theorem mono {n : ℕ} {S T : Set (EuclideanSpace ℝ (Fin n))} (hST : S ⊆ T)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    IsL2CompactSupportOn T f :=
  ⟨hf.memLp, hf.hasCompactSupport, hf.support_subset.trans hST⟩

/-- Any function in `L^2_c(S)` has support contained in some closed ball `closedBall 0 R`
(`R > 0`). -/
theorem exists_closedBall_support {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    ∃ R : ℝ, 0 < R ∧ Function.support f ⊆ Metric.closedBall 0 R := by
  obtain ⟨R, hR⟩ := hf.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  exact ⟨max R 1, by positivity,
    (subset_tsupport f).trans (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1)))⟩

/-- Any function in `L^2_c(S)` vanishes outside some open cube `[-c, c]^n` (`c > 0`). -/
theorem exists_cube_bound {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin n), (∃ i : Fin n, c < |x i|) → f x = 0 := by
  obtain ⟨R, hR, hsub⟩ := hf.exists_closedBall_support
  refine ⟨R, hR, fun x ⟨i, hxi⟩ ↦ ?_⟩
  by_contra hfx
  have hxmem : x ∈ Metric.closedBall 0 R := hsub (Function.mem_support.mpr hfx)
  have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hxmem
  linarith

/-- Any function in `L^2_c(S)` is Lebesgue integrable on `ℝ^n`. -/
theorem integrable {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    Integrable f volume := by
  obtain ⟨R, _, hsub⟩ := hf.exists_closedBall_support
  have : Fact (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) < ⊤) :=
    ⟨(isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).measure_lt_top⟩
  have hOn : IntegrableOn f (Metric.closedBall 0 R) volume :=
    (hf.memLp.restrict _).integrable one_le_two
  exact (integrableOn_iff_integrable_of_support_subset hsub).mp hOn

/-- Difference of two functions in `L^2_c(S)` lies in `L^2_c(S)`. -/
theorem sub {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsL2CompactSupportOn S f) (hg : IsL2CompactSupportOn S g) :
    IsL2CompactSupportOn S (f - g) := by
  refine ⟨hf.memLp.sub hg.memLp, hf.hasCompactSupport.sub hg.hasCompactSupport, fun x hx ↦ ?_⟩
  rw [Function.mem_support, Pi.sub_apply] at hx
  by_cases hfx : f x = 0
  · exact hg.support_subset (Function.mem_support.mpr (by simpa [hfx] using hx))
  · exact hf.support_subset (Function.mem_support.mpr hfx)

/-- Reflection `x ↦ f (reflectLast hn x)` maps `L^2_c(S)` to `L^2_c(reflectLast hn ⁻¹' S)`. -/
theorem reflect {n : ℕ} (hn : 1 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    IsL2CompactSupportOn (reflectLast hn ⁻¹' S) (fun x ↦ f (reflectLast hn x)) :=
  ⟨hf.memLp.comp_measurePreserving (measurePreserving_reflectLast hn),
    hf.hasCompactSupport.comp_isClosedEmbedding (reflectLast hn).toHomeomorph.isClosedEmbedding,
    fun _ hx ↦ hf.support_subset (Function.mem_support.mpr (Function.mem_support.mp hx))⟩

end IsL2CompactSupportOn

/-! ### 3. Partial Fourier transform and Plancherel uniqueness bridge -/

/-- Unnormalized partial Fourier transform of `f : ℝ^n → ℝ` in the first `n - 1` variables at
frequency `ξ` and slice height `ω`. -/
def partialFourierSlice {n : ℕ} (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
    Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (f (snocVec hn y ω) : ℂ)

/-- Definitional unfolding of `partialFourierSlice`. -/
theorem partialFourierSlice_def {n : ℕ} (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    partialFourierSlice hn f ξ ω =
      ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (f (snocVec hn y ω) : ℂ) := by rfl

private theorem norm_exp_neg_inner_mul_I {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (y ξ : E) :
    ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I))‖ = 1 := by
  rw [← neg_mul, show -(⟪y, ξ⟫_ℝ : ℂ) = ((-⟪y, ξ⟫_ℝ : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-⟪y, ξ⟫_ℝ)

private theorem bochnerFourier_snocVec_eq {n : ℕ} (hn : 1 ≤ n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) (ω : ℝ) :
    MeasureTheory.bochnerFourier (fun y ↦ (f (snocVec hn y ω) : ℂ)) ξ =
      ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1))) : ℝ) / 2) : ℝ) •
        partialFourierSlice hn f ξ ω := by
  rw [MeasureTheory.bochnerFourier_def, partialFourierSlice_def]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [smul_eq_mul, neg_mul]

/-- If `f ∈ L^2_c(S)`, then almost every horizontal slice `y ↦ f (snocVec hn y ω)` belongs to
both `L^1(ℝ^{n-1})` and `L^2(ℝ^{n-1})`. -/
theorem integrable_slice_ae {n : ℕ} (hn : 1 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f) :
    ∀ᵐ ω ∂volume,
      Integrable (fun y ↦ f (snocVec hn y ω)) volume ∧
        MemLp (fun y ↦ f (snocVec hn y ω)) 2 volume := by
  have hmp := measurePreserving_splitLastCLE_symm hn
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ f (snocVec hn p.1 p.2))
      (volume.prod volume) := by
    have h := hmp.integrable_comp_of_integrable hf.integrable
    rw [Function.comp_def] at h
    simp_rw [splitLastCLE_symm_apply] at h
    exact h
  have h2mem : MemLp (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ f (snocVec hn p.1 p.2))
      2 (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) := by
    have h := hf.memLp.comp_measurePreserving hmp
    rw [Function.comp_def] at h
    simp_rw [splitLastCLE_symm_apply] at h
    exact h
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      (f (snocVec hn p.1 p.2)) ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq h2mem.aestronglyMeasurable).mp h2mem
  filter_upwards [h1.prod_left_ae, h2.prod_left_ae] with ω hω1 hω2
  refine ⟨hω1, (memLp_two_iff_integrable_sq hω1.aestronglyMeasurable).mpr hω2⟩

/-- Continuity of `ξ ↦ partialFourierSlice hn f ξ ω` whenever the slice at `ω` is integrable. -/
theorem continuous_partialFourierSlice_of_integrable {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ω : ℝ}
    (hω : Integrable (fun y ↦ f (snocVec hn y ω)) volume) :
    Continuous (fun ξ ↦ partialFourierSlice hn f ξ ω) := by
  rw [show (fun ξ ↦ partialFourierSlice hn f ξ ω) = fun ξ ↦
      ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
        Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (f (snocVec hn y ω) : ℂ) by
    funext ξ; exact partialFourierSlice_def hn f ξ ω]
  refine continuous_of_dominated (F := fun ξ y ↦
      Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (f (snocVec hn y ω) : ℂ))
    (bound := fun y ↦ ‖f (snocVec hn y ω)‖) ?_ ?_ hω.norm (.of_forall fun _ ↦ by fun_prop)
  · intro ξ
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hω.aestronglyMeasurable)
  · intro _
    exact .of_forall fun y ↦ by rw [norm_mul, norm_exp_neg_inner_mul_I, one_mul, Complex.norm_real]

/-- If `f ∈ L^2_c(S)`, then `ω ↦ partialFourierSlice hn f ξ ω` is in `L^2(ℝ; ℂ)`. -/
theorem memLp_partialFourierSlice {n : ℕ} (hn : 1 ≤ n) {S : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn S f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    MemLp (fun ω ↦ partialFourierSlice hn f ξ ω) 2 volume := by
  obtain ⟨R, _, hsub⟩ := hf.exists_closedBall_support
  let B : Set (EuclideanSpace ℝ (Fin (n - 1))) := Metric.closedBall 0 R
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hBfin : volume B ≠ ⊤ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) R).measure_lt_top.ne
  have hmp := measurePreserving_splitLastCLE_symm hn
  have h1prod : Integrable (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      Complex.exp (-((⟪p.1, ξ⟫_ℝ : ℂ) * Complex.I)) * (f (snocVec hn p.1 p.2) : ℂ))
      (volume.prod volume) := by
    have hfprod : Integrable (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
        f (snocVec hn p.1 p.2)) (volume.prod volume) := by
      have h := hmp.integrable_comp_of_integrable hf.integrable
      rw [Function.comp_def] at h; simp_rw [splitLastCLE_symm_apply] at h; exact h
    refine Integrable.mono' hfprod.norm ?_ (.of_forall fun p ↦ by
      rw [norm_mul, norm_exp_neg_inner_mul_I, one_mul, Complex.norm_real])
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hfprod.aestronglyMeasurable)
  have hslice_int : Integrable (fun ω ↦ partialFourierSlice hn f ξ ω) volume := by
    simpa [partialFourierSlice_def] using h1prod.integral_prod_right
  have h2mem : MemLp (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ f (snocVec hn p.1 p.2))
      2 (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)) := by
    have h := hf.memLp.comp_measurePreserving hmp
    rw [Function.comp_def] at h; simp_rw [splitLastCLE_symm_apply] at h; exact h
  have h2prod : Integrable (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      (f (snocVec hn p.1 p.2)) ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq h2mem.aestronglyMeasurable).mp h2mem
  have h2int : Integrable (fun ω ↦ volume.real B *
      ∫ y : EuclideanSpace ℝ (Fin (n - 1)), (f (snocVec hn y ω)) ^ 2) volume :=
    h2prod.integral_prod_right.const_mul (volume.real B)
  have hBmem : MemLp (B.indicator (fun _ ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hBm.nullMeasurableSet (1 : ℝ) (Or.inr hBfin)
  have hBsq : ∫ y : EuclideanSpace ℝ (Fin (n - 1)), (B.indicator (fun _ ↦ (1 : ℝ)) y) ^ 2 =
      volume.real B := by
    have hind : (fun y : EuclideanSpace ℝ (Fin (n - 1)) ↦ (B.indicator (fun _ ↦ (1 : ℝ)) y) ^ 2) =
        B.indicator (fun _ ↦ (1 : ℝ)) := by ext y; by_cases hy : y ∈ B <;> simp [hy]
    rw [hind, show B.indicator (fun _ ↦ (1 : ℝ)) = B.indicator 1 from rfl,
      integral_indicator_one hBm]
  have hbound : ∀ᵐ ω ∂volume, ‖partialFourierSlice hn f ξ ω‖ ^ 2 ≤
      volume.real B * ∫ y : EuclideanSpace ℝ (Fin (n - 1)), (f (snocVec hn y ω)) ^ 2 := by
    filter_upwards [integrable_slice_ae hn hf] with ω ⟨_, hω2⟩
    have hvanish : ∀ y : EuclideanSpace ℝ (Fin (n - 1)), y ∉ B → f (snocVec hn y ω) = 0 := by
      intro y hy; by_contra hne
      have hmem := hsub (Function.mem_support.mpr hne)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem hy
      exact hy ((norm_le_norm_snocVec hn y ω).trans hmem)
    have hle1 : ‖partialFourierSlice hn f ξ ω‖ ≤
        ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
          B.indicator (fun _ ↦ (1 : ℝ)) y * |f (snocVec hn y ω)| := by
      calc ‖partialFourierSlice hn f ξ ω‖
          ≤ ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
              ‖Complex.exp (-((⟪y, ξ⟫_ℝ : ℂ) * Complex.I)) * (f (snocVec hn y ω) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ y : EuclideanSpace ℝ (Fin (n - 1)),
              B.indicator (fun _ ↦ (1 : ℝ)) y * |f (snocVec hn y ω)| := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [norm_mul, norm_exp_neg_inner_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            by_cases hy : y ∈ B
            · simp [hy]
            · simp [hy, hvanish y hy]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hBmem
      (by simpa only [Real.norm_eq_abs] using hω2.norm)
    rw [hBsq] at hcs; simp only [sq_abs] at hcs
    exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans hcs
  have hsq_int : Integrable (fun ω ↦ ‖partialFourierSlice hn f ξ ω‖ ^ 2) volume := by
    refine Integrable.mono' h2int (hslice_int.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hbound] with ω hω
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hω
  exact (memLp_two_iff_integrable_sq_norm hslice_int.aestronglyMeasurable).mpr hsq_int

/-- For fixed `ξ`, `ω ↦ (partialFourierSlice hn f ξ ω).re` lies in `L^2([a, b])`. -/
theorem memLp_partialFourierSlice_re {n : ℕ} (hn : 1 ≤ n) (a b : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet hn a b) f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    MemLp (fun ω ↦ (partialFourierSlice hn f ξ ω).re) 2 (volume.restrict (Icc a b)) := by
  have h := memLp_partialFourierSlice hn hf ξ
  refine (MemLp.mono h (Complex.continuous_re.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (partialFourierSlice hn f ξ ω)))
    |>.restrict (Icc a b)

/-- For fixed `ξ`, `ω ↦ (partialFourierSlice hn f ξ ω).im` lies in `L^2([a, b])`. -/
theorem memLp_partialFourierSlice_im {n : ℕ} (hn : 1 ≤ n) (a b : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet hn a b) f)
    (ξ : EuclideanSpace ℝ (Fin (n - 1))) :
    MemLp (fun ω ↦ (partialFourierSlice hn f ξ ω).im) 2 (volume.restrict (Icc a b)) := by
  have h := memLp_partialFourierSlice hn hf ξ
  refine (MemLp.mono h (Complex.continuous_im.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (partialFourierSlice hn f ξ ω)))
    |>.restrict (Icc a b)

/-- **Countable-dense Plancherel uniqueness bridge**: if `f ∈ L^2_c({a ≤ x_n ≤ b})` and for
every frequency `ξ` its partial Fourier transform vanishes for almost every `ω ∈ [a, b]`, then
`f = 0` almost everywhere on `ℝ^n`. -/
theorem ae_eq_zero_of_forall_partialFourierSlice_ae_eq_zero {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet hn a b) f)
    (hvan : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)),
      ∀ᵐ ω ∂(volume.restrict (Icc a b)), partialFourierSlice hn f ξ ω = 0) :
    f =ᵐ[volume] 0 := by
  obtain ⟨D, hD_count, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin (n - 1)))
  have hD_ae : ∀ᵐ ω ∂(volume.restrict (Icc a b)),
      ∀ ξ ∈ D, partialFourierSlice hn f ξ ω = 0 :=
    (ae_ball_iff hD_count).mpr fun ξ _ ↦ hvan ξ
  have hslice_restrict : ∀ᵐ ω ∂(volume.restrict (Icc a b)),
      Integrable (fun y ↦ f (snocVec hn y ω)) volume ∧
        MemLp (fun y ↦ f (snocVec hn y ω)) 2 volume :=
    ae_restrict_of_ae (integrable_slice_ae hn hf)
  have hslice_zero_Icc : ∀ᵐ ω ∂(volume.restrict (Icc a b)),
      (fun y ↦ f (snocVec hn y ω)) =ᵐ[volume] 0 := by
    filter_upwards [hD_ae, hslice_restrict] with ω hωD ⟨hω1, hω2⟩
    have hcont : Continuous (fun ξ ↦ partialFourierSlice hn f ξ ω) :=
      continuous_partialFourierSlice_of_integrable hn hω1
    have hall : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)), partialFourierSlice hn f ξ ω = 0 :=
      fun ξ ↦ congrFun (hcont.ext_on hD_dense continuous_const hωD) ξ
    have hFzero : MeasureTheory.bochnerFourier (fun y ↦ (f (snocVec hn y ω) : ℂ)) = 0 := by
      ext ξ; rw [bochnerFourier_snocVec_eq, hall ξ, smul_zero, Pi.zero_apply]
    have h1c : Integrable (fun y ↦ (f (snocVec hn y ω) : ℂ)) volume := hω1.ofReal
    have h2c : MemLp (fun y ↦ (f (snocVec hn y ω) : ℂ)) 2 volume := hω2.ofReal
    have heLp : eLpNorm (fun y ↦ (f (snocVec hn y ω) : ℂ)) 2 volume = 0 := by
      rw [← h1c.eLpNorm_bochnerFourier_two_eq h2c, hFzero, eLpNorm_zero]
    exact ((eLpNorm_eq_zero_iff two_ne_zero).mp heLp).mono fun y hy ↦ Complex.ofReal_eq_zero.mp hy
  have hslice_zero : ∀ᵐ ω ∂volume, (fun y ↦ f (snocVec hn y ω)) =ᵐ[volume] 0 := by
    rw [ae_restrict_iff' measurableSet_Icc] at hslice_zero_Icc
    filter_upwards [hslice_zero_Icc] with ω hω
    by_cases hmem : ω ∈ Icc a b
    · exact hω hmem
    · refine .of_forall fun y ↦ ?_
      by_contra hne
      have hslab := hf.support_subset (Function.mem_support.mpr hne)
      rw [mem_slabSet_iff, lastCoord_snocVec] at hslab
      exact hmem hslab
  have hmp := measurePreserving_splitLastCLE_symm hn
  have hcomp_aesm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ f (snocVec hn p.1 p.2))
      (volume.prod volume) := by
    have h := hf.memLp.aestronglyMeasurable.comp_measurePreserving hmp
    rw [Function.comp_def] at h; simp_rw [splitLastCLE_symm_apply] at h; exact h
  have hlin : ∫⁻ p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ,
      ‖f (snocVec hn p.1 p.2)‖ₑ ∂(volume.prod volume) = 0 := by
    rw [lintegral_prod_symm _ hcomp_aesm.eNorm]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hslice_zero] with ω hω
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hω] with y hy
    simp [hy]
  have hnorm_zero : (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ ‖f (snocVec hn p.1 p.2)‖ₑ)
      =ᵐ[volume.prod volume] 0 :=
    (MeasureTheory.lintegral_eq_zero_iff' hcomp_aesm.eNorm).mp hlin
  have hprod_zero : (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ f (snocVec hn p.1 p.2))
      =ᵐ[volume] 0 := hnorm_zero.mono fun p hp ↦ by simpa using hp
  have hback := (measurePreserving_splitLastCLE hn).quasiMeasurePreserving.ae_eq_comp hprod_zero
  filter_upwards [hback] with x hx
  simpa [splitLastCLE_apply] using hx

/-- Real-and-imaginary-part variant of `ae_eq_zero_of_forall_partialFourierSlice_ae_eq_zero`. -/
theorem ae_eq_zero_of_forall_partialFourierSlice_re_im_ae_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {a b : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsL2CompactSupportOn (slabSet hn a b) f)
    (hre : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)),
      ∀ᵐ ω ∂(volume.restrict (Icc a b)), (partialFourierSlice hn f ξ ω).re = 0)
    (him : ∀ ξ : EuclideanSpace ℝ (Fin (n - 1)),
      ∀ᵐ ω ∂(volume.restrict (Icc a b)), (partialFourierSlice hn f ξ ω).im = 0) :
    f =ᵐ[volume] 0 :=
  ae_eq_zero_of_forall_partialFourierSlice_ae_eq_zero hn hf fun ξ ↦
    (hre ξ).mp ((him ξ).mono fun _ hωim hωre ↦ Complex.ext hωre hωim)

/-! ### 4. Section 4 Radon operators (`R_j`, `E_j`, `R`) -/

/-- Height parameterization `sqrt ((t + (-1)^(j + 1) r^2) / s)` of the ellipsoid (`j = 0`) and
hyperboloid (`j = 1`) surfaces. -/
def ellipsoidHyperboloidHeight (j : ℕ) (s t r : ℝ) : ℝ :=
  Real.sqrt ((t + (-1 : ℝ) ^ (j + 1) * r ^ 2) / s)

/-- Definitional unfolding of `ellipsoidHyperboloidHeight`. -/
theorem ellipsoidHyperboloidHeight_def (j : ℕ) (s t r : ℝ) :
    ellipsoidHyperboloidHeight j s t r =
      Real.sqrt ((t + (-1 : ℝ) ^ (j + 1) * r ^ 2) / s) := by rfl

/-- Surface-measure Jacobian weight
`sqrt (t + (1 / s + (-1)^(j + 1)) r^2) / sqrt (t + (-1)^(j + 1) r^2)`. -/
def ellipsoidHyperboloidWeight (j : ℕ) (s t r : ℝ) : ℝ :=
  Real.sqrt (t + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2) /
    Real.sqrt (t + (-1 : ℝ) ^ (j + 1) * r ^ 2)

/-- Definitional unfolding of `ellipsoidHyperboloidWeight`. -/
theorem ellipsoidHyperboloidWeight_def (j : ℕ) (s t r : ℝ) :
    ellipsoidHyperboloidWeight j s t r =
      Real.sqrt (t + (1 / s + (-1 : ℝ) ^ (j + 1)) * r ^ 2) /
        Real.sqrt (t + (-1 : ℝ) ^ (j + 1) * r ^ 2) := by rfl

/-- Planar `x_1`-integration domain `Ω_j`: `[-√t, √t]` for `j = 0` and `ℝ` otherwise. -/
def radonEllipsoidDomain (j : ℕ) (t : ℝ) : Set ℝ :=
  if j = 0 then Icc (-Real.sqrt t) (Real.sqrt t) else univ

/-- Definitional unfolding of `radonEllipsoidDomain`. -/
theorem radonEllipsoidDomain_def (j : ℕ) (t : ℝ) :
    radonEllipsoidDomain j t = if j = 0 then Icc (-Real.sqrt t) (Real.sqrt t) else univ := by rfl

/-- Simplification of `radonEllipsoidDomain 0 t`. -/
@[simp, grind =]
theorem radonEllipsoidDomain_zero (t : ℝ) :
    radonEllipsoidDomain 0 t = Icc (-Real.sqrt t) (Real.sqrt t) := by rfl

/-- Simplification of `radonEllipsoidDomain 1 t`. -/
@[simp, grind =]
theorem radonEllipsoidDomain_one (t : ℝ) : radonEllipsoidDomain 1 t = univ := by
  simp [radonEllipsoidDomain_def]

/-- `radonEllipsoidDomain j t` is Borel measurable. -/
theorem measurableSet_radonEllipsoidDomain (j : ℕ) (t : ℝ) :
    MeasurableSet (radonEllipsoidDomain j t) := by
  rw [radonEllipsoidDomain_def]
  split_ifs <;> [exact measurableSet_Icc; exact MeasurableSet.univ]

/-- Radial integration domain `Ω_j^+`: `[0, √t]` for `j = 0` and `[0, ∞)` otherwise. -/
def radonEllipsoidRadiusDomain (j : ℕ) (t : ℝ) : Set ℝ :=
  if j = 0 then Icc 0 (Real.sqrt t) else Ici 0

/-- Definitional unfolding of `radonEllipsoidRadiusDomain`. -/
theorem radonEllipsoidRadiusDomain_def (j : ℕ) (t : ℝ) :
    radonEllipsoidRadiusDomain j t = if j = 0 then Icc 0 (Real.sqrt t) else Ici 0 := by rfl

/-- Simplification of `radonEllipsoidRadiusDomain 0 t`. -/
@[simp, grind =]
theorem radonEllipsoidRadiusDomain_zero (t : ℝ) :
    radonEllipsoidRadiusDomain 0 t = Icc 0 (Real.sqrt t) := by rfl

/-- Simplification of `radonEllipsoidRadiusDomain 1 t`. -/
@[simp, grind =]
theorem radonEllipsoidRadiusDomain_one (t : ℝ) : radonEllipsoidRadiusDomain 1 t = Ici 0 := by
  simp [radonEllipsoidRadiusDomain_def]

/-- `radonEllipsoidRadiusDomain j t` is Borel measurable. -/
theorem measurableSet_radonEllipsoidRadiusDomain (j : ℕ) (t : ℝ) :
    MeasurableSet (radonEllipsoidRadiusDomain j t) := by
  rw [radonEllipsoidRadiusDomain_def]
  split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ici]

/-- The translation-invariant ellipsoid (`j = 0`) and hyperboloid (`j = 1`) Radon transform
`\mathcal{R}_j f (t, y)` in `ℝ^n` (`2 ≤ n`). -/
def radonEllipsoidHyperboloid {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  if n = 2 then
    ∫ x₁ in radonEllipsoidDomain j t, ellipsoidHyperboloidWeight j s t x₁ *
      f (snocVec (by omega) (y + WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ x₁))
        (ellipsoidHyperboloidHeight j s t x₁))
  else
    ∫ r in radonEllipsoidRadiusDomain j t, r ^ (n - 2) *
      ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        ellipsoidHyperboloidWeight j s t r *
          f (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
            (ellipsoidHyperboloidHeight j s t r)) ∂(volume.toSphere)

/-- Definitional unfolding of `radonEllipsoidHyperboloid`. -/
theorem radonEllipsoidHyperboloid_def {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    radonEllipsoidHyperboloid hn j s f t y =
      if n = 2 then
        ∫ x₁ in radonEllipsoidDomain j t, ellipsoidHyperboloidWeight j s t x₁ *
          f (snocVec (by omega) (y + WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ x₁))
            (ellipsoidHyperboloidHeight j s t x₁))
      else
        ∫ r in radonEllipsoidRadiusDomain j t, r ^ (n - 2) *
          ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
            ellipsoidHyperboloidWeight j s t r *
              f (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
                (ellipsoidHyperboloidHeight j s t r)) ∂(volume.toSphere) := by rfl

/-- Evaluation formula for `radonEllipsoidHyperboloid` in dimension `n = 2`. -/
@[simp]
theorem radonEllipsoidHyperboloid_two (j : ℕ) (s : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    radonEllipsoidHyperboloid (le_refl 2) j s f t y =
      ∫ x₁ in radonEllipsoidDomain j t, ellipsoidHyperboloidWeight j s t x₁ *
        f (snocVec (by omega) (y + finOneEquivReal.symm x₁)
          (ellipsoidHyperboloidHeight j s t x₁)) := by
  rw [radonEllipsoidHyperboloid_def]; simp [finOneEquivReal_symm_def]

/-- Evaluation formula for `radonEllipsoidHyperboloid` in dimensions `3 ≤ n`. -/
@[simp]
theorem radonEllipsoidHyperboloid_of_three_le {n : ℕ} (hn : 3 ≤ n) (j : ℕ) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    radonEllipsoidHyperboloid (by omega) j s f t y =
      ∫ r in radonEllipsoidRadiusDomain j t, r ^ (n - 2) *
        ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
          ellipsoidHyperboloidWeight j s t r *
            f (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
              (ellipsoidHyperboloidHeight j s t r)) ∂(volume.toSphere) := by
  rw [radonEllipsoidHyperboloid_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- The two-sided ellipsoid/hyperboloid Radon transform `\mathcal{E}_j f (t, y)`, summing the
integrals over the upper surface (`+ height`) and its reflection across `{x_n = 0}` (`- height`). -/
def twoSidedRadon {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  if n = 2 then
    (∫ x₁ in radonEllipsoidDomain j t, ellipsoidHyperboloidWeight j s t x₁ *
      f (snocVec (by omega) (y + WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ x₁))
        (ellipsoidHyperboloidHeight j s t x₁))) +
    (∫ x₁ in radonEllipsoidDomain j t, ellipsoidHyperboloidWeight j s t x₁ *
      f (snocVec (by omega) (y + WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ x₁))
        (-(ellipsoidHyperboloidHeight j s t x₁))))
  else
    (∫ r in radonEllipsoidRadiusDomain j t, r ^ (n - 2) *
      ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        ellipsoidHyperboloidWeight j s t r *
          f (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
            (ellipsoidHyperboloidHeight j s t r)) ∂(volume.toSphere)) +
    (∫ r in radonEllipsoidRadiusDomain j t, r ^ (n - 2) *
      ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
        ellipsoidHyperboloidWeight j s t r *
          f (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
            (-(ellipsoidHyperboloidHeight j s t r))) ∂(volume.toSphere))

/-- Definitional unfolding of `twoSidedRadon`. -/
theorem twoSidedRadon_def {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    twoSidedRadon hn j s f t y =
      if n = 2 then
        (∫ x₁ in radonEllipsoidDomain j t, ellipsoidHyperboloidWeight j s t x₁ *
          f (snocVec (by omega) (y + WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ x₁))
            (ellipsoidHyperboloidHeight j s t x₁))) +
        (∫ x₁ in radonEllipsoidDomain j t, ellipsoidHyperboloidWeight j s t x₁ *
          f (snocVec (by omega) (y + WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ x₁))
            (-(ellipsoidHyperboloidHeight j s t x₁))))
      else
        (∫ r in radonEllipsoidRadiusDomain j t, r ^ (n - 2) *
          ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
            ellipsoidHyperboloidWeight j s t r *
              f (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
                (ellipsoidHyperboloidHeight j s t r)) ∂(volume.toSphere)) +
        (∫ r in radonEllipsoidRadiusDomain j t, r ^ (n - 2) *
          ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1,
            ellipsoidHyperboloidWeight j s t r *
              f (snocVec (by omega) (r • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y)
                (-(ellipsoidHyperboloidHeight j s t r))) ∂(volume.toSphere)) := by rfl

/-- Decomposition of the two-sided transform `\mathcal{E}_j` into `\mathcal{R}_j f` plus
`\mathcal{R}_j (f ∘ reflectLast)`. -/
theorem twoSidedRadon_eq_radon_add_reflect {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (s : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    twoSidedRadon hn j s f t y =
      radonEllipsoidHyperboloid hn j s f t y +
        radonEllipsoidHyperboloid hn j s (fun x ↦ f (reflectLast (by omega) x)) t y := by
  rw [twoSidedRadon_def, radonEllipsoidHyperboloid_def, radonEllipsoidHyperboloid_def]
  split_ifs <;> simp only [reflectLast_snocVec]

/-- The generalized translation-invariant Radon transform `\mathcal{R} f (p, y)`
(`\label{gen_radon}`, Section 4.2 of `arXiv:2306.08180v1`) for `2 ≤ n`. -/
def generalizedRadon {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (r : ℝ × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  if n = 2 then
    ∑ Θ ∈ ({(-1 : ℝ), 1} : Finset ℝ), ∫ ω in Icc a p,
      Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) *
        f (snocVec (by omega) (y + WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ Θ * r (p, ω))) ω)
  else
    ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, (∫ ω in Icc a p,
      Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) * (r (p, ω)) ^ (n - 2) *
        f (snocVec (by omega) (r (p, ω) • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y) ω))
      ∂(volume.toSphere)

/-- Definitional unfolding of `generalizedRadon`. -/
theorem generalizedRadon_def {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (r : ℝ × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    generalizedRadon hn a r f p y =
      if n = 2 then
        ∑ Θ ∈ ({(-1 : ℝ), 1} : Finset ℝ), ∫ ω in Icc a p,
          Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) *
            f (snocVec (by omega)
              (y + WithLp.toLp 2 (fun _ : Fin (n - 1) ↦ Θ * r (p, ω))) ω)
      else
        ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, (∫ ω in Icc a p,
          Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) * (r (p, ω)) ^ (n - 2) *
            f (snocVec (by omega) (r (p, ω) • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y) ω))
          ∂(volume.toSphere) := by rfl

/-- Evaluation formula for `generalizedRadon` in dimension `n = 2`. -/
@[simp]
theorem generalizedRadon_two (a : ℝ) (r : ℝ × ℝ → ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    generalizedRadon (le_refl 2) a r f p y =
      ∑ Θ ∈ ({(-1 : ℝ), 1} : Finset ℝ), ∫ ω in Icc a p,
        Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) *
          f (snocVec (by omega) (y + finOneEquivReal.symm (Θ * r (p, ω))) ω) := by
  rw [generalizedRadon_def]; simp [finOneEquivReal_symm_def]

/-- Evaluation formula for `generalizedRadon` in dimensions `3 ≤ n`. -/
@[simp]
theorem generalizedRadon_of_three_le {n : ℕ} (hn : 3 ≤ n) (a : ℝ) (r : ℝ × ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) (y : EuclideanSpace ℝ (Fin (n - 1))) :
    generalizedRadon (by omega) a r f p y =
      ∫ Θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - 1))) 1, (∫ ω in Icc a p,
        Real.sqrt (1 + (deriv (fun u ↦ r (p, u)) ω) ^ 2) * (r (p, ω)) ^ (n - 2) *
          f (snocVec (by omega) (r (p, ω) • (Θ : EuclideanSpace ℝ (Fin (n - 1))) + y) ω))
        ∂(volume.toSphere) := by
  rw [generalizedRadon_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

end Papers.arxiv_2306_08180

end
end
