module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Paulina Sepulveda-Salas, Maciej
   Paszyński, "Solver algorithm for stabilized space-time formulation of advection-dominated
   diffusion problem", arXiv:2306.16514, https://arxiv.org/abs/2306.16514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2306_16514.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Separable Space-Time Mass Matrix Kronecker Factorization and Quadratic B-Spline Instantiation

This module formalizes Section 5, Step 1 of `arXiv:2306.16514` (*Solver algorithm for stabilized
space-time formulation of advection-dominated diffusion problem*, `\eqref{eq:matrices}` and
`\label{Sec:Isogeometric}`):

1. **Separable space-time basis functions and Fubini factorization**: defines
   `tensorSpaceTimeFun bx by_ bt (i, j, k) p = bx i (p 0) * by_ j (p 1) * bt k (p 2)` on
   `SpaceTimePoint`, bridges it to `BSpline.tensorBasis` and `BSpline.piTensorBasis`, defines
   the rectangular open space-time box `rectSpaceTimeDomain ax bx ay by_ T`, and proves via
   Fubini's theorem (`MeasureTheory.setIntegral_prod_mul`) across the volume-preserving
   equivalence `SpaceTimePoint ≃ᵐ (ℝ × ℝ) × ℝ` that 3D space-time `L²` inner products factor into
   products of 1D `L²` inner products.
2. **Kronecker product factorization `M = (M_x ⊗ₖ M_y) ⊗ₖ M_t` and inverse
   `M⁻¹ = (M_x⁻¹ ⊗ₖ M_y⁻¹) ⊗ₖ M_t⁻¹`**: defines 1D interval mass matrices `intervalMassMatrix`,
   proves that the reindexed space-time Galerkin mass matrix `massMatrix e` equals
   `(M_x ⊗ₖ M_y) ⊗ₖ M_t`, proves `kronecker3_isUnit_and_inv` for invertible square factors, and
   derives the Kronecker inverse factorization of `massMatrix e`.
3. **Concrete quadratic B-spline (`p = 2`) instantiation on `(0, 1)³`**: constructs the 27
   quadratic B-spline basis functions in `W1p volume (rectSpaceTimeDomain 0 1 0 1 1) 2` from
   `BSpline.zBasis (BSpline.bezierKnotVector 0 1) 2`, proves positive definiteness and
   invertibility of the 1D quadratic B-spline mass matrix, and instantiates the Kronecker mass
   and inverse mass factorizations.

## Source correspondence

* `camwa.tex` (`arXiv:2306.16514`):
  * Section 4 (`\eqref{eq:matrices}`): separable space-time mass matrix entries
    `M_{ijk,lmn} = (B^x_i B^y_j B^t_k, B^x_l B^y_m B^t_n)_{L^2}`.
  * Section 5 (`\label{Sec:Isogeometric}`, Step 1): Kronecker product factorization
    `M = M_x ⊗ M_y ⊗ M_t` and `M⁻¹ = M_x⁻¹ ⊗ M_y⁻¹ ⊗ M_t⁻¹` on tensor-product B-spline grids.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16514

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Kronecker Matrix

/-! ### 1. Separable Space-Time Basis Functions and Rectangular Domains -/

/-- Separable 3D space-time tensor-product function
`Φ_{i,j,k}(x, y, t) = bx i x * by_ j y * bt k t` on `SpaceTimePoint`. -/
def tensorSpaceTimeFun {ιx ιy ιt : Type*} (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ)
    (bt : ιt → ℝ → ℝ) (i : ιx × ιy × ιt) (p : SpaceTimePoint) : ℝ :=
  bx i.1 (p 0) * by_ i.2.1 (p 1) * bt i.2.2 (p 2)

/-- Definitional formula for `tensorSpaceTimeFun`. -/
theorem tensorSpaceTimeFun_def {ιx ιy ιt : Type*} (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ)
    (bt : ιt → ℝ → ℝ) :
    tensorSpaceTimeFun bx by_ bt = fun i p ↦ bx i.1 (p 0) * by_ i.2.1 (p 1) * bt i.2.2 (p 2) := by
  unfold tensorSpaceTimeFun; rfl

/-- Pointwise evaluation of `tensorSpaceTimeFun`. -/
@[simp, grind =]
theorem tensorSpaceTimeFun_apply {ιx ιy ιt : Type*} (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ)
    (bt : ιt → ℝ → ℝ) (i : ιx × ιy × ιt) (p : SpaceTimePoint) :
    tensorSpaceTimeFun bx by_ bt i p = bx i.1 (p 0) * by_ i.2.1 (p 1) * bt i.2.2 (p 2) := by
  unfold tensorSpaceTimeFun; rfl

/-- Bridge between `tensorSpaceTimeFun` and iterated `BSpline.tensorBasis`. -/
theorem tensorSpaceTimeFun_eq_tensorBasis {ιx ιy ιt : Type*} (bx : ιx → ℝ → ℝ)
    (by_ : ιy → ℝ → ℝ) (bt : ιt → ℝ → ℝ) (i : ιx) (j : ιy) (k : ιt) (p : SpaceTimePoint) :
    tensorSpaceTimeFun bx by_ bt (i, j, k) p =
      BSpline.tensorBasis (BSpline.tensorBasis bx by_) bt ((i, j), k) ((p 0, p 1), p 2) := by
  unfold tensorSpaceTimeFun; rfl

/-- Bridge between `tensorSpaceTimeFun` and 3-factor `BSpline.piTensorBasis`. -/
theorem tensorSpaceTimeFun_eq_piTensorBasis {ι : Fin 3 → Type*}
    (b : ∀ d : Fin 3, ι d → ℝ → ℝ) (i : ∀ d : Fin 3, ι d) (p : SpaceTimePoint) :
    tensorSpaceTimeFun (b 0) (b 1) (b 2) (i 0, i 1, i 2) p =
      BSpline.piTensorBasis b i (WithLp.ofLp p) := by
  simp only [tensorSpaceTimeFun_apply, BSpline.piTensorBasis_apply, Fin.prod_univ_three]

/-- Open rectangular space-time box `(ax, bx) × (ay, by_) × (0, T) ⊆ SpaceTimePoint`. -/
def rectSpaceTimeDomain (ax bx ay by_ T : ℝ) : Opens SpaceTimePoint where
  carrier := {p : SpaceTimePoint | ax < p 0 ∧ p 0 < bx ∧ ay < p 1 ∧ p 1 < by_ ∧ 0 < p 2 ∧ p 2 < T}
  is_open' := by
    have hEq : {p : SpaceTimePoint |
        ax < p 0 ∧ p 0 < bx ∧ ay < p 1 ∧ p 1 < by_ ∧ 0 < p 2 ∧ p 2 < T} =
        ((EuclideanSpace.proj (𝕜 := ℝ) 0) ⁻¹' Set.Ioo ax bx) ∩
          (((EuclideanSpace.proj (𝕜 := ℝ) 1) ⁻¹' Set.Ioo ay by_) ∩
            ((EuclideanSpace.proj (𝕜 := ℝ) 2) ⁻¹' Set.Ioo 0 T)) := by
      ext p; simp [Set.mem_Ioo, and_assoc]
    rw [hEq]
    exact (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous))

/-- Membership in `rectSpaceTimeDomain ax bx ay by_ T`. -/
@[simp, grind =]
theorem mem_rectSpaceTimeDomain_iff {ax bx ay by_ T : ℝ} {p : SpaceTimePoint} :
    p ∈ rectSpaceTimeDomain ax bx ay by_ T ↔
      ax < p 0 ∧ p 0 < bx ∧ ay < p 1 ∧ p 1 < by_ ∧ 0 < p 2 ∧ p 2 < T :=
  Iff.rfl

/-- Boundedness of `rectSpaceTimeDomain ax bx ay by_ T`. -/
theorem isBounded_rectSpaceTimeDomain (ax bx ay by_ T : ℝ) :
    Bornology.IsBounded (rectSpaceTimeDomain ax bx ay by_ T : Set SpaceTimePoint) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : SpaceTimePoint)]
  let R : ℝ := max |ax| |bx| + max |ay| |by_| + max 0 |T| + 1
  refine ⟨R, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hp' := mem_rectSpaceTimeDomain_iff.mp hp
  have h0 : |p 0| ≤ max |ax| |bx| := abs_le.mpr
    ⟨by linarith [neg_abs_le ax, le_max_left |ax| |bx|],
     hp'.2.1.le.trans ((le_abs_self bx).trans (le_max_right _ _))⟩
  have h1 : |p 1| ≤ max |ay| |by_| := abs_le.mpr
    ⟨by linarith [neg_abs_le ay, le_max_left |ay| |by_|],
     hp'.2.2.2.1.le.trans ((le_abs_self by_).trans (le_max_right _ _))⟩
  have h2 : |p 2| ≤ max 0 |T| := abs_le.mpr
    ⟨by linarith [le_max_left (0 : ℝ) |T|],
     hp'.2.2.2.2.2.le.trans ((le_abs_self T).trans (le_max_right _ _))⟩
  have hnorm_sq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hsq_le : ‖p‖ ^ 2 ≤ R ^ 2 := by
    have h0' : (p 0) ^ 2 ≤ (max |ax| |bx|) ^ 2 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
    have h1' : (p 1) ^ 2 ≤ (max |ay| |by_|) ^ 2 := by nlinarith [sq_abs (p 1), abs_nonneg (p 1)]
    have h2' : (p 2) ^ 2 ≤ (max 0 |T|) ^ 2 := by nlinarith [sq_abs (p 2), abs_nonneg (p 2)]
    have ha : 0 ≤ max |ax| |bx| := le_trans (abs_nonneg ax) (le_max_left _ _)
    have hb : 0 ≤ max |ay| |by_| := le_trans (abs_nonneg ay) (le_max_left _ _)
    have hc : 0 ≤ max 0 |T| := le_max_left _ _
    dsimp [R]; nlinarith
  exact le_of_sq_le_sq hsq_le (by
    have ha : 0 ≤ max |ax| |bx| := le_trans (abs_nonneg ax) (le_max_left _ _)
    have hb : 0 ≤ max |ay| |by_| := le_trans (abs_nonneg ay) (le_max_left _ _)
    have hc : 0 ≤ max 0 |T| := le_max_left _ _
    dsimp [R]; linarith)

/-- Canonical measurable equivalence `SpaceTimePoint ≃ᵐ (ℝ × ℝ) × ℝ` mapping
`p ↦ ((p 0, p 1), p 2)`. -/
def spaceTimeToProd3Equiv : SpaceTimePoint ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ))).trans
      MeasurableEquiv.prodComm)

@[simp, grind =]
theorem spaceTimeToProd3Equiv_apply (p : SpaceTimePoint) :
    spaceTimeToProd3Equiv p = ((p 0, p 1), p 2) := by
  unfold spaceTimeToProd3Equiv; rfl

@[simp, grind =]
theorem spaceTimeToProd3Equiv_symm_apply (z : (ℝ × ℝ) × ℝ) :
    spaceTimeToProd3Equiv.symm z = WithLp.toLp 2 ![z.1.1, z.1.2, z.2] := by
  ext i; fin_cases i <;> rfl

/-- `spaceTimeToProd3Equiv` preserves Lebesgue volume. -/
theorem volumePreserving_spaceTimeToProd3Equiv :
    MeasurePreserving spaceTimeToProd3Equiv := by
  refine ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 2)).trans ?_
  refine ((MeasurePreserving.id (μ := (volume : Measure ℝ))).prod
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ (volume : Measure ℝ)))).trans ?_
  have hswap : ⇑(MeasurableEquiv.prodComm : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ) = Prod.swap := rfl
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, hswap]
  exact Measure.measurePreserving_swap

/-- **Fubini 3D-to-1D `L²` inner product factorization**: on
`rectSpaceTimeDomain ax bx_hi ay by_hi T`, the `L²` inner product of two separable functions
factors as the product of the three 1D `L²` inner products over `(ax, bx_hi)`, `(ay, by_hi)`,
and `(0, T)`. -/
theorem integral_rectSpaceTimeDomain_tensorSpaceTimeFun_mul {ιx ιy ιt : Type*}
    (bx : ιx → ℝ → ℝ) (by_ : ιy → ℝ → ℝ) (bt : ιt → ℝ → ℝ)
    (ax bx_hi ay by_hi T : ℝ) (i l : ιx) (j m : ιy) (k n : ιt) :
    ∫ p in (rectSpaceTimeDomain ax bx_hi ay by_hi T : Set SpaceTimePoint),
        tensorSpaceTimeFun bx by_ bt (i, j, k) p *
          tensorSpaceTimeFun bx by_ bt (l, m, n) p =
      (∫ x in Set.Ioo ax bx_hi, bx i x * bx l x) *
        (∫ y in Set.Ioo ay by_hi, by_ j y * by_ m y) *
        (∫ t in Set.Ioo 0 T, bt k t * bt n t) := by
  let S : Set ((ℝ × ℝ) × ℝ) := (Set.Ioo ax bx_hi ×ˢ Set.Ioo ay by_hi) ×ˢ Set.Ioo 0 T
  have hpre : spaceTimeToProd3Equiv ⁻¹' S =
      (rectSpaceTimeDomain ax bx_hi ay by_hi T : Set SpaceTimePoint) := by
    ext p
    simp only [S, Set.mem_preimage, spaceTimeToProd3Equiv_apply, Set.mem_prod, Set.mem_Ioo,
      SetLike.mem_coe, mem_rectSpaceTimeDomain_iff]
    tauto
  let g : (ℝ × ℝ) × ℝ → ℝ := fun z ↦
    ((bx i z.1.1 * bx l z.1.1) * (by_ j z.1.2 * by_ m z.1.2)) * (bt k z.2 * bt n z.2)
  have hcomp : (fun p : SpaceTimePoint ↦
      tensorSpaceTimeFun bx by_ bt (i, j, k) p * tensorSpaceTimeFun bx by_ bt (l, m, n) p) =
      g ∘ spaceTimeToProd3Equiv := by
    ext p
    simp only [g, Function.comp_apply, spaceTimeToProd3Equiv_apply, tensorSpaceTimeFun_apply]
    ring
  rw [← hpre, hcomp]
  have hmeas : MeasurableEmbedding spaceTimeToProd3Equiv :=
    spaceTimeToProd3Equiv.measurableEmbedding
  dsimp only [Function.comp_def]
  rw [volumePreserving_spaceTimeToProd3Equiv.setIntegral_preimage_emb hmeas g S]
  dsimp [g, S]
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  rw [setIntegral_prod_mul (fun xy : ℝ × ℝ ↦ (bx i xy.1 * bx l xy.1) * (by_ j xy.2 * by_ m xy.2))
    (fun t : ℝ ↦ bt k t * bt n t) (Set.Ioo ax bx_hi ×ˢ Set.Ioo ay by_hi) (Set.Ioo 0 T)]
  rw [setIntegral_prod_mul (fun x : ℝ ↦ bx i x * bx l x) (fun y : ℝ ↦ by_ j y * by_ m y)
    (Set.Ioo ax bx_hi) (Set.Ioo ay by_hi)]

/-! ### 2. 1D Interval Mass Matrix and Kronecker Product Factorization -/

/-- One-dimensional Galerkin mass matrix `(M_{1D})_{ij} = ∫_a^b φ_j(x) φ_i(x) dx` on `(a, b)`. -/
def intervalMassMatrix {ι : Type*} (a b : ℝ) (φ : ι → ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x in Set.Ioo a b, φ j x * φ i x

/-- Definitional formula for `intervalMassMatrix`. -/
theorem intervalMassMatrix_def {ι : Type*} (a b : ℝ) (φ : ι → ℝ → ℝ) :
    intervalMassMatrix a b φ = Matrix.of fun i j ↦ ∫ x in Set.Ioo a b, φ j x * φ i x := by
  unfold intervalMassMatrix; rfl

/-- Entrywise evaluation of `intervalMassMatrix`. -/
@[simp, grind =]
theorem intervalMassMatrix_apply {ι : Type*} (a b : ℝ) (φ : ι → ℝ → ℝ) (i j : ι) :
    intervalMassMatrix a b φ i j = ∫ x in Set.Ioo a b, φ j x * φ i x := by
  unfold intervalMassMatrix; rfl

/-- Symmetry of `intervalMassMatrix`. -/
theorem isSymm_intervalMassMatrix {ι : Type*} (a b : ℝ) (φ : ι → ℝ → ℝ) :
    (intervalMassMatrix a b φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, intervalMassMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)

private lemma continuousOn_sum_mul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {φ : ι → ℝ → ℝ} {t : Set ℝ} (h : ∀ i ∈ s, ContinuousOn (φ i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, c i * φ i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i s hi ih =>
    have h1 : (fun x ↦ ∑ j ∈ insert i s, c j * φ j x) =
        fun x ↦ c i * φ i x + ∑ j ∈ s, c j * φ j x := by
      ext x; exact Finset.sum_insert hi
    rw [h1]
    exact (continuousOn_const.mul (h i (Finset.mem_insert_self i s))).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Positive definiteness of `intervalMassMatrix a b φ` when `φ` is continuous on `[a, b]` and
linearly independent on `(a, b)`. -/
theorem posDef_intervalMassMatrix {ι : Type*} [Finite ι] {a b : ℝ}
    {φ : ι → ℝ → ℝ} (hcont : ∀ i, ContinuousOn (φ i) (Set.Icc a b))
    (hli : LinearIndependent ℝ (fun i : ι ↦ (Set.Ioo a b).domRestrict (φ i))) :
    (intervalMassMatrix a b φ).PosDef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_intervalMassMatrix a b φ)) fun c hc ↦ ?_
  have hint : ∀ i j : ι,
      IntegrableOn (fun x ↦ c i * ((φ j x * φ i x) * c j)) (Set.Ioo a b) volume := by
    intro i j
    exact (((hcont j).mul (hcont i)).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self).mul_const (c j) |>.const_mul (c i)
  have hquad : star c ⬝ᵥ (intervalMassMatrix a b φ *ᵥ c) =
      ∫ x in Set.Ioo a b, (∑ i : ι, c i * φ i x) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, intervalMassMatrix_apply,
      Finset.mul_sum]
    simp_rw [← integral_mul_const, ← integral_const_mul]
    have hsum2 : ∑ i : ι, ∑ j : ι, ∫ x in Set.Ioo a b, c i * ((φ j x * φ i x) * c j) =
        ∫ x in Set.Ioo a b, ∑ i : ι, ∑ j : ι, c i * ((φ j x * φ i x) * c j) := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (integral_finsetSum _ fun j _ ↦ hint i j).symm
    rw [hsum2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  let g : ℝ → ℝ := fun x ↦ (∑ i : ι, c i * φ i x) ^ 2
  have hg_cont : ContinuousOn g (Set.Ioo a b) :=
    (continuousOn_sum_mul Finset.univ c fun i _ ↦
      (hcont i).mono Set.Ioo_subset_Icc_self).pow 2
  have hg_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ g x := fun x _ ↦ sq_nonneg _
  have hg_int : IntegrableOn g (Set.Ioo a b) volume := by
    have hcont_Icc : ContinuousOn g (Set.Icc a b) :=
      (continuousOn_sum_mul Finset.univ c fun i _ ↦ hcont i).pow 2
    exact hcont_Icc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hg_nonneg)) hg_int]
  by_contra hvol
  rw [not_lt, nonpos_iff_eq_zero] at hvol
  have hopen : IsOpen (Function.support g ∩ Set.Ioo a b) := by
    rw [Set.inter_comm]
    exact hg_cont.isOpen_inter_preimage isOpen_Ioo (isOpen_ne (x := (0 : ℝ)))
  have hempty : Function.support g ∩ Set.Ioo a b = ∅ :=
    (hopen.measure_eq_zero_iff volume).mp hvol
  have hlin : ∑ i : ι, c i • (Set.Ioo a b).domRestrict (φ i) = 0 := by
    ext ⟨x, hx⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply]
    have hx_not : x ∉ Function.support g := fun hmem ↦ by
      have : x ∈ Function.support g ∩ Set.Ioo a b := ⟨hmem, hx⟩
      rw [hempty] at this
      exact this
    rw [Function.notMem_support] at hx_not
    exact sq_eq_zero_iff.mp hx_not
  exact hc (funext (Fintype.linearIndependent_iff.mp hli c hlin))

/-- **Kronecker product factorization of the space-time mass matrix (left-associated)**:
for any `W1p` basis `e` on `rectSpaceTimeDomain ax bx_hi ay by_hi T` whose values agree a.e. with
`tensorSpaceTimeFun bx by_ bt`, reindexing `massMatrix e` by
`(Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv` yields `(Mx ⊗ₖ My) ⊗ₖ Mt`. -/
theorem massMatrix_submatrix_prodAssoc_eq_kronecker {N Nx Ny Nt : ℕ}
    {ax bx_hi ay by_hi T : ℝ}
    (bx : Fin Nx → ℝ → ℝ) (by_ : Fin Ny → ℝ → ℝ) (bt : Fin Nt → ℝ → ℝ)
    (e : Fin N → W1p volume (rectSpaceTimeDomain ax bx_hi ay by_hi T) 2)
    (idxEquiv : Fin Nx × Fin Ny × Fin Nt ≃ Fin N)
    (he : ∀ (i : Fin Nx) (j : Fin Ny) (k : Fin Nt),
      W1p.value (e (idxEquiv (i, j, k))) =ᵐ[volume.restrict
          (rectSpaceTimeDomain ax bx_hi ay by_hi T : Set SpaceTimePoint)]
        tensorSpaceTimeFun bx by_ bt (i, j, k)) :
    (massMatrix e).submatrix
        ((Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv)
        ((Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv) =
      (intervalMassMatrix ax bx_hi bx ⊗ₖ intervalMassMatrix ay by_hi by_) ⊗ₖ
        intervalMassMatrix 0 T bt := by
  ext ⟨⟨i, j⟩, k⟩ ⟨⟨l, m⟩, n⟩
  simp only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodAssoc_apply,
    massMatrix_apply, Matrix.kronecker_apply, intervalMassMatrix_apply]
  rw [L2.inner_def]
  have hae : (fun p : SpaceTimePoint ↦
      ⟪W1p.value (e (idxEquiv (l, (m, n)))) p, W1p.value (e (idxEquiv (i, (j, k)))) p⟫_ℝ) =ᵐ[
        volume.restrict (rectSpaceTimeDomain ax bx_hi ay by_hi T : Set SpaceTimePoint)]
      fun p : SpaceTimePoint ↦
        tensorSpaceTimeFun bx by_ bt (l, m, n) p * tensorSpaceTimeFun bx by_ bt (i, j, k) p := by
    filter_upwards [he l m n, he i j k] with p h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2]
    ring
  rw [integral_congr_ae hae, integral_rectSpaceTimeDomain_tensorSpaceTimeFun_mul]

/-- **Right-associated Kronecker product factorization of `massMatrix e`**:
`(massMatrix e).submatrix idxEquiv idxEquiv = M_x ⊗ₖ (M_y ⊗ₖ M_t)`. -/
theorem massMatrix_submatrix_eq_kronecker {N Nx Ny Nt : ℕ}
    {ax bx_hi ay by_hi T : ℝ}
    (bx : Fin Nx → ℝ → ℝ) (by_ : Fin Ny → ℝ → ℝ) (bt : Fin Nt → ℝ → ℝ)
    (e : Fin N → W1p volume (rectSpaceTimeDomain ax bx_hi ay by_hi T) 2)
    (idxEquiv : Fin Nx × Fin Ny × Fin Nt ≃ Fin N)
    (he : ∀ (i : Fin Nx) (j : Fin Ny) (k : Fin Nt),
      W1p.value (e (idxEquiv (i, j, k))) =ᵐ[volume.restrict
          (rectSpaceTimeDomain ax bx_hi ay by_hi T : Set SpaceTimePoint)]
        tensorSpaceTimeFun bx by_ bt (i, j, k)) :
    (massMatrix e).submatrix idxEquiv idxEquiv =
      intervalMassMatrix ax bx_hi bx ⊗ₖ
        (intervalMassMatrix ay by_hi by_ ⊗ₖ intervalMassMatrix 0 T bt) := by
  ext ⟨i, ⟨j, k⟩⟩ ⟨l, ⟨m, n⟩⟩
  have h := congrFun (congrFun
    (massMatrix_submatrix_prodAssoc_eq_kronecker bx by_ bt e idxEquiv he)
    ((i, j), k)) ((l, m), n)
  simpa only [Matrix.submatrix_apply, Equiv.trans_apply, Equiv.prodAssoc_apply,
    Matrix.kronecker_apply, mul_assoc] using h

private lemma kronecker_isUnit_and_inv {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (A ⊗ₖ B) ∧ (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  rcases hA with ⟨uA, rfl⟩
  rcases hB with ⟨uB, rfl⟩
  refine ⟨Matrix.IsUnit.kronecker uA.isUnit uB.isUnit, ?_⟩
  have huA_inv : (uA : Matrix ι₁ ι₁ ℝ)⁻¹ = (uA⁻¹ : (Matrix ι₁ ι₁ ℝ)ˣ) :=
    Matrix.inv_eq_right_inv uA.mul_inv
  have huB_inv : (uB : Matrix ι₂ ι₂ ℝ)⁻¹ = (uB⁻¹ : (Matrix ι₂ ι₂ ℝ)ˣ) :=
    Matrix.inv_eq_right_inv uB.mul_inv
  rw [huA_inv, huB_inv]
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_kronecker_mul, uA.mul_inv, uB.mul_inv, Matrix.one_kronecker_one]

/-- **Three-factor Kronecker invertibility and inverse factorization**:
for invertible finite square real matrices `Mx, My, Mt`, `(Mx ⊗ₖ My) ⊗ₖ Mt` is invertible with
inverse `((Mx ⊗ₖ My) ⊗ₖ Mt)⁻¹ = (Mx⁻¹ ⊗ₖ My⁻¹) ⊗ₖ Mt⁻¹`. -/
theorem kronecker3_isUnit_and_inv {ιx ιy ιt : Type*}
    [Fintype ιx] [DecidableEq ιx] [Fintype ιy] [DecidableEq ιy] [Fintype ιt] [DecidableEq ιt]
    {Mx : Matrix ιx ιx ℝ} {My : Matrix ιy ιy ℝ} {Mt : Matrix ιt ιt ℝ}
    (hx : IsUnit Mx) (hy : IsUnit My) (hz : IsUnit Mt) :
    IsUnit ((Mx ⊗ₖ My) ⊗ₖ Mt) ∧ ((Mx ⊗ₖ My) ⊗ₖ Mt)⁻¹ = (Mx⁻¹ ⊗ₖ My⁻¹) ⊗ₖ Mt⁻¹ := by
  obtain ⟨hxy, hxy_inv⟩ := kronecker_isUnit_and_inv hx hy
  obtain ⟨hxyz, hxyz_inv⟩ := kronecker_isUnit_and_inv hxy hz
  exact ⟨hxyz, by rw [hxyz_inv, hxy_inv]⟩

private lemma isUnit_of_submatrix_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix β β ℝ) (σ : α ≃ β) (hM : IsUnit (M.submatrix σ σ)) :
    IsUnit M := by
  rcases hM with ⟨u, hu⟩
  refine ⟨⟨M, ((u⁻¹ : (Matrix α α ℝ)ˣ) : Matrix α α ℝ).submatrix σ.symm σ.symm, ?_, ?_⟩, rfl⟩
  · ext a b
    have hmul := congrFun (congrFun u.mul_inv (σ.symm a)) (σ.symm b)
    simp only [Matrix.mul_apply, hu, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Matrix.one_apply, σ.symm.injective.eq_iff] at hmul
    simp only [Matrix.mul_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp σ]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact hmul
  · ext a b
    have hmul := congrFun (congrFun u.inv_mul (σ.symm a)) (σ.symm b)
    simp only [Matrix.mul_apply, hu, Matrix.submatrix_apply, Equiv.apply_symm_apply,
      Matrix.one_apply, σ.symm.injective.eq_iff] at hmul
    simp only [Matrix.mul_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp σ]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    exact hmul

private lemma inv_submatrix_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix β β ℝ) (σ : α ≃ β) (hM : IsUnit M) :
    (M.submatrix σ σ)⁻¹ = M⁻¹.submatrix σ σ := by
  rcases hM with ⟨u, rfl⟩
  have hu_inv : (u : Matrix β β ℝ)⁻¹ = (u⁻¹ : (Matrix β β ℝ)ˣ) :=
    Matrix.inv_eq_right_inv u.mul_inv
  rw [hu_inv]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  have hmul := congrFun (congrFun u.mul_inv (σ i)) (σ j)
  simp only [Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] at hmul
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [Equiv.sum_comp σ fun k' ↦ (u : Matrix β β ℝ) (σ i) k' * (u⁻¹ : (Matrix β β ℝ)ˣ) k' (σ j)]
  exact hmul

/-- **Inverse Kronecker factorization of the space-time mass matrix (Step 1 of Section 5)**:
when the three 1D mass matrices `Mx`, `My`, `Mt` are invertible, `massMatrix e` is invertible and
its reindexed inverse equals `(Mx⁻¹ ⊗ₖ My⁻¹) ⊗ₖ Mt⁻¹`. -/
theorem inv_massMatrix_submatrix_eq_kronecker {N Nx Ny Nt : ℕ}
    {ax bx_hi ay by_hi T : ℝ}
    (bx : Fin Nx → ℝ → ℝ) (by_ : Fin Ny → ℝ → ℝ) (bt : Fin Nt → ℝ → ℝ)
    (e : Fin N → W1p volume (rectSpaceTimeDomain ax bx_hi ay by_hi T) 2)
    (idxEquiv : Fin Nx × Fin Ny × Fin Nt ≃ Fin N)
    (he : ∀ (i : Fin Nx) (j : Fin Ny) (k : Fin Nt),
      W1p.value (e (idxEquiv (i, j, k))) =ᵐ[volume.restrict
          (rectSpaceTimeDomain ax bx_hi ay by_hi T : Set SpaceTimePoint)]
        tensorSpaceTimeFun bx by_ bt (i, j, k))
    (hx : IsUnit (intervalMassMatrix ax bx_hi bx))
    (hy : IsUnit (intervalMassMatrix ay by_hi by_))
    (hz : IsUnit (intervalMassMatrix 0 T bt)) :
    IsUnit (massMatrix e) ∧
      (massMatrix e)⁻¹.submatrix
          ((Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv)
          ((Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv) =
        ((intervalMassMatrix ax bx_hi bx)⁻¹ ⊗ₖ (intervalMassMatrix ay by_hi by_)⁻¹) ⊗ₖ
          (intervalMassMatrix 0 T bt)⁻¹ := by
  let σ := (Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv
  have hM := massMatrix_submatrix_prodAssoc_eq_kronecker bx by_ bt e idxEquiv he
  obtain ⟨hkron_unit, hkron_inv⟩ := kronecker3_isUnit_and_inv hx hy hz
  have hunit_sub : IsUnit ((massMatrix e).submatrix σ σ) := by
    rw [hM]; exact hkron_unit
  have hunit : IsUnit (massMatrix e) := isUnit_of_submatrix_equiv (massMatrix e) σ hunit_sub
  refine ⟨hunit, ?_⟩
  rw [← inv_submatrix_equiv (massMatrix e) σ hunit, hM, hkron_inv]

/-- **Un-reindexed inverse Kronecker formula for `massMatrix e`**:
`(massMatrix e)⁻¹ = ((Mx⁻¹ ⊗ₖ My⁻¹) ⊗ₖ Mt⁻¹).submatrix σ.symm σ.symm`. -/
theorem inv_massMatrix_eq_kronecker {N Nx Ny Nt : ℕ}
    {ax bx_hi ay by_hi T : ℝ}
    (bx : Fin Nx → ℝ → ℝ) (by_ : Fin Ny → ℝ → ℝ) (bt : Fin Nt → ℝ → ℝ)
    (e : Fin N → W1p volume (rectSpaceTimeDomain ax bx_hi ay by_hi T) 2)
    (idxEquiv : Fin Nx × Fin Ny × Fin Nt ≃ Fin N)
    (he : ∀ (i : Fin Nx) (j : Fin Ny) (k : Fin Nt),
      W1p.value (e (idxEquiv (i, j, k))) =ᵐ[volume.restrict
          (rectSpaceTimeDomain ax bx_hi ay by_hi T : Set SpaceTimePoint)]
        tensorSpaceTimeFun bx by_ bt (i, j, k))
    (hx : IsUnit (intervalMassMatrix ax bx_hi bx))
    (hy : IsUnit (intervalMassMatrix ay by_hi by_))
    (hz : IsUnit (intervalMassMatrix 0 T bt)) :
    (massMatrix e)⁻¹ =
      (((intervalMassMatrix ax bx_hi bx)⁻¹ ⊗ₖ (intervalMassMatrix ay by_hi by_)⁻¹) ⊗ₖ
        (intervalMassMatrix 0 T bt)⁻¹).submatrix
          ((Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv).symm
          ((Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv).symm := by
  set σ := (Equiv.prodAssoc (Fin Nx) (Fin Ny) (Fin Nt)).trans idxEquiv
  have hinv := (inv_massMatrix_submatrix_eq_kronecker bx by_ bt e idxEquiv he hx hy hz).2
  ext a b
  have h := congrFun (congrFun hinv (σ.symm a)) (σ.symm b)
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, σ] using h

/-! ### 3. Concrete Quadratic B-Spline (`p = 2`) Tensor-Product Instantiation on `(0, 1)³` -/

/-- Univariate quadratic B-spline basis (`p = 2`) on `[0, 1]` over the clamped Bezier knot vector
`BSpline.bezierKnotVector 0 1`, indexed by `j : Fin 3` (`i = j - 1 ∈ {-1, 0, 1}`). -/
def quadBSpline1D (j : Fin 3) (x : ℝ) : ℝ :=
  BSpline.zBasis (BSpline.bezierKnotVector 0 1) 2 ((j : ℤ) - 1) x

/-- Definitional formula for `quadBSpline1D`. -/
theorem quadBSpline1D_def (j : Fin 3) :
    quadBSpline1D j = BSpline.zBasis (BSpline.bezierKnotVector 0 1) 2 ((j : ℤ) - 1) := by
  unfold quadBSpline1D; rfl

/-- Pointwise evaluation of `quadBSpline1D`. -/
@[simp, grind =]
theorem quadBSpline1D_apply (j : Fin 3) (x : ℝ) :
    quadBSpline1D j x = BSpline.zBasis (BSpline.bezierKnotVector 0 1) 2 ((j : ℤ) - 1) x := by
  unfold quadBSpline1D; rfl

private def quadSplinePoly (j : Fin 3) (x : ℝ) : ℝ :=
  match j with
  | ⟨0, _⟩ => (1 - x) ^ 2
  | ⟨1, _⟩ => 2 * x * (1 - x)
  | ⟨2, _⟩ => x ^ 2

private lemma contDiff_quadSplinePoly (j : Fin 3) : ContDiff ℝ 1 (quadSplinePoly j) := by
  fin_cases j <;> dsimp [quadSplinePoly]
  · exact (contDiff_const.sub contDiff_id).pow 2
  · exact (contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id)
  · exact contDiff_id.pow 2

private lemma quadBSpline1D_eq_quadSplinePoly_on_Ioo (j : Fin 3) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    quadBSpline1D j x = quadSplinePoly j x := by
  have hk_mono : Monotone (BSpline.bezierKnotVector 0 1) :=
    (BSpline.isClampedKnotVector_bezierKnotVector 2 zero_lt_one).monotone
  have hz0_neg2 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 0 (-2) x = 0 :=
    BSpline.zBasis_zero_of_not_mem_Ico (by simp [BSpline.bezierKnotVector_apply])
  have hz0_neg1 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 0 (-1) x = 0 :=
    BSpline.zBasis_zero_of_not_mem_Ico (by simp [BSpline.bezierKnotVector_apply])
  have hz0_0 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 0 0 x = 0 :=
    BSpline.zBasis_zero_of_not_mem_Ico (by simp [BSpline.bezierKnotVector_apply])
  have hz0_1 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 0 1 x = 1 :=
    BSpline.zBasis_zero_of_mem_Ico
      ⟨by rw [BSpline.bezierKnotVector_apply]; norm_num; exact hx.1.le,
       by rw [BSpline.bezierKnotVector_apply]; norm_num; exact hx.2⟩
  have hz0_2 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 0 2 x = 0 :=
    BSpline.zBasis_zero_of_not_mem_Ico (by simp [BSpline.bezierKnotVector_apply])
  have hz1_neg1 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 1 (-1) x = 0 := by
    rw [BSpline.zBasis_succ]; norm_num only
    rw [hz0_neg1, hz0_0]; ring
  have hz1_0 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 1 0 x = 1 - x := by
    rw [BSpline.zBasis_succ]; norm_num only
    rw [hz0_0, hz0_1]; simp [BSpline.bezierKnotVector_apply]
  have hz1_1 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 1 1 x = x := by
    rw [BSpline.zBasis_succ]; norm_num only
    rw [hz0_1, hz0_2]; simp [BSpline.bezierKnotVector_apply]
  have hz1_2 : BSpline.zBasis (BSpline.bezierKnotVector 0 1) 1 2 x = 0 := by
    rw [BSpline.zBasis_succ]; norm_num only
    rw [hz0_2, BSpline.zBasis_eq_zero_of_lt_left hk_mono 0 3
      (by rw [BSpline.bezierKnotVector_apply]; norm_num; exact hx.2)]
    ring
  fin_cases j
  · simp only [quadBSpline1D_apply, quadSplinePoly, Fin.zero_eta, Fin.val_zero]
    rw [BSpline.zBasis_succ]; norm_num only
    rw [hz1_neg1, hz1_0]; simp [BSpline.bezierKnotVector_apply]; ring
  · simp only [quadBSpline1D_apply, quadSplinePoly, Fin.mk_one, Fin.val_one]
    rw [BSpline.zBasis_succ]; norm_num only
    rw [hz1_0, hz1_1]; simp [BSpline.bezierKnotVector_apply]; ring
  · simp only [quadBSpline1D_apply, quadSplinePoly, Fin.reduceFinMk, Fin.val_two]
    rw [BSpline.zBasis_succ]; norm_num only
    rw [hz1_1, hz1_2]; simp [BSpline.bezierKnotVector_apply]; ring

/-- Linear independence of the three quadratic B-splines `quadBSpline1D` restricted to
`(0, 1)`. -/
theorem linearIndependent_quadBSpline1D_on_Ioo :
    LinearIndependent ℝ
      (fun j : Fin 3 ↦ (Set.Ioo (0 : ℝ) 1).domRestrict (quadBSpline1D j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hk_mono : Monotone (BSpline.bezierKnotVector 0 1) :=
    (BSpline.isClampedKnotVector_bezierKnotVector 2 zero_lt_one).monotone
  have hlt : BSpline.bezierKnotVector 0 1 (1 - 1) < BSpline.bezierKnotVector 0 1 1 := by
    simp [BSpline.bezierKnotVector_apply]
  let c : ℤ → ℝ := fun i ↦
    if i = -1 then g 0 else if i = 0 then g 1 else if i = 1 then g 2 else 0
  have hsum : ∀ x ∈ Set.Ioo (BSpline.bezierKnotVector 0 1 (1 - 1))
      (BSpline.bezierKnotVector 0 1 1),
      ∑ i ∈ Finset.Icc (1 - (2 : ℤ)) 1,
        c i * BSpline.zBasis (BSpline.bezierKnotVector 0 1) 2 i x = 0 := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [BSpline.bezierKnotVector_apply] using hx
    have hgx := congr_fun hg ⟨x, hx'⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul,
      Pi.zero_apply, Fin.sum_univ_three, quadBSpline1D_apply] at hgx
    norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, Int.ofNat_zero, Int.ofNat_one] at hgx
    have hIcc : Finset.Icc (1 - (2 : ℤ)) 1 = ({-1, 0, 1} : Finset ℤ) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [c, ite_true, one_ne_zero, zero_ne_one, Int.reduceNeg, reduceCtorEq, ite_false]
    linarith
  have hzero := BSpline.eq_zero_of_sum_zBasis_eq_zero_on_Ioo hk_mono 2 1 hlt c hsum
  intro j
  fin_cases j
  · simpa [c] using hzero (-1) (by decide)
  · simpa [c] using hzero 0 (by decide)
  · simpa [c] using hzero 1 (by decide)

/-- Positive definiteness of the 1D quadratic B-spline mass matrix
`intervalMassMatrix 0 1 quadBSpline1D`. -/
theorem posDef_quadBSpline1DMassMatrix :
    (intervalMassMatrix 0 1 quadBSpline1D).PosDef := by
  have hsame : intervalMassMatrix 0 1 quadBSpline1D = intervalMassMatrix 0 1 quadSplinePoly := by
    ext i j
    simp only [intervalMassMatrix_apply]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [quadBSpline1D_eq_quadSplinePoly_on_Ioo j hx, quadBSpline1D_eq_quadSplinePoly_on_Ioo i hx]
  rw [hsame]
  refine posDef_intervalMassMatrix
    (fun j ↦ (contDiff_quadSplinePoly j).continuous.continuousOn) ?_
  have hres : (fun j : Fin 3 ↦ (Set.Ioo (0 : ℝ) 1).domRestrict (quadSplinePoly j)) =
      fun j : Fin 3 ↦ (Set.Ioo (0 : ℝ) 1).domRestrict (quadBSpline1D j) := by
    ext j ⟨x, hx⟩
    exact (quadBSpline1D_eq_quadSplinePoly_on_Ioo j hx).symm
  rw [hres]
  exact linearIndependent_quadBSpline1D_on_Ioo

/-- Invertibility of the 1D quadratic B-spline mass matrix `intervalMassMatrix 0 1 quadBSpline1D`.
-/
theorem isUnit_quadBSpline1DMassMatrix :
    IsUnit (intervalMassMatrix 0 1 quadBSpline1D) :=
  posDef_quadBSpline1DMassMatrix.isUnit

/-- Canonical flattening equivalence `Fin 3 × Fin 3 × Fin 3 ≃ Fin 27` for the 3D quadratic
B-spline tensor-product basis. -/
def quadIndexEquiv : Fin 3 × Fin 3 × Fin 3 ≃ Fin 27 :=
  ((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Definitional formula for `quadIndexEquiv`. -/
theorem quadIndexEquiv_def :
    quadIndexEquiv = ((Equiv.refl (Fin 3)).prodCongr finProdFinEquiv).trans finProdFinEquiv := by
  unfold quadIndexEquiv; rfl

private lemma contDiff_tensor_quadSplinePoly (idx : Fin 3 × Fin 3 × Fin 3) :
    ContDiff ℝ 1 (tensorSpaceTimeFun quadSplinePoly quadSplinePoly quadSplinePoly idx) := by
  have hx : ContDiff ℝ 1 (fun p : SpaceTimePoint ↦ quadSplinePoly idx.1 (p 0)) :=
    (contDiff_quadSplinePoly idx.1).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff
  have hy : ContDiff ℝ 1 (fun p : SpaceTimePoint ↦ quadSplinePoly idx.2.1 (p 1)) :=
    (contDiff_quadSplinePoly idx.2.1).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff
  have ht : ContDiff ℝ 1 (fun p : SpaceTimePoint ↦ quadSplinePoly idx.2.2 (p 2)) :=
    (contDiff_quadSplinePoly idx.2.2).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff
  exact (hx.mul hy).mul ht

/-- Concrete 27-element quadratic B-spline tensor-product basis in
`W^{1,2}((0, 1)³)` (`W1p volume (rectSpaceTimeDomain 0 1 0 1 1) 2`). -/
def quadBSplineW1pBasis (n : Fin 27) : W1p volume (rectSpaceTimeDomain 0 1 0 1 1) 2 :=
  Classical.choose
    (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
      (contDiff_tensor_quadSplinePoly (quadIndexEquiv.symm n)).contDiffOn
      (isBounded_rectSpaceTimeDomain 0 1 0 1 1).isCompact_closure
      subset_closure (Set.subset_univ _))

/-- Almost-everywhere agreement of `W1p.value (quadBSplineW1pBasis (quadIndexEquiv (i, j, k)))`
with `tensorSpaceTimeFun quadBSpline1D quadBSpline1D quadBSpline1D (i, j, k)` on `(0, 1)³`. -/
theorem quadBSplineW1pBasis_value_ae (i j k : Fin 3) :
    W1p.value (quadBSplineW1pBasis (quadIndexEquiv (i, j, k))) =ᵐ[volume.restrict
        (rectSpaceTimeDomain 0 1 0 1 1 : Set SpaceTimePoint)]
      tensorSpaceTimeFun quadBSpline1D quadBSpline1D quadBSpline1D (i, j, k) := by
  have hpoly : W1p.value (quadBSplineW1pBasis (quadIndexEquiv (i, j, k))) =ᵐ[volume.restrict
      (rectSpaceTimeDomain 0 1 0 1 1 : Set SpaceTimePoint)]
      tensorSpaceTimeFun quadSplinePoly quadSplinePoly quadSplinePoly
        (quadIndexEquiv.symm (quadIndexEquiv (i, j, k))) :=
    (Classical.choose_spec
      (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact isOpen_univ
        (contDiff_tensor_quadSplinePoly
          (quadIndexEquiv.symm (quadIndexEquiv (i, j, k)))).contDiffOn
        (isBounded_rectSpaceTimeDomain 0 1 0 1 1).isCompact_closure
        subset_closure (Set.subset_univ _))).1
  rw [Equiv.symm_apply_apply] at hpoly
  filter_upwards [hpoly,
    ae_restrict_mem (rectSpaceTimeDomain 0 1 0 1 1).isOpen.measurableSet] with p hp hmem
  rw [hp]
  have hp' := mem_rectSpaceTimeDomain_iff.mp hmem
  simp only [tensorSpaceTimeFun_apply]
  rw [quadBSpline1D_eq_quadSplinePoly_on_Ioo i ⟨hp'.1, hp'.2.1⟩,
    quadBSpline1D_eq_quadSplinePoly_on_Ioo j ⟨hp'.2.2.1, hp'.2.2.2.1⟩,
    quadBSpline1D_eq_quadSplinePoly_on_Ioo k ⟨hp'.2.2.2.2.1, hp'.2.2.2.2.2⟩]

/-- **Concrete quadratic B-spline mass matrix Kronecker factorization on `(0, 1)³`**:
`(massMatrix quadBSplineW1pBasis).submatrix σ σ = (M_1D ⊗ₖ M_1D) ⊗ₖ M_1D`. -/
theorem massMatrix_quadBSplineW1pBasis_eq_kronecker :
    let M1 := intervalMassMatrix 0 1 quadBSpline1D
    (massMatrix quadBSplineW1pBasis).submatrix
        ((Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).trans quadIndexEquiv)
        ((Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).trans quadIndexEquiv) =
      (M1 ⊗ₖ M1) ⊗ₖ M1 :=
  massMatrix_submatrix_prodAssoc_eq_kronecker quadBSpline1D quadBSpline1D quadBSpline1D
    quadBSplineW1pBasis quadIndexEquiv quadBSplineW1pBasis_value_ae

/-- Invertibility of the `27 × 27` quadratic B-spline space-time mass matrix on `(0, 1)³`. -/
theorem isUnit_massMatrix_quadBSplineW1pBasis :
    IsUnit (massMatrix quadBSplineW1pBasis) :=
  (inv_massMatrix_submatrix_eq_kronecker quadBSpline1D quadBSpline1D quadBSpline1D
    quadBSplineW1pBasis quadIndexEquiv quadBSplineW1pBasis_value_ae
    isUnit_quadBSpline1DMassMatrix isUnit_quadBSpline1DMassMatrix
    isUnit_quadBSpline1DMassMatrix).1

/-- **Concrete quadratic B-spline inverse mass matrix Kronecker factorization on `(0, 1)³`**
(Step 1 of Section 5, `M⁻¹ = (M_x⁻¹ ⊗ₖ M_y⁻¹) ⊗ₖ M_t⁻¹`). -/
theorem inv_massMatrix_quadBSplineW1pBasis_eq_kronecker :
    let M1 := intervalMassMatrix 0 1 quadBSpline1D
    (massMatrix quadBSplineW1pBasis)⁻¹.submatrix
        ((Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).trans quadIndexEquiv)
        ((Equiv.prodAssoc (Fin 3) (Fin 3) (Fin 3)).trans quadIndexEquiv) =
      (M1⁻¹ ⊗ₖ M1⁻¹) ⊗ₖ M1⁻¹ :=
  (inv_massMatrix_submatrix_eq_kronecker quadBSpline1D quadBSpline1D quadBSpline1D
    quadBSplineW1pBasis quadIndexEquiv quadBSplineW1pBasis_value_ae
    isUnit_quadBSpline1DMassMatrix isUnit_quadBSpline1DMassMatrix
    isUnit_quadBSpline1DMassMatrix).2

end Papers.arxiv_2306_16514
