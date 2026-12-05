module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.TensorGaussLegendre

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Space-Time Mesh Cells and Composite Gauss–Legendre Quadrature

Uniform Cartesian cell partitions of `(0, 1)^d` and `Ω_T = (0, T) × (0, 1)^d`, composite
tensor-product Gauss–Legendre quadrature nodes, weights, linearity, positivity, injectivity, exact
integration for piecewise `𝒬_{2q - 1}` polynomials, and fixed-time slice polynomial restriction.

## Main declarations

* **Spatial Cartesian cells and composite quadrature**:
  `cartesianCellBox`, `cartesianCellBox_le_openBox`, `pairwise_disjoint_cartesianCellBox`,
  `setIntegral_openBox_eq_sum_cartesianCellBox`, `spatialGLNode`, `spatialGLWeight`,
  `spatialGLQuad`, `spatialGLWeight_pos`, `injective_spatialGLNode`, `sum_spatialGLWeight`,
  `spatialGLQuad_eq_integral_of_piecewise_coordPoly`,
  `eq_zero_on_cartesianCellBox_of_spatialGLQuad_eq_zero`.
* **Space-time box geometry and composite quadrature**:
  `spaceTimeBox`, `timeCoord`, `spaceCoord`, `spaceTimePair`, `closure_spaceTimeBox_eq`,
  `mem_closure_spaceTimeBox_iff`, `spaceTimeCellLower`, `spaceTimeCellUpper`, `spaceTimeCellBox`,
  `spaceTimeCounts`, `spaceTimeCellIdx`, `spaceTimeCellEquiv`, `spaceTimeCellBox_eq_boxCellBox`,
  `setIntegral_spaceTimeBox_eq_sum_cells`, `integrableOn_spaceTimeBox_of_cells`,
  `spaceTimeGLNode`, `spaceTimeGLWeight`, `spaceTimeGLQuad`,
  `spaceTimeGLQuad_eq_integral_of_piecewise_coordPoly`,
  `comp_spaceTimePair_mem_coordPolySubmodule`.

## Source correspondence

* `arXiv:2306.06287`, Section 3.1:
  * `\label{quad-pt}`, `\label{d-int2}`:
    `spatialGLNode`, `spatialGLWeight`, `spatialGLQuad`.
  * `\label{d-int1}`:
    `spaceTimeBox`, `spaceTimeCellBox`, `spaceTimeGLNode`, `spaceTimeGLWeight`, `spaceTimeGLQuad`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature
open scoped Polynomial InnerProductSpace

/-! ### Spatial Cartesian cells and composite spatial Gauss–Legendre quadrature -/

/-- Uniform `N_c`-per-axis open Cartesian cell `T_α ⊆ (0, 1)^d`. -/
noncomputable def cartesianCellBox {d : ℕ} (N_c : ℕ) (α : Fin d → Fin N_c) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  boxCellBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) (fun _ ↦ N_c) α
theorem cartesianCellBox_def {d : ℕ} (N_c : ℕ) (α : Fin d → Fin N_c) :
    cartesianCellBox N_c α = boxCellBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) (fun _ ↦ N_c) α := rfl
@[simp, grind =] theorem mem_cartesianCellBox_iff {d : ℕ} (N_c : ℕ) (α : Fin d → Fin N_c)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ cartesianCellBox N_c α ↔ ∀ r : Fin d, uniformMeshNode 0 1 N_c (α r).val < x r ∧
      x r < uniformMeshNode 0 1 N_c ((α r).val + 1) := mem_boxCellBox_iff _ _ _ α x
/-- Every open Cartesian cell `cartesianCellBox N_c α` is contained in `(0, 1)^d`. -/
theorem cartesianCellBox_le_openBox {d : ℕ} {N_c : ℕ} (hN : 1 ≤ N_c) (α : Fin d → Fin N_c) :
    cartesianCellBox N_c α ≤ openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :=
  boxCellBox_le_openBox (fun _ ↦ zero_lt_one) (fun _ ↦ hN) α
/-- Distinct spatial Cartesian cells are pairwise disjoint. -/
theorem pairwise_disjoint_cartesianCellBox {d : ℕ} (N_c : ℕ) :
    Pairwise fun α β : (Fin d → Fin N_c) ↦ Disjoint (cartesianCellBox N_c α :
      Set (EuclideanSpace ℝ (Fin d))) (cartesianCellBox N_c β : Set (EuclideanSpace ℝ (Fin d))) :=
  pairwise_disjoint_boxCellBox (fun _ ↦ zero_lt_one) (fun _ ↦ N_c)
/-- Additivity of the Lebesgue integral over `(0, 1)^d` across uniform Cartesian cells. -/
theorem setIntegral_openBox_eq_sum_cartesianCellBox {d : ℕ} {N_c : ℕ} (hN : 1 ≤ N_c)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f (openBox (0 : Fin d → ℝ)
      (1 : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d))) volume) :
    ∫ x in (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d))), f x =
      ∑ α : Fin d → Fin N_c,
        ∫ x in (cartesianCellBox N_c α : Set (EuclideanSpace ℝ (Fin d))), f x :=
  setIntegral_openBox_eq_sum_boxCellBox (fun _ ↦ zero_lt_one) (fun _ ↦ hN) hf

section SpatialGL
variable {d : ℕ} (N_c q : ℕ)
/-- Node of the `N_c`-per-axis composite `q`-point Gauss–Legendre rule on `[0, 1]^d`. -/
noncomputable def spatialGLNode (idx : (Fin d → Fin N_c) × (Fin d → Fin q)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r ↦ compositeGLNode1D 0 1 N_c q (idx.1 r, idx.2 r))
theorem spatialGLNode_def (idx : (Fin d → Fin N_c) × (Fin d → Fin q)) :
    spatialGLNode N_c q idx =
      WithLp.toLp 2 (fun r ↦ compositeGLNode1D 0 1 N_c q (idx.1 r, idx.2 r)) := rfl
@[simp, grind =] theorem spatialGLNode_apply (idx : (Fin d → Fin N_c) × (Fin d → Fin q))
    (r : Fin d) : spatialGLNode N_c q idx r = compositeGLNode1D 0 1 N_c q (idx.1 r, idx.2 r) := rfl
/-- Weight of the `N_c`-per-axis composite `q`-point Gauss–Legendre rule on `[0, 1]^d`. -/
noncomputable def spatialGLWeight (idx : (Fin d → Fin N_c) × (Fin d → Fin q)) : ℝ :=
  ∏ r : Fin d, compositeGLWeight1D 0 1 N_c q (idx.1 r, idx.2 r)
theorem spatialGLWeight_def (idx : (Fin d → Fin N_c) × (Fin d → Fin q)) :
    spatialGLWeight N_c q idx = ∏ r : Fin d, compositeGLWeight1D 0 1 N_c q (idx.1 r, idx.2 r) := rfl
@[simp, grind =] theorem spatialGLWeight_apply (idx : (Fin d → Fin N_c) × (Fin d → Fin q)) :
    spatialGLWeight N_c q idx = ∏ r : Fin d, compositeGLWeight1D 0 1 N_c q (idx.1 r, idx.2 r) := rfl
/-- Evaluation of the `N_c`-per-axis composite `q`-point spatial Gauss–Legendre rule. -/
noncomputable def spatialGLQuad (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ idx : (Fin d → Fin N_c) × (Fin d → Fin q),
    spatialGLWeight N_c q idx * f (spatialGLNode N_c q idx)
theorem spatialGLQuad_def (f : EuclideanSpace ℝ (Fin d) → ℝ) : spatialGLQuad N_c q f =
    ∑ idx : (Fin d → Fin N_c) × (Fin d → Fin q),
      spatialGLWeight N_c q idx * f (spatialGLNode N_c q idx) := rfl
@[simp, grind =] theorem spatialGLQuad_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialGLQuad N_c q f = ∑ idx : (Fin d → Fin N_c) × (Fin d → Fin q),
      spatialGLWeight N_c q idx * f (spatialGLNode N_c q idx) := rfl
/-- Identification of `spatialGLNode` on cell `α` with `boxGLNode`. -/
theorem spatialGLNode_eq_boxGLNode (α : Fin d → Fin N_c) (j : Fin d → Fin q) :
    spatialGLNode N_c q (α, j) =
      boxGLNode (boxCellLower 0 1 (fun _ ↦ N_c) α) (boxCellUpper 0 1 (fun _ ↦ N_c) α) q j := by
  ext r; rw [spatialGLNode_apply, boxGLNode_apply, compositeGLNode1D_def, boxCellLower_def,
    boxCellUpper_def]; simp only [Pi.zero_apply, Pi.one_apply]
/-- Identification of `spatialGLWeight` on cell `α` with `boxGLWeight`. -/
theorem spatialGLWeight_eq_boxGLWeight (α : Fin d → Fin N_c) (j : Fin d → Fin q) :
    spatialGLWeight N_c q (α, j) =
      boxGLWeight (boxCellLower 0 1 (fun _ ↦ N_c) α) (boxCellUpper 0 1 (fun _ ↦ N_c) α) q j := by
  rw [spatialGLWeight_apply, boxGLWeight_def]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [compositeGLWeight1D_def, boxCellLower_def, boxCellUpper_def]
  simp only [Pi.zero_apply, Pi.one_apply]
/-- Decomposition of `spatialGLQuad` as the sum of cellwise `boxGLQuad` rules. -/
theorem spatialGLQuad_eq_sum_cells (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialGLQuad N_c q f = ∑ α : Fin d → Fin N_c,
      boxGLQuad (boxCellLower 0 1 (fun _ ↦ N_c) α) (boxCellUpper 0 1 (fun _ ↦ N_c) α) q f := by
  rw [spatialGLQuad_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [spatialGLWeight_eq_boxGLWeight, spatialGLNode_eq_boxGLNode]
/-- Composite spatial Gauss–Legendre quadrature of zero vanishes. -/
theorem spatialGLQuad_zero : spatialGLQuad (d := d) N_c q (fun _ ↦ 0) = 0 := by simp
/-- Additivity of composite spatial Gauss–Legendre quadrature. -/
theorem spatialGLQuad_add (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialGLQuad N_c q (fun x ↦ f x + g x) = spatialGLQuad N_c q f + spatialGLQuad N_c q g := by
  simp only [spatialGLQuad_apply, mul_add, Finset.sum_add_distrib]
/-- Subtractivity of composite spatial Gauss–Legendre quadrature. -/
theorem spatialGLQuad_sub (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialGLQuad N_c q (fun x ↦ f x - g x) = spatialGLQuad N_c q f - spatialGLQuad N_c q g := by
  simp only [spatialGLQuad_apply, mul_sub, Finset.sum_sub_distrib]
/-- Scalar homogeneity of composite spatial Gauss–Legendre quadrature. -/
theorem spatialGLQuad_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialGLQuad N_c q (fun x ↦ c * f x) = c * spatialGLQuad N_c q f := by
  simp only [spatialGLQuad_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Congruence of composite spatial Gauss–Legendre quadrature on its nodes. -/
theorem spatialGLQuad_congr {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ idx, f (spatialGLNode N_c q idx) = g (spatialGLNode N_c q idx)) :
    spatialGLQuad N_c q f = spatialGLQuad N_c q g :=
  Finset.sum_congr rfl fun idx _ ↦ by rw [h idx]
end SpatialGL

/-- Positivity of every composite spatial Gauss–Legendre quadrature weight when `1 ≤ N_c`. -/
theorem spatialGLWeight_pos {d : ℕ} {N_c : ℕ} (hN : 1 ≤ N_c) (q : ℕ)
    (idx : (Fin d → Fin N_c) × (Fin d → Fin q)) : 0 < spatialGLWeight N_c q idx :=
  Finset.prod_pos fun r _ ↦ compositeGLWeight1D_pos zero_lt_one hN q (idx.1 r, idx.2 r)
/-- Each composite spatial Gauss–Legendre node lies in its open Cartesian cell. -/
theorem spatialGLNode_mem_cartesianCellBox {d : ℕ} {N_c : ℕ} (hN : 1 ≤ N_c) (q : ℕ)
    (α : Fin d → Fin N_c) (j : Fin d → Fin q) :
    spatialGLNode N_c q (α, j) ∈ cartesianCellBox N_c α :=
  (mem_cartesianCellBox_iff N_c α _).mpr fun r ↦
    compositeGLNode1D_mem_Ioo_cell zero_lt_one hN q (α r, j r)
/-- Each composite spatial Gauss–Legendre node lies in `(0, 1)^d`. -/
theorem spatialGLNode_mem_openBox {d : ℕ} {N_c : ℕ} (hN : 1 ≤ N_c) (q : ℕ)
    (idx : (Fin d → Fin N_c) × (Fin d → Fin q)) :
    spatialGLNode N_c q idx ∈ openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :=
  cartesianCellBox_le_openBox hN idx.1 (spatialGLNode_mem_cartesianCellBox hN q idx.1 idx.2)
/-- Distinct multi-indices map to distinct composite spatial Gauss–Legendre nodes. -/
theorem injective_spatialGLNode {d : ℕ} {N_c : ℕ} (hN : 1 ≤ N_c) (q : ℕ) :
    Function.Injective (spatialGLNode (d := d) N_c q) := by
  intro ⟨α₁, j₁⟩ ⟨α₂, j₂⟩ heq
  have h1 := spatialGLNode_mem_cartesianCellBox hN q α₁ j₁
  have h2 := spatialGLNode_mem_cartesianCellBox hN q α₂ j₂; rw [heq] at h1
  have hα : α₁ = α₂ := by
    by_contra hne; exact Set.disjoint_left.mp (pairwise_disjoint_cartesianCellBox N_c hne) h1 h2
  subst hα
  exact Prod.ext rfl (funext fun r ↦ (Prod.ext_iff.mp (injective_compositeGLNode1D zero_lt_one hN q
    (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x r) heq))).2)
/-- Sum of composite spatial Gauss–Legendre weights over `[0, 1]^d` equals `1`. -/
theorem sum_spatialGLWeight {d : ℕ} {N_c q : ℕ} (hN : 1 ≤ N_c) (hq : 1 ≤ q) :
    ∑ idx : (Fin d → Fin N_c) × (Fin d → Fin q), spatialGLWeight N_c q idx = 1 := by
  have h1 : ∑ q' : Fin N_c × Fin q, compositeGLWeight1D 0 1 N_c q q' = 1 := by
    simpa using sum_compositeGLWeight1D 0 1 hN hq
  rw [Fintype.sum_prod_type]
  have hsep : (∑ α : Fin d → Fin N_c, ∑ j : Fin d → Fin q, spatialGLWeight N_c q (α, j)) =
      ∑ idx : Fin d → Fin N_c × Fin q, ∏ r : Fin d, compositeGLWeight1D 0 1 N_c q (idx r) := by
    let e : (Fin d → Fin N_c) × (Fin d → Fin q) ≃ (Fin d → Fin N_c × Fin q) :=
      { toFun := fun p r ↦ (p.1 r, p.2 r), invFun := fun g ↦ (fun r ↦ (g r).1, fun r ↦ (g r).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.sum_prod_type]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hprod : (∑ idx : Fin d → Fin N_c × Fin q,
        ∏ r : Fin d, compositeGLWeight1D 0 1 N_c q (idx r)) =
      ∏ _r : Fin d, ∑ q' : Fin N_c × Fin q, compositeGLWeight1D 0 1 N_c q q' :=
    (Fintype.prod_sum (fun (_ : Fin d) (q' : Fin N_c × Fin q) ↦
      compositeGLWeight1D 0 1 N_c q q')).symm
  rw [hsep, hprod, h1, Finset.prod_const_one]
/-- Nonnegativity of composite spatial Gauss–Legendre quadrature on nodal-nonnegative maps. -/
theorem spatialGLQuad_nonneg {d : ℕ} {N_c : ℕ} (hN : 1 ≤ N_c) (q : ℕ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ idx, 0 ≤ f (spatialGLNode N_c q idx)) :
    0 ≤ spatialGLQuad N_c q f :=
  Finset.sum_nonneg fun idx _ ↦ mul_nonneg (spatialGLWeight_pos hN q idx).le (hf idx)

/-- **Exact composite spatial Gauss–Legendre integration** for piecewise `𝒬_{2q - 1}` maps on
`(0, 1)^d`. -/
theorem spatialGLQuad_eq_integral_of_piecewise_coordPoly {d N_c q : ℕ} (hN : 1 ≤ N_c)
    (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (p : (Fin d → Fin N_c) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hp_mem : ∀ α, p α ∈ coordPolySubmodule (fun _ : Fin d ↦ 2 * q - 1))
    (hp_eq : ∀ α, Set.EqOn f (p α) (cartesianCellBox N_c α : Set (EuclideanSpace ℝ (Fin d)))) :
    IntegrableOn f (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d))) volume ∧ spatialGLQuad N_c q f =
        ∫ x in (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d))), f x := by
  have hcell_int : ∀ α : Fin d → Fin N_c,
      IntegrableOn f (cartesianCellBox N_c α : Set (EuclideanSpace ℝ (Fin d))) volume := fun α ↦
    ((((contDiff_of_mem_coordPolySubmodule (hp_mem α)).continuous).continuousOn.integrableOn_compact
      (isBounded_openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ)).isCompact_closure).mono_set
        ((SetLike.coe_subset_coe.mpr (cartesianCellBox_le_openBox hN α)).trans
          subset_closure)).congr_fun (fun x hx ↦ (hp_eq α hx).symm)
      (cartesianCellBox N_c α).isOpen.measurableSet
  have hf_int : IntegrableOn f (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d))) volume :=
    integrableOn_openBox_of_boxCellBox (fun _ ↦ zero_lt_one) (fun _ ↦ hN) hcell_int
  refine ⟨hf_int, ?_⟩
  rw [spatialGLQuad_eq_sum_cells, setIntegral_openBox_eq_sum_cartesianCellBox hN hf_int]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hab : ∀ r : Fin d,
      boxCellLower 0 1 (fun _ ↦ N_c) α r < boxCellUpper 0 1 (fun _ ↦ N_c) α r :=
    boxCellLower_lt_boxCellUpper (fun _ ↦ zero_lt_one) (fun _ ↦ hN) α
  have hcongr : boxGLQuad (boxCellLower 0 1 (fun _ ↦ N_c) α) (boxCellUpper 0 1 (fun _ ↦ N_c) α)
      q f = boxGLQuad (boxCellLower 0 1 (fun _ ↦ N_c) α)
        (boxCellUpper 0 1 (fun _ ↦ N_c) α) q (p α) :=
    Finset.sum_congr rfl fun j _ ↦ by congr 1; exact hp_eq α (boxGLNode_mem_openBox hab q j)
  rw [hcongr, boxGLQuad_exact_coordPoly hab hq (hp_mem α)]
  exact setIntegral_congr_fun (cartesianCellBox N_c α).isOpen.measurableSet
    fun x hx ↦ (hp_eq α hx).symm

/-- A nonnegative piecewise `𝒬_{2q - 1}` map with zero composite `q`-point spatial
Gauss–Legendre integral vanishes on every open spatial cell. -/
theorem eq_zero_on_cartesianCellBox_of_spatialGLQuad_eq_zero {d N_c q : ℕ} (hN : 1 ≤ N_c)
    (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (p : (Fin d → Fin N_c) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hp_mem : ∀ α, p α ∈ coordPolySubmodule (fun _ : Fin d ↦ 2 * q - 1))
    (hp_eq : ∀ α, Set.EqOn f (p α) (cartesianCellBox N_c α : Set (EuclideanSpace ℝ (Fin d))))
    (hf_nn : ∀ α, ∀ x ∈ cartesianCellBox N_c α, 0 ≤ f x)
    (hf_zero : spatialGLQuad N_c q f = 0) : ∀ α, ∀ x ∈ cartesianCellBox N_c α, f x = 0 := by
  obtain ⟨hf_int, hquad⟩ := spatialGLQuad_eq_integral_of_piecewise_coordPoly hN hq p hp_mem hp_eq
  rw [hf_zero, setIntegral_openBox_eq_sum_cartesianCellBox hN hf_int] at hquad
  have hcell_nn : ∀ α : Fin d → Fin N_c,
      0 ≤ ∫ x in (cartesianCellBox N_c α : Set (EuclideanSpace ℝ (Fin d))), f x :=
    fun α ↦ setIntegral_nonneg (cartesianCellBox N_c α).isOpen.measurableSet fun _ hx ↦ hf_nn α _ hx
  have hsum_zero := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦ hcell_nn α).mp hquad.symm
  intro α x hx
  have hf_cont : ContinuousOn f (cartesianCellBox N_c α : Set (EuclideanSpace ℝ (Fin d))) :=
    (contDiff_of_mem_coordPolySubmodule (hp_mem α)).continuous.continuousOn.congr (hp_eq α)
  have hf_int_cell : IntegrableOn f (cartesianCellBox N_c α :
      Set (EuclideanSpace ℝ (Fin d))) volume :=
    hf_int.mono_set (SetLike.coe_subset_coe.mpr (cartesianCellBox_le_openBox hN α))
  exact eq_zero_on_open_of_continuousOn_nonneg_integral_eq_zero
    hf_cont (hf_nn α) hf_int_cell (hsum_zero α (Finset.mem_univ α)) x hx

/-! ### Space-time hyperrectangle domain, cells, and composite Gauss–Legendre quadrature -/

/-- Space-time open hyperrectangle `Ω_T = (0, T) × (0, 1)^d ⊆ ℝ^{d + 1}`. -/
def spaceTimeBox (T : ℝ) (d : ℕ) : Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
  openBox 0 (Fin.cons (α := fun _ ↦ ℝ) T (fun _ : Fin d ↦ (1 : ℝ)))
theorem spaceTimeBox_def (T : ℝ) (d : ℕ) :
    spaceTimeBox T d = openBox 0 (Fin.cons (α := fun _ ↦ ℝ) T (fun _ : Fin d ↦ (1 : ℝ))) := rfl
/-- Temporal coordinate projection `p ↦ p 0` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
def timeCoord {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := p 0
theorem timeCoord_def {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1))) : timeCoord p = p 0 := rfl
@[grind =] theorem timeCoord_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1))) :
    timeCoord p = p 0 := rfl
/-- Spatial coordinate projection `p ↦ (p 1, ..., p d)` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
def spaceCoord {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d ↦ p r.succ)
theorem spaceCoord_def {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1))) :
    spaceCoord p = WithLp.toLp 2 (fun r : Fin d ↦ p r.succ) := rfl
@[simp, grind =] theorem spaceCoord_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin (d + 1)))
    (r : Fin d) : spaceCoord p r = p r.succ := rfl
/-- Pairing `(t, x) ↦ (t, x_0, ..., x_{d-1}) ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
def spaceTimePair {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t (fun r : Fin d ↦ x r))
theorem spaceTimePair_def {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimePair t x = WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t (fun r : Fin d ↦ x r)) := rfl
@[simp, grind =] theorem spaceTimePair_zero {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceTimePair t x 0 = t := rfl
@[simp, grind =] theorem spaceTimePair_succ {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (r : Fin d) : spaceTimePair t x r.succ = x r := rfl
@[simp, grind =] theorem timeCoord_spaceTimePair {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeCoord (spaceTimePair t x) = t := rfl
@[simp, grind =] theorem spaceCoord_spaceTimePair {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spaceCoord (spaceTimePair t x) = x := by ext r; simp
@[simp, grind =] theorem spaceTimePair_timeCoord_spaceCoord {d : ℕ}
    (p : EuclideanSpace ℝ (Fin (d + 1))) : spaceTimePair (timeCoord p) (spaceCoord p) = p := by
  ext i; induction i using Fin.cases <;> rfl
@[simp, grind =] theorem mem_spaceTimeBox_iff {T : ℝ} {d : ℕ}
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    p ∈ spaceTimeBox T d ↔ (0 < timeCoord p ∧ timeCoord p < T) ∧
      spaceCoord p ∈ openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) := by
  rw [spaceTimeBox_def, mem_openBox_iff, mem_openBox_iff, Fin.forall_fin_succ]; rfl

/-- Coordinatewise positivity of the upper endpoint vector `(T, 1, ..., 1)` when `0 < T`. -/
theorem spaceTimeUpper_pos {T : ℝ} (hT : 0 < T) (d : ℕ) (r : Fin (d + 1)) :
    (0 : Fin (d + 1) → ℝ) r < Fin.cons (α := fun _ ↦ ℝ) T (fun _ : Fin d ↦ (1 : ℝ)) r := by
  induction r using Fin.cases <;> simp [hT]
/-- Explicit characterization of the closure `[0, T] × [0, 1]^d` of `spaceTimeBox T d`. -/
theorem closure_spaceTimeBox_eq {T : ℝ} (hT : 0 < T) (d : ℕ) :
    closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) =
      {p : EuclideanSpace ℝ (Fin (d + 1)) | (0 ≤ timeCoord p ∧ timeCoord p ≤ T) ∧
        spaceCoord p ∈ closure (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
          Set (EuclideanSpace ℝ (Fin d)))} := by
  have h1 : closure (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d))) = {x | ∀ r : Fin d, 0 ≤ x r ∧ x r ≤ 1} :=
    closure_openBox_eq (fun _ : Fin d ↦ zero_lt_one)
  rw [spaceTimeBox_def, closure_openBox_eq (spaceTimeUpper_pos hT d)]
  ext p; simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, h1]; rfl
/-- Coordinatewise membership characterization for the closure of `spaceTimeBox T d`. -/
theorem mem_closure_spaceTimeBox_iff {T : ℝ} (hT : 0 < T) {d : ℕ}
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    p ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) ↔
      (0 ≤ timeCoord p ∧ timeCoord p ≤ T) ∧
        ∀ r : Fin d, 0 ≤ spaceCoord p r ∧ spaceCoord p r ≤ 1 := by
  have h1 : closure (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d))) = {x | ∀ r : Fin d, 0 ≤ x r ∧ x r ≤ 1} :=
    closure_openBox_eq (fun _ : Fin d ↦ zero_lt_one)
  rw [closure_spaceTimeBox_eq hT d, Set.mem_ofPred_eq, h1, Set.mem_ofPred_eq]
/-- A space-time pair `(t, x)` with `t ∈ [0, T]` and `x ∈ [0, 1]^d` lies in `closure Ω_T`. -/
theorem spaceTimePair_mem_closure_spaceTimeBox {T : ℝ} (hT : 0 < T) {d : ℕ} {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ closure (openBox (0 : Fin d → ℝ) (1 : Fin d → ℝ) :
      Set (EuclideanSpace ℝ (Fin d)))) :
    spaceTimePair t x ∈ closure (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  rw [closure_spaceTimeBox_eq hT d, Set.mem_ofPred_eq]; exact ⟨ht, by simpa using hx⟩

section SpaceTimeCells
variable (T : ℝ) {d : ℕ} (N_T N_s : ℕ) (j : Fin N_T) (α : Fin d → Fin N_s)
/-- Lower endpoints of the space-time cell `I_j × T_α`. -/
noncomputable def spaceTimeCellLower : Fin (d + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ)
  (uniformMeshNode 0 T N_T j.val) (fun r : Fin d ↦ uniformMeshNode 0 1 N_s (α r).val)
theorem spaceTimeCellLower_def : spaceTimeCellLower T N_T N_s j α = Fin.cons (α := fun _ ↦ ℝ)
    (uniformMeshNode 0 T N_T j.val) (fun r : Fin d ↦ uniformMeshNode 0 1 N_s (α r).val) := rfl
@[simp, grind =] theorem spaceTimeCellLower_zero :
    spaceTimeCellLower T N_T N_s j α 0 = uniformMeshNode 0 T N_T j.val := rfl
@[simp, grind =] theorem spaceTimeCellLower_succ (r : Fin d) :
    spaceTimeCellLower T N_T N_s j α r.succ = uniformMeshNode 0 1 N_s (α r).val := rfl
/-- Upper endpoints of the space-time cell `I_j × T_α`. -/
noncomputable def spaceTimeCellUpper : Fin (d + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ)
  (uniformMeshNode 0 T N_T (j.val + 1)) (fun r : Fin d ↦ uniformMeshNode 0 1 N_s ((α r).val + 1))
theorem spaceTimeCellUpper_def : spaceTimeCellUpper T N_T N_s j α = Fin.cons (α := fun _ ↦ ℝ)
    (uniformMeshNode 0 T N_T (j.val + 1))
    (fun r : Fin d ↦ uniformMeshNode 0 1 N_s ((α r).val + 1)) := rfl
@[simp, grind =] theorem spaceTimeCellUpper_zero :
    spaceTimeCellUpper T N_T N_s j α 0 = uniformMeshNode 0 T N_T (j.val + 1) := rfl
@[simp, grind =] theorem spaceTimeCellUpper_succ (r : Fin d) :
    spaceTimeCellUpper T N_T N_s j α r.succ = uniformMeshNode 0 1 N_s ((α r).val + 1) := rfl
/-- Open space-time cell `K_{j, α} = I_j × T_α ⊆ Ω_T`. -/
noncomputable def spaceTimeCellBox : Opens (EuclideanSpace ℝ (Fin (d + 1))) :=
  openBox (spaceTimeCellLower T N_T N_s j α) (spaceTimeCellUpper T N_T N_s j α)
theorem spaceTimeCellBox_def : spaceTimeCellBox T N_T N_s j α =
    openBox (spaceTimeCellLower T N_T N_s j α) (spaceTimeCellUpper T N_T N_s j α) := rfl
@[simp, grind =] theorem mem_spaceTimeCellBox_iff (p : EuclideanSpace ℝ (Fin (d + 1))) :
    p ∈ spaceTimeCellBox T N_T N_s j α ↔ (uniformMeshNode 0 T N_T j.val < timeCoord p ∧
      timeCoord p < uniformMeshNode 0 T N_T (j.val + 1)) ∧
      spaceCoord p ∈ cartesianCellBox N_s α := by
  rw [spaceTimeCellBox_def, mem_openBox_iff, Fin.forall_fin_succ, mem_cartesianCellBox_iff]; rfl
end SpaceTimeCells

/-- Coordinatewise cell count vector `(N_T, N_s, ..., N_s)` for the space-time mesh. -/
def spaceTimeCounts (N_T N_s d : ℕ) : Fin (d + 1) → ℕ :=
  Fin.cons (α := fun _ ↦ ℕ) N_T (fun _ ↦ N_s)
theorem spaceTimeCounts_def (N_T N_s d : ℕ) :
    spaceTimeCounts N_T N_s d = Fin.cons (α := fun _ ↦ ℕ) N_T (fun _ ↦ N_s) := rfl
@[simp, grind =] theorem spaceTimeCounts_zero (N_T N_s d : ℕ) :
    spaceTimeCounts N_T N_s d 0 = N_T := rfl
@[simp, grind =] theorem spaceTimeCounts_succ (N_T N_s d : ℕ) (r : Fin d) :
    spaceTimeCounts N_T N_s d r.succ = N_s := rfl
/-- Positivity of every coordinate count in `spaceTimeCounts` when `1 ≤ N_T` and `1 ≤ N_s`. -/
theorem spaceTimeCounts_pos {N_T N_s : ℕ} (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (d : ℕ)
    (r : Fin (d + 1)) : 1 ≤ spaceTimeCounts N_T N_s d r := by
  induction r using Fin.cases with
  | zero => rw [spaceTimeCounts_zero]; exact hNT
  | succ i => rw [spaceTimeCounts_succ]; exact hNs

/-- Dependent multi-index embedding of `(j, α)` into `∀ r, Fin (spaceTimeCounts N_T N_s d r)`. -/
def spaceTimeCellIdx {d N_T N_s : ℕ} (j : Fin N_T) (α : Fin d → Fin N_s) :
    ∀ r : Fin (d + 1), Fin (spaceTimeCounts N_T N_s d r) :=
  Fin.cases (motive := fun r ↦ Fin (spaceTimeCounts N_T N_s d r))
    (Fin.cast (spaceTimeCounts_zero N_T N_s d).symm j)
    (fun i ↦ Fin.cast (spaceTimeCounts_succ N_T N_s d i).symm (α i))
theorem spaceTimeCellIdx_def {d N_T N_s : ℕ} (j : Fin N_T) (α : Fin d → Fin N_s) :
    spaceTimeCellIdx j α = Fin.cases (motive := fun r ↦ Fin (spaceTimeCounts N_T N_s d r))
      (Fin.cast (spaceTimeCounts_zero N_T N_s d).symm j)
      (fun i ↦ Fin.cast (spaceTimeCounts_succ N_T N_s d i).symm (α i)) := rfl
@[simp, grind =] theorem spaceTimeCellIdx_zero {d N_T N_s : ℕ} (j : Fin N_T)
    (α : Fin d → Fin N_s) : (spaceTimeCellIdx j α 0).val = j.val := rfl
@[simp, grind =] theorem spaceTimeCellIdx_succ {d N_T N_s : ℕ} (j : Fin N_T)
    (α : Fin d → Fin N_s) (r : Fin d) : (spaceTimeCellIdx j α r.succ).val = (α r).val := rfl

/-- Identification of `spaceTimeCellBox` with the uniform partition cell `boxCellBox`. -/
theorem spaceTimeCellBox_eq_boxCellBox (T : ℝ) {d : ℕ} (N_T N_s : ℕ) (j : Fin N_T)
    (α : Fin d → Fin N_s) : spaceTimeCellBox T N_T N_s j α = boxCellBox 0
      (Fin.cons (α := fun _ ↦ ℝ) T (fun _ : Fin d ↦ (1 : ℝ)))
      (spaceTimeCounts N_T N_s d) (spaceTimeCellIdx j α) := by
  apply SetLike.ext; intro p
  rw [mem_spaceTimeCellBox_iff, mem_boxCellBox_iff, Fin.forall_fin_succ, mem_cartesianCellBox_iff]
  simp only [boxCellLower_def, boxCellUpper_def, Fin.cons_zero, Fin.cons_succ,
    spaceTimeCellIdx_zero, spaceTimeCellIdx_succ, spaceTimeCounts_zero, spaceTimeCounts_succ]; rfl

/-- Equivalence between pairs `(j, α)` and dependent box-partition cell indices. -/
def spaceTimeCellEquiv (d N_T N_s : ℕ) :
    (Fin N_T × (Fin d → Fin N_s)) ≃ (∀ r : Fin (d + 1), Fin (spaceTimeCounts N_T N_s d r)) where
  toFun p := spaceTimeCellIdx p.1 p.2
  invFun f := (Fin.cast (spaceTimeCounts_zero N_T N_s d) (f 0),
    fun r ↦ Fin.cast (spaceTimeCounts_succ N_T N_s d r) (f r.succ))
  left_inv _ := Prod.ext (Fin.ext rfl) (funext fun _ ↦ Fin.ext rfl)
  right_inv f := funext fun r ↦ by
    induction r using Fin.cases with | zero => exact Fin.ext rfl | succ _ => exact Fin.ext rfl
@[simp, grind =] theorem spaceTimeCellEquiv_apply (d N_T N_s : ℕ)
    (p : Fin N_T × (Fin d → Fin N_s)) : spaceTimeCellEquiv d N_T N_s p = spaceTimeCellIdx p.1 p.2 :=
  rfl

/-- Every open space-time cell `spaceTimeCellBox T N_T N_s j α` lies in `spaceTimeBox T d`. -/
theorem spaceTimeCellBox_le_spaceTimeBox {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (j : Fin N_T) (α : Fin d → Fin N_s) :
    spaceTimeCellBox T N_T N_s j α ≤ spaceTimeBox T d := by
  rw [spaceTimeCellBox_eq_boxCellBox, spaceTimeBox_def]
  exact boxCellBox_le_openBox (spaceTimeUpper_pos hT d)
    (spaceTimeCounts_pos hNT hNs d) (spaceTimeCellIdx j α)
/-- Strict inequality between lower and upper endpoints on every space-time cell. -/
theorem spaceTimeCellLower_lt_spaceTimeCellUpper {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (j : Fin N_T) (α : Fin d → Fin N_s) (r : Fin (d + 1)) :
    spaceTimeCellLower T N_T N_s j α r < spaceTimeCellUpper T N_T N_s j α r := by
  have h := boxCellLower_lt_boxCellUpper (spaceTimeUpper_pos hT d)
    (spaceTimeCounts_pos hNT hNs d) (spaceTimeCellIdx j α) r
  induction r using Fin.cases <;> simpa [boxCellLower_def, boxCellUpper_def] using h
/-- Distinct open space-time cells are pairwise disjoint. -/
theorem pairwise_disjoint_spaceTimeCellBox {T : ℝ} (hT : 0 < T) {d : ℕ} (N_T N_s : ℕ) :
    Pairwise fun c₁ c₂ : Fin N_T × (Fin d → Fin N_s) ↦ Disjoint (spaceTimeCellBox T N_T N_s c₁.1
      c₁.2 : Set (EuclideanSpace ℝ (Fin (d + 1)))) (spaceTimeCellBox T N_T N_s c₂.1 c₂.2 :
      Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  intro c₁ c₂ hne; rw [spaceTimeCellBox_eq_boxCellBox, spaceTimeCellBox_eq_boxCellBox]
  exact pairwise_disjoint_boxCellBox (spaceTimeUpper_pos hT d) (spaceTimeCounts N_T N_s d)
    ((spaceTimeCellEquiv d N_T N_s).injective.ne hne)
/-- Additivity of the Lebesgue integral over `Ω_T` across open space-time cells. -/
theorem setIntegral_spaceTimeBox_eq_sum_cells {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : IntegrableOn f (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume) :
    ∫ p in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))), f p =
      ∑ j : Fin N_T, ∑ α : Fin d → Fin N_s,
        ∫ p in (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1)))), f p := by
  rw [spaceTimeBox_def] at hf ⊢
  have heq := Fintype.sum_equiv (spaceTimeCellEquiv d N_T N_s)
    (fun c ↦ ∫ p in (spaceTimeCellBox T N_T N_s c.1 c.2 :
      Set (EuclideanSpace ℝ (Fin (d + 1)))), f p)
    (fun γ ↦ ∫ p in (boxCellBox 0 (Fin.cons (α := fun _ ↦ ℝ) T (fun _ : Fin d ↦ (1 : ℝ)))
      (spaceTimeCounts N_T N_s d) γ : Set (EuclideanSpace ℝ (Fin (d + 1)))), f p)
    (fun c ↦ by simp only [spaceTimeCellEquiv_apply]; rw [spaceTimeCellBox_eq_boxCellBox])
  rw [setIntegral_openBox_eq_sum_boxCellBox (spaceTimeUpper_pos hT d)
    (spaceTimeCounts_pos hNT hNs d) hf, ← heq, Fintype.sum_prod_type]
/-- Integrability on `Ω_T` follows from integrability on every open space-time cell. -/
theorem integrableOn_spaceTimeBox_of_cells {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ∀ j : Fin N_T, ∀ α : Fin d → Fin N_s, IntegrableOn f (spaceTimeCellBox T N_T N_s j α :
      Set (EuclideanSpace ℝ (Fin (d + 1)))) volume) :
    IntegrableOn f (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume := by
  rw [spaceTimeBox_def]
  refine integrableOn_openBox_of_boxCellBox (spaceTimeUpper_pos hT d)
    (spaceTimeCounts_pos hNT hNs d) fun γ ↦ ?_
  let c := (spaceTimeCellEquiv d N_T N_s).symm γ
  have hγ : spaceTimeCellIdx c.1 c.2 = γ := (spaceTimeCellEquiv_apply d N_T N_s c).symm.trans
    ((spaceTimeCellEquiv d N_T N_s).apply_symm_apply γ)
  rw [← hγ, ← spaceTimeCellBox_eq_boxCellBox]; exact hf c.1 c.2

section SpaceTimeGL
variable (T : ℝ) {d : ℕ} (N_T N_s q : ℕ)
/-- Space-time composite `q`-point Gauss–Legendre node on `[0, T] × [0, 1]^d`. -/
noncomputable def spaceTimeGLNode
    (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  spaceTimePair (compositeGLNode1D 0 T N_T q idx.1) (spatialGLNode N_s q idx.2)
theorem spaceTimeGLNode_def (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    spaceTimeGLNode T N_T N_s q idx =
      spaceTimePair (compositeGLNode1D 0 T N_T q idx.1) (spatialGLNode N_s q idx.2) := rfl
@[grind =] theorem timeCoord_spaceTimeGLNode
    (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    timeCoord (spaceTimeGLNode T N_T N_s q idx) = compositeGLNode1D 0 T N_T q idx.1 := rfl
@[simp, grind =] theorem spaceTimeGLNode_zero
    (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    spaceTimeGLNode T N_T N_s q idx 0 = compositeGLNode1D 0 T N_T q idx.1 := rfl
@[simp, grind =] theorem spaceCoord_spaceTimeGLNode
    (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    spaceCoord (spaceTimeGLNode T N_T N_s q idx) = spatialGLNode N_s q idx.2 :=
  spaceCoord_spaceTimePair _ _
/-- Space-time composite `q`-point Gauss–Legendre weight on `[0, T] × [0, 1]^d`. -/
noncomputable def spaceTimeGLWeight
    (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) : ℝ :=
  compositeGLWeight1D 0 T N_T q idx.1 * spatialGLWeight N_s q idx.2
theorem spaceTimeGLWeight_def (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    spaceTimeGLWeight T N_T N_s q idx =
      compositeGLWeight1D 0 T N_T q idx.1 * spatialGLWeight N_s q idx.2 := rfl
@[simp, grind =] theorem spaceTimeGLWeight_apply
    (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    spaceTimeGLWeight T N_T N_s q idx =
      compositeGLWeight1D 0 T N_T q idx.1 * spatialGLWeight N_s q idx.2 := rfl
/-- Evaluation of the composite `q`-point space-time Gauss–Legendre rule on `[0, T] × [0, 1]^d`. -/
noncomputable def spaceTimeGLQuad (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ :=
  ∑ idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q)),
    spaceTimeGLWeight T N_T N_s q idx * f (spaceTimeGLNode T N_T N_s q idx)
theorem spaceTimeGLQuad_def (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    spaceTimeGLQuad T N_T N_s q f =
      ∑ idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q)),
        spaceTimeGLWeight T N_T N_s q idx * f (spaceTimeGLNode T N_T N_s q idx) := rfl
@[simp, grind =] theorem spaceTimeGLQuad_apply (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    spaceTimeGLQuad T N_T N_s q f =
      ∑ idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q)),
        spaceTimeGLWeight T N_T N_s q idx * f (spaceTimeGLNode T N_T N_s q idx) := rfl
/-- Composite space-time Gauss–Legendre quadrature of zero vanishes. -/
theorem spaceTimeGLQuad_zero : spaceTimeGLQuad (d := d) T N_T N_s q (fun _ ↦ 0) = 0 := by simp
/-- Additivity of composite space-time Gauss–Legendre quadrature. -/
theorem spaceTimeGLQuad_add (f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    spaceTimeGLQuad T N_T N_s q (fun p ↦ f p + g p) =
      spaceTimeGLQuad T N_T N_s q f + spaceTimeGLQuad T N_T N_s q g := by
  simp only [spaceTimeGLQuad_apply, mul_add, Finset.sum_add_distrib]
/-- Subtractivity of composite space-time Gauss–Legendre quadrature. -/
theorem spaceTimeGLQuad_sub (f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    spaceTimeGLQuad T N_T N_s q (fun p ↦ f p - g p) =
      spaceTimeGLQuad T N_T N_s q f - spaceTimeGLQuad T N_T N_s q g := by
  simp only [spaceTimeGLQuad_apply, mul_sub, Finset.sum_sub_distrib]
/-- Scalar homogeneity of composite space-time Gauss–Legendre quadrature. -/
theorem spaceTimeGLQuad_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    spaceTimeGLQuad T N_T N_s q (fun p ↦ c * f p) = c * spaceTimeGLQuad T N_T N_s q f := by
  simp only [spaceTimeGLQuad_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Congruence of composite space-time Gauss–Legendre quadrature on its nodes. -/
theorem spaceTimeGLQuad_congr {f g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (h : ∀ idx, f (spaceTimeGLNode T N_T N_s q idx) = g (spaceTimeGLNode T N_T N_s q idx)) :
    spaceTimeGLQuad T N_T N_s q f = spaceTimeGLQuad T N_T N_s q g :=
  Finset.sum_congr rfl fun idx _ ↦ by rw [h idx]
end SpaceTimeGL

/-- Positivity of every composite space-time Gauss–Legendre quadrature weight. -/
theorem spaceTimeGLWeight_pos {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (q : ℕ) (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    0 < spaceTimeGLWeight T N_T N_s q idx :=
  mul_pos (compositeGLWeight1D_pos hT hNT q idx.1) (spatialGLWeight_pos hNs q idx.2)
/-- Each composite space-time Gauss–Legendre node lies in its open space-time cell. -/
theorem spaceTimeGLNode_mem_cell {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (q : ℕ) (j : Fin N_T) (qt : Fin q) (α : Fin d → Fin N_s)
    (qx : Fin d → Fin q) :
    spaceTimeGLNode T N_T N_s q ((j, qt), (α, qx)) ∈ spaceTimeCellBox T N_T N_s j α :=
  (mem_spaceTimeCellBox_iff T N_T N_s j α _).mpr
    ⟨compositeGLNode1D_mem_Ioo_cell hT hNT q (j, qt),
      spatialGLNode_mem_cartesianCellBox hNs q α qx⟩
/-- Each composite space-time Gauss–Legendre node lies in `spaceTimeBox T d`. -/
theorem spaceTimeGLNode_mem_spaceTimeBox {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (q : ℕ) (idx : (Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) :
    spaceTimeGLNode T N_T N_s q idx ∈ spaceTimeBox T d :=
  spaceTimeCellBox_le_spaceTimeBox hT hNT hNs idx.1.1 idx.2.1
    (spaceTimeGLNode_mem_cell hT hNT hNs q idx.1.1 idx.1.2 idx.2.1 idx.2.2)
/-- Distinct space-time multi-indices map to distinct composite Gauss–Legendre nodes. -/
theorem injective_spaceTimeGLNode {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (q : ℕ) :
    Function.Injective (spaceTimeGLNode T (d := d) N_T N_s q) := fun _ _ heq ↦
  Prod.ext (injective_compositeGLNode1D hT hNT q (congrArg timeCoord heq))
    (injective_spatialGLNode hNs q (congrArg spaceCoord heq))
/-- Nonnegativity of composite space-time Gauss–Legendre quadrature on nodal-nonnegative maps. -/
theorem spaceTimeGLQuad_nonneg {T : ℝ} (hT : 0 < T) {d N_T N_s : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (q : ℕ) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : ∀ idx, 0 ≤ f (spaceTimeGLNode T N_T N_s q idx)) :
    0 ≤ spaceTimeGLQuad T N_T N_s q f :=
  Finset.sum_nonneg fun idx _ ↦ mul_nonneg (spaceTimeGLWeight_pos hT hNT hNs q idx).le (hf idx)

private def spaceTimeLocalEquiv (d N_T N_s q : ℕ) :
    ((Fin N_T × Fin q) × ((Fin d → Fin N_s) × (Fin d → Fin q))) ≃
      ((Fin N_T × (Fin d → Fin N_s)) × (Fin (d + 1) → Fin q)) where
  toFun idx := ((idx.1.1, idx.2.1), Fin.cons idx.1.2 idx.2.2)
  invFun p := ((p.1.1, p.2 0), (p.1.2, fun r ↦ p.2 r.succ))
  left_inv idx := by rcases idx with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
  right_inv p := by
    rcases p with ⟨⟨_, _⟩, v⟩; refine Prod.ext rfl (funext fun r ↦ ?_)
    induction r using Fin.cases <;> rfl

/-- Decomposition of `spaceTimeGLQuad` as the double sum of cellwise `boxGLQuad` rules. -/
theorem spaceTimeGLQuad_eq_sum_cells (T : ℝ) {d : ℕ} (N_T N_s q : ℕ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    spaceTimeGLQuad T N_T N_s q f = ∑ j : Fin N_T, ∑ α : Fin d → Fin N_s,
      boxGLQuad (spaceTimeCellLower T N_T N_s j α) (spaceTimeCellUpper T N_T N_s j α) q f := by
  rw [spaceTimeGLQuad_apply, Fintype.sum_equiv (spaceTimeLocalEquiv d N_T N_s q) _
    (fun p ↦ boxGLWeight (spaceTimeCellLower T N_T N_s p.1.1 p.1.2)
        (spaceTimeCellUpper T N_T N_s p.1.1 p.1.2) q p.2 *
      f (boxGLNode (spaceTimeCellLower T N_T N_s p.1.1 p.1.2)
        (spaceTimeCellUpper T N_T N_s p.1.1 p.1.2) q p.2))
    fun idx ↦ ?_]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; rfl
  · rcases idx with ⟨⟨j, qt⟩, ⟨α, qx⟩⟩
    have hw : spaceTimeGLWeight T N_T N_s q ((j, qt), (α, qx)) =
        boxGLWeight (spaceTimeCellLower T N_T N_s j α)
          (spaceTimeCellUpper T N_T N_s j α) q (Fin.cons qt qx) := by
      rw [spaceTimeGLWeight_apply, boxGLWeight_def, Fin.prod_univ_succ,
        spaceTimeCellLower_zero, spaceTimeCellUpper_zero, compositeGLWeight1D_def]; congr 1
    have hn : spaceTimeGLNode T N_T N_s q ((j, qt), (α, qx)) =
        boxGLNode (spaceTimeCellLower T N_T N_s j α)
          (spaceTimeCellUpper T N_T N_s j α) q (Fin.cons qt qx) := by
      ext r; induction r using Fin.cases with
      | zero => rw [spaceTimeGLNode_def, spaceTimePair_zero, boxGLNode_apply,
          compositeGLNode1D_def, spaceTimeCellLower_zero, spaceTimeCellUpper_zero]; rfl
      | succ i => rw [spaceTimeGLNode_def, spaceTimePair_succ, spatialGLNode_apply, boxGLNode_apply,
          compositeGLNode1D_def, spaceTimeCellLower_succ, spaceTimeCellUpper_succ]; rfl
    change spaceTimeGLWeight T N_T N_s q ((j, qt), (α, qx)) *
        f (spaceTimeGLNode T N_T N_s q ((j, qt), (α, qx))) =
      boxGLWeight (spaceTimeCellLower T N_T N_s j α)
          (spaceTimeCellUpper T N_T N_s j α) q (Fin.cons qt qx) *
        f (boxGLNode (spaceTimeCellLower T N_T N_s j α)
          (spaceTimeCellUpper T N_T N_s j α) q (Fin.cons qt qx))
    rw [hw, hn]

/-- **Exact composite space-time Gauss–Legendre integration** for piecewise `𝒬_{2q - 1}` maps on
`spaceTimeBox T d`. -/
theorem spaceTimeGLQuad_eq_integral_of_piecewise_coordPoly {T : ℝ} (hT : 0 < T) {d N_T N_s q : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s) (hq : 1 ≤ q) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (p : Fin N_T → (Fin d → Fin N_s) → (EuclideanSpace ℝ (Fin (d + 1)) → ℝ))
    (hp_mem : ∀ j α, p j α ∈ coordPolySubmodule (fun _ : Fin (d + 1) ↦ 2 * q - 1))
    (hp_eq : ∀ j α, Set.EqOn f (p j α)
      (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    IntegrableOn f (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume ∧
      spaceTimeGLQuad T N_T N_s q f =
        ∫ x in (spaceTimeBox T d : Set (EuclideanSpace ℝ (Fin (d + 1)))), f x := by
  have hcell_int : ∀ j α, IntegrableOn f
      (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1)))) volume := fun j α ↦
    ((((contDiff_of_mem_coordPolySubmodule (hp_mem j α)).continuous).continuousOn
      |>.integrableOn_compact (μ := volume) (isBounded_openBox (spaceTimeCellLower T N_T N_s j α)
        (spaceTimeCellUpper T N_T N_s j α)).isCompact_closure).mono_set
          subset_closure).congr_fun (fun x hx ↦ (hp_eq j α hx).symm)
      (spaceTimeCellBox T N_T N_s j α).isOpen.measurableSet
  have hf_int := integrableOn_spaceTimeBox_of_cells hT hNT hNs hcell_int
  refine ⟨hf_int, ?_⟩
  rw [spaceTimeGLQuad_eq_sum_cells, setIntegral_spaceTimeBox_eq_sum_cells hT hNT hNs hf_int]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  have hab := spaceTimeCellLower_lt_spaceTimeCellUpper hT hNT hNs j α
  have hcongr : boxGLQuad (spaceTimeCellLower T N_T N_s j α)
      (spaceTimeCellUpper T N_T N_s j α) q f =
      boxGLQuad (spaceTimeCellLower T N_T N_s j α) (spaceTimeCellUpper T N_T N_s j α) q (p j α) :=
    Finset.sum_congr rfl fun m _ ↦ by congr 1; exact hp_eq j α (boxGLNode_mem_openBox hab q m)
  rw [hcongr, boxGLQuad_exact_coordPoly hab hq (hp_mem j α)]
  exact setIntegral_congr_fun (spaceTimeCellBox T N_T N_s j α).isOpen.measurableSet
    fun x hx ↦ (hp_eq j α hx).symm

/-- Restricting a space-time polynomial in `𝒬_k` to a fixed time slice `t = T` produces a
spatial polynomial in `𝒬_k`. -/
theorem comp_spaceTimePair_mem_coordPolySubmodule {d k : ℕ} (T : ℝ)
    {p : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hp : p ∈ coordPolySubmodule (fun _ : Fin (d + 1) ↦ k)) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ p (spaceTimePair T x)) ∈
      coordPolySubmodule (fun _ : Fin d ↦ k) := by
  rw [coordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_
    (by convert (coordPolySubmodule (fun _ : Fin d ↦ k)).zero_mem using 1)
    (fun _ _ _ _ ihf ihg ↦ Submodule.add_mem _ ihf ihg)
    (fun c _ _ ihf ↦ Submodule.smul_mem _ c ihf) hp
  rintro _ ⟨α, hα, rfl⟩
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ monomialFun α (spaceTimePair T x)) =
      T ^ α 0 • monomialFun (fun r : Fin d ↦ α r.succ) := by
    ext x; simp only [monomialFun_def, Fin.prod_univ_succ, spaceTimePair_zero, spaceTimePair_succ,
      Pi.smul_apply, smul_eq_mul]
  rw [hfun]; exact Submodule.smul_mem _ _ (monomialFun_mem_coordPolySubmodule fun r ↦ hα r.succ)

end Papers.arxiv_2306_06287
