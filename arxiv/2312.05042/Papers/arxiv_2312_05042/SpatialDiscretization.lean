module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Selçuk Kutluay, Nuri Murat Yağmurlu, Ali Sercan Karakaş, "A Robust Septic Hermite Collocation
technique for Dirichlet Boundary Condition Heat Conduction Equation", arXiv:2312.05042 (v1)
(2023-12-08), https://arxiv.org/abs/2312.05042v1. Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Interpolation.HermiteCollocation.Spline
public import Papers.arxiv_2312_05042.Errata

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Spatial Discretization for the Septic Hermite Collocation Method

Formalization of Section 3 ("Spatial discretization", lines 229–347) and the accompanying
Legendre/Chebyshev collocation node definitions (Abstract line 81; Section 5 line 558) from
Kutluay, Yağmurlu, and Karakaş (`arXiv:2312.05042v1`), building on the uniform-mesh global
$C^1$ septic Hermite spline infrastructure and 6-point Gauss–Legendre node theory.

## Main declarations

- **Uniform partition and element collocation points**:
  - `PDE.SepticHermiteCollocation.collocPoint`,
    `PDE.SepticHermiteCollocation.collocPoint_def`,
    `PDE.SepticHermiteCollocation.collocPoint_mem_elem_Ioo`,
    `PDE.SepticHermiteCollocation.collocPoint_mem_Ioo`,
    `PDE.SepticHermiteCollocation.collocPoint_mem_elemCell`,
    `PDE.SepticHermiteCollocation.collocPoint_mem_Icc`,
    `PDE.SepticHermiteCollocation.localCoord_collocPoint`,
    `PDE.SepticHermiteCollocation.collocPoint_strictMono`,
    `PDE.SepticHermiteCollocation.collocPoint_lt_of_elem_lt`,
    `PDE.SepticHermiteCollocation.meshStep_zero_left`,
    `PDE.SepticHermiteCollocation.meshNode_zero_left`.
- **6-point Gauss–Legendre collocation nodes (SHCM-L)**:
  - `PDE.SepticHermiteCollocation.shcmLegendreNodes`,
    `PDE.SepticHermiteCollocation.shcmLegendreNodes_def`,
    `PDE.SepticHermiteCollocation.shcmLegendreNodes_apply`,
    `PDE.SepticHermiteCollocation.strictMono_shcmLegendreNodes`,
    `PDE.SepticHermiteCollocation.injective_shcmLegendreNodes`,
    `PDE.SepticHermiteCollocation.shcmLegendreNodes_mem_Ioo`,
    `PDE.SepticHermiteCollocation.shcmLegendreNodes_mem_Icc`,
    `PDE.SepticHermiteCollocation.eval_shiftedLegendreReal_shcmLegendreNodes`,
    `PDE.SepticHermiteCollocation.shcmLegendreNodes_rev`,
    `PDE.SepticHermiteCollocation.shiftedLegendreReal_six_eq`,
    `PDE.SepticHermiteCollocation.paperLegendreNodesApprox`,
    `PDE.SepticHermiteCollocation.paperLegendreNodesApprox_def`,
    `PDE.SepticHermiteCollocation.paperLegendreNodesApprox_rev`,
    `PDE.SepticHermiteCollocation.abs_shcmLegendreNodes_sub_paperApprox_le`.
- **6-point shifted Chebyshev collocation nodes (SHCM-C)**:
  - `PDE.SepticHermiteCollocation.shcmChebyshevNodes`,
    `PDE.SepticHermiteCollocation.shcmChebyshevNodes_def`,
    `PDE.SepticHermiteCollocation.shcmChebyshevNodes_apply`,
    `PDE.SepticHermiteCollocation.shcmChebyshevNodes_zero_eq`,
    `PDE.SepticHermiteCollocation.shcmChebyshevNodes_five_eq`,
    `PDE.SepticHermiteCollocation.strictMono_shcmChebyshevNodes`,
    `PDE.SepticHermiteCollocation.injective_shcmChebyshevNodes`,
    `PDE.SepticHermiteCollocation.shcmChebyshevNodes_mem_Ioo`,
    `PDE.SepticHermiteCollocation.shcmChebyshevNodes_mem_Icc`,
    `PDE.SepticHermiteCollocation.shcmChebyshevNodes_rev`,
    `PDE.SepticHermiteCollocation.eval_chebyshev_T_six_shcmChebyshevNodes`.
- **Basis correspondence ($H_1..H_8$, $A_1..A_8$, $B_1..B_8$) and Eq. (5) scaling identities**:
  - `PDE.SepticHermiteCollocation.septicBasis_eval_paper`,
    `PDE.SepticHermiteCollocation.septicBasisDeriv_eval_paper`,
    `PDE.SepticHermiteCollocation.septicBasisSecondDeriv_eval_paper`,
    `PDE.SepticHermiteCollocation.septicBasisSecondDeriv_one_eq_repairedB2`,
    `PDE.SepticHermiteCollocation.paperEqFive_eval`,
    `PDE.SepticHermiteCollocation.paperEqFive_deriv`,
    `PDE.SepticHermiteCollocation.paperEqFive_deriv_eq`,
    `PDE.SepticHermiteCollocation.paperEqFive_secondDeriv`,
    `PDE.SepticHermiteCollocation.paperEqFive_iteratedDeriv`,
    `PDE.SepticHermiteCollocation.paperEqFive_spline_iteratedDeriv`.
- **Global $C^1$ regularity, reproduction summary, and concrete instantiations**:
  - `PDE.SepticHermiteCollocation.spatialSpline_c1_regularity`,
    `PDE.SepticHermiteCollocation.septicSpline_partition_of_unity`,
    `PDE.SepticHermiteCollocation.septicSpline_unitInterval_reproduce_poly`,
    `PDE.SepticHermiteCollocation.collocPoint_unit_one`,
    `PDE.SepticHermiteCollocation.shcmUnitInterval_legendre_eqFive`,
    `PDE.SepticHermiteCollocation.shcmUnitInterval_chebyshev_eqFive`,
    `PDE.SepticHermiteCollocation.shcmUnitInterval_twoElem_dirichlet_eqFive`.

## Source correspondence

All references are to compiled `main.tex` (`arXiv:2312.05042v1`):
- Section 3 (`lines 235–241`, uniform spatial partition on $[x_l, x_r]$ and $[0, L]$):
  `NumericalAnalysis.HermiteCollocation.meshStep`, `NumericalAnalysis.HermiteCollocation.meshNode`,
  `NumericalAnalysis.HermiteCollocation.elemCell`,
  `NumericalAnalysis.HermiteCollocation.localCoord`, `PDE.SepticHermiteCollocation.collocPoint`,
  `PDE.SepticHermiteCollocation.meshStep_zero_left`,
  `PDE.SepticHermiteCollocation.meshNode_zero_left`.
- Section 3 (`lines 253–260`, 6-point Gauss–Legendre collocation nodes $\xi_1, \dots, \xi_6$):
  `PDE.SepticHermiteCollocation.shcmLegendreNodes`,
  `PDE.SepticHermiteCollocation.shcmLegendreNodes_rev`,
  `PDE.SepticHermiteCollocation.shiftedLegendreReal_six_eq`,
  `PDE.SepticHermiteCollocation.paperLegendreNodesApprox`,
  `PDE.SepticHermiteCollocation.abs_shcmLegendreNodes_sub_paperApprox_le`.
- Abstract (`line 81`) and Section 5 (`line 558`, 6-point shifted Chebyshev collocation nodes):
  `PDE.SepticHermiteCollocation.shcmChebyshevNodes`,
  `PDE.SepticHermiteCollocation.shcmChebyshevNodes_zero_eq`,
  `PDE.SepticHermiteCollocation.shcmChebyshevNodes_five_eq`,
  `PDE.SepticHermiteCollocation.shcmChebyshevNodes_rev`,
  `PDE.SepticHermiteCollocation.eval_chebyshev_T_six_shcmChebyshevNodes`.
- Section 3 (`lines 262–316`, explicit septic Hermite basis $H_1..H_8$, $A_1..A_8$, $B_1..B_8$):
  `PDE.SepticHermiteCollocation.septicBasis_eval_paper`,
  `PDE.SepticHermiteCollocation.septicBasisDeriv_eval_paper`,
  `PDE.SepticHermiteCollocation.septicBasisSecondDeriv_eval_paper`,
  `PDE.SepticHermiteCollocation.septicBasisSecondDeriv_one_eq_repairedB2`.
- Section 3 (, `lines 317–333`, scaled collocation evaluation identities):
  `PDE.SepticHermiteCollocation.paperEqFive_eval`,
  `PDE.SepticHermiteCollocation.paperEqFive_deriv`,
  `PDE.SepticHermiteCollocation.paperEqFive_deriv_eq`,
  `PDE.SepticHermiteCollocation.paperEqFive_secondDeriv`,
  `PDE.SepticHermiteCollocation.paperEqFive_iteratedDeriv`,
  `PDE.SepticHermiteCollocation.paperEqFive_spline_iteratedDeriv`,
  `PDE.SepticHermiteCollocation.spatialSpline_c1_regularity`,
  `PDE.SepticHermiteCollocation.septicSpline_partition_of_unity`,
  `PDE.SepticHermiteCollocation.septicSpline_unitInterval_reproduce_poly`.

## Formalization Notes

- **Sign discrepancy in $B_2(\xi)$** (Section 3, lines 300–301): the printed formula carries
  $+1080\xi^4$ instead of $-1080\xi^4$; formalized with counterexample and repaired identity
  `repairedB2_eq_secondDeriv` in `Papers/arxiv_2312_05042/Errata.lean`.
- **Eq. (4) local summation upper limit $N + 4$** (Section 3, , lines 245–248):
  formalized with counterexample and repaired 8-term identity `repaired_eq_four_local_sum` in
  `Papers/arxiv_2312_05042/Errata.lean`.
- **Minor typographical items in Section 3**: line 259 repeats the label $\xi_4$ for
  $\xi_5 = 0.830605$; line 313 writes $i = 1(1)6$ for the basis index $1, \dots, 8$; and
  Eq. (5) line 329 prints $h^2 u_i$ where $h^2 u_i''$ is intended.
-/

@[expose] public section

noncomputable section

namespace PDE.SepticHermiteCollocation

open PaperLib.NumericalAnalysis.HermiteCollocation Polynomial
open scoped Polynomial

/-! ### 1. Uniform Spatial Partition and Collocation Points -/

section UniformPartition

/-- Spatial collocation point `x_k + h * ξ i` on element `k : Fin N` of `[x_l, x_r]` for a
reference node family `ξ : ι → ℝ`. -/
def collocPoint (x_l x_r : ℝ) (N : ℕ) (k : Fin N) {ι : Type*} (ξ : ι → ℝ) (i : ι) : ℝ :=
  meshNode x_l x_r N k.val + meshStep x_l x_r N * ξ i

/-- Definitional expansion of `collocPoint`. -/
theorem collocPoint_def (x_l x_r : ℝ) (N : ℕ) (k : Fin N) {ι : Type*} (ξ : ι → ℝ) (i : ι) :
    collocPoint x_l x_r N k ξ i = meshNode x_l x_r N k.val + meshStep x_l x_r N * ξ i := rfl

/-- When `x_l ≠ x_r`, evaluating the element-local coordinate `localCoord` at `collocPoint`
recovers the reference node `ξ i`. -/
theorem localCoord_collocPoint {x_l x_r : ℝ} (hxr : x_l ≠ x_r) {N : ℕ} (k : Fin N) {ι : Type*}
    (ξ : ι → ℝ) (i : ι) :
    localCoord x_l x_r N k (collocPoint x_l x_r N k ξ i) = ξ i := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  rw [localCoord_def, collocPoint_def, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (meshStep_ne_zero hxr hN)]

/-- When `x_l < x_r` and `ξ i ∈ (0, 1)`, `collocPoint x_l x_r N k ξ i` lies strictly inside the
open element subinterval `(x_k, x_{k + 1})`. -/
theorem collocPoint_mem_elem_Ioo {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (k : Fin N) {ι : Type*}
    {ξ : ι → ℝ} {i : ι} (hξ : ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    collocPoint x_l x_r N k ξ i ∈
      Set.Ioo (meshNode x_l x_r N k.val) (meshNode x_l x_r N (k.val + 1)) :=
  (localCoord_mem_Ioo_iff hxr k _).mp (by rwa [localCoord_collocPoint hxr.ne k ξ i])

/-- When `x_l < x_r` and `ξ i ∈ (0, 1)`, `collocPoint x_l x_r N k ξ i` lies in the open global
spatial domain `(x_l, x_r)`. -/
theorem collocPoint_mem_Ioo {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (k : Fin N) {ι : Type*}
    {ξ : ι → ℝ} {i : ι} (hξ : ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    collocPoint x_l x_r N k ξ i ∈ Set.Ioo x_l x_r := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hmem := collocPoint_mem_elem_Ioo hxr k hξ
  have hmono := meshNode_mono hxr.le N
  have hleft : x_l ≤ meshNode x_l x_r N k.val := by
    simpa only [meshNode_zero] using hmono (Nat.zero_le k.val)
  have hright : meshNode x_l x_r N (k.val + 1) ≤ x_r := by
    simpa only [meshNode_last x_l x_r hN] using hmono k.isLt
  exact ⟨lt_of_le_of_lt hleft hmem.1, lt_of_lt_of_le hmem.2 hright⟩

/-- When `x_l < x_r` and `ξ i ∈ [0, 1]`, `collocPoint x_l x_r N k ξ i` lies in the closed element
cell `elemCell x_l x_r N k`. -/
theorem collocPoint_mem_elemCell {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (k : Fin N) {ι : Type*}
    {ξ : ι → ℝ} {i : ι} (hξ : ξ i ∈ Set.Icc (0 : ℝ) 1) :
    collocPoint x_l x_r N k ξ i ∈ elemCell x_l x_r N k :=
  (localCoord_mem_Icc_iff hxr k _).mp (by rwa [localCoord_collocPoint hxr.ne k ξ i])

/-- When `x_l < x_r` and `ξ i ∈ [0, 1]`, `collocPoint x_l x_r N k ξ i` lies in the closed global
domain `[x_l, x_r]`. -/
theorem collocPoint_mem_Icc {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (k : Fin N) {ι : Type*}
    {ξ : ι → ℝ} {i : ι} (hξ : ξ i ∈ Set.Icc (0 : ℝ) 1) :
    collocPoint x_l x_r N k ξ i ∈ Set.Icc x_l x_r := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  have hmem := (mem_elemCell_iff x_l x_r N k _).mp (collocPoint_mem_elemCell hxr k hξ)
  have hmono := meshNode_mono hxr.le N
  have hleft : x_l ≤ meshNode x_l x_r N k.val := by
    simpa only [meshNode_zero] using hmono (Nat.zero_le k.val)
  have hright : meshNode x_l x_r N (k.val + 1) ≤ x_r := by
    simpa only [meshNode_last x_l x_r hN] using hmono k.isLt
  exact ⟨hleft.trans hmem.1, hmem.2.trans hright⟩

/-- For `x_l < x_r` and strictly increasing reference nodes `ξ`, the physical collocation points on
element `k` are strictly increasing. -/
theorem collocPoint_strictMono {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (k : Fin N) {ι : Type*}
    [Preorder ι] {ξ : ι → ℝ} (hξ : StrictMono ξ) :
    StrictMono (collocPoint x_l x_r N k ξ) := by
  intro i j hij
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  rw [collocPoint_def, collocPoint_def]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (hξ hij) (meshStep_pos hxr hN)) _

/-- Collocation points on an earlier element `k₁ < k₂` precede those on `k₂` whenever
`x_l < x_r` and `ξ` takes values in `(0, 1)`. -/
theorem collocPoint_lt_of_elem_lt {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} {k₁ k₂ : Fin N}
    (hk : k₁ < k₂) {ι : Type*} {ξ : ι → ℝ} {i₁ i₂ : ι}
    (hξ₁ : ξ i₁ ∈ Set.Ioo (0 : ℝ) 1) (hξ₂ : ξ i₂ ∈ Set.Ioo (0 : ℝ) 1) :
    collocPoint x_l x_r N k₁ ξ i₁ < collocPoint x_l x_r N k₂ ξ i₂ := by
  have hm₁ := collocPoint_mem_elem_Ioo hxr k₁ hξ₁
  have hm₂ := collocPoint_mem_elem_Ioo hxr k₂ hξ₂
  have hnode : meshNode x_l x_r N (k₁.val + 1) ≤ meshNode x_l x_r N k₂.val :=
    meshNode_mono hxr.le N hk
  exact lt_trans hm₁.2 (hnode.trans_lt hm₂.1)

/-- Specialization of `meshStep` to `[0, L]` (Section 1, line 111). -/
theorem meshStep_zero_left (L : ℝ) (N : ℕ) : meshStep 0 L N = L / (N : ℝ) := by
  rw [meshStep_def, sub_zero]

/-- Specialization of `meshNode` to `[0, L]` (Section 1, line 111). -/
theorem meshNode_zero_left (L : ℝ) (N j : ℕ) :
    meshNode 0 L N j = (j : ℝ) * (L / (N : ℝ)) := by
  rw [meshNode_def, meshStep_zero_left, zero_add]

end UniformPartition

/-! ### 2. Six-Point Gauss–Legendre Collocation Nodes (SHCM-L) -/

section LegendreNodes

/-- The 6-point Gauss–Legendre interior collocation nodes on `[0, 1]` used in SHCM-L, defined as
the strictly increasing roots of `shiftedLegendreReal 6` in `(0, 1)`. -/
def shcmLegendreNodes : Fin 6 → ℝ :=
  Quadrature.gaussLegendreUnitNodes 5

/-- Definitional expansion of `shcmLegendreNodes`. -/
theorem shcmLegendreNodes_def :
    shcmLegendreNodes = Quadrature.gaussLegendreUnitNodes 5 := rfl

/-- Pointwise evaluation of `shcmLegendreNodes`. -/
@[simp, grind =]
theorem shcmLegendreNodes_apply (j : Fin 6) :
    shcmLegendreNodes j = Quadrature.gaussLegendreUnitNodes 5 j := rfl

/-- The 6-point Gauss–Legendre collocation nodes are strictly increasing. -/
theorem strictMono_shcmLegendreNodes : StrictMono shcmLegendreNodes :=
  Quadrature.strictMono_gaussLegendreUnitNodes 5

/-- The 6-point Gauss–Legendre collocation nodes are pairwise distinct. -/
theorem injective_shcmLegendreNodes : Function.Injective shcmLegendreNodes :=
  Quadrature.injective_gaussLegendreUnitNodes 5

/-- Every 6-point Gauss–Legendre collocation node lies in `(0, 1)`. -/
theorem shcmLegendreNodes_mem_Ioo (j : Fin 6) : shcmLegendreNodes j ∈ Set.Ioo (0 : ℝ) 1 :=
  Quadrature.gaussLegendreUnitNodes_mem_Ioo 5 j

/-- Every 6-point Gauss–Legendre collocation node lies in `[0, 1]`. -/
theorem shcmLegendreNodes_mem_Icc (j : Fin 6) : shcmLegendreNodes j ∈ Set.Icc (0 : ℝ) 1 :=
  Quadrature.gaussLegendreUnitNodes_mem_Icc 5 j

/-- Every 6-point Gauss–Legendre collocation node is a root of `shiftedLegendreReal 6`. -/
theorem eval_shiftedLegendreReal_shcmLegendreNodes (j : Fin 6) :
    (Quadrature.shiftedLegendreReal 6).eval (shcmLegendreNodes j) = 0 :=
  Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes 5 j

/-- Exact midpoint symmetry `shcmLegendreNodes (Fin.rev j) = 1 - shcmLegendreNodes j` of the
6-point Gauss–Legendre nodes about `1 / 2`. -/
theorem shcmLegendreNodes_rev (j : Fin 6) :
    shcmLegendreNodes (Fin.rev j) = 1 - shcmLegendreNodes j := by
  let η : Fin 6 → ℝ := fun i ↦ 1 - shcmLegendreNodes (Fin.rev i)
  have hmono : StrictMono η := fun a b hab ↦
    sub_lt_sub_left (strictMono_shcmLegendreNodes (Fin.rev_lt_rev.mpr hab)) 1
  have hroot : ∀ i : Fin 6, (Quadrature.shiftedLegendreReal 6).eval (η i) = 0 := by
    intro i
    have hsymm := Polynomial.shiftedLegendre_eval_symm 6 (R := ℝ) (η i)
    have haeval : ∀ x : ℝ, Polynomial.aeval x (Polynomial.shiftedLegendre 6) =
        (Quadrature.shiftedLegendreReal 6).eval x := fun x ↦ by
      rw [Quadrature.shiftedLegendreReal_def, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      congr 2
    rw [haeval, haeval] at hsymm
    have hsub : 1 - η i = shcmLegendreNodes (Fin.rev i) := by simp [η]
    rw [hsymm, hsub, eval_shiftedLegendreReal_shcmLegendreNodes]
    simp
  have heq : η = shcmLegendreNodes := by
    rw [shcmLegendreNodes_def]
    exact Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hroot
  have hrev := congrFun heq (Fin.rev j)
  simpa [η, Fin.rev_rev, eq_comm] using hrev

/-- Explicit degree-6 polynomial identity for `Quadrature.shiftedLegendreReal 6`. -/
theorem shiftedLegendreReal_six_eq :
    Quadrature.shiftedLegendreReal 6 =
      1 - 42 * X + 420 * X ^ 2 - 1680 * X ^ 3 + 3150 * X ^ 4 - 2772 * X ^ 5 + 924 * X ^ 6 := by
  have hdeg : (Quadrature.shiftedLegendreReal 6).natDegree < 7 := by
    rw [Quadrature.natDegree_shiftedLegendreReal]
    omega
  rw [(Quadrature.shiftedLegendreReal 6).as_sum_range_C_mul_X_pow' hdeg]
  have hcoeff : ∀ k : ℕ, (Quadrature.shiftedLegendreReal 6).coeff k =
      ((-1 : ℝ) ^ k * ((Nat.choose 6 k : ℕ) : ℝ) * ((Nat.choose (6 + k) 6 : ℕ) : ℝ)) := by
    intro k
    rw [Quadrature.shiftedLegendreReal_def, Polynomial.coeff_map,
      Polynomial.coeff_shiftedLegendre]
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [hcoeff]
  have hc0 : Nat.choose 6 0 = 1 := by decide
  have hc1 : Nat.choose 6 1 = 6 := by decide
  have hc2 : Nat.choose 6 2 = 15 := by decide
  have hc3 : Nat.choose 6 3 = 20 := by decide
  have hc4 : Nat.choose 6 4 = 15 := by decide
  have hc5 : Nat.choose 6 5 = 6 := by decide
  have hc6 : Nat.choose 6 6 = 1 := by decide
  have hd1 : Nat.choose 7 6 = 7 := by decide
  have hd2 : Nat.choose 8 6 = 28 := by decide
  have hd3 : Nat.choose 9 6 = 84 := by decide
  have hd4 : Nat.choose 10 6 = 210 := by decide
  have hd5 : Nat.choose 11 6 = 462 := by decide
  have hd6 : Nat.choose 12 6 = 924 := by decide
  simp only [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hd1, hd2, hd3, hd4, hd5, hd6,
    pow_zero, pow_one, mul_one, one_mul]
  norm_num
  simp only [← C_ofNat]
  ring

/-- The 6 decimal collocation node approximations printed in Section 3 (lines 257–259) of
`arXiv:2312.05042v1`. -/
def paperLegendreNodesApprox : Fin 6 → ℝ :=
  ![0.033765, 0.169395, 0.380690, 0.619310, 0.830605, 0.966235]

/-- Definitional expansion of `paperLegendreNodesApprox`. -/
theorem paperLegendreNodesApprox_def :
    paperLegendreNodesApprox =
      ![0.033765, 0.169395, 0.380690, 0.619310, 0.830605, 0.966235] := rfl

/-- Midpoint symmetry of the paper's 6 printed Gauss–Legendre decimal approximations. -/
theorem paperLegendreNodesApprox_rev (j : Fin 6) :
    paperLegendreNodesApprox (Fin.rev j) = 1 - paperLegendreNodesApprox j := by
  rw [paperLegendreNodesApprox_def]
  fin_cases j <;> norm_num

private lemma exists_root_Icc_of_sign_change {p : ℝ[X]} {a b : ℝ} (hab : a ≤ b)
    (hsign : (p.eval a ≤ 0 ∧ 0 ≤ p.eval b) ∨ (p.eval b ≤ 0 ∧ 0 ≤ p.eval a)) :
    ∃ r ∈ Set.Icc a b, p.eval r = 0 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ p.eval x) (Set.Icc a b) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt).continuousOn
  rcases hsign with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact intermediate_value_Icc hab hcont ⟨ha, hb⟩
  · exact intermediate_value_Icc' hab hcont ⟨hb, ha⟩

private lemma paperLegendre_root_bracket (j : Fin 6) :
    ∃ r ∈ Set.Icc (paperLegendreNodesApprox j - (5 : ℝ) / 10000000)
        (paperLegendreNodesApprox j + (5 : ℝ) / 10000000),
      (Quadrature.shiftedLegendreReal 6).eval r = 0 := by
  refine exists_root_Icc_of_sign_change (by linarith) ?_
  rw [shiftedLegendreReal_six_eq, paperLegendreNodesApprox_def]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_one, eval_X]
  · right; constructor <;> norm_num
  · left; constructor <;> norm_num
  · right; constructor <;> norm_num
  · left; constructor <;> norm_num
  · right; constructor <;> norm_num
  · left; constructor <;> norm_num

/-- All six decimal approximations printed in Section 3 (lines 257–259) of `arXiv:2312.05042v1`
agree with the exact 6-point Gauss–Legendre nodes `shcmLegendreNodes` to within $5 \times 10^{-7}$
(full 6-decimal-place rounding precision). -/
theorem abs_shcmLegendreNodes_sub_paperApprox_le (j : Fin 6) :
    |shcmLegendreNodes j - paperLegendreNodesApprox j| ≤ (5 : ℝ) / 10000000 := by
  have hbr : ∀ i : Fin 6, ∃ r : ℝ,
      r ∈ Set.Icc (paperLegendreNodesApprox i - (5 : ℝ) / 10000000)
          (paperLegendreNodesApprox i + (5 : ℝ) / 10000000) ∧
        (Quadrature.shiftedLegendreReal 6).eval r = 0 :=
    paperLegendre_root_bracket
  choose r hr_mem hr_root using hbr
  have hmono : StrictMono r := by
    intro a b hab
    have hgap : paperLegendreNodesApprox a + (5 : ℝ) / 10000000 <
        paperLegendreNodesApprox b - (5 : ℝ) / 10000000 := by
      rw [paperLegendreNodesApprox_def]
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | norm_num
    exact lt_of_le_of_lt (hr_mem a).2 (lt_of_lt_of_le hgap (hr_mem b).1)
  have heq : r = shcmLegendreNodes := by
    rw [shcmLegendreNodes_def]
    exact Quadrature.eq_gaussLegendreUnitNodes_of_strictMono_roots hmono hr_root
  have hj := hr_mem j
  rw [heq] at hj
  rw [abs_le]
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

end LegendreNodes

/-! ### 3. Six-Point Shifted Chebyshev Collocation Nodes (SHCM-C) -/

section ChebyshevNodes

/-- The 6-point shifted Chebyshev interior collocation nodes on `[0, 1]` used in SHCM-C
(Abstract line 81; Section 5 line 558): $\xi_j = (1 - \cos((2j + 1)\pi / 12)) / 2$ for
$j = 0, \dots, 5$. -/
def shcmChebyshevNodes : Fin 6 → ℝ :=
  fun j ↦ (1 - Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / 12)) / 2

/-- Definitional expansion of `shcmChebyshevNodes`. -/
theorem shcmChebyshevNodes_def :
    shcmChebyshevNodes =
      fun j : Fin 6 ↦ (1 - Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / 12)) / 2 := rfl

/-- Pointwise evaluation of `shcmChebyshevNodes`. -/
@[simp, grind =]
theorem shcmChebyshevNodes_apply (j : Fin 6) :
    shcmChebyshevNodes j = (1 - Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / 12)) / 2 := rfl

/-- The first 6-point shifted Chebyshev node equals `shiftedChebyshevSixFirst`. -/
theorem shcmChebyshevNodes_zero_eq : shcmChebyshevNodes 0 = shiftedChebyshevSixFirst := by
  rw [shcmChebyshevNodes_apply, shiftedChebyshevSixFirst_def]
  norm_num

/-- The sixth 6-point shifted Chebyshev node equals `shiftedChebyshevSixLast`. -/
theorem shcmChebyshevNodes_five_eq : shcmChebyshevNodes 5 = shiftedChebyshevSixLast := by
  rw [shcmChebyshevNodes_apply, shiftedChebyshevSixLast_def]
  norm_num

/-- The 6-point shifted Chebyshev collocation nodes are strictly increasing. -/
theorem strictMono_shcmChebyshevNodes : StrictMono shcmChebyshevNodes := by
  intro i j hij
  rw [shcmChebyshevNodes_apply, shcmChebyshevNodes_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hij_real : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  have hj_le : (j.val : ℝ) ≤ 5 := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have htheta1_nonneg : 0 ≤ (2 * (i.val : ℝ) + 1) * Real.pi / 12 := by positivity
  have htheta2_le : (2 * (j.val : ℝ) + 1) * Real.pi / 12 ≤ Real.pi := by
    have hmul : (2 * (j.val : ℝ) + 1) * Real.pi ≤ 12 * Real.pi :=
      mul_le_mul_of_nonneg_right (by linarith) hpi.le
    linarith
  have htheta_lt :
      (2 * (i.val : ℝ) + 1) * Real.pi / 12 < (2 * (j.val : ℝ) + 1) * Real.pi / 12 := by
    have hmul : (2 * (i.val : ℝ) + 1) * Real.pi < (2 * (j.val : ℝ) + 1) * Real.pi :=
      mul_lt_mul_of_pos_right (by linarith) hpi
    linarith
  have hcos :
      Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / 12) <
        Real.cos ((2 * (i.val : ℝ) + 1) * Real.pi / 12) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi htheta1_nonneg htheta2_le htheta_lt
  linarith

/-- The 6-point shifted Chebyshev collocation nodes are pairwise distinct. -/
theorem injective_shcmChebyshevNodes : Function.Injective shcmChebyshevNodes :=
  strictMono_shcmChebyshevNodes.injective

/-- Every 6-point shifted Chebyshev collocation node lies in `(0, 1)`. -/
theorem shcmChebyshevNodes_mem_Ioo (j : Fin 6) : shcmChebyshevNodes j ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [shcmChebyshevNodes_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj_le : (j.val : ℝ) ≤ 5 := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have htheta_pos : 0 < (2 * (j.val : ℝ) + 1) * Real.pi / 12 := by positivity
  have htheta_lt : (2 * (j.val : ℝ) + 1) * Real.pi / 12 < Real.pi := by
    have hmul : (2 * (j.val : ℝ) + 1) * Real.pi < 12 * Real.pi :=
      mul_lt_mul_of_pos_right (by linarith) hpi
    linarith
  have hcos_lt_one : Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / 12) < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl htheta_lt.le htheta_pos
    rwa [Real.cos_zero] at h
  have hneg_one_lt_cos : -1 < Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / 12) := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi htheta_pos.le le_rfl htheta_lt
    rwa [Real.cos_pi] at h
  exact ⟨by linarith, by linarith⟩

/-- Every 6-point shifted Chebyshev collocation node lies in `[0, 1]`. -/
theorem shcmChebyshevNodes_mem_Icc (j : Fin 6) : shcmChebyshevNodes j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (shcmChebyshevNodes_mem_Ioo j)

/-- Exact midpoint symmetry `shcmChebyshevNodes (Fin.rev j) = 1 - shcmChebyshevNodes j` of the
6-point shifted Chebyshev nodes about `1 / 2`. -/
theorem shcmChebyshevNodes_rev (j : Fin 6) :
    shcmChebyshevNodes (Fin.rev j) = 1 - shcmChebyshevNodes j := by
  rw [shcmChebyshevNodes_apply, shcmChebyshevNodes_apply, Fin.val_rev]
  have hj_lt : j.val + 1 ≤ 6 := j.isLt
  have hcast : ((6 - (j.val + 1) : ℕ) : ℝ) = 5 - (j.val : ℝ) := by
    rw [Nat.cast_sub hj_lt]
    push_cast
    ring
  have hsub : (2 * ((6 - (j.val + 1) : ℕ) : ℝ) + 1) * Real.pi / 12 =
      Real.pi - (2 * (j.val : ℝ) + 1) * Real.pi / 12 := by
    rw [hcast]
    ring
  rw [hsub, Real.cos_pi_sub]
  ring

/-- Every 6-point shifted Chebyshev collocation node is a root of the shifted degree-6 Chebyshev
polynomial `T_6(2ξ - 1)`. -/
theorem eval_chebyshev_T_six_shcmChebyshevNodes (j : Fin 6) :
    (Polynomial.Chebyshev.T ℝ 6).eval (2 * shcmChebyshevNodes j - 1) = 0 := by
  rw [shcmChebyshevNodes_apply]
  have harg :
      2 * ((1 - Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / 12)) / 2) - 1 =
        -Real.cos ((2 * (j.val : ℝ) + 1) * Real.pi / 12) := by ring
  rw [harg, Polynomial.Chebyshev.T_eval_neg, Polynomial.Chebyshev.T_real_cos]
  have hmul :
      ((6 : ℤ) : ℝ) * ((2 * (j.val : ℝ) + 1) * Real.pi / 12) =
        (j.val : ℝ) * Real.pi + Real.pi / 2 := by
    norm_num
    ring
  rw [hmul, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]
  ring

end ChebyshevNodes

/-! ### 4. Septic Hermite Basis $H_1..H_8$, $A_1..A_8$, $B_1..B_8$ and Eq. (5) Identities -/

section BasisAndEqFive

/-- Explicit correspondence between `septicBasis h m` and the eight Section 3 (lines 269–282)
septic Hermite basis polynomials $H_1(\xi), \dots, H_8(\xi)$ of `arXiv:2312.05042v1`. -/
theorem septicBasis_eval_paper (h ξ : ℝ) :
    (fun m : Fin 8 ↦ (septicBasis h m).eval ξ) =
      ![1 - 35 * ξ ^ 4 + 84 * ξ ^ 5 - 70 * ξ ^ 6 + 20 * ξ ^ 7,
        h * (ξ - 20 * ξ ^ 4 + 45 * ξ ^ 5 - 36 * ξ ^ 6 + 10 * ξ ^ 7),
        h ^ 2 * (0.5 * ξ ^ 2 - 5 * ξ ^ 4 + 10 * ξ ^ 5 - (15 / 2) * ξ ^ 6 + 2 * ξ ^ 7),
        h ^ 3 * ((1 / 6) * ξ ^ 3 - (2 / 3) * ξ ^ 4 + ξ ^ 5 - (2 / 3) * ξ ^ 6 + (1 / 6) * ξ ^ 7),
        h ^ 3 * (-(1 / 6) * ξ ^ 4 + (1 / 2) * ξ ^ 5 - (1 / 2) * ξ ^ 6 + (1 / 6) * ξ ^ 7),
        h ^ 2 * ((5 / 2) * ξ ^ 4 - 7 * ξ ^ 5 + (13 / 2) * ξ ^ 6 - 2 * ξ ^ 7),
        35 * ξ ^ 4 - 84 * ξ ^ 5 + 70 * ξ ^ 6 - 20 * ξ ^ 7,
        h * (-15 * ξ ^ 4 + 39 * ξ ^ 5 - 34 * ξ ^ 6 + 10 * ξ ^ 7)] := by
  ext m
  fin_cases m <;>
    simp only [septicBasis_def, septicRefBasis_def, septicScalePow_zero, septicScalePow_one,
      septicScalePow_two, septicScalePow_three, septicScalePow_four, septicScalePow_five,
      septicScalePow_six, septicScalePow_seven, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_mul, eval_C, eval_add, eval_sub, eval_neg, eval_pow, eval_one, eval_X, eval_ofNat] <;>
    norm_num

/-- Explicit correspondence between `septicBasisDeriv h m` (i.e. `(septicBasis h m).derivative`)
and the eight Section 3 (lines 284–297) first-derivative polynomials $A_1(\xi), \dots, A_8(\xi)$
of `arXiv:2312.05042v1`. -/
theorem septicBasisDeriv_eval_paper (h ξ : ℝ) :
    (fun m : Fin 8 ↦ (septicBasisDeriv h m).eval ξ) =
      ![-140 * ξ ^ 3 + 420 * ξ ^ 4 - 420 * ξ ^ 5 + 140 * ξ ^ 6,
        h * (1 - 80 * ξ ^ 3 + 225 * ξ ^ 4 - 216 * ξ ^ 5 + 70 * ξ ^ 6),
        h ^ 2 * (ξ - 20 * ξ ^ 3 + 50 * ξ ^ 4 - 45 * ξ ^ 5 + 14 * ξ ^ 6),
        h ^ 3 * ((1 / 2) * ξ ^ 2 - (8 / 3) * ξ ^ 3 + 5 * ξ ^ 4 - 4 * ξ ^ 5 + (7 / 6) * ξ ^ 6),
        h ^ 3 * (-(2 / 3) * ξ ^ 3 + (5 / 2) * ξ ^ 4 - 3 * ξ ^ 5 + (7 / 6) * ξ ^ 6),
        h ^ 2 * (10 * ξ ^ 3 - 35 * ξ ^ 4 + 39 * ξ ^ 5 - 14 * ξ ^ 6),
        140 * ξ ^ 3 - 420 * ξ ^ 4 + 420 * ξ ^ 5 - 140 * ξ ^ 6,
        h * (-60 * ξ ^ 3 + 195 * ξ ^ 4 - 204 * ξ ^ 5 + 70 * ξ ^ 6)] := by
  ext m
  fin_cases m <;>
    simp only [septicBasisDeriv_def, septicRefBasisDeriv_def, septicScalePow_zero,
      septicScalePow_one, septicScalePow_two, septicScalePow_three, septicScalePow_four,
      septicScalePow_five, septicScalePow_six, septicScalePow_seven, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_mul, eval_C, eval_add, eval_sub, eval_neg, eval_pow, eval_one, eval_X, eval_ofNat] <;>
    norm_num

/-- Explicit correspondence between `septicBasisSecondDeriv h m` and the corrected Section 3
(lines 299–310) second-derivative polynomials $B_1(\xi), \dots, B_8(\xi)$ (with the repaired sign
$-1080\xi^4$ in $B_2(\xi)$). -/
theorem septicBasisSecondDeriv_eval_paper (h ξ : ℝ) :
    (fun m : Fin 8 ↦ (septicBasisSecondDeriv h m).eval ξ) =
      ![-420 * ξ ^ 2 + 1680 * ξ ^ 3 - 2100 * ξ ^ 4 + 840 * ξ ^ 5,
        h * (-240 * ξ ^ 2 + 900 * ξ ^ 3 - 1080 * ξ ^ 4 + 420 * ξ ^ 5),
        h ^ 2 * (1 - 60 * ξ ^ 2 + 200 * ξ ^ 3 - 225 * ξ ^ 4 + 84 * ξ ^ 5),
        h ^ 3 * (ξ - 8 * ξ ^ 2 + 20 * ξ ^ 3 - 20 * ξ ^ 4 + 7 * ξ ^ 5),
        h ^ 3 * (-2 * ξ ^ 2 + 10 * ξ ^ 3 - 15 * ξ ^ 4 + 7 * ξ ^ 5),
        h ^ 2 * (30 * ξ ^ 2 - 140 * ξ ^ 3 + 195 * ξ ^ 4 - 84 * ξ ^ 5),
        420 * ξ ^ 2 - 1680 * ξ ^ 3 + 2100 * ξ ^ 4 - 840 * ξ ^ 5,
        h * (-180 * ξ ^ 2 + 780 * ξ ^ 3 - 1020 * ξ ^ 4 + 420 * ξ ^ 5)] := by
  ext m
  fin_cases m <;>
    simp only [septicBasisSecondDeriv_def, septicRefBasisSecondDeriv_def, septicScalePow_zero,
      septicScalePow_one, septicScalePow_two, septicScalePow_three, septicScalePow_four,
      septicScalePow_five, septicScalePow_six, septicScalePow_seven, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_mul, eval_C, eval_add, eval_sub, eval_neg, eval_pow, eval_one, eval_X, eval_ofNat] <;>
    norm_num

/-- Link to `repairedB2_eq_secondDeriv` from `Papers/arxiv_2312_05042/Errata.lean`: the repaired
$B_2$ polynomial `septicBasisSecondDeriv h 1` equals the exact second derivative of $H_2$ and
differs from the printed `paperB2 h` by `-2160 * h * ξ ^ 4`. -/
theorem septicBasisSecondDeriv_one_eq_repairedB2 (h ξ : ℝ) :
    septicBasisSecondDeriv h 1 = (septicBasis h 1).derivative.derivative ∧
      (paperB2 h).eval ξ - (septicBasisSecondDeriv h 1).eval ξ = 2160 * h * ξ ^ 4 := by
  refine ⟨repairedB2_eq_secondDeriv h, ?_⟩
  rw [repairedB2_eq_secondDeriv h]
  exact paperB2_eval_sub_secondDeriv h ξ

/-- **Eq. (5), value identity** (Section 3, , lines 322–323): for `x_l < x_r`, `0 < N`,
and any local node `ξ i ∈ [0, 1]`, evaluating `septicSpline` at `collocPoint x_l x_r N k ξ i`
equals the 8-term local basis combination `∑ m : Fin 8, elemLocalVec a k m * H_{m+1}(ξ i)`. -/
theorem paperEqFive_eval {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) (k : Fin N) {ι : Type*} (ξ : ι → ℝ) {i : ι}
    (hξ : ξ i ∈ Set.Icc (0 : ℝ) 1) :
    septicSpline x_l x_r hN a (collocPoint x_l x_r N k ξ i) =
      ∑ m : Fin 8, elemLocalVec a k m * (septicBasis (meshStep x_l x_r N) m).eval (ξ i) := by
  have hmem : collocPoint x_l x_r N k ξ i ∈ elemCell x_l x_r N k :=
    collocPoint_mem_elemCell hxr k hξ
  rw [septicSpline_eqOn_elemCell hxr hN a k hmem, elemEval_def, localCoord_collocPoint hxr.ne k ξ i]

/-- **Eq. (5), scaled first-derivative identity** (Section 3, , lines 324–326):
`h * septicSplineDeriv(x_{k,i}) = ∑ m : Fin 8, elemLocalVec a k m * A_{m+1}(ξ i)` for
`ξ i ∈ [0, 1]`. -/
theorem paperEqFive_deriv {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) (k : Fin N) {ι : Type*} (ξ : ι → ℝ) {i : ι}
    (hξ : ξ i ∈ Set.Icc (0 : ℝ) 1) :
    meshStep x_l x_r N * septicSplineDeriv x_l x_r hN a (collocPoint x_l x_r N k ξ i) =
      ∑ m : Fin 8, elemLocalVec a k m * (septicBasisDeriv (meshStep x_l x_r N) m).eval (ξ i) := by
  have hmem : collocPoint x_l x_r N k ξ i ∈ elemCell x_l x_r N k :=
    collocPoint_mem_elemCell hxr k hξ
  rw [septicSplineDeriv_eqOn_elemCell hxr hN a k hmem, elemEvalDeriv_def,
    localCoord_collocPoint hxr.ne k ξ i,
    mul_div_cancel₀ _ (meshStep_ne_zero hxr.ne hN)]

/-- **Eq. (5), analytic first-derivative identity** using `deriv (septicSpline ...)` at any
interior collocation node `ξ i ∈ (0, 1)`. -/
theorem paperEqFive_deriv_eq {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) (k : Fin N) {ι : Type*} (ξ : ι → ℝ) {i : ι}
    (hξ : ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    meshStep x_l x_r N * deriv (septicSpline x_l x_r hN a) (collocPoint x_l x_r N k ξ i) =
      ∑ m : Fin 8, elemLocalVec a k m * (septicBasisDeriv (meshStep x_l x_r N) m).eval (ξ i) := by
  rw [deriv_septicSpline_of_mem_Ioo hxr hN a (collocPoint_mem_Ioo hxr k hξ)]
  exact paperEqFive_deriv hxr hN a k ξ (Set.Ioo_subset_Icc_self hξ)

/-- **Eq. (5), scaled second-derivative identity** (Section 3, , lines 329–331):
`h^2 * elemEvalSecondDeriv(x_{k,i}) = ∑ m : Fin 8, elemLocalVec a k m * B_{m+1}(ξ i)` (with the
repaired $B_2$ sign). -/
theorem paperEqFive_secondDeriv {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (a : Fin (6 * N + 2) → ℝ)
    (k : Fin N) {ι : Type*} (ξ : ι → ℝ) (i : ι) :
    (meshStep x_l x_r N) ^ 2 * elemEvalSecondDeriv x_l x_r a k (collocPoint x_l x_r N k ξ i) =
      ∑ m : Fin 8,
        elemLocalVec a k m * (septicBasisSecondDeriv (meshStep x_l x_r N) m).eval (ξ i) := by
  have hN : 0 < N := Nat.zero_lt_of_lt k.isLt
  rw [elemEvalSecondDeriv_def, localCoord_collocPoint hxr.ne k ξ i,
    mul_div_cancel₀ _ (pow_ne_zero 2 (meshStep_ne_zero hxr.ne hN))]

/-- **Eq. (5), analytic second-derivative identity** for `iteratedDeriv 2 (elemEval x_l x_r a k)`.
-/
theorem paperEqFive_iteratedDeriv {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ}
    (a : Fin (6 * N + 2) → ℝ) (k : Fin N) {ι : Type*} (ξ : ι → ℝ) (i : ι) :
    (meshStep x_l x_r N) ^ 2 *
        iteratedDeriv 2 (elemEval x_l x_r a k) (collocPoint x_l x_r N k ξ i) =
      ∑ m : Fin 8,
        elemLocalVec a k m * (septicBasisSecondDeriv (meshStep x_l x_r N) m).eval (ξ i) := by
  have hderiv2 :
      iteratedDeriv 2 (elemEval x_l x_r a k) (collocPoint x_l x_r N k ξ i) =
        elemEvalSecondDeriv x_l x_r a k (collocPoint x_l x_r N k ξ i) := by
    have hfun : deriv (elemEval x_l x_r a k) = elemEvalDeriv x_l x_r a k :=
      funext (deriv_elemEval x_l x_r a k)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfun, deriv_elemEvalDeriv]
  rw [hderiv2]
  exact paperEqFive_secondDeriv hxr a k ξ i

/-- **Eq. (5), global spline `iteratedDeriv 2` identity** at every interior collocation point
`ξ i ∈ (0, 1)`: because `collocPoint x_l x_r N k ξ i` lies inside the open element cell
`(x_k, x_{k+1})`, `iteratedDeriv 2 (septicSpline x_l x_r hN a)` agrees with `elemEvalSecondDeriv`
and satisfies `h^2 * u''(x_{k,i}) = ∑ m, elemLocalVec a k m * B_{m+1}(ξ i)`. -/
theorem paperEqFive_spline_iteratedDeriv {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) (k : Fin N) {ι : Type*} (ξ : ι → ℝ) {i : ι}
    (hξ : ξ i ∈ Set.Ioo (0 : ℝ) 1) :
    (meshStep x_l x_r N) ^ 2 *
        iteratedDeriv 2 (septicSpline x_l x_r hN a) (collocPoint x_l x_r N k ξ i) =
      ∑ m : Fin 8,
        elemLocalVec a k m * (septicBasisSecondDeriv (meshStep x_l x_r N) m).eval (ξ i) := by
  let x : ℝ := collocPoint x_l x_r N k ξ i
  have hx_oo : x ∈ Set.Ioo (meshNode x_l x_r N k.val) (meshNode x_l x_r N (k.val + 1)) :=
    collocPoint_mem_elem_Ioo hxr k hξ
  have hev : septicSpline x_l x_r hN a =ᶠ[nhds x] elemEval x_l x_r a k := by
    filter_upwards [Ioo_mem_nhds hx_oo.1 hx_oo.2] with y hy
    exact septicSpline_eqOn_elemCell hxr hN a k
      ((mem_elemCell_iff x_l x_r N k y).mpr ⟨hy.1.le, hy.2.le⟩)
  have hderiv2 :
      iteratedDeriv 2 (septicSpline x_l x_r hN a) x =
        iteratedDeriv 2 (elemEval x_l x_r a k) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    exact hev.deriv.deriv_eq
  change (meshStep x_l x_r N) ^ 2 * iteratedDeriv 2 (septicSpline x_l x_r hN a) x = _
  rw [hderiv2]
  exact paperEqFive_iteratedDeriv hxr a k ξ i

end BasisAndEqFive

/-! ### 5. Global $C^1$ Regularity, Reproduction Summary, and Concrete Instantiations -/

section RegularityAndInstantiation

/-- Global $C^1$ spatial regularity and Dirichlet boundary-value summary for `septicSpline` on
`[x_l, x_r]`: both `septicSpline` and `septicSplineDeriv` are continuous on `[x_l, x_r]`,
`septicSpline` is differentiable with derivative `septicSplineDeriv` across every interior point
(including mesh interfaces), and its endpoint values equal `a 0` and `a ⟨6 * N, _⟩`. -/
theorem spatialSpline_c1_regularity {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N)
    (a : Fin (6 * N + 2) → ℝ) :
    ContinuousOn (septicSpline x_l x_r hN a) (Set.Icc x_l x_r) ∧
      ContinuousOn (septicSplineDeriv x_l x_r hN a) (Set.Icc x_l x_r) ∧
      (∀ x ∈ Set.Ioo x_l x_r,
        HasDerivAt (septicSpline x_l x_r hN a) (septicSplineDeriv x_l x_r hN a x) x) ∧
      septicSpline x_l x_r hN a x_l = a 0 ∧
      septicSpline x_l x_r hN a x_r = a ⟨6 * N, by omega⟩ :=
  ⟨continuousOn_septicSpline hxr hN a, continuousOn_septicSplineDeriv hxr hN a,
    fun _ hx ↦ hasDerivAt_septicSpline_of_mem_Ioo hxr hN a hx,
    septicSpline_left hxr hN a, septicSpline_right hxr hN a⟩

/-- Global constant partition of unity: setting all nodal value degrees of freedom `g ≡ 0 (mod 6)`
to `1` and all derivative degrees of freedom to `0` produces the constant function `1` across the
entire interval `[x_l, x_r]`. -/
theorem septicSpline_partition_of_unity {x_l x_r : ℝ} (hxr : x_l < x_r) {N : ℕ} (hN : 0 < N) :
    let a : Fin (6 * N + 2) → ℝ := fun g ↦ if g.val % 6 = 0 then 1 else 0
    ∀ x ∈ Set.Icc x_l x_r, septicSpline x_l x_r hN a x = 1 := by
  dsimp only
  intro x hx
  let k : Fin N := elemIdx x_l x_r hN x
  have hmem : x ∈ elemCell x_l x_r N k := by
    have hh : 0 < meshStep x_l x_r N := meshStep_pos hxr hN
    have hdiv_nonneg : 0 ≤ (x - x_l) / meshStep x_l x_r N :=
      div_nonneg (sub_nonneg.mpr hx.1) hh.le
    rw [mem_elemCell_iff]
    by_cases hlt : Nat.floor ((x - x_l) / meshStep x_l x_r N) < N - 1
    · have hk_val : k.val = Nat.floor ((x - x_l) / meshStep x_l x_r N) := by
        simp [k, elemIdx_val, min_eq_right hlt.le]
      have hfl_le : (k.val : ℝ) ≤ (x - x_l) / meshStep x_l x_r N := by
        rw [hk_val]
        exact Nat.floor_le hdiv_nonneg
      have hlt_succ : (x - x_l) / meshStep x_l x_r N < (k.val : ℝ) + 1 := by
        rw [hk_val]
        exact Nat.lt_floor_add_one _
      rw [le_div_iff₀ hh] at hfl_le
      rw [div_lt_iff₀ hh] at hlt_succ
      rw [meshNode_def, meshNode_def, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith, by linarith⟩
    · have hk_val : k.val = N - 1 := by
        simp [k, elemIdx_val, min_eq_left (not_lt.mp hlt)]
      have hfl_ge : N - 1 ≤ Nat.floor ((x - x_l) / meshStep x_l x_r N) := not_lt.mp hlt
      have hle : ((N - 1 : ℕ) : ℝ) ≤ (x - x_l) / meshStep x_l x_r N :=
        le_trans (Nat.cast_le.mpr hfl_ge) (Nat.floor_le hdiv_nonneg)
      rw [le_div_iff₀ hh] at hle
      have hright : meshNode x_l x_r N (k.val + 1) = x_r := by
        rw [hk_val, Nat.sub_add_cancel hN, meshNode_last x_l x_r hN]
      rw [hright, meshNode_def, hk_val]
      exact ⟨by linarith, hx.2⟩
  rw [septicSpline_eqOn_elemCell hxr hN _ k hmem, elemEval_def]
  have hlocal : ∀ m : Fin 8,
      (if (elemDofIndex k m).val % 6 = 0 then (1 : ℝ) else 0) =
        if m = 0 ∨ m = 6 then 1 else 0 := by
    intro m
    rw [elemDofIndex_val]
    fin_cases m <;> simp
  simp only [elemLocalVec_apply, hlocal, Fin.sum_univ_eight, Fin.isValue]
  simp only [Fin.reduceEq, or_self, ↓reduceIte, true_or, or_true, one_mul, zero_mul, add_zero]
  rw [← eval_add, septicBasis_zero_add_six, eval_one]

/-- Single-element (`N = 1`) polynomial reproduction on `[0, 1]`: for any polynomial `p : ℝ[X]`
with `p.natDegree ≤ 7`, the spline with coefficient vector `septicRefHermiteCoords p` agrees with
`p.eval` everywhere on `[0, 1]`. -/
theorem septicSpline_unitInterval_reproduce_poly {p : ℝ[X]} (hp : p.natDegree ≤ 7)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    septicSpline 0 1 Nat.one_pos (septicRefHermiteCoords p) x = p.eval x := by
  have hcell : x ∈ elemCell 0 1 1 0 := by
    simpa [elemCell_def, meshNode_zero, meshNode_last 0 1 Nat.one_pos] using hx
  rw [septicSpline_eqOn_elemCell zero_lt_one Nat.one_pos _ 0 hcell, elemEval_def]
  have hstep : meshStep 0 1 1 = 1 := by
    rw [meshStep_def]
    norm_num
  have hcoord : localCoord 0 1 1 0 x = x := by
    rw [localCoord_def, Fin.val_zero, meshNode_zero, hstep]
    norm_num
  have hdof : ∀ m : Fin 8, elemDofIndex (N := 1) 0 m = m := fun m ↦ by
    ext
    simp [elemDofIndex_val]
  simp only [elemLocalVec_apply, hdof, hstep, hcoord, septicBasis_one_left]
  have hsum :
      ∑ m : Fin 8, septicRefHermiteCoords p m * (septicRefBasis m).eval x =
        (∑ m : Fin 8, septicRefHermiteCoords p m • septicRefBasis m).eval x := by
    simp only [Fin.sum_univ_eight, eval_add, eval_smul, smul_eq_mul]
  rw [hsum, sum_septicRefHermiteCoords_smul_septicRefBasis hp]

/-- On the single-element unit interval `[0, 1]` (`N = 1`), `collocPoint 0 1 1 0 ξ i = ξ i`. -/
@[simp, grind =]
theorem collocPoint_unit_one {ι : Type*} (ξ : ι → ℝ) (i : ι) :
    collocPoint 0 1 1 0 ξ i = ξ i := by
  rw [collocPoint_def, Fin.val_zero, meshNode_zero, meshStep_def]
  norm_num

private lemma unitInterval_quad_eqFive {ξ : Fin 6 → ℝ} (hξ : ∀ j, ξ j ∈ Set.Ioo (0 : ℝ) 1)
    (i : Fin 6) :
    let p : ℝ[X] := X * (1 - X)
    let a : Fin 8 → ℝ := septicRefHermiteCoords p
    septicSpline 0 1 (N := 1) Nat.one_pos a (collocPoint 0 1 1 0 ξ i) =
        ∑ m : Fin 8, elemLocalVec (N := 1) a 0 m * (septicBasis 1 m).eval (ξ i) ∧
      deriv (septicSpline 0 1 (N := 1) Nat.one_pos a) (collocPoint 0 1 1 0 ξ i) =
        ∑ m : Fin 8, elemLocalVec (N := 1) a 0 m * (septicBasisDeriv 1 m).eval (ξ i) ∧
      iteratedDeriv 2 (septicSpline 0 1 (N := 1) Nat.one_pos a) (collocPoint 0 1 1 0 ξ i) =
        ∑ m : Fin 8, elemLocalVec (N := 1) a 0 m * (septicBasisSecondDeriv 1 m).eval (ξ i) ∧
      septicSpline 0 1 (N := 1) Nat.one_pos a (collocPoint 0 1 1 0 ξ i) = ξ i * (1 - ξ i) ∧
      deriv (septicSpline 0 1 (N := 1) Nat.one_pos a) (collocPoint 0 1 1 0 ξ i) = 1 - 2 * ξ i ∧
      iteratedDeriv 2 (septicSpline 0 1 (N := 1) Nat.one_pos a) (collocPoint 0 1 1 0 ξ i) = -2 ∧
      septicSpline 0 1 (N := 1) Nat.one_pos a 0 = 0 ∧
      septicSpline 0 1 (N := 1) Nat.one_pos a 1 = 0 := by
  dsimp only
  have hstep : meshStep 0 1 1 = 1 := by
    rw [meshStep_def]
    norm_num
  have hp_deg : (X * (1 - X) : ℝ[X]).natDegree ≤ 7 := by
    have h1X : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    exact natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le h1X |>.trans (by decide))
  have hrepro : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      septicSpline 0 1 Nat.one_pos (septicRefHermiteCoords (X * (1 - X))) x = x * (1 - x) := by
    intro x hx
    rw [septicSpline_unitInterval_reproduce_poly hp_deg hx]
    simp
  have hx_oo : ξ i ∈ Set.Ioo (0 : ℝ) 1 := hξ i
  have hev_nhds :
      septicSpline 0 1 Nat.one_pos (septicRefHermiteCoords (X * (1 - X))) =ᶠ[nhds (ξ i)]
        fun x ↦ x * (1 - x) := by
    filter_upwards [Ioo_mem_nhds hx_oo.1 hx_oo.2] with y hy
    exact hrepro y (Set.Ioo_subset_Icc_self hy)
  have hd_lin :
      deriv (fun x : ℝ ↦ x * (1 - x)) = fun x : ℝ ↦ 1 - 2 * x := by
    ext x
    have heq : (fun t : ℝ ↦ t * (1 - t)) = fun t : ℝ ↦ (X * (1 - X) : ℝ[X]).eval t :=
      funext fun t ↦ by simp
    rw [heq, ((X * (1 - X) : ℝ[X]).hasDerivAt x).deriv]
    simp only [derivative_mul, derivative_X, derivative_sub, derivative_one, one_mul, zero_sub,
      mul_neg, eval_add, eval_sub, eval_mul, eval_X, eval_one, eval_neg]
    ring
  have hd_val :
      deriv (septicSpline 0 1 Nat.one_pos (septicRefHermiteCoords (X * (1 - X)))) (ξ i) =
        1 - 2 * ξ i := by
    rw [hev_nhds.deriv_eq, hd_lin]
  have hd2_val :
      iteratedDeriv 2 (septicSpline 0 1 Nat.one_pos (septicRefHermiteCoords (X * (1 - X))))
          (ξ i) = -2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev_nhds.deriv.deriv_eq, hd_lin]
    have heq2 : (fun t : ℝ ↦ 1 - 2 * t) = fun t : ℝ ↦ (1 - 2 * X : ℝ[X]).eval t :=
      funext fun t ↦ by simp
    rw [heq2, ((1 - 2 * X : ℝ[X]).hasDerivAt (ξ i)).deriv]
    simp [derivative_ofNat]
  have he1 := paperEqFive_eval zero_lt_one (N := 1) Nat.one_pos
    (septicRefHermiteCoords (X * (1 - X))) 0 ξ (Set.Ioo_subset_Icc_self hx_oo)
  have he2 := paperEqFive_deriv_eq zero_lt_one (N := 1) Nat.one_pos
    (septicRefHermiteCoords (X * (1 - X))) 0 ξ hx_oo
  have he3 := paperEqFive_spline_iteratedDeriv zero_lt_one (N := 1) Nat.one_pos
    (septicRefHermiteCoords (X * (1 - X))) 0 ξ hx_oo
  rw [hstep] at he1 he2 he3
  rw [one_mul] at he2
  rw [one_pow, one_mul] at he3
  refine ⟨he1, he2, he3, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [collocPoint_unit_one] using hrepro (ξ i) (Set.Ioo_subset_Icc_self hx_oo)
  · simpa only [collocPoint_unit_one] using hd_val
  · simpa only [collocPoint_unit_one] using hd2_val
  · simp
  · simp

/-- Concrete non-degenerate `N = 1`, `[0, 1]` instantiation of Eq. (5) on the 6-point
Gauss–Legendre collocation grid `shcmLegendreNodes`, both for an arbitrary spline vector `a` and
for the Dirichlet-compatible polynomial `x(1 - x)`. -/
theorem shcmUnitInterval_legendre_eqFive (a : Fin 8 → ℝ) (i : Fin 6) :
    (septicSpline 0 1 (N := 1) Nat.one_pos a (shcmLegendreNodes i) =
        ∑ m : Fin 8, elemLocalVec (N := 1) a 0 m * (septicBasis 1 m).eval (shcmLegendreNodes i) ∧
      deriv (septicSpline 0 1 (N := 1) Nat.one_pos a) (shcmLegendreNodes i) =
        ∑ m : Fin 8,
          elemLocalVec (N := 1) a 0 m * (septicBasisDeriv 1 m).eval (shcmLegendreNodes i) ∧
      iteratedDeriv 2 (septicSpline 0 1 (N := 1) Nat.one_pos a) (shcmLegendreNodes i) =
        ∑ m : Fin 8,
          elemLocalVec (N := 1) a 0 m *
            (septicBasisSecondDeriv 1 m).eval (shcmLegendreNodes i)) ∧
      (let p : ℝ[X] := X * (1 - X)
      let b : Fin 8 → ℝ := septicRefHermiteCoords p
      septicSpline 0 1 (N := 1) Nat.one_pos b (shcmLegendreNodes i) =
          shcmLegendreNodes i * (1 - shcmLegendreNodes i) ∧
        deriv (septicSpline 0 1 (N := 1) Nat.one_pos b) (shcmLegendreNodes i) =
          1 - 2 * shcmLegendreNodes i ∧
        iteratedDeriv 2 (septicSpline 0 1 (N := 1) Nat.one_pos b) (shcmLegendreNodes i) = -2 ∧
        septicSpline 0 1 (N := 1) Nat.one_pos b 0 = 0 ∧
        septicSpline 0 1 (N := 1) Nat.one_pos b 1 = 0) := by
  have hstep : meshStep 0 1 1 = 1 := by
    rw [meshStep_def]
    norm_num
  have he1 := paperEqFive_eval zero_lt_one (N := 1) Nat.one_pos a 0 shcmLegendreNodes
    (shcmLegendreNodes_mem_Icc i)
  have he2 := paperEqFive_deriv_eq zero_lt_one (N := 1) Nat.one_pos a 0 shcmLegendreNodes
    (shcmLegendreNodes_mem_Ioo i)
  have he3 := paperEqFive_spline_iteratedDeriv zero_lt_one (N := 1) Nat.one_pos a 0
    shcmLegendreNodes (shcmLegendreNodes_mem_Ioo i)
  simp only [collocPoint_unit_one, hstep, one_mul, one_pow] at he1 he2 he3
  have hq := unitInterval_quad_eqFive shcmLegendreNodes_mem_Ioo i
  simp only [collocPoint_unit_one] at hq
  exact ⟨⟨he1, he2, he3⟩, ⟨hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩⟩

/-- Concrete non-degenerate `N = 1`, `[0, 1]` instantiation of Eq. (5) on the 6-point shifted
Chebyshev collocation grid `shcmChebyshevNodes`, both for an arbitrary spline vector `a` and for
the Dirichlet-compatible polynomial `x(1 - x)`. -/
theorem shcmUnitInterval_chebyshev_eqFive (a : Fin 8 → ℝ) (i : Fin 6) :
    (septicSpline 0 1 (N := 1) Nat.one_pos a (shcmChebyshevNodes i) =
        ∑ m : Fin 8, elemLocalVec (N := 1) a 0 m * (septicBasis 1 m).eval (shcmChebyshevNodes i) ∧
      deriv (septicSpline 0 1 (N := 1) Nat.one_pos a) (shcmChebyshevNodes i) =
        ∑ m : Fin 8,
          elemLocalVec (N := 1) a 0 m * (septicBasisDeriv 1 m).eval (shcmChebyshevNodes i) ∧
      iteratedDeriv 2 (septicSpline 0 1 (N := 1) Nat.one_pos a) (shcmChebyshevNodes i) =
        ∑ m : Fin 8,
          elemLocalVec (N := 1) a 0 m *
            (septicBasisSecondDeriv 1 m).eval (shcmChebyshevNodes i)) ∧
      (let p : ℝ[X] := X * (1 - X)
      let b : Fin 8 → ℝ := septicRefHermiteCoords p
      septicSpline 0 1 (N := 1) Nat.one_pos b (shcmChebyshevNodes i) =
          shcmChebyshevNodes i * (1 - shcmChebyshevNodes i) ∧
        deriv (septicSpline 0 1 (N := 1) Nat.one_pos b) (shcmChebyshevNodes i) =
          1 - 2 * shcmChebyshevNodes i ∧
        iteratedDeriv 2 (septicSpline 0 1 (N := 1) Nat.one_pos b) (shcmChebyshevNodes i) = -2 ∧
        septicSpline 0 1 (N := 1) Nat.one_pos b 0 = 0 ∧
        septicSpline 0 1 (N := 1) Nat.one_pos b 1 = 0) := by
  have hstep : meshStep 0 1 1 = 1 := by
    rw [meshStep_def]
    norm_num
  have he1 := paperEqFive_eval zero_lt_one (N := 1) Nat.one_pos a 0 shcmChebyshevNodes
    (shcmChebyshevNodes_mem_Icc i)
  have he2 := paperEqFive_deriv_eq zero_lt_one (N := 1) Nat.one_pos a 0 shcmChebyshevNodes
    (shcmChebyshevNodes_mem_Ioo i)
  have he3 := paperEqFive_spline_iteratedDeriv zero_lt_one (N := 1) Nat.one_pos a 0
    shcmChebyshevNodes (shcmChebyshevNodes_mem_Ioo i)
  simp only [collocPoint_unit_one, hstep, one_mul, one_pow] at he1 he2 he3
  have hq := unitInterval_quad_eqFive shcmChebyshevNodes_mem_Ioo i
  simp only [collocPoint_unit_one] at hq
  exact ⟨⟨he1, he2, he3⟩, ⟨hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2⟩⟩

/-- Concrete multi-element (`N = 2`, `h = 1 / 2`) instantiation on `[0, 1]` with reduced
homogeneous Dirichlet degrees of freedom `padDirichletDofs 2 c`: the spline vanishes at `0` and
`1`, is differentiable across the interior mesh interface `1 / 2`, and satisfies the Eq. (5)
scaling identities on every element `k : Fin 2` at both `shcmLegendreNodes` and
`shcmChebyshevNodes`. -/
theorem shcmUnitInterval_twoElem_dirichlet_eqFive (c : Fin 12 → ℝ) (k : Fin 2) (i : Fin 6) :
    let a : Fin 14 → ℝ := padDirichletDofs 2 c
    septicSpline 0 1 (N := 2) Nat.zero_lt_two a 0 = 0 ∧
      septicSpline 0 1 (N := 2) Nat.zero_lt_two a 1 = 0 ∧
      HasDerivAt (septicSpline 0 1 (N := 2) Nat.zero_lt_two a)
        (septicSplineDeriv 0 1 (N := 2) Nat.zero_lt_two a (1 / 2)) (1 / 2) ∧
      (1 / 4 : ℝ) *
          iteratedDeriv 2 (septicSpline 0 1 (N := 2) Nat.zero_lt_two a)
            (collocPoint 0 1 2 k shcmLegendreNodes i) =
        ∑ m : Fin 8,
          elemLocalVec (N := 2) a k m *
            (septicBasisSecondDeriv (1 / 2) m).eval (shcmLegendreNodes i) ∧
      (1 / 4 : ℝ) *
          iteratedDeriv 2 (septicSpline 0 1 (N := 2) Nat.zero_lt_two a)
            (collocPoint 0 1 2 k shcmChebyshevNodes i) =
        ∑ m : Fin 8,
          elemLocalVec (N := 2) a k m *
            (septicBasisSecondDeriv (1 / 2) m).eval (shcmChebyshevNodes i) := by
  have hN : (0 : ℕ) < 2 := Nat.zero_lt_two
  have hstep : meshStep 0 1 2 = 1 / 2 := by
    rw [meshStep_def]
    norm_num
  refine ⟨septicSpline_padDirichletDofs_left zero_lt_one hN c,
    septicSpline_padDirichletDofs_right zero_lt_one hN c, ?_, ?_, ?_⟩
  · exact hasDerivAt_septicSpline_of_mem_Ioo zero_lt_one hN (padDirichletDofs 2 c)
      ⟨by norm_num, by norm_num⟩
  · have he := paperEqFive_spline_iteratedDeriv zero_lt_one hN (padDirichletDofs 2 c) k
      shcmLegendreNodes (shcmLegendreNodes_mem_Ioo i)
    rwa [hstep, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at he
  · have he := paperEqFive_spline_iteratedDeriv zero_lt_one hN (padDirichletDofs 2 c) k
      shcmChebyshevNodes (shcmChebyshevNodes_mem_Ioo i)
    rwa [hstep, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at he

end RegularityAndInstantiation

end PDE.SepticHermiteCollocation
