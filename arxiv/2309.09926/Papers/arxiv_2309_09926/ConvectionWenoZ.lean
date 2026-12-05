module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import Papers.arxiv_2309_09926.IdealWeights
public import Papers.arxiv_2309_09926.ShiftedIndicators

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Remark 4.1 Substencil Polynomials and Fifth-Order WENO-Z Convection Flux

Formalization of:

1. **Remark 4.1 (`lines 640–665`)**: construction of the five-point Lagrange substencil
   interpolation polynomials `wenoZSubstencilPoly` ($\tilde{p}_m$) on $S_m$, degree and nodal
   interpolation properties, connection to `jiangShuPolyIndicator 4` and `wenoZSchemeWeight`
   with linear weights `wenoZIdealWeights = ![4/15, 1/2, 7/30]`, the polynomial WENO-Z
   dispersion flux `wenoZDispersionFluxHalf`, and polynomial exactness
   `gHat5Poly_eq_secondCentralDiff_of_natDegree_le_four` (and direct degree $\le 3$ exactness).
2. **Remark 4.2 & Algorithm 1 Step 2(b) (`lines 177–179, 614, 666–669`)**: fifth-order finite
   difference WENO-Z convection numerical flux with `[BCCD]` linear weights
   `weno5ConvIdealWeights = ![1/10, 3/5, 3/10]`, 3-point quadratic cell-average polynomials
   `weno5ConvCellPoly`, Jiang–Shu smoothness indicator agreement
   `jiangShuPolyIndicator_weno5ConvCellPoly`, Lax–Friedrichs split convection flux
   `weno5ConvLFHalf` / `weno5ConvLFFlux`, constant-state consistency, unconditional
   $\tau_5 = \mathcal{O}(\Delta x^5)$ and $\omega_m - d_m = \mathcal{O}(\Delta x^3)$ at
   $\varepsilon = \Delta x^2$, and fifth-order spatial convergence `weno5ConvOp_isBigO`.

## Main declarations

- Remark 4.1: `Papers.arxiv_2309_09926.subStencil5Node`,
  `Papers.arxiv_2309_09926.wenoZSubstencilPoly`,
  `Papers.arxiv_2309_09926.degree_wenoZSubstencilPoly_lt`,
  `Papers.arxiv_2309_09926.wenoZSubstencilPoly_eval_node`,
  `Papers.arxiv_2309_09926.gHat5Poly_eq_secondCentralDiff_of_natDegree_le_four`,
  `Papers.arxiv_2309_09926.gHat5Poly_direct_eq_secondCentralDiff_of_natDegree_le_three`,
  `Papers.arxiv_2309_09926.wenoZDispBeta`, `Papers.arxiv_2309_09926.wenoZDispWeights`,
  `Papers.arxiv_2309_09926.wenoZDispersionFluxHalf`,
  `Papers.arxiv_2309_09926.wenoZDispersionFluxHalf_const`,
  `Papers.arxiv_2309_09926.wenoZDispersionFluxHalf_eq_substencil`,
  `Papers.arxiv_2309_09926.wenoZDispersionFluxHalf_exact_le_three`,
  `Papers.arxiv_2309_09926.wenoZDispersionFluxHalf_tripleAvg_exact_le_four`.
- Remark 4.2 WENO-Z convection: `Papers.arxiv_2309_09926.weno5ConvIdealWeights`,
  `Papers.arxiv_2309_09926.weno5ConvCoeffs`,
  `Papers.arxiv_2309_09926.weno5ConvSubfluxGrid`,
  `Papers.arxiv_2309_09926.weno5ConvBetaGrid`,
  `Papers.arxiv_2309_09926.weno5ConvCellPoly`,
  `Papers.arxiv_2309_09926.weno5ConvCellPoly_cellAvg`,
  `Papers.arxiv_2309_09926.jiangShuPolyIndicator_weno5ConvCellPoly`,
  `Papers.arxiv_2309_09926.weno5ConvPlusHalf`, `Papers.arxiv_2309_09926.weno5ConvMinusHalf`,
  `Papers.arxiv_2309_09926.weno5ConvLFHalf`, `Papers.arxiv_2309_09926.weno5ConvLFHalf_const`,
  `Papers.arxiv_2309_09926.weno5ConvLFFlux`, `Papers.arxiv_2309_09926.weno5ConvOp`,
  `Papers.arxiv_2309_09926.wenoZTau5_conv_shift_isBigO_pow_five`,
  `Papers.arxiv_2309_09926.weno5ConvWeight_shift_sub_linear_isBigO`,
  `Papers.arxiv_2309_09926.weno5ConvOp_isBigO`,
  `Papers.arxiv_2309_09926.weno5ConvOp_comp_isBigO`.

## Source correspondence

`Dispersive_LR.tex`: MOL semidiscrete convection flux (lines
177–179), Algorithm 1 Step 2(b) (line 614), Remark 4.1 (`\label{eqn:WENOZ}`, lines 640–665),
and Remark 4.2 (lines 666–669).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Set
open scoped Asymptotics Topology

/-! ### 1. Remark 4.1 Substencil Polynomials and Classical Polynomial WENO-Z Dispersion Flux -/

section Remark41PolyWenoZ

/-- Five-point substencil node $x_{i - 2 + m + j}$ for $m \in \{0,1,2\}$ and $j \in \{0,\dots,4\}$
in Remark 4.1. -/
def subStencil5Node (x₀ Δx : ℝ) (i : ℤ) (m : Fin 3) (j : Fin 5) : ℝ :=
  gridNode x₀ Δx (i + (m : ℤ) + (j : ℤ) - 2)

theorem subStencil5Node_def (x₀ Δx : ℝ) (i : ℤ) (m : Fin 3) :
    subStencil5Node x₀ Δx i m = fun j : Fin 5 ↦ gridNode x₀ Δx (i + (m : ℤ) + (j : ℤ) - 2) := by
  rfl

@[simp, grind =] theorem subStencil5Node_apply (x₀ Δx : ℝ) (i : ℤ) (m : Fin 3) (j : Fin 5) :
    subStencil5Node x₀ Δx i m j = gridNode x₀ Δx (i + (m : ℤ) + (j : ℤ) - 2) := by rfl

/-- Injectivity of `subStencil5Node x₀ Δx i m` on `Fin 5` whenever `Δx ≠ 0`. -/
theorem subStencil5Node_injective (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (m : Fin 3) :
    Function.Injective (subStencil5Node x₀ Δx i m) := by
  intro j₁ j₂ h
  simp only [subStencil5Node_apply, gridNode_def] at h
  have hcast : ((j₁ : ℕ) : ℝ) = ((j₂ : ℕ) : ℝ) := by
    have hmul : (((i + (m : ℤ) + (j₁ : ℤ) - 2 : ℤ) : ℝ) -
        ((i + (m : ℤ) + (j₂ : ℤ) - 2 : ℤ) : ℝ)) * Δx = 0 := by linarith
    have hsub := (mul_eq_zero.mp hmul).resolve_right hΔx
    push_cast at hsub
    linarith
  exact Fin.ext (Nat.cast_injective hcast)

/-- Remark 4.1 Lagrange substencil interpolation polynomial $\tilde{p}_m(x)$ of degree $\le 4$ on
$S_m = \{x_{i - 2 + m}, \dots, x_{i + 2 + m}\}$ constructed via `lagrangeInterpLinearMap`. -/
noncomputable def wenoZSubstencilPoly (x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    Polynomial ℝ :=
  (NumericalAnalysis.lagrangeInterpLinearMap (subStencil5Node x₀ Δx i m)
    (fun j ↦ g (subStencil5Node x₀ Δx i m j))).1

theorem wenoZSubstencilPoly_def (x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    wenoZSubstencilPoly x₀ Δx i g m =
      (NumericalAnalysis.lagrangeInterpLinearMap (subStencil5Node x₀ Δx i m)
        (fun j ↦ g (subStencil5Node x₀ Δx i m j))).1 := by rfl

@[simp, grind =] theorem wenoZSubstencilPoly_apply (x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    wenoZSubstencilPoly x₀ Δx i g m =
      Lagrange.interpolate Finset.univ (subStencil5Node x₀ Δx i m)
        (fun j ↦ g (subStencil5Node x₀ Δx i m j)) := by rfl

/-- Degree bound `(wenoZSubstencilPoly x₀ Δx i g m).degree < 5`. -/
theorem degree_wenoZSubstencilPoly_lt (x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    (wenoZSubstencilPoly x₀ Δx i g m).degree < (5 : ℕ) := by
  simpa using NumericalAnalysis.degree_lagrange_interpolate_lt
    (subStencil5Node x₀ Δx i m) (fun j ↦ g (subStencil5Node x₀ Δx i m j))

/-- Natural degree bound `(wenoZSubstencilPoly x₀ Δx i g m).natDegree ≤ 4`. -/
theorem natDegree_wenoZSubstencilPoly_le (x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    (wenoZSubstencilPoly x₀ Δx i g m).natDegree ≤ 4 := by
  have hlt := degree_wenoZSubstencilPoly_lt x₀ Δx i g m
  by_cases h0 : wenoZSubstencilPoly x₀ Δx i g m = 0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le 4
  · exact Nat.lt_succ_iff.mp ((Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt)

/-- Exact nodal interpolation of `wenoZSubstencilPoly` at all five points of $S_m$ (`Δx ≠ 0`). -/
theorem wenoZSubstencilPoly_eval_node (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (g : ℝ → ℝ)
    (m : Fin 3) (j : Fin 5) :
    (wenoZSubstencilPoly x₀ Δx i g m).eval (subStencil5Node x₀ Δx i m j) =
      g (subStencil5Node x₀ Δx i m j) :=
  NumericalAnalysis.lagrangeInterpLinearMap_eval_node (subStencil5Node_injective x₀ hΔx i m)
    (fun k ↦ g (subStencil5Node x₀ Δx i m k)) j

/-- Uniqueness of `wenoZSubstencilPoly` for any polynomial `p` of degree `< 5`. -/
theorem wenoZSubstencilPoly_eq_of_degree_lt (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ)
    (m : Fin 3) {p : Polynomial ℝ} (hp : p.degree < (5 : ℕ)) :
    wenoZSubstencilPoly x₀ Δx i (fun x ↦ p.eval x) m = p := by
  let pSub : Polynomial.degreeLT ℝ (Fintype.card (Fin 5)) :=
    ⟨p, Polynomial.mem_degreeLT.mpr (by simpa using hp)⟩
  have h := NumericalAnalysis.lagrangeInterpLinearMap_polyEval
    (subStencil5Node_injective x₀ hΔx i m) pSub
  simpa [wenoZSubstencilPoly_def, NumericalAnalysis.polyEvalLinearMap_apply, pSub] using
    congrArg Subtype.val h

/-- Constant polynomials reproduce `Polynomial.C c` under `wenoZSubstencilPoly` (`Δx ≠ 0`). -/
theorem wenoZSubstencilPoly_const (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (c : ℝ)
    (m : Fin 3) :
    wenoZSubstencilPoly x₀ Δx i (fun _ ↦ c) m = Polynomial.C c := by
  simpa using wenoZSubstencilPoly_eq_of_degree_lt x₀ hΔx i m (p := Polynomial.C c)
    (lt_of_le_of_lt Polynomial.degree_C_le (by decide))

/-- Adding a constant shifts `wenoZSubstencilPoly` by `Polynomial.C c` (`Δx ≠ 0`). -/
theorem wenoZSubstencilPoly_add_const (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (g : ℝ → ℝ)
    (c : ℝ) (m : Fin 3) :
    wenoZSubstencilPoly x₀ Δx i (fun x ↦ g x + c) m =
      wenoZSubstencilPoly x₀ Δx i g m + Polynomial.C c := by
  have hadd := (NumericalAnalysis.lagrangeInterpLinearMap (subStencil5Node x₀ Δx i m)).map_add
    (fun j ↦ g (subStencil5Node x₀ Δx i m j)) (fun _ ↦ c)
  have hcon : (NumericalAnalysis.lagrangeInterpLinearMap (subStencil5Node x₀ Δx i m)
      (fun _ ↦ c)).1 = Polynomial.C c := wenoZSubstencilPoly_const x₀ hΔx i c m
  have hval := congrArg Subtype.val hadd
  change wenoZSubstencilPoly x₀ Δx i (fun x ↦ g x + c) m =
    wenoZSubstencilPoly x₀ Δx i g m +
      (NumericalAnalysis.lagrangeInterpLinearMap (subStencil5Node x₀ Δx i m)
        (fun _ ↦ c)).1 at hval
  rwa [hcon] at hval

/-- `gHat5Poly` evaluated on the interpolant `wenoZSubstencilPoly` agrees identically with
`gHat5Poly` evaluated on `g` at `gridNode x₀ Δx i` (`Δx ≠ 0`). -/
theorem gHat5Poly_wenoZSubstencilPoly_eq (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (g : ℝ → ℝ)
    (m : Fin 3) :
    gHat5Poly m Δx (fun x ↦ (wenoZSubstencilPoly x₀ Δx i g m).eval x) (gridNode x₀ Δx i) =
      gHat5Poly m Δx g (gridNode x₀ Δx i) := by
  rw [gHat5Poly_apply, gHat5Poly_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hnode : gridNode x₀ Δx i + ((m : ℝ) + (j : ℝ) - 2) * Δx =
      subStencil5Node x₀ Δx i m j := by
    simp only [subStencil5Node_apply, gridNode_def]; push_cast; ring
  rw [hnode, wenoZSubstencilPoly_eval_node x₀ hΔx i g m j]

/-- Exact polynomial reproduction of `gHat5Poly` on triple averages of polynomials of degree `≤ 4`:
for `p.natDegree ≤ 4`, `gHat5Poly m Δx (tripleAvg Δx (fun t ↦ p.eval t)) x₀` equals
`secondCentralDiff Δx (fun t ↦ p.eval t) (x₀ + Δx / 2)`. -/
theorem gHat5Poly_eq_secondCentralDiff_of_natDegree_le_four (m : Fin 3) (Δx x₀ : ℝ)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ 4) :
    gHat5Poly m Δx (tripleAvg Δx (fun t ↦ p.eval t)) x₀ =
      secondCentralDiff Δx (fun t ↦ p.eval t) (x₀ + Δx / 2) := by
  by_cases hΔx : Δx = 0
  · subst hΔx
    simp [gHat5Poly_apply, tripleAvg_def, secondCentralDiff_apply]
    ring
  have hp5 : p.degree < (5 : ℕ) := by
    by_cases h0 : p = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (Nat.lt_succ_of_le hp)
  have htay : ∀ u : ℝ, p.eval (x₀ + u * Δx) =
      ∑ k ∈ Finset.range 5, ((k.factorial : ℝ)⁻¹ * (Polynomial.derivative^[k] p).eval x₀ *
        Δx ^ k) * u ^ k := fun u ↦ by
    have h := NumericalAnalysis.polynomial_eval_add_eq_sum_derivative p hp5 x₀ (u * Δx)
    refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [mul_pow]; ring
  have htriple : ∀ s : ℝ, tripleAvg Δx (fun t ↦ p.eval t) (x₀ + s * Δx) =
      ∑ k ∈ Finset.range 5, tripleAvgMoment k s *
        ((Polynomial.derivative^[k] p).eval x₀ * Δx ^ k) := fun s ↦ by
    rw [tripleAvg_scale hΔx (fun t ↦ p.eval t) x₀ s]
    have hpoly : (fun u : ℝ ↦ p.eval (x₀ + u * Δx)) = fun u ↦
        ∑ k ∈ Finset.range 5, ((Polynomial.derivative^[k] p).eval x₀ * Δx ^ k) *
          (u ^ k / (k.factorial : ℝ)) := by
      ext u; rw [htay u]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpoly, tripleAvg_sum _ _ (fun _ _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm : tripleAvg 1 (fun u ↦ u ^ k / (k.factorial : ℝ)) s = tripleAvgMoment k s := by
      simpa only [mul_one, one_pow] using tripleAvg_pow_div_factorial one_ne_zero k s
    rw [tripleAvg_smul, hm]
    ring
  have hL : gHat5Poly m Δx (tripleAvg Δx (fun t ↦ p.eval t)) x₀ =
      ∑ k ∈ Finset.range 5,
        (∑ j : Fin 5, fluxCoeffs5Limit m j * tripleAvgMoment k ((m : ℝ) + (j : ℝ) - 2)) *
          ((Polynomial.derivative^[k] p).eval x₀ * Δx ^ k) := by
    rw [gHat5Poly_apply]
    simp_rw [htriple, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hR : secondCentralDiff Δx (fun t ↦ p.eval t) (x₀ + Δx / 2) =
      ∑ k ∈ Finset.range 5,
        (((3 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ k + (-1 / 2 : ℝ) ^ k) / (k.factorial : ℝ)) *
          ((Polynomial.derivative^[k] p).eval x₀ * Δx ^ k) := by
    rw [secondCentralDiff_apply,
      show x₀ + Δx / 2 + Δx = x₀ + (3 / 2 : ℝ) * Δx by ring,
      show x₀ + Δx / 2 - Δx = x₀ + (-1 / 2 : ℝ) * Δx by ring,
      show x₀ + Δx / 2 = x₀ + (1 / 2 : ℝ) * Δx by ring,
      htay (3 / 2), htay (1 / 2), htay (-1 / 2)]
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk5 : k < 5 := Finset.mem_range.mp hk
  congr 1
  rw [Fin.sum_univ_five]
  fin_cases m <;> interval_cases k <;>
    norm_num [fluxCoeffs5Limit_apply, tripleAvgMoment_apply, Nat.factorial]

/-- Direct polynomial exactness of `gHat5Poly` (without `tripleAvg`) for polynomials of degree
`≤ 3`. -/
theorem gHat5Poly_direct_eq_secondCentralDiff_of_natDegree_le_three (m : Fin 3) (Δx x₀ : ℝ)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ 3) :
    gHat5Poly m Δx (fun t ↦ p.eval t) x₀ =
      secondCentralDiff Δx (fun t ↦ p.eval t) (x₀ + Δx / 2) := by
  have hp4 : p.degree < (4 : ℕ) := by
    by_cases h0 : p = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mp (Nat.lt_succ_of_le hp)
  have htay : ∀ u : ℝ, p.eval (x₀ + u * Δx) =
      ∑ k ∈ Finset.range 4, ((k.factorial : ℝ)⁻¹ * (Polynomial.derivative^[k] p).eval x₀ *
        Δx ^ k) * u ^ k := fun u ↦ by
    have h := NumericalAnalysis.polynomial_eval_add_eq_sum_derivative p hp4 x₀ (u * Δx)
    refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [mul_pow]; ring
  rw [gHat5Poly_apply, secondCentralDiff_apply,
    show x₀ + Δx / 2 + Δx = x₀ + (3 / 2 : ℝ) * Δx by ring,
    show x₀ + Δx / 2 - Δx = x₀ + (-1 / 2 : ℝ) * Δx by ring,
    show x₀ + Δx / 2 = x₀ + (1 / 2 : ℝ) * Δx by ring]
  simp_rw [htay, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk4 : k < 4 := Finset.mem_range.mp hk
  have hcoef : ∑ j : Fin 5, fluxCoeffs5Limit m j * ((m : ℝ) + (j : ℝ) - 2) ^ k =
      (3 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ k + (-1 / 2 : ℝ) ^ k := by
    rw [Fin.sum_univ_five]
    fin_cases m <;> interval_cases k <;> norm_num [fluxCoeffs5Limit_apply]
  let c := (k.factorial : ℝ)⁻¹ * (Polynomial.derivative^[k] p).eval x₀ * Δx ^ k
  calc ∑ j : Fin 5, fluxCoeffs5Limit m j * (c * ((m : ℝ) + (j : ℝ) - 2) ^ k)
      = c * ∑ j : Fin 5, fluxCoeffs5Limit m j * ((m : ℝ) + (j : ℝ) - 2) ^ k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = c * ((3 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ k + (-1 / 2 : ℝ) ^ k) := by rw [hcoef]
    _ = _ := by dsimp [c]; ring

/-- Remark 4.1 Jiang–Shu smoothness indicator $\beta_m^Z$ (`\label{eqn:WENOZ}`, line 657)
applied to the 5-point Lagrange substencil interpolant `wenoZSubstencilPoly`. -/
noncomputable def wenoZDispBeta (x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) : ℝ :=
  jiangShuPolyIndicator 4 x₀ Δx i (wenoZSubstencilPoly x₀ Δx i g m)

theorem wenoZDispBeta_def (x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    wenoZDispBeta x₀ Δx i g m =
      jiangShuPolyIndicator 4 x₀ Δx i (wenoZSubstencilPoly x₀ Δx i g m) := by rfl

@[simp, grind =] theorem wenoZDispBeta_apply (x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    wenoZDispBeta x₀ Δx i g m =
      jiangShuPolyIndicator 4 x₀ Δx i (wenoZSubstencilPoly x₀ Δx i g m) := by rfl

/-- Nonnegativity of `wenoZDispBeta` for `0 ≤ Δx`. -/
theorem wenoZDispBeta_nonneg (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 ≤ Δx) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    0 ≤ wenoZDispBeta x₀ Δx i g m :=
  jiangShuPolyIndicator_nonneg 4 x₀ hΔx i _

/-- Vanishing of `wenoZDispBeta` on constant functions for `Δx ≠ 0`. -/
theorem wenoZDispBeta_const (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (c : ℝ) (m : Fin 3) :
    wenoZDispBeta x₀ Δx i (fun _ ↦ c) m = 0 := by
  rw [wenoZDispBeta_apply, wenoZSubstencilPoly_const x₀ hΔx i c m, jiangShuPolyIndicator_C]

/-- Shift invariance of `wenoZDispBeta` under adding a constant `c` (`Δx ≠ 0`). -/
theorem wenoZDispBeta_add_const (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (g : ℝ → ℝ) (c : ℝ)
    (m : Fin 3) :
    wenoZDispBeta x₀ Δx i (fun x ↦ g x + c) m = wenoZDispBeta x₀ Δx i g m := by
  rw [wenoZDispBeta_apply, wenoZSubstencilPoly_add_const x₀ hΔx i g c m,
    jiangShuPolyIndicator_add_C]
  rfl

/-- Remark 4.1 WENO-Z dispersive nonlinear weights $\omega_m^Z$ using `wenoZIdealWeights`
(`![4/15, 1/2, 7/30]`) and the Jiang–Shu indicators `wenoZDispBeta`. -/
noncomputable def wenoZDispWeights (ε x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) : ℝ :=
  wenoZSchemeWeight wenoZIdealWeights ε (wenoZDispBeta x₀ Δx i g) m

theorem wenoZDispWeights_def (ε x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) :
    wenoZDispWeights ε x₀ Δx i g =
      wenoZSchemeWeight wenoZIdealWeights ε (wenoZDispBeta x₀ Δx i g) := by rfl

@[simp, grind =] theorem wenoZDispWeights_apply (ε x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) (m : Fin 3) :
    wenoZDispWeights ε x₀ Δx i g m =
      wenoZSchemeWeight wenoZIdealWeights ε (wenoZDispBeta x₀ Δx i g) m := by rfl

/-- Positivity of `wenoZDispWeights` for `0 < ε` and `0 ≤ Δx`. -/
theorem wenoZDispWeights_pos {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 ≤ Δx) (i : ℤ)
    (g : ℝ → ℝ) (m : Fin 3) : 0 < wenoZDispWeights ε x₀ Δx i g m :=
  wenoZSchemeWeight_pos wenoZIdealWeights_nonneg (wenoZIdealWeights_pos m) hε
    (fun k ↦ wenoZDispBeta_nonneg x₀ hΔx i g k)

/-- Partition of unity `∑ m, wenoZDispWeights ε x₀ Δx i g m = 1` for `0 < ε` and `0 ≤ Δx`. -/
theorem sum_wenoZDispWeights_eq_one {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 ≤ Δx)
    (i : ℤ) (g : ℝ → ℝ) : ∑ m : Fin 3, wenoZDispWeights ε x₀ Δx i g m = 1 :=
  sum_wenoZSchemeWeight_eq_one wenoZIdealWeights_nonneg
    (by rw [sum_wenoZIdealWeights_eq_one]; norm_num) hε
    (fun k ↦ wenoZDispBeta_nonneg x₀ hΔx i g k)

/-- Remark 4.1 polynomial WENO-Z numerical dispersion flux at interface $x_{i + 1/2}$:
$\sum_{m=0}^2 \omega_m^Z \hat{G}_{i + 1/2}^{(m),\mathrm{poly}}$. -/
noncomputable def wenoZDispersionFluxHalf (ε x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) : ℝ :=
  ∑ m : Fin 3, wenoZDispWeights ε x₀ Δx i g m * gHat5Poly m Δx g (gridNode x₀ Δx i)

theorem wenoZDispersionFluxHalf_def (ε x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) :
    wenoZDispersionFluxHalf ε x₀ Δx i g =
      ∑ m : Fin 3, wenoZDispWeights ε x₀ Δx i g m * gHat5Poly m Δx g (gridNode x₀ Δx i) := by
  rfl

@[simp, grind =] theorem wenoZDispersionFluxHalf_apply (ε x₀ Δx : ℝ) (i : ℤ) (g : ℝ → ℝ) :
    wenoZDispersionFluxHalf ε x₀ Δx i g =
      ∑ m : Fin 3, wenoZDispWeights ε x₀ Δx i g m * gHat5Poly m Δx g (gridNode x₀ Δx i) := by
  rfl

/-- Constant-flux annihilation of `wenoZDispersionFluxHalf`. -/
theorem wenoZDispersionFluxHalf_const (ε x₀ Δx : ℝ) (i : ℤ) (c : ℝ) :
    wenoZDispersionFluxHalf ε x₀ Δx i (fun _ ↦ c) = 0 := by
  rw [wenoZDispersionFluxHalf_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hs : ∑ j : Fin 5, fluxCoeffs5Limit m j = 0 := by
    rw [Fin.sum_univ_five]; fin_cases m <;> norm_num [fluxCoeffs5Limit_apply]
  rw [gHat5Poly_apply, ← Finset.sum_mul, hs, zero_mul, mul_zero]

/-- Rewriting `wenoZDispersionFluxHalf` directly in terms of the substencil interpolation
polynomials $\tilde{p}_m = \mathrm{wenoZSubstencilPoly}$ (`Δx ≠ 0`). -/
theorem wenoZDispersionFluxHalf_eq_substencil (ε x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ)
    (g : ℝ → ℝ) :
    wenoZDispersionFluxHalf ε x₀ Δx i g =
      ∑ m : Fin 3, wenoZDispWeights ε x₀ Δx i g m *
        gHat5Poly m Δx (fun x ↦ (wenoZSubstencilPoly x₀ Δx i g m).eval x)
          (gridNode x₀ Δx i) := by
  rw [wenoZDispersionFluxHalf_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [gHat5Poly_wenoZSubstencilPoly_eq x₀ hΔx i g m]

/-- Direct polynomial exactness of `wenoZDispersionFluxHalf` for polynomials of degree `≤ 3`. -/
theorem wenoZDispersionFluxHalf_exact_le_three {ε : ℝ}
    (hε : 0 < ε) (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 ≤ Δx) (i : ℤ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 3) :
    wenoZDispersionFluxHalf ε x₀ Δx i (fun x ↦ p.eval x) =
      secondCentralDiff Δx (fun t ↦ p.eval t) (gridNode x₀ Δx i + Δx / 2) := by
  rw [wenoZDispersionFluxHalf_apply]
  simp_rw [gHat5Poly_direct_eq_secondCentralDiff_of_natDegree_le_three _ Δx _ p hp,
    ← Finset.sum_mul, sum_wenoZDispWeights_eq_one hε x₀ hΔx i _, one_mul]

/-- Triple-average polynomial exactness of `wenoZDispersionFluxHalf` for degree `≤ 4`. -/
theorem wenoZDispersionFluxHalf_tripleAvg_exact_le_four {ε : ℝ}
    (hε : 0 < ε) (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 ≤ Δx) (i : ℤ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 4) :
    wenoZDispersionFluxHalf ε x₀ Δx i (tripleAvg Δx (fun t ↦ p.eval t)) =
      secondCentralDiff Δx (fun t ↦ p.eval t) (gridNode x₀ Δx i + Δx / 2) := by
  rw [wenoZDispersionFluxHalf_apply]
  simp_rw [gHat5Poly_eq_secondCentralDiff_of_natDegree_le_four _ Δx _ p hp,
    ← Finset.sum_mul, sum_wenoZDispWeights_eq_one hε x₀ hΔx i _, one_mul]

end Remark41PolyWenoZ

/-! ### 2. Remark 4.2 Fifth-Order FD WENO-Z Convection Flux (`[JS]`, `[BCCD]`) -/

section Weno5Convection

/-- Classical fifth-order WENO-Z convection linear weights $d_0 = 1/10$, $d_1 = 3/5$, $d_2 = 3/10$
from `[BCCD]` (Remark 4.2, line 668). -/
noncomputable def weno5ConvIdealWeights : Fin 3 → ℝ := ![1 / 10, 3 / 5, 3 / 10]

theorem weno5ConvIdealWeights_def : weno5ConvIdealWeights = ![1 / 10, 3 / 5, 3 / 10] := by rfl
@[simp, grind =] theorem weno5ConvIdealWeights_zero : weno5ConvIdealWeights 0 = 1 / 10 := by rfl
@[simp, grind =] theorem weno5ConvIdealWeights_one : weno5ConvIdealWeights 1 = 3 / 5 := by rfl
@[simp, grind =] theorem weno5ConvIdealWeights_two : weno5ConvIdealWeights 2 = 3 / 10 := by rfl

/-- Strict positivity of `weno5ConvIdealWeights`. -/
theorem weno5ConvIdealWeights_pos (m : Fin 3) : 0 < weno5ConvIdealWeights m := by
  fin_cases m <;> norm_num

/-- Nonnegativity of `weno5ConvIdealWeights`. -/
theorem weno5ConvIdealWeights_nonneg (m : Fin 3) : 0 ≤ weno5ConvIdealWeights m :=
  (weno5ConvIdealWeights_pos m).le

/-- Partition of unity `∑ m, weno5ConvIdealWeights m = 1`. -/
theorem sum_weno5ConvIdealWeights_eq_one : ∑ m : Fin 3, weno5ConvIdealWeights m = 1 := by
  rw [Fin.sum_univ_three]; norm_num

/-- Three-point substencil reconstruction weights for fifth-order FD WENO convection (`[JS]`). -/
noncomputable def weno5ConvCoeffs : Fin 3 → Fin 3 → ℝ
  | 0 => ![1 / 3, -7 / 6, 11 / 6]
  | 1 => ![-1 / 6, 5 / 6, 1 / 3]
  | 2 => ![1 / 3, 5 / 6, -1 / 6]

theorem weno5ConvCoeffs_def (m : Fin 3) :
    weno5ConvCoeffs m = match m with
      | 0 => ![1 / 3, -7 / 6, 11 / 6]
      | 1 => ![-1 / 6, 5 / 6, 1 / 3]
      | 2 => ![1 / 3, 5 / 6, -1 / 6] := by
  fin_cases m <;> rfl

@[simp, grind =] theorem weno5ConvCoeffs_zero :
    weno5ConvCoeffs 0 = ![1 / 3, -7 / 6, 11 / 6] := by rfl
@[simp, grind =] theorem weno5ConvCoeffs_one :
    weno5ConvCoeffs 1 = ![-1 / 6, 5 / 6, 1 / 3] := by rfl
@[simp, grind =] theorem weno5ConvCoeffs_two :
    weno5ConvCoeffs 2 = ![1 / 3, 5 / 6, -1 / 6] := by rfl

/-- Three-point substencil convection flux $q_m$ on grid vector `v : ℤ → ℝ` at interface `i + 1/2`.
-/
noncomputable def weno5ConvSubfluxGrid (v : ℤ → ℝ) (i : ℤ) (m : Fin 3) : ℝ :=
  ∑ j : Fin 3, weno5ConvCoeffs m j * v (i + (m : ℤ) + (j : ℤ) - 2)

theorem weno5ConvSubfluxGrid_def (v : ℤ → ℝ) (i : ℤ) (m : Fin 3) :
    weno5ConvSubfluxGrid v i m =
      ∑ j : Fin 3, weno5ConvCoeffs m j * v (i + (m : ℤ) + (j : ℤ) - 2) := by rfl

@[simp, grind =] theorem weno5ConvSubfluxGrid_apply (v : ℤ → ℝ) (i : ℤ) (m : Fin 3) :
    weno5ConvSubfluxGrid v i m =
      ∑ j : Fin 3, weno5ConvCoeffs m j * v (i + (m : ℤ) + (j : ℤ) - 2) := by rfl

theorem weno5ConvSubfluxGrid_const (c : ℝ) (i : ℤ) (m : Fin 3) :
    weno5ConvSubfluxGrid (fun _ ↦ c) i m = c := by
  rw [weno5ConvSubfluxGrid_apply, Fin.sum_univ_three]
  fin_cases m <;> norm_num <;> ring

/-- Jiang–Shu quadratic smoothness indicator $\beta_m^{\mathrm{conv}}$ on grid vector `v : ℤ → ℝ`
at cell `i` (`[JS]` Eq. (2.63)–(2.65)). -/
noncomputable def weno5ConvBetaGrid (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ
  | 0 => (13 / 12 : ℝ) * (v (i - 2) - 2 * v (i - 1) + v i) ^ 2 +
      (1 / 4 : ℝ) * (v (i - 2) - 4 * v (i - 1) + 3 * v i) ^ 2
  | 1 => (13 / 12 : ℝ) * (v (i - 1) - 2 * v i + v (i + 1)) ^ 2 +
      (1 / 4 : ℝ) * (v (i - 1) - v (i + 1)) ^ 2
  | 2 => (13 / 12 : ℝ) * (v i - 2 * v (i + 1) + v (i + 2)) ^ 2 +
      (1 / 4 : ℝ) * (3 * v i - 4 * v (i + 1) + v (i + 2)) ^ 2

theorem weno5ConvBetaGrid_def (v : ℤ → ℝ) (i : ℤ) (m : Fin 3) :
    weno5ConvBetaGrid v i m = match m with
      | 0 => (13 / 12 : ℝ) * (v (i - 2) - 2 * v (i - 1) + v i) ^ 2 +
          (1 / 4 : ℝ) * (v (i - 2) - 4 * v (i - 1) + 3 * v i) ^ 2
      | 1 => (13 / 12 : ℝ) * (v (i - 1) - 2 * v i + v (i + 1)) ^ 2 +
          (1 / 4 : ℝ) * (v (i - 1) - v (i + 1)) ^ 2
      | 2 => (13 / 12 : ℝ) * (v i - 2 * v (i + 1) + v (i + 2)) ^ 2 +
          (1 / 4 : ℝ) * (3 * v i - 4 * v (i + 1) + v (i + 2)) ^ 2 := by
  fin_cases m <;> rfl

@[simp, grind =] theorem weno5ConvBetaGrid_zero (v : ℤ → ℝ) (i : ℤ) :
    weno5ConvBetaGrid v i 0 =
      (13 / 12 : ℝ) * (v (i - 2) - 2 * v (i - 1) + v i) ^ 2 +
        (1 / 4 : ℝ) * (v (i - 2) - 4 * v (i - 1) + 3 * v i) ^ 2 := by rfl

@[simp, grind =] theorem weno5ConvBetaGrid_one (v : ℤ → ℝ) (i : ℤ) :
    weno5ConvBetaGrid v i 1 =
      (13 / 12 : ℝ) * (v (i - 1) - 2 * v i + v (i + 1)) ^ 2 +
        (1 / 4 : ℝ) * (v (i - 1) - v (i + 1)) ^ 2 := by rfl

@[simp, grind =] theorem weno5ConvBetaGrid_two (v : ℤ → ℝ) (i : ℤ) :
    weno5ConvBetaGrid v i 2 =
      (13 / 12 : ℝ) * (v i - 2 * v (i + 1) + v (i + 2)) ^ 2 +
        (1 / 4 : ℝ) * (3 * v i - 4 * v (i + 1) + v (i + 2)) ^ 2 := by rfl

/-- Nonnegativity of `weno5ConvBetaGrid`. -/
theorem weno5ConvBetaGrid_nonneg (v : ℤ → ℝ) (i : ℤ) (m : Fin 3) :
    0 ≤ weno5ConvBetaGrid v i m := by
  fin_cases m <;> dsimp [weno5ConvBetaGrid] <;> positivity

@[simp] theorem weno5ConvBetaGrid_const (c : ℝ) (i : ℤ) (m : Fin 3) :
    weno5ConvBetaGrid (fun _ ↦ c) i m = 0 := by
  fin_cases m <;> dsimp [weno5ConvBetaGrid] <;> ring

private noncomputable def weno5ConvA1 (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ
  | 0 => (v (i - 2) - 4 * v (i - 1) + 3 * v i) / 2
  | 1 => (v (i + 1) - v (i - 1)) / 2
  | 2 => (-3 * v i + 4 * v (i + 1) - v (i + 2)) / 2

private noncomputable def weno5ConvA2 (v : ℤ → ℝ) (i : ℤ) : Fin 3 → ℝ
  | 0 => (v (i - 2) - 2 * v (i - 1) + v i) / 2
  | 1 => (v (i - 1) - 2 * v i + v (i + 1)) / 2
  | 2 => (v i - 2 * v (i + 1) + v (i + 2)) / 2

private noncomputable def weno5ConvA0 (v : ℤ → ℝ) (i : ℤ) (m : Fin 3) : ℝ :=
  v i - weno5ConvA2 v i m / 12

/-- Quadratic cell-average reconstruction polynomial on the 3-point convection substencil
`{i - 2 + m, i - 1 + m, i + m}` centered at `gridNode x₀ Δx i`. -/
noncomputable def weno5ConvCellPoly (x₀ Δx : ℝ) (i : ℤ) (v : ℤ → ℝ) (m : Fin 3) : Polynomial ℝ :=
  let u : Polynomial ℝ := Polynomial.C Δx⁻¹ * (Polynomial.X - Polynomial.C (gridNode x₀ Δx i))
  let a1 : ℝ := match m with
    | 0 => (v (i - 2) - 4 * v (i - 1) + 3 * v i) / 2
    | 1 => (v (i + 1) - v (i - 1)) / 2
    | 2 => (-3 * v i + 4 * v (i + 1) - v (i + 2)) / 2
  let a2 : ℝ := match m with
    | 0 => (v (i - 2) - 2 * v (i - 1) + v i) / 2
    | 1 => (v (i - 1) - 2 * v i + v (i + 1)) / 2
    | 2 => (v i - 2 * v (i + 1) + v (i + 2)) / 2
  Polynomial.C (v i - a2 / 12) + Polynomial.C a1 * u + Polynomial.C a2 * u ^ 2

theorem weno5ConvCellPoly_def (x₀ Δx : ℝ) (i : ℤ) (v : ℤ → ℝ) (m : Fin 3) :
    weno5ConvCellPoly x₀ Δx i v m =
      let u : Polynomial ℝ := Polynomial.C Δx⁻¹ * (Polynomial.X - Polynomial.C (gridNode x₀ Δx i))
      let a1 : ℝ := match m with
        | 0 => (v (i - 2) - 4 * v (i - 1) + 3 * v i) / 2
        | 1 => (v (i + 1) - v (i - 1)) / 2
        | 2 => (-3 * v i + 4 * v (i + 1) - v (i + 2)) / 2
      let a2 : ℝ := match m with
        | 0 => (v (i - 2) - 2 * v (i - 1) + v i) / 2
        | 1 => (v (i - 1) - 2 * v i + v (i + 1)) / 2
        | 2 => (v i - 2 * v (i + 1) + v (i + 2)) / 2
      Polynomial.C (v i - a2 / 12) + Polynomial.C a1 * u + Polynomial.C a2 * u ^ 2 := by rfl

private lemma weno5ConvCellPoly_eq (x₀ Δx : ℝ) (i : ℤ) (v : ℤ → ℝ) (m : Fin 3) :
    weno5ConvCellPoly x₀ Δx i v m =
      let u : Polynomial ℝ := Polynomial.C Δx⁻¹ * (Polynomial.X - Polynomial.C (gridNode x₀ Δx i))
      Polynomial.C (weno5ConvA0 v i m) + Polynomial.C (weno5ConvA1 v i m) * u +
        Polynomial.C (weno5ConvA2 v i m) * u ^ 2 := by
  fin_cases m <;> rfl

/-- Evaluation of `weno5ConvCellPoly` at `gridInterface x₀ Δx i` reproduces `weno5ConvSubfluxGrid`
whenever `Δx ≠ 0`. -/
theorem weno5ConvCellPoly_eval_interface (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (v : ℤ → ℝ)
    (m : Fin 3) :
    (weno5ConvCellPoly x₀ Δx i v m).eval (gridInterface x₀ Δx i) =
      weno5ConvSubfluxGrid v i m := by
  have hu : Δx⁻¹ * (gridInterface x₀ Δx i - gridNode x₀ Δx i) = 1 / 2 := by
    rw [gridInterface_def, gridNode_def]
    have hdiff : x₀ + ((i : ℝ) + 1 / 2) * Δx - (x₀ + (i : ℝ) * Δx) = (1 / 2) * Δx := by ring
    rw [hdiff]; field_simp [hΔx]
  rw [weno5ConvCellPoly_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, hu]
  rw [weno5ConvSubfluxGrid_apply, Fin.sum_univ_three]
  fin_cases m <;> dsimp [weno5ConvA0, weno5ConvA1, weno5ConvA2] <;> norm_num <;> ring_nf

/-- Cell-average consistency: for `Δx ≠ 0`, `weno5ConvCellPoly` has cell average `v (i + m + j - 2)`
on each cell $I_{i - 2 + m + j}$ ($j \in \{0, 1, 2\}$). -/
theorem weno5ConvCellPoly_cellAvg (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ) (v : ℤ → ℝ)
    (m j : Fin 3) :
    Δx⁻¹ * ∫ x in gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 3)..
        gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 2),
        (weno5ConvCellPoly x₀ Δx i v m).eval x =
      v (i + (m : ℤ) + (j : ℤ) - 2) := by
  let xᵢ := gridNode x₀ Δx i
  let a₀ := weno5ConvA0 v i m
  let a₁ := weno5ConvA1 v i m
  let a₂ := weno5ConvA2 v i m
  let P : ℝ → ℝ := fun x ↦
    a₀ * (x - xᵢ) + (a₁ * Δx / 2) * ((x - xᵢ) / Δx) ^ 2 +
      (a₂ * Δx / 3) * ((x - xᵢ) / Δx) ^ 3
  have hp_eq : ∀ x : ℝ, (weno5ConvCellPoly x₀ Δx i v m).eval x =
      a₀ + a₁ * ((x - xᵢ) / Δx) + a₂ * ((x - xᵢ) / Δx) ^ 2 := fun x ↦ by
    rw [weno5ConvCellPoly_eq]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X]
    simp only [xᵢ, a₀, a₁, a₂, div_eq_inv_mul]
  have hderiv : ∀ x : ℝ, HasDerivAt P ((weno5ConvCellPoly x₀ Δx i v m).eval x) x := fun x ↦ by
    rw [hp_eq x]
    have hu : HasDerivAt (fun y : ℝ ↦ (y - xᵢ) / Δx) Δx⁻¹ x := by
      simpa [div_eq_inv_mul, mul_one] using ((hasDerivAt_id' x).sub_const xᵢ).div_const Δx
    have h0 : HasDerivAt (fun y : ℝ ↦ a₀ * (y - xᵢ)) a₀ x := by
      simpa using ((hasDerivAt_id' x).sub_const xᵢ).const_mul a₀
    have h1 : HasDerivAt (fun y : ℝ ↦ (a₁ * Δx / 2) * ((y - xᵢ) / Δx) ^ 2)
        (a₁ * ((x - xᵢ) / Δx)) x := by
      have hd := (hu.pow 2).const_mul (a₁ * Δx / 2)
      refine hd.congr_deriv ?_; norm_num; field_simp [hΔx]
    have h2 : HasDerivAt (fun y : ℝ ↦ (a₂ * Δx / 3) * ((y - xᵢ) / Δx) ^ 3)
        (a₂ * ((x - xᵢ) / Δx) ^ 2) x := by
      have hd := (hu.pow 3).const_mul (a₂ * Δx / 3)
      refine hd.congr_deriv ?_; norm_num; field_simp [hΔx]
    exact (h0.add h1).add h2
  have hcont : Continuous fun x : ℝ ↦ (weno5ConvCellPoly x₀ Δx i v m).eval x :=
    (by fun_prop : Continuous fun x : ℝ ↦
      a₀ + a₁ * ((x - xᵢ) / Δx) + a₂ * ((x - xᵢ) / Δx) ^ 2).congr fun x ↦ (hp_eq x).symm
  have hint : ∫ x in gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 3)..
      gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 2),
      (weno5ConvCellPoly x₀ Δx i v m).eval x =
      P (gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 2)) -
        P (gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 3)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (hcont.intervalIntegrable _ _)
  let s : ℝ := (m : ℝ) + (j : ℝ) - 2
  have huR : (gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 2) - xᵢ) / Δx = s + 1 / 2 := by
    simp only [xᵢ, s, gridInterface_def, gridNode_def]
    push_cast
    have h : x₀ + ((i : ℝ) + (m : ℝ) + (j : ℝ) - 2 + 1 / 2) * Δx - (x₀ + (i : ℝ) * Δx) =
        ((m : ℝ) + (j : ℝ) - 2 + 1 / 2) * Δx := by ring
    rw [h, mul_div_cancel_right₀ _ hΔx]
  have huL : (gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 3) - xᵢ) / Δx = s - 1 / 2 := by
    simp only [xᵢ, s, gridInterface_def, gridNode_def]
    push_cast
    have h : x₀ + ((i : ℝ) + (m : ℝ) + (j : ℝ) - 3 + 1 / 2) * Δx - (x₀ + (i : ℝ) * Δx) =
        ((m : ℝ) + (j : ℝ) - 2 - 1 / 2) * Δx := by ring
    rw [h, mul_div_cancel_right₀ _ hΔx]
  have hsubR : gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 2) - xᵢ = (s + 1 / 2) * Δx := by
    simp only [xᵢ, s, gridInterface_def, gridNode_def]; push_cast; ring
  have hsubL : gridInterface x₀ Δx (i + (m : ℤ) + (j : ℤ) - 3) - xᵢ = (s - 1 / 2) * Δx := by
    simp only [xᵢ, s, gridInterface_def, gridNode_def]; push_cast; ring
  rw [hint]
  dsimp only [P]
  rw [huR, huL, hsubR, hsubL]
  have havg : Δx⁻¹ *
      ((a₀ * ((s + 1 / 2) * Δx) + a₁ * Δx / 2 * (s + 1 / 2) ^ 2 +
          a₂ * Δx / 3 * (s + 1 / 2) ^ 3) -
        (a₀ * ((s - 1 / 2) * Δx) + a₁ * Δx / 2 * (s - 1 / 2) ^ 2 +
          a₂ * Δx / 3 * (s - 1 / 2) ^ 3)) =
      a₀ + a₁ * s + a₂ * (s ^ 2 + 1 / 12) := by
    field_simp [hΔx]; ring
  rw [havg]
  dsimp only [a₀, a₁, a₂, s]
  fin_cases m <;> fin_cases j <;>
    simp only [weno5ConvA0, weno5ConvA1, weno5ConvA2] <;> norm_num <;> ring_nf

private lemma intervalIntegral_sq_affine (x₀ Δx : ℝ) (i : ℤ) (A B : ℝ) :
    ∫ x in gridInterface x₀ Δx (i - 1)..gridInterface x₀ Δx i,
      (A + B * (x - gridNode x₀ Δx i)) ^ 2 =
      A ^ 2 * Δx + (B ^ 2 / 12) * Δx ^ 3 := by
  let xᵢ := gridNode x₀ Δx i
  let P : ℝ → ℝ := fun x ↦
    A ^ 2 * (x - xᵢ) + (A * B) * (x - xᵢ) ^ 2 + (B ^ 2 / 3) * (x - xᵢ) ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt P ((A + B * (x - xᵢ)) ^ 2) x := fun x ↦ by
    have h0 : HasDerivAt (fun y : ℝ ↦ A ^ 2 * (y - xᵢ)) (A ^ 2) x := by
      simpa using ((hasDerivAt_id' x).sub_const xᵢ).const_mul (A ^ 2)
    have h1 : HasDerivAt (fun y : ℝ ↦ (A * B) * (y - xᵢ) ^ 2) (2 * A * B * (x - xᵢ)) x := by
      have hd := (((hasDerivAt_id' x).sub_const xᵢ).pow 2).const_mul (A * B)
      refine hd.congr_deriv ?_; norm_num; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ (B ^ 2 / 3) * (y - xᵢ) ^ 3) (B ^ 2 * (x - xᵢ) ^ 2) x := by
      have hd := (((hasDerivAt_id' x).sub_const xᵢ).pow 3).const_mul (B ^ 2 / 3)
      refine hd.congr_deriv ?_; norm_num; ring
    exact ((h0.add h1).add h2).congr_deriv (by ring)
  have hcont : Continuous fun x : ℝ ↦ (A + B * (x - xᵢ)) ^ 2 := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable _ _)]
  have hR : gridInterface x₀ Δx i - xᵢ = Δx / 2 := by
    simp only [xᵢ, gridInterface_def, gridNode_def]; ring
  have hL : gridInterface x₀ Δx (i - 1) - xᵢ = -(Δx / 2) := by
    simp only [xᵢ, gridInterface_def, gridNode_def, Int.cast_sub, Int.cast_one]; ring
  dsimp only [P]
  rw [hR, hL]
  ring

/-- Exact Jiang–Shu indicator bridge: for `Δx ≠ 0`, `jiangShuPolyIndicator 2 x₀ Δx i` applied to
`weno5ConvCellPoly` agrees identically with the explicit WENO5 convection indicator
`weno5ConvBetaGrid v i m`. -/
theorem jiangShuPolyIndicator_weno5ConvCellPoly (x₀ : ℝ) {Δx : ℝ} (hΔx : Δx ≠ 0) (i : ℤ)
    (v : ℤ → ℝ) (m : Fin 3) :
    jiangShuPolyIndicator 2 x₀ Δx i (weno5ConvCellPoly x₀ Δx i v m) = weno5ConvBetaGrid v i m := by
  let xᵢ := gridNode x₀ Δx i
  let a₁ := weno5ConvA1 v i m
  let a₂ := weno5ConvA2 v i m
  let p := weno5ConvCellPoly x₀ Δx i v m
  let u : Polynomial ℝ := Polynomial.C Δx⁻¹ * (Polynomial.X - Polynomial.C xᵢ)
  have hu_deriv : Polynomial.derivative u = Polynomial.C Δx⁻¹ := by
    dsimp [u]; simp
  have hp_d1 : Polynomial.derivative p =
      Polynomial.C (a₁ * Δx⁻¹) + Polynomial.C (2 * a₂ * Δx⁻¹) * u := by
    have hu_eq : Polynomial.C Δx⁻¹ * (Polynomial.X - Polynomial.C (gridNode x₀ Δx i)) = u := rfl
    dsimp [p]
    rw [weno5ConvCellPoly_eq]
    dsimp only
    rw [hu_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, zero_mul, Polynomial.derivative_pow, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, hu_deriv, Polynomial.C_mul, Polynomial.C_ofNat]
    ring
  have hp_d2 : Polynomial.derivative^[2] p = Polynomial.C (2 * a₂ * (Δx⁻¹) ^ 2) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hp_d1]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
      Polynomial.derivative_mul, zero_mul, hu_deriv, Polynomial.C_mul, Polynomial.C_pow]
    ring
  have hd1_eval : ∀ x : ℝ, ((Polynomial.derivative^[1] p).eval x) ^ 2 =
      (a₁ / Δx + (2 * a₂ / Δx ^ 2) * (x - xᵢ)) ^ 2 := fun x ↦ by
    rw [Function.iterate_one, hp_d1]
    simp only [u, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    ring
  have hd2_eval : ∀ x : ℝ, ((Polynomial.derivative^[2] p).eval x) ^ 2 =
      (2 * a₂ / Δx ^ 2 + 0 * (x - xᵢ)) ^ 2 := fun x ↦ by
    rw [hp_d2]
    simp only [Polynomial.eval_C]
    ring
  rw [jiangShuPolyIndicator_def]
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  simp only [Nat.mul_one, show 2 * 1 - 1 = 1 by decide, pow_one, show 2 * 2 - 1 = 3 by decide]
  have hi1 : ∫ x in gridInterface x₀ Δx (i - 1)..gridInterface x₀ Δx i,
      ((Polynomial.derivative^[1] p).eval x) ^ 2 =
      (a₁ / Δx) ^ 2 * Δx + ((2 * a₂ / Δx ^ 2) ^ 2 / 12) * Δx ^ 3 := by
    simp_rw [hd1_eval]
    exact intervalIntegral_sq_affine x₀ Δx i (a₁ / Δx) (2 * a₂ / Δx ^ 2)
  have hi2 : ∫ x in gridInterface x₀ Δx (i - 1)..gridInterface x₀ Δx i,
      ((Polynomial.derivative^[2] p).eval x) ^ 2 =
      (2 * a₂ / Δx ^ 2) ^ 2 * Δx + (0 ^ 2 / 12) * Δx ^ 3 := by
    simp_rw [hd2_eval]
    exact intervalIntegral_sq_affine x₀ Δx i (2 * a₂ / Δx ^ 2) 0
  rw [show (Polynomial.derivative^[1] (weno5ConvCellPoly x₀ Δx i v m)) =
      Polynomial.derivative^[1] p from rfl,
    show (Polynomial.derivative^[2] (weno5ConvCellPoly x₀ Δx i v m)) =
      Polynomial.derivative^[2] p from rfl,
    hi1, hi2]
  have halg : Δx * ((a₁ / Δx) ^ 2 * Δx + ((2 * a₂ / Δx ^ 2) ^ 2 / 12) * Δx ^ 3) +
      Δx ^ 3 * ((2 * a₂ / Δx ^ 2) ^ 2 * Δx + (0 ^ 2 / 12) * Δx ^ 3) =
      a₁ ^ 2 + (13 / 3 : ℝ) * a₂ ^ 2 := by
    field_simp [hΔx]; ring
  rw [halg]
  fin_cases m <;> dsimp [a₁, a₂, weno5ConvA1, weno5ConvA2, weno5ConvBetaGrid] <;> ring

/-- Positive fifth-order FD WENO-Z convection flux at interface `i + 1/2` on grid vector `v`. -/
noncomputable def weno5ConvPlusHalf (ε : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  ∑ m : Fin 3,
    wenoZSchemeWeight weno5ConvIdealWeights ε (weno5ConvBetaGrid v i) m *
      weno5ConvSubfluxGrid v i m

theorem weno5ConvPlusHalf_def (ε : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5ConvPlusHalf ε v i =
      ∑ m : Fin 3,
        wenoZSchemeWeight weno5ConvIdealWeights ε (weno5ConvBetaGrid v i) m *
          weno5ConvSubfluxGrid v i m := by rfl

@[simp, grind =] theorem weno5ConvPlusHalf_apply (ε : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5ConvPlusHalf ε v i =
      ∑ m : Fin 3,
        wenoZSchemeWeight weno5ConvIdealWeights ε (weno5ConvBetaGrid v i) m *
          weno5ConvSubfluxGrid v i m := by rfl

/-- Mirrored negative fifth-order FD WENO-Z convection flux at interface `i + 1/2`. -/
noncomputable def weno5ConvMinusHalf (ε : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  weno5ConvPlusHalf ε (fun k ↦ v (2 * i + 1 - k)) i

theorem weno5ConvMinusHalf_def (ε : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5ConvMinusHalf ε v i = weno5ConvPlusHalf ε (fun k ↦ v (2 * i + 1 - k)) i := by rfl

@[simp, grind =] theorem weno5ConvMinusHalf_apply (ε : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    weno5ConvMinusHalf ε v i = weno5ConvPlusHalf ε (fun k ↦ v (2 * i + 1 - k)) i := by rfl

/-- Full Lax–Friedrichs fifth-order FD WENO-Z convection numerical flux $\hat{F}_{i + 1/2}$
constructed from `NumericalAnalysis.lfFluxPos` and `NumericalAnalysis.lfFluxNeg` (Algorithm 1
Step 2(b) and Remark 4.2). -/
noncomputable def weno5ConvLFHalf (ε α : ℝ) (f : ℝ → ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  weno5ConvPlusHalf ε (fun k ↦ NumericalAnalysis.lfFluxPos α (f (u k)) (u k)) i +
    weno5ConvMinusHalf ε (fun k ↦ NumericalAnalysis.lfFluxNeg α (f (u k)) (u k)) i

theorem weno5ConvLFHalf_def (ε α : ℝ) (f : ℝ → ℝ) (u : ℤ → ℝ) (i : ℤ) :
    weno5ConvLFHalf ε α f u i =
      weno5ConvPlusHalf ε (fun k ↦ NumericalAnalysis.lfFluxPos α (f (u k)) (u k)) i +
        weno5ConvMinusHalf ε (fun k ↦ NumericalAnalysis.lfFluxNeg α (f (u k)) (u k)) i := by
  rfl

@[simp, grind =] theorem weno5ConvLFHalf_apply (ε α : ℝ) (f : ℝ → ℝ) (u : ℤ → ℝ) (i : ℤ) :
    weno5ConvLFHalf ε α f u i =
      weno5ConvPlusHalf ε (fun k ↦ NumericalAnalysis.lfFluxPos α (f (u k)) (u k)) i +
        weno5ConvMinusHalf ε (fun k ↦ NumericalAnalysis.lfFluxNeg α (f (u k)) (u k)) i := by
  rfl

/-- Constant-state consistency of `weno5ConvPlusHalf` (`0 < ε`). -/
theorem weno5ConvPlusHalf_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) (i : ℤ) :
    weno5ConvPlusHalf ε (fun _ ↦ c) i = c := by
  rw [weno5ConvPlusHalf_apply]
  simp_rw [weno5ConvSubfluxGrid_const]
  have hβ : weno5ConvBetaGrid (fun _ ↦ c) i = fun _ ↦ 0 :=
    funext fun m ↦ weno5ConvBetaGrid_const c i m
  rw [← Finset.sum_mul, hβ, sum_wenoZSchemeWeight_eq_one weno5ConvIdealWeights_nonneg
      (by rw [sum_weno5ConvIdealWeights_eq_one]; norm_num) hε (fun _ ↦ le_rfl),
    one_mul]

/-- Exact physical-flux consistency of `weno5ConvLFHalf` on constant states `u ≡ c` (`0 < ε`):
$\hat{F}_{i + 1/2}(c, \dots, c) = f(c)$. -/
theorem weno5ConvLFHalf_const {ε : ℝ} (hε : 0 < ε) (α : ℝ) (f : ℝ → ℝ) (c : ℝ) (i : ℤ) :
    weno5ConvLFHalf ε α f (fun _ ↦ c) i = f c := by
  rw [weno5ConvLFHalf_apply, weno5ConvMinusHalf_apply, weno5ConvPlusHalf_const hε,
    weno5ConvPlusHalf_const hε, NumericalAnalysis.lfFluxPos_add_lfFluxNeg]

/-- Continuous-argument 5-point ideal linear convection flux $\sum_m d_m^{\mathrm{conv}} q_m$. -/
noncomputable def weno5ConvLinearFlux (F : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  (1 / 30 : ℝ) * F (x₀ - 2 * Δx) - (13 / 60 : ℝ) * F (x₀ - Δx) + (47 / 60 : ℝ) * F x₀ +
    (9 / 20 : ℝ) * F (x₀ + Δx) - (1 / 20 : ℝ) * F (x₀ + 2 * Δx)

/-- Continuous-argument 3-point substencil convection flux $q_m$ at interface `x₀ + Δx / 2`. -/
noncomputable def weno5ConvSubflux (F : ℝ → ℝ) (x₀ Δx : ℝ) (m : Fin 3) : ℝ :=
  ∑ j : Fin 3, weno5ConvCoeffs m j * F (x₀ + ((m : ℝ) + (j : ℝ) - 2) * Δx)

/-- Continuous-argument Jiang–Shu smoothness indicator $\beta_m^{\mathrm{conv}}$ at `x₀`. -/
noncomputable def weno5ConvBeta (F : ℝ → ℝ) (x₀ Δx : ℝ) : Fin 3 → ℝ
  | 0 => (13 / 12 : ℝ) * (F (x₀ - 2 * Δx) - 2 * F (x₀ - Δx) + F x₀) ^ 2 +
      (1 / 4 : ℝ) * (F (x₀ - 2 * Δx) - 4 * F (x₀ - Δx) + 3 * F x₀) ^ 2
  | 1 => (13 / 12 : ℝ) * (F (x₀ - Δx) - 2 * F x₀ + F (x₀ + Δx)) ^ 2 +
      (1 / 4 : ℝ) * (F (x₀ - Δx) - F (x₀ + Δx)) ^ 2
  | 2 => (13 / 12 : ℝ) * (F x₀ - 2 * F (x₀ + Δx) + F (x₀ + 2 * Δx)) ^ 2 +
      (1 / 4 : ℝ) * (3 * F x₀ - 4 * F (x₀ + Δx) + F (x₀ + 2 * Δx)) ^ 2

/-- Continuous-argument positive fifth-order WENO-Z convection flux at `x₀ + Δx / 2`. -/
noncomputable def weno5ConvPlusFlux (ε : ℝ) (F : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  ∑ m : Fin 3,
    wenoZSchemeWeight weno5ConvIdealWeights ε (weno5ConvBeta F x₀ Δx) m *
      weno5ConvSubflux F x₀ Δx m

/-- Continuous-argument mirrored negative fifth-order WENO-Z convection flux at `x₀ + Δx / 2`. -/
noncomputable def weno5ConvMinusFlux (ε : ℝ) (Fminus : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  weno5ConvPlusFlux ε (fun t ↦ Fminus (2 * x₀ + Δx - t)) x₀ Δx

/-- Continuous-argument Lax–Friedrichs WENO-Z convection flux $\hat{F}_{i+1/2}$ at `x₀ + Δx / 2`.
-/
noncomputable def weno5ConvLFFlux (ε α : ℝ) (f u : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  weno5ConvPlusFlux ε (fun x ↦ NumericalAnalysis.lfFluxPos α (f (u x)) (u x)) x₀ Δx +
    weno5ConvMinusFlux ε (fun x ↦ NumericalAnalysis.lfFluxNeg α (f (u x)) (u x)) x₀ Δx

/-- Conservative WENO-Z finite-difference convection operator
$(\hat{F}_{i+1/2} - \hat{F}_{i-1/2}) / \Delta x$ approximating $(f(u))_x\big|_{x = x_0}$. -/
noncomputable def weno5ConvOp (ε α : ℝ) (f u : ℝ → ℝ) (x₀ Δx : ℝ) : ℝ :=
  (weno5ConvLFFlux ε α f u x₀ Δx - weno5ConvLFFlux ε α f u (x₀ - Δx) Δx) / Δx

theorem weno5ConvLinearFlux_def (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    weno5ConvLinearFlux F x₀ Δx =
      (1 / 30 : ℝ) * F (x₀ - 2 * Δx) - (13 / 60 : ℝ) * F (x₀ - Δx) + (47 / 60 : ℝ) * F x₀ +
        (9 / 20 : ℝ) * F (x₀ + Δx) - (1 / 20 : ℝ) * F (x₀ + 2 * Δx) := by rfl

theorem weno5ConvPlusFlux_def (ε : ℝ) (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    weno5ConvPlusFlux ε F x₀ Δx =
      ∑ m : Fin 3,
        wenoZSchemeWeight weno5ConvIdealWeights ε (weno5ConvBeta F x₀ Δx) m *
          weno5ConvSubflux F x₀ Δx m := by rfl

theorem weno5ConvMinusFlux_def (ε : ℝ) (Fminus : ℝ → ℝ) (x₀ Δx : ℝ) :
    weno5ConvMinusFlux ε Fminus x₀ Δx =
      weno5ConvPlusFlux ε (fun t ↦ Fminus (2 * x₀ + Δx - t)) x₀ Δx := by rfl

@[simp, grind =] theorem weno5ConvLFFlux_apply (ε α : ℝ) (f u : ℝ → ℝ) (x₀ Δx : ℝ) :
    weno5ConvLFFlux ε α f u x₀ Δx =
      weno5ConvPlusFlux ε (fun x ↦ NumericalAnalysis.lfFluxPos α (f (u x)) (u x)) x₀ Δx +
        weno5ConvMinusFlux ε (fun x ↦ NumericalAnalysis.lfFluxNeg α (f (u x)) (u x)) x₀ Δx := by
  rfl

@[simp, grind =] theorem weno5ConvOp_apply (ε α : ℝ) (f u : ℝ → ℝ) (x₀ Δx : ℝ) :
    weno5ConvOp ε α f u x₀ Δx =
      (weno5ConvLFFlux ε α f u x₀ Δx - weno5ConvLFFlux ε α f u (x₀ - Δx) Δx) / Δx := by rfl

/-- Linear combination identity `weno5ConvLinearFlux = ∑ m, d_m * weno5ConvSubflux`. -/
theorem weno5ConvLinearFlux_eq_sum (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    weno5ConvLinearFlux F x₀ Δx =
      ∑ m : Fin 3, weno5ConvIdealWeights m * weno5ConvSubflux F x₀ Δx m := by
  rw [weno5ConvLinearFlux_def, Fin.sum_univ_three]
  simp only [weno5ConvSubflux, Fin.sum_univ_three, weno5ConvIdealWeights_zero,
    weno5ConvIdealWeights_one, weno5ConvIdealWeights_two, weno5ConvCoeffs_zero,
    weno5ConvCoeffs_one, weno5ConvCoeffs_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num; ring_nf

/-- Grid-node identification connecting `weno5ConvPlusHalf` to `weno5ConvPlusFlux`. -/
theorem weno5ConvPlusHalf_gridNode (ε : ℝ) (F : ℝ → ℝ) (x₀ Δx : ℝ) (i : ℤ) :
    weno5ConvPlusHalf ε (fun k ↦ F (gridNode x₀ Δx k)) i =
      weno5ConvPlusFlux ε F (gridNode x₀ Δx i) Δx := by
  have hsub : ∀ m : Fin 3,
      weno5ConvSubfluxGrid (fun k ↦ F (gridNode x₀ Δx k)) i m =
        weno5ConvSubflux F (gridNode x₀ Δx i) Δx m := fun m ↦ by
    rw [weno5ConvSubfluxGrid_apply]
    dsimp [weno5ConvSubflux]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; simp only [gridNode_def]; push_cast; ring
  have hbeta : weno5ConvBetaGrid (fun k ↦ F (gridNode x₀ Δx k)) i =
      weno5ConvBeta F (gridNode x₀ Δx i) Δx := by
    ext m
    fin_cases m <;> dsimp [weno5ConvBetaGrid, weno5ConvBeta] <;>
      simp only [gridNode_def] <;> push_cast <;> ring_nf
  rw [weno5ConvPlusHalf_apply, weno5ConvPlusFlux_def, hbeta]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hsub m]

/-- Grid-node identification connecting `weno5ConvMinusHalf` to `weno5ConvMinusFlux`. -/
theorem weno5ConvMinusHalf_gridNode (ε : ℝ) (F : ℝ → ℝ) (x₀ Δx : ℝ) (i : ℤ) :
    weno5ConvMinusHalf ε (fun k ↦ F (gridNode x₀ Δx k)) i =
      weno5ConvMinusFlux ε F (gridNode x₀ Δx i) Δx := by
  rw [weno5ConvMinusHalf_apply, weno5ConvMinusFlux_def]
  have harg : (fun k : ℤ ↦ F (gridNode x₀ Δx (2 * i + 1 - k))) =
      fun k : ℤ ↦ F (2 * gridNode x₀ Δx i + Δx - gridNode x₀ Δx k) := by
    ext k; congr 1; simp only [gridNode_def]; push_cast; ring
  rw [harg]
  exact weno5ConvPlusHalf_gridNode ε (fun t ↦ F (2 * gridNode x₀ Δx i + Δx - t)) x₀ Δx i

/-- Grid-node identification connecting `weno5ConvLFHalf` to `weno5ConvLFFlux`. -/
theorem weno5ConvLFHalf_gridNode (ε α : ℝ) (f u : ℝ → ℝ) (x₀ Δx : ℝ) (i : ℤ) :
    weno5ConvLFHalf ε α f (fun k ↦ u (gridNode x₀ Δx k)) i =
      weno5ConvLFFlux ε α f u (gridNode x₀ Δx i) Δx := by
  rw [weno5ConvLFHalf_apply, weno5ConvLFFlux_apply,
    weno5ConvPlusHalf_gridNode ε (fun x ↦ NumericalAnalysis.lfFluxPos α (f (u x)) (u x)),
    weno5ConvMinusHalf_gridNode ε (fun x ↦ NumericalAnalysis.lfFluxNeg α (f (u x)) (u x))]

private theorem weno5ConvMinusFlux_eq_neg_step (ε : ℝ) (g : ℝ → ℝ) (x₀ Δx : ℝ) :
    weno5ConvMinusFlux ε g x₀ Δx = weno5ConvPlusFlux ε g (x₀ + Δx) (-Δx) := by
  have hsub : ∀ m : Fin 3,
      weno5ConvSubflux (fun t ↦ g (2 * x₀ + Δx - t)) x₀ Δx m =
        weno5ConvSubflux g (x₀ + Δx) (-Δx) m := fun m ↦ by
    dsimp [weno5ConvSubflux]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2; ring
  have hbeta : weno5ConvBeta (fun t ↦ g (2 * x₀ + Δx - t)) x₀ Δx =
      weno5ConvBeta g (x₀ + Δx) (-Δx) := by
    ext m; fin_cases m <;> dsimp [weno5ConvBeta] <;> ring_nf
  rw [weno5ConvMinusFlux_def, weno5ConvPlusFlux_def, weno5ConvPlusFlux_def, hbeta]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hsub m]

private theorem weno5ConvMinusFlux_diff_div_eq_neg_step (ε : ℝ) (g : ℝ → ℝ) (x₀ Δx : ℝ) :
    (weno5ConvMinusFlux ε g x₀ Δx - weno5ConvMinusFlux ε g (x₀ - Δx) Δx) / Δx =
      (weno5ConvPlusFlux ε g x₀ (-Δx) - weno5ConvPlusFlux ε g (x₀ - (-Δx)) (-Δx)) / (-Δx) := by
  rw [weno5ConvMinusFlux_eq_neg_step, weno5ConvMinusFlux_eq_neg_step, sub_add_cancel,
    sub_neg_eq_add]
  ring

private lemma weno5ConvBeta_nonneg (F : ℝ → ℝ) (x₀ Δx : ℝ) (m : Fin 3) :
    0 ≤ weno5ConvBeta F x₀ Δx m := by
  fin_cases m <;> dsimp [weno5ConvBeta] <;> positivity

private lemma convComb_shift_isBigO {N : ℕ} {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ N F (Set.Ioo α β))
    (c : ℝ) (s : Fin 5 → ℝ) (a : Fin 5 → ℝ)
    (hmom : ∀ k < N, ∑ j : Fin 5, a j * (c + s j) ^ k = 0) :
    (fun Δx : ℝ ↦ ∑ j : Fin 5, a j * F (x₀ + (c + s j) * Δx)) =O[𝓝 0] fun Δx ↦ Δx ^ N := by
  have hbase := linearComb_taylor_coeffs_isBigO (N := N) (fun j : Fin 5 ↦ c + s j) a hx₀ hF
    (fun _ ↦ 0) (fun k hk ↦ by rw [hmom k hk, mul_zero])
  simpa using hbase

/-- Unconditional fifth-order WENO-Z global oscillation bound
$\tau_5^{\mathrm{conv}} = |\beta_0 - \beta_2| = \mathcal{O}(\Delta x^5)$ at any shifted
point `x₀ + c * Δx` for `F ∈ C^5(α, β)` (including critical points). -/
theorem wenoZTau5_conv_shift_isBigO_pow_five {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ wenoZTau5 (weno5ConvBeta F (x₀ + c * Δx) Δx)) =O[𝓝 0] fun Δx ↦ Δx ^ 5 := by
  let s : Fin 5 → ℝ := ![-2, -1, 0, 1, 2]
  have hd2_diff : (fun Δx : ℝ ↦
      (F (x₀ + c * Δx - 2 * Δx) - 2 * F (x₀ + c * Δx - Δx) + F (x₀ + c * Δx)) -
      (F (x₀ + c * Δx) - 2 * F (x₀ + c * Δx + Δx) + F (x₀ + c * Δx + 2 * Δx))) =O[𝓝 0]
      fun Δx ↦ Δx ^ 3 := by
    have h := convComb_shift_isBigO (N := 3) hx₀ (hF.of_le (by norm_num)) c s ![1, -2, 0, 2, -1]
      (fun k hk ↦ by rw [Fin.sum_univ_five]; interval_cases k <;> simp [s] <;> ring)
    refine h.congr_left fun Δx ↦ ?_
    rw [Fin.sum_univ_five]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
  have hd2_sum : (fun Δx : ℝ ↦
      (F (x₀ + c * Δx - 2 * Δx) - 2 * F (x₀ + c * Δx - Δx) + F (x₀ + c * Δx)) +
      (F (x₀ + c * Δx) - 2 * F (x₀ + c * Δx + Δx) + F (x₀ + c * Δx + 2 * Δx))) =O[𝓝 0]
      fun Δx ↦ Δx ^ 2 := by
    have h := convComb_shift_isBigO (N := 2) hx₀ (hF.of_le (by norm_num)) c s ![1, -2, 2, -2, 1]
      (fun k hk ↦ by rw [Fin.sum_univ_five]; interval_cases k <;> simp [s] <;> ring)
    refine h.congr_left fun Δx ↦ ?_
    rw [Fin.sum_univ_five]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
  have hd1_diff : (fun Δx : ℝ ↦
      (F (x₀ + c * Δx - 2 * Δx) - 4 * F (x₀ + c * Δx - Δx) + 3 * F (x₀ + c * Δx)) +
      (3 * F (x₀ + c * Δx) - 4 * F (x₀ + c * Δx + Δx) + F (x₀ + c * Δx + 2 * Δx))) =O[𝓝 0]
      fun Δx ↦ Δx ^ 4 := by
    have h := convComb_shift_isBigO (N := 4) hx₀ (hF.of_le (by norm_num)) c s ![1, -4, 6, -4, 1]
      (fun k hk ↦ by rw [Fin.sum_univ_five]; interval_cases k <;> simp [s] <;> ring)
    refine h.congr_left fun Δx ↦ ?_
    rw [Fin.sum_univ_five]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
  have hd1_sum : (fun Δx : ℝ ↦
      (F (x₀ + c * Δx - 2 * Δx) - 4 * F (x₀ + c * Δx - Δx) + 3 * F (x₀ + c * Δx)) -
      (3 * F (x₀ + c * Δx) - 4 * F (x₀ + c * Δx + Δx) + F (x₀ + c * Δx + 2 * Δx))) =O[𝓝 0]
      fun Δx ↦ Δx ^ 1 := by
    have h := convComb_shift_isBigO (N := 1) hx₀ (hF.of_le (by norm_num)) c s ![1, -4, 0, 4, -1]
      (fun k hk ↦ by rw [Fin.sum_univ_five]; interval_cases k; simp [s])
    refine h.congr_left fun Δx ↦ ?_
    rw [Fin.sum_univ_five]
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf
  have h2 : (fun Δx : ℝ ↦
      ((F (x₀ + c * Δx - 2 * Δx) - 2 * F (x₀ + c * Δx - Δx) + F (x₀ + c * Δx)) ^ 2 -
       (F (x₀ + c * Δx) - 2 * F (x₀ + c * Δx + Δx) + F (x₀ + c * Δx + 2 * Δx)) ^ 2)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 5 :=
    ((hd2_diff.mul hd2_sum).congr_right fun Δx ↦ by rw [← pow_add]).congr_left fun _ ↦ by ring
  have h1 : (fun Δx : ℝ ↦
      ((F (x₀ + c * Δx - 2 * Δx) - 4 * F (x₀ + c * Δx - Δx) + 3 * F (x₀ + c * Δx)) ^ 2 -
       (3 * F (x₀ + c * Δx) - 4 * F (x₀ + c * Δx + Δx) + F (x₀ + c * Δx + 2 * Δx)) ^ 2)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 5 :=
    ((hd1_diff.mul hd1_sum).congr_right fun Δx ↦ by rw [← pow_add]).congr_left fun _ ↦ by ring
  have hsub : (fun Δx : ℝ ↦
      weno5ConvBeta F (x₀ + c * Δx) Δx 0 - weno5ConvBeta F (x₀ + c * Δx) Δx 2) =O[𝓝 0]
      fun Δx ↦ Δx ^ 5 :=
    ((h2.const_mul_left (13 / 12 : ℝ)).add (h1.const_mul_left (1 / 4 : ℝ))).congr_left
      fun Δx ↦ by dsimp [weno5ConvBeta]; ring
  exact hsub.abs_left.congr_left fun Δx ↦ by rw [wenoZTau5_apply]

/-- Unconditional $\mathcal{O}(\Delta x^3)$ convergence of the fifth-order WENO-Z convection
weights with $\varepsilon = \Delta x^2$ at any shifted interface `x₀ + c * Δx` for
`F ∈ C^5(α, β)`. -/
theorem weno5ConvWeight_shift_sub_linear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (c : ℝ) (m : Fin 3) :
    (fun Δx : ℝ ↦
        wenoZSchemeWeight weno5ConvIdealWeights (Δx ^ 2)
          (weno5ConvBeta F (x₀ + c * Δx) Δx) m - weno5ConvIdealWeights m) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 3 := by
  have htau : (fun Δx : ℝ ↦
      wenoZTau5 (weno5ConvBeta F (x₀ + c * Δx) Δx) / Δx ^ 2) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 := by
    obtain ⟨C, hC⟩ := ((wenoZTau5_conv_shift_isBigO_pow_five hx₀ hF c).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).bound
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with Δx hΔx hne
    have hsq : 0 < Δx ^ 2 := sq_pos_of_ne_zero hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hΔx ⊢
    rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq, mul_assoc]
    simpa only [show |Δx ^ 3| * Δx ^ 2 = |Δx ^ 5| by
      rw [← abs_of_pos hsq, ← abs_mul, ← pow_add]] using hΔx
  obtain ⟨C, hC⟩ := htau.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with Δx hΔx hne
  have hdm_le : weno5ConvIdealWeights m ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ weno5ConvIdealWeights_nonneg k)
      (Finset.mem_univ m)).trans_eq sum_weno5ConvIdealWeights_eq_one
  have hq : 0 ≤ wenoZTau5 (weno5ConvBeta F (x₀ + c * Δx) Δx) / Δx ^ 2 :=
    div_nonneg (wenoZTau5_nonneg _) (sq_nonneg Δx)
  have h1 : |wenoZSchemeWeight weno5ConvIdealWeights (Δx ^ 2)
        (weno5ConvBeta F (x₀ + c * Δx) Δx) m - weno5ConvIdealWeights m| ≤
      |wenoZTau5 (weno5ConvBeta F (x₀ + c * Δx) Δx) / Δx ^ 2| := by
    rw [abs_of_nonneg hq]
    exact (abs_wenoZSchemeWeight_sub_ideal_le weno5ConvIdealWeights_nonneg
      sum_weno5ConvIdealWeights_eq_one (sq_pos_of_ne_zero hne)
      (weno5ConvBeta_nonneg F (x₀ + c * Δx) Δx) m).trans
      ((mul_le_mul_of_nonneg_right hdm_le hq).trans_eq (one_mul _))
  simpa only [Real.norm_eq_abs] using h1.trans (by simpa only [Real.norm_eq_abs] using hΔx)

private lemma weno5ConvSubflux_shift_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 3 F (Set.Ioo α β)) (c : ℝ) (m : Fin 3) :
    (fun Δx : ℝ ↦ weno5ConvSubflux F (x₀ + c * Δx) Δx m -
      (F x₀ + (c + 1 / 2) * deriv F x₀ * Δx +
        (((c + 1 / 2) ^ 2 / 2 - 1 / 24) * iteratedDeriv 2 F x₀) * Δx ^ 2)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 3 := by
  let t : ℝ → ℕ → ℝ := fun c k ↦ match k with
    | 0 => 1 | 1 => c + 1 / 2 | 2 => (c + 1 / 2) ^ 2 / 2 - 1 / 24 | _ => 0
  have hmom : ∀ k < 3, (k.factorial : ℝ)⁻¹ *
      ∑ j : Fin 3, weno5ConvCoeffs m j * (c + ((m : ℝ) + (j : ℝ) - 2)) ^ k = t c k := by
    intro k hk
    rw [Fin.sum_univ_three]
    fin_cases m <;> interval_cases k <;>
      simp [weno5ConvCoeffs_zero, weno5ConvCoeffs_one, weno5ConvCoeffs_two, t, Nat.factorial] <;>
      ring
  have hbase := linearComb_taylor_coeffs_isBigO (N := 3)
    (fun j : Fin 3 ↦ c + ((m : ℝ) + (j : ℝ) - 2)) (weno5ConvCoeffs m) hx₀ hF (t c) hmom
  refine hbase.congr_left fun Δx ↦ ?_
  have hsum : weno5ConvSubflux F (x₀ + c * Δx) Δx m =
      ∑ j : Fin 3, weno5ConvCoeffs m j * F (x₀ + (c + ((m : ℝ) + (j : ℝ) - 2)) * Δx) := by
    dsimp [weno5ConvSubflux]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ring
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, t, iteratedDeriv_zero,
    iteratedDeriv_one]
  ring

private lemma weno5ConvPlusFlux_shift_sub_linear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ weno5ConvPlusFlux (Δx ^ 2) F (x₀ + c * Δx) Δx -
      weno5ConvLinearFlux F (x₀ + c * Δx) Δx) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 := by
  let P : ℝ → ℝ := fun Δx ↦ F x₀ + (c + 1 / 2) * deriv F x₀ * Δx +
    (((c + 1 / 2) ^ 2 / 2 - 1 / 24) * iteratedDeriv 2 F x₀) * Δx ^ 2
  have hsum : (fun Δx : ℝ ↦ ∑ m : Fin 3,
      (wenoZSchemeWeight weno5ConvIdealWeights (Δx ^ 2)
          (weno5ConvBeta F (x₀ + c * Δx) Δx) m - weno5ConvIdealWeights m) *
        (weno5ConvSubflux F (x₀ + c * Δx) Δx m - P Δx)) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 6 :=
    isBigO_fun_sum fun m _ ↦
      ((weno5ConvWeight_shift_sub_linear_isBigO hx₀ hF c m).mul
        ((weno5ConvSubflux_shift_isBigO hx₀ (hF.of_le (by norm_num)) c m).mono
          nhdsWithin_le_nhds)).congr_right fun Δx ↦ by rw [← pow_add]
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with Δx hne
  have hωsum : ∑ m : Fin 3,
      (wenoZSchemeWeight weno5ConvIdealWeights (Δx ^ 2)
        (weno5ConvBeta F (x₀ + c * Δx) Δx) m - weno5ConvIdealWeights m) = 0 := by
    rw [Finset.sum_sub_distrib,
      sum_wenoZSchemeWeight_eq_one weno5ConvIdealWeights_nonneg
        (by rw [sum_weno5ConvIdealWeights_eq_one]; norm_num) (sq_pos_of_ne_zero hne)
        (weno5ConvBeta_nonneg F (x₀ + c * Δx) Δx),
      sum_weno5ConvIdealWeights_eq_one, sub_self]
  rw [weno5ConvPlusFlux_def, weno5ConvLinearFlux_eq_sum]
  calc ∑ m : Fin 3,
        (wenoZSchemeWeight weno5ConvIdealWeights (Δx ^ 2)
            (weno5ConvBeta F (x₀ + c * Δx) Δx) m - weno5ConvIdealWeights m) *
          (weno5ConvSubflux F (x₀ + c * Δx) Δx m - P Δx)
      = ∑ m : Fin 3,
          (wenoZSchemeWeight weno5ConvIdealWeights (Δx ^ 2)
              (weno5ConvBeta F (x₀ + c * Δx) Δx) m *
              weno5ConvSubflux F (x₀ + c * Δx) Δx m -
            weno5ConvIdealWeights m * weno5ConvSubflux F (x₀ + c * Δx) Δx m) -
          (∑ m : Fin 3,
            (wenoZSchemeWeight weno5ConvIdealWeights (Δx ^ 2)
              (weno5ConvBeta F (x₀ + c * Δx) Δx) m - weno5ConvIdealWeights m)) * P Δx := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [hωsum, zero_mul, sub_zero, Finset.sum_sub_distrib]

/-- Fifth-order spatial convergence of the positive WENO-Z convection difference
`weno5ConvPlusFlux` for `F ∈ C^6(α, β)`. -/
theorem weno5ConvPlusFlux_diff_div_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 6 F (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ (weno5ConvPlusFlux (Δx ^ 2) F x₀ Δx -
        weno5ConvPlusFlux (Δx ^ 2) F (x₀ - Δx) Δx) / Δx - deriv F x₀) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := by
  let s : Fin 6 → ℝ := ![-3, -2, -1, 0, 1, 2]
  let a : Fin 6 → ℝ := ![-1 / 30, 1 / 4, -1, 1 / 3, 1 / 2, -1 / 20]
  have hlin : (fun Δx : ℝ ↦ (weno5ConvLinearFlux F x₀ Δx -
      weno5ConvLinearFlux F (x₀ - Δx) Δx) - deriv F x₀ * Δx) =O[𝓝 0] fun Δx ↦ Δx ^ 6 := by
    have hbase := linearComb_taylor_coeffs_isBigO (N := 6) s a hx₀ hF
      (fun k ↦ if k = 1 then 1 else 0) (fun k hk ↦ by
        rw [Fin.sum_univ_six]
        interval_cases k <;> simp [s, a, Nat.factorial] <;> norm_num)
    refine hbase.congr_left fun Δx ↦ ?_
    rw [Fin.sum_univ_six, weno5ConvLinearFlux_def, weno5ConvLinearFlux_def]
    simp only [s, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, iteratedDeriv_one]
    norm_num; ring_nf
  have hp0 := weno5ConvPlusFlux_shift_sub_linear_isBigO hx₀ (hF.of_le (by norm_num)) 0
  have hp1 := weno5ConvPlusFlux_shift_sub_linear_isBigO hx₀ (hF.of_le (by norm_num)) (-1)
  have hnum : (fun Δx : ℝ ↦ (weno5ConvPlusFlux (Δx ^ 2) F x₀ Δx -
      weno5ConvPlusFlux (Δx ^ 2) F (x₀ - Δx) Δx) - deriv F x₀ * Δx) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 6 :=
    ((hp0.sub hp1).add (hlin.mono nhdsWithin_le_nhds)).congr_left fun Δx ↦ by
      simp only [zero_mul, add_zero, neg_one_mul, ← sub_eq_add_neg]; ring
  obtain ⟨C, hC⟩ := hnum.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, self_mem_nhdsWithin] with Δx hΔx hne
  have hne' : Δx ≠ 0 := hne
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hΔx ⊢
  rw [show (weno5ConvPlusFlux (Δx ^ 2) F x₀ Δx -
        weno5ConvPlusFlux (Δx ^ 2) F (x₀ - Δx) Δx) / Δx - deriv F x₀ =
      ((weno5ConvPlusFlux (Δx ^ 2) F x₀ Δx -
        weno5ConvPlusFlux (Δx ^ 2) F (x₀ - Δx) Δx) - deriv F x₀ * Δx) / Δx by
    field_simp [hne'], abs_div, div_le_iff₀ (abs_pos.mpr hne), mul_assoc, ← abs_mul,
    ← pow_succ]
  exact hΔx

private lemma tendsto_neg_conv : Tendsto (fun Δx : ℝ ↦ -Δx) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ h ↦ neg_ne_zero.mpr h)

private lemma neg_pow_conv_isBigO (k : ℕ) :
    (fun Δx : ℝ ↦ (-Δx) ^ k) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ k :=
  Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by
    simp only [Real.norm_eq_abs, abs_pow, abs_neg, one_mul, le_rfl])

/-- **Fifth-order spatial convergence** of the full Lax–Friedrichs fifth-order FD WENO-Z
convection operator `weno5ConvOp` (`Remark 4.2` / `Algorithm 1 Step 2(b)`):
$(\hat{F}_{i+1/2} - \hat{F}_{i-1/2}) / \Delta x - (f(u))_x(x_0) = \mathcal{O}(\Delta x^5)$. -/
theorem weno5ConvOp_isBigO {α β x₀ : ℝ} (a : ℝ) {f u : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hfPlus : ContDiffOn ℝ 6 (fun x ↦ NumericalAnalysis.lfFluxPos a (f (u x)) (u x))
      (Set.Ioo α β))
    (hfMinus : ContDiffOn ℝ 6 (fun x ↦ NumericalAnalysis.lfFluxNeg a (f (u x)) (u x))
      (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ weno5ConvOp (Δx ^ 2) a f u x₀ Δx - deriv (fun x ↦ f (u x)) x₀) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := by
  let gP := fun x ↦ NumericalAnalysis.lfFluxPos a (f (u x)) (u x)
  let gM := fun x ↦ NumericalAnalysis.lfFluxNeg a (f (u x)) (u x)
  have hPlusO := weno5ConvPlusFlux_diff_div_isBigO hx₀ hfPlus
  have hMinusComp : (fun Δx : ℝ ↦
      (weno5ConvPlusFlux ((-Δx) ^ 2) gM x₀ (-Δx) -
        weno5ConvPlusFlux ((-Δx) ^ 2) gM (x₀ - (-Δx)) (-Δx)) / (-Δx) -
      deriv gM x₀) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 5 :=
    ((weno5ConvPlusFlux_diff_div_isBigO hx₀ hfMinus).comp_tendsto tendsto_neg_conv).trans
      (neg_pow_conv_isBigO 5)
  have hMinusO : (fun Δx : ℝ ↦
      (weno5ConvMinusFlux (Δx ^ 2) gM x₀ Δx -
        weno5ConvMinusFlux (Δx ^ 2) gM (x₀ - Δx) Δx) / Δx - deriv gM x₀) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 :=
    hMinusComp.congr_left fun Δx ↦ by
      rw [weno5ConvMinusFlux_diff_div_eq_neg_step, show (-Δx) ^ 2 = Δx ^ 2 by ring]
  have hd : deriv (fun x ↦ f (u x)) x₀ = deriv gP x₀ + deriv gM x₀ := by
    have hsum : (fun x ↦ f (u x)) = gP + gM :=
      funext fun x ↦ (NumericalAnalysis.lfFluxPos_add_lfFluxNeg a (f (u x)) (u x)).symm
    have hdp : DifferentiableAt ℝ gP x₀ :=
      ((hfPlus.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)).differentiableOn (by norm_num) x₀
        hx₀).differentiableAt (isOpen_Ioo.mem_nhds hx₀)
    have hdm : DifferentiableAt ℝ gM x₀ :=
      ((hfMinus.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 6)).differentiableOn (by norm_num) x₀
        hx₀).differentiableAt (isOpen_Ioo.mem_nhds hx₀)
    rw [hsum, deriv_add hdp hdm]
  refine (hPlusO.add hMinusO).congr_left fun Δx ↦ ?_
  rw [hd, weno5ConvOp_apply, weno5ConvLFFlux_apply, weno5ConvLFFlux_apply]
  dsimp [gP, gM]
  ring

/-- Compositional fifth-order spatial convergence of `weno5ConvOp` when `f : ℝ → ℝ` is globally
`C^6` and `u` is `C^6` on `(α, β)`. -/
theorem weno5ConvOp_comp_isBigO {α β x₀ : ℝ} (a : ℝ) {f u : ℝ → ℝ} (hx₀ : x₀ ∈ Set.Ioo α β)
    (hf : ContDiff ℝ 6 f) (hu : ContDiffOn ℝ 6 u (Set.Ioo α β)) :
    (fun Δx : ℝ ↦ weno5ConvOp (Δx ^ 2) a f u x₀ Δx - deriv (fun x ↦ f (u x)) x₀) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 5 := by
  have hfu : ContDiffOn ℝ 6 (fun x ↦ f (u x)) (Set.Ioo α β) := hf.comp_contDiffOn hu
  have hp : ContDiffOn ℝ 6 (fun x ↦ NumericalAnalysis.lfFluxPos a (f (u x)) (u x))
      (Set.Ioo α β) := by
    simp_rw [NumericalAnalysis.lfFluxPos_def]
    exact contDiff_const.contDiffOn.mul (hfu.add (contDiff_const.contDiffOn.mul hu))
  have hm : ContDiffOn ℝ 6 (fun x ↦ NumericalAnalysis.lfFluxNeg a (f (u x)) (u x))
      (Set.Ioo α β) := by
    simp_rw [NumericalAnalysis.lfFluxNeg_def]
    exact contDiff_const.contDiffOn.mul (hfu.sub (contDiff_const.contDiffOn.mul hu))
  exact weno5ConvOp_isBigO a hx₀ hp hm

end Weno5Convection

end Papers.arxiv_2309_09926
