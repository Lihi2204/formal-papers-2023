module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Milani, Florent Renac, Jean Ruel,
   "Maximum principle preserving time implicit DGSEM for linear scalar hyperbolic conservation
   laws", arXiv:2310.19521, https://arxiv.org/abs/2310.19521. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19521.TwoDimGraphViscosity

/-!
# 2D Flux-Corrected Transport (FCT) Limiter

This module formalizes Section 4.3 (`sec:FCT_limiter`) of `arXiv:2310.19521`: the 2D FCT
antidiffusive fluxes, Zalesak/Guermond limiter coefficients, explicit interface DOF update,
cell-average maximum principle, volume-weighted conservation on arbitrary Cartesian meshes,
unweighted conservation on uniform meshes, and a non-uniform grid counterexample.

## Main declarations
- `fctFlux2DLeft`, `fctFlux2DRight`, `fctFlux2DBottom`, `fctFlux2DTop`,
  `cellAvg2D_ho_sub_lo_eq_sum_fctFlux`, `fctPMinus2D`, `fctPPlus2D`, `fctQMinus2D`,
  `fctQPlus2D`, `fctLMinus2D`, `fctLPlus2D`, `fctEdgeL2DLeft`, `fctEdgeL2DRight`,
  `fctEdgeL2DBottom`, `fctEdgeL2DTop`, `fctLimitedDOF2D`, `cellAvg2D_fctLimitedDOF2D`,
  `cellAvg2D_fctLimitedDOF2D_mem_Icc`, `fctEdgeL2D_symm_x`, `fctEdgeL2D_symm_y`,
  `sum_vol_cellAvg2D_fctLimitedDOF2D_eq`, `sum_cellAvg2D_fctLimitedDOF2D_eq_uniform`,
  `erratum_nonuniform_2D_conservation_counterexample`

## Source correspondence
- Section 4.3 (`sec:FCT_limiter`): `eq:FCT_limiter_params`, `eq:Guermond_limiting_average`,
  and the explicit interface DOF update in `arXiv:2310.19521`.

## Formalization Notes
In Section 4.3, the paper states literal skew-symmetry `A_{ij}^{(i-1)j} = -A_{(i-1)j}^{ij}` and
unweighted conservation `∑_{i,j} ⟨u_h^{(n+1)}⟩_{ij} = ∑_{i,j} ⟨u_h^{(n)}⟩_{ij}`, which hold on
uniform Cartesian grids (`sum_cellAvg2D_fctLimitedDOF2D_eq_uniform`) and hold in volume-weighted
form `∑_{i,j} Δx_i Δy_j ⟨u_h^{(n+1)}⟩_{ij} = ∑_{i,j} Δx_i Δy_j ⟨u_h^{(n)}⟩_{ij}` on arbitrary
non-uniform grids (`sum_vol_cellAvg2D_fctLimitedDOF2D_eq`), but fail unweighted on non-uniform
grids (`erratum_nonuniform_2D_conservation_counterexample`).
-/

namespace Papers.arxiv_2310_19521

open scoped Matrix Kronecker Polynomial
open NumericalAnalysis.SummationByParts NumericalAnalysis.DiscontinuousGalerkin

public section

private theorem gllDiffMatrix_one_apply (m k : Fin 2) :
    gllDiffMatrix 1 m k = if k = 0 then -(1 / 2 : ℝ) else 1 / 2 := by
  have hrow := sum_gllDiffMatrix_row 1 m
  have hlin := congrFun (gllDiffMatrix_mulVec_eval_poly (P := 1) (p := Polynomial.X) (by simp)) m
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gllRefNodes_zero 1,
    show (1 : Fin 2) = Fin.last 1 from rfl, gllRefNodes_last (P := 1) (by decide)] at hlin
  rw [Fin.sum_univ_two] at hrow
  simp only [Polynomial.eval_X, Polynomial.derivative_X, Polynomial.eval_one] at hlin
  change gllDiffMatrix 1 m 0 * (-1) + gllDiffMatrix 1 m 1 * 1 = 1 at hlin
  match k with
  | 0 => simp only [↓reduceIte]; linarith
  | 1 => simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; linarith

private theorem gllRefWeights_one (k : Fin 2) : gllRefWeights 1 k = 1 := by
  have h0 := gll_sbp_diag (p := 1) (by decide) 0
  have h1 := gll_sbp_diag (p := 1) (by decide) 1
  rw [gllDiffMatrix_one_apply] at h0 h1
  match k with
  | 0 =>
    simp only [show (0 : Fin 2) ≠ Fin.last 1 by decide, ↓reduceIte, sub_zero, zero_add] at h0
    linarith
  | 1 =>
    have h1' : -(gllRefWeights 1 1 * (1 / 2 : ℝ) - 1) = 1 / 2 := by
      simpa [show (1 : Fin 2) = Fin.last 1 from rfl] using h1
    linarith

/-! ### Section 4.3: 2D Flux-Corrected Transport (FCT) Limiter (`sec:FCT_limiter`) -/

/-- Left-face antidiffusive FCT flux `A_{ij}^{(i-1)j}` (Section 4.3). -/
noncomputable def fctFlux2DLeft {Nx Ny : ℕ} [NeZero Nx] (p : ℕ) (lamX : Fin Nx → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  lamX i * ∑ l : Fin (p + 1),
    (gllRefWeights p l / 2) * (UHO (i - 1) j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p))

/-- Right-face antidiffusive FCT flux `A_{ij}^{(i+1)j}` (Section 4.3). -/
noncomputable def fctFlux2DRight {Nx Ny : ℕ} (p : ℕ) (lamX : Fin Nx → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  lamX i * ∑ l : Fin (p + 1),
    (gllRefWeights p l / 2) * (-UHO i j (l, Fin.last p) + ULO i j (l, Fin.last p))

/-- Bottom-face antidiffusive FCT flux `A_{ij}^{i(j-1)}` (Section 4.3). -/
noncomputable def fctFlux2DBottom {Nx Ny : ℕ} [NeZero Ny] (p : ℕ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  lamY j * ∑ k : Fin (p + 1),
    (gllRefWeights p k / 2) * (UHO i (j - 1) (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k))

/-- Top-face antidiffusive FCT flux `A_{ij}^{i(j+1)}` (Section 4.3). -/
noncomputable def fctFlux2DTop {Nx Ny : ℕ} (p : ℕ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  lamY j * ∑ k : Fin (p + 1),
    (gllRefWeights p k / 2) * (-UHO i j (Fin.last p, k) + ULO i j (Fin.last p, k))

/-- Antidiffusive flux decomposition of `⟨u_{HO}⟩_{ij} - ⟨u_{LO}⟩_{ij}` (Section 4.3). -/
theorem cellAvg2D_ho_sub_lo_eq_sum_fctFlux {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {dLO : Fin Nx → Fin Ny → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ}
    (hHO : IsDGSEM2DSolution p lamX lamY (fun _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM2DSolution p lamX lamY dLO Un ULO) (i : Fin Nx) (j : Fin Ny) :
    cellAvg2D p (UHO i j) - cellAvg2D p (ULO i j) =
      fctFlux2DLeft p lamX UHO ULO i j + fctFlux2DRight p lamX UHO ULO i j +
        fctFlux2DBottom p lamY UHO ULO i j + fctFlux2DTop p lamY UHO ULO i j := by
  have h1 := cellAvg2D_eq_of_isDGSEM2DSolution hHO i j
  have h2 := cellAvg2D_eq_of_isDGSEM2DSolution hLO i j
  have hx : fctFlux2DLeft p lamX UHO ULO i j + fctFlux2DRight p lamX UHO ULO i j =
      (lamX i / 2) * ∑ l, gllRefWeights p l *
        (ULO i j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p)) -
      (lamX i / 2) * ∑ l, gllRefWeights p l *
        (UHO i j (l, Fin.last p) - UHO (i - 1) j (l, Fin.last p)) := by
    rw [fctFlux2DLeft, fctFlux2DRight, ← mul_add, ← Finset.sum_add_distrib, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hy : fctFlux2DBottom p lamY UHO ULO i j + fctFlux2DTop p lamY UHO ULO i j =
      (lamY j / 2) * ∑ k, gllRefWeights p k *
        (ULO i j (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k)) -
      (lamY j / 2) * ∑ k, gllRefWeights p k *
        (UHO i j (Fin.last p, k) - UHO i (j - 1) (Fin.last p, k)) := by
    rw [fctFlux2DBottom, fctFlux2DTop, ← mul_add, ← Finset.sum_add_distrib, ← mul_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Sum of negative antidiffusive fluxes `P_{ij}^-` (`eq:FCT_limiter_params`). -/
noncomputable def fctPMinus2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  min (fctFlux2DLeft p lamX UHO ULO i j) 0 + min (fctFlux2DRight p lamX UHO ULO i j) 0 +
    min (fctFlux2DBottom p lamY UHO ULO i j) 0 + min (fctFlux2DTop p lamY UHO ULO i j) 0

/-- Sum of positive antidiffusive fluxes `P_{ij}^+` (`eq:FCT_limiter_params`). -/
noncomputable def fctPPlus2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  max (fctFlux2DLeft p lamX UHO ULO i j) 0 + max (fctFlux2DRight p lamX UHO ULO i j) 0 +
    max (fctFlux2DBottom p lamY UHO ULO i j) 0 + max (fctFlux2DTop p lamY UHO ULO i j) 0

/-- Lower bound margin `Q_{ij}^- = m - ⟨u_{LO}⟩_{ij}` (`eq:FCT_limiter_params`). -/
noncomputable def fctQMinus2D {Nx Ny : ℕ} (p : ℕ)
    (ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) (m : ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  m - cellAvg2D p (ULO i j)

/-- Upper bound margin `Q_{ij}^+ = M - ⟨u_{LO}⟩_{ij}` (`eq:FCT_limiter_params`). -/
noncomputable def fctQPlus2D {Nx Ny : ℕ} (p : ℕ)
    (ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) (M : ℝ)
    (i : Fin Nx) (j : Fin Ny) : ℝ :=
  M - cellAvg2D p (ULO i j)

/-- Lower FCT cell limiter coefficient `l_{ij}^-` (`eq:FCT_limiter_params`), safely defined as `1`
when `P_{ij}^- = 0`. -/
noncomputable def fctLMinus2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (m : ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  let P := fctPMinus2D p lamX lamY UHO ULO i j
  if P = 0 then 1 else min 1 (fctQMinus2D p ULO m i j / P)

/-- Upper FCT cell limiter coefficient `l_{ij}^+` (`eq:FCT_limiter_params`), safely defined as `1`
when `P_{ij}^+ = 0`. -/
noncomputable def fctLPlus2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (M : ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  let P := fctPPlus2D p lamX lamY UHO ULO i j
  if P = 0 then 1 else min 1 (fctQPlus2D p ULO M i j / P)

/-- Left-face FCT edge weight `l_{ij}^{(i-1)j}` (`eq:Guermond_limiting_average`). -/
noncomputable def fctEdgeL2DLeft {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (m M : ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if fctFlux2DLeft p lamX UHO ULO i j < 0 then
    min (fctLMinus2D p lamX lamY UHO ULO m i j) (fctLPlus2D p lamX lamY UHO ULO M (i - 1) j)
  else
    min (fctLMinus2D p lamX lamY UHO ULO m (i - 1) j) (fctLPlus2D p lamX lamY UHO ULO M i j)

/-- Right-face FCT edge weight `l_{ij}^{(i+1)j}` (`eq:Guermond_limiting_average`). -/
noncomputable def fctEdgeL2DRight {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (m M : ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if fctFlux2DRight p lamX UHO ULO i j < 0 then
    min (fctLMinus2D p lamX lamY UHO ULO m i j) (fctLPlus2D p lamX lamY UHO ULO M (i + 1) j)
  else
    min (fctLMinus2D p lamX lamY UHO ULO m (i + 1) j) (fctLPlus2D p lamX lamY UHO ULO M i j)

/-- Bottom-face FCT edge weight `l_{ij}^{i(j-1)}` (`eq:Guermond_limiting_average`). -/
noncomputable def fctEdgeL2DBottom {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (m M : ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if fctFlux2DBottom p lamY UHO ULO i j < 0 then
    min (fctLMinus2D p lamX lamY UHO ULO m i j) (fctLPlus2D p lamX lamY UHO ULO M i (j - 1))
  else
    min (fctLMinus2D p lamX lamY UHO ULO m i (j - 1)) (fctLPlus2D p lamX lamY UHO ULO M i j)

/-- Top-face FCT edge weight `l_{ij}^{i(j+1)}` (`eq:Guermond_limiting_average`). -/
noncomputable def fctEdgeL2DTop {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (m M : ℝ) (i : Fin Nx) (j : Fin Ny) : ℝ :=
  if fctFlux2DTop p lamY UHO ULO i j < 0 then
    min (fctLMinus2D p lamX lamY UHO ULO m i j) (fctLPlus2D p lamX lamY UHO ULO M i (j + 1))
  else
    min (fctLMinus2D p lamX lamY UHO ULO m i (j + 1)) (fctLPlus2D p lamX lamY UHO ULO M i j)

/-- Explicit interface-limited 2D DOFs obtained from `UHO` and `ULO` (Section 4.3). -/
noncomputable def fctLimitedDOF2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    (lamX : Fin Nx → ℝ) (lamY : Fin Ny → ℝ)
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ)
    (m M : ℝ) (i : Fin Nx) (j : Fin Ny) (lk : Fin (p + 1) × Fin (p + 1)) : ℝ :=
  UHO i j lk +
    (if lk.2 = Fin.last p then
      (2 * lamX i / gllRefWeights p (Fin.last p)) *
        (1 - fctEdgeL2DRight p lamX lamY UHO ULO m M i j) *
        (UHO i j (lk.1, Fin.last p) - ULO i j (lk.1, Fin.last p))
    else 0) -
    (if lk.2 = 0 then
      (2 * lamX i / gllRefWeights p 0) *
        (1 - fctEdgeL2DLeft p lamX lamY UHO ULO m M i j) *
        (UHO (i - 1) j (lk.1, Fin.last p) - ULO (i - 1) j (lk.1, Fin.last p))
    else 0) +
    (if lk.1 = Fin.last p then
      (2 * lamY j / gllRefWeights p (Fin.last p)) *
        (1 - fctEdgeL2DTop p lamX lamY UHO ULO m M i j) *
        (UHO i j (Fin.last p, lk.2) - ULO i j (Fin.last p, lk.2))
    else 0) -
    (if lk.1 = 0 then
      (2 * lamY j / gllRefWeights p 0) *
        (1 - fctEdgeL2DBottom p lamX lamY UHO ULO m M i j) *
        (UHO i (j - 1) (Fin.last p, lk.2) - ULO i (j - 1) (Fin.last p, lk.2))
    else 0)

/-- Cell average of the interface-limited DOFs `fctLimitedDOF2D` recovers the FCT cell-average
update (`eq:Guermond_limiting_average`). -/
theorem cellAvg2D_fctLimitedDOF2D {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ} (hp : 1 ≤ p)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {dLO : Fin Nx → Fin Ny → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ}
    (hHO : IsDGSEM2DSolution p lamX lamY (fun _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM2DSolution p lamX lamY dLO Un ULO) (m M : ℝ) (i : Fin Nx) (j : Fin Ny) :
    cellAvg2D p (fctLimitedDOF2D p lamX lamY UHO ULO m M i j) =
      cellAvg2D p (ULO i j) +
        fctEdgeL2DLeft p lamX lamY UHO ULO m M i j * fctFlux2DLeft p lamX UHO ULO i j +
        fctEdgeL2DRight p lamX lamY UHO ULO m M i j * fctFlux2DRight p lamX UHO ULO i j +
        fctEdgeL2DBottom p lamX lamY UHO ULO m M i j * fctFlux2DBottom p lamY UHO ULO i j +
        fctEdgeL2DTop p lamX lamY UHO ULO m M i j * fctFlux2DTop p lamY UHO ULO i j := by
  have hw0 : gllRefWeights p 0 ≠ 0 := (gllRefWeights_pos hp 0).ne'
  have hwp : gllRefWeights p (Fin.last p) ≠ 0 := (gllRefWeights_pos hp (Fin.last p)).ne'
  have hho := cellAvg2D_ho_sub_lo_eq_sum_fctFlux hHO hLO i j
  have h1 : ∀ (k0 : Fin (p + 1)) (c1 c2 : ℝ) (g : Fin (p + 1) → ℝ), gllRefWeights p k0 ≠ 0 →
      ∑ lk : Fin (p + 1) × Fin (p + 1),
        (gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4) *
          (if lk.2 = k0 then (2 * c1 / gllRefWeights p k0) * c2 * g lk.1 else 0) =
      c2 * (c1 * ∑ l : Fin (p + 1), (gllRefWeights p l / 2) * g l) := fun k0 c1 c2 g hne ↦ by
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hne]; ring
  have h2 : ∀ (l0 : Fin (p + 1)) (c1 c2 : ℝ) (g : Fin (p + 1) → ℝ), gllRefWeights p l0 ≠ 0 →
      ∑ lk : Fin (p + 1) × Fin (p + 1),
        (gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4) *
          (if lk.1 = l0 then (2 * c1 / gllRefWeights p l0) * c2 * g lk.2 else 0) =
      c2 * (c1 * ∑ k : Fin (p + 1), (gllRefWeights p k / 2) * g k) := fun l0 c1 c2 g hne ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hne]; ring
  have hsplit : cellAvg2D p (fctLimitedDOF2D p lamX lamY UHO ULO m M i j) =
      cellAvg2D p (UHO i j) +
        (∑ lk : Fin (p + 1) × Fin (p + 1), (gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4) *
          (if lk.2 = Fin.last p then (2 * lamX i / gllRefWeights p (Fin.last p)) *
            (1 - fctEdgeL2DRight p lamX lamY UHO ULO m M i j) *
            (UHO i j (lk.1, Fin.last p) - ULO i j (lk.1, Fin.last p)) else 0)) -
        (∑ lk : Fin (p + 1) × Fin (p + 1), (gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4) *
          (if lk.2 = 0 then (2 * lamX i / gllRefWeights p 0) *
            (1 - fctEdgeL2DLeft p lamX lamY UHO ULO m M i j) *
            (UHO (i - 1) j (lk.1, Fin.last p) - ULO (i - 1) j (lk.1, Fin.last p)) else 0)) +
        (∑ lk : Fin (p + 1) × Fin (p + 1), (gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4) *
          (if lk.1 = Fin.last p then (2 * lamY j / gllRefWeights p (Fin.last p)) *
            (1 - fctEdgeL2DTop p lamX lamY UHO ULO m M i j) *
            (UHO i j (Fin.last p, lk.2) - ULO i j (Fin.last p, lk.2)) else 0)) -
        (∑ lk : Fin (p + 1) × Fin (p + 1), (gllRefWeights p lk.1 * gllRefWeights p lk.2 / 4) *
          (if lk.1 = 0 then (2 * lamY j / gllRefWeights p 0) *
            (1 - fctEdgeL2DBottom p lamX lamY UHO ULO m M i j) *
            (UHO i (j - 1) (Fin.last p, lk.2) - ULO i (j - 1) (Fin.last p, lk.2)) else 0)) := by
    rw [cellAvg2D_def, cellAvg2D_def]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun lk _ ↦ by rw [fctLimitedDOF2D]; ring
  have hFR : lamX i * ∑ l, (gllRefWeights p l / 2) *
      (UHO i j (l, Fin.last p) - ULO i j (l, Fin.last p)) =
      -fctFlux2DRight p lamX UHO ULO i j := by
    rw [fctFlux2DRight, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hFT : lamY j * ∑ k, (gllRefWeights p k / 2) *
      (UHO i j (Fin.last p, k) - ULO i j (Fin.last p, k)) =
      -fctFlux2DTop p lamY UHO ULO i j := by
    rw [fctFlux2DTop, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit,
    h1 (Fin.last p) (lamX i) (1 - fctEdgeL2DRight p lamX lamY UHO ULO m M i j)
      (fun l ↦ UHO i j (l, Fin.last p) - ULO i j (l, Fin.last p)) hwp,
    h1 0 (lamX i) (1 - fctEdgeL2DLeft p lamX lamY UHO ULO m M i j)
      (fun l ↦ UHO (i - 1) j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p)) hw0,
    h2 (Fin.last p) (lamY j) (1 - fctEdgeL2DTop p lamX lamY UHO ULO m M i j)
      (fun k ↦ UHO i j (Fin.last p, k) - ULO i j (Fin.last p, k)) hwp,
    h2 0 (lamY j) (1 - fctEdgeL2DBottom p lamX lamY UHO ULO m M i j)
      (fun k ↦ UHO i (j - 1) (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k)) hw0,
    hFR, hFT]
  change _ = _ at hho
  rw [show lamX i * ∑ l, gllRefWeights p l / 2 *
      (UHO (i - 1) j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p)) =
      fctFlux2DLeft p lamX UHO ULO i j from rfl,
    show lamY j * ∑ k, gllRefWeights p k / 2 *
      (UHO i (j - 1) (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k)) =
      fctFlux2DBottom p lamY UHO ULO i j from rfl]
  linarith

/-- Cell-average maximum principle for the 2D FCT limiter (Section 4.3, `eq:FCT_limiter_params`,
`eq:Guermond_limiting_average`). -/
theorem cellAvg2D_fctLimitedDOF2D_mem_Icc {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    (hp : 1 ≤ p) {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {dLO : Fin Nx → Fin Ny → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ} {m M : ℝ}
    (hHO : IsDGSEM2DSolution p lamX lamY (fun _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM2DSolution p lamX lamY dLO Un ULO)
    (hULO : ∀ i j, cellAvg2D p (ULO i j) ∈ Set.Icc m M) (i : Fin Nx) (j : Fin Ny) :
    cellAvg2D p (fctLimitedDOF2D p lamX lamY UHO ULO m M i j) ∈ Set.Icc m M := by
  have hPneg : ∀ a b, fctPMinus2D p lamX lamY UHO ULO a b ≤ 0 := fun a b ↦ by
    unfold fctPMinus2D
    linarith [min_le_right (fctFlux2DLeft p lamX UHO ULO a b) 0,
      min_le_right (fctFlux2DRight p lamX UHO ULO a b) 0,
      min_le_right (fctFlux2DBottom p lamY UHO ULO a b) 0,
      min_le_right (fctFlux2DTop p lamY UHO ULO a b) 0]
  have hPpos : ∀ a b, 0 ≤ fctPPlus2D p lamX lamY UHO ULO a b := fun a b ↦ by
    unfold fctPPlus2D
    linarith [le_max_right (fctFlux2DLeft p lamX UHO ULO a b) 0,
      le_max_right (fctFlux2DRight p lamX UHO ULO a b) 0,
      le_max_right (fctFlux2DBottom p lamY UHO ULO a b) 0,
      le_max_right (fctFlux2DTop p lamY UHO ULO a b) 0]
  have hlm_nn : ∀ a b, 0 ≤ fctLMinus2D p lamX lamY UHO ULO m a b := fun a b ↦ by
    unfold fctLMinus2D; dsimp only; split_ifs with h0
    · norm_num
    · exact le_min (by norm_num) (div_nonneg_of_nonpos
        (by rw [fctQMinus2D]; linarith [(hULO a b).1]) (hPneg a b))
  have hlp_nn : ∀ a b, 0 ≤ fctLPlus2D p lamX lamY UHO ULO M a b := fun a b ↦ by
    unfold fctLPlus2D; dsimp only; split_ifs with h0
    · norm_num
    · exact le_min (by norm_num) (div_nonneg
        (by rw [fctQPlus2D]; linarith [(hULO a b).2]) (hPpos a b))
  have hbound : ∀ (A lm lp lmn lpn : ℝ), 0 ≤ lm → 0 ≤ lp → 0 ≤ lmn → 0 ≤ lpn →
      lm * min A 0 ≤ (if A < 0 then min lm lpn else min lmn lp) * A ∧
      (if A < 0 then min lm lpn else min lmn lp) * A ≤ lp * max A 0 :=
    fun A lm lp lmn lpn h1 h2 h3 h4 ↦ by
      split_ifs with hA
      · rw [min_eq_left hA.le, max_eq_right hA.le, mul_zero]
        exact ⟨mul_le_mul_of_nonpos_right (min_le_left _ _) hA.le,
          mul_nonpos_of_nonneg_of_nonpos (le_min h1 h4) hA.le⟩
      · have hge := not_lt.mp hA
        rw [min_eq_right hge, max_eq_left hge, mul_zero]
        exact ⟨mul_nonneg (le_min h3 h2) hge, mul_le_mul_of_nonneg_right (min_le_right _ _) hge⟩
  have hL := hbound (fctFlux2DLeft p lamX UHO ULO i j)
    (fctLMinus2D p lamX lamY UHO ULO m i j) (fctLPlus2D p lamX lamY UHO ULO M i j)
    (fctLMinus2D p lamX lamY UHO ULO m (i - 1) j) (fctLPlus2D p lamX lamY UHO ULO M (i - 1) j)
    (hlm_nn i j) (hlp_nn i j) (hlm_nn (i - 1) j) (hlp_nn (i - 1) j)
  have hR := hbound (fctFlux2DRight p lamX UHO ULO i j)
    (fctLMinus2D p lamX lamY UHO ULO m i j) (fctLPlus2D p lamX lamY UHO ULO M i j)
    (fctLMinus2D p lamX lamY UHO ULO m (i + 1) j) (fctLPlus2D p lamX lamY UHO ULO M (i + 1) j)
    (hlm_nn i j) (hlp_nn i j) (hlm_nn (i + 1) j) (hlp_nn (i + 1) j)
  have hB := hbound (fctFlux2DBottom p lamY UHO ULO i j)
    (fctLMinus2D p lamX lamY UHO ULO m i j) (fctLPlus2D p lamX lamY UHO ULO M i j)
    (fctLMinus2D p lamX lamY UHO ULO m i (j - 1)) (fctLPlus2D p lamX lamY UHO ULO M i (j - 1))
    (hlm_nn i j) (hlp_nn i j) (hlm_nn i (j - 1)) (hlp_nn i (j - 1))
  have hT := hbound (fctFlux2DTop p lamY UHO ULO i j)
    (fctLMinus2D p lamX lamY UHO ULO m i j) (fctLPlus2D p lamX lamY UHO ULO M i j)
    (fctLMinus2D p lamX lamY UHO ULO m i (j + 1)) (fctLPlus2D p lamX lamY UHO ULO M i (j + 1))
    (hlm_nn i j) (hlp_nn i j) (hlm_nn i (j + 1)) (hlp_nn i (j + 1))
  have hQm : fctQMinus2D p ULO m i j ≤
      fctLMinus2D p lamX lamY UHO ULO m i j * fctPMinus2D p lamX lamY UHO ULO i j := by
    unfold fctLMinus2D; dsimp only; split_ifs with h0
    · rw [h0, mul_zero, fctQMinus2D]; linarith [(hULO i j).1]
    · have h1 := mul_le_mul_of_nonpos_right
        (min_le_right 1 (fctQMinus2D p ULO m i j / fctPMinus2D p lamX lamY UHO ULO i j))
        (hPneg i j)
      rwa [div_mul_cancel₀ _ h0] at h1
  have hQp : fctLPlus2D p lamX lamY UHO ULO M i j * fctPPlus2D p lamX lamY UHO ULO i j ≤
      fctQPlus2D p ULO M i j := by
    unfold fctLPlus2D; dsimp only; split_ifs with h0
    · rw [h0, mul_zero, fctQPlus2D]; linarith [(hULO i j).2]
    · have h1 := mul_le_mul_of_nonneg_right
        (min_le_right 1 (fctQPlus2D p ULO M i j / fctPPlus2D p lamX lamY UHO ULO i j))
        (hPpos i j)
      rwa [div_mul_cancel₀ _ h0] at h1
  rw [cellAvg2D_fctLimitedDOF2D hp hHO hLO, fctEdgeL2DLeft, fctEdgeL2DRight, fctEdgeL2DBottom,
    fctEdgeL2DTop]
  rw [fctPMinus2D, fctQMinus2D] at hQm; rw [fctPPlus2D, fctQPlus2D] at hQp
  exact ⟨by linarith [hL.1, hR.1, hB.1, hT.1, hQm], by linarith [hL.2, hR.2, hB.2, hT.2, hQp]⟩

/-- Symmetry of the `x`-interface FCT edge weights whenever the interface flux is nonzero
(`eq:Guermond_limiting_average`). -/
theorem fctEdgeL2D_symm_x {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ}
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) (m M : ℝ)
    (hlamX : ∀ i, 0 < lamX i) (i : Fin Nx) (j : Fin Ny)
    (hne : ∑ l : Fin (p + 1), (gllRefWeights p l / 2) *
      (UHO (i - 1) j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p)) ≠ 0) :
    fctEdgeL2DLeft p lamX lamY UHO ULO m M i j =
      fctEdgeL2DRight p lamX lamY UHO ULO m M (i - 1) j := by
  set F := ∑ l : Fin (p + 1),
    (gllRefWeights p l / 2) * (UHO (i - 1) j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p))
  have hFL : fctFlux2DLeft p lamX UHO ULO i j = lamX i * F := rfl
  have hFR : fctFlux2DRight p lamX UHO ULO (i - 1) j = -(lamX (i - 1) * F) := by
    rw [fctFlux2DRight, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  unfold fctEdgeL2DLeft fctEdgeL2DRight; rw [hFL, hFR, sub_add_cancel]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [mul_neg_of_pos_of_neg (hlamX i) hlt,
      not_lt.mpr (by linarith [mul_neg_of_pos_of_neg (hlamX (i - 1)) hlt] :
        0 ≤ -(lamX (i - 1) * F)), ↓reduceIte]
  · simp only [not_lt.mpr (mul_pos (hlamX i) hgt).le,
      neg_lt_zero.mpr (mul_pos (hlamX (i - 1)) hgt), ↓reduceIte]

/-- Symmetry of the `y`-interface FCT edge weights whenever the interface flux is nonzero
(`eq:Guermond_limiting_average`). -/
theorem fctEdgeL2D_symm_y {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (p : ℕ)
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ}
    (UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ) (m M : ℝ)
    (hlamY : ∀ j, 0 < lamY j) (i : Fin Nx) (j : Fin Ny)
    (hne : ∑ k : Fin (p + 1), (gllRefWeights p k / 2) *
      (UHO i (j - 1) (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k)) ≠ 0) :
    fctEdgeL2DBottom p lamX lamY UHO ULO m M i j =
      fctEdgeL2DTop p lamX lamY UHO ULO m M i (j - 1) := by
  set F := ∑ k : Fin (p + 1),
    (gllRefWeights p k / 2) * (UHO i (j - 1) (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k))
  have hFB : fctFlux2DBottom p lamY UHO ULO i j = lamY j * F := rfl
  have hFT : fctFlux2DTop p lamY UHO ULO i (j - 1) = -(lamY (j - 1) * F) := by
    rw [fctFlux2DTop, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  unfold fctEdgeL2DBottom fctEdgeL2DTop; rw [hFB, hFT, sub_add_cancel]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [mul_neg_of_pos_of_neg (hlamY j) hlt,
      not_lt.mpr (by linarith [mul_neg_of_pos_of_neg (hlamY (j - 1)) hlt] :
        0 ≤ -(lamY (j - 1) * F)), ↓reduceIte]
  · simp only [not_lt.mpr (mul_pos (hlamY j) hgt).le,
      neg_lt_zero.mpr (mul_pos (hlamY (j - 1)) hgt), ↓reduceIte]

/-- Volume-weighted conservation on arbitrary non-uniform Cartesian meshes:
`∑_{i,j} Δx_i Δy_j ⟨u_h^{(n+1)}⟩_{ij} = ∑_{i,j} Δx_i Δy_j ⟨u_{LO}^{(n+1)}⟩_{ij}` and
`∑_{i,j} Δx_i Δy_j ⟨u_{LO}^{(n+1)}⟩_{ij} = ∑_{i,j} Δx_i Δy_j ⟨u_h^{(n)}⟩_{ij}`. -/
theorem sum_vol_cellAvg2D_fctLimitedDOF2D_eq {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    (hp : 1 ≤ p) {dx : Fin Nx → ℝ} {dy : Fin Ny → ℝ} {cx cy dt : ℝ}
    {lamX : Fin Nx → ℝ} {lamY : Fin Ny → ℝ} {dLO : Fin Nx → Fin Ny → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ} (m M : ℝ)
    (hdx : ∀ i, 0 < dx i) (hdy : ∀ j, 0 < dy j) (hcx : 0 ≤ cx) (hcy : 0 ≤ cy) (hdt : 0 < dt)
    (hlamX : ∀ i, lamX i = cx * dt / dx i) (hlamY : ∀ j, lamY j = cy * dt / dy j)
    (hHO : IsDGSEM2DSolution p lamX lamY (fun _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM2DSolution p lamX lamY dLO Un ULO) :
    (∑ i : Fin Nx, ∑ j : Fin Ny,
      dx i * dy j * cellAvg2D p (fctLimitedDOF2D p lamX lamY UHO ULO m M i j) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, dx i * dy j * cellAvg2D p (ULO i j)) ∧
    (∑ i : Fin Nx, ∑ j : Fin Ny, dx i * dy j * cellAvg2D p (ULO i j) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, dx i * dy j * cellAvg2D p (Un i j)) := by
  have hshift : ∀ {N : ℕ} [NeZero N] (f : Fin N → ℝ),
      ∑ k : Fin N, f (k - 1) = ∑ k : Fin N, f k :=
    fun f ↦ Equiv.sum_comp (Equiv.subRight (1 : Fin _)) f
  constructor
  · have hx : ∑ i : Fin Nx, ∑ j : Fin Ny,
        dx i * dy j * (fctEdgeL2DLeft p lamX lamY UHO ULO m M i j *
          fctFlux2DLeft p lamX UHO ULO i j +
        fctEdgeL2DRight p lamX lamY UHO ULO m M i j *
          fctFlux2DRight p lamX UHO ULO i j) = 0 := by
      rcases eq_or_lt_of_le hcx with rfl | hcx_pos
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [fctFlux2DLeft, fctFlux2DRight, hlamX i]
      have hlamX_pos : ∀ i, 0 < lamX i := fun i ↦ by
        rw [hlamX i]; exact div_pos (mul_pos hcx_pos hdt) (hdx i)
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hstep : ∀ i : Fin Nx,
          dx i * dy j * (fctEdgeL2DLeft p lamX lamY UHO ULO m M i j *
            fctFlux2DLeft p lamX UHO ULO i j) =
          -(dx (i - 1) * dy j * (fctEdgeL2DRight p lamX lamY UHO ULO m M (i - 1) j *
            fctFlux2DRight p lamX UHO ULO (i - 1) j)) := fun i ↦ by
        set F := ∑ l : Fin (p + 1), (gllRefWeights p l / 2) *
          (UHO (i - 1) j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p))
        have hFL : fctFlux2DLeft p lamX UHO ULO i j = lamX i * F := rfl
        have hFR : fctFlux2DRight p lamX UHO ULO (i - 1) j = -(lamX (i - 1) * F) := by
          rw [fctFlux2DRight, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        by_cases hF : F = 0
        · simp [hFL, hFR, hF]
        · rw [hFL, hFR, fctEdgeL2D_symm_x p UHO ULO m M hlamX_pos i j hF, hlamX i, hlamX (i - 1)]
          have hd1 := (hdx i).ne'; have hd2 := (hdx (i - 1)).ne'
          field_simp [hd1, hd2]
      simp_rw [hstep, Finset.sum_neg_distrib]
      rw [hshift (fun i ↦ dx i * dy j * (fctEdgeL2DRight p lamX lamY UHO ULO m M i j *
        fctFlux2DRight p lamX UHO ULO i j))]; ring
    have hy : ∑ i : Fin Nx, ∑ j : Fin Ny,
        dx i * dy j * (fctEdgeL2DBottom p lamX lamY UHO ULO m M i j *
          fctFlux2DBottom p lamY UHO ULO i j +
        fctEdgeL2DTop p lamX lamY UHO ULO m M i j *
          fctFlux2DTop p lamY UHO ULO i j) = 0 := by
      rcases eq_or_lt_of_le hcy with rfl | hcy_pos
      · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [fctFlux2DBottom, fctFlux2DTop, hlamY j]
      have hlamY_pos : ∀ j, 0 < lamY j := fun j ↦ by
        rw [hlamY j]; exact div_pos (mul_pos hcy_pos hdt) (hdy j)
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hstep : ∀ j : Fin Ny,
          dx i * dy j * (fctEdgeL2DBottom p lamX lamY UHO ULO m M i j *
            fctFlux2DBottom p lamY UHO ULO i j) =
          -(dx i * dy (j - 1) * (fctEdgeL2DTop p lamX lamY UHO ULO m M i (j - 1) *
            fctFlux2DTop p lamY UHO ULO i (j - 1))) := fun j ↦ by
        set F := ∑ k : Fin (p + 1), (gllRefWeights p k / 2) *
          (UHO i (j - 1) (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k))
        have hFB : fctFlux2DBottom p lamY UHO ULO i j = lamY j * F := rfl
        have hFT : fctFlux2DTop p lamY UHO ULO i (j - 1) = -(lamY (j - 1) * F) := by
          rw [fctFlux2DTop, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        by_cases hF : F = 0
        · simp [hFB, hFT, hF]
        · rw [hFB, hFT, fctEdgeL2D_symm_y p UHO ULO m M hlamY_pos i j hF, hlamY j, hlamY (j - 1)]
          have hd1 := (hdy j).ne'; have hd2 := (hdy (j - 1)).ne'
          field_simp [hd1, hd2]
      simp_rw [hstep, Finset.sum_neg_distrib]
      rw [hshift (fun j ↦ dx i * dy j * (fctEdgeL2DTop p lamX lamY UHO ULO m M i j *
        fctFlux2DTop p lamY UHO ULO i j))]; ring
    have heq : ∑ i : Fin Nx, ∑ j : Fin Ny,
        dx i * dy j * cellAvg2D p (fctLimitedDOF2D p lamX lamY UHO ULO m M i j) =
        (∑ i, ∑ j, dx i * dy j * cellAvg2D p (ULO i j)) +
        (∑ i, ∑ j, dx i * dy j * (fctEdgeL2DLeft p lamX lamY UHO ULO m M i j *
            fctFlux2DLeft p lamX UHO ULO i j +
          fctEdgeL2DRight p lamX lamY UHO ULO m M i j *
            fctFlux2DRight p lamX UHO ULO i j)) +
        (∑ i, ∑ j, dx i * dy j * (fctEdgeL2DBottom p lamX lamY UHO ULO m M i j *
            fctFlux2DBottom p lamY UHO ULO i j +
          fctEdgeL2DTop p lamX lamY UHO ULO m M i j *
            fctFlux2DTop p lamY UHO ULO i j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [cellAvg2D_fctLimitedDOF2D hp hHO hLO]; ring
    linarith
  · have htot : (∑ i, ∑ j, dx i * dy j * cellAvg2D p (ULO i j)) -
        (∑ i, ∑ j, dx i * dy j * cellAvg2D p (Un i j)) +
        (∑ i, ∑ j, dx i * dy j * ((lamX i / 2) * ∑ l, gllRefWeights p l *
          (ULO i j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p)))) +
        (∑ i, ∑ j, dx i * dy j * ((lamY j / 2) * ∑ k, gllRefWeights p k *
          (ULO i j (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k)))) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have h := cellAvg2D_eq_of_isDGSEM2DSolution hLO i j
        have hmul : dx i * dy j * (cellAvg2D p (ULO i j) - cellAvg2D p (Un i j) +
          (lamX i / 2) * ∑ l, gllRefWeights p l *
            (ULO i j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p)) +
          (lamY j / 2) * ∑ k, gllRefWeights p k *
            (ULO i j (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k))) = 0 := by rw [h, mul_zero]
        linarith
    have hx : ∑ i : Fin Nx, ∑ j : Fin Ny, dx i * dy j * ((lamX i / 2) *
        ∑ l, gllRefWeights p l *
          (ULO i j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hre : ∀ i : Fin Nx, dx i * dy j * ((lamX i / 2) *
          ∑ l, gllRefWeights p l * (ULO i j (l, Fin.last p) - ULO (i - 1) j (l, Fin.last p))) =
          (cx * dt * dy j / 2) * ((∑ l, gllRefWeights p l * ULO i j (l, Fin.last p)) -
            ∑ l, gllRefWeights p l * ULO (i - 1) j (l, Fin.last p)) := fun i ↦ by
        rw [hlamX i, ← Finset.sum_sub_distrib]; have hd := (hdx i).ne'
        have hsub : ∀ l, gllRefWeights p l * (ULO i j (l, Fin.last p) -
            ULO (i - 1) j (l, Fin.last p)) = gllRefWeights p l * ULO i j (l, Fin.last p) -
            gllRefWeights p l * ULO (i - 1) j (l, Fin.last p) := fun l ↦ by ring
        simp_rw [hsub]; field_simp [hd]
      simp_rw [hre, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hshift (fun i ↦ ∑ l, gllRefWeights p l * ULO i j (l, Fin.last p))]; ring
    have hy : ∑ i : Fin Nx, ∑ j : Fin Ny, dx i * dy j * ((lamY j / 2) *
        ∑ k, gllRefWeights p k *
          (ULO i j (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hre : ∀ j : Fin Ny, dx i * dy j * ((lamY j / 2) *
          ∑ k, gllRefWeights p k * (ULO i j (Fin.last p, k) - ULO i (j - 1) (Fin.last p, k))) =
          (cy * dt * dx i / 2) * ((∑ k, gllRefWeights p k * ULO i j (Fin.last p, k)) -
            ∑ k, gllRefWeights p k * ULO i (j - 1) (Fin.last p, k)) := fun j ↦ by
        rw [hlamY j, ← Finset.sum_sub_distrib]; have hd := (hdy j).ne'
        have hsub : ∀ k, gllRefWeights p k * (ULO i j (Fin.last p, k) -
            ULO i (j - 1) (Fin.last p, k)) = gllRefWeights p k * ULO i j (Fin.last p, k) -
            gllRefWeights p k * ULO i (j - 1) (Fin.last p, k) := fun k ↦ by ring
        simp_rw [hsub]; field_simp [hd]
      simp_rw [hre, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hshift (fun j ↦ ∑ k, gllRefWeights p k * ULO i j (Fin.last p, k))]; ring
    linarith

/-- On a uniform Cartesian mesh (`λ_{x_i} = l_x ≥ 0`, `λ_{y_j} = l_y ≥ 0`), the FCT antidiffusive
fluxes are literally skew-symmetric and unweighted conservation holds (Section 4.3). -/
theorem sum_cellAvg2D_fctLimitedDOF2D_eq_uniform {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {p : ℕ}
    (hp : 1 ≤ p) {lx ly : ℝ} {dLO : Fin Nx → Fin Ny → ℝ}
    {Un UHO ULO : Fin Nx → Fin Ny → Fin (p + 1) × Fin (p + 1) → ℝ} (m M : ℝ)
    (hlx : 0 ≤ lx) (hly : 0 ≤ ly)
    (hHO : IsDGSEM2DSolution p (fun _ ↦ lx) (fun _ ↦ ly) (fun _ _ ↦ 0) Un UHO)
    (hLO : IsDGSEM2DSolution p (fun _ ↦ lx) (fun _ ↦ ly) dLO Un ULO) :
    (∀ i j, fctFlux2DLeft p (fun _ ↦ lx) UHO ULO i j =
      -fctFlux2DRight p (fun _ ↦ lx) UHO ULO (i - 1) j) ∧
    (∀ i j, fctFlux2DBottom p (fun _ ↦ ly) UHO ULO i j =
      -fctFlux2DTop p (fun _ ↦ ly) UHO ULO i (j - 1)) ∧
    (∑ i : Fin Nx, ∑ j : Fin Ny,
      cellAvg2D p (fctLimitedDOF2D p (fun _ ↦ lx) (fun _ ↦ ly) UHO ULO m M i j) =
      ∑ i : Fin Nx, ∑ j : Fin Ny, cellAvg2D p (Un i j)) := by
  have hvol := sum_vol_cellAvg2D_fctLimitedDOF2D_eq hp (dx := fun _ ↦ 1) (dy := fun _ ↦ 1)
    (cx := lx) (cy := ly) (dt := 1) m M (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hlx hly
    zero_lt_one (fun _ ↦ by ring) (fun _ ↦ by ring) hHO hLO
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
  · rw [fctFlux2DLeft, fctFlux2DRight, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [fctFlux2DBottom, fctFlux2DTop, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  · simpa only [one_mul] using hvol.1.trans hvol.2

/-- Genuine-carrier counterexample (`p = 1`, `Nx = 2`, `Ny = 1`, `λ_x = ![1, 2]`, `λ_y = ![1]`,
`d_{LO} = 1 = d_min(1)`) showing that on a non-uniform Cartesian grid, literal flux skew-symmetry
`A_{ij}^{(i-1)j} = -A_{(i-1)j}^{ij}` and unweighted conservation
`∑_{i,j} ⟨u_{LO}⟩_{ij} = ∑_{i,j} ⟨u^n⟩_{ij}` both fail (Section 4.3 erratum). -/
theorem erratum_nonuniform_2D_conservation_counterexample :
    ∃ (Un UHO ULO : Fin 2 → Fin 1 → Fin 2 × Fin 2 → ℝ),
      IsDGSEM2DSolution 1 ![1, 2] ![1] (fun _ _ ↦ 0) Un UHO ∧
      IsDGSEM2DSolution 1 ![1, 2] ![1] (fun _ _ ↦ 1) Un ULO ∧
      fctFlux2DLeft 1 ![1, 2] UHO ULO 0 0 ≠ -fctFlux2DRight 1 ![1, 2] UHO ULO (0 - 1) 0 ∧
      ∑ i : Fin 2, ∑ j : Fin 1, cellAvg2D 1 (ULO i j) ≠
        ∑ i : Fin 2, ∑ j : Fin 1, cellAvg2D 1 (Un i j) := by
  let Un : Fin 2 → Fin 1 → Fin 2 × Fin 2 → ℝ := fun i _ _ ↦ if i = 0 then 0 else 1
  let UHO : Fin 2 → Fin 1 → Fin 2 × Fin 2 → ℝ := fun i _ lk ↦
    if i = 0 then (if lk.2 = 0 then 20 / 49 else 10 / 49)
    else (if lk.2 = 0 then 13 / 49 else 25 / 49)
  let ULO : Fin 2 → Fin 1 → Fin 2 × Fin 2 → ℝ := fun i _ lk ↦
    if i = 0 then (if lk.2 = 0 then 54 / 161 else 36 / 161)
    else (if lk.2 = 0 then 61 / 161 else 81 / 161)
  refine ⟨Un, UHO, ULO, ?_, ?_, ?_, ?_⟩
  · rw [isDGSEM2DSolution_def]; intro i j ⟨l, k⟩
    simp only [gllRefWeights_one, gllDiffMatrix_one_apply, graphViscosity2D_apply,
      show (Fin.last 1 : Fin 2) = 1 from rfl, zero_mul]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases k <;>
      simp [Un, UHO] <;> norm_num
  · rw [isDGSEM2DSolution_def]; intro i j ⟨l, k⟩
    simp only [gllRefWeights_one, gllDiffMatrix_one_apply, graphViscosity2D_apply,
      show (Fin.last 1 : Fin 2) = 1 from rfl]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases k <;>
      simp [Un, ULO] <;> norm_num
  · rw [fctFlux2DLeft, fctFlux2DRight]
    simp only [gllRefWeights_one, show (Fin.last 1 : Fin 2) = 1 from rfl,
      show (0 : Fin 2) - 1 = 1 from rfl, UHO, ULO]
    norm_num
  · simp only [cellAvg2D_def, Fintype.sum_prod_type, gllRefWeights_one, ULO, Un,
      Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp only [Fin.isValue, Fin.succ_zero_eq_one, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    norm_num

end

end Papers.arxiv_2310_19521
