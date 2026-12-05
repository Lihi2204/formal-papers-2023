module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2D Linear Advection, CFL Time Steps, Cut-Cell Trapezoidal Scheme, and Bivariate Taylor Averages

Foundational 2D definitions and structural theorems for Section 3 of `arXiv:2310.16101v1`
(*Accuracy analysis for explicit-implicit finite volume schemes on cut cell meshes* by Sandra May
and Fabian Laakmann):

1. **2D constant-velocity linear advection** (`paper.tex:1326-1333`):
   classical initial-value problem predicate `IsLinearAdvectionSol2D`, characteristic solution
   `advectionSol2D`, existence, and uniqueness via 2D characteristics.
2. **2D CFL time step formulas** (`paper.tex:1338-1341`;
   `paper.tex:1501-1503`):
   unsplit MUSCL step `cflTimeStepMUSCL2D` and split-corrector MPRKC step `cflTimeStepMPRKC2D`,
   positivity, directional Courant bounds, and the strict inequality on square meshes when
   $u \neq 0$ and $v \neq 0$.
3. **2D cut-cell Trapezoidal scheme** (`paper.tex:1378-1404`):
   2D cut-cell mesh geometry `CutCellMesh2D` (with canonical Cartesian realization), reconstructed
   edge states, implicit trapezoidal fluxes, conservative update `trapPhi2D`, exact discrete
   conservation over rectangular index boxes, and exactness on affine traveling waves under
   discrete Gauss-divergence compatibility.
4. **2D Cartesian cell averages and bivariate quadratic Taylor expansion**:
   `cellAvg2D`, `quadTaylorPoly2D`, integral-remainder bound `abs_sub_quadTaylorPoly2D_le`,
   exact cell average `cellAvg2D_quadTaylorPoly2D`, and cubic remainder bound
   `abs_cellAvg2D_sub_quadTaylorPoly2D_le`.

## Main declarations

- `Papers.arxiv_2310_16101.IsLinearAdvectionSol2D`, `advectionSol2D`,
  `isLinearAdvectionSol2D_advectionSol2D`, `eq_advectionSol2D_of_isLinearAdvectionSol2D`
- `Papers.arxiv_2310_16101.cflTimeStepMUSCL2D`, `cflTimeStepMPRKC2D`,
  `cflTimeStepMPRKC2D_le_cflTimeStepMUSCL2D`, `cflTimeStepMPRKC2D_lt_cflTimeStepMUSCL2D`
- `Papers.arxiv_2310_16101.CutCellMesh2D`, `trapEdgeStateX2D`, `trapEdgeStateY2D`,
  `trapFluxX2D`, `trapFluxY2D`, `trapPhi2D`, `trapOneStepError2D`,
  `sum_Icc_cellVolume_mul_trapPhi2D`, `trapOneStepError2D_affine_eq_zero`,
  `trapOneStepError2D_cartesian_affine_eq_zero`
- `Papers.arxiv_2310_16101.cellAvg2D`, `quadTaylorPoly2D`,
  `abs_sub_quadTaylorPoly2D_le`, `cellAvg2D_quadTaylorPoly2D`,
  `abs_cellAvg2D_sub_quadTaylorPoly2D_le`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - `\label{eq: lin adv 2d}` (L1326-1333): `IsLinearAdvectionSol2D`, `advectionSol2D`.
  - `\label{eq: compute dt MUSCL}` (L1338-1341): `cflTimeStepMUSCL2D`.
  - `\label{eq: trap on cut cell 2d}` (L1378-1404): `CutCellMesh2D`, `trapEdgeStateX2D`,
    `trapEdgeStateY2D`, `trapFluxX2D`, `trapFluxY2D`, `trapPhi2D`, `trapOneStepError2D`.
  - `\label{eq: compute dt MPRKC}` (L1501-1503): `cflTimeStepMPRKC2D`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

open NumericalAnalysis.FiniteVolume MeasureTheory

/-! ### 1. 2D Linear Advection Initial-Value Problem -/

/-- Classical initial-value problem for the 2D constant-velocity linear advection equation
$s_t(t, x, y) + u\,s_x(t, x, y) + v\,s_y(t, x, y) = 0$ with initial data $s(t_0, x, y) = s_0(x, y)$.
-/
def IsLinearAdvectionSol2D (u v t₀ : ℝ) (s₀ : ℝ → ℝ → ℝ) (s : ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, s t₀ x y = s₀ x y) ∧
    ∀ t x y : ℝ, ∃ st sx sy : ℝ,
      HasDerivAt (fun τ ↦ s τ x y) st t ∧
      HasDerivAt (fun ξ ↦ s t ξ y) sx x ∧
      HasDerivAt (fun η ↦ s t x η) sy y ∧
      st + u * sx + v * sy = 0

@[simp, grind =]
theorem isLinearAdvectionSol2D_iff (u v t₀ : ℝ) (s₀ : ℝ → ℝ → ℝ) (s : ℝ → ℝ → ℝ → ℝ) :
    IsLinearAdvectionSol2D u v t₀ s₀ s ↔
      (∀ x y : ℝ, s t₀ x y = s₀ x y) ∧
        ∀ t x y : ℝ, ∃ st sx sy : ℝ,
          HasDerivAt (fun τ ↦ s τ x y) st t ∧
          HasDerivAt (fun ξ ↦ s t ξ y) sx x ∧
          HasDerivAt (fun η ↦ s t x η) sy y ∧
          st + u * sx + v * sy = 0 := by rfl

/-- Exact 2D traveling-wave solution $s(t, x, y) = s_0(x - u(t - t_0), y - v(t - t_0))$ of the 2D
linear advection equation $s_t + u\,s_x + v\,s_y = 0$. -/
def advectionSol2D (u v t₀ : ℝ) (s₀ : ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  s₀ (x - u * (t - t₀)) (y - v * (t - t₀))

theorem advectionSol2D_def (u v t₀ : ℝ) (s₀ : ℝ → ℝ → ℝ) :
    advectionSol2D u v t₀ s₀ = fun t x y ↦ s₀ (x - u * (t - t₀)) (y - v * (t - t₀)) := by rfl

@[simp, grind =]
theorem advectionSol2D_apply (u v t₀ : ℝ) (s₀ : ℝ → ℝ → ℝ) (t x y : ℝ) :
    advectionSol2D u v t₀ s₀ t x y = s₀ (x - u * (t - t₀)) (y - v * (t - t₀)) := by rfl

theorem advectionSol2D_init (u v t₀ : ℝ) (s₀ : ℝ → ℝ → ℝ) (x y : ℝ) :
    advectionSol2D u v t₀ s₀ t₀ x y = s₀ x y := by
  simp [advectionSol2D]

/-- Any Fréchet-differentiable initial profile $s_0 : \mathbb{R}^2 \to \mathbb{R}$ generates a
classical solution `advectionSol2D u v t₀ s₀` to the 2D linear advection equation. -/
theorem isLinearAdvectionSol2D_advectionSol2D (u v t₀ : ℝ) {s₀ : ℝ → ℝ → ℝ}
    (hs₀ : Differentiable ℝ (Function.uncurry s₀)) :
    IsLinearAdvectionSol2D u v t₀ s₀ (advectionSol2D u v t₀ s₀) := by
  rw [isLinearAdvectionSol2D_iff]
  refine ⟨fun x y ↦ advectionSol2D_init u v t₀ s₀ x y, fun t x y ↦ ?_⟩
  let f := Function.uncurry s₀
  let p : ℝ × ℝ := (x - u * (t - t₀), y - v * (t - t₀))
  let L := fderiv ℝ f p
  have hf : HasFDerivAt f L p := (hs₀ p).hasFDerivAt
  refine ⟨L (-u, -v), L (1, 0), L (0, 1), ?_, ?_, ?_, ?_⟩
  · have htx : HasDerivAt (fun τ ↦ x - u * (τ - t₀)) (-u) t := by
      have h1 : HasDerivAt (fun τ ↦ u * (τ - t₀)) (u * 1) t :=
        ((hasDerivAt_id t).sub_const t₀).const_mul u
      convert (hasDerivAt_const t x).sub h1 using 1; ring
    have hty : HasDerivAt (fun τ ↦ y - v * (τ - t₀)) (-v) t := by
      have h1 : HasDerivAt (fun τ ↦ v * (τ - t₀)) (v * 1) t :=
        ((hasDerivAt_id t).sub_const t₀).const_mul v
      convert (hasDerivAt_const t y).sub h1 using 1; ring
    have htxy : HasDerivAt (fun τ ↦ (x - u * (τ - t₀), y - v * (τ - t₀))) (-u, -v) t :=
      htx.prodMk hty
    exact hf.comp_hasDerivAt t htxy
  · have hx : HasDerivAt (fun ξ ↦ (ξ - u * (t - t₀), p.2)) (1, 0) x :=
      ((hasDerivAt_id x).sub_const (u * (t - t₀))).prodMk (hasDerivAt_const x p.2)
    exact hf.comp_hasDerivAt x hx
  · have hy : HasDerivAt (fun η ↦ (p.1, η - v * (t - t₀))) (0, 1) y :=
      (hasDerivAt_const y p.1).prodMk ((hasDerivAt_id y).sub_const (v * (t - t₀)))
    exact hf.comp_hasDerivAt y hy
  · have hsplit : (-u, -v) = (-u) • ((1 : ℝ), (0 : ℝ)) + (-v) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring

/-- Method of characteristics uniqueness in 2D: any Fréchet-differentiable solution of
$s_t + u\,s_x + v\,s_y = 0$ with $s(t_0, \cdot, \cdot) = s_0$ coincides with `advectionSol2D`. -/
theorem eq_advectionSol2D_of_isLinearAdvectionSol2D {u v t₀ : ℝ} {s₀ : ℝ → ℝ → ℝ}
    {s : ℝ → ℝ → ℝ → ℝ}
    (hdiff : Differentiable ℝ (fun q : ℝ × (ℝ × ℝ) ↦ s q.1 q.2.1 q.2.2))
    (hsol : IsLinearAdvectionSol2D u v t₀ s₀ s) (t x y : ℝ) :
    s t x y = advectionSol2D u v t₀ s₀ t x y := by
  rcases hsol with ⟨hinit, hpde⟩
  let x₀ := x - u * (t - t₀)
  let y₀ := y - v * (t - t₀)
  let g : ℝ → ℝ := fun τ ↦ s τ (x₀ + u * (τ - t₀)) (y₀ + v * (τ - t₀))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := fun τ ↦ by
    let px := x₀ + u * (τ - t₀)
    let py := y₀ + v * (τ - t₀)
    let q : ℝ × (ℝ × ℝ) := (τ, (px, py))
    let F : ℝ × (ℝ × ℝ) → ℝ := fun r ↦ s r.1 r.2.1 r.2.2
    let L := fderiv ℝ F q
    have hF : HasFDerivAt F L q := (hdiff q).hasFDerivAt
    have hct : HasDerivAt (fun τ' : ℝ ↦ (τ', (px, py))) (1, (0, 0)) τ :=
      (hasDerivAt_id τ).prodMk (hasDerivAt_const τ (px, py))
    have h_st : HasDerivAt (fun τ' ↦ s τ' px py) (L (1, (0, 0))) τ := by
      change HasDerivAt (F ∘ fun τ' : ℝ ↦ (τ', (px, py))) (L (1, (0, 0))) τ
      exact hF.comp_hasDerivAt τ hct
    have hcx0 : HasDerivAt (fun ξ : ℝ ↦ (ξ, py)) (1, 0) px :=
      (hasDerivAt_id px).prodMk (hasDerivAt_const px py)
    have hcx1 : HasDerivAt (fun ξ : ℝ ↦ (τ, (ξ, py))) (0, (1, 0)) px :=
      (hasDerivAt_const px τ).prodMk hcx0
    have h_sx : HasDerivAt (fun ξ ↦ s τ ξ py) (L (0, (1, 0))) px := by
      change HasDerivAt (F ∘ fun ξ : ℝ ↦ (τ, (ξ, py))) (L (0, (1, 0))) px
      exact hF.comp_hasDerivAt px hcx1
    have hcy0 : HasDerivAt (fun η : ℝ ↦ (px, η)) (0, 1) py :=
      (hasDerivAt_const py px).prodMk (hasDerivAt_id py)
    have hcy1 : HasDerivAt (fun η : ℝ ↦ (τ, (px, η))) (0, (0, 1)) py :=
      (hasDerivAt_const py τ).prodMk hcy0
    have h_sy : HasDerivAt (fun η ↦ s τ px η) (L (0, (0, 1))) py := by
      change HasDerivAt (F ∘ fun η : ℝ ↦ (τ, (px, η))) (L (0, (0, 1))) py
      exact hF.comp_hasDerivAt py hcy1
    rcases hpde τ px py with ⟨st, sx, sy, hst', hsx', hsy', hrel⟩
    have hst_eq : L (1, (0, 0)) = st := h_st.unique hst'
    have hsx_eq : L (0, (1, 0)) = sx := h_sx.unique hsx'
    have hsy_eq : L (0, (0, 1)) = sy := h_sy.unique hsy'
    have hcx : HasDerivAt (fun τ' ↦ x₀ + u * (τ' - t₀)) u τ := by
      have h1 : HasDerivAt (fun τ' ↦ u * (τ' - t₀)) (u * 1) τ :=
        ((hasDerivAt_id τ).sub_const t₀).const_mul u
      convert (hasDerivAt_const τ x₀).add h1 using 1; ring
    have hcy : HasDerivAt (fun τ' ↦ y₀ + v * (τ' - t₀)) v τ := by
      have h1 : HasDerivAt (fun τ' ↦ v * (τ' - t₀)) (v * 1) τ :=
        ((hasDerivAt_id τ).sub_const t₀).const_mul v
      convert (hasDerivAt_const τ y₀).add h1 using 1; ring
    have hcxy : HasDerivAt (fun τ' ↦ (x₀ + u * (τ' - t₀), y₀ + v * (τ' - t₀))) (u, v) τ :=
      hcx.prodMk hcy
    have hcall : HasDerivAt
        (fun τ' ↦ (τ', (x₀ + u * (τ' - t₀), y₀ + v * (τ' - t₀)))) (1, (u, v)) τ :=
      (hasDerivAt_id τ).prodMk hcxy
    have hcomp : HasDerivAt g (L (1, (u, v))) τ := by
      change HasDerivAt (F ∘ fun τ' ↦ (τ', (x₀ + u * (τ' - t₀), y₀ + v * (τ' - t₀))))
        (L (1, (u, v))) τ
      exact hF.comp_hasDerivAt τ hcall
    have hL_eq : L (1, (u, v)) = 0 := by
      have hsplit : ((1 : ℝ), (u, v)) =
          (1, ((0 : ℝ), (0 : ℝ))) + u • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
          v • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by ext <;> simp
      rw [hsplit, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hst_eq, hsx_eq, hsy_eq, hrel]
    exact hL_eq ▸ hcomp
  have hg_const : g t = g t₀ := is_const_of_deriv_eq_zero
    (fun τ ↦ (hg_deriv τ).differentiableAt) (fun τ ↦ (hg_deriv τ).deriv) t t₀
  have hxt : x₀ + u * (t - t₀) = x := by dsimp [x₀]; ring
  have hyt : y₀ + v * (t - t₀) = y := by dsimp [y₀]; ring
  calc
    s t x y = g t := by simp [g, hxt, hyt]
    _ = g t₀ := hg_const
    _ = s t₀ x₀ y₀ := by simp [g]
    _ = s₀ x₀ y₀ := hinit x₀ y₀
    _ = advectionSol2D u v t₀ s₀ t x y := rfl

/-! ### 2. 2D CFL Time Step Formulas (`eq: compute dt MUSCL`, `eq: compute dt MPRKC`) -/

/-- Unsplit 2D MUSCL CFL time step $\Delta t = \nu \min(\Delta x / |u|, \Delta y / |v|)$
(`paper.tex:1340`). -/
noncomputable def cflTimeStepMUSCL2D (ν dx dy u v : ℝ) : ℝ :=
  ν * min (dx / |u|) (dy / |v|)

/-- Split-corrector 2D MPRKC CFL time step $\Delta t = \nu \frac{h}{|u| + |v|}$
(`paper.tex:1502`). -/
noncomputable def cflTimeStepMPRKC2D (ν h u v : ℝ) : ℝ :=
  ν * (h / (|u| + |v|))

theorem cflTimeStepMUSCL2D_def (ν dx dy u v : ℝ) :
    cflTimeStepMUSCL2D ν dx dy u v = ν * min (dx / |u|) (dy / |v|) := by rfl

theorem cflTimeStepMPRKC2D_def (ν h u v : ℝ) :
    cflTimeStepMPRKC2D ν h u v = ν * (h / (|u| + |v|)) := by rfl

theorem cflTimeStepMUSCL2D_pos {ν dx dy u v : ℝ} (hν : 0 < ν) (hdx : 0 < dx) (hdy : 0 < dy)
    (hu : u ≠ 0) (hv : v ≠ 0) : 0 < cflTimeStepMUSCL2D ν dx dy u v := by
  rw [cflTimeStepMUSCL2D_def]
  have hu' : 0 < |u| := abs_pos.2 hu
  have hv' : 0 < |v| := abs_pos.2 hv
  exact mul_pos hν (lt_min (div_pos hdx hu') (div_pos hdy hv'))

theorem cflTimeStepMPRKC2D_pos {ν h u v : ℝ} (hν : 0 < ν) (hh : 0 < h)
    (huv : u ≠ 0 ∨ v ≠ 0) : 0 < cflTimeStepMPRKC2D ν h u v := by
  rw [cflTimeStepMPRKC2D_def]
  have hden : 0 < |u| + |v| := by
    rcases huv with hu | hv
    · linarith [abs_pos.2 hu, abs_nonneg v]
    · linarith [abs_nonneg u, abs_pos.2 hv]
  exact mul_pos hν (div_pos hh hden)

/-- Directional $x$-Courant bound for `cflTimeStepMUSCL2D`:
$|u| \Delta t / \Delta x \le \nu$. -/
theorem abs_mul_cflTimeStepMUSCL2D_div_le_left {ν dx dy u v : ℝ} (hν : 0 ≤ ν) (hdx : 0 < dx)
    (hu : u ≠ 0) : |u| * cflTimeStepMUSCL2D ν dx dy u v / dx ≤ ν := by
  rw [cflTimeStepMUSCL2D_def]
  have hmin : min (dx / |u|) (dy / |v|) ≤ dx / |u| := min_le_left _ _
  have hu' : 0 < |u| := abs_pos.2 hu
  have h1 : |u| * (ν * min (dx / |u|) (dy / |v|)) ≤ |u| * (ν * (dx / |u|)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hν) (le_of_lt hu')
  have h2 : |u| * (ν * (dx / |u|)) / dx = ν := by
    have hu0 : |u| ≠ 0 := ne_of_gt hu'
    have hdx0 : dx ≠ 0 := ne_of_gt hdx
    field_simp
  exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hdx)) h2.le

/-- Directional $y$-Courant bound for `cflTimeStepMUSCL2D`:
$|v| \Delta t / \Delta y \le \nu$. -/
theorem abs_mul_cflTimeStepMUSCL2D_div_le_right {ν dx dy u v : ℝ} (hν : 0 ≤ ν) (hdy : 0 < dy)
    (hv : v ≠ 0) : |v| * cflTimeStepMUSCL2D ν dx dy u v / dy ≤ ν := by
  rw [cflTimeStepMUSCL2D_def]
  have hmin : min (dx / |u|) (dy / |v|) ≤ dy / |v| := min_le_right _ _
  have hv' : 0 < |v| := abs_pos.2 hv
  have h1 : |v| * (ν * min (dx / |u|) (dy / |v|)) ≤ |v| * (ν * (dy / |v|)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hν) (le_of_lt hv')
  have h2 : |v| * (ν * (dy / |v|)) / dy = ν := by
    have hv0 : |v| ≠ 0 := ne_of_gt hv'
    have hdy0 : dy ≠ 0 := ne_of_gt hdy
    field_simp
  exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hdy)) h2.le

/-- Combined Courant identity for `cflTimeStepMPRKC2D`:
$(|u| + |v|) \Delta t / h = \nu$. -/
theorem abs_add_abs_mul_cflTimeStepMPRKC2D_div_eq {ν h u v : ℝ} (hh : h ≠ 0)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    (|u| + |v|) * cflTimeStepMPRKC2D ν h u v / h = ν := by
  rw [cflTimeStepMPRKC2D_def]
  have hden : |u| + |v| ≠ 0 := by
    rcases huv with hu | hv
    · linarith [abs_pos.2 hu, abs_nonneg v]
    · linarith [abs_nonneg u, abs_pos.2 hv]
  field_simp

/-- The split-corrector MPRKC CFL step is never larger than the unsplit MUSCL CFL step on a
square mesh ($h = \Delta x = \Delta y$). -/
theorem cflTimeStepMPRKC2D_le_cflTimeStepMUSCL2D {ν h u v : ℝ} (hν : 0 ≤ ν) (hh : 0 ≤ h)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    cflTimeStepMPRKC2D ν h u v ≤ cflTimeStepMUSCL2D ν h h u v := by
  rw [cflTimeStepMPRKC2D_def, cflTimeStepMUSCL2D_def]
  have hu' : 0 < |u| := abs_pos.2 hu
  have hv' : 0 < |v| := abs_pos.2 hv
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hν
  · exact div_le_div_of_nonneg_left hh hu' (by linarith)
  · exact div_le_div_of_nonneg_left hh hv' (by linarith)

/-- When both velocity components are nonzero, the MPRKC CFL step is strictly smaller than the
unsplit MUSCL CFL step on a square mesh. -/
theorem cflTimeStepMPRKC2D_lt_cflTimeStepMUSCL2D {ν h u v : ℝ} (hν : 0 < ν) (hh : 0 < h)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    cflTimeStepMPRKC2D ν h u v < cflTimeStepMUSCL2D ν h h u v := by
  rw [cflTimeStepMPRKC2D_def, cflTimeStepMUSCL2D_def]
  have hu' : 0 < |u| := abs_pos.2 hu
  have hv' : 0 < |v| := abs_pos.2 hv
  refine mul_lt_mul_of_pos_left (lt_min ?_ ?_) hν
  · exact div_lt_div_of_pos_left hh hu' (by linarith)
  · exact div_lt_div_of_pos_left hh hv' (by linarith)

/-! ### 3. 2D Cut-Cell Mesh and Implicit Trapezoidal Scheme (`eq: trap on cut cell 2d`) -/

/-- Geometric data of a 2D Cartesian cut-cell mesh (`paper.tex:1378-1404`): background spacings
$\Delta x, \Delta y$, cell volume fractions $\alpha_{ij}$, cell centroids $(x_{ij}, y_{ij})$,
$x$- and $y$-edge area fractions $\beta_{i+1/2,j}, \beta_{i,j+1/2}$, and edge midpoints
$(x_{i+1/2,j}, y_{i+1/2,j})$, $(x_{i,j+1/2}, y_{i,j+1/2})$. -/
structure CutCellMesh2D where
  /-- Background grid spacing $\Delta x$. -/
  dx : ℝ
  /-- Background grid spacing $\Delta y$. -/
  dy : ℝ
  /-- Cell volume fraction $\alpha_{ij}$. -/
  α : ℤ × ℤ → ℝ
  /-- Cell centroid $(x_{ij}, y_{ij})$. -/
  centroid : ℤ × ℤ → ℝ × ℝ
  /-- Vertical edge area fraction $\beta_{i+1/2,j}$ on the right face of cell $(i, j)$. -/
  βX : ℤ × ℤ → ℝ
  /-- Horizontal edge area fraction $\beta_{i,j+1/2}$ on the top face of cell $(i, j)$. -/
  βY : ℤ × ℤ → ℝ
  /-- Midpoint $(x_{i+1/2,j}, y_{i+1/2,j})$ of vertical edge $(i+1/2, j)$. -/
  midX : ℤ × ℤ → ℝ × ℝ
  /-- Midpoint $(x_{i,j+1/2}, y_{i,j+1/2})$ of horizontal edge $(i, j+1/2)$. -/
  midY : ℤ × ℤ → ℝ × ℝ

/-- Volume $\alpha_{ij}\Delta x\Delta y$ of cell $(i, j)$ in a 2D cut-cell mesh. -/
def CutCellMesh2D.cellVolume (m : CutCellMesh2D) (ij : ℤ × ℤ) : ℝ :=
  m.α ij * m.dx * m.dy

theorem CutCellMesh2D.cellVolume_def (m : CutCellMesh2D) (ij : ℤ × ℤ) :
    m.cellVolume ij = m.α ij * m.dx * m.dy := by rfl

/-- Canonical full Cartesian mesh with spacings $\Delta x, \Delta y$, cell centroids
$(i\Delta x, j\Delta y)$, unit volume/edge fractions $\alpha = \beta_x = \beta_y = 1$, and
edge midpoints $((i + \frac{1}{2})\Delta x, j\Delta y)$ and
$(i\Delta x, (j + \frac{1}{2})\Delta y)$. -/
noncomputable def CutCellMesh2D.cartesian (dx dy : ℝ) : CutCellMesh2D where
  dx := dx
  dy := dy
  α := fun _ ↦ 1
  centroid := fun (i, j) ↦ ((i : ℝ) * dx, (j : ℝ) * dy)
  βX := fun _ ↦ 1
  βY := fun _ ↦ 1
  midX := fun (i, j) ↦ (((i : ℝ) + 1 / 2) * dx, (j : ℝ) * dy)
  midY := fun (i, j) ↦ ((i : ℝ) * dx, ((j : ℝ) + 1 / 2) * dy)

@[simp]
theorem CutCellMesh2D.cartesian_dx (dx dy : ℝ) : (CutCellMesh2D.cartesian dx dy).dx = dx := by rfl

@[simp]
theorem CutCellMesh2D.cartesian_dy (dx dy : ℝ) : (CutCellMesh2D.cartesian dx dy).dy = dy := by rfl

@[simp]
theorem CutCellMesh2D.cartesian_α (dx dy : ℝ) (ij : ℤ × ℤ) :
    (CutCellMesh2D.cartesian dx dy).α ij = 1 := by rfl

@[simp]
theorem CutCellMesh2D.cartesian_βX (dx dy : ℝ) (ij : ℤ × ℤ) :
    (CutCellMesh2D.cartesian dx dy).βX ij = 1 := by rfl

@[simp]
theorem CutCellMesh2D.cartesian_βY (dx dy : ℝ) (ij : ℤ × ℤ) :
    (CutCellMesh2D.cartesian dx dy).βY ij = 1 := by rfl

@[simp]
theorem CutCellMesh2D.cartesian_centroid (dx dy : ℝ) (i j : ℤ) :
    (CutCellMesh2D.cartesian dx dy).centroid (i, j) = ((i : ℝ) * dx, (j : ℝ) * dy) := by rfl

@[simp]
theorem CutCellMesh2D.cartesian_midX (dx dy : ℝ) (i j : ℤ) :
    (CutCellMesh2D.cartesian dx dy).midX (i, j) = (((i : ℝ) + 1 / 2) * dx, (j : ℝ) * dy) := by rfl

@[simp]
theorem CutCellMesh2D.cartesian_midY (dx dy : ℝ) (i j : ℤ) :
    (CutCellMesh2D.cartesian dx dy).midY (i, j) = ((i : ℝ) * dx, ((j : ℝ) + 1 / 2) * dy) := by rfl

/-- Upwind-reconstructed state $S_{i+1/2,j}$ at the midpoint of vertical edge $(i+1/2, j)$
(`paper.tex:1390-1395`), using cell $(i, j)$ when $u \ge 0$ and cell $(i+1, j)$ when $u < 0$. -/
noncomputable def trapEdgeStateX2D (m : CutCellMesh2D) (u : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  let mid := m.midX (i, j)
  if 0 ≤ u then
    let c := m.centroid (i, j)
    S (i, j) + (mid.1 - c.1) * slopeX S (i, j) + (mid.2 - c.2) * slopeY S (i, j)
  else
    let c := m.centroid (i + 1, j)
    S (i + 1, j) + (mid.1 - c.1) * slopeX S (i + 1, j) + (mid.2 - c.2) * slopeY S (i + 1, j)

/-- Upwind-reconstructed state $S_{i,j+1/2}$ at the midpoint of horizontal edge $(i, j+1/2)$
(`paper.tex:1402`), using cell $(i, j)$ when $v \ge 0$ and cell $(i, j+1)$ when $v < 0$. -/
noncomputable def trapEdgeStateY2D (m : CutCellMesh2D) (v : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  let mid := m.midY (i, j)
  if 0 ≤ v then
    let c := m.centroid (i, j)
    S (i, j) + (mid.1 - c.1) * slopeX S (i, j) + (mid.2 - c.2) * slopeY S (i, j)
  else
    let c := m.centroid (i, j + 1)
    S (i, j + 1) + (mid.1 - c.1) * slopeX S (i, j + 1) + (mid.2 - c.2) * slopeY S (i, j + 1)

/-- Implicit 2D Trapezoidal $x$-flux
$F_{i+1/2,j}^{n+1/2,T} = \frac{1}{2} u \beta_{i+1/2,j} \Delta y (S_{i+1/2,j}^n + S_{i+1/2,j}^{n+1})$
(`paper.tex:1388`). -/
noncomputable def trapFluxX2D (m : CutCellMesh2D) (u : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * u * m.βX (i, j) * m.dy *
    (trapEdgeStateX2D m u slopeX slopeY Sn i j + trapEdgeStateX2D m u slopeX slopeY Snp1 i j)

/-- Implicit 2D Trapezoidal $y$-flux
$G_{i,j+1/2}^{n+1/2,T} = \frac{1}{2} v \beta_{i,j+1/2} \Delta x (S_{i,j+1/2}^n + S_{i,j+1/2}^{n+1})$
(`paper.tex:1402`). -/
noncomputable def trapFluxY2D (m : CutCellMesh2D) (v : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) * v * m.βY (i, j) * m.dx *
    (trapEdgeStateY2D m v slopeX slopeY Sn i j + trapEdgeStateY2D m v slopeX slopeY Snp1 i j)

/-- Conservative 2D cut-cell Trapezoidal update operator (`paper.tex:1380-1384`). -/
noncomputable def trapPhi2D (m : CutCellMesh2D) (u v dt : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  Sn ij - (dt / m.cellVolume ij) *
    (trapFluxX2D m u slopeX slopeY Sn Snp1 ij.1 ij.2 -
      trapFluxX2D m u slopeX slopeY Sn Snp1 (ij.1 - 1) ij.2 +
      trapFluxY2D m v slopeX slopeY Sn Snp1 ij.1 ij.2 -
      trapFluxY2D m v slopeX slopeY Sn Snp1 ij.1 (ij.2 - 1))

/-- One-step truncation error of the 2D cut-cell Trapezoidal scheme. -/
noncomputable def trapOneStepError2D (m : CutCellMesh2D) (u v dt : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  trapPhi2D m u v dt slopeX slopeY Sn Snp1 ij - Snp1 ij

theorem trapEdgeStateX2D_def (m : CutCellMesh2D) (u : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    trapEdgeStateX2D m u slopeX slopeY S i j =
      let mid := m.midX (i, j)
      if 0 ≤ u then
        let c := m.centroid (i, j)
        S (i, j) + (mid.1 - c.1) * slopeX S (i, j) + (mid.2 - c.2) * slopeY S (i, j)
      else
        let c := m.centroid (i + 1, j)
        S (i + 1, j) + (mid.1 - c.1) * slopeX S (i + 1, j) +
          (mid.2 - c.2) * slopeY S (i + 1, j) := by rfl

theorem trapEdgeStateY2D_def (m : CutCellMesh2D) (v : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (S : ℤ × ℤ → ℝ) (i j : ℤ) :
    trapEdgeStateY2D m v slopeX slopeY S i j =
      let mid := m.midY (i, j)
      if 0 ≤ v then
        let c := m.centroid (i, j)
        S (i, j) + (mid.1 - c.1) * slopeX S (i, j) + (mid.2 - c.2) * slopeY S (i, j)
      else
        let c := m.centroid (i, j + 1)
        S (i, j + 1) + (mid.1 - c.1) * slopeX S (i, j + 1) +
          (mid.2 - c.2) * slopeY S (i, j + 1) := by rfl

theorem trapFluxX2D_def (m : CutCellMesh2D) (u : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    trapFluxX2D m u slopeX slopeY Sn Snp1 i j =
      (1 / 2 : ℝ) * u * m.βX (i, j) * m.dy *
        (trapEdgeStateX2D m u slopeX slopeY Sn i j +
          trapEdgeStateX2D m u slopeX slopeY Snp1 i j) := by rfl

theorem trapFluxY2D_def (m : CutCellMesh2D) (v : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (i j : ℤ) :
    trapFluxY2D m v slopeX slopeY Sn Snp1 i j =
      (1 / 2 : ℝ) * v * m.βY (i, j) * m.dx *
        (trapEdgeStateY2D m v slopeX slopeY Sn i j +
          trapEdgeStateY2D m v slopeX slopeY Snp1 i j) := by rfl

theorem trapPhi2D_def (m : CutCellMesh2D) (u v dt : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    trapPhi2D m u v dt slopeX slopeY Sn Snp1 ij =
      Sn ij - (dt / m.cellVolume ij) *
        (trapFluxX2D m u slopeX slopeY Sn Snp1 ij.1 ij.2 -
          trapFluxX2D m u slopeX slopeY Sn Snp1 (ij.1 - 1) ij.2 +
          trapFluxY2D m v slopeX slopeY Sn Snp1 ij.1 ij.2 -
          trapFluxY2D m v slopeX slopeY Sn Snp1 ij.1 (ij.2 - 1)) := by rfl

theorem trapOneStepError2D_def (m : CutCellMesh2D) (u v dt : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ) (ij : ℤ × ℤ) :
    trapOneStepError2D m u v dt slopeX slopeY Sn Snp1 ij =
      trapPhi2D m u v dt slopeX slopeY Sn Snp1 ij - Snp1 ij := by rfl

/-- Exact discrete mass conservation of the 2D cut-cell Trapezoidal update over any rectangular
index box $[i_{\min}, i_{\max}] \times [j_{\min}, j_{\max}]$: volume-weighted updates telescope
purely to the four boundary flux sums. -/
theorem sum_Icc_cellVolume_mul_trapPhi2D (m : CutCellMesh2D) (u v dt : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (Sn Snp1 : ℤ × ℤ → ℝ)
    {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax)
    (hvol : ∀ i ∈ Finset.Icc iMin iMax, ∀ j ∈ Finset.Icc jMin jMax,
      m.cellVolume (i, j) ≠ 0) :
    (∑ ij ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
        m.cellVolume ij * trapPhi2D m u v dt slopeX slopeY Sn Snp1 ij) =
      (∑ ij ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax, m.cellVolume ij * Sn ij) -
        dt * ((∑ j ∈ Finset.Icc jMin jMax,
          (trapFluxX2D m u slopeX slopeY Sn Snp1 iMax j -
            trapFluxX2D m u slopeX slopeY Sn Snp1 (iMin - 1) j)) +
          (∑ i ∈ Finset.Icc iMin iMax,
            (trapFluxY2D m v slopeX slopeY Sn Snp1 i jMax -
              trapFluxY2D m v slopeX slopeY Sn Snp1 i (jMin - 1)))) := by
  let F : ℤ → ℤ → ℝ := trapFluxX2D m u slopeX slopeY Sn Snp1
  let G : ℤ → ℤ → ℝ := trapFluxY2D m v slopeX slopeY Sn Snp1
  have hpoint : ∀ ij ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
      m.cellVolume ij * trapPhi2D m u v dt slopeX slopeY Sn Snp1 ij =
        m.cellVolume ij * Sn ij -
          dt * ((F ij.1 ij.2 - F (ij.1 - 1) ij.2) + (G ij.1 ij.2 - G ij.1 (ij.2 - 1))) := by
    intro ij hij
    rcases Finset.mem_product.1 hij with ⟨hi', hj'⟩
    have hv : m.cellVolume ij ≠ 0 := hvol ij.1 hi' ij.2 hj'
    rw [trapPhi2D_def]
    change m.cellVolume ij * (Sn ij - dt / m.cellVolume ij *
      (F ij.1 ij.2 - F (ij.1 - 1) ij.2 + G ij.1 ij.2 - G ij.1 (ij.2 - 1))) = _
    field_simp
    ring
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib]
  have hsumX :
      (∑ ij ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
          (F ij.1 ij.2 - F (ij.1 - 1) ij.2)) =
        ∑ j ∈ Finset.Icc jMin jMax, (F iMax j - F (iMin - 1) j) := by
    rw [Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact sum_Icc_sub_pred_int (fun i ↦ F i j) hi
  have hsumY :
      (∑ ij ∈ Finset.Icc iMin iMax ×ˢ Finset.Icc jMin jMax,
          (G ij.1 ij.2 - G ij.1 (ij.2 - 1))) =
        ∑ i ∈ Finset.Icc iMin iMax, (G i jMax - G i (jMin - 1)) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sum_Icc_sub_pred_int (fun j ↦ G i j) hj
  rw [hsumX, hsumY]

/-- Exactness of the 2D cut-cell Trapezoidal update on any affine traveling-wave solution
$s(t, x, y) = c_0 + c_1(x - u t) + c_2(y - v t)$ with exact slopes $(c_1, c_2)$, whenever the cut
cell geometry satisfies the discrete Gauss-divergence compatibility relations for $(1, x, y)$
(as holds on Cartesian cells and on cut cells whose solid wall is parallel to $(u, v)$). -/
theorem trapOneStepError2D_affine_eq_zero (m : CutCellMesh2D) (u v dt t₀ c₀ c₁ c₂ : ℝ)
    (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (i j : ℤ)
    (hvol : m.cellVolume (i, j) ≠ 0)
    (hdiv1 : u * m.dy * (m.βX (i, j) - m.βX (i - 1, j)) +
      v * m.dx * (m.βY (i, j) - m.βY (i, j - 1)) = 0)
    (hdivX : u * m.dy * (m.βX (i, j) * (m.midX (i, j)).1 -
        m.βX (i - 1, j) * (m.midX (i - 1, j)).1) +
      v * m.dx * (m.βY (i, j) * (m.midY (i, j)).1 -
        m.βY (i, j - 1) * (m.midY (i, j - 1)).1) = u * m.cellVolume (i, j))
    (hdivY : u * m.dy * (m.βX (i, j) * (m.midX (i, j)).2 -
        m.βX (i - 1, j) * (m.midX (i - 1, j)).2) +
      v * m.dx * (m.βY (i, j) * (m.midY (i, j)).2 -
        m.βY (i, j - 1) * (m.midY (i, j - 1)).2) = v * m.cellVolume (i, j))
    (Sn Snp1 : ℤ × ℤ → ℝ)
    (hSn : ∀ p, Sn p = c₀ + c₁ * ((m.centroid p).1 - u * t₀) +
      c₂ * ((m.centroid p).2 - v * t₀))
    (hSnp1 : ∀ p, Snp1 p = c₀ + c₁ * ((m.centroid p).1 - u * (t₀ + dt)) +
      c₂ * ((m.centroid p).2 - v * (t₀ + dt)))
    (hslX : ∀ p, slopeX Sn p = c₁ ∧ slopeX Snp1 p = c₁)
    (hslY : ∀ p, slopeY Sn p = c₂ ∧ slopeY Snp1 p = c₂) :
    trapOneStepError2D m u v dt slopeX slopeY Sn Snp1 (i, j) = 0 := by
  have hedgeX : ∀ a b : ℤ,
      trapFluxX2D m u slopeX slopeY Sn Snp1 a b =
        u * m.dy * m.βX (a, b) *
          (c₀ + c₁ * ((m.midX (a, b)).1 - u * (t₀ + dt / 2)) +
            c₂ * ((m.midX (a, b)).2 - v * (t₀ + dt / 2))) := fun a b ↦ by
    rw [trapFluxX2D_def, trapEdgeStateX2D_def, trapEdgeStateX2D_def]
    split_ifs
    · rw [hSn (a, b), hSnp1 (a, b), (hslX (a, b)).1, (hslX (a, b)).2,
        (hslY (a, b)).1, (hslY (a, b)).2]
      ring
    · rw [hSn (a + 1, b), hSnp1 (a + 1, b), (hslX (a + 1, b)).1, (hslX (a + 1, b)).2,
        (hslY (a + 1, b)).1, (hslY (a + 1, b)).2]
      ring
  have hedgeY : ∀ a b : ℤ,
      trapFluxY2D m v slopeX slopeY Sn Snp1 a b =
        v * m.dx * m.βY (a, b) *
          (c₀ + c₁ * ((m.midY (a, b)).1 - u * (t₀ + dt / 2)) +
            c₂ * ((m.midY (a, b)).2 - v * (t₀ + dt / 2))) := fun a b ↦ by
    rw [trapFluxY2D_def, trapEdgeStateY2D_def, trapEdgeStateY2D_def]
    split_ifs
    · rw [hSn (a, b), hSnp1 (a, b), (hslX (a, b)).1, (hslX (a, b)).2,
        (hslY (a, b)).1, (hslY (a, b)).2]
      ring
    · rw [hSn (a, b + 1), hSnp1 (a, b + 1), (hslX (a, b + 1)).1, (hslX (a, b + 1)).2,
        (hslY (a, b + 1)).1, (hslY (a, b + 1)).2]
      ring
  rw [trapOneStepError2D_def, trapPhi2D_def, hedgeX i j, hedgeX (i - 1) j,
    hedgeY i j, hedgeY i (j - 1), hSn (i, j), hSnp1 (i, j)]
  have hflux_comb :
      u * m.dy * m.βX (i, j) *
          (c₀ + c₁ * ((m.midX (i, j)).1 - u * (t₀ + dt / 2)) +
            c₂ * ((m.midX (i, j)).2 - v * (t₀ + dt / 2))) -
        u * m.dy * m.βX (i - 1, j) *
          (c₀ + c₁ * ((m.midX (i - 1, j)).1 - u * (t₀ + dt / 2)) +
            c₂ * ((m.midX (i - 1, j)).2 - v * (t₀ + dt / 2))) +
        v * m.dx * m.βY (i, j) *
          (c₀ + c₁ * ((m.midY (i, j)).1 - u * (t₀ + dt / 2)) +
            c₂ * ((m.midY (i, j)).2 - v * (t₀ + dt / 2))) -
        v * m.dx * m.βY (i, j - 1) *
          (c₀ + c₁ * ((m.midY (i, j - 1)).1 - u * (t₀ + dt / 2)) +
            c₂ * ((m.midY (i, j - 1)).2 - v * (t₀ + dt / 2))) =
      (c₀ - c₁ * u * (t₀ + dt / 2) - c₂ * v * (t₀ + dt / 2)) *
          (u * m.dy * (m.βX (i, j) - m.βX (i - 1, j)) +
            v * m.dx * (m.βY (i, j) - m.βY (i, j - 1))) +
        c₁ * (u * m.dy * (m.βX (i, j) * (m.midX (i, j)).1 -
            m.βX (i - 1, j) * (m.midX (i - 1, j)).1) +
          v * m.dx * (m.βY (i, j) * (m.midY (i, j)).1 -
            m.βY (i, j - 1) * (m.midY (i, j - 1)).1)) +
        c₂ * (u * m.dy * (m.βX (i, j) * (m.midX (i, j)).2 -
            m.βX (i - 1, j) * (m.midX (i - 1, j)).2) +
          v * m.dx * (m.βY (i, j) * (m.midY (i, j)).2 -
            m.βY (i, j - 1) * (m.midY (i, j - 1)).2)) := by ring
  rw [hflux_comb, hdiv1, hdivX, hdivY]
  field_simp
  ring

/-- Corollary: on `CutCellMesh2D.cartesian dx dy` ($\Delta x, \Delta y \neq 0$), the 2D
Trapezoidal update is unconditionally exact on affine traveling waves. -/
theorem trapOneStepError2D_cartesian_affine_eq_zero {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (u v dt t₀ c₀ c₁ c₂ : ℝ) (slopeX slopeY : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ) (i j : ℤ)
    (Sn Snp1 : ℤ × ℤ → ℝ)
    (hSn : ∀ p : ℤ × ℤ, Sn p = c₀ + c₁ * ((p.1 : ℝ) * dx - u * t₀) +
      c₂ * ((p.2 : ℝ) * dy - v * t₀))
    (hSnp1 : ∀ p : ℤ × ℤ, Snp1 p = c₀ + c₁ * ((p.1 : ℝ) * dx - u * (t₀ + dt)) +
      c₂ * ((p.2 : ℝ) * dy - v * (t₀ + dt)))
    (hslX : ∀ p, slopeX Sn p = c₁ ∧ slopeX Snp1 p = c₁)
    (hslY : ∀ p, slopeY Sn p = c₂ ∧ slopeY Snp1 p = c₂) :
    trapOneStepError2D (CutCellMesh2D.cartesian dx dy) u v dt slopeX slopeY Sn Snp1 (i, j) =
      0 := by
  refine trapOneStepError2D_affine_eq_zero (CutCellMesh2D.cartesian dx dy) u v dt t₀ c₀ c₁ c₂
    slopeX slopeY i j ?_ ?_ ?_ ?_ Sn Snp1 hSn hSnp1 hslX hslY
  · simp [CutCellMesh2D.cellVolume_def, hdx, hdy]
  · simp [CutCellMesh2D.cartesian]
  · simp [CutCellMesh2D.cellVolume_def, CutCellMesh2D.cartesian]; ring
  · simp [CutCellMesh2D.cellVolume_def, CutCellMesh2D.cartesian]; ring

/-! ### 4. 2D Cartesian Cell Averages and Bivariate Quadratic Taylor Expansion -/

/-- Exact 2D Cartesian cell average over
$[i\Delta x - \frac{\Delta x}{2}, i\Delta x + \frac{\Delta x}{2}] \times
[j\Delta y - \frac{\Delta y}{2}, j\Delta y + \frac{\Delta y}{2}]$. -/
noncomputable def cellAvg2D (dx dy : ℝ) (f : ℝ → ℝ → ℝ) (ij : ℤ × ℤ) : ℝ :=
  (dx * dy)⁻¹ *
    ∫ x in ((ij.1 : ℝ) * dx - dx / 2)..((ij.1 : ℝ) * dx + dx / 2),
      ∫ y in ((ij.2 : ℝ) * dy - dy / 2)..((ij.2 : ℝ) * dy + dy / 2), f x y

theorem cellAvg2D_def (dx dy : ℝ) (f : ℝ → ℝ → ℝ) (ij : ℤ × ℤ) :
    cellAvg2D dx dy f ij =
      (dx * dy)⁻¹ *
        ∫ x in ((ij.1 : ℝ) * dx - dx / 2)..((ij.1 : ℝ) * dx + dx / 2),
          ∫ y in ((ij.2 : ℝ) * dy - dy / 2)..((ij.2 : ℝ) * dy + dy / 2), f x y := by rfl

theorem cellAvg2D_const {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0) (c : ℝ) (ij : ℤ × ℤ) :
    cellAvg2D dx dy (fun _ _ ↦ c) ij = c := by
  rw [cellAvg2D_def]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

theorem cellAvg2D_sub (dx dy : ℝ) {f g : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) (ij : ℤ × ℤ) :
    cellAvg2D dx dy (fun x y ↦ f x y - g x y) ij =
      cellAvg2D dx dy f ij - cellAvg2D dx dy g ij := by
  rw [cellAvg2D_def, cellAvg2D_def, cellAvg2D_def, ← mul_sub]
  congr 1
  have hinner : ∀ x : ℝ,
      (∫ y in ((ij.2 : ℝ) * dy - dy / 2)..((ij.2 : ℝ) * dy + dy / 2), (f x y - g x y)) =
        (∫ y in ((ij.2 : ℝ) * dy - dy / 2)..((ij.2 : ℝ) * dy + dy / 2), f x y) -
          (∫ y in ((ij.2 : ℝ) * dy - dy / 2)..((ij.2 : ℝ) * dy + dy / 2), g x y) := fun x ↦ by
    have hfx : Continuous (fun y ↦ f x y) := hf.comp (continuous_const.prodMk continuous_id)
    have hgx : Continuous (fun y ↦ g x y) := hg.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_sub (hfx.intervalIntegrable _ _) (hgx.intervalIntegrable _ _)
  simp_rw [hinner]
  have hcf : Continuous (fun x ↦
      ∫ y in ((ij.2 : ℝ) * dy - dy / 2)..((ij.2 : ℝ) * dy + dy / 2), f x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  have hcg : Continuous (fun x ↦
      ∫ y in ((ij.2 : ℝ) * dy - dy / 2)..((ij.2 : ℝ) * dy + dy / 2), g x y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _
  exact intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)

/-- Uniform $L^\infty$ bound on a 2D Cartesian cell average from a pointwise bound on the cell. -/
theorem abs_cellAvg2D_le {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) {f : ℝ → ℝ → ℝ}
    {ij : ℤ × ℤ} {B : ℝ}
    (hpt : ∀ x ∈ Set.Icc ((ij.1 : ℝ) * dx - dx / 2) ((ij.1 : ℝ) * dx + dx / 2),
      ∀ y ∈ Set.Icc ((ij.2 : ℝ) * dy - dy / 2) ((ij.2 : ℝ) * dy + dy / 2), |f x y| ≤ B) :
    |cellAvg2D dx dy f ij| ≤ B := by
  let ax := (ij.1 : ℝ) * dx - dx / 2
  let bx := (ij.1 : ℝ) * dx + dx / 2
  let ay := (ij.2 : ℝ) * dy - dy / 2
  let by_ := (ij.2 : ℝ) * dy + dy / 2
  have hax : ax ≤ bx := by dsimp [ax, bx]; linarith
  have hay : ay ≤ by_ := by dsimp [ay, by_]; linarith
  rw [cellAvg2D_def, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hdx hdy)), ← Real.norm_eq_abs]
  have hinner : ∀ x ∈ Set.uIoc ax bx,
      ‖∫ y in ay..by_, f x y‖ ≤ B * dy := fun x hx ↦ by
    rw [Set.uIoc_of_le hax] at hx
    have hx_mem : x ∈ Set.Icc ax bx := ⟨le_of_lt hx.1, hx.2⟩
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ay) (b := by_)
      (f := fun y ↦ f x y) (C := B) fun y hy ↦ by
        rw [Set.uIoc_of_le hay] at hy
        rw [Real.norm_eq_abs]
        exact hpt x hx_mem y ⟨le_of_lt hy.1, hy.2⟩
    have hlen : |by_ - ay| = dy := by
      have hsub : by_ - ay = dy := by dsimp [ay, by_]; ring
      rw [hsub, abs_of_pos hdy]
    rwa [hlen] at h1
  have houter := intervalIntegral.norm_integral_le_of_norm_le_const hinner
  have hlenx : |bx - ax| = dx := by
    have hsub : bx - ax = dx := by dsimp [ax, bx]; ring
    rw [hsub, abs_of_pos hdx]
  rw [hlenx] at houter
  calc
    (dx * dy)⁻¹ * ‖∫ x in ax..bx, ∫ y in ay..by_, f x y‖
        ≤ (dx * dy)⁻¹ * (B * dy * dx) :=
          mul_le_mul_of_nonneg_left houter (le_of_lt (inv_pos.2 (mul_pos hdx hdy)))
    _ = B := by
        have hdx0 : dx ≠ 0 := ne_of_gt hdx
        have hdy0 : dy ≠ 0 := ne_of_gt hdy
        field_simp

/-- Bivariate quadratic Taylor polynomial of $s_0 : \mathbb{R}^2 \to \mathbb{R}$ centered at
$(x_0, y_0)$, expressed via the canonical `Mathlib` Fréchet derivatives `fderiv` and
`iteratedFDeriv ℝ 2`. -/
noncomputable def quadTaylorPoly2D (s₀ : ℝ → ℝ → ℝ) (x₀ y₀ x y : ℝ) : ℝ :=
  let f := Function.uncurry s₀
  let p₀ : ℝ × ℝ := (x₀, y₀)
  let ξ := x - x₀
  let η := y - y₀
  s₀ x₀ y₀ + fderiv ℝ f p₀ (1, 0) * ξ + fderiv ℝ f p₀ (0, 1) * η +
    (iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (1, 0)] * ξ ^ 2 +
      2 * iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (0, 1)] * ξ * η +
      iteratedFDeriv ℝ 2 f p₀ ![(0, 1), (0, 1)] * η ^ 2) / 2

theorem quadTaylorPoly2D_def (s₀ : ℝ → ℝ → ℝ) (x₀ y₀ x y : ℝ) :
    quadTaylorPoly2D s₀ x₀ y₀ x y =
      let f := Function.uncurry s₀
      let p₀ : ℝ × ℝ := (x₀, y₀)
      let ξ := x - x₀
      let η := y - y₀
      s₀ x₀ y₀ + fderiv ℝ f p₀ (1, 0) * ξ + fderiv ℝ f p₀ (0, 1) * η +
        (iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (1, 0)] * ξ ^ 2 +
          2 * iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (0, 1)] * ξ * η +
          iteratedFDeriv ℝ 2 f p₀ ![(0, 1), (0, 1)] * η ^ 2) / 2 := by rfl

/-- Pointwise cubic remainder bound for `quadTaylorPoly2D` on any $C^3(\mathbb{R}^2)$ profile with
uniformly bounded third Fréchet derivative $\|D^3 s_0(p)\| \le M_3$:
$|s_0(x, y) - P_2(x, y)| \le \frac{M_3}{6} \|(x - x_0, y - y_0)\|^3$. -/
theorem abs_sub_quadTaylorPoly2D_le {s₀ : ℝ → ℝ → ℝ}
    (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀)) {M₃ : ℝ}
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃)
    (x₀ y₀ x y : ℝ) :
    |s₀ x y - quadTaylorPoly2D s₀ x₀ y₀ x y| ≤
      M₃ / 6 * ‖((x - x₀, y - y₀) : ℝ × ℝ)‖ ^ 3 := by
  let f := Function.uncurry s₀
  let p₀ : ℝ × ℝ := (x₀, y₀)
  let v : ℝ × ℝ := (x - x₀, y - y₀)
  let φ : ℝ → ℝ × ℝ := fun t ↦ p₀ + t • v
  have hφ : ∀ t : ℝ, HasDerivAt φ v t := fun t ↦ by
    have hm : HasDerivAt (fun τ : ℝ ↦ τ • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    have hadd : HasDerivAt φ (0 + (1 : ℝ) • v) t := (hasDerivAt_const t p₀).add hm
    simpa using hadd
  have hf1 : ∀ p, HasFDerivAt f (fderiv ℝ f p) p := fun p ↦
    (hs₀.differentiable (by norm_num) p).hasFDerivAt
  have hcd_df : ContDiff ℝ 2 (fderiv ℝ f) := by
    have h := hs₀.fderiv_right (m := 2) (by norm_num)
    exact h
  have hf2 : ∀ p, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p := fun p ↦
    (hcd_df.differentiable (by norm_num) p).hasFDerivAt
  have hcd_i2 : ContDiff ℝ 1 (iteratedFDeriv ℝ 2 f) := by
    have h := hs₀.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)
    exact h
  have hf3 : ∀ p, HasFDerivAt (iteratedFDeriv ℝ 2 f) (fderiv ℝ (iteratedFDeriv ℝ 2 f) p) p :=
    fun p ↦ (hcd_i2.differentiable (by norm_num) p).hasFDerivAt
  let g₀ : ℝ → ℝ := fun t ↦ f (φ t)
  let g₁ : ℝ → ℝ := fun t ↦ fderiv ℝ f (φ t) v
  let g₂ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 2 f (φ t) ![v, v]
  let g₃ : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 3 f (φ t) ![v, v, v]
  have hg₀ : ∀ t, HasDerivAt g₀ (g₁ t) t := fun t ↦ (hf1 (φ t)).comp_hasDerivAt t (hφ t)
  have hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t := fun t ↦ by
    have hclm : HasFDerivAt (fun p ↦ fderiv ℝ f p v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) (φ t))) (φ t) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (φ t) (hf2 (φ t))
    have hc : HasDerivAt g₁
        (((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) (φ t))) v) t :=
      hclm.comp_hasDerivAt t (hφ t)
    have hval : ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) (φ t))) v =
        g₂ t := by
      simp [g₂, iteratedFDeriv_two_apply]
    rwa [hval] at hc
  have hg₂ : ∀ t, HasDerivAt g₂ (g₃ t) t := fun t ↦ by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝ × ℝ) ℝ ![v, v]
    have hclm : HasFDerivAt (fun p ↦ iteratedFDeriv ℝ 2 f p ![v, v])
        (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) (φ t))) (φ t) :=
      ev.hasFDerivAt.comp (φ t) (hf3 (φ t))
    have hc : HasDerivAt g₂
        ((ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) (φ t))) v) t :=
      hclm.comp_hasDerivAt t (hφ t)
    have hval : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 f) (φ t))) v = g₃ t := by
      rw [show g₃ t = iteratedFDeriv ℝ (2 + 1) f (φ t) ![v, v, v] from rfl,
        iteratedFDeriv_succ_apply_left]
      simp [ev]
    rwa [hval] at hc
  let H : ℝ → ℝ := fun t ↦ g₀ t + (1 - t) * g₁ t + (1 - t) ^ 2 / 2 * g₂ t
  have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H ((1 - t) ^ 2 / 2 * g₃ t) t := fun t _ ↦ by
    have h1mt : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · rfl
      · ring
    have hp2 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) ^ 2 / 2) ((2 * (1 - t) ^ 1 * (-1)) / 2) t :=
      (h1mt.pow 2).div_const 2
    have hsum := ((hg₀ t).add (h1mt.mul (hg₁ t))).add (hp2.mul (hg₂ t))
    convert hsum using 1
    ring
  have hcont3 : Continuous (iteratedFDeriv ℝ 3 f) :=
    hs₀.continuous_iteratedFDeriv (m := 3) (by norm_num)
  have hg₃_cont : Continuous g₃ := by
    have hφ_cont : Continuous φ := by fun_prop
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 ↦ ℝ × ℝ) ℝ ![v, v, v]).continuous).comp
      (hcont3.comp hφ_cont)
  have hint : IntervalIntegrable (fun t ↦ (1 - t) ^ 2 / 2 * g₃ t) volume 0 1 :=
    (Continuous.mul (by fun_prop) hg₃_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint
  have hH1 : H 1 = s₀ x y := by
    have hφ1 : φ 1 = (x, y) := by ext <;> simp [φ, p₀, v]
    simp [H, g₀, hφ1, f]
  have hH0 : H 0 = quadTaylorPoly2D s₀ x₀ y₀ x y := by
    have hφ0 : φ 0 = p₀ := by ext <;> simp [φ, p₀]
    have hv_split : v = (x - x₀) • ((1 : ℝ), (0 : ℝ)) + (y - y₀) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [v]
    have h1 : g₁ 0 = fderiv ℝ f p₀ (1, 0) * (x - x₀) + fderiv ℝ f p₀ (0, 1) * (y - y₀) := by
      dsimp [g₁]
      rw [hφ0, hv_split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hsymm : iteratedFDeriv ℝ 2 f p₀ ![(0, 1), (1, 0)] =
        iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (0, 1)] := by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      exact second_derivative_symmetric hf1 (hf2 p₀) (0, 1) (1, 0)
    have h2 : g₂ 0 = iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (1, 0)] * (x - x₀) ^ 2 +
        2 * iteratedFDeriv ℝ 2 f p₀ ![(1, 0), (0, 1)] * (x - x₀) * (y - y₀) +
        iteratedFDeriv ℝ 2 f p₀ ![(0, 1), (0, 1)] * (y - y₀) ^ 2 := by
      dsimp [g₂]
      rw [hφ0, iteratedFDeriv_two_apply, hv_split]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      have hs : fderiv ℝ (fderiv ℝ f) p₀ (0, 1) (1, 0) =
          fderiv ℝ (fderiv ℝ f) p₀ (1, 0) (0, 1) := by
        simpa [iteratedFDeriv_two_apply] using hsymm
      rw [hs, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have h0 : g₀ 0 = s₀ x₀ y₀ := by simp [g₀, hφ0, f, p₀]
    dsimp [H]
    rw [h0, h1, h2, quadTaylorPoly2D_def]
    ring
  have hsub : s₀ x y - quadTaylorPoly2D s₀ x₀ y₀ x y =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * g₃ t := by linarith
  have hM₃_nonneg : 0 ≤ M₃ := le_trans (norm_nonneg _) (hM₃ p₀)
  rw [hsub, ← Real.norm_eq_abs]
  let bnd : ℝ → ℝ := fun t ↦ (1 - t) ^ 2 / 2 * (M₃ * ‖v‖ ^ 3)
  have hint_bnd : IntervalIntegrable bnd volume 0 1 :=
    (by fun_prop : Continuous bnd).intervalIntegrable 0 1
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 - t) ^ 2 / 2 * g₃ t‖ ≤ bnd t := fun t ht ↦ by
    have hfac : 0 ≤ (1 - t) ^ 2 / 2 := by positivity
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hfac]
    refine mul_le_mul_of_nonneg_left ?_ hfac
    have hop := (iteratedFDeriv ℝ 3 f (φ t)).le_opNorm ![v, v, v]
    have hprod : (∏ i : Fin 3, ‖(![v, v, v] : Fin 3 → ℝ × ℝ) i‖) = ‖v‖ ^ 3 := by
      simp [Fin.prod_univ_three]; ring
    rw [hprod] at hop
    exact le_trans hop (mul_le_mul_of_nonneg_right (hM₃ (φ t)) (by positivity))
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ hpt t ⟨le_of_lt ht.1, ht.2⟩) hint_bnd
  have hbnd_val : (∫ t in (0 : ℝ)..1, bnd t) = M₃ / 6 * ‖v‖ ^ 3 := by
    let B : ℝ → ℝ := fun t ↦ -((1 - t) ^ 3 / 6) * (M₃ * ‖v‖ ^ 3)
    have hB : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt B (bnd t) t := fun t _ ↦ by
      have h1mt : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · rfl
        · ring
      have hp := (((h1mt.pow 3).div_const 6).neg).mul_const (M₃ * ‖v‖ ^ 3)
      convert hp using 1
      dsimp [bnd]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB hint_bnd]
    dsimp [B]; ring
  linarith

/-- Closed-form 2D Cartesian cell average of a bivariate quadratic polynomial
$P(x, y) = c_0 + c_x (x - x_0) + c_y (y - y_0) + \frac{1}{2}(c_{xx}(x - x_0)^2 +
2 c_{xy}(x - x_0)(y - y_0) + c_{yy}(y - y_0)^2)$. -/
theorem cellAvg2D_quadPoly {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (c₀ cx cy cxx cxy cyy x₀ y₀ : ℝ) (i j : ℤ) :
    let mx := (i : ℝ) * dx - x₀
    let my := (j : ℝ) * dy - y₀
    cellAvg2D dx dy
      (fun x y ↦ c₀ + cx * (x - x₀) + cy * (y - y₀) +
        (cxx * (x - x₀) ^ 2 + 2 * cxy * (x - x₀) * (y - y₀) + cyy * (y - y₀) ^ 2) / 2)
      (i, j) =
      c₀ + cx * mx + cy * my +
        (cxx * (mx ^ 2 + dx ^ 2 / 12) + 2 * cxy * mx * my +
          cyy * (my ^ 2 + dy ^ 2 / 12)) / 2 := by
  intro mx my
  let ax := (i : ℝ) * dx - dx / 2
  let bx := (i : ℝ) * dx + dx / 2
  let ay := (j : ℝ) * dy - dy / 2
  let by_ := (j : ℝ) * dy + dy / 2
  have h1d : ∀ (a b z₀ p₀ p₁ p₂ : ℝ),
      (∫ z in a..b, (p₀ + p₁ * (z - z₀) + p₂ * (z - z₀) ^ 2)) =
        p₀ * (b - a) + p₁ / 2 * ((b - z₀) ^ 2 - (a - z₀) ^ 2) +
          p₂ / 3 * ((b - z₀) ^ 3 - (a - z₀) ^ 3) := fun a b z₀ p₀ p₁ p₂ ↦ by
    let F : ℝ → ℝ := fun z ↦ p₀ * (z - z₀) + p₁ / 2 * (z - z₀) ^ 2 + p₂ / 3 * (z - z₀) ^ 3
    have hF : ∀ z ∈ Set.uIcc a b,
        HasDerivAt F (p₀ + p₁ * (z - z₀) + p₂ * (z - z₀) ^ 2) z := fun z _ ↦ by
      have hz : HasDerivAt (fun w ↦ w - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
      have h0 := hz.const_mul p₀
      have h1 := (hz.pow 2).const_mul (p₁ / 2)
      have h2 := (hz.pow 3).const_mul (p₂ / 3)
      convert (h0.add h1).add h2 using 1; ring
    have hint : IntervalIntegrable (fun z ↦ p₀ + p₁ * (z - z₀) + p₂ * (z - z₀) ^ 2) volume a b :=
      (by fun_prop : Continuous _).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    dsimp [F]; ring
  rw [cellAvg2D_def]
  have hinner : ∀ x : ℝ,
      (∫ y in ay..by_, (c₀ + cx * (x - x₀) + cy * (y - y₀) +
        (cxx * (x - x₀) ^ 2 + 2 * cxy * (x - x₀) * (y - y₀) + cyy * (y - y₀) ^ 2) / 2)) =
      (c₀ * dy + cy * dy * my + cyy / 2 * (my ^ 2 + dy ^ 2 / 12) * dy) +
        (cx * dy + cxy * dy * my) * (x - x₀) + (cxx / 2 * dy) * (x - x₀) ^ 2 := fun x ↦ by
    have hrew : (fun y ↦ c₀ + cx * (x - x₀) + cy * (y - y₀) +
        (cxx * (x - x₀) ^ 2 + 2 * cxy * (x - x₀) * (y - y₀) + cyy * (y - y₀) ^ 2) / 2) =
        (fun y ↦ (c₀ + cx * (x - x₀) + cxx / 2 * (x - x₀) ^ 2) +
          (cy + cxy * (x - x₀)) * (y - y₀) + (cyy / 2) * (y - y₀) ^ 2) := by
      ext y; ring
    rw [hrew, h1d ay by_ y₀]
    dsimp [ay, by_, my]
    ring
  change (dx * dy)⁻¹ * ∫ x in ax..bx, ∫ y in ay..by_, _ = _
  simp_rw [hinner]
  rw [h1d ax bx x₀]
  dsimp [ax, bx, mx]
  field_simp
  ring

/-- Cubic remainder bound on 2D Cartesian cell averages for an advected $C^3(\mathbb{R}^2)$
solution $s(t, x, y) = s_0(x - u\tau, y - v\tau)$ compared against the cell average of its
quadratic Taylor polynomial centered at $(x_0, y_0)$. -/
theorem abs_cellAvg2D_sub_quadTaylorPoly2D_le {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {s₀ : ℝ → ℝ → ℝ} (hs₀ : ContDiff ℝ 3 (Function.uncurry s₀)) {M₃ R : ℝ}
    (hM₃ : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ 3 (Function.uncurry s₀) p‖ ≤ M₃)
    (u v τ x₀ y₀ : ℝ) (ij : ℤ × ℤ)
    (hRx : |(ij.1 : ℝ) * dx - u * τ - x₀| + dx / 2 ≤ R)
    (hRy : |(ij.2 : ℝ) * dy - v * τ - y₀| + dy / 2 ≤ R) :
    |cellAvg2D dx dy (fun x y ↦ s₀ (x - u * τ) (y - v * τ)) ij -
      cellAvg2D dx dy (fun x y ↦ quadTaylorPoly2D s₀ x₀ y₀ (x - u * τ) (y - v * τ)) ij| ≤
      M₃ / 6 * R ^ 3 := by
  have hM₃_nonneg : 0 ≤ M₃ := le_trans (norm_nonneg _) (hM₃ (x₀, y₀))
  have hR_nonneg : 0 ≤ R := by linarith [abs_nonneg ((ij.1 : ℝ) * dx - u * τ - x₀)]
  have hcont_s : Continuous (Function.uncurry fun x y ↦ s₀ (x - u * τ) (y - v * τ)) :=
    hs₀.continuous.comp ((continuous_fst.sub continuous_const).prodMk
      (continuous_snd.sub continuous_const))
  have hcont_p : Continuous
      (Function.uncurry fun x y ↦ quadTaylorPoly2D s₀ x₀ y₀ (x - u * τ) (y - v * τ)) := by
    have hfun : (Function.uncurry fun x y ↦ quadTaylorPoly2D s₀ x₀ y₀ (x - u * τ) (y - v * τ)) =
        fun q : ℝ × ℝ ↦ quadTaylorPoly2D s₀ x₀ y₀ (q.1 - u * τ) (q.2 - v * τ) := rfl
    rw [hfun]
    unfold quadTaylorPoly2D
    fun_prop
  rw [← cellAvg2D_sub dx dy hcont_s hcont_p]
  refine abs_cellAvg2D_le hdx hdy ?_
  intro x hx y hy
  have hxn : |x - u * τ - x₀| ≤ R := by
    have h1 : |x - (ij.1 : ℝ) * dx| ≤ dx / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 : x - u * τ - x₀ = (x - (ij.1 : ℝ) * dx) + ((ij.1 : ℝ) * dx - u * τ - x₀) := by ring
    rw [h2]
    linarith [abs_add_le (x - (ij.1 : ℝ) * dx) ((ij.1 : ℝ) * dx - u * τ - x₀)]
  have hyn : |y - v * τ - y₀| ≤ R := by
    have h1 : |y - (ij.2 : ℝ) * dy| ≤ dy / 2 := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h2 : y - v * τ - y₀ = (y - (ij.2 : ℝ) * dy) + ((ij.2 : ℝ) * dy - v * τ - y₀) := by ring
    rw [h2]
    linarith [abs_add_le (y - (ij.2 : ℝ) * dy) ((ij.2 : ℝ) * dy - v * τ - y₀)]
  have hnorm : ‖((x - u * τ - x₀, y - v * τ - y₀) : ℝ × ℝ)‖ ≤ R := by
    rw [Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using hxn) (by simpa [Real.norm_eq_abs] using hyn)
  have hpow : ‖((x - u * τ - x₀, y - v * τ - y₀) : ℝ × ℝ)‖ ^ 3 ≤ R ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 3
  calc
    |s₀ (x - u * τ) (y - v * τ) - quadTaylorPoly2D s₀ x₀ y₀ (x - u * τ) (y - v * τ)|
        ≤ M₃ / 6 * ‖((x - u * τ - x₀, y - v * τ - y₀) : ℝ × ℝ)‖ ^ 3 :=
          abs_sub_quadTaylorPoly2D_le hs₀ hM₃ x₀ y₀ (x - u * τ) (y - v * τ)
    _ ≤ M₃ / 6 * R ^ 3 := by nlinarith

end Papers.arxiv_2310_16101
