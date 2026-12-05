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
public import PaperLib.NumericalAnalysis.FiniteVolume.NonuniformGrid
public import PaperLib.NumericalAnalysis.Approximation.Trapezoidal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Ring.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# 1D Cut-Cell Mesh, Linear Advection, MUSCL-Trap Operators, and Cubic Taylor Cell Averages

Foundational 1D definitions and structural API for `arXiv:2310.16101v1` (*Accuracy analysis for
explicit-implicit finite volume schemes on cut cell meshes* by Sandra May and Fabian Laakmann),
built on canonical `Mathlib`, `TauCeti`, and `NumericalAnalysis.FiniteVolume` carriers:

1. **1D constant-velocity linear advection** (`paper.tex:128-131`):
   classical initial-value problem predicate `IsLinearAdvectionSol1D`, characteristic solution
   `advectionSol1D`, and uniqueness via differentiation along characteristics.
2. **1D single-cut-cell model mesh** (`paper.tex:132-180`):
   cell edges `cutCellLeftEdge` and `cutCellRightEdge`, widths `cutCellWidth`, centers
   `cutCellCenter`, and exact cell averages `cutCellAverage` on `ℤ`, with `α = 1` bridge to
   `NumericalAnalysis.FiniteVolume.cellLeftEdge`.
3. **MUSCL, Trapezoidal, and flux-bounded MUSCL-Trap schemes on `ℤ`** (`paper.tex:197-440`):
   forward, central, and 3-point unweighted least-squares slope reconstructions, numerical fluxes,
   mixed update operator `musclTrapPhi1D`, one-step truncation error `oneStepError1D`, linearity,
   and exact discrete mass conservation across integer cell intervals.
4. **Cubic Taylor expansion and exact cell averages for $C^4$ profiles**:
   `cubicTaylorPoly`, integral-remainder bound `abs_sub_cubicTaylorPoly_le`, closed-form cell
   average `intervalAverage_cubicTaylorPoly`, remainder cell-average bound
   `abs_intervalAverage_sub_cubicTaylorPoly_le`, and uniform derivative bounds for smooth periodic
   profiles `exists_iteratedDeriv_bound_of_periodic`.

## Main declarations

- `Papers.arxiv_2310_16101.IsLinearAdvectionSol1D`, `advectionSol1D`,
  `isLinearAdvectionSol1D_advectionSol1D`, `eq_advectionSol1D_of_isLinearAdvectionSol1D`
- `Papers.arxiv_2310_16101.cutCellLeftEdge`, `cutCellRightEdge`, `cutCellWidth`,
  `cutCellCenter`, `cutCellAverage`
- `Papers.arxiv_2310_16101.forwardSlope1D`, `leastSquaresSlope1D`, `musclFlux1D`,
  `trapFlux1D`, `musclTrapFlux1D`, `musclTrapPhi1D`, `oneStepError1D`,
  `sum_Icc_cutCellWidth_mul_musclTrapPhi1D`
- `Papers.arxiv_2310_16101.cubicTaylorPoly`, `abs_sub_cubicTaylorPoly_le`,
  `intervalAverage_cubicTaylorPoly`, `abs_intervalAverage_sub_cubicTaylorPoly_le`,
  `exists_iteratedDeriv_bound_of_periodic`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - `\label{eq: lin adv}` (L128-131): `IsLinearAdvectionSol1D`, `advectionSol1D`.
  - `\label{Fig: 1d model problem}` (L132-180): `cutCellLeftEdge`, `cutCellRightEdge`,
    `cutCellWidth`, `cutCellCenter`, `cutCellAverage`.
  - `\label{eq: MUSCL 1d}` (L197-205): `musclFlux1D`.
  - `\label{eq: Trap 1d}` (L209-215): `trapFlux1D`.
  - `\label{eq: mixed scheme in 1d}` (L387-420): `leastSquaresSlope1D`, `musclTrapFlux1D`,
    `sum_Icc_cutCellWidth_mul_musclTrapPhi1D`.
  - `\label{eq: def Phi}`, `\label{eq: 1 step error}` (L431-440): `musclTrapPhi1D`,
    `oneStepError1D`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

open NumericalAnalysis.FiniteVolume MeasureTheory

/-! ### 1. 1D Linear Advection Initial-Value Problem -/

/-- Classical initial-value problem for the 1D constant-velocity linear advection equation
$s_t(t, x) + u\,s_x(t, x) = 0$ with initial data $s(t_0, x) = s_0(x)$. -/
def IsLinearAdvectionSol1D (u t₀ : ℝ) (s₀ : ℝ → ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, s t₀ x = s₀ x) ∧
    ∀ t x : ℝ, ∃ st sx : ℝ,
      HasDerivAt (fun τ ↦ s τ x) st t ∧
      HasDerivAt (fun y ↦ s t y) sx x ∧
      st + u * sx = 0

@[simp, grind =]
theorem isLinearAdvectionSol1D_iff (u t₀ : ℝ) (s₀ : ℝ → ℝ) (s : ℝ → ℝ → ℝ) :
    IsLinearAdvectionSol1D u t₀ s₀ s ↔
      (∀ x : ℝ, s t₀ x = s₀ x) ∧
        ∀ t x : ℝ, ∃ st sx : ℝ,
          HasDerivAt (fun τ ↦ s τ x) st t ∧
          HasDerivAt (fun y ↦ s t y) sx x ∧
          st + u * sx = 0 := by rfl

/-- Exact traveling-wave solution $s(t, x) = s_0(x - u(t - t_0))$ of the 1D linear advection
equation $s_t + u\,s_x = 0$ with initial profile $s_0$ at time $t_0$. -/
def advectionSol1D (u t₀ : ℝ) (s₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  s₀ (x - u * (t - t₀))

theorem advectionSol1D_def (u t₀ : ℝ) (s₀ : ℝ → ℝ) :
    advectionSol1D u t₀ s₀ = fun t x ↦ s₀ (x - u * (t - t₀)) := by rfl

@[simp, grind =]
theorem advectionSol1D_apply (u t₀ : ℝ) (s₀ : ℝ → ℝ) (t x : ℝ) :
    advectionSol1D u t₀ s₀ t x = s₀ (x - u * (t - t₀)) := by rfl

theorem advectionSol1D_init (u t₀ : ℝ) (s₀ : ℝ → ℝ) (x : ℝ) :
    advectionSol1D u t₀ s₀ t₀ x = s₀ x := by
  simp [advectionSol1D]

/-- For any differentiable initial profile $s_0 : \mathbb{R} \to \mathbb{R}$, the traveling wave
`advectionSol1D u t₀ s₀` solves the 1D linear advection initial-value problem. -/
theorem isLinearAdvectionSol1D_advectionSol1D (u t₀ : ℝ) {s₀ : ℝ → ℝ}
    (hs₀ : Differentiable ℝ s₀) :
    IsLinearAdvectionSol1D u t₀ s₀ (advectionSol1D u t₀ s₀) := by
  rw [isLinearAdvectionSol1D_iff]
  refine ⟨fun x ↦ advectionSol1D_init u t₀ s₀ x, fun t x ↦ ?_⟩
  let z := x - u * (t - t₀)
  have hd : HasDerivAt s₀ (deriv s₀ z) z := (hs₀ z).hasDerivAt
  refine ⟨deriv s₀ z * (-u), deriv s₀ z, ?_, ?_, by ring⟩
  · have hsub : HasDerivAt (fun τ ↦ τ - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have hmul : HasDerivAt (fun τ ↦ u * (τ - t₀)) (u * 1) t := hsub.const_mul u
    have hinner : HasDerivAt (fun τ ↦ x - u * (τ - t₀)) (0 - u * 1) t :=
      (hasDerivAt_const t x).sub hmul
    have hinner' : HasDerivAt (fun τ ↦ x - u * (τ - t₀)) (-u) t := by
      convert hinner using 1; ring
    exact hd.comp t hinner'
  · have hinner : HasDerivAt (fun y ↦ y - u * (t - t₀)) 1 x :=
      (hasDerivAt_id x).sub_const (u * (t - t₀))
    have hcomp := hd.comp x hinner
    convert hcomp using 1
    · ext y; simp [advectionSol1D]
    · ring

/-- Method of characteristics uniqueness: any Fréchet-differentiable function on
$\mathbb{R} \times \mathbb{R}$ solving $s_t + u\,s_x = 0$ with $s(t_0, \cdot) = s_0$ coincides
everywhere with `advectionSol1D u t₀ s₀`. -/
theorem eq_advectionSol1D_of_isLinearAdvectionSol1D {u t₀ : ℝ} {s₀ : ℝ → ℝ}
    {s : ℝ → ℝ → ℝ} (hdiff : Differentiable ℝ (fun p : ℝ × ℝ ↦ s p.1 p.2))
    (hsol : IsLinearAdvectionSol1D u t₀ s₀ s) (t x : ℝ) :
    s t x = advectionSol1D u t₀ s₀ t x := by
  rcases hsol with ⟨hinit, hpde⟩
  let z := x - u * (t - t₀)
  let g : ℝ → ℝ := fun τ ↦ s τ (z + u * (τ - t₀))
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g 0 τ := fun τ ↦ by
    let p : ℝ × ℝ := (τ, z + u * (τ - t₀))
    let F : ℝ × ℝ → ℝ := fun q ↦ s q.1 q.2
    let L := fderiv ℝ F p
    have hF : HasFDerivAt F L p := (hdiff p).hasFDerivAt
    have h_st : HasDerivAt (fun τ' ↦ s τ' p.2) (L (1, 0)) τ := by
      have hc : HasDerivAt (fun τ' : ℝ ↦ (τ', p.2)) (1, 0) τ :=
        (hasDerivAt_id τ).prodMk (hasDerivAt_const τ p.2)
      exact hF.comp_hasDerivAt τ hc
    have h_sx : HasDerivAt (fun y ↦ s τ y) (L (0, 1)) p.2 := by
      have hc : HasDerivAt (fun y : ℝ ↦ (τ, y)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 τ).prodMk (hasDerivAt_id p.2)
      exact hF.comp_hasDerivAt p.2 hc
    rcases hpde τ p.2 with ⟨st, sx, hst', hsx', hrel⟩
    have hst_eq : L (1, 0) = st := h_st.unique hst'
    have hsx_eq : L (0, 1) = sx := h_sx.unique hsx'
    have hcurve : HasDerivAt (fun τ' : ℝ ↦ (τ', z + u * (τ' - t₀))) (1, u) τ := by
      have hsub : HasDerivAt (fun τ' ↦ τ' - t₀) 1 τ := (hasDerivAt_id τ).sub_const t₀
      have hmul : HasDerivAt (fun τ' ↦ u * (τ' - t₀)) (u * 1) τ := hsub.const_mul u
      have hu_part : HasDerivAt (fun τ' : ℝ ↦ z + u * (τ' - t₀)) u τ := by
        convert (hasDerivAt_const τ z).add hmul using 1; ring
      exact (hasDerivAt_id τ).prodMk hu_part
    have hcomp : HasDerivAt g (L (1, u)) τ := by
      change HasDerivAt (F ∘ fun τ' ↦ (τ', z + u * (τ' - t₀))) (L (1, u)) τ
      exact hF.comp_hasDerivAt τ hcurve
    have hL_eq : L (1, u) = 0 := by
      have hsplit : ((1 : ℝ), u) = (1, (0 : ℝ)) + u • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hsplit, map_add, map_smul, smul_eq_mul, hst_eq, hsx_eq, hrel]
    exact hL_eq ▸ hcomp
  have hg_const : g t = g t₀ := is_const_of_deriv_eq_zero
    (fun τ ↦ (hg_deriv τ).differentiableAt) (fun τ ↦ (hg_deriv τ).deriv) t t₀
  have hxt : z + u * (t - t₀) = x := by dsimp [z]; ring
  calc
    s t x = g t := by simp [g, hxt]
    _ = g t₀ := hg_const
    _ = s t₀ z := by simp [g]
    _ = s₀ z := hinit z
    _ = advectionSol1D u t₀ s₀ t x := rfl

/-! ### 2. 1D Single-Cut-Cell Model Mesh (`Fig: 1d model problem`) -/

/-- Left cell interface $x_{i-1/2}$ of cell $i \in \mathbb{Z}$ on the 1D single-cut-cell mesh with
background cell width $h$ and cut cell $0 = [0, \alpha h]$ of volume fraction $\alpha$. -/
def cutCellLeftEdge (α h : ℝ) (i : ℤ) : ℝ :=
  if i ≤ 0 then (i : ℝ) * h else (α + (i : ℝ) - 1) * h

/-- Right cell interface $x_{i+1/2} = x_{(i+1)-1/2}$ of cell $i \in \mathbb{Z}$ on the 1D
single-cut-cell mesh. -/
def cutCellRightEdge (α h : ℝ) (i : ℤ) : ℝ :=
  cutCellLeftEdge α h (i + 1)

/-- Cell width $h_i$ on the 1D single-cut-cell mesh: $\alpha h$ for $i = 0$ and $h$ otherwise. -/
def cutCellWidth (α h : ℝ) (i : ℤ) : ℝ :=
  if i = 0 then α * h else h

/-- Cell midpoint $x_i = \frac{1}{2}(x_{i-1/2} + x_{i+1/2})$ on the 1D single-cut-cell mesh. -/
noncomputable def cutCellCenter (α h : ℝ) (i : ℤ) : ℝ :=
  (cutCellLeftEdge α h i + cutCellRightEdge α h i) / 2

/-- Exact cell average $\bar{f}_i = \frac{1}{h_i}\int_{x_{i-1/2}}^{x_{i+1/2}} f(x)\,dx$ on cell $i$
of the 1D single-cut-cell mesh. -/
noncomputable def cutCellAverage (α h : ℝ) (f : ℝ → ℝ) (i : ℤ) : ℝ :=
  (cutCellWidth α h i)⁻¹ * ∫ x in cutCellLeftEdge α h i..cutCellRightEdge α h i, f x

theorem cutCellLeftEdge_def (α h : ℝ) (i : ℤ) :
    cutCellLeftEdge α h i = if i ≤ 0 then (i : ℝ) * h else (α + (i : ℝ) - 1) * h := by rfl

theorem cutCellRightEdge_def (α h : ℝ) (i : ℤ) :
    cutCellRightEdge α h i = cutCellLeftEdge α h (i + 1) := by rfl

theorem cutCellWidth_def (α h : ℝ) (i : ℤ) :
    cutCellWidth α h i = if i = 0 then α * h else h := by rfl

theorem cutCellCenter_def (α h : ℝ) (i : ℤ) :
    cutCellCenter α h i = (cutCellLeftEdge α h i + cutCellRightEdge α h i) / 2 := by rfl

theorem cutCellAverage_def (α h : ℝ) (f : ℝ → ℝ) (i : ℤ) :
    cutCellAverage α h f i =
      (cutCellWidth α h i)⁻¹ * ∫ x in cutCellLeftEdge α h i..cutCellRightEdge α h i, f x := by rfl

@[simp]
theorem cutCellWidth_zero (α h : ℝ) : cutCellWidth α h 0 = α * h := by simp [cutCellWidth]

@[simp]
theorem cutCellWidth_of_ne_zero (α h : ℝ) {i : ℤ} (hi : i ≠ 0) :
    cutCellWidth α h i = h := by simp [cutCellWidth, hi]

@[simp, grind =]
theorem cutCellRightEdge_sub_cutCellLeftEdge (α h : ℝ) (i : ℤ) :
    cutCellRightEdge α h i - cutCellLeftEdge α h i = cutCellWidth α h i := by
  rw [cutCellRightEdge_def, cutCellLeftEdge_def, cutCellLeftEdge_def, cutCellWidth_def]
  by_cases hi0 : i = 0
  · subst hi0; norm_num
  · by_cases hi_neg : i < 0
    · have hle1 : i + 1 ≤ 0 := by omega
      have hle0 : i ≤ 0 := by omega
      simp [hi0, hle1, hle0]; ring
    · have hgt0 : ¬ i ≤ 0 := by omega
      have hgt1 : ¬ i + 1 ≤ 0 := by omega
      simp [hi0, hgt0, hgt1]; ring

theorem cutCellWidth_pos {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (i : ℤ) :
    0 < cutCellWidth α h i := by
  by_cases hi : i = 0
  · subst hi; simp [mul_pos hα hh]
  · simp [hi, hh]

/-- At volume fraction $\alpha = 1$, `cutCellLeftEdge` coincides with the shifted uniform finite
volume grid `NumericalAnalysis.FiniteVolume.cellLeftEdge h i + h / 2`. -/
theorem cutCellLeftEdge_one_eq_cellLeftEdge (h : ℝ) (i : ℤ) :
    cutCellLeftEdge 1 h i = cellLeftEdge h i + h / 2 := by
  rw [cutCellLeftEdge_def, cellLeftEdge_def]
  split_ifs <;> ring

/-- At volume fraction $\alpha = 1$, `cutCellWidth` equals the uniform mesh width $h$ on all
cells. -/
@[simp]
theorem cutCellWidth_one (h : ℝ) (i : ℤ) : cutCellWidth 1 h i = h := by
  by_cases hi : i = 0 <;> simp [cutCellWidth, hi]

/-- Bridge connecting `cutCellWidth α h i` to the canonical `PaperLib` single-small-cell width
`NumericalAnalysis.FiniteVolume.singleSmallCellWidth h α 0 i`. -/
theorem cutCellWidth_eq_singleSmallCellWidth (α h : ℝ) (i : ℤ) :
    cutCellWidth α h i = singleSmallCellWidth h α 0 i := by
  rw [cutCellWidth_def, singleSmallCellWidth_def]

/-- Distance between adjacent cell centers on the 1D single-cut-cell mesh: $\frac{1 + \alpha}{2} h$
adjacent to cut cell $0$ (for $i = -1$ or $i = 0$) and $h$ everywhere else. -/
theorem cutCellCenter_succ_sub (α h : ℝ) (i : ℤ) :
    cutCellCenter α h (i + 1) - cutCellCenter α h i =
      if i = -1 ∨ i = 0 then (1 + α) / 2 * h else h := by
  have h1 := cutCellRightEdge_sub_cutCellLeftEdge α h i
  have h2 := cutCellRightEdge_sub_cutCellLeftEdge α h (i + 1)
  rw [cutCellRightEdge_def] at h1 h2
  have hmid : cutCellCenter α h (i + 1) - cutCellCenter α h i =
      (cutCellWidth α h i + cutCellWidth α h (i + 1)) / 2 := by
    rw [cutCellCenter_def, cutCellCenter_def, cutCellRightEdge_def, cutCellRightEdge_def]
    linarith
  rw [hmid]
  by_cases hm1 : i = -1
  · subst hm1; simp [cutCellWidth]; ring
  · by_cases h0 : i = 0
    · subst h0; simp [cutCellWidth]; ring
    · have h1_ne : i + 1 ≠ 0 := by omega
      simp [cutCellWidth, hm1, h0, h1_ne]

theorem cutCellAverage_add (α h : ℝ) {f g : ℝ → ℝ} (i : ℤ)
    (hf : IntervalIntegrable f volume (cutCellLeftEdge α h i) (cutCellRightEdge α h i))
    (hg : IntervalIntegrable g volume (cutCellLeftEdge α h i) (cutCellRightEdge α h i)) :
    cutCellAverage α h (fun x ↦ f x + g x) i =
      cutCellAverage α h f i + cutCellAverage α h g i := by
  rw [cutCellAverage_def, cutCellAverage_def, cutCellAverage_def,
    intervalIntegral.integral_add hf hg, mul_add]

theorem cutCellAverage_smul (α h c : ℝ) (f : ℝ → ℝ) (i : ℤ) :
    cutCellAverage α h (fun x ↦ c * f x) i = c * cutCellAverage α h f i := by
  rw [cutCellAverage_def, cutCellAverage_def, intervalIntegral.integral_const_mul]
  ring

theorem cutCellAverage_const {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (c : ℝ) (i : ℤ) :
    cutCellAverage α h (fun _ ↦ c) i = c := by
  have hw : cutCellWidth α h i ≠ 0 := ne_of_gt (cutCellWidth_pos hα hh i)
  rw [cutCellAverage_def, intervalIntegral.integral_const, smul_eq_mul,
    cutCellRightEdge_sub_cutCellLeftEdge, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-! ### 3. 1D Slope Reconstructions and MUSCL-Trap Scheme on `ℤ` -/

/-- Unlimited forward difference slope $\frac{S_{i+1} - S_i}{x_{i+1} - x_i}$ on the 1D
single-cut-cell mesh (`paper.tex:818`). -/
noncomputable def forwardSlope1D (α h : ℝ) (S : ℤ → ℝ) (i : ℤ) : ℝ :=
  (S (i + 1) - S i) / (cutCellCenter α h (i + 1) - cutCellCenter α h i)

theorem forwardSlope1D_def (α h : ℝ) (S : ℤ → ℝ) (i : ℤ) :
    forwardSlope1D α h S i =
      (S (i + 1) - S i) / (cutCellCenter α h (i + 1) - cutCellCenter α h i) := by rfl

@[simp]
theorem forwardSlope1D_add (α h : ℝ) (U V : ℤ → ℝ) (i : ℤ) :
    forwardSlope1D α h (U + V) i = forwardSlope1D α h U i + forwardSlope1D α h V i := by
  simp only [forwardSlope1D, Pi.add_apply]; ring

@[simp]
theorem forwardSlope1D_smul (α h c : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    forwardSlope1D α h (c • U) i = c * forwardSlope1D α h U i := by
  simp only [forwardSlope1D, Pi.smul_apply, smul_eq_mul]; ring

/-- On cells away from $-1$ and $0$, `forwardSlope1D` coincides with the canonical uniform
`NumericalAnalysis.FiniteVolume.forwardDiff h`. -/
theorem forwardSlope1D_eq_forwardDiff (α h : ℝ) (S : ℤ → ℝ) {i : ℤ}
    (hm1 : i ≠ -1) (h0 : i ≠ 0) :
    forwardSlope1D α h S i = forwardDiff h S i := by
  rw [forwardSlope1D_def, cutCellCenter_succ_sub]
  simp only [hm1, h0, or_self, ↓reduceIte]
  rw [forwardDiff_def, smul_eq_mul, div_eq_inv_mul]

/-- Unweighted 3-point least-squares slope reconstruction on the 1D single-cut-cell mesh
(`paper.tex:414-419`), minimizing $(S_i + \sigma(x_{i-1} - x_i) - S_{i-1})^2 +
(S_i + \sigma(x_{i+1} - x_i) - S_{i+1})^2$ over $\sigma \in \mathbb{R}$. -/
noncomputable def leastSquaresSlope1D (α h : ℝ) (S : ℤ → ℝ) (i : ℤ) : ℝ :=
  let dxR := cutCellCenter α h (i + 1) - cutCellCenter α h i
  let dxL := cutCellCenter α h (i - 1) - cutCellCenter α h i
  (dxR * (S (i + 1) - S i) + dxL * (S (i - 1) - S i)) / (dxR ^ 2 + dxL ^ 2)

theorem leastSquaresSlope1D_def (α h : ℝ) (S : ℤ → ℝ) (i : ℤ) :
    leastSquaresSlope1D α h S i =
      let dxR := cutCellCenter α h (i + 1) - cutCellCenter α h i
      let dxL := cutCellCenter α h (i - 1) - cutCellCenter α h i
      (dxR * (S (i + 1) - S i) + dxL * (S (i - 1) - S i)) / (dxR ^ 2 + dxL ^ 2) := by rfl

@[simp]
theorem leastSquaresSlope1D_add (α h : ℝ) (U V : ℤ → ℝ) (i : ℤ) :
    leastSquaresSlope1D α h (U + V) i =
      leastSquaresSlope1D α h U i + leastSquaresSlope1D α h V i := by
  simp only [leastSquaresSlope1D, Pi.add_apply]; ring

@[simp]
theorem leastSquaresSlope1D_smul (α h c : ℝ) (U : ℤ → ℝ) (i : ℤ) :
    leastSquaresSlope1D α h (c • U) i = c * leastSquaresSlope1D α h U i := by
  simp only [leastSquaresSlope1D, Pi.smul_apply, smul_eq_mul]; ring

/-- On cells $|i| \ge 2$ (`i ∉ {-1, 0, 1}`) with $h \neq 0$, the 3-point least-squares slope
reduces identically to the canonical central difference
`NumericalAnalysis.FiniteVolume.centralDiff` (`paper.tex:413-419`). -/
theorem leastSquaresSlope1D_eq_centralDiff (α : ℝ) {h : ℝ} (hh : h ≠ 0) (S : ℤ → ℝ) {i : ℤ}
    (hm1 : i ≠ -1) (h0 : i ≠ 0) (hp1 : i ≠ 1) :
    leastSquaresSlope1D α h S i = centralDiff h S i := by
  have hdR : cutCellCenter α h (i + 1) - cutCellCenter α h i = h := by
    rw [cutCellCenter_succ_sub]
    simp [hm1, h0]
  have hdL : cutCellCenter α h (i - 1) - cutCellCenter α h i = -h := by
    have hprev : cutCellCenter α h i - cutCellCenter α h (i - 1) = h := by
      have key := cutCellCenter_succ_sub α h (i - 1)
      have hne1 : i - 1 ≠ -1 := by omega
      have hne0 : i - 1 ≠ 0 := by omega
      simp only [hne1, hne0, or_self, ↓reduceIte] at key
      simpa [sub_add_cancel] using key
    linarith
  rw [leastSquaresSlope1D_def, centralDiff_def, smul_eq_mul]
  dsimp only
  rw [hdR, hdL]
  field_simp
  ring

/-- The least-squares slope $\sigma^* = \text{leastSquaresSlope1D }\alpha\,h\,S\,i$ uniquely
minimizes the two-neighbor squared reconstruction residual on cell $i$. -/
theorem leastSquaresSlope1D_minimizes {α h : ℝ} (hα : 0 < α) (hh : 0 < h) (S : ℤ → ℝ)
    (i : ℤ) (σ : ℝ) :
    let dxR := cutCellCenter α h (i + 1) - cutCellCenter α h i
    let dxL := cutCellCenter α h (i - 1) - cutCellCenter α h i
    let σ₀ := leastSquaresSlope1D α h S i
    (S i + σ₀ * dxR - S (i + 1)) ^ 2 + (S i + σ₀ * dxL - S (i - 1)) ^ 2 ≤
      (S i + σ * dxR - S (i + 1)) ^ 2 + (S i + σ * dxL - S (i - 1)) ^ 2 := by
  dsimp only
  generalize hdxR : cutCellCenter α h (i + 1) - cutCellCenter α h i = dxR
  generalize hdxL : cutCellCenter α h (i - 1) - cutCellCenter α h i = dxL
  have hdxR_pos : 0 < dxR := by
    rw [← hdxR, cutCellCenter_succ_sub]
    split_ifs <;> nlinarith
  have hden : 0 < dxR ^ 2 + dxL ^ 2 := by positivity
  have hne : dxR ^ 2 + dxL ^ 2 ≠ 0 := ne_of_gt hden
  have hσ₀ : leastSquaresSlope1D α h S i =
      (dxR * (S (i + 1) - S i) + dxL * (S (i - 1) - S i)) / (dxR ^ 2 + dxL ^ 2) := by
    rw [leastSquaresSlope1D_def]
    dsimp only
    rw [hdxR, hdxL]
  rw [hσ₀]
  have hdiff :
      ((S i + σ * dxR - S (i + 1)) ^ 2 + (S i + σ * dxL - S (i - 1)) ^ 2) -
        ((S i + (dxR * (S (i + 1) - S i) + dxL * (S (i - 1) - S i)) / (dxR ^ 2 + dxL ^ 2) * dxR -
          S (i + 1)) ^ 2 +
        (S i + (dxR * (S (i + 1) - S i) + dxL * (S (i - 1) - S i)) / (dxR ^ 2 + dxL ^ 2) * dxL -
          S (i - 1)) ^ 2) =
        (dxR ^ 2 + dxL ^ 2) *
          (σ - (dxR * (S (i + 1) - S i) + dxL * (S (i - 1) - S i)) / (dxR ^ 2 + dxL ^ 2)) ^ 2 := by
    field_simp
    ring
  nlinarith

/-- Explicit 1D MUSCL flux $F_{i+1/2}^{n+1/2, M} = u\bigl(S_i^n + (1 - \lambda) S_{i, x}^n
\frac{h_i}{2}\bigr)$ (`paper.tex:200`). -/
noncomputable def musclFlux1D (u lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) : ℝ :=
  u * (Sn i + (1 - lam) * slope Sn i * (cutCellWidth α h i / 2))

/-- Implicit 1D Trapezoidal flux $F_{i+1/2}^{n+1/2, T} = \frac{u}{2}\bigl(S_i^n + S_{i, x}^n
\frac{h_i}{2} + S_i^{n+1} + S_{i, x}^{n+1} \frac{h_i}{2}\bigr)$ (`paper.tex:212`). -/
noncomputable def trapFlux1D (u α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  (u / 2) * (Sn i + slope Sn i * (cutCellWidth α h i / 2) +
    Snp1 i + slope Snp1 i * (cutCellWidth α h i / 2))

/-- Flux-bounded numerical flux $F_{i+1/2}^{n+1/2, X}$ of MUSCL-Trap (`paper.tex:397-412`):
implicit Trapezoidal flux on cut-cell interfaces
$i \in \{-1, 0\}$ (edges $-1/2$ and $+1/2$) and explicit MUSCL flux on all other interfaces. -/
noncomputable def musclTrapFlux1D (u lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = -1 ∨ i = 0 then trapFlux1D u α h slope Sn Snp1 i
  else musclFlux1D u lam α h slope Sn i

/-- Mixed MUSCL-Trap spatial-temporal update operator
$\Phi(S^n, S^{n+1})_i = S_i^n - \frac{\Delta t}{h_i}\bigl(F_{i+1/2}^X - F_{i-1/2}^X\bigr)$
(`paper.tex:432-435`). -/
noncomputable def musclTrapPhi1D (u dt lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  Sn i - (dt / cutCellWidth α h i) *
    (musclTrapFlux1D u lam α h slope Sn Snp1 i -
      musclTrapFlux1D u lam α h slope Sn Snp1 (i - 1))

/-- One-step truncation error $L(\bar{s}^n, \bar{s}^{n+1})_i = \Phi(\bar{s}^n, \bar{s}^{n+1})_i -
\bar{s}_i^{n+1}$ (`paper.tex:438-440`). -/
noncomputable def oneStepError1D (u dt lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  musclTrapPhi1D u dt lam α h slope Sn Snp1 i - Snp1 i

theorem musclFlux1D_def (u lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ) (Sn : ℤ → ℝ) (i : ℤ) :
    musclFlux1D u lam α h slope Sn i =
      u * (Sn i + (1 - lam) * slope Sn i * (cutCellWidth α h i / 2)) := by rfl

theorem trapFlux1D_def (u α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ) (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    trapFlux1D u α h slope Sn Snp1 i =
      (u / 2) * (Sn i + slope Sn i * (cutCellWidth α h i / 2) +
        Snp1 i + slope Snp1 i * (cutCellWidth α h i / 2)) := by rfl

theorem musclTrapFlux1D_def (u lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    musclTrapFlux1D u lam α h slope Sn Snp1 i =
      if i = -1 ∨ i = 0 then trapFlux1D u α h slope Sn Snp1 i
      else musclFlux1D u lam α h slope Sn i := by rfl

theorem musclTrapPhi1D_def (u dt lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    musclTrapPhi1D u dt lam α h slope Sn Snp1 i =
      Sn i - (dt / cutCellWidth α h i) *
        (musclTrapFlux1D u lam α h slope Sn Snp1 i -
          musclTrapFlux1D u lam α h slope Sn Snp1 (i - 1)) := by rfl

theorem oneStepError1D_def (u dt lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    oneStepError1D u dt lam α h slope Sn Snp1 i =
      musclTrapPhi1D u dt lam α h slope Sn Snp1 i - Snp1 i := by rfl

/-- Bridge connecting `musclTrapPhi1D` to the canonical `PaperLib` non-uniform finite volume
conservative update `NumericalAnalysis.FiniteVolume.nonuniformUpdate`. -/
theorem musclTrapPhi1D_eq_nonuniformUpdate (u dt lam α h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    musclTrapPhi1D u dt lam α h slope Sn Snp1 i =
      nonuniformUpdate dt (cutCellWidth α h) Sn
        (musclTrapFlux1D u lam α h slope Sn Snp1) i := by
  rw [musclTrapPhi1D_def, nonuniformUpdate_def, smul_eq_mul]

/-- Linearity of `musclTrapPhi1D` whenever the slope operator is additive (`paper.tex:845-851`). -/
theorem musclTrapPhi1D_add (u dt lam α h : ℝ) {slope : (ℤ → ℝ) → ℤ → ℝ}
    (hslope : ∀ U V i, slope (U + V) i = slope U i + slope V i)
    (U₁ U₂ V₁ V₂ : ℤ → ℝ) (i : ℤ) :
    musclTrapPhi1D u dt lam α h slope (U₁ + U₂) (V₁ + V₂) i =
      musclTrapPhi1D u dt lam α h slope U₁ V₁ i +
        musclTrapPhi1D u dt lam α h slope U₂ V₂ i := by
  have hF : ∀ j : ℤ,
      musclTrapFlux1D u lam α h slope (U₁ + U₂) (V₁ + V₂) j =
        musclTrapFlux1D u lam α h slope U₁ V₁ j +
          musclTrapFlux1D u lam α h slope U₂ V₂ j := fun j ↦ by
    rw [musclTrapFlux1D_def, musclTrapFlux1D_def, musclTrapFlux1D_def]
    split_ifs
    · simp only [trapFlux1D_def, Pi.add_apply, hslope]; ring
    · simp only [musclFlux1D_def, Pi.add_apply, hslope]; ring
  rw [musclTrapPhi1D_def, musclTrapPhi1D_def, musclTrapPhi1D_def, hF i, hF (i - 1)]
  simp only [Pi.add_apply]
  ring

/-- Linearity of `oneStepError1D` whenever the slope operator is additive (`paper.tex:892`). -/
theorem oneStepError1D_add (u dt lam α h : ℝ) {slope : (ℤ → ℝ) → ℤ → ℝ}
    (hslope : ∀ U V i, slope (U + V) i = slope U i + slope V i)
    (U₁ U₂ V₁ V₂ : ℤ → ℝ) (i : ℤ) :
    oneStepError1D u dt lam α h slope (U₁ + U₂) (V₁ + V₂) i =
      oneStepError1D u dt lam α h slope U₁ V₁ i +
        oneStepError1D u dt lam α h slope U₂ V₂ i := by
  rw [oneStepError1D_def, oneStepError1D_def, oneStepError1D_def,
    musclTrapPhi1D_add u dt lam α h hslope U₁ U₂ V₁ V₂ i]
  simp only [Pi.add_apply]
  ring

/-- Exact discrete mass conservation of flux-bounded `musclTrapPhi1D` across any integer cell
interval $[i_{\min}, i_{\max}]$ (`paper.tex:382-389`): cell-width-weighted mass changes telescope
solely to boundary fluxes, reusing `NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int`. -/
theorem sum_Icc_cutCellWidth_mul_musclTrapPhi1D {α h : ℝ} (hα : 0 < α) (hh : 0 < h)
    (u dt lam : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ) (Sn Snp1 : ℤ → ℝ) {iMin iMax : ℤ}
    (hle : iMin ≤ iMax) :
    (∑ i ∈ Finset.Icc iMin iMax,
        cutCellWidth α h i * musclTrapPhi1D u dt lam α h slope Sn Snp1 i) =
      (∑ i ∈ Finset.Icc iMin iMax, cutCellWidth α h i * Sn i) -
        dt * (musclTrapFlux1D u lam α h slope Sn Snp1 iMax -
          musclTrapFlux1D u lam α h slope Sn Snp1 (iMin - 1)) := by
  have hpoint : ∀ i : ℤ,
      cutCellWidth α h i * musclTrapPhi1D u dt lam α h slope Sn Snp1 i =
        cutCellWidth α h i * Sn i -
          dt * (musclTrapFlux1D u lam α h slope Sn Snp1 i -
            musclTrapFlux1D u lam α h slope Sn Snp1 (i - 1)) := fun i ↦ by
    have hw : cutCellWidth α h i ≠ 0 := ne_of_gt (cutCellWidth_pos hα hh i)
    rw [musclTrapPhi1D_def]
    field_simp
  simp_rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_Icc_sub_pred_int (musclTrapFlux1D u lam α h slope Sn Snp1) hle]

/-! ### 4. Cubic Taylor Polynomial and Exact Cell-Average Remainder Bounds -/

/-- Third-degree Taylor polynomial of $f : \mathbb{R} \to \mathbb{R}$ centered at $z_0$:
$f(z_0) + f'(z_0)(z - z_0) + \frac{1}{2}f''(z_0)(z - z_0)^2 + \frac{1}{6}f^{(3)}(z_0)(z - z_0)^3$.
-/
noncomputable def cubicTaylorPoly (f : ℝ → ℝ) (z₀ z : ℝ) : ℝ :=
  f z₀ + iteratedDeriv 1 f z₀ * (z - z₀) +
    iteratedDeriv 2 f z₀ / 2 * (z - z₀) ^ 2 +
    iteratedDeriv 3 f z₀ / 6 * (z - z₀) ^ 3

theorem cubicTaylorPoly_def (f : ℝ → ℝ) (z₀ z : ℝ) :
    cubicTaylorPoly f z₀ z =
      f z₀ + iteratedDeriv 1 f z₀ * (z - z₀) +
        iteratedDeriv 2 f z₀ / 2 * (z - z₀) ^ 2 +
        iteratedDeriv 3 f z₀ / 6 * (z - z₀) ^ 3 := by rfl

/-- Exact integral remainder for `cubicTaylorPoly` on $C^4(\mathbb{R})$ functions via telescopic
integration by parts along $t \in [0, 1]$. -/
theorem sub_cubicTaylorPoly_eq_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (z₀ z : ℝ) :
    f z - cubicTaylorPoly f z₀ z =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 3 / 6 * (z - z₀) ^ 4 * iteratedDeriv 4 f (z₀ + t * (z - z₀)) := by
  let d := z - z₀
  let φ : ℝ → ℝ := fun t ↦ z₀ + t * d
  have hφ : ∀ t : ℝ, HasDerivAt φ d t := fun t ↦ by
    have hm : HasDerivAt (fun τ ↦ τ * d) (1 * d) t := (hasDerivAt_id t).mul_const d
    convert (hasDerivAt_const t z₀).add hm using 1; ring
  have hd0 : ∀ y, HasDerivAt f (iteratedDeriv 1 f y) y := fun y ↦ by
    rw [iteratedDeriv_one]
    exact (hf.differentiable (by norm_num) y).hasDerivAt
  have hd1 : ∀ y, HasDerivAt (iteratedDeriv 1 f) (iteratedDeriv 2 f y) y := fun y ↦ by
    have hlt : ((1 : ℕ) : WithTop ℕ∞) < 4 := by norm_num
    have hdiff := (hf.differentiable_iteratedDeriv 1 hlt y).hasDerivAt
    rwa [← iteratedDeriv_succ] at hdiff
  have hd2 : ∀ y, HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f y) y := fun y ↦ by
    have hlt : ((2 : ℕ) : WithTop ℕ∞) < 4 := by norm_num
    have hdiff := (hf.differentiable_iteratedDeriv 2 hlt y).hasDerivAt
    rwa [← iteratedDeriv_succ] at hdiff
  have hd3 : ∀ y, HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f y) y := fun y ↦ by
    have hlt : ((3 : ℕ) : WithTop ℕ∞) < 4 := by norm_num
    have hdiff := (hf.differentiable_iteratedDeriv 3 hlt y).hasDerivAt
    rwa [← iteratedDeriv_succ] at hdiff
  let H : ℝ → ℝ := fun t ↦
    f (φ t) + (1 - t) * d * iteratedDeriv 1 f (φ t) +
      (1 - t) ^ 2 / 2 * d ^ 2 * iteratedDeriv 2 f (φ t) +
      (1 - t) ^ 3 / 6 * d ^ 3 * iteratedDeriv 3 f (φ t)
  have hH_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H ((1 - t) ^ 3 / 6 * d ^ 4 * iteratedDeriv 4 f (φ t)) t := fun t _ ↦ by
    have h1mt : HasDerivAt (fun τ ↦ 1 - τ) (-1) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
      · rfl
      · ring
    have hp1 : HasDerivAt (fun τ ↦ (1 - τ) * d) ((-1) * d) t := h1mt.mul_const d
    have hp2 : HasDerivAt (fun τ ↦ (1 - τ) ^ 2 / 2 * d ^ 2)
        ((2 * (1 - t) ^ 1 * (-1)) / 2 * d ^ 2) t :=
      ((h1mt.pow 2).div_const 2).mul_const (d ^ 2)
    have hp3 : HasDerivAt (fun τ ↦ (1 - τ) ^ 3 / 6 * d ^ 3)
        ((3 * (1 - t) ^ 2 * (-1)) / 6 * d ^ 3) t :=
      ((h1mt.pow 3).div_const 6).mul_const (d ^ 3)
    have hc0 : HasDerivAt (fun τ ↦ f (φ τ)) (iteratedDeriv 1 f (φ t) * d) t :=
      (hd0 (φ t)).comp t (hφ t)
    have hc1 : HasDerivAt (fun τ ↦ iteratedDeriv 1 f (φ τ)) (iteratedDeriv 2 f (φ t) * d) t :=
      (hd1 (φ t)).comp t (hφ t)
    have hc2 : HasDerivAt (fun τ ↦ iteratedDeriv 2 f (φ τ)) (iteratedDeriv 3 f (φ t) * d) t :=
      (hd2 (φ t)).comp t (hφ t)
    have hc3 : HasDerivAt (fun τ ↦ iteratedDeriv 3 f (φ τ)) (iteratedDeriv 4 f (φ t) * d) t :=
      (hd3 (φ t)).comp t (hφ t)
    have hsum := ((hc0.add (hp1.mul hc1)).add (hp2.mul hc2)).add (hp3.mul hc3)
    convert hsum using 1
    ring
  have hcont4 : Continuous (iteratedDeriv 4 f) :=
    hf.continuous_iteratedDeriv 4 (by norm_num)
  have hint : IntervalIntegrable
      (fun t ↦ (1 - t) ^ 3 / 6 * d ^ 4 * iteratedDeriv 4 f (φ t)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint
  have hH1 : H 1 = f z := by
    dsimp [H, φ, d]
    have hz : z₀ + 1 * (z - z₀) = z := by ring
    rw [hz]; ring
  have hH0 : H 0 = cubicTaylorPoly f z₀ z := by
    dsimp [H, φ, d]
    rw [cubicTaylorPoly_def]
    have hz0 : z₀ + 0 * (z - z₀) = z₀ := by ring
    rw [hz0]; ring
  linarith

/-- Sharp Lagrange-scale fourth-order remainder bound for `cubicTaylorPoly`:
$|f(z) - P_3(z)| \le \frac{M_4}{24}(z - z_0)^4$ whenever $|f^{(4)}| \le M_4$. -/
theorem abs_sub_cubicTaylorPoly_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {M₄ : ℝ}
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄) (z₀ z : ℝ) :
    |f z - cubicTaylorPoly f z₀ z| ≤ M₄ / 24 * (z - z₀) ^ 4 := by
  have hM₄_nonneg : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM₄ z₀)
  rw [sub_cubicTaylorPoly_eq_integral hf z₀ z, ← Real.norm_eq_abs]
  have hcont4 : Continuous (iteratedDeriv 4 f) :=
    hf.continuous_iteratedDeriv 4 (by norm_num)
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ 3 / 6 * (z - z₀) ^ 4 * M₄
  have hint_g : IntervalIntegrable g volume 0 1 :=
    (by fun_prop : Continuous g).intervalIntegrable 0 1
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - t) ^ 3 / 6 * (z - z₀) ^ 4 * iteratedDeriv 4 f (z₀ + t * (z - z₀))‖ ≤ g t := by
    intro t ht
    have ht1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    have hfac : 0 ≤ (1 - t) ^ 3 / 6 * (z - z₀) ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hfac]
    exact mul_le_mul_of_nonneg_left (hM₄ _) hfac
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ hbound t ⟨le_of_lt ht.1, ht.2⟩) hint_g
  have hg_val : (∫ t in (0 : ℝ)..1, g t) = M₄ / 24 * (z - z₀) ^ 4 := by
    let G : ℝ → ℝ := fun t ↦ -((1 - t) ^ 4 / 24) * (z - z₀) ^ 4 * M₄
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g t) t := fun t _ ↦ by
      have h1mt : HasDerivAt (fun τ ↦ 1 - τ) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · rfl
        · ring
      have hp : HasDerivAt G (-((4 * (1 - t) ^ 3 * (-1)) / 24) * (z - z₀) ^ 4 * M₄) t :=
        (((h1mt.pow 4).div_const 24).neg.mul_const ((z - z₀) ^ 4)).mul_const M₄
      convert hp using 1
      dsimp [g]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint_g]
    dsimp [G]; ring
  linarith

/-- Closed-form cell average of `cubicTaylorPoly f z₀` over any non-degenerate interval $[a, b]$
($a \neq b$) in terms of the midpoint $m = \frac{a + b}{2}$ and width $w = b - a$. -/
theorem intervalAverage_cubicTaylorPoly (f : ℝ → ℝ) (z₀ : ℝ) {a b : ℝ} (hab : a ≠ b) :
    let m := (a + b) / 2
    let w := b - a
    (b - a)⁻¹ * (∫ z in a..b, cubicTaylorPoly f z₀ z) =
      f z₀ + iteratedDeriv 1 f z₀ * (m - z₀) +
        iteratedDeriv 2 f z₀ / 2 * ((m - z₀) ^ 2 + w ^ 2 / 12) +
        iteratedDeriv 3 f z₀ / 6 * ((m - z₀) ^ 3 + (m - z₀) * w ^ 2 / 4) := by
  intro m w
  have hw : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  let F : ℝ → ℝ := fun z ↦
    f z₀ * (z - z₀) + iteratedDeriv 1 f z₀ / 2 * (z - z₀) ^ 2 +
      iteratedDeriv 2 f z₀ / 6 * (z - z₀) ^ 3 +
      iteratedDeriv 3 f z₀ / 24 * (z - z₀) ^ 4
  have hF : ∀ z ∈ Set.uIcc a b, HasDerivAt F (cubicTaylorPoly f z₀ z) z := fun z _ ↦ by
    have hz : HasDerivAt (fun y ↦ y - z₀) 1 z := (hasDerivAt_id z).sub_const z₀
    have h0 : HasDerivAt (fun y ↦ f z₀ * (y - z₀)) (f z₀ * 1) z := hz.const_mul (f z₀)
    have h1 : HasDerivAt (fun y ↦ iteratedDeriv 1 f z₀ / 2 * (y - z₀) ^ 2)
        (iteratedDeriv 1 f z₀ / 2 * (2 * (z - z₀) ^ 1 * 1)) z :=
      (hz.pow 2).const_mul (iteratedDeriv 1 f z₀ / 2)
    have h2 : HasDerivAt (fun y ↦ iteratedDeriv 2 f z₀ / 6 * (y - z₀) ^ 3)
        (iteratedDeriv 2 f z₀ / 6 * (3 * (z - z₀) ^ 2 * 1)) z :=
      (hz.pow 3).const_mul (iteratedDeriv 2 f z₀ / 6)
    have h3 : HasDerivAt (fun y ↦ iteratedDeriv 3 f z₀ / 24 * (y - z₀) ^ 4)
        (iteratedDeriv 3 f z₀ / 24 * (4 * (z - z₀) ^ 3 * 1)) z :=
      (hz.pow 4).const_mul (iteratedDeriv 3 f z₀ / 24)
    convert ((h0.add h1).add h2).add h3 using 1
    rw [cubicTaylorPoly_def]; ring
  have hint : IntervalIntegrable (cubicTaylorPoly f z₀) volume a b := by
    have hcont : Continuous (cubicTaylorPoly f z₀) := by
      unfold cubicTaylorPoly; fun_prop
    exact hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp [F, m, w]
  field_simp
  ring

/-- Quartic remainder bound on the difference between the exact cell average of $f$ on $[a, b]$
($a < b$) and the cell average of `cubicTaylorPoly f z₀`: if every $z \in [a, b]$ satisfies
$|z - z_0| \le R$, then the cell-average remainder is bounded by $\frac{M_4}{24} R^4$. -/
theorem abs_intervalAverage_sub_cubicTaylorPoly_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {M₄ R : ℝ}
    (hM₄ : ∀ y : ℝ, |iteratedDeriv 4 f y| ≤ M₄) {a b z₀ : ℝ}
    (hab : a < b) (ha : |a - z₀| ≤ R) (hb : |b - z₀| ≤ R) :
    |(b - a)⁻¹ * (∫ z in a..b, f z) -
        (b - a)⁻¹ * (∫ z in a..b, cubicTaylorPoly f z₀ z)| ≤ M₄ / 24 * R ^ 4 := by
  have hM₄_nonneg : 0 ≤ M₄ := le_trans (abs_nonneg _) (hM₄ z₀)
  have hw_pos : 0 < b - a := sub_pos.2 hab
  have hint_f : IntervalIntegrable f volume a b := hf.continuous.intervalIntegrable a b
  have hint_p : IntervalIntegrable (cubicTaylorPoly f z₀) volume a b := by
    have hcont : Continuous (cubicTaylorPoly f z₀) := by unfold cubicTaylorPoly; fun_prop
    exact hcont.intervalIntegrable a b
  rw [← mul_sub, ← intervalIntegral.integral_sub hint_f hint_p, abs_mul,
    abs_of_pos (inv_pos.2 hw_pos), ← Real.norm_eq_abs]
  have hpt : ∀ z ∈ Set.Ioc a b,
      ‖f z - cubicTaylorPoly f z₀ z‖ ≤ M₄ / 24 * R ^ 4 := fun z hz ↦ by
    have hz_abs : |z - z₀| ≤ R := by
      rw [abs_le] at ha hb ⊢
      constructor <;> linarith [hz.1, hz.2]
    have hsq : (z - z₀) ^ 4 ≤ R ^ 4 := by
      have habs4 : |z - z₀| ^ 4 ≤ R ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hz_abs 4
      have heq4 : (z - z₀) ^ 4 = |z - z₀| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      linarith
    rw [Real.norm_eq_abs]
    calc
      |f z - cubicTaylorPoly f z₀ z| ≤ M₄ / 24 * (z - z₀) ^ 4 :=
        abs_sub_cubicTaylorPoly_le hf hM₄ z₀ z
      _ ≤ M₄ / 24 * R ^ 4 := by nlinarith
  have hint_bound : ‖∫ z in a..b, (f z - cubicTaylorPoly f z₀ z)‖ ≤
      M₄ / 24 * R ^ 4 * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    rw [Set.uIoc_of_le (le_of_lt hab)] at hz
    exact hpt z hz
  rw [abs_of_pos hw_pos] at hint_bound
  calc
    (b - a)⁻¹ * ‖∫ z in a..b, (f z - cubicTaylorPoly f z₀ z)‖
        ≤ (b - a)⁻¹ * (M₄ / 24 * R ^ 4 * (b - a)) :=
          mul_le_mul_of_nonneg_left hint_bound (le_of_lt (inv_pos.2 hw_pos))
    _ = M₄ / 24 * R ^ 4 := by field_simp

/-- Any $D$-periodic $C^N$ profile $s_0 : \mathbb{R} \to \mathbb{R}$ ($D > 0$) has globally bounded
$k$-th iterated derivative for every $k \le N$, reusing `Function.Periodic.iteratedDeriv` from
`TauCeti` and compactness of $[0, D]$. -/
theorem exists_iteratedDeriv_bound_of_periodic {N : ℕ} {s₀ : ℝ → ℝ} {D : ℝ}
    (hD : 0 < D) (hs₀ : ContDiff ℝ N s₀) (hper : Function.Periodic s₀ D) (k : ℕ)
    (hk : k ≤ N) :
    ∃ M ≥ 0, ∀ z : ℝ, |iteratedDeriv k s₀ z| ≤ M := by
  have hcont : Continuous (iteratedDeriv k s₀) := hs₀.continuous_iteratedDeriv k
    (Nat.cast_le.2 hk)
  have hperk : Function.Periodic (iteratedDeriv k s₀) D := hper.iteratedDeriv k
  have hne : (Set.Icc (0 : ℝ) D).Nonempty := ⟨0, Set.left_mem_Icc.2 (le_of_lt hD)⟩
  obtain ⟨z_max, _, hz_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont.continuousOn.abs
  refine ⟨|iteratedDeriv k s₀ z_max|, abs_nonneg _, fun z ↦ ?_⟩
  let n : ℤ := ⌊z / D⌋
  let r : ℝ := z - n * D
  have hr_mem : r ∈ Set.Icc (0 : ℝ) D := by
    refine ⟨?_, ?_⟩
    · have h1 := Int.floor_le (z / D)
      have h2 := (le_div_iff₀ hD).1 h1
      dsimp [r, n]; linarith
    · have h1 := Int.lt_floor_add_one (z / D)
      have h2 := (div_lt_iff₀ hD).1 h1
      dsimp [r, n]; linarith
  have heq : iteratedDeriv k s₀ z = iteratedDeriv k s₀ r := by
    have hz : z = r + n • D := by dsimp [r]; simp [zsmul_eq_mul]
    rw [hz, hperk.zsmul n r]
  rw [heq]
  exact hz_max hr_mem

end Papers.arxiv_2310_16101
