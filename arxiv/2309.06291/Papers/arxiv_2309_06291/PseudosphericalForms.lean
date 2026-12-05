module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "Existence and uniqueness of periodic pseudospherical surfaces emanating from Cauchy
   problems", arXiv:2309.06291v1, https://arxiv.org/abs/2309.06291v1, DOI:
   https://doi.org/10.1098/rspa.2023.0670. Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.MovingFrame.Bonnet

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Anisotropic Regularity, Novikov Pseudospherical One-Form Triads, and Generic Solutions

Formalizes Sections 2.1–2.3 of Mutlubas–Freire (`arXiv:2309.06291`) on `MovingFrame` planar forms:
anisotropic `C^{3,1}` regularity, the Novikov PDE (`\label{1.0.1}`, `\label{2.3.8}`), Bonnet
surface forms (`\label{def2.1.2}`, `\label{lemma2.1}`), Novikov pseudospherical triads
(`\label{def2.2}`, `\label{2.3.6}`–`\label{2.3.10}`, `\label{example2.1}`), smooth errata
counterexamples for `(2.3.4)` and `(2.3.9)`, generic vs. non-generic solutions (`\label{def2.3}`,
`\label{2.3.11}`), and the explicit families and periodic rigidity of `\label{example2.2}`.

## Main declarations

- `Papers.«arxiv-2309.06291».partialX`, `Papers.«arxiv-2309.06291».partialT`,
  `Papers.«arxiv-2309.06291».iterPartialX`, `Papers.«arxiv-2309.06291».IsXPeriodic`,
  `Papers.«arxiv-2309.06291».IsC31On`, `Papers.«arxiv-2309.06291».novikovResidual`,
  `Papers.«arxiv-2309.06291».novikovResidual_eq_conservative`,
  `Papers.«arxiv-2309.06291».expTravelingSol`.
- `Papers.«arxiv-2309.06291».novikovPsi`, `Papers.«arxiv-2309.06291».novikovOmega1`,
  `Papers.«arxiv-2309.06291».novikovOmega2`, `Papers.«arxiv-2309.06291».novikovOmega3`,
  `Papers.«arxiv-2309.06291».extDeriv_novikovOmega1_sub_wedge`,
  `Papers.«arxiv-2309.06291».extDeriv_novikovOmega2_sub_wedge`,
  `Papers.«arxiv-2309.06291».extDeriv_novikovOmega3_sub_wedge`,
  `Papers.«arxiv-2309.06291».isPseudosphericalTriadOn_novikov_iff`.
- `Papers.«arxiv-2309.06291».IsNovikovGenericOn`, `Papers.«arxiv-2309.06291».IsNovikovNonGenericOn`,
  `Papers.«arxiv-2309.06291».novikovOmega1_wedge_novikovOmega2`,
  `Papers.«arxiv-2309.06291».novikov_periodic_nonGeneric_iff_const`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.06291`):
`\label{1.0.1}`–`\label{1.0.4}`, `\label{def2.1.2}`, `\label{lemma2.1}`, `\label{def2.2}`,
`\label{2.3.4}`–`\label{2.3.10}`, `\label{example2.1}`, `\label{def2.3}`, `\label{2.3.11}`, and
`\label{example2.2}`.

## Formalization notes

1. Equation `(2.3.4)` (`main.tex:363-366`) prints `Ω₂₁ = (ω₁ - ω₃)/2` instead of `(ω₁ + ω₃)/2`;
   refuted on `expTravelingSol 0` by `erratum_printed_connMatrix_counterexample`.
2. Equation `(2.3.9)` (`main.tex:399-402`) omits the minus sign and factor `μ` in the second
   residual; refuted on `t sin(2πx)` at `μ = 0` by `erratum_printed_residual_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06291

open ContinuousAlternatingMap Filter Function MovingFrame Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Ω¹" => (ℝ × ℝ) → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ¹" => (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ
local notation "Λ²" => (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ

/-! ### Partial derivatives, spatial periodicity, `C^{3,1}` regularity, and Novikov PDE -/

/-- Spatial partial derivative `∂_x u` at `p = (x, t)`. -/
def partialX (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x ↦ u (x, p.2)) p.1
theorem partialX_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX u p = deriv (fun x ↦ u (x, p.2)) p.1 := by rfl
@[simp] theorem partialX_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX u (x, t) = deriv (fun y ↦ u (y, t)) x := by rfl

/-- Temporal partial derivative `∂_t u` at `p = (x, t)`. -/
def partialT (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t ↦ u (p.1, t)) p.2
theorem partialT_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialT u p = deriv (fun t ↦ u (p.1, t)) p.2 := by rfl
@[simp] theorem partialT_apply (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT u (x, t) = deriv (fun s ↦ u (x, s)) t := by rfl

/-- Iterated spatial partial derivative `∂_x^k u` of order `k : ℕ`. -/
def iterPartialX : ℕ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 0, u => u
  | k + 1, u => partialX (iterPartialX k u)

@[simp] theorem iterPartialX_zero (u : ℝ × ℝ → ℝ) : iterPartialX 0 u = u := by rfl
theorem iterPartialX_succ (k : ℕ) (u : ℝ × ℝ → ℝ) :
    iterPartialX (k + 1) u = partialX (iterPartialX k u) := by rfl
@[simp] theorem iterPartialX_one (u : ℝ × ℝ → ℝ) : iterPartialX 1 u = partialX u := by rfl
theorem iterPartialX_two (u : ℝ × ℝ → ℝ) : iterPartialX 2 u = partialX (partialX u) := by rfl
theorem iterPartialX_three (u : ℝ × ℝ → ℝ) :
    iterPartialX 3 u = partialX (partialX (partialX u)) := by rfl

/-- `iterPartialX k u p` agrees unconditionally with `iteratedDeriv k (fun x ↦ u (x, p.2)) p.1`. -/
theorem iterPartialX_eq_iteratedDeriv (k : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    iterPartialX k u p = iteratedDeriv k (fun x ↦ u (x, p.2)) p.1 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iterPartialX_succ, partialX_def, iteratedDeriv_succ]
    exact congrArg (fun g ↦ deriv g p.1) (funext fun x ↦ ih (x, p.2))

/-- Spatial `1`-periodicity `u(x + 1, t) = u(x, t)` for all `x, t ∈ ℝ` (`\label{1.0.2}`). -/
def IsXPeriodic (u : ℝ × ℝ → ℝ) : Prop := ∀ x t : ℝ, u (x + 1, t) = u (x, t)
theorem isXPeriodic_def (u : ℝ × ℝ → ℝ) : IsXPeriodic u ↔ ∀ x t : ℝ, u (x + 1, t) = u (x, t) :=
  by rfl
@[simp] theorem isXPeriodic_iff {u : ℝ × ℝ → ℝ} :
    IsXPeriodic u ↔ ∀ x t : ℝ, u (x + 1, t) = u (x, t) := by rfl

/-- Spatial `1`-periodicity is preserved by `partialX`. -/
theorem IsXPeriodic.partialX {u : ℝ × ℝ → ℝ} (hu : IsXPeriodic u) : IsXPeriodic (partialX u) :=
  fun x t ↦ by
    rw [partialX_apply, ← deriv_comp_add_const (f := fun y ↦ u (y, t)) 1 x, partialX_apply]
    exact congrArg (fun g ↦ deriv g x) (funext fun y ↦ hu y t)

/-- Spatial `1`-periodicity is preserved by `iterPartialX k`. -/
theorem IsXPeriodic.iterPartialX {u : ℝ × ℝ → ℝ} (hu : IsXPeriodic u) (k : ℕ) :
    IsXPeriodic (iterPartialX k u) := by
  induction k with
  | zero => rw [iterPartialX_zero]; exact hu
  | succ _ ih => rw [iterPartialX_succ]; exact ih.partialX

/-- Spatial `1`-periodicity is preserved by `partialT`. -/
theorem IsXPeriodic.partialT {u : ℝ × ℝ → ℝ} (hu : IsXPeriodic u) : IsXPeriodic (partialT u) :=
  fun x t ↦ by
    rw [partialT_apply, partialT_apply]; exact congrArg (fun g ↦ deriv g t) (funext fun s ↦ hu x s)

/-- Anisotropic regularity `u ∈ C^{3,1}(U)` (`main.tex:273`): `u`, `u_x`, `u_{xx}` are `C¹` on `U`,
each fixed-`t` slice of `u_t` is `C²` in `x`, and `u_{xt} = u_{tx}`, `u_{xxt} = u_{txx}` on `U`. -/
def IsC31On (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u U ∧ ContDiffOn ℝ 1 (partialX u) U ∧ ContDiffOn ℝ 1 (iterPartialX 2 u) U ∧
    (∀ t : ℝ, ContDiffOn ℝ 2 (fun x ↦ partialT u (x, t)) {x | (x, t) ∈ U}) ∧
    (∀ p ∈ U, partialT (partialX u) p = partialX (partialT u) p) ∧
    (∀ p ∈ U, partialT (iterPartialX 2 u) p = iterPartialX 2 (partialT u) p)

theorem isC31On_def (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) :
    IsC31On U u ↔ ContDiffOn ℝ 1 u U ∧ ContDiffOn ℝ 1 (partialX u) U ∧
      ContDiffOn ℝ 1 (iterPartialX 2 u) U ∧
      (∀ t : ℝ, ContDiffOn ℝ 2 (fun x ↦ partialT u (x, t)) {x | (x, t) ∈ U}) ∧
      (∀ p ∈ U, partialT (partialX u) p = partialX (partialT u) p) ∧
      (∀ p ∈ U, partialT (iterPartialX 2 u) p = iterPartialX 2 (partialT u) p) := by rfl

@[simp] theorem isC31On_iff {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsC31On U u ↔ ContDiffOn ℝ 1 u U ∧ ContDiffOn ℝ 1 (partialX u) U ∧
      ContDiffOn ℝ 1 (iterPartialX 2 u) U ∧
      (∀ t : ℝ, ContDiffOn ℝ 2 (fun x ↦ partialT u (x, t)) {x | (x, t) ∈ U}) ∧
      (∀ p ∈ U, partialT (partialX u) p = partialX (partialT u) p) ∧
      (∀ p ∈ U, partialT (iterPartialX 2 u) p = iterPartialX 2 (partialT u) p) := by rfl

/-- Monotonicity of `IsC31On` under domain restriction `V ⊆ U`. -/
theorem IsC31On.mono {U V : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (h : IsC31On U u) (hVU : V ⊆ U) :
    IsC31On V u := by
  rw [isC31On_iff] at h ⊢
  exact ⟨h.1.mono hVU, h.2.1.mono hVU, h.2.2.1.mono hVU, fun t ↦ (h.2.2.2.1 t).mono fun _ hx ↦
    hVU hx, fun p hp ↦ h.2.2.2.2.1 p (hVU hp), fun p hp ↦ h.2.2.2.2.2 p (hVU hp)⟩

private lemma partialX_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialX f p = fderiv ℝ f p (1, 0) :=
  (TauCeti.hasDerivAt_slice_left (s := p.1) (b := p.2) hf).deriv

private lemma partialT_eq_fderiv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    partialT f p = fderiv ℝ f p (0, 1) :=
  (TauCeti.hasDerivAt_slice_right (a := p.1) (t := p.2) hf).deriv

private lemma continuousOn_partials_of_c1 {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (partialX f) U ∧ ContinuousOn (partialT f) U := by
  have hc : ContinuousOn (fderiv ℝ f) U :=
    contDiffOn_zero.mp (hf.fderiv_of_isOpen hU (m := 0) rfl.le)
  exact ⟨(hc.clm_apply continuousOn_const).congr fun p hp ↦ partialX_eq_fderiv
      ((hf.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)),
    (hc.clm_apply continuousOn_const).congr fun p hp ↦ partialT_eq_fderiv
      ((hf.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp))⟩

/-- On open `U`, `IsC31On U u` gives joint continuity of `u` and partials up to order `(3, 1)`. -/
theorem IsC31On.continuousOn_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ}
    (hu : IsC31On U u) :
    ContinuousOn u U ∧ ContinuousOn (partialX u) U ∧ ContinuousOn (partialT u) U ∧
      ContinuousOn (iterPartialX 2 u) U ∧ ContinuousOn (partialT (partialX u)) U ∧
      ContinuousOn (iterPartialX 3 u) U ∧ ContinuousOn (partialT (iterPartialX 2 u)) U ∧
      ContinuousOn (partialX (partialT u)) U ∧ ContinuousOn (iterPartialX 2 (partialT u)) U := by
  rw [isC31On_iff] at hu
  rcases continuousOn_partials_of_c1 hU hu.1 with ⟨hux, hut⟩
  rcases continuousOn_partials_of_c1 hU hu.2.1 with ⟨huxx, huxt⟩
  rcases continuousOn_partials_of_c1 hU hu.2.2.1 with ⟨huxxx, huxxt⟩
  exact ⟨hu.1.continuousOn, hux, hut, iterPartialX_two u ▸ huxx, huxt,
    iterPartialX_succ 2 u ▸ huxxx, huxxt, huxt.congr fun p hp ↦ (hu.2.2.2.2.1 p hp).symm,
    huxxt.congr fun p hp ↦ (hu.2.2.2.2.2 p hp).symm⟩

/-- On open `U`, `IsC31On U u` implies every fixed-`t` slice `x ↦ u(x, t)` is `C³`. -/
theorem IsC31On.contDiffOn_three_slice {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ}
    (hu : IsC31On U u) (t : ℝ) : ContDiffOn ℝ 3 (fun x ↦ u (x, t)) {x | (x, t) ∈ U} := by
  have hc3 := (hu.continuousOn_partials hU).2.2.2.2.2.1; rw [isC31On_iff] at hu
  have hS : IsOpen {x | (x, t) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
  have hstep {k : ℕ} {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U)
      (hpx : ContDiffOn ℝ k (fun x ↦ partialX g (x, t)) {x | (x, t) ∈ U}) :
      ContDiffOn ℝ (k + 1 : ℕ) (fun x ↦ g (x, t)) {x | (x, t) ∈ U} := by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hS]
    exact ⟨fun x hx ↦ (TauCeti.hasDerivAt_slice_left (s := x) (b := t)
      ((hg.differentiableOn one_ne_zero (x, t) hx).differentiableAt (hU.mem_nhds hx)))
        |>.differentiableAt.differentiableWithinAt, by simp, hpx⟩
  have h0 : ContDiffOn ℝ (0 : ℕ) (fun x ↦ partialX (iterPartialX 2 u) (x, t)) {x | (x, t) ∈ U} := by
    rw [Nat.cast_zero, contDiffOn_zero, ← iterPartialX_succ]
    exact hc3.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ hx
  simpa [iterPartialX_two] using hstep hu.1 (hstep hu.2.1 (hstep hu.2.2.1 h0))

private lemma contDiffOn_one_of_partial_derivs {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    (hx : ∀ p ∈ U, DifferentiableAt ℝ (fun x ↦ f (x, p.2)) p.1)
    (ht : ∀ p ∈ U, DifferentiableAt ℝ (fun t ↦ f (p.1, t)) p.2)
    (hpx : ContinuousOn (partialX f) U) (hpt : ContinuousOn (partialT f) U) :
    ContDiffOn ℝ 1 f U := by
  have hfderiv : ∀ p ∈ U, HasFDerivAt f
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (partialX f p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialT f p)) p := by
    intro p hp; rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    have hev1 : ∀ᶠ q in 𝓝 p, ‖partialX f q - partialX f p‖ < c / 2 :=
      (((hpx.continuousAt (hU.mem_nhds hp)).sub continuousAt_const).norm).eventually
        (gt_mem_nhds (by simpa using half_pos hc))
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hp) hev1)
    have hbox {x y : ℝ} (h1 : x ∈ Ioo (p.1 - r) (p.1 + r)) (h2 : y ∈ Ioo (p.2 - r) (p.2 + r)) :
        (x, y) ∈ Metric.ball p r := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        (abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    have hp1 : p.1 ∈ Ioo (p.1 - r) (p.1 + r) := ⟨by linarith, by linarith⟩
    have hp2 : p.2 ∈ Ioo (p.2 - r) (p.2 + r) := ⟨by linarith, by linarith⟩
    have hev_t := continuousAt_snd.eventually (Asymptotics.isLittleO_iff.mp
      (hasDerivAt_iff_isLittleO.mp (ht p hp).hasDerivAt) (half_pos hc))
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hp1, hp2⟩, hev_t] with q ⟨hq1, hq2⟩ hq_t
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y ↦ f (y, q.2) - (y - p.1) * partialX f p) (s := Ioo (p.1 - r) (p.1 + r))
      (x := p.1) (y := q.1)
      (fun x hx' ↦ (((hx (x, q.2) (hr_sub (hbox hx' hq2)).1).hasDerivAt).fun_sub
        (by simpa using ((hasDerivAt_id' x).sub_const p.1).mul_const (partialX f p)))
          |>.hasDerivWithinAt)
      (fun x hx' ↦ (hr_sub (hbox hx' hq2)).2.le) (convex_Ioo _ _) hp1 hq1
    simp only [sub_self, zero_mul, sub_zero] at hmvt; rw [sub_right_comm (f (q.1, q.2))] at hmvt
    rw [show f q - f p - (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (partialX f p) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (partialT f p)) (q - p)) =
        (f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) * partialX f p) +
          (f (p.1, q.2) - f p - (q.2 - p.2) * partialT f p) by simp; ring]
    have hn1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := norm_fst_le (q - p)
    have hn2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := norm_snd_le (q - p)
    calc _ ≤ ‖f (q.1, q.2) - f (p.1, q.2) - (q.1 - p.1) * partialX f p‖ +
              ‖f (p.1, q.2) - f p - (q.2 - p.2) * partialT f p‖ := norm_add_le _ _
      _ ≤ c / 2 * ‖q.1 - p.1‖ + c / 2 * ‖q.2 - p.2‖ := add_le_add hmvt hq_t
      _ ≤ c / 2 * ‖q - p‖ + c / 2 * ‖q - p‖ := by gcongr
      _ = c * ‖q - p‖ := by ring
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  let L1 := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L2 := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact ⟨fun p hp ↦ (hfderiv p hp).differentiableAt.differentiableWithinAt, by simp,
    contDiffOn_zero.mpr (((L1.continuous.comp_continuousOn hpx).add
      (L2.continuous.comp_continuousOn hpt)).congr fun p hp ↦ (hfderiv p hp).fderiv)⟩

/-- Constructor for `IsC31On` from slice `C³`/`C²` regularity, `t`-differentiability of `u, u_x,
u_{xx}`, and joint continuity of partial derivatives on open `U`
(tailored to `u ∈ C⁰(J, H⁴(𝕊)) ∩ C¹(J, H³(𝕊))`). -/
theorem IsC31On.of_partials {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ}
    (hu_x3 : ∀ t : ℝ, ContDiffOn ℝ 3 (fun x ↦ u (x, t)) {x | (x, t) ∈ U})
    (hut_x2 : ∀ t : ℝ, ContDiffOn ℝ 2 (fun x ↦ partialT u (x, t)) {x | (x, t) ∈ U})
    (hu_t : ∀ p ∈ U, DifferentiableAt ℝ (fun t ↦ u (p.1, t)) p.2)
    (hux_t : ∀ p ∈ U, HasDerivAt (fun t ↦ partialX u (p.1, t)) (partialX (partialT u) p) p.2)
    (huxx_t : ∀ p ∈ U,
      HasDerivAt (fun t ↦ iterPartialX 2 u (p.1, t)) (iterPartialX 2 (partialT u) p) p.2)
    (hc_ux : ContinuousOn (partialX u) U) (hc_ut : ContinuousOn (partialT u) U)
    (hc_uxx : ContinuousOn (iterPartialX 2 u) U) (hc_utx : ContinuousOn (partialX (partialT u)) U)
    (hc_uxxx : ContinuousOn (iterPartialX 3 u) U)
    (hc_utxx : ContinuousOn (iterPartialX 2 (partialT u)) U) : IsC31On U u := by
  have hS (t : ℝ) : IsOpen {x | (x, t) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
  have hx1_c2 (t : ℝ) := (hu_x3 t).deriv_of_isOpen (hS t) (m := 2) (by norm_num)
  have hx2_c1 (t : ℝ) := (hx1_c2 t).deriv_of_isOpen (hS t) (m := 1) le_rfl
  have hx0 (p) (hp : p ∈ U) :=
    ((hu_x3 p.2).differentiableOn (by norm_num) p.1 hp).differentiableAt ((hS p.2).mem_nhds hp)
  have hx1 (p) (hp : p ∈ U) : DifferentiableAt ℝ (fun x ↦ partialX u (x, p.2)) p.1 :=
    ((hx1_c2 p.2).differentiableOn (by norm_num) p.1 hp).differentiableAt ((hS p.2).mem_nhds hp)
  have hx2 (p) (hp : p ∈ U) : DifferentiableAt ℝ (fun x ↦ iterPartialX 2 u (x, p.2)) p.1 := by
    simpa [iterPartialX_two, partialX_apply] using
      ((hx2_c1 p.2).differentiableOn one_ne_zero p.1 hp).differentiableAt ((hS p.2).mem_nhds hp)
  have heq1 : ∀ p ∈ U, partialT (partialX u) p = partialX (partialT u) p :=
    fun p hp ↦ (hux_t p hp).deriv
  have heq2 : ∀ p ∈ U, partialT (iterPartialX 2 u) p = iterPartialX 2 (partialT u) p :=
    fun p hp ↦ (huxx_t p hp).deriv
  rw [isC31On_iff]; rw [iterPartialX_succ 2] at hc_uxxx
  exact ⟨contDiffOn_one_of_partial_derivs hU hx0 hu_t hc_ux hc_ut,
    contDiffOn_one_of_partial_derivs hU hx1 (fun p hp ↦ (hux_t p hp).differentiableAt)
      (iterPartialX_two u ▸ hc_uxx) (hc_utx.congr heq1),
    contDiffOn_one_of_partial_derivs hU hx2 (fun p hp ↦ (huxx_t p hp).differentiableAt) hc_uxxx
      (hc_utxx.congr heq2), hut_x2, heq1, heq2⟩

private lemma mixed_partials_comm_of_c2 {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialT (partialX f) p = partialX (partialT f) p := by
  have hnhds := hU.mem_nhds hp; have hf_at := hf.contDiffAt hnhds
  have hdf : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (m := 1) le_rfl
  have hev_x : partialX f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (1, 0) := by
    filter_upwards [hnhds] with q hq using partialX_eq_fderiv
      ((hf.differentiableOn (by norm_num) q hq).differentiableAt (hU.mem_nhds hq))
  have hev_t : partialT f =ᶠ[𝓝 p] fun q ↦ fderiv ℝ f q (0, 1) := by
    filter_upwards [hnhds] with q hq using partialT_eq_fderiv
      ((hf.differentiableOn (by norm_num) q hq).differentiableAt (hU.mem_nhds hq))
  have hd_px := ((hdf.clm_apply (contDiffOn_const (c := (1, 0)))).differentiableOn one_ne_zero p hp)
    |>.differentiableAt hnhds
  have hd_pt := ((hdf.clm_apply (contDiffOn_const (c := (0, 1)))).differentiableOn one_ne_zero p hp)
    |>.differentiableAt hnhds
  rw [partialT_def, ((TauCeti.hasDerivAt_slice_right (a := p.1) (t := p.2) hd_px)
    |>.congr_of_eventuallyEq
      ((continuous_const.prodMk continuous_id').continuousAt.eventually hev_x)).deriv,
    partialX_def, ((TauCeti.hasDerivAt_slice_left (s := p.1) (b := p.2) hd_pt)
    |>.congr_of_eventuallyEq
      ((continuous_id'.prodMk continuous_const).continuousAt.eventually hev_t)).deriv,
    (hf_at.hasFDerivAt_fderiv_apply le_rfl (1, 0)).fderiv,
    (hf_at.hasFDerivAt_fderiv_apply le_rfl (0, 1)).fderiv]
  simpa using (hf_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- Every `C³` function on an open set `U ⊆ ℝ × ℝ` belongs to `IsC31On U`. -/
theorem IsC31On.of_contDiffOn {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 u U) : IsC31On U u := by
  have hdf : ContDiffOn ℝ 2 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (m := 2) (by norm_num)
  have hux_c2 : ContDiffOn ℝ 2 (partialX u) U :=
    (hdf.clm_apply (contDiffOn_const (c := (1, 0)))).congr fun p hp ↦ partialX_eq_fderiv
      ((hu.differentiableOn (by norm_num) p hp).differentiableAt (hU.mem_nhds hp))
  have hut_c2 : ContDiffOn ℝ 2 (partialT u) U :=
    (hdf.clm_apply (contDiffOn_const (c := (0, 1)))).congr fun p hp ↦ partialT_eq_fderiv
      ((hu.differentiableOn (by norm_num) p hp).differentiableAt (hU.mem_nhds hp))
  have huxx_c1 : ContDiffOn ℝ 1 (iterPartialX 2 u) U := by
    rw [iterPartialX_two]
    exact ((hux_c2.fderiv_of_isOpen hU (m := 1) le_rfl).clm_apply
      (contDiffOn_const (c := (1, 0)))).congr fun p hp ↦ partialX_eq_fderiv
        ((hux_c2.differentiableOn (by norm_num) p hp).differentiableAt (hU.mem_nhds hp))
  have hcomm1 : ∀ p ∈ U, partialT (partialX u) p = partialX (partialT u) p :=
    fun p hp ↦ mixed_partials_comm_of_c2 hU (hu.of_le (m := 2) (by norm_num)) hp
  rw [isC31On_iff]
  refine ⟨hu.of_le (m := 1) (by norm_num), hux_c2.of_le (m := 1) (by norm_num), huxx_c1,
    fun t ↦ hut_c2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ hx,
    hcomm1, fun p hp ↦ ?_⟩
  rw [iterPartialX_two, iterPartialX_two, mixed_partials_comm_of_c2 hU hux_c2 hp,
    partialX_def, partialX_def]
  exact Filter.EventuallyEq.deriv_eq (by
    filter_upwards [(hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp] with x hx
    exact hcomm1 (x, p.2) hx)

/-- Every globally `C³` function on `ℝ × ℝ` satisfies `IsC31On univ`. -/
theorem IsC31On.of_contDiff {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 3 u) : IsC31On univ u :=
  IsC31On.of_contDiffOn isOpen_univ hu.contDiffOn

/-- Classical Novikov PDE residual `\mathcal{E}` (`\label{2.3.8}`). -/
def novikovResidual (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialT u p - iterPartialX 2 (partialT u) p - 4 * u p * partialX u p -
    2 * partialX u p ^ 2 - 2 * u p * iterPartialX 2 u p +
    6 * partialX u p * iterPartialX 2 u p + 2 * u p * iterPartialX 3 u p

theorem novikovResidual_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    novikovResidual u p = partialT u p - iterPartialX 2 (partialT u) p - 4 * u p * partialX u p -
      2 * partialX u p ^ 2 - 2 * u p * iterPartialX 2 u p +
      6 * partialX u p * iterPartialX 2 u p + 2 * u p * iterPartialX 3 u p := by rfl

@[simp] theorem novikovResidual_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    novikovResidual u p = partialT u p - iterPartialX 2 (partialT u) p - 4 * u p * partialX u p -
      2 * partialX u p ^ 2 - 2 * u p * iterPartialX 2 u p +
      6 * partialX u p * iterPartialX 2 u p + 2 * u p * iterPartialX 3 u p := by rfl

private lemma partialX_sq_and_iter2 {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (fun x ↦ u (x, p.2)) p.1) :
    HasDerivAt (fun x ↦ u (x, p.2)) (partialX u p) p.1 ∧
      HasDerivAt (fun x ↦ partialX u (x, p.2)) (iterPartialX 2 u p) p.1 ∧
      partialX (fun r ↦ u r ^ 2) p = 2 * u p * partialX u p ∧
      iterPartialX 2 (fun r ↦ u r ^ 2) p = 2 * partialX u p ^ 2 + 2 * u p * iterPartialX 2 u p := by
  obtain ⟨W, hW, hfW⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVW, hVo, hpV⟩ := mem_nhds_iff.mp hW
  have hfV := hfW.mono hVW; have hdf1 := hfV.deriv_of_isOpen hVo (m := 1) le_rfl
  have hd0 (x) (hx : x ∈ V) : HasDerivAt (fun y ↦ u (y, p.2)) (partialX u (x, p.2)) x :=
    ((hfV.differentiableOn (by norm_num) x hx).differentiableAt (hVo.mem_nhds hx)).hasDerivAt
  have hd1 : HasDerivAt (fun x ↦ partialX u (x, p.2)) (iterPartialX 2 u p) p.1 :=
    ((hdf1.differentiableOn one_ne_zero p.1 hpV).differentiableAt (hVo.mem_nhds hpV)).hasDerivAt
  have hsq1 (x) (hx : x ∈ V) : partialX (fun r ↦ u r ^ 2) (x, p.2) =
      2 * u (x, p.2) * partialX u (x, p.2) := by
    have hd : HasDerivAt (fun y ↦ u (y, p.2) ^ 2) (2 * u (x, p.2) * partialX u (x, p.2)) x := by
      convert (hd0 x hx).pow 2 using 1; ring
    exact hd.deriv
  have hd_prod : HasDerivAt (fun x ↦ 2 * u (x, p.2) * partialX u (x, p.2))
      (2 * partialX u p ^ 2 + 2 * u p * iterPartialX 2 u p) p.1 := by
    convert ((hd0 p.1 hpV).const_mul 2).fun_mul hd1 using 1; dsimp [partialX]; ring
  exact ⟨hd0 p.1 hpV, hd1, hsq1 p.1 hpV,
    (hd_prod.congr_of_eventuallyEq (Filter.eventually_of_mem (hVo.mem_nhds hpV) hsq1)).deriv⟩

/-- **Equivalence between expanded (`\label{2.3.8}`) and conservative (`\label{1.0.1}`) Novikov
equations.** Whenever `x ↦ u(x, t)` is `C³` near `x`, `novikovResidual u (x, t)` equals
`(u_t - u_{txx}) - ∂_x (2 u² + ∂_x (u²) - ∂_x² (u²))`. -/
theorem novikovResidual_eq_conservative {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 3 (fun x ↦ u (x, p.2)) p.1) :
    novikovResidual u p = partialT u p - iterPartialX 2 (partialT u) p -
      partialX (fun q ↦ 2 * u q ^ 2 + partialX (fun r ↦ u r ^ 2) q -
        iterPartialX 2 (fun r ↦ u r ^ 2) q) p := by
  obtain ⟨W, hW, hfW⟩ := hu.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨V, hVW, hVo, hpV⟩ := mem_nhds_iff.mp hW; have hfV := hfW.mono hVW
  have hdf2 := (hfV.deriv_of_isOpen hVo (m := 2) (by norm_num)).deriv_of_isOpen hVo (m := 1) le_rfl
  have hd2 : HasDerivAt (fun x ↦ iterPartialX 2 u (x, p.2)) (iterPartialX 3 u p) p.1 :=
    ((hdf2.differentiableOn one_ne_zero p.1 hpV).differentiableAt (hVo.mem_nhds hpV)).hasDerivAt
  have h2 (x) (hx : x ∈ V) := partialX_sq_and_iter2 (p := (x, p.2))
    ((hfV.of_le (m := 2) (by norm_num)).contDiffAt (hVo.mem_nhds hx))
  rcases partialX_sq_and_iter2 (hu.of_le (m := 2) (by norm_num)) with ⟨hd0, hd1, _, _⟩
  have ha : HasDerivAt (fun x ↦ 2 * u (x, p.2) ^ 2) (4 * u p * partialX u p) p.1 := by
    convert (hd0.pow 2).const_mul 2 using 1; ring
  have hb : HasDerivAt (fun x ↦ 2 * u (x, p.2) * partialX u (x, p.2))
      (2 * partialX u p ^ 2 + 2 * u p * iterPartialX 2 u p) p.1 := by
    convert (hd0.const_mul 2).fun_mul hd1 using 1; ring
  have hc : HasDerivAt (fun x ↦ 2 * partialX u (x, p.2) ^ 2 + 2 * u (x, p.2) *
        iterPartialX 2 u (x, p.2))
      (6 * partialX u p * iterPartialX 2 u p + 2 * u p * iterPartialX 3 u p) p.1 := by
    convert ((hd1.pow 2).const_mul 2).fun_add ((hd0.const_mul 2).fun_mul hd2) using 1; ring
  have hev : (fun x ↦ 2 * u (x, p.2) ^ 2 + partialX (fun r ↦ u r ^ 2) (x, p.2) -
        iterPartialX 2 (fun r ↦ u r ^ 2) (x, p.2)) =ᶠ[𝓝 p.1]
      fun x ↦ 2 * u (x, p.2) ^ 2 + 2 * u (x, p.2) * partialX u (x, p.2) -
        (2 * partialX u (x, p.2) ^ 2 + 2 * u (x, p.2) * iterPartialX 2 u (x, p.2)) := by
    filter_upwards [hVo.mem_nhds hpV] with x hx; rw [(h2 x hx).2.2.1, (h2 x hx).2.2.2]
  rw [novikovResidual_def, partialX_def (fun q ↦ 2 * u q ^ 2 + partialX (fun r ↦ u r ^ 2) q -
      iterPartialX 2 (fun r ↦ u r ^ 2) q) p,
    (((ha.fun_add hb).fun_sub hc).congr_of_eventuallyEq hev).deriv]; ring

/-- Traveling exponential solution family `u_c(x, t) = exp(x - c t)` (`main.tex:238`). -/
def expTravelingSol (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (p.1 - c * p.2)
theorem expTravelingSol_def (c : ℝ) (p : ℝ × ℝ) :
    expTravelingSol c p = Real.exp (p.1 - c * p.2) := by rfl
@[simp] theorem expTravelingSol_apply (c x t : ℝ) :
    expTravelingSol c (x, t) = Real.exp (x - c * t) := by rfl

/-- `expTravelingSol c` is globally smooth (`C^∞`). -/
theorem contDiff_expTravelingSol (c : ℝ) : ContDiff ℝ ∞ (expTravelingSol c) :=
  Real.contDiff_exp.comp (contDiff_fst.sub (contDiff_const.mul contDiff_snd))

/-- `expTravelingSol c` satisfies `IsC31On univ`. -/
theorem isC31On_expTravelingSol (c : ℝ) : IsC31On univ (expTravelingSol c) :=
  IsC31On.of_contDiff ((contDiff_expTravelingSol c).of_le (by simp))

private lemma partials_expTravelingSol (c : ℝ) (p : ℝ × ℝ) :
    partialX (expTravelingSol c) p = expTravelingSol c p ∧
      iterPartialX 2 (expTravelingSol c) p = expTravelingSol c p ∧
      iterPartialX 3 (expTravelingSol c) p = expTravelingSol c p ∧
      partialT (expTravelingSol c) p = -c * expTravelingSol c p ∧
      iterPartialX 2 (partialT (expTravelingSol c)) p = -c * expTravelingSol c p := by
  have hx : partialX (expTravelingSol c) = expTravelingSol c := funext fun q ↦ by
    have hd := (((hasDerivAt_id' q.1).sub_const (c * q.2)).exp).deriv
    simp [partialX_def, expTravelingSol_def] at hd ⊢
  have ht : partialT (expTravelingSol c) = fun q ↦ -c * expTravelingSol c q := funext fun q ↦ by
    have hd : HasDerivAt (fun t ↦ Real.exp (q.1 - c * t)) (-c * Real.exp (q.1 - c * q.2)) q.2 := by
      convert ((hasDerivAt_const q.2 q.1).fun_sub ((hasDerivAt_id' q.2).const_mul c)).exp using 1
      ring
    exact hd.deriv
  have hpx_mul : partialX (fun r ↦ -c * expTravelingSol c r) = fun r ↦ -c * expTravelingSol c r :=
    funext fun q ↦ by rw [partialX_def, deriv_const_mul_field (-c), ← partialX_def, hx]
  exact ⟨congrFun hx p, by rw [iterPartialX_two, hx, hx], by rw [iterPartialX_three, hx, hx, hx],
    congrFun ht p, by rw [ht, iterPartialX_two, hpx_mul, hpx_mul]⟩

/-- Every member `expTravelingSol c` solves the classical Novikov PDE everywhere on `ℝ × ℝ`. -/
theorem novikovResidual_expTravelingSol (c : ℝ) (p : ℝ × ℝ) :
    novikovResidual (expTravelingSol c) p = 0 := by
  rcases partials_expTravelingSol c p with ⟨hx, hx2, hx3, ht, htx2⟩
  rw [novikovResidual_def, hx, hx2, hx3, ht, htx2]; ring

/-! ### Surface fundamental forms, Bonnet lemma, and Novikov pseudospherical triads -/

/-- **Coframe fundamental forms (`\label{def2.1.2}`).** Linear independence of `(ω₁ p, ω₂ p)` gives
strict positive definiteness of `coframeFirstFundForm` and `II(v) = ω₁₃(v) ω₁(v) + ω₂₃(v) ω₂(v)`. -/
theorem coframe_fundamentalForms_of_linearIndependent {ω₁ ω₂ ω₁₃ ω₂₃ : Ω¹} {p : ℝ × ℝ}
    (hli : LinearIndependent ℝ ![ω₁ p, ω₂ p]) :
    (∀ v : ℝ × ℝ, v ≠ 0 → 0 < coframeFirstFundForm ω₁ ω₂ p v) ∧
      ∀ v : ℝ × ℝ, coframeSecondFundForm ω₁ ω₂ ω₁₃ ω₂₃ p v =
        (ω₁₃ p (fun _ ↦ v)) * (ω₁ p (fun _ ↦ v)) + (ω₂₃ p (fun _ ↦ v)) * (ω₂ p (fun _ ↦ v)) :=
  ⟨(coframeFirstFundForm_pos_iff_wedge_ne_zero ω₁ ω₂ p).mpr
      ((wedge_ne_zero_iff_linearIndependent ω₁ ω₂ p).mpr hli), fun _ ↦ by rfl⟩

/-- **Bonnet's local surface theorem (`\label{lemma2.1}`).** Five `C¹` planar one-forms determine a
local `C²` surface in `ℝ³` unique up to rigid motion iff `ω₁ ∧ ω₂ ≠ 0` and `(2.2.3)`–`(2.2.5)`
hold. -/
theorem bonnet_surface_iff_coframe_and_structure {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ : Ω¹} (hω₁ : ContDiffOn ℝ 1 ω₁ U) (hω₂ : ContDiffOn ℝ 1 ω₂ U)
    (hω₁₂ : ContDiffOn ℝ 1 ω₁₂ U) (hω₁₃ : ContDiffOn ℝ 1 ω₁₃ U) (hω₂₃ : ContDiffOn ℝ 1 ω₂₃ U) :
    ((∀ p₀ ∈ U, ∃ W ⊆ U, IsOpen W ∧ IsConnected W ∧ p₀ ∈ W ∧
        ∃ σ e₁ e₂ e₃ : ℝ × ℝ → ℝ³, RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) ∧
      (∀ W ⊆ U, IsOpen W → IsConnected W → ∀ σ e₁ e₂ e₃ σ' e₁' e₂' e₃' : ℝ × ℝ → ℝ³,
          RealizesSurfaceFrameOn W σ e₁ e₂ e₃ ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ →
          RealizesSurfaceFrameOn W σ' e₁' e₂' e₃' ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃ →
          ∃ (R : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (c : ℝ³), LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 ∧
            (∀ u v : ℝ³, R (InnerProductGeometry.cross3 u v) =
              InnerProductGeometry.cross3 (R u) (R v)) ∧
            ∀ p ∈ W, σ' p = R (σ p) + c ∧ e₁' p = R (e₁ p) ∧ e₂' p = R (e₂ p) ∧ e₃' p = R (e₃ p))) ↔
      (IsCoframeOn U ω₁ ω₂ ∧ IsSurfaceFrameFormsOn U ω₁ ω₂ ω₁₂ ω₁₃ ω₂₃) :=
  bonnet_local_surface_iff hU hω₁ hω₂ hω₁₂ hω₁₃ hω₂₃

/-- **Pseudospherical-type PDE predicate (`\label{def2.2}`)** on `U` relative to `Reg` and
`(ω₁, ω₂, ω₃)`. -/
def DescribesPseudosphericalSurfaceOn (U : Set (ℝ × ℝ))
    (Reg : Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → Prop) (E : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (ω₁ ω₂ ω₃ : (ℝ × ℝ → ℝ) → Ω¹) : Prop :=
  ∀ u : ℝ × ℝ → ℝ, Reg U u →
    ContDiffOn ℝ 1 (ω₁ u) U ∧ ContDiffOn ℝ 1 (ω₂ u) U ∧ ContDiffOn ℝ 1 (ω₃ u) U ∧
      (IsPseudosphericalTriadOn U (ω₁ u) (ω₂ u) (ω₃ u) ↔ ∀ p ∈ U, E u p = 0)

/-- Auxiliary quadratic expression `ψ := (4 / m₁) u u_x - 2 u_x² - 2 u²` (`\label{2.3.7}`). -/
def novikovPsi (m₁ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (4 / m₁) * u p * partialX u p - 2 * partialX u p ^ 2 - 2 * u p ^ 2
theorem novikovPsi_def (m₁ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    novikovPsi m₁ u p = (4 / m₁) * u p * partialX u p - 2 * partialX u p ^ 2 - 2 * u p ^ 2 := by rfl
@[simp] theorem novikovPsi_apply (m₁ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    novikovPsi m₁ u p = (4 / m₁) * u p * partialX u p - 2 * partialX u p ^ 2 - 2 * u p ^ 2 := by rfl

/-- First Novikov one-form `ω₁ = (u - u_{xx}) dx + (2 u (u - u_{xx}) + ψ) dt` (`\label{2.3.6}`). -/
def novikovOmega1 (m₁ : ℝ) (u : ℝ × ℝ → ℝ) : Ω¹ :=
  planeOneForm (fun p ↦ u p - iterPartialX 2 u p)
    (fun p ↦ 2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p)
theorem novikovOmega1_def (m₁ : ℝ) (u : ℝ × ℝ → ℝ) :
    novikovOmega1 m₁ u = planeOneForm (fun p ↦ u p - iterPartialX 2 u p)
      (fun p ↦ 2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p) := by rfl
@[simp] theorem coeffDx_novikovOmega1 (m₁ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDx (novikovOmega1 m₁ u) p = u p - iterPartialX 2 u p := by simp [novikovOmega1_def]
@[simp] theorem coeffDy_novikovOmega1 (m₁ : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDy (novikovOmega1 m₁ u) p = 2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p := by
  simp [novikovOmega1_def]

/-- Second Novikov one-form `ω₂` (`\label{2.3.6}`). -/
def novikovOmega2 (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) : Ω¹ :=
  planeOneForm (fun p ↦ μ * (u p - iterPartialX 2 u p) + ε * m₁ * Real.sqrt (1 + μ ^ 2))
    (fun p ↦ μ * (2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p))
theorem novikovOmega2_def (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) :
    novikovOmega2 m₁ μ ε u =
      planeOneForm (fun p ↦ μ * (u p - iterPartialX 2 u p) + ε * m₁ * Real.sqrt (1 + μ ^ 2))
        (fun p ↦ μ * (2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p)) := by rfl
@[simp] theorem coeffDx_novikovOmega2 (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDx (novikovOmega2 m₁ μ ε u) p =
      μ * (u p - iterPartialX 2 u p) + ε * m₁ * Real.sqrt (1 + μ ^ 2) := by simp [novikovOmega2_def]
@[simp] theorem coeffDy_novikovOmega2 (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDy (novikovOmega2 m₁ μ ε u) p =
      μ * (2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p) := by simp [novikovOmega2_def]

/-- Third Novikov (Levi-Civita) one-form `ω₃` (`\label{2.3.6}`). -/
def novikovOmega3 (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) : Ω¹ :=
  planeOneForm (fun p ↦ ε * Real.sqrt (1 + μ ^ 2) * (u p - iterPartialX 2 u p) + m₁ * μ)
    (fun p ↦ ε * Real.sqrt (1 + μ ^ 2) * (2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p))
theorem novikovOmega3_def (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) :
    novikovOmega3 m₁ μ ε u =
      planeOneForm (fun p ↦ ε * Real.sqrt (1 + μ ^ 2) * (u p - iterPartialX 2 u p) + m₁ * μ)
        (fun p ↦ ε * Real.sqrt (1 + μ ^ 2) *
          (2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p)) := by rfl
@[simp] theorem coeffDx_novikovOmega3 (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDx (novikovOmega3 m₁ μ ε u) p =
      ε * Real.sqrt (1 + μ ^ 2) * (u p - iterPartialX 2 u p) + m₁ * μ := by simp [novikovOmega3_def]
@[simp] theorem coeffDy_novikovOmega3 (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDy (novikovOmega3 m₁ μ ε u) p =
      ε * Real.sqrt (1 + μ ^ 2) * (2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p) := by
  simp [novikovOmega3_def]

/-- Linear `dx`-coefficient relation `f_{21} = μ f_{11} + η₂` (`\label{1.0.4}`). -/
theorem novikov_dx_linear_relation (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coeffDx (novikovOmega1 m₁ u) p = 1 * coeffDx (novikovOmega1 m₁ u) p + 0 ∧
      coeffDx (novikovOmega2 m₁ μ ε u) p =
        μ * coeffDx (novikovOmega1 m₁ u) p + ε * m₁ * Real.sqrt (1 + μ ^ 2) := by simp

/-- Affine decomposition `ω₂ = μ • ω₁ + (ε m₁ √(1 + μ²)) • dx`. -/
theorem novikovOmega2_eq_smul_add_dx (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) :
    novikovOmega2 m₁ μ ε u =
      μ • novikovOmega1 m₁ u + (ε * m₁ * Real.sqrt (1 + μ ^ 2)) • Prod.realPlaneDx := by
  funext p; rw [planeOneForm_eq_iff]; simp

/-- Affine decomposition `ω₃ = (ε √(1 + μ²)) • ω₁ + (m₁ μ) • dx`. -/
theorem novikovOmega3_eq_smul_add_dx (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) :
    novikovOmega3 m₁ μ ε u =
      (ε * Real.sqrt (1 + μ ^ 2)) • novikovOmega1 m₁ u + (m₁ * μ) • Prod.realPlaneDx := by
  funext p; rw [planeOneForm_eq_iff]; simp

/-- Universal coframe formulas `m₁ dx = s⁻¹ (-μ ω₁ + ω₂)` and `ω₃ = s⁻¹ (ω₁ + μ ω₂)` with
`s = ε √(1 + μ²)` (`ε ∈ {-1, 1}`). -/
theorem novikov_coframe_decomp {m₁ μ ε : ℝ} (hε : ε ∈ ({-1, 1} : Set ℝ)) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    let s := ε * Real.sqrt (1 + μ ^ 2)
    m₁ • Prod.realPlaneDx p = s⁻¹ • (-(μ • novikovOmega1 m₁ u p) + novikovOmega2 m₁ μ ε u p) ∧
      novikovOmega3 m₁ μ ε u p = s⁻¹ • (novikovOmega1 m₁ u p + μ • novikovOmega2 m₁ μ ε u p) := by
  intro s; have hε_ne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hpos : 0 < 1 + μ ^ 2 := by positivity
  have hrt_ne : Real.sqrt (1 + μ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos hpos)
  have hs_ne : s ≠ 0 := mul_ne_zero hε_ne hrt_ne
  have hs2 : s ^ 2 = 1 + μ ^ 2 := by dsimp [s]; rw [mul_pow, hε2, one_mul, Real.sq_sqrt hpos.le]
  refine ⟨?_, ?_⟩
  · rw [novikovOmega2_eq_smul_add_dx]
    simp only [Pi.add_apply, Pi.smul_apply, neg_add_cancel_left, smul_smul]
    congr 1; dsimp [s]; field_simp [hε_ne, hrt_ne]
  · rw [novikovOmega2_eq_smul_add_dx, novikovOmega3_eq_smul_add_dx]; ext v
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have h1 : s⁻¹ * (1 + μ * μ) = s := by rw [← sq, ← hs2]; field_simp [hs_ne]
    have h2 : s⁻¹ * (μ * (ε * m₁ * Real.sqrt (1 + μ ^ 2))) = m₁ * μ := by
      rw [show μ * (ε * m₁ * Real.sqrt (1 + μ ^ 2)) = s * (m₁ * μ) by dsimp [s]; ring,
        inv_mul_cancel_left₀ hs_ne]
    linear_combination (novikovOmega1 m₁ u p v) * h1.symm + (Prod.realPlaneDx p v) * h2.symm

/-- `C¹` regularity of `(novikovOmega1, novikovOmega2, novikovOmega3)` under `IsC31On U u`. -/
theorem contDiffOn_novikovForms {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (hu : IsC31On U u)
    (m₁ μ ε : ℝ) :
    ContDiffOn ℝ 1 (novikovOmega1 m₁ u) U ∧ ContDiffOn ℝ 1 (novikovOmega2 m₁ μ ε u) U ∧
      ContDiffOn ℝ 1 (novikovOmega3 m₁ μ ε u) U := by
  rw [isC31On_iff] at hu
  have hP : ContDiffOn ℝ 1 (fun p ↦ u p - iterPartialX 2 u p) U := hu.1.sub hu.2.2.1
  have hpsi : ContDiffOn ℝ 1 (novikovPsi m₁ u) U :=
    (((((contDiffOn_const (c := 4 / m₁)).mul hu.1).mul hu.2.1).sub
      ((contDiffOn_const (c := 2)).mul (hu.2.1.pow 2))).sub
        ((contDiffOn_const (c := 2)).mul (hu.1.pow 2))).congr fun p _ ↦ novikovPsi_def m₁ u p
  have hQ : ContDiffOn ℝ 1 (fun p ↦ 2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p) U :=
    (((contDiffOn_const (c := 2)).mul hu.1).mul hP).add hpsi
  refine ⟨contDiffOn_planeOneForm_iff.mpr ⟨hP.congr fun p _ ↦ coeffDx_novikovOmega1 m₁ u p,
      hQ.congr fun p _ ↦ coeffDy_novikovOmega1 m₁ u p⟩,
    contDiffOn_planeOneForm_iff.mpr
      ⟨(((contDiffOn_const (c := μ)).mul hP).add contDiffOn_const).congr
          fun p _ ↦ coeffDx_novikovOmega2 m₁ μ ε u p,
        ((contDiffOn_const (c := μ)).mul hQ).congr fun p _ ↦ coeffDy_novikovOmega2 m₁ μ ε u p⟩,
    contDiffOn_planeOneForm_iff.mpr
      ⟨(((contDiffOn_const (c := ε * Real.sqrt (1 + μ ^ 2))).mul hP).add contDiffOn_const).congr
          fun p _ ↦ coeffDx_novikovOmega3 m₁ μ ε u p,
        ((contDiffOn_const (c := ε * Real.sqrt (1 + μ ^ 2))).mul hQ).congr
          fun p _ ↦ coeffDy_novikovOmega3 m₁ μ ε u p⟩⟩

/-- Spatial `1`-periodicity of `(novikovOmega1, novikovOmega2, novikovOmega3)` under
`IsXPeriodic u`. -/
theorem novikovForms_xPeriodic {u : ℝ × ℝ → ℝ} (hu : IsXPeriodic u) (m₁ μ ε x t : ℝ) :
    novikovOmega1 m₁ u (x + 1, t) = novikovOmega1 m₁ u (x, t) ∧
      novikovOmega2 m₁ μ ε u (x + 1, t) = novikovOmega2 m₁ μ ε u (x, t) ∧
      novikovOmega3 m₁ μ ε u (x + 1, t) = novikovOmega3 m₁ μ ε u (x, t) := by
  have hux := hu.partialX x t; have huxx := hu.iterPartialX 2 x t
  have hpsi : novikovPsi m₁ u (x + 1, t) = novikovPsi m₁ u (x, t) := by
    rw [novikovPsi_def, novikovPsi_def, hu x t, hux]
  refine ⟨?_, ?_, ?_⟩ <;> (ext v; rw [apply_eq_coeffDx_mul_add_coeffDy_mul,
    apply_eq_coeffDx_mul_add_coeffDy_mul]; simp only [coeffDx_novikovOmega1, coeffDy_novikovOmega1,
      coeffDx_novikovOmega2, coeffDy_novikovOmega2, coeffDx_novikovOmega3, coeffDy_novikovOmega3,
      hu x t, huxx, hpsi])

private lemma extDeriv_smul_add_dx (c₁ c₂ : ℝ) {α : Ω¹} {p : ℝ × ℝ}
    (hα : DifferentiableAt ℝ α p) :
    extDeriv (c₁ • α + c₂ • Prod.realPlaneDx) p = c₁ • extDeriv α p := by
  have hdx0 : extDeriv Prod.realPlaneDx p = 0 := by
    have h : Prod.realPlaneDx = planeOneForm (fun _ ↦ 1) (fun _ ↦ 0) := by
      funext q; rw [planeOneForm_eq_iff]; simp
    rw [h, extDeriv_planeOneForm_of_differentiableAt (differentiableAt_const 1)
      (differentiableAt_const 0)]; simp
  have hd_dx :=
    (Prod.contDiff_realPlaneDx.contDiffAt (x := p) |>.differentiableAt one_ne_zero).const_smul c₂
  rw [extDeriv_add (hα.const_smul c₁) hd_dx, TauCeti.extDeriv_smul_field,
    TauCeti.extDeriv_smul_field, hdx0, smul_zero, add_zero]

private lemma extDeriv_novikovOmega1_coeff {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ}
    (hu : IsC31On U u) (m₁ : ℝ) {p : ℝ × ℝ} (hp : p ∈ U) :
    extDeriv (novikovOmega1 m₁ u) p =
      ((4 / m₁) * partialX u p ^ 2 + (4 / m₁) * u p * iterPartialX 2 u p -
        6 * partialX u p * iterPartialX 2 u p - 2 * u p * iterPartialX 3 u p -
        partialT u p + iterPartialX 2 (partialT u) p) •
        ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  have hc1 := (contDiffOn_novikovForms hu m₁ 0 1).1
  rw [novikovOmega1_def] at hc1 ⊢; rw [extDeriv_planeOneForm_of_contDiffOn hU hc1 hp]; congr 1
  rw [isC31On_iff] at hu; have hnhds := hU.mem_nhds hp
  have hxSlice {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U) :
      HasDerivAt (fun x ↦ g (x, p.2)) (partialX g p) p.1 := by
    have hd := (hg.differentiableOn one_ne_zero p hp).differentiableAt hnhds
    simpa [← partialX_eq_fderiv hd] using TauCeti.hasDerivAt_slice_left (s := p.1) (b := p.2) hd
  have htSlice {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g U) :
      HasDerivAt (fun t ↦ g (p.1, t)) (partialT g p) p.2 := by
    have hd := (hg.differentiableOn one_ne_zero p hp).differentiableAt hnhds
    simpa [← partialT_eq_fderiv hd] using TauCeti.hasDerivAt_slice_right (a := p.1) (t := p.2) hd
  have hQ_eq : (fun x ↦ 2 * u (x, p.2) * (u (x, p.2) - iterPartialX 2 u (x, p.2)) +
      novikovPsi m₁ u (x, p.2)) = fun x ↦ (4 / m₁) * u (x, p.2) * partialX u (x, p.2) -
        2 * partialX u (x, p.2) ^ 2 - 2 * u (x, p.2) * iterPartialX 2 u (x, p.2) := by
    funext x; simp only [novikovPsi_def]; ring
  have h1 : HasDerivAt (fun x ↦ (4 / m₁) * u (x, p.2) * partialX u (x, p.2))
      ((4 / m₁) * partialX u p ^ 2 + (4 / m₁) * u p * iterPartialX 2 u p) p.1 := by
    convert (((hxSlice hu.1).const_mul (4 / m₁)).fun_mul (hxSlice hu.2.1)) using 1
    rw [iterPartialX_two]; ring
  have h2 : HasDerivAt (fun x ↦ 2 * partialX u (x, p.2) ^ 2)
      (4 * partialX u p * iterPartialX 2 u p) p.1 := by
    convert ((hxSlice hu.2.1).pow 2).const_mul 2 using 1; rw [iterPartialX_two]; ring
  have h3 : HasDerivAt (fun x ↦ 2 * u (x, p.2) * iterPartialX 2 u (x, p.2))
      (2 * partialX u p * iterPartialX 2 u p + 2 * u p * iterPartialX 3 u p) p.1 := by
    convert (((hxSlice hu.1).const_mul 2).fun_mul (hxSlice hu.2.2.1)) using 1
    rw [iterPartialX_succ 2]
  rw [hQ_eq, ((h1.fun_sub h2).fun_sub h3).deriv,
    ((htSlice hu.1).fun_sub (hu.2.2.2.2.2 p hp ▸ htSlice hu.2.2.1)).deriv]; ring

/-- **First Novikov structure residual (`\label{2.3.9}` repaired).** On open `U` under
`IsC31On U u`, `m₁ ∈ {-2, 1}`, and `ε ∈ {-1, 1}`,
`dω₁ - ω₃ ∧ ω₂ = (-novikovResidual u p) • (dx ∧ dt)`. -/
theorem extDeriv_novikovOmega1_sub_wedge {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ}
    (hu : IsC31On U u) {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ))
    (hε : ε ∈ ({-1, 1} : Set ℝ)) {p : ℝ × ℝ} (hp : p ∈ U) :
    extDeriv (novikovOmega1 m₁ u) p -
        (novikovOmega3 m₁ μ ε u p).wedge (novikovOmega2 m₁ μ ε u p) =
      (-novikovResidual u p) • ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq : Real.sqrt (1 + μ ^ 2) ^ 2 = 1 + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hm_id : 4 / m₁ - 2 * m₁ = 2 := by rcases hm₁ with rfl | rfl <;> norm_num
  have hm_ne : m₁ ≠ 0 := by rcases hm₁ with rfl | rfl <;> norm_num
  rw [extDeriv_novikovOmega1_coeff hU hu m₁ hp,
    wedge_eq_smul_realPlaneDx_wedge_realPlaneDy (novikovOmega3 m₁ μ ε u) (novikovOmega2 m₁ μ ε u) p,
    ← sub_smul]; congr 1
  simp only [coeffDx_novikovOmega3, coeffDy_novikovOmega2, coeffDy_novikovOmega3,
    coeffDx_novikovOmega2, novikovPsi_def, novikovResidual_def]
  linear_combination
    (m₁ * (2 * u p * (u p - iterPartialX 2 u p) +
        ((4 / m₁) * u p * partialX u p - 2 * partialX u p ^ 2 - 2 * u p ^ 2))) *
      (ε ^ 2 * hsq + (1 + μ ^ 2) * hε2) +
    (u p * partialX u p) * (mul_div_cancel₀ 4 hm_ne) +
    (partialX u p ^ 2 + u p * iterPartialX 2 u p) * hm_id

/-- **Second Novikov structure residual (`\label{2.3.9}` repaired).** On open `U` under
`IsC31On U u`, `m₁ ∈ {-2, 1}`, and `ε ∈ {-1, 1}`,
`dω₂ - ω₁ ∧ ω₃ = (-μ * novikovResidual u p) • (dx ∧ dt)`. -/
theorem extDeriv_novikovOmega2_sub_wedge {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ}
    (hu : IsC31On U u) {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ))
    (hε : ε ∈ ({-1, 1} : Set ℝ)) {p : ℝ × ℝ} (hp : p ∈ U) :
    extDeriv (novikovOmega2 m₁ μ ε u) p -
        (novikovOmega1 m₁ u p).wedge (novikovOmega3 m₁ μ ε u p) =
      (-μ * novikovResidual u p) • ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  have hd_ω₁ := ((contDiffOn_novikovForms hu m₁ μ ε).1.differentiableOn one_ne_zero p hp)
    |>.differentiableAt (hU.mem_nhds hp)
  have hd2 : extDeriv (novikovOmega2 m₁ μ ε u) p = μ • extDeriv (novikovOmega1 m₁ u) p := by
    rw [novikovOmega2_eq_smul_add_dx]; exact extDeriv_smul_add_dx _ _ hd_ω₁
  have hw : (novikovOmega1 m₁ u p).wedge (novikovOmega3 m₁ μ ε u p) =
      μ • ((novikovOmega3 m₁ μ ε u p).wedge (novikovOmega2 m₁ μ ε u p)) := by
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsq : Real.sqrt (1 + μ ^ 2) ^ 2 = 1 + μ ^ 2 := Real.sq_sqrt (by positivity)
    rw [wedge_eq_smul_realPlaneDx_wedge_realPlaneDy (novikovOmega1 m₁ u),
      wedge_eq_smul_realPlaneDx_wedge_realPlaneDy (novikovOmega3 m₁ μ ε u), smul_smul]; congr 1
    simp only [coeffDx_novikovOmega1, coeffDy_novikovOmega3, coeffDy_novikovOmega1,
      coeffDx_novikovOmega3, coeffDy_novikovOmega2, coeffDx_novikovOmega2]
    linear_combination (μ * m₁ * (2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p)) *
      (ε ^ 2 * hsq + (1 + μ ^ 2) * hε2)
  rw [hd2, hw, ← smul_sub, extDeriv_novikovOmega1_sub_wedge hU hu hm₁ hε hp, smul_smul]
  congr 1; ring

/-- **Third Novikov structure residual (`\label{2.3.9}` repaired).** On open `U` under
`IsC31On U u`, `m₁ ∈ {-2, 1}`, and `ε ∈ {-1, 1}`,
`dω₃ - ω₁ ∧ ω₂ = (-ε * √(1 + μ²) * novikovResidual u p) • (dx ∧ dt)`. -/
theorem extDeriv_novikovOmega3_sub_wedge {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ × ℝ → ℝ}
    (hu : IsC31On U u) {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ))
    (hε : ε ∈ ({-1, 1} : Set ℝ)) {p : ℝ × ℝ} (hp : p ∈ U) :
    extDeriv (novikovOmega3 m₁ μ ε u) p -
        (novikovOmega1 m₁ u p).wedge (novikovOmega2 m₁ μ ε u p) =
      (-ε * Real.sqrt (1 + μ ^ 2) * novikovResidual u p) •
        ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  let s := ε * Real.sqrt (1 + μ ^ 2)
  have hd_ω₁ := ((contDiffOn_novikovForms hu m₁ μ ε).1.differentiableOn one_ne_zero p hp)
    |>.differentiableAt (hU.mem_nhds hp)
  have hd3 : extDeriv (novikovOmega3 m₁ μ ε u) p = s • extDeriv (novikovOmega1 m₁ u) p := by
    rw [novikovOmega3_eq_smul_add_dx]; exact extDeriv_smul_add_dx _ _ hd_ω₁
  have hw : (novikovOmega1 m₁ u p).wedge (novikovOmega2 m₁ μ ε u p) =
      s • ((novikovOmega3 m₁ μ ε u p).wedge (novikovOmega2 m₁ μ ε u p)) := by
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
    have hsq : Real.sqrt (1 + μ ^ 2) ^ 2 = 1 + μ ^ 2 := Real.sq_sqrt (by positivity)
    rw [wedge_eq_smul_realPlaneDx_wedge_realPlaneDy (novikovOmega1 m₁ u),
      wedge_eq_smul_realPlaneDx_wedge_realPlaneDy (novikovOmega3 m₁ μ ε u), smul_smul]; congr 1
    simp only [coeffDx_novikovOmega1, coeffDy_novikovOmega2, coeffDy_novikovOmega1,
      coeffDx_novikovOmega2, coeffDx_novikovOmega3, coeffDy_novikovOmega3, s]
    linear_combination (ε * Real.sqrt (1 + μ ^ 2) * m₁ *
      (2 * u p * (u p - iterPartialX 2 u p) + novikovPsi m₁ u p)) *
      (ε ^ 2 * hsq + (1 + μ ^ 2) * hε2)
  rw [hd3, hw, ← smul_sub, extDeriv_novikovOmega1_sub_wedge hU hu hm₁ hε hp, smul_smul]
  congr 1; dsimp [s]; ring

/-- Chern–Tenenblat `2 × 2` curvature matrix `Σ = dΩ - Ω ∧ Ω` (`\label{2.3.5}`, `(2.3.10)`). -/
def novikovCurvatureMatrix (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) Λ² :=
  let Ω := pseudosphericalConnMatrix (novikovOmega1 m₁ u) (novikovOmega2 m₁ μ ε u)
    (novikovOmega3 m₁ μ ε u)
  Matrix.of fun i j ↦ extDeriv (Ω i j) p - ∑ k : Fin 2, (Ω i k p).wedge (Ω k j p)

/-- **Equivalence between `IsPseudosphericalTriadOn`, vanishing `𝔰𝔩(2, ℝ)` curvature `Σ`, and
`novikovResidual u = 0` (`\label{example2.1}`, `\label{2.3.10}`).** -/
theorem isPseudosphericalTriadOn_novikov_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ → ℝ} (hu : IsC31On U u) {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ))
    (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    (IsPseudosphericalTriadOn U (novikovOmega1 m₁ u) (novikovOmega2 m₁ μ ε u)
        (novikovOmega3 m₁ μ ε u) ↔ ∀ p ∈ U, novikovCurvatureMatrix m₁ μ ε u p = 0) ∧
    (IsPseudosphericalTriadOn U (novikovOmega1 m₁ u) (novikovOmega2 m₁ μ ε u)
        (novikovOmega3 m₁ μ ε u) ↔ ∀ p ∈ U, novikovResidual u p = 0) := by
  rcases contDiffOn_novikovForms hu m₁ μ ε with ⟨hc1, _, hc3⟩
  have hd1 (p) (hp : p ∈ U) := (hc1.differentiableOn one_ne_zero p hp).differentiableAt
    (hU.mem_nhds hp)
  have hd3 (p) (hp : p ∈ U) := (hc3.differentiableOn one_ne_zero p hp).differentiableAt
    (hU.mem_nhds hp)
  refine ⟨(isPseudosphericalTriadOn_iff_zero_curvature hd1 hd3).trans
      (forall₂_congr fun p _ ↦ ⟨fun h ↦ by ext i j v; simp [novikovCurvatureMatrix, h i j],
        fun h i j ↦ by
          simpa [novikovCurvatureMatrix, sub_eq_zero] using congrFun (congrFun h i) j⟩),
    isPseudosphericalTriadOn_iff.trans
      (forall₂_congr fun p hp ↦ ⟨fun ⟨h1, _, _⟩ ↦ ?_, fun h0 ↦ ⟨?_, ?_, ?_⟩⟩)⟩
  · have hr1 := extDeriv_novikovOmega1_sub_wedge (μ := μ) hU hu hm₁ hε hp
    rwa [h1, sub_self, eq_comm, smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff, neg_eq_zero] at hr1
  · have hr1 := extDeriv_novikovOmega1_sub_wedge (μ := μ) hU hu hm₁ hε hp
    rwa [h0, neg_zero, zero_smul, sub_eq_zero] at hr1
  · have hr2 := extDeriv_novikovOmega2_sub_wedge (μ := μ) hU hu hm₁ hε hp
    rwa [h0, mul_zero, zero_smul, sub_eq_zero] at hr2
  · have hr3 := extDeriv_novikovOmega3_sub_wedge (μ := μ) hU hu hm₁ hε hp
    rwa [h0, mul_zero, zero_smul, sub_eq_zero] at hr3

/-- The Novikov PDE is of pseudospherical type (`\label{def2.2}`) on every open `U ⊆ ℝ × ℝ`. -/
theorem describesPseudosphericalSurfaceOn_novikov {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    DescribesPseudosphericalSurfaceOn U IsC31On novikovResidual
      (novikovOmega1 m₁) (novikovOmega2 m₁ μ ε) (novikovOmega3 m₁ μ ε) := fun u hu ↦ by
  rcases contDiffOn_novikovForms hu m₁ μ ε with ⟨hc1, hc2, hc3⟩
  exact ⟨hc1, hc2, hc3, (isPseudosphericalTriadOn_novikov_iff hU hu hm₁ hε).2⟩

/-! ### Source discrepancy counterexamples for printed `(2.3.4)` and `(2.3.9)` -/

/-- The symmetric `2 × 2` matrix printed in `(2.3.4)` (`main.tex:363-366`). -/
def printedSymmetricConnMatrix (ω₁ ω₂ ω₃ : Ω¹) : Matrix (Fin 2) (Fin 2) Ω¹ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (1 / 2 : ℝ) • ω₂ | 0, 1 => (1 / 2 : ℝ) • (ω₁ - ω₃)
    | 1, 0 => (1 / 2 : ℝ) • (ω₁ - ω₃) | 1, 1 => -((1 / 2 : ℝ) • ω₂)

/-- **Erratum counterexample for printed `(2.3.4)`.** On `expTravelingSol 0` with `m₁ = -2, μ = 1,
ε = 1`, `novikovResidual = 0` and `IsPseudosphericalTriadOn` hold, yet `dΩ - Ω ∧ Ω ≠ 0` for the
printed symmetric matrix. -/
theorem erratum_printed_connMatrix_counterexample :
    let u := expTravelingSol 0
    let ω₁ := novikovOmega1 (-2) u; let ω₂ := novikovOmega2 (-2) 1 1 u
    let ω₃ := novikovOmega3 (-2) 1 1 u; let Ωp := printedSymmetricConnMatrix ω₁ ω₂ ω₃
    IsC31On univ u ∧ (∀ p, novikovResidual u p = 0) ∧ IsPseudosphericalTriadOn univ ω₁ ω₂ ω₃ ∧
      extDeriv (Ωp 0 0) (0, 0) - ∑ k : Fin 2, (Ωp 0 k (0, 0)).wedge (Ωp k 0 (0, 0)) ≠ 0 := by
  intro u ω₁ ω₂ ω₃ Ωp
  have hu : IsC31On univ u := isC31On_expTravelingSol 0
  have hres : ∀ p, novikovResidual u p = 0 := novikovResidual_expTravelingSol 0
  have htriad : IsPseudosphericalTriadOn univ ω₁ ω₂ ω₃ :=
    (isPseudosphericalTriadOn_novikov_iff isOpen_univ hu (by simp) (by simp)).2.mpr
      fun p _ ↦ hres p
  refine ⟨hu, hres, htriad, ?_⟩
  have hw0 : (∑ k : Fin 2, (Ωp 0 k (0, 0)).wedge (Ωp k 0 (0, 0))) = 0 := by
    simp [Ωp, printedSymmetricConnMatrix, Fin.sum_univ_two]
  rw [hw0, sub_zero]; change extDeriv ((1 / 2 : ℝ) • ω₂) (0, 0) ≠ 0
  rw [TauCeti.extDeriv_smul_field, (htriad (0, 0) trivial).2.1,
    wedge_eq_smul_realPlaneDx_wedge_realPlaneDy ω₁ ω₃, smul_smul, ne_eq,
    smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff]
  rcases partials_expTravelingSol 0 (0, 0) with ⟨hx, hx2, _, _, _⟩
  simp only [ω₁, ω₃, coeffDx_novikovOmega1, coeffDy_novikovOmega3, coeffDy_novikovOmega1,
    coeffDx_novikovOmega3, novikovPsi_def, hx, hx2, u, expTravelingSol_apply]; norm_num

/-- **Erratum counterexample for printed `(2.3.9)`.** On the smooth `1`-periodic function
`u(x, t) = t sin(2πx)` at `μ = 0, p₀ = (1/4, 0)`, `novikovResidual u p₀ = 1 + 4π² ≠ 0` while
`dω₂ - ω₁ ∧ ω₃ = 0` and `dω₁ - ω₃ ∧ ω₂ ≠ novikovResidual u p₀ • (dx ∧ dt)`. -/
theorem erratum_printed_residual_counterexample :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.2 * Real.sin (2 * Real.pi * p.1)
    let p₀ : ℝ × ℝ := (1 / 4, 0)
    IsC31On univ u ∧ IsXPeriodic u ∧ novikovResidual u p₀ = 1 + 4 * Real.pi ^ 2 ∧
      novikovResidual u p₀ ≠ 0 ∧
      extDeriv (novikovOmega2 1 0 1 u) p₀ -
          (novikovOmega1 1 u p₀).wedge (novikovOmega3 1 0 1 u p₀) ≠
        (novikovResidual u p₀) • ((Prod.realPlaneDx p₀).wedge (Prod.realPlaneDy p₀)) ∧
      extDeriv (novikovOmega1 1 u) p₀ -
          (novikovOmega3 1 0 1 u p₀).wedge (novikovOmega2 1 0 1 u p₀) ≠
        (novikovResidual u p₀) • ((Prod.realPlaneDx p₀).wedge (Prod.realPlaneDy p₀)) := by
  intro u p₀
  have hsmooth : ContDiff ℝ ∞ u :=
    contDiff_snd.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  have hu : IsC31On univ u := IsC31On.of_contDiff (hsmooth.of_le (by simp))
  have hper : IsXPeriodic u := fun x t ↦ by
    dsimp [u]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hut : ∀ x : ℝ, partialT u (x, 0) = Real.sin (2 * Real.pi * x) := fun x ↦ by
    rw [partialT_apply]; simp [u]
  have hut1 : ∀ x : ℝ, deriv (fun y ↦ Real.sin (2 * Real.pi * y)) x =
      Real.cos (2 * Real.pi * x) * (2 * Real.pi) := fun x ↦ by
    have hd : HasDerivAt (fun y ↦ Real.sin (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x := by
      convert ((hasDerivAt_id' x).const_mul (2 * Real.pi)).sin using 1; ring
    exact hd.deriv
  have hut2 : deriv (deriv fun y ↦ Real.sin (2 * Real.pi * y)) (1 / 4) = -(4 * Real.pi ^ 2) := by
    have hd := (((hasDerivAt_id' (1 / 4 : ℝ)).const_mul (2 * Real.pi)).cos).mul_const (2 * Real.pi)
    rw [(hd.congr_of_eventuallyEq (Filter.Eventually.of_forall hut1)).deriv,
      show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
  have hres_eq : novikovResidual u p₀ = 1 + 4 * Real.pi ^ 2 := by
    have htxx : iterPartialX 2 (partialT u) p₀ = -(4 * Real.pi ^ 2) := by
      simp only [iterPartialX_two, partialX_apply, p₀, hut]; exact hut2
    have hpt0 : partialT u p₀ = 1 := by
      rw [show p₀ = (1 / 4, 0) from rfl, hut,
        show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [novikovResidual_def, hpt0, htxx, show u p₀ = 0 by simp [u, p₀],
      show partialX u p₀ = 0 by simp [partialX_def, u, p₀]]; ring
  have hres_ne : novikovResidual u p₀ ≠ 0 := ne_of_gt (by rw [hres_eq]; positivity)
  refine ⟨hu, hper, hres_eq, hres_ne, ?_, ?_⟩
  · rw [extDeriv_novikovOmega2_sub_wedge (μ := 0) isOpen_univ hu (by simp) (by simp) trivial,
      neg_zero, zero_mul, zero_smul, ne_eq, eq_comm,
      smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff]; exact hres_ne
  · rw [extDeriv_novikovOmega1_sub_wedge (μ := 0) isOpen_univ hu (by simp) (by simp) trivial]
    intro heq
    have h0 : (-novikovResidual u p₀ - novikovResidual u p₀) •
        ((Prod.realPlaneDx p₀).wedge (Prod.realPlaneDy p₀)) = 0 := by rw [sub_smul, heq, sub_self]
    rw [smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff] at h0; exact hres_ne (by linarith)

/-! ### Generic vs. non-generic solutions (`\label{def2.3}`, `\label{2.3.11}`, `(example2.2)`) -/

/-- **Generic solution predicate (`\label{def2.3}`):** `ω₁ ∧ ω₂ ≠ 0` everywhere on `V`. -/
def IsNovikovGenericOn (V : Set (ℝ × ℝ)) (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  IsCoframeOn V (novikovOmega1 m₁ u) (novikovOmega2 m₁ μ ε u)
theorem isNovikovGenericOn_def (V : Set (ℝ × ℝ)) (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) :
    IsNovikovGenericOn V m₁ μ ε u ↔
      ∀ p ∈ V, (novikovOmega1 m₁ u p).wedge (novikovOmega2 m₁ μ ε u p) ≠ 0 := by rfl
@[simp] theorem isNovikovGenericOn_iff {V : Set (ℝ × ℝ)} {m₁ μ ε : ℝ} {u : ℝ × ℝ → ℝ} :
    IsNovikovGenericOn V m₁ μ ε u ↔
      ∀ p ∈ V, (novikovOmega1 m₁ u p).wedge (novikovOmega2 m₁ μ ε u p) ≠ 0 := by rfl

/-- **Non-generic solution predicate (`\label{def2.3}`):** `ω₁ ∧ ω₂ = 0` everywhere on `V`. -/
def IsNovikovNonGenericOn (V : Set (ℝ × ℝ)) (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ V, (novikovOmega1 m₁ u p).wedge (novikovOmega2 m₁ μ ε u p) = 0
theorem isNovikovNonGenericOn_def (V : Set (ℝ × ℝ)) (m₁ μ ε : ℝ) (u : ℝ × ℝ → ℝ) :
    IsNovikovNonGenericOn V m₁ μ ε u ↔
      ∀ p ∈ V, (novikovOmega1 m₁ u p).wedge (novikovOmega2 m₁ μ ε u p) = 0 := by rfl
@[simp] theorem isNovikovNonGenericOn_iff {V : Set (ℝ × ℝ)} {m₁ μ ε : ℝ} {u : ℝ × ℝ → ℝ} :
    IsNovikovNonGenericOn V m₁ μ ε u ↔
      ∀ p ∈ V, (novikovOmega1 m₁ u p).wedge (novikovOmega2 m₁ μ ε u p) = 0 := by rfl

/-- **Exact wedge product formula (`\label{2.3.11}`).** Whenever `m₁ ≠ 0`,
`(ω₁ ∧ ω₂)_p = (ε √(1 + μ²) (2 m₁ u u_{xx} - 4 u u_x + 2 m₁ u_x²)) • (dx ∧ dt)`. -/
theorem novikovOmega1_wedge_novikovOmega2 {m₁ : ℝ} (hm₁ : m₁ ≠ 0) (μ ε : ℝ)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (novikovOmega1 m₁ u p).wedge (novikovOmega2 m₁ μ ε u p) =
      (ε * Real.sqrt (1 + μ ^ 2) *
        (2 * m₁ * u p * iterPartialX 2 u p - 4 * u p * partialX u p + 2 * m₁ * partialX u p ^ 2)) •
        ((Prod.realPlaneDx p).wedge (Prod.realPlaneDy p)) := by
  rw [wedge_eq_smul_realPlaneDx_wedge_realPlaneDy (novikovOmega1 m₁ u)]; congr 1
  simp only [coeffDx_novikovOmega1, coeffDy_novikovOmega2, coeffDy_novikovOmega1,
    coeffDx_novikovOmega2, novikovPsi_def]
  linear_combination -(ε * Real.sqrt (1 + μ ^ 2) * u p * partialX u p) * (mul_div_cancel₀ 4 hm₁)

/-- Integrating-factor identity `(e^{-2x/m₁} (2 u u_x))_x =
(e^{-2x/m₁} / m₁) (2 m₁ u u_{xx} - 4 u u_x + 2 m₁ u_x²)` for any `C²` spatial slice. -/
theorem deriv_integratingFactor_novikovWedge {m₁ : ℝ} (hm₁ : m₁ ≠ 0) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 (fun x ↦ u (x, p.2)) p.1) :
    deriv (fun x ↦ Real.exp (-2 * x / m₁) * (2 * u (x, p.2) * partialX u (x, p.2))) p.1 =
      (Real.exp (-2 * p.1 / m₁) / m₁) * (2 * m₁ * u p * iterPartialX 2 u p -
        4 * u p * partialX u p + 2 * m₁ * partialX u p ^ 2) := by
  rcases partialX_sq_and_iter2 hu with ⟨hd0, hd1, _, _⟩
  have hexp : HasDerivAt (fun x ↦ Real.exp (-2 * x / m₁))
      ((-2 / m₁) * Real.exp (-2 * p.1 / m₁)) p.1 := by
    convert (((hasDerivAt_id' p.1).const_mul (-2)).div_const m₁).exp using 1; ring
  have hprod : HasDerivAt (fun x ↦ 2 * u (x, p.2) * partialX u (x, p.2))
      (2 * partialX u p ^ 2 + 2 * u p * iterPartialX 2 u p) p.1 := by
    convert ((hd0.const_mul 2).fun_mul hd1) using 1; ring
  rw [(hexp.fun_mul hprod).deriv]; field_simp [hm₁]; ring

private lemma nonGeneric_sqrt_exp_family {k m₁ a b δ : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ))
    (hkm : m₁ * k = 2) (hδ : δ ∈ ({-1, 1} : Set ℝ)) (μ : ℝ) :
    let U : Set (ℝ × ℝ) := {p | 0 < a * Real.exp (k * p.1) + b}
    let u : ℝ × ℝ → ℝ := fun p ↦ δ * Real.sqrt (a * Real.exp (k * p.1) + b)
    ∀ ε : ℝ, IsOpen U ∧ IsC31On U u ∧ (∀ p ∈ U, novikovResidual u p = 0) ∧
      IsNovikovNonGenericOn U m₁ μ ε u := by
  intro U u ε; have hm_ne : m₁ ≠ 0 := by rcases hm₁ with rfl | rfl <;> norm_num
  have hk_poly : k ^ 2 - k - 2 = 0 := by
    rcases hm₁ with rfl | rfl <;> [rw [show k = -1 by linarith]; rw [show k = 2 by linarith]] <;>
      norm_num
  have hδ2 : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hU_open : IsOpen U := isOpen_lt continuous_const
    (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).const_mul a).add
      continuous_const)
  have hrad_c : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ a * Real.exp (k * p.1) + b) :=
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))).add
      contDiff_const
  have hu_c31 : IsC31On U u := IsC31On.of_contDiffOn hU_open
    ((contDiffOn_const.mul (hrad_c.contDiffOn.sqrt fun _ (hp : 0 < _) ↦ ne_of_gt hp)).of_le
      (by simp))
  have hsq_u : ∀ x t, (x, t) ∈ U → u (x, t) ^ 2 = a * Real.exp (k * x) + b := fun x t hp ↦ by
    dsimp [u]; rw [mul_pow, hδ2, one_mul, Real.sq_sqrt (le_of_lt hp)]
  have hsq_d1 : ∀ p ∈ U, partialX (fun r ↦ u r ^ 2) p = k * a * Real.exp (k * p.1) := fun p hp ↦ by
    have hev : (fun x ↦ u (x, p.2) ^ 2) =ᶠ[𝓝 p.1] fun x ↦ a * Real.exp (k * x) + b := by
      filter_upwards [(hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp]
        with x hx using hsq_u x p.2 hx
    have hd : HasDerivAt (fun x ↦ a * Real.exp (k * x) + b) (k * a * Real.exp (k * p.1)) p.1 := by
      convert ((((hasDerivAt_id' p.1).const_mul k).exp).const_mul a).add_const b using 1; ring
    rw [partialX_def, (hd.congr_of_eventuallyEq hev).deriv]
  have hsq_d2 : ∀ p ∈ U, iterPartialX 2 (fun r ↦ u r ^ 2) p = k ^ 2 * a * Real.exp (k * p.1) := by
    intro p hp
    have hev : (fun x ↦ partialX (fun r ↦ u r ^ 2) (x, p.2)) =ᶠ[𝓝 p.1]
        fun x ↦ k * a * Real.exp (k * x) := by
      filter_upwards [(hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp]
        with x hx using hsq_d1 (x, p.2) hx
    have hd : HasDerivAt (fun x ↦ k * a * Real.exp (k * x)) (k ^ 2 * a * Real.exp (k * p.1))
        p.1 := by
      convert (((hasDerivAt_id' p.1).const_mul k).exp).const_mul (k * a) using 1; ring
    rw [iterPartialX_two, partialX_def, (hd.congr_of_eventuallyEq hev).deriv]
  have hpt : partialT u = fun _ ↦ 0 := funext fun p ↦ by simp [partialT_def, u]
  rw [isNovikovNonGenericOn_iff]; refine ⟨hU_open, hu_c31, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hx3 := (hu_c31.contDiffOn_three_slice hU_open p.2).contDiffAt
      ((hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp)
    rw [novikovResidual_eq_conservative hx3, hpt,
      show iterPartialX 2 (fun _ ↦ (0 : ℝ)) p = 0 by simp [iterPartialX_two, partialX_def],
      sub_zero, zero_sub, neg_eq_zero]
    have hev : (fun x ↦ 2 * u (x, p.2) ^ 2 + partialX (fun r ↦ u r ^ 2) (x, p.2) -
          iterPartialX 2 (fun r ↦ u r ^ 2) (x, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ 2 * b := by
      filter_upwards [(hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp]
        with x hx
      rw [hsq_u x p.2 hx, hsq_d1 (x, p.2) hx, hsq_d2 (x, p.2) hx]
      linear_combination -(a * Real.exp (k * x)) * hk_poly
    rw [partialX_def, Filter.EventuallyEq.deriv_eq hev, deriv_const]
  · rcases partialX_sq_and_iter2
      (((hu_c31.contDiffOn_three_slice hU_open p.2).of_le (m := 2) (by norm_num)).contDiffAt
        ((hU_open.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp)) with
      ⟨_, _, hd1, hd2⟩
    rw [novikovOmega1_wedge_novikovOmega2 hm_ne, smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff,
      show 2 * m₁ * u p * iterPartialX 2 u p - 4 * u p * partialX u p + 2 * m₁ * partialX u p ^ 2 =
        m₁ * iterPartialX 2 (fun r ↦ u r ^ 2) p - 2 * partialX (fun r ↦ u r ^ 2) p by
          rw [hd1, hd2]; ring,
      hsq_d1 p hp, hsq_d2 p hp,
      show m₁ * (k ^ 2 * a * Real.exp (k * p.1)) - 2 * (k * a * Real.exp (k * p.1)) = 0 by
        linear_combination (k * a * Real.exp (k * p.1)) * hkm, mul_zero]

/-- **First non-generic family (`m₁ = -2`, `\label{example2.2}`).** `u = δ √(a e^{-x} + b)` solves
`novikovResidual u = 0` and is non-generic on `{a e^{-x} + b > 0}`. -/
theorem nonGeneric_sqrt_neg_two {a b δ : ℝ} (hδ : δ ∈ ({-1, 1} : Set ℝ)) (μ ε : ℝ) :
    let U : Set (ℝ × ℝ) := {p | 0 < a * Real.exp (-p.1) + b}
    let u : ℝ × ℝ → ℝ := fun p ↦ δ * Real.sqrt (a * Real.exp (-p.1) + b)
    IsOpen U ∧ IsC31On U u ∧ (∀ p ∈ U, novikovResidual u p = 0) ∧
      IsNovikovNonGenericOn U (-2) μ ε u := by
  simpa using nonGeneric_sqrt_exp_family (k := -1) (m₁ := -2) (a := a) (b := b)
    (by simp) (by norm_num) hδ μ ε

/-- **Second non-generic family (`m₁ = 1`, `\label{example2.2}`).** `u = δ √(a e^{2x} + b)` solves
`novikovResidual u = 0` and is non-generic on `{a e^{2x} + b > 0}`. -/
theorem nonGeneric_sqrt_one {a b δ : ℝ} (hδ : δ ∈ ({-1, 1} : Set ℝ)) (μ ε : ℝ) :
    let U : Set (ℝ × ℝ) := {p | 0 < a * Real.exp (2 * p.1) + b}
    let u : ℝ × ℝ → ℝ := fun p ↦ δ * Real.sqrt (a * Real.exp (2 * p.1) + b)
    IsOpen U ∧ IsC31On U u ∧ (∀ p ∈ U, novikovResidual u p = 0) ∧
      IsNovikovNonGenericOn U 1 μ ε u :=
  nonGeneric_sqrt_exp_family (k := 2) (m₁ := 1) (a := a) (b := b) (by simp) (by norm_num) hδ μ ε

/-- **Third non-generic family (`m₁ = 1`, `\label{example2.2}`).** For any `f ∈ C¹(ℝ)`,
`u(x, t) = f(t) e^x` satisfies `IsC31On univ u`, solves `novikovResidual u = 0`, and is
non-generic. -/
theorem nonGeneric_exp_one {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (μ ε : ℝ) :
    let u : ℝ × ℝ → ℝ := fun p ↦ f p.2 * Real.exp p.1
    IsC31On univ u ∧ (∀ p, novikovResidual u p = 0) ∧ IsNovikovNonGenericOn univ 1 μ ε u := by
  intro u
  have hu_c1 : ContDiff ℝ 1 u := (hf.comp contDiff_snd).mul (Real.contDiff_exp.comp contDiff_fst)
  have hux_eq : partialX u = u := funext fun p ↦ by
    rw [partialX_def]; exact ((Real.hasDerivAt_exp p.1).const_mul (f p.2)).deriv
  have huxx_eq : iterPartialX 2 u = u := by rw [iterPartialX_two, hux_eq, hux_eq]
  have huxxx_eq : iterPartialX 3 u = u := by rw [iterPartialX_three, hux_eq, hux_eq, hux_eq]
  have hut_eq : partialT u = fun p ↦ deriv f p.2 * Real.exp p.1 := funext fun p ↦ by
    rw [partialT_def]; dsimp [u]
    exact ((hf.differentiable one_ne_zero p.2).hasDerivAt.mul_const (Real.exp p.1)).deriv
  have hut_x : partialX (partialT u) = partialT u := funext fun p ↦ by
    rw [hut_eq, partialX_def]; exact ((Real.hasDerivAt_exp p.1).const_mul (deriv f p.2)).deriv
  have hut_xx : iterPartialX 2 (partialT u) = partialT u := by rw [iterPartialX_two, hut_x, hut_x]
  rw [isC31On_iff, isNovikovNonGenericOn_iff]
  refine ⟨⟨hu_c1.contDiffOn, by rw [hux_eq]; exact hu_c1.contDiffOn,
    by rw [huxx_eq]; exact hu_c1.contDiffOn,
    fun t ↦ by rw [hut_eq]; exact ((contDiff_const (c := deriv f t)).mul Real.contDiff_exp)
      |>.contDiffOn,
    fun p _ ↦ by rw [hux_eq, hut_x], fun p _ ↦ by rw [huxx_eq, hut_xx]⟩, fun p ↦ ?_, fun p _ ↦ ?_⟩
  · rw [novikovResidual_def, hux_eq, huxx_eq, huxxx_eq, hut_xx]; ring
  · rw [novikovOmega1_wedge_novikovOmega2 one_ne_zero, hux_eq, huxx_eq,
      smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff]; ring

/-- **Integrating-factor ODE characterization of non-generic solutions on open sets.** -/
theorem isNovikovNonGenericOn_iff_ode {V : Set (ℝ × ℝ)} (hV : IsOpen V) {u : ℝ × ℝ → ℝ}
    (hu : IsC31On V u) {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ))
    (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    IsNovikovNonGenericOn V m₁ μ ε u ↔
      ∀ p ∈ V, deriv (fun x ↦ Real.exp (-2 * x / m₁) * (2 * u (x, p.2) * partialX u (x, p.2)))
        p.1 = 0 := by
  have hm_ne : m₁ ≠ 0 := by rcases hm₁ with rfl | rfl <;> norm_num
  have hs_ne : ε * Real.sqrt (1 + μ ^ 2) ≠ 0 := mul_ne_zero
    (by rcases hε with rfl | rfl <;> norm_num) (ne_of_gt (Real.sqrt_pos_of_pos (by positivity)))
  rw [isNovikovNonGenericOn_iff]; refine forall₂_congr fun p hp ↦ ?_
  have hx2 := ((hu.contDiffOn_three_slice hV p.2).of_le (m := 2) (by norm_num)).contDiffAt
    ((hV.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp)
  rw [novikovOmega1_wedge_novikovOmega2 hm_ne, smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff,
    deriv_integratingFactor_novikovWedge hm_ne hx2, mul_eq_zero_iff_left hs_ne,
    mul_eq_zero_iff_left (div_ne_zero (Real.exp_ne_zero _) hm_ne)]

/-- **Periodic rigidity of non-generic Novikov solutions (`\label{example2.2}`, `main.tex:435`).**
On `ℝ × J` (`J` nonempty connected open), a `1`-periodic `C^{3,1}` solution of
`novikovResidual u = 0` is non-generic (`m₁ ∈ {-2, 1}`, `ε ∈ {-1, 1}`) iff it is constant. -/
theorem novikov_periodic_nonGeneric_iff_const {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conn : IsConnected J) {u : ℝ × ℝ → ℝ} (hu : IsC31On ((univ : Set ℝ) ×ˢ J) u)
    (hper : IsXPeriodic u) (hsol : ∀ p ∈ (univ : Set ℝ) ×ˢ J, novikovResidual u p = 0)
    {m₁ μ ε : ℝ} (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    IsNovikovNonGenericOn ((univ : Set ℝ) ×ˢ J) m₁ μ ε u ↔
      ∃ c : ℝ, ∀ p ∈ (univ : Set ℝ) ×ˢ J, u p = c := by
  have hm_ne : m₁ ≠ 0 := by rcases hm₁ with rfl | rfl <;> norm_num
  refine ⟨fun hng ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hode := (isNovikovNonGenericOn_iff_ode (isOpen_univ.prod hJ_open) hu hm₁ hε).mp hng
    have hslice_const : ∀ t ∈ J, ∀ x : ℝ, u (x, t) = u (0, t) := by
      intro t ht
      let g : ℝ → ℝ := fun x ↦ Real.exp (-2 * x / m₁) * (2 * u (x, t) * partialX u (x, t))
      have hu_c3 : ContDiff ℝ 3 (fun x ↦ u (x, t)) := contDiffOn_univ.mp
        ((hu.contDiffOn_three_slice (isOpen_univ.prod hJ_open) t).mono fun _ _ ↦ ⟨trivial, ht⟩)
      have hd_c2 : ContDiff ℝ 2 (deriv fun x ↦ u (x, t)) :=
        (contDiff_succ_iff_deriv.mp hu_c3).2.2
      have hg_diff : Differentiable ℝ g := by
        dsimp [g, partialX]
        exact ((Real.contDiff_exp.comp (((contDiff_const (c := -2)).mul contDiff_id).div_const
          m₁)).mul (((contDiff_const (c := 2)).mul (hu_c3.of_le (m := 2) (by norm_num))).mul
            hd_c2)).differentiable (by norm_num)
      have hg_const : ∀ x : ℝ, g x = g 0 := fun x ↦
        isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
          (fun y _ ↦ (hg_diff y).differentiableWithinAt)
          (fun y _ ↦ hode (y, t) ⟨trivial, ht⟩) trivial trivial
      have hg1 : g 1 = Real.exp (-2 / m₁) * g 0 := by
        dsimp [g]; rw [show (1 : ℝ) = 0 + 1 by ring, hper 0 t, hper.partialX 0 t]; simp [mul_assoc]
      have hexp_ne : Real.exp (-2 / m₁) - 1 ≠ 0 := fun h ↦ by
        have hlog := congrArg Real.log (sub_eq_zero.mp h)
        rw [Real.log_exp, Real.log_one] at hlog; exact div_ne_zero (by norm_num) hm_ne hlog
      have hg0 : g 0 = 0 := (mul_eq_zero.mp (show (Real.exp (-2 / m₁) - 1) * g 0 = 0 by
        linear_combination hg1.symm + hg_const 1)).resolve_left hexp_ne
      have prod_zero : ∀ x : ℝ, 2 * u (x, t) * deriv (fun y ↦ u (y, t)) x = 0 := fun x ↦ by
        have hg_eq : g x = 0 := (hg_const x).trans hg0
        dsimp [g, partialX] at hg_eq
        exact (mul_eq_zero.mp hg_eq).resolve_left (Real.exp_ne_zero _)
      have hsq_const : ∀ x : ℝ, u (x, t) ^ 2 = u (0, t) ^ 2 := fun x ↦
        isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
          (fun y _ ↦ ((hu_c3.differentiable (by norm_num) y).pow 2).differentiableWithinAt)
          (fun y _ ↦ by
            have hd : HasDerivAt (fun z ↦ u (z, t) ^ 2)
                (2 * u (y, t) * deriv (fun z ↦ u (z, t)) y) y := by
              convert (hu_c3.differentiable (by norm_num) y).hasDerivAt.pow 2 using 1; ring
            exact hd.deriv.trans (prod_zero y)) trivial trivial
      intro x; by_cases hu0 : u (0, t) = 0
      · rw [hu0]; exact sq_eq_zero_iff.mp ((hsq_const x).trans (by simp [hu0]))
      · by_contra hne
        have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_const x)).resolve_left hne
        have h0_mem : (0 : ℝ) ∈ uIcc (u (0, t)) (u (x, t)) := by
          rw [hneg]; rcases lt_or_gt_of_ne hu0 with hlt | hgt <;>
            exact ⟨by simp [le_of_lt ‹_›], by simp [le_of_lt ‹_›]⟩
        obtain ⟨z, _, hzu⟩ := intermediate_value_uIcc hu_c3.continuous.continuousOn h0_mem
        dsimp only at hzu; have hsqz := hsq_const z; rw [hzu] at hsqz
        exact hu0 (sq_eq_zero_iff.mp (by simpa using hsqz.symm))
    obtain ⟨t₀, ht₀⟩ := hJ_conn.nonempty
    refine ⟨u (0, t₀), fun p ⟨_, hpJ⟩ ↦ ?_⟩; rw [hslice_const p.2 hpJ p.1]
    have hut0 : ∀ t ∈ J, deriv (fun s ↦ u (0, s)) t = 0 := fun t ht ↦ by
      have hpt_indep : ∀ x : ℝ, partialT u (x, t) = partialT u (0, t) := fun x ↦ by
        rw [partialT_apply, partialT_apply]; exact Filter.EventuallyEq.deriv_eq (by
          filter_upwards [hJ_open.mem_nhds ht] with s hs using hslice_const s hs x)
      have hres0 := hsol (0, t) ⟨trivial, ht⟩
      have hux0 : partialX u (0, t) = 0 := by simp [partialX_apply, hslice_const t ht]
      rw [novikovResidual_def, hux0,
        show iterPartialX 2 u (0, t) = 0 by
          simp [iterPartialX_two, partialX_apply, hslice_const t ht],
        show iterPartialX 3 u (0, t) = 0 by
          simp [iterPartialX_three, partialX_apply, hslice_const t ht],
        show iterPartialX 2 (partialT u) (0, t) = 0 by
          simp [iterPartialX_two, partialX_apply, hpt_indep]] at hres0
      simpa [partialT_apply] using hres0
    have hu_c1 := (isC31On_iff.mp hu).1
    exact hJ_open.is_const_of_deriv_eq_zero hJ_conn.isPreconnected
      (fun t ht ↦ (TauCeti.hasDerivAt_slice_right (a := 0) (t := t)
        ((hu_c1.differentiableOn one_ne_zero (0, t) ⟨trivial, ht⟩).differentiableAt
          ((isOpen_univ.prod hJ_open).mem_nhds ⟨trivial, ht⟩))).differentiableAt
            |>.differentiableWithinAt) hut0 hpJ ht₀
  · rw [isNovikovNonGenericOn_iff]; intro p ⟨_, hpJ⟩
    have hx_c : ∀ x : ℝ, u (x, p.2) = c := fun x ↦ hc (x, p.2) ⟨trivial, hpJ⟩
    have hux : ∀ x : ℝ, partialX u (x, p.2) = 0 := fun x ↦ by simp [partialX_apply, hx_c]
    have huxx : iterPartialX 2 u p = 0 := by rw [iterPartialX_two, partialX_def]; simp [hux]
    rw [novikovOmega1_wedge_novikovOmega2 hm_ne, hux p.1, huxx,
      smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff]; ring

/-- **Existence of an open generic coframe and nonvanishing-gradient domain
(`main.tex:1009-1012`).** Every non-constant `1`-periodic `C^{3,1}` solution of
`novikovResidual u = 0` on `ℝ × J` admits a nonempty connected open subset `V ⊆ ℝ × J` with
`IsNovikovGenericOn V` and `(u_x, u_t) ≠ (0, 0)`. -/
theorem exists_open_coframe_of_periodic_nonconst {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_conn : IsConnected J) {u : ℝ × ℝ → ℝ} (hu : IsC31On ((univ : Set ℝ) ×ˢ J) u)
    (hper : IsXPeriodic u) (hsol : ∀ p ∈ (univ : Set ℝ) ×ˢ J, novikovResidual u p = 0)
    (hnonconst : ¬ ∃ c : ℝ, ∀ p ∈ (univ : Set ℝ) ×ˢ J, u p = c) {m₁ μ ε : ℝ}
    (hm₁ : m₁ ∈ ({-2, 1} : Set ℝ)) (hε : ε ∈ ({-1, 1} : Set ℝ)) :
    ∃ V ⊆ (univ : Set ℝ) ×ˢ J, IsOpen V ∧ IsConnected V ∧ IsNovikovGenericOn V m₁ μ ε u ∧
      (∀ p ∈ V, (partialX u p, partialT u p) ≠ (0, 0)) ∧
      IsPseudosphericalTriadOn V (novikovOmega1 m₁ u) (novikovOmega2 m₁ μ ε u)
        (novikovOmega3 m₁ μ ε u) := by
  let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ J; have hU_open : IsOpen U := isOpen_univ.prod hJ_open
  have hnot_ng := mt (novikov_periodic_nonGeneric_iff_const (μ := μ) hJ_open hJ_conn hu hper hsol
    hm₁ hε).mp hnonconst
  rw [isNovikovNonGenericOn_iff] at hnot_ng; push Not at hnot_ng; obtain ⟨p₀, hp₀U, hw₀⟩ := hnot_ng
  rcases contDiffOn_novikovForms hu m₁ μ ε with ⟨hc1, hc2, _⟩
  have hdet_cont : ContinuousOn (fun p ↦
      coeffDx (novikovOmega1 m₁ u) p * coeffDy (novikovOmega2 m₁ μ ε u) p -
        coeffDy (novikovOmega1 m₁ u) p * coeffDx (novikovOmega2 m₁ μ ε u) p) U :=
    ((contDiffOn_planeOneForm_iff.mp hc1).1.continuousOn.mul
      (contDiffOn_planeOneForm_iff.mp hc2).2.continuousOn).sub
      ((contDiffOn_planeOneForm_iff.mp hc1).2.continuousOn.mul
        (contDiffOn_planeOneForm_iff.mp hc2).1.continuousOn)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU_open.mem_nhds hp₀U)
    ((hdet_cont.continuousAt (hU_open.mem_nhds hp₀U)).eventually_ne
      ((wedge_ne_zero_iff_det_ne_zero _ _ p₀).mp hw₀)))
  let B₁ := Metric.ball p₀ r₁; have hp₀B₁ : p₀ ∈ B₁ := Metric.mem_ball_self hr₁_pos
  have hu_c1 := (isC31On_iff.mp hu).1
  have hex_grad : ∃ p₁ ∈ B₁, (partialX u p₁, partialT u p₁) ≠ (0, 0) := by
    by_contra hall; push Not at hall
    have hf0 : ∀ q ∈ B₁, fderiv ℝ u q = 0 := fun q hq ↦ by
      have hd := (hu_c1.differentiableOn one_ne_zero q (hr₁ hq).1).differentiableAt
        (hU_open.mem_nhds (hr₁ hq).1)
      ext
      · simpa [← partialX_eq_fderiv hd] using (Prod.ext_iff.mp (hall q hq)).1
      · simpa [← partialT_eq_fderiv hd] using (Prod.ext_iff.mp (hall q hq)).2
    have hc_B₁ : ∀ q ∈ B₁, u q = u p₀ := fun q hq ↦
      Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p₀ r₁).isPreconnected
        (hu_c1.differentiableOn one_ne_zero |>.mono fun z hz ↦ (hr₁ hz).1) hf0 hq hp₀B₁
    have hS : IsOpen {x | (x, p₀.2) ∈ B₁} :=
      Metric.isOpen_ball.preimage (continuous_id.prodMk continuous_const)
    have hux_B₁ : ∀ x, (x, p₀.2) ∈ B₁ → partialX u (x, p₀.2) = 0 := fun x hx ↦
      (partialX_apply u x p₀.2).trans ((Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hS.mem_nhds hx] with y hy using hc_B₁ (y, p₀.2) hy)).trans
          (deriv_const x (u p₀)))
    have huxx0 : iterPartialX 2 u p₀ = 0 := by
      rw [iterPartialX_two, partialX_def]; exact (Filter.EventuallyEq.deriv_eq (by
        filter_upwards [hS.mem_nhds hp₀B₁] with y hy using hux_B₁ y hy)).trans
          (deriv_const p₀.1 (0 : ℝ))
    have hm_ne : m₁ ≠ 0 := by rcases hm₁ with rfl | rfl <;> norm_num
    exact hw₀ (by rw [novikovOmega1_wedge_novikovOmega2 hm_ne, hux_B₁ p₀.1 hp₀B₁, huxx0,
      smul_wedge_realPlaneDx_realPlaneDy_eq_zero_iff]; ring)
  obtain ⟨p₁, hp₁B₁, hgrad₁⟩ := hex_grad
  rcases hu.continuousOn_partials hU_open with ⟨_, hc_ux, hc_ut, _⟩
  have hnhds₁ := hU_open.mem_nhds (hr₁ hp₁B₁).1
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem
    (Metric.isOpen_ball.mem_nhds hp₁B₁)
    (((hc_ux.continuousAt hnhds₁).prodMk (hc_ut.continuousAt hnhds₁)).eventually_ne hgrad₁))
  let V := Metric.ball p₁ r₂; have hV_U : V ⊆ U := fun p hp ↦ (hr₁ (hr₂ hp).1).1
  exact ⟨V, hV_U, Metric.isOpen_ball, (convex_ball p₁ r₂).isConnected
      ⟨p₁, Metric.mem_ball_self hr₂_pos⟩,
    isNovikovGenericOn_iff.mpr fun p hp ↦ (wedge_ne_zero_iff_det_ne_zero _ _ p).mpr
      (hr₁ (hr₂ hp).1).2,
    fun p hp ↦ (hr₂ hp).2,
    fun p hp ↦ (isPseudosphericalTriadOn_novikov_iff hU_open hu hm₁ hε).2.mpr hsol p (hV_U hp)⟩

end Papers.arxiv_2309_06291

end
