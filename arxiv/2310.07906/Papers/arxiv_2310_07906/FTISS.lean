module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhe Zhang, Jun Zheng, Guchuan Zhu,
   "Power Tracking Control of Heterogeneous Populations of TCLs with Partially Measured States",
   arXiv:2310.07906 (v1), https://arxiv.org/abs/2310.07906v1, DOI:
   https://doi.org/10.1109/ACCESS.2024.3392511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.IssLyapunov
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Section 2: Comparison Functions, Carathéodory ODEs, and Finite-Time ISS

This module formalizes Section 2 of Zhang, Zheng, and Zhu (`arXiv:2310.07906v1`):

1. **General class-$\mathcal{GKL}$ comparison functions** (`IsGeneralClassKL`): nonnegative
   functions $\beta : \mathbb{R}_{\ge 0} \times \mathbb{R}_{\ge 0} \to \mathbb{R}_{\ge 0}$ that
   belong to class $\mathcal{K}$ in the first argument at $t = 0$ and vanish in finite time for
   every $r > 0$. Classical $\mathcal{K}$, $\mathcal{K}_\infty$, $\mathcal{KL}$, and $\mathcal{L}$
   comparison classes are reused directly from `ODE.IsClassK`, `ODE.IsClassKInf`, `ODE.IsClassKL`,
   and `ODE.IsClassL`.
2. **Locally essentially bounded disturbances and Carathéodory trajectories**
   (`IsLocallyEssBounded`, `essSupNorm`, `IsCaratheodorySol`): $L^\infty_{\mathrm{loc}}$
   disturbance regularity on $[0, \infty)$, the truncated $(0, t)$ essential supremum norm, and
   absolutely continuous solutions of $\dot{z}(t) = f(z(t), d(t))$ with classical $C^1$ /
   continuously differentiable RHS constructors.
3. **Finite-time input-to-state stability and Lyapunov sufficiency** (`IsFTISS`,
   `IsFTISSLyapunov`, `ftiss_of_ftissLyapunov`): the finite-horizon FTISS definition, the $C^1$
   FTISS Lyapunov function characterization with sublinear exponent $\theta \in (0, 1)$, the
   proof of the FTISS Lyapunov lemma under standard Lean axioms, and a concrete one-dimensional
   signed power witness.

## Main declarations

- `IsGeneralClassKL`, `isGeneralClassKL_def`, `isGeneralClassKL_iff`.
- `IsLocallyEssBounded`, `essSupNorm`, `essSupNorm_zero`,
  `IsLocallyEssBounded.ae_norm_le_essSupNorm`.
- `IsCaratheodorySol`, `isCaratheodorySol_of_hasDerivAt_continuous`,
  `isCaratheodorySol_of_hasDerivWithinAt_continuous`.
- `IsFTISS`, `IsFTISSLyapunov`, `isFTISSLyapunov_real`, `ftiss_of_ftissLyapunov`,
  `ftissLyapunov_power_sign_witness`.

## Source correspondence

- `TCL_arxiv.tex` (`arXiv:2310.07906v1`, Section 2):
  - Lines 132, 175: `IsLocallyEssBounded`, `essSupNorm`.
  - Line 140 ($\mathcal{GKL}$): `IsGeneralClassKL`.
  - Lines 144–151: `IsCaratheodorySol`.
  - Lines 171–177: `IsFTISS`.
  - Lines 180–189: `IsFTISSLyapunov`.
  - Lines 194–198: `ftiss_of_ftissLyapunov`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2310_07906

/-! ## 1. General Class-GKL Comparison Functions -/

section Comparison

/-- General class-$\mathcal{GKL}$ comparison function (`TCL_arxiv.tex:140`): nonnegative on
$[0, \infty)^2$, class-$\mathcal{K}$ in the first argument at $t = 0$, and identically zero past a
state-dependent finite settling time $T \ge 0$ for every $r > 0$. -/
def IsGeneralClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ r t, 0 ≤ r → 0 ≤ t → 0 ≤ β r t) ∧
    ODE.IsClassK (fun r ↦ β r 0) ∧
    ∀ r, 0 < r → ∃ T ≥ (0 : ℝ), ∀ t ≥ T, β r t = 0

/-- Definitional equality for `IsGeneralClassKL`. -/
theorem isGeneralClassKL_def (β : ℝ → ℝ → ℝ) :
    IsGeneralClassKL β =
      ((∀ r t, 0 ≤ r → 0 ≤ t → 0 ≤ β r t) ∧
        ODE.IsClassK (fun r ↦ β r 0) ∧
        ∀ r, 0 < r → ∃ T ≥ (0 : ℝ), ∀ t ≥ T, β r t = 0) :=
  (rfl)

/-- Characterization of `IsGeneralClassKL`. -/
@[simp, grind =]
theorem isGeneralClassKL_iff {β : ℝ → ℝ → ℝ} :
    IsGeneralClassKL β ↔
      (∀ r t, 0 ≤ r → 0 ≤ t → 0 ≤ β r t) ∧
        (ContinuousOn (fun r ↦ β r 0) (Set.Ici 0) ∧ β 0 0 = 0 ∧
          StrictMonoOn (fun r ↦ β r 0) (Set.Ici 0)) ∧
        ∀ r, 0 < r → ∃ T ≥ (0 : ℝ), ∀ t ≥ T, β r t = 0 :=
  Iff.rfl

namespace IsGeneralClassKL

variable {β : ℝ → ℝ → ℝ}

/-- Nonnegativity of a general class-$\mathcal{GKL}$ function on $[0, \infty)^2$. -/
theorem nonneg (h : IsGeneralClassKL β) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ β r t :=
  h.1 r t hr ht

/-- At $t = 0$, a general class-$\mathcal{GKL}$ function belongs to `ODE.IsClassK`. -/
theorem isClassK_zero (h : IsGeneralClassKL β) : ODE.IsClassK (fun r ↦ β r 0) :=
  h.2.1

/-- Finite settling time property of a general class-$\mathcal{GKL}$ function for $r > 0$. -/
theorem exists_settlingTime (h : IsGeneralClassKL β) {r : ℝ} (hr : 0 < r) :
    ∃ T ≥ (0 : ℝ), ∀ t ≥ T, β r t = 0 :=
  h.2.2 r hr

end IsGeneralClassKL

end Comparison

/-! ## 2. Locally Essentially Bounded Inputs and Truncated Sup Norms -/

section DisturbanceSpaces

variable {W : Type*} [NormedAddCommGroup W]

/-- Local essential boundedness on $[0, \infty)$
($L^\infty_{\mathrm{loc}}(\mathbb{R}_{\ge 0}; W)$, `TCL_arxiv.tex:132`): `d` belongs to
$L^\infty$ on every compact interval $[0, T]$ with $T \ge 0$. -/
def IsLocallyEssBounded (d : ℝ → W) : Prop :=
  ∀ T : ℝ, 0 ≤ T → MeasureTheory.MemLp d ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 T))

/-- Definitional equality for `IsLocallyEssBounded`. -/
theorem isLocallyEssBounded_def (d : ℝ → W) :
    IsLocallyEssBounded d =
      (∀ T : ℝ, 0 ≤ T →
        MeasureTheory.MemLp d ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 T))) :=
  (rfl)

/-- Characterization of `IsLocallyEssBounded`. -/
theorem isLocallyEssBounded_iff {d : ℝ → W} :
    IsLocallyEssBounded d ↔
      ∀ T : ℝ, 0 ≤ T →
        MeasureTheory.MemLp d ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 T)) :=
  Iff.rfl

/-- Every function continuous on $[0, \infty)$ is locally essentially bounded. -/
theorem IsLocallyEssBounded.of_continuousOn {d : ℝ → W} (hd : ContinuousOn d (Set.Ici 0)) :
    IsLocallyEssBounded d := by
  intro T hT
  have hd_Icc : ContinuousOn d (Set.Icc 0 T) := hd.mono Set.Icc_subset_Ici_self
  have hmeas : AEStronglyMeasurable d (MeasureTheory.volume.restrict (Set.Icc 0 T)) :=
    hd_Icc.aestronglyMeasurable measurableSet_Icc
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩
    (continuous_norm.comp_continuousOn hd_Icc)
  refine MeasureTheory.memLp_top_of_bound hmeas ‖d t₀‖ ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
  exact ht₀ ht

/-- Every globally continuous function is locally essentially bounded on $[0, \infty)$. -/
theorem IsLocallyEssBounded.of_continuous {d : ℝ → W} (hd : Continuous d) :
    IsLocallyEssBounded d :=
  IsLocallyEssBounded.of_continuousOn hd.continuousOn

/-- Extract `MemLp d ⊤` on `[0, T]` from `IsLocallyEssBounded d`. -/
theorem IsLocallyEssBounded.memLp {d : ℝ → W} (hd : IsLocallyEssBounded d) {T : ℝ}
    (hT : 0 ≤ T) :
    MeasureTheory.MemLp d ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 T)) :=
  hd T hT

/-- Truncated essential supremum norm $\|d\|_{L^\infty(0, t)}$ (`TCL_arxiv.tex:132, 175`). -/
noncomputable def essSupNorm (d : ℝ → W) (t : ℝ) : ℝ :=
  (MeasureTheory.eLpNormEssSup d (MeasureTheory.volume.restrict (Set.Ioo 0 t))).toReal

/-- Definitional equality for `essSupNorm`. -/
theorem essSupNorm_def (d : ℝ → W) (t : ℝ) :
    essSupNorm d t =
      (MeasureTheory.eLpNormEssSup d (MeasureTheory.volume.restrict (Set.Ioo 0 t))).toReal :=
  (rfl)

/-- At `t = 0`, the truncated essential supremum norm vanishes. -/
@[simp]
theorem essSupNorm_zero (d : ℝ → W) : essSupNorm d 0 = 0 := by
  simp [essSupNorm_def]

/-- For `t ≤ 0`, the truncated essential supremum norm vanishes. -/
theorem essSupNorm_of_nonpos (d : ℝ → W) {t : ℝ} (ht : t ≤ 0) : essSupNorm d t = 0 := by
  simp [essSupNorm_def, Set.Ioo_eq_empty_of_le ht]

/-- Nonnegativity of `essSupNorm`. -/
theorem essSupNorm_nonneg (d : ℝ → W) (t : ℝ) : 0 ≤ essSupNorm d t :=
  ENNReal.toReal_nonneg

/-- Finiteness of `eLpNormEssSup` on `(0, t)` for a locally essentially bounded signal. -/
theorem IsLocallyEssBounded.eLpNormEssSup_Ioo_lt_top {d : ℝ → W} (hd : IsLocallyEssBounded d)
    (t : ℝ) :
    MeasureTheory.eLpNormEssSup d (MeasureTheory.volume.restrict (Set.Ioo 0 t)) < ⊤ := by
  rcases le_or_gt t 0 with ht | ht
  · simp [Set.Ioo_eq_empty_of_le ht]
  · have hmem : MeasureTheory.MemLp d ⊤ (MeasureTheory.volume.restrict (Set.Ioo 0 t)) :=
      (hd.memLp ht.le).mono_measure
        (MeasureTheory.Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
    rw [← MeasureTheory.eLpNorm_exponent_top hmem.aestronglyMeasurable]
    exact hmem.eLpNorm_lt_top

/-- Almost everywhere on `(0, t)`, `‖d s‖ ≤ essSupNorm d t`. -/
theorem IsLocallyEssBounded.ae_norm_le_essSupNorm {d : ℝ → W} (hd : IsLocallyEssBounded d)
    (t : ℝ) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo 0 t), ‖d s‖ ≤ essSupNorm d t := by
  have h_lt := hd.eLpNormEssSup_Ioo_lt_top t
  filter_upwards [MeasureTheory.ae_le_eLpNormEssSup (f := d)
    (μ := MeasureTheory.volume.restrict (Set.Ioo 0 t))] with s hs
  rw [essSupNorm_def, ← ofReal_norm] at *
  exact (ENNReal.ofReal_le_iff_le_toReal h_lt.ne).mp hs

/-- Monotonicity of `essSupNorm` in the horizon `t`. -/
theorem IsLocallyEssBounded.essSupNorm_mono {d : ℝ → W} (hd : IsLocallyEssBounded d)
    {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) :
    essSupNorm d t₁ ≤ essSupNorm d t₂ := by
  have hle :
      MeasureTheory.eLpNormEssSup d (MeasureTheory.volume.restrict (Set.Ioo 0 t₁)) ≤
        MeasureTheory.eLpNormEssSup d (MeasureTheory.volume.restrict (Set.Ioo 0 t₂)) :=
    MeasureTheory.eLpNormEssSup_mono_measure d
      (MeasureTheory.Measure.restrict_mono (Set.Ioo_subset_Ioo_right h12)
        le_rfl).absolutelyContinuous
  exact ENNReal.toReal_mono (hd.eLpNormEssSup_Ioo_lt_top t₂).ne hle

end DisturbanceSpaces

/-! ## 3. Carathéodory ODE Solutions and FTISS Definitions -/

section CaratheodoryAndFTISS

/-- Carathéodory forward solution on `[0, ∞)` to $\dot{z}(t) = f(z(t), d(t))$, $z(0) = z_0$
(`TCL_arxiv.tex:144-151`): `z 0 = z₀`, `z` is absolutely continuous on every `[0, T]` (`T ≥ 0`),
and `z` satisfies `HasDerivAt z (f (z t) (d t)) t` almost everywhere on `[0, ∞)`. -/
def IsCaratheodorySol {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → W → E) (d : ℝ → W) (z₀ : E) (z : ℝ → E) : Prop :=
  z 0 = z₀ ∧
    (∀ T : ℝ, 0 ≤ T → ODE.IsAbsolutelyContinuousOn z 0 T) ∧
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0), HasDerivAt z (f (z t) (d t)) t

/-- Definitional equality for `IsCaratheodorySol`. -/
theorem isCaratheodorySol_def {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → W → E) (d : ℝ → W) (z₀ : E) (z : ℝ → E) :
    IsCaratheodorySol f d z₀ z =
      (z 0 = z₀ ∧
        (∀ T : ℝ, 0 ≤ T → ODE.IsAbsolutelyContinuousOn z 0 T) ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0), HasDerivAt z (f (z t) (d t)) t) :=
  (rfl)

/-- Characterization of `IsCaratheodorySol`. -/
@[simp]
theorem isCaratheodorySol_iff {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → W → E} {d : ℝ → W} {z₀ : E} {z : ℝ → E} :
    IsCaratheodorySol f d z₀ z ↔
      z 0 = z₀ ∧
        (∀ T : ℝ, 0 ≤ T →
          ∃ v : ℝ → E, IntervalIntegrable v MeasureTheory.volume 0 T ∧
            ∀ t ∈ Set.Icc 0 T, z t = z 0 + ∫ s in (0 : ℝ)..t, v s) ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0), HasDerivAt z (f (z t) (d t)) t :=
  Iff.rfl

/-- Extract the initial condition `z 0 = z₀` from `IsCaratheodorySol`. -/
theorem IsCaratheodorySol.initial {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → W → E} {d : ℝ → W} {z₀ : E} {z : ℝ → E}
    (hz : IsCaratheodorySol f d z₀ z) : z 0 = z₀ :=
  hz.1

/-- Extract local absolute continuity on `[0, T]` from `IsCaratheodorySol`. -/
theorem IsCaratheodorySol.isAbsolutelyContinuousOn {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → W → E} {d : ℝ → W} {z₀ : E} {z : ℝ → E}
    (hz : IsCaratheodorySol f d z₀ z) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsAbsolutelyContinuousOn z 0 T :=
  hz.2.1 T hT

/-- Extract the almost-everywhere ODE derivative identity from `IsCaratheodorySol`. -/
theorem IsCaratheodorySol.ae_hasDerivAt {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → W → E} {d : ℝ → W} {z₀ : E} {z : ℝ → E}
    (hz : IsCaratheodorySol f d z₀ z) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici 0), HasDerivAt z (f (z t) (d t)) t :=
  hz.2.2

/-- A curve continuous on `[0, ∞)` with `HasDerivAt` on `(0, ∞)` and continuous right-hand side
`t ↦ f (z t) (d t)` on `[0, ∞)` is a Carathéodory solution. -/
theorem isCaratheodorySol_of_hasDerivAt_continuous {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → W → E} {d : ℝ → W} {z₀ : E} {z : ℝ → E}
    (hz0 : z 0 = z₀)
    (hz_cont : ContinuousOn z (Set.Ici 0))
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt z (f (z t) (d t)) t)
    (hrhs_cont : ContinuousOn (fun t ↦ f (z t) (d t)) (Set.Ici 0)) :
    IsCaratheodorySol f d z₀ z := by
  refine ⟨hz0, fun T hT ↦ ?_, ?_⟩
  · refine ⟨fun t ↦ f (z t) (d t), ?_, fun t ht ↦ ?_⟩
    · refine (hrhs_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hT]
      exact Set.Icc_subset_Ici_self
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp
      · have hint : IntervalIntegrable (fun s ↦ f (z s) (d s)) MeasureTheory.volume 0 t := by
          refine (hrhs_cont.mono ?_).intervalIntegrable
          rw [Set.uIcc_of_le ht_pos.le]
          exact Set.Icc_subset_Ici_self
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le
          (hz_cont.mono Set.Icc_subset_Ici_self) (fun s hs ↦ hderiv s hs.1) hint
        exact eq_add_of_sub_eq' hftc.symm
  · rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioi_ae_eq_Ici]
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    exact hderiv t ht

/-- A curve with `HasDerivWithinAt` on `[0, ∞)` and continuous right-hand side `t ↦ f (z t) (d t)`
on `[0, ∞)` is a Carathéodory solution. -/
theorem isCaratheodorySol_of_hasDerivWithinAt_continuous {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → W → E} {d : ℝ → W} {z₀ : E} {z : ℝ → E}
    (hz0 : z 0 = z₀)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt z (f (z t) (d t)) (Set.Ici 0) t)
    (hrhs_cont : ContinuousOn (fun t ↦ f (z t) (d t)) (Set.Ici 0)) :
    IsCaratheodorySol f d z₀ z :=
  isCaratheodorySol_of_hasDerivAt_continuous hz0
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht))
    hrhs_cont

/-- Finite-time input-to-state stability (FTISS, `TCL_arxiv.tex:171-177`): there exist
`β` (`IsGeneralClassKL`) and `ϑ` (`ODE.IsClassK`) such that every Carathéodory forward solution
with locally essentially bounded input `d` satisfies
`‖z t‖ ≤ β ‖z₀‖ t + ϑ (essSupNorm d t)` for all `t ≥ 0`. -/
def IsFTISS {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] (f : E → W → E) : Prop :=
  ∃ β ϑ, IsGeneralClassKL β ∧ ODE.IsClassK ϑ ∧
    ∀ z₀ : E, ∀ d : ℝ → W, IsLocallyEssBounded d → ∀ z : ℝ → E,
      IsCaratheodorySol f d z₀ z →
      ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ β ‖z₀‖ t + ϑ (essSupNorm d t)

/-- Definitional equality for `IsFTISS`. -/
theorem isFTISS_def {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] (f : E → W → E) :
    IsFTISS f =
      (∃ β ϑ, IsGeneralClassKL β ∧ ODE.IsClassK ϑ ∧
        ∀ z₀ : E, ∀ d : ℝ → W, IsLocallyEssBounded d → ∀ z : ℝ → E,
          IsCaratheodorySol f d z₀ z →
          ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ β ‖z₀‖ t + ϑ (essSupNorm d t)) :=
  (rfl)

/-- Characterization of `IsFTISS`. -/
theorem isFTISS_iff {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] {f : E → W → E} :
    IsFTISS f ↔
      ∃ β ϑ, IsGeneralClassKL β ∧ ODE.IsClassK ϑ ∧
        ∀ z₀ : E, ∀ d : ℝ → W, IsLocallyEssBounded d → ∀ z : ℝ → E,
          IsCaratheodorySol f d z₀ z →
          ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ β ‖z₀‖ t + ϑ (essSupNorm d t) :=
  Iff.rfl

/-- Finite-time ISS Lyapunov function (`TCL_arxiv.tex:180-189`): a $C^1$ nonnegative function
`V : E → ℝ` bounded above and below by class-$\mathcal{K}_\infty$ functions `μ₁, μ₂` satisfying
`fderiv ℝ V z (f z d) ≤ -c * (V z) ^ θ` whenever `χ ‖d‖ ≤ ‖z‖`, for some `χ ∈ K`, `c > 0`, and
`θ ∈ (0, 1)`. -/
def IsFTISSLyapunov {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] (f : E → W → E) (V : E → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ (∀ x : E, 0 ≤ V x) ∧
    ∃ μ₁ μ₂ χ, ODE.IsClassKInf μ₁ ∧ ODE.IsClassKInf μ₂ ∧ ODE.IsClassK χ ∧
      ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        (∀ x : E, μ₁ ‖x‖ ≤ V x ∧ V x ≤ μ₂ ‖x‖) ∧
        (∀ (z : E) (d : W), χ ‖d‖ ≤ ‖z‖ → (fderiv ℝ V z) (f z d) ≤ -c * (V z) ^ θ)

/-- Definitional equality for `IsFTISSLyapunov`. -/
theorem isFTISSLyapunov_def {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] (f : E → W → E) (V : E → ℝ) :
    IsFTISSLyapunov f V =
      (ContDiff ℝ 1 V ∧ (∀ x : E, 0 ≤ V x) ∧
        ∃ μ₁ μ₂ χ, ODE.IsClassKInf μ₁ ∧ ODE.IsClassKInf μ₂ ∧ ODE.IsClassK χ ∧
          ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
            (∀ x : E, μ₁ ‖x‖ ≤ V x ∧ V x ≤ μ₂ ‖x‖) ∧
            (∀ (z : E) (d : W), χ ‖d‖ ≤ ‖z‖ → (fderiv ℝ V z) (f z d) ≤ -c * (V z) ^ θ)) :=
  (rfl)

/-- Characterization of `IsFTISSLyapunov`. -/
theorem isFTISSLyapunov_iff {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] {f : E → W → E} {V : E → ℝ} :
    IsFTISSLyapunov f V ↔
      ContDiff ℝ 1 V ∧ (∀ x : E, 0 ≤ V x) ∧
        ∃ μ₁ μ₂ χ, ODE.IsClassKInf μ₁ ∧ ODE.IsClassKInf μ₂ ∧ ODE.IsClassK χ ∧
          ∃ c > (0 : ℝ), ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
            (∀ x : E, μ₁ ‖x‖ ≤ V x ∧ V x ≤ μ₂ ‖x‖) ∧
            (∀ (z : E) (d : W), χ ‖d‖ ≤ ‖z‖ → (fderiv ℝ V z) (f z d) ≤ -c * (V z) ^ θ) :=
  Iff.rfl

/-- One-dimensional constructor for `IsFTISSLyapunov` on `E = ℝ` using `HasDerivAt` and ordinary
multiplication `V' z * f z d`. -/
theorem isFTISSLyapunov_real {W : Type*} [NormedAddCommGroup W]
    {f : ℝ → W → ℝ} {V V' : ℝ → ℝ} {μ₁ μ₂ χ : ℝ → ℝ} {c θ : ℝ}
    (hV_deriv : ∀ z : ℝ, HasDerivAt V (V' z) z)
    (hV'_cont : Continuous V')
    (hV_nn : ∀ x : ℝ, 0 ≤ V x)
    (hμ₁ : ODE.IsClassKInf μ₁) (hμ₂ : ODE.IsClassKInf μ₂) (hχ : ODE.IsClassK χ)
    (hc : 0 < c) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hbounds : ∀ x : ℝ, μ₁ ‖x‖ ≤ V x ∧ V x ≤ μ₂ ‖x‖)
    (hdiss : ∀ (z : ℝ) (d : W), χ ‖d‖ ≤ ‖z‖ → V' z * f z d ≤ -c * (V z) ^ θ) :
    IsFTISSLyapunov f V := by
  have hcd : ContDiff ℝ 1 V := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun z ↦ (hV_deriv z).differentiableAt, ?_⟩
    have hderiv_eq : deriv V = V' := funext fun z ↦ (hV_deriv z).deriv
    rwa [hderiv_eq]
  refine ⟨hcd, hV_nn, μ₁, μ₂, χ, hμ₁, hμ₂, hχ, c, hc, θ, hθ, hbounds, fun z d hzd ↦ ?_⟩
  have hfderiv : fderiv ℝ V z = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V' z) :=
    (hV_deriv z).hasFDerivAt.fderiv
  rw [hfderiv, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul, mul_comm]
  exact hdiss z d hzd

end CaratheodoryAndFTISS

/-! ## 4. FTISS Lyapunov Lemma and Concrete Witness -/

section LyapunovTheorem

private lemma isClassK_congr_Ici {f g : ℝ → ℝ} (hg : ODE.IsClassK g)
    (hEq : ∀ r, 0 ≤ r → f r = g r) : ODE.IsClassK f :=
  ⟨hg.continuousOn.congr (fun r hr ↦ hEq r hr),
    by rw [hEq 0 le_rfl, hg.map_zero],
    fun r₁ hr₁ r₂ hr₂ hlt ↦ by rw [hEq r₁ hr₁, hEq r₂ hr₂]; exact hg.strictMonoOn hr₁ hr₂ hlt⟩

private lemma forall_gt_of_lyap_above {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] {f : E → W → E} {V : E → ℝ} {μ₂ χ : ℝ → ℝ} {c θ t D : ℝ}
    (hV_cd : ContDiff ℝ 1 V) (hV_nn : ∀ x : E, 0 ≤ V x)
    (hμ₂ : ODE.IsClassKInf μ₂) (hχ : ODE.IsClassK χ) (hc : 0 < c)
    (hV_bounds : ∀ x : E, V x ≤ μ₂ ‖x‖)
    (hV_diss : ∀ (z : E) (d : W), χ ‖d‖ ≤ ‖z‖ → (fderiv ℝ V z) (f z d) ≤ -c * (V z) ^ θ)
    {d : ℝ → W} (hd : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo 0 t), ‖d s‖ ≤ D)
    {z : ℝ → E} (hz_ac : ODE.IsAbsolutelyContinuousOn z 0 t)
    (hz_deriv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici 0), HasDerivAt z (f (z s) (d s)) s)
    (ht : 0 < t) (hD : 0 ≤ D) (hwt : μ₂ (χ D) < V (z t)) :
    ∀ s ∈ Set.Icc 0 t, μ₂ (χ D) < V (z s) := by
  let w : ℝ → ℝ := V ∘ z
  let M : ℝ := μ₂ (χ D)
  have hw_ac : AbsolutelyContinuousOnInterval w 0 t :=
    (hz_ac.absolutelyContinuousOnInterval ht.le).comp_of_contDiffAt
      (fun _ _ ↦ hV_cd.contDiffAt)
  have hw_cont : ContinuousOn w (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht.le] using hw_ac.continuousOn
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀_mem, hs₀_le⟩ := hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | w s ≤ M}
  have hS_closed : IsClosed S :=
    hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₁ : ℝ := sSup S
  have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem ⟨s₀, hs₀_mem, hs₀_le⟩ hS_bdd
  have ht₁_lt : t₁ < t := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
    have : w t ≤ M := heq ▸ ht₁_mem.2
    exact absurd this (not_le_of_gt hwt)
  have hgt_after : ∀ s ∈ Set.Ioc t₁ t, M < w s := fun s hs ↦ by_contra fun hle ↦
    not_le_of_gt hs.1 (le_csSup hS_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hle⟩)
  have hw_ac_sub : AbsolutelyContinuousOnInterval w t₁ t :=
    hw_ac.mono (by
      rw [Set.uIcc_of_le ht₁_lt.le, Set.uIcc_of_le ht.le]
      exact Set.Icc_subset_Icc ht₁_mem.1.1 le_rfl)
  have hderiv_nonpos : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc t₁ t), deriv w s ≤ 0 := by
    rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
    have hd_sub : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo t₁ t), ‖d s‖ ≤ D :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Ioo_left ht₁_mem.1.1) hd
    have hz_sub :
        ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo t₁ t), HasDerivAt z (f (z s) (d s)) s :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset
        (fun _ hs ↦ ht₁_mem.1.1.trans hs.1.le) hz_deriv
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo, hd_sub, hz_sub]
      with s hsmem hds hdz
    have hws_gt : M < w s := hgt_after s (Set.Ioo_subset_Ioc_self hsmem)
    have hχD_lt : χ D < ‖z s‖ :=
      hμ₂.isClassK.lt_of_apply_lt (hχ.nonneg hD) (norm_nonneg (z s))
        (hws_gt.trans_le (hV_bounds (z s)))
    have hχds_le : χ ‖d s‖ ≤ ‖z s‖ :=
      (hχ.monotoneOn (norm_nonneg (d s)) hD hds).trans hχD_lt.le
    have hdw : HasDerivAt w ((fderiv ℝ V (z s)) (f (z s) (d s))) s :=
      ((hV_cd.differentiable one_ne_zero (z s)).hasFDerivAt).comp_hasDerivAt s hdz
    rw [hdw.deriv]
    exact (hV_diss (z s) (d s) hχds_le).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.rpow_nonneg (hV_nn (z s)) θ))
  have hint_le : ∫ s in t₁..t, deriv w s ≤ ∫ _ in t₁..t, (0 : ℝ) :=
    intervalIntegral.integral_mono_ae_restrict ht₁_lt.le hw_ac_sub.intervalIntegrable_deriv
      intervalIntegrable_const hderiv_nonpos
  rw [hw_ac_sub.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hint_le
  change w t - w t₁ ≤ 0 at hint_le
  have : w t ≤ M := by linarith [ht₁_mem.2]
  exact absurd this (not_le_of_gt hwt)

/-- **FTISS Lyapunov sufficiency lemma** (`TCL_arxiv.tex:194-198`):
every system on a real normed space admitting an FTISS Lyapunov function is finite-time
input-to-state stable. -/
theorem ftiss_of_ftissLyapunov {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] (f : E → W → E) (V : E → ℝ) (hLyap : IsFTISSLyapunov f V) :
    IsFTISS f := by
  obtain ⟨hV_cd, hV_nn, μ₁, μ₂, χ, hμ₁, hμ₂, hχ, c, hc, θ, hθ, hV_bounds, hV_diss⟩ := hLyap
  let p : ℝ := 1 - θ
  have hp_pos : 0 < p := sub_pos.mpr hθ.2
  let β : ℝ → ℝ → ℝ := fun r t ↦
    ODE.classKInfInv μ₁ ((max ((μ₂ r) ^ p - c * p * t) 0) ^ p⁻¹)
  let ϑ : ℝ → ℝ := ODE.classKInfInv μ₁ ∘ μ₂ ∘ χ
  have hϑ : ODE.IsClassK ϑ :=
    (ODE.isClassKInf_classKInfInv hμ₁).isClassK.comp (hμ₂.isClassK.comp hχ)
  have hβ0 : ∀ r, 0 ≤ r → β r 0 = ODE.classKInfInv μ₁ (μ₂ r) := fun r hr ↦ by
    have hμ₂r_nn : 0 ≤ μ₂ r := hμ₂.isClassK.nonneg hr
    have hrpow_nn : 0 ≤ (μ₂ r) ^ p := Real.rpow_nonneg hμ₂r_nn p
    dsimp only [β]
    rw [mul_zero, sub_zero, max_eq_left hrpow_nn, ← Real.rpow_mul hμ₂r_nn,
      mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  have hβ : IsGeneralClassKL β := by
    refine ⟨fun r t _ _ ↦ ODE.classKInfInv_nonneg hμ₁ _, ?_, fun r hr ↦ ?_⟩
    · exact isClassK_congr_Ici ((ODE.isClassKInf_classKInfInv hμ₁).isClassK.comp hμ₂.isClassK)
        hβ0
    · have hμ₂r_nn : 0 ≤ μ₂ r := hμ₂.isClassK.nonneg hr.le
      refine ⟨(μ₂ r) ^ p / (c * p), by positivity, fun t ht ↦ ?_⟩
      have hcp_pos : 0 < c * p := mul_pos hc hp_pos
      have hmul_ge : (μ₂ r) ^ p ≤ c * p * t := by
        calc (μ₂ r) ^ p = c * p * ((μ₂ r) ^ p / (c * p)) :=
              (mul_div_cancel₀ _ hcp_pos.ne').symm
          _ ≤ c * p * t := mul_le_mul_of_nonneg_left ht hcp_pos.le
      dsimp only [β]
      rw [max_eq_right (sub_nonpos.mpr hmul_ge),
        Real.zero_rpow (inv_ne_zero hp_pos.ne'), ODE.classKInfInv_zero hμ₁]
  refine ⟨β, ϑ, hβ, hϑ, fun z₀ d hd z hz t ht ↦ ?_⟩
  let D : ℝ := essSupNorm d t
  have hD_nn : 0 ≤ D := essSupNorm_nonneg d t
  let M : ℝ := μ₂ (χ D)
  have hM_nn : 0 ≤ M := hμ₂.isClassK.nonneg (hχ.nonneg hD_nn)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hz0_le : μ₁ ‖z 0‖ ≤ μ₂ ‖z₀‖ := by
      rw [hz.initial]
      exact (hV_bounds z₀).1.trans (hV_bounds z₀).2
    have hnorm_le : ‖z 0‖ ≤ β ‖z₀‖ 0 := by
      rw [hβ0 ‖z₀‖ (norm_nonneg z₀)]
      exact (ODE.le_classKInfInv_iff hμ₁ (norm_nonneg (z 0))
        (hμ₂.isClassK.nonneg (norm_nonneg z₀))).mpr hz0_le
    linarith [hϑ.nonneg (essSupNorm_nonneg d 0)]
  · by_cases hwt_le : V (z t) ≤ M
    · have hnorm_le : ‖z t‖ ≤ ϑ D :=
        (ODE.le_classKInfInv_iff hμ₁ (norm_nonneg (z t)) hM_nn).mpr
          ((hV_bounds (z t)).1.trans hwt_le)
      linarith [hβ.nonneg (norm_nonneg z₀) ht]
    · push Not at hwt_le
      have hall_gt : ∀ s ∈ Set.Icc 0 t, M < V (z s) :=
        forall_gt_of_lyap_above hV_cd hV_nn hμ₂ hχ hc (fun x ↦ (hV_bounds x).2) hV_diss
          (hd.ae_norm_le_essSupNorm t) (hz.isAbsolutelyContinuousOn ht) hz.ae_hasDerivAt
          ht_pos hD_nn hwt_le
      let w : ℝ → ℝ := V ∘ z
      let u : ℝ → ℝ := fun s ↦ (w s) ^ p
      have hw_ac : AbsolutelyContinuousOnInterval w 0 t :=
        ((hz.isAbsolutelyContinuousOn ht).absolutelyContinuousOnInterval ht).comp_of_contDiffAt
          (fun _ _ ↦ hV_cd.contDiffAt)
      have hu_ac : AbsolutelyContinuousOnInterval u 0 t := by
        refine hw_ac.comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ p) fun y hy ↦ ?_
        rcases hy with ⟨s, hs, hws⟩
        rw [Set.uIcc_of_le ht] at hs
        have hws_pos : 0 < w s := lt_of_le_of_lt hM_nn (hall_gt s hs)
        exact Real.contDiffAt_rpow_const_of_ne (by linarith : y ≠ 0)
      have hu_deriv_le : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc 0 t),
          deriv u s ≤ -(c * p) := by
        rw [← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc]
        have hz_sub :
            ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo 0 t), HasDerivAt z (f (z s) (d s)) s :=
          MeasureTheory.ae_restrict_of_ae_restrict_of_subset
            (fun _ hs ↦ hs.1.le) hz.ae_hasDerivAt
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo,
          hd.ae_norm_le_essSupNorm t, hz_sub] with s hsmem hds hdz
        have hs_Icc : s ∈ Set.Icc 0 t := Set.Ioo_subset_Icc_self hsmem
        have hws_gt : M < w s := hall_gt s hs_Icc
        have hws_pos : 0 < w s := lt_of_le_of_lt hM_nn hws_gt
        have hχD_lt : χ D < ‖z s‖ :=
          hμ₂.isClassK.lt_of_apply_lt (hχ.nonneg hD_nn) (norm_nonneg (z s))
            (hws_gt.trans_le (hV_bounds (z s)).2)
        have hχds_le : χ ‖d s‖ ≤ ‖z s‖ :=
          (hχ.monotoneOn (norm_nonneg (d s)) hD_nn hds).trans hχD_lt.le
        have hdw : HasDerivAt w ((fderiv ℝ V (z s)) (f (z s) (d s))) s :=
          ((hV_cd.differentiable one_ne_zero (z s)).hasFDerivAt).comp_hasDerivAt s hdz
        have hdu : HasDerivAt u (p * (w s) ^ (p - 1) * (fderiv ℝ V (z s)) (f (z s) (d s))) s :=
          (hdw.rpow_const (Or.inl hws_pos.ne')).congr_deriv (by ring)
        rw [hdu.deriv]
        have hpow_nn : 0 ≤ p * (w s) ^ (p - 1) :=
          mul_nonneg hp_pos.le (Real.rpow_nonneg hws_pos.le _)
        have hpow_mul : (w s) ^ (p - 1) * (w s) ^ θ = 1 := by
          have hpθ : p - 1 + θ = 0 := by dsimp only [p]; ring
          rw [← Real.rpow_add hws_pos, hpθ, Real.rpow_zero]
        calc p * (w s) ^ (p - 1) * (fderiv ℝ V (z s)) (f (z s) (d s))
            ≤ p * (w s) ^ (p - 1) * (-c * (w s) ^ θ) :=
              mul_le_mul_of_nonneg_left (hV_diss (z s) (d s) hχds_le) hpow_nn
          _ = -(c * p) * ((w s) ^ (p - 1) * (w s) ^ θ) := by ring
          _ = -(c * p) := by rw [hpow_mul, mul_one]
      have hint_le : ∫ s in (0 : ℝ)..t, deriv u s ≤ ∫ _ in (0 : ℝ)..t, -(c * p) :=
        intervalIntegral.integral_mono_ae_restrict ht hu_ac.intervalIntegrable_deriv
          intervalIntegrable_const hu_deriv_le
      rw [hu_ac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        at hint_le
      have hu0_le : u 0 ≤ (μ₂ ‖z₀‖) ^ p := by
        dsimp only [u, w, Function.comp_apply]
        rw [hz.initial]
        exact Real.rpow_le_rpow (hV_nn z₀) (hV_bounds z₀).2 hp_pos.le
      have hut_le : (w t) ^ p ≤ max ((μ₂ ‖z₀‖) ^ p - c * p * t) 0 := by
        have h1 : u t ≤ u 0 - c * p * t := by linarith
        exact (h1.trans (by linarith)).trans (le_max_left _ _)
      have hwt_le_pow : w t ≤ (max ((μ₂ ‖z₀‖) ^ p - c * p * t) 0) ^ p⁻¹ := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hV_nn (z t)) p) hut_le
          (inv_nonneg.mpr hp_pos.le)
        rwa [← Real.rpow_mul (hV_nn (z t)), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hpow
      have hnorm_le : ‖z t‖ ≤ β ‖z₀‖ t :=
        (ODE.le_classKInfInv_iff hμ₁ (norm_nonneg (z t))
          (Real.rpow_nonneg (le_max_right _ _) _)).mpr ((hV_bounds (z t)).1.trans hwt_le_pow)
      linarith [hϑ.nonneg hD_nn]

/-- Concrete 1D FTISS Lyapunov and FTISS witness for $\dot{e} = -|e|^{1/2}\mathrm{sgn}(e) + d$
with quadratic Lyapunov function $V(e) = \frac{1}{2} e^2$. -/
theorem ftissLyapunov_power_sign_witness :
    let f : ℝ → ℝ → ℝ := fun e d ↦ -|e| ^ (1 / 2 : ℝ) * Real.sign e + d
    let V : ℝ → ℝ := fun e ↦ (1 / 2 : ℝ) * e ^ 2
    IsFTISSLyapunov f V ∧ IsFTISS f := by
  intro f V
  have hLyap : IsFTISSLyapunov f V := by
    refine isFTISSLyapunov_real (V' := fun z ↦ z)
      (μ₁ := fun r ↦ (1 / 2 : ℝ) * r ^ 2)
      (μ₂ := fun r ↦ (1 / 2 : ℝ) * r ^ 2)
      (χ := fun s ↦ 4 * s ^ 2)
      (c := (1 / 2 : ℝ)) (θ := (3 / 4 : ℝ))
      (fun z ↦ ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
      continuous_id (fun _ ↦ by positivity)
      ((ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num))
      ((ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num))
      ((ODE.isClassK_pow two_ne_zero).const_mul (by norm_num))
      (by norm_num) ⟨by norm_num, by norm_num⟩
      (fun x ↦ by simp [V, sq_abs]) ?_
    intro z d hzd
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hzd
    have hsign : z * Real.sign z = |z| := by
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · rw [Real.sign_of_neg hz, abs_of_neg hz]; ring
      · simp
      · rw [Real.sign_of_pos hz, abs_of_pos hz, mul_one]
    have hd_bound : 2 * |d| ≤ |z| ^ (1 / 2 : ℝ) := by
      have hsq : (2 * |d|) ^ 2 ≤ |z| := by linarith
      calc 2 * |d| = Real.sqrt ((2 * |d|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt |z| := Real.sqrt_le_sqrt hsq
        _ = |z| ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow |z|
    have hzd_le : z * d ≤ (1 / 2 : ℝ) * |z| ^ (1 / 2 : ℝ) * |z| := by
      calc z * d ≤ |z * d| := le_abs_self _
        _ = |z| * |d| := abs_mul z d
        _ = (1 / 2 : ℝ) * (2 * |d|) * |z| := by ring
        _ ≤ (1 / 2 : ℝ) * |z| ^ (1 / 2 : ℝ) * |z| := by
              gcongr
    have hVz_pow : (V z) ^ (3 / 4 : ℝ) ≤ |z| ^ (1 / 2 : ℝ) * |z| := by
      have hV_le : V z ≤ |z| ^ 2 := by
        dsimp only [V]
        rw [← sq_abs z]
        nlinarith [sq_nonneg |z|]
      have h1 : (V z) ^ (3 / 4 : ℝ) ≤ (|z| ^ 2) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by dsimp only [V]; positivity) hV_le (by norm_num)
      have h2 : (|z| ^ 2) ^ (3 / 4 : ℝ) = |z| ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast |z| 2, ← Real.rpow_mul (abs_nonneg z)]
        norm_num
      have h3 : |z| ^ (1 / 2 : ℝ) * |z| = |z| ^ (3 / 2 : ℝ) := by
        rcases eq_or_lt_of_le (abs_nonneg z) with hz0 | hz_pos
        · rw [← hz0]; norm_num
        · conv_lhs => rhs; rw [← Real.rpow_one |z|]
          rw [← Real.rpow_add hz_pos]
          norm_num
      linarith
    calc z * f z d
        = -|z| ^ (1 / 2 : ℝ) * (z * Real.sign z) + z * d := by dsimp only [f]; ring
      _ = -|z| ^ (1 / 2 : ℝ) * |z| + z * d := by rw [hsign]
      _ ≤ -|z| ^ (1 / 2 : ℝ) * |z| + (1 / 2 : ℝ) * |z| ^ (1 / 2 : ℝ) * |z| := by linarith
      _ = -(1 / 2 : ℝ) * (|z| ^ (1 / 2 : ℝ) * |z|) := by ring
      _ ≤ -(1 / 2 : ℝ) * (V z) ^ (3 / 4 : ℝ) := by linarith
  exact ⟨hLyap, ftiss_of_ftissLyapunov f V hLyap⟩

end LyapunovTheorem

end Papers.arxiv_2310_07906
