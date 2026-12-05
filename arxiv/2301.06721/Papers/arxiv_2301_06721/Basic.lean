module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Lin, Jinhong Yuan, "On Delay-Doppler
   Plane Orthogonal Pulse", arXiv:2301.06721 (v1), https://arxiv.org/abs/2301.06721, DOI:
   https://doi.org/10.1109/GLOBECOM48099.2022.10001406. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Ambiguity
public import PaperLib.Analysis.Gabor.Basic
public import PaperLib.Analysis.Gabor.BiorthogonalDensity
public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Weyl-Heisenberg Sets, Cross-Ambiguity, and Local (Bi)Orthogonality Foundations

This module provides the core definitions, `Gabor` / `L²(ℝ, ℂ)` interoperability bridges,
multi-carrier / ODDM demodulation and Parseval identities, and Section IV-A cross-ambiguity
characterization for Hai Lin and Jinhong Yuan, *"On Delay-Doppler Plane Orthogonal Pulse"*
(`arXiv:2301.06721v1`).

## Main declarations

- `Papers.«arxiv-2301.06721».kroneckerDelta`, `Papers.«arxiv-2301.06721».rectPulse`,
  `Papers.«arxiv-2301.06721».symbolPeriod`, `Papers.«arxiv-2301.06721».jtfr`,
  `Papers.«arxiv-2301.06721».normalizedSinc`: basic Kronecker delta, rectangular pulse,
  time-frequency parameters, and normalized sinc function.
- `Papers.«arxiv-2301.06721».whShift`, `Papers.«arxiv-2301.06721».whSet`,
  `Papers.«arxiv-2301.06721».l2Inner`, `Papers.«arxiv-2301.06721».crossAmbiguity`:
  Weyl-Heisenberg (WH) shifted pulses, WH set, $L^2(\mathbb{R})$ inner product, and
  cross-ambiguity function, together with canonical bridges to `Gabor.translateFun`,
  `Gabor.modulateFun`, `Gabor.timeFreqShiftFun`, `Gabor.gaborSystemLp`, `Gabor.stftFun`,
  `Gabor.stft`, `Gabor.Euclidean.ambiguityFun`, and `Gabor.Euclidean.ambiguity`.
- `Papers.«arxiv-2301.06721».IsGloballyOrthogonal`,
  `Papers.«arxiv-2301.06721».IsGloballyBiorthogonal`,
  `Papers.«arxiv-2301.06721».isGloballyOrthogonal_iff_orthonormal_gaborSystemLp`,
  `Papers.«arxiv-2301.06721».isGloballyBiorthogonal_iff_isBiorthogonalGaborLp`,
  `Papers.«arxiv-2301.06721».isGloballyBiorthogonal_iff_isBiorthogonalGabor`:
  global (bi)orthogonality predicates and bridges to `Gabor.IsBiorthogonalGaborLp`,
  `Gabor.IsBiorthogonalGabor`, and `Orthonormal ℂ (Gabor.gaborSystemLp ...)`.
- `Papers.«arxiv-2301.06721».indexSet`, `Papers.«arxiv-2301.06721».mcWaveform`,
  `Papers.«arxiv-2301.06721».IsLocallyOrthogonal`,
  `Papers.«arxiv-2301.06721».IsLocallyBiorthogonal`,
  `Papers.«arxiv-2301.06721».IsSrnPulse`, `Papers.«arxiv-2301.06721».ddop`,
  `Papers.«arxiv-2301.06721».cyclicDdop`, `Papers.«arxiv-2301.06721».oddmWaveform`:
  local (bi)orthogonality predicates, SRN pulse predicate, DDOP $u(t)$, cyclically extended DDOP
  $u_c(t)$, and multi-carrier / ODDM transmit waveforms.
- `Papers.«arxiv-2301.06721».memLp_mcWaveform`,
  `Papers.«arxiv-2301.06721».l2Inner_mcWaveform_whShift`,
  `Papers.«arxiv-2301.06721».l2Inner_mcWaveform_biorthogonal`,
  `Papers.«arxiv-2301.06721».l2Inner_mcWaveform_self`,
  `Papers.«arxiv-2301.06721».norm_toLp_mcWaveform_sq`,
  `Papers.«arxiv-2301.06721».memLp_oddmWaveform`,
  `Papers.«arxiv-2301.06721».l2Inner_oddmWaveform_whShift`,
  `Papers.«arxiv-2301.06721».l2Inner_oddmWaveform_self`,
  `Papers.«arxiv-2301.06721».l2Inner_mcWaveform_cyclicDdop_whShift`:
  $L^2(\mathbb{R})$ membership, matched-filter demodulation, and Parseval energy identities for
  `mcWaveform`, `oddmWaveform`, and cyclically extended ODDM waveforms.
- `Papers.«arxiv-2301.06721».l2Inner_whShift_eq_crossAmbiguity`,
  `Papers.«arxiv-2301.06721».isLocallyBiorthogonal_iff_crossAmbiguity`,
  `Papers.«arxiv-2301.06721».isLocallyOrthogonal_iff_crossAmbiguity`,
  `Papers.«arxiv-2301.06721».sum_range_exp_neg_two_pi_div`:
  Section IV-A cross-ambiguity equivalences and finite root-of-unity exponential sum.

## Source correspondence

- Table I & Section I Notations: `kroneckerDelta`, `rectPulse`, `symbolPeriod`, `jtfr`,
  `l2Inner`, `crossAmbiguity`, `IsSrnPulse`, `normalizedSinc`.
- Section II, Eqs. (1)–(4) `\label{gtf}`, `\label{g_ortho}`, `\label{g_biortho}`, `\label{xt}`:
  `whShift`, `whSet`, `IsGloballyOrthogonal`, `IsGloballyBiorthogonal`,
  `isGloballyOrthogonal_iff_orthonormal_gaborSystemLp`,
  `isGloballyBiorthogonal_iff_isBiorthogonalGaborLp`,
  `isGloballyBiorthogonal_iff_isBiorthogonalGabor`, `mcWaveform`, `memLp_mcWaveform`,
  `l2Inner_mcWaveform_whShift`, `l2Inner_mcWaveform_biorthogonal`, `l2Inner_mcWaveform_self`,
  `norm_toLp_mcWaveform_sq`.
- Section III-B, Eqs. (6)–(7) `\label{xtoddm}`, `\label{ut}`: `oddmWaveform`, `ddop`,
  `memLp_oddmWaveform`, `l2Inner_oddmWaveform_whShift`, `l2Inner_oddmWaveform_self`.
- Section IV-A, Eqs. (9)–(13) `\label{l_ortho}`, `\label{l_biortho}`, `\label{agg}`:
  `indexSet`, `IsLocallyOrthogonal`, `IsLocallyBiorthogonal`,
  `l2Inner_whShift_eq_crossAmbiguity`, `l2Inner_whShift_self_eq_crossAmbiguity`,
  `isLocallyBiorthogonal_iff_crossAmbiguity`, `isLocallyOrthogonal_iff_crossAmbiguity`.
- Section V, Eq. (18) `\label{ncpcs}`: `cyclicDdop`, `l2Inner_mcWaveform_cyclicDdop_whShift`.
-/

public section
noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2301_06721

/-! ### Basic Pulses, Kronecker Delta, Normalized Sinc, and Time-Frequency Parameters -/

/-- Discrete Kronecker delta $\delta(k)$ on integers, valued in $\mathbb{C}$. -/
def kroneckerDelta (k : ℤ) : ℂ := if k = 0 then 1 else 0

theorem kroneckerDelta_def (k : ℤ) : kroneckerDelta k = if k = 0 then 1 else 0 := by rfl

@[simp]
theorem kroneckerDelta_zero : kroneckerDelta 0 = 1 := by simp [kroneckerDelta]

theorem kroneckerDelta_of_ne {k : ℤ} (h : k ≠ 0) : kroneckerDelta k = 0 := by
  simp [kroneckerDelta, h]

@[simp]
theorem kroneckerDelta_neg (k : ℤ) : kroneckerDelta (-k) = kroneckerDelta k := by
  simp [kroneckerDelta]

/-- The Kronecker delta of a difference with itself is $1$. -/
theorem kroneckerDelta_sub_self (k : ℤ) : kroneckerDelta (k - k) = 1 := by
  simp [kroneckerDelta]

/-- The Kronecker delta is symmetric in difference arguments. -/
theorem kroneckerDelta_sub_comm (m m' : ℤ) :
    kroneckerDelta (m - m') = kroneckerDelta (m' - m) := by
  rw [← kroneckerDelta_neg (m - m'), neg_sub]

/-- Rectangular pulse $\Pi_{\mathfrak{T}}(t)$ with support $[0, \mathfrak{T}]$ and amplitude
$1 / \sqrt{\mathfrak{T}}$ (unit energy for $\mathfrak{T} > 0$). -/
def rectPulse (T_sym t : ℝ) : ℂ :=
  if t ∈ Set.Icc 0 T_sym then ((1 / Real.sqrt T_sym : ℝ) : ℂ) else 0

theorem rectPulse_def (T_sym t : ℝ) :
    rectPulse T_sym t = if t ∈ Set.Icc 0 T_sym then ((1 / Real.sqrt T_sym : ℝ) : ℂ) else 0 := by
  rfl

theorem rectPulse_of_mem {T_sym t : ℝ} (ht : t ∈ Set.Icc 0 T_sym) :
    rectPulse T_sym t = ((1 / Real.sqrt T_sym : ℝ) : ℂ) := by
  simp [rectPulse, ht]

theorem rectPulse_of_not_mem {T_sym t : ℝ} (ht : t ∉ Set.Icc 0 T_sym) :
    rectPulse T_sym t = 0 := by
  simp [rectPulse, ht]

/-- Symbol period $\mathfrak{T} = 1 / \mathcal{F}$ associated with frequency resolution
$\mathcal{F}$ (Table I). -/
def symbolPeriod (F_res : ℝ) : ℝ := 1 / F_res

theorem symbolPeriod_def (F_res : ℝ) : symbolPeriod F_res = 1 / F_res := by rfl

@[simp]
theorem symbolPeriod_one : symbolPeriod 1 = 1 := by simp [symbolPeriod]

/-- Joint time-frequency resolution (JTFR) $\mathcal{R} = \mathcal{T}\mathcal{F}$ (Section I and
Table I). -/
def jtfr (T_res F_res : ℝ) : ℝ := T_res * F_res

theorem jtfr_def (T_res F_res : ℝ) : jtfr T_res F_res = T_res * F_res := by rfl

@[simp]
theorem jtfr_zero_left (F_res : ℝ) : jtfr 0 F_res = 0 := by simp [jtfr]

@[simp]
theorem jtfr_zero_right (T_res : ℝ) : jtfr T_res 0 = 0 := by simp [jtfr]

/-- Normalized sinc function $\mathrm{Sinc}(x) = \sin(\pi x) / (\pi x)$ (with value $1$ at
$x = 0$), expressed via `Real.sinc (π * x)`. -/
def normalizedSinc (x : ℝ) : ℝ := Real.sinc (Real.pi * x)

theorem normalizedSinc_def : normalizedSinc = fun x : ℝ ↦ Real.sinc (Real.pi * x) := by rfl

@[simp]
theorem normalizedSinc_apply (x : ℝ) : normalizedSinc x = Real.sinc (Real.pi * x) := by rfl

theorem normalizedSinc_zero : normalizedSinc 0 = 1 := by simp [normalizedSinc]

theorem normalizedSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normalizedSinc x = Real.sin (Real.pi * x) / (Real.pi * x) :=
  Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)

theorem normalizedSinc_neg (x : ℝ) : normalizedSinc (-x) = normalizedSinc x := by
  simp [normalizedSinc, mul_neg]

/-- `normalizedSinc` vanishes at nonzero integer arguments. -/
theorem normalizedSinc_int {n : ℤ} (hn : n ≠ 0) : normalizedSinc (n : ℝ) = 0 := by
  rw [normalizedSinc_of_ne_zero (Int.cast_ne_zero.mpr hn), mul_comm, Real.sin_int_mul_pi,
    zero_div]

/-- Integer evaluation of `normalizedSinc` matches the Kronecker delta. -/
theorem normalizedSinc_intCast_eq_kroneckerDelta (n : ℤ) :
    ((normalizedSinc (n : ℝ) : ℝ) : ℂ) = kroneckerDelta n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [normalizedSinc_int hn, kroneckerDelta_of_ne hn, Complex.ofReal_zero]

/-! ### Weyl-Heisenberg Shifts, Inner Product, and Cross-Ambiguity Function -/

/-- Time-frequency shifted pulse
$g_{m,n}(t) = g(t - m\mathcal{T}) e^{j 2\pi n \mathcal{F}(t - m\mathcal{T})}$
from Eq. (1) (`\label{gtf}`), defined via `Gabor.translateFun` and `Gabor.modulateFun`. -/
def whShift (g : ℝ → ℂ) (T_res F_res : ℝ) (m n : ℤ) : ℝ → ℂ :=
  Gabor.translateFun ((m : ℝ) * T_res) (Gabor.modulateFun ((n : ℝ) * F_res) g)

theorem whShift_def (g : ℝ → ℂ) (T_res F_res : ℝ) (m n : ℤ) :
    whShift g T_res F_res m n =
      Gabor.translateFun ((m : ℝ) * T_res) (Gabor.modulateFun ((n : ℝ) * F_res) g) := by rfl

@[simp]
theorem whShift_apply (g : ℝ → ℂ) (T_res F_res : ℝ) (m n : ℤ) (t : ℝ) :
    whShift g T_res F_res m n t =
      g (t - (m : ℝ) * T_res) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * F_res * (t - (m : ℝ) * T_res)) := by
  rw [whShift, Gabor.translateFun_apply, Gabor.modulateFun_apply, mul_comm]
  congr 2; push_cast; ring

theorem whShift_zero_zero (g : ℝ → ℂ) (T_res F_res : ℝ) (t : ℝ) :
    whShift g T_res F_res 0 0 t = g t := by simp [whShift_apply]

theorem whShift_zero_freq (g : ℝ → ℂ) (T_res F_res : ℝ) (m : ℤ) (t : ℝ) :
    whShift g T_res F_res m 0 t = g (t - (m : ℝ) * T_res) := by simp [whShift_apply]

/-- Relation between `whShift` and the canonical Gabor time-frequency shift `Gabor.timeFreqShiftFun`
(`M_{n\mathcal{F}} T_{m\mathcal{T}} g`). -/
theorem whShift_eq_phase_mul_timeFreqShiftFun (g : ℝ → ℂ) (T_res F_res : ℝ) (m n : ℤ) (t : ℝ) :
    whShift g T_res F_res m n t =
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℝ) * T_res * (n : ℝ) * F_res) *
        Gabor.timeFreqShiftFun ((m : ℝ) * T_res) ((n : ℝ) * F_res) g t := by
  rw [whShift_apply, Gabor.timeFreqShiftFun_apply, mul_comm (g _), mul_left_comm, ← mul_assoc,
    ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Square-integrability of `whShift g T_res F_res m n` for `g ∈ L²(ℝ, ℂ)`. -/
theorem memLp_whShift {g : ℝ → ℂ} (hg : MemLp g 2 (volume : Measure ℝ))
    (T_res F_res : ℝ) (m n : ℤ) :
    MemLp (whShift g T_res F_res m n) 2 (volume : Measure ℝ) := by
  have hmod_eq : Gabor.modulateFun ((n : ℝ) * F_res) g =
      fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * F_res : ℝ) * (x : ℂ)) *
        g x := by
    ext x; rw [Gabor.modulateFun_apply]
  have hmod : MemLp (Gabor.modulateFun ((n : ℝ) * F_res) g) 2 volume := by
    have hcont : Continuous (fun x : ℝ ↦
        Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * F_res : ℝ) * (x : ℂ))) := by
      fun_prop
    rw [hmod_eq]
    refine hg.norm.mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    have hnorm : ‖Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * F_res : ℝ) * (x : ℂ))‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (((n : ℝ) * F_res : ℝ) : ℂ) * (x : ℂ) =
        ((2 * Real.pi * ((n : ℝ) * F_res) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hnorm, one_mul]
  have hsh : whShift g T_res F_res m n =
      Gabor.modulateFun ((n : ℝ) * F_res) g ∘ (fun x : ℝ ↦ x - (m : ℝ) * T_res) := by
    ext t
    rw [whShift_apply, Function.comp_apply, Gabor.modulateFun_apply, mul_comm]
    congr 2; push_cast; ring
  rw [hsh]
  exact hmod.comp_measurePreserving (measurePreserving_sub_right volume ((m : ℝ) * T_res))

/-- Bridge between `whShift` on `L²(ℝ, ℂ)` and `Gabor.translateLp`/`Gabor.modulateLp`
(and `Gabor.gaborSystemLp`). -/
theorem toLp_whShift_eq_translateLp_modulateLp {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (T_res F_res : ℝ) (m n : ℤ) :
    (memLp_whShift hg T_res F_res m n).toLp (whShift g T_res F_res m n) =
      Gabor.translateLp ((m : ℝ) * T_res) (Gabor.modulateLp ((n : ℝ) * F_res) (hg.toLp g)) := by
  apply Lp.ext
  have h1 := (memLp_whShift hg T_res F_res m n).coeFn_toLp
  have h2 := Gabor.coeFn_translateLp ((m : ℝ) * T_res)
    (Gabor.modulateLp ((n : ℝ) * F_res) (hg.toLp g))
  have h3 := (measurePreserving_sub_right (volume : Measure ℝ)
    ((m : ℝ) * T_res)).quasiMeasurePreserving.ae_eq_comp
    (Gabor.coeFn_modulateLp_toLp ((n : ℝ) * F_res) hg)
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
  simp only [Function.comp_apply] at ht3
  rw [ht1, ht2, Gabor.translateFun_apply, ht3, whShift_def, Gabor.translateFun_apply]

/-- Phase relation between the `L²` class of `whShift` and `Gabor.gaborSystemLp`. -/
theorem toLp_whShift_eq_smul_gaborSystemLp {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (T_res F_res : ℝ) (m n : ℤ) :
    (memLp_whShift hg T_res F_res m n).toLp (whShift g T_res F_res m n) =
      Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res)) •
        Gabor.gaborSystemLp (hg.toLp g) T_res F_res (m, n) := by
  rw [toLp_whShift_eq_translateLp_modulateLp, Gabor.translateLp_modulateLp_comm,
    Gabor.gaborSystemLp_apply (hg.toLp g) T_res F_res (m, n), mul_comm T_res (m : ℝ),
    mul_comm F_res (n : ℝ)]
  refine congrArg (· • _) (congrArg Complex.exp ?_)
  push_cast; ring

/-- Weyl-Heisenberg function set $(g, \mathcal{T}, \mathcal{F}) = \{g_{m,n}\}_{m,n \in \mathbb{Z}}$
from Eq. (1) (`\label{gtf}`). -/
def whSet (g : ℝ → ℂ) (T_res F_res : ℝ) : Set (ℝ → ℂ) :=
  Set.range (fun p : ℤ × ℤ ↦ whShift g T_res F_res p.1 p.2)

theorem whSet_def (g : ℝ → ℂ) (T_res F_res : ℝ) :
    whSet g T_res F_res = Set.range (fun p : ℤ × ℤ ↦ whShift g T_res F_res p.1 p.2) := by rfl

@[simp]
theorem mem_whSet_iff {g f : ℝ → ℂ} {T_res F_res : ℝ} :
    f ∈ whSet g T_res F_res ↔ ∃ m n : ℤ, whShift g T_res F_res m n = f := by
  simp [whSet, Prod.exists]

theorem whShift_mem_whSet (g : ℝ → ℂ) (T_res F_res : ℝ) (m n : ℤ) :
    whShift g T_res F_res m n ∈ whSet g T_res F_res := ⟨(m, n), rfl⟩

/-- Continuous-time $L^2(\mathbb{R})$ inner product
$\langle f, h \rangle = \int_{\mathbb{R}} f(t) h^*(t)\,dt$. -/
def l2Inner (f h : ℝ → ℂ) : ℂ := ∫ t : ℝ, f t * starRingEnd ℂ (h t)

theorem l2Inner_def (f h : ℝ → ℂ) : l2Inner f h = ∫ t : ℝ, f t * starRingEnd ℂ (h t) := by rfl

@[simp]
theorem l2Inner_zero_left (h : ℝ → ℂ) : l2Inner 0 h = 0 := by simp [l2Inner]

@[simp]
theorem l2Inner_zero_right (f : ℝ → ℂ) : l2Inner f 0 = 0 := by simp [l2Inner]

/-- Bridge between `l2Inner f h` and the Mathlib `L²(ℝ, ℂ)` inner product `⟪h_Lp, f_Lp⟫_ℂ`
(accounting for conjugate-linearity in the first argument of Mathlib's inner product). -/
theorem l2Inner_eq_inner_toLp {f h : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ))
    (hh : MemLp h 2 (volume : Measure ℝ)) :
    l2Inner f h = ⟪hh.toLp h, hf.toLp f⟫_ℂ := by
  rw [l2Inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with t hft hht
  rw [hft, hht, RCLike.inner_apply, mul_comm]

/-- Integrability of `t ↦ f t * starRingEnd ℂ (h t)` for `f, h ∈ L²(ℝ, ℂ)`. -/
theorem integrable_mul_conj_of_memLp {f h : ℝ → ℂ} (hf : MemLp f 2 (volume : Measure ℝ))
    (hh : MemLp h 2 (volume : Measure ℝ)) :
    Integrable (fun t : ℝ ↦ f t * starRingEnd ℂ (h t)) volume := by
  have hint := L2.integrable_inner (𝕜 := ℂ) (hh.toLp h) (hf.toLp f)
  refine hint.congr ?_
  filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with t hft hht
  rw [RCLike.inner_apply, hft, hht, mul_comm]

/-- Cross-ambiguity function
$\mathcal{A}_{g,\gamma}(\tau, \nu) =
\int_{\mathbb{R}} g(t)\gamma^*(t - \tau)e^{-j 2\pi \nu (t - \tau)}\,dt$. -/
def crossAmbiguity (g γ : ℝ → ℂ) (τ ν : ℝ) : ℂ :=
  ∫ t : ℝ, g t * starRingEnd ℂ (γ (t - τ)) *
    Complex.exp (-2 * Real.pi * Complex.I * ν * (t - τ))

theorem crossAmbiguity_def (g γ : ℝ → ℂ) (τ ν : ℝ) :
    crossAmbiguity g γ τ ν =
      ∫ t : ℝ, g t * starRingEnd ℂ (γ (t - τ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ν * (t - τ)) := by rfl

@[simp]
theorem crossAmbiguity_zero_zero (g γ : ℝ → ℂ) :
    crossAmbiguity g γ 0 0 = l2Inner g γ := by simp [crossAmbiguity, l2Inner]

theorem crossAmbiguity_zero_doppler_eq_l2Inner (g γ : ℝ → ℂ) (τ : ℝ) :
    crossAmbiguity g γ τ 0 = l2Inner g (fun t ↦ γ (t - τ)) := by simp [crossAmbiguity, l2Inner]

/-- Bridge between `crossAmbiguity g γ τ ν` and `Gabor.stftFun γ g τ ν`. -/
theorem crossAmbiguity_eq_exp_mul_stftFun (g γ : ℝ → ℂ) (τ ν : ℝ) :
    crossAmbiguity g γ τ ν =
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (τ : ℂ)) * Gabor.stftFun γ g τ ν := by
  rw [crossAmbiguity_def, Gabor.stftFun_apply, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ν : ℂ) * ((t : ℂ) - (τ : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (τ : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ν : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp, ← Complex.star_def]; ring

/-- Bridge between `crossAmbiguity g γ τ ν` and the symmetric Woodward-Wigner cross-ambiguity
`Gabor.Euclidean.ambiguityFun (E := ℝ) γ g τ ν`. -/
theorem crossAmbiguity_eq_exp_mul_ambiguityFun (g γ : ℝ → ℂ) (τ ν : ℝ) :
    crossAmbiguity g γ τ ν =
      Complex.exp (Real.pi * Complex.I * (τ : ℂ) * (ν : ℂ)) *
        Gabor.Euclidean.ambiguityFun (E := ℝ) γ g τ ν := by
  rw [crossAmbiguity_eq_exp_mul_stftFun,
    Gabor.Euclidean.ambiguityFun_eq_exp_mul_stftFun (E := ℝ) γ g τ ν,
    Gabor.Euclidean.stftFun_real, RCLike.inner_apply, conj_trivial, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Hilbert-space `L²` bridge: `crossAmbiguity g γ τ ν` equals
`exp (2π i ν τ) * Gabor.stft (hγ.toLp γ) (hg.toLp g) τ ν` for `g, γ ∈ L²(ℝ, ℂ)`. -/
theorem crossAmbiguity_eq_exp_mul_stft {g γ : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (hγ : MemLp γ 2 (volume : Measure ℝ)) (τ ν : ℝ) :
    crossAmbiguity g γ τ ν =
      Complex.exp (2 * Real.pi * Complex.I * (ν : ℂ) * (τ : ℂ)) *
        Gabor.stft (hγ.toLp γ) (hg.toLp g) τ ν := by
  rw [crossAmbiguity_eq_exp_mul_stftFun, Gabor.stft_toLp_eq_stftFun hγ hg]

/-- Hilbert-space `L²` bridge to `Gabor.Euclidean.ambiguity (E := ℝ)`. -/
theorem crossAmbiguity_eq_exp_mul_ambiguity {g γ : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (hγ : MemLp γ 2 (volume : Measure ℝ)) (τ ν : ℝ) :
    crossAmbiguity g γ τ ν =
      Complex.exp (Real.pi * Complex.I * (τ : ℂ) * (ν : ℂ)) *
        Gabor.Euclidean.ambiguity (E := ℝ) (hγ.toLp γ) (hg.toLp g) τ ν := by
  rw [crossAmbiguity_eq_exp_mul_ambiguityFun,
    Gabor.Euclidean.ambiguity_toLp_eq_ambiguityFun (E := ℝ) hγ hg]

/-! ### Global and Local (Bi)Orthogonality, Waveforms, and DDOP Constructions -/

/-- Global orthogonality condition $\langle g_{m,n}, g_{m',n'} \rangle = \delta(m-m')\delta(n-n')$
for all $m, n, m', n' \in \mathbb{Z}$, Eq. (2) (`\label{g_ortho}`). -/
def IsGloballyOrthogonal (g : ℝ → ℂ) (T_res F_res : ℝ) : Prop :=
  ∀ m n m' n' : ℤ,
    l2Inner (whShift g T_res F_res m n) (whShift g T_res F_res m' n') =
      kroneckerDelta (m - m') * kroneckerDelta (n - n')

theorem isGloballyOrthogonal_def (g : ℝ → ℂ) (T_res F_res : ℝ) :
    IsGloballyOrthogonal g T_res F_res ↔
      ∀ m n m' n' : ℤ,
        l2Inner (whShift g T_res F_res m n) (whShift g T_res F_res m' n') =
          kroneckerDelta (m - m') * kroneckerDelta (n - n') := Iff.rfl

/-- Global biorthogonality condition
$\langle g_{m,n}, \gamma_{m',n'} \rangle = \delta(m-m')\delta(n-n')$ for all
$m, n, m', n' \in \mathbb{Z}$, Eq. (3) (`\label{g_biortho}`). -/
def IsGloballyBiorthogonal (g γ : ℝ → ℂ) (T_res F_res : ℝ) : Prop :=
  ∀ m n m' n' : ℤ,
    l2Inner (whShift g T_res F_res m n) (whShift γ T_res F_res m' n') =
      kroneckerDelta (m - m') * kroneckerDelta (n - n')

theorem isGloballyBiorthogonal_def (g γ : ℝ → ℂ) (T_res F_res : ℝ) :
    IsGloballyBiorthogonal g γ T_res F_res ↔
      ∀ m n m' n' : ℤ,
        l2Inner (whShift g T_res F_res m n) (whShift γ T_res F_res m' n') =
          kroneckerDelta (m - m') * kroneckerDelta (n - n') := Iff.rfl

private lemma l2Inner_whShift_eq_phase_mul_inner_gaborSystemLp {g γ : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (hγ : MemLp γ 2 (volume : Measure ℝ))
    (T_res F_res : ℝ) (m n m' n' : ℤ) :
    l2Inner (whShift g T_res F_res m n) (whShift γ T_res F_res m' n') =
      Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res)) *
        star (Complex.exp
          (-2 * Real.pi * Complex.I * ((m' : ℝ) * T_res) * ((n' : ℝ) * F_res))) *
        ⟪Gabor.gaborSystemLp (hγ.toLp γ) T_res F_res (m', n'),
          Gabor.gaborSystemLp (hg.toLp g) T_res F_res (m, n)⟫_ℂ := by
  rw [l2Inner_eq_inner_toLp (memLp_whShift hg T_res F_res m n)
      (memLp_whShift hγ T_res F_res m' n'),
    toLp_whShift_eq_smul_gaborSystemLp hg T_res F_res m n,
    toLp_whShift_eq_smul_gaborSystemLp hγ T_res F_res m' n',
    inner_smul_left, inner_smul_right, starRingEnd_apply]
  ring

private lemma phase_mul_star_phase_eq_one (T_res F_res : ℝ) (m n : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res)) *
      star (Complex.exp
        (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

/-- For `g, γ ∈ L²(ℝ, ℂ)`, `IsGloballyBiorthogonal g γ T_res F_res` is equivalent to
`Gabor.IsBiorthogonalGaborLp (hg.toLp g) (hγ.toLp γ) T_res F_res` in `L²(ℝ, ℂ)`. -/
theorem isGloballyBiorthogonal_iff_isBiorthogonalGaborLp {g γ : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (hγ : MemLp γ 2 (volume : Measure ℝ))
    (T_res F_res : ℝ) :
    IsGloballyBiorthogonal g γ T_res F_res ↔
      Gabor.IsBiorthogonalGaborLp (hg.toLp g) (hγ.toLp γ) T_res F_res := by
  rw [isGloballyBiorthogonal_def, Gabor.isBiorthogonalGaborLp_iff]
  constructor
  · intro h m n m' n'
    have hm := h m n m' n'
    rw [l2Inner_whShift_eq_phase_mul_inner_gaborSystemLp hg hγ T_res F_res m n m' n'] at hm
    by_cases heq : m = m' ∧ n = n'
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, sub_self, kroneckerDelta_zero, mul_one] at hm ⊢
      rwa [phase_mul_star_phase_eq_one, one_mul] at hm
    · have hne : m - m' ≠ 0 ∨ n - n' ≠ 0 := by
        by_contra hcon; push Not at hcon; exact heq ⟨by omega, by omega⟩
      have hdelta : kroneckerDelta (m - m') * kroneckerDelta (n - n') = 0 := by
        rcases hne with hm0 | hn0
        · rw [kroneckerDelta_of_ne hm0, zero_mul]
        · rw [kroneckerDelta_of_ne hn0, mul_zero]
      rw [hdelta, mul_eq_zero, mul_eq_zero] at hm
      have hnz1 : Complex.exp
          (-2 * Real.pi * Complex.I * ((m : ℝ) * T_res) * ((n : ℝ) * F_res)) ≠ 0 :=
        Complex.exp_ne_zero _
      have hnz2 : star (Complex.exp
          (-2 * Real.pi * Complex.I * ((m' : ℝ) * T_res) * ((n' : ℝ) * F_res))) ≠ 0 :=
        star_ne_zero.mpr (Complex.exp_ne_zero _)
      simp only [heq, ↓reduceIte]
      exact hm.resolve_left (not_or.mpr ⟨hnz1, hnz2⟩)
  · intro h m n m' n'
    rw [l2Inner_whShift_eq_phase_mul_inner_gaborSystemLp hg hγ T_res F_res m n m' n']
    have h1 := h m n m' n'
    by_cases heq : m = m' ∧ n = n'
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, sub_self, kroneckerDelta_zero, mul_one] at h1 ⊢
      rw [h1, mul_one, phase_mul_star_phase_eq_one]
    · simp only [heq, ↓reduceIte] at h1
      rw [h1, mul_zero]
      have hne : m - m' ≠ 0 ∨ n - n' ≠ 0 := by
        by_contra hcon; push Not at hcon; exact heq ⟨by omega, by omega⟩
      rcases hne with hm0 | hn0
      · rw [kroneckerDelta_of_ne hm0, zero_mul]
      · rw [kroneckerDelta_of_ne hn0, mul_zero]

/-- For `g, γ ∈ L²(ℝ, ℂ)`, `IsGloballyBiorthogonal g γ T_res F_res` is equivalent to
`Gabor.IsBiorthogonalGabor g γ T_res F_res`. -/
theorem isGloballyBiorthogonal_iff_isBiorthogonalGabor {g γ : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (hγ : MemLp γ 2 (volume : Measure ℝ))
    (T_res F_res : ℝ) :
    IsGloballyBiorthogonal g γ T_res F_res ↔
      Gabor.IsBiorthogonalGabor g γ T_res F_res := by
  rw [isGloballyBiorthogonal_iff_isBiorthogonalGaborLp hg hγ T_res F_res,
    Gabor.isBiorthogonalGabor_iff]
  exact ⟨fun h ↦ ⟨hg, hγ, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- For `g ∈ L²(ℝ, ℂ)`, `IsGloballyOrthogonal g T_res F_res` is equivalent to orthonormality of
`Gabor.gaborSystemLp (hg.toLp g) T_res F_res` in `L²(ℝ, ℂ)`. -/
theorem isGloballyOrthogonal_iff_orthonormal_gaborSystemLp {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume : Measure ℝ)) (T_res F_res : ℝ) :
    IsGloballyOrthogonal g T_res F_res ↔
      Orthonormal ℂ (Gabor.gaborSystemLp (hg.toLp g) T_res F_res) :=
  (isGloballyBiorthogonal_iff_isBiorthogonalGaborLp hg hg T_res F_res).trans
    Gabor.isBiorthogonalGaborLp_self_iff_orthonormal

/-- Finite integer index set $\mathbb{Z}_K = \{0, 1, \dots, K-1\}$ from Eq. (11). -/
def indexSet (K : ℕ) : Finset ℤ := Finset.Ico 0 (K : ℤ)

theorem indexSet_def (K : ℕ) : indexSet K = Finset.Ico 0 (K : ℤ) := by rfl

@[simp]
theorem mem_indexSet {K : ℕ} {k : ℤ} : k ∈ indexSet K ↔ 0 ≤ k ∧ k < (K : ℤ) := by
  simp [indexSet]

@[simp]
theorem indexSet_zero : indexSet 0 = ∅ := by simp [indexSet]

@[simp]
theorem card_indexSet (K : ℕ) : (indexSet K).card = K := by simp [indexSet]

/-- Multi-carrier transmit waveform
$x(t) = \sum_{m=0}^{M-1}\sum_{n=0}^{N-1} X_{m,n} g_{m,n}(t)$ from Eq. (4) (`\label{xt}`). -/
def mcWaveform (g : ℝ → ℂ) (T_res F_res : ℝ) (M N : ℕ) (X : ℤ → ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ indexSet M, ∑ n ∈ indexSet N, X m n * whShift g T_res F_res m n t

theorem mcWaveform_def (g : ℝ → ℂ) (T_res F_res : ℝ) (M N : ℕ) (X : ℤ → ℤ → ℂ) (t : ℝ) :
    mcWaveform g T_res F_res M N X t =
      ∑ m ∈ indexSet M, ∑ n ∈ indexSet N, X m n * whShift g T_res F_res m n t := by rfl

@[simp]
theorem mcWaveform_zero_symbols (g : ℝ → ℂ) (T_res F_res : ℝ) (N : ℕ)
    (X : ℤ → ℤ → ℂ) (t : ℝ) : mcWaveform g T_res F_res 0 N X t = 0 := by simp [mcWaveform]

@[simp]
theorem mcWaveform_zero_subcarriers (g : ℝ → ℂ) (T_res F_res : ℝ) (M : ℕ)
    (X : ℤ → ℤ → ℂ) (t : ℝ) : mcWaveform g T_res F_res M 0 X t = 0 := by simp [mcWaveform]

/-- Local orthogonality condition on $\mathbb{Z}_M \times \mathbb{Z}_N$ from Eq. (9)
(`\label{l_ortho}`). -/
def IsLocallyOrthogonal (g : ℝ → ℂ) (T_res F_res : ℝ) (M N : ℕ) : Prop :=
  ∀ m ∈ indexSet M, ∀ m' ∈ indexSet M, ∀ n ∈ indexSet N, ∀ n' ∈ indexSet N,
    l2Inner (whShift g T_res F_res m n) (whShift g T_res F_res m' n') =
      kroneckerDelta (m - m') * kroneckerDelta (n - n')

theorem isLocallyOrthogonal_def (g : ℝ → ℂ) (T_res F_res : ℝ) (M N : ℕ) :
    IsLocallyOrthogonal g T_res F_res M N ↔
      ∀ m ∈ indexSet M, ∀ m' ∈ indexSet M, ∀ n ∈ indexSet N, ∀ n' ∈ indexSet N,
        l2Inner (whShift g T_res F_res m n) (whShift g T_res F_res m' n') =
          kroneckerDelta (m - m') * kroneckerDelta (n - n') := Iff.rfl

/-- Local biorthogonality condition on $\mathbb{Z}_M \times \mathbb{Z}_N$ from Eq. (10)
(`\label{l_biortho}`). -/
def IsLocallyBiorthogonal (g γ : ℝ → ℂ) (T_res F_res : ℝ) (M N : ℕ) : Prop :=
  ∀ m ∈ indexSet M, ∀ m' ∈ indexSet M, ∀ n ∈ indexSet N, ∀ n' ∈ indexSet N,
    l2Inner (whShift g T_res F_res m n) (whShift γ T_res F_res m' n') =
      kroneckerDelta (m - m') * kroneckerDelta (n - n')

theorem isLocallyBiorthogonal_def (g γ : ℝ → ℂ) (T_res F_res : ℝ) (M N : ℕ) :
    IsLocallyBiorthogonal g γ T_res F_res M N ↔
      ∀ m ∈ indexSet M, ∀ m' ∈ indexSet M, ∀ n ∈ indexSet N, ∀ n' ∈ indexSet N,
        l2Inner (whShift g T_res F_res m n) (whShift γ T_res F_res m' n') =
          kroneckerDelta (m - m') * kroneckerDelta (n - n') := Iff.rfl

/-- Square-root Nyquist (SRN) pulse condition for symbol interval $\mathcal{T}$ with pulse energy
$E$: $\langle a(t), a(t - m\mathcal{T}) \rangle = E \delta(m)$ for all $m \in \mathbb{Z}$
(Section I Notations and Section IV-C). -/
def IsSrnPulse (a : ℝ → ℂ) (T_res : ℝ) (E : ℂ) : Prop :=
  ∀ m : ℤ, l2Inner a (fun t ↦ a (t - (m : ℝ) * T_res)) = E * kroneckerDelta m

theorem isSrnPulse_def (a : ℝ → ℂ) (T_res : ℝ) (E : ℂ) :
    IsSrnPulse a T_res E ↔
      ∀ m : ℤ, l2Inner a (fun t ↦ a (t - (m : ℝ) * T_res)) = E * kroneckerDelta m := Iff.rfl

theorem IsSrnPulse.l2Inner_self {a : ℝ → ℂ} {T_res : ℝ} {E : ℂ}
    (ha : IsSrnPulse a T_res E) : l2Inner a a = E := by simpa using ha 0

/-- Delay-Doppler plane orthogonal pulse (DDOP)
$u(t) = \sum_{\dot{n}=0}^{N-1} a(t - \dot{n}T)$ from Eq. (7) (`\label{ut}`). -/
def ddop (a : ℝ → ℂ) (T : ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n' ∈ Finset.range N, a (t - (n' : ℝ) * T)

theorem ddop_def (a : ℝ → ℂ) (T : ℝ) (N : ℕ) :
    ddop a T N = fun t ↦ ∑ n' ∈ Finset.range N, a (t - (n' : ℝ) * T) := by rfl

@[simp]
theorem ddop_apply (a : ℝ → ℂ) (T : ℝ) (N : ℕ) (t : ℝ) :
    ddop a T N t = ∑ n' ∈ Finset.range N, a (t - (n' : ℝ) * T) := by rfl

theorem ddop_zero (a : ℝ → ℂ) (T : ℝ) (t : ℝ) : ddop a T 0 t = 0 := by simp [ddop]

theorem ddop_succ (a : ℝ → ℂ) (T : ℝ) (N : ℕ) (t : ℝ) :
    ddop a T (N + 1) t = ddop a T N t + a (t - (N : ℝ) * T) := by
  simp only [ddop_apply]
  exact Finset.sum_range_succ (fun n' : ℕ ↦ a (t - (n' : ℝ) * T)) N

/-- Cyclically extended DDOP
$u_c(t) = \sum_{n=-D}^{N-1+D} a(t - nT)$ with cyclic prefix/suffix parameter $D$ from Eq. (18)
(`\label{ncpcs}`). -/
def cyclicDdop (a : ℝ → ℂ) (T : ℝ) (N D : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ)), a (t - (n : ℝ) * T)

theorem cyclicDdop_def (a : ℝ → ℂ) (T : ℝ) (N D : ℕ) :
    cyclicDdop a T N D =
      fun t ↦ ∑ n ∈ Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ)), a (t - (n : ℝ) * T) := by rfl

@[simp]
theorem cyclicDdop_apply (a : ℝ → ℂ) (T : ℝ) (N D : ℕ) (t : ℝ) :
    cyclicDdop a T N D t =
      ∑ n ∈ Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ)), a (t - (n : ℝ) * T) := by rfl

theorem cyclicDdop_zero_ext (a : ℝ → ℂ) (T : ℝ) (N : ℕ) (t : ℝ) :
    cyclicDdop a T N 0 t = ddop a T N t := by
  rw [cyclicDdop_apply, ddop_apply]
  simp only [Nat.cast_zero, neg_zero, add_zero]
  refine Finset.sum_bij (fun (n : ℤ) _ ↦ n.toNat) ?_ ?_ ?_ ?_
  · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
  · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
  · intro k hk; rw [Finset.mem_range] at hk
    refine ⟨(k : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast k⟩
  · intro n hn; rw [Finset.mem_Icc] at hn
    have h1 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.1
    have h2 : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast h1
    rw [h2]

/-- ODDM transmit waveform without frame-wise cyclic prefix from Eq. (6) (`\label{xtoddm}`). -/
def oddmWaveform (a : ℝ → ℂ) (T : ℝ) (M N : ℕ) (X : ℤ → ℤ → ℂ) (t : ℝ) : ℂ :=
  mcWaveform (ddop a T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N X t

theorem oddmWaveform_def (a : ℝ → ℂ) (T : ℝ) (M N : ℕ) (X : ℤ → ℤ → ℂ) (t : ℝ) :
    oddmWaveform a T M N X t =
      mcWaveform (ddop a T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N X t := by rfl

/-! ### Section II & IV-A: Global vs. Local (Bi)Orthogonality and Cross-Ambiguity Equivalence -/

@[simp]
theorem isGloballyOrthogonal_iff_isGloballyBiorthogonal_self (g : ℝ → ℂ) (T_res F_res : ℝ) :
    IsGloballyOrthogonal g T_res F_res ↔ IsGloballyBiorthogonal g g T_res F_res := Iff.rfl

@[simp]
theorem isLocallyOrthogonal_iff_isLocallyBiorthogonal_self (g : ℝ → ℂ) (T_res F_res : ℝ)
    (M N : ℕ) :
    IsLocallyOrthogonal g T_res F_res M N ↔ IsLocallyBiorthogonal g g T_res F_res M N := Iff.rfl

/-- Any globally biorthogonal pair of prototype pulses is locally biorthogonal on
$\mathbb{Z}_M \times \mathbb{Z}_N$ for every $M, N \in \mathbb{N}$ (Section IV-A). -/
theorem IsGloballyBiorthogonal.isLocallyBiorthogonal {g γ : ℝ → ℂ} {T_res F_res : ℝ}
    (h : IsGloballyBiorthogonal g γ T_res F_res) (M N : ℕ) :
    IsLocallyBiorthogonal g γ T_res F_res M N :=
  fun m _ m' _ n _ n' _ ↦ h m n m' n'

/-- Any globally orthogonal prototype pulse is locally orthogonal on
$\mathbb{Z}_M \times \mathbb{Z}_N$ for every $M, N \in \mathbb{N}$ (Section IV-A). -/
theorem IsGloballyOrthogonal.isLocallyOrthogonal {g : ℝ → ℂ} {T_res F_res : ℝ}
    (h : IsGloballyOrthogonal g T_res F_res) (M N : ℕ) :
    IsLocallyOrthogonal g T_res F_res M N :=
  fun m _ m' _ n _ n' _ ↦ h m n m' n'

/-- The $L^2(\mathbb{R})$ inner product of time-frequency shifted pulses $g_{m,n}$ and
$\gamma_{m',n'}$ equals the cross-ambiguity function at delay
$\bar{m}\mathcal{T} = (m'-m)\mathcal{T}$ and Doppler shift $\bar{n}\mathcal{F} = (n'-n)\mathcal{F}$
up to the phase factor $e^{j 2\pi n \bar{m}\mathcal{F}\mathcal{T}}$, generalizing Eq. (12). -/
theorem l2Inner_whShift_eq_crossAmbiguity (g γ : ℝ → ℂ) (T_res F_res : ℝ) (m n m' n' : ℤ) :
    l2Inner (whShift g T_res F_res m n) (whShift γ T_res F_res m' n') =
      crossAmbiguity g γ (((m' - m : ℤ) : ℝ) * T_res) (((n' - n : ℤ) : ℝ) * F_res) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * ((m' - m : ℤ) : ℝ) * F_res * T_res) := by
  rw [l2Inner_def, crossAmbiguity_def, ← MeasureTheory.integral_mul_const,
    ← MeasureTheory.integral_add_right_eq_self
      (fun t : ℝ ↦ whShift g T_res F_res m n t * starRingEnd ℂ (whShift γ T_res F_res m' n' t))
      ((m : ℝ) * T_res)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [whShift_apply, map_mul, add_sub_cancel_right, ← Complex.exp_conj]
  have hcast_m :
      t + (m : ℝ) * T_res - (m' : ℝ) * T_res = t - ((m' - m : ℤ) : ℝ) * T_res := by
    push_cast; ring
  rw [hcast_m]
  conv_lhs => rw [mul_mul_mul_comm]
  conv_rhs => rw [mul_assoc]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_sub, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- Self-ambiguity identity
$\langle g_{m,n}, g_{m',n'} \rangle =
\mathcal{A}_{g,g}(\bar{m}\mathcal{T}, \bar{n}\mathcal{F})
e^{j 2\pi n \bar{m}\mathcal{F}\mathcal{T}}$ from Eq. (12). -/
theorem l2Inner_whShift_self_eq_crossAmbiguity (g : ℝ → ℂ) (T_res F_res : ℝ) (m n m' n' : ℤ) :
    l2Inner (whShift g T_res F_res m n) (whShift g T_res F_res m' n') =
      crossAmbiguity g g (((m' - m : ℤ) : ℝ) * T_res) (((n' - n : ℤ) : ℝ) * F_res) *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * ((m' - m : ℤ) : ℝ) * F_res * T_res) :=
  l2Inner_whShift_eq_crossAmbiguity g g T_res F_res m n m' n'

private lemma mul_exp_eq_kroneckerDelta_iff (A : ℂ) (n m_bar n_bar : ℤ) (F_res T_res : ℝ) :
    A * Complex.exp (2 * Real.pi * Complex.I * (n : ℝ) * (m_bar : ℝ) * F_res * T_res) =
      kroneckerDelta m_bar * kroneckerDelta n_bar ↔
    A = kroneckerDelta m_bar * kroneckerDelta n_bar := by
  by_cases hm : m_bar = 0
  · subst hm; simp
  · rw [kroneckerDelta_of_ne hm, zero_mul, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]

/-- Local biorthogonality on $\mathbb{Z}_M \times \mathbb{Z}_N$ (with $M, N \ge 1$) is equivalent
to the cross-ambiguity condition
$\mathcal{A}_{g,\gamma}(\bar{m}\mathcal{T}, \bar{n}\mathcal{F}) = \delta(\bar{m})\delta(\bar{n})$
for all $|\bar{m}| \le M - 1$ and $|\bar{n}| \le N - 1$ (Section IV-A). -/
theorem isLocallyBiorthogonal_iff_crossAmbiguity (g γ : ℝ → ℂ) (T_res F_res : ℝ)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    IsLocallyBiorthogonal g γ T_res F_res M N ↔
      ∀ m_bar : ℤ, |m_bar| ≤ (M : ℤ) - 1 →
        ∀ n_bar : ℤ, |n_bar| ≤ (N : ℤ) - 1 →
          crossAmbiguity g γ ((m_bar : ℝ) * T_res) ((n_bar : ℝ) * F_res) =
            kroneckerDelta m_bar * kroneckerDelta n_bar := by
  constructor
  · intro h m_bar hm_bar n_bar hn_bar
    rw [abs_le] at hm_bar hn_bar
    have hex_m : ∃ m ∈ indexSet M, ∃ m' ∈ indexSet M, m' - m = m_bar := by
      by_cases h0 : 0 ≤ m_bar
      · refine ⟨0, ?_, m_bar, ?_, sub_zero m_bar⟩ <;> rw [mem_indexSet] <;> omega
      · refine ⟨-m_bar, ?_, 0, ?_, by ring⟩ <;> rw [mem_indexSet] <;> omega
    have hex_n : ∃ n ∈ indexSet N, ∃ n' ∈ indexSet N, n' - n = n_bar := by
      by_cases h0 : 0 ≤ n_bar
      · refine ⟨0, ?_, n_bar, ?_, sub_zero n_bar⟩ <;> rw [mem_indexSet] <;> omega
      · refine ⟨-n_bar, ?_, 0, ?_, by ring⟩ <;> rw [mem_indexSet] <;> omega
    rcases hex_m with ⟨m, hm, m', hm', rfl⟩
    rcases hex_n with ⟨n, hn, n', hn', rfl⟩
    have h1 := h m hm m' hm' n hn n' hn'
    rw [l2Inner_whShift_eq_crossAmbiguity, kroneckerDelta_sub_comm m m',
      kroneckerDelta_sub_comm n n', mul_exp_eq_kroneckerDelta_iff] at h1
    exact h1
  · intro h m hm m' hm' n hn n' hn'
    rw [mem_indexSet] at hm hm' hn hn'
    rw [l2Inner_whShift_eq_crossAmbiguity, kroneckerDelta_sub_comm m m',
      kroneckerDelta_sub_comm n n', mul_exp_eq_kroneckerDelta_iff]
    apply h
    · rw [abs_le]; omega
    · rw [abs_le]; omega

/-- Local orthogonality on $\mathbb{Z}_M \times \mathbb{Z}_N$ (with $M, N \ge 1$) is equivalent to
the ambiguity condition
$\mathcal{A}_{g,g}(\bar{m}\mathcal{T}, \bar{n}\mathcal{F}) = \delta(\bar{m})\delta(\bar{n})$
for all $|\bar{m}| \le M - 1$ and $|\bar{n}| \le N - 1$, Eq. (13) (`\label{agg}`). -/
theorem isLocallyOrthogonal_iff_crossAmbiguity (g : ℝ → ℂ) (T_res F_res : ℝ)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    IsLocallyOrthogonal g T_res F_res M N ↔
      ∀ m_bar : ℤ, |m_bar| ≤ (M : ℤ) - 1 →
        ∀ n_bar : ℤ, |n_bar| ≤ (N : ℤ) - 1 →
          crossAmbiguity g g ((m_bar : ℝ) * T_res) ((n_bar : ℝ) * F_res) =
            kroneckerDelta m_bar * kroneckerDelta n_bar :=
  isLocallyBiorthogonal_iff_crossAmbiguity g g T_res F_res hM hN

/-- Unit $L^2(\mathbb{R})$ energy of the rectangular pulse $\Pi_{\mathfrak{T}}(t)$ for
$\mathfrak{T} > 0$. -/
theorem l2Inner_rectPulse_self {T_sym : ℝ} (hT : 0 < T_sym) :
    l2Inner (rectPulse T_sym) (rectPulse T_sym) = 1 := by
  rw [l2Inner_def]
  have hfun : (fun t : ℝ ↦ rectPulse T_sym t * starRingEnd ℂ (rectPulse T_sym t)) =
      (Set.Icc 0 T_sym).indicator (fun _ ↦ ((1 / T_sym : ℝ) : ℂ)) := by
    ext t
    by_cases ht : t ∈ Set.Icc 0 T_sym
    · rw [rectPulse_of_mem ht, Complex.conj_ofReal, ← Complex.ofReal_mul, Set.indicator_of_mem ht]
      congr 1; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hT.le]
    · rw [rectPulse_of_not_mem ht, zero_mul, Set.indicator_of_notMem ht]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.setIntegral_const, Real.volume_real_Icc_of_le hT.le, sub_zero,
    Complex.real_smul, ← Complex.ofReal_mul, mul_one_div_cancel hT.ne', Complex.ofReal_one]

/-- Discrete root-of-unity sum:
$\sum_{\dot{n}=0}^{N-1} e^{-j 2\pi n \dot{n} / N} = N \delta(n)$ for $N \ge 1$ and
$|n| \le N - 1$. -/
theorem sum_range_exp_neg_two_pi_div {N : ℕ} (hN : 1 ≤ N) {n : ℤ} (hn : |n| ≤ (N : ℤ) - 1) :
    (∑ n' ∈ Finset.range N,
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ))) =
      (N : ℂ) * kroneckerDelta n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · rw [kroneckerDelta_of_ne hn0, mul_zero]
    set r : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) / (N : ℝ))
    have hpow : ∀ n' : ℕ,
        Complex.exp (-2 * Real.pi * Complex.I * (n : ℝ) * (n' : ℝ) / (N : ℝ)) = r ^ n' := by
      intro n'; dsimp [r]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    have hr1 : r ≠ 1 := by
      intro hr
      rw [Complex.exp_eq_one_iff] at hr
      rcases hr with ⟨m, hm⟩
      have hpiI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrel : ((-n : ℤ) : ℂ) = ((m * (N : ℤ) : ℤ) : ℂ) := by
        apply mul_right_cancel₀ hpiI
        calc
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
            = (-2 * Real.pi * Complex.I * (n : ℝ) / (N : ℝ)) * (N : ℂ) := by
              push_cast; field_simp [hNc]
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hm]
          _ = ((m * (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      have hint_eq : -n = m * (N : ℤ) := Int.cast_injective hrel
      have habs : |n| = |m| * (N : ℤ) := by
        rw [← abs_neg, hint_eq, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
      have hm0 : m ≠ 0 := by
        rintro rfl; rw [zero_mul, neg_eq_zero] at hint_eq; exact hn0 hint_eq
      have hge : (N : ℤ) ≤ |n| := by
        rw [habs]; exact le_mul_of_one_le_left (Int.natCast_nonneg N) (Int.one_le_abs hm0)
      linarith
    rw [geom_sum_eq hr1]
    have hrN : r ^ N = 1 := by
      dsimp [r]; rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I (-n)]; congr 1
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hNc]
    rw [hrN, sub_self, zero_div]

/-! ### Multi-Carrier and ODDM Demodulation and Parseval Energy (Eqs. (4), (6)) -/

/-- Square-integrability of the multi-carrier transmit waveform `mcWaveform g T_res F_res M N X`
for `g ∈ L²(ℝ, ℂ)`. -/
theorem memLp_mcWaveform {g : ℝ → ℂ} (hg : MemLp g 2 (volume : Measure ℝ))
    (T_res F_res : ℝ) (M N : ℕ) (X : ℤ → ℤ → ℂ) :
    MemLp (mcWaveform g T_res F_res M N X) 2 (volume : Measure ℝ) := by
  have hdef : mcWaveform g T_res F_res M N X =
      ∑ m ∈ indexSet M, ∑ n ∈ indexSet N, X m n • whShift g T_res F_res m n := by
    ext t; simp [mcWaveform_def]
  rw [hdef]
  exact MeasureTheory.memLp_finsetSum' (indexSet M) fun m _ ↦
    MeasureTheory.memLp_finsetSum' (indexSet N) fun n _ ↦
      (memLp_whShift hg T_res F_res m n).const_smul (X m n)

/-- Matched-filter demodulation of the multi-carrier waveform `mcWaveform` (Eq. (4)) under local
biorthogonality: $\langle x, \gamma_{m',n'} \rangle = X_{m',n'}$ for
$(m', n') \in \mathbb{Z}_M \times \mathbb{Z}_N$. -/
theorem l2Inner_mcWaveform_whShift {g γ : ℝ → ℂ} {T_res F_res : ℝ} {M N : ℕ}
    (hb : IsLocallyBiorthogonal g γ T_res F_res M N)
    (hg : MemLp g 2 (volume : Measure ℝ)) (hγ : MemLp γ 2 (volume : Measure ℝ))
    (X : ℤ → ℤ → ℂ) {m' n' : ℤ} (hm' : m' ∈ indexSet M) (hn' : n' ∈ indexSet N) :
    l2Inner (mcWaveform g T_res F_res M N X) (whShift γ T_res F_res m' n') = X m' n' := by
  rw [l2Inner_def]
  have hfun : (fun t : ℝ ↦ mcWaveform g T_res F_res M N X t *
      starRingEnd ℂ (whShift γ T_res F_res m' n' t)) =
      fun t : ℝ ↦ ∑ m ∈ indexSet M, ∑ n ∈ indexSet N,
        X m n * (whShift g T_res F_res m n t *
          starRingEnd ℂ (whShift γ T_res F_res m' n' t)) := by
    ext t
    rw [mcWaveform_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hint_term : ∀ m n : ℤ,
      Integrable (fun t : ℝ ↦ X m n * (whShift g T_res F_res m n t *
        starRingEnd ℂ (whShift γ T_res F_res m' n' t))) volume := fun m n ↦
    (integrable_mul_conj_of_memLp (memLp_whShift hg T_res F_res m n)
      (memLp_whShift hγ T_res F_res m' n')).const_mul (X m n)
  rw [hfun, MeasureTheory.integral_finsetSum (indexSet M) fun m _ ↦
    MeasureTheory.integrable_finsetSum (indexSet N) fun n _ ↦ hint_term m n]
  have hrow : ∀ m ∈ indexSet M,
      (∫ t : ℝ, ∑ n ∈ indexSet N,
        X m n * (whShift g T_res F_res m n t *
          starRingEnd ℂ (whShift γ T_res F_res m' n' t))) =
        ∑ n ∈ indexSet N, X m n *
          l2Inner (whShift g T_res F_res m n) (whShift γ T_res F_res m' n') := by
    intro m _
    rw [MeasureTheory.integral_finsetSum (indexSet N) fun n _ ↦ hint_term m n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, l2Inner_def]
  rw [Finset.sum_congr rfl hrow]
  have hbio := (isLocallyBiorthogonal_def g γ T_res F_res M N).mp hb
  calc ∑ m ∈ indexSet M, ∑ n ∈ indexSet N,
        X m n * l2Inner (whShift g T_res F_res m n) (whShift γ T_res F_res m' n')
      = ∑ m ∈ indexSet M, ∑ n ∈ indexSet N,
          X m n * (kroneckerDelta (m - m') * kroneckerDelta (n - n')) :=
        Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ by
          rw [hbio m hm m' hm' n hn n' hn']
    _ = ∑ m ∈ indexSet M, X m n' * kroneckerDelta (m - m') := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_eq_single n' (fun n _ hne ↦ by
          rw [kroneckerDelta_of_ne (sub_ne_zero.mpr hne), mul_zero, mul_zero])
          (fun hnot ↦ (hnot hn').elim), sub_self, kroneckerDelta_zero, mul_one]
    _ = X m' n' := by
        rw [Finset.sum_eq_single m' (fun m _ hne ↦ by
          rw [kroneckerDelta_of_ne (sub_ne_zero.mpr hne), mul_zero])
          (fun hnot ↦ (hnot hm').elim), sub_self, kroneckerDelta_zero, mul_one]

/-- Biorthogonal Parseval pairing between `mcWaveform g` and `mcWaveform γ` under local
biorthogonality:
$\langle x_g, x_\gamma \rangle = \sum_{m \in \mathbb{Z}_M}\sum_{n \in \mathbb{Z}_N}
X_{m,n} Y_{m,n}^*$ (Eq. (4)). -/
theorem l2Inner_mcWaveform_biorthogonal {g γ : ℝ → ℂ} {T_res F_res : ℝ} {M N : ℕ}
    (hb : IsLocallyBiorthogonal g γ T_res F_res M N)
    (hg : MemLp g 2 (volume : Measure ℝ)) (hγ : MemLp γ 2 (volume : Measure ℝ))
    (X Y : ℤ → ℤ → ℂ) :
    l2Inner (mcWaveform g T_res F_res M N X) (mcWaveform γ T_res F_res M N Y) =
      ∑ m ∈ indexSet M, ∑ n ∈ indexSet N, X m n * starRingEnd ℂ (Y m n) := by
  rw [l2Inner_def]
  have hfun : (fun t : ℝ ↦ mcWaveform g T_res F_res M N X t *
      starRingEnd ℂ (mcWaveform γ T_res F_res M N Y t)) =
      fun t : ℝ ↦ ∑ m ∈ indexSet M, ∑ n ∈ indexSet N,
        starRingEnd ℂ (Y m n) *
          (mcWaveform g T_res F_res M N X t *
            starRingEnd ℂ (whShift γ T_res F_res m n t)) := by
    ext t
    rw [mcWaveform_def (g := γ), map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul]; ring
  have hint_term : ∀ m n : ℤ,
      Integrable (fun t : ℝ ↦ starRingEnd ℂ (Y m n) *
        (mcWaveform g T_res F_res M N X t *
          starRingEnd ℂ (whShift γ T_res F_res m n t))) volume := fun m n ↦
    (integrable_mul_conj_of_memLp (memLp_mcWaveform hg T_res F_res M N X)
      (memLp_whShift hγ T_res F_res m n)).const_mul _
  rw [hfun, MeasureTheory.integral_finsetSum (indexSet M) fun m _ ↦
    MeasureTheory.integrable_finsetSum (indexSet N) fun n _ ↦ hint_term m n]
  have hrow : ∀ m ∈ indexSet M,
      (∫ t : ℝ, ∑ n ∈ indexSet N,
        starRingEnd ℂ (Y m n) *
          (mcWaveform g T_res F_res M N X t *
            starRingEnd ℂ (whShift γ T_res F_res m n t))) =
        ∑ n ∈ indexSet N, starRingEnd ℂ (Y m n) *
          l2Inner (mcWaveform g T_res F_res M N X) (whShift γ T_res F_res m n) := by
    intro m _
    rw [MeasureTheory.integral_finsetSum (indexSet N) fun n _ ↦ hint_term m n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, l2Inner_def]
  rw [Finset.sum_congr rfl hrow]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  rw [l2Inner_mcWaveform_whShift hb hg hγ X hm hn, mul_comm]

/-- Parseval energy identity for `mcWaveform` under local orthogonality (Eq. (4)):
$\langle x, x \rangle = \sum_{m \in \mathbb{Z}_M}\sum_{n \in \mathbb{Z}_N} \|X_{m,n}\|^2$. -/
theorem l2Inner_mcWaveform_self {g : ℝ → ℂ} {T_res F_res : ℝ} {M N : ℕ}
    (ho : IsLocallyOrthogonal g T_res F_res M N)
    (hg : MemLp g 2 (volume : Measure ℝ)) (X : ℤ → ℤ → ℂ) :
    l2Inner (mcWaveform g T_res F_res M N X) (mcWaveform g T_res F_res M N X) =
      ∑ m ∈ indexSet M, ∑ n ∈ indexSet N, ((‖X m n‖ ^ 2 : ℝ) : ℂ) := by
  rw [l2Inner_mcWaveform_biorthogonal
    ((isLocallyOrthogonal_iff_isLocallyBiorthogonal_self g T_res F_res M N).mp ho) hg hg X X]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Complex.mul_conj', Complex.ofReal_pow]

/-- Real-valued $L^2(\mathbb{R})$ norm-squared Parseval identity for `mcWaveform` under local
orthogonality (Eq. (4)). -/
theorem norm_toLp_mcWaveform_sq {g : ℝ → ℂ} {T_res F_res : ℝ} {M N : ℕ}
    (ho : IsLocallyOrthogonal g T_res F_res M N)
    (hg : MemLp g 2 (volume : Measure ℝ)) (X : ℤ → ℤ → ℂ) :
    ‖(memLp_mcWaveform hg T_res F_res M N X).toLp (mcWaveform g T_res F_res M N X)‖ ^ 2 =
      ∑ m ∈ indexSet M, ∑ n ∈ indexSet N, ‖X m n‖ ^ 2 := by
  have hx := memLp_mcWaveform hg T_res F_res M N X
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (hx.toLp _), ← l2Inner_eq_inner_toLp hx hx,
    l2Inner_mcWaveform_self ho hg X]
  simp only [map_sum, RCLike.re_to_complex, Complex.ofReal_re]

private lemma memLp_ddop' {a : ℝ → ℂ} (ha : MemLp a 2 (volume : Measure ℝ)) (T : ℝ) (N : ℕ) :
    MemLp (ddop a T N) 2 (volume : Measure ℝ) := by
  have hdef : ddop a T N = ∑ n' ∈ Finset.range N, fun t : ℝ ↦ a (t - (n' : ℝ) * T) := by
    ext t; simp [ddop_apply]
  rw [hdef]
  exact MeasureTheory.memLp_finsetSum' (Finset.range N) fun n' _ ↦
    ha.comp_measurePreserving (measurePreserving_sub_right volume ((n' : ℝ) * T))

private lemma memLp_cyclicDdop' {a : ℝ → ℂ} (ha : MemLp a 2 (volume : Measure ℝ))
    (T : ℝ) (N D : ℕ) : MemLp (cyclicDdop a T N D) 2 (volume : Measure ℝ) := by
  have hdef : cyclicDdop a T N D =
      ∑ n ∈ Finset.Icc (-(D : ℤ)) ((N : ℤ) - 1 + (D : ℤ)),
        fun t : ℝ ↦ a (t - (n : ℝ) * T) := by
    ext t; simp [cyclicDdop_apply]
  rw [hdef]
  exact MeasureTheory.memLp_finsetSum' _ fun n _ ↦
    ha.comp_measurePreserving (measurePreserving_sub_right volume ((n : ℝ) * T))

/-- Square-integrability of the ODDM transmit waveform `oddmWaveform a T M N X` (Eq. (6)) for
$a \in L^2(\mathbb{R})$. -/
theorem memLp_oddmWaveform {a : ℝ → ℂ} (ha : MemLp a 2 (volume : Measure ℝ))
    (T : ℝ) (M N : ℕ) (X : ℤ → ℤ → ℂ) :
    MemLp (oddmWaveform a T M N X) 2 (volume : Measure ℝ) :=
  memLp_mcWaveform (memLp_ddop' ha T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N X

/-- Matched-filter demodulation of the ODDM waveform `oddmWaveform` (Eq. (6)) under local
orthogonality of `ddop a T N`. -/
theorem l2Inner_oddmWaveform_whShift {a : ℝ → ℂ} {T : ℝ} {M N : ℕ}
    (ho : IsLocallyOrthogonal (ddop a T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N)
    (ha : MemLp a 2 (volume : Measure ℝ)) (X : ℤ → ℤ → ℂ)
    {m' n' : ℤ} (hm' : m' ∈ indexSet M) (hn' : n' ∈ indexSet N) :
    l2Inner (oddmWaveform a T M N X)
        (whShift (ddop a T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) m' n') = X m' n' :=
  l2Inner_mcWaveform_whShift
    ((isLocallyOrthogonal_iff_isLocallyBiorthogonal_self _ _ _ _ _).mp ho)
    (memLp_ddop' ha T N) (memLp_ddop' ha T N) X hm' hn'

/-- Parseval energy identity for the ODDM waveform `oddmWaveform` (Eq. (6)) under local
orthogonality of `ddop a T N`. -/
theorem l2Inner_oddmWaveform_self {a : ℝ → ℂ} {T : ℝ} {M N : ℕ}
    (ho : IsLocallyOrthogonal (ddop a T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N)
    (ha : MemLp a 2 (volume : Measure ℝ)) (X : ℤ → ℤ → ℂ) :
    l2Inner (oddmWaveform a T M N X) (oddmWaveform a T M N X) =
      ∑ m ∈ indexSet M, ∑ n ∈ indexSet N, ((‖X m n‖ ^ 2 : ℝ) : ℂ) :=
  l2Inner_mcWaveform_self ho (memLp_ddop' ha T N) X

/-- Matched-filter demodulation of the cyclically extended ODDM transmit waveform under local
biorthogonality of `(cyclicDdop a T N D, ddop a T N)`. -/
theorem l2Inner_mcWaveform_cyclicDdop_whShift {a : ℝ → ℂ} {T : ℝ} {M N D : ℕ}
    (hb : IsLocallyBiorthogonal (cyclicDdop a T N D) (ddop a T N)
      (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N)
    (ha : MemLp a 2 (volume : Measure ℝ)) (X : ℤ → ℤ → ℂ)
    {m' n' : ℤ} (hm' : m' ∈ indexSet M) (hn' : n' ∈ indexSet N) :
    l2Inner (mcWaveform (cyclicDdop a T N D) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) M N X)
        (whShift (ddop a T N) (T / (M : ℝ)) (1 / ((N : ℝ) * T)) m' n') = X m' n' :=
  l2Inner_mcWaveform_whShift hb (memLp_cyclicDdop' ha T N D) (memLp_ddop' ha T N) X hm' hn'

end Papers.arxiv_2301_06721
