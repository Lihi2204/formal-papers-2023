module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongzhichao Wan, Jieao Zhu, Linglong Dai,
   "Can Continuous Aperture MIMO Achieve Much Better Performance than Discrete MIMO?",
   arXiv:2301.08411 (v1), https://arxiv.org/abs/2301.08411. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_08411/README.md.
-/

public import PaperLib.Analysis.FredholmDeterminant.Perturbation
public import PaperLib.Analysis.PositiveDefinite.MercerTrace
public import PaperLib.InformationTheory.ChannelCapacity.GaussianMIMO.Channel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2301_08411.GreenFunction

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Section 2 (2.2–2.4): Continuous and Discrete MIMO Electromagnetic Channel Models

This module formalizes Sections 2.2–2.4 of Wan–Zhu–Dai (`arXiv:2301.08411v1`) under standard Lean
axioms, building on `Papers.arxiv_2301_08411.GreenFunction`:

1. **Continuous transceiver integral operator** (`kernelE`, `sourceToRxOp`, `transceiverOp`):
   factorization $T_E = T_G \circ T_G^\dagger$, self-adjointness, positivity, compactness,
   trace-class nuclearity, diagonal trace identity `transceiverOp_operatorTrace_eq_integral_diag`
   (eq. (9)), and **Corollary 1** expressing continuous mutual information $I_0$ both as the
   spectral series $\sum_k \log(1 + \lambda_k / (n_0/2))$ (eq. (10)) and as the Fredholm
   determinant $\log \det(\mathbf{1} + \frac{2}{n_0} T_E)$ (eq. (11)).
2. **Discrete receiver and transceiver models**: SNR-controlled noise powers $n_1$ (eq. (12))
   and $n_2$ (eq. (17)), mutual informations $I_1$ (eq. (13)) and $I_2$ (eq. (18)), intermediate
   quantities $I_0', I_0''$, and **Lemma 1** on composite midpoint convergence of $n_1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08411

open Complex Filter MeasureTheory PaperLib Set
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Topology

/-! ### 2. Continuous Transceiver Integral Operator and Corollary 1 (eqs. (6)–(11)) -/

section ContinuousTransceiver

/-- Canonical Lebesgue subtype measure on `[0, l]`. -/
def iccMeasure (l : ℝ) : Measure (Set.Icc (0 : ℝ) l) :=
  Measure.comap (Subtype.val : Set.Icc (0 : ℝ) l → ℝ) volume

theorem iccMeasure_def (l : ℝ) :
    iccMeasure l = Measure.comap (Subtype.val : Set.Icc (0 : ℝ) l → ℝ) volume := by
  rw [iccMeasure]

instance instIsFiniteMeasureIccMeasure (l : ℝ) : IsFiniteMeasure (iccMeasure l) := by
  rw [iccMeasure_def]; exact MeasureTheory.instIsFiniteMeasureComapSubtypeIcc 0 l

private lemma continuous_greenScalar_comp {α : Type*} [TopologicalSpace α]
    {d lam Z₀ : ℝ} (hd : d ≠ 0) {u v : α → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun a ↦ greenScalar d lam Z₀ (u a) (v a)) := by
  simp_rw [greenScalar_eq_greenProfile]
  exact (contDiff_greenProfile (lam := lam) (Z₀ := Z₀) hd).continuous.comp (hu.sub hv)

/-- Autocorrelation kernel $K_E(r, r') = P \int_0^l G(r, s) G^*(r', s)\,\mathrm{d}s$
from eq. (6). -/
def kernelE (l d lam Z₀ P r r' : ℝ) : ℂ :=
  (P : ℂ) * ∫ s in (0 : ℝ)..l,
    greenScalar d lam Z₀ r s * starRingEnd ℂ (greenScalar d lam Z₀ r' s)

theorem kernelE_def (l d lam Z₀ P r r' : ℝ) :
    kernelE l d lam Z₀ P r r' =
      (P : ℂ) * ∫ s in (0 : ℝ)..l,
        greenScalar d lam Z₀ r s * starRingEnd ℂ (greenScalar d lam Z₀ r' s) := by
  rw [kernelE]

theorem kernelE_conj_symm (l d lam Z₀ P r r' : ℝ) :
    starRingEnd ℂ (kernelE l d lam Z₀ P r' r) = kernelE l d lam Z₀ P r r' := by
  rw [kernelE_def, kernelE_def, map_mul, Complex.conj_ofReal,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul, mul_comm]

theorem kernelE_diag_eq (l d lam Z₀ P r : ℝ) :
    kernelE l d lam Z₀ P r r =
      ((P * ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2 : ℝ) : ℂ) := by
  rw [kernelE_def, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  congr 2; funext s; rw [Complex.mul_conj', ← Complex.ofReal_pow]

theorem re_kernelE_diag_eq (l d lam Z₀ P r : ℝ) :
    (kernelE l d lam Z₀ P r r).re = P * ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2 := by
  rw [kernelE_diag_eq, Complex.ofReal_re]

theorem re_kernelE_diag_pos {l d lam Z₀ P : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (r : ℝ) : 0 < (kernelE l d lam Z₀ P r r).re := by
  rw [re_kernelE_diag_eq]
  have hcont : Continuous (fun s : ℝ ↦ ‖greenScalar d lam Z₀ r s‖ ^ 2) :=
    (continuous_greenScalar_comp hd.ne' continuous_const continuous_id).norm.pow 2
  exact mul_pos hP (intervalIntegral.integral_pos hl hcont.continuousOn
    (fun s _ ↦ sq_nonneg _)
    ⟨0, ⟨le_rfl, hl.le⟩, sq_pos_of_pos (norm_greenScalar_pos hd hlam hZ₀ r 0)⟩)

theorem intervalIntegral_re_kernelE_diag_pos {l d lam Z₀ P : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) :
    0 < ∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re := by
  have hg : Continuous (fun p : ℝ × ℝ ↦ ‖greenScalar d lam Z₀ p.1 p.2‖ ^ 2) :=
    (continuous_greenScalar_comp hd.ne' continuous_fst continuous_snd).norm.pow 2
  have hcont : Continuous (fun r : ℝ ↦ (kernelE l d lam Z₀ P r r).re) := by
    simp_rw [re_kernelE_diag_eq]
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 l)
  exact intervalIntegral.integral_pos hl hcont.continuousOn
    (fun r _ ↦ (re_kernelE_diag_pos hl hd hlam hZ₀ hP r).le)
    ⟨0, ⟨le_rfl, hl.le⟩, re_kernelE_diag_pos hl hd hlam hZ₀ hP 0⟩

theorem contDiff_kernelE {l d lam Z₀ P : ℝ} (hd : d ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ kernelE l d lam Z₀ P p.1 p.2) := by
  have hG : ContDiff ℝ (⊤ : ℕ∞) (greenProfile d lam Z₀) :=
    (contDiff_greenProfile (lam := lam) (Z₀ := Z₀) hd).of_le le_top
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ greenScalar d lam Z₀ q.1.1 q.2) := by
    simp_rw [greenScalar_eq_greenProfile]
    exact hG.comp (((contDiff_fst (E := ℝ) (F := ℝ)).comp contDiff_fst).sub contDiff_snd)
  have h2 : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : (ℝ × ℝ) × ℝ ↦ starRingEnd ℂ (greenScalar d lam Z₀ q.1.2 q.2)) := by
    have h2' := (Complex.conjCLE.contDiff (n := (⊤ : ℕ∞))).comp
      (hG.comp (((contDiff_snd (E := ℝ) (F := ℝ)).comp contDiff_fst).sub contDiff_snd))
    simpa only [Function.comp_def, Complex.conjCLE_apply, ← greenScalar_eq_greenProfile] using h2'
  have hint : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..l,
      greenScalar d lam Z₀ x.1 s * starRingEnd ℂ (greenScalar d lam Z₀ x.2 s)) :=
    (h1.mul h2).parametric_intervalIntegral (H := ℝ × ℝ) (a := 0) (b := l)
  rw [show (fun p : ℝ × ℝ ↦ kernelE l d lam Z₀ P p.1 p.2) =
      fun x : ℝ × ℝ ↦ (P : ℂ) * ∫ s in (0 : ℝ)..l,
        greenScalar d lam Z₀ x.1 s * starRingEnd ℂ (greenScalar d lam Z₀ x.2 s) from
    funext fun p ↦ kernelE_def l d lam Z₀ P p.1 p.2]
  exact (contDiff_const (c := (P : ℂ))).mul hint

private lemma continuous_kernelE_comp {α : Type*} [TopologicalSpace α]
    {l d lam Z₀ P : ℝ} (hd : d ≠ 0) {u v : α → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun a ↦ kernelE l d lam Z₀ P (u a) (v a)) := by
  have hg : Continuous (fun q : α × ℝ ↦ greenScalar d lam Z₀ (u q.1) q.2 *
      starRingEnd ℂ (greenScalar d lam Z₀ (v q.1) q.2)) :=
    (continuous_greenScalar_comp hd (hu.comp continuous_fst) continuous_snd).mul
      (Complex.conjCLE.continuous.comp
        (continuous_greenScalar_comp hd (hv.comp continuous_fst) continuous_snd))
  simpa only [kernelE_def] using
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 l).const_mul
      (P : ℂ)

theorem contDiff_re_kernelE_diag {l d lam Z₀ P : ℝ} (hd : d ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ (kernelE l d lam Z₀ P r r).re) := by
  have h := (Complex.reCLM.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_kernelE (l := l) (lam := lam) (Z₀ := Z₀) (P := P) hd).comp
      (contDiff_id.prodMk contDiff_id))
  simpa only [Function.comp_def, Complex.reCLM_apply, id_eq] using h

theorem exists_bound_iteratedFDeriv_kernelE {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc 0 l, ∀ r' ∈ Set.Icc 0 l,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ ↦ kernelE l d lam Z₀ P p.1 p.2) (r, r')‖ ≤ C := by
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, hl⟩, ⟨le_rfl, hl⟩⟩
    (((contDiff_kernelE hd).of_le (WithTop.coe_le_coe.2 le_top)).continuous_iteratedFDeriv
      le_rfl).norm.continuousOn
  exact ⟨‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ ↦ kernelE l d lam Z₀ P q.1 q.2) p₀‖,
    norm_nonneg _, fun r hr r' hr' ↦ hp₀ ⟨hr, hr'⟩⟩

theorem exists_bound_iteratedDeriv_re_kernelE_diag {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Set.Icc 0 l,
      ‖iteratedDeriv k (fun t : ℝ ↦ (kernelE l d lam Z₀ P t t).re) r‖ ≤ C := by
  obtain ⟨r₀, _, hr₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hl⟩⟩
    (((contDiff_re_kernelE_diag hd).of_le (WithTop.coe_le_coe.2 le_top)).continuous_iteratedDeriv
      k le_rfl).norm.continuousOn
  exact ⟨‖iteratedDeriv k (fun u : ℝ ↦ (kernelE l d lam Z₀ P u u).re) r₀‖,
    norm_nonneg _, fun r hr ↦ hr₀ hr⟩

/-- Square-integrable Green kernel $(r, s) \mapsto \sqrt{P} G(r, s)$ on $[0, l]^2$. -/
def greenKernelL2 (l d lam Z₀ P : ℝ) : Lp ℂ 2 ((iccMeasure l).prod (iccMeasure l)) :=
  if hd : d = 0 then 0
  else ContinuousMap.toLp (E := ℂ) 2 ((iccMeasure l).prod (iccMeasure l)) ℂ
    ⟨fun p ↦ (Real.sqrt P : ℂ) * greenScalar d lam Z₀ p.1.1 p.2.1,
      ((contDiff_greenScalar hd).continuous.comp
        (continuous_subtype_val.prodMap continuous_subtype_val)).const_mul _⟩

/-- Square-integrable autocorrelation kernel $(r, r') \mapsto K_E(r, r')$ on $[0, l]^2$. -/
def kernelEL2 (l d lam Z₀ P : ℝ) : Lp ℂ 2 ((iccMeasure l).prod (iccMeasure l)) :=
  if hd : d = 0 then 0
  else ContinuousMap.toLp (E := ℂ) 2 ((iccMeasure l).prod (iccMeasure l)) ℂ
    ⟨fun p ↦ kernelE l d lam Z₀ P p.1.1 p.2.1, by
      simp_rw [kernelE_def, greenScalar_eq_greenProfile]
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (((contDiff_greenProfile hd).continuous.comp ((continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst)).sub continuous_snd)).mul
          (Complex.conjCLE.continuous.comp ((contDiff_greenProfile hd).continuous.comp
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
              continuous_snd)))) 0 l).const_mul _⟩

theorem greenKernelL2_def (l d lam Z₀ P : ℝ) :
    greenKernelL2 l d lam Z₀ P = if hd : d = 0 then 0
      else ContinuousMap.toLp (E := ℂ) 2 ((iccMeasure l).prod (iccMeasure l)) ℂ
        ⟨fun p ↦ (Real.sqrt P : ℂ) * greenScalar d lam Z₀ p.1.1 p.2.1,
          ((contDiff_greenScalar hd).continuous.comp
            (continuous_subtype_val.prodMap continuous_subtype_val)).const_mul _⟩ := by
  rw [greenKernelL2]

theorem kernelEL2_def (l d lam Z₀ P : ℝ) :
    kernelEL2 l d lam Z₀ P = if hd : d = 0 then 0
      else ContinuousMap.toLp (E := ℂ) 2 ((iccMeasure l).prod (iccMeasure l)) ℂ
        ⟨fun p ↦ kernelE l d lam Z₀ P p.1.1 p.2.1, by
          simp_rw [kernelE_def, greenScalar_eq_greenProfile]
          exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (((contDiff_greenProfile hd).continuous.comp ((continuous_subtype_val.comp
              (continuous_fst.comp continuous_fst)).sub continuous_snd)).mul
              (Complex.conjCLE.continuous.comp ((contDiff_greenProfile hd).continuous.comp
                ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub
                  continuous_snd)))) 0 l).const_mul _⟩ := by rw [kernelEL2]

theorem coeFn_greenKernelL2 {l d lam Z₀ P : ℝ} (hd : d ≠ 0) :
    greenKernelL2 l d lam Z₀ P =ᵐ[(iccMeasure l).prod (iccMeasure l)]
      fun p ↦ (Real.sqrt P : ℂ) * greenScalar d lam Z₀ p.1.1 p.2.1 := by
  rw [greenKernelL2_def, dite_eq_right hd]
  exact ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (iccMeasure l).prod (iccMeasure l))
    (𝕜 := ℂ) _

theorem coeFn_kernelEL2 {l d lam Z₀ P : ℝ} (hd : d ≠ 0) :
    kernelEL2 l d lam Z₀ P =ᵐ[(iccMeasure l).prod (iccMeasure l)]
      fun p ↦ kernelE l d lam Z₀ P p.1.1 p.2.1 := by
  rw [kernelEL2_def, dite_eq_right hd]
  exact ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (iccMeasure l).prod (iccMeasure l))
    (𝕜 := ℂ) _

/-- Source-to-receiver integral operator $T \phi(r) = \sqrt{P} \int_0^l G(r, s)
\phi(s)\,\mathrm{d}s$ on $L^2([0, l])$. -/
def sourceToRxOp (l d lam Z₀ P : ℝ) : Lp ℂ 2 (iccMeasure l) →L[ℂ] Lp ℂ 2 (iccMeasure l) :=
  hilbertSchmidtIntegralCLM (greenKernelL2 l d lam Z₀ P)

theorem sourceToRxOp_def (l d lam Z₀ P : ℝ) :
    sourceToRxOp l d lam Z₀ P = hilbertSchmidtIntegralCLM (greenKernelL2 l d lam Z₀ P) := by
  rw [sourceToRxOp]

/-- Autocorrelation integral operator $T_E = T \circ T^\dagger$ on $L^2([0, l])$. -/
def transceiverOp (l d lam Z₀ P : ℝ) : Lp ℂ 2 (iccMeasure l) →L[ℂ] Lp ℂ 2 (iccMeasure l) :=
  sourceToRxOp l d lam Z₀ P ∘L ContinuousLinearMap.adjoint (sourceToRxOp l d lam Z₀ P)

theorem transceiverOp_def (l d lam Z₀ P : ℝ) :
    transceiverOp l d lam Z₀ P =
      sourceToRxOp l d lam Z₀ P ∘L ContinuousLinearMap.adjoint (sourceToRxOp l d lam Z₀ P) := by
  rw [transceiverOp]

theorem compKernelL2_greenKernelL2_adjoint {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (hP : 0 ≤ P) :
    compKernelL2 (greenKernelL2 l d lam Z₀ P)
        (adjointKernelL2 (greenKernelL2 l d lam Z₀ P)) = kernelEL2 l d lam Z₀ P := by
  let μ := iccMeasure l; let K := greenKernelL2 l d lam Z₀ P
  refine compKernelL2_eq_iff.2 ?_
  have hK : K =ᵐ[μ.prod μ] fun p ↦ (Real.sqrt P : ℂ) * greenScalar d lam Z₀ p.1.1 p.2.1 :=
    coeFn_greenKernelL2 hd
  have hAdj : adjointKernelL2 K =ᵐ[μ.prod μ]
      fun p ↦ starRingEnd ℂ ((Real.sqrt P : ℂ) * greenScalar d lam Z₀ p.2.1 p.1.1) := by
    filter_upwards [coeFn_adjointKernelL2 K,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hK]
      with p hp1 hp2
    rw [hp1]; exact congrArg (starRingEnd ℂ) hp2
  have hK_fst := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod hK)
  have hAdj_snd := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually
    (Measure.ae_ae_of_ae_prod <|
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hAdj)
  filter_upwards [hK_fst, hAdj_snd, coeFn_kernelEL2 hd] with q hq1 hq2 hqL
  rw [hqL]
  calc ∫ s, K (q.1, s) * adjointKernelL2 K (s, q.2) ∂μ
      = ∫ s, (P : ℂ) * (greenScalar d lam Z₀ q.1.1 s.1 *
          starRingEnd ℂ (greenScalar d lam Z₀ q.2.1 s.1)) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hq1, hq2] with s hs1 hs2
        have hsq : (Real.sqrt P : ℂ) ^ 2 = (P : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt hP]
        have hs2' : adjointKernelL2 K (s, q.2) =
            starRingEnd ℂ ((Real.sqrt P : ℂ) * greenScalar d lam Z₀ q.2.1 s.1) := hs2
        rw [hs1, hs2', map_mul, Complex.conj_ofReal]; ring_nf; rw [hsq]; ring
    _ = (P : ℂ) * ∫ s, greenScalar d lam Z₀ q.1.1 s.1 *
          starRingEnd ℂ (greenScalar d lam Z₀ q.2.1 s.1) ∂μ := integral_const_mul _ _
    _ = kernelE l d lam Z₀ P q.1.1 q.2.1 := by
        dsimp only [μ]; rw [kernelE_def, iccMeasure_def]; congr 1
        exact MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral hl
          (g' := fun s ↦ greenScalar d lam Z₀ q.1.1 s *
            starRingEnd ℂ (greenScalar d lam Z₀ q.2.1 s)) fun _ ↦ rfl

/-- Integral representation $T_E = \mathcal{T}_{K_E}$ of the autocorrelation operator. -/
theorem transceiverOp_eq_hilbertSchmidtIntegralCLM {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (hP : 0 ≤ P) :
    transceiverOp l d lam Z₀ P = hilbertSchmidtIntegralCLM (kernelEL2 l d lam Z₀ P) := by
  rw [transceiverOp_def, sourceToRxOp_def, adjoint_hilbertSchmidtIntegralCLM,
    ← hilbertSchmidtIntegralCLM_compKernelL2, compKernelL2_greenKernelL2_adjoint hl hd hP]

theorem transceiverOp_isPositive (l d lam Z₀ P : ℝ) :
    (transceiverOp l d lam Z₀ P).IsPositive :=
  transceiverOp_def l d lam Z₀ P ▸ ContinuousLinearMap.isPositive_self_comp_adjoint _

theorem transceiverOp_isSelfAdjoint (l d lam Z₀ P : ℝ) :
    IsSelfAdjoint (transceiverOp l d lam Z₀ P) :=
  (transceiverOp_isPositive l d lam Z₀ P).isSelfAdjoint

theorem transceiverOp_isHilbertSchmidt (l d lam Z₀ P : ℝ) :
    (transceiverOp l d lam Z₀ P).IsHilbertSchmidt :=
  transceiverOp_def l d lam Z₀ P ▸ sourceToRxOp_def l d lam Z₀ P ▸
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _).comp_right _

theorem transceiverOp_isCompactOperator (l d lam Z₀ P : ℝ) :
    IsCompactOperator (transceiverOp l d lam Z₀ P) :=
  transceiverOp_def l d lam Z₀ P ▸ sourceToRxOp_def l d lam Z₀ P ▸
    (isCompactOperator_hilbertSchmidtIntegralCLM _).comp_clm _

theorem transceiverOp_nuclearENorm_lt_top (l d lam Z₀ P : ℝ) :
    (transceiverOp l d lam Z₀ P).nuclearENorm < ⊤ :=
  transceiverOp_def l d lam Z₀ P ▸ sourceToRxOp_def l d lam Z₀ P ▸
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _).nuclearENorm_comp_lt_top
      (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _).adjoint

theorem transceiverOp_mem_traceClass (l d lam Z₀ P : ℝ) :
    transceiverOp l d lam Z₀ P ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (Lp ℂ 2 (iccMeasure l)) (Lp ℂ 2 (iccMeasure l))).finiteSubmodule :=
  transceiverOp_def l d lam Z₀ P ▸ sourceToRxOp_def l d lam Z₀ P ▸
    (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _).comp_mem_traceClass
      (PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _).adjoint

/-- Every eigenvalue of $T_E$ is real and nonnegative. -/
theorem transceiverOp_eigenvalue_nonneg {l d lam Z₀ P : ℝ} {lam_k : ℂ}
    {φ : Lp ℂ 2 (iccMeasure l)} (hφ : φ ≠ 0)
    (heig : transceiverOp l d lam Z₀ P φ = lam_k • φ) : 0 ≤ lam_k.re ∧ lam_k.im = 0 := by
  have hinner := (transceiverOp_isPositive l d lam Z₀ P).inner_nonneg_right φ
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K] at hinner
  have hnorm_pos : (0 : ℝ) < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hφ)
  have hmul : (0 : ℂ) ≤ lam_k * ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using hinner
  simp only [Complex.nonneg_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add] at hmul
  exact ⟨nonneg_of_mul_nonneg_left hmul.1 hnorm_pos,
    (mul_eq_zero.1 hmul.2.symm).resolve_right hnorm_pos.ne'⟩

/-- Eq. (9) (`equ_trace_TE`): $\mathrm{tr}(T_E) = \int_0^l K_E(r, r)\,\mathrm{d}r$. -/
theorem transceiverOp_operatorTrace_eq_integral_diag {l d lam Z₀ P : ℝ} (hl : 0 ≤ l)
    (hd : d ≠ 0) (hP : 0 ≤ P) :
    (transceiverOp l d lam Z₀ P).operatorTrace = ∫ r in (0 : ℝ)..l, kernelE l d lam Z₀ P r r := by
  let μ := iccMeasure l; let K := greenKernelL2 l d lam Z₀ P
  rw [transceiverOp_def, sourceToRxOp_def, adjoint_hilbertSchmidtIntegralCLM,
    PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM]
  let f : Set.Icc (0 : ℝ) l × Set.Icc (0 : ℝ) l → ℂ := fun p ↦ (P : ℂ) *
    (greenScalar d lam Z₀ p.2.1 p.1.1 * starRingEnd ℂ (greenScalar d lam Z₀ p.2.1 p.1.1))
  have hf_eq : (fun p : Set.Icc (0 : ℝ) l × Set.Icc (0 : ℝ) l ↦
      K p.swap * adjointKernelL2 K p) =ᵐ[μ.prod μ] f := by
    filter_upwards [(Measure.measurePreserving_swap (μ := μ)
        (ν := μ)).quasiMeasurePreserving.ae_eq_comp (coeFn_greenKernelL2 hd),
      coeFn_adjointKernelL2 K] with p hp1 hp2
    have hsq : (Real.sqrt P : ℂ) ^ 2 = (P : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hP]
    have hp1' : K p.swap = (Real.sqrt P : ℂ) * greenScalar d lam Z₀ p.2.1 p.1.1 := hp1
    rw [hp2, hp1', map_mul, Complex.conj_ofReal]; dsimp only [f]
    ring_nf; rw [hsq]; ring
  have hf_cont : Continuous f := by
    have hg : Continuous (fun p : Set.Icc (0 : ℝ) l × Set.Icc (0 : ℝ) l ↦
        greenScalar d lam Z₀ p.2.1 p.1.1) :=
      continuous_greenScalar_comp hd (continuous_subtype_val.comp continuous_snd)
        (continuous_subtype_val.comp continuous_fst)
    exact continuous_const.mul (hg.mul (Complex.conjCLE.continuous.comp hg))
  rw [integral_congr_ae hf_eq, integral_prod_symm _
    (hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))]
  have hinner (r : Set.Icc (0 : ℝ) l) : (∫ s : Set.Icc (0 : ℝ) l, f (s, r) ∂μ) =
      kernelE l d lam Z₀ P r.1 r.1 := by
    simp only [f]; dsimp only [μ]; rw [integral_const_mul, kernelE_def, iccMeasure_def]; congr 1
    exact MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral hl
      (g' := fun s ↦ greenScalar d lam Z₀ r.1 s * starRingEnd ℂ (greenScalar d lam Z₀ r.1 s))
      fun _ ↦ rfl
  simp_rw [hinner]; dsimp only [μ]; rw [iccMeasure_def]
  exact MeasureTheory.integral_comap_subtype_Icc_eq_intervalIntegral hl
    (g' := fun r ↦ kernelE l d lam Z₀ P r r) fun _ ↦ rfl

/-- Eq. (9) (`equ_trace_TE`), double integral form:
$\mathrm{tr}(T_E) = P \int_0^l \int_0^l G(r, s) G^*(r, s)\,\mathrm{d}r\,\mathrm{d}s$. -/
theorem transceiverOp_operatorTrace_eq_double_integral {l d lam Z₀ P : ℝ} (hl : 0 ≤ l)
    (hd : d ≠ 0) (hP : 0 ≤ P) :
    (transceiverOp l d lam Z₀ P).operatorTrace =
      (P : ℂ) * ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l,
        greenScalar d lam Z₀ r s * starRingEnd ℂ (greenScalar d lam Z₀ r s) := by
  rw [transceiverOp_operatorTrace_eq_integral_diag hl hd hP]; simp_rw [kernelE_def]
  exact intervalIntegral.integral_const_mul _ _

theorem re_transceiverOp_operatorTrace_eq {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (hP : 0 ≤ P) :
    ((transceiverOp l d lam Z₀ P).operatorTrace).re =
      ∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re := by
  rw [transceiverOp_operatorTrace_eq_integral_diag hl hd hP]
  have hcont : Continuous (fun r : ℝ ↦ kernelE l d lam Z₀ P r r) :=
    continuous_kernelE_comp hd continuous_id continuous_id
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable 0 l)]; rfl

/-- Spectral decomposition of $T_E$: orthonormal Hilbert basis of nonnegative real eigenvectors
with summable eigenvalues summing to $\mathrm{tr}(T_E)$. -/
theorem exists_hilbertBasis_eigenvectors_transceiverOp (l d lam Z₀ P : ℝ) :
    ∃ (s : Set (Lp ℂ 2 (iccMeasure l)))
      (b : HilbertBasis s ℂ (Lp ℂ 2 (iccMeasure l))) (ev : s → ℝ),
      ⇑b = ((↑) : s → Lp ℂ 2 (iccMeasure l)) ∧ (∀ x : s, 0 ≤ ev x) ∧
      (∀ x : s, transceiverOp l d lam Z₀ P (b x) = (ev x : ℂ) • b x) ∧
      Summable ev ∧ ((∑' x : s, ev x : ℝ) : ℂ) = (transceiverOp l d lam Z₀ P).operatorTrace := by
  obtain ⟨s, b, nu, hb, hvec⟩ :=
    (transceiverOp l d lam Z₀ P).exists_hilbertBasis_forall_hasEigenvector
      (transceiverOp_isCompactOperator l d lam Z₀ P)
      (transceiverOp_isPositive l d lam Z₀ P).isSymmetric
  have h_apply (x : s) : transceiverOp l d lam Z₀ P (b x) = nu x • b x := by
    rw [hb]; exact (hvec x).apply_eq_smul
  have hne (x : s) : (b x : Lp ℂ 2 (iccMeasure l)) ≠ 0 := fun h0 ↦ by
    have := b.orthonormal.1 x; rw [h0, norm_zero] at this; exact zero_ne_one this
  have heig (x : s) : 0 ≤ (nu x).re ∧ (nu x).im = 0 :=
    transceiverOp_eigenvalue_nonneg (hne x) (h_apply x)
  have hnu_eq (x : s) : (((nu x).re : ℝ) : ℂ) = nu x := Complex.ext rfl (heig x).2.symm
  have hsum_norm := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
    (transceiverOp_mem_traceClass l d lam Z₀ P) b
  have hinner (x : s) : ⟪b x, transceiverOp l d lam Z₀ P (b x)⟫_ℂ = ((nu x).re : ℂ) := by
    rw [h_apply x, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 x]
    simp [hnu_eq x]
  have htr : ((∑' x : s, (nu x).re : ℝ) : ℂ) = (transceiverOp l d lam Z₀ P).operatorTrace := by
    rw [Complex.ofReal_tsum]
    simpa only [hinner] using
      ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
        (transceiverOp_mem_traceClass l d lam Z₀ P) b
  exact ⟨s, b, fun x ↦ (nu x).re, hb, fun x ↦ (heig x).1,
    fun x ↦ by rw [hnu_eq x]; exact h_apply x,
    hsum_norm.congr fun x ↦ by rw [hinner x, Complex.norm_of_nonneg (heig x).1], htr⟩

/-- Continuous-aperture mutual information $I_0(J; Y) = \log \det(\mathbf{1} +
\frac{2}{n_0} T_E)$ from eq. (11). -/
def continuousMutualInfo (l d lam Z₀ P n₀ : ℝ) : ℝ :=
  Real.log (Complex.re (((2 / n₀ : ℝ) : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet)

theorem continuousMutualInfo_def (l d lam Z₀ P n₀ : ℝ) :
    continuousMutualInfo l d lam Z₀ P n₀ =
      Real.log (Complex.re (((2 / n₀ : ℝ) : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet) := by
  rw [continuousMutualInfo]

theorem re_fredholmDet_smul_transceiverOp_eq_exp_tsum {l d lam Z₀ P c : ℝ} (hc : 0 ≤ c)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (iccMeasure l))) {ev : ι → ℝ}
    (hev₀ : ∀ i, 0 ≤ ev i) (hdiag : ∀ i, transceiverOp l d lam Z₀ P (b i) = (ev i : ℂ) • b i) :
    Summable (fun i ↦ Real.log (1 + c * ev i)) ∧
      (((c : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re =
        Real.exp (∑' i, Real.log (1 + c * ev i)) := by
  have hsum_c : Summable fun i ↦ c * ev i :=
    ((ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass
      (transceiverOp_mem_traceClass l d lam Z₀ P) b).congr fun i ↦ by
      rw [hdiag i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp [hev₀ i]).mul_left c
  have hA_diag (i : ι) :
      ((c : ℂ) • transceiverOp l d lam Z₀ P) (b i) = ((c * ev i : ℝ) : ℂ) • b i := by
    rw [FunLike.coe_smul, Pi.smul_apply, hdiag i, smul_smul, Complex.ofReal_mul]
  have hdet := (ContinuousLinearMap.fredholmDet_eq_tprod_of_hilbertBasis_diagonal b
    (hsum_c.congr fun i ↦ (Complex.norm_of_nonneg (mul_nonneg hc (hev₀ i))).symm) hA_diag).2.2
  have hsum_log : Summable fun i ↦ Real.log (1 + c * ev i) :=
    Real.summable_log_one_add_of_summable hsum_c
  have hprod_real : HasProd (fun i ↦ 1 + c * ev i) (Real.exp (∑' i, Real.log (1 + c * ev i))) :=
    Real.hasProd_of_hasSum_log (fun i ↦ by linarith [mul_nonneg hc (hev₀ i)]) hsum_log.hasSum
  have hprod_eq : (∏' i, (1 + ((c * ev i : ℝ) : ℂ))) =
      ((Real.exp (∑' i, Real.log (1 + c * ev i)) : ℝ) : ℂ) := by
    simpa [Function.comp_def] using
      (hprod_real.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq
  rw [hprod_eq] at hdet; exact ⟨hsum_log, by rw [hdet, Complex.ofReal_re]⟩

/-- **Corollary 1** (`mercer_mutual_information` / `Fredholm_mutual_information`, eqs. (10)–(11)):
for any Hilbert basis diagonalizing $T_E$ with eigenvalues $\lambda_k \ge 0$ and $n_0 > 0$,
$I_0 = \sum_k \log(1 + \lambda_k / (n_0 / 2))$. -/
theorem continuousMutualInfo_eq_tsum_log_of_hilbertBasis {l d lam Z₀ P n₀ : ℝ} (hn₀ : 0 < n₀)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (iccMeasure l))) {ev : ι → ℝ}
    (hev₀ : ∀ i, 0 ≤ ev i) (hdiag : ∀ i, transceiverOp l d lam Z₀ P (b i) = (ev i : ℂ) • b i) :
    continuousMutualInfo l d lam Z₀ P n₀ = ∑' i, Real.log (1 + ev i / (n₀ / 2)) := by
  have hre := (re_fredholmDet_smul_transceiverOp_eq_exp_tsum (by positivity : 0 ≤ 2 / n₀)
    b hev₀ hdiag).2
  rw [continuousMutualInfo_def, hre, Real.log_exp]
  exact tsum_congr fun i ↦ by rw [show 2 / n₀ * ev i = ev i / (n₀ / 2) by field_simp [hn₀.ne']]

/-- **Corollary 1** (existential spectral series form). -/
theorem exists_mercer_mutual_information (l d lam Z₀ P : ℝ) {n₀ : ℝ} (hn₀ : 0 < n₀) :
    ∃ (s : Set (Lp ℂ 2 (iccMeasure l)))
      (b : HilbertBasis s ℂ (Lp ℂ 2 (iccMeasure l))) (ev : s → ℝ),
      ⇑b = ((↑) : s → Lp ℂ 2 (iccMeasure l)) ∧ (∀ x : s, 0 ≤ ev x) ∧
      (∀ x : s, transceiverOp l d lam Z₀ P (b x) = (ev x : ℂ) • b x) ∧ Summable ev ∧
      ((∑' x : s, ev x : ℝ) : ℂ) = (transceiverOp l d lam Z₀ P).operatorTrace ∧
      continuousMutualInfo l d lam Z₀ P n₀ = ∑' x : s, Real.log (1 + ev x / (n₀ / 2)) := by
  obtain ⟨s, b, ev, hb, hev₀, hdiag, hsum, htr⟩ :=
    exists_hilbertBasis_eigenvectors_transceiverOp l d lam Z₀ P
  exact ⟨s, b, ev, hb, hev₀, hdiag, hsum, htr,
    continuousMutualInfo_eq_tsum_log_of_hilbertBasis hn₀ b hev₀ hdiag⟩

theorem one_le_re_fredholmDet_smul_transceiverOp {l d lam Z₀ P c : ℝ} (hc : 0 ≤ c) :
    1 ≤ (((c : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).re ∧
      (((c : ℂ) • transceiverOp l d lam Z₀ P).fredholmDet).im = 0 := by
  obtain ⟨s, b, ev, _, hev₀, hdiag, _, _⟩ :=
    exists_hilbertBasis_eigenvectors_transceiverOp l d lam Z₀ P
  have hre := (re_fredholmDet_smul_transceiverOp_eq_exp_tsum hc b hev₀ hdiag).2
  have hsum_nonneg : 0 ≤ ∑' x : s, Real.log (1 + c * ev x) :=
    tsum_nonneg fun x ↦ Real.log_nonneg (by linarith [mul_nonneg hc (hev₀ x)])
  have hsa : IsSelfAdjoint ((c : ℂ) • transceiverOp l d lam Z₀ P) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_smulₛₗ, starRingEnd_apply, star_def,
      Complex.conj_ofReal, (transceiverOp_isSelfAdjoint l d lam Z₀ P).adjoint_eq]
  exact ⟨hre ▸ Real.one_le_exp hsum_nonneg,
    ContinuousLinearMap.im_fredholmDet_of_isSelfAdjoint hsa⟩

theorem continuousMutualInfo_nonneg (l d lam Z₀ P : ℝ) {n₀ : ℝ} (hn₀ : 0 < n₀) :
    0 ≤ continuousMutualInfo l d lam Z₀ P n₀ := by
  rw [continuousMutualInfo_def]
  exact Real.log_nonneg (one_le_re_fredholmDet_smul_transceiverOp (by positivity : 0 ≤ 2 / n₀)).1

end ContinuousTransceiver

/-! ### 3. Discrete Receiver and Transceiver Models and Lemma 1 (eqs. (12)–(18)) -/

section DiscreteModels

/-- Equally spaced antenna coordinate $r_i = (i + \frac{1}{2}) \frac{l}{m}$ (`Fin m`, 0-indexed)
on $[0, l]$. -/
def antennaNode (l : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  ((i : ℝ) + 1 / 2) * (l / m)

theorem antennaNode_def (l : ℝ) (m : ℕ) (i : Fin m) :
    antennaNode l m i = ((i : ℝ) + 1 / 2) * (l / m) := by rw [antennaNode]

theorem antennaNode_mem_Icc {l : ℝ} (hl : 0 ≤ l) {m : ℕ} (i : Fin m) :
    antennaNode l m i ∈ Set.Icc 0 l := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have hi_le : (i : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  rw [antennaNode_def]
  refine ⟨by positivity, ?_⟩
  calc ((i : ℝ) + 1 / 2) * (l / m) ≤ (m : ℝ) * (l / m) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = l := mul_div_cancel₀ l hm.ne'

/-- Discrete receiver correlation matrix $(\mathbf{K}_E')_{i,j} = K_E(r_i, r_j)$. -/
def rxCorrelationMatrix (l d lam Z₀ P : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m j)

theorem rxCorrelationMatrix_def (l d lam Z₀ P : ℝ) (m : ℕ) :
    rxCorrelationMatrix l d lam Z₀ P m =
      Matrix.of fun i j ↦ kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m j) := by
  rw [rxCorrelationMatrix]

@[simp]
theorem rxCorrelationMatrix_apply (l d lam Z₀ P : ℝ) (m : ℕ) (i j : Fin m) :
    rxCorrelationMatrix l d lam Z₀ P m i j =
      kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m j) := by
  rw [rxCorrelationMatrix_def, Matrix.of_apply]

theorem rxCorrelationMatrix_posSemidef {l d lam Z₀ P : ℝ} (hl : 0 ≤ l) (hd : d ≠ 0)
    (hP : 0 ≤ P) (m : ℕ) : (rxCorrelationMatrix l d lam Z₀ P m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext i j; simp only [Matrix.conjTranspose_apply, rxCorrelationMatrix_apply]
    exact kernelE_conj_symm l d lam Z₀ P (antennaNode l m i) (antennaNode l m j)
  have hcont (i : Fin m) : Continuous (fun s : ℝ ↦ greenScalar d lam Z₀ (antennaNode l m i) s) :=
    continuous_greenScalar_comp hd continuous_const continuous_id
  have hint (i j : Fin m) : IntervalIntegrable
      (fun s ↦ (star (c i) * greenScalar d lam Z₀ (antennaNode l m i) s) *
        (c j * starRingEnd ℂ (greenScalar d lam Z₀ (antennaNode l m j) s))) volume 0 l :=
    ((continuous_const.mul (hcont i)).mul
      (continuous_const.mul (Complex.conjCLE.continuous.comp (hcont j)))).intervalIntegrable 0 l
  have hint_i (i : Fin m) : IntervalIntegrable
      (fun s ↦ ∑ j : Fin m, (star (c i) * greenScalar d lam Z₀ (antennaNode l m i) s) *
        (c j * starRingEnd ℂ (greenScalar d lam Z₀ (antennaNode l m j) s))) volume 0 l := by
    convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
    simp only [Finset.sum_apply]
  have hdot : star c ⬝ᵥ ((rxCorrelationMatrix l d lam Z₀ P m) *ᵥ c) =
      (P : ℂ) * ∫ s in (0 : ℝ)..l,
        ‖∑ i : Fin m, star (c i) * greenScalar d lam Z₀ (antennaNode l m i) s‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, rxCorrelationMatrix_apply, kernelE_def,
      Finset.mul_sum]
    calc ∑ i : Fin m, ∑ j : Fin m, star (c i) * (((P : ℂ) * ∫ s in (0 : ℝ)..l,
          greenScalar d lam Z₀ (antennaNode l m i) s *
            starRingEnd ℂ (greenScalar d lam Z₀ (antennaNode l m j) s)) * c j)
        = (P : ℂ) * ∑ i : Fin m, ∑ j : Fin m, ∫ s in (0 : ℝ)..l,
            (star (c i) * greenScalar d lam Z₀ (antennaNode l m i) s) *
              (c j * starRingEnd ℂ (greenScalar d lam Z₀ (antennaNode l m j) s)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ∀ a b d e : ℂ, a * ((b * d) * e) = b * ((e * a) * d) from
              fun _ _ _ _ ↦ by ring,
            ← intervalIntegral.integral_const_mul (c j * star (c i))]
          congr 2; funext s; ring
      _ = (P : ℂ) * ∫ s in (0 : ℝ)..l,
            (∑ i : Fin m, star (c i) * greenScalar d lam Z₀ (antennaNode l m i) s) *
              (∑ j : Fin m, c j *
                starRingEnd ℂ (greenScalar d lam Z₀ (antennaNode l m j) s)) := by
          congr 1
          have hinner (i : Fin m) :=
            (intervalIntegral.integral_finsetSum (s := Finset.univ) fun j _ ↦ hint i j).symm
          simp_rw [hinner,
            ← intervalIntegral.integral_finsetSum (s := Finset.univ) fun i _ ↦ hint_i i]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      _ = (P : ℂ) * ∫ s in (0 : ℝ)..l,
            ‖∑ i : Fin m, star (c i) * greenScalar d lam Z₀ (antennaNode l m i) s‖ ^ 2 := by
          rw [← intervalIntegral.integral_ofReal]; congr 1
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [← show starRingEnd ℂ
              (∑ i : Fin m, star (c i) * greenScalar d lam Z₀ (antennaNode l m i) s) =
              ∑ j : Fin m, c j * starRingEnd ℂ (greenScalar d lam Z₀ (antennaNode l m j) s) from
            by simp only [map_sum, map_mul, starRingEnd_apply, star_star],
            Complex.mul_conj', ← Complex.ofReal_pow]
  rw [hdot, ← Complex.ofReal_mul]
  exact Complex.zero_le_real.2
    (mul_nonneg hP (intervalIntegral.integral_nonneg hl fun _ _ ↦ sq_nonneg _))

/-- SNR-controlled discrete receiver noise power $n_1$ from eq. (12) (`equ:n1n0`). -/
def rxNoisePower (l d lam Z₀ P n₀ : ℝ) (m : ℕ) : ℝ :=
  n₀ * (∑ i : Fin m, (kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m i)).re) /
    ∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re

theorem rxNoisePower_def (l d lam Z₀ P n₀ : ℝ) (m : ℕ) :
    rxNoisePower l d lam Z₀ P n₀ m =
      n₀ * (∑ i : Fin m, (kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m i)).re) /
        ∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re := by rw [rxNoisePower]

theorem rxNoisePower_pos {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) {m : ℕ} (hm : 1 ≤ m) :
    0 < rxNoisePower l d lam Z₀ P n₀ m := by
  rw [rxNoisePower_def]
  exact div_pos (mul_pos hn₀ (Finset.sum_pos (fun i _ ↦ re_kernelE_diag_pos hl hd hlam hZ₀ hP _)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩)) (intervalIntegral_re_kernelE_diag_pos hl hd hlam hZ₀ hP)

/-- SNR conservation between discrete receiver and continuous model:
$\mathrm{tr}(\mathbf{K}_E') / (n_1 / 2) = \mathrm{tr}(T_E) / (n_0 / 2)$. -/
theorem rx_snr_conservation {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : n₀ ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (rxCorrelationMatrix l d lam Z₀ P m).trace / ((rxNoisePower l d lam Z₀ P n₀ m / 2 : ℝ) : ℂ) =
      (transceiverOp l d lam Z₀ P).operatorTrace / ((n₀ / 2 : ℝ) : ℂ) := by
  set S : ℝ := ∑ i : Fin m, (kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m i)).re
  set I : ℝ := ∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re
  have hsum_pos : 0 < S := Finset.sum_pos (fun i _ ↦ re_kernelE_diag_pos hl hd hlam hZ₀ hP _)
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hint_pos : 0 < I := intervalIntegral_re_kernelE_diag_pos hl hd hlam hZ₀ hP
  have hdiag (r : ℝ) : kernelE l d lam Z₀ P r r = ((kernelE l d lam Z₀ P r r).re : ℂ) := by
    rw [kernelE_diag_eq, Complex.ofReal_re]
  have htr_mat : (rxCorrelationMatrix l d lam Z₀ P m).trace = (S : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, rxCorrelationMatrix_apply, S, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hdiag _
  have htr_op : (transceiverOp l d lam Z₀ P).operatorTrace = (I : ℂ) := by
    dsimp only [I]
    rw [transceiverOp_operatorTrace_eq_integral_diag hl.le hd.ne' hP.le,
      ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun r _ ↦ hdiag r
  rw [htr_mat, htr_op, rxNoisePower_def]
  change (S : ℂ) / (((n₀ * S / I) / 2 : ℝ) : ℂ) = (I : ℂ) / ((n₀ / 2 : ℝ) : ℂ)
  push_cast; field_simp [hn₀, hsum_pos.ne', hint_pos.ne']

/-- Discrete receiver noise covariance matrix $\mathbf{K}_N' = \frac{n_1}{2}\mathbf{I}_m$. -/
def rxNoiseMatrix (n₁ : ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  ((n₁ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)

theorem rxNoiseMatrix_def (n₁ : ℝ) (m : ℕ) :
    rxNoiseMatrix n₁ m = ((n₁ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rw [rxNoiseMatrix]

/-- Mutual information $I_1 = \log(\det(\mathbf{K}_N' + \mathbf{K}_E') / \det(\mathbf{K}_N'))$
for continuous transmitter and discrete receiver from eq. (13). -/
def rxDiscreteMutualInfo (l d lam Z₀ P n₀ : ℝ) (m : ℕ) : ℝ :=
  let n₁ := rxNoisePower l d lam Z₀ P n₀ m
  Real.log (Complex.re
    ((rxNoiseMatrix n₁ m + rxCorrelationMatrix l d lam Z₀ P m).det / (rxNoiseMatrix n₁ m).det))

theorem rxDiscreteMutualInfo_def (l d lam Z₀ P n₀ : ℝ) (m : ℕ) :
    rxDiscreteMutualInfo l d lam Z₀ P n₀ m =
      let n₁ := rxNoisePower l d lam Z₀ P n₀ m
      Real.log (Complex.re
        ((rxNoiseMatrix n₁ m + rxCorrelationMatrix l d lam Z₀ P m).det /
          (rxNoiseMatrix n₁ m).det)) := by rw [rxDiscreteMutualInfo]

private lemma det_smul_add_div_det_smul_one {m : ℕ} {c : ℂ} (hc : c ≠ 0)
    (K : Matrix (Fin m) (Fin m) ℂ) :
    (c • (1 : Matrix (Fin m) (Fin m) ℂ) + K).det /
      (c • (1 : Matrix (Fin m) (Fin m) ℂ)).det = (1 + c⁻¹ • K).det := by
  have h1 : c • (1 : Matrix (Fin m) (Fin m) ℂ) + K = c • (1 + c⁻¹ • K) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [h1, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    mul_div_cancel_left₀ _ (pow_ne_zero m hc)]

/-- Second equality in eq. (13) (`ML_discrete_point_antenna`):
$I_1 = \log\det(\mathbf{I}_m + \frac{2}{n_1}\mathbf{K}_E')$. -/
theorem rxDiscreteMutualInfo_eq_mimoInstCapacityNats {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l)
    (hd : 0 < d) (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀)
    {m : ℕ} (hm : 1 ≤ m) :
    rxDiscreteMutualInfo l d lam Z₀ P n₀ m =
      InformationTheory.mimoInstCapacityNats
        ((2 / rxNoisePower l d lam Z₀ P n₀ m : ℝ) • rxCorrelationMatrix l d lam Z₀ P m) := by
  have hn₁ := rxNoisePower_pos hl hd hlam hZ₀ hP hn₀ hm
  have hc : ((rxNoisePower l d lam Z₀ P n₀ m / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (half_pos hn₁).ne'
  rw [rxDiscreteMutualInfo_def]; dsimp only; rw [rxNoiseMatrix_def]
  rw [det_smul_add_div_det_smul_one hc, InformationTheory.mimoInstCapacityNats_def]
  congr 3; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
    ← Complex.ofReal_inv, inv_div]

theorem rxDiscreteMutualInfo_nonneg {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ rxDiscreteMutualInfo l d lam Z₀ P n₀ m := by
  rw [rxDiscreteMutualInfo_eq_mimoInstCapacityNats hl hd hlam hZ₀ hP hn₀ hm]
  have hn₁ := rxNoisePower_pos hl hd hlam hZ₀ hP hn₀ hm
  exact InformationTheory.mimoInstCapacityNats_nonneg
    ((rxCorrelationMatrix_posSemidef hl.le hd.ne' hP.le m).smul (by positivity))

/-- Intermediate continuous-operator mutual information
$I_0' = \log\det(\mathbf{1} + \frac{2m}{l n_1} T_E)$. -/
def rxIntermediateMutualInfo (l d lam Z₀ P n₀ : ℝ) (m : ℕ) : ℝ :=
  Real.log (Complex.re (((2 * (m : ℝ) / (l * rxNoisePower l d lam Z₀ P n₀ m) : ℝ) : ℂ) •
    transceiverOp l d lam Z₀ P).fredholmDet)

theorem rxIntermediateMutualInfo_def (l d lam Z₀ P n₀ : ℝ) (m : ℕ) :
    rxIntermediateMutualInfo l d lam Z₀ P n₀ m = Real.log (Complex.re
      (((2 * (m : ℝ) / (l * rxNoisePower l d lam Z₀ P n₀ m) : ℝ) : ℂ) •
        transceiverOp l d lam Z₀ P).fredholmDet) := by rw [rxIntermediateMutualInfo]

theorem rxIntermediateMutualInfo_eq_continuousMutualInfo (l d lam Z₀ P n₀ : ℝ) (m : ℕ) :
    rxIntermediateMutualInfo l d lam Z₀ P n₀ m =
      continuousMutualInfo l d lam Z₀ P ((l / m) * rxNoisePower l d lam Z₀ P n₀ m) := by
  rw [rxIntermediateMutualInfo_def, continuousMutualInfo_def]
  congr 4; rw [div_mul_eq_mul_div, div_div_eq_mul_div]

theorem rxIntermediateMutualInfo_nonneg {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 < n₀) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ rxIntermediateMutualInfo l d lam Z₀ P n₀ m := by
  have hn₁ := rxNoisePower_pos hl hd hlam hZ₀ hP hn₀ hm
  rw [rxIntermediateMutualInfo_def]
  exact Real.log_nonneg (one_le_re_fredholmDet_smul_transceiverOp (by positivity)).1

private lemma compositeMidpointSum_kernelE_diag (l d lam Z₀ P : ℝ) (m : ℕ) :
    Quadrature.compositeMidpointSum (fun r ↦ (kernelE l d lam Z₀ P r r).re) 0 l m =
      (l / m) * ∑ i : Fin m,
        (kernelE l d lam Z₀ P (antennaNode l m i) (antennaNode l m i)).re := by
  rw [Quadrature.compositeMidpointSum_def, sub_zero]; simp_rw [zero_add, antennaNode_def]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    (kernelE l d lam Z₀ P (((j : ℝ) + 1 / 2) * (l / m))
      (((j : ℝ) + 1 / 2) * (l / m))).re) m).symm

/-- **Lemma 1** (quantitative $O(m^{-2})$ bound on $\frac{l}{m} n_1 - n_0$):
$|(l/m) n_1 - n_0| \le n_0 l^3 M_2 / (24 m^2 |\int_0^l K_E(r, r)\,\mathrm{d}r|)$. -/
theorem abs_div_rxNoisePower_sub_le {l d lam Z₀ P n₀ M₂ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 ≤ n₀) {m : ℕ} (hm : 1 ≤ m)
    (hM₂ : ∀ r ∈ Set.Ioo 0 l,
      |iteratedDeriv 2 (fun t ↦ (kernelE l d lam Z₀ P t t).re) r| ≤ M₂) :
    |(l / m) * rxNoisePower l d lam Z₀ P n₀ m - n₀| ≤
      n₀ * l ^ 3 * M₂ /
        (24 * (m : ℝ) ^ 2 * |∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re|) := by
  let f : ℝ → ℝ := fun r ↦ (kernelE l d lam Z₀ P r r).re
  let I : ℝ := ∫ r in (0 : ℝ)..l, f r
  let Q : ℝ := Quadrature.compositeMidpointSum f 0 l m
  have hI_pos : 0 < I := intervalIntegral_re_kernelE_diag_pos hl hd hlam hZ₀ hP
  have hdiff : (l / m) * rxNoisePower l d lam Z₀ P n₀ m - n₀ = n₀ * (Q - I) / I := by
    rw [rxNoisePower_def]
    change (l / m) * (n₀ * (∑ i : Fin m, f (antennaNode l m i)) / I) - n₀ = n₀ * (Q - I) / I
    rw [show (l / m) * (n₀ * (∑ i : Fin m, f (antennaNode l m i)) / I) = n₀ * Q / I by
      dsimp only [Q, f]; rw [compositeMidpointSum_kernelE_diag]; ring]
    field_simp [hI_pos.ne']
  have hquad : |I - Q| ≤ M₂ * (l - 0) ^ 3 / (24 * (m : ℝ) ^ 2) :=
    Quadrature.abs_integral_sub_compositeMidpointSum_le_of_contDiffOn_two hl.le hm
      ((contDiff_re_kernelE_diag hd.ne').of_le (by simp)).contDiffOn hM₂
  rw [hdiff, abs_div, abs_mul, abs_of_nonneg hn₀, abs_sub_comm]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by simpa only [sub_zero] using hquad) hn₀)
    (abs_nonneg _)).trans_eq (by ring)

/-- **Lemma 1** ($O(m^{-1})$ convergence rate of $n_1 / 2$ to $\frac{m n_0}{2 l}$). -/
theorem abs_half_rxNoisePower_sub_le {l d lam Z₀ P n₀ M₂ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 ≤ n₀) {m : ℕ} (hm : 1 ≤ m)
    (hM₂ : ∀ r ∈ Set.Ioo 0 l,
      |iteratedDeriv 2 (fun t ↦ (kernelE l d lam Z₀ P t t).re) r| ≤ M₂) :
    |rxNoisePower l d lam Z₀ P n₀ m / 2 - (m : ℝ) * n₀ / (2 * l)| ≤
      n₀ * l ^ 2 * M₂ /
        (48 * (m : ℝ) * |∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re|) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hscale : |rxNoisePower l d lam Z₀ P n₀ m / 2 - (m : ℝ) * n₀ / (2 * l)| =
      ((m : ℝ) / (2 * l)) * |(l / m) * rxNoisePower l d lam Z₀ P n₀ m - n₀| := by
    rw [← abs_of_pos (div_pos hm_pos (by positivity : 0 < 2 * l)), ← abs_mul]
    congr 1; field_simp [hl.ne', hm_pos.ne']
  have hI_pos := intervalIntegral_re_kernelE_diag_pos hl hd hlam hZ₀ hP
  rw [hscale]
  exact (mul_le_mul_of_nonneg_left (abs_div_rxNoisePower_sub_le hl hd hlam hZ₀ hP hn₀ hm hM₂)
    (by positivity)).trans_eq (by field_simp [hl.ne', hm_pos.ne', hI_pos.ne']; ring)

/-- **Lemma 1** (asymptotic form). -/
theorem exists_rxNoisePower_convergence {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 < P) (hn₀ : 0 ≤ n₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |(l / m) * rxNoisePower l d lam Z₀ P n₀ m - n₀| ≤ C / (m : ℝ) ^ 2 ∧
      |rxNoisePower l d lam Z₀ P n₀ m / 2 - (m : ℝ) * n₀ / (2 * l)| ≤ C / (2 * l * (m : ℝ)) := by
  obtain ⟨M₂, hM₂_nonneg, hM₂⟩ := exists_bound_iteratedDeriv_re_kernelE_diag hl.le hd.ne'
    (l := l) (lam := lam) (Z₀ := Z₀) (P := P) 2
  let C : ℝ := n₀ * l ^ 3 * M₂ / (24 * |∫ r in (0 : ℝ)..l, (kernelE l d lam Z₀ P r r).re|)
  refine ⟨C, by positivity, fun m hm ↦ ?_⟩
  have hM₂_oo : ∀ r ∈ Set.Ioo 0 l,
      |iteratedDeriv 2 (fun t ↦ (kernelE l d lam Z₀ P t t).re) r| ≤ M₂ :=
    fun r hr ↦ by simpa [Real.norm_eq_abs] using hM₂ r (Set.Ioo_subset_Icc_self hr)
  refine ⟨(abs_div_rxNoisePower_sub_le hl hd hlam hZ₀ hP hn₀ hm hM₂_oo).trans_eq
      (by dsimp only [C]; ring),
    (abs_half_rxNoisePower_sub_le hl hd hlam hZ₀ hP hn₀ hm hM₂_oo).trans_eq ?_⟩
  dsimp only [C]; field_simp [hl.ne']; ring

/-- Discrete MIMO channel matrix $\mathbf{H} \in \mathbb{C}^{m_2 \times m_1}$ with entries
$H_{i,j} = G(r_i, s_j)$. -/
def txRxChannelMatrix (l d lam Z₀ : ℝ) (m₂ m₁ : ℕ) : Matrix (Fin m₂) (Fin m₁) ℂ :=
  Matrix.of fun i j ↦ greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)

theorem txRxChannelMatrix_def (l d lam Z₀ : ℝ) (m₂ m₁ : ℕ) :
    txRxChannelMatrix l d lam Z₀ m₂ m₁ =
      Matrix.of fun i j ↦ greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j) := by
  rw [txRxChannelMatrix]

@[simp]
theorem txRxChannelMatrix_apply (l d lam Z₀ : ℝ) (m₂ m₁ : ℕ) (i : Fin m₂) (j : Fin m₁) :
    txRxChannelMatrix l d lam Z₀ m₂ m₁ i j =
      greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j) := by
  rw [txRxChannelMatrix_def, Matrix.of_apply]

/-- Discrete source correlation matrix $\mathbf{K}_J'' = P \mathbf{I}_{m_1}$. -/
def txRxSourceMatrix (P : ℝ) (m₁ : ℕ) : Matrix (Fin m₁) (Fin m₁) ℂ :=
  (P : ℂ) • (1 : Matrix (Fin m₁) (Fin m₁) ℂ)

theorem txRxSourceMatrix_def (P : ℝ) (m₁ : ℕ) :
    txRxSourceMatrix P m₁ = (P : ℂ) • (1 : Matrix (Fin m₁) (Fin m₁) ℂ) := by rw [txRxSourceMatrix]

/-- Discrete transceiver received signal correlation matrix
$\mathbf{K}_E'' = \mathbf{H} \mathbf{K}_J'' \mathbf{H}^{\mathrm{H}}$. -/
def txRxCorrelationMatrix (l d lam Z₀ P : ℝ) (m₂ m₁ : ℕ) : Matrix (Fin m₂) (Fin m₂) ℂ :=
  let H := txRxChannelMatrix l d lam Z₀ m₂ m₁; H * txRxSourceMatrix P m₁ * Hᴴ

theorem txRxCorrelationMatrix_def (l d lam Z₀ P : ℝ) (m₂ m₁ : ℕ) :
    txRxCorrelationMatrix l d lam Z₀ P m₂ m₁ =
      let H := txRxChannelMatrix l d lam Z₀ m₂ m₁; H * txRxSourceMatrix P m₁ * Hᴴ := by
  rw [txRxCorrelationMatrix]

theorem txRxCorrelationMatrix_eq_smul_mul_conjTranspose (l d lam Z₀ P : ℝ) (m₂ m₁ : ℕ) :
    txRxCorrelationMatrix l d lam Z₀ P m₂ m₁ =
      P • (txRxChannelMatrix l d lam Z₀ m₂ m₁ * (txRxChannelMatrix l d lam Z₀ m₂ m₁)ᴴ) := by
  rw [txRxCorrelationMatrix_def]; dsimp only
  rw [txRxSourceMatrix_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Complex.coe_smul]

theorem txRxCorrelationMatrix_apply (l d lam Z₀ P : ℝ) (m₂ m₁ : ℕ) (i j : Fin m₂) :
    txRxCorrelationMatrix l d lam Z₀ P m₂ m₁ i j =
      (P : ℂ) * ∑ k : Fin m₁,
        greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ k) *
          starRingEnd ℂ (greenScalar d lam Z₀ (antennaNode l m₂ j) (antennaNode l m₁ k)) := by
  rw [txRxCorrelationMatrix_eq_smul_mul_conjTranspose, Matrix.smul_apply, Complex.real_smul,
    Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, txRxChannelMatrix_apply, RCLike.star_def]

theorem txRxCorrelationMatrix_posSemidef (l d lam Z₀ : ℝ) {P : ℝ} (hP : 0 ≤ P) (m₂ m₁ : ℕ) :
    (txRxCorrelationMatrix l d lam Z₀ P m₂ m₁).PosSemidef := by
  rw [txRxCorrelationMatrix_eq_smul_mul_conjTranspose]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul hP

/-- SNR-controlled discrete transceiver noise power $n_2$ from eq. (17) (`equ:n2n0`). -/
def txRxNoisePower (l d lam Z₀ n₀ : ℝ) (m₁ m₂ : ℕ) : ℝ :=
  n₀ * (∑ i : Fin m₂, ∑ j : Fin m₁,
      ‖greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)‖ ^ 2) /
    ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2

theorem txRxNoisePower_def (l d lam Z₀ n₀ : ℝ) (m₁ m₂ : ℕ) :
    txRxNoisePower l d lam Z₀ n₀ m₁ m₂ =
      n₀ * (∑ i : Fin m₂, ∑ j : Fin m₁,
          ‖greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)‖ ^ 2) /
        ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2 := by
  rw [txRxNoisePower]

private lemma intervalIntegral_double_norm_sq_greenScalar_pos {l d lam Z₀ : ℝ} (hl : 0 < l)
    (hd : 0 < d) (hlam : 0 < lam) (hZ₀ : 0 < Z₀) :
    0 < ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2 := by
  simpa only [re_kernelE_diag_eq, one_mul] using
    intervalIntegral_re_kernelE_diag_pos hl hd hlam hZ₀ zero_lt_one (P := 1)

private lemma sum_double_norm_sq_greenScalar_pos {l d lam Z₀ : ℝ} (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    0 < ∑ i : Fin m₂, ∑ j : Fin m₁,
      ‖greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)‖ ^ 2 :=
  Finset.sum_pos (fun _ _ ↦ Finset.sum_pos
    (fun _ _ ↦ sq_pos_of_pos (norm_greenScalar_pos hd hlam hZ₀ _ _))
    ⟨⟨0, hm₁⟩, Finset.mem_univ _⟩) ⟨⟨0, hm₂⟩, Finset.mem_univ _⟩

theorem txRxNoisePower_pos {l d lam Z₀ n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    0 < txRxNoisePower l d lam Z₀ n₀ m₁ m₂ :=
  txRxNoisePower_def l d lam Z₀ n₀ m₁ m₂ ▸ div_pos
    (mul_pos hn₀ (sum_double_norm_sq_greenScalar_pos hd hlam hZ₀ hm₁ hm₂))
    (intervalIntegral_double_norm_sq_greenScalar_pos hl hd hlam hZ₀)

/-- SNR conservation between discrete transceiver model and continuous model:
$\mathrm{tr}(\mathbf{K}_E'') / (n_2 / 2) = \mathrm{tr}(T_E) / (n_0 / 2)$. -/
theorem txRx_snr_conservation {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d) (hlam : 0 < lam)
    (hZ₀ : 0 < Z₀) (hP : 0 ≤ P) (hn₀ : n₀ ≠ 0) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    (txRxCorrelationMatrix l d lam Z₀ P m₂ m₁).trace /
        ((txRxNoisePower l d lam Z₀ n₀ m₁ m₂ / 2 : ℝ) : ℂ) =
      (transceiverOp l d lam Z₀ P).operatorTrace / ((n₀ / 2 : ℝ) : ℂ) := by
  set S := ∑ i : Fin m₂, ∑ j : Fin m₁,
    ‖greenScalar d lam Z₀ (antennaNode l m₂ i) (antennaNode l m₁ j)‖ ^ 2
  set J := ∫ r in (0 : ℝ)..l, ∫ s in (0 : ℝ)..l, ‖greenScalar d lam Z₀ r s‖ ^ 2
  have hS_pos : 0 < S := sum_double_norm_sq_greenScalar_pos hd hlam hZ₀ hm₁ hm₂
  have hJ_pos : 0 < J := intervalIntegral_double_norm_sq_greenScalar_pos hl hd hlam hZ₀
  have htr_mat : (txRxCorrelationMatrix l d lam Z₀ P m₂ m₁).trace = ((P * S : ℝ) : ℂ) := by
    simp_rw [Matrix.trace, Matrix.diag_apply, txRxCorrelationMatrix_apply, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Finset.mul_sum, Complex.ofReal_mul]
    congr 1; simp only [S, Complex.ofReal_sum]
  have htr_op : (transceiverOp l d lam Z₀ P).operatorTrace = ((P * J : ℝ) : ℂ) := by
    rw [transceiverOp_operatorTrace_eq_double_integral hl.le hd.ne' hP]
    simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, intervalIntegral.integral_ofReal,
      ← Complex.ofReal_mul]; rfl
  rw [htr_mat, htr_op, txRxNoisePower_def]
  change ((P * S : ℝ) : ℂ) / (((n₀ * S / J) / 2 : ℝ) : ℂ) =
    ((P * J : ℝ) : ℂ) / ((n₀ / 2 : ℝ) : ℂ)
  push_cast; field_simp [hn₀, hS_pos.ne', hJ_pos.ne']

/-- Discrete transceiver noise covariance matrix $\mathbf{K}_N'' = \frac{n_2}{2}\mathbf{I}_{m_2}$.
-/
def txRxNoiseMatrix (n₂ : ℝ) (m₂ : ℕ) : Matrix (Fin m₂) (Fin m₂) ℂ :=
  ((n₂ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin m₂) (Fin m₂) ℂ)

theorem txRxNoiseMatrix_def (n₂ : ℝ) (m₂ : ℕ) :
    txRxNoiseMatrix n₂ m₂ = ((n₂ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin m₂) (Fin m₂) ℂ) := by
  rw [txRxNoiseMatrix]

/-- Mutual information $I_2 = \log(\det(\mathbf{K}_N'' + \mathbf{K}_E'') / \det(\mathbf{K}_N''))$
for discrete transceivers from eq. (18). -/
def txRxDiscreteMutualInfo (l d lam Z₀ P n₀ : ℝ) (m₁ m₂ : ℕ) : ℝ :=
  let n₂ := txRxNoisePower l d lam Z₀ n₀ m₁ m₂
  Real.log (Complex.re
    ((txRxNoiseMatrix n₂ m₂ + txRxCorrelationMatrix l d lam Z₀ P m₂ m₁).det /
      (txRxNoiseMatrix n₂ m₂).det))

theorem txRxDiscreteMutualInfo_def (l d lam Z₀ P n₀ : ℝ) (m₁ m₂ : ℕ) :
    txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ =
      let n₂ := txRxNoisePower l d lam Z₀ n₀ m₁ m₂
      Real.log (Complex.re
        ((txRxNoiseMatrix n₂ m₂ + txRxCorrelationMatrix l d lam Z₀ P m₂ m₁).det /
          (txRxNoiseMatrix n₂ m₂).det)) := by rw [txRxDiscreteMutualInfo]

/-- Eq. (18) (`ML_double_discrete_point_antenna`, including source power $P$):
$I_2 = \log\det(\mathbf{I}_{m_2} + \frac{2P}{n_2} \mathbf{H}\mathbf{H}^{\mathrm{H}})$. -/
theorem txRxDiscreteMutualInfo_eq_mimoInstCapacityNats {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l)
    (hd : 0 < d) (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ =
      InformationTheory.mimoInstCapacityNats
        ((2 * P / txRxNoisePower l d lam Z₀ n₀ m₁ m₂ : ℝ) •
          (txRxChannelMatrix l d lam Z₀ m₂ m₁ * (txRxChannelMatrix l d lam Z₀ m₂ m₁)ᴴ)) := by
  have hn₂ := txRxNoisePower_pos hl hd hlam hZ₀ hn₀ hm₁ hm₂
  have hc : ((txRxNoisePower l d lam Z₀ n₀ m₁ m₂ / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (half_pos hn₂).ne'
  rw [txRxDiscreteMutualInfo_def]; dsimp only; rw [txRxNoiseMatrix_def]
  rw [det_smul_add_div_det_smul_one hc, txRxCorrelationMatrix_eq_smul_mul_conjTranspose,
    InformationTheory.mimoInstCapacityNats_def]
  congr 3; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
    ← Complex.ofReal_inv, inv_div]
  push_cast; ring

theorem txRxDiscreteMutualInfo_nonneg {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hP : 0 ≤ P) (hn₀ : 0 < n₀) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    0 ≤ txRxDiscreteMutualInfo l d lam Z₀ P n₀ m₁ m₂ := by
  rw [txRxDiscreteMutualInfo_eq_mimoInstCapacityNats hl hd hlam hZ₀ hn₀ hm₁ hm₂]
  have hn₂ := txRxNoisePower_pos hl hd hlam hZ₀ hn₀ hm₁ hm₂
  exact InformationTheory.mimoInstCapacityNats_nonneg
    ((Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity))

/-- Intermediate continuous-operator mutual information
$I_0'' = \log\det(\mathbf{1} + \frac{2 m_1 m_2}{l^2 n_2} T_E)$. -/
def txRxIntermediateMutualInfo (l d lam Z₀ P n₀ : ℝ) (m₁ m₂ : ℕ) : ℝ :=
  Real.log (Complex.re (((2 * (m₁ : ℝ) * (m₂ : ℝ) /
    (l ^ 2 * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) : ℝ) : ℂ) •
      transceiverOp l d lam Z₀ P).fredholmDet)

theorem txRxIntermediateMutualInfo_def (l d lam Z₀ P n₀ : ℝ) (m₁ m₂ : ℕ) :
    txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂ = Real.log (Complex.re
      (((2 * (m₁ : ℝ) * (m₂ : ℝ) / (l ^ 2 * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) : ℝ) : ℂ) •
        transceiverOp l d lam Z₀ P).fredholmDet) := by rw [txRxIntermediateMutualInfo]

theorem txRxIntermediateMutualInfo_eq_continuousMutualInfo (l d lam Z₀ P n₀ : ℝ) (m₁ m₂ : ℕ) :
    txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂ =
      continuousMutualInfo l d lam Z₀ P
        ((l ^ 2 / ((m₁ : ℝ) * (m₂ : ℝ))) * txRxNoisePower l d lam Z₀ n₀ m₁ m₂) := by
  rw [txRxIntermediateMutualInfo_def, continuousMutualInfo_def]
  congr 4; rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_assoc]

theorem txRxIntermediateMutualInfo_nonneg {l d lam Z₀ P n₀ : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) (hn₀ : 0 < n₀) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    0 ≤ txRxIntermediateMutualInfo l d lam Z₀ P n₀ m₁ m₂ := by
  have hn₂ := txRxNoisePower_pos hl hd hlam hZ₀ hn₀ hm₁ hm₂
  rw [txRxIntermediateMutualInfo_def]
  exact Real.log_nonneg (one_le_re_fredholmDet_smul_transceiverOp (by positivity)).1

end DiscreteModels

end Papers.arxiv_2301_08411
