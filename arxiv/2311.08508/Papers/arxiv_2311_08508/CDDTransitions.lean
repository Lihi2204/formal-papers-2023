module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Gomez Llorente, I. Gomez-Ojeda, J.
   Plata, "Decoherence reduction via continuous dynamical decoupling: Analytical study of the
   role of the noise spectrum", arXiv:2311.08508, https://arxiv.org/abs/2311.08508, DOI:
   https://doi.org/10.1103/PhysRevA.108.052412. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_08508.OrnsteinUhlenbeck
public import Papers.arxiv_2311_08508.SpectralDephasing
public import Papers.arxiv_2311_08508.Spin1Algebra
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Dynamical Decoupling: Perturbative Scheme and Population Transfer

This module formalizes Section III of Gomez Llorente, Gomez-Ojeda, and Plata,
*Decoherence reduction via continuous dynamical decoupling: Analytical study of the role of the
noise spectrum* (`arXiv:2311.08508`).

## Main definitions

* `Papers.arxiv_2311_08508.interactionGenerator`: the interaction-picture operator
  $M(t) = -(i/\hbar) e^{i H_0 t / \hbar} W(t) e^{-i H_0 t / \hbar}$ acting on
  `EuclideanSpace ℂ Spin1State`.
* `Papers.arxiv_2311_08508.firstOrderAmplitude`, `firstOrderTransitionProb`: first-order
  time-dependent perturbation amplitude and probability (Eq. (28), `main.tex:599`).
* `Papers.arxiv_2311_08508.modulatedPhase`: the operative noise variable
  $\chi(t) = \int_0^t \delta\omega_0(t') e^{i\Omega_e t'}\,dt'$ (Eq. (30), `main.tex:627`).
* `Papers.arxiv_2311_08508.ouTransferKernel`, `ouModulatedVariance`, `ouPopulationTransfer`:
  the exact closed-form Ornstein–Uhlenbeck population transfer kernel and noise-averaged
  transition probability (Eq. (31) / `eq:FinalPopulTransfer` and Eq. (34) /
  `eq:FinalPopulSpectrum`).

## Main results

* Rigorous Dyson-series derivation of first-order time-dependent perturbation theory (reusing
  `TauCeti.dysonSeriesLeft` and `TauCeti.norm_dysonTerm_le`) with an explicit second-order
  remainder bound $e^{C |t|} - 1 - C |t|$.
* Specialization to $H_0 = \Omega_d F_z$, $W(t) = \pm \delta\omega_0(t) F_x$ yielding Eqs. (28)
  and (29) (`eq:PopulationTransferNoisy`) independently of the perturbation sign.
* General spectral-density identity
  $\mathbb{E}[\|\chi(t)\|^2] =
  \int_{-\infty}^{\infty}
  [\sin((\omega - \Omega_e)t/2)/((\omega - \Omega_e)/2)]^2 S(\omega)\,d\omega$
  and long-time Fermi Golden Rule limit $\lim_{t\to\infty} \mathbb{E}[\|\chi(t)\|^2]/t =
  2\pi S(\Omega_e)$.
* Exact closed-form evaluation of the Ornstein–Uhlenbeck double integral (Eq. (31)) and its
  spectral-density form (Eq. (34)).
* Complete proofs of all four Section III.B conclusions: (i) fast-noise / wide-spectrum breakdown
  ($\lim_{\alpha\to\infty} I(\alpha, \Omega_e, t) / I(\alpha, 0, t) = 1$), (ii)–(iii) variance
  reduction $\mathbb{E}[\|\chi(t)\|^2] \le \mathbb{E}[\zeta(t)^2]$ and strong-driving suppression
  ($\lim_{|\Omega_e|\to\infty} \mathbb{E}[\|\chi(t)\|^2] = 0$), (iv) static-noise limit
  $\alpha \to 0^+$ (Eq. (35)) matching exact static-perturbation transition probabilities, and
  the quantitative Figs. 1–2 spectral suppression comparison ($\alpha = 0.1$ vs $\alpha = 10$).
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory Real Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2311_08508

/-! ### Section III.A: Dyson series and first-order time-dependent perturbation theory -/

/-- The matrix exponential $e^{i H_0 t / \hbar}$ for a Hermitian zero-order Hamiltonian $H_0$. -/
def freePropagatorAdj (ℏ : ℝ) (H₀ : Matrix Spin1State Spin1State ℂ) (t : ℝ) :
    Matrix Spin1State Spin1State ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ) / (ℏ : ℂ)) • H₀)

/-- The free propagator $e^{-i H_0 t / \hbar}$. -/
def freePropagator (ℏ : ℝ) (H₀ : Matrix Spin1State Spin1State ℂ) (t : ℝ) :
    Matrix Spin1State Spin1State ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ) / (ℏ : ℂ)) • H₀)

/-- The interaction-picture Schrödinger generator
$M(t) = -(i/\hbar) e^{i H_0 t/\hbar} W(t) e^{-i H_0 t/\hbar}$ as a real-linear continuous
operator on `EuclideanSpace ℂ Spin1State`. -/
def interactionGenerator (ℏ : ℝ) (H₀ : Matrix Spin1State Spin1State ℂ)
    (W : ℝ → Matrix Spin1State Spin1State ℂ) (t : ℝ) :
    EuclideanSpace ℂ Spin1State →L[ℝ] EuclideanSpace ℂ Spin1State :=
  ((-(Complex.I / (ℏ : ℂ))) •
    Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
      (freePropagatorAdj ℏ H₀ t * W t * freePropagator ℏ H₀ t)).restrictScalars ℝ

/-- First-order time-dependent perturbation amplitude between eigenstates $|\phi_a\rangle$
(energy $E_a$) and $|\phi_b\rangle$ (energy $E_b$):
$c^{(1)}_{a, b}(t) = \frac{1}{i\hbar} \int_0^t \langle \phi_b, W(s) \phi_a \rangle
e^{i(E_b - E_a)s/\hbar}\,ds$. -/
def firstOrderAmplitude (ℏ Ea Eb : ℝ) (φa φb : EuclideanSpace ℂ Spin1State)
    (W : ℝ → Matrix Spin1State Spin1State ℂ) (t : ℝ) : ℂ :=
  (-(Complex.I / (ℏ : ℂ))) *
    ∫ s in (0 : ℝ)..t,
      ⟪φb, Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (W s) φa⟫_ℂ *
        Complex.exp (Complex.I * ((Eb - Ea : ℝ) : ℂ) * (s : ℂ) / (ℏ : ℂ))

/-- First-order time-dependent perturbation transition probability
$P^{(1)}_{a, b}(t) = |c^{(1)}_{a, b}(t)|^2 =
\frac{1}{\hbar^2} \left|\int_0^t \langle \phi_b, W(s)\phi_a \rangle
e^{i(E_b - E_a)s/\hbar}\,ds\right|^2$ (Eq. (28), `main.tex:599`). -/
def firstOrderTransitionProb (ℏ Ea Eb : ℝ) (φa φb : EuclideanSpace ℂ Spin1State)
    (W : ℝ → Matrix Spin1State Spin1State ℂ) (t : ℝ) : ℝ :=
  ‖firstOrderAmplitude ℏ Ea Eb φa φb W t‖ ^ 2

/-- Closed form for `firstOrderTransitionProb` matching Eq. (28) (`main.tex:599`). -/
theorem firstOrderTransitionProb_eq (ℏ Ea Eb : ℝ) (φa φb : EuclideanSpace ℂ Spin1State)
    (W : ℝ → Matrix Spin1State Spin1State ℂ) (t : ℝ) :
    firstOrderTransitionProb ℏ Ea Eb φa φb W t =
      (1 / ℏ ^ 2) *
        ‖∫ s in (0 : ℝ)..t,
          ⟪φb, Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (W s) φa⟫_ℂ *
            Complex.exp (Complex.I * ((Eb - Ea : ℝ) : ℂ) * (s : ℂ) / (ℏ : ℂ))‖ ^ 2 := by
  unfold firstOrderTransitionProb firstOrderAmplitude
  rw [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, div_pow, one_pow, sq_abs]

/-- Action of $\exp(c H_0)$ on an eigenvector of $H_0$: if $H_0 v = \lambda v$, then
$\exp(c H_0) v = e^{c \lambda} v$. -/
theorem exp_smul_mulVec_of_eigenvector {H₀ : Matrix Spin1State Spin1State ℂ}
    {v : EuclideanSpace ℂ Spin1State} {lam : ℂ}
    (hv : Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) H₀ v = lam • v) (c : ℂ) :
    Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (NormedSpace.exp (c • H₀)) v =
      Complex.exp (c * lam) • v := by
  have hpow : ∀ n : ℕ,
      Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) ((c • H₀) ^ n) v =
        (c * lam) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul]
      change Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (c • H₀)
        (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) ((c • H₀) ^ n) v) = _
      rw [ih, map_smul, map_smul, smul_apply, hv, smul_smul, smul_smul, pow_succ']
      congr 1; ring
  have hterm : ∀ n : ℕ,
      Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (((n.factorial : ℂ)⁻¹) • (c • H₀) ^ n) v =
        ((c * lam) ^ n / (n.factorial : ℂ)) • v := by
    intro n
    rw [map_smul, smul_apply, hpow n, smul_smul]
    congr 1
    simp [div_eq_inv_mul]
  have hsum_mat : HasSum
      (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (c • H₀) ^ n)
      (NormedSpace.exp (c • H₀)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • H₀)
  have hcont_eval : Continuous
      (fun A : Matrix Spin1State Spin1State ℂ =>
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) A v) :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ Spin1State) v).continuous.comp
      Matrix.continuous_toEuclideanCLM
  have hsum_lhs : HasSum
      (fun n : ℕ => ((c * lam) ^ n / (n.factorial : ℂ)) • v)
      (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (NormedSpace.exp (c • H₀)) v) := by
    have hmap := hsum_mat.map
      (AddMonoidHom.mk' (fun A => Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) A v)
        (fun A B => by rw [map_add, add_apply]))
      hcont_eval
    exact hmap.congr_fun fun n => (hterm n).symm
  have hsum_rhs : HasSum
      (fun n : ℕ => ((c * lam) ^ n / (n.factorial : ℂ)) • v)
      (Complex.exp (c * lam) • v) := by
    have hscalar : HasSum (fun n : ℕ => (c * lam) ^ n / (n.factorial : ℂ))
        (Complex.exp (c * lam)) := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (c * lam)
    exact hscalar.smul_const v
  exact hsum_lhs.unique hsum_rhs

/-- **Exact Dyson-series first-order perturbation theorem**: if $H_0$ is Hermitian with
eigenstates $H_0 \phi_a = E_a \phi_a$ and $H_0 \phi_b = E_b \phi_b$ satisfying
$\langle \phi_b, \phi_a \rangle = 0$ and $\|\phi_a\| = \|\phi_b\| = 1$, and $M(t)$ is the
continuous interaction-picture generator `interactionGenerator ℏ H₀ W`, then:
1. The first-order Dyson term projected onto $|\phi_b\rangle$ equals `firstOrderAmplitude`;
2. If $\|M(s)\| \le C$ on $[-|t|, |t|]$, the exact Dyson propagator `TauCeti.dysonSeriesLeft M t`
   satisfies the second-order error bound
   $\|\langle \phi_b, \psi_I(t) \rangle - c^{(1)}_{a, b}(t)\| \le e^{C |t|} - 1 - C |t|$. -/
theorem dyson_firstOrder_perturbation {ℏ Ea Eb C t : ℝ} (hℏ : ℏ ≠ 0)
    {H₀ : Matrix Spin1State Spin1State ℂ} (hH₀ : H₀.IsHermitian)
    {W : ℝ → Matrix Spin1State Spin1State ℂ}
    {φa φb : EuclideanSpace ℂ Spin1State}
    (ha : Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) H₀ φa = (Ea : ℂ) • φa)
    (hb : Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) H₀ φb = (Eb : ℂ) • φb)
    (hnorm_a : ‖φa‖ = 1) (hnorm_b : ‖φb‖ = 1) (horth : ⟪φb, φa⟫_ℂ = 0)
    (hM_cont : Continuous (interactionGenerator ℏ H₀ W))
    (hM_bound : ∀ s, |s| ≤ |t| → ‖interactionGenerator ℏ H₀ W s‖ ≤ C) :
    ⟪φb, (∫ s in (0 : ℝ)..t, interactionGenerator ℏ H₀ W s) φa⟫_ℂ =
      firstOrderAmplitude ℏ Ea Eb φa φb W t ∧
    ‖⟪φb, TauCeti.dysonSeriesLeft (interactionGenerator ℏ H₀ W) t φa⟫_ℂ -
        firstOrderAmplitude ℏ Ea Eb φa φb W t‖ ≤
      Real.exp (C * |t|) - 1 - C * |t| := by
  let M := interactionGenerator ℏ H₀ W
  have h1st : ⟪φb, (∫ s in (0 : ℝ)..t, M s) φa⟫_ℂ = firstOrderAmplitude ℏ Ea Eb φa φb W t := by
    have heval : (∫ s in (0 : ℝ)..t, M s) φa = ∫ s in (0 : ℝ)..t, M s φa := by
      let ev : (EuclideanSpace ℂ Spin1State →L[ℝ] EuclideanSpace ℂ Spin1State) →L[ℝ]
          EuclideanSpace ℂ Spin1State := ContinuousLinearMap.apply ℝ _ φa
      exact (ev.intervalIntegral_comp_comm (hM_cont.intervalIntegrable 0 t)).symm
    rw [heval]
    have hinner_int :
        ⟪φb, ∫ s in (0 : ℝ)..t, M s φa⟫_ℂ = ∫ s in (0 : ℝ)..t, ⟪φb, M s φa⟫_ℂ := by
      let lin : EuclideanSpace ℂ Spin1State →L[ℝ] ℂ :=
        (innerSL ℂ φb).restrictScalars ℝ
      exact (lin.intervalIntegral_comp_comm
        ((hM_cont.clm_apply continuous_const).intervalIntegrable 0 t)).symm
    rw [hinner_int, firstOrderAmplitude, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hMs : M s φa = (-(Complex.I / (ℏ : ℂ))) •
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
          (freePropagatorAdj ℏ H₀ s * W s * freePropagator ℏ H₀ s) φa := rfl
    rw [hMs, inner_smul_right]
    congr 1
    have hmul :
        Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
            (freePropagatorAdj ℏ H₀ s * W s * freePropagator ℏ H₀ s) φa =
          Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (freePropagatorAdj ℏ H₀ s)
            (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (W s)
              (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (freePropagator ℏ H₀ s) φa)) := by
      rw [map_mul, map_mul]; rfl
    rw [hmul, freePropagator, exp_smul_mulVec_of_eigenvector ha]
    have hadj : (freePropagatorAdj ℏ H₀ s)ᴴ = freePropagator ℏ H₀ s := by
      rw [freePropagatorAdj, freePropagator, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
        hH₀.eq]
      congr 2
      simp only [Complex.star_def, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hinner_adj :
        ⟪φb, Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (freePropagatorAdj ℏ H₀ s)
            (Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (W s)
              (Complex.exp (-(Complex.I * (s : ℂ) / (ℏ : ℂ)) * (Ea : ℂ)) • φa))⟫_ℂ =
          ⟪Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (freePropagator ℏ H₀ s) φb,
            Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) (W s)
              (Complex.exp (-(Complex.I * (s : ℂ) / (ℏ : ℂ)) * (Ea : ℂ)) • φa)⟫_ℂ := by
      rw [← hadj, ← Matrix.adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left]
    rw [hinner_adj, freePropagator, exp_smul_mulVec_of_eigenvector hb, map_smul,
      inner_smul_left, inner_smul_right]
    simp only [← Complex.exp_conj, map_neg, map_mul, map_div₀, Complex.conj_I,
      Complex.conj_ofReal]
    rw [← mul_assoc, ← Complex.exp_add, mul_comm]
    congr 2
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    push_cast
    field_simp [hℏC]
    ring
  refine ⟨h1st, ?_⟩
  let p : ℝ → (EuclideanSpace ℂ Spin1State →L[ℝ] EuclideanSpace ℂ Spin1State)ᵐᵒᵖ :=
    fun s => MulOpposite.op (M s)
  have hp_cont : Continuous p := MulOpposite.continuous_op.comp hM_cont
  have hsum := TauCeti.hasSum_dysonSeries hp_cont t
  have h0 : TauCeti.dysonTerm p 0 t = 1 := TauCeti.dysonTerm_zero p t
  have h1 : TauCeti.dysonTerm p 1 t = MulOpposite.op (∫ s in (0 : ℝ)..t, M s) := by
    rw [TauCeti.dysonTerm_succ p 0 t]
    simp only [TauCeti.dysonTerm_zero, one_mul, p]
    let opCLM := (MulOpposite.opContinuousLinearEquiv ℝ (M :=
      EuclideanSpace ℂ Spin1State →L[ℝ] EuclideanSpace ℂ Spin1State)).toContinuousLinearMap
    exact opCLM.intervalIntegral_comp_comm (hM_cont.intervalIntegrable 0 t)
  have htail_sum : HasSum (fun k : ℕ => TauCeti.dysonTerm p (k + 2) t)
      (TauCeti.dysonSeries p t - (TauCeti.dysonTerm p 0 t + TauCeti.dysonTerm p 1 t)) := by
    have h2 := (hasSum_nat_add_iff' 2).mpr hsum
    simpa [Finset.sum_range_succ, add_assoc] using h2
  have hdiff_op :
      MulOpposite.op (TauCeti.dysonSeriesLeft M t - (1 + ∫ s in (0 : ℝ)..t, M s)) =
        TauCeti.dysonSeries p t - (TauCeti.dysonTerm p 0 t + TauCeti.dysonTerm p 1 t) := by
    rw [MulOpposite.op_sub, MulOpposite.op_add, MulOpposite.op_one,
      TauCeti.op_dysonSeriesLeft, h0, h1]
  have hnorm_one :
      ‖(1 : (EuclideanSpace ℂ Spin1State →L[ℝ] EuclideanSpace ℂ Spin1State)ᵐᵒᵖ)‖ = 1 := by
    rw [← MulOpposite.op_one, MulOpposite.norm_op]
    have : Nontrivial (EuclideanSpace ℂ Spin1State) :=
      ⟨⟨WithLp.toLp 2 (fun _ => 1), 0, fun h => by
        have := congr_fun (congrArg WithLp.ofLp h) .plus
        simp at this⟩⟩
    exact ContinuousLinearMap.norm_id
  have hterm_le : ∀ k : ℕ, ‖TauCeti.dysonTerm p (k + 2) t‖ ≤
      (C * |t|) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    intro k
    have hle := TauCeti.norm_dysonTerm_le (p := p) (R := |t|) (C := C)
      (fun s hs => by simpa [p, MulOpposite.norm_op] using hM_bound s hs) (k + 2) le_rfl
    simpa [hnorm_one, one_mul] using hle
  have hexp_tail : HasSum (fun k : ℕ => (C * |t|) ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp (C * |t|) - 1 - C * |t|) := by
    have hexp_all : HasSum (fun n : ℕ => (C * |t|) ^ n / (n.factorial : ℝ))
        (Real.exp (C * |t|)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (C * |t|)
    have h2 := (hasSum_nat_add_iff' 2).mpr hexp_all
    convert h2 using 1
    simp [Finset.sum_range_succ]
    ring
  have hrem_norm : ‖TauCeti.dysonSeriesLeft M t - (1 + ∫ s in (0 : ℝ)..t, M s)‖ ≤
      Real.exp (C * |t|) - 1 - C * |t| := by
    have h1_le : ‖MulOpposite.op (TauCeti.dysonSeriesLeft M t - (1 + ∫ s in (0 : ℝ)..t, M s))‖ ≤
        ∑' k : ℕ, (C * |t|) ^ (k + 2) / ((k + 2).factorial : ℝ) := by
      rw [hdiff_op]
      have hnsum : Summable (fun k : ℕ => ‖TauCeti.dysonTerm p (k + 2) t‖) :=
        hexp_tail.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      calc
        ‖TauCeti.dysonSeries p t - (TauCeti.dysonTerm p 0 t + TauCeti.dysonTerm p 1 t)‖
            = ‖∑' k : ℕ, TauCeti.dysonTerm p (k + 2) t‖ := by rw [htail_sum.tsum_eq]
        _ ≤ ∑' k : ℕ, ‖TauCeti.dysonTerm p (k + 2) t‖ := norm_tsum_le_tsum_norm hnsum
        _ ≤ ∑' k : ℕ, (C * |t|) ^ (k + 2) / ((k + 2).factorial : ℝ) :=
            hnsum.tsum_le_tsum hterm_le hexp_tail.summable
    rw [MulOpposite.norm_op, hexp_tail.tsum_eq] at h1_le
    exact h1_le
  have hinner_diff :
      ⟪φb, TauCeti.dysonSeriesLeft M t φa⟫_ℂ - firstOrderAmplitude ℏ Ea Eb φa φb W t =
        ⟪φb, (TauCeti.dysonSeriesLeft M t - (1 + ∫ s in (0 : ℝ)..t, M s)) φa⟫_ℂ := by
    rw [← h1st]
    simp only [sub_apply, add_apply, one_apply_eq_self, inner_sub_right, inner_add_right,
      horth, zero_add]
  rw [hinner_diff]
  calc
    ‖⟪φb, (TauCeti.dysonSeriesLeft M t - (1 + ∫ s in (0 : ℝ)..t, M s)) φa⟫_ℂ‖
        ≤ ‖φb‖ * ‖(TauCeti.dysonSeriesLeft M t - (1 + ∫ s in (0 : ℝ)..t, M s)) φa‖ :=
          norm_inner_le_norm _ _
    _ ≤ ‖φb‖ * (‖TauCeti.dysonSeriesLeft M t - (1 + ∫ s in (0 : ℝ)..t, M s)‖ * ‖φa‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖TauCeti.dysonSeriesLeft M t - (1 + ∫ s in (0 : ℝ)..t, M s)‖ := by
          rw [hnorm_a, hnorm_b, mul_one, one_mul]
    _ ≤ Real.exp (C * |t|) - 1 - C * |t| := hrem_norm

/-- The operative frequency-modulated noise variable
$\chi(t) = \int_0^t \delta\omega_0(t') e^{i \Omega_e t'}\,dt'$
(Eq. (30), `main.tex:627`). -/
def modulatedPhase (δω : ℝ → ℝ) (Ωe t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..t, (δω s : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (s : ℂ))

/-- Integral formula for `modulatedPhase`. -/
theorem modulatedPhase_eq_integral (δω : ℝ → ℝ) (Ωe t : ℝ) :
    modulatedPhase δω Ωe t =
      ∫ s in (0 : ℝ)..t, (δω s : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (s : ℂ)) := by
  unfold modulatedPhase; rfl

/-- Standard Zeeman basis vector $|1, m_F\rangle$ in `EuclideanSpace ℂ Spin1State`. -/
def zeemanKet (s : Spin1State) : EuclideanSpace ℂ Spin1State :=
  EuclideanSpace.single s (1 : ℂ)

/-- `zeemanKet s` has unit norm. -/
theorem norm_zeemanKet (s : Spin1State) : ‖zeemanKet s‖ = 1 := by
  simp [zeemanKet]

/-- Diagonal pure-state entry of `zeemanKet s` equals $1$. -/
theorem pureState_zeemanKet_self (s : Spin1State) :
    Cslib.Quantum.pureState (zeemanKet s) s s = 1 := by
  simp [Cslib.Quantum.pureState_apply, zeemanKet]

/-- `zeemanKet s` is an eigenvector of $H_0 = \Omega_d F_z$ with eigenvalue
$E(s) = m_F(s)\Omega_d\hbar$. -/
theorem zeemanKet_eigenvector (ℏ Ωd : ℝ) (s : Spin1State) :
    Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ) ((Ωd : ℂ) • spinFz ℏ) (zeemanKet s) =
      ((s.mF * Ωd * ℏ : ℝ) : ℂ) • zeemanKet s := by
  ext i
  rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [zeemanKet, EuclideanSpace.single, PiLp.single_apply, Matrix.smul_apply, spinFz_apply,
    spinJz_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul]
  by_cases his : i = s
  · subst his; simp; ring
  · simp [his]

/-- Specialization of Eq. (28) (`main.tex:600`) to $H_0 = \Omega_d F_z$ and
$W(t) = \sigma \delta\omega_0(t) F_x$ with $\sigma \in \{+1, -1\}$:
$P^{(1)}_{\tilde m_F, \tilde m_F'}(t) =
\frac{|(F_x)_{\tilde m_F', \tilde m_F}|^2}{\hbar^2} |\chi(t)|^2$,
showing exact invariance under the $\pm$ sign of $W(t)$ from `frameRotY`. -/
theorem cdd_linear_firstOrderTransitionProb {ℏ Ωd σ : ℝ} (hℏ : ℏ ≠ 0) (hσ : |σ| = 1)
    (δω : ℝ → ℝ) (i j : Spin1State) (t : ℝ) :
    firstOrderTransitionProb ℏ (i.mF * Ωd * ℏ) (j.mF * Ωd * ℏ)
      (zeemanKet i) (zeemanKet j) (fun s => ((σ * δω s : ℝ) : ℂ) • spinFx ℏ) t =
      (‖spinFx ℏ j i‖ ^ 2 / ℏ ^ 2) * ‖modulatedPhase δω ((j.mF - i.mF) * Ωd) t‖ ^ 2 := by
  rw [firstOrderTransitionProb_eq]
  have hinner : ∀ s : ℝ,
      ⟪zeemanKet j,
          Matrix.toEuclideanCLM (n := Spin1State) (𝕜 := ℂ)
            (((σ * δω s : ℝ) : ℂ) • spinFx ℏ) (zeemanKet i)⟫_ℂ =
        (σ : ℂ) * spinFx ℏ j i * (δω s : ℂ) := by
    intro s
    rw [zeemanKet, EuclideanSpace.inner_single_left, Matrix.toEuclideanCLM_apply_apply]
    simp only [zeemanKet, EuclideanSpace.single, PiLp.single_apply, Matrix.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_one,
      one_mul]
    push_cast; ring
  have hexp : ∀ s : ℝ,
      Complex.I * (((j.mF * Ωd * ℏ - i.mF * Ωd * ℏ : ℝ) : ℂ)) * (s : ℂ) / (ℏ : ℂ) =
        Complex.I * (((j.mF - i.mF) * Ωd : ℝ) : ℂ) * (s : ℂ) := by
    intro s
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    push_cast; field_simp [hℏC]
  simp_rw [hinner, hexp]
  have hpull :
      (∫ s in (0 : ℝ)..t, (σ : ℂ) * spinFx ℏ j i * (δω s : ℂ) *
          Complex.exp (Complex.I * (((j.mF - i.mF) * Ωd : ℝ) : ℂ) * (s : ℂ))) =
        ((σ : ℂ) * spinFx ℏ j i) * modulatedPhase δω ((j.mF - i.mF) * Ωd) t := by
    rw [modulatedPhase, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => by ring
  rw [hpull, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ, one_mul, mul_pow]
  ring

/-! ### Section III.B: Spectral representation and exact Ornstein–Uhlenbeck population transfer -/

/-- Exact stochastic second moment of the modulated noise variable $\chi(t)$ in terms of the
stationary autocorrelation $G(s - s') = \langle \delta\omega_0(s) \delta\omega_0(s') \rangle$
(Eq. (31) intermediate step, `main.tex:647–648`):
$\mathbb{E}[\|\chi(t)\|^2] = \int_{-t}^t (t - |\tau|) G(\tau) e^{i\Omega_e \tau}\,d\tau$. -/
theorem integral_normSq_modulatedPhase_eq_triangle {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] {δω : Ω → ℝ → ℝ} {G : ℝ → ℝ} (hG : Continuous G) (Ωe : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hint : Integrable
      (Function.uncurry fun (p : ℝ × ℝ) (ω : Ω) =>
        ((δω ω p.1 * δω ω p.2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Ωe : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)))
      (((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))).prod P))
    (hcorr : ∀ s s', ∫ ω, δω ω s * δω ω s' ∂P = G (s - s')) :
    ((∫ ω, ‖modulatedPhase (δω ω) Ωe t‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * (G τ : ℂ) *
        Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) := by
  have hnormSq : ∀ ω, ((‖modulatedPhase (δω ω) Ωe t‖ ^ 2 : ℝ) : ℂ) =
      ∫ p : ℝ × ℝ,
        ((δω ω p.1 * δω ω p.2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Ωe : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))
        ∂((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))) := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : (starRingEnd ℂ) (modulatedPhase (δω ω) Ωe t) =
        ∫ s' in (0 : ℝ)..t, (δω ω s' : ℂ) * Complex.exp (-(Complex.I * (Ωe : ℂ) * (s' : ℂ))) := by
      unfold modulatedPhase
      rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun s' => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2; ring
    rw [hconj, modulatedPhase, intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le ht, ← MeasureTheory.integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have hexp : Complex.exp (Complex.I * (Ωe : ℂ) * (p.1 : ℂ)) *
        Complex.exp (-(Complex.I * (Ωe : ℂ) * (p.2 : ℂ))) =
        Complex.exp (Complex.I * (Ωe : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      (δω ω p.1 : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (p.1 : ℂ)) *
          ((δω ω p.2 : ℂ) * Complex.exp (-(Complex.I * (Ωe : ℂ) * (p.2 : ℂ))))
          = ((δω ω p.1 * δω ω p.2 : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (Ωe : ℂ) * (p.1 : ℂ)) *
                Complex.exp (-(Complex.I * (Ωe : ℂ) * (p.2 : ℂ)))) := by push_cast; ring
      _ = _ := by rw [hexp]
  have hof0 : ((∫ ω, ‖modulatedPhase (δω ω) Ωe t‖ ^ 2 ∂P : ℝ) : ℂ) =
      ∫ ω, ((‖modulatedPhase (δω ω) Ωe t‖ ^ 2 : ℝ) : ℂ) ∂P := (integral_ofReal).symm
  rw [hof0]
  simp_rw [hnormSq]
  rw [← MeasureTheory.integral_integral_swap hint]
  have hinner : ∀ p : ℝ × ℝ,
      (∫ ω, ((δω ω p.1 * δω ω p.2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Ωe : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) ∂P) =
        (G (p.1 - p.2) : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)) := by
    intro p
    have hofp : (∫ ω, ((δω ω p.1 * δω ω p.2 : ℝ) : ℂ) ∂P) =
        ((∫ ω, δω ω p.1 * δω ω p.2 ∂P : ℝ) : ℂ) := integral_ofReal
    rw [integral_mul_const, hofp, hcorr]
  simp_rw [hinner]
  rw [MeasureTheory.integral_prod]
  · simp only [← intervalIntegral.integral_of_le ht]
    have htri := triangle_kernel_integral_complex
      (f := fun τ : ℝ => (G τ : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)))
      (by fun_prop) ht
    simpa only [mul_assoc] using htri
  · have hcont : Continuous (fun p : ℝ × ℝ =>
        (G (p.1 - p.2) : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * ((p.1 - p.2 : ℝ) : ℂ))) := by
      fun_prop
    have hintIcc : IntegrableOn (fun p : ℝ × ℝ =>
        (G (p.1 - p.2) : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * ((p.1 - p.2 : ℝ) : ℂ)))
        ((Set.Icc 0 t) ×ˢ (Set.Icc 0 t)) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.prod_restrict]
    exact hintIcc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

/-- Real cosine form of the modulated triangle integral for an even autocorrelation $G$:
$\int_{-t}^t (t - |\tau|) G(\tau) e^{i\Omega_e \tau}\,d\tau =
2 \int_0^t (t - \tau) G(\tau) \cos(\Omega_e \tau)\,d\tau$. -/
theorem modulated_triangle_eq_two_integral_cos {G : ℝ → ℝ} (hG_cont : Continuous G)
    (hG_even : ∀ τ, G (-τ) = G τ) (Ωe : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * (G τ : ℂ) *
        Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ))) =
      ((2 * ∫ τ in (0 : ℝ)..t, (t - τ) * G τ * Real.cos (Ωe * τ) : ℝ) : ℂ) := by
  have hcont : Continuous fun τ : ℝ =>
      ((t - |τ| : ℝ) : ℂ) * (G τ : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-t) 0) (hcont.intervalIntegrable 0 t)]
  have hneg :
      (∫ τ in (-t)..(0 : ℝ), ((t - |τ| : ℝ) : ℂ) * (G τ : ℂ) *
          Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ))) =
        ∫ τ in (0 : ℝ)..t, ((t - |τ| : ℝ) : ℂ) * (G τ : ℂ) *
          Complex.exp (-(Complex.I * (Ωe : ℂ) * (τ : ℂ))) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun τ : ℝ => ((t - |τ| : ℝ) : ℂ) * (G τ : ℂ) *
        Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ))) (a := 0) (b := t)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [abs_neg, hG_even τ]
    congr 2; push_cast; ring
  have hcont_neg : Continuous fun τ : ℝ =>
      ((t - |τ| : ℝ) : ℂ) * (G τ : ℂ) *
        Complex.exp (-(Complex.I * (Ωe : ℂ) * (τ : ℂ))) := by fun_prop
  rw [hneg, ← intervalIntegral.integral_add
    (hcont_neg.intervalIntegrable 0 t) (hcont.intervalIntegrable 0 t)]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [Set.uIcc_of_le ht] at hτ
  rw [abs_of_nonneg hτ.1]
  have hcos : Complex.exp (-(Complex.I * (Ωe : ℂ) * (τ : ℂ))) +
      Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) = 2 * (Real.cos (Ωe * τ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have ha : Complex.I * (Ωe : ℂ) * (τ : ℂ) = ((Ωe * τ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hb : -(((Ωe * τ : ℝ) : ℂ) * Complex.I) = -((Ωe * τ : ℝ) : ℂ) * Complex.I := by ring
    rw [ha, hb]; ring
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_sub]
  linear_combination ((t : ℂ) - (τ : ℂ)) * (G τ : ℂ) * hcos

/-- Exact Ornstein–Uhlenbeck transfer kernel (Eq. (31) / `eq:FinalPopulTransfer`, `main.tex:649`,
divided by $\mathrm{var}[\delta\omega_0]$):
$I(\alpha, \Omega_e, t) = \frac{2}{\alpha^2 + \Omega_e^2}
\left[\alpha t + \frac{\Omega_e^2 - \alpha^2}{\alpha^2 + \Omega_e^2}
(1 - e^{-\alpha t}\cos\Omega_e t)
- \frac{2\alpha\Omega_e e^{-\alpha t}}{\alpha^2 + \Omega_e^2}\sin\Omega_e t\right]$. -/
def ouTransferKernel (α Ωe t : ℝ) : ℝ :=
  2 / (α ^ 2 + Ωe ^ 2) *
    (α * t + (Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
      2 * α * Ωe * Real.exp (-(α * t)) / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t))

/-- Exact Ornstein–Uhlenbeck modulated phase variance
$\langle |\chi(t)|^2 \rangle = \sigma^2 \cdot \mathrm{ouTransferKernel}(\alpha, \Omega_e, t)$. -/
def ouModulatedVariance (σSq α Ωe t : ℝ) : ℝ :=
  σSq * ouTransferKernel α Ωe t

/-- Exact noise-averaged first-order transition probability between dressed states under
Ornstein–Uhlenbeck noise (Eq. (31) / `eq:FinalPopulTransfer`, `main.tex:649`). -/
def ouPopulationTransfer (hbarMatSq σSq α Ωe t : ℝ) : ℝ :=
  hbarMatSq * ouModulatedVariance σSq α Ωe t

/-- **Eq. (31) (`eq:FinalPopulTransfer`, `main.tex:649`)**: exact closed-form evaluation of the
Ornstein–Uhlenbeck modulated double integral for all $\alpha > 0$, $\Omega_e \in \mathbb{R}$,
and $t \ge 0$:
$\int_{-t}^t (t - |\tau|) \sigma^2 e^{-\alpha|\tau|} e^{i\Omega_e \tau}\,d\tau =
\mathrm{ouModulatedVariance}\,\sigma^2\,\alpha\,\Omega_e\,t$. -/
theorem modulated_triangle_ouAutocorr (σSq : ℝ) {α : ℝ} (hα : 0 < α) (Ωe : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    (∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * (ouAutocorr σSq α τ : ℂ) *
        Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ))) =
      (ouModulatedVariance σSq α Ωe t : ℂ) := by
  have hcont : Continuous (ouAutocorr σSq α) := continuous_ouAutocorr σSq α
  have heven : ∀ τ, ouAutocorr σSq α (-τ) = ouAutocorr σSq α τ := ouAutocorr_neg σSq α
  rw [modulated_triangle_eq_two_integral_cos hcont heven Ωe ht, Complex.ofReal_inj]
  -- Evaluate ∫₀ᵗ (t - τ) e^{-ατ} cos(Ωe τ) dτ as Re ∫₀ᵗ (t - τ) e^{-z τ} dτ with z = α - i Ωe.
  let z : ℂ := (α : ℂ) - (Ωe : ℂ) * Complex.I
  have hz_ne : z ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [z, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.zero_re] at hre
    linarith
  have hre_integrand : ∀ τ : ℝ, 0 ≤ τ →
      (t - τ) * ouAutocorr σSq α τ * Real.cos (Ωe * τ) =
        σSq * (((t - τ : ℝ) : ℂ) * Complex.exp (-(z * (τ : ℂ)))).re := by
    intro τ hτ
    rw [ouAutocorr_of_nonneg σSq α hτ]
    have hexp : -(z * (τ : ℂ)) = ((-(α * τ) : ℝ) : ℂ) + ((Ωe * τ : ℝ) : ℂ) * Complex.I := by
      simp only [z]; push_cast; ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul]
    ring
  have hint_pos :
      (∫ τ in (0 : ℝ)..t, (t - τ) * ouAutocorr σSq α τ * Real.cos (Ωe * τ)) =
        σSq * (∫ τ in (0 : ℝ)..t, ((t - τ : ℝ) : ℂ) * Complex.exp (-(z * (τ : ℂ)))).re := by
    have hcongr :
        (∫ τ in (0 : ℝ)..t, (t - τ) * ouAutocorr σSq α τ * Real.cos (Ωe * τ)) =
          ∫ τ in (0 : ℝ)..t, σSq * (((t - τ : ℝ) : ℂ) * Complex.exp (-(z * (τ : ℂ)))).re := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [Set.uIcc_of_le ht] at hτ
      exact hre_integrand τ hτ.1
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    have hcont_c : Continuous fun τ : ℝ => ((t - τ : ℝ) : ℂ) * Complex.exp (-(z * (τ : ℂ))) := by
      fun_prop
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm
      (a := (0 : ℝ)) (b := t) (hcont_c.intervalIntegrable (μ := volume) 0 t)
    simpa [Complex.reCLM_apply] using hre_int
  -- Antiderivative of (t - τ) e^{-z τ}: F(τ) = (-(t - τ)/z + 1/z²) e^{-z τ}.
  let F : ℝ → ℂ := fun τ => (-(((t - τ : ℝ) : ℂ)) / z + 1 / z ^ 2) * Complex.exp (-(z * (τ : ℂ)))
  have hF : ∀ τ ∈ Set.uIcc 0 t,
      HasDerivAt F (((t - τ : ℝ) : ℂ) * Complex.exp (-(z * (τ : ℂ)))) τ := by
    intro τ _
    have hofReal : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) τ :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_id τ)
    have h1 : HasDerivAt (fun x : ℝ => -(((t - x : ℝ) : ℂ)) / z + 1 / z ^ 2) (1 / z) τ := by
      have ha : HasDerivAt (fun x : ℝ => -(((t - x : ℝ) : ℂ))) (1 : ℂ) τ := by
        have hsub : (fun x : ℝ => -(((t - x : ℝ) : ℂ))) = fun x : ℝ => (x : ℂ) - (t : ℂ) := by
          funext x; push_cast; ring
        rw [hsub]
        exact hofReal.sub_const (t : ℂ)
      exact (ha.div_const z).add_const (1 / z ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-(z * (x : ℂ))))
        (Complex.exp (-(z * (τ : ℂ))) * (-z)) τ := by
      have hb : HasDerivAt (fun x : ℝ => -(z * (x : ℂ))) (-z) τ := by
        convert hofReal.const_mul (-z) using 1
        · funext x; ring
        · ring
      exact hb.cexp
    convert h1.mul h2 using 1
    field_simp [hz_ne]
    ring
  have hCint : (∫ τ in (0 : ℝ)..t, ((t - τ : ℝ) : ℂ) * Complex.exp (-(z * (τ : ℂ)))) =
      (t : ℂ) / z - (1 - Complex.exp (-(z * (t : ℂ)))) / z ^ 2 := by
    have hcont_c : Continuous fun τ : ℝ => ((t - τ : ℝ) : ℂ) * Complex.exp (-(z * (τ : ℂ))) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_c.intervalIntegrable 0 t)]
    simp only [F, sub_self, Complex.ofReal_zero, neg_zero, zero_div, zero_add, sub_zero,
      mul_zero, Complex.exp_zero, mul_one]
    ring
  rw [hint_pos, hCint, ouModulatedVariance, ouTransferKernel]
  have hden_pos : 0 < α ^ 2 + Ωe ^ 2 := by positivity
  have hzbar : z * ((α : ℂ) + (Ωe : ℂ) * Complex.I) = ((α ^ 2 + Ωe ^ 2 : ℝ) : ℂ) := by
    simp only [z]; push_cast
    linear_combination -((Ωe : ℂ) ^ 2) * Complex.I_sq
  have hinv_z : z⁻¹ = (((α : ℂ) + (Ωe : ℂ) * Complex.I) / ((α ^ 2 + Ωe ^ 2 : ℝ) : ℂ)) := by
    have hdenC : ((α ^ 2 + Ωe ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    rw [eq_div_iff hdenC, ← hzbar, ← mul_assoc, inv_mul_cancel₀ hz_ne, one_mul]
  have hexp_t : Complex.exp (-(z * (t : ℂ))) =
      ((Real.exp (-(α * t)) * Real.cos (Ωe * t) : ℝ) : ℂ) +
        ((Real.exp (-(α * t)) * Real.sin (Ωe * t) : ℝ) : ℂ) * Complex.I := by
    have harg : -(z * (t : ℂ)) = ((-(α * t) : ℝ) : ℂ) + ((Ωe * t : ℝ) : ℂ) * Complex.I := by
      simp only [z]; push_cast; ring
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hre_eval : ((t : ℂ) / z - (1 - Complex.exp (-(z * (t : ℂ)))) / z ^ 2).re =
      1 / (α ^ 2 + Ωe ^ 2) *
        (α * t + (Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) *
            (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
          2 * α * Ωe * Real.exp (-(α * t)) / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv_z, hexp_t]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.div_ofReal_re,
      Complex.div_ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, sq]
    field_simp [hden_pos.ne']
    ring
  rw [hre_eval]
  ring

/-- **Eq. (34) (`eq:FinalPopulSpectrum`, `main.tex:719`)**: exact expression of the
Ornstein–Uhlenbeck modulated variance in terms of the Lorentzian spectral density $S(\Omega_e)$:
$\langle |\chi(t)|^2 \rangle = 2\pi S(\Omega_e) \left[t +
\frac{1}{\alpha}\frac{\Omega_e^2 - \alpha^2}{\alpha^2 + \Omega_e^2}(1 - e^{-\alpha t}\cos\Omega_e t)
- \frac{2\Omega_e e^{-\alpha t}}{\alpha^2 + \Omega_e^2}\sin\Omega_e t\right]$. -/
theorem ouModulatedVariance_eq_spectrum_form (σSq : ℝ) {α : ℝ} (hα : 0 < α) (Ωe t : ℝ) :
    ouModulatedVariance σSq α Ωe t =
      2 * Real.pi * ouSpectrum σSq α Ωe *
        (t + (1 / α) * ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)) *
            (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
          2 * Ωe * Real.exp (-(α * t)) / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t)) := by
  unfold ouModulatedVariance ouTransferKernel
  rw [ouSpectrum_eq_div]
  have hden : α ^ 2 + Ωe ^ 2 ≠ 0 := (by positivity : 0 < α ^ 2 + Ωe ^ 2).ne'
  field_simp [Real.pi_ne_zero, hα.ne', hden]

/-- At zero effective frequency $\Omega_e = 0$, `ouModulatedVariance` reduces identically to the
undriven dephasing phase variance `ouPhaseVariance`. -/
theorem ouModulatedVariance_zero_freq (σSq : ℝ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ouModulatedVariance σSq α 0 t = ouPhaseVariance σSq α t := by
  unfold ouModulatedVariance ouTransferKernel
  rw [ouPhaseVariance_eq_formula]
  simp only [sq, mul_zero, add_zero, zero_sub, zero_mul, Real.cos_zero, Real.sin_zero, mul_one]
  field_simp [hα.ne']
  ring

/-- **Variance reduction via CDD modulation** (Section III.A, lines 629–635): for all
$\sigma^2 \ge 0$, $\alpha > 0$, $t \ge 0$, and $\Omega_e \in \mathbb{R}$,
$\langle |\chi(t)|^2 \rangle \le \langle \zeta(t)^2 \rangle$. -/
theorem ouModulatedVariance_le_ouPhaseVariance {σSq α t : ℝ} (hσ : 0 ≤ σSq) (hα : 0 < α)
    (ht : 0 ≤ t) (Ωe : ℝ) :
    ouModulatedVariance σSq α Ωe t ≤ ouPhaseVariance σSq α t := by
  have hmod := modulated_triangle_ouAutocorr σSq hα Ωe ht
  have hcos := modulated_triangle_eq_two_integral_cos
    (continuous_ouAutocorr σSq α) (ouAutocorr_neg σSq α) Ωe ht
  rw [hcos, Complex.ofReal_inj] at hmod
  have hmod0 := modulated_triangle_ouAutocorr σSq hα 0 ht
  have hcos0 := modulated_triangle_eq_two_integral_cos
    (continuous_ouAutocorr σSq α) (ouAutocorr_neg σSq α) 0 ht
  rw [hcos0, Complex.ofReal_inj, ouModulatedVariance_zero_freq σSq hα t] at hmod0
  rw [← hmod, ← hmod0]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hc1 : Continuous fun τ : ℝ => (t - τ) * ouAutocorr σSq α τ * Real.cos (Ωe * τ) := by
    fun_prop
  have hc2 : Continuous fun τ : ℝ => (t - τ) * ouAutocorr σSq α τ * Real.cos (0 * τ) := by
    fun_prop
  refine intervalIntegral.integral_mono_on ht (hc1.intervalIntegrable 0 t)
    (hc2.intervalIntegrable 0 t) fun τ hτ => ?_
  simp only [zero_mul, Real.cos_zero, mul_one]
  have hnonneg : 0 ≤ (t - τ) * ouAutocorr σSq α τ :=
    mul_nonneg (sub_nonneg.mpr hτ.2) (ouAutocorr_nonneg hσ α τ)
  exact mul_le_of_le_one_right hnonneg (Real.cos_le_one _)

/-- Strict variance reduction $\langle |\chi(t)|^2 \rangle < \langle \zeta(t)^2 \rangle$ whenever
$\sigma^2 > 0$, $\alpha > 0$, $t > 0$, and $\Omega_e \neq 0$. -/
theorem ouModulatedVariance_lt_ouPhaseVariance {σSq α t Ωe : ℝ} (hσ : 0 < σSq) (hα : 0 < α)
    (ht : 0 < t) (hΩ : Ωe ≠ 0) :
    ouModulatedVariance σSq α Ωe t < ouPhaseVariance σSq α t := by
  have hmod := modulated_triangle_ouAutocorr σSq hα Ωe ht.le
  have hcos := modulated_triangle_eq_two_integral_cos
    (continuous_ouAutocorr σSq α) (ouAutocorr_neg σSq α) Ωe ht.le
  rw [hcos, Complex.ofReal_inj] at hmod
  have hmod0 := modulated_triangle_ouAutocorr σSq hα 0 ht.le
  have hcos0 := modulated_triangle_eq_two_integral_cos
    (continuous_ouAutocorr σSq α) (ouAutocorr_neg σSq α) 0 ht.le
  rw [hcos0, Complex.ofReal_inj, ouModulatedVariance_zero_freq σSq hα t] at hmod0
  rw [← hmod, ← hmod0]
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  have hdiff_pos :
      0 < ∫ τ in (0 : ℝ)..t, (t - τ) * ouAutocorr σSq α τ * (1 - Real.cos (Ωe * τ)) := by
    rw [intervalIntegral.integral_of_le ht.le]
    let g : ℝ → ℝ := fun τ => (t - τ) * ouAutocorr σSq α τ * (1 - Real.cos (Ωe * τ))
    have hg_cont : Continuous g := by unfold g; fun_prop
    have hg_nonneg : ∀ τ ∈ Set.Icc 0 t, 0 ≤ g τ := by
      intro τ hτ
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hτ.2) (ouAutocorr_nonneg hσ.le α τ))
        (sub_nonneg.mpr (Real.cos_le_one _))
    -- Pick τ₀ ∈ (0, t) where cos(Ωe * τ₀) < 1: τ₀ = min (t / 2) (π / (2 * |Ωe|)).
    let τ₀ : ℝ := min (t / 2) (Real.pi / (2 * |Ωe|))
    have hτ₀_pos : 0 < τ₀ := lt_min (by positivity) (by positivity)
    have hτ₀_lt : τ₀ < t := (min_le_left _ _).trans_lt (by linarith)
    have harg_pos : 0 < |Ωe| * τ₀ := mul_pos (abs_pos.mpr hΩ) hτ₀_pos
    have harg_le : |Ωe| * τ₀ ≤ Real.pi / 2 := by
      have h1 : τ₀ ≤ Real.pi / (2 * |Ωe|) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg Ωe)
      calc
        |Ωe| * τ₀ ≤ |Ωe| * (Real.pi / (2 * |Ωe|)) := h2
        _ = Real.pi / 2 := by field_simp [(abs_pos.mpr hΩ).ne']
    have hcos_lt : Real.cos (Ωe * τ₀) < 1 := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos hτ₀_pos]
      have hcos_strict : Real.cos (|Ωe| * τ₀) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
          ⟨harg_pos.le, by linarith [Real.pi_pos]⟩ harg_pos
      simpa using hcos_strict
    have hg_pos : 0 < g τ₀ :=
      mul_pos (mul_pos (sub_pos.mpr hτ₀_lt) (ouAutocorr_pos hσ α τ₀)) (sub_pos.mpr hcos_lt)
    have hpos_int := MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (f := g) (μ := volume.restrict (Set.Ioc 0 t))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => hg_nonneg τ ⟨hτ.1.le, hτ.2⟩)
      (hg_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    rw [hpos_int]
    -- The open set {τ ∈ (0, t) | g τ > 0} contains τ₀, hence has positive Lebesgue measure.
    have hopen : IsOpen (Set.Ioo 0 t ∩ g ⁻¹' Set.Ioi 0) :=
      isOpen_Ioo.inter (isOpen_Ioi.preimage hg_cont)
    have hne : (Set.Ioo 0 t ∩ g ⁻¹' Set.Ioi 0).Nonempty := ⟨τ₀, ⟨hτ₀_pos, hτ₀_lt⟩, hg_pos⟩
    have hvol_pos : 0 < volume (Set.Ioo 0 t ∩ g ⁻¹' Set.Ioi 0) := hopen.measure_pos volume hne
    have hsub : Set.Ioo 0 t ∩ g ⁻¹' Set.Ioi 0 ⊆ Function.support g ∩ Set.Ioc 0 t := by
      intro τ hτ
      exact ⟨ne_of_gt hτ.2, hτ.1.1, hτ.1.2.le⟩
    rw [Measure.restrict_apply' measurableSet_Ioc]
    exact hvol_pos.trans_le (measure_mono hsub)
  have hsub :
      (∫ τ in (0 : ℝ)..t, (t - τ) * ouAutocorr σSq α τ * Real.cos (0 * τ)) -
        (∫ τ in (0 : ℝ)..t, (t - τ) * ouAutocorr σSq α τ * Real.cos (Ωe * τ)) =
        ∫ τ in (0 : ℝ)..t, (t - τ) * ouAutocorr σSq α τ * (1 - Real.cos (Ωe * τ)) := by
    have hc1 : Continuous fun τ : ℝ => (t - τ) * ouAutocorr σSq α τ * Real.cos (0 * τ) := by
      fun_prop
    have hc2 : Continuous fun τ : ℝ => (t - τ) * ouAutocorr σSq α τ * Real.cos (Ωe * τ) := by
      fun_prop
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [zero_mul, Real.cos_zero]; ring
  linarith

/-- Quantitative upper bound on `ouModulatedVariance` showing
$O(\sigma^2 / (\alpha^2 + \Omega_e^2))$ suppression at strong driving
(Section III.B (ii)–(iii), lines 725–739): for $\sigma^2 \ge 0$, $\alpha > 0$, $t \ge 0$,
$\mathrm{ouModulatedVariance}\,\sigma^2\,\alpha\,\Omega_e\,t \le
\frac{2\sigma^2}{\alpha^2 + \Omega_e^2}(\alpha t + 2)$. -/
theorem ouModulatedVariance_le_bound {σSq α t : ℝ} (hσ : 0 ≤ σSq) (hα : 0 < α) (ht : 0 ≤ t)
    (Ωe : ℝ) :
    ouModulatedVariance σSq α Ωe t ≤ 2 * σSq / (α ^ 2 + Ωe ^ 2) * (α * t + 2) := by
  unfold ouModulatedVariance ouTransferKernel
  have hden : 0 < α ^ 2 + Ωe ^ 2 := by positivity
  have h1 : |(Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
    constructor <;> nlinarith
  have hcos_sin :
      |(Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * Real.cos (Ωe * t) +
        2 * α * Ωe / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t)| ≤ 1 := by
    have hsq :
        ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * Real.cos (Ωe * t) +
          2 * α * Ωe / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t)) ^ 2 ≤ 1 := by
      have hid : ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)) ^ 2 +
          (2 * α * Ωe / (α ^ 2 + Ωe ^ 2)) ^ 2 = 1 := by
        field_simp [hden.ne']; ring
      have hcs :
          ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * Real.cos (Ωe * t) +
            2 * α * Ωe / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t)) ^ 2 ≤
            (((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)) ^ 2 + (2 * α * Ωe / (α ^ 2 + Ωe ^ 2)) ^ 2) *
              (Real.cos (Ωe * t) ^ 2 + Real.sin (Ωe * t) ^ 2) := by
        nlinarith [sq_nonneg ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t) -
          2 * α * Ωe / (α ^ 2 + Ωe ^ 2) * Real.cos (Ωe * t))]
      rw [hid, Real.cos_sq_add_sin_sq, mul_one] at hcs
      exact hcs
    exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
  have hexp_le : Real.exp (-(α * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have hbr :
      (Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
        2 * α * Ωe * Real.exp (-(α * t)) / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t) ≤ 2 := by
    have hsplit :
        (Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
          2 * α * Ωe * Real.exp (-(α * t)) / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t) =
          (Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) -
            Real.exp (-(α * t)) *
              ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * Real.cos (Ωe * t) +
                2 * α * Ωe / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t)) := by ring
    rw [hsplit]
    have ha : (Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) ≤ 1 := (le_abs_self _).trans h1
    have hb : -((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) * Real.cos (Ωe * t) +
        2 * α * Ωe / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t)) ≤ 1 := by
      linarith [(abs_le.mp hcos_sin).1]
    nlinarith [Real.exp_pos (-(α * t))]
  have hfac : 0 ≤ σSq * (2 / (α ^ 2 + Ωe ^ 2)) := by positivity
  calc
    σSq * (2 / (α ^ 2 + Ωe ^ 2) *
      (α * t + (Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) *
          (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
        2 * α * Ωe * Real.exp (-(α * t)) / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t)))
        = (σSq * (2 / (α ^ 2 + Ωe ^ 2))) *
            (α * t + ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2) *
                (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
              2 * α * Ωe * Real.exp (-(α * t)) / (α ^ 2 + Ωe ^ 2) * Real.sin (Ωe * t))) := by ring
    _ ≤ (σSq * (2 / (α ^ 2 + Ωe ^ 2))) * (α * t + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hfac
    _ = 2 * σSq / (α ^ 2 + Ωe ^ 2) * (α * t + 2) := by ring

/-- `ouModulatedVariance` is nonnegative for $\sigma^2 \ge 0$, $\alpha > 0$, $t \ge 0$. -/
theorem ouModulatedVariance_nonneg {σSq α t : ℝ} (hσ : 0 ≤ σSq) (hα : 0 < α) (ht : 0 ≤ t)
    (Ωe : ℝ) : 0 ≤ ouModulatedVariance σSq α Ωe t := by
  have hmod := modulated_triangle_ouAutocorr σSq hα Ωe ht
  have hspec := modulated_triangle_eq_fejer_spectral_integral
    (integrable_ouSpectrum σSq hα) Ωe ht
  have heq_int :
      (∫ τ in (-t)..t, ((t - |τ| : ℝ) : ℂ) * Complex.exp (Complex.I * (Ωe : ℂ) * (τ : ℂ)) *
          autocorrFromSpectrum (ouSpectrum σSq α) τ) =
        (ouModulatedVariance σSq α Ωe t : ℂ) := by
    rw [← hmod]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [autocorrFromSpectrum_ouSpectrum σSq hα τ]; ring
  rw [heq_int, Complex.ofReal_inj] at hspec
  rw [hspec]
  refine integral_nonneg fun ω => ?_
  exact mul_nonneg (sq_nonneg _) (ouSpectrum_nonneg hσ hα.le ω)

/-- **Strong-driving suppression** (Section III.B (ii)–(iii), lines 725–739):
for fixed $\sigma^2 \ge 0$, $\alpha > 0$, and $t \ge 0$,
$\lim_{\Omega_e \to \infty} \mathrm{ouModulatedVariance}\,\sigma^2\,\alpha\,\Omega_e\,t = 0$. -/
theorem tendsto_ouModulatedVariance_atTop_freq {σSq α t : ℝ} (hσ : 0 ≤ σSq) (hα : 0 < α)
    (ht : 0 ≤ t) :
    Tendsto (fun Ωe : ℝ => ouModulatedVariance σSq α Ωe t) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun Ωe => ouModulatedVariance_nonneg hσ hα ht Ωe)
    (fun Ωe => ouModulatedVariance_le_bound hσ hα ht Ωe)
  have hden : Tendsto (fun Ωe : ℝ => α ^ 2 + Ωe ^ 2) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop (α ^ 2) (tendsto_pow_atTop two_ne_zero)
  simpa using (tendsto_const_nhds.div_atTop hden).mul_const (α * t + 2)

/-- **Fermi Golden Rule long-time limit for Ornstein–Uhlenbeck CDD**:
for $\alpha > 0$ and any $\Omega_e \in \mathbb{R}$,
$\lim_{t \to \infty} \frac{\mathrm{ouModulatedVariance}\,\sigma^2\,\alpha\,\Omega_e\,t}{t} =
2\pi S_{\mathrm{OU}}(\Omega_e)$. -/
theorem tendsto_ouModulatedVariance_div_atTop (σSq : ℝ) {α : ℝ} (hα : 0 < α) (Ωe : ℝ) :
    Tendsto (fun t : ℝ => ouModulatedVariance σSq α Ωe t / t) atTop
      (𝓝 (2 * Real.pi * ouSpectrum σSq α Ωe)) := by
  have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
  have hcos_bdd : Tendsto (fun t : ℝ => Real.exp (-(α * t)) * Real.cos (Ωe * t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) hexp0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hsin_bdd : Tendsto (fun t : ℝ => Real.exp (-(α * t)) * Real.sin (Ωe * t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) hexp0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)
  have hosc : Tendsto
      (fun t : ℝ =>
        (1 / α) * ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)) *
            (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
          2 * Ωe / (α ^ 2 + Ωe ^ 2) * (Real.exp (-(α * t)) * Real.sin (Ωe * t)))
      atTop (𝓝 ((1 / α) * ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)))) := by
    have h1 := (hcos_bdd.const_sub 1).const_mul ((1 / α) * ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)))
    have h2 := hsin_bdd.const_mul (2 * Ωe / (α ^ 2 + Ωe ^ 2))
    simpa using h1.sub h2
  have hdiv : Tendsto
      (fun t : ℝ =>
        ((1 / α) * ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)) *
            (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
          2 * Ωe / (α ^ 2 + Ωe ^ 2) * (Real.exp (-(α * t)) * Real.sin (Ωe * t))) / t)
      atTop (𝓝 0) := hosc.div_atTop tendsto_id
  have hfull : Tendsto
      (fun t : ℝ => 2 * Real.pi * ouSpectrum σSq α Ωe *
        (1 + ((1 / α) * ((Ωe ^ 2 - α ^ 2) / (α ^ 2 + Ωe ^ 2)) *
              (1 - Real.exp (-(α * t)) * Real.cos (Ωe * t)) -
            2 * Ωe / (α ^ 2 + Ωe ^ 2) * (Real.exp (-(α * t)) * Real.sin (Ωe * t))) / t))
      atTop (𝓝 (2 * Real.pi * ouSpectrum σSq α Ωe)) := by
    simpa using (hdiv.const_add 1).const_mul (2 * Real.pi * ouSpectrum σSq α Ωe)
  refine hfull.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [ouModulatedVariance_eq_spectrum_form σSq hα Ωe t]
  field_simp [ht.ne']
  ring

/-- **Fast-noise / wide-spectrum breakdown of CDD** (Section III.B (i), lines 656–701):
for any fixed observation time $t > 0$ and driving frequency $\Omega_e \in \mathbb{R}$,
$\lim_{\alpha \to \infty} \frac{\mathrm{ouTransferKernel}(\alpha, \Omega_e, t)}
{\mathrm{ouTransferKernel}(\alpha, 0, t)} = 1$,
showing that the dependence on $\Omega_e$ vanishes when $\alpha \gg |\Omega_e|$. -/
theorem tendsto_ouTransferKernel_div_zero_atTop_alpha {t : ℝ} (ht : 0 < t) (Ωe : ℝ) :
    Tendsto (fun α : ℝ => ouTransferKernel α Ωe t / ouTransferKernel α 0 t) atTop (𝓝 1) := by
  -- Prove α * ouTransferKernel α Ωe t → 2 * t for any fixed Ωe ∈ ℝ.
  have hmain : ∀ ω : ℝ, Tendsto (fun α : ℝ => α * ouTransferKernel α ω t) atTop (𝓝 (2 * t)) := by
    intro ω
    have hrat : Tendsto (fun α : ℝ => α ^ 2 / (α ^ 2 + ω ^ 2)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun α : ℝ => ω ^ 2 / α ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
      have h1 : Tendsto (fun α : ℝ => (1 + ω ^ 2 / α ^ 2)⁻¹) atTop (𝓝 1) := by
        simpa using (hinv.const_add 1).inv₀ (by norm_num)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      field_simp [hα.ne']
    have hrem : Tendsto
        (fun α : ℝ =>
          α * (2 / (α ^ 2 + ω ^ 2)) *
            ((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * (1 - Real.exp (-(α * t)) * Real.cos (ω * t)) -
              2 * α * ω * Real.exp (-(α * t)) / (α ^ 2 + ω ^ 2) * Real.sin (ω * t)))
        atTop (𝓝 0) := by
      have hbound : Tendsto (fun α : ℝ => 4 * α / (α ^ 2 + ω ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun α : ℝ => 4 / α) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine squeeze_zero' ?_ ?_ h1
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
          positivity
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
          have hden : 0 < α ^ 2 + ω ^ 2 := by positivity
          rw [div_le_div_iff₀ hden hα]
          nlinarith [sq_nonneg ω]
      refine squeeze_zero_norm' ?_ hbound
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      have hden : 0 < α ^ 2 + ω ^ 2 := by positivity
      have hexp : Real.exp (-(α * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have h1 : |(ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
        constructor <;> nlinarith
      have hbr_le2 :
          |(ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * (1 - Real.exp (-(α * t)) * Real.cos (ω * t)) -
            2 * α * ω * Real.exp (-(α * t)) / (α ^ 2 + ω ^ 2) * Real.sin (ω * t)| ≤ 2 := by
        have hsplit :
            (ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * (1 - Real.exp (-(α * t)) * Real.cos (ω * t)) -
              2 * α * ω * Real.exp (-(α * t)) / (α ^ 2 + ω ^ 2) * Real.sin (ω * t) =
              (ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) -
                Real.exp (-(α * t)) *
                  ((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * Real.cos (ω * t) +
                    2 * α * ω / (α ^ 2 + ω ^ 2) * Real.sin (ω * t)) := by ring
        rw [hsplit]
        have hcs :
            |(ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * Real.cos (ω * t) +
              2 * α * ω / (α ^ 2 + ω ^ 2) * Real.sin (ω * t)| ≤ 1 := by
          have hid : ((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2)) ^ 2 +
              (2 * α * ω / (α ^ 2 + ω ^ 2)) ^ 2 = 1 := by
            field_simp [hden.ne']; ring
          have hsq :
              ((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * Real.cos (ω * t) +
                2 * α * ω / (α ^ 2 + ω ^ 2) * Real.sin (ω * t)) ^ 2 ≤ 1 := by
            have hc := sq_nonneg ((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * Real.sin (ω * t) -
              2 * α * ω / (α ^ 2 + ω ^ 2) * Real.cos (ω * t))
            have hcs' :
                ((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * Real.cos (ω * t) +
                  2 * α * ω / (α ^ 2 + ω ^ 2) * Real.sin (ω * t)) ^ 2 ≤
                  (((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2)) ^ 2 +
                      (2 * α * ω / (α ^ 2 + ω ^ 2)) ^ 2) *
                    (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) := by nlinarith
            rw [hid, Real.cos_sq_add_sin_sq, mul_one] at hcs'
            exact hcs'
          exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq)
        have hprod : |Real.exp (-(α * t)) *
            ((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * Real.cos (ω * t) +
              2 * α * ω / (α ^ 2 + ω ^ 2) * Real.sin (ω * t))| ≤ 1 := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_right (Real.exp_nonneg _) hcs).trans hexp
        exact (abs_sub _ _).trans (by linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < α * (2 / (α ^ 2 + ω ^ 2)))]
      calc
        α * (2 / (α ^ 2 + ω ^ 2)) *
            |(ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * (1 - Real.exp (-(α * t)) * Real.cos (ω * t)) -
              2 * α * ω * Real.exp (-(α * t)) / (α ^ 2 + ω ^ 2) * Real.sin (ω * t)|
            ≤ α * (2 / (α ^ 2 + ω ^ 2)) * 2 :=
              mul_le_mul_of_nonneg_left hbr_le2 (by positivity)
        _ = 4 * α / (α ^ 2 + ω ^ 2) := by ring
    have hsum : Tendsto
        (fun α : ℝ => 2 * t * (α ^ 2 / (α ^ 2 + ω ^ 2)) +
          α * (2 / (α ^ 2 + ω ^ 2)) *
            ((ω ^ 2 - α ^ 2) / (α ^ 2 + ω ^ 2) * (1 - Real.exp (-(α * t)) * Real.cos (ω * t)) -
              2 * α * ω * Real.exp (-(α * t)) / (α ^ 2 + ω ^ 2) * Real.sin (ω * t)))
        atTop (𝓝 (2 * t)) := by
      simpa using (hrat.const_mul (2 * t)).add hrem
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α _
    unfold ouTransferKernel
    ring
  have hdiv := (hmain Ωe).div (hmain 0) (by positivity)
  rw [div_self (by positivity : (2 * t : ℝ) ≠ 0)] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  exact mul_div_mul_left _ _ hα.ne'

/-- **Static-noise limit of CDD population transfer** (Section III.B (iv), Eq. (35),
`main.tex:747`): for $\Omega_e \neq 0$,
$\lim_{\alpha \to 0^+} \mathrm{ouModulatedVariance}\,\sigma^2\,\alpha\,\Omega_e\,t =
\frac{2\sigma^2}{\Omega_e^2}(1 - \cos(\Omega_e t))$,
confirming that the $1/\alpha$ factor in Eq. (34) (`eq:FinalPopulSpectrum`) cancels against
$S(\Omega_e) \propto \alpha$ with no divergence. -/
theorem tendsto_ouModulatedVariance_alpha_zero (σSq : ℝ) {Ωe : ℝ} (hΩ : Ωe ≠ 0) (t : ℝ) :
    Tendsto (fun α : ℝ => ouModulatedVariance σSq α Ωe t) (𝓝[>] 0)
      (𝓝 (2 * σSq / Ωe ^ 2 * (1 - Real.cos (Ωe * t)))) := by
  have hden_ne : (0 : ℝ) ^ 2 + Ωe ^ 2 ≠ 0 := by positivity
  have hcont : ContinuousAt (fun α : ℝ => ouModulatedVariance σSq α Ωe t) 0 := by
    unfold ouModulatedVariance ouTransferKernel
    fun_prop (disch := assumption)
  have hval : ouModulatedVariance σSq 0 Ωe t = 2 * σSq / Ωe ^ 2 * (1 - Real.cos (Ωe * t)) := by
    unfold ouModulatedVariance ouTransferKernel
    simp only [sq, mul_zero, zero_mul, zero_add, sub_zero, neg_zero, Real.exp_zero, one_mul,
      zero_div]
    have hΩ2 : Ωe * Ωe ≠ 0 := mul_ne_zero hΩ hΩ
    field_simp [hΩ2]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Exact static-perturbation transition integral (Section III.B (iv), lines 747–751):
for a time-independent noise offset $\delta\omega_0$ and $\Omega_e \neq 0$,
$\left\|\int_0^t \delta\omega_0 e^{i\Omega_e s}\,ds\right\|^2 =
\frac{2\delta\omega_0^2}{\Omega_e^2}(1 - \cos(\Omega_e t))$,
matching the $\alpha \to 0^+$ limit of `ouModulatedVariance`. -/
theorem static_modulatedPhase_normSq (δω₀ : ℝ) {Ωe : ℝ} (hΩ : Ωe ≠ 0) (t : ℝ) :
    ‖modulatedPhase (fun _ => δω₀) Ωe t‖ ^ 2 = 2 * δω₀ ^ 2 / Ωe ^ 2 * (1 - Real.cos (Ωe * t)) := by
  unfold modulatedPhase
  rw [intervalIntegral.integral_const_mul]
  have hIΩ : Complex.I * (Ωe : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hΩ)
  rw [integral_exp_mul_complex hIΩ]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow, sq_abs, sq_abs]
  have hdiff : ‖Complex.exp (Complex.I * (Ωe : ℂ) * (t : ℂ)) - 1‖ ^ 2 =
      2 * (1 - Real.cos (Ωe * t)) := by
    rw [show Complex.I * (Ωe : ℂ) * (t : ℂ) = ((Ωe * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
    have hcs := Real.cos_sq_add_sin_sq (Ωe * t)
    nlinarith
  rw [hdiff]
  ring

/-- Quantitative Figures 1–2 spectral-rate comparison (`main.tex:788–801`):
for narrow-spectrum noise ($\alpha = 0.1$, Fig. 1), doubling $\Omega_e$ from $1$ to $2$ reduces
the asymptotic transition rate $S(\Omega_e)$ by a factor of $101/401 < 0.26$ (nearly $4\times$
reduction), whereas for wide-spectrum noise ($\alpha = 10$, Fig. 2), the ratio is $101/104 > 0.97$
(less than $3\%$ reduction). -/
theorem figs1_and_2_spectral_suppression_ratio {σSq : ℝ} (hσ : 0 < σSq) :
    ouSpectrum σSq (1 / 10) 2 / ouSpectrum σSq (1 / 10) 1 = 101 / 401 ∧
    ouSpectrum σSq 10 2 / ouSpectrum σSq 10 1 = 101 / 104 := by
  simp only [ouSpectrum_eq_div]
  constructor <;> field_simp [Real.pi_ne_zero, hσ.ne'] <;> norm_num

end Papers.arxiv_2311_08508
