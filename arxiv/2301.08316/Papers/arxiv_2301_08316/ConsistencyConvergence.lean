module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.Consistency
public import Papers.arxiv_2301_08316.StabilityG12G21
public import TauCeti.Analysis.Matrix.FunctionalCalculus

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Consistency and Convergence of the 2-Node Block KSS Method

Re-exports the spatial truncation estimate `norm_E1_le` (`ErrorSplitE1`) and the time-splitting
estimate `norm_E2_le` and consistency Theorem 3.5 `thmconsist` (`Consistency`), defines the
iterated KSS discrete and continuous approximants `kssDiscreteSeq` and `kssWaveApprox`, proves
global convergence Theorem 3.6 (`thmconv`) of order $(2, m - 1)$ in the continuous energy norm
$C$, exhibits a non-vacuous benchmark witness jointly satisfying all hypotheses of Theorems 3.3,
3.5, and 3.6 and Corollary 3.4 (`benchmark_witness_satisfies_hypotheses`), and provides compiling
counterexamples for the statement and proof discrepancies in the source paper.

## Main declarations

* `kssDiscreteSeq`, `kssWaveApprox`, `kssWaveApprox_zero`, `kssWaveApprox_succ`: discrete and
  trigonometric-interpolant $n$-step KSS approximations.
* `thmconv`: Theorem 3.6 global convergence of order $(2, m - 1)$ on $[0, T]$ in the continuous
  energy norm $C$.
* `exampleP`, `exampleQ`, `exampleInitState`, `benchmark_witness_satisfies_hypotheses`:
  non-vacuous Section 4 benchmark witness jointly satisfying all hypotheses.
* `erratumQ`, `matrix_mvt_erratum_counterexample`,
  `derivMatrix_secondOrder_erratum_counterexample`, `zero_potential_singular_counterexample`,
  `gramMatrix_vs_gramFourier_counterexample`: compiling counterexamples documenting source
  discrepancies in lines 417, 264/460/693, 692/845/855, and 1160--1170.

## Source correspondence

Corresponds to Sections 3.2, 3.3, and 4 (`thmconsist`, `thmconv`, `eqnumexpP`, `eqnumexpQ`) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).

## Formalization notes

* Line 417 writes $[\Lambda_N]_{jj} = -\omega_j^2$ for $D_N$, whereas lines 506--511 compute
  $L_N = -D_N P_N D_N + Q_N$ with $D_N \hat{e}_\omega = i\omega \hat{e}_\omega$
  (`derivMatrix_secondOrder_erratum_counterexample`).
* Line 264 claims $p > 0$ and $q \ge 0$ guarantees $L$ positive definite and Section 3 omits
  $0 < \bar{q}$ when forming $C_N^{-1/2}$ and $M_{ij,0}$ (`zero_potential_singular_counterexample`).
* Lines 692--693 and 845--855 identify physical-space $\|G_{11}\|_\infty$, $\|G_{12}\|_\infty$
  with Fourier-basis row sums (and line 846 drops $k = j$ in $\bar{D}_{jk}$); at $M = 1$ with
  $p \equiv 3$, $q = 1 + \frac{1}{2}\cos x$, $\Delta t = \pi$, the physical-space top-right
  row sum strictly exceeds every row sum of `gramFourier12`
  (`gramMatrix_vs_gramFourier_counterexample`).
* Lines 1160--1170 apply a scalar mean-value remainder at a single node $\xi_{\omega,ij}$ to the
  matrix functional calculus $(f_{ij}(L_N) - P_{1,\omega}(L_N))$
  (`matrix_mvt_erratum_counterexample`), bypassed in `Consistency.norm_E2_le` via the 2-term
  discrete Duhamel expansion.
-/

public section

noncomputable section

open Complex Matrix Real MeasureTheory
open TauCeti (CircleSobolev)
open scoped ComplexOrder

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPosCC : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Discrete KSS Iterates and Global Convergence (`thmconv`) -/

section Convergence

/-- Discrete $n$-step KSS grid state sequence $u_n = S_N(\Delta t)^n \mathcal{R}_N f$. -/
def kssDiscreteSeq (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ)
    {m : ℝ} (hm : 1 / 2 < m) (n : ℕ) (f : WaveState m) :
    EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
  (fun v : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) ↦
    WithLp.toLp 2 (kssBlockMatrix p q pbar qbar M dt *ᵥ v.ofLp))^[n] (stateRestrict M hm f)

/-- Continuous trigonometric-interpolant KSS iterate
$\mathbf{u}_N(\cdot, t_n) = \mathcal{T}_N S_N(\Delta t)^n \mathcal{R}_N f$. -/
def kssWaveApprox (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) (dt : ℝ)
    {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (n : ℕ) (f : WaveState m) : WaveState r :=
  stateTrigInterp M r (kssDiscreteSeq p q pbar qbar M dt hm n f)

@[simp] lemma kssWaveApprox_zero (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ)
    (dt : ℝ) {m : ℝ} (hm : 1 / 2 < m) (r : ℝ) (f : WaveState m) :
    kssWaveApprox p q pbar qbar M dt hm r 0 f = stateFourierInterp M hm r f := by
  rw [kssWaveApprox, kssDiscreteSeq, Function.iterate_zero_apply, stateFourierInterp_def]

lemma kssWaveApprox_succ (p q : AddCircle (2 * π) → ℝ) (pbar qbar : ℝ) (M : ℕ) [NeZero M]
    (dt : ℝ) {m : ℝ} (hm : 1 / 2 < m) {s : ℝ} (hs : 1 / 2 < s) (r : ℝ) (n : ℕ)
    (f : WaveState m) :
    kssWaveApprox p q pbar qbar M dt hm r (n + 1) f =
      stateKssStepCont p q pbar qbar M dt hs r (kssWaveApprox p q pbar qbar M dt hm s n f) := by
  simp only [kssWaveApprox, kssDiscreteSeq, Function.iterate_succ_apply',
    stateKssStepCont_def, stateRestrict_stateTrigInterp M hs]

/-- Global convergence of order $(2, m - 1)$ on $[0, T]$: for constant $p \equiv \bar{p} > 0$,
continuous bandlimited $q$ with $\bar{q} > 0$, $m \ge 4$, and initial data
$f \in H_p^{m+1} \times H_p^m$, the 2-node block KSS method converges in the continuous energy
norm $C$ with error bounded by $C_t \Delta t^2 + C_x \Delta x^{m - 1}$. -/
theorem thmconv (ωmax : ℕ) {pbar : ℝ} (hpbar : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q)
    (hq_pos : 0 < meanCoeff q) (hq_bl : IsBandLimited ωmax q)
    {m T : ℝ} (hm : 4 ≤ m) (hT : 0 < T) (f : WaveState m) :
    ∃ Cₜ Cₓ : ℝ, 0 ≤ Cₜ ∧ 0 ≤ Cₓ ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ) (n : ℕ),
      0 < dt → (n : ℝ) * dt ≤ T →
        cContNorm pbar (meanCoeff q)
          (toEnergyState (by linarith : 0 ≤ m)
              (waveGroup pbar q hpbar hq_pos m ((n : ℝ) * dt) f) -
            kssWaveApprox (fun _ ↦ pbar) q pbar (meanCoeff q) M dt
              (by linarith : 1 / 2 < m) 0 n f) ≤
          Cₜ * dt ^ 2 + Cₓ * (gridStep M) ^ (m - 1) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hcons⟩ := thmconsist_uniform ωmax hpbar hq_cont hq_pos hq_bl hm hT
  obtain ⟨C_q, hCq, hstab⟩ := corstab ωmax hpbar hq_cont hq_pos hq_bl
  obtain ⟨C_I, hC_I, hinterp⟩ := cContNorm_toEnergyState_sub_stateFourierInterp_le hpbar.le
    hq_pos.le (by linarith : 1 / 2 < m) (pbar := pbar) (qbar := meanCoeff q)
  set C_T := freeWaveGroupBound pbar (meanCoeff q) *
    Real.exp (freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * T)
  have hC_T : 0 ≤ C_T := mul_nonneg (freeWaveGroupBound_nonneg _ _) (Real.exp_pos _).le
  set K_gr := Real.exp (C_q * fluctSupNorm q * T) * T * C_T * ‖f‖
  set Cₜ := K_gr * C₂
  set Cₓ := K_gr * C₁ + C_I * π * (2 * C_T * ‖f‖)
  refine ⟨Cₜ, Cₓ, by positivity, by positivity, fun M _ dt n hdt hndt ↦ ?_⟩
  set hm_w : 1 / 2 < m := by linarith
  set u : ℕ → WaveState m := fun k ↦ waveGroup pbar q hpbar hq_pos m ((k : ℝ) * dt) f
  set E : ℕ → ℝ := fun k ↦ cContNorm pbar (meanCoeff q)
    (stateFourierInterp M hm_w 0 (u k) -
      kssWaveApprox (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w 0 k f)
  have hE0 : E 0 = 0 := by
    simp [E, u, waveGroup_zero_apply]
  have hu_bd : ∀ k ≤ n, ‖u k‖ ≤ C_T * ‖f‖ := fun k hk ↦ by
    have hk_le : (k : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hdt.le).trans hndt
    have hk_abs : |(k : ℝ) * dt| ≤ T := by
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hdt.le)]; exact hk_le
    have hwg := norm_waveGroup_le pbar q hpbar hq_pos m ((k : ℝ) * dt) f
    have hexp_le : Real.exp (freeWaveGroupBound pbar (meanCoeff q) *
          ‖fluctMulWaveOp q m‖ * |(k : ℝ) * dt|) ≤
        Real.exp (freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk_abs
        (mul_nonneg (freeWaveGroupBound_nonneg _ _) (norm_nonneg _)))
    exact hwg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (freeWaveGroupBound_nonneg _ _)) (norm_nonneg f))
  set a := C_q * fluctSupNorm q * dt
  set b := dt * (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * (C_T * ‖f‖)
  have hgs_nn : 0 ≤ gridStep M := (gridStep_pos M).le
  have hpow_nn : 0 ≤ (gridStep M) ^ (m - 1) := Real.rpow_nonneg hgs_nn _
  have ha_nn : 0 ≤ a := mul_nonneg (mul_nonneg hCq (fluctSupNorm_nonneg q)) hdt.le
  have hb_nn : 0 ≤ b := by positivity
  have hstep : ∀ k < n, E (k + 1) ≤ (1 + a) * E k + b := fun k hk ↦ by
    have hn_pos : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.zero_lt_of_lt hk)
    have hdtT : dt ≤ T := by nlinarith
    have hu_succ : u (k + 1) = waveGroup pbar q hpbar hq_pos m dt (u k) := by
      dsimp only [u]; push_cast
      rw [add_mul, one_mul, waveGroup_add_apply pbar q hpbar hq_pos]
    have hsplit : stateFourierInterp M hm_w 0 (u (k + 1)) -
        kssWaveApprox (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w 0 (k + 1) f =
        (stateFourierInterp M hm_w 0 (waveGroup pbar q hpbar hq_pos m dt (u k)) -
          stateKssStepCont (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w 0 (u k)) +
        stateTrigInterp M 0 (WithLp.toLp 2
          (kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *ᵥ
            (stateRestrict M hm_w (u k) -
              kssDiscreteSeq (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w k f).ofLp)) := by
      rw [hu_succ, kssWaveApprox_succ (M := M) (hs := (by norm_num : (1 / 2 : ℝ) < 1)),
        kssWaveApprox, stateKssStepCont_def, stateKssStepCont_def, stateRestrict_stateTrigInterp]
      have hsub : WithLp.toLp 2 (kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *ᵥ
            (stateRestrict M hm_w (u k) -
              kssDiscreteSeq (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w k f).ofLp) =
          WithLp.toLp 2 (kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *ᵥ
            (stateRestrict M hm_w (u k)).ofLp) -
          WithLp.toLp 2 (kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *ᵥ
            (kssDiscreteSeq (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w k f).ofLp) := by
        apply WithLp.ofLp_injective 2; ext j; simp [Matrix.mulVec_sub]
      rw [hsub, stateTrigInterp_sub]
      abel
    have hcons_k : cContNorm pbar (meanCoeff q)
        (stateFourierInterp M hm_w 0 (waveGroup pbar q hpbar hq_pos m dt (u k)) -
          stateKssStepCont (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w 0 (u k)) ≤ b := by
      have h1 := hcons M dt hdt hdtT (u k)
      have h2 := mul_le_mul_of_nonneg_left h1 hdt.le
      rw [← mul_assoc, mul_inv_cancel₀ hdt.ne', one_mul, ← mul_assoc] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (hu_bd k hk.le) (by positivity))
    have hstab_k : cContNorm pbar (meanCoeff q) (stateTrigInterp M 0 (WithLp.toLp 2
        (kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *ᵥ
          (stateRestrict M hm_w (u k) -
            kssDiscreteSeq (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w k f).ofLp))) ≤
        (1 + a) * E k := by
      rw [cContNorm_stateTrigInterp hpbar.le hq_pos.le M]
      have hdisc := cDiscNorm_kssBlockMatrix_mulVec_le (fun _ ↦ pbar) q hpbar.le hq_pos M dt
        (stateRestrict M hm_w (u k) -
          kssDiscreteSeq (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w k f)
      have hop := hstab M dt
      rw [abs_of_pos hdt] at hop
      have hEk : E k = Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M
          (stateRestrict M hm_w (u k) -
            kssDiscreteSeq (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w k f) := by
        dsimp only [E, kssWaveApprox]
        rw [← cContNorm_stateTrigInterp hpbar.le hq_pos.le M, stateTrigInterp_sub,
          stateFourierInterp_def]
      calc Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M _
          ≤ Real.sqrt (gridStep M) * (cDiscOpNorm (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *
              cDiscNorm pbar (meanCoeff q) M _) :=
            mul_le_mul_of_nonneg_left hdisc (Real.sqrt_nonneg _)
        _ = cDiscOpNorm (fun _ ↦ pbar) q pbar (meanCoeff q) M dt * E k := by rw [hEk]; ring
        _ ≤ (1 + a) * E k := mul_le_mul_of_nonneg_right hop (cContNorm_nonneg _ _ _)
    change E (k + 1) ≤ (1 + a) * E k + b
    dsimp only [E]; rw [hsplit]
    exact (cContNorm_add_le hpbar.le hq_pos.le _ _).trans
      ((add_le_add hcons_k hstab_k).trans_eq (add_comm _ _))
  have hEn : E n ≤ K_gr * (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) := by
    have hgr := discrete_gronwall_step_affine_exp (E := E) (a := a) (b := b) (M := n)
      (by rw [hE0]) ha_nn hb_nn hstep n le_rfl
    rw [hE0, zero_add] at hgr
    have hexp : Real.exp ((n : ℝ) * a) ≤ Real.exp (C_q * fluctSupNorm q * T) := by
      apply Real.exp_le_exp.mpr
      calc (n : ℝ) * a = C_q * fluctSupNorm q * ((n : ℝ) * dt) := by dsimp only [a]; ring
        _ ≤ C_q * fluctSupNorm q * T :=
          mul_le_mul_of_nonneg_left hndt (mul_nonneg hCq (fluctSupNorm_nonneg q))
    have hnb : (n : ℝ) * b ≤
        T * (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * (C_T * ‖f‖) := by
      have hnb_eq : (n : ℝ) * b = ((n : ℝ) * dt) *
          (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * (C_T * ‖f‖) := by
        dsimp only [b]; ring
      have hpoly_nn : 0 ≤ C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2 :=
        add_nonneg (mul_nonneg hC₁ hpow_nn) (mul_nonneg hC₂ (sq_nonneg dt))
      have hCf_nn : 0 ≤ C_T * ‖f‖ := mul_nonneg hC_T (norm_nonneg f)
      rw [hnb_eq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hndt hpoly_nn) hCf_nn
    calc E n
        ≤ Real.exp ((n : ℝ) * a) * ((n : ℝ) * b) := hgr
      _ ≤ Real.exp (C_q * fluctSupNorm q * T) *
            (T * (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * (C_T * ‖f‖)) :=
          mul_le_mul hexp hnb (mul_nonneg (Nat.cast_nonneg _) hb_nn) (Real.exp_pos _).le
      _ = K_gr * (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) := by
          dsimp only [K_gr]; ring
  have hproj : cContNorm pbar (meanCoeff q)
      (toEnergyState (by linarith : 0 ≤ m) (u n) - stateFourierInterp M hm_w 0 (u n)) ≤
      (C_I * π * (2 * C_T * ‖f‖)) * (gridStep M) ^ (m - 1) := by
    have hstep_pow : (gridStep M) ^ m ≤ π * (gridStep M) ^ (m - 1) := by
      have h1 : (gridStep M) ^ m = (gridStep M) ^ (1 : ℝ) * (gridStep M) ^ (m - 1) := by
        rw [← Real.rpow_add (gridStep_pos M)]; ring_nf
      rw [h1, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (gridStep_le_pi M) hpow_nn
    have hun := hu_bd n le_rfl
    have hu_sum : ‖(u n).1‖ + ‖(u n).2‖ ≤ 2 * (C_T * ‖f‖) := by
      linarith [norm_fst_le (u n), norm_snd_le (u n)]
    calc cContNorm pbar (meanCoeff q) (toEnergyState (by linarith : 0 ≤ m) (u n) -
            stateFourierInterp M hm_w 0 (u n))
        ≤ C_I * (gridStep M) ^ m * (‖(u n).1‖ + ‖(u n).2‖) := hinterp M (u n)
      _ ≤ C_I * (π * (gridStep M) ^ (m - 1)) * (2 * (C_T * ‖f‖)) := by gcongr
      _ = (C_I * π * (2 * C_T * ‖f‖)) * (gridStep M) ^ (m - 1) := by ring
  have hfull : toEnergyState (by linarith : 0 ≤ m) (u n) -
      kssWaveApprox (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w 0 n f =
      (toEnergyState (by linarith : 0 ≤ m) (u n) - stateFourierInterp M hm_w 0 (u n)) +
        (stateFourierInterp M hm_w 0 (u n) -
          kssWaveApprox (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w 0 n f) := by abel
  rw [show waveGroup pbar q hpbar hq_pos m ((n : ℝ) * dt) f = u n from rfl, hfull]
  calc cContNorm pbar (meanCoeff q) (_ + _)
      ≤ cContNorm pbar (meanCoeff q) (toEnergyState (by linarith : 0 ≤ m) (u n) -
          stateFourierInterp M hm_w 0 (u n)) + E n :=
        cContNorm_add_le hpbar.le hq_pos.le _ _
    _ ≤ (C_I * π * (2 * C_T * ‖f‖)) * (gridStep M) ^ (m - 1) +
          K_gr * (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) := add_le_add hproj hEn
    _ = Cₜ * dt ^ 2 + Cₓ * (gridStep M) ^ (m - 1) := by dsimp only [Cₜ, Cₓ]; ring

end Convergence

/-! ### 2. Non-Vacuous Benchmark Witness and Scalar-MVT Erratum Counterexample -/

section BenchmarkAndErrata

private lemma fourier_re_eq (k : ℤ) (x : AddCircle (2 * π)) :
    ((fourier (T := 2 * π) k x).re : ℂ) =
      (1 / 2 : ℂ) * (fourier (T := 2 * π) k x + fourier (T := 2 * π) (-k) x) := by
  rw [fourier_neg, starRingEnd_apply]
  apply Complex.ext
  · simp [Complex.conj_re]; ring
  · simp [Complex.conj_im]

private lemma fourier_im_eq (k : ℤ) (x : AddCircle (2 * π)) :
    ((fourier (T := 2 * π) k x).im : ℂ) =
      (-(1 / 2 : ℂ) * Complex.I) * (fourier (T := 2 * π) k x - fourier (T := 2 * π) (-k) x) := by
  rw [fourier_neg, starRingEnd_apply]
  apply Complex.ext
  · simp [Complex.conj_im]; ring
  · simp [Complex.conj_re]

private lemma fourierCoeff_fourier_eq (n k : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) n x : ℂ)) k =
      if k = n then 1 else 0 := by
  simpa only [Pi.single_apply] using congr_fun (fourierCoeff_fourier (T := 2 * π) n) k

private lemma fourierCoeff_const_eq (c : ℂ) (k : ℤ) :
    fourierCoeff (fun _ : AddCircle (2 * π) ↦ c) k = if k = 0 then c else 0 := by
  simpa only [Pi.single_apply] using congr_fun (fourierCoeff_const (T := 2 * π) c) k

private lemma fourierCoeff_add_cont {f g : AddCircle (2 * π) → ℂ}
    (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fourierCoeff (fun x ↦ f x + g x) k = fourierCoeff f k + fourierCoeff g k :=
  congr_fun (fourierCoeff.add
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) k

private lemma fourierCoeff_sub_cont {f g : AddCircle (2 * π) → ℂ}
    (hf : Continuous f) (hg : Continuous g) (k : ℤ) :
    fourierCoeff (fun x ↦ f x - g x) k = fourierCoeff f k - fourierCoeff g k := by
  have hg' : Continuous (fun x ↦ (-1 : ℂ) * g x) := continuous_const.mul hg
  have hsub : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℂ) * g x := by
    ext x; simp [sub_eq_add_neg]
  rw [hsub, fourierCoeff_add_cont hf hg', fourierCoeff.const_mul g (-1) k]
  ring

/-- Benchmark constant leading coefficient $p(x) = 1$. -/
def exampleP : AddCircle (2 * π) → ℝ := fun _ ↦ 1

/-- Benchmark bandlimited potential
$q(x) = 1 + \frac{1}{2}\sin x + \frac{1}{4}\cos 2x + \frac{1}{8}\sin 3x$. -/
def exampleQ (x : AddCircle (2 * π)) : ℝ :=
  1 + (1 / 2 : ℝ) * (fourier (T := 2 * π) 1 x).im +
    (1 / 4 : ℝ) * (fourier (T := 2 * π) 2 x).re +
    (1 / 8 : ℝ) * (fourier (T := 2 * π) 3 x).im

/-- Non-trivial smooth initial state $(e^{ix}, e^{-ix}) \in H_p^5 \times H_p^4$. -/
def exampleInitState : WaveState 4 :=
  (CircleSobolev.single 1 1, CircleSobolev.single (-1) 1)

private lemma exampleQ_ofReal_eq :
    (fun x : AddCircle (2 * π) ↦ (exampleQ x : ℂ)) = fun x ↦
      1 + (-(1 / 4 : ℂ) * Complex.I) * (fourier (T := 2 * π) 1 x - fourier (T := 2 * π) (-1) x) +
        (1 / 8 : ℂ) * (fourier (T := 2 * π) 2 x + fourier (T := 2 * π) (-2) x) +
        (-(1 / 16 : ℂ) * Complex.I) *
          (fourier (T := 2 * π) 3 x - fourier (T := 2 * π) (-3) x) := by
  ext x; simp only [exampleQ, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
  rw [fourier_im_eq 1 x, fourier_re_eq 2 x, fourier_im_eq 3 x]
  push_cast; ring

private lemma exampleQ_fourierCoeff (k : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * π) ↦ (exampleQ x : ℂ)) k =
      (if k = 0 then 1 else 0) +
        (-(1 / 4 : ℂ) * Complex.I) * ((if k = 1 then 1 else 0) - (if k = -1 then 1 else 0)) +
        (1 / 8 : ℂ) * ((if k = 2 then 1 else 0) + (if k = -2 then 1 else 0)) +
        (-(1 / 16 : ℂ) * Complex.I) * ((if k = 3 then 1 else 0) - (if k = -3 then 1 else 0)) := by
  rw [exampleQ_ofReal_eq]
  have hcF : ∀ n : ℤ, Continuous (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) n x : ℂ)) :=
    fun n ↦ (fourier n).continuous
  change fourierCoeff _ k = _
  rw [fourierCoeff_add_cont ?_ ?_, fourierCoeff_add_cont ?_ ?_, fourierCoeff_add_cont ?_ ?_,
    fourierCoeff.const_mul _ _ k, fourierCoeff.const_mul _ _ k, fourierCoeff.const_mul _ _ k,
    fourierCoeff_sub_cont (hcF 1) (hcF (-1)),
    fourierCoeff_add_cont (hcF 2) (hcF (-2)),
    fourierCoeff_sub_cont (hcF 3) (hcF (-3))]
  · simp only [fourierCoeff_fourier_eq, fourierCoeff_const_eq]
  all_goals exact (by fun_prop)

/-- Non-vacuity witness: the benchmark problem (`exampleP = 1`, `exampleQ`,
`exampleInitState`) simultaneously satisfies all hypotheses of `thm33`, `corstab`, `thmconsist`,
and `thmconv`, with strictly positive potential `∀ x, 0 < exampleQ x` and nonzero initial
state. -/
theorem benchmark_witness_satisfies_hypotheses :
    Continuous exampleP ∧ Continuous exampleQ ∧
      meanCoeff exampleP = 1 ∧ meanCoeff exampleQ = 1 ∧
      0 < meanCoeff exampleP ∧ 0 < meanCoeff exampleQ ∧
      IsBandLimited 3 exampleP ∧ IsBandLimited 3 exampleQ ∧
      (∀ x, 0 < exampleQ x) ∧ exampleInitState ≠ 0 := by
  have hcF : ∀ n : ℤ, Continuous (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) n x : ℂ)) :=
    fun n ↦ (fourier n).continuous
  have hq_cont : Continuous exampleQ :=
    ((continuous_const.add (continuous_const.mul (Complex.continuous_im.comp (hcF 1)))).add
      (continuous_const.mul (Complex.continuous_re.comp (hcF 2)))).add
      (continuous_const.mul (Complex.continuous_im.comp (hcF 3)))
  have hmeanP : meanCoeff exampleP = 1 := meanCoeff_const 1
  have hmeanQ : meanCoeff exampleQ = 1 := by
    rw [meanCoeff_def, exampleQ_fourierCoeff]; simp
  have hblQ : IsBandLimited 3 exampleQ := by
    rw [isBandLimited_def]; intro ω hω
    rw [exampleQ_fourierCoeff]
    rcases lt_abs.mp hω with h | h
    · have hne0 : ω ≠ 0 := by omega
      have hne1 : ω ≠ 1 := by omega
      have hnem1 : ω ≠ -1 := by omega
      have hne2 : ω ≠ 2 := by omega
      have hnem2 : ω ≠ -2 := by omega
      have hne3 : ω ≠ 3 := by omega
      have hnem3 : ω ≠ -3 := by omega
      simp [hne0, hne1, hnem1, hne2, hnem2, hne3, hnem3]
    · have hne0 : ω ≠ 0 := by omega
      have hne1 : ω ≠ 1 := by omega
      have hnem1 : ω ≠ -1 := by omega
      have hne2 : ω ≠ 2 := by omega
      have hnem2 : ω ≠ -2 := by omega
      have hne3 : ω ≠ 3 := by omega
      have hnem3 : ω ≠ -3 := by omega
      simp [hne0, hne1, hnem1, hne2, hnem2, hne3, hnem3]
  have hq_pos : ∀ x, 0 < exampleQ x := fun x ↦ by
    have hle : ∀ n : ℤ, |(fourier (T := 2 * π) n x).re| ≤ 1 ∧
        |(fourier (T := 2 * π) n x).im| ≤ 1 := fun n ↦
      ⟨(Complex.abs_re_le_norm _).trans_eq (by simp),
        (Complex.abs_im_le_norm _).trans_eq (by simp)⟩
    have h1 := (abs_le.mp (hle 1).2).1
    have h2 := (abs_le.mp (hle 2).1).1
    have h3 := (abs_le.mp (hle 3).2).1
    dsimp only [exampleQ]; linarith
  have hne0 : exampleInitState ≠ 0 := fun h ↦ by
    have := congr_arg (fun w : WaveState 4 ↦ w.1.coeff 1) h
    simp [exampleInitState, CircleSobolev.coeff_single] at this
  refine ⟨continuous_const, hq_cont, hmeanP, hmeanQ, by linarith, by linarith,
    isBandLimited_const 3 1, hblQ, hq_pos, hne0⟩

/-- Bandlimited positive potential $q(x) = 2 + \cos x$ for the $M = 1$ ($N = 2$)
counterexample. -/
def erratumQ (x : AddCircle (2 * π)) : ℝ := 2 + (fourier (T := 2 * π) 1 x).re

private lemma erratumQ_eq_real (x : ℝ) : erratumQ (x : AddCircle (2 * π)) = 2 + Real.cos x := by
  rw [erratumQ, fourier_coe_apply]
  congr 1
  rw [show 2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / ((2 * π : ℝ) : ℂ) =
    ((x : ℂ) * Complex.I) by
      have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp [hpi]]
  exact Complex.exp_ofReal_mul_I_re x

private lemma dftModeMatrix_one :
    dftModeMatrix 1 = ((Real.sqrt 2 : ℂ)⁻¹) • !![(1 : ℂ), 1; 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [dftModeMatrix_apply, waveFreq_def]
  · simp [dftModeMatrix_apply, waveFreq_def]
  · simp [dftModeMatrix_apply, waveFreq_def]
  · simp only [dftModeMatrix_apply, gridSize_eq, waveFreq_def, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val']
    norm_num
    rw [show -(2 * (π : ℂ) * Complex.I) / 2 = -((π : ℂ) * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    simp

private lemma discWaveOpFourier_erratum :
    discWaveOpFourier (fun _ ↦ 1) erratumQ 1 = !![(2 : ℂ), 1; 1, 3] := by
  have hU := dftModeMatrix_one
  have hUh : (dftModeMatrix 1)ᴴ = ((Real.sqrt 2 : ℂ)⁻¹) • !![(1 : ℂ), 1; 1, -1] := by
    rw [hU, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hx0 : erratumQ (gridPoint 1 0) = 3 := by
    rw [gridPoint_def]; simp only [Fin.val_zero, Nat.cast_zero, zero_mul]
    rw [erratumQ_eq_real 0, Real.cos_zero]; norm_num
  have hx1 : erratumQ (gridPoint 1 1) = 1 := by
    have hpt : gridPoint 1 1 = (π : AddCircle (2 * π)) := by
      simp [gridPoint_def, gridStep_def]
    rw [hpt, erratumQ_eq_real π, Real.cos_pi]; norm_num
  have hQ : diagGridMatrix erratumQ 1 = !![(3 : ℂ), 0; 0, 1] := by
    rw [diagGridMatrix_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hx0, hx1]
  have hP : diagGridMatrix (fun _ : AddCircle (2 * π) ↦ (1 : ℝ)) 1 =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [diagGridMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD : derivMatrix 1 = (Complex.I / 2) • !![(1 : ℂ), -1; -1, 1] := by
    rw [derivMatrix_def, hUh, hU]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hdiag : diagonal (fun i : Fin 2 ↦ Complex.I * (waveFreq 1 i : ℂ)) =
        !![(0 : ℂ), 0; 0, Complex.I] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [waveFreq_def]
    rw [hdiag]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp; ring
  have hD_adj :
      (derivMatrix 1)ᴴ * derivMatrix 1 = (1 / 2 : ℂ) • !![(1 : ℂ), -1; -1, 1] := by
    rw [derivMatrix_conjTranspose, Matrix.neg_mul, hD, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← neg_smul,
      show -(Complex.I / 2 * (Complex.I / 2)) = (1 / 4 : ℂ) by
        rw [div_mul_div_comm, Complex.I_mul_I]; ring]
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp; ring
  have hL : discWaveOp (fun _ ↦ 1) erratumQ 1 =
      (1 / 2 : ℂ) • !![(1 : ℂ), -1; -1, 1] + !![(3 : ℂ), 0; 0, 1] := by
    rw [discWaveOp_def, hP, Matrix.mul_one, hD_adj, hQ]
  rw [discWaveOpFourier_def, hL, hUh, hU]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp; ring

/-- **Counterexample to a scalar single-point mean-value remainder for matrix functional calculus**:
for $M = 1$ ($N = 2$), $p \equiv 1$, $q(x) = 2 + \cos x$ (`erratumQ`), $\Delta t = 3$, and Fourier
data $\hat{v} = (3, -1)$, the discrete operator $L_2$ is Hermitian positive definite and
$\hat{e}_0^H L_2 (L_2 - l_{2,0} I) v = 0$ vanishes identically, yet the matrix
functional-calculus remainder $\hat{e}_0^H (f_{11}(L_2) - P_{1,0}(L_2)) v$ is nonzero. -/
theorem matrix_mvt_erratum_counterexample :
    let L₂ := discWaveOp (fun _ ↦ 1) erratumQ 1
    let l₀ := kssNode 1 (meanCoeff erratumQ) (waveFreq 1 0)
    let f := kssFun11 3
    let v : Fin (gridSize 1) → ℂ := (dftModeMatrix 1)ᴴ *ᵥ ![(3 : ℂ), -1]
    L₂.IsHermitian ∧ L₂.PosDef ∧
      (dftModeMatrix 1 *ᵥ ((L₂ * (L₂ - (l₀ : ℂ) • 1)) *ᵥ v)) 0 = 0 ∧
      (dftModeMatrix 1 *ᵥ ((cfc f L₂ -
        ((f 0 : ℂ) • 1 + (kssSlope f l₀ : ℂ) • L₂)) *ᵥ v)) 0 ≠ 0 := by
  have hmean : meanCoeff erratumQ = 2 := by
    rw [meanCoeff_def]
    have heq : (fun x : AddCircle (2 * π) ↦ (erratumQ x : ℂ)) = fun x ↦
        (2 : ℂ) + (1 / 2 : ℂ) * (fourier (T := 2 * π) 1 x + fourier (T := 2 * π) (-1) x) := by
      ext x
      simp only [erratumQ, Complex.ofReal_add, Complex.ofReal_ofNat]
      rw [fourier_re_eq 1 x]
    have hcF : ∀ n : ℤ,
        Continuous (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) n x : ℂ)) :=
      fun n ↦ (fourier n).continuous
    have hfc : fourierCoeff (fun x : AddCircle (2 * π) ↦ (erratumQ x : ℂ)) 0 = 2 := by
      rw [heq, fourierCoeff_add_cont ?_ ?_, fourierCoeff_const_eq,
        fourierCoeff.const_mul _ _ 0, fourierCoeff_add_cont (hcF 1) (hcF (-1))]
      · simp only [fourierCoeff_fourier_eq]; norm_num
      all_goals exact (by fun_prop)
    rw [hfc]; simp
  set L₂ := discWaveOp (fun _ ↦ 1) erratumQ 1
  set Lhat2 := discWaveOpFourier (fun _ ↦ 1) erratumQ 1
  set l₀ := kssNode 1 (meanCoeff erratumQ) (waveFreq 1 0)
  have hl₀ : l₀ = 2 := by simp [l₀, hmean, waveFreq_def]
  have hL₂_herm : L₂.IsHermitian := discWaveOp_isHermitian _ _ 1
  have hLhat2_eq : Lhat2 = !![(2 : ℂ), 1; 1, 3] := discWaveOpFourier_erratum
  have hLhat2_pos : Lhat2.PosDef := by
    have hsplit : Lhat2 = (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (!![(1 : ℂ), 1; 0, 0])ᴴ * (!![(1 : ℂ), 1; 0, 0]) +
        diagonal ![0, (1 : ℂ)] := by
      rw [hLhat2_eq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    rw [hsplit]
    exact (Matrix.PosDef.one.add_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self _)).add_posSemidef
      (Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp)
  have hL₂_pos : L₂.PosDef := by
    have hconj : L₂ = (dftModeMatrix 1)ᴴ * Lhat2 * dftModeMatrix 1 := by
      rw [show Lhat2 = dftModeMatrix 1 * L₂ * (dftModeMatrix 1)ᴴ from
        discWaveOpFourier_def _ _ _]
      simp only [Matrix.mul_assoc, dftModeMatrix_conjTranspose_mul_self, Matrix.mul_one]
      rw [← Matrix.mul_assoc, dftModeMatrix_conjTranspose_mul_self, Matrix.one_mul]
    have hunj : Function.Injective (dftModeMatrix 1).mulVec := fun x y hxy ↦ by
      have hx := congr_arg ((dftModeMatrix 1)ᴴ).mulVec hxy
      simpa [Matrix.mulVec_mulVec, dftModeMatrix_conjTranspose_mul_self] using hx
    rw [hconj]
    exact hLhat2_pos.conjTranspose_mul_mul_same hunj
  have hLhat2_herm : Lhat2.IsHermitian := hLhat2_pos.isHermitian
  have hv_hat : dftModeMatrix 1 *ᵥ ((dftModeMatrix 1)ᴴ *ᵥ ![(3 : ℂ), -1]) = ![(3 : ℂ), -1] := by
    rw [Matrix.mulVec_mulVec, dftModeMatrix_mul_conjTranspose, Matrix.one_mulVec]
  have hcomm : Lhat2 * dftModeMatrix 1 = dftModeMatrix 1 * L₂ := by
    rw [show Lhat2 = dftModeMatrix 1 * L₂ * (dftModeMatrix 1)ᴴ from
      discWaveOpFourier_def _ _ _, Matrix.mul_assoc,
      dftModeMatrix_conjTranspose_mul_self, Matrix.mul_one]
  have sum2 : ∀ g : Fin (gridSize 1) → ℂ, ∑ x : Fin (gridSize 1), g x = g 0 + g 1 :=
    fun g ↦ Fin.sum_univ_two g
  have hvanish : (dftModeMatrix 1 *ᵥ ((L₂ * (L₂ - (l₀ : ℂ) • 1)) *ᵥ
      ((dftModeMatrix 1)ᴴ *ᵥ ![(3 : ℂ), -1]))) 0 = 0 := by
    have hmul : dftModeMatrix 1 * (L₂ * (L₂ - (l₀ : ℂ) • 1)) =
        (Lhat2 * (Lhat2 - (l₀ : ℂ) • 1)) * dftModeMatrix 1 := by
      calc dftModeMatrix 1 * (L₂ * (L₂ - (l₀ : ℂ) • 1))
          = (dftModeMatrix 1 * L₂) * (L₂ - (l₀ : ℂ) • 1) := by rw [Matrix.mul_assoc]
        _ = (Lhat2 * dftModeMatrix 1) * (L₂ - (l₀ : ℂ) • 1) := by rw [hcomm]
        _ = Lhat2 * (dftModeMatrix 1 * L₂ - (l₀ : ℂ) • dftModeMatrix 1) := by
            rw [Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
        _ = Lhat2 * (Lhat2 * dftModeMatrix 1 - (l₀ : ℂ) • ((1 : Matrix _ _ ℂ) *
              dftModeMatrix 1)) := by rw [hcomm, Matrix.one_mul]
        _ = (Lhat2 * (Lhat2 - (l₀ : ℂ) • 1)) * dftModeMatrix 1 := by
            rw [← Matrix.smul_mul, ← Matrix.sub_mul, Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec, hv_hat, hl₀, hLhat2_eq]
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, sum2]
  set s5 := Real.sqrt 5
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set φp : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, ((1 + s5) / 2 : ℂ)]
  set φm : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, ((1 - s5) / 2 : ℂ)]
  set lamP : ℝ := (5 + s5) / 2
  set lamM : ℝ := (5 - s5) / 2
  set cp : ℂ := ((3 - s5) / 2 : ℂ)
  set cm : ℂ := ((3 + s5) / 2 : ℂ)
  have heigP : Lhat2.toEuclideanLin φp = (lamP : ℂ) • φp := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · change (Lhat2 *ᵥ φp.ofLp) (0 : Fin (gridSize 1)) = _; rw [hLhat2_eq]
      simp [φp, lamP, Matrix.mulVec, dotProduct, sum2]; ring
    · change (Lhat2 *ᵥ φp.ofLp) (1 : Fin (gridSize 1)) = _; rw [hLhat2_eq]
      simp [φp, lamP, Matrix.mulVec, dotProduct, sum2]
      have hsq : (s5 : ℂ) ^ 2 = 5 := by exact_mod_cast hs5_sq
      linear_combination -hsq / 4
  have heigM : Lhat2.toEuclideanLin φm = (lamM : ℂ) • φm := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · change (Lhat2 *ᵥ φm.ofLp) (0 : Fin (gridSize 1)) = _; rw [hLhat2_eq]
      simp [φm, lamM, Matrix.mulVec, dotProduct, sum2]; ring
    · change (Lhat2 *ᵥ φm.ofLp) (1 : Fin (gridSize 1)) = _; rw [hLhat2_eq]
      simp [φm, lamM, Matrix.mulVec, dotProduct, sum2]
      have hsq : (s5 : ℂ) ^ 2 = 5 := by exact_mod_cast hs5_sq
      linear_combination -hsq / 4
  have hdecomp : WithLp.toLp 2 ![(3 : ℂ), -1] = cp • φp + cm • φm := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · simp [φp, φm, cp, cm]; ring
    · change (![(3 : ℂ), -1] : Fin 2 → ℂ) 1 = (cp • φp + cm • φm).ofLp 1
      simp [φp, φm, cp, cm]
      have hsq : (s5 : ℂ) ^ 2 = 5 := by exact_mod_cast hs5_sq
      linear_combination hsq / 2
  have hcfc_eval : (dftModeMatrix 1 *ᵥ (cfc (kssFun11 3) L₂ *ᵥ
      ((dftModeMatrix 1)ᴴ *ᵥ ![(3 : ℂ), -1]))) 0 =
      cp * (kssFun11 3 lamP : ℂ) + cm * (kssFun11 3 lamM : ℂ) := by
    have hcfc_conj := hLhat2_herm.cfc_mul_eq_mul_cfc hL₂_herm hcomm (kssFun11 3)
    rw [Matrix.mulVec_mulVec, ← hcfc_conj, ← Matrix.mulVec_mulVec, hv_hat]
    change Matrix.toEuclideanLin (cfc (kssFun11 3) Lhat2)
      (WithLp.toLp 2 ![(3 : ℂ), -1]) 0 = _
    rw [hdecomp, map_add, map_smul, map_smul,
      hLhat2_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul (kssFun11 3) heigP,
      hLhat2_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul (kssFun11 3) heigM]
    simp [φp, φm, lamP, lamM]; rfl
  have hp1_eval : (dftModeMatrix 1 *ᵥ (((kssFun11 3 0 : ℂ) • 1 +
      (kssSlope (kssFun11 3) l₀ : ℂ) • L₂) *ᵥ ((dftModeMatrix 1)ᴴ *ᵥ ![(3 : ℂ), -1]))) 0 =
      (((1 / 2 : ℝ) + (5 / 2 : ℝ) * Real.cos (Real.sqrt 2 * 3) : ℝ) : ℂ) := by
    have hp1_conj : dftModeMatrix 1 * ((kssFun11 3 0 : ℂ) • 1 +
          (kssSlope (kssFun11 3) l₀ : ℂ) • L₂) =
        ((kssFun11 3 0 : ℂ) • 1 + (kssSlope (kssFun11 3) l₀ : ℂ) • Lhat2) *
          dftModeMatrix 1 := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
    rw [Matrix.mulVec_mulVec, hp1_conj, ← Matrix.mulVec_mulVec, hv_hat, hl₀, hLhat2_eq]
    rw [kssFun11_zero, kssSlope_def, kssFun11_zero, kssFun11_of_nonneg (by norm_num)]
    simp [Matrix.mulVec, dotProduct, sum2]
    ring
  have hs5_lo : (2.23 : ℝ) < s5 := by nlinarith [Real.sqrt_nonneg 5, hs5_sq]
  have hs5_hi : s5 < (2.24 : ℝ) := by nlinarith [Real.sqrt_nonneg 5, hs5_sq]
  have hlamP_nn : 0 ≤ lamP := by dsimp [lamP]; linarith
  have hlamM_nn : 0 ≤ lamM := by dsimp [lamM]; linarith
  have hlamM_lo : (1.38 : ℝ) < lamM := by dsimp [lamM]; linarith
  have hlamM_hi : lamM < (1.385 : ℝ) := by dsimp [lamM]; linarith
  have hsqrt_M : (3.51 : ℝ) < Real.sqrt lamM * 3 ∧ Real.sqrt lamM * 3 < (3.54 : ℝ) := by
    have hsm_nn : 0 ≤ Real.sqrt lamM := Real.sqrt_nonneg _
    have hsm_sq : Real.sqrt lamM ^ 2 = lamM := Real.sq_sqrt hlamM_nn
    refine ⟨by nlinarith, by nlinarith⟩
  have hy_bd : (0.36 : ℝ) < Real.sqrt lamM * 3 - π ∧ Real.sqrt lamM * 3 - π < (0.40 : ℝ) := by
    have := Real.pi_gt_d4; have := Real.pi_lt_d4; refine ⟨by linarith, by linarith⟩
  have hcos_M : Real.cos (Real.sqrt lamM * 3) ≤ -0.92 := by
    set y := Real.sqrt lamM * 3 - π
    rw [show Real.sqrt lamM * 3 = π + y by ring, Real.cos_add, Real.cos_pi, Real.sin_pi]
    simp only [neg_mul, one_mul, zero_mul, sub_zero]
    have hy2 := abs_cos_sub_one_le_sq y
    have h1 := (abs_le.mp hy2).1
    nlinarith [hy_bd.1, hy_bd.2]
  have hcos_P : Real.cos (Real.sqrt lamP * 3) ≤ 1 := Real.cos_le_one _
  have hLHS_lt : ((3 - s5) / 2) * kssFun11 3 lamP + ((3 + s5) / 2) * kssFun11 3 lamM < -2 := by
    rw [kssFun11_of_nonneg hlamP_nn, kssFun11_of_nonneg hlamM_nn]
    nlinarith
  have hsqrt2 : (4.24 : ℝ) < Real.sqrt 2 * 3 ∧ Real.sqrt 2 * 3 < (4.25 : ℝ) := by
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    refine ⟨by nlinarith, by nlinarith⟩
  have ht_bd : (0 : ℝ) ≤ 3 * π / 2 - Real.sqrt 2 * 3 ∧
      3 * π / 2 - Real.sqrt 2 * 3 < 0.49 := by
    have := Real.pi_gt_d4; have := Real.pi_lt_d4; refine ⟨by linarith, by linarith⟩
  have hcos_2 : -0.49 < Real.cos (Real.sqrt 2 * 3) := by
    set t := 3 * π / 2 - Real.sqrt 2 * 3
    rw [show Real.sqrt 2 * 3 = π + (π / 2 - t) by ring, Real.cos_add, Real.cos_pi, Real.sin_pi,
      Real.cos_pi_div_two_sub]
    simp only [neg_mul, one_mul, zero_mul, sub_zero]
    linarith [Real.sin_le ht_bd.1, ht_bd.2]
  have hRHS_gt : -1 < (1 / 2 : ℝ) + (5 / 2 : ℝ) * Real.cos (Real.sqrt 2 * 3) := by linarith
  refine ⟨hL₂_herm, hL₂_pos, hvanish, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply, hcfc_eval, hp1_eval]
  intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
  dsimp only [cp, cm] at hre
  norm_cast at hre
  linarith

/-- Concrete non-vacuous instantiation of `thmconv` on the benchmark coefficients
`exampleP = 1`, `exampleQ`, and smooth initial state `exampleInitState` on `[0, 10]`. -/
theorem benchmark_thmconv_witness :
    ∃ Cₜ Cₓ : ℝ, 0 ≤ Cₜ ∧ 0 ≤ Cₓ ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ) (n : ℕ),
      0 < dt → (n : ℝ) * dt ≤ 10 →
        cContNorm 1 (meanCoeff exampleQ)
          (toEnergyState (by norm_num : (0 : ℝ) ≤ 4)
              (waveGroup 1 exampleQ zero_lt_one benchmark_witness_satisfies_hypotheses.2.2.2.2.2.1
                4 ((n : ℝ) * dt) exampleInitState) -
            kssWaveApprox exampleP exampleQ 1 (meanCoeff exampleQ) M dt
              (by norm_num : (1 / 2 : ℝ) < 4) 0 n exampleInitState) ≤
          Cₜ * dt ^ 2 + Cₓ * (gridStep M) ^ ((4 : ℝ) - 1) :=
  thmconv 3 zero_lt_one benchmark_witness_satisfies_hypotheses.2.1
    benchmark_witness_satisfies_hypotheses.2.2.2.2.2.1
    benchmark_witness_satisfies_hypotheses.2.2.2.2.2.2.2.1
    le_rfl (by norm_num : (0 : ℝ) < 10) exampleInitState

/-- **Counterexample to using a second-derivative symbol for $D_N$ in
$L_N = -D_N P_N D_N + Q_N$**: defining $D_N^{(2)} = U_N^H \mathrm{diag}(-\omega_j^2) U_N$
yields a fourth-order operator $-D_N^{(2)} P_N D_N^{(2)}$ whose $\omega = 1$ Fourier eigenvalue
for $p \equiv 1$, $q \equiv 0$, $M = 1$ equals $-1 \ne 1 = \bar{p}\omega^2 + \bar{q}$, unlike the
first-derivative matrix `derivMatrix` with eigenvalue $i\omega_j$. -/
theorem derivMatrix_secondOrder_erratum_counterexample :
    let D₂ : Matrix (Fin (gridSize 1)) (Fin (gridSize 1)) ℂ :=
      (dftModeMatrix 1)ᴴ * diagonal (fun i ↦ -((waveFreq 1 i : ℂ) ^ 2)) * dftModeMatrix 1
    let e₁ : Fin (gridSize 1) → ℂ := (dftModeMatrix 1)ᴴ *ᵥ ![(0 : ℂ), 1]
    (dftModeMatrix 1 *ᵥ ((-(D₂ * diagGridMatrix (fun _ ↦ 1) 1 * D₂)) *ᵥ e₁)) 1 = -1 ∧
      (dftModeMatrix 1 *ᵥ (discWaveOp (fun _ ↦ 1) (fun _ ↦ 0) 1 *ᵥ e₁)) 1 = 1 := by
  intro D₂ e₁
  have hP : diagGridMatrix (fun _ : AddCircle (2 * π) ↦ (1 : ℝ)) 1 = 1 := by
    rw [diagGridMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hQ : diagGridMatrix (fun _ : AddCircle (2 * π) ↦ (0 : ℝ)) 1 = 0 := by
    rw [diagGridMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hU : dftModeMatrix 1 * (dftModeMatrix 1)ᴴ = 1 := dftModeMatrix_mul_conjTranspose 1
  have hD2_mul :
      D₂ * D₂ = (dftModeMatrix 1)ᴴ * diagonal (fun i ↦ (waveFreq 1 i : ℂ) ^ 4) *
        dftModeMatrix 1 := by
    dsimp only [D₂]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (dftModeMatrix 1) (dftModeMatrix 1)ᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc _ _ (dftModeMatrix 1), diagonal_mul_diagonal]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [pow_succ]; ring
    · simp [hij]
  have hL_eq :
      discWaveOp (fun _ ↦ 1) (fun _ ↦ 0) 1 =
        (dftModeMatrix 1)ᴴ * diagonal (fun i ↦ (waveFreq 1 i : ℂ) ^ 2) * dftModeMatrix 1 := by
    rw [discWaveOp_eq_neg_mul, hP, hQ, Matrix.mul_one, add_zero, derivMatrix_def]
    simp only [Matrix.mul_assoc]
    have hdiag : -(diagonal fun i : Fin (gridSize 1) ↦
        Complex.I * (waveFreq 1 i : ℂ) * (Complex.I * (waveFreq 1 i : ℂ))) =
        diagonal fun i ↦ (waveFreq 1 i : ℂ) ^ 2 := by
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.neg_apply, diagonal_apply_eq]
        calc -(Complex.I * (waveFreq 1 i : ℂ) * (Complex.I * (waveFreq 1 i : ℂ)))
            = -(Complex.I * Complex.I) * (waveFreq 1 i : ℂ) ^ 2 := by ring
          _ = (waveFreq 1 i : ℂ) ^ 2 := by simp [Complex.I_mul_I]
      · simp [hij]
    rw [← Matrix.mul_assoc (dftModeMatrix 1) (dftModeMatrix 1)ᴴ, hU, Matrix.one_mul,
      ← Matrix.mul_assoc _ _ (dftModeMatrix 1), diagonal_mul_diagonal,
      ← Matrix.mul_neg, ← Matrix.neg_mul, hdiag, ← Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [hP, Matrix.mul_one, hD2_mul, Matrix.neg_mulVec, Matrix.mulVec_neg, Pi.neg_apply]
    dsimp only [e₁]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    rw [hU, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mulVec_diagonal]
    simp [waveFreq_def]
  · rw [hL_eq]
    dsimp only [e₁]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    rw [hU, Matrix.mul_one, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mulVec_diagonal]
    simp [waveFreq_def]

/-- **Counterexample showing $q \ge 0$ alone fails positive definiteness of $L$ and $C_N$**: for
$p \equiv 1 > 0$ and $q \equiv 0 \ge 0$ (continuous, bandlimited), $l_{2,0} = 0$, $C_N$ is
singular (`¬ PosDef`) for every $M \ge 1$, and `cContNorm` vanishes on the nonzero constant
state `(CircleSobolev.single 0 1, 0)`. -/
theorem zero_potential_singular_counterexample :
    let p : AddCircle (2 * π) → ℝ := fun _ ↦ 1
    let q : AddCircle (2 * π) → ℝ := fun _ ↦ 0
    (∀ x, 0 < p x) ∧ Continuous p ∧ Continuous q ∧ (∀ x, 0 ≤ q x) ∧ IsBandLimited 0 q ∧
      kssNode 1 (meanCoeff q) 0 = 0 ∧
      (∀ (M : ℕ) [NeZero M], ¬ (constWaveOp 1 (meanCoeff q) M).PosDef) ∧
      ∃ w : WaveState 0, w ≠ 0 ∧ cContNorm 1 (meanCoeff q) w = 0 := by
  intro p q
  have hmq : meanCoeff q = 0 := meanCoeff_const 0
  have hblq : IsBandLimited 0 q := isBandLimited_const 0 0
  have hsing : ∀ (M : ℕ) [NeZero M], ¬ (constWaveOp 1 (meanCoeff q) M).PosDef := by
    intro M _ hpos
    have hM1 : (1 : ℤ) ≤ (M : ℤ) := by exact_mod_cast NeZero.pos M
    let i₀ : Fin (gridSize M) := (waveFreqEquiv M).symm
      ⟨0, mem_freqWindow.mpr ⟨by omega, by omega⟩⟩
    have hi₀ : waveFreq M i₀ = 0 := waveFreq_waveFreqEquiv_symm M _
    let v : Fin (gridSize M) → ℂ := (dftModeMatrix M)ᴴ *ᵥ Pi.single i₀ 1
    have hv_hat : dftModeMatrix M *ᵥ v = Pi.single i₀ 1 := by
      dsimp only [v]; rw [Matrix.mulVec_mulVec, dftModeMatrix_mul_conjTranspose, Matrix.one_mulVec]
    have hv : v ≠ 0 := fun hv0 ↦ by
      have h1 := congr_fun hv_hat i₀
      simp [hv0] at h1
    have hCv : constWaveOp 1 (meanCoeff q) M *ᵥ v = 0 := by
      have hdiag : constWaveDiag 1 0 M *ᵥ Pi.single i₀ (1 : ℂ) = 0 := by
        ext j
        rw [constWaveDiag_def, Matrix.mulVec_diagonal]
        by_cases hj : j = i₀
        · subst hj; simp [hi₀]
        · simp [hj]
      calc constWaveOp 1 (meanCoeff q) M *ᵥ v
          = (dftModeMatrix M)ᴴ *ᵥ (constWaveDiag 1 0 M *ᵥ (dftModeMatrix M *ᵥ v)) := by
            rw [constWaveOp_def, hmq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (dftModeMatrix M)ᴴ *ᵥ (constWaveDiag 1 0 M *ᵥ Pi.single i₀ 1) := by rw [hv_hat]
        _ = 0 := by rw [hdiag, Matrix.mulVec_zero]
    have hdot := hpos.dotProduct_mulVec_pos hv
    rw [hCv, dotProduct_zero] at hdot
    exact lt_irrefl 0 hdot
  let w₀ : WaveState 0 := (CircleSobolev.single 0 1, 0)
  have hw₀ : w₀ ≠ 0 := fun h ↦ by
    have h1 := congr_arg (fun z : WaveState 0 ↦ z.1.coeff 0) h
    simp [w₀, CircleSobolev.coeff_single] at h1
  have hnorm0 : cContNorm 1 (meanCoeff q) w₀ = 0 := by
    rw [cContNorm_def, cContNormSq_eq_tsum, hmq]
    have hz : ∀ k : ℤ, kssNode 1 0 k * ‖w₀.1.coeff k‖ ^ 2 + ‖w₀.2.coeff k‖ ^ 2 = 0 := fun k ↦ by
      simp only [w₀, CircleSobolev.coeff_single, CircleSobolev.coeff_zero, Pi.zero_apply]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    simp [hz]
  exact ⟨fun _ ↦ zero_lt_one, continuous_const, continuous_const, fun _ ↦ le_rfl, hblq,
    by simp [hmq], hsing, w₀, hw₀, hnorm0⟩

/-- **Counterexample to equating physical-space and Fourier-space Gram $\ell^\infty$ row sums**:
for $M = 1$ ($N = 2$), constant $p \equiv 3 > 0$, bandlimited positive potential
$q(x) = 1 + \frac{1}{2}\cos x$, and $\Delta t = \pi$, all standing hypotheses hold, the diagonal
entry $(\hat{G}_{12})_{1,1} = \pi / 4$ is nonzero (showing $k = j$ cannot be omitted from
$\hat{G}_{12}$), every row sum of `gramFourier12` equals $\pi / 2$, yet the first row sum of the
physical-space top-right block of `gramMatrix` equals $3\pi / 4 > \pi / 2$. -/
theorem gramMatrix_vs_gramFourier_counterexample :
    let p : AddCircle (2 * π) → ℝ := fun _ ↦ 3
    let q : AddCircle (2 * π) → ℝ := fun x ↦ 1 + (1 / 2 : ℝ) * (fourier (T := 2 * π) 1 x).re
    Continuous p ∧ Continuous q ∧ 0 < meanCoeff p ∧ 0 < meanCoeff q ∧
      IsBandLimited 1 p ∧ IsBandLimited 1 q ∧ (∀ x, 0 < q x) ∧
      gramFourier12 p q (meanCoeff p) (meanCoeff q) 1 π 1 1 ≠ 0 ∧
      (∀ i : Fin (gridSize 1),
        ∑ k : Fin (gridSize 1),
          ‖gramFourier12 p q (meanCoeff p) (meanCoeff q) 1 π i k‖ = π / 2) ∧
      ∑ k : Fin (gridSize 1),
        ‖gramMatrix p q (meanCoeff p) (meanCoeff q) 1 π (Sum.inl 0) (Sum.inr k)‖ =
          3 * π / 4 ∧
      (π / 2 : ℝ) < 3 * π / 4 := by
  intro p q
  have hcF : ∀ n : ℤ,
      Continuous (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) n x : ℂ)) :=
    fun n ↦ (fourier n).continuous
  have hq_cont : Continuous q :=
    continuous_const.add (continuous_const.mul (Complex.continuous_re.comp (hcF 1)))
  have hq_ofReal : (fun x : AddCircle (2 * π) ↦ (q x : ℂ)) = fun x ↦
      1 + (1 / 4 : ℂ) * (fourier (T := 2 * π) 1 x + fourier (T := 2 * π) (-1) x) := by
    ext x
    simp only [q, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
    rw [fourier_re_eq 1 x]
    push_cast; ring
  have hq_fc : ∀ k : ℤ,
      fourierCoeff (fun x : AddCircle (2 * π) ↦ (q x : ℂ)) k =
        (if k = 0 then 1 else 0) +
          (1 / 4 : ℂ) * ((if k = 1 then 1 else 0) + (if k = -1 then 1 else 0)) := fun k ↦ by
    rw [hq_ofReal]
    rw [fourierCoeff_add_cont ?_ ?_, fourierCoeff_const_eq,
      fourierCoeff.const_mul _ _ k, fourierCoeff_add_cont (hcF 1) (hcF (-1))]
    · simp only [fourierCoeff_fourier_eq]
    all_goals exact (by fun_prop)
  have hmeanP : meanCoeff p = 3 := meanCoeff_const 3
  have hmeanQ : meanCoeff q = 1 := by rw [meanCoeff_def, hq_fc 0]; simp
  have hblQ : IsBandLimited 1 q := by
    rw [isBandLimited_def]; intro ω hω; rw [hq_fc ω]
    rcases lt_abs.mp hω with h | h <;>
    · have h0 : ω ≠ 0 := by omega
      have h1 : ω ≠ 1 := by omega
      have hm1 : ω ≠ -1 := by omega
      simp [h0, h1, hm1]
  have hq_pos : ∀ x, 0 < q x := fun x ↦ by
    have hre : |(fourier (T := 2 * π) 1 x).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (by simp)
    have hlo := (abs_le.mp hre).1
    dsimp only [q]; linarith
  have hq_eq_cos : ∀ x : ℝ, q (x : AddCircle (2 * π)) = 1 + (1 / 2 : ℝ) * Real.cos x := fun x ↦ by
    dsimp only [q]; rw [fourier_coe_apply]
    congr 2
    rw [show 2 * (π : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) / ((2 * π : ℝ) : ℂ) =
        ((x : ℂ) * Complex.I) by
      have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp [hpi]]
    exact Complex.exp_ofReal_mul_I_re x
  have hU : dftModeMatrix 1 = ((Real.sqrt 2 : ℂ)⁻¹) • !![(1 : ℂ), 1; 1, -1] := dftModeMatrix_one
  have hUh : (dftModeMatrix 1)ᴴ = ((Real.sqrt 2 : ℂ)⁻¹) • !![(1 : ℂ), 1; 1, -1] := by
    rw [hU, Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hLhat : discWaveOpFourier p q 1 = !![(1 : ℂ), 1 / 2; 1 / 2, 4] := by
    have hx0 : q (gridPoint 1 0) = 3 / 2 := by
      rw [gridPoint_def]; simp only [Fin.val_zero, Nat.cast_zero, zero_mul]
      rw [hq_eq_cos 0, Real.cos_zero]; norm_num
    have hx1 : q (gridPoint 1 1) = 1 / 2 := by
      have hpt : gridPoint 1 1 = (π : AddCircle (2 * π)) := by
        simp [gridPoint_def, gridStep_def]
      rw [hpt, hq_eq_cos π, Real.cos_pi]; norm_num
    have hQ : diagGridMatrix q 1 = !![(3 / 2 : ℂ), 0; 0, 1 / 2] := by
      rw [diagGridMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [hx0, hx1]
    have hP : diagGridMatrix p 1 = (3 : ℂ) • 1 := by
      rw [diagGridMatrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [p]
    have hD_adj :
        (derivMatrix 1)ᴴ * derivMatrix 1 = (1 / 2 : ℂ) • !![(1 : ℂ), -1; -1, 1] := by
      have hD : derivMatrix 1 = (Complex.I / 2) • !![(1 : ℂ), -1; -1, 1] := by
        rw [derivMatrix_def, hUh, hU]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt (by norm_num)]
        have hdiag : diagonal (fun i : Fin 2 ↦ Complex.I * (waveFreq 1 i : ℂ)) =
            !![(0 : ℂ), 0; 0, Complex.I] := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [waveFreq_def]
        rw [hdiag]; ext i j; fin_cases i <;> fin_cases j <;> · simp; ring
      rw [derivMatrix_conjTranspose, Matrix.neg_mul, hD, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← neg_smul,
        show -(Complex.I / 2 * (Complex.I / 2)) = (1 / 4 : ℂ) by
          rw [div_mul_div_comm, Complex.I_mul_I]; ring]
      ext i j; fin_cases i <;> fin_cases j <;> · simp; ring
    have hL : discWaveOp p q 1 =
        (3 / 2 : ℂ) • !![(1 : ℂ), -1; -1, 1] + !![(3 / 2 : ℂ), 0; 0, 1 / 2] := by
      rw [discWaveOp_def, hP, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        hD_adj, hQ, smul_smul]
      norm_num
    rw [discWaveOpFourier_def, hL, hUh, hU]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    ext i j; fin_cases i <;> fin_cases j <;> · simp; ring
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hfun11 : ∀ i : Fin (gridSize 1),
      kssFun11 π (kssNode 3 1 (waveFreq 1 i)) = if i = 0 then -1 else 1 := fun i ↦ by
    fin_cases i
    · simp [kssNode_def, waveFreq_def]
    · have hk : kssNode 3 1 (waveFreq 1 1) = 4 := by simp [kssNode_def, waveFreq_def]; norm_num
      change kssFun11 π (kssNode 3 1 (waveFreq 1 1)) = _
      rw [hk, kssFun11_of_nonneg (by norm_num), hs4]
      simp [Real.cos_two_pi]
  have hslope11 : ∀ i : Fin (gridSize 1),
      kssSlope (kssFun11 π) (kssNode 3 1 (waveFreq 1 i)) = if i = 0 then -2 else 0 := fun i ↦ by
    rw [kssSlope_def, kssFun11_zero, hfun11 i]
    fin_cases i
    · simp [kssNode_def, waveFreq_def]; norm_num
    · simp [kssNode_def, waveFreq_def]
  have hfun12 : ∀ i : Fin (gridSize 1), kssFun12 π (kssNode 3 1 (waveFreq 1 i)) = 0 := by
    intro i; fin_cases i
    · have hk : kssNode 3 1 (waveFreq 1 0) = 1 := by simp [kssNode_def, waveFreq_def]
      change kssFun12 π (kssNode 3 1 (waveFreq 1 0)) = 0
      rw [hk, kssFun12_of_pos zero_lt_one, Real.sqrt_one, one_mul, Real.sin_pi, zero_div]
    · have hk : kssNode 3 1 (waveFreq 1 1) = 4 := by simp [kssNode_def, waveFreq_def]; norm_num
      change kssFun12 π (kssNode 3 1 (waveFreq 1 1)) = 0
      rw [hk, kssFun12_of_pos (by norm_num), hs4, Real.sin_two_pi, zero_div]
  have hslope12 : ∀ i : Fin (gridSize 1),
      kssSlope (kssFun12 π) (kssNode 3 1 (waveFreq 1 i)) =
        if i = 0 then -π else -π / 4 := fun i ↦ by
    rw [kssSlope_def, kssFun12_zero, hfun12 i]
    fin_cases i
    · simp [kssNode_def, waveFreq_def]
    · simp [kssNode_def, waveFreq_def]; norm_num
  have hfun21 : ∀ i : Fin (gridSize 1), kssFun21 π (kssNode 3 1 (waveFreq 1 i)) = 0 := by
    intro i; rw [kssFun21_def, hfun12 i, mul_zero]
  have hslope21 : ∀ i : Fin (gridSize 1),
      kssSlope (kssFun21 π) (kssNode 3 1 (waveFreq 1 i)) = 0 := by
    intro i; rw [kssSlope_def, kssFun21_zero, hfun21 i, sub_zero, zero_div]
  have hCdiag : constWaveDiag 3 1 1 = !![(1 : ℂ), 0; 0, 4] := by
    rw [constWaveDiag_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [kssNode_def, waveFreq_def]; norm_num
  have hdiff : discWaveOpFourier p q 1 - constWaveDiag 3 1 1 = !![(0 : ℂ), 1 / 2; 1 / 2, 0] := by
    rw [hLhat, hCdiag]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS11 : kssSubBlockFourier p q 3 1 1 (kssFun11 π) = !![(-1 : ℂ), -1; 0, 1] := by
    rw [kssSubBlockFourier_def, hdiff]
    have hd1 : diagonal (fun i : Fin (gridSize 1) ↦
        (kssFun11 π (kssNode 3 1 (waveFreq 1 i)) : ℂ)) = !![(-1 : ℂ), 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hfun11]
    have hm1 : diagonal (fun i : Fin (gridSize 1) ↦
        (kssSlope (kssFun11 π) (kssNode 3 1 (waveFreq 1 i)) : ℂ)) = !![(-2 : ℂ), 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hslope11]
    rw [hd1, hm1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS22 : kssSubBlockFourier p q 3 1 1 (kssFun22 π) = !![(-1 : ℂ), -1; 0, 1] := by
    have h22 : kssFun22 π = kssFun11 π := funext fun x ↦ kssFun22_def π x
    rw [h22, hS11]
  have hS21 : kssSubBlockFourier p q 3 1 1 (kssFun21 π) = 0 := by
    rw [kssSubBlockFourier_def]
    have hd : diagonal (fun i : Fin (gridSize 1) ↦
        (kssFun21 π (kssNode 3 1 (waveFreq 1 i)) : ℂ)) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, hfun21, Complex.ofReal_zero, Matrix.zero_apply]
      · simp [hij]
    have hm : diagonal (fun i : Fin (gridSize 1) ↦
        (kssSlope (kssFun21 π) (kssNode 3 1 (waveFreq 1 i)) : ℂ)) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, hslope21, Complex.ofReal_zero, Matrix.zero_apply]
      · simp [hij]
    rw [hd, hm, Matrix.zero_mul, add_zero]
  have hS12 :
      kssSubBlockFourier p q 3 1 1 (kssFun12 π) = !![(0 : ℂ), -(π : ℂ) / 2; -(π : ℂ) / 8, 0] := by
    rw [kssSubBlockFourier_def, hdiff]
    have hd : diagonal (fun i : Fin (gridSize 1) ↦
        (kssFun12 π (kssNode 3 1 (waveFreq 1 i)) : ℂ)) = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, hfun12, Complex.ofReal_zero, Matrix.zero_apply]
      · simp [hij]
    have hm : diagonal (fun i : Fin (gridSize 1) ↦
        (kssSlope (kssFun12 π) (kssNode 3 1 (waveFreq 1 i)) : ℂ)) =
        !![-(π : ℂ), 0; 0, -(π : ℂ) / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hslope12]
    rw [hd, hm, zero_add]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hG12_hat :
      gramFourier12 p q (meanCoeff p) (meanCoeff q) 1 π =
        !![(0 : ℂ), (π : ℂ) / 2; -(π : ℂ) / 4, (π : ℂ) / 4] := by
    rw [gramFourier12_def, hmeanP, hmeanQ, hS11, hS21, hS12, hS22, hCdiag]
    have hSdiag :
        diagonal (fun i : Fin (gridSize 1) ↦
          ((Real.sqrt (kssNode 3 1 (waveFreq 1 i)))⁻¹ : ℂ)) =
          !![(1 : ℂ), 0; 0, 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [kssNode_def, waveFreq_def]
      norm_num [hs4]
    have hS11h : (!![(-1 : ℂ), -1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
        !![(-1 : ℂ), 0; -1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hSdiag, hS11h, Matrix.conjTranspose_zero, Matrix.zero_mul, add_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  have hG12_phys : ∀ k : Fin (gridSize 1),
      gramMatrix p q (meanCoeff p) (meanCoeff q) 1 π (Sum.inl 0) (Sum.inr k) =
        !![(π : ℂ) / 4, -(π : ℂ) / 2; (π : ℂ) / 4, 0] 0 k := by
    have hconj :
        (dftModeMatrix 1)ᴴ * !![(0 : ℂ), (π : ℂ) / 2; -(π : ℂ) / 4, (π : ℂ) / 4] *
          dftModeMatrix 1 = !![(π : ℂ) / 4, -(π : ℂ) / 2; (π : ℂ) / 4, 0] := by
      rw [hUh, hU]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    intro k
    rw [gramMatrix_eq_conj_gramFourier, gramFourier_eq_fromBlocks p q (by rw [hmeanP]; norm_num)
      (by rw [hmeanQ]; norm_num) 1 π, blockDftModeMatrix_def, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_apply₁₂]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hG12_hat, hconj]
  have hne11 : gramFourier12 p q (meanCoeff p) (meanCoeff q) 1 π 1 1 ≠ 0 := by
    rw [hG12_hat]
    simp [Real.pi_ne_zero]
  have hpi_div2 : ‖(π : ℂ) / 2‖ = π / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have hpi_div4 : ‖(π : ℂ) / 4‖ = π / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have hfourier_rows : ∀ i : Fin (gridSize 1),
      ∑ k : Fin (gridSize 1),
        ‖gramFourier12 p q (meanCoeff p) (meanCoeff q) 1 π i k‖ = π / 2 := fun i ↦ by
    rw [hG12_hat, Fin.sum_univ_two]
    fin_cases i
    · change ‖(0 : ℂ)‖ + ‖(π : ℂ) / 2‖ = π / 2
      rw [norm_zero, zero_add, hpi_div2]
    · change ‖-(π : ℂ) / 4‖ + ‖(π : ℂ) / 4‖ = π / 2
      rw [neg_div, norm_neg, hpi_div4]
      ring
  have hphys_row0 :
      ∑ k : Fin (gridSize 1),
        ‖gramMatrix p q (meanCoeff p) (meanCoeff q) 1 π (Sum.inl 0) (Sum.inr k)‖ =
          3 * π / 4 := by
    rw [Fin.sum_univ_two, hG12_phys 0, hG12_phys 1]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, norm_neg,
      hpi_div4, hpi_div2]
    ring
  exact ⟨continuous_const, hq_cont, by rw [hmeanP]; norm_num, by rw [hmeanQ]; norm_num,
    isBandLimited_const 1 3, hblQ, hq_pos, hne11, hfourier_rows, hphys_row0,
    by linarith [Real.pi_pos]⟩

end BenchmarkAndErrata

end Papers.arxiv_2301_08316
