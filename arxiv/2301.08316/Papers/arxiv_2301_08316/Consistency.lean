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

public import Papers.arxiv_2301_08316.ErrorSplitE1
public import Papers.arxiv_2301_08316.KssBounds

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# KSS Duhamel Formula, $E_2$ Time-Integration Estimate, and Consistency (`thmconsist`)

Exact 1-term Duhamel representation of the two-node block KSS propagator `kssBlockMatrix`, the
$O(\Delta t^3)$ time-integration remainder bound `norm_E2_le`, and the uniform and pointwise
consistency theorems `thmconsist_uniform` and `thmconsist`.

## Main declarations

* `norm_E2_le`: $O(\Delta t^3)$ time-integration error bound between $\exp(\Delta t\,\tilde{L}_N)$
  and the two-node block KSS step $S_N(\Delta t)$.
* `thmconsist_uniform`, `thmconsist`: Theorem 3.5 consistency of order $(2, m - 1)$ in the
  continuous energy norm $C$.

## Source correspondence

Corresponds to Section 3.2 (lines 1035--1058 and 1130--1219, `thmconsist`) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).

## Formalization notes

* The scalar single-point mean-value argument in lines 1160--1170 is bypassed here via the exact
  Fourier-mode Duhamel comparison against $\exp(\Delta t\,\tilde{L}_{N,0})$ and the second-order
  matrix Duhamel identity `exp_smul_discWaveSystem_duhamel2_mulVec`.
-/

public section

noncomputable section

open Complex Matrix Real MeasureTheory Filter Topology
open TauCeti (CircleSobolev)
open TauCeti.CircleSobolev (toContinuousMap inclusion)
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPosConsistency : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Exact KSS Duhamel Formula and $E_2$ Time-Integration Error Bound -/

section DuhamelKssAndE2

private lemma discWaveOp_sub_constWaveOp (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    discWaveOp (fun _ ↦ pbar) q M - constWaveOp pbar (meanCoeff q) M =
      diagGridMatrix (fluctPart q) M := by
  have h := discWaveSystem_eq_add_fluct pbar q M
  ext i j
  have hij := congr_arg (fun A ↦ A (Sum.inr i) (Sum.inl j)) h
  simp only [discWaveSystem_def, freeDiscWaveSystem_def, fluctDiscWaveSystem_def,
    Matrix.add_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply] at hij
  simp only [Matrix.sub_apply]
  linear_combination -hij

private lemma kssSubBlock_constP_eq (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (M : ℕ)
    [NeZero M] (f : ℝ → ℝ) :
    kssSubBlock (fun _ ↦ pbar) q pbar (meanCoeff q) M f =
      (dftModeMatrix M)ᴴ *
          diagonal (fun i ↦ (f (kssNode pbar (meanCoeff q) (waveFreq M i)) : ℂ)) *
          dftModeMatrix M +
        ((dftModeMatrix M)ᴴ *
            diagonal (fun i ↦ (kssSlope f (kssNode pbar (meanCoeff q) (waveFreq M i)) : ℂ)) *
            dftModeMatrix M) *
          diagGridMatrix (fluctPart q) M := by
  rw [kssSubBlock_def, kssSubBlockFourier_def, Matrix.mul_add, Matrix.add_mul]
  congr 1
  have hconst : constWaveDiag pbar (meanCoeff q) M =
      dftModeMatrix M * constWaveOp pbar (meanCoeff q) M * (dftModeMatrix M)ᴴ := by
    rw [constWaveOp_def]
    simp only [Matrix.mul_assoc]
    rw [dftModeMatrix_mul_conjTranspose, Matrix.mul_one, ← Matrix.mul_assoc,
      dftModeMatrix_mul_conjTranspose, Matrix.one_mul]
  rw [discWaveOpFourier_def, hconst, ← Matrix.sub_mul, ← Matrix.mul_sub,
    discWaveOp_sub_constWaveOp]
  simp only [Matrix.mul_assoc, dftModeMatrix_conjTranspose_mul_self, Matrix.mul_one]

private lemma fourierDiag_mulVec_eq_sum {M : ℕ} (d : Fin (gridSize M) → ℂ)
    (v : Fin (gridSize M) → ℂ) :
    WithLp.toLp 2 (((dftModeMatrix M)ᴴ * diagonal d * dftModeMatrix M) *ᵥ v) =
      ∑ i : Fin (gridSize M), d i •
        WithLp.toLp 2 ((dftModeMatrix M)ᴴ *ᵥ Pi.single i ((dftModeMatrix M *ᵥ v) i)) := by
  have hdiag : diagonal d *ᵥ (dftModeMatrix M *ᵥ v) =
      ∑ i : Fin (gridSize M), d i • Pi.single i ((dftModeMatrix M *ᵥ v) i) := by
    ext j; simp [Matrix.mulVec_diagonal, Finset.sum_apply, Pi.single_apply]
  have hmul : ((dftModeMatrix M)ᴴ * diagonal d * dftModeMatrix M) *ᵥ v =
      ∑ i : Fin (gridSize M), d i •
        ((dftModeMatrix M)ᴴ *ᵥ Pi.single i ((dftModeMatrix M *ᵥ v) i)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
  rw [hmul]
  apply WithLp.ofLp_injective 2; ext j; simp [Finset.sum_apply]

private lemma continuous_fourierDiag_mulVec {M : ℕ} (φ : Fin (gridSize M) → ℝ → ℝ)
    (hφ : ∀ i, Continuous (φ i)) (v : Fin (gridSize M) → ℂ) :
    Continuous fun s : ℝ ↦ WithLp.toLp 2
      (((dftModeMatrix M)ᴴ * diagonal (fun i ↦ (φ i s : ℂ)) * dftModeMatrix M) *ᵥ v) := by
  simp_rw [fourierDiag_mulVec_eq_sum]
  exact continuous_finsetSum _ fun i _ ↦
    (Complex.continuous_ofReal.comp (hφ i)).smul continuous_const

private lemma integral_fourierDiag_mulVec {M : ℕ} (φ : Fin (gridSize M) → ℝ → ℝ)
    (hφ : ∀ i, Continuous (φ i)) (v : Fin (gridSize M) → ℂ) (dt : ℝ) :
    ∫ s in (0 : ℝ)..dt, WithLp.toLp 2
        (((dftModeMatrix M)ᴴ * diagonal (fun i ↦ (φ i s : ℂ)) * dftModeMatrix M) *ᵥ v) =
      WithLp.toLp 2 (((dftModeMatrix M)ᴴ *
        diagonal (fun i ↦ ((∫ s in (0 : ℝ)..dt, φ i s : ℝ) : ℂ)) * dftModeMatrix M) *ᵥ v) := by
  simp_rw [fourierDiag_mulVec_eq_sum]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun i s ↦ (φ i s : ℂ) •
        WithLp.toLp 2 ((dftModeMatrix M)ᴴ *ᵥ Pi.single i ((dftModeMatrix M *ᵥ v) i)))
      fun i _ ↦ ((Complex.continuous_ofReal.comp (hφ i)).smul continuous_const).intervalIntegrable
        0 dt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← Complex.ofRealCLM_apply]
  rw [intervalIntegral.integral_smul_const,
    Complex.ofRealCLM.intervalIntegral_comp_comm ((hφ i).intervalIntegrable 0 dt)]

private lemma fromBlocks_mul_fluct_mul_E0 {n : Type*} [Fintype n] [DecidableEq n]
    (K11 K12 K21 K22 Q : Matrix n n ℂ) (s : ℂ) :
    Matrix.fromBlocks K11 K12 K21 K22 * Matrix.fromBlocks 0 0 (-Q) 0 *
        Matrix.fromBlocks 1 (s • 1) 0 1 =
      Matrix.fromBlocks (-(K12 * Q)) (-(s • (K12 * Q))) (-(K22 * Q)) (-(s • (K22 * Q))) := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, _root_.add_zero, _root_.zero_add,
    Matrix.mul_one, Matrix.mul_neg, Matrix.mul_smul, smul_neg]

private lemma inl_add_inr_eq {M : ℕ} (a₁ a₂ b₁ b₂ : EuclideanSpace ℂ (Fin (gridSize M))) :
    inlCLM M a₁ + inlCLM M a₂ + inrCLM M b₁ + inrCLM M b₂ =
      WithLp.toLp 2 (Sum.elim (a₁.ofLp + a₂.ofLp) (b₁.ofLp + b₂.ofLp)) := by
  apply WithLp.ofLp_injective 2; ext a; rcases a with j | j <;>
    simp [inlCLM_apply, inrCLM_apply, add_assoc]

private lemma integral_inl_add_inr_four {M : ℕ} {dt : ℝ}
    {f11 f12 f21 f22 : ℝ → EuclideanSpace ℂ (Fin (gridSize M))}
    (hc11 : Continuous f11) (hc12 : Continuous f12)
    (hc21 : Continuous f21) (hc22 : Continuous f22) :
    ∫ s in (0 : ℝ)..dt, inlCLM M (f11 s) + inlCLM M (f12 s) +
        inrCLM M (f21 s) + inrCLM M (f22 s) =
      inlCLM M (∫ s in (0 : ℝ)..dt, f11 s) + inlCLM M (∫ s in (0 : ℝ)..dt, f12 s) +
        inrCLM M (∫ s in (0 : ℝ)..dt, f21 s) + inrCLM M (∫ s in (0 : ℝ)..dt, f22 s) := by
  have hcomm (T : EuclideanSpace ℂ (Fin (gridSize M)) →L[ℂ]
      EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)))
      {f : ℝ → EuclideanSpace ℂ (Fin (gridSize M))} (hf : Continuous f) :
      ∫ s in (0 : ℝ)..dt, T (f s) = T (∫ s in (0 : ℝ)..dt, f s) :=
    (T.restrictScalars ℝ).intervalIntegral_comp_comm (hf.intervalIntegrable 0 dt)
  have h1 := intervalIntegral.integral_add (μ := volume)
    (f := fun s ↦ inlCLM M (f11 s) + inlCLM M (f12 s) + inrCLM M (f21 s))
    (g := fun s ↦ inrCLM M (f22 s))
    ((((inlCLM M).continuous.comp hc11).add ((inlCLM M).continuous.comp hc12)).add
      ((inrCLM M).continuous.comp hc21) |>.intervalIntegrable 0 dt)
    (((inrCLM M).continuous.comp hc22).intervalIntegrable 0 dt)
  have h2 := intervalIntegral.integral_add (μ := volume)
    (f := fun s ↦ inlCLM M (f11 s) + inlCLM M (f12 s))
    (g := fun s ↦ inrCLM M (f21 s))
    (((inlCLM M).continuous.comp hc11).add ((inlCLM M).continuous.comp hc12)
      |>.intervalIntegrable 0 dt)
    (((inrCLM M).continuous.comp hc21).intervalIntegrable 0 dt)
  have h3 := intervalIntegral.integral_add (μ := volume)
    (f := fun s ↦ inlCLM M (f11 s))
    (g := fun s ↦ inlCLM M (f12 s))
    (((inlCLM M).continuous.comp hc11).intervalIntegrable 0 dt)
    (((inlCLM M).continuous.comp hc12).intervalIntegrable 0 dt)
  change (∫ s in (0 : ℝ)..dt,
      (inlCLM M (f11 s) + inlCLM M (f12 s) + inrCLM M (f21 s)) + inrCLM M (f22 s)) = _
  rw [h1, h2, h3, hcomm (inlCLM M) hc11, hcomm (inlCLM M) hc12, hcomm (inrCLM M) hc21,
    hcomm (inrCLM M) hc22]

private lemma neg_fourierDiag_mul_fluct_mulVec {M : ℕ} (a : Fin (gridSize M) → ℝ)
    (Q : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ) (x : Fin (gridSize M) → ℂ) :
    (-((dftModeMatrix M)ᴴ * diagonal (fun i ↦ (a i : ℂ)) * dftModeMatrix M * Q)) *ᵥ x =
      ((dftModeMatrix M)ᴴ * diagonal (fun i ↦ ((-a i : ℝ) : ℂ)) * dftModeMatrix M) *ᵥ
        (Q *ᵥ x) := by
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec (v := x), ← Matrix.neg_mulVec,
    ← Matrix.neg_mul, ← Matrix.mul_neg]
  congr 3; ext i j; by_cases hij : i = j <;> simp [hij]

private lemma neg_smul_fourierDiag_mul_fluct_mulVec {M : ℕ} (s : ℝ) (a : Fin (gridSize M) → ℝ)
    (Q : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ) (x : Fin (gridSize M) → ℂ) :
    (-((s : ℂ) • ((dftModeMatrix M)ᴴ * diagonal (fun i ↦ (a i : ℂ)) *
        dftModeMatrix M * Q))) *ᵥ x =
      ((dftModeMatrix M)ᴴ * diagonal (fun i ↦ ((-(a i * s) : ℝ) : ℂ)) *
        dftModeMatrix M) *ᵥ (Q *ᵥ x) := by
  rw [Matrix.neg_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec (v := x),
    ← Matrix.smul_mulVec, ← Matrix.neg_mulVec, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.neg_mul, ← Matrix.mul_neg]
  congr 3; ext i j; by_cases hij : i = j <;> simp [hij, mul_comm]

private lemma kss_duhamel_integrand_eq {pbar : ℝ} (hp : 0 ≤ pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_pos : 0 < meanCoeff q) (M : ℕ) (dt s : ℝ)
    (z : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    let A₀ := freeDiscWaveSystem pbar (meanCoeff q) M
    let B := fluctDiscWaveSystem q M
    let E₀ : Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
        (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
      Matrix.fromBlocks 1 ((s : ℂ) • 1) 0 1
    let U := dftModeMatrix M
    let l : Fin (gridSize M) → ℝ := fun i ↦ kssNode pbar (meanCoeff q) (waveFreq M i)
    let w₁ := diagGridMatrix (fluctPart q) M *ᵥ (z.ofLp ∘ Sum.inl)
    let w₂ := diagGridMatrix (fluctPart q) M *ᵥ (z.ofLp ∘ Sum.inr)
    WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B * E₀) *ᵥ z.ofLp) =
      inlCLM M (WithLp.toLp 2
          ((Uᴴ * diagonal (fun i ↦ ((-kssFun12 (dt - s) (l i) : ℝ) : ℂ)) * U) *ᵥ w₁)) +
        inlCLM M (WithLp.toLp 2
          ((Uᴴ * diagonal (fun i ↦ ((-(kssFun12 (dt - s) (l i) * s) : ℝ) : ℂ)) * U) *ᵥ w₂)) +
        inrCLM M (WithLp.toLp 2
          ((Uᴴ * diagonal (fun i ↦ ((-kssFun11 (dt - s) (l i) : ℝ) : ℂ)) * U) *ᵥ w₁)) +
        inrCLM M (WithLp.toLp 2
          ((Uᴴ * diagonal (fun i ↦ ((-(kssFun11 (dt - s) (l i) * s) : ℝ) : ℂ)) * U) *ᵥ w₂)) := by
  intro A₀ B E₀ U l w₁ w₂
  rw [inl_add_inr_eq, ← Complex.ofReal_sub, exp_smul_freeDiscWaveSystem hp hq_pos M (dt - s),
    freeFourierMatrix_def, show B = fluctDiscWaveSystem q M from rfl, fluctDiscWaveSystem_def]
  dsimp only [E₀]
  rw [fromBlocks_mul_fluct_mul_E0, Matrix.fromBlocks_mulVec]
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  refine congrArg₂ Sum.elim ?_ ?_
  · rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    exact congrArg₂ (· + ·)
      (neg_fourierDiag_mul_fluct_mulVec _ (diagGridMatrix (fluctPart q) M) _)
      (neg_smul_fourierDiag_mul_fluct_mulVec _ _ _ _)
  · rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    simp only [kssFun22_def]
    exact congrArg₂ (· + ·)
      (neg_fourierDiag_mul_fluct_mulVec _ (diagGridMatrix (fluctPart q) M) _)
      (neg_smul_fourierDiag_mul_fluct_mulVec _ _ _ _)

private lemma kssBlockMatrix_eq_free_add_duhamel {pbar : ℝ} (hp : 0 ≤ pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_pos : 0 < meanCoeff q) (M : ℕ) [NeZero M] (dt : ℝ)
    (z : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    let A₀ := freeDiscWaveSystem pbar (meanCoeff q) M
    let B := fluctDiscWaveSystem q M
    let E₀ : ℝ → Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
        (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
      fun s ↦ Matrix.fromBlocks 1 ((s : ℂ) • 1) 0 1
    WithLp.toLp 2 (kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *ᵥ z.ofLp) =
      WithLp.toLp 2 (NormedSpace.exp ((dt : ℂ) • A₀) *ᵥ z.ofLp) +
        ∫ s in (0 : ℝ)..dt,
          WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B * E₀ s) *ᵥ z.ofLp) := by
  intro A₀ B E₀
  set U := dftModeMatrix M
  set Qfluct := diagGridMatrix (fluctPart q) M
  set l : Fin (gridSize M) → ℝ := fun i ↦ kssNode pbar (meanCoeff q) (waveFreq M i)
  have hl : ∀ i, 0 < l i := fun i ↦ kssNode_pos hp hq_pos _
  set z₁ := z.ofLp ∘ Sum.inl
  set z₂ := z.ofLp ∘ Sum.inr
  set w₁ := Qfluct *ᵥ z₁
  set w₂ := Qfluct *ᵥ z₂
  let f11 : ℝ → EuclideanSpace ℂ (Fin (gridSize M)) := fun s ↦ WithLp.toLp 2
    ((Uᴴ * diagonal (fun i ↦ ((-kssFun12 (dt - s) (l i) : ℝ) : ℂ)) * U) *ᵥ w₁)
  let f12 : ℝ → EuclideanSpace ℂ (Fin (gridSize M)) := fun s ↦ WithLp.toLp 2
    ((Uᴴ * diagonal (fun i ↦ ((-(kssFun12 (dt - s) (l i) * s) : ℝ) : ℂ)) * U) *ᵥ w₂)
  let f21 : ℝ → EuclideanSpace ℂ (Fin (gridSize M)) := fun s ↦ WithLp.toLp 2
    ((Uᴴ * diagonal (fun i ↦ ((-kssFun11 (dt - s) (l i) : ℝ) : ℂ)) * U) *ᵥ w₁)
  let f22 : ℝ → EuclideanSpace ℂ (Fin (gridSize M)) := fun s ↦ WithLp.toLp 2
    ((Uᴴ * diagonal (fun i ↦ ((-(kssFun11 (dt - s) (l i) * s) : ℝ) : ℂ)) * U) *ᵥ w₂)
  have hc11 : Continuous f11 := continuous_fourierDiag_mulVec _ (fun i ↦
    ((continuous_kssFun12 (hl i).le).comp (continuous_const.sub continuous_id)).neg) w₁
  have hc12 : Continuous f12 := continuous_fourierDiag_mulVec _ (fun i ↦
    (((continuous_kssFun12 (hl i).le).comp (continuous_const.sub continuous_id)).mul
      continuous_id).neg) w₂
  have hc21 : Continuous f21 := continuous_fourierDiag_mulVec _ (fun i ↦
    ((continuous_kssFun11 (hl i).le).comp (continuous_const.sub continuous_id)).neg) w₁
  have hc22 : Continuous f22 := continuous_fourierDiag_mulVec _ (fun i ↦
    (((continuous_kssFun11 (hl i).le).comp (continuous_const.sub continuous_id)).mul
      continuous_id).neg) w₂
  have hprod : ∀ s : ℝ,
      WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B * E₀ s) *ᵥ z.ofLp) =
        inlCLM M (f11 s) + inlCLM M (f12 s) + inrCLM M (f21 s) + inrCLM M (f22 s) :=
    fun s ↦ kss_duhamel_integrand_eq hp hq_pos M dt s z
  have hi11 : ∫ s in (0 : ℝ)..dt, f11 s = WithLp.toLp 2
      ((Uᴴ * diagonal (fun i ↦ (kssSlope (kssFun11 dt) (l i) : ℂ)) * U) *ᵥ w₁) := by
    refine (integral_fourierDiag_mulVec (fun i s ↦ -kssFun12 (dt - s) (l i)) (fun i ↦
      ((continuous_kssFun12 (hl i).le).comp (continuous_const.sub continuous_id)).neg)
      w₁ dt).trans ?_
    rw [show (fun i ↦ ((∫ s in (0 : ℝ)..dt, -kssFun12 (dt - s) (l i) : ℝ) : ℂ)) =
        fun i ↦ (kssSlope (kssFun11 dt) (l i) : ℂ) from
      funext fun i ↦ congr_arg ((↑) : ℝ → ℂ) (integral_sub_mul_kssFun12_eq (hl i))]
  have hi12 : ∫ s in (0 : ℝ)..dt, f12 s = WithLp.toLp 2
      ((Uᴴ * diagonal (fun i ↦ (kssSlope (kssFun12 dt) (l i) : ℂ)) * U) *ᵥ w₂) := by
    refine (integral_fourierDiag_mulVec (fun i s ↦ -(kssFun12 (dt - s) (l i) * s)) (fun i ↦
      (((continuous_kssFun12 (hl i).le).comp (continuous_const.sub continuous_id)).mul
        continuous_id).neg) w₂ dt).trans ?_
    rw [show (fun i ↦ ((∫ s in (0 : ℝ)..dt, -(kssFun12 (dt - s) (l i) * s) : ℝ) : ℂ)) =
        fun i ↦ (kssSlope (kssFun12 dt) (l i) : ℂ) from
      funext fun i ↦ congr_arg ((↑) : ℝ → ℂ) (integral_neg_kssFun12_mul_eq (hl i))]
  have hi21 : ∫ s in (0 : ℝ)..dt, f21 s = WithLp.toLp 2
      ((Uᴴ * diagonal (fun i ↦ (kssSlope (kssFun21 dt) (l i) : ℂ)) * U) *ᵥ w₁) := by
    refine (integral_fourierDiag_mulVec (fun i s ↦ -kssFun11 (dt - s) (l i)) (fun i ↦
      ((continuous_kssFun11 (hl i).le).comp (continuous_const.sub continuous_id)).neg)
      w₁ dt).trans ?_
    rw [show (fun i ↦ ((∫ s in (0 : ℝ)..dt, -kssFun11 (dt - s) (l i) : ℝ) : ℂ)) =
        fun i ↦ (kssSlope (kssFun21 dt) (l i) : ℂ) from
      funext fun i ↦ congr_arg ((↑) : ℝ → ℂ) (integral_neg_kssFun11_eq (hl i))]
  have hi22 : ∫ s in (0 : ℝ)..dt, f22 s = WithLp.toLp 2
      ((Uᴴ * diagonal (fun i ↦ (kssSlope (kssFun22 dt) (l i) : ℂ)) * U) *ᵥ w₂) := by
    refine (integral_fourierDiag_mulVec (fun i s ↦ -(kssFun11 (dt - s) (l i) * s)) (fun i ↦
      (((continuous_kssFun11 (hl i).le).comp (continuous_const.sub continuous_id)).mul
        continuous_id).neg) w₂ dt).trans ?_
    rw [show (fun i ↦ ((∫ s in (0 : ℝ)..dt, -(kssFun11 (dt - s) (l i) * s) : ℝ) : ℂ)) =
        fun i ↦ (kssSlope (kssFun22 dt) (l i) : ℂ) from
      funext fun i ↦ congr_arg ((↑) : ℝ → ℂ) (integral_neg_kssFun11_mul_eq (hl i))]
  have hsub_mv : ∀ (f g : ℝ → ℝ),
      (kssSubBlock (fun _ ↦ pbar) q pbar (meanCoeff q) M f *ᵥ z₁ +
        kssSubBlock (fun _ ↦ pbar) q pbar (meanCoeff q) M g *ᵥ z₂) =
      ((Uᴴ * diagonal (fun i ↦ (f (l i) : ℂ)) * U) *ᵥ z₁ +
        (Uᴴ * diagonal (fun i ↦ (g (l i) : ℂ)) * U) *ᵥ z₂) +
      ((Uᴴ * diagonal (fun i ↦ (kssSlope f (l i) : ℂ)) * U) *ᵥ w₁ +
        (Uᴴ * diagonal (fun i ↦ (kssSlope g (l i) : ℂ)) * U) *ᵥ w₂) := by
    intro f g
    rw [kssSubBlock_constP_eq, kssSubBlock_constP_eq, Matrix.add_mulVec, Matrix.add_mulVec]
    have hq1 : ((Uᴴ * diagonal (fun i ↦ (kssSlope f (l i) : ℂ)) * U) * Qfluct) *ᵥ z₁ =
        (Uᴴ * diagonal (fun i ↦ (kssSlope f (l i) : ℂ)) * U) *ᵥ w₁ :=
      (Matrix.mulVec_mulVec (v := z₁) _ _).symm
    have hq2 : ((Uᴴ * diagonal (fun i ↦ (kssSlope g (l i) : ℂ)) * U) * Qfluct) *ᵥ z₂ =
        (Uᴴ * diagonal (fun i ↦ (kssSlope g (l i) : ℂ)) * U) *ᵥ w₂ :=
      (Matrix.mulVec_mulVec (v := z₂) _ _).symm
    dsimp only [U, Qfluct, l, w₁, w₂] at hq1 hq2 ⊢
    rw [hq1, hq2]; abel
  rw [intervalIntegral.integral_congr fun s _ ↦ hprod s,
    integral_inl_add_inr_four hc11 hc12 hc21 hc22, hi11, hi12, hi21, hi22, inl_add_inr_eq,
    exp_smul_freeDiscWaveSystem hp hq_pos M dt, kssBlockMatrix_def, freeFourierMatrix_def]
  apply WithLp.ofLp_injective 2
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  dsimp only [U, Qfluct, l, z₁, z₂, w₁, w₂]
  have htop := hsub_mv (kssFun11 dt) (kssFun12 dt)
  have hbot := hsub_mv (kssFun21 dt) (kssFun22 dt)
  ext a; rcases a with j | j
  · simp only [WithLp.ofLp_add, Pi.add_apply, Sum.elim_inl]
    exact congr_fun htop j
  · simp only [WithLp.ofLp_add, Pi.add_apply, Sum.elim_inr]
    exact congr_fun hbot j

private lemma cDiscNorm_add_le (pbar qbar : ℝ) (M : ℕ)
    (x y : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cDiscNorm pbar qbar M (x + y) ≤ cDiscNorm pbar qbar M x + cDiscNorm pbar qbar M y := by
  simp only [cDiscNorm_def, map_add]; exact norm_add_le _ _

private lemma cDiscNorm_inr_eq (pbar qbar : ℝ) (M : ℕ) (v : EuclideanSpace ℂ (Fin (gridSize M))) :
    cDiscNorm pbar qbar M (inrCLM M v) = ‖v‖ := by
  have h : (blockConstWaveOpSqrt pbar qbar M).toEuclideanLin (inrCLM M v) = inrCLM M v := by
    apply WithLp.ofLp_injective 2
    change blockConstWaveOpSqrt pbar qbar M *ᵥ (inrCLM M v).ofLp = (inrCLM M v).ofLp
    rw [blockConstWaveOpSqrt_def]
    ext a; rcases a with j | j <;> simp [inrCLM_apply, Matrix.fromBlocks_mulVec]
  rw [cDiscNorm_def, h, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fintype.sum_sum_type]
  simp [inrCLM_apply]

private lemma norm_diagGridMatrix_fluct_le {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q)
    (M : ℕ) :
    ‖diagGridMatrix (fluctPart q) M‖ ≤ sSup (Set.range fun x ↦ |fluctPart q x|) := by
  rw [diagGridMatrix_def, Matrix.l2_opNorm_diagonal]
  have hnn : 0 ≤ sSup (Set.range fun x ↦ |fluctPart q x|) :=
    Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
  by_cases hM : M = 0
  · subst hM; rw [pi_norm_le_iff_of_nonneg hnn]; intro i; exact i.elim0
  · have : NeZero M := ⟨hM⟩
    refine (pi_norm_le_iff_of_nonneg hnn).2 fun j ↦ ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact le_csSup (isCompact_range (continuous_abs.comp
      (hq_cont.sub continuous_const))).bddAbove ⟨gridPoint M j, rfl⟩

private lemma cDiscNorm_fluctDiscWaveSystem_mulVec_le (pbar qbar : ℝ)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q) (M : ℕ)
    (w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    cDiscNorm pbar qbar M (WithLp.toLp 2 (fluctDiscWaveSystem q M *ᵥ w.ofLp)) ≤
      sSup (Set.range fun x ↦ |fluctPart q x|) * ‖WithLp.toLp 2 (w.ofLp ∘ Sum.inl)‖ := by
  set Qfluct := diagGridMatrix (fluctPart q) M
  set w₁ : EuclideanSpace ℂ (Fin (gridSize M)) := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
  have heq : WithLp.toLp 2 (fluctDiscWaveSystem q M *ᵥ w.ofLp) =
      inrCLM M (WithLp.toLp 2 (-(Qfluct *ᵥ w₁.ofLp))) := by
    apply WithLp.ofLp_injective 2
    rw [fluctDiscWaveSystem_def]
    ext a; rcases a with j | j <;> simp [inrCLM_apply, Matrix.fromBlocks_mulVec,
      Matrix.neg_mulVec, w₁, Qfluct]
  rw [heq, cDiscNorm_inr_eq, show WithLp.toLp 2 (-(Qfluct *ᵥ w₁.ofLp)) =
    -(Matrix.toEuclideanCLM (n := Fin (gridSize M)) (𝕜 := ℂ) Qfluct w₁) from
    WithLp.ofLp_injective 2 (by simp), norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ w₁).trans (mul_le_mul_of_nonneg_right
    (by rw [← Matrix.cstar_norm_def]; exact norm_diagGridMatrix_fluct_le hq_cont M)
    (norm_nonneg w₁))

private lemma dftModeMatrix_symm_eq {M : ℕ} [NeZero M]
    (v : EuclideanSpace ℂ (Fin (gridSize M))) :
    (Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨dftModeMatrix M, dftModeMatrix_mem_unitaryGroup M⟩).symm v =
      WithLp.toLp 2 ((dftModeMatrix M)ᴴ *ᵥ v.ofLp) := by
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨dftModeMatrix M, dftModeMatrix_mem_unitaryGroup M⟩
  symm; refine LinearIsometryEquiv.eq_symm_apply U |>.mpr ?_
  apply WithLp.ofLp_injective 2
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  change dftModeMatrix M *ᵥ ((dftModeMatrix M)ᴴ *ᵥ v.ofLp) = v.ofLp
  rw [Matrix.mulVec_mulVec, dftModeMatrix_mul_conjTranspose, Matrix.one_mulVec]

private lemma norm_fourierDiag_mulVec_le {M : ℕ} [NeZero M] (d w : Fin (gridSize M) → ℝ)
    {c : ℝ} (hc : 0 ≤ c) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i, |d i| ≤ c * w i)
    (u : EuclideanSpace ℂ (Fin (gridSize M))) :
    ‖WithLp.toLp 2 (((dftModeMatrix M)ᴴ * diagonal (fun i ↦ (d i : ℂ)) *
        dftModeMatrix M) *ᵥ u.ofLp)‖ ≤
      c * ‖WithLp.toLp 2 (((dftModeMatrix M)ᴴ * diagonal (fun i ↦ (w i : ℂ)) *
        dftModeMatrix M) *ᵥ u.ofLp)‖ := by
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨dftModeMatrix M, dftModeMatrix_mem_unitaryGroup M⟩
  have hrep : ∀ g : Fin (gridSize M) → ℝ,
      WithLp.toLp 2 (((dftModeMatrix M)ᴴ * diagonal (fun i ↦ (g i : ℂ)) *
          dftModeMatrix M) *ᵥ u.ofLp) =
        U.symm (WithLp.toLp 2 (diagonal (fun i ↦ (g i : ℂ)) *ᵥ (U u).ofLp)) := fun g ↦ by
    rw [dftModeMatrix_symm_eq]
    apply WithLp.ofLp_injective 2
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hrep d, hrep w, U.symm.norm_map, U.symm.norm_map,
    ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hc (norm_nonneg _)), mul_pow]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    abs_of_nonneg (hw i)]
  have hdi : |d i| ^ 2 ≤ (c * w i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  rw [mul_pow] at hdi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)

private lemma sqrt_gridStep_mul_norm_constWaveOp_le {pbar qbar : ℝ} (hp : 0 ≤ pbar)
    (hq : 0 < qbar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℕ) [NeZero M] (u : CircleSobolev 2 ℂ),
      Real.sqrt (gridStep M) * ‖WithLp.toLp 2 (constWaveOp pbar qbar M *ᵥ
        (gridRestrict M (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2) u)).ofLp)‖ ≤
        C * ‖u‖ := by
  obtain ⟨C_I, hC_I, hinterp⟩ := norm_fourierInterp_le (s := 2) (by norm_num : (1 / 2 : ℝ) < 2)
  refine ⟨Real.sqrt (2 * π) * (pbar + qbar) * C_I, by positivity, fun M _ u ↦ ?_⟩
  set g := gridRestrict M (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2) u)
  set v : EuclideanSpace ℂ (Fin (gridSize M)) := WithLp.toLp 2 (constWaveOp pbar qbar M *ᵥ g.ofLp)
  have hnorm_trig : Real.sqrt (gridStep M) * ‖v‖ =
      Real.sqrt (2 * π) * ‖trigInterp M 0 v‖ := by
    have h1 := cContNorm_stateTrigInterp hp hq.le M (inrCLM M v)
    have h2 : cDiscNorm pbar qbar M (inrCLM M v) = ‖v‖ := cDiscNorm_inr_eq pbar qbar M v
    have h3 : cContNorm pbar qbar (stateTrigInterp M 0 (inrCLM M v)) =
        Real.sqrt (2 * π) * ‖trigInterp M 0 v‖ := by
      have hfst : (stateTrigInterp M 0 (inrCLM M v)).1 = 0 := by
        rw [stateTrigInterp_fst, show WithLp.toLp 2 ((inrCLM M v).ofLp ∘ Sum.inl) = 0 from
          WithLp.ofLp_injective 2 (by ext j; simp [inrCLM_apply]), trigInterp_def,
          WithLp.ofLp_zero, Matrix.mulVec_zero]; simp
      have hsnd : (stateTrigInterp M 0 (inrCLM M v)).2 = trigInterp M 0 v := by
        rw [stateTrigInterp_snd]; congr 1
        exact WithLp.ofLp_injective 2 (by ext j; simp)
      rw [cContNorm_def, cContNormSq_def, hfst, hsnd]
      simp only [map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, zero_add]
      rw [Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg _)]
    rw [← h3, h1, h2]
  have hcoeff : ∀ i : Fin (gridSize M),
      (trigInterp M 0 v).coeff (waveFreq M i) =
        (kssNode pbar qbar (waveFreq M i) : ℂ) *
          (fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u).coeff (waveFreq M i) := fun i ↦ by
    rw [coeff_trigInterp_waveFreq, fourierInterp_def, coeff_trigInterp_waveFreq]
    have hcomm : coeffDftMatrix M * constWaveOp pbar qbar M =
        constWaveDiag pbar qbar M * coeffDftMatrix M := by
      rw [coeffDftMatrix_def, constWaveOp_def, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, dftModeMatrix_mul_conjTranspose, Matrix.one_mul]
    change ((coeffDftMatrix M *ᵥ (constWaveOp pbar qbar M *ᵥ g.ofLp)) i) = _
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, constWaveDiag_def,
      Matrix.mulVec_diagonal]
  have hnode_le : ∀ k : ℤ, kssNode pbar qbar k ≤ (pbar + qbar) * CircleSobolev.weight 2 k := by
    intro k
    rw [kssNode_def, CircleSobolev.weight_def]
    have hw : (k : ℝ) ^ 2 ≤ (1 + |(k : ℝ)|) ^ 2 := by
      nlinarith [abs_nonneg (k : ℝ), sq_abs (k : ℝ)]
    have h1w : (1 : ℝ) ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (k : ℝ)]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hw22 : ∀ k : ℤ,
      (CircleSobolev.weight 2 k) ^ 2 = CircleSobolev.weight (2 * 2) k := fun k ↦ by
    rw [sq, ← CircleSobolev.weight_add]; norm_num
  have htrig_sq : ‖trigInterp M 0 v‖ ^ 2 ≤
      ((pbar + qbar) * ‖fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u‖) ^ 2 := by
    have hlhs : ‖trigInterp M 0 v‖ ^ 2 = ∑ i : Fin (gridSize M),
        kssNode pbar qbar (waveFreq M i) ^ 2 *
          ‖(fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u).coeff (waveFreq M i)‖ ^ 2 := by
      rw [CircleSobolev.norm_sq_eq_tsum,
        tsum_eq_sum (s := freqWindow M) (fun k hk ↦ by simp [hk]),
        ← Finset.sum_coe_sort (freqWindow M)]
      refine Fintype.sum_equiv (waveFreqEquiv M).symm _ _ fun k ↦ ?_
      rw [← waveFreq_waveFreqEquiv_symm]
      simp only [mul_zero, CircleSobolev.weight_zero_left, one_mul, hcoeff, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (kssNode_pos hp hq _).le, mul_pow]
    rw [hlhs]
    calc ∑ i : Fin (gridSize M), kssNode pbar qbar (waveFreq M i) ^ 2 *
            ‖(fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u).coeff (waveFreq M i)‖ ^ 2
        ≤ ∑ i : Fin (gridSize M),
            ((pbar + qbar) ^ 2 * CircleSobolev.weight (2 * 2) (waveFreq M i)) *
            ‖(fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u).coeff (waveFreq M i)‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← hw22, ← mul_pow]
          exact pow_le_pow_left₀ (kssNode_pos hp hq _).le (hnode_le _) 2
      _ = (pbar + qbar) ^ 2 * ∑ i : Fin (gridSize M),
            CircleSobolev.weight (2 * 2) (waveFreq M i) *
            ‖(fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u).coeff (waveFreq M i)‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (pbar + qbar) ^ 2 * ‖fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [CircleSobolev.norm_sq_eq_tsum]
          have hsum := (CircleSobolev.hasSum_norm_sq
            (fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u)).summable
          have hwin := hsum.sum_le_tsum (freqWindow M) fun _ _ ↦
            mul_nonneg (CircleSobolev.weight_nonneg _ _) (sq_nonneg _)
          refine le_trans (le_of_eq ?_) hwin
          rw [← Finset.sum_coe_sort (freqWindow M)]
          exact Fintype.sum_equiv (waveFreqEquiv M) _ _ fun i ↦ by
            simp [waveFreqEquiv_apply]
      _ = ((pbar + qbar) * ‖fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u‖) ^ 2 := by ring
  have htrig : ‖trigInterp M 0 v‖ ≤
      (pbar + qbar) * ‖fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (trigInterp M 0 v)),
      ← Real.sqrt_sq (mul_nonneg (add_nonneg hp hq.le) (norm_nonneg _))]
    exact Real.sqrt_le_sqrt htrig_sq
  rw [hnorm_trig]
  calc Real.sqrt (2 * π) * ‖trigInterp M 0 v‖
      ≤ Real.sqrt (2 * π) *
          ((pbar + qbar) * ‖fourierInterp M (by norm_num : (1 / 2 : ℝ) < 2) 2 u‖) :=
        mul_le_mul_of_nonneg_left htrig (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (2 * π) * ((pbar + qbar) * (C_I * ‖u‖)) := by gcongr; exact hinterp M u
    _ = (Real.sqrt (2 * π) * (pbar + qbar) * C_I) * ‖u‖ := by ring

private lemma norm_inl_le_inv_sqrt_cDiscNorm {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar)
    (M : ℕ) (v : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))) :
    Real.sqrt qbar * ‖WithLp.toLp 2 (v.ofLp ∘ Sum.inl)‖ ≤ cDiscNorm pbar qbar M v := by
  by_cases hM : M = 0
  · subst hM
    have h0 : WithLp.toLp 2 (v.ofLp ∘ Sum.inl) = 0 := by ext i; exact i.elim0
    rw [h0, norm_zero, mul_zero]; exact cDiscNorm_nonneg _ _ _ _
  · have : NeZero M := ⟨hM⟩
    set v₁ : EuclideanSpace ℂ (Fin (gridSize M)) := WithLp.toLp 2 (v.ofLp ∘ Sum.inl)
    let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨dftModeMatrix M, dftModeMatrix_mem_unitaryGroup M⟩
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v₁)),
      ← Real.sqrt_sq (cDiscNorm_nonneg pbar qbar M v)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hq.le, ← U.norm_map, PiLp.norm_sq_eq_of_L2, Finset.mul_sum,
      cDiscNorm_sq, cDiscNormSq_def, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    have hcsq : ∑ i : Fin (gridSize M),
        ‖((blockConstWaveOpSqrt pbar qbar M).toEuclideanLin v).ofLp (Sum.inl i)‖ ^ 2 =
        ‖WithLp.toLp 2 (constWaveOpSqrt pbar qbar M *ᵥ v₁.ofLp)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(blockConstWaveOpSqrt pbar qbar M *ᵥ v.ofLp) (Sum.inl i)‖ ^ 2 = _
      rw [blockConstWaveOpSqrt_def, Matrix.fromBlocks_mulVec]; simp [v₁]
    have hdiag_sq : ‖WithLp.toLp 2 (constWaveOpSqrt pbar qbar M *ᵥ v₁.ofLp)‖ ^ 2 =
        ∑ i : Fin (gridSize M), kssNode pbar qbar (waveFreq M i) * ‖(U v₁) i‖ ^ 2 := by
      have hU : WithLp.toLp 2 (constWaveOpSqrt pbar qbar M *ᵥ v₁.ofLp) =
          U.symm (WithLp.toLp 2 (diagonal (fun i ↦
            (Real.sqrt (kssNode pbar qbar (waveFreq M i)) : ℂ)) *ᵥ (U v₁).ofLp)) := by
        rw [dftModeMatrix_symm_eq]
        apply WithLp.ofLp_injective 2
        rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_toLp,
          constWaveOpSqrt_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hU, U.symm.norm_map, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec_diagonal, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (kssNode_pos hp hq _).le]
    have hnode : ∑ i : Fin (gridSize M), qbar * ‖(U v₁) i‖ ^ 2 ≤
        ∑ i : Fin (gridSize M), kssNode pbar qbar (waveFreq M i) * ‖(U v₁) i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        (by rw [kssNode_def]; nlinarith [sq_nonneg (waveFreq M i : ℝ)]) (sq_nonneg _)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg ‖((blockConstWaveOpSqrt pbar qbar M).toEuclideanLin v).ofLp (Sum.inr i)‖]

private lemma norm_E2_TI_ptwise {pbar : ℝ} (hpbar : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q) (hq_pos : 0 < meanCoeff q)
    (M : ℕ) [NeZero M] {C_L T dt s : ℝ} (hC_L : 0 ≤ C_L)
    (hconst : ∀ u : CircleSobolev 2 ℂ, Real.sqrt (gridStep M) * ‖WithLp.toLp 2
      (constWaveOp pbar (meanCoeff q) M *ᵥ
        (gridRestrict M (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2) u)).ofLp)‖ ≤
      C_L * ‖u‖)
    {m : ℝ} (hm : 2 ≤ m) (w : WaveState m) (hs0 : 0 ≤ s) (hsdt : s ≤ dt) (hdtT : dt ≤ T) :
    let A₀ := freeDiscWaveSystem pbar (meanCoeff q) M
    let B := fluctDiscWaveSystem q M
    let E₀ : ℝ → Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
        (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
      fun r ↦ Matrix.fromBlocks 1 ((r : ℂ) • 1) 0 1
    let z := stateRestrict M (by linarith : 1 / 2 < m) w
    Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (WithLp.toLp 2
      ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
        (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp)) ≤
      (sSup (Set.range fun x ↦ |fluctPart q x|) * (1 / 2 + T / 6) * C_L) * dt ^ 2 * ‖w‖ := by
  intro A₀ B E₀ z
  set qInf := sSup (Set.range fun x ↦ |fluctPart q x|)
  have hqInf : 0 ≤ qInf := Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
  set U := dftModeMatrix M
  set l : Fin (gridSize M) → ℝ := fun i ↦ kssNode pbar (meanCoeff q) (waveFreq M i)
  have hl : ∀ i, 0 < l i := fun i ↦ kssNode_pos hpbar.le hq_pos _
  set u₁ : CircleSobolev 2 ℂ := inclusion (by linarith : (2 : ℝ) ≤ m + 1) w.1
  set u₂ : CircleSobolev 2 ℂ := inclusion (by linarith : (2 : ℝ) ≤ m) w.2
  have hu₁_norm : ‖u₁‖ ≤ ‖w‖ := (CircleSobolev.norm_inclusion_le _ _).trans (le_max_left _ _)
  have hu₂_norm : ‖u₂‖ ≤ ‖w‖ := (CircleSobolev.norm_inclusion_le _ _).trans (le_max_right _ _)
  set z₁ := gridRestrict M (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2) u₁)
  set z₂ := gridRestrict M (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2) u₂)
  have hz₁_eq : z₁.ofLp = z.ofLp ∘ Sum.inl := by
    ext j; simp [z₁, u₁, z, CircleSobolev.toContinuousMap_inclusion]
  have hz₂_eq : z₂.ofLp = z.ofLp ∘ Sum.inr := by
    ext j; simp [z₂, u₂, z, CircleSobolev.toContinuousMap_inclusion]
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec (v := z.ofLp), ← Complex.ofReal_sub,
    cDiscNorm_exp_freeDiscWaveSystem hpbar.le hq_pos M (dt - s), ← Matrix.mulVec_mulVec]
  have hB_le := cDiscNorm_fluctDiscWaveSystem_mulVec_le pbar (meanCoeff q) hq_cont M
    (WithLp.toLp 2 ((NormedSpace.exp ((s : ℂ) • A₀) - E₀ s) *ᵥ z.ofLp))
  have hinl_eq : WithLp.toLp 2
        (((WithLp.toLp 2 ((NormedSpace.exp ((s : ℂ) • A₀) - E₀ s) *ᵥ z.ofLp)).ofLp) ∘
          Sum.inl) =
      WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦ ((kssFun11 s (l i) - 1 : ℝ) : ℂ)) * U) *ᵥ
          z₁.ofLp) +
        WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦ ((kssFun12 s (l i) - s : ℝ) : ℂ)) * U) *ᵥ
          z₂.ofLp) := by
    rw [exp_smul_freeDiscWaveSystem hpbar.le hq_pos M s, freeFourierMatrix_def]
    dsimp only [E₀]
    have h1_eq : (1 : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ) =
        Uᴴ * diagonal (fun _ ↦ (1 : ℂ)) * U := by
      simp [dftModeMatrix_conjTranspose_mul_self, U]
    have hsubd : ∀ (a : Fin (gridSize M) → ℝ) (c : ℂ) (v : Fin (gridSize M) → ℂ),
        (Uᴴ * diagonal (fun i ↦ ((a i : ℂ) - c)) * U) *ᵥ v =
          (Uᴴ * diagonal (fun i ↦ (a i : ℂ)) * U) *ᵥ v - c • v := fun a c v ↦ by
      have hcI : c • (1 : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ) =
          Uᴴ * diagonal (fun _ ↦ c) * U := by
        rw [h1_eq, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [show diagonal (fun i ↦ (a i : ℂ) - c) =
          diagonal (fun i ↦ (a i : ℂ)) - diagonal (fun _ ↦ c) from by
        ext i j; by_cases hij : i = j <;> simp [hij],
        Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mulVec, ← hcI, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    apply WithLp.ofLp_injective 2; ext j
    simp only [PiLp.add_apply, Complex.ofReal_sub, Complex.ofReal_one]
    rw [hsubd _ 1, hsubd _ (s : ℂ)]
    dsimp only [U, l]
    simp only [Function.comp_apply, Matrix.sub_mulVec, Matrix.fromBlocks_mulVec,
      Sum.elim_inl, Pi.add_apply, Pi.sub_apply, Matrix.zero_mulVec, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, hz₁_eq, hz₂_eq, Matrix.one_mulVec]
    ring
  have hdiag_const : ∀ (u : CircleSobolev 2 ℂ) (d : Fin (gridSize M) → ℝ) (c : ℝ)
      (hc : 0 ≤ c) (hd : ∀ i, |d i| ≤ c * l i),
      Real.sqrt (gridStep M) * ‖WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦ (d i : ℂ)) * U) *ᵥ
        (gridRestrict M (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2) u)).ofLp)‖ ≤
        c * (C_L * ‖u‖) := fun u d c hc hd ↦ by
    have hdiag := norm_fourierDiag_mulVec_le d l (c := c) hc (fun i ↦ (hl i).le) hd
      (gridRestrict M (toContinuousMap (2 * π) (by norm_num : (1 / 2 : ℝ) < 2) u))
    rw [show WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦ (l i : ℂ)) * U) *ᵥ _) =
      WithLp.toLp 2 (constWaveOp pbar (meanCoeff q) M *ᵥ _) by
        rw [constWaveOp_def, constWaveDiag_def]] at hdiag
    calc Real.sqrt (gridStep M) * ‖WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦ (d i : ℂ)) * U) *ᵥ _)‖
        ≤ Real.sqrt (gridStep M) *
            (c * ‖WithLp.toLp 2 (constWaveOp pbar (meanCoeff q) M *ᵥ _)‖) :=
          mul_le_mul_of_nonneg_left hdiag (Real.sqrt_nonneg _)
      _ = c * (Real.sqrt (gridStep M) *
            ‖WithLp.toLp 2 (constWaveOp pbar (meanCoeff q) M *ᵥ _)‖) := by
          ring
      _ ≤ c * (C_L * ‖u‖) := mul_le_mul_of_nonneg_left (hconst u) hc
  have hds_sq : s ^ 2 ≤ dt ^ 2 := pow_le_pow_left₀ hs0 hsdt 2
  have hds_cu : |s| ^ 3 ≤ T * dt ^ 2 := by
    rw [abs_of_nonneg hs0, pow_succ']
    exact mul_le_mul (hsdt.trans hdtT) hds_sq (sq_nonneg _) (by linarith)
  have h11_le : Real.sqrt (gridStep M) * ‖WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦
        ((kssFun11 s (l i) - 1 : ℝ) : ℂ)) * U) *ᵥ z₁.ofLp)‖ ≤ (dt ^ 2 / 2) * (C_L * ‖w‖) :=
    (hdiag_const u₁ _ (dt ^ 2 / 2) (by positivity) fun i ↦ by
      rw [kssFun11_of_nonneg (hl i).le]
      calc |Real.cos (Real.sqrt (l i) * s) - 1|
          ≤ (Real.sqrt (l i) * s) ^ 2 / 2 := abs_cos_sub_one_le_sq _
        _ = s ^ 2 / 2 * l i := by rw [mul_pow, Real.sq_sqrt (hl i).le]; ring
        _ ≤ dt ^ 2 / 2 * l i := by gcongr; exact (hl i).le).trans (by gcongr)
  have hTdt_nn : 0 ≤ T * dt ^ 2 / 6 := by
    have hdt0 : 0 ≤ dt := hs0.trans hsdt
    have hT0 : 0 ≤ T := hdt0.trans hdtT
    positivity
  have h12_le : Real.sqrt (gridStep M) * ‖WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦
        ((kssFun12 s (l i) - s : ℝ) : ℂ)) * U) *ᵥ z₂.ofLp)‖ ≤ (T * dt ^ 2 / 6) * (C_L * ‖w‖) :=
    (hdiag_const u₂ _ (T * dt ^ 2 / 6) hTdt_nn fun i ↦ by
      have hsr : 0 < Real.sqrt (l i) := Real.sqrt_pos.mpr (hl i)
      rw [kssFun12_of_pos (hl i), show Real.sin (Real.sqrt (l i) * s) / Real.sqrt (l i) - s =
        (Real.sin (Real.sqrt (l i) * s) - Real.sqrt (l i) * s) / Real.sqrt (l i) by
          field_simp [hsr.ne'], abs_div, abs_of_pos hsr]
      calc |Real.sin (Real.sqrt (l i) * s) - Real.sqrt (l i) * s| / Real.sqrt (l i)
          ≤ |Real.sqrt (l i) * s| ^ 3 / 6 / Real.sqrt (l i) :=
            div_le_div_of_nonneg_right (abs_sin_sub_self_le_cube _) hsr.le
        _ = |s| ^ 3 / 6 * l i := by
            rw [abs_mul, abs_of_pos hsr, mul_pow, pow_succ (Real.sqrt (l i)) 2,
              Real.sq_sqrt (hl i).le]
            field_simp [hsr.ne']
        _ ≤ (T * dt ^ 2 / 6) * l i := by gcongr; exact (hl i).le).trans (by gcongr)
  calc Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (WithLp.toLp 2
          (B *ᵥ (WithLp.toLp 2 ((NormedSpace.exp ((s : ℂ) • A₀) - E₀ s) *ᵥ z.ofLp)).ofLp))
      ≤ Real.sqrt (gridStep M) * (qInf * (‖WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦
          ((kssFun11 s (l i) - 1 : ℝ) : ℂ)) * U) *ᵥ z₁.ofLp)‖ +
          ‖WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦
          ((kssFun12 s (l i) - s : ℝ) : ℂ)) * U) *ᵥ z₂.ofLp)‖)) := by
        refine mul_le_mul_of_nonneg_left (hB_le.trans ?_) (Real.sqrt_nonneg _)
        rw [hinl_eq]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hqInf
    _ ≤ qInf * ((dt ^ 2 / 2) * (C_L * ‖w‖) + (T * dt ^ 2 / 6) * (C_L * ‖w‖)) := by
        have := add_le_add h11_le h12_le
        calc _ = qInf * (Real.sqrt (gridStep M) * ‖WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦
                ((kssFun11 s (l i) - 1 : ℝ) : ℂ)) * U) *ᵥ z₁.ofLp)‖ +
              Real.sqrt (gridStep M) * ‖WithLp.toLp 2 ((Uᴴ * diagonal (fun i ↦
                ((kssFun12 s (l i) - s : ℝ) : ℂ)) * U) *ᵥ z₂.ofLp)‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left this hqInf
    _ = (qInf * (1 / 2 + T / 6) * C_L) * dt ^ 2 * ‖w‖ := by ring

/-- Time-integration splitting error bound for $E_2(\Delta t, \Delta x)$:
$\| \mathcal{T}_N (\exp(\tilde{L}_N \Delta t) - S_N(\Delta t)) \mathcal{R}_N w \|_C \le
C_2 \Delta t^3 \|w\|_{H^{m+1} \times H^m}$. -/
theorem norm_E2_le {pbar : ℝ} (hpbar : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q)
    (hq_pos : 0 < meanCoeff q) {m T : ℝ} (hm : 2 ≤ m) (hT : 0 < T) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ), 0 ≤ dt → dt ≤ T →
      ∀ (w : WaveState m),
        cContNorm pbar (meanCoeff q)
          (stateTrigInterp M 0 (WithLp.toLp 2
            ((NormedSpace.exp ((dt : ℂ) • discWaveSystem (fun _ ↦ pbar) q M) -
              kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt) *ᵥ
              (stateRestrict M (by linarith : 1 / 2 < m) w).ofLp))) ≤
          C₂ * dt ^ 3 * ‖w‖ := by
  obtain ⟨C_L, hC_L, hconst⟩ := sqrt_gridStep_mul_norm_constWaveOp_le hpbar.le hq_pos
  obtain ⟨C_I, hC_I, hinterp⟩ := cContNorm_stateFourierInterp_le hpbar.le hq_pos.le
    (by linarith : 1 / 2 < m)
  set qInf := sSup (Set.range fun x ↦ |fluctPart q x|)
  have hqInf : 0 ≤ qInf := Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _)
  set κ := qInf / Real.sqrt (meanCoeff q)
  set C_I_term := qInf * (1 / 2 + T / 6) * C_L
  set C_II_term := Real.exp (κ * T) * (qInf ^ 2 / Real.sqrt (meanCoeff q)) * (2 * C_I)
  refine ⟨C_I_term + C_II_term, by positivity, fun M _ dt hdt0 hdtT w ↦ ?_⟩
  set hm_w : 1 / 2 < m := by linarith
  set A₀ := freeDiscWaveSystem pbar (meanCoeff q) M
  set B := fluctDiscWaveSystem q M
  set Lt := discWaveSystem (fun _ ↦ pbar) q M
  set E₀ : ℝ → Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
      (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ :=
    fun s ↦ Matrix.fromBlocks 1 ((s : ℂ) • 1) 0 1
  set z := stateRestrict M hm_w w
  let A₀op := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ) A₀
  let Bop := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ) B
  let Ltop := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ) Lt
  let N₀op := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
    (Matrix.fromBlocks (0 : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ) 1 0 0)
  let C₁₂op := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
    (blockConstWaveOpSqrt pbar (meanCoeff q) M)
  have toLp_mulVec : ∀ (X : Matrix (Fin (gridSize M) ⊕ Fin (gridSize M))
        (Fin (gridSize M) ⊕ Fin (gridSize M)) ℂ)
      (v : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M))),
      WithLp.toLp 2 (X *ᵥ v.ofLp) = Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) X v := fun _ _ ↦ rfl
  have hE₀_op : ∀ s : ℝ,
      Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (E₀ s) = 1 + s • N₀op := fun s ↦ by
    apply ContinuousLinearMap.ext fun v ↦ WithLp.ofLp_injective 2 ?_
    ext a; rcases a with j | j <;>
      simp [E₀, N₀op, Matrix.fromBlocks_mulVec, Complex.real_smul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
  have hI_cont1 : Continuous fun s : ℝ ↦ WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) *
      B * NormedSpace.exp ((s : ℂ) • A₀)) *ᵥ z.ofLp) := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
          NormedSpace.exp ((s : ℂ) • A₀)) *ᵥ z.ofLp)) =
        fun s : ℝ ↦ NormedSpace.exp ((dt - s) • A₀op) (Bop (NormedSpace.exp (s • A₀op) z)) := by
      funext s; rw [toLp_mulVec, map_mul, map_mul, toEuclideanCLM_exp_sub_smul A₀ dt s,
        toEuclideanCLM_exp_smul A₀ s]; rfl
    rw [heq]
    have h1 : Continuous fun s : ℝ ↦ Bop (NormedSpace.exp (s • A₀op) z) :=
      Bop.continuous.comp ((ContinuousLinearMap.apply ℂ _ z).continuous.comp
        (differentiable_exp_smul_const ℝ A₀op).continuous)
    exact ((differentiable_exp_smul_const ℝ A₀op).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply h1
  have hI_cont2 : Continuous fun s : ℝ ↦ WithLp.toLp 2
      ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B * E₀ s) *ᵥ z.ofLp) := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2
          ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B * E₀ s) *ᵥ z.ofLp)) =
        fun s : ℝ ↦ NormedSpace.exp ((dt - s) • A₀op) (Bop ((1 + s • N₀op) z)) := by
      funext s
      rw [toLp_mulVec, map_mul, map_mul, toEuclideanCLM_exp_sub_smul A₀ dt s, hE₀_op]; rfl
    rw [heq]
    have h1 : Continuous fun s : ℝ ↦ Bop ((1 + s • N₀op) z) :=
      Bop.continuous.comp ((ContinuousLinearMap.apply ℂ _ z).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    exact ((differentiable_exp_smul_const ℝ A₀op).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply h1
  set T_I := ∫ s in (0 : ℝ)..dt, WithLp.toLp 2
    ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
      (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp)
  set T_II := ∫ s in (0 : ℝ)..dt,
    Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (NormedSpace.exp (((dt - s) : ℂ) • A₀))
      (∫ u in (0 : ℝ)..s, WithLp.toLp 2 (((B * NormedSpace.exp (((s - u) : ℂ) • A₀) * B) *
        NormedSpace.exp ((u : ℂ) • Lt)) *ᵥ z.ofLp))
  have hsplit : WithLp.toLp 2 ((NormedSpace.exp ((dt : ℂ) • Lt) -
      kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt) *ᵥ z.ofLp) = T_I + T_II := by
    have hsub : WithLp.toLp 2 ((NormedSpace.exp ((dt : ℂ) • Lt) -
          kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt) *ᵥ z.ofLp) =
        WithLp.toLp 2 (NormedSpace.exp ((dt : ℂ) • Lt) *ᵥ z.ofLp) -
          WithLp.toLp 2 (kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *ᵥ z.ofLp) := by
      apply WithLp.ofLp_injective 2; simp [Matrix.sub_mulVec]
    rw [hsub, exp_smul_discWaveSystem_duhamel2_mulVec, kssBlockMatrix_eq_free_add_duhamel
      hpbar.le hq_pos M dt z]
    have hI_eq : (∫ s in (0 : ℝ)..dt, WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) *
          B * NormedSpace.exp ((s : ℂ) • A₀)) *ᵥ z.ofLp)) -
        (∫ s in (0 : ℝ)..dt, WithLp.toLp 2
          ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B * E₀ s) *ᵥ z.ofLp)) = T_I := by
      rw [← intervalIntegral.integral_sub (hI_cont1.intervalIntegrable 0 dt)
        (hI_cont2.intervalIntegrable 0 dt)]
      refine intervalIntegral.integral_congr fun s _ ↦ WithLp.ofLp_injective 2 ?_
      simp [Matrix.mul_sub, Matrix.sub_mulVec]
    rw [← hI_eq]; abel
  rw [hsplit, cContNorm_stateTrigInterp hpbar.le hq_pos.le M]
  have hT1_cont : Continuous fun s : ℝ ↦ WithLp.toLp 2
      ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
        (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp) := by
    have heq : (fun s : ℝ ↦ WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
          (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp)) =
        fun s : ℝ ↦ WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
            NormedSpace.exp ((s : ℂ) • A₀)) *ᵥ z.ofLp) -
          WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B * E₀ s) *ᵥ z.ofLp) := by
      funext s; apply WithLp.ofLp_injective 2; simp [Matrix.mul_sub, Matrix.sub_mulVec]
    rw [heq]; exact hI_cont1.sub hI_cont2
  have hT1_bd : Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M T_I ≤
      C_I_term * dt ^ 3 * ‖w‖ := by
    have hdisc_I : cDiscNorm pbar (meanCoeff q) M T_I ≤
        ∫ s in (0 : ℝ)..dt, cDiscNorm pbar (meanCoeff q) M (WithLp.toLp 2
          ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
            (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp)) := by
      have hC : C₁₂op T_I = ∫ s in (0 : ℝ)..dt, C₁₂op (WithLp.toLp 2
          ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
            (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp)) :=
        ((C₁₂op.restrictScalars ℝ).intervalIntegral_comp_comm
          (hT1_cont.intervalIntegrable 0 dt)).symm
      rw [cDiscNorm_def]; change ‖C₁₂op T_I‖ ≤ _; rw [hC]
      exact intervalIntegral.norm_integral_le_integral_norm hdt0
    have hint_c : IntervalIntegrable
        (fun s ↦ Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (WithLp.toLp 2
          ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
            (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp))) volume 0 dt :=
      ((C₁₂op.continuous.comp hT1_cont).norm.const_mul
        (Real.sqrt (gridStep M))).intervalIntegrable 0 dt
    calc Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M T_I
        ≤ Real.sqrt (gridStep M) * ∫ s in (0 : ℝ)..dt, cDiscNorm pbar (meanCoeff q) M
            (WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
              (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp)) :=
          mul_le_mul_of_nonneg_left hdisc_I (Real.sqrt_nonneg _)
      _ = ∫ s in (0 : ℝ)..dt, Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M
            (WithLp.toLp 2 ((NormedSpace.exp (((dt - s) : ℂ) • A₀) * B *
              (NormedSpace.exp ((s : ℂ) • A₀) - E₀ s)) *ᵥ z.ofLp)) := by
          rw [← intervalIntegral.integral_const_mul]
      _ ≤ ∫ _ in (0 : ℝ)..dt, C_I_term * dt ^ 2 * ‖w‖ :=
          intervalIntegral.integral_mono_on hdt0 hint_c intervalIntegrable_const fun s hs ↦
            norm_E2_TI_ptwise hpbar hq_cont hq_pos M hC_L (hconst M) hm w hs.1 hs.2 hdtT
      _ = C_I_term * dt ^ 3 * ‖w‖ := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hT2_bd : Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M T_II ≤
      C_II_term * dt ^ 3 * ‖w‖ := by
    let g_in : ℝ → ℝ → EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) := fun s u ↦
      WithLp.toLp 2 (((B * NormedSpace.exp (((s - u) : ℂ) • A₀) * B) *
        NormedSpace.exp ((u : ℂ) • Lt)) *ᵥ z.ofLp)
    have hg_in_cont : ∀ s : ℝ, Continuous (g_in s) := fun s ↦ by
      have heq : g_in s = fun u : ℝ ↦ Bop (NormedSpace.exp ((s - u) • A₀op)
          (Bop (NormedSpace.exp (u • Ltop) z))) := by
        funext u; dsimp only [g_in]
        rw [toLp_mulVec, map_mul, map_mul, map_mul, toEuclideanCLM_exp_sub_smul A₀ s u,
          toEuclideanCLM_exp_smul Lt u]; rfl
      rw [heq]
      have h1 : Continuous fun u : ℝ ↦ Bop (NormedSpace.exp (u • Ltop) z) :=
        Bop.continuous.comp ((ContinuousLinearMap.apply ℂ _ z).continuous.comp
          (differentiable_exp_smul_const ℝ Ltop).continuous)
      exact Bop.continuous.comp (((differentiable_exp_smul_const ℝ A₀op).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply h1)
    let J_in : ℝ → EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
      fun s ↦ ∫ u in (0 : ℝ)..s, g_in s u
    have hJ_eq : J_in = fun s : ℝ ↦
        Bop (WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • Lt) *ᵥ z.ofLp) -
          WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • A₀) *ᵥ z.ofLp)) := by
      funext s
      have hd1 := exp_smul_discWaveSystem_duhamel1_mulVec pbar q M s z
      have hi1 : IntervalIntegrable (fun u : ℝ ↦ WithLp.toLp 2
          ((NormedSpace.exp (((s - u) : ℂ) • A₀) * B *
            NormedSpace.exp ((u : ℂ) • Lt)) *ᵥ z.ofLp)) volume 0 s := by
        have heq : (fun u : ℝ ↦ WithLp.toLp 2 ((NormedSpace.exp (((s - u) : ℂ) • A₀) * B *
              NormedSpace.exp ((u : ℂ) • Lt)) *ᵥ z.ofLp)) =
            fun u : ℝ ↦ NormedSpace.exp ((s - u) • A₀op)
              (Bop (NormedSpace.exp (u • Ltop) z)) := by
          funext u; rw [toLp_mulVec, map_mul, map_mul, toEuclideanCLM_exp_sub_smul A₀ s u,
            toEuclideanCLM_exp_smul Lt u]; rfl
        rw [heq]
        have h1 : Continuous fun u : ℝ ↦ Bop (NormedSpace.exp (u • Ltop) z) :=
          Bop.continuous.comp ((ContinuousLinearMap.apply ℂ _ z).continuous.comp
            (differentiable_exp_smul_const ℝ Ltop).continuous)
        exact (((differentiable_exp_smul_const ℝ A₀op).continuous.comp
          (continuous_const.sub continuous_id)).clm_apply h1).intervalIntegrable 0 s
      have hsub : Bop (∫ u in (0 : ℝ)..s, WithLp.toLp 2
            ((NormedSpace.exp (((s - u) : ℂ) • A₀) * B *
              NormedSpace.exp ((u : ℂ) • Lt)) *ᵥ z.ofLp)) =
          Bop (WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • Lt) *ᵥ z.ofLp) -
            WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • A₀) *ᵥ z.ofLp)) :=
        congrArg Bop (eq_sub_of_add_eq' hd1.symm)
      have hcomm : Bop (∫ u in (0 : ℝ)..s, WithLp.toLp 2
            ((NormedSpace.exp (((s - u) : ℂ) • A₀) * B *
              NormedSpace.exp ((u : ℂ) • Lt)) *ᵥ z.ofLp)) =
          ∫ u in (0 : ℝ)..s, Bop (WithLp.toLp 2 ((NormedSpace.exp (((s - u) : ℂ) • A₀) * B *
            NormedSpace.exp ((u : ℂ) • Lt)) *ᵥ z.ofLp)) :=
        ((Bop.restrictScalars ℝ).intervalIntegral_comp_comm hi1).symm
      rw [hcomm] at hsub
      dsimp only [J_in]
      refine (intervalIntegral.integral_congr (μ := volume) fun u _ ↦ ?_).trans hsub
      apply WithLp.ofLp_injective 2
      change _ = (Bop _).ofLp
      rw [Matrix.ofLp_toEuclideanCLM, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc]
    have hJ_cont : Continuous J_in := by
      rw [hJ_eq]
      have heq : (fun s : ℝ ↦ Bop (WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • Lt) *ᵥ z.ofLp) -
            WithLp.toLp 2 (NormedSpace.exp ((s : ℂ) • A₀) *ᵥ z.ofLp))) =
          fun s : ℝ ↦ Bop (NormedSpace.exp (s • Ltop) z - NormedSpace.exp (s • A₀op) z) := by
        funext s; rw [toLp_mulVec, toLp_mulVec, toEuclideanCLM_exp_smul, toEuclideanCLM_exp_smul]
      rw [heq]
      exact Bop.continuous.comp
        (((ContinuousLinearMap.apply ℂ _ z).continuous.comp
            (differentiable_exp_smul_const ℝ Ltop).continuous).sub
          ((ContinuousLinearMap.apply ℂ _ z).continuous.comp
            (differentiable_exp_smul_const ℝ A₀op).continuous))
    have houter_cont : Continuous fun s : ℝ ↦
        Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) (NormedSpace.exp (((dt - s) : ℂ) • A₀))
          (J_in s) := by
      have heq : (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
            (NormedSpace.exp (((dt - s) : ℂ) • A₀)) (J_in s)) =
          fun s : ℝ ↦ NormedSpace.exp ((dt - s) • A₀op) (J_in s) := by
        funext s; rw [toEuclideanCLM_exp_sub_smul A₀ dt s]
      rw [heq]
      exact ((differentiable_exp_smul_const ℝ A₀op).continuous.comp
        (continuous_const.sub continuous_id)).clm_apply hJ_cont
    have hdisc_II : cDiscNorm pbar (meanCoeff q) M T_II ≤
        ∫ s in (0 : ℝ)..dt, cDiscNorm pbar (meanCoeff q) M (J_in s) := by
      have h1 : cDiscNorm pbar (meanCoeff q) M T_II ≤
          ∫ s in (0 : ℝ)..dt, cDiscNorm pbar (meanCoeff q) M
            (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
              (NormedSpace.exp (((dt - s) : ℂ) • A₀)) (J_in s)) := by
        have hC : C₁₂op T_II = ∫ s in (0 : ℝ)..dt, C₁₂op
            (Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ)
              (NormedSpace.exp (((dt - s) : ℂ) • A₀)) (J_in s)) :=
          ((C₁₂op.restrictScalars ℝ).intervalIntegral_comp_comm
            (houter_cont.intervalIntegrable 0 dt)).symm
        rw [cDiscNorm_def]; change ‖C₁₂op T_II‖ ≤ _; rw [hC]
        exact intervalIntegral.norm_integral_le_integral_norm hdt0
      refine h1.trans_eq (intervalIntegral.integral_congr fun s _ ↦ ?_)
      change cDiscNorm pbar (meanCoeff q) M (WithLp.toLp 2
        (NormedSpace.exp (((dt - s) : ℂ) • A₀) *ᵥ (J_in s).ofLp)) = _
      rw [← Complex.ofReal_sub]
      exact cDiscNorm_exp_freeDiscWaveSystem hpbar.le hq_pos M (dt - s) (J_in s)
    set U := dftModeMatrix M
    set Qfluct := diagGridMatrix (fluctPart q) M
    set l : Fin (gridSize M) → ℝ := fun i ↦ kssNode pbar (meanCoeff q) (waveFreq M i)
    have hl : ∀ i, 0 < l i := fun i ↦ kssNode_pos hpbar.le hq_pos _
    have hz_bd : Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M z ≤
        2 * C_I * ‖w‖ := by
      rw [← cContNorm_stateTrigInterp hpbar.le hq_pos.le M, ← stateFourierInterp_def]
      calc cContNorm pbar (meanCoeff q) (stateFourierInterp M hm_w 0 w)
          ≤ C_I * (‖w.1‖ + ‖w.2‖) := hinterp M w
        _ ≤ C_I * (2 * ‖w‖) := by
            gcongr; linarith [norm_fst_le w, norm_snd_le w]
        _ = 2 * C_I * ‖w‖ := by ring
    have hgin_bd : ∀ s ∈ Set.Icc (0 : ℝ) dt, ∀ u ∈ Set.Icc (0 : ℝ) s,
        Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (g_in s u) ≤
          C_II_term * dt * ‖w‖ := fun s hs u hu ↦ by
      set y := WithLp.toLp 2 (NormedSpace.exp ((u : ℂ) • Lt) *ᵥ z.ofLp)
      set y₁ : EuclideanSpace ℂ (Fin (gridSize M)) := WithLp.toLp 2 (y.ofLp ∘ Sum.inl)
      set K₁₂ := Uᴴ * diagonal (fun i ↦ (kssFun12 (s - u) (l i) : ℂ)) * U
      have hg_eq : g_in s u =
          inrCLM M (WithLp.toLp 2 ((Qfluct * K₁₂ * Qfluct) *ᵥ y₁.ofLp)) := by
        have hBFB : B * NormedSpace.exp (((s - u) : ℂ) • A₀) * B =
            Matrix.fromBlocks 0 0 (Qfluct * K₁₂ * Qfluct) 0 := by
          rw [← Complex.ofReal_sub, exp_smul_freeDiscWaveSystem hpbar.le hq_pos M (s - u),
            freeFourierMatrix_def, show B = fluctDiscWaveSystem q M from rfl,
            fluctDiscWaveSystem_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
          simp only [Matrix.zero_mul, Matrix.mul_zero, _root_.add_zero, _root_.zero_add,
            Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, K₁₂, U, Qfluct, l]
        apply WithLp.ofLp_injective 2
        dsimp only [g_in]
        rw [WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec (v := z.ofLp), hBFB,
          Matrix.fromBlocks_mulVec]
        ext a; rcases a with j | j <;> simp [inrCLM_apply, y₁, y]
      have hK_le : ‖WithLp.toLp 2 (K₁₂ *ᵥ (WithLp.toLp 2 (Qfluct *ᵥ y₁.ofLp)).ofLp)‖ ≤
          |s - u| * ‖WithLp.toLp 2 (Qfluct *ᵥ y₁.ofLp)‖ := by
        have hdiag := norm_fourierDiag_mulVec_le (fun i ↦ kssFun12 (s - u) (l i))
          (fun _ ↦ (1 : ℝ)) (c := |s - u|) (abs_nonneg _) (fun _ ↦ zero_le_one)
          (fun i ↦ by simpa using abs_kssFun12_le (hl i).le (dt := s - u))
          (WithLp.toLp 2 (Qfluct *ᵥ y₁.ofLp))
        have h1 : WithLp.toLp 2 ((Uᴴ * diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) *
            U) *ᵥ (WithLp.toLp 2 (Qfluct *ᵥ y₁.ofLp)).ofLp) =
            WithLp.toLp 2 (Qfluct *ᵥ y₁.ofLp) := by
          apply WithLp.ofLp_injective 2
          have hd1 : diagonal (fun _ : Fin (gridSize M) ↦ ((1 : ℝ) : ℂ)) = 1 := by
            ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          rw [WithLp.ofLp_toLp, hd1, Matrix.mul_one, dftModeMatrix_conjTranspose_mul_self,
            Matrix.one_mulVec]
        dsimp only [K₁₂, U] at h1 ⊢
        simpa only [h1] using hdiag
      have hQ1 : ‖WithLp.toLp 2 ((Qfluct * K₁₂ * Qfluct) *ᵥ y₁.ofLp)‖ ≤
          qInf ^ 2 * |s - u| * ‖y₁‖ := by
        have hQ_op : ∀ v : EuclideanSpace ℂ (Fin (gridSize M)),
            ‖WithLp.toLp 2 (Qfluct *ᵥ v.ofLp)‖ ≤ qInf * ‖v‖ := fun v ↦ by
          change ‖Matrix.toEuclideanCLM (n := _) (𝕜 := ℂ) Qfluct v‖ ≤ _
          exact (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
            (by rw [← Matrix.cstar_norm_def]; exact norm_diagGridMatrix_fluct_le hq_cont M)
            (norm_nonneg v))
        calc ‖WithLp.toLp 2 ((Qfluct * K₁₂ * Qfluct) *ᵥ y₁.ofLp)‖
            = ‖WithLp.toLp 2 (Qfluct *ᵥ (WithLp.toLp 2
                (K₁₂ *ᵥ (WithLp.toLp 2 (Qfluct *ᵥ y₁.ofLp)).ofLp)).ofLp)‖ := by
              congr 1; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ ≤ qInf * ‖WithLp.toLp 2 (K₁₂ *ᵥ (WithLp.toLp 2 (Qfluct *ᵥ y₁.ofLp)).ofLp)‖ :=
              hQ_op _
          _ ≤ qInf * (|s - u| * ‖WithLp.toLp 2 (Qfluct *ᵥ y₁.ofLp)‖) :=
              mul_le_mul_of_nonneg_left hK_le hqInf
          _ ≤ qInf * (|s - u| * (qInf * ‖y₁‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hQ_op y₁) (abs_nonneg _)) hqInf
          _ = qInf ^ 2 * |s - u| * ‖y₁‖ := by ring
      have hy₁_le : Real.sqrt (meanCoeff q) * ‖y₁‖ ≤
          Real.exp (κ * T) * cDiscNorm pbar (meanCoeff q) M z := by
        have h1 := norm_inl_le_inv_sqrt_cDiscNorm hpbar.le hq_pos M y
        have h2 := cDiscNorm_exp_discWaveSystem_le hpbar.le hq_cont hq_pos M u z
        have hu_abs : |u| ≤ T := by rw [abs_of_nonneg hu.1]; exact hu.2.trans (hs.2.trans hdtT)
        have hexp_u : Real.exp (κ * |u|) ≤ Real.exp (κ * T) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_abs (by positivity))
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hexp_u (cDiscNorm_nonneg _ _ _ _)))
      have hsr : 0 < Real.sqrt (meanCoeff q) := Real.sqrt_pos.mpr hq_pos
      have hy₁_inv : ‖y₁‖ ≤ (Real.sqrt (meanCoeff q))⁻¹ *
          (Real.exp (κ * T) * cDiscNorm pbar (meanCoeff q) M z) := by
        rw [← inv_mul_cancel_left₀ hsr.ne' ‖y₁‖]
        exact mul_le_mul_of_nonneg_left hy₁_le (inv_nonneg.mpr hsr.le)
      have hsu : |s - u| ≤ dt := by
        rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]; linarith [hu.1, hs.2]
      rw [hg_eq, cDiscNorm_inr_eq]
      calc Real.sqrt (gridStep M) * ‖WithLp.toLp 2 ((Qfluct * K₁₂ * Qfluct) *ᵥ y₁.ofLp)‖
          ≤ Real.sqrt (gridStep M) * (qInf ^ 2 * |s - u| * ‖y₁‖) :=
            mul_le_mul_of_nonneg_left hQ1 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (gridStep M) * (qInf ^ 2 * dt * ((Real.sqrt (meanCoeff q))⁻¹ *
              (Real.exp (κ * T) * cDiscNorm pbar (meanCoeff q) M z))) := by
            gcongr
        _ = Real.exp (κ * T) * (qInf ^ 2 / Real.sqrt (meanCoeff q)) * dt *
              (Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M z) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ Real.exp (κ * T) * (qInf ^ 2 / Real.sqrt (meanCoeff q)) * dt * (2 * C_I * ‖w‖) := by
            gcongr
        _ = C_II_term * dt * ‖w‖ := by dsimp only [C_II_term]; ring
    have hJ_bd : ∀ s ∈ Set.Icc (0 : ℝ) dt,
        Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (J_in s) ≤
          C_II_term * dt ^ 2 * ‖w‖ := fun s hs ↦ by
      have hdisc_J : cDiscNorm pbar (meanCoeff q) M (J_in s) ≤
          ∫ u in (0 : ℝ)..s, cDiscNorm pbar (meanCoeff q) M (g_in s u) := by
        have hC : C₁₂op (J_in s) = ∫ u in (0 : ℝ)..s, C₁₂op (g_in s u) :=
          ((C₁₂op.restrictScalars ℝ).intervalIntegral_comp_comm
            ((hg_in_cont s).intervalIntegrable 0 s)).symm
        rw [cDiscNorm_def]; change ‖C₁₂op (J_in s)‖ ≤ _; rw [hC]
        exact intervalIntegral.norm_integral_le_integral_norm hs.1
      have hint_u : IntervalIntegrable
          (fun u ↦ Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (g_in s u))
          volume 0 s :=
        ((C₁₂op.continuous.comp (hg_in_cont s)).norm.const_mul
          (Real.sqrt (gridStep M))).intervalIntegrable 0 s
      calc Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (J_in s)
          ≤ Real.sqrt (gridStep M) * ∫ u in (0 : ℝ)..s,
              cDiscNorm pbar (meanCoeff q) M (g_in s u) :=
            mul_le_mul_of_nonneg_left hdisc_J (Real.sqrt_nonneg _)
        _ = ∫ u in (0 : ℝ)..s,
              Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (g_in s u) := by
            rw [← intervalIntegral.integral_const_mul]
        _ ≤ ∫ _ in (0 : ℝ)..s, C_II_term * dt * ‖w‖ :=
            intervalIntegral.integral_mono_on hs.1 hint_u intervalIntegrable_const (hgin_bd s hs)
        _ = s * (C_II_term * dt * ‖w‖) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        _ ≤ dt * (C_II_term * dt * ‖w‖) := by gcongr; exact hs.2
        _ = C_II_term * dt ^ 2 * ‖w‖ := by ring
    have hint_s : IntervalIntegrable
        (fun s ↦ Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (J_in s))
        volume 0 dt :=
      ((C₁₂op.continuous.comp hJ_cont).norm.const_mul (Real.sqrt (gridStep M))).intervalIntegrable
        0 dt
    calc Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M T_II
        ≤ Real.sqrt (gridStep M) * ∫ s in (0 : ℝ)..dt, cDiscNorm pbar (meanCoeff q) M (J_in s) :=
          mul_le_mul_of_nonneg_left hdisc_II (Real.sqrt_nonneg _)
      _ = ∫ s in (0 : ℝ)..dt,
            Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (J_in s) := by
          rw [← intervalIntegral.integral_const_mul]
      _ ≤ ∫ _ in (0 : ℝ)..dt, C_II_term * dt ^ 2 * ‖w‖ :=
          intervalIntegral.integral_mono_on hdt0 hint_s intervalIntegrable_const hJ_bd
      _ = C_II_term * dt ^ 3 * ‖w‖ := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  calc Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M (T_I + T_II)
      ≤ Real.sqrt (gridStep M) * (cDiscNorm pbar (meanCoeff q) M T_I +
          cDiscNorm pbar (meanCoeff q) M T_II) :=
        mul_le_mul_of_nonneg_left (cDiscNorm_add_le _ _ _ _ _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M T_I +
          Real.sqrt (gridStep M) * cDiscNorm pbar (meanCoeff q) M T_II := by ring
    _ ≤ C_I_term * dt ^ 3 * ‖w‖ + C_II_term * dt ^ 3 * ‖w‖ := add_le_add hT1_bd hT2_bd
    _ = (C_I_term + C_II_term) * dt ^ 3 * ‖w‖ := by ring

end DuhamelKssAndE2

/-! ### 2. Consistency Theorems (`thmconsist_uniform` and `thmconsist`) -/

section Consistency

/-- Uniform-in-data consistency estimate for the 2-node block KSS method with constant
$p = \bar{p}$ and bandlimited $q$: the single-step truncation error in the $C$-norm satisfies
$\Delta t^{-1}\|\mathcal{I}_N S(\Delta t) w - \tilde{S}_N(\Delta t) w\|_C \le
(C_1 \Delta x^{m-1} + C_2 \Delta t^2) \|w\|_{H^{m+1}\times H^m}$. -/
theorem thmconsist_uniform (ωmax : ℕ) {pbar : ℝ} (hpbar : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q)
    (hq_pos : 0 < meanCoeff q) (hq_bl : IsBandLimited ωmax q)
    {m T : ℝ} (hm : 4 ≤ m) (hT : 0 < T) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ), 0 < dt → dt ≤ T →
      ∀ (w : WaveState m),
        (dt)⁻¹ * cContNorm pbar (meanCoeff q)
          (stateFourierInterp M (by linarith : 1 / 2 < m) 0
              (waveGroup pbar q hpbar hq_pos m dt w) -
            stateKssStepCont (fun _ ↦ pbar) q pbar (meanCoeff q) M dt
              (by linarith : 1 / 2 < m) 0 w) ≤
          (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * ‖w‖ := by
  obtain ⟨C₁, hC₁, hE1⟩ := norm_E1_le ωmax hpbar hq_cont hq_pos hq_bl hm (T := T)
  obtain ⟨C₂, hC₂, hE2⟩ := norm_E2_le hpbar hq_cont hq_pos (m := m) (T := T) (by linarith) hT
  refine ⟨C₁, C₂, hC₁, hC₂, fun M _ dt hdt hdtT w ↦ ?_⟩
  set hm_w : 1 / 2 < m := by linarith
  set Lt := discWaveSystem (fun _ ↦ pbar) q M
  set y := WithLp.toLp 2 (NormedSpace.exp ((dt : ℂ) • Lt) *ᵥ (stateRestrict M hm_w w).ofLp)
  have hsplit : stateFourierInterp M hm_w 0 (waveGroup pbar q hpbar hq_pos m dt w) -
      stateKssStepCont (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w 0 w =
      (stateFourierInterp M hm_w 0 (waveGroup pbar q hpbar hq_pos m dt w) -
          stateTrigInterp M 0 y) +
        stateTrigInterp M 0 (WithLp.toLp 2 ((NormedSpace.exp ((dt : ℂ) • Lt) -
          kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt) *ᵥ
          (stateRestrict M hm_w w).ofLp)) := by
    rw [stateKssStepCont_def]
    have hdiff : y - WithLp.toLp 2 ((NormedSpace.exp ((dt : ℂ) • Lt) -
          kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt) *ᵥ
          (stateRestrict M hm_w w).ofLp) =
        WithLp.toLp 2 (kssBlockMatrix (fun _ ↦ pbar) q pbar (meanCoeff q) M dt *ᵥ
          (stateRestrict M hm_w w).ofLp) := by
      apply WithLp.ofLp_injective 2; ext a; simp [y, Matrix.sub_mulVec]
    rw [← hdiff, stateTrigInterp_sub]; abel
  have hle : cContNorm pbar (meanCoeff q)
      (stateFourierInterp M hm_w 0 (waveGroup pbar q hpbar hq_pos m dt w) -
        stateKssStepCont (fun _ ↦ pbar) q pbar (meanCoeff q) M dt hm_w 0 w) ≤
      dt * ((C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * ‖w‖) := by
    rw [hsplit]
    calc cContNorm pbar (meanCoeff q) (_ + _)
        ≤ cContNorm pbar (meanCoeff q) _ + cContNorm pbar (meanCoeff q) _ :=
          cContNorm_add_le hpbar.le hq_pos.le _ _
      _ ≤ C₁ * dt * (gridStep M) ^ (m - 1) * ‖w‖ + C₂ * dt ^ 3 * ‖w‖ :=
          add_le_add (hE1 M dt hdt.le hdtT w) (hE2 M dt hdt.le hdtT w)
      _ = dt * ((C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * ‖w‖) := by ring
  calc (dt)⁻¹ * cContNorm pbar (meanCoeff q) _
      ≤ (dt)⁻¹ * (dt * ((C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * ‖w‖)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hdt.le)
    _ = (C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2) * ‖w‖ := inv_mul_cancel_left₀ hdt.ne' _

/-- Consistency of order $(2, m - 1)$ on $(0, T]$: for constant $p = \bar{p} > 0$,
bandlimited $q$ with $\bar{q} > 0$, $m \ge 4$, and $w \in H_p^{m+1} \times H_p^m$, the 2-node
block KSS method has local truncation error bounded by
$C_1 \Delta x^{m - 1} + C_2 \Delta t^2$. -/
theorem thmconsist (ωmax : ℕ) {pbar : ℝ} (hpbar : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ} (hq_cont : Continuous q)
    (hq_pos : 0 < meanCoeff q) (hq_bl : IsBandLimited ωmax q)
    {m T : ℝ} (hm : 4 ≤ m) (hT : 0 < T) (w : WaveState m) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ), 0 < dt → dt ≤ T →
      (dt)⁻¹ * cContNorm pbar (meanCoeff q)
        (stateFourierInterp M (by linarith : 1 / 2 < m) 0
            (waveGroup pbar q hpbar hq_pos m dt w) -
          stateKssStepCont (fun _ ↦ pbar) q pbar (meanCoeff q) M dt
            (by linarith : 1 / 2 < m) 0 w) ≤
        C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2 := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hunif⟩ := thmconsist_uniform ωmax hpbar hq_cont hq_pos hq_bl hm hT
  refine ⟨C₁ * ‖w‖, C₂ * ‖w‖, mul_nonneg hC₁ (norm_nonneg w), mul_nonneg hC₂ (norm_nonneg w),
    fun M _ dt hdt hdtT ↦ ?_⟩
  exact (hunif M dt hdt hdtT w).trans_eq (by ring)

end Consistency

end Papers.arxiv_2301_08316
