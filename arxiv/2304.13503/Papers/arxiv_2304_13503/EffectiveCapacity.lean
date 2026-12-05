module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Bouteggui, Fatiha Merazka, Gunes
   Karabulut Kurt, "Effective Capacity Analysis of H-ARQ Assisted Cooperative Communication
   Systems", arXiv:2304.13503 (v1), https://arxiv.org/abs/2304.13503. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2304.13503/README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Effective Capacity of Cooperative Communication Systems with Retransmission Schemes

Formalization of the recurrence-relation effective capacity framework, its Perron–Frobenius
asymptotic limit, and its block companion transition MGF matrices for cooperative communication
systems with selective decode-and-forward relaying under Strategy I (lossless ARQ) and
Strategy II (truncated HARQ-RR / HARQ-IR), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.13503».transitionMGFEntry`,
  `Papers.«arxiv-2304.13503».transitionMGFMatrix`,
  `Papers.«arxiv-2304.13503».trajectoryMode`,
  `Papers.«arxiv-2304.13503».cumulativeMGF`,
  `Papers.«arxiv-2304.13503».effectiveCapacity`,
  `Papers.«arxiv-2304.13503».finiteEffectiveCapacity`,
  `Papers.«arxiv-2304.13503».theorem1_effectiveCapacity_tendsto`:
  multi-mode retransmission MGF matrix, cumulative MGF recurrence and trajectory path-sum
  identity, and Perron–Frobenius convergence of finite-horizon effective capacity to
  $C_{\mathrm{eff}} = -\ln(\lambda_+) / \theta$.
* `Papers.«arxiv-2304.13503».strategyITransitionProb`,
  `Papers.«arxiv-2304.13503».strategyIMatrix`,
  `Papers.«arxiv-2304.13503».corollary1_strategyI_matrix`,
  `Papers.«arxiv-2304.13503».strategyIMatrix_isIrreducible`,
  `Papers.«arxiv-2304.13503».corollary1_strategyI_effectiveCapacity_pos`,
  `Papers.«arxiv-2304.13503».corollary1_strategyI_tendsto`:
  two-mode lossless ARQ block companion matrix, irreducibility, strict positivity of effective
  capacity, and asymptotic convergence.
* `Papers.«arxiv-2304.13503».strategyIITransitionProb`,
  `Papers.«arxiv-2304.13503».strategyIIMatrix`,
  `Papers.«arxiv-2304.13503».corollary2_strategyII_matrix`,
  `Papers.«arxiv-2304.13503».strategyIIMatrix_isIrreducible`,
  `Papers.«arxiv-2304.13503».corollary2_strategyII_effectiveCapacity_pos`,
  `Papers.«arxiv-2304.13503».corollary2_strategyII_tendsto`,
  `Papers.«arxiv-2304.13503».strategyIIMatrix_example1`,
  `Papers.«arxiv-2304.13503».strategyIIMatrix_example2`,
  `Papers.«arxiv-2304.13503».strategyIIMatrix_example3`,
  `Papers.«arxiv-2304.13503».strategyIIMatrix_example4`:
  general $M \times (N + 1)$-mode truncated HARQ block companion matrix, irreducibility, strict
  positivity, asymptotic convergence, and explicit matrix instantiations for
  $(M, N) \in \{(1, 1), (1, 2), (2, 1), (2, 2)\}$.

## Source correspondence

All labels below refer to `EC_HARQ_Paper_one_colum.tex`
(`arXiv:2304.13503v1`, Sections III and IV):
* `\label{Thm1}`, `\label{Eq2}`, `\label{Eq3}`, `\label{AAA}`:
  `transitionMGFEntry`, `transitionMGFMatrix`, `cumulativeMGF`, `cumulativeMGF_succ`,
  `cumulativeMGF_eq_trajectory_sum`, `effectiveCapacity`, `finiteEffectiveCapacity`,
  `theorem1_effectiveCapacity_tendsto`.
* `\label{Cr1}`, `\label{CC_Mat1}`: `strategyITransitionProb`, `strategyIMatrix`,
  `corollary1_strategyI_matrix`, `strategyIMatrix_symmetric`, `strategyIMatrix_isIrreducible`,
  `corollary1_strategyI_effectiveCapacity_pos`, `corollary1_strategyI_tendsto`.
* `\label{Cr2}`: `strategyIITransitionProb`, `strategyIIMatrix`, `corollary2_strategyII_matrix`,
  `strategyIIMatrix_isIrreducible`, `corollary2_strategyII_effectiveCapacity_pos`,
  `corollary2_strategyII_tendsto`.
* Section IV-B worked examples (`\label{A_1_2}`, `\label{A_2_1}`, `\label{A_2_2}`):
  `strategyIIMatrix_example1`, `strategyIIMatrix_example1_eq_strategyIMatrix`,
  `strategyIIMatrix_example2`, `strategyIIMatrix_example3`, `strategyIIMatrix_example4`.
-/

public section

namespace Papers.arxiv_2304_13503

open Filter Finset Matrix Topology
open scoped NNReal

section GeneralEffectiveCapacity

/-- Moment-generating transition entry
$\alpha_{\tilde{s}s} = \sum_{v=0}^{v_{\max}} P_{v\tilde{s}s} e^{-\theta v R}$
from communication mode $\tilde{s}$ to mode $s$. -/
noncomputable def transitionMGFEntry {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (sTilde s : Fin L) : ℝ :=
  ∑ v : Fin (vMax + 1), P v sTilde s * Real.exp (-θ * (v : ℝ) * R)

@[simp] lemma transitionMGFEntry_apply {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (sTilde s : Fin L) :
    transitionMGFEntry vMax P θ R sTilde s =
      ∑ v : Fin (vMax + 1), P v sTilde s * Real.exp (-θ * (v : ℝ) * R) := by
  unfold transitionMGFEntry; rfl

/-- Block companion transition MGF matrix $\mathbf{A}$ with $(s, \tilde{s})$-entry
$\alpha_{\tilde{s}s}$. -/
noncomputable def transitionMGFMatrix {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun s sTilde ↦ transitionMGFEntry vMax P θ R sTilde s

@[simp] lemma transitionMGFMatrix_apply {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (s sTilde : Fin L) :
    transitionMGFMatrix vMax P θ R s sTilde = transitionMGFEntry vMax P θ R sTilde s := by
  unfold transitionMGFMatrix; rfl

/-- Nonnegativity of `transitionMGFEntry` for entrywise nonnegative transition probabilities. -/
theorem transitionMGFEntry_nonneg {L : ℕ} (vMax : ℕ)
    {P : Fin (vMax + 1) → Fin L → Fin L → ℝ} (hP : ∀ v sTilde s, 0 ≤ P v sTilde s)
    (θ R : ℝ) (sTilde s : Fin L) :
    0 ≤ transitionMGFEntry vMax P θ R sTilde s :=
  sum_nonneg fun v _ ↦ mul_nonneg (hP v sTilde s) (Real.exp_nonneg _)

/-- Entrywise nonnegativity of `transitionMGFMatrix` for nonnegative transition probabilities. -/
theorem transitionMGFMatrix_nonneg {L : ℕ} (vMax : ℕ)
    {P : Fin (vMax + 1) → Fin L → Fin L → ℝ} (hP : ∀ v sTilde s, 0 ≤ P v sTilde s)
    (θ R : ℝ) (s sTilde : Fin L) :
    0 ≤ transitionMGFMatrix vMax P θ R s sTilde :=
  transitionMGFEntry_nonneg vMax hP θ R sTilde s

/-- At $\theta = 0$, `transitionMGFEntry` reduces to the total transition probability
$\sum_{v=0}^{v_{\max}} P_{v\tilde{s}s}$. -/
theorem transitionMGFEntry_zero_theta {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (R : ℝ) (sTilde s : Fin L) :
    transitionMGFEntry vMax P 0 R sTilde s = ∑ v : Fin (vMax + 1), P v sTilde s := by
  simp only [transitionMGFEntry_apply, neg_zero, zero_mul, Real.exp_zero, mul_one]

/-- Monotonicity of `transitionMGFEntry` in the QoS exponent $\theta$ for $R \ge 0$. -/
theorem transitionMGFEntry_anti_theta {L : ℕ} (vMax : ℕ)
    {P : Fin (vMax + 1) → Fin L → Fin L → ℝ} (hP : ∀ v sTilde s, 0 ≤ P v sTilde s)
    {R θ₁ θ₂ : ℝ} (hR : 0 ≤ R) (hθ : θ₁ ≤ θ₂) (sTilde s : Fin L) :
    transitionMGFEntry vMax P θ₂ R sTilde s ≤ transitionMGFEntry vMax P θ₁ R sTilde s := by
  refine sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (hP v sTilde s)
  refine Real.exp_le_exp.mpr ?_
  have hv : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v.val
  have h1 : θ₁ * (v : ℝ) ≤ θ₂ * (v : ℝ) := mul_le_mul_of_nonneg_right hθ hv
  have h2 : θ₁ * (v : ℝ) * R ≤ θ₂ * (v : ℝ) * R := mul_le_mul_of_nonneg_right h1 hR
  linarith

/-- Sequence of communication modes along a $k$-step trajectory starting at $s_0$ with
step-by-step packet rewards and successor modes $\omega$. -/
def trajectoryMode {L vMax k : ℕ} (s₀ : Fin L)
    (ω : Fin k → Fin (vMax + 1) × Fin L) : Fin (k + 1) → Fin L :=
  Fin.cases s₀ (fun t ↦ (ω t).2)

@[simp] lemma trajectoryMode_zero {L vMax k : ℕ} (s₀ : Fin L)
    (ω : Fin k → Fin (vMax + 1) × Fin L) :
    trajectoryMode s₀ ω 0 = s₀ := by
  unfold trajectoryMode; rfl

@[simp] lemma trajectoryMode_succ {L vMax k : ℕ} (s₀ : Fin L)
    (ω : Fin k → Fin (vMax + 1) × Fin L) (t : Fin k) :
    trajectoryMode s₀ ω t.succ = (ω t).2 := by
  unfold trajectoryMode; rfl

/-- $k$-step cumulative moment-generating function
$M_k(s_0) = \sum_{s} (\mathbf{A}^k)_{s, s_0}$ starting from initial communication mode $s_0$. -/
noncomputable def cumulativeMGF {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (k : ℕ) (s₀ : Fin L) : ℝ :=
  ∑ s : Fin L, (transitionMGFMatrix vMax P θ R ^ k) s s₀

@[simp] lemma cumulativeMGF_apply {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (k : ℕ) (s₀ : Fin L) :
    cumulativeMGF vMax P θ R k s₀ =
      ∑ s : Fin L, (transitionMGFMatrix vMax P θ R ^ k) s s₀ := by
  unfold cumulativeMGF; rfl

/-- Base value $M_0(s_0) = 1$ of `cumulativeMGF` at $k = 0$. -/
theorem cumulativeMGF_zero {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (s₀ : Fin L) :
    cumulativeMGF vMax P θ R 0 s₀ = 1 := by
  rw [cumulativeMGF_apply, pow_zero, Fintype.sum_eq_single s₀]
  · simp
  · intro s hs; simp [Matrix.one_apply_ne hs]

/-- One-step recurrence relation $M_{k+1}(s_0) = \sum_{s} \alpha_{s_0 s} M_k(s)$ for
`cumulativeMGF`. -/
theorem cumulativeMGF_succ {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (k : ℕ) (s₀ : Fin L) :
    cumulativeMGF vMax P θ R (k + 1) s₀ =
      ∑ s : Fin L, transitionMGFEntry vMax P θ R s₀ s * cumulativeMGF vMax P θ R k s := by
  rw [cumulativeMGF_apply, pow_succ]
  simp_rw [Matrix.mul_apply, cumulativeMGF_apply, transitionMGFMatrix_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  ring

/-- Matrix-vector form $M_k = (\mathbf{A}^\top)^k \mathbf{1}$ of `cumulativeMGF`. -/
theorem cumulativeMGF_eq_mulVec {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (k : ℕ) (s₀ : Fin L) :
    cumulativeMGF vMax P θ R k s₀ =
      (((transitionMGFMatrix vMax P θ R)ᵀ ^ k) *ᵥ fun _ ↦ 1) s₀ := by
  rw [cumulativeMGF_apply, ← Matrix.transpose_pow, Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.transpose_apply, mul_one]

/-- Path-sum expansion of `cumulativeMGF` over all $k$-step mode-reward trajectories starting
at $s_0$. -/
theorem cumulativeMGF_eq_trajectory_sum {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (k : ℕ) (s₀ : Fin L) :
    cumulativeMGF vMax P θ R k s₀ =
      ∑ ω : Fin k → Fin (vMax + 1) × Fin L,
        (∏ t : Fin k, P (ω t).1 (trajectoryMode s₀ ω t.castSucc) (ω t).2) *
          Real.exp (-θ * R * ∑ t : Fin k, ((ω t).1 : ℝ)) := by
  induction k generalizing s₀ with
  | zero =>
    rw [cumulativeMGF_zero, Fintype.sum_eq_single (fun i : Fin 0 ↦ Fin.elim0 i)]
    · simp
    · intro ω hω; exact False.elim (hω (Subsingleton.elim _ _))
  | succ k ih =>
    rw [cumulativeMGF_succ,
      ← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Fin (vMax + 1) × Fin L)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [transitionMGFEntry_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v₀ _ ↦ sum_congr rfl fun s₁ _ ↦ ?_
    rw [ih s₁, mul_sum]
    refine sum_congr rfl fun ω' _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.castSucc_zero, trajectoryMode_zero]
    have hstep : ∀ t : Fin k,
        trajectoryMode s₀ (Fin.cons (v₀, s₁) ω') t.succ.castSucc =
          trajectoryMode s₁ ω' t.castSucc := fun t ↦ by
      rcases t with ⟨_ | j, hj⟩ <;> rfl
    simp_rw [hstep]
    have hexp : Real.exp (-θ * R * ((v₀ : ℝ) + ∑ t : Fin k, ((ω' t).1 : ℝ))) =
        Real.exp (-θ * (v₀ : ℝ) * R) * Real.exp (-θ * R * ∑ t : Fin k, ((ω' t).1 : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring

/-- Effective capacity $C_{\mathrm{eff}} = -\ln(\lambda_+) / \theta$ associated with a finite
real square matrix $\mathbf{A}$ and QoS exponent $\theta$. -/
noncomputable def effectiveCapacity {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (θ : ℝ) : ℝ :=
  -Real.log A.realSpectralRadius / θ

@[simp] lemma effectiveCapacity_apply {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) (θ : ℝ) :
    effectiveCapacity A θ = -Real.log A.realSpectralRadius / θ := by
  unfold effectiveCapacity; rfl

/-- Finite-horizon ($k$-step) effective capacity $-\ln(M_k(s_0)) / (\theta k)$ starting from
initial communication mode $s_0$. -/
noncomputable def finiteEffectiveCapacity {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (k : ℕ) (s₀ : Fin L) : ℝ :=
  -Real.log (cumulativeMGF vMax P θ R k s₀) / (θ * (k : ℝ))

@[simp] lemma finiteEffectiveCapacity_apply {L : ℕ} (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) (θ R : ℝ) (k : ℕ) (s₀ : Fin L) :
    finiteEffectiveCapacity vMax P θ R k s₀ =
      -Real.log (cumulativeMGF vMax P θ R k s₀) / (θ * (k : ℝ)) := by
  unfold finiteEffectiveCapacity; rfl

/-- Strict positivity of `effectiveCapacity` when $\theta > 0$ and $0 < \lambda_+ < 1$. -/
theorem effectiveCapacity_pos_of_realSpectralRadius_lt_one {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hpos : 0 < A.realSpectralRadius) (hlt : A.realSpectralRadius < 1) :
    0 < effectiveCapacity A θ := by
  rw [effectiveCapacity_apply]
  exact div_pos (neg_pos.mpr (Real.log_neg hpos hlt)) hθ

/-- Zero effective capacity when $\lambda_+ = 1$. -/
theorem effectiveCapacity_eq_zero_of_realSpectralRadius_eq_one {L : ℕ}
    {A : Matrix (Fin L) (Fin L) ℝ} (h1 : A.realSpectralRadius = 1) (θ : ℝ) :
    effectiveCapacity A θ = 0 := by
  simp only [effectiveCapacity_apply, h1, Real.log_one, neg_zero, zero_div]

/-- Transpose invariance of `effectiveCapacity`. -/
theorem effectiveCapacity_transpose {L : ℕ}
    (A : Matrix (Fin L) (Fin L) ℝ) (θ : ℝ) :
    effectiveCapacity Aᵀ θ = effectiveCapacity A θ := by
  simp only [effectiveCapacity_apply, Matrix.realSpectralRadius_transpose]

private lemma pow_nonneg_of_nonneg {L : ℕ} {B : Matrix (Fin L) (Fin L) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) (i j : Fin L) : 0 ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (hB m j)

private lemma pow_mulVec_mono {L : ℕ} {B : Matrix (Fin L) (Fin L) ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) {u v : Fin L → ℝ} (huv : ∀ i, u i ≤ v i) (i : Fin L) :
    ((B ^ k) *ᵥ u) i ≤ ((B ^ k) *ᵥ v) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (huv j) (pow_nonneg_of_nonneg hB k i j)

private lemma pow_mulVec_smul_eigenvector {L : ℕ} {B : Matrix (Fin L) (Fin L) ℝ} {r c : ℝ}
    {w : Fin L → ℝ} (hBw : B *ᵥ w = r • w) (k : ℕ) :
    (B ^ k) *ᵥ (c • w) = (c * r ^ k) • w := by
  induction k with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBw, smul_smul]
    congr 1
    ring

private lemma realSpectralRadius_pos_of_isIrreducible {L : ℕ} [NeZero L]
    {A : Matrix (Fin L) (Fin L) ℝ} (hIrr : A.IsIrreducible) :
    0 < A.realSpectralRadius := by
  obtain ⟨r, hr, v, hv, hAv⟩ := hIrr.exists_mulVec_eq_smul
  have hr_eq : A.realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hIrr.nonneg hv hAv
  rwa [hr_eq]

private lemma realSpectralRadius_le_l1OpNorm {L : ℕ} (A : Matrix (Fin L) (Fin L) ℝ) :
    A.realSpectralRadius ≤ A.l1OpNorm := by
  refine le_of_tendsto (Matrix.tendsto_l1OpNorm_pow_one_div_realSpectralRadius A) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow_le : (A ^ k).l1OpNorm ≤ A.l1OpNorm ^ k := by
    clear hk hk_pos
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.l1OpNorm_eq_sup_sum]
      norm_cast
      rw [Finset.sup_le_iff]
      intro j _
      rw [Fintype.sum_eq_single j (fun i hi ↦ by simp [Matrix.one_apply_ne hi])]
      simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (Matrix.l1OpNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (Matrix.l1OpNorm_nonneg A))
  have hrpow := Real.rpow_le_rpow (Matrix.l1OpNorm_nonneg _) hpow_le
    (one_div_nonneg.mpr hk_pos.le)
  rwa [← Real.rpow_natCast A.l1OpNorm k, ← Real.rpow_mul (Matrix.l1OpNorm_nonneg A),
    mul_one_div_cancel hk_pos.ne', Real.rpow_one] at hrpow

/-- Asymptotic convergence of the finite-horizon effective capacity $-\ln(M_k(s_0)) / (\theta k)$
to $C_{\mathrm{eff}} = -\ln(\lambda_+) / \theta$ as $k \to \infty$ for every initial communication
mode $s_0$, whenever $\theta \ne 0$ and the transition MGF matrix $\mathbf{A}$ is irreducible. -/
theorem theorem1_effectiveCapacity_tendsto {L : ℕ} [NeZero L] (vMax : ℕ)
    (P : Fin (vMax + 1) → Fin L → Fin L → ℝ) {θ R : ℝ} (hθ : θ ≠ 0)
    (hIrr : (transitionMGFMatrix vMax P θ R).IsIrreducible) (s₀ : Fin L) :
    Tendsto (fun k : ℕ ↦ finiteEffectiveCapacity vMax P θ R k s₀)
      atTop (𝓝 (effectiveCapacity (transitionMGFMatrix vMax P θ R) θ)) := by
  set A := transitionMGFMatrix vMax P θ R
  have hIrrT : Aᵀ.IsIrreducible := hIrr.transpose
  obtain ⟨r, hr, w, hw, hAw⟩ := hIrrT.exists_mulVec_eq_smul
  have hr_eq : A.realSpectralRadius = r := by
    rw [← Matrix.realSpectralRadius_transpose]
    exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hIrrT.nonneg hw hAw
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  let wMax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  have hwMax_pos : 0 < wMax := lt_of_lt_of_le (hw 0) (Finset.le_sup' w (mem_univ 0))
  set c₁ : ℝ := wMax⁻¹
  set c₂ : ℝ := wMin⁻¹
  have hc₁_pos : 0 < c₁ := inv_pos.mpr hwMax_pos
  have hc₂_pos : 0 < c₂ := inv_pos.mpr hwMin_pos
  have hlow_vec : ∀ i : Fin L, (c₁ • w) i ≤ (1 : Fin L → ℝ) i := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, c₁]
    rw [inv_mul_le_iff₀ hwMax_pos, mul_one]
    exact Finset.le_sup' w (mem_univ i)
  have hhigh_vec : ∀ i : Fin L, (1 : Fin L → ℝ) i ≤ (c₂ • w) i := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, c₂]
    rw [le_inv_mul_iff₀ hwMin_pos, mul_one]
    exact Finset.inf'_le w (mem_univ i)
  have hsandwich : ∀ k : ℕ,
      c₁ * w s₀ * r ^ k ≤ cumulativeMGF vMax P θ R k s₀ ∧
        cumulativeMGF vMax P θ R k s₀ ≤ c₂ * w s₀ * r ^ k := fun k ↦ by
    rw [cumulativeMGF_eq_mulVec]
    have h1 := pow_mulVec_mono hIrrT.nonneg k hlow_vec s₀
    have h2 := pow_mulVec_mono hIrrT.nonneg k hhigh_vec s₀
    rw [pow_mulVec_smul_eigenvector hAw k, Pi.smul_apply, smul_eq_mul] at h1 h2
    dsimp only [A] at h1 h2
    change c₁ * r ^ k * w s₀ ≤ ((transitionMGFMatrix vMax P θ R)ᵀ ^ k *ᵥ fun _ ↦ 1) s₀ at h1
    change ((transitionMGFMatrix vMax P θ R)ᵀ ^ k *ᵥ fun _ ↦ 1) s₀ ≤ c₂ * r ^ k * w s₀ at h2
    exact ⟨by linarith [show c₁ * w s₀ * r ^ k = c₁ * r ^ k * w s₀ by ring],
      by linarith [show c₂ * w s₀ * r ^ k = c₂ * r ^ k * w s₀ by ring]⟩
  have hlim_aux : ∀ a : ℝ,
      Tendsto (fun k : ℕ ↦ -((a + (k : ℝ) * Real.log r) / (θ * (k : ℝ))))
        atTop (𝓝 (-Real.log r / θ)) := fun a ↦ by
    have h0 : Tendsto (fun k : ℕ ↦ a / (θ * (k : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (a / θ) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact h1.congr fun k ↦ by ring
    have hlim' : Tendsto (fun k : ℕ ↦ -(a / (θ * (k : ℝ)) + Real.log r / θ))
        atTop (𝓝 (-Real.log r / θ)) := by
      simpa only [zero_add, neg_div] using (h0.add tendsto_const_nhds).neg
    refine hlim'.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hθ, hk_ne]
  have hlog_bound : ∀ k : ℕ, 1 ≤ k →
      Real.log (c₁ * w s₀) + (k : ℝ) * Real.log r ≤
        Real.log (cumulativeMGF vMax P θ R k s₀) ∧
      Real.log (cumulativeMGF vMax P θ R k s₀) ≤
        Real.log (c₂ * w s₀) + (k : ℝ) * Real.log r := fun k _ ↦ by
    obtain ⟨hlo, hhi⟩ := hsandwich k
    have hc₁w : 0 < c₁ * w s₀ := mul_pos hc₁_pos (hw s₀)
    have hc₂w : 0 < c₂ * w s₀ := mul_pos hc₂_pos (hw s₀)
    have hrk : 0 < r ^ k := pow_pos hr k
    have hM_pos : 0 < cumulativeMGF vMax P θ R k s₀ := (mul_pos hc₁w hrk).trans_le hlo
    have hlog1 := Real.log_le_log (mul_pos hc₁w hrk) hlo
    have hlog2 := Real.log_le_log hM_pos hhi
    rw [Real.log_mul hc₁w.ne' hrk.ne', Real.log_pow] at hlog1
    rw [Real.log_mul hc₂w.ne' hrk.ne', Real.log_pow] at hlog2
    exact ⟨hlog1, hlog2⟩
  rw [effectiveCapacity_apply, hr_eq]
  rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hlim_aux (Real.log (c₁ * w s₀))) (hlim_aux (Real.log (c₂ * w s₀))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hθk_neg : θ * (k : ℝ) < 0 := mul_neg_of_neg_of_pos hθ_neg (Nat.cast_pos.mpr hk)
      simp only [finiteEffectiveCapacity_apply, neg_div]
      exact neg_le_neg (div_le_div_of_nonpos_of_le hθk_neg.le (hlog_bound k hk).1)
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hθk_neg : θ * (k : ℝ) < 0 := mul_neg_of_neg_of_pos hθ_neg (Nat.cast_pos.mpr hk)
      simp only [finiteEffectiveCapacity_apply, neg_div]
      exact neg_le_neg (div_le_div_of_nonpos_of_le hθk_neg.le (hlog_bound k hk).2)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hlim_aux (Real.log (c₂ * w s₀))) (hlim_aux (Real.log (c₁ * w s₀))) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hθk_pos : 0 < θ * (k : ℝ) := mul_pos hθ_pos (Nat.cast_pos.mpr hk)
      simp only [finiteEffectiveCapacity_apply, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right (hlog_bound k hk).2 hθk_pos.le)
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hθk_pos : 0 < θ * (k : ℝ) := mul_pos hθ_pos (Nat.cast_pos.mpr hk)
      simp only [finiteEffectiveCapacity_apply, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right (hlog_bound k hk).1 hθk_pos.le)

end GeneralEffectiveCapacity

section StrategyI

/-- Two-mode transition probabilities $P_{v\tilde{s}s}$ ($v \in \{0, 1\}$,
$\tilde{s}, s \in \{0, 1\}$) for Strategy I (lossless ARQ cooperative communication). -/
def strategyITransitionProb (Qsd Qsr Qrd Psd Psr Prd : ℝ) (v sTilde s : Fin 2) : ℝ :=
  match v.val, sTilde.val, s.val with
  | 0, 0, 0 => Qsd * Qsr
  | 1, 0, 0 => Psd
  | 0, 0, 1 => Psr * Qsd
  | 1, 1, 0 => Prd
  | 0, 1, 1 => Qrd
  | _, _, _ => 0

@[simp] lemma strategyITransitionProb_apply (Qsd Qsr Qrd Psd Psr Prd : ℝ)
    (v sTilde s : Fin 2) :
    strategyITransitionProb Qsd Qsr Qrd Psd Psr Prd v sTilde s =
      match v.val, sTilde.val, s.val with
      | 0, 0, 0 => Qsd * Qsr
      | 1, 0, 0 => Psd
      | 0, 0, 1 => Psr * Qsd
      | 1, 1, 0 => Prd
      | 0, 1, 1 => Qrd
      | _, _, _ => 0 := by
  unfold strategyITransitionProb; rfl

/-- Closed-form $2 \times 2$ block companion matrix $\mathbf{A}$ for Strategy I. -/
noncomputable def strategyIMatrix (Qsd Qsr Qrd Psd Psr Prd θ R : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![Qsd * Qsr + Psd * Real.exp (-θ * R), Prd * Real.exp (-θ * R);
     Psr * Qsd,                          Qrd]

@[simp] lemma strategyIMatrix_apply (Qsd Qsr Qrd Psd Psr Prd θ R : ℝ) (s sTilde : Fin 2) :
    strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R s sTilde =
      (!![Qsd * Qsr + Psd * Real.exp (-θ * R), Prd * Real.exp (-θ * R);
          Psr * Qsd,                          Qrd] : Matrix (Fin 2) (Fin 2) ℝ) s sTilde := by
  unfold strategyIMatrix; rfl

/-- Identification of the two-mode transition MGF matrix for Strategy I with
`strategyIMatrix`. -/
theorem corollary1_strategyI_matrix (Qsd Qsr Qrd Psd Psr Prd θ R : ℝ) :
    transitionMGFMatrix 1 (strategyITransitionProb Qsd Qsr Qrd Psd Psr Prd) θ R =
      strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R := by
  ext s sTilde
  fin_cases s <;> fin_cases sTilde <;>
    simp [transitionMGFMatrix_apply, transitionMGFEntry_apply, Fin.sum_univ_two,
      strategyITransitionProb_apply, strategyIMatrix_apply]

/-- Symmetric-channel specialization of `strategyIMatrix`. -/
theorem strategyIMatrix_symmetric (Q P θ R : ℝ) :
    strategyIMatrix Q Q Q P P P θ R =
      !![Q ^ 2 + P * Real.exp (-θ * R), P * Real.exp (-θ * R);
         P * Q,                        Q] := by
  ext s sTilde
  fin_cases s <;> fin_cases sTilde <;> simp [strategyIMatrix_apply, sq]

private lemma strategyIMatrix_nonneg_of_nonneg {Qsd Qsr Qrd Psd Psr Prd θ R : ℝ}
    (hQsd : 0 ≤ Qsd) (hQsr : 0 ≤ Qsr) (hQrd : 0 ≤ Qrd)
    (hPsd : 0 ≤ Psd) (hPsr : 0 ≤ Psr) (hPrd : 0 ≤ Prd) (s sTilde : Fin 2) :
    0 ≤ strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R s sTilde := by
  fin_cases s <;> fin_cases sTilde <;> simp only [strategyIMatrix_apply]
  · exact add_nonneg (mul_nonneg hQsd hQsr) (mul_nonneg hPsd (Real.exp_nonneg _))
  · exact mul_nonneg hPrd (Real.exp_nonneg _)
  · exact mul_nonneg hPsr hQsd
  · exact hQrd

/-- Irreducibility of `strategyIMatrix` whenever $Q_{sd}, P_{sr}, P_{rd} > 0$ and the remaining
transition parameters are nonnegative. -/
theorem strategyIMatrix_isIrreducible {Qsd Qsr Qrd Psd Psr Prd θ R : ℝ}
    (hQsd : 0 < Qsd) (hQsr : 0 ≤ Qsr) (hQrd : 0 ≤ Qrd)
    (hPsd : 0 ≤ Psd) (hPsr : 0 < Psr) (hPrd : 0 < Prd) :
    (strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R).IsIrreducible := by
  set A := strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R
  have h01 : 0 < A 0 1 := by
    simp only [A, strategyIMatrix_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    exact mul_pos hPrd (Real.exp_pos _)
  have h10 : 0 < A 1 0 := by
    simp only [A, strategyIMatrix_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one]
    exact mul_pos hPsr hQsd
  let p01 : @Quiver.Path (Fin 2) A.toQuiver 0 1 :=
    @Quiver.Path.cons (Fin 2) A.toQuiver 0 0 1 (@Quiver.Path.nil (Fin 2) A.toQuiver 0) ⟨h01⟩
  let p10 : @Quiver.Path (Fin 2) A.toQuiver 1 0 :=
    @Quiver.Path.cons (Fin 2) A.toQuiver 1 1 0 (@Quiver.Path.nil (Fin 2) A.toQuiver 1) ⟨h10⟩
  refine ⟨strategyIMatrix_nonneg_of_nonneg hQsd.le hQsr hQrd hPsd hPsr.le hPrd.le, ?_⟩
  intro u v
  fin_cases u <;> fin_cases v
  · exact ⟨@Quiver.Path.comp (Fin 2) A.toQuiver 0 1 0 p01 p10,
      by rw [@Quiver.Path.length_comp (Fin 2) A.toQuiver]; simp [p01, p10]⟩
  · exact ⟨p01, by simp [p01]⟩
  · exact ⟨p10, by simp [p10]⟩
  · exact ⟨@Quiver.Path.comp (Fin 2) A.toQuiver 1 0 1 p10 p01,
      by rw [@Quiver.Path.length_comp (Fin 2) A.toQuiver]; simp [p10, p01]⟩

private lemma strategyIMatrix_l1OpNorm_lt_one {Qsd Qsr Qrd Psd Psr Prd θ R : ℝ}
    (hQsd0 : 0 ≤ Qsd) (hQsd1 : Qsd < 1) (hQsr0 : 0 ≤ Qsr) (hQsr1 : Qsr ≤ 1)
    (hQrd0 : 0 ≤ Qrd) (hQrd1 : Qrd < 1)
    (hPsd : Psd = 1 - Qsd) (hPsr : Psr = 1 - Qsr) (hPrd : Prd = 1 - Qrd)
    (hθ : 0 < θ) (hR : 0 < R) :
    (strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R).l1OpNorm < 1 := by
  set A := strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R
  have hexp : Real.exp (-(θ * R)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hPsd0 : 0 < Psd := by linarith
  have hPsr0 : 0 ≤ Psr := by linarith
  have hPrd0 : 0 < Prd := by linarith
  have hnn : ∀ s sTilde, 0 ≤ A s sTilde :=
    strategyIMatrix_nonneg_of_nonneg hQsd0 hQsr0 hQrd0 hPsd0.le hPsr0 hPrd0.le
  rw [Matrix.l1OpNorm_eq_sup_sum]
  norm_cast
  rw [Finset.sup_lt_iff zero_lt_one]
  intro j _
  have hsum_nnreal : ((∑ i : Fin 2, ‖A i j‖₊ : ℝ≥0) : ℝ) = ∑ i : Fin 2, A i j := by
    simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
    exact sum_congr rfl fun i _ ↦ abs_of_nonneg (hnn i j)
  rw [← NNReal.coe_lt_coe, hsum_nnreal, NNReal.coe_one, Fin.sum_univ_two]
  fin_cases j
  · simp [A, strategyIMatrix_apply, hPsd, hPsr]
    nlinarith
  · simp [A, strategyIMatrix_apply, hPrd]
    nlinarith

/-- For nontrivial outage probabilities $Q_{sd}, Q_{sr}, Q_{rd} \in (0, 1)$, complementary decoding
probabilities $P_{uv} = 1 - Q_{uv}$, $\theta > 0$, and $R > 0$, the Strategy I companion matrix
has $0 < \lambda_+ < 1$ and strictly positive effective capacity $C_{\mathrm{eff}} > 0$. -/
theorem corollary1_strategyI_effectiveCapacity_pos {Qsd Qsr Qrd Psd Psr Prd θ R : ℝ}
    (hQsd0 : 0 < Qsd) (hQsd1 : Qsd < 1)
    (hQsr0 : 0 < Qsr) (hQsr1 : Qsr < 1)
    (hQrd0 : 0 < Qrd) (hQrd1 : Qrd < 1)
    (hPsd : Psd = 1 - Qsd) (hPsr : Psr = 1 - Qsr) (hPrd : Prd = 1 - Qrd)
    (hθ : 0 < θ) (hR : 0 < R) :
    let A := strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R
    0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧ 0 < effectiveCapacity A θ := by
  intro A
  have hPsd0 : 0 < Psd := by linarith
  have hPsr0 : 0 < Psr := by linarith
  have hPrd0 : 0 < Prd := by linarith
  have hpos : 0 < A.realSpectralRadius := realSpectralRadius_pos_of_isIrreducible
    (strategyIMatrix_isIrreducible hQsd0 hQsr0.le hQrd0.le hPsd0.le hPsr0 hPrd0)
  have hl1 : A.l1OpNorm < 1 :=
    strategyIMatrix_l1OpNorm_lt_one hQsd0.le hQsd1 hQsr0.le hQsr1.le hQrd0.le hQrd1
      hPsd hPsr hPrd hθ hR
  have hlt : A.realSpectralRadius < 1 := (realSpectralRadius_le_l1OpNorm A).trans_lt hl1
  exact ⟨hpos, hlt, effectiveCapacity_pos_of_realSpectralRadius_lt_one hθ hpos hlt⟩

/-- Convergence of the finite-horizon effective capacity of Strategy I to
`effectiveCapacity (strategyIMatrix ...) θ` as $k \to \infty$ from either initial mode. -/
theorem corollary1_strategyI_tendsto {Qsd Qsr Qrd Psd Psr Prd R : ℝ}
    (hQsd0 : 0 < Qsd) (hQsd1 : Qsd < 1)
    (hQsr0 : 0 < Qsr) (hQsr1 : Qsr < 1)
    (hQrd0 : 0 < Qrd) (hQrd1 : Qrd < 1)
    (hPsd : Psd = 1 - Qsd) (hPsr : Psr = 1 - Qsr) (hPrd : Prd = 1 - Qrd)
    {θ : ℝ} (hθ : θ ≠ 0) (s₀ : Fin 2) :
    Tendsto
      (fun k : ℕ ↦
        finiteEffectiveCapacity 1
          (strategyITransitionProb Qsd Qsr Qrd Psd Psr Prd) θ R k s₀)
      atTop (𝓝 (effectiveCapacity (strategyIMatrix Qsd Qsr Qrd Psd Psr Prd θ R) θ)) := by
  have hPsd0 : 0 < Psd := by linarith
  have hPsr0 : 0 < Psr := by linarith
  have hPrd0 : 0 < Prd := by linarith
  have hIrr : (transitionMGFMatrix 1
      (strategyITransitionProb Qsd Qsr Qrd Psd Psr Prd) θ R).IsIrreducible := by
    rw [corollary1_strategyI_matrix]
    exact strategyIMatrix_isIrreducible hQsd0 hQsr0.le hQrd0.le hPsd0.le hPsr0 hPrd0
  have ht := theorem1_effectiveCapacity_tendsto 1
    (strategyITransitionProb Qsd Qsr Qrd Psd Psr Prd) hθ hIrr s₀
  rwa [corollary1_strategyI_matrix] at ht

end StrategyI

section StrategyII

/-- Transition probabilities $P_{v\tilde{s}s}$ ($v \in \{0, 1\}$,
$\tilde{s}, s \in \mathrm{Fin}(M(N+1))$) for Strategy II (truncated HARQ with $M$ source
transmissions and $N$ relay transmissions). -/
def strategyIITransitionProb {M N : ℕ}
    (Qsd Qsr Psd Psr : Fin M → ℝ) (Qsrd Psrd : Fin M → Fin N → ℝ)
    (v : Fin 2) (sTilde s : Fin (M * (N + 1))) : ℝ :=
  let l : Fin M :=
    ⟨sTilde.val / (N + 1), (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr sTilde.isLt⟩
  let r := sTilde.val % (N + 1)
  if hr : r = 0 then
    match v.val with
    | 0 =>
      if s.val = ((l.val + 1) % M) * (N + 1) then Qsd l * Qsr l
      else if s.val = sTilde.val + 1 then Qsd l * Psr l
      else 0
    | 1 => if s.val = 0 then Psd l else 0
    | _ => 0
  else
    let i : Fin N := ⟨r - 1, by have := Nat.mod_lt sTilde.val (by omega : 0 < N + 1); omega⟩
    match v.val with
    | 0 =>
      if s.val = (if i.val + 1 < N then sTilde.val + 1 else 0) then Qsrd l i else 0
    | 1 => if s.val = 0 then Psrd l i else 0
    | _ => 0

/-- Entrywise evaluation of `strategyIITransitionProb`. -/
@[simp] lemma strategyIITransitionProb_apply {M N : ℕ}
    (Qsd Qsr Psd Psr : Fin M → ℝ) (Qsrd Psrd : Fin M → Fin N → ℝ)
    (v : Fin 2) (sTilde s : Fin (M * (N + 1))) :
    strategyIITransitionProb Qsd Qsr Psd Psr Qsrd Psrd v sTilde s =
      let l : Fin M :=
        ⟨sTilde.val / (N + 1), (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr sTilde.isLt⟩
      let r := sTilde.val % (N + 1)
      if hr : r = 0 then
        match v.val with
        | 0 =>
          if s.val = ((l.val + 1) % M) * (N + 1) then Qsd l * Qsr l
          else if s.val = sTilde.val + 1 then Qsd l * Psr l
          else 0
        | 1 => if s.val = 0 then Psd l else 0
        | _ => 0
      else
        let i : Fin N := ⟨r - 1, by have := Nat.mod_lt sTilde.val (by omega : 0 < N + 1); omega⟩
        match v.val with
        | 0 =>
          if s.val = (if i.val + 1 < N then sTilde.val + 1 else 0) then Qsrd l i else 0
        | 1 => if s.val = 0 then Psrd l i else 0
        | _ => 0 := by
  unfold strategyIITransitionProb; rfl

/-- Closed-form block companion matrix $\mathbf{A}$ of size $M(N + 1) \times M(N + 1)$ for
Strategy II (truncated HARQ with $M$ source transmissions and $N$ relay transmissions). -/
noncomputable def strategyIIMatrix {M N : ℕ}
    (Qsd Qsr Psd Psr : Fin M → ℝ) (Qsrd Psrd : Fin M → Fin N → ℝ) (θ R : ℝ) :
    Matrix (Fin (M * (N + 1))) (Fin (M * (N + 1))) ℝ :=
  Matrix.of fun s sTilde ↦
    let l : Fin M :=
      ⟨sTilde.val / (N + 1), (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr sTilde.isLt⟩
    let r := sTilde.val % (N + 1)
    if hr : r = 0 then
      if l.val + 1 = M then
        if s.val = 0 then Qsd l * Qsr l + Psd l * Real.exp (-θ * R)
        else if s.val = sTilde.val + 1 then Qsd l * Psr l
        else 0
      else
        if s.val = 0 then Psd l * Real.exp (-θ * R)
        else if s.val = (l.val + 1) * (N + 1) then Qsd l * Qsr l
        else if s.val = sTilde.val + 1 then Qsd l * Psr l
        else 0
    else
      let i : Fin N := ⟨r - 1, by have := Nat.mod_lt sTilde.val (by omega : 0 < N + 1); omega⟩
      if i.val + 1 = N then
        if s.val = 0 then Qsrd l i + Psrd l i * Real.exp (-θ * R)
        else 0
      else
        if s.val = 0 then Psrd l i * Real.exp (-θ * R)
        else if s.val = sTilde.val + 1 then Qsrd l i
        else 0

@[simp] lemma strategyIIMatrix_apply {M N : ℕ}
    (Qsd Qsr Psd Psr : Fin M → ℝ) (Qsrd Psrd : Fin M → Fin N → ℝ) (θ R : ℝ)
    (s sTilde : Fin (M * (N + 1))) :
    strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R s sTilde =
      (let l : Fin M :=
        ⟨sTilde.val / (N + 1), (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr sTilde.isLt⟩
      let r := sTilde.val % (N + 1)
      if hr : r = 0 then
        if l.val + 1 = M then
          if s.val = 0 then Qsd l * Qsr l + Psd l * Real.exp (-θ * R)
          else if s.val = sTilde.val + 1 then Qsd l * Psr l
          else 0
        else
          if s.val = 0 then Psd l * Real.exp (-θ * R)
          else if s.val = (l.val + 1) * (N + 1) then Qsd l * Qsr l
          else if s.val = sTilde.val + 1 then Qsd l * Psr l
          else 0
      else
        let i : Fin N := ⟨r - 1, by have := Nat.mod_lt sTilde.val (by omega : 0 < N + 1); omega⟩
        if i.val + 1 = N then
          if s.val = 0 then Qsrd l i + Psrd l i * Real.exp (-θ * R)
          else 0
        else
          if s.val = 0 then Psrd l i * Real.exp (-θ * R)
          else if s.val = sTilde.val + 1 then Qsrd l i
          else 0) := by
  unfold strategyIIMatrix; rfl

private lemma strategyIIMatrix_apply_src {M N : ℕ}
    (Qsd Qsr Psd Psr : Fin M → ℝ) (Qsrd Psrd : Fin M → Fin N → ℝ) (θ R : ℝ)
    (s sTilde : Fin (M * (N + 1))) (hr : sTilde.val % (N + 1) = 0) :
    let l : Fin M :=
      ⟨sTilde.val / (N + 1), (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr sTilde.isLt⟩
    strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R s sTilde =
      if l.val + 1 = M then
        if s.val = 0 then Qsd l * Qsr l + Psd l * Real.exp (-θ * R)
        else if s.val = sTilde.val + 1 then Qsd l * Psr l
        else 0
      else
        if s.val = 0 then Psd l * Real.exp (-θ * R)
        else if s.val = (l.val + 1) * (N + 1) then Qsd l * Qsr l
        else if s.val = sTilde.val + 1 then Qsd l * Psr l
        else 0 := by
  simp only [strategyIIMatrix_apply, hr, ↓reduceDIte]

private lemma strategyIIMatrix_apply_rel {M N : ℕ}
    (Qsd Qsr Psd Psr : Fin M → ℝ) (Qsrd Psrd : Fin M → Fin N → ℝ) (θ R : ℝ)
    (s sTilde : Fin (M * (N + 1))) (hr : sTilde.val % (N + 1) ≠ 0) :
    let l : Fin M :=
      ⟨sTilde.val / (N + 1), (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr sTilde.isLt⟩
    let i : Fin N :=
      ⟨sTilde.val % (N + 1) - 1, by have := Nat.mod_lt sTilde.val (by omega : 0 < N + 1); omega⟩
    strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R s sTilde =
      if i.val + 1 = N then
        if s.val = 0 then Qsrd l i + Psrd l i * Real.exp (-θ * R)
        else 0
      else
        if s.val = 0 then Psrd l i * Real.exp (-θ * R)
        else if s.val = sTilde.val + 1 then Qsrd l i
        else 0 := by
  simp only [strategyIIMatrix_apply, hr, ↓reduceDIte]

/-- Identification of the $M(N + 1)$-mode transition MGF matrix for Strategy II with
`strategyIIMatrix`. -/
theorem corollary2_strategyII_matrix {M N : ℕ} [NeZero N]
    (Qsd Qsr Psd Psr : Fin M → ℝ) (Qsrd Psrd : Fin M → Fin N → ℝ) (θ R : ℝ) :
    transitionMGFMatrix 1
      (strategyIITransitionProb Qsd Qsr Psd Psr Qsrd Psrd) θ R =
      strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R := by
  ext s sTilde
  rw [transitionMGFMatrix_apply, transitionMGFEntry_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero,
    mul_one, Fin.val_one, Nat.cast_one, strategyIITransitionProb_apply]
  have hN : 1 ≤ N := NeZero.pos N
  by_cases hr : sTilde.val % (N + 1) = 0
  · rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr]
    simp only [hr, ↓reduceDIte]
    have hsTilde : sTilde.val = (sTilde.val / (N + 1)) * (N + 1) := by
      have hdm := Nat.div_add_mod sTilde.val (N + 1)
      rw [hr, add_zero, mul_comm] at hdm
      exact hdm.symm
    have hltM : sTilde.val / (N + 1) < M :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr sTilde.isLt
    by_cases hlM : sTilde.val / (N + 1) + 1 = M
    · have hmod : (sTilde.val / (N + 1) + 1) % M = 0 := by rw [hlM, Nat.mod_self]
      rw [hmod, Nat.zero_mul]
      simp only [hlM, ↓reduceIte]
      by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceIte]
      · by_cases hs1 : s.val = sTilde.val + 1
        · simp only [hs1, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero]
        · simp only [hs0, hs1, ↓reduceIte, zero_mul, add_zero]
    · have hmod : (sTilde.val / (N + 1) + 1) % M = sTilde.val / (N + 1) + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      simp only [hlM, ↓reduceIte]
      have hne1 : (sTilde.val / (N + 1) + 1) * (N + 1) ≠ 0 := by nlinarith
      have hne2 : (sTilde.val / (N + 1) + 1) * (N + 1) ≠ sTilde.val + 1 := by nlinarith
      by_cases hs0 : s.val = 0
      · simp only [hs0, hne1.symm, (Nat.succ_ne_zero _).symm, ↓reduceIte, zero_add]
      · by_cases hsNext : s.val = (sTilde.val / (N + 1) + 1) * (N + 1)
        · simp only [hsNext, hne1, ↓reduceIte, zero_mul, add_zero]
        · by_cases hs1 : s.val = sTilde.val + 1
          · simp only [hs1, Nat.succ_ne_zero, hne2.symm, ↓reduceIte, zero_mul, add_zero]
          · simp only [hs0, hsNext, hs1, ↓reduceIte, zero_mul, add_zero]
  · rw [strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ hr]
    simp only [hr, ↓reduceDIte]
    have hltR : sTilde.val % (N + 1) < N + 1 := Nat.mod_lt _ (by omega : 0 < N + 1)
    by_cases hiN : sTilde.val % (N + 1) - 1 + 1 = N
    · simp only [hiN, lt_irrefl, ↓reduceIte]
      by_cases hs0 : s.val = 0
      · simp only [hs0, ↓reduceIte]
      · simp only [hs0, ↓reduceIte, zero_mul, add_zero]
    · have hlt : sTilde.val % (N + 1) - 1 + 1 < N := by omega
      simp only [hiN, hlt, ↓reduceIte]
      by_cases hs0 : s.val = 0
      · simp only [hs0, (Nat.succ_ne_zero _).symm, ↓reduceIte, zero_add]
      · by_cases hs1 : s.val = sTilde.val + 1
        · simp only [hs1, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero]
        · simp only [hs0, hs1, ↓reduceIte, zero_mul, add_zero]

private lemma strategyIIMatrix_nonneg_of_nonneg {M N : ℕ}
    {Qsd Qsr Psd Psr : Fin M → ℝ} {Qsrd Psrd : Fin M → Fin N → ℝ}
    (hQsd : ∀ l, 0 ≤ Qsd l) (hQsr : ∀ l, 0 ≤ Qsr l)
    (hPsd : ∀ l, 0 ≤ Psd l) (hPsr : ∀ l, 0 ≤ Psr l)
    (hQsrd : ∀ l i, 0 ≤ Qsrd l i) (hPsrd : ∀ l i, 0 ≤ Psrd l i)
    (θ R : ℝ) (s sTilde : Fin (M * (N + 1))) :
    0 ≤ strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R s sTilde := by
  by_cases hr : sTilde.val % (N + 1) = 0
  · rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr]
    split_ifs
    all_goals first
      | exact le_rfl
      | exact mul_nonneg (hQsd _) (hQsr _)
      | exact mul_nonneg (hQsd _) (hPsr _)
      | exact mul_nonneg (hPsd _) (Real.exp_nonneg _)
      | exact add_nonneg (mul_nonneg (hQsd _) (hQsr _)) (mul_nonneg (hPsd _) (Real.exp_nonneg _))
  · rw [strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ hr]
    split_ifs
    all_goals first
      | exact le_rfl
      | exact hQsrd _ _
      | exact mul_nonneg (hPsrd _ _) (Real.exp_nonneg _)
      | exact add_nonneg (hQsrd _ _) (mul_nonneg (hPsrd _ _) (Real.exp_nonneg _))

private lemma strategyIIMatrix_zero_row_pos {M N : ℕ} [NeZero M]
    {Qsd Qsr Psd : Fin M → ℝ} (Psr : Fin M → ℝ) {Qsrd Psrd : Fin M → Fin N → ℝ}
    (hQsd : ∀ l, 0 ≤ Qsd l) (hQsr : ∀ l, 0 ≤ Qsr l) (hPsd : ∀ l, 0 < Psd l)
    (hQsrd : ∀ l i, 0 ≤ Qsrd l i) (hPsrd : ∀ l i, 0 < Psrd l i)
    (θ R : ℝ) (sTilde : Fin (M * (N + 1))) :
    0 < strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R 0 sTilde := by
  by_cases hr : sTilde.val % (N + 1) = 0
  · rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr]
    simp only [Fin.val_zero, ↓reduceIte]
    split_ifs
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hQsd _) (hQsr _))
        (mul_pos (hPsd _) (Real.exp_pos _))
    · exact mul_pos (hPsd _) (Real.exp_pos _)
  · rw [strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ hr]
    simp only [Fin.val_zero, ↓reduceIte]
    split_ifs
    · exact add_pos_of_nonneg_of_pos (hQsrd _ _) (mul_pos (hPsrd _ _) (Real.exp_pos _))
    · exact mul_pos (hPsrd _ _) (Real.exp_pos _)

/-- Irreducibility of `strategyIIMatrix` whenever all direct, relay, and cooperative link
outage and decoding probabilities are strictly positive. -/
theorem strategyIIMatrix_isIrreducible {M N : ℕ} [NeZero M] [NeZero N]
    {Qsd Qsr Psd Psr : Fin M → ℝ} {Qsrd Psrd : Fin M → Fin N → ℝ}
    (hQsd : ∀ l, 0 < Qsd l) (hQsr : ∀ l, 0 < Qsr l)
    (hPsd : ∀ l, 0 < Psd l) (hPsr : ∀ l, 0 < Psr l)
    (hQsrd : ∀ l i, 0 < Qsrd l i) (hPsrd : ∀ l i, 0 < Psrd l i) (θ R : ℝ) :
    (strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R).IsIrreducible := by
  set A := strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R
  have hM : 1 ≤ M := NeZero.pos M
  have hN : 1 ≤ N := NeZero.pos N
  let nilPath (x : Fin (M * (N + 1))) : @Quiver.Path _ A.toQuiver x x :=
    @Quiver.Path.nil _ A.toQuiver x
  let edgePath {x y : Fin (M * (N + 1))} (h : 0 < A x y) : @Quiver.Path _ A.toQuiver x y :=
    @Quiver.Path.cons _ A.toQuiver x x y (nilPath x) ⟨h⟩
  have hfrom0 : ∀ v : Fin (M * (N + 1)),
      ∃ p : @Quiver.Path _ A.toQuiver 0 v, 0 < @Quiver.Path.length _ A.toQuiver _ _ p := fun v ↦
    ⟨edgePath (strategyIIMatrix_zero_row_pos Psr (fun l ↦ (hQsd l).le) (fun l ↦ (hQsr l).le) hPsd
      (fun l i ↦ (hQsrd l i).le) hPsrd θ R v), by simp [edgePath, nilPath]⟩
  have hsrc : ∀ l : ℕ, (hl : l < M) →
      Nonempty (@Quiver.Path _ A.toQuiver ⟨l * (N + 1), by nlinarith⟩ 0) := by
    intro l
    induction l with
    | zero =>
      intro _
      have h0 : (⟨0 * (N + 1), by nlinarith⟩ : Fin (M * (N + 1))) = 0 := by ext; simp
      rw [h0]
      exact ⟨nilPath 0⟩
    | succ l ih =>
      intro hl
      obtain ⟨p⟩ := ih (by omega)
      let u₁ : Fin (M * (N + 1)) := ⟨l * (N + 1), by nlinarith⟩
      let u₂ : Fin (M * (N + 1)) := ⟨(l + 1) * (N + 1), by nlinarith⟩
      have hdiv : u₁.val / (N + 1) = l := Nat.mul_div_cancel l (by omega : 0 < N + 1)
      have hmod : u₁.val % (N + 1) = 0 := Nat.mul_mod_left l (N + 1)
      have hstep : 0 < A u₂ u₁ := by
        dsimp only [A]
        rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hmod]
        simp only [hdiv, show l + 1 ≠ M by omega, ↓reduceIte]
        dsimp only [u₂, u₁]
        simp only [show (l + 1) * (N + 1) ≠ 0 by nlinarith, ↓reduceIte]
        exact mul_pos (hQsd ⟨l, by omega⟩) (hQsr ⟨l, by omega⟩)
      exact ⟨@Quiver.Path.comp _ A.toQuiver u₂ u₁ 0 (edgePath hstep) p⟩
  have hto0 : ∀ u : Fin (M * (N + 1)), Nonempty (@Quiver.Path _ A.toQuiver u 0) := fun u ↦ by
    let l := u.val / (N + 1)
    let r := u.val % (N + 1)
    have hl : l < M := (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr u.isLt
    have hr : r < N + 1 := Nat.mod_lt u.val (by omega : 0 < N + 1)
    have hu_eq : u.val = l * (N + 1) + r := by
      have hdm := Nat.div_add_mod u.val (N + 1)
      rw [mul_comm] at hdm
      exact hdm.symm
    obtain ⟨p0⟩ := hsrc l hl
    by_cases hr0 : r = 0
    · have hu : (⟨l * (N + 1), by nlinarith⟩ : Fin (M * (N + 1))) = u := by ext; dsimp; omega
      exact ⟨by rwa [hu] at p0⟩
    · have hl1 : l + 1 ≤ M := by omega
      let u₀ : Fin (M * (N + 1)) := ⟨l * (N + 1), by nlinarith⟩
      let u₁ : Fin (M * (N + 1)) := ⟨l * (N + 1) + 1, by nlinarith⟩
      have hdiv0 : u₀.val / (N + 1) = l := Nat.mul_div_cancel l (by omega : 0 < N + 1)
      have hmod0 : u₀.val % (N + 1) = 0 := Nat.mul_mod_left l (N + 1)
      have hstep0 : 0 < A u₁ u₀ := by
        dsimp only [A]
        rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hmod0]
        simp only [hdiv0]
        dsimp only [u₁, u₀]
        by_cases hlM : l + 1 = M
        · simp only [hlM, ↓reduceIte, show l * (N + 1) + 1 ≠ 0 by omega]
          exact mul_pos (hQsd ⟨l, hl⟩) (hPsr ⟨l, hl⟩)
        · simp only [hlM, ↓reduceIte, show l * (N + 1) + 1 ≠ 0 by omega,
            show l * (N + 1) + 1 ≠ (l + 1) * (N + 1) by nlinarith]
          exact mul_pos (hQsd ⟨l, hl⟩) (hPsr ⟨l, hl⟩)
      have hrel : ∀ d : ℕ, 1 ≤ d → (hdr : d ≤ r) →
          Nonempty (@Quiver.Path _ A.toQuiver ⟨l * (N + 1) + d, by nlinarith⟩ 0) := by
        intro d hd1
        induction d with
        | zero => omega
        | succ d ih =>
          intro hdr
          by_cases hd0 : d = 0
          · subst hd0
            exact ⟨@Quiver.Path.comp _ A.toQuiver u₁ u₀ 0 (edgePath hstep0) p0⟩
          · obtain ⟨pd⟩ := ih (by omega) (by omega)
            let w₁ : Fin (M * (N + 1)) := ⟨l * (N + 1) + d, by nlinarith⟩
            let w₂ : Fin (M * (N + 1)) := ⟨l * (N + 1) + (d + 1), by nlinarith⟩
            have hmod_w : w₁.val % (N + 1) = d := by
              dsimp [w₁]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hdiv_w : w₁.val / (N + 1) = l := by
              dsimp [w₁]
              rw [mul_comm l (N + 1), Nat.mul_add_div (by omega : 0 < N + 1),
                Nat.div_eq_of_lt (by omega), add_zero]
            have hstep_w : 0 < A w₂ w₁ := by
              dsimp only [A]
              rw [strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ (by rw [hmod_w]; exact hd0)]
              simp only [hmod_w, hdiv_w, show d - 1 + 1 ≠ N by omega, ↓reduceIte]
              dsimp only [w₂, w₁]
              simp only [show l * (N + 1) + (d + 1) = l * (N + 1) + d + 1 by omega, ↓reduceIte]
              exact hQsrd ⟨l, hl⟩ ⟨d - 1, by omega⟩
            exact ⟨@Quiver.Path.comp _ A.toQuiver w₂ w₁ 0 (edgePath hstep_w) pd⟩
      obtain ⟨pu⟩ := hrel r (by omega) le_rfl
      have hu : (⟨l * (N + 1) + r, by nlinarith⟩ : Fin (M * (N + 1))) = u := by
        ext; exact hu_eq.symm
      exact ⟨by rwa [hu] at pu⟩
  refine ⟨strategyIIMatrix_nonneg_of_nonneg (fun l ↦ (hQsd l).le) (fun l ↦ (hQsr l).le)
    (fun l ↦ (hPsd l).le) (fun l ↦ (hPsr l).le)
    (fun l i ↦ (hQsrd l i).le) (fun l i ↦ (hPsrd l i).le) θ R, ?_⟩
  intro u v
  obtain ⟨pu0⟩ := hto0 u
  obtain ⟨p0v, hp0v⟩ := hfrom0 v
  refine ⟨@Quiver.Path.comp _ A.toQuiver u 0 v pu0 p0v, ?_⟩
  rw [@Quiver.Path.length_comp _ A.toQuiver]
  omega

private lemma sum_fin_eq_add_two {n : ℕ} (f : Fin n → ℝ) (a b : Fin n) (hab : a ≠ b)
    (hoff : ∀ s : Fin n, s ≠ a → s ≠ b → f s = 0) :
    ∑ s : Fin n, f s = f a + f b := by
  rw [← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
    sum_eq_zero fun s hs ↦ hoff s (mem_erase.mp (mem_erase.mp hs).2).1 (mem_erase.mp hs).1,
    add_zero]

private lemma sum_fin_eq_add_three {n : ℕ} (f : Fin n → ℝ) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hoff : ∀ s : Fin n, s ≠ a → s ≠ b → s ≠ c → f s = 0) :
    ∑ s : Fin n, f s = f a + f b + f c := by
  rw [← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hbc.symm, mem_erase.mpr ⟨hac.symm, mem_univ c⟩⟩),
    sum_eq_zero fun s hs ↦ hoff s
      (mem_erase.mp (mem_erase.mp (mem_erase.mp hs).2).2).1
      (mem_erase.mp (mem_erase.mp hs).2).1 (mem_erase.mp hs).1,
    add_zero, ← add_assoc]

private lemma strategyIIMatrix_col_sum_lt_one {M N : ℕ} [NeZero M] [NeZero N]
    {Qsd Qsr Psd Psr : Fin M → ℝ} {Qsrd Psrd : Fin M → Fin N → ℝ}
    (hQsd1 : ∀ l, Qsd l < 1) (hPsd : ∀ l, Psd l = 1 - Qsd l) (hPsr : ∀ l, Psr l = 1 - Qsr l)
    (hQsrd1 : ∀ l i, Qsrd l i < 1) (hPsrd : ∀ l i, Psrd l i = 1 - Qsrd l i)
    {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) (sTilde : Fin (M * (N + 1))) :
    ∑ s : Fin (M * (N + 1)), strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R s sTilde < 1 := by
  have hM : 1 ≤ M := NeZero.pos M
  have hN : 1 ≤ N := NeZero.pos N
  have hexp : Real.exp (-θ * R) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hltM : sTilde.val / (N + 1) < M :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < N + 1)).mpr sTilde.isLt
  set l : Fin M := ⟨sTilde.val / (N + 1), hltM⟩
  have hl1 : l.val + 1 ≤ M := by omega
  by_cases hr : sTilde.val % (N + 1) = 0
  · have hsTilde : sTilde.val = l.val * (N + 1) := by
      have hdm := Nat.div_add_mod sTilde.val (N + 1)
      rw [hr, add_zero, mul_comm] at hdm
      exact hdm.symm
    let s₁ : Fin (M * (N + 1)) := ⟨sTilde.val + 1, by rw [hsTilde]; nlinarith⟩
    have hs0_ne1 : (0 : Fin (M * (N + 1))) ≠ s₁ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp [s₁] at this; omega
    by_cases hlM : l.val + 1 = M
    · have hlM' : sTilde.val / (N + 1) + 1 = M := hlM
      rw [sum_fin_eq_add_two _ 0 s₁ hs0_ne1 fun s hs0 hs1 ↦ by
        have hne0 : s.val ≠ 0 := Fin.val_ne_of_ne hs0
        have hne1 : s.val ≠ sTilde.val + 1 := Fin.val_ne_of_ne hs1
        rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr]
        simp only [hlM', hne0, hne1, ↓reduceIte]]
      rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr,
        strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr]
      dsimp only [s₁]
      simp only [hlM', Fin.val_zero, Nat.succ_ne_zero, ↓reduceIte]
      rw [hPsd l, hPsr l]
      nlinarith [hQsd1 l]
    · have hlM' : sTilde.val / (N + 1) + 1 ≠ M := hlM
      let s₂ : Fin (M * (N + 1)) := ⟨(l.val + 1) * (N + 1),
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩
      have hs0_ne2 : (0 : Fin (M * (N + 1))) ≠ s₂ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [s₂] at this; nlinarith
      have hs2_ne1 : s₂ ≠ s₁ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [s₂, s₁] at this; rw [hsTilde] at this; nlinarith
      rw [sum_fin_eq_add_three _ 0 s₂ s₁ hs0_ne2 hs0_ne1 hs2_ne1 fun s hs0 hs2 hs1 ↦ by
        have hne0 : s.val ≠ 0 := Fin.val_ne_of_ne hs0
        have hne2 : s.val ≠ (sTilde.val / (N + 1) + 1) * (N + 1) := Fin.val_ne_of_ne hs2
        have hne1 : s.val ≠ sTilde.val + 1 := Fin.val_ne_of_ne hs1
        rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr]
        simp only [hlM', hne0, hne2, hne1, ↓reduceIte]]
      rw [strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr,
        strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr,
        strategyIIMatrix_apply_src _ _ _ _ _ _ _ _ _ _ hr]
      dsimp only [s₂, s₁]
      simp only [hlM', Fin.val_zero, ↓reduceIte,
        Nat.mul_ne_zero (Nat.succ_ne_zero (sTilde.val / (N + 1))) (Nat.succ_ne_zero N),
        show (l.val + 1) * (N + 1) = (sTilde.val / (N + 1) + 1) * (N + 1) from rfl,
        show sTilde.val + 1 ≠ 0 by omega,
        show sTilde.val + 1 ≠ (sTilde.val / (N + 1) + 1) * (N + 1) by
          change sTilde.val + 1 ≠ (l.val + 1) * (N + 1); rw [hsTilde]; nlinarith]
      rw [hPsd l, hPsr l]
      nlinarith [hQsd1 l]
  · have hltR : sTilde.val % (N + 1) < N + 1 := Nat.mod_lt _ (by omega : 0 < N + 1)
    set i : Fin N := ⟨sTilde.val % (N + 1) - 1, by omega⟩
    by_cases hiN : i.val + 1 = N
    · have hiN' : sTilde.val % (N + 1) - 1 + 1 = N := hiN
      rw [Fintype.sum_eq_single (0 : Fin (M * (N + 1))) fun s hs ↦ by
        have hne0 : s.val ≠ 0 := Fin.val_ne_of_ne hs
        rw [strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ hr]
        simp only [hiN', hne0, ↓reduceIte]]
      rw [strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ hr]
      simp only [hiN', Fin.val_zero, ↓reduceIte]
      rw [hPsrd l i]
      nlinarith [hQsrd1 l i]
    · have hiN' : sTilde.val % (N + 1) - 1 + 1 ≠ N := hiN
      let s₁ : Fin (M * (N + 1)) := ⟨sTilde.val + 1, by
        have hdm := Nat.div_add_mod sTilde.val (N + 1)
        have hrem : sTilde.val % (N + 1) + 1 ≤ N := by omega
        nlinarith⟩
      have hs0_ne1 : (0 : Fin (M * (N + 1))) ≠ s₁ := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [s₁] at this; omega
      rw [sum_fin_eq_add_two _ 0 s₁ hs0_ne1 fun s hs0 hs1 ↦ by
        have hne0 : s.val ≠ 0 := Fin.val_ne_of_ne hs0
        have hne1 : s.val ≠ sTilde.val + 1 := Fin.val_ne_of_ne hs1
        rw [strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ hr]
        simp only [hiN', hne0, hne1, ↓reduceIte]]
      rw [strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ hr,
        strategyIIMatrix_apply_rel _ _ _ _ _ _ _ _ _ _ hr]
      dsimp only [s₁]
      simp only [hiN', Fin.val_zero, Nat.succ_ne_zero, ↓reduceIte]
      rw [hPsrd l i]
      nlinarith [hQsrd1 l i]

/-- For nontrivial link outage probabilities in $(0, 1)$, complementary decoding probabilities,
$\theta > 0$, and $R > 0$, the Strategy II companion matrix has $0 < \lambda_+ < 1$ and strictly
positive effective capacity $C_{\mathrm{eff}} > 0$. -/
theorem corollary2_strategyII_effectiveCapacity_pos {M N : ℕ} [NeZero M] [NeZero N]
    {Qsd Qsr Psd Psr : Fin M → ℝ} {Qsrd Psrd : Fin M → Fin N → ℝ}
    (hQsd0 : ∀ l, 0 < Qsd l) (hQsd1 : ∀ l, Qsd l < 1)
    (hQsr0 : ∀ l, 0 < Qsr l) (hQsr1 : ∀ l, Qsr l < 1)
    (hPsd : ∀ l, Psd l = 1 - Qsd l) (hPsr : ∀ l, Psr l = 1 - Qsr l)
    (hQsrd0 : ∀ l i, 0 < Qsrd l i) (hQsrd1 : ∀ l i, Qsrd l i < 1)
    (hPsrd : ∀ l i, Psrd l i = 1 - Qsrd l i)
    {θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    let A := strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R
    0 < A.realSpectralRadius ∧ A.realSpectralRadius < 1 ∧ 0 < effectiveCapacity A θ := by
  intro A
  have hPsd0 : ∀ l, 0 < Psd l := fun l ↦ by linarith [hPsd l, hQsd1 l]
  have hPsr0 : ∀ l, 0 < Psr l := fun l ↦ by linarith [hPsr l, hQsr1 l]
  have hPsrd0 : ∀ l i, 0 < Psrd l i := fun l i ↦ by linarith [hPsrd l i, hQsrd1 l i]
  have hIrr : A.IsIrreducible :=
    strategyIIMatrix_isIrreducible hQsd0 hQsr0 hPsd0 hPsr0 hQsrd0 hPsrd0 θ R
  have hpos : 0 < A.realSpectralRadius := realSpectralRadius_pos_of_isIrreducible hIrr
  have hl1 : A.l1OpNorm < 1 := by
    rw [Matrix.l1OpNorm_eq_sup_sum]
    norm_cast
    rw [Finset.sup_lt_iff zero_lt_one]
    intro sTilde _
    have hsum_nnreal :
        ((∑ s : Fin (M * (N + 1)), ‖A s sTilde‖₊ : ℝ≥0) : ℝ) =
          ∑ s : Fin (M * (N + 1)), A s sTilde := by
      simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
      exact sum_congr rfl fun s _ ↦ abs_of_nonneg (hIrr.nonneg s sTilde)
    rw [← NNReal.coe_lt_coe, hsum_nnreal, NNReal.coe_one]
    exact strategyIIMatrix_col_sum_lt_one hQsd1 hPsd hPsr hQsrd1 hPsrd hθ hR sTilde
  have hlt : A.realSpectralRadius < 1 := (realSpectralRadius_le_l1OpNorm A).trans_lt hl1
  exact ⟨hpos, hlt, effectiveCapacity_pos_of_realSpectralRadius_lt_one hθ hpos hlt⟩

/-- Convergence of the finite-horizon effective capacity of Strategy II to
`effectiveCapacity (strategyIIMatrix ...) θ` as $k \to \infty$ from every initial mode $s_0$. -/
theorem corollary2_strategyII_tendsto {M N : ℕ} [NeZero M] [NeZero N]
    {Qsd Qsr Psd Psr : Fin M → ℝ} {Qsrd Psrd : Fin M → Fin N → ℝ}
    (hQsd0 : ∀ l, 0 < Qsd l) (hQsd1 : ∀ l, Qsd l < 1)
    (hQsr0 : ∀ l, 0 < Qsr l) (hQsr1 : ∀ l, Qsr l < 1)
    (hPsd : ∀ l, Psd l = 1 - Qsd l) (hPsr : ∀ l, Psr l = 1 - Qsr l)
    (hQsrd0 : ∀ l i, 0 < Qsrd l i) (hQsrd1 : ∀ l i, Qsrd l i < 1)
    (hPsrd : ∀ l i, Psrd l i = 1 - Qsrd l i)
    {θ : ℝ} (hθ : θ ≠ 0) (R : ℝ) (s₀ : Fin (M * (N + 1))) :
    Tendsto
      (fun k : ℕ ↦
        finiteEffectiveCapacity 1
          (strategyIITransitionProb Qsd Qsr Psd Psr Qsrd Psrd) θ R k s₀)
      atTop
      (𝓝 (effectiveCapacity (strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R) θ)) := by
  have hPsd0 : ∀ l, 0 < Psd l := fun l ↦ by linarith [hPsd l, hQsd1 l]
  have hPsr0 : ∀ l, 0 < Psr l := fun l ↦ by linarith [hPsr l, hQsr1 l]
  have hPsrd0 : ∀ l i, 0 < Psrd l i := fun l i ↦ by linarith [hPsrd l i, hQsrd1 l i]
  have hIrr : (transitionMGFMatrix 1
      (strategyIITransitionProb Qsd Qsr Psd Psr Qsrd Psrd) θ R).IsIrreducible := by
    rw [corollary2_strategyII_matrix]
    exact strategyIIMatrix_isIrreducible hQsd0 hQsr0 hPsd0 hPsr0 hQsrd0 hPsrd0 θ R
  have ht := theorem1_effectiveCapacity_tendsto 1
    (strategyIITransitionProb Qsd Qsr Psd Psr Qsrd Psrd) hθ hIrr s₀
  rwa [corollary2_strategyII_matrix] at ht

/-- Explicit $2 \times 2$ block companion matrix for Strategy II with $M = 1$ source transmission
and $N = 1$ relay transmission. -/
theorem strategyIIMatrix_example1
    (Qsd Qsr Psd Psr : Fin 1 → ℝ) (Qsrd Psrd : Fin 1 → Fin 1 → ℝ) (θ R : ℝ) :
    strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R =
      Matrix.of fun s sTilde : Fin 2 ↦
        match s.val, sTilde.val with
        | 0, 0 => Qsd 0 * Qsr 0 + Psd 0 * Real.exp (-θ * R)
        | 0, 1 => Qsrd 0 0 + Psrd 0 0 * Real.exp (-θ * R)
        | 1, 0 => Qsd 0 * Psr 0
        | _, _ => 0 := by
  ext s sTilde
  fin_cases s <;> fin_cases sTilde <;> simp [strategyIIMatrix_apply]

/-- Comparison between the $M = 1, N = 1$ specialization of Strategy II and `strategyIMatrix`. -/
theorem strategyIIMatrix_example1_eq_strategyIMatrix
    (Qsd Qsr Qrd Psd Psr Prd θ R : ℝ) :
    strategyIIMatrix (M := 1) (N := 1)
      (fun _ ↦ Qsd) (fun _ ↦ Qsr) (fun _ ↦ Psd) (fun _ ↦ Psr)
      (fun _ _ ↦ Qrd) (fun _ _ ↦ Prd) θ R =
      Matrix.of fun s sTilde : Fin 2 ↦
        match s.val, sTilde.val with
        | 0, 0 => Qsd * Qsr + Psd * Real.exp (-θ * R)
        | 0, 1 => Qrd + Prd * Real.exp (-θ * R)
        | 1, 0 => Qsd * Psr
        | _, _ => 0 := by
  rw [strategyIIMatrix_example1]

/-- Explicit $3 \times 3$ block companion matrix for Strategy II with $M = 1$ source transmission
and $N = 2$ relay transmissions. -/
theorem strategyIIMatrix_example2
    (Qsd Qsr Psd Psr : Fin 1 → ℝ) (Qsrd Psrd : Fin 1 → Fin 2 → ℝ) (θ R : ℝ) :
    strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R =
      Matrix.of fun s sTilde : Fin 3 ↦
        match s.val, sTilde.val with
        | 0, 0 => Qsd 0 * Qsr 0 + Psd 0 * Real.exp (-θ * R)
        | 0, 1 => Psrd 0 0 * Real.exp (-θ * R)
        | 0, 2 => Qsrd 0 1 + Psrd 0 1 * Real.exp (-θ * R)
        | 1, 0 => Qsd 0 * Psr 0
        | 2, 1 => Qsrd 0 0
        | _, _ => 0 := by
  ext s sTilde
  fin_cases s <;> fin_cases sTilde <;> simp [strategyIIMatrix_apply]

/-- Explicit $4 \times 4$ block companion matrix for Strategy II with $M = 2$ source transmissions
and $N = 1$ relay transmission. -/
theorem strategyIIMatrix_example3
    (Qsd Qsr Psd Psr : Fin 2 → ℝ) (Qsrd Psrd : Fin 2 → Fin 1 → ℝ) (θ R : ℝ) :
    strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R =
      Matrix.of fun s sTilde : Fin 4 ↦
        match s.val, sTilde.val with
        | 0, 0 => Psd 0 * Real.exp (-θ * R)
        | 0, 1 => Qsrd 0 0 + Psrd 0 0 * Real.exp (-θ * R)
        | 0, 2 => Qsd 1 * Qsr 1 + Psd 1 * Real.exp (-θ * R)
        | 0, 3 => Qsrd 1 0 + Psrd 1 0 * Real.exp (-θ * R)
        | 1, 0 => Qsd 0 * Psr 0
        | 2, 0 => Qsd 0 * Qsr 0
        | 3, 2 => Qsd 1 * Psr 1
        | _, _ => 0 := by
  ext s sTilde
  fin_cases s <;> fin_cases sTilde <;> simp [strategyIIMatrix_apply]

/-- Explicit $6 \times 6$ block companion matrix for Strategy II with $M = 2$ source transmissions
and $N = 2$ relay transmissions. -/
theorem strategyIIMatrix_example4
    (Qsd Qsr Psd Psr : Fin 2 → ℝ) (Qsrd Psrd : Fin 2 → Fin 2 → ℝ) (θ R : ℝ) :
    strategyIIMatrix Qsd Qsr Psd Psr Qsrd Psrd θ R =
      Matrix.of fun s sTilde : Fin 6 ↦
        match s.val, sTilde.val with
        | 0, 0 => Psd 0 * Real.exp (-θ * R)
        | 0, 1 => Psrd 0 0 * Real.exp (-θ * R)
        | 0, 2 => Qsrd 0 1 + Psrd 0 1 * Real.exp (-θ * R)
        | 0, 3 => Qsd 1 * Qsr 1 + Psd 1 * Real.exp (-θ * R)
        | 0, 4 => Psrd 1 0 * Real.exp (-θ * R)
        | 0, 5 => Qsrd 1 1 + Psrd 1 1 * Real.exp (-θ * R)
        | 1, 0 => Qsd 0 * Psr 0
        | 2, 1 => Qsrd 0 0
        | 3, 0 => Qsd 0 * Qsr 0
        | 4, 3 => Qsd 1 * Psr 1
        | 5, 4 => Qsrd 1 0
        | _, _ => 0 := by
  ext s sTilde
  fin_cases s <;> fin_cases sTilde <;> simp [strategyIIMatrix_apply]

end StrategyII

end Papers.arxiv_2304_13503
