/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Domingos, João Xavier, "Distributed
   detection of ARMA signals", arXiv:2304.07225 (v1), https://arxiv.org/abs/2304.07225. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.LinearAlgebra.Matrix.BlockCholesky
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.TimeSeries.ARMAFilter
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Core Definitions for Distributed Detection of ARMA Signals

This module defines the canonical types, deterministic ARMA signal/filter recursions, lag
polynomials, time scalings, network communication/consensus assumptions, spatially independent
Gaussian noise and whitening operators, running consensus detector (RCD) dynamics, and error
probabilities for João Domingos and João Xavier, *"Distributed detection of ARMA signals"*
(`arXiv:2304.07225v1`).

All declarations live strictly inside `namespace Papers.arxiv_2304_07225`.
-/

public section

noncomputable section

open MeasureTheory Filter Asymptotics Matrix ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2304_07225

/-! ### 1. Impulse, Time-Domain ARMA Recursion, and Lag Polynomials -/

/-- Discrete unit impulse sequence $\delta(k) = \mathbf{1}_{k = 0}$ on $\mathbb{N}$. -/
def unitImpulseReal (k : ℕ) : ℝ :=
  if k = 0 then 1 else 0

theorem unitImpulseReal_def (k : ℕ) :
    unitImpulseReal k = if k = 0 then 1 else 0 := by rfl

@[simp]
theorem unitImpulseReal_zero : unitImpulseReal 0 = 1 := by rfl

@[simp]
theorem unitImpulseReal_succ (k : ℕ) : unitImpulseReal (k + 1) = 0 := by
  simp [unitImpulseReal]

/-- Causal extension of a one-sided real sequence $x : \mathbb{N} \to \mathbb{R}$ to $\mathbb{Z}$,
setting $x(k) = 0$ for $k < 0$. -/
def causalExtend (x : ℕ → ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then x k.toNat else 0

theorem causalExtend_def (x : ℕ → ℝ) (k : ℤ) :
    causalExtend x k = if 0 ≤ k then x k.toNat else 0 := by rfl

@[simp]
theorem causalExtend_natCast (x : ℕ → ℝ) (k : ℕ) :
    causalExtend x (k : ℤ) = x k := by
  simp [causalExtend]

@[simp]
theorem causalExtend_of_neg (x : ℕ → ℝ) {k : ℤ} (hk : k < 0) :
    causalExtend x k = 0 := by
  simp [causalExtend, hk.not_ge]

/-- Linear constant-coefficient $\mathrm{ARMA}(p, q)$ recursion with zero initial conditions:
$$y(k) = \sum_{j=1}^p \mathrm{ar}(j)\, y(k - j) + x(k) + \sum_{j=1}^q \mathrm{ma}(j)\, x(k - j)$$
for $k \ge 0$, with $y(t) = x(t) = 0$ for $t < 0$. -/
def armaRec (p q : ℕ) (ar ma : ℕ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | k =>
    (∑ j ∈ Finset.Icc 1 p,
      if _h : 1 ≤ j ∧ j ≤ k then ar j * armaRec p q ar ma x (k - j) else 0) +
      x k +
      (∑ j ∈ Finset.Icc 1 q, if j ≤ k then ma j * x (k - j) else 0)
termination_by k => k
decreasing_by
  exact Nat.sub_lt (lt_of_lt_of_le (by omega : 0 < j) _h.2) _h.1

theorem armaRec_apply (p q : ℕ) (ar ma : ℕ → ℝ) (x : ℕ → ℝ) (k : ℕ) :
    armaRec p q ar ma x k =
      (∑ j ∈ Finset.Icc 1 p, if j ≤ k then ar j * armaRec p q ar ma x (k - j) else 0) +
        x k +
        (∑ j ∈ Finset.Icc 1 q, if j ≤ k then ma j * x (k - j) else 0) := by
  rw [armaRec]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  simp [hj1]

/-- Integer-time identity matching (267)/(366)/(368)/(659) with zero initial conditions for
$k < 0$. -/
theorem causalExtend_armaRec (p q : ℕ) (ar ma : ℕ → ℝ) (x : ℕ → ℝ) (k : ℕ) :
    causalExtend (armaRec p q ar ma x) (k : ℤ) =
      (∑ j ∈ Finset.Icc 1 p,
          ar j * causalExtend (armaRec p q ar ma x) ((k : ℤ) - (j : ℤ))) +
        causalExtend x (k : ℤ) +
        (∑ j ∈ Finset.Icc 1 q, ma j * causalExtend x ((k : ℤ) - (j : ℤ))) := by
  rw [causalExtend_natCast, armaRec_apply, causalExtend_natCast]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j ≤ k
    · have htoNat : ((k : ℤ) - (j : ℤ)).toNat = k - j := by omega
      simp [hjk, causalExtend_def, htoNat]
    · have hneg : (k : ℤ) - (j : ℤ) < 0 := by omega
      simp [hjk, causalExtend_of_neg _ hneg]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjk : j ≤ k
    · have htoNat : ((k : ℤ) - (j : ℤ)).toNat = k - j := by omega
      simp [hjk, causalExtend_def, htoNat]
    · have hneg : (k : ℤ) - (j : ℤ) < 0 := by omega
      simp [hjk, causalExtend_of_neg _ hneg]

/-- Autoregressive lag polynomial $1 - \sum_{j=1}^p \mathrm{ar}(j)\, X^j$ in $\mathbb{R}[X]$. -/
def arLagPoly (p : ℕ) (ar : ℕ → ℝ) : Polynomial ℝ :=
  1 - ∑ j ∈ Finset.Icc 1 p, Polynomial.C (ar j) * Polynomial.X ^ j

theorem arLagPoly_def (p : ℕ) (ar : ℕ → ℝ) :
    arLagPoly p ar = 1 - ∑ j ∈ Finset.Icc 1 p, Polynomial.C (ar j) * Polynomial.X ^ j := by rfl

/-- Moving-average lag polynomial $1 + \sum_{j=1}^q \mathrm{ma}(j)\, X^j$ in $\mathbb{R}[X]$. -/
def maLagPoly (q : ℕ) (ma : ℕ → ℝ) : Polynomial ℝ :=
  1 + ∑ j ∈ Finset.Icc 1 q, Polynomial.C (ma j) * Polynomial.X ^ j

theorem maLagPoly_def (q : ℕ) (ma : ℕ → ℝ) :
    maLagPoly q ma = 1 + ∑ j ∈ Finset.Icc 1 q, Polynomial.C (ma j) * Polynomial.X ^ j := by rfl

@[simp]
theorem arLagPoly_coeff_zero (p : ℕ) (ar : ℕ → ℝ) :
    (arLagPoly p ar).coeff 0 = 1 := by
  simp [arLagPoly]

@[simp]
theorem maLagPoly_coeff_zero (q : ℕ) (ma : ℕ → ℝ) :
    (maLagPoly q ma).coeff 0 = 1 := by
  simp [maLagPoly]

theorem arLagPoly_coeff_pos (p : ℕ) (ar : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (arLagPoly p ar).coeff k = if k ≤ p then -ar k else 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [arLagPoly, Polynomial.coeff_one, hk0, hk]
  split_ifs <;> ring

theorem maLagPoly_coeff_pos (q : ℕ) (ma : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (maLagPoly q ma).coeff k = if k ≤ q then ma k else 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [maLagPoly, Polynomial.coeff_one, hk0, hk]

/-! ### 2. Time Scalings and Energy Growth Condition -/

/-- The two asymptotic time-scaling regimes $\mathcal{F} = \{(f_a(k)), (f_b(k))\}$ of Section 6:
`regimeA` corresponds to $f_a(k) = k + 1$ and `regimeB` corresponds to $f_b(k) = 1$. -/
inductive TimeScaling : Type
  | regimeA
  | regimeB
  deriving DecidableEq, Repr

/-- Evaluation of a `TimeScaling` mode at discrete time $k \in \mathbb{N}$. -/
def TimeScaling.eval : TimeScaling → ℕ → ℝ
  | .regimeA, k => (k : ℝ) + 1
  | .regimeB, _ => 1

@[simp]
theorem TimeScaling.eval_regimeA (k : ℕ) : TimeScaling.regimeA.eval k = (k : ℝ) + 1 := by rfl

@[simp]
theorem TimeScaling.eval_regimeB (k : ℕ) : TimeScaling.regimeB.eval k = 1 := by rfl

theorem TimeScaling.eval_pos (reg : TimeScaling) (k : ℕ) : 0 < reg.eval k := by
  cases reg
  · simp only [TimeScaling.eval_regimeA]; positivity
  · simp only [TimeScaling.eval_regimeB]; exact zero_lt_one

theorem TimeScaling.eval_mono (reg : TimeScaling) {m n : ℕ} (h : m ≤ n) :
    reg.eval m ≤ reg.eval n := by
  cases reg
  · simp only [TimeScaling.eval_regimeA]
    linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr h]
  · simp

/-- Equivalence between `g =o[atTop] reg.eval` and `g k / reg.eval k → 0`. -/
theorem isLittleO_timeScaling_iff_tendsto_div {g : ℕ → ℝ} {reg : TimeScaling} :
    g =o[atTop] reg.eval ↔ Tendsto (fun k ↦ g k / reg.eval k) atTop (𝓝 0) :=
  Asymptotics.isLittleO_iff_tendsto'
    (Eventually.of_forall fun k hf ↦ absurd hf (reg.eval_pos k).ne')

/-- Cumulative energy growth condition (729):
$\|\widehat{\pmb{\theta}}(k)\|^2 = \alpha\, f(k) + o(f(k))$ with $\alpha > 0$. -/
def HasEnergyGrowth {N : ℕ} (thetaHat : ℕ → Fin N → ℝ) (α : ℝ) (reg : TimeScaling) : Prop :=
  0 < α ∧
    (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i : Fin N, (thetaHat m i) ^ 2) - α * reg.eval k)
      =o[atTop] reg.eval

theorem hasEnergyGrowth_def {N : ℕ} (thetaHat : ℕ → Fin N → ℝ) (α : ℝ) (reg : TimeScaling) :
    HasEnergyGrowth thetaHat α reg =
      (0 < α ∧
        (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i : Fin N, (thetaHat m i) ^ 2) - α * reg.eval k)
          =o[atTop] reg.eval) := by rfl

theorem HasEnergyGrowth.alpha_pos {N : ℕ} {thetaHat : ℕ → Fin N → ℝ} {α : ℝ}
    {reg : TimeScaling} (h : HasEnergyGrowth thetaHat α reg) : 0 < α := h.1

theorem HasEnergyGrowth.tendsto_div {N : ℕ} {thetaHat : ℕ → Fin N → ℝ} {α : ℝ}
    {reg : TimeScaling} (h : HasEnergyGrowth thetaHat α reg) :
    Tendsto
      (fun k ↦ (∑ m ∈ Finset.range (k + 1), ∑ i : Fin N, (thetaHat m i) ^ 2) / reg.eval k)
      atTop (𝓝 α) := by
  have hlim : Tendsto
      (fun k ↦ ((∑ m ∈ Finset.range (k + 1), ∑ i : Fin N, (thetaHat m i) ^ 2) - α * reg.eval k) /
        reg.eval k + α) atTop (𝓝 (0 + α)) :=
    (isLittleO_timeScaling_iff_tendsto_div.mp h.2).add_const α
  rw [zero_add] at hlim
  refine hlim.congr fun k ↦ ?_
  have hf : reg.eval k ≠ 0 := (reg.eval_pos k).ne'
  field_simp [hf]
  ring

/-! ### 3. Communication Graph and Consensus Matrix (Assumption 2) -/

/-- Spectral decomposition (396)–(407) of a symmetric consensus matrix
$W \in \mathbb{R}^{\iota \times \iota}$:
$W = \frac{1}{|\iota|}\mathbf{1}\mathbf{1}^T + S\,\mathrm{diag}(d)\,S^T$ where $S$ is an
orthonormal disagreement basis (`Matrix.IsDisagreementBasis S`) and $|d_j| < 1$ for all $j$. -/
def HasConsensusEigenDecomp {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) : Prop :=
  ∃ (S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ) (d : Fin (Fintype.card ι - 1) → ℝ),
    Matrix.IsDisagreementBasis S ∧ (∀ j, |d j| < 1) ∧
      W = Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
            S * Matrix.diagonal d * Sᵀ

theorem hasConsensusEigenDecomp_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) :
    HasConsensusEigenDecomp W =
      (∃ (S : Matrix ι (Fin (Fintype.card ι - 1)) ℝ) (d : Fin (Fintype.card ι - 1) → ℝ),
        Matrix.IsDisagreementBasis S ∧ (∀ j, |d j| < 1) ∧
          W = Matrix.vecMulVec (Matrix.consensusUnitVec ι) (Matrix.consensusUnitVec ι) +
                S * Matrix.diagonal d * Sᵀ) := by rfl

/-- Off-diagonal sparsity condition for weight matrix $W$ on communication graph $G$:
$W_{i,j} = 0$ whenever $i \ne j$ and $j \notin \mathcal{N}_i$. -/
def IsNetworkSparse {V : Type*} (G : SimpleGraph V) (W : Matrix V V ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0

theorem isNetworkSparse_def {V : Type*} (G : SimpleGraph V) (W : Matrix V V ℝ) :
    IsNetworkSparse G W = (∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0) := by rfl

/-- **Assumption 2 (Connected network & consensus matrix)** of Section 3.2:
$G$ is a nonempty connected simple graph, $W$ conforms to the off-diagonal sparsity of $G$,
and $W$ admits the consensus eigendecomposition (396)–(407). -/
def Assumption2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Matrix V V ℝ) : Prop :=
  Nonempty V ∧ G.Connected ∧ IsNetworkSparse G W ∧ HasConsensusEigenDecomp W

theorem assumption2_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Matrix V V ℝ) :
    Assumption2 G W =
      (Nonempty V ∧ G.Connected ∧ IsNetworkSparse G W ∧ HasConsensusEigenDecomp W) := by rfl

theorem HasConsensusEigenDecomp.isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : HasConsensusEigenDecomp W) : W.IsSymm := by
  obtain ⟨S, d, _, _, rfl⟩ := hW
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_vecMulVec,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

theorem HasConsensusEigenDecomp.mulVec_consensusUnitVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {W : Matrix ι ι ℝ} (hW : HasConsensusEigenDecomp W) :
    W *ᵥ Matrix.consensusUnitVec ι = Matrix.consensusUnitVec ι := by
  obtain ⟨S, d, hS, _, rfl⟩ := hW
  rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec, Matrix.consensusUnitVec_dotProduct_self,
    op_smul_eq_smul, one_smul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hS.transpose_mulVec_consensusUnitVec, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

theorem HasConsensusEigenDecomp.mulVec_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {W : Matrix ι ι ℝ} (hW : HasConsensusEigenDecomp W) (c : ℝ) :
    W *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  have hpos : (0 : ℝ) < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hfun : (fun _ : ι ↦ c) = (c * Real.sqrt (Fintype.card ι)) • Matrix.consensusUnitVec ι := by
    ext i
    simp [Matrix.consensusUnitVec_apply, hpos.ne']
  rw [hfun, Matrix.mulVec_smul, hW.mulVec_consensusUnitVec]

theorem HasConsensusEigenDecomp.const_vecMul {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {W : Matrix ι ι ℝ} (hW : HasConsensusEigenDecomp W) (c : ℝ) :
    (fun _ ↦ c) ᵥ* W = fun _ ↦ c := by
  rw [← Matrix.mulVec_transpose, hW.isSymm.eq, hW.mulVec_const]

theorem HasConsensusEigenDecomp.isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hW : HasConsensusEigenDecomp W) : W.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hW.isSymm

/-! ### 4. Spatially Independent Noise, Covariance, Cholesky Whitening, and RCD -/

/-- Finite-horizon noise covariance matrix $\pmb{\Sigma}_i(k) \in \mathbb{R}^{(k+1) \times (k+1)}$
of agent $i$'s noise history $(n_i(0), \dots, n_i(k))^T$. -/
def noiseCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  ProbabilityTheory.vecCov P (fun ω (r : Fin (k + 1)) ↦ n i r ω)

theorem noiseCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) :
    noiseCov P n i k = ProbabilityTheory.vecCov P (fun ω (r : Fin (k + 1)) ↦ n i r ω) := by rfl

@[simp]
theorem noiseCov_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) (r s : Fin (k + 1)) :
    noiseCov P n i k r s = cov[n i r, n i s; P] := by rfl

/-- Canonical Cholesky factor $\pmb{L}_i(k)$ of a positive-definite noise covariance
$\pmb{\Sigma}_i(k)$, via `TauCeti.cholesky`. -/
def choleskyFactor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ)
    (hpd : (noiseCov P n i k).PosDef) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (TauCeti.cholesky
    ⟨⟨noiseCov P n i k, isHermitian_iff_isSelfAdjoint.mp hpd.isHermitian⟩, hpd⟩).1

theorem choleskyFactor_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ)
    (hpd : (noiseCov P n i k).PosDef) :
    choleskyFactor P n i k hpd =
      (TauCeti.cholesky
        ⟨⟨noiseCov P n i k, isHermitian_iff_isSelfAdjoint.mp hpd.isHermitian⟩, hpd⟩).1 := by
  rfl

theorem choleskyFactor_isPosDiagLowerTriangular {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ)
    (hpd : (noiseCov P n i k).PosDef) :
    (choleskyFactor P n i k hpd).IsPosDiagLowerTriangular :=
  Matrix.PosDef.cholesky_isPosDiagLowerTriangular hpd

theorem choleskyFactor_mul_transpose {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ)
    (hpd : (noiseCov P n i k).PosDef) :
    choleskyFactor P n i k hpd * (choleskyFactor P n i k hpd)ᵀ = noiseCov P n i k :=
  Matrix.PosDef.cholesky_mul_transpose hpd

theorem eq_choleskyFactor_of_isPosDiagLowerTriangular {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : ℕ} (n : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ)
    (hpd : (noiseCov P n i k).PosDef)
    {L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hL : L.IsPosDiagLowerTriangular) (hLL : L * Lᵀ = noiseCov P n i k) :
    L = choleskyFactor P n i k hpd :=
  Matrix.PosDef.eq_cholesky_of_isPosDiagLowerTriangular hpd hL hLL

/-- Finite-horizon whitened vector $\widehat{\pmb{z}}_i(k) = \pmb{L}_i(k)^{-1} \pmb{z}_i(k)$
of (514)/(519)/(635). -/
def whitenVec {k : ℕ} (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (z : ℕ → ℝ) :
    Fin (k + 1) → ℝ :=
  L⁻¹ *ᵥ fun r : Fin (k + 1) ↦ z r

theorem whitenVec_def {k : ℕ} (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (z : ℕ → ℝ) :
    whitenVec L z = L⁻¹ *ᵥ fun r : Fin (k + 1) ↦ z r := by rfl

/-- Scalar innovation $\widehat{z}_i(k)$ given by the last coordinate of
$\pmb{L}_i(k)^{-1} \pmb{z}_i(k)$ (eqs. (552)–(557)). -/
def whitenStep {k : ℕ} (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (z : ℕ → ℝ) : ℝ :=
  whitenVec L z (Fin.last k)

theorem whitenStep_def {k : ℕ} (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (z : ℕ → ℝ) :
    whitenStep L z = (L⁻¹ *ᵥ fun r : Fin (k + 1) ↦ z r) (Fin.last k) := by rfl

/-- Process-level spatially independent zero-mean Gaussian noise assumption required for the
distributed whitening and RCD performance theorem (Theorem 3, Section 6.1):
1. Noise trajectories $(n_i(\cdot))_{i=1}^N$ are independent across agents (`iIndepFun`);
2. Each agent's finite-horizon noise vector $(n_i(0), \dots, n_i(k))$ has a zero-mean Gaussian
   distribution with positive-definite covariance matrix $\pmb{\Sigma}_i(k)$. -/
def HasSpatiallyIndepGaussianNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (n : Fin N → ℕ → Ω → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun (fun i ω k ↦ n i k ω) P ∧
    (∀ i k, ProbabilityTheory.HasGaussianLaw (fun ω (r : Fin (k + 1)) ↦ n i r ω) P) ∧
    (∀ i k, ∫ ω, n i k ω ∂P = 0) ∧
    (∀ i k, (noiseCov P n i k).PosDef)

theorem hasSpatiallyIndepGaussianNoise_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (n : Fin N → ℕ → Ω → ℝ) :
    HasSpatiallyIndepGaussianNoise P n =
      (ProbabilityTheory.iIndepFun (fun i ω k ↦ n i k ω) P ∧
        (∀ i k, ProbabilityTheory.HasGaussianLaw (fun ω (r : Fin (k + 1)) ↦ n i r ω) P) ∧
        (∀ i k, ∫ ω, n i k ω ∂P = 0) ∧
        (∀ i k, (noiseCov P n i k).PosDef)) := by rfl

/-- Running consensus detector (RCD) vector dynamics (438) & (567):
$l(k) = W l(k - 1) + \widehat{\Theta}(k) \widehat{y}(k)
  - \frac{1}{2} \widehat{\Theta}(k)^2 \mathbf{1}$
for $k \ge 0$, starting from $l(-1) = 0$. -/
def rcdUpdate {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (thetaHat yHat : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => fun i ↦ thetaHat 0 i * yHat 0 i - (thetaHat 0 i) ^ 2 / 2
  | k + 1 =>
      W *ᵥ rcdUpdate W thetaHat yHat k +
        fun i ↦ thetaHat (k + 1) i * yHat (k + 1) i - (thetaHat (k + 1) i) ^ 2 / 2

@[simp]
theorem rcdUpdate_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (thetaHat yHat : ℕ → Fin N → ℝ) (i : Fin N) :
    rcdUpdate W thetaHat yHat 0 i = thetaHat 0 i * yHat 0 i - (thetaHat 0 i) ^ 2 / 2 := by rfl

@[simp]
theorem rcdUpdate_succ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (thetaHat yHat : ℕ → Fin N → ℝ) (k : ℕ) :
    rcdUpdate W thetaHat yHat (k + 1) =
      W *ᵥ rcdUpdate W thetaHat yHat k +
        fun i ↦ thetaHat (k + 1) i * yHat (k + 1) i - (thetaHat (k + 1) i) ^ 2 / 2 := by rfl

/-- Local detector decision rule (452): $D_i(k) = 1$ if $l_i(k) \ge \gamma$ and $0$ otherwise. -/
def localDetector {N : ℕ} {Ω : Type*} (γ : ℝ) (l : ℕ → Ω → Fin N → ℝ)
    (i : Fin N) (k : ℕ) (ω : Ω) : Fin 2 :=
  if γ ≤ l k ω i then 1 else 0

theorem localDetector_def {N : ℕ} {Ω : Type*} (γ : ℝ) (l : ℕ → Ω → Fin N → ℝ)
    (i : Fin N) (k : ℕ) (ω : Ω) :
    localDetector γ l i k ω = if γ ≤ l k ω i then 1 else 0 := by rfl

@[simp]
theorem localDetector_eq_one_iff {N : ℕ} {Ω : Type*} (γ : ℝ) (l : ℕ → Ω → Fin N → ℝ)
    (i : Fin N) (k : ℕ) (ω : Ω) :
    localDetector γ l i k ω = 1 ↔ γ ≤ l k ω i := by
  simp [localDetector]

@[simp]
theorem localDetector_eq_zero_iff {N : ℕ} {Ω : Type*} (γ : ℝ) (l : ℕ → Ω → Fin N → ℝ)
    (i : Fin N) (k : ℕ) (ω : Ω) :
    localDetector γ l i k ω = 0 ↔ l k ω i < γ := by
  simp [localDetector, not_le]

/-- Probability of false alarm (711): $\mathbb{P}_{F,i}(k) := \mathbb{P}_{H_0}(D_i(k) = 1)$. -/
def probFalseAlarm {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (lH0 : ℕ → Ω → Fin N → ℝ) (i : Fin N) (k : ℕ) : ℝ :=
  P.real {ω | localDetector γ lH0 i k ω = 1}

theorem probFalseAlarm_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (lH0 : ℕ → Ω → Fin N → ℝ) (i : Fin N) (k : ℕ) :
    probFalseAlarm P γ lH0 i k = P.real {ω | γ ≤ lH0 k ω i} := by
  simp [probFalseAlarm]

/-- Probability of miss detection (714): $\mathbb{P}_{M,i}(k) := \mathbb{P}_{H_1}(D_i(k) = 0)$. -/
def probMiss {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (lH1 : ℕ → Ω → Fin N → ℝ) (i : Fin N) (k : ℕ) : ℝ :=
  P.real {ω | localDetector γ lH1 i k ω = 0}

theorem probMiss_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (γ : ℝ) (lH1 : ℕ → Ω → Fin N → ℝ) (i : Fin N) (k : ℕ) :
    probMiss P γ lH1 i k = P.real {ω | lH1 k ω i < γ} := by
  simp [probMiss]

/-! ### 5. ARMA Sensing and Noise Specifications (Section 3.1 & Section 6.2) -/

/-- Agent-wise ARMA coefficients $(p_i, q_i, a_i, b_i, \bar p_i, \bar q_i, \bar a_i, \bar b_i)$
together with noise scale $\sigma > 0$ and signal amplitude $A \ne 0$ (eqs. (366), (368)). -/
@[ext]
structure DistributedARMA (N : ℕ) where
  /-- Noise autoregressive orders $p_i$. -/
  p : Fin N → ℕ
  /-- Noise moving-average orders $q_i$. -/
  q : Fin N → ℕ
  /-- Noise autoregressive coefficients $a_i(j)$. -/
  a : Fin N → ℕ → ℝ
  /-- Noise moving-average coefficients $b_i(j)$. -/
  b : Fin N → ℕ → ℝ
  /-- Signal autoregressive orders $\bar{p}_i$. -/
  pBar : Fin N → ℕ
  /-- Signal moving-average orders $\bar{q}_i$. -/
  qBar : Fin N → ℕ
  /-- Signal autoregressive coefficients $\bar{a}_i(j)$. -/
  aBar : Fin N → ℕ → ℝ
  /-- Signal moving-average coefficients $\bar{b}_i(j)$. -/
  bBar : Fin N → ℕ → ℝ
  /-- Noise standard deviation $\sigma > 0$. -/
  sigma : ℝ
  /-- Positivity of noise standard deviation $\sigma > 0$. -/
  sigma_pos : 0 < sigma
  /-- Signal impulse scaling $A \ne 0$. -/
  amp : ℝ
  /-- Nonvanishing of signal impulse scaling $A \ne 0$. -/
  amp_ne_zero : amp ≠ 0

/-- Deterministic ARMA signal $\theta_i(k)$ of eq. (368): impulse response of
$\mathrm{ARMA}(\bar p_i, \bar q_i)$ driven by $A\,\delta(k)$. -/
def armaSignalSeq {N : ℕ} (M : DistributedARMA N) (i : Fin N) : ℕ → ℝ :=
  armaRec (M.pBar i) (M.qBar i) (M.aBar i) (M.bBar i) (fun k ↦ M.amp * unitImpulseReal k)

theorem armaSignalSeq_def {N : ℕ} (M : DistributedARMA N) (i : Fin N) :
    armaSignalSeq M i =
      armaRec (M.pBar i) (M.qBar i) (M.aBar i) (M.bBar i) (fun k ↦ M.amp * unitImpulseReal k) := by
  rfl

/-- Additive ARMA observation noise $n_i(k)$ of eq. (366) driven by scaled white Gaussian noise
$\sigma\,\epsilon_i(k)$. -/
def armaNoiseSeq {N : ℕ} {Ω : Type*} (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) (ω : Ω) : ℝ :=
  armaRec (M.p i) (M.q i) (M.a i) (M.b i) (fun t ↦ M.sigma * eps i t ω) k

theorem armaNoiseSeq_def {N : ℕ} {Ω : Type*} (M : DistributedARMA N)
    (eps : Fin N → ℕ → Ω → ℝ) (i : Fin N) (k : ℕ) (ω : Ω) :
    armaNoiseSeq M eps i k ω =
      armaRec (M.p i) (M.q i) (M.a i) (M.b i) (fun t ↦ M.sigma * eps i t ω) k := by rfl

/-- Standard Gaussian white noise driver across $N$ agents and discrete time $k \ge 0$:
$\epsilon_i(k)$ are mutually independent across $(i, k)$ and each has law $\mathcal{N}(0, 1)$. -/
def IsStandardGaussianWGN {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (eps : Fin N → ℕ → Ω → ℝ) : Prop :=
  ProbabilityTheory.iIndepFun (fun (ik : Fin N × ℕ) ω ↦ eps ik.1 ik.2 ω) P ∧
    ∀ i k, ProbabilityTheory.HasLaw (fun ω ↦ eps i k ω) (gaussianReal 0 1) P

theorem isStandardGaussianWGN_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} (eps : Fin N → ℕ → Ω → ℝ) :
    IsStandardGaussianWGN P eps =
      (ProbabilityTheory.iIndepFun (fun (ik : Fin N × ℕ) ω ↦ eps ik.1 ik.2 ω) P ∧
        ∀ i k, ProbabilityTheory.HasLaw (fun ω ↦ eps i k ω) (gaussianReal 0 1) P) := by rfl

/-- Corrected rational transfer denominator of $\widehat{\Theta}_i(z^{-1})$ (in $w = z^{-1}$)
matching (366), (368), and (659):
$$C_{\mathrm{raw},i}(w) = \left(1 + \sum_{j=1}^{q_i} b_i(j)\, w^j\right)
  \left(1 - \sum_{j=1}^{\bar p_i} \bar a_i(j)\, w^j\right).$$ -/
def rawWhitenedDenom {N : ℕ} (M : DistributedARMA N) (i : Fin N) : Polynomial ℝ :=
  maLagPoly (M.q i) (M.b i) * arLagPoly (M.pBar i) (M.aBar i)

theorem rawWhitenedDenom_def {N : ℕ} (M : DistributedARMA N) (i : Fin N) :
    rawWhitenedDenom M i = maLagPoly (M.q i) (M.b i) * arLagPoly (M.pBar i) (M.aBar i) := by rfl

/-- Corrected rational transfer numerator of $\widehat{\Theta}_i(z^{-1})$ (in $w = z^{-1}$)
matching (366), (368), and (659):
$$D_{\mathrm{raw},i}(w) = \frac{A}{\sigma}\left(1 - \sum_{j=1}^{p_i} a_i(j)\, w^j\right)
  \left(1 + \sum_{j=1}^{\bar q_i} \bar b_i(j)\, w^j\right).$$ -/
def rawWhitenedNum {N : ℕ} (M : DistributedARMA N) (i : Fin N) : Polynomial ℝ :=
  Polynomial.C (M.amp / M.sigma) * arLagPoly (M.p i) (M.a i) * maLagPoly (M.qBar i) (M.bBar i)

theorem rawWhitenedNum_def {N : ℕ} (M : DistributedARMA N) (i : Fin N) :
    rawWhitenedNum M i =
      Polynomial.C (M.amp / M.sigma) * arLagPoly (M.p i) (M.a i) *
        maLagPoly (M.qBar i) (M.bBar i) := by
  rfl

/-- Reduced coprime strictly-proper rational ARMA hypothesis (**Assumption 3**, Section 3.2,
with the corrected $p_i \leftrightarrow q_i$ correspondence) for agent $i$:
after cancelling any common polynomial factor $G_i(w)$ ($G_i(0) \ne 0$) between `rawWhitenedNum` and
`rawWhitenedDenom`, the reduced rational transfer function $D_i(w) / C_i(w)$ satisfies:
1. $C_i(0) = 1$, $D_i$ and $C_i$ have no common roots in $\mathbb{C}$ (no zero-pole cancellations);
2. Strictly proper: $\deg D_i < \deg C_i$ (in particular $1 \le \deg C_i$);
3. Simple poles: $C_i$ is separable (so its $P_i = \deg C_i$ roots $w_{i,j}$ in $\mathbb{C}$ are
   distinct and nonzero, yielding distinct nonzero poles $p_{i,j} = w_{i,j}^{-1}$);
4. Stability and unique dominant pole: $\max_j |p_{i,j}| \le 1$, attained at a unique pole. -/
structure IsReducedARMATransfer (C D : Polynomial ℝ) : Prop where
  /-- Constant coefficient $C(0) = 1$. -/
  denom_coeff_zero : C.coeff 0 = 1
  /-- Strictly proper transfer function ($\deg D < \deg C$). -/
  degree_lt : D.degree < C.degree
  /-- No zero-pole cancellations in $\mathbb{C}$. -/
  no_common_roots : ∀ z : ℂ, Polynomial.aeval z C = 0 → Polynomial.aeval z D ≠ 0
  /-- Simple poles ($C$ is separable). -/
  separable : C.Separable
  /-- Stability ($\rho \le 1$): every pole $p = w^{-1}$ has $|p| \le 1$, i.e., $1 \le \|w\|$. -/
  poles_stable : ∀ w : ℂ, Polynomial.aeval w C = 0 → 1 ≤ ‖w‖
  /-- Unique dominant pole: there is a unique root $w_1$ minimizing $\|w\|$ (maximizing
  $|w^{-1}|$). -/
  unique_dominant_pole :
    ∃ w₁ : ℂ, Polynomial.aeval w₁ C = 0 ∧
      ∀ w : ℂ, Polynomial.aeval w C = 0 → w ≠ w₁ → ‖w₁‖ < ‖w‖

end Papers.arxiv_2304_07225
