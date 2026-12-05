/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.Cayley
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Graph-Theoretical Modeling and MISO Optimality of Beyond Diagonal RIS

This module re-exports `Papers.arxiv_2305_05013.Cayley` (Section II admittance synthesis and
Cayley scattering transform) and formalizes the MISO channel model, spectral-norm received power
upper bound, dominant singular vector existence, unconditional MISO optimality of the
fully-connected BD-RIS architecture, and generic MISO optimality of Nerini, Shen, Li, and Clerckx
(`arXiv:2305.05013v2`, Sections II–III).

## Main declarations

* `Papers.arxiv_2305_05013.misoChannel`, `receivedPower`, `receivedPowerUpperBound`, and
  `receivedPower_le_upperBound`: MISO channel, received power, and spectral-norm upper bound.
* `Papers.arxiv_2305_05013.AchievesMISOUpperBound`, `IsMISOOptimal`, and
  `IsGenericallyMISOOptimal`: channel-wise, universal, and generic MISO optimality predicates.
* `Papers.arxiv_2305_05013.exists_dominantSingularPair`, `dominantRightSingularVec`, and
  `dominantLeftSingularVec`: dominant singular vector pair existence and canonical choices.
* `Papers.arxiv_2305_05013.top_isMISOOptimal`: unconditional MISO optimality of the
  fully-connected BD-RIS architecture $K_N = \top$.
-/

public section

namespace Papers.arxiv_2305_05013

open Complex Matrix SimpleGraph

section MISO

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Overall MISO channel $\mathbf{h} = \mathbf{h}_{RI} \boldsymbol{\Theta} \mathbf{H}_{IT}
\in \mathbb{C}^{1 \times W}$ (\eqref{eq:H}). -/
@[expose] def misoChannel (hRI : Matrix (Fin 1) V ℂ) (Θ : Matrix V V ℂ)
    (HIT : Matrix V W ℂ) : Matrix (Fin 1) W ℂ :=
  hRI * Θ * HIT

omit [Fintype W] in
/-- Unfolding lemma for `misoChannel`. -/
theorem misoChannel_def (hRI : Matrix (Fin 1) V ℂ) (Θ : Matrix V V ℂ)
    (HIT : Matrix V W ℂ) :
    misoChannel hRI Θ HIT = hRI * Θ * HIT := rfl

/-- Received signal power $P_R = P_T |\mathbf{h}_{RI} \boldsymbol{\Theta} \mathbf{H}_{IT}
\mathbf{w}|^2$ (\eqref{eq:received power}). -/
@[expose] noncomputable def receivedPower (PT : ℝ) (hRI : Matrix (Fin 1) V ℂ)
    (Θ : Matrix V V ℂ) (HIT : Matrix V W ℂ)
    (w : W → ℂ) : ℝ :=
  PT * Complex.normSq (((misoChannel hRI Θ HIT) *ᵥ w) 0)

/-- Unfolding lemma for `receivedPower`. -/
theorem receivedPower_def (PT : ℝ) (hRI : Matrix (Fin 1) V ℂ)
    (Θ : Matrix V V ℂ) (HIT : Matrix V W ℂ)
    (w : W → ℂ) :
    receivedPower PT hRI Θ HIT w =
      PT * Complex.normSq (((misoChannel hRI Θ HIT) *ᵥ w) 0) := rfl

/-- Euclidean $\ell^2$-norm squared of a complex vector. -/
@[expose] noncomputable def vecNormSq {K : Type*} [Fintype K] (v : K → ℂ) : ℝ :=
  ∑ i : K, Complex.normSq (v i)

/-- Unfolding lemma for `vecNormSq`. -/
theorem vecNormSq_def {K : Type*} [Fintype K] (v : K → ℂ) :
    vecNormSq v = ∑ i : K, Complex.normSq (v i) := by
  unfold vecNormSq; rfl

variable [DecidableEq V] [DecidableEq W]

/-- Spectral-norm upper bound $\bar{P}_R = P_T \|\mathbf{h}_{RI}\|_2^2 \|\mathbf{H}_{IT}\|_2^2$
(\eqref{eq:PR-UB}), using the Euclidean operator norm on $\mathbb{C}^W \to \mathbb{C}^V$. -/
@[expose] noncomputable def receivedPowerUpperBound (PT : ℝ) (hRI : Matrix (Fin 1) V ℂ)
    (HIT : Matrix V W ℂ) : ℝ :=
  PT * vecNormSq (hRI 0) * ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2

omit [DecidableEq V] in
/-- Unfolding lemma for `receivedPowerUpperBound`. -/
theorem receivedPowerUpperBound_def (PT : ℝ) (hRI : Matrix (Fin 1) V ℂ)
    (HIT : Matrix V W ℂ) :
    receivedPowerUpperBound PT hRI HIT =
      PT * vecNormSq (hRI 0) * ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := rfl

/-- Sub-multiplicativity upper bound (\eqref{eq:PR-UB}): for $P_T \ge 0$, any unitary scattering
matrix $\boldsymbol{\Theta} \in U(V)$, and any unit-norm precoder $\|\mathbf{w}\|_2 = 1$,
$P_R \le \bar{P}_R$. -/
theorem receivedPower_le_upperBound {PT : ℝ} (hPT : 0 ≤ PT)
    (hRI : Matrix (Fin 1) V ℂ) {Θ : Matrix V V ℂ}
    (hΘ : Θ ∈ Matrix.unitaryGroup V ℂ) (HIT : Matrix V W ℂ)
    {w : W → ℂ} (hw : vecNormSq w = 1) :
    receivedPower PT hRI Θ HIT w ≤ receivedPowerUpperBound PT hRI HIT := by
  let u : EuclideanSpace ℂ V := WithLp.toLp 2 (star (hRI 0))
  let v : EuclideanSpace ℂ V := WithLp.toLp 2 ((Θ * HIT) *ᵥ w)
  let wE : EuclideanSpace ℂ W := WithLp.toLp 2 w
  have hinner : @inner ℂ _ _ u v = ((misoChannel hRI Θ HIT) *ᵥ w) 0 := by
    simp only [u, v, EuclideanSpace.inner_eq_star_dotProduct, star_star, misoChannel,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [Matrix.mulVec_apply, dotProduct_comm]
    rfl
  have hcs := norm_inner_le_norm (𝕜 := ℂ) u v
  have hcs_sq : Complex.normSq (((misoChannel hRI Θ HIT) *ᵥ w) 0) ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← hinner, ← Complex.sq_norm]
    nlinarith [norm_nonneg (@inner ℂ _ _ u v), norm_nonneg u, norm_nonneg v]
  have hu_sq : ‖u‖ ^ 2 = vecNormSq (hRI 0) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, vecNormSq, Complex.normSq_eq_norm_sq]
  have hv_norm : ‖v‖ = ‖WithLp.toLp 2 (HIT *ᵥ w)‖ := by
    let y : V → ℂ := HIT *ᵥ w
    let z : EuclideanSpace ℂ V := WithLp.toLp 2 y
    have hv_sq : ‖v‖ ^ 2 = ∑ i : V, Complex.normSq ((Θ *ᵥ y) i) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, y, Matrix.mulVec_mulVec, Complex.normSq_eq_norm_sq]
    have hz_sq : ‖z‖ ^ 2 = ∑ i : V, Complex.normSq (y i) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [z, Complex.normSq_eq_norm_sq]
    have hdot_eq : star (Θ *ᵥ y) ⬝ᵥ (Θ *ᵥ y) = star y ⬝ᵥ y := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hΘ, Matrix.vecMul_one]
    have hsum_eq :
        ∑ i : V, Complex.normSq ((Θ *ᵥ y) i) = ∑ i : V, Complex.normSq (y i) := by
      have hre := congrArg Complex.re hdot_eq
      simpa [dotProduct, Pi.star_apply, Complex.mul_re, Complex.normSq_apply] using hre
    have hsq_eq : ‖v‖ ^ 2 = ‖z‖ ^ 2 := by rw [hv_sq, hz_sq, hsum_eq]
    nlinarith [norm_nonneg v, norm_nonneg z]
  have hw_norm : ‖wE‖ = 1 := by
    have hw_sq : ‖wE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [wE, vecNormSq, Complex.normSq_eq_norm_sq] using hw
    nlinarith [norm_nonneg wE]
  have hHIT_le : ‖WithLp.toLp 2 (HIT *ᵥ w)‖ ≤ ‖HIT.toEuclideanLin.toContinuousLinearMap‖ := by
    have hlin : WithLp.toLp 2 (HIT *ᵥ w) = HIT.toEuclideanLin.toContinuousLinearMap wE := by
      ext i
      simp [wE, Matrix.toEuclideanLin]
    rw [hlin]
    calc
      ‖HIT.toEuclideanLin.toContinuousLinearMap wE‖ ≤
          ‖HIT.toEuclideanLin.toContinuousLinearMap‖ * ‖wE‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖HIT.toEuclideanLin.toContinuousLinearMap‖ := by rw [hw_norm, mul_one]
  have hv_sq : ‖v‖ ^ 2 ≤ ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    rw [hv_norm]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact hHIT_le)
  rw [receivedPower, receivedPowerUpperBound, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hPT
  calc
    Complex.normSq (((misoChannel hRI Θ HIT) *ᵥ w) 0) ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := hcs_sq
    _ = vecNormSq (hRI 0) * ‖v‖ ^ 2 := by rw [hu_sq]
    _ ≤ vecNormSq (hRI 0) * ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hv_sq (hu_sq ▸ sq_nonneg ‖u‖)

/-- A BD-RIS with graph $G$ achieves the MISO upper bound on a given channel realization
$(\mathbf{h}_{RI}, \mathbf{H}_{IT})$ at reference impedance $Z_0 > 0$ if there exist a real
symmetric $G$-supported susceptance matrix $\mathbf{B}$ and a unit-norm precoder $\mathbf{w}$
achieving $P_R = \bar{P}_R$ for every transmit power $P_T \ge 0$. -/
@[expose] def AchievesMISOUpperBound (Z0 : ℝ) (G : SimpleGraph V)
    (hRI : Matrix (Fin 1) V ℂ) (HIT : Matrix V W ℂ) : Prop :=
  ∃ (B : Matrix V V ℝ) (w : W → ℂ),
    B.IsSymm ∧ B.IsGraphSupported G ∧ vecNormSq w = 1 ∧
      ∀ PT : ℝ, 0 ≤ PT →
        receivedPower PT hRI (cayleyScattering Z0 B) HIT w = receivedPowerUpperBound PT hRI HIT

/-- Unfolding lemma for `AchievesMISOUpperBound`. -/
theorem achievesMISOUpperBound_def (Z0 : ℝ) (G : SimpleGraph V)
    (hRI : Matrix (Fin 1) V ℂ) (HIT : Matrix V W ℂ) :
    AchievesMISOUpperBound Z0 G hRI HIT ↔
      ∃ (B : Matrix V V ℝ) (w : W → ℂ),
        B.IsSymm ∧ B.IsGraphSupported G ∧ vecNormSq w = 1 ∧
          ∀ PT : ℝ, 0 ≤ PT →
            receivedPower PT hRI (cayleyScattering Z0 B) HIT w =
              receivedPowerUpperBound PT hRI HIT :=
  Iff.rfl

omit [Fintype W] [DecidableEq W] in
/-- A BD-RIS with graph $G$ is MISO optimal (in the strict universal sense of Section III.A) if
it achieves the MISO upper bound for every channel realization $(\mathbf{h}_{RI}, \mathbf{H}_{IT})$.
-/
@[expose] def IsMISOOptimal (Z0 : ℝ) (G : SimpleGraph V)
    (W : Type*) [Fintype W] [DecidableEq W] : Prop :=
  ∀ (hRI : Matrix (Fin 1) V ℂ) (HIT : Matrix V W ℂ),
    AchievesMISOUpperBound Z0 G hRI HIT

omit [Fintype W] [DecidableEq W] in
/-- Unfolding lemma for `IsMISOOptimal`. -/
theorem isMISOOptimal_def (Z0 : ℝ) (G : SimpleGraph V)
    (W : Type*) [Fintype W] [DecidableEq W] :
    IsMISOOptimal Z0 G W ↔
      ∀ (hRI : Matrix (Fin 1) V ℂ) (HIT : Matrix V W ℂ),
        AchievesMISOUpperBound Z0 G hRI HIT :=
  Iff.rfl

omit [Fintype W] [DecidableEq W] in
/-- A BD-RIS with graph $G$ is generically MISO optimal if the set of channel realizations
$(\mathbf{h}_{RI}, \mathbf{H}_{IT})$ on which it achieves the MISO upper bound is open and dense.
-/
@[expose] def IsGenericallyMISOOptimal (Z0 : ℝ) (G : SimpleGraph V)
    (W : Type*) [Fintype W] [DecidableEq W] : Prop :=
  ∃ S : Set (Matrix (Fin 1) V ℂ × Matrix V W ℂ),
    IsOpen S ∧ Dense S ∧ ∀ ch ∈ S, AchievesMISOUpperBound Z0 G ch.1 ch.2

omit [Fintype W] [DecidableEq W] in
/-- Unfolding lemma for `IsGenericallyMISOOptimal`. -/
theorem isGenericallyMISOOptimal_def (Z0 : ℝ) (G : SimpleGraph V)
    (W : Type*) [Fintype W] [DecidableEq W] :
    IsGenericallyMISOOptimal Z0 G W ↔
      ∃ S : Set (Matrix (Fin 1) V ℂ × Matrix V W ℂ),
        IsOpen S ∧ Dense S ∧ ∀ ch ∈ S, AchievesMISOUpperBound Z0 G ch.1 ch.2 :=
  Iff.rfl

end MISO

section DominantSingular

private lemma vecNormSq_single_one {K : Type*} [Fintype K] [DecidableEq K] (k0 : K) :
    vecNormSq (Pi.single k0 (1 : ℂ)) = 1 := by
  rw [vecNormSq_def]
  simp [Pi.single_apply]

/-- Existence of a unit-norm dominant singular vector pair $(\mathbf{w}, \mathbf{u}_{IT})$ for
$\mathbf{H}_{IT} \in \mathbb{C}^{N \times M}$ ($N, M \ge 1$) satisfying
$\mathbf{H}_{IT}\mathbf{w} = \|\mathbf{H}_{IT}\|_2 \mathbf{u}_{IT}$. -/
theorem exists_dominantSingularPair {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (HIT : Matrix (Fin N) (Fin M) ℂ) :
    ∃ (w : Fin M → ℂ) (uIT : Fin N → ℂ),
      vecNormSq w = 1 ∧ vecNormSq uIT = 1 ∧
        HIT *ᵥ w = (‖HIT.toEuclideanLin.toContinuousLinearMap‖ : ℂ) • uIT := by
  let T := HIT.toEuclideanLin.toContinuousLinearMap
  let S : Set (EuclideanSpace ℂ (Fin M)) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let x0 : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (Pi.single ⟨0, hM⟩ (1 : ℂ))
  have hx0_mem : x0 ∈ S := by
    rw [mem_sphere_zero_iff_norm]
    have hx0_sq : ‖x0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 := vecNormSq_single_one (⟨0, hM⟩ : Fin M)
      simpa [x0, vecNormSq_def, Complex.normSq_eq_norm_sq] using h1
    nlinarith [norm_nonneg x0]
  obtain ⟨wE, hwE_mem, hwE_max⟩ :=
    hS_comp.exists_isMaxOn ⟨x0, hx0_mem⟩ T.continuous.norm.continuousOn
  have hwE_norm : ‖wE‖ = 1 := mem_sphere_zero_iff_norm.mp hwE_mem
  have hT_norm : ‖T‖ = ‖T wE‖ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg (T wE)) fun x ↦ ?_
      by_cases hx : x = 0
      · subst hx; simp
      · have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        let u : EuclideanSpace ℂ (Fin M) := ‖x‖⁻¹ • x
        have hu_mem : u ∈ S := by
          rw [mem_sphere_zero_iff_norm]
          simp [u, norm_smul, inv_mul_cancel₀ hxn]
        have hTu : ‖T u‖ ≤ ‖T wE‖ := hwE_max hu_mem
        have hTx : T x = (‖x‖ : ℂ) • T u := by
          rw [← T.map_smul]
          congr 1
          ext i
          simp only [u, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hxn, Complex.ofReal_one, one_mul]
        rw [hTx, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x), mul_comm]
        exact mul_le_mul_of_nonneg_right hTu (norm_nonneg x)
    · simpa [hwE_norm] using ContinuousLinearMap.le_opNorm T wE
  let w : Fin M → ℂ := wE.ofLp
  have hw_normSq : vecNormSq w = 1 := by
    rw [vecNormSq_def]
    have hwE_sq : ‖wE‖ ^ 2 = 1 := by rw [hwE_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hwE_sq
    simpa [w, Complex.normSq_eq_norm_sq] using hwE_sq
  have hTwE_eq : WithLp.toLp 2 (HIT *ᵥ w) = T wE := by
    ext i; simp [w, T, Matrix.toEuclideanLin]
  have hHITw_normSq : vecNormSq (HIT *ᵥ w) = ‖T‖ ^ 2 := by
    rw [vecNormSq_def, hT_norm, ← hTwE_eq, EuclideanSpace.norm_sq_eq]
    simp [Complex.normSq_eq_norm_sq]
  by_cases hT0 : ‖T‖ = 0
  · refine ⟨w, Pi.single ⟨0, hN⟩ (1 : ℂ), hw_normSq, vecNormSq_single_one (⟨0, hN⟩ : Fin N), ?_⟩
    have hTwE0 : T wE = 0 := norm_eq_zero.mp (hT_norm.symm.trans hT0)
    have hHITw0 : HIT *ᵥ w = 0 := by
      ext i
      simpa [hTwE0] using congrFun (congrArg WithLp.ofLp hTwE_eq) i
    simp [T, hT0, hHITw0]
  · refine ⟨w, (‖T‖ : ℂ)⁻¹ • (HIT *ᵥ w), hw_normSq, ?_, ?_⟩
    · rw [vecNormSq_def]
      have hsc :
          ∑ i : Fin N, Complex.normSq (((‖T‖ : ℂ)⁻¹ • (HIT *ᵥ w)) i) =
            (‖T‖ ^ 2)⁻¹ * vecNormSq (HIT *ᵥ w) := by
        rw [vecNormSq_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal, sq]
      rw [hsc, hHITw_normSq, inv_mul_cancel₀ (pow_ne_zero 2 hT0)]
    · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT0), one_smul]

/-- Chosen dominant unit right singular vector $\mathbf{w}$ of $\mathbf{H}_{IT}$. -/
noncomputable def dominantRightSingularVec {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (HIT : Matrix (Fin N) (Fin M) ℂ) : Fin M → ℂ :=
  (exists_dominantSingularPair hN hM HIT).choose

/-- Unfolding lemma for `dominantRightSingularVec`. -/
theorem dominantRightSingularVec_def {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (HIT : Matrix (Fin N) (Fin M) ℂ) :
    dominantRightSingularVec hN hM HIT = (exists_dominantSingularPair hN hM HIT).choose := by
  unfold dominantRightSingularVec; rfl

/-- Chosen dominant unit left singular vector $\mathbf{u}_{IT}$ of $\mathbf{H}_{IT}$. -/
noncomputable def dominantLeftSingularVec {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (HIT : Matrix (Fin N) (Fin M) ℂ) : Fin N → ℂ :=
  (exists_dominantSingularPair hN hM HIT).choose_spec.choose

/-- Unfolding lemma for `dominantLeftSingularVec`. -/
theorem dominantLeftSingularVec_def {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (HIT : Matrix (Fin N) (Fin M) ℂ) :
    dominantLeftSingularVec hN hM HIT =
      (exists_dominantSingularPair hN hM HIT).choose_spec.choose := by
  unfold dominantLeftSingularVec; rfl

/-- Unit $\ell^2$-norm property $\|\mathbf{w}\|_2^2 = 1$ of `dominantRightSingularVec`. -/
theorem vecNormSq_dominantRightSingularVec {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (HIT : Matrix (Fin N) (Fin M) ℂ) :
    vecNormSq (dominantRightSingularVec hN hM HIT) = 1 :=
  (exists_dominantSingularPair hN hM HIT).choose_spec.choose_spec.1

/-- Unit $\ell^2$-norm property $\|\mathbf{u}_{IT}\|_2^2 = 1$ of `dominantLeftSingularVec`. -/
theorem vecNormSq_dominantLeftSingularVec {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (HIT : Matrix (Fin N) (Fin M) ℂ) :
    vecNormSq (dominantLeftSingularVec hN hM HIT) = 1 :=
  (exists_dominantSingularPair hN hM HIT).choose_spec.choose_spec.2.1

/-- Eigen-singular relation $\mathbf{H}_{IT}\mathbf{w} = \|\mathbf{H}_{IT}\|_2 \mathbf{u}_{IT}$
for `dominantRightSingularVec` and `dominantLeftSingularVec`. -/
theorem mulVec_dominantRightSingularVec {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (HIT : Matrix (Fin N) (Fin M) ℂ) :
    HIT *ᵥ dominantRightSingularVec hN hM HIT =
      (‖HIT.toEuclideanLin.toContinuousLinearMap‖ : ℂ) •
        dominantLeftSingularVec hN hM HIT :=
  (exists_dominantSingularPair hN hM HIT).choose_spec.choose_spec.2.2

end DominantSingular

section FullyConnectedOptimality

private lemma mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  apply Complex.ext <;> simp [Complex.normSq_apply]; ring

private lemma star_mul_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, mul_star_eq_normSq]

private lemma normSq_star_eq (z : ℂ) : Complex.normSq (star z) = Complex.normSq z := by
  simp [Complex.normSq_apply]

private def gramDet2 {N : ℕ} (a b : Fin N → ℝ) : ℝ :=
  (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2

private lemma exists_symm_mulVec_of_gramDet2_ne_zero {N : ℕ}
    {aR aI bR bI : Fin N → ℝ} (hdet : gramDet2 aR aI ≠ 0)
    (hsymm : aR ⬝ᵥ bI = aI ⬝ᵥ bR) :
    ∃ B : Matrix (Fin N) (Fin N) ℝ, B.IsSymm ∧ B *ᵥ aR = bR ∧ B *ᵥ aI = bI := by
  let D : ℝ := gramDet2 aR aI
  let xR : Fin N → ℝ := fun i ↦ ((aI ⬝ᵥ aI) * aR i - (aR ⬝ᵥ aI) * aI i) / D
  let xI : Fin N → ℝ := fun i ↦ (-(aR ⬝ᵥ aI) * aR i + (aR ⬝ᵥ aR) * aI i) / D
  have hxRaR : xR ⬝ᵥ aR = 1 := by
    have hsum :
        xR ⬝ᵥ aR = ((aI ⬝ᵥ aI) * (aR ⬝ᵥ aR) - (aR ⬝ᵥ aI) * (aI ⬝ᵥ aR)) / D := by
      simp only [xR, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum, dotProduct_comm aI aR]
    have hnum : (aI ⬝ᵥ aI) * (aR ⬝ᵥ aR) - (aR ⬝ᵥ aI) * (aR ⬝ᵥ aI) = D := by
      simp only [D, gramDet2]; ring
    rw [hnum, div_self hdet]
  have hxRaI : xR ⬝ᵥ aI = 0 := by
    have hsum :
        xR ⬝ᵥ aI = ((aI ⬝ᵥ aI) * (aR ⬝ᵥ aI) - (aR ⬝ᵥ aI) * (aI ⬝ᵥ aI)) / D := by
      simp only [xR, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]; ring
  have hxIaR : xI ⬝ᵥ aR = 0 := by
    have hsum :
        xI ⬝ᵥ aR = (-(aR ⬝ᵥ aI) * (aR ⬝ᵥ aR) + (aR ⬝ᵥ aR) * (aI ⬝ᵥ aR)) / D := by
      simp only [xI, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum, dotProduct_comm aI aR]; ring
  have hxIaI : xI ⬝ᵥ aI = 1 := by
    have hsum :
        xI ⬝ᵥ aI = (-(aR ⬝ᵥ aI) * (aR ⬝ᵥ aI) + (aR ⬝ᵥ aR) * (aI ⬝ᵥ aI)) / D := by
      simp only [xI, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    have hnum : -(aR ⬝ᵥ aI) * (aR ⬝ᵥ aI) + (aR ⬝ᵥ aR) * (aI ⬝ᵥ aI) = D := by
      simp only [D, gramDet2]; ring
    rw [hnum, div_self hdet]
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    bR i * xR j + xR i * bR j + bI i * xI j + xI i * bI j
      - (bR ⬝ᵥ aR) * (xR i * xR j) - (bI ⬝ᵥ aI) * (xI i * xI j)
      - (bR ⬝ᵥ aI) * (xR i * xI j + xI i * xR j)
  refine ⟨B, by ext i j; simp only [B, Matrix.transpose_apply, Matrix.of_apply]; ring, ?_, ?_⟩
  · ext i
    have hmul :
        (B *ᵥ aR) i =
          bR i * (xR ⬝ᵥ aR) + xR i * (bR ⬝ᵥ aR) + bI i * (xI ⬝ᵥ aR) + xI i * (bI ⬝ᵥ aR)
            - (bR ⬝ᵥ aR) * xR i * (xR ⬝ᵥ aR) - (bI ⬝ᵥ aI) * xI i * (xI ⬝ᵥ aR)
            - (bR ⬝ᵥ aI) * (xR i * (xI ⬝ᵥ aR) + xI i * (xR ⬝ᵥ aR)) := by
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, add_mul, mul_assoc,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmul, hxRaR, hxIaR, dotProduct_comm bI aR, hsymm, dotProduct_comm aI bR]; ring
  · ext i
    have hmul :
        (B *ᵥ aI) i =
          bR i * (xR ⬝ᵥ aI) + xR i * (bR ⬝ᵥ aI) + bI i * (xI ⬝ᵥ aI) + xI i * (bI ⬝ᵥ aI)
            - (bR ⬝ᵥ aR) * xR i * (xR ⬝ᵥ aI) - (bI ⬝ᵥ aI) * xI i * (xI ⬝ᵥ aI)
            - (bR ⬝ᵥ aI) * (xR i * (xI ⬝ᵥ aI) + xI i * (xR ⬝ᵥ aI)) := by
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, add_mul, mul_assoc,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmul, hxRaI, hxIaI]; ring

private lemma exists_symm_mulVec_of_real_imag {N : ℕ} (α β : Fin N → ℂ)
    (hdet : gramDet2 (fun k ↦ (α k).re) (fun k ↦ (α k).im) ≠ 0)
    (hcond : ∑ k : Fin N, (star (α k) * β k).im = 0) :
    ∃ B : Matrix (Fin N) (Fin N) ℝ, B.IsSymm ∧ ofRealMatrix B *ᵥ α = β := by
  have hsymm :
      (fun k ↦ (α k).re) ⬝ᵥ (fun k ↦ (β k).im) =
        (fun k ↦ (α k).im) ⬝ᵥ (fun k ↦ (β k).re) := by
    have hsub :
        (fun k ↦ (α k).re) ⬝ᵥ (fun k ↦ (β k).im) -
          (fun k ↦ (α k).im) ⬝ᵥ (fun k ↦ (β k).re) = 0 := by
      rw [← hcond, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Complex.mul_im]; ring
    linarith
  obtain ⟨B, hB, hre, him⟩ := exists_symm_mulVec_of_gramDet2_ne_zero hdet hsymm
  refine ⟨B, hB, ?_⟩
  ext i
  apply Complex.ext
  · simpa [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Complex.re_sum] using congrFun hre i
  · simpa [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Complex.im_sum] using congrFun him i

private lemma exists_symm_mulVec_of_pure_imag {N : ℕ} {a b : Fin N → ℝ} (ha : a ⬝ᵥ a ≠ 0) :
    ∃ B : Matrix (Fin N) (Fin N) ℝ,
      B.IsSymm ∧
        ofRealMatrix B *ᵥ (fun k ↦ Complex.I * (a k : ℂ)) =
          fun k ↦ Complex.I * (b k : ℂ) := by
  let x : Fin N → ℝ := fun i ↦ a i / (a ⬝ᵥ a)
  have hxa : x ⬝ᵥ a = 1 := by
    have hsum : x ⬝ᵥ a = (a ⬝ᵥ a) / (a ⬝ᵥ a) := by
      simp only [x, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hsum, div_self ha]
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    b i * x j + x i * b j - (b ⬝ᵥ a) * (x i * x j)
  refine ⟨B, by ext i j; simp only [B, Matrix.transpose_apply, Matrix.of_apply]; ring, ?_⟩
  have hBa : B *ᵥ a = b := by
    ext i
    have hmul :
        (B *ᵥ a) i = b i * (x ⬝ᵥ a) + x i * (b ⬝ᵥ a) - (b ⬝ᵥ a) * x i * (x ⬝ᵥ a) := by
      simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, add_mul, mul_assoc,
        Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hmul, hxa]; ring
  ext i
  have hi : ((B *ᵥ a) i : ℂ) = (b i : ℂ) := congrArg Complex.ofReal (congrFun hBa i)
  have hsum :
      (ofRealMatrix B *ᵥ (fun k ↦ Complex.I * (a k : ℂ))) i =
        Complex.I * ((B *ᵥ a) i : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, hi]

private lemma exists_symm_mulVec_of_collinear {N : ℕ} {r : Fin N → ℝ}
    (hr : r ⬝ᵥ r ≠ 0) {c d : ℂ} (hc : c ≠ 0)
    (hcond : ∑ k : Fin N, (star (c * (r k : ℂ)) * (d * (r k : ℂ))).im = 0) :
    ∃ B : Matrix (Fin N) (Fin N) ℝ,
      B.IsSymm ∧
        ofRealMatrix B *ᵥ (fun k ↦ c * (r k : ℂ)) = fun k ↦ d * (r k : ℂ) := by
  have him_zero : (star c * d).im = 0 := by
    have hsum :
        ∑ k : Fin N, (star (c * (r k : ℂ)) * (d * (r k : ℂ))).im =
          (star c * d).im * (r ⬝ᵥ r) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul :
          star (c * (r k : ℂ)) * (d * (r k : ℂ)) =
            (star c * d) * ((r k * r k : ℝ) : ℂ) := by
        simp [Complex.conj_ofReal]; ring
      rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsum] at hcond
    exact (mul_eq_zero.mp hcond).resolve_right hr
  have hdiv_im : (d / c).im = 0 := by
    have hnum : d.im * c.re - d.re * c.im = 0 := by
      simp [Complex.mul_im] at him_zero
      linarith
    rw [Complex.div_im, ← sub_div, hnum, zero_div]
  have hdiv_mul : ((d / c).re : ℂ) * c = d := by
    have hreal : ((d / c).re : ℂ) = d / c := Complex.ext rfl (by simp [hdiv_im])
    rw [hreal, div_mul_cancel₀ _ hc]
  let t : ℝ := (d / c).re / (r ⬝ᵥ r)
  let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ t * (r i * r j)
  refine ⟨B, by ext i j; simp only [B, Matrix.transpose_apply, Matrix.of_apply]; ring, ?_⟩
  ext i
  have hsum :
      (ofRealMatrix B *ᵥ (fun k ↦ c * (r k : ℂ))) i =
        (t : ℂ) * ((r ⬝ᵥ r : ℝ) : ℂ) * c * (r i : ℂ) := by
    simp only [B, Matrix.mulVec, dotProduct, ofRealMatrix_apply, Matrix.of_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have ht_mul : (t : ℂ) * ((r ⬝ᵥ r : ℝ) : ℂ) = ((d / c).re : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (div_mul_cancel₀ _ hr)
  rw [hsum, ht_mul, hdiv_mul]

private lemma exists_real_proportional_of_gramDet2_eq_zero {N : ℕ}
    (aR aI : Fin N → ℝ) (hdet : gramDet2 aR aI = 0) :
    ∃ (r : Fin N → ℝ) (c : ℂ),
      ∀ k : Fin N, (aR k : ℂ) + Complex.I * (aI k : ℂ) = c * (r k : ℂ) := by
  have hlagrange :
      ∑ i : Fin N, ∑ j : Fin N, (aR i * aI j - aR j * aI i) ^ 2 = 2 * gramDet2 aR aI := by
    simp only [gramDet2, dotProduct, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 :
        ∑ i : Fin N, ∑ j : Fin N, (aR i * aI j) ^ 2 =
          (∑ i : Fin N, aR i * aR i) * (∑ j : Fin N, aI j * aI j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 :
        ∑ i : Fin N, ∑ j : Fin N, (aR j * aI i) ^ 2 =
          (∑ i : Fin N, aR i * aR i) * (∑ j : Fin N, aI j * aI j) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h3 :
        ∑ i : Fin N, ∑ j : Fin N, 2 * (aR i * aI j) * (aR j * aI i) =
          2 * ((∑ i : Fin N, aR i * aI i) * (∑ j : Fin N, aR j * aI j)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, h3, ← sq]
    ring
  rw [hdet, mul_zero] at hlagrange
  have hcross : ∀ i j : Fin N, aR i * aI j = aR j * aI i := by
    intro i j
    have hi :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _)).mp hlagrange i (Finset.mem_univ i)
    have hj :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  by_cases haR0 : ∀ k : Fin N, aR k = 0
  · exact ⟨aI, Complex.I, fun k ↦ by simp [haR0 k]⟩
  · push Not at haR0
    obtain ⟨i0, hi0⟩ := haR0
    refine ⟨aR, 1 + Complex.I * ((aI i0 / aR i0 : ℝ) : ℂ), fun k ↦ ?_⟩
    have haIk : aI k = (aI i0 / aR i0) * aR k := by
      calc
        aI k = (aR i0 * aI k) / aR i0 := (mul_div_cancel_left₀ _ hi0).symm
        _ = (aR k * aI i0) / aR i0 := by rw [hcross i0 k]
        _ = (aI i0 / aR i0) * aR k := by ring
    rw [haIk, Complex.ofReal_mul]; ring

private lemma cayley_orthogonality_cond {N : ℕ} {Z0 : ℝ} {u v : Fin N → ℂ}
    (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) {ζ : ℂ} (hζ : Complex.normSq ζ = 1) :
    ∑ k : Fin N,
      (star ((Complex.I * (Z0 : ℂ)) * (u k + ζ * v k)) * (u k - ζ * v k)).im = 0 := by
  have hsum :
      ∑ k : Fin N, (star ((Complex.I * (Z0 : ℂ)) * (u k + ζ * v k)) * (u k - ζ * v k)).im =
        -Z0 * (vecNormSq u - Complex.normSq ζ * vecNormSq v) := by
    dsimp only [vecNormSq]
    have h1 :
        -Z0 * ∑ i : Fin N, Complex.normSq (u i) =
          ∑ i : Fin N, -Z0 * Complex.normSq (u i) := Finset.mul_sum ..
    have h2 :
        Z0 * ∑ i : Fin N, Complex.normSq ζ * Complex.normSq (v i) =
          ∑ i : Fin N, Z0 * (Complex.normSq ζ * Complex.normSq (v i)) := Finset.mul_sum ..
    have hrhs :
        -Z0 * (∑ i : Fin N, Complex.normSq (u i) -
            ∑ i : Fin N, Complex.normSq ζ * Complex.normSq (v i)) =
          ∑ i : Fin N, (-Z0 * Complex.normSq (u i) +
            Z0 * (Complex.normSq ζ * Complex.normSq (v i))) := by
      rw [Finset.sum_add_distrib, ← h1, ← h2]; ring
    rw [Finset.mul_sum, hrhs]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring
  rw [hsum, hu, hv, hζ]; ring

private lemma exists_cayley_target_solution {N : ℕ} {Z0 : ℝ} (hZ0 : Z0 ≠ 0)
    {u v : Fin N → ℂ} (hu : vecNormSq u = 1) (hv : vecNormSq v = 1) :
    ∃ (ζ : ℂ) (B : Matrix (Fin N) (Fin N) ℝ),
      Complex.normSq ζ = 1 ∧ B.IsSymm ∧
        ofRealMatrix B *ᵥ ((Complex.I * (Z0 : ℂ)) • (u + ζ • v)) = u - ζ • v := by
  let α : ℂ → Fin N → ℂ := fun ζ k ↦ (Complex.I * (Z0 : ℂ)) * (u k + ζ * v k)
  let β : ℂ → Fin N → ℂ := fun ζ k ↦ u k - ζ * v k
  have hIZ0 : Complex.I * (Z0 : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hZ0)
  have hof0 : ofRealMatrix (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by ext; simp
  by_cases hd1 : gramDet2 (fun k ↦ (α 1 k).re) (fun k ↦ (α 1 k).im) ≠ 0
  · obtain ⟨B, hB, hsol⟩ :=
      exists_symm_mulVec_of_real_imag (α 1) (β 1) hd1 (cayley_orthogonality_cond hu hv (by simp))
    exact ⟨1, B, by simp, hB, hsol⟩
  by_cases hdm1 : gramDet2 (fun k ↦ (α (-1) k).re) (fun k ↦ (α (-1) k).im) ≠ 0
  · obtain ⟨B, hB, hsol⟩ :=
      exists_symm_mulVec_of_real_imag (α (-1)) (β (-1)) hdm1
        (cayley_orthogonality_cond hu hv (by simp))
    exact ⟨-1, B, by simp, hB, hsol⟩
  by_cases hdi : gramDet2 (fun k ↦ (α Complex.I k).re) (fun k ↦ (α Complex.I k).im) ≠ 0
  · obtain ⟨B, hB, hsol⟩ :=
      exists_symm_mulVec_of_real_imag (α Complex.I) (β Complex.I) hdi
        (cayley_orthogonality_cond hu hv (by simp))
    exact ⟨Complex.I, B, by simp, hB, hsol⟩
  push Not at hd1 hdm1 hdi
  have hrep :
      ∀ ζ : ℂ, gramDet2 (fun k ↦ (α ζ k).re) (fun k ↦ (α ζ k).im) = 0 →
        ∃ (r : Fin N → ℝ) (a : ℂ), ∀ k : Fin N, u k + ζ * v k = a * (r k : ℂ) := by
    intro ζ hdet
    obtain ⟨r, c, hc⟩ := exists_real_proportional_of_gramDet2_eq_zero _ _ hdet
    refine ⟨r, c / (Complex.I * (Z0 : ℂ)), fun k ↦ ?_⟩
    have hk : α ζ k = c * (r k : ℂ) := by
      have hreim := Complex.re_add_im (α ζ k)
      calc
        α ζ k = (α ζ k).re + Complex.I * (α ζ k).im := by linear_combination -hreim
        _ = c * (r k : ℂ) := hc k
    dsimp [α] at hk
    calc
      u k + ζ * v k = ((Complex.I * (Z0 : ℂ)) * (u k + ζ * v k)) / (Complex.I * (Z0 : ℂ)) :=
        (mul_div_cancel_left₀ _ hIZ0).symm
      _ = (c * (r k : ℂ)) / (Complex.I * (Z0 : ℂ)) := by rw [hk]
      _ = (c / (Complex.I * (Z0 : ℂ))) * (r k : ℂ) := by ring
  obtain ⟨r1, a1, ha1⟩ := hrep 1 hd1
  obtain ⟨r2, a2, ha2⟩ := hrep (-1) hdm1
  obtain ⟨r3, a3, ha3⟩ := hrep Complex.I hdi
  by_cases ha1_zero : a1 = 0
  · refine ⟨-1, 0, by simp, Matrix.isSymm_zero, ?_⟩
    rw [hof0, Matrix.zero_mulVec]
    ext k
    have h1 : u k + v k = 0 := by
      have hk := ha1 k
      rw [one_mul, ha1_zero, zero_mul] at hk
      exact hk
    have hv_eq : v k = -u k := eq_neg_of_add_eq_zero_right h1
    simp [hv_eq]
  by_cases ha2_zero : a2 = 0
  · refine ⟨1, 0, by simp, Matrix.isSymm_zero, ?_⟩
    rw [hof0, Matrix.zero_mulVec]
    ext k
    have h2 : u k - v k = 0 := by
      have hk := ha2 k
      rw [ha2_zero, zero_mul] at hk
      linear_combination hk
    have hv_eq : v k = u k := (sub_eq_zero.mp h2).symm
    simp [hv_eq]
  by_cases hr1_zero : r1 ⬝ᵥ r1 = 0
  · have hr1k : ∀ k : Fin N, r1 k = 0 := fun k ↦
      mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        mul_self_nonneg (r1 j))).mp hr1_zero k (Finset.mem_univ k))
    refine ⟨-1, 0, by simp, Matrix.isSymm_zero, ?_⟩
    rw [hof0, Matrix.zero_mulVec]
    ext k
    have h1 : u k + v k = 0 := by
      have hk := ha1 k
      rw [one_mul, hr1k k, Complex.ofReal_zero, mul_zero] at hk
      exact hk
    have hv_eq : v k = -u k := eq_neg_of_add_eq_zero_right h1
    simp [hv_eq]
  by_cases hdep : ∃ t : ℝ, ∀ k : Fin N, r2 k = t * r1 k
  · obtain ⟨t, ht⟩ := hdep
    have hα1 : ∀ k : Fin N, α 1 k = (Complex.I * (Z0 : ℂ) * a1) * (r1 k : ℂ) := by
      intro k
      have hk : u k + v k = a1 * (r1 k : ℂ) := by simpa using ha1 k
      dsimp [α]; rw [one_mul, hk]; ring
    have hβ1 : ∀ k : Fin N, β 1 k = (a2 * (t : ℂ)) * (r1 k : ℂ) := by
      intro k
      dsimp [β]
      rw [one_mul, show u k - v k = u k + (-1 : ℂ) * v k by ring, ha2 k, ht k, Complex.ofReal_mul]
      ring
    have hcond1 :
        ∑ k : Fin N,
          (star ((Complex.I * (Z0 : ℂ) * a1) * (r1 k : ℂ)) *
            ((a2 * (t : ℂ)) * (r1 k : ℂ))).im = 0 := by
      have h0 := cayley_orthogonality_cond (Z0 := Z0) hu hv (ζ := 1) (by simp)
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun k _ ↦ by rw [← hα1 k, ← hβ1 k]
    obtain ⟨B, hB, hsol⟩ :=
      exists_symm_mulVec_of_collinear hr1_zero (mul_ne_zero hIZ0 ha1_zero) hcond1
    refine ⟨1, B, by simp, hB, ?_⟩
    have hα1_eq : (Complex.I * (Z0 : ℂ)) • (u + (1 : ℂ) • v) =
        fun k ↦ (Complex.I * (Z0 : ℂ) * a1) * (r1 k : ℂ) := by ext k; exact hα1 k
    have hβ1_eq : u - (1 : ℂ) • v = fun k ↦ (a2 * (t : ℂ)) * (r1 k : ℂ) := by ext k; exact hβ1 k
    rw [hα1_eq, hβ1_eq]
    exact hsol
  · have hlin_indep : ∀ x y : ℝ, (∀ k : Fin N, x * r1 k + y * r2 k = 0) → x = 0 ∧ y = 0 := by
      intro x y hxy
      by_cases hy0 : y = 0
      · subst hy0
        refine ⟨?_, rfl⟩
        by_contra hx0
        apply hr1_zero
        simp only [dotProduct]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := hxy k
        simp only [zero_mul, add_zero, mul_eq_zero] at hk
        simp [hk.resolve_left hx0]
      · exfalso
        apply hdep
        refine ⟨-(x / y), fun k ↦ ?_⟩
        have hyk : y * r2 k = -(x * r1 k) := eq_neg_of_add_eq_zero_right (hxy k)
        calc
          r2 k = (y * r2 k) / y := (mul_div_cancel_left₀ _ hy0).symm
          _ = -(x * r1 k) / y := by rw [hyk]
          _ = -(x / y) * r1 k := by ring
    let p : ℂ := (1 + Complex.I) * a1
    let q : ℂ := (1 - Complex.I) * a2
    have h1pI : (1 + Complex.I : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hp0 : p ≠ 0 := mul_ne_zero h1pI ha1_zero
    have hlin_rel : ∀ k : Fin N, 2 * a3 * (r3 k : ℂ) = p * (r1 k : ℂ) + q * (r2 k : ℂ) := by
      intro k
      have h1 := ha1 k; simp only [one_mul] at h1
      have hcomb :
          2 * (u k + Complex.I * v k) =
            (1 + Complex.I) * (u k + v k) + (1 - Complex.I) * (u k + (-1 : ℂ) * v k) := by ring
      rw [ha3 k, h1, ha2 k] at hcomb
      dsimp [p, q]
      linear_combination hcomb
    have ha3_zero : a3 ≠ 0 := by
      intro ha30
      have hre_rel : ∀ k : Fin N, Complex.normSq p * r1 k + (star p * q).re * r2 k = 0 := by
        intro k
        have hk0 : p * (r1 k : ℂ) + q * (r2 k : ℂ) = 0 := by
          have hk := hlin_rel k; simp [ha30] at hk; exact hk.symm
        have hk := congrArg (fun z ↦ (star p * z).re) hk0
        rw [mul_add, ← mul_assoc, star_mul_eq_normSq, ← mul_assoc] at hk
        simp [Complex.mul_re] at hk ⊢
        linarith
      exact (Complex.normSq_pos.mpr hp0).ne' (hlin_indep _ _ hre_rel).1
    have im_mul_ofReal : ∀ (z : ℂ) (x : ℝ), (z * (x : ℂ)).im = z.im * x := by
      intro z x; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have him_pq : (star (2 * a3) * p).im = 0 ∧ (star (2 * a3) * q).im = 0 := by
      refine hlin_indep _ _ fun k ↦ ?_
      have hk := congrArg (fun z ↦ (star (2 * a3) * z).im) (hlin_rel k)
      have hsa : (star (2 * a3) * (2 * a3 * (r3 k : ℂ))).im = 0 := by
        rw [← mul_assoc, star_mul_eq_normSq, ← Complex.ofReal_mul, Complex.ofReal_im]
      rw [hsa, mul_add, Complex.add_im, ← mul_assoc (star (2 * a3)) p,
        ← mul_assoc (star (2 * a3)) q, im_mul_ofReal (star (2 * a3) * p) (r1 k),
        im_mul_ofReal (star (2 * a3) * q) (r2 k)] at hk
      exact hk.symm
    have hpq_im : (star p * q).im = 0 := by
      have h2a3 : (2 : ℂ) * a3 ≠ 0 := mul_ne_zero two_ne_zero ha3_zero
      have hid :
          ((Complex.normSq (2 * a3) : ℂ)) * (star p * q) =
            star (star (2 * a3) * p) * (star (2 * a3) * q) := by
        rw [← star_mul_eq_normSq]; simp only [star_mul, star_star]; ring
      have him_id :
          ((Complex.normSq (2 * a3) : ℂ) * (star p * q)).im =
            (star (star (2 * a3) * p) * (star (2 * a3) * q)).im :=
        congrArg Complex.im hid
      have hstar_im : (star (star (2 * a3) * p)).im = 0 := by
        change (starRingEnd ℂ (star (2 * a3) * p)).im = 0
        rw [Complex.conj_im, him_pq.1, neg_zero]
      rw [Complex.mul_im (Complex.normSq (2 * a3) : ℂ) (star p * q),
        Complex.mul_im (star (star (2 * a3) * p)) (star (2 * a3) * q),
        Complex.ofReal_re, Complex.ofReal_im, hstar_im, him_pq.2] at him_id
      simp only [mul_zero, zero_mul, add_zero] at him_id
      exact (mul_eq_zero.mp him_id).resolve_left (Complex.normSq_pos.mpr h2a3).ne'
    have ha12_re : (star a1 * a2).re = 0 := by
      have hpq_calc : star p * q = (-2 * Complex.I) * (star a1 * a2) := by
        apply Complex.ext <;> simp [p, q, Complex.mul_re, Complex.mul_im] <;> ring
      have h1 := congrArg Complex.im hpq_calc
      simp [p, q, Complex.mul_re, Complex.mul_im] at hpq_im h1 ⊢
      linarith
    let t : ℝ := (a2 / a1).im
    have ha2_eq : a2 = Complex.I * (t : ℂ) * a1 := by
      have hdiv_re : (a2 / a1).re = 0 := by
        have hdiv_eq : a2 / a1 = (star a1 * a2) / (Complex.normSq a1 : ℂ) := by
          rw [← mul_star_eq_normSq, mul_comm (star a1) a2,
            mul_div_mul_right _ _ (star_ne_zero.mpr ha1_zero)]
        rw [hdiv_eq, Complex.div_ofReal_re, ha12_re, zero_div]
      have hdiv_eq : a2 / a1 = Complex.I * (t : ℂ) := by
        apply Complex.ext <;> simp [hdiv_re, t]
      calc
        a2 = (a2 / a1) * a1 := (div_mul_cancel₀ _ ha1_zero).symm
        _ = Complex.I * (t : ℂ) * a1 := by rw [hdiv_eq]
    let ζ : ℂ := star a1 / a1
    have hζ_norm : Complex.normSq ζ = 1 := by
      rw [Complex.normSq_div, normSq_star_eq,
        div_self (Complex.normSq_pos.mpr ha1_zero).ne']
    have hζ_mul : ζ * a1 = star a1 := div_mul_cancel₀ _ ha1_zero
    have hζv_eq : ∀ k : Fin N, ζ * v k = star (u k) := by
      intro k
      have h1 := ha1 k; simp only [one_mul] at h1
      have h2u : (2 : ℂ) * u k = a1 * ((r1 k : ℂ) + Complex.I * (t : ℂ) * (r2 k : ℂ)) := by
        calc
          (2 : ℂ) * u k = (u k + v k) + (u k + (-1 : ℂ) * v k) := by ring
          _ = a1 * (r1 k : ℂ) + a2 * (r2 k : ℂ) := by rw [h1, ha2 k]
          _ = a1 * ((r1 k : ℂ) + Complex.I * (t : ℂ) * (r2 k : ℂ)) := by rw [ha2_eq]; ring
      have h2v : (2 : ℂ) * v k = a1 * ((r1 k : ℂ) - Complex.I * (t : ℂ) * (r2 k : ℂ)) := by
        calc
          (2 : ℂ) * v k = (u k + v k) - (u k + (-1 : ℂ) * v k) := by ring
          _ = a1 * (r1 k : ℂ) - a2 * (r2 k : ℂ) := by rw [h1, ha2 k]
          _ = a1 * ((r1 k : ℂ) - Complex.I * (t : ℂ) * (r2 k : ℂ)) := by rw [ha2_eq]; ring
      have hstar2u :
          (2 : ℂ) * star (u k) =
            star a1 * ((r1 k : ℂ) - Complex.I * (t : ℂ) * (r2 k : ℂ)) := by
        have hre := congrArg Complex.re h2u
        have him := congrArg Complex.im h2u
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] at hre him ⊢ <;> linarith
      have h2ζv : (2 : ℂ) * (ζ * v k) = (2 : ℂ) * star (u k) := by
        calc
          (2 : ℂ) * (ζ * v k) = ζ * ((2 : ℂ) * v k) := by ring
          _ = (ζ * a1) * ((r1 k : ℂ) - Complex.I * (t : ℂ) * (r2 k : ℂ)) := by rw [h2v]; ring
          _ = star a1 * ((r1 k : ℂ) - Complex.I * (t : ℂ) * (r2 k : ℂ)) := by rw [hζ_mul]
          _ = (2 : ℂ) * star (u k) := hstar2u.symm
      exact mul_left_cancel₀ two_ne_zero h2ζv
    let a : Fin N → ℝ := fun k ↦ 2 * Z0 * (u k).re
    let b : Fin N → ℝ := fun k ↦ 2 * (u k).im
    by_cases ha_zero : a ⬝ᵥ a = 0
    · refine ⟨-ζ, 0, by simp [hζ_norm], Matrix.isSymm_zero, ?_⟩
      rw [hof0, Matrix.zero_mulVec]
      ext k
      have hak :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (a j))).mp ha_zero k
          (Finset.mem_univ k)
      have ha_k0 : a k = 0 := mul_self_eq_zero.mp hak
      have hre0 : (u k).re = 0 :=
        (mul_eq_zero.mp ha_k0).resolve_left (mul_ne_zero two_ne_zero hZ0)
      have hstar_neg : star (u k) = -u k := by apply Complex.ext <;> simp [hre0]
      have hnegζv : (-ζ) * v k = u k := by rw [neg_mul, hζv_eq k, hstar_neg, neg_neg]
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hnegζv, sub_self]
    · obtain ⟨B, hB, hsol⟩ := exists_symm_mulVec_of_pure_imag (b := b) ha_zero
      refine ⟨ζ, B, hζ_norm, hB, ?_⟩
      have hα_eq :
          (Complex.I * (Z0 : ℂ)) • (u + ζ • v) = fun k ↦ Complex.I * (a k : ℂ) := by
        ext k
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hζv_eq k, a, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        have hadd : u k + star (u k) = (2 * (u k).re : ℂ) := by
          apply Complex.ext <;> simp [two_mul]
        rw [hadd]; ring
      have hβ_eq : u - ζ • v = fun k ↦ Complex.I * (b k : ℂ) := by
        ext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hζv_eq k, b, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        apply Complex.ext <;> simp [two_mul]
      rw [hα_eq, hβ_eq]
      exact hsol

/-- Unconditional MISO optimality of the fully-connected BD-RIS architecture $K_N = \top$
(Section III.A, `main.tex:436-437`): for every $N \ge 1$, $M \ge 1$, and $Z_0 \ne 0$,
a fully-connected BD-RIS achieves the MISO upper bound $\bar{P}_R$ on every channel realization.
-/
theorem top_isMISOOptimal {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {Z0 : ℝ} (hZ0 : Z0 ≠ 0) :
    IsMISOOptimal Z0 (⊤ : SimpleGraph (Fin N)) (Fin M) := by
  intro hRI HIT
  have hsupp_top : ∀ B : Matrix (Fin N) (Fin N) ℝ,
      B.IsGraphSupported (⊤ : SimpleGraph (Fin N)) := fun _ _ _ hij hadj ↦ False.elim (hadj hij)
  let σ : ℝ := ‖HIT.toEuclideanLin.toContinuousLinearMap‖
  let ρ : ℝ := vecNormSq (hRI 0)
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp only [ρ]
    rw [vecNormSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  by_cases hdeg : ρ = 0 ∨ σ = 0
  · let w0 : Fin M → ℂ := Pi.single (⟨0, by omega⟩ : Fin M) 1
    refine ⟨0, w0, Matrix.isSymm_zero, hsupp_top 0,
      vecNormSq_single_one (⟨0, by omega⟩ : Fin M), ?_⟩
    intro PT _
    have hpow0 : Complex.normSq (((misoChannel hRI (cayleyScattering Z0 0) HIT) *ᵥ w0) 0) = 0 := by
      rcases hdeg with hρ0 | hσ0
      · have hhRI0 : hRI 0 = 0 := by
          ext j
          have hj :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Complex.normSq_nonneg (hRI 0 k))).mp hρ0 j
              (Finset.mem_univ j)
          exact Complex.normSq_eq_zero.mp hj
        simp [misoChannel, Matrix.mulVec, dotProduct, Matrix.mul_apply, hhRI0]
      · have hT0 : HIT.toEuclideanLin.toContinuousLinearMap = 0 := norm_eq_zero.mp hσ0
        have hHITw0 : HIT *ᵥ w0 = 0 := by
          ext i
          have hi := congrFun (congrArg WithLp.ofLp (congrFun (congrArg DFunLike.coe hT0)
            (WithLp.toLp 2 w0))) i
          simpa [Matrix.toEuclideanLin] using hi
        simp [misoChannel, ← Matrix.mulVec_mulVec, hHITw0]
    rw [receivedPower_def, receivedPowerUpperBound_def, hpow0, mul_zero]
    rcases hdeg with hρ0 | hσ0
    · simp [ρ, hρ0]
    · simp [σ, hσ0]
  · push Not at hdeg
    obtain ⟨hρ0, hσ0⟩ := hdeg
    let w := dominantRightSingularVec (by omega) (by omega) HIT
    let u := dominantLeftSingularVec (by omega) (by omega) HIT
    have hw_norm : vecNormSq w = 1 := vecNormSq_dominantRightSingularVec (by omega) (by omega) HIT
    have hu_norm : vecNormSq u = 1 := vecNormSq_dominantLeftSingularVec (by omega) (by omega) HIT
    have hHITw : HIT *ᵥ w = (σ : ℂ) • u :=
      mulVec_dominantRightSingularVec (by omega) (by omega) HIT
    let v : Fin N → ℂ := fun k ↦ star (hRI 0 k) / (Real.sqrt ρ : ℂ)
    have hsqrt_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ_nonneg
    have hsqrt_ne : (Real.sqrt ρ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr ((Real.sqrt_ne_zero hρ_nonneg).mpr hρ0)
    have hv_norm : vecNormSq v = 1 := by
      rw [vecNormSq_def]
      have hsum : ∑ k : Fin N, Complex.normSq (v k) = ρ / ρ := by
        simp only [v, Complex.normSq_div, normSq_star_eq, Complex.normSq_ofReal, ← sq,
          hsqrt_sq, ← Finset.sum_div]
        rfl
      rw [hsum, div_self hρ0]
    obtain ⟨ζ, B, hζ_norm, hB_symm, hB_eq⟩ := exists_cayley_target_solution hZ0 hu_norm hv_norm
    have hΘu : cayleyScattering Z0 B *ᵥ u = ζ • v :=
      (cayleyScattering_mulVec_eq_iff Z0 hB_symm u (ζ • v)).mpr hB_eq
    have hchannel :
        ((misoChannel hRI (cayleyScattering Z0 B) HIT) *ᵥ w) 0 =
          (σ : ℂ) * ζ * (Real.sqrt ρ : ℂ) := by
      have hv_inner : ∑ k : Fin N, hRI 0 k * v k = (Real.sqrt ρ : ℂ) := by
        have hsum : ∑ k : Fin N, hRI 0 k * v k = (ρ : ℂ) / (Real.sqrt ρ : ℂ) := by
          simp only [v, mul_div_assoc', ← Finset.sum_div]
          congr 1
          dsimp only [ρ]
          rw [vecNormSq_def, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun k _ ↦ mul_star_eq_normSq (hRI 0 k)
        rw [hsum]
        calc
          (ρ : ℂ) / (Real.sqrt ρ : ℂ) =
              ((Real.sqrt ρ : ℂ) * (Real.sqrt ρ : ℂ)) / (Real.sqrt ρ : ℂ) := by
            congr 1; rw [← Complex.ofReal_mul, Real.mul_self_sqrt hρ_nonneg]
          _ = (Real.sqrt ρ : ℂ) := mul_div_cancel_right₀ _ hsqrt_ne
      calc
        ((misoChannel hRI (cayleyScattering Z0 B) HIT) *ᵥ w) 0 =
            (hRI *ᵥ (cayleyScattering Z0 B *ᵥ (HIT *ᵥ w))) 0 := by
          simp only [misoChannel, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        _ = (σ : ℂ) * (ζ * (∑ k : Fin N, hRI 0 k * v k)) := by
          rw [hHITw, Matrix.mulVec_smul, hΘu, Matrix.mulVec_smul, Matrix.mulVec_smul,
            Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.mulVec_apply,
            dotProduct]
          simp only [Matrix.row_apply]
        _ = (σ : ℂ) * ζ * (Real.sqrt ρ : ℂ) := by rw [hv_inner]; ring
    refine ⟨B, w, hB_symm, hsupp_top B, hw_norm, fun PT _ ↦ ?_⟩
    rw [receivedPower_def, receivedPowerUpperBound_def, hchannel]
    simp only [Complex.normSq_mul, Complex.normSq_ofReal, hζ_norm, mul_one, ← sq, hsqrt_sq]
    ring

end FullyConnectedOptimality

end Papers.arxiv_2305_05013
