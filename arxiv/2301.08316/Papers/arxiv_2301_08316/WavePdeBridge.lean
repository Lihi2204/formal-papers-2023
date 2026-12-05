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

public import Papers.arxiv_2301_08316.ConsistencyConvergence
public import TauCeti.Analysis.Sobolev.Circle.Lp

import Mathlib.Analysis.ODE.Gronwall

/-!
# Discrete-to-Continuous Energy Bridges, Classical Wave PDE, and Semigroup Uniqueness

Bridges the discrete and continuous energy norms to quadratic inner-product forms and the
Rayleigh-quotient operator norm definition (`cDiscNormSq_eq_inner`, `cDiscOpNorm_eq_sSup_ratio`,
`cContNormSq_eq_inner_waveOp`), proves that `waveGroup` solves the classical second-order wave
equation $u_{tt} - \bar{p} u_{xx} + q(x) u = 0$ with prescribed initial data for $m \ge 2$
(`waveGroup_solves_wave_pde`) and uniquely characterizes strong solutions (`waveInfGen`,
`eq_waveGroup_of_hasDerivWithinAt`), and provides the constant-function-$p$ consistency theorem
(`thmconsist_of_const`).

## Main declarations

* `cDiscNormSq_eq_inner`: quadratic inner-product form
  $\|(u, v)\|_{C_N}^2 = \mathrm{Re}(u^H C_N u) + \|v\|_2^2$ (line 519).
* `cDiscOpNorm_eq_sSup_ratio`: Rayleigh-quotient characterization of $\|S_N(\Delta t)\|_{C_N}^2$
  (Eq. `cnormofP`, line 531).
* `cContNormSq_eq_inner_waveOp`: $L^2(\mathbb{R}/2\pi\mathbb{Z})$ inner-product identity
  $\|(u, v)\|_C^2 = \langle u, Cu \rangle_{L^2} + \|v\|_{L^2}^2$ (line 516).
* `waveGroup_solves_wave_pde`, `im_waveGroup_eq_zero_of_real`: classical second-order wave PDE
  verification and real-valued solution preservation for `waveGroup` at regularity $m \ge 2$
  (Eqs. `pde`--`eqLform`, lines 250--264).
* `InWaveGenDomain`, `waveInfGen`, `eq_waveGroup_of_hasDerivWithinAt`,
  `waveGroup_satisfies_cauchy_problem`: infinitesimal generator $\tilde{L}$ on `WaveState m`,
  non-vacuous Cauchy problem verification, and uniqueness of strong solutions on $[0, \infty)$.
* `thmconsist_of_const`, `thmconv_of_const`: constant-function-$p$ consistency and convergence
  theorems matching `corstab_of_const`.
* `exampleP2`, `variableP_benchmark_witness`: non-degenerate variable-leading-coefficient
  benchmark witness from Section 4.2 (Eq. `eqnumexpP2`).

## Source correspondence

Corresponds to Sections 2.2, 3, and 4.2 (lines 250--264, 515--540, `thmconsist`, `thmconv`, and
`eqnumexpP2`) of `Rester_Vasilyeva_Lambers_ETNA.tex`
(`arXiv:2301.08316v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_08316

open Complex Matrix Real MeasureTheory Filter Topology
open TauCeti (CircleSobolev)
open scoped Matrix.Norms.L2Operator ComplexOrder ContDiff

local instance instFactTwoPiPosBridge : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Quadratic Form and Rayleigh-Quotient Bridges for the Discrete $C_N$-Norm -/

section DiscreteNormBridges

/-- Exact quadratic inner-product form of the squared discrete $C_N$-norm:
$\|(u, v)\|_{C_N}^2 = \mathrm{Re}(u^H C_N u) + \sum_j \|v_j\|^2$. -/
theorem cDiscNormSq_eq_inner {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar) (M : ℕ)
    (u v : Fin (gridSize M) → ℂ) :
    cDiscNormSq pbar qbar M (WithLp.toLp 2 (Sum.elim u v)) =
      (star u ⬝ᵥ (constWaveOp pbar qbar M *ᵥ u)).re + ∑ j, ‖v j‖ ^ 2 := by
  by_cases hM : M = 0
  · subst hM
    simp [cDiscNormSq_def, PiLp.norm_sq_eq_of_L2]
  have : NeZero M := ⟨hM⟩
  set C12 := constWaveOpSqrt pbar qbar M
  have hnorm_sum : cDiscNormSq pbar qbar M (WithLp.toLp 2 (Sum.elim u v)) =
      ∑ j : Fin (gridSize M), ‖(C12 *ᵥ u) j‖ ^ 2 + ∑ j : Fin (gridSize M), ‖v j‖ ^ 2 := by
    rw [cDiscNormSq_def, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖(blockConstWaveOpSqrt pbar qbar M *ᵥ Sum.elim u v) (Sum.inl j)‖ ^ 2 = _
      rw [blockConstWaveOpSqrt_def, Matrix.fromBlocks_mulVec]
      simp [C12]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ‖(blockConstWaveOpSqrt pbar qbar M *ᵥ Sum.elim u v) (Sum.inr j)‖ ^ 2 = _
      rw [blockConstWaveOpSqrt_def, Matrix.fromBlocks_mulVec]
      simp
  have hquad : ∑ j : Fin (gridSize M), ‖(C12 *ᵥ u) j‖ ^ 2 =
      (star u ⬝ᵥ (constWaveOp pbar qbar M *ᵥ u)).re := by
    have hsum : ∑ j : Fin (gridSize M), ‖(C12 *ᵥ u) j‖ ^ 2 =
        (star (C12 *ᵥ u) ⬝ᵥ (C12 *ᵥ u)).re := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.star_apply]
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hdot : star (C12 *ᵥ u) ⬝ᵥ (C12 *ᵥ u) = star u ⬝ᵥ (constWaveOp pbar qbar M *ᵥ u) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        (constWaveOpSqrt_isHermitian pbar qbar M).eq, constWaveOpSqrt_mul_self hp hq M]
    rw [hsum, hdot]
  rw [hnorm_sum, hquad]

/-- Rayleigh-quotient characterization of the squared discrete $C_N$-operator norm:
$\|S_N(\Delta t)\|_{C_N}^2 = \sup_{w \ne 0} \|S_N(\Delta t) w\|_{C_N}^2 / \|w\|_{C_N}^2$. -/
theorem cDiscOpNorm_eq_sSup_ratio (p q : AddCircle (2 * π) → ℝ) {pbar qbar : ℝ}
    (hp : 0 ≤ pbar) (hq : 0 < qbar) (M : ℕ) [NeZero M] (dt : ℝ) :
    (cDiscOpNorm p q pbar qbar M dt) ^ 2 =
      sSup { r : ℝ | ∃ w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)),
        w ≠ 0 ∧ r = cDiscNormSq pbar qbar M
          (WithLp.toLp 2 (kssBlockMatrix p q pbar qbar M dt *ᵥ w.ofLp)) /
          cDiscNormSq pbar qbar M w } := by
  set C12 := blockConstWaveOpSqrt pbar qbar M
  set C12i := blockConstWaveOpInvSqrt pbar qbar M
  set S := kssBlockMatrix p q pbar qbar M dt
  set B := Matrix.toEuclideanCLM (n := Fin (gridSize M) ⊕ Fin (gridSize M)) (𝕜 := ℂ)
    (kssConjMatrix p q pbar qbar M dt)
  have h12i : C12 * C12i = 1 := by
    dsimp only [C12, C12i]
    rw [blockConstWaveOpSqrt_def, blockConstWaveOpInvSqrt_def, Matrix.fromBlocks_multiply]
    simp [constWaveOpSqrt_mul_invSqrt hp hq M, Matrix.fromBlocks_one]
  have hi12 : C12i * C12 = 1 := by
    dsimp only [C12, C12i]
    rw [blockConstWaveOpSqrt_def, blockConstWaveOpInvSqrt_def, Matrix.fromBlocks_multiply]
    simp [constWaveOpInvSqrt_mul_sqrt hp hq M, Matrix.fromBlocks_one]
  have hT_inj : ∀ w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)),
      C12.toEuclideanLin w = 0 ↔ w = 0 := fun w ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    apply WithLp.ofLp_injective 2
    have hmv : C12 *ᵥ w.ofLp = 0 := congrArg WithLp.ofLp h
    calc w.ofLp = (C12i * C12) *ᵥ w.ofLp := by rw [hi12, Matrix.one_mulVec]
      _ = C12i *ᵥ (C12 *ᵥ w.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  have hT_surj : ∀ z : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)),
      ∃ w, C12.toEuclideanLin w = z := fun z ↦ by
    refine ⟨C12i.toEuclideanLin z, WithLp.ofLp_injective 2 ?_⟩
    change C12 *ᵥ (C12i *ᵥ z.ofLp) = z.ofLp
    rw [Matrix.mulVec_mulVec, h12i, Matrix.one_mulVec]
  have hconj : ∀ w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)),
      C12.toEuclideanLin (WithLp.toLp 2 (S *ᵥ w.ofLp)) = B (C12.toEuclideanLin w) := fun w ↦ by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM, kssConjMatrix_def]
    change C12 *ᵥ (S *ᵥ w.ofLp) = (C12 * S * C12i) *ᵥ (C12 *ᵥ w.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (C12 * S), hi12,
      Matrix.mul_one]
  set Rset := { r : ℝ | ∃ w : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)),
    w ≠ 0 ∧ r = cDiscNormSq pbar qbar M (WithLp.toLp 2 (S *ᵥ w.ofLp)) /
      cDiscNormSq pbar qbar M w }
  have hratio : ∀ w, cDiscNormSq pbar qbar M (WithLp.toLp 2 (S *ᵥ w.ofLp)) /
      cDiscNormSq pbar qbar M w = (‖B (C12.toEuclideanLin w)‖ / ‖C12.toEuclideanLin w‖) ^ 2 :=
    fun w ↦ by rw [cDiscNormSq_def, cDiscNormSq_def, hconj w, div_pow]
  have hne_idx : Nonempty (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
    ⟨Sum.inl ⟨0, Nat.pos_of_ne_zero (neZero_gridSize M).ne⟩⟩
  obtain ⟨idx₀⟩ := hne_idx
  let e₀ : EuclideanSpace ℂ (Fin (gridSize M) ⊕ Fin (gridSize M)) :=
    WithLp.toLp 2 (Pi.single idx₀ 1)
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have := congr_fun (congrArg WithLp.ofLp h) idx₀
    simp [e₀] at this
  have hRset_ne : Rset.Nonempty := ⟨_, ⟨e₀, he₀, rfl⟩⟩
  have hRset_bdd : BddAbove Rset := by
    refine ⟨‖B‖ ^ 2, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    rw [hratio w]
    have hz_pos : 0 < ‖C12.toEuclideanLin w‖ := norm_pos_iff.mpr ((hT_inj w).not.mpr hw)
    have hle : ‖B (C12.toEuclideanLin w)‖ / ‖C12.toEuclideanLin w‖ ≤ ‖B‖ :=
      (div_le_iff₀ hz_pos).mpr (B.le_opNorm _)
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hz_pos.le) hle 2
  have hsSup_nn : 0 ≤ sSup Rset := by
    obtain ⟨r₀, w₀, hw₀, hr₀_eq⟩ := hRset_ne
    have hr₀_nn : 0 ≤ r₀ := by
      rw [hr₀_eq]
      exact div_nonneg (sq_nonneg _) (sq_nonneg _)
    exact hr₀_nn.trans (le_csSup hRset_bdd ⟨w₀, hw₀, hr₀_eq⟩)
  rw [cDiscOpNorm_def, Matrix.cstar_norm_def]
  change ‖B‖ ^ 2 = sSup Rset
  apply le_antisymm
  · have hop_le : ‖B‖ ≤ Real.sqrt (sSup Rset) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun z ↦ ?_
      by_cases hz : z = 0
      · simp [hz]
      obtain ⟨w, rfl⟩ := hT_surj z
      have hw : w ≠ 0 := fun hw0 ↦ hz (by simp [hw0])
      have hmem : (‖B (C12.toEuclideanLin w)‖ / ‖C12.toEuclideanLin w‖) ^ 2 ∈ Rset :=
        ⟨w, hw, (hratio w).symm⟩
      have hsq_le : (‖B (C12.toEuclideanLin w)‖ / ‖C12.toEuclideanLin w‖) ^ 2 ≤ sSup Rset :=
        le_csSup hRset_bdd hmem
      have hdiv_le : ‖B (C12.toEuclideanLin w)‖ / ‖C12.toEuclideanLin w‖ ≤
        Real.sqrt (sSup Rset) := by
        rw [← Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact Real.sqrt_le_sqrt hsq_le
      exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mp hdiv_le
    calc ‖B‖ ^ 2 ≤ (Real.sqrt (sSup Rset)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop_le 2
      _ = sSup Rset := Real.sq_sqrt hsSup_nn
  · exact csSup_le hRset_ne fun r ⟨w, hw, hr⟩ ↦ by
      rw [hr, hratio w]
      have hz_pos : 0 < ‖C12.toEuclideanLin w‖ := norm_pos_iff.mpr ((hT_inj w).not.mpr hw)
      have hle : ‖B (C12.toEuclideanLin w)‖ / ‖C12.toEuclideanLin w‖ ≤ ‖B‖ :=
        (div_le_iff₀ hz_pos).mpr (B.le_opNorm _)
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hz_pos.le) hle 2

end DiscreteNormBridges

/-! ### 2. $L^2$ Inner-Product Bridge for the Continuous $C$-Norm -/

section ContinuousNormBridge

/-- Exact $L^2(\mathbb{R}/2\pi\mathbb{Z})$ inner-product identity for the squared continuous
$C$-norm on `WaveState 1`:
$\|(u, v)\|_C^2 = \langle u, (-\bar{p}\partial_{xx} + \bar{q}I)u \rangle_{L^2} + \|v\|_{L^2}^2$,
where the factor $2\pi$ accounts for the unit-mass Haar normalization on `AddCircle (2 * π)`. -/
theorem cContNormSq_eq_inner_waveOp (pbar qbar : ℝ) (w : WaveState 1) :
    cContNormSq pbar qbar (toEnergyState (by norm_num : (0 : ℝ) ≤ 1) w) =
      2 * π *
        ((inner ℂ
            (CircleSobolev.toLpₗᵢ (2 * π)
              (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 + 1) w.1))
            (CircleSobolev.toLpₗᵢ (2 * π)
              (-(pbar : ℂ) • CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
                  (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 1 + 1) w.1) +
                (qbar : ℂ) • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 + 1) w.1))).re +
          ‖CircleSobolev.toLpₗᵢ (2 * π)
            (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w.2)‖ ^ 2) := by
  set u₀ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 + 1) w.1
  set Cu₀ : CircleSobolev 0 ℂ :=
    -(pbar : ℂ) • CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 1 + 1) w.1) +
      (qbar : ℂ) • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1 + 1) w.1
  set v₀ : CircleSobolev 0 ℂ := CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) w.2
  have hcoeff_Cu : ∀ k : ℤ, Cu₀.coeff k = (kssNode pbar qbar k : ℂ) * w.1.coeff k := fun k ↦ by
    rw [CircleSobolev.coeff_add, Pi.add_apply,
      CircleSobolev.coeff_smul, CircleSobolev.coeff_smul, Pi.smul_apply, Pi.smul_apply,
      CircleSobolev.coeff_derivative, CircleSobolev.coeff_derivative,
      CircleSobolev.coeff_inclusion]
    simp only [smul_eq_mul, kssNode_def]; push_cast
    have hpi : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [show 2 * (π : ℂ) * Complex.I * (k : ℂ) / (2 * (π : ℂ)) = Complex.I * (k : ℂ) by
      field_simp [hpi]]
    rw [show Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * w.1.coeff k) =
        Complex.I ^ 2 * (k : ℂ) ^ 2 * w.1.coeff k by ring, Complex.I_sq]
    ring
  have hsumm : Summable fun k : ℤ ↦ kssNode pbar qbar k * ‖w.1.coeff k‖ ^ 2 := by
    have h1 := (CircleSobolev.hasSum_norm_sq
      (CircleSobolev.derivative (2 * π) (by norm_num : (0 : ℝ) + 1 ≤ 0 + 1)
        (toEnergyState (by norm_num : (0 : ℝ) ≤ 1) w).1)).mul_left pbar
    have h2 := (CircleSobolev.hasSum_norm_sq
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 0 + 1)
        (toEnergyState (by norm_num : (0 : ℝ) ≤ 1) w).1)).mul_left qbar
    refine (h1.add h2).summable.congr fun k ↦ ?_
    simp only [toEnergyState_fst, mul_zero, CircleSobolev.weight_zero_left, one_mul,
      CircleSobolev.coeff_derivative, CircleSobolev.coeff_inclusion, smul_eq_mul,
      norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, Complex.norm_intCast, kssNode_def]
    have hpi_ne : ‖π‖ ≠ 0 := norm_ne_zero_iff.mpr Real.pi_ne_zero
    have hnorm : 2 * ‖π‖ * 1 * |(k : ℝ)| / (‖(2 : ℝ)‖ * ‖π‖) = |(k : ℝ)| := by
      rw [Real.norm_ofNat, mul_one]; field_simp [hpi_ne]
    rw [hnorm, mul_pow, sq_abs]; ring
  have hinner_eq : (inner ℂ (CircleSobolev.toLpₗᵢ (2 * π) u₀)
      (CircleSobolev.toLpₗᵢ (2 * π) Cu₀)).re =
      ∑' k : ℤ, kssNode pbar qbar k * ‖w.1.coeff k‖ ^ 2 := by
    rw [(CircleSobolev.toLpₗᵢ (2 * π)).inner_map_map, CircleSobolev.inner_eq_tsum]
    have hterm : (fun k : ℤ ↦ (CircleSobolev.weight (2 * 0) k : ℂ) *
        inner ℂ (u₀.coeff k) (Cu₀.coeff k)) =
        fun k : ℤ ↦ ((kssNode pbar qbar k * ‖w.1.coeff k‖ ^ 2 : ℝ) : ℂ) := funext fun k ↦ by
      simp only [mul_zero, CircleSobolev.weight_zero_left, Complex.ofReal_one, one_mul,
        hcoeff_Cu, RCLike.inner_apply]
      calc (kssNode pbar qbar k : ℂ) * w.1.coeff k * starRingEnd ℂ (u₀.coeff k)
          = (kssNode pbar qbar k : ℂ) * (w.1.coeff k * starRingEnd ℂ (w.1.coeff k)) := by
              simp only [u₀, CircleSobolev.coeff_inclusion]; ring
        _ = ((kssNode pbar qbar k * ‖w.1.coeff k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hv_sq : ‖CircleSobolev.toLpₗᵢ (2 * π) v₀‖ ^ 2 = ∑' k : ℤ, ‖w.2.coeff k‖ ^ 2 := by
    rw [(CircleSobolev.toLpₗᵢ (2 * π)).norm_map, CircleSobolev.norm_sq_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    simp [v₀]
  have hsum2 : Summable fun k : ℤ ↦ ‖w.2.coeff k‖ ^ 2 := by
    refine (CircleSobolev.hasSum_norm_sq v₀).summable.congr fun k ↦ ?_
    simp [v₀]
  rw [cContNormSq_eq_tsum, hinner_eq, hv_sq, ← hsumm.tsum_add hsum2]
  simp

end ContinuousNormBridge

/-! ### 3. Classical 2nd-Order Wave PDE Solution and Strong-Solution Uniqueness -/

section WavePdeAndUniqueness

/-- For `m ≥ 2` and `w : WaveState m`, the spatial profile
`u(x, t) = toContinuousMap (2 * π) _ (waveGroup pbar q hp hq_pos m t w).1 x` is twice
differentiable in `t` and in `x`, satisfies the initial conditions `u(x, 0) = w.1(x)` and
`u_t(x, 0) = w.2(x)`, and solves the classical 1-D wave PDE
$u_{tt}(x, t) - \bar{p}\,u_{xx}(x, t) + q(x)\,u(x, t) = 0$ on $\mathbb{R} / 2\pi\mathbb{Z}$. -/
theorem waveGroup_solves_wave_pde {pbar : ℝ} (hp : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (hq_pos : 0 < meanCoeff q) {m : ℝ} (hm : 2 ≤ m) (w : WaveState m) :
    let u : AddCircle (2 * π) → ℝ → ℂ := fun x t ↦
      CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1)
        (waveGroup pbar q hp hq_pos m t w).1 x
    let ut : AddCircle (2 * π) → ℝ → ℂ := fun x t ↦
      CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m)
        (waveGroup pbar q hp hq_pos m t w).2 x
    let ux : AddCircle (2 * π) → ℝ → ℂ := fun x t ↦
      CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m)
        (CircleSobolev.derivative (2 * π) le_rfl
          (waveGroup pbar q hp hq_pos m t w).1) x
    let uxx : AddCircle (2 * π) → ℝ → ℂ := fun x t ↦
      CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m - 1)
        (CircleSobolev.derivative (2 * π) (by linarith : (m - 1) + 1 ≤ m)
          (CircleSobolev.derivative (2 * π) le_rfl
            (waveGroup pbar q hp hq_pos m t w).1)) x
    let utt : AddCircle (2 * π) → ℝ → ℂ := fun x t ↦
      (pbar : ℂ) * uxx x t - (q x : ℂ) * u x t
    (∀ x : AddCircle (2 * π),
      u x 0 = CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1) w.1 x ∧
      ut x 0 = CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m) w.2 x) ∧
    (∀ (x : AddCircle (2 * π)) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ u x s) (ut x t) t ∧
      HasDerivAt (fun s : ℝ ↦ ut x s) (utt x t) t ∧
      utt x t - (pbar : ℂ) * uxx x t + (q x : ℂ) * u x t = 0) ∧
    (∀ (x : ℝ) (t : ℝ),
      HasDerivAt (fun y : ℝ ↦ u (y : AddCircle (2 * π)) t) (ux (x : AddCircle (2 * π)) t) x ∧
      HasDerivAt (fun y : ℝ ↦ ux (y : AddCircle (2 * π)) t) (uxx (x : AddCircle (2 * π)) t) x) := by
  intro u ut ux uxx utt
  refine ⟨fun x ↦ ?_, fun x t ↦ ?_, fun x t ↦ ?_⟩
  · simp [u, ut, waveGroup_zero_apply]
  · set r : ℝ := 3 / 4
    have hr_le : r + 1 ≤ m := by dsimp only [r]; linarith
    set w₁ : WaveState (r + 1) := stateInclusion hr_le w
    have hW_step : ∀ s : ℝ,
        stateInclusion (by linarith : r ≤ r + 1) (waveGroup pbar q hp hq_pos (r + 1) s w₁) =
          stateInclusion (by linarith : r ≤ m) (waveGroup pbar q hp hq_pos m s w) := fun s ↦ by
      dsimp only [w₁]
      rw [← stateInclusion_waveGroup hp hq_pos hq_cont hr_le s w]
      apply Prod.ext <;> simp [CircleSobolev.inclusion_inclusion]
    have hderiv_r : HasDerivAt
        (fun s : ℝ ↦ stateInclusion (by linarith : r ≤ m) (waveGroup pbar q hp hq_pos m s w))
        (waveGen pbar q r (stateInclusion hr_le (waveGroup pbar q hp hq_pos m t w))) t := by
      have h1 := hasDerivAt_waveGroup hp hq_cont hq_pos r w₁ t
      simp_rw [hW_step] at h1
      have hw1_t : waveGroup pbar q hp hq_pos (r + 1) t w₁ =
          stateInclusion hr_le (waveGroup pbar q hp hq_pos m t w) :=
        (stateInclusion_waveGroup hp hq_pos hq_cont hr_le t w).symm
      rwa [hw1_t] at h1
    let eval₁ : WaveState r →L[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ x).comp
        ((CircleSobolev.toContinuousMap (2 * π) (by dsimp only [r]; norm_num : 1 / 2 < r + 1)).comp
          (ContinuousLinearMap.fst ℂ _ _))
    let eval₂ : WaveState r →L[ℂ] ℂ :=
      (ContinuousMap.evalCLM ℂ x).comp
        ((CircleSobolev.toContinuousMap (2 * π) (by dsimp only [r]; norm_num : 1 / 2 < r)).comp
          (ContinuousLinearMap.snd ℂ _ _))
    have hdu_val : (eval₁.restrictScalars ℝ)
        (waveGen pbar q r (stateInclusion hr_le (waveGroup pbar q hp hq_pos m t w))) = ut x t := by
      change eval₁ (waveGen pbar q r (stateInclusion hr_le (waveGroup pbar q hp hq_pos m t w))) = _
      simp [ut, eval₁, waveGen_fst, CircleSobolev.toContinuousMap_inclusion]
    have hdu : HasDerivAt (fun s : ℝ ↦ u x s) (ut x t) t :=
      (((eval₁.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hderiv_r).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          simp [u, eval₁, CircleSobolev.toContinuousMap_inclusion])).congr_deriv hdu_val
    have hdut_val : (eval₂.restrictScalars ℝ)
        (waveGen pbar q r (stateInclusion hr_le (waveGroup pbar q hp hq_pos m t w))) = utt x t := by
      change eval₂ (waveGen pbar q r (stateInclusion hr_le (waveGroup pbar q hp hq_pos m t w))) = _
      dsimp only [eval₂, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply]
      change CircleSobolev.toContinuousMap (2 * π) (by dsimp only [r]; norm_num : 1 / 2 < r)
        (waveGen pbar q r (stateInclusion hr_le (waveGroup pbar q hp hq_pos m t w))).2 x = _
      rw [waveGen_snd pbar hq_cont]
      simp only [stateInclusion_fst, map_sub, map_smul, ContinuousMap.sub_apply,
        ContinuousMap.smul_apply, smul_eq_mul,
        CircleSobolev.toContinuousMap_mulFourierSeries_fourierCoeff_of_contDiff (T := 2 * π)
          (f := fun x : AddCircle (2 * π) ↦ (q x : ℂ))
          (by dsimp only [r]; norm_num : 1 / 2 < r) hq_cont,
        CircleSobolev.derivative_inclusion, CircleSobolev.inclusion_inclusion,
        CircleSobolev.toContinuousMap_inclusion]
      rw [← CircleSobolev.inclusion_derivative (2 * π) (by linarith : r + 1 ≤ m) le_rfl,
        CircleSobolev.derivative_inclusion,
        ← CircleSobolev.inclusion_derivative (2 * π) (by linarith : r ≤ m - 1)
          (by linarith : (m - 1) + 1 ≤ m),
        CircleSobolev.toContinuousMap_inclusion]
    have hdut : HasDerivAt (fun s : ℝ ↦ ut x s) (utt x t) t :=
      (((eval₂.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hderiv_r).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          simp [ut, eval₂, CircleSobolev.toContinuousMap_inclusion])).congr_deriv hdut_val
    exact ⟨hdu, hdut, by dsimp only [utt]; ring⟩
  · set uW := (waveGroup pbar q hp hq_pos m t w).1
    have hdx1 : HasDerivAt (fun y : ℝ ↦ u (y : AddCircle (2 * π)) t)
        (ux (x : AddCircle (2 * π)) t) x :=
      CircleSobolev.hasDerivAt_toContinuousMap (2 * π) (by linarith : 1 / 2 < m) le_rfl uW x
    have hdx2 : HasDerivAt (fun y : ℝ ↦ ux (y : AddCircle (2 * π)) t)
        (uxx (x : AddCircle (2 * π)) t) x :=
      CircleSobolev.hasDerivAt_toContinuousMap (2 * π) (by linarith : 1 / 2 < m - 1)
        (by linarith : (m - 1) + 1 ≤ m)
        (CircleSobolev.derivative (2 * π) le_rfl uW) x
    exact ⟨hdx1, hdx2⟩

/-- Domain predicate for the unbounded first-order wave generator $\tilde{L}$ on `WaveState m`:
states belonging to the range of the Sobolev embedding `WaveState (m + 1) → WaveState m`. -/
def InWaveGenDomain (m : ℝ) (z : WaveState m) : Prop :=
  ∃ z₁ : WaveState (m + 1), stateInclusion (by linarith : m ≤ m + 1) z₁ = z

/-- Infinitesimal generator $\tilde{L}(u, v) = (v, \bar{p}\partial_{xx}u - qu)$ realized on
`WaveState m` via `InWaveGenDomain m`. -/
def waveInfGen (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (m : ℝ) (z : WaveState m) : WaveState m := by
  classical
  exact if h : ∃ z₁ : WaveState (m + 1), stateInclusion (by linarith : m ≤ m + 1) z₁ = z
    then waveGen pbar q m (Classical.choose h) else 0

lemma waveInfGen_stateInclusion (pbar : ℝ) (q : AddCircle (2 * π) → ℝ) (m : ℝ)
    (z₁ : WaveState (m + 1)) :
    waveInfGen pbar q m (stateInclusion (by linarith : m ≤ m + 1) z₁) =
      waveGen pbar q m z₁ := by
  classical
  rw [waveInfGen]
  split_ifs with hdom
  · congr 1
    have hch := Classical.choose_spec hdom
    apply Prod.ext
    · exact CircleSobolev.inclusion_injective (by linarith : m + 1 ≤ m + 1 + 1)
        (by simpa using congrArg Prod.fst hch)
    · exact CircleSobolev.inclusion_injective (by linarith : m ≤ m + 1)
        (by simpa using congrArg Prod.snd hch)
  · exact (hdom ⟨z₁, rfl⟩).elim

private lemma waveGen_waveGroup_comm {pbar : ℝ} (hp : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (hq_pos : 0 < meanCoeff q) (m r : ℝ) (z₁ : WaveState (m + 1)) :
    waveGen pbar q m (waveGroup pbar q hp hq_pos (m + 1) r z₁) =
      waveGroup pbar q hp hq_pos m r (waveGen pbar q m z₁) := by
  set ι := stateInclusion (by linarith : m ≤ m + 1)
  set S₁ := waveGroup pbar q hp hq_pos (m + 1)
  set S₀ := waveGroup pbar q hp hq_pos m
  have hd1 : HasDerivAt (fun h : ℝ ↦ ι (S₁ (r + h) z₁)) (waveGen pbar q m (S₁ r z₁)) 0 := by
    have hcomp := (hasDerivAt_waveGroup hp hq_cont hq_pos m z₁ (r + 0)).scomp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).const_add r)
    simpa only [Function.comp_def, add_zero, one_smul] using hcomp
  have hd2 : HasDerivAt (fun h : ℝ ↦ S₀ r (ι (S₁ h z₁))) (S₀ r (waveGen pbar q m z₁)) 0 := by
    have h0 := hasDerivAt_waveGroup hp hq_cont hq_pos m z₁ 0
    rw [waveGroup_zero_apply] at h0
    exact ((S₀ r).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0
  have heq : (fun h : ℝ ↦ ι (S₁ (r + h) z₁)) = fun h : ℝ ↦ S₀ r (ι (S₁ h z₁)) :=
    funext fun h ↦ by
      dsimp only [S₁, S₀, ι]
      rw [add_comm r h, waveGroup_add_apply pbar q hp hq_pos (m + 1) h r z₁,
        stateInclusion_waveGroup hp hq_pos hq_cont]
  rw [heq] at hd1
  exact hd1.unique hd2

/-- Uniqueness of strong solutions to the abstract wave Cauchy problem on $[0, \infty)$:
any curve `v : ℝ → WaveState m` staying in `InWaveGenDomain m` with right/within-`[0, ∞)`
derivative `waveInfGen pbar q m (v t)` and `v 0 = w` agrees with `waveGroup pbar q hp hq_pos m t w`
for all `0 ≤ t`. -/
theorem eq_waveGroup_of_hasDerivWithinAt {pbar : ℝ} (hp : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (hq_pos : 0 < meanCoeff q) (m : ℝ) (w : WaveState m) (v : ℝ → WaveState m)
    (hv0 : v 0 = w) (hdom : ∀ t : ℝ, 0 ≤ t → InWaveGenDomain m (v t))
    (hderiv : ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt v (waveInfGen pbar q m (v t)) (Set.Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → v t = waveGroup pbar q hp hq_pos m t w := by
  intro T hT
  set S₀ := waveGroup pbar q hp hq_pos m
  set S₁ := waveGroup pbar q hp hq_pos (m + 1)
  set ι := stateInclusion (by linarith : m ≤ m + 1)
  set y : ℝ → WaveState m := fun s ↦ S₀ (T - s) (v s)
  have hy_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt y 0 (Set.Icc (0 : ℝ) T) s := by
    intro s hs
    obtain ⟨z₁, hz₁⟩ := hdom s hs.1
    have hgen_eq : waveInfGen pbar q m (v s) = waveGen pbar q m z₁ := by
      rw [← hz₁, waveInfGen_stateInclusion]
    have hv_s : HasDerivWithinAt v (waveGen pbar q m z₁) (Set.Icc (0 : ℝ) T) s :=
      hgen_eq ▸ (hderiv s hs.1).mono Set.Icc_subset_Ici_self
    have hS_s : HasDerivAt (fun r : ℝ ↦ S₀ (T - r) (v s))
        (-(S₀ (T - s) (waveGen pbar q m z₁))) s := by
      have hd_r : HasDerivAt (fun r : ℝ ↦ S₀ r (v s)) (S₀ (T - s) (waveGen pbar q m z₁)) (T -
        s) := by
        have heq_r : (fun r : ℝ ↦ S₀ r (v s)) = fun r : ℝ ↦ ι (S₁ r z₁) :=
          funext fun r ↦ by
            rw [← hz₁]; exact (stateInclusion_waveGroup hp hq_pos hq_cont _ r z₁).symm
        rw [heq_r, ← waveGen_waveGroup_comm hp hq_cont hq_pos m (T - s) z₁]
        exact hasDerivAt_waveGroup hp hq_cont hq_pos m z₁ (T - s)
      have hcomp := hd_r.scomp s ((hasDerivAt_id' s).const_sub T)
      simpa only [Function.comp_def, neg_smul, one_smul] using hcomp
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hnhds : 𝓝[Set.Icc (0 : ℝ) T \ {s}] s ≤ 𝓝[≠] s :=
      nhdsWithin_mono s (fun _ hx ↦ hx.2)
    have h1 : Tendsto (fun h : ℝ ↦ S₀ (T - h) ((h - s)⁻¹ • (v h - v s) - waveGen pbar q m z₁))
        (𝓝[Set.Icc (0 : ℝ) T \ {s}] s) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun h ↦ norm_waveGroup_le pbar q hp hq_pos m (T - h) _) ?_)
      have hlim1 : Tendsto (fun h : ℝ ↦ freeWaveGroupBound pbar (meanCoeff q) *
          Real.exp (freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * |T - h|))
          (𝓝[Set.Icc (0 : ℝ) T \ {s}] s)
          (𝓝 (freeWaveGroupBound pbar (meanCoeff q) *
            Real.exp (freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * |T - s|))) :=
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_abs.comp (continuous_const.sub continuous_id))))).tendsto s).mono_left
          nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun h : ℝ ↦ ‖(h - s)⁻¹ • (v h - v s) - waveGen pbar q m z₁‖)
          (𝓝[Set.Icc (0 : ℝ) T \ {s}] s) (𝓝 0) := by
        have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hv_s).sub_const (waveGen pbar q m z₁)
        rw [sub_self] at ht
        simpa only [slope_def_module] using tendsto_zero_iff_norm_tendsto_zero.mp ht
      simpa using hlim1.mul hlim2
    have h2 : Tendsto (fun h : ℝ ↦ S₀ (T - h) (waveGen pbar q m z₁))
        (𝓝[Set.Icc (0 : ℝ) T \ {s}] s) (𝓝 (S₀ (T - s) (waveGen pbar q m z₁))) :=
      (((continuous_waveGroup_apply pbar q hp hq_pos m (waveGen pbar q m z₁)).comp
        (continuous_const.sub continuous_id)).tendsto s).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun h : ℝ ↦ (h - s)⁻¹ • (S₀ (T - h) (v s) - S₀ (T - s) (v s)))
        (𝓝[Set.Icc (0 : ℝ) T \ {s}] s) (𝓝 (-(S₀ (T - s) (waveGen pbar q m z₁)))) :=
      (hasDerivAt_iff_tendsto_slope.mp hS_s).mono_left hnhds
    have hsum := (h1.add h2).add h3
    simp only [zero_add, add_neg_cancel] at hsum
    refine hsum.congr' (Eventually.of_forall fun h ↦ ?_)
    dsimp only [y]
    rw [slope_def_module, map_sub,
      show (S₀ (T - h)) ((h - s)⁻¹ • (v h - v s)) = (h - s)⁻¹ • (S₀ (T - h)) (v h - v s) from
        ((S₀ (T - h)).restrictScalars ℝ).map_smul _ _,
      map_sub, sub_add_cancel, ← smul_add, sub_add_sub_cancel]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (ε := 0) (K := 0)
    (f := fun s ↦ y s - y 0)
    (ContinuousOn.sub (fun s hs ↦ (hy_deriv s hs).continuousWithinAt) continuousOn_const)
    (fun s hs ↦ ((hy_deriv s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Set.Icc_subset_Icc_left hs.1))).sub_const
      (y 0))
    (by simp) (fun _ _ ↦ by simp) T ⟨hT, le_rfl⟩
  rw [gronwallBound_ε0, zero_mul] at hgr
  have hconst : y T = y 0 := sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
  dsimp only [y] at hconst
  rw [sub_self, waveGroup_zero_apply, sub_zero, hv0] at hconst
  exact hconst

/-- Non-vacuity witness for `eq_waveGroup_of_hasDerivWithinAt`: for any `w : WaveState (m + 1)`,
the embedded trajectory `v t = stateInclusion _ (waveGroup pbar q hp hq_pos (m + 1) t w)` stays
in `InWaveGenDomain m` and solves the abstract Cauchy problem `v'(t) = waveInfGen pbar q m (v t)`
on `[0, ∞)`. -/
theorem waveGroup_satisfies_cauchy_problem {pbar : ℝ} (hp : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (hq_pos : 0 < meanCoeff q) (m : ℝ) (w : WaveState (m + 1)) :
    let v : ℝ → WaveState m := fun t ↦
      stateInclusion (by linarith : m ≤ m + 1) (waveGroup pbar q hp hq_pos (m + 1) t w)
    v 0 = stateInclusion (by linarith : m ≤ m + 1) w ∧
      (∀ t : ℝ, 0 ≤ t → InWaveGenDomain m (v t)) ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt v (waveInfGen pbar q m (v t)) (Set.Ici 0) t) := by
  intro v
  refine ⟨by simp [v, waveGroup_zero_apply], fun t _ ↦ ⟨_, rfl⟩, fun t _ ↦ ?_⟩
  have hderiv := hasDerivAt_waveGroup hp hq_cont hq_pos m w t
  rw [← waveInfGen_stateInclusion pbar q m (waveGroup pbar q hp hq_pos (m + 1) t w)] at hderiv
  exact hderiv.hasDerivWithinAt

private def IsHermitianState (m : ℝ) (z : WaveState m) : Prop :=
  (∀ k : ℤ, star (z.1.coeff (-k)) = z.1.coeff k) ∧
    (∀ k : ℤ, star (z.2.coeff (-k)) = z.2.coeff k)

private def conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

private def hermFstCLM (m : ℝ) (k : ℤ) : WaveState m →L[ℝ] ℂ :=
  conjCLM.comp (((CircleSobolev.coeffCLM (-k)).comp
      (ContinuousLinearMap.fst ℂ (CircleSobolev (m +
        1) ℂ) (CircleSobolev m ℂ))).restrictScalars ℝ) -
    ((CircleSobolev.coeffCLM k).comp
      (ContinuousLinearMap.fst ℂ (CircleSobolev (m + 1) ℂ) (CircleSobolev m ℂ))).restrictScalars ℝ

private def hermSndCLM (m : ℝ) (k : ℤ) : WaveState m →L[ℝ] ℂ :=
  conjCLM.comp (((CircleSobolev.coeffCLM (-k)).comp
      (ContinuousLinearMap.snd ℂ (CircleSobolev (m +
        1) ℂ) (CircleSobolev m ℂ))).restrictScalars ℝ) -
    ((CircleSobolev.coeffCLM k).comp
      (ContinuousLinearMap.snd ℂ (CircleSobolev (m + 1) ℂ) (CircleSobolev m ℂ))).restrictScalars ℝ

private lemma hermFstCLM_eq_zero_iff (m : ℝ) (k : ℤ) (z : WaveState m) :
    hermFstCLM m k z = 0 ↔ star (z.1.coeff (-k)) = z.1.coeff k := by
  simp [hermFstCLM, conjCLM, sub_eq_zero]

private lemma hermSndCLM_eq_zero_iff (m : ℝ) (k : ℤ) (z : WaveState m) :
    hermSndCLM m k z = 0 ↔ star (z.2.coeff (-k)) = z.2.coeff k := by
  simp [hermSndCLM, conjCLM, sub_eq_zero]

private lemma isHermitianState_freeWaveGroup (pbar qbar : ℝ) (hp : 0 < pbar) (hq : 0 < qbar)
    (m t : ℝ) {z : WaveState m} (hz : IsHermitianState m z) :
    IsHermitianState m (freeWaveGroup pbar qbar hp hq m t z) := by
  have hknode : ∀ k : ℤ, kssNode pbar qbar (-k) = kssNode pbar qbar k := fun k ↦ by
    simp [kssNode_def]
  have hsr : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal
  constructor <;> intro k
  · rw [coeff_freeWaveGroup_fst, coeff_freeWaveGroup_fst, hknode]
    simp only [star_add, star_mul, hsr, hz.1 k, hz.2 k]
    ring
  · rw [coeff_freeWaveGroup_snd, coeff_freeWaveGroup_snd, hknode]
    simp only [star_add, star_mul, hsr, hz.1 k, hz.2 k]
    ring

private lemma star_fourierCoeff_ofReal (f : AddCircle (2 * π) → ℝ)
    (hf : Continuous f) (j : ℤ) :
    star (fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) (-j)) =
      fourierCoeff (fun x : AddCircle (2 * π) ↦ (f x : ℂ)) j := by
  have hint : Integrable (fun x : AddCircle (2 * π) ↦
      fourier (T := 2 * π) j x • (f x : ℂ)) AddCircle.haarAddCircle :=
    ((fourier j).continuous.smul
      (Complex.continuous_ofReal.comp hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [fourierCoeff, neg_neg]
  change conjCLM (∫ x : AddCircle (2 * π),
    fourier (T := 2 * π) j x • (f x : ℂ) ∂AddCircle.haarAddCircle) = _
  rw [← conjCLM.integral_comp_comm hint]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [conjCLM, smul_eq_mul]

private lemma isHermitianState_fluctMulWaveOp {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    {m : ℝ} (hm0 : 0 ≤ m) {z : WaveState m} (hz : IsHermitianState m z) :
    IsHermitianState m (fluctMulWaveOp q m z) := by
  have hqc : Continuous fun x : AddCircle (2 * π) ↦ (q x : ℂ) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hq_cont.continuous
  have hfc : Continuous (fluctPart q) := (Complex.continuous_re.comp hqc).sub continuous_const
  have hqt : ContDiff ℝ ∞ fun x : ℝ ↦ (fluctPart q (x : AddCircle (2 * π)) : ℂ) := by
    simpa [fluctPart_apply] using hq_cont.sub contDiff_const
  have hqs := CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff
    (f := fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) hqt |m|
  constructor <;> intro k
  · simp
  · simp only [fluctMulWaveOp_snd, CircleSobolev.coeff_neg, Pi.neg_apply]
    rw [CircleSobolev.coeff_mulFourierSeries hqs, CircleSobolev.coeff_mulFourierSeries hqs]
    simp only [CircleSobolev.coeff_inclusion, smul_eq_mul, star_neg]
    congr 1
    have hsumm : Summable fun j : ℤ ↦
        fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) j *
          z.1.coeff (-k - j) := by
      refine Summable.of_norm ?_
      simp_rw [norm_mul]
      refine (hqs.mul_left ‖z.1‖).of_nonneg_of_le
        (fun j ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun j ↦ ?_
      have hw_le : CircleSobolev.weight (-(m + 1)) (-k - j) ≤ 1 := by
        simpa [CircleSobolev.weight_zero_left] using
          CircleSobolev.weight_le_weight (by linarith : -(m + 1) ≤ 0) (-k - j)
      have hz1 : ‖z.1.coeff (-k - j)‖ ≤ ‖z.1‖ :=
        (CircleSobolev.norm_coeff_le z.1 (-k - j)).trans
          (mul_le_of_le_one_left (norm_nonneg _) hw_le)
      have hq1 : ‖fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) j‖ ≤
          CircleSobolev.weight |m| j *
            ‖fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) j‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (CircleSobolev.one_le_weight (abs_nonneg m) j)
      calc ‖fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) j‖ *
            ‖z.1.coeff (-k - j)‖
          ≤ (CircleSobolev.weight |m| j *
              ‖fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) j‖) * ‖z.1‖ :=
            mul_le_mul hq1 hz1 (norm_nonneg _)
              (mul_nonneg (CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        _ = ‖z.1‖ * (CircleSobolev.weight |m| j *
              ‖fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) j‖) := by ring
    change conjCLM (∑' j : ℤ, fourierCoeff (fun x : AddCircle (2 * π) ↦ (fluctPart q x : ℂ)) j *
      z.1.coeff (-k - j)) = _
    rw [conjCLM.map_tsum hsumm, ← Equiv.tsum_eq (Equiv.neg ℤ)]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.neg_apply, conjCLM, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      map_mul, ← Complex.star_def, star_fourierCoeff_ofReal (fluctPart q) hfc j]
    congr 1
    rw [show -k - -j = -(k - j) by ring, hz.1 (k - j)]

private lemma continuous_freeWaveGroup_comp {pbar qbar : ℝ} (hp : 0 < pbar) (hq : 0 < qbar)
    (m t : ℝ) {g : ℝ → WaveState m} (hg : Continuous g) :
    Continuous fun s : ℝ ↦ freeWaveGroup pbar qbar hp hq m (t - s) (g s) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  change Tendsto _ (𝓝 s₀) (𝓝 _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C₀ : ℝ := freeWaveGroupBound pbar qbar + 1
  have hC₀ : 0 < C₀ := by linarith [freeWaveGroupBound_nonneg pbar qbar]
  have hg_nhds : ∀ᶠ s in 𝓝 s₀, ‖g s - g s₀‖ < ε / (2 * C₀) := by
    have ht : Tendsto g (𝓝 s₀) (𝓝 (g s₀)) := hg.continuousAt
    rw [Metric.tendsto_nhds] at ht
    simpa [dist_eq_norm] using ht (ε / (2 * C₀)) (by positivity)
  have hfw_nhds : ∀ᶠ s in 𝓝 s₀,
      ‖freeWaveGroup pbar qbar hp hq m (t - s) (g s₀) -
        freeWaveGroup pbar qbar hp hq m (t - s₀) (g s₀)‖ < ε / 2 := by
    have ht : Tendsto (fun s : ℝ ↦ freeWaveGroup pbar qbar hp hq m (t - s) (g s₀))
        (𝓝 s₀) (𝓝 (freeWaveGroup pbar qbar hp hq m (t - s₀) (g s₀))) :=
      ((continuous_freeWaveGroup_apply pbar qbar hp hq m (g s₀)).comp
        (continuous_const.sub continuous_id)).continuousAt
    rw [Metric.tendsto_nhds] at ht
    simpa [dist_eq_norm] using ht (ε / 2) (by positivity)
  filter_upwards [hg_nhds, hfw_nhds] with s hs1 hs2
  rw [dist_eq_norm]
  have hsub : freeWaveGroup pbar qbar hp hq m (t - s) (g s) -
      freeWaveGroup pbar qbar hp hq m (t - s₀) (g s₀) =
      freeWaveGroup pbar qbar hp hq m (t - s) (g s - g s₀) +
        (freeWaveGroup pbar qbar hp hq m (t - s) (g s₀) -
          freeWaveGroup pbar qbar hp hq m (t - s₀) (g s₀)) := by
    rw [map_sub]; abel
  have h1 : ‖freeWaveGroup pbar qbar hp hq m (t - s) (g s - g s₀)‖ ≤
      C₀ * ‖g s - g s₀‖ := by
    have hop := (freeWaveGroup pbar qbar hp hq m (t - s)).le_opNorm (g s - g s₀)
    have hbd : ‖freeWaveGroup pbar qbar hp hq m (t - s)‖ ≤ C₀ :=
      (opNorm_freeWaveGroup_le_bound pbar qbar hp hq m (t - s)).trans (by linarith)
    exact hop.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
  calc ‖freeWaveGroup pbar qbar hp hq m (t - s) (g s) -
        freeWaveGroup pbar qbar hp hq m (t - s₀) (g s₀)‖
      ≤ ‖freeWaveGroup pbar qbar hp hq m (t - s) (g s - g s₀)‖ +
          ‖freeWaveGroup pbar qbar hp hq m (t - s) (g s₀) -
            freeWaveGroup pbar qbar hp hq m (t - s₀) (g s₀)‖ := by
        rw [hsub]; exact norm_add_le _ _
    _ < C₀ * (ε / (2 * C₀)) + ε / 2 := by
        have h1' : C₀ * ‖g s - g s₀‖ < C₀ * (ε / (2 * C₀)) :=
          mul_lt_mul_of_pos_left hs1 hC₀
        linarith
    _ = ε := by field_simp [hC₀.ne']; ring

private lemma isHermitianState_waveGroup {pbar : ℝ} (hp : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (hq_pos : 0 < meanCoeff q) {m : ℝ} (hm0 : 0 ≤ m) {w : WaveState m}
    (hw : IsHermitianState m w) (t : ℝ) :
    IsHermitianState m (waveGroup pbar q hp hq_pos m t w) := by
  have hiter : ∀ (n : ℕ) (s : ℝ), IsHermitianState m (waveGroupIter pbar q hp hq_pos m n s w) := by
    intro n
    induction n with
    | zero =>
      intro s
      rw [waveGroupIter_zero]
      exact isHermitianState_freeWaveGroup pbar (meanCoeff q) hp hq_pos m s hw
    | succ n ih =>
      intro s
      have hg_cont : Continuous fun u : ℝ ↦
          freeWaveGroup pbar (meanCoeff q) hp hq_pos m (s - u)
            (fluctMulWaveOp q m (waveGroupIter pbar q hp hq_pos m n u w)) :=
        continuous_freeWaveGroup_comp hp hq_pos m s
          ((fluctMulWaveOp q m).continuous.comp
            (continuous_waveGroupIter_apply _ _ hp hq_pos m n w))
      have hint : IntervalIntegrable (fun u : ℝ ↦
          freeWaveGroup pbar (meanCoeff q) hp hq_pos m (s - u)
            (fluctMulWaveOp q m (waveGroupIter pbar q hp hq_pos m n u w))) volume 0 s :=
        hg_cont.intervalIntegrable 0 s
      constructor <;> intro k
      · rw [← hermFstCLM_eq_zero_iff, waveGroupIter_succ,
          ((hermFstCLM m k).intervalIntegral_comp_comm hint).symm]
        have hzero : (fun u : ℝ ↦ hermFstCLM m k (freeWaveGroup pbar (meanCoeff q) hp hq_pos m
            (s - u) (fluctMulWaveOp q m (waveGroupIter pbar q hp hq_pos m n u w)))) =
            fun _ ↦ 0 :=
          funext fun u ↦ (hermFstCLM_eq_zero_iff m k _).mpr
            ((isHermitianState_freeWaveGroup pbar (meanCoeff q) hp hq_pos m (s - u)
              (isHermitianState_fluctMulWaveOp hq_cont hm0 (ih u))).1 k)
        rw [hzero, intervalIntegral.integral_zero]
      · rw [← hermSndCLM_eq_zero_iff, waveGroupIter_succ,
          ((hermSndCLM m k).intervalIntegral_comp_comm hint).symm]
        have hzero : (fun u : ℝ ↦ hermSndCLM m k (freeWaveGroup pbar (meanCoeff q) hp hq_pos m
            (s - u) (fluctMulWaveOp q m (waveGroupIter pbar q hp hq_pos m n u w)))) =
            fun _ ↦ 0 :=
          funext fun u ↦ (hermSndCLM_eq_zero_iff m k _).mpr
            ((isHermitianState_freeWaveGroup pbar (meanCoeff q) hp hq_pos m (s - u)
              (isHermitianState_fluctMulWaveOp hq_cont hm0 (ih u))).2 k)
        rw [hzero, intervalIntegral.integral_zero]
  have hsumm : Summable fun n : ℕ ↦ waveGroupIter pbar q hp hq_pos m n t w := by
    refine Summable.of_norm ?_
    have hreal : Summable fun n : ℕ ↦
        (freeWaveGroupBound pbar (meanCoeff q) *
          ((freeWaveGroupBound pbar (meanCoeff q) * ‖fluctMulWaveOp q m‖ * |t|) ^ n /
            (n.factorial : ℝ))) * ‖w‖ :=
      ((Real.summable_pow_div_factorial _).mul_left _).mul_right _
    exact hreal.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      ((waveGroupIter pbar q hp hq_pos m n t).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (norm_waveGroupIter_le pbar q hp hq_pos m n t) (norm_nonneg w))
  constructor <;> intro k
  · rw [← hermFstCLM_eq_zero_iff, waveGroup_apply_eq_tsum, (hermFstCLM m k).map_tsum hsumm]
    have hzero : (fun n : ℕ ↦ hermFstCLM m k (waveGroupIter pbar q hp hq_pos m n t w)) =
        fun _ ↦ 0 :=
      funext fun n ↦ (hermFstCLM_eq_zero_iff m k _).mpr ((hiter n t).1 k)
    rw [hzero, tsum_zero]
  · rw [← hermSndCLM_eq_zero_iff, waveGroup_apply_eq_tsum, (hermSndCLM m k).map_tsum hsumm]
    have hzero : (fun n : ℕ ↦ hermSndCLM m k (waveGroupIter pbar q hp hq_pos m n t w)) =
        fun _ ↦ 0 :=
      funext fun n ↦ (hermSndCLM_eq_zero_iff m k _).mpr ((hiter n t).2 k)
    rw [hzero, tsum_zero]

private lemma star_coeff_of_im_eq_zero {s : ℝ} (hs : 1 / 2 < s) (a : CircleSobolev s ℂ)
    (ha : ∀ x : AddCircle (2 * π), (CircleSobolev.toContinuousMap (2 * π) hs a x).im = 0)
    (k : ℤ) :
    star (a.coeff (-k)) = a.coeff k := by
  have hcont : Continuous fun x : AddCircle (2 * π) ↦
      (CircleSobolev.toContinuousMap (2 * π) hs a x).re :=
    Complex.continuous_re.comp (CircleSobolev.toContinuousMap (2 * π) hs a).continuous
  have hfc : ∀ j : ℤ, a.coeff j =
      fourierCoeff (fun x : AddCircle (2 * π) ↦
        ((CircleSobolev.toContinuousMap (2 * π) hs a x).re : ℂ)) j := fun j ↦ by
    rw [← CircleSobolev.fourierCoeff_toContinuousMap (T := 2 * π) hs a j]
    congr 1; ext x
    exact Complex.ext rfl (by simp [ha x])
  rw [hfc (-k), hfc k]
  exact star_fourierCoeff_ofReal _ hcont k

private lemma im_toContinuousMap_eq_zero_of_herm {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) (ha : ∀ k : ℤ, star (a.coeff (-k)) = a.coeff k)
    (x : AddCircle (2 * π)) :
    (CircleSobolev.toContinuousMap (2 * π) hs a x).im = 0 := by
  have hsum := CircleSobolev.hasSum_toContinuousMap (T := 2 * π) hs a
  have hpt : HasSum (fun k : ℤ ↦ fourier (T := 2 * π) k x * a.coeff k)
      (CircleSobolev.toContinuousMap (2 * π) hs a x) := by
    have hev := (ContinuousMap.evalCLM ℂ x).hasSum hsum
    simpa [smul_eq_mul] using hev
  have hconj : HasSum (fun k : ℤ ↦ conjCLM (fourier (T := 2 * π) k x * a.coeff k))
      (conjCLM (CircleSobolev.toContinuousMap (2 * π) hs a x)) := conjCLM.hasSum hpt
  have hreindex : HasSum (fun k : ℤ ↦ fourier (T := 2 * π) k x * a.coeff k)
      (conjCLM (CircleSobolev.toContinuousMap (2 * π) hs a x)) := by
    rw [← (Equiv.neg ℤ).hasSum_iff]
    refine hconj.congr_fun fun k ↦ ?_
    have hf : fourier (T := 2 * π) (-k) x = star (fourier (T := 2 * π) k x) := by
      rw [fourier_neg]; rfl
    change fourier (T := 2 * π) (-k) x * a.coeff (-k) =
      star (fourier (T := 2 * π) k x * a.coeff k)
    rw [star_mul, mul_comm, hf, ← ha k, star_star]
  have heq : conjCLM (CircleSobolev.toContinuousMap (2 * π) hs a x) =
      CircleSobolev.toContinuousMap (2 * π) hs a x := hreindex.unique hpt
  have him : -(CircleSobolev.toContinuousMap (2 * π) hs a x).im =
      (CircleSobolev.toContinuousMap (2 * π) hs a x).im := by
    simpa [conjCLM] using congrArg Complex.im heq
  linarith

/-- If `w : WaveState m` (`m ≥ 2`) has real-valued initial position and velocity on
$\mathbb{R} / 2\pi\mathbb{Z}$, then the classical solution `u(x, t)` and `ut(x, t)` produced by
`waveGroup` remain purely real-valued (`(u x t).im = 0` and `(ut x t).im = 0`) for all
$x \in \mathbb{R} / 2\pi\mathbb{Z}$ and all $t \in \mathbb{R}$. -/
theorem im_waveGroup_eq_zero_of_real {pbar : ℝ} (hp : 0 < pbar)
    {q : AddCircle (2 * π) → ℝ}
    (hq_cont : ContDiff ℝ ∞ fun x : ℝ ↦ (q (x : AddCircle (2 * π)) : ℂ))
    (hq_pos : 0 < meanCoeff q) {m : ℝ} (hm : 2 ≤ m) (w : WaveState m)
    (hw1 : ∀ x : AddCircle (2 * π),
      (CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1) w.1 x).im = 0)
    (hw2 : ∀ x : AddCircle (2 * π),
      (CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m) w.2 x).im = 0)
    (x : AddCircle (2 * π)) (t : ℝ) :
    (CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m + 1)
      (waveGroup pbar q hp hq_pos m t w).1 x).im = 0 ∧
    (CircleSobolev.toContinuousMap (2 * π) (by linarith : 1 / 2 < m)
      (waveGroup pbar q hp hq_pos m t w).2 x).im = 0 := by
  have hw_herm : IsHermitianState m w :=
    ⟨star_coeff_of_im_eq_zero (by linarith) w.1 hw1,
     star_coeff_of_im_eq_zero (by linarith) w.2 hw2⟩
  have hwt_herm := isHermitianState_waveGroup hp hq_cont hq_pos (by linarith : 0 ≤ m) hw_herm t
  exact ⟨im_toContinuousMap_eq_zero_of_herm (by linarith) _ hwt_herm.1 x,
    im_toContinuousMap_eq_zero_of_herm (by linarith) _ hwt_herm.2 x⟩

end WavePdeAndUniqueness

/-! ### 4. Constant-Function-$p$ Consistency and Convergence (`thmconsist_of_const`,
  `thmconv_of_const`) -/

section ConstantPConsistencyAndConvergence

/-- Consistency of order $(2, m - 1)$ on $(0, T]$ for an arbitrary constant periodic function $p$
with positive mean, bandlimited $q$ with $\bar{q} > 0$, $m \ge 4$,
  and $w \in H_p^{m+1} \times H_p^m$. -/
theorem thmconsist_of_const (ωmax : ℕ) {p q : AddCircle (2 * π) → ℝ}
    (hp_const : ∀ x y, p x = p y) (hp_pos : 0 < meanCoeff p)
    (hq_cont : Continuous q) (hq_pos : 0 < meanCoeff q) (hq_bl : IsBandLimited ωmax q)
    {m T : ℝ} (hm : 4 ≤ m) (hT : 0 < T) (w : WaveState m) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ), 0 < dt → dt ≤ T →
      (dt)⁻¹ * cContNorm (meanCoeff p) (meanCoeff q)
        (stateFourierInterp M (by linarith : 1 / 2 < m) 0
            (waveGroup (meanCoeff p) q hp_pos hq_pos m dt w) -
          stateKssStepCont p q (meanCoeff p) (meanCoeff q) M dt
            (by linarith : 1 / 2 < m) 0 w) ≤
        C₁ * (gridStep M) ^ (m - 1) + C₂ * dt ^ 2 := by
  have hp_eq : p = fun _ ↦ p 0 := funext fun x ↦ hp_const x 0
  have hp_mean : meanCoeff p = p 0 := by rw [hp_eq, meanCoeff_const]
  have hp0 : 0 < p 0 := by rw [← hp_mean]; exact hp_pos
  obtain ⟨C₁, C₂, hC₁, hC₂, hcons⟩ := thmconsist ωmax hp0 hq_cont hq_pos hq_bl hm hT w
  refine ⟨C₁, C₂, hC₁, hC₂, fun M _ dt hdt hdtT ↦ ?_⟩
  have h1 := hcons M dt hdt hdtT
  simp_rw [hp_mean]
  rwa [← hp_eq] at h1

/-- Global convergence of order $(2, m - 1)$ on $[0, T]$ for an arbitrary constant periodic
function $p$ with positive mean, continuous bandlimited $q$ with $\bar{q} > 0$, $m \ge 4$,
and initial data $f \in H_p^{m+1} \times H_p^m$. -/
theorem thmconv_of_const (ωmax : ℕ) {p q : AddCircle (2 * π) → ℝ}
    (hp_const : ∀ x y, p x = p y) (hp_pos : 0 < meanCoeff p)
    (hq_cont : Continuous q) (hq_pos : 0 < meanCoeff q) (hq_bl : IsBandLimited ωmax q)
    {m T : ℝ} (hm : 4 ≤ m) (hT : 0 < T) (f : WaveState m) :
    ∃ Cₜ Cₓ : ℝ, 0 ≤ Cₜ ∧ 0 ≤ Cₓ ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ) (n : ℕ),
      0 < dt → (n : ℝ) * dt ≤ T →
        cContNorm (meanCoeff p) (meanCoeff q)
          (toEnergyState (by linarith : 0 ≤ m)
              (waveGroup (meanCoeff p) q hp_pos hq_pos m ((n : ℝ) * dt) f) -
            kssWaveApprox p q (meanCoeff p) (meanCoeff q) M dt
              (by linarith : 1 / 2 < m) 0 n f) ≤
          Cₜ * dt ^ 2 + Cₓ * (gridStep M) ^ (m - 1) := by
  have hp_eq : p = fun _ ↦ p 0 := funext fun x ↦ hp_const x 0
  have hp_mean : meanCoeff p = p 0 := by rw [hp_eq, meanCoeff_const]
  have hp0 : 0 < p 0 := by rw [← hp_mean]; exact hp_pos
  obtain ⟨Cₜ, Cₓ, hCₜ, hCₓ, hconv⟩ := thmconv ωmax hp0 hq_cont hq_pos hq_bl hm hT f
  refine ⟨Cₜ, Cₓ, hCₜ, hCₓ, fun M _ dt n hdt hndt ↦ ?_⟩
  have h1 := hconv M dt n hdt hndt
  simp_rw [hp_mean]
  rwa [← hp_eq] at h1

end ConstantPConsistencyAndConvergence

/-! ### 5. Non-Constant Leading-Coefficient Benchmark Witness (Section 4.2, Eq. `eqnumexpP2`) -/

section VariablePBenchmarkWitness

/-- Benchmark variable leading coefficient
$p_2(x) = 1 - \frac{1}{2}\sin x + \frac{1}{4}\cos 2x$ (Section 4.2, Eq. `eqnumexpP2`). -/
def exampleP2 (x : AddCircle (2 * π)) : ℝ :=
  1 - (1 / 2 : ℝ) * (fourier (T := 2 * π) 1 x).im +
    (1 / 4 : ℝ) * (fourier (T := 2 * π) 2 x).re

private lemma fourier_re_eq_bridge (n : ℤ) (x : AddCircle (2 * π)) :
    ((fourier (T := 2 * π) n x).re : ℂ) =
      (1 / 2 : ℂ) * (fourier (T := 2 * π) n x + fourier (T := 2 * π) (-n) x) := by
  have h1 : fourier (T := 2 * π) (-n) x = starRingEnd ℂ (fourier (T := 2 * π) n x) := by
    rw [fourier_neg]
  rw [h1, Complex.add_conj]; push_cast; ring

private lemma fourier_im_eq_bridge (n : ℤ) (x : AddCircle (2 * π)) :
    ((fourier (T := 2 * π) n x).im : ℂ) =
      (-(1 / 2 : ℂ) * Complex.I) *
        (fourier (T := 2 * π) n x - fourier (T := 2 * π) (-n) x) := by
  have h1 : fourier (T := 2 * π) (-n) x = starRingEnd ℂ (fourier (T := 2 * π) n x) := by
    rw [fourier_neg]
  rw [h1, Complex.sub_conj]
  push_cast
  calc ((fourier (T := 2 * π) n x).im : ℂ)
      = -((Complex.I * Complex.I) * ((fourier (T := 2 * π) n x).im : ℂ)) := by
          rw [Complex.I_mul_I]; ring
    _ = (-(1 / 2 : ℂ) * Complex.I) *
          ((2 : ℂ) * ((fourier (T := 2 * π) n x).im : ℂ) * Complex.I) := by ring

private lemma exampleP2_ofReal_eq :
    (fun x : AddCircle (2 * π) ↦ (exampleP2 x : ℂ)) = fun x ↦
      1 + ((1 / 4 : ℂ) * Complex.I) * (fourier (T := 2 * π) 1 x - fourier (T := 2 * π) (-1) x) +
        (1 / 8 : ℂ) * (fourier (T := 2 * π) 2 x + fourier (T := 2 * π) (-2) x) := by
  ext x; simp only [exampleP2, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul]
  rw [fourier_im_eq_bridge 1 x, fourier_re_eq_bridge 2 x]
  push_cast; ring

private lemma exampleP2_fourierCoeff (k : ℤ) :
    fourierCoeff (fun x : AddCircle (2 * π) ↦ (exampleP2 x : ℂ)) k =
      (if k = 0 then 1 else 0) +
        ((1 / 4 : ℂ) * Complex.I) * ((if k = 1 then 1 else 0) - (if k = -1 then 1 else 0)) +
        (1 / 8 : ℂ) * ((if k = 2 then 1 else 0) + (if k = -2 then 1 else 0)) := by
  rw [exampleP2_ofReal_eq]
  have hint : ∀ f : AddCircle (2 * π) → ℂ, Continuous f →
      MeasureTheory.Integrable f AddCircle.haarAddCircle := fun f hf ↦
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hadd : ∀ {f g : AddCircle (2 * π) → ℂ}, Continuous f → Continuous g →
      fourierCoeff (fun x ↦ f x + g x) k = fourierCoeff f k + fourierCoeff g k :=
    fun hf hg ↦ congr_fun (fourierCoeff.add (hint _ hf) (hint _ hg)) k
  have hsub : ∀ {f g : AddCircle (2 * π) → ℂ}, Continuous f → Continuous g →
      fourierCoeff (fun x ↦ f x - g x) k = fourierCoeff f k - fourierCoeff g k :=
    fun {f g} hf hg ↦ by
      have h : (fun x ↦ f x - g x) = fun x ↦ f x + (-1 : ℂ) * g x := by ext x; simp [sub_eq_add_neg]
      have hcm : fourierCoeff (fun x ↦ (-1 : ℂ) * g x) k = (-1 : ℂ) * fourierCoeff g k :=
        fourierCoeff.const_mul g (-1) k
      have hcg : Continuous fun x ↦ (-1 : ℂ) * g x := continuous_const.mul hg
      rw [h, hadd hf hcg, hcm]; ring
  have hcF : ∀ n : ℤ, Continuous (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) n x : ℂ)) :=
    fun n ↦ (fourier n).continuous
  change fourierCoeff _ k = _
  rw [hadd ?_ ?_, hadd ?_ ?_, fourierCoeff.const_mul _ _ k, fourierCoeff.const_mul _ _ k,
    hsub (hcF 1) (hcF (-1)), hadd (hcF 2) (hcF (-2))]
  · simp only [fourierCoeff_fourier, fourierCoeff_const, Pi.single_apply]
  all_goals exact (by fun_prop)

/-- Non-degenerate joint-hypothesis witness for the variable-coefficient theorems (`lem31`, `lem32`,
`thm33`): the Section 4.2 benchmark leading coefficient `exampleP2` and potential `exampleQ` are
both continuous, strictly positive everywhere, bandlimited with `ωmax = 3`, have mean `1`, and
`exampleP2` has strictly positive fluctuation norm `0 < fluctSupNorm exampleP2`, yielding a
non-vacuous instantiation of `thm33`. -/
theorem variableP_benchmark_witness :
    Continuous exampleP2 ∧ Continuous exampleQ ∧
      meanCoeff exampleP2 = 1 ∧ meanCoeff exampleQ = 1 ∧
      0 < meanCoeff exampleP2 ∧ 0 < meanCoeff exampleQ ∧
      IsBandLimited 3 exampleP2 ∧ IsBandLimited 3 exampleQ ∧
      (∀ x, 0 < exampleP2 x) ∧ (∀ x, 0 < exampleQ x) ∧
      0 < fluctSupNorm exampleP2 ∧
      (∃ Cp Cq : ℝ, 0 ≤ Cp ∧ 0 ≤ Cq ∧ ∀ (M : ℕ) [NeZero M] (dt : ℝ),
        cDiscOpNorm exampleP2 exampleQ (meanCoeff exampleP2) (meanCoeff exampleQ) M dt ≤
          1 + (Cp * fluctSupNorm exampleP2 * (gridSize M : ℝ) +
            Cq * fluctSupNorm exampleQ) * |dt|) := by
  have hcF : ∀ n : ℤ, Continuous (fun x : AddCircle (2 * π) ↦ (fourier (T := 2 * π) n x : ℂ)) :=
    fun n ↦ (fourier n).continuous
  have hp_cont : Continuous exampleP2 :=
    (continuous_const.sub (continuous_const.mul (Complex.continuous_im.comp (hcF 1)))).add
      (continuous_const.mul (Complex.continuous_re.comp (hcF 2)))
  have hmeanP : meanCoeff exampleP2 = 1 := by
    rw [meanCoeff_def, exampleP2_fourierCoeff]; simp
  have hblP : IsBandLimited 3 exampleP2 := by
    rw [isBandLimited_def]; intro k hk; rw [exampleP2_fourierCoeff]
    rcases lt_abs.mp hk with h | h <;>
    · have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      have hm1 : k ≠ -1 := by omega
      have h2 : k ≠ 2 := by omega
      have hm2 : k ≠ -2 := by omega
      simp [h0, h1, hm1, h2, hm2]
  have hp_pos : ∀ x, 0 < exampleP2 x := fun x ↦ by
    have hle : ∀ n : ℤ, |(fourier (T := 2 * π) n x).re| ≤ 1 ∧
        |(fourier (T := 2 * π) n x).im| ≤ 1 := fun n ↦
      ⟨(Complex.abs_re_le_norm _).trans_eq (by simp),
        (Complex.abs_im_le_norm _).trans_eq (by simp)⟩
    have h1 := (abs_le.mp (hle 1).2).2
    have h2 := (abs_le.mp (hle 2).1).1
    dsimp only [exampleP2]; linarith
  have hfp_pos : 0 < fluctSupNorm exampleP2 := by
    have hval : |fluctPart exampleP2 0| = 1 / 4 := by
      simp [fluctPart_apply, exampleP2, hmeanP]
    have hle := abs_fluctPart_le_fluctSupNorm hp_cont 0
    linarith
  have hw := benchmark_witness_satisfies_hypotheses
  have hthm33 := thm33 3 hp_cont hw.2.1 (by linarith) hw.2.2.2.2.2.1 hblP hw.2.2.2.2.2.2.2.1
  exact ⟨hp_cont, hw.2.1, hmeanP, hw.2.2.2.1, by linarith, hw.2.2.2.2.2.1, hblP,
    hw.2.2.2.2.2.2.2.1, hp_pos, hw.2.2.2.2.2.2.2.2.1, hfp_pos, hthm33⟩

end VariablePBenchmarkWitness

end Papers.arxiv_2301_08316
