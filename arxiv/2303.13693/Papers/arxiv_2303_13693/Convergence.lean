module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.Consistency
public import Papers.arxiv_2303_13693.DiscreteStability
public import Papers.arxiv_2303_13693.Stability

import Mathlib.Analysis.PSeries

/-!
# Stability Summary and Discrete / $L^2$ / $L^p$ Convergence

This module formalizes the unified Proposition 2.1 summary and Sections 3.3–3.4 of Martin
Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`):

1. **Unified Proposition 2.1 (, `proposition_2_1_stability`)**:
   packages the Hermitian symmetry and eigenvalue inclusion of $T^N$, the spectrum and closure of
   the numerical range of $A_\Omega$ equal to $[-1, 1]$, the exact continuous and discrete
   resolvent norm estimates `\eqref{E:Res1D}`, and the stability converse via Galerkin convergence.
2. **Section 3.3 — Discrete error convergence**:
   - Error equation `discreteError_system_eq` (`\eqref{E:DErrCons}`):
     $(\lambda\,\mathrm{Id} - T^N) E^N = c^N[u]$.
   - Stability–consistency bound `discreteError_l2_le_infDist_inv_mul_consistencyError`.
   - Theorem 3.3 (, `\eqref{E:DErrCov}`,
     `discreteError_l2_convergence_of_vanish_endpoints`): $\|E^N\|_{\ell^2(\omega^N)} \le
     C N^{1/2 - \alpha}\log N$ for $u \in C^\alpha([a, b])$, $1/2 < \alpha \le 1$,
     $u(a) = u(b) = 0$.
3. **Section 3.4 — Convergence in $L^2(a, b)$ and $L^p(a, b)$**:
   - Piecewise-constant decomposition bound `approxError_l2_sq_le` (Eq. (3.11)).
   - Boundary-layer $\ell^2$ bound `consistencyError_l2_boundary_layer_le` (Eq. (3.12)) using
     $\sum_{j=0}^\infty (2j + 1)^{-4} < \infty$.
   - Theorem 3.4 (, Eq. (3.13), `approxError_l2_convergence`):
     $\|e^N\|_{L^2(a, b)} \le C(N^{-\alpha}\log N + N^{-1/2})$ for general $u \in C^\alpha([a, b])$
     without assuming vanishing at endpoints.
   - Section 3.4 $L^p$ remark (`approxError_eLpNorm_le` for $1 \le p < \infty$, and
     `approxError_eLpNorm_top_le` for $p = \infty$), proving the sharp homogeneous bound
     $C(h^\alpha K + h^{1/p}\|E^N\|_{\ell^p})$.

## Main declarations

- `Papers.arxiv_2303_13693.proposition_2_1_stability`.
- `Papers.arxiv_2303_13693.discreteError_system_eq`,
  `Papers.arxiv_2303_13693.discreteError_l2_le_infDist_inv_mul_consistencyError`,
  `Papers.arxiv_2303_13693.discreteError_l2_convergence_of_vanish_endpoints`.
- `Papers.arxiv_2303_13693.approxError_l2_sq_le`,
  `Papers.arxiv_2303_13693.consistencyError_l2_boundary_layer_le`,
  `Papers.arxiv_2303_13693.approxError_l2_convergence`,
  `Papers.arxiv_2303_13693.approxError_eLpNorm_le`,
  `Papers.arxiv_2303_13693.approxError_eLpNorm_top_le`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`):
  - Section 2.1, Proposition 2.1 (, Eq. `\eqref{E:Res1D}`):
    `proposition_2_1_stability`.
  - Section 3.3 (, Eq. `\eqref{E:DErrCons}`, Theorem 3.3 ,
    Eq. `\eqref{E:DErrCov}`): `discreteError_system_eq`,
    `discreteError_l2_le_infDist_inv_mul_consistencyError`,
    `discreteError_l2_convergence_of_vanish_endpoints`.
  - Section 3.4 (, Theorem 3.4 , Eq. (3.11)–(3.13),
    $L^p$ remark): `approxError_l2_sq_le`, `consistencyError_l2_boundary_layer_le`,
    `approxError_l2_convergence`, `approxError_eLpNorm_le`, `approxError_eLpNorm_top_le`.

## Formalization Notes

- In Section 3.4 (line 628 of `Conv1D-v2.tex`), the $L^p$ remark prints `‖u‖_{C^\alpha}^2` inside
  a linear $L^p$-norm bound; `approxError_eLpNorm_le` and `approxError_eLpNorm_top_le` state the
  homogeneous linear factor `K` matching $h^\alpha \|u\|_{C^\alpha} + h^{1/p} \|E^N\|_{\ell^p}$.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

private def finLpVec {M : ℕ} (v : Fin M → ℂ) : l2Fin M :=
  ⟨v, Memℓp.all v⟩

@[simp]
private lemma finLpVec_apply {M : ℕ} (v : Fin M → ℂ) (j : Fin M) :
    finLpVec v j = v j :=
  rfl

private lemma finLpVec_norm_sq {M : ℕ} (v : Fin M → ℂ) :
    ‖finLpVec v‖ ^ 2 = ∑ j : Fin M, ‖v j‖ ^ 2 := by
  have h0 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (finLpVec v)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, tsum_fintype] at h0
  simpa [finLpVec_apply] using h0

/-! ### 1. Unified Proposition 2.1 -/

/-- **Proposition 2.1** (, `\eqref{E:Res1D}`):
1. For every $M$, $T^N$ is Hermitian with eigenvalues in $[-1, 1]$.
2. For $a < b$, both the spectrum and closure of the numerical range of $A_\Omega$ equal $[-1, 1]$.
3. For $\lambda \notin [-1, 1]$, `‖(λ Id - T^N)⁻¹‖ ≤ dist(λ, [-1, 1])⁻¹ = ‖(λ Id - A_Ω)⁻¹‖`.
4. Conversely, for a fixed grid origin $a_0 \in (a, b)$, uniform $\ell^2$ resolvent boundedness
   implies $\lambda \notin [-1, 1]$ and $C_S^{-1} \le \mathrm{dist}(\lambda, [-1, 1])$. -/
theorem proposition_2_1_stability {a b : ℝ} (hab : a < b) :
    (∀ M : ℕ, (discreteHilbertMatrix M).IsHermitian ∧
      ∀ i : Fin M, (isHermitian_discreteHilbertMatrix M).eigenvalues i ∈ Icc (-1 : ℝ) 1) ∧
    (spectrum ℂ (finiteHilbertOp a b) = unitRealIntervalℂ ∧
      closure (finiteHilbertOp a b).numericalRange = unitRealIntervalℂ) ∧
    (∀ lam : ℂ, lam ∉ unitRealIntervalℂ →
      (∀ M : ℕ, ∃ hunitM : IsUnit (lam • (1 : l2Fin M →L[ℂ] l2Fin M) - discreteHilbertOp M),
        ‖(hunitM.unit.inv : l2Fin M →L[ℂ] l2Fin M)‖ ≤
          (Metric.infDist lam unitRealIntervalℂ)⁻¹) ∧
      ∃ hunitA : IsUnit (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b),
        ‖(hunitA.unit.inv : L2Interval a b →L[ℂ] L2Interval a b)‖ =
          (Metric.infDist lam unitRealIntervalℂ)⁻¹) ∧
    (∀ (a0 : ℝ), a0 ∈ Ioo a b → ∀ (lam : ℂ) (N₀ : ℕ) {C_S : ℝ}, 0 ≤ C_S →
      (∀ N ≥ N₀, ∃ hunit :
        IsUnit (lam • (1 : l2Sub (gridIndexSet a b a0 N) →L[ℂ] l2Sub (gridIndexSet a b a0 N)) -
          discreteHilbertSubOp (gridIndexSet a b a0 N)),
        ‖(hunit.unit.inv : l2Sub (gridIndexSet a b a0 N) →L[ℂ] _)‖ ≤ C_S) →
      lam ∉ unitRealIntervalℂ ∧ C_S⁻¹ ≤ Metric.infDist lam unitRealIntervalℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M
    exact ⟨isHermitian_discreteHilbertMatrix M,
      fun i ↦ eigenvalues_discreteHilbertMatrix_mem_Icc M i⟩
  · exact ⟨spectrum_finiteHilbertOp hab, closure_numericalRange_finiteHilbertOp hab⟩
  · intro lam hlam
    refine ⟨fun M ↦ ⟨isUnit_sub_discreteHilbertOp M hlam,
      norm_resolvent_discreteHilbertOp_le M hlam⟩, ?_⟩
    have hlam' : lam ∉ closure unitRealIntervalℂ := by
      rwa [isClosed_unitRealIntervalℂ.closure_eq]
    exact ⟨isUnit_sub_of_numericalRange_subset (numericalRange_finiteHilbertOp_subset a b) hlam',
      norm_resolvent_finiteHilbertOp_eq hab hlam⟩
  · intro a0 ha0 lam N₀ C_S hCS hstab
    exact notMem_unitRealInterval_and_inv_bound_of_uniform_resolvent_bound ha0 lam N₀ hCS hstab

/-! ### 2. Section 3.3: Discrete Error Equation and Theorem 3.3 -/

/-- **Error equation \eqref{E:DErrCons}**: if $u$ satisfies $(\lambda I - A_\Omega) u = f$ at all
midpoint nodes $x_m^N$ and $U$ solves the discrete system \eqref{E:DDA1D} with right-hand side
$f(x_m^N)$, then $(\lambda \mathrm{Id} - T^N) E^N = c^N[u]$ for $E_j^N = u(x_j^N) - U_j$. -/
theorem discreteError_system_eq {a b : ℝ} {N M : ℕ} (hN : 1 ≤ N) (lam : ℂ)
    {u f : ℝ → ℂ} {U : Fin M → ℂ}
    (hcont : ∀ j : Fin M, lam * u (midpointNode a N j) -
      finiteHilbertApply a b u (midpointNode a N j) = f (midpointNode a N j))
    (hdisc : ∀ j : Fin M, lam * U j -
      (discreteHilbertMatrix M).mulVec U j = f (midpointNode a N j)) :
    ∀ j : Fin M,
      lam * discreteError a N M u U j -
        (discreteHilbertMatrix M).mulVec (discreteError a N M u U) j =
      consistencyError a b N M u j := by
  intro j
  have hlin : (discreteHilbertMatrix M).mulVec (discreteError a N M u U) j =
      (discreteHilbertMatrix M).mulVec (gridRestrict a N M u) j -
        (discreteHilbertMatrix M).mulVec U j := by
    simp only [Matrix.mulVec, dotProduct, discreteError_def, gridRestrict_def, mul_sub]
    rw [Finset.sum_sub_distrib]
  rw [hlin, discreteError_def, consistencyError_eq_finiteHilbertApply_sub_mulVec a b hN u j]
  have hc := hcont j
  have hd := hdisc j
  linear_combination hc - hd

private lemma discreteError_system_eq_inner {a b : ℝ} {N M : ℕ} (hN : 1 ≤ N) (lam : ℂ)
    {u f : ℝ → ℂ} {U : Fin M → ℂ}
    (hcont : ∀ j : Fin M, lam * u (midpointNode a N j) -
      finiteHilbertApply a b u (midpointNode a N j) = f (midpointNode a N j))
    (hdisc : ∀ j : Fin M, lam * U j -
      (discreteHilbertMatrix M).mulVec U j = f (midpointNode a N j)) :
    (lam • (1 : l2Fin M →L[ℂ] l2Fin M) - discreteHilbertOp M)
      (finLpVec (discreteError a N M u U)) = finLpVec (consistencyError a b N M u) := by
  ext j
  simp only [sub_apply, smul_apply, ContinuousLinearMap.one_def, id_apply, lp.coeFn_sub,
    lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, finLpVec_apply,
    discreteHilbertOp_apply]
  have hlin : (discreteHilbertMatrix M).mulVec (discreteError a N M u U) j =
      ∑ n : Fin M, discreteHilbertMatrix M j n * discreteError a N M u U n := rfl
  rw [← hlin]
  exact discreteError_system_eq hN lam hcont hdisc j

/-- Stability–consistency estimate in $\ell^2(\omega^N)$: for $\lambda \notin [-1, 1]$,
$\|E^N\|_{\ell^2} \le \mathrm{dist}(\lambda, [-1, 1])^{-1} \|c^N[u]\|_{\ell^2}$. -/
theorem discreteError_l2_le_infDist_inv_mul_consistencyError {a b : ℝ} {N M : ℕ} (hN : 1 ≤ N)
    {lam : ℂ} (hlam : lam ∉ unitRealIntervalℂ) {u f : ℝ → ℂ} {U : Fin M → ℂ}
    (hcont : ∀ j : Fin M, lam * u (midpointNode a N j) -
      finiteHilbertApply a b u (midpointNode a N j) = f (midpointNode a N j))
    (hdisc : ∀ j : Fin M, lam * U j -
      (discreteHilbertMatrix M).mulVec U j = f (midpointNode a N j)) :
    Real.sqrt (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2) ≤
      (Metric.infDist lam unitRealIntervalℂ)⁻¹ *
        Real.sqrt (∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2) := by
  set hunit := isUnit_sub_discreteHilbertOp M hlam
  set E_lp : l2Fin M := finLpVec (discreteError a N M u U)
  set c_lp : l2Fin M := finLpVec (consistencyError a b N M u)
  have hsys := discreteError_system_eq_inner (b := b) hN lam hcont hdisc
  have hinv : E_lp = (hunit.unit.inv : l2Fin M →L[ℂ] l2Fin M) c_lp := by
    have h1 := congrArg (fun x ↦ (hunit.unit.inv : l2Fin M →L[ℂ] l2Fin M) x) hsys
    have h2 : (hunit.unit.inv : l2Fin M →L[ℂ] l2Fin M)
        ((lam • (1 : l2Fin M →L[ℂ] l2Fin M) - discreteHilbertOp M) E_lp) = E_lp :=
      DFunLike.congr_fun hunit.unit.inv_val E_lp
    simpa [E_lp, c_lp] using h2.symm.trans h1
  have hnorm_E : ‖E_lp‖ = Real.sqrt (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2) := by
    rw [← finLpVec_norm_sq (discreteError a N M u U), Real.sqrt_sq (norm_nonneg _)]
  have hnorm_c : ‖c_lp‖ = Real.sqrt (∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2) := by
    rw [← finLpVec_norm_sq (consistencyError a b N M u), Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm_E, ← hnorm_c, hinv]
  calc ‖(hunit.unit.inv : l2Fin M →L[ℂ] l2Fin M) c_lp‖
      ≤ ‖(hunit.unit.inv : l2Fin M →L[ℂ] l2Fin M)‖ * ‖c_lp‖ := le_opNorm _ _
    _ ≤ (Metric.infDist lam unitRealIntervalℂ)⁻¹ * ‖c_lp‖ :=
        mul_le_mul_of_nonneg_right (norm_resolvent_discreteHilbertOp_le M hlam) (norm_nonneg _)

/-- **Theorem 3.3** (, `\eqref{E:DErrCov}`):
Assume $\lambda \notin [-1, 1]$ and $a < b$. If $u \in C^\alpha([a, b])$ with
$\frac{1}{2} < \alpha \le 1$ and $u(a) = u(b) = 0$, then there exists $C > 0$ (depending only on
$a, b, \alpha, \lambda, K$) such that for all midpoint-aligned meshes with $N \ge 2$, any
solution pair $(u, U^N)$ satisfies
$$\|E^N\|_{\ell^2(\omega^N)} \le C\,N^{1/2 - \alpha}\log N.$$ -/
theorem discreteError_l2_convergence_of_vanish_endpoints {a b : ℝ} {K α : ℝ≥0} (hab : a < b)
    (hα_half : (1 / 2 : ℝ) < α) (hα1 : α ≤ 1) {lam : ℂ} (hlam : lam ∉ unitRealIntervalℂ)
    {u : ℝ → ℂ} (hu : HolderOnWith K α u (Icc a b)) (hua : u a = 0) (hub : u b = 0) :
    ∃ C > 0, ∀ {N M : ℕ}, MidpointMesh a b N M → 2 ≤ N →
      ∀ {f : ℝ → ℂ} {U : Fin M → ℂ},
        (∀ j : Fin M, lam * u (midpointNode a N j) -
          finiteHilbertApply a b u (midpointNode a N j) = f (midpointNode a N j)) →
        (∀ j : Fin M, lam * U j -
          (discreteHilbertMatrix M).mulVec U j = f (midpointNode a N j)) →
        Real.sqrt (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2) ≤
          C * ((N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ)) := by
  have hα0 : (0 : ℝ≥0) < α := by exact_mod_cast lt_trans (by norm_num) hα_half
  obtain ⟨C₀, hC₀_pos, hcons⟩ := norm_consistencyError_le_of_vanish_endpoints hab hα0 hα1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hSne : unitRealIntervalℂ.Nonempty := nonempty_unitRealIntervalℂ
  have hdist_pos : 0 < Metric.infDist lam unitRealIntervalℂ :=
    (isClosed_unitRealIntervalℂ.notMem_iff_infDist_pos hSne).mp hlam
  set C : ℝ := (Metric.infDist lam unitRealIntervalℂ)⁻¹ *
    (Real.sqrt (b - a) * C₀ * ((K : ℝ) + 1))
  have hC_pos : 0 < C := by
    refine mul_pos (inv_pos.mpr hdist_pos) ?_
    exact mul_pos (mul_pos (Real.sqrt_pos.mpr hba) hC₀_pos) (by positivity)
  refine ⟨C, hC_pos, ?_⟩
  intro N M hmesh hN2 f U hcont hdisc
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hh_pos : 0 < meshWidth N := meshWidth_pos hN1
  have hstab := discreteError_l2_le_infDist_inv_mul_consistencyError (b := b) hN1 hlam hcont hdisc
  have hM_eq : (M : ℝ) = (b - a) * (N : ℝ) := by
    have hba_eq : b - a = (M : ℝ) * meshWidth N := hmesh.2.2.2
    rw [meshWidth_def] at hba_eq
    have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
    calc (M : ℝ) = (M : ℝ) * (1 / (N : ℝ)) * (N : ℝ) := by field_simp [hN0]
      _ = (b - a) * (N : ℝ) := by rw [← hba_eq]
  have habs_log : |Real.log (meshWidth N)| = Real.log (N : ℝ) := by
    rw [meshWidth_def, one_div, Real.log_inv, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hrpow_h : (meshWidth N) ^ (α : ℝ) = (N : ℝ) ^ (-(α : ℝ)) := by
    rw [meshWidth_def, one_div, Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
  have hpt : ∀ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2 ≤
      (C₀ * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ))) ^ 2 := by
    intro j
    have hcj := hcons hmesh hN2 hu hua hub j
    rw [hrpow_h, habs_log] at hcj
    exact pow_le_pow_left₀ (norm_nonneg _) hcj 2
  have hsum_c : ∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2 ≤
      (b - a) * (N : ℝ) * (C₀ * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ))) ^ 2 := by
    calc ∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2
        ≤ ∑ _j : Fin M, (C₀ * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = (M : ℝ) * (C₀ * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ))) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (b - a) * (N : ℝ) * (C₀ * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ))) ^ 2 := by
          rw [hM_eq]
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hB_nn : 0 ≤ C₀ * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ)) := by positivity
  have hsqrt_c : Real.sqrt (∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2) ≤
      Real.sqrt (b - a) * C₀ * (K : ℝ) * ((N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ)) := by
    have hrhs_eq : (b - a) * (N : ℝ) *
        (C₀ * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ))) ^ 2 =
        (Real.sqrt (b - a) * C₀ * (K : ℝ) *
          ((N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ))) ^ 2 := by
      have hN_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      have hN_split : (N : ℝ) ^ ((1 / 2 : ℝ) - α) =
          (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(α : ℝ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hN_pos]
      simp only [hN_split, mul_pow, Real.sq_sqrt hba.le, hN_sq]
      ring
    rw [hrhs_eq] at hsum_c
    calc Real.sqrt (∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2)
        ≤ Real.sqrt ((Real.sqrt (b - a) * C₀ * (K : ℝ) *
            ((N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ))) ^ 2) := Real.sqrt_le_sqrt hsum_c
      _ = Real.sqrt (b - a) * C₀ * (K : ℝ) * ((N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ)) :=
          Real.sqrt_sq (by positivity)
  have hK_le : (K : ℝ) ≤ (K : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
  calc Real.sqrt (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2)
      ≤ (Metric.infDist lam unitRealIntervalℂ)⁻¹ *
          Real.sqrt (∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2) := hstab
    _ ≤ (Metric.infDist lam unitRealIntervalℂ)⁻¹ *
          (Real.sqrt (b - a) * C₀ * (K : ℝ) *
            ((N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsqrt_c (inv_nonneg.mpr Metric.infDist_nonneg)
    _ ≤ (Metric.infDist lam unitRealIntervalℂ)⁻¹ *
          (Real.sqrt (b - a) * C₀ * ((K : ℝ) + 1) *
            ((N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ))) := by
        have : 0 ≤ (Metric.infDist lam unitRealIntervalℂ)⁻¹ :=
          inv_nonneg.mpr Metric.infDist_nonneg
        have : 0 ≤ (N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ) := by positivity
        gcongr
    _ = C * ((N : ℝ) ^ ((1 / 2 : ℝ) - α) * Real.log (N : ℝ)) := by simp only [C]; ring

/-! ### 3. Section 3.4: Convergence in $L^2(a, b)$ and $L^p(a, b)$ -/

private lemma panel_open_subset_Ioo {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M)
    (j : Fin M) :
    Ioo (panelLeft a N j) (panelRight a N j) ⊆ Ioo a b := by
  intro x hx
  have hsub := panel_Icc_subset_Icc hmesh j
  rcases hmesh with ⟨_, hN, _, hba⟩
  have hh := meshWidth_pos hN
  refine ⟨lt_of_le_of_lt (hsub (left_mem_Icc.mpr ?_)).1 hx.1,
    lt_of_lt_of_le hx.2 (hsub (right_mem_Icc.mpr ?_)).2⟩
  · rw [panelLeft_def, panelRight_def]; linarith
  · rw [panelLeft_def, panelRight_def]; linarith

private lemma ae_eq_piecewiseConstApprox_on_panel {a : ℝ} {N M : ℕ} (hN : 1 ≤ N)
    (U : Fin M → ℂ) (j : Fin M) :
    ∀ x ∈ Ioo (panelLeft a N j) (panelRight a N j),
      piecewiseConstApprox a N U x = U j := by
  intro x hx
  rw [piecewiseConstApprox_def, Finset.sum_eq_single j]
  · have hmem : x ∈ midpointPanel a N j := by
      rw [midpointPanel_def, mem_Icc]
      rw [panelLeft_def, panelRight_def, mem_Ioo] at hx
      exact ⟨hx.1.le, hx.2.le⟩
    simp [panelIndicator_def, hmem]
  · intro k _ hkj
    have hnot : x ∉ midpointPanel a N k := by
      rw [midpointPanel_def, mem_Icc]
      rw [panelLeft_def, panelRight_def, mem_Ioo] at hx
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have hle := panel_le_of_lt a hN hlt
        rw [panelLeft_def, panelRight_def] at hle
        intro ⟨_, hxk⟩
        linarith
      · have hle := panel_le_of_lt a hN hgt
        rw [panelLeft_def, panelRight_def] at hle
        intro ⟨hxk, _⟩
        linarith
    simp [panelIndicator_def, hnot]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma ae_mem_iUnion_open_panels {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M) :
    (⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j)) =ᵐ[volume] Ioo a b := by
  have hsub_union : (⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j)) ⊆ Ioo a b :=
    iUnion_subset fun j ↦ panel_open_subset_Ioo hmesh j
  have hdiff_null :
      volume (Ioo a b \ ⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j)) = 0 := by
    have hsub_fin : Ioo a b \ ⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j) ⊆
        (Finset.range (M + 1)).image (fun k : ℕ ↦ a + (k : ℝ) * meshWidth N) := by
      intro x ⟨hx_ioo, hx_not⟩
      have hM1 : 1 ≤ M := hmesh.2.2.1
      have hba : b - a = (M : ℝ) * meshWidth N := hmesh.2.2.2
      have hmem_uni : ¬ ∃ j : Fin M, x ∈ Ioo (panelLeft a N j) (panelRight a N j) := by
        simpa [mem_iUnion] using hx_not
      let S := (Finset.univ : Finset (Fin M)).filter (fun j ↦ x ≤ panelRight a N j)
      have hS_ne : S.Nonempty := by
        refine ⟨⟨M - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [panelRight_eq, Nat.cast_sub hM1, Nat.cast_one]
        have : ((M : ℝ) - 1 + 1) * meshWidth N = b - a := by linarith
        linarith [hx_ioo.2]
      obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := S.exists_min_image (fun j : Fin M ↦ (j : ℕ)) hS_ne
      have hx_le_R : x ≤ panelRight a N j₀ := (Finset.mem_filter.mp hj₀_mem).2
      have hL_le_x : panelLeft a N j₀ ≤ x := by
        by_cases hj0 : (j₀ : ℕ) = 0
        · rw [panelLeft_eq, hj0, Nat.cast_zero, zero_mul, add_zero]
          exact hx_ioo.1.le
        · have hj1_lt : (j₀ : ℕ) - 1 < M := by omega
          let j1 : Fin M := ⟨(j₀ : ℕ) - 1, hj1_lt⟩
          have hj1_not : j1 ∉ S := fun hm ↦ by
            have hle := hj₀_min j1 hm
            change (j₀ : ℕ) ≤ (j₀ : ℕ) - 1 at hle
            omega
          rw [Finset.mem_filter, not_and, not_le] at hj1_not
          have hgt := hj1_not (Finset.mem_univ _)
          have hR_eq_L : panelRight a N j1 = panelLeft a N j₀ := by
            rw [panelRight_eq, panelLeft_eq]
            have : (j1 : ℝ) + 1 = (j₀ : ℝ) := by
              change ((j₀ : ℕ) - 1 : ℕ) + 1 = (j₀ : ℝ)
              rw [Nat.cast_sub (by omega), Nat.cast_one]
              ring
            rw [this]
          linarith
      have hnot_ioo : ¬ (panelLeft a N j₀ < x ∧ x < panelRight a N j₀) := by
        intro hmem; exact hmem_uni ⟨j₀, hmem⟩
      rw [Finset.coe_image, Finset.coe_range, Set.mem_image]
      rcases eq_or_lt_of_le hL_le_x with hL_eq | hL_lt
      · refine ⟨(j₀ : ℕ), mem_Iio.mpr (by omega), ?_⟩
        rw [panelLeft_eq] at hL_eq
        exact hL_eq
      · have hR_eq : x = panelRight a N j₀ :=
          le_antisymm hx_le_R (not_lt.mp fun h ↦ hnot_ioo ⟨hL_lt, h⟩)
        refine ⟨(j₀ : ℕ) + 1, mem_Iio.mpr (by omega), ?_⟩
        rw [panelRight_eq] at hR_eq
        push_cast
        exact hR_eq.symm
    exact measure_mono_null hsub_fin ((Finset.finite_toSet _).measure_zero volume)
  exact ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr hsub_union ▸ subset_rfl) measure_empty,
    hdiff_null⟩

private lemma ae_mem_panels_of_mesh {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M) :
    ∀ᵐ x ∂(volume.restrict (Ioo a b)),
      x ∈ ⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j) := by
  have hunion := ae_mem_iUnion_open_panels hmesh
  have hsub : volume (Ioo a b ∩ (⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j))ᶜ) = 0 :=
    (ae_eq_set.mp hunion).2
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  have hset : {x : ℝ | ¬ (x ∈ Ioo a b →
      x ∈ ⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j))} =
      Ioo a b ∩ (⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j))ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, not_imp, mem_inter_iff, mem_compl_iff]
  rwa [hset]

private lemma setIntegral_Ioo_eq_sum_panels {a b : ℝ} {N M : ℕ} (hmesh : MidpointMesh a b N M)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) :
    (∫ x in Ioo a b, g x) =
      ∑ j : Fin M, ∫ x in Ioo (panelLeft a N j) (panelRight a N j), g x := by
  have hsub_union : (⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j)) ⊆ Ioo a b :=
    iUnion_subset fun j ↦ panel_open_subset_Ioo hmesh j
  have hae_set : (⋃ j : Fin M, Ioo (panelLeft a N j) (panelRight a N j)) =ᵐ[volume] Ioo a b :=
    ae_mem_iUnion_open_panels hmesh
  have hdisj : Pairwise fun i j : Fin M ↦
      Disjoint (Ioo (panelLeft a N i) (panelRight a N i))
        (Ioo (panelLeft a N j) (panelRight a N j)) := by
    intro i j hij
    rw [Set.disjoint_iff_forall_ne]
    intro x hx y hy rfl
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle := panel_le_of_lt a hmesh.2.1 hlt
      linarith [hx.2, hy.1]
    · have hle := panel_le_of_lt a hmesh.2.1 hgt
      linarith [hx.1, hy.2]
  rw [← setIntegral_congr_set hae_set,
    integral_iUnion (fun _ ↦ measurableSet_Ioo) hdisj (hg.mono_set hsub_union), tsum_fintype]

private lemma holder_panel_diff_sq_le {a b : ℝ} {K α : ℝ≥0} (hα0 : 0 < α)
    {N M : ℕ} (hmesh : MidpointMesh a b N M) {u : ℝ → ℂ} (hu : HolderOnWith K α u (Icc a b))
    (U : Fin M → ℂ) (j : Fin M) {x : ℝ}
    (hx : x ∈ Ioo (panelLeft a N j) (panelRight a N j)) :
    ‖u x - U j‖ ^ 2 ≤
      2 * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) + 2 * ‖discreteError a N M u U j‖ ^ 2 := by
  have hh_pos : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  have hxj : midpointNode a N j ∈ Icc a b := Ioo_subset_Icc_self (midpointNode_mem_Ioo hmesh j)
  have hpanel_ioo_icc : Ioo (panelLeft a N j) (panelRight a N j) ⊆ Icc a b :=
    Ioo_subset_Icc_self.trans (panel_Icc_subset_Icc hmesh j)
  have hdist_u : ‖u x - u (midpointNode a N j)‖ ≤
      (K : ℝ) * |x - midpointNode a N j| ^ (α : ℝ) := by
    simpa [Real.dist_eq, Complex.dist_eq] using hu.dist_le (hpanel_ioo_icc hx) hxj
  have habs_le : |x - midpointNode a N j| ≤ meshWidth N := by
    rw [panelLeft_def, panelRight_def, mem_Ioo] at hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrpow_le : |x - midpointNode a N j| ^ (α : ℝ) ≤ (meshWidth N) ^ (α : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) habs_le hα0.le
  have h1 : ‖u x - u (midpointNode a N j)‖ ≤ (K : ℝ) * (meshWidth N) ^ (α : ℝ) :=
    hdist_u.trans (mul_le_mul_of_nonneg_left hrpow_le K.coe_nonneg)
  have htri : ‖u x - U j‖ ≤ ‖u x - u (midpointNode a N j)‖ + ‖discreteError a N M u U j‖ := by
    rw [discreteError_def]
    have heq : u x - U j = (u x - u (midpointNode a N j)) + (u (midpointNode a N j) - U j) := by
      ring
    rw [heq]
    exact norm_add_le _ _
  have hsq1 : ‖u x - u (midpointNode a N j)‖ ^ 2 ≤
      ((K : ℝ) * (meshWidth N) ^ (α : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : ((K : ℝ) * (meshWidth N) ^ (α : ℝ)) ^ 2 =
      (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (meshWidth N ^ (α : ℝ)) 2,
      ← Real.rpow_mul hh_pos.le, Nat.cast_ofNat, mul_comm (α : ℝ) 2]
  have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u x - u (midpointNode a N j)‖ - ‖discreteError a N M u U j‖)]

/-- **Eq. (3.11) of Section 3.4**:
$$\|e^N\|_{L^2(a, b)}^2 \le 2(b - a) h^{2\alpha} K^2 + 2 h \|E^N\|_{\ell^2(\omega^N)}^2$$
for $u \in C^\alpha([a, b])$ ($0 < \alpha \le 1$) and $N \ge 1$ on a midpoint-aligned mesh. -/
theorem approxError_l2_sq_le {a b : ℝ} {K α : ℝ≥0} (hα0 : 0 < α) (_hα1 : α ≤ 1)
    {N M : ℕ} (hmesh : MidpointMesh a b N M) {u : ℝ → ℂ} (hu : HolderOnWith K α u (Icc a b))
    (U : Fin M → ℂ) :
    ∫ x in Ioo a b, ‖approxError a N M u U x‖ ^ 2 ≤
      2 * (b - a) * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) +
        2 * meshWidth N * ∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2 := by
  have hN1 : 1 ≤ N := hmesh.2.1
  have hh_pos : 0 < meshWidth N := meshWidth_pos hN1
  have hcont_u : ContinuousOn u (Icc a b) := hu.continuousOn hα0
  have hint_u_sq : IntegrableOn (fun x : ℝ ↦ ‖u x‖ ^ 2) (Ioo a b) volume :=
    ((hcont_u.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hmeas_pc :
      AEStronglyMeasurable (piecewiseConstApprox a N U) (volume.restrict (Ioo a b)) := by
    change AEStronglyMeasurable (fun x ↦ ∑ j : Fin M, U j * panelIndicator a N j x)
      (volume.restrict (Ioo a b))
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin M)) fun j _ ↦ ?_
    refine AEStronglyMeasurable.const_mul ?_ (U j)
    change AEStronglyMeasurable (fun x : ℝ ↦ (midpointPanel a N j).indicator (fun _ ↦ (1 : ℂ)) x)
      (volume.restrict (Ioo a b))
    exact AEStronglyMeasurable.indicator aestronglyMeasurable_const measurableSet_Icc
  have hpc_bdd : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
      ‖piecewiseConstApprox a N U x‖ ≤ ∑ j : Fin M, ‖U j‖ := by
    refine Eventually.of_forall fun x ↦ ?_
    rw [piecewiseConstApprox_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, panelIndicator_def]
    by_cases hm : x ∈ midpointPanel a N j
    · simp [hm]
    · simp [hm]
  have hint_pc_sq :
      IntegrableOn (fun x : ℝ ↦ ‖piecewiseConstApprox a N U x‖ ^ 2) (Ioo a b) volume := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (∑ j : Fin M, ‖U j‖) ^ 2) (Ioo a b) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst_int.mono' (hmeas_pc.norm.pow 2) ?_
    filter_upwards [hpc_bdd] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hint_err_sq : IntegrableOn (fun x : ℝ ↦ ‖approxError a N M u U x‖ ^ 2) (Ioo a b) volume := by
    have hmeas_err : AEStronglyMeasurable (approxError a N M u U) (volume.restrict (Ioo a b)) :=
      ((hcont_u.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).sub hmeas_pc
    have hdom : IntegrableOn (fun x : ℝ ↦ 2 * ‖u x‖ ^ 2 + 2 * ‖piecewiseConstApprox a N U x‖ ^ 2)
        (Ioo a b) volume := (hint_u_sq.const_mul 2).add (hint_pc_sq.const_mul 2)
    refine hdom.mono' (hmeas_err.norm.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _), approxError_def]
    have htri : ‖u x - piecewiseConstApprox a N U x‖ ≤
        ‖u x‖ + ‖piecewiseConstApprox a N U x‖ := norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖u x‖ - ‖piecewiseConstApprox a N U x‖)]
  rw [setIntegral_Ioo_eq_sum_panels hmesh hint_err_sq]
  have hpanel_bound : ∀ j : Fin M,
      ∫ x in Ioo (panelLeft a N j) (panelRight a N j), ‖approxError a N M u U x‖ ^ 2 ≤
        2 * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ) + 1) +
          2 * meshWidth N * ‖discreteError a N M u U j‖ ^ 2 := by
    intro j
    have hsub := panel_Icc_subset_Icc hmesh j
    have hpanel_ioo_icc : Ioo (panelLeft a N j) (panelRight a N j) ⊆ Icc a b :=
      Ioo_subset_Icc_self.trans hsub
    have hcongr : (∫ x in Ioo (panelLeft a N j) (panelRight a N j), ‖approxError a N M u U x‖ ^ 2) =
        ∫ x in Ioo (panelLeft a N j) (panelRight a N j), ‖u x - U j‖ ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [approxError_def, ae_eq_piecewiseConstApprox_on_panel hN1 U j x hx]
    rw [hcongr]
    have hconst_int : IntegrableOn
        (fun _ : ℝ ↦ 2 * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) +
          2 * ‖discreteError a N M u U j‖ ^ 2)
        (Ioo (panelLeft a N j) (panelRight a N j)) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hmeas_diff : AEStronglyMeasurable (fun x : ℝ ↦ ‖u x - U j‖ ^ 2)
        (volume.restrict (Ioo (panelLeft a N j) (panelRight a N j))) :=
      (((hcont_u.mono hpanel_ioo_icc).sub continuousOn_const).aestronglyMeasurable
        measurableSet_Ioo).norm.pow 2
    have hint_diff : IntegrableOn (fun x : ℝ ↦ ‖u x - U j‖ ^ 2)
        (Ioo (panelLeft a N j) (panelRight a N j)) volume := by
      refine hconst_int.mono' hmeas_diff ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact holder_panel_diff_sq_le hα0 hmesh hu U j hx
    have hmono : ∫ x in Ioo (panelLeft a N j) (panelRight a N j), ‖u x - U j‖ ^ 2 ≤
        ∫ _x in Ioo (panelLeft a N j) (panelRight a N j),
          (2 * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) +
            2 * ‖discreteError a N M u U j‖ ^ 2) :=
      setIntegral_mono_on hint_diff hconst_int measurableSet_Ioo fun x hx ↦
        holder_panel_diff_sq_le hα0 hmesh hu U j hx
    have hconst_eval : ∫ _x in Ioo (panelLeft a N j) (panelRight a N j),
          (2 * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) +
            2 * ‖discreteError a N M u U j‖ ^ 2) =
        2 * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ) + 1) +
          2 * meshWidth N * ‖discreteError a N M u U j‖ ^ 2 := by
      have hle : panelLeft a N j ≤ panelRight a N j := panelLeft_le_panelRight a hN1 j
      rw [setIntegral_const, Real.volume_real_Ioo_of_le hle, panelRight_sub_panelLeft,
        smul_eq_mul, Real.rpow_add hh_pos, Real.rpow_one]
      ring
    exact hmono.trans_eq hconst_eval
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpanel_bound j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum_le
  have hMh_eq : (M : ℝ) * (meshWidth N) ^ (2 * (α : ℝ) + 1) =
      (b - a) * (meshWidth N) ^ (2 * (α : ℝ)) := by
    rw [Real.rpow_add hh_pos, Real.rpow_one, mul_comm ((meshWidth N) ^ (2 * (α : ℝ))),
      ← mul_assoc, ← hmesh.2.2.2]
  calc ∑ j : Fin M, ∫ x in Ioo (panelLeft a N j) (panelRight a N j), ‖approxError a N M u U x‖ ^ 2
      ≤ (M : ℝ) * (2 * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ) + 1)) +
          2 * meshWidth N * ∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2 := hsum_le
    _ = 2 * ((M : ℝ) * (meshWidth N) ^ (2 * (α : ℝ) + 1)) * (K : ℝ) ^ 2 +
          2 * meshWidth N * ∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2 := by ring
    _ = 2 * (b - a) * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) +
          2 * meshWidth N * ∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2 := by
        rw [hMh_eq]; ring

private lemma summable_odd_inv_fourth :
    Summable (fun j : ℕ ↦ ((2 * j + 1 : ℝ) ^ 4)⁻¹) := by
  have hsum4 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 4)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hcomp : Summable (fun j : ℕ ↦ (((2 * j + 1 : ℕ) : ℝ) ^ 4)⁻¹) :=
    hsum4.comp_injective fun i j h ↦ by omega
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hcomp

private lemma sum_boundary_layer_fourth_le (a b : ℝ) {N M : ℕ} (hmesh : MidpointMesh a b N M) :
    ∑ j : Fin M, (meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4 ≤
      16 * ∑' j : ℕ, ((2 * j + 1 : ℝ) ^ 4)⁻¹ := by
  have hh_pos : 0 < meshWidth N := meshWidth_pos hmesh.2.1
  have hterm : ∀ j : Fin M,
      (meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4 =
        16 * ((2 * (j : ℕ) + 1 : ℝ) ^ 4)⁻¹ := by
    intro j
    have hx : midpointNode a N j - a = ((2 * (j : ℕ) + 1 : ℝ) / 2) * meshWidth N := by
      rw [midpointNode_def]
      ring
    rw [hx, mul_pow, div_pow]
    have hh4 : (meshWidth N) ^ 4 ≠ 0 := (pow_pos hh_pos 4).ne'
    have h2j : (2 * (j : ℕ) + 1 : ℝ) ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
    field_simp [hh4, h2j]
    norm_num
  calc ∑ j : Fin M, (meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4
      = 16 * ∑ j : Fin M, ((2 * (j : ℕ) + 1 : ℝ) ^ 4)⁻¹ := by
        simp_rw [hterm, ← Finset.mul_sum]
    _ = 16 * ∑ j ∈ Finset.range M, ((2 * j + 1 : ℝ) ^ 4)⁻¹ := by
        congr 1
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ((2 * j + 1 : ℝ) ^ 4)⁻¹) M
    _ ≤ 16 * ∑' j : ℕ, ((2 * j + 1 : ℝ) ^ 4)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact summable_odd_inv_fourth.sum_le_tsum (Finset.range M) fun j _ ↦ by positivity

private lemma sum_boundary_layer_right_fourth_le (a b : ℝ) {N M : ℕ}
    (hmesh : MidpointMesh a b N M) :
    ∑ j : Fin M, (meshWidth N) ^ 4 / (b - midpointNode a N j) ^ 4 ≤
      16 * ∑' j : ℕ, ((2 * j + 1 : ℝ) ^ 4)⁻¹ := by
  have hsymm : ∑ j : Fin M, (meshWidth N) ^ 4 / (b - midpointNode a N j) ^ 4 =
      ∑ j : Fin M, (meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4 := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
    have hba_eq : b - a = (M : ℝ) * meshWidth N := hmesh.2.2.2
    have hrev : ((Fin.revPerm j : Fin M) : ℝ) = (M : ℝ) - 1 - (j : ℝ) := by
      have hjlt : (j : ℕ) + 1 ≤ M := j.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      rw [Nat.cast_sub hjlt, Nat.cast_add, Nat.cast_one]
      ring
    have heq : b - midpointNode a N j = midpointNode a N (Fin.revPerm j) - a := by
      rw [midpointNode_def, midpointNode_def, hrev]
      linarith
    rw [heq]
  rw [hsymm]
  exact sum_boundary_layer_fourth_le a b hmesh

/-- **Eq. (3.12) of Section 3.4**:
for $u \in C^\alpha([a, b])$ ($0 < \alpha \le 1$), $N \ge 2$ on a midpoint-aligned mesh, and
$C' = 16 \sum_{j=0}^\infty (2j + 1)^{-4} < \infty$, the $\ell^2(\omega^N)$ consistency error
satisfies the boundary-layer bound
$$h \|c^N[u]\|_{\ell^2(\omega^N)}^2 \le
  C \left((h^\alpha |\log h| K)^2 + h \|u\|_\infty^2\right).$$ -/
theorem consistencyError_l2_boundary_layer_le {a b : ℝ} {α : ℝ≥0} (hab : a < b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ {N M : ℕ}, MidpointMesh a b N M → 2 ≤ N →
      ∀ {K : ℝ≥0} {u : ℝ → ℂ} {M_u : ℝ}, HolderOnWith K α u (Icc a b) →
        (∀ x ∈ Icc a b, ‖u x‖ ≤ M_u) →
        meshWidth N * ∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2 ≤
          C * (((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) ^ 2 +
            meshWidth N * M_u ^ 2) := by
  obtain ⟨C₁, hC₁_pos, hcons⟩ := norm_consistencyError_le hab hα0 hα1
  set C' : ℝ := 16 * ∑' j : ℕ, ((2 * j + 1 : ℝ) ^ 4)⁻¹
  have hC'_nonneg : 0 ≤ C' := mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
  set K_bnd : ℝ := 16 / (b - a) ^ 2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hK_bnd_pos : 0 < K_bnd := by positivity
  set C : ℝ := 2 * C₁ ^ 2 * max (b - a) (4 * K_bnd ^ 2 * C')
  have hC_pos : 0 < C := by
    refine mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hC₁_pos)) ?_
    exact lt_of_lt_of_le hba (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro N M hmesh hN2 K u M_u hu hu_bdd
  have hN1 : 1 ≤ N := hmesh.2.1
  have hh_pos : 0 < meshWidth N := meshWidth_pos hN1
  have hpt : ∀ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2 ≤
      2 * C₁ ^ 2 * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) ^ 2 +
        4 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 *
          ((meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4 +
            (meshWidth N) ^ 4 / (b - midpointNode a N j) ^ 4) := by
    intro j
    have hx := midpointNode_mem_Ioo hmesh j
    have hxa : 0 < midpointNode a N j - a := sub_pos.mpr hx.1
    have hbx : 0 < b - midpointNode a N j := sub_pos.mpr hx.2
    have hm_le : (b - a) / 2 ≤ max (midpointNode a N j - a) (b - midpointNode a N j) := by
      rcases le_total (midpointNode a N j - a) (b - midpointNode a N j) with hle | hge
      · exact (by linarith : (b - a) / 2 ≤ b - midpointNode a N j).trans (le_max_right _ _)
      · exact (by linarith : (b - a) / 2 ≤ midpointNode a N j - a).trans (le_max_left _ _)
    have hprod_ge : ((b - a) / 2) * min (midpointNode a N j - a) (b - midpointNode a N j) ≤
        (midpointNode a N j - a) * (b - midpointNode a N j) := by
      rcases le_total (midpointNode a N j - a) (b - midpointNode a N j) with hle | hge
      · rw [min_eq_left hle]
        rw [max_eq_right hle] at hm_le
        exact (mul_le_mul_of_nonneg_right hm_le hxa.le).trans_eq (by ring)
      · rw [min_eq_right hge]
        rw [max_eq_left hge] at hm_le
        exact mul_le_mul_of_nonneg_right hm_le hbx.le
    have hinv_prod : (meshWidth N) ^ 2 /
        ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2) ≤
        K_bnd * ((meshWidth N) ^ 2 / (midpointNode a N j - a) ^ 2 +
          (meshWidth N) ^ 2 / (b - midpointNode a N j) ^ 2) := by
      set m : ℝ := min (midpointNode a N j - a) (b - midpointNode a N j)
      have hm_pos : 0 < m := lt_min hxa hbx
      have hden_eq : (midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2 =
          ((midpointNode a N j - a) * (b - midpointNode a N j)) ^ 2 := by ring
      have hm_inv : (meshWidth N) ^ 2 / m ^ 2 ≤
          (meshWidth N) ^ 2 / (midpointNode a N j - a) ^ 2 +
            (meshWidth N) ^ 2 / (b - midpointNode a N j) ^ 2 := by
        rcases le_total (midpointNode a N j - a) (b - midpointNode a N j) with hle | hge
        · rw [show m = midpointNode a N j - a from min_eq_left hle]
          exact le_add_of_nonneg_right (by positivity)
        · rw [show m = b - midpointNode a N j from min_eq_right hge]
          exact le_add_of_nonneg_left (by positivity)
      have hsq_ge : (((b - a) / 2) * m) ^ 2 ≤
          ((midpointNode a N j - a) * (b - midpointNode a N j)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hprod_ge 2
      have hdiv_le : (meshWidth N) ^ 2 /
          ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2) ≤
          (meshWidth N) ^ 2 / (((b - a) / 2) * m) ^ 2 := by
        rw [hden_eq]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
      have hkb_eq : (meshWidth N) ^ 2 / (((b - a) / 2) * m) ^ 2 =
          (4 / (b - a) ^ 2) * ((meshWidth N) ^ 2 / m ^ 2) := by
        have hba0 : b - a ≠ 0 := hba.ne'
        have hm0 : m ≠ 0 := hm_pos.ne'
        field_simp [hba0, hm0]
        ring
      have h4_le : 4 / (b - a) ^ 2 ≤ K_bnd := by
        simp only [K_bnd]
        gcongr
        norm_num
      calc (meshWidth N) ^ 2 / ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)
          ≤ (meshWidth N) ^ 2 / (((b - a) / 2) * m) ^ 2 := hdiv_le
        _ = (4 / (b - a) ^ 2) * ((meshWidth N) ^ 2 / m ^ 2) := hkb_eq
        _ ≤ K_bnd * ((meshWidth N) ^ 2 / (midpointNode a N j - a) ^ 2 +
              (meshWidth N) ^ 2 / (b - midpointNode a N j) ^ 2) :=
            mul_le_mul h4_le hm_inv (by positivity) hK_bnd_pos.le
    have hu_j : ‖u (midpointNode a N j)‖ ≤ M_u := hu_bdd _ (Ioo_subset_Icc_self hx)
    have hM_u_nn : 0 ≤ M_u := (norm_nonneg _).trans hu_j
    have hcj : ‖consistencyError a b N M u j‖ ≤
        C₁ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) +
          C₁ * K_bnd * M_u * ((meshWidth N) ^ 2 / (midpointNode a N j - a) ^ 2 +
            (meshWidth N) ^ 2 / (b - midpointNode a N j) ^ 2) := by
      have h1 := hcons hmesh hN2 hu j
      have hmul_b : ‖u (midpointNode a N j)‖ *
          ((meshWidth N) ^ 2 / ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2)) ≤
          M_u * (K_bnd * ((meshWidth N) ^ 2 / (midpointNode a N j - a) ^ 2 +
            (meshWidth N) ^ 2 / (b - midpointNode a N j) ^ 2)) :=
        mul_le_mul hu_j hinv_prod (by positivity) hM_u_nn
      calc ‖consistencyError a b N M u j‖
          ≤ C₁ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
              ‖u (midpointNode a N j)‖ *
                ((meshWidth N) ^ 2 /
                  ((midpointNode a N j - a) ^ 2 * (b - midpointNode a N j) ^ 2))) := h1
        _ ≤ C₁ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ) +
              M_u * (K_bnd * ((meshWidth N) ^ 2 / (midpointNode a N j - a) ^ 2 +
                (meshWidth N) ^ 2 / (b - midpointNode a N j) ^ 2))) :=
            mul_le_mul_of_nonneg_left (add_le_add_right hmul_b _) hC₁_pos.le
        _ = C₁ * ((meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)) +
              C₁ * K_bnd * M_u * ((meshWidth N) ^ 2 / (midpointNode a N j - a) ^ 2 +
                (meshWidth N) ^ 2 / (b - midpointNode a N j) ^ 2) := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hcj 2
    set A1 : ℝ := (meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)
    set L : ℝ := (meshWidth N) ^ 2 / (midpointNode a N j - a) ^ 2
    set R : ℝ := (meshWidth N) ^ 2 / (b - midpointNode a N j) ^ 2
    have h2ab : (C₁ * A1 + C₁ * K_bnd * M_u * (L + R)) ^ 2 ≤
        2 * (C₁ * A1) ^ 2 + 2 * (C₁ * K_bnd * M_u * (L + R)) ^ 2 := by
      nlinarith [sq_nonneg (C₁ * A1 - C₁ * K_bnd * M_u * (L + R))]
    have hLR : (L + R) ^ 2 ≤ 2 * (L ^ 2 + R ^ 2) := by nlinarith [sq_nonneg (L - R)]
    have hL_eq : L ^ 2 = (meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4 := by
      simp only [L, div_pow]; ring
    have hR_eq : R ^ 2 = (meshWidth N) ^ 4 / (b - midpointNode a N j) ^ 4 := by
      simp only [R, div_pow]; ring
    have h2nd : 2 * (C₁ * K_bnd * M_u * (L + R)) ^ 2 ≤
        4 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 *
          ((meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4 +
            (meshWidth N) ^ 4 / (b - midpointNode a N j) ^ 4) := by
      rw [← hL_eq, ← hR_eq]
      calc 2 * (C₁ * K_bnd * M_u * (L + R)) ^ 2
          = 2 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 * (L + R) ^ 2 := by ring
        _ ≤ 2 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 * (2 * (L ^ 2 + R ^ 2)) := by gcongr
        _ = 4 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 * (L ^ 2 + R ^ 2) := by ring
    calc ‖consistencyError a b N M u j‖ ^ 2
        ≤ (C₁ * A1 + C₁ * K_bnd * M_u * (L + R)) ^ 2 := hsq
      _ ≤ 2 * (C₁ * A1) ^ 2 + 2 * (C₁ * K_bnd * M_u * (L + R)) ^ 2 := h2ab
      _ ≤ 2 * C₁ ^ 2 * A1 ^ 2 +
            4 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 *
              ((meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4 +
                (meshWidth N) ^ 4 / (b - midpointNode a N j) ^ 4) := by
          linarith
  have hsum_pt := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hpt j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib] at hsum_pt
  have hsum_L := sum_boundary_layer_fourth_le a b hmesh
  have hsum_R := sum_boundary_layer_right_fourth_le a b hmesh
  have hsum_both : (∑ j : Fin M, (meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4) +
      (∑ j : Fin M, (meshWidth N) ^ 4 / (b - midpointNode a N j) ^ 4) ≤ 2 * C' := by
    change _ + _ ≤ 2 * (16 * ∑' j : ℕ, ((2 * j + 1 : ℝ) ^ 4)⁻¹)
    linarith
  have hMh : meshWidth N * (M : ℝ) = b - a := by
    rw [mul_comm, ← hmesh.2.2.2]
  have hmul_h := mul_le_mul_of_nonneg_left hsum_pt hh_pos.le
  set A1 : ℝ := (meshWidth N) ^ (α : ℝ) * |Real.log (meshWidth N)| * (K : ℝ)
  calc meshWidth N * ∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2
      ≤ meshWidth N * ((M : ℝ) * (2 * C₁ ^ 2 * A1 ^ 2) +
          4 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 *
            ((∑ j : Fin M, (meshWidth N) ^ 4 / (midpointNode a N j - a) ^ 4) +
              (∑ j : Fin M, (meshWidth N) ^ 4 / (b - midpointNode a N j) ^ 4))) := hmul_h
    _ ≤ meshWidth N * ((M : ℝ) * (2 * C₁ ^ 2 * A1 ^ 2) +
          4 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 * (2 * C')) := by
        refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hh_pos.le
        exact mul_le_mul_of_nonneg_left hsum_both (by positivity)
    _ = 2 * C₁ ^ 2 * (b - a) * A1 ^ 2 +
          2 * C₁ ^ 2 * (4 * K_bnd ^ 2 * C') * (meshWidth N * M_u ^ 2) := by
        calc meshWidth N * ((M : ℝ) * (2 * C₁ ^ 2 * A1 ^ 2) +
                4 * C₁ ^ 2 * K_bnd ^ 2 * M_u ^ 2 * (2 * C'))
            = (meshWidth N * (M : ℝ)) * (2 * C₁ ^ 2 * A1 ^ 2) +
                (2 * C₁ ^ 2 * (4 * K_bnd ^ 2 * C')) * (meshWidth N * M_u ^ 2) := by ring
          _ = 2 * C₁ ^ 2 * (b - a) * A1 ^ 2 +
                2 * C₁ ^ 2 * (4 * K_bnd ^ 2 * C') * (meshWidth N * M_u ^ 2) := by
              rw [hMh]; ring
    _ ≤ 2 * C₁ ^ 2 * max (b - a) (4 * K_bnd ^ 2 * C') * A1 ^ 2 +
          2 * C₁ ^ 2 * max (b - a) (4 * K_bnd ^ 2 * C') * (meshWidth N * M_u ^ 2) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
    _ = C * (A1 ^ 2 + meshWidth N * M_u ^ 2) := by simp only [C]; ring

/-- **Theorem 3.4** (, Eq. (3.13)):
Assume $\lambda \notin [-1, 1]$ and $a < b$. If $u \in C^\alpha([a, b])$ ($0 < \alpha \le 1$)
with no endpoint vanishing assumption, then there exists $C > 0$ independent of $N$ such that
for all midpoint-aligned meshes with $N \ge 2$ and every solution pair $(u, U^N)$ of
$(\lambda I - A_\Omega) u = f$ and $(\lambda \mathrm{Id} - T^N) U^N = R_N f$,
$$\|e^N\|_{L^2(a, b)} \le C\,\left(N^{-\alpha} \log N + N^{-1/2}\right).$$ -/
theorem approxError_l2_convergence {a b : ℝ} {K α : ℝ≥0} (hab : a < b)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {lam : ℂ} (hlam : lam ∉ unitRealIntervalℂ)
    {u : ℝ → ℂ} (hu : HolderOnWith K α u (Icc a b)) :
    ∃ C > 0, ∀ {N M : ℕ}, MidpointMesh a b N M → 2 ≤ N →
      ∀ {f : ℝ → ℂ} {U : Fin M → ℂ},
        (∀ j : Fin M, lam * u (midpointNode a N j) -
          finiteHilbertApply a b u (midpointNode a N j) = f (midpointNode a N j)) →
        (∀ j : Fin M, lam * U j -
          (discreteHilbertMatrix M).mulVec U j = f (midpointNode a N j)) →
        Real.sqrt (∫ x in Ioo a b, ‖approxError a N M u U x‖ ^ 2) ≤
          C * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) + (N : ℝ) ^ (-1 / 2 : ℝ)) := by
  obtain ⟨C_bl, hC_bl_pos, hbl⟩ := consistencyError_l2_boundary_layer_le hab hα0 hα1
  have hba : 0 < b - a := sub_pos.mpr hab
  have hSne : unitRealIntervalℂ.Nonempty := nonempty_unitRealIntervalℂ
  have hdist_pos : 0 < Metric.infDist lam unitRealIntervalℂ :=
    (isClosed_unitRealIntervalℂ.notMem_iff_infDist_pos hSne).mp hlam
  set M_u : ℝ := ‖u a‖ + (K : ℝ) * (b - a) ^ (α : ℝ)
  have hu_bdd : ∀ x ∈ Icc a b, ‖u x‖ ≤ M_u := by
    intro x hx
    have hdist : ‖u x - u a‖ ≤ (K : ℝ) * |x - a| ^ (α : ℝ) := by
      simpa [Real.dist_eq, Complex.dist_eq] using hu.dist_le hx (left_mem_Icc.mpr hab.le)
    have hxa_le : |x - a| ≤ b - a := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    have hpow : |x - a| ^ (α : ℝ) ≤ (b - a) ^ (α : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hxa_le hα0.le
    calc ‖u x‖ = ‖u a + (u x - u a)‖ := by ring_nf
      _ ≤ ‖u a‖ + ‖u x - u a‖ := norm_add_le _ _
      _ ≤ ‖u a‖ + (K : ℝ) * |x - a| ^ (α : ℝ) := by gcongr
      _ ≤ ‖u a‖ + (K : ℝ) * (b - a) ^ (α : ℝ) := by gcongr
  have hM_u_nn : 0 ≤ M_u := (norm_nonneg (u a)).trans (hu_bdd a (left_mem_Icc.mpr hab.le))
  set R_inv : ℝ := (Metric.infDist lam unitRealIntervalℂ)⁻¹
  set C_sq : ℝ := 2 * (b - a) * ((K : ℝ) / Real.log 2) ^ 2 +
    2 * R_inv ^ 2 * C_bl * (max (K : ℝ) M_u + 1) ^ 2
  have hC_sq_pos : 0 < C_sq := by
    refine add_pos_of_nonneg_of_pos (by positivity) ?_
    exact mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr hdist_pos)))
      hC_bl_pos) (sq_pos_of_pos (by positivity))
  set C : ℝ := Real.sqrt C_sq
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hC_sq_pos
  refine ⟨C, hC_pos, ?_⟩
  intro N M hmesh hN2 f U hcont hdisc
  have hN1 : 1 ≤ N := hmesh.2.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hh_pos : 0 < meshWidth N := meshWidth_pos hN1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN_ge2
  have hlog_div_ge : (1 : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogN_ge
  have habs_log : |Real.log (meshWidth N)| = Real.log (N : ℝ) := by
    rw [meshWidth_def, one_div, Real.log_inv, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by linarith))]
  have hrpow_h : (meshWidth N) ^ (α : ℝ) = (N : ℝ) ^ (-(α : ℝ)) := by
    rw [meshWidth_def, one_div, Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
  have hrpow_2h : (meshWidth N) ^ (2 * (α : ℝ)) = ((N : ℝ) ^ (-(α : ℝ))) ^ 2 := by
    rw [← hrpow_h, ← Real.rpow_natCast (meshWidth N ^ (α : ℝ)) 2,
      ← Real.rpow_mul hh_pos.le, Nat.cast_ofNat, mul_comm (α : ℝ) 2]
  have hh_inv : meshWidth N = ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 := by
    rw [meshWidth_def, ← Real.rpow_natCast ((N : ℝ) ^ (-1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hN_pos.le]
    norm_num [Real.rpow_neg_one]
  have hstab := discreteError_l2_le_infDist_inv_mul_consistencyError (b := b) hN1 hlam hcont hdisc
  have hstab_sq : ∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2 ≤
      R_inv ^ 2 * ∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hstab 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    exact hsq
  have hbl_u := hbl hmesh hN2 hu hu_bdd
  have he_sq := approxError_l2_sq_le hα0 hα1 hmesh hu U
  have hterm1 : 2 * (b - a) * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) ≤
      2 * (b - a) * ((K : ℝ) / Real.log 2) ^ 2 *
        ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 := by
    rw [hrpow_2h]
    have hK_le : (K : ℝ) ≤ ((K : ℝ) / Real.log 2) * Real.log (N : ℝ) := by
      calc (K : ℝ) = ((K : ℝ) / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ ((K : ℝ) / Real.log 2) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_left hlogN_ge (by positivity)
    have hsqK := pow_le_pow_left₀ K.coe_nonneg hK_le 2
    calc 2 * (b - a) * (K : ℝ) ^ 2 * ((N : ℝ) ^ (-(α : ℝ))) ^ 2
        ≤ 2 * (b - a) * (((K : ℝ) / Real.log 2) * Real.log (N : ℝ)) ^ 2 *
            ((N : ℝ) ^ (-(α : ℝ))) ^ 2 := by gcongr
      _ = 2 * (b - a) * ((K : ℝ) / Real.log 2) ^ 2 *
            ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 := by ring
  have hterm2 : 2 * meshWidth N * ∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2 ≤
      2 * R_inv ^ 2 * C_bl * (max (K : ℝ) M_u + 1) ^ 2 *
        (((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 +
          ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2) := by
    have hmul_s := mul_le_mul_of_nonneg_left hstab_sq (by positivity : 0 ≤ 2 * meshWidth N)
    have hbl' : 2 * R_inv ^ 2 * (meshWidth N * ∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2) ≤
        2 * R_inv ^ 2 * (C_bl * (((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ)) ^ 2 +
          ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 * M_u ^ 2)) := by
      have hbl_raw := mul_le_mul_of_nonneg_left hbl_u (by positivity : 0 ≤ 2 * R_inv ^ 2)
      rw [hrpow_h, habs_log, hh_inv] at hbl_raw
      rwa [hh_inv]
    have hK_bd : (K : ℝ) ≤ max (K : ℝ) M_u + 1 := by linarith [le_max_left (K : ℝ) M_u]
    have hM_bd : M_u ≤ max (K : ℝ) M_u + 1 := by linarith [le_max_right (K : ℝ) M_u]
    have hsum_bd : ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ)) ^ 2 +
        ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 * M_u ^ 2 ≤
        (max (K : ℝ) M_u + 1) ^ 2 *
          (((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 + ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2) := by
      have hsqK : (K : ℝ) ^ 2 ≤ (max (K : ℝ) M_u + 1) ^ 2 := pow_le_pow_left₀ K.coe_nonneg hK_bd 2
      have hsqM : M_u ^ 2 ≤ (max (K : ℝ) M_u + 1) ^ 2 := pow_le_pow_left₀ hM_u_nn hM_bd 2
      have h1 : ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ)) ^ 2 ≤
          (max (K : ℝ) M_u + 1) ^ 2 * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 := by
        calc ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ)) ^ 2
            = (K : ℝ) ^ 2 * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 := by ring
          _ ≤ (max (K : ℝ) M_u + 1) ^ 2 * ((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 := by
              gcongr
      have h2 : ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 * M_u ^ 2 ≤
          (max (K : ℝ) M_u + 1) ^ 2 * ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 := by
        rw [mul_comm]
        gcongr
      linarith
    calc 2 * meshWidth N * ∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2
        ≤ 2 * meshWidth N * (R_inv ^ 2 * ∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2) :=
          hmul_s
      _ = 2 * R_inv ^ 2 * (meshWidth N * ∑ j : Fin M, ‖consistencyError a b N M u j‖ ^ 2) := by
          ring
      _ ≤ 2 * R_inv ^ 2 * (C_bl *
            (((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ) * (K : ℝ)) ^ 2 +
              ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 * M_u ^ 2)) := hbl'
      _ ≤ 2 * R_inv ^ 2 * (C_bl * ((max (K : ℝ) M_u + 1) ^ 2 *
            (((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 +
              ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_bd hC_bl_pos.le)
            (by positivity)
      _ = 2 * R_inv ^ 2 * C_bl * (max (K : ℝ) M_u + 1) ^ 2 *
            (((N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)) ^ 2 +
              ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2) := by ring
  set T₁ : ℝ := (N : ℝ) ^ (-(α : ℝ)) * Real.log (N : ℝ)
  set T₂ : ℝ := (N : ℝ) ^ (-1 / 2 : ℝ)
  have hT₁_nn : 0 ≤ T₁ := by
    have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
    positivity
  have hT₂_nn : 0 ≤ T₂ := by positivity
  have hcomb_sq : ∫ x in Ioo a b, ‖approxError a N M u U x‖ ^ 2 ≤
      C_sq * (T₁ + T₂) ^ 2 := by
    have hT₁_le : T₁ ^ 2 ≤ (T₁ + T₂) ^ 2 := by nlinarith
    have hT₁₂_le : T₁ ^ 2 + T₂ ^ 2 ≤ (T₁ + T₂) ^ 2 := by nlinarith
    calc ∫ x in Ioo a b, ‖approxError a N M u U x‖ ^ 2
        ≤ 2 * (b - a) * (K : ℝ) ^ 2 * (meshWidth N) ^ (2 * (α : ℝ)) +
            2 * meshWidth N * ∑ j : Fin M, ‖discreteError a N M u U j‖ ^ 2 := he_sq
      _ ≤ 2 * (b - a) * ((K : ℝ) / Real.log 2) ^ 2 * T₁ ^ 2 +
            2 * R_inv ^ 2 * C_bl * (max (K : ℝ) M_u + 1) ^ 2 * (T₁ ^ 2 + T₂ ^ 2) :=
          add_le_add hterm1 hterm2
      _ ≤ 2 * (b - a) * ((K : ℝ) / Real.log 2) ^ 2 * (T₁ + T₂) ^ 2 +
            2 * R_inv ^ 2 * C_bl * (max (K : ℝ) M_u + 1) ^ 2 * (T₁ + T₂) ^ 2 := by
          gcongr
      _ = C_sq * (T₁ + T₂) ^ 2 := by simp only [C_sq]; ring
  calc Real.sqrt (∫ x in Ioo a b, ‖approxError a N M u U x‖ ^ 2)
      ≤ Real.sqrt (C_sq * (T₁ + T₂) ^ 2) := Real.sqrt_le_sqrt hcomb_sq
    _ = C * (T₁ + T₂) := by
        rw [Real.sqrt_mul hC_sq_pos.le, Real.sqrt_sq (add_nonneg hT₁_nn hT₂_nn)]

/-- **Section 3.4 $L^p$ remark** ($1 \le p < \infty$):
$\|e^N\|_{L^p(a, b)} \le (b - a)^{1/p} h^\alpha K + h^{1/p} \|E^N\|_{\ell^p(\omega^N)}$. -/
theorem approxError_eLpNorm_le {a b : ℝ} {K α : ℝ≥0} (hα0 : 0 < α) (_hα1 : α ≤ 1)
    {p : ℝ} (hp1 : 1 ≤ p) {N M : ℕ} (hmesh : MidpointMesh a b N M)
    {u : ℝ → ℂ} (hu : HolderOnWith K α u (Icc a b)) (U : Fin M → ℂ) :
    (eLpNorm (approxError a N M u U) (ENNReal.ofReal p) (volume.restrict (Ioo a b))).toReal ≤
      (b - a) ^ (1 / p) * (meshWidth N) ^ (α : ℝ) * (K : ℝ) +
        (meshWidth N) ^ (1 / p) * (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set pE : ℝ≥0∞ := ENNReal.ofReal p
  have hpE_ge1 : 1 ≤ pE := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
  have hpE_ne0 : pE ≠ 0 := (zero_lt_one.trans_le hpE_ge1).ne'
  have hpE_ne_top : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have hpE_toReal : pE.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have hN1 : 1 ≤ N := hmesh.2.1
  have hh_pos : 0 < meshWidth N := meshWidth_pos hN1
  have hba_pos : 0 < b - a := sub_pos.mpr hmesh.1
  set v : ℝ → ℂ := fun x ↦ u x - piecewiseConstApprox a N (gridRestrict a N M u) x
  set w : ℝ → ℂ := fun x ↦
    ∑ j : Fin M, discreteError a N M u U j * panelIndicator a N j x
  have herr_eq : approxError a N M u U = v + w := by
    ext x
    rw [approxError_def, Pi.add_apply]
    simp only [v, w, piecewiseConstApprox_def, discreteError_def, gridRestrict_def,
      sub_mul, Finset.sum_sub_distrib]
    ring
  have hcont_u : ContinuousOn u (Icc a b) := hu.continuousOn hα0
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Ioo a b)) := by
    refine ((hcont_u.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).sub ?_
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin M)) fun j _ ↦ ?_
    refine AEStronglyMeasurable.const_mul ?_ _
    change AEStronglyMeasurable (fun x : ℝ ↦ (midpointPanel a N j).indicator (fun _ ↦ (1 : ℂ)) x)
      (volume.restrict (Ioo a b))
    exact AEStronglyMeasurable.indicator aestronglyMeasurable_const measurableSet_Icc
  have hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo a b)) := by
    change AEStronglyMeasurable
      (fun x ↦ ∑ j : Fin M, discreteError a N M u U j * panelIndicator a N j x)
      (volume.restrict (Ioo a b))
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin M)) fun j _ ↦ ?_
    refine AEStronglyMeasurable.const_mul ?_ _
    change AEStronglyMeasurable (fun x : ℝ ↦ (midpointPanel a N j).indicator (fun _ ↦ (1 : ℂ)) x)
      (volume.restrict (Ioo a b))
    exact AEStronglyMeasurable.indicator aestronglyMeasurable_const measurableSet_Icc
  have hv_ae : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
      ‖v x‖ ≤ (K : ℝ) * (meshWidth N) ^ (α : ℝ) := by
    filter_upwards [ae_mem_panels_of_mesh hmesh] with x hx_mem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_mem
    have hpc : piecewiseConstApprox a N (gridRestrict a N M u) x = u (midpointNode a N j) := by
      rw [ae_eq_piecewiseConstApprox_on_panel hN1 (gridRestrict a N M u) j x hj, gridRestrict_def]
    simp only [v, hpc]
    have hsub_icc : Ioo (panelLeft a N j) (panelRight a N j) ⊆ Icc a b :=
      Ioo_subset_Icc_self.trans (panel_Icc_subset_Icc hmesh j)
    have hxj : midpointNode a N j ∈ Icc a b := Ioo_subset_Icc_self (midpointNode_mem_Ioo hmesh j)
    have hdist : ‖u x - u (midpointNode a N j)‖ ≤
        (K : ℝ) * |x - midpointNode a N j| ^ (α : ℝ) := by
      simpa [Real.dist_eq, Complex.dist_eq] using hu.dist_le (hsub_icc hj) hxj
    have habs : |x - midpointNode a N j| ≤ meshWidth N := by
      rw [panelLeft_def, panelRight_def, mem_Ioo] at hj
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact hdist.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) habs hα0.le) K.coe_nonneg)
  have hv_eLpNorm : eLpNorm v pE (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((b - a) ^ (1 / p) * (meshWidth N) ^ (α : ℝ) * (K : ℝ)) := by
    have hle := eLpNorm_le_of_ae_bound (p := pE) hv_meas hv_ae
    have hmeas_univ : (volume.restrict (Ioo a b)) Set.univ = ENNReal.ofReal (b - a) := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    rw [hmeas_univ, hpE_toReal] at hle
    have hmul_eq : (ENNReal.ofReal (b - a)) ^ p⁻¹ *
        ENNReal.ofReal ((K : ℝ) * (meshWidth N) ^ (α : ℝ)) =
        ENNReal.ofReal ((b - a) ^ (1 / p) * (meshWidth N) ^ (α : ℝ) * (K : ℝ)) := by
      rw [← one_div, ENNReal.ofReal_rpow_of_pos hba_pos, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    exact hle.trans_eq hmul_eq
  have hw_eLpNorm : eLpNorm w pE (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((meshWidth N) ^ (1 / p) *
        (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ p) ^ (1 / p)) := by
    have hw_eq_ind : w =ᵐ[volume.restrict (Ioo a b)] fun x : ℝ ↦
        ∑ j : Fin M, (Ioo (panelLeft a N j) (panelRight a N j)).indicator
          (fun _ ↦ discreteError a N M u U j) x := by
      have hae_fin : ∀ j : Fin M, ∀ᵐ x ∂(volume.restrict (Ioo a b)),
          x ∉ ({panelLeft a N j, panelRight a N j} : Set ℝ) := fun j ↦ by
        rw [ae_restrict_iff' measurableSet_Ioo]
        have hnull : volume ({panelLeft a N j, panelRight a N j} : Set ℝ) = 0 :=
          (Set.toFinite _).measure_zero volume
        have hsub0 : {x : ℝ | ¬ (x ∈ Ioo a b →
            x ∉ ({panelLeft a N j, panelRight a N j} : Set ℝ))} ⊆
            ({panelLeft a N j, panelRight a N j} : Set ℝ) := by
          intro x hx
          simp only [Set.mem_ofPred_eq, not_imp, not_not] at hx
          exact hx.2
        exact ae_iff.mpr (measure_mono_null hsub0 hnull)
      have hae_all : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
          ∀ j : Fin M, x ∉ ({panelLeft a N j, panelRight a N j} : Set ℝ) :=
        ae_all_iff.mpr hae_fin
      filter_upwards [hae_all] with x hx
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hxj : x ≠ panelLeft a N j ∧ x ≠ panelRight a N j := by
        simpa [mem_insert_iff, mem_singleton_iff, not_or] using hx j
      by_cases hx_ioo : x ∈ Ioo (panelLeft a N j) (panelRight a N j)
      · have hx_icc : x ∈ midpointPanel a N j := by
          rw [midpointPanel_def, ← panelLeft_def, ← panelRight_def]
          exact ⟨hx_ioo.1.le, hx_ioo.2.le⟩
        simp [panelIndicator_def, hx_ioo, hx_icc]
      · have hx_not_icc : x ∉ midpointPanel a N j := by
          rw [midpointPanel_def, ← panelLeft_def, ← panelRight_def, mem_Icc]
          intro ⟨h1, h2⟩
          exact hx_ioo ⟨lt_of_le_of_ne h1 hxj.1.symm, lt_of_le_of_ne h2 hxj.2⟩
        simp [panelIndicator_def, hx_ioo, hx_not_icc]
    have hdisj : Pairwise fun i j : Fin M ↦
        Disjoint (Ioo (panelLeft a N i) (panelRight a N i))
          (Ioo (panelLeft a N j) (panelRight a N j)) := by
      intro i j hij
      rw [Set.disjoint_iff_forall_ne]
      intro x hx y hy rfl
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle := panel_le_of_lt a hN1 hlt
        linarith [hx.2, hy.1]
      · have hle := panel_le_of_lt a hN1 hgt
        linarith [hx.1, hy.2]
    let g : Fin M → ℝ → ℂ := fun j ↦
      (Ioo (panelLeft a N j) (panelRight a N j)).indicator (fun _ ↦ discreteError a N M u U j)
    have hg_meas : ∀ j : Fin M, AEStronglyMeasurable (g j) (volume.restrict (Ioo a b)) :=
      fun j ↦ AEStronglyMeasurable.indicator aestronglyMeasurable_const measurableSet_Ioo
    have hg_sum_meas : AEStronglyMeasurable (fun x : ℝ ↦ ∑ j : Fin M, g j x)
        (volume.restrict (Ioo a b)) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hg_meas j
    have hg_enorm : ∀ x : ℝ, ‖∑ j : Fin M, g j x‖ₑ ^ p =
        ∑ j : Fin M, ‖g j x‖ₑ ^ p := by
      intro x
      by_cases hex : ∃ j : Fin M, x ∈ Ioo (panelLeft a N j) (panelRight a N j)
      · obtain ⟨j₀, hj₀⟩ := hex
        have hg0 : ∀ k : Fin M, k ≠ j₀ → g k x = 0 := by
          intro k hkj
          have hnot : x ∉ Ioo (panelLeft a N k) (panelRight a N k) := fun hk ↦
            Set.disjoint_left.mp (hdisj hkj.symm) hj₀ hk
          simp [g, hnot]
        rw [Finset.sum_eq_single j₀ (fun k _ hk ↦ hg0 k hk) (fun h ↦ absurd (Finset.mem_univ j₀) h),
          Finset.sum_eq_single j₀ (fun k _ hk ↦ by simp [hg0 k hk, hp_pos])
            (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      · push Not at hex
        have hg0 : ∀ k : Fin M, g k x = 0 := fun k ↦ by simp [g, hex k]
        simp [hg0, hp_pos]
    have hlint : ∫⁻ x : ℝ, ‖∑ j : Fin M, g j x‖ₑ ^ p ∂(volume.restrict (Ioo a b)) =
        ∑ j : Fin M, ENNReal.ofReal (meshWidth N * ‖discreteError a N M u U j‖ ^ p) := by
      have hcongr_int : (∫⁻ x : ℝ, ‖∑ j : Fin M, g j x‖ₑ ^ p ∂(volume.restrict (Ioo a b))) =
          ∫⁻ x : ℝ, ∑ j : Fin M, ‖g j x‖ₑ ^ p ∂(volume.restrict (Ioo a b)) :=
        lintegral_congr fun x ↦ hg_enorm x
      rw [hcongr_int, MeasureTheory.lintegral_finsetSum' _ fun j _ ↦
          (hg_meas j).eNorm.pow_const p]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hind_eq : (fun x : ℝ ↦ ‖g j x‖ₑ ^ p) =
          (Ioo (panelLeft a N j) (panelRight a N j)).indicator
            (fun _ ↦ ‖discreteError a N M u U j‖ₑ ^ p) := by
        ext x
        by_cases hx : x ∈ Ioo (panelLeft a N j) (panelRight a N j)
        · simp [g, hx]
        · simp [g, hx, hp_pos]
      rw [hind_eq, lintegral_indicator measurableSet_Ioo, setLIntegral_const,
        Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left (panel_open_subset_Ioo hmesh j),
        Real.volume_Ioo, panelRight_sub_panelLeft, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
        mul_comm, ← ENNReal.ofReal_mul hh_pos.le]
    rw [eLpNorm_congr_ae hw_eq_ind, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_ne0 hpE_ne_top
        hg_sum_meas, hpE_toReal, hlint]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity),
      ← Finset.mul_sum, ENNReal.ofReal_mul hh_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg zero_le_one hp_pos.le),
      ENNReal.ofReal_rpow_of_nonneg hh_pos.le (div_nonneg zero_le_one hp_pos.le),
      ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
        (div_nonneg zero_le_one hp_pos.le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hh_pos.le _)]
  have htotal : eLpNorm (approxError a N M u U) pE (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((b - a) ^ (1 / p) * (meshWidth N) ^ (α : ℝ) * (K : ℝ) +
        (meshWidth N) ^ (1 / p) * (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ p) ^ (1 / p)) := by
    rw [herr_eq]
    calc eLpNorm (v + w) pE (volume.restrict (Ioo a b))
        ≤ eLpNorm v pE (volume.restrict (Ioo a b)) + eLpNorm w pE (volume.restrict (Ioo a b)) :=
          eLpNorm_add_le hpE_ge1
      _ ≤ ENNReal.ofReal ((b - a) ^ (1 / p) * (meshWidth N) ^ (α : ℝ) * (K : ℝ)) +
            ENNReal.ofReal ((meshWidth N) ^ (1 / p) *
              (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ p) ^ (1 / p)) :=
          add_le_add hv_eLpNorm hw_eLpNorm
      _ = ENNReal.ofReal ((b - a) ^ (1 / p) * (meshWidth N) ^ (α : ℝ) * (K : ℝ) +
            (meshWidth N) ^ (1 / p) *
              (∑ j : Fin M, ‖discreteError a N M u U j‖ ^ p) ^ (1 / p)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htotal

/-- **Section 3.4 $L^\infty$ remark** ($p = \infty$):
$\|e^N\|_{L^\infty(a, b)} \le h^\alpha K + \|E^N\|_{\ell^\infty(\omega^N)}$. -/
theorem approxError_eLpNorm_top_le {a b : ℝ} {K α : ℝ≥0} (hα0 : 0 < α) (_hα1 : α ≤ 1)
    {N M : ℕ} (hmesh : MidpointMesh a b N M) {u : ℝ → ℂ} (hu : HolderOnWith K α u (Icc a b))
    (U : Fin M → ℂ) {E_inf : ℝ} (hE : ∀ j : Fin M, ‖discreteError a N M u U j‖ ≤ E_inf) :
    (eLpNorm (approxError a N M u U) ∞ (volume.restrict (Ioo a b))).toReal ≤
      (meshWidth N) ^ (α : ℝ) * (K : ℝ) + E_inf := by
  have hN1 : 1 ≤ N := hmesh.2.1
  have hh_pos : 0 < meshWidth N := meshWidth_pos hN1
  have hE_nn : 0 ≤ E_inf := by
    have hM0 : 0 < M := hmesh.2.2.1
    exact (norm_nonneg _).trans (hE ⟨0, hM0⟩)
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo a b)),
      ‖approxError a N M u U x‖ ≤ (meshWidth N) ^ (α : ℝ) * (K : ℝ) + E_inf := by
    filter_upwards [ae_mem_panels_of_mesh hmesh] with x hx_mem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_mem
    rw [approxError_def, ae_eq_piecewiseConstApprox_on_panel hN1 U j x hj]
    have hsub_icc : Ioo (panelLeft a N j) (panelRight a N j) ⊆ Icc a b :=
      Ioo_subset_Icc_self.trans (panel_Icc_subset_Icc hmesh j)
    have hxj : midpointNode a N j ∈ Icc a b := Ioo_subset_Icc_self (midpointNode_mem_Ioo hmesh j)
    have hdist : ‖u x - u (midpointNode a N j)‖ ≤
        (K : ℝ) * |x - midpointNode a N j| ^ (α : ℝ) := by
      simpa [Real.dist_eq, Complex.dist_eq] using hu.dist_le (hsub_icc hj) hxj
    have habs : |x - midpointNode a N j| ≤ meshWidth N := by
      rw [panelLeft_def, panelRight_def, mem_Ioo] at hj
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : ‖u x - u (midpointNode a N j)‖ ≤ (meshWidth N) ^ (α : ℝ) * (K : ℝ) := by
      calc ‖u x - u (midpointNode a N j)‖
          ≤ (K : ℝ) * |x - midpointNode a N j| ^ (α : ℝ) := hdist
        _ ≤ (K : ℝ) * (meshWidth N) ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) habs hα0.le) K.coe_nonneg
        _ = (meshWidth N) ^ (α : ℝ) * (K : ℝ) := by ring
    have htri : ‖u x - U j‖ ≤ ‖u x - u (midpointNode a N j)‖ + ‖discreteError a N M u U j‖ := by
      rw [discreteError_def]
      have heq : u x - U j = (u x - u (midpointNode a N j)) + (u (midpointNode a N j) - U j) := by
        ring
      rw [heq]
      exact norm_add_le _ _
    linarith [hE j]
  have hmeas_err : AEStronglyMeasurable (approxError a N M u U) (volume.restrict (Ioo a b)) := by
    refine ((hu.continuousOn hα0).mono Ioo_subset_Icc_self |>.aestronglyMeasurable
      measurableSet_Ioo).sub (Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin M))
      fun j _ ↦ AEStronglyMeasurable.const_mul ?_ (U j))
    change AEStronglyMeasurable (fun x : ℝ ↦ (midpointPanel a N j).indicator (fun _ ↦ (1 : ℂ)) x)
      (volume.restrict (Ioo a b))
    exact AEStronglyMeasurable.indicator aestronglyMeasurable_const measurableSet_Icc
  have hnorm_le : eLpNorm (approxError a N M u U) ∞ (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((meshWidth N) ^ (α : ℝ) * (K : ℝ) + E_inf) := by
    have hle := eLpNorm_le_of_ae_bound (p := ∞) hmeas_err hae
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hle
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hnorm_le

end Papers.arxiv_2303_13693

