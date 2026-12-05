module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Diptimayee Jena and Salila Dutta,
"Fractional ordered Euler Riesz difference sequence spaces" (listed in source metadata as
"Fractional ordered Euler Riesz sequence space"), arXiv:2301.05828,
https://arxiv.org/abs/2301.05828v1. Original paper copyright (c) 2023 Diptimayee Jena and Salila
Dutta, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2301_05828.Topology

/-!
# Schauder Bases for Fractional Ordered Euler-Riesz Difference Spaces

This module formalizes Section 4 of Jena and Dutta (arXiv:2301.05828),
constructing the canonical metric Schauder bases and unique series representations for
$[c_0, \Delta^{(\tau)}, p]_{er}$ and $[c, \Delta^{(\tau)}, p]_{er}$, together with a concrete
counterexample disproving the misprinted leading term $l e$ in Theorem 4.1(ii) of the source.

## Main declarations

* **Coordinates and basis sequences**: `eulerRieszCoord` ($\mu_k(q) = (\tilde{B}^{(\tau)} x)_k$),
  `eulerRieszBasisSeq` ($b_n^{(k)}(q) = ((\tilde{B}^{(\tau)})^{-1})_{n, k}$),
  `eulerRieszBasisSeq_apply_of_le`, `eulerRieszBasisSeq_diag`, `eulerRieszBasisSeq_apply_of_gt`,
  `eulerRieszBasisSeq_eq_gammaQuotient`, `matrixTransform_eulerRieszBasisSeq`.
* **Schauder basis of `[c₀, Δ^(τ), p]_{er}` (`\label{th4.1}(i)`)**: `eulerRieszC0BasisVec`,
  `eulerRieszC0Space_tendsto_expansion`, `eulerRieszC0Space_tendsto_expansion_coord`,
  `isMetricBasis_eulerRieszC0Space`.
* **Schauder basis of `[c, Δ^(τ), p]_{er}` (`\label{th4.1}(ii)`)**: `eulerRieszCBasisVec`,
  `eulerRieszCLim`, `eulerRieszCSpace_tendsto_expansion`,
  `eulerRieszCSpace_tendsto_expansion_coord`, `isMetricBasis_eulerRieszCSpace`.
* **Counterexample disproofs**: `not_eulerRieszCSpace_misprinted_expansion`,
  `not_eulerRieszCSpace_misprinted_expansion_seq_tendsto`.

## Source correspondence

* `main.tex` (Section 4, lines 230–262):
  - `\label{th4.1}` (displayed basis formula): `eulerRieszCoord`, `eulerRieszBasisSeq`,
    `eulerRieszBasisSeq_apply_of_le`, `eulerRieszBasisSeq_diag`, `eulerRieszBasisSeq_apply_of_gt`,
    `eulerRieszBasisSeq_eq_gammaQuotient`.
  - `\label{th4.1}(i)`: `eulerRieszC0BasisVec`, `eulerRieszC0Space_tendsto_expansion`,
    `eulerRieszC0Space_tendsto_expansion_coord`, `isMetricBasis_eulerRieszC0Space`.
  - `\label{th4.1}(ii)`: `eulerRieszCBasisVec`, `eulerRieszCLim`,
    `eulerRieszCSpace_tendsto_expansion`, `eulerRieszCSpace_tendsto_expansion_coord`,
    `isMetricBasis_eulerRieszCSpace`.

## Formalization notes

* In `\label{th4.1}` (line 235), the sign in the first branch ($0 \le k \le n$) is printed as
  `(-1)^{n-k}` with `n - j` in the Gamma denominator; since the diagonal $j = n$ has
  `(-1)^{n-k} \binom{n}{k}` while the $j = k$ term has `(-1)^{n-k} \binom{-\tau}{n-k}`, the
  alternating signs cancel to `(-1)^{n-k}` (which is exact!).
* In `\label{th4.1}(ii)` (line 240), the representation in `[c, \Delta^{(\tau)}, p]_{er}` is
  misprinted as $x = l e + \sum_{k=0}^\infty (\mu_k - l) b^{(k)}$, whereas the zeroth basis
  element stated on line 239 is $(\tilde{B}^{(\tau)})^{-1} e$ (not $e$). Since
  $\tilde{B}^{(\tau)} e \ne e$ in general, the true representation is
  $x = l (\tilde{B}^{(\tau)})^{-1} e + \sum_{k=0}^\infty (\mu_k - l) b^{(k)}(q)$;
  `not_eulerRieszCSpace_misprinted_expansion` refutes the $l e$ formula at
  $\tau = 1 / 2$, $q \equiv 1$, $p \equiv 1$, and $x = (\tilde{B}^{(1/2)})^{-1} e$.
-/

@[expose] public section

namespace Papers.arxiv_2301_05828

open Filter Topology SequenceSpace PaperLib.SequenceSpace
open scoped BigOperators Nat

/-! ### Section 1: Coordinates `μ_k(q)` and basis sequences `b^{(k)}(q)` -/

section BasisSequences

/-- The `k`-th coordinate functional `μ_k(q) = (B̃^(τ) x)_k` of a sequence `x`. -/
noncomputable def eulerRieszCoord (τ : ℝ) (q Q x : ℕ → ℝ) (k : ℕ) : ℝ :=
  matrixTransform (eulerRieszFracMatrix τ q Q) x k

theorem eulerRieszCoord_def (τ : ℝ) (q Q x : ℕ → ℝ) (k : ℕ) :
    eulerRieszCoord τ q Q x k = matrixTransform (eulerRieszFracMatrix τ q Q) x k := (rfl)

/-- Explicit double-sum formula for `μ_k(q) = (B̃^(τ) x)_k`. -/
theorem eulerRieszCoord_apply (τ : ℝ) (q Q x : ℕ → ℝ) (k : ℕ) :
    eulerRieszCoord τ q Q x k =
      ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.Icc j k,
        (-1 : ℝ) ^ (i - j) * (k.choose i : ℝ) * Ring.choose τ (i - j) *
          (q i * x j / (2 ^ k * Q k)) :=
  matrixTransform_eulerRieszFracMatrix_apply τ q Q x k

/-- The `k`-th Schauder basis sequence `b^{(k)}(q) = (b_n^{(k)}(q))_{n ∈ ℕ}` given by the `k`-th
column of `(B̃^(τ))⁻¹`. -/
noncomputable def eulerRieszBasisSeq (τ : ℝ) (q Q : ℕ → ℝ) (k n : ℕ) : ℝ :=
  eulerRieszFracInvMatrix τ q Q n k

theorem eulerRieszBasisSeq_def (τ : ℝ) (q Q : ℕ → ℝ) (k n : ℕ) :
    eulerRieszBasisSeq τ q Q k n = eulerRieszFracInvMatrix τ q Q n k := (rfl)

/-- Explicit formula for `b_n^{(k)}(q)` when `k ≤ n` (`\label{th4.1}`, first branch). -/
theorem eulerRieszBasisSeq_apply_of_le (τ : ℝ) (q Q : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) :
    eulerRieszBasisSeq τ q Q k n =
      ∑ j ∈ Finset.Icc k n,
        (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) * Ring.choose (-τ) (n - j) *
          (2 ^ k * Q k / q j) :=
  eulerRieszFracInvMatrix_apply_of_le τ q Q h

/-- Diagonal value `b_n^{(n)}(q) = 2^n Q_n / q_n` (`\label{th4.1}`, second branch). -/
@[simp]
theorem eulerRieszBasisSeq_diag (τ : ℝ) (q Q : ℕ → ℝ) (n : ℕ) :
    eulerRieszBasisSeq τ q Q n n = 2 ^ n * Q n / q n :=
  eulerRieszFracInvMatrix_diag τ q Q n

/-- Upper-triangular vanishing `b_n^{(k)}(q) = 0` for `k > n` (`\label{th4.1}`, third branch). -/
@[simp]
theorem eulerRieszBasisSeq_apply_of_gt (τ : ℝ) (q Q : ℕ → ℝ) {k n : ℕ} (h : n < k) :
    eulerRieszBasisSeq τ q Q k n = 0 :=
  eulerRieszFracInvMatrix_apply_of_gt τ q Q h

/-- Gamma-quotient formula for `b_n^{(k)}(q)` whenever `-τ` avoids `-1, -2, …`. -/
theorem eulerRieszBasisSeq_eq_gammaQuotient {τ : ℝ} (hτ : ¬ ∃ m : ℕ, -τ = -((m : ℝ) + 1))
    (q Q : ℕ → ℝ) (k n : ℕ) :
    eulerRieszBasisSeq τ q Q k n =
      if k ≤ n then
        ∑ j ∈ Finset.Icc k n,
          (-1 : ℝ) ^ (n - k) * (j.choose k : ℝ) *
            (Real.Gamma (-τ + 1) / (((n - j)! : ℝ) * Real.Gamma (-τ - (n - j : ℕ) + 1))) *
            (2 ^ k * Q k / q j)
      else 0 :=
  eulerRieszFracInvMatrix_eq_gammaQuotient hτ q Q n k

/-- `B̃^(τ) b^{(k)}(q) = e^{(k)}` for every `k ∈ ℕ`. -/
theorem matrixTransform_eulerRieszBasisSeq (τ : ℝ) {q Q : ℕ → ℝ}
    (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0) (k : ℕ) :
    matrixTransform (eulerRieszFracMatrix τ q Q) (eulerRieszBasisSeq τ q Q k) = unitSeq k :=
  matrixTransform_eulerRieszFracMatrix_inv_col τ hq hQ k

end BasisSequences

/-! ### Section 2: Schauder basis of `[c₀, Δ^(τ), p]_{er}` (`\label{th4.1}(i)`) -/

section C0SchauderBasis

variable (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0)
  {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p))

/-- The `k`-th Schauder basis vector `b^{(k)}(q)` bundled in `EulerRieszC0Space`. -/
noncomputable def eulerRieszC0BasisVec (k : ℕ) : EulerRieszC0Space τ hq hQ hp_pos hp_bdd :=
  (eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd).symm (maddoxC0BasisVec ℝ hp_pos hp_bdd k)

@[simp]
theorem eulerRieszC0BasisVec_toTarget (k : ℕ) :
    (eulerRieszC0BasisVec τ hq hQ hp_pos hp_bdd k).toTarget =
      maddoxC0BasisVec ℝ hp_pos hp_bdd k := by
  dsimp only [eulerRieszC0BasisVec]
  rw [eulerRieszC0SpaceEquiv_symm_apply]

/-- The underlying sequence of `eulerRieszC0BasisVec k` is `eulerRieszBasisSeq τ q Q k`. -/
theorem eulerRieszC0BasisVec_toSeq_apply (k n : ℕ) :
    matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
      (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxC0ToSeqLM ℝ hp_pos hp_bdd)
      (eulerRieszC0BasisVec τ hq hQ hp_pos hp_bdd k) n =
      eulerRieszBasisSeq τ q Q k n := by
  rw [matrixDomainToSeqLM_apply, eulerRieszC0BasisVec_toTarget,
    triMatrixInv_eulerRieszFracMatrix τ hq hQ]
  have hunit :
      (maddoxC0ToSeqLM ℝ hp_pos hp_bdd (maddoxC0BasisVec ℝ hp_pos hp_bdd k) : ℕ → ℝ) =
        unitSeq k := by
    ext j; rw [maddoxC0ToSeqLM_apply, maddoxC0BasisVec_apply]
  rw [hunit, matrixTransform_unitSeq, eulerRieszBasisSeq_def]

variable {τ} {hq} {hQ} {hp_pos} {hp_bdd}

/-- **Theorem 4.1(i) (metric expansion)**: every `x ∈ [c₀, Δ^(τ), p]_{er}` is the limit in the
paranorm metric of `∑_{k < s} μ_k(q) • b^{(k)}(q)` as `s → ∞`. -/
theorem eulerRieszC0Space_tendsto_expansion (x : EulerRieszC0Space τ hq hQ hp_pos hp_bdd) :
    Tendsto (fun s ↦
      ∑ k ∈ Finset.range s,
        eulerRieszCoord τ q Q
          (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
            (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
            (maddoxC0ToSeqLM ℝ hp_pos hp_bdd) x) k •
          eulerRieszC0BasisVec τ hq hQ hp_pos hp_bdd k) atTop (𝓝 x) := by
  let e := eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd
  have hcoord (k : ℕ) :
      eulerRieszCoord τ q Q
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxC0ToSeqLM ℝ hp_pos hp_bdd) x) k = (e x) k := by
    rw [eulerRieszCoord_def, matrixTransform_matrixDomainToSeqLM]
    simp [e, maddoxC0ToSeqLM_apply]
  simp_rw [hcoord]
  have hsymm_isom : Isometry e.symm := Isometry.of_dist_eq fun y1 y2 ↦ by
    rw [← (isometry_eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd).dist_eq,
      e.apply_symm_apply, e.apply_symm_apply]
  have hlim := (hsymm_isom.continuous.tendsto (e x)).comp (maddoxC0_tendsto_section (e x))
  rw [e.symm_apply_apply] at hlim
  refine hlim.congr fun s ↦ ?_
  dsimp only [Function.comp_apply, eulerRieszC0BasisVec]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul]

/-- **Theorem 4.1(i) (coordinatewise identity)**: for every `x` and `n`, the `n`-th coordinate of
`x` equals `∑_{k=0}^n μ_k(q) b_n^{(k)}(q)` (and hence the infinite sum `∑_k μ_k(q) b_n^{(k)}(q)`).
-/
theorem eulerRieszC0Space_coord_eq_sum {hq : ∀ k, q k ≠ 0} {hQ : ∀ k, Q k ≠ 0}
    (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      eulerRieszCoord τ q Q x k * eulerRieszBasisSeq τ q Q k n = x n := by
  have hleft := congrFun (matrixTransform_eulerRieszFracInvMatrix_left τ hq hQ x) n
  rw [(isLowerTriangularMatrix_eulerRieszFracInvMatrix τ q Q).matrixTransform_apply] at hleft
  simpa only [eulerRieszCoord_def, eulerRieszBasisSeq_def, mul_comm] using hleft

/-- **Theorem 4.1(i) (coordinatewise series convergence)**:
`lim_{s → ∞} ∑_{k < s} μ_k(q) b_n^{(k)}(q) = x_n`. -/
theorem eulerRieszC0Space_tendsto_expansion_coord {hq : ∀ k, q k ≠ 0} {hQ : ∀ k, Q k ≠ 0}
    (x : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun s ↦ ∑ k ∈ Finset.range s, eulerRieszCoord τ q Q x k * eulerRieszBasisSeq τ q Q k n)
      atTop (𝓝 (x n)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun s hs ↦ ?_
  rw [← Finset.sum_subset (Finset.range_mono hs)]
  · exact eulerRieszC0Space_coord_eq_sum (hq := hq) (hQ := hQ) x n
  · intro k _ hk_not
    rw [Finset.mem_range, not_lt] at hk_not
    rw [eulerRieszBasisSeq_apply_of_gt τ q Q (Nat.lt_of_succ_le hk_not), mul_zero]

variable (τ) (hq) (hQ) (hp_pos) (hp_bdd)

/-- **Theorem 4.1(i) (Schauder basis property)**: `(b^{(k)}(q))_{k ∈ ℕ}` is a metric Schauder
basis of `EulerRieszC0Space`, with unique coefficients `μ_k(q) = (B̃^(τ) x)_k`. -/
theorem isMetricBasis_eulerRieszC0Space :
    IsMetricBasis (𝕜 := ℝ) (eulerRieszC0BasisVec τ hq hQ hp_pos hp_bdd) := by
  let e := eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd
  have he_cont : Continuous e := (isometry_eulerRieszC0SpaceEquiv τ hq hQ hp_pos hp_bdd).continuous
  rw [isMetricBasis_def]
  intro x
  refine ⟨fun k ↦ eulerRieszCoord τ q Q
    (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
      (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxC0ToSeqLM ℝ hp_pos hp_bdd) x) k,
    eulerRieszC0Space_tendsto_expansion x, fun a ha ↦ ?_⟩
  have ha_maddox :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range n, a k • maddoxC0BasisVec ℝ hp_pos hp_bdd k)
        atTop (𝓝 (e x)) := by
    have h1 := (he_cont.tendsto x).comp ha
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, eulerRieszC0BasisVec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, e.apply_symm_apply]
  have hb := isMetricBasis_maddoxC0 (𝕜 := ℝ) (hp_pos := hp_pos) (hp_bdd := hp_bdd)
  rw [isMetricBasis_def] at hb
  obtain ⟨_, _, huniq⟩ := hb (e x)
  have hcoord (k : ℕ) :
      eulerRieszCoord τ q Q
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxC0ToSeqLM ℝ hp_pos hp_bdd) x) k = (e x) k := by
    rw [eulerRieszCoord_def, matrixTransform_matrixDomainToSeqLM]
    simp [e, maddoxC0ToSeqLM_apply]
  exact (huniq a ha_maddox).trans ((huniq _ (maddoxC0_tendsto_section (e x))).symm.trans
    (funext fun k ↦ (hcoord k).symm))

end C0SchauderBasis

/-! ### Section 3: Schauder basis of `[c, Δ^(τ), p]_{er}` (`\label{th4.1}(ii)`) -/

section CSchauderBasis

variable (τ : ℝ) {q Q : ℕ → ℝ} (hq : ∀ k, q k ≠ 0) (hQ : ∀ k, Q k ≠ 0)
  {p : ℕ → ℝ} (hp_pos : ∀ k, 0 < p k) (hp_bdd : BddAbove (Set.range p))

/-- The Schauder basis `((B̃^(τ))⁻¹ e, b^{(0)}(q), b^{(1)}(q), …)` bundled in `EulerRieszCSpace`. -/
noncomputable def eulerRieszCBasisVec (m : ℕ) : EulerRieszCSpace τ hq hQ hp_pos hp_bdd :=
  (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd).symm (maddoxCBasisVec ℝ hp_pos hp_bdd m)

@[simp]
theorem eulerRieszCBasisVec_toTarget (m : ℕ) :
    (eulerRieszCBasisVec τ hq hQ hp_pos hp_bdd m).toTarget =
      maddoxCBasisVec ℝ hp_pos hp_bdd m := by
  dsimp only [eulerRieszCBasisVec]
  rw [eulerRieszCSpaceEquiv_symm_apply]

/-- The `0`-th basis element of `EulerRieszCSpace` has underlying sequence `(B̃^(τ))⁻¹ e`. -/
theorem eulerRieszCBasisVec_zero_toSeq_apply (n : ℕ) :
    matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
      (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd)
      (eulerRieszCBasisVec τ hq hQ hp_pos hp_bdd 0) n =
      matrixTransform (eulerRieszFracInvMatrix τ q Q) (fun _ ↦ 1) n := by
  rw [matrixDomainToSeqLM_apply, eulerRieszCBasisVec_toTarget,
    triMatrixInv_eulerRieszFracMatrix τ hq hQ]
  congr 1
  ext k
  rw [maddoxCToSeqLM_apply, maddoxCBasisVec_zero, maddoxCConstOne_apply]

/-- The `(k + 1)`-st basis element of `EulerRieszCSpace` has underlying sequence `b^{(k)}(q)`. -/
theorem eulerRieszCBasisVec_succ_toSeq_apply (k n : ℕ) :
    matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
      (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ) (maddoxCToSeqLM ℝ hp_pos hp_bdd)
      (eulerRieszCBasisVec τ hq hQ hp_pos hp_bdd (k + 1)) n =
      eulerRieszBasisSeq τ q Q k n := by
  rw [matrixDomainToSeqLM_apply, eulerRieszCBasisVec_toTarget,
    triMatrixInv_eulerRieszFracMatrix τ hq hQ]
  have hunit :
      (maddoxCToSeqLM ℝ hp_pos hp_bdd (maddoxCBasisVec ℝ hp_pos hp_bdd (k + 1)) : ℕ → ℝ) =
        unitSeq k := by
    ext j; simp [maddoxCToSeqLM_apply, unitSeq_apply]
  rw [hunit, matrixTransform_unitSeq, eulerRieszBasisSeq_def]

variable {τ} {hq} {hQ} {hp_pos} {hp_bdd}

/-- The asymptotic coordinate limit `l = lim_{k → ∞} μ_k(q)` of an element `x` of
`EulerRieszCSpace`. -/
noncomputable def eulerRieszCLim (x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd) : ℝ :=
  maddoxCLim ((eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd) x)

/-- `eulerRieszCLim x` satisfies `lim_{k → ∞} |μ_k(q) - l|^{p_k} = 0`. -/
theorem eulerRieszCLim_tendsto_rpow (x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :
    Tendsto (fun k ↦
      |eulerRieszCoord τ q Q
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxCToSeqLM ℝ hp_pos hp_bdd) x) k - eulerRieszCLim x| ^ p k) atTop (𝓝 0) := by
  have h := tendsto_rpow_sub_maddoxCLim (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd x)
  refine h.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, eulerRieszCoord_def, matrixTransform_matrixDomainToSeqLM, eulerRieszCLim]
  simp [maddoxCToSeqLM_apply]

/-- `eulerRieszCLim x` is the limit `lim_{k → ∞} μ_k(q)` in `ℝ`. -/
theorem eulerRieszCLim_tendsto (x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :
    Tendsto (fun k ↦ eulerRieszCoord τ q Q
      (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
        (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
        (maddoxCToSeqLM ℝ hp_pos hp_bdd) x) k) atTop (𝓝 (eulerRieszCLim x)) := by
  have h := tendsto_maddoxCLim (eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd x)
  refine h.congr fun k ↦ ?_
  rw [eulerRieszCoord_def, matrixTransform_matrixDomainToSeqLM]
  simp [maddoxCToSeqLM_apply]

/-- **Theorem 4.1(ii) (metric expansion)**: every `x ∈ [c, Δ^(τ), p]_{er}` is the limit in the
paranorm metric of `l • (B̃^(τ))⁻¹ e + ∑_{k < s} (μ_k(q) - l) • b^{(k)}(q)` as `s → ∞`. -/
theorem eulerRieszCSpace_tendsto_expansion (x : EulerRieszCSpace τ hq hQ hp_pos hp_bdd) :
    Tendsto (fun s ↦
      eulerRieszCLim x • eulerRieszCBasisVec τ hq hQ hp_pos hp_bdd 0 +
        ∑ k ∈ Finset.range s,
          (eulerRieszCoord τ q Q
            (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
              (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
              (maddoxCToSeqLM ℝ hp_pos hp_bdd) x) k - eulerRieszCLim x) •
            eulerRieszCBasisVec τ hq hQ hp_pos hp_bdd (k + 1)) atTop (𝓝 x) := by
  let e := eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd
  have hsymm_isom : Isometry e.symm := Isometry.of_dist_eq fun y1 y2 ↦ by
    rw [← (isometry_eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd).dist_eq,
      e.apply_symm_apply, e.apply_symm_apply]
  have hlim := ((hsymm_isom.continuous.tendsto (e x)).comp (maddoxC_tendsto_expansion (e x))).comp
    (tendsto_add_atTop_nat 1)
  rw [e.symm_apply_apply] at hlim
  have hcoord (k : ℕ) :
      eulerRieszCoord τ q Q
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxCToSeqLM ℝ hp_pos hp_bdd) x) k = (e x) k := by
    rw [eulerRieszCoord_def, matrixTransform_matrixDomainToSeqLM]
    simp [e, maddoxCToSeqLM_apply]
  refine hlim.congr fun s ↦ ?_
  dsimp only [Function.comp_apply, eulerRieszCBasisVec, eulerRieszCLim]
  rw [Finset.sum_range_succ', add_comm, map_add, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, hcoord k]

/-- **Theorem 4.1(ii) (coordinatewise identity)**: for every `x`, `l`, and `n`, the `n`-th
coordinate of `x` equals
`l ((B̃^(τ))⁻¹ e)_n + ∑_{k=0}^n (μ_k(q) - l) b_n^{(k)}(q)`. -/
theorem eulerRieszCSpace_coord_eq_sum {hq : ∀ k, q k ≠ 0} {hQ : ∀ k, Q k ≠ 0}
    (x : ℕ → ℝ) (l : ℝ) (n : ℕ) :
    l * matrixTransform (eulerRieszFracInvMatrix τ q Q) (fun _ ↦ 1) n +
      ∑ k ∈ Finset.range (n + 1),
        (eulerRieszCoord τ q Q x k - l) * eulerRieszBasisSeq τ q Q k n = x n := by
  rw [(isLowerTriangularMatrix_eulerRieszFracInvMatrix τ q Q).matrixTransform_apply]
  simp_rw [mul_one, ← eulerRieszBasisSeq_def, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [eulerRieszC0Space_coord_eq_sum (hq := hq) (hQ := hQ) x n]
  ring

/-- **Theorem 4.1(ii) (coordinatewise series convergence)**:
`lim_{s → ∞} (l ((B̃^(τ))⁻¹ e)_n + ∑_{k < s} (μ_k(q) - l) b_n^{(k)}(q)) = x_n`. -/
theorem eulerRieszCSpace_tendsto_expansion_coord {hq : ∀ k, q k ≠ 0} {hQ : ∀ k, Q k ≠ 0}
    (x : ℕ → ℝ) (l : ℝ) (n : ℕ) :
    Tendsto (fun s ↦
      l * matrixTransform (eulerRieszFracInvMatrix τ q Q) (fun _ ↦ 1) n +
        ∑ k ∈ Finset.range s,
          (eulerRieszCoord τ q Q x k - l) * eulerRieszBasisSeq τ q Q k n)
      atTop (𝓝 (x n)) := by
  refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun s hs ↦ ?_
  rw [← Finset.sum_subset (Finset.range_mono hs)]
  · exact eulerRieszCSpace_coord_eq_sum (hq := hq) (hQ := hQ) x l n
  · intro k _ hk_not
    rw [Finset.mem_range, not_lt] at hk_not
    rw [eulerRieszBasisSeq_apply_of_gt τ q Q (Nat.lt_of_succ_le hk_not), mul_zero]

variable (τ) (hq) (hQ) (hp_pos) (hp_bdd)

/-- **Theorem 4.1(ii) (Schauder basis property)**: `((B̃^(τ))⁻¹ e, b^{(0)}(q), b^{(1)}(q), …)` is
a metric Schauder basis of `EulerRieszCSpace`, with unique coefficients
`(l, μ_0(q) - l, μ_1(q) - l, …)` where `l = lim_{k → ∞} μ_k(q)`. -/
theorem isMetricBasis_eulerRieszCSpace :
    IsMetricBasis (𝕜 := ℝ) (eulerRieszCBasisVec τ hq hQ hp_pos hp_bdd) := by
  let e := eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd
  have he_cont : Continuous e := (isometry_eulerRieszCSpaceEquiv τ hq hQ hp_pos hp_bdd).continuous
  rw [isMetricBasis_def]
  intro x
  let coeff : ℕ → ℝ := fun m ↦ match m with
    | 0 => eulerRieszCLim x
    | k + 1 => eulerRieszCoord τ q Q
        (matrixDomainToSeqLM (eulerRieszFracMatrix τ q Q)
          (isTriangleMatrix_eulerRieszFracMatrix τ hq hQ)
          (maddoxCToSeqLM ℝ hp_pos hp_bdd) x) k - eulerRieszCLim x
  have hcoeff_tend : Tendsto (fun n ↦ ∑ m ∈ Finset.range n,
      coeff m • eulerRieszCBasisVec τ hq hQ hp_pos hp_bdd m) atTop (𝓝 x) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (eulerRieszCSpace_tendsto_expansion x).congr fun s ↦ ?_
    rw [Finset.sum_range_succ', add_comm]
  refine ⟨coeff, hcoeff_tend, fun a ha ↦ ?_⟩
  have ha_maddox :
      Tendsto (fun n ↦ ∑ m ∈ Finset.range n, a m • maddoxCBasisVec ℝ hp_pos hp_bdd m)
        atTop (𝓝 (e x)) := by
    have h1 := (he_cont.tendsto x).comp ha
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, eulerRieszCBasisVec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, e.apply_symm_apply]
  have hb := isMetricBasis_maddoxC (𝕜 := ℝ) (hp_pos := hp_pos) (hp_bdd := hp_bdd)
  rw [isMetricBasis_def] at hb
  obtain ⟨_, _, huniq⟩ := hb (e x)
  exact (huniq a ha_maddox).trans ((huniq coeff (by
    have h1 := (he_cont.tendsto x).comp hcoeff_tend
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, eulerRieszCBasisVec]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, e.apply_symm_apply])).symm)

end CSchauderBasis

/-! ### Section 4: Counterexample for the misprinted `l e` term in Theorem 4.1(ii) -/

section BasisCounterexamples

/-- **Counterexample for `l e`**: in Theorem 4.1(ii) (`main.tex` line 240), the representation in
`[c, Δ^(τ), p]_{er}` is misprinted as `x = l e + ∑_k (μ_k - l) b^{(k)}`. At `τ = 1 / 2`, `q _ = 1`,
`Q = rieszPartialSum q`, `p _ = 1`, and `x = (B̃^(1/2))⁻¹ e`, we have `μ_k = 1` for all `k` and
`l = 1`, so the misprinted formula gives `e` (whose coordinate `1` equals `1`), whereas
`x 1 = -1 / 2 + 4 = 7 / 2 ≠ 1`. -/
theorem not_eulerRieszCSpace_misprinted_expansion :
    let τ : ℝ := 1 / 2
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let x : ℕ → ℝ := matrixTransform (eulerRieszFracInvMatrix τ q Q) (fun _ ↦ 1)
    let l : ℝ := 1
    (∀ k, eulerRieszCoord τ q Q x k = l) ∧
      (∀ s n : ℕ,
        l * (1 : ℝ) + ∑ k ∈ Finset.range s,
          (eulerRieszCoord τ q Q x k - l) * eulerRieszBasisSeq τ q Q k n = 1) ∧
      x 1 = 7 / 2 := by
  intro τ q Q x l
  have hq : ∀ k, q k ≠ 0 := fun _ ↦ one_ne_zero
  have hQ : ∀ k, Q k ≠ 0 := rieszPartialSum_ne_zero fun _ ↦ zero_lt_one
  have hcoord : ∀ k, eulerRieszCoord τ q Q x k = l := fun k ↦ by
    dsimp only [eulerRieszCoord, x]
    rw [matrixTransform_eulerRieszFracMatrix_right τ hq hQ]
  refine ⟨hcoord, fun s n ↦ ?_, ?_⟩
  · simp [hcoord, l]
  · dsimp only [x]
    rw [(isLowerTriangularMatrix_eulerRieszFracInvMatrix τ q Q).matrixTransform_apply]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h10 := eulerRieszFracInvMatrix_half_constOne_one_zero
    dsimp only at h10
    have h11 : eulerRieszFracInvMatrix τ q Q 1 1 = 4 := by
      dsimp only [τ, q, Q]
      rw [eulerRieszFracInvMatrix_diag, rieszPartialSum_constOne]
      norm_num
    dsimp only [τ, q, Q] at h10 ⊢
    rw [h10, h11]
    norm_num

/-- **Counterexample (series divergence at coordinate `1`)**: the misprinted `l e` series in
Theorem 4.1(ii) (`main.tex` line 240) does not converge to `x 1` at `τ = 1 / 2`, `q _ = 1`,
`Q = rieszPartialSum q`, `x = (B̃^(1/2))⁻¹ e`, and `l = 1`. -/
theorem not_eulerRieszCSpace_misprinted_expansion_seq_tendsto :
    let τ : ℝ := 1 / 2
    let q : ℕ → ℝ := fun _ ↦ 1
    let Q : ℕ → ℝ := rieszPartialSum q
    let x : ℕ → ℝ := matrixTransform (eulerRieszFracInvMatrix τ q Q) (fun _ ↦ 1)
    let l : ℝ := 1
    ¬ Tendsto (fun s ↦ l * (1 : ℝ) + ∑ k ∈ Finset.range s,
      (eulerRieszCoord τ q Q x k - l) * eulerRieszBasisSeq τ q Q k 1) atTop (𝓝 (x 1)) := by
  intro τ q Q x l hlim
  obtain ⟨_, hconst, hx1⟩ := not_eulerRieszCSpace_misprinted_expansion
  have hlim1 : Tendsto (fun s ↦ l * (1 : ℝ) + ∑ k ∈ Finset.range s,
      (eulerRieszCoord τ q Q x k - l) * eulerRieszBasisSeq τ q Q k 1) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds.congr fun s ↦ (hconst s 1).symm
  have heq : x 1 = 1 := tendsto_nhds_unique hlim hlim1
  linarith

/-- Concrete non-degenerate intended-domain witness instantiating Theorem 4.1(i)–(ii) at
`τ = 1 / 2`, `q _ = 1`, `Q = rieszPartialSum q`, and `p k = 1 + 1 / (k + 2)`. -/
theorem isMetricBasis_witness :
    IsMetricBasis (𝕜 := ℝ)
      (eulerRieszCBasisVec (1 / 2) (fun _ ↦ one_ne_zero)
        witnessQ_ne_zero witnessExp_pos witnessExp_bddAbove) ∧
      IsMetricBasis (𝕜 := ℝ)
        (eulerRieszC0BasisVec (1 / 2) (fun _ ↦ one_ne_zero)
          witnessQ_ne_zero witnessExp_pos witnessExp_bddAbove) :=
  ⟨isMetricBasis_eulerRieszCSpace (1 / 2) (fun _ ↦ one_ne_zero)
      witnessQ_ne_zero witnessExp_pos witnessExp_bddAbove,
    isMetricBasis_eulerRieszC0Space (1 / 2) (fun _ ↦ one_ne_zero)
      witnessQ_ne_zero witnessExp_pos witnessExp_bddAbove⟩

end BasisCounterexamples

end Papers.arxiv_2301_05828
