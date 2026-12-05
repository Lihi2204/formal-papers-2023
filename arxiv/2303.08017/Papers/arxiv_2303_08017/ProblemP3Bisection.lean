module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christo Kurisummoottil Thomas and Walid Saad, "Reliable Beamforming at Terahertz Bands: Are Causal
Representations the Way Forward?", arXiv:2303.08017 (v1), https://arxiv.org/abs/2303.08017v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_08017.GeneralizedEigenvector
public import Papers.arxiv_2303_08017.SemanticInformation
public import Papers.arxiv_2303_08017.SystemModel
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Max-Min Causal Representation Subproblem $\mathcal{P}_3$, Bisection Solver, and THz MIMO Benchmark

This module formalizes the max-min causal representation subproblem $\mathcal{P}_3$ (`eq_P3`,
Eq. (11)), positive semidefiniteness of the rank-1 SDP lifting $\widehat{\boldsymbol{Z}}_k =
\boldsymbol{z}_k \boldsymbol{z}_k^H$, Algorithm 1 (`alg_ta_CSG`) bisection bracketing and
quantitative convergence from Section 3.2 of C. K. Thomas and W. Saad, *"Reliable Beamforming at
Terahertz Bands: Are Causal Representations the Way Forward?"* (`arXiv:2303.08017v1`), the
receive-combiner generalized Rayleigh quotient calculus stationarity derivation of Theorem 1
(`main.tex:475`), and concrete terahertz MIMO generalized-eigenvector benchmarks including a
strict-subspace ($N = 2, D = 1 < N, K = 3$) dominant-GEV witness.

## Main declarations

- `Papers.arxiv_2303_08017.IsP3Feasible`, `Papers.arxiv_2303_08017.IsP3Feasible.mono_alpha`,
  `Papers.arxiv_2303_08017.isP3Feasible_iff_le_inf'`: epigraph feasibility predicate for
  subproblem $\mathcal{P}_3$ (`eq_P3`, Eq. (11)), downward monotonicity in $\alpha$, and
  equivalence with the minimum user semantic information $\min_k \mathbb{E}_{q_k}[S_k]$.
- `Papers.arxiv_2303_08017.star_dotProduct_causalOuterMatrix_mulVec`,
  `Papers.arxiv_2303_08017.re_star_dotProduct_causalOuterMatrix_mulVec_nonneg`: rank-1 quadratic
  factorization and positive semidefiniteness of the SDP lifting
  $\widehat{\boldsymbol{Z}}_k = \boldsymbol{z}_k \boldsymbol{z}_k^H$ (Section 3.2, line 488).
- `Papers.arxiv_2303_08017.bisectionMid`, `Papers.arxiv_2303_08017.bisectionStep`,
  `Papers.arxiv_2303_08017.bisectionIter`, `Papers.arxiv_2303_08017.bisectionIter_width`,
  `Papers.arxiv_2303_08017.bisectionIter_bounds`,
  `Papers.arxiv_2303_08017.bisectionIter_invariant`,
  `Papers.arxiv_2303_08017.bisectionIter_dist_le_of_threshold`: Algorithm 1 (`alg_ta_CSG`,
  lines 503–517) bisection step, $n$-step iteration, exact interval-width halving
  $(\alpha^u_0 - \alpha^l_0)/2^n$, nested bracket ordering, feasibility bracketing invariant, and
  quantitative convergence to any threshold $\alpha^*$.
- `Papers.arxiv_2303_08017.hasDerivAt_hermitian_quadForm_dir`,
  `Papers.arxiv_2303_08017.hasDerivAt_rayleighQuotient_dir`,
  `Papers.arxiv_2303_08017.hasDerivAt_rayleighQuotient_eq_zero_iff_isGeneralizedEigenvector`:
  real directional calculus derivation of the receive-combiner generalized eigenvector stationarity
  equation $\boldsymbol{S}\boldsymbol{w} = \mu \boldsymbol{I}\boldsymbol{w}$ (`main.tex:475`).
- `Papers.arxiv_2303_08017.benchmarkRBar`, `Papers.arxiv_2303_08017.benchmarkR`,
  `Papers.arxiv_2303_08017.benchmark_isGeneralizedEigenvector_tx`,
  `Papers.arxiv_2303_08017.benchmark_isColumnwiseGEV_rx`,
  `Papers.arxiv_2303_08017.benchmark_isDominantColumnwiseGEV_rx`,
  `Papers.arxiv_2303_08017.benchmark_isDominantColumnwiseGEV_rx_strict_subspace`,
  `Papers.arxiv_2303_08017.benchmark_p2SignalTerm_pos`: concrete terahertz MIMO benchmarks
  verifying the GEV, dominant-GEV (including strict-subspace $D = 1 < N = 2$), signal-objective,
  and zero-forcing properties.

## Source correspondence

- Theorem 1 receive-combiner GEV derivation,  (`main.tex`, line 475) ↔
  `Papers.arxiv_2303_08017.hasDerivAt_hermitian_quadForm_dir`,
  `Papers.arxiv_2303_08017.hasDerivAt_rayleighQuotient_dir`,
  `Papers.arxiv_2303_08017.hasDerivAt_rayleighQuotient_eq_zero_iff_isGeneralizedEigenvector`,
  `Papers.arxiv_2303_08017.benchmark_isDominantColumnwiseGEV_rx_strict_subspace`
- Equation (11),  (lines 480–488) ↔ `Papers.arxiv_2303_08017.IsP3Feasible`,
  `Papers.arxiv_2303_08017.IsP3Feasible.mono_alpha`,
  `Papers.arxiv_2303_08017.isP3Feasible_iff_le_inf'`,
  `Papers.arxiv_2303_08017.star_dotProduct_causalOuterMatrix_mulVec`,
  `Papers.arxiv_2303_08017.re_star_dotProduct_causalOuterMatrix_mulVec_nonneg`
- Algorithm 1,  (lines 503–517) ↔ `Papers.arxiv_2303_08017.bisectionMid`,
  `Papers.arxiv_2303_08017.bisectionStep`, `Papers.arxiv_2303_08017.bisectionIter`,
  `Papers.arxiv_2303_08017.bisectionIter_width`,
  `Papers.arxiv_2303_08017.bisectionIter_bounds`,
  `Papers.arxiv_2303_08017.bisectionIter_invariant`,
  `Papers.arxiv_2303_08017.bisectionIter_dist_le_of_threshold`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_08017

open Matrix
open scoped ComplexOrder

/-! ### Problem $\mathcal{P}_3$, SDP rank-1 lifting, and Algorithm 1 bisection -/

section ProblemP3AndBisection

/-- Epigraph feasibility predicate for the max-min causal representation subproblem
$\mathcal{P}_3$ (`eq_P3`, Eq. (11), lines 480–486): for every user $k$, the semantic reliability
probability $p(E(\boldsymbol{z}_k, \widehat{\boldsymbol{z}}_k) < \delta)$ is at least $1 - \epsilon$
and the expected semantic information $\mathbb{E}_{q_k} S_k(\boldsymbol{z}_k; \boldsymbol{y}_k)$ is
at least the auxiliary threshold $\alpha$. -/
def IsP3Feasible {κ : Type*} (relProb expectedSemInfo : κ → ℝ) (eps alpha : ℝ) : Prop :=
  (∀ k, 1 - eps ≤ relProb k) ∧ (∀ k, alpha ≤ expectedSemInfo k)

theorem isP3Feasible_def {κ : Type*} (relProb expectedSemInfo : κ → ℝ) (eps alpha : ℝ) :
    IsP3Feasible relProb expectedSemInfo eps alpha ↔
      (∀ k, 1 - eps ≤ relProb k) ∧ (∀ k, alpha ≤ expectedSemInfo k) := by
  rfl

@[simp, grind =]
theorem isP3Feasible_iff {κ : Type*} (relProb expectedSemInfo : κ → ℝ) (eps alpha : ℝ) :
    IsP3Feasible relProb expectedSemInfo eps alpha ↔
      (∀ k, 1 - eps ≤ relProb k) ∧ (∀ k, alpha ≤ expectedSemInfo k) := by
  rfl

/-- Downward monotonicity of $\mathcal{P}_3$ feasibility in the auxiliary max-min target $\alpha$:
if $\alpha$ is feasible and $\alpha' \le \alpha$, then $\alpha'$ is also feasible. -/
theorem IsP3Feasible.mono_alpha {κ : Type*} {relProb expectedSemInfo : κ → ℝ}
    {eps alpha alpha' : ℝ} (h : alpha' ≤ alpha)
    (hFeas : IsP3Feasible relProb expectedSemInfo eps alpha) :
    IsP3Feasible relProb expectedSemInfo eps alpha' := by
  exact ⟨hFeas.1, fun k ↦ h.trans (hFeas.2 k)⟩

/-- **Max-min epigraph equivalence for Problem $\mathcal{P}_3$** (`eq_P3`, Eq. (11)): for a
nonempty finite user set $\mathcal{K}$, a threshold $\alpha$ satisfies `IsP3Feasible` if and only
if the reliability constraint holds for all users and $\alpha$ is bounded above by the minimum
expected semantic information $\min_{k \in \mathcal{K}} \mathbb{E}_{q_k} S_k(\boldsymbol{z}_k;
\boldsymbol{y}_k)$. -/
theorem isP3Feasible_iff_le_inf' {κ : Type*} [Fintype κ] [Nonempty κ]
    (relProb expectedSemInfo : κ → ℝ) (eps alpha : ℝ) :
    IsP3Feasible relProb expectedSemInfo eps alpha ↔
      (∀ k, 1 - eps ≤ relProb k) ∧
        alpha ≤ Finset.univ.inf' Finset.univ_nonempty expectedSemInfo := by
  rw [isP3Feasible_iff, Finset.le_inf'_iff]
  simp

/-- **Factorization of the Hermitian quadratic form of the SDP rank-1 lifting**
$\widehat{\boldsymbol{Z}}_k = \boldsymbol{z}_k \boldsymbol{z}_k^H$ (Section 3.2, line 488): for
any complex vector $\boldsymbol{v} \in \mathbb{C}^D$,
$\boldsymbol{v}^H (\boldsymbol{z}_k \boldsymbol{z}_k^H) \boldsymbol{v} =
(\boldsymbol{z}_k^T \boldsymbol{v})^* (\boldsymbol{z}_k^T \boldsymbol{v})$. -/
theorem star_dotProduct_causalOuterMatrix_mulVec {d : Type*} [Fintype d]
    (z_k : d → ℝ) (v : d → ℂ) :
    star v ⬝ᵥ (causalOuterMatrix z_k *ᵥ v) =
      star (toComplexVec z_k ⬝ᵥ v) * (toComplexVec z_k ⬝ᵥ v) := by
  simp only [dotProduct, mulVec, causalOuterMatrix_apply, toComplexVec_apply, Pi.star_apply,
    Complex.star_def, map_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Positive semidefiniteness of the SDP rank-1 lifting**
$\widehat{\boldsymbol{Z}}_k = \boldsymbol{z}_k \boldsymbol{z}_k^H$ (Section 3.2, line 488): for
every vector $\boldsymbol{v} \in \mathbb{C}^D$, the real part of the quadratic form
$\boldsymbol{v}^H \widehat{\boldsymbol{Z}}_k \boldsymbol{v}$ is nonnegative. -/
theorem re_star_dotProduct_causalOuterMatrix_mulVec_nonneg {d : Type*} [Fintype d]
    (z_k : d → ℝ) (v : d → ℂ) :
    0 ≤ (star v ⬝ᵥ (causalOuterMatrix z_k *ᵥ v)).re := by
  rw [star_dotProduct_causalOuterMatrix_mulVec]
  set s : ℂ := toComplexVec z_k ⬝ᵥ v
  have hRe : (star s * s).re = s.re * s.re + s.im * s.im := by
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hRe]
  exact add_nonneg (mul_self_nonneg s.re) (mul_self_nonneg s.im)

/-- Midpoint $\alpha^{\mathrm{mid}} = \frac{\alpha^l + \alpha^u}{2}$ of a bisection interval
$s = (\alpha^l, \alpha^u)$ in Algorithm 1 (`alg_ta_CSG`, line 509). -/
noncomputable def bisectionMid (s : ℝ × ℝ) : ℝ :=
  (s.1 + s.2) / 2

theorem bisectionMid_def (s : ℝ × ℝ) :
    bisectionMid s = (s.1 + s.2) / 2 := by
  rfl

@[simp, grind =]
theorem bisectionMid_mk (l u : ℝ) :
    bisectionMid (l, u) = (l + u) / 2 := by
  rfl

/-- Single bisection update step of Algorithm 1 (`alg_ta_CSG`, lines 509–515): if the midpoint
$\alpha^{\mathrm{mid}}$ is feasible for Problem $\mathcal{P}_3$, update the lower bracket
$\alpha^l \leftarrow \alpha^{\mathrm{mid}}$; otherwise update the upper bracket
$\alpha^u \leftarrow \alpha^{\mathrm{mid}}$. -/
noncomputable def bisectionStep (feasible : ℝ → Bool) (s : ℝ × ℝ) : ℝ × ℝ :=
  if feasible (bisectionMid s) then (bisectionMid s, s.2) else (s.1, bisectionMid s)

theorem bisectionStep_def (feasible : ℝ → Bool) (s : ℝ × ℝ) :
    bisectionStep feasible s =
      if feasible (bisectionMid s) then (bisectionMid s, s.2) else (s.1, bisectionMid s) := by
  rfl

@[simp, grind =]
theorem bisectionStep_of_true {feasible : ℝ → Bool} {s : ℝ × ℝ}
    (h : feasible (bisectionMid s) = true) :
    bisectionStep feasible s = (bisectionMid s, s.2) := by
  simp [bisectionStep, h]

@[simp, grind =]
theorem bisectionStep_of_false {feasible : ℝ → Bool} {s : ℝ × ℝ}
    (h : feasible (bisectionMid s) = false) :
    bisectionStep feasible s = (s.1, bisectionMid s) := by
  simp [bisectionStep, h]

/-- Each bisection step of Algorithm 1 halves the interval width $\alpha^u - \alpha^l$. -/
theorem bisectionStep_width (feasible : ℝ → Bool) (s : ℝ × ℝ) :
    (bisectionStep feasible s).2 - (bisectionStep feasible s).1 = (s.2 - s.1) / 2 := by
  rw [bisectionStep_def, bisectionMid_def]
  split_ifs <;> ring

/-- Each bisection step of Algorithm 1 preserves ordered brackets $\alpha^l \le \alpha^u$ and
nested inclusion inside the previous interval. -/
theorem bisectionStep_bounds (feasible : ℝ → Bool) {s : ℝ × ℝ} (hs : s.1 ≤ s.2) :
    s.1 ≤ (bisectionStep feasible s).1 ∧
      (bisectionStep feasible s).1 ≤ (bisectionStep feasible s).2 ∧
      (bisectionStep feasible s).2 ≤ s.2 := by
  rw [bisectionStep_def, bisectionMid_def]
  split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- Each bisection step of Algorithm 1 preserves the feasibility bracketing invariant
`feasible s.1 = true ∧ feasible s.2 = false`. -/
theorem bisectionStep_invariant (feasible : ℝ → Bool) {s : ℝ × ℝ}
    (hL : feasible s.1 = true) (hU : feasible s.2 = false) :
    feasible (bisectionStep feasible s).1 = true ∧
      feasible (bisectionStep feasible s).2 = false := by
  rw [bisectionStep_def]
  split_ifs with hMid
  · exact ⟨hMid, hU⟩
  · exact ⟨hL, Bool.eq_false_iff.mpr hMid⟩

/-- The $n$-step iterated bisection state $(\alpha^l_n, \alpha^u_n)$ of Algorithm 1
(`alg_ta_CSG`, lines 508–515). -/
noncomputable def bisectionIter (feasible : ℝ → Bool) (n : ℕ) (s₀ : ℝ × ℝ) : ℝ × ℝ :=
  (bisectionStep feasible)^[n] s₀

theorem bisectionIter_def (feasible : ℝ → Bool) (n : ℕ) (s₀ : ℝ × ℝ) :
    bisectionIter feasible n s₀ = (bisectionStep feasible)^[n] s₀ := by
  rfl

@[simp, grind =]
theorem bisectionIter_zero (feasible : ℝ → Bool) (s₀ : ℝ × ℝ) :
    bisectionIter feasible 0 s₀ = s₀ := by
  rfl

theorem bisectionIter_succ' (feasible : ℝ → Bool) (n : ℕ) (s₀ : ℝ × ℝ) :
    bisectionIter feasible (n + 1) s₀ =
      bisectionStep feasible (bisectionIter feasible n s₀) := by
  exact Function.iterate_succ_apply' (bisectionStep feasible) n s₀

/-- **Exact interval-width halving after $n$ iterations of Algorithm 1** (`alg_ta_CSG`):
$\alpha^u_n - \alpha^l_n = \frac{\alpha^u_0 - \alpha^l_0}{2^n}$. -/
theorem bisectionIter_width (feasible : ℝ → Bool) (n : ℕ) (s₀ : ℝ × ℝ) :
    (bisectionIter feasible n s₀).2 - (bisectionIter feasible n s₀).1 =
      (s₀.2 - s₀.1) / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [bisectionIter_succ', bisectionStep_width, ih, pow_succ, div_div]

/-- **Bracket ordering and nesting for Algorithm 1** (`alg_ta_CSG`): if the initial interval
satisfies $\alpha^l_0 \le \alpha^u_0$, then after $n$ bisection steps
$\alpha^l_0 \le \alpha^l_n \le \alpha^u_n \le \alpha^u_0$. -/
theorem bisectionIter_bounds (feasible : ℝ → Bool) (n : ℕ) {s₀ : ℝ × ℝ}
    (h₀ : s₀.1 ≤ s₀.2) :
    s₀.1 ≤ (bisectionIter feasible n s₀).1 ∧
      (bisectionIter feasible n s₀).1 ≤ (bisectionIter feasible n s₀).2 ∧
      (bisectionIter feasible n s₀).2 ≤ s₀.2 := by
  induction n with
  | zero =>
    exact ⟨le_rfl, h₀, le_rfl⟩
  | succ n ih =>
    rw [bisectionIter_succ']
    obtain ⟨hL, hMid, hU⟩ := bisectionStep_bounds feasible ih.2.1
    exact ⟨ih.1.trans hL, hMid, hU.trans ih.2.2⟩

/-- **Feasibility bracketing invariant for Algorithm 1** (`alg_ta_CSG`): if the initial lower
bound $\alpha^l_0$ is feasible and the initial upper bound $\alpha^u_0$ is infeasible, then for
every iteration $n \in \mathbb{N}$, $\alpha^l_n$ remains feasible and $\alpha^u_n$ remains
infeasible. -/
theorem bisectionIter_invariant (feasible : ℝ → Bool) (n : ℕ) {s₀ : ℝ × ℝ}
    (hL : feasible s₀.1 = true) (hU : feasible s₀.2 = false) :
    feasible (bisectionIter feasible n s₀).1 = true ∧
      feasible (bisectionIter feasible n s₀).2 = false := by
  induction n with
  | zero =>
    exact ⟨hL, hU⟩
  | succ n ih =>
    rw [bisectionIter_succ']
    exact bisectionStep_invariant feasible ih.1 ih.2

/-- **Quantitative convergence of Algorithm 1** (`alg_ta_CSG`, lines 503–517): for any feasibility
threshold $\alpha^*$ bracketed by $\alpha^l_0 \le \alpha^* < \alpha^u_0$ under the downward-monotone
oracle $\alpha \mapsto \mathbf{1}_{\alpha \le \alpha^*}$, after $n$ bisection iterations the bracket
contains $\alpha^*$ and the lower-endpoint error satisfies
$\alpha^* - \alpha^l_n \le (\alpha^u_0 - \alpha^l_0) / 2^n$. -/
theorem bisectionIter_dist_le_of_threshold (αStar : ℝ) {s₀ : ℝ × ℝ}
    (hL : s₀.1 ≤ αStar) (hU : αStar < s₀.2) (n : ℕ) :
    let feasible : ℝ → Bool := fun α ↦ decide (α ≤ αStar)
    (bisectionIter feasible n s₀).1 ≤ αStar ∧
      αStar < (bisectionIter feasible n s₀).2 ∧
      αStar - (bisectionIter feasible n s₀).1 ≤ (s₀.2 - s₀.1) / (2 : ℝ) ^ n := by
  intro feasible
  have hL' : feasible s₀.1 = true := by simp [feasible, hL]
  have hU' : feasible s₀.2 = false := by simp [feasible, not_le.mpr hU]
  obtain ⟨hLn, hUn⟩ := bisectionIter_invariant feasible n hL' hU'
  have h1 : (bisectionIter feasible n s₀).1 ≤ αStar := by
    simpa [feasible] using hLn
  have h2 : αStar < (bisectionIter feasible n s₀).2 := by
    have hnot : ¬ (bisectionIter feasible n s₀).2 ≤ αStar := by
      simpa [feasible] using hUn
    exact not_le.mp hnot
  have hw := bisectionIter_width feasible n s₀
  exact ⟨h1, h2, by linarith⟩

end ProblemP3AndBisection

/-! ### Receive-combiner generalized Rayleigh quotient calculus stationarity -/

section ReceiveRayleighStationarity

/-- **Directional derivative of a complex Hermitian quadratic form** (Theorem 1 receive-combiner
derivation, `main.tex:475`): for any Hermitian matrix $\boldsymbol{A} \in \mathbb{C}^{n \times n}$
and vectors $\boldsymbol{w}, \boldsymbol{\delta} \in \mathbb{C}^n$, the real-valued quadratic form
$t \mapsto \mathrm{Re}\big((\boldsymbol{w} + t\boldsymbol{\delta})^H \boldsymbol{A}
(\boldsymbol{w} + t\boldsymbol{\delta})\big)$ has derivative
$2\,\mathrm{Re}(\boldsymbol{\delta}^H \boldsymbol{A} \boldsymbol{w})$ at $t = 0$. -/
theorem hasDerivAt_hermitian_quadForm_dir {n : Type*} [Fintype n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (w delta : n → ℂ) :
    HasDerivAt
      (fun t : ℝ ↦
        (star (w + (t : ℂ) • delta) ⬝ᵥ (A *ᵥ (w + (t : ℂ) • delta))).re)
      (2 * (star delta ⬝ᵥ (A *ᵥ w)).re)
      0 := by
  have hsymm : (star w ⬝ᵥ (A *ᵥ delta)).re = (star delta ⬝ᵥ (A *ᵥ w)).re := by
    have hconj : star (star delta ⬝ᵥ (A *ᵥ w)) = star w ⬝ᵥ (A *ᵥ delta) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
        starRingEnd_self_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hAji : star (A i j) = A j i := by
        simpa [conjTranspose_apply] using congr_fun (congr_fun hA j) i
      simp only [Complex.star_def] at hAji
      rw [hAji]
      ring
    rw [← hconj]
    simp
  have hpoly :
      (fun t : ℝ ↦
        (star (w + (t : ℂ) • delta) ⬝ᵥ (A *ᵥ (w + (t : ℂ) • delta))).re) =
      fun t : ℝ ↦
        (star w ⬝ᵥ (A *ᵥ w)).re +
          t * (2 * (star delta ⬝ᵥ (A *ᵥ w)).re) +
          (t * t) * (star delta ⬝ᵥ (A *ᵥ delta)).re := by
    funext t
    have hstar : star (w + (t : ℂ) • delta) = star w + (t : ℂ) • star delta := by
      ext i
      simp [Pi.star_apply]
    rw [hstar, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [hsymm]
    ring
  rw [hpoly]
  have h1 : HasDerivAt (fun _ : ℝ ↦ (star w ⬝ᵥ (A *ᵥ w)).re) 0 0 :=
    hasDerivAt_const 0 _
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (2 * (star delta ⬝ᵥ (A *ᵥ w)).re))
      (1 * (2 * (star delta ⬝ᵥ (A *ᵥ w)).re)) 0 :=
    (hasDerivAt_id (0 : ℝ)).mul_const _
  have h3 : HasDerivAt (fun t : ℝ ↦ (t * t) * (star delta ⬝ᵥ (A *ᵥ delta)).re)
      ((1 * 0 + 0 * 1) * (star delta ⬝ᵥ (A *ᵥ delta)).re) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const _
  have hsum := (h1.add h2).add h3
  convert hsum using 1
  ring

/-- **Directional derivative of the receive-combiner generalized Rayleigh quotient** (Theorem 1,
`main.tex:475`): for Hermitian matrices $\boldsymbol{S}, \boldsymbol{I} \in \mathbb{C}^{n \times n}$
and a combiner vector $\boldsymbol{w} \in \mathbb{C}^n$ with
$\mathrm{Re}(\boldsymbol{w}^H \boldsymbol{I} \boldsymbol{w}) \neq 0$, the real generalized Rayleigh
quotient along $\boldsymbol{w} + t\boldsymbol{\delta}$ has derivative
$2\,\mathrm{Re}\big(\boldsymbol{\delta}^H (\boldsymbol{S}\boldsymbol{w} - \mu \boldsymbol{I}
\boldsymbol{w})\big) / \mathrm{Re}(\boldsymbol{w}^H \boldsymbol{I} \boldsymbol{w})$ at $t = 0$,
where $\mu = \mathrm{Re}(\boldsymbol{w}^H \boldsymbol{S} \boldsymbol{w}) /
\mathrm{Re}(\boldsymbol{w}^H \boldsymbol{I} \boldsymbol{w})$. -/
theorem hasDerivAt_rayleighQuotient_dir {n : Type*} [Fintype n]
    {S I : Matrix n n ℂ} (hS : S.IsHermitian) (hI : I.IsHermitian)
    (w delta : n → ℂ) (hDenom : (star w ⬝ᵥ (I *ᵥ w)).re ≠ 0) :
    let mu : ℝ := (star w ⬝ᵥ (S *ᵥ w)).re / (star w ⬝ᵥ (I *ᵥ w)).re
    HasDerivAt
      (fun t : ℝ ↦
        (star (w + (t : ℂ) • delta) ⬝ᵥ (S *ᵥ (w + (t : ℂ) • delta))).re /
          (star (w + (t : ℂ) • delta) ⬝ᵥ (I *ᵥ (w + (t : ℂ) • delta))).re)
      (2 * (star delta ⬝ᵥ (S *ᵥ w - (mu : ℂ) • (I *ᵥ w))).re /
        (star w ⬝ᵥ (I *ᵥ w)).re)
      0 := by
  intro mu
  have hNum := hasDerivAt_hermitian_quadForm_dir hS w delta
  have hDen := hasDerivAt_hermitian_quadForm_dir hI w delta
  have hDen0 :
      (star (w + ((0 : ℝ) : ℂ) • delta) ⬝ᵥ (I *ᵥ (w + ((0 : ℝ) : ℂ) • delta))).re ≠ 0 := by
    simpa using hDenom
  have hQuot := hNum.div hDen hDen0
  convert hQuot using 1
  simp only [Complex.ofReal_zero, zero_smul, add_zero, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mu]
  field_simp [hDenom]

/-- **First-order stationarity equivalence for the receive-combiner generalized Rayleigh quotient**
(Theorem 1, `main.tex:475`): for $\boldsymbol{w} \neq 0$ with
$\mathrm{Re}(\boldsymbol{w}^H \boldsymbol{I} \boldsymbol{w}) \neq 0$, the directional derivative of
the generalized Rayleigh quotient vanishes along every complex direction $\boldsymbol{\delta} \in
\mathbb{C}^n$ if and only if $\boldsymbol{w}$ is a generalized eigenvector of
$(\boldsymbol{S}, \boldsymbol{I})$ with eigenvalue $\mu =
\mathrm{Re}(\boldsymbol{w}^H \boldsymbol{S} \boldsymbol{w}) /
\mathrm{Re}(\boldsymbol{w}^H \boldsymbol{I} \boldsymbol{w})$. -/
theorem hasDerivAt_rayleighQuotient_eq_zero_iff_isGeneralizedEigenvector
    {n : Type*} [Fintype n]
    (S I : Matrix n n ℂ) {w : n → ℂ} (hw : w ≠ 0)
    (hDenom : (star w ⬝ᵥ (I *ᵥ w)).re ≠ 0) :
    let mu : ℝ := (star w ⬝ᵥ (S *ᵥ w)).re / (star w ⬝ᵥ (I *ᵥ w)).re
    (∀ delta : n → ℂ,
      2 * (star delta ⬝ᵥ (S *ᵥ w - (mu : ℂ) • (I *ᵥ w))).re /
        (star w ⬝ᵥ (I *ᵥ w)).re = 0) ↔
      IsGeneralizedEigenvector S I (mu : ℂ) w := by
  intro mu
  rw [isGeneralizedEigenvector_iff, and_iff_right hw]
  set r : n → ℂ := S *ᵥ w - (mu : ℂ) • (I *ᵥ w)
  constructor
  · intro hAll
    have hr := hAll r
    have hre0 : (star r ⬝ᵥ r).re = 0 := by
      have hmul : 2 * (star r ⬝ᵥ r).re = 0 := (div_eq_zero_iff.mp hr).resolve_right hDenom
      linarith
    have hsum0 : ∑ i : n, Complex.normSq (r i) = 0 := by
      have hre : (star r ⬝ᵥ r).re = ∑ i : n, Complex.normSq (r i) := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rwa [hre] at hre0
    have hr0 : r = 0 := by
      ext i
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg (r j))] at hsum0
      exact Complex.normSq_eq_zero.mp (hsum0 i (Finset.mem_univ i))
    exact sub_eq_zero.mp hr0
  · intro hGEV delta
    have hr0 : r = 0 := sub_eq_zero.mpr hGEV
    simp [hr0]

end ReceiveRayleighStationarity

/-! ### Concrete 2-user $2 \times 2$ terahertz MIMO generalized-eigenvector benchmark -/

section ConcreteMimoBenchmark

/-- In the 2-user ($K = 2$), 2-transmit-antenna ($M = 2$), 2-receive-antenna ($N = 2$),
2-dimensional causal subspace ($D = 2$) terahertz MIMO benchmark, the subspace dimension constraint
`ValidSubspaceDim 2 2 2` holds. -/
theorem benchmark_validSubspaceDim : ValidSubspaceDim 2 2 2 :=
  validSubspaceDim_self 2

/-- Non-zero causal semantic state vectors $\boldsymbol{z}_0 = e_0, \boldsymbol{z}_1 = e_1 \in
\mathbb{R}^2$ for the 2-user terahertz MIMO benchmark. -/
def benchmarkZ (k : Fin 2) : Fin 2 → ℝ :=
  fun j ↦ if j = k then 1 else 0

theorem benchmarkZ_def (k : Fin 2) :
    benchmarkZ k = fun j ↦ if j = k then 1 else 0 := by
  rfl

@[simp, grind =]
theorem benchmarkZ_apply (k j : Fin 2) :
    benchmarkZ k j = if j = k then 1 else 0 := by
  rfl

/-- Both users' causal state vectors in the benchmark are non-zero. -/
theorem benchmarkZ_ne_zero (k : Fin 2) : benchmarkZ k ≠ 0 := by
  intro h
  have hk := congr_fun h k
  simp at hk

/-- Positive semantic weights $w_{\widehat{z}_k} = 1 > 0$ for the 2-user benchmark. -/
def benchmarkWeight : Fin 2 → Fin 1 → ℝ :=
  fun _ _ ↦ 1

theorem benchmarkWeight_def :
    benchmarkWeight = fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem benchmarkWeight_apply (k : Fin 2) (zh : Fin 1) :
    benchmarkWeight k zh = 1 := by
  rfl

/-- Orthogonal estimated user channels $\widehat{\boldsymbol{H}}_0 = E_{0,0}$ (coupling TX antenna
$0$ to user $0$'s RX antenna $0$) and $\widehat{\boldsymbol{H}}_1 = E_{1,0}$ (coupling TX antenna
$0$ to user $1$'s RX antenna $1$). -/
def benchmarkHHat (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then Matrix.single 0 0 1 else Matrix.single 1 0 1

theorem benchmarkHHat_def (k : Fin 2) :
    benchmarkHHat k = if k = 0 then Matrix.single 0 0 1 else Matrix.single 1 0 1 := by
  rfl

@[simp, grind =]
theorem benchmarkHHat_zero :
    benchmarkHHat 0 = Matrix.single 0 0 1 := by
  rfl

@[simp, grind =]
theorem benchmarkHHat_one :
    benchmarkHHat 1 = Matrix.single 1 0 1 := by
  rfl

/-- The benchmark user channels $\widehat{\boldsymbol{H}}_0$ and $\widehat{\boldsymbol{H}}_1$ have
orthogonal column spaces: $\widehat{\boldsymbol{H}}_0^H \widehat{\boldsymbol{H}}_1 = 0$. -/
theorem benchmark_channels_orthog :
    (benchmarkHHat 0)ᴴ * benchmarkHHat 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.single]

/-- Instantaneous GEV transmit beamforming matrices $\widehat{\boldsymbol{V}}_0 = E_{0,0}$ (user
$0$ on TX antenna $0$) and $\widehat{\boldsymbol{V}}_1 = E_{1,1}$ (user $1$ on orthogonal TX
antenna $1$) for the interference-free zero-forcing regime. -/
def benchmarkVHat (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then Matrix.single 0 0 1 else Matrix.single 1 1 1

theorem benchmarkVHat_def (k : Fin 2) :
    benchmarkVHat k = if k = 0 then Matrix.single 0 0 1 else Matrix.single 1 1 1 := by
  rfl

@[simp, grind =]
theorem benchmarkVHat_zero :
    benchmarkVHat 0 = Matrix.single 0 0 1 := by
  rfl

@[simp, grind =]
theorem benchmarkVHat_one :
    benchmarkVHat 1 = Matrix.single 1 1 1 := by
  rfl

/-- Prior dynamic transmit beamforming prediction $\widetilde{\boldsymbol{V}}_0 = E_{0,0}$ and
$\widetilde{\boldsymbol{V}}_1 = E_{0,1}$ used in the coupled TX/RX GEV regime. -/
def benchmarkVTwiddle (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then Matrix.single 0 0 1 else Matrix.single 0 1 1

theorem benchmarkVTwiddle_def (k : Fin 2) :
    benchmarkVTwiddle k = if k = 0 then Matrix.single 0 0 1 else Matrix.single 0 1 1 := by
  rfl

/-- Two-component transmit beamforming family
$\boldsymbol{V}_k = \lambda \widehat{\boldsymbol{V}}_k + (1-\lambda)\widetilde{\boldsymbol{V}}_k$
at $\lambda = 0$ used across the coupled TX/RX GEV covariance benchmark. -/
def benchmarkVRx (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  beamformingMatrix 0 (benchmarkVHat k) (benchmarkVTwiddle k)

theorem benchmarkVRx_def (k : Fin 2) :
    benchmarkVRx k = beamformingMatrix 0 (benchmarkVHat k) (benchmarkVTwiddle k) := by
  rfl

/-- Receive combiner $\boldsymbol{W}_0 = \boldsymbol{I}_2$ for user $0$ in the benchmark. -/
def benchmarkW0 : Matrix (Fin 2) (Fin 2) ℂ :=
  1

theorem benchmarkW0_def :
    benchmarkW0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rfl

/-- Uniform unit transmit power allocation $p_k = 1$ in the benchmark. -/
def benchmarkPower (_ : Fin 2) : ℝ :=
  1

theorem benchmarkPower_def (k : Fin 2) :
    benchmarkPower k = 1 := by
  rfl

@[simp, grind =]
theorem benchmarkPower_apply (k : Fin 2) :
    benchmarkPower k = 1 := by
  rfl

/-- Expected combined receive covariance $\mathbb{E}[\boldsymbol{W}_k^H \widehat{\boldsymbol{H}}_k
\boldsymbol{V}_i \boldsymbol{z}_i \boldsymbol{z}_i^T \boldsymbol{V}_i^H \widehat{\boldsymbol{H}}_k^H
\boldsymbol{W}_k]$ at user $k$ from user $i$ under `benchmarkVRx` and `benchmarkW0`. -/
def benchmarkExpectedCov (k i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  userReceivedCov benchmarkW0 (benchmarkHHat k) (benchmarkVRx i) (benchmarkZ i)

theorem benchmarkExpectedCov_def (k i : Fin 2) :
    benchmarkExpectedCov k i =
      userReceivedCov benchmarkW0 (benchmarkHHat k) (benchmarkVRx i) (benchmarkZ i) := by
  rfl

/-- Positive-definite interference-plus-noise covariance matrices
$\boldsymbol{R}_{\overline{k}}$ constructed via `interferenceNoiseCov` (Section 3.1, line 416)
with unit noise variance $\sigma = 1$: $\boldsymbol{R}_{\overline{0}} = \mathrm{diag}(2, 1)$ and
$\boldsymbol{R}_{\overline{1}} = \mathrm{diag}(1, 2)$. -/
def benchmarkRBar (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  interferenceNoiseCov k (benchmarkExpectedCov k) 1

theorem benchmarkRBar_def (k : Fin 2) :
    benchmarkRBar k = interferenceNoiseCov k (benchmarkExpectedCov k) 1 := by
  rfl

/-- Positive-definite total receive covariance matrices $\boldsymbol{R}_k$ constructed via
`signalInterferenceNoiseCov` (Section 3.1, line 416) with unit noise variance $\sigma = 1$:
$\boldsymbol{R}_0 = \mathrm{diag}(3, 1)$ and $\boldsymbol{R}_1 = \mathrm{diag}(1, 3)$. -/
def benchmarkR (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  signalInterferenceNoiseCov k (benchmarkExpectedCov k) 1

theorem benchmarkR_def (k : Fin 2) :
    benchmarkR k = signalInterferenceNoiseCov k (benchmarkExpectedCov k) 1 := by
  rfl

/-- Explicit entries of `benchmarkExpectedCov`: `Matrix.single 0 0 1` at user $0$ and
`Matrix.single 1 1 1` at user $1$. -/
private theorem benchmarkExpectedCov_eq (k i : Fin 2) :
    benchmarkExpectedCov k i =
      if k = 0 then Matrix.single 0 0 1 else Matrix.single 1 1 1 := by
  fin_cases k <;> fin_cases i <;>
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [benchmarkExpectedCov_def, userReceivedCov_def, userTransmitCov_def, benchmarkW0_def,
        benchmarkVRx_def, benchmarkVTwiddle_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]

/-- Explicit diagonal form of $\boldsymbol{R}_{\overline{0}} = \mathrm{diag}(2, 1)$. -/
@[simp, grind =]
theorem benchmarkRBar_zero :
    benchmarkRBar 0 = Matrix.diagonal ![2, 1] := by
  have hErase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [benchmarkRBar_def, interferenceNoiseCov_def, hErase, benchmarkExpectedCov_eq 0 1,
      Matrix.single]; norm_num

/-- Explicit diagonal form of $\boldsymbol{R}_{\overline{1}} = \mathrm{diag}(1, 2)$. -/
@[simp, grind =]
theorem benchmarkRBar_one :
    benchmarkRBar 1 = Matrix.diagonal ![1, 2] := by
  have hErase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [benchmarkRBar_def, interferenceNoiseCov_def, hErase, benchmarkExpectedCov_eq 1 0,
      Matrix.single]; norm_num

/-- Explicit diagonal form of $\boldsymbol{R}_0 = \mathrm{diag}(3, 1)$. -/
@[simp, grind =]
theorem benchmarkR_zero :
    benchmarkR 0 = Matrix.diagonal ![3, 1] := by
  rw [benchmarkR_def, signalInterferenceNoiseCov_def, ← benchmarkRBar_def, benchmarkRBar_zero]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [benchmarkExpectedCov_eq 0 0, Matrix.single]; norm_num

/-- Explicit diagonal form of $\boldsymbol{R}_1 = \mathrm{diag}(1, 3)$. -/
@[simp, grind =]
theorem benchmarkR_one :
    benchmarkR 1 = Matrix.diagonal ![1, 3] := by
  rw [benchmarkR_def, signalInterferenceNoiseCov_def, ← benchmarkRBar_def, benchmarkRBar_one]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [benchmarkExpectedCov_eq 1 1, Matrix.single]; norm_num

/-- Helper lemma inverting a $2 \times 2$ diagonal matrix with non-zero diagonal entries. -/
private theorem inv_diag_two {d : Fin 2 → ℂ} (hd : ∀ j, d j ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply, hd]

/-- Explicit inverse of $\boldsymbol{R}_0 = \mathrm{diag}(3, 1)$. -/
private theorem inv_benchmarkR_zero :
    (benchmarkR 0)⁻¹ = Matrix.diagonal ![(3 : ℂ)⁻¹, 1] := by
  rw [benchmarkR_zero, inv_diag_two]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · intro j
    fin_cases j <;> norm_num

/-- Explicit inverse of $\boldsymbol{R}_1 = \mathrm{diag}(1, 3)$. -/
private theorem inv_benchmarkR_one :
    (benchmarkR 1)⁻¹ = Matrix.diagonal ![1, (3 : ℂ)⁻¹] := by
  rw [benchmarkR_one, inv_diag_two]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · intro j
    fin_cases j <;> norm_num

/-- Explicit inverse of $\boldsymbol{R}_{\overline{0}} = \mathrm{diag}(2, 1)$. -/
private theorem inv_benchmarkRBar_zero :
    (benchmarkRBar 0)⁻¹ = Matrix.diagonal ![(2 : ℂ)⁻¹, 1] := by
  rw [benchmarkRBar_zero, inv_diag_two]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · intro j
    fin_cases j <;> norm_num

/-- Explicit inverse of $\boldsymbol{R}_{\overline{1}} = \mathrm{diag}(1, 2)$. -/
private theorem inv_benchmarkRBar_one :
    (benchmarkRBar 1)⁻¹ = Matrix.diagonal ![1, (2 : ℂ)⁻¹] := by
  rw [benchmarkRBar_one, inv_diag_two]
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · intro j
    fin_cases j <;> norm_num

/-- User $0$'s vectorized GEV beamformer $\mathrm{vec}(\boldsymbol{V}_{0}^{\mathrm{rx}})$ produces
a non-zero signal output under $\boldsymbol{S}_{t,0}$. -/
theorem benchmark_txSignalMatrix_mulVec_ne_zero :
    txSignalMatrix (benchmarkZ 0) (benchmarkHHat 0) (benchmarkR 0) *ᵥ
      (benchmarkVRx 0).vec ≠ 0 := by
  rw [txSignalMatrix_mulVec_vec, inv_benchmarkR_zero]
  intro h
  have h00 := congr_fun h (0, 0)
  simp [benchmarkVRx_def, benchmarkVTwiddle_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.single] at h00

/-- **Transmit GEV verification on the self-consistent covariance benchmark** (`theorem_gev`,
Eq. (8)): with `benchmarkRBar` and `benchmarkR` computed from `benchmarkVRx` via
`interferenceNoiseCov` and `signalInterferenceNoiseCov`, $\mathrm{vec}(\boldsymbol{V}_0)$ is a
verified non-zero generalized eigenvector of $(\boldsymbol{S}_{t,0}, \boldsymbol{I}_{t,0})$ with
generalized eigenvalue $\mu_{t,0} = (1/3)/(1/2 - 1/3) = 2$. -/
theorem benchmark_isGeneralizedEigenvector_tx :
    IsGeneralizedEigenvector
      (txSignalMatrix (benchmarkZ 0) (benchmarkHHat 0) (benchmarkR 0))
      (txLeakageMatrix 0 benchmarkWeight (benchmarkZ 0)
        benchmarkHHat benchmarkRBar benchmarkR)
      2
      (benchmarkVRx 0).vec := by
  rw [isGeneralizedEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have h00 := congr_fun h (0, 0)
    simp [benchmarkVRx_def, benchmarkVTwiddle_def, Matrix.single] at h00
  · have hErase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [txSignalMatrix_mulVec_vec, txLeakageMatrix_mulVec_vec, hErase, Finset.sum_singleton,
      Fintype.sum_unique, benchmarkWeight_apply, Complex.ofReal_one, one_smul,
      inv_benchmarkR_zero, inv_benchmarkRBar_one, inv_benchmarkR_one, ← vec_smul, vec_inj]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single,
        Matrix.diagonal_apply, benchmarkVRx_def, benchmarkVTwiddle_def]; norm_num

/-- **Positive semantic information upper bound on the benchmark** (`eq_P2`, Eq. (7)): for both
users $k \in \mathrm{Fin}\ 2$, the signal-to-interference log-determinant term
`p2SignalTerm (benchmarkWeight k) (benchmarkRBar k) (benchmarkR k)` equals $\log(3/2) > 0$. -/
theorem benchmark_p2SignalTerm_pos (k : Fin 2) :
    0 < p2SignalTerm (benchmarkWeight k) (benchmarkRBar k) (benchmarkR k) := by
  fin_cases k
  · change 0 < p2SignalTerm (benchmarkWeight 0) (benchmarkRBar 0) (benchmarkR 0)
    rw [p2SignalTerm_def, Fintype.sum_unique, benchmarkWeight_apply, one_mul,
      inv_benchmarkRBar_zero, benchmarkR_zero]
    have hDet :
        (Matrix.diagonal ![(2 : ℂ)⁻¹, 1] * Matrix.diagonal ![3, 1]).det = (3 / 2 : ℂ) := by
      simp
      norm_num
    rw [hDet]
    simpa using Real.log_pos (by norm_num)
  · change 0 < p2SignalTerm (benchmarkWeight 1) (benchmarkRBar 1) (benchmarkR 1)
    rw [p2SignalTerm_def, Fintype.sum_unique, benchmarkWeight_apply, one_mul,
      inv_benchmarkRBar_one, benchmarkR_one]
    have hDet :
        (Matrix.diagonal ![1, (2 : ℂ)⁻¹] * Matrix.diagonal ![1, 3]).det = (3 / 2 : ℂ) := by
      simp
      norm_num
    rw [hDet]
    simpa using Real.log_pos (by norm_num)

/-- In the benchmark, the receive signal matrix $\boldsymbol{S}_{r,0}$ and receive leakage matrix
$\boldsymbol{I}_{r,0}$ for user $0$ coincide. -/
theorem benchmark_rxSignalMatrix_eq_rxLeakageMatrix :
    rxSignalMatrix (benchmarkHHat 0) (benchmarkVRx 0) (benchmarkZ 0) =
      rxLeakageMatrix 0 (benchmarkWeight 0) (benchmarkHHat 0) benchmarkVRx benchmarkZ := by
  have hErase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [rxLeakageMatrix_eq_smul_sum, hErase, Finset.sum_singleton, Fintype.sum_unique,
    benchmarkWeight_apply, Complex.ofReal_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rxSignalMatrix_def, benchmarkVRx_def, benchmarkVTwiddle_def, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.single]

/-- **Receive columnwise GEV verification on the benchmark** (`theorem_gev`, Eq. (8)):
on the same beamformer family `benchmarkVRx`, every column of $\boldsymbol{W}_0 = \boldsymbol{I}_2$
is a verified non-zero generalized eigenvector of $(\boldsymbol{S}_{r,0}, \boldsymbol{I}_{r,0})$
with generalized eigenvalue $\mu_{r,0} = 1$. -/
theorem benchmark_isColumnwiseGEV_rx :
    IsColumnwiseGEV
      (rxSignalMatrix (benchmarkHHat 0) (benchmarkVRx 0) (benchmarkZ 0))
      (rxLeakageMatrix 0 (benchmarkWeight 0) (benchmarkHHat 0) benchmarkVRx benchmarkZ)
      (fun _ ↦ 1)
      benchmarkW0 := by
  rw [isColumnwiseGEV_iff]
  intro j
  rw [isGeneralizedEigenvector_iff]
  refine ⟨?_, ?_⟩
  · intro h
    have hj := congr_fun h j
    simp [benchmarkW0_def] at hj
  · rw [← benchmark_rxSignalMatrix_eq_rxLeakageMatrix, one_smul]

/-- **Full-rank ($N = D = 2, K = 3$) non-diagonal $\boldsymbol{I} \succ 0$ dominant receive
columnwise GEV witness** (`theorem_gev`, line 474): on $M = N = D = 2$ with $K = 3$ users and
non-diagonal positive-definite leakage matrix $\boldsymbol{I}_{r,0} = \begin{pmatrix} 2 & 1 \\
1 & 1 \end{pmatrix} \succ 0$ and signal matrix $\boldsymbol{S}_{r,0} = \begin{pmatrix} 4 & 2 \\
2 & 1 \end{pmatrix}$, the invertible combiner $\boldsymbol{W}_0 = \begin{pmatrix} 1 & -1 \\
0 & 2 \end{pmatrix}$ spans the full $2$-dimensional generalized eigenbasis with linearly
independent columns and eigenvalues $(2, 0)$. -/
theorem benchmark_isDominantColumnwiseGEV_rx :
    let HHat0 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let V : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun k ↦ if k = 0 then Matrix.of ![![2, 0], ![1, 0]]
        else if k = 1 then Matrix.of ![![1, 0], ![1, 0]]
        else Matrix.of ![![1, 0], ![0, 0]]
    let z : Fin 3 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
    let w0 : Fin 1 → ℝ := fun _ ↦ 1
    let W0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![0, 2]]
    ValidSubspaceDim 2 2 2 ∧
      IsDominantColumnwiseGEV
        (rxSignalMatrix HHat0 (V 0) (z 0))
        (rxLeakageMatrix 0 w0 HHat0 V z)
        ![2, 0]
        W0 := by
  intro HHat0 V z w0 W0
  have hS : rxSignalMatrix HHat0 (V 0) (z 0) = Matrix.of ![![4, 2], ![2, 1]] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rxSignalMatrix_def, HHat0, V, z, vecMul, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two]
    all_goals norm_num [map_ofNat]
  have hI : rxLeakageMatrix 0 w0 HHat0 V z = Matrix.of ![![2, 1], ![1, 1]] := by
    have hErase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [rxLeakageMatrix_eq_smul_sum, hErase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Fintype.sum_unique]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rxSignalMatrix_def, HHat0, V, z, w0, vecMul, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_two]
    norm_num
  have hCol : IsColumnwiseGEV
      (rxSignalMatrix HHat0 (V 0) (z 0))
      (rxLeakageMatrix 0 w0 HHat0 V z)
      (fun j ↦ ((![2, 0] j : ℝ) : ℂ))
      W0 := by
    rw [isColumnwiseGEV_iff, hS, hI]
    intro j
    fin_cases j
    · rw [isGeneralizedEigenvector_iff]
      refine ⟨?_, ?_⟩
      · intro h
        have h0 := congr_fun h 0
        simp [W0] at h0
      · ext r
        fin_cases r <;> simp [W0, mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
    · rw [isGeneralizedEigenvector_iff]
      refine ⟨?_, ?_⟩
      · intro h
        have h0 := congr_fun h 0
        simp [W0] at h0
      · ext r
        fin_cases r <;> simp [W0, mulVec, dotProduct, Fin.sum_univ_two]
        ring
  have hLin : LinearIndependent ℂ (fun j r ↦ W0 r j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 := congr_fun hg 1
    have h0 := congr_fun hg 0
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      W0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add] at h0 h1
    have hg1 : g 1 = 0 := by
      have : g 1 * 2 = 0 := by simpa [mul_comm] using h1
      exact (mul_eq_zero.mp this).resolve_right (by norm_num)
    have hg0 : g 0 = 0 := by
      rw [hg1] at h0
      simpa using h0
    intro j
    fin_cases j
    · exact hg0
    · exact hg1
  have hLeak : ∀ j : Fin 2, rxLeakageMatrix 0 w0 HHat0 V z *ᵥ (fun r ↦ W0 r j) ≠ 0 := by
    rw [hI]
    intro j h
    fin_cases j
    · have h0 := congr_fun h 0
      simp [W0, mulVec, dotProduct, Fin.sum_univ_two] at h0
    · have h1 := congr_fun h 1
      simp [W0, mulVec, dotProduct, Fin.sum_univ_two] at h1
      norm_num at h1
  refine ⟨validSubspaceDim_self 2, ?_⟩
  rw [isDominantColumnwiseGEV_iff]
  refine ⟨hCol, hLin, hLeak, fun mu' v _ hIv horth _ ↦ ?_⟩
  exfalso
  set u : Fin 2 → ℂ := rxLeakageMatrix 0 w0 HHat0 V z *ᵥ v
  apply hIv
  ext r
  have h0 := congr_fun horth 0
  have h1 := congr_fun horth 1
  simp only [W0, mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_one,
    map_zero, map_neg, map_ofNat, Pi.zero_apply] at h0 h1
  have hu0 : u 0 = 0 := by
    simpa using h0
  have hu1 : u 1 = 0 := by
    rw [hu0] at h1
    have : (2 : ℂ) * u 1 = 0 := by
      simpa using h1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  fin_cases r
  · exact hu0
  · exact hu1

/-- **Strict-subspace ($N = 2, D = 1 < N, K = 3$) non-diagonal $\boldsymbol{I} \succ 0$ dominant
receive columnwise GEV non-vacuity and sharpness witness** (`theorem_gev`, line 474): on $M = 2$
transmit antennas, $N = 2$ receive antennas, $D = 1 < N$ causal subspace dimension
(`ValidSubspaceDim 2 2 1`), and $K = 3$ users with $\widehat{\boldsymbol{H}}_0 = \boldsymbol{I}_2$,
$\boldsymbol{V}_0 = (2, 1)^T$, $\boldsymbol{V}_1 = (1, 1)^T$, $\boldsymbol{V}_2 = (1, 0)^T$,
$\boldsymbol{z}_i = (1)$, and unit semantic weight $w_0 = (1)$:
1. the receive signal matrix is $\boldsymbol{S}_{r,0} = \begin{pmatrix} 4 & 2 \\ 2 & 1
   \end{pmatrix}$ and the receive leakage matrix is the non-diagonal positive definite matrix
   $\boldsymbol{I}_{r,0} = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \succ 0$,
2. $\boldsymbol{W}_0 = (1, 0)^T \in \mathbb{C}^{2 \times 1}$ satisfies `IsDominantColumnwiseGEV`
   with dominant generalized eigenvalue $\mu_0 = 2$,
3. the dominance quantification over $\boldsymbol{I}$-orthogonal generalized eigenvectors is
   non-vacuous: $\boldsymbol{v}_{\perp} = (-1, 2)^T \neq 0$ satisfies
   $\boldsymbol{I}_{r,0} \boldsymbol{v}_{\perp} \neq 0$,
   $\boldsymbol{W}_0^H \boldsymbol{I}_{r,0} \boldsymbol{v}_{\perp} = 0$, and
   `IsGeneralizedEigenvector` with strictly smaller generalized eigenvalue $0 < 2$, and
4. sharpness: the subdominant zero-SINR combiner $\boldsymbol{W}_{\mathrm{sub}} = (-1, 2)^T$
   ($\mu = 0$) does **not** satisfy `IsDominantColumnwiseGEV`. -/
theorem benchmark_isDominantColumnwiseGEV_rx_strict_subspace :
    let HHat0 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let V : Fin 3 → Matrix (Fin 2) (Fin 1) ℂ :=
      fun k ↦ if k = 0 then Matrix.of ![![2], ![1]]
        else if k = 1 then Matrix.of ![![1], ![1]]
        else Matrix.of ![![1], ![0]]
    let z : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
    let w0 : Fin 1 → ℝ := fun _ ↦ 1
    let W0 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let WSub : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![-1], ![2]]
    let vOrth : Fin 2 → ℂ := ![-1, 2]
    ValidSubspaceDim 2 2 1 ∧
      (rxLeakageMatrix 0 w0 HHat0 V z).PosDef ∧
      IsDominantColumnwiseGEV
        (rxSignalMatrix HHat0 (V 0) (z 0))
        (rxLeakageMatrix 0 w0 HHat0 V z)
        (fun _ ↦ 2)
        W0 ∧
      IsGeneralizedEigenvector
        (rxSignalMatrix HHat0 (V 0) (z 0))
        (rxLeakageMatrix 0 w0 HHat0 V z)
        ((0 : ℝ) : ℂ)
        vOrth ∧
      rxLeakageMatrix 0 w0 HHat0 V z *ᵥ vOrth ≠ 0 ∧
      W0ᴴ *ᵥ (rxLeakageMatrix 0 w0 HHat0 V z *ᵥ vOrth) = 0 ∧
      (0 : ℝ) < 2 ∧
      ¬ IsDominantColumnwiseGEV
        (rxSignalMatrix HHat0 (V 0) (z 0))
        (rxLeakageMatrix 0 w0 HHat0 V z)
        (fun _ ↦ 0)
        WSub := by
  intro HHat0 V z w0 W0 WSub vOrth
  have hS : rxSignalMatrix HHat0 (V 0) (z 0) = Matrix.of ![![4, 2], ![2, 1]] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rxSignalMatrix_def, HHat0, V, z, vecMul, dotProduct, Matrix.mul_apply]
    all_goals norm_num [map_ofNat]
  have hI : rxLeakageMatrix 0 w0 HHat0 V z = Matrix.of ![![2, 1], ![1, 1]] := by
    have hErase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
    rw [rxLeakageMatrix_eq_smul_sum, hErase, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Fintype.sum_unique]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [rxSignalMatrix_def, HHat0, V, z, w0, vecMul, dotProduct, Matrix.mul_apply]
    norm_num
  have hI_pd : (rxLeakageMatrix 0 w0 HHat0 V z).PosDef := by
    rw [hI, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;> simp
    · have hQuad :
          (star x ⬝ᵥ (Matrix.of ![![(2 : ℂ), 1], ![1, 1]] *ᵥ x)) =
            star (x 0 + x 1) * (x 0 + x 1) + star (x 0) * x 0 := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, star_add]
        ring
      rw [hQuad]
      have hre : (star (x 0 + x 1) * (x 0 + x 1) + star (x 0) * x 0).re =
          Complex.normSq (x 0 + x 1) + Complex.normSq (x 0) := by
        simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re,
          Complex.conj_im, Complex.normSq_apply]
        ring
      have him : (star (x 0 + x 1) * (x 0 + x 1) + star (x 0) * x 0).im = 0 := by
        simp only [Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re,
          Complex.conj_im]
        ring
      rw [Complex.lt_def]
      refine ⟨?_, him.symm⟩
      rw [Complex.zero_re, hre]
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := by
          intro h1
          apply hx
          ext r
          fin_cases r
          · exact hx0
          · exact h1
        rw [hx0, zero_add, Complex.normSq_zero, add_zero]
        exact Complex.normSq_pos.mpr hx1
      · linarith [Complex.normSq_nonneg (x 0 + x 1), Complex.normSq_pos.mpr hx0]
  have hDim : ValidSubspaceDim 2 2 1 := by
    rw [validSubspaceDim_iff]
    omega
  have hCol : IsColumnwiseGEV
      (rxSignalMatrix HHat0 (V 0) (z 0))
      (rxLeakageMatrix 0 w0 HHat0 V z)
      (fun _ ↦ ((2 : ℝ) : ℂ))
      W0 := by
    rw [isColumnwiseGEV_iff, hS, hI]
    intro j
    fin_cases j
    rw [isGeneralizedEigenvector_iff]
    refine ⟨?_, ?_⟩
    · intro h
      have h0 := congr_fun h 0
      simp [W0] at h0
    · ext r
      fin_cases r <;> simp [W0, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  have hLin : LinearIndependent ℂ (fun j r ↦ W0 r j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    fin_cases j
    have h0 := congr_fun hg 0
    simpa [W0] using h0
  have hLeak : ∀ j : Fin 1, rxLeakageMatrix 0 w0 HHat0 V z *ᵥ (fun r ↦ W0 r j) ≠ 0 := by
    rw [hI]
    intro j h
    fin_cases j
    have h0 := congr_fun h 0
    simp [W0, mulVec, dotProduct, Fin.sum_univ_two] at h0
  have hDom : IsDominantColumnwiseGEV
      (rxSignalMatrix HHat0 (V 0) (z 0))
      (rxLeakageMatrix 0 w0 HHat0 V z)
      (fun _ ↦ 2)
      W0 := by
    rw [isDominantColumnwiseGEV_iff]
    refine ⟨hCol, hLin, hLeak, fun mu' v hv hIv horth j ↦ ?_⟩
    have horth0 := congr_fun horth 0
    rw [hI] at horth0 hIv
    simp only [W0, mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, map_one, map_zero, one_mul, zero_mul, add_zero, Pi.zero_apply] at horth0
    have hv1 : v 1 = -2 * v 0 := by
      linear_combination horth0
    have hv0_ne : v 0 ≠ 0 := by
      intro h0
      apply hv.ne_zero
      ext r
      fin_cases r
      · exact h0
      · simp [hv1, h0]
    have heig := hv.mulVec_eq
    rw [hS, hI] at heig
    have heig1 := congr_fun heig 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Pi.smul_apply, smul_eq_mul, hv1] at heig1
    have hzero : (mu' : ℂ) * (-v 0) = 0 := by
      linear_combination -heig1
    have hmu0C : (mu' : ℂ) = 0 := (mul_eq_zero.mp hzero).resolve_right (neg_ne_zero.mpr hv0_ne)
    have hmu0 : mu' = 0 := Complex.ofReal_eq_zero.mp hmu0C
    rw [hmu0]
    norm_num
  have hOrthGEV : IsGeneralizedEigenvector
      (rxSignalMatrix HHat0 (V 0) (z 0))
      (rxLeakageMatrix 0 w0 HHat0 V z)
      ((0 : ℝ) : ℂ)
      vOrth := by
    rw [isGeneralizedEigenvector_iff, hS, hI]
    refine ⟨?_, ?_⟩
    · intro h
      have h0 := congr_fun h 0
      simp [vOrth] at h0
    · ext r
      fin_cases r <;> simp [vOrth, mulVec, dotProduct, Fin.sum_univ_two]
      ring
  have hOrthLeak : rxLeakageMatrix 0 w0 HHat0 V z *ᵥ vOrth ≠ 0 := by
    rw [hI]
    intro h
    have h1 := congr_fun h 1
    simp [vOrth, mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
  have hOrthZero : W0ᴴ *ᵥ (rxLeakageMatrix 0 w0 HHat0 V z *ᵥ vOrth) = 0 := by
    rw [hI]
    ext r
    fin_cases r
    simp [W0, vOrth, mulVec, dotProduct, Fin.sum_univ_two]
  have hSubNotDom :
      ¬ IsDominantColumnwiseGEV
        (rxSignalMatrix HHat0 (V 0) (z 0))
        (rxLeakageMatrix 0 w0 HHat0 V z)
        (fun _ ↦ 0)
        WSub := by
    intro hSub
    have hDomGEV : IsGeneralizedEigenvector
        (rxSignalMatrix HHat0 (V 0) (z 0))
        (rxLeakageMatrix 0 w0 HHat0 V z)
        ((2 : ℝ) : ℂ)
        (fun r ↦ W0 r 0) :=
      (isColumnwiseGEV_iff _ _ _ _).mp hCol 0
    have hSubOrth : WSubᴴ *ᵥ (rxLeakageMatrix 0 w0 HHat0 V z *ᵥ (fun r ↦ W0 r 0)) = 0 := by
      rw [hI]
      ext r
      fin_cases r
      simp [WSub, W0, mulVec, dotProduct, Fin.sum_univ_two]
      norm_num [map_ofNat]
    have hle : (2 : ℝ) ≤ 0 :=
      hSub.le_of_isGeneralizedEigenvector hDomGEV (hLeak 0) hSubOrth 0
    norm_num at hle
  exact ⟨hDim, hI_pd, hDom, hOrthGEV, hOrthLeak, hOrthZero, by norm_num, hSubNotDom⟩

/-- **Non-zero desired semantic signal in the coupled TX/RX GEV benchmark regime**: under
`benchmarkVRx`, `benchmarkW0`, and unit power, both users $k \in \mathrm{Fin}\ 2$ achieve a
non-zero desired semantic signal. -/
theorem benchmark_desiredSignal_rx_ne_zero (k : Fin 2) :
    desiredSignal benchmarkW0 (benchmarkHHat k) (benchmarkPower k)
      (benchmarkVRx k) (benchmarkZ k) ≠ 0 := by
  fin_cases k
  · change desiredSignal benchmarkW0 (benchmarkHHat 0) (benchmarkPower 0)
        (benchmarkVRx 0) (benchmarkZ 0) ≠ 0
    intro h
    have h0 := congr_fun h 0
    rw [desiredSignal_def] at h0
    simp [benchmarkW0_def, benchmarkVRx_def, benchmarkVTwiddle_def, Matrix.mul_apply,
      mulVec, dotProduct, Fin.sum_univ_two, Matrix.single] at h0
  · change desiredSignal benchmarkW0 (benchmarkHHat 1) (benchmarkPower 1)
        (benchmarkVRx 1) (benchmarkZ 1) ≠ 0
    intro h
    have h1 := congr_fun h 1
    rw [desiredSignal_def] at h1
    simp [benchmarkW0_def, benchmarkVRx_def, benchmarkVTwiddle_def, Matrix.mul_apply,
      mulVec, dotProduct, Fin.sum_univ_two, Matrix.single] at h1

/-- **Complete multi-user interference cancellation in the orthogonal zero-forcing regime**
(`eq_obs_model`, Eq. (1)): under the orthogonal zero-forcing beamformers
$\widehat{\boldsymbol{V}}_0, \widehat{\boldsymbol{V}}_1$ and receive combiner $\boldsymbol{W}_0$,
multi-user interference at user $0$ vanishes. -/
theorem benchmark_multiUserInterference_eq_zero :
    multiUserInterference 0 benchmarkW0 (benchmarkHHat 0)
      benchmarkPower benchmarkVHat benchmarkZ = 0 := by
  apply multiUserInterference_eq_zero_of_channel_null
  intro i hi
  fin_cases i
  · contradiction
  · ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mul_apply, Matrix.single]

/-- **Non-zero desired semantic signal in the orthogonal zero-forcing regime** (`eq_obs_model`,
Eq. (1)): under $\widehat{\boldsymbol{V}}_0$ and receive combiner $\boldsymbol{W}_0$, user $0$'s
desired semantic signal is non-zero. -/
theorem benchmark_desiredSignal_ne_zero :
    desiredSignal benchmarkW0 (benchmarkHHat 0) (benchmarkPower 0)
      (benchmarkVHat 0) (benchmarkZ 0) ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  rw [desiredSignal_def] at h0
  simp [benchmarkW0_def, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.single] at h0

end ConcreteMimoBenchmark

end Papers.arxiv_2303_08017
