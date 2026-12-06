module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav R. Karamched, Christopher E. Miles,
   "Stochastic switching of delayed feedback suppresses oscillations in genetic regulatory
   systems", arXiv:2302.04754 (v2), https://arxiv.org/abs/2302.04754v2, DOI:
   https://doi.org/10.1098/rsif.2023.0059. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Simple Model of Delayed Negative Feedback and Hopf Bifurcation

This module formalizes Section 2 (`main.tex:94-180`) and the Hill injectivity property cited in
Section 3 (`main.tex:205-209`) of Bhargav R. Karamched and Christopher E. Miles, *"Stochastic
switching of delayed feedback suppresses oscillations in genetic regulatory systems"*
(`arXiv:2302.04754v2`), verified under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2302_04754.hillFunction` and `Papers.arxiv_2302_04754.hillFunctionDeriv`: the
  Hill feedback function $f(y) = \frac{y^n}{K^n + y^n}$ (`main.tex:110`) and its derivative.
- `Papers.arxiv_2302_04754.dnfDrift` and `Papers.arxiv_2302_04754.IsDNFSolution`: the
  single-delay negative feedback equation $\frac{\mathrm{d}y}{\mathrm{d}t} = I - \gamma y -
  w f(y(t - \tau))$ (Eq. (2.1), `main.tex:106`).
- `Papers.arxiv_2302_04754.IsDNFEquilibrium`: the equilibrium condition
  $\gamma y^* + w f(y^*) = I$ (Eq. (2.2), `main.tex:117`).
- `Papers.arxiv_2302_04754.linearizedDNFDrift`,
  `Papers.arxiv_2302_04754.IsLinearizedDNFSolution`, and
  `Papers.arxiv_2302_04754.IsComplexLinearizedDNFSolution`: the linearized delayed equation
  $\frac{\mathrm{d}u}{\mathrm{d}t} = -\gamma u - w f'(y^*) u(t - \tau)$ (`main.tex:121`).
- `Papers.arxiv_2302_04754.IsSingleDelayEigenvalue`: the characteristic equation
  $\lambda = -\gamma - w f'(y^*) e^{-\lambda \tau}$ (Eq. (2.3), `main.tex:125`).
- `Papers.arxiv_2302_04754.IsSingleDelayHopf`,
  `Papers.arxiv_2302_04754.singleDelayHopfFreq`, and
  `Papers.arxiv_2302_04754.singleDelayHopfDelay`: the single-delay Hopf bifurcation conditions
  (Eq. (2.4), `main.tex:130-136`) and critical frequency and delay $(\omega_c, \tau_c)$
  (`main.tex:137-138`).
- `Papers.arxiv_2302_04754.IsSwitchedDDESolution`, `Papers.arxiv_2302_04754.masterRHS`,
  `Papers.arxiv_2302_04754.IsMasterSolution`, and
  `Papers.arxiv_2302_04754.twoStatePropensity`: the switched delay equation (Eq. (2.7),
  `main.tex:148`), the $N$-state continuous-time Markov chain master equation (Eq. (2.8),
  `main.tex:152`), and the two-state reduction (Eq. (2.9), `main.tex:165-169`).

## Main results

- `Papers.arxiv_2302_04754.hasDerivAt_hillFunction`, `strictMonoOn_hillFunction`,
  `tendsto_hillFunction_atTop`, `injOn_hillFunction`, and
  `existsUnique_hillFunction_eq_of_mem_Ico`: calculus, strict monotonicity, asymptotic saturation,
  injectivity on $[0, \infty)$ (`main.tex:209`), and unique inversion on $[0, 1)$ for the Hill
  function.
- `Papers.arxiv_2302_04754.isDNFSolution_const_iff_isDNFEquilibrium` and
  `existsUnique_isDNFEquilibrium_hillFunction`: steady-state characterization and existence and
  uniqueness of a nonnegative equilibrium (Eq. (2.2), `main.tex:117`).
- `Papers.arxiv_2302_04754.hasDerivAt_dnfDrift_linearization` and
  `isComplexLinearizedDNFSolution_exp_iff`: linearization around $y^*$ and equivalence between
  exponential modes and Eq. (2.3) (`main.tex:119-126`).
- `Papers.arxiv_2302_04754.isSingleDelayEigenvalue_I_mul_iff_isSingleDelayHopf`,
  `isSingleDelayEigenvalue_conj`, `not_isSingleDelayHopf_zero_delay`,
  `isSingleDelayEigenvalue_zero_delay_re_neg`, `singleDelayEigenvalue_re_neg_of_lt_gain`,
  `exists_pos_isSingleDelayHopf_iff`, `singleDelayHopfDelay_le_of_isSingleDelayHopf`,
  `singleDelayEigenvalue_re_neg_of_lt_hopfDelay`, and
  `exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay`: conjugate symmetry, sub-gain and
  subcritical left-half-plane stability ($\mathrm{Re}(\lambda) < 0$), absence of zero-delay Hopf
  roots, existence and minimality of the Hopf threshold $(\omega_c, \tau_c)$ when $a > \gamma > 0$,
  and supercritical instability ($\mathrm{Re}(\lambda) > 0$) for every $\tau > \tau_c$
  (`main.tex:127-141`).
- `Papers.arxiv_2302_04754.sum_masterRHS_eq_zero`, `hasDerivAt_sum_of_isMasterSolution`,
  `hasDerivWithinAt_Ici_of_isSwitchedDDESolution`, `masterRHS_twoState_zero`, and
  `masterRHS_twoState_eq_of_sum_eq_one`: right-differentiability of piecewise-deterministic DDE
  trajectories (`main.tex:146-154`), probability conservation, and two-state reduction.
- `Papers.arxiv_2302_04754.exists_isMasterSolution_twoState_nontrivial`,
  `exists_isDNFSolution_and_switched_hillFunction`, and
  `exists_isSwitchedDDESolution_piecewise_nontrivial`: non-degenerate joint-hypothesis witnesses for
  the two-state master equation, single-delay Hill feedback, and piecewise-deterministic DDEs.

## Source correspondence

- Eq. (2.1) (`main.tex:105-112`) ↔ `hillFunction`, `dnfDrift`, `IsDNFSolution`,
  `strictMonoOn_hillFunction`, `tendsto_hillFunction_atTop`
- `main.tex:205-209` ↔ `injOn_hillFunction`, `existsUnique_hillFunction_eq_of_mem_Ico`
- Eq. (2.2) (`main.tex:114-118`) ↔ `IsDNFEquilibrium`,
  `isDNFSolution_const_iff_isDNFEquilibrium`, `existsUnique_isDNFEquilibrium_hillFunction`
- `main.tex:119-122` ↔ `linearizedDNFDrift`, `IsLinearizedDNFSolution`,
  `IsComplexLinearizedDNFSolution`, `hasDerivAt_dnfDrift_linearization`
- Eq. (2.3) (`main.tex:123-126`) ↔ `IsSingleDelayEigenvalue`,
  `isComplexLinearizedDNFSolution_exp_iff`, `isSingleDelayEigenvalue_conj`
- Eq. (2.4) (`main.tex:127-141`) ↔ `IsSingleDelayHopf`,
  `isSingleDelayEigenvalue_I_mul_iff_isSingleDelayHopf`, `IsSingleDelayHopf.neg_div_eq_tan`,
  `not_isSingleDelayHopf_zero_delay`, `isSingleDelayEigenvalue_zero_delay_re_neg`,
  `singleDelayEigenvalue_re_neg_of_lt_gain`, `singleDelayHopfFreq`, `singleDelayHopfDelay`,
  `isSingleDelayHopf_singleDelayHopfDelay`, `exists_pos_isSingleDelayHopf_iff`,
  `singleDelayHopfDelay_le_of_isSingleDelayHopf`,
  `singleDelayEigenvalue_re_neg_of_lt_hopfDelay`,
  `exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay`
- Eq. (2.7) (`main.tex:146-154`) ↔ `IsSwitchedDDESolution`, `isSwitchedDDESolution_const_iff`,
  `hasDerivWithinAt_Ici_of_isSwitchedDDESolution`,
  `exists_isDNFSolution_and_switched_hillFunction`,
  `exists_isSwitchedDDESolution_piecewise_nontrivial`
- Eq. (2.8) (`main.tex:150-154`) ↔ `masterRHS`, `IsMasterSolution`,
  `sum_masterRHS_eq_zero`, `hasDerivAt_sum_of_isMasterSolution`
- Eq. (2.9) (`main.tex:165-169`) ↔ `twoStatePropensity`, `masterRHS_twoState_zero`,
  `masterRHS_twoState_eq_of_sum_eq_one`, `exists_isMasterSolution_twoState_nontrivial`

## References

- Bhargav R. Karamched and Christopher E. Miles, *Stochastic switching of delayed feedback
  suppresses oscillations in genetic regulatory systems*, `arXiv:2302.04754v2`, *Journal of the
  Royal Society Interface*, 20:20230059, 2023, `https://doi.org/10.1098/rsif.2023.0059`.
-/

public section

namespace Papers.arxiv_2302_04754

open Filter Topology

/-! ### Section 2: Hill Function and Delayed Negative Feedback Model (Eq. (2.1)) -/

/-- The Hill feedback function $f(y) = \frac{y^n}{K^n + y^n}$ from `main.tex:110`. -/
noncomputable def hillFunction (K : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  y ^ n / (K ^ n + y ^ n)

theorem hillFunction_def (K : ℝ) (n : ℕ) (y : ℝ) :
    hillFunction K n y = y ^ n / (K ^ n + y ^ n) := by
  rfl

@[simp]
theorem hillFunction_apply (K : ℝ) (n : ℕ) (y : ℝ) :
    hillFunction K n y = y ^ n / (K ^ n + y ^ n) := by
  rw [hillFunction_def]

/-- The derivative $f'(y) = \frac{n K^n y^{n - 1}}{(K^n + y^n)^2}$ of the Hill function
(`main.tex:110, 121`). -/
noncomputable def hillFunctionDeriv (K : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (n : ℝ) * K ^ n * y ^ (n - 1) / (K ^ n + y ^ n) ^ 2

theorem hillFunctionDeriv_def (K : ℝ) (n : ℕ) (y : ℝ) :
    hillFunctionDeriv K n y = (n : ℝ) * K ^ n * y ^ (n - 1) / (K ^ n + y ^ n) ^ 2 := by
  rfl

@[simp]
theorem hillFunctionDeriv_apply (K : ℝ) (n : ℕ) (y : ℝ) :
    hillFunctionDeriv K n y = (n : ℝ) * K ^ n * y ^ (n - 1) / (K ^ n + y ^ n) ^ 2 := by
  rw [hillFunctionDeriv_def]

/-- At zero concentration $y = 0$, the Hill function vanishes for $n \ge 1$ (`main.tex:110`). -/
theorem hillFunction_zero {K : ℝ} {n : ℕ} (hn : n ≠ 0) :
    hillFunction K n 0 = 0 := by
  simp [hillFunction, zero_pow hn]

/-- For $K > 0$ and $y \ge 0$, the denominator $K^n + y^n$ of the Hill function is strictly
positive. -/
theorem hillFunction_denom_pos {K y : ℝ} (hK : 0 < K) (hy : 0 ≤ y) (n : ℕ) :
    0 < K ^ n + y ^ n :=
  add_pos_of_pos_of_nonneg (pow_pos hK n) (pow_nonneg hy n)

/-- For $K > 0$ and $y \ge 0$, the Hill function takes values in $[0, 1)$ (`main.tex:108-111`). -/
theorem hillFunction_nonneg {K y : ℝ} (hK : 0 < K) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ hillFunction K n y :=
  div_nonneg (pow_nonneg hy n) (hillFunction_denom_pos hK hy n).le

/-- For $K > 0$ and $y \ge 0$, the Hill function is strictly bounded above by $1$
(`main.tex:108-111`). -/
theorem hillFunction_lt_one {K y : ℝ} (hK : 0 < K) (hy : 0 ≤ y) (n : ℕ) :
    hillFunction K n y < 1 := by
  rw [hillFunction_apply, div_lt_one (hillFunction_denom_pos hK hy n)]
  linarith [pow_pos hK n]

/-- Explicit derivative formula for the Hill function $f(y) = \frac{y^n}{K^n + y^n}$
(`main.tex:110, 121`). -/
theorem hasDerivAt_hillFunction {K y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hdenom : K ^ n + y ^ n ≠ 0) :
    HasDerivAt (hillFunction K n) (hillFunctionDeriv K n y) y := by
  unfold hillFunction hillFunctionDeriv
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ n) ((n : ℝ) * y ^ (n - 1)) y := hasDerivAt_pow n y
  have hden : HasDerivAt (fun x : ℝ ↦ K ^ n + x ^ n) (0 + (n : ℝ) * y ^ (n - 1)) y :=
    (hasDerivAt_const y (K ^ n)).add hpow
  rw [zero_add] at hden
  have hquot := hpow.div hden hdenom
  convert hquot using 1
  have hpow_mul : y ^ (n - 1) * y ^ 1 = y ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  calc
    (n : ℝ) * K ^ n * y ^ (n - 1) / (K ^ n + y ^ n) ^ 2
      = ((n : ℝ) * y ^ (n - 1) * (K ^ n + y ^ n) -
          (n : ℝ) * (y ^ (n - 1) * y ^ 1) * y ^ (n - 1)) / (K ^ n + y ^ n) ^ 2 := by
        rw [hpow_mul]
        ring
    _ = ((n : ℝ) * y ^ (n - 1) * (K ^ n + y ^ n) -
          y ^ n * ((n : ℝ) * y ^ (n - 1))) / (K ^ n + y ^ n) ^ 2 := by
        rw [hpow_mul]
        ring

/-- Evaluation of `deriv (hillFunction K n)` for $n \ge 1$ (`main.tex:110, 121`). -/
theorem deriv_hillFunction {K y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hdenom : K ^ n + y ^ n ≠ 0) :
    deriv (hillFunction K n) y = hillFunctionDeriv K n y :=
  (hasDerivAt_hillFunction hn hdenom).deriv

/-- For $K > 0$, $y > 0$, and $n \ge 1$, the derivative $f'(y)$ of the Hill function is strictly
positive (`main.tex:109-111`). -/
theorem hillFunctionDeriv_pos {K y : ℝ} {n : ℕ} (hK : 0 < K) (hy : 0 < y) (hn : 1 ≤ n) :
    0 < hillFunctionDeriv K n y := by
  rw [hillFunctionDeriv_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnum : 0 < (n : ℝ) * K ^ n * y ^ (n - 1) :=
    mul_pos (mul_pos hn_pos (pow_pos hK n)) (pow_pos hy (n - 1))
  exact div_pos hnum (sq_pos_of_pos (hillFunction_denom_pos hK hy.le n))

/-- The Hill function $f(y) = \frac{y^n}{K^n + y^n}$ is strictly increasing on $[0, \infty)$ for
$K > 0$ and $n \ge 1$ (`main.tex:108-111`). -/
theorem strictMonoOn_hillFunction {K : ℝ} {n : ℕ} (hK : 0 < K) (hn : 1 ≤ n) :
    StrictMonoOn (hillFunction K n) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hb0 : 0 ≤ b := hb
  have hpow : a ^ n < b ^ n := pow_lt_pow_left₀ hab ha0 (by omega)
  have hda : 0 < K ^ n + a ^ n := hillFunction_denom_pos hK ha0 n
  have hdb : 0 < K ^ n + b ^ n := hillFunction_denom_pos hK hb0 n
  rw [hillFunction_apply, hillFunction_apply, div_lt_div_iff₀ hda hdb]
  nlinarith [pow_pos hK n]

/-- The Hill function $f(y) = \frac{y^n}{K^n + y^n}$ converges to $1$ as $y \to \infty$ for
$n \ge 1$ ("monotonically increasing and finite at infinity", `main.tex:108-111`). -/
theorem tendsto_hillFunction_atTop (K : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (hillFunction K n) atTop (𝓝 1) := by
  have hpow : Tendsto (fun y : ℝ ↦ y ^ n) atTop atTop :=
    tendsto_pow_atTop (by omega)
  have hinv : Tendsto (fun y : ℝ ↦ (y ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hpow
  have hKdiv : Tendsto (fun y : ℝ ↦ K ^ n * (y ^ n)⁻¹) atTop (𝓝 (K ^ n * 0)) :=
    tendsto_const_nhds.mul hinv
  rw [mul_zero] at hKdiv
  have hden : Tendsto (fun y : ℝ ↦ K ^ n * (y ^ n)⁻¹ + 1) atTop (𝓝 (0 + 1)) :=
    hKdiv.add tendsto_const_nhds
  rw [zero_add] at hden
  have hquot : Tendsto (fun y : ℝ ↦ (K ^ n * (y ^ n)⁻¹ + 1)⁻¹) atTop (𝓝 1⁻¹) :=
    hden.inv₀ one_ne_zero
  rw [inv_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hyn : y ^ n ≠ 0 := pow_ne_zero n hy.ne'
  rw [hillFunction_apply]
  field_simp [hyn]

/-- The Hill function $f(y) = \frac{y^n}{K^n + y^n}$ is injective on $[0, \infty)$ for
$K > 0$ and $n \ge 1$ (`main.tex:209`). -/
theorem injOn_hillFunction {K : ℝ} {n : ℕ} (hK : 0 < K) (hn : 1 ≤ n) :
    Set.InjOn (hillFunction K n) (Set.Ici 0) :=
  (strictMonoOn_hillFunction hK hn).injOn

/-- For $K > 0$, $n \ge 1$, and every $e \in [0, 1)$, there exists a unique $\chi \ge 0$
satisfying $\frac{\chi^n}{K^n + \chi^n} = e$ (`main.tex:206-209`). -/
theorem existsUnique_hillFunction_eq_of_mem_Ico {K : ℝ} {n : ℕ} (hK : 0 < K) (hn : 1 ≤ n)
    {e : ℝ} (he : e ∈ Set.Ico (0 : ℝ) 1) :
    ∃! χ : ℝ, 0 ≤ χ ∧ hillFunction K n χ = e := by
  have hev : ∀ᶠ y in atTop, e < hillFunction K n y :=
    (tendsto_hillFunction_atTop K hn).eventually (Ioi_mem_nhds he.2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  let b : ℝ := max 0 M
  have hb0 : 0 ≤ b := le_max_left 0 M
  have hlt_b : e < hillFunction K n b := hM b (le_max_right 0 M)
  have hcont : ContinuousOn (hillFunction K n) (Set.Icc 0 b) := by
    have hfn : hillFunction K n = fun y ↦ y ^ n / (K ^ n + y ^ n) :=
      funext (hillFunction_apply K n)
    rw [hfn]
    refine ContinuousOn.div (continuousOn_id.pow n)
      (continuousOn_const.add (continuousOn_id.pow n)) ?_
    intro y hy
    exact (hillFunction_denom_pos hK hy.1 n).ne'
  have hzero : hillFunction K n 0 = 0 := hillFunction_zero (by omega)
  have hmem : e ∈ Set.Icc (hillFunction K n 0) (hillFunction K n b) := by
    rw [hzero]
    exact ⟨he.1, hlt_b.le⟩
  obtain ⟨χ, hχ_mem, hχ_eq⟩ := intermediate_value_Icc hb0 hcont hmem
  refine ⟨χ, ⟨hχ_mem.1, hχ_eq⟩, ?_⟩
  rintro χ' ⟨hχ'0, hχ'_eq⟩
  exact injOn_hillFunction hK hn hχ'0 hχ_mem.1 (hχ'_eq.trans hχ_eq.symm)

/-- Right-hand side $I - \gamma y - w f(y_\tau)$ of the delayed negative feedback differential
equation Eq. (2.1) (`main.tex:106`). -/
def dnfDrift (I γ w : ℝ) (f : ℝ → ℝ) (yNow yDel : ℝ) : ℝ :=
  I - γ * yNow - w * f yDel

theorem dnfDrift_def (I γ w : ℝ) (f : ℝ → ℝ) (yNow yDel : ℝ) :
    dnfDrift I γ w f yNow yDel = I - γ * yNow - w * f yDel := by
  rfl

@[simp]
theorem dnfDrift_apply (I γ w : ℝ) (f : ℝ → ℝ) (yNow yDel : ℝ) :
    dnfDrift I γ w f yNow yDel = I - γ * yNow - w * f yDel := by
  rw [dnfDrift_def]

/-- Predicate that a scalar trajectory $y : \mathbb{R} \to \mathbb{R}$ solves the delayed negative
feedback equation $\frac{\mathrm{d}y}{\mathrm{d}t} = I - \gamma y(t) - w f(y(t - \tau))$
(Eq. (2.1), `main.tex:106`). -/
def IsDNFSolution (I γ w τ : ℝ) (f : ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt y (dnfDrift I γ w f (y t) (y (t - τ))) t

theorem isDNFSolution_def (I γ w τ : ℝ) (f : ℝ → ℝ) (y : ℝ → ℝ) :
    IsDNFSolution I γ w τ f y =
      (∀ t : ℝ, HasDerivAt y (dnfDrift I γ w f (y t) (y (t - τ))) t) := by
  rfl

@[simp]
theorem isDNFSolution_iff {I γ w τ : ℝ} {f : ℝ → ℝ} {y : ℝ → ℝ} :
    IsDNFSolution I γ w τ f y ↔
      ∀ t : ℝ, HasDerivAt y (dnfDrift I γ w f (y t) (y (t - τ))) t := by
  rw [isDNFSolution_def]

/-! ### Subsection 2.1: Equilibrium, Linearization, and Hopf Bifurcation -/

/-- Equilibrium equation $\gamma y^* + w f(y^*) = I$ for the delayed negative feedback model
(Eq. (2.2), `main.tex:117`). -/
def IsDNFEquilibrium (I γ w : ℝ) (f : ℝ → ℝ) (yStar : ℝ) : Prop :=
  γ * yStar + w * f yStar = I

theorem isDNFEquilibrium_def (I γ w : ℝ) (f : ℝ → ℝ) (yStar : ℝ) :
    IsDNFEquilibrium I γ w f yStar = (γ * yStar + w * f yStar = I) := by
  rfl

@[simp]
theorem isDNFEquilibrium_iff {I γ w : ℝ} {f : ℝ → ℝ} {yStar : ℝ} :
    IsDNFEquilibrium I γ w f yStar ↔ γ * yStar + w * f yStar = I := by
  rw [isDNFEquilibrium_def]

/-- A constant function $y(t) \equiv y^*$ solves Eq. (2.1) if and only if $y^*$ satisfies the
equilibrium condition Eq. (2.2) (`main.tex:114-118`). -/
theorem isDNFSolution_const_iff_isDNFEquilibrium (I γ w τ : ℝ) (f : ℝ → ℝ) (yStar : ℝ) :
    IsDNFSolution I γ w τ f (fun _ ↦ yStar) ↔ IsDNFEquilibrium I γ w f yStar := by
  rw [isDNFSolution_iff, isDNFEquilibrium_iff]
  constructor
  · intro h
    have h0 := (h 0).unique (hasDerivAt_const (0 : ℝ) yStar)
    linarith [dnfDrift_apply I γ w f yStar yStar]
  · intro heq t
    have hdrift : dnfDrift I γ w f yStar yStar = 0 := by
      rw [dnfDrift_apply]
      linarith
    rw [hdrift]
    exact hasDerivAt_const t yStar

/-- Existence and uniqueness of a nonnegative equilibrium $y^* \ge 0$ satisfying
$\gamma y^* + w f(y^*) = I$ (Eq. (2.2), `main.tex:117`) for the Hill function
$f(y) = \frac{y^n}{K^n + y^n}$ when $I \ge 0$, $\gamma > 0$, $w \ge 0$, $K > 0$, and $n \ge 1$. -/
theorem existsUnique_isDNFEquilibrium_hillFunction {I γ w K : ℝ} {n : ℕ}
    (hI : 0 ≤ I) (hγ : 0 < γ) (hw : 0 ≤ w) (hK : 0 < K) (hn : 1 ≤ n) :
    ∃! yStar : ℝ, 0 ≤ yStar ∧ IsDNFEquilibrium I γ w (hillFunction K n) yStar := by
  let g : ℝ → ℝ := fun y ↦ γ * y + w * hillFunction K n y
  have hg_strict : StrictMonoOn g (Set.Ici 0) := by
    intro a ha b hb hab
    have h1 : γ * a < γ * b := mul_lt_mul_of_pos_left hab hγ
    have h2 : w * hillFunction K n a ≤ w * hillFunction K n b :=
      mul_le_mul_of_nonneg_left (strictMonoOn_hillFunction hK hn ha hb hab).le hw
    linarith
  have hg_cont : ContinuousOn g (Set.Icc 0 (I / γ)) := by
    refine ContinuousOn.add (continuousOn_const.mul continuousOn_id) (continuousOn_const.mul ?_)
    refine ContinuousOn.div (continuousOn_id.pow n)
      (continuousOn_const.add (continuousOn_id.pow n)) ?_
    intro y hy
    exact (hillFunction_denom_pos hK hy.1 n).ne'
  have h0_le : 0 ≤ I / γ := div_nonneg hI hγ.le
  have hg0 : g 0 = 0 := by
    have hn0 : n ≠ 0 := by omega
    dsimp [g]
    rw [hillFunction_zero hn0]
    ring
  have hg_top : I ≤ g (I / γ) := by
    have h1 : γ * (I / γ) = I := mul_div_cancel₀ I hγ.ne'
    have h2 : 0 ≤ w * hillFunction K n (I / γ) :=
      mul_nonneg hw (hillFunction_nonneg hK h0_le n)
    dsimp [g]
    linarith
  have hmem : I ∈ Set.Icc (g 0) (g (I / γ)) := by
    rw [hg0]
    exact ⟨hI, hg_top⟩
  obtain ⟨yStar, hyStar_mem, hyStar_eq⟩ := intermediate_value_Icc h0_le hg_cont hmem
  refine ⟨yStar, ⟨hyStar_mem.1, hyStar_eq⟩, ?_⟩
  rintro y ⟨hy0, hy_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hg_strict hy0 hyStar_mem.1 hlt
    dsimp [g] at this hyStar_eq
    rw [isDNFEquilibrium_iff] at hy_eq
    linarith
  · have := hg_strict hyStar_mem.1 hy0 hgt
    dsimp [g] at this hyStar_eq
    rw [isDNFEquilibrium_iff] at hy_eq
    linarith

/-- Right-hand side $-\gamma u - w f'(y^*) u_\tau$ of the linearized delayed negative feedback
equation (`main.tex:121`). -/
def linearizedDNFDrift (γ w fp : ℝ) (uNow uDel : ℝ) : ℝ :=
  -γ * uNow - w * fp * uDel

theorem linearizedDNFDrift_def (γ w fp : ℝ) (uNow uDel : ℝ) :
    linearizedDNFDrift γ w fp uNow uDel = -γ * uNow - w * fp * uDel := by
  rfl

@[simp]
theorem linearizedDNFDrift_apply (γ w fp : ℝ) (uNow uDel : ℝ) :
    linearizedDNFDrift γ w fp uNow uDel = -γ * uNow - w * fp * uDel := by
  rw [linearizedDNFDrift_def]

/-- First-order linearization of the delayed negative feedback drift around an equilibrium $y^*$
satisfying $\gamma y^* + w f(y^*) = I$ (`main.tex:119-122`). -/
theorem hasDerivAt_dnfDrift_linearization {I γ w yStar fp uNow uDel : ℝ} {f : ℝ → ℝ}
    (heq : IsDNFEquilibrium I γ w f yStar) (hf : HasDerivAt f fp yStar) :
    dnfDrift I γ w f yStar yStar = 0 ∧
      HasDerivAt (fun ε : ℝ ↦ dnfDrift I γ w f (yStar + ε * uNow) (yStar + ε * uDel))
        (linearizedDNFDrift γ w fp uNow uDel) 0 := by
  refine ⟨?_, ?_⟩
  · rw [isDNFEquilibrium_iff] at heq
    rw [dnfDrift_def]
    linarith
  · have h1 : HasDerivAt (fun ε : ℝ ↦ yStar + ε * uNow) uNow 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const uNow).const_add yStar
      simpa only [one_mul] using h
    have h2 : HasDerivAt (fun ε : ℝ ↦ yStar + ε * uDel) uDel 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const uDel).const_add yStar
      simpa only [one_mul] using h
    have hf_comp : HasDerivAt (fun ε : ℝ ↦ f (yStar + ε * uDel)) (fp * uDel) 0 := by
      have hy0 : yStar + (0 : ℝ) * uDel = yStar := by ring
      have hf' : HasDerivAt f fp (yStar + (0 : ℝ) * uDel) := by
        rw [hy0]
        exact hf
      exact hf'.comp (0 : ℝ) h2
    have htotal : HasDerivAt
        (fun ε : ℝ ↦ I - γ * (yStar + ε * uNow) - w * f (yStar + ε * uDel))
        (0 - γ * uNow - w * (fp * uDel)) 0 :=
      HasDerivAt.sub (HasDerivAt.sub (hasDerivAt_const (0 : ℝ) I) (h1.const_mul γ))
        (hf_comp.const_mul w)
    refine htotal.congr_deriv ?_
    rw [linearizedDNFDrift_def]
    ring

/-- Predicate that $u : \mathbb{R} \to \mathbb{R}$ solves the linearized delayed negative feedback
equation $\frac{\mathrm{d}u}{\mathrm{d}t} = -\gamma u(t) - w f'(y^*) u(t - \tau)$
(`main.tex:121`). -/
def IsLinearizedDNFSolution (γ w fp τ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (linearizedDNFDrift γ w fp (u t) (u (t - τ))) t

theorem isLinearizedDNFSolution_def (γ w fp τ : ℝ) (u : ℝ → ℝ) :
    IsLinearizedDNFSolution γ w fp τ u =
      (∀ t : ℝ, HasDerivAt u (linearizedDNFDrift γ w fp (u t) (u (t - τ))) t) := by
  rfl

@[simp]
theorem isLinearizedDNFSolution_iff {γ w fp τ : ℝ} {u : ℝ → ℝ} :
    IsLinearizedDNFSolution γ w fp τ u ↔
      ∀ t : ℝ, HasDerivAt u (linearizedDNFDrift γ w fp (u t) (u (t - τ))) t := by
  rw [isLinearizedDNFSolution_def]

/-- Complexified linearized delayed negative feedback equation
$\frac{\mathrm{d}u}{\mathrm{d}t} = -\gamma u(t) - w f'(y^*) u(t - \tau)$ for complex-valued modes
$u : \mathbb{R} \to \mathbb{C}$ (`main.tex:121-125`). -/
def IsComplexLinearizedDNFSolution (γ w fp τ : ℝ) (u : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (-(γ : ℂ) * u t - ((w * fp : ℝ) : ℂ) * u (t - τ)) t

theorem isComplexLinearizedDNFSolution_def (γ w fp τ : ℝ) (u : ℝ → ℂ) :
    IsComplexLinearizedDNFSolution γ w fp τ u =
      (∀ t : ℝ, HasDerivAt u (-(γ : ℂ) * u t - ((w * fp : ℝ) : ℂ) * u (t - τ)) t) := by
  rfl

@[simp]
theorem isComplexLinearizedDNFSolution_iff {γ w fp τ : ℝ} {u : ℝ → ℂ} :
    IsComplexLinearizedDNFSolution γ w fp τ u ↔
      ∀ t : ℝ, HasDerivAt u (-(γ : ℂ) * u t - ((w * fp : ℝ) : ℂ) * u (t - τ)) t := by
  rw [isComplexLinearizedDNFSolution_def]

/-- Characteristic eigenvalue equation $\lambda = -\gamma - a e^{-\lambda \tau}$ (with
$a = w f'(y^*)$) for the linearized single-delay equation (Eq. (2.3), `main.tex:125`). -/
def IsSingleDelayEigenvalue (γ a τ : ℝ) (lam : ℂ) : Prop :=
  lam = -(γ : ℂ) - (a : ℂ) * Complex.exp (-lam * (τ : ℂ))

theorem isSingleDelayEigenvalue_def (γ a τ : ℝ) (lam : ℂ) :
    IsSingleDelayEigenvalue γ a τ lam =
      (lam = -(γ : ℂ) - (a : ℂ) * Complex.exp (-lam * (τ : ℂ))) := by
  rfl

@[simp]
theorem isSingleDelayEigenvalue_iff {γ a τ : ℝ} {lam : ℂ} :
    IsSingleDelayEigenvalue γ a τ lam ↔
      lam = -(γ : ℂ) - (a : ℂ) * Complex.exp (-lam * (τ : ℂ)) := by
  rw [isSingleDelayEigenvalue_def]

/-- The exponential mode $u(t) = K e^{\lambda t}$ ($K \neq 0$) solves the linearized delayed
negative feedback equation if and only if $\lambda$ satisfies the eigenvalue equation
Eq. (2.3) (`main.tex:123-126`). -/
theorem isComplexLinearizedDNFSolution_exp_iff {γ w fp τ : ℝ} {K lam : ℂ} (hK : K ≠ 0) :
    IsComplexLinearizedDNFSolution γ w fp τ (fun t : ℝ ↦ K * Complex.exp (lam * (t : ℂ))) ↔
      IsSingleDelayEigenvalue γ (w * fp) τ lam := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ K * Complex.exp (lam * (s : ℂ)))
      (K * (Complex.exp (lam * (t : ℂ)) * lam)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul lam
    exact (hlin.cexp).const_mul K
  have hexp_sub : ∀ t : ℝ,
      Complex.exp (lam * ((t - τ : ℝ) : ℂ)) =
        Complex.exp (lam * (t : ℂ)) * Complex.exp (-lam * (τ : ℂ)) := by
    intro t
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  constructor
  · intro hsol
    have h0 := (hsol 0).unique (hderiv 0)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub,
      Complex.ofReal_neg] at h0
    have hneg : lam * -(τ : ℂ) = -lam * (τ : ℂ) := by ring
    rw [hneg] at h0
    have h0' : K * lam = K * (-(γ : ℂ) - ((w * fp : ℝ) : ℂ) * Complex.exp (-lam * (τ : ℂ))) := by
      linear_combination -h0
    rw [isSingleDelayEigenvalue_iff]
    exact (mul_right_inj' hK).mp h0'
  · intro heig t
    rw [isSingleDelayEigenvalue_iff] at heig
    refine (hderiv t).congr_deriv ?_
    dsimp only
    rw [hexp_sub t]
    linear_combination (K * Complex.exp (lam * (t : ℂ))) * heig

/-- Complex conjugate symmetry of the single-delay characteristic equation Eq. (2.3)
(`main.tex:125, 137`): $\overline{\lambda}$ is a characteristic root if and only if $\lambda$ is.
-/
theorem isSingleDelayEigenvalue_conj {γ a τ : ℝ} {lam : ℂ} :
    IsSingleDelayEigenvalue γ a τ (star lam) ↔ IsSingleDelayEigenvalue γ a τ lam := by
  simp only [isSingleDelayEigenvalue_iff]
  have hstar : ∀ z : ℂ, star z = starRingEnd ℂ z := fun _ ↦ rfl
  have hexp : Complex.exp (-(star lam) * (τ : ℂ)) =
      star (Complex.exp (-lam * (τ : ℂ))) := by
    rw [hstar, hstar, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal]
  have hrhs : -(γ : ℂ) - (a : ℂ) * Complex.exp (-(star lam) * (τ : ℂ)) =
      star (-(γ : ℂ) - (a : ℂ) * Complex.exp (-lam * (τ : ℂ))) := by
    rw [hexp, hstar, hstar]
    simp only [map_sub, map_neg, map_mul, Complex.conj_ofReal]
  rw [hrhs]
  exact star_inj

/-- Single-delay Hopf bifurcation conditions $\omega = a \sin(\omega \tau)$ and
$-\gamma = a \cos(\omega \tau)$ (with $a = w f'(y^*)$) obtained by setting $\lambda = i \omega$
in Eq. (2.3) (Eq. (2.4), `main.tex:130-136`). -/
def IsSingleDelayHopf (γ a τ ω : ℝ) : Prop :=
  ω = a * Real.sin (ω * τ) ∧ -γ = a * Real.cos (ω * τ)

theorem isSingleDelayHopf_def (γ a τ ω : ℝ) :
    IsSingleDelayHopf γ a τ ω =
      (ω = a * Real.sin (ω * τ) ∧ -γ = a * Real.cos (ω * τ)) := by
  rfl

@[simp]
theorem isSingleDelayHopf_iff {γ a τ ω : ℝ} :
    IsSingleDelayHopf γ a τ ω ↔
      ω = a * Real.sin (ω * τ) ∧ -γ = a * Real.cos (ω * τ) := by
  rw [isSingleDelayHopf_def]

/-- A purely imaginary eigenvalue $\lambda = i \omega$ ($\omega \in \mathbb{R}$) satisfies
Eq. (2.3) if and only if $(\gamma, a, \tau, \omega)$ satisfies the Hopf bifurcation
conditions Eq. (2.4) (`main.tex:129-136`). -/
theorem isSingleDelayEigenvalue_I_mul_iff_isSingleDelayHopf (γ a τ ω : ℝ) :
    IsSingleDelayEigenvalue γ a τ (Complex.I * (ω : ℂ)) ↔ IsSingleDelayHopf γ a τ ω := by
  rw [isSingleDelayEigenvalue_iff, isSingleDelayHopf_iff]
  have hexp : Complex.exp (-(Complex.I * (ω : ℂ)) * (τ : ℂ)) =
      (Real.cos (ω * τ) : ℂ) - Complex.I * (Real.sin (ω * τ) : ℂ) := by
    have harg : -(Complex.I * (ω : ℂ)) * (τ : ℂ) = ((-(ω * τ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, Complex.ext_iff]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, one_mul, sub_self, Complex.sub_re, Complex.neg_re, Complex.mul_im,
    add_zero, zero_add, Complex.sub_im, Complex.neg_im]
  constructor
  · rintro ⟨hre, him⟩
    constructor <;> linarith
  · rintro ⟨him, hre⟩
    constructor <;> linarith

/-- The first two Hopf conditions $\omega = a \sin(\omega \tau)$ and $-\gamma = a \cos(\omega \tau)$
imply the third Hopf condition $-\frac{\omega}{\gamma} = \tan(\omega \tau)$ (Eq. (2.4),
`main.tex:134`) whenever $\gamma \neq 0$. -/
theorem IsSingleDelayHopf.neg_div_eq_tan {γ a τ ω : ℝ}
    (h : IsSingleDelayHopf γ a τ ω) (hγ : γ ≠ 0) :
    -ω / γ = Real.tan (ω * τ) := by
  rcases h with ⟨hsin, hcos⟩
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_mul] at hcos
    exact hγ (neg_eq_zero.mp hcos)
  rw [Real.tan_eq_sin_div_cos, ← mul_div_mul_left (Real.sin (ω * τ)) (Real.cos (ω * τ)) ha,
    ← hsin, ← hcos]
  ring

/-- Squaring and adding the single-delay Hopf conditions Eq. (2.4) yields the frequency-gain
identity $\omega^2 + \gamma^2 = a^2$ (`main.tex:132-133`). -/
theorem IsSingleDelayHopf.sq_add_sq_eq {γ a τ ω : ℝ} (h : IsSingleDelayHopf γ a τ ω) :
    ω ^ 2 + γ ^ 2 = a ^ 2 := by
  rcases h with ⟨hsin, hcos⟩
  calc
    ω ^ 2 + γ ^ 2
      = ω ^ 2 + (-γ) ^ 2 := by ring
    _ = (a * Real.sin (ω * τ)) ^ 2 + (a * Real.cos (ω * τ)) ^ 2 := by
        rw [← hsin, ← hcos]
    _ = a ^ 2 * (Real.sin (ω * τ) ^ 2 + Real.cos (ω * τ) ^ 2) := by ring
    _ = a ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- In the absence of delay ($\tau = 0$), the Hopf conditions Eq. (2.4) force $\omega = 0$
and cannot be satisfied when $\gamma > 0$ and $a = w f'(y^*) \ge 0$ (`main.tex:137`). -/
theorem not_isSingleDelayHopf_zero_delay {γ a ω : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) :
    ¬ IsSingleDelayHopf γ a 0 ω := by
  rintro ⟨_, hcos⟩
  rw [mul_zero, Real.cos_zero, mul_one] at hcos
  linarith

/-- At zero delay $\tau = 0$, every root of the single-delay characteristic equation
Eq. (2.3) is real and strictly negative when $\gamma > 0$ and $a \ge 0$ (`main.tex:137`). -/
theorem isSingleDelayEigenvalue_zero_delay_re_neg {γ a : ℝ} {lam : ℂ}
    (hγ : 0 < γ) (ha : 0 ≤ a) (h : IsSingleDelayEigenvalue γ a 0 lam) :
    lam.re < 0 ∧ lam.im = 0 := by
  rw [isSingleDelayEigenvalue_iff, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  rw [h]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.sub_im, Complex.neg_im,
    Complex.ofReal_im, neg_zero, sub_self, and_true]
  linarith

/-- When $|a| \le \gamma$, no positive frequency $\omega > 0$ can satisfy the single-delay Hopf
conditions Eq. (2.4) for any delay $\tau \in \mathbb{R}$. -/
theorem not_exists_pos_isSingleDelayHopf_of_le {γ a : ℝ} (ha : |a| ≤ γ) :
    ¬ ∃ ω > 0, ∃ τ > 0, IsSingleDelayHopf γ a τ ω := by
  rintro ⟨ω, hω, τ, _, hhopf⟩
  have hsq := hhopf.sq_add_sq_eq
  have ha_sq : a ^ 2 ≤ γ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hω_sq : 0 < ω ^ 2 := sq_pos_of_pos hω
  linarith

/-- When $\gamma > 0$, $|a| < \gamma$, and $\tau \ge 0$, every complex root $\lambda$ of the
single-delay characteristic equation Eq. (2.3) lies strictly in the open left half-plane
$\mathrm{Re}(\lambda) < 0$ (`main.tex:125, 137`). -/
theorem singleDelayEigenvalue_re_neg_of_lt_gain {γ a τ : ℝ} {lam : ℂ}
    (hγ : 0 < γ) (ha : |a| < γ) (hτ : 0 ≤ τ) (heig : IsSingleDelayEigenvalue γ a τ lam) :
    lam.re < 0 := by
  by_contra hnonneg
  push Not at hnonneg
  rw [isSingleDelayEigenvalue_iff] at heig
  have hexp_re : (Complex.exp (-lam * (τ : ℂ))).re =
      Real.exp (-lam.re * τ) * Real.cos (lam.im * τ) := by
    rw [Complex.exp_re]
    have hre_arg : (-lam * (τ : ℂ)).re = -lam.re * τ := by simp
    have him_arg : (-lam * (τ : ℂ)).im = -(lam.im * τ) := by simp
    rw [hre_arg, him_arg, Real.cos_neg]
  have hre_eq := congrArg Complex.re heig
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre_eq
  rw [hexp_re] at hre_eq
  rcases eq_or_ne a 0 with rfl | _
  · rw [zero_mul, sub_zero] at hre_eq
    linarith [neg_lt_zero.mpr hγ]
  · have hexp_pos : 0 < Real.exp (-lam.re * τ) := Real.exp_pos _
    have hexp_le : Real.exp (-lam.re * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hcos_le : |Real.cos (lam.im * τ)| ≤ 1 := Real.abs_cos_le_one _
    have hprod_le : |Real.exp (-lam.re * τ) * Real.cos (lam.im * τ)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hexp_pos]
      nlinarith [abs_nonneg (Real.cos (lam.im * τ))]
    have hterm_le : |a * (Real.exp (-lam.re * τ) * Real.cos (lam.im * τ))| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) hprod_le
    have hneg_le : -|a| ≤ a * (Real.exp (-lam.re * τ) * Real.cos (lam.im * τ)) := by
      linarith [neg_abs_le (a * (Real.exp (-lam.re * τ) * Real.cos (lam.im * τ)))]
    linarith

/-- The critical single-delay Hopf bifurcation frequency
$\omega_c = \sqrt{a^2 - \gamma^2}$ (`main.tex:137-138`). -/
noncomputable def singleDelayHopfFreq (γ a : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 - γ ^ 2)

theorem singleDelayHopfFreq_def (γ a : ℝ) :
    singleDelayHopfFreq γ a = Real.sqrt (a ^ 2 - γ ^ 2) := by
  rfl

@[simp]
theorem singleDelayHopfFreq_apply (γ a : ℝ) :
    singleDelayHopfFreq γ a = Real.sqrt (a ^ 2 - γ ^ 2) := by
  rw [singleDelayHopfFreq_def]

/-- The critical single-delay Hopf bifurcation delay
$\tau_c = \frac{\arccos(-\gamma / a)}{\omega_c}$ (`main.tex:137-138`). -/
noncomputable def singleDelayHopfDelay (γ a : ℝ) : ℝ :=
  Real.arccos (-γ / a) / singleDelayHopfFreq γ a

theorem singleDelayHopfDelay_def (γ a : ℝ) :
    singleDelayHopfDelay γ a = Real.arccos (-γ / a) / singleDelayHopfFreq γ a := by
  rfl

@[simp]
theorem singleDelayHopfDelay_apply (γ a : ℝ) :
    singleDelayHopfDelay γ a = Real.arccos (-γ / a) / singleDelayHopfFreq γ a := by
  rw [singleDelayHopfDelay_def]

/-- When $0 \le \gamma < a$, the critical Hopf frequency $\omega_c = \sqrt{a^2 - \gamma^2}$ is
strictly positive. -/
theorem singleDelayHopfFreq_pos {γ a : ℝ} (hγ : 0 ≤ γ) (ha : γ < a) :
    0 < singleDelayHopfFreq γ a := by
  rw [singleDelayHopfFreq_apply]
  refine Real.sqrt_pos.mpr ?_
  have hsq : γ ^ 2 < a ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hγ, abs_of_pos (hγ.trans_lt ha)]; exact ha)
  linarith

/-- When $0 \le \gamma < a$, we have $\omega_c^2 = a^2 - \gamma^2$. -/
theorem singleDelayHopfFreq_sq {γ a : ℝ} (hγ : 0 ≤ γ) (ha : γ < a) :
    singleDelayHopfFreq γ a ^ 2 = a ^ 2 - γ ^ 2 := by
  rw [singleDelayHopfFreq_apply, Real.sq_sqrt]
  have hsq : γ ^ 2 < a ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hγ, abs_of_pos (hγ.trans_lt ha)]; exact ha)
  linarith

/-- When $0 < \gamma < a$, the critical Hopf phase $\omega_c \tau_c = \arccos(-\gamma / a)$ lies
strictly in $(\pi / 2, \pi)$. -/
theorem arccos_neg_div_mem_Ioo {γ a : ℝ} (hγ : 0 < γ) (ha : γ < a) :
    Real.arccos (-γ / a) ∈ Set.Ioo (Real.pi / 2) Real.pi := by
  have ha0 : 0 < a := hγ.trans ha
  have hneg : -γ / a < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) ha0
  have hgt : -1 < -γ / a := by
    rw [lt_div_iff₀ ha0]
    linarith
  refine ⟨?_, Real.arccos_lt_pi.mpr hgt⟩
  by_contra hle
  push Not at hle
  have hnonneg := Real.arccos_le_pi_div_two.mp hle
  linarith

/-- When $0 < \gamma < a$, the critical Hopf delay $\tau_c$ is strictly positive. -/
theorem singleDelayHopfDelay_pos {γ a : ℝ} (hγ : 0 < γ) (ha : γ < a) :
    0 < singleDelayHopfDelay γ a := by
  rw [singleDelayHopfDelay_apply]
  have hθ := (arccos_neg_div_mem_Ioo hγ ha).1
  have hpi : 0 < Real.pi / 2 := by positivity
  exact div_pos (hpi.trans hθ) (singleDelayHopfFreq_pos hγ.le ha)

/-- When $0 < \gamma < a$, the critical pair $(\omega_c, \tau_c)$ satisfies the single-delay Hopf
bifurcation conditions Eq. (2.4) (`main.tex:137-138`). -/
theorem isSingleDelayHopf_singleDelayHopfDelay {γ a : ℝ} (hγ : 0 < γ) (ha : γ < a) :
    IsSingleDelayHopf γ a (singleDelayHopfDelay γ a) (singleDelayHopfFreq γ a) := by
  have ha0 : 0 < a := hγ.trans ha
  have hω : 0 < singleDelayHopfFreq γ a := singleDelayHopfFreq_pos hγ.le ha
  have hprod : singleDelayHopfFreq γ a * singleDelayHopfDelay γ a = Real.arccos (-γ / a) := by
    rw [singleDelayHopfDelay_apply]
    exact mul_div_cancel₀ _ hω.ne'
  have hle1 : -1 ≤ -γ / a := by
    rw [le_div_iff₀ ha0]
    linarith
  have hle2 : -γ / a ≤ 1 := by
    rw [div_le_iff₀ ha0]
    linarith
  rw [isSingleDelayHopf_iff, hprod, Real.cos_arccos hle1 hle2, Real.sin_arccos]
  constructor
  · have hinside : 1 - (-γ / a) ^ 2 = (a ^ 2 - γ ^ 2) / a ^ 2 := by
      field_simp [ha0.ne']
    rw [hinside, Real.sqrt_div (sub_nonneg.mpr (by nlinarith)), Real.sqrt_sq ha0.le,
      mul_div_cancel₀ _ ha0.ne', singleDelayHopfFreq_apply]
  · exact (mul_div_cancel₀ (-γ) ha0.ne').symm

/-- Necessary and sufficient condition for the existence of a positive Hopf pair
$(\omega_c, \tau_c)$ with $\omega_c > 0$ and $\tau_c > 0$ satisfying Eq. (2.4) when
$\gamma > 0$ and $a \ge 0$: such a pair exists if and only if $a > \gamma$ (`main.tex:130-138`). -/
theorem exists_pos_isSingleDelayHopf_iff {γ a : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) :
    (∃ ω > 0, ∃ τ > 0, IsSingleDelayHopf γ a τ ω) ↔ γ < a := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact not_exists_pos_isSingleDelayHopf_of_le (by rwa [abs_of_nonneg ha]) h
  · intro hlt
    exact ⟨singleDelayHopfFreq γ a, singleDelayHopfFreq_pos hγ.le hlt,
      singleDelayHopfDelay γ a, singleDelayHopfDelay_pos hγ hlt,
      isSingleDelayHopf_singleDelayHopfDelay hγ hlt⟩

/-- Any positive angle $\theta > 0$ with $\cos \theta \le u$ (where $u \in [-1, 1]$) satisfies
$\theta \ge \arccos u$, because $\cos$ is strictly decreasing on $[0, \pi]$. -/
theorem arccos_le_of_cos_le {θ u : ℝ} (hθ : 0 ≤ θ) (hu1 : -1 ≤ u) (hu2 : u ≤ 1)
    (hcos : Real.cos θ ≤ u) :
    Real.arccos u ≤ θ := by
  by_contra hlt
  push Not at hlt
  have harc_le : Real.arccos u ≤ Real.pi := Real.arccos_le_pi u
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hθ, hlt.le.trans harc_le⟩
  have harc_mem : Real.arccos u ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg u, harc_le⟩
  have hgt := Real.strictAntiOn_cos hθ_mem harc_mem hlt
  rw [Real.cos_arccos hu1 hu2] at hgt
  linarith

/-- The critical delay $\tau_c = \text{singleDelayHopfDelay }\gamma\,a$ is the minimal positive
delay admitting a positive Hopf frequency $\omega > 0$ (`main.tex:137-138`). -/
theorem singleDelayHopfDelay_le_of_isSingleDelayHopf {γ a τ ω : ℝ}
    (hγ : 0 < γ) (ha : 0 < a) (hτ : 0 < τ) (hω : 0 < ω) (hhopf : IsSingleDelayHopf γ a τ ω) :
    singleDelayHopfDelay γ a ≤ τ := by
  have hsq := hhopf.sq_add_sq_eq
  have hlt : γ < a := by
    have : γ ^ 2 < a ^ 2 := by
      have : 0 < ω ^ 2 := sq_pos_of_pos hω
      linarith
    nlinarith
  have hω_eq : ω = singleDelayHopfFreq γ a := by
    rw [singleDelayHopfFreq_apply]
    have : ω ^ 2 = a ^ 2 - γ ^ 2 := by linarith
    rw [← this, Real.sqrt_sq hω.le]
  have hcos : Real.cos (ω * τ) = -γ / a := by
    have h2 := hhopf.2
    rw [eq_div_iff ha.ne']
    linarith
  have hu1 : -1 ≤ -γ / a := by rw [le_div_iff₀ ha]; linarith
  have hu2 : -γ / a ≤ 1 := by rw [div_le_iff₀ ha]; linarith
  have hθ : Real.arccos (-γ / a) ≤ ω * τ :=
    arccos_le_of_cos_le (mul_pos hω hτ).le hu1 hu2 hcos.le
  rw [singleDelayHopfDelay_apply, ← hω_eq, div_le_iff₀ hω, mul_comm]
  exact hθ

private theorem singleDelayEigenvalue_re_neg_of_lt_hopfDelay_im_nonneg {γ a τ : ℝ} {lam : ℂ}
    (hγ : 0 < γ) (ha : γ < a) (hτ0 : 0 ≤ τ) (hτ : τ < singleDelayHopfDelay γ a)
    (heig : IsSingleDelayEigenvalue γ a τ lam) (him : 0 ≤ lam.im) :
    lam.re < 0 := by
  have ha0 : 0 < a := hγ.trans ha
  by_contra hnonneg
  push Not at hnonneg
  rw [isSingleDelayEigenvalue_iff] at heig
  have hexp_re : (Complex.exp (-lam * (τ : ℂ))).re =
      Real.exp (-lam.re * τ) * Real.cos (lam.im * τ) := by
    rw [Complex.exp_re]
    have hre_arg : (-lam * (τ : ℂ)).re = -lam.re * τ := by simp
    have him_arg : (-lam * (τ : ℂ)).im = -(lam.im * τ) := by simp
    rw [hre_arg, him_arg, Real.cos_neg]
  have hexp_im : (Complex.exp (-lam * (τ : ℂ))).im =
      -(Real.exp (-lam.re * τ) * Real.sin (lam.im * τ)) := by
    rw [Complex.exp_im]
    have hre_arg : (-lam * (τ : ℂ)).re = -lam.re * τ := by simp
    have him_arg : (-lam * (τ : ℂ)).im = -(lam.im * τ) := by simp
    rw [hre_arg, him_arg, Real.sin_neg]
    ring
  have hre_eq := congrArg Complex.re heig
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre_eq
  rw [hexp_re] at hre_eq
  have him_eq := congrArg Complex.im heig
  simp only [Complex.sub_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im,
    Complex.ofReal_re, zero_mul, add_zero, zero_sub] at him_eq
  rw [hexp_im] at him_eq
  let r : ℝ := Real.exp (-lam.re * τ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rcases eq_or_lt_of_le him with him0 | him_pos
  · rw [← him0, zero_mul, Real.cos_zero, mul_one] at hre_eq
    have har : 0 < a * r := mul_pos ha0 hr_pos
    linarith
  · have hre_plus : lam.re + γ = -(a * r * Real.cos (lam.im * τ)) := by
      dsimp [r] at hre_eq ⊢
      linarith
    have him_pos_eq : lam.im = a * r * Real.sin (lam.im * τ) := by
      dsimp [r] at him_eq ⊢
      linarith
    have hsq_sum : (lam.re + γ) ^ 2 + lam.im ^ 2 = (a * r) ^ 2 := by
      have hsq_re : (lam.re + γ) ^ 2 = (-(a * r * Real.cos (lam.im * τ))) ^ 2 := by rw [hre_plus]
      have hsq_im : lam.im ^ 2 = (a * r * Real.sin (lam.im * τ)) ^ 2 :=
        congrArg (· ^ 2) him_pos_eq
      calc
        (lam.re + γ) ^ 2 + lam.im ^ 2
          = (-(a * r * Real.cos (lam.im * τ))) ^ 2 + (a * r * Real.sin (lam.im * τ)) ^ 2 := by
            rw [hsq_re, hsq_im]
        _ = (a * r) ^ 2 * (Real.cos (lam.im * τ) ^ 2 + Real.sin (lam.im * τ) ^ 2) := by ring
        _ = (a * r) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have har_sq : (a * r) ^ 2 ≤ a ^ 2 := by
      have : a * r ≤ a := mul_le_of_le_one_right ha0.le hr_le
      nlinarith [mul_pos ha0 hr_pos]
    have hsg_sq : γ ^ 2 ≤ (lam.re + γ) ^ 2 := by nlinarith
    have him_le_wc : lam.im ≤ singleDelayHopfFreq γ a := by
      rw [singleDelayHopfFreq_apply]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hwc_pos : 0 < singleDelayHopfFreq γ a := singleDelayHopfFreq_pos hγ.le ha
    have hprod_lt : lam.im * τ < Real.arccos (-γ / a) := by
      have h1 : lam.im * τ ≤ singleDelayHopfFreq γ a * τ :=
        mul_le_mul_of_nonneg_right him_le_wc hτ0
      have h2 : singleDelayHopfFreq γ a * τ <
          singleDelayHopfFreq γ a * singleDelayHopfDelay γ a :=
        mul_lt_mul_of_pos_left hτ hwc_pos
      have h3 : singleDelayHopfFreq γ a * singleDelayHopfDelay γ a = Real.arccos (-γ / a) := by
        rw [singleDelayHopfDelay_apply]
        exact mul_div_cancel₀ _ hwc_pos.ne'
      linarith
    have harc_mem : Real.arccos (-γ / a) ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨Real.arccos_nonneg _, (arccos_neg_div_mem_Ioo hγ ha).2.le⟩
    have hθ_mem : lam.im * τ ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg him_pos.le hτ0, hprod_lt.le.trans harc_mem.2⟩
    have hcos_gt : -γ / a < Real.cos (lam.im * τ) := by
      have hanti := Real.strictAntiOn_cos hθ_mem harc_mem hprod_lt
      have hu1 : -1 ≤ -γ / a := by rw [le_div_iff₀ ha0]; linarith
      have hu2 : -γ / a ≤ 1 := by rw [div_le_iff₀ ha0]; linarith
      rwa [Real.cos_arccos hu1 hu2] at hanti
    have hcos_neg : Real.cos (lam.im * τ) < 0 := by
      have hpos_sg : 0 < lam.re + γ := by linarith
      nlinarith [mul_pos ha0 hr_pos]
    have hr_cos : r * (-Real.cos (lam.im * τ)) ≤ -Real.cos (lam.im * τ) :=
      mul_le_of_le_one_left (by linarith) hr_le
    have hgam_le : γ ≤ a * (-Real.cos (lam.im * τ)) := by
      have h1 : γ ≤ a * (r * (-Real.cos (lam.im * τ))) := by linarith
      have h2 : a * (r * (-Real.cos (lam.im * τ))) ≤ a * (-Real.cos (lam.im * τ)) :=
        mul_le_mul_of_nonneg_left hr_cos ha0.le
      exact h1.trans h2
    have hcos_le : Real.cos (lam.im * τ) ≤ -γ / a := by
      rw [le_div_iff₀ ha0]
      linarith
    linarith

/-- When $0 < \gamma < a$, for every subcritical delay $0 \le \tau < \tau_c$, every complex root
$\lambda$ of the single-delay characteristic equation Eq. (2.3) lies strictly in the open
left half-plane $\mathrm{Re}(\lambda) < 0$ (`main.tex:137-141`). -/
theorem singleDelayEigenvalue_re_neg_of_lt_hopfDelay {γ a τ : ℝ} {lam : ℂ}
    (hγ : 0 < γ) (ha : γ < a) (hτ0 : 0 ≤ τ) (hτ : τ < singleDelayHopfDelay γ a)
    (heig : IsSingleDelayEigenvalue γ a τ lam) :
    lam.re < 0 := by
  rcases le_or_gt 0 lam.im with him | him
  · exact singleDelayEigenvalue_re_neg_of_lt_hopfDelay_im_nonneg hγ ha hτ0 hτ heig him
  · have heig_conj : IsSingleDelayEigenvalue γ a τ (star lam) :=
      isSingleDelayEigenvalue_conj.mpr heig
    have him_conj : 0 ≤ (star lam).im := by
      change 0 ≤ (starRingEnd ℂ lam).im
      rw [Complex.conj_im]
      linarith
    have hre_conj : (star lam).re < 0 :=
      singleDelayEigenvalue_re_neg_of_lt_hopfDelay_im_nonneg hγ ha hτ0 hτ heig_conj him_conj
    change (starRingEnd ℂ lam).re < 0 at hre_conj
    rwa [Complex.conj_re] at hre_conj

/-- When $0 < \gamma < a$, for **every** supercritical delay $\tau > \tau_c$, the single-delay
characteristic equation Eq. (2.3) admits a complex eigenvalue $\lambda$ with strictly
positive real part $\mathrm{Re}(\lambda) > 0$ (`main.tex:137-141, 169`). -/
theorem exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay {γ a τ : ℝ}
    (hγ : 0 < γ) (ha : γ < a) (hτ : singleDelayHopfDelay γ a < τ) :
    ∃ lam : ℂ, IsSingleDelayEigenvalue γ a τ lam ∧ 0 < lam.re := by
  have ha0 : 0 < a := hγ.trans ha
  have hwc_pos : 0 < singleDelayHopfFreq γ a := singleDelayHopfFreq_pos hγ.le ha
  have hτ_pos : 0 < τ := (singleDelayHopfDelay_pos hγ ha).trans hτ
  let g : ℝ → ℝ := fun σ ↦ a * Real.exp (-σ * τ) - (σ + γ)
  have hg_anti : StrictAnti g := by
    intro s₁ s₂ hs
    have hexp : Real.exp (-s₂ * τ) < Real.exp (-s₁ * τ) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hmul : a * Real.exp (-s₂ * τ) < a * Real.exp (-s₁ * τ) :=
      mul_lt_mul_of_pos_left hexp ha0
    dsimp [g]
    linarith
  have hg_cont : Continuous g :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))).sub
      (continuous_id.add continuous_const)
  have hg_zero : 0 < g 0 := by
    dsimp [g]
    simp [ha]
  have hg_right : g (a - γ) < 0 := by
    dsimp [g]
    have hneg : -(a - γ) * τ < 0 := by nlinarith
    have hexp_lt : Real.exp (-(a - γ) * τ) < 1 := Real.exp_lt_one_iff.mpr hneg
    have hmul : a * Real.exp (-(a - γ) * τ) < a * 1 := mul_lt_mul_of_pos_left hexp_lt ha0
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g (a - γ)) (g 0) := ⟨hg_right.le, hg_zero.le⟩
  obtain ⟨σMax, hσMax_mem, hσMax_eq⟩ :=
    intermediate_value_Icc' (sub_nonneg.mpr ha.le) hg_cont.continuousOn h0_mem
  have hσMax_pos : 0 < σMax := by
    refine lt_of_le_of_ne hσMax_mem.1 ?_
    intro h0
    rw [← h0] at hσMax_eq
    linarith
  have hσMax_id : a * Real.exp (-σMax * τ) = σMax + γ := by
    dsimp [g] at hσMax_eq
    linarith
  let h : ℝ → ℝ := fun σ ↦
    τ * Real.sqrt ((a * Real.exp (-σ * τ)) ^ 2 - (σ + γ) ^ 2) -
      Real.arccos (-(σ + γ) / (a * Real.exp (-σ * τ)))
  have hh_cont : ContinuousOn h (Set.Icc 0 σMax) := by
    have hExp : ContinuousOn (fun σ : ℝ ↦ a * Real.exp (-σ * τ)) (Set.Icc 0 σMax) :=
      continuousOn_const.mul
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
    have hlin : ContinuousOn (fun σ : ℝ ↦ σ + γ) (Set.Icc 0 σMax) :=
      (continuous_id.add continuous_const).continuousOn
    have hsqrt : ContinuousOn
        (fun σ : ℝ ↦ Real.sqrt ((a * Real.exp (-σ * τ)) ^ 2 - (σ + γ) ^ 2)) (Set.Icc 0 σMax) :=
      Real.continuous_sqrt.comp_continuousOn ((hExp.pow 2).sub (hlin.pow 2))
    have hdiv : ContinuousOn
        (fun σ : ℝ ↦ -(σ + γ) / (a * Real.exp (-σ * τ))) (Set.Icc 0 σMax) :=
      hlin.neg.div hExp fun σ _ ↦ (mul_pos ha0 (Real.exp_pos _)).ne'
    exact (continuousOn_const.mul hsqrt).sub (Real.continuous_arccos.comp_continuousOn hdiv)
  have hh_zero : 0 < h 0 := by
    dsimp [h]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, zero_add]
    rw [singleDelayHopfDelay_apply, div_lt_iff₀ hwc_pos] at hτ
    rw [singleDelayHopfFreq_apply] at hτ
    linarith
  have hh_right : h σMax < 0 := by
    dsimp [h]
    rw [hσMax_id, sub_self, Real.sqrt_zero, mul_zero, zero_sub]
    have hpos_sg : 0 < σMax + γ := by linarith
    have hdiv_neg1 : -(σMax + γ) / (σMax + γ) = -1 := by
      rw [neg_div, div_self hpos_sg.ne']
    rw [hdiv_neg1, Real.arccos_neg_one]
    linarith [Real.pi_pos]
  have h0_mem_h : (0 : ℝ) ∈ Set.Icc (h σMax) (h 0) := ⟨hh_right.le, hh_zero.le⟩
  obtain ⟨σ, hσ_mem, hσ_eq⟩ := intermediate_value_Icc' hσMax_pos.le hh_cont h0_mem_h
  have hσ_pos : 0 < σ := by
    refine lt_of_le_of_ne hσ_mem.1 ?_
    intro h0
    rw [← h0] at hσ_eq
    linarith
  have hσ_lt : σ < σMax := by
    refine lt_of_le_of_ne hσ_mem.2 ?_
    intro hEq
    rw [hEq] at hσ_eq
    linarith
  have hσ_ineq : σ + γ < a * Real.exp (-σ * τ) := by
    have hgt : g σMax < g σ := hg_anti hσ_lt
    dsimp [g] at hgt
    linarith [hσMax_id]
  let A : ℝ := a * Real.exp (-σ * τ)
  have hA_pos : 0 < A := mul_pos ha0 (Real.exp_pos _)
  have hsg_pos : 0 < σ + γ := by linarith
  let ω : ℝ := Real.sqrt (A ^ 2 - (σ + γ) ^ 2)
  have hω_pos : 0 < ω := by
    dsimp [ω]
    refine Real.sqrt_pos.mpr ?_
    have : (σ + γ) ^ 2 < A ^ 2 := by nlinarith
    linarith
  have hωτ : ω * τ = Real.arccos (-(σ + γ) / A) := by
    dsimp [h] at hσ_eq
    dsimp [ω, A]
    linarith
  have hu1 : -1 ≤ -(σ + γ) / A := by
    rw [le_div_iff₀ hA_pos]
    linarith
  have hu2 : -(σ + γ) / A ≤ 1 := by
    rw [div_le_iff₀ hA_pos]
    linarith
  have hcos : Real.cos (ω * τ) = -(σ + γ) / A := by
    rw [hωτ, Real.cos_arccos hu1 hu2]
  have hsin : Real.sin (ω * τ) = ω / A := by
    rw [hωτ, Real.sin_arccos]
    have hinside : 1 - (-(σ + γ) / A) ^ 2 = (A ^ 2 - (σ + γ) ^ 2) / A ^ 2 := by
      field_simp [hA_pos.ne']
    rw [hinside, Real.sqrt_div (by nlinarith), Real.sqrt_sq hA_pos.le]
  refine ⟨⟨σ, ω⟩, ?_, hσ_pos⟩
  rw [isSingleDelayEigenvalue_iff]
  have hexp_lam : Complex.exp (-⟨σ, ω⟩ * (τ : ℂ)) =
      (Real.exp (-σ * τ) * Real.cos (ω * τ) : ℝ) -
        Complex.I * (Real.exp (-σ * τ) * Real.sin (ω * τ) : ℝ) := by
    have harg : -⟨σ, ω⟩ * (τ : ℂ) =
        ((-σ * τ : ℝ) : ℂ) + ((-(ω * τ) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ext_iff]
      simp
    rw [harg, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp_lam, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
    Complex.neg_im, Complex.mul_im, one_mul, add_zero, zero_sub]
  have hAcos : A * Real.cos (ω * τ) = -(σ + γ) := by
    rw [hcos]
    exact mul_div_cancel₀ _ hA_pos.ne'
  have hAsin : A * Real.sin (ω * τ) = ω := by
    rw [hsin]
    exact mul_div_cancel₀ _ hA_pos.ne'
  dsimp [A] at hAcos hAsin
  constructor <;> linarith

/-- When $0 < \gamma < a$, there exists a supercritical delay $\tau > \tau_c$ such that the
single-delay characteristic equation Eq. (2.3) admits a complex eigenvalue $\lambda$ with
strictly positive real part $\mathrm{Re}(\lambda) > 0$ (`main.tex:137-141`). -/
theorem exists_supercritical_isSingleDelayEigenvalue_re_pos {γ a : ℝ}
    (hγ : 0 < γ) (ha : γ < a) :
    ∃ τ > singleDelayHopfDelay γ a, ∃ lam : ℂ,
      IsSingleDelayEigenvalue γ a τ lam ∧ 0 < lam.re :=
  ⟨singleDelayHopfDelay γ a + 1, by linarith,
    exists_isSingleDelayEigenvalue_re_pos_of_gt_hopfDelay hγ ha (by linarith)⟩

/-! ### Subsections 2.2 & 2.3: Stochastic Switching and Master Equations (Eq. (2.7),
Eq. (2.8), Eq. (2.9)) -/

/-- General autonomous delay differential equation
$\frac{\mathrm{d}y}{\mathrm{d}t} = G(y(t), y(t - \tau(t)))$ with a piecewise-deterministic
time-varying delay trajectory $\tau : \mathbb{R} \to \mathbb{R}$ (Eq. (2.7), `main.tex:148`):
the state $y$ is continuous across switching events and solves the DDE at every continuity point
of $\tau$ (i.e., between switching times). -/
def IsSwitchedDDESolution (G : ℝ → ℝ → ℝ) (τ y : ℝ → ℝ) : Prop :=
  Continuous y ∧ ∀ t : ℝ, ContinuousAt τ t → HasDerivAt y (G (y t) (y (t - τ t))) t

theorem isSwitchedDDESolution_def (G : ℝ → ℝ → ℝ) (τ y : ℝ → ℝ) :
    IsSwitchedDDESolution G τ y =
      (Continuous y ∧ ∀ t : ℝ, ContinuousAt τ t → HasDerivAt y (G (y t) (y (t - τ t))) t) := by
  rfl

theorem isSwitchedDDESolution_iff {G : ℝ → ℝ → ℝ} {τ y : ℝ → ℝ} :
    IsSwitchedDDESolution G τ y ↔
      Continuous y ∧ ∀ t : ℝ, ContinuousAt τ t → HasDerivAt y (G (y t) (y (t - τ t))) t := by
  rw [isSwitchedDDESolution_def]

/-- For a constant delay $\tau(t) \equiv \tau_0$, `IsSwitchedDDESolution` reduces to global
differentiability satisfying the fixed-delay DDE everywhere. -/
theorem isSwitchedDDESolution_const_iff (G : ℝ → ℝ → ℝ) (τ₀ : ℝ) (y : ℝ → ℝ) :
    IsSwitchedDDESolution G (fun _ ↦ τ₀) y ↔
      ∀ t : ℝ, HasDerivAt y (G (y t) (y (t - τ₀))) t := by
  rw [isSwitchedDDESolution_iff]
  constructor
  · intro ⟨_, h⟩ t
    exact h t continuousAt_const
  · intro h
    exact ⟨continuous_iff_continuousAt.mpr fun t ↦ (h t).continuousAt, fun t _ ↦ h t⟩

/-- At any right-constant jump time $t_0$ of $\tau$ (where $\tau$ is constant on
$[t_0, t_0 + \delta)$ for some $\delta > 0$), any continuous `IsSwitchedDDESolution` for continuous
$G$ automatically satisfies the right-hand derivative equation
$\frac{\mathrm{d}^+ y}{\mathrm{d}t}(t_0) = G(y(t_0), y(t_0 - \tau(t_0)))$ (`main.tex:148-154`). -/
theorem hasDerivWithinAt_Ici_of_isSwitchedDDESolution {G : ℝ → ℝ → ℝ} {τ y : ℝ → ℝ}
    (hsol : IsSwitchedDDESolution G τ y) (hG : Continuous (Function.uncurry G))
    {t₀ δ : ℝ} (hδ : 0 < δ) (hτ_const : ∀ t ∈ Set.Ico t₀ (t₀ + δ), τ t = τ t₀) :
    HasDerivWithinAt y (G (y t₀) (y (t₀ - τ t₀))) (Set.Ici t₀) t₀ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  set d : ℝ := G (y t₀) (y (t₀ - τ t₀))
  have hrhs_cont : ContinuousAt (fun s ↦ G (y s) (y (s - τ t₀))) t₀ := by
    have hpair : Continuous (fun s ↦ (y s, y (s - τ t₀))) :=
      hsol.1.prodMk (hsol.1.comp (continuous_id.sub continuous_const))
    exact (hG.comp hpair).continuousAt
  have hslope_tendsto : Filter.Tendsto (fun s ↦ G (y s) (y (s - τ t₀))) (𝓝[>] t₀) (𝓝 d) :=
    hrhs_cont.continuousWithinAt
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope_tendsto (ε / 2) (half_pos hε)
  refine ⟨min δ η, lt_min hδ hη_pos, ?_⟩
  intro t ht hdist
  have ht_gt : t₀ < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
  have ht_lt : t < t₀ + min δ η := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)] at hdist; linarith
  have hlt_δ : t < t₀ + δ := lt_of_lt_of_le ht_lt (by linarith [min_le_left δ η])
  have hlt_η : t < t₀ + η := lt_of_lt_of_le ht_lt (by linarith [min_le_right δ η])
  let g : ℝ → ℝ := fun u ↦ y u - d * u
  have hg_on : ∀ u ∈ Set.Ioo t₀ (t₀ + δ), HasDerivAt g (G (y u) (y (u - τ t₀)) - d) u := by
    intro u hu
    have hτ_cont : ContinuousAt τ u := by
      refine (continuousAt_const (y := τ t₀)).congr ?_
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hu] with v hv
      exact (hτ_const v ⟨hv.1.le, hv.2⟩).symm
    have hy_u := hsol.2 u hτ_cont
    rw [hτ_const u ⟨hu.1.le, hu.2⟩] at hy_u
    convert hy_u.sub ((hasDerivAt_id' u).const_mul d) using 1
    simp [mul_one]
  have hg_est : ∀ r ∈ Set.Ioo (0 : ℝ) (t - t₀),
      ‖g t - g (t₀ + r)‖ ≤ (ε / 2) * (t - (t₀ + r)) := by
    intro r ⟨hr0, hrt⟩
    have hg_diff : ∀ u ∈ Set.Icc (t₀ + r) t, DifferentiableAt ℝ g u :=
      fun u ⟨hu1, hu2⟩ ↦ (hg_on u ⟨by linarith, hu2.trans_lt hlt_δ⟩).differentiableAt
    have hg_bound : ∀ u ∈ Set.Icc (t₀ + r) t, ‖deriv g u‖ ≤ ε / 2 := by
      intro u ⟨hu1, hu2⟩
      rw [(hg_on u ⟨by linarith, hu2.trans_lt hlt_δ⟩).deriv]
      have hu_dist : dist u t₀ < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith
      exact (hη (show t₀ < u by linarith) hu_dist).le
    have hmvt := (convex_Icc (t₀ + r) t).norm_image_sub_le_of_norm_deriv_le hg_diff hg_bound
      (⟨le_rfl, by linarith⟩ : t₀ + r ∈ Set.Icc (t₀ + r) t)
      (⟨by linarith, le_rfl⟩ : t ∈ Set.Icc (t₀ + r) t)
    rwa [Real.norm_of_nonneg (by linarith : 0 ≤ t - (t₀ + r))] at hmvt
  have hlim_l : Filter.Tendsto (fun r : ℝ ↦ ‖g t - g (t₀ + r)‖) (𝓝[>] 0) (𝓝 ‖g t - g t₀‖) := by
    have hg_cont : Continuous g := hsol.1.sub (continuous_const.mul continuous_id)
    have h1 : Filter.Tendsto (fun r : ℝ ↦ t₀ + r) (𝓝[>] 0) (𝓝 (t₀ + 0)) :=
      (continuous_const.add continuous_id).continuousWithinAt
    rw [add_zero] at h1
    exact ((continuous_norm.comp (continuous_const.sub hg_cont)).tendsto t₀).comp h1
  have hlim_r : Filter.Tendsto (fun r : ℝ ↦ (ε / 2) * (t - (t₀ + r))) (𝓝[>] 0)
      (𝓝 ((ε / 2) * (t - t₀))) := by
    have hcont_r : Continuous (fun r : ℝ ↦ (ε / 2) * (t - (t₀ + r))) :=
      continuous_const.mul (continuous_const.sub (continuous_const.add continuous_id))
    simpa using (hcont_r.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle_lim : ‖g t - g t₀‖ ≤ (ε / 2) * (t - t₀) := by
    refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht_gt)] with r hr
    exact hg_est r hr
  have hslope_eq : slope y t₀ t - d = (g t - g t₀) / (t - t₀) := by
    dsimp [g, slope]; field_simp [(sub_pos.mpr ht_gt).ne']; ring
  rw [Real.dist_eq, hslope_eq, abs_div, abs_of_pos (sub_pos.mpr ht_gt),
    div_lt_iff₀ (sub_pos.mpr ht_gt)]
  have hnorm_eq : |g t - g t₀| = ‖g t - g t₀‖ := rfl
  nlinarith [sub_pos.mpr ht_gt]

/-- Right-hand side $\sum_{j \neq i} (\mathcal{W}_{j \to i} Q_j - \mathcal{W}_{i \to j} Q_i)$ of
the $N$-state continuous-time Markov chain master equation governing the delay distribution
(Eq. (2.8), `main.tex:152`). -/
def masterRHS {N : ℕ} (W : Fin N → Fin N → ℝ) (Q : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (W j i * Q j - W i j * Q i)

theorem masterRHS_def {N : ℕ} (W : Fin N → Fin N → ℝ) (Q : Fin N → ℝ) (i : Fin N) :
    masterRHS W Q i = ∑ j ∈ Finset.univ.erase i, (W j i * Q j - W i j * Q i) := by
  rfl

@[simp]
theorem masterRHS_apply {N : ℕ} (W : Fin N → Fin N → ℝ) (Q : Fin N → ℝ) (i : Fin N) :
    masterRHS W Q i = ∑ j ∈ Finset.univ.erase i, (W j i * Q j - W i j * Q i) := by
  rw [masterRHS_def]

/-- The master equation Eq. (2.8) can be written as a sum over all $j \in \mathrm{Fin}\,N$
because the $j = i$ summand $\mathcal{W}_{i \to i} Q_i - \mathcal{W}_{i \to i} Q_i$ vanishes. -/
theorem masterRHS_eq_sum_univ {N : ℕ} (W : Fin N → Fin N → ℝ) (Q : Fin N → ℝ) (i : Fin N) :
    masterRHS W Q i = ∑ j : Fin N, (W j i * Q j - W i j * Q i) := by
  rw [masterRHS_apply, ← Finset.add_sum_erase Finset.univ (fun j ↦ W j i * Q j - W i j * Q i)
    (Finset.mem_univ i)]
  ring

/-- The $N$-state master equation Eq. (2.8) conserves total probability:
$\sum_{i=1}^N \frac{\mathrm{d}Q}{\mathrm{d}t}(\tau_i, t) = 0$ (`main.tex:151-153, 169`). -/
theorem sum_masterRHS_eq_zero {N : ℕ} (W : Fin N → Fin N → ℝ) (Q : Fin N → ℝ) :
    ∑ i : Fin N, masterRHS W Q i = 0 := by
  simp_rw [masterRHS_eq_sum_univ, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j ↦ W j i * Q j)]
  exact sub_self _

/-- Predicate that a time-dependent state distribution
$Q : \mathbb{R} \to \mathrm{Fin}\,N \to \mathbb{R}$ solves the $N$-state master equation
Eq. (2.8) (`main.tex:152`). -/
def IsMasterSolution {N : ℕ} (W : Fin N → Fin N → ℝ) (Q : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ Q s i) (masterRHS W (Q t) i) t

theorem isMasterSolution_def {N : ℕ} (W : Fin N → Fin N → ℝ) (Q : ℝ → Fin N → ℝ) :
    IsMasterSolution W Q =
      (∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ Q s i) (masterRHS W (Q t) i) t) := by
  rfl

@[simp]
theorem isMasterSolution_iff {N : ℕ} {W : Fin N → Fin N → ℝ} {Q : ℝ → Fin N → ℝ} :
    IsMasterSolution W Q ↔
      ∀ t : ℝ, ∀ i : Fin N, HasDerivAt (fun s ↦ Q s i) (masterRHS W (Q t) i) t := by
  rw [isMasterSolution_def]

/-- For any solution $Q(t)$ of the master equation Eq. (2.8), the total probability
$\sum_{i=1}^N Q(\tau_i, t)$ has zero time derivative at every $t \in \mathbb{R}$
(`main.tex:152, 169`). -/
theorem hasDerivAt_sum_of_isMasterSolution {N : ℕ} {W : Fin N → Fin N → ℝ}
    {Q : ℝ → Fin N → ℝ} (hQ : IsMasterSolution W Q) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : Fin N, Q s i) 0 t := by
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
    (A := fun i s ↦ Q s i) (fun i _ ↦ hQ t i)
  have hfn : (∑ i ∈ (Finset.univ : Finset (Fin N)), fun s : ℝ ↦ Q s i) =
      fun s : ℝ ↦ ∑ i : Fin N, Q s i := by
    ext s
    simp
  rw [hfn, sum_masterRHS_eq_zero] at hsum
  exact hsum

/-- Transition propensity matrix $\mathcal{W}$ for the two-state Markov process
$\tau \in \{\tau_1, \tau_2\}$ with $\mathcal{W}_{1 \to 2} = \alpha$ and
$\mathcal{W}_{2 \to 1} = \beta$ (`main.tex:165`). -/
def twoStatePropensity (α β : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then α else if i = 1 ∧ j = 0 then β else 0

theorem twoStatePropensity_def (α β : ℝ) (i j : Fin 2) :
    twoStatePropensity α β i j =
      if i = 0 ∧ j = 1 then α else if i = 1 ∧ j = 0 then β else 0 := by
  rfl

@[simp]
theorem twoStatePropensity_zero_one (α β : ℝ) :
    twoStatePropensity α β 0 1 = α := by
  rw [twoStatePropensity_def]
  simp

@[simp]
theorem twoStatePropensity_one_zero (α β : ℝ) :
    twoStatePropensity α β 1 0 = β := by
  rw [twoStatePropensity_def]
  simp

@[simp]
theorem twoStatePropensity_zero_zero (α β : ℝ) :
    twoStatePropensity α β 0 0 = 0 := by
  rw [twoStatePropensity_def]
  simp

@[simp]
theorem twoStatePropensity_one_one (α β : ℝ) :
    twoStatePropensity α β 1 1 = 0 := by
  rw [twoStatePropensity_def]
  simp

/-- For the two-state Markov process, the first component of Eq. (2.8) evaluates to
$\beta Q(\tau_2, t) - \alpha Q(\tau_1, t)$ (Eq. (2.9), `main.tex:167`). -/
theorem masterRHS_twoState_zero (α β : ℝ) (Q : Fin 2 → ℝ) :
    masterRHS (twoStatePropensity α β) Q 0 = β * Q 1 - α * Q 0 := by
  rw [masterRHS_eq_sum_univ, Fin.sum_univ_two]
  simp only [twoStatePropensity_zero_zero, zero_mul, sub_self, twoStatePropensity_one_zero,
    twoStatePropensity_zero_one, zero_add]

/-- For the two-state Markov process, the second component of Eq. (2.8) evaluates to
$\alpha Q(\tau_1, t) - \beta Q(\tau_2, t)$ (`main.tex:167, 276`). -/
theorem masterRHS_twoState_one (α β : ℝ) (Q : Fin 2 → ℝ) :
    masterRHS (twoStatePropensity α β) Q 1 = α * Q 0 - β * Q 1 := by
  rw [masterRHS_eq_sum_univ, Fin.sum_univ_two]
  simp only [twoStatePropensity_zero_one, twoStatePropensity_one_zero, twoStatePropensity_one_one,
    zero_mul, sub_self, add_zero]

/-- When $Q(\tau_1, t) + Q(\tau_2, t) = 1$, the two-state master equation Eq. (2.9)
simplifies to $\frac{\mathrm{d}Q(\tau_1, t)}{\mathrm{d}t} = \beta - (\alpha + \beta) Q(\tau_1, t)$
(`main.tex:167-169`). -/
theorem masterRHS_twoState_eq_of_sum_eq_one (α β : ℝ) {Q : Fin 2 → ℝ}
    (hsum : Q 0 + Q 1 = 1) :
    masterRHS (twoStatePropensity α β) Q 0 = β - (α + β) * Q 0 := by
  rw [masterRHS_twoState_zero]
  have hQ1 : Q 1 = 1 - Q 0 := by linarith
  rw [hQ1]
  ring

/-- Non-degenerate joint-hypothesis witness for `IsMasterSolution (twoStatePropensity α β)`: for
all positive switching rates $\alpha, \beta > 0$, there exists a non-constant solution
$Q : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{R}$ satisfying total probability conservation
$Q(t, 0) + Q(t, 1) = 1$ for all $t \in \mathbb{R}$ and $Q(0) \neq Q(1)$ (`main.tex:167-169`). -/
theorem exists_isMasterSolution_twoState_nontrivial {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ Q : ℝ → Fin 2 → ℝ, IsMasterSolution (twoStatePropensity α β) Q ∧
      (∀ t, Q t 0 + Q t 1 = 1) ∧ Q 0 ≠ Q 1 := by
  have hsum_pos : 0 < α + β := add_pos hα hβ
  let Q : ℝ → Fin 2 → ℝ := fun t i ↦
    if i = 0 then β / (α + β) + Real.exp (-(α + β) * t)
    else α / (α + β) - Real.exp (-(α + β) * t)
  have hQ0 : ∀ t : ℝ, Q t 0 = β / (α + β) + Real.exp (-(α + β) * t) := fun t ↦ by
    dsimp [Q]
  have hQ1 : ∀ t : ℝ, Q t 1 = α / (α + β) - Real.exp (-(α + β) * t) := fun t ↦ by
    dsimp [Q]
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [isMasterSolution_iff]
    intro t i
    have hderiv_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(α + β) * s))
        (-(α + β) * Real.exp (-(α + β) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(α + β) * s) (-(α + β)) t := by
        simpa using (hasDerivAt_id' t).const_mul (-(α + β))
      simpa [mul_comm] using hlin.exp
    have hi : i = 0 ∨ i = 1 := by
      rcases i with ⟨_ | _ | _, hi⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hi with rfl | rfl
    · have hfn : (fun s : ℝ ↦ Q s 0) = fun s ↦ β / (α + β) + Real.exp (-(α + β) * s) :=
        funext hQ0
      have hrhs : masterRHS (twoStatePropensity α β) (Q t) 0 =
          -(α + β) * Real.exp (-(α + β) * t) := by
        rw [masterRHS_twoState_zero, hQ0, hQ1]
        field_simp [hsum_pos.ne']
        ring
      rw [hfn, hrhs]
      exact hderiv_exp.const_add (β / (α + β))
    · have hfn : (fun s : ℝ ↦ Q s 1) = fun s ↦ α / (α + β) - Real.exp (-(α + β) * s) :=
        funext hQ1
      have hrhs : masterRHS (twoStatePropensity α β) (Q t) 1 =
          -(-(α + β) * Real.exp (-(α + β) * t)) := by
        rw [masterRHS_twoState_one, hQ0, hQ1]
        field_simp [hsum_pos.ne']
        ring
      rw [hfn, hrhs]
      exact hderiv_exp.const_sub (α / (α + β))
  · intro t
    rw [hQ0, hQ1]
    field_simp [hsum_pos.ne']
    ring
  · intro hEq
    have h0 := congrFun hEq 0
    rw [hQ0, hQ0] at h0
    have hexp_lt : Real.exp (-(α + β) * 1) < Real.exp (-(α + β) * 0) :=
      Real.exp_lt_exp.mpr (by linarith)
    linarith

/-- Non-degenerate joint-hypothesis witness exhibiting a strictly positive steady state $y^* > 0$
that simultaneously solves the single-delay negative feedback equation Eq. (2.1)
(`IsDNFSolution`) and the switched delay equation Eq. (2.7) (`IsSwitchedDDESolution`) for
the Figure 1b / Figure 4 Hill parameters $I = 10$, $\gamma = 1$, $w = 9.5 = 19/2$, $\tau = 1$,
$K = 2$, and $n = 4$ (`main.tex:106, 110, 117, 148`). -/
theorem exists_isDNFSolution_and_switched_hillFunction :
    ∃ yStar : ℝ, 0 < yStar ∧
      IsDNFSolution 10 1 (19 / 2) 1 (hillFunction 2 4) (fun _ ↦ yStar) ∧
      IsSwitchedDDESolution (dnfDrift 10 1 (19 / 2) (hillFunction 2 4))
        (fun _ ↦ 1) (fun _ ↦ yStar) := by
  obtain ⟨yStar, ⟨hy0, heq⟩, _⟩ :=
    existsUnique_isDNFEquilibrium_hillFunction
      (I := 10) (γ := 1) (w := 19 / 2) (K := 2) (n := 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hy_pos : 0 < yStar := by
    refine lt_of_le_of_ne hy0 ?_
    intro hy
    rw [← hy, isDNFEquilibrium_iff, hillFunction_zero (by decide)] at heq
    norm_num at heq
  have hsol : IsDNFSolution 10 1 (19 / 2) 1 (hillFunction 2 4) (fun _ ↦ yStar) :=
    (isDNFSolution_const_iff_isDNFEquilibrium 10 1 (19 / 2) 1 (hillFunction 2 4) yStar).mpr heq
  exact ⟨yStar, hy_pos, hsol,
    (isSwitchedDDESolution_const_iff _ 1 _).mpr (isDNFSolution_iff.mp hsol)⟩

/-- Non-degenerate non-constant piecewise-deterministic witness for `IsSwitchedDDESolution`
(Eq. (2.7), `main.tex:146-154`): for the delay trajectory switching at $t = 0$ from
$\tau_1 = 2$ to $\tau_2 = 1$, the continuous non-constant trajectory $y(t) = \min(t, 0)$ solves
Eq. (2.7) for $G(u, v) = \min(1, \max(0, -1 - v))$ at every continuity point $t \neq 0$
and has a genuine corner ($\neg \mathrm{DifferentiableAt}\,\mathbb{R}\,y\,0$) at the jump time
$t = 0$. -/
theorem exists_isSwitchedDDESolution_piecewise_nontrivial :
    ∃ y : ℝ → ℝ,
      IsSwitchedDDESolution (fun _ v ↦ min 1 (max 0 (-1 - v)))
        (fun t ↦ if t < 0 then 2 else 1) y ∧
      y (-1) ≠ y 0 ∧ ¬ DifferentiableAt ℝ y 0 := by
  let G : ℝ → ℝ → ℝ := fun _ v ↦ min 1 (max 0 (-1 - v))
  let τ : ℝ → ℝ := fun t ↦ if t < 0 then 2 else 1
  let y : ℝ → ℝ := fun t ↦ min t 0
  have hcont : Continuous y := continuous_id.min continuous_const
  have hsol : IsSwitchedDDESolution G τ y := by
    refine ⟨hcont, fun t ht_cont ↦ ?_⟩
    have ht_ne : t ≠ 0 := by
      rintro rfl
      have hlim := ht_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0))
      have hev : ∀ s ∈ Set.Iio (0 : ℝ), τ s = 2 := fun s (hs : s < 0) ↦ by simp [τ, hs]
      have h2 : Filter.Tendsto τ (𝓝[<] (0 : ℝ)) (𝓝 2) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with s hs; exact (hev s hs).symm)
      have hcontr : (2 : ℝ) = 1 := tendsto_nhds_unique h2 (by simpa [τ] using hlim)
      norm_num at hcontr
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have hτt : τ t = 2 := by simp [τ, ht_neg]
      have hy_eq : y =ᶠ[𝓝 t] id := by
        filter_upwards [Iio_mem_nhds ht_neg] with s hs
        exact min_eq_left hs.le
      have hderiv := (hasDerivAt_id' t).congr_of_eventuallyEq hy_eq
      refine hderiv.congr_deriv ?_
      have hyt2 : y (t - τ t) = t - 2 := by
        rw [hτt]
        exact min_eq_left (by linarith)
      simp only [G, hyt2]
      have harg : -1 - (t - 2) = 1 - t := by ring
      rw [harg, max_eq_right (by linarith), min_eq_left (by linarith)]
    · have hτt : τ t = 1 := by simp [τ, ht_pos.le]
      have hy_eq : y =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        exact min_eq_right hs.le
      have hderiv := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hy_eq
      refine hderiv.congr_deriv ?_
      have hyt1 : -1 ≤ y (t - τ t) := by
        rw [hτt]
        dsimp [y]
        rcases le_total (t - 1) 0 with hle | hge
        · rw [min_eq_left hle]; linarith
        · rw [min_eq_right hge]; norm_num
      have hmax : max (0 : ℝ) (-1 - y (t - τ t)) = 0 := max_eq_left (by linarith)
      simp only [G, hmax, min_eq_right zero_le_one]
  have hne : y (-1) ≠ y 0 := by norm_num [y]
  have hnot_diff : ¬ DifferentiableAt ℝ y 0 := by
    intro hdiff
    have h0 := hdiff.hasDerivAt
    have hleft : HasDerivWithinAt y 1 (Set.Iic 0) 0 :=
      (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr
        (fun s hs ↦ min_eq_left hs) (min_eq_left le_rfl)
    have hright : HasDerivWithinAt y 0 (Set.Ici 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun s hs ↦ min_eq_right hs) (min_eq_right le_rfl)
    have h1 : derivWithin y (Set.Iic 0) 0 = 1 := hleft.derivWithin (uniqueDiffWithinAt_Iic 0)
    have h1' : derivWithin y (Set.Iic 0) 0 = deriv y 0 :=
      h0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)
    have h2 : derivWithin y (Set.Ici 0) 0 = 0 := hright.derivWithin (uniqueDiffWithinAt_Ici 0)
    have h2' : derivWithin y (Set.Ici 0) 0 = deriv y 0 :=
      h0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
    linarith
  exact ⟨y, hsol, hne, hnot_diff⟩

end Papers.arxiv_2302_04754

end
