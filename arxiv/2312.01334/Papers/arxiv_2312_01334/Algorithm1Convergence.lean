module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanshui Zhang, Hongxia Wang, "Optimization
   Methods Rooting in Optimal Control", arXiv:2312.01334v3, https://arxiv.org/abs/2312.01334v3.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01334.FixedGainConvergence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Varying-Step Convergence Analysis for Algorithm 1

This module formalizes Theorem 2 (Eqs. (27)–(28)) and Remark 8 from Section 3 of Zhang and Wang
(`arXiv:2312.01334v3`), analyzing the varying-step Algorithm 1 recursion
$x_{k+1} = x_k - \bar g_k(x_k)$ ($k = 0, \dots, N$).

## Main declarations

* `alg1StepRate`: stage contraction rate $\psi'_i(x_*) = (R / (R + f^{(2)}(x_*)))^{N - i + 1}$
  (Eq. (28)).
* `alg1StepRate_strictMono`: monotonicity $\psi'_i(x_*) < \psi'_j(x_*) < 1$ for $i < j \le N$
  (Remark 8).
* `prod_alg1StepRate`: triangular cumulative product
  $\prod_{i=0}^k \psi'_i(x_*) = (R / (R + f^{(2)}(x_*)))^{(k+1)(2N - k + 2)/2}$.
* `alg1Iter_error_bound_of_deriv_dom`: exact non-asymptotic inequality Eq. (27) when
  $|\psi'_i(\xi)| \le \psi'_i(x_*)$ on $[x_* - |x_0 - x_*|, x_* + |x_0 - x_*|]$.
* `alg1Iter_quadratic_exact_bound`: unconditional global exactness of Eq. (27) for
  strongly convex quadratic objectives.
* `alg1Iter_asymptotic_error_bound` / `tendsto_alg1Iter_error_ratio`: unconditional asymptotic
  version of Theorem 2 and exact ratio limit as $x_0 \to x_*$.

## Source correspondence

* `main.tex:493-520` (Theorem 2, Eqs. (27)–(28), and Remark 8):
  varying-step contraction factors and cumulative error bounds.

## Formalization notes

* In Theorem 2 (`main.tex:500-509`, Eq. (27)), the non-asymptotic inequality
  $|x_{k+1} - x_*| \le |\psi'_k(x_*)(x_k - x_*)|$ omits the $O(|x_k - x_*|^2)$ Taylor
  remainder when $|\psi'_k|$ is not maximized at $x_*$. Both the derivative-dominated exact
  bound (`alg1Iter_error_bound_of_deriv_dom`) and the unconditional asymptotic bound
  (`alg1Iter_asymptotic_error_bound`, `tendsto_alg1Iter_error_ratio`) are formalized here; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_01334

open scoped Topology
open Filter

/-- Stage contraction factor $\psi'_i(x_*) = (R / (R + f^{(2)}(x_*)))^{N - i + 1}$ (Eq. (28))
of Algorithm 1 in Theorem 2. -/
noncomputable def alg1StepRate (f : ℝ → ℝ) (R : ℝ) (N i : ℕ) (xStar : ℝ) : ℝ :=
  (R / (R + deriv (deriv f) xStar)) ^ (N - i + 1)

lemma alg1StepRate_def (f : ℝ → ℝ) (R : ℝ) (N i : ℕ) (xStar : ℝ) :
    alg1StepRate f R N i xStar = (R / (R + deriv (deriv f) xStar)) ^ (N - i + 1) :=
  rfl

/-- Remark 8 (`main.tex:514-516`): for $0 < R$ and $f^{(2)}(x_*) > 0$, earlier stages $i < j \le N$
have strictly smaller contraction factors $\psi'_i(x_*) < \psi'_j(x_*) < 1$ (corresponding to
larger effective step sizes $\bar g_i$). -/
theorem alg1StepRate_strictMono {f : ℝ → ℝ} {xStar : ℝ}
    (hpos : 0 < deriv (deriv f) xStar) {R : ℝ} (hR : 0 < R)
    {N i j : ℕ} (hij : i < j) (hjN : j ≤ N) :
    alg1StepRate f R N i xStar < alg1StepRate f R N j xStar ∧
      alg1StepRate f R N j xStar < 1 := by
  simp only [alg1StepRate_def]
  have hden : 0 < R + deriv (deriv f) xStar := add_pos hR hpos
  have hr_pos : 0 < R / (R + deriv (deriv f) xStar) := div_pos hR hden
  have hr_lt : R / (R + deriv (deriv f) xStar) < 1 := (div_lt_one hden).mpr (by linarith)
  exact ⟨pow_lt_pow_right_of_lt_one₀ hr_pos hr_lt (by omega),
    pow_lt_one₀ hr_pos.le hr_lt (by omega)⟩

/-- Cumulative product of Algorithm 1 stage contraction factors:
$\prod_{i=0}^k \psi'_i(x_*) = (R / (R + f^{(2)}(x_*)))^{(k+1)(2N - k + 2)/2}$ for $k \le N$. -/
theorem prod_alg1StepRate (f : ℝ → ℝ) (R : ℝ) {N k : ℕ} (hk : k ≤ N) (xStar : ℝ) :
    ∏ i ∈ Finset.range (k + 1), alg1StepRate f R N i xStar =
      (R / (R + deriv (deriv f) xStar)) ^ ((k + 1) * (2 * N - k + 2) / 2) := by
  induction k with
  | zero =>
    simp [alg1StepRate_def]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (by omega), alg1StepRate_def, ← pow_add]
    congr 1
    set m := N - (k + 1)
    have hsub1 : 2 * N - k = 2 * m + k + 2 := by omega
    have hsub2 : 2 * N - (k + 1) = 2 * m + k + 1 := by omega
    rw [hsub1, hsub2]
    have hlin : (k + 1) * (2 * m + k + 2 + 2) + 2 * (m + 1) =
        (k + 1 + 1) * (2 * m + k + 1 + 2) := by ring
    omega

private lemma abs_sub_le_of_abs_deriv_le {g : ℝ → ℝ} {a b C : ℝ}
    (hdiff : Differentiable ℝ g)
    (hdom : ∀ ξ ∈ Set.uIcc a b, |deriv g ξ| ≤ C) :
    |g b - g a| ≤ C * |b - a| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hab hdiff.continuous.continuousOn
      hdiff.differentiableOn
    have hc_mem : c ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le]
      exact Set.Ioo_subset_Icc_self hc
    have hderiv := hdom c hc_mem
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)] at hderiv
    rwa [abs_of_pos (sub_pos.mpr hab)]
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hba hdiff.continuous.continuousOn
      hdiff.differentiableOn
    have hc_mem : c ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_ge hba.le]
      exact Set.Ioo_subset_Icc_self hc
    have hderiv := hdom c hc_mem
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr hba), div_le_iff₀ (sub_pos.mpr hba),
      abs_sub_comm (g a) (g b)] at hderiv
    calc
      |g b - g a| ≤ C * (a - b) := hderiv
      _ = C * |b - a| := by
        congr 1
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hba)]

/-- Theorem 2 (`main.tex:500-509`, Eq. (27)): when $|\psi'_i(\xi)| \le \psi'_i(x_*)$ on
$[x_* - |x_0 - x_*|, x_* + |x_0 - x_*|]$, the Algorithm 1 iterates satisfy the exact chain of
inequalities
$|x_{k+1} - x_*| \le |\psi'_k(x_*)(x_k - x_*)| \le |\prod_{i=0}^k \psi'_i(x_*)(x_0 - x_*)|$. -/
theorem alg1Iter_error_bound_of_deriv_dom {f : ℝ → ℝ} {xStar x₀ : ℝ}
    (hcrit : deriv f xStar = 0)
    (hpos : 0 < deriv (deriv f) xStar)
    {R : ℝ} (hR : 0 < R) {N : ℕ}
    (hdiff : ∀ i ≤ N, Differentiable ℝ (alg1Step f R N i))
    (hdom : ∀ i ≤ N, ∀ ξ ∈ Set.Icc (xStar - |x₀ - xStar|) (xStar + |x₀ - xStar|),
      |deriv (alg1Step f R N i) ξ| ≤ alg1StepRate f R N i xStar)
    {k : ℕ} (hk : k ≤ N) :
    |alg1Iter f R N x₀ (k + 1) - xStar| ≤
      |alg1StepRate f R N k xStar * (alg1Iter f R N x₀ k - xStar)| ∧
    |alg1StepRate f R N k xStar * (alg1Iter f R N x₀ k - xStar)| ≤
      |(∏ i ∈ Finset.range (k + 1), alg1StepRate f R N i xStar) * (x₀ - xStar)| := by
  have hrate_nonneg : ∀ i : ℕ, 0 ≤ alg1StepRate f R N i xStar := fun i ↦ by
    rw [alg1StepRate_def]
    exact pow_nonneg (div_pos hR (add_pos hR hpos)).le _
  have hfix : ∀ i : ℕ, alg1Step f R N i xStar = xStar := fun i ↦ by
    simp [alg1Step_def, explicitGain_eq_zero_of_deriv_zero hcrit]
  have huIcc_sub : ∀ z : ℝ, |z - xStar| ≤ |x₀ - xStar| →
      Set.uIcc xStar z ⊆ Set.Icc (xStar - |x₀ - xStar|) (xStar + |x₀ - xStar|) := by
    intro z hz ξ hξ
    obtain ⟨hlo, hhi⟩ := abs_le.mp hz
    rw [Set.mem_uIcc] at hξ
    rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [abs_nonneg (x₀ - xStar)], by linarith⟩
    · exact ⟨by linarith, by linarith [abs_nonneg (x₀ - xStar)]⟩
  have hstep_and_dist : ∀ m ≤ N,
      |alg1Iter f R N x₀ m - xStar| ≤ |x₀ - xStar| ∧
      |alg1Iter f R N x₀ (m + 1) - xStar| ≤
        alg1StepRate f R N m xStar * |alg1Iter f R N x₀ m - xStar| := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨by simp, ?_⟩
      rw [alg1Iter_succ, alg1Iter_zero]
      have hmv := abs_sub_le_of_abs_deriv_le (hdiff 0 (Nat.zero_le N))
        fun ξ hξ ↦ hdom 0 (Nat.zero_le N) ξ (huIcc_sub x₀ le_rfl hξ)
      simpa [hfix 0] using hmv
    | succ m ih =>
      obtain ⟨hdist_m, hbound_m⟩ := ih (by omega)
      have hrate_le1 : alg1StepRate f R N m xStar ≤ 1 := by
        rw [alg1StepRate_def]
        exact pow_le_one₀ (div_pos hR (add_pos hR hpos)).le
          ((div_le_one (add_pos hR hpos)).mpr (by linarith))
      have hdist_succ : |alg1Iter f R N x₀ (m + 1) - xStar| ≤ |x₀ - xStar| := by
        calc
          |alg1Iter f R N x₀ (m + 1) - xStar|
            ≤ alg1StepRate f R N m xStar * |alg1Iter f R N x₀ m - xStar| := hbound_m
          _ ≤ 1 * |alg1Iter f R N x₀ m - xStar| :=
              mul_le_mul_of_nonneg_right hrate_le1 (abs_nonneg _)
          _ = |alg1Iter f R N x₀ m - xStar| := one_mul _
          _ ≤ |x₀ - xStar| := hdist_m
      refine ⟨hdist_succ, ?_⟩
      rw [alg1Iter_succ]
      have hmv := abs_sub_le_of_abs_deriv_le (hdiff (m + 1) hm)
        fun ξ hξ ↦ hdom (m + 1) hm ξ (huIcc_sub _ hdist_succ hξ)
      simpa [hfix (m + 1)] using hmv
  have hcum : ∀ m ≤ N,
      |alg1Iter f R N x₀ m - xStar| ≤
        (∏ i ∈ Finset.range m, alg1StepRate f R N i xStar) * |x₀ - xStar| := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        |alg1Iter f R N x₀ (m + 1) - xStar|
          ≤ alg1StepRate f R N m xStar * |alg1Iter f R N x₀ m - xStar| :=
              (hstep_and_dist m (by omega)).2
        _ ≤ alg1StepRate f R N m xStar *
              ((∏ i ∈ Finset.range m, alg1StepRate f R N i xStar) * |x₀ - xStar|) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (hrate_nonneg m)
        _ = (∏ i ∈ Finset.range (m + 1), alg1StepRate f R N i xStar) * |x₀ - xStar| := by
              rw [Finset.prod_range_succ]
              ring
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (hrate_nonneg k)]
    exact (hstep_and_dist k hk).2
  · rw [abs_mul, abs_of_nonneg (hrate_nonneg k), abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hrate_nonneg i), Finset.prod_range_succ]
    calc
      alg1StepRate f R N k xStar * |alg1Iter f R N x₀ k - xStar|
        ≤ alg1StepRate f R N k xStar *
            ((∏ i ∈ Finset.range k, alg1StepRate f R N i xStar) * |x₀ - xStar|) :=
            mul_le_mul_of_nonneg_left (hcum k hk) (hrate_nonneg k)
      _ = (∏ i ∈ Finset.range k, alg1StepRate f R N i xStar) *
            alg1StepRate f R N k xStar *
            |x₀ - xStar| := by ring

/-- Exact non-asymptotic Theorem 2 bound (Eq. (27)) holds globally for every quadratic
objective $f(x) = \frac{1}{2} a (x - x_*)^2 + c$ ($a > 0$) and every initial guess
$x_0 \in \mathbb{R}$. -/
theorem alg1Iter_quadratic_exact_bound {a c xStar R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (N : ℕ) (x₀ : ℝ) {k : ℕ} (hk : k ≤ N) :
    let f : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * a * (x - xStar) ^ 2 + c
    |alg1Iter f R N x₀ (k + 1) - xStar| ≤
      |alg1StepRate f R N k xStar * (alg1Iter f R N x₀ k - xStar)| ∧
    |alg1StepRate f R N k xStar * (alg1Iter f R N x₀ k - xStar)| ≤
      |(∏ i ∈ Finset.range (k + 1), alg1StepRate f R N i xStar) * (x₀ - xStar)| := by
  intro f
  have hf_d1 : ∀ x, deriv f x = a * (x - xStar) := by
    intro x
    have hd : HasDerivAt f (a * (x - xStar)) x := by
      have h1 := ((hasDerivAt_id x).sub_const xStar).pow 2
      change HasDerivAt (fun y ↦ (1 / 2 : ℝ) * a * ((fun z ↦ id z - xStar) ^ 2) y + c)
        (a * (x - xStar)) x
      convert ((h1.const_mul ((1 / 2 : ℝ) * a)).add_const c) using 1
      simp only [id_eq, Nat.cast_ofNat]
      ring
    exact hd.deriv
  have hf_d2 : ∀ x, deriv (deriv f) x = a := by
    intro x
    have heq : deriv f = fun y ↦ a * (y - xStar) := funext hf_d1
    rw [heq]
    have hd : HasDerivAt (fun y ↦ a * (y - xStar)) a x := by
      simpa using ((hasDerivAt_id x).sub_const xStar).const_mul a
    exact hd.deriv
  have hcrit : deriv f xStar = 0 := by simp [hf_d1]
  have hpos : 0 < deriv (deriv f) xStar := by simpa [hf_d2] using ha
  have hden : R + a ≠ 0 := (add_pos hR ha).ne'
  have hpsi_lin : ∀ i ≤ N, ∀ x, alg1Step f R N i x =
      xStar + alg1StepRate f R N i xStar * (x - xStar) := by
    intro i _ x
    rw [alg1Step_def, explicitGain_eq_closed_form f R N i (by simpa [hf_d2] using ha.ne')
      (by simpa [hf_d2] using hden), alg1StepRate_def]
    simp only [hf_d1, hf_d2]
    field_simp [ha.ne']
    ring
  refine alg1Iter_error_bound_of_deriv_dom hcrit hpos hR ?_ ?_ hk
  · intro i hi x
    rw [funext (hpsi_lin i hi)]
    exact (((hasDerivAt_id x).sub_const xStar).const_mul (alg1StepRate f R N i xStar)).const_add
      xStar |>.differentiableAt
  · intro i hi ξ _
    have hd_const : deriv (alg1Step f R N i) ξ = alg1StepRate f R N i xStar := by
      rw [funext (hpsi_lin i hi)]
      have hd := (((hasDerivAt_id ξ).sub_const xStar).const_mul
        (alg1StepRate f R N i xStar)).const_add xStar |>.deriv
      simpa only [id_eq, mul_one] using hd
    rw [hd_const, abs_of_nonneg]
    rw [alg1StepRate_def]
    exact pow_nonneg (div_pos hR (add_pos hR hpos)).le _

/-- Asymptotic form of Theorem 2 for general twice-differentiable functions
around a non-degenerate critical point: for every $\varepsilon > 0$ and every initial point $x_0$
sufficiently close to $x_*$,
$|x_{k+1} - x_*| \le (\psi'_k(x_*) + \varepsilon)|x_k - x_*| \le
(\prod_{i=0}^k (\psi'_i(x_*) + \varepsilon))|x_0 - x_*|$. -/
theorem alg1Iter_asymptotic_error_bound {f : ℝ → ℝ} {xStar : ℝ}
    (hf1 : DifferentiableAt ℝ (deriv f) xStar)
    (hf2 : DifferentiableAt ℝ (deriv (deriv f)) xStar)
    (hcrit : deriv f xStar = 0)
    (hpos : 0 < deriv (deriv f) xStar)
    {R : ℝ} (hR : 0 < R) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - xStar| < δ → ∀ k ≤ N,
      |alg1Iter f R N x₀ (k + 1) - xStar| ≤
        (alg1StepRate f R N k xStar + ε) * |alg1Iter f R N x₀ k - xStar| ∧
      |alg1Iter f R N x₀ (k + 1) - xStar| ≤
        (∏ i ∈ Finset.range (k + 1), (alg1StepRate f R N i xStar + ε)) * |x₀ - xStar| := by
  have hden : R + deriv (deriv f) xStar ≠ 0 := (add_pos hR hpos).ne'
  have hrate_nonneg : ∀ i : ℕ, 0 ≤ alg1StepRate f R N i xStar := fun i ↦ by
    rw [alg1StepRate_def]
    exact pow_nonneg (div_pos hR (add_pos hR hpos)).le _
  have hfix : ∀ i : ℕ, alg1Step f R N i xStar = xStar := fun i ↦ by
    simp [alg1Step_def, explicitGain_eq_zero_of_deriv_zero hcrit]
  have hstage_nhds : ∀ i ≤ N,
      ∃ δᵢ > 0, ∀ x : ℝ, |x - xStar| < δᵢ →
        |alg1Step f R N i x - xStar| ≤ (alg1StepRate f R N i xStar + ε) * |x - xStar| := by
    intro i _
    have hd := hasDerivAt_alg1Step_at_crit hf1 hf2 hcrit hden N i
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    rcases Metric.tendsto_nhdsWithin_nhds.mp hsl ε hε with ⟨δᵢ, hδᵢ_pos, hδᵢ⟩
    refine ⟨δᵢ, hδᵢ_pos, fun x hx ↦ ?_⟩
    by_cases hxeq : x = xStar
    · subst hxeq
      simp [hfix i]
    · have hdist : dist x xStar < δᵢ := by rwa [Real.dist_eq]
      have hsl' := hδᵢ hxeq hdist
      rw [Real.dist_eq, slope_def_field, hfix i] at hsl'
      have hab := abs_lt.mp hsl'
      have hdiv_abs : |(alg1Step f R N i x - xStar) / (x - xStar)| ≤
          alg1StepRate f R N i xStar + ε := by
        dsimp only [alg1StepRate] at *
        rw [abs_le]
        constructor <;> linarith [hrate_nonneg i]
      rw [abs_div] at hdiv_abs
      rwa [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxeq))] at hdiv_abs
  choose δf hδf_pos hδf_bound using hstage_nhds
  set M := ∏ i ∈ Finset.range (N + 1), max (1 : ℝ) (alg1StepRate f R N i xStar + ε)
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    induction N + 1 with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact one_le_mul_of_one_le_of_one_le ih (le_max_left _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  let s := (Finset.range (N + 1)).attach
  have hs_ne : s.Nonempty :=
    ⟨⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩, Finset.mem_attach _ _⟩
  let δ₀ : ℝ := s.inf' hs_ne fun x ↦ δf x.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2))
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro x _
    exact hδf_pos x.1 _
  have hδ₀_le : ∀ (i : ℕ) (hi : i ≤ N), δ₀ ≤ δf i hi := by
    intro i hi
    have hmem : (⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩ :
        {x // x ∈ Finset.range (N + 1)}) ∈ s := Finset.mem_attach _ _
    exact Finset.inf'_le
      (fun x : {x // x ∈ Finset.range (N + 1)} ↦
        δf x.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp x.2))) hmem
  refine ⟨δ₀ / M, div_pos hδ₀_pos hM_pos, fun x₀ hx₀ ↦ ?_⟩
  have hboth : ∀ k ≤ N,
      |alg1Iter f R N x₀ k - xStar| ≤
        (∏ i ∈ Finset.range k, (alg1StepRate f R N i xStar + ε)) * |x₀ - xStar| ∧
      |alg1Iter f R N x₀ (k + 1) - xStar| ≤
        (alg1StepRate f R N k xStar + ε) * |alg1Iter f R N x₀ k - xStar| := by
    intro k hk
    induction k with
    | zero =>
      have hx₀_lt : |x₀ - xStar| < δf 0 (Nat.zero_le N) := by
        have hle1 : δ₀ ≤ δf 0 (Nat.zero_le N) := hδ₀_le 0 (Nat.zero_le N)
        have hle2 : δ₀ / M ≤ δ₀ := div_le_self hδ₀_pos.le hM_ge1
        linarith
      refine ⟨by simp, ?_⟩
      rw [alg1Iter_succ, alg1Iter_zero]
      exact hδf_bound 0 (Nat.zero_le N) x₀ hx₀_lt
    | succ k ih =>
      obtain ⟨hcum_k, hstep_k⟩ := ih (by omega)
      have hcum_succ : |alg1Iter f R N x₀ (k + 1) - xStar| ≤
          (∏ i ∈ Finset.range (k + 1), (alg1StepRate f R N i xStar + ε)) * |x₀ - xStar| := by
        calc
          |alg1Iter f R N x₀ (k + 1) - xStar|
            ≤ (alg1StepRate f R N k xStar + ε) * |alg1Iter f R N x₀ k - xStar| := hstep_k
          _ ≤ (alg1StepRate f R N k xStar + ε) *
                ((∏ i ∈ Finset.range k, (alg1StepRate f R N i xStar + ε)) * |x₀ - xStar|) :=
              mul_le_mul_of_nonneg_left hcum_k (by linarith [hrate_nonneg k])
          _ = (∏ i ∈ Finset.range (k + 1), (alg1StepRate f R N i xStar + ε)) * |x₀ - xStar| := by
              rw [Finset.prod_range_succ]
              ring
      have hprod_le_M :
          ∏ i ∈ Finset.range (k + 1), (alg1StepRate f R N i xStar + ε) ≤ M := by
        have hle_max : ∀ m : ℕ,
            ∏ i ∈ Finset.range m, (alg1StepRate f R N i xStar + ε) ≤
              ∏ i ∈ Finset.range m, max (1 : ℝ) (alg1StepRate f R N i xStar + ε) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.prod_range_succ, Finset.prod_range_succ]
            have hnonneg : 0 ≤ ∏ i ∈ Finset.range m, (alg1StepRate f R N i xStar + ε) :=
              Finset.prod_nonneg fun i _ ↦ by linarith [hrate_nonneg i]
            exact mul_le_mul ihm (le_max_right _ _) (by linarith [hrate_nonneg m])
              (Finset.prod_nonneg fun i _ ↦ le_trans zero_le_one (le_max_left _ _))
        have hmono_max : ∀ a b : ℕ, a ≤ b →
            ∏ i ∈ Finset.range a, max (1 : ℝ) (alg1StepRate f R N i xStar + ε) ≤
              ∏ i ∈ Finset.range b, max (1 : ℝ) (alg1StepRate f R N i xStar + ε) := by
          intro a b hab
          induction hab with
          | refl => exact le_rfl
          | @step b hab ihb =>
            rw [Finset.prod_range_succ]
            calc
              ∏ i ∈ Finset.range a, max (1 : ℝ) (alg1StepRate f R N i xStar + ε)
                ≤ (∏ i ∈ Finset.range b, max (1 : ℝ) (alg1StepRate f R N i xStar + ε)) * 1 := by
                    simpa using ihb
              _ ≤ (∏ i ∈ Finset.range b, max (1 : ℝ) (alg1StepRate f R N i xStar + ε)) *
                    max (1 : ℝ) (alg1StepRate f R N b xStar + ε) :=
                    mul_le_mul_of_nonneg_left (le_max_left _ _)
                      (Finset.prod_nonneg fun i _ ↦ le_trans zero_le_one (le_max_left _ _))
        exact le_trans (hle_max (k + 1)) (hmono_max (k + 1) (N + 1) (by omega))
      have hxk_lt : |alg1Iter f R N x₀ (k + 1) - xStar| < δf (k + 1) hk := by
        have hle1 : δ₀ ≤ δf (k + 1) hk := hδ₀_le (k + 1) hk
        calc
          |alg1Iter f R N x₀ (k + 1) - xStar|
            ≤ (∏ i ∈ Finset.range (k + 1), (alg1StepRate f R N i xStar + ε)) * |x₀ - xStar| :=
              hcum_succ
          _ ≤ M * |x₀ - xStar| := mul_le_mul_of_nonneg_right hprod_le_M (abs_nonneg _)
          _ < M * (δ₀ / M) := mul_lt_mul_of_pos_left hx₀ hM_pos
          _ = δ₀ := mul_div_cancel₀ _ hM_pos.ne'
          _ ≤ δf (k + 1) hk := hle1
      refine ⟨hcum_succ, ?_⟩
      rw [alg1Iter_succ]
      exact hδf_bound (k + 1) hk (alg1Iter f R N x₀ (k + 1)) hxk_lt
  intro k hk
  obtain ⟨hcum_k, hstep_k⟩ := hboth k hk
  refine ⟨hstep_k, ?_⟩
  calc
    |alg1Iter f R N x₀ (k + 1) - xStar|
      ≤ (alg1StepRate f R N k xStar + ε) * |alg1Iter f R N x₀ k - xStar| := hstep_k
    _ ≤ (alg1StepRate f R N k xStar + ε) *
          ((∏ i ∈ Finset.range k, (alg1StepRate f R N i xStar + ε)) * |x₀ - xStar|) :=
        mul_le_mul_of_nonneg_left hcum_k (by linarith [hrate_nonneg k])
    _ = (∏ i ∈ Finset.range (k + 1), (alg1StepRate f R N i xStar + ε)) * |x₀ - xStar| := by
        rw [Finset.prod_range_succ]
        ring

/-- Exact small-error asymptotic ratio for Algorithm 1 (Theorem 2): as $x_0 \to x_*$,
$|x_{k+1} - x_*| / |x_0 - x_*| \to \prod_{i=0}^k \psi'_i(x_*) =
(R / (R + f^{(2)}(x_*)))^{(k+1)(2N - k + 2)/2}$. -/
theorem tendsto_alg1Iter_error_ratio {f : ℝ → ℝ} {xStar : ℝ}
    (hf1 : DifferentiableAt ℝ (deriv f) xStar)
    (hf2 : DifferentiableAt ℝ (deriv (deriv f)) xStar)
    (hcrit : deriv f xStar = 0)
    (hpos : 0 < deriv (deriv f) xStar)
    {R : ℝ} (hR : 0 < R) {N k : ℕ} (hk : k ≤ N) :
    Tendsto (fun x₀ ↦ |alg1Iter f R N x₀ (k + 1) - xStar| / |x₀ - xStar|)
      (𝓝[≠] xStar)
      (𝓝 ((R / (R + deriv (deriv f) xStar)) ^ ((k + 1) * (2 * N - k + 2) / 2))) := by
  rw [← prod_alg1StepRate f R hk xStar]
  have hden : R + deriv (deriv f) xStar ≠ 0 := (add_pos hR hpos).ne'
  have hfix : ∀ i : ℕ, alg1Step f R N i xStar = xStar := fun i ↦ by
    simp [alg1Step_def, explicitGain_eq_zero_of_deriv_zero hcrit]
  have hiter_fix : ∀ m : ℕ, alg1Iter f R N xStar m = xStar := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [ih, hfix m]
  have hderiv_iter : ∀ m ≤ N,
      HasDerivAt (fun x₀ ↦ alg1Iter f R N x₀ (m + 1))
        (∏ i ∈ Finset.range (m + 1), alg1StepRate f R N i xStar) xStar := by
    intro m hm
    induction m with
    | zero =>
      have h0 := hasDerivAt_alg1Step_at_crit hf1 hf2 hcrit hden N 0
      simpa [alg1StepRate_def] using h0
    | succ m ih =>
      have hm' : m ≤ N := by omega
      have hstep := hasDerivAt_alg1Step_at_crit hf1 hf2 hcrit hden N (m + 1)
      have hcomp := hstep.comp_of_eq xStar (ih hm') (hiter_fix (m + 1)).symm
      convert hcomp using 1
      · ext x₀
        simp [alg1Iter_succ]
      · rw [Finset.prod_range_succ, mul_comm, alg1StepRate_def]
  have hsl := (hasDerivAt_iff_tendsto_slope.mp (hderiv_iter k hk)).norm
  have hrate_nonneg : 0 ≤ ∏ i ∈ Finset.range (k + 1), alg1StepRate f R N i xStar := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    rw [alg1StepRate_def]
    exact pow_nonneg (div_pos hR (add_pos hR hpos)).le _
  rw [Real.norm_eq_abs, abs_of_nonneg hrate_nonneg] at hsl
  simp only [Real.norm_eq_abs, slope_def_field, hiter_fix (k + 1), abs_div] at hsl
  exact hsl

end Papers.arxiv_2312_01334

end
