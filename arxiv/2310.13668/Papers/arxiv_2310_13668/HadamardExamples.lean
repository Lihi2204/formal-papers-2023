module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.Transformations
public import Papers.arxiv_2310_13668.GeneralMetric
public import Papers.arxiv_2310_13668.HadamardMeans
public import Papers.arxiv_2310_13668.HadamardVariance
import Papers.arxiv_2310_13668.TransformationExamples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symmetric $\pm 1$ Example and Power-Transform Comparison

Formalization of Example `exa:pm1` (Section 5.2, `sec_varineq_hadamard.tex`) of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v4`:

* Explicit variance functional and third-order Lagrange Taylor identity on $\mathbb{R}$ for the
  symmetric $\pm 1$ distribution (`exa_pm1_varFunctional_eq`, `exa_pm1_taylor`).
* Direct evaluation of the Hadamard variance inequality (`exa_pm1_varinequ`).
* Comparison with power-transform bounds for $\tau(x) = x^\alpha$ with $\alpha \in (1, 2]$
  (`exa_pm1_rpow_bounds`, `exa_pm1_rpow_varinequ`, `exa_pm1_yun_trivial`).

## Source correspondence

* `exa:pm1` (i)–(ii) ↔ `exa_pm1_varFunctional_eq`, `exa_pm1_taylor`, `exa_pm1_varinequ`,
  `exa_pm1_rpow_bounds`, `exa_pm1_rpow_varinequ`, `exa_pm1_yun_trivial`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Example: symmetric $\pm 1$ on $\mathbb{R}$ (`exa:pm1`) -/

section ExamplePm1

private lemma symm_pm1_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hp : P.real {ω | Y ω = 1} = 1 / 2) (hm : P.real {ω | Y ω = -1} = 1 / 2)
    (f : ℝ → ℝ) :
    Integrable (fun ω ↦ f (Y ω)) P ∧
      ∫ ω, f (Y ω) ∂P = (f 1 + f (-1)) / 2 := by
  let A₁ : Set Ω := {ω | Y ω = 1}
  let A₂ : Set Ω := {ω | Y ω = -1}
  have hA₁ : MeasurableSet A₁ := hY (measurableSet_singleton 1)
  have hA₂ : MeasurableSet A₂ := hY (measurableSet_singleton (-1))
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.2 fun ω h1 h2 ↦ by
    have : (1 : ℝ) = -1 := h1.symm.trans h2
    norm_num at this
  have hcompl_real : P.real (A₁ ∪ A₂)ᶜ = 0 := by
    have hsum : P.real (A₁ ∪ A₂) = 1 := by
      rw [measureReal_union hdisj hA₂, hp, hm]; norm_num
    rw [measureReal_compl (hA₁.union hA₂), hsum, probReal_univ, sub_self]
  have hae : (fun ω ↦ f (Y ω)) =ᵐ[P]
      (A₁.indicator (fun _ ↦ f 1) + A₂.indicator (fun _ ↦ f (-1))) := by
    have h0 : P (A₁ ∪ A₂)ᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top P _)).1 hcompl_real
    filter_upwards [compl_mem_ae_iff.2 h0] with ω hω
    simp only [compl_compl, mem_union, A₁, A₂, mem_ofPred_eq] at hω
    rcases hω with h1 | h2
    · have h2' : ω ∉ A₂ := fun h2 ↦ hdisj.le_bot ⟨h1, h2⟩
      simp [A₁, h1, indicator_of_mem, indicator_of_notMem h2']
    · have h1' : ω ∉ A₁ := fun h1 ↦ hdisj.le_bot ⟨h1, h2⟩
      simp [A₂, h2, indicator_of_mem, indicator_of_notMem h1']
  have hi1 : Integrable (A₁.indicator (fun _ ↦ f 1)) P := (integrable_const (f 1)).indicator hA₁
  have hi2 : Integrable (A₂.indicator (fun _ ↦ f (-1))) P :=
    (integrable_const (f (-1))).indicator hA₂
  refine ⟨(hi1.add hi2).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae]
  change ∫ ω, A₁.indicator (fun _ ↦ f 1) ω + A₂.indicator (fun _ ↦ f (-1)) ω ∂P =
    (f 1 + f (-1)) / 2
  rw [integral_add hi1 hi2, integral_indicator hA₁, integral_indicator hA₂,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hp, hm]
  ring

/-- Example `exa:pm1` (i), mean and explicit variance functional for symmetric $\pm 1$ on
$\mathbb{R}$: $m = 0$ is a $\tau$-Fréchet mean, and for $q \in (-1, 1)$,
$v(q) = (\tau(1 + q) + \tau(1 - q)) / 2 - \tau(1)$. -/
theorem exa_pm1_varFunctional_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hp : P.real {ω | Y ω = 1} = 1 / 2) (hm : P.real {ω | Y ω = -1} = 1 / 2)
    {τ : ℝ → ℝ} (hτ : IsClassS τ) :
    IsTransformedFrechetMean τ P Y 0 0 ∧
      ∀ q ∈ Ioo (-1 : ℝ) 1,
        varFunctional τ P Y 0 q = (τ (1 + q) + τ (1 - q)) / 2 - τ 1 := by
  have hint_const : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) 0)) P :=
    (symm_pm1_integral hY hp hm (fun y ↦ tauDeriv τ (dist y 0))).1
  have hval (q : ℝ) :
      varFunctional τ P Y 0 q = (τ (|1 - q|) + τ (|-1 - q|)) / 2 - τ 1 := by
    rw [varFunctional_def]
    have hi := (symm_pm1_integral hY hp hm (fun y ↦ τ (dist y q) - τ (dist y 0))).2
    rw [hi]
    simp only [Real.dist_eq, sub_zero, abs_one, abs_neg]
    ring
  have hval_ioo : ∀ q ∈ Ioo (-1 : ℝ) 1,
      varFunctional τ P Y 0 q = (τ (1 + q) + τ (1 - q)) / 2 - τ 1 := by
    intro q hq
    rw [hval q, abs_of_pos (by linarith [hq.2] : 0 < 1 - q),
      show |-1 - q| = |1 + q| by rw [← abs_neg]; ring_nf,
      abs_of_pos (by linarith [hq.1] : 0 < 1 + q)]
    ring
  refine ⟨isTransformedFrechetMean_iff.2 ⟨fun q ↦
    integrable_tau_dist_sub hY hτ hint_const q 0, fun q ↦ ?_⟩, hval_ioo⟩
  have hvo : varFunctional τ P Y 0 0 = 0 := by simp [varFunctional_def]
  rw [hvo, hval q]
  have hconv := hτ.convex.2 (mem_Ici.2 (abs_nonneg (1 - q))) (mem_Ici.2 (abs_nonneg (-1 - q)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have htri : (1 : ℝ) ≤ (1 / 2 : ℝ) * |1 - q| + (1 / 2 : ℝ) * |-1 - q| := by
    have h1 := abs_add_le (1 - q) (1 + q)
    rw [show (1 - q) + (1 + q) = 2 by ring, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    rw [show -1 - q = -(1 + q) by ring, abs_neg]
    linarith
  have hmono := hτ.mono (mem_Ici.2 zero_le_one)
    (mem_Ici.2 (add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
      (mul_nonneg (by norm_num) (abs_nonneg _)))) htri
  linarith

/-- Example `exa:pm1` (i), third-order Taylor identity: for $q \in (-1, 1)$ and $\tau \in
\mathcal{S}$ three times continuously differentiable on $(0, \infty)$, there exists $\xi \in
\mathrm{uIcc}\ 0\ q$ such that
$$v(q) = \frac{1}{2} q^2 \tau''(1) + \frac{1}{6} q^3 (\tau'''(1 + \xi) - \tau'''(1 - \xi)).$$
-/
theorem exa_pm1_taylor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hp : P.real {ω | Y ω = 1} = 1 / 2) (hm : P.real {ω | Y ω = -1} = 1 / 2)
    {τ : ℝ → ℝ} (hτ : IsClassS τ) (hτ3 : ContDiffOn ℝ 3 τ (Ioi 0))
    {q : ℝ} (hq : q ∈ Ioo (-1 : ℝ) 1) :
    ∃ ξ ∈ uIcc (0 : ℝ) q,
      varFunctional τ P Y 0 q = (1 / 2 : ℝ) * q ^ 2 * iteratedDeriv 2 τ 1 +
        (1 / 6 : ℝ) * q ^ 3 * (iteratedDeriv 3 τ (1 + ξ) - iteratedDeriv 3 τ (1 - ξ)) := by
  have heq := (exa_pm1_varFunctional_eq hY hp hm hτ).2 q hq
  rw [heq]
  rcases eq_or_ne q 0 with rfl | hq0
  · exact ⟨0, left_mem_uIcc, by simp⟩
  let g : ℝ → ℝ := fun u ↦ (τ (1 + u) + τ (1 - u)) / 2 - τ 1
  have hsub : uIcc 0 q ⊆ Ioo (-1 : ℝ) 1 := by
    intro u hu
    have hmem := (convex_Ioo (-1 : ℝ) 1).ordConnected.uIcc_subset
      (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) hq hu
    exact hmem
  have hg3 : ContDiffOn ℝ (2 + 1 : ℕ) g (uIcc 0 q) := by
    refine (((hτ3.comp (contDiff_const.add contDiff_id).contDiffOn
      (fun u hu ↦ mem_Ioi.2 (by dsimp; linarith [(hsub hu).1]))).add
      (hτ3.comp (contDiff_const.sub contDiff_id).contDiffOn
      (fun u hu ↦ mem_Ioi.2 (by dsimp; linarith [(hsub hu).2])))).div_const 2).sub
      contDiffOn_const
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := q)
    (n := 2) hq0.symm hg3
  have hshift_pos (n : ℕ) (u : ℝ) (_ : u ∈ Ioo (-1 : ℝ) 1) :
      iteratedDeriv n (fun t ↦ τ (1 + t)) u = iteratedDeriv n τ (1 + u) := by
    have heq' : (fun t ↦ τ (1 + t)) = fun t ↦ τ (t + 1) := by ext t; ring_nf
    rw [heq', iteratedDeriv_comp_add_const]
    dsimp only
    rw [add_comm u 1]
  have hshift_neg (n : ℕ) (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      iteratedDeriv n (fun t ↦ τ (1 - t)) u = (-1 : ℝ) ^ n * iteratedDeriv n τ (1 - u) := by
    have heq' : (fun t ↦ τ (1 - t)) = fun t ↦ τ (1 + (-t)) := by ext t; ring_nf
    rw [heq']
    have hcomp := iteratedDeriv_comp_neg n (fun t ↦ τ (1 + t)) u
    rw [hcomp, hshift_pos n (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, sub_eq_add_neg,
      smul_eq_mul]
  have hg_cd (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) (n : ℕ) (hn : n ≤ 3) :
      ContDiffAt ℝ n (fun t ↦ τ (1 + t)) u ∧ ContDiffAt ℝ n (fun t ↦ τ (1 - t)) u := by
    have h1 : ContDiffAt ℝ 3 τ (1 + u) := hτ3.contDiffAt (Ioi_mem_nhds (by linarith [hu.1]))
    have h2 : ContDiffAt ℝ 3 τ (1 - u) := hτ3.contDiffAt (Ioi_mem_nhds (by linarith [hu.2]))
    exact ⟨(h1.of_le (by exact_mod_cast hn)).comp u (contDiffAt_const.add contDiffAt_id),
      (h2.of_le (by exact_mod_cast hn)).comp u (contDiffAt_const.sub contDiffAt_id)⟩
  have hg_derivs (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) (n : ℕ) (hn : n ≤ 3) :
      iteratedDeriv n g u =
        (iteratedDeriv n τ (1 + u) + (-1 : ℝ) ^ n * iteratedDeriv n τ (1 - u)) / 2 -
          (if n = 0 then τ 1 else 0) := by
    have hcd := hg_cd u hu n hn
    have hconst : iteratedDeriv n (fun _ : ℝ ↦ τ 1) u = (if n = 0 then τ 1 else 0) := by
      cases n with
      | zero => simp
      | succ k => simp [iteratedDeriv_const]
    dsimp only [g]
    rw [iteratedDeriv_fun_sub ((hcd.1.add hcd.2).div_const 2) contDiffAt_const,
      iteratedDeriv_div_const, iteratedDeriv_fun_add hcd.1 hcd.2,
      hshift_pos n u hu, hshift_neg n u hu, hconst]
  have htay : taylorWithinEval g 2 (uIcc 0 q) 0 q = (1 / 2 : ℝ) * q ^ 2 * iteratedDeriv 2 τ 1 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hcd0 := hg_cd 0 ⟨by norm_num, by norm_num⟩ 3 le_rfl
    have hg0_cd : ContDiffAt ℝ 3 g 0 := ((hcd0.1.add hcd0.2).div_const 2).sub contDiffAt_const
    have hd0 : iteratedDerivWithin 0 g (uIcc 0 q) 0 = 0 := by simp [g]
    have hd1 : iteratedDerivWithin 1 g (uIcc 0 q) 0 = 0 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hq0.symm)
        (hg0_cd.of_le (by norm_num)) left_mem_uIcc,
        hg_derivs 0 ⟨by norm_num, by norm_num⟩ 1 (by norm_num)]
      simp
    have hd2 : iteratedDerivWithin 2 g (uIcc 0 q) 0 = iteratedDeriv 2 τ 1 := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hq0.symm)
        (hg0_cd.of_le (by norm_num)) left_mem_uIcc,
        hg_derivs 0 ⟨by norm_num, by norm_num⟩ 2 (by norm_num)]
      norm_num
    rw [hd0, hd1, hd2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul,
      smul_eq_mul, mul_zero, Nat.factorial_one, pow_one, zero_add, Nat.factorial_two,
      Nat.cast_ofNat, sub_zero]
    ring
  have hd3 : iteratedDeriv 3 g ξ =
      (iteratedDeriv 3 τ (1 + ξ) - iteratedDeriv 3 τ (1 - ξ)) / 2 := by
    rw [hg_derivs ξ (hsub (uIoo_subset_uIcc_self hξ_mem)) 3 (by norm_num)]
    norm_num; ring
  rw [htay, hd3, sub_zero] at hξ_eq
  let φ : ℝ → ℝ := fun t ↦ iteratedDeriv 3 τ (1 + t) - iteratedDeriv 3 τ (1 - t)
  have hsub_ξ : uIcc 0 ξ ⊆ Ioo (-1 : ℝ) 1 := fun u hu ↦
    hsub ((convex_uIcc (0 : ℝ) q).ordConnected.uIcc_subset left_mem_uIcc
      (uIoo_subset_uIcc_self hξ_mem) hu)
  have hφ_cont : ContinuousOn φ (uIcc 0 ξ) := by
    intro u hu
    have hc3 : ContinuousOn (iteratedDerivWithin 3 τ (Ioi 0)) (Ioi 0) :=
      hτ3.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioi 0)
    have heq_on : EqOn (iteratedDerivWithin 3 τ (Ioi 0)) (iteratedDeriv 3 τ) (Ioi 0) :=
      fun y hy ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0)
        (hτ3.contDiffAt (Ioi_mem_nhds hy)) hy
    have hcd1 : ContinuousAt (iteratedDeriv 3 τ) (1 + u) := by
      have hnh : (1 + u) ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith [(hsub_ξ hu).1])
      exact (hc3.continuousAt (Ioi_mem_nhds hnh)).congr
        (eventually_of_mem (Ioi_mem_nhds hnh) fun y hy ↦ heq_on hy)
    have hcd2 : ContinuousAt (iteratedDeriv 3 τ) (1 - u) := by
      have hnh : (1 - u) ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith [(hsub_ξ hu).2])
      exact (hc3.continuousAt (Ioi_mem_nhds hnh)).congr
        (eventually_of_mem (Ioi_mem_nhds hnh) fun y hy ↦ heq_on hy)
    exact ((hcd1.comp (continuousAt_const.add continuousAt_id)).sub
      (hcd2.comp (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hhalf_mem : (1 / 2 : ℝ) * φ ξ ∈ uIcc (φ 0) (φ ξ) := by
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0]
    rcases le_total 0 (φ ξ) with h | h
    · rw [uIcc_of_le h]; exact ⟨by linarith, by linarith⟩
    · rw [uIcc_of_ge h]; exact ⟨by linarith, by linarith⟩
  obtain ⟨ξ', hξ'_mem, hξ'_eq⟩ := intermediate_value_uIcc hφ_cont hhalf_mem
  refine ⟨ξ', (convex_uIcc (0 : ℝ) q).ordConnected.uIcc_subset left_mem_uIcc
    (uIoo_subset_uIcc_self hξ_mem) hξ'_mem, ?_⟩
  change g q = _
  dsimp only [φ] at hξ'_eq
  linarith [show (1 / 6 : ℝ) * q ^ 3 * (iteratedDeriv 3 τ (1 + ξ') -
      iteratedDeriv 3 τ (1 - ξ')) =
      (iteratedDeriv 3 τ (1 + ξ) - iteratedDeriv 3 τ (1 - ξ)) / 2 * q ^ 3 /
        (Nat.factorial 3) by
    rw [hξ'_eq]; norm_num [Nat.factorial]; ring]

/-- Example `exa:pm1` (i), Hadamard variance-inequality evaluation: for $q \in [-2, 2]$ (in
particular for $q \in (-1, 1)$),
$\mathbb{E}[\tau(|Y - q|) - \tau(|Y|)] \ge
\frac{1}{4} q^2 (\tau'^\oplus(1) + \tau'^\oplus(1 + |q|))$. -/
theorem exa_pm1_varinequ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hp : P.real {ω | Y ω = 1} = 1 / 2) (hm : P.real {ω | Y ω = -1} = 1 / 2)
    {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ) {q : ℝ} (hq : q ∈ Icc (-2 : ℝ) 2) :
    (1 / 4 : ℝ) * q ^ 2 * (tauRightSecondDeriv τ 1 + tauRightSecondDeriv τ (1 + |q|)) ≤
      varFunctional τ P Y 0 q := by
  have hm0 := (exa_pm1_varFunctional_eq hY hp hm hτ.toIsClassS).1
  have hint_const : Integrable (fun ω ↦ tauDeriv τ (dist (Y ω) 0)) P :=
    (symm_pm1_integral hY hp hm (fun y ↦ tauDeriv τ (dist y 0))).1
  have hvi := varFunctional_ge_half_dist_sq_integral_tauRightSecondDeriv hY hτ hint_const hm0 q
  have hi := (symm_pm1_integral hY hp hm
    (fun y ↦ tauRightSecondDeriv τ (max (dist y 0) (dist y q)))).2
  have hmono_b : tauRightSecondDeriv τ (1 + |q|) ≤ tauRightSecondDeriv τ (max 1 |1 - q|) :=
    tauRightSecondDeriv_antitoneOn hτ.toIsClassS
      (mem_Ioi.2 (zero_lt_one.trans_le (le_max_left _ _)))
      (mem_Ioi.2 (by linarith [abs_nonneg q]))
      (max_le (by linarith [abs_nonneg q]) (by
        have htri : |1 - q| ≤ |1| + |q| := abs_sub (1 : ℝ) q
        norm_num at htri
        exact htri))
  have hmono_c : tauRightSecondDeriv τ (1 + |q|) ≤ tauRightSecondDeriv τ (max 1 |-1 - q|) :=
    tauRightSecondDeriv_antitoneOn hτ.toIsClassS
      (mem_Ioi.2 (zero_lt_one.trans_le (le_max_left _ _)))
      (mem_Ioi.2 (by linarith [abs_nonneg q]))
      (max_le (by linarith [abs_nonneg q]) (by
        have htri : |-1 - q| ≤ |1| + |q| := by
          rw [show (-1 : ℝ) - q = -(1 + q) by ring, abs_neg]
          simpa using abs_add_le (1 : ℝ) q
        norm_num at htri
        exact htri))
  have h1_max : tauRightSecondDeriv τ 1 + tauRightSecondDeriv τ (1 + |q|) ≤
      tauRightSecondDeriv τ (max 1 |1 - q|) + tauRightSecondDeriv τ (max 1 |-1 - q|) := by
    have hone_or : max (1 : ℝ) |1 - q| = 1 ∨ max (1 : ℝ) |-1 - q| = 1 := by
      rcases le_total 0 q with hq0 | hq0
      · left; exact max_eq_left (abs_le.2 ⟨by linarith [hq.2], by linarith⟩)
      · right
        rw [show (-1 : ℝ) - q = -(1 + q) by ring, abs_neg]
        exact max_eq_left (abs_le.2 ⟨by linarith [hq.1], by linarith⟩)
    rcases hone_or with hL | hR
    · rw [hL]; exact add_le_add le_rfl hmono_c
    · rw [hR]; linarith [hmono_b]
  simp only [Real.dist_eq, sub_zero, abs_one, abs_neg] at hvi hi
  rw [sq_abs] at hvi
  rw [hi] at hvi
  nlinarith [sq_nonneg q]

private lemma rpow_iteratedDeriv2_at_one (α : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ x ^ α) 1 = α * (α - 1) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ α) =ᶠ[𝓝 1] fun x ↦ α * x ^ (α - 1) :=
    eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun x _ ↦ by
      rw [Real.deriv_rpow_const]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1.deriv_eq,
    ((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl one_ne_zero)).const_mul α).deriv]
  simp

private lemma rpow_iteratedDeriv3_eq {α x : ℝ} (hx : 0 < x) :
    iteratedDeriv 3 (fun y : ℝ ↦ y ^ α) x = α * (α - 1) * (α - 2) * x ^ (α - 3) := by
  have hd2 : iteratedDeriv 2 (fun y : ℝ ↦ y ^ α) =ᶠ[𝓝 x]
      fun y ↦ α * (α - 1) * y ^ (α - 2) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy' : deriv (fun z : ℝ ↦ z ^ α) =ᶠ[𝓝 y] fun z ↦ α * z ^ (α - 1) :=
      eventually_of_mem (Ioi_mem_nhds hy) fun z _ ↦ by rw [Real.deriv_rpow_const]
    rw [iteratedDeriv_succ, iteratedDeriv_one, hy'.deriv_eq]
    have hdy : HasDerivAt (fun z : ℝ ↦ α * z ^ (α - 1))
        (α * ((α - 1) * y ^ (α - 1 - 1))) y :=
      (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.1 hy).ne')).const_mul α
    rw [hdy.deriv]
    ring_nf
  rw [iteratedDeriv_succ, hd2.deriv_eq]
  have hdx : HasDerivAt (fun y : ℝ ↦ α * (α - 1) * y ^ (α - 2))
      (α * (α - 1) * ((α - 2) * x ^ (α - 2 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
  rw [hdx.deriv]
  ring_nf

/-- Example `exa:pm1` (ii), Taylor bounds for $\tau(x) = x^\alpha$ with $\alpha \in (1, 2]$ and
$q \in [-1/2, 1/2]$:
$$\frac{1}{2}\alpha(\alpha - 1) q^2 \le \mathbb{E}[|Y - q|^\alpha - |Y|^\alpha]
\le \frac{1}{2}\alpha(\alpha - 1) q^2 + \frac{4}{3}|q|^3.$$ -/
theorem exa_pm1_rpow_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hp : P.real {ω | Y ω = 1} = 1 / 2) (hm : P.real {ω | Y ω = -1} = 1 / 2)
    {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2) {q : ℝ} (hq : q ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (1 / 2 : ℝ) * α * (α - 1) * q ^ 2 ≤ varFunctional (fun x ↦ x ^ α) P Y 0 q ∧
      varFunctional (fun x ↦ x ^ α) P Y 0 q ≤
        (1 / 2 : ℝ) * α * (α - 1) * q ^ 2 + (4 / 3 : ℝ) * |q| ^ 3 := by
  have hS : IsClassS (fun x : ℝ ↦ x ^ α) :=
    (isClassS_rpow_iff (zero_lt_one.trans hα.1)).2 ⟨hα.1.le, hα.2⟩
  have hcd : ContDiffOn ℝ 3 (fun x : ℝ ↦ x ^ α) (Ioi 0) := fun x hx ↦
    (Real.contDiffAt_rpow_const_of_ne (p := α) hx.ne').contDiffWithinAt
  have hq_ioo : q ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exa_pm1_taylor hY hp hm hS hcd hq_ioo
  have hξ_bound : |ξ| ≤ 1 / 2 := by
    have hu := (convex_Icc (-1 / 2 : ℝ) (1 / 2)).ordConnected.uIcc_subset
      (by norm_num : (0 : ℝ) ∈ Icc (-1 / 2) (1 / 2)) hq hξ_mem
    exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h1p : 0 < 1 + ξ := by linarith [(abs_le.1 hξ_bound).1]
  have h1m : 0 < 1 - ξ := by linarith [(abs_le.1 hξ_bound).2]
  rw [rpow_iteratedDeriv2_at_one, rpow_iteratedDeriv3_eq h1p, rpow_iteratedDeriv3_eq h1m] at hξ_eq
  have hdiff_eq :
      α * (α - 1) * (α - 2) * (1 + ξ) ^ (α - 3) -
        α * (α - 1) * (α - 2) * (1 - ξ) ^ (α - 3) =
      α * (α - 1) * (2 - α) * ((1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3)) := by ring
  rw [hdiff_eq] at hξ_eq
  have hα_c : 0 ≤ α * (α - 1) * (2 - α) := by
    have : 0 ≤ α := by linarith [hα.1]
    have : 0 ≤ α - 1 := by linarith [hα.1]
    have : 0 ≤ 2 - α := by linarith [hα.2]
    positivity
  have hterm_nn :
      0 ≤ (1 / 6 : ℝ) * q ^ 3 * (α * (α - 1) * (2 - α) *
        ((1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3))) := by
    rcases le_total 0 q with hq0 | hq0
    · rw [uIcc_of_le hq0] at hξ_mem
      have hsub_le : 1 - ξ ≤ 1 + ξ := by linarith [hξ_mem.1]
      have hpow_le : (1 + ξ) ^ (α - 3) ≤ (1 - ξ) ^ (α - 3) :=
        Real.rpow_le_rpow_of_nonpos h1m hsub_le (by linarith [hα.2])
      have hpow_nn : 0 ≤ (1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3) := sub_nonneg.2 hpow_le
      have hq3_nn : 0 ≤ q ^ 3 := pow_nonneg hq0 3
      positivity
    · rw [uIcc_of_ge hq0] at hξ_mem
      have hsub_le : 1 + ξ ≤ 1 - ξ := by linarith [hξ_mem.2]
      have hpow_le : (1 - ξ) ^ (α - 3) ≤ (1 + ξ) ^ (α - 3) :=
        Real.rpow_le_rpow_of_nonpos h1p hsub_le (by linarith [hα.2])
      have hpow_np : (1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3) ≤ 0 := sub_nonpos.2 hpow_le
      have hq3_np : q ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hq0
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hα_c hpow_np]
  have hterm_ub :
      (1 / 6 : ℝ) * q ^ 3 * (α * (α - 1) * (2 - α) *
        ((1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3))) ≤ (4 / 3 : ℝ) * |q| ^ 3 := by
    have hpow_abs : |(1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3)| ≤ 4 := by
      have hp1 : (1 - ξ) ^ (α - 3) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) := by
        have h1 : (1 - ξ) ^ (α - 3) ≤ (1 / 2 : ℝ) ^ (α - 3) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [(abs_le.1 hξ_bound).2])
            (by linarith [hα.2])
        have h2 : (1 / 2 : ℝ) ^ (α - 3) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hα.1])
        exact h1.trans h2
      have hp2 : (1 + ξ) ^ (α - 3) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) := by
        have h1 : (1 + ξ) ^ (α - 3) ≤ (1 / 2 : ℝ) ^ (α - 3) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [(abs_le.1 hξ_bound).1])
            (by linarith [hα.2])
        have h2 : (1 / 2 : ℝ) ^ (α - 3) ≤ (1 / 2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hα.1])
        exact h1.trans h2
      have h4 : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by norm_num
      rw [h4] at hp1 hp2
      exact abs_sub_le_iff.2 ⟨by linarith [Real.rpow_nonneg h1p.le (α - 3)],
        by linarith [Real.rpow_nonneg h1m.le (α - 3)]⟩
    have h12 : (α - 1) * (2 - α) ≤ 1 := by nlinarith [hα.1.le, hα.2]
    have hc_le : α * (α - 1) * (2 - α) ≤ 2 := by nlinarith [hα.1.le, hα.2, h12]
    calc (1 / 6 : ℝ) * q ^ 3 * (α * (α - 1) * (2 - α) *
            ((1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3)))
        ≤ |(1 / 6 : ℝ) * q ^ 3 * (α * (α - 1) * (2 - α) *
            ((1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3)))| := le_abs_self _
      _ = (1 / 6 : ℝ) * |q| ^ 3 * (α * (α - 1) * (2 - α)) *
            |(1 - ξ) ^ (α - 3) - (1 + ξ) ^ (α - 3)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_pow,
            abs_of_nonneg hα_c]
          ring
      _ ≤ (1 / 6 : ℝ) * |q| ^ 3 * 2 * 4 := by
          gcongr
      _ = (4 / 3 : ℝ) * |q| ^ 3 := by ring
  exact ⟨by linarith, by linarith⟩

/-- Example `exa:pm1` (ii): `thm:varinequ` applied to $\tau(x) = x^\alpha$ ($\alpha \in (1, 2]$)
and $q \in [-1/2, 1/2]$ gives $\mathbb{E}[|Y - q|^\alpha - |Y|^\alpha] \ge
\frac{5}{12}\alpha(\alpha - 1) q^2$. -/
theorem exa_pm1_rpow_varinequ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hp : P.real {ω | Y ω = 1} = 1 / 2) (hm : P.real {ω | Y ω = -1} = 1 / 2)
    {α : ℝ} (hα : α ∈ Ioc (1 : ℝ) 2) {q : ℝ} (hq : q ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (5 / 12 : ℝ) * α * (α - 1) * q ^ 2 ≤ varFunctional (fun x ↦ x ^ α) P Y 0 q := by
  have hS0 := isClassS0Plus_rpow ⟨hα.1.le, hα.2⟩
  have hv := exa_pm1_varinequ hY hp hm hS0 (q := q) ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have h2d {x : ℝ} (hx : 0 < x) :
      tauRightSecondDeriv (fun y : ℝ ↦ y ^ α) x = α * (α - 1) * x ^ (α - 2) := by
    have hev : tauDeriv (fun y : ℝ ↦ y ^ α) =ᶠ[𝓝[>] x] fun y ↦ α * y ^ (α - 1) :=
      eventually_nhdsWithin_of_forall fun y hy ↦ by
        rw [tauDeriv_of_pos (hx.trans hy), Real.deriv_rpow_const]
    have hda : HasDerivWithinAt (fun y : ℝ ↦ α * y ^ (α - 1))
        (α * ((α - 1) * x ^ (α - 1 - 1))) (Ioi x) x :=
      ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul α).hasDerivWithinAt
    have hrd := hda.congr_of_eventuallyEq hev (by
      rw [tauDeriv_of_pos hx, Real.deriv_rpow_const])
    rw [tauRightSecondDeriv_def, (hasRightDerivAt_iff.2 hrd).rightDeriv_eq]
    ring_nf
  rw [h2d zero_lt_one, h2d (by positivity : 0 < 1 + |q|), Real.one_rpow, mul_one] at hv
  have hpow : (2 / 3 : ℝ) ≤ (1 + |q|) ^ (α - 2) := by
    have hq_abs : 1 + |q| ≤ 3 / 2 := by
      have : |q| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
      linarith
    have h1 : (3 / 2 : ℝ) ^ (α - 2) ≤ (1 + |q|) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hq_abs (by linarith [hα.2])
    have h2 : (3 / 2 : ℝ) ^ (-1 : ℝ) ≤ (3 / 2 : ℝ) ^ (α - 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.1])
    norm_num at h2
    exact h2.trans h1
  have hα_nn : 0 ≤ α * (α - 1) := mul_nonneg (by linarith [hα.1]) (by linarith [hα.1])
  have hmul := mul_le_mul_of_nonneg_left hpow hα_nn
  have hcoeff : (5 / 3 : ℝ) * (α * (α - 1)) ≤
      α * (α - 1) + α * (α - 1) * (1 + |q|) ^ (α - 2) := by linarith
  have hq2 := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (1 / 4 : ℝ) * q ^ 2)
  linarith

/-- Example `exa:pm1` (ii), comparison with \cite[Proposition 2]{yun2023exponential}: any bound
$B_\alpha |q|^\alpha \le \mathbb{E}[|Y - q|^\alpha - |Y|^\alpha]$ on $[-1/2, 1/2]$ with
$\alpha \in (1, 2)$ and $B_\alpha \ge 0$ forces $B_\alpha = 0$. -/
theorem exa_pm1_yun_trivial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hp : P.real {ω | Y ω = 1} = 1 / 2) (hm : P.real {ω | Y ω = -1} = 1 / 2)
    {α B : ℝ} (hα : α ∈ Ioo (1 : ℝ) 2) (hB : 0 ≤ B)
    (hy : ∀ q ∈ Icc (-1 / 2 : ℝ) (1 / 2), B * |q| ^ α ≤ varFunctional (fun x ↦ x ^ α) P Y 0 q) :
    B = 0 := by
  by_contra hB0
  have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have h1 : Tendsto (fun q : ℝ ↦ (1 / 2 : ℝ) * α * (α - 1) * q ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ ↦ (1 / 2 : ℝ) * α * (α - 1) * q ^ (2 - α)) :=
      continuous_const.mul (Real.continuous_rpow_const (by linarith [hα.2] : 0 ≤ 2 - α))
    have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow (by linarith [hα.2] : 2 - α ≠ 0)] using ht
  have h2 : Tendsto (fun q : ℝ ↦ (4 / 3 : ℝ) * q ^ (3 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun q : ℝ ↦ (4 / 3 : ℝ) * q ^ (3 - α)) :=
      continuous_const.mul (Real.continuous_rpow_const (by linarith [hα.2] : 0 ≤ 3 - α))
    have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow (by linarith [hα.2] : 3 - α ≠ 0)] using ht
  have hq_lim : Tendsto (fun q : ℝ ↦ (1 / 2 : ℝ) * α * (α - 1) * q ^ (2 - α) +
      (4 / 3 : ℝ) * q ^ (3 - α)) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.add h2
  obtain ⟨q, hq_lt, hq_pos, hq_half⟩ := ((hq_lim.eventually (gt_mem_nhds hB_pos)).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hbnd := (exa_pm1_rpow_bounds hY hp hm ⟨hα.1, hα.2.le⟩
    ⟨by linarith, hq_half.le⟩).2
  have hyq := hy q ⟨by linarith, hq_half.le⟩
  rw [abs_of_pos hq_pos] at hyq hbnd
  have hmul : q ^ α * ((1 / 2 : ℝ) * α * (α - 1) * q ^ (2 - α) + (4 / 3 : ℝ) * q ^ (3 - α)) =
      (1 / 2 : ℝ) * α * (α - 1) * q ^ 2 + (4 / 3 : ℝ) * q ^ 3 := by
    have he1 : q ^ α * q ^ (2 - α) = q ^ 2 := by
      rw [← Real.rpow_add hq_pos, add_sub_cancel]; norm_cast
    have he2 : q ^ α * q ^ (3 - α) = q ^ 3 := by
      rw [← Real.rpow_add hq_pos, add_sub_cancel]; norm_cast
    calc q ^ α * ((1 / 2 : ℝ) * α * (α - 1) * q ^ (2 - α) + (4 / 3 : ℝ) * q ^ (3 - α))
        = (1 / 2 : ℝ) * α * (α - 1) * (q ^ α * q ^ (2 - α)) +
            (4 / 3 : ℝ) * (q ^ α * q ^ (3 - α)) := by ring
      _ = (1 / 2 : ℝ) * α * (α - 1) * q ^ 2 + (4 / 3 : ℝ) * q ^ 3 := by rw [he1, he2]
  have hqα_pos : 0 < q ^ α := Real.rpow_pos_of_pos hq_pos _
  have hlt := mul_lt_mul_of_pos_left hq_lt hqα_pos
  rw [hmul] at hlt
  linarith [hyq.trans hbnd]

end ExamplePm1

end

end Papers.arxiv_2310_13668
