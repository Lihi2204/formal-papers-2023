module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Brüdern, Olivier Robert, "On the sum
   of two powered numbers", arXiv:2306.12431, https://arxiv.org/abs/2306.12431v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Papers.arxiv_2306_12431.DiophantineConstruction
public import Papers.arxiv_2306_12431.PoweredNumbers

import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sumsets of Powered Numbers, Threshold Sharpness, and Log-Power Conjectures

This module formalizes the sumset results, natural-density dichotomy around the critical exponent
$\theta = 1 / 2$, and refined log-power / iterated-logarithmic conjectures of Jörg Brüdern and
Olivier Robert, *On the sum of two powered numbers* (`arXiv:2306.12431v1`).

* **Pointwise sumsets $\mathcal{A}(\theta) + \mathcal{A}(\theta)$**: using Mathlib's pointwise
  addition on `Set ℕ`, `poweredNumbers θ + poweredNumbers θ` consists of all sums $u + v$ with
  $u, v \in \mathcal{A}(\theta)$, with monotonicity and exact evaluations in the extreme regimes
  $\theta \le 0$ and $\theta \ge 1$.
* **Eventual representation for $\theta > 1 / 2$**: for every $\theta > 1 / 2$, the explicit
  summands `firstSummand` and `secondSummand` eventually lie in $\mathcal{A}(\theta)$, so all
  sufficiently large natural numbers belong to $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ and the
  sumset has asymptotic natural density $1$.
* **Sharpness for $\theta < 1 / 2$**: at most $S_\theta(x)^2$ elements of
  $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ do not exceed $x$; combining this quadratic bound with
  $S_\theta(x) \ll_\varepsilon x^{\theta + \varepsilon}$ shows that
  $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ has asymptotic natural density $0$ for every
  $\theta < 1 / 2$, refuting eventual representation below $1 / 2$.
* **Refined conjectures near $\theta = 1 / 2$**: `LogConjecture` and `IteratedLogConjecture`
  formalize the open log-power and iterated-logarithmic binary representation conjectures at the
  critical exponent $1 / 2$, together with the logical implications
  `IteratedLogConjecture → LogConjecture 0` and eventual membership in
  $\mathcal{A}(1 / 2) + \mathcal{A}(1 / 2)$.

## Main declarations

- `mem_poweredNumbers_add_iff`, `two_le_of_mem_poweredNumbers_add`,
  `poweredNumbers_add_mono`, `poweredNumbers_add_eq_singleton_two_of_nonpos`,
  `poweredNumbers_add_eq_two_le_of_one_le`: characterization, lower bound, monotonicity, and
  extreme-regime evaluations of $\mathcal{A}(\theta) + \mathcal{A}(\theta)$.
- `eventually_firstSummand_mem_poweredNumbers`,
  `eventually_secondSummand_mem_poweredNumbers`,
  `eventually_mem_poweredNumbers_add`, `exists_forall_ge_mem_poweredNumbers_add`,
  `hasAsymptoticDensity_poweredNumbers_add_one`: eventual representation of large integers in
  $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ and natural density $1$ for $\theta > 1 / 2$.
- `ncard_poweredNumbers_add_inter_le_sq`, `prefixCardIcc_poweredNumbers_add_le_sq`,
  `hasAsymptoticDensity_poweredNumbers_add_zero`, `not_eventually_mem_poweredNumbers_add`,
  `infinite_compl_poweredNumbers_add`, `eventually_mem_poweredNumbers_add_iff_of_ne_half`:
  sumset counting bound $\le S_\theta(x)^2$, natural density $0$ for $\theta < 1 / 2$, and exact
  eventual-representation characterization away from $\theta = 1 / 2$.
- `LogConjecture`, `logConjecture_def`, `logConjecture_of_pos`,
  `eventually_mem_poweredNumbers_half_add_of_logConjecture_zero`,
  `IteratedLogConjecture`, `iteratedLogConjecture_def`,
  `logConjecture_zero_of_iteratedLogConjecture`: open critical-exponent conjectures and their
  hierarchy.

## Source correspondence

- `main.tex`:
  - Sumset definition $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ (lines 303–307):
    `mem_poweredNumbers_add_iff`, `two_le_of_mem_poweredNumbers_add`,
    `poweredNumbers_add_mono`, `poweredNumbers_add_eq_singleton_two_of_nonpos`,
    `poweredNumbers_add_eq_two_le_of_one_le`.
  - Eventual sumset corollary for $\theta > 1 / 2$ (lines 324–325):
    `eventually_firstSummand_mem_poweredNumbers`,
    `eventually_secondSummand_mem_poweredNumbers`,
    `eventually_mem_poweredNumbers_add`, `exists_forall_ge_mem_poweredNumbers_add`,
    `hasAsymptoticDensity_poweredNumbers_add_one`.
  - Density-zero obstruction and failure for $\theta < 1 / 2$ (lines 327–328):
    `ncard_poweredNumbers_add_inter_le_sq`, `prefixCardIcc_poweredNumbers_add_le_sq`,
    `hasAsymptoticDensity_poweredNumbers_add_zero`,
    `not_eventually_mem_poweredNumbers_add`, `infinite_compl_poweredNumbers_add`,
    `eventually_mem_poweredNumbers_add_iff_of_ne_half`.
  - Open log-power and iterated-logarithmic conjectures (`\label{logss}`, lines 334–338):
    `LogConjecture`, `logConjecture_def`, `logConjecture_of_pos`,
    `eventually_mem_poweredNumbers_half_add_of_logConjecture_zero`,
    `IteratedLogConjecture`, `iteratedLogConjecture_def`,
    `logConjecture_zero_of_iteratedLogConjecture`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2306_12431

open UniqueFactorizationMonoid
open scoped Pointwise Topology

/-! ### Pointwise Sumsets $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ -/

/-- Membership characterization for the sumset $\mathcal{A}(\theta) + \mathcal{A}(\theta)$:
$n \in \mathcal{A}(\theta) + \mathcal{A}(\theta)$ if and only if $n = u + v$ for some
$u, v \in \mathcal{A}(\theta)$. -/
theorem mem_poweredNumbers_add_iff {θ : ℝ} {n : ℕ} :
    n ∈ poweredNumbers θ + poweredNumbers θ ↔
      ∃ u ∈ poweredNumbers θ, ∃ v ∈ poweredNumbers θ, u + v = n :=
  Set.mem_add

/-- Since every element of $\mathcal{A}(\theta)$ is at least $1$, every element of
$\mathcal{A}(\theta) + \mathcal{A}(\theta)$ is at least $2$. -/
theorem two_le_of_mem_poweredNumbers_add {θ : ℝ} {n : ℕ}
    (hn : n ∈ poweredNumbers θ + poweredNumbers θ) : 2 ≤ n := by
  rcases mem_poweredNumbers_add_iff.mp hn with ⟨u, hu, v, hv, rfl⟩
  rw [mem_poweredNumbers_iff] at hu hv
  have hu1 : 0 < u := hu.1
  have hv1 : 0 < v := hv.1
  omega

/-- Monotonicity of the sumset $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ in the exponent
$\theta$. -/
theorem poweredNumbers_add_mono {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    poweredNumbers θ₁ + poweredNumbers θ₁ ⊆ poweredNumbers θ₂ + poweredNumbers θ₂ :=
  Set.add_subset_add (poweredNumbers_mono hθ) (poweredNumbers_mono hθ)

/-- For $\theta \le 0$, $\mathcal{A}(\theta) = \{1\}$, so
$\mathcal{A}(\theta) + \mathcal{A}(\theta) = \{2\}$. -/
theorem poweredNumbers_add_eq_singleton_two_of_nonpos {θ : ℝ} (hθ : θ ≤ 0) :
    poweredNumbers θ + poweredNumbers θ = {2} := by
  rw [poweredNumbers_eq_singleton_one_of_nonpos hθ, Set.singleton_add_singleton]

/-- For $\theta \ge 1$, $\mathcal{A}(\theta)$ consists of all positive integers, so
$\mathcal{A}(\theta) + \mathcal{A}(\theta) = \{n \in \mathbb{N} : 2 \le n\}$. -/
theorem poweredNumbers_add_eq_two_le_of_one_le {θ : ℝ} (hθ : 1 ≤ θ) :
    poweredNumbers θ + poweredNumbers θ = {n : ℕ | 2 ≤ n} := by
  refine Set.Subset.antisymm (fun _ hn ↦ two_le_of_mem_poweredNumbers_add hn) fun n hn ↦ ?_
  have hn2 : 2 ≤ n := hn
  have hm_pos : 0 < n - 1 := by omega
  rw [poweredNumbers_eq_pos_of_one_le hθ]
  exact Set.mem_add.mpr ⟨1, Nat.zero_lt_one, n - 1, hm_pos, by omega⟩

/-! ### Eventual Sumset Representation for $\theta > 1 / 2$ -/

private lemma mem_poweredNumbers_of_radical_le_const_mul_sqrt {θ : ℝ} (hθ : 1 / 2 < θ) {m : ℕ}
    (hm_pos : 0 < m)
    (hrad : ((radical m : ℕ) : ℝ) ≤ const * Real.sqrt m)
    (hm_large : const ^ (1 / (θ - 1 / 2)) ≤ (m : ℝ)) :
    m ∈ poweredNumbers θ := by
  have hδ : 0 < θ - 1 / 2 := sub_pos.mpr hθ
  have hC_pos : 0 < const := const_pos
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hC_le : const ≤ (m : ℝ) ^ (θ - 1 / 2) := by
    calc
      const = (const ^ (1 / (θ - 1 / 2))) ^ (θ - 1 / 2) := by
        rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (m : ℝ) ^ (θ - 1 / 2) :=
        Real.rpow_le_rpow (by positivity) hm_large hδ.le
  have hbound : const * Real.sqrt m ≤ (m : ℝ) ^ θ := by
    calc
      const * Real.sqrt m
        ≤ (m : ℝ) ^ (θ - 1 / 2) * (m : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)
      _ = (m : ℝ) ^ (θ - 1 / 2 + 1 / 2) := (Real.rpow_add hm_real_pos _ _).symm
      _ = (m : ℝ) ^ θ := by rw [sub_add_cancel]
  exact mem_poweredNumbers_iff.mpr ⟨hm_pos, hrad.trans hbound⟩

private lemma eventually_le_firstSummand (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M ≤ (firstSummand n : ℝ) := by
  let B : ℝ := (2 * auxConst * max M 0) ^ 2
  filter_upwards [Filter.eventually_ge_atTop (max 7 (⌊B⌋₊ + 1))] with n hn
  have hn7 : 7 ≤ n := (le_max_left _ _).trans hn
  have hB_le : B ≤ (n : ℝ) :=
    (Nat.lt_floor_add_one B).le.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hsqrt_ge : 2 * auxConst * max M 0 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hB_le
  have hM_le_div : M ≤ Real.sqrt n / (2 * auxConst) := by
    rw [le_div_iff₀ (mul_pos zero_lt_two auxConst_pos)]
    have hmul : M * (2 * auxConst) ≤ 2 * auxConst * max M 0 := by
      have hA : 0 ≤ 2 * auxConst := mul_nonneg zero_le_two auxConst_pos.le
      nlinarith [le_max_left M 0]
    exact hmul.trans hsqrt_ge
  exact hM_le_div.trans (sqrt_div_two_mul_auxConst_le_firstSummand hn7)

private lemma eventually_le_secondSummand (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M ≤ (secondSummand n : ℝ) := by
  let B : ℝ := (3 * max M 0 / auxConst) ^ 2
  filter_upwards [Filter.eventually_ge_atTop (⌊B⌋₊ + 1)] with n hn
  have hB_le : B ≤ (n : ℝ) := (Nat.lt_floor_add_one B).le.trans (by exact_mod_cast hn)
  have hsqrt_ge : 3 * max M 0 / auxConst ≤ Real.sqrt n := Real.le_sqrt_of_sq_le hB_le
  have hM_le_div : M ≤ auxConst * Real.sqrt n / 3 := by
    have hmul := (div_le_iff₀ auxConst_pos).mp hsqrt_ge
    linarith [le_max_left M 0]
  exact hM_le_div.trans (auxConst_mul_sqrt_div_three_le_secondSummand n)

/-- For every $\theta > 1 / 2$, the constructed first summand `firstSummand n`
eventually belongs to $\mathcal{A}(\theta)$. -/
theorem eventually_firstSummand_mem_poweredNumbers {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop, firstSummand n ∈ poweredNumbers θ := by
  let M : ℝ := const ^ (1 / (θ - 1 / 2))
  filter_upwards [Filter.eventually_ge_atTop 7, eventually_le_firstSummand M] with n hn7 huM
  exact mem_poweredNumbers_of_radical_le_const_mul_sqrt hθ
    (lt_of_lt_of_le zero_lt_two (two_le_firstSummand hn7))
    (radical_firstSummand_le_const_mul_sqrt hn7) huM

/-- For every $\theta > 1 / 2$, the constructed second summand `secondSummand n`
eventually belongs to $\mathcal{A}(\theta)$. -/
theorem eventually_secondSummand_mem_poweredNumbers {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop, secondSummand n ∈ poweredNumbers θ := by
  let M : ℝ := const ^ (1 / (θ - 1 / 2))
  filter_upwards [Filter.eventually_ge_atTop 7, eventually_le_secondSummand M] with n hn7 hvM
  exact mem_poweredNumbers_of_radical_le_const_mul_sqrt hθ
    (lt_of_lt_of_le zero_lt_two (two_le_secondSummand hn7))
    (radical_secondSummand_le_const_mul_sqrt hn7) hvM

/-- For every $\theta > 1 / 2$, all sufficiently large natural numbers belong to the sumset
$\mathcal{A}(\theta) + \mathcal{A}(\theta)$. -/
theorem eventually_mem_poweredNumbers_add {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∀ᶠ n : ℕ in Filter.atTop, n ∈ poweredNumbers θ + poweredNumbers θ := by
  filter_upwards [Filter.eventually_ge_atTop 7,
    eventually_firstSummand_mem_poweredNumbers hθ,
    eventually_secondSummand_mem_poweredNumbers hθ] with n hn7 hu hv
  exact mem_poweredNumbers_add_iff.mpr
    ⟨firstSummand n, hu, secondSummand n, hv,
      firstSummand_add_secondSummand hn7⟩

/-- Explicit threshold form of the sumset corollary: for every $\theta > 1 / 2$, there exists
$N \in \mathbb{N}$ such that every integer $n \ge N$ is a sum $n = u + v$ with
$u, v \in \mathcal{A}(\theta)$. -/
theorem exists_forall_ge_mem_poweredNumbers_add {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ u ∈ poweredNumbers θ, ∃ v ∈ poweredNumbers θ, n = u + v := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_mem_poweredNumbers_add hθ)
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases mem_poweredNumbers_add_iff.mp (hN n hn) with ⟨u, hu, v, hv, hsum⟩
  exact ⟨u, hu, v, hv, hsum.symm⟩

private lemma hasAsymptoticDensity_one_of_eventually_mem {B : Set ℕ}
    (hB : ∀ᶠ n : ℕ in Filter.atTop, n ∈ B) : ProbabilityTheory.HasAsymptoticDensity B 1 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hB
  have hfin : Bᶜ.Finite := (Set.finite_Iio N).subset fun n hn ↦ by
    by_contra hge
    exact hn (hN n (Nat.le_of_not_lt hge))
  simpa using hfin.hasAsymptoticDensity_zero.compl

/-- For every $\theta > 1 / 2$, the sumset $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ has
asymptotic natural density $1$. -/
theorem hasAsymptoticDensity_poweredNumbers_add_one {θ : ℝ} (hθ : 1 / 2 < θ) :
    ProbabilityTheory.HasAsymptoticDensity (poweredNumbers θ + poweredNumbers θ) 1 :=
  hasAsymptoticDensity_one_of_eventually_mem (eventually_mem_poweredNumbers_add hθ)

/-! ### Sumset Counting Bound, Density Zero, and Failure for $\theta < 1 / 2$ -/

/-- For every $\theta, x \in \mathbb{R}$, the number of natural numbers at most $x$ in the sumset
$\mathcal{A}(\theta) + \mathcal{A}(\theta)$ does not exceed $S_\theta(x)^2$. -/
theorem ncard_poweredNumbers_add_inter_le_sq (θ x : ℝ) :
    ((poweredNumbers θ + poweredNumbers θ) ∩ {n : ℕ | (n : ℝ) ≤ x}).ncard ≤
      poweredNumberCount θ x ^ 2 := by
  let F : Finset ℕ := poweredNumberFinset θ x
  let P : Finset ℕ := (F ×ˢ F).image fun p : ℕ × ℕ ↦ p.1 + p.2
  have hsub : (poweredNumbers θ + poweredNumbers θ) ∩ {n : ℕ | (n : ℝ) ≤ x} ⊆ (P : Set ℕ) := by
    rintro n ⟨hn_mem, hnx⟩
    rcases mem_poweredNumbers_add_iff.mp hn_mem with ⟨u, hu, v, hv, rfl⟩
    have hux : (u : ℝ) ≤ x :=
      (by exact_mod_cast Nat.le_add_right u v : (u : ℝ) ≤ ↑(u + v)).trans hnx
    have hvx : (v : ℝ) ≤ x :=
      (by exact_mod_cast Nat.le_add_left v u : (v : ℝ) ≤ ↑(u + v)).trans hnx
    have huF : u ∈ F := mem_poweredNumberFinset_iff.mpr ⟨hu, hux⟩
    have hvF : v ∈ F := mem_poweredNumberFinset_iff.mpr ⟨hv, hvx⟩
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨huF, hvF⟩, rfl⟩)
  calc
    ((poweredNumbers θ + poweredNumbers θ) ∩ {n : ℕ | (n : ℝ) ≤ x}).ncard
      ≤ (P : Set ℕ).ncard := Set.ncard_le_ncard hsub P.finite_toSet
    _ = P.card := Set.ncard_coe_finset P
    _ ≤ (F ×ˢ F).card := Finset.card_image_le
    _ = F.card ^ 2 := by rw [Finset.card_product, sq]
    _ = poweredNumberCount θ x ^ 2 := by rw [poweredNumberCount_eq_card]

/-- Prefix-count specialization: for every $\theta \in \mathbb{R}$ and $N \in \mathbb{N}$,
`Dynamics.prefixCardIcc (poweredNumbers θ + poweredNumbers θ) N ≤ poweredNumberCount θ N ^ 2`. -/
theorem prefixCardIcc_poweredNumbers_add_le_sq (θ : ℝ) (N : ℕ) :
    Dynamics.prefixCardIcc (poweredNumbers θ + poweredNumbers θ) N ≤
      poweredNumberCount θ N ^ 2 := by
  have hset : (poweredNumbers θ + poweredNumbers θ) ∩ Set.Icc 1 N =
      (poweredNumbers θ + poweredNumbers θ) ∩ {n : ℕ | (n : ℝ) ≤ (N : ℝ)} := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Nat.cast_le]
    refine ⟨fun ⟨hn, _, hle⟩ ↦ ⟨hn, hle⟩, fun ⟨hn, hle⟩ ↦ ?_⟩
    have hn2 : 2 ≤ n := two_le_of_mem_poweredNumbers_add hn
    exact ⟨hn, by omega, hle⟩
  rw [Dynamics.prefixCardIcc_def, hset]
  exact ncard_poweredNumbers_add_inter_le_sq θ N

/-- For every $\theta < 1 / 2$, the sumset $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ has
asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_poweredNumbers_add_zero {θ : ℝ} (hθ : θ < 1 / 2) :
    ProbabilityTheory.HasAsymptoticDensity (poweredNumbers θ + poweredNumbers θ) 0 := by
  by_cases hθ0 : θ ≤ 0
  · rw [poweredNumbers_add_eq_singleton_two_of_nonpos hθ0]
    exact ProbabilityTheory.hasAsymptoticDensity_singleton 2
  · push Not at hθ0
    let ε : ℝ := (1 / 2 - θ) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    obtain ⟨C, hC_pos, hC⟩ := exists_poweredNumberCount_le_mul_rpow hθ0 hε
    rw [PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
    have hy : 0 < 1 / 2 - θ := sub_pos.mpr hθ
    have hlim : Filter.Tendsto (fun N : ℕ ↦ C ^ 2 * (N : ℝ) ^ (-(1 / 2 - θ)))
        Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).const_mul (C ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun N ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hpref : (Dynamics.prefixCardIcc (poweredNumbers θ + poweredNumbers θ) N : ℝ) ≤
        (poweredNumberCount θ N : ℝ) ^ 2 := by
      exact_mod_cast prefixCardIcc_poweredNumbers_add_le_sq θ N
    have hcount_sq : (poweredNumberCount θ N : ℝ) ^ 2 ≤ C ^ 2 * (N : ℝ) ^ (2 * (θ + ε)) := by
      have hcount := hC (N : ℝ) hN_ge1
      calc
        (poweredNumberCount θ N : ℝ) ^ 2 ≤ (C * (N : ℝ) ^ (θ + ε)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcount 2
        _ = C ^ 2 * ((N : ℝ) ^ (θ + ε)) ^ (2 : ℕ) := by ring
        _ = C ^ 2 * (N : ℝ) ^ (2 * (θ + ε)) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ (θ + ε)) 2, ← Real.rpow_mul hN_pos.le]
          ring_nf
    calc
      (Dynamics.prefixCardIcc (poweredNumbers θ + poweredNumbers θ) N : ℝ) / (N : ℝ)
        ≤ (C ^ 2 * (N : ℝ) ^ (2 * (θ + ε))) / (N : ℝ) :=
          div_le_div_of_nonneg_right (hpref.trans hcount_sq) hN_pos.le
      _ = C ^ 2 * ((N : ℝ) ^ (2 * (θ + ε)) * (N : ℝ) ^ (-1 : ℝ)) := by
          rw [mul_div_assoc, div_eq_mul_inv, Real.rpow_neg_one]
      _ = C ^ 2 * (N : ℝ) ^ (2 * (θ + ε) + (-1)) := by
          rw [← Real.rpow_add hN_pos]
      _ = C ^ 2 * (N : ℝ) ^ (-(1 / 2 - θ)) := by
          congr 2
          dsimp [ε]
          ring

/-- For $\theta < 1 / 2$, it is false that all sufficiently large natural numbers belong to
$\mathcal{A}(\theta) + \mathcal{A}(\theta)$. -/
theorem not_eventually_mem_poweredNumbers_add {θ : ℝ} (hθ : θ < 1 / 2) :
    ¬ ∀ᶠ n : ℕ in Filter.atTop, n ∈ poweredNumbers θ + poweredNumbers θ := by
  intro hev
  have h1 := hasAsymptoticDensity_one_of_eventually_mem hev
  have h0 := hasAsymptoticDensity_poweredNumbers_add_zero hθ
  have heq : (1 : ℝ) = 0 := h1.unique h0
  norm_num at heq

/-- For every $\theta < 1 / 2$, infinitely many natural numbers fail to belong to
$\mathcal{A}(\theta) + \mathcal{A}(\theta)$. -/
theorem infinite_compl_poweredNumbers_add {θ : ℝ} (hθ : θ < 1 / 2) :
    (poweredNumbers θ + poweredNumbers θ)ᶜ.Infinite := by
  have h1 : ProbabilityTheory.HasAsymptoticDensity (poweredNumbers θ + poweredNumbers θ)ᶜ 1 := by
    simpa using (hasAsymptoticDensity_poweredNumbers_add_zero hθ).compl
  exact h1.infinite_of_pos zero_lt_one

/-- Away from the critical exponent $\theta = 1 / 2$, all sufficiently large natural numbers belong
to $\mathcal{A}(\theta) + \mathcal{A}(\theta)$ if and only if $\theta > 1 / 2$. -/
theorem eventually_mem_poweredNumbers_add_iff_of_ne_half {θ : ℝ} (hθ : θ ≠ 1 / 2) :
    (∀ᶠ n : ℕ in Filter.atTop, n ∈ poweredNumbers θ + poweredNumbers θ) ↔ 1 / 2 < θ := by
  refine ⟨fun hev ↦ ?_, eventually_mem_poweredNumbers_add⟩
  rcases lt_trichotomy θ (1 / 2) with hlt | heq | hgt
  · exact (not_eventually_mem_poweredNumbers_add hlt hev).elim
  · exact (hθ heq).elim
  · exact hgt

/-! ### Open Log-Power and Iterated-Logarithmic Conjectures Near $\theta = 1 / 2$ -/

/-- Brüdern and Robert's log-power binary representation conjecture with exponent
$\gamma \in \mathbb{R}$: every sufficiently large natural number $n$ admits a representation
$n = m_1 + m_2$ with $m_1, m_2 \ge 2$ and $\mathrm{rad}(m_j) \le \sqrt{m_j}\,(\log m_j)^\gamma$
for $j = 1, 2$. -/
def LogConjecture (γ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ n = m₁ + m₂ ∧
    ((radical m₁ : ℕ) : ℝ) ≤ Real.sqrt m₁ * (Real.log m₁) ^ γ ∧
    ((radical m₂ : ℕ) : ℝ) ≤ Real.sqrt m₂ * (Real.log m₂) ^ γ

/-- Explicit unfolding formula for `LogConjecture`. -/
theorem logConjecture_def (γ : ℝ) :
    LogConjecture γ =
      (∀ᶠ n : ℕ in Filter.atTop, ∃ m₁ m₂ : ℕ, 2 ≤ m₁ ∧ 2 ≤ m₂ ∧ n = m₁ + m₂ ∧
        ((radical m₁ : ℕ) : ℝ) ≤ Real.sqrt m₁ * (Real.log m₁) ^ γ ∧
        ((radical m₂ : ℕ) : ℝ) ≤ Real.sqrt m₂ * (Real.log m₂) ^ γ) := by
  rfl

/-- At $\gamma = 0$, `LogConjecture 0` implies that all sufficiently large natural numbers belong to
the critical sumset $\mathcal{A}(1 / 2) + \mathcal{A}(1 / 2)$. -/
theorem eventually_mem_poweredNumbers_half_add_of_logConjecture_zero
    (h : LogConjecture 0) :
    ∀ᶠ n : ℕ in Filter.atTop, n ∈ poweredNumbers (1 / 2) + poweredNumbers (1 / 2) := by
  rw [logConjecture_def] at h
  refine h.mono fun n hn ↦ ?_
  rcases hn with ⟨m₁, m₂, hm₁, hm₂, hsum, hrad₁, hrad₂⟩
  rw [Real.rpow_zero, mul_one, Real.sqrt_eq_rpow] at hrad₁ hrad₂
  exact mem_poweredNumbers_add_iff.mpr
    ⟨m₁, mem_poweredNumbers_iff.mpr ⟨by omega, hrad₁⟩,
      m₂, mem_poweredNumbers_iff.mpr ⟨by omega, hrad₂⟩, hsum.symm⟩

/-- Brüdern and Robert's tightened iterated-logarithmic conjecture: every sufficiently large
natural number $n$ admits a representation $n = m_1 + m_2$ with $m_1, m_2 \ge 3$ (so that
$e < m_j$, hence $\log m_j > 1$ and $\log \log m_j > 0$) and
$\mathrm{rad}(m_j) \le \sqrt{m_j}\,\exp(-\sqrt{\log m_j / \log \log m_j})$ for $j = 1, 2$. -/
def IteratedLogConjecture : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∃ m₁ m₂ : ℕ, 3 ≤ m₁ ∧ 3 ≤ m₂ ∧ n = m₁ + m₂ ∧
    ((radical m₁ : ℕ) : ℝ) ≤
      Real.sqrt m₁ * Real.exp (-Real.sqrt (Real.log m₁ / Real.log (Real.log m₁))) ∧
    ((radical m₂ : ℕ) : ℝ) ≤
      Real.sqrt m₂ * Real.exp (-Real.sqrt (Real.log m₂ / Real.log (Real.log m₂)))

/-- Explicit unfolding formula for `IteratedLogConjecture`. -/
theorem iteratedLogConjecture_def :
    IteratedLogConjecture =
      (∀ᶠ n : ℕ in Filter.atTop, ∃ m₁ m₂ : ℕ, 3 ≤ m₁ ∧ 3 ≤ m₂ ∧ n = m₁ + m₂ ∧
        ((radical m₁ : ℕ) : ℝ) ≤
          Real.sqrt m₁ * Real.exp (-Real.sqrt (Real.log m₁ / Real.log (Real.log m₁))) ∧
        ((radical m₂ : ℕ) : ℝ) ≤
          Real.sqrt m₂ * Real.exp (-Real.sqrt (Real.log m₂ / Real.log (Real.log m₂)))) := by
  rfl

/-- Since $\exp(-\sqrt{\log m / \log \log m}) \le 1 = (\log m)^0$, the iterated-logarithmic
conjecture implies the $\gamma = 0$ case of the log-power conjecture. -/
theorem logConjecture_zero_of_iteratedLogConjecture
    (h : IteratedLogConjecture) :
    LogConjecture 0 := by
  rw [iteratedLogConjecture_def] at h
  rw [logConjecture_def]
  refine h.mono fun n hn ↦ ?_
  rcases hn with ⟨m₁, m₂, hm₁, hm₂, hsum, hrad₁, hrad₂⟩
  have hexp₁ : Real.exp (-Real.sqrt (Real.log m₁ / Real.log (Real.log m₁))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hexp₂ : Real.exp (-Real.sqrt (Real.log m₂ / Real.log (Real.log m₂))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  refine ⟨m₁, m₂, by omega, by omega, hsum, ?_, ?_⟩
  · rw [Real.rpow_zero, mul_one]
    exact hrad₁.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp₁)
  · rw [Real.rpow_zero, mul_one]
    exact hrad₂.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp₂)

/-- Unconditional verification of `LogConjecture γ` for every `γ > 0`: since both constructed
summands `firstSummand n` and `secondSummand n` grow on the scale $\sqrt{n}$, for sufficiently
large $n$ one has $C \le (\log m_j)^\gamma$ ($j = 1, 2$), so Theorem A implies
$\mathrm{rad}(m_j) \le \sqrt{m_j}\,(\log m_j)^\gamma$. -/
theorem logConjecture_of_pos {γ : ℝ} (hγ : 0 < γ) : LogConjecture γ := by
  rw [logConjecture_def]
  let M : ℝ := Real.exp (const ^ (1 / γ))
  have hC_pos : 0 < const := const_pos
  have hconst_le : ∀ {m : ℕ}, M ≤ (m : ℝ) → const ≤ (Real.log m) ^ γ := by
    intro m hm
    have hlog_ge : const ^ (1 / γ) ≤ Real.log m := by
      rw [← Real.log_exp (const ^ (1 / γ))]
      exact Real.log_le_log (Real.exp_pos _) hm
    calc
      const = (const ^ (1 / γ)) ^ γ := by
        rw [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hγ.ne', Real.rpow_one]
      _ ≤ (Real.log m) ^ γ := Real.rpow_le_rpow (by positivity) hlog_ge hγ.le
  filter_upwards [Filter.eventually_ge_atTop 7, eventually_le_firstSummand M,
    eventually_le_secondSummand M] with n hn7 huM hvM
  refine ⟨firstSummand n, secondSummand n, two_le_firstSummand hn7, two_le_secondSummand hn7,
    (firstSummand_add_secondSummand hn7).symm, ?_, ?_⟩
  · exact (radical_firstSummand_le_const_mul_sqrt hn7).trans
      ((mul_le_mul_of_nonneg_right (hconst_le huM) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))
  · exact (radical_secondSummand_le_const_mul_sqrt hn7).trans
      ((mul_le_mul_of_nonneg_right (hconst_le hvM) (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

end Papers.arxiv_2306_12431
