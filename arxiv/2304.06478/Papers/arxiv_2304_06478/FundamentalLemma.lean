module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Ben-Ari, Rinaldo B. Schinazi, "Can a
   single migrant per generation rescue a dying population?", arXiv:2304.06478,
   https://arxiv.org/abs/2304.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06478.BinomialTail
public import Papers.arxiv_2304_06478.Defs

/-!
# Safe Upward-Step Probabilities, Master Formula, and the Fundamental Lemma

This module formalizes the mortality-ratio regularity analysis, the safe upward-step event
$S_{l, k}$, the first-step master equation, and the fundamental bootstrapping estimate for the
population rescue Markov chain of Ben-Ari and Schinazi (`arXiv:2304.06478v1`, Sections 3.2 and
6.2).

Given a mortality sequence `c : ℕ+ → unitInterval` with `0 < c l < 1` for all `l : ℕ+`, let `X`
be the canonical coordinate chain under `markovChainLaw (Measure.dirac l) (migrantKernel c)` and
let `Y_m = pathDrop X m` be the generation drops satisfying $X_m = X_{m - 1} - Y_m + 1$. For
$k \in \mathbb{N}$ and $l \in \mathbb{N}_+$, the safe upward-step event $S_{l, k}$
(`stepUpSafeEvent k l`) consists of all trajectories that reach $l + 1$ before any generation drop
$Y_m$ ($m \ge 1$) exceeds $k$.

Conditioning on the first generation drop $Z_l \sim \mathrm{Bin}(l, c(l))$ and applying the strong
Markov property across the skip-free upward ladder from $l + 1 - i$ to $l + 1$ yields the master
identity (`stepUpSafeProb_eq_sum`): for $k \le l$,
$$\mathbb{P}_l(S_{l, k}) = \mathbb{P}(Z_l = 0)
  + \sum_{i = 1}^k \mathbb{P}(Z_l = i) \prod_{h = 0}^{i - 1} \mathbb{P}_{l - h}(S_{l - h, k}).$$
When $\lim_{l \to \infty} l c(l) = 0$ and $\limsup_{m \to \infty} c(m) / c(m + 1) < \infty$,
bootstrapping this identity across nested level windows $\mathcal{L}_0 \le \dots \le \mathcal{L}_k
= l$ yields a constant $H_k > 0$ such that $\mathbb{P}_l(S_{l, k}) \ge 1 - H_k (l c(l))^{k + 1}$
for every $l \ge k$.

## Main declarations

* `Papers.«arxiv-2304.06478».limsup_ofReal_div_lt_top_iff`: characterization of the `ℝ≥0∞`-valued
  mortality-ratio regularity condition $\limsup_{k \to \infty} c(k) / c(k + 1) < \infty$ by
  eventual real upper bounds.
* `Papers.«arxiv-2304.06478».exists_forall_le_mul_succ_of_limsup_lt_top`,
  `Papers.«arxiv-2304.06478».mul_le_pow_mul_of_sub_le`: global adjacent-ratio bound
  $c(k) \le R c(k + 1)$ ($R \ge 1$) and bounded-window comparison $m c(m) \le R^D l c(l)$ when
  $l - m \le D$.
* `Papers.«arxiv-2304.06478».exists_one_add_mul_binomialTailFactor_le`: uniform upper bound on
  $1 + m c(m) f(m)$ when $\lim_{k \to \infty} k c(k) = 0$.
* `Papers.«arxiv-2304.06478».stepUpSafeEvent`, `Papers.«arxiv-2304.06478».stepUpSafeProb`: the safe
  upward-step event $S_{l, k}$ and its probability under
  `markovChainLaw (Measure.dirac l) (migrantKernel c)`, together with
  `mem_stepUpSafeEvent_iff_hittingAfter` and `measurableSet_stepUpSafeEvent`.
* `Papers.«arxiv-2304.06478».stepUpSafeProb_eq_sum`,
  `Papers.«arxiv-2304.06478».stepUpSafeProb_ge_sum_of_le`: the exact master equation for
  $\mathbb{P}_l(S_{l, k})$ ($k \le l$) and its truncated lower bound.
* `Papers.«arxiv-2304.06478».exists_stepUpSafeProb_ge`,
  `Papers.«arxiv-2304.06478».exists_stepUpSafeEvent_real_ge`,
  `Papers.«arxiv-2304.06478».exists_stepUpSafeEvent_real_ge_of_tendsto_ofReal_zero`: sharp
  polynomial survival lower bound $\mathbb{P}_l(S_{l, k}) \ge 1 - H (l c(l))^{k + 1}$ for all
  $l \ge k$.

## Source correspondence

* `main.tex`:
  * Section 3.2 (`\label{eq:regularity}`): `limsup_ofReal_div_lt_top_iff`,
    `exists_forall_le_mul_succ_of_limsup_lt_top`, `mul_le_pow_mul_of_sub_le`.
  * Section 6.2, lines 592 and 619 (boundedness of $1 + m c(m) f(m)$):
    `exists_one_add_mul_binomialTailFactor_le`.
  * Section 3.2, line 293 ($S_{l, k}$): `stepUpSafeEvent`, `stepUpSafeProb`,
    `mem_stepUpSafeEvent_iff_hittingAfter`, `measurableSet_stepUpSafeEvent`.
  * Section 6.2 (`\label{eq:master}` and line 598): `stepUpSafeProb_eq_sum`,
    `stepUpSafeProb_ge_sum_of_le`.
  * Section 3.2 and Section 6.2 (`\label{lem:fundamental}`): `exists_stepUpSafeProb_ge`,
    `exists_stepUpSafeEvent_real_ge`, `exists_stepUpSafeEvent_real_ge_of_tendsto_ofReal_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_06478

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat BigOperators Topology unitInterval Papers.arxiv_2304_06478

/-! ### 1. Mortality-ratio regularity and binomial tail-factor boundedness -/

/-- Finiteness of the `ℝ≥0∞`-valued `limsup` of consecutive mortality ratios `c(k) / c(k + 1)` is
equivalent to an eventual finite real upper bound. -/
theorem limsup_ofReal_div_lt_top_iff {c : ℕ+ → unitInterval} :
    limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop < ∞ ↔
      ∃ M : ℝ, ∀ᶠ k : ℕ+ in atTop, (c k : ℝ) / (c (k + 1) : ℝ) ≤ M := by
  constructor
  · intro h
    set L : ℝ≥0∞ := limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop
    have hL1_lt_top : L + 1 < ∞ := ENNReal.add_lt_top.mpr ⟨h, ENNReal.one_lt_top⟩
    have hL_lt : L < L + 1 := ENNReal.lt_add_right h.ne one_ne_zero
    refine ⟨(L + 1).toReal, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hL_lt] with k hk
    exact (ENNReal.ofReal_le_iff_le_toReal hL1_lt_top.ne).mp hk.le
  · rintro ⟨M, hM⟩
    have hle : limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop ≤
        ENNReal.ofReal M := by
      refine limsup_le_of_le ⟨0, fun _ _ ↦ bot_le⟩ ?_
      filter_upwards [hM] with k hk
      exact ENNReal.ofReal_le_ofReal hk
    exact hle.trans_lt ENNReal.ofReal_lt_top

private lemma finite_pnat_le (K : ℕ+) : ({k : ℕ+ | k ≤ K} : Set ℕ+).Finite := by
  refine ((Set.finite_Iic (K : ℕ)).preimage PNat.coe_injective.injOn).subset fun k hk ↦ ?_
  exact hk

/-- When `0 < c k < 1` for every `k : ℕ+` and `limsup (c k / c (k + 1)) < ∞`, there exists a global
constant `R ≥ 1` such that `c k ≤ R * c (k + 1)` for all `k : ℕ+`. -/
theorem exists_forall_le_mul_succ_of_limsup_lt_top {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hreg : limsup (fun k : ℕ+ ↦ ENNReal.ofReal ((c k : ℝ) / (c (k + 1) : ℝ))) atTop < ∞) :
    ∃ R ≥ (1 : ℝ), ∀ k : ℕ+, (c k : ℝ) ≤ R * (c (k + 1) : ℝ) := by
  obtain ⟨M, hM⟩ := limsup_ofReal_div_lt_top_iff.mp hreg
  obtain ⟨K, hK⟩ := eventually_atTop.mp hM
  obtain ⟨M₀, hM₀⟩ :=
    ((finite_pnat_le K).image fun k : ℕ+ ↦ (c k : ℝ) / (c (k + 1) : ℝ)).bddAbove
  refine ⟨max 1 (max M M₀), le_max_left _ _, fun k ↦ ?_⟩
  have hpos : 0 < (c (k + 1) : ℝ) := (hc (k + 1)).1
  rw [← div_le_iff₀ hpos]
  by_cases hk : K ≤ k
  · exact (hK k hk).trans ((le_max_left M M₀).trans (le_max_right 1 _))
  · have hle : k ≤ K := le_of_not_ge hk
    exact (hM₀ ⟨k, hle, rfl⟩).trans ((le_max_right M M₀).trans (le_max_right 1 _))

private lemma apply_le_pow_mul_of_step {c : ℕ+ → unitInterval} {R : ℝ} (hR : 1 ≤ R)
    (hstep : ∀ k : ℕ+, (c k : ℝ) ≤ R * (c (k + 1) : ℝ)) :
    ∀ (d : ℕ) {m l : ℕ+}, (m : ℕ) + d = (l : ℕ) → (c m : ℝ) ≤ R ^ d * (c l : ℝ)
  | 0, m, l, h => by
    have hml : m = l := PNat.eq (by omega)
    subst hml
    simp
  | d + 1, m, l, h => by
    have h1 : ((m + 1 : ℕ+) : ℕ) + d = (l : ℕ) := by
      rw [PNat.add_coe, PNat.one_coe]
      omega
    have ih := apply_le_pow_mul_of_step hR hstep d h1
    have hR0 : 0 ≤ R := zero_le_one.trans hR
    calc
      (c m : ℝ) ≤ R * (c (m + 1) : ℝ) := hstep m
      _ ≤ R * (R ^ d * (c l : ℝ)) := mul_le_mul_of_nonneg_left ih hR0
      _ = R ^ (d + 1) * (c l : ℝ) := by rw [pow_succ']; ring

/-- Bounded-window comparison for `m * c(m)`: if `1 ≤ R` and `c k ≤ R * c (k + 1)` for all `k`,
then `m ≤ l` and `l - m ≤ D` imply `m * c(m) ≤ R ^ D * (l * c(l))`. -/
theorem mul_le_pow_mul_of_sub_le {c : ℕ+ → unitInterval} {R : ℝ} (hR : 1 ≤ R)
    (hstep : ∀ k : ℕ+, (c k : ℝ) ≤ R * (c (k + 1) : ℝ)) {m l : ℕ+} {D : ℕ}
    (hml : m ≤ l) (hD : (l : ℕ) - (m : ℕ) ≤ D) :
    (m : ℝ) * (c m : ℝ) ≤ R ^ D * ((l : ℝ) * (c l : ℝ)) := by
  have hm_le_l : (m : ℕ) ≤ (l : ℕ) := hml
  have hc_le : (c m : ℝ) ≤ R ^ ((l : ℕ) - (m : ℕ)) * (c l : ℝ) :=
    apply_le_pow_mul_of_step hR hstep ((l : ℕ) - (m : ℕ)) (Nat.add_sub_of_le hm_le_l)
  have hpow : R ^ ((l : ℕ) - (m : ℕ)) ≤ R ^ D := pow_le_pow_right₀ hR hD
  have hc_le_D : (c m : ℝ) ≤ R ^ D * (c l : ℝ) :=
    hc_le.trans (mul_le_mul_of_nonneg_right hpow (c l).2.1)
  have hm_cast : (m : ℝ) ≤ (l : ℝ) := by exact_mod_cast hm_le_l
  have hR_nn : 0 ≤ R ^ D * (c l : ℝ) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hR) D) (c l).2.1
  calc
    (m : ℝ) * (c m : ℝ) ≤ (m : ℝ) * (R ^ D * (c l : ℝ)) :=
      mul_le_mul_of_nonneg_left hc_le_D (Nat.cast_nonneg _)
    _ ≤ (l : ℝ) * (R ^ D * (c l : ℝ)) :=
      mul_le_mul_of_nonneg_right hm_cast hR_nn
    _ = R ^ D * ((l : ℝ) * (c l : ℝ)) := by ring

private lemma binomialTailFactor_le_exp_three_mul {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 2)
    (m : ℕ) : binomialTailFactor p m ≤ exp (3 * ((m : ℝ) * (p : ℝ))) := by
  rw [binomialTailFactor_def]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p_ge : 1 / 2 ≤ 1 - (p : ℝ) := by linarith
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have hinv_eq : (1 - (p : ℝ))⁻¹ = 1 + (p : ℝ) / (1 - (p : ℝ)) := by
    field_simp [h1p_pos.ne']
    ring
  have hdiv_le : (p : ℝ) / (1 - (p : ℝ)) ≤ 2 * (p : ℝ) :=
    (div_le_iff₀ h1p_pos).mpr (by nlinarith)
  have hinv_le : (1 - (p : ℝ))⁻¹ ≤ exp (2 * (p : ℝ)) := by
    rw [hinv_eq]
    exact (by linarith [add_one_le_exp ((p : ℝ) / (1 - (p : ℝ)))] :
      1 + (p : ℝ) / (1 - (p : ℝ)) ≤ exp ((p : ℝ) / (1 - (p : ℝ)))).trans
      (exp_le_exp.mpr hdiv_le)
  have hpow_le : ((1 - (p : ℝ)) ^ m)⁻¹ ≤ exp (2 * ((m : ℝ) * (p : ℝ))) := by
    rw [← inv_pow]
    calc
      ((1 - (p : ℝ))⁻¹) ^ m ≤ (exp (2 * (p : ℝ))) ^ m :=
        pow_le_pow_left₀ (inv_nonneg.mpr h1p_pos.le) hinv_le m
      _ = exp (2 * ((m : ℝ) * (p : ℝ))) := by rw [← exp_nat_mul]; ring_nf
  calc
    exp ((m : ℝ) * (p : ℝ)) * ((1 - (p : ℝ)) ^ m)⁻¹
      ≤ exp ((m : ℝ) * (p : ℝ)) * exp (2 * ((m : ℝ) * (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_le (exp_pos _).le
    _ = exp (3 * ((m : ℝ) * (p : ℝ))) := by rw [← exp_add]; ring_nf

/-- When `0 < c k < 1` for all `k : ℕ+` and `k * c k → 0`, the upper-tail amplification quantity
`1 + m * c m * binomialTailFactor (c m) m` is uniformly bounded above over all `m : ℕ+`. -/
theorem exists_one_add_mul_binomialTailFactor_le {c : ℕ+ → unitInterval}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ0 : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 0)) :
    ∃ B > (0 : ℝ), ∀ m : ℕ+, 1 + (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ) ≤ B := by
  have hc0 : Tendsto (fun k : ℕ+ ↦ (c k : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (c k).2.1) (fun k ↦ ?_) hρ0
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    nlinarith [(c k).2.1]
  have hev : ∀ᶠ m : ℕ+ in atTop, (c m : ℝ) ≤ 1 / 2 ∧ (m : ℝ) * (c m : ℝ) ≤ 1 := by
    filter_upwards [hc0.eventually_lt_const (by positivity : (0 : ℝ) < 1 / 2),
      hρ0.eventually_lt_const one_pos] with m hm1 hm2
    exact ⟨hm1.le, hm2.le⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  obtain ⟨B₀, hB₀⟩ := ((finite_pnat_le M).image
    fun m : ℕ+ ↦ 1 + (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ)).bddAbove
  have hall (m : ℕ+) :
      1 + (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ) ≤ max (1 + exp 3) B₀ := by
    by_cases hm : M ≤ m
    · obtain ⟨hcm, hmc⟩ := hM m hm
      have htf : binomialTailFactor (c m) (m : ℕ) ≤ exp 3 :=
        (binomialTailFactor_le_exp_three_mul hcm (m : ℕ)).trans (exp_le_exp.mpr (by linarith))
      have hprod : (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ) ≤ exp 3 := by
        have hmc0 : 0 ≤ (m : ℝ) * (c m : ℝ) := mul_nonneg (Nat.cast_nonneg _) (c m).2.1
        have htf0 : 0 ≤ binomialTailFactor (c m) (m : ℕ) :=
          zero_le_one.trans (one_le_binomialTailFactor (hc m).2 (m : ℕ))
        calc
          (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ) ≤ 1 * exp 3 :=
            mul_le_mul hmc htf htf0 zero_le_one
          _ = exp 3 := one_mul _
      exact (add_le_add_right hprod 1).trans (by rw [add_comm]; exact le_max_left _ _)
    · exact (hB₀ ⟨m, le_of_not_ge hm, rfl⟩).trans (le_max_right _ _)
  have h1_pos :
      0 < 1 + ((1 : ℕ+) : ℝ) * (c 1 : ℝ) * binomialTailFactor (c 1) ((1 : ℕ+) : ℕ) := by
    have hc1 : 0 < (c 1 : ℝ) := (hc 1).1
    have htf1 : 0 < binomialTailFactor (c 1) ((1 : ℕ+) : ℕ) :=
      zero_lt_one.trans_le (one_le_binomialTailFactor (hc 1).2 ((1 : ℕ+) : ℕ))
    have h1_cast : (0 : ℝ) < ((1 : ℕ+) : ℝ) := Nat.cast_pos.mpr (1 : ℕ+).pos
    positivity
  exact ⟨max (1 + exp 3) B₀, h1_pos.trans_le (hall 1), hall⟩

/-! ### 2. Safe upward-step event $S_{l, k}$ and hitting-time characterization -/

private def reachSafeEvent (k : ℕ) (b : ℕ+) : Set (ℕ → ℕ+) :=
  {ω | ∃ N : ℕ, ω N = b ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N → pathDrop ω m ≤ k}

/-- The safe upward-step event $S_{l, k}$ on path space `ℕ → ℕ+`: the coordinate process reaches
`l + 1` at some time `N` with all generation drops `pathDrop ω m` (`1 ≤ m ≤ N`) at most `k`. -/
def stepUpSafeEvent (k : ℕ) (l : ℕ+) : Set (ℕ → ℕ+) :=
  {ω | ∃ N : ℕ, ω N = l + 1 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N → pathDrop ω m ≤ k}

theorem stepUpSafeEvent_def (k : ℕ) (l : ℕ+) :
    stepUpSafeEvent k l =
      {ω | ∃ N : ℕ, ω N = l + 1 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N → pathDrop ω m ≤ k} := by rfl

@[simp, grind =]
theorem mem_stepUpSafeEvent_iff {k : ℕ} {l : ℕ+} {ω : ℕ → ℕ+} :
    ω ∈ stepUpSafeEvent k l ↔
      ∃ N : ℕ, ω N = l + 1 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ N → pathDrop ω m ≤ k := Iff.rfl

private lemma stepUpSafeEvent_eq_reachSafeEvent (k : ℕ) (l : ℕ+) :
    stepUpSafeEvent k l = reachSafeEvent k (l + 1) := rfl

private lemma mem_reachSafeEvent_iff_hittingAfter {k : ℕ} {b : ℕ+} {ω : ℕ → ℕ+} :
    ω ∈ reachSafeEvent k b ↔
      hittingAfter (fun n w ↦ w n) {b} 0 ω <
        hittingAfter (fun n w ↦ pathDrop w n) (Set.Ioi k) 1 ω := by
  set τ₁ := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {b} 0
  set τ₂ := hittingAfter (fun n (w : ℕ → ℕ+) ↦ pathDrop w n) (Set.Ioi k) 1
  constructor
  · rintro ⟨N, hN, hdrop⟩
    have hτ₁ : τ₁ ω ≤ (N : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le N) (Set.mem_singleton_iff.mpr hN)
    have hτ₂ : (N : WithTop ℕ) < τ₂ ω := by
      by_contra hle
      push Not at hle
      obtain ⟨m, ⟨hm1, hmN⟩, hgt⟩ := hittingAfter_le_iff.mp hle
      exact (hdrop m hm1 hmN).not_gt hgt
    exact hτ₁.trans_lt hτ₂
  · intro hlt
    have hne : τ₁ ω ≠ ⊤ := ne_top_of_lt hlt
    have hmem : ω (τ₁ ω).untopA = b :=
      Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne)
    obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp hne
    have huntop : (τ₁ ω).untopA = N := by rw [← hN]; rfl
    refine ⟨N, huntop ▸ hmem, fun m hm1 hmN ↦ ?_⟩
    have hm_lt : (m : WithTop ℕ) < τ₂ ω :=
      (WithTop.coe_le_coe.mpr hmN).trans_lt (hN.symm ▸ hlt)
    exact not_lt.mp (notMem_of_lt_hittingAfter hm_lt hm1)

/-- Pointwise equivalence between `stepUpSafeEvent k l` and hitting `{l + 1}` strictly before
`pathDrop` enters `(k, ∞)` at any positive time `m ≥ 1`. -/
theorem mem_stepUpSafeEvent_iff_hittingAfter {k : ℕ} {l : ℕ+} {ω : ℕ → ℕ+} :
    ω ∈ stepUpSafeEvent k l ↔
      hittingAfter (fun n w ↦ w n) {l + 1} 0 ω <
        hittingAfter (fun n w ↦ pathDrop w n) (Set.Ioi k) 1 ω :=
  mem_reachSafeEvent_iff_hittingAfter

private lemma adapted_pathDrop :
    Adapted (Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)) (fun n ω ↦ pathDrop ω n) := by
  intro n
  cases n with
  | zero => exact measurable_const
  | succ m =>
    have hm1 : Measurable[Filtration.piLE (m + 1)] fun ω : ℕ → ℕ+ ↦ (ω m : ℕ) :=
      Measurable.of_discrete.comp
        ((Filtration.adapted_piLE m).mono ((Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)).mono m.le_succ)
          le_rfl)
    have hm2 : Measurable[Filtration.piLE (m + 1)] fun ω : ℕ → ℕ+ ↦ (ω (m + 1) : ℕ) :=
      Measurable.of_discrete.comp (Filtration.adapted_piLE (m + 1))
    exact (hm1.add_const 1).sub hm2

private lemma measurableSet_stoppingTime_reachSafeEvent (k : ℕ) (b : ℕ+) :
    MeasurableSet[((Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ+)).isStoppingTime_hittingAfter
      (n := 0) (measurableSet_singleton b)).measurableSpace]
      (reachSafeEvent k b) := by
  let hτ := (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ+)).isStoppingTime_hittingAfter
    (n := 0) (measurableSet_singleton b)
  let hσ := adapted_pathDrop.isStoppingTime_hittingAfter
    (n := 1) (.of_discrete : MeasurableSet (Set.Ioi k))
  have hcompl : MeasurableSet[hτ.measurableSpace]
      {ω : ℕ → ℕ+ | hittingAfter (fun n w ↦ pathDrop w n) (Set.Ioi k) 1 ω ≤
        hittingAfter (fun n w ↦ w n) {b} 0 ω}ᶜ :=
    (hσ.measurableSet_stopping_time_le hτ).compl
  convert hcompl using 1
  ext ω
  simp only [mem_reachSafeEvent_iff_hittingAfter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]

private lemma measurableSet_reachSafeEvent (k : ℕ) (b : ℕ+) :
    MeasurableSet (reachSafeEvent k b) :=
  ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ+)).isStoppingTime_hittingAfter (n := 0)
    (measurableSet_singleton b)).measurableSpace_le _
    (measurableSet_stoppingTime_reachSafeEvent k b)

/-- `stepUpSafeEvent k l` is a measurable subset of path space `ℕ → ℕ+`. -/
theorem measurableSet_stepUpSafeEvent (k : ℕ) (l : ℕ+) : MeasurableSet (stepUpSafeEvent k l) :=
  measurableSet_reachSafeEvent k (l + 1)

/-- Probability of `stepUpSafeEvent k l` under the Markov chain started at `l` with transition
kernel `migrantKernel c`. -/
noncomputable def stepUpSafeProb (c : ℕ+ → unitInterval) (k : ℕ) (l : ℕ+) : ℝ :=
  (markovChainLaw (Measure.dirac l) (migrantKernel c)).real (stepUpSafeEvent k l)

theorem stepUpSafeProb_def (c : ℕ+ → unitInterval) (k : ℕ) (l : ℕ+) :
    stepUpSafeProb c k l =
      (markovChainLaw (Measure.dirac l) (migrantKernel c)).real (stepUpSafeEvent k l) := by rfl

/-- `stepUpSafeProb c k l` is nonnegative. -/
theorem stepUpSafeProb_nonneg (c : ℕ+ → unitInterval) (k : ℕ) (l : ℕ+) :
    0 ≤ stepUpSafeProb c k l :=
  measureReal_nonneg

/-- `stepUpSafeProb c k l` is at most `1`. -/
theorem stepUpSafeProb_le_one (c : ℕ+ → unitInterval) (k : ℕ) (l : ℕ+) :
    stepUpSafeProb c k l ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-! ### 3. Upward ladder factorization and the master formula (`\label{eq:master}`) -/

private noncomputable def reachSafeProb (c : ℕ+ → unitInterval) (k : ℕ) (a b : ℕ+) : ℝ :=
  (markovChainLaw (Measure.dirac a) (migrantKernel c)).real (reachSafeEvent k b)

private lemma ae_apply_zero_markovChainLaw_dirac (c : ℕ+ → unitInterval) (a : ℕ+) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) (migrantKernel c), ω 0 = a := by
  rw [ae_iff]
  change markovChainLaw (Measure.dirac a) (migrantKernel c)
    ((fun ω : ℕ → ℕ+ ↦ ω 0) ⁻¹' ({a} : Set ℕ+)ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton a).compl,
    Measure.markovChainLaw_map_eval, pow_zero, Measure.dirac_bind (Kernel.measurable _),
    Kernel.one_def, Kernel.id_apply]
  simp

private lemma measure_eq_one_of_ae_mem {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : Set Ω} (hs : MeasurableSet s) (hae : ∀ᵐ ω ∂μ, ω ∈ s) :
    μ s = 1 := by
  have hcompl : μ sᶜ = 0 := ae_iff.mp hae
  have huniv := measure_add_measure_compl (μ := μ) hs
  rw [hcompl, add_zero, measure_univ] at huniv
  exact huniv

private lemma reachSafeProb_self (c : ℕ+ → unitInterval) (k : ℕ) (a : ℕ+) :
    reachSafeProb c k a a = 1 := by
  rw [reachSafeProb, Measure.real]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) (migrantKernel c), ω ∈ reachSafeEvent k a := by
    filter_upwards [ae_apply_zero_markovChainLaw_dirac c a] with ω hω0
    exact ⟨0, hω0, fun m hm1 hm0 ↦ absurd (hm1.trans hm0) (by omega)⟩
  rw [measure_eq_one_of_ae_mem (measurableSet_reachSafeEvent k a) hae, ENNReal.toReal_one]

private lemma exists_hit_of_step_le_add_one {ω : ℕ → ℕ+}
    (hstep : ∀ n : ℕ, ω (n + 1) ≤ ω n + 1) :
    ∀ (N : ℕ) {z : ℕ+}, ω 0 ≤ z → z ≤ ω N → ∃ j ≤ N, ω j = z
  | 0, z, h0, hN => ⟨0, le_rfl, le_antisymm h0 hN⟩
  | N + 1, z, h0, hN1 => by
    by_cases hz : z ≤ ω N
    · obtain ⟨j, hj, rfl⟩ := exists_hit_of_step_le_add_one hstep N h0 hz
      exact ⟨j, hj.trans N.le_succ, rfl⟩
    · have hgt : (ω N : ℕ) < (z : ℕ) := not_le.mp hz
      have hle1 : (ω (N + 1) : ℕ) ≤ (ω N : ℕ) + 1 := by
        simpa [PNat.add_coe] using (show (ω (N + 1) : ℕ) ≤ (ω N + 1 : ℕ+) from hstep N)
      have hz_le : (z : ℕ) ≤ (ω (N + 1) : ℕ) := hN1
      exact ⟨N + 1, le_rfl, PNat.eq (by omega)⟩

private lemma pathDrop_shift_iterate_succ (ω : ℕ → ℕ+) (T r : ℕ) :
    pathDrop ((shift ℕ+)^[T] ω) (r + 1) = pathDrop ω (r + T + 1) := by
  simp only [pathDrop_succ, shift_iterate_apply]
  have h : r + 1 + T = r + T + 1 := by omega
  rw [h]

private lemma reachSafeEvent_iff_stepUp_and_shift_of_lt {k : ℕ} {a b : ℕ+} (hab : a < b)
    {ω : ℕ → ℕ+} (h0 : ω 0 = a) (hstep : ∀ n : ℕ, ω (n + 1) ≤ ω n + 1) :
    ω ∈ reachSafeEvent k b ↔
      ω ∈ stepUpSafeEvent k a ∧
        stoppedValue (fun n ↦ (shift ℕ+)^[n])
          (hittingAfter (fun n w ↦ w n) {a + 1} 0) ω ∈ reachSafeEvent k b := by
  set τ := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {a + 1} 0
  set tDrop := hittingAfter (fun n (w : ℕ → ℕ+) ↦ pathDrop w n) (Set.Ioi k) 1
  constructor
  · rintro ⟨N, hN, hdrop⟩
    have ha1_le : a + 1 ≤ b := PNat.add_one_le_iff.mpr hab
    have h0_le : ω 0 ≤ a + 1 := by
      rw [h0]
      exact (PNat.lt_add_right a 1).le
    obtain ⟨j, hjN, hj_eq⟩ := exists_hit_of_step_le_add_one hstep N h0_le (hN ▸ ha1_le)
    have hτ_le_j : τ ω ≤ (j : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le j) (Set.mem_singleton_iff.mpr hj_eq)
    have hτ_ne_top : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hτ_le_j
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hτ_ne_top
    have hTN : T ≤ N := (WithTop.coe_le_coe.mp (hT ▸ hτ_le_j)).trans hjN
    have hωT : ω T = a + 1 := by
      have hm := Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hτ_ne_top)
      have huntop : (τ ω).untopA = T := by rw [← hT]; rfl
      exact huntop ▸ hm
    refine ⟨⟨T, hωT, fun m hm1 hmT ↦ hdrop m hm1 (hmT.trans hTN)⟩, ?_⟩
    simp only [stoppedValue, ← hT, WithTop.untopD_coe]
    refine ⟨N - T, ?_, fun m hm1 hmR ↦ ?_⟩
    · rw [shift_iterate_apply, Nat.sub_add_cancel hTN, hN]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      rw [pathDrop_shift_iterate_succ]
      exact hdrop (r + T + 1) (by omega) (by omega)
  · rintro ⟨hA, hB⟩
    have hlt : τ ω < tDrop ω := mem_stepUpSafeEvent_iff_hittingAfter.mp hA
    have hτ_ne_top : τ ω ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hτ_ne_top
    simp only [stoppedValue, ← hT, WithTop.untopD_coe] at hB
    obtain ⟨R, hR_eq, hR_drop⟩ := hB
    rw [shift_iterate_apply] at hR_eq
    refine ⟨R + T, hR_eq, fun m hm1 hmRT ↦ ?_⟩
    by_cases hmT : m ≤ T
    · have hm_lt : (m : WithTop ℕ) < tDrop ω :=
        (WithTop.coe_le_coe.mpr hmT).trans_lt (hT.symm ▸ hlt)
      exact not_lt.mp (notMem_of_lt_hittingAfter hm_lt hm1)
    · have hconv : m = (m - T - 1) + T + 1 := by omega
      rw [hconv, ← pathDrop_shift_iterate_succ]
      exact hR_drop (m - T - 1 + 1) (by omega) (by omega)

private lemma reachSafeProb_eq_mul_of_lt (c : ℕ+ → unitInterval) (k : ℕ) {a b : ℕ+}
    (hab : a < b) :
    reachSafeProb c k a b = stepUpSafeProb c k a * reachSafeProb c k (a + 1) b := by
  set P := markovChainLaw (Measure.dirac a) (migrantKernel c)
  let τ := hittingAfter (fun n (w : ℕ → ℕ+) ↦ w n) {a + 1} 0
  let hτ := (Filtration.adapted_piLE (X := fun _ : ℕ ↦ ℕ+)).isStoppingTime_hittingAfter
    (n := 0) (measurableSet_singleton (a + 1))
  let θ := stoppedValue (fun n ↦ (shift ℕ+)^[n]) τ
  have hA_meas : MeasurableSet[hτ.measurableSpace] (stepUpSafeEvent k a) :=
    measurableSet_stoppingTime_reachSafeEvent k (a + 1)
  have hA_fin : stepUpSafeEvent k a ∩ {ω | τ ω ≠ ⊤} = stepUpSafeEvent k a :=
    Set.inter_eq_self_of_subset_left fun ω hω ↦
      ne_top_of_lt (mem_stepUpSafeEvent_iff_hittingAfter.mp hω)
  have hy : ∀ ω ∈ stepUpSafeEvent k a ∩ {ω | τ ω ≠ ⊤},
      stoppedValue (fun n x ↦ x n) τ ω = a + 1 := by
    rintro ω ⟨_, hne⟩
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.mp hne
    have hm := Set.mem_singleton_iff.mp (hittingAfter_mem_set_of_ne_top hne)
    have huntop : (τ ω).untopA = T := by rw [← hT]; rfl
    simpa [stoppedValue, ← hT] using (huntop ▸ hm)
  have hsmul := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
    (Measure.dirac a) (migrantKernel c) hτ hA_meas hy
  have hθ : Measurable θ :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hτ.measurable'
  have hB : MeasurableSet (reachSafeEvent k b) := measurableSet_reachSafeEvent k b
  have heval := congrArg (fun μ ↦ μ (reachSafeEvent k b)) hsmul
  rw [Measure.map_apply hθ hB, Measure.restrict_apply (hθ hB), hA_fin,
    smul_apply, smul_eq_mul] at heval
  have hae_eq : reachSafeEvent k b =ᵐ[P] θ ⁻¹' reachSafeEvent k b ∩ stepUpSafeEvent k a := by
    filter_upwards [ae_apply_zero_markovChainLaw_dirac c a,
      ae_step_le_add_one_markovChainLaw (Measure.dirac a) c] with ω h0 hstep
    exact (reachSafeEvent_iff_stepUp_and_shift_of_lt hab h0 hstep).trans and_comm
  have hmeas_eq : P (reachSafeEvent k b) =
      P (stepUpSafeEvent k a) *
        markovChainLaw (Measure.dirac (a + 1)) (migrantKernel c) (reachSafeEvent k b) :=
    (measure_congr hae_eq).trans heval
  dsimp only [P] at hmeas_eq
  rw [reachSafeProb, stepUpSafeProb, reachSafeProb, Measure.real, Measure.real, Measure.real,
    hmeas_eq, ENNReal.toReal_mul]

private lemma reachSafeProb_migrantNextState_eq_prod (c : ℕ+ → unitInterval) (k : ℕ) (l : ℕ+) :
    ∀ {i : ℕ}, i ≤ (l : ℕ) →
      reachSafeProb c k (migrantNextState l i) (l + 1) =
        ∏ h ∈ Finset.range i, stepUpSafeProb c k ((l : ℕ) - h).toPNat'
  | 0, _ => by
    rw [migrantNextState_zero, reachSafeProb_self, Finset.prod_range_zero]
  | i + 1, hi => by
    have hi_lt : i < (l : ℕ) := by omega
    have hnext_eq : migrantNextState l (i + 1) = ((l : ℕ) - i).toPNat' := by
      apply PNat.eq
      rw [coe_migrantNextState_of_le hi, PNat.toPNat'_coe (by omega)]
      omega
    have hsucc_eq : migrantNextState l (i + 1) + 1 = migrantNextState l i := by
      apply PNat.eq
      rw [PNat.add_coe, PNat.one_coe, coe_migrantNextState_of_le hi,
        coe_migrantNextState_of_le hi_lt.le]
      omega
    have hlt : migrantNextState l (i + 1) < l + 1 := by
      rw [← PNat.coe_lt_coe, coe_migrantNextState_of_le hi, PNat.add_coe, PNat.one_coe]
      omega
    rw [reachSafeProb_eq_mul_of_lt c k hlt, hsucc_eq,
      reachSafeProb_migrantNextState_eq_prod c k l hi_lt.le, hnext_eq, Finset.prod_range_succ,
      mul_comm]

private lemma first_step_fiber_prob (c : ℕ+ → unitInterval) (k : ℕ) (l : ℕ+) {i : ℕ}
    (hi : i ≤ (l : ℕ)) :
    markovChainLaw (Measure.dirac l) (migrantKernel c)
        ({ω : ℕ → ℕ+ | ω 0 = l ∧ ω 1 = migrantNextState l i} ∩ stepUpSafeEvent k l) =
      if i ≤ k then
        Bin((l : ℕ), c l) {i} *
          markovChainLaw (Measure.dirac (migrantNextState l i)) (migrantKernel c)
            (reachSafeEvent k (l + 1))
      else 0 := by
  set P := markovChainLaw (Measure.dirac l) (migrantKernel c)
  set x₁ := migrantNextState l i
  set E : Set (ℕ → ℕ+) := {ω | ω 0 = l ∧ ω 1 = x₁}
  have hdrop1 {ω : ℕ → ℕ+} (hω : ω ∈ E) : pathDrop ω 1 = i := by
    rw [pathDrop_succ, hω.1, hω.2, coe_migrantNextState_of_le hi]
    omega
  split_ifs with hik
  · -- When `i ≤ k`, `ω ∈ stepUpSafeEvent k l ↔ shift ℕ+ ω ∈ reachSafeEvent k (l + 1)` on `E`.
    have hset_eq : E ∩ stepUpSafeEvent k l = E ∩ shift ℕ+ ⁻¹' reachSafeEvent k (l + 1) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      refine and_congr_right fun hω ↦ ⟨?_, ?_⟩
      · rintro ⟨N, hN, hdrop⟩
        have hN_ne : N ≠ 0 := by
          rintro rfl
          have hne : (l : ℕ) ≠ ((l + 1 : ℕ+) : ℕ) := by simp [PNat.add_coe]
          exact hne (congrArg PNat.val (hω.1.symm.trans hN))
        refine ⟨N - 1, ?_, fun m hm1 hmN ↦ ?_⟩
        · simp [shift_apply, Nat.sub_add_cancel (Nat.pos_of_ne_zero hN_ne), hN]
        · have hm_eq := pathDrop_shift_iterate_succ ω 1 (m - 1)
          simp only [Function.iterate_one, Nat.sub_add_cancel hm1] at hm_eq
          rw [hm_eq]
          exact hdrop (m + 1) (by omega) (by omega)
      · rintro ⟨R, hR, hdrop⟩
        refine ⟨R + 1, ?_, fun m hm1 hmR ↦ ?_⟩
        · simpa [shift_apply, Nat.add_comm] using hR
        · rcases eq_or_lt_of_le hm1 with rfl | hm2
          · rw [hdrop1 hω]; exact hik
          · have hm_eq := pathDrop_shift_iterate_succ ω 1 (m - 2)
            have hidx : m - 2 + 1 = m - 1 := by omega
            have hidx2 : m - 1 + 1 = m := by omega
            simp only [Function.iterate_one, hidx] at hm_eq
            rw [hidx2] at hm_eq
            rw [← hm_eq]
            exact hdrop (m - 1) (by omega) (by omega)
    let hτ1 := isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)) (1 : ℕ)
    have hE_piLE1 : MeasurableSet[Filtration.piLE 1] E := by
      have h0 : MeasurableSet[Filtration.piLE 1] {ω : ℕ → ℕ+ | ω 0 = l} :=
        ((Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)).mono (Nat.zero_le 1)) _
          ((measurableSet_singleton l).preimage (Filtration.adapted_piLE 0))
      have h1 : MeasurableSet[Filtration.piLE 1] {ω : ℕ → ℕ+ | ω 1 = x₁} :=
        (measurableSet_singleton x₁).preimage (Filtration.adapted_piLE 1)
      exact h0.inter h1
    have hE_τ1 : MeasurableSet[hτ1.measurableSpace] E := by
      rwa [IsStoppingTime.measurableSpace_const]
    have hy : ∀ ω ∈ E ∩ {ω : ℕ → ℕ+ | WithTop.some 1 ≠ (⊤ : WithTop ℕ)},
        stoppedValue (fun n x ↦ x n) (fun _ ↦ WithTop.some 1) ω = x₁ :=
      fun ω hω ↦ hω.1.2
    have hsmul : Measure.map (shift ℕ+) (P.restrict E) =
        P E • markovChainLaw (Measure.dirac x₁) (migrantKernel c) := by
      have hraw := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
        (Measure.dirac l) (migrantKernel c) hτ1 hE_τ1 hy
      have hfin : E ∩ {x : ℕ → ℕ+ | WithTop.some 1 ≠ (⊤ : WithTop ℕ)} = E := by simp
      have hstop :
          (stoppedValue (fun n ↦ (shift ℕ+)^[n]) fun _ : ℕ → ℕ+ ↦ WithTop.some 1) =
            shift ℕ+ := by
        ext ω m
        rfl
      rw [hfin, hstop] at hraw
      exact hraw
    have hB : MeasurableSet (reachSafeEvent k (l + 1)) := measurableSet_reachSafeEvent k (l + 1)
    have heval := congrArg (fun μ ↦ μ (reachSafeEvent k (l + 1))) hsmul
    rw [Measure.map_apply measurable_shift hB,
      Measure.restrict_apply (hB.preimage measurable_shift),
      smul_apply, smul_eq_mul, Set.inter_comm] at heval
    -- Compute `P E = Bin(l, c l) {i}`.
    have hPE : P E = Bin((l : ℕ), c l) {i} := by
      have h0_piLE : MeasurableSet[Filtration.piLE 0] {ω : ℕ → ℕ+ | ω 0 = l} :=
        (measurableSet_singleton l).preimage (Filtration.adapted_piLE 0)
      have h0_meas : MeasurableSet {ω : ℕ → ℕ+ | ω 0 = l} :=
        (measurableSet_singleton l).preimage (measurable_pi_apply 0)
      have hev := Measure.markovChainLaw_inter_preimage_eval_succ
        (Measure.dirac l) (migrantKernel c) 0 h0_piLE (measurableSet_singleton x₁)
      have hset : {ω : ℕ → ℕ+ | ω 0 = l} ∩ (fun x : ℕ → ℕ+ ↦ x 1) ⁻¹' {x₁} = E := rfl
      rw [← hset, hev]
      have hcongr : ∫⁻ x in {ω : ℕ → ℕ+ | ω 0 = l}, migrantKernel c (x 0) {x₁} ∂P =
          ∫⁻ _x in {ω : ℕ → ℕ+ | ω 0 = l}, migrantKernel c l {x₁} ∂P :=
        setLIntegral_congr_fun h0_meas fun x hx ↦ by rw [hx]
      have hP0 : P {ω : ℕ → ℕ+ | ω 0 = l} = 1 :=
        measure_eq_one_of_ae_mem h0_meas (ae_apply_zero_markovChainLaw_dirac c l)
      rw [hcongr, lintegral_const, Measure.restrict_apply_univ, hP0, mul_one,
        migrantKernel_apply_singleton_of_le c (migrantNextState_le_add_one l i),
        coe_migrantNextState_of_le hi]
      have hsub : (l : ℕ) + 1 - ((l : ℕ) + 1 - i) = i := by omega
      rw [hsub]
    rw [hset_eq, heval, hPE]
  · -- When `i > k`, the first drop already exceeds `k` while `ω 0 = l ≠ l + 1`.
    have hemp : E ∩ stepUpSafeEvent k l = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨hω, N, hN, hdrop⟩ ↦ ?_
      have hN_ne : N ≠ 0 := by
        rintro rfl
        have hne : (l : ℕ) ≠ ((l + 1 : ℕ+) : ℕ) := by simp [PNat.add_coe]
        exact hne (congrArg PNat.val (hω.1.symm.trans hN))
      have h1 := hdrop 1 le_rfl (Nat.pos_of_ne_zero hN_ne)
      rw [hdrop1 hω] at h1
      exact hik h1
    rw [hemp, measure_empty]

/-- **Master formula for `stepUpSafeProb`.** For `k ≤ l`, conditioning on the first-generation drop
`Z_l ∼ Bin(l, c l)` decomposes `stepUpSafeProb c k l` over drops `0 ≤ i ≤ k`, where a drop of size
`i ≥ 1` requires `i` consecutive safe upward steps from `l - (i - 1), …, l`. -/
theorem stepUpSafeProb_eq_sum (c : ℕ+ → unitInterval) {k : ℕ} {l : ℕ+} (hkl : k ≤ (l : ℕ)) :
    stepUpSafeProb c k l =
      Bin((l : ℕ), c l).real {0} +
        ∑ i ∈ Finset.Icc 1 k,
          Bin((l : ℕ), c l).real {i} *
            ∏ h ∈ Finset.range i, stepUpSafeProb c k ((l : ℕ) - h).toPNat' := by
  set P := markovChainLaw (Measure.dirac l) (migrantKernel c)
  let E : ℕ → Set (ℕ → ℕ+) := fun i ↦ {ω | ω 0 = l ∧ ω 1 = migrantNextState l i}
  have hE_meas (i : ℕ) : MeasurableSet (E i ∩ stepUpSafeEvent k l) :=
    (((measurableSet_singleton l).preimage (measurable_pi_apply 0)).inter
      ((measurableSet_singleton _).preimage (measurable_pi_apply 1))).inter
      (measurableSet_stepUpSafeEvent k l)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Iic (l : ℕ)) : Set ℕ)
      (fun i ↦ E i ∩ stepUpSafeEvent k l) := by
    intro i₁ hi₁ i₂ hi₂ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    exact injOn_migrantNextState l (Finset.mem_coe.mp hi₁ |> Finset.mem_Iic.mp)
      (Finset.mem_coe.mp hi₂ |> Finset.mem_Iic.mp) (h₁.1.2.symm.trans h₂.1.2)
  have hae_union : stepUpSafeEvent k l =ᵐ[P]
      ⋃ i ∈ Finset.Iic (l : ℕ), (E i ∩ stepUpSafeEvent k l) := by
    filter_upwards [ae_apply_zero_markovChainLaw_dirac c l,
      ae_step_le_add_one_markovChainLaw (Measure.dirac l) c] with ω h0 hstep
    have h1_le : (ω 1 : ℕ) ≤ (l : ℕ) + 1 := by
      have h := hstep 0
      rw [h0] at h
      simpa [PNat.add_coe] using (show (ω 1 : ℕ) ≤ (l + 1 : ℕ+) from h)
    have h1_pos : 1 ≤ (ω 1 : ℕ) := (ω 1).pos
    refine ⟨fun hS ↦ Set.mem_iUnion₂.mpr ⟨(l : ℕ) + 1 - (ω 1 : ℕ), ?_, ⟨h0, ?_⟩, hS⟩,
      fun hU ↦ by obtain ⟨i, _, _, hS⟩ := Set.mem_iUnion₂.mp hU; exact hS⟩
    · exact Finset.mem_Iic.mpr (by omega)
    · apply PNat.eq
      rw [coe_migrantNextState_of_le (by omega)]
      omega
  rw [stepUpSafeProb_def, Measure.real,
    (measure_congr hae_union).trans (measure_biUnion_finset hdisj fun i _ ↦ hE_meas i),
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top P _)]
  have hterm (i : ℕ) (hi : i ∈ Finset.Iic (l : ℕ)) :
      (P (E i ∩ stepUpSafeEvent k l)).toReal =
        if i ≤ k then
          Bin((l : ℕ), c l).real {i} *
            ∏ h ∈ Finset.range i, stepUpSafeProb c k ((l : ℕ) - h).toPNat'
        else 0 := by
    have hil : i ≤ (l : ℕ) := Finset.mem_Iic.mp hi
    rw [first_step_fiber_prob c k l hil]
    split_ifs with hik
    · rw [ENNReal.toReal_mul, ← Measure.real]
      exact congrArg (Bin((l : ℕ), c l).real {i} * ·)
        (reachSafeProb_migrantNextState_eq_prod c k l hil)
    · exact ENNReal.toReal_zero
  rw [Finset.sum_congr rfl hterm]
  have hsub_sum :
      (∑ i ∈ Finset.Iic (l : ℕ),
          if i ≤ k then
            Bin((l : ℕ), c l).real {i} *
              ∏ h ∈ Finset.range i, stepUpSafeProb c k ((l : ℕ) - h).toPNat'
          else 0) =
        ∑ i ∈ Finset.Iic k,
          Bin((l : ℕ), c l).real {i} *
            ∏ h ∈ Finset.range i, stepUpSafeProb c k ((l : ℕ) - h).toPNat' := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_Iic]
    omega
  rw [hsub_sum]
  have hins : Finset.Iic k = insert 0 (Finset.Icc 1 k) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hins, Finset.sum_insert (by simp), Finset.prod_range_zero, mul_one]

/-- Truncated master lower bound: for `j + 1 ≤ k` and `k ≤ m`, keeping only drops `0 ≤ i ≤ j + 1`
in the master formula bounds `stepUpSafeProb c k m` from below. -/
theorem stepUpSafeProb_ge_sum_of_le (c : ℕ+ → unitInterval) {k j : ℕ} {m : ℕ+}
    (hjk : j + 1 ≤ k) (hkm : k ≤ (m : ℕ)) :
    Bin((m : ℕ), c m).real {0} +
        ∑ i ∈ Finset.Icc 1 (j + 1),
          Bin((m : ℕ), c m).real {i} *
            ∏ h ∈ Finset.range i, stepUpSafeProb c k ((m : ℕ) - h).toPNat' ≤
      stepUpSafeProb c k m := by
  rw [stepUpSafeProb_eq_sum c hkm]
  refine add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ ?_) _
  · exact Finset.Icc_subset_Icc_right hjk
  · exact mul_nonneg measureReal_nonneg
      (Finset.prod_nonneg fun h _ ↦ stepUpSafeProb_nonneg c k _)

/-! ### 4. Bootstrapping induction and the Fundamental Lemma (`\label{lem:fundamental}`) -/

private def triNat (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, i

private lemma triNat_zero : triNat 0 = 0 := rfl

private lemma triNat_succ (j : ℕ) : triNat (j + 1) = triNat j + j :=
  Finset.sum_range_succ _ j

private lemma one_sub_mul_le_pow_of_le_one {x : ℝ} (hx1 : x ≤ 1) :
    ∀ i : ℕ, 1 - (i : ℝ) * x ≤ (1 - x) ^ i
  | 0 => by simp
  | i + 1 => by
    have ih := one_sub_mul_le_pow_of_le_one hx1 i
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hstep : 1 - ((i + 1 : ℕ) : ℝ) * x ≤ (1 - (i : ℝ) * x) * (1 - x) := by
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      push_cast
      nlinarith [sq_nonneg x]
    exact hstep.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih h1x)

private lemma pow_le_prod_range {a : ℝ} {g : ℕ → ℝ} (ha : 0 ≤ a) :
    ∀ (i : ℕ), (∀ h < i, a ≤ g h) → a ^ i ≤ ∏ h ∈ Finset.range i, g h
  | 0, _ => by simp
  | i + 1, hg => by
    rw [pow_succ, Finset.prod_range_succ]
    refine mul_le_mul (pow_le_prod_range ha i fun h hh ↦ hg h (Nat.lt_succ_of_lt hh))
      (hg i (Nat.lt_succ_self i)) ha
      (Finset.prod_nonneg fun h hh ↦ ha.trans (hg h ?_))
    exact Nat.lt_succ_of_lt (Finset.mem_range.mp hh)

private lemma sum_Iic_binomial_real_singleton (n : ℕ) (p : unitInterval) (r : ℕ) :
    ∑ i ∈ Finset.Iic r, Bin(n, p).real {i} = 1 - Bin(n, p).real (Set.Ici (r + 1)) := by
  have hIic : Bin(n, p).real (Set.Iic r) = ∑ i ∈ Finset.Iic r, Bin(n, p).real {i} := by
    have hmeas : Bin(n, p) (Set.Iic r) = ∑ i ∈ Finset.Iic r, Bin(n, p) {i} := by
      have hunion : (Set.Iic r : Set ℕ) = ⋃ i ∈ Finset.Iic r, ({i} : Set ℕ) := by
        ext x; simp
      conv_lhs => rw [hunion]
      exact measure_biUnion_finset
        (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
        (fun _ _ ↦ measurableSet_singleton _)
    simp only [Measure.real, hmeas, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
  rw [← hIic]
  have huniv : (Set.Iic r : Set ℕ) ∪ Set.Ici (r + 1) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_univ, iff_true]
    omega
  have hdisj : Disjoint (Set.Iic r : Set ℕ) (Set.Ici (r + 1)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Set.mem_Iic, Set.mem_Ici] at hx1 hx2
      omega
  have htot : Bin(n, p).real (Set.Iic r) + Bin(n, p).real (Set.Ici (r + 1)) = 1 := by
    rw [← measureReal_union hdisj .of_discrete, huniv, probReal_univ]
  linarith

private lemma sum_Icc_mul_le_binomial_mean {m r : ℕ} (p : unitInterval) (hr : r ≤ m) :
    ∑ i ∈ Finset.Icc 1 r, Bin(m, p).real {i} * (i : ℝ) ≤ (m : ℝ) * (p : ℝ) := by
  have hmean : ∑ y ∈ Finset.Iic m, Bin(m, p).real {y} * (y : ℝ) = (m : ℝ) * (p : ℝ) := by
    have h := integral_of_hasLaw_binomial (n := m) (p := p)
      (X := fun y : ℕ ↦ (y : ℝ)) (P := Bin(m, p)) ⟨.of_discrete, rfl⟩
    rw [integral_binomial] at h
    simpa only [binomial_real_singleton, smul_eq_mul, mul_comm (p : ℝ) (m : ℝ)] using h
  rw [← hmean]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ ?_)
  · exact Finset.mem_Iic.mpr ((Finset.mem_Icc.mp hi).2.trans hr)
  · exact mul_nonneg measureReal_nonneg (Nat.cast_nonneg i)

/-- **Fundamental Lemma for `stepUpSafeProb`.** When `0 < c l < 1` for all `l : ℕ+`,
`lim_{l → ∞} l * c l = 0`, and `limsup_{m → ∞} c m / c (m + 1) < ∞`, for every `k : ℕ` there
exists `H > 0` such that `1 - H * (l * c l) ^ (k + 1) ≤ stepUpSafeProb c k l` for all `l : ℕ+`
with `k ≤ l`. -/
theorem exists_stepUpSafeProb_ge {c : ℕ+ → unitInterval}
    (hc : ∀ l : ℕ+, 0 < (c l : ℝ) ∧ (c l : ℝ) < 1)
    (hρ : Tendsto (fun l : ℕ+ ↦ (l : ℝ) * (c l : ℝ)) atTop (𝓝 0))
    (hreg : limsup (fun m : ℕ+ ↦ ENNReal.ofReal ((c m : ℝ) / (c (m + 1) : ℝ))) atTop < ∞)
    (k : ℕ) :
    ∃ H > (0 : ℝ), ∀ l : ℕ+, k ≤ (l : ℕ) →
      1 - H * ((l : ℝ) * (c l : ℝ)) ^ (k + 1) ≤ stepUpSafeProb c k l := by
  obtain ⟨R, hR1, hR_step⟩ := exists_forall_le_mul_succ_of_limsup_lt_top hc hreg
  obtain ⟨B, hB_pos, hB⟩ := exists_one_add_mul_binomialTailFactor_le hc hρ
  set D : ℕ := triNat k
  set K : ℝ := R ^ D
  have hK_pos : 0 < K := pow_pos (zero_lt_one.trans_le hR1) D
  set L_thresh : ℕ := D + k + 2
  -- Inductive statement over `j ≤ k` on the window `(l - D + triNat j) ≤ m ≤ l` for large `l`.
  have hind : ∀ j : ℕ, j ≤ k →
      ∃ N_j : ℕ, L_thresh ≤ N_j ∧ ∃ H_j > (0 : ℝ), ∀ l : ℕ+, N_j ≤ (l : ℕ) →
        ∀ m : ℕ+, (l : ℕ) - D + triNat j ≤ (m : ℕ) → (m : ℕ) ≤ (l : ℕ) →
          1 - H_j * ((l : ℝ) * (c l : ℝ)) ^ (j + 1) ≤ stepUpSafeProb c k m := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨L_thresh, le_rfl, K * B, mul_pos hK_pos hB_pos, fun l hl m hm_lo hm_hi ↦ ?_⟩
      have hkm : k ≤ (m : ℕ) := by omega
      have hsub_D : (l : ℕ) - (m : ℕ) ≤ D := by omega
      have hmc_le : (m : ℝ) * (c m : ℝ) ≤ K * ((l : ℝ) * (c l : ℝ)) :=
        mul_le_pow_mul_of_sub_le hR1 hR_step hm_hi hsub_D
      have h0_le : Bin((m : ℕ), c m).real {0} ≤ stepUpSafeProb c k m := by
        rw [stepUpSafeProb_eq_sum c hkm]
        refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
        exact mul_nonneg measureReal_nonneg
          (Finset.prod_nonneg fun _ _ ↦ stepUpSafeProb_nonneg c k _)
      have h0_eq := sum_Iic_binomial_real_singleton (m : ℕ) (c m) 0
      have hIic0 : Finset.Iic (0 : ℕ) = {0} := by decide
      rw [hIic0, Finset.sum_singleton, zero_add] at h0_eq
      have htail := binomial_real_Ici_le (hc m).2 (k := 1) m.pos
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at htail
      have hprod_le :
          ((m : ℝ) * (c m : ℝ)) *
              (1 + (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ)) ≤
            (K * B) * ((l : ℝ) * (c l : ℝ)) := by
        have hf_nn : 0 ≤ 1 + (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ) := by
          have := zero_le_one.trans (one_le_binomialTailFactor (hc m).2 (m : ℕ))
          have := (c m).2.1
          positivity
        calc
          ((m : ℝ) * (c m : ℝ)) *
              (1 + (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ))
            ≤ (K * ((l : ℝ) * (c l : ℝ))) * B :=
              mul_le_mul hmc_le (hB m) hf_nn
                (mul_nonneg hK_pos.le (mul_nonneg (Nat.cast_nonneg _) (c l).2.1))
          _ = (K * B) * ((l : ℝ) * (c l : ℝ)) := by ring
      simp only [zero_add, pow_one]
      linarith
    | succ j ih =>
      intro hjk
      obtain ⟨N_j, hNj_thresh, H_j, hHj_pos, hHj⟩ := ih (Nat.le_of_succ_le hjk)
      -- Choose `L_pnat` so that `H_j * (l * c l) ^ (j + 1) ≤ 1` for `l ≥ L_pnat`.
      have hlim_x : Tendsto (fun l : ℕ+ ↦ H_j * ((l : ℝ) * (c l : ℝ)) ^ (j + 1)) atTop (𝓝 0) := by
        have hpow0 : Tendsto (fun l : ℕ+ ↦ ((l : ℝ) * (c l : ℝ)) ^ (j + 1)) atTop (𝓝 0) := by
          simpa [zero_pow (Nat.succ_ne_zero j)] using hρ.pow (j + 1)
        simpa using hpow0.const_mul H_j
      obtain ⟨L_pnat, hL_pnat⟩ := eventually_atTop.mp (hlim_x.eventually_lt_const one_pos)
      set N_next : ℕ := max N_j (L_pnat : ℕ)
      set H_next : ℝ := K ^ (j + 2) * B / ((j + 2)! : ℝ) + H_j * K
      have hfac_pos : (0 : ℝ) < ((j + 2)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hH_next_pos : 0 < H_next := by positivity
      refine ⟨N_next, hNj_thresh.trans (le_max_left _ _), H_next, hH_next_pos,
        fun l hl m hm_lo hm_hi ↦ ?_⟩
      have hl_Nj : N_j ≤ (l : ℕ) := (le_max_left N_j (L_pnat : ℕ)).trans hl
      have hl_Lp : L_pnat ≤ l := (le_max_right N_j (L_pnat : ℕ)).trans hl
      set x : ℝ := H_j * ((l : ℝ) * (c l : ℝ)) ^ (j + 1)
      have hx_nn : 0 ≤ x := by
        dsimp only [x]
        have := (c l).2.1
        positivity
      have hx_le1 : x ≤ 1 := (hL_pnat l hl_Lp).le
      have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx_le1
      have hkm : k ≤ (m : ℕ) := by omega
      have hj2_m : j + 2 ≤ (m : ℕ) := by omega
      have hsub_D : (l : ℕ) - (m : ℕ) ≤ D := by omega
      have hmc_le : (m : ℝ) * (c m : ℝ) ≤ K * ((l : ℝ) * (c l : ℝ)) :=
        mul_le_pow_mul_of_sub_le hR1 hR_step hm_hi hsub_D
      -- Truncated master bound up to `j + 1`.
      have htrunc := stepUpSafeProb_ge_sum_of_le c hjk hkm
      -- Bound each product `∏ h ∈ range i, stepUpSafeProb c k (m - h)` by `1 - i * x`.
      have hsum_ge :
          ∑ i ∈ Finset.Icc 1 (j + 1), Bin((m : ℕ), c m).real {i} * (1 - (i : ℝ) * x) ≤
            ∑ i ∈ Finset.Icc 1 (j + 1),
              Bin((m : ℕ), c m).real {i} *
                ∏ h ∈ Finset.range i, stepUpSafeProb c k ((m : ℕ) - h).toPNat' := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        have hi_le : i ≤ j + 1 := (Finset.mem_Icc.mp hi).2
        refine (one_sub_mul_le_pow_of_le_one hx_le1 i).trans ?_
        refine pow_le_prod_range h1x_nn i fun h hh_lt ↦ ?_
        have hpos_sub : 0 < (m : ℕ) - h := by omega
        have hcoe_sub : (((m : ℕ) - h).toPNat' : ℕ) = (m : ℕ) - h := PNat.toPNat'_coe hpos_sub
        have htri_step : triNat (j + 1) = triNat j + j := triNat_succ j
        exact hHj l hl_Nj ((m : ℕ) - h).toPNat'
          (by rw [hcoe_sub]; omega) (by rw [hcoe_sub]; omega)
      -- Split the lower bound into `1 - P(Z_m ≥ j + 2) - x * E[Z_m]`.
      have hexpand :
          Bin((m : ℕ), c m).real {0} +
              ∑ i ∈ Finset.Icc 1 (j + 1), Bin((m : ℕ), c m).real {i} * (1 - (i : ℝ) * x) =
            (∑ i ∈ Finset.Iic (j + 1), Bin((m : ℕ), c m).real {i}) -
              x * ∑ i ∈ Finset.Icc 1 (j + 1), Bin((m : ℕ), c m).real {i} * (i : ℝ) := by
        have hins : Finset.Iic (j + 1) = insert 0 (Finset.Icc 1 (j + 1)) := by
          ext i
          simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hins, Finset.sum_insert (by simp), Finset.mul_sum]
        have hsub_sum :
            ∑ i ∈ Finset.Icc 1 (j + 1), Bin((m : ℕ), c m).real {i} * (1 - (i : ℝ) * x) =
              (∑ i ∈ Finset.Icc 1 (j + 1), Bin((m : ℕ), c m).real {i}) -
                ∑ i ∈ Finset.Icc 1 (j + 1), x * (Bin((m : ℕ), c m).real {i} * (i : ℝ)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsub_sum]
        ring
      rw [sum_Iic_binomial_real_singleton (m : ℕ) (c m) (j + 1)] at hexpand
      have htail :
          Bin((m : ℕ), c m).real (Set.Ici (j + 2)) ≤
            (K ^ (j + 2) * B / ((j + 2)! : ℝ)) * ((l : ℝ) * (c l : ℝ)) ^ (j + 2) := by
        have h1 := binomial_real_Ici_le (hc m).2 hj2_m
        have hf_nn : 0 ≤ 1 + (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ) := by
          have := zero_le_one.trans (one_le_binomialTailFactor (hc m).2 (m : ℕ))
          have := (c m).2.1
          positivity
        have hpow_le :
            ((m : ℝ) * (c m : ℝ)) ^ (j + 2) ≤ (K * ((l : ℝ) * (c l : ℝ))) ^ (j + 2) :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (c m).2.1) hmc_le (j + 2)
        have hdiv_le :
            ((m : ℝ) * (c m : ℝ)) ^ (j + 2) / ((j + 2)! : ℝ) ≤
              (K * ((l : ℝ) * (c l : ℝ))) ^ (j + 2) / ((j + 2)! : ℝ) :=
          div_le_div_of_nonneg_right hpow_le hfac_pos.le
        calc
          Bin((m : ℕ), c m).real (Set.Ici (j + 2))
            ≤ ((m : ℝ) * (c m : ℝ)) ^ (j + 2) / ((j + 2)! : ℝ) *
                (1 + (m : ℝ) * (c m : ℝ) * binomialTailFactor (c m) (m : ℕ)) := h1
          _ ≤ ((K * ((l : ℝ) * (c l : ℝ))) ^ (j + 2) / ((j + 2)! : ℝ)) * B :=
              mul_le_mul hdiv_le (hB m) hf_nn
                (div_nonneg (pow_nonneg (mul_nonneg hK_pos.le
                  (mul_nonneg (Nat.cast_nonneg _) (c l).2.1)) _) hfac_pos.le)
          _ = (K ^ (j + 2) * B / ((j + 2)! : ℝ)) * ((l : ℝ) * (c l : ℝ)) ^ (j + 2) := by
              rw [mul_pow]; ring
      have hmean_term :
          x * ∑ i ∈ Finset.Icc 1 (j + 1), Bin((m : ℕ), c m).real {i} * (i : ℝ) ≤
            (H_j * K) * ((l : ℝ) * (c l : ℝ)) ^ (j + 2) := by
        have hsum_le := sum_Icc_mul_le_binomial_mean (c m) (by omega : j + 1 ≤ (m : ℕ))
        calc
          x * ∑ i ∈ Finset.Icc 1 (j + 1), Bin((m : ℕ), c m).real {i} * (i : ℝ)
            ≤ x * ((m : ℝ) * (c m : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hx_nn
          _ ≤ x * (K * ((l : ℝ) * (c l : ℝ))) := mul_le_mul_of_nonneg_left hmc_le hx_nn
          _ = (H_j * K) * ((l : ℝ) * (c l : ℝ)) ^ (j + 2) := by
              dsimp only [x]; rw [pow_succ]; ring
      have hcomb :
          1 - H_next * ((l : ℝ) * (c l : ℝ)) ^ (j + 2) =
            1 - (K ^ (j + 2) * B / ((j + 2)! : ℝ)) * ((l : ℝ) * (c l : ℝ)) ^ (j + 2) -
              (H_j * K) * ((l : ℝ) * (c l : ℝ)) ^ (j + 2) := by
        dsimp only [H_next]
        ring
      linarith
  -- Specialize at `j = k` (where `l - D + triNat k = l`), then enlarge `H_k` over `l < N_k`.
  obtain ⟨N_k, hNk_thresh, H_k, hHk_pos, hHk⟩ := hind k le_rfl
  have hfin_set : ({l : ℕ+ | (l : ℕ) < N_k} : Set ℕ+).Finite := by
    refine ((Set.finite_Iio N_k).preimage PNat.coe_injective.injOn).subset fun l hl ↦ hl
  obtain ⟨M_fin, hM_fin⟩ :=
    (hfin_set.image fun l : ℕ+ ↦ (((l : ℝ) * (c l : ℝ)) ^ (k + 1))⁻¹).bddAbove
  refine ⟨max H_k M_fin, hHk_pos.trans_le (le_max_left _ _), fun l hkl ↦ ?_⟩
  by_cases hl : N_k ≤ (l : ℕ)
  · have hl_eq : (l : ℕ) - D + triNat k = (l : ℕ) := by
      dsimp only [D]
      omega
    have hmain := hHk l hl l (by omega) le_rfl
    have hpow_nn : 0 ≤ ((l : ℝ) * (c l : ℝ)) ^ (k + 1) :=
      pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (c l).2.1) (k + 1)
    have hle_max : H_k * ((l : ℝ) * (c l : ℝ)) ^ (k + 1) ≤
        max H_k M_fin * ((l : ℝ) * (c l : ℝ)) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nn
    linarith
  · have hlt : (l : ℕ) < N_k := not_le.mp hl
    have hpos : 0 < ((l : ℝ) * (c l : ℝ)) ^ (k + 1) :=
      pow_pos (mul_pos (Nat.cast_pos.mpr l.pos) (hc l).1) (k + 1)
    have hinv_le : (((l : ℝ) * (c l : ℝ)) ^ (k + 1))⁻¹ ≤ max H_k M_fin :=
      (hM_fin ⟨l, hlt, rfl⟩).trans (le_max_right _ _)
    have hone_le : 1 ≤ max H_k M_fin * ((l : ℝ) * (c l : ℝ)) ^ (k + 1) := by
      calc
        (1 : ℝ) = (((l : ℝ) * (c l : ℝ)) ^ (k + 1))⁻¹ * ((l : ℝ) * (c l : ℝ)) ^ (k + 1) :=
          (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ max H_k M_fin * ((l : ℝ) * (c l : ℝ)) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hinv_le hpos.le
    linarith [stepUpSafeProb_nonneg c k l]

/-- **Fundamental Lemma.** Under `0 < c l < 1` for all `l : ℕ+`, `lim_{l → ∞} l * c l = 0`, and
`limsup_{m → ∞} c m / c (m + 1) < ∞`, for every `k : ℕ` there exists `H > 0` such that the
canonical chain started at `l ≥ k` satisfies
`1 - H * (l * c l) ^ (k + 1) ≤ ℙ_l(stepUpSafeEvent k l)`. -/
theorem exists_stepUpSafeEvent_real_ge {c : ℕ+ → unitInterval}
    (hc : ∀ l : ℕ+, 0 < (c l : ℝ) ∧ (c l : ℝ) < 1)
    (hρ : Tendsto (fun l : ℕ+ ↦ (l : ℝ) * (c l : ℝ)) atTop (𝓝 0))
    (hreg : limsup (fun m : ℕ+ ↦ ENNReal.ofReal ((c m : ℝ) / (c (m + 1) : ℝ))) atTop < ∞)
    (k : ℕ) :
    ∃ H > (0 : ℝ), ∀ l : ℕ+, k ≤ (l : ℕ) →
      1 - H * ((l : ℝ) * (c l : ℝ)) ^ (k + 1) ≤
        (markovChainLaw (Measure.dirac l) (migrantKernel c)).real (stepUpSafeEvent k l) :=
  exists_stepUpSafeProb_ge hc hρ hreg k

/-- Extended-limit wrapper of `exists_stepUpSafeEvent_real_ge` when the scaling hypothesis
`ρ = 0` is phrased in `ℝ≥0∞` via `ENNReal.ofReal ((l : ℝ) * (c l : ℝ)) → 0`. -/
theorem exists_stepUpSafeEvent_real_ge_of_tendsto_ofReal_zero {c : ℕ+ → unitInterval}
    (hc : ∀ l : ℕ+, 0 < (c l : ℝ) ∧ (c l : ℝ) < 1)
    (hρ : Tendsto (fun l : ℕ+ ↦ ENNReal.ofReal ((l : ℝ) * (c l : ℝ))) atTop (𝓝 0))
    (hreg : limsup (fun m : ℕ+ ↦ ENNReal.ofReal ((c m : ℝ) / (c (m + 1) : ℝ))) atTop < ∞)
    (k : ℕ) :
    ∃ H > (0 : ℝ), ∀ l : ℕ+, k ≤ (l : ℕ) →
      1 - H * ((l : ℝ) * (c l : ℝ)) ^ (k + 1) ≤
        (markovChainLaw (Measure.dirac l) (migrantKernel c)).real (stepUpSafeEvent k l) :=
  exists_stepUpSafeEvent_real_ge hc (tendsto_ofReal_mul_nhds_zero_iff.mp hρ) hreg k

end Papers.arxiv_2304_06478
