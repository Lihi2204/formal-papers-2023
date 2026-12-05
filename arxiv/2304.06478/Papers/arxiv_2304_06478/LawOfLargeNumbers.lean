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

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2304_06478.Defs

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Papers.arxiv_2304_06478.RecurrenceTransience

/-!
# Law of Large Numbers for the Single-Migrant Population Markov Chain

This module proves the weak law of large numbers for the population rescue Markov chain
`migrantKernel c` on `ℕ+` introduced by Ben-Ari and Schinazi (`arXiv:2304.06478v1`, Section 3.1).

Given a mortality sequence `c : ℕ+ → unitInterval` whose scaling limit
`lim_{k → ∞} k c(k) = ρ` is finite:

1. **General transient law of large numbers**: whenever every state of `migrantKernel c` is
   transient, the rescaled population size `X_n / n` converges in probability (`TendstoInMeasure`)
   to the asymptotic speed `1 - ρ`, both under `markovChainLaw ν (migrantKernel c)` for any finite
   initial measure `ν` on `ℕ+` and for any filtered Markov chain `X` on a finite measure space.
   The proof decomposes `X_n - X_0` into predictable conditional drift increments
   `1 - X_j c(X_j)` and centered martingale differences
   `d_j = X_{j + 1} - (1 + X_j (1 - c(X_j)))`: transience implies `X_j → ∞` almost surely so the
   Cesàro average of `ρ - X_j c(X_j)` vanishes almost surely, while the one-step binomial variance
   identity `𝔼_k[d_0^2] = k c(k) (1 - c(k)) ≤ B` controls `𝔼[(∑_{j < n} d_j / n)^2] ≤ B / n → 0`.
2. **Subcritical ballistic regime (`ρ < 1`)**: when `0 < c(k) < 1` for every `k : ℕ+` and `ρ < 1`,
   `migrantKernel c` is unconditionally transient, so `X_n / n → 1 - ρ` in probability.
3. **Critical transient regime (`ρ = 1`)**: when `lim_{k → ∞} k c(k) = 1` and `migrantKernel c` is
   transient, `X_n / n → 0` in probability; in particular, this holds unconditionally when
   `0 < c(k) < 1`, `c(k) = (1 + η(k)) / k` with `η(k) → 0`, and `η(x) ≤ -1 / (1 + x)` eventually.

## Main declarations

* `Papers.«arxiv-2304.06478».tendstoInMeasure_div_migrantKernel_of_isTransient`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_isTransient`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.tendsto_real_abs_div_sub_ge_zero_of_isTransient`:
  weak law of large numbers `X_n / n → 1 - ρ` in measure for any finite limit `ρ` when
  `migrantKernel c` is transient.
* `Papers.«arxiv-2304.06478».tendstoInMeasure_div_migrantKernel_of_tendsto_real`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_real`,
  `Papers.«arxiv-2304.06478».tendstoInMeasure_div_migrantKernel_of_lt_one`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_lt_one`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.tendsto_real_abs_div_sub_ge_zero_of_lt_one`:
  unconditional weak law of large numbers `X_n / n → 1 - ρ` in the subcritical ballistic regime
  `ρ < 1`.
* `Papers.«arxiv-2304.06478».tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient`,
  `Papers.«arxiv-2304.06478».tendstoInMeasure_div_migrantKernel_of_eq_one_of_isTransient`, and
  their `Papers.«arxiv-2304.06478»` filtered-process counterparts
  `IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient`,
  `IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_eq_one_of_isTransient`:
  critical transient weak law of large numbers `X_n / n → 0` when `ρ = 1`.
* `Papers.«arxiv-2304.06478».tendstoInMeasure_div_migrantKernel_of_eta_eventually_le`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_eta_eventually_le`:
  unconditional critical weak law `X_n / n → 0` when `c(k) = (1 + η(k)) / k`, `η(k) → 0`, and
  `η(x) ≤ -1 / (1 + x)` eventually.

## Source correspondence

* `main.tex`:
  * Section 3.1 (`\label{th:LLN}`):
    `tendstoInMeasure_div_migrantKernel_of_isTransient`,
    `IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_isTransient`,
    `IsMarkovChain.tendsto_real_abs_div_sub_ge_zero_of_isTransient`,
    `tendstoInMeasure_div_migrantKernel_of_tendsto_real`,
    `IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_real`,
    `tendstoInMeasure_div_migrantKernel_of_lt_one`,
    `IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_lt_one`,
    `IsMarkovChain.tendsto_real_abs_div_sub_ge_zero_of_lt_one`,
    `tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient`,
    `IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient`,
    `tendstoInMeasure_div_migrantKernel_of_eq_one_of_isTransient`,
    `IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_eq_one_of_isTransient`.
  * Section 3.1 (`\label{th:LLN}`) combined with Section 4 (`\label{thm:recurr_crit}`):
    `tendstoInMeasure_div_migrantKernel_of_eta_eventually_le`,
    `IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_eta_eventually_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_06478

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology unitInterval Papers.arxiv_2304_06478

/-! ### 1. Auxiliary decomposition, drift Cesàro limit, and martingale variance bounds -/

private lemma exists_nonneg_mul_le_of_tendsto {c : ℕ+ → unitInterval} {ρ : ℝ}
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ)) :
    ∃ B ≥ (0 : ℝ), ∀ k : ℕ+, (k : ℝ) * (c k : ℝ) ≤ B := by
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hρ.eventually (gt_mem_nhds (lt_add_one ρ)))
  refine ⟨max (K₀ : ℝ) (ρ + 1), (Nat.cast_nonneg (K₀ : ℕ)).trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : K₀ ≤ k
  · exact (hK₀ k hk).le.trans (le_max_right _ _)
  · have hk_le : (k : ℝ) ≤ (K₀ : ℝ) :=
      Nat.cast_le.mpr (show (k : ℕ) ≤ (K₀ : ℕ) from (not_le.mp hk).le)
    have hc_le : (k : ℝ) * (c k : ℝ) ≤ (k : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (c k).2.2 (Nat.cast_nonneg _)
    exact ((mul_one (k : ℝ) ▸ hc_le).trans hk_le).trans (le_max_left _ _)

private lemma tendstoInMeasure_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : ℕ → α → ℝ} {g₁ g₂ : α → ℝ}
    (h₁ : TendstoInMeasure μ f₁ atTop g₁) (h₂ : TendstoInMeasure μ f₂ atTop g₂) :
    TendstoInMeasure μ (fun n x ↦ f₁ n x + f₂ n x) atTop (fun x ↦ g₁ x + g₂ x) := by
  rw [tendstoInMeasure_iff_norm] at h₁ h₂ ⊢
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlim : Tendsto (fun n ↦ μ {x | ε / 2 ≤ ‖f₁ n x - g₁ x‖} +
      μ {x | ε / 2 ≤ ‖f₂ n x - g₂ x‖}) atTop (𝓝 0) := by
    simpa using (h₁ (ε / 2) hε2).add (h₂ (ε / 2) hε2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun n ↦ ?_
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  rw [Set.mem_union]
  change ε ≤ ‖(f₁ n x + f₂ n x) - (g₁ x + g₂ x)‖ at hx
  change ε / 2 ≤ ‖f₁ n x - g₁ x‖ ∨ ε / 2 ≤ ‖f₂ n x - g₂ x‖
  by_contra! hlt
  have hnorm : ‖(f₁ n x + f₂ n x) - (g₁ x + g₂ x)‖ ≤ ‖f₁ n x - g₁ x‖ + ‖f₂ n x - g₂ x‖ := by
    simpa [add_sub_add_comm] using norm_add_le (f₁ n x - g₁ x) (f₂ n x - g₂ x)
  linarith

private noncomputable def martingaleDiff (c : ℕ+ → unitInterval) (j : ℕ) (ω : ℕ → ℕ+) : ℝ :=
  ((ω (j + 1) : ℕ) : ℝ) - (1 + ((ω j : ℕ) : ℝ) * (1 - (c (ω j) : ℝ)))

private noncomputable def driftAvg (c : ℕ+ → unitInterval) (ρ : ℝ) (n : ℕ) (ω : ℕ → ℕ+) : ℝ :=
  ((ω 0 : ℕ) : ℝ) / (n : ℝ) +
    (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, (ρ - ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ))

private noncomputable def martingaleAvg (c : ℕ+ → unitInterval) (n : ℕ) (ω : ℕ → ℕ+) : ℝ :=
  (∑ j ∈ Finset.range n, martingaleDiff c j ω) / (n : ℝ)

private lemma div_sub_one_sub_eq_driftAvg_add_martingaleAvg
    (c : ℕ+ → unitInterval) (ρ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → ℕ+) :
    ((ω n : ℕ) : ℝ) / (n : ℝ) - (1 - ρ) =
      driftAvg c ρ n ω + martingaleAvg c n ω := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htel : ((ω n : ℕ) : ℝ) - ((ω 0 : ℕ) : ℝ) =
      ∑ j ∈ Finset.range n, (((ω (j + 1) : ℕ) : ℝ) - ((ω j : ℕ) : ℝ)) :=
    (Finset.sum_range_sub (fun j : ℕ ↦ ((ω j : ℕ) : ℝ)) n).symm
  have hterm : ∑ j ∈ Finset.range n, (((ω (j + 1) : ℕ) : ℝ) - ((ω j : ℕ) : ℝ)) =
      (n : ℝ) * (1 - ρ) +
        ∑ j ∈ Finset.range n, (ρ - ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ)) +
        ∑ j ∈ Finset.range n, martingaleDiff c j ω := by
    have hsplit : ∀ j ∈ Finset.range n,
        (((ω (j + 1) : ℕ) : ℝ) - ((ω j : ℕ) : ℝ)) =
          (1 - ρ) + (ρ - ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ)) + martingaleDiff c j ω := by
      intro j _
      dsimp only [martingaleDiff]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply mul_right_cancel₀ hn0
  calc
    (((ω n : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)) * (n : ℝ)
      = ((ω n : ℕ) : ℝ) - (n : ℝ) * (1 - ρ) := by
          rw [sub_mul, div_mul_cancel₀ _ hn0, mul_comm (1 - ρ)]
    _ = ((ω 0 : ℕ) : ℝ) +
          ∑ j ∈ Finset.range n, (ρ - ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ)) +
          ∑ j ∈ Finset.range n, martingaleDiff c j ω := by linarith [htel, hterm]
    _ = (driftAvg c ρ n ω + martingaleAvg c n ω) * (n : ℝ) := by
          dsimp only [driftAvg, martingaleAvg]
          field_simp [hn0]

private lemma measurable_martingaleDiff (c : ℕ+ → unitInterval) (j : ℕ) :
    Measurable (martingaleDiff c j) := by
  have hm1 : Measurable fun ω : ℕ → ℕ+ ↦ ((ω (j + 1) : ℕ) : ℝ) :=
    (Measurable.of_discrete : Measurable fun k : ℕ+ ↦ ((k : ℕ) : ℝ)).comp
      (measurable_pi_apply (j + 1))
  have hm0 : Measurable fun ω : ℕ → ℕ+ ↦ 1 + ((ω j : ℕ) : ℝ) * (1 - (c (ω j) : ℝ)) :=
    (Measurable.of_discrete : Measurable fun k : ℕ+ ↦ 1 + ((k : ℕ) : ℝ) * (1 - (c k : ℝ))).comp
      (measurable_pi_apply j)
  exact hm1.sub hm0

private lemma measurable_driftAvg (c : ℕ+ → unitInterval) (ρ : ℝ) (n : ℕ) :
    Measurable (driftAvg c ρ n) := by
  have hm0 : Measurable fun ω : ℕ → ℕ+ ↦ ((ω 0 : ℕ) : ℝ) / (n : ℝ) :=
    ((Measurable.of_discrete : Measurable fun k : ℕ+ ↦ ((k : ℕ) : ℝ)).comp
      (measurable_pi_apply 0)).div_const (n : ℝ)
  have hsum : Measurable fun ω : ℕ → ℕ+ ↦
      ∑ j ∈ Finset.range n, (ρ - ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ)) :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦
      (Measurable.of_discrete : Measurable fun k : ℕ+ ↦ ρ - ((k : ℕ) : ℝ) * (c k : ℝ)).comp
        (measurable_pi_apply j)
  exact hm0.add (measurable_const.mul hsum)

private lemma measurable_martingaleAvg (c : ℕ+ → unitInterval) (n : ℕ) :
    Measurable (martingaleAvg c n) :=
  (Finset.measurable_sum (Finset.range n) fun j _ ↦
    measurable_martingaleDiff c j).div_const (n : ℝ)

private lemma stronglyMeasurable_martingaleDiff_piLE (c : ℕ+ → unitInterval) {i j : ℕ}
    (hij : i < j) :
    StronglyMeasurable[Filtration.piLE j] (martingaleDiff c i) := by
  have hi : Measurable[Filtration.piLE j] (fun ω : ℕ → ℕ+ ↦ ω i) :=
    (Filtration.adapted_piLE i).mono (Filtration.piLE.mono hij.le) le_rfl
  have hi1 : Measurable[Filtration.piLE j] (fun ω : ℕ → ℕ+ ↦ ω (i + 1)) :=
    (Filtration.adapted_piLE (i + 1)).mono (Filtration.piLE.mono hij) le_rfl
  have hsm1 : StronglyMeasurable[Filtration.piLE j] (fun ω : ℕ → ℕ+ ↦ ((ω (i + 1) : ℕ) : ℝ)) :=
    (StronglyMeasurable.of_discrete :
      StronglyMeasurable fun k : ℕ+ ↦ ((k : ℕ) : ℝ)).comp_measurable hi1
  have hsm0 : StronglyMeasurable[Filtration.piLE j]
      (fun ω : ℕ → ℕ+ ↦ 1 + ((ω i : ℕ) : ℝ) * (1 - (c (ω i) : ℝ))) :=
    (StronglyMeasurable.of_discrete :
      StronglyMeasurable fun k : ℕ+ ↦ 1 + ((k : ℕ) : ℝ) * (1 - (c k : ℝ))).comp_measurable hi
  exact hsm1.sub hsm0

private lemma tendstoInMeasure_driftAvg {c : ℕ+ → unitInterval} {ρ : ℝ}
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel c))
      (driftAvg c ρ) atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_driftAvg c ρ n).aestronglyMeasurable) ?_
  filter_upwards [ae_tendsto_atTop_of_forall_isTransient htrans ν] with ω hω
  have hinit : Tendsto (fun n : ℕ ↦ ((ω 0 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := ((ω 0 : ℕ) : ℝ))).mul hinv
  have hdiff : Tendsto (fun j : ℕ ↦ ρ - ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ρ)).sub (hρ.comp hω)
  simpa [driftAvg] using hinit.add hdiff.cesaro

private lemma map_eval_one_dirac_migrantKernel (c : ℕ+ → unitInterval) (k : ℕ+) :
    (markovChainLaw (Measure.dirac k) (migrantKernel c)).map (fun y : ℕ → ℕ+ ↦ y 1) =
      migrantKernel c k := by
  rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (migrantKernel c).measurable]

private lemma integral_martingaleDiff_zero_dirac (c : ℕ+ → unitInterval) (k : ℕ+) :
    ∫ y, martingaleDiff c 0 y ∂markovChainLaw (Measure.dirac k) (migrantKernel c) = 0 := by
  set Q := markovChainLaw (Measure.dirac k) (migrantKernel c)
  let g : ℕ+ → ℝ := fun z ↦ ((z : ℕ) : ℝ) - (1 + ((k : ℕ) : ℝ) * (1 - (c k : ℝ)))
  have hae : martingaleDiff c 0 =ᵐ[Q] fun y : ℕ → ℕ+ ↦ g (y 1) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (migrantKernel c) k] with y hy
    simp [martingaleDiff, g, hy]
  rw [integral_congr_ae hae,
    ← integral_map (measurable_pi_apply 1).aemeasurable
      (Measurable.of_discrete : Measurable g).aestronglyMeasurable,
    map_eval_one_dirac_migrantKernel]
  dsimp only [g]
  rw [integral_sub (integrable_migrantKernel c k _) (integrable_migrantKernel c k _),
    integral_coe_migrantKernel, integral_const, probReal_univ, one_smul, sub_self]

private lemma integral_sq_martingaleDiff_zero_dirac (c : ℕ+ → unitInterval) (k : ℕ+) :
    ∫ y, (martingaleDiff c 0 y) ^ 2 ∂markovChainLaw (Measure.dirac k) (migrantKernel c) =
      (k : ℝ) * (c k : ℝ) * (1 - (c k : ℝ)) := by
  set Q := markovChainLaw (Measure.dirac k) (migrantKernel c)
  let g : ℕ+ → ℝ := fun z ↦ (((z : ℕ) : ℝ) - (1 + ((k : ℕ) : ℝ) * (1 - (c k : ℝ)))) ^ 2
  have hae : (fun y ↦ (martingaleDiff c 0 y) ^ 2) =ᵐ[Q] fun y : ℕ → ℕ+ ↦ g (y 1) := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (migrantKernel c) k] with y hy
    simp [martingaleDiff, g, hy]
  rw [integral_congr_ae hae,
    ← integral_map (measurable_pi_apply 1).aemeasurable
      (Measurable.of_discrete : Measurable g).aestronglyMeasurable,
    map_eval_one_dirac_migrantKernel]
  exact integral_sq_sub_mean_migrantKernel c k

private lemma ae_le_add_of_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c),
      ∀ m : ℕ, (ω m : ℕ) ≤ (x₀ : ℕ) + m := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (migrantKernel c) x₀,
    ae_step_le_add_one_markovChainLaw (Measure.dirac x₀) c] with ω h0 hstep m
  induction m with
  | zero => simp [h0]
  | succ m ih =>
      have hle : (ω (m + 1) : ℕ) ≤ (ω m : ℕ) + 1 := by
        simpa [PNat.add_coe] using (show (ω (m + 1) : ℕ) ≤ (ω m + 1 : ℕ+) from hstep m)
      omega

private lemma ae_norm_martingaleDiff_le_of_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) (j : ℕ) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c),
      ‖martingaleDiff c j ω‖ ≤ (x₀ : ℝ) + (j : ℝ) + 1 := by
  filter_upwards [ae_le_add_of_dirac c x₀] with ω hle
  have hj1 : ((ω (j + 1) : ℕ) : ℝ) ≤ (x₀ : ℝ) + (j : ℝ) + 1 := by exact_mod_cast hle (j + 1)
  have hj0 : ((ω j : ℕ) : ℝ) ≤ (x₀ : ℝ) + (j : ℝ) := by exact_mod_cast hle j
  have h1c_nn : 0 ≤ 1 - (c (ω j) : ℝ) := sub_nonneg.mpr (c (ω j)).2.2
  have h1c_le : 1 - (c (ω j) : ℝ) ≤ 1 := sub_le_self 1 (c (ω j)).2.1
  have hmean_nn : 0 ≤ 1 + ((ω j : ℕ) : ℝ) * (1 - (c (ω j) : ℝ)) := by positivity
  have hmean_le : 1 + ((ω j : ℕ) : ℝ) * (1 - (c (ω j) : ℝ)) ≤ (x₀ : ℝ) + (j : ℝ) + 1 := by
    have hmul : ((ω j : ℕ) : ℝ) * (1 - (c (ω j) : ℝ)) ≤ ((ω j : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h1c_le (Nat.cast_nonneg _)
    linarith
  have hnext_nn : (0 : ℝ) ≤ ((ω (j + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, martingaleDiff, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma integrable_martingaleDiff_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) (j : ℕ) :
    Integrable (martingaleDiff c j) (markovChainLaw (Measure.dirac x₀) (migrantKernel c)) :=
  ⟨(measurable_martingaleDiff c j).aestronglyMeasurable,
    .of_bounded (ae_norm_martingaleDiff_le_of_dirac c x₀ j)⟩

private lemma integrable_mul_martingaleDiff_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) (i j : ℕ) :
    Integrable (fun ω ↦ martingaleDiff c i ω * martingaleDiff c j ω)
      (markovChainLaw (Measure.dirac x₀) (migrantKernel c)) := by
  refine ⟨((measurable_martingaleDiff c i).mul
      (measurable_martingaleDiff c j)).aestronglyMeasurable,
    .of_bounded (C := ((x₀ : ℝ) + (i : ℝ) + 1) * ((x₀ : ℝ) + (j : ℝ) + 1)) ?_⟩
  filter_upwards [ae_norm_martingaleDiff_le_of_dirac c x₀ i,
    ae_norm_martingaleDiff_le_of_dirac c x₀ j] with ω hi hj
  rw [norm_mul]
  exact mul_le_mul hi hj (norm_nonneg _) (by positivity)

private lemma integrable_sq_martingaleDiff_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) (j : ℕ) :
    Integrable (fun ω ↦ (martingaleDiff c j ω) ^ 2)
      (markovChainLaw (Measure.dirac x₀) (migrantKernel c)) := by
  simpa only [sq] using integrable_mul_martingaleDiff_dirac c x₀ j j

private lemma martingaleDiff_eq_comp_shift_iterate (c : ℕ+ → unitInterval) (j : ℕ) :
    martingaleDiff c j = fun ω ↦ martingaleDiff c 0 ((shift ℕ+)^[j] ω) := by
  ext ω
  simp [martingaleDiff, shift_iterate_apply, Nat.add_comm 1 j]

private lemma condExp_martingaleDiff_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) (j : ℕ) :
    (markovChainLaw (Measure.dirac x₀) (migrantKernel c))[martingaleDiff c j | Filtration.piLE j]
      =ᵐ[markovChainLaw (Measure.dirac x₀) (migrantKernel c)] 0 := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  have hint_shift : Integrable (martingaleDiff c 0)
      (markovChainLaw (((migrantKernel c) ^ j : Kernel ℕ+ ℕ+) ∘ₘ Measure.dirac x₀)
        (migrantKernel c)) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]
    refine (integrable_map_measure (measurable_martingaleDiff c 0).aestronglyMeasurable
      (measurable_shift_iterate j).aemeasurable).mpr ?_
    change Integrable (fun ω ↦ martingaleDiff c 0 ((shift ℕ+)^[j] ω)) P₀
    rw [← martingaleDiff_eq_comp_shift_iterate]
    exact integrable_martingaleDiff_dirac c x₀ j
  have hce := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac x₀) (migrantKernel c) j
    hint_shift
  rw [martingaleDiff_eq_comp_shift_iterate]
  filter_upwards [hce] with ω hω
  rw [hω, integral_martingaleDiff_zero_dirac, Pi.zero_apply]

private lemma condExp_sq_martingaleDiff_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) (j : ℕ) :
    (markovChainLaw (Measure.dirac x₀) (migrantKernel c))[
        fun ω ↦ (martingaleDiff c j ω) ^ 2 | Filtration.piLE j]
      =ᵐ[markovChainLaw (Measure.dirac x₀) (migrantKernel c)]
      fun ω ↦ ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ) * (1 - (c (ω j) : ℝ)) := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  let f₂ : (ℕ → ℕ+) → ℝ := fun y ↦ (martingaleDiff c 0 y) ^ 2
  have hf₂_meas : Measurable f₂ := (measurable_martingaleDiff c 0).pow_const 2
  have hcomp : (fun ω ↦ (martingaleDiff c j ω) ^ 2) = fun ω ↦ f₂ ((shift ℕ+)^[j] ω) := by
    ext ω
    dsimp only [f₂]
    rw [martingaleDiff_eq_comp_shift_iterate]
  have hint_shift : Integrable f₂
      (markovChainLaw (((migrantKernel c) ^ j : Kernel ℕ+ ℕ+) ∘ₘ Measure.dirac x₀)
        (migrantKernel c)) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]
    refine (integrable_map_measure hf₂_meas.aestronglyMeasurable
      (measurable_shift_iterate j).aemeasurable).mpr ?_
    change Integrable (fun ω ↦ f₂ ((shift ℕ+)^[j] ω)) P₀
    rw [← hcomp]
    exact integrable_sq_martingaleDiff_dirac c x₀ j
  have hce := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac x₀) (migrantKernel c) j
    hint_shift
  rw [hcomp]
  filter_upwards [hce] with ω hω
  rw [hω, integral_sq_martingaleDiff_zero_dirac]

private lemma integral_mul_martingaleDiff_eq_zero_of_lt (c : ℕ+ → unitInterval) (x₀ : ℕ+)
    {i j : ℕ} (hij : i < j) :
    ∫ ω, martingaleDiff c i ω * martingaleDiff c j ω
      ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c) = 0 := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  have hpull : P₀[martingaleDiff c i * martingaleDiff c j | Filtration.piLE j] =ᵐ[P₀]
      martingaleDiff c i * P₀[martingaleDiff c j | Filtration.piLE j] :=
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_martingaleDiff_piLE c hij)
      (integrable_mul_martingaleDiff_dirac c x₀ i j) (integrable_martingaleDiff_dirac c x₀ j)
  have hzero : (fun ω ↦ (P₀[martingaleDiff c i * martingaleDiff c j | Filtration.piLE j]) ω)
      =ᵐ[P₀] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hpull, condExp_martingaleDiff_dirac c x₀ j] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  rw [← integral_condExp (Filtration.piLE.le j)]
  exact (integral_congr_ae hzero).trans (integral_zero (ℕ → ℕ+) ℝ)

private lemma integral_sq_martingaleDiff_le_of_dirac {c : ℕ+ → unitInterval} {B : ℝ}
    (hB : ∀ k : ℕ+, (k : ℝ) * (c k : ℝ) ≤ B) (x₀ : ℕ+) (j : ℕ) :
    ∫ ω, (martingaleDiff c j ω) ^ 2
      ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c) ≤ B := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  rw [← integral_condExp (Filtration.piLE.le j),
    integral_congr_ae (condExp_sq_martingaleDiff_dirac c x₀ j)]
  have hpt : ∀ ω : ℕ → ℕ+, ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ) * (1 - (c (ω j) : ℝ)) ≤ B := by
    intro ω
    have h1c_nn : 0 ≤ 1 - (c (ω j) : ℝ) := sub_nonneg.mpr (c (ω j)).2.2
    have h1c_le : 1 - (c (ω j) : ℝ) ≤ 1 := sub_le_self 1 (c (ω j)).2.1
    have hmul : ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ) * (1 - (c (ω j) : ℝ)) ≤
        ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left h1c_le (mul_nonneg (Nat.cast_nonneg _) (c (ω j)).2.1)
    linarith [hB (ω j)]
  have hint : Integrable (fun ω : ℕ → ℕ+ ↦
      ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ) * (1 - (c (ω j) : ℝ))) P₀ := by
    refine ⟨((Measurable.of_discrete :
      Measurable fun k : ℕ+ ↦ ((k : ℕ) : ℝ) * (c k : ℝ) * (1 - (c k : ℝ))).comp
        (measurable_pi_apply j)).aestronglyMeasurable, .of_bounded (C := B) ?_⟩
    exact Eventually.of_forall fun ω ↦ by
      have hnn : 0 ≤ ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ) * (1 - (c (ω j) : ℝ)) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (c (ω j)).2.1) (sub_nonneg.mpr (c (ω j)).2.2)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hpt ω
  calc
    ∫ ω, ((ω j : ℕ) : ℝ) * (c (ω j) : ℝ) * (1 - (c (ω j) : ℝ)) ∂P₀
      ≤ ∫ _ω, B ∂P₀ := integral_mono hint (integrable_const B) hpt
    _ = B := by rw [integral_const, probReal_univ, one_smul]

private lemma integrable_sq_sum_martingaleDiff_dirac (c : ℕ+ → unitInterval) (x₀ : ℕ+) (n : ℕ) :
    Integrable (fun ω ↦ (∑ j ∈ Finset.range n, martingaleDiff c j ω) ^ 2)
      (markovChainLaw (Measure.dirac x₀) (migrantKernel c)) := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.range n, martingaleDiff c j ω) :=
    Finset.measurable_sum (Finset.range n) fun j _ ↦ measurable_martingaleDiff c j
  have hae_sum : ∀ᵐ ω ∂P₀,
      ‖∑ j ∈ Finset.range n, martingaleDiff c j ω‖ ≤
        ∑ j ∈ Finset.range n, ((x₀ : ℝ) + (j : ℝ) + 1) := by
    have hall : ∀ᵐ ω ∂P₀, ∀ j ∈ Finset.range n,
        ‖martingaleDiff c j ω‖ ≤ (x₀ : ℝ) + (j : ℝ) + 1 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦
        ae_norm_martingaleDiff_le_of_dirac c x₀ j
    filter_upwards [hall] with ω hω
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum hω)
  refine ⟨(hsum_meas.pow_const 2).aestronglyMeasurable,
    .of_bounded (C := (∑ j ∈ Finset.range n, ((x₀ : ℝ) + (j : ℝ) + 1)) ^ 2) ?_⟩
  filter_upwards [hae_sum] with ω hω
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hω 2

private lemma integral_sq_sum_martingaleDiff_le_of_dirac {c : ℕ+ → unitInterval} {B : ℝ}
    (hB : ∀ k : ℕ+, (k : ℝ) * (c k : ℝ) ≤ B) (x₀ : ℕ+) (n : ℕ) :
    ∫ ω, (∑ j ∈ Finset.range n, martingaleDiff c j ω) ^ 2
      ∂markovChainLaw (Measure.dirac x₀) (migrantKernel c) ≤ (n : ℝ) * B := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  induction n with
  | zero => simp
  | succ n ih =>
      let S : (ℕ → ℕ+) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, martingaleDiff c j ω
      have hcross_int : Integrable (fun ω ↦ S ω * martingaleDiff c n ω) P₀ := by
        have hfn : (fun ω ↦ S ω * martingaleDiff c n ω) =
            fun ω ↦ ∑ i ∈ Finset.range n, martingaleDiff c i ω * martingaleDiff c n ω := by
          ext ω
          exact Finset.sum_mul _ _ _
        rw [hfn]
        exact integrable_finsetSum (Finset.range n) fun i _ ↦
          integrable_mul_martingaleDiff_dirac c x₀ i n
      have hcross_zero : ∫ ω, S ω * martingaleDiff c n ω ∂P₀ = 0 := by
        have hfn : (fun ω ↦ S ω * martingaleDiff c n ω) =
            fun ω ↦ ∑ i ∈ Finset.range n, martingaleDiff c i ω * martingaleDiff c n ω := by
          ext ω
          exact Finset.sum_mul _ _ _
        rw [hfn, integral_finsetSum (Finset.range n) fun i _ ↦
          integrable_mul_martingaleDiff_dirac c x₀ i n]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        exact integral_mul_martingaleDiff_eq_zero_of_lt c x₀ (Finset.mem_range.mp hi)
      have hexpand : (fun ω ↦ (∑ j ∈ Finset.range (n + 1), martingaleDiff c j ω) ^ 2) =
          fun ω ↦ ((S ω) ^ 2 + 2 * (S ω * martingaleDiff c n ω)) +
            (martingaleDiff c n ω) ^ 2 := by
        ext ω
        rw [Finset.sum_range_succ]
        dsimp only [S]
        ring
      have hS2_int : Integrable (fun ω ↦ (S ω) ^ 2) P₀ :=
        integrable_sq_sum_martingaleDiff_dirac c x₀ n
      have h2cross_int : Integrable (fun ω ↦ 2 * (S ω * martingaleDiff c n ω)) P₀ :=
        hcross_int.const_mul 2
      have h12_int : Integrable (fun ω ↦ (S ω) ^ 2 + 2 * (S ω * martingaleDiff c n ω)) P₀ :=
        hS2_int.add h2cross_int
      have hd2_int : Integrable (fun ω ↦ (martingaleDiff c n ω) ^ 2) P₀ :=
        integrable_sq_martingaleDiff_dirac c x₀ n
      rw [hexpand, integral_add h12_int hd2_int, integral_add hS2_int h2cross_int,
        integral_const_mul, hcross_zero, mul_zero, add_zero]
      have hd_le := integral_sq_martingaleDiff_le_of_dirac hB x₀ n
      push_cast
      linarith

private lemma tendstoInMeasure_martingaleAvg_dirac {c : ℕ+ → unitInterval} {ρ : ℝ}
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ)) (x₀ : ℕ+) :
    TendstoInMeasure (markovChainLaw (Measure.dirac x₀) (migrantKernel c))
      (martingaleAvg c) atTop (fun _ ↦ 0) := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  obtain ⟨B, -, hB⟩ := exists_nonneg_mul_le_of_tendsto hρ
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε2_ne0 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2_pos).ne'
  have hupper : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (B / (n : ℝ)) / ENNReal.ofReal (ε ^ 2))
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _)
    have hdiv : Tendsto (fun n : ℕ ↦ B / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := B)).mul hinv
    have hofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (B / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hdiv
    simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const hofReal (.inr hε2_ne0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let g : (ℕ → ℕ+) → ℝ := fun ω ↦ (martingaleAvg c n ω) ^ 2
  have hg_meas : Measurable g := (measurable_martingaleAvg c n).pow_const 2
  have hrewrite : g =
      fun ω ↦ ((∑ j ∈ Finset.range n, martingaleDiff c j ω) ^ 2) / (n : ℝ) ^ 2 := by
    ext ω
    dsimp only [g, martingaleAvg]
    exact div_pow _ _ 2
  have hg_int : Integrable g P₀ := by
    rw [hrewrite]
    exact (integrable_sq_sum_martingaleDiff_dirac c x₀ n).div_const ((n : ℝ) ^ 2)
  have hg_int_le : ∫ ω, g ω ∂P₀ ≤ B / (n : ℝ) := by
    rw [hrewrite, integral_div]
    calc
      (∫ ω, (∑ j ∈ Finset.range n, martingaleDiff c j ω) ^ 2 ∂P₀) / (n : ℝ) ^ 2
        ≤ ((n : ℝ) * B) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right
            (integral_sq_sum_martingaleDiff_le_of_dirac hB x₀ n) (sq_nonneg _)
      _ = B / (n : ℝ) := by
          rw [sq, mul_div_mul_left B (n : ℝ) hn_pos.ne']
  have hset_eq : {ω : ℕ → ℕ+ | ε ≤ ‖martingaleAvg c n ω - 0‖} =
      {ω : ℕ → ℕ+ | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (g ω)} := by
    ext ω
    change ε ≤ ‖martingaleAvg c n ω - 0‖ ↔ ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (g ω)
    rw [sub_zero, Real.norm_eq_abs, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      ← sq_abs (martingaleAvg c n ω)]
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
  rw [hset_eq]
  calc
    P₀ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (g ω)}
      ≤ (∫⁻ ω, ENNReal.ofReal (g ω) ∂P₀) / ENNReal.ofReal (ε ^ 2) :=
        meas_ge_le_lintegral_div hg_meas.ennreal_ofReal.aemeasurable hε2_ne0 ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (∫ ω, g ω ∂P₀) / ENNReal.ofReal (ε ^ 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    _ ≤ ENNReal.ofReal (B / (n : ℝ)) / ENNReal.ofReal (ε ^ 2) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hg_int_le) _

private lemma tendstoInMeasure_div_migrantKernel_dirac
    {c : ℕ+ → unitInterval} {ρ : ℝ}
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x) (x₀ : ℕ+) :
    TendstoInMeasure (markovChainLaw (Measure.dirac x₀) (migrantKernel c))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 1 - ρ) := by
  set P₀ := markovChainLaw (Measure.dirac x₀) (migrantKernel c)
  have hsum := tendstoInMeasure_add
    (tendstoInMeasure_driftAvg hρ htrans (Measure.dirac x₀))
    (tendstoInMeasure_martingaleAvg_dirac hρ x₀)
  have hzero : TendstoInMeasure P₀
      (fun n ω ↦ ((ω n : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)) atTop (fun _ ↦ 0) := by
    refine hsum.congr' ?_ (EventuallyEq.of_eq (funext fun _ ↦ add_zero (0 : ℝ)))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact EventuallyEq.of_eq (funext fun ω ↦
      (div_sub_one_sub_eq_driftAvg_add_martingaleAvg c ρ hn ω).symm)
  rw [tendstoInMeasure_iff_norm] at hzero ⊢
  intro ε hε
  simpa only [sub_zero] using hzero ε hε

private lemma measurableSet_norm_div_sub_ge (ρ ε : ℝ) (n : ℕ) :
    MeasurableSet {ω : ℕ → ℕ+ | ε ≤ ‖((ω n : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)‖} := by
  have hm : Measurable fun ω : ℕ → ℕ+ ↦ ‖((ω n : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)‖ :=
    (Measurable.of_discrete :
      Measurable fun k : ℕ+ ↦ ‖((k : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)‖).comp
        (measurable_pi_apply n)
  exact measurableSet_Ici.preimage hm

/-! ### 2. Core transient law of large numbers (`\label{th:LLN}`) -/

/-- **Weak law of large numbers for transient `migrantKernel` chains.** If
`lim_{k → ∞} k c(k) = ρ` in `ℝ` and every state of `migrantKernel c` is transient, then for any
finite initial measure `ν` on `ℕ+`, the rescaled coordinate chain `ω n / n` converges in
`markovChainLaw ν (migrantKernel c)`-measure to `1 - ρ`. -/
theorem tendstoInMeasure_div_migrantKernel_of_isTransient
    {c : ℕ+ → unitInterval} {ρ : ℝ}
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel c))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 1 - ρ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  let A : ℕ → Set (ℕ → ℕ+) :=
    fun n ↦ {ω : ℕ → ℕ+ | ε ≤ ‖((ω n : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)‖}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := measurableSet_norm_div_sub_ge ρ ε
  have hdisint (n : ℕ) :
      markovChainLaw ν (migrantKernel c) (A n) =
        ∫⁻ x₀ : ℕ+, (migrantKernel c).markovChainKernel x₀ (A n) ∂ν := by
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply (hA_meas n) (Kernel.aemeasurable _)]
  simp_rw [show ∀ n, {x : ℕ → ℕ+ | ε ≤ ‖((x n : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)‖} = A n
    from fun _ ↦ rfl, hdisint]
  have hlim_pt : ∀ x₀ : ℕ+,
      Tendsto (fun n : ℕ ↦ (migrantKernel c).markovChainKernel x₀ (A n)) atTop (𝓝 0) := by
    intro x₀
    simp only [Kernel.markovChainKernel_apply]
    exact (tendstoInMeasure_iff_norm.mp
      (tendstoInMeasure_div_migrantKernel_dirac hρ htrans x₀)) ε hε
  have hdom := tendsto_lintegral_of_dominated_convergence (μ := ν)
    (F := fun n x₀ ↦ (migrantKernel c).markovChainKernel x₀ (A n))
    (f := fun _ ↦ 0) (fun _ ↦ (1 : ℝ≥0∞))
    (fun n ↦ Kernel.measurable_coe _ (hA_meas n))
    (fun n ↦ Eventually.of_forall fun x₀ ↦ prob_le_one)
    (by simp [measure_ne_top ν Set.univ])
    (Eventually.of_forall hlim_pt)
  simpa using hdom

/-- **Filtered weak law of large numbers for transient `migrantKernel` chains.** For any filtered
Markov chain `X` with transition kernel `migrantKernel c` on a finite measure space `(Ω, P)`, if
`lim_{k → ∞} k c(k) = ρ` in `ℝ` and every state of `migrantKernel c` is transient, then
`X_n / n` converges in `P`-measure to `1 - ρ`. -/
theorem IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_isTransient
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {ρ : ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 1 - ρ) := by
  have hlaw := hasLaw_markovChainLaw_of_isMarkovChain hMC
  have : IsFiniteMeasure (P.map (X 0)) := Measure.isFiniteMeasure_map P (X 0)
  have hcan :=
    Papers.arxiv_2304_06478.tendstoInMeasure_div_migrantKernel_of_isTransient
      hρ htrans (P.map (X 0))
  rw [tendstoInMeasure_iff_norm] at hcan ⊢
  intro ε hε
  refine (hcan ε hε).congr fun n ↦ ?_
  rw [← hlaw.map_eq,
    Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_norm_div_sub_ge ρ ε n)]
  rfl

/-- Real tail-probability formulation of
`IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_isTransient`: for every `ε > 0`,
`P.real {ω | ε ≤ |X_n(ω) / n - (1 - ρ)|} → 0` as `n → ∞`. -/
theorem IsMarkovChain.tendsto_real_abs_div_sub_ge_zero_of_isTransient
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {ρ : ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |((X n ω : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)|})
      atTop (𝓝 0) := by
  have h := (tendstoInMeasure_iff_measureReal_norm.mp
    (IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_isTransient hMC hρ htrans)) ε hε
  simpa only [Real.norm_eq_abs] using h

/-! ### 3. Subcritical ballistic regime `ρ < 1` (`\label{th:LLN}`) -/

/-- **Subcritical weak law of large numbers (real limit `ρ < 1`).** If `0 < c(k) < 1` for every
`k : ℕ+` and `lim_{k → ∞} k c(k) = ρ < 1` in `ℝ`, then for any finite initial measure `ν` on `ℕ+`,
`ω n / n` converges in `markovChainLaw ν (migrantKernel c)`-measure to `1 - ρ`. -/
theorem tendstoInMeasure_div_migrantKernel_of_tendsto_real
    {c : ℕ+ → unitInterval} {ρ : ℝ}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (hlt : ρ < 1) (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel c))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 1 - ρ) :=
  tendstoInMeasure_div_migrantKernel_of_isTransient hρ
    (isTransient_migrantKernel_of_tendsto_real hc hρ hlt) ν

/-- Filtered-process version of `tendstoInMeasure_div_migrantKernel_of_tendsto_real` on any finite
measure space. -/
theorem IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_real
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {ρ : ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (hlt : ρ < 1) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 1 - ρ) :=
  IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_isTransient hMC hρ
    (isTransient_migrantKernel_of_tendsto_real hc hρ hlt)

/-- **Subcritical weak law of large numbers (`ℝ≥0∞` limit `ρ < 1`).** If `0 < c(k) < 1` for every
`k : ℕ+` and `ENNReal.ofReal (k * c(k)) → ρ` with `ρ < 1`, then for any finite initial measure `ν`
on `ℕ+`, `ω n / n` converges in `markovChainLaw ν (migrantKernel c)`-measure to `1 - ρ.toReal`. -/
theorem tendstoInMeasure_div_migrantKernel_of_lt_one
    {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    (hlt : ρ < 1) (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel c))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 1 - ρ.toReal) := by
  have htop : ρ ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
  have hρ' : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ)))
      atTop (𝓝 (ENNReal.ofReal ρ.toReal)) := by rwa [ENNReal.ofReal_toReal htop]
  have hρ_real : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ.toReal) :=
    (tendsto_ofReal_mul_nhds_ofReal_iff ENNReal.toReal_nonneg).mp hρ'
  exact tendstoInMeasure_div_migrantKernel_of_isTransient hρ_real
    (isTransient_migrantKernel_of_lt_one hc hρ hlt) ν

/-- Filtered-process version of `tendstoInMeasure_div_migrantKernel_of_lt_one` on any finite
measure space. -/
theorem IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_lt_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {ρ : ℝ≥0∞} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 ρ))
    (hlt : ρ < 1) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 1 - ρ.toReal) := by
  have htop : ρ ≠ ∞ := (hlt.trans ENNReal.one_lt_top).ne
  have hρ' : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ)))
      atTop (𝓝 (ENNReal.ofReal ρ.toReal)) := by rwa [ENNReal.ofReal_toReal htop]
  have hρ_real : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ.toReal) :=
    (tendsto_ofReal_mul_nhds_ofReal_iff ENNReal.toReal_nonneg).mp hρ'
  exact IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_isTransient hMC hρ_real
    (isTransient_migrantKernel_of_lt_one hc hρ hlt)

/-- Explicit real tail-probability limit in the subcritical ballistic regime `ρ < 1`: for every
`ε > 0`, `P.real {ω | ε ≤ |X_n(ω) / n - (1 - ρ)|} → 0` as `n → ∞`. -/
theorem IsMarkovChain.tendsto_real_abs_div_sub_ge_zero_of_lt_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {ρ : ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 ρ))
    (hlt : ρ < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ |((X n ω : ℕ) : ℝ) / (n : ℝ) - (1 - ρ)|})
      atTop (𝓝 0) :=
  IsMarkovChain.tendsto_real_abs_div_sub_ge_zero_of_isTransient hMC hρ
    (isTransient_migrantKernel_of_tendsto_real hc hρ hlt) hε

/-! ### 4. Critical transient regime `ρ = 1` (`\label{th:LLN}` and `\label{thm:recurr_crit}`) -/

/-- **Critical transient weak law of large numbers (real limit `ρ = 1`).** If
`lim_{k → ∞} k c(k) = 1` in `ℝ` and every state of `migrantKernel c` is transient, then for any
finite initial measure `ν` on `ℕ+`, `ω n / n` converges in
`markovChainLaw ν (migrantKernel c)`-measure to `0`. -/
theorem tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient
    {c : ℕ+ → unitInterval}
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 1))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel c))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  simpa only [sub_self] using tendstoInMeasure_div_migrantKernel_of_isTransient hρ htrans ν

/-- Filtered-process version of `tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient`
on any finite measure space. -/
theorem IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hρ : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 1))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  simpa only [sub_self] using
    IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_isTransient hMC hρ htrans

/-- **Critical transient weak law of large numbers (`ℝ≥0∞` limit `ρ = 1`).** If
`ENNReal.ofReal (k * c(k)) → 1` and every state of `migrantKernel c` is transient, then for any
finite initial measure `ν` on `ℕ+`, `ω n / n` converges in
`markovChainLaw ν (migrantKernel c)`-measure to `0`. -/
theorem tendstoInMeasure_div_migrantKernel_of_eq_one_of_isTransient
    {c : ℕ+ → unitInterval}
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 1))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel c))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hρ_real : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 1) :=
    (tendsto_ofReal_mul_nhds_ofReal_iff zero_le_one).mp (by simpa using hρ)
  exact tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient hρ_real htrans ν

/-- Filtered-process version of `tendstoInMeasure_div_migrantKernel_of_eq_one_of_isTransient` on
any finite measure space. -/
theorem IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_eq_one_of_isTransient
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hρ : Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (c k : ℝ))) atTop (𝓝 1))
    (htrans : ∀ x : ℕ+, (migrantKernel c).IsTransient x) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hρ_real : Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 1) :=
    (tendsto_ofReal_mul_nhds_ofReal_iff zero_le_one).mp (by simpa using hρ)
  exact IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient
    hMC hρ_real htrans

private lemma tendsto_mul_nhds_one_of_eta {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ}
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη_lim : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (c k : ℝ)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun k : ℕ+ ↦ 1 + η k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hη_lim
  refine hlim.congr fun k ↦ ?_
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  rw [hc_eta k, mul_div_cancel₀ _ hk_ne]

/-- **Unconditional critical weak law of large numbers.** If `0 < c(k) < 1` and
`c(k) = (1 + η(k)) / k` for all `k : ℕ+`, with `η(k) → 0` as `k → ∞` and
`η(x) ≤ -1 / (1 + x)` eventually, then `ω n / n` converges in
`markovChainLaw ν (migrantKernel c)`-measure to `0` for every finite initial measure `ν` on `ℕ+`. -/
theorem tendstoInMeasure_div_migrantKernel_of_eta_eventually_le
    {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ}
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hη_le : ∀ᶠ x : ℕ+ in atTop, η x ≤ -(1 / (1 + (x : ℝ))))
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel c))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) :=
  tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient
    (tendsto_mul_nhds_one_of_eta hc_eta hη_lim)
    (isTransient_migrantKernel_of_eta_eventually_le hc hc_eta hη_le) ν

/-- Filtered-process version of `tendstoInMeasure_div_migrantKernel_of_eta_eventually_le` on any
finite measure space. -/
theorem IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_eta_eventually_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {c : ℕ+ → unitInterval} {η : ℕ+ → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel c) P)
    (hc : ∀ k : ℕ+, 0 < (c k : ℝ) ∧ (c k : ℝ) < 1)
    (hc_eta : ∀ k : ℕ+, (c k : ℝ) = (1 + η k) / (k : ℝ))
    (hη_lim : Tendsto η atTop (𝓝 0))
    (hη_le : ∀ᶠ x : ℕ+ in atTop, η x ≤ -(1 / (1 + (x : ℝ)))) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) :=
  IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_one_of_isTransient hMC
    (tendsto_mul_nhds_one_of_eta hc_eta hη_lim)
    (isTransient_migrantKernel_of_eta_eventually_le hc hc_eta hη_le)

end Papers.arxiv_2304_06478
