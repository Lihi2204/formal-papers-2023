module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2307_07406.Basic
public import Papers.arxiv_2307_07406.SamplingMoments
public import Papers.arxiv_2307_07406.FedAvgSystem
public import Papers.arxiv_2307_07406.FedAvgMartingale

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Noisy-FedAvg` Local Gradient Trajectory and Client-Drift Bounds

This module formalizes the client-level local gradient trajectory estimate and the global-to-local
client-drift estimate for `Noisy-FedAvg` (`arXiv:2307.07406v1`, Appendix A, Lemma 3 and Lemma 2)
in a real Hilbert space `H` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_07406.noisyFedAvg_localGrad_sum_bound`,
  `Papers.arxiv_2307_07406.noisyFedAvg_localGrad_sum_bound_paper`: local gradient trajectory
  bounds `∑ t ∈ range τ, E[‖∇f_i(w_{k,t}^{(i)})‖²] ≤ 4 τ E[‖∇f_i(w_k)‖²] + 8 L² τ N_{k,i}² + σ²`
  and the paper's stated `4 L² τ (2 + 3 η² L²) N_{k,i}²` form for all `0 ≤ η`,
  `η * L * E ≤ 1 / 2`, and `τ ≤ E`.
* `Papers.arxiv_2307_07406.noisyFedAvg_clientDrift_bound`,
  `Papers.arxiv_2307_07406.noisyFedAvg_clientDrift_bound_paper`: strengthened zero-`uTrue`
  Gronwall client-drift bound and the exact stated bound of Lemma 2 for
  `∑ τ ∈ range E, E[‖∇f(w_k) - u_{k,τ}‖²]` under `0 ≤ η` and `η * L * E ≤ 1 / 2`.

## Source correspondence

* Appendix A, Lemma 3 (`root_one_column.tex`, lines 1276–1351):
  `noisyFedAvg_localGrad_sum_bound`, `noisyFedAvg_localGrad_sum_bound_paper`.
* Appendix A, Lemma 2 (`root_one_column.tex`, lines 1103–1275):
  `noisyFedAvg_clientDrift_bound`, `noisyFedAvg_clientDrift_bound_paper`.

## Formalization notes

* In `arXiv:2307.07406v1`, the proofs of Lemma 2 and Lemma 3 invoke the unscaled multi-step
  second-moment inequalities in Appendix A, Eqs. (53)-(54); applying discrete `L²` Minkowski and
  Gronwall bounds directly to the martingale-difference decomposition establishes both Lemma 3 and
  Lemma 2 verbatim for all `η * L * E ≤ 1 / 2` (and eliminates the `u_{k,τ}` term in
  `noisyFedAvg_clientDrift_bound`).
-/

open Finset MeasureTheory ProbabilityTheory Filter

open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2307_07406

public section

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### `L²(μ)` Minkowski, discrete Gronwall, and finite-sum helpers -/

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure μ] in
private lemma integral_norm_mul_integrable {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) μ := by
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  have hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ := hg.integrable_norm_pow (by norm_num)
  refine (hf2.add hg2).mono' (hf.norm.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  change ‖f ω‖ * ‖g ω‖ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖), mul_nonneg (norm_nonneg (f ω)) (norm_nonneg (g ω))]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure μ] in
private lemma integral_norm_mul_le_sqrt {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  have hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ := hg.integrable_norm_pow (by norm_num)
  have hfg : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) μ := integral_norm_mul_integrable hf hg
  set A := ∫ ω, ‖f ω‖ ^ 2 ∂μ
  set B := ∫ ω, ‖g ω‖ ^ 2 ∂μ
  set C := ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have hnn : 0 ≤ ∫ ω, (t * ‖f ω‖ - ‖g ω‖) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (t * ‖f ω‖ - ‖g ω‖) ^ 2 ∂μ = t ^ 2 * A - 2 * t * C + B := by
      have heq : (fun ω ↦ (t * ‖f ω‖ - ‖g ω‖) ^ 2) =
          fun ω ↦ (t ^ 2 * ‖f ω‖ ^ 2 - 2 * t * (‖f ω‖ * ‖g ω‖)) + ‖g ω‖ ^ 2 := by
        ext ω; ring
      rw [heq, integral_add (f := fun ω ↦ t ^ 2 * ‖f ω‖ ^ 2 - 2 * t * (‖f ω‖ * ‖g ω‖))
          (g := fun ω ↦ ‖g ω‖ ^ 2) ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
        integral_sub (f := fun ω ↦ t ^ 2 * ‖f ω‖ ^ 2)
          (g := fun ω ↦ 2 * t * (‖f ω‖ * ‖g ω‖)) (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  have hAC : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hA with hA0 | hA_pos
    · have h0 : ∀ t : ℝ, 2 * t * C ≤ B := fun t ↦ by
        have hq := hquad t
        rw [← hA0, mul_zero, zero_sub] at hq
        linarith
      rcases eq_or_lt_of_le hC with hC0 | hC_pos
      · rw [← hC0, ← hA0]; norm_num
      · exfalso
        have := h0 ((B + 1) / (2 * C))
        have hmul : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
        linarith
    · have hq := hquad (C / A)
      have hrew : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hA_pos.ne']; ring
      rw [hrew, div_nonneg_iff] at hq
      rcases hq with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hAC
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure μ] in
private lemma sqrt_integral_norm_add_le {f g : Ω → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt (∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) := by
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  have hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) μ := hg.integrable_norm_pow (by norm_num)
  have hfg2 : Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) μ :=
    (hf.add hg).integrable_norm_pow (by norm_num)
  have hfg : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) μ := integral_norm_mul_integrable hf hg
  have hpt : ∀ ω, ‖f ω + g ω‖ ^ 2 ≤ (‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖)) + ‖g ω‖ ^ 2 := fun ω ↦ by
    have h1 : ‖f ω + g ω‖ ^ 2 ≤ (‖f ω‖ + ‖g ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f ω) (g ω)) 2
    nlinarith
  have hdom : Integrable (fun ω ↦ (‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖)) + ‖g ω‖ ^ 2) μ :=
    (hf2.add (hfg.const_mul 2)).add hg2
  have hint : ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ ≤
      (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) ^ 2 := by
    calc ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ((‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖)) + ‖g ω‖ ^ 2) ∂μ :=
          integral_mono hfg2 hdom hpt
      _ = ∫ ω, ‖f ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖f ω‖ * ‖g ω‖ ∂μ + ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
          rw [integral_add (f := fun ω ↦ ‖f ω‖ ^ 2 + 2 * (‖f ω‖ * ‖g ω‖))
              (g := fun ω ↦ ‖g ω‖ ^ 2) (hf2.add (hfg.const_mul 2)) hg2,
            integral_add (f := fun ω ↦ ‖f ω‖ ^ 2)
              (g := fun ω ↦ 2 * (‖f ω‖ * ‖g ω‖)) hf2 (hfg.const_mul 2),
            integral_const_mul]
      _ ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ +
            2 * (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) +
            ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
          gcongr; exact integral_norm_mul_le_sqrt hf hg
      _ = (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) ^ 2 := by
          have hA : Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
          have hB : Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ :=
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
          linarith [show (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) ^ 2 =
            Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) ^ 2 +
              2 * (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) +
            Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) ^ 2 by ring]
  calc Real.sqrt (∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ)
      ≤ Real.sqrt ((Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ)) ^ 2) := Real.sqrt_le_sqrt hint
    _ = Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂μ) :=
        Real.sqrt_sq (by positivity)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure μ] in
private lemma memLp_two_range_sum (m : ℕ) (f : ℕ → Ω → H) (hf : ∀ s, MemLp (f s) 2 μ) :
    MemLp (fun ω ↦ ∑ s ∈ Finset.range m, f s ω) 2 μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf m)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure μ] in
private lemma sqrt_integral_norm_sum_range_le (t : ℕ) (f : ℕ → Ω → H)
    (hf : ∀ s, MemLp (f s) 2 μ) :
    Real.sqrt (∫ ω, ‖∑ s ∈ Finset.range t, f s ω‖ ^ 2 ∂μ) ≤
      ∑ s ∈ Finset.range t, Real.sqrt (∫ ω, ‖f s ω‖ ^ 2 ∂μ) := by
  induction t with
  | zero => simp
  | succ m ih =>
    have heq : (fun ω ↦ ‖∑ s ∈ Finset.range (m + 1), f s ω‖ ^ 2) =
        fun ω ↦ ‖(∑ s ∈ Finset.range m, f s ω) + f m ω‖ ^ 2 := by
      ext ω; rw [Finset.sum_range_succ]
    rw [heq, Finset.sum_range_succ]
    exact (sqrt_integral_norm_add_le (memLp_two_range_sum m f hf) (hf m)).trans (by linarith)

private lemma four_sq_le_weighted (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ (9 / 4 : ℝ) * a ^ 2 + (9 / 2 : ℝ) * b ^ 2 + 4 * c ^ 2 + 12 * d ^ 2 := by
  have h1 := add_sq_le_weighted (by norm_num : (0 : ℝ) < 1 / 2) (a + b) (c + d)
  have h2 := add_sq_le_weighted (by norm_num : (0 : ℝ) < 1 / 2) a b
  have h3 := add_sq_le_weighted (by norm_num : (0 : ℝ) < 1 / 3) c d
  norm_num at h1 h2 h3
  have hrew : a + b + c + d = (a + b) + (c + d) := by ring
  rw [hrew]
  linarith

private lemma four_sq_le_drift (x₁ x₂ x₃ x₄ : ℝ) :
    (x₁ + x₂ + x₃ + x₄) ^ 2 ≤ 9 * x₁ ^ 2 + (9 / 4 : ℝ) * x₂ ^ 2 + 3 * x₃ ^ 2 + 9 * x₄ ^ 2 := by
  nlinarith [sq_nonneg (9 * x₁ - (9 / 4 : ℝ) * x₂), sq_nonneg (9 * x₁ - 3 * x₃),
    sq_nonneg (9 * x₁ - 9 * x₄), sq_nonneg ((9 / 4 : ℝ) * x₂ - 3 * x₃),
    sq_nonneg ((9 / 4 : ℝ) * x₂ - 9 * x₄), sq_nonneg (3 * x₃ - 9 * x₄)]

private lemma sum_range_id_eq (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cube_eq (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ^ 3 = ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cube_le_quartic_div_four (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 / 4 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith [sq_nonneg ((k : ℝ) - 1)]

private lemma gronwall_sum_le {a G σ : ℝ} (ha : 0 ≤ a) {X : ℕ → ℝ}
    (hstep : ∀ t, X t ≤ G + a * ∑ s ∈ Finset.range t, X s + a * σ * Real.sqrt (t : ℝ)) :
    ∀ t : ℕ, G + a * ∑ s ∈ Finset.range t, X s ≤ (1 + a) ^ t * G +
      a ^ 2 * σ * ∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ) := by
  let U : ℕ → ℝ := fun t ↦ G + a * ∑ s ∈ Finset.range t, X s
  intro t
  change U t ≤ _
  induction t with
  | zero => simp [U]
  | succ m ih =>
    have hU_rec : U (m + 1) ≤ (1 + a) * U m + a ^ 2 * σ * Real.sqrt (m : ℝ) := by
      have hUm : U (m + 1) = U m + a * X m := by
        dsimp only [U]
        rw [Finset.sum_range_succ]
        ring
      have hXm : X m ≤ U m + a * σ * Real.sqrt (m : ℝ) := hstep m
      nlinarith
    have hpow : (1 + a) * ((1 + a) ^ m * G) = (1 + a) ^ (m + 1) * G := by
      rw [pow_succ']; ring
    have hsum_shift :
        (1 + a) * (a ^ 2 * σ * ∑ j ∈ Finset.range m, (1 + a) ^ (m - 1 - j) * Real.sqrt (j : ℝ)) +
          a ^ 2 * σ * Real.sqrt (m : ℝ) =
        a ^ 2 * σ * ∑ j ∈ Finset.range (m + 1), (1 + a) ^ (m - j) * Real.sqrt (j : ℝ) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_add]
      have hinner : (1 + a) * ∑ j ∈ Finset.range m, (1 + a) ^ (m - 1 - j) * Real.sqrt (j : ℝ) =
          ∑ j ∈ Finset.range m, (1 + a) ^ (m - j) * Real.sqrt (j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hsub : m - j = (m - 1 - j) + 1 := by omega
        rw [hsub, pow_succ']
        ring
      have heq1 : (1 + a) * (a ^ 2 * σ * ∑ j ∈ Finset.range m,
            (1 + a) ^ (m - 1 - j) * Real.sqrt (j : ℝ)) =
          a ^ 2 * σ * ((1 + a) * ∑ j ∈ Finset.range m,
            (1 + a) ^ (m - 1 - j) * Real.sqrt (j : ℝ)) := by ring
      rw [heq1, hinner]
    have h1a : 0 ≤ 1 + a := by linarith
    calc U (m + 1) ≤ (1 + a) * U m + a ^ 2 * σ * Real.sqrt (m : ℝ) := hU_rec
      _ ≤ (1 + a) * ((1 + a) ^ m * G +
            a ^ 2 * σ * ∑ j ∈ Finset.range m, (1 + a) ^ (m - 1 - j) * Real.sqrt (j : ℝ)) +
            a ^ 2 * σ * Real.sqrt (m : ℝ) := by gcongr
      _ = (1 + a) ^ (m + 1) * G +
            a ^ 2 * σ * ∑ j ∈ Finset.range (m + 1), (1 + a) ^ (m - j) * Real.sqrt (j : ℝ) := by
          nlinarith [hpow, hsum_shift]

private lemma gronwall_sqrt_step_le {a G σ : ℝ} (ha : 0 ≤ a) {X : ℕ → ℝ}
    (hstep : ∀ t, X t ≤ G + a * ∑ s ∈ Finset.range t, X s + a * σ * Real.sqrt (t : ℝ)) (t : ℕ) :
    X t ≤ (1 + a) ^ t * G + a * σ * Real.sqrt (t : ℝ) +
      a ^ 2 * σ * ∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ) := by
  linarith [hstep t, gronwall_sum_le ha hstep t]

private lemma weighted_sqrt_conv_sq_le {a : ℝ} (ha : 0 ≤ a) {t : ℕ}
    (hat : a * (t : ℝ) ≤ 1 / 2) :
    (∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ)) ^ 2 ≤
      (3 / 2 : ℝ) * (t : ℝ) ^ 3 := by
  have hexp_1 : (1 + a) ^ (2 * t) ≤ 3 := by
    calc (1 + a) ^ (2 * t)
        ≤ (Real.exp a) ^ (2 * t) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) (2 * t)
      _ = Real.exp (((2 * t : ℕ) : ℝ) * a) := (Real.exp_nat_mul a (2 * t)).symm
      _ = Real.exp (2 * (a * (t : ℝ))) := by push_cast; ring_nf
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
    (fun j ↦ (1 + a) ^ (t - 1 - j)) (fun j ↦ Real.sqrt (j : ℝ))
  have hpow2 : ∀ j ∈ Finset.range t, ((1 + a) ^ (t - 1 - j)) ^ 2 =
      (1 + a) ^ (2 * (t - 1 - j)) := fun j _ ↦ by
    rw [← pow_mul, mul_comm (t - 1 - j) 2]
  have hsqrt2 : ∑ j ∈ Finset.range t, (Real.sqrt (j : ℝ)) ^ 2 = ∑ j ∈ Finset.range t, (j : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Nat.cast_nonneg j)
  rw [Finset.sum_congr rfl hpow2, hsqrt2] at hcs0
  have hsum_3t : ∑ j ∈ Finset.range t, (1 + a) ^ (2 * (t - 1 - j)) ≤ 3 * (t : ℝ) := by
    calc ∑ j ∈ Finset.range t, (1 + a) ^ (2 * (t - 1 - j))
        ≤ ∑ _j ∈ Finset.range t, (3 : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < t := Finset.mem_range.mp hj
          exact (pow_le_pow_right₀ (by linarith) (by omega)).trans hexp_1
      _ = 3 * (t : ℝ) := by simp [mul_comm]
  calc (∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ)) ^ 2
      ≤ (∑ j ∈ Finset.range t, (1 + a) ^ (2 * (t - 1 - j))) *
          ∑ j ∈ Finset.range t, (j : ℝ) := hcs0
    _ ≤ (3 * (t : ℝ)) * ((t : ℝ) ^ 2 / 2) :=
        mul_le_mul hsum_3t (sum_range_id_le t)
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
    _ = (3 / 2 : ℝ) * (t : ℝ) ^ 3 := by ring

private lemma one_add_pow_sub_one_sq_le {a : ℝ} (ha : 0 ≤ a) {t : ℕ}
    (hat : a * (t : ℝ) ≤ 1 / 2) :
    ((1 + a) ^ t - 1) ^ 2 ≤ (16 / 9 : ℝ) * a ^ 2 * (t : ℝ) ^ 2 := by
  have hgeom : (1 + a) ^ t - 1 = a * ∑ s ∈ Finset.range t, (1 + a) ^ s := by
    have h := geom_sum_mul (1 + a) t
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
    (fun _ ↦ (1 : ℝ)) (fun s ↦ (1 + a) ^ s)
  have hpow2 : ∀ s ∈ Finset.range t, ((1 + a) ^ s) ^ 2 = (1 + a) ^ (2 * s) := fun s _ ↦ by
    rw [← pow_mul, mul_comm s 2]
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Finset.sum_congr rfl hpow2] at hcs
  have hsum_le : ∑ s ∈ Finset.range t, (1 + a) ^ (2 * s) ≤ (16 / 9 : ℝ) * (t : ℝ) :=
    (sum_range_one_add_pow_two_mul_le ha hat).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) (Nat.cast_nonneg t))
  rw [hgeom, mul_pow]
  calc a ^ 2 * (∑ s ∈ Finset.range t, (1 + a) ^ s) ^ 2
      ≤ a ^ 2 * ((t : ℝ) * ∑ s ∈ Finset.range t, (1 + a) ^ (2 * s)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg a)
    _ ≤ a ^ 2 * ((t : ℝ) * ((16 / 9 : ℝ) * (t : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg t))
          (sq_nonneg a)
    _ = (16 / 9 : ℝ) * a ^ 2 * (t : ℝ) ^ 2 := by ring

/-! ### Shared local-iterate `L²(μ)` drift and gradient-norm recurrence -/

private lemma localIterate_drift_sqrt_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (c : ℝ) (k : ℕ) (i : Fin sys.n) (t : ℕ) :
    Real.sqrt (∫ ω, ‖sys.localIterateOfScale η c k t i ω -
        sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (sys.N_sq k i) +
        η * ∑ s ∈ Finset.range t,
          Real.sqrt (∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k s i ω)‖ ^ 2 ∂μ) +
        η * sys.σ * Real.sqrt (t : ℝ) := by
  let w : Ω → H := sys.globalIterateOfScale η c k
  let wt : Ω → H := fun ω ↦ sys.localIterateOfScale η c k t i ω
  let fν : Ω → H := fun ω ↦ sys.ν k i ω
  let fgrad : ℕ → Ω → H := fun s ω ↦ (-η) • sys.gradF i (sys.localIterateOfScale η c k s i ω)
  let fnoise : Ω → H := fun ω ↦
    (-η) • ∑ s ∈ Finset.range t,
      (sys.gHatOfScale η c k s i ω - sys.gradF i (sys.localIterateOfScale η c k s i ω))
  have hfν_L2 : MemLp fν 2 μ := sys.hν_L2 k i
  have hfgrad_L2 : ∀ s, MemLp (fgrad s) 2 μ := fun s ↦
    (sys.gradF_localIterateOfScale_memLp_two η c k s i).const_smul (-η)
  have hfgrad_sum_L2 : MemLp (fun ω ↦ ∑ s ∈ Finset.range t, fgrad s ω) 2 μ :=
    memLp_two_range_sum t fgrad hfgrad_L2
  have hfnoise_L2 : MemLp fnoise 2 μ :=
    (memLp_two_range_sum t (fun s ω ↦ sys.gHatOfScale η c k s i ω -
      sys.gradF i (sys.localIterateOfScale η c k s i ω)) fun s ↦
        (sys.gHatOfScale_memLp_two η c k s i).sub
          (sys.gradF_localIterateOfScale_memLp_two η c k s i)).const_smul (-η)
  have hdiff_eq : ∀ ω, wt ω - w ω =
      fν ω + ((∑ s ∈ Finset.range t, fgrad s ω) + fnoise ω) := by
    intro ω
    have hloc := sys.localIterateOfScale_eq_sum η c k t i ω
    dsimp only [wt, w, fν, fgrad, fnoise]
    have hfg_sum : ∑ s ∈ Finset.range t,
          (-η) • sys.gradF i (sys.localIterateOfScale η c k s i ω) =
        -(η • ∑ s ∈ Finset.range t, sys.gradF i (sys.localIterateOfScale η c k s i ω)) := by
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.smul_sum]
    rw [hloc, hfg_sum, neg_smul, Finset.sum_sub_distrib, smul_sub]
    abel
  have hm1 : Real.sqrt (∫ ω, ‖wt ω - w ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖fν ω‖ ^ 2 ∂μ) +
        Real.sqrt (∫ ω, ‖∑ s ∈ Finset.range t, fgrad s ω‖ ^ 2 ∂μ) +
        Real.sqrt (∫ ω, ‖fnoise ω‖ ^ 2 ∂μ) := by
    simp_rw [hdiff_eq]
    have hstep1 := sqrt_integral_norm_add_le (f := fν)
      (g := fun ω ↦ (∑ s ∈ Finset.range t, fgrad s ω) + fnoise ω)
      hfν_L2 (hfgrad_sum_L2.add hfnoise_L2)
    have hstep2 := sqrt_integral_norm_add_le (f := fun ω ↦ ∑ s ∈ Finset.range t, fgrad s ω)
      (g := fnoise) hfgrad_sum_L2 hfnoise_L2
    linarith
  have hν_le : Real.sqrt (∫ ω, ‖fν ω‖ ^ 2 ∂μ) ≤ Real.sqrt (sys.N_sq k i) :=
    Real.sqrt_le_sqrt (sys.hν_var k i)
  have hgrad_sum : Real.sqrt (∫ ω, ‖∑ s ∈ Finset.range t, fgrad s ω‖ ^ 2 ∂μ) ≤
      η * ∑ s ∈ Finset.range t,
        Real.sqrt (∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k s i ω)‖ ^ 2 ∂μ) := by
    have hcs := sqrt_integral_norm_sum_range_le t fgrad hfgrad_L2
    have hterm : ∀ s : ℕ, Real.sqrt (∫ ω, ‖fgrad s ω‖ ^ 2 ∂μ) =
        η * Real.sqrt (∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k s i ω)‖ ^ 2 ∂μ) := by
      intro s
      have hnorm : (fun ω ↦ ‖fgrad s ω‖ ^ 2) =
          fun ω ↦ η ^ 2 * ‖sys.gradF i (sys.localIterateOfScale η c k s i ω)‖ ^ 2 := by
        ext ω
        dsimp only [fgrad]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη_nn, mul_pow]
      rw [hnorm, integral_const_mul, Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη_nn]
    simp_rw [hterm, ← Finset.mul_sum] at hcs
    exact hcs
  have hnoise_le : Real.sqrt (∫ ω, ‖fnoise ω‖ ^ 2 ∂μ) ≤ η * sys.σ * Real.sqrt (t : ℝ) := by
    have hmart := integral_gHat_sub_gradF_sum_norm_sq_le sys η c k i t
    have hnorm : (fun ω ↦ ‖fnoise ω‖ ^ 2) = fun ω ↦
        η ^ 2 * ‖∑ s ∈ Finset.range t,
          (sys.gHatOfScale η c k s i ω -
            sys.gradF i (sys.localIterateOfScale η c k s i ω))‖ ^ 2 := by
      ext ω
      dsimp only [fnoise]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hη_nn, mul_pow]
    rw [hnorm, integral_const_mul]
    have hmul : η ^ 2 * ∫ ω, ‖∑ s ∈ Finset.range t,
          (sys.gHatOfScale η c k s i ω -
            sys.gradF i (sys.localIterateOfScale η c k s i ω))‖ ^ 2 ∂μ ≤
        (η * sys.σ * Real.sqrt (t : ℝ)) ^ 2 := by
      calc η ^ 2 * ∫ ω, ‖∑ s ∈ Finset.range t,
            (sys.gHatOfScale η c k s i ω -
              sys.gradF i (sys.localIterateOfScale η c k s i ω))‖ ^ 2 ∂μ
          ≤ η ^ 2 * ((t : ℝ) * sys.σ ^ 2) :=
            mul_le_mul_of_nonneg_left hmart (sq_nonneg η)
        _ = (η * sys.σ) ^ 2 * (Real.sqrt (t : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg t)]; ring
        _ = (η * sys.σ * Real.sqrt (t : ℝ)) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt hmul).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg hη_nn sys.hσ) (Real.sqrt_nonneg _)))
  linarith

private lemma localGrad_step_sqrt_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (c : ℝ) (k : ℕ) (i : Fin sys.n) (t : ℕ) :
    Real.sqrt (∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ) ≤
      (Real.sqrt (∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ) +
          sys.L * Real.sqrt (sys.N_sq k i)) +
        (η * sys.L) * ∑ s ∈ Finset.range t,
          Real.sqrt (∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k s i ω)‖ ^ 2 ∂μ) +
        (η * sys.L) * sys.σ * Real.sqrt (t : ℝ) := by
  let w : Ω → H := sys.globalIterateOfScale η c k
  let wt : Ω → H := fun ω ↦ sys.localIterateOfScale η c k t i ω
  let gt : Ω → H := fun ω ↦ sys.gradF i (wt ω)
  let gw : Ω → H := fun ω ↦ sys.gradF i (w ω)
  let gdiff : Ω → H := fun ω ↦ gt ω - gw ω
  have hgw_L2 : MemLp gw 2 μ := sys.gradF_globalIterateOfScale_memLp_two η c k i
  have hgt_L2 : MemLp gt 2 μ := sys.gradF_localIterateOfScale_memLp_two η c k t i
  have hgdiff_L2 : MemLp gdiff 2 μ := hgt_L2.sub hgw_L2
  have h1 : Real.sqrt (∫ ω, ‖gt ω‖ ^ 2 ∂μ) ≤
      Real.sqrt (∫ ω, ‖gw ω‖ ^ 2 ∂μ) + Real.sqrt (∫ ω, ‖gdiff ω‖ ^ 2 ∂μ) := by
    have heq : (fun ω ↦ ‖gt ω‖ ^ 2) = fun ω ↦ ‖gw ω + gdiff ω‖ ^ 2 := by
      ext ω; simp [gdiff]
    rw [heq]
    exact sqrt_integral_norm_add_le hgw_L2 hgdiff_L2
  have hlip_int : ∫ ω, ‖gdiff ω‖ ^ 2 ∂μ ≤ sys.L ^ 2 * ∫ ω, ‖wt ω - w ω‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, ‖gdiff ω‖ ^ 2 ≤ sys.L ^ 2 * ‖wt ω - w ω‖ ^ 2 := fun ω ↦ by
      have hlip := (sys.hSmooth i).lipschitz (wt ω) (w ω)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      nlinarith
    have hwt_w_sq : Integrable (fun ω ↦ ‖wt ω - w ω‖ ^ 2) μ :=
      ((sys.localIterateOfScale_memLp_two η c k t i).sub
        (sys.globalIterateOfScale_memLp_two η c k)).integrable_norm_pow (by norm_num)
    calc ∫ ω, ‖gdiff ω‖ ^ 2 ∂μ
        ≤ ∫ ω, sys.L ^ 2 * ‖wt ω - w ω‖ ^ 2 ∂μ :=
          integral_mono (hgdiff_L2.integrable_norm_pow (by norm_num))
            (hwt_w_sq.const_mul _) hpt
      _ = sys.L ^ 2 * ∫ ω, ‖wt ω - w ω‖ ^ 2 ∂μ := integral_const_mul _ _
  have hsqrt_gdiff : Real.sqrt (∫ ω, ‖gdiff ω‖ ^ 2 ∂μ) ≤
      sys.L * Real.sqrt (∫ ω, ‖wt ω - w ω‖ ^ 2 ∂μ) := by
    calc Real.sqrt (∫ ω, ‖gdiff ω‖ ^ 2 ∂μ)
        ≤ Real.sqrt (sys.L ^ 2 * ∫ ω, ‖wt ω - w ω‖ ^ 2 ∂μ) := Real.sqrt_le_sqrt hlip_int
      _ = sys.L * Real.sqrt (∫ ω, ‖wt ω - w ω‖ ^ 2 ∂μ) := by
          rw [Real.sqrt_mul (sq_nonneg sys.L), Real.sqrt_sq sys.hL.le]
  have hmulL := mul_le_mul_of_nonneg_left
    (localIterate_drift_sqrt_le sys hη_nn c k i t) sys.hL.le
  linarith

/-! ### Local gradient trajectory sum bounds -/

/-- Local gradient trajectory bound: for any `0 ≤ η`, `η * L * E ≤ 1 / 2`, round `k`, client `i`,
and `τ ≤ E`,
`∑ t ∈ Finset.range τ, ∫ ω, ‖∇f_i(w_{k,t}^{(i)} ω)‖ ^ 2 ∂μ ≤`
`  4 * τ * ∫ ω, ‖∇f_i(w_k ω)‖ ^ 2 ∂μ + 8 * L ^ 2 * τ * N_sq k i + σ ^ 2`. -/
theorem noisyFedAvg_localGrad_sum_bound (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2)
    (c : ℝ) (k : ℕ) (i : Fin sys.n) {τ : ℕ} (hτ : τ ≤ sys.E) :
    ∑ t ∈ Finset.range τ,
        ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ ≤
      4 * (τ : ℝ) * ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
        8 * sys.L ^ 2 * (τ : ℝ) * sys.N_sq k i + sys.σ ^ 2 := by
  have hηLτ : η * sys.L * (τ : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hτ) (mul_nonneg hη_nn sys.hL.le)).trans hηLE
  set a : ℝ := η * sys.L
  set G_k : ℝ := Real.sqrt (∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ)
  set N_k : ℝ := Real.sqrt (sys.N_sq k i)
  set X : ℕ → ℝ := fun t ↦
    Real.sqrt (∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ)
  have ha_nn : 0 ≤ a := mul_nonneg hη_nn sys.hL.le
  have hX_nn : ∀ t, 0 ≤ X t := fun _ ↦ Real.sqrt_nonneg _
  have hG_sq : G_k ^ 2 = ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hN_sq : N_k ^ 2 = sys.N_sq k i := Real.sq_sqrt (sys.hN_sq k i)
  have hX_sq : ∀ t, X t ^ 2 = ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ :=
    fun t ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hstep : ∀ t : ℕ, X t ≤ (G_k + sys.L * N_k) + a * ∑ s ∈ Finset.range t, X s +
      a * sys.σ * Real.sqrt (t : ℝ) :=
    localGrad_step_sqrt_le sys hη_nn c k i
  have hsq_t : ∀ t ∈ Finset.range τ,
      X t ^ 2 ≤ (9 / 4 : ℝ) * (1 + a) ^ (2 * t) * G_k ^ 2 +
        (9 / 2 : ℝ) * (1 + a) ^ (2 * t) * sys.L ^ 2 * N_k ^ 2 +
        4 * a ^ 2 * sys.σ ^ 2 * (t : ℝ) +
        18 * a ^ 4 * sys.σ ^ 2 * (t : ℝ) ^ 3 := by
    intro t ht
    have hXt := gronwall_sqrt_step_le ha_nn hstep t
    have ht_lt : t < τ := Finset.mem_range.mp ht
    have h_at : a * (t : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht_lt.le) ha_nn).trans hηLτ
    have hcs_j := weighted_sqrt_conv_sq_le ha_nn h_at
    have h4sq := four_sq_le_weighted ((1 + a) ^ t * G_k) ((1 + a) ^ t * (sys.L * N_k))
      (a * sys.σ * Real.sqrt (t : ℝ))
      (a ^ 2 * sys.σ * ∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ))
    have hXt_sq : X t ^ 2 ≤ ((1 + a) ^ t * G_k + (1 + a) ^ t * (sys.L * N_k) +
        a * sys.σ * Real.sqrt (t : ℝ) +
        a ^ 2 * sys.σ * ∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ)) ^ 2 := by
      refine pow_le_pow_left₀ (hX_nn t) ?_ 2
      nlinarith [hXt]
    have hpow2t : ((1 + a) ^ t) ^ 2 = (1 + a) ^ (2 * t) := by
      rw [← pow_mul, mul_comm t 2]
    have hsqrt_t : (Real.sqrt (t : ℝ)) ^ 2 = (t : ℝ) := Real.sq_sqrt (Nat.cast_nonneg t)
    have hterm4 : 12 * (a ^ 2 * sys.σ *
          ∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ)) ^ 2 ≤
        18 * a ^ 4 * sys.σ ^ 2 * (t : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hcs_j (by positivity : 0 ≤ 12 * a ^ 4 * sys.σ ^ 2)
      nlinarith
    have hrew1 : (9 / 4 : ℝ) * ((1 + a) ^ t * G_k) ^ 2 =
        (9 / 4 : ℝ) * (1 + a) ^ (2 * t) * G_k ^ 2 := by rw [mul_pow, hpow2t]; ring
    have hrew2 : (9 / 2 : ℝ) * ((1 + a) ^ t * (sys.L * N_k)) ^ 2 =
        (9 / 2 : ℝ) * (1 + a) ^ (2 * t) * sys.L ^ 2 * N_k ^ 2 := by rw [mul_pow, hpow2t]; ring
    have hrew3 : 4 * (a * sys.σ * Real.sqrt (t : ℝ)) ^ 2 =
        4 * a ^ 2 * sys.σ ^ 2 * (t : ℝ) := by rw [mul_pow, mul_pow, hsqrt_t]; ring
    linarith
  have hsum_all := Finset.sum_le_sum hsq_t
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_all
  have hgeom_sum : ∑ t ∈ Finset.range τ, (1 + a) ^ (2 * t) ≤ (Real.exp 1 - 1) * (τ : ℝ) :=
    sum_range_one_add_pow_two_mul_le ha_nn hηLτ
  have hexp_bound : Real.exp 1 - 1 ≤ (16 / 9 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hG_coeff : (9 / 4 : ℝ) * (∑ t ∈ Finset.range τ, (1 + a) ^ (2 * t)) * G_k ^ 2 ≤
      4 * (τ : ℝ) * G_k ^ 2 := by
    calc (9 / 4 : ℝ) * (∑ t ∈ Finset.range τ, (1 + a) ^ (2 * t)) * G_k ^ 2
        ≤ (9 / 4 : ℝ) * ((Real.exp 1 - 1) * (τ : ℝ)) * G_k ^ 2 := by gcongr
      _ ≤ (9 / 4 : ℝ) * ((16 / 9 : ℝ) * (τ : ℝ)) * G_k ^ 2 := by gcongr
      _ = 4 * (τ : ℝ) * G_k ^ 2 := by ring
  have hN_coeff : (9 / 2 : ℝ) * (∑ t ∈ Finset.range τ, (1 + a) ^ (2 * t)) * sys.L ^ 2 * N_k ^ 2 ≤
      8 * sys.L ^ 2 * (τ : ℝ) * N_k ^ 2 := by
    calc (9 / 2 : ℝ) * (∑ t ∈ Finset.range τ, (1 + a) ^ (2 * t)) * sys.L ^ 2 * N_k ^ 2
        ≤ (9 / 2 : ℝ) * ((Real.exp 1 - 1) * (τ : ℝ)) * sys.L ^ 2 * N_k ^ 2 := by gcongr
      _ ≤ (9 / 2 : ℝ) * ((16 / 9 : ℝ) * (τ : ℝ)) * sys.L ^ 2 * N_k ^ 2 := by gcongr
      _ = 8 * sys.L ^ 2 * (τ : ℝ) * N_k ^ 2 := by ring
  have hS1_coeff : 4 * a ^ 2 * sys.σ ^ 2 * ∑ t ∈ Finset.range τ, (t : ℝ) ≤
      (1 / 2 : ℝ) * sys.σ ^ 2 := by
    have h1 : 4 * a ^ 2 * sys.σ ^ 2 * ∑ t ∈ Finset.range τ, (t : ℝ) ≤
        4 * a ^ 2 * sys.σ ^ 2 * ((τ : ℝ) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (sum_range_id_le τ) (by positivity)
    have h2 : (a * (τ : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg ha_nn (Nat.cast_nonneg τ)) hηLτ 2
    nlinarith [sq_nonneg sys.σ]
  have hS2_coeff : 18 * a ^ 4 * sys.σ ^ 2 * ∑ t ∈ Finset.range τ, (t : ℝ) ^ 3 ≤
      (9 / 32 : ℝ) * sys.σ ^ 2 := by
    have h1 : 18 * a ^ 4 * sys.σ ^ 2 * ∑ t ∈ Finset.range τ, (t : ℝ) ^ 3 ≤
        18 * a ^ 4 * sys.σ ^ 2 * ((τ : ℝ) ^ 4 / 4) :=
      mul_le_mul_of_nonneg_left (sum_range_cube_le_quartic_div_four τ) (by positivity)
    have h2 : (a * (τ : ℝ)) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg ha_nn (Nat.cast_nonneg τ)) hηLτ 4
    nlinarith [sq_nonneg sys.σ]
  have hlhs_eq : ∑ t ∈ Finset.range τ, X t ^ 2 = ∑ t ∈ Finset.range τ,
      ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ :=
    Finset.sum_congr rfl fun t _ ↦ hX_sq t
  rw [← hlhs_eq, ← hG_sq, ← hN_sq]
  nlinarith [sq_nonneg sys.σ]

/-- Local gradient trajectory bound with expanded downlink-noise polynomial factor
`4 * L ^ 2 * τ * (2 + 3 * η ^ 2 * L ^ 2) * N_sq k i`. -/
theorem noisyFedAvg_localGrad_sum_bound_paper (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2)
    (c : ℝ) (k : ℕ) (i : Fin sys.n) {τ : ℕ} (hτ : τ ≤ sys.E) :
    ∑ t ∈ Finset.range τ,
        ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ ≤
      4 * (τ : ℝ) * ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
        4 * sys.L ^ 2 * (τ : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) * sys.N_sq k i + sys.σ ^ 2 := by
  have h := noisyFedAvg_localGrad_sum_bound sys hη_nn hηLE c k i hτ
  have hN_add : 0 ≤ 12 * η ^ 2 * sys.L ^ 4 * (τ : ℝ) * sys.N_sq k i :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg η))
      (pow_nonneg sys.hL.le 4)) (Nat.cast_nonneg τ)) (sys.hN_sq k i)
  linarith

/-! ### Global-to-local client-drift bounds -/

private lemma single_client_scaled_drift_sum_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2)
    (c : ℝ) (k : ℕ) (i : Fin sys.n) :
    ∑ t ∈ Finset.range sys.E,
        sys.L ^ 2 * ∫ ω, ‖sys.localIterateOfScale η c k t i ω -
          sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ ≤
      (16 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 3 *
          ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
        (75 / 32 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2 +
        4 * sys.L ^ 2 * (sys.E : ℝ) * sys.N_sq k i := by
  set a : ℝ := η * sys.L
  set G_k : ℝ := Real.sqrt (∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ)
  set N_k : ℝ := Real.sqrt (sys.N_sq k i)
  set X : ℕ → ℝ := fun t ↦
    Real.sqrt (∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ)
  have ha_nn : 0 ≤ a := mul_nonneg hη_nn sys.hL.le
  have hG_sq : G_k ^ 2 = ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ :=
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hN_sq : N_k ^ 2 = sys.N_sq k i := Real.sq_sqrt (sys.hN_sq k i)
  have hstep : ∀ t : ℕ, X t ≤ (G_k + sys.L * N_k) + a * ∑ s ∈ Finset.range t, X s +
      a * sys.σ * Real.sqrt (t : ℝ) :=
    localGrad_step_sqrt_le sys hη_nn c k i
  have hsq_t : ∀ t ∈ Finset.range sys.E,
      sys.L ^ 2 * ∫ ω, ‖sys.localIterateOfScale η c k t i ω -
          sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ ≤
        16 * a ^ 2 * (t : ℝ) ^ 2 * G_k ^ 2 +
          (9 / 4 : ℝ) * (1 + a) ^ (2 * t) * sys.L ^ 2 * N_k ^ 2 +
          3 * a ^ 2 * sys.σ ^ 2 * (t : ℝ) +
          (27 / 2 : ℝ) * a ^ 4 * sys.σ ^ 2 * (t : ℝ) ^ 3 := by
    intro t ht
    have ht_lt : t < sys.E := Finset.mem_range.mp ht
    have h_at : a * (t : ℝ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht_lt.le) ha_nn).trans hηLE
    let Y : ℝ := sys.L * Real.sqrt (∫ ω, ‖sys.localIterateOfScale η c k t i ω -
      sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ)
    have hY_nn : 0 ≤ Y := mul_nonneg sys.hL.le (Real.sqrt_nonneg _)
    have hY_sq : Y ^ 2 = sys.L ^ 2 * ∫ ω, ‖sys.localIterateOfScale η c k t i ω -
        sys.globalIterateOfScale η c k ω‖ ^ 2 ∂μ := by
      dsimp only [Y]
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hmulL := mul_le_mul_of_nonneg_left
      (localIterate_drift_sqrt_le sys hη_nn c k i t) sys.hL.le
    have hU := gronwall_sum_le ha_nn hstep t
    have hY_le : Y ≤ ((1 + a) ^ t - 1) * G_k + (1 + a) ^ t * (sys.L * N_k) +
        a * sys.σ * Real.sqrt (t : ℝ) +
        a ^ 2 * sys.σ * ∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ) := by
      dsimp only [Y, a, G_k, N_k, X] at hmulL hU ⊢
      linarith
    have hY_sq_le := (pow_le_pow_left₀ hY_nn hY_le 2).trans (four_sq_le_drift _ _ _ _)
    have h1 : 9 * (((1 + a) ^ t - 1) * G_k) ^ 2 ≤ 16 * a ^ 2 * (t : ℝ) ^ 2 * G_k ^ 2 := by
      rw [mul_pow]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_add_pow_sub_one_sq_le ha_nn h_at)
          (by norm_num : (0 : ℝ) ≤ 9))
        (sq_nonneg G_k)
      linarith
    have hpow2t : ((1 + a) ^ t) ^ 2 = (1 + a) ^ (2 * t) := by rw [← pow_mul, mul_comm t 2]
    have h2 : (9 / 4 : ℝ) * ((1 + a) ^ t * (sys.L * N_k)) ^ 2 =
        (9 / 4 : ℝ) * (1 + a) ^ (2 * t) * sys.L ^ 2 * N_k ^ 2 := by rw [mul_pow, hpow2t]; ring
    have h3 : 3 * (a * sys.σ * Real.sqrt (t : ℝ)) ^ 2 = 3 * a ^ 2 * sys.σ ^ 2 * (t : ℝ) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
    have h4 : 9 * (a ^ 2 * sys.σ *
          ∑ j ∈ Finset.range t, (1 + a) ^ (t - 1 - j) * Real.sqrt (j : ℝ)) ^ 2 ≤
        (27 / 2 : ℝ) * a ^ 4 * sys.σ ^ 2 * (t : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left (weighted_sqrt_conv_sq_le ha_nn h_at)
        (by positivity : 0 ≤ 9 * a ^ 4 * sys.σ ^ 2)
      nlinarith
    rw [← hY_sq]
    linarith
  have hsum_all := Finset.sum_le_sum hsq_t
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_all
  have hG_term : 16 * a ^ 2 * (∑ t ∈ Finset.range sys.E, (t : ℝ) ^ 2) * G_k ^ 2 ≤
      (16 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 3 * G_k ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_range_sq_le_cube_div_three sys.E)
        (by positivity : 0 ≤ 16 * a ^ 2)) (sq_nonneg G_k)
    dsimp only [a] at hmul
    linarith
  have hN_term : (9 / 4 : ℝ) * (∑ t ∈ Finset.range sys.E, (1 + a) ^ (2 * t)) *
        sys.L ^ 2 * N_k ^ 2 ≤
      4 * sys.L ^ 2 * (sys.E : ℝ) * N_k ^ 2 := by
    have hgeom := sum_range_one_add_pow_two_mul_le ha_nn hηLE
    have hexp : Real.exp 1 - 1 ≤ (16 / 9 : ℝ) := by linarith [Real.exp_one_lt_d9]
    calc (9 / 4 : ℝ) * (∑ t ∈ Finset.range sys.E, (1 + a) ^ (2 * t)) * sys.L ^ 2 * N_k ^ 2
        ≤ (9 / 4 : ℝ) * ((Real.exp 1 - 1) * (sys.E : ℝ)) * sys.L ^ 2 * N_k ^ 2 := by gcongr
      _ ≤ (9 / 4 : ℝ) * ((16 / 9 : ℝ) * (sys.E : ℝ)) * sys.L ^ 2 * N_k ^ 2 := by gcongr
      _ = 4 * sys.L ^ 2 * (sys.E : ℝ) * N_k ^ 2 := by ring
  have hE1 : (1 : ℝ) ≤ sys.E := by exact_mod_cast sys.hE
  have hsig1 : 3 * a ^ 2 * sys.σ ^ 2 * ∑ t ∈ Finset.range sys.E, (t : ℝ) =
      (3 / 2 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2 := by
    rw [sum_range_id_eq]; dsimp only [a]; ring
  have hsig2 : (27 / 2 : ℝ) * a ^ 4 * sys.σ ^ 2 * ∑ t ∈ Finset.range sys.E, (t : ℝ) ^ 3 ≤
      (27 / 32 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2 := by
    rw [sum_range_cube_eq]
    have haE_sq : (a * (sys.E : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hηLE 2
    have hEE1 : ((sys.E : ℝ) - 1) ^ 2 ≤ (sys.E : ℝ) * ((sys.E : ℝ) - 1) := by nlinarith
    have hprod : (a * (sys.E : ℝ)) ^ 2 * ((sys.E : ℝ) - 1) ^ 2 ≤
        (1 / 4 : ℝ) * ((sys.E : ℝ) * ((sys.E : ℝ) - 1)) := by
      calc (a * (sys.E : ℝ)) ^ 2 * ((sys.E : ℝ) - 1) ^ 2
          ≤ (1 / 2 : ℝ) ^ 2 * ((sys.E : ℝ) - 1) ^ 2 :=
            mul_le_mul_of_nonneg_right haE_sq (sq_nonneg _)
        _ ≤ (1 / 4 : ℝ) * ((sys.E : ℝ) * ((sys.E : ℝ) - 1)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hprod
      (by positivity : 0 ≤ (27 / 8 : ℝ) * a ^ 2 * sys.σ ^ 2)
    dsimp only [a] at hmul ⊢
    linarith
  rw [← Finset.mul_sum, ← hG_sq, ← hN_sq]
  linarith

/-- Global-to-local client-drift bound for `Noisy-FedAvg`: for all `0 ≤ η` and
`η * L * E ≤ 1 / 2`,
`∑ τ ∈ Finset.range E, ∫ ω, ‖∇f(w_k ω) - u_{k,τ} ω‖ ^ 2 ∂μ` is bounded by
`(16 / 3) * η² * L² * E³ * G_avg + (75 / 32) * η² * L² * E * (E - 1) * σ² + 4 * L² * E * N_avg`
with zero `u_{k,τ}` remainder term. -/
theorem noisyFedAvg_clientDrift_bound (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2)
    (c : ℝ) (k : ℕ) :
    ∑ τ ∈ Finset.range sys.E,
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω) -
          sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ ≤
      (16 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 3 *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ) +
        (75 / 32 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2 +
        4 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) := by
  have hn_pos : (0 : ℝ) < sys.n := Nat.cast_pos.mpr sys.hn_pos_nat
  let w : Ω → H := sys.globalIterateOfScale η c k
  have hgw_L2 : MemLp (fun ω ↦ sys.grad (w ω)) 2 μ :=
    sys.grad_globalIterateOfScale_memLp_two η c k
  have htau_le : ∀ τ : ℕ,
      ∫ ω, ‖sys.grad (w ω) - sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ ≤
        (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
          sys.L ^ 2 * ∫ ω, ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2 ∂μ := by
    intro τ
    have hu_L2 : MemLp (sys.uTrueOfScale η c k τ) 2 μ := by
      have hs : ∀ s : Finset (Fin sys.n), MemLp (fun ω ↦ ∑ i ∈ s,
          sys.gradF i (sys.localIterateOfScale η c k τ i ω)) 2 μ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (sys.gradF_localIterateOfScale_memLp_two η c k τ a).add ih
      exact (hs Finset.univ).const_smul (sys.n : ℝ)⁻¹
    have hpt : ∀ ω, ‖sys.grad (w ω) - sys.uTrueOfScale η c k τ ω‖ ^ 2 ≤
        (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
          sys.L ^ 2 * ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2 := by
      intro ω
      have hdiff : sys.grad (w ω) - sys.uTrueOfScale η c k τ ω =
          (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n,
            (sys.gradF i (w ω) - sys.gradF i (sys.localIterateOfScale η c k τ i ω)) := by
        simp only [NoisyFedAvgSystem.grad_apply,
          NoisyFedAvgSystem.uTrueOfScale_def, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff]
      calc ‖(sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n,
              (sys.gradF i (w ω) - sys.gradF i (sys.localIterateOfScale η c k τ i ω))‖ ^ 2
          ≤ (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
              ‖sys.gradF i (w ω) - sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 :=
            norm_avg_sq_le sys.n _
        _ ≤ (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
              sys.L ^ 2 * ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
            have hlip := (sys.hSmooth i).lipschitz (w ω) (sys.localIterateOfScale η c k τ i ω)
            rw [norm_sub_rev (w ω)] at hlip
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
            nlinarith
    have hint_i : ∀ i : Fin sys.n,
        Integrable (fun ω ↦ sys.L ^ 2 * ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2) μ :=
      fun i ↦ (((sys.localIterateOfScale_memLp_two η c k τ i).sub
        (sys.globalIterateOfScale_memLp_two η c k)).integrable_norm_pow
          (by norm_num)).const_mul (sys.L ^ 2)
    calc ∫ ω, ‖sys.grad (w ω) - sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            sys.L ^ 2 * ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2 ∂μ :=
          integral_mono ((hgw_L2.sub hu_L2).integrable_norm_pow (by norm_num))
            ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _) hpt
      _ = (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            sys.L ^ 2 * ∫ ω, ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2 ∂μ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ
            (f := fun i ω ↦ sys.L ^ 2 * ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2)
            (fun i _ ↦ hint_i i)]
          congr 1
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  calc ∑ τ ∈ Finset.range sys.E, ∫ ω, ‖sys.grad (w ω) - sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ
      ≤ ∑ τ ∈ Finset.range sys.E,
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            sys.L ^ 2 * ∫ ω, ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2 ∂μ) :=
        Finset.sum_le_sum fun τ _ ↦ htau_le τ
    _ = (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∑ τ ∈ Finset.range sys.E,
          sys.L ^ 2 * ∫ ω, ‖sys.localIterateOfScale η c k τ i ω - w ω‖ ^ 2 ∂μ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
          ((16 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 3 *
              ∫ ω, ‖sys.gradF i (w ω)‖ ^ 2 ∂μ +
            (75 / 32 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2 +
            4 * sys.L ^ 2 * (sys.E : ℝ) * sys.N_sq k i) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ single_client_scaled_drift_sum_le sys hη_nn hηLE c k i)
          (by positivity)
    _ = (16 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 3 *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∫ ω, ‖sys.gradF i (w ω)‖ ^ 2 ∂μ) +
        (75 / 32 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2 +
        4 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-- Client-drift bound with the exact right-hand side stated in `arXiv:2307.07406v1` under
`0 ≤ η` and `η * L * E ≤ 1 / 2`. -/
theorem noisyFedAvg_clientDrift_bound_paper (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2)
    (c : ℝ) (k : ℕ) :
    ∑ τ ∈ Finset.range sys.E,
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω) -
          sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ ≤
      2 * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 2 *
          ∑ τ ∈ Finset.range sys.E, ∫ ω, ‖sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ +
        (16 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 3 *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ) +
        2 * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 2 *
          ((sys.n : ℝ)⁻¹ + 2 * (sys.E : ℝ) / 3 + 1) * sys.σ ^ 2 +
        4 * sys.L ^ 2 * (sys.E : ℝ) *
          (1 + 3 * η ^ 2 * sys.L ^ 2 +
            (4 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 2 * (2 + 3 * η ^ 2 * sys.L ^ 2)) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) := by
  have h := noisyFedAvg_clientDrift_bound sys hη_nn hηLE c k
  have hL_pos : 0 < sys.L := sys.hL
  have hn_pos : (0 : ℝ) < sys.n := Nat.cast_pos.mpr sys.hn_pos_nat
  have hE1 : (1 : ℝ) ≤ sys.E := by exact_mod_cast sys.hE
  have hU_nn : 0 ≤ 2 * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 2 *
      ∑ τ ∈ Finset.range sys.E, ∫ ω, ‖sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hsig_le : (75 / 32 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2 ≤
      2 * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 2 *
        ((sys.n : ℝ)⁻¹ + 2 * (sys.E : ℝ) / 3 + 1) * sys.σ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg sys.σ)
    have hcoeff : (75 / 32 : ℝ) * (sys.E : ℝ) * ((sys.E : ℝ) - 1) ≤
        2 * (sys.E : ℝ) ^ 2 * ((sys.n : ℝ)⁻¹ + 2 * (sys.E : ℝ) / 3 + 1) := by
      have hn_inv : (0 : ℝ) ≤ (sys.n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
      have hE3 : (sys.E : ℝ) ^ 2 ≤ (sys.E : ℝ) ^ 3 := by nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ η ^ 2 * sys.L ^ 2)
    linarith
  have hN_avg_nn : 0 ≤ (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i :=
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ sys.hN_sq k i)
  have hN_le : 4 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) ≤
      4 * sys.L ^ 2 * (sys.E : ℝ) *
        (1 + 3 * η ^ 2 * sys.L ^ 2 +
          (4 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 2 * (2 + 3 * η ^ 2 * sys.L ^ 2)) *
        ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) := by
    refine mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity : 0 ≤ 4 * sys.L ^ 2 * (sys.E : ℝ)) ?_) hN_avg_nn
    have hextra : 0 ≤ 3 * η ^ 2 * sys.L ^ 2 +
        (4 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 2 * (2 + 3 * η ^ 2 * sys.L ^ 2) := by
      positivity
    linarith
  linarith

end

end Papers.arxiv_2307_07406
