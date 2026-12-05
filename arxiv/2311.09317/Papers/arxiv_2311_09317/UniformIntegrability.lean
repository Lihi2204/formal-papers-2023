module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mindaugas Bloznelis, Dominykas Marma, and Rimantas Vaicekauskas, "Connectivity threshold for
superpositions of Bernoulli random graphs. II", arXiv:2311.09317,
https://arxiv.org/abs/2311.09317. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.L1
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform Integrability, Slow-Growth Functions, and Moment Bounds

This file develops uniform integrability, slow-growth de la Vallée Poussin functions, truncation
limits, and moment and cut-remainder bounds for bivariate community size-density distributions on
`ℕ × unitInterval` used in the connectivity threshold analysis of superpositions of Bernoulli
random graphs.

## Main declarations

- `Papers.arxiv_2311_09317.sizeDegWeight`, `Papers.arxiv_2311_09317.sizeDegLogWeight`,
  `Papers.arxiv_2311_09317.cutRemainderR2`, `Papers.arxiv_2311_09317.truncMeasure`: weight,
  cut-remainder, and truncation pushforward definitions.
- `Papers.arxiv_2311_09317.tendsto_alpha_of_tendsto_probabilityMeasure`,
  `Papers.arxiv_2311_09317.tendsto_tail_sizeDegLogWeight_uniform`,
  `Papers.arxiv_2311_09317.integrable_sizeDegWeight_of_integrable_logWeight`,
  `Papers.arxiv_2311_09317.tendsto_kappa_of_tendsto_probabilityMeasure_and_logMoment`: parameter
  limits and uniform integrability from weak and logarithmic-moment convergence.
- `Papers.arxiv_2311_09317.exists_slowGrowth_uniform_integrable`: construction of a slow-growth
  de la Vallée Poussin function `φ : ℕ → ℝ` with `k ↦ k / (φ k * Real.log (k + 1))` monotone on
  `k ≥ 1` and uniformly integrable `sizeDegLogWeight * φ`.
- `Papers.arxiv_2311_09317.integrable_size_mul_density_mul_slowGrowth_log`,
  `Papers.arxiv_2311_09317.integral_size_mul_density_mul_slowGrowth_log_le`,
  `Papers.arxiv_2311_09317.integral_size_pow_mul_density_pow_le`,
  `Papers.arxiv_2311_09317.tendsto_log_div_mul_integral_sq_weight`: moment bounds from `φ`.
- `Papers.arxiv_2311_09317.integral_sizeDegWeight_sub_trunc_nonneg`,
  `Papers.arxiv_2311_09317.tendsto_log_mul_integral_sizeDegWeight_sub_trunc`,
  `Papers.arxiv_2311_09317.exists_integral_cutRemainderR2_mul_weight_le`: truncation discrepancy
  and uniform cut-remainder bound for `1 ≤ k ≤ n ^ β`.
- `Papers.arxiv_2311_09317.isProbabilityMeasure_truncMeasure`,
  `Papers.arxiv_2311_09317.truncMeasure_ae_le`,
  `Papers.arxiv_2311_09317.integrable_sizeDegLogWeight_truncMeasure`,
  `Papers.arxiv_2311_09317.tendsto_truncMeasure`,
  `Papers.arxiv_2311_09317.tendsto_integral_sizeDegLogWeight_truncMeasure`: truncation bridge.

## Source correspondence

Corresponds to the parameter limit, uniform integrability, slow-growth function, truncation,
moment, and remainder bounds in `arXiv:2311.09317` (Eqs. `\ref{U_1}`, `\ref{XQ}`,
`\ref{varkappa}`, `\ref{2023-10-28}`, `\ref{2023-10-26+1}`, `\ref{X16}`, and lines 1146–1237,
1328–1335).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09317

open Filter MeasureTheory ProbabilityTheory Topology
open scoped unitInterval BoundedContinuousFunction

/-- The expected community degree weight `x * (1 - (1 - q) ^ (x - 1))` for a community of size
`x : ℕ` and edge density `q : unitInterval`. -/
noncomputable def sizeDegWeight (p : ℕ × I) : ℝ :=
  (p.1 : ℝ) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))

/-- The logarithmically weighted community degree `sizeDegWeight p * Real.log (p.1 + 1)`. -/
noncomputable def sizeDegLogWeight (p : ℕ × I) : ℝ :=
  sizeDegWeight p * Real.log ((p.1 : ℝ) + 1)

/-- The exponential remainder `exp(-(k / n) * x) - 1 + (k / n) * x` appearing in the
cut-probability upper bound. -/
noncomputable def cutRemainderR2 (n k x : ℕ) : ℝ :=
  Real.exp (-((k : ℝ) / (n : ℝ)) * (x : ℝ)) - 1 + ((k : ℝ) / (n : ℝ)) * (x : ℝ)

/-- Pushforward of a measure on `ℕ × unitInterval` under truncation `(x, q) ↦ (min x n, q)`. -/
noncomputable def truncMeasure (n : ℕ) (P : Measure (ℕ × I)) : Measure (ℕ × I) :=
  P.map (fun p ↦ (min p.1 n, p.2))

lemma sizeDegWeight_def (p : ℕ × I) :
    sizeDegWeight p = (p.1 : ℝ) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) := by rfl

lemma sizeDegLogWeight_def (p : ℕ × I) :
    sizeDegLogWeight p = sizeDegWeight p * Real.log ((p.1 : ℝ) + 1) := by rfl

lemma cutRemainderR2_def (n k x : ℕ) :
    cutRemainderR2 n k x =
      Real.exp (-((k : ℝ) / (n : ℝ)) * (x : ℝ)) - 1 + ((k : ℝ) / (n : ℝ)) * (x : ℝ) := by rfl

lemma truncMeasure_def (n : ℕ) (P : Measure (ℕ × I)) :
    truncMeasure n P = P.map (fun p ↦ (min p.1 n, p.2)) := by rfl

@[simp] lemma sizeDegWeight_zero (q : I) : sizeDegWeight (0, q) = 0 := by simp [sizeDegWeight]
@[simp] lemma sizeDegWeight_one (q : I) : sizeDegWeight (1, q) = 0 := by simp [sizeDegWeight]
@[simp] lemma sizeDegLogWeight_zero (q : I) : sizeDegLogWeight (0, q) = 0 := by
  simp [sizeDegLogWeight]
@[simp] lemma sizeDegLogWeight_one (q : I) : sizeDegLogWeight (1, q) = 0 := by
  simp [sizeDegLogWeight]

/-! ### Elementary inequalities, continuity, and measurability -/

private lemma one_sub_pow_nonneg (x : ℕ) (q : I) : 0 ≤ 1 - (1 - (q : ℝ)) ^ (x - 1) :=
  sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 q.2.2) (sub_le_self _ q.2.1))

private lemma one_sub_pow_le_one (x : ℕ) (q : I) : 1 - (1 - (q : ℝ)) ^ (x - 1) ≤ 1 := by
  linarith [pow_nonneg (sub_nonneg.2 q.2.2) (x - 1)]

private lemma density_le_one_sub_pow {x : ℕ} (hx : 2 ≤ x) (q : I) :
    (q : ℝ) ≤ 1 - (1 - (q : ℝ)) ^ (x - 1) := by
  linarith [(pow_le_pow_of_le_one (sub_nonneg.2 q.2.2) (sub_le_self _ q.2.1)
    (by omega : 1 ≤ x - 1)).trans_eq (pow_one _)]

private lemma one_sub_pow_mono_left {x y : ℕ} (hxy : x ≤ y) (q : I) :
    1 - (1 - (q : ℝ)) ^ (x - 1) ≤ 1 - (1 - (q : ℝ)) ^ (y - 1) := by
  linarith [pow_le_pow_of_le_one (sub_nonneg.2 q.2.2) (sub_le_self _ q.2.1)
    (Nat.sub_le_sub_right hxy 1)]

/-- `sizeDegWeight` is nonnegative everywhere. -/
lemma sizeDegWeight_nonneg (p : ℕ × I) : 0 ≤ sizeDegWeight p :=
  mul_nonneg (Nat.cast_nonneg _) (one_sub_pow_nonneg p.1 p.2)

/-- `sizeDegLogWeight` is nonnegative everywhere. -/
lemma sizeDegLogWeight_nonneg (p : ℕ × I) : 0 ≤ sizeDegLogWeight p :=
  mul_nonneg (sizeDegWeight_nonneg p) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.1]))

private lemma ite_nonneg_of_nonneg {P : Prop} [Decidable P] {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ if P then a else 0 := by split_ifs <;> [exact ha; exact le_rfl]

private lemma ite_le_self_of_nonneg {P : Prop} [Decidable P] {a : ℝ} (ha : 0 ≤ a) :
    (if P then a else 0) ≤ a := by split_ifs <;> [exact le_rfl; exact ha]

private lemma sizeDegWeight_le_fst (p : ℕ × I) : sizeDegWeight p ≤ (p.1 : ℝ) :=
  (mul_le_mul_of_nonneg_left (one_sub_pow_le_one p.1 p.2) (Nat.cast_nonneg _)).trans_eq (mul_one _)

private lemma sizeDegWeight_mono_fst {x y : ℕ} (hxy : x ≤ y) (q : I) :
    sizeDegWeight (x, q) ≤ sizeDegWeight (y, q) :=
  mul_le_mul (Nat.cast_le.2 hxy) (one_sub_pow_mono_left hxy q)
    (one_sub_pow_nonneg x q) (Nat.cast_nonneg y)

private lemma sizeDegLogWeight_mono_fst {x y : ℕ} (hxy : x ≤ y) (q : I) :
    sizeDegLogWeight (x, q) ≤ sizeDegLogWeight (y, q) :=
  mul_le_mul (sizeDegWeight_mono_fst hxy q)
    (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hxy 1))
    (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])) (sizeDegWeight_nonneg (y, q))

private lemma one_le_log_three : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)

private lemma sizeDegWeight_le_sizeDegLogWeight (p : ℕ × I) :
    sizeDegWeight p ≤ sizeDegLogWeight p := by
  rcases p with ⟨x, q⟩; match x with
  | 0 | 1 => simp
  | n + 2 =>
    have hlog : (1 : ℝ) ≤ Real.log (((n + 2 : ℕ) : ℝ) + 1) :=
      one_le_log_three.trans (Real.log_le_log (by norm_num) (by push_cast; linarith))
    exact (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hlog (sizeDegWeight_nonneg _))

private lemma fst_eq_mem_nhds (x : ℕ) (q : I) : {p : ℕ × I | p.1 = x} ∈ 𝓝 (x, q) :=
  ((isOpen_discrete ({x} : Set ℕ)).preimage continuous_fst).mem_nhds rfl

private lemma continuous_one_sub_pow :
    Continuous (fun p : ℕ × I ↦ 1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) := by
  refine continuous_const.sub (continuous_iff_continuousAt.2 fun ⟨x, q⟩ ↦ ?_)
  have hcont : Continuous (fun p : ℕ × I ↦ (1 - (p.2 : ℝ)) ^ (x - 1)) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).pow (x - 1)
  exact hcont.continuousAt.congr (Filter.eventually_of_mem (fst_eq_mem_nhds x q)
    fun p (hp : p.1 = x) ↦ by dsimp only; rw [hp])

private lemma continuous_sizeDegWeight : Continuous sizeDegWeight :=
  (continuous_of_discreteTopology.comp continuous_fst).mul continuous_one_sub_pow

private lemma continuous_log_fst_add_one :
    Continuous (fun p : ℕ × I ↦ Real.log ((p.1 : ℝ) + 1)) :=
  (continuous_of_discreteTopology (f := fun n : ℕ ↦ Real.log ((n : ℝ) + 1))).comp continuous_fst

private lemma continuous_sizeDegLogWeight : Continuous sizeDegLogWeight :=
  continuous_sizeDegWeight.mul continuous_log_fst_add_one

private lemma continuous_ite_fst_pred (P : ℕ → Prop) [DecidablePred P] {f : ℕ × I → ℝ}
    (hf : Continuous f) : Continuous (fun p : ℕ × I ↦ if P p.1 then f p else 0) := by
  rw [continuous_iff_continuousAt]; intro ⟨x, q⟩
  by_cases hx : P x
  · exact hf.continuousAt.congr (Filter.eventually_of_mem (fst_eq_mem_nhds x q)
      fun p (hp : p.1 = x) ↦ by dsimp only; rw [hp, ite_eq_left_iff.2 (fun h ↦ (h hx).elim)])
  · exact continuous_const.continuousAt.congr (Filter.eventually_of_mem (fst_eq_mem_nhds x q)
      fun p (hp : p.1 = x) ↦ by dsimp only; rw [hp, ite_eq_right_iff.2 (fun h ↦ (hx h).elim)])

/-- The remainder `cutRemainderR2` is nonnegative for all `n, k, x`. -/
lemma cutRemainderR2_nonneg (n k x : ℕ) : 0 ≤ cutRemainderR2 n k x := by
  unfold cutRemainderR2; linarith [Real.add_one_le_exp (-((k : ℝ) / (n : ℝ)) * (x : ℝ))]

/-- The remainder `cutRemainderR2` is bounded above by `(k / n) * x`. -/
lemma cutRemainderR2_le_linear (n k x : ℕ) :
    cutRemainderR2 n k x ≤ ((k : ℝ) / (n : ℝ)) * (x : ℝ) := by
  unfold cutRemainderR2
  have hu : 0 ≤ ((k : ℝ) / (n : ℝ)) * (x : ℝ) := by positivity
  linarith [Real.exp_le_one_iff.2 (by linarith : -((k : ℝ) / (n : ℝ)) * (x : ℝ) ≤ 0)]

/-- The remainder `cutRemainderR2` satisfies the quadratic bound `((k / n) * x) ^ 2 / 2`. -/
lemma cutRemainderR2_le_sq_div_two (n k x : ℕ) :
    cutRemainderR2 n k x ≤ (((k : ℝ) / (n : ℝ)) * (x : ℝ)) ^ 2 / 2 := by
  unfold cutRemainderR2
  set u : ℝ := ((k : ℝ) / (n : ℝ)) * (x : ℝ)
  have hu : 0 ≤ u := by positivity
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t - t ^ 2 / 2
  have hderiv : ∀ t, HasDerivAt g (1 - Real.exp (-t) - t) t := fun t ↦ by
    have h1 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h2 := (hasDerivAt_pow 2 t).div_const 2
    have h3 : HasDerivAt g (Real.exp (-t) * (-1) - 0 + 1 - (2 : ℝ) * t ^ (2 - 1) / 2) t :=
      ((h1.sub (hasDerivAt_const t (1 : ℝ))).add (hasDerivAt_id t)).sub h2
    rwa [show Real.exp (-t) * (-1) - 0 + 1 - (2 : ℝ) * t ^ (2 - 1) / 2 =
      1 - Real.exp (-t) - t by ring] at h3
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have hle : g u ≤ g 0 := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
  rw [show -((k : ℝ) / (n : ℝ)) * (x : ℝ) = -u by simp only [u]; ring]
  simp only [g, neg_zero, Real.exp_zero, sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

/-! ### Part 1: Weak convergence, uniform integrability, and parameter limits -/

private lemma tendsto_tail_sizeDegLogWeight_single {μ : Measure (ℕ × I)}
    (hμ : Integrable sizeDegLogWeight μ) :
    Tendsto (fun t : ℕ ↦ ∫ p, (if t ≤ p.1 then sizeDegLogWeight p else 0) ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence (f := fun _ ↦ (0 : ℝ)) sizeDegLogWeight
    (fun t ↦ (continuous_ite_fst_pred (fun x ↦ t ≤ x)
      continuous_sizeDegLogWeight).aestronglyMeasurable) hμ
    (fun _ ↦ Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (ite_nonneg_of_nonneg (sizeDegLogWeight_nonneg p))]
      exact ite_le_self_of_nonneg (sizeDegLogWeight_nonneg p))
    (Filter.Eventually.of_forall fun p ↦
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨p.1 + 1, fun _ ht ↦ by
        dsimp only; symm; exact ite_eq_right_iff.2 (fun h ↦ by omega)⟩))

private lemma integrable_ite_fst_sizeDegLogWeight {μ : Measure (ℕ × I)}
    (hμ : Integrable sizeDegLogWeight μ) (P : ℕ → Prop) [DecidablePred P] :
    Integrable (fun p : ℕ × I ↦ if P p.1 then sizeDegLogWeight p else 0) μ :=
  hμ.mono' (continuous_ite_fst_pred P continuous_sizeDegLogWeight).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (ite_nonneg_of_nonneg (sizeDegLogWeight_nonneg p))]
      exact ite_le_self_of_nonneg (sizeDegLogWeight_nonneg p))

private lemma tail_ite_mono {μ : Measure (ℕ × I)} {g : ℕ × I → ℝ}
    (hg_nn : ∀ p, 0 ≤ g p) {s t : ℕ} (hst : s ≤ t)
    (hint : Integrable (fun p : ℕ × I ↦ if s ≤ p.1 then g p else 0) μ) :
    ∫ p, (if t ≤ p.1 then g p else 0) ∂μ ≤ ∫ p, (if s ≤ p.1 then g p else 0) ∂μ :=
  integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun p ↦ ite_nonneg_of_nonneg (hg_nn p)) hint
    (Filter.Eventually.of_forall fun p ↦ by
      dsimp only
      by_cases h1 : t ≤ p.1
      · rw [ite_eq_left_iff.2 (fun h ↦ (h h1).elim),
          ite_eq_left_iff.2 (fun h ↦ (h (hst.trans h1)).elim)]
      · rw [ite_eq_right_iff.2 (fun h ↦ (h1 h).elim)]; exact ite_nonneg_of_nonneg (hg_nn p))

private lemma exists_uniform_upper_bound {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L))
    (c : ℝ) : ∃ M : ℝ, c ≤ M ∧ ∀ n, a n ≤ M := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h) 1 zero_lt_one
  let C₁ : ℝ := Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ N⟩, Finset.mem_univ _⟩
    (fun i : Fin (N + 1) ↦ a i)
  refine ⟨max (max c (L + 1)) C₁, le_max_of_le_left (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N + 1
  · exact le_max_of_le_right (Finset.le_sup' (f := fun i : Fin (N + 1) ↦ a i)
      (Finset.mem_univ ⟨n, hn⟩))
  · have hd := hN n (by omega); rw [Real.dist_eq, abs_lt] at hd
    exact le_max_of_le_left (le_max_of_le_right (by linarith))

private lemma ae_fst_le_of_measure_gt_zero {μ : Measure (ℕ × I)} {n : ℕ}
    (hsupp : μ {p : ℕ × I | n < p.1} = 0) : ∀ᵐ p ∂μ, p.1 ≤ n := by
  rw [ae_iff]; rwa [show {p : ℕ × I | ¬p.1 ≤ n} = {p : ℕ × I | n < p.1} by ext; exact Nat.not_le]

private lemma log_nat_add_one_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Real.log ((k : ℝ) + 1) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact Real.log_pos (by linarith)

private lemma log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.log_pos (by linarith)

private noncomputable def mkBCF_nonneg (f : ℕ × I → ℝ) (hf : Continuous f) (B : ℝ)
    (h0 : ∀ p, 0 ≤ f p) (hB : ∀ p, f p ≤ B) : (ℕ × I) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ B fun p q ↦ by
    change dist (f p) (f q) ≤ B; rw [Real.dist_eq, abs_le]
    constructor <;> linarith [h0 p, h0 q, hB p, hB q]

private lemma integral_sub_ite_lt {μ : Measure (ℕ × I)} {g : ℕ × I → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ p, 0 ≤ g p) (hg_int : Integrable g μ) (T : ℕ) :
    ∫ p, g p ∂μ - ∫ p, (if p.1 < T then g p else 0) ∂μ = ∫ p, (if T ≤ p.1 then g p else 0) ∂μ := by
  have hlt : Integrable (fun p : ℕ × I ↦ if p.1 < T then g p else 0) μ :=
    hg_int.mono' (continuous_ite_fst_pred (fun x ↦ x < T) hg_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (ite_nonneg_of_nonneg (hg_nn p))]
        exact ite_le_self_of_nonneg (hg_nn p))
  rw [← integral_sub hg_int hlt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  by_cases h : T ≤ p.1
  · rw [ite_eq_right_iff.2 (fun h' ↦ by omega), ite_eq_left_iff.2 (fun h' ↦ (h' h).elim), sub_zero]
  · rw [ite_eq_left_iff.2 (fun h' ↦ by omega), ite_eq_right_iff.2 (fun h' ↦ (h h').elim), sub_self]

/-- Under weak convergence of probability measures on `ℕ × unitInterval`, the average edge density
on communities of size at least `2` converges. -/
theorem tendsto_alpha_of_tendsto_probabilityMeasure
    {P_n : ℕ → ProbabilityMeasure (ℕ × I)} {P : ProbabilityMeasure (ℕ × I)}
    (hweak : Tendsto P_n atTop (𝓝 P)) :
    Tendsto (fun n ↦ ∫ p, (if 2 ≤ p.1 then (p.2 : ℝ) else 0) ∂(P_n n : Measure (ℕ × I)))
      atTop (𝓝 (∫ p, (if 2 ≤ p.1 then (p.2 : ℝ) else 0) ∂(P : Measure (ℕ × I)))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak)
    (mkBCF_nonneg (fun p ↦ if 2 ≤ p.1 then (p.2 : ℝ) else 0)
      (continuous_ite_fst_pred (fun x ↦ 2 ≤ x) (continuous_subtype_val.comp continuous_snd)) 1
      (fun r ↦ ite_nonneg_of_nonneg r.2.2.1)
      (fun r ↦ by split_ifs <;> [exact r.2.2.2; exact zero_le_one]))

/-- Weak convergence of probability measures together with convergence of the logarithmic degree
moment implies uniform integrability of `sizeDegLogWeight` (uniformly vanishing tails). -/
theorem tendsto_tail_sizeDegLogWeight_uniform
    {P_n : ℕ → ProbabilityMeasure (ℕ × I)} {P : ProbabilityMeasure (ℕ × I)}
    (hweak : Tendsto P_n atTop (𝓝 P))
    (hintP : Integrable sizeDegLogWeight (P : Measure (ℕ × I)))
    (hintPn : ∀ n, Integrable sizeDegLogWeight (P_n n : Measure (ℕ × I)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(P_n n : Measure (ℕ × I)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂(P : Measure (ℕ × I))))) :
    ∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ n : ℕ,
      ∫ p, (if t ≤ p.1 then sizeDegLogWeight p else 0) ∂(P_n n : Measure (ℕ × I)) < ε := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.1 (tendsto_tail_sizeDegLogWeight_single hintP))
    (ε / 2) (half_pos hε)
  have hP_tail : ∫ p, (if T₀ ≤ p.1 then sizeDegLogWeight p else 0) ∂(P : Measure (ℕ × I)) <
      ε / 2 := by
    have h0 := hT₀ T₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p ↦
      ite_nonneg_of_nonneg (sizeDegLogWeight_nonneg p))] at h0
  let fT := mkBCF_nonneg (fun p ↦ if p.1 < T₀ then sizeDegLogWeight p else 0)
    (continuous_ite_fst_pred (fun x ↦ x < T₀) continuous_sizeDegLogWeight)
    ((T₀ : ℝ) * Real.log ((T₀ : ℝ) + 1))
    (fun r ↦ ite_nonneg_of_nonneg (sizeDegLogWeight_nonneg r))
    (fun r ↦ by
      split_ifs with hr
      · exact mul_le_mul ((sizeDegWeight_le_fst r).trans (by exact_mod_cast hr.le))
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hr.le 1))
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r.1])) (Nat.cast_nonneg T₀)
      · exact mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T₀])))
  have split_eq : ∀ (μ : Measure (ℕ × I)), Integrable sizeDegLogWeight μ →
      ∫ p, (if T₀ ≤ p.1 then sizeDegLogWeight p else 0) ∂μ =
        ∫ p, sizeDegLogWeight p ∂μ - ∫ p, fT p ∂μ := fun μ hμ ↦
    (integral_sub_ite_lt continuous_sizeDegLogWeight sizeDegLogWeight_nonneg hμ T₀).symm
  have htail_tendsto :
      Tendsto (fun n ↦ ∫ p, (if T₀ ≤ p.1 then sizeDegLogWeight p else 0) ∂(P_n n : Measure (ℕ × I)))
        atTop (𝓝 (∫ p, (if T₀ ≤ p.1 then sizeDegLogWeight p else 0) ∂(P : Measure (ℕ × I)))) := by
    simpa only [split_eq (P : Measure (ℕ × I)) hintP,
      fun n ↦ split_eq (P_n n : Measure (ℕ × I)) (hintPn n)] using
      hmom.sub ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) fT)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htail_tendsto) (ε / 2) (half_pos hε)
  have hfin : ∀ n : Fin N, ∃ Tn : ℕ, ∀ t ≥ Tn,
      ∫ p, (if t ≤ p.1 then sizeDegLogWeight p else 0) ∂(P_n n : Measure (ℕ × I)) < ε := fun n ↦ by
    obtain ⟨Tn, hTn⟩ := (Metric.tendsto_atTop.1 (tendsto_tail_sizeDegLogWeight_single (hintPn n)))
      ε hε
    refine ⟨Tn, fun t ht ↦ ?_⟩
    have h0 := hTn t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p ↦
      ite_nonneg_of_nonneg (sizeDegLogWeight_nonneg p))] at h0
  choose Tfin hTfin using hfin
  refine ⟨max T₀ (Finset.univ.sup Tfin), fun t ht n ↦ ?_⟩
  by_cases hn : n < N
  · exact hTfin ⟨n, hn⟩ t ((Finset.le_sup (f := Tfin) (Finset.mem_univ ⟨n, hn⟩)).trans
      ((le_max_right _ _).trans ht))
  · have hmono := tail_ite_mono sizeDegLogWeight_nonneg ((le_max_left _ _).trans ht)
      (integrable_ite_fst_sizeDegLogWeight (hintPn n) (fun x ↦ T₀ ≤ x))
    have hdist := hN n (Nat.le_of_not_lt hn); rw [Real.dist_eq, abs_lt] at hdist; linarith

/-- Integrability of `sizeDegLogWeight` implies integrability of `sizeDegWeight`. -/
theorem integrable_sizeDegWeight_of_integrable_logWeight {μ : Measure (ℕ × I)}
    (h : Integrable sizeDegLogWeight μ) : Integrable sizeDegWeight μ :=
  h.mono' continuous_sizeDegWeight.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ by
    rw [Real.norm_of_nonneg (sizeDegWeight_nonneg p)]; exact sizeDegWeight_le_sizeDegLogWeight p)

/-- Under weak convergence and logarithmic-moment convergence, the average degree weight
`∫ sizeDegWeight` converges to the limiting value. -/
theorem tendsto_kappa_of_tendsto_probabilityMeasure_and_logMoment
    {P_n : ℕ → ProbabilityMeasure (ℕ × I)} {P : ProbabilityMeasure (ℕ × I)}
    (hweak : Tendsto P_n atTop (𝓝 P))
    (hintP : Integrable sizeDegLogWeight (P : Measure (ℕ × I)))
    (hintPn : ∀ n, Integrable sizeDegLogWeight (P_n n : Measure (ℕ × I)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(P_n n : Measure (ℕ × I)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂(P : Measure (ℕ × I))))) :
    Tendsto (fun n ↦ ∫ p, sizeDegWeight p ∂(P_n n : Measure (ℕ × I)))
      atTop (𝓝 (∫ p, sizeDegWeight p ∂(P : Measure (ℕ × I)))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨T₁, hT₁⟩ := tendsto_tail_sizeDegLogWeight_uniform hweak hintP hintPn hmom (ε / 3) hε3
  obtain ⟨T₂, hT₂'⟩ := (Metric.tendsto_atTop.1 (tendsto_tail_sizeDegLogWeight_single hintP))
    (ε / 3) hε3
  have hT₂ : ∫ p, (if T₂ ≤ p.1 then sizeDegLogWeight p else 0) ∂(P : Measure (ℕ × I)) < ε / 3 := by
    have h0 := hT₂' T₂ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun p ↦
      ite_nonneg_of_nonneg (sizeDegLogWeight_nonneg p))] at h0
  let T : ℕ := max T₁ T₂
  let fT := mkBCF_nonneg (fun p ↦ if p.1 < T then sizeDegWeight p else 0)
    (continuous_ite_fst_pred (fun x ↦ x < T) continuous_sizeDegWeight) (T : ℝ)
    (fun r ↦ ite_nonneg_of_nonneg (sizeDegWeight_nonneg r))
    (fun r ↦ by split_ifs with hr <;>
      [exact (sizeDegWeight_le_fst r).trans (by exact_mod_cast hr.le); exact Nat.cast_nonneg T])
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1
    ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) fT)) (ε / 3) hε3
  refine ⟨N, fun n hn ↦ ?_⟩
  have tail_le_log : ∀ (μ : Measure (ℕ × I)), Integrable sizeDegLogWeight μ →
      ∫ p, (if T ≤ p.1 then sizeDegWeight p else 0) ∂μ ≤
        ∫ p, (if T ≤ p.1 then sizeDegLogWeight p else 0) ∂μ := fun μ hμ ↦
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun p ↦ ite_nonneg_of_nonneg (sizeDegWeight_nonneg p))
      (integrable_ite_fst_sizeDegLogWeight hμ (fun x ↦ T ≤ x))
      (Filter.Eventually.of_forall fun p ↦ by
        dsimp only; split_ifs <;> [exact sizeDegWeight_le_sizeDegLogWeight p; exact le_rfl])
  have hPn_tail := (tail_le_log (P_n n : Measure (ℕ × I)) (hintPn n)).trans_lt
    (hT₁ T (le_max_left T₁ T₂) n)
  have hPn_nn : 0 ≤ ∫ p, (if T ≤ p.1 then sizeDegWeight p else 0) ∂(P_n n : Measure (ℕ × I)) :=
    integral_nonneg fun p ↦ ite_nonneg_of_nonneg (sizeDegWeight_nonneg p)
  have hP_tail' := (tail_le_log (P : Measure (ℕ × I)) hintP).trans_lt
    ((tail_ite_mono sizeDegLogWeight_nonneg (le_max_right T₁ T₂)
      (integrable_ite_fst_sizeDegLogWeight hintP (fun x ↦ T₂ ≤ x))).trans_lt hT₂)
  have hP_nn : 0 ≤ ∫ p, (if T ≤ p.1 then sizeDegWeight p else 0) ∂(P : Measure (ℕ × I)) :=
    integral_nonneg fun p ↦ ite_nonneg_of_nonneg (sizeDegWeight_nonneg p)
  have hmid := hN n hn; rw [Real.dist_eq, abs_lt] at hmid ⊢
  have hs1 : ∫ p, sizeDegWeight p ∂(P_n n : Measure (ℕ × I)) -
      ∫ p, fT p ∂(P_n n : Measure (ℕ × I)) =
      ∫ p, (if T ≤ p.1 then sizeDegWeight p else 0) ∂(P_n n : Measure (ℕ × I)) :=
    integral_sub_ite_lt continuous_sizeDegWeight sizeDegWeight_nonneg
      (integrable_sizeDegWeight_of_integrable_logWeight (hintPn n)) T
  have hs2 : ∫ p, sizeDegWeight p ∂(P : Measure (ℕ × I)) -
      ∫ p, fT p ∂(P : Measure (ℕ × I)) =
      ∫ p, (if T ≤ p.1 then sizeDegWeight p else 0) ∂(P : Measure (ℕ × I)) :=
    integral_sub_ite_lt continuous_sizeDegWeight sizeDegWeight_nonneg
      (integrable_sizeDegWeight_of_integrable_logWeight hintP) T
  constructor <;> linarith

/-! ### Part 2: Slow-growth de la Vallée Poussin function -/

private noncomputable def psiLog (k : ℕ) : ℝ := (k : ℝ) / Real.log ((k : ℝ) + 1)

private lemma psiLog_pos {k : ℕ} (hk : 1 ≤ k) : 0 < psiLog k :=
  div_pos (by exact_mod_cast hk) (log_nat_add_one_pos hk)

private lemma psiLog_strictMonoOn : ∀ ⦃j k : ℕ⦄, 1 ≤ j → j < k → psiLog j < psiLog k := by
  have hmono : StrictMonoOn (fun t : ℝ ↦ t / Real.log (t + 1)) (Set.Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
    · intro t (ht1 : (1 : ℝ) ≤ t)
      have hcont_log : ContinuousAt (fun s : ℝ ↦ Real.log (s + 1)) t :=
        ContinuousAt.comp (f := fun s : ℝ ↦ s + 1) (g := Real.log)
          (Real.continuousAt_log (by linarith)) (continuous_id.add continuous_const).continuousAt
      exact (continuousAt_id.div hcont_log (Real.log_pos (by linarith)).ne').continuousWithinAt
    · intro t ht; rw [interior_Ici] at ht; have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (t + 1)⁻¹ t := by
        have hc := (Real.hasDerivAt_log (x := t + 1) (by linarith)).comp t
          ((hasDerivAt_id t).add (hasDerivAt_const t (1 : ℝ)))
        rwa [show (t + 1)⁻¹ * (1 + 0) = (t + 1)⁻¹ by ring] at hc
      have hlog_ne : Real.log (t + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
      have h3 : HasDerivAt (fun s : ℝ ↦ s / Real.log (s + 1))
          ((1 * Real.log (t + 1) - t * (t + 1)⁻¹) / Real.log (t + 1) ^ 2) t :=
        (hasDerivAt_id t).div h2 hlog_ne
      rw [h3.deriv]
      have hinv_ne : (t + 1)⁻¹ ≠ 1 := fun h ↦ by
        have : t + 1 = 1 := by simpa using congrArg Inv.inv h
        linarith
      have hlt := Real.log_lt_sub_one_of_pos (inv_pos.2 (by linarith : (0 : ℝ) < t + 1)) hinv_ne
      rw [Real.log_inv] at hlt
      exact div_pos (by linarith [show t * (t + 1)⁻¹ = 1 - (t + 1)⁻¹ by field_simp; ring])
        (sq_pos_of_ne_zero hlog_ne)
  intro j k hj hjk
  exact hmono (by exact_mod_cast hj : (1 : ℝ) ≤ j)
    (by exact_mod_cast (hj.trans hjk.le) : (1 : ℝ) ≤ k) (by exact_mod_cast hjk)

private lemma tendsto_psiLog_atTop : Tendsto psiLog atTop atTop := by
  have h0 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  have h1 : Tendsto (fun x : ℝ ↦ Real.log (x + 1) / (x + 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log (x + 1) / (x + 1) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos (by linarith)) (by linarith)
  have h2 : Tendsto (fun x : ℝ ↦ (x + 1) / Real.log (x + 1)) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)).congr'
      (Filter.eventually_atTop.2 ⟨1, fun x _ ↦ by simp [inv_div]⟩)
  have hdiff : ∀ᶠ k : ℕ in atTop,
      ((k : ℝ) + 1) / Real.log ((k : ℝ) + 1) - 1 / Real.log 3 ≤ psiLog k := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hinv := one_div_le_one_div_of_le (by linarith [one_le_log_three])
      (Real.log_le_log (by norm_num) (by linarith : (3 : ℝ) ≤ (k : ℝ) + 1))
    unfold psiLog; rw [add_div]; linarith
  exact tendsto_atTop_mono' atTop hdiff
    ((h2.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)

private lemma summable_mul_quarter : Summable (fun r : ℕ ↦ ((r : ℝ) + 1) * ((1 / 4 : ℝ) ^ r)) := by
  have h1 : Summable (fun r : ℕ ↦ (r : ℝ) * ((1 / 4 : ℝ) ^ r)) := by
    simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := (1 / 4 : ℝ))
      (by rw [Real.norm_of_nonneg (by norm_num)]; norm_num)
  simpa [add_mul] using h1.add (summable_geometric_of_lt_one (r := (1 / 4 : ℝ))
    (by norm_num) (by norm_num))

private lemma tendsto_tsum_tail_quarter :
    Tendsto (fun R : ℕ ↦ ∑' m : ℕ, (((R + m : ℕ) + 1 : ℝ)) * ((1 / 4 : ℝ) ^ (R + m)))
      atTop (𝓝 0) :=
  (tendsto_sum_nat_add (fun r : ℕ ↦ ((r : ℝ) + 1) * ((1 / 4 : ℝ) ^ r))).congr fun R ↦ by
    congr 1; ext m; simp [Nat.add_comm]

private noncomputable def slowGrowthTarget (T : ℕ → ℕ) (k : ℕ) : ℝ :=
  1 + ((Finset.Icc 1 k).filter (fun r ↦ T r ≤ k)).card

private noncomputable def slowGrowthFun (T : ℕ → ℕ) : ℕ → ℝ :=
  Nat.rec 1 (fun k prev ↦
    if k = 0 then 1 else min (slowGrowthTarget T (k + 1)) (prev * (psiLog (k + 1) / psiLog k)))

private lemma strictMono_ge_add_one {T : ℕ → ℕ} (hT0 : T 0 = 1) (hT : StrictMono T) :
    ∀ m, m + 1 ≤ T m := by
  intro m; induction m with
  | zero => simp [hT0]
  | succ m ih => have hlt : T m < T (m + 1) := hT (Nat.lt_succ_self m); omega

private lemma slowGrowthTarget_eq_of_Ico {T : ℕ → ℕ} (hT0 : T 0 = 1) (hT : StrictMono T)
    {r k : ℕ} (hlo : T r ≤ k) (hhi : k < T (r + 1)) :
    slowGrowthTarget T k = (r : ℝ) + 1 := by
  unfold slowGrowthTarget
  have hset : (Finset.Icc 1 k).filter (fun j ↦ T j ≤ k) = Finset.Icc 1 r := by
    ext j; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]; constructor
    · intro ⟨⟨hj1, _⟩, hTj⟩; refine ⟨hj1, ?_⟩; by_contra hlt
      have := hT.monotone (by omega : r + 1 ≤ j); omega
    · intro ⟨hj1, hjr⟩
      have hTj : T j ≤ T r := hT.monotone hjr
      have hge := strictMono_ge_add_one hT0 hT j
      exact ⟨⟨hj1, by omega⟩, hTj.trans hlo⟩
  rw [hset, Nat.card_Icc, show r + 1 - 1 = r by omega]; ring

private lemma slowGrowthTarget_mono (T : ℕ → ℕ) : Monotone (slowGrowthTarget T) := by
  intro j k hjk; unfold slowGrowthTarget
  have hsub : (Finset.Icc 1 j).filter (fun r ↦ T r ≤ j) ⊆
      (Finset.Icc 1 k).filter (fun r ↦ T r ≤ k) := fun r hr ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    exact ⟨⟨hr.1.1, hr.1.2.trans hjk⟩, hr.2.trans hjk⟩
  linarith [Nat.cast_le (α := ℝ).2 (Finset.card_le_card hsub)]

private lemma slowGrowthFun_props {T : ℕ → ℕ} (hT0 : T 0 = 1) (hT : StrictMono T) :
    (slowGrowthFun T 0 = 1 ∧ slowGrowthFun T 1 = 1) ∧
    (Monotone (slowGrowthFun T) ∧ ∀ k, 1 ≤ slowGrowthFun T k) ∧
    (∀ k, slowGrowthFun T k ≤ slowGrowthTarget T k) ∧
    Tendsto (slowGrowthFun T) atTop atTop ∧
    (∀ ⦃j k : ℕ⦄, 1 ≤ j → j ≤ k →
      (j : ℝ) / (slowGrowthFun T j * Real.log ((j : ℝ) + 1)) ≤
        (k : ℝ) / (slowGrowthFun T k * Real.log ((k : ℝ) + 1))) := by
  let φ := slowGrowthFun T
  have hT_ge := strictMono_ge_add_one hT0 hT
  have htarget_ge : ∀ k, 1 ≤ slowGrowthTarget T k := fun k ↦ by
    unfold slowGrowthTarget
    linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 k).filter (fun r ↦ T r ≤ k)).card]
  have hφ0 : φ 0 = 1 := rfl
  have hφ1 : φ 1 = 1 := by simp [φ, slowGrowthFun]
  have hφ_succ : ∀ k ≥ 1,
      φ (k + 1) = min (slowGrowthTarget T (k + 1)) (φ k * (psiLog (k + 1) / psiLog k)) := by
    intro k hk; have hk0 : k ≠ 0 := by omega
    change (if k = 0 then 1 else
      min (slowGrowthTarget T (k + 1)) (φ k * (psiLog (k + 1) / psiLog k))) = _
    rw [ite_eq_right_iff.2 (fun h ↦ (hk0 h).elim)]
  have hratio_ge : ∀ k ≥ 1, 1 ≤ psiLog (k + 1) / psiLog k := fun k hk ↦
    (one_le_div (psiLog_pos hk)).2 (psiLog_strictMonoOn hk (Nat.lt_succ_self k)).le
  have hge_le : ∀ k, 1 ≤ φ k ∧ φ k ≤ slowGrowthTarget T k := by
    intro k; induction k with
    | zero => exact ⟨le_rfl, htarget_ge 0⟩
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; exact ⟨by simp [hφ1], by rw [hφ1]; exact htarget_ge 1⟩
      · have hk1 : 1 ≤ k := by omega
        rw [hφ_succ k hk1]
        exact ⟨le_min (htarget_ge (k + 1)) ((mul_one (1 : ℝ)).symm.le.trans
          (mul_le_mul ih.1 (hratio_ge k hk1) zero_le_one (by linarith [ih.1]))), min_le_left _ _⟩
  have hφ_ge : ∀ k, 1 ≤ φ k := fun k ↦ (hge_le k).1
  have hφ_le : ∀ k, φ k ≤ slowGrowthTarget T k := fun k ↦ (hge_le k).2
  have hφ_mono : Monotone φ := monotone_nat_of_le_succ fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [hφ0, hφ1]
    · have hk1 : 1 ≤ k := by omega
      rw [hφ_succ k hk1]
      exact le_min ((hφ_le k).trans (slowGrowthTarget_mono T (Nat.le_succ k)))
        ((mul_one (φ k)).symm.le.trans
          (mul_le_mul_of_nonneg_left (hratio_ge k hk1) (by linarith [hφ_ge k])))
  have hquot : ∀ ⦃j k : ℕ⦄, 1 ≤ j → j ≤ k →
      (j : ℝ) / (φ j * Real.log ((j : ℝ) + 1)) ≤ (k : ℝ) / (φ k * Real.log ((k : ℝ) + 1)) := by
    have hstep : ∀ k ≥ 1, psiLog k / φ k ≤ psiLog (k + 1) / φ (k + 1) := fun k hk ↦ by
      have hψk := psiLog_pos hk
      have hle : φ (k + 1) ≤ φ k * (psiLog (k + 1) / psiLog k) := by
        rw [hφ_succ k hk]; exact min_le_right _ _
      rw [div_le_div_iff₀ (by linarith [hφ_ge k]) (by linarith [hφ_ge (k + 1)])]
      linarith [mul_le_mul_of_nonneg_left hle hψk.le,
        show psiLog k * (φ k * (psiLog (k + 1) / psiLog k)) = psiLog (k + 1) * φ k by
          field_simp [hψk.ne']]
    have hrec : ∀ {j d : ℕ}, 1 ≤ j → psiLog j / φ j ≤ psiLog (j + d) / φ (j + d) := by
      intro j d hj; induction d with
      | zero => simp
      | succ d ih => exact ih.trans (hstep (j + d) (by omega))
    intro j k hj hjk; have h := hrec (j := j) (d := k - j) hj
    rw [Nat.add_sub_cancel' hjk] at h; simpa [psiLog, div_div, mul_comm] using h
  have htop : Tendsto φ atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B; obtain ⟨r, hr⟩ := exists_nat_gt B
    have hex : ∃ k ≥ T r, (r : ℝ) + 1 ≤ φ k := by
      by_contra hno; push Not at hno
      have hψ0 : 0 < psiLog (T r) := psiLog_pos (by have := hT_ge r; omega)
      have hmul_eq : ∀ d : ℕ, φ (T r + d) = φ (T r) * (psiLog (T r + d) / psiLog (T r)) := by
        intro d; induction d with
        | zero => simp [hψ0.ne']
        | succ d ih =>
          have hge1 : 1 ≤ T r + d := by have := hT_ge r; omega
          have hlt := hno (T r + d + 1) (by omega)
          have htg : (r : ℝ) + 1 ≤ slowGrowthTarget T (T r + d + 1) := by
            rw [← slowGrowthTarget_eq_of_Ico hT0 hT le_rfl (hT (Nat.lt_succ_self r))]
            exact slowGrowthTarget_mono T (by omega)
          have hstep_eq : φ (T r + d + 1) =
              φ (T r + d) * (psiLog (T r + d + 1) / psiLog (T r + d)) := by
            rw [hφ_succ (T r + d) hge1] at hlt ⊢
            rcases min_cases (slowGrowthTarget T (T r + d + 1))
              (φ (T r + d) * (psiLog (T r + d + 1) / psiLog (T r + d))) with ⟨heq, _⟩ | ⟨heq, _⟩
            · linarith
            · exact heq
          rw [show T r + (d + 1) = T r + d + 1 by omega, hstep_eq, ih]
          have hpos : psiLog (T r + d) ≠ 0 := (psiLog_pos hge1).ne'
          field_simp [hpos, hψ0.ne']
      obtain ⟨d, hd⟩ := Filter.eventually_atTop.1
        ((tendsto_atTop.1 (tendsto_psiLog_atTop.comp (tendsto_add_atTop_nat (T r))))
          (((r : ℝ) + 1) * psiLog (T r)))
      have hdd : ((r : ℝ) + 1) * psiLog (T r) ≤ psiLog (T r + d) := by
        simpa [Nat.add_comm] using hd d le_rfl
      have hbd : (r : ℝ) + 1 ≤ φ (T r + d) := by
        rw [hmul_eq d]
        exact (show (r : ℝ) + 1 = 1 * (((r : ℝ) + 1) * psiLog (T r) / psiLog (T r)) by
          field_simp [hψ0.ne']).le.trans (mul_le_mul (hφ_ge (T r))
            (div_le_div_of_nonneg_right hdd hψ0.le) (by positivity) (by linarith [hφ_ge (T r)]))
      linarith [hno (T r + d) (by omega)]
    obtain ⟨K, _, hK⟩ := hex; exact ⟨K, fun k hk ↦ by linarith [hφ_mono hk]⟩
  exact ⟨⟨hφ0, hφ1⟩, ⟨hφ_mono, hφ_ge⟩, hφ_le, htop, hquot⟩

private lemma slowGrowth_shell_bound {T : ℕ → ℕ} (hT0 : T 0 = 1) (hT : StrictMono T)
    {μ : Measure (ℕ × I)} (hμ : Integrable sizeDegLogWeight μ)
    (hT_tail : ∀ r : ℕ, 1 ≤ r → ∫ p, (if T r ≤ p.1 then sizeDegLogWeight p else 0) ∂μ ≤
      (1 / 4 : ℝ) ^ r)
    {R : ℕ} (hR : 1 ≤ R) :
    Integrable (fun p ↦ if T R ≤ p.1 then sizeDegLogWeight p * slowGrowthFun T p.1 else 0) μ ∧
    ∫ p, (if T R ≤ p.1 then sizeDegLogWeight p * slowGrowthFun T p.1 else 0) ∂μ ≤
      ∑' m : ℕ, ((R + m : ℕ) + 1 : ℝ) * ((1 / 4 : ℝ) ^ (R + m)) := by
  let φ := slowGrowthFun T
  obtain ⟨_, ⟨_, hφ_ge⟩, hφ_le, _, _⟩ := slowGrowthFun_props hT0 hT
  have hT_ge := strictMono_ge_add_one hT0 hT
  have hcont_wφ : Continuous (fun p : ℕ × I ↦ sizeDegLogWeight p * φ p.1) :=
    continuous_sizeDegLogWeight.mul ((continuous_of_discreteTopology (f := φ)).comp continuous_fst)
  have hnn_wφ : ∀ p : ℕ × I, 0 ≤ sizeDegLogWeight p * φ p.1 := fun p ↦
    mul_nonneg (sizeDegLogWeight_nonneg p) (by linarith [hφ_ge p.1])
  let f : ℕ → ℕ × I → ℝ := fun m p ↦
    if T (R + m) ≤ p.1 ∧ p.1 < T (R + m + 1) then sizeDegLogWeight p * φ p.1 else 0
  have hf_nn : ∀ m p, 0 ≤ f m p := fun m p ↦ ite_nonneg_of_nonneg (hnn_wφ p)
  have hf_le : ∀ m p, f m p ≤
      (((R + m : ℕ) + 1 : ℝ)) * (if T (R + m) ≤ p.1 then sizeDegLogWeight p else 0) := by
    intro m p; dsimp only [f]
    by_cases h : T (R + m) ≤ p.1 ∧ p.1 < T (R + m + 1)
    · rw [ite_eq_left_iff.2 (fun h' ↦ (h' h).elim), ite_eq_left_iff.2 (fun h' ↦ (h' h.1).elim)]
      have hφ_bd := (hφ_le p.1).trans (le_of_eq (slowGrowthTarget_eq_of_Ico hT0 hT h.1 h.2))
      linarith [mul_le_mul_of_nonneg_left hφ_bd (sizeDegLogWeight_nonneg p)]
    · rw [ite_eq_right_iff.2 (fun h' ↦ (h h').elim)]
      exact mul_nonneg (by positivity) (ite_nonneg_of_nonneg (sizeDegLogWeight_nonneg p))
  have hf_int : ∀ m, Integrable (f m) μ := fun m ↦
    ((integrable_ite_fst_sizeDegLogWeight hμ (fun x ↦ T (R + m) ≤ x)).const_mul
      (((R + m : ℕ) + 1 : ℝ))).mono'
      (continuous_ite_fst_pred (fun x ↦ T (R + m) ≤ x ∧ x < T (R + m + 1))
        hcont_wφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (hf_nn m p)]; exact hf_le m p)
  have hf_int_le : ∀ m, ∫ p, f m p ∂μ ≤ (((R + m : ℕ) + 1 : ℝ)) * ((1 / 4 : ℝ) ^ (R + m)) :=
    fun m ↦ by
      have h1 := integral_mono (hf_int m)
        ((integrable_ite_fst_sizeDegLogWeight hμ (fun x ↦ T (R + m) ≤ x)).const_mul _) (hf_le m)
      rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hT_tail (R + m) (by omega)) (by positivity))
  have hsum_bd : Summable (fun m : ℕ ↦ (((R + m : ℕ) + 1 : ℝ)) * ((1 / 4 : ℝ) ^ (R + m))) :=
    ((summable_nat_add_iff R).2 summable_mul_quarter).congr fun m ↦ by simp [Nat.add_comm]
  have hsum_int : Summable (fun m ↦ ∫ p, ‖f m p‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun p ↦ norm_nonneg _)
      (fun m ↦ by simpa only [Real.norm_of_nonneg (hf_nn m _)] using hf_int_le m) hsum_bd
  have hpw : ∀ p : ℕ × I,
      HasSum (fun m ↦ f m p) (if T R ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0) := by
    intro p; by_cases hTR : T R ≤ p.1
    · rw [ite_eq_left_iff.2 (fun h ↦ (h hTR).elim)]
      have hex_gt : ∃ m : ℕ, p.1 < T (R + m + 1) := ⟨p.1, by have := hT_ge (R + p.1 + 1); omega⟩
      classical
      let m₀ : ℕ := Nat.find hex_gt
      have hm₀_lt : p.1 < T (R + m₀ + 1) := Nat.find_spec hex_gt
      have hm₀_ge : T (R + m₀) ≤ p.1 := by
        cases hm : m₀ with
        | zero => simpa using hTR
        | succ m' =>
          have := Nat.find_min hex_gt (by omega : m' < m₀)
          rw [show R + (m' + 1) = R + m' + 1 by omega]; omega
      have hsingle : ∀ m, m ≠ m₀ → f m p = 0 := fun m hm ↦ by
        dsimp only [f]; refine ite_eq_right_iff.2 fun h ↦ ?_
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · have := hT.monotone (by omega : R + m + 1 ≤ R + m₀); omega
        · have := hT.monotone (by omega : R + m₀ + 1 ≤ R + m); omega
      rw [← (ite_eq_left_iff.2 (fun h ↦ (h ⟨hm₀_ge, hm₀_lt⟩).elim) :
        f m₀ p = sizeDegLogWeight p * φ p.1)]
      exact hasSum_single m₀ hsingle
    · rw [ite_eq_right_iff.2 (fun h ↦ (hTR h).elim)]
      have hall : ∀ m, f m p = 0 := fun m ↦ by
        dsimp only [f]; refine ite_eq_right_iff.2 fun h ↦ ?_
        have := hT.monotone (by omega : R ≤ R + m); omega
      simp_rw [hall]; exact hasSum_zero
  have htsum_eq : (fun p ↦ ∑' m, f m p) =
      (fun p ↦ if T R ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0) :=
    funext fun p ↦ (hpw p).tsum_eq
  have hint_tail : Integrable (fun p ↦ if T R ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0) μ := by
    rw [← htsum_eq]
    have hcont_tail := continuous_ite_fst_pred (fun x ↦ T R ≤ x) hcont_wφ
    refine ⟨(htsum_eq ▸ hcont_tail).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle_lin : ∫⁻ p, ‖∑' m, f m p‖ₑ ∂μ ≤ ∑' m, ∫⁻ p, ‖f m p‖ₑ ∂μ := by
      rw [← lintegral_tsum fun m ↦ (hf_int m).aestronglyMeasurable.eNorm]
      refine lintegral_mono fun p ↦ ?_
      rw [Real.eNorm_of_nonneg (tsum_nonneg fun m ↦ hf_nn m p),
        ENNReal.ofReal_tsum_of_nonneg (fun m ↦ hf_nn m p) (hpw p).summable]
      exact le_of_eq (tsum_congr fun m ↦ (Real.eNorm_of_nonneg (hf_nn m p)).symm)
    refine lt_of_le_of_lt hle_lin ?_
    have hconv : ∀ m, ∫⁻ p, ‖f m p‖ₑ ∂μ = ENNReal.ofReal (∫ p, ‖f m p‖ ∂μ) := fun m ↦
      (ofReal_integral_norm_eq_lintegral_eNorm (hf_int m)).symm
    simp_rw [hconv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg fun p ↦ norm_nonneg _) hsum_int]
    exact ENNReal.ofReal_lt_top
  have hhasSum := hasSum_integral_of_summable_integral_norm hf_int hsum_int
  rw [htsum_eq] at hhasSum; refine ⟨hint_tail, ?_⟩; rw [← hhasSum.tsum_eq]
  have hsum_f : Summable (fun m ↦ ∫ p, f m p ∂μ) :=
    hsum_int.congr fun m ↦ by congr 1; ext p; exact Real.norm_of_nonneg (hf_nn m p)
  exact hsum_f.tsum_le_tsum hf_int_le hsum_bd

/-- Existence of a slow-growth de la Vallée Poussin function `φ : ℕ → ℝ` that grows to `+∞`
while preserving monotonicity of `k ↦ k / (φ k * log(k + 1))` on `k ≥ 1` and uniform
integrability (with uniform bound `M`) of `sizeDegLogWeight * φ`. -/
theorem exists_slowGrowth_uniform_integrable
    {P_n : ℕ → ProbabilityMeasure (ℕ × I)} {P : ProbabilityMeasure (ℕ × I)}
    (hweak : Tendsto P_n atTop (𝓝 P))
    (hintP : Integrable sizeDegLogWeight (P : Measure (ℕ × I)))
    (hintPn : ∀ n, Integrable sizeDegLogWeight (P_n n : Measure (ℕ × I)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(P_n n : Measure (ℕ × I)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂(P : Measure (ℕ × I))))) :
    ∃ (φ : ℕ → ℝ) (M : ℝ),
      (φ 0 = 1 ∧ φ 1 = 1) ∧
      (Monotone φ ∧ ∀ k, 1 ≤ φ k) ∧
      Tendsto φ atTop atTop ∧
      (∀ ⦃j k : ℕ⦄, 1 ≤ j → j ≤ k →
        (j : ℝ) / (φ j * Real.log ((j : ℝ) + 1)) ≤
          (k : ℝ) / (φ k * Real.log ((k : ℝ) + 1))) ∧
      (∀ n, Integrable (fun p ↦ sizeDegLogWeight p * φ p.1) (P_n n : Measure (ℕ × I))) ∧
      (0 ≤ M ∧ ∀ n, ∫ p, sizeDegLogWeight p * φ p.1 ∂(P_n n : Measure (ℕ × I)) ≤ M) ∧
      (∀ ε > 0, ∃ T : ℕ, ∀ t ≥ T, ∀ n,
        ∫ p, (if t ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0)
          ∂(P_n n : Measure (ℕ × I)) < ε) := by
  have hS : ∀ r : ℕ, ∃ s : ℕ, ∀ t ≥ s, ∀ n : ℕ,
      ∫ p, (if t ≤ p.1 then sizeDegLogWeight p else 0) ∂(P_n n : Measure (ℕ × I)) <
        (1 / 4 : ℝ) ^ r := fun r ↦
    tendsto_tail_sizeDegLogWeight_uniform hweak hintP hintPn hmom ((1 / 4 : ℝ) ^ r) (by positivity)
  choose S hS using hS
  have hT_ex : ∃ T : ℕ → ℕ, T 0 = 1 ∧ StrictMono T ∧
      ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ,
        ∫ p, (if T r ≤ p.1 then sizeDegLogWeight p else 0) ∂(P_n n : Measure (ℕ × I)) ≤
          (1 / 4 : ℝ) ^ r := by
    let T : ℕ → ℕ := Nat.rec 1 (fun r prev ↦ max (prev + 1) (S (r + 1)))
    refine ⟨T, rfl, strictMono_nat_of_lt_succ fun r ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self (T r)) (le_max_left _ _), fun r hr n ↦ ?_⟩
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    exact (hS (r' + 1) (T (r' + 1)) (le_max_right _ _) n).le
  obtain ⟨T, hT0, hT_strictMono, hT_tail⟩ := hT_ex
  let φ := slowGrowthFun T
  obtain ⟨⟨hφ0, hφ1⟩, ⟨hφ_mono, hφ_ge⟩, hφ_le, hφ_top, hquot⟩ :=
    slowGrowthFun_props hT0 hT_strictMono
  have hcont_wφ : Continuous (fun p : ℕ × I ↦ sizeDegLogWeight p * φ p.1) :=
    continuous_sizeDegLogWeight.mul ((continuous_of_discreteTopology (f := φ)).comp continuous_fst)
  have hnonneg_wφ : ∀ p : ℕ × I, 0 ≤ sizeDegLogWeight p * φ p.1 := fun p ↦
    mul_nonneg (sizeDegLogWeight_nonneg p) (by linarith [hφ_ge p.1])
  obtain ⟨M₀, hM₀_nonneg, hM₀⟩ := exists_uniform_upper_bound hmom 0
  have hshell_bound : ∀ R : ℕ, 1 ≤ R → ∀ n : ℕ,
      Integrable (fun p ↦ if T R ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0)
        (P_n n : Measure (ℕ × I)) ∧
      ∫ p, (if T R ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0) ∂(P_n n : Measure (ℕ × I)) ≤
        ∑' m : ℕ, ((R + m : ℕ) + 1 : ℝ) * ((1 / 4 : ℝ) ^ (R + m)) := fun R hR n ↦
    slowGrowth_shell_bound hT0 hT_strictMono (hintPn n) (fun r hr ↦ hT_tail r hr n) hR
  have hlow_le_log : ∀ p : ℕ × I,
      (if p.1 < T 1 then sizeDegLogWeight p * φ p.1 else 0) ≤ sizeDegLogWeight p := fun p ↦ by
    by_cases h : p.1 < T 1
    · rw [ite_eq_left_iff.2 (fun h' ↦ (h' h).elim)]
      have hφ_eq : φ p.1 ≤ 1 := by
        by_cases h0 : p.1 = 0
        · rw [h0]; exact hφ0.le
        · have h0' := slowGrowthTarget_eq_of_Ico hT0 hT_strictMono (r := 0) (by rw [hT0]; omega) h
          exact (hφ_le p.1).trans (by simpa using h0'.le)
      exact (mul_le_mul_of_nonneg_left hφ_eq (sizeDegLogWeight_nonneg p)).trans_eq (mul_one _)
    · rw [ite_eq_right_iff.2 (fun h' ↦ (h h').elim)]; exact sizeDegLogWeight_nonneg p
  let M : ℝ := M₀ + ∑' m : ℕ, (((1 + m : ℕ) + 1 : ℝ)) * ((1 / 4 : ℝ) ^ (1 + m))
  have hlow_int : ∀ n, Integrable (fun p ↦ if p.1 < T 1 then sizeDegLogWeight p * φ p.1 else 0)
      (P_n n : Measure (ℕ × I)) := fun n ↦
    (hintPn n).mono' (continuous_ite_fst_pred (fun x ↦ x < T 1) hcont_wφ).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (ite_nonneg_of_nonneg (hnonneg_wφ p))]; exact hlow_le_log p)
  have hsplit_pw : ∀ p : ℕ × I,
      (if p.1 < T 1 then sizeDegLogWeight p * φ p.1 else 0) +
        (if T 1 ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0) =
      sizeDegLogWeight p * φ p.1 := fun p ↦ by
    by_cases h : p.1 < T 1
    · rw [ite_eq_left_iff.2 (fun h' ↦ (h' h).elim),
        ite_eq_right_iff.2 (fun h' ↦ by omega), add_zero]
    · rw [ite_eq_right_iff.2 (fun h' ↦ (h h').elim),
        ite_eq_left_iff.2 (fun h' ↦ by omega), zero_add]
  have hint_full : ∀ n, Integrable (fun p ↦ sizeDegLogWeight p * φ p.1)
      (P_n n : Measure (ℕ × I)) := fun n ↦
    ((hlow_int n).add (hshell_bound 1 le_rfl n).1).congr (Filter.Eventually.of_forall hsplit_pw)
  have hbd_full : ∀ n, ∫ p, sizeDegLogWeight p * φ p.1 ∂(P_n n : Measure (ℕ × I)) ≤ M := fun n ↦ by
    have hhi := hshell_bound 1 le_rfl n
    have hsplit : ∫ p, sizeDegLogWeight p * φ p.1 ∂(P_n n : Measure (ℕ × I)) =
        ∫ p, (if p.1 < T 1 then sizeDegLogWeight p * φ p.1 else 0) ∂(P_n n : Measure (ℕ × I)) +
        ∫ p, (if T 1 ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0) ∂(P_n n : Measure (ℕ × I)) := by
      rw [← integral_add (hlow_int n) hhi.1]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hsplit_pw p).symm)
    rw [hsplit]
    exact add_le_add ((integral_mono (hlow_int n) (hintPn n) hlow_le_log).trans (hM₀ n)) hhi.2
  have htail_unif : ∀ ε > 0, ∃ K : ℕ, ∀ t ≥ K, ∀ n,
      ∫ p, (if t ≤ p.1 then sizeDegLogWeight p * φ p.1 else 0)
        ∂(P_n n : Measure (ℕ × I)) < ε := by
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.1 tendsto_tsum_tail_quarter) ε hε
    let R : ℕ := max R₀ 1
    have hR_lt : ∑' m : ℕ, (((R + m : ℕ) + 1 : ℝ)) * ((1 / 4 : ℝ) ^ (R + m)) < ε := by
      have h0 := hR₀ R (le_max_left R₀ 1)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun m ↦ by positivity)] at h0
    refine ⟨T R, fun t ht n ↦ ?_⟩
    have hpair := hshell_bound R (le_max_right R₀ 1) n
    exact ((tail_ite_mono hnonneg_wφ ht hpair.1).trans hpair.2).trans_lt hR_lt
  exact ⟨φ, M, ⟨hφ0, hφ1⟩, ⟨hφ_mono, hφ_ge⟩, hφ_top, hquot,
    hint_full, ⟨add_nonneg hM₀_nonneg (tsum_nonneg fun _ ↦ by positivity), hbd_full⟩, htail_unif⟩

/-! ### Part 3: Moment bounds, truncation bridge, and uniform `R₂` bound -/

private lemma size_mul_density_mul_slowGrowth_log_le {φ : ℕ → ℝ} (hφ1 : φ 1 = 1)
    (hφ_nonneg : ∀ k, 0 ≤ φ k) (p : ℕ × I) :
    (p.1 : ℝ) * (p.2 : ℝ) * φ p.1 * Real.log ((p.1 : ℝ) + 1) ≤
      Real.log 2 + sizeDegLogWeight p * φ p.1 := by
  rcases p with ⟨x, q⟩; match x with
  | 0 => simp [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  | 1 =>
    simp only [Nat.cast_one, one_mul, hφ1, mul_one, sizeDegLogWeight_one, add_zero]
    have h1 := mul_le_mul_of_nonneg_right q.2.2 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1 + 1))
    norm_num at h1 ⊢; exact h1
  | n + 2 =>
    have h1 : ((n + 2 : ℕ) : ℝ) * (q : ℝ) ≤ sizeDegWeight (n + 2, q) :=
      mul_le_mul_of_nonneg_left (density_le_one_sub_pow (by omega) q) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (hφ_nonneg (n + 2)))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n + 2)] :
        1 ≤ ((n + 2 : ℕ) : ℝ) + 1))
    unfold sizeDegLogWeight; linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- Integrability of `X * Q * φ(X) * log(X + 1)` from integrability of `sizeDegLogWeight * φ`
for a probability measure `μ`. -/
theorem integrable_size_mul_density_mul_slowGrowth_log
    {μ : Measure (ℕ × I)} [IsProbabilityMeasure μ] {φ : ℕ → ℝ}
    (hφ1 : φ 1 = 1) (hφ_nonneg : ∀ k, 0 ≤ φ k)
    (hint : Integrable (fun p ↦ sizeDegLogWeight p * φ p.1) μ) :
    Integrable (fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) * φ p.1 * Real.log ((p.1 : ℝ) + 1)) μ := by
  have hcont : Continuous (fun p : ℕ × I ↦
      (p.1 : ℝ) * (p.2 : ℝ) * φ p.1 * Real.log ((p.1 : ℝ) + 1)) :=
    (((continuous_of_discreteTopology.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_of_discreteTopology (f := φ)).comp continuous_fst)).mul
      continuous_log_fst_add_one
  refine ((integrable_const (Real.log 2)).add hint).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p.2.2.1)
    (hφ_nonneg p.1)) (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.1])))]
  exact size_mul_density_mul_slowGrowth_log_le hφ1 hφ_nonneg p

/-- Upper bound `E[X Q φ(X) log(X + 1)] ≤ log 2 + M` for a probability measure `μ` and slow-growth
function `φ` with `φ 1 = 1` and `φ ≥ 0`. -/
theorem integral_size_mul_density_mul_slowGrowth_log_le
    {μ : Measure (ℕ × I)} [IsProbabilityMeasure μ] {φ : ℕ → ℝ} {M : ℝ}
    (hφ1 : φ 1 = 1) (hφ_nonneg : ∀ k, 0 ≤ φ k)
    (hint : Integrable (fun p ↦ sizeDegLogWeight p * φ p.1) μ)
    (hbd : ∫ p, sizeDegLogWeight p * φ p.1 ∂μ ≤ M) :
    ∫ p, (p.1 : ℝ) * (p.2 : ℝ) * φ p.1 * Real.log ((p.1 : ℝ) + 1) ∂μ ≤ Real.log 2 + M := by
  have h1 := integral_mono (integrable_size_mul_density_mul_slowGrowth_log hφ1 hφ_nonneg hint)
    ((integrable_const (Real.log 2)).add hint)
    (size_mul_density_mul_slowGrowth_log_le hφ1 hφ_nonneg)
  change _ ≤ ∫ p, (Real.log 2 + sizeDegLogWeight p * φ p.1) ∂μ at h1
  rw [integral_add (integrable_const _) hint, integral_const, probReal_univ, one_smul] at h1
  linarith

/-- Moment bound `E[X^{a+1} Q^a] ≤ (n^a / (φ(n) log(n + 1))) * (log 2 + M)` for probability
measures supported on `X ≤ n`. -/
theorem integral_size_pow_mul_density_pow_le
    {μ : Measure (ℕ × I)} [IsProbabilityMeasure μ] {φ : ℕ → ℝ} {M : ℝ}
    {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a)
    (hφ1 : φ 1 = 1) (hφ_ge : ∀ k, 1 ≤ φ k)
    (hquot : ∀ ⦃j k : ℕ⦄, 1 ≤ j → j ≤ k →
      (j : ℝ) / (φ j * Real.log ((j : ℝ) + 1)) ≤
        (k : ℝ) / (φ k * Real.log ((k : ℝ) + 1)))
    (hint : Integrable (fun p ↦ sizeDegLogWeight p * φ p.1) μ)
    (hbd : ∫ p, sizeDegLogWeight p * φ p.1 ∂μ ≤ M)
    (hsupp : μ {p : ℕ × I | n < p.1} = 0) :
    ∫ p, ((p.1 : ℝ) ^ (a + 1)) * ((p.2 : ℝ) ^ a) ∂μ ≤
      ((n : ℝ) ^ a / (φ n * Real.log ((n : ℝ) + 1))) * (Real.log 2 + M) := by
  have hφ_nonneg : ∀ k, 0 ≤ φ k := fun k ↦ by linarith [hφ_ge k]
  have hlogn_pos : 0 < Real.log ((n : ℝ) + 1) := log_nat_add_one_pos hn
  have hφn_pos : 0 < φ n := by linarith [hφ_ge n]
  have hfac_nonneg : 0 ≤ (n : ℝ) ^ a / (φ n * Real.log ((n : ℝ) + 1)) := by positivity
  have hpw : ∀ᵐ p ∂μ,
      ((p.1 : ℝ) ^ (a + 1)) * ((p.2 : ℝ) ^ a) ≤
        ((n : ℝ) ^ a / (φ n * Real.log ((n : ℝ) + 1))) *
          ((p.1 : ℝ) * (p.2 : ℝ) * φ p.1 * Real.log ((p.1 : ℝ) + 1)) := by
    filter_upwards [ae_fst_le_of_measure_gt_zero hsupp] with p hp
    by_cases hp0 : p.1 = 0
    · simp only [hp0, Nat.cast_zero, zero_pow (Nat.succ_ne_zero a), zero_mul, mul_zero, le_rfl]
    · have hp1 : 1 ≤ p.1 := by omega
      have hlogp_pos : 0 < Real.log ((p.1 : ℝ) + 1) := log_nat_add_one_pos hp1
      have hφp_pos : 0 < φ p.1 := by linarith [hφ_ge p.1]
      have hden_pos : 0 < φ p.1 * Real.log ((p.1 : ℝ) + 1) := mul_pos hφp_pos hlogp_pos
      have hqpow : (p.2 : ℝ) ^ a ≤ (p.2 : ℝ) :=
        (pow_le_pow_of_le_one p.2.2.1 p.2.2.2 ha).trans_eq (pow_one _)
      have hxpow : (p.1 : ℝ) ^ (a - 1) ≤ (n : ℝ) ^ (a - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp) (a - 1)
      have hstep1 : (p.1 : ℝ) ^ (a + 1) =
          ((p.1 : ℝ) / (φ p.1 * Real.log ((p.1 : ℝ) + 1))) *
            ((p.1 : ℝ) ^ (a - 1) * ((p.1 : ℝ) * φ p.1 * Real.log ((p.1 : ℝ) + 1))) := by
        have hexp : (p.1 : ℝ) ^ (a + 1) = (p.1 : ℝ) * ((p.1 : ℝ) ^ (a - 1) * (p.1 : ℝ)) := by
          conv_lhs => rw [show a + 1 = 1 + ((a - 1) + 1) by omega, pow_add, pow_add, pow_one]
        rw [hexp]; field_simp [hden_pos.ne']
      have hn_pow : (n : ℝ) / (φ n * Real.log ((n : ℝ) + 1)) * (n : ℝ) ^ (a - 1) =
          (n : ℝ) ^ a / (φ n * Real.log ((n : ℝ) + 1)) := by
        have : (n : ℝ) * (n : ℝ) ^ (a - 1) = (n : ℝ) ^ a := by
          conv_rhs => rw [show a = 1 + (a - 1) by omega, pow_add, pow_one]
        rw [div_mul_eq_mul_div, this]
      have hstep2 : (p.1 : ℝ) ^ (a + 1) ≤
          ((n : ℝ) ^ a / (φ n * Real.log ((n : ℝ) + 1))) *
            ((p.1 : ℝ) * φ p.1 * Real.log ((p.1 : ℝ) + 1)) := by
        rw [hstep1, ← hn_pow]
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul (hquot hp1 hp) hxpow (by positivity) (by positivity))
          (by positivity : 0 ≤ (p.1 : ℝ) * φ p.1 * Real.log ((p.1 : ℝ) + 1))
        linarith
      linarith [mul_le_mul hstep2 hqpow (pow_nonneg p.2.2.1 a) (by positivity)]
  have hcont_lhs : Continuous (fun p : ℕ × I ↦ ((p.1 : ℝ) ^ (a + 1)) * ((p.2 : ℝ) ^ a)) :=
    ((continuous_of_discreteTopology.comp continuous_fst).pow (a + 1)).mul
      ((continuous_subtype_val.comp continuous_snd).pow a)
  have hint_rhs := (integrable_size_mul_density_mul_slowGrowth_log hφ1 hφ_nonneg hint).const_mul
    ((n : ℝ) ^ a / (φ n * Real.log ((n : ℝ) + 1)))
  have hint_lhs : Integrable (fun p : ℕ × I ↦ ((p.1 : ℝ) ^ (a + 1)) * ((p.2 : ℝ) ^ a)) μ := by
    refine hint_rhs.mono' hcont_lhs.aestronglyMeasurable ?_
    filter_upwards [hpw] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pow_nonneg p.2.2.1 a))]; exact hp
  have hint_le := integral_mono_ae hint_lhs hint_rhs hpw
  rw [integral_const_mul] at hint_le
  exact hint_le.trans (mul_le_mul_of_nonneg_left
    (integral_size_mul_density_mul_slowGrowth_log_le hφ1 hφ_nonneg hint hbd) hfac_nonneg)

/-- Under weak convergence, logarithmic-moment convergence, and almost-sure support `X ≤ n`,
`(log n / n) * E[X^2 (1 - (1 - Q)^{X - 1})] → 0`. -/
theorem tendsto_log_div_mul_integral_sq_weight
    {P_n : ℕ → ProbabilityMeasure (ℕ × I)} {P : ProbabilityMeasure (ℕ × I)}
    (hweak : Tendsto P_n atTop (𝓝 P))
    (hintP : Integrable sizeDegLogWeight (P : Measure (ℕ × I)))
    (hintPn : ∀ n, Integrable sizeDegLogWeight (P_n n : Measure (ℕ × I)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(P_n n : Measure (ℕ × I)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂(P : Measure (ℕ × I)))))
    (hsupp : ∀ n, (P_n n : Measure (ℕ × I)) {p : ℕ × I | n < p.1} = 0) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) *
      ∫ p, ((p.1 : ℝ) ^ 2) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(P_n n : Measure (ℕ × I)))
      atTop (𝓝 0) := by
  obtain ⟨φ, M, ⟨_, _⟩, ⟨_, hφ_ge⟩, hφ_top, hquot, hint_φ, ⟨hM_nonneg, hbd_φ⟩, _⟩ :=
    exists_slowGrowth_uniform_integrable hweak hintP hintPn hmom
  have hbound : ∀ n : ℕ, 2 ≤ n →
      0 ≤ (Real.log (n : ℝ) / (n : ℝ)) *
        ∫ p, ((p.1 : ℝ) ^ 2) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(P_n n : Measure (ℕ × I)) ∧
      (Real.log (n : ℝ) / (n : ℝ)) *
        ∫ p, ((p.1 : ℝ) ^ 2) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ∂(P_n n : Measure (ℕ × I)) ≤
        M / φ n := by
    intro n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hlogn_pos := log_nat_pos hn
    have hlogn1_pos := log_nat_add_one_pos hn1
    have hφn_pos : 0 < φ n := by linarith [hφ_ge n]
    have hpw : ∀ᵐ p ∂(P_n n : Measure (ℕ × I)),
        ((p.1 : ℝ) ^ 2) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ≤
          ((n : ℝ) / (φ n * Real.log ((n : ℝ) + 1))) * (sizeDegLogWeight p * φ p.1) := by
      filter_upwards [ae_fst_le_of_measure_gt_zero (hsupp n)] with p hp
      by_cases hp0 : p.1 = 0
      · simp [hp0, sizeDegLogWeight, sizeDegWeight]
      · have hp1 : 1 ≤ p.1 := by omega
        have hφp_ne : φ p.1 ≠ 0 := (by linarith [hφ_ge p.1] : 0 < φ p.1).ne'
        have hlogp_ne : Real.log ((p.1 : ℝ) + 1) ≠ 0 := (log_nat_add_one_pos hp1).ne'
        rw [show ((p.1 : ℝ) ^ 2) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) =
          ((p.1 : ℝ) / (φ p.1 * Real.log ((p.1 : ℝ) + 1))) * (sizeDegLogWeight p * φ p.1) by
            unfold sizeDegLogWeight sizeDegWeight; field_simp [hφp_ne, hlogp_ne]]
        exact mul_le_mul_of_nonneg_right (hquot hp1 hp)
          (mul_nonneg (sizeDegLogWeight_nonneg p) (by linarith [hφ_ge p.1]))
    have hint_rhs := (hint_φ n).const_mul ((n : ℝ) / (φ n * Real.log ((n : ℝ) + 1)))
    have hint_lhs : Integrable (fun p : ℕ × I ↦
        ((p.1 : ℝ) ^ 2) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) (P_n n : Measure (ℕ × I)) := by
      refine hint_rhs.mono'
        (((continuous_of_discreteTopology.comp continuous_fst).pow 2).mul
          continuous_one_sub_pow).aestronglyMeasurable ?_
      filter_upwards [hpw] with p hp
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (one_sub_pow_nonneg p.1 p.2))]; exact hp
    have hint_le : ∫ p, ((p.1 : ℝ) ^ 2) * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
        ∂(P_n n : Measure (ℕ × I)) ≤ ((n : ℝ) / (φ n * Real.log ((n : ℝ) + 1))) * M := by
      have h1 := integral_mono_ae hint_lhs hint_rhs hpw; rw [integral_const_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hbd_φ n) (by positivity))
    refine ⟨mul_nonneg (div_nonneg hlogn_pos.le hn_pos.le)
      (integral_nonneg fun p ↦ mul_nonneg (sq_nonneg _) (one_sub_pow_nonneg p.1 p.2)), ?_⟩
    have hm1 := mul_le_mul_of_nonneg_left hint_le (div_nonneg hlogn_pos.le hn_pos.le)
    have hm2 := mul_le_mul_of_nonneg_right
      ((div_le_one hlogn1_pos).2 (Real.log_le_log hn_pos (by linarith)))
      (div_nonneg hM_nonneg hφn_pos.le)
    linarith [show (Real.log (n : ℝ) / (n : ℝ)) *
        (((n : ℝ) / (φ n * Real.log ((n : ℝ) + 1))) * M) =
        (Real.log (n : ℝ) / Real.log ((n : ℝ) + 1)) * (M / φ n) by
      field_simp [hn_pos.ne', hφn_pos.ne', hlogn1_pos.ne']]
  exact squeeze_zero' (Filter.eventually_atTop.2 ⟨2, fun n hn ↦ (hbound n hn).1⟩)
    (Filter.eventually_atTop.2 ⟨2, fun n hn ↦ (hbound n hn).2⟩)
    (by simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := M)).mul (tendsto_inv_atTop_zero.comp hφ_top))

private lemma continuous_truncMap (n : ℕ) : Continuous (fun p : ℕ × I ↦ (min p.1 n, p.2)) :=
  ((continuous_of_discreteTopology (f := fun x : ℕ ↦ min x n)).comp continuous_fst).prodMk
    continuous_snd

/-- Truncating `X` to `min X n` can only decrease `E[sizeDegWeight]`. -/
theorem integral_sizeDegWeight_sub_trunc_nonneg {P : Measure (ℕ × I)}
    (hint : Integrable sizeDegLogWeight P) (n : ℕ) :
    0 ≤ ∫ p, sizeDegWeight p ∂P - ∫ p, sizeDegWeight (min p.1 n, p.2) ∂P := by
  have hw := integrable_sizeDegWeight_of_integrable_logWeight hint
  have hw_tr : Integrable (fun p : ℕ × I ↦ sizeDegWeight (min p.1 n, p.2)) P :=
    hw.mono' (continuous_sizeDegWeight.comp (continuous_truncMap n)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sizeDegWeight_nonneg _)]
        exact sizeDegWeight_mono_fst (min_le_left p.1 n) p.2)
  exact sub_nonneg.2 (integral_mono hw_tr hw fun p ↦ sizeDegWeight_mono_fst (min_le_left p.1 n) p.2)

/-- The truncation discrepancy of `sizeDegWeight` is `o(1 / log n)`. -/
theorem tendsto_log_mul_integral_sizeDegWeight_sub_trunc {P : Measure (ℕ × I)}
    (hint : Integrable sizeDegLogWeight P) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) *
      (∫ p, sizeDegWeight p ∂P - ∫ p, sizeDegWeight (min p.1 n, p.2) ∂P))
      atTop (𝓝 0) := by
  have hw := integrable_sizeDegWeight_of_integrable_logWeight hint
  have hbound : ∀ n : ℕ, 2 ≤ n →
      0 ≤ Real.log (n : ℝ) *
        (∫ p, sizeDegWeight p ∂P - ∫ p, sizeDegWeight (min p.1 n, p.2) ∂P) ∧
      Real.log (n : ℝ) *
        (∫ p, sizeDegWeight p ∂P - ∫ p, sizeDegWeight (min p.1 n, p.2) ∂P) ≤
        ∫ p, (if n ≤ p.1 then sizeDegLogWeight p else 0) ∂P := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogn_pos := log_nat_pos hn
    have hw_tr : Integrable (fun p : ℕ × I ↦ sizeDegWeight (min p.1 n, p.2)) P :=
      hw.mono' (continuous_sizeDegWeight.comp (continuous_truncMap n)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sizeDegWeight_nonneg _)]
          exact sizeDegWeight_mono_fst (min_le_left p.1 n) p.2)
    refine ⟨mul_nonneg hlogn_pos.le (integral_sizeDegWeight_sub_trunc_nonneg hint n), ?_⟩
    rw [← integral_sub hw hw_tr, ← integral_const_mul]
    refine integral_mono ((hw.sub hw_tr).const_mul _)
      (integrable_ite_fst_sizeDegLogWeight hint (fun x ↦ n ≤ x)) fun p ↦ ?_
    by_cases h : n ≤ p.1
    · rw [ite_eq_left_iff.2 (fun h' ↦ (h' h).elim)]
      have hnp : (n : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast h
      have h1 := mul_le_mul_of_nonneg_left
        (sub_le_self (sizeDegWeight p) (sizeDegWeight_nonneg (min p.1 n, p.2))) hlogn_pos.le
      have h2 := mul_le_mul_of_nonneg_right
        (Real.log_le_log hn_pos (by linarith : (n : ℝ) ≤ (p.1 : ℝ) + 1)) (sizeDegWeight_nonneg p)
      unfold sizeDegLogWeight; linarith
    · rw [ite_eq_right_iff.2 (fun h' ↦ (h h').elim), min_eq_left (by omega), sub_self, mul_zero]
  exact squeeze_zero' (Filter.eventually_atTop.2 ⟨2, fun n hn ↦ (hbound n hn).1⟩)
    (Filter.eventually_atTop.2 ⟨2, fun n hn ↦ (hbound n hn).2⟩)
    (tendsto_tail_sizeDegLogWeight_single hint)

private lemma eventually_log_cut_lower {β δ : ℝ} (hβ1 : β < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ((1 - β) / 2) * Real.log (n : ℝ) ≤
        Real.log (δ * ((n : ℝ) ^ (1 - β) / Real.log (n : ℝ))) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((1 - β) / 2)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (half_pos (sub_pos.2 hβ1))).tendsto_div_nhds_zero
  have h2 : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ ((1 - β) / 2) ≤ δ :=
    ((tendsto_order.1 h1).2 δ hδ).mono fun _ hx ↦ hx.le
  filter_upwards [(tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ))).and
    (tendsto_natCast_atTop_atTop.eventually h2)] with n ⟨hn2, hle⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hpow_pos : 0 < (n : ℝ) ^ ((1 - β) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hmul : (n : ℝ) ^ ((1 - β) / 2) * (n : ℝ) ^ ((1 - β) / 2) = (n : ℝ) ^ (1 - β) := by
    rw [← Real.rpow_add hn_pos]; ring_nf
  rw [div_le_iff₀ hpow_pos] at hle
  have hge : (n : ℝ) ^ ((1 - β) / 2) ≤ δ * ((n : ℝ) ^ (1 - β) / Real.log (n : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hlog_pos]
    linarith [mul_le_mul_of_nonneg_left hle hpow_pos.le,
      show (n : ℝ) ^ ((1 - β) / 2) * (δ * (n : ℝ) ^ ((1 - β) / 2)) = δ * (n : ℝ) ^ (1 - β) by
        rw [← hmul]; ring]
  exact (Real.log_rpow hn_pos ((1 - β) / 2)).symm.le.trans (Real.log_le_log hpow_pos hge)

private lemma cutRemainderR2_pw_bound {n k T : ℕ} {β δ : ℝ}
    (hn2 : 2 ≤ n) (hk1 : 1 ≤ k) (hkβ : (k : ℝ) ≤ (n : ℝ) ^ β)
    (hβ1 : β < 1) (hδ : 0 < δ)
    (hN₁ : ((max T 2 : ℕ) : ℝ) ≤ δ * ((n : ℝ) ^ (1 - β) / Real.log (n : ℝ)))
    (hN₂ : ((1 - β) / 2) * Real.log (n : ℝ) ≤
      Real.log (δ * ((n : ℝ) ^ (1 - β) / Real.log (n : ℝ))))
    (p : ℕ × I) :
    cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ≤
      (δ / 2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) * sizeDegWeight p +
      (((k : ℝ) / (n : ℝ)) * (2 / ((1 - β) * Real.log (n : ℝ)))) *
        (if T ≤ p.1 then sizeDegLogWeight p else 0) := by
  have h1mβ : 0 < 1 - β := sub_pos.2 hβ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlogn_pos := log_nat_pos hn2
  let t₀ : ℝ := δ * ((n : ℝ) ^ (1 - β) / Real.log (n : ℝ))
  let t_cut : ℝ := δ * (n : ℝ) / ((k : ℝ) * Real.log (n : ℝ))
  have ht₀_ge_T : (T : ℝ) ≤ t₀ :=
    (by exact_mod_cast le_max_left T 2 : (T : ℝ) ≤ (max T 2 : ℕ)).trans hN₁
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2)
    ((by exact_mod_cast le_max_right T 2 : (2 : ℝ) ≤ (max T 2 : ℕ)).trans hN₁)
  have ht₀_le_tcut : t₀ ≤ t_cut := by
    have hk_le : (n : ℝ) ^ (1 - β) * (k : ℝ) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hkβ (Real.rpow_nonneg hn_pos.le _)).trans_eq
        (by rw [← Real.rpow_add hn_pos]; simp)
    have hdiv : (n : ℝ) ^ (1 - β) / Real.log (n : ℝ) ≤ (n : ℝ) / ((k : ℝ) * Real.log (n : ℝ)) := by
      rw [div_le_div_iff₀ hlogn_pos (mul_pos hk_pos hlogn_pos)]
      linarith [mul_le_mul_of_nonneg_right hk_le hlogn_pos.le]
    exact (mul_le_mul_of_nonneg_left hdiv hδ.le).trans_eq (by dsimp only [t_cut]; ring)
  have hh_nn := one_sub_pow_nonneg p.1 p.2
  have hp1_nn : 0 ≤ (δ / 2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) * sizeDegWeight p :=
    mul_nonneg (by positivity) (sizeDegWeight_nonneg p)
  have hp2_nn : 0 ≤ (((k : ℝ) / (n : ℝ)) * (2 / ((1 - β) * Real.log (n : ℝ)))) *
      (if T ≤ p.1 then sizeDegLogWeight p else 0) :=
    mul_nonneg (by positivity) (ite_nonneg_of_nonneg (sizeDegLogWeight_nonneg p))
  by_cases hsmall : (p.1 : ℝ) ≤ t_cut
  · have hkx : ((k : ℝ) / (n : ℝ)) * (p.1 : ℝ) ≤ δ / Real.log (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans_eq
        (by dsimp only [t_cut]; field_simp [hn_pos.ne', hk_pos.ne', hlogn_pos.ne'])
    have hr2 : cutRemainderR2 n k p.1 ≤
        (δ / 2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) * (p.1 : ℝ) := by
      have hsq := cutRemainderR2_le_sq_div_two n k p.1
      have hmul_kx := mul_le_mul_of_nonneg_right hkx
        (by positivity : 0 ≤ ((k : ℝ) / (n : ℝ)) * (p.1 : ℝ))
      linarith [show (((k : ℝ) / (n : ℝ)) * (p.1 : ℝ)) ^ 2 / 2 =
          (((k : ℝ) / (n : ℝ)) * (p.1 : ℝ)) * (((k : ℝ) / (n : ℝ)) * (p.1 : ℝ)) / 2 by ring,
        show (δ / Real.log (n : ℝ)) * (((k : ℝ) / (n : ℝ)) * (p.1 : ℝ)) / 2 =
          (δ / 2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) * (p.1 : ℝ) by ring]
    have hmul : cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ≤
        (δ / 2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) * sizeDegWeight p := by
      unfold sizeDegWeight; linarith [mul_le_mul_of_nonneg_right hr2 hh_nn]
    linarith
  · have hp_gt_t0 : t₀ < (p.1 : ℝ) := lt_of_le_of_lt ht₀_le_tcut (lt_of_not_ge hsmall)
    have hp_ge_T : T ≤ p.1 := by exact_mod_cast ht₀_ge_T.trans hp_gt_t0.le
    have hlog_ge := hN₂.trans (Real.log_le_log ht₀_pos (by linarith : t₀ ≤ (p.1 : ℝ) + 1))
    have hlog_div : (1 : ℝ) ≤ (2 / ((1 - β) * Real.log (n : ℝ))) * Real.log ((p.1 : ℝ) + 1) := by
      rw [div_mul_eq_mul_div, one_le_div (mul_pos h1mβ hlogn_pos)]; linarith
    have hlin : cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1)) ≤
        ((k : ℝ) / (n : ℝ)) * sizeDegWeight p := by
      unfold sizeDegWeight
      linarith [mul_le_mul_of_nonneg_right (cutRemainderR2_le_linear n k p.1) hh_nn]
    have htail_bd : ((k : ℝ) / (n : ℝ)) * sizeDegWeight p ≤
        (((k : ℝ) / (n : ℝ)) * (2 / ((1 - β) * Real.log (n : ℝ)))) *
          (if T ≤ p.1 then sizeDegLogWeight p else 0) := by
      rw [ite_eq_left_iff.2 (fun h' ↦ (h' hp_ge_T).elim)]; unfold sizeDegLogWeight
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog_div (sizeDegWeight_nonneg p))
        (by positivity : 0 ≤ (k : ℝ) / (n : ℝ))
      linarith [show ((k : ℝ) / (n : ℝ)) *
          (sizeDegWeight p * ((2 / ((1 - β) * Real.log (n : ℝ))) * Real.log ((p.1 : ℝ) + 1))) =
          (((k : ℝ) / (n : ℝ)) * (2 / ((1 - β) * Real.log (n : ℝ)))) *
            (sizeDegWeight p * Real.log ((p.1 : ℝ) + 1)) by ring]
    linarith

/-- Uniform bound on `E[cutRemainderR2 n k X * (1 - (1 - Q)^{X - 1})]` for `1 ≤ k ≤ n ^ β`
with `0 < β < 1`. -/
theorem exists_integral_cutRemainderR2_mul_weight_le
    {P_n : ℕ → ProbabilityMeasure (ℕ × I)} {P : ProbabilityMeasure (ℕ × I)}
    (hweak : Tendsto P_n atTop (𝓝 P))
    (hintP : Integrable sizeDegLogWeight (P : Measure (ℕ × I)))
    (hintPn : ∀ n, Integrable sizeDegLogWeight (P_n n : Measure (ℕ × I)))
    (hmom : Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(P_n n : Measure (ℕ × I)))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂(P : Measure (ℕ × I)))))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (n : ℝ) ^ β →
      ∫ p, cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))
          ∂(P_n n : Measure (ℕ × I)) ≤
        ε * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) := by
  obtain ⟨K₀, hK₀_ge, hK₀⟩ := exists_uniform_upper_bound
    (tendsto_kappa_of_tendsto_probabilityMeasure_and_logMoment hweak hintP hintPn hmom) 1
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one hK₀_ge
  let δ : ℝ := ε / K₀
  have hδ : 0 < δ := div_pos hε hK₀_pos
  have h1mβ : 0 < 1 - β := sub_pos.2 hβ1
  obtain ⟨T, hT⟩ := tendsto_tail_sizeDegLogWeight_uniform hweak hintP hintPn hmom
    ((1 - β) * ε / 4) (by positivity)
  have ht_lim : Tendsto (fun n : ℕ ↦ δ * ((n : ℝ) ^ (1 - β) / Real.log (n : ℝ))) atTop atTop := by
    have h0 := (isLittleO_log_rpow_atTop h1mβ).tendsto_div_nhds_zero
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / x ^ (1 - β) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _)
    have hinv : Tendsto (fun x : ℝ ↦ x ^ (1 - β) / Real.log x) atTop atTop :=
      (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)).congr'
        (Filter.eventually_atTop.2 ⟨2, fun x _ ↦ by simp [inv_div]⟩)
    exact (Tendsto.const_mul_atTop hδ hinv).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (ht_lim.eventually_ge_atTop ((max T 2 : ℕ) : ℝ))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (eventually_log_cut_lower hβ1 hδ)
  refine ⟨max (max N₁ N₂) 2, fun n hn k hk1 hkβ ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right _ 2).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := log_nat_pos hn2
  have hpw := cutRemainderR2_pw_bound hn2 hk1 hkβ hβ1 hδ
    (hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ 2).trans hn)))
    (hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ 2).trans hn)))
  have hint_part1 : Integrable (fun p : ℕ × I ↦
      (δ / 2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) * sizeDegWeight p)
      (P_n n : Measure (ℕ × I)) :=
    (integrable_sizeDegWeight_of_integrable_logWeight (hintPn n)).const_mul _
  have hint_part2 : Integrable (fun p : ℕ × I ↦
      (((k : ℝ) / (n : ℝ)) * (2 / ((1 - β) * Real.log (n : ℝ)))) *
        (if T ≤ p.1 then sizeDegLogWeight p else 0)) (P_n n : Measure (ℕ × I)) :=
    (integrable_ite_fst_sizeDegLogWeight (hintPn n) (fun x ↦ T ≤ x)).const_mul _
  have hint_lhs : Integrable (fun p : ℕ × I ↦
      cutRemainderR2 n k p.1 * (1 - (1 - (p.2 : ℝ)) ^ (p.1 - 1))) (P_n n : Measure (ℕ × I)) :=
    (hint_part1.add hint_part2).mono'
      (((continuous_of_discreteTopology (f := cutRemainderR2 n k)).comp continuous_fst).mul
        continuous_one_sub_pow).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (cutRemainderR2_nonneg n k p.1)
          (one_sub_pow_nonneg p.1 p.2))]; exact hpw p)
  have h1 := integral_mono hint_lhs (hint_part1.add hint_part2) hpw
  change _ ≤ ∫ p, ((δ / 2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) * sizeDegWeight p +
      (((k : ℝ) / (n : ℝ)) * (2 / ((1 - β) * Real.log (n : ℝ)))) *
        (if T ≤ p.1 then sizeDegLogWeight p else 0)) ∂(P_n n : Measure (ℕ × I)) at h1
  rw [integral_add hint_part1 hint_part2, integral_const_mul, integral_const_mul] at h1
  have hterm1 : (δ / 2 * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))) *
      ∫ p, sizeDegWeight p ∂(P_n n : Measure (ℕ × I)) ≤
      (ε / 2) * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) :=
    (mul_le_mul_of_nonneg_left (hK₀ n) (by positivity)).trans_eq
      (by dsimp only [δ]; field_simp [hK₀_pos.ne'])
  have hterm2 : (((k : ℝ) / (n : ℝ)) * (2 / ((1 - β) * Real.log (n : ℝ)))) *
      ∫ p, (if T ≤ p.1 then sizeDegLogWeight p else 0) ∂(P_n n : Measure (ℕ × I)) ≤
      (ε / 2) * ((k : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) :=
    (mul_le_mul_of_nonneg_left (hT T le_rfl n).le (by positivity)).trans_eq
      (by field_simp [h1mβ.ne', hn_pos.ne', hlogn_pos.ne']; ring)
  linarith

/-! ### Truncation bridge for i.i.d. distributions -/

/-- The truncated pushforward of a probability measure is a probability measure. -/
instance isProbabilityMeasure_truncMeasure (n : ℕ) (P : Measure (ℕ × I))
    [IsProbabilityMeasure P] : IsProbabilityMeasure (truncMeasure n P) := by
  refine ⟨?_⟩; unfold truncMeasure
  rw [Measure.map_apply (continuous_truncMap n).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Under `truncMeasure n P`, the community size is almost surely at most `n`. -/
theorem truncMeasure_ae_le (n : ℕ) (P : Measure (ℕ × I)) :
    (truncMeasure n P) {p : ℕ × I | n < p.1} = 0 := by
  unfold truncMeasure
  have hmeas : MeasurableSet {p : ℕ × I | n < p.1} :=
    (isOpen_discrete {x : ℕ | n < x}).measurableSet.preimage measurable_fst
  rw [Measure.map_apply (continuous_truncMap n).measurable hmeas,
    show (fun p : ℕ × I ↦ (min p.1 n, p.2)) ⁻¹' {p : ℕ × I | n < p.1} = ∅ by ext; simp,
    measure_empty]

/-- Integrability of `sizeDegLogWeight` is preserved by truncation. -/
theorem integrable_sizeDegLogWeight_truncMeasure (n : ℕ) {P : Measure (ℕ × I)}
    (hint : Integrable sizeDegLogWeight P) :
    Integrable sizeDegLogWeight (truncMeasure n P) := by
  unfold truncMeasure
  rw [integrable_map_measure continuous_sizeDegLogWeight.aestronglyMeasurable
    (continuous_truncMap n).measurable.aemeasurable]
  refine hint.mono' (continuous_sizeDegLogWeight.comp (continuous_truncMap n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Real.norm_of_nonneg (sizeDegLogWeight_nonneg _)]
  exact sizeDegLogWeight_mono_fst (min_le_left p.1 n) p.2

/-- The truncated probability measures `(truncMeasure n P).toProbabilityMeasure` converge weakly
to `P.toProbabilityMeasure`. -/
theorem tendsto_truncMeasure (P : Measure (ℕ × I)) [IsProbabilityMeasure P] :
    Tendsto (fun n ↦ (truncMeasure n P).toProbabilityMeasure) atTop (𝓝 P.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have heq : ∀ n, ∫ p, f p ∂((truncMeasure n P).toProbabilityMeasure : Measure (ℕ × I)) =
      ∫ p, f (min p.1 n, p.2) ∂P := fun n ↦ by
    change ∫ p, f p ∂(truncMeasure n P) = _; unfold truncMeasure
    exact integral_map (continuous_truncMap n).measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [heq]; change Tendsto (fun n ↦ ∫ p, f (min p.1 n, p.2) ∂P) atTop (𝓝 (∫ p, f p ∂P))
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.comp (continuous_truncMap n)).aestronglyMeasurable) (integrable_const _)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
    (Filter.Eventually.of_forall fun p ↦
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨p.1, fun n hn ↦ by
        dsimp only; rw [min_eq_left hn]⟩))

/-- The logarithmic degree moments of the truncated measures converge to the logarithmic degree
moment of `P`. -/
theorem tendsto_integral_sizeDegLogWeight_truncMeasure {P : Measure (ℕ × I)}
    (hint : Integrable sizeDegLogWeight P) :
    Tendsto (fun n ↦ ∫ p, sizeDegLogWeight p ∂(truncMeasure n P))
      atTop (𝓝 (∫ p, sizeDegLogWeight p ∂P)) := by
  have heq : ∀ n, ∫ p, sizeDegLogWeight p ∂(truncMeasure n P) =
      ∫ p, sizeDegLogWeight (min p.1 n, p.2) ∂P := fun n ↦ by
    unfold truncMeasure
    exact integral_map (continuous_truncMap n).measurable.aemeasurable
      continuous_sizeDegLogWeight.aestronglyMeasurable
  simp_rw [heq]
  exact tendsto_integral_of_dominated_convergence sizeDegLogWeight
    (fun n ↦ (continuous_sizeDegLogWeight.comp (continuous_truncMap n)).aestronglyMeasurable) hint
    (fun n ↦ Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sizeDegLogWeight_nonneg _)]
      exact sizeDegLogWeight_mono_fst (min_le_left p.1 n) p.2)
    (Filter.Eventually.of_forall fun p ↦
      tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨p.1, fun n hn ↦ by
        dsimp only; rw [min_eq_left hn]⟩))

end Papers.arxiv_2311_09317

end
