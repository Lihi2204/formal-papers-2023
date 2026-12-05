module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2307_05287.LimitPoints

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kurdyka–Łojasiewicz Convergence and Finite-Length Property (Theorem 4.1)

Formalization of the Kurdyka–Łojasiewicz finite-length analysis (Theorem 4.1)
from Section 4 of Chenzheng Guo, Jing Zhao, and Qiao-Li Dong, *"A stochastic two-step inertial
Bregman proximal alternating linearized minimization algorithm for nonconvex and nonsmooth
problems"* (`arXiv:2307.05287v1`), under standard Lean axioms:

- **Constants**: `convK1`, `convK2`, `convK3` matching `(3.16)`–`(3.27)`.
- **Telescoping engine**: shifted KŁ descent (`kl_telescoping_case2`) and stationary-regime
  summary (`stationary_case_summary`) shared with `ConvergenceRates.lean` (Theorem 4.2).
- **Theorem 4.1**: finite-length property in expectation (`L¹` and `L²`), the
  repaired finite-horizon bound `(3.16)` with desingularizing profile `φ`, and almost sure plus
  `L¹` convergence to a strongly measurable critical point (`theorem41_finite_length`).
- **Finite-space corollary**: unconditional finite-length convergence on finite probability spaces
  (`theorem41_finite_length_of_fintype`).
-/

public section

open Filter InnerProductSpace MeasureTheory Optimization Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 1. Convergence Constants `(3.16)`–`(3.27)` -/

section Constants

/-- Constant `K₁ = p + 2 √(s V_Υ) / ρ` in `(3.16)` and `(3.19)`. -/
noncomputable def convK1 (p : ℝ) (s : ℕ) (V_Υ ρ : ℝ) : ℝ :=
  p + 2 * Real.sqrt ((s : ℝ) * V_Υ) / ρ

theorem convK1_def (p : ℝ) (s : ℕ) (V_Υ ρ : ℝ) :
    convK1 p s V_Υ ρ = p + 2 * Real.sqrt ((s : ℝ) * V_Υ) / ρ := by rfl

/-- Constant `K₂ = min (min κ ε) Z` in `(3.16)` and `(3.23)`. -/
noncomputable def convK2 (κ ε Z : ℝ) : ℝ :=
  min (min κ ε) Z

theorem convK2_def (κ ε Z : ℝ) : convK2 κ ε Z = min (min κ ε) Z := by rfl

/-- Constant `K₃ = 4 K₁ / K₂` in `(3.16)` and `(3.302)`. -/
noncomputable def convK3 (p : ℝ) (s : ℕ) (V_Υ ρ κ ε Z : ℝ) : ℝ :=
  4 * convK1 p s V_Υ ρ / convK2 κ ε Z

theorem convK3_def (p : ℝ) (s : ℕ) (V_Υ ρ κ ε Z : ℝ) :
    convK3 p s V_Υ ρ κ ε Z = 4 * convK1 p s V_Υ ρ / convK2 κ ε Z := by rfl

theorem convK1_pos {p : ℝ} {s : ℕ} {V_Υ ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) :
    0 < convK1 p s V_Υ ρ := by rw [convK1_def]; positivity

theorem convK2_pos {κ ε Z : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hZ : 0 < Z) :
    0 < convK2 κ ε Z := by rw [convK2_def]; exact lt_min (lt_min hκ hε) hZ

theorem convK3_pos {p : ℝ} {s : ℕ} {V_Υ ρ κ ε Z : ℝ} (hp : 0 < p) (hρ : 0 < ρ)
    (hκ : 0 < κ) (hε : 0 < ε) (hZ : 0 < Z) : 0 < convK3 p s V_Υ ρ κ ε Z := by
  rw [convK3_def]; exact div_pos (mul_pos (by norm_num) (convK1_pos hp hρ)) (convK2_pos hκ hε hZ)

end Constants

/-! ### 2. Internal Analytic, Recurrence, and Probabilistic Helpers -/

section Helpers

variable {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}

/-- One-step history-padded iterate difference `z_j - z_{j-1}`. -/
abbrev hDiff {E : Type*} [Sub E] (z : ℕ → Ω → E) (j : ℤ) (ω : Ω) : E :=
  histAt (fun m ↦ z m ω) j - histAt (fun m ↦ z m ω) (j - 1)

/-- Root-mean-square step difference `√(𝔼 ‖z_j - z_{j-1}‖²)` with history padding at `j ≤ 0`. -/
noncomputable abbrev deltaSeq (μ : Measure Ω) (z : ℕ → Ω → E) (j : ℤ) : ℝ :=
  Real.sqrt (∫ ω, ‖hDiff z j ω‖ ^ 2 ∂μ)

/-- Four-step window sum `Δ_{k+1} + Δ_k + Δ_{k-1} + Δ_{k-2}` of RMS iterate differences. -/
noncomputable abbrev d4Seq (μ : Measure Ω) (z : ℕ → Ω → E) (k : ℕ) : ℝ :=
  deltaSeq μ z ((k : ℤ) + 1) + deltaSeq μ z (k : ℤ) +
    deltaSeq μ z ((k : ℤ) - 1) + deltaSeq μ z ((k : ℤ) - 2)

/-- Root-mean-square variance-reduction auxiliary quantity `u_k = √(𝔼 Υ_k)`. -/
noncomputable abbrev uSeq (μ : Measure Ω) (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (∫ ω, vUpsilon s v k ω ∂μ)

private lemma int_add {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
private lemma int_sub {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg
private lemma int_hDiff_comp {μ : Measure Ω} {z : ℕ → Ω → E} (φ : ℝ → ℝ) (hφ0 : φ 0 = 0)
    (hint : ∀ m, Integrable (fun ω ↦ φ ‖z (m + 1) ω - z m ω‖) μ) (j : ℤ) :
    Integrable (fun ω ↦ φ ‖hDiff z j ω‖) μ := by
  by_cases hj : j ≤ 0
  · convert integrable_zero Ω ℝ μ using 1; ext ω; simp only [hDiff, Pi.zero_apply,
      histAt_of_nonpos _ hj, histAt_of_nonpos _ (by omega : j - 1 ≤ 0), sub_self, norm_zero, hφ0]
  · set m := (j - 1).toNat; convert hint m using 1; ext ω; simp only [hDiff]
    rw [show j - 1 = (m : ℤ) by omega, show j = ((m + 1 : ℕ) : ℤ) by omega,
      histAt_natCast, histAt_natCast]
private lemma integral_le_sqrt_integral_sq {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  set t := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, ((f ω) ^ 2 - 2 * t * f ω + t ^ 2) ∂μ := integral_nonneg fun ω ↦ by
    rw [show (f ω) ^ 2 - 2 * t * f ω + t ^ 2 = (f ω - t) ^ 2 by ring]; exact sq_nonneg _
  rw [integral_add (int_sub hf2 (hf.const_mul (2 * t))) (integrable_const (t ^ 2)),
    integral_sub hf2 (hf.const_mul (2 * t)), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hnn
  exact (le_abs_self t).trans
    ((Real.sqrt_sq_eq_abs t).symm.le.trans (Real.sqrt_le_sqrt (by linarith)))
private lemma sqrt_one_sub_le {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1) : Real.sqrt (1 - ρ) ≤ 1 - ρ / 2 := by
  rw [Real.sqrt_le_left (by linarith [hρ.2])]; nlinarith [sq_nonneg ρ]
private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
private lemma sqrt_add4_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a + b + c + d) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c + Real.sqrt d := by
  linarith [sqrt_add_le_add_sqrt (add_nonneg (add_nonneg ha hb) hc) hd,
    sqrt_add_le_add_sqrt (add_nonneg ha hb) hc, sqrt_add_le_add_sqrt ha hb]
private lemma add4_sq_le_four_mul {a b c d : ℝ} :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
private lemma sq_sum4_le_sq_add {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 := by
  nlinarith [mul_nonneg ha hb, mul_nonneg ha hc, mul_nonneg ha hd,
    mul_nonneg hb hc, mul_nonneg hb hd, mul_nonneg hc hd]
private lemma lin4_le {a₁ a₂ a₃ a₄ B x₁ x₂ x₃ x₄ : ℝ} (h1 : a₁ ≤ B) (h2 : a₂ ≤ B) (h3 : a₃ ≤ B)
    (h4 : a₄ ≤ B) (hx1 : 0 ≤ x₁) (hx2 : 0 ≤ x₂) (hx3 : 0 ≤ x₃) (hx4 : 0 ≤ x₄) :
    a₁ * x₁ + a₂ * x₂ + a₃ * x₃ + a₄ * x₄ ≤ B * (x₁ + x₂ + x₃ + x₄) := by nlinarith
private lemma mul_sum4_le {A a₁ a₂ a₃ a₄ x₁ x₂ x₃ x₄ : ℝ} (h1 : A ≤ a₁) (h2 : A ≤ a₂)
    (h3 : A ≤ a₃) (h4 : A ≤ a₄) (hx1 : 0 ≤ x₁) (hx2 : 0 ≤ x₂) (hx3 : 0 ≤ x₃) (hx4 : 0 ≤ x₄) :
    A * (x₁ + x₂ + x₃ + x₄) ≤ a₁ * x₁ + a₂ * x₂ + a₃ * x₃ + a₄ * x₄ := by nlinarith
private lemma deltaSeq_succ_eq (μ : Measure Ω) (z : ℕ → Ω → E) (k : ℕ) :
    deltaSeq μ z ((k : ℤ) + 1) = Real.sqrt (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) := by
  dsimp only [deltaSeq]; congr 1; apply integral_congr_ae; refine ae_of_all _ fun ω ↦ ?_
  simp only [hDiff, add_sub_cancel_right]
  rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega, histAt_natCast, histAt_natCast]
private lemma deltaSeq_sq_eq (μ : Measure Ω) (z : ℕ → Ω → E) (j : ℤ) :
    (deltaSeq μ z j) ^ 2 = ∫ ω, ‖hDiff z j ω‖ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
private lemma deltaSeq_nonneg (μ : Measure Ω) (z : ℕ → Ω → E) (j : ℤ) : 0 ≤ deltaSeq μ z j :=
  Real.sqrt_nonneg _
/-- Nonnegativity of `d4Seq`. -/
theorem d4Seq_nonneg (μ : Measure Ω) (z : ℕ → Ω → E) (k : ℕ) : 0 ≤ d4Seq μ z k :=
  add_nonneg (add_nonneg (add_nonneg (deltaSeq_nonneg ..) (deltaSeq_nonneg ..))
    (deltaSeq_nonneg ..)) (deltaSeq_nonneg ..)

/-- Nonnegativity of `uSeq`. -/
theorem uSeq_nonneg (μ : Measure Ω) (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) :
    0 ≤ uSeq μ s v k := Real.sqrt_nonneg _
private lemma uSeq_sq_eq (μ : Measure Ω) (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (k : ℕ) :
    (uSeq μ s v k) ^ 2 = ∫ ω, vUpsilon s v k ω ∂μ :=
  Real.sq_sqrt (integral_nonneg fun ω ↦ vUpsilon_nonneg s v k ω)
private lemma uSeq_zero_of_s_eq_zero (μ : Measure Ω) (v : ℕ → Fin 0 → Ω → ℝ) (k : ℕ) :
    uSeq μ 0 v k = 0 := by simp [uSeq, vUpsilon_def]
private lemma sum_Icc_sub_succ {f : ℕ → ℝ} {m i : ℕ} (hmi : m ≤ i) :
    ∑ k ∈ Finset.Icc m i, (f k - f (k + 1)) = f m - f (i + 1) := by
  induction i, hmi using Nat.le_induction with
  | base => simp | succ i _ ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring
private lemma sum_Icc_pred_sub {f : ℕ → ℝ} {m i : ℕ} (hmi : m ≤ i) :
    ∑ k ∈ Finset.Icc m i, (f (k - 1) - f k) = f (m - 1) - f i := by
  induction i, hmi using Nat.le_induction with
  | base => simp
  | succ i _ ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring
private lemma sum_Icc_shift_pred {f : ℕ → ℝ} {m i : ℕ} (hmi : m ≤ i) :
    ∑ k ∈ Finset.Icc m i, f (k - 1) = f (m - 1) + (∑ k ∈ Finset.Icc m i, f k) - f i := by
  induction i, hmi using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih,
      Nat.add_sub_cancel]; ring
private lemma sum_range_shift_eq_Icc (f : ℕ → ℝ) (m N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.range N, f (m + k) = ∑ k ∈ Finset.Icc m (m + N - 1), f k :=
  Finset.sum_nbij (m + ·) (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun j hj ↦ ⟨j - m, by rw [Finset.mem_coe, Finset.mem_Icc] at hj
                           rw [Finset.mem_coe, Finset.mem_range]; omega,
      by rw [Finset.mem_coe, Finset.mem_Icc] at hj; dsimp only; omega⟩) (fun _ _ ↦ rfl)
/-- The tail sum `∑' k, f (m + k)` of a summable real sequence converges to `0`. -/
theorem tendsto_tsum_tail_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun m ↦ ∑' k, f (m + k)) atTop (𝓝 0) := by
  have heq : (fun m : ℕ ↦ ∑' k, f (m + k)) = fun m ↦ (∑' k, f k) - ∑ k ∈ Finset.range m, f k :=
    funext fun m ↦ by
      have h := hf.sum_add_tsum_nat_add m
      have hts : ∑' k, f (k + m) = ∑' k, f (m + k) := tsum_congr fun k ↦ by simp only [add_comm k m]
      linarith
  rw [heq]
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k, f k)).sub hf.hasSum.tendsto_sum_nat
private lemma rpow_le_of_one_le_deriv_mul {r ϑ a C : ℝ} (hr : 0 < r) (hϑ : ϑ < 1)
    (h : 1 ≤ deriv (TauCeti.lojasiewiczProfile a ϑ) r * C) : r ^ ϑ ≤ a * C := by
  rw [TauCeti.deriv_lojasiewiczProfile hϑ hr, Real.rpow_neg hr.le] at h
  have hrϑ : 0 < r ^ ϑ := Real.rpow_pos_of_pos hr ϑ
  have := mul_le_mul_of_nonneg_left h hrϑ.le
  have hc : r ^ ϑ * (a * (r ^ ϑ)⁻¹ * C) = a * C := by field_simp [hrϑ.ne']
  linarith

end Helpers

/-! ### 3. Step-Wise Inequalities, Shifted KŁ Descent, and Theorem 4.1 -/

section ConvergenceMain

variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule}
  {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {L : ℝ} {z : ℕ → Ω → BlockSpace Ex Ey} {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey}
  {s : ℕ} {v : ℕ → Fin s → Ω → ℝ} {V₁ V₂ V_Υ ρ ε : ℝ}

private lemma integral_hDiff_norm_le_delta
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) (j : ℤ) :
    ∫ ω, ‖hDiff z j ω‖ ∂μ ≤ deltaSeq μ z j :=
  integral_le_sqrt_integral_sq (int_hDiff_comp (fun x ↦ x) rfl hvr.integrable_diff j)
    (int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq j)
private lemma integral_diff_norm_le_delta
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) (k : ℕ) :
    ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ ≤ deltaSeq μ z ((k : ℤ) + 1) := by
  rw [deltaSeq_succ_eq]
  exact integral_le_sqrt_integral_sq (hvr.integrable_diff k) (hvr.integrable_diff_sq k)
private lemma integral_vGamma_le
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) (k : ℕ) :
    ∫ ω, vGamma s v k ω ∂μ ≤ Real.sqrt s * uSeq μ s v k := by
  have hv2 : Integrable (fun ω ↦ (vGamma s v k ω) ^ 2) μ :=
    ((hvr.integrable_vUpsilon k).const_mul (s : ℝ)).mono'
      ((continuous_pow 2).comp_stronglyMeasurable
        ((hvr.adapted_vGamma k).mono (ℱ.le k))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact vGamma_sq_le s v k ω)
  calc ∫ ω, vGamma s v k ω ∂μ
      ≤ Real.sqrt (∫ ω, (vGamma s v k ω) ^ 2 ∂μ) :=
        integral_le_sqrt_integral_sq (hvr.integrable_vGamma k) hv2
    _ ≤ Real.sqrt (∫ ω, (s : ℝ) * vUpsilon s v k ω ∂μ) :=
        Real.sqrt_le_sqrt (integral_mono hv2 ((hvr.integrable_vUpsilon k).const_mul (s : ℝ))
          (fun ω ↦ vGamma_sq_le s v k ω))
    _ = Real.sqrt s * uSeq μ s v k := by rw [integral_const_mul, Real.sqrt_mul (Nat.cast_nonneg s)]

/-- Inequality `(3.18)`: square-root geometric decay of `u_k = √(𝔼 Υ_k)`. -/
theorem uSeq_succ_le
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) (k : ℕ) :
    uSeq μ s v (k + 1) ≤ (1 - ρ / 2) * uSeq μ s v k + Real.sqrt V_Υ * d4Seq μ z k := by
  have hd := int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq
  have ic : Integrable (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k]) μ := integrable_condExp
  have a1 := int_add ic (hd k); have a2 := int_add a1 (hd ((k : ℤ) - 1))
  have a3 := int_add a2 (hd ((k : ℤ) - 2))
  have hle := integral_mono_ae integrable_condExp
    (int_add ((hvr.integrable_vUpsilon k).const_mul (1 - ρ)) (a3.const_mul V_Υ))
    (by simpa only [hDiff, sub_sub, one_add_one_eq_two, show (2 : ℤ) + 1 = 3 by norm_num] using
      hvr.geom_decay k)
  rw [integral_condExp (ℱ.le k), integral_add ((hvr.integrable_vUpsilon k).const_mul (1 - ρ))
    (a3.const_mul V_Υ), integral_const_mul, integral_const_mul, integral_add a2 (hd ((k : ℤ) - 2)),
    integral_add a1 (hd ((k : ℤ) - 1)), integral_add ic (hd k), integral_condExp (ℱ.le k),
    show (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) = (deltaSeq μ z ((k : ℤ) + 1)) ^ 2 by
      rw [deltaSeq_succ_eq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)],
    ← deltaSeq_sq_eq μ z k, ← deltaSeq_sq_eq μ z ((k : ℤ) - 1),
    ← deltaSeq_sq_eq μ z ((k : ℤ) - 2), ← uSeq_sq_eq μ s v k] at hle
  have h1 := (Real.sqrt_le_sqrt hle).trans (sqrt_add_le_add_sqrt
    (mul_nonneg (by linarith [hvr.ρ_mem.2]) (sq_nonneg _))
    (mul_nonneg hvr.V_Υ_nonneg (by positivity)))
  rw [Real.sqrt_mul (by linarith [hvr.ρ_mem.2]), Real.sqrt_sq (uSeq_nonneg ..),
    Real.sqrt_mul hvr.V_Υ_nonneg] at h1
  have h2 : Real.sqrt ((deltaSeq μ z ((k : ℤ) + 1)) ^ 2 + (deltaSeq μ z k) ^ 2 +
      (deltaSeq μ z ((k : ℤ) - 1)) ^ 2 + (deltaSeq μ z ((k : ℤ) - 2)) ^ 2) ≤ d4Seq μ z k := by
    simpa only [Real.sqrt_sq (deltaSeq_nonneg ..)] using
      sqrt_add4_le (sq_nonneg (deltaSeq μ z ((k : ℤ) + 1))) (sq_nonneg (deltaSeq μ z k))
        (sq_nonneg (deltaSeq μ z ((k : ℤ) - 1))) (sq_nonneg (deltaSeq μ z ((k : ℤ) - 2)))
  linarith [mul_le_mul_of_nonneg_right (sqrt_one_sub_le hvr.ρ_mem) (uSeq_nonneg μ s v k),
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg V_Υ)]
private lemma sqrt_s_mul_uSeq_le
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) (k : ℕ) :
    Real.sqrt s * uSeq μ s v k ≤ (2 * Real.sqrt s / ρ) * (uSeq μ s v k - uSeq μ s v (k + 1)) +
      (2 * Real.sqrt ((s : ℝ) * V_Υ) / ρ) * d4Seq μ z k := by
  have hρ := hvr.ρ_mem.1
  have h3 := mul_le_mul_of_nonneg_left (show (ρ / 2) * uSeq μ s v k ≤
    (uSeq μ s v k - uSeq μ s v (k + 1)) + Real.sqrt V_Υ * d4Seq μ z k by
      linarith [uSeq_succ_le hvr k])
    (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg s)) hρ.le)
  have hlhs : (2 * Real.sqrt s / ρ) * ((ρ / 2) * uSeq μ s v k) = Real.sqrt s * uSeq μ s v k := by
    field_simp [hρ.ne']
  have hrhs : (2 * Real.sqrt s / ρ) * ((uSeq μ s v k - uSeq μ s v (k + 1)) +
      Real.sqrt V_Υ * d4Seq μ z k) = (2 * Real.sqrt s / ρ) * (uSeq μ s v k - uSeq μ s v (k + 1)) +
      (2 * Real.sqrt ((s : ℝ) * V_Υ) / ρ) * d4Seq μ z k := by
    rw [Real.sqrt_mul (Nat.cast_nonneg s)]; ring
  linarith
/-- Conditional expectation subgradient bound from Lemma 4.2. -/
abbrev SubgradCEBound (M : ℝ) (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (L : ℝ) (z : ℕ → Ω → BlockSpace Ex Ey)
    (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey) (s : ℕ) (v : ℕ → Fin s → Ω → ℝ) (V₂ : ℝ) : Prop :=
  ∀ k : ℕ,
    let p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
    μ[fun ω ↦ ‖subgradBlock P sched z estX estY k ω‖ | ℱ k] ≤ᵐ[μ] fun ω ↦
      p * (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k] ω +
        ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ +
        ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖) +
      vGamma s v k ω
private lemma integral_norm_subgradBlock_le_theta {M : ℝ}
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hce : SubgradCEBound M P sched ℱ μ L z estX estY s v V₂)
    (hp_nn : 0 ≤ subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂) (k : ℕ) :
    ∫ ω, ‖subgradBlock P sched z estX estY k ω‖ ∂μ ≤
      subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂ * d4Seq μ z k +
        Real.sqrt s * uSeq μ s v k := by
  set p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
  have ic : Integrable (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k]) μ := integrable_condExp
  have hi := int_hDiff_comp (fun x ↦ x) rfl hvr.integrable_diff
  have a1 := int_add ic (hi k); have a2 := int_add a1 (hi ((k : ℤ) - 1))
  have a3 := int_add a2 (hi ((k : ℤ) - 2))
  have hle := integral_mono_ae integrable_condExp
    (int_add (a3.const_mul p) (hvr.integrable_vGamma k))
    (by simpa only [hDiff, sub_sub, one_add_one_eq_two, show (2 : ℤ) + 1 = 3 by norm_num] using
      hce k)
  rw [integral_condExp (ℱ.le k), integral_add (a3.const_mul p) (hvr.integrable_vGamma k),
    integral_const_mul, integral_add a2 (hi ((k : ℤ) - 2)), integral_add a1 (hi ((k : ℤ) - 1)),
    integral_add ic (hi k), integral_condExp (ℱ.le k)] at hle
  have hd4 : (∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) + (∫ ω, ‖hDiff z k ω‖ ∂μ) +
      (∫ ω, ‖hDiff z ((k : ℤ) - 1) ω‖ ∂μ) + (∫ ω, ‖hDiff z ((k : ℤ) - 2) ω‖ ∂μ) ≤ d4Seq μ z k := by
    dsimp only [d4Seq]
    linarith [integral_diff_norm_le_delta hvr k, integral_hDiff_norm_le_delta hvr k,
      integral_hDiff_norm_le_delta hvr ((k : ℤ) - 1),
      integral_hDiff_norm_le_delta hvr ((k : ℤ) - 2)]
  linarith [mul_le_mul_of_nonneg_left hd4 hp_nn, integral_vGamma_le hvr k]
private lemma exists_pos_mul_le_Cseq {p : ℝ} (hp : 0 < p)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) :
    ∃ c₁ > 0, ∀ k, c₁ * (d4Seq μ z k + uSeq μ s v k + uSeq μ s v (k + 1)) ≤
      convK1 p s V_Υ ρ * d4Seq μ z k +
        (2 * Real.sqrt s / ρ) * (uSeq μ s v k - uSeq μ s v (k + 1)) := by
  have hCge : ∀ k, p * d4Seq μ z k + Real.sqrt s * uSeq μ s v k ≤
      convK1 p s V_Υ ρ * d4Seq μ z k +
        (2 * Real.sqrt s / ρ) * (uSeq μ s v k - uSeq μ s v (k + 1)) := fun k ↦ by
    rw [convK1_def]; linarith [sqrt_s_mul_uSeq_le hvr k]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact ⟨p, hp, fun k ↦ by
      have h0 := hCge k; simp only [uSeq_zero_of_s_eq_zero] at h0 ⊢; linarith⟩
  · have hdenom : 0 < 1 + Real.sqrt V_Υ := by positivity
    let c₁ : ℝ := min (p / (1 + Real.sqrt V_Υ)) (Real.sqrt s / 2)
    have hc₁_pos : 0 < c₁ :=
      lt_min (div_pos hp hdenom) (half_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs_pos)))
    refine ⟨c₁, hc₁_pos, fun k ↦ ?_⟩
    have hu_succ : uSeq μ s v (k + 1) ≤ uSeq μ s v k + Real.sqrt V_Υ * d4Seq μ z k := by
      nlinarith [uSeq_succ_le hvr k, hvr.ρ_mem.1, uSeq_nonneg μ s v k]
    have hc1a : c₁ * (1 + Real.sqrt V_Υ) ≤ p := (le_div_iff₀ hdenom).mp (min_le_left _ _)
    have hc1b : c₁ * 2 ≤ Real.sqrt s := by
      linarith [min_le_right (p / (1 + Real.sqrt V_Υ)) (Real.sqrt s / 2)]
    exact (mul_le_mul_of_nonneg_left (by linarith :
      d4Seq μ z k + uSeq μ s v k + uSeq μ s v (k + 1) ≤
        (1 + Real.sqrt V_Υ) * d4Seq μ z k + 2 * uSeq μ s v k) hc₁_pos.le).trans
      ((by linarith [mul_le_mul_of_nonneg_right hc1a (d4Seq_nonneg μ z k),
        mul_le_mul_of_nonneg_right hc1b (uSeq_nonneg μ s v k)] : _ ≤ _).trans (hCge k))
private lemma integral_lyapunov_descent_step
    (hass41 : Assumption41 P z L) (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ)
    (hR_pos : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) (k : ℕ) :
    lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε *
        (deltaSeq μ z ((k : ℤ) + 1)) ^ 2 +
      ε * (deltaSeq μ z k) ^ 2 + ε * (deltaSeq μ z ((k : ℤ) - 1)) ^ 2 +
      lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε * (deltaSeq μ z ((k : ℤ) - 2)) ^ 2 ≤
      (∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ) -
        (∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k + 1) ω ∂μ) := by
  set κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  have hΨ_int := integrable_lyapunovSeq (L := L) (ε := ε) hvr hobj_int
  have hd := int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq
  have hle := integral_mono_ae integrable_condExp (hΨ_int k)
    (lyapunov_condExp_descent (ε := ε) hass41 hrun hvr hobj_int hR_pos k)
  rw [integral_condExp (ℱ.le k)] at hle
  have h1 := int_add (hΨ_int (k + 1)) ((hvr.integrable_diff_sq k).const_mul κ)
  have h2 := int_add h1 ((hd k).const_mul ε)
  have h3 := int_add h2 ((hd ((k : ℤ) - 1)).const_mul ε)
  simp only [show ∀ ω, histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1) =
      hDiff z k ω from fun _ ↦ rfl,
    show ∀ ω, histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2) =
      hDiff z ((k : ℤ) - 1) ω from fun ω ↦ by simp only [hDiff, sub_sub, one_add_one_eq_two],
    show ∀ ω, histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3) =
      hDiff z ((k : ℤ) - 2) ω from fun ω ↦ by
        simp only [hDiff, sub_sub, show (2 : ℤ) + 1 = 3 by norm_num]] at hle
  rw [integral_add h3 ((hd ((k : ℤ) - 2)).const_mul Z),
    integral_add h2 ((hd ((k : ℤ) - 1)).const_mul ε), integral_add h1 ((hd k).const_mul ε),
    integral_add (hΨ_int (k + 1)) ((hvr.integrable_diff_sq k).const_mul κ),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    show (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ) = (deltaSeq μ z ((k : ℤ) + 1)) ^ 2 by
      rw [deltaSeq_succ_eq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)],
    ← deltaSeq_sq_eq μ z k, ← deltaSeq_sq_eq μ z ((k : ℤ) - 1),
    ← deltaSeq_sq_eq μ z ((k : ℤ) - 2)] at hle; linarith

omit [IsProbabilityMeasure μ] in
private lemma integral_lyapunov_sub_fullObj
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) (m : ℕ) :
    (∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε m ω ∂μ) -
        (∫ ω, (P.fullObj (z m ω)).toReal ∂μ) =
      (1 / (L * lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂ * ρ)) * (uSeq μ s v m) ^ 2 +
      lyapC1 L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε * (deltaSeq μ z m) ^ 2 +
      lyapC2 L sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε * (deltaSeq μ z ((m : ℤ) - 1)) ^ 2 +
      lyapC3 L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε * (deltaSeq μ z ((m : ℤ) - 2)) ^ 2 := by
  set cΥ := 1 / (L * lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂ * ρ)
  set C₁ := lyapC1 L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₂ := lyapC2 L sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₃ := lyapC3 L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  have hd := int_hDiff_comp (· ^ 2) (by norm_num) hvr.integrable_diff_sq
  have a1 := int_add (hobj_int m) ((hvr.integrable_vUpsilon m).const_mul cΥ)
  have a2 := int_add a1 ((hd m).const_mul C₁)
  have a3 := int_add a2 ((hd ((m : ℤ) - 1)).const_mul C₂)
  have heq : (fun ω ↦ lyapunovSeq P sched L z s v V₁ V_Υ ρ ε m ω) =
      fun ω ↦ (P.fullObj (z m ω)).toReal + cΥ * vUpsilon s v m ω + C₁ * ‖hDiff z m ω‖ ^ 2 +
        C₂ * ‖hDiff z ((m : ℤ) - 1) ω‖ ^ 2 + C₃ * ‖hDiff z ((m : ℤ) - 2) ω‖ ^ 2 := by
    ext ω; rw [lyapunovSeq_def]
    simp only [hDiff, sub_sub, one_add_one_eq_two, show (2 : ℤ) + 1 = 3 by norm_num, cΥ, C₁, C₂, C₃]
  rw [heq, integral_add a3 ((hd ((m : ℤ) - 2)).const_mul C₃),
    integral_add a2 ((hd ((m : ℤ) - 1)).const_mul C₂), integral_add a1 ((hd m).const_mul C₁),
    integral_add (hobj_int m) ((hvr.integrable_vUpsilon m).const_mul cΥ),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    uSeq_sq_eq, deltaSeq_sq_eq, deltaSeq_sq_eq, deltaSeq_sq_eq]; ring

omit [InnerProductSpace ℝ Ex] [CompleteSpace Ex] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  [IsProbabilityMeasure μ] in
private lemma tendsto_d4Seq_zero
    (hsum : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) :
    Tendsto (d4Seq μ z) atTop (𝓝 0) := by
  have hshift : ∀ r : ℕ, Tendsto (fun k : ℕ ↦ deltaSeq μ z ((k : ℤ) + 1 - (r : ℤ))) atTop (𝓝 0) :=
    fun r ↦ by
      rw [← tendsto_add_atTop_iff_nat r]
      have h0 : Tendsto (fun k : ℕ ↦ Real.sqrt (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) atTop (𝓝 0) :=
        by simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hsum.tendsto_atTop_zero
      exact h0.congr fun k ↦ by rw [← deltaSeq_succ_eq μ z k]; congr 1; omega
  have h0 := hshift 0; have h1 := hshift 1; have h2 := hshift 2; have h3 := hshift 3
  simp only [Nat.cast_zero, sub_zero, Nat.cast_one, add_sub_cancel_right, Nat.cast_ofNat,
    show ∀ k : ℕ, (k : ℤ) + 1 - 2 = (k : ℤ) - 1 by intro k; omega,
    show ∀ k : ℕ, (k : ℤ) + 1 - 3 = (k : ℤ) - 2 by intro k; omega] at h0 h1 h2 h3
  simpa only [d4Seq, add_zero] using ((h0.add h1).add h2).add h3

omit [IsProbabilityMeasure μ] in
/-- Vanishing of `u_k = √(𝔼 Υ_k)` under `L²`-summable step differences. -/
theorem tendsto_uSeq_zero
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
    (hsum : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) :
    Tendsto (uSeq μ s v) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp
      (hvr.estimator_conv (tendsto_integral_diff_sq_zero hsum)).1

omit [IsProbabilityMeasure μ] in
/-- Positivity of the Lemma 4.2 subgradient bound constant `p` whenever `M > 0`. -/
theorem subgradBoundConst_pos {M : ℝ} (hM_pos : 0 < M) (hass41 : Assumption41 P z L)
    (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ) :
    0 < subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂ := by
  rw [subgradBoundConst_def]
  have hN : 0 < max M L := lt_of_lt_of_le hM_pos (le_max_left M L)
  have hη : 0 ≤ max P.η₁ P.η₂ := P.η₁_nonneg.trans (le_max_left _ _); have := hass41.L_pos
  nlinarith [sched.γ₁_nonneg, sched.γ₂_nonneg, sched.α₁_nonneg, sched.α₂_nonneg, hvr.V₂_nonneg]

section ConvergenceTheorems

variable (hass41 : Assumption41 P z L) (hrun : IsSTiBPALMRun P sched ℱ z estX estY)
  (hvr : IsVarianceReducedEstimator P sched ℱ μ z estX estY s v V₁ V₂ V_Υ ρ)
  (hobj_int : ∀ k, Integrable (fun ω ↦ (P.fullObj (z k ω)).toReal) μ) (hε : 0 < ε)
  (hR_pos : 0 < 10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2))
  (hθ : L + 2 * sched.α₁ + 2 * sched.α₂ +
    2 * Real.sqrt (10 * (V₁ + V_Υ / ρ) + 4 * L ^ 2 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2)) + 6 * ε <
    min P.θ₁ P.θ₂)
include hass41 hrun hvr hobj_int hε hR_pos hθ

/-- Extract a strongly measurable a.s. limit `zStar` with criticality and `L¹` tail bound. -/
private lemma exists_limit_critical_of_summable_L1
    [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hsum_L1 : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ)) :
    ∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ z k ω) atTop (𝓝 (zStar ω))) ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      (∀ m : ℕ, ∫ ω, ‖z m ω - zStar ω‖ ∂μ ≤ ∑' k, ∫ ω, ‖z (m + k + 1) ω - z (m + k) ω‖ ∂μ) ∧
      Tendsto (fun k ↦ ∫ ω, ‖z k ω - zStar ω‖ ∂μ) atTop (𝓝 0) := by
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun k ↦ ‖z (k + 1) ω - z k ω‖) :=
    ae_summable_of_nonneg_of_summable_integral hvr.integrable_diff
      (fun _ ↦ ae_of_all _ fun _ ↦ norm_nonneg _) hsum_L1
  let g : Ω → BlockSpace Ex Ey := fun ω ↦ limUnder atTop (fun k ↦ z k ω)
  have hae_conv : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ z k ω) atTop (𝓝 (g ω)) :=
    hae_sum.mono fun ω hω ↦ by
      have htel := tendsto_const_nhds (x := z 0 ω).add (Summable.of_norm hω).hasSum.tendsto_sum_nat
      have hzeq : (fun N ↦ z 0 ω + ∑ k ∈ Finset.range N, (z (k + 1) ω - z k ω)) = fun N ↦ z N ω :=
        funext fun N ↦ by induction N with
          | zero => simp | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; abel
      rw [hzeq] at htel
      rwa [show g ω = z 0 ω + ∑' k, (z (k + 1) ω - z k ω) from htel.limUnder_eq]
  have hsm_g : AEStronglyMeasurable g μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k ↦ ((hrun.adapted_z k).mono (ℱ.le k)).aestronglyMeasurable) hae_conv
  let zStar : Ω → BlockSpace Ex Ey := hsm_g.mk g
  have hae_lim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ z k ω) atTop (𝓝 (zStar ω)) := by
    filter_upwards [hae_conv, hsm_g.ae_eq_mk] with ω hω heq; dsimp only [zStar]; rwa [← heq]
  have hae_crit : ∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω) := by
    filter_upwards [hae_lim,
      ae_omegaLimitSet_nonempty_and_critical hass41 hrun hvr hobj_int hε hR_pos hθ hbdd] with
      ω hlim ⟨_, hcrit⟩
    exact (hcrit (zStar ω)
      (PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mpr
        ⟨id, strictMono_id, hlim⟩)).2.2.1
  have htail_le : ∀ m : ℕ, ∫ ω, ‖z m ω - zStar ω‖ ∂μ ≤
      ∑' k, ∫ ω, ‖z (m + k + 1) ω - z (m + k) ω‖ ∂μ := fun m ↦ by
    have hsum_m : Summable (fun k ↦ ∫ ω, ‖z (m + k + 1) ω - z (m + k) ω‖ ∂μ) :=
      ((summable_nat_add_iff m).mpr hsum_L1).congr fun k ↦ by simp only [add_comm k m]
    have hae_m : ∀ᵐ ω ∂μ, Summable (fun k ↦ ‖z (m + k + 1) ω - z (m + k) ω‖) :=
      hae_sum.mono fun ω hω ↦ ((summable_nat_add_iff m).mpr hω).congr fun k ↦ by
        simp only [add_comm k m]
    have hG_int : Integrable (fun ω ↦ ∑' k, ‖z (m + k + 1) ω - z (m + k) ω‖) μ := by
      refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun N ω ↦ ∑ k ∈ Finset.range N, ‖z (m + k + 1) ω - z (m + k) ω‖)
          (fun _ ↦ (integrable_finsetSum _ fun k _ ↦
            hvr.integrable_diff (m + k)).aestronglyMeasurable)
          (hae_m.mono fun _ hω ↦ hω.hasSum.tendsto_sum_nat), ?_⟩
      rw [HasFiniteIntegral, lintegral_congr_ae (hae_m.mono fun ω hω ↦
        (Real.eNorm_eq_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)).trans
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hω)),
        lintegral_tsum fun k ↦
          (hvr.integrable_diff (m + k)).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
      simp_rw [fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hvr.integrable_diff (m + k))
        (ae_of_all _ fun _ ↦ norm_nonneg _)).symm,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_m]
      exact ENNReal.ofReal_lt_top
    have hae_bound : ∀ᵐ ω ∂μ, ‖z m ω - zStar ω‖ ≤ ∑' k, ‖z (m + k + 1) ω - z (m + k) ω‖ := by
      filter_upwards [hae_m, hae_lim] with ω hωm hlim
      refine le_of_tendsto ((tendsto_const_nhds.sub
        (hlim.comp (tendsto_add_atTop_nat m))).norm) (Eventually.of_forall fun N ↦ ?_)
      have htel : z (N + m) ω - z m ω = ∑ k ∈ Finset.range N, (z (m + k + 1) ω - z (m + k) ω) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ← ih, show N + 1 + m = m + N + 1 by omega,
            show N + m = m + N by omega]; abel
      dsimp only [Function.comp_def]; rw [norm_sub_rev, htel]
      exact (norm_sum_le _ _).trans (hωm.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _)
    rw [integral_tsum_of_summable_integral_norm (F := fun k ω ↦ ‖z (m + k + 1) ω - z (m + k) ω‖)
      (fun k ↦ hvr.integrable_diff (m + k))
      (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hsum_m)]
    exact integral_mono_ae (hG_int.mono'
      ((((hrun.adapted_z m).mono (ℱ.le m)).sub
        hsm_g.stronglyMeasurable_mk).norm).aestronglyMeasurable
      (hae_bound.mono fun ω hω ↦ by rwa [Real.norm_of_nonneg (norm_nonneg _)])) hG_int hae_bound
  exact ⟨zStar, hsm_g.stronglyMeasurable_mk, hae_lim, hae_crit, htail_le,
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) htail_le
      (tendsto_tsum_tail_zero hsum_L1)⟩
/-- Extract Lyapunov expectation convergence to `Φ_star` and the Lemma 4.2 subgradient bound. -/
theorem extract_subgrad_and_lyap_lim {Φ_star : ℝ}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star)) :
    Tendsto (fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ) atTop (𝓝 Φ_star) ∧
      ∃ M > 0, SubgradCEBound M P sched ℱ μ L z estX estY s v V₂ := by
  obtain ⟨R, _, hz_le⟩ := hbdd
  obtain ⟨Φ', _, hΦ'_lim, hΨ_lim⟩ :=
    exists_tendsto_integral_fullObj hass41 hrun hvr hobj_int hε hR_pos hθ
  rw [tendsto_nhds_unique hΦ'_lim hΦ_lim] at hΨ_lim
  exact ⟨hΨ_lim, exists_condExp_subgradBlock_le_of_isBounded hass41 hrun hvr
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun _ ⟨p, hp⟩ ↦
      hp ▸ by rw [Metric.mem_closedBall, dist_zero_right]; exact hz_le p.1 p.2⟩)⟩

/-- Convert summability of `d4Seq` into `L¹`/`L²` summability, a.s. limit, and `L¹` tail bound. -/
theorem sum_L1_and_limit_of_summable_d4 [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R) (hsum_d4 : Summable (d4Seq μ z)) :
    Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) ∧
    Summable (fun k ↦ Real.sqrt (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) ∧
    ∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ z k ω) atTop (𝓝 (zStar ω))) ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      (∀ m : ℕ, ∫ ω, ‖z m ω - zStar ω‖ ∂μ ≤ ∑' k, d4Seq μ z (m + k)) ∧
      Tendsto (fun k ↦ ∫ ω, ‖z k ω - zStar ω‖ ∂μ) atTop (𝓝 0) := by
  have hsum_L2 : Summable (fun k ↦ Real.sqrt (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ by
      rw [← deltaSeq_succ_eq μ z k]; dsimp only [d4Seq]
      linarith [deltaSeq_nonneg μ z k, deltaSeq_nonneg μ z ((k : ℤ) - 1),
        deltaSeq_nonneg μ z ((k : ℤ) - 2)]) hsum_d4
  have hle_d4 : ∀ k, ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ ≤ d4Seq μ z k := fun k ↦ by
    have h1 := integral_diff_norm_le_delta hvr k; dsimp only [d4Seq]
    linarith [deltaSeq_nonneg μ z k, deltaSeq_nonneg μ z ((k : ℤ) - 1),
      deltaSeq_nonneg μ z ((k : ℤ) - 2)]
  have hsum_L1 : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle_d4 hsum_d4
  obtain ⟨zStar, hsm, hae_lim, hae_crit, htail, hL1⟩ :=
    exists_limit_critical_of_summable_L1 hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hsum_L1
  refine ⟨hsum_L1, hsum_L2, zStar, hsm, hae_lim, hae_crit, fun m ↦ (htail m).trans ?_, hL1⟩
  have hm1 : Summable (fun k ↦ ∫ ω, ‖z (m + k + 1) ω - z (m + k) ω‖ ∂μ) :=
    ((summable_nat_add_iff m).mpr hsum_L1).congr fun k ↦ by simp only [add_comm k m]
  have hm2 : Summable (fun k ↦ d4Seq μ z (m + k)) :=
    ((summable_nat_add_iff m).mpr hsum_d4).congr fun k ↦ by simp only [add_comm k m]
  exact hm1.tsum_le_tsum (fun k ↦ hle_d4 (m + k)) hm2

/-- Step-wise expectation KŁ inequality body extracted from `HasExpectationKLExponent`. -/
abbrev KLStepHyp (P : StandingAssumptions n Ex Ey) (μ : Measure Ω)
    (z : ℕ → Ω → BlockSpace Ex Ey) (m₀ : ℕ) (a ϑ : ℝ) (Φ_seq : ℕ → ℝ) : Prop :=
  ∀ k > m₀, Φ_seq k < ∫ ω, (P.fullObj (z k ω)).toReal ∂μ → ∀ ξ : Ω → BlockSpace Ex Ey,
    (∀ ω, InnerProductSpace.toDual ℝ (BlockSpace Ex Ey) (ξ ω) ∈
      VariationalAnalysis.limitingSubdiff P.fullObj (z k ω)) →
    Integrable (fun ω ↦ ‖ξ ω‖) μ → 1 ≤ deriv (TauCeti.lojasiewiczProfile a ϑ)
      ((∫ ω, (P.fullObj (z k ω)).toReal ∂μ) - Φ_seq k) * (∫ ω, ‖ξ ω‖ ∂μ)

/-- Step `(3.22)`: shifted expectation KŁ inequality for `Ψ` in the non-stationary regime. -/
private lemma kl_shifted_lyapunov_case2 {M ϑ a : ℝ} {m₀ : ℕ} {Φ_seq : ℕ → ℝ}
    (hM_pos : 0 < M) (hsub_int : ∀ k, Integrable (fun ω ↦ ‖subgradBlock P sched z estX estY k ω‖) μ)
    (hce : SubgradCEBound M P sched ℱ μ L z estX estY s v V₂)
    (hϑ : ϑ ∈ Set.Ico (1 / 2 : ℝ) 1) (ha : 0 < a) (hkl : KLStepHyp P μ z m₀ a ϑ Φ_seq)
    (hstrict : ∀ k ≥ m₀,
      Φ_seq (k + 1) < ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k + 1) ω ∂μ) :
    let K₁ := convK1 (subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂)
      s V_Υ ρ
    let C_seq : ℕ → ℝ := fun k ↦
      K₁ * d4Seq μ z k + (2 * Real.sqrt s / ρ) * (uSeq μ s v k - uSeq μ s v (k + 1))
    ∃ (m₁ : ℕ) (a' : ℝ), m₀ ≤ m₁ ∧ 0 < a' ∧ (∀ k, 0 ≤ C_seq k) ∧
      ∀ k ≥ m₁, 1 ≤ deriv (TauCeti.lojasiewiczProfile a' ϑ)
        ((∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k + 1) ω ∂μ) - Φ_seq (k + 1)) * C_seq k :=
  by
  dsimp only; set p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
  set K₁ := convK1 p s V_Υ ρ
  set EΨ : ℕ → ℝ := fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ
  set EΦ : ℕ → ℝ := fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ
  set C_seq : ℕ → ℝ := fun k ↦
    K₁ * d4Seq μ z k + (2 * Real.sqrt s / ρ) * (uSeq μ s v k - uSeq μ s v (k + 1))
  have hp_pos : 0 < p := subgradBoundConst_pos hM_pos hass41 hvr
  have hsum_sq := (lyapunov_summable_diff_sq hass41 hrun hvr hobj_int hε hR_pos hθ).1
  have hsub_le_C : ∀ k, ∫ ω, ‖subgradBlock P sched z estX estY k ω‖ ∂μ ≤ C_seq k := fun k ↦ by
    dsimp only [C_seq, K₁]; rw [convK1_def]
    linarith [integral_norm_subgradBlock_le_theta hvr hce hp_pos.le k, sqrt_s_mul_uSeq_le hvr k]
  obtain ⟨c₁, hc₁_pos, hc₁_le⟩ := exists_pos_mul_le_Cseq hp_pos hvr
  have hC_nn : ∀ k, 0 ≤ C_seq k := fun k ↦ (mul_nonneg hc₁_pos.le
    (add_nonneg (add_nonneg (d4Seq_nonneg ..) (uSeq_nonneg ..)) (uSeq_nonneg ..))).trans (hc₁_le k)
  set cΥ := 1 / (L * lyapLambda L V₁ V_Υ ρ sched.γ₁ sched.γ₂ * ρ)
  set C₁ := lyapC1 L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₂ := lyapC2 L sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set C₃ := lyapC3 L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  have hlam_pos := lyapLambda_pos_of_pos hass41.L_pos hR_pos
  have hcΥ_nn : 0 ≤ cΥ := by
    dsimp only [cΥ]; have := hass41.L_pos; have := hvr.ρ_mem.1; positivity
  have ⟨hC₁_nn, hC₂_nn, hC₃_nn⟩ := lyapC_nonneg (γ₁ := sched.γ₁) (γ₂ := sched.γ₂)
    hass41.L_pos sched.α₁_nonneg sched.α₂_nonneg hvr.V₁_nonneg hvr.V_Υ_nonneg hvr.ρ_mem.1 hε.le
  let B : ℝ := max cΥ (max C₁ (max C₂ C₃)) + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith [le_max_left cΥ (max C₁ (max C₂ C₃))]
  have hdiff_le : ∀ k, 0 ≤ EΨ (k + 1) - EΦ (k + 1) ∧
      EΨ (k + 1) - EΦ (k + 1) ≤ B * (d4Seq μ z k + uSeq μ s v k + uSeq μ s v (k + 1)) ^ 2 := by
    intro k
    have hdec := integral_lyapunov_sub_fullObj (L := L) (ε := ε) hvr hobj_int (k + 1)
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, add_sub_cancel_right,
      show (k : ℤ) + 1 - 2 = (k : ℤ) - 1 by omega] at hdec
    refine ⟨by dsimp only [EΨ, EΦ]; rw [hdec]; positivity, ?_⟩
    set S_k := d4Seq μ z k + uSeq μ s v k + uSeq μ s v (k + 1)
    have hsq_sum : (uSeq μ s v (k + 1)) ^ 2 + (deltaSeq μ z ((k : ℤ) + 1)) ^ 2 +
        (deltaSeq μ z k) ^ 2 + (deltaSeq μ z ((k : ℤ) - 1)) ^ 2 ≤ S_k ^ 2 :=
      (sq_sum4_le_sq_add (uSeq_nonneg ..) (deltaSeq_nonneg ..) (deltaSeq_nonneg ..)
        (deltaSeq_nonneg ..)).trans (pow_le_pow_left₀ (by positivity)
          (by dsimp only [S_k, d4Seq]
              linarith [deltaSeq_nonneg μ z ((k : ℤ) - 2), uSeq_nonneg μ s v k]) 2)
    dsimp only [EΨ, EΦ]; rw [hdec]
    refine (lin4_le (B := B)
      (by dsimp only [B]; linarith [le_max_left cΥ (max C₁ (max C₂ C₃))])
      (by dsimp only [B]; linarith [(le_max_left C₁ (max C₂ C₃)).trans (le_max_right cΥ _)])
      (by dsimp only [B]
          linarith [((le_max_left C₂ C₃).trans (le_max_right C₁ _)).trans (le_max_right cΥ _)])
      (by dsimp only [B]
          linarith [((le_max_right C₂ C₃).trans (le_max_right C₁ _)).trans (le_max_right cΥ _)])
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsq_sum hB_pos.le)
  have hu_lim : Tendsto (uSeq μ s v) atTop (𝓝 0) := tendsto_uSeq_zero hvr hsum_sq
  have hS_lim : Tendsto (fun k ↦ d4Seq μ z k + uSeq μ s v k + uSeq μ s v (k + 1)) atTop (𝓝 0) := by
    simpa only [add_zero] using
      ((tendsto_d4Seq_zero hsum_sq).add hu_lim).add ((tendsto_add_atTop_iff_nat 1).mpr hu_lim)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hS_lim.eventually (Iio_mem_nhds zero_lt_one))
  let a' : ℝ := a + B ^ ϑ / c₁; have ha'_pos : 0 < a' := by dsimp only [a']; positivity
  have hϑ0 : 0 ≤ ϑ := by linarith [hϑ.1]
  refine ⟨max m₀ N₁, a', le_max_left m₀ N₁, ha'_pos, hC_nn, fun k hk ↦ ?_⟩
  have hr_pos : 0 < EΨ (k + 1) - Φ_seq (k + 1) :=
    sub_pos.mpr (hstrict k ((le_max_left m₀ N₁).trans hk))
  rw [TauCeti.deriv_lojasiewiczProfile hϑ.2 hr_pos, Real.rpow_neg hr_pos.le]
  have hrϑ_pos : 0 < (EΨ (k + 1) - Φ_seq (k + 1)) ^ ϑ := Real.rpow_pos_of_pos hr_pos ϑ
  suffices hpow : (EΨ (k + 1) - Φ_seq (k + 1)) ^ ϑ ≤ a' * C_seq k by
    have hmul := mul_le_mul_of_nonneg_left hpow (inv_pos.mpr hrϑ_pos).le
    rw [inv_mul_cancel₀ hrϑ_pos.ne'] at hmul; linarith
  set S_k := d4Seq μ z k + uSeq μ s v k + uSeq μ s v (k + 1)
  have hS_nn : 0 ≤ S_k :=
    add_nonneg (add_nonneg (d4Seq_nonneg ..) (uSeq_nonneg ..)) (uSeq_nonneg ..)
  have hgap : (EΨ (k + 1) - EΦ (k + 1)) ^ ϑ ≤ (B ^ ϑ / c₁) * C_seq k := by
    have h1 := Real.rpow_le_rpow (hdiff_le k).1 (hdiff_le k).2 hϑ0
    rw [Real.mul_rpow hB_pos.le (sq_nonneg S_k), show (S_k ^ 2) ^ ϑ = S_k ^ (2 * ϑ) by
      rw [← Real.rpow_natCast S_k 2, ← Real.rpow_mul hS_nn]; norm_num] at h1
    have hS_pow : S_k ^ (2 * ϑ) ≤ S_k := by
      rcases eq_or_lt_of_le hS_nn with hS0 | hSpos
      · rw [← hS0, Real.zero_rpow (by linarith [hϑ.1])]
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hSpos
          (hN₁ k ((le_max_right m₀ N₁).trans hk)).le (by linarith [hϑ.1] : (1 : ℝ) ≤ 2 * ϑ)
    exact h1.trans <| (mul_le_mul_of_nonneg_left hS_pow (Real.rpow_nonneg hB_pos.le ϑ)).trans <| by
      have := mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hc₁_pos).mpr (by linarith [hc₁_le k]) : S_k ≤ C_seq k / c₁)
        (Real.rpow_nonneg hB_pos.le ϑ)
      linarith [show B ^ ϑ * (C_seq k / c₁) = (B ^ ϑ / c₁) * C_seq k by ring]
  by_cases hΦ_gt : Φ_seq (k + 1) < EΦ (k + 1)
  · have hΦr_pos : 0 < EΦ (k + 1) - Φ_seq (k + 1) := sub_pos.mpr hΦ_gt
    have h1 := (rpow_le_of_one_le_deriv_mul hΦr_pos hϑ.2
      (hkl (k + 1) (by have := (le_max_left m₀ N₁).trans hk; omega) hΦ_gt
        (subgradBlock P sched z estX estY k) (toDual_subgradBlock_mem_limitingSubdiff hrun k)
        (hsub_int k))).trans (mul_le_mul_of_nonneg_left (hsub_le_C k) ha.le)
    rw [show EΨ (k + 1) - Φ_seq (k + 1) =
      (EΦ (k + 1) - Φ_seq (k + 1)) + (EΨ (k + 1) - EΦ (k + 1)) by ring]
    exact (Real.rpow_add_le_add_rpow hΦr_pos.le (hdiff_le k).1 hϑ0 hϑ.2.le).trans
      (by dsimp only [a']; rw [add_mul]; linarith)
  · push Not at hΦ_gt
    refine (Real.rpow_le_rpow hr_pos.le (by linarith : EΨ (k + 1) - Φ_seq (k + 1) ≤
      EΨ (k + 1) - EΦ (k + 1)) hϑ0).trans (hgap.trans ?_)
    dsimp only [a']; rw [add_mul]; exact le_add_of_nonneg_left (mul_nonneg ha.le (hC_nn k))

/-- Master KŁ telescoping and tail power bound in the non-stationary regime (`(3.23)`–`(3.34)`). -/
theorem kl_telescoping_case2 {M Φ_star ϑ a : ℝ} {m₀ : ℕ} {Φ_seq : ℕ → ℝ}
    (hM_pos : 0 < M) (hsub_int : ∀ k, Integrable (fun ω ↦ ‖subgradBlock P sched z estX estY k ω‖) μ)
    (hce : SubgradCEBound M P sched ℱ μ L z estX estY s v V₂)
    (hΨ_lim : Tendsto (fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ) atTop (𝓝 Φ_star))
    (hϑ : ϑ ∈ Set.Ico (1 / 2 : ℝ) 1) (ha : 0 < a)
    (hmono : Monotone Φ_seq) (hΦseq_lim : Tendsto Φ_seq atTop (𝓝 Φ_star))
    (hkl : KLStepHyp P μ z m₀ a ϑ Φ_seq)
    (hstrict : ∀ k ≥ m₀,
      Φ_seq (k + 1) < ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k + 1) ω ∂μ) :
    let p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
    let K₁ := convK1 p s V_Υ ρ
    let κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
    let Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε; let K₃ := convK3 p s V_Υ ρ κ ε Z
    let EΨ : ℕ → ℝ := fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ
    ∃ (M₀ : ℕ) (a' : ℝ), max (m₀ + 1) 4 ≤ M₀ ∧ 0 < a' ∧ Summable (d4Seq μ z) ∧
      (∀ m ≥ M₀, ∀ i ≥ m,
        ∑ k ∈ Finset.Icc m i, d4Seq μ z k ≤
          d4Seq μ z (m - 1) + (2 * Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (m - 1) +
            K₃ * (TauCeti.lojasiewiczProfile a' ϑ (EΨ m - Φ_seq m) -
              TauCeti.lojasiewiczProfile a' ϑ (EΨ (i + 1) - Φ_seq (i + 1)))) ∧
      (∀ m ≥ M₀,
        (∑' k, d4Seq μ z (m + k)) ≤
          d4Seq μ z (m - 1) + (2 * Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (m - 1) +
            (K₃ * (a' / (1 - ϑ)) * a' ^ ((1 - ϑ) / ϑ)) *
              (K₁ * d4Seq μ z (m - 1) + (2 * Real.sqrt s / ρ) * uSeq μ s v (m - 1)) ^
                ((1 - ϑ) / ϑ)) := by
  dsimp only; set p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
  set K₁ := convK1 p s V_Υ ρ
  set κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
  set K₂ := convK2 κ ε Z; set K₃ := convK3 p s V_Υ ρ κ ε Z
  set EΨ : ℕ → ℝ := fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ
  set C_seq : ℕ → ℝ := fun k ↦
    K₁ * d4Seq μ z k + (2 * Real.sqrt s / ρ) * (uSeq μ s v k - uSeq μ s v (k + 1))
  have hp_pos := subgradBoundConst_pos hM_pos hass41 hvr; have hκ_pos : 0 < κ := lyapKappa_pos hθ
  have hZ_pos : 0 < Z := lyapZ_pos hvr.V₁_nonneg hvr.V_Υ_nonneg hvr.ρ_mem.1 hε
  have hK₁_pos : 0 < K₁ := convK1_pos hp_pos hvr.ρ_mem.1
  have hK₂_pos : 0 < K₂ := convK2_pos hκ_pos hε hZ_pos
  have hK₃_pos : 0 < K₃ := convK3_pos hp_pos hvr.ρ_mem.1 hκ_pos hε hZ_pos
  obtain ⟨m₁, a', hm₀m₁, ha'_pos, hC_nn, hkl_lyap⟩ :=
    kl_shifted_lyapunov_case2 hass41 hrun hvr hobj_int hε hR_pos hθ hM_pos hsub_int hce hϑ ha hkl
      hstrict
  let φ : ℝ → ℝ := TauCeti.lojasiewiczProfile a' ϑ
  have hanti : Antitone EΨ := antitone_integral_lyapunovSeq hass41 hrun hvr hobj_int hε hR_pos hθ
  have hstep_d4 : ∀ k ≥ m₁, d4Seq μ z (k + 1) ≤ (1 / 2) * d4Seq μ z k +
      (Real.sqrt s / (K₁ * ρ)) * (uSeq μ s v k - uSeq μ s v (k + 1)) +
      (2 * K₁ / K₂) * (φ (EΨ (k + 1) - Φ_seq (k + 1)) - φ (EΨ (k + 2) - Φ_seq (k + 2))) := by
    intro k hk
    set r₁ := EΨ (k + 1) - Φ_seq (k + 1); set r₂ := EΨ (k + 2) - Φ_seq (k + 2)
    have hr₁_pos : 0 < r₁ := sub_pos.mpr (hstrict k (hm₀m₁.trans hk))
    have hdes := TauCeti.isDesingularizingOn_lojasiewiczProfile (η := r₁ + 1) (by linarith)
      ha'_pos ⟨by linarith [hϑ.1], hϑ.2⟩
    have hderiv_nn : 0 ≤ deriv φ r₁ := (hdes.deriv_pos ⟨hr₁_pos, by linarith⟩).le
    have hΔ_ge : deriv φ r₁ * (EΨ (k + 1) - EΨ (k + 2)) ≤ φ r₁ - φ r₂ :=
      (mul_le_mul_of_nonneg_left (by have := hmono (Nat.le_succ (k + 1)); dsimp only [r₁, r₂]
                                     linarith) hderiv_nn).trans
        (hdes.mul_sub_le_sub (sub_pos.mpr (hstrict (k + 1) (by omega))).le
          (by have := hanti (Nat.le_succ (k + 1)); have := hmono (Nat.le_succ (k + 1))
              dsimp only [r₁, r₂]; linarith) (by linarith) hr₁_pos)
    have hΔ_nn : 0 ≤ φ r₁ - φ r₂ :=
      (mul_nonneg hderiv_nn (sub_nonneg.mpr (hanti (Nat.le_succ (k + 1))))).trans hΔ_ge
    have hmul_C : EΨ (k + 1) - EΨ (k + 2) ≤ (φ r₁ - φ r₂) * C_seq k := by
      linarith [mul_le_mul_of_nonneg_right (hkl_lyap k hk)
        (sub_nonneg.mpr (hanti (Nat.le_succ (k + 1)))), mul_le_mul_of_nonneg_right hΔ_ge (hC_nn k)]
    have hlyap := integral_lyapunov_descent_step (ε := ε) hass41 hrun hvr hobj_int hR_pos (k + 1)
    set s4 := (deltaSeq μ z ((k + 1 : ℕ) + 1)) ^ 2 + (deltaSeq μ z (k + 1 : ℕ)) ^ 2 +
      (deltaSeq μ z (((k + 1 : ℕ) : ℤ) - 1)) ^ 2 + (deltaSeq μ z (((k + 1 : ℕ) : ℤ) - 2)) ^ 2
    have hK₂_le : K₂ * s4 ≤ (φ r₁ - φ r₂) * C_seq k := (mul_sum4_le
      (by dsimp only [K₂]; rw [convK2_def]; exact (min_le_left _ Z).trans (min_le_left κ ε))
      (by dsimp only [K₂]; rw [convK2_def]; exact (min_le_left _ Z).trans (min_le_right κ ε))
      (by dsimp only [K₂]; rw [convK2_def]; exact (min_le_left _ Z).trans (min_le_right κ ε))
      (by dsimp only [K₂]; rw [convK2_def]; exact min_le_right _ Z)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)).trans (hlyap.trans hmul_C)
    set x := C_seq k / (2 * K₁); set y := (2 * K₁ / K₂) * (φ r₁ - φ r₂)
    have hd4_sq : (d4Seq μ z (k + 1)) ^ 2 ≤ 4 * x * y := by
      have hdiv : s4 ≤ (φ r₁ - φ r₂) * C_seq k / K₂ := (le_div_iff₀ hK₂_pos).mpr (by linarith)
      have h4xy : 4 * ((φ r₁ - φ r₂) * C_seq k / K₂) = 4 * x * y := by
        dsimp only [x, y]; field_simp [hK₁_pos.ne', hK₂_pos.ne']
      linarith [add4_sq_le_four_mul (a := deltaSeq μ z ((k + 1 : ℕ) + 1))
        (b := deltaSeq μ z (k + 1 : ℕ)) (c := deltaSeq μ z (((k + 1 : ℕ) : ℤ) - 1))
        (d := deltaSeq μ z (((k + 1 : ℕ) : ℤ) - 2))]
    have hd4_le_xy : d4Seq μ z (k + 1) ≤ x + y :=
      (Real.sqrt_sq (d4Seq_nonneg μ z (k + 1))).symm.le.trans <| (Real.sqrt_le_sqrt (by
        linarith [sq_nonneg (x - y), show (x + y) ^ 2 = 4 * x * y + (x - y) ^ 2 by ring])).trans <|
          (Real.sqrt_sq (add_nonneg (div_nonneg (hC_nn k) (by positivity))
            (mul_nonneg (by positivity) hΔ_nn))).le
    have hx_eq : x = (1 / 2) * d4Seq μ z k +
        (Real.sqrt s / (K₁ * ρ)) * (uSeq μ s v k - uSeq μ s v (k + 1)) := by
      dsimp only [x, C_seq]; field_simp [hK₁_pos.ne', hvr.ρ_mem.1.ne']
    linarith
  let M₀ : ℕ := max (m₁ + 1) 4
  have hfin : ∀ m ≥ M₀, ∀ i ≥ m, ∑ k ∈ Finset.Icc m i, d4Seq μ z k ≤
      d4Seq μ z (m - 1) + (2 * Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (m - 1) +
        K₃ * (φ (EΨ m - Φ_seq m) - φ (EΨ (i + 1) - Φ_seq (i + 1))) := fun m hm i hmi ↦ by
    have hsum_step : ∑ k ∈ Finset.Icc m i, d4Seq μ z k ≤
        ∑ k ∈ Finset.Icc m i, ((1 / 2) * d4Seq μ z (k - 1) +
          (Real.sqrt s / (K₁ * ρ)) * (uSeq μ s v (k - 1) - uSeq μ s v k) +
          (2 * K₁ / K₂) * (φ (EΨ k - Φ_seq k) - φ (EΨ (k + 1) - Φ_seq (k + 1)))) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk_ge := (Finset.mem_Icc.mp hk).1
        have h := hstep_d4 (k - 1) (by dsimp only [M₀] at hm; omega)
        rwa [show k - 1 + 1 = k by dsimp only [M₀] at hm; omega,
          show k - 1 + 2 = k + 1 by dsimp only [M₀] at hm; omega] at h
    have hrhs_eq :
        ∑ k ∈ Finset.Icc m i, ((1 / 2) * d4Seq μ z (k - 1) +
          (Real.sqrt s / (K₁ * ρ)) * (uSeq μ s v (k - 1) - uSeq μ s v k) +
          (2 * K₁ / K₂) * (φ (EΨ k - Φ_seq k) - φ (EΨ (k + 1) - Φ_seq (k + 1)))) =
        (1 / 2) * ((∑ k ∈ Finset.Icc m i, d4Seq μ z k) + d4Seq μ z (m - 1) - d4Seq μ z i) +
          (Real.sqrt s / (K₁ * ρ)) * (uSeq μ s v (m - 1) - uSeq μ s v i) +
          (2 * K₁ / K₂) * (φ (EΨ m - Φ_seq m) - φ (EΨ (i + 1) - Φ_seq (i + 1))) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_Icc_shift_pred hmi, sum_Icc_pred_sub hmi, sum_Icc_sub_succ hmi]; ring
    rw [hrhs_eq] at hsum_step
    have hK₃_eq : K₃ = 2 * (2 * K₁ / K₂) := by dsimp only [K₃]; rw [convK3_def]; ring
    have hu_nn : 0 ≤ (Real.sqrt s / (K₁ * ρ)) * uSeq μ s v i :=
      mul_nonneg (div_nonneg (Real.sqrt_nonneg s) (mul_pos hK₁_pos hvr.ρ_mem.1).le) (uSeq_nonneg ..)
    rw [hK₃_eq]
    linarith [d4Seq_nonneg μ z i, show 2 * ((Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (m - 1)) =
      (2 * Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (m - 1) by ring,
      show 2 * (2 * K₁ / K₂) * (φ (EΨ m - Φ_seq m) - φ (EΨ (i + 1) - Φ_seq (i + 1))) =
        2 * ((2 * K₁ / K₂) * (φ (EΨ m - Φ_seq m) - φ (EΨ (i + 1) - Φ_seq (i + 1)))) by ring]
  have hφ_nn : ∀ j ≥ m₀, 0 ≤ φ (EΨ (j + 1) - Φ_seq (j + 1)) := fun j hj ↦ by
    have hr := sub_pos.mpr (hstrict j hj); dsimp only [φ]; rw [TauCeti.lojasiewiczProfile_of_pos hr]
    exact mul_nonneg (div_nonneg ha'_pos.le (by linarith [hϑ.2])) (Real.rpow_nonneg hr.le _)
  have hφ_lim0 : Tendsto (fun i ↦ φ (EΨ (i + 1) - Φ_seq (i + 1))) atTop (𝓝 0) := by
    have hr_lim : Tendsto (fun i ↦ EΨ (i + 1) - Φ_seq (i + 1)) atTop (𝓝 0) := by
      simpa only [sub_self] using
        ((tendsto_add_atTop_iff_nat 1).mpr hΨ_lim).sub ((tendsto_add_atTop_iff_nat 1).mpr hΦseq_lim)
    have hcont : Tendsto (fun r : ℝ ↦ a' / (1 - ϑ) * r ^ (1 - ϑ)) (𝓝 0) (𝓝 0) := by
      simpa only [Real.zero_rpow (by linarith [hϑ.2] : 1 - ϑ ≠ 0), mul_zero] using
        (Real.continuousAt_rpow_const (0 : ℝ) (1 - ϑ)
          (Or.inr (by linarith [hϑ.2]))).tendsto.const_mul (a' / (1 - ϑ))
    refine (hcont.comp hr_lim).congr' ?_
    filter_upwards [eventually_ge_atTop m₀] with i hi
    exact (TauCeti.lojasiewiczProfile_of_pos (sub_pos.mpr (hstrict i hi))).symm
  have hsum_d4 : Summable (d4Seq μ z) := by
    rw [← summable_nat_add_iff M₀]
    refine summable_of_sum_range_le (fun _ ↦ d4Seq_nonneg ..)
      (c := d4Seq μ z (M₀ - 1) + (2 * Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (M₀ - 1) +
        K₃ * φ (EΨ M₀ - Φ_seq M₀)) fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [Finset.range_zero, Finset.sum_empty]
      have hφM : 0 ≤ φ (EΨ M₀ - Φ_seq M₀) := by
        simpa only [show M₀ - 1 + 1 = M₀ by dsimp only [M₀]; omega] using
          hφ_nn (M₀ - 1) (by dsimp only [M₀]; omega)
      have := hvr.ρ_mem.1; have := d4Seq_nonneg μ z (M₀ - 1)
      have := uSeq_nonneg μ s v (M₀ - 1); positivity
    · rw [show ∑ k ∈ Finset.range N, d4Seq μ z (k + M₀) = ∑ k ∈ Finset.range N, d4Seq μ z (M₀ + k)
          from Finset.sum_congr rfl fun k _ ↦ by rw [add_comm],
        sum_range_shift_eq_Icc (d4Seq μ z) M₀ N hN]
      linarith [hfin M₀ le_rfl (M₀ + N - 1) (by omega),
        mul_nonneg hK₃_pos.le (hφ_nn (M₀ + N - 1) (by dsimp only [M₀]; omega))]
  have htail_rpow : ∀ m ≥ M₀, (∑' k, d4Seq μ z (m + k)) ≤
      d4Seq μ z (m - 1) + (2 * Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (m - 1) +
        (K₃ * (a' / (1 - ϑ)) * a' ^ ((1 - ϑ) / ϑ)) *
          (K₁ * d4Seq μ z (m - 1) + (2 * Real.sqrt s / ρ) * uSeq μ s v (m - 1)) ^
            ((1 - ϑ) / ϑ) := fun m hm ↦ by
    have htail : (∑' k, d4Seq μ z (m + k)) ≤
        d4Seq μ z (m - 1) + (2 * Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (m - 1) +
          K₃ * φ (EΨ m - Φ_seq m) := by
      have hsum_m : Summable (fun k ↦ d4Seq μ z (m + k)) :=
        ((summable_nat_add_iff m).mpr hsum_d4).congr fun k ↦ by simp only [add_comm k m]
      have h0 : Tendsto (fun N ↦ φ (EΨ (m + N + 1) - Φ_seq (m + N + 1))) atTop (𝓝 0) :=
        ((tendsto_add_atTop_iff_nat m).mpr hφ_lim0).congr fun N ↦ by simp only [add_comm N m]
      have hrhs := (tendsto_const_nhds (x := d4Seq μ z (m - 1) +
        (2 * Real.sqrt s / (K₁ * ρ)) * uSeq μ s v (m - 1))).add
        (((tendsto_const_nhds (x := φ (EΨ m - Φ_seq m))).sub h0).const_mul K₃)
      rw [sub_zero] at hrhs
      refine le_of_tendsto_of_tendsto (hsum_m.hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat 1)) hrhs (Eventually.of_forall fun N ↦ ?_)
      have hsum_eq := sum_range_shift_eq_Icc (d4Seq μ z) m (N + 1) (Nat.succ_pos N)
      rw [show m + (N + 1) - 1 = m + N by omega] at hsum_eq
      exact by simpa only [Function.comp_def, hsum_eq] using hfin m hm (m + N) (by omega)
    have hkl_m := hkl_lyap (m - 1) (by dsimp only [M₀] at hm; omega)
    rw [show m - 1 + 1 = m by dsimp only [M₀] at hm; omega] at hkl_m; set r := EΨ m - Φ_seq m
    have hr_pos : 0 < r := sub_pos.mpr <| by
      simpa only [show m - 1 + 1 = m by dsimp only [M₀] at hm; omega] using
        hstrict (m - 1) (by dsimp only [M₀] at hm; omega)
    set X := K₁ * d4Seq μ z (m - 1) + (2 * Real.sqrt s / ρ) * uSeq μ s v (m - 1)
    have hC_le_X : C_seq (m - 1) ≤ X := by
      dsimp only [C_seq, X]; have := hvr.ρ_mem.1; have := uSeq_nonneg μ s v (m - 1 + 1)
      linarith [show 0 ≤ (2 * Real.sqrt s / ρ) * uSeq μ s v (m - 1 + 1) by positivity]
    have hϑ_pos : 0 < ϑ := by linarith [hϑ.1]
    have hpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hr_pos ϑ).le
      ((rpow_le_of_one_le_deriv_mul hr_pos hϑ.2 hkl_m).trans
        (mul_le_mul_of_nonneg_left hC_le_X ha'_pos.le))
      (div_pos (by linarith [hϑ.2] : 0 < 1 - ϑ) hϑ_pos).le
    have hX_nn : 0 ≤ X := by
      dsimp only [X]; have := hvr.ρ_mem.1; have := d4Seq_nonneg μ z (m - 1)
      have := uSeq_nonneg μ s v (m - 1); positivity
    rw [← Real.rpow_mul hr_pos.le, mul_div_cancel₀ _ hϑ_pos.ne',
      Real.mul_rpow ha'_pos.le hX_nn] at hpow
    have hφ_le : K₃ * φ r ≤ (K₃ * (a' / (1 - ϑ)) * a' ^ ((1 - ϑ) / ϑ)) * X ^ ((1 - ϑ) / ϑ) := by
      dsimp only [φ]; rw [TauCeti.lojasiewiczProfile_of_pos hr_pos]
      linarith [mul_le_mul_of_nonneg_left hpow
        (mul_nonneg hK₃_pos.le (div_nonneg ha'_pos.le (by linarith [hϑ.2] : 0 ≤ 1 - ϑ)))]
    linarith
  exact ⟨M₀, a', by dsimp only [M₀]; omega, ha'_pos, hsum_d4, hfin, htail_rpow⟩

/-- Summary of the stationary regime where `𝔼 Ψ_{k₀ + 1} ≤ Φ_seq (k₀ + 1)`. -/
theorem stationary_case_summary [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    {Φ_star : ℝ} {m₀ k₀ : ℕ} {Φ_seq : ℕ → ℝ}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hΨ_lim : Tendsto (fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ) atTop (𝓝 Φ_star))
    (hmono : Monotone Φ_seq) (hΦseq_le : ∀ k > m₀, Φ_seq k ≤ Φ_star) (hk₀ : m₀ ≤ k₀)
    (hle₀ : ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k₀ + 1) ω ∂μ ≤ Φ_seq (k₀ + 1)) :
    (∀ j ≥ k₀ + 1, ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε j ω ∂μ = Φ_star) ∧
    (∀ j ≥ k₀ + 1, Φ_seq j = Φ_star) ∧ (∀ j ≥ k₀ + 1, deltaSeq μ z ((j : ℤ) + 1) = 0) ∧
    Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) ∧
    Summable (fun k ↦ Real.sqrt (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) ∧
    (∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ z k ω) atTop (𝓝 (zStar ω))) ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      (∀ j ≥ k₀ + 1, ∫ ω, ‖z j ω - zStar ω‖ ∂μ = 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖z k ω - zStar ω‖ ∂μ) atTop (𝓝 0)) := by
  set EΨ : ℕ → ℝ := fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ
  have hanti : Antitone EΨ := antitone_integral_lyapunovSeq hass41 hrun hvr hobj_int hε hR_pos hθ
  have hΦstar_le : ∀ k, Φ_star ≤ EΨ k := fun k ↦
    le_of_tendsto hΨ_lim (eventually_atTop.mpr ⟨k, fun _ hj ↦ hanti hj⟩)
  have hEΨ_eq : ∀ j ≥ k₀ + 1, EΨ j = Φ_star := fun j hj ↦
    le_antisymm ((hanti hj).trans (hle₀.trans (hΦseq_le (k₀ + 1) (by omega)))) (hΦstar_le j)
  have hΦseq_eq : ∀ j ≥ k₀ + 1, Φ_seq j = Φ_star := fun j hj ↦
    le_antisymm (hΦseq_le j (by omega)) ((hΦstar_le (k₀ + 1)).trans (hle₀.trans (hmono hj)))
  have hδ_zero : ∀ j ≥ k₀ + 1, deltaSeq μ z ((j : ℤ) + 1) = 0 := fun j hj ↦ by
    have hd := integral_lyapunov_descent_step (ε := ε) hass41 hrun hvr hobj_int hR_pos j
    have hE1 : ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε j ω ∂μ = Φ_star := hEΨ_eq j hj
    have hE2 : ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (j + 1) ω ∂μ = Φ_star :=
      hEΨ_eq (j + 1) (by omega)
    rw [hE1, hE2, sub_self] at hd; have := lyapKappa_pos hθ
    have := lyapZ_pos (L := L) (γ₁ := sched.γ₁) (γ₂ := sched.γ₂)
      hvr.V₁_nonneg hvr.V_Υ_nonneg hvr.ρ_mem.1 hε
    exact sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (deltaSeq μ z ((j : ℤ) + 1)), sq_nonneg (deltaSeq μ z j),
        sq_nonneg (deltaSeq μ z ((j : ℤ) - 1)), sq_nonneg (deltaSeq μ z ((j : ℤ) - 2))])
  have hsum_L2 : Summable (fun k ↦ Real.sqrt (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) :=
    summable_of_ne_finset_zero (s := Finset.range (k₀ + 1)) fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; rw [← deltaSeq_succ_eq μ z k]; exact hδ_zero k hk
  have hsum_L1 : Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [deltaSeq_succ_eq] using integral_diff_norm_le_delta hvr k) hsum_L2
  obtain ⟨zStar, hsm, hae_lim, hae_crit, htail, hL1_lim⟩ :=
    exists_limit_critical_of_summable_L1 hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hsum_L1
  refine ⟨hEΨ_eq, hΦseq_eq, hδ_zero, hsum_L1, hsum_L2,
    ⟨zStar, hsm, hae_lim, hae_crit, fun j hj ↦ ?_, hL1_lim⟩⟩
  have hterm0 : ∀ k, ∫ ω, ‖z (j + k + 1) ω - z (j + k) ω‖ ∂μ = 0 := fun k ↦
    le_antisymm ((integral_diff_norm_le_delta hvr (j + k)).trans_eq (hδ_zero (j + k) (by omega)))
      (integral_nonneg fun _ ↦ norm_nonneg _)
  exact le_antisymm ((htail j).trans_eq (by simp only [hterm0, tsum_zero]))
    (integral_nonneg fun _ ↦ norm_nonneg _)

/-- **Theorem 4.1 (`\label{th30}`, parts (i) and (ii))**: under Lemma 4.3 and the expectation KŁ
property with exponent `ϑ ∈ [0, 1)`, the STiBPALM iterate sequence has finite `L¹` and `L²` length,
satisfies the repaired finite-horizon bound `(3.16)` with desingularizing profile `φ`, and converges
almost surely and in `L¹` to a strongly measurable critical point `zStar` of `P.fullObj`. -/
theorem theorem41_finite_length [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    {Φ_star ϑ : ℝ} (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    (hkl : HasExpectationKLExponent P μ z Φ_star ϑ) :
    Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) ∧
    Summable (fun k ↦ Real.sqrt (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) ∧
    (∃ M > 0, ∃ (m : ℕ) (a' : ℝ) (Φ_seq : ℕ → ℝ),
      let p := subgradBoundConst M L P.η₁ P.η₂ sched.γ₁ sched.γ₂ sched.α₁ sched.α₂ V₂
      let K₁ := convK1 p s V_Υ ρ
      let κ := lyapKappa (min P.θ₁ P.θ₂) L sched.α₁ sched.α₂ V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε
      let Z := lyapZ L V₁ V_Υ ρ sched.γ₁ sched.γ₂ ε; let K₃ := convK3 p s V_Υ ρ κ ε Z
      let ϑ' := max ϑ (1 / 2)
      let EΨ : ℕ → ℝ := fun k ↦ ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε k ω ∂μ
      4 ≤ m ∧ 0 < a' ∧ Monotone Φ_seq ∧ Tendsto Φ_seq atTop (𝓝 Φ_star) ∧
      ∀ i ≥ m,
        ∑ k ∈ Finset.Icc m i,
          ((∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) + (∫ ω, ‖z k ω - z (k - 1) ω‖ ∂μ) +
            (∫ ω, ‖z (k - 1) ω - z (k - 2) ω‖ ∂μ) + (∫ ω, ‖z (k - 2) ω - z (k - 3) ω‖ ∂μ)) ≤
        Real.sqrt (∫ ω, ‖z m ω - z (m - 1) ω‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖z (m - 1) ω - z (m - 2) ω‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖z (m - 2) ω - z (m - 3) ω‖ ^ 2 ∂μ) +
          Real.sqrt (∫ ω, ‖z (m - 3) ω - z (m - 4) ω‖ ^ 2 ∂μ) +
          (2 * Real.sqrt s / (K₁ * ρ)) * Real.sqrt (∫ ω, vUpsilon s v (m - 1) ω ∂μ) +
          K₃ * (TauCeti.lojasiewiczProfile a' ϑ' (EΨ m - Φ_seq m) -
            TauCeti.lojasiewiczProfile a' ϑ' (EΨ (i + 1) - Φ_seq (i + 1)))) ∧
    (∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ z k ω) atTop (𝓝 (zStar ω))) ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      Tendsto (fun k ↦ ∫ ω, ‖z k ω - zStar ω‖ ∂μ) atTop (𝓝 0)) := by
  obtain ⟨hΨ_lim, M, hM_pos, hce⟩ :=
    extract_subgrad_and_lyap_lim hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim
  set ϑ' : ℝ := max ϑ (1 / 2)
  have hkl' : HasExpectationKLExponent P μ z Φ_star ϑ' := by
    rcases le_or_gt ϑ (1 / 2) with hle | hgt
    · rw [show ϑ' = 1 / 2 from max_eq_right hle]; exact hkl.to_exponent_half hle hΦ_lim
    · rw [show ϑ' = ϑ from max_eq_left hgt.le]; exact hkl
  have hϑ' : ϑ' ∈ Set.Ico (1 / 2 : ℝ) 1 :=
    ⟨le_max_right ϑ (1 / 2), max_lt (hasExpectationKLExponent_iff.mp hkl).1.2 (by norm_num)⟩
  rcases hasExpectationKLExponent_iff.mp hkl' with
    ⟨_, m₀, a, Φ_seq, ha, hmono, hΦseq_lim, hΦseq_le, hkl_body⟩
  have hL1_le_d4 : ∀ k ≥ 4,
      (∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) + (∫ ω, ‖z k ω - z (k - 1) ω‖ ∂μ) +
        (∫ ω, ‖z (k - 1) ω - z (k - 2) ω‖ ∂μ) + (∫ ω, ‖z (k - 2) ω - z (k - 3) ω‖ ∂μ) ≤
        d4Seq μ z k := fun k hk ↦ by
    have hstep : ∀ (a b : ℕ) (j : ℤ), a = b + 1 → j = (b : ℤ) + 1 →
        ∫ ω, ‖z a ω - z b ω‖ ∂μ ≤ deltaSeq μ z j := fun a b j h1 h2 ↦
      h1 ▸ h2 ▸ integral_diff_norm_le_delta hvr b
    dsimp only [d4Seq]
    linarith [integral_diff_norm_le_delta hvr k, hstep k (k - 1) k (by omega) (by omega),
      hstep (k - 1) (k - 2) ((k : ℤ) - 1) (by omega) (by omega),
      hstep (k - 2) (k - 3) ((k : ℤ) - 2) (by omega) (by omega)]
  by_cases hstat : ∃ k₀ ≥ m₀,
      ∫ ω, lyapunovSeq P sched L z s v V₁ V_Υ ρ ε (k₀ + 1) ω ∂μ ≤ Φ_seq (k₀ + 1)
  · obtain ⟨k₀, hk₀, hle₀⟩ := hstat
    obtain ⟨hEΨ_eq, hΦseq_eq, hδ_zero, hsum_L1, hsum_L2,
      ⟨zStar, hsm, hae_lim, hae_crit, _, hL1⟩⟩ :=
      stationary_case_summary hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΨ_lim hmono hΦseq_le
        hk₀ hle₀
    refine ⟨hsum_L1, hsum_L2, ⟨M, hM_pos, max (k₀ + 5) 4, 1, Φ_seq, le_max_right _ _,
      zero_lt_one, hmono, hΦseq_lim, fun i hi ↦ ?_⟩, ⟨zStar, hsm, hae_lim, hae_crit, hL1⟩⟩
    set m := max (k₀ + 5) 4
    have hnn : ∀ a b : ℕ, 0 ≤ ∫ ω, ‖z a ω - z b ω‖ ∂μ := fun _ _ ↦
      integral_nonneg fun _ ↦ norm_nonneg _
    have hlhs0 : ∑ k ∈ Finset.Icc m i,
        ((∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) + (∫ ω, ‖z k ω - z (k - 1) ω‖ ∂μ) +
          (∫ ω, ‖z (k - 1) ω - z (k - 2) ω‖ ∂μ) + (∫ ω, ‖z (k - 2) ω - z (k - 3) ω‖ ∂μ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkm := (Finset.mem_Icc.mp hk).1
        have hdz : ∀ (b : ℕ) (j : ℤ), k₀ + 1 ≤ b → j = (b : ℤ) + 1 → deltaSeq μ z j = 0 :=
          fun b j hb hj ↦ hj ▸ hδ_zero b hb
        have hd0 : d4Seq μ z k = 0 := by
          dsimp only [d4Seq]
          linarith [hδ_zero k (by dsimp only [m] at hkm; omega),
            hdz (k - 1) k (by dsimp only [m] at hkm; omega) (by dsimp only [m] at hkm; omega),
            hdz (k - 2) ((k : ℤ) - 1) (by dsimp only [m] at hkm; omega)
              (by dsimp only [m] at hkm; omega),
            hdz (k - 3) ((k : ℤ) - 2) (by dsimp only [m] at hkm; omega)
              (by dsimp only [m] at hkm; omega)]
        linarith [hL1_le_d4 k (by dsimp only [m] at hkm; omega),
          hnn (k + 1) k, hnn k (k - 1), hnn (k - 1) (k - 2), hnn (k - 2) (k - 3)]
    dsimp only
    rw [hlhs0, hEΨ_eq m (by dsimp only [m]; omega), hΦseq_eq m (by dsimp only [m]; omega), sub_self,
      hEΨ_eq (i + 1) (by dsimp only [m] at hi; omega),
      hΦseq_eq (i + 1) (by dsimp only [m] at hi; omega), sub_self, sub_self, mul_zero, add_zero]
    have := convK1_pos (s := s) (V_Υ := V_Υ) (subgradBoundConst_pos hM_pos hass41 hvr) hvr.ρ_mem.1
    have := hvr.ρ_mem.1; positivity
  · push Not at hstat
    obtain ⟨M₀, a', hM₀_ge, ha'_pos, hsum_d4, hfin, _⟩ :=
      kl_telescoping_case2 hass41 hrun hvr hobj_int hε hR_pos hθ hM_pos
        (integrable_norm_subgradBlock hass41 hrun hvr hbdd) hce hΨ_lim hϑ' ha hmono hΦseq_lim
        hkl_body hstat
    obtain ⟨hsum_L1, hsum_L2, zStar, hsm, hae_lim, hae_crit, _, hL1⟩ :=
      sum_L1_and_limit_of_summable_d4 hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hsum_d4
    have h4M : 4 ≤ M₀ := (le_max_right _ _).trans hM₀_ge
    have hd4_eq : d4Seq μ z (M₀ - 1) =
        Real.sqrt (∫ ω, ‖z M₀ ω - z (M₀ - 1) ω‖ ^ 2 ∂μ) +
        Real.sqrt (∫ ω, ‖z (M₀ - 1) ω - z (M₀ - 2) ω‖ ^ 2 ∂μ) +
        Real.sqrt (∫ ω, ‖z (M₀ - 2) ω - z (M₀ - 3) ω‖ ^ 2 ∂μ) +
        Real.sqrt (∫ ω, ‖z (M₀ - 3) ω - z (M₀ - 4) ω‖ ^ 2 ∂μ) := by
      have heq : ∀ (a b : ℕ) (j : ℤ), a = b + 1 → j = (b : ℤ) + 1 →
          deltaSeq μ z j = Real.sqrt (∫ ω, ‖z a ω - z b ω‖ ^ 2 ∂μ) := fun a b j h1 h2 ↦
        h1 ▸ h2 ▸ deltaSeq_succ_eq μ z b
      dsimp only [d4Seq]
      rw [heq M₀ (M₀ - 1) (((M₀ - 1 : ℕ) : ℤ) + 1) (by omega) rfl,
        heq (M₀ - 1) (M₀ - 2) (M₀ - 1 : ℕ) (by omega) (by omega),
        heq (M₀ - 2) (M₀ - 3) (((M₀ - 1 : ℕ) : ℤ) - 1) (by omega) (by omega),
        heq (M₀ - 3) (M₀ - 4) (((M₀ - 1 : ℕ) : ℤ) - 2) (by omega) (by omega)]
    refine ⟨hsum_L1, hsum_L2, ⟨M, hM_pos, M₀, a', Φ_seq, h4M, ha'_pos,
      hmono, hΦseq_lim, fun i hi ↦ ?_⟩, ⟨zStar, hsm, hae_lim, hae_crit, hL1⟩⟩
    exact (Finset.sum_le_sum fun k hk ↦ hL1_le_d4 k (h4M.trans (Finset.mem_Icc.mp hk).1)).trans
      (by simpa only [hd4_eq] using hfin M₀ le_rfl i hi)

/-! ### 4. Unconditional Finite-Space Corollary (Theorem 4.1) -/

/-- Unconditional Theorem 4.1 on finite probability spaces under pointwise KŁ exponent `ϑ`. -/
theorem theorem41_finite_length_of_fintype [FiniteDimensional ℝ Ex] [FiniteDimensional ℝ Ey]
    [Finite Ω] [MeasurableSingletonClass Ω] {Φ_star ϑ : ℝ}
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ k ω, ‖z k ω‖ ≤ R)
    (hΦ_lim : Tendsto (fun k ↦ ∫ ω, (P.fullObj (z k ω)).toReal ∂μ) atTop (𝓝 Φ_star))
    (hkl : ∀ ω, μ {ω} ≠ 0 → ∀ zStar ∈ PaperLib.Optimization.omegaLimitSet (fun k ↦ z k ω),
      HasKLExponentAt P.fullObj zStar ϑ) :
    Summable (fun k ↦ ∫ ω, ‖z (k + 1) ω - z k ω‖ ∂μ) ∧
    Summable (fun k ↦ Real.sqrt (∫ ω, ‖z (k + 1) ω - z k ω‖ ^ 2 ∂μ)) ∧
    (∃ zStar : Ω → BlockSpace Ex Ey, StronglyMeasurable zStar ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ z k ω) atTop (𝓝 (zStar ω))) ∧
      (∀ᵐ ω ∂μ, (0 : BlockSpace Ex Ey →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff P.fullObj (zStar ω)) ∧
      Tendsto (fun k ↦ ∫ ω, ‖z k ω - zStar ω‖ ∂μ) atTop (𝓝 0)) := by
  have h := theorem41_finite_length hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim
    (hasExpectationKLExponent_of_fintype hass41 hrun hvr hobj_int hε hR_pos hθ hbdd hΦ_lim hkl)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end ConvergenceTheorems

end ConvergenceMain

end Papers.arxiv_2307_05287
