module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prin Phunyaphibarn, Junghyun Lee, Bohan
   Wang, Huishuai Zhang, Chulhee Yun, "Gradient Descent with Polyak's Momentum Finds Flatter
   Minima via Large Catapults", arXiv:2311.15051 (v1), https://arxiv.org/abs/2311.15051v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2311_15051.ToyRecurrence

import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polyak Heavy-Ball Asymptotic Upper Bound and Crossing Finiteness for `arXiv:2311.15051v1`

Threshold-crossing finiteness (`τ_u < ∞`) via an elementary quartic Lyapunov invariant, the
finite-horizon contraction inequality and `τ_u'(N)` crossing-time dichotomy, the asymptotic upper
bound `u_∞ ≤ ū_∞ = C_u / (1 + η C_v)` and sharpness-reduction lower bound, the summability bridge
for `C_v`, and intended-domain non-vacuity and boundary benchmarks from Prin Phunyaphibarn,
Junghyun Lee, Bohan Wang, Huishuai Zhang, and Chulhee Yun, *Gradient Descent with Polyak's Momentum
Finds Flatter Minima via Large Catapults* (`arXiv:2311.15051v1`).

## Main declarations

- `Papers.arxiv_2311_15051.uInf_sq_lt_of_tauZero_eq_top`,
  `Papers.arxiv_2311_15051.tauU_lt_top`, `Papers.arxiv_2311_15051.one_le_tauUNat`: strict
  sub-threshold limit `u_∞^2 < (2 - ε) / η` and finiteness/positivity of `τ_u` for all `β ∈ [0, 1)`.
- `Papers.arxiv_2311_15051.coeffCu_eq_add_momentum`,
  `Papers.arxiv_2311_15051.uSeq_sub_uSeq_tauUNat`,
  `Papers.arxiv_2311_15051.uSeq_contraction_coeffCvPartial`,
  `Papers.arxiv_2311_15051.tauUPrime`,
  `Papers.arxiv_2311_15051.uSeq_bounds_of_tauUPrime_eq_top`,
  `Papers.arxiv_2311_15051.uSeq_le_of_tauUPrime_lt_top`,
  `Papers.arxiv_2311_15051.uInf_le_coeffCu_div_coeffCvPartial`: momentum decomposition of `C_u`,
  telescoping identity, finite-horizon contraction, `τ_u'(N)` dichotomy, and partial-sum bound.
- `Papers.arxiv_2311_15051.uInf_le_uBarInf`, `Papers.arxiv_2311_15051.uBarInf_nonneg`,
  `Papers.arxiv_2311_15051.sq_sub_uBarInf_sq_le_sharpnessDropInf`,
  `Papers.arxiv_2311_15051.summable_vSeq_sq_from_tauUNat_of_uInf_pos`,
  `Papers.arxiv_2311_15051.uBarInf_eq_div_tsum_of_uInf_pos`,
  `Papers.arxiv_2311_15051.uInf_eq_zero_and_uBarInf_eq_zero_of_not_summable`: asymptotic upper
  bound `u_∞ ≤ ū_∞`, sharpness-drop lower bound, and convergent/divergent `C_v` characterization.
- `Papers.arxiv_2311_15051.tauU_zero_init`, `Papers.arxiv_2311_15051.convergent_cv_benchmark`,
  `Papers.arxiv_2311_15051.positive_momentum_phb_benchmark`,
  `Papers.arxiv_2311_15051.divergent_cv_benchmark`,
  `Papers.arxiv_2311_15051.overshoot_dead_neuron_benchmark`: boundary check at `v₀ = 0`,
  convergent GD and strictly-positive-momentum PHB (`0 < β < 1`) trajectories with `τ₀ = ∞`,
  divergent-`C_v` trajectory, and overshooting dead-neuron witness.

## Source correspondence

- `005ToyExample.tex:125-128, 151`: `uInf_sq_lt_of_tauZero_eq_top`,
  `tauU_lt_top`, `one_le_tauUNat`, `uInf_le_coeffCu`, `coeffCu_nonneg`, `coeffCu_le_uSeq_tauUNat`,
  `coeffCu_eq_add_momentum`.
- `901ToyTheory.tex:39-73`: `coeffCvPartial_nonneg`,
  `uSeq_sub_uSeq_tauUNat`, `uSeq_sub_beta_le_coeffCvPartial`, `uSeq_contraction_coeffCvPartial`,
  `tauUPrime`, `tauUPrimeNat`, `uSeq_bounds_of_tauUPrime_eq_top`, `uSeq_le_of_tauUPrime_lt_top`,
  `uInf_le_coeffCu_div_coeffCvPartial`.
- `005ToyExample.tex:134-147`: `uInf_le_uBarInf`,
  `uBarInf_nonneg`, `sq_sub_uBarInf_sq_le_sharpnessDropInf`,
  `summable_vSeq_sq_from_tauUNat_of_uInf_pos`, `coeffCvENN_ne_top_iff_summable`,
  `uBarInf_eq_div_tsum_of_summable`, `uBarInf_eq_div_tsum_of_uInf_pos`,
  `uInf_eq_zero_and_uBarInf_eq_zero_of_not_summable`.
- `005ToyExample.tex:26, 118-120, 134-147` and `902Experiments.tex:69-82`: `uSeq_zero_init`,
  `vSeq_zero_init`, `tauU_zero_init`,
  `convergent_cv_benchmark`, `positive_momentum_phb_benchmark`, `divergent_cv_benchmark`,
  `overshoot_dead_neuron_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15051

open Filter Topology
open scoped ENNReal

/-! ### Momentum-Adjusted Sequence, `v`-Summability, and Threshold-Crossing Finiteness -/

private noncomputable def uTilde (η β u₀ v₀ : ℝ) (t : ℕ) : ℝ :=
  (uSeq η β u₀ v₀ t - β * uPrev η β u₀ v₀ t) / (1 - β)

private lemma uTilde_zero {η β : ℝ} (hβ1 : β < 1) (u₀ v₀ : ℝ) : uTilde η β u₀ v₀ 0 = u₀ := by
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  simp only [uTilde, uSeq_zero, uPrev_zero]
  field_simp [h1b]

private lemma uTilde_le_uSeq {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (u₀ v₀ : ℝ) (t : ℕ) : uTilde η β u₀ v₀ t ≤ uSeq η β u₀ v₀ t := by
  have hup : uSeq η β u₀ v₀ t ≤ uPrev η β u₀ v₀ t := by
    cases t with
    | zero => simp
    | succ k => rw [uPrev_succ]; exact uSeq_antitone hη hβ0 u₀ v₀ (Nat.le_succ k)
  dsimp [uTilde]
  rw [div_le_iff₀ (sub_pos.mpr hβ1)]
  nlinarith

private lemma uTilde_sub_succ {η β : ℝ} (hβ1 : β < 1) {u₀ v₀ : ℝ}
    (htau0 : tauZero η β u₀ v₀ = ⊤) (t : ℕ) :
    uTilde η β u₀ v₀ t - uTilde η β u₀ v₀ (t + 1) =
      η * (1 + β) / (1 - β) * uSeq η β u₀ v₀ t * (vSeq η β u₀ v₀ t) ^ 2 := by
  have hu : 0 ≤ uSeq η β u₀ v₀ t := (tauZero_eq_top_iff η β u₀ v₀).mp htau0 t
  have hstep := uSeq_succ_sub η β u₀ v₀ t
  simp only [hu, ↓reduceIte, mul_one] at hstep
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  dsimp [uTilde]
  rw [uPrev_succ]
  field_simp [h1b]
  linarith

private lemma uTilde_antitone {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u₀ v₀ : ℝ} (htau0 : tauZero η β u₀ v₀ = ⊤) : Antitone (uTilde η β u₀ v₀) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have hdiff := uTilde_sub_succ hβ1 htau0 t
  have hu : 0 ≤ uSeq η β u₀ v₀ t := (tauZero_eq_top_iff η β u₀ v₀).mp htau0 t
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hnn : 0 ≤ η * (1 + β) / (1 - β) * uSeq η β u₀ v₀ t * (vSeq η β u₀ v₀ t) ^ 2 := by positivity
  linarith

private lemma tendsto_uTilde_uInf {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (u₀ v₀ : ℝ) :
    Tendsto (uTilde η β u₀ v₀) atTop (𝓝 (uInf η β u₀ v₀)) := by
  have hu := tendsto_uSeq_uInf hη hβ0 hβ1 u₀ v₀
  have hup : Tendsto (uPrev η β u₀ v₀) atTop (𝓝 (uInf η β u₀ v₀)) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa [uPrev_succ] using hu
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hlim : (uInf η β u₀ v₀ - β * uInf η β u₀ v₀) / (1 - β) = uInf η β u₀ v₀ := by
    field_simp [h1b]
  rw [← hlim]
  exact (hu.sub (tendsto_const_nhds.mul hup)).div_const (1 - β)

private lemma uInf_le_uTilde {η β : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u₀ v₀ : ℝ} (htau0 : tauZero η β u₀ v₀ = ⊤) (t : ℕ) :
    uInf η β u₀ v₀ ≤ uTilde η β u₀ v₀ t :=
  le_of_tendsto (tendsto_uTilde_uInf hη hβ0 hβ1 u₀ v₀)
    ((eventually_ge_atTop t).mono fun _ hn ↦ uTilde_antitone hη hβ0 hβ1 htau0 hn)

private lemma summable_vSeq_sq_of_uInf_pos {η β : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {u₀ v₀ : ℝ} (htau0 : tauZero η β u₀ v₀ = ⊤) (hpos : 0 < uInf η β u₀ v₀) :
    Summable (fun t : ℕ ↦ (vSeq η β u₀ v₀ t) ^ 2) := by
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  let c : ℝ := η * (1 + β) / (1 - β) * uInf η β u₀ v₀
  have hc : 0 < c := by positivity
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := (u₀ - uInf η β u₀ v₀) / c) fun T ↦ ?_
  rw [le_div_iff₀ hc, mul_comm _ c]
  have htele : ∑ t ∈ Finset.range T, (uTilde η β u₀ v₀ t - uTilde η β u₀ v₀ (t + 1)) =
      uTilde η β u₀ v₀ 0 - uTilde η β u₀ v₀ T := by
    induction T with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : c * ∑ t ∈ Finset.range T, (vSeq η β u₀ v₀ t) ^ 2 ≤
      ∑ t ∈ Finset.range T, (uTilde η β u₀ v₀ t - uTilde η β u₀ v₀ (t + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [uTilde_sub_succ hβ1 htau0 t]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (uInf_le_uSeq hη.le hβ0 hβ1 u₀ v₀ t) (by positivity))
      (sq_nonneg _)
  rw [htele, uTilde_zero hβ1] at hsum
  linarith [uInf_le_uTilde hη.le hβ0 hβ1 htau0 T]

private noncomputable def lyapW (η β u₀ v₀ : ℝ) (t : ℕ) : ℝ :=
  (vSeq η β u₀ v₀ t) ^ 2 - β * (vPrev η β u₀ v₀ t) ^ 2

private noncomputable def lyapG (η z : ℝ) : ℝ := (η / 4) * z ^ 4 - z ^ 2

private lemma lyapW_succ_sub_ge {η β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {u₀ v₀ : ℝ}
    (htau0 : tauZero η β u₀ v₀ = ⊤) (t : ℕ) :
    (1 - β) * (uSeq η β u₀ v₀ t * (η * (uSeq η β u₀ v₀ t) ^ 2 - 2)) *
        (uTilde η β u₀ v₀ t - uTilde η β u₀ v₀ (t + 1)) ≤
      lyapW η β u₀ v₀ (t + 1) - lyapW η β u₀ v₀ t := by
  have hu : 0 ≤ uSeq η β u₀ v₀ t := (tauZero_eq_top_iff η β u₀ v₀).mp htau0 t
  have hv := vSeq_succ η β u₀ v₀ t
  simp only [hu, ↓reduceIte, mul_one] at hv
  have hv_rec : vSeq η β u₀ v₀ (t + 1) + β * vPrev η β u₀ v₀ t =
      (1 + β) * (1 - η * (uSeq η β u₀ v₀ t) ^ 2) * vSeq η β u₀ v₀ t := by linear_combination hv
  let a := vSeq η β u₀ v₀ (t + 1)
  let b := vPrev η β u₀ v₀ t
  have hcs : (1 + β) * ((1 + β) * (1 - η * (uSeq η β u₀ v₀ t) ^ 2) ^ 2 *
      (vSeq η β u₀ v₀ t) ^ 2) ≤ (1 + β) * (a ^ 2 + β * b ^ 2) := by
    have hid : (1 + β) * (a ^ 2 + β * b ^ 2) - (a + β * b) ^ 2 = β * (a - b) ^ 2 := by ring
    have hnn : 0 ≤ β * (a - b) ^ 2 := mul_nonneg hβ0 (sq_nonneg _)
    have hsq : (a + β * b) ^ 2 = (1 + β) * ((1 + β) * (1 - η * (uSeq η β u₀ v₀ t) ^ 2) ^ 2 *
        (vSeq η β u₀ v₀ t) ^ 2) := by dsimp [a, b]; rw [hv_rec]; ring
    linarith
  have hab := le_of_mul_le_mul_left hcs (by linarith : 0 < 1 + β)
  have hw_eq : lyapW η β u₀ v₀ (t + 1) - lyapW η β u₀ v₀ t =
      a ^ 2 + β * b ^ 2 - (1 + β) * (vSeq η β u₀ v₀ t) ^ 2 := by
    dsimp [lyapW, a, b]; rw [vPrev_succ]; ring
  have hrhs_eq : (1 + β) * (1 - η * (uSeq η β u₀ v₀ t) ^ 2) ^ 2 * (vSeq η β u₀ v₀ t) ^ 2 -
      (1 + β) * (vSeq η β u₀ v₀ t) ^ 2 =
      (1 - β) * (uSeq η β u₀ v₀ t * (η * (uSeq η β u₀ v₀ t) ^ 2 - 2)) *
        (η * (1 + β) / (1 - β) * uSeq η β u₀ v₀ t * (vSeq η β u₀ v₀ t) ^ 2) := by
    field_simp [sub_ne_zero.mpr hβ1.ne']; ring
  rw [uTilde_sub_succ hβ1 htau0 t, hw_eq]
  linarith

private lemma lyapG_step_le {η x y u : ℝ} (hη : 0 < η) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hyx : y ≤ x) (hxu : x ≤ u) (hx1 : 1 ≤ η * x ^ 2) (hy1 : 1 ≤ η * y ^ 2) :
    lyapG η x - lyapG η y ≤ u * (η * u ^ 2 - 2) * (x - y) := by
  have hcubic : x * (η * x ^ 2 - 2) ≤ u * (η * u ^ 2 - 2) := by
    have hid : u * (η * u ^ 2 - 2) - x * (η * x ^ 2 - 2) =
        (u - x) * (η * (u ^ 2 + u * x + x ^ 2) - 2) := by ring
    have hux : 0 ≤ u * x := mul_nonneg (hx0.trans hxu) hx0
    have hx2 : x ^ 2 ≤ u ^ 2 := by nlinarith
    have hsum : 2 ≤ η * (u ^ 2 + u * x + x ^ 2) := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hxu) (sub_nonneg.mpr hsum)]
  have hquart : lyapG η x - lyapG η y ≤ x * (η * x ^ 2 - 2) * (x - y) := by
    have hid : x * (η * x ^ 2 - 2) * (x - y) - (lyapG η x - lyapG η y) =
        (x - y) ^ 2 * ((η / 4) * (3 * x ^ 2 + 2 * x * y + y ^ 2) - 1) := by dsimp [lyapG]; ring
    have hxy : 0 ≤ η * (x * y) := mul_nonneg hη.le (mul_nonneg hx0 hy0)
    have hbr : 0 ≤ (η / 4) * (3 * x ^ 2 + 2 * x * y + y ^ 2) - 1 := by linarith
    nlinarith [mul_nonneg (sq_nonneg (x - y)) hbr]
  exact hquart.trans (mul_le_mul_of_nonneg_right hcubic (sub_nonneg.mpr hyx))

/-- Whenever `τ₀ = ∞` and `v₀ ≠ 0` with `η > 0`, `β ∈ [0, 1)`, and `ε ∈ (0, 1)`, the asymptotic
limit `u_∞` satisfies `u_∞^2 < (2 - ε) / η`. -/
theorem uInf_sq_lt_of_tauZero_eq_top {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    (uInf η β (unstableInitU η ε) v₀) ^ 2 < (2 - ε) / η := by
  let u₀ := unstableInitU η ε
  by_contra! hge
  have huInf_nn : 0 ≤ uInf η β u₀ v₀ := uInf_nonneg_of_tauZero_eq_top htau0
  have hthr_pos : 0 < (2 - ε) / η := div_pos (by linarith) hη
  have huInf_pos : 0 < uInf η β u₀ v₀ := by
    by_contra! hle0
    have hz : uInf η β u₀ v₀ = 0 := le_antisymm hle0 huInf_nn
    dsimp [u₀] at hz; rw [hz] at hge; linarith
  have hu₀_sq : u₀ ^ 2 = (2 + ε) / η := unstableInitU_sq hη (by linarith)
  have huInf_le_u₀ : uInf η β u₀ v₀ ≤ u₀ := by
    simpa [uSeq_zero] using uInf_le_uSeq hη.le hβ0 hβ1 u₀ v₀ 0
  have huInf_sq_le : (uInf η β u₀ v₀) ^ 2 ≤ (2 + ε) / η := by rw [← hu₀_sq]; nlinarith
  have hη_low : 2 - ε ≤ η * (uInf η β u₀ v₀) ^ 2 := by
    have h := (div_le_iff₀ hη).mp hge; dsimp [u₀]; linarith
  have hη_high : η * (uInf η β u₀ v₀) ^ 2 ≤ 2 + ε := by
    have h := (le_div_iff₀ hη).mp huInf_sq_le; linarith
  have huTilde_ge_one : ∀ t : ℕ, 1 ≤ η * (uTilde η β u₀ v₀ t) ^ 2 := fun t ↦ by
    have hle := uInf_le_uTilde hη.le hβ0 hβ1 htau0 t
    have hsq : (uInf η β u₀ v₀) ^ 2 ≤ (uTilde η β u₀ v₀ t) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hsq hη.le]
  let L : ℕ → ℝ := fun t ↦ lyapW η β u₀ v₀ t + (1 - β) * lyapG η (uTilde η β u₀ v₀ t)
  have hL_mono : Monotone L := monotone_nat_of_le_succ fun t ↦ by
    have hw := lyapW_succ_sub_ge hβ0 hβ1 htau0 t
    have hg := lyapG_step_le hη (huInf_nn.trans (uInf_le_uTilde hη.le hβ0 hβ1 htau0 t))
      (huInf_nn.trans (uInf_le_uTilde hη.le hβ0 hβ1 htau0 (t + 1)))
      (uTilde_antitone hη.le hβ0 hβ1 htau0 (Nat.le_succ t))
      (uTilde_le_uSeq hη.le hβ0 hβ1 u₀ v₀ t) (huTilde_ge_one t) (huTilde_ge_one (t + 1))
    dsimp [L]; linarith [mul_le_mul_of_nonneg_left hg (sub_pos.mpr hβ1).le]
  have hv_zero : Tendsto (fun t : ℕ ↦ (vSeq η β u₀ v₀ t) ^ 2) atTop (𝓝 0) :=
    (summable_vSeq_sq_of_uInf_pos hη hβ0 hβ1 htau0 huInf_pos).tendsto_atTop_zero
  have hvp_zero : Tendsto (fun t : ℕ ↦ (vPrev η β u₀ v₀ t) ^ 2) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]; simpa [vPrev_succ] using hv_zero
  have hw_zero : Tendsto (lyapW η β u₀ v₀) atTop (𝓝 0) := by
    have h := hv_zero.sub (hvp_zero.const_mul β)
    simp only [mul_zero, sub_zero] at h
    exact h
  have hut_lim := tendsto_uTilde_uInf hη.le hβ0 hβ1 u₀ v₀
  have hg_lim : Tendsto (fun t : ℕ ↦ lyapG η (uTilde η β u₀ v₀ t)) atTop
      (𝓝 (lyapG η (uInf η β u₀ v₀))) :=
    (tendsto_const_nhds.mul (hut_lim.pow 4)).sub (hut_lim.pow 2)
  have hL_lim : Tendsto L atTop (𝓝 ((1 - β) * lyapG η (uInf η β u₀ v₀))) := by
    simpa [L] using hw_zero.add (tendsto_const_nhds.mul hg_lim)
  have hL0_le : L 0 ≤ (1 - β) * lyapG η (uInf η β u₀ v₀) :=
    ge_of_tendsto' hL_lim fun t ↦ hL_mono (Nat.zero_le t)
  have hL0_eq : L 0 = (1 - β) * (v₀ ^ 2 + lyapG η u₀) := by
    dsimp [L, lyapW]; rw [vSeq_zero, vPrev_zero, uTilde_zero hβ1]; ring
  rw [hL0_eq] at hL0_le
  have hg_ineq := le_of_mul_le_mul_left hL0_le (sub_pos.mpr hβ1)
  have hg_lt : 4 * η * lyapG η u₀ < 4 * η * lyapG η (uInf η β u₀ v₀) := by
    nlinarith [sq_pos_of_ne_zero hv₀]
  have hcomp : ∀ z : ℝ, 4 * η * lyapG η z = (η * z ^ 2 - 2) ^ 2 - 4 := fun z ↦ by
    dsimp [lyapG]; ring
  have hu₀_val : η * u₀ ^ 2 - 2 = ε := by rw [hu₀_sq, mul_div_cancel₀ _ hη.ne']; ring
  rw [hcomp, hcomp, hu₀_val] at hg_lt
  nlinarith

/-- Whenever `τ₀ = ∞` and `v₀ ≠ 0` with `η > 0`, `β ∈ [0, 1)`, and `ε ∈ (0, 1)`, the threshold
crossing time `τ_u` is finite (`τ_u < ⊤`). -/
theorem tauU_lt_top {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) : tauU η β ε v₀ < ⊤ := by
  have hlt := uInf_sq_lt_of_tauZero_eq_top hη hβ0 hβ1 hε0 hε1 hv₀ htau0
  have htend := (tendsto_uSeq_uInf hη.le hβ0 hβ1 (unstableInitU η ε) v₀).pow 2
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 _ hlt).exists
  rw [tauU_def]
  exact lt_of_le_of_lt (sInf_le ⟨n, rfl, hn⟩) (ENat.natCast_lt_top n)

/-- When `η > 0`, `ε > 0`, and `τ_u < ⊤`, the crossing index `tauUNat` is at least `1`. -/
theorem one_le_tauUNat {η β ε v₀ : ℝ} (hη : 0 < η) (hε0 : 0 < ε) (htauU : tauU η β ε v₀ < ⊤) :
    1 ≤ tauUNat η β ε v₀ := by
  by_contra! h0
  have hsq := uSeq_tauUNat_sq_lt htauU
  rw [Nat.lt_one_iff.mp h0, uSeq_zero, unstableInitU_sq hη (by linarith)] at hsq
  linarith [div_lt_div_of_pos_right (by linarith : 2 - ε < 2 + ε) hη]

/-- The pre-crossing momentum coefficient `C_u` bounds `u_∞` from above. -/
theorem uInf_le_coeffCu {η β ε v₀ : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    uInf η β (unstableInitU η ε) v₀ ≤ coeffCu η β ε v₀ := by
  rw [coeffCu_def]; exact uInf_le_uTilde hη hβ0 hβ1 htau0 (tauUNat η β ε v₀)

/-- When `τ₀ = ∞`, the pre-crossing momentum coefficient `C_u` is nonnegative. -/
theorem coeffCu_nonneg {η β ε v₀ : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) : 0 ≤ coeffCu η β ε v₀ :=
  (uInf_nonneg_of_tauZero_eq_top htau0).trans (uInf_le_coeffCu hη hβ0 hβ1 htau0)

/-- The pre-crossing momentum coefficient `C_u` is at most `u_{τ_u}`. -/
theorem coeffCu_le_uSeq_tauUNat {η β ε v₀ : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    coeffCu η β ε v₀ ≤ uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) := by
  rw [coeffCu_def]; exact uTilde_le_uSeq hη hβ0 hβ1 (unstableInitU η ε) v₀ (tauUNat η β ε v₀)

private lemma uPrev_tauUNat_eq {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    uPrev η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) =
      uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
    (one_le_tauUNat hη hε0 (tauU_lt_top hη hβ0 hβ1 hε0 hε1 hv₀ htau0))
  rw [hk, Nat.add_comm 1 k, uPrev_succ, Nat.add_sub_cancel]

/-- Momentum decomposition `C_u = u_{τ_u} + (β / (1 - β)) (u_{τ_u} - u_{τ_u - 1})` separating the
crossing value from the negative momentum accumulated prior to crossing. -/
theorem coeffCu_eq_add_momentum {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    coeffCu η β ε v₀ =
      uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) +
        β / (1 - β) *
          (uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) -
            uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ - 1)) := by
  rw [coeffCu_def, uPrev_tauUNat_eq hη hβ0 hβ1 hε0 hε1 hv₀ htau0]
  field_simp [sub_ne_zero.mpr hβ1.ne']
  ring

/-! ### Finite-Horizon Contraction and Auxiliary Crossing-Time Dichotomy -/

/-- Nonnegativity of the finite-horizon Stage-4 oscillation sum `C_v(N)` for `β ∈ [0, 1)`. -/
theorem coeffCvPartial_nonneg {η β ε v₀ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) :
    0 ≤ coeffCvPartial η β ε v₀ N := by
  rw [coeffCvPartial_def]
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hsum : 0 ≤ ∑ t ∈ Finset.Icc (tauUNat η β ε v₀) N,
      (vSeq η β (unstableInitU η ε) v₀ t) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Telescoping identity
`u_t - u_{τ_u} = β (u_{t-1} - u_{τ_u - 1}) - η (1 + β) ∑_{k=τ_u}^{t-1} u_k v_k^2`
for all `t ≥ τ_u + 1` when `τ₀ = ∞`. -/
theorem uSeq_sub_uSeq_tauUNat {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) {t : ℕ}
    (ht : tauUNat η β ε v₀ + 1 ≤ t) :
    uSeq η β (unstableInitU η ε) v₀ t -
        uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) =
      β * (uSeq η β (unstableInitU η ε) v₀ (t - 1) -
          uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ - 1)) -
        η * (1 + β) * ∑ k ∈ Finset.Ico (tauUNat η β ε v₀) t,
          uSeq η β (unstableInitU η ε) v₀ k *
            (vSeq η β (unstableInitU η ε) v₀ k) ^ 2 := by
  rw [← uPrev_tauUNat_eq hη hβ0 hβ1 hε0 hε1 hv₀ htau0]
  have haux : ∀ m : ℕ,
      uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + 1 + m) -
          uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) =
        β * (uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + m) -
            uPrev η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀)) -
          η * (1 + β) * ∑ k ∈ Finset.Ico (tauUNat η β ε v₀) (tauUNat η β ε v₀ + 1 + m),
            uSeq η β (unstableInitU η ε) v₀ k *
              (vSeq η β (unstableInitU η ε) v₀ k) ^ 2 := by
    intro m
    induction m with
    | zero =>
      have hu := (tauZero_eq_top_iff η β (unstableInitU η ε) v₀).mp htau0 (tauUNat η β ε v₀)
      have hstep := uSeq_succ_sub η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀)
      simp only [hu, ↓reduceIte, mul_one] at hstep
      simp only [Nat.add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton]
      linarith
    | succ m ihm =>
      have hu := (tauZero_eq_top_iff η β (unstableInitU η ε) v₀).mp htau0
        (tauUNat η β ε v₀ + 1 + m)
      have hstep := uSeq_succ_sub η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + 1 + m)
      simp only [hu, ↓reduceIte, mul_one] at hstep
      have hprev : uPrev η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + 1 + m) =
          uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + m) := by
        rw [show tauUNat η β ε v₀ + 1 + m = (tauUNat η β ε v₀ + m) + 1 by omega, uPrev_succ]
      rw [hprev] at hstep
      rw [show tauUNat η β ε v₀ + 1 + (m + 1) = (tauUNat η β ε v₀ + 1 + m) + 1 by omega,
        show tauUNat η β ε v₀ + (m + 1) = tauUNat η β ε v₀ + 1 + m by omega,
        Finset.sum_Ico_succ_top (by omega)]
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
  simpa [show tauUNat η β ε v₀ + 1 + m - 1 = tauUNat η β ε v₀ + m by omega] using haux m

/-- Partial-sum upper bound `u_t - β u_{t-1} ≤ (1 - β) C_u - η (1 - β) C_v(N) u_t` for `N ≥ τ_u`
and `t ≥ N + 1` when `τ₀ = ∞`. -/
theorem uSeq_sub_beta_le_coeffCvPartial {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) {N t : ℕ}
    (hN : tauUNat η β ε v₀ ≤ N) (ht : N + 1 ≤ t) :
    uSeq η β (unstableInitU η ε) v₀ t -
        β * uSeq η β (unstableInitU η ε) v₀ (t - 1) ≤
      (1 - β) * coeffCu η β ε v₀ -
        η * (1 - β) * coeffCvPartial η β ε v₀ N * uSeq η β (unstableInitU η ε) v₀ t := by
  have htele := uSeq_sub_uSeq_tauUNat hη hβ0 hβ1 hε0 hε1 hv₀ htau0
    ((Nat.add_le_add_right hN 1).trans ht)
  rw [← uPrev_tauUNat_eq hη hβ0 hβ1 hε0 hε1 hv₀ htau0] at htele
  have hsub : Finset.Icc (tauUNat η β ε v₀) N ⊆ Finset.Ico (tauUNat η β ε v₀) t := fun k hk ↦
    Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hk).1,
      lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 (lt_of_lt_of_le (Nat.lt_succ_self N) ht)⟩
  have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
    mul_nonneg ((tauZero_eq_top_iff η β (unstableInitU η ε) v₀).mp htau0 k)
      (sq_nonneg (vSeq η β (unstableInitU η ε) v₀ k))
  have hant := uSeq_antitone hη.le hβ0 (unstableInitU η ε) v₀
  have hsum_ut : uSeq η β (unstableInitU η ε) v₀ t *
        ∑ k ∈ Finset.Icc (tauUNat η β ε v₀) N, (vSeq η β (unstableInitU η ε) v₀ k) ^ 2 ≤
      ∑ k ∈ Finset.Icc (tauUNat η β ε v₀) N,
        uSeq η β (unstableInitU η ε) v₀ k * (vSeq η β (unstableInitU η ε) v₀ k) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (hant ((Finset.mem_Icc.mp hk).2.trans (Nat.le_of_succ_le ht))) (sq_nonneg _)
  have hmul_le :=
    mul_le_mul_of_nonneg_left (hsum_ut.trans hsum_sub) (by positivity : 0 ≤ η * (1 + β))
  have h1b : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hcu_eq : (1 - β) * coeffCu η β ε v₀ =
      uSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) -
        β * uPrev η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀) := by
    rw [coeffCu_def, mul_div_cancel₀ _ h1b]
  have hcv_eq : η * (1 - β) * coeffCvPartial η β ε v₀ N * uSeq η β (unstableInitU η ε) v₀ t =
      η * (1 + β) * (uSeq η β (unstableInitU η ε) v₀ t *
        ∑ k ∈ Finset.Icc (tauUNat η β ε v₀) N, (vSeq η β (unstableInitU η ε) v₀ k) ^ 2) := by
    rw [coeffCvPartial_def]; field_simp [h1b]
  linarith

/-- Recursive contraction inequality
`u_t - C_u / (1 + η C_v(N)) ≤ (β / (1 + η (1 - β) C_v(N))) (u_{t-1} - C_u / (1 + η C_v(N)))`
for all `N ≥ τ_u` and `t ≥ N + 1` when `τ₀ = ∞`. -/
theorem uSeq_contraction_coeffCvPartial {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) {N t : ℕ}
    (hN : tauUNat η β ε v₀ ≤ N) (ht : N + 1 ≤ t) :
    uSeq η β (unstableInitU η ε) v₀ t -
        coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) ≤
      β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N) *
        (uSeq η β (unstableInitU η ε) v₀ (t - 1) -
          coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N)) := by
  have hbase := uSeq_sub_beta_le_coeffCvPartial hη hβ0 hβ1 hε0 hε1 hv₀ htau0 hN ht
  have hcv_nn := coeffCvPartial_nonneg (η := η) (ε := ε) (v₀ := v₀) hβ0 hβ1 N
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hden1 : 0 < 1 + η * coeffCvPartial η β ε v₀ N := by positivity
  have hden2 : 0 < 1 + η * (1 - β) * coeffCvPartial η β ε v₀ N := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hden2]
  have hid : (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N) *
        (uSeq η β (unstableInitU η ε) v₀ t -
          coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N)) -
      β * (uSeq η β (unstableInitU η ε) v₀ (t - 1) -
        coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N)) =
      (uSeq η β (unstableInitU η ε) v₀ t - β * uSeq η β (unstableInitU η ε) v₀ (t - 1)) -
        ((1 - β) * coeffCu η β ε v₀ -
          η * (1 - β) * coeffCvPartial η β ε v₀ N * uSeq η β (unstableInitU η ε) v₀ t) := by
    field_simp [hden1.ne']; ring
  linarith

/-- Auxiliary threshold crossing time
`τ_u'(N) := inf {t ≥ N + 1 : u_t < C_u / (1 + η C_v(N))} ∈ ℕ∞`. -/
noncomputable def tauUPrime (η β ε v₀ : ℝ) (N : ℕ) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ n : ℕ, t = n ∧ N + 1 ≤ n ∧
    uSeq η β (unstableInitU η ε) v₀ n <
      coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) }

/-- Definitional unfolding of `tauUPrime`. -/
theorem tauUPrime_def (η β ε v₀ : ℝ) (N : ℕ) :
    tauUPrime η β ε v₀ N =
      sInf { t : ℕ∞ | ∃ n : ℕ, t = n ∧ N + 1 ≤ n ∧
        uSeq η β (unstableInitU η ε) v₀ n <
          coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) } := by rfl

/-- Natural-number extraction of `tauUPrime` when `tauUPrime η β ε v₀ N < ⊤`. -/
noncomputable def tauUPrimeNat (η β ε v₀ : ℝ) (N : ℕ) : ℕ := (tauUPrime η β ε v₀ N).toNat

/-- Definitional unfolding of `tauUPrimeNat`. -/
theorem tauUPrimeNat_def (η β ε v₀ : ℝ) (N : ℕ) :
    tauUPrimeNat η β ε v₀ N = (tauUPrime η β ε v₀ N).toNat := by rfl

@[simp] theorem coe_tauUPrimeNat_of_lt_top {η β ε v₀ : ℝ} {N : ℕ} (h : tauUPrime η β ε v₀ N < ⊤) :
    (tauUPrimeNat η β ε v₀ N : ℕ∞) = tauUPrime η β ε v₀ N := by
  rw [tauUPrimeNat_def]; exact ENat.natCast_toNat h.ne

private lemma tauUPrimeNat_spec {η β ε v₀ : ℝ} {N : ℕ} (h : tauUPrime η β ε v₀ N < ⊤) :
    N + 1 ≤ tauUPrimeNat η β ε v₀ N ∧
      uSeq η β (unstableInitU η ε) v₀ (tauUPrimeNat η β ε v₀ N) <
        coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) := by
  classical
  have hex : ∃ n : ℕ, N + 1 ≤ n ∧
      uSeq η β (unstableInitU η ε) v₀ n <
        coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) := by
    by_contra! hall
    refine h.ne ?_
    rw [tauUPrime_def, sInf_eq_top]
    rintro _ ⟨n, rfl, hn, hlt⟩
    exact absurd hlt (not_lt.mpr (hall n hn))
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have heq : tauUPrime η β ε v₀ N = (m : ℕ∞) := by
    rw [tauUPrime_def]
    refine le_antisymm (sInf_le ⟨m, rfl, hm.1, hm.2⟩) (le_sInf ?_)
    rintro _ ⟨n, rfl, hn1, hn2⟩
    exact Nat.cast_le.mpr (Nat.find_min' hex ⟨hn1, hn2⟩)
  have hnat : tauUPrimeNat η β ε v₀ N = m := by rw [tauUPrimeNat_def, heq]; rfl
  rwa [hnat]

/-- When `τ_u'(N) = ⊤`, every `t ≥ N + 1` satisfies both `C_u / (1 + η C_v(N)) ≤ u_t` and
`u_t ≤ C_u / (1 + η C_v(N)) +`
`(β / (1 + η (1 - β) C_v(N)))^{t - N - 1} (u_N - C_u / (1 + η C_v(N)))`. -/
theorem uSeq_bounds_of_tauUPrime_eq_top {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) {N : ℕ}
    (hN : tauUNat η β ε v₀ ≤ N) (htop : tauUPrime η β ε v₀ N = ⊤) {t : ℕ} (ht : N + 1 ≤ t) :
    coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) ≤
        uSeq η β (unstableInitU η ε) v₀ t ∧
      uSeq η β (unstableInitU η ε) v₀ t ≤
        coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) +
          (β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N)) ^ (t - N - 1) *
            (uSeq η β (unstableInitU η ε) v₀ N -
              coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N)) := by
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hle : tauUPrime η β ε v₀ N ≤ (t : ℕ∞) := by
      rw [tauUPrime_def]; exact sInf_le ⟨t, rfl, ht, hlt⟩
    rw [htop] at hle
    exact (ENat.natCast_lt_top t).not_ge hle
  · have hcv_nn := coeffCvPartial_nonneg (η := η) (ε := ε) (v₀ := v₀) hβ0 hβ1 N
    have h1b : 0 < 1 - β := sub_pos.mpr hβ1
    have hq0 : 0 ≤ β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N) := by positivity
    have haux : ∀ k : ℕ,
        uSeq η β (unstableInitU η ε) v₀ (N + 1 + k) ≤
          coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) +
            (β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N)) ^ k *
              (uSeq η β (unstableInitU η ε) v₀ N -
                coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero, pow_zero, one_mul]
        linarith [uSeq_antitone hη.le hβ0 (unstableInitU η ε) v₀ (Nat.le_succ N)]
      | succ k ih =>
        have hstep := uSeq_contraction_coeffCvPartial hη hβ0 hβ1 hε0 hε1 hv₀ htau0 hN
          (by omega : N + 1 ≤ N + 1 + (k + 1))
        rw [show N + 1 + (k + 1) - 1 = N + 1 + k by omega] at hstep
        have h1 : uSeq η β (unstableInitU η ε) v₀ (N + 1 + k) -
            coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) ≤
            (β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N)) ^ k *
              (uSeq η β (unstableInitU η ε) v₀ N -
                coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N)) := by linarith
        have hmul := mul_le_mul_of_nonneg_left h1 hq0
        rw [← mul_assoc, ← pow_succ'] at hmul
        linarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    simpa [show N + 1 + k - N - 1 = k by omega] using haux k

/-- When `τ_u'(N) < ⊤`, every `t ≥ τ_u'(N)` satisfies
`u_t ≤ C_u / (1 + η C_v(N)) -`
`(β / (1 + η (1 - β) C_v(N)))^{t - τ_u'(N)} (C_u / (1 + η C_v(N)) - u_{τ_u'(N)})`. -/
theorem uSeq_le_of_tauUPrime_lt_top {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) {N : ℕ}
    (hN : tauUNat η β ε v₀ ≤ N) (hlt : tauUPrime η β ε v₀ N < ⊤) {t : ℕ}
    (ht : tauUPrimeNat η β ε v₀ N ≤ t) :
    uSeq η β (unstableInitU η ε) v₀ t ≤
      coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) -
        (β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N)) ^ (t - tauUPrimeNat η β ε v₀ N) *
          (coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) -
            uSeq η β (unstableInitU η ε) v₀ (tauUPrimeNat η β ε v₀ N)) := by
  have hm_ge : N + 1 ≤ tauUPrimeNat η β ε v₀ N := (tauUPrimeNat_spec hlt).1
  have hcv_nn := coeffCvPartial_nonneg (η := η) (ε := ε) (v₀ := v₀) hβ0 hβ1 N
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hq0 : 0 ≤ β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N) := by positivity
  have haux : ∀ k : ℕ,
      uSeq η β (unstableInitU η ε) v₀ (tauUPrimeNat η β ε v₀ N + k) ≤
        coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) -
          (β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N)) ^ k *
            (coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) -
              uSeq η β (unstableInitU η ε) v₀ (tauUPrimeNat η β ε v₀ N)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := uSeq_contraction_coeffCvPartial hη hβ0 hβ1 hε0 hε1 hv₀ htau0 hN
        (by omega : N + 1 ≤ tauUPrimeNat η β ε v₀ N + (k + 1))
      have hidx : tauUPrimeNat η β ε v₀ N + (k + 1) - 1 = tauUPrimeNat η β ε v₀ N + k := by omega
      rw [hidx] at hstep
      have h1 : uSeq η β (unstableInitU η ε) v₀ (tauUPrimeNat η β ε v₀ N + k) -
          coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) ≤
          -((β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N)) ^ k *
            (coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) -
              uSeq η β (unstableInitU η ε) v₀ (tauUPrimeNat η β ε v₀ N))) := by linarith
      have hmul := mul_le_mul_of_nonneg_left h1 hq0
      rw [mul_neg, ← mul_assoc, ← pow_succ'] at hmul
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  simpa [Nat.add_sub_cancel_left] using haux k

/-- Finite-horizon upper bound `u_∞ ≤ C_u / (1 + η C_v(N))` for every `N ≥ τ_u` when `τ₀ = ∞`. -/
theorem uInf_le_coeffCu_div_coeffCvPartial {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) {N : ℕ} (hN : tauUNat η β ε v₀ ≤ N) :
    uInf η β (unstableInitU η ε) v₀ ≤
      coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N) := by
  let B := coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ N)
  let q := β / (1 + η * (1 - β) * coeffCvPartial η β ε v₀ N)
  have hcv_nn := coeffCvPartial_nonneg (η := η) (ε := ε) (v₀ := v₀) hβ0 hβ1 N
  have h1b : 0 < 1 - β := sub_pos.mpr hβ1
  have hden : 0 < 1 + η * (1 - β) * coeffCvPartial η β ε v₀ N := by positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]; rw [div_lt_one hden]
    linarith [show 0 ≤ η * (1 - β) * coeffCvPartial η β ε v₀ N by positivity]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hu_lim := tendsto_uSeq_uInf hη.le hβ0 hβ1 (unstableInitU η ε) v₀
  by_cases htop : tauUPrime η β ε v₀ N = ⊤
  · have hrhs : Tendsto
        (fun k : ℕ ↦ B + q ^ k * (uSeq η β (unstableInitU η ε) v₀ N - B)) atTop (𝓝 B) := by
      simpa using tendsto_const_nhds.add (hpow.mul_const (uSeq η β (unstableInitU η ε) v₀ N - B))
    refine le_of_tendsto_of_tendsto' (hu_lim.comp (tendsto_add_atTop_nat (N + 1))) hrhs fun k ↦ ?_
    have hk := (uSeq_bounds_of_tauUPrime_eq_top hη hβ0 hβ1 hε0 hε1 hv₀ htau0 hN htop
      (by omega : N + 1 ≤ k + (N + 1))).2
    rwa [show k + (N + 1) - N - 1 = k by omega] at hk
  · have hlt : tauUPrime η β ε v₀ N < ⊤ := lt_top_iff_ne_top.mpr htop
    let m := tauUPrimeNat η β ε v₀ N
    have hrhs : Tendsto
        (fun k : ℕ ↦ B - q ^ k * (B - uSeq η β (unstableInitU η ε) v₀ m)) atTop (𝓝 B) := by
      simpa using tendsto_const_nhds.sub (hpow.mul_const (B - uSeq η β (unstableInitU η ε) v₀ m))
    refine le_of_tendsto_of_tendsto' (hu_lim.comp (tendsto_add_atTop_nat m)) hrhs fun k ↦ ?_
    have hk := uSeq_le_of_tauUPrime_lt_top hη hβ0 hβ1 hε0 hε1 hv₀ htau0 hN hlt
      (Nat.le_add_left m k)
    rwa [Nat.add_sub_cancel] at hk

/-! ### Asymptotic PHB Upper Bound, Sharpness Reduction, and Summability Bridge -/

/-- Whenever `τ₀ = ∞` and `0 < u_∞`, the post-crossing squared `v`-trajectory is summable. -/
theorem summable_vSeq_sq_from_tauUNat_of_uInf_pos {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤)
    (hpos : 0 < uInf η β (unstableInitU η ε) v₀) :
    Summable (fun k : ℕ ↦ (vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2) := by
  simpa [Nat.add_comm] using
    (summable_nat_add_iff (tauUNat η β ε v₀)).mpr
      (summable_vSeq_sq_of_uInf_pos hη hβ0 hβ1 htau0 hpos)

/-- For `β ∈ [0, 1)`, `coeffCvENN η β ε v₀ ≠ ⊤` holds if and only if the post-crossing squared
`v`-series is summable. -/
theorem coeffCvENN_ne_top_iff_summable {η β ε v₀ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    coeffCvENN η β ε v₀ ≠ ⊤ ↔
      Summable (fun k : ℕ ↦ (vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2) := by
  let f : ℕ → ℝ := fun k ↦ (vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2
  have hc_pos : 0 < (1 + β) / (1 - β) := div_pos (by linarith) (sub_pos.mpr hβ1)
  constructor
  · intro hne
    rw [coeffCvENN_def] at hne
    have htsum_ne : (∑' k : ℕ, ENNReal.ofReal (f k)) ≠ ⊤ := fun htop ↦
      hne (by rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne'])
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
      (c := (∑' k : ℕ, ENNReal.ofReal (f k)).toReal) fun n ↦ ?_
    have hle : ENNReal.ofReal (∑ k ∈ Finset.range n, f k) ≤ ∑' k : ℕ, ENNReal.ofReal (f k) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      exact sum_le_tsum (Finset.range n)
    have htr := ENNReal.toReal_mono htsum_ne hle
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at htr
  · intro hf
    rw [coeffCvENN_def, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hf,
      ← ENNReal.ofReal_mul hc_pos.le]
    exact ENNReal.ofReal_ne_top

/-- Real `tsum` formula for `uBarInf` whenever the post-crossing squared `v`-series is summable. -/
theorem uBarInf_eq_div_tsum_of_summable {η β ε v₀ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hf : Summable (fun k : ℕ ↦ (vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2)) :
    uBarInf η β ε v₀ =
      coeffCu η β ε v₀ /
        (1 + η * ((1 + β) / (1 - β) *
          ∑' k : ℕ, (vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2)) := by
  have hne := (coeffCvENN_ne_top_iff_summable hβ0 hβ1).mpr hf
  have hc_nn : 0 ≤ (1 + β) / (1 - β) := (div_pos (by linarith) (sub_pos.mpr hβ1)).le
  have htsum_nn : 0 ≤ ∑' k : ℕ, (vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  rw [uBarInf_def]
  simp only [hne, ↓reduceIte]
  rw [coeffCvENN_def, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hf,
    ← ENNReal.ofReal_mul hc_nn, ENNReal.toReal_ofReal (mul_nonneg hc_nn htsum_nn)]

/-- Whenever `τ₀ = ∞` and `0 < u_∞`, `coeffCvENN η β ε v₀ ≠ ⊤` and `uBarInf` equals the real `tsum`
quotient `C_u / (1 + η C_v)`. -/
theorem uBarInf_eq_div_tsum_of_uInf_pos {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤)
    (hpos : 0 < uInf η β (unstableInitU η ε) v₀) :
    coeffCvENN η β ε v₀ ≠ ⊤ ∧
      uBarInf η β ε v₀ =
        coeffCu η β ε v₀ /
          (1 + η * ((1 + β) / (1 - β) *
            ∑' k : ℕ, (vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2)) := by
  have hf := summable_vSeq_sq_from_tauUNat_of_uInf_pos hη hβ0 hβ1 htau0 hpos
  exact ⟨(coeffCvENN_ne_top_iff_summable hβ0 hβ1).mpr hf,
    uBarInf_eq_div_tsum_of_summable hβ0 hβ1 hf⟩

/-- When `τ₀ = ∞` and the post-crossing squared `v`-series diverges, `coeffCvENN = ⊤` and both
`u_∞` and `ū_∞` vanish. -/
theorem uInf_eq_zero_and_uBarInf_eq_zero_of_not_summable {η β ε v₀ : ℝ} (hη : 0 < η)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤)
    (hnsum : ¬ Summable (fun k : ℕ ↦
      (vSeq η β (unstableInitU η ε) v₀ (tauUNat η β ε v₀ + k)) ^ 2)) :
    coeffCvENN η β ε v₀ = ⊤ ∧ uInf η β (unstableInitU η ε) v₀ = 0 ∧ uBarInf η β ε v₀ = 0 := by
  have htop : coeffCvENN η β ε v₀ = ⊤ := by
    by_contra hne; exact hnsum ((coeffCvENN_ne_top_iff_summable hβ0 hβ1).mp hne)
  have huInf0 : uInf η β (unstableInitU η ε) v₀ = 0 := by
    refine le_antisymm ?_ (uInf_nonneg_of_tauZero_eq_top htau0)
    by_contra! hpos
    exact hnsum (summable_vSeq_sq_from_tauUNat_of_uInf_pos hη hβ0 hβ1 htau0 hpos)
  rw [uBarInf_def]
  exact ⟨htop, huInf0, by simp [htop]⟩

/-- Asymptotic Polyak heavy-ball upper bound `u_∞ ≤ ū_∞ = C_u / (1 + η C_v)` whenever `τ₀ = ∞`
with `η > 0`, `β ∈ [0, 1)`, `ε ∈ (0, 1)`, and `v₀ ≠ 0`. -/
theorem uInf_le_uBarInf {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    uInf η β (unstableInitU η ε) v₀ ≤ uBarInf η β ε v₀ := by
  let τ := tauUNat η β ε v₀
  let f : ℕ → ℝ := fun k ↦ (vSeq η β (unstableInitU η ε) v₀ (τ + k)) ^ 2
  by_cases hf : Summable f
  · rw [uBarInf_eq_div_tsum_of_summable hβ0 hβ1 hf]
    have hpartial_eq : ∀ M : ℕ, coeffCvPartial η β ε v₀ (τ + M) =
        (1 + β) / (1 - β) * ∑ k ∈ Finset.range (M + 1), f k := fun M ↦ by
      rw [coeffCvPartial_def]
      congr 1
      have hicc : Finset.Icc τ (τ + M) = Finset.Ico τ (τ + (M + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hicc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have hcv_lim : Tendsto (fun M : ℕ ↦ coeffCvPartial η β ε v₀ (τ + M)) atTop
        (𝓝 ((1 + β) / (1 - β) * ∑' k : ℕ, f k)) := by
      simpa [hpartial_eq] using
        tendsto_const_nhds.mul (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    have hc_nn : 0 ≤ (1 + β) / (1 - β) := (div_pos (by linarith) (sub_pos.mpr hβ1)).le
    have htsum_nn : 0 ≤ ∑' k : ℕ, f k := tsum_nonneg fun _ ↦ sq_nonneg _
    have hden_ne : 1 + η * ((1 + β) / (1 - β) * ∑' k : ℕ, f k) ≠ 0 := by positivity
    have hquot_lim : Tendsto
        (fun M : ℕ ↦ coeffCu η β ε v₀ / (1 + η * coeffCvPartial η β ε v₀ (τ + M))) atTop
        (𝓝 (coeffCu η β ε v₀ / (1 + η * ((1 + β) / (1 - β) * ∑' k : ℕ, f k)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hcv_lim)) hden_ne
    exact ge_of_tendsto' hquot_lim fun M ↦
      uInf_le_coeffCu_div_coeffCvPartial hη hβ0 hβ1 hε0 hε1 hv₀ htau0 (Nat.le_add_right τ M)
  · obtain ⟨_, hu0, hb0⟩ := uInf_eq_zero_and_uBarInf_eq_zero_of_not_summable hη hβ0 hβ1 htau0 hf
    rw [hu0, hb0]

/-- Nonnegativity of the asymptotic upper bound `ū_∞` when `τ₀ = ∞`. -/
theorem uBarInf_nonneg {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) : 0 ≤ uBarInf η β ε v₀ :=
  (uInf_nonneg_of_tauZero_eq_top htau0).trans (uInf_le_uBarInf hη hβ0 hβ1 hε0 hε1 hv₀ htau0)

/-- Lower bound `u₀^2 - ū_∞^2 ≤ ΔS_∞` on the asymptotic sharpness reduction whenever `τ₀ = ∞`
with `η > 0`, `β ∈ [0, 1)`, `ε ∈ (0, 1)`, and `v₀ ≠ 0`. -/
theorem sq_sub_uBarInf_sq_le_sharpnessDropInf {η β ε v₀ : ℝ} (hη : 0 < η) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hv₀ : v₀ ≠ 0)
    (htau0 : tauZero η β (unstableInitU η ε) v₀ = ⊤) :
    (unstableInitU η ε) ^ 2 - (uBarInf η β ε v₀) ^ 2 ≤ sharpnessDropInf η β ε v₀ := by
  rw [sharpnessDropInf_eq_sq_sub_sq htau0]
  nlinarith [uInf_nonneg_of_tauZero_eq_top htau0, uInf_le_uBarInf hη hβ0 hβ1 hε0 hε1 hv₀ htau0]

/-! ### Intended-Domain Non-Vacuity and Boundary Benchmarks -/

private lemma uSeq_vSeq_zero_init_aux (η β u₀ : ℝ) :
    ∀ t : ℕ, uSeq η β u₀ 0 t = u₀ ∧ uPrev η β u₀ 0 t = u₀ ∧
      vSeq η β u₀ 0 t = 0 ∧ vPrev η β u₀ 0 t = 0 := fun t ↦ by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨hu, hup, hv, hvp⟩
    have hu_s := uSeq_succ η β u₀ 0 t; rw [hu, hup, hv] at hu_s
    have hv_s := vSeq_succ η β u₀ 0 t; rw [hu, hv, hvp] at hv_s
    exact ⟨by linarith, by simpa [uPrev_succ] using hu, by linarith,
      by simpa [vPrev_succ] using hv⟩

/-- At `v₀ = 0`, the `u`-trajectory stays constant at `u₀` for all `t`. -/
@[simp] theorem uSeq_zero_init (η β u₀ : ℝ) (t : ℕ) : uSeq η β u₀ 0 t = u₀ :=
  (uSeq_vSeq_zero_init_aux η β u₀ t).1

/-- At `v₀ = 0`, the `v`-trajectory stays identically `0` for all `t`. -/
@[simp] theorem vSeq_zero_init (η β u₀ : ℝ) (t : ℕ) : vSeq η β u₀ 0 t = 0 :=
  (uSeq_vSeq_zero_init_aux η β u₀ t).2.2.1

/-- At the stationary boundary `v₀ = 0` with `η > 0` and `ε > 0`, the threshold crossing time is
infinite (`τ_u = ⊤`), confirming sharpness of `v₀ ≠ 0` in `tauU_lt_top`. -/
theorem tauU_zero_init {η β ε : ℝ} (hη : 0 < η) (hε0 : 0 < ε) : tauU η β ε 0 = ⊤ := by
  rw [tauU_def, sInf_eq_top]
  rintro _ ⟨n, rfl, hlt⟩
  rw [uSeq_zero_init, unstableInitU_sq hη (by linarith)] at hlt
  linarith [div_lt_div_of_pos_right (by linarith : 2 - ε < 2 + ε) hη]

/-- Concrete intended-domain trajectory `(η = 1, β = 0, ε = 113 / 256, v₀ = 3 / 5)` inhabiting
`τ₀ = ⊤`, `τ_u = 1`, `0 < u_∞`, and `coeffCvENN ≠ ⊤`. -/
theorem convergent_cv_benchmark :
    tauZero 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) = ⊤ ∧
      tauU 1 0 (113 / 256) (3 / 5) = 1 ∧
      uInf 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) = 412951 / 1638400 ∧
      coeffCvENN 1 0 (113 / 256) (3 / 5) ≠ ⊤ := by
  have hu₀ : unstableInitU 1 (113 / 256) = 25 / 16 := by
    rw [unstableInitU_def, show (2 + (113 / 256 : ℝ)) / 1 = (25 / 16 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hu1 : uSeq 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) 1 = 1 := by
    rw [uSeq_succ_gd, uSeq_zero, vSeq_zero, hu₀]; norm_num
  have hv1 : vSeq 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) 1 = -1107 / 1280 := by
    rw [vSeq_succ_gd, uSeq_zero, vSeq_zero, hu₀]; norm_num
  have htail : ∀ k : ℕ,
      uSeq 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) (2 + k) = 412951 / 1638400 ∧
      vSeq 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) (2 + k) = 0 := fun k ↦ by
    induction k with
    | zero =>
      exact ⟨by rw [Nat.add_zero, uSeq_succ_gd, hu1, hv1]; norm_num,
        by rw [Nat.add_zero, vSeq_succ_gd, hu1, hv1]; norm_num⟩
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega]
      exact ⟨by rw [uSeq_succ_gd, ih.1, ih.2]; norm_num,
        by rw [vSeq_succ_gd, ih.1, ih.2]; norm_num⟩
  have htau0 : tauZero 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) = ⊤ := by
    rw [tauZero_eq_top_iff]; intro n
    match n with
    | 0 => rw [uSeq_zero, hu₀]; norm_num
    | 1 => rw [hu1]; norm_num
    | k + 2 => rw [Nat.add_comm k 2, (htail k).1]; norm_num
  have htauU : tauU 1 0 (113 / 256) (3 / 5) = 1 := by
    rw [tauU_def]
    refine le_antisymm (sInf_le ⟨1, rfl, by rw [hu1]; norm_num⟩) (le_sInf ?_)
    rintro _ ⟨n, rfl, hn⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [uSeq_zero, hu₀] at hn; norm_num at hn
    · exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
  have huInf : uInf 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) = 412951 / 1638400 := by
    have ht1 : Tendsto
        (fun k : ℕ ↦ uSeq 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) (k + 2)) atTop
        (𝓝 (uInf 1 0 (unstableInitU 1 (113 / 256)) (3 / 5))) :=
      (tendsto_uSeq_uInf (by norm_num) (by norm_num) (by norm_num)
        (unstableInitU 1 (113 / 256)) (3 / 5)).comp (tendsto_add_atTop_nat 2)
    have hcongr : (fun k : ℕ ↦ uSeq 1 0 (unstableInitU 1 (113 / 256)) (3 / 5) (k + 2)) =
        fun _ : ℕ ↦ 412951 / 1638400 := funext fun k ↦ by simpa [Nat.add_comm] using (htail k).1
    rw [hcongr] at ht1
    exact tendsto_nhds_unique ht1 tendsto_const_nhds
  exact ⟨htau0, htauU, huInf, (uBarInf_eq_div_tsum_of_uInf_pos (by norm_num) (by norm_num)
    (by norm_num) htau0 (by rw [huInf]; norm_num)).1⟩

/-- Exact analytic divergent-`C_v` benchmark `(η = 1, β = 0, ε = 1 / 2, v₀ = 2 / 3)` where
`τ₀ = ⊤`, `τ_u = 1`, `u_2 = 0`, `v_t = -37 / 162 ≠ 0` for all `t ≥ 2`, `coeffCvENN = ⊤`, and
`u_∞ = 0 = ū_∞`. -/
theorem divergent_cv_benchmark :
    tauZero 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) = ⊤ ∧
      tauU 1 0 (1 / 2) (2 / 3) = 1 ∧
      uSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) 2 = 0 ∧
      (∀ t : ℕ, 2 ≤ t → vSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) t = -37 / 162) ∧
      coeffCvENN 1 0 (1 / 2) (2 / 3) = ⊤ ∧
      uInf 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) = 0 ∧
      uBarInf 1 0 (1 / 2) (2 / 3) = 0 := by
  have hu₀_nn : 0 ≤ unstableInitU 1 (1 / 2) := unstableInitU_nonneg 1 (1 / 2)
  have hu₀_sq : (unstableInitU 1 (1 / 2)) ^ 2 = 5 / 2 := by
    rw [unstableInitU_sq (by norm_num) (by norm_num)]; norm_num
  have hu1 : uSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) 1 = (5 / 9) * unstableInitU 1 (1 / 2) := by
    have h := uSeq_succ_gd 1 (unstableInitU 1 (1 / 2)) (2 / 3) 0
    rw [uSeq_zero, vSeq_zero] at h; simp only [hu₀_nn, ↓reduceIte] at h; linarith
  have hv1 : vSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) 1 = -1 := by
    have h := vSeq_succ_gd 1 (unstableInitU 1 (1 / 2)) (2 / 3) 0
    rw [uSeq_zero, vSeq_zero] at h; simp only [hu₀_nn, ↓reduceIte, hu₀_sq] at h; linarith
  have hu1_nn : 0 ≤ uSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) 1 := by rw [hu1]; positivity
  have hu1_sq : (uSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) 1) ^ 2 = 125 / 162 := by
    rw [hu1, mul_pow, hu₀_sq]; norm_num
  have hu2 : uSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) 2 = 0 := by
    have h := uSeq_succ_gd 1 (unstableInitU 1 (1 / 2)) (2 / 3) 1
    simp only [hu1_nn, ↓reduceIte, hv1] at h; linarith
  have hv2 : vSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) 2 = -37 / 162 := by
    have h := vSeq_succ_gd 1 (unstableInitU 1 (1 / 2)) (2 / 3) 1
    simp only [hu1_nn, ↓reduceIte, hu1_sq, hv1] at h; linarith
  have htail : ∀ k : ℕ, uSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) (2 + k) = 0 ∧
      vSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) (2 + k) = -37 / 162 := fun k ↦ by
    induction k with
    | zero => exact ⟨hu2, hv2⟩
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega]
      exact ⟨by rw [uSeq_succ_gd, ih.1, ih.2]; norm_num,
        by rw [vSeq_succ_gd, ih.1, ih.2]; norm_num⟩
  have htau0 : tauZero 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) = ⊤ := by
    rw [tauZero_eq_top_iff]; intro n
    match n with
    | 0 => simp
    | 1 => exact hu1_nn
    | k + 2 => rw [Nat.add_comm k 2, (htail k).1]
  have htauU : tauU 1 0 (1 / 2) (2 / 3) = 1 := by
    rw [tauU_def]
    refine le_antisymm (sInf_le ⟨1, rfl, by rw [hu1_sq]; norm_num⟩) (le_sInf ?_)
    rintro _ ⟨n, rfl, hn⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [uSeq_zero, hu₀_sq] at hn; norm_num at hn
    · exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
  have hnat : tauUNat 1 0 (1 / 2) (2 / 3) = 1 := by rw [tauUNat_def, htauU]; rfl
  have hnsum : ¬ Summable (fun k : ℕ ↦
      (vSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3) (tauUNat 1 0 (1 / 2) (2 / 3) + k)) ^ 2) := by
    intro hsum
    have hzero := hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
    have hcongr : (fun k : ℕ ↦ (vSeq 1 0 (unstableInitU 1 (1 / 2)) (2 / 3)
        (tauUNat 1 0 (1 / 2) (2 / 3) + (k + 1))) ^ 2) = fun _ : ℕ ↦ (-37 / 162 : ℝ) ^ 2 :=
      funext fun k ↦ by rw [hnat, show 1 + (k + 1) = 2 + k by omega, (htail k).2]
    rw [Function.comp_def, hcongr] at hzero
    have heq := tendsto_nhds_unique hzero tendsto_const_nhds
    norm_num at heq
  obtain ⟨htop, hu0, hb0⟩ := uInf_eq_zero_and_uBarInf_eq_zero_of_not_summable
    (by norm_num) (by norm_num) (by norm_num) htau0 hnsum
  refine ⟨htau0, htauU, hu2, fun t ht ↦ ?_, htop, hu0, hb0⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact (htail k).2

/-- Genuine momentum-overshooting dead-neuron trajectory `(η = 1, β = 1 / 2, ε = 1 / 2, v₀ = 1 / 2)`
where `τ₀ = 2 < ⊤` and `u_∞ = (-1687 / 512) u₀ < 0` via `uInf_eq_of_tauZero_eq_coe`. -/
theorem overshoot_dead_neuron_benchmark :
    tauZero 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) = 2 ∧
      uInf 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) =
        -(1687 / 512) * unstableInitU 1 (1 / 2) ∧
      uInf 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) < 0 := by
  have hu₀_pos : 0 < unstableInitU 1 (1 / 2) := by
    rw [unstableInitU_def]; exact Real.sqrt_pos.mpr (by norm_num)
  have hu₀_nn : 0 ≤ unstableInitU 1 (1 / 2) := hu₀_pos.le
  have hu₀_sq : (unstableInitU 1 (1 / 2)) ^ 2 = 5 / 2 := by
    rw [unstableInitU_sq (by norm_num) (by norm_num)]; norm_num
  have hu1 : uSeq 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) 1 =
      (5 / 8) * unstableInitU 1 (1 / 2) := by
    have h := uSeq_succ 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) 0
    rw [uSeq_zero, uPrev_zero, vSeq_zero] at h; simp only [hu₀_nn, ↓reduceIte] at h; linarith
  have hv1 : vSeq 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) 1 = -11 / 8 := by
    have h := vSeq_succ 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) 0
    rw [uSeq_zero, vSeq_zero, vPrev_zero] at h
    simp only [hu₀_nn, ↓reduceIte, hu₀_sq] at h; linarith
  have hu1_nn : 0 ≤ uSeq 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) 1 := by rw [hu1]; positivity
  have hu2 : uSeq 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) 2 =
      -(1367 / 1024) * unstableInitU 1 (1 / 2) := by
    have h := uSeq_succ 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) 1
    rw [uPrev_succ, uSeq_zero] at h
    simp only [hu1_nn, ↓reduceIte] at h
    rw [hu1, hv1] at h; linarith
  have hu2_neg : uSeq 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) 2 < 0 := by rw [hu2]; nlinarith
  have htau0 : tauZero 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) = 2 := by
    rw [tauZero_def]
    refine le_antisymm (sInf_le ⟨2, rfl, hu2_neg⟩) (le_sInf ?_)
    rintro _ ⟨n, rfl, hn⟩
    match n with
    | 0 => rw [uSeq_zero] at hn; linarith
    | 1 => linarith
    | k + 2 =>
      have hle : (2 : ℕ) ≤ k + 2 := by omega
      exact Nat.cast_le.mpr hle
  have huInf : uInf 1 (1 / 2) (unstableInitU 1 (1 / 2)) (1 / 2) =
      -(1687 / 512) * unstableInitU 1 (1 / 2) := by
    rw [uInf_eq_of_tauZero_eq_coe (by norm_num) (by norm_num) (by norm_num) htau0,
      uPrev_succ, hu2, hu1]; ring
  exact ⟨htau0, huInf, by rw [huInf]; nlinarith⟩

private lemma positive_momentum_phb_inv {u v : ℕ → ℝ}
    (hant : Antitone u)
    (hu_sub : ∀ t : ℕ, 2 ≤ t → 0 ≤ u t →
      u (t + 1) - u t = (1 / 100) * (u t - u (t - 1)) - (101 / 100) * u t * (v t) ^ 2)
    (hv_succ : ∀ t : ℕ, 2 ≤ t → 0 ≤ u t →
      v (t + 1) = (1 - (101 / 100) * (u t) ^ 2) * v t + (1 / 100) * (v t - v (t - 1)))
    (hu1 : u 1 = 4773 / 5000) (hv1 : v 1 = -1527 / 2000)
    (hu2_lo : (387 / 1000 : ℝ) ≤ u 2) (hu2_hi : u 2 ≤ 388 / 1000)
    (hv2_lo : (-75 / 1000 : ℝ) ≤ v 2) (hv2_hi : v 2 ≤ -74 / 1000) :
    ∀ k : ℕ,
      (3 / 10 : ℝ) + (17 / 200) * (181 / 200) ^ k ≤ u (2 + k) ∧
        u (2 + k) ≤ 1 / 2 ∧
        |v (2 + k)| ≤ (2 / 25) * (19 / 20) ^ k ∧
        (3 / 10 : ℝ) + (17 / 200) * (181 / 200) ^ (k + 1) ≤ u (3 + k) ∧
        u (3 + k) ≤ 1 / 2 ∧
        |v (3 + k)| ≤ (2 / 25) * (19 / 20) ^ (k + 1) ∧
        u (2 + k) - u (3 + k) ≤ (17 / 200) * (1 - 181 / 200) * (181 / 200) ^ k := by
  have hu2_nn : 0 ≤ u 2 := by linarith
  have hv2_sq : (v 2) ^ 2 ≤ (75 / 1000) ^ 2 := by nlinarith
  have hu2_sq_lo : (387 / 1000 : ℝ) ^ 2 ≤ (u 2) ^ 2 := by nlinarith
  have hu2_sq_hi : (u 2) ^ 2 ≤ (388 / 1000) ^ 2 := by nlinarith
  have hu3_sub : u 3 - u 2 = (1 / 100) * (u 2 - u 1) - (101 / 100) * u 2 * (v 2) ^ 2 :=
    hu_sub 2 le_rfl hu2_nn
  have hv3_eq : v 3 = (1 - (101 / 100) * (u 2) ^ 2) * v 2 + (1 / 100) * (v 2 - v 1) :=
    hv_succ 2 le_rfl hu2_nn
  have hdrop2 : u 2 - u 3 ≤ (17 / 200) * (1 - 181 / 200) := by
    rw [hu1] at hu3_sub
    nlinarith [mul_nonneg hu2_nn (sq_nonneg (v 2))]
  have hu3_lo : (3 / 10 : ℝ) + (17 / 200) * (181 / 200) ^ 1 ≤ u 3 := by linarith
  have hu3_hi : u 3 ≤ 1 / 2 := by
    have h23 : u 3 ≤ u 2 := hant (by omega : 2 ≤ 3)
    linarith
  have hv3_abs : |v 3| ≤ (2 / 25) * (19 / 20) ^ 1 := by
    rw [hv1] at hv3_eq
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  intro k
  induction k with
  | zero =>
    refine ⟨by norm_num; linarith, by linarith, ?_, hu3_lo, hu3_hi, hv3_abs,
      by simpa using hdrop2⟩
    rw [Nat.add_zero, pow_zero, mul_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | succ k ih =>
    rcases ih with ⟨_, _, hv_prev, hu_cur_lo, hu_cur_hi, hv_cur, hdrop_prev⟩
    have hidx2 : 2 + (k + 1) = 3 + k := by omega
    have hidx3 : 3 + (k + 1) = (3 + k) + 1 := by omega
    have hsk_nn : (0 : ℝ) ≤ (181 / 200) ^ k := pow_nonneg (by norm_num) k
    have hrk_nn : (0 : ℝ) ≤ (19 / 20) ^ k := pow_nonneg (by norm_num) k
    have hu_cur_nn : 0 ≤ u (3 + k) := by
      have hpos : (0 : ℝ) ≤ (181 / 200) ^ (k + 1) := pow_nonneg (by norm_num) (k + 1)
      linarith
    have hpow_r2 : ((19 / 20 : ℝ) ^ (k + 1)) ^ 2 ≤ (181 / 200 : ℝ) ^ (k + 1) := by
      rw [pow_right_comm (19 / 20 : ℝ) (k + 1) 2]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) (k + 1)
    have hv_cur_sq : (v (3 + k)) ^ 2 ≤ (4 / 625) * (181 / 200) ^ (k + 1) := by
      have hsq1 : (v (3 + k)) ^ 2 ≤ ((2 / 25 : ℝ) * (19 / 20) ^ (k + 1)) ^ 2 := by
        rw [← sq_abs (v (3 + k))]
        nlinarith [abs_nonneg (v (3 + k)), pow_nonneg (by norm_num : (0 : ℝ) ≤ 19 / 20) (k + 1)]
      have hsq2 : ((2 / 25 : ℝ) * (19 / 20) ^ (k + 1)) ^ 2 =
          (4 / 625) * ((19 / 20 : ℝ) ^ (k + 1)) ^ 2 := by ring
      linarith
    have hu_next_sub : u ((3 + k) + 1) - u (3 + k) =
        (1 / 100) * (u (3 + k) - u (2 + k)) -
          (101 / 100) * u (3 + k) * (v (3 + k)) ^ 2 := by
      simpa [show 3 + k - 1 = 2 + k by omega] using hu_sub (3 + k) (by omega) hu_cur_nn
    have hdrop_next : u (3 + k) - u ((3 + k) + 1) ≤
        (17 / 200) * (1 - 181 / 200) * (181 / 200) ^ (k + 1) := by
      have huv : u (3 + k) * (v (3 + k)) ^ 2 ≤
          (1 / 2) * ((4 / 625) * (181 / 200) ^ (k + 1)) := by
        calc u (3 + k) * (v (3 + k)) ^ 2
            ≤ (1 / 2) * (v (3 + k)) ^ 2 :=
              mul_le_mul_of_nonneg_right hu_cur_hi (sq_nonneg _)
          _ ≤ (1 / 2) * ((4 / 625) * (181 / 200) ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left hv_cur_sq (by norm_num)
      rw [pow_succ ((181 / 200 : ℝ)) k] at huv ⊢
      linarith
    have hu_next_lo :
        (3 / 10 : ℝ) + (17 / 200) * (181 / 200) ^ (k + 1 + 1) ≤ u ((3 + k) + 1) := by
      rw [pow_succ ((181 / 200 : ℝ)) (k + 1)]
      linarith
    have hu_next_hi : u ((3 + k) + 1) ≤ 1 / 2 := by
      have hstep : u ((3 + k) + 1) ≤ u (3 + k) := hant (Nat.le_succ (3 + k))
      linarith
    have hv_next_abs : |v ((3 + k) + 1)| ≤ (2 / 25) * (19 / 20) ^ (k + 1 + 1) := by
      have hv_eq : v ((3 + k) + 1) =
          (101 / 100 - (101 / 100) * (u (3 + k)) ^ 2) * v (3 + k) -
            (1 / 100) * v (2 + k) := by
        have h := hv_succ (3 + k) (by omega) hu_cur_nn
        have hp : 3 + k - 1 = 2 + k := by omega
        rw [hp] at h
        rw [h]
        ring
      have hu_ge_310 : (3 / 10 : ℝ) ≤ u (3 + k) := by
        have hpos : (0 : ℝ) ≤ (181 / 200) ^ (k + 1) := pow_nonneg (by norm_num) (k + 1)
        linarith only [hu_cur_lo, hpos]
      have hcoeff_nn : 0 ≤ 101 / 100 - (101 / 100) * (u (3 + k)) ^ 2 := by
        have husq : (u (3 + k)) ^ 2 ≤ 1 / 4 := by nlinarith only [hu_cur_hi, hu_cur_nn]
        linarith only [husq]
      have hcoeff_hi : 101 / 100 - (101 / 100) * (u (3 + k)) ^ 2 ≤ 9291 / 10000 := by
        have husq : (9 / 100 : ℝ) ≤ (u (3 + k)) ^ 2 := by nlinarith only [hu_ge_310]
        linarith only [husq]
      have htri : |v ((3 + k) + 1)| ≤
          (9291 / 10000) * |v (3 + k)| + (1 / 100) * |v (2 + k)| := by
        have hmul := mul_le_mul_of_nonneg_right hcoeff_hi (abs_nonneg (v (3 + k)))
        rw [hv_eq, sub_eq_add_neg]
        calc |(101 / 100 - (101 / 100) * (u (3 + k)) ^ 2) * v (3 + k) +
              -((1 / 100) * v (2 + k))|
            ≤ |(101 / 100 - (101 / 100) * (u (3 + k)) ^ 2) * v (3 + k)| +
              |-((1 / 100) * v (2 + k))| := abs_add_le _ _
          _ = (101 / 100 - (101 / 100) * (u (3 + k)) ^ 2) * |v (3 + k)| +
              (1 / 100) * |v (2 + k)| := by
              rw [abs_mul, abs_of_nonneg hcoeff_nn, abs_neg, abs_mul,
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
          _ ≤ (9291 / 10000) * |v (3 + k)| + (1 / 100) * |v (2 + k)| := by
              linarith only [hmul]
      rw [pow_succ ((19 / 20 : ℝ)) (k + 1)]
      rw [pow_succ ((19 / 20 : ℝ)) k] at hv_cur ⊢
      linarith only [htri, hv_cur, hv_prev, hrk_nn]
    rw [hidx2, hidx3]
    exact ⟨hu_cur_lo, hu_cur_hi, hv_cur, hu_next_lo, hu_next_hi, hv_next_abs, hdrop_next⟩

/-- Concrete strictly-positive-momentum PHB trajectory
`(η = 1, β = 1 / 100, ε = 1 / 4, v₀ = 3 / 5)` witnessing all hypotheses and conclusions of
Theorem 4.1 (`uInf_le_uBarInf` and `sq_sub_uBarInf_sq_le_sharpnessDropInf`) simultaneously on
`0 < β < 1`, with `τ₀ = ⊤`, `τ_u = 1`, `0 < u_∞`, and `coeffCvENN ≠ ⊤`. -/
theorem positive_momentum_phb_benchmark :
    tauZero 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) = ⊤ ∧
      tauU 1 (1 / 100) (1 / 4) (3 / 5) = 1 ∧
      0 < uInf 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) ∧
      coeffCvENN 1 (1 / 100) (1 / 4) (3 / 5) ≠ ⊤ ∧
      uInf 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) ≤
        uBarInf 1 (1 / 100) (1 / 4) (3 / 5) ∧
      (unstableInitU 1 (1 / 4)) ^ 2 - (uBarInf 1 (1 / 100) (1 / 4) (3 / 5)) ^ 2 ≤
        sharpnessDropInf 1 (1 / 100) (1 / 4) (3 / 5) := by
  have hu₀ : unstableInitU 1 (1 / 4) = 3 / 2 := by
    rw [unstableInitU_def, show (2 + (1 / 4 : ℝ)) / 1 = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hu1 : uSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) 1 = 4773 / 5000 := by
    rw [uSeq_succ, uSeq_zero, uPrev_zero, vSeq_zero, hu₀]; norm_num
  have hv1 : vSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) 1 = -1527 / 2000 := by
    rw [vSeq_succ, uSeq_zero, vSeq_zero, vPrev_zero, hu₀]; norm_num
  have hu2 : uSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) 2 =
      774228405783 / 2000000000000 := by
    rw [uSeq_succ, uPrev_succ, uSeq_zero, hu1, hv1, hu₀]; norm_num
  have hv2 : vSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) 2 =
      -372148126917 / 5000000000000 := by
    rw [vSeq_succ, vPrev_succ, vSeq_zero, hu1, hv1]; norm_num
  have hinv := positive_momentum_phb_inv
    (u := uSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5))
    (v := vSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5))
    (uSeq_antitone (by norm_num) (by norm_num) _ _)
    (fun t ht hut ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      have h := uSeq_succ_sub 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) (1 + m)
      simp only [Nat.add_comm 1 m, uPrev_succ, Nat.add_sub_cancel] at h ⊢
      simp only [show 0 ≤ uSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) (m + 1) from
        by simpa [Nat.add_comm] using hut, ↓reduceIte, mul_one] at h
      linarith)
    (fun t ht hut ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
      have h := vSeq_succ 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) (1 + m)
      simp only [Nat.add_comm 1 m, vPrev_succ, Nat.add_sub_cancel] at h ⊢
      simp only [show 0 ≤ uSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) (m + 1) from
        by simpa [Nat.add_comm] using hut, ↓reduceIte, mul_one] at h
      linarith)
    hu1 hv1 (by rw [hu2]; norm_num) (by rw [hu2]; norm_num)
    (by rw [hv2]; norm_num) (by rw [hv2]; norm_num)
  have hu_ge : ∀ n : ℕ,
      (3 / 10 : ℝ) ≤ uSeq 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) n := by
    intro n
    match n with
    | 0 => rw [uSeq_zero, hu₀]; norm_num
    | 1 => rw [hu1]; norm_num
    | k + 2 =>
      have hk := (hinv k).1
      have hpos : (0 : ℝ) ≤ (181 / 200) ^ k := pow_nonneg (by norm_num) k
      rw [Nat.add_comm k 2]
      linarith
  have htau0 : tauZero 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) = ⊤ := by
    rw [tauZero_eq_top_iff]
    intro n
    linarith [hu_ge n]
  have htauU : tauU 1 (1 / 100) (1 / 4) (3 / 5) = 1 := by
    rw [tauU_def]
    refine le_antisymm (sInf_le ⟨1, rfl, by rw [hu1]; norm_num⟩) (le_sInf ?_)
    rintro _ ⟨n, rfl, hn⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [uSeq_zero, hu₀] at hn; norm_num at hn
    · exact Nat.cast_le.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
  have huInf_pos : 0 < uInf 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) := by
    have hle : (3 / 10 : ℝ) ≤ uInf 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) := by
      rw [uInf_def]
      refine le_csInf ⟨_, 0, rfl⟩ ?_
      rintro _ ⟨n, rfl⟩
      exact hu_ge n
    linarith
  have hcv : coeffCvENN 1 (1 / 100) (1 / 4) (3 / 5) ≠ ⊤ :=
    (uBarInf_eq_div_tsum_of_uInf_pos (by norm_num) (by norm_num) (by norm_num)
      htau0 huInf_pos).1
  have hub : uInf 1 (1 / 100) (unstableInitU 1 (1 / 4)) (3 / 5) ≤
      uBarInf 1 (1 / 100) (1 / 4) (3 / 5) :=
    uInf_le_uBarInf (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) htau0
  have hdrop : (unstableInitU 1 (1 / 4)) ^ 2 - (uBarInf 1 (1 / 100) (1 / 4) (3 / 5)) ^ 2 ≤
      sharpnessDropInf 1 (1 / 100) (1 / 4) (3 / 5) :=
    sq_sub_uBarInf_sq_le_sharpnessDropInf (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) htau0
  exact ⟨htau0, htauU, huInf_pos, hcv, hub, hdrop⟩

end Papers.arxiv_2311_15051
