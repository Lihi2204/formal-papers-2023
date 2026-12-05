module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2310_07039/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Convergence Rate Sequence and Asymptotic Scaling Identities

Definition and asymptotic properties of the convergence rate sequence
`a_n = (n⁻¹ log n)^(α / (d + η α))` appearing in Theorem `thm:conv rate` and its corollaries.

## Main declarations

- `Papers.arxiv_2310_07039.convRateSeq`: the sequence
  $(n^{-1} \log n)^{\alpha / (d + \eta \alpha)}$.
- `Papers.arxiv_2310_07039.tendsto_convRateSeq_zero`: $a_n \to 0$.
- `Papers.arxiv_2310_07039.tendsto_convRateSeq_div_succ`: $a_n / a_{n+1} \to 1$.
- `Papers.arxiv_2310_07039.convRateSeq_rpow_inv_pow_mul_rpow`: scaling identity linking
  $a_n^{d/\alpha}$ and $a_n^\eta$ to $n^{-1} \log n$.
- `Papers.arxiv_2310_07039.convRateSeq_inv_mul_rpow_inv_neg_le`: polynomial bound on
  $a_n^{-1 - d/\alpha}$.
- `Papers.arxiv_2310_07039.tendsto_rpow_mul_exp_neg_mul_convRateSeq`: super-polynomial decay of
  $n^{P_1} \exp(-c n a_n^{d/\alpha})$.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2310_07039

/-- The convergence rate sequence $a_n = (n^{-1} \log n)^{\alpha / (d + \eta \alpha)}$. -/
noncomputable def convRateSeq (d : ℕ) (α η : ℝ) (n : ℕ) : ℝ :=
  (Real.log (n : ℝ) / (n : ℝ)) ^ (α / ((d : ℝ) + η * α))

/-- Definitional unfolding of `convRateSeq`. -/
theorem convRateSeq_def (d : ℕ) (α η : ℝ) (n : ℕ) :
    convRateSeq d α η n = (Real.log (n : ℝ) / (n : ℝ)) ^ (α / ((d : ℝ) + η * α)) := rfl

lemma convRateSeq_pos_of_two_le (d : ℕ) {α η : ℝ} {n : ℕ} (hn : 2 ≤ n) :
    0 < convRateSeq d α η n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos h1n
  exact Real.rpow_pos_of_pos (div_pos hlog hn_pos) _

lemma convRateSeq_nonneg (d : ℕ) (α η : ℝ) (n : ℕ) :
    0 ≤ convRateSeq d α η n := by
  cases n with
  | zero =>
    dsimp [convRateSeq]
    rw [Nat.cast_zero, Real.log_zero, zero_div]
    exact Real.rpow_nonneg le_rfl _
  | succ k =>
    have hlog_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1))
    exact Real.rpow_nonneg (div_nonneg hlog_nn (Nat.cast_nonneg _)) _

lemma tendsto_log_div_nat_zero : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) := by
    simpa [Asymptotics.isLittleO_iff_tendsto] using
      (isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one).tendsto_div_nhds_zero
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ)) atTop (𝓝 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  simpa only [Real.rpow_one] using h1

lemma tendsto_convRateSeq_zero (d : ℕ) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) :
    Tendsto (convRateSeq d α η) atTop (𝓝 0) := by
  have hexp : 0 < α / ((d : ℝ) + η * α) := div_pos hα (by positivity)
  have hpow : Tendsto (fun x : ℝ ↦ x ^ (α / ((d : ℝ) + η * α))) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ ↦ x ^ (α / ((d : ℝ) + η * α))) 0 :=
      (Real.continuous_rpow_const hexp.le).continuousAt
    simpa [Real.zero_rpow hexp.ne'] using hc.tendsto
  exact hpow.comp tendsto_log_div_nat_zero

lemma tendsto_convRateSeq_div_succ (d : ℕ) (α η : ℝ) :
    Tendsto (fun n ↦ convRateSeq d α η n / convRateSeq d α η (n + 1)) atTop (𝓝 1) := by
  have hratio_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  have hlog_add : Tendsto (fun n : ℕ ↦ Real.log (1 + 1 / (n : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
  have hlog_inv : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_ratio :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hsucc : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log (n : ℝ)) atTop (𝓝 1) := by
      have h1 :
          Tendsto (fun n : ℕ ↦ (1 : ℝ) + Real.log (1 + 1 / (n : ℝ)) * (Real.log (n : ℝ))⁻¹)
            atTop (𝓝 (1 + 0 * 0)) :=
        tendsto_const_nhds.add (hlog_add.mul hlog_inv)
      rw [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < n := by positivity
      have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hmul : (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [hmul, Real.log_mul hn_pos.ne' (by positivity), ← div_eq_mul_inv]
      field_simp [hlog_ne]
    simpa using hsucc.inv₀ one_ne_zero
  have hbase : Tendsto
      (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) / (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)))
      atTop (𝓝 (1 * 1)) := by
    refine (hlog_ratio.mul hratio_nat).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hlog1 : Real.log ((n : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
    field_simp [hn0, hn1, hlog1]
  rw [mul_one] at hbase
  have hp : ContinuousAt (fun x : ℝ ↦ x ^ (α / ((d : ℝ) + η * α))) 1 :=
    Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
  have hpow : Tendsto
      (fun n : ℕ ↦
        ((Real.log (n : ℝ) / (n : ℝ)) / (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))) ^
          (α / ((d : ℝ) + η * α))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using hp.tendsto.comp hbase
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_n1 : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have ha : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := (div_pos hlog_n hn_pos).le
  have hb : 0 ≤ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1) := (div_pos hlog_n1 hn1_pos).le
  simpa only [convRateSeq_def, Nat.cast_add, Nat.cast_one] using
    (Real.div_rpow ha hb (α / ((d : ℝ) + η * α)))

lemma convRateSeq_rpow_inv_pow_mul_rpow (d : ℕ) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) {n : ℕ}
    (hn : 2 ≤ n) :
    (convRateSeq d α η n ^ (1 / α)) ^ d * convRateSeq d α η n ^ η =
      Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hx_pos : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos hlog_pos hn_pos
  have hden : (d : ℝ) + η * α ≠ 0 := by positivity
  rw [convRateSeq_def, ← Real.rpow_mul hx_pos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
  have hexp : α / ((d : ℝ) + η * α) * (1 / α) * (d : ℝ) + α / ((d : ℝ) + η * α) * η = 1 := by
    field_simp [hα.ne', hden]
  rw [hexp, Real.rpow_one]

lemma convRateSeq_inv_mul_rpow_inv_neg_le (d : ℕ) {α η : ℝ} (hα : 0 < α) (hη : 0 < η) {n : ℕ}
    (hn : 3 ≤ n) :
    (convRateSeq d α η n)⁻¹ * (convRateSeq d α η n ^ (1 / α)) ^ (-((d : ℝ))) ≤
      (n : ℝ) ^ (((d : ℝ) + α) / ((d : ℝ) + η * α)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := by
    have h3 : (Real.exp 1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hn3 : Real.exp 1 ≤ n := h3.le.trans (by exact_mod_cast hn)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hn3
  have hx_ge : (n : ℝ)⁻¹ ≤ Real.log (n : ℝ) / (n : ℝ) := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right hlog_ge hn_pos.le
  have hx_pos : 0 < Real.log (n : ℝ) / (n : ℝ) := lt_of_lt_of_le (inv_pos.mpr hn_pos) hx_ge
  have hden : (d : ℝ) + η * α ≠ 0 := by positivity
  have hden_pos : 0 < (d : ℝ) + η * α := by positivity
  rw [convRateSeq_def, ← Real.rpow_neg_one, ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le,
    ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
  have hexp :
      α / ((d : ℝ) + η * α) * (-1) + α / ((d : ℝ) + η * α) * (1 / α) * (-((d : ℝ))) =
        -(((d : ℝ) + α) / ((d : ℝ) + η * α)) := by
    field_simp [hα.ne', hden]
    ring
  rw [hexp, Real.rpow_neg hx_pos.le, ← Real.inv_rpow hx_pos.le]
  have hinv_le : (Real.log (n : ℝ) / (n : ℝ))⁻¹ ≤ (n : ℝ) := by
    simpa using inv_anti₀ (inv_pos.mpr hn_pos) hx_ge
  exact Real.rpow_le_rpow (inv_nonneg.mpr hx_pos.le) hinv_le
    (div_nonneg (by positivity) hden_pos.le)

lemma tendsto_rpow_mul_exp_neg_mul_convRateSeq (d : ℕ) {α η P₁ c : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ P₁ *
        Real.exp (-c * (n : ℝ) * (convRateSeq d α η n ^ (1 / α)) ^ d))
      atTop (𝓝 0) := by
  set θ : ℝ := η * α / ((d : ℝ) + η * α)
  have hθ : 0 < θ := div_pos (mul_pos hη hα) (by positivity)
  have hlim_real : Tendsto (fun t : ℝ ↦ t ^ (P₁ / θ) * Real.exp (-c * t)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P₁ / θ) c hc
  have hlim_nat : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ θ) ^ (P₁ / θ) * Real.exp (-c * (n : ℝ) ^ θ)) atTop (𝓝 0) :=
    hlim_real.comp ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop)
  have hdom : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ P₁ * Real.exp (-c * (n : ℝ) * (convRateSeq d α η n ^ (1 / α)) ^ d) ≤
        ((n : ℝ) ^ θ) ^ (P₁ / θ) * Real.exp (-c * (n : ℝ) ^ θ) := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_ge : 1 ≤ Real.log (n : ℝ) := by
      have h3 : (Real.exp 1 : ℝ) < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc
        (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) :=
          Real.log_le_log (Real.exp_pos 1) (h3.le.trans (by exact_mod_cast hn))
    have hx_ge : (n : ℝ)⁻¹ ≤ Real.log (n : ℝ) / (n : ℝ) := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hlog_ge hn_pos.le
    have hx_pos : 0 < Real.log (n : ℝ) / (n : ℝ) := lt_of_lt_of_le (inv_pos.mpr hn_pos) hx_ge
    have hden : (d : ℝ) + η * α ≠ 0 := by positivity
    have hpow_ge : (n : ℝ) ^ θ ≤ (n : ℝ) * (convRateSeq d α η n ^ (1 / α)) ^ d := by
      rw [convRateSeq_def, ← Real.rpow_mul hx_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hx_pos.le]
      have hexp1 : α / ((d : ℝ) + η * α) * (1 / α) * (d : ℝ) = (d : ℝ) / ((d : ℝ) + η * α) := by
        field_simp [hα.ne', hden]
      rw [hexp1]
      have hmono : ((n : ℝ)⁻¹) ^ ((d : ℝ) / ((d : ℝ) + η * α)) ≤
          (Real.log (n : ℝ) / (n : ℝ)) ^ ((d : ℝ) / ((d : ℝ) + η * α)) :=
        Real.rpow_le_rpow (inv_nonneg.mpr hn_pos.le) hx_ge
          (div_nonneg (by positivity) (by positivity))
      rw [Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le] at hmono
      calc
        (n : ℝ) ^ θ = (n : ℝ) * (n : ℝ) ^ (-((d : ℝ) / ((d : ℝ) + η * α))) := by
          conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
          congr 1
          dsimp [θ]
          field_simp [hden]
          ring
        _ ≤ (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ^ ((d : ℝ) / ((d : ℝ) + η * α)) :=
          mul_le_mul_of_nonneg_left hmono hn_pos.le
    have hpow_eq : ((n : ℝ) ^ θ) ^ (P₁ / θ) = (n : ℝ) ^ P₁ := by
      rw [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ _ hθ.ne']
    rw [hpow_eq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hn_pos.le P₁)
    nlinarith
  exact squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) P₁) (Real.exp_pos _).le) hdom hlim_nat

end Papers.arxiv_2310_07039
