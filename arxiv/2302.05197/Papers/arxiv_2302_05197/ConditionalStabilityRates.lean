module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Kereta, B. Jin, "On the Convergence of
   Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces", arXiv:2302.05197
   (v1), https://arxiv.org/abs/2302.05197. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05197.ExactConvergence

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Convergence Rates for Conditionally Stable Operators

This module formalizes Section 3.3 and Appendix Lemma `lem:polyak_series` of Z. Kereta and B. Jin,
*On the Convergence of Stochastic Gradient Descent for Linear Inverse Problems in Banach Spaces*
(`arXiv:2302.05197v1`):
- Global and local conditional stability predicates (`eqn:cond-stab`, Remark 3.16) and injectivity
  (`SGD.tex:858-859`),
- Reduction of `0 < α ≤ 1` stability to `α = 1` on `B_p(x, x†) ≤ 1` (Remark 3.15(ii)),
- Polyak's series inequality (`lem:polyak_series`),
- Step-size divergence transfer from `∑ μ_k = ∞, μ_k → 0` to `∑ μ_k C_k = ∞` (`SGD.tex:860-864`),
- Polynomial and exponential convergence rates in expected Bregman distance (`thm:lin-main`) and
  its local conditional stability extension (Remark 3.16),
- Consistency of the `α > 1` rate with the exponential `α = 1` rate as `α → 1^+` (Remark 3.15(i)),
- Explicit exponential convergence rate for constant step sizes (`SGD.tex:865-870`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2302_05197

section PolyakSeriesLemma

/-- **Polyak's series inequality** (`lem:polyak_series`, `SGD.tex:1285-1295`):
let `(δ_n)` be a sequence of non-negative scalars, `(μ_n)` non-negative scalars, and `α > 0`.
If `δ_{n+1} ≤ δ_n - μ_{n+1} δ_n^{1 + α}` for all `n`, then for every `K : ℕ`,
`δ_K ≤ δ_0 (1 + α δ_0^α ∑_{n=1}^K μ_n)^{-1/α}`. -/
theorem polyak_series_ineq {δ μ : ℕ → ℝ} (hδ_nonneg : ∀ n, 0 ≤ δ n)
    (hμ_nonneg : ∀ n, 0 ≤ μ n) {α : ℝ} (hα : 0 < α)
    (hrec : ∀ n, δ (n + 1) ≤ δ n - μ (n + 1) * δ n ^ (1 + α)) (K : ℕ) :
    δ K ≤ δ 0 * (1 + α * δ 0 ^ α * ∑ n ∈ Finset.range K, μ (n + 1)) ^ (-(1 / α)) := by
  have hanti : Antitone δ := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hsub : 0 ≤ μ (n + 1) * δ n ^ (1 + α) :=
      mul_nonneg (hμ_nonneg (n + 1)) (Real.rpow_nonneg (hδ_nonneg n) _)
    linarith [hrec n]
  rcases eq_or_lt_of_le (hδ_nonneg K) with hK0 | hK_pos
  · rw [← hK0]
    refine mul_nonneg (hδ_nonneg 0) (Real.rpow_nonneg ?_ _)
    positivity [hδ_nonneg 0, Finset.sum_nonneg (s := Finset.range K) fun n _ ↦ hμ_nonneg (n + 1)]
  · have hn_pos : ∀ n ≤ K, 0 < δ n := fun n hn ↦ lt_of_lt_of_le hK_pos (hanti hn)
    have h0_pos : 0 < δ 0 := hn_pos 0 (Nat.zero_le K)
    have hbern : ∀ s : ℝ, 0 < s → s ≤ 1 → 1 + α * (1 - s) ≤ s ^ (-α) := by
      intro s hs_pos hs1
      rcases eq_or_lt_of_le hs1 with rfl | hs_lt
      · simp
      · let g : ℝ → ℝ := fun t ↦ t ^ (-α) + α * t
        have hcont : ContinuousOn g (Icc s 1) := by
          refine ContinuousOn.add (continuousOn_id.rpow_const fun t ht ↦ ?_)
            (continuousOn_id.const_mul α)
          exact Or.inl (lt_of_lt_of_le hs_pos ht.1).ne'
        have hderiv : ∀ t ∈ Ioo s 1, HasDerivAt g (-α * t ^ (-α - 1) + α) t := by
          intro t ht
          have ht_pos : 0 < t := lt_trans hs_pos ht.1
          have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-α)) (-α * t ^ (-α - 1)) t :=
            Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')
          have h2 : HasDerivAt (fun x : ℝ ↦ α * x) α t := by
            simpa using (hasDerivAt_id t).const_mul α
          exact h1.add h2
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (-α * · ^ (-α - 1) + α) hs_lt hcont
          hderiv
        have hc_pos : 0 < c := lt_trans hs_pos hc.1
        have hc_lt : c < 1 := hc.2
        have hcpow : 1 ≤ c ^ (-α - 1) := by
          have hexp_eq : c ^ (-α - 1) = (c⁻¹) ^ (α + 1) := by
            rw [Real.inv_rpow hc_pos.le, ← Real.rpow_neg hc_pos.le]
            ring_nf
          rw [hexp_eq]
          exact Real.one_le_rpow ((one_le_inv₀ hc_pos).mpr hc_lt.le) (by linarith)
        have hderiv_nonpos : -α * c ^ (-α - 1) + α ≤ 0 := by nlinarith
        have hdiff_nonpos : (g 1 - g s) / (1 - s) ≤ 0 := hslope.symm ▸ hderiv_nonpos
        have hnum_nonpos : g 1 - g s ≤ 0 := by
          by_contra hlt
          push Not at hlt
          have hdiv_pos : 0 < (g 1 - g s) / (1 - s) := div_pos hlt (by linarith)
          linarith
        dsimp only [g] at hnum_nonpos
        rw [Real.one_rpow, mul_one] at hnum_nonpos
        linarith
    have hstep_inv : ∀ n < K,
        δ n ^ (-α) + α * μ (n + 1) ≤ δ (n + 1) ^ (-α) := by
      intro n hn
      have hdn_pos : 0 < δ n := hn_pos n hn.le
      have hdn1_pos : 0 < δ (n + 1) := hn_pos (n + 1) hn
      set s : ℝ := δ (n + 1) / δ n
      have hs_pos : 0 < s := div_pos hdn1_pos hdn_pos
      have hs1 : s ≤ 1 := (div_le_one hdn_pos).mpr (hanti (Nat.le_succ n))
      have hb := hbern s hs_pos hs1
      have h1s : μ (n + 1) * δ n ^ α ≤ 1 - s := by
        have h1 : 1 - s = (δ n - δ (n + 1)) / δ n := by
          dsimp only [s]
          field_simp
        rw [h1, le_div_iff₀ hdn_pos]
        have hpow_eq : μ (n + 1) * δ n ^ α * δ n = μ (n + 1) * δ n ^ (1 + α) := by
          rw [mul_assoc, ← Real.rpow_add_one hdn_pos.ne', add_comm α 1]
        linarith [hrec n, hpow_eq]
      have hs_pow : s ^ (-α) = δ (n + 1) ^ (-α) / δ n ^ (-α) :=
        Real.div_rpow hdn1_pos.le hdn_pos.le (-α)
      have hcomb : 1 + α * (μ (n + 1) * δ n ^ α) ≤ δ (n + 1) ^ (-α) / δ n ^ (-α) := by
        rw [← hs_pow]
        nlinarith [h1s, hb]
      have hdn_inv_pos : 0 < δ n ^ (-α) := Real.rpow_pos_of_pos hdn_pos (-α)
      have hmul := (le_div_iff₀ hdn_inv_pos).mp hcomb
      have hcancel : δ n ^ α * δ n ^ (-α) = 1 := by
        rw [← Real.rpow_add hdn_pos, add_neg_cancel, Real.rpow_zero]
      calc
        δ n ^ (-α) + α * μ (n + 1)
          = (1 + α * (μ (n + 1) * δ n ^ α)) * δ n ^ (-α) := by
              rw [add_mul, one_mul, mul_assoc, mul_assoc, hcancel, mul_one]
        _ ≤ δ (n + 1) ^ (-α) := hmul
    have hsum_inv_le : ∀ m ≤ K,
        δ 0 ^ (-α) + α * ∑ n ∈ Finset.range m, μ (n + 1) ≤ δ m ^ (-α) := by
      intro m hm
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        have ih' := ih (Nat.le_of_succ_le hm)
        linarith [hstep_inv k hm]
    have hsum_inv :
        δ 0 ^ (-α) + α * ∑ n ∈ Finset.range K, μ (n + 1) ≤ δ K ^ (-α) :=
      hsum_inv_le K le_rfl
    set B : ℝ := 1 + α * δ 0 ^ α * ∑ n ∈ Finset.range K, μ (n + 1)
    have hB_pos : 0 < B :=
      by positivity [h0_pos, Finset.sum_nonneg (s := Finset.range K) fun n _ ↦ hμ_nonneg (n + 1)]
    have hfac : δ 0 ^ (-α) * B ≤ δ K ^ (-α) := by
      have hcancel : δ 0 ^ (-α) * δ 0 ^ α = 1 := by
        rw [← Real.rpow_add h0_pos, neg_add_cancel, Real.rpow_zero]
      have heq : δ 0 ^ (-α) * B = δ 0 ^ (-α) + α * ∑ n ∈ Finset.range K, μ (n + 1) := by
        dsimp only [B]
        rw [mul_add, mul_one]
        congr 1
        calc
          δ 0 ^ (-α) * (α * δ 0 ^ α * ∑ n ∈ Finset.range K, μ (n + 1))
            = (δ 0 ^ (-α) * δ 0 ^ α) * (α * ∑ n ∈ Finset.range K, μ (n + 1)) := by ring
          _ = α * ∑ n ∈ Finset.range K, μ (n + 1) := by rw [hcancel, one_mul]
      linarith
    have hinv_le : (δ K ^ (-α))⁻¹ ≤ (δ 0 ^ (-α) * B)⁻¹ :=
      inv_anti₀ (mul_pos (Real.rpow_pos_of_pos h0_pos (-α)) hB_pos) hfac
    have hpow_le := Real.rpow_le_rpow (inv_nonneg.mpr (Real.rpow_nonneg hK_pos.le (-α)))
      hinv_le (by positivity : 0 ≤ 1 / α)
    have hlhs_eq : (δ K ^ (-α))⁻¹ ^ (1 / α) = δ K := by
      rw [← Real.rpow_neg hK_pos.le, ← Real.rpow_mul hK_pos.le, neg_neg,
        mul_one_div_cancel hα.ne', Real.rpow_one]
    have hrhs_eq : (δ 0 ^ (-α) * B)⁻¹ ^ (1 / α) = δ 0 * B ^ (-(1 / α)) := by
      rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg h0_pos.le (-α)))
        (inv_nonneg.mpr hB_pos.le),
        ← Real.rpow_neg h0_pos.le, ← Real.rpow_mul h0_pos.le, neg_neg,
        mul_one_div_cancel hα.ne', Real.rpow_one, Real.inv_rpow hB_pos.le,
        ← Real.rpow_neg hB_pos.le]
    rwa [hlhs_eq, hrhs_eq] at hpow_le

end PolyakSeriesLemma

section ConditionalStabilityDef

variable {N : ℕ} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace.IsSmoothNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Hölder conditional stability condition** (`eqn:cond-stab`):
`B_p(x, x†)^α ≤ C_α^{-1} ‖A x - A x†‖^p` for all `x : X`. -/
def IsConditionallyStable (r : ℝ≥0∞)
    (A : Fin N → X →L[ℝ] Y) (xDagger : X) (p α C_α : ℝ) : Prop :=
  ∀ x : X, bregman p x xDagger ^ α ≤
    C_α⁻¹ * ‖kaczmarzOp r A x - kaczmarzOp r A xDagger‖ ^ p

/-- **Local Hölder conditional stability condition** (`SGD.tex:873-880`, Remark 3.16):
`B_p(x, x†)^α ≤ C_α^{-1} ‖A x - A x†‖^p` for all `x : X` in the Bregman sublevel set
`{x | B_p(x, x†) ≤ B₀}`. -/
def IsLocallyConditionallyStable (r : ℝ≥0∞)
    (A : Fin N → X →L[ℝ] Y) (xDagger : X) (p α C_α B₀ : ℝ) : Prop :=
  ∀ x : X, bregman p x xDagger ≤ B₀ →
    bregman p x xDagger ^ α ≤ C_α⁻¹ * ‖kaczmarzOp r A x - kaczmarzOp r A xDagger‖ ^ p

/-- Global conditional stability implies local conditional stability on every sublevel set `B₀`. -/
theorem IsConditionallyStable.isLocallyConditionallyStable {r : ℝ≥0∞}
    {A : Fin N → X →L[ℝ] Y} {xDagger : X} {p α C_α : ℝ}
    (h : IsConditionallyStable r A xDagger p α C_α) (B₀ : ℝ) :
    IsLocallyConditionallyStable r A xDagger p α C_α B₀ :=
  fun x _ ↦ h x

/-- **Reduction of `0 < α ≤ 1` stability to `α = 1` on `B_p(x, x†) ≤ 1`**
(`SGD.tex:848-851`, Remark 3.15(ii)): when `0 < α ≤ 1` and `B₀ ≤ 1`, local `α`-conditional
stability on `{x | B_p(x, x†) ≤ B₀}` implies local `1`-conditional stability with the same
constant `C_α` since `B_p(x, x†) ≤ B_p(x, x†)^α`. -/
theorem isLocallyConditionallyStable_one_of_le_one (r : ℝ≥0∞)
    (A : Fin N → X →L[ℝ] Y) (xDagger : X) {p α C_α B₀ : ℝ}
    (hp : 1 < p) (hα_le : α ≤ 1) (hB₀ : B₀ ≤ 1)
    (hstab : IsLocallyConditionallyStable r A xDagger p α C_α B₀) :
    IsLocallyConditionallyStable r A xDagger p 1 C_α B₀ := by
  intro x hb
  have hb_nonneg : 0 ≤ bregman p x xDagger := bregman_nonneg hp x xDagger
  have hb_le_one : bregman p x xDagger ≤ 1 := hb.trans hB₀
  rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
  · have h0 := hstab x hb
    rw [← hb0] at h0 ⊢
    rw [Real.zero_rpow one_ne_zero]
    exact (Real.rpow_nonneg le_rfl α).trans h0
  · exact (Real.rpow_le_rpow_of_exponent_ge hb_pos hb_le_one hα_le).trans (hstab x hb)

/-- Conditional stability implies injectivity of `A` and uniqueness of solutions to `A x = y`
(`SGD.tex:858-859`). -/
theorem injective_of_isConditionallyStable [StrictConvexSpace ℝ X] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (A : Fin N → X →L[ℝ] Y) (xDagger : X) {p α C_α : ℝ} (hp : 1 < p)
    (hstab : IsConditionallyStable r A xDagger p α C_α)
    (x : X) (hx : kaczmarzOp r A x = kaczmarzOp r A xDagger) :
    x = xDagger := by
  have hp0 : p ≠ 0 := by linarith
  have hle := hstab x
  rw [hx, sub_self, norm_zero, Real.zero_rpow hp0, mul_zero] at hle
  have hb0 : bregman p x xDagger = 0 := by
    by_contra hne
    have hpos : 0 < bregman p x xDagger ^ α :=
      Real.rpow_pos_of_pos (lt_of_le_of_ne (bregman_nonneg hp x xDagger) (Ne.symm hne)) α
    linarith
  exact (bregman_eq_zero_iff hp).mp hb0

end ConditionalStabilityDef

section ConditionalStabilityRates

variable {N : ℕ} {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedSpace.IsSmoothNorm X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace X] [NormedSpace.IsSmoothNorm X] in
/-- **Step-size divergence transfers to `(μ_k C_k)`** (`SGD.tex:860-864`):
if `μ_k ≥ 0`, `∑_{k=1}^∞ μ_k = ∞`, and `lim_{k→∞} μ_k = 0`, then for `p > 1` and `C_α > 0`,
the sequence `μ_k C_k = μ_k C_N C_α (1 - L_max^{p^*} (G / p^*) μ_k^{p^* - 1})` also diverges. -/
theorem not_summable_stepsize_mul_condStabConst [NeZero N] (r : ℝ≥0∞)
    {p G C_α : ℝ} (hp : 1 < p) (hC_α : 0 < C_α) (A : Fin N → X →L[ℝ] Y)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hμ_div : ¬ Summable (fun k ↦ μ (k + 1)))
    (hμ_zero : Tendsto (fun k ↦ μ (k + 1)) atTop (𝓝 0)) :
    ¬ Summable (fun k ↦ μ (k + 1) * (kaczmarzNormConst N r p * C_α *
      (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
        μ (k + 1) ^ (Real.conjExponent p - 1)))) := by
  intro hs
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hq1_pos : 0 < qStar - 1 := sub_pos.mpr hpq.symm.lt
  have hpow_zero : Tendsto (fun k ↦ μ (k + 1) ^ (qStar - 1)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hq1_pos.ne'] using hμ_zero.rpow_const (Or.inr hq1_pos.le)
  let C_seq : ℕ → ℝ := fun k ↦ kaczmarzNormConst N r p * C_α *
    (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1))
  set cLim : ℝ := kaczmarzNormConst N r p * C_α
  have hcLim_pos : 0 < cLim := mul_pos (kaczmarzNormConst_pos N r p) hC_α
  have hC_lim : Tendsto C_seq atTop (𝓝 cLim) := by
    have h1 : Tendsto (fun k ↦ 1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1))
        atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow_zero)
    simpa [C_seq, cLim, mul_one] using tendsto_const_nhds.mul h1
  have hev : ∀ᶠ k in atTop, cLim / 2 ≤ C_seq k :=
    hC_lim.eventually (Ici_mem_nhds (half_lt_self hcLim_pos))
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  have hs_shift : Summable (fun k ↦ μ (k + K + 1) * C_seq (k + K)) := by
    simpa [Nat.add_right_comm] using (summable_nat_add_iff K).mpr hs
  have hs_half : Summable (fun k ↦ μ (k + K + 1) * (cLim / 2)) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hμ_nonneg (k + K + 1)) (half_pos hcLim_pos).le)
      (fun k ↦ mul_le_mul_of_nonneg_left (hK (k + K) (Nat.le_add_left K k))
        (hμ_nonneg (k + K + 1)))
      hs_shift
  have hs_tail : Summable (fun k ↦ μ (k + K + 1)) := by
    have hpos : 0 < cLim / 2 := half_pos hcLim_pos
    exact (hs_half.const_smul (cLim / 2)⁻¹).congr fun k ↦ by
      rw [smul_eq_mul, mul_comm (cLim / 2)⁻¹, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  exact hμ_div ((summable_nat_add_iff K).mp (by simpa [Nat.add_right_comm] using hs_tail))

private lemma integral_rpow_ge_of_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (prob : Measure Ω)
    [IsProbabilityMeasure prob] {f : Ω → ℝ} {α : ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f prob) (hf_pow_int : Integrable (fun ω ↦ f ω ^ α) prob)
    (hα : 1 ≤ α) :
    (∫ ω, f ω ∂prob) ^ α ≤ ∫ ω, f ω ^ α ∂prob := by
  set m : ℝ := ∫ ω, f ω ∂prob
  have hm_nonneg : 0 ≤ m := integral_nonneg hf_nonneg
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · rw [← hm0, Real.zero_rpow (by linarith)]
    exact integral_nonneg fun ω ↦ Real.rpow_nonneg (hf_nonneg ω) α
  · have htangent : ∀ x : ℝ, 0 ≤ x → m ^ α + α * m ^ (α - 1) * (x - m) ≤ x ^ α := by
      intro x hx
      let g : ℝ → ℝ := fun t ↦ t ^ α - m ^ α - α * m ^ (α - 1) * (t - m)
      have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt g (α * (t ^ (α - 1) - m ^ (α - 1))) t := by
        intro t ht
        have h1 := Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')
        have h2 : HasDerivAt (fun y : ℝ ↦ m ^ α + α * m ^ (α - 1) * (y - m))
            (α * m ^ (α - 1)) t := by
          simpa using
            ((hasDerivAt_id t).sub_const m).const_mul (α * m ^ (α - 1)) |>.const_add (m ^ α)
        have h12 := h1.sub h2
        have hfun : (fun y : ℝ ↦ y ^ α - (m ^ α + α * m ^ (α - 1) * (y - m))) = g := by
          ext u
          dsimp only [g]
          ring
        have hd : α * t ^ (α - 1) - α * m ^ (α - 1) = α * (t ^ (α - 1) - m ^ (α - 1)) := by
          ring
        rw [← hfun, ← hd]
        exact h12
      rcases lt_trichotomy m x with hmx | rfl | hxm
      · have hcont : ContinuousOn g (Icc m x) := by
          refine ContinuousOn.sub ?_ ?_
          · exact (continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Icc m x) ↦
              Or.inl (lt_of_lt_of_le hm_pos ht.1).ne').sub continuousOn_const
          · exact (continuousOn_id.sub continuousOn_const).const_mul (α * m ^ (α - 1))
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
          (fun t ↦ α * (t ^ (α - 1) - m ^ (α - 1))) hmx hcont
          (fun t ht ↦ hderiv t (lt_trans hm_pos ht.1))
        have hpow_le : m ^ (α - 1) ≤ c ^ (α - 1) :=
          Real.rpow_le_rpow hm_pos.le hc.1.le (by linarith)
        have hderiv_nonneg : 0 ≤ α * (c ^ (α - 1) - m ^ (α - 1)) := by nlinarith
        have hnum_nonneg : 0 ≤ g x - g m := by
          by_contra hlt
          push Not at hlt
          have hdiv_neg : (g x - g m) / (x - m) < 0 := div_neg_of_neg_of_pos hlt (by linarith)
          linarith
        have hgm : g m = 0 := by simp [g]
        dsimp only [g] at hnum_nonneg
        linarith
      · simp
      · rcases eq_or_lt_of_le hx with rfl | hx_pos
        · have hne : (α : ℝ) ≠ 0 := by linarith
          rw [Real.zero_rpow hne]
          have hpow : m ^ (α - 1) * m = m ^ α := by
            rw [← Real.rpow_add_one hm_pos.ne', sub_add_cancel]
          have hrew : m ^ α + α * m ^ (α - 1) * (0 - m) = (1 - α) * m ^ α := by
            calc
              m ^ α + α * m ^ (α - 1) * (0 - m) = m ^ α - α * (m ^ (α - 1) * m) := by ring
              _ = m ^ α - α * m ^ α := by rw [hpow]
              _ = (1 - α) * m ^ α := by ring
          rw [hrew]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hm_pos.le α)
        · have hcont : ContinuousOn g (Icc x m) := by
            refine ContinuousOn.sub ?_ ?_
            · exact (continuousOn_id.rpow_const fun (t : ℝ) (ht : t ∈ Icc x m) ↦
                Or.inl (lt_of_lt_of_le hx_pos ht.1).ne').sub continuousOn_const
            · exact (continuousOn_id.sub continuousOn_const).const_mul (α * m ^ (α - 1))
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
            (fun t ↦ α * (t ^ (α - 1) - m ^ (α - 1))) hxm hcont
            (fun t ht ↦ hderiv t (lt_trans hx_pos ht.1))
          have hpow_le : c ^ (α - 1) ≤ m ^ (α - 1) :=
            Real.rpow_le_rpow (lt_trans hx_pos hc.1).le hc.2.le (by linarith)
          have hderiv_nonpos : α * (c ^ (α - 1) - m ^ (α - 1)) ≤ 0 := by nlinarith
          have hnum_nonneg : 0 ≤ g x := by
            have hgm : g m = 0 := by simp [g]
            by_contra hlt
            push Not at hlt
            have hpos_slope : 0 < (g m - g x) / (m - x) := div_pos (by linarith) (by linarith)
            linarith
          dsimp only [g] at hnum_nonneg
          linarith
    have hsub_int : Integrable (fun ω ↦ f ω - m) prob := hf_int.sub (integrable_const m)
    have hmul_int : Integrable (fun ω ↦ α * m ^ (α - 1) * (f ω - m)) prob :=
      hsub_int.const_mul (α * m ^ (α - 1))
    have hint_aff : Integrable (fun ω ↦ m ^ α + α * m ^ (α - 1) * (f ω - m)) prob :=
      (integrable_const (m ^ α)).add hmul_int
    have hle_int := integral_mono hint_aff hf_pow_int fun ω ↦ htangent (f ω) (hf_nonneg ω)
    have hint_eq : ∫ ω, (m ^ α + α * m ^ (α - 1) * (f ω - m)) ∂prob = m ^ α := by
      have hconst_int : ∫ _ : Ω, m ^ α ∂prob = m ^ α := by
        rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      have hconst_m : ∫ _ : Ω, m ∂prob = m := by
        rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      rw [integral_add (integrable_const (m ^ α)) hmul_int,
        integral_const_mul, integral_sub hf_int (integrable_const m),
        hconst_int, hconst_m]
      have hm_eq : ∫ ω, f ω ∂prob = m := rfl
      rw [hm_eq]
      ring
    linarith

/-- **Convergence rates under local Hölder conditional stability** (`SGD.tex:873-880`, Remark 3.16):
because `0 < C_k` forces `L_max^{p^*} (G / p^*) μ_{k+1}^{p^* - 1} ≤ 1`, Lemma
`bregman_sgdIterates_le_initial` keeps every iterate `x_k(ω)` inside the initial Bregman sublevel
set `{x | B_p(x, x†) ≤ B_p(x₀, x†)}`, so all convergence rates of `thm:lin-main` hold assuming
conditional stability only on `{x | B_p(x, x†) ≤ B_p(x₀, x†)}`. -/
theorem local_conditional_stability_rates [NeZero N] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p G α C_α : ℝ} (hp : 1 < p) (hα : 1 ≤ α) (hC_α : 0 < C_α)
    [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xDagger : X) (hxDagger : ∀ i : Fin N, A i xDagger = y i)
    (x₀ : X) (hstab : IsLocallyConditionallyStable r A xDagger p α C_α (bregman p x₀ xDagger))
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hC_pos : ∀ k, 0 < kaczmarzNormConst N r p * C_α *
      (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
        μ (k + 1) ^ (Real.conjExponent p - 1)))
    (hμC_div : ¬ Summable (fun k ↦ μ (k + 1) * (kaczmarzNormConst N r p * C_α *
      (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
        μ (k + 1) ^ (Real.conjExponent p - 1)))))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k))
    (h_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (idx (k + 1)) inferInstance) (ℱ k) prob)
    (h_unif : ∀ k (j : Fin N), prob (idx (k + 1) ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹) :
    Tendsto (fun k ↦ ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob)
      atTop (𝓝 0) ∧
    (1 < α → ∀ k : ℕ,
      ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob ≤
        bregman p x₀ xDagger *
          (1 + (α - 1) * bregman p x₀ xDagger ^ (α - 1) *
            ∑ j ∈ Finset.range k, μ (j + 1) * (kaczmarzNormConst N r p * C_α *
              (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
                μ (j + 1) ^ (Real.conjExponent p - 1)))) ^ (-(1 / (α - 1)))) ∧
    (α = 1 → ∀ k : ℕ,
      ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob ≤
        Real.exp (-∑ j ∈ Finset.range k, μ (j + 1) * (kaczmarzNormConst N r p * C_α *
          (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
            μ (j + 1) ^ (Real.conjExponent p - 1)))) *
          bregman p x₀ xDagger) := by
  have hp_pos : 0 < p := by linarith
  have hC_N : 0 < kaczmarzNormConst N r p := kaczmarzNormConst_pos N r p
  have hnorm_eq : ∀ x : X,
      kaczmarzNormConst N r p / p * ‖kaczmarzOp r A x - WithLp.toLp r y‖ ^ p ≤
        totalObj p A y x :=
    fun x ↦ kaczmarzNormConst_mul_norm_le_totalObj r hp_pos A y x
  have hG_pos : 0 < G := hG.1
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < qStar := hpq.symm.pos
  have hexp : (p - 1) * qStar = p := by
    have hp0 : p ≠ 0 := by linarith
    have hq0 : qStar ≠ 0 := by linarith
    have hconj := hpq.inv_add_inv_eq_one
    field_simp [hp0, hq0] at hconj
    linarith
  have hμ_bound : ∀ m, maxBlockNorm A ^ qStar * (G / qStar) * μ (m + 1) ^ (qStar - 1) ≤ 1 := by
    intro m
    have hCm := hC_pos m
    have hCNα : 0 < kaczmarzNormConst N r p * C_α := mul_pos hC_N hC_α
    linarith [(mul_nonneg_iff_of_pos_left hCNα).mp hCm.le]
  let C_seq : ℕ → ℝ := fun k ↦ kaczmarzNormConst N r p * C_α *
    (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1))
  set stepFn : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p jY A y (μ (m + 1)) i x
  let Δ : ℕ → Ω → ℝ := fun k ω ↦ bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger
  have hΔ_int : ∀ k, Integrable (Δ k) prob := fun k ↦ by
    have hrew : Δ k = fun ω ↦ bregman p (pathEval stepFn x₀ k (pathPrefix idx k ω)) xDagger := by
      ext ω
      dsimp only [Δ]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx k
      (fun σ ↦ ‖bregman p (pathEval stepFn x₀ k σ) xDagger‖)
    exact Integrable.of_bound
      ((stronglyMeasurable_comp_pathPrefix idx k
        (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
        (fun σ ↦ bregman p (pathEval stepFn x₀ k σ) xDagger)).mono (ℱ.le k)).aestronglyMeasurable
      B (Eventually.of_forall hB)
  have hΔ_pow_int : ∀ k, Integrable (fun ω ↦ Δ k ω ^ α) prob := fun k ↦ by
    have hrew : (fun ω ↦ Δ k ω ^ α) =
        fun ω ↦ bregman p (pathEval stepFn x₀ k (pathPrefix idx k ω)) xDagger ^ α := by
      ext ω
      dsimp only [Δ]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx k
      (fun σ ↦ ‖bregman p (pathEval stepFn x₀ k σ) xDagger ^ α‖)
    exact Integrable.of_bound
      ((stronglyMeasurable_comp_pathPrefix idx k
        (fun m hm ↦ (h_adap m).mono (ℱ.mono hm) le_rfl)
        (fun σ ↦ bregman p (pathEval stepFn x₀ k σ) xDagger ^ α)).mono
          (ℱ.le k)).aestronglyMeasurable
      B (Eventually.of_forall hB)
  have hcond_le : ∀ k, prob[Δ (k + 1) | ℱ k] ≤ᵐ[prob]
      fun ω ↦ Δ k ω - μ (k + 1) * C_seq k * Δ k ω ^ α := by
    intro k
    let H : X → Fin N → ℝ := fun x j ↦
      bregman p x xDagger - μ (k + 1) * (stochGrad jY A y j x) (x - xDagger) +
        G / qStar * μ (k + 1) ^ qStar * ‖stochGrad jY A y j x‖ ^ qStar
    have hpwise : ∀ ω : Ω,
        Δ (k + 1) ω ≤ H (pathEval stepFn x₀ k (pathPrefix idx k ω)) (idx (k + 1) ω) := by
      intro ω
      have hpath := congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx k) ω
      dsimp only [Δ, H]
      rw [← hpath]
      have hdesc := bregman_sgdStep_le hp hG jY A y (μ (k + 1)) (idx (k + 1) ω)
        (sgdIterates p jY A y μ x₀ idx k ω) xDagger
      rwa [abs_of_nonneg (hμ_nonneg (k + 1))] at hdesc
    have hH_int :
        Integrable (fun ω ↦ H (pathEval stepFn x₀ k (pathPrefix idx k ω)) (idx (k + 1) ω))
          prob := by
      let H' : (Fin k → Fin N) × Fin N → ℝ := fun ⟨σ, j⟩ ↦ H (pathEval stepFn x₀ k σ) j
      obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx (k + 1)
        (fun σ ↦ ‖H (pathEval stepFn x₀ k fun m ↦ σ (Fin.castSucc m)) (σ ⟨k, Nat.lt_succ_self k⟩)‖)
      have hm1 : Measurable[ℱ (k + 1)] (pathPrefix idx k) :=
        measurable_pathPrefix idx k
          (fun m hm ↦ (h_adap m).mono (ℱ.mono (hm.trans (Nat.le_succ k))) le_rfl)
      have hm2 : Measurable[ℱ (k + 1)] (idx (k + 1)) := h_adap (k + 1)
      have hm_pair : Measurable (fun ω ↦ H' (pathPrefix idx k ω, idx (k + 1) ω)) :=
        (measurable_of_finite H').comp ((hm1.prodMk hm2).mono (ℱ.le (k + 1)) le_rfl)
      refine Integrable.of_bound hm_pair.stronglyMeasurable.aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ ?_)
      have hBω := hB ω
      have hsub_eq :
          (fun m : Fin k ↦ pathPrefix idx (k + 1) ω (Fin.castSucc m)) = pathPrefix idx k ω := rfl
      have hlast_eq : pathPrefix idx (k + 1) ω ⟨k, Nat.lt_succ_self k⟩ = idx (k + 1) ω := rfl
      rwa [hsub_eq, hlast_eq] at hBω
    have hmono := MeasureTheory.condExp_mono (m := ℱ k) (hΔ_int (k + 1)) hH_int
      (Eventually.of_forall hpwise)
    have hce := condExp_comp_pathPrefix ℱ prob idx h_adap h_indep h_unif k
      (fun σ j ↦ H (pathEval stepFn x₀ k σ) j)
    filter_upwards [hmono, hce] with ω hω1 hω2
    refine hω1.trans (hω2.le.trans ?_)
    set xk : X := pathEval stepFn x₀ k (pathPrefix idx k ω)
    have hxk_eq : xk = sgdIterates p jY A y μ x₀ idx k ω :=
      (congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx k) ω).symm
    have hΔxk : Δ k ω = bregman p xk xDagger := by
      dsimp only [Δ]
      rw [← hxk_eq]
    have hxk_sub : bregman p xk xDagger ≤ bregman p x₀ xDagger := by
      rw [hxk_eq]
      exact bregman_sgdIterates_le_initial hp hG hjY A y xDagger hxDagger μ hμ_nonneg hμ_bound
        x₀ idx k ω
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hsum1 : (∑ j : Fin N, bregman p xk xDagger) = (N : ℝ) * bregman p xk xDagger := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum2 : (∑ j : Fin N, μ (k + 1) * (stochGrad jY A y j xk) (xk - xDagger)) =
        (N : ℝ) * (p * μ (k + 1) * totalObj p A y xk) := by
      have hterm : ∀ j : Fin N, μ (k + 1) * (stochGrad jY A y j xk) (xk - xDagger) =
          p * μ (k + 1) * blockObj p A y j xk := fun j ↦ by
        rw [stochGrad_apply_sub hp hjY A y j xk xDagger (hxDagger j)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [totalObj_def]
      field_simp
    have hsum3 : (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar * ‖stochGrad jY A y j xk‖ ^ qStar) ≤
        (N : ℝ) *
          (p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar * totalObj p A y xk) := by
      have hterm : ∀ j : Fin N, ‖stochGrad jY A y j xk‖ ^ qStar ≤
          maxBlockNorm A ^ qStar * (p * blockObj p A y j xk) := fun j ↦ by
        have h1 := norm_stochGrad_le hp hjY A y j xk
        have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le
        rw [Real.mul_rpow (maxBlockNorm_nonneg A) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), hexp] at hpow
        have hblock : p * blockObj p A y j xk = ‖A j xk - y j‖ ^ p := by
          rw [blockObj_def, mul_div_cancel₀ _ hp_pos.ne']
        rwa [hblock]
      have hle_sum :
          (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar * ‖stochGrad jY A y j xk‖ ^ qStar) ≤
            ∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar *
              (maxBlockNorm A ^ qStar * (p * blockObj p A y j xk)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j)
          (mul_nonneg (div_nonneg hG_pos.le hq_pos.le) (Real.rpow_nonneg (hμ_nonneg _) qStar))
      refine hle_sum.trans_eq ?_
      have hmul_sum :
          (∑ j : Fin N, G / qStar * μ (k + 1) ^ qStar *
            (maxBlockNorm A ^ qStar * (p * blockObj p A y j xk))) =
            p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar *
              ∑ j : Fin N, blockObj p A y j xk := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have htot_eq : ∑ j : Fin N, blockObj p A y j xk = (N : ℝ) * totalObj p A y xk := by
        rw [totalObj_def]
        field_simp
      rw [hmul_sum, htot_eq]
      ring
    have havg : (N : ℝ)⁻¹ * ∑ j : Fin N, H xk j ≤
        bregman p xk xDagger - p * μ (k + 1) *
          (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
            totalObj p A y xk := by
      dsimp only [H]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1, hsum2, mul_add, mul_sub]
      rw [← mul_assoc (N : ℝ)⁻¹ (N : ℝ) (bregman p xk xDagger), inv_mul_cancel₀ hN_pos.ne', one_mul,
        ← mul_assoc (N : ℝ)⁻¹ (N : ℝ) (p * μ (k + 1) * totalObj p A y xk),
        inv_mul_cancel₀ hN_pos.ne', one_mul]
      have h3' := mul_le_mul_of_nonneg_left hsum3 (inv_nonneg.mpr hN_pos.le)
      rw [← mul_assoc (N : ℝ)⁻¹ (N : ℝ) _, inv_mul_cancel₀ hN_pos.ne', one_mul] at h3'
      have hmu_pow : μ (k + 1) ^ qStar = μ (k + 1) * μ (k + 1) ^ (qStar - 1) := by
        rcases eq_or_lt_of_le (hμ_nonneg (k + 1)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hq_pos.ne', zero_mul]
        · rw [← Real.rpow_one_add' hpos.le (by linarith : (1 : ℝ) + (qStar - 1) ≠ 0),
            add_sub_cancel]
      have hrew :
          p * maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ qStar * totalObj p A y xk =
            p * μ (k + 1) * (maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
              totalObj p A y xk := by
        rw [hmu_pow]
        ring
      rw [hrew] at h3'
      linarith
    have hfactor_nonneg :
        0 ≤ 1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1) := by
      have hCk := hC_pos k
      have hCNα : 0 < kaczmarzNormConst N r p * C_α := mul_pos hC_N hC_α
      exact (mul_nonneg_iff_of_pos_left hCNα).mp hCk.le
    have hobj_stab :
        kaczmarzNormConst N r p * C_α / p * bregman p xk xDagger ^ α ≤ totalObj p A y xk := by
      have h1 := hstab xk hxk_sub
      have hAx : kaczmarzOp r A xDagger = WithLp.toLp r y := by
        ext i
        simp [hxDagger i]
      rw [hAx] at h1
      have h2 : C_α * bregman p xk xDagger ^ α ≤ ‖kaczmarzOp r A xk - WithLp.toLp r y‖ ^ p :=
        (le_inv_mul_iff₀ hC_α).mp h1
      have h3 := hnorm_eq xk
      calc
        kaczmarzNormConst N r p * C_α / p * bregman p xk xDagger ^ α
          = kaczmarzNormConst N r p / p * (C_α * bregman p xk xDagger ^ α) := by ring
        _ ≤ kaczmarzNormConst N r p / p * ‖kaczmarzOp r A xk - WithLp.toLp r y‖ ^ p :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ totalObj p A y xk := h3
    have hprod_lb :
        μ (k + 1) * C_seq k * bregman p xk xDagger ^ α ≤
          p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
            totalObj p A y xk := by
      have hcoef_nonneg :
          0 ≤ p * μ (k + 1) *
            (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) :=
        mul_nonneg (mul_nonneg hp_pos.le (hμ_nonneg (k + 1))) hfactor_nonneg
      have hmul := mul_le_mul_of_nonneg_left hobj_stab hcoef_nonneg
      have hrew :
          p * μ (k + 1) * (1 - maxBlockNorm A ^ qStar * (G / qStar) * μ (k + 1) ^ (qStar - 1)) *
              (kaczmarzNormConst N r p * C_α / p * bregman p xk xDagger ^ α) =
            μ (k + 1) * C_seq k * bregman p xk xDagger ^ α := by
        dsimp only [C_seq]
        field_simp
      exact hrew ▸ hmul
    rw [hΔxk]
    linarith
  let d : ℕ → ℝ := fun k ↦ ∫ ω, Δ k ω ∂prob
  have hd_nonneg : ∀ k, 0 ≤ d k := fun k ↦ integral_nonneg fun ω ↦ bregman_nonneg hp _ _
  have hd0 : d 0 = bregman p x₀ xDagger := by
    dsimp only [d, Δ]
    simp_rw [sgdIterates_zero]
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have hd_rec : ∀ k, d (k + 1) ≤ d k - μ (k + 1) * C_seq k * d k ^ α := by
    intro k
    have hint_rhs : Integrable (fun ω ↦ Δ k ω - μ (k + 1) * C_seq k * Δ k ω ^ α) prob :=
      (hΔ_int k).sub ((hΔ_pow_int k).const_mul (μ (k + 1) * C_seq k))
    have hce_int := integral_mono_ae integrable_condExp hint_rhs (hcond_le k)
    rw [integral_condExp (ℱ.le k), integral_sub (hΔ_int k) ((hΔ_pow_int k).const_mul _),
      integral_const_mul] at hce_int
    have hjensen := integral_rpow_ge_of_one_le prob (fun ω ↦ bregman_nonneg hp _ _)
      (hΔ_int k) (hΔ_pow_int k) hα
    have hμC_nonneg : 0 ≤ μ (k + 1) * C_seq k := mul_nonneg (hμ_nonneg (k + 1)) (hC_pos k).le
    have hmul : μ (k + 1) * C_seq k * d k ^ α ≤ μ (k + 1) * C_seq k * ∫ ω, Δ k ω ^ α ∂prob :=
      mul_le_mul_of_nonneg_left hjensen hμC_nonneg
    dsimp only [d]
    linarith
  have hd_anti : Antitone d := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have h1 : 0 ≤ μ (k + 1) * C_seq k * d k ^ α :=
      mul_nonneg (mul_nonneg (hμ_nonneg (k + 1)) (hC_pos k).le) (Real.rpow_nonneg (hd_nonneg k) _)
    linarith [hd_rec k]
  have hd_lim : Tendsto d atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hex : ∃ K : ℕ, d K < ε
    · obtain ⟨K, hK⟩ := hex
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg k)]
      exact (hd_anti hk).trans_lt hK
    · push Not at hex
      have hind : ∀ n : ℕ, ∑ j ∈ Finset.range n, μ (j + 1) * C_seq j * d j ^ α ≤ d 0 - d n := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ]
          linarith [hd_rec m]
      have hacc : ∀ K : ℕ, ε ^ α * ∑ j ∈ Finset.range K, μ (j + 1) * C_seq j ≤ d 0 := by
        intro K
        have hterm_ge :
            ε ^ α * ∑ j ∈ Finset.range K, μ (j + 1) * C_seq j ≤
              ∑ j ∈ Finset.range K, μ (j + 1) * C_seq j * d j ^ α := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : ε ^ α ≤ d j ^ α := Real.rpow_le_rpow hε.le (hex j) (by linarith)
          exact (mul_le_mul_of_nonneg_right h1
            (mul_nonneg (hμ_nonneg (j + 1)) (hC_pos j).le)).trans_eq (mul_comm _ _)
        linarith [hind K, hd_nonneg K]
      have hsummable_prod : Summable (fun j ↦ ε ^ α * (μ (j + 1) * C_seq j)) := by
        refine summable_of_sum_range_le (c := d 0) (fun j ↦ mul_nonneg (by positivity)
          (mul_nonneg (hμ_nonneg (j + 1)) (hC_pos j).le)) fun K ↦ ?_
        rw [← Finset.mul_sum]
        exact hacc K
      have hεα_pos : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
      exact False.elim (hμC_div ((hsummable_prod.const_smul (ε ^ α)⁻¹).congr fun j ↦ by
        rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hεα_pos.ne', one_mul]))
  refine ⟨hd_lim, ?_, ?_⟩
  · intro hα_gt k
    let μ_seq : ℕ → ℝ := fun n ↦ if n = 0 then 0 else μ n * C_seq (n - 1)
    have hμ_seq_nonneg : ∀ n, 0 ≤ μ_seq n := fun n ↦ by
      cases n with
      | zero => simp [μ_seq]
      | succ n =>
        simp only [μ_seq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        exact mul_nonneg (hμ_nonneg (n + 1)) (hC_pos n).le
    have hμ_seq_rec : ∀ n, d (n + 1) ≤ d n - μ_seq (n + 1) * d n ^ (1 + (α - 1)) := fun n ↦ by
      have h1 := hd_rec n
      have hexp1 : (1 : ℝ) + (α - 1) = α := by ring
      simpa only [μ_seq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hexp1] using h1
    have hpolyak := polyak_series_ineq hd_nonneg hμ_seq_nonneg (sub_pos.mpr hα_gt) hμ_seq_rec k
    have hsum_eq :
        ∑ j ∈ Finset.range k, μ_seq (j + 1) = ∑ j ∈ Finset.range k, μ (j + 1) * C_seq j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [μ_seq]
    rwa [hd0, hsum_eq] at hpolyak
  · rintro rfl k
    have hstep_exp : ∀ j : ℕ, d (j + 1) ≤ Real.exp (-(μ (j + 1) * C_seq j)) * d j := by
      intro j
      have hj := hd_rec j
      rw [Real.rpow_one] at hj
      have h1 : 1 - μ (j + 1) * C_seq j ≤ Real.exp (-(μ (j + 1) * C_seq j)) := by
        linarith [Real.add_one_le_exp (-(μ (j + 1) * C_seq j))]
      have h2 : d (j + 1) ≤ (1 - μ (j + 1) * C_seq j) * d j := by linarith
      exact h2.trans (mul_le_mul_of_nonneg_right h1 (hd_nonneg j))
    have hprod_exp :
        ∀ m : ℕ, d m ≤ Real.exp (-∑ j ∈ Finset.range m, μ (j + 1) * C_seq j) * d 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, neg_add, Real.exp_add,
          mul_comm (Real.exp (-∑ j ∈ Finset.range m, _)), mul_assoc]
        exact (hstep_exp m).trans
          (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
    have hres := hprod_exp k
    rwa [hd0] at hres

/-- **Convergence rates under Hölder conditional stability** (`thm:lin-main`):
suppose `A` satisfies the conditional stability bound `B_p(x, x†)^α ≤ C_α^{-1} ‖A x - y‖_{ℓ^r}^p`
for some `α ≥ 1` and `C_α > 0`. With `C_N = kaczmarzNormConst N r p > 0` (`lem:Kaczmarz-basic`)
and `C_k = C_N C_α (1 - L_max^{p^*} (G_{p^*} / p^*) μ_k^{p^* - 1}) > 0` satisfying `μ_k ≥ 0` and
`∑_{k=1}^∞ μ_k C_k = ∞`:
1. `lim_{k→∞} 𝔼[B_p(x_k, x†)] = 0`;
2. If `α > 1`, then for every `k : ℕ`,
   `𝔼[B_p(x_k, x†)] ≤ B_p(x_0, x†) (1 + (α - 1) B_p(x_0, x†)^{α - 1} ∑_{j=1}^k μ_j C_j)^{-1/(α-1)}`;
3. If `α = 1`, then for every `k : ℕ`,
   `𝔼[B_p(x_k, x†)] ≤ exp(-∑_{j=1}^k μ_j C_j) B_p(x_0, x†)`. -/
theorem conditional_stability_rates [NeZero N] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p G α C_α : ℝ} (hp : 1 < p) (hα : 1 ≤ α) (hC_α : 0 < C_α)
    [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xDagger : X) (hxDagger : ∀ i : Fin N, A i xDagger = y i)
    (hstab : IsConditionallyStable r A xDagger p α C_α)
    (μ : ℕ → ℝ) (hμ_nonneg : ∀ k, 0 ≤ μ k)
    (hC_pos : ∀ k, 0 < kaczmarzNormConst N r p * C_α *
      (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
        μ (k + 1) ^ (Real.conjExponent p - 1)))
    (hμC_div : ¬ Summable (fun k ↦ μ (k + 1) * (kaczmarzNormConst N r p * C_α *
      (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
        μ (k + 1) ^ (Real.conjExponent p - 1)))))
    (x₀ : X) {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k))
    (h_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (idx (k + 1)) inferInstance) (ℱ k) prob)
    (h_unif : ∀ k (j : Fin N), prob (idx (k + 1) ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹) :
    Tendsto (fun k ↦ ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob)
      atTop (𝓝 0) ∧
    (1 < α → ∀ k : ℕ,
      ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob ≤
        bregman p x₀ xDagger *
          (1 + (α - 1) * bregman p x₀ xDagger ^ (α - 1) *
            ∑ j ∈ Finset.range k, μ (j + 1) * (kaczmarzNormConst N r p * C_α *
              (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
                μ (j + 1) ^ (Real.conjExponent p - 1)))) ^ (-(1 / (α - 1)))) ∧
    (α = 1 → ∀ k : ℕ,
      ∫ ω, bregman p (sgdIterates p jY A y μ x₀ idx k ω) xDagger ∂prob ≤
        Real.exp (-∑ j ∈ Finset.range k, μ (j + 1) * (kaczmarzNormConst N r p * C_α *
          (1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
            μ (j + 1) ^ (Real.conjExponent p - 1)))) *
          bregman p x₀ xDagger) :=
  local_conditional_stability_rates r hp hα hC_α hG hjY A y xDagger hxDagger x₀
    (hstab.isLocallyConditionallyStable _) μ hμ_nonneg hC_pos hμC_div ℱ prob idx
    h_adap h_indep h_unif

/-- **Consistency of convergence rates as `α → 1^+`** (`SGD.tex:841`, Remark (i)):
`lim_{α → 1^+} B_0 (1 + (α - 1) B_0^{α - 1} S)^{-1/(α-1)} = exp(-S) B_0`. -/
theorem tendsto_polyak_rate_at_one {B₀ S : ℝ} (hB₀ : 0 ≤ B₀) (hS : 0 ≤ S) :
    Tendsto
      (fun α : ℝ ↦ B₀ * (1 + (α - 1) * B₀ ^ (α - 1) * S) ^ (-(1 / (α - 1))))
      (𝓝[>] 1) (𝓝 (Real.exp (-S) * B₀)) := by
  rcases eq_or_lt_of_le hB₀ with rfl | hB₀_pos
  · have hev : (fun α : ℝ ↦ (0 : ℝ) * (1 + (α - 1) * (0 : ℝ) ^ (α - 1) * S) ^ (-(1 / (α - 1)))) =
        fun _ ↦ 0 := by
      ext α
      ring
    rw [hev, mul_zero]
    exact tendsto_const_nhds
  · have hslope_log :
        Tendsto (fun u : ℝ ↦ Real.log (1 + u * B₀ ^ u * S) / u) (𝓝[>] 0) (𝓝 S) := by
      have hzero : Real.log 1 = 0 := Real.log_one
      have hderiv1 : HasDerivWithinAt (fun u : ℝ ↦ u * B₀ ^ u * S) S (Ioi 0) 0 := by
        rw [hasDerivWithinAt_iff_tendsto]
        have hlimB : Tendsto (fun u : ℝ ↦ B₀ ^ u * S) (𝓝[>] 0) (𝓝 (B₀ ^ (0 : ℝ) * S)) := by
          have h1 : Tendsto (fun u : ℝ ↦ B₀ ^ u) (𝓝 0) (𝓝 (B₀ ^ (0 : ℝ))) :=
            (Real.continuous_const_rpow hB₀_pos.ne').tendsto 0
          exact (h1.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
        rw [Real.rpow_zero, one_mul] at hlimB
        have hdiff_lim : Tendsto (fun u : ℝ ↦ ‖B₀ ^ u * S - S‖) (𝓝[>] 0) (𝓝 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hlimB)
        refine hdiff_lim.congr' (Eventually.of_forall fun u ↦ ?_)
        rcases eq_or_ne u 0 with rfl | hu
        · simp
        · simp only [zero_mul, sub_zero, smul_eq_mul, Real.norm_eq_abs, ← abs_inv, ← abs_mul]
          congr 1
          field_simp
      have hderiv2 : HasDerivWithinAt (fun u : ℝ ↦ 1 + u * B₀ ^ u * S) S (Ioi 0) 0 := by
        simpa using hderiv1.const_add 1
      have hderiv_log :
          HasDerivWithinAt (fun u : ℝ ↦ Real.log (1 + u * B₀ ^ u * S)) S (Ioi 0) 0 := by
        have h1 : (1 : ℝ) + 0 * B₀ ^ (0 : ℝ) * S ≠ 0 := by norm_num
        simpa [one_div, mul_one] using hderiv2.log h1
      rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv_log
      have hslope_eq : ∀ᶠ u : ℝ in 𝓝[>] 0,
          slope (fun v : ℝ ↦ Real.log (1 + v * B₀ ^ v * S)) 0 u =
            Real.log (1 + u * B₀ ^ u * S) / u := by
        filter_upwards [self_mem_nhdsWithin] with u _
        simp [slope_def_field, Real.log_one]
      have hderiv_log' : Tendsto (slope (fun v : ℝ ↦ Real.log (1 + v * B₀ ^ v * S)) 0)
          (𝓝[>] 0) (𝓝 S) :=
        hderiv_log.mono_left (nhdsWithin_mono _ fun _ hx ↦ ⟨hx, ne_of_gt hx⟩)
      exact hderiv_log'.congr' hslope_eq
    have hneg_exp :
        Tendsto (fun u : ℝ ↦ (1 + u * B₀ ^ u * S) ^ (-(1 / u))) (𝓝[>] 0) (𝓝 (Real.exp (-S))) := by
      have hpow_eq :
          ∀ᶠ u : ℝ in 𝓝[>] 0,
            Real.exp (-(Real.log (1 + u * B₀ ^ u * S) / u)) =
              (1 + u * B₀ ^ u * S) ^ (-(1 / u)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu_pos : 0 < u := hu
        have hbase_pos : 0 < 1 + u * B₀ ^ u * S := by positivity
        rw [Real.rpow_def_of_pos hbase_pos]
        congr 1
        ring
      have hexp_lim :
          Tendsto (fun u : ℝ ↦ Real.exp (-(Real.log (1 + u * B₀ ^ u * S) / u)))
            (𝓝[>] 0) (𝓝 (Real.exp (-S))) :=
        (Real.continuous_exp.tendsto (-S)).comp hslope_log.neg
      exact hexp_lim.congr' hpow_eq
    have hshift : Tendsto (fun α : ℝ ↦ α - 1) (𝓝[>] 1) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id (X := ℝ)).sub continuous_const |>.tendsto 1).mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp))
        (Eventually.mono self_mem_nhdsWithin fun _ h ↦ sub_pos.mpr h)
    have hcomp := hneg_exp.comp hshift
    have hmul := (tendsto_const_nhds (x := B₀)).mul hcomp
    simpa [mul_comm B₀] using hmul

/-- **Constant step-size exponential convergence rate for `α = 1`** (`SGD.tex:865-870`):
if `μ_k = μ_0 > 0` satisfies `1 - L_max^{p^*} (G_{p^*} / p^*) μ_0^{p^* - 1} = 1 / 2` and `α = 1`,
then for every `k : ℕ`,
`𝔼[B_p(x_k, x†)] ≤ (1 - 2^{-p} L_max^{-p} (p^* / G_{p^*})^{p / p^*} C_N C_1)^k B_p(x_0, x†)`. -/
theorem const_stepsize_exp_rate [NeZero N] (r : ℝ≥0∞) [Fact (1 ≤ r)]
    {p G C₁ μ₀ : ℝ} (hp : 1 < p) (hC₁ : 0 < C₁) (hμ₀ : 0 < μ₀)
    [UniformConvexSpace X] [NormedSpace.IsSmoothNorm (StrongDual ℝ X)]
    (hG : NormedSpace.IsQSmoothBregmanWith (StrongDual ℝ X) (Real.conjExponent p) G)
    {jY : Y → StrongDual ℝ Y} (hjY : ∀ w : Y, jY w ∈ NormedSpace.dualitySetP p w)
    (A : Fin N → X →L[ℝ] Y) (y : Fin N → Y)
    (xDagger : X) (hxDagger : ∀ i : Fin N, A i xDagger = y i)
    (hstab : IsConditionallyStable r A xDagger p 1 C₁)
    (hμ_eq : 1 - maxBlockNorm A ^ Real.conjExponent p * (G / Real.conjExponent p) *
      μ₀ ^ (Real.conjExponent p - 1) = 1 / 2)
    (x₀ : X) {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (idx : ℕ → Ω → Fin N)
    (h_adap : ∀ k, Measurable[ℱ k] (idx k))
    (h_indep : ∀ k,
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (idx (k + 1)) inferInstance) (ℱ k) prob)
    (h_unif : ∀ k (j : Fin N), prob (idx (k + 1) ⁻¹' {j}) = (N : ℝ≥0∞)⁻¹) (k : ℕ) :
    ∫ ω, bregman p (sgdIterates p jY A y (fun _ ↦ μ₀) x₀ idx k ω) xDagger ∂prob ≤
      (1 - (2 : ℝ) ^ (-p) * maxBlockNorm A ^ (-p) *
        (Real.conjExponent p / G) ^ (p / Real.conjExponent p) *
        kaczmarzNormConst N r p * C₁) ^ k *
        bregman p x₀ xDagger := by
  have hp_pos : 0 < p := by linarith
  set C_N : ℝ := kaczmarzNormConst N r p
  have hC_N : 0 < C_N := kaczmarzNormConst_pos N r p
  have hnorm_eq :
      ∀ x : X, C_N / p * ‖kaczmarzOp r A x - WithLp.toLp r y‖ ^ p ≤ totalObj p A y x :=
    fun x ↦ kaczmarzNormConst_mul_norm_le_totalObj r hp_pos A y x
  have hG_pos : 0 < G := hG.1
  set qStar : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate qStar := Real.HolderConjugate.conjExponent hp
  have hq_pos : 0 < qStar := hpq.symm.pos
  have hp_ne : p ≠ 0 := by linarith
  have hq_ne : qStar ≠ 0 := by linarith
  have hexp : (p - 1) * qStar = p := by
    have hconj := hpq.inv_add_inv_eq_one
    field_simp [hp_ne, hq_ne] at hconj
    linarith
  have hq1_eq : qStar - 1 = qStar / p := by
    have hconj := hpq.inv_add_inv_eq_one
    field_simp [hp_ne, hq_ne] at hconj ⊢
    linarith
  have hL_pos : 0 < maxBlockNorm A := by
    by_contra hle
    push Not at hle
    have hL0 : maxBlockNorm A = 0 := le_antisymm hle (maxBlockNorm_nonneg A)
    have hzero : 1 - maxBlockNorm A ^ qStar * (G / qStar) * μ₀ ^ (qStar - 1) = 1 := by
      simp [hL0, Real.zero_rpow hq_pos.ne']
    linarith [hμ_eq, hzero]
  set μ : ℕ → ℝ := fun _ ↦ μ₀
  set stepFn : ℕ → Fin N → X → X := fun m i x ↦ sgdStep p jY A y (μ (m + 1)) i x
  let Δ : ℕ → Ω → ℝ := fun m ω ↦ bregman p (sgdIterates p jY A y μ x₀ idx m ω) xDagger
  have hΔ_int : ∀ m, Integrable (Δ m) prob := fun m ↦ by
    have hrew : Δ m = fun ω ↦ bregman p (pathEval stepFn x₀ m (pathPrefix idx m ω)) xDagger := by
      ext ω
      dsimp only [Δ]
      rw [sgdIterates_eq_pathEval]
    rw [hrew]
    obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx m
      (fun σ ↦ ‖bregman p (pathEval stepFn x₀ m σ) xDagger‖)
    exact Integrable.of_bound
      ((stronglyMeasurable_comp_pathPrefix idx m
        (fun j hm ↦ (h_adap j).mono (ℱ.mono hm) le_rfl)
        (fun σ ↦ bregman p (pathEval stepFn x₀ m σ) xDagger)).mono (ℱ.le m)).aestronglyMeasurable
      B (Eventually.of_forall hB)
  have hcond_le : ∀ m, prob[Δ (m + 1) | ℱ m] ≤ᵐ[prob]
      fun ω ↦ (1 - μ₀ * (C_N * C₁ * (1 / 2))) * Δ m ω := by
    intro m
    let H : X → Fin N → ℝ := fun x j ↦
      bregman p x xDagger - μ₀ * (stochGrad jY A y j x) (x - xDagger) +
        G / qStar * μ₀ ^ qStar * ‖stochGrad jY A y j x‖ ^ qStar
    have hpwise : ∀ ω : Ω,
        Δ (m + 1) ω ≤ H (pathEval stepFn x₀ m (pathPrefix idx m ω)) (idx (m + 1) ω) := by
      intro ω
      have hpath := congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx m) ω
      dsimp only [Δ, H]
      rw [← hpath]
      have hdesc := bregman_sgdStep_le hp hG jY A y μ₀ (idx (m + 1) ω)
        (sgdIterates p jY A y μ x₀ idx m ω) xDagger
      rwa [abs_of_nonneg hμ₀.le] at hdesc
    have hH_int :
        Integrable (fun ω ↦ H (pathEval stepFn x₀ m (pathPrefix idx m ω)) (idx (m + 1) ω))
          prob := by
      let H' : (Fin m → Fin N) × Fin N → ℝ := fun ⟨σ, j⟩ ↦ H (pathEval stepFn x₀ m σ) j
      obtain ⟨B, hB⟩ := exists_bound_pathPrefix idx (m + 1)
        (fun σ ↦ ‖H (pathEval stepFn x₀ m fun j ↦ σ (Fin.castSucc j)) (σ ⟨m, Nat.lt_succ_self m⟩)‖)
      have hm1 : Measurable[ℱ (m + 1)] (pathPrefix idx m) :=
        measurable_pathPrefix idx m
          (fun j hm ↦ (h_adap j).mono (ℱ.mono (hm.trans (Nat.le_succ m))) le_rfl)
      have hm2 : Measurable[ℱ (m + 1)] (idx (m + 1)) := h_adap (m + 1)
      have hm_pair : Measurable (fun ω ↦ H' (pathPrefix idx m ω, idx (m + 1) ω)) :=
        (measurable_of_finite H').comp ((hm1.prodMk hm2).mono (ℱ.le (m + 1)) le_rfl)
      refine Integrable.of_bound hm_pair.stronglyMeasurable.aestronglyMeasurable B
        (Eventually.of_forall fun ω ↦ ?_)
      have hBω := hB ω
      have hsub_eq :
          (fun j : Fin m ↦ pathPrefix idx (m + 1) ω (Fin.castSucc j)) = pathPrefix idx m ω := rfl
      have hlast_eq : pathPrefix idx (m + 1) ω ⟨m, Nat.lt_succ_self m⟩ = idx (m + 1) ω := rfl
      rwa [hsub_eq, hlast_eq] at hBω
    have hmono := MeasureTheory.condExp_mono (m := ℱ m) (hΔ_int (m + 1)) hH_int
      (Eventually.of_forall hpwise)
    have hce := condExp_comp_pathPrefix ℱ prob idx h_adap h_indep h_unif m
      (fun σ j ↦ H (pathEval stepFn x₀ m σ) j)
    filter_upwards [hmono, hce] with ω hω1 hω2
    refine hω1.trans (hω2.le.trans ?_)
    set xm : X := pathEval stepFn x₀ m (pathPrefix idx m ω)
    have hΔxm : Δ m ω = bregman p xm xDagger := by
      dsimp only [Δ]
      rw [congrFun (sgdIterates_eq_pathEval p jY A y μ x₀ idx m) ω]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hsum1 : (∑ j : Fin N, bregman p xm xDagger) = (N : ℝ) * bregman p xm xDagger := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum2 : (∑ j : Fin N, μ₀ * (stochGrad jY A y j xm) (xm - xDagger)) =
        (N : ℝ) * (p * μ₀ * totalObj p A y xm) := by
      have hterm : ∀ j : Fin N, μ₀ * (stochGrad jY A y j xm) (xm - xDagger) =
          p * μ₀ * blockObj p A y j xm := fun j ↦ by
        rw [stochGrad_apply_sub hp hjY A y j xm xDagger (hxDagger j)]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [totalObj_def]
      field_simp
    have hsum3 : (∑ j : Fin N, G / qStar * μ₀ ^ qStar * ‖stochGrad jY A y j xm‖ ^ qStar) ≤
        (N : ℝ) * (p * maxBlockNorm A ^ qStar * (G / qStar) * μ₀ ^ qStar * totalObj p A y xm) := by
      have hterm : ∀ j : Fin N, ‖stochGrad jY A y j xm‖ ^ qStar ≤
          maxBlockNorm A ^ qStar * (p * blockObj p A y j xm) := fun j ↦ by
        have h1 := norm_stochGrad_le hp hjY A y j xm
        have hpow := Real.rpow_le_rpow (norm_nonneg _) h1 hq_pos.le
        rw [Real.mul_rpow (maxBlockNorm_nonneg A) (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), hexp] at hpow
        have hblock : p * blockObj p A y j xm = ‖A j xm - y j‖ ^ p := by
          rw [blockObj_def, mul_div_cancel₀ _ hp_pos.ne']
        rwa [hblock]
      have hle_sum : (∑ j : Fin N, G / qStar * μ₀ ^ qStar * ‖stochGrad jY A y j xm‖ ^ qStar) ≤
          ∑ j : Fin N, G / qStar * μ₀ ^ qStar *
            (maxBlockNorm A ^ qStar * (p * blockObj p A y j xm)) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hterm j)
          (mul_nonneg (div_nonneg hG_pos.le hq_pos.le) (Real.rpow_nonneg hμ₀.le qStar))
      have hmul_sum :
          (∑ j : Fin N, G / qStar * μ₀ ^ qStar *
            (maxBlockNorm A ^ qStar * (p * blockObj p A y j xm))) =
            p * maxBlockNorm A ^ qStar * (G / qStar) * μ₀ ^ qStar *
              ∑ j : Fin N, blockObj p A y j xm := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have htot_eq : ∑ j : Fin N, blockObj p A y j xm = (N : ℝ) * totalObj p A y xm := by
        rw [totalObj_def]
        field_simp
      rw [hmul_sum, htot_eq] at hle_sum
      linarith
    have havg : (N : ℝ)⁻¹ * ∑ j : Fin N, H xm j ≤
        bregman p xm xDagger - p * μ₀ * (1 / 2) * totalObj p A y xm := by
      dsimp only [H]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1, hsum2, mul_add, mul_sub]
      rw [← mul_assoc (N : ℝ)⁻¹ (N : ℝ) (bregman p xm xDagger), inv_mul_cancel₀ hN_pos.ne', one_mul,
        ← mul_assoc (N : ℝ)⁻¹ (N : ℝ) (p * μ₀ * totalObj p A y xm),
        inv_mul_cancel₀ hN_pos.ne', one_mul]
      have h3' := mul_le_mul_of_nonneg_left hsum3 (inv_nonneg.mpr hN_pos.le)
      rw [← mul_assoc (N : ℝ)⁻¹ (N : ℝ) _, inv_mul_cancel₀ hN_pos.ne', one_mul] at h3'
      have hmu_pow : μ₀ ^ qStar = μ₀ * μ₀ ^ (qStar - 1) := by
        rw [← Real.rpow_one_add' hμ₀.le (by linarith : (1 : ℝ) + (qStar - 1) ≠ 0), add_sub_cancel]
      have hrew :
          p * maxBlockNorm A ^ qStar * (G / qStar) * μ₀ ^ qStar * totalObj p A y xm =
            p * μ₀ * (maxBlockNorm A ^ qStar * (G / qStar) * μ₀ ^ (qStar - 1)) *
              totalObj p A y xm := by
        rw [hmu_pow]
        ring
      have hhalf : maxBlockNorm A ^ qStar * (G / qStar) * μ₀ ^ (qStar - 1) = 1 / 2 := by linarith
      rw [hrew, hhalf] at h3'
      linarith
    have hobj_stab : C_N * C₁ / p * bregman p xm xDagger ≤ totalObj p A y xm := by
      have h1 := hstab xm
      rw [Real.rpow_one] at h1
      have hAx : kaczmarzOp r A xDagger = WithLp.toLp r y := by
        ext i
        simp [hxDagger i]
      rw [hAx] at h1
      have h2 : C₁ * bregman p xm xDagger ≤ ‖kaczmarzOp r A xm - WithLp.toLp r y‖ ^ p :=
        (le_inv_mul_iff₀ hC₁).mp h1
      have h3 := hnorm_eq xm
      calc
        C_N * C₁ / p * bregman p xm xDagger
          = C_N / p * (C₁ * bregman p xm xDagger) := by ring
        _ ≤ C_N / p * ‖kaczmarzOp r A xm - WithLp.toLp r y‖ ^ p :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ totalObj p A y xm := h3
    have hprod_lb :
        μ₀ * (C_N * C₁ * (1 / 2)) * bregman p xm xDagger ≤
          p * μ₀ * (1 / 2) * totalObj p A y xm := by
      have hmul := mul_le_mul_of_nonneg_left hobj_stab (by positivity : 0 ≤ p * μ₀ * (1 / 2))
      have hrew :
          p * μ₀ * (1 / 2) * (C_N * C₁ / p * bregman p xm xDagger) =
            μ₀ * (C_N * C₁ * (1 / 2)) * bregman p xm xDagger := by
        field_simp
      exact hrew ▸ hmul
    rw [hΔxm]
    linarith
  have hμ_prod :
      μ₀ * (C_N * C₁ * (1 / 2)) =
        (2 : ℝ) ^ (-p) * maxBlockNorm A ^ (-p) * (qStar / G) ^ (p / qStar) * C_N * C₁ := by
    have hpow_eq : μ₀ ^ (qStar / p) = (1 / 2 : ℝ) * (maxBlockNorm A ^ qStar)⁻¹ * (qStar / G) := by
      have h1 : maxBlockNorm A ^ qStar * (G / qStar) * μ₀ ^ (qStar - 1) = 1 / 2 := by linarith
      rw [hq1_eq] at h1
      have hpos_coef : 0 < maxBlockNorm A ^ qStar * (G / qStar) := by positivity
      calc
        μ₀ ^ (qStar / p)
          = (1 / 2 : ℝ) / (maxBlockNorm A ^ qStar * (G / qStar)) :=
              (eq_div_iff hpos_coef.ne').mpr (by linarith)
        _ = (1 / 2 : ℝ) * (maxBlockNorm A ^ qStar)⁻¹ * (qStar / G) := by
              field_simp
    have hμ₀_sol :
        μ₀ = (2 : ℝ) ^ (-(p / qStar)) * maxBlockNorm A ^ (-p) * (qStar / G) ^ (p / qStar) := by
      have h1 : μ₀ = (μ₀ ^ (qStar / p)) ^ (p / qStar) := by
        rw [← Real.rpow_mul hμ₀.le]
        have hexp1 : qStar / p * (p / qStar) = 1 := by field_simp
        rw [hexp1, Real.rpow_one]
      rw [h1, hpow_eq, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_neg hL_pos.le, ← Real.rpow_mul hL_pos.le]
      congr 1
      congr 1
      have hexpL : -qStar * (p / qStar) = -p := by field_simp
      rw [hexpL]
    have h2_pow : (2 : ℝ) ^ (-(p / qStar)) * (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ) ^ (-p) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      have hconj := hpq.inv_add_inv_eq_one
      field_simp [hp_ne, hq_ne] at hconj ⊢
      linarith
    have h_inv_half : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [hμ₀_sol]
    calc
      ((2 : ℝ) ^ (-(p / qStar)) * maxBlockNorm A ^ (-p) * (qStar / G) ^ (p / qStar)) *
          (C_N * C₁ * (1 / 2))
        = ((2 : ℝ) ^ (-(p / qStar)) * (1 / 2)) * maxBlockNorm A ^ (-p) *
            (qStar / G) ^ (p / qStar) * C_N * C₁ := by ring
      _ = (2 : ℝ) ^ (-p) * maxBlockNorm A ^ (-p) * (qStar / G) ^ (p / qStar) * C_N * C₁ := by
            rw [h_inv_half, h2_pow]
  set ρ : ℝ := (2 : ℝ) ^ (-p) * maxBlockNorm A ^ (-p) * (qStar / G) ^ (p / qStar) * C_N * C₁
  have hstep_full : ∀ m : ℕ, ∫ ω, Δ (m + 1) ω ∂prob ≤ (1 - ρ) * ∫ ω, Δ m ω ∂prob := by
    intro m
    have hint_rhs : Integrable (fun ω ↦ (1 - μ₀ * (C_N * C₁ * (1 / 2))) * Δ m ω) prob :=
      (hΔ_int m).const_mul _
    have hce_int := integral_mono_ae integrable_condExp hint_rhs (hcond_le m)
    rw [integral_condExp (ℱ.le m), integral_const_mul, hμ_prod] at hce_int
    exact hce_int
  have hΔ_nonneg : ∀ m ω, 0 ≤ Δ m ω := fun m ω ↦ bregman_nonneg hp _ _
  have hd0_eq : ∫ ω, Δ 0 ω ∂prob = bregman p x₀ xDagger := by
    dsimp only [Δ]
    simp_rw [sgdIterates_zero]
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  rcases eq_or_lt_of_le (bregman_nonneg hp x₀ xDagger) with hb0 | hb_pos
  · have hx0_eq : x₀ = xDagger := (bregman_eq_zero_iff hp).mp hb0.symm
    have hconst : ∀ m ω, sgdIterates p jY A y μ x₀ idx m ω = xDagger := fun m ω ↦ by
      induction m with
      | zero => exact hx0_eq
      | succ m ih =>
        rw [sgdIterates_succ, ih]
        exact sgdStep_eq_self_of_sol hp hp hjY A y μ₀ (idx (m + 1) ω) xDagger hxDagger
    have hzero : ∫ ω, Δ k ω ∂prob = 0 := by
      have hfun : (fun ω ↦ Δ k ω) = fun _ ↦ 0 := by
        ext ω
        dsimp only [Δ]
        rw [hconst k ω, bregman_self]
      rw [hfun, integral_zero]
    rw [hzero, ← hb0, mul_zero]
  · have h1mρ_nonneg : 0 ≤ 1 - ρ := by
      by_contra hlt
      push Not at hlt
      have h0 := hstep_full 0
      rw [hd0_eq] at h0
      have hd1_nonneg : 0 ≤ ∫ ω, Δ 1 ω ∂prob := integral_nonneg (hΔ_nonneg 1)
      have hneg : (1 - ρ) * bregman p x₀ xDagger < 0 := mul_neg_of_neg_of_pos hlt hb_pos
      linarith
    have hpow_le : ∀ m : ℕ, ∫ ω, Δ m ω ∂prob ≤ (1 - ρ) ^ m * ∫ ω, Δ 0 ω ∂prob := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_assoc]
        exact (hstep_full m).trans (mul_le_mul_of_nonneg_left ih h1mρ_nonneg)
    have hres := hpow_le k
    rwa [hd0_eq] at hres

end ConditionalStabilityRates

end Papers.arxiv_2302_05197
