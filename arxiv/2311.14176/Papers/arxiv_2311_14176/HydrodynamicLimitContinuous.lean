module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Sau, "Concentration and local
   smoothness of the averaging process", arXiv:2311.14176, https://arxiv.org/abs/2311.14176,
   DOI: https://doi.org/10.1214/24-ejp1154. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14176.HydrodynamicLimit

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Qualitative Continuous Hydrodynamic Limit (Corollary 2.6)

Complements `Papers.arxiv_2311_14176.HydrodynamicLimit` by proving the qualitative $o(1)$
hydrodynamic limit of Corollary 2.6 (`cor:HDL`, `main.tex` lines 396–404) for **arbitrary
continuous** initial profiles and test functions `g, Ψ ∈ C(𝕋^d)` without Lipschitz hypotheses,
together with a fixed-`(g, Ψ)` counterexample showing that the quantitative $O(1 / N)$ rate
cannot hold for general continuous `Ψ ∈ C(𝕋^1)` even if the constant is allowed to depend on
`(g, Ψ)`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.14176».counterexample_hdl_fixed_continuous`: fixed continuous `(g, Ψ)`
  counterexample to the quantitative $O(1 / N)$ hydrodynamic error rate on `𝕋^1`.
* `Papers.«arxiv-2311.14176».exists_hydrodynamic_limit_continuous`: qualitative $o(1)$
  hydrodynamic limit for arbitrary continuous `g, Ψ ∈ C(𝕋^d)`, uniformly in `t ∈ [a, b]` and
  initial distribution `ξ`.
* `Papers.«arxiv-2311.14176».csup_hydrodynamic_limit_continuous_le`: supremum-over-`[a, b]`
  qualitative $o(1)$ bound for arbitrary continuous `g, Ψ ∈ C(𝕋^d)`.
* `Papers.«arxiv-2311.14176».tendsto_csup_hydrodynamic_limit_continuous`: sequential convergence
  to `0` of the worst-case pairing error over `t ∈ [a, b]` for arbitrary continuous `g, Ψ ∈ C(𝕋^d)`
  whenever `‖ξ_N / π - g(· / N)‖₁ → 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14176

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology UnitAddTorus WithLp
open scoped BigOperators BoundedContinuousFunction Convolution Matrix

/-! ### 1. Fixed-`(g, Ψ)` Continuous Counterexample to Quantitative `O(1 / N)` Rate -/

/-- Fixed continuous counterexample to the quantitative `O(1 / N)` hydrodynamic error bound even
when `C` is allowed to depend on `(g, Ψ)`: taking `g ≡ 1` and the continuous lacunary Fourier
series `Ψ(u) = ∑' k, ((k + 1)(k + 2))⁻¹ Re(exp(2πi · 2^k u))` on `𝕋^1`, at `N = 2^m` and
`ξ = π` the pairing error equals `(m + 1)⁻¹ = (log₂ N + 1)⁻¹ ≫ C / N`. -/
theorem counterexample_hdl_fixed_continuous :
    ∃ g Ψ : C(UnitAddTorus (Fin 1), ℝ),
      ¬ ∃ C > 0, ∃ N₀ : ℕ,
        ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
          ∀ (ξ : (Fin 1 → ZMod N) → ℝ), IsProbDist ξ →
            ∫ ω, |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x *
                  Ψ (torusEmbed x)) -
                ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u|
                ∂avgEnvLaw 1 N ≤
              ‖Ψ‖ * (C / (N : ℝ) +
                ∑ x : Fin 1 → ZMod N, torusUniform 1 N x *
                  |ξ x / torusUniform 1 N x - g (torusEmbed x)|) := by
  let w : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ by dsimp only [w]; positivity
  have hw_eq : ∀ k : ℕ, w k = 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k ↦ by
    dsimp only [w]
    have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  have hw_tail : ∀ m : ℕ, HasSum (fun j : ℕ ↦ w (j + m)) (1 / ((m : ℝ) + 1)) := fun m ↦ by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ hw_nn (j + m))]
    have hsum : ∀ n : ℕ, ∑ j ∈ Finset.range n, w (j + m) =
        1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + (m : ℝ) + 1) := fun n ↦ by
      have h1 : ∀ j : ℕ, w (j + m) =
          1 / (((j : ℝ) + (m : ℝ)) + 1) - 1 / ((((j + 1 : ℕ) : ℝ) + (m : ℝ)) + 1) := fun j ↦ by
        rw [hw_eq (j + m)]; push_cast; ring
      simp_rw [h1]
      rw [Finset.sum_range_sub' (fun j ↦ 1 / (((j : ℝ) + (m : ℝ)) + 1)) n]
      simp [add_assoc]
    simp_rw [hsum]
    have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + (m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hlim
  have hw_sum : Summable w := by
    simpa using (hw_tail 0).summable
  let mode : ℕ → UnitAddTorus (Fin 1) → ℝ :=
    fun k u ↦ w k * (mFourier (fun _ : Fin 1 ↦ ((2 ^ k : ℕ) : ℤ)) u).re
  have hmode_cont : ∀ k : ℕ, Continuous (mode k) := fun k ↦
    continuous_const.mul (Complex.continuous_re.comp (mFourier _).continuous)
  have hmode_bd : ∀ k : ℕ, ∀ u : UnitAddTorus (Fin 1), ‖mode k u‖ ≤ w k := fun k u ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn k)]
    have hre : |(mFourier (fun _ : Fin 1 ↦ ((2 ^ k : ℕ) : ℤ)) u).re| ≤ 1 :=
      (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply _ u)
    exact mul_le_of_le_one_right (hw_nn k) hre
  let g : C(UnitAddTorus (Fin 1), ℝ) := ContinuousMap.const _ 1
  let Ψ : C(UnitAddTorus (Fin 1), ℝ) :=
    ⟨fun u ↦ ∑' k : ℕ, mode k u, continuous_tsum hmode_cont hw_sum hmode_bd⟩
  refine ⟨g, Ψ, ?_⟩
  rintro ⟨C, hC, N₀, hbd⟩
  have hpow_gt : ∃ m : ℕ, max N₀ 3 ≤ 2 ^ m ∧ C * ((m : ℝ) + 1) < (2 ^ m : ℝ) := by
    have hsq_le_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have h1 : 2 * k + 1 ≤ k ^ 2 := by nlinarith
        calc
          (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
          _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add_left h1 _
          _ = 2 * k ^ 2 := by ring
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by ring
    let m : ℕ := max (max N₀ 3) (max 4 (2 * (⌈C⌉₊ + 1)))
    have hm4 : 4 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have hm_N0 : max N₀ 3 ≤ m := le_max_left _ _
    have hm_pow : max N₀ 3 ≤ 2 ^ m := hm_N0.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le
    have hm_C_nat : 2 * (⌈C⌉₊ + 1) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hm_sq : m ^ 2 ≤ 2 ^ m := hsq_le_pow m hm4
    have hC_lt : C < (⌈C⌉₊ : ℝ) + 1 := lt_of_le_of_lt (Nat.le_ceil C) (by linarith)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : 2 * ((⌈C⌉₊ : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hm_C_nat
    have h2 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
      have : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      linarith
    have h3 : ((⌈C⌉₊ : ℝ) + 1) * ((m : ℝ) + 1) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h4 : C * ((m : ℝ) + 1) < ((⌈C⌉₊ : ℝ) + 1) * ((m : ℝ) + 1) :=
      mul_lt_mul_of_pos_right hC_lt hm_pos
    have h5 : ((m : ℝ) ^ 2) ≤ (2 ^ m : ℝ) := by exact_mod_cast hm_sq
    exact ⟨m, hm_pow, lt_of_lt_of_le (lt_of_lt_of_le h4 h3) h5⟩
  obtain ⟨m, hm_pow, hm_C⟩ := hpow_gt
  let N : ℕ := 2 ^ m
  have hN_ge_N₀ : N₀ ≤ N := (le_max_left _ _).trans hm_pow
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hm_pow
  have : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hΨ_norm_le1 : ‖Ψ‖ ≤ 1 := ContinuousMap.norm_le _ zero_le_one |>.mpr fun u ↦ by
    rw [Real.norm_eq_abs]
    have hsum_u : Summable fun k : ℕ ↦ mode k u :=
      Summable.of_norm_bounded hw_sum fun k ↦ hmode_bd k u
    calc
      |Ψ u| = ‖∑' k : ℕ, mode k u‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖mode k u‖ := norm_tsum_le_tsum_norm hsum_u.norm
      _ ≤ ∑' k : ℕ, w k := hsum_u.norm.tsum_le_tsum (fun k ↦ hmode_bd k u) hw_sum
      _ = 1 := by simpa using (hw_tail 0).tsum_eq
  have hΨ_int : ∫ u : UnitAddTorus (Fin 1), Ψ u = 0 := by
    have hint_k : ∀ k : ℕ, Integrable (mode k) (volume : Measure (UnitAddTorus (Fin 1))) :=
      fun k ↦ (hmode_cont k).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hnorm_sum : (∑' k : ℕ, ∫⁻ u : UnitAddTorus (Fin 1), ‖mode k u‖ₑ) ≠ ⊤ := by
      have hle_k : ∀ k : ℕ, ∫⁻ u : UnitAddTorus (Fin 1), ‖mode k u‖ₑ ≤ ENNReal.ofReal (w k) :=
        fun k ↦ by
          refine (lintegral_mono fun u ↦ ?_).trans_eq
            (by rw [lintegral_const, measure_univ, mul_one])
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hmode_bd k u)
      have hsum_le : (∑' k : ℕ, ∫⁻ u : UnitAddTorus (Fin 1), ‖mode k u‖ₑ) ≤
          ∑' k : ℕ, ENNReal.ofReal (w k) := tsum_le_tsum hle_k
      have htsum_eq : (∑' k : ℕ, ENNReal.ofReal (w k)) = ENNReal.ofReal (∑' k : ℕ, w k) :=
        (ENNReal.ofReal_tsum_of_nonneg hw_nn hw_sum).symm
      rw [htsum_eq] at hsum_le
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum_le
    have heq_tsum := integral_tsum (fun k ↦ (hint_k k).aestronglyMeasurable) hnorm_sum
    have hmode_int0 : ∀ k : ℕ, ∫ u : UnitAddTorus (Fin 1), mode k u = 0 := fun k ↦ by
      let p2k : ℝ := ((2 ^ k : ℕ) : ℝ)
      let r₀ : ℝ := 1 / (2 * p2k)
      let u₀ : UnitAddTorus (Fin 1) := fun _ ↦ (r₀ : UnitAddCircle)
      have hp2k_pos : (0 : ℝ) < p2k := by dsimp only [p2k]; positivity
      have hp2k_ne : (p2k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp2k_pos.ne'
      have hshift : ∀ u : UnitAddTorus (Fin 1), mode k (u + u₀) = -mode k u := fun u ↦ by
        obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe u
        have hadd : (fun i : Fin 1 ↦ (y i : UnitAddCircle)) + u₀ =
            fun i ↦ (((y i + r₀ : ℝ)) : UnitAddCircle) := by
          ext i; exact (QuotientAddGroup.mk_add _ (y i) r₀).symm
        dsimp only [mode]
        rw [hadd, TauCeti.UnitAddTorus.mFourier_coe_apply,
          TauCeti.UnitAddTorus.mFourier_coe_apply, Fin.sum_univ_one, Fin.sum_univ_one]
        have hexp_split :
            (2 * (Real.pi : ℂ) * Complex.I *
                ((((2 ^ k : ℕ) : ℤ) : ℂ) * ((y 0 + r₀ : ℝ) : ℂ))) =
              (2 * (Real.pi : ℂ) * Complex.I * ((((2 ^ k : ℕ) : ℤ) : ℂ) * (y 0 : ℂ))) +
                (Real.pi : ℂ) * Complex.I := by
          dsimp only [r₀, p2k]; push_cast; field_simp [hp2k_ne]
        rw [hexp_split, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, Complex.neg_re,
          mul_neg]
      have hinv := integral_add_right_eq_self (mode k) u₀ (μ := volume)
      simp_rw [hshift, integral_neg] at hinv
      linarith
    change ∫ u : UnitAddTorus (Fin 1), (∑' k : ℕ, mode k u) = 0
    rw [heq_tsum]
    simp [hmode_int0]
  let ξ : (Fin 1 → ZMod N) → ℝ := torusUniform 1 N
  have hspec := hbd N hN_ge_N₀ ξ (isProbDist_torusUniform 1 N)
  have hgrid : ∑ x : Fin 1 → ZMod N, torusUniform 1 N x * Ψ (torusEmbed x) =
      1 / ((m : ℝ) + 1) := by
    have hsum_x : ∀ x : Fin 1 → ZMod N, Summable fun k : ℕ ↦
        torusUniform 1 N x * mode k (torusEmbed x) := fun x ↦
      (Summable.of_norm_bounded hw_sum fun k ↦ hmode_bd k _).mul_left _
    have hswap : (∑ x : Fin 1 → ZMod N, torusUniform 1 N x * Ψ (torusEmbed x)) =
        ∑' k : ℕ, ∑ x : Fin 1 → ZMod N, torusUniform 1 N x * mode k (torusEmbed x) := by
      have h1 : ∀ x : Fin 1 → ZMod N, torusUniform 1 N x * Ψ (torusEmbed x) =
          ∑' k : ℕ, torusUniform 1 N x * mode k (torusEmbed x) := fun x ↦ by
        change torusUniform 1 N x * (∑' k : ℕ, mode k (torusEmbed x)) = _
        rw [tsum_mul_left]
      simp_rw [h1]
      exact (Summable.tsum_finsetSum fun x _ ↦ hsum_x x).symm
    have hterm : ∀ k : ℕ, (∑ x : Fin 1 → ZMod N, torusUniform 1 N x * mode k (torusEmbed x)) =
        if m ≤ k then w k else 0 := fun k ↦ by
      by_cases hmk : m ≤ k
      · rw [ite_eq_left hmk]
        have hdvd : N ∣ 2 ^ k := Nat.pow_dvd_pow 2 hmk
        have hk0 : (fun _ : Fin 1 ↦ (((2 ^ k : ℕ) : ℤ) : ZMod N)) = 0 := by
          ext _; simpa using (ZMod.natCast_eq_zero_iff (2 ^ k) N).mpr hdvd
        have hval : ∀ x : Fin 1 → ZMod N, mode k (torusEmbed x) = w k := fun x ↦ by
          dsimp only [mode]
          rw [mFourier_torusEmbed, hk0, ZMod.piAddChar_zero_left, AddChar.zero_apply,
            Complex.one_re, mul_one]
        simp_rw [hval, ← Finset.sum_mul, (isProbDist_torusUniform 1 N).sum_eq_one, one_mul]
      · rw [ite_eq_right hmk]
        have hkm : k < m := lt_of_not_ge hmk
        have hlt : 2 ^ k < N := Nat.pow_lt_pow_right (by norm_num) hkm
        let a : Fin 1 → ZMod N := fun _ ↦ ((2 ^ k : ℕ) : ZMod N)
        have ha_ne : a ≠ 0 := by
          intro h0
          have h00 := congrFun h0 0
          dsimp only [a] at h00
          rw [Pi.zero_apply, ZMod.natCast_eq_zero_iff] at h00
          exact (Nat.not_dvd_of_pos_of_lt (by positivity) hlt) h00
        have hchar_ne : ZMod.piAddChar N a ≠ 0 := fun h ↦
          ha_ne (ZMod.piAddChar_injective N (h.trans (ZMod.piAddChar_zero_left N).symm))
        have hsum_char : ∑ x : Fin 1 → ZMod N, ZMod.piAddChar N a x = 0 := by
          rw [AddChar.sum_eq_ite]; simp [hchar_ne]
        have hsum_re : ∑ x : Fin 1 → ZMod N, (ZMod.piAddChar N a x).re = 0 := by
          have := congrArg Complex.re hsum_char
          simpa using this
        have heq_const : ∑ x : Fin 1 → ZMod N, torusUniform 1 N x * mode k (torusEmbed x) =
            (torusUniform 1 N 0 * w k) * ∑ x : Fin 1 → ZMod N, (ZMod.piAddChar N a x).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hpi : torusUniform 1 N x = torusUniform 1 N 0 := by simp [torusUniform_apply]
          dsimp only [mode]
          rw [mFourier_torusEmbed, hpi]
          have hcast : (fun _ : Fin 1 ↦ (((2 ^ k : ℕ) : ℤ) : ZMod N)) = a := by
            ext _; simp [a]
          rw [hcast]
          ring
        rw [heq_const, hsum_re, mul_zero]
    rw [hswap]
    simp_rw [hterm]
    have hshift_eq : (∑' k : ℕ, if m ≤ k then w k else 0) = ∑' j : ℕ, w (j + m) := by
      have hsumm : Summable (fun k : ℕ ↦ if m ≤ k then w k else 0) :=
        Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hw_nn k; exact le_rfl])
          (fun k ↦ by split_ifs <;> [exact le_rfl; exact hw_nn k]) hw_sum
      have heq_range : ∀ n : ℕ, ∑ k ∈ Finset.range (n + m), (if m ≤ k then w k else 0) =
          ∑ j ∈ Finset.range n, w (j + m) := fun n ↦ by
        rw [add_comm n m, Finset.sum_range_add]
        have h0 : ∑ k ∈ Finset.range m, (if m ≤ k then w k else 0) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ ite_eq_right (Finset.mem_range.mp hk).not_ge
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_left (Nat.le_add_right m j), add_comm m j]
      have ht1 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + m),
          (if m ≤ k then w k else 0)) atTop (𝓝 (∑' k : ℕ, if m ≤ k then w k else 0)) :=
        hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat m)
      have ht2 : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, w (j + m)) atTop
          (𝓝 (1 / ((m : ℝ) + 1))) := by
        simpa using
          (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ hw_nn (j + m)) _).mp (hw_tail m)
      simp_rw [heq_range] at ht1
      have hval := tendsto_nhds_unique ht1 ht2
      rw [hval, (hw_tail m).tsum_eq]
    rw [hshift_eq, (hw_tail m).tsum_eq]
  have hlhs : ∫ ω, |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x *
        Ψ (torusEmbed x)) -
      ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u| ∂avgEnvLaw 1 N =
      1 / ((m : ℝ) + 1) := by
    have hg_flow : ∀ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u = 1 :=
      fun u ↦ torusHalfLaplacianFlow_const 1 1 1 u
    have hpt : ∀ ω : AvgEnv 1 N,
        |(∑ x : Fin 1 → ZMod N, etaProcess 1 N ξ (1 * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)) -
          ∫ u : UnitAddTorus (Fin 1), torusHalfLaplacianFlow 1 g 1 u * Ψ u| =
        1 / ((m : ℝ) + 1) := fun ω ↦ by
      simp_rw [hg_flow, one_mul, hΨ_int, sub_zero]
      simp only [ξ, etaProcess_torusUniform, hgrid]
      exact abs_of_pos (by positivity)
    simp_rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hinit0 : ∑ x : Fin 1 → ZMod N, torusUniform 1 N x *
      |ξ x / torusUniform 1 N x - g (torusEmbed x)| = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hpi_ne : torusUniform 1 N x ≠ 0 := (torusUniform_pos x).ne'
    simp [ξ, g]
  rw [hlhs, hinit0, add_zero] at hspec
  have hCN_lt : C / (N : ℝ) < 1 / ((m : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hN_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1), one_mul]
    exact_mod_cast hm_C
  have hrhs_lt : ‖Ψ‖ * (C / (N : ℝ)) < 1 / ((m : ℝ) + 1) :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hΨ_norm_le1) hCN_lt
  linarith

/-! ### 2. Qualitative `o(1)` Hydrodynamic Limit for Arbitrary Continuous `g, Ψ ∈ C(𝕋^d)` -/

private lemma torusHalfLaplacianFlow_norm_le (d : ℕ) (f : C(UnitAddTorus (Fin d), ℝ))
    (s : ℝ) (u : UnitAddTorus (Fin d)) :
    |torusHalfLaplacianFlow d f s u| ≤ ‖f‖ := by
  by_cases hs : s ≤ 0
  · rw [torusHalfLaplacianFlow_of_nonpos d _ hs]
    exact f.norm_coe_le_norm u
  · replace hs : 0 < s := not_le.mp hs
    have hs2 : 0 < s / 2 := half_pos hs
    have hK_cont : Continuous (UnitAddTorus.torusHeatKernel d (s / 2)) :=
      UnitAddTorus.continuous_torusHeatKernel hs2
    have hint : Integrable (fun v : UnitAddTorus (Fin d) ↦
        UnitAddTorus.torusHeatKernel d (s / 2) (u - v) * ‖f‖) :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).mul continuous_const)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    rw [torusHalfLaplacianFlow_of_pos d _ hs]
    calc
      |∫ v : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (s / 2) (u - v) * f v|
        ≤ ∫ v : UnitAddTorus (Fin d), |UnitAddTorus.torusHeatKernel d (s / 2) (u - v) * f v| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ v : UnitAddTorus (Fin d), UnitAddTorus.torusHeatKernel d (s / 2) (u - v) * ‖f‖ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hint
            (ae_of_all _ fun v ↦ by
              dsimp only
              rw [abs_mul, abs_of_pos (UnitAddTorus.torusHeatKernel_pos hs2 (u - v))]
              exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm v)
                (UnitAddTorus.torusHeatKernel_pos hs2 (u - v)).le)
      _ = ‖f‖ := by
          have heven : ∀ v : UnitAddTorus (Fin d),
              UnitAddTorus.torusHeatKernel d (s / 2) (u - v) =
                UnitAddTorus.torusHeatKernel d (s / 2) (v + -u) := fun v ↦ by
            rw [← UnitAddTorus.torusHeatKernel_neg, show -(u - v) = v + -u by abel]
          simp_rw [heven]
          rw [integral_mul_const, integral_add_right_eq_self _ (-u) (μ := volume),
            UnitAddTorus.integral_torusHeatKernel hs2, one_mul]

private lemma torusHalfLaplacianFlow_sub (d : ℕ) (g₁ g₂ : C(UnitAddTorus (Fin d), ℝ))
    (t : ℝ) (u : UnitAddTorus (Fin d)) :
    torusHalfLaplacianFlow d (⇑(g₁ - g₂)) t u =
      torusHalfLaplacianFlow d g₁ t u - torusHalfLaplacianFlow d g₂ t u := by
  by_cases ht : t ≤ 0
  · simp [ht]
  · replace ht : 0 < t := not_le.mp ht
    have ht2 : 0 < t / 2 := half_pos ht
    have hK_cont : Continuous (UnitAddTorus.torusHeatKernel d (t / 2)) :=
      UnitAddTorus.continuous_torusHeatKernel ht2
    have hint1 : Integrable (fun v : UnitAddTorus (Fin d) ↦
        UnitAddTorus.torusHeatKernel d (t / 2) (u - v) * g₁ v) :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).mul g₁.continuous)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    have hint2 : Integrable (fun v : UnitAddTorus (Fin d) ↦
        UnitAddTorus.torusHeatKernel d (t / 2) (u - v) * g₂ v) :=
      (((hK_cont.comp (continuous_const.sub continuous_id)).mul g₂.continuous)
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))
    rw [torusHalfLaplacianFlow_of_pos d _ ht, torusHalfLaplacianFlow_of_pos d _ ht,
      torusHalfLaplacianFlow_of_pos d _ ht, ← integral_sub hint1 hint2]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by simp [mul_sub])

private lemma exists_torusHalfLaplacianFlow_lipschitz (d : ℕ) (f : C(UnitAddTorus (Fin d), ℝ))
    {s : ℝ} (hs : 0 < s) :
    ∃ L ≥ 0, ∀ x y : EuclideanSpace ℝ (Fin d),
      |torusHalfLaplacianFlow d f s (fun i ↦ (x.ofLp i : UnitAddCircle)) -
        torusHalfLaplacianFlow d f s (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤ L * ‖x - y‖ := by
  have hs2 : 0 < s / 2 := half_pos hs
  obtain ⟨_, _, L_K, hLK, hK_reg⟩ := exists_torusHeatKernel_sup_and_lipschitz_of_ge d hs2
  have hK_lip := (hK_reg le_rfl).2
  let K : UnitAddTorus (Fin d) → ℝ := UnitAddTorus.torusHeatKernel d (s / 2)
  have hK_cont : Continuous K := UnitAddTorus.continuous_torusHeatKernel hs2
  refine ⟨L_K * ‖f‖, mul_nonneg hLK.le (norm_nonneg f), fun x₁ x₂ ↦ ?_⟩
  let p₁ : UnitAddTorus (Fin d) := fun i ↦ (x₁.ofLp i : UnitAddCircle)
  let p₂ : UnitAddTorus (Fin d) := fun i ↦ (x₂.ofLp i : UnitAddCircle)
  have hint1 : Integrable (fun v : UnitAddTorus (Fin d) ↦ K (p₁ - v) * f v) :=
    (((hK_cont.comp (continuous_const.sub continuous_id)).mul f.continuous)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hint2 : Integrable (fun v : UnitAddTorus (Fin d) ↦ K (p₂ - v) * f v) :=
    (((hK_cont.comp (continuous_const.sub continuous_id)).mul f.continuous)
      |>.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hpt : ∀ v : UnitAddTorus (Fin d),
      |K (p₁ - v) * f v - K (p₂ - v) * f v| ≤ L_K * ‖f‖ * ‖x₁ - x₂‖ := fun v ↦ by
    obtain ⟨yv, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe v
    let wv : EuclideanSpace ℝ (Fin d) := toLp 2 yv
    have hsub1 : p₁ - (fun i : Fin d ↦ (yv i : UnitAddCircle)) =
        fun i ↦ ((x₁ - wv).ofLp i : UnitAddCircle) := by
      ext i; simp [p₁, wv, QuotientAddGroup.mk_sub]
    have hsub2 : p₂ - (fun i : Fin d ↦ (yv i : UnitAddCircle)) =
        fun i ↦ ((x₂ - wv).ofLp i : UnitAddCircle) := by
      ext i; simp [p₂, wv, QuotientAddGroup.mk_sub]
    rw [← sub_mul, abs_mul, hsub1, hsub2]
    have h1 := hK_lip (x₁ - wv) (x₂ - wv)
    rw [show (x₁ - wv) - (x₂ - wv) = x₁ - x₂ by abel] at h1
    exact (mul_le_mul h1 (f.norm_coe_le_norm _) (abs_nonneg _)
      (mul_nonneg hLK.le (norm_nonneg _))).trans_eq (by ring)
  rw [torusHalfLaplacianFlow_of_pos d _ hs, torusHalfLaplacianFlow_of_pos d _ hs,
    ← integral_sub hint1 hint2]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
      (ae_of_all _ hpt)).trans_eq (by simp [probReal_univ]))

private lemma continuous_torusHalfLaplacianFlow (d : ℕ) (f : C(UnitAddTorus (Fin d), ℝ))
    {s : ℝ} (hs : 0 < s) : Continuous (torusHalfLaplacianFlow d f s) := by
  rw [TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap.continuous_iff]
  obtain ⟨L, hL, hlip⟩ := exists_torusHalfLaplacianFlow_lipschitz d f hs
  have hcont_euc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      torusHalfLaplacianFlow d f s (fun i ↦ (x.ofLp i : UnitAddCircle))) := by
    let Lnn : NNReal := ⟨L, hL⟩
    have hlip_with : LipschitzWith Lnn (fun x : EuclideanSpace ℝ (Fin d) ↦
        torusHalfLaplacianFlow d f s (fun i ↦ (x.ofLp i : UnitAddCircle))) := fun x y ↦ by
      have h1 : ENNReal.ofReal
          |torusHalfLaplacianFlow d f s (fun i ↦ (x.ofLp i : UnitAddCircle)) -
            torusHalfLaplacianFlow d f s (fun i ↦ (y.ofLp i : UnitAddCircle))| ≤
          ENNReal.ofReal L * ENNReal.ofReal ‖x - y‖ :=
        (ENNReal.ofReal_le_ofReal (hlip x y)).trans_eq (ENNReal.ofReal_mul hL)
      have hcoe : (Lnn : ENNReal) = ENNReal.ofReal L := (ENNReal.ofReal_coe_nnreal (p := Lnn)).symm
      simpa [edist_dist, Real.dist_eq, dist_eq_norm, hcoe] using h1
    exact hlip_with.continuous
  have hcont_toLp : Continuous (toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
  exact hcont_euc.comp hcont_toLp

private lemma exists_torusHalfLaplacianFlow_sub_le (d : ℕ) (f : C(UnitAddTorus (Fin d), ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∀ u : UnitAddTorus (Fin d), |torusHalfLaplacianFlow d f s u - f u| ≤ ε := by
  let projHom : EuclideanSpace ℝ (Fin d) →+ UnitAddTorus (Fin d) :=
    { toFun := fun x i ↦ (x.ofLp i : UnitAddCircle)
      map_zero' := by ext i; simp
      map_add' := fun x y ↦ by ext i; simp }
  have hproj_cont : Continuous projHom :=
    continuous_pi fun i ↦ continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)
  have hproj_unif : UniformContinuous projHom :=
    uniformContinuous_of_continuousAt_zero projHom hproj_cont.continuousAt
  have hF_unif : UniformContinuous (f ∘ projHom) :=
    (CompactSpace.uniformContinuous_of_continuous f.continuous).comp hproj_unif
  let F : EuclideanSpace ℝ (Fin d) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (f ∘ projHom)
      (f.continuous.comp hproj_cont) ‖f‖ fun x ↦ by
        simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (projHom x)
  have htend := Metric.tendstoUniformly_iff.mp
    (TauCeti.tendstoUniformly_heatKernel_convolution F hF_unif) ε hε
  obtain ⟨t, hball, ht : 0 < t⟩ := (htend.and self_mem_nhdsWithin).exists
  refine ⟨2 * t, mul_pos two_pos ht, fun u ↦ ?_⟩
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe u
  let x : EuclideanSpace ℝ (Fin d) := toLp 2 y
  have hbd := hball x
  have hconv : (TauCeti.heatKernel t ⋆ ⇑F) x =
      torusHalfLaplacianFlow d f (2 * t) (fun i ↦ (y i : UnitAddCircle)) := by
    rw [torusHalfLaplacianFlow_of_pos d _ (mul_pos two_pos ht), show (2 * t) / 2 = t by ring,
      UnitAddTorus.torusHeatKernel_conv_eq_heatKernel_conv ht f.continuous x]
    rfl
  rw [← hconv, abs_sub_comm]
  exact Real.dist_eq _ _ ▸ hbd.le

/-- Qualitative $o(1)$ hydrodynamic limit for arbitrary continuous `g, Ψ ∈ C(𝕋^d)` (Corollary 2.6
`cor:HDL`, `main.tex` line 402): without any Lipschitz assumption on `g` or `Ψ`, for every
`ε > 0` there exists `N₀ ≥ 3` such that for all `N ≥ N₀`, every initial law `ξ` on
`Fin d → ZMod N`, and every `t ∈ Set.Icc a b`, the mean empirical pairing error is at most
`‖Ψ‖ * (ε + ‖ξ / π - g(· / N)‖₁)`. -/
theorem exists_hydrodynamic_limit_continuous {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (g Ψ : C(UnitAddTorus (Fin d), ℝ)) :
    ∀ ε > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        ∀ {ξ : (Fin d → ZMod N) → ℝ}, IsProbDist ξ →
          ∀ {t : ℝ}, t ∈ Set.Icc a b →
            ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ (t * (N : ℝ) ^ 2) ω x *
                  Ψ (torusEmbed x)) -
                ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|
                ∂avgEnvLaw d N ≤
              ‖Ψ‖ * (ε + ∑ x : Fin d → ZMod N, torusUniform d N x *
                |ξ x / torusUniform d N x - g (torusEmbed x)|) := by
  intro ε hε
  by_cases hΨ0 : ‖Ψ‖ = 0
  · have hΨ_zero : ∀ u : UnitAddTorus (Fin d), Ψ u = 0 := fun u ↦ by
      have h := Ψ.norm_coe_le_norm u
      rw [hΨ0, Real.norm_eq_abs] at h
      exact abs_nonpos_iff.mp h
    refine ⟨3, le_rfl, fun {N} _ _ {ξ} _ {t} _ ↦ ?_⟩
    simp [hΨ0, hΨ_zero]
  · have hΨ_pos : 0 < ‖Ψ‖ := lt_of_le_of_ne (norm_nonneg Ψ) (Ne.symm hΨ0)
    have h1g : 0 < 1 + ‖g‖ := by linarith [norm_nonneg g]
    let δΨ : ℝ := ε * ‖Ψ‖ / (4 * (1 + ‖g‖))
    let δg : ℝ := ε / 8
    have hδΨ : 0 < δΨ := by positivity
    have hδg : 0 < δg := by positivity
    obtain ⟨sΨ, hsΨ, hΨ_approx⟩ := exists_torusHalfLaplacianFlow_sub_le d Ψ hδΨ
    obtain ⟨sg, hsg, hg_approx⟩ := exists_torusHalfLaplacianFlow_sub_le d g hδg
    let Ψ_s : C(UnitAddTorus (Fin d), ℝ) :=
      ⟨torusHalfLaplacianFlow d Ψ sΨ, continuous_torusHalfLaplacianFlow d Ψ hsΨ⟩
    let g_s : C(UnitAddTorus (Fin d), ℝ) :=
      ⟨torusHalfLaplacianFlow d g sg, continuous_torusHalfLaplacianFlow d g hsg⟩
    obtain ⟨LΨ, hLΨ, hlip_Ψ⟩ := exists_torusHalfLaplacianFlow_lipschitz d Ψ hsΨ
    obtain ⟨Lg, hLg, hlip_g⟩ := exists_torusHalfLaplacianFlow_lipschitz d g hsg
    obtain ⟨C', _, N₁, hN₁, hbd⟩ :=
      exists_hydrodynamic_limit_of_lipschitz hd ha hab (g := g_s) (Ψ := Ψ_s)
        hLg hLΨ hlip_g hlip_Ψ
    let N₀ : ℕ := max N₁ (⌈4 * C' / (ε * ‖Ψ‖)⌉₊ + 1)
    have hN₀3 : 3 ≤ N₀ := hN₁.trans (le_max_left _ _)
    refine ⟨N₀, hN₀3, fun {N} _ hN {ξ} hξ {t} ht ↦ ?_⟩
    have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
    have hN_ceil : ⌈4 * C' / (ε * ‖Ψ‖)⌉₊ + 1 ≤ N := (le_max_right _ _).trans hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hΨs_le : ‖Ψ_s‖ ≤ ‖Ψ‖ :=
      ContinuousMap.norm_le _ (norm_nonneg Ψ) |>.mpr fun u ↦ by
        rw [Real.norm_eq_abs]
        exact torusHalfLaplacianFlow_norm_le d Ψ sΨ u
    have hg_diff_le : ‖g - g_s‖ ≤ δg :=
      ContinuousMap.norm_le _ hδg.le |>.mpr fun u ↦ by
        rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_sub_comm]
        exact hg_approx u
    let s : ℝ := t * (N : ℝ) ^ 2
    let I_gΨ : ℝ := ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u
    let I_gsΨs : ℝ := ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g_s t u * Ψ_s u
    have hcont_err : |I_gΨ - I_gsΨs| ≤ ‖g‖ * δΨ + δg * ‖Ψ‖ := by
      have hg_cont_flow : Continuous (torusHalfLaplacianFlow d g t) := by
        by_cases ht0 : t ≤ 0
        · rw [show torusHalfLaplacianFlow d g t = ⇑g from
            funext fun u ↦ torusHalfLaplacianFlow_of_nonpos d _ ht0 u]
          exact g.continuous
        · exact continuous_torusHalfLaplacianFlow d g (not_le.mp ht0)
      have hgs_cont_flow : Continuous (torusHalfLaplacianFlow d g_s t) := by
        by_cases ht0 : t ≤ 0
        · rw [show torusHalfLaplacianFlow d g_s t = ⇑g_s from
            funext fun u ↦ torusHalfLaplacianFlow_of_nonpos d _ ht0 u]
          exact g_s.continuous
        · exact continuous_torusHalfLaplacianFlow d g_s (not_le.mp ht0)
      have hint1 : Integrable (fun u : UnitAddTorus (Fin d) ↦
          torusHalfLaplacianFlow d g t u * Ψ u) :=
        (hg_cont_flow.mul Ψ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hint2 : Integrable (fun u : UnitAddTorus (Fin d) ↦
          torusHalfLaplacianFlow d g_s t u * Ψ_s u) :=
        (hgs_cont_flow.mul Ψ_s.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hpt : ∀ u : UnitAddTorus (Fin d),
          |torusHalfLaplacianFlow d g t u * Ψ u - torusHalfLaplacianFlow d g_s t u * Ψ_s u| ≤
            ‖g‖ * δΨ + δg * ‖Ψ‖ := fun u ↦ by
        have hid : torusHalfLaplacianFlow d g t u * Ψ u -
              torusHalfLaplacianFlow d g_s t u * Ψ_s u =
            torusHalfLaplacianFlow d g t u * (Ψ u - Ψ_s u) +
              (torusHalfLaplacianFlow d g t u - torusHalfLaplacianFlow d g_s t u) * Ψ_s u := by
          ring
        have h1 : |torusHalfLaplacianFlow d g t u| ≤ ‖g‖ :=
          torusHalfLaplacianFlow_norm_le d g t u
        have h2 : |Ψ u - Ψ_s u| ≤ δΨ := by rw [abs_sub_comm]; exact hΨ_approx u
        have h3 : |torusHalfLaplacianFlow d g t u - torusHalfLaplacianFlow d g_s t u| ≤ δg := by
          rw [← torusHalfLaplacianFlow_sub d g g_s t u]
          exact (torusHalfLaplacianFlow_norm_le d (g - g_s) t u).trans hg_diff_le
        have h4 : |Ψ_s u| ≤ ‖Ψ‖ := (Ψ_s.norm_coe_le_norm u).trans hΨs_le
        rw [hid]
        calc
          |torusHalfLaplacianFlow d g t u * (Ψ u - Ψ_s u) +
              (torusHalfLaplacianFlow d g t u - torusHalfLaplacianFlow d g_s t u) * Ψ_s u|
            ≤ |torusHalfLaplacianFlow d g t u| * |Ψ u - Ψ_s u| +
                |torusHalfLaplacianFlow d g t u - torusHalfLaplacianFlow d g_s t u| * |Ψ_s u| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          _ ≤ ‖g‖ * δΨ + δg * ‖Ψ‖ :=
              add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg g))
                (mul_le_mul h3 h4 (abs_nonneg _) hδg.le)
      dsimp only [I_gΨ, I_gsΨs]
      rw [← integral_sub hint1 hint2]
      exact abs_integral_le_integral_abs.trans
        ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
          (ae_of_all _ hpt)).trans_eq (by simp [probReal_univ]))
    have hpt_emp : ∀ ω : AvgEnv d N,
        |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - I_gΨ| ≤
          |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ_s (torusEmbed x)) - I_gsΨs| +
            (δΨ + |I_gΨ - I_gsΨs|) := fun ω ↦ by
      have hη := isProbDist_etaProcess d N hξ s ω
      have hsum_err :
          |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) -
            (∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ_s (torusEmbed x))| ≤ δΨ := by
        rw [← Finset.sum_sub_distrib]
        calc
          |∑ x : Fin d → ZMod N,
              (etaProcess d N ξ s ω x * Ψ (torusEmbed x) -
                etaProcess d N ξ s ω x * Ψ_s (torusEmbed x))|
            ≤ ∑ x : Fin d → ZMod N,
                etaProcess d N ξ s ω x * |Ψ (torusEmbed x) - Ψ_s (torusEmbed x)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ by
                rw [← mul_sub, abs_mul, abs_of_nonneg (hη.nonneg x)])
          _ ≤ ∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * δΨ :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
                (by rw [abs_sub_comm]; exact hΨ_approx (torusEmbed x)) (hη.nonneg x)
          _ = δΨ := by rw [← Finset.sum_mul, hη.sum_eq_one, one_mul]
      have h1 := abs_sub_le
        (∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x))
        (∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ_s (torusEmbed x)) I_gΨ
      have h2 := abs_sub_le
        (∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ_s (torusEmbed x)) I_gsΨs I_gΨ
      rw [abs_sub_comm I_gsΨs I_gΨ] at h2
      linarith
    have hint_lhs : Integrable (fun ω ↦
        |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - I_gΨ|)
        (avgEnvLaw d N) := by
      simp_rw [etaProcess_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ |(∑ x : Fin d → ZMod N, (ξ ᵥ* M) x * Ψ (torusEmbed x)) - I_gΨ|)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s
    have hint_s : Integrable (fun ω ↦
        |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ_s (torusEmbed x)) - I_gsΨs|)
        (avgEnvLaw d N) := by
      simp_rw [etaProcess_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ |(∑ x : Fin d → ZMod N, (ξ ᵥ* M) x * Ψ_s (torusEmbed x)) - I_gsΨs|)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 s
    have hint_mono :
        ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ (torusEmbed x)) - I_gΨ|
          ∂avgEnvLaw d N ≤
        (∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ s ω x * Ψ_s (torusEmbed x)) - I_gsΨs|
          ∂avgEnvLaw d N) + (δΨ + |I_gΨ - I_gsΨs|) := by
      refine (integral_mono hint_lhs (hint_s.add (integrable_const _)) hpt_emp).trans_eq ?_
      exact (integral_add hint_s (integrable_const _)).trans
        (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
    have hinit_diff :
        ∑ x : Fin d → ZMod N, torusUniform d N x *
          |ξ x / torusUniform d N x - g_s (torusEmbed x)| ≤
        (∑ x : Fin d → ZMod N, torusUniform d N x *
          |ξ x / torusUniform d N x - g (torusEmbed x)|) + δg := by
      calc
        ∑ x : Fin d → ZMod N, torusUniform d N x *
            |ξ x / torusUniform d N x - g_s (torusEmbed x)|
          ≤ ∑ x : Fin d → ZMod N, torusUniform d N x *
              (|ξ x / torusUniform d N x - g (torusEmbed x)| +
                |g (torusEmbed x) - g_s (torusEmbed x)|) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
              (abs_sub_le _ (g (torusEmbed x)) _) (torusUniform_pos x).le
        _ ≤ ∑ x : Fin d → ZMod N, torusUniform d N x *
              (|ξ x / torusUniform d N x - g (torusEmbed x)| + δg) :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (by rw [abs_sub_comm]; exact hg_approx (torusEmbed x)))
              (torusUniform_pos x).le
        _ = (∑ x : Fin d → ZMod N, torusUniform d N x *
              |ξ x / torusUniform d N x - g (torusEmbed x)|) + δg := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              (isProbDist_torusUniform d N).sum_eq_one, one_mul]
    have hC_bd : C' / (N : ℝ) ≤ ε * ‖Ψ‖ / 4 := by
      have hceil : 4 * C' / (ε * ‖Ψ‖) ≤ (N : ℝ) := by
        have h1 : (⌈4 * C' / (ε * ‖Ψ‖)⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_ceil
        linarith [Nat.le_ceil (4 * C' / (ε * ‖Ψ‖))]
      rw [div_le_iff₀ hN_pos]
      have h2 : C' ≤ (ε * ‖Ψ‖ / 4) * (N : ℝ) := by
        have h3 := (div_le_iff₀ (by positivity : 0 < ε * ‖Ψ‖)).mp hceil
        linarith
      linarith
    have hlip_bd := hbd hN_ge_N₁ hξ ht
    have hinit_nn : 0 ≤ ∑ x : Fin d → ZMod N, torusUniform d N x *
        |ξ x / torusUniform d N x - g_s (torusEmbed x)| :=
      Finset.sum_nonneg fun x _ ↦ mul_nonneg (torusUniform_pos x).le (abs_nonneg _)
    have hΨs_init : ‖Ψ_s‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
          |ξ x / torusUniform d N x - g_s (torusEmbed x)| ≤
        ‖Ψ‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
          |ξ x / torusUniform d N x - g (torusEmbed x)| + ‖Ψ‖ * δg := by
      calc
        ‖Ψ_s‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
              |ξ x / torusUniform d N x - g_s (torusEmbed x)|
          ≤ ‖Ψ‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
              |ξ x / torusUniform d N x - g_s (torusEmbed x)| :=
            mul_le_mul_of_nonneg_right hΨs_le hinit_nn
        _ ≤ ‖Ψ‖ * ((∑ x : Fin d → ZMod N, torusUniform d N x *
              |ξ x / torusUniform d N x - g (torusEmbed x)|) + δg) :=
            mul_le_mul_of_nonneg_left hinit_diff hΨ_pos.le
        _ = ‖Ψ‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
              |ξ x / torusUniform d N x - g (torusEmbed x)| + ‖Ψ‖ * δg := by ring
    have hδΨ_bd : (1 + ‖g‖) * δΨ = ε * ‖Ψ‖ / 4 := by
      dsimp only [δΨ]; field_simp [h1g.ne']
    have hδg_bd : 2 * (δg * ‖Ψ‖) = ε * ‖Ψ‖ / 4 := by
      dsimp only [δg]; ring
    have hmul_sum : ‖Ψ‖ * (ε + ∑ x : Fin d → ZMod N, torusUniform d N x *
          |ξ x / torusUniform d N x - g (torusEmbed x)|) =
        ε * ‖Ψ‖ + ‖Ψ‖ * ∑ x : Fin d → ZMod N, torusUniform d N x *
          |ξ x / torusUniform d N x - g (torusEmbed x)| := by ring
    have hδΨ_exp : δΨ + ‖g‖ * δΨ = ε * ‖Ψ‖ / 4 := by linarith [hδΨ_bd]
    have hδg_comm : ‖Ψ‖ * δg = δg * ‖Ψ‖ := mul_comm _ _
    have hquarter : (3 : ℝ) * (ε * ‖Ψ‖ / 4) ≤ ε * ‖Ψ‖ := by
      have : 0 ≤ ε * ‖Ψ‖ := by positivity
      linarith
    dsimp only [s, I_gΨ, I_gsΨs] at hint_mono hlip_bd ⊢
    linarith

/-- Supremum-over-`[a, b]` qualitative `o(1)` formulation of Corollary 2.6 (`cor:HDL`,
`main.tex` line 402) for arbitrary continuous `g, Ψ ∈ C(𝕋^d)`. -/
theorem csup_hydrodynamic_limit_continuous_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (g Ψ : C(UnitAddTorus (Fin d), ℝ)) :
    ∀ ε > 0, ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ {N : ℕ} [NeZero N], N₀ ≤ N →
        ∀ {ξ : (Fin d → ZMod N) → ℝ}, IsProbDist ξ →
          sSup {r : ℝ | ∃ t ∈ Set.Icc a b,
            r = ∫ ω, |(∑ x : Fin d → ZMod N, etaProcess d N ξ (t * (N : ℝ) ^ 2) ω x *
                  Ψ (torusEmbed x)) -
                ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|
                ∂avgEnvLaw d N} ≤
            ‖Ψ‖ * (ε + ∑ x : Fin d → ZMod N, torusUniform d N x *
              |ξ x / torusUniform d N x - g (torusEmbed x)|) := by
  intro ε hε
  obtain ⟨N₀, hN₀, hbd⟩ := exists_hydrodynamic_limit_continuous hd ha hab g Ψ ε hε
  refine ⟨N₀, hN₀, fun {N} _ hN {ξ} hξ ↦ ?_⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  exact csSup_le ⟨_, ⟨a, ha_mem, rfl⟩⟩ fun _ ⟨t, ht, hr⟩ ↦ hr ▸ hbd hN hξ ht

/-- Sequential qualitative hydrodynamic limit for arbitrary continuous `g, Ψ ∈ C(𝕋^d)`: whenever
a sequence of initial distributions `ξ N` approximates `g(· / N) π` in `L¹(π)`, the worst-case
expected pairing error over `t ∈ [a, b]` converges to `0` as `N → ∞`. -/
theorem tendsto_csup_hydrodynamic_limit_continuous {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (g Ψ : C(UnitAddTorus (Fin d), ℝ))
    (ξ : ∀ N : ℕ, (Fin d → ZMod N) → ℝ)
    (hξ : ∀ (N : ℕ) [NeZero N], IsProbDist (ξ N))
    (hinit : Tendsto (fun N : ℕ ↦
      if h : 0 < N then
        have : NeZero N := ⟨Nat.ne_of_gt h⟩
        ∑ x : Fin d → ZMod N, torusUniform d N x *
          |ξ N x / torusUniform d N x - g (torusEmbed x)|
      else 0) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
      if h : 0 < N then
        have : NeZero N := ⟨Nat.ne_of_gt h⟩
        sSup {r : ℝ | ∃ t ∈ Set.Icc a b,
          r = ∫ ω, |(∑ x : Fin d → ZMod N,
                etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)) -
              ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|
              ∂avgEnvLaw d N}
      else 0) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := ε / (2 * (‖Ψ‖ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨N₀, _, hbd⟩ := csup_hydrodynamic_limit_continuous_le hd ha hab g Ψ ε' hε'
  obtain ⟨N₁, hinit_bd⟩ := (Metric.tendsto_atTop.mp hinit) ε' hε'
  refine ⟨max N₀ (max N₁ 1), fun N hN ↦ ?_⟩
  have hN_ge_N₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN_pos : 0 < N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  rw [dite_eq_left hN_pos]
  set errN : ℝ := sSup {r : ℝ | ∃ t ∈ Set.Icc a b,
    r = ∫ ω, |(∑ x : Fin d → ZMod N,
          etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)) -
        ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|
        ∂avgEnvLaw d N}
  have hbdd : BddAbove {r : ℝ | ∃ t ∈ Set.Icc a b,
      r = ∫ ω, |(∑ x : Fin d → ZMod N,
            etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)) -
          ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|
          ∂avgEnvLaw d N} := by
    refine ⟨‖Ψ‖ + ‖g‖ * ‖Ψ‖, fun _ ⟨t, _, hr⟩ ↦ ?_⟩
    rw [hr]
    have hpt : ∀ ω : AvgEnv d N,
        |(∑ x : Fin d → ZMod N,
            etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)) -
          ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u| ≤
          ‖Ψ‖ + ‖g‖ * ‖Ψ‖ := fun ω ↦ by
      have hη := isProbDist_etaProcess d N (hξ N) (t * (N : ℝ) ^ 2) ω
      have h1 : |∑ x : Fin d → ZMod N,
          etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)| ≤ ‖Ψ‖ := by
        calc
          |∑ x : Fin d → ZMod N,
              etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)|
            ≤ ∑ x : Fin d → ZMod N,
                |etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : Fin d → ZMod N,
                etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * ‖Ψ‖ :=
              Finset.sum_le_sum fun x _ ↦ by
                rw [abs_mul, abs_of_nonneg (hη.nonneg x)]
                exact mul_le_mul_of_nonneg_left (Ψ.norm_coe_le_norm _) (hη.nonneg x)
          _ = ‖Ψ‖ := by rw [← Finset.sum_mul, hη.sum_eq_one, one_mul]
      have h2 : |∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u| ≤
          ‖g‖ * ‖Ψ‖ := by
        have hg_cont : Continuous (torusHalfLaplacianFlow d g t) := by
          by_cases ht0 : t ≤ 0
          · rw [show torusHalfLaplacianFlow d g t = ⇑g from
              funext fun u ↦ torusHalfLaplacianFlow_of_nonpos d _ ht0 u]
            exact g.continuous
          · exact continuous_torusHalfLaplacianFlow d g (not_le.mp ht0)
        have hint : Integrable (fun u : UnitAddTorus (Fin d) ↦
            torusHalfLaplacianFlow d g t u * Ψ u) :=
          (hg_cont.mul Ψ.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
        exact abs_integral_le_integral_abs.trans
          ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (integrable_const (‖g‖ * ‖Ψ‖)) (ae_of_all _ fun u ↦ by
              dsimp only
              rw [abs_mul]
              exact mul_le_mul (torusHalfLaplacianFlow_norm_le d g t u) (Ψ.norm_coe_le_norm u)
                (abs_nonneg _) (norm_nonneg g))).trans_eq (by simp [probReal_univ]))
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hint : Integrable (fun ω ↦
        |(∑ x : Fin d → ZMod N,
            etaProcess d N (ξ N) (t * (N : ℝ) ^ 2) ω x * Ψ (torusEmbed x)) -
          ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|)
        (avgEnvLaw d N) := by
      simp_rw [etaProcess_def]
      exact integrable_comp_etaTransition d N
        (F := fun M ↦ |(∑ x : Fin d → ZMod N, (ξ N ᵥ* M) x * Ψ (torusEmbed x)) -
          ∫ u : UnitAddTorus (Fin d), torusHalfLaplacianFlow d g t u * Ψ u|)
        (by simp only [Matrix.vecMul, dotProduct]; fun_prop) 0 (t * (N : ℝ) ^ 2)
    exact (integral_mono hint (integrable_const _) hpt).trans_eq
      (by rw [integral_const, smul_eq_mul, probReal_univ, one_mul])
  have herr_nn : 0 ≤ errN :=
    le_csSup_of_le hbdd ⟨a, ⟨le_rfl, hab⟩, rfl⟩ (integral_nonneg fun _ ↦ abs_nonneg _)
  have hinit_N := hinit_bd N hN_ge_N₁
  rw [dite_eq_left hN_pos, Real.dist_eq, sub_zero] at hinit_N
  have hinit_le : ∑ x : Fin d → ZMod N, torusUniform d N x *
      |ξ N x / torusUniform d N x - g (torusEmbed x)| < ε' :=
    (le_abs_self _).trans_lt hinit_N
  have herr_le : errN ≤ ‖Ψ‖ * (ε' + ∑ x : Fin d → ZMod N, torusUniform d N x *
      |ξ N x / torusUniform d N x - g (torusEmbed x)|) :=
    hbd hN_ge_N₀ (hξ N)
  have herr_lt : errN < ε := by
    have h1 : ‖Ψ‖ * (ε' + ∑ x : Fin d → ZMod N, torusUniform d N x *
        |ξ N x / torusUniform d N x - g (torusEmbed x)|) ≤ ‖Ψ‖ * (2 * ε') :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg Ψ)
    have h2 : ‖Ψ‖ * (2 * ε') = (‖Ψ‖ / (‖Ψ‖ + 1)) * ε := by
      dsimp only [ε']; field_simp [show ‖Ψ‖ + 1 ≠ 0 by positivity]
    have h3 : (‖Ψ‖ / (‖Ψ‖ + 1)) * ε < 1 * ε :=
      mul_lt_mul_of_pos_right
        ((div_lt_one (by positivity : 0 < ‖Ψ‖ + 1)).mpr (by linarith)) hε
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn]
  exact herr_lt

end Papers.arxiv_2311_14176
end
