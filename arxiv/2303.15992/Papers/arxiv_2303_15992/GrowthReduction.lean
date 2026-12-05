module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Khintchine Growth Reduction, Divergent Benchmarks, and WLOG Counterexamples

This module develops the real-analytic growth and summability infrastructure for Khintchine
test functions `ψ : ℝ → ℝ` used across `arXiv:2303.15992`, together with the iterated-logarithm
divergent benchmark and compiling counterexamples to the unrestricted growth-reduction step:

- **Affine rescaling under positive constants** (`summable_inv_comp_mul_of_monotone`,
  `not_summable_inv_comp_mul_of_monotone`, `tendsto_comp_mul_div_klogk`,
  `tendsto_comp_mul_div_klogk_loglogk`): invariance of convergence/divergence of
  `∑ 1 / ψ(k + 1)` and of super-`K log K` / super-`K log K log log K` growth under
  `ψ̃(k) = C₁ · ψ(C₂ · k)` (`C₁, C₂ > 0`).
- **Iterated-logarithm divergent benchmark and automatic majorants** (`iteratedLogBenchmark`,
  `not_summable_inv_iteratedLogBenchmark`, `exists_super_klogk_majorant_of_eventually_le`,
  `exists_super_klogk_loglogk_majorant_of_eventually_le`): an explicit monotone majorant
  `u · log(u + 2) · log(log(u + 16)) · log(log(log(u + 1024)))` (`u = max x 1`) whose reciprocal
  series diverges while dominating both `K log K` and `K log K log log K`, yielding automatic
  majorants for standard Khintchine functions including `x` and `x · log(x + 1) · log(log(x + 10))`.
- **Counterexamples to unrestricted WLOG growth reduction** (`not_wlog_super_klogk_majorant`,
  `not_wlog_super_klogk_loglogk_majorant`): a strictly positive monotone step function `ψ` on a
  tower `T(0) = 16`, `T(m + 1) = 2 ^ T(m)` with `∑ 1 / ψ(k + 1) = ∞` such that *every* monotone
  majorant `φ ≥ ψ` on `(0, ∞)` satisfying `φ(K) / (K log K) → ∞` has `∑ 1 / φ(k + 1) < ∞`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - Lines 506, 864, 1304 (`\tilde{\psi}(k) = C_1 \psi(C_2 k)`):
    `summable_inv_comp_mul_of_monotone`, `not_summable_inv_comp_mul_of_monotone`,
    `tendsto_comp_mul_div_klogk`, `tendsto_comp_mul_div_klogk_loglogk`.
  - Lines 191, 217, 1475 (discrepancy scale `ψ(x) = x` and asymmetric/symmetric separation
    scale `ψ(x) = x log(x + 1) log log(x + 10)`):
    `iteratedLogBenchmark`, `not_summable_inv_iteratedLogBenchmark`,
    `not_summable_inv_mul_log_add_one_mul_loglog`, `not_summable_inv_mul_log_mul_loglog`,
    `exists_super_klogk_majorant_id`, `exists_super_klogk_loglogk_majorant_id`,
    `exists_super_klogk_majorant_mul_log_add_one_mul_loglog`,
    `exists_super_klogk_loglogk_majorant_mul_log_add_one_mul_loglog`.
  - Lines 857 and 1298 (growth-reduction claim in the proofs of
    `\label{ThmUpperDensDiscFunctionsRefined}`, `\label{ThmKoksRefined}`, and `\label{logthm}`):
    `exists_super_klogk_majorant_of_tendsto`, `exists_super_klogk_loglogk_majorant_of_tendsto`,
    `exists_super_klogk_majorant_of_eventually_le`,
    `exists_super_klogk_loglogk_majorant_of_eventually_le`,
    `not_wlog_super_klogk_majorant`, `not_wlog_super_klogk_loglogk_majorant`.
-/

@[expose] public section

open Finset Filter

namespace Papers.arxiv_2303_15992

/-! ### Elementary logarithm and product helpers -/

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ) ≠ 1)
  rw [Real.log_inv] at h
  linarith

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
  linarith

private lemma half_mul_lt_log_two_pow {k : ℕ} (hk : 0 < k) :
    (k : ℝ) / 2 < Real.log ((2 : ℝ) ^ k) := by
  rw [Real.log_pow]
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  nlinarith [half_lt_log_two]

private lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  simpa [ (by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ)) ] using
    half_mul_lt_log_two_pow (k := 2) (by omega)

private lemma two_lt_log_sixteen : (2 : ℝ) < Real.log 16 := by
  have h := half_mul_lt_log_two_pow (k := 4) (by omega)
  norm_num at h
  exact h

private lemma five_lt_log_1024 : (5 : ℝ) < Real.log 1024 := by
  have h := half_mul_lt_log_two_pow (k := 10) (by omega)
  norm_num at h
  exact h

private lemma mul3_le_mul3 {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) :
    a₁ * b₁ * c₁ ≤ a₂ * b₂ * c₂ :=
  mul_le_mul (mul_le_mul ha hb hb₁ (ha₁.trans ha)) hc hc₁
    (mul_nonneg (ha₁.trans ha) (hb₁.trans hb))

private lemma mul4_le_mul4 {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hc₁ : 0 ≤ c₁) (hd₁ : 0 ≤ d₁) :
    a₁ * b₁ * c₁ * d₁ ≤ a₂ * b₂ * c₂ * d₂ :=
  mul_le_mul (mul3_le_mul3 ha hb hc ha₁ hb₁ hc₁) hd hd₁
    (mul_nonneg (mul_nonneg (ha₁.trans ha) (hb₁.trans hb)) (hc₁.trans hc))

/-! ### Section 1: Affine rescaling of monotone functions -/

private lemma sum_range_mul_div (g : ℕ → ℝ) (M N : ℕ) :
    ∑ k ∈ range (M * N), g (k / M) = (M : ℝ) * ∑ j ∈ range N, g j := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ r ∈ range M, g ((M * N + r) / M) = g N := by
        intro r hr
        rw [mem_range] at hr
        rw [mul_comm M N, add_comm, Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hr, zero_add]
      rw [sum_congr rfl hconst, sum_const, card_range, nsmul_eq_mul]

/-- If `ψ : ℝ → ℝ` is monotone, positive on `(0, ∞)`, and `∑ 1 / ψ(k + 1)` converges, then for
any `C₁, C₂ > 0` the rescaled series `∑ 1 / (C₁ · ψ(C₂ · (k + 1)))` also converges. -/
theorem summable_inv_comp_mul_of_monotone {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hsum : Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    Summable (fun k : ℕ ↦ 1 / (C₁ * ψ (C₂ * (k + 1)))) := by
  set M : ℕ := ⌈1 / C₂⌉₊ + 1
  have hM_one : 1 ≤ M := Nat.succ_pos _
  have hCM : (1 : ℝ) ≤ C₂ * M := by
    have hle : 1 / C₂ ≤ (M : ℝ) :=
      (Nat.le_ceil (1 / C₂)).trans (by exact_mod_cast Nat.le_succ _)
    rwa [div_le_iff₀ hC₂, mul_comm] at hle
  rw [← summable_nat_add_iff M]
  let g : ℕ → ℝ := fun j ↦ 1 / ψ ((j : ℝ) + 1)
  have hf_nonneg : ∀ k : ℕ, 0 ≤ 1 / (C₁ * ψ (C₂ * (((k + M : ℕ) : ℝ) + 1))) := fun k ↦
    div_nonneg zero_le_one (mul_pos hC₁ (hpos _ (by positivity))).le
  have hg_nonneg : ∀ j : ℕ, 0 ≤ g j := fun j ↦
    div_nonneg zero_le_one (hpos _ (by positivity)).le
  have hterm : ∀ k : ℕ,
      1 / (C₁ * ψ (C₂ * (((k + M : ℕ) : ℝ) + 1))) ≤ (1 / C₁) * g (k / M) := by
    intro k
    set j : ℕ := k / M
    have hMj_nat : M * (j + 1) ≤ k + M := by
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le k M) M
    have hMj_real : (M : ℝ) * ((j : ℝ) + 1) ≤ ((k + M : ℕ) : ℝ) + 1 := by
      have hcast : ((M * (j + 1) : ℕ) : ℝ) ≤ ((k + M : ℕ) : ℝ) := by exact_mod_cast hMj_nat
      push_cast at hcast ⊢
      linarith
    have harg : (j : ℝ) + 1 ≤ C₂ * (((k + M : ℕ) : ℝ) + 1) := calc
      (j : ℝ) + 1 = 1 * ((j : ℝ) + 1) := (one_mul _).symm
      _ ≤ (C₂ * M) * ((j : ℝ) + 1) := by gcongr
      _ = C₂ * ((M : ℝ) * ((j : ℝ) + 1)) := by ring
      _ ≤ C₂ * (((k + M : ℕ) : ℝ) + 1) := by gcongr
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos hC₁ (hpos _ (by positivity)))
      (mul_le_mul_of_nonneg_left (hmono harg) hC₁.le)
  refine summable_of_sum_range_le hf_nonneg (c := (1 / C₁) * ((M : ℝ) * ∑' j : ℕ, g j)) fun n ↦ ?_
  have hn_le : n ≤ M * (n + 1) := (by omega : n ≤ 1 * (n + 1)).trans
    (Nat.mul_le_mul_right (n + 1) hM_one)
  calc
    ∑ k ∈ range n, 1 / (C₁ * ψ (C₂ * (((k + M : ℕ) : ℝ) + 1)))
      ≤ ∑ k ∈ range n, (1 / C₁) * g (k / M) := sum_le_sum fun k _ ↦ hterm k
    _ = (1 / C₁) * ∑ k ∈ range n, g (k / M) := by rw [← mul_sum]
    _ ≤ (1 / C₁) * ∑ k ∈ range (M * (n + 1)), g (k / M) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le) fun k _ _ ↦ hg_nonneg (k / M))
          (by positivity)
    _ = (1 / C₁) * ((M : ℝ) * ∑ j ∈ range (n + 1), g j) := by rw [sum_range_mul_div g M (n + 1)]
    _ ≤ (1 / C₁) * ((M : ℝ) * ∑' j : ℕ, g j) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun j _ ↦ hg_nonneg j) (by positivity))
          (by positivity)

/-- If `ψ : ℝ → ℝ` is monotone, positive on `(0, ∞)`, and `∑ 1 / ψ(k + 1)` diverges, then for
any `C₁, C₂ > 0` the rescaled series `∑ 1 / (C₁ · ψ(C₂ · (k + 1)))` also diverges. -/
theorem not_summable_inv_comp_mul_of_monotone {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hdiv : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ¬ Summable (fun k : ℕ ↦ 1 / (C₁ * ψ (C₂ * (k + 1)))) := by
  intro hsum
  apply hdiv
  let ψ' : ℝ → ℝ := fun x ↦ C₁ * ψ (C₂ * x)
  have hmono' : Monotone ψ' := fun x y hxy ↦
    mul_le_mul_of_nonneg_left (hmono (mul_le_mul_of_nonneg_left hxy hC₂.le)) hC₁.le
  have hpos' : ∀ x : ℝ, 0 < x → 0 < ψ' x := fun x hx ↦ mul_pos hC₁ (hpos _ (mul_pos hC₂ hx))
  have hback := summable_inv_comp_mul_of_monotone hmono' hpos' hsum
    (one_div_pos.mpr hC₁) (one_div_pos.mpr hC₂)
  refine hback.congr fun k ↦ ?_
  dsimp only [ψ']
  have hC₁_ne : C₁ ≠ 0 := hC₁.ne'
  have hC₂_ne : C₂ ≠ 0 := hC₂.ne'
  have h1 : (1 / C₁) * (C₁ * ψ (C₂ * (1 / C₂ * ((k : ℝ) + 1)))) =
      ψ (C₂ * (1 / C₂ * ((k : ℝ) + 1))) := by field_simp
  have h2 : C₂ * (1 / C₂ * ((k : ℝ) + 1)) = (k : ℝ) + 1 := by field_simp
  rw [h1, h2]

/-- Super-`K log K log log K` growth implies super-`K log K` growth along `ℕ`. -/
theorem tendsto_div_klogk_of_tendsto_div_klogk_loglogk {φ : ℝ → ℝ}
    (h : Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K)))
      atTop atTop) :
    Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [eventually_ge_atTop (256 : ℕ), h.eventually_ge_atTop 0] with K hK hnonneg
  have hK_real : (256 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hlog256 : (4 : ℝ) < Real.log 256 := by
    have h := half_mul_lt_log_two_pow (k := 8) (by omega)
    norm_num at h
    exact h
  have hlogK_gt4 : (4 : ℝ) < Real.log K :=
    hlog256.trans_le (Real.log_le_log (by norm_num) hK_real)
  have hloglogK_ge1 : (1 : ℝ) ≤ Real.log (Real.log K) :=
    (one_lt_log_four.trans (Real.log_lt_log (by norm_num) hlogK_gt4)).le
  have hloglogK_ne : Real.log (Real.log K) ≠ 0 := by linarith
  rw [show φ K / ((K : ℝ) * Real.log K) =
      (φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) * Real.log (Real.log K) by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hloglogK_ne]]
  exact le_mul_of_one_le_right hnonneg hloglogK_ge1

private lemma tendsto_nat_floor_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun K : ℕ ↦ ⌊c * (K : ℝ)⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨⌈(b : ℝ) / c⌉₊, fun K hK ↦ Nat.le_floor ?_⟩
  have h1 : (b : ℝ) / c ≤ (K : ℝ) :=
    (Nat.le_ceil ((b : ℝ) / c)).trans (by exact_mod_cast hK)
  rwa [div_le_iff₀ hc, mul_comm] at h1

private lemma floor_mul_klogk_bounds {C₂ : ℝ} (hC₂ : 0 < C₂) :
    ∀ᶠ K : ℕ in atTop,
      16 ≤ ⌊C₂ * (K : ℝ)⌋₊ ∧
        (C₂ / 4) * ((K : ℝ) * Real.log K) ≤
          (⌊C₂ * (K : ℝ)⌋₊ : ℝ) * Real.log (⌊C₂ * (K : ℝ)⌋₊ : ℝ) ∧
        (C₂ / 8) * ((K : ℝ) * Real.log K * Real.log (Real.log K)) ≤
          (⌊C₂ * (K : ℝ)⌋₊ : ℝ) * Real.log (⌊C₂ * (K : ℝ)⌋₊ : ℝ) *
            Real.log (Real.log (⌊C₂ * (K : ℝ)⌋₊ : ℝ)) := by
  have hlin₁ : Tendsto (fun K : ℕ ↦ (C₂ / 2) * (K : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have hlin₂ : Tendsto (fun K : ℕ ↦ (C₂ / 2) ^ 2 * (K : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (16 : ℕ), hlin₁.eventually_ge_atTop 16,
    hlin₂.eventually_ge_atTop 1] with K hK16 hCK16 hC2K1
  set M : ℕ := ⌊C₂ * (K : ℝ)⌋₊
  have hM_lower : (C₂ / 2) * (K : ℝ) ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one (C₂ * (K : ℝ))
    linarith
  have hM_ge16_real : (16 : ℝ) ≤ (M : ℝ) := hCK16.trans hM_lower
  have hK_real : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hK_le_Msq : (K : ℝ) ≤ (M : ℝ) ^ (2 : ℕ) := calc
    (K : ℝ) = 1 * (K : ℝ) := (one_mul _).symm
    _ ≤ ((C₂ / 2) ^ 2 * (K : ℝ)) * (K : ℝ) := by gcongr
    _ = ((C₂ / 2) * (K : ℝ)) ^ (2 : ℕ) := by ring
    _ ≤ (M : ℝ) ^ (2 : ℕ) := by gcongr
  have hlogK_le : Real.log K ≤ 2 * Real.log M := by
    have h := Real.log_le_log (by linarith) hK_le_Msq
    rwa [Real.log_pow, Nat.cast_two] at h
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by linarith)
  have hfirst : (C₂ / 4) * ((K : ℝ) * Real.log K) ≤ (M : ℝ) * Real.log M := by
    calc
      (C₂ / 4) * ((K : ℝ) * Real.log K)
        = ((C₂ / 2) * (K : ℝ)) * ((1 / 2) * Real.log K) := by ring
      _ ≤ (M : ℝ) * Real.log M :=
        mul_le_mul hM_lower (by linarith) (by linarith) (by linarith)
  have hlogM_gt2 : (2 : ℝ) < Real.log M :=
    two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) hM_ge16_real)
  have hlogK_le_sq : Real.log K ≤ (Real.log M) ^ (2 : ℕ) :=
    hlogK_le.trans (by nlinarith)
  have hloglog_le : Real.log (Real.log K) ≤ 2 * Real.log (Real.log M) := by
    have h := Real.log_le_log hlogK_pos hlogK_le_sq
    rwa [Real.log_pow, Nat.cast_two] at h
  have hlogK_gt2 : (2 : ℝ) < Real.log K :=
    two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) hK_real)
  have hloglogK_pos : 0 < Real.log (Real.log K) := Real.log_pos (by linarith)
  have hsecond :
      (C₂ / 8) * ((K : ℝ) * Real.log K * Real.log (Real.log K)) ≤
        (M : ℝ) * Real.log M * Real.log (Real.log M) := by
    calc
      (C₂ / 8) * ((K : ℝ) * Real.log K * Real.log (Real.log K))
        = ((C₂ / 4) * ((K : ℝ) * Real.log K)) * ((1 / 2) * Real.log (Real.log K)) := by ring
      _ ≤ ((M : ℝ) * Real.log M) * Real.log (Real.log M) :=
        mul_le_mul hfirst (by linarith) (by linarith) (by positivity)
  exact ⟨by exact_mod_cast hM_ge16_real, hfirst, hsecond⟩

/-- If `φ : ℝ → ℝ` is monotone and `φ(K) / (K log K) → ∞`, then for any `C₁, C₂ > 0` we also
have `C₁ · φ(C₂ · K) / (K log K) → ∞`. -/
theorem tendsto_comp_mul_div_klogk {φ : ℝ → ℝ} (hmono : Monotone φ)
    (htendsto : Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    Tendsto (fun K : ℕ ↦ C₁ * φ (C₂ * K) / ((K : ℝ) * Real.log K)) atTop atTop := by
  have hcomp := htendsto.comp (tendsto_nat_floor_mul_atTop hC₂)
  rw [tendsto_atTop_atTop]
  intro B
  set B' : ℝ := max 1 (B / (C₁ * (C₂ / 4)))
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (16 : ℕ)).and
      ((floor_mul_klogk_bounds hC₂).and (hcomp.eventually_ge_atTop B'))
  refine ⟨K₀, fun K hK ↦ ?_⟩
  obtain ⟨hK16, ⟨hM16, hMbound, _⟩, hMB'⟩ := hK₀ K hK
  set M : ℕ := ⌊C₂ * (K : ℝ)⌋₊
  have hK_real : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hM_real : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
  have hKlogK_pos : 0 < (K : ℝ) * Real.log K :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hMlogM_pos : 0 < (M : ℝ) * Real.log M :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hφCK : B' * ((C₂ / 4) * ((K : ℝ) * Real.log K)) ≤ φ (C₂ * K) :=
    (mul_le_mul_of_nonneg_left hMbound hB'_pos.le).trans
      (((le_div_iff₀ hMlogM_pos).mp hMB').trans (hmono (Nat.floor_le (by positivity))))
  have htarget : B ≤ C₁ * (C₂ / 4) * B' := by
    have hle : B / (C₁ * (C₂ / 4)) ≤ B' := le_max_right _ _
    rwa [div_le_iff₀ (by positivity : 0 < C₁ * (C₂ / 4)), mul_comm] at hle
  rw [le_div_iff₀ hKlogK_pos]
  calc
    B * ((K : ℝ) * Real.log K)
      ≤ (C₁ * (C₂ / 4) * B') * ((K : ℝ) * Real.log K) :=
        mul_le_mul_of_nonneg_right htarget hKlogK_pos.le
    _ = C₁ * (B' * ((C₂ / 4) * ((K : ℝ) * Real.log K))) := by ring
    _ ≤ C₁ * φ (C₂ * K) := mul_le_mul_of_nonneg_left hφCK hC₁.le

/-- If `φ : ℝ → ℝ` is monotone and `φ(K) / (K log K log log K) → ∞`, then for any `C₁, C₂ > 0`
we also have `C₁ · φ(C₂ · K) / (K log K log log K) → ∞`. -/
theorem tendsto_comp_mul_div_klogk_loglogk {φ : ℝ → ℝ} (hmono : Monotone φ)
    (htendsto :
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) atTop atTop)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    Tendsto
      (fun K : ℕ ↦ C₁ * φ (C₂ * K) / ((K : ℝ) * Real.log K * Real.log (Real.log K)))
      atTop atTop := by
  have hcomp := htendsto.comp (tendsto_nat_floor_mul_atTop hC₂)
  rw [tendsto_atTop_atTop]
  intro B
  set B' : ℝ := max 1 (B / (C₁ * (C₂ / 8)))
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (16 : ℕ)).and
      ((floor_mul_klogk_bounds hC₂).and (hcomp.eventually_ge_atTop B'))
  refine ⟨K₀, fun K hK ↦ ?_⟩
  obtain ⟨hK16, ⟨hM16, _, hMbound⟩, hMB'⟩ := hK₀ K hK
  set M : ℕ := ⌊C₂ * (K : ℝ)⌋₊
  have hK_real : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK16
  have hM_real : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
  have hlogK_gt2 : (2 : ℝ) < Real.log K :=
    two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) hK_real)
  have hlogM_gt2 : (2 : ℝ) < Real.log M :=
    two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) hM_real)
  have hdenomK_pos : 0 < (K : ℝ) * Real.log K * Real.log (Real.log K) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (Real.log_pos (by linarith))
  have hdenomM_pos : 0 < (M : ℝ) * Real.log M * Real.log (Real.log M) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (Real.log_pos (by linarith))
  have hφCK : B' * ((C₂ / 8) * ((K : ℝ) * Real.log K * Real.log (Real.log K))) ≤ φ (C₂ * K) :=
    (mul_le_mul_of_nonneg_left hMbound hB'_pos.le).trans
      (((le_div_iff₀ hdenomM_pos).mp hMB').trans (hmono (Nat.floor_le (by positivity))))
  have htarget : B ≤ C₁ * (C₂ / 8) * B' := by
    have hle : B / (C₁ * (C₂ / 8)) ≤ B' := le_max_right _ _
    rwa [div_le_iff₀ (by positivity : 0 < C₁ * (C₂ / 8)), mul_comm] at hle
  rw [le_div_iff₀ hdenomK_pos]
  calc
    B * ((K : ℝ) * Real.log K * Real.log (Real.log K))
      ≤ (C₁ * (C₂ / 8) * B') * ((K : ℝ) * Real.log K * Real.log (Real.log K)) :=
        mul_le_mul_of_nonneg_right htarget hdenomK_pos.le
    _ = C₁ * (B' * ((C₂ / 8) * ((K : ℝ) * Real.log K * Real.log (Real.log K)))) := by ring
    _ ≤ C₁ * φ (C₂ * K) := mul_le_mul_of_nonneg_left hφCK hC₁.le

/-! ### Section 2: Iterated-logarithm divergent benchmark and automatic majorants -/

/-- Canonical iterated-logarithm divergent benchmark
`u · log(u + 2) · log(log(u + 16)) · log(log(log(u + 1024)))` with `u = max x 1`. -/
noncomputable def iteratedLogBenchmark (x : ℝ) : ℝ :=
  let u := max x 1
  u * Real.log (u + 2) * Real.log (Real.log (u + 16)) *
    Real.log (Real.log (Real.log (u + 1024)))

/-- Unfolding identity for `iteratedLogBenchmark`. -/
lemma iteratedLogBenchmark_def (x : ℝ) :
    iteratedLogBenchmark x =
      let u := max x 1
      u * Real.log (u + 2) * Real.log (Real.log (u + 16)) *
        Real.log (Real.log (Real.log (u + 1024))) := rfl

private lemma iteratedLogBenchmark_factors_pos {u : ℝ} (hu : 1 ≤ u) :
    0 < Real.log (u + 2) ∧
      2 < Real.log (u + 16) ∧
      0 < Real.log (Real.log (u + 16)) ∧
      5 < Real.log (u + 1024) ∧
      1 < Real.log (Real.log (u + 1024)) ∧
      0 < Real.log (Real.log (Real.log (u + 1024))) := by
  have h1 : 0 < Real.log (u + 2) := Real.log_pos (by linarith)
  have h16 : (2 : ℝ) < Real.log (u + 16) :=
    two_lt_log_sixteen.trans (Real.log_lt_log (by norm_num) (by linarith))
  have h2 : 0 < Real.log (Real.log (u + 16)) := Real.log_pos (by linarith)
  have h1024 : (5 : ℝ) < Real.log (u + 1024) :=
    five_lt_log_1024.trans (Real.log_lt_log (by norm_num) (by linarith))
  have hll1024 : (1 : ℝ) < Real.log (Real.log (u + 1024)) :=
    one_lt_log_four.trans (Real.log_lt_log (by norm_num) (by linarith))
  exact ⟨h1, h16, h2, h1024, hll1024, Real.log_pos hll1024⟩

/-- `iteratedLogBenchmark` is strictly positive everywhere on `ℝ`. -/
theorem iteratedLogBenchmark_pos (x : ℝ) : 0 < iteratedLogBenchmark x := by
  rw [iteratedLogBenchmark_def]
  dsimp only
  set u := max x 1
  have hu : 1 ≤ u := le_max_right x 1
  obtain ⟨h1, _, h2, _, _, h3⟩ := iteratedLogBenchmark_factors_pos hu
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  positivity

/-- `iteratedLogBenchmark` is monotone on `ℝ`. -/
theorem monotone_iteratedLogBenchmark : Monotone iteratedLogBenchmark := by
  intro x y hxy
  rw [iteratedLogBenchmark_def, iteratedLogBenchmark_def]
  dsimp only
  set u := max x 1
  set v := max y 1
  have huv : u ≤ v := max_le_max_right 1 hxy
  have hu : 1 ≤ u := le_max_right x 1
  obtain ⟨hu1, hu16, hu2, hu1024, hull1024, hu3⟩ := iteratedLogBenchmark_factors_pos hu
  refine mul4_le_mul4 huv
    (Real.log_le_log (by linarith) (by linarith))
    (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith)))
    (Real.log_le_log (by linarith)
      (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith))))
    (by linarith) hu1.le hu2.le hu3.le

private lemma not_summable_of_antitone_condense {f : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ f k)
    (hanti : Antitone f) (hdiv : ¬ Summable (fun m : ℕ ↦ (2 : ℝ) ^ m * f (2 ^ (m + 1)))) :
    ¬ Summable f := by
  intro hf
  apply hdiv
  refine summable_of_sum_range_le (fun m ↦ mul_nonneg (by positivity) (hnonneg _))
    (c := ∑' k : ℕ, f k) fun M ↦ ?_
  have hsum_le : ∑ m ∈ range M, (2 : ℝ) ^ m * f (2 ^ (m + 1)) ≤ ∑ k ∈ Ico 1 (2 ^ M), f k := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ← sum_Ico_consecutive f Nat.one_le_two_pow
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ M))]
      refine add_le_add ih ?_
      have hsub : 2 ^ (M + 1) - 2 ^ M = 2 ^ M := by grind
      calc
        (2 : ℝ) ^ M * f (2 ^ (M + 1))
          = ∑ _k ∈ Ico (2 ^ M) (2 ^ (M + 1)), f (2 ^ (M + 1)) := by
              rw [sum_const, Nat.card_Ico, hsub, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ ∑ k ∈ Ico (2 ^ M) (2 ^ (M + 1)), f k :=
              sum_le_sum fun k hk ↦ hanti (Nat.le_of_lt (mem_Ico.mp hk).2)
  exact hsum_le.trans <|
    (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ mem_range.mpr (mem_Ico.mp hk).2)
      fun k _ _ ↦ hnonneg k).trans (hf.sum_le_tsum _ fun k _ ↦ hnonneg k)

private lemma two_pow_succ_add_le {m c : ℕ} (hc : c ≤ 2 ^ (m + 1)) :
    ((2 ^ (m + 1) : ℕ) : ℝ) + (c : ℝ) ≤ 4 * (2 : ℝ) ^ m ∧
      Real.log (((2 ^ (m + 1) : ℕ) : ℝ) + (c : ℝ)) ≤ (m : ℝ) + 2 := by
  have hc_real : (c : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hc
  have hpow : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by ring
  have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  have hu : ((2 ^ (m + 1) : ℕ) : ℝ) + (c : ℝ) ≤ (2 : ℝ) ^ (m + 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpos : 0 < ((2 ^ (m + 1) : ℕ) : ℝ) + (c : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    linarith
  have hlog : Real.log (((2 ^ (m + 1) : ℕ) : ℝ) + (c : ℝ)) ≤ (m : ℝ) + 2 := calc
    Real.log (((2 ^ (m + 1) : ℕ) : ℝ) + (c : ℝ)) ≤ Real.log ((2 : ℝ) ^ (m + 2)) :=
      Real.log_le_log hpos hu
    _ = ((m + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ ((m + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left log_two_lt_one.le (by positivity)
    _ = (m : ℝ) + 2 := by push_cast; ring
  exact ⟨hu.trans_eq hpow, hlog⟩

private lemma not_summable_inv_add_two : ¬ Summable (fun p : ℕ ↦ 1 / ((p : ℝ) + 2)) := by
  refine not_summable_of_antitone_condense (fun p ↦ by positivity)
    (fun a b hab ↦ one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hab 2))
    fun hsum ↦ ?_
  have hconst : Summable (fun _ : ℕ ↦ (1 / 4 : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by norm_num) (fun q ↦ ?_) hsum
    have h2 : 2 ≤ 2 ^ (q + 1) :=
      (by rfl : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨hden, _⟩ := two_pow_succ_add_le (m := q) (c := 2) h2
    have hpos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
    calc
      (1 / 4 : ℝ) = (2 : ℝ) ^ q * (1 / (4 * (2 : ℝ) ^ q)) := by field_simp
      _ ≤ (2 : ℝ) ^ q * (1 / (((2 ^ (q + 1) : ℕ) : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (by simpa using hden)) hpos.le
  linarith [tendsto_nhds_unique hconst.tendsto_atTop_zero tendsto_const_nhds]

private lemma not_summable_inv_mul_log_add_two :
    ¬ Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2))) := by
  have hlog_pos : ∀ n : ℕ, 0 < Real.log ((n : ℝ) + 2) := fun n ↦
    Real.log_pos (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hpos_den : ∀ n : ℕ, 0 < ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := fun n ↦
    mul_pos (by positivity) (hlog_pos n)
  refine not_summable_of_antitone_condense (fun n ↦ (one_div_pos.mpr (hpos_den n)).le)
    (fun a b hab ↦ ?_) fun hsum ↦ ?_
  · have hab' : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
    exact one_div_le_one_div_of_le (hpos_den a)
      (mul_le_mul hab' (Real.log_le_log (by positivity) hab') (hlog_pos a).le (by positivity))
  · apply not_summable_inv_add_two
    have hscaled : Summable (fun p : ℕ ↦ (1 / 4 : ℝ) * (1 / ((p : ℝ) + 2))) := by
      refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_) hsum
      have h2 : 2 ≤ 2 ^ (p + 1) :=
        (by rfl : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨hu, hlog⟩ := two_pow_succ_add_le (m := p) (c := 2) h2
      have hprod : (((2 ^ (p + 1) : ℕ) : ℝ) + 2) * Real.log (((2 ^ (p + 1) : ℕ) : ℝ) + 2) ≤
          (4 * (2 : ℝ) ^ p) * ((p : ℝ) + 2) :=
        mul_le_mul (by simpa using hu) (by simpa using hlog) (hlog_pos _).le (by positivity)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      calc
        (1 / 4 : ℝ) * (1 / ((p : ℝ) + 2))
          = (2 : ℝ) ^ p * (1 / ((4 * (2 : ℝ) ^ p) * ((p : ℝ) + 2))) := by field_simp
        _ ≤ (2 : ℝ) ^ p *
            (1 / ((((2 ^ (p + 1) : ℕ) : ℝ) + 2) * Real.log (((2 ^ (p + 1) : ℕ) : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (hpos_den _) hprod) hpow_pos.le
    exact (hscaled.mul_left 4).congr fun p ↦ by ring

private lemma not_summable_inv_mul_log_mul_loglog_add_four :
    ¬ Summable (fun m : ℕ ↦
      1 / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4) * Real.log (Real.log ((m : ℝ) + 4)))) := by
  have hlog_gt1 : ∀ m : ℕ, 1 < Real.log ((m : ℝ) + 4) := fun m ↦
    one_lt_log_four.trans_le
      (Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]))
  have hpos_den : ∀ m : ℕ,
      0 < ((m : ℝ) + 4) * Real.log ((m : ℝ) + 4) * Real.log (Real.log ((m : ℝ) + 4)) := fun m ↦
    mul_pos (mul_pos (by positivity) (lt_trans zero_lt_one (hlog_gt1 m)))
      (Real.log_pos (hlog_gt1 m))
  refine not_summable_of_antitone_condense (fun m ↦ (one_div_pos.mpr (hpos_den m)).le)
    (fun a b hab ↦ ?_) fun hsum ↦ ?_
  · have hab' : (a : ℝ) + 4 ≤ (b : ℝ) + 4 := by exact_mod_cast Nat.add_le_add_right hab 4
    have hl1 : Real.log ((a : ℝ) + 4) ≤ Real.log ((b : ℝ) + 4) :=
      Real.log_le_log (by positivity) hab'
    exact one_div_le_one_div_of_le (hpos_den a) <|
      mul3_le_mul3 hab' hl1 (Real.log_le_log (lt_trans zero_lt_one (hlog_gt1 a)) hl1)
        (by positivity) (lt_trans zero_lt_one (hlog_gt1 a)).le (Real.log_pos (hlog_gt1 a)).le
  · apply not_summable_inv_mul_log_add_two
    rw [← summable_nat_add_iff 1]
    have hshift := (summable_nat_add_iff 1).mpr hsum
    have hscaled : Summable (fun n : ℕ ↦
        (1 / 4 : ℝ) * (1 / ((((n + 1 : ℕ) : ℝ) + 2) * Real.log (((n + 1 : ℕ) : ℝ) + 2)))) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ by
          have hl : 0 < Real.log (((n + 1 : ℕ) : ℝ) + 2) :=
            Real.log_pos (by linarith [(Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ (n + 1 : ℕ))])
          positivity)
        (fun n ↦ ?_) hshift
      have h4 : 4 ≤ 2 ^ ((n + 1) + 1) :=
        (by rfl : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
      obtain ⟨hu, hlog⟩ := two_pow_succ_add_le (m := n + 1) (c := 4) h4
      have hu' : ((2 ^ ((n + 1) + 1) : ℕ) : ℝ) + 4 ≤ 4 * (2 : ℝ) ^ (n + 1) := by simpa using hu
      have hlog' : Real.log (((2 ^ ((n + 1) + 1) : ℕ) : ℝ) + 4) ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
        simpa using hlog
      have hprod :
          (((2 ^ ((n + 1) + 1) : ℕ) : ℝ) + 4) * Real.log (((2 ^ ((n + 1) + 1) : ℕ) : ℝ) + 4) *
              Real.log (Real.log (((2 ^ ((n + 1) + 1) : ℕ) : ℝ) + 4)) ≤
            (4 * (2 : ℝ) ^ (n + 1)) * ((((n + 1 : ℕ) : ℝ) + 2) *
              Real.log (((n + 1 : ℕ) : ℝ) + 2)) := by
        rw [← mul_assoc (4 * (2 : ℝ) ^ (n + 1))]
        exact mul3_le_mul3 hu' hlog'
          (Real.log_le_log (lt_trans zero_lt_one (hlog_gt1 _)) hlog')
          (by positivity) (lt_trans zero_lt_one (hlog_gt1 _)).le (Real.log_pos (hlog_gt1 _)).le
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      calc
        (1 / 4 : ℝ) * (1 / ((((n + 1 : ℕ) : ℝ) + 2) * Real.log (((n + 1 : ℕ) : ℝ) + 2)))
          = (2 : ℝ) ^ (n + 1) *
              (1 / ((4 * (2 : ℝ) ^ (n + 1)) * ((((n + 1 : ℕ) : ℝ) + 2) *
                Real.log (((n + 1 : ℕ) : ℝ) + 2)))) := by field_simp
        _ ≤ (2 : ℝ) ^ (n + 1) *
              (1 / ((((2 ^ ((n + 1) + 1) : ℕ) : ℝ) + 4) *
                Real.log (((2 ^ ((n + 1) + 1) : ℕ) : ℝ) + 4) *
                Real.log (Real.log (((2 ^ ((n + 1) + 1) : ℕ) : ℝ) + 4)))) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (hpos_den _) hprod) hpow_pos.le
    exact (hscaled.mul_left 4).congr fun n ↦ by ring

/-- The reciprocal series `∑ 1 / iteratedLogBenchmark(k + 1)` diverges. -/
theorem not_summable_inv_iteratedLogBenchmark :
    ¬ Summable (fun k : ℕ ↦ 1 / iteratedLogBenchmark (k + 1)) := by
  refine not_summable_of_antitone_condense
    (fun k ↦ (one_div_pos.mpr (iteratedLogBenchmark_pos _)).le)
    (fun a b hab ↦ one_div_le_one_div_of_le (iteratedLogBenchmark_pos _)
      (monotone_iteratedLogBenchmark (by exact_mod_cast Nat.add_le_add_right hab 1)))
    fun hsum ↦ ?_
  apply not_summable_inv_mul_log_mul_loglog_add_four
  rw [← summable_nat_add_iff 10]
  have hshift := (summable_nat_add_iff 10).mpr hsum
  have hscaled : Summable (fun m : ℕ ↦
      (1 / 4 : ℝ) * (1 / ((((m + 10 : ℕ) : ℝ) + 4) * Real.log (((m + 10 : ℕ) : ℝ) + 4) *
        Real.log (Real.log (((m + 10 : ℕ) : ℝ) + 4))))) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by
        have h1 : 1 < Real.log (((m + 10 : ℕ) : ℝ) + 4) :=
          one_lt_log_four.trans_le (Real.log_le_log (by norm_num)
            (by linarith [(Nat.cast_nonneg (m + 10) : (0 : ℝ) ≤ (m + 10 : ℕ))]))
        have h2 : 0 < Real.log (Real.log (((m + 10 : ℕ) : ℝ) + 4)) := Real.log_pos h1
        positivity)
      (fun m ↦ ?_) hshift
    set m' : ℕ := m + 10
    set u : ℝ := ((2 ^ (m' + 1) : ℕ) : ℝ) + 1
    have hu_ge1 : 1 ≤ u := by
      have : (0 : ℝ) ≤ ((2 ^ (m' + 1) : ℕ) : ℝ) := by positivity
      linarith
    have h1025 : 1025 ≤ 2 ^ (m' + 1) :=
      (by norm_num : 1025 ≤ 2 ^ 11).trans (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨hu1024_le, hlog1025⟩ := two_pow_succ_add_le (m := m') (c := 1025) h1025
    have hu1024_eq : u + 1024 = ((2 ^ (m' + 1) : ℕ) : ℝ) + (1025 : ℕ) := by
      dsimp only [u]
      push_cast
      ring
    have hu_le : u ≤ 4 * (2 : ℝ) ^ m' := by
      have : u + 1024 ≤ 4 * (2 : ℝ) ^ m' := hu1024_eq ▸ hu1024_le
      linarith
    have hlog_u_le : ∀ c : ℝ, 0 ≤ c → c ≤ 1024 → Real.log (u + c) ≤ (m' : ℝ) + 4 := by
      intro c hc0 hc1024
      calc
        Real.log (u + c) ≤ Real.log (u + 1024) := Real.log_le_log (by linarith) (by linarith)
        _ ≤ (m' : ℝ) + 2 := hu1024_eq ▸ hlog1025
        _ ≤ (m' : ℝ) + 4 := by linarith
    obtain ⟨hp1, hp16, hp2, hp1024, hpll1024, hp3⟩ := iteratedLogBenchmark_factors_pos hu_ge1
    have hl1 : Real.log (u + 2) ≤ (m' : ℝ) + 4 := hlog_u_le 2 (by norm_num) (by norm_num)
    have hl2 : Real.log (Real.log (u + 16)) ≤ Real.log ((m' : ℝ) + 4) :=
      Real.log_le_log (by linarith) (hlog_u_le 16 (by norm_num) (by norm_num))
    have hl3 : Real.log (Real.log (Real.log (u + 1024))) ≤ Real.log (Real.log ((m' : ℝ) + 4)) :=
      Real.log_le_log (by linarith)
        (Real.log_le_log (by linarith) (hlog_u_le 1024 (by norm_num) (by norm_num)))
    have hprod :
        iteratedLogBenchmark (((2 ^ (m' + 1) : ℕ) : ℝ) + 1) ≤
          (4 * (2 : ℝ) ^ m') * (((m' : ℝ) + 4) * Real.log ((m' : ℝ) + 4) *
            Real.log (Real.log ((m' : ℝ) + 4))) := by
      rw [iteratedLogBenchmark_def]
      dsimp only
      rw [max_eq_left hu_ge1, ← mul_assoc (4 * (2 : ℝ) ^ m'), ← mul_assoc (4 * (2 : ℝ) ^ m')]
      exact mul4_le_mul4 hu_le hl1 hl2 hl3 (by linarith) hp1.le hp2.le hp3.le
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m' := by positivity
    calc
      (1 / 4 : ℝ) * (1 / (((m' : ℝ) + 4) * Real.log ((m' : ℝ) + 4) *
          Real.log (Real.log ((m' : ℝ) + 4))))
        = (2 : ℝ) ^ m' * (1 / ((4 * (2 : ℝ) ^ m') * (((m' : ℝ) + 4) *
            Real.log ((m' : ℝ) + 4) * Real.log (Real.log ((m' : ℝ) + 4))))) := by field_simp
      _ ≤ (2 : ℝ) ^ m' * (1 / iteratedLogBenchmark (((2 ^ (m' + 1) : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (iteratedLogBenchmark_pos _) hprod) hpow_pos.le
  exact (hscaled.mul_left 4).congr fun m ↦ by ring

/-- `iteratedLogBenchmark K` dominates `K · log K · log(log K)` as `K → ∞`. -/
theorem tendsto_iteratedLogBenchmark_div_klogk_loglogk :
    Tendsto
      (fun K : ℕ ↦ iteratedLogBenchmark K / ((K : ℝ) * Real.log K * Real.log (Real.log K)))
      atTop atTop := by
  have hlog3 :
      Tendsto (fun K : ℕ ↦ Real.log (Real.log (Real.log ((K : ℝ) + 1024)))) atTop atTop :=
    Real.tendsto_log_atTop.comp <| Real.tendsto_log_atTop.comp <|
      Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop (1024 : ℝ) tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hlog3
  filter_upwards [eventually_ge_atTop (16 : ℕ)] with K hK
  have hK_real : (16 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
  rw [iteratedLogBenchmark_def]
  dsimp only
  rw [max_eq_left hK_ge1]
  have hlogK_gt2 : (2 : ℝ) < Real.log K :=
    two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) hK_real)
  have hloglogK_pos : 0 < Real.log (Real.log K) := Real.log_pos (by linarith)
  have hdenom_pos : 0 < (K : ℝ) * Real.log K * Real.log (Real.log K) :=
    mul_pos (mul_pos (by linarith) (by linarith)) hloglogK_pos
  have hnum_ge :
      (K : ℝ) * Real.log K * Real.log (Real.log K) ≤
        (K : ℝ) * Real.log ((K : ℝ) + 2) * Real.log (Real.log ((K : ℝ) + 16)) :=
    mul3_le_mul3 le_rfl
      (Real.log_le_log (by linarith) (by linarith))
      (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith)))
      (by linarith) (by linarith) hloglogK_pos.le
  obtain ⟨_, _, _, _, _, h3⟩ := iteratedLogBenchmark_factors_pos hK_ge1
  rw [le_div_iff₀ hdenom_pos]
  exact (mul_le_mul_of_nonneg_left hnum_ge h3.le).trans_eq (mul_comm _ _)

/-- `iteratedLogBenchmark K` dominates `K · log K` as `K → ∞`. -/
theorem tendsto_iteratedLogBenchmark_div_klogk :
    Tendsto (fun K : ℕ ↦ iteratedLogBenchmark K / ((K : ℝ) * Real.log K)) atTop atTop :=
  tendsto_div_klogk_of_tendsto_div_klogk_loglogk
    tendsto_iteratedLogBenchmark_div_klogk_loglogk

/-- Any monotone divergent function `ψ` already satisfying `ψ(K) / (K log K) → ∞` is its own
super-`K log K` divergent majorant. -/
theorem exists_super_klogk_majorant_of_tendsto {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hdiv : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (htendsto : Tendsto (fun K : ℕ ↦ ψ K / ((K : ℝ) * Real.log K)) atTop atTop) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, 0 < x → ψ x ≤ φ x) ∧ (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop :=
  ⟨ψ, hmono, fun _ _ ↦ le_rfl, hpos, hdiv, htendsto⟩

/-- Any monotone divergent function `ψ` already satisfying `ψ(K) / (K log K log log K) → ∞`
is its own super-`K log K log log K` divergent majorant. -/
theorem exists_super_klogk_loglogk_majorant_of_tendsto {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < ψ x) (hdiv : ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)))
    (htendsto :
      Tendsto (fun K : ℕ ↦ ψ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) atTop atTop) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, 0 < x → ψ x ≤ φ x) ∧ (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) atTop atTop :=
  ⟨ψ, hmono, fun _ _ ↦ le_rfl, hpos, hdiv, htendsto⟩

/-- If `ψ : ℝ → ℝ` is monotone and eventually bounded above by a positive constant multiple of
`iteratedLogBenchmark`, then `ψ` admits a positive monotone majorant `φ` on `(0, ∞)` with
divergent reciprocal series and `φ(K) / (K log K log log K) → ∞`. -/
theorem exists_super_klogk_loglogk_majorant_of_eventually_le {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hbound : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ψ x ≤ C * iteratedLogBenchmark x) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, 0 < x → ψ x ≤ φ x) ∧ (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) atTop atTop := by
  obtain ⟨C, _hC_pos, hC⟩ := hbound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hC
  set X₁ : ℝ := max X₀ 1
  set b₀ : ℝ := iteratedLogBenchmark 0
  have hb₀_pos : 0 < b₀ := iteratedLogBenchmark_pos 0
  set M : ℝ := max C (max 1 ((|ψ X₁| + 1) / b₀))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one
    ((le_max_left 1 _).trans (le_max_right C _))
  refine ⟨fun x ↦ M * iteratedLogBenchmark x,
    fun x y hxy ↦ mul_le_mul_of_nonneg_left (monotone_iteratedLogBenchmark hxy) hM_pos.le,
    ?_, fun x _ ↦ mul_pos hM_pos (iteratedLogBenchmark_pos x), ?_, ?_⟩
  · intro x hx
    rcases le_or_gt x X₁ with hxX | hxX
    · have hψ_le : ψ x ≤ |ψ X₁| + 1 := (hmono hxX).trans ((le_abs_self _).trans (by linarith))
      have hb₀_le : b₀ ≤ iteratedLogBenchmark x := monotone_iteratedLogBenchmark hx.le
      have hM_div : (|ψ X₁| + 1) / b₀ ≤ M := (le_max_right 1 _).trans (le_max_right C _)
      calc
        ψ x ≤ |ψ X₁| + 1 := hψ_le
        _ = ((|ψ X₁| + 1) / b₀) * b₀ := (div_mul_cancel₀ _ hb₀_pos.ne').symm
        _ ≤ M * iteratedLogBenchmark x := mul_le_mul hM_div hb₀_le hb₀_pos.le hM_pos.le
    · exact (hX₀ x ((le_max_left X₀ 1).trans hxX.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_left C _) (iteratedLogBenchmark_pos x).le)
  · simpa only [one_mul] using not_summable_inv_comp_mul_of_monotone
      monotone_iteratedLogBenchmark (fun x _ ↦ iteratedLogBenchmark_pos x)
      not_summable_inv_iteratedLogBenchmark hM_pos zero_lt_one
  · simpa only [one_mul] using tendsto_comp_mul_div_klogk_loglogk
      monotone_iteratedLogBenchmark tendsto_iteratedLogBenchmark_div_klogk_loglogk
      hM_pos zero_lt_one

/-- If `ψ : ℝ → ℝ` is monotone and eventually bounded above by a positive constant multiple of
`iteratedLogBenchmark`, then `ψ` admits a positive monotone majorant `φ` on `(0, ∞)` with
divergent reciprocal series and `φ(K) / (K log K) → ∞`. -/
theorem exists_super_klogk_majorant_of_eventually_le {ψ : ℝ → ℝ} (hmono : Monotone ψ)
    (hbound : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ψ x ≤ C * iteratedLogBenchmark x) :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, 0 < x → ψ x ≤ φ x) ∧ (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ :=
    exists_super_klogk_loglogk_majorant_of_eventually_le hmono hbound
  exact ⟨φ, h1, h2, h3, h4, tendsto_div_klogk_of_tendsto_div_klogk_loglogk h5⟩

/-- The linear scale `ψ(x) = x` admits a positive monotone majorant `φ` on `(0, ∞)` with
divergent reciprocal series and `φ(K) / (K log K log log K) → ∞`. -/
theorem exists_super_klogk_loglogk_majorant_id :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, 0 < x → x ≤ φ x) ∧ (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) atTop atTop := by
  refine exists_super_klogk_loglogk_majorant_of_eventually_le monotone_id
    ⟨1 / iteratedLogBenchmark 1, one_div_pos.mpr (iteratedLogBenchmark_pos 1), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h1_pos : 0 < iteratedLogBenchmark 1 := iteratedLogBenchmark_pos 1
  have hprod : x * iteratedLogBenchmark 1 ≤ iteratedLogBenchmark x := by
    rw [iteratedLogBenchmark_def 1, iteratedLogBenchmark_def x]
    dsimp only
    rw [max_self, max_eq_left hx, one_mul]
    obtain ⟨hp1, _, hp2, h5, hll, hp3⟩ := iteratedLogBenchmark_factors_pos (le_refl (1 : ℝ))
    have hc :
        Real.log (1 + 2) * Real.log (Real.log (1 + 16)) *
            Real.log (Real.log (Real.log (1 + 1024))) ≤
          Real.log (x + 2) * Real.log (Real.log (x + 16)) *
            Real.log (Real.log (Real.log (x + 1024))) :=
      mul3_le_mul3
        (Real.log_le_log (by norm_num) (by linarith))
        (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith)))
        (Real.log_le_log (by linarith)
          (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by linarith))))
        hp1.le hp2.le hp3.le
    exact (mul_le_mul_of_nonneg_left hc (by linarith)).trans_eq (by ring)
  calc
    x = (1 / iteratedLogBenchmark 1) * (x * iteratedLogBenchmark 1) := by field_simp
    _ ≤ (1 / iteratedLogBenchmark 1) * iteratedLogBenchmark x :=
      mul_le_mul_of_nonneg_left hprod (by positivity)

/-- The linear scale `ψ(x) = x` admits a positive monotone majorant `φ` on `(0, ∞)` with
divergent reciprocal series and `φ(K) / (K log K) → ∞`. -/
theorem exists_super_klogk_majorant_id :
    ∃ φ : ℝ → ℝ, Monotone φ ∧ (∀ x, 0 < x → x ≤ φ x) ∧ (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_super_klogk_loglogk_majorant_id
  exact ⟨φ, h1, h2, h3, h4, tendsto_div_klogk_of_tendsto_div_klogk_loglogk h5⟩

/-- The reciprocal series of `x · log(x + 1) · log(log(x + 10))` at `x = k + 1` diverges. -/
theorem not_summable_inv_mul_log_add_one_mul_loglog :
    ¬ Summable (fun k : ℕ ↦
      1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1 + 1) *
        Real.log (Real.log ((k : ℝ) + 1 + 10)))) := by
  intro hsum
  apply not_summable_inv_mul_log_mul_loglog_add_four
  rw [← summable_nat_add_iff 7]
  refine Summable.of_nonneg_of_le (fun k ↦ by
      have h1 : 1 < Real.log (((k + 7 : ℕ) : ℝ) + 4) :=
        one_lt_log_four.trans_le (Real.log_le_log (by norm_num)
          (by linarith [(Nat.cast_nonneg (k + 7) : (0 : ℝ) ≤ (k + 7 : ℕ))]))
      have h2 : 0 < Real.log (Real.log (((k + 7 : ℕ) : ℝ) + 4)) := Real.log_pos h1
      positivity)
    (fun k ↦ ?_) hsum
  have hk11 : ((k + 7 : ℕ) : ℝ) + 4 = (k : ℝ) + 11 := by push_cast; ring
  rw [hk11]
  have hlog2 : 0 < Real.log ((k : ℝ) + 1 + 1) :=
    Real.log_pos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hlog10_gt1 : 1 < Real.log ((k : ℝ) + 1 + 10) :=
    one_lt_log_four.trans (Real.log_lt_log (by norm_num)
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  have hpos :
      0 < ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1 + 1) *
        Real.log (Real.log ((k : ℝ) + 1 + 10)) :=
    mul_pos (mul_pos (by positivity) hlog2) (Real.log_pos hlog10_gt1)
  exact one_div_le_one_div_of_le hpos <|
    mul3_le_mul3 (by linarith) (Real.log_le_log (by positivity) (by linarith))
      (le_of_eq (by ring_nf)) (by positivity) hlog2.le (Real.log_pos hlog10_gt1).le

/-- The reciprocal series of `x · log x · log(log(x + 10))` at `x = k + 1` diverges. -/
theorem not_summable_inv_mul_log_mul_loglog :
    ¬ Summable (fun k : ℕ ↦
      1 / (((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) *
        Real.log (Real.log ((k : ℝ) + 1 + 10)))) := by
  intro hsum
  apply not_summable_inv_mul_log_add_one_mul_loglog
  rw [← summable_nat_add_iff 1]
  have hshift := (summable_nat_add_iff 1).mpr hsum
  refine Summable.of_nonneg_of_le (fun k ↦ by
      have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : 1 < Real.log (((k + 1 : ℕ) : ℝ) + 1 + 10) :=
        one_lt_log_four.trans (Real.log_lt_log (by norm_num) (by linarith))
      have h2 : 0 < Real.log (Real.log (((k + 1 : ℕ) : ℝ) + 1 + 10)) := Real.log_pos h1
      have h3 : 0 < Real.log (((k + 1 : ℕ) : ℝ) + 1 + 1) := Real.log_pos (by linarith)
      positivity)
    (fun k ↦ ?_) hshift
  set x : ℝ := ((k + 1 : ℕ) : ℝ) + 1
  have hx_gt1 : 1 < x := by
    dsimp only [x]
    push_cast
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hlog10_gt1 : 1 < Real.log (x + 10) :=
    one_lt_log_four.trans (Real.log_lt_log (by norm_num) (by linarith))
  have hpos : 0 < x * Real.log x * Real.log (Real.log (x + 10)) :=
    mul_pos (mul_pos (by linarith) (Real.log_pos hx_gt1)) (Real.log_pos hlog10_gt1)
  exact one_div_le_one_div_of_le hpos <|
    mul3_le_mul3 le_rfl (Real.log_le_log (by linarith) (by linarith)) le_rfl
      (by linarith) (Real.log_pos hx_gt1).le (Real.log_pos hlog10_gt1).le

/-- The benchmark scale `ψ(x) = x · log(x + 1) · log(log(x + 10))` admits a positive monotone
majorant `φ` on `(0, ∞)` with divergent reciprocal series and
`φ(K) / (K log K log log K) → ∞`. -/
theorem exists_super_klogk_loglogk_majorant_mul_log_add_one_mul_loglog :
    ∃ φ : ℝ → ℝ, Monotone φ ∧
      (∀ x, 0 < x → x * Real.log (x + 1) * Real.log (Real.log (x + 10)) ≤ φ x) ∧
      (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) atTop atTop := by
  let ψ₀ : ℝ → ℝ := fun x ↦
    let u := max x 0
    u * Real.log (u + 1) * Real.log (Real.log (u + 10))
  have hmono : Monotone ψ₀ := by
    intro x y hxy
    dsimp only [ψ₀]
    set u := max x 0
    set v := max y 0
    have huv : u ≤ v := max_le_max_right 0 hxy
    have hu : 0 ≤ u := le_max_right x 0
    have hl10_gt1 : 1 < Real.log (u + 10) :=
      one_lt_log_four.trans (Real.log_lt_log (by norm_num) (by linarith))
    exact mul3_le_mul3 huv (Real.log_le_log (by linarith) (by linarith))
      (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith)))
      hu (Real.log_nonneg (by linarith)) (Real.log_pos hl10_gt1).le
  have hbound : ∃ C > 0, ∀ᶠ x : ℝ in atTop, ψ₀ x ≤ C * iteratedLogBenchmark x := by
    obtain ⟨_, _, _, h1025_5, h1025_ll, hc₃_pos⟩ :=
      iteratedLogBenchmark_factors_pos (le_refl (1 : ℝ))
    set c₃ : ℝ := Real.log (Real.log (Real.log (1 + 1024)))
    refine ⟨1 / c₃, one_div_pos.mpr hc₃_pos, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    dsimp only [ψ₀]
    rw [max_eq_left (by linarith : (0 : ℝ) ≤ x), iteratedLogBenchmark_def x]
    dsimp only
    rw [max_eq_left hx]
    have hl10_gt1 : 1 < Real.log (x + 10) :=
      one_lt_log_four.trans (Real.log_lt_log (by norm_num) (by linarith))
    have hprod :
        x * Real.log (x + 1) * Real.log (Real.log (x + 10)) * c₃ ≤
          x * Real.log (x + 2) * Real.log (Real.log (x + 16)) *
            Real.log (Real.log (Real.log (x + 1024))) :=
      mul4_le_mul4 le_rfl (Real.log_le_log (by linarith) (by linarith))
        (Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith)))
        (Real.log_le_log (by linarith)
          (Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) (by linarith))))
        (by linarith) (Real.log_nonneg (by linarith)) (Real.log_pos hl10_gt1).le hc₃_pos.le
    calc
      x * Real.log (x + 1) * Real.log (Real.log (x + 10))
        = (1 / c₃) * (x * Real.log (x + 1) * Real.log (Real.log (x + 10)) * c₃) := by field_simp
      _ ≤ (1 / c₃) * (x * Real.log (x + 2) * Real.log (Real.log (x + 16)) *
            Real.log (Real.log (Real.log (x + 1024)))) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
  obtain ⟨φ, hφ_mono, hφ_le, hφ_pos, hφ_div, hφ_tendsto⟩ :=
    exists_super_klogk_loglogk_majorant_of_eventually_le hmono hbound
  refine ⟨φ, hφ_mono, fun x hx ↦ ?_, hφ_pos, hφ_div, hφ_tendsto⟩
  have hψ₀_eq : ψ₀ x = x * Real.log (x + 1) * Real.log (Real.log (x + 10)) := by
    dsimp only [ψ₀]
    rw [max_eq_left hx.le]
  exact hψ₀_eq ▸ hφ_le x hx

/-- The benchmark scale `ψ(x) = x · log(x + 1) · log(log(x + 10))` admits a positive monotone
majorant `φ` on `(0, ∞)` with divergent reciprocal series and `φ(K) / (K log K) → ∞`. -/
theorem exists_super_klogk_majorant_mul_log_add_one_mul_loglog :
    ∃ φ : ℝ → ℝ, Monotone φ ∧
      (∀ x, 0 < x → x * Real.log (x + 1) * Real.log (Real.log (x + 10)) ≤ φ x) ∧
      (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ :=
    exists_super_klogk_loglogk_majorant_mul_log_add_one_mul_loglog
  exact ⟨φ, h1, h2, h3, h4, tendsto_div_klogk_of_tendsto_div_klogk_loglogk h5⟩

/-- The scale `ψ(x) = x · log x · log(log(x + 10))` admits a positive monotone majorant `φ` on
`(0, ∞)` with divergent reciprocal series and `φ(K) / (K log K log log K) → ∞`. -/
theorem exists_super_klogk_loglogk_majorant_mul_log_mul_loglog :
    ∃ φ : ℝ → ℝ, Monotone φ ∧
      (∀ x, 0 < x → x * Real.log x * Real.log (Real.log (x + 10)) ≤ φ x) ∧
      (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) atTop atTop := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ :=
    exists_super_klogk_loglogk_majorant_mul_log_add_one_mul_loglog
  refine ⟨φ, h1, fun x hx ↦ ?_, h3, h4, h5⟩
  have hlog10_gt1 : 1 < Real.log (x + 10) :=
    one_lt_log_four.trans (Real.log_lt_log (by norm_num) (by linarith))
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) hx.le)
    (Real.log_pos hlog10_gt1).le).trans (h2 x hx)

/-- The scale `ψ(x) = x · log x · log(log(x + 10))` admits a positive monotone majorant `φ` on
`(0, ∞)` with divergent reciprocal series and `φ(K) / (K log K) → ∞`. -/
theorem exists_super_klogk_majorant_mul_log_mul_loglog :
    ∃ φ : ℝ → ℝ, Monotone φ ∧
      (∀ x, 0 < x → x * Real.log x * Real.log (Real.log (x + 10)) ≤ φ x) ∧
      (∀ x, 0 < x → 0 < φ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / φ (k + 1)) ∧
      Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop := by
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ :=
    exists_super_klogk_loglogk_majorant_mul_log_mul_loglog
  exact ⟨φ, h1, h2, h3, h4, tendsto_div_klogk_of_tendsto_div_klogk_loglogk h5⟩

/-! ### Section 3: Counterexamples to unrestricted WLOG growth reduction -/

private def expTower : ℕ → ℕ
  | 0 => 16
  | m + 1 => 2 ^ expTower m

private lemma sq_le_two_pow_of_ge_four {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  refine Nat.le_induction (by norm_num) (fun k hk ih ↦ ?_) n hn
  have hlin : 2 * k + 1 ≤ k * k := by nlinarith
  calc
    (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
    _ ≤ k * k + k * k := Nat.add_le_add_left hlin _
    _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih ih
    _ = 2 ^ (k + 1) := by ring

private lemma expTower_ge_sixteen (m : ℕ) : 16 ≤ expTower m := by
  cases m with
  | zero => exact le_rfl
  | succ m =>
    have ih := expTower_ge_sixteen m
    exact (by norm_num : 16 = 2 ^ 4).trans_le (Nat.pow_le_pow_right (by omega) (by omega))

private lemma expTower_strictMono : StrictMono expTower :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_two_pow_self

private lemma expTower_sq_le_succ (m : ℕ) : expTower m * expTower m ≤ expTower (m + 1) :=
  sq_le_two_pow_of_ge_four (by linarith [expTower_ge_sixteen m])

private lemma two_pow_succ_le_expTower (m : ℕ) : 2 ^ (m + 1) ≤ expTower m := by
  induction m with
  | zero => norm_num [expTower]
  | succ m ih =>
    have hm : m + 2 ≤ 2 ^ (m + 1) := Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact (Nat.pow_le_pow_right (by omega) hm).trans (Nat.pow_le_pow_right (by omega) ih)

private lemma exists_lt_expTower_succ (x : ℝ) : ∃ m : ℕ, x < (expTower (m + 1) : ℝ) := by
  refine ⟨⌊max x 0⌋₊, ?_⟩
  have h1 : x ≤ max x 0 := le_max_left x 0
  have h2 : max x 0 < (⌊max x 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h3 : ((⌊max x 0⌋₊ : ℝ) + 1) ≤ (expTower (⌊max x 0⌋₊ + 1) : ℝ) := by
    exact_mod_cast expTower_strictMono.id_le (⌊max x 0⌋₊ + 1)
  linarith

private noncomputable def towerStepIndex (x : ℝ) : ℕ := by
  classical exact Nat.find (exists_lt_expTower_succ x)

private noncomputable def towerStepFn (x : ℝ) : ℝ :=
  (expTower (towerStepIndex x + 1) : ℝ)

private lemma monotone_towerStepFn : Monotone towerStepFn := by
  intro x y hxy
  dsimp only [towerStepFn]
  suffices hidx : towerStepIndex x ≤ towerStepIndex y by
    exact_mod_cast expTower_strictMono.monotone (Nat.add_le_add_right hidx 1)
  classical
  dsimp only [towerStepIndex]
  exact Nat.find_min' (exists_lt_expTower_succ x)
    (hxy.trans_lt (Nat.find_spec (exists_lt_expTower_succ y)))

private lemma towerStepFn_pos (x : ℝ) : 0 < towerStepFn x := by
  dsimp only [towerStepFn]
  have h := expTower_ge_sixteen (towerStepIndex x + 1)
  exact_mod_cast (by omega : 0 < expTower (towerStepIndex x + 1))

private lemma towerStepFn_eq_of_mem_Ico {m : ℕ} {x : ℝ}
    (hx_lo : (expTower m : ℝ) ≤ x) (hx_hi : x < (expTower (m + 1) : ℝ)) :
    towerStepFn x = (expTower (m + 1) : ℝ) := by
  suffices h : towerStepIndex x = m by simp [towerStepFn, h]
  classical
  dsimp only [towerStepIndex]
  apply le_antisymm
  · exact Nat.find_min' (exists_lt_expTower_succ x) hx_hi
  · by_contra hlt
    push Not at hlt
    have hspec : x < (expTower (Nat.find (exists_lt_expTower_succ x) + 1) : ℝ) :=
      Nat.find_spec (exists_lt_expTower_succ x)
    have hle : (expTower (Nat.find (exists_lt_expTower_succ x) + 1) : ℝ) ≤ (expTower m : ℝ) := by
      exact_mod_cast expTower_strictMono.monotone (Nat.succ_le_of_lt hlt)
    linarith

private lemma not_summable_inv_towerStepFn :
    ¬ Summable (fun k : ℕ ↦ 1 / towerStepFn (k + 1)) := by
  intro hsum
  have hnonneg : ∀ k : ℕ, 0 ≤ 1 / towerStepFn ((k : ℝ) + 1) := fun k ↦
    (one_div_pos.mpr (towerStepFn_pos _)).le
  have hblock : ∀ m : ℕ,
      (1 / 2 : ℝ) ≤
        ∑ k ∈ Ico (expTower m - 1) (expTower (m + 1) - 1),
          (1 / towerStepFn ((k : ℝ) + 1)) := by
    intro m
    have hm16 := expTower_ge_sixteen m
    have hm1_16 := expTower_ge_sixteen (m + 1)
    have hconst : ∀ k ∈ Ico (expTower m - 1) (expTower (m + 1) - 1),
        1 / towerStepFn ((k : ℝ) + 1) = 1 / (expTower (m + 1) : ℝ) := by
      intro k hk
      rw [mem_Ico] at hk
      rw [towerStepFn_eq_of_mem_Ico (by exact_mod_cast (by omega : expTower m ≤ k + 1))
        (by exact_mod_cast (by omega : k + 1 < expTower (m + 1)))]
    rw [sum_congr rfl hconst, sum_const, Nat.card_Ico, nsmul_eq_mul,
      show (expTower (m + 1) - 1) - (expTower m - 1) = expTower (m + 1) - expTower m by omega]
    have h2Tm : 2 * expTower m ≤ expTower (m + 1) := by nlinarith [expTower_sq_le_succ m]
    have hdiff_real : (expTower (m + 1) : ℝ) ≤ 2 * ((expTower (m + 1) - expTower m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : expTower (m + 1) ≤ 2 * (expTower (m + 1) - expTower m))
    have hTpos : (0 : ℝ) < (expTower (m + 1) : ℝ) := by
      exact_mod_cast (by omega : 0 < expTower (m + 1))
    rw [mul_one_div, le_div_iff₀ hTpos]
    linarith
  have hsum_ge : ∀ M : ℕ,
      (M : ℝ) * (1 / 2) ≤
        ∑ k ∈ Ico (expTower 0 - 1) (expTower M - 1), (1 / towerStepFn ((k : ℝ) + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [← sum_Ico_consecutive _
        (Nat.sub_le_sub_right (expTower_strictMono.monotone (Nat.zero_le M)) 1)
        (Nat.sub_le_sub_right (expTower_strictMono (Nat.lt_succ_self M)).le 1),
        Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hblock M)
  set S : ℝ := ∑' k : ℕ, (1 / towerStepFn ((k : ℝ) + 1))
  set M : ℕ := ⌈2 * max S 0⌉₊ + 1
  have hM_gt : S < (M : ℝ) * (1 / 2) := by
    have h1 : 2 * max S 0 ≤ (⌈2 * max S 0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : S ≤ max S 0 := le_max_left S 0
    push_cast [M]
    linarith
  have hM_le : (M : ℝ) * (1 / 2) ≤ S := (hsum_ge M).trans <|
    (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ mem_range.mpr (mem_Ico.mp hk).2)
      fun k _ _ ↦ hnonneg k).trans (hsum.sum_le_tsum _ fun k _ ↦ hnonneg k)
  linarith

private lemma sum_Ico_sub_telescope {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (f (n + 1) - f n) = f b - f a := by
  refine Nat.le_induction (by simp) (fun k hk ih ↦ ?_) b hab
  rw [sum_Ico_succ_top hk, ih]
  ring

private lemma sum_Ico_inv_le_two_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (1 / (n : ℝ)) ≤ 2 * Real.log ((b : ℝ) / (a : ℝ)) := by
  have hterm : ∀ n ∈ Ico a b,
      1 / (n : ℝ) ≤ 2 * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
    intro n hn
    have hn1 : 1 ≤ n := ha.trans (mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep1 : 1 / (n : ℝ) ≤ 2 * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div, div_le_div_iff₀ hn_pos hn1_pos]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    rw [Real.log_div hn_pos.ne' hn1_pos.ne'] at hlog
    have hsub : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by field_simp; ring
    rw [Nat.cast_succ]
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := ha_pos.trans_le (by exact_mod_cast hab)
  calc
    ∑ n ∈ Ico a b, (1 / (n : ℝ))
      ≤ ∑ n ∈ Ico a b, 2 * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := sum_le_sum hterm
    _ = 2 * (Real.log (b : ℝ) - Real.log (a : ℝ)) := by
        rw [← mul_sum, sum_Ico_sub_telescope (f := fun n ↦ Real.log (n : ℝ)) hab]
    _ = 2 * Real.log ((b : ℝ) / (a : ℝ)) := by rw [Real.log_div hb_pos.ne' ha_pos.ne']

private lemma summable_log_expTower_div_expTower :
    Summable (fun m : ℕ ↦ Real.log (expTower m : ℝ) / (expTower m : ℝ)) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun m ↦ by
      have hm16 := expTower_ge_sixteen (m + 1)
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ expTower (m + 1))))
        (by positivity))
    (fun m ↦ ?_) (summable_geometric_two.comp_injective (add_left_injective 1))
  have hm16 := expTower_ge_sixteen m
  have hTm_pos : (0 : ℝ) < (expTower m : ℝ) := by exact_mod_cast (by omega : 0 < expTower m)
  have hlog : Real.log (expTower (m + 1) : ℝ) ≤ (expTower m : ℝ) := by
    change Real.log ((2 ^ expTower m : ℕ) : ℝ) ≤ (expTower m : ℝ)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_of_le_one_right hTm_pos.le log_two_lt_one.le
  have hsq : (expTower m : ℝ) ^ (2 : ℕ) ≤ (expTower (m + 1) : ℝ) := by
    have hcast : ((expTower m * expTower m : ℕ) : ℝ) ≤ (expTower (m + 1) : ℝ) := by
      exact_mod_cast expTower_sq_le_succ m
    rwa [Nat.cast_mul, ← sq] at hcast
  calc
    Real.log (expTower (m + 1) : ℝ) / (expTower (m + 1) : ℝ)
      ≤ (expTower m : ℝ) / (expTower m : ℝ) ^ (2 : ℕ) :=
        div_le_div₀ hTm_pos.le hlog (by positivity) hsq
    _ = 1 / (expTower m : ℝ) := by field_simp
    _ ≤ 1 / (2 : ℝ) ^ (m + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast two_pow_succ_le_expTower m)
    _ = ((1 : ℝ) / 2) ^ (m + 1) := by rw [one_div_pow]

private lemma sum_Ico_expTower_inv_majorant_le {φ : ℝ → ℝ}
    (hψφ : ∀ x, 0 < x → towerStepFn x ≤ φ x) {K₀ m : ℕ}
    (hK₀ : ∀ n : ℕ, K₀ ≤ n → 1 ≤ φ n / ((n : ℝ) * Real.log n)) (hm : K₀ ≤ m) :
    ∑ n ∈ Ico (expTower m) (expTower (m + 1)), (1 / φ (n : ℝ)) ≤
      10 * (Real.log (expTower m : ℝ) / (expTower m : ℝ)) := by
  set T₀ : ℕ := expTower m
  set T₁ : ℕ := expTower (m + 1)
  set S : ℕ := T₁ / T₀
  have hT₀_ge16 : 16 ≤ T₀ := expTower_ge_sixteen m
  have hT₁_ge16 : 16 ≤ T₁ := expTower_ge_sixteen (m + 1)
  have hT₀_sq : T₀ * T₀ ≤ T₁ := expTower_sq_le_succ m
  have hT₀_le_S : T₀ ≤ S := (Nat.le_div_iff_mul_le (by omega)).mpr hT₀_sq
  have hS1_le_T₁ : S + 1 ≤ T₁ :=
    Nat.succ_le_of_lt (Nat.div_lt_self (by omega : 0 < T₁) (by omega : 1 < T₀))
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) := by exact_mod_cast (by omega : 0 < T₀)
  have hT₁_pos : (0 : ℝ) < (T₁ : ℝ) := by exact_mod_cast (by omega : 0 < T₁)
  have hK₀_le_T₀ : K₀ ≤ T₀ :=
    (expTower_strictMono.id_le K₀).trans (expTower_strictMono.monotone hm)
  rw [← sum_Ico_consecutive (fun n : ℕ ↦ 1 / φ (n : ℝ))
    (hT₀_le_S.trans (Nat.le_succ S)) hS1_le_T₁]
  have hpiece1 : ∑ n ∈ Ico T₀ (S + 1), (1 / φ (n : ℝ)) ≤ 2 / (T₀ : ℝ) := by
    have hterm1 : ∀ n ∈ Ico T₀ (S + 1), 1 / φ (n : ℝ) ≤ 1 / (T₁ : ℝ) := by
      intro n hn
      rw [mem_Ico] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hψn : towerStepFn (n : ℝ) = (T₁ : ℝ) :=
        towerStepFn_eq_of_mem_Ico (by exact_mod_cast hn.1)
          (by exact_mod_cast hn.2.trans_le hS1_le_T₁)
      exact one_div_le_one_div_of_le hT₁_pos (hψn ▸ hψφ (n : ℝ) hn_pos)
    have hcard_le : ((S + 1 - T₀ : ℕ) : ℝ) ≤ 2 * ((T₁ : ℝ) / (T₀ : ℝ)) := calc
      ((S + 1 - T₀ : ℕ) : ℝ) ≤ 2 * (S : ℝ) := by exact_mod_cast (by omega : S + 1 - T₀ ≤ 2 * S)
      _ ≤ 2 * ((T₁ : ℝ) / (T₀ : ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le zero_le_two
    have hT₁_ne : (T₁ : ℝ) ≠ 0 := hT₁_pos.ne'
    calc
      ∑ n ∈ Ico T₀ (S + 1), (1 / φ (n : ℝ))
        ≤ ∑ _n ∈ Ico T₀ (S + 1), (1 / (T₁ : ℝ)) := sum_le_sum hterm1
      _ = ((S + 1 - T₀ : ℕ) : ℝ) * (1 / (T₁ : ℝ)) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (2 * ((T₁ : ℝ) / (T₀ : ℝ))) * (1 / (T₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 2 / (T₀ : ℝ) := by field_simp
  have hT₁_lt_mul : T₁ < T₀ * (S + 1) := by
    dsimp only [S]
    have hmod : T₁ % T₀ < T₀ := Nat.mod_lt T₁ (by omega)
    have hdiv := Nat.div_add_mod T₁ T₀
    nlinarith
  have hpiece2 :
      ∑ n ∈ Ico (S + 1) T₁, (1 / φ (n : ℝ)) ≤ 8 * (Real.log (T₀ : ℝ) / (T₀ : ℝ)) := by
    have hterm2 : ∀ n ∈ Ico (S + 1) T₁, 1 / φ (n : ℝ) ≤ (4 / (T₀ : ℝ)) * (1 / (n : ℝ)) := by
      intro n hn
      rw [mem_Ico] at hn
      have hn_ge_K₀ : K₀ ≤ n := hK₀_le_T₀.trans (hT₀_le_S.trans (by omega))
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlogn_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hφn_ge : (n : ℝ) * Real.log (n : ℝ) ≤ φ (n : ℝ) := by
        have := (le_div_iff₀ (mul_pos hn_pos hlogn_pos)).mp (hK₀ n hn_ge_K₀)
        linarith
      have hT₁_le_nsq : T₁ ≤ n * n :=
        hT₁_lt_mul.le.trans
          ((Nat.mul_le_mul_right (S + 1) (by omega)).trans (Nat.mul_le_mul hn.1 hn.1))
      have hlog_nsq : (T₀ : ℝ) / 4 ≤ Real.log (n : ℝ) := by
        have hcast : ((2 ^ T₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
          have : (T₁ : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hT₁_le_nsq
          simpa [T₁, expTower, sq] using this
        have hlog_le := Real.log_le_log (by positivity) hcast
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow, Nat.cast_two] at hlog_le
        have hhalf : (T₀ : ℝ) * (1 / 2) ≤ (T₀ : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left half_lt_log_two.le hT₀_pos.le
        linarith
      have hprod_ge : (n : ℝ) * ((T₀ : ℝ) / 4) ≤ φ (n : ℝ) :=
        (mul_le_mul_of_nonneg_left hlog_nsq hn_pos.le).trans hφn_ge
      calc
        1 / φ (n : ℝ) ≤ 1 / ((n : ℝ) * ((T₀ : ℝ) / 4)) :=
            one_div_le_one_div_of_le (by positivity) hprod_ge
        _ = (4 / (T₀ : ℝ)) * (1 / (n : ℝ)) := by field_simp
    have hdiv_le : ((T₁ : ℝ) / ((S + 1 : ℕ) : ℝ)) ≤ (T₀ : ℝ) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < ((S + 1 : ℕ) : ℝ))).mpr
        (by exact_mod_cast hT₁_lt_mul.le)
    have hlog_div : Real.log ((T₁ : ℝ) / ((S + 1 : ℕ) : ℝ)) ≤ Real.log (T₀ : ℝ) :=
      Real.log_le_log (div_pos hT₁_pos (by positivity)) hdiv_le
    calc
      ∑ n ∈ Ico (S + 1) T₁, (1 / φ (n : ℝ))
        ≤ ∑ n ∈ Ico (S + 1) T₁, (4 / (T₀ : ℝ)) * (1 / (n : ℝ)) := sum_le_sum hterm2
      _ = (4 / (T₀ : ℝ)) * ∑ n ∈ Ico (S + 1) T₁, (1 / (n : ℝ)) := by rw [← mul_sum]
      _ ≤ (4 / (T₀ : ℝ)) * (2 * Real.log ((T₁ : ℝ) / ((S + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_Ico_inv_le_two_log_div (by omega) hS1_le_T₁)
            (by positivity)
      _ ≤ (4 / (T₀ : ℝ)) * (2 * Real.log (T₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_div zero_le_two) (by positivity)
      _ = 8 * (Real.log (T₀ : ℝ) / (T₀ : ℝ)) := by ring
  have hlogT₀_ge1 : (1 : ℝ) ≤ Real.log (T₀ : ℝ) := by
    have hT₀_16_real : (16 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hT₀_ge16
    linarith [two_lt_log_sixteen.trans_le (Real.log_le_log (by norm_num) hT₀_16_real)]
  have h2_le : 2 / (T₀ : ℝ) ≤ 2 * (Real.log (T₀ : ℝ) / (T₀ : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hT₀_pos.le
  linarith

/-- Disproof of the unrestricted WLOG growth-reduction step for `K · log K`: there exists a
strictly positive monotone function `ψ : ℝ → ℝ` with `∑ 1 / ψ(k + 1) = ∞` such that every
monotone majorant `φ ≥ ψ` on `(0, ∞)` satisfying `φ(K) / (K · log K) → ∞` has convergent
reciprocal series `∑ 1 / φ(k + 1) < ∞`. -/
theorem not_wlog_super_klogk_majorant :
    ∃ ψ : ℝ → ℝ, Monotone ψ ∧ (∀ x, 0 < ψ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) ∧
      ∀ φ : ℝ → ℝ, Monotone φ → (∀ x, 0 < x → ψ x ≤ φ x) →
        Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K)) atTop atTop →
        Summable (fun k : ℕ ↦ 1 / φ (k + 1)) := by
  refine ⟨towerStepFn, monotone_towerStepFn, towerStepFn_pos, not_summable_inv_towerStepFn, ?_⟩
  intro φ _hφ_mono hψφ hφ_tendsto
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hφ_tendsto.eventually_ge_atTop 1)
  set u : ℕ → ℝ := fun n ↦ 1 / φ (n : ℝ)
  have hu_eq : (fun k : ℕ ↦ 1 / φ ((k : ℝ) + 1)) = (fun k : ℕ ↦ u (k + 1)) := by
    ext k
    simp [u, Nat.cast_add, Nat.cast_one]
  rw [hu_eq, summable_nat_add_iff 1, ← summable_nat_add_iff (expTower K₀)]
  have hu_shift_nonneg : ∀ j : ℕ, 0 ≤ u (j + expTower K₀) := by
    intro j
    have hpos_arg : (0 : ℝ) < ((j + expTower K₀ : ℕ) : ℝ) := by
      have := expTower_ge_sixteen K₀
      exact_mod_cast (by omega : 0 < j + expTower K₀)
    exact (one_div_pos.mpr ((towerStepFn_pos _).trans_le (hψφ _ hpos_arg))).le
  have hsum_blocks : ∀ d : ℕ,
      ∑ n ∈ Ico (expTower K₀) (expTower (K₀ + d)), u n ≤
        10 * ∑ m ∈ Ico K₀ (K₀ + d), (Real.log (expTower m : ℝ) / (expTower m : ℝ)) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : expTower K₀ ≤ expTower (K₀ + d) :=
        expTower_strictMono.monotone (Nat.le_add_right K₀ d)
      have h2 : expTower (K₀ + d) ≤ expTower (K₀ + (d + 1)) :=
        expTower_strictMono.monotone (by omega)
      rw [← sum_Ico_consecutive u h1 h2, show K₀ + (d + 1) = (K₀ + d) + 1 by omega,
        sum_Ico_succ_top (Nat.le_add_right K₀ d), mul_add]
      exact add_le_add ih (sum_Ico_expTower_inv_majorant_le hψφ hK₀ (Nat.le_add_right K₀ d))
  have htsum := summable_log_expTower_div_expTower
  refine summable_of_sum_range_le hu_shift_nonneg
    (c := 10 * ∑' m : ℕ, (Real.log (expTower m : ℝ) / (expTower m : ℝ))) fun r ↦ ?_
  have hr_le : expTower K₀ + r ≤ expTower (K₀ + r) := by
    induction r with
    | zero => simp
    | succ r ihr =>
      have hlt : expTower (K₀ + r) < expTower (K₀ + (r + 1)) := expTower_strictMono (by omega)
      omega
  have hu_nonneg_on : ∀ n ∈ Ico (expTower K₀) (expTower (K₀ + r)), 0 ≤ u n := by
    intro n hn
    have h := hu_shift_nonneg (n - expTower K₀)
    rwa [Nat.sub_add_cancel (mem_Ico.mp hn).1] at h
  calc
    ∑ j ∈ range r, u (j + expTower K₀)
      = ∑ n ∈ Ico (expTower K₀) (expTower K₀ + r), u n := by
          simpa [add_comm] using (sum_Ico_eq_sum_range u (expTower K₀) (expTower K₀ + r)).symm
    _ ≤ ∑ n ∈ Ico (expTower K₀) (expTower (K₀ + r)), u n :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl hr_le) fun n hn _ ↦ hu_nonneg_on n hn
    _ ≤ 10 * ∑ m ∈ Ico K₀ (K₀ + r), (Real.log (expTower m : ℝ) / (expTower m : ℝ)) :=
        hsum_blocks r
    _ ≤ 10 * ∑' m : ℕ, (Real.log (expTower m : ℝ) / (expTower m : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (htsum.sum_le_tsum _ fun m _ ↦ div_nonneg
            (Real.log_nonneg (by
              exact_mod_cast (by linarith [expTower_ge_sixteen m] : 1 ≤ expTower m)))
            (by positivity))
          (by norm_num)

/-- Disproof of the unrestricted WLOG growth-reduction step for `K · log K · log(log K)`: there
exists a strictly positive monotone function `ψ : ℝ → ℝ` with `∑ 1 / ψ(k + 1) = ∞` such that
every monotone majorant `φ ≥ ψ` on `(0, ∞)` satisfying `φ(K) / (K · log K · log(log K)) → ∞`
has convergent reciprocal series `∑ 1 / φ(k + 1) < ∞`. -/
theorem not_wlog_super_klogk_loglogk_majorant :
    ∃ ψ : ℝ → ℝ, Monotone ψ ∧ (∀ x, 0 < ψ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) ∧
      ∀ φ : ℝ → ℝ, Monotone φ → (∀ x, 0 < x → ψ x ≤ φ x) →
        Tendsto (fun K : ℕ ↦ φ K / ((K : ℝ) * Real.log K * Real.log (Real.log K))) atTop atTop →
        Summable (fun k : ℕ ↦ 1 / φ (k + 1)) := by
  obtain ⟨ψ, hmono, hpos, hdiv, hmaj⟩ := not_wlog_super_klogk_majorant
  exact ⟨ψ, hmono, hpos, hdiv, fun φ hφ_mono hψφ ht ↦
    hmaj φ hφ_mono hψφ (tendsto_div_klogk_of_tendsto_div_klogk_loglogk ht)⟩

end Papers.arxiv_2303_15992
