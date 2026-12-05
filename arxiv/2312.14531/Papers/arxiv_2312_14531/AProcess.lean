module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Heath-Brown, "Bounds for the quartic
   Weyl sum", arXiv:2312.14531v2, https://arxiv.org/abs/2312.14531v2, DOI:
   https://doi.org/10.1016/j.jnt.2024.01.015. Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14531.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The van der Corput $A$-Process for the Quartic Weyl Sum

This module formalizes Section 2 of D. R. Heath-Brown, *Bounds for the Quartic Weyl Sum*
(`arXiv:2312.14531v2`, Journal of Number Theory, 2024), built under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_14531.partial_summation_weylSum4`: partial summation isolating the
  phase error $\delta$ in the quartic Weyl sum $S_4(a/q + \delta, \lfloor N \rfloor)$.
- `Papers.arxiv_2312_14531.weylSum4_rat_sq_le`: the rational $q$-analogue of the van der
  Corput $A$-process bounding $|S_4(a / (q_1 q_2), t)|^2$ in terms of the cubic interval
  sums `maxCubicIntervalSum` with the repaired exact factor $8$.
- `Papers.arxiv_2312_14531.lemma1_explicit`, `Papers.arxiv_2312_14531.lemma1`: Lemma 1,
  combining partial summation with the rational $A$-process.

## Source correspondence

- `main.tex`:
  - Section 2, partial summation (lines 164–167): `partial_summation_weylSum4`.
  - Section 2, rational van der Corput $A$-process (lines 169–196): `weylSum4_rat_sq_le`.
  - Section 2, Lemma 1 (lines 155–161): `lemma1_explicit`, `lemma1`.
-/

public section

namespace Papers.arxiv_2312_14531

/-! ### Partial summation for the quartic Weyl sum -/

private lemma hasDerivAt_stdExp_quartic (δ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp (δ * t ^ 4))
      (((4 * δ * x ^ 3 : ℝ) : ℂ) *
        (2 * Real.pi * Complex.I * CircleMethod.stdExp (δ * x ^ 4))) x := by
  have hpoly : HasDerivAt (fun t : ℝ ↦ δ * t ^ 4) (4 * δ * x ^ 3) x := by
    have hpow := (hasDerivAt_pow 4 x).const_mul δ
    convert hpow using 1
    ring
  have hcomp := (CircleMethod.hasDerivAt_stdExp (δ * x ^ 4)).scomp x hpoly
  simpa [Function.comp_def, Complex.real_smul] using hcomp

private lemma norm_deriv_stdExp_quartic {δ x : ℝ} (hx : 0 ≤ x) :
    ‖deriv (fun t : ℝ ↦ CircleMethod.stdExp (δ * t ^ 4)) x‖ =
      2 * Real.pi * |δ| * (4 * x ^ 3) := by
  rw [(hasDerivAt_stdExp_quartic δ x).deriv]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    CircleMethod.norm_stdExp, mul_one, Complex.norm_ofNat, abs_pow,
    abs_of_nonneg hx, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 4)]
  ring

/-- Partial summation for the quartic Weyl sum: for $\alpha = a/q + \delta$ and $N \ge 0$, there
exists $t \le \lfloor N \rfloor$ such that
$|S_4(\alpha, \lfloor N \rfloor)| \le 2\pi (1 + |\delta| N^4) |S_4(a/q, t)|$. -/
theorem partial_summation_weylSum4 {α δ : ℝ} {a : ℤ} {q : ℕ} {N : ℝ}
    (hN : 0 ≤ N) (hα : α = (a : ℝ) / (q : ℝ) + δ) :
    ∃ t : ℕ, t ≤ ⌊N⌋₊ ∧
      ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ≤
        (2 * Real.pi) * (1 + |δ| * N ^ 4) *
          ‖CircleMethod.weylSum 4 t ((a : ℝ) / (q : ℝ))‖ := by
  by_cases h1N : 1 ≤ N
  · let S : Finset ℕ := Finset.range (⌊N⌋₊ + 1)
    have hSne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    obtain ⟨t, htS, htmax⟩ := Finset.exists_max_image S
      (fun k ↦ ‖CircleMethod.weylSum 4 k ((a : ℝ) / (q : ℝ))‖) hSne
    have ht_le : t ≤ ⌊N⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp htS)
    refine ⟨t, ht_le, ?_⟩
    set M : ℝ := ‖CircleMethod.weylSum 4 t ((a : ℝ) / (q : ℝ))‖
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    have hbound : ∀ k : ℕ, k ≤ ⌊N⌋₊ →
        ‖CircleMethod.weylSum 4 k ((a : ℝ) / (q : ℝ))‖ ≤ M :=
      fun k hk ↦ htmax k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    let c : ℕ → ℂ := fun n ↦
      if n = 0 then 0 else CircleMethod.stdExp ((a : ℝ) / (q : ℝ) * (n : ℝ) ^ 4)
    let f : ℝ → ℂ := fun x ↦ CircleMethod.stdExp (δ * x ^ 4)
    have hc0 : c 0 = 0 := ite_eq_left rfl
    have hsum_c : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc 0 m, c k = CircleMethod.weylSum 4 m ((a : ℝ) / (q : ℝ)) := by
      intro m
      rw [CircleMethod.weylSum_def, Finset.Icc_eq_cons_Ioc (Nat.zero_le m), Finset.sum_cons,
        hc0, zero_add]
      have hIoc : Finset.Ioc 0 m = Finset.Icc 1 m := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [hIoc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by
        rw [Finset.mem_Icc] at hk
        omega
      simp only [c, ite_eq_right hk0]
    have hsum_fc :
        ∑ k ∈ Finset.Icc 0 ⌊N⌋₊, f k * c k = CircleMethod.weylSum 4 ⌊N⌋₊ α := by
      rw [CircleMethod.weylSum_def, Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons,
        hc0, mul_zero, zero_add]
      have hIoc : Finset.Ioc 0 ⌊N⌋₊ = Finset.Icc 1 ⌊N⌋₊ := by
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_Icc]
        omega
      rw [hIoc]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by
        rw [Finset.mem_Icc] at hk
        omega
      simp only [c, f, ite_eq_right hk0, ← CircleMethod.stdExp_add]
      congr 1
      rw [hα]
      ring
    have hf_diff : ∀ x ∈ Set.Icc 1 N, DifferentiableAt ℝ f x :=
      fun x _ ↦ (hasDerivAt_stdExp_quartic δ x).differentiableAt
    have hf_deriv_eq : deriv f = fun x : ℝ ↦
        ((4 * δ * x ^ 3 : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * CircleMethod.stdExp (δ * x ^ 4)) := by
      ext x
      exact (hasDerivAt_stdExp_quartic δ x).deriv
    have hf_cont : Continuous (deriv f) := by
      rw [hf_deriv_eq]
      refine Continuous.mul ?_ ?_
      · exact Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_id.pow 3))
      · exact continuous_const.mul
          (CircleMethod.continuous_stdExp.comp (continuous_const.mul (continuous_id.pow 4)))
    have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc 1 N) :=
      hf_cont.integrableOn_Icc
    have habel := sum_mul_eq_sub_integral_mul₀ c hc0 N hf_diff hf_int
    rw [hsum_fc, hsum_c ⌊N⌋₊] at habel
    have habel' : CircleMethod.weylSum 4 ⌊N⌋₊ α =
        f N * CircleMethod.weylSum 4 ⌊N⌋₊ ((a : ℝ) / (q : ℝ)) -
          ∫ x in (1 : ℝ)..N, deriv f x *
            CircleMethod.weylSum 4 ⌊x⌋₊ ((a : ℝ) / (q : ℝ)) := by
      rw [habel, intervalIntegral.integral_of_le h1N]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [hsum_c ⌊x⌋₊]
    have hterm1 :
        ‖f N * CircleMethod.weylSum 4 ⌊N⌋₊ ((a : ℝ) / (q : ℝ))‖ ≤ M := by
      rw [norm_mul, CircleMethod.norm_stdExp, one_mul]
      exact hbound ⌊N⌋₊ le_rfl
    have hterm2 :
        ‖∫ x in (1 : ℝ)..N, deriv f x *
            CircleMethod.weylSum 4 ⌊x⌋₊ ((a : ℝ) / (q : ℝ))‖ ≤
          2 * Real.pi * |δ| * N ^ 4 * M := by
      let g : ℝ → ℝ := fun x ↦ (2 * Real.pi * |δ| * M) * (4 * x ^ 3)
      have hg_int : IntervalIntegrable g MeasureTheory.volume 1 N :=
        (continuous_const.mul (continuous_const.mul (continuous_id.pow 3))).intervalIntegrable
          1 N
      have hpt : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioc 1 N →
          ‖deriv f x * CircleMethod.weylSum 4 ⌊x⌋₊ ((a : ℝ) / (q : ℝ))‖ ≤ g x := by
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        have hx_pos : 0 ≤ x := le_trans zero_le_one hx.1.le
        have hx_floor : ⌊x⌋₊ ≤ ⌊N⌋₊ := Nat.floor_mono hx.2
        rw [norm_mul, norm_deriv_stdExp_quartic hx_pos]
        have hstep :
            2 * Real.pi * |δ| * (4 * x ^ 3) *
                ‖CircleMethod.weylSum 4 ⌊x⌋₊ ((a : ℝ) / (q : ℝ))‖ ≤
              2 * Real.pi * |δ| * (4 * x ^ 3) * M :=
          mul_le_mul_of_nonneg_left (hbound ⌊x⌋₊ hx_floor) (by positivity)
        calc 2 * Real.pi * |δ| * (4 * x ^ 3) *
                ‖CircleMethod.weylSum 4 ⌊x⌋₊ ((a : ℝ) / (q : ℝ))‖
            ≤ 2 * Real.pi * |δ| * (4 * x ^ 3) * M := hstep
          _ = g x := by ring
      have hle_int := intervalIntegral.norm_integral_le_of_norm_le h1N hpt hg_int
      have hpow_int : ∫ x in (1 : ℝ)..N, 4 * x ^ 3 = N ^ 4 - 1 := by
        have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) N,
            HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
          intro x _
          simpa using hasDerivAt_pow 4 x
        have hint : IntervalIntegrable (fun x : ℝ ↦ 4 * x ^ 3) MeasureTheory.volume 1 N :=
          (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable 1 N
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        norm_num
      have hg_eval : ∫ x in (1 : ℝ)..N, g x = (2 * Real.pi * |δ| * M) * (N ^ 4 - 1) := by
        change ∫ x in (1 : ℝ)..N, (2 * Real.pi * |δ| * M) * (4 * x ^ 3) = _
        rw [intervalIntegral.integral_const_mul, hpow_int]
      have hsub_le : N ^ 4 - 1 ≤ N ^ 4 := by linarith
      calc ‖∫ x in (1 : ℝ)..N, deriv f x *
              CircleMethod.weylSum 4 ⌊x⌋₊ ((a : ℝ) / (q : ℝ))‖
          ≤ ∫ x in (1 : ℝ)..N, g x := hle_int
        _ = (2 * Real.pi * |δ| * M) * (N ^ 4 - 1) := hg_eval
        _ ≤ (2 * Real.pi * |δ| * M) * N ^ 4 :=
            mul_le_mul_of_nonneg_left hsub_le (by positivity)
        _ = 2 * Real.pi * |δ| * N ^ 4 * M := by ring
    have hnorm : ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ≤ M + 2 * Real.pi * |δ| * N ^ 4 * M := by
      rw [habel']
      exact (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
    have h1_le_2pi : (1 : ℝ) ≤ 2 * Real.pi := by
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      linarith
    have hM_le : M ≤ (2 * Real.pi) * M := by nlinarith
    calc ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖
        ≤ M + 2 * Real.pi * |δ| * N ^ 4 * M := hnorm
      _ ≤ (2 * Real.pi) * M + 2 * Real.pi * |δ| * N ^ 4 * M := by linarith
      _ = (2 * Real.pi) * (1 + |δ| * N ^ 4) * M := by ring
  · push Not at h1N
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [Nat.floor_eq_zero.mpr h1N, CircleMethod.weylSum_zero_bound, norm_zero]
    have hN4 : 0 ≤ N ^ 4 := pow_nonneg hN 4
    positivity

/-! ### Rational van der Corput $A$-process -/

private lemma weylSum4_mul_H_eq (a : ℤ) {q₁ q₂ t H M : ℕ}
    (hq₁ : 1 ≤ q₁) (htM : t ≤ M) (hH : 2 * H * q₁ ≤ M) :
    (H : ℂ) * CircleMethod.weylSum 4 t ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)) =
      ∑ n ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ),
        ∑ h ∈ (Finset.Icc (1 : ℕ) H).filter (fun h : ℕ ↦
            1 ≤ n + 2 * (h : ℤ) * q₁ ∧ n + 2 * (h : ℤ) * q₁ ≤ t),
          CircleMethod.stdExp
            ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) * ((n + 2 * (h : ℤ) * q₁ : ℤ) : ℝ) ^ 4) := by
  let α : ℝ := (a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)
  let J : Finset ℤ := Finset.Ioo (-(M : ℤ)) (M : ℤ)
  have hconst : (H : ℂ) * CircleMethod.weylSum 4 t α =
      ∑ h ∈ Finset.Icc 1 H, CircleMethod.weylSum 4 t α := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hconst]
  have hshift : ∀ h ∈ Finset.Icc 1 H,
      CircleMethod.weylSum 4 t α =
        ∑ n ∈ J.filter (fun n ↦ 1 ≤ n + 2 * (h : ℤ) * q₁ ∧ n + 2 * (h : ℤ) * q₁ ≤ t),
          CircleMethod.stdExp (α * ((n + 2 * (h : ℤ) * q₁ : ℤ) : ℝ) ^ 4) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    rw [CircleMethod.weylSum_def]
    have h2hq_le : 2 * (h : ℤ) * (q₁ : ℤ) ≤ M := by
      have hnat : 2 * h * q₁ ≤ M :=
        (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 2 hh.2)).trans hH
      exact_mod_cast hnat
    have h2hq_pos : 2 ≤ 2 * (h : ℤ) * (q₁ : ℤ) := by
      have hnat : 2 ≤ 2 * h * q₁ := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 2 (Nat.mul_pos hh.1 hq₁)
      exact_mod_cast hnat
    refine Finset.sum_nbij'
      (fun m : ℕ ↦ (m : ℤ) - 2 * (h : ℤ) * q₁)
      (fun n : ℤ ↦ (n + 2 * (h : ℤ) * q₁).toNat)
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      simp only [J, Finset.mem_filter, Finset.mem_Ioo]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · intro n hn
      simp only [J, Finset.mem_filter, Finset.mem_Ioo] at hn
      rw [Finset.mem_Icc]
      omega
    · intro m _
      simp
    · intro n hn
      simp only [J, Finset.mem_filter, Finset.mem_Ioo] at hn
      have hnn : 0 ≤ n + 2 * (h : ℤ) * q₁ := by omega
      rw [Int.toNat_of_nonneg hnn]
      omega
    · intro m _
      congr 2
      have hcast : ((m : ℤ) - 2 * (h : ℤ) * q₁ + 2 * (h : ℤ) * q₁) = (m : ℤ) := by ring
      rw [hcast]
      simp
  rw [Finset.sum_congr rfl hshift]
  simp_rw [Finset.sum_filter]
  exact Finset.sum_comm

private lemma sq_norm_sum_stdExp {ι : Type*} (S : Finset ι) (φ : ι → ℝ) :
    ((‖∑ i ∈ S, CircleMethod.stdExp (φ i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i₁ ∈ S, ∑ i₂ ∈ S, CircleMethod.stdExp (φ i₁ - φ i₂) := by
  have hmul :
      ((‖∑ i ∈ S, CircleMethod.stdExp (φ i)‖ ^ 2 : ℝ) : ℂ) =
        (∑ i ∈ S, CircleMethod.stdExp (φ i)) * star (∑ i ∈ S, CircleMethod.stdExp (φ i)) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, sub_eq_add_neg]

private lemma inner_sum_eq_cubicIntervalSum {a : ℤ} {q₁ q₂ t H : ℕ} {N : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hN_nonneg : 0 ≤ N) (ht : t ≤ ⌊N⌋₊) (hH : 2 * H * q₁ ≤ ⌊N⌋₊)
    {h₁ h₂ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 1 H) :
    let h : ℤ := (h₁ : ℤ) - (h₂ : ℤ)
    let I : Set ℝ :=
      Set.Ioc ((|h| * (q₁ : ℤ) : ℤ) : ℝ) (((t : ℤ) - |h| * (q₁ : ℤ) : ℤ) : ℝ)
    I ⊆ Set.Ioc 0 N ∧
      ∑ n ∈ (Finset.Ioo (-(⌊N⌋₊ : ℤ)) (⌊N⌋₊ : ℤ)).filter (fun n ↦
          (1 ≤ n + 2 * (h₁ : ℤ) * q₁ ∧ n + 2 * (h₁ : ℤ) * q₁ ≤ t) ∧
          (1 ≤ n + 2 * (h₂ : ℤ) * q₁ ∧ n + 2 * (h₂ : ℤ) * q₁ ≤ t)),
        CircleMethod.stdExp
          ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) * ((n + 2 * (h₁ : ℤ) * q₁ : ℤ) : ℝ) ^ 4 -
            (a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) * ((n + 2 * (h₂ : ℤ) * q₁ : ℤ) : ℝ) ^ 4) =
      cubicIntervalSum q₂ (8 * a * h) (8 * a * h ^ 3 * (q₁ : ℤ) ^ 2) I := by
  classical
  dsimp only
  set h : ℤ := (h₁ : ℤ) - (h₂ : ℤ)
  set I : Set ℝ := Set.Ioc ((|h| * (q₁ : ℤ) : ℤ) : ℝ) (((t : ℤ) - |h| * (q₁ : ℤ) : ℤ) : ℝ)
  have hhq_nonneg : 0 ≤ |h| * (q₁ : ℤ) := mul_nonneg (abs_nonneg h) (Int.natCast_nonneg q₁)
  have hI_sub : I ⊆ Set.Ioc 0 N := by
    intro x hx
    refine ⟨lt_of_le_of_lt (by exact_mod_cast hhq_nonneg) hx.1, ?_⟩
    have hupper : (((t : ℤ) - |h| * (q₁ : ℤ) : ℤ) : ℝ) ≤ (⌊N⌋₊ : ℝ) := by
      have : (t : ℤ) - |h| * (q₁ : ℤ) ≤ (⌊N⌋₊ : ℤ) := by omega
      exact_mod_cast this
    exact hx.2.trans (hupper.trans (Nat.floor_le hN_nonneg))
  refine ⟨hI_sub, ?_⟩
  rw [cubicIntervalSum_eq_sum_filter_Ioc hI_sub]
  have hfilter_eq :
      (Finset.Ioc (0 : ℤ) (⌊N⌋₊ : ℤ)).filter (fun m : ℤ ↦ (m : ℝ) ∈ I) =
        Finset.Ioc (|h| * (q₁ : ℤ)) ((t : ℤ) - |h| * (q₁ : ℤ)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, I, Set.mem_Ioc]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨by omega, by omega⟩, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  rw [hfilter_eq]
  rw [Finset.mem_Icc] at hh₁
  have h2h₁q_le : 2 * (h₁ : ℤ) * (q₁ : ℤ) ≤ ⌊N⌋₊ := by
    have hnat : 2 * h₁ * q₁ ≤ ⌊N⌋₊ :=
      (Nat.mul_le_mul_right q₁ (Nat.mul_le_mul_left 2 hh₁.2)).trans hH
    exact_mod_cast hnat
  have h2h₁q_pos : 2 ≤ 2 * (h₁ : ℤ) * (q₁ : ℤ) := by
    have hnat : 2 ≤ 2 * h₁ * q₁ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_pos hh₁.1 hq₁)
    exact_mod_cast hnat
  refine Finset.sum_nbij'
    (fun n : ℤ ↦ n + ((h₁ : ℤ) + (h₂ : ℤ)) * q₁)
    (fun m : ℤ ↦ m - ((h₁ : ℤ) + (h₂ : ℤ)) * q₁)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hn
    obtain ⟨_, ⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩ := hn
    rw [Finset.mem_Ioc]
    have hplus : n + ((h₁ : ℤ) + (h₂ : ℤ)) * q₁ + h * (q₁ : ℤ) = n + 2 * (h₁ : ℤ) * q₁ := by
      simp only [h]; ring
    have hminus : n + ((h₁ : ℤ) + (h₂ : ℤ)) * q₁ - h * (q₁ : ℤ) = n + 2 * (h₂ : ℤ) * q₁ := by
      simp only [h]; ring
    rcases le_total 0 h with h0 | h0
    · rw [abs_of_nonneg h0]
      exact ⟨by omega, by omega⟩
    · rw [abs_of_nonpos h0, neg_mul]
      exact ⟨by omega, by omega⟩
  · intro m hm
    rw [Finset.mem_Ioc] at hm
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    have hplus : m - ((h₁ : ℤ) + (h₂ : ℤ)) * q₁ + 2 * (h₁ : ℤ) * q₁ = m + h * (q₁ : ℤ) := by
      simp only [h]; ring
    have hminus : m - ((h₁ : ℤ) + (h₂ : ℤ)) * q₁ + 2 * (h₂ : ℤ) * q₁ = m - h * (q₁ : ℤ) := by
      simp only [h]; ring
    have hbounds :
        (1 ≤ m + h * (q₁ : ℤ) ∧ m + h * (q₁ : ℤ) ≤ t) ∧
        (1 ≤ m - h * (q₁ : ℤ) ∧ m - h * (q₁ : ℤ) ≤ t) := by
      rcases le_total 0 h with h0 | h0
      · rw [abs_of_nonneg h0] at hm
        have hhq0 : 0 ≤ h * (q₁ : ℤ) := mul_nonneg h0 (Int.natCast_nonneg q₁)
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · rw [abs_of_nonpos h0, neg_mul] at hm
        have hhq0 : h * (q₁ : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (Int.natCast_nonneg q₁)
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have h1lo : 1 ≤ m - ((h₁ : ℤ) + (h₂ : ℤ)) * q₁ + 2 * (h₁ : ℤ) * q₁ := by omega
    have h1hi : m - ((h₁ : ℤ) + (h₂ : ℤ)) * q₁ + 2 * (h₁ : ℤ) * q₁ ≤ t := by omega
    have h2lo : 1 ≤ m - ((h₁ : ℤ) + (h₂ : ℤ)) * q₁ + 2 * (h₂ : ℤ) * q₁ := by omega
    have h2hi : m - ((h₁ : ℤ) + (h₂ : ℤ)) * q₁ + 2 * (h₂ : ℤ) * q₁ ≤ t := by omega
    refine ⟨⟨by omega, by omega⟩, ⟨h1lo, h1hi⟩, ⟨h2lo, h2hi⟩⟩
  · intro n _
    ring
  · intro m _
    ring
  · intro n _
    congr 1
    have hdiff := quartic_shift_diff_eq n (h₁ : ℤ) (h₂ : ℤ) (q₁ : ℤ)
    have hdiffR :
        ((n + 2 * (h₁ : ℤ) * q₁ : ℤ) : ℝ) ^ 4 - ((n + 2 * (h₂ : ℤ) * q₁ : ℤ) : ℝ) ^ 4 =
          ((8 * h * (q₁ : ℤ) * ((n + ((h₁ : ℤ) + (h₂ : ℤ)) * q₁) ^ 3 +
            h ^ 2 * (q₁ : ℤ) ^ 2 * (n + ((h₁ : ℤ) + (h₂ : ℤ)) * q₁)) : ℤ) : ℝ) := by
      have hc := congrArg (Int.cast (R := ℝ)) hdiff
      simp only [h]
      push_cast at hc ⊢
      exact hc
    have hq₁_ne : (q₁ : ℝ) ≠ 0 := by positivity
    have hq₂_ne : (q₂ : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul, ← mul_sub, hdiffR]
    push_cast
    field_simp

private lemma sum_Icc_diff_le (H : ℕ) (F : ℤ → ℝ)
    (hF_nonneg : ∀ k : ℤ, 0 ≤ F k) (hF_even : ∀ k : ℤ, F (-k) = F k) :
    ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H, F ((h₁ : ℤ) - (h₂ : ℤ)) ≤
      2 * (H : ℝ) * (F 0 + ∑ k ∈ Finset.Icc 1 H, F (k : ℤ)) := by
  have hinner : ∀ h₁ ∈ Finset.Icc 1 H,
      ∑ h₂ ∈ Finset.Icc 1 H, F ((h₁ : ℤ) - (h₂ : ℤ)) ≤
        2 * (F 0 + ∑ k ∈ Finset.Icc 1 H, F (k : ℤ)) := by
    intro h₁ hh₁
    rw [Finset.mem_Icc] at hh₁
    have hsplit : Finset.Icc 1 H =
        insert h₁ (Finset.Ico 1 h₁ ∪ Finset.Ioc h₁ H) := by
      ext h₂
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico,
        Finset.mem_Ioc]
      omega
    have hnotmem : h₁ ∉ Finset.Ico 1 h₁ ∪ Finset.Ioc h₁ H := by
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Ico 1 h₁) (Finset.Ioc h₁ H) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1
      rw [Finset.mem_Ioc] at hx2
      omega
    nth_rw 1 [hsplit]
    rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj, sub_self]
    have hleft :
        ∑ h₂ ∈ Finset.Ico 1 h₁, F ((h₁ : ℤ) - (h₂ : ℤ)) ≤
          ∑ k ∈ Finset.Icc 1 H, F (k : ℤ) := by
      have himg :
          ∑ h₂ ∈ Finset.Ico 1 h₁, F ((h₁ : ℤ) - (h₂ : ℤ)) =
            ∑ k ∈ (Finset.Ico 1 h₁).image (fun h₂ ↦ h₁ - h₂), F (k : ℤ) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun h₂ hh₂ ↦ ?_
          rw [Finset.mem_Ico] at hh₂
          congr 1
          omega
        · intro x hx y hy hxy
          dsimp only at hxy
          simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy
          omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hF_nonneg (k : ℤ))
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨h₂, hh₂, rfl⟩ := hk
      rw [Finset.mem_Ico] at hh₂
      rw [Finset.mem_Icc]
      omega
    have hright :
        ∑ h₂ ∈ Finset.Ioc h₁ H, F ((h₁ : ℤ) - (h₂ : ℤ)) ≤
          ∑ k ∈ Finset.Icc 1 H, F (k : ℤ) := by
      have himg :
          ∑ h₂ ∈ Finset.Ioc h₁ H, F ((h₁ : ℤ) - (h₂ : ℤ)) =
            ∑ k ∈ (Finset.Ioc h₁ H).image (fun h₂ ↦ h₂ - h₁), F (k : ℤ) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun h₂ hh₂ ↦ ?_
          rw [Finset.mem_Ioc] at hh₂
          rw [← hF_even]
          congr 1
          omega
        · intro x hx y hy hxy
          dsimp only at hxy
          simp only [Finset.mem_coe, Finset.mem_Ioc] at hx hy
          omega
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ ↦ hF_nonneg (k : ℤ))
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨h₂, hh₂, rfl⟩ := hk
      rw [Finset.mem_Ioc] at hh₂
      rw [Finset.mem_Icc]
      omega
    have hF0 : 0 ≤ F 0 := hF_nonneg 0
    linarith
  calc ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H, F ((h₁ : ℤ) - (h₂ : ℤ))
      ≤ ∑ _h₁ ∈ Finset.Icc 1 H, (2 * (F 0 + ∑ k ∈ Finset.Icc 1 H, F (k : ℤ))) :=
        Finset.sum_le_sum hinner
    _ = (H : ℝ) * (2 * (F 0 + ∑ k ∈ Finset.Icc 1 H, F (k : ℤ))) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = 2 * (H : ℝ) * (F 0 + ∑ k ∈ Finset.Icc 1 H, F (k : ℤ)) := by ring

/-- Rational van der Corput $A$-process for the quartic Weyl sum at $\alpha = a / (q_1 q_2)$,
with the exact coefficient $8$ in the resulting cubic interval sums. -/
theorem weylSum4_rat_sq_le {a : ℤ} {q₁ q₂ t : ℕ} {N : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hN : 2 * (q₁ : ℝ) ≤ N) (ht : t ≤ ⌊N⌋₊) :
    ‖CircleMethod.weylSum 4 t ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))‖ ^ 2 ≤
      16 * (q₁ : ℝ) *
        (N + ∑ h ∈ Finset.Icc 1 ⌊N / (2 * (q₁ : ℝ))⌋₊,
          maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
            (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N) := by
  set H : ℕ := ⌊N / (2 * (q₁ : ℝ))⌋₊
  set α : ℝ := (a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ)
  set J : Finset ℤ := Finset.Ioo (-(⌊N⌋₊ : ℤ)) (⌊N⌋₊ : ℤ)
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := by positivity
  have hN_nonneg : 0 ≤ N := by linarith
  have h1_le_div : 1 ≤ N / (2 * (q₁ : ℝ)) := (one_le_div (by positivity)).mpr hN
  have hH_pos : 1 ≤ H := (Nat.one_le_floor_iff _).mpr h1_le_div
  have hH_mul_le : 2 * H * q₁ ≤ ⌊N⌋₊ := by
    refine Nat.le_floor ?_
    have hH_le : (H : ℝ) ≤ N / (2 * (q₁ : ℝ)) := Nat.floor_le (by positivity)
    have hmul : 2 * (q₁ : ℝ) * (H : ℝ) ≤ N := by
      calc 2 * (q₁ : ℝ) * (H : ℝ)
          ≤ 2 * (q₁ : ℝ) * (N / (2 * (q₁ : ℝ))) :=
            mul_le_mul_of_nonneg_left hH_le (by positivity)
        _ = N := mul_div_cancel₀ N (by positivity)
    push_cast
    linarith
  have hN_le_4Hq₁ : N ≤ 4 * (H : ℝ) * (q₁ : ℝ) := by
    have hlt : N / (2 * (q₁ : ℝ)) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1H : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
    have hle : N / (2 * (q₁ : ℝ)) ≤ 2 * (H : ℝ) := by linarith
    calc N = (N / (2 * (q₁ : ℝ))) * (2 * (q₁ : ℝ)) := (div_mul_cancel₀ N (by positivity)).symm
      _ ≤ (2 * (H : ℝ)) * (2 * (q₁ : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 4 * (H : ℝ) * (q₁ : ℝ) := by ring
  have hJ_card : (J.card : ℝ) ≤ 2 * N := by
    have hcard_nat : J.card ≤ 2 * ⌊N⌋₊ := by
      simp only [J, Int.card_Ioo]
      omega
    have hfloor_le : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN_nonneg
    have hcard_R : (J.card : ℝ) ≤ 2 * (⌊N⌋₊ : ℝ) := by exact_mod_cast hcard_nat
    linarith
  let P : ℤ → ℕ → Prop := fun n h ↦ 1 ≤ n + 2 * (h : ℤ) * q₁ ∧ n + 2 * (h : ℤ) * q₁ ≤ t
  let g : ℤ → ℂ := fun n ↦
    ∑ h ∈ (Finset.Icc 1 H).filter (P n),
      CircleMethod.stdExp (α * ((n + 2 * (h : ℤ) * q₁ : ℤ) : ℝ) ^ 4)
  have hCS : (H : ℝ) ^ 2 * ‖CircleMethod.weylSum 4 t α‖ ^ 2 ≤
      (2 * N) * ∑ n ∈ J, ‖g n‖ ^ 2 := by
    have hHsum : (H : ℂ) * CircleMethod.weylSum 4 t α = ∑ n ∈ J, g n :=
      weylSum4_mul_H_eq a hq₁ ht hH_mul_le
    have hnorm_eq : (H : ℝ) ^ 2 * ‖CircleMethod.weylSum 4 t α‖ ^ 2 = ‖∑ n ∈ J, g n‖ ^ 2 := by
      rw [← hHsum, norm_mul, Complex.norm_natCast, mul_pow]
    have htri : ‖∑ n ∈ J, g n‖ ^ 2 ≤ (∑ n ∈ J, ‖g n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hsq : (∑ n ∈ J, ‖g n‖) ^ 2 ≤ (J.card : ℝ) * ∑ n ∈ J, ‖g n‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hsum_nn : 0 ≤ ∑ n ∈ J, ‖g n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hnorm_eq]
    exact htri.trans (hsq.trans (mul_le_mul_of_nonneg_right hJ_card hsum_nn))
  have hexpand : ((∑ n ∈ J, ‖g n‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
        ∑ n ∈ J.filter (fun n ↦ P n h₁ ∧ P n h₂),
          CircleMethod.stdExp
            (α * ((n + 2 * (h₁ : ℤ) * q₁ : ℤ) : ℝ) ^ 4 -
              α * ((n + 2 * (h₂ : ℤ) * q₁ : ℤ) : ℝ) ^ 4) := by
    rw [Complex.ofReal_sum]
    have hstep1 :
        ∑ n ∈ J, ((‖g n‖ ^ 2 : ℝ) : ℂ) =
          ∑ n ∈ J, ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H,
            if P n h₁ ∧ P n h₂ then
              CircleMethod.stdExp
                (α * ((n + 2 * (h₁ : ℤ) * q₁ : ℤ) : ℝ) ^ 4 -
                  α * ((n + 2 * (h₂ : ℤ) * q₁ : ℤ) : ℝ) ^ 4)
            else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [sq_norm_sum_stdExp]
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      split_ifs with h1
      · refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
        split_ifs with h2 h12 <;> simp_all
      · symm
        refine Finset.sum_eq_zero fun h₂ _ ↦ ?_
        exact ite_eq_right (fun h12 ↦ h1 h12.1)
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ ↦ ?_
    rw [Finset.sum_filter]
  let F : ℤ → ℝ := fun h ↦
    if h = 0 then N
    else maxCubicIntervalSum q₂ (8 * a * h) (8 * a * h ^ 3 * (q₁ : ℤ) ^ 2) N
  have hF_nonneg : ∀ k : ℤ, 0 ≤ F k := by
    intro k
    dsimp only [F]
    split_ifs
    · exact hN_nonneg
    · exact maxCubicIntervalSum_nonneg _ _ _ _
  have hF_even : ∀ k : ℤ, F (-k) = F k := by
    intro k
    dsimp only [F]
    by_cases hk : k = 0
    · simp [hk]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      rw [ite_eq_right hnk, ite_eq_right hk]
      have hu : 8 * a * (-k) = -(8 * a * k) := by ring
      have hv : 8 * a * (-k) ^ 3 * (q₁ : ℤ) ^ 2 = -(8 * a * k ^ 3 * (q₁ : ℤ) ^ 2) := by ring
      rw [hu, hv, maxCubicIntervalSum_neg]
  have hsum_norm_le :
      ∑ n ∈ J, ‖g n‖ ^ 2 ≤
        ∑ h₁ ∈ Finset.Icc 1 H, ∑ h₂ ∈ Finset.Icc 1 H, F ((h₁ : ℤ) - (h₂ : ℤ)) := by
    have hnn : 0 ≤ ∑ n ∈ J, ‖g n‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hreal_norm : ∑ n ∈ J, ‖g n‖ ^ 2 = ‖((∑ n ∈ J, ‖g n‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hreal_norm, hexpand]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₁ hh₁ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h₂ _ ↦ ?_)
    obtain ⟨hI_sub, hinner_eq⟩ :=
      inner_sum_eq_cubicIntervalSum (a := a) hq₁ hq₂ hN_nonneg ht hH_mul_le hh₁ (h₂ := h₂)
    rw [hinner_eq]
    set h : ℤ := (h₁ : ℤ) - (h₂ : ℤ)
    dsimp only [F]
    split_ifs with hh0
    · exact norm_cubicIntervalSum_le hN_nonneg hI_sub
    · exact norm_cubicIntervalSum_le_maxCubicIntervalSum hI_sub Set.ordConnected_Ioc
  set B : ℝ :=
    N + ∑ h ∈ Finset.Icc 1 H,
      maxCubicIntervalSum q₂ (8 * a * (h : ℤ)) (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N
  have hB_eq : F 0 + ∑ k ∈ Finset.Icc 1 H, F (k : ℤ) = B := by
    have hF0 : F 0 = N := ite_eq_left rfl
    rw [hF0]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk0 : (k : ℤ) ≠ 0 := by omega
    exact ite_eq_right hk0
  have hB_nonneg : 0 ≤ B :=
    add_nonneg hN_nonneg (Finset.sum_nonneg fun _ _ ↦ maxCubicIntervalSum_nonneg _ _ _ _)
  have hdouble :
      ∑ n ∈ J, ‖g n‖ ^ 2 ≤ 2 * (H : ℝ) * B := by
    rw [← hB_eq]
    exact hsum_norm_le.trans (sum_Icc_diff_le H F hF_nonneg hF_even)
  have hH_sq_pos : (0 : ℝ) < (H : ℝ) ^ 2 := by
    have : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
    positivity
  have hfinal_mul :
      (H : ℝ) ^ 2 * ‖CircleMethod.weylSum 4 t α‖ ^ 2 ≤ (H : ℝ) ^ 2 * (16 * (q₁ : ℝ) * B) := by
    calc (H : ℝ) ^ 2 * ‖CircleMethod.weylSum 4 t α‖ ^ 2
        ≤ (2 * N) * ∑ n ∈ J, ‖g n‖ ^ 2 := hCS
      _ ≤ (2 * N) * (2 * (H : ℝ) * B) := mul_le_mul_of_nonneg_left hdouble (by positivity)
      _ = N * (4 * (H : ℝ) * B) := by ring
      _ ≤ (4 * (H : ℝ) * (q₁ : ℝ)) * (4 * (H : ℝ) * B) :=
          mul_le_mul_of_nonneg_right hN_le_4Hq₁ (by positivity)
      _ = (H : ℝ) ^ 2 * (16 * (q₁ : ℝ) * B) := by ring
  exact le_of_mul_le_mul_left hfinal_mul hH_sq_pos

/-! ### Van der Corput $A$-process estimate -/

/-- Explicit-constant form of the quartic van der Corput $A$-process estimate: combining
partial summation with the rational $A$-process yields the bound with explicit constant
$64 \pi^2$ and exact factor $8$ in the cubic interval sums. -/
theorem lemma1_explicit {α δ : ℝ} {a : ℤ} {q₁ q₂ : ℕ} {N : ℝ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hα : α = (a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) + δ) (hN : 2 * (q₁ : ℝ) ≤ N) :
    ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ^ 2 ≤
      (64 * Real.pi ^ 2) * (1 + |δ| * N ^ 4) ^ 2 * (q₁ : ℝ) *
        (N + ∑ h ∈ Finset.Icc 1 ⌊N / (2 * (q₁ : ℝ))⌋₊,
          maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
            (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N) := by
  have hN_nonneg : 0 ≤ N := by
    have : (0 : ℝ) ≤ (q₁ : ℝ) := Nat.cast_nonneg q₁
    linarith
  obtain ⟨t, ht, hps⟩ := partial_summation_weylSum4 hN_nonneg hα
  have hps_sq :
      ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ^ 2 ≤
        ((2 * Real.pi) * (1 + |δ| * N ^ 4)) ^ 2 *
          ‖CircleMethod.weylSum 4 t ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))‖ ^ 2 := by
    calc ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ^ 2
        ≤ ((2 * Real.pi) * (1 + |δ| * N ^ 4) *
            ‖CircleMethod.weylSum 4 t ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hps 2
      _ = ((2 * Real.pi) * (1 + |δ| * N ^ 4)) ^ 2 *
            ‖CircleMethod.weylSum 4 t ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))‖ ^ 2 := by ring
  have hrat := weylSum4_rat_sq_le (a := a) hq₁ hq₂ hN ht
  calc ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ^ 2
      ≤ ((2 * Real.pi) * (1 + |δ| * N ^ 4)) ^ 2 *
          ‖CircleMethod.weylSum 4 t ((a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ))‖ ^ 2 := hps_sq
    _ ≤ ((2 * Real.pi) * (1 + |δ| * N ^ 4)) ^ 2 *
          (16 * (q₁ : ℝ) *
            (N + ∑ h ∈ Finset.Icc 1 ⌊N / (2 * (q₁ : ℝ))⌋₊,
              maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
                (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N)) :=
        mul_le_mul_of_nonneg_left hrat (sq_nonneg _)
    _ = (64 * Real.pi ^ 2) * (1 + |δ| * N ^ 4) ^ 2 * (q₁ : ℝ) *
          (N + ∑ h ∈ Finset.Icc 1 ⌊N / (2 * (q₁ : ℝ))⌋₊,
            maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
              (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N) := by ring

/-- Existential-constant form of the quartic van der Corput $A$-process estimate with exact
factor $8$: for $\alpha = a / (q_1 q_2) + \delta$ with $q_1, q_2 \ge 1$ and $2 q_1 \le N$,
the squared quartic Weyl sum is bounded uniformly in terms of cubic interval sums. -/
theorem lemma1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α δ : ℝ) (a : ℤ) (q₁ q₂ : ℕ) (N : ℝ),
        1 ≤ q₁ → 1 ≤ q₂ → α = (a : ℝ) / ((q₁ * q₂ : ℕ) : ℝ) + δ → 2 * (q₁ : ℝ) ≤ N →
          ‖CircleMethod.weylSum 4 ⌊N⌋₊ α‖ ^ 2 ≤
            C * (1 + |δ| * N ^ 4) ^ 2 * (q₁ : ℝ) *
              (N + ∑ h ∈ Finset.Icc 1 ⌊N / (2 * (q₁ : ℝ))⌋₊,
                maxCubicIntervalSum q₂ (8 * a * (h : ℤ))
                  (8 * a * (h : ℤ) ^ 3 * (q₁ : ℤ) ^ 2) N) :=
  ⟨64 * Real.pi ^ 2, by positivity, fun _ _ _ _ _ _ hq₁ hq₂ hα hN ↦
    lemma1_explicit hq₁ hq₂ hα hN⟩

end Papers.arxiv_2312_14531
