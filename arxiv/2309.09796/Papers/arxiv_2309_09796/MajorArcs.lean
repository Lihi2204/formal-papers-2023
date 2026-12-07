module

/- Source paper attribution (adapted work):
   Adapted from: Yuchen Ding, Wenguang Zhai, and Lilu Zhao,
   "On a conjecture of Ramírez Alfonsín and Skałba II",
   arXiv:2309.09796 (v2), https://arxiv.org/abs/2309.09796v2.
   Copyright (c) 2023 Yuchen Ding, Wenguang Zhai, and Lilu Zhao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2309_09796.Defs
public import Papers.arxiv_2309_09796.MinorArcs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Major-Arc Asymptotic Evaluation (`arXiv:2309.09796v2`)

Approximation of the prime exponential sum $f(\theta)$ by the unweighted geometric sum via Abel
summation and the Prime Number Theorem, the principal major-arc evaluation around $a = q = 1$,
cancellation on major arcs with $2 \le q \le Q$, and the resulting full major-arc asymptotic
formula from Section 4 of Yuchen Ding, Wenguang Zhai, and Lilu Zhao, *On a conjecture of Ramírez
Alfonsín and Skałba II* (`arXiv:2309.09796v2`, `main.tex`).

## Main declarations

- **Major-arc geometric sum and helpers**:
  - `Papers.arxiv_2309_09796.majorExpSum`, `Papers.arxiv_2309_09796.majorExpSum_def`,
    `Papers.arxiv_2309_09796.majorExpSum_periodic`,
    `Papers.arxiv_2309_09796.continuous_majorExpSum`,
    `Papers.arxiv_2309_09796.norm_majorExpSum_le_cap`.
  - `Papers.arxiv_2309_09796.Q_lt_frobeniusBound_div_two_rpow_of_lt_rpow`,
    `Papers.arxiv_2309_09796.integral_zero_one_majorExpSum_mul_pair`.
- **Prime exponential sum approximation**:
  - `Papers.arxiv_2309_09796.frobeniusPrimeExpSum_sub_majorExpSum_eq_sum_rho`,
    `Papers.arxiv_2309_09796.frobeniusPrimeExpSum_sub_majorExpSum_abel`,
    `Papers.arxiv_2309_09796.exists_norm_frobeniusPrimeExpSum_sub_majorExpSum_le`.
- **Principal major arc**:
  - `Papers.arxiv_2309_09796.exists_norm_integral_one_sub_half_frobeniusBound_le`.
- **Higher-denominator major arcs**:
  - `Papers.arxiv_2309_09796.norm_sum_majorArcs_ge_two_le`.
- **Total major-arc asymptotic formula**:
  - `Papers.arxiv_2309_09796.exists_norm_integral_majorArcs_sub_half_le`.

## Source correspondence

- `main.tex`:
  - Section 4 (, , , lines 341–364):
    `frobeniusPrimeExpSum_sub_majorExpSum_eq_sum_rho`,
    `frobeniusPrimeExpSum_sub_majorExpSum_abel`,
    `exists_norm_frobeniusPrimeExpSum_sub_majorExpSum_le`.
  - Section 4 (, lines 366–423):
    `integral_zero_one_majorExpSum_mul_pair`,
    `exists_norm_integral_one_sub_half_frobeniusBound_le`.
  - Section 4 (, lines 425–458): `norm_sum_majorArcs_ge_two_le`.
  - Section 4 (, lines 334–338, 460–468):
    `exists_norm_integral_majorArcs_sub_half_le`.

## Formalization Notes

None in Section 4.
-/

@[expose] public section

namespace Papers.arxiv_2309_09796

open Finset MeasureTheory

/-! ### 1. Major-Arc Geometric Sum and Basic Helpers -/

/-- Major-arc geometric exponential sum $\sum_{0 \le n \le g_{c,d}} e(n\theta)$. -/
noncomputable def majorExpSum (c d : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 (frobeniusBound c d), CircleMethod.stdExp ((n : ℝ) * θ)

/-- Definitional equality for `Papers.arxiv_2309_09796.majorExpSum`. -/
theorem majorExpSum_def (c d : ℕ) (θ : ℝ) :
    majorExpSum c d θ =
      ∑ n ∈ Finset.Icc 0 (frobeniusBound c d), CircleMethod.stdExp ((n : ℝ) * θ) :=
  rfl

/-- $1$-periodicity of `Papers.arxiv_2309_09796.majorExpSum`. -/
theorem majorExpSum_periodic (c d : ℕ) : Function.Periodic (majorExpSum c d) 1 := by
  intro θ
  rw [majorExpSum_def, majorExpSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (n : ℝ) * (θ + 1) = (n : ℝ) * θ + (n : ℤ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

/-- Continuity of `Papers.arxiv_2309_09796.majorExpSum`. -/
@[fun_prop]
theorem continuous_majorExpSum (c d : ℕ) : Continuous (majorExpSum c d) := by
  rw [show majorExpSum c d =
      fun θ ↦ ∑ n ∈ Finset.Icc 0 (frobeniusBound c d), CircleMethod.stdExp ((n : ℝ) * θ) from
    funext (majorExpSum_def c d)]
  fun_prop

/-- Geometric-progression cap bound $\|M(\theta)\| \le 2\,\kappa(g_{c,d}, \theta)$ whenever
$1 \le g_{c,d}$. -/
theorem norm_majorExpSum_le_cap {c d : ℕ} (hg : 1 ≤ frobeniusBound c d) (θ : ℝ) :
    ‖majorExpSum c d θ‖ ≤ 2 * Real.expSumCap (frobeniusBound c d) θ := by
  set g : ℕ := frobeniusBound c d
  have hbij : majorExpSum c d θ =
      ∑ k ∈ Finset.Ioc (-1 : ℤ) (g : ℤ), CircleMethod.stdExp ((k : ℝ) * θ) := by
    rw [majorExpSum_def]
    refine Finset.sum_nbij (Nat.cast : ℕ → ℤ) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; omega
    · exact fun _ _ _ _ h ↦ Int.ofNat.inj h
    · intro z hz
      rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ioc] at hz
      exact ⟨z.toNat, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro _ _; simp
  rw [hbij]
  have h1 := CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (A := -1) (B := g) (by omega) θ
  have hcast : (((g : ℤ) - (-1 : ℤ) : ℤ) : ℝ) = (g : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h1
  refine h1.trans ?_
  have hle : (g : ℝ) + 1 ≤ 2 * (g : ℝ) := by
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  by_cases h0 : Real.distInt θ = 0
  · simp [Real.expSumCap_of_distInt_eq_zero h0, hle]
  · have hpos : 0 < Real.distInt θ := lt_of_le_of_ne (Real.distInt_nonneg θ) (Ne.symm h0)
    rw [Real.expSumCap_of_distInt_pos hpos, Real.expSumCap_of_distInt_pos hpos,
      mul_min_of_nonneg _ _ (by norm_num)]
    refine min_le_min hle ?_
    have hinv_nn : 0 ≤ (Real.distInt θ)⁻¹ := (inv_pos.mpr hpos).le
    linarith

/-- Transfer from $Q < c^{1/3}$ to $Q < (g_{c,d} / 2)^{1/3}$ for $1 \le Q$, coprime $1 < c < d$,
and $(c, d) \neq (2, 3)$. -/
theorem Q_lt_frobeniusBound_div_two_rpow_of_lt_rpow {c d Q : ℕ}
    (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3))
    (hQ : 1 ≤ Q) (hQc : (Q : ℝ) < (c : ℝ) ^ (1 / 3 : ℝ)) :
    (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ) := by
  have hcubeR : (2 : ℝ) * (Q : ℝ) ^ 3 < (frobeniusBound c d : ℝ) := by
    rcases eq_or_lt_of_le hQ with rfl | hQ2
    · have hg3 : 3 ≤ frobeniusBound c d := three_le_frobeniusBound (by omega) hcd hcop hne
      have hcube : 2 * 1 ^ 3 < frobeniusBound c d := by omega
      exact_mod_cast hcube
    · have hQc3 : (Q : ℝ) ^ 3 < (c : ℝ) := by
        have hpow := pow_lt_pow_left₀ hQc (Nat.cast_nonneg Q) (by norm_num : 3 ≠ 0)
        have hrw : ((c : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (c : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg c)]; norm_num
        linarith
      have hQcN : Q ^ 3 < c := by exact_mod_cast hQc3
      have hc9 : 9 ≤ c := by
        have h23 : 2 ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left hQ2 3
        omega
      have hg_eq := frobeniusBound_cast_real hc (by omega : 1 < d)
      have hcR : (9 : ℝ) ≤ c := by exact_mod_cast hc9
      have hdR : (c : ℝ) + 1 ≤ d := by exact_mod_cast hcd
      have hQc1 : Q ^ 3 + 1 ≤ c := by omega
      have hQcR : (Q : ℝ) ^ 3 ≤ (c : ℝ) - 1 := by
        have h1R : (Q : ℝ) ^ 3 + 1 ≤ (c : ℝ) := by exact_mod_cast hQc1
        linarith
      nlinarith
  have hpow_lt : (Q : ℝ) ^ 3 < (frobeniusBound c d : ℝ) / 2 := by linarith
  have hrpow := Real.rpow_lt_rpow (by positivity) hpow_lt (by positivity : (0 : ℝ) < 1 / 3)
  have hleft : ((Q : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (Q : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg Q)]; norm_num
  linarith

/-- Exact orthogonality evaluation
$\int_0^1 \Bigl(\sum_{0 \le n \le g_{c,d}} e(n\theta)\Bigr) h(-\theta)\,d\theta =
(g_{c,d} + 1)/2$. -/
theorem integral_zero_one_majorExpSum_mul_pair {c d : ℕ}
    (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) :
    ∫ θ in (0 : ℝ)..1, majorExpSum c d θ * frobeniusPairExpSum c d (-θ) =
      (((frobeniusBound c d : ℝ) + 1) / 2 : ℂ) := by
  have hcp : 0 < c := by omega
  have hdp : 0 < d := by omega
  let e_diff : ℕ → ℕ → ℕ → ℝ → ℂ := fun n x y θ ↦
    CircleMethod.stdExp (((((n : ℤ) - (c * x + d * y : ℕ) : ℤ) : ℝ)) * θ)
  have hint_prod : ∀ n x y, IntervalIntegrable (e_diff n x y) volume 0 1 := fun n x y ↦
    (CircleMethod.continuous_stdExp.comp
      (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hexpand : (fun θ : ℝ ↦ majorExpSum c d θ * frobeniusPairExpSum c d (-θ)) =
      fun θ : ℝ ↦ ∑ n ∈ Finset.Icc 0 (frobeniusBound c d), ∑ x ∈ Finset.Icc 0 d,
        ∑ y ∈ Finset.Icc 0 c, e_diff n x y θ := by
    ext θ
    rw [majorExpSum_def, frobeniusPairExpSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    dsimp only [e_diff]; rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring
  rw [hexpand, intervalIntegral.integral_finsetSum]
  · have hsum_split : ∀ n ∈ Finset.Icc 0 (frobeniusBound c d),
        (∫ θ in (0 : ℝ)..1, ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c, e_diff n x y θ) =
          ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c, ∫ θ in (0 : ℝ)..1, e_diff n x y θ := by
      intro n _
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]; exact fun y _ ↦ hint_prod n x y
      · intro x _
        exact (by fun_prop : Continuous fun θ : ℝ ↦
          ∑ y ∈ Finset.Icc 0 c, e_diff n x y θ).intervalIntegrable 0 1
    rw [Finset.sum_congr rfl hsum_split]
    have hinner : ∀ n ∈ Finset.Icc 0 (frobeniusBound c d),
        ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c, ∫ θ in (0 : ℝ)..1, e_diff n x y θ =
        if n ∈ repFinset c d then (1 : ℂ) else 0 := by
      intro n hn
      have hterm : ∀ x y, ∫ θ in (0 : ℝ)..1, e_diff n x y θ =
          if c * x + d * y = n then (1 : ℂ) else 0 := fun x y ↦ by
        dsimp only [e_diff]; rw [integral_zero_one_stdExp_intCast ((n : ℤ) - (c * x + d * y : ℕ))]
        by_cases hxy : c * x + d * y = n
        · simp only [hxy, sub_self, ↓reduceIte]
        · have hz : (n : ℤ) - (c * x + d * y : ℕ) ≠ 0 := by omega
          simp only [hz, ↓reduceIte, hxy]
      simp_rw [hterm]
      by_cases hmem : n ∈ repFinset c d
      · simp only [hmem, ↓reduceIte]
        have hn_le : n ≤ frobeniusBound c d := ((mem_repFinset_iff hcp hdp).mp hmem).1
        obtain ⟨x₀, y₀, hxy₀⟩ := ((mem_repFinset_iff hcp hdp).mp hmem).2
        have hbd := rep_bounds_of_le_frobeniusBound hcp hdp hn_le hxy₀
        have hx₀_mem : x₀ ∈ Finset.Icc 0 d := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbd.1.le⟩
        have hy₀_mem : y₀ ∈ Finset.Icc 0 c := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hbd.2.le⟩
        have hlt : n < c * d := by
          have hmul : 1 ≤ c * d := Nat.mul_pos hcp hdp
          rw [frobeniusBound_def] at hn_le; omega
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single y₀]
          · simp [hxy₀]
          · intro y _ hyne; simp [show c * x₀ + d * y ≠ n from
              fun heq ↦ hyne (unique_rep_of_lt_mul hcop hlt heq hxy₀).2]
          · intro hy0; exact absurd hy₀_mem hy0
        · intro x _ hxne
          exact Finset.sum_eq_zero fun y _ ↦ by
            simp [show c * x + d * y ≠ n from
              fun heq ↦ hxne (unique_rep_of_lt_mul hcop hlt heq hxy₀).1]
        · intro hx0; exact absurd hx₀_mem hx0
      · simp only [hmem, ↓reduceIte]
        exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ by
          simp [show c * x + d * y ≠ n from
            fun heq ↦ hmem ((mem_repFinset_iff hcp hdp).mpr ⟨(Finset.mem_Icc.mp hn).2, x, y, heq⟩)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    have hs_eq : (Finset.Icc 0 (frobeniusBound c d)).filter (· ∈ repFinset c d) =
        repFinset c d := by
      ext n; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Nat.zero_le n, ((mem_repFinset_iff hcp hdp).mp h).1⟩, h⟩⟩
    rw [hs_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_repFinset_eq_half_real hc (by omega : 1 < d) hcop
  · intro n _
    exact (by fun_prop : Continuous fun θ : ℝ ↦
      ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c, e_diff n x y θ).intervalIntegrable 0 1

/-! ### 2. Prime Exponential Sum Approximation -/

/-- Difference expansion:
$f(\theta) - \sum_{0 \le n \le g_{c,d}} e(n\theta) =
\sum_{0 \le n \le g_{c,d}} (\Lambda(n) - 1)\, e(n\theta)$. -/
theorem frobeniusPrimeExpSum_sub_majorExpSum_eq_sum_rho (c d : ℕ) (θ : ℝ) :
    frobeniusPrimeExpSum c d θ - majorExpSum c d θ =
      ∑ n ∈ Finset.Icc 0 (frobeniusBound c d),
        CircleMethod.stdExp ((n : ℝ) * θ) * ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ) := by
  rw [frobeniusPrimeExpSum_def, majorExpSum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast; ring

/-- Abel summation identity for
$f(\theta) - \sum_{0 \le n \le g_{c,d}} e(n\theta)$ in terms of $\psi(t) - (\lfloor t \rfloor + 1)$.
-/
theorem frobeniusPrimeExpSum_sub_majorExpSum_abel (c d : ℕ) (θ : ℝ) :
    frobeniusPrimeExpSum c d θ - majorExpSum c d θ =
      CircleMethod.stdExp ((frobeniusBound c d : ℝ) * θ) *
          ((Chebyshev.psi (frobeniusBound c d) - ((frobeniusBound c d : ℝ) + 1) : ℝ) : ℂ) -
        ∫ t in Set.Ioc (0 : ℝ) (frobeniusBound c d),
          (2 * Real.pi * Complex.I * θ * CircleMethod.stdExp (t * θ)) *
            ((Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1) : ℝ) : ℂ) := by
  rw [frobeniusPrimeExpSum_sub_majorExpSum_eq_sum_rho]
  let f : ℝ → ℂ := fun t ↦ CircleMethod.stdExp (t * θ)
  let seq : ℕ → ℂ := fun n ↦ ((ArithmeticFunction.vonMangoldt n - 1 : ℝ) : ℂ)
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f (2 * Real.pi * Complex.I * θ * CircleMethod.stdExp (t * θ)) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ ↦ x * θ) θ t := by
      simpa using (hasDerivAt_id t).mul_const θ
    refine ((CircleMethod.hasDerivAt_stdExp (t * θ)).scomp t hlin).congr_deriv ?_
    rw [Complex.real_smul]; ring
  have hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) (frobeniusBound c d), DifferentiableAt ℝ f t :=
    fun t _ ↦ (hf_deriv t).differentiableAt
  have hderiv_eq : deriv f =
      fun t : ℝ ↦ 2 * Real.pi * Complex.I * θ * CircleMethod.stdExp (t * θ) :=
    funext fun t ↦ (hf_deriv t).deriv
  have hf_int : IntegrableOn (deriv f) (Set.Icc (0 : ℝ) (frobeniusBound c d)) := by
    rw [hderiv_eq]
    exact (by fun_prop : Continuous fun t : ℝ ↦
      2 * Real.pi * Complex.I * θ * CircleMethod.stdExp (t * θ)).continuousOn.integrableOn_compact
      isCompact_Icc
  have hsum_eq : ∀ t : ℝ,
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, seq k = ((Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1) : ℝ) : ℂ) := by
    intro t
    simp only [seq, Complex.ofReal_sub, Finset.sum_sub_distrib, ← Complex.ofReal_sum,
      ← Chebyshev.psi_eq_sum_Icc]
    simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.sub_zero,
      Nat.cast_add, Nat.cast_one]
  have habel := sum_mul_eq_sub_integral_mul' seq (frobeniusBound c d) hf_diff hf_int
  change ∑ k ∈ Finset.Icc 0 (frobeniusBound c d), f k * seq k = _ at habel
  rw [habel, hderiv_eq]
  have htop := hsum_eq (frobeniusBound c d)
  rw [Nat.floor_natCast] at htop
  rw [htop]
  congr 1
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [hsum_eq t]

private lemma sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Real.sqrt x ≤ Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  set s : ℝ := Real.sqrt (Real.log x)
  have hs_sq : s ^ 2 = Real.log x := Real.sq_sqrt (Real.log_nonneg hx)
  have hlhs : Real.sqrt x = Real.exp (s ^ 2 / 2) := by
    rw [hs_sq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; congr 1; ring
  have hrhs : Real.exp (c ^ 2 / 2) * x * Real.exp (-c * s) =
      Real.exp (c ^ 2 / 2 + s ^ 2 - c * s) := by
    conv_lhs => rw [← Real.exp_log hx_pos, ← hs_sq]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hlhs, hrhs]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (s - c)])

private lemma abs_psi_sub_floor_add_one_le {c_pnt C_pnt : ℝ} (hc_pnt : 0 < c_pnt)
    (hC_pnt : 0 < C_pnt)
    (hpsi : ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C_pnt * x * Real.exp (-c_pnt * Real.sqrt (Real.log x)))
    {g : ℕ} (hg3 : 3 ≤ g) {t : ℝ} (ht0 : 0 ≤ t) (htg : t ≤ g) :
    |Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1)| ≤
      (C_pnt + 2) * Real.exp ((min (c_pnt / 2) (1 / 4)) ^ 2 / 2) * (g : ℝ) *
        Real.exp (-min (c_pnt / 2) (1 / 4) * Real.sqrt (Real.log g)) := by
  set κ₁ : ℝ := min (c_pnt / 2) (1 / 4)
  set E : ℝ := Real.exp (-κ₁ * Real.sqrt (Real.log g))
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
  have hE_pos : 0 < E := Real.exp_pos _
  have hsqrt_g : Real.sqrt g ≤ Real.exp (κ₁ ^ 2 / 2) * g * E :=
    sqrt_le_exp_mul_self_mul_exp_neg_sqrt_log κ₁ hg1
  have h1_le_sqrt : 1 ≤ Real.sqrt g := Real.one_le_sqrt.mpr hg1
  have h1_le_E : 1 ≤ Real.exp (κ₁ ^ 2 / 2) := Real.one_le_exp (by positivity)
  rcases lt_or_ge t 2 with ht2 | ht2
  · have hfl_lt : ⌊t⌋₊ < 2 := (Nat.floor_lt ht0).mpr ht2
    have hfl1 : (⌊t⌋₊ : ℝ) ≤ 1 := by exact_mod_cast (by omega : ⌊t⌋₊ ≤ 1)
    have habs : |Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1)| ≤ 2 := by
      rw [Chebyshev.psi_eq_zero_of_lt_two ht2, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    have h2_le : 2 ≤ 2 * (Real.exp (κ₁ ^ 2 / 2) * g * E) := by nlinarith [h1_le_sqrt, hsqrt_g]
    nlinarith [mul_pos hg_pos hE_pos, Real.exp_pos (κ₁ ^ 2 / 2)]
  · have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have hfl_gt : t - 1 < (⌊t⌋₊ : ℝ) := Nat.sub_one_lt_floor t
    have hfl_abs : |t - ((⌊t⌋₊ : ℝ) + 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1)| ≤ |Chebyshev.psi t - t| + 1 := by
      rw [show Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1) =
          (Chebyshev.psi t - t) + (t - ((⌊t⌋₊ : ℝ) + 1)) by ring]
      linarith [abs_add_le (Chebyshev.psi t - t) (t - ((⌊t⌋₊ : ℝ) + 1))]
    rcases le_or_gt t (Real.sqrt g) with htsq | hsqt
    · have hexp_le1 : Real.exp (-c_pnt * Real.sqrt (Real.log t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log t)])
      have hpsit : |Chebyshev.psi t - t| ≤ C_pnt * Real.sqrt g := by
        calc |Chebyshev.psi t - t|
            ≤ C_pnt * t * Real.exp (-c_pnt * Real.sqrt (Real.log t)) := hpsi t ht2
          _ ≤ C_pnt * t * 1 := by gcongr
          _ = C_pnt * t := mul_one _
          _ ≤ C_pnt * Real.sqrt g := by gcongr
      have hsum_le : |Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1)| ≤ (C_pnt + 1) * Real.sqrt g := by
        linarith
      have hsq_le := hsum_le.trans (mul_le_mul_of_nonneg_left hsqrt_g (by positivity))
      nlinarith [mul_pos hg_pos hE_pos, Real.exp_pos (κ₁ ^ 2 / 2)]
    · have hlog_half : Real.log g / 4 ≤ Real.log t := by
        have hlog_sq : Real.log g / 2 ≤ Real.log t := by
          have hsqrt_log : Real.log (Real.sqrt g) = Real.log g / 2 := by
            rw [Real.sqrt_eq_rpow, Real.log_rpow hg_pos]; ring
          rw [← hsqrt_log]
          exact Real.log_le_log (Real.sqrt_pos.mpr hg_pos) hsqt.le
        linarith [Real.log_nonneg hg1]
      have hsqrt_log_cmp : Real.sqrt (Real.log g) / 2 ≤ Real.sqrt (Real.log t) := by
        calc Real.sqrt (Real.log g) / 2
            = Real.sqrt (Real.log g / 4) := by
              rw [Real.sqrt_div (Real.log_nonneg hg1),
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt hlog_half
      have hexp_cmp : Real.exp (-c_pnt * Real.sqrt (Real.log t)) ≤ E := by
        dsimp only [E]; refine Real.exp_le_exp.mpr ?_
        have hle : κ₁ ≤ c_pnt / 2 := min_le_left _ _
        nlinarith [mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (Real.log g))]
      have hpsit : |Chebyshev.psi t - t| ≤ C_pnt * (g : ℝ) * E := (hpsi t ht2).trans (by gcongr)
      have h1_le_exp_term : 1 ≤ Real.exp (κ₁ ^ 2 / 2) * (g : ℝ) * E :=
        h1_le_sqrt.trans hsqrt_g
      have hC_le : C_pnt * (g : ℝ) * E ≤ C_pnt * Real.exp (κ₁ ^ 2 / 2) * (g : ℝ) * E := by
        calc C_pnt * (g : ℝ) * E = 1 * (C_pnt * (g : ℝ) * E) := (one_mul _).symm
          _ ≤ Real.exp (κ₁ ^ 2 / 2) * (C_pnt * (g : ℝ) * E) :=
              mul_le_mul_of_nonneg_right h1_le_E (by positivity)
          _ = C_pnt * Real.exp (κ₁ ^ 2 / 2) * (g : ℝ) * E := by ring
      linarith

/-- Uniform major-arc approximation for $f(\theta)$: there exist absolute
constants $\kappa_1, C > 0$ such that for all coprime $1 < c < d$ with $(c, d) \neq (2, 3)$ and
all $\theta \in \mathbb{R}$,
$\|f(\theta) - \sum_{0 \le n \le g_{c,d}} e(n\theta)\| \le
C\, g_{c,d}\,(1 + |\theta| g_{c,d}) \exp(-\kappa_1 \sqrt{\log g_{c,d}})$. -/
theorem exists_norm_frobeniusPrimeExpSum_sub_majorExpSum_le :
    ∃ κ₁ C : ℝ, 0 < κ₁ ∧ 0 < C ∧ ∀ (c d : ℕ) (θ : ℝ),
      1 < c → c < d → Nat.Coprime c d → ¬ (c = 2 ∧ d = 3) →
        ‖frobeniusPrimeExpSum c d θ - majorExpSum c d θ‖ ≤
          C * (frobeniusBound c d : ℝ) * (1 + |θ| * frobeniusBound c d) *
            Real.exp (-κ₁ * Real.sqrt (Real.log (frobeniusBound c d))) := by
  obtain ⟨c_pnt, C_pnt, hc_pnt, hC_pnt, hpsi⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  set κ₁ : ℝ := min (c_pnt / 2) (1 / 4)
  set K₀ : ℝ := (C_pnt + 2) * Real.exp (κ₁ ^ 2 / 2)
  set C : ℝ := 2 * Real.pi * K₀
  have hκ₁_pos : 0 < κ₁ := lt_min (half_pos hc_pnt) (by norm_num)
  have hK₀_pos : 0 < K₀ := by positivity
  refine ⟨κ₁, C, hκ₁_pos, by positivity, fun c d θ hc hcd hcop hne ↦ ?_⟩
  set g : ℕ := frobeniusBound c d
  have hg3 : 3 ≤ g := three_le_frobeniusBound (by omega) hcd hcop hne
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  set E : ℝ := Real.exp (-κ₁ * Real.sqrt (Real.log g))
  have hE_pos : 0 < E := Real.exp_pos _
  have hrho_bd : ∀ t : ℝ, 0 ≤ t → t ≤ g →
      |Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1)| ≤ K₀ * (g : ℝ) * E := fun t ht0 htg ↦
    abs_psi_sub_floor_add_one_le hc_pnt hC_pnt hpsi hg3 ht0 htg
  rw [frobeniusPrimeExpSum_sub_majorExpSum_abel]
  let errInt : ℝ → ℂ := fun t ↦
    (2 * Real.pi * Complex.I * θ * CircleMethod.stdExp (t * θ)) *
      ((Chebyshev.psi t - ((⌊t⌋₊ : ℝ) + 1) : ℝ) : ℂ)
  have hterm1 :
      ‖CircleMethod.stdExp ((g : ℝ) * θ) *
          ((Chebyshev.psi g - ((g : ℝ) + 1) : ℝ) : ℂ)‖ ≤ K₀ * (g : ℝ) * E := by
    rw [norm_mul, CircleMethod.norm_stdExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbd := hrho_bd g hg_pos.le le_rfl
    rwa [Nat.floor_natCast] at hbd
  have hterm2 :
      ‖∫ t in Set.Ioc (0 : ℝ) g, errInt t‖ ≤
        (2 * Real.pi * K₀) * (g : ℝ) * (|θ| * (g : ℝ)) * E := by
    have hnorm_le : ∀ t ∈ Set.Ioc (0 : ℝ) g, ‖errInt t‖ ≤ 2 * Real.pi * |θ| * (K₀ * g * E) := by
      intro t ht
      rw [Set.mem_Ioc] at ht
      dsimp only [errInt]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hrho_bd t ht.1.le ht.2) (by positivity)
    have hbound := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top) hnorm_le
    rw [Real.volume_real_Ioc_of_le hg_pos.le, sub_zero] at hbound
    exact hbound.trans_eq (by ring)
  have hpi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hK_le : K₀ * (g : ℝ) * E ≤ (2 * Real.pi * K₀) * (g : ℝ) * E := by
    calc K₀ * (g : ℝ) * E = 1 * (K₀ * (g : ℝ) * E) := (one_mul _).symm
      _ ≤ (2 * Real.pi) * (K₀ * (g : ℝ) * E) := mul_le_mul_of_nonneg_right hpi_ge1 (by positivity)
      _ = (2 * Real.pi * K₀) * (g : ℝ) * E := by ring
  calc ‖CircleMethod.stdExp ((g : ℝ) * θ) *
          ((Chebyshev.psi g - ((g : ℝ) + 1) : ℝ) : ℂ) -
        ∫ t in Set.Ioc (0 : ℝ) g, errInt t‖
      ≤ ‖CircleMethod.stdExp ((g : ℝ) * θ) *
          ((Chebyshev.psi g - ((g : ℝ) + 1) : ℝ) : ℂ)‖ +
        ‖∫ t in Set.Ioc (0 : ℝ) g, errInt t‖ := norm_sub_le _ _
    _ ≤ K₀ * (g : ℝ) * E + (2 * Real.pi * K₀) * (g : ℝ) * (|θ| * (g : ℝ)) * E :=
        add_le_add hterm1 hterm2
    _ ≤ (2 * Real.pi * K₀) * (g : ℝ) * E +
        (2 * Real.pi * K₀) * (g : ℝ) * (|θ| * (g : ℝ)) * E := by linarith
    _ = C * (g : ℝ) * (1 + |θ| * g) * E := by dsimp only [C]; ring

/-! ### 3. Principal Major Arc Estimate -/

private lemma mul_add_one_le_seven_mul_frobeniusBound {c d : ℕ}
    (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3)) :
    ((d : ℝ) + 1) * ((c : ℝ) + 1) ≤ 7 * (frobeniusBound c d : ℝ) := by
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
  have h10 : (3 : ℝ) * ((c : ℝ) * d) ≤ 10 * (frobeniusBound c d : ℝ) := by
    exact_mod_cast three_mul_le_ten_mul_frobeniusBound hc hcd hcop hne
  have hsum : (c : ℝ) + d + 1 ≤ (c : ℝ) * d := by nlinarith
  linarith

private lemma norm_integral_tail_majorExpSum_mul_pair_le {c d Q : ℕ}
    (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) (hne : ¬ (c = 2 ∧ d = 3))
    (hQ : 1 ≤ Q) (hQlt : (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ))
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ‖∫ θ in ((Q : ℝ) / frobeniusBound c d)..(1 / 2 : ℝ),
        majorExpSum c d (s * θ) * frobeniusPairExpSum c d (-(s * θ))‖ ≤
      8000 * ((frobeniusBound c d : ℝ) / Q * (Real.log (frobeniusBound c d)) ^ 2) := by
  set g : ℕ := frobeniusBound c d
  set r : ℝ := (Q : ℝ) / g
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (frobeniusBound_pos hc hcd)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hr_pos : 0 < r := div_pos hQ_pos hg_pos
  have h2Q_lt_g : 2 * Q < g := by
    have hcube := two_mul_cube_lt_frobeniusBound hQlt
    have hQ_le_cube : Q ≤ Q ^ 3 := Nat.le_self_pow (by norm_num) Q
    omega
  have hr_lt_half : r < 1 / 2 := by
    dsimp only [r]; rw [div_lt_div_iff₀ hg_pos two_pos]
    have h2QR : 2 * (Q : ℝ) < g := by exact_mod_cast h2Q_lt_g
    linarith
  have hcap_int : ∀ a b : ℝ, IntervalIntegrable
      (fun θ ↦ Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ)) volume a b := by
    intro a b
    have hmeas : Measurable
        (fun θ ↦ Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ)) :=
      ((measurable_expSumCap d).comp (measurable_const.mul measurable_id)).mul
        ((measurable_expSumCap c).comp (measurable_const.mul measurable_id))
    refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound measure_Ioc_lt_top
      hmeas.aestronglyMeasurable ((d : ℝ) * c) (Filter.Eventually.of_forall fun θ ↦ ?_))
    have h1_nn : 0 ≤ Real.expSumCap d ((c : ℝ) * θ) := Real.expSumCap_nonneg (Nat.cast_nonneg d) _
    have h2_nn : 0 ≤ Real.expSumCap c ((d : ℝ) * θ) := Real.expSumCap_nonneg (Nat.cast_nonneg c) _
    rw [Real.norm_of_nonneg (mul_nonneg h1_nn h2_nn)]
    exact mul_le_mul (Real.expSumCap_le_left d _) (Real.expSumCap_le_left c _)
      h2_nn (Nat.cast_nonneg d)
  have hcap_tail :
      ∫ θ in r..(1 / 2 : ℝ),
          Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ) ≤
        1000 * (Real.log g) ^ 2 := by
    have hsplit_c := intervalIntegral.integral_add_adjacent_intervals
      (hcap_int 0 r) (hcap_int r (1 / 2 : ℝ))
    have hnn_c : 0 ≤ ∫ θ in (0 : ℝ)..r,
        Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ) :=
      intervalIntegral.integral_nonneg hr_pos.le fun θ _ ↦
        mul_nonneg (Real.expSumCap_nonneg (Nat.cast_nonneg d) _)
          (Real.expSumCap_nonneg (Nat.cast_nonneg c) _)
    have hhalf := integral_zero_half_expSumCap_mul_le hc hcd hcop hne
    linarith
  have hcont_s : Continuous
      (fun θ : ℝ ↦ majorExpSum c d (s * θ) * frobeniusPairExpSum c d (-(s * θ))) :=
    ((continuous_majorExpSum c d).comp (continuous_const.mul continuous_id)).mul
      ((continuous_frobeniusPairExpSum c d).comp (continuous_const.mul continuous_id).neg)
  have hle_norm :
      ‖∫ θ in r..(1 / 2 : ℝ), majorExpSum c d (s * θ) * frobeniusPairExpSum c d (-(s * θ))‖ ≤
        ∫ θ in r..(1 / 2 : ℝ), ‖majorExpSum c d (s * θ) * frobeniusPairExpSum c d (-(s * θ))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hr_lt_half.le
  have hpt : ∀ θ ∈ Set.Icc r (1 / 2 : ℝ),
      ‖majorExpSum c d (s * θ) * frobeniusPairExpSum c d (-(s * θ))‖ ≤
        (8 * (g : ℝ) / Q) *
          (Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ)) := by
    intro θ hθ
    rw [Set.mem_Icc] at hθ
    have hθ_pos : 0 < θ := hr_pos.trans_le hθ.1
    have hdist : Real.distInt θ = θ := distInt_eq_self_of_nonneg_of_le_half hθ_pos.le hθ.2
    have hdist_pos : 0 < Real.distInt θ := by rw [hdist]; exact hθ_pos
    have hcap_s_g : Real.expSumCap g (s * θ) = Real.expSumCap g θ := by
      rcases hs with rfl | rfl <;> simp [Real.expSumCap_neg_right]
    have hcap_s_c : Real.expSumCap d ((c : ℝ) * (s * θ)) = Real.expSumCap d ((c : ℝ) * θ) := by
      rcases hs with rfl | rfl <;> simp [mul_neg, Real.expSumCap_neg_right]
    have hcap_s_d : Real.expSumCap c ((d : ℝ) * (s * θ)) = Real.expSumCap c ((d : ℝ) * θ) := by
      rcases hs with rfl | rfl <;> simp [mul_neg, Real.expSumCap_neg_right]
    have hM : ‖majorExpSum c d (s * θ)‖ ≤ 2 * (g : ℝ) / Q := by
      calc ‖majorExpSum c d (s * θ)‖
          ≤ 2 * Real.expSumCap g (s * θ) :=
            norm_majorExpSum_le_cap (one_le_frobeniusBound hc hcd) (s * θ)
        _ = 2 * Real.expSumCap g θ := by rw [hcap_s_g]
        _ ≤ 2 * (Real.distInt θ)⁻¹ :=
            mul_le_mul_of_nonneg_left (Real.expSumCap_le_inv_distInt hdist_pos) zero_le_two
        _ = 2 * θ⁻¹ := by rw [hdist]
        _ ≤ 2 * r⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hr_pos hθ.1) zero_le_two
        _ = 2 * (g : ℝ) / Q := by dsimp only [r]; field_simp [hQ_pos.ne', hg_pos.ne']
    have hh : ‖frobeniusPairExpSum c d (-(s * θ))‖ ≤
        4 * Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ) := by
      have hcap := norm_frobeniusPairExpSum_neg_le_cap (c := c) (d := d)
        (by omega) (by omega) (s * θ)
      rwa [hcap_s_c, hcap_s_d] at hcap
    have hcap1_nn : 0 ≤ Real.expSumCap d ((c : ℝ) * θ) :=
      Real.expSumCap_nonneg (Nat.cast_nonneg d) _
    have hcap2_nn : 0 ≤ Real.expSumCap c ((d : ℝ) * θ) :=
      Real.expSumCap_nonneg (Nat.cast_nonneg c) _
    rw [norm_mul]
    calc ‖majorExpSum c d (s * θ)‖ * ‖frobeniusPairExpSum c d (-(s * θ))‖
        ≤ (2 * (g : ℝ) / Q) *
            (4 * Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ)) :=
          mul_le_mul hM hh (norm_nonneg _) (by positivity)
      _ = (8 * (g : ℝ) / Q) *
            (Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ)) := by ring
  have hmono := intervalIntegral.integral_mono_on hr_lt_half.le
    (hcont_s.norm.intervalIntegrable r (1 / 2 : ℝ))
    ((hcap_int r (1 / 2 : ℝ)).const_mul (8 * (g : ℝ) / Q)) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  calc ‖∫ θ in r..(1 / 2 : ℝ), majorExpSum c d (s * θ) * frobeniusPairExpSum c d (-(s * θ))‖
      ≤ (8 * (g : ℝ) / Q) * ∫ θ in r..(1 / 2 : ℝ),
          Real.expSumCap d ((c : ℝ) * θ) * Real.expSumCap c ((d : ℝ) * θ) := hle_norm.trans hmono
    _ ≤ (8 * (g : ℝ) / Q) * (1000 * (Real.log g) ^ 2) :=
        mul_le_mul_of_nonneg_left hcap_tail (by positivity)
    _ = 8000 * ((g : ℝ) / Q * (Real.log g) ^ 2) := by ring

/-- Principal major-arc integral estimate: there exist absolute constants
$\kappa_1, C > 0$ such that for all coprime $1 < c < d$ with $(c, d) \neq (2, 3)$ and all
$1 \le Q < (g_{c,d} / 2)^{1/3}$,
$\left\|\int_{-Q/g_{c,d}}^{Q/g_{c,d}} f(\theta)\,h(-\theta)\,d\theta - \frac{g_{c,d}}{2}\right\|
\le C\left(\frac{g_{c,d}}{Q}(\log g_{c,d})^2 +
g_{c,d} Q^2 \exp(-\kappa_1 \sqrt{\log g_{c,d}})\right)$. -/
theorem exists_norm_integral_one_sub_half_frobeniusBound_le :
    ∃ κ₁ C : ℝ, 0 < κ₁ ∧ 0 < C ∧ ∀ (c d Q : ℕ),
      1 < c → c < d → Nat.Coprime c d → ¬ (c = 2 ∧ d = 3) →
        1 ≤ Q → (Q : ℝ) < ((frobeniusBound c d : ℝ) / 2) ^ (1 / 3 : ℝ) →
        ‖(∫ θ in (-(Q : ℝ) / frobeniusBound c d)..((Q : ℝ) / frobeniusBound c d),
            frobeniusPrimeExpSum c d θ * frobeniusPairExpSum c d (-θ)) -
          ((frobeniusBound c d : ℝ) / 2 : ℂ)‖ ≤
          C * ((frobeniusBound c d : ℝ) / Q * (Real.log (frobeniusBound c d)) ^ 2 +
            (frobeniusBound c d : ℝ) * (Q : ℝ) ^ 2 *
              Real.exp (-κ₁ * Real.sqrt (Real.log (frobeniusBound c d)))) := by
  obtain ⟨κ₁, C₁, hκ₁_pos, hC₁_pos, hlem1⟩ :=
    exists_norm_frobeniusPrimeExpSum_sub_majorExpSum_le
  set C : ℝ := max 16001 (28 * C₁)
  refine ⟨κ₁, C, hκ₁_pos, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun c d Q hc hcd hcop hne hQ hQlt ↦ ?_⟩
  set g : ℕ := frobeniusBound c d
  set r : ℝ := (Q : ℝ) / g
  have hg3 : 3 ≤ g := three_le_frobeniusBound (by omega) hcd hcop hne
  have hg_pos : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hr_pos : 0 < r := div_pos hQ_pos hg_pos
  have h2Q_lt_g : 2 * Q < g := by
    have hcube := two_mul_cube_lt_frobeniusBound hQlt
    have hQ_le_cube : Q ≤ Q ^ 3 := Nat.le_self_pow (by norm_num) Q
    omega
  have hlog_gt1 : 1 < Real.log g :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three |>.trans_le
      (Real.log_le_log (by norm_num) (by exact_mod_cast hg3))
  have hlog_sq_ge1 : 1 ≤ (Real.log g) ^ 2 := one_le_pow₀ hlog_gt1.le
  set E : ℝ := Real.exp (-κ₁ * Real.sqrt (Real.log g))
  have hE_nn : 0 ≤ E := (Real.exp_pos _).le
  set F : ℝ → ℂ := fun θ ↦ frobeniusPrimeExpSum c d θ * frobeniusPairExpSum c d (-θ)
  set G : ℝ → ℂ := fun θ ↦ majorExpSum c d θ * frobeniusPairExpSum c d (-θ)
  have hF_cont : Continuous F :=
    (continuous_frobeniusPrimeExpSum c d).mul
      ((continuous_frobeniusPairExpSum c d).comp continuous_neg)
  have hG_cont : Continuous G :=
    (continuous_majorExpSum c d).mul
      ((continuous_frobeniusPairExpSum c d).comp continuous_neg)
  have hsplit_FG :
      ∫ θ in (-r)..r, F θ =
        (∫ θ in (-r)..r, G θ) + ∫ θ in (-r)..r, (F θ - G θ) := by
    have hintG : IntervalIntegrable G volume (-r) r := hG_cont.intervalIntegrable (-r) r
    have hintFG : IntervalIntegrable (fun θ ↦ F θ - G θ) volume (-r) r :=
      (hF_cont.sub hG_cont).intervalIntegrable (-r) r
    rw [← intervalIntegral.integral_add hintG hintFG]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hR_bound : ‖∫ θ in (-r)..r, (F θ - G θ)‖ ≤ 28 * C₁ * (g : ℝ) * (Q : ℝ) ^ 2 * E := by
    have hle_norm : ‖∫ θ in (-r)..r, (F θ - G θ)‖ ≤ ∫ θ in (-r)..r, ‖F θ - G θ‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    have hpt : ∀ θ ∈ Set.Icc (-r) r, ‖F θ - G θ‖ ≤ 14 * C₁ * (g : ℝ) ^ 2 * (Q : ℝ) * E := by
      intro θ hθ; rw [Set.mem_Icc] at hθ
      have hsub : F θ - G θ = (frobeniusPrimeExpSum c d θ - majorExpSum c d θ) *
          frobeniusPairExpSum c d (-θ) := by dsimp only [F, G]; ring
      rw [hsub, norm_mul]
      have hθg : 1 + |θ| * g ≤ 2 * (Q : ℝ) := by
        have hmul : |θ| * g ≤ Q := by
          calc |θ| * g ≤ r * g := mul_le_mul_of_nonneg_right (abs_le.mpr hθ) hg_pos.le
            _ = Q := by dsimp only [r]; field_simp [hg_pos.ne']
        have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
        linarith
      have h1' : ‖frobeniusPrimeExpSum c d θ - majorExpSum c d θ‖ ≤
          C₁ * (g : ℝ) * (2 * Q) * E := (hlem1 c d θ hc hcd hcop hne).trans (by gcongr)
      have hh : ‖frobeniusPairExpSum c d (-θ)‖ ≤ 7 * (g : ℝ) :=
        (norm_frobeniusPairExpSum_le c d (-θ)).trans
          (mul_add_one_le_seven_mul_frobeniusBound hc hcd hcop hne)
      exact (mul_le_mul h1' hh (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hint_norm : IntervalIntegrable (fun θ ↦ ‖F θ - G θ‖) volume (-r) r :=
      (hF_cont.sub hG_cont).norm.intervalIntegrable (-r) r
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint_norm
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hcalc : (r - -r) * (14 * C₁ * (g : ℝ) ^ 2 * (Q : ℝ) * E) =
        28 * C₁ * (g : ℝ) * (Q : ℝ) ^ 2 * E := by dsimp only [r]; field_simp [hg_pos.ne']; ring
    linarith
  have hG_per : Function.Periodic G 1 := by
    intro θ; dsimp only [G]
    rw [majorExpSum_periodic c d θ, show -(θ + 1) = -θ - 1 by ring]
    have hper : frobeniusPairExpSum c d (-θ - 1) = frobeniusPairExpSum c d (-θ) := by
      have h1 := (frobeniusPairExpSum_periodic c d (-θ - 1)).symm
      simpa [sub_add_cancel] using h1
    rw [hper]
  have hG_half : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G θ = (((g : ℝ) + 1) / 2 : ℂ) := by
    have hshift := hG_per.intervalIntegral_add_eq 0 (-(1 / 2 : ℝ))
    rw [zero_add, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
    rw [← hshift]; exact integral_zero_one_majorExpSum_mul_pair hc hcd hcop
  have hG_split :
      ∫ θ in (-r)..r, G θ =
        (∫ θ in (-(1 / 2 : ℝ))..(1 / 2 : ℝ), G θ) -
          (∫ θ in (-(1 / 2 : ℝ))..(-r), G θ) - (∫ θ in r..(1 / 2 : ℝ), G θ) := by
    have hintG : ∀ a b : ℝ, IntervalIntegrable G volume a b :=
      fun a b ↦ hG_cont.intervalIntegrable a b
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hintG (-(1 / 2 : ℝ)) (-r)) (hintG (-r) r)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hintG (-(1 / 2 : ℝ)) r) (hintG r (1 / 2 : ℝ))
    rw [← h1] at h2
    linear_combination h2
  have hR2_bound : ‖∫ θ in r..(1 / 2 : ℝ), G θ‖ ≤ 8000 * ((g : ℝ) / Q * (Real.log g) ^ 2) := by
    simpa [G, one_mul] using
      norm_integral_tail_majorExpSum_mul_pair_le hc hcd hcop hne hQ hQlt 1 (Or.inl rfl)
  have hR1_bound :
      ‖∫ θ in (-(1 / 2 : ℝ))..(-r), G θ‖ ≤ 8000 * ((g : ℝ) / Q * (Real.log g) ^ 2) := by
    have hcomp : ∫ θ in (-(1 / 2 : ℝ))..(-r), G θ = ∫ θ in r..(1 / 2 : ℝ), G (-θ) :=
      (intervalIntegral.integral_comp_neg G).symm
    rw [hcomp]
    simpa [G, neg_one_mul] using
      norm_integral_tail_majorExpSum_mul_pair_le hc hcd hcop hne hQ hQlt (-1) (Or.inr rfl)
  have hhalf_le : ‖((1 / 2 : ℝ) : ℂ)‖ ≤ (g : ℝ) / Q * (Real.log g) ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h1_le_gQ : 1 ≤ (g : ℝ) / Q :=
      (one_le_div hQ_pos).mpr (by exact_mod_cast (by omega : Q ≤ g))
    nlinarith
  have hneg_r : -(Q : ℝ) / (g : ℝ) = -r := by dsimp only [r]; ring
  have hdiff_eq :
      (∫ θ in (-r)..r, F θ) - ((g : ℝ) / 2 : ℂ) =
        ((1 / 2 : ℝ) : ℂ) - (∫ θ in (-(1 / 2 : ℝ))..(-r), G θ) -
          (∫ θ in r..(1 / 2 : ℝ), G θ) + ∫ θ in (-r)..r, (F θ - G θ) := by
    rw [hsplit_FG, hG_split, hG_half]; push_cast; ring
  rw [hneg_r, hdiff_eq]
  have htri :
      ‖((1 / 2 : ℝ) : ℂ) - (∫ θ in (-(1 / 2 : ℝ))..(-r), G θ) -
          (∫ θ in r..(1 / 2 : ℝ), G θ) + ∫ θ in (-r)..r, (F θ - G θ)‖ ≤
        ‖((1 / 2 : ℝ) : ℂ)‖ + ‖∫ θ in (-(1 / 2 : ℝ))..(-r), G θ‖ +
          ‖∫ θ in r..(1 / 2 : ℝ), G θ‖ + ‖∫ θ in (-r)..r, (F θ - G θ)‖ := by
    have h1 := norm_add_le
      (((1 / 2 : ℝ) : ℂ) - (∫ θ in (-(1 / 2 : ℝ))..(-r), G θ) - ∫ θ in r..(1 / 2 : ℝ), G θ)
      (∫ θ in (-r)..r, (F θ - G θ))
    have h2 := norm_sub_le
      (((1 / 2 : ℝ) : ℂ) - ∫ θ in (-(1 / 2 : ℝ))..(-r), G θ) (∫ θ in r..(1 / 2 : ℝ), G θ)
    have h3 := norm_sub_le ((1 / 2 : ℝ) : ℂ) (∫ θ in (-(1 / 2 : ℝ))..(-r), G θ)
    linarith
  have h1 : (16001 : ℝ) ≤ C := le_max_left _ _
  have h2 : 28 * C₁ ≤ C := le_max_right _ _
  have hA_nn : 0 ≤ (g : ℝ) / Q * (Real.log g) ^ 2 := by positivity
  have hB_nn : 0 ≤ (g : ℝ) * (Q : ℝ) ^ 2 * E := by positivity
  nlinarith

/-! ### 4. Higher-Denominator Major Arcs -/

private lemma expSumCap_mul_add_div_le {Y m a q : ℕ} {θ : ℝ}
    (hq : 1 ≤ q) (hndvd : ¬ q ∣ m) (hcop : Nat.Coprime a q)
    (hmθ : Real.distInt ((m : ℝ) * θ) ≤ 1 / (2 * (q : ℝ))) :
    Real.expSumCap Y ((m : ℝ) * ((a : ℝ) / q + θ)) ≤ 2 * (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hhalf_pos : (0 : ℝ) < 1 / (2 * (q : ℝ)) := by positivity
  have hndvd_ma : ¬ q ∣ m * a := fun hdvd ↦ hndvd (hcop.symm.dvd_of_dvd_mul_right hdvd)
  have hdist_ma : 1 / (q : ℝ) ≤ Real.distInt (((m * a : ℕ) : ℝ) / q) :=
    inv_natCast_le_distInt_div hq (Int.ofNat_dvd.not.mpr hndvd_ma)
  have hsplit : (((m * a : ℕ) : ℝ) / q) = (m : ℝ) * ((a : ℝ) / q + θ) + (-(m : ℝ) * θ) := by
    push_cast; ring
  have htri : Real.distInt (((m * a : ℕ) : ℝ) / q) ≤
      Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ)) + Real.distInt ((m : ℝ) * θ) := by
    rw [hsplit]
    exact (Real.distInt_add_le _ _).trans_eq (by
      rw [show -(m : ℝ) * θ = -((m : ℝ) * θ) by ring, Real.distInt_neg])
  have hq_half : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by ring
  have hdist_lb : 1 / (2 * (q : ℝ)) ≤ Real.distInt ((m : ℝ) * ((a : ℝ) / q + θ)) := by linarith
  refine (Real.expSumCap_le_inv_distInt (hhalf_pos.trans_le hdist_lb)).trans ?_
  simpa [one_div] using one_div_le_one_div_of_le hhalf_pos hdist_lb

private lemma norm_frobeniusPairExpSum_neg_majorArc_le {c d Q q a : ℕ}
    (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d)
    (hq2 : 2 ≤ q) (hcop_aq : Nat.Coprime a q) (h2dQ : 2 * d * Q ≤ frobeniusBound c d)
    {θ : ℝ} (hθ : |θ| ≤ (Q : ℝ) / ((q : ℝ) * frobeniusBound c d)) :
    ‖frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)‖ ≤ 8 * (q : ℝ) * (d : ℝ) := by
  set g : ℕ := frobeniusBound c d
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (frobeniusBound_pos hc hcd)
  have h2dQ_R : 2 * (d : ℝ) * Q ≤ g := by exact_mod_cast h2dQ
  have h2cQ_R : 2 * (c : ℝ) * Q ≤ g := by
    have hcdR : (c : ℝ) ≤ d := by exact_mod_cast hcd.le
    nlinarith [show (0 : ℝ) ≤ Q by positivity]
  have hdist_mul_le : ∀ m : ℕ, 2 * (m : ℝ) * Q ≤ g →
      Real.distInt ((m : ℝ) * θ) ≤ 1 / (2 * (q : ℝ)) := fun m hm ↦ by
    refine (Real.distInt_le_abs_sub_int ((m : ℝ) * θ) 0).trans ?_
    rw [Int.cast_zero, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    calc (m : ℝ) * |θ|
        ≤ (m : ℝ) * ((Q : ℝ) / ((q : ℝ) * g)) := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg m)
      _ = ((m : ℝ) * Q) / ((q : ℝ) * g) := by ring
      _ ≤ ((g : ℝ) / 2) / ((q : ℝ) * g) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne', hg_pos.ne']
  have hdiv_not : ¬ q ∣ c ∨ ¬ q ∣ d := by
    by_contra hboth; push Not at hboth
    have hdvd1 : q ∣ Nat.gcd c d := Nat.dvd_gcd hboth.1 hboth.2
    rw [hcop.gcd_eq_one] at hdvd1
    have := Nat.le_of_dvd one_pos hdvd1; omega
  let α : ℝ := (a : ℝ) / q + θ
  rw [show -((a : ℝ) / q) - θ = -α by dsimp only [α]; ring]
  have hcap := norm_frobeniusPairExpSum_neg_le_cap (by omega : 1 ≤ c) (by omega : 1 ≤ d) α
  rcases hdiv_not with hndvd_c | hndvd_d
  · have hcap_d := expSumCap_mul_add_div_le (Y := d) (by omega) hndvd_c hcop_aq
      (hdist_mul_le c h2cQ_R)
    have hcap_c : Real.expSumCap c ((d : ℝ) * α) ≤ d :=
      (Real.expSumCap_le_left c _).trans (by exact_mod_cast hcd.le)
    have hnn_c : 0 ≤ Real.expSumCap c ((d : ℝ) * α) := Real.expSumCap_nonneg (Nat.cast_nonneg c) _
    exact hcap.trans ((by gcongr : 4 * Real.expSumCap d ((c : ℝ) * α) *
      Real.expSumCap c ((d : ℝ) * α) ≤ 4 * (2 * (q : ℝ)) * d).trans_eq (by ring))
  · have hcap_c := expSumCap_mul_add_div_le (Y := c) (by omega) hndvd_d hcop_aq
      (hdist_mul_le d h2dQ_R)
    have hcap_d : Real.expSumCap d ((c : ℝ) * α) ≤ d := Real.expSumCap_le_left d _
    have hnn_c : 0 ≤ Real.expSumCap c ((d : ℝ) * α) := Real.expSumCap_nonneg (Nat.cast_nonneg c) _
    exact hcap.trans ((by gcongr : 4 * Real.expSumCap d ((c : ℝ) * α) *
      Real.expSumCap c ((d : ℝ) * α) ≤ 4 * (d : ℝ) * (2 * (q : ℝ))).trans_eq (by ring))

private lemma two_mul_d_mul_Q_le_frobeniusBound {c d Q : ℕ} (hc : 1 < c) (hcd : c < d)
    (hQ2 : 2 ≤ Q) (hQc : (Q : ℝ) < (c : ℝ) ^ (1 / 3 : ℝ)) :
    2 * d * Q ≤ frobeniusBound c d := by
  have hQc3 : (Q : ℝ) ^ 3 < (c : ℝ) := by
    have hpow := pow_lt_pow_left₀ hQc (Nat.cast_nonneg Q) (by norm_num : 3 ≠ 0)
    have hrw : ((c : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (c : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg c)]; norm_num
    linarith
  have hQcN : Q ^ 3 < c := by exact_mod_cast hQc3
  have hc9 : 9 ≤ c := by have h23 : 2 ^ 3 ≤ Q ^ 3 := Nat.pow_le_pow_left hQ2 3; omega
  have h2Q_le : 2 * Q ≤ c - 2 := by
    have h3 : 8 * (c : ℤ) < ((c : ℤ) - 2) ^ 3 := by
      have hcZ : (9 : ℤ) ≤ c := by exact_mod_cast hc9
      have hsq : (81 : ℤ) ≤ (c : ℤ) ^ 2 := by nlinarith
      nlinarith
    have h8c : (2 * Q) ^ 3 < (c - 2) ^ 3 := by
      have h3N : 8 * c < (c - 2) ^ 3 := by zify [show 2 ≤ c by omega]; exact h3
      have h1 : (2 * Q) ^ 3 = 8 * Q ^ 3 := by ring
      omega
    by_contra hlt; push Not at hlt
    have hpow : (c - 2) ^ 3 ≤ (2 * Q) ^ 3 := Nat.pow_le_pow_left hlt.le 3
    omega
  have h1 : 2 * d * Q ≤ d * (c - 2) :=
    (show 2 * d * Q = d * (2 * Q) by ring).symm ▸ Nat.mul_le_mul_left d h2Q_le
  have h2 : d * (c - 2) ≤ frobeniusBound c d := by
    have hg_eq := frobeniusBound_cast_real hc (by omega : 1 < d)
    have hcR : (9 : ℝ) ≤ c := by exact_mod_cast hc9
    have hdR : (c : ℝ) + 1 ≤ d := by exact_mod_cast hcd
    have hcast : ((d * (c - 2) : ℕ) : ℝ) ≤ (frobeniusBound c d : ℝ) := by
      push_cast [show 2 ≤ c by omega]; nlinarith
    exact_mod_cast hcast
  exact h1.trans h2

/-- Higher-denominator major-arc bound: for coprime $1 < c < d$ and
$1 \le Q < c^{1/3}$,
$\left\|\sum_{2 \le q \le Q} \sum_{\substack{1 \le a \le q \\ (a, q) = 1}}
\int_{|\theta| \le Q / (qg_{c,d})} f(a/q + \theta)\,h(-a/q - \theta)\,d\theta\right\|
\le 96\, d\, Q^3$. -/
theorem norm_sum_majorArcs_ge_two_le {c d Q : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hQ : 1 ≤ Q) (hQc : (Q : ℝ) < (c : ℝ) ^ (1 / 3 : ℝ)) :
    ‖∑ q ∈ Finset.Icc 2 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ∫ θ in (-(Q : ℝ) / ((q : ℝ) * frobeniusBound c d))..
            ((Q : ℝ) / ((q : ℝ) * frobeniusBound c d)),
          frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
            frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)‖ ≤
      96 * (d : ℝ) * (Q : ℝ) ^ 3 := by
  rcases eq_or_lt_of_le hQ with rfl | hQ2
  · simp
  · set g : ℕ := frobeniusBound c d
    have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr (frobeniusBound_pos hc hcd)
    have h2dQ : 2 * d * Q ≤ g := two_mul_d_mul_Q_le_frobeniusBound hc hcd hQ2 hQc
    have hlog4_le6 : Real.log 4 + 4 ≤ 6 := by
      have hexp : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hpsi_le : Chebyshev.psi g ≤ 6 * (g : ℝ) :=
      (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg g)).trans
        (mul_le_mul_of_nonneg_right hlog4_le6 hg_pos.le)
    let term : ℕ → ℕ → ℂ := fun q a ↦
      ∫ θ in (-(Q : ℝ) / ((q : ℝ) * g))..((Q : ℝ) / ((q : ℝ) * g)),
        frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
          frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)
    have hterm_bd : ∀ q ∈ Finset.Icc 2 Q,
        ∀ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ‖term q a‖ ≤ 96 * (d : ℝ) * (Q : ℝ) := by
      intro q hq a ha
      rw [Finset.mem_Icc] at hq; rw [Finset.mem_filter, Finset.mem_Icc] at ha
      set r_q : ℝ := (Q : ℝ) / ((q : ℝ) * g)
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      have hneg_le : -r_q ≤ r_q := neg_le_self (by positivity)
      dsimp only [term]
      rw [show -(Q : ℝ) / ((q : ℝ) * g) = -r_q by dsimp only [r_q]; ring]
      have hcont : Continuous (fun θ : ℝ ↦
          frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
            frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)) :=
        ((continuous_frobeniusPrimeExpSum c d).comp (continuous_const.add continuous_id)).mul
          ((continuous_frobeniusPairExpSum c d).comp (continuous_const.sub continuous_id))
      have hle_norm :
          ‖∫ θ in (-r_q)..r_q,
              frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
                frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)‖ ≤
            ∫ θ in (-r_q)..r_q,
              ‖frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
                frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hneg_le
      have hpt : ∀ θ ∈ Set.Icc (-r_q) r_q,
          ‖frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
            frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)‖ ≤
            (6 * (g : ℝ)) * (8 * (q : ℝ) * (d : ℝ)) := fun θ hθ ↦ by
        rw [Set.mem_Icc, ← abs_le] at hθ; rw [norm_mul]
        exact mul_le_mul ((norm_frobeniusPrimeExpSum_le_psi c d _).trans hpsi_le)
          (norm_frobeniusPairExpSum_neg_majorArc_le hc hcd hcop hq.1 ha.2 h2dQ hθ)
          (norm_nonneg _) (by positivity)
      have hint_norm : IntervalIntegrable (fun θ : ℝ ↦
          ‖frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
            frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)‖) volume (-r_q) r_q :=
        hcont.norm.intervalIntegrable (-r_q) r_q
      have hmono := intervalIntegral.integral_mono_on hneg_le hint_norm intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hcalc : (r_q - -r_q) * ((6 * (g : ℝ)) * (8 * (q : ℝ) * (d : ℝ))) =
          96 * (d : ℝ) * (Q : ℝ) := by dsimp only [r_q]; field_simp [hq_pos.ne', hg_pos.ne']; ring
      exact hle_norm.trans (hmono.trans_eq hcalc)
    have hcard_Q : ((Finset.Icc 2 Q).card : ℝ) ≤ Q := by
      have h1 : (Finset.Icc 2 Q).card = Q + 1 - 2 := Nat.card_Icc 2 Q
      exact_mod_cast (by omega : (Finset.Icc 2 Q).card ≤ Q)
    have hcard_q : ∀ q ∈ Finset.Icc 2 Q,
        (((Finset.Icc 1 q).filter (Nat.Coprime · q)).card : ℝ) ≤ Q := fun q hq ↦ by
      have h1 := Finset.card_filter_le (Finset.Icc 1 q) (Nat.Coprime · q)
      have h2 : (Finset.Icc 1 q).card = q := by simp
      exact_mod_cast (h1.trans_eq h2).trans (Finset.mem_Icc.mp hq).2
    calc ‖∑ q ∈ Finset.Icc 2 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), term q a‖
        ≤ ∑ q ∈ Finset.Icc 2 Q,
            ‖∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), term q a‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Finset.Icc 2 Q,
            ∑ _a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), (96 * (d : ℝ) * (Q : ℝ)) :=
          Finset.sum_le_sum fun q hq ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun a ha ↦ hterm_bd q hq a ha)
      _ = ∑ q ∈ Finset.Icc 2 Q,
            (((Finset.Icc 1 q).filter (Nat.Coprime · q)).card : ℝ) * (96 * (d : ℝ) * (Q : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [nsmul_eq_mul]
      _ ≤ ∑ _q ∈ Finset.Icc 2 Q, (Q : ℝ) * (96 * (d : ℝ) * (Q : ℝ)) :=
          Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_right (hcard_q q hq) (by positivity)
      _ = ((Finset.Icc 2 Q).card : ℝ) * ((Q : ℝ) * (96 * (d : ℝ) * (Q : ℝ))) := by
          simp [nsmul_eq_mul]
      _ ≤ (Q : ℝ) * ((Q : ℝ) * (96 * (d : ℝ) * (Q : ℝ))) := by gcongr
      _ = 96 * (d : ℝ) * (Q : ℝ) ^ 3 := by ring

/-! ### 5. Total Major-Arc Asymptotic Formula -/

/-- **Major-arc asymptotic formula**: there exist absolute constants
$\kappa_1, C > 0$ such that for all coprime $1 < c < d$ with $(c, d) \neq (2, 3)$ and all
$1 \le Q < c^{1/3}$,
$\left\|\int_{\mathfrak{M}(Q)} f(\alpha)\,h(-\alpha)\,d\alpha - \frac{g_{c,d}}{2}\right\| \le
C\left(\frac{g_{c,d}}{Q}(\log g_{c,d})^2 +
g_{c,d} Q^2 \exp(-\kappa_1 \sqrt{\log g_{c,d}}) + d Q^3\right)$. -/
theorem exists_norm_integral_majorArcs_sub_half_le :
    ∃ κ₁ C : ℝ, 0 < κ₁ ∧ 0 < C ∧ ∀ (c d Q : ℕ),
      1 < c → c < d → Nat.Coprime c d → ¬ (c = 2 ∧ d = 3) →
        1 ≤ Q → (Q : ℝ) < (c : ℝ) ^ (1 / 3 : ℝ) →
        ‖(∫ α in majorArcs c d Q,
            frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) -
          ((frobeniusBound c d : ℝ) / 2 : ℂ)‖ ≤
          C * ((frobeniusBound c d : ℝ) / Q * (Real.log (frobeniusBound c d)) ^ 2 +
            (frobeniusBound c d : ℝ) * (Q : ℝ) ^ 2 *
              Real.exp (-κ₁ * Real.sqrt (Real.log (frobeniusBound c d))) +
            (d : ℝ) * (Q : ℝ) ^ 3) := by
  obtain ⟨κ₁, C₂, hκ₁_pos, hC₂_pos, hlem2⟩ :=
    exists_norm_integral_one_sub_half_frobeniusBound_le
  set C : ℝ := max C₂ 96
  refine ⟨κ₁, C, hκ₁_pos, lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun c d Q hc hcd hcop hne hQ hQc ↦ ?_⟩
  set g : ℕ := frobeniusBound c d
  have hQlt : (Q : ℝ) < ((g : ℝ) / 2) ^ (1 / 3 : ℝ) :=
    Q_lt_frobeniusBound_div_two_rpow_of_lt_rpow hc hcd hcop hne hQ hQc
  have hdecomp := integral_majorArcs_eq_sum hc hcd hQ hQlt
  have hIcc_split : Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) := by
    ext q; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc 2 Q := by simp only [Finset.mem_Icc]; omega
  have hfilt1 : (Finset.Icc 1 1).filter (Nat.Coprime · 1) = {1} := by decide
  have hterm1 :
      (∑ a ∈ (Finset.Icc 1 1).filter (Nat.Coprime · 1),
        ∫ θ in (-(Q : ℝ) / (((1 : ℕ) : ℝ) * g))..((Q : ℝ) / (((1 : ℕ) : ℝ) * g)),
          frobeniusPrimeExpSum c d ((a : ℝ) / (1 : ℕ) + θ) *
            frobeniusPairExpSum c d (-((a : ℝ) / (1 : ℕ)) - θ)) =
      ∫ θ in (-(Q : ℝ) / g)..((Q : ℝ) / g),
        frobeniusPrimeExpSum c d θ * frobeniusPairExpSum c d (-θ) := by
    rw [hfilt1, Finset.sum_singleton]; simp only [Nat.cast_one, one_mul, div_one]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hf_per : frobeniusPrimeExpSum c d (1 + θ) = frobeniusPrimeExpSum c d θ := by
      rw [add_comm]; exact frobeniusPrimeExpSum_periodic c d θ
    have hh_per : frobeniusPairExpSum c d (-1 - θ) = frobeniusPairExpSum c d (-θ) := by
      have h1 := (frobeniusPairExpSum_periodic c d (-1 - θ)).symm
      simpa [show -1 - θ + 1 = -θ by ring] using h1
    rw [hf_per, hh_per]
  set I₁ : ℂ := ∫ θ in (-(Q : ℝ) / g)..((Q : ℝ) / g),
    frobeniusPrimeExpSum c d θ * frobeniusPairExpSum c d (-θ)
  set I₂ : ℂ := ∑ q ∈ Finset.Icc 2 Q, ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
    ∫ θ in (-(Q : ℝ) / ((q : ℝ) * g))..((Q : ℝ) / ((q : ℝ) * g)),
      frobeniusPrimeExpSum c d ((a : ℝ) / q + θ) *
        frobeniusPairExpSum c d (-((a : ℝ) / q) - θ)
  have hsum_eq :
      (∫ α in majorArcs c d Q,
          frobeniusPrimeExpSum c d α * frobeniusPairExpSum c d (-α)) = I₁ + I₂ := by
    rw [hdecomp, hIcc_split, Finset.sum_insert hnotmem, hterm1]
  have hlem2_bd := hlem2 c d Q hc hcd hcop hne hQ hQlt
  have hlem3_bd := norm_sum_majorArcs_ge_two_le hc hcd hcop hQ hQc
  have hA_nn : 0 ≤ (g : ℝ) / Q * (Real.log g) ^ 2 +
      (g : ℝ) * (Q : ℝ) ^ 2 * Real.exp (-κ₁ * Real.sqrt (Real.log g)) := by positivity
  have hB_nn : 0 ≤ (d : ℝ) * (Q : ℝ) ^ 3 := by positivity
  have htri : ‖(I₁ - ((g : ℝ) / 2 : ℂ)) + I₂‖ ≤ ‖I₁ - ((g : ℝ) / 2 : ℂ)‖ + ‖I₂‖ := norm_add_le _ _
  have h1 : C₂ ≤ C := le_max_left _ _
  have h2 : (96 : ℝ) ≤ C := le_max_right _ _
  rw [hsum_eq, show I₁ + I₂ - ((g : ℝ) / 2 : ℂ) = (I₁ - ((g : ℝ) / 2 : ℂ)) + I₂ by ring]; nlinarith

end Papers.arxiv_2309_09796
