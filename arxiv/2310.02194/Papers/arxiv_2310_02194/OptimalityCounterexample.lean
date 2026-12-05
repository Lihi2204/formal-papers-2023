module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vakhtang Tsagareishvili, Giorgi Tutberidze,
   Giorgi Cagareishvili, "Unconditional convergence of general Fourier series",
   arXiv:2310.02194v2, https://arxiv.org/abs/2310.02194v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02194.Defs
public import Papers.arxiv_2310_02194.BanachKernelBounds

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Quantifier Counterexample for Theorem 3.2

This module constructs an explicit orthonormal system `(φ_n)` on `[0, 1]` and sequence
`b ∈ ℓ_{q(1/2)} = ℓ³` with `limsup_{n → ∞} M_n(b) = +∞` such that `∑_{n=0}^∞ |C_n(g)|^{2 - ε'}`
converges for every `g ∈ Lip₁([0, 1])` at `ε' = 1 / 10 < 1 / 2`, demonstrating that Theorem 3.2
(`Papers.«arxiv-2310.02194».theorem2`) holds for `ε' ∈ [ε, 1)` rather than all `ε' ∈ (0, 1)`.

## Main declarations

* `Papers.«arxiv-2310.02194».theorem2_unrestricted_eps_counterexample`: explicit counterexample
  showing that the unrestricted `∀ ε ∈ (0, 1)` quantifier at line 258 of the source text fails
  when `ε' < ε` (for `ε = 1 / 2` and `ε' = 1 / 10`).

## Source correspondence

* Section 3, Theorem 3.2 quantifier scope (`ε' ∈ [ε, 1)` vs `ε' ∈ (0, 1)`):
  `theorem2_unrestricted_eps_counterexample`.
-/

public section

namespace Papers.arxiv_2310_02194

open MeasureTheory Set Filter
open scoped NNReal ENNReal Matrix MatrixOrder

private noncomputable def haarStepRaw (p r : ℕ) (x : ℝ) : ℝ :=
  let amp := (2 : ℝ) ^ ((p : ℝ) / 2)
  stepIntervalFun (dyadicLeft p r) (dyadicLeft (p + 1) (2 * r + 1)) amp x +
    stepIntervalFun (dyadicLeft (p + 1) (2 * r + 1)) (dyadicRight p r) (-amp) x

private lemma haarStepRaw_bounds {p r : ℕ} (hr : r < 2 ^ p) :
    0 ≤ dyadicLeft p r ∧ dyadicLeft p r ≤ dyadicLeft (p + 1) (2 * r + 1) ∧
    dyadicLeft (p + 1) (2 * r + 1) ≤ dyadicRight p r ∧ dyadicRight p r ≤ 1 := by
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  refine ⟨by rw [dyadicLeft_def]; positivity, ?_, ?_, ?_⟩
  · rw [dyadicLeft_def, dyadicLeft_def, div_le_div_iff₀ (by positivity) (by positivity), pow_succ']
    push_cast; nlinarith
  · rw [dyadicLeft_def, dyadicRight_def, div_le_div_iff₀ (by positivity) (by positivity), pow_succ']
    push_cast; nlinarith
  · rw [dyadicRight_def, div_le_one (by positivity)]; exact_mod_cast hr

private lemma haarStepRaw_eq_zero_of_le {p r : ℕ} {x : ℝ} (hx : x < dyadicLeft p r) :
    haarStepRaw p r x = 0 := by
  have h1 : dyadicLeft p r ≤ dyadicLeft (p + 1) (2 * r + 1) := by
    rw [dyadicLeft_def, dyadicLeft_def, div_le_div_iff₀ (by positivity) (by positivity), pow_succ']
    push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ p by positivity]
  simp only [haarStepRaw, stepIntervalFun_def]
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
    ite_eq_right_iff.mpr fun h ↦ by linarith [h.1], add_zero]

private lemma haarStepRaw_eq_zero_of_ge {p r : ℕ} {x : ℝ} (hx : dyadicRight p r ≤ x) :
    haarStepRaw p r x = 0 := by
  have h2 : dyadicLeft (p + 1) (2 * r + 1) ≤ dyadicRight p r := by
    rw [dyadicLeft_def, dyadicRight_def, div_le_div_iff₀ (by positivity) (by positivity), pow_succ']
    push_cast; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ p by positivity]
  simp only [haarStepRaw, stepIntervalFun_def]
  rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
    ite_eq_right_iff.mpr fun h ↦ by linarith [h.2], add_zero]

private lemma haarStepRaw_zero_outside {p r : ℕ} (x : ℝ)
    (hx : ¬(dyadicLeft p r ≤ x ∧ x < dyadicRight p r)) : haarStepRaw p r x = 0 := by
  rcases not_and_or.mp hx with hlt | hge
  · exact haarStepRaw_eq_zero_of_le (not_le.mp hlt)
  · exact haarStepRaw_eq_zero_of_ge (not_lt.mp hge)

private lemma integral_haarStepRaw_eq_zero {p r : ℕ} (hr : r < 2 ^ p) :
    ∫ x in (0 : ℝ)..1, haarStepRaw p r x = 0 := by
  obtain ⟨ha0, ham, hmb, hb1⟩ := haarStepRaw_bounds hr
  dsimp [haarStepRaw]
  rw [intervalIntegral.integral_add
      (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _))
      (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)),
    integral_stepIntervalFun_Ioc ha0 ham (hmb.trans hb1),
    integral_stepIntervalFun_Ioc (ha0.trans ham) hmb hb1,
    dyadicLeft_def, dyadicLeft_def, dyadicRight_def, pow_succ']
  push_cast
  have hp_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
  field_simp; ring

private lemma haarStepRaw_const_on_dyadic {p₁ r₁ p₂ r₂ : ℕ} (hp : p₁ < p₂) :
    ∃ c : ℝ, ∀ x, dyadicLeft p₂ r₂ ≤ x → x < dyadicRight p₂ r₂ → haarStepRaw p₁ r₁ x = c := by
  set q := 2 ^ (p₂ - (p₁ + 1))
  have hq : 2 ^ p₂ = 2 ^ (p₁ + 1) * q := by dsimp [q]; rw [← pow_add]; congr 1; omega
  have hq2 : 2 ^ p₂ = 2 ^ p₁ * (2 * q) := by rw [hq, pow_succ']; ring
  have hright_eq : ∀ b a, dyadicRight b a = dyadicLeft b (a + 1) :=
    fun _ _ ↦ by rw [dyadicRight_def, dyadicLeft_def]
  by_cases hleft : r₂ + 1 ≤ r₁ * (2 * q)
  · refine ⟨0, fun x _ hxb ↦ haarStepRaw_eq_zero_of_le ?_⟩
    have h1 := dyadic_ge_of_mul hq2 hleft; rw [hright_eq] at hxb; exact hxb.trans_le h1
  · by_cases hmid : r₂ + 1 ≤ (2 * r₁ + 1) * q
    · refine ⟨(2 : ℝ) ^ ((p₁ : ℝ) / 2), fun x hxa hxb ↦ ?_⟩
      have h1 := dyadic_le_of_mul hq2 (by omega : r₁ * (2 * q) ≤ r₂)
      have h2 := dyadic_ge_of_mul hq hmid; rw [hright_eq] at hxb
      simp only [haarStepRaw, stepIntervalFun_def]
      have hx1 : dyadicLeft p₁ r₁ ≤ x ∧ x < dyadicLeft (p₁ + 1) (2 * r₁ + 1) :=
        ⟨h1.trans hxa, hxb.trans_le h2⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd (hx1.2.trans_le h.1) (lt_irrefl x), add_zero]
    · by_cases hright : r₂ + 1 ≤ (r₁ + 1) * (2 * q)
      · refine ⟨-((2 : ℝ) ^ ((p₁ : ℝ) / 2)), fun x hxa hxb ↦ ?_⟩
        have h1 := dyadic_le_of_mul hq (by omega : (2 * r₁ + 1) * q ≤ r₂)
        have h2 := dyadic_ge_of_mul hq2 hright; rw [hright_eq] at hxb
        simp only [haarStepRaw, stepIntervalFun_def]
        have hx2 : dyadicLeft (p₁ + 1) (2 * r₁ + 1) ≤ x ∧ x < dyadicRight p₁ r₁ :=
          ⟨h1.trans hxa, hxb.trans_le (h2.trans_eq (hright_eq p₁ r₁).symm)⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.2.trans_le hx2.1) (lt_irrefl x),
          ite_eq_left_iff.mpr fun h ↦ absurd hx2 h, zero_add]
      · refine ⟨0, fun x hxa _ ↦ haarStepRaw_eq_zero_of_ge ?_⟩
        have h1 := dyadic_le_of_mul hq2 (by omega : (r₁ + 1) * (2 * q) ≤ r₂)
        exact (hright_eq p₁ r₁).trans_le (h1.trans hxa)

private lemma memLp_haarStepRaw (p r : ℕ) : MemLp (haarStepRaw p r) 2 unitMeasure :=
  (memLp_stepIntervalFun _ _ _).add (memLp_stepIntervalFun _ _ _)

private noncomputable def haarStepLp (p r : ℕ) : L2Unit :=
  (memLp_haarStepRaw p r).toLp (haarStepRaw p r)

private lemma haarStepLp_coe (p r : ℕ) :
    (haarStepLp p r : ℝ → ℝ) =ᵐ[unitMeasure] haarStepRaw p r :=
  (memLp_haarStepRaw p r).coeFn_toLp

private lemma inner_haarStepLp_raw (p₁ r₁ p₂ r₂ : ℕ) :
    inner ℝ (haarStepLp p₁ r₁) (haarStepLp p₂ r₂) =
      ∫ x in (0 : ℝ)..1, haarStepRaw p₁ r₁ x * haarStepRaw p₂ r₂ x := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x ↦ inner ℝ ((haarStepLp p₁ r₁ : ℝ → ℝ) x)
      ((haarStepLp p₂ r₂ : ℝ → ℝ) x)) =ᵐ[unitMeasure]
      fun x ↦ haarStepRaw p₁ r₁ x * haarStepRaw p₂ r₂ x := by
    filter_upwards [haarStepLp_coe p₁ r₁, haarStepLp_coe p₂ r₂] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [MeasureTheory.integral_congr_ae hae, integral_unitMeasure]

private lemma norm_haarStepLp {p r : ℕ} (hr : r < 2 ^ p) : ‖haarStepLp p r‖ = 1 := by
  have hsq : ‖haarStepLp p r‖ ^ 2 = 1 := by
    rw [← @real_inner_self_eq_norm_sq L2Unit _ _ (haarStepLp p r), inner_haarStepLp_raw]
    obtain ⟨ha0, ham, hmb, hb1⟩ := haarStepRaw_bounds hr
    set amp := (2 : ℝ) ^ ((p : ℝ) / 2)
    have hsq_fun : (fun x ↦ haarStepRaw p r x * haarStepRaw p r x) =
        fun x ↦ stepIntervalFun (dyadicLeft p r) (dyadicLeft (p + 1) (2 * r + 1)) (amp ^ 2) x +
          stepIntervalFun (dyadicLeft (p + 1) (2 * r + 1)) (dyadicRight p r) (amp ^ 2) x := by
      ext x; simp only [haarStepRaw, stepIntervalFun_def]
      split_ifs with h1 h2
      · linarith
      · ring
      · ring
      · ring
    rw [hsq_fun, intervalIntegral.integral_add
        (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _))
        (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)),
      integral_stepIntervalFun_Ioc ha0 ham (hmb.trans hb1),
      integral_stepIntervalFun_Ioc (ha0.trans ham) hmb hb1]
    have hamp2 : amp ^ 2 = (2 : ℝ) ^ p := by
      dsimp [amp]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; norm_num
    rw [hamp2, dyadicLeft_def, dyadicLeft_def, dyadicRight_def, pow_succ']
    push_cast
    have hp_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
    field_simp; ring
  nlinarith [norm_nonneg (haarStepLp p r)]

private lemma inner_haarStepLp_eq_zero {p₁ r₁ p₂ r₂ : ℕ}
    (hr₁ : r₁ < 2 ^ p₁) (hr₂ : r₂ < 2 ^ p₂) (hne : p₁ ≠ p₂ ∨ r₁ ≠ r₂) :
    inner ℝ (haarStepLp p₁ r₁) (haarStepLp p₂ r₂) = 0 := by
  have horth_lt : ∀ {a b c d : ℕ}, d < 2 ^ c → a < c →
      inner ℝ (haarStepLp a b) (haarStepLp c d) = 0 := by
    intro a b c d hd hac; rw [inner_haarStepLp_raw]
    obtain ⟨c₀, hc₀⟩ := haarStepRaw_const_on_dyadic (r₁ := b) (r₂ := d) hac
    have hprod : (fun x ↦ haarStepRaw a b x * haarStepRaw c d x) =
        fun x ↦ c₀ * haarStepRaw c d x := by
      ext x; by_cases hx : dyadicLeft c d ≤ x ∧ x < dyadicRight c d
      · rw [hc₀ x hx.1 hx.2]
      · rw [haarStepRaw_zero_outside x hx, mul_zero, mul_zero]
    rw [hprod, intervalIntegral.integral_const_mul, integral_haarStepRaw_eq_zero hd, mul_zero]
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact horth_lt hr₂ hlt
  · have hr_ne : r₁ ≠ r₂ := by tauto
    rw [inner_haarStepLp_raw]
    have hdisj : ∀ x, haarStepRaw p₁ r₁ x * haarStepRaw p₁ r₂ x = 0 := fun x ↦ by
      by_cases hx₁ : dyadicLeft p₁ r₁ ≤ x ∧ x < dyadicRight p₁ r₁
      · rcases lt_or_gt_of_ne hr_ne with h12 | h21
        · have hsep : dyadicRight p₁ r₁ ≤ dyadicLeft p₁ r₂ := by
            rw [dyadicRight_def, dyadicLeft_def]; gcongr; omega
          rw [haarStepRaw_eq_zero_of_le (hx₁.2.trans_le hsep), mul_zero]
        · have hsep : dyadicRight p₁ r₂ ≤ dyadicLeft p₁ r₁ := by
            rw [dyadicRight_def, dyadicLeft_def]; gcongr; omega
          rw [haarStepRaw_eq_zero_of_ge (hsep.trans hx₁.1), mul_zero]
      · rw [haarStepRaw_zero_outside x hx₁, zero_mul]
    simp [hdisj]
  · rw [real_inner_comm]; exact horth_lt hr₁ hgt

private lemma psd_rankOnePerturb (k : ℕ) (hk : 0 < k) {c : ℝ} (hc1 : c ≤ 1) :
    ((1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.of fun (_ _ : Fin k) ↦ c / (k : ℝ)).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hinner : ∀ i : Fin k,
        (x.sum fun j xj ↦ star (x i) *
          ((1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.of fun (_ _ : Fin k) ↦ c / (k : ℝ)) i j * xj) =
        ∑ j : Fin k, star (x i) *
          ((1 : Matrix (Fin k) (Fin k) ℝ) - Matrix.of fun (_ _ : Fin k) ↦ c / (k : ℝ)) i j * x j :=
      fun i ↦ Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
    simp_rw [hinner]
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, star_trivial]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hsq_nonneg : 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 =
        2 * ((k : ℝ) * ∑ i : Fin k, x i ^ 2 - (∑ i : Fin k, x i) ^ 2) := by
      simp only [sub_sq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    have hcs : (∑ i : Fin k, x i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, x i ^ 2 := by linarith
    have hdiv : (c / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 ≤ ∑ i : Fin k, x i ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (x i)]
    have hrew : ∑ i : Fin k, ∑ j : Fin k,
        x i * ((if i = j then 1 else 0) - c / (k : ℝ)) * x j =
        ∑ i : Fin k, x i ^ 2 - (c / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 := by
      simp only [mul_sub, sub_mul, mul_ite, mul_one, mul_zero]
      have h1 : ∀ i : Fin k, ∑ j : Fin k,
          ((if i = j then x i else 0) * x j - x i * (c / (k : ℝ)) * x j) =
          x i ^ 2 - x i * (c / (k : ℝ)) * ∑ j : Fin k, x j := fun i ↦ by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sq]
        congr 1
        rw [Finset.sum_eq_single i]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · intro j _ hji; rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji, zero_mul]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_sub_distrib]
      have h2 : ∑ i : Fin k, x i * (c / (k : ℝ)) * ∑ j : Fin k, x j =
          (c / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 := by
        calc ∑ i : Fin k, x i * (c / (k : ℝ)) * ∑ j : Fin k, x j
            = ∑ i : Fin k, ((c / (k : ℝ)) * (∑ j : Fin k, x j)) * x i :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ((c / (k : ℝ)) * (∑ j : Fin k, x j)) * ∑ i : Fin k, x i :=
              (Finset.mul_sum Finset.univ x _).symm
          _ = (c / (k : ℝ)) * (∑ i : Fin k, x i) ^ 2 := by ring
      rw [h2]
    rw [hrew]; linarith

private lemma inner_stepUnit_eq_integral {f : L2Unit} {f_raw : ℝ → ℝ}
    (hf : (f : ℝ → ℝ) =ᵐ[unitMeasure] f_raw) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    inner ℝ f ((memLp_stepIntervalFun 0 t 1).toLp _) = ∫ x in (0 : ℝ)..t, f_raw x := by
  rw [MeasureTheory.L2.inner_def]
  have h1 : (fun x ↦ inner ℝ ((f : ℝ → ℝ) x)
      (((memLp_stepIntervalFun 0 t 1).toLp _ : ℝ → ℝ) x)) =ᵐ[unitMeasure]
      fun x ↦ f_raw x * stepIntervalFun 0 t 1 x := by
    filter_upwards [hf, (memLp_stepIntervalFun 0 t 1).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [MeasureTheory.integral_congr_ae h1, unitMeasure_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hf_ioc : (f : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.uIoc (0 : ℝ) 1)] f_raw := by
    rw [Set.uIoc_of_le zero_le_one, ← unitMeasure_eq_Ioc]; exact hf
  have hint := (intervalIntegrable_of_memLp_unit (Lp.memLp f)).congr_ae hf_ioc
  have hi1 : ∫ x in (0 : ℝ)..t, f_raw x * stepIntervalFun 0 t 1 x = ∫ x in (0 : ℝ)..t, f_raw x := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hne : ∀ᵐ x ∂MeasureTheory.volume, x ∈ ({t} : Set ℝ)ᶜ :=
      compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton t)
    filter_upwards [hne] with x hxt hx
    rw [stepIntervalFun_def]; simp [hx.1.le, lt_of_le_of_ne hx.2 hxt]
  have hi2 : ∫ x in t..1, f_raw x * stepIntervalFun 0 t 1 x = 0 := by
    rw [intervalIntegral.integral_of_le ht1,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ))
        (fun x hx ↦ by rw [stepIntervalFun_def]; simp [not_lt.mpr hx.1.le]),
      MeasureTheory.integral_zero]
  have hint1 : IntervalIntegrable (fun x ↦ f_raw x * stepIntervalFun 0 t 1 x)
      MeasureTheory.volume 0 t := by
    refine (hint.mono_set (uIcc_subset_unit le_rfl ht0 ht1)).congr_ae ?_
    rw [Set.uIoc_of_le ht0]
    have hne : ∀ᵐ x ∂MeasureTheory.volume, x ∈ ({t} : Set ℝ)ᶜ :=
      compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton t)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self hne] with x hx hxt
    rw [stepIntervalFun_def]; simp [hx.1.le, lt_of_le_of_ne hx.2 hxt]
  have hint2 : IntervalIntegrable (fun x ↦ f_raw x * stepIntervalFun 0 t 1 x)
      MeasureTheory.volume t 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht1]
    exact integrableOn_zero.congr_fun
      (fun x hx ↦ by rw [stepIntervalFun_def]; simp [not_lt.mpr hx.1.le]) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hi1, hi2, add_zero]

private lemma sum_range_le_sum_blocks {N d : ℕ → ℕ} (hd0 : d 0 = 0)
    (hd_succ : ∀ m, d (m + 1) = d m + N m) (hN : ∀ m, 0 < N m) {f : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (K : ℕ) :
    ∑ k ∈ Finset.range K, f k ≤ ∑ m ∈ Finset.range K, ∑ j : Fin (N m), f (d m + j.val) := by
  have hd_mono : ∀ a b, a ≤ b → d a ≤ d b := fun a b hab ↦ by
    induction hab with | refl => exact le_rfl | @step c _ ih => rw [hd_succ]; omega
  have hd_ge : ∀ m, m ≤ d m := fun m ↦ by
    induction m with | zero => simp [hd0] | succ m ih => have := hN m; rw [hd_succ]; omega
  have hsub : Finset.range K ⊆ (Finset.range K).biUnion
      (fun m ↦ (Finset.univ : Finset (Fin (N m))).image fun j ↦ d m + j.val) := by
    intro k hk; rw [Finset.mem_range] at hk
    have hex : ∃ m, k < d (m + 1) := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hd_ge (k + 1))⟩
    let m := Nat.find hex
    have hm_lt : k < d (m + 1) := Nat.find_spec hex
    have hm_ge : d m ≤ k := by
      rcases eq_or_ne m 0 with h0 | hne
      · simp [h0, hd0]
      · have hnot := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hne) zero_lt_one)
        change ¬ k < d (m - 1 + 1) at hnot
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at hnot; omega
    have hmK : m < K := by
      by_contra hge; have hle : K ≤ m := by omega
      have h1 := hd_mono K m hle; have h2 := hd_ge K; omega
    have hsub_lt : k - d m < N m := by rw [hd_succ] at hm_lt; omega
    rw [Finset.mem_biUnion]
    exact ⟨m, Finset.mem_range.mpr hmK, Finset.mem_image.mpr
      ⟨⟨k - d m, hsub_lt⟩, Finset.mem_univ _, Nat.add_sub_of_le hm_ge⟩⟩
  calc ∑ k ∈ Finset.range K, f k
      ≤ ∑ k ∈ (Finset.range K).biUnion
          (fun m ↦ (Finset.univ : Finset (Fin (N m))).image fun j ↦ d m + j.val), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
    _ = ∑ m ∈ Finset.range K, ∑ j : Fin (N m), f (d m + j.val) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_image fun a _ b _ hab ↦
            Fin.ext (by omega)
        · intro m₁ _ m₂ _ hm; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro k hk1 hk2
          rcases Finset.mem_image.mp hk1 with ⟨j₁, _, rfl⟩
          rcases Finset.mem_image.mp hk2 with ⟨j₂, _, heq⟩
          rcases lt_or_gt_of_ne hm with hlt | hgt
          · have := hd_mono (m₁ + 1) m₂ (by omega); rw [hd_succ] at this; omega
          · have := hd_mono (m₂ + 1) m₁ (by omega); rw [hd_succ] at this; omega

@[irreducible] private def cexBlockSize (m : ℕ) : ℕ := 2 ^ (48 * (m + 1))

private lemma cexBlockSize_def (m : ℕ) : cexBlockSize m = 2 ^ (48 * (m + 1)) := by
  unfold cexBlockSize; rfl

private lemma cexBlockSize_pos (m : ℕ) : 0 < cexBlockSize m := by
  rw [cexBlockSize_def]; positivity

private def cexBlockOffset (m : ℕ) : ℕ := ∑ r ∈ Finset.range m, cexBlockSize r

private lemma cexBlockOffset_zero : cexBlockOffset 0 = 0 := by simp [cexBlockOffset]

private lemma cexBlockOffset_succ (m : ℕ) :
    cexBlockOffset (m + 1) = cexBlockOffset m + cexBlockSize m :=
  Finset.sum_range_succ cexBlockSize m

private lemma cexBlockOffset_mono {a b : ℕ} (hab : a ≤ b) :
    cexBlockOffset a ≤ cexBlockOffset b := by
  induction hab with
  | refl => exact le_rfl
  | @step c _ ih => rw [cexBlockOffset_succ]; omega

private lemma self_le_cexBlockOffset (m : ℕ) : m ≤ cexBlockOffset m := by
  induction m with
  | zero => simp [cexBlockOffset_zero]
  | succ m ih => have := cexBlockSize_pos m; rw [cexBlockOffset_succ]; omega

private lemma cexBlock_exists (k : ℕ) : ∃ m : ℕ, k < cexBlockOffset (m + 1) :=
  ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (self_le_cexBlockOffset (k + 1))⟩

private noncomputable def cexBlockIdx (k : ℕ) : ℕ := Nat.find (cexBlock_exists k)

private lemma cexBlockIdx_bounds (k : ℕ) :
    cexBlockOffset (cexBlockIdx k) ≤ k ∧ k < cexBlockOffset (cexBlockIdx k + 1) := by
  refine ⟨?_, Nat.find_spec (cexBlock_exists k)⟩
  rcases eq_or_ne (cexBlockIdx k) 0 with h0 | hne
  · simp [h0, cexBlockOffset_zero]
  · have hnot := Nat.find_min (cexBlock_exists k)
      (Nat.sub_lt (Nat.pos_of_ne_zero hne) zero_lt_one)
    change ¬ k < cexBlockOffset (cexBlockIdx k - 1 + 1) at hnot
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)] at hnot; omega

private lemma cexBlockIdx_eq (m : ℕ) (j : Fin (cexBlockSize m)) :
    cexBlockIdx (cexBlockOffset m + j.val) = m := by
  have hb := cexBlockIdx_bounds (cexBlockOffset m + j.val)
  have h1 : cexBlockIdx (cexBlockOffset m + j.val) ≤ m :=
    Nat.find_min' (cexBlock_exists _) (by rw [cexBlockOffset_succ]; omega)
  by_contra hlt
  have := cexBlockOffset_mono (by omega : cexBlockIdx (cexBlockOffset m + j.val) + 1 ≤ m)
  omega

private noncomputable def cexDelta (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ (3 * (m + 1))

private noncomputable def cexGramMatrix (m : ℕ) :
    Matrix (Fin (cexBlockSize m)) (Fin (cexBlockSize m)) ℝ :=
  (1 : Matrix (Fin (cexBlockSize m)) (Fin (cexBlockSize m)) ℝ) -
    Matrix.of fun (_ _ : Fin (cexBlockSize m)) ↦ (cexDelta m) ^ 2 / ((cexBlockSize m : ℕ) : ℝ)

private lemma cexGramMatrix_posSemidef (m : ℕ) : (cexGramMatrix m).PosSemidef := by
  refine psd_rankOnePerturb (cexBlockSize m) (cexBlockSize_pos m) ?_
  dsimp [cexDelta]; exact pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private noncomputable def cexMixMatrix (m : ℕ) :
    Matrix (Fin (cexBlockSize m)) (Fin (cexBlockSize m)) ℝ :=
  CFC.sqrt (cexGramMatrix m)

private lemma cexMixMatrix_mul_transpose (m : ℕ) (j₁ j₂ : Fin (cexBlockSize m)) :
    (cexMixMatrix m * (cexMixMatrix m)ᵀ) j₁ j₂ =
      (if j₁ = j₂ then 1 else 0) - (cexDelta m) ^ 2 / ((cexBlockSize m : ℕ) : ℝ) := by
  have h := congrFun (congrFun (Matrix.PosSemidef.sqrt_mul_transpose_sqrt
    (cexGramMatrix_posSemidef m)) j₁) j₂
  change (cexMixMatrix m * (cexMixMatrix m)ᵀ) j₁ j₂ = cexGramMatrix m j₁ j₂ at h
  rw [h]
  simp [cexGramMatrix, Matrix.one_apply]

private lemma cex_r_bound (m : ℕ) (r : Fin (cexBlockSize m)) :
    4 * r.val + 2 ≤ 2 ^ (60 * (m + 1)) := by
  have hr : r.val + 1 ≤ 2 ^ (48 * (m + 1)) := by
    rw [← cexBlockSize_def]
    exact r.isLt
  have hmul : 4 * (r.val + 1) ≤ 2 ^ (48 * (m + 1) + 2) := by
    calc 4 * (r.val + 1) ≤ 4 * 2 ^ (48 * (m + 1)) := Nat.mul_le_mul_left 4 hr
      _ = 2 ^ (48 * (m + 1) + 2) := by rw [pow_add]; ring
  have hpow : 2 ^ (48 * (m + 1) + 2) ≤ 2 ^ (60 * (m + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  generalize 2 ^ (48 * (m + 1) + 2) = A at hmul hpow
  generalize 2 ^ (60 * (m + 1)) = C at hpow ⊢
  omega

private noncomputable def cexCoarseVec (m : ℕ) : L2Unit := haarStepLp (m + 1) 0

private noncomputable def cexFineVec (m : ℕ) (r : Fin (cexBlockSize m)) : L2Unit :=
  haarStepLp (60 * (m + 1)) (4 * r.val + 1)

private noncomputable def cexBlockVec (m : ℕ) (j : Fin (cexBlockSize m)) : L2Unit :=
  (cexDelta m / Real.sqrt ((cexBlockSize m : ℕ) : ℝ)) • cexCoarseVec m +
    ∑ r : Fin (cexBlockSize m), cexMixMatrix m j r • cexFineVec m r

private lemma inner_cexBlockVec (m₁ m₂ : ℕ) (j₁ : Fin (cexBlockSize m₁))
    (j₂ : Fin (cexBlockSize m₂)) :
    inner ℝ (cexBlockVec m₁ j₁) (cexBlockVec m₂ j₂) =
      if _h : m₁ = m₂ ∧ j₁.val = j₂.val then 1 else 0 := by
  dsimp [cexBlockVec]
  simp only [inner_add_left, inner_add_right, inner_sum, sum_inner, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  have huu : inner ℝ (cexCoarseVec m₁) (cexCoarseVec m₂) = if m₁ = m₂ then 1 else 0 := by
    by_cases hm : m₁ = m₂
    · subst hm; simp [cexCoarseVec, norm_haarStepLp (by positivity : 0 < 2 ^ (m₁ + 1))]
    · simp only [hm, ↓reduceIte, cexCoarseVec]
      exact inner_haarStepLp_eq_zero (by positivity) (by positivity) (Or.inl (by omega))
  have huw : ∀ r : Fin (cexBlockSize m₂), inner ℝ (cexCoarseVec m₁) (cexFineVec m₂ r) = 0 :=
    fun r ↦ inner_haarStepLp_eq_zero (by positivity)
      (Nat.lt_of_succ_le (cex_r_bound m₂ r)) (Or.inr (by omega))
  have hwu : ∀ r : Fin (cexBlockSize m₁), inner ℝ (cexFineVec m₁ r) (cexCoarseVec m₂) = 0 :=
    fun r ↦ inner_haarStepLp_eq_zero (Nat.lt_of_succ_le (cex_r_bound m₁ r))
      (by positivity) (Or.inr (by omega))
  have hww : ∀ (r₁ : Fin (cexBlockSize m₁)) (r₂ : Fin (cexBlockSize m₂)),
      inner ℝ (cexFineVec m₁ r₁) (cexFineVec m₂ r₂) =
        if h : m₁ = m₂ ∧ r₁.val = r₂.val then 1 else 0 := fun r₁ r₂ ↦ by
    by_cases h : m₁ = m₂ ∧ r₁.val = r₂.val
    · obtain ⟨rfl, hv⟩ := h
      have hr : r₁ = r₂ := Fin.ext hv
      subst hr
      simp [cexFineVec, norm_haarStepLp (Nat.lt_of_succ_le (cex_r_bound m₁ r₁))]
    · simp only [h, ↓reduceDIte]
      refine inner_haarStepLp_eq_zero (Nat.lt_of_succ_le (cex_r_bound m₁ r₁))
        (Nat.lt_of_succ_le (cex_r_bound m₂ r₂)) ?_
      by_cases hm : m₁ = m₂
      · subst hm; right; intro heq; apply h; exact ⟨rfl, by omega⟩
      · left; omega
  simp only [huu, huw, hwu, hww, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  by_cases hm : m₁ = m₂
  · subst hm
    have hinner_sum : ∀ x : Fin (cexBlockSize m₁),
        (∑ x_1 : Fin (cexBlockSize m₁),
          cexMixMatrix m₁ j₁ x_1 * (if h : m₁ = m₁ ∧ x_1.val = x.val then (1 : ℝ) else 0)) =
        cexMixMatrix m₁ j₁ x := fun x ↦ by
      rw [Finset.sum_eq_single x]
      · rw [dite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), mul_one]
      · intro y _ hyx
        have hne : ¬(m₁ = m₁ ∧ y.val = x.val) := fun h ↦ hyx (Fin.ext h.2)
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have houter_sum : (∑ x : Fin (cexBlockSize m₁), cexMixMatrix m₁ j₂ x *
        ∑ x_1 : Fin (cexBlockSize m₁),
          cexMixMatrix m₁ j₁ x_1 * (if h : m₁ = m₁ ∧ x_1.val = x.val then (1 : ℝ) else 0)) =
        ∑ x : Fin (cexBlockSize m₁), cexMixMatrix m₁ j₁ x * cexMixMatrix m₁ j₂ x :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hinner_sum x, mul_comm]
    rw [houter_sum]
    have hcc := cexMixMatrix_mul_transpose m₁ j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hcc
    have hterm1 : (cexDelta m₁ / Real.sqrt ((cexBlockSize m₁ : ℕ) : ℝ)) *
        (cexDelta m₁ / Real.sqrt ((cexBlockSize m₁ : ℕ) : ℝ)) =
        (cexDelta m₁) ^ 2 / ((cexBlockSize m₁ : ℕ) : ℝ) := by
      rw [div_mul_div_comm, ← sq, ← sq, Real.sq_sqrt (by positivity)]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte, and_self] at hcc ⊢
      linarith
    · have hne_val : ¬(m₁ = m₁ ∧ j₁.val = j₂.val) := fun h ↦ hj (Fin.ext h.2)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] at hcc
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne_val), mul_one]
      linarith
  · simp [hm]

private noncomputable def cexSystem (k : ℕ) : L2Unit :=
  cexBlockVec (cexBlockIdx k) ⟨k - cexBlockOffset (cexBlockIdx k), by
    have := cexBlockIdx_bounds k; rw [cexBlockOffset_succ] at this; omega⟩

private lemma cexSystem_block (m : ℕ) (j : Fin (cexBlockSize m)) :
    cexSystem (cexBlockOffset m + j.val) = cexBlockVec m j := by
  have hcongr : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂)
      (j₁ : Fin (cexBlockSize m₁)) (j₂ : Fin (cexBlockSize m₂)),
      j₁.val = j₂.val → cexBlockVec m₁ j₁ = cexBlockVec m₂ j₂ := by
    rintro m₁ _ rfl j₁ j₂ hv
    rw [Fin.ext hv]
  have hm := cexBlockIdx_eq m j
  dsimp [cexSystem]
  exact hcongr _ _ hm _ _ (by dsimp only; rw [hm, Nat.add_sub_cancel_left])

private lemma orthonormal_cexSystem : Orthonormal ℝ cexSystem := by
  refine ⟨fun k ↦ ?_, fun {k₁ k₂} hne ↦ ?_⟩
  · have h1 := inner_cexBlockVec (cexBlockIdx k) (cexBlockIdx k)
      ⟨k - cexBlockOffset (cexBlockIdx k), by
        have := cexBlockIdx_bounds k; rw [cexBlockOffset_succ] at this; omega⟩
      ⟨k - cexBlockOffset (cexBlockIdx k), by
        have := cexBlockIdx_bounds k; rw [cexBlockOffset_succ] at this; omega⟩
    simp only [↓reduceDIte, and_self] at h1
    have hn : ‖cexSystem k‖ ^ 2 = 1 := by
      rw [← @real_inner_self_eq_norm_sq L2Unit _ _ (cexSystem k)]; exact h1
    nlinarith [norm_nonneg (cexSystem k)]
  · dsimp [cexSystem]; rw [inner_cexBlockVec]
    simp only [dite_eq_right_iff, one_ne_zero, imp_false]
    rintro ⟨hm, hv⟩
    have hb₁ := cexBlockIdx_bounds k₁; have hb₂ := cexBlockIdx_bounds k₂
    rw [hm] at hb₁ hv; omega

private lemma sqrt_cexBlockSize (m : ℕ) :
    Real.sqrt ((cexBlockSize m : ℕ) : ℝ) = (2 : ℝ) ^ (24 * (m + 1)) := by
  rw [cexBlockSize_def,
    show (2 ^ (48 * (m + 1)) : ℕ) = (2 ^ (24 * (m + 1))) ^ 2 by rw [← pow_mul]; congr 1; omega,
    Nat.cast_pow, Real.sqrt_sq (by positivity), Nat.cast_pow, Nat.cast_ofNat]

private noncomputable def cexSeqRaw (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (16 * (cexBlockIdx k + 1)) / ((cexBlockIdx k + 1 : ℕ) : ℝ)

private lemma memLp_cexSeqRaw : Memℓp cexSeqRaw (ENNReal.ofReal (conjQ (1 / 2))) := by
  have hq12 : conjQ (1 / 2) = 3 := by rw [conjQ_def]; norm_num
  rw [hq12, memℓp_gen_iff (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have houter : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ))) := by
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(3 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    rw [← summable_nat_add_iff 1] at h1
    exact h1.congr fun m ↦ by push_cast; rfl
  refine summable_of_sum_range_le (c := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)))
    (fun _ ↦ by positivity) fun K ↦
    (sum_range_le_sum_blocks cexBlockOffset_zero cexBlockOffset_succ cexBlockSize_pos
      (fun _ ↦ by positivity) K).trans ?_
  have hblk_sum : ∀ m : ℕ,
      ∑ j : Fin (cexBlockSize m), ‖cexSeqRaw (cexBlockOffset m + j.val)‖ ^ (3 : ℝ) =
      ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) := fun m ↦ by
    have ht : ∀ j : Fin (cexBlockSize m),
        ‖cexSeqRaw (cexBlockOffset m + j.val)‖ ^ (3 : ℝ) =
          (1 / 2 : ℝ) ^ (48 * (m + 1)) * ((m + 1 : ℕ) : ℝ) ^ (-(3 : ℝ)) := fun j ↦ by
      dsimp [cexSeqRaw]; rw [cexBlockIdx_eq m j, abs_of_pos (by positivity),
        div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
      norm_cast
      rw [← pow_mul, inv_pow, zpow_negSucc]
      congr 2; omega
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [cexBlockSize_def]; push_cast; rw [← mul_assoc, ← mul_pow]; norm_num
  rw [Finset.sum_congr rfl fun m _ ↦ hblk_sum m]
  exact houter.sum_le_tsum _ fun _ _ ↦ by positivity

private noncomputable def cexSeq : lpSeq (conjQ (1 / 2)) := ⟨cexSeqRaw, memLp_cexSeqRaw⟩

private lemma cexSeq_unbounded :
    ∀ M : ℝ, ∀ N₀ : ℕ, ∃ n ≥ N₀, M ≤ meanAntiderivativeNorm cexSystem cexSeq n := by
  intro M N₀
  have htend : Tendsto (fun m : ℕ ↦
      (2 : ℝ) ^ (3 * m) / (4 * ((m + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (m + 1)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).comp (tendsto_id.nsmul_atTop (by norm_num : 0 < 2)))
    rw [Filter.EventuallyLE, eventually_atTop]; refine ⟨10, fun m hm ↦ ?_⟩
    have hpoly : 4 * ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
      have hnat : 4 * (m + 1) ≤ 2 ^ (m - 1) := by
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ k hk ih => rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']; omega
      exact_mod_cast hnat
    have hdiv : (2 : ℝ) ^ (2 * m + 1) ≤ (2 : ℝ) ^ (3 * m) / (4 * ((m + 1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ (2 * m + 1) * (4 * ((m + 1 : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ (2 * m + 1) * (2 : ℝ) ^ (m - 1) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = (2 : ℝ) ^ (3 * m) := by rw [← pow_add]; congr 1; omega
    have hpow2 : (2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 * m + 1) := by
      have hle : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 * m) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show m + 1 ≤ 2 * m by omega)
      have hsucc : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (2 * m) + (2 : ℝ) ^ (2 * m) := by
        rw [pow_succ']; ring
      linarith
    simp only [Function.comp_apply, id_eq, smul_eq_mul]
    linarith
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp (htend.eventually_ge_atTop (max M 0 + 1))
  let m : ℕ := max (max m₁ N₀) 10
  let n : ℕ := cexBlockOffset (m + 1)
  refine ⟨n, (le_max_right m₁ N₀).trans
    ((le_max_left _ 10).trans ((Nat.le_succ m).trans (self_le_cexBlockOffset (m + 1)))), ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by have := self_le_cexBlockOffset (m + 1); omega)
  have hn_ne : n ≠ 0 := by have := self_le_cexBlockOffset (m + 1); omega
  have hP_decomp : partialSystemSumLp cexSystem cexSeq n =
      ∑ s ∈ Finset.range (m + 1),
        (((2 : ℝ) ^ (5 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) • cexCoarseVec s +
          ∑ r : Fin (cexBlockSize s),
            (((1 / 2 : ℝ) ^ (16 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) *
              ∑ j : Fin (cexBlockSize s), cexMixMatrix s j r) • cexFineVec s r) := by
    rw [partialSystemSumLp_def]
    have hbi : Finset.range n = (Finset.range (m + 1)).biUnion
        (fun s ↦ (Finset.univ : Finset (Fin (cexBlockSize s))).image
          fun j ↦ cexBlockOffset s + j.val) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
        true_and]
      refine ⟨fun hk ↦ ?_, fun ⟨s, hs, j, hjk⟩ ↦ ?_⟩
      · have hb := cexBlockIdx_bounds k
        have hs : cexBlockIdx k < m + 1 := by
          by_contra hge; have := cexBlockOffset_mono (by omega : m + 1 ≤ cexBlockIdx k)
          change k < cexBlockOffset (m + 1) at hk; omega
        refine ⟨cexBlockIdx k, hs, ⟨k - cexBlockOffset (cexBlockIdx k), by
          rw [cexBlockOffset_succ] at hb; omega⟩, ?_⟩
        exact Nat.add_sub_of_le hb.1
      · subst hjk
        have hle := cexBlockOffset_mono (by omega : s + 1 ≤ m + 1)
        rw [cexBlockOffset_succ] at hle
        have hj := j.isLt
        change cexBlockOffset s + j.val < cexBlockOffset (m + 1)
        omega
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by omega))]
      simp only [cexSystem_block s _, cexSeq, cexSeqRaw, cexBlockIdx_eq s _, cexBlockVec,
        smul_add, Finset.sum_add_distrib, smul_smul]
      congr 1
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul]
        congr 1
        dsimp [cexDelta]; rw [sqrt_cexBlockSize s, cexBlockSize_def]
        push_cast
        have h24 : (2 : ℝ) ^ (48 * (s + 1)) =
            ((2 : ℝ) ^ (19 * (s + 1)) * (2 : ℝ) ^ (24 * (s + 1))) * (2 : ℝ) ^ (5 * (s + 1)) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have h19 : (1 / 2 : ℝ) ^ (16 * (s + 1)) * (1 / 2 : ℝ) ^ (3 * (s + 1)) =
            (1 / 2 : ℝ) ^ (19 * (s + 1)) := by rw [← pow_add]; congr 1; omega
        have hcancel : (1 / 2 : ℝ) ^ (19 * (s + 1)) * (2 : ℝ) ^ (19 * (s + 1)) = 1 := by
          rw [← mul_pow]; norm_num
        rw [h24]; field_simp
        rw [mul_assoc, h19, mul_comm]
        exact hcancel
      · simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← Finset.sum_smul, Finset.mul_sum]
    · intro s₁ _ s₂ _ hs; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_image.mp hk1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hk2 with ⟨j₂, _, heq⟩
      have h1 := cexBlockIdx_eq s₁ j₁; rw [← heq, cexBlockIdx_eq s₂ j₂] at h1; exact hs h1.symm
  have hint_point : ∀ t ∈ Set.Icc ((1 / 2 : ℝ) ^ (m + 3)) ((1 / 2 : ℝ) ^ (m + 2)),
      (2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ (2 * m + 3) ≤
        |∫ x in (0 : ℝ)..t, partialSystemSum cexSystem cexSeq n x| := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    have ht1 : t ≤ 1 := ht.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
    let χ : L2Unit := (memLp_stepIntervalFun 0 t 1).toLp _
    have hps_coe : (partialSystemSumLp cexSystem cexSeq n : ℝ → ℝ) =ᵐ[unitMeasure]
        partialSystemSum cexSystem cexSeq n := partialSystemSumLp_ae_eq cexSystem cexSeq n
    have h_us_val :
        ∀ s ≤ m, inner ℝ (cexCoarseVec s) χ = (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) / 2) * t := by
      intro s hs; dsimp [cexCoarseVec, χ]
      rw [inner_stepUnit_eq_integral (haarStepLp_coe _ _) ht0 ht1]
      dsimp [haarStepRaw]
      rw [dyadicLeft_def, dyadicLeft_def, dyadicRight_def]
      simp only [Nat.cast_zero, zero_div, zero_add, Nat.cast_one]
      have ht_le_mid : t ≤ (1 : ℝ) / ((2 ^ (s + 1 + 1) : ℕ) : ℝ) := by
        refine ht.2.trans ?_
        push_cast
        rw [← one_div_pow (2 : ℝ) (s + 1 + 1)]
        exact pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by omega)
      have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := uIcc_subset_unit le_rfl ht0 ht1
      have hi1 : ∫ x in (0 : ℝ)..t,
          stepIntervalFun 0 (1 / ((2 ^ (s + 1 + 1) : ℕ) : ℝ))
            ((2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) / 2)) x =
          (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) / 2) * t := by
        rw [intervalIntegral.integral_of_le ht0,
          MeasureTheory.setIntegral_congr_ae measurableSet_Ioc
            (g := fun _ ↦ (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) / 2)) ?_,
          MeasureTheory.integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
          univ_inter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht0, smul_eq_mul, mul_comm]
        have hne : ∀ᵐ x ∂MeasureTheory.volume, x ∈ ({t} : Set ℝ)ᶜ :=
          compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton t)
        filter_upwards [hne] with x hxt hx
        rw [stepIntervalFun_def]
        have hlt : x < 1 / ((2 ^ (s + 1 + 1) : ℕ) : ℝ) :=
          (lt_of_le_of_ne hx.2 hxt).trans_le ht_le_mid
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hx.1.le, hlt⟩ hnot
      rw [intervalIntegral.integral_add
        ((intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)).mono_set hsub)
        ((intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)).mono_set hsub),
        hi1, integral_stepIntervalFun_zero_of_le ht0 ht_le_mid, add_zero]
    have h_wsr_le : ∀ (s : ℕ) (r : Fin (cexBlockSize s)),
        |inner ℝ (cexFineVec s r) χ| ≤ (1 / 2 : ℝ) ^ (30 * (s + 1)) := by
      intro s r; dsimp [cexFineVec, χ]
      rw [inner_stepUnit_eq_integral (haarStepLp_coe _ _) ht0 ht1]
      let aw : ℝ := dyadicLeft (60 * (s + 1)) (4 * r.val + 1)
      let mw : ℝ := dyadicLeft (60 * (s + 1) + 1) (2 * (4 * r.val + 1) + 1)
      let bw : ℝ := dyadicRight (60 * (s + 1)) (4 * r.val + 1)
      obtain ⟨_, hawm, hmwb, _⟩ :=
        haarStepRaw_bounds (Nat.lt_of_succ_le (cex_r_bound s r))
      have habs_le : ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |haarStepRaw (60 * (s + 1)) (4 * r.val + 1) x| ≤
            stepIntervalFun aw bw ((2 : ℝ) ^ (30 * (s + 1))) x := by
        intro x _; by_cases hmem : x ∈ Set.Icc aw bw
        · dsimp [haarStepRaw]
          rw [show (2 : ℝ) ^ ((60 * (s + 1) : ℕ) / (2 : ℝ)) = (2 : ℝ) ^ (30 * (s + 1)) by
            rw [show ((60 * (s + 1) : ℕ) : ℝ) / 2 = ((30 * (s + 1) : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]]
          change |stepIntervalFun aw mw ((2 : ℝ) ^ (30 * (s + 1))) x +
            stepIntervalFun mw bw (-((2 : ℝ) ^ (30 * (s + 1)))) x| ≤
            stepIntervalFun aw bw ((2 : ℝ) ^ (30 * (s + 1))) x
          have hpos : (0 : ℝ) < (2 : ℝ) ^ (30 * (s + 1)) := by positivity
          simp only [stepIntervalFun_def]
          by_cases h1 : aw ≤ x ∧ x < mw
          · have h3 : aw ≤ x ∧ x < bw := ⟨h1.1, h1.2.trans_le hmwb⟩
            have h2 : ¬(mw ≤ x ∧ x < bw) := fun h ↦ not_lt.mpr h.1 h1.2
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
              ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), add_zero, abs_of_pos hpos]
          · by_cases h2 : mw ≤ x ∧ x < bw
            · have h3 : aw ≤ x ∧ x < bw := ⟨hawm.trans h2.1, h2.2⟩
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
                ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
                ite_eq_left_iff.mpr (fun h ↦ absurd h3 h), zero_add, abs_neg, abs_of_pos hpos]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
                ite_eq_right_iff.mpr (fun h ↦ absurd h h2), add_zero, abs_zero]
              split_ifs <;> positivity
        · rw [haarStepRaw_zero_outside x (fun h ↦ hmem ⟨h.1, h.2.le⟩), abs_zero]
          simp only [stepIntervalFun_def]; split_ifs <;> positivity
      calc |∫ x in (0 : ℝ)..t, haarStepRaw (60 * (s + 1)) (4 * r.val + 1) x|
          ≤ ∫ x in (0 : ℝ)..1, |haarStepRaw (60 * (s + 1)) (4 * r.val + 1) x| :=
            (intervalIntegral.abs_integral_le_integral_abs ht0).trans
              (intervalIntegral.integral_mono_interval le_rfl ht0 ht1
                (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
                (intervalIntegrable_of_memLp_unit (memLp_haarStepRaw _ _)).abs)
        _ ≤ ∫ x in (0 : ℝ)..1, stepIntervalFun aw bw ((2 : ℝ) ^ (30 * (s + 1))) x :=
            intervalIntegral.integral_mono_on zero_le_one
              (intervalIntegrable_of_memLp_unit (memLp_haarStepRaw _ _)).abs
              (intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)) habs_le
        _ = (2 : ℝ) ^ (30 * (s + 1)) * (bw - aw) :=
            integral_stepIntervalFun_Ioc (by dsimp [aw]; rw [dyadicLeft_def]; positivity)
              (by dsimp [aw, bw]; rw [dyadicLeft_def, dyadicRight_def]; gcongr; omega)
              (by dsimp [bw]; rw [dyadicRight_def, div_le_one (by positivity)]
                  exact_mod_cast cex_r_bound s r)
        _ = (1 / 2 : ℝ) ^ (30 * (s + 1)) := by
            dsimp [aw, bw]; rw [dyadicLeft_def, dyadicRight_def]
            have hdiff : ((4 * r.val + 1 + 1 : ℕ) : ℝ) / ((2 ^ (60 * (s + 1)) : ℕ) : ℝ) -
                ((4 * r.val + 1 : ℕ) : ℝ) / ((2 ^ (60 * (s + 1)) : ℕ) : ℝ) =
                1 / ((2 ^ (60 * (s + 1)) : ℕ) : ℝ) := by
              have hp_ne : ((2 ^ (60 * (s + 1)) : ℕ) : ℝ) ≠ 0 := by positivity
              push_cast; field_simp; ring
            rw [hdiff, one_div]
            push_cast
            have hsplit : (2 : ℝ) ^ (60 * (s + 1)) =
                (2 : ℝ) ^ (30 * (s + 1)) * (2 : ℝ) ^ (30 * (s + 1)) := by
              rw [← pow_add]; congr 1; omega
            rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul,
              ← inv_pow, one_div]
    have h_col_sq : ∀ s : ℕ, ∑ r : Fin (cexBlockSize s),
        (∑ j : Fin (cexBlockSize s), cexMixMatrix s j r) ^ 2 ≤ ((cexBlockSize s : ℕ) : ℝ) :=
      fun s ↦ by
        have hrew : ∑ r : Fin (cexBlockSize s),
            (∑ j : Fin (cexBlockSize s), cexMixMatrix s j r) ^ 2 =
            ∑ j₁ : Fin (cexBlockSize s), ∑ j₂ : Fin (cexBlockSize s),
              (cexMixMatrix s * (cexMixMatrix s)ᵀ) j₁ j₂ := by
          simp only [sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
        rw [hrew]; simp only [cexMixMatrix_mul_transpose s, Finset.sum_sub_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact sub_le_self _ (by positivity)
    have h_wblock : ∀ s : ℕ, |∑ r : Fin (cexBlockSize s),
        (((1 / 2 : ℝ) ^ (16 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (cexBlockSize s), cexMixMatrix s j r) *
          inner ℝ (cexFineVec s r) χ| ≤ (2 : ℝ) ^ (2 * (s + 1)) := fun s ↦ by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (cexBlockSize s)))
        (fun r ↦ |∑ j : Fin (cexBlockSize s), cexMixMatrix s j r|)
        (fun r ↦ |inner ℝ (cexFineVec s r) χ|)
      simp only [sq_abs] at hcs
      have h2 : ∑ r : Fin (cexBlockSize s), inner ℝ (cexFineVec s r) χ ^ 2 ≤
          ((cexBlockSize s : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (30 * (s + 1))) ^ 2 := by
        calc ∑ r : Fin (cexBlockSize s), inner ℝ (cexFineVec s r) χ ^ 2
            ≤ ∑ _r : Fin (cexBlockSize s), ((1 / 2 : ℝ) ^ (30 * (s + 1))) ^ 2 :=
              Finset.sum_le_sum fun r _ ↦ by
                rw [← sq_abs]
                exact sq_le_sq.mpr (by
                  rw [abs_abs, abs_of_pos
                    (show (0 : ℝ) < (1 / 2 : ℝ) ^ (30 * (s + 1)) by positivity)]
                  exact h_wsr_le s r)
          _ = ((cexBlockSize s : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (30 * (s + 1))) ^ 2 := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      calc |∑ r : Fin (cexBlockSize s), (((1 / 2 : ℝ) ^ (16 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) *
              ∑ j : Fin (cexBlockSize s), cexMixMatrix s j r) * inner ℝ (cexFineVec s r) χ|
          ≤ ((1 / 2 : ℝ) ^ (16 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) *
              ∑ r : Fin (cexBlockSize s),
                |∑ j : Fin (cexBlockSize s), cexMixMatrix s j r| *
                  |inner ℝ (cexFineVec s r) χ| := by
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum, abs_mul,
              abs_of_pos (show (0 : ℝ) < (1 / 2 : ℝ) ^ (16 * (s + 1)) / ((s + 1 : ℕ) : ℝ) by
                positivity)]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun r _ ↦ ?_)) (by positivity)
            rw [abs_mul]
        _ ≤ (1 / 2 : ℝ) ^ (16 * (s + 1)) * (Real.sqrt ((cexBlockSize s : ℕ) : ℝ) *
              Real.sqrt (((cexBlockSize s : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (30 * (s + 1))) ^ 2)) :=
            mul_le_mul (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ s + 1)))
              (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (h_col_sq s)) (Real.sqrt_le_sqrt h2)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (2 : ℝ) ^ (2 * (s + 1)) := by
            have hcancel46 : (2 : ℝ) ^ (46 * (s + 1)) * (1 / 2 : ℝ) ^ (46 * (s + 1)) = 1 := by
              rw [← mul_pow]; norm_num
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), sqrt_cexBlockSize s,
              show (1 / 2 : ℝ) ^ (16 * (s + 1)) * ((2 : ℝ) ^ (24 * (s + 1)) *
                ((2 : ℝ) ^ (24 * (s + 1)) * (1 / 2 : ℝ) ^ (30 * (s + 1)))) =
                ((2 : ℝ) ^ (24 * (s + 1)) * (2 : ℝ) ^ (24 * (s + 1))) *
                  ((1 / 2 : ℝ) ^ (16 * (s + 1)) * (1 / 2 : ℝ) ^ (30 * (s + 1))) by ring,
              ← pow_add, ← pow_add,
              show 24 * (s + 1) + 24 * (s + 1) = 48 * (s + 1) by omega,
              show 16 * (s + 1) + 30 * (s + 1) = 46 * (s + 1) by omega,
              show 48 * (s + 1) = 2 * (s + 1) + 46 * (s + 1) by omega,
              pow_add, mul_assoc, hcancel46, mul_one]
    rw [← inner_stepUnit_eq_integral hps_coe ht0 ht1, hP_decomp, sum_inner, Finset.sum_range_succ]
    simp only [inner_add_left, sum_inner, inner_smul_left, RCLike.conj_to_real]
    let main_m : ℝ := ((2 : ℝ) ^ (5 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) * inner ℝ (cexCoarseVec m) χ
    let prev_u : ℝ := ∑ s ∈ Finset.range m,
      ((2 : ℝ) ^ (5 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) * inner ℝ (cexCoarseVec s) χ
    let err_w : ℝ := (∑ s ∈ Finset.range m, ∑ r : Fin (cexBlockSize s),
        (((1 / 2 : ℝ) ^ (16 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (cexBlockSize s), cexMixMatrix s j r) * inner ℝ (cexFineVec s r) χ) +
      ∑ r : Fin (cexBlockSize m), (((1 / 2 : ℝ) ^ (16 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
        ∑ j : Fin (cexBlockSize m), cexMixMatrix m j r) * inner ℝ (cexFineVec m r) χ
    have hprev_nonneg : 0 ≤ prev_u := Finset.sum_nonneg fun s hs ↦ by
      rw [h_us_val s (by have := Finset.mem_range.mp hs; omega)]; positivity
    have hmain_ge : (2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) ≤ main_m := by
      dsimp [main_m]; rw [h_us_val m le_rfl]
      have hamp1 : (1 : ℝ) ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow one_le_two (by positivity)
      calc (2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ)
          = ((2 : ℝ) ^ (4 * m + 2) * ((2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ (m + 3))) /
              ((m + 1 : ℕ) : ℝ) := by
            have hcancel : (2 : ℝ) ^ (m + 3) * (1 / 2 : ℝ) ^ (m + 3) = 1 := by
              rw [← mul_pow]; norm_num
            rw [hcancel, mul_one]
        _ = ((2 : ℝ) ^ (5 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) * (1 * (1 / 2 : ℝ) ^ (m + 3)) := by
            rw [show 5 * (m + 1) = (4 * m + 2) + (m + 3) by omega, pow_add]; ring
        _ ≤ ((2 : ℝ) ^ (5 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
              ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * t) := by gcongr; exact ht.1
    have herr_le : |err_w| ≤ (2 : ℝ) ^ (2 * m + 3) := by
      have hind : ∀ k, ∑ s ∈ Finset.range k, (2 : ℝ) ^ (2 * (s + 1)) ≤ (2 : ℝ) ^ (2 * k + 1) :=
        fun k ↦ by
          induction k with | zero => simp | succ k ih =>
            rw [Finset.sum_range_succ, pow_succ']
            linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
              (show 2 * k + 1 ≤ 2 * (k + 1) by omega)]
      calc |err_w| ≤ (∑ s ∈ Finset.range m, |∑ r : Fin (cexBlockSize s),
              (((1 / 2 : ℝ) ^ (16 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) *
                ∑ j : Fin (cexBlockSize s), cexMixMatrix s j r) * inner ℝ (cexFineVec s r) χ|) +
            |∑ r : Fin (cexBlockSize m), (((1 / 2 : ℝ) ^ (16 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
              ∑ j : Fin (cexBlockSize m), cexMixMatrix m j r) * inner ℝ (cexFineVec m r) χ| :=
            (abs_add_le _ _).trans (add_le_add_left (Finset.abs_sum_le_sum_abs _ _) _)
        _ ≤ ∑ s ∈ Finset.range (m + 1), (2 : ℝ) ^ (2 * (s + 1)) := by
            rw [Finset.sum_range_succ]
            exact add_le_add (Finset.sum_le_sum fun s _ ↦ h_wblock s) (h_wblock m)
        _ ≤ (2 : ℝ) ^ (2 * m + 3) := hind (m + 1)
    have htot_eq : (∑ s ∈ Finset.range m,
          (((2 : ℝ) ^ (5 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) * inner ℝ (cexCoarseVec s) χ +
          ∑ r : Fin (cexBlockSize s), (((1 / 2 : ℝ) ^ (16 * (s + 1)) / ((s + 1 : ℕ) : ℝ)) *
            ∑ j : Fin (cexBlockSize s), cexMixMatrix s j r) * inner ℝ (cexFineVec s r) χ)) +
        (((2 : ℝ) ^ (5 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) * inner ℝ (cexCoarseVec m) χ +
          ∑ r : Fin (cexBlockSize m), (((1 / 2 : ℝ) ^ (16 * (m + 1)) / ((m + 1 : ℕ) : ℝ)) *
            ∑ j : Fin (cexBlockSize m), cexMixMatrix m j r) * inner ℝ (cexFineVec m r) χ) =
        main_m + prev_u + err_w := by
      dsimp [main_m, prev_u, err_w]; rw [Finset.sum_add_distrib]; ring
    rw [htot_eq]; linarith [le_abs_self (main_m + prev_u + err_w), (abs_le.mp herr_le).1]
  rw [meanAntiderivativeNorm_def]
  let i_lo : ℕ := Nat.ceil ((n : ℝ) * (1 / 2 : ℝ) ^ (m + 3))
  let i_hi : ℕ := Nat.floor ((n : ℝ) * (1 / 2 : ℝ) ^ (m + 2))
  have hsub_Icc : Finset.Icc i_lo i_hi ⊆ Finset.Icc 1 (n - 1) := by
    intro i hi; rw [Finset.mem_Icc] at hi ⊢
    have hlo1 : 1 ≤ i_lo := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have := Nat.ceil_eq_zero.mp h0
      linarith [show (0 : ℝ) < (n : ℝ) * (1 / 2 : ℝ) ^ (m + 3) by positivity]
    have hhi_lt : i_hi < n := by
      exact_mod_cast (Nat.floor_le (by positivity)).trans_lt
        (mul_lt_of_lt_one_right hn_pos (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
    omega
  have hcard_Icc : (n : ℝ) * (1 / 2 : ℝ) ^ (m + 4) ≤ ((Finset.Icc i_lo i_hi).card : ℝ) := by
    have hlo_le : (i_lo : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (m + 3) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hhi_ge : (n : ℝ) * (1 / 2 : ℝ) ^ (m + 2) - 1 ≤ (i_hi : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) * (1 / 2 : ℝ) ^ (m + 2))]
    have hn_ge : (2 : ℝ) ^ (m + 4) ≤ (n : ℝ) := by
      have hn_nat : 2 ^ (m + 4) ≤ n := by
        have h1 : 2 ^ (m + 4) ≤ cexBlockSize m := by
          rw [cexBlockSize_def]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : cexBlockOffset m + cexBlockSize m ≤ n := by
          dsimp [n]; rw [cexBlockOffset_succ]
        omega
      exact_mod_cast hn_nat
    have h1_le : (1 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (m + 4) := by
      calc (1 : ℝ) = (2 : ℝ) ^ (m + 4) * (1 / 2 : ℝ) ^ (m + 4) := by
            rw [← mul_pow]; norm_num
        _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (m + 4) :=
            mul_le_mul_of_nonneg_right hn_ge (by positivity)
    have hspan : (n : ℝ) * (1 / 2 : ℝ) ^ (m + 4) ≤ (i_hi : ℝ) + 1 - (i_lo : ℝ) := by
      have hhalf : (n : ℝ) * (1 / 2 : ℝ) ^ (m + 2) - (n : ℝ) * (1 / 2 : ℝ) ^ (m + 3) =
          2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (m + 4)) := by
        rw [show m + 3 = (m + 2) + 1 by omega, show m + 4 = (m + 2) + 2 by omega,
          pow_succ, pow_succ]; ring
      linarith
    have hle_nat : i_lo ≤ i_hi + 1 := by
      exact_mod_cast (by
        linarith [show (0 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (m + 4) by positivity] :
          (i_lo : ℝ) ≤ (i_hi : ℝ) + 1)
    rw [Nat.card_Icc, Nat.cast_sub hle_nat, Nat.cast_add, Nat.cast_one]; exact hspan
  have hm_ge10 : 10 ≤ m := le_max_right _ 10
  have hm1_ge := hm₁ m ((le_max_left m₁ N₀).trans (le_max_left _ 10))
  have hm1_pos : 0 ≤ (2 : ℝ) ^ (3 * m) / (4 * ((m + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (m + 1) := by
    linarith [le_max_right M 0]
  have hval_nonneg : 0 ≤ (2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ (2 * m + 3) := by
    have h2 : (2 : ℝ) ^ (m + 4) *
        ((2 : ℝ) ^ (3 * m) / (4 * ((m + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (m + 1)) =
        (2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ (2 * m + 5) := by
      rw [show 4 * m + 2 = (m + 2) + 3 * m by omega, show 2 * m + 5 = (m + 4) + (m + 1) by omega,
        show m + 4 = (m + 2) + 2 by omega, pow_add, pow_add]; field_simp; ring
    have h3 : (2 : ℝ) ^ (2 * m + 3) ≤ (2 : ℝ) ^ (2 * m + 5) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (m + 4) by positivity]
  calc M ≤ max M 0 + 1 := (le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)
    _ ≤ (2 : ℝ) ^ (3 * m) / (4 * ((m + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ (m + 1) := hm1_ge
    _ = (1 / 2 : ℝ) ^ (m + 4) *
          ((2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ (2 * m + 5)) := by
        have h1 : (1 / 2 : ℝ) ^ (m + 4) * (2 : ℝ) ^ (4 * m + 2) = (2 : ℝ) ^ (3 * m) / 4 := by
          have hcancel : (1 / 2 : ℝ) ^ (m + 4) * (2 : ℝ) ^ (m + 4) = 1 := by
            rw [← mul_pow]; norm_num
          calc (1 / 2 : ℝ) ^ (m + 4) * (2 : ℝ) ^ (4 * m + 2)
              = ((1 / 2 : ℝ) ^ (m + 4) * (2 : ℝ) ^ (m + 4)) * (2 : ℝ) ^ (3 * m - 2) := by
                rw [show 4 * m + 2 = (m + 4) + (3 * m - 2) by omega, pow_add]; ring
            _ = (2 : ℝ) ^ (3 * m - 2) := by rw [hcancel, one_mul]
            _ = (2 : ℝ) ^ (3 * m) / 4 := by
                rw [show 3 * m = (3 * m - 2) + 2 by omega, pow_add]; norm_num
        have h2 : (1 / 2 : ℝ) ^ (m + 4) * (2 : ℝ) ^ (2 * m + 5) = (2 : ℝ) ^ (m + 1) := by
          have hcancel : (1 / 2 : ℝ) ^ (m + 4) * (2 : ℝ) ^ (m + 4) = 1 := by
            rw [← mul_pow]; norm_num
          calc (1 / 2 : ℝ) ^ (m + 4) * (2 : ℝ) ^ (2 * m + 5)
              = ((1 / 2 : ℝ) ^ (m + 4) * (2 : ℝ) ^ (m + 4)) * (2 : ℝ) ^ (m + 1) := by
                rw [show 2 * m + 5 = (m + 4) + (m + 1) by omega, pow_add]; ring
            _ = (2 : ℝ) ^ (m + 1) := by rw [hcancel, one_mul]
        rw [mul_sub, mul_div_assoc', h1, h2]; ring
    _ ≤ (1 / 2 : ℝ) ^ (m + 4) *
          ((2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ (2 * m + 3)) := by
        gcongr
        · norm_num
        · omega
    _ = (1 / (n : ℝ)) * (((n : ℝ) * (1 / 2 : ℝ) ^ (m + 4)) *
          ((2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ (2 * m + 3))) := by
        field_simp [hn_pos.ne']
    _ ≤ (1 / (n : ℝ)) * (((Finset.Icc i_lo i_hi).card : ℝ) *
          ((2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ (2 * m + 3))) := by gcongr
    _ = (1 / (n : ℝ)) * ∑ _i ∈ Finset.Icc i_lo i_hi,
          ((2 : ℝ) ^ (4 * m + 2) / ((m + 1 : ℕ) : ℝ) - (2 : ℝ) ^ (2 * m + 3)) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    _ ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc i_lo i_hi,
          |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum cexSystem cexSeq n x| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ hint_point _ ?_)
          (by positivity)
        rw [Finset.mem_Icc] at hi
        exact ⟨(le_div_iff₀ hn_pos).mpr
            (by linarith [Nat.le_ceil ((n : ℝ) * (1 / 2 : ℝ) ^ (m + 3)),
              (Nat.cast_le.mpr hi.1 : (i_lo : ℝ) ≤ i)]),
          (div_le_iff₀ hn_pos).mpr
            (by linarith [(Nat.cast_le.mpr hi.2 : (i : ℝ) ≤ i_hi),
              Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (m + 2) by positivity)])⟩
    _ ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 (n - 1),
          |∫ x in (0 : ℝ)..((i : ℝ) / (n : ℝ)), partialSystemSum cexSystem cexSeq n x| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ abs_nonneg _)
          (by positivity)

private lemma cex_fineVec_inner_le (g : LipOneUnit) (m : ℕ) (r : Fin (cexBlockSize m)) :
    |onsCoeff cexSystem (lipOneExtend g) (cexBlockOffset m + r.val)| ≤
      (2 * ‖g‖) * (1 / 2 : ℝ) ^ (27 * (m + 1)) := by
  have hfin : IsFiniteMeasure unitMeasure := isFiniteMeasure_unitMeasure
  have hg_memLp : MemLp (lipOneExtend g) 2 unitMeasure :=
    MemLp.of_bound (continuous_lipOneExtend g).aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_lipOneExtend_le_norm g x)
  let gLp : L2Unit := hg_memLp.toLp (lipOneExtend g)
  have hgLp_norm : ‖gLp‖ ≤ ‖g‖ := by
    have hsq : ‖gLp‖ ^ 2 ≤ ‖g‖ ^ 2 := by
      rw [← @real_inner_self_eq_norm_sq L2Unit _ _ gLp, MeasureTheory.L2.inner_def]
      have h1 : (fun x ↦ inner ℝ ((gLp : ℝ → ℝ) x) ((gLp : ℝ → ℝ) x)) =ᵐ[unitMeasure]
          fun x ↦ lipOneExtend g x ^ 2 := by
        filter_upwards [hg_memLp.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, sq]
      rw [MeasureTheory.integral_congr_ae h1, integral_unitMeasure]
      calc ∫ x in (0 : ℝ)..1, lipOneExtend g x ^ 2
          ≤ ∫ _ in (0 : ℝ)..1, ‖g‖ ^ 2 := intervalIntegral.integral_mono_on zero_le_one
            ((continuous_lipOneExtend g).pow 2).continuousOn.intervalIntegrable
            intervalIntegrable_const
            fun x _ ↦ sq_le_sq.mpr
              (by rw [abs_of_nonneg (norm_nonneg g)]; exact abs_lipOneExtend_le_norm g x)
        _ = ‖g‖ ^ 2 := by simp
    nlinarith [norm_nonneg gLp, norm_nonneg g]
  have hcoeff_inner : ∀ k, onsCoeff cexSystem (lipOneExtend g) k = inner ℝ gLp (cexSystem k) :=
    fun k ↦ by
      rw [onsCoeff_def, MeasureTheory.L2.inner_def]
      have h1 : (fun x ↦ inner ℝ ((gLp : ℝ → ℝ) x) ((cexSystem k : ℝ → ℝ) x)) =ᵐ[unitMeasure]
          fun x ↦ lipOneExtend g x * (cexSystem k : ℝ → ℝ) x := by
        filter_upwards [hg_memLp.coeFn_toLp] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [MeasureTheory.integral_congr_ae h1, integral_unitMeasure]
  have hw_coeff : ∀ r' : Fin (cexBlockSize m),
      |inner ℝ gLp (cexFineVec m r')| ≤ ‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1)) := fun r' ↦ by
    let aw : ℝ := dyadicLeft (60 * (m + 1)) (4 * r'.val + 1)
    let mw : ℝ := dyadicLeft (60 * (m + 1) + 1) (2 * (4 * r'.val + 1) + 1)
    let bw : ℝ := dyadicRight (60 * (m + 1)) (4 * r'.val + 1)
    have hrw_inn : inner ℝ gLp (cexFineVec m r') =
        ∫ x in (0 : ℝ)..1, lipOneExtend g x * haarStepRaw (60 * (m + 1)) (4 * r'.val + 1) x := by
      dsimp [cexFineVec]
      rw [MeasureTheory.L2.inner_def]
      have h1 : (fun x ↦ inner ℝ ((gLp : ℝ → ℝ) x)
          ((haarStepLp (60 * (m + 1)) (4 * r'.val + 1) : ℝ → ℝ) x)) =ᵐ[unitMeasure]
          fun x ↦ lipOneExtend g x * haarStepRaw (60 * (m + 1)) (4 * r'.val + 1) x := by
        filter_upwards [hg_memLp.coeFn_toLp,
          haarStepLp_coe (60 * (m + 1)) (4 * r'.val + 1)] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [MeasureTheory.integral_congr_ae h1, integral_unitMeasure]
    obtain ⟨haw0, hawm, hmwb, hbw1⟩ :=
      haarStepRaw_bounds (Nat.lt_of_succ_le (cex_r_bound m r'))
    have hcongr :
        ∫ x in (0 : ℝ)..1, lipOneExtend g x * haarStepRaw (60 * (m + 1)) (4 * r'.val + 1) x =
        ∫ x in (0 : ℝ)..1,
          (stepIntervalFun aw mw ((2 : ℝ) ^ (30 * (m + 1))) x * lipOneExtend g x +
           stepIntervalFun mw bw (-((2 : ℝ) ^ (30 * (m + 1)))) x * lipOneExtend g x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have hamp : (2 : ℝ) ^ (((60 * (m + 1) : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (30 * (m + 1)) := by
        rw [show ((60 * (m + 1) : ℕ) : ℝ) / 2 = ((30 * (m + 1) : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      dsimp [haarStepRaw, aw, mw, bw]
      rw [hamp]; ring
    have haw_step : aw + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1) = mw := by
      dsimp [aw, mw]; rw [dyadicLeft_def, dyadicLeft_def, pow_succ', one_div, inv_pow]; push_cast
      have hp_ne : (2 : ℝ) ^ (60 * (m + 1)) ≠ 0 := by positivity
      field_simp; ring
    have hmw_step : mw + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1) = bw := by
      dsimp [mw, bw]; rw [dyadicLeft_def, dyadicRight_def, pow_succ', one_div, inv_pow]; push_cast
      have hp_ne : (2 : ℝ) ^ (60 * (m + 1)) ≠ 0 := by positivity
      field_simp; ring
    have hshift : ∫ x in mw..bw, lipOneExtend g x =
        ∫ x in aw..mw, lipOneExtend g (x + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1)) := by
      have hc := intervalIntegral.integral_comp_add_right (fun x ↦ lipOneExtend g x)
        ((1 / 2 : ℝ) ^ (60 * (m + 1) + 1)) (a := aw) (b := mw)
      rw [haw_step, hmw_step] at hc; exact hc.symm
    have hcont_shift : Continuous fun x ↦ lipOneExtend g (x + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1)) :=
      (continuous_lipOneExtend g).comp (continuous_id.add continuous_const)
    rw [hrw_inn, hcongr, intervalIntegral.integral_add
      ((intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)).mul_continuousOn
        (continuous_lipOneExtend g).continuousOn)
      ((intervalIntegrable_of_memLp_unit (memLp_stepIntervalFun _ _ _)).mul_continuousOn
        (continuous_lipOneExtend g).continuousOn),
      integral_stepIntervalFun_mul_continuous haw0 hawm (hmwb.trans hbw1)
        (continuous_lipOneExtend g),
      integral_stepIntervalFun_mul_continuous (haw0.trans hawm) hmwb hbw1
        (continuous_lipOneExtend g),
      hshift, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      ← intervalIntegral.integral_sub ((continuous_lipOneExtend g).intervalIntegrable aw mw)
        (hcont_shift.intervalIntegrable aw mw),
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (30 * (m + 1)))]
    have hint_lip :
        |∫ x in aw..mw,
          (lipOneExtend g x - lipOneExtend g (x + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1)))| ≤
        ‖g‖ * (1 / 2 : ℝ) ^ (120 * (m + 1) + 1) := by
      calc |∫ x in aw..mw,
            (lipOneExtend g x - lipOneExtend g (x + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1)))|
          ≤ ∫ x in aw..mw,
              |lipOneExtend g x - lipOneExtend g (x + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1))| :=
            intervalIntegral.abs_integral_le_integral_abs hawm
        _ ≤ ∫ _ in aw..mw, (‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1) + 1)) :=
            intervalIntegral.integral_mono_on hawm
              (((continuous_lipOneExtend g).sub hcont_shift).intervalIntegrable aw mw).abs
              intervalIntegrable_const fun x _ ↦ by
                have hd := (lipschitzWith_lipOneExtend g).dist_le_mul x
                  (x + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1))
                simpa [Real.dist_eq, sub_add_cancel_left, abs_neg,
                  abs_of_pos
                    (show (0 : ℝ) < (1 / 2 : ℝ) ^ (60 * (m + 1) + 1) by positivity)] using hd
        _ = (‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1) + 1)) * (mw - aw) := by
            simp [smul_eq_mul]; ring
        _ ≤ ‖g‖ * (1 / 2 : ℝ) ^ (120 * (m + 1) + 1) := by
            have hlen : mw - aw = (1 / 2 : ℝ) ^ (60 * (m + 1) + 1) := by linarith [haw_step]
            rw [hlen, mul_assoc, ← pow_add,
              show 60 * (m + 1) + 1 + (60 * (m + 1) + 1) = 120 * (m + 1) + 2 by omega]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
                (show 120 * (m + 1) + 1 ≤ 120 * (m + 1) + 2 by omega))
              (norm_nonneg g)
    calc (2 : ℝ) ^ (30 * (m + 1)) *
          |∫ x in aw..mw,
            (lipOneExtend g x - lipOneExtend g (x + (1 / 2 : ℝ) ^ (60 * (m + 1) + 1)))|
        ≤ (2 : ℝ) ^ (30 * (m + 1)) * (‖g‖ * (1 / 2 : ℝ) ^ (120 * (m + 1) + 1)) :=
          mul_le_mul_of_nonneg_left hint_lip (by positivity)
      _ = ‖g‖ * (((2 : ℝ) ^ (30 * (m + 1)) * (1 / 2 : ℝ) ^ (30 * (m + 1))) *
            (1 / 2 : ℝ) ^ (90 * (m + 1) + 1)) := by
          rw [show 120 * (m + 1) + 1 = 30 * (m + 1) + (90 * (m + 1) + 1) by omega, pow_add]; ring
      _ ≤ ‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1)) := by
          rw [← mul_pow]; norm_num
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
              (show 60 * (m + 1) ≤ 90 * (m + 1) + 1 by omega))
            (norm_nonneg g)
  rw [hcoeff_inner, cexSystem_block]; dsimp [cexBlockVec]
  simp only [inner_add_right, inner_smul_right, inner_sum]
  have hterm1 : |cexDelta m / Real.sqrt ((cexBlockSize m : ℕ) : ℝ) *
      inner ℝ gLp (cexCoarseVec m)| ≤ ‖g‖ * (1 / 2 : ℝ) ^ (27 * (m + 1)) := by
    rw [abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ cexDelta m / Real.sqrt ((cexBlockSize m : ℕ) : ℝ) by
        dsimp [cexDelta]; positivity)]
    have hdiv :
        cexDelta m / Real.sqrt ((cexBlockSize m : ℕ) : ℝ) = (1 / 2 : ℝ) ^ (27 * (m + 1)) := by
      dsimp [cexDelta]; rw [sqrt_cexBlockSize m,
        show 27 * (m + 1) = 3 * (m + 1) + 24 * (m + 1) by omega, pow_add, div_eq_mul_inv,
        ← inv_pow]; norm_num
    rw [hdiv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (27 * (m + 1)) by positivity)
    exact (abs_real_inner_le_norm gLp (cexCoarseVec m)).trans (by
      have hn1 : ‖cexCoarseVec m‖ = 1 := norm_haarStepLp (by positivity : 0 < 2 ^ (m + 1))
      rw [hn1, mul_one]; exact hgLp_norm)
  have hterm2 : |∑ r' : Fin (cexBlockSize m), cexMixMatrix m r r' * inner ℝ gLp (cexFineVec m r')| ≤
      ‖g‖ * (1 / 2 : ℝ) ^ (27 * (m + 1)) := by
    have hrow_sq : ∑ r' : Fin (cexBlockSize m), cexMixMatrix m r r' ^ 2 ≤ 1 := by
      have hcc := cexMixMatrix_mul_transpose m r r
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq, ↓reduceIte] at hcc
      linarith [show 0 ≤ (cexDelta m) ^ 2 / ((cexBlockSize m : ℕ) : ℝ) by positivity]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (cexBlockSize m)))
      (fun r' ↦ |cexMixMatrix m r r'|) (fun r' ↦ |inner ℝ gLp (cexFineVec m r')|)
    simp only [sq_abs] at hcs
    have h2 : ∑ r' : Fin (cexBlockSize m), inner ℝ gLp (cexFineVec m r') ^ 2 ≤
        ((cexBlockSize m : ℕ) : ℝ) * (‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1))) ^ 2 := by
      calc ∑ r' : Fin (cexBlockSize m), inner ℝ gLp (cexFineVec m r') ^ 2
          ≤ ∑ _r' : Fin (cexBlockSize m), (‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1))) ^ 2 :=
            Finset.sum_le_sum fun r' _ ↦ by
              rw [← sq_abs]
              exact sq_le_sq.mpr (by
                rw [abs_abs, abs_of_nonneg
                  (show (0 : ℝ) ≤ ‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1)) by positivity)]
                exact hw_coeff r')
        _ = ((cexBlockSize m : ℕ) : ℝ) * (‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1))) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    calc |∑ r' : Fin (cexBlockSize m), cexMixMatrix m r r' * inner ℝ gLp (cexFineVec m r')|
        ≤ ∑ r' : Fin (cexBlockSize m), |cexMixMatrix m r r'| * |inner ℝ gLp (cexFineVec m r')| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ (abs_mul _ _).le)
      _ ≤ Real.sqrt (∑ r' : Fin (cexBlockSize m), cexMixMatrix m r r' ^ 2) *
            Real.sqrt (∑ r' : Fin (cexBlockSize m), inner ℝ gLp (cexFineVec m r') ^ 2) := hcs
      _ ≤ 1 * Real.sqrt
            (((cexBlockSize m : ℕ) : ℝ) * (‖g‖ * (1 / 2 : ℝ) ^ (60 * (m + 1))) ^ 2) :=
          mul_le_mul ((Real.sqrt_le_sqrt hrow_sq).trans (by norm_num))
            (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) zero_le_one
      _ = ‖g‖ * (1 / 2 : ℝ) ^ (36 * (m + 1)) := by
          rw [one_mul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
            sqrt_cexBlockSize m,
            show 60 * (m + 1) = 24 * (m + 1) + 36 * (m + 1) by omega, pow_add]
          have hcancel : (2 : ℝ) ^ (24 * (m + 1)) * (1 / 2 : ℝ) ^ (24 * (m + 1)) = 1 := by
            rw [← mul_pow]; norm_num
          linear_combination (‖g‖ * (1 / 2 : ℝ) ^ (36 * (m + 1))) * hcancel
      _ ≤ ‖g‖ * (1 / 2 : ℝ) ^ (27 * (m + 1)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by omega))
            (norm_nonneg g)
  linarith [abs_add_le (cexDelta m / Real.sqrt ((cexBlockSize m : ℕ) : ℝ) *
      inner ℝ gLp (cexCoarseVec m))
    (∑ r' : Fin (cexBlockSize m), cexMixMatrix m r r' * inner ℝ gLp (cexFineVec m r'))]

/-- **Quantifier counterexample for Theorem 3.2**: for `ε = 1 / 2`, there exist an orthonormal
system `(φ_n)` and a sequence `b ∈ ℓ_{q(1/2)} = ℓ³` with `limsup_{n → ∞} M_n(b) = +∞`, yet for
`ε' = 1 / 10 ∈ (0, 1)` (with `ε' < 1 / 2`) the series `∑_{n=0}^∞ |C_n(g)|^{2 - ε'}` converges for
every `g ∈ Lip₁([0, 1])`. -/
theorem theorem2_unrestricted_eps_counterexample :
    ∃ (φ : ℕ → L2Unit) (b : lpSeq (conjQ (1 / 2))),
      Orthonormal ℝ φ ∧
      (∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M ≤ meanAntiderivativeNorm φ b n) ∧
      ∃ ε' ∈ Set.Ioo (0 : ℝ) 1,
        ∀ g : LipOneUnit, Summable (fun n ↦ |onsCoeff φ (lipOneExtend g) n| ^ (2 - ε')) := by
  refine ⟨cexSystem, cexSeq, orthonormal_cexSystem, cexSeq_unbounded, 1 / 10, by norm_num, ?_⟩
  intro g
  have hblk_rpow : ∀ (m : ℕ) (j : Fin (cexBlockSize m)),
      |onsCoeff cexSystem (lipOneExtend g) (cexBlockOffset m + j.val)| ^ (2 - (1 / 10 : ℝ)) ≤
        (2 * ‖g‖) ^ (19 / 10 : ℝ) * (1 / 2 : ℝ) ^ (51 * (m + 1)) := fun m j ↦ by
    rw [show (2 : ℝ) - 1 / 10 = 19 / 10 by norm_num]
    calc |onsCoeff cexSystem (lipOneExtend g) (cexBlockOffset m + j.val)| ^ (19 / 10 : ℝ)
        ≤ ((2 * ‖g‖) * (1 / 2 : ℝ) ^ (27 * (m + 1))) ^ (19 / 10 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) (cex_fineVec_inner_le g m j) (by norm_num)
      _ = (2 * ‖g‖) ^ (19 / 10 : ℝ) * ((1 / 2 : ℝ) ^ (27 * (m + 1))) ^ (19 / 10 : ℝ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 * ‖g‖) ^ (19 / 10 : ℝ) * (1 / 2 : ℝ) ^ (51 * (m + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            (by push_cast; linarith)
  have hgeom_sum : Summable (fun m : ℕ ↦
      (2 * ‖g‖) ^ (19 / 10 : ℝ) * (1 / 2 : ℝ) ^ (3 * (m + 1))) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (fun a b h ↦ by omega)).mul_left _
  refine summable_of_sum_range_le
    (c := ∑' m : ℕ, (2 * ‖g‖) ^ (19 / 10 : ℝ) * (1 / 2 : ℝ) ^ (3 * (m + 1)))
    (fun _ ↦ by positivity) fun K ↦
    (sum_range_le_sum_blocks cexBlockOffset_zero cexBlockOffset_succ cexBlockSize_pos
      (fun _ ↦ by positivity) K).trans ?_
  calc ∑ m ∈ Finset.range K, ∑ j : Fin (cexBlockSize m),
        |onsCoeff cexSystem (lipOneExtend g) (cexBlockOffset m + j.val)| ^ (2 - (1 / 10 : ℝ))
      ≤ ∑ m ∈ Finset.range K, (2 * ‖g‖) ^ (19 / 10 : ℝ) * (1 / 2 : ℝ) ^ (3 * (m + 1)) := by
        refine Finset.sum_le_sum fun m _ ↦ (Finset.sum_le_sum fun j _ ↦ hblk_rpow m j).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [cexBlockSize_def]; push_cast
        rw [show 51 * (m + 1) = 48 * (m + 1) + 3 * (m + 1) by omega, pow_add]
        have hcancel : (2 : ℝ) ^ (48 * (m + 1)) * (1 / 2 : ℝ) ^ (48 * (m + 1)) = 1 := by
          rw [← mul_pow]; norm_num
        linear_combination ((2 * ‖g‖) ^ (19 / 10 : ℝ) * (1 / 2 : ℝ) ^ (3 * (m + 1))) * hcancel
    _ ≤ ∑' m : ℕ, (2 * ‖g‖) ^ (19 / 10 : ℝ) * (1 / 2 : ℝ) ^ (3 * (m + 1)) :=
        hgeom_sum.sum_le_tsum _ fun _ _ ↦ by positivity

end Papers.arxiv_2310_02194
