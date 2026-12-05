module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.PeriodicScale
public import Papers.arxiv_2312_04454.SignChange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Balanced-Boundary Sign-Change Lemma (Lemma 4)

Formalization of Lemma 4 (`lemtrivial`, `main.tex:519-538`) from Section 6 of Benjamin Bedert,
*"On the zeros of reciprocal Littlewood polynomials"* (`arXiv:2312.04454v1`), proved under standard
Lean axioms via direct roots at `n / N` when interior terms vanish and via Parseval's theorem on
`[0, 1]` plus `lem2` and `signchange` otherwise.

## Main declarations

- `lemtrivial`: Lemma 4 (`main.tex:519-538`), proving that for every `C` there exists `N ∈ 𝓝`
  whose function `G_N(θ) = Im(∑_{j=0}^l B_j^{(N)}(θ) e(ρ_j N θ))` has at least `C` zeros in
  `[0, 1]` whenever `B_l^{(N)}(θ) = -B_0^{(N)}(θ)` holds for infinitely many `N ∈ 𝓝`.

## Source correspondence

- `main.tex:519-538`: statement and proof of Lemma 4.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Complex Real Set Finset Filter

private lemma parseval_unit_int_trig_sum_ge_one {K : ℕ} {coeff : ℕ → ℤ} {freq : ℕ → ℤ}
    (hex : ∃ θ₀ : ℝ,
      (∑ k ∈ Finset.range K, (coeff k : ℂ) * eUnit ((freq k : ℝ) * θ₀)) ≠ 0) :
    ∃ γ ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ ‖∑ k ∈ Finset.range K, (coeff k : ℂ) * eUnit ((freq k : ℝ) * γ)‖ := by
  classical
  let f : ℝ → ℂ := fun θ ↦ ∑ k ∈ Finset.range K, (coeff k : ℂ) * eUnit ((freq k : ℝ) * θ)
  let S : Finset ℤ := (Finset.range K).image freq
  let c : ℤ → ℂ := fun m ↦ ∑ k ∈ (Finset.range K).filter (fun k ↦ freq k = m), (coeff k : ℂ)
  have hf_eq : ∀ θ : ℝ, f θ = ∑ m ∈ S, c m * eUnit ((m : ℝ) * θ) := fun θ ↦ by
    dsimp only [f, c, S]
    rw [← Finset.sum_fiberwise_of_maps_to (t := S)
      (fun k hk ↦ Finset.mem_image_of_mem freq hk)
      (fun k ↦ (coeff k : ℂ) * eUnit ((freq k : ℝ) * θ))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2]
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (by
      simp_rw [eUnit_apply]
      exact Complex.continuous_exp.comp (((continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul
          continuous_const)))
  have hS_ne : ∃ m ∈ S, c m ≠ 0 := by
    by_contra! hall
    rcases hex with ⟨θ₀, hθ₀⟩
    apply hθ₀
    change f θ₀ = 0
    rw [hf_eq θ₀]
    exact Finset.sum_eq_zero fun m hm ↦ by simp [hall m hm]
  rcases hS_ne with ⟨m₀, hm₀S, hm₀_nz⟩
  have hm₀_int : ∃ z₀ : ℤ, c m₀ = (z₀ : ℂ) :=
    ⟨∑ k ∈ (Finset.range K).filter (fun k ↦ freq k = m₀), coeff k, by
      dsimp only [c]; push_cast; rfl⟩
  rcases hm₀_int with ⟨z₀, hz₀⟩
  have hz₀_nz : z₀ ≠ 0 := fun h ↦ hm₀_nz (by rw [hz₀, h, Int.cast_zero])
  have hcm0_ge : (1 : ℝ) ≤ ‖c m₀‖ ^ 2 := by
    rw [hz₀, Complex.norm_intCast, ← Int.cast_abs, ← Int.cast_pow, sq_abs]
    have h1 : (1 : ℤ) ≤ z₀ ^ 2 := by nlinarith [mul_self_pos.mpr hz₀_nz]
    exact_mod_cast h1
  have hparse : ∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 = ∑ m ∈ S, ‖c m‖ ^ 2 := by
    have heq : (fun θ : ℝ ↦ ‖f θ‖ ^ 2) =
        fun θ : ℝ ↦ ((∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * θ)) *
          starRingEnd ℂ
            (∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * θ))).re := by
      ext θ
      have hfθ : f θ = ∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * θ) := by
        rw [hf_eq θ]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        congr 1; rw [eUnit_apply]; congr 1; push_cast; ring
      rw [← hfθ, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hprod_int : ∀ m₁ ∈ S, ∀ m₂ ∈ S,
        ∫ θ in (0 : ℝ)..1,
          (c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            starRingEnd ℂ (c m₂ * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))).re =
          if m₁ = m₂ then ‖c m₁‖ ^ 2 else 0 := fun m₁ _ m₂ _ ↦ by
      have hterm : (fun θ : ℝ ↦
          (c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            starRingEnd ℂ (c m₂ * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))).re) =
          fun θ : ℝ ↦
            ((c m₁ * starRingEnd ℂ (c m₂)) * eUnit (((m₁ - m₂ : ℤ) : ℝ) * θ)).re := by
        ext θ
        have hconj : starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ)) =
            Complex.exp (-(2 * Real.pi * Complex.I * (m₂ : ℂ) * θ)) := by
          rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
          ring
        rw [map_mul, hconj]
        have hexp : Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            Complex.exp (-(2 * Real.pi * Complex.I * (m₂ : ℂ) * θ)) =
            eUnit (((m₁ - m₂ : ℤ) : ℝ) * θ) := by
          rw [← Complex.exp_add, eUnit_apply]; congr 1; push_cast; ring
        rw [show c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            (starRingEnd ℂ (c m₂) * Complex.exp (-(2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))) =
            (c m₁ * starRingEnd ℂ (c m₂)) *
              (Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
                Complex.exp (-(2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))) by ring, hexp]
      rw [hterm]
      by_cases heq12 : m₁ = m₂
      · subst heq12
        simp only [sub_self, Int.cast_zero, zero_mul, eUnit_zero, mul_one, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re, ↓reduceIte, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul, one_mul]
      · simp only [heq12, ↓reduceIte]
        have hd : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr heq12
        have hkC : (2 * (Real.pi : ℂ) * ((m₁ - m₂ : ℤ) : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Int.cast_ne_zero.mpr hd))
            Complex.I_ne_zero
        let F : ℝ → ℂ := fun θ ↦ (c m₁ * starRingEnd ℂ (c m₂)) *
          eUnit (((m₁ - m₂ : ℤ) : ℝ) * θ) /
            (2 * (Real.pi : ℂ) * ((m₁ - m₂ : ℤ) : ℂ) * Complex.I)
        have hF : ∀ θ : ℝ, HasDerivAt (fun x ↦ (F x).re)
            (((c m₁ * starRingEnd ℂ (c m₂)) * eUnit (((m₁ - m₂ : ℤ) : ℝ) * θ)).re) θ := fun θ ↦ by
          have hl : HasDerivAt (fun x : ℝ ↦ (2 * (Real.pi : ℂ) *
              ((m₁ - m₂ : ℤ) : ℂ) * Complex.I) * (x : ℂ))
              (2 * (Real.pi : ℂ) * ((m₁ - m₂ : ℤ) : ℂ) * Complex.I) θ := by
            simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul _
          have hFeq : F = fun x : ℝ ↦ (c m₁ * starRingEnd ℂ (c m₂)) *
              Complex.exp ((2 * (Real.pi : ℂ) * ((m₁ - m₂ : ℤ) : ℂ) * Complex.I) * (x : ℂ)) /
                (2 * (Real.pi : ℂ) * ((m₁ - m₂ : ℤ) : ℂ) * Complex.I) := by
            ext x; dsimp only [F]; rw [eUnit_apply]; congr 3; push_cast; ring
          have hc : HasDerivAt F
              ((c m₁ * starRingEnd ℂ (c m₂)) * eUnit (((m₁ - m₂ : ℤ) : ℝ) * θ)) θ := by
            rw [hFeq]
            have h1 := ((hl.cexp).const_mul (c m₁ * starRingEnd ℂ (c m₂))).div_const
              (2 * (Real.pi : ℂ) * ((m₁ - m₂ : ℤ) : ℂ) * Complex.I)
            refine h1.congr_deriv ?_
            have hexp_eq : Complex.exp ((2 * (Real.pi : ℂ) *
                ((m₁ - m₂ : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) =
                eUnit (((m₁ - m₂ : ℤ) : ℝ) * θ) := by
              rw [eUnit_apply]; congr 1; push_cast; ring
            rw [hexp_eq]
            field_simp [hkC]
          have hc_ofReal : HasDerivAt (F ·)
              ((c m₁ * starRingEnd ℂ (c m₂)) * eUnit (((m₁ - m₂ : ℤ) : ℝ) * θ)) θ := hc
          exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hc_ofReal)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
          ((Complex.continuous_re.comp (continuous_const.mul (by
            simp_rw [eUnit_apply]
            exact Complex.continuous_exp.comp (((continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul
                continuous_const))))).intervalIntegrable 0 1)]
        have hF01 : F 1 = F 0 := by
          dsimp only [F]; rw [mul_one, mul_zero, eUnit_int, eUnit_zero]
        rw [hF01, sub_self]
    rw [heq]
    have hexpand : ∀ θ : ℝ,
        ((∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * θ)) *
          starRingEnd ℂ (∑ m ∈ S, c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * θ))).re =
        ∑ m₁ ∈ S, ∑ m₂ ∈ S,
          (c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            starRingEnd ℂ (c m₂ * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))).re := by
      intro θ
      rw [map_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.mul_sum, Complex.re_sum]
    simp_rw [hexpand]
    have hcont_m : ∀ m₁ ∈ S, ∀ m₂ ∈ S, Continuous (fun θ : ℝ ↦
        (c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
          starRingEnd ℂ (c m₂ * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))).re) :=
      fun m₁ _ m₂ _ ↦ by
        refine Complex.continuous_re.comp ?_
        have hm_cont : ∀ m : ℤ, Continuous (fun θ : ℝ ↦
            c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * θ)) := fun m ↦
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))
        exact (hm_cont m₁).mul (Complex.continuous_conj.comp (hm_cont m₂))
    have hswap1 :
        ∫ θ in (0 : ℝ)..1,
          ∑ m₁ ∈ S, ∑ m₂ ∈ S, (c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            starRingEnd ℂ (c m₂ * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))).re =
        ∑ m₁ ∈ S, ∫ θ in (0 : ℝ)..1,
          ∑ m₂ ∈ S, (c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            starRingEnd ℂ (c m₂ * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))).re :=
      intervalIntegral.integral_finsetSum fun m₁ hm₁ ↦
        (continuous_finsetSum S fun m₂ hm₂ ↦ hcont_m m₁ hm₁ m₂ hm₂).intervalIntegrable 0 1
    rw [hswap1]
    refine Finset.sum_congr rfl fun m₁ hm₁ ↦ ?_
    have hswap2 :
        ∫ θ in (0 : ℝ)..1,
          ∑ m₂ ∈ S, (c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            starRingEnd ℂ (c m₂ * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))).re =
        ∑ m₂ ∈ S, ∫ θ in (0 : ℝ)..1,
          (c m₁ * Complex.exp (2 * Real.pi * Complex.I * (m₁ : ℂ) * θ) *
            starRingEnd ℂ (c m₂ * Complex.exp (2 * Real.pi * Complex.I * (m₂ : ℂ) * θ))).re :=
      intervalIntegral.integral_finsetSum fun m₂ hm₂ ↦
        (hcont_m m₁ hm₁ m₂ hm₂).intervalIntegrable 0 1
    rw [hswap2]
    exact (Finset.sum_congr rfl fun m₂ hm₂ ↦ hprod_int m₁ hm₁ m₂ hm₂).trans
      (by simp [hm₁])
  have hint_ge1 : (1 : ℝ) ≤ ∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 := by
    rw [hparse]
    exact hcm0_ge.trans (Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖c m‖) hm₀S)
  by_contra! hlt1
  have hlt_int : ∫ θ in (0 : ℝ)..1, ‖f θ‖ ^ 2 < 1 := by
    have hle_all : ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ‖f θ‖ ^ 2 ≤ 1 := fun θ hθ ↦
      pow_le_one₀ (norm_nonneg _) (hlt1 θ ⟨hθ.1.le, hθ.2⟩).le
    have hcont_sq : Continuous (fun θ : ℝ ↦ ‖f θ‖ ^ 2) := (hf_cont.norm).pow 2
    have hlt_res := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hcont_sq.continuousOn continuousOn_const hle_all
      ⟨0, ⟨le_rfl, zero_le_one⟩,
        pow_lt_one₀ (norm_nonneg _) (hlt1 0 ⟨le_rfl, zero_le_one⟩) two_ne_zero⟩
    simpa using hlt_res
  linarith

private lemma exists_alt_pos_real_seq {H : ℝ → ℝ} {η : ℝ}
    (hosc : ∀ M : ℝ, ∃ u₁ u₂ : ℝ, M < u₁ ∧ M < u₂ ∧ η ≤ H u₁ ∧ H u₂ ≤ -η) :
    ∀ K : ℕ, ∃ u : Fin K → ℝ, StrictMono u ∧ (∀ i, 0 < u i) ∧
      ∀ i : Fin K, (Even i.val → H (u i) ≤ -η) ∧ (Odd i.val → η ≤ H (u i)) := by
  intro K
  induction K with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ K ih =>
    rcases ih with ⟨u, hu_mono, hu_pos, hu_alt⟩
    let M : ℝ := if hK : K = 0 then 0 else u ⟨K - 1, by omega⟩
    have hM_nn : 0 ≤ M := by
      dsimp only [M]; split_ifs <;> [exact le_rfl; exact (hu_pos _).le]
    rcases hosc M with ⟨u₁, u₂, hu₁M, hu₂M, hu₁H, hu₂H⟩
    have hex_last : ∃ uLast, M < uLast ∧
        (Even K → H uLast ≤ -η) ∧ (Odd K → η ≤ H uLast) := by
      rcases Nat.even_or_odd K with hK | hK
      · exact ⟨u₂, hu₂M, fun _ ↦ hu₂H, fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hK)⟩
      · exact ⟨u₁, hu₁M, fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hK), fun _ ↦ hu₁H⟩
    rcases hex_last with ⟨uLast, huLast_gt, huLast_alt⟩
    let u' : Fin (K + 1) → ℝ := fun i ↦ if hi : i.val < K then u ⟨i.val, hi⟩ else uLast
    have huLast_lt : ∀ i : Fin K, u i < uLast := fun i ↦
      lt_of_le_of_lt (by
        have hK0 : K ≠ 0 := Nat.ne_zero_of_lt i.isLt
        dsimp only [M]; rw [dite_eq_right hK0]
        exact hu_mono.monotone (Fin.le_def.mpr (by dsimp; omega))) huLast_gt
    refine ⟨u', fun i₁ i₂ hlt ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · by_cases hi₂ : i₂.val < K
      · have hi₁ : i₁.val < K := lt_trans hlt hi₂
        simp only [u', hi₁, hi₂, ↓reduceDIte]; exact hu_mono (Fin.lt_def.mpr hlt)
      · have hi₁ : i₁.val < K := by omega
        simp only [u', hi₁, hi₂, ↓reduceDIte]; exact huLast_lt ⟨i₁.val, hi₁⟩
    · by_cases hi : i.val < K
      · simp only [u', hi, ↓reduceDIte]; exact hu_pos ⟨i.val, hi⟩
      · simp only [u', hi, ↓reduceDIte]; exact lt_of_le_of_lt hM_nn huLast_gt
    · by_cases hi : i.val < K
      · simp only [u', hi, ↓reduceDIte]; exact hu_alt ⟨i.val, hi⟩
      · have hK : i.val = K := by omega
        simp only [u', hK, lt_self_iff_false, ↓reduceDIte]; exact huLast_alt

public section

/-- Lemma 4 (`main.tex:519-538`): suppose `{G_N(θ) : N ∈ 𝓝}` is given by
`G_N(θ) = Im(∑_{j=0}^l B_j^{(N)}(θ) e(ρ_j N θ))` with `0 = ρ_0 < ρ_1 < ... < ρ_l = 1`,
`B_j^{(N)}(θ)` trigonometric polynomials with integer coefficients in `R` having at most `D` terms
and degree `o(N)`. If `B_l^{(N)}(θ) = -B_0^{(N)}(θ)` for infinitely many `N ∈ 𝓝`, then for every
`C : ℕ` there exists `N ∈ 𝓝` such that `G_N` has at least `C` zeros in `[0, 1]`. -/
theorem lemtrivial {l D : ℕ} (hl : 1 ≤ l) (R : Finset ℤ) {𝓝 : Set ℕ} (_h𝓝 : 𝓝.Infinite)
    {ρ : Fin (l + 1) → ℝ} (hρ_mono : StrictMono ρ) (hρ0 : ρ 0 = 0)
    (hρl : ρ ⟨l, Nat.lt_succ_self l⟩ = 1)
    {K : ℕ → Fin (l + 1) → ℕ} (hK : ∀ N ∈ 𝓝, ∀ j, K N j ≤ D)
    {coeff : ℕ → Fin (l + 1) → ℕ → ℤ}
    (hcoeff : ∀ N ∈ 𝓝, ∀ j k, k < K N j → coeff N j k ∈ R)
    {freq : ℕ → Fin (l + 1) → ℕ → ℤ}
    (hfreq : ∀ j, Filter.Tendsto
      (fun N : ℕ ↦ (∑ k ∈ Finset.range (K N j), |(freq N j k : ℝ)|) / (N : ℝ))
      (Filter.atTop ⊓ Filter.principal 𝓝) (nhds 0))
    (hB_inf : ({N ∈ 𝓝 | ∀ θ : ℝ,
      (∑ k ∈ Finset.range (K N ⟨l, Nat.lt_succ_self l⟩),
        (coeff N ⟨l, Nat.lt_succ_self l⟩ k : ℂ) *
          eUnit ((freq N ⟨l, Nat.lt_succ_self l⟩ k : ℝ) * θ)) =
      -(∑ k ∈ Finset.range (K N 0),
        (coeff N 0 k : ℂ) * eUnit ((freq N 0 k : ℝ) * θ))}).Infinite)
    (C : ℕ) :
    let B : ℕ → Fin (l + 1) → ℝ → ℂ := fun N j θ ↦
      ∑ k ∈ Finset.range (K N j), (coeff N j k : ℂ) * eUnit ((freq N j k : ℝ) * θ)
    let G : ℕ → ℝ → ℝ := fun N θ ↦
      (∑ j : Fin (l + 1), B N j θ * eUnit (ρ j * (N : ℝ) * θ)).im
    ∃ N ∈ 𝓝, ((C : ℕ) : ℕ∞) ≤ {θ ∈ Set.Icc (0 : ℝ) 1 | G N θ = 0}.encard := by
  classical
  intro B G
  let 𝓝₀ : Set ℕ := {N ∈ 𝓝 | ∀ θ : ℝ, B N ⟨l, Nat.lt_succ_self l⟩ θ = -B N 0 θ}
  have h𝓝₀_sub : 𝓝₀ ⊆ 𝓝 := Set.sep_subset _ _
  have h𝓝₀_inf : 𝓝₀.Infinite := hB_inf
  let mid : Set ℕ := {N ∈ 𝓝₀ | ∀ j : Fin (l + 1), 1 ≤ j.val → j.val < l → ∀ θ : ℝ, B N j θ = 0}
  by_cases hmid : mid.Infinite
  · rcases hmid.exists_gt C with ⟨N, hN_mid, hNC⟩
    have hN₀ : N ∈ 𝓝₀ := hN_mid.1
    have hN : N ∈ 𝓝 := h𝓝₀_sub hN₀
    have hN1 : 1 ≤ N := by omega
    have hBl0 : ∀ θ : ℝ, B N ⟨l, Nat.lt_succ_self l⟩ θ = -B N 0 θ := hN₀.2
    have hmid0 : ∀ j : Fin (l + 1), 1 ≤ j.val → j.val < l → ∀ θ : ℝ, B N j θ = 0 := hN_mid.2
    have hG_eq : ∀ θ : ℝ,
        G N θ = (B N 0 θ * (1 - eUnit ((N : ℝ) * θ))).im := fun θ ↦ by
      dsimp only [G]
      let j₀ : Fin (l + 1) := 0
      let jₗ : Fin (l + 1) := ⟨l, Nat.lt_succ_self l⟩
      have hj0l : j₀ ≠ jₗ := Fin.ne_of_val_ne (by dsimp [j₀, jₗ]; omega)
      have hrest0 : ∀ j ∈ (Finset.univ.erase j₀).erase jₗ,
          B N j θ * eUnit (ρ j * (N : ℝ) * θ) = 0 := fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hjl, hj'⟩
        rcases Finset.mem_erase.mp hj' with ⟨hj0, _⟩
        have h1 : 1 ≤ j.val := by
          have := Fin.val_ne_of_ne hj0; dsimp [j₀] at this; omega
        have h2 : j.val < l := by
          have := Fin.val_ne_of_ne hjl; dsimp [jₗ] at this; have := j.isLt; omega
        rw [hmid0 j h1 h2 θ, zero_mul]
      have hsplit : ∑ j : Fin (l + 1), B N j θ * eUnit (ρ j * (N : ℝ) * θ) =
          B N j₀ θ * eUnit (ρ j₀ * (N : ℝ) * θ) +
            B N jₗ θ * eUnit (ρ jₗ * (N : ℝ) * θ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase (Finset.univ.erase j₀) _
            (Finset.mem_erase.mpr ⟨hj0l.symm, Finset.mem_univ _⟩),
          Finset.sum_eq_zero hrest0, add_zero]
      rw [hsplit]
      have h0 : ρ j₀ = 0 := hρ0
      have hl1 : ρ jₗ = 1 := hρl
      rw [h0, zero_mul, zero_mul, eUnit_zero, mul_one, hl1, one_mul, hBl0 θ]
      congr 1; ring
    refine ⟨N, hN, ?_⟩
    let pts : Finset ℝ := (Finset.range C).image fun n : ℕ ↦ (n : ℝ) / (N : ℝ)
    have hpts_sub : (pts : Set ℝ) ⊆ {θ ∈ Set.Icc (0 : ℝ) 1 | G N θ = 0} := by
      intro θ hθ
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hθ) with ⟨n, hn, rfl⟩
      rw [Finset.mem_range] at hn
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      refine ⟨⟨div_nonneg (Nat.cast_nonneg n) hNpos.le,
          (div_le_one hNpos).mpr (by exact_mod_cast (by omega : n ≤ N))⟩, ?_⟩
      rw [hG_eq, show (N : ℝ) * ((n : ℝ) / (N : ℝ)) = ((n : ℤ) : ℝ) by
        push_cast; field_simp [hNpos.ne'], eUnit_int, sub_self, mul_zero, Complex.zero_im]
    have hinj : Function.Injective (fun n : ℕ ↦ (n : ℝ) / (N : ℝ)) := fun n₁ n₂ heq ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have h1 : (n₁ : ℝ) = (n₂ : ℝ) := by
        calc (n₁ : ℝ) = ((n₁ : ℝ) / (N : ℝ)) * (N : ℝ) := by field_simp [hNpos.ne']
          _ = ((n₂ : ℝ) / (N : ℝ)) * (N : ℝ) := by
            rw [show (n₁ : ℝ) / (N : ℝ) = (n₂ : ℝ) / (N : ℝ) from heq]
          _ = (n₂ : ℝ) := by field_simp [hNpos.ne']
      exact Nat.cast_inj.mp h1
    calc ((C : ℕ) : ℕ∞) = ((Finset.range C).card : ℕ∞) := by rw [Finset.card_range]
      _ = (pts.card : ℕ∞) := by rw [Finset.card_image_of_injective _ hinj]
      _ = ((pts : Set ℝ).encard) := by rw [Set.encard_coe_eq_coe_finsetCard]
      _ ≤ {θ ∈ Set.Icc (0 : ℝ) 1 | G N θ = 0}.encard := encard_mono hpts_sub
  · have hnotmid_inf : (𝓝₀ \ mid).Infinite := h𝓝₀_inf.sdiff (Set.not_infinite.mp hmid)
    have hex_j : ∀ N ∈ 𝓝₀ \ mid, ∃ j : Fin (l + 1), 1 ≤ j.val ∧ j.val < l ∧ ∃ θ₀ : ℝ,
        B N j θ₀ ≠ 0 := fun N hN ↦ by
      have h1 : N ∈ 𝓝₀ := hN.1
      have h2 : N ∉ mid := hN.2
      by_contra! hall
      exact h2 ⟨h1, fun j hj1 hj2 θ ↦ hall j hj1 hj2 θ⟩
    let jMap : ℕ → Fin (l + 1) := fun N ↦
      if hN : N ∈ 𝓝₀ \ mid then (hex_j N hN).choose else 0
    rcases exists_infinite_subset_const (F := Finset.univ) hnotmid_inf
        (fun N _ ↦ Finset.mem_univ (jMap N)) with
      ⟨jStar, _, 𝓝₁, h𝓝₁_sub, h𝓝₁_inf, hjStar⟩
    have hjStar_bounds : 1 ≤ jStar.val ∧ jStar.val < l := by
      rcases h𝓝₁_inf.nonempty with ⟨N₀, hN₀⟩
      have h1 := h𝓝₁_sub hN₀
      have hspec := (hex_j N₀ h1).choose_spec
      have heq : jMap N₀ = jStar := hjStar N₀ hN₀
      dsimp only [jMap] at heq
      rw [dite_eq_left h1] at heq
      rw [← heq]
      exact ⟨hspec.1, hspec.2.1⟩
    have h𝓝₁_sub0 : 𝓝₁ ⊆ 𝓝 := (h𝓝₁_sub.trans Set.sdiff_subset).trans h𝓝₀_sub
    have hγ_ex : ∀ N ∈ 𝓝₁, ∃ γ ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ‖B N jStar γ‖ := fun N hN ↦ by
      have hdiff : N ∈ 𝓝₀ \ mid := h𝓝₁_sub hN
      have hspec := (hex_j N hdiff).choose_spec
      have heq : jMap N = jStar := hjStar N hN
      dsimp only [jMap] at heq
      rw [dite_eq_left hdiff] at heq
      have hex_θ₀ : ∃ θ₀ : ℝ, B N jStar θ₀ ≠ 0 := heq ▸ hspec.2.2
      exact parseval_unit_int_trig_sum_ge_one hex_θ₀
    let γ : ℕ → ℝ := fun N ↦ if hN : N ∈ 𝓝₁ then (hγ_ex N hN).choose else 0
    have hγ_mem : ∀ N ∈ 𝓝₁, γ N ∈ Set.Icc (0 : ℝ) 1 := fun N hN ↦ by
      simp only [γ, hN, ↓reduceDIte]; exact (hγ_ex N hN).choose_spec.1
    have hγ_ge : ∀ N ∈ 𝓝₁, 1 ≤ ‖B N jStar (γ N)‖ := fun N hN ↦ by
      simp only [γ, hN, ↓reduceDIte]; exact (hγ_ex N hN).choose_spec.2
    let RC : Finset ℂ := R.image (fun z : ℤ ↦ (z : ℂ))
    have hlem2 := lem2 (l := l) (D := D) (R := RC) h𝓝₁_inf (ρ := ρ)
      (K := K) (fun N hN j ↦ hK N (h𝓝₁_sub0 hN) j)
      (coeff := fun N j k ↦ (coeff N j k : ℂ))
      (fun N hN j k hk ↦ Finset.mem_image.mpr ⟨coeff N j k, hcoeff N (h𝓝₁_sub0 hN) j k hk, rfl⟩)
      (freq := fun N j k ↦ (freq N j k : ℝ))
      (fun j ↦ (hfreq j).mono_left (inf_le_inf_left _ (Filter.principal_mono.mpr h𝓝₁_sub0)))
      (r := fun N j ↦ ρ j * (N : ℝ))
      (fun j ↦ (tendsto_const_nhds (x := ρ j)).congr'
        ((Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)).mono
          fun N hN1 ↦ by
            have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hNne]))
      hγ_mem
    rcases hlem2 with ⟨𝓝₂, h𝓝₂_sub, h𝓝₂_inf, b, hb_lim, happrox⟩
    let 𝓝₂_low : Set ℕ := {N ∈ 𝓝₂ | γ N ≤ 1 / 2}
    let 𝓝₂_high : Set ℕ := {N ∈ 𝓝₂ | 1 / 2 < γ N}
    have hhalf_choice : 𝓝₂_low.Infinite ∨ 𝓝₂_high.Infinite := by
      by_contra! hboth
      have hun : 𝓝₂ ⊆ 𝓝₂_low ∪ 𝓝₂_high := fun N hN ↦ by
        rcases le_or_gt (γ N) (1 / 2) with h | h
        · exact Or.inl ⟨hN, h⟩
        · exact Or.inr ⟨hN, h⟩
      exact h𝓝₂_inf ((hboth.1.union hboth.2).subset hun)
    let jₗ : Fin (l + 1) := ⟨l, Nat.lt_succ_self l⟩
    have hb_l_norm : ‖b jₗ‖ = ‖b 0‖ := by
      have heq_norm : ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₂,
          ‖B N jₗ (γ N) * eUnit (ρ jₗ * (N : ℝ) * γ N)‖ =
            ‖B N 0 (γ N) * eUnit (ρ 0 * (N : ℝ) * γ N)‖ := by
        rw [Filter.eventually_inf_principal]
        refine Filter.Eventually.of_forall fun N hN ↦ ?_
        have hN₀ : N ∈ 𝓝₀ := (h𝓝₁_sub (h𝓝₂_sub hN)).1
        rw [norm_mul, norm_mul, norm_eUnit, norm_eUnit, mul_one, mul_one, hN₀.2 (γ N), norm_neg]
      have h1 := ((hb_lim jₗ).norm).congr' heq_norm
      have h2 := (hb_lim 0).norm
      have : (Filter.atTop ⊓ Filter.principal 𝓝₂).NeBot := neBot_inf_princ h𝓝₂_inf
      exact tendsto_nhds_unique h1 h2
    have hb_jStar : b jStar ≠ 0 := by
      intro hb0
      have hev_ge1 : ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₂,
          1 ≤ ‖B N jStar (γ N) * eUnit (ρ jStar * (N : ℝ) * γ N)‖ := by
        rw [Filter.eventually_inf_principal]
        refine Filter.Eventually.of_forall fun N hN ↦ ?_
        rw [norm_mul, norm_eUnit, mul_one]
        exact hγ_ge N (h𝓝₂_sub hN)
      have hnorm_lim := (hb_lim jStar).norm
      rw [hb0, norm_zero] at hnorm_lim
      rcases ((neBot_inf_princ h𝓝₂_inf).nonempty_of_mem
        (hev_ge1.and (hnorm_lim.eventually (gt_mem_nhds zero_lt_one)))) with ⟨N, hge1, hlt1⟩
      linarith
    let a₀ : ℝ := (b 0).im
    let a : Fin l → ℂ := fun j ↦ -(Complex.I / 2) * b j.succ
    let ρ' : Fin l → ℝ := fun j ↦ ρ j.succ
    let H_lim : ℝ → ℝ := fun u ↦
      a₀ + ∑ j : Fin l, (a j * eUnit (ρ' j * u) + starRingEnd ℂ (a j) * eUnit (-ρ' j * u)).re
    have hH_eq : ∀ u : ℝ, H_lim u = (∑ j : Fin (l + 1), b j * eUnit (ρ j * u)).im := fun u ↦ by
      dsimp only [H_lim, a₀, a, ρ']
      conv_rhs => rw [Fin.sum_univ_succ]
      rw [Complex.add_im, hρ0, zero_mul, eUnit_zero, mul_one]; congr 1
      rw [Complex.im_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      set z := b j.succ * eUnit (ρ j.succ * u)
      have hconj : starRingEnd ℂ (-(Complex.I / 2) * b j.succ) * eUnit (-ρ j.succ * u) =
          starRingEnd ℂ (-(Complex.I / 2) * z) := by
        have heu : eUnit (-ρ j.succ * u) = starRingEnd ℂ (eUnit (ρ j.succ * u)) := by
          rw [← eUnit_neg]; ring_nf
        rw [heu, map_mul (starRingEnd ℂ) (-(Complex.I / 2)) (b j.succ)]
        dsimp only [z]; rw [map_mul (starRingEnd ℂ) (-(Complex.I / 2)),
          map_mul (starRingEnd ℂ) (b j.succ)]; ring
      have hre_z : (-(Complex.I / 2) * z).re = z.im / 2 := by
        simp [Complex.mul_re, div_eq_mul_inv]; ring
      have hadd_conj : -(Complex.I / 2) * z + starRingEnd ℂ (-(Complex.I / 2) * z) =
          ((2 * (-(Complex.I / 2) * z).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]; ring
        · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]; ring
      rw [hconj, show -(Complex.I / 2) * b j.succ * eUnit (ρ j.succ * u) =
        -(Complex.I / 2) * z by dsimp [z]; ring, hadd_conj, Complex.ofReal_re, hre_z]
      ring
    let jLast : Fin l := ⟨l - 1, by omega⟩
    let jMid : Fin l := ⟨jStar.val - 1, by omega⟩
    have hjLast_eq : jLast.succ = jₗ := Fin.ext (by dsimp [jLast, jₗ]; omega)
    have hjMid_eq : jMid.succ = jStar := Fin.ext (by dsimp [jMid]; omega)
    have hsign_cond : 2 * ‖a jLast‖ > |a₀| ∨
        (2 * ‖a jLast‖ ≥ |a₀| ∧ ∃ j : Fin l, j.val + 1 < l ∧ a j ≠ 0) := by
      have h2l : 2 * ‖a jLast‖ = ‖b jₗ‖ := by
        dsimp only [a]; rw [hjLast_eq, norm_mul, norm_neg, norm_div, Complex.norm_I,
          Complex.norm_ofNat]; ring
      have ha0_le : |a₀| ≤ ‖b 0‖ := Complex.abs_im_le_norm (b 0)
      have hge : |a₀| ≤ 2 * ‖a jLast‖ := by rw [h2l, hb_l_norm]; exact ha0_le
      refine Or.inr ⟨hge, jMid, by dsimp [jMid]; omega, ?_⟩
      dsimp only [a]; rw [hjMid_eq]
      exact mul_ne_zero (by simp) hb_jStar
    have hsign_cond_neg :
        2 * ‖starRingEnd ℂ (a jLast)‖ > |a₀| ∨
          (2 * ‖starRingEnd ℂ (a jLast)‖ ≥ |a₀| ∧
            ∃ j : Fin l, j.val + 1 < l ∧ starRingEnd ℂ (a j) ≠ 0) := by
      simpa only [Complex.norm_conj, ne_eq, map_eq_zero] using hsign_cond
    let K_osc : ℕ := C + 2
    have hcommon : ∀ {𝓝₃ : Set ℕ}, 𝓝₃ ⊆ 𝓝₂ → 𝓝₃.Infinite → ∀ (s : ℝ), s = 1 ∨ s = -1 →
        (∀ N ∈ 𝓝₃, (s = 1 → γ N ≤ 1 / 2) ∧ (s = -1 → 1 / 2 < γ N)) →
        ∃ N ∈ 𝓝, ((C : ℕ) : ℕ∞) ≤ {θ ∈ Set.Icc (0 : ℝ) 1 | G N θ = 0}.encard := by
      intro 𝓝₃ h𝓝₃_sub h𝓝₃_inf s hs hγ_half
      let H_dir : ℝ → ℝ := fun v ↦ a₀ + ∑ j : Fin l,
        ((if s = 1 then a j else starRingEnd ℂ (a j)) * eUnit (ρ' j * v) +
          starRingEnd ℂ (if s = 1 then a j else starRingEnd ℂ (a j)) *
            eUnit (-ρ' j * v)).re
      have hH_dir_eq : ∀ v : ℝ, H_dir v = H_lim (s * v) := fun v ↦ by
        rcases hs with rfl | rfl
        · simp [H_dir, H_lim]
        · dsimp only [H_dir, H_lim]
          have hif : (-1 : ℝ) ≠ 1 := by norm_num
          simp only [hif, ↓reduceIte]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show ρ' j * (-1 * v) = -ρ' j * v by ring,
            show -ρ' j * (-1 * v) = ρ' j * v by ring, RingHomCompTriple.comp_apply,
            RingHom.id_apply, add_comm]
      have hcond_dir : 2 * ‖if s = 1 then a jLast else starRingEnd ℂ (a jLast)‖ > |a₀| ∨
          (2 * ‖if s = 1 then a jLast else starRingEnd ℂ (a jLast)‖ ≥ |a₀| ∧
            ∃ j : Fin l, j.val + 1 < l ∧ (if s = 1 then a j else starRingEnd ℂ (a j)) ≠ 0) := by
        rcases hs with rfl | rfl
        · simpa using hsign_cond
        · simpa [show (-1 : ℝ) ≠ 1 by norm_num] using hsign_cond_neg
      obtain ⟨η, hη, hosc⟩ := signchange hl a₀ (fun j ↦ if s = 1 then a j else starRingEnd ℂ (a j))
        ρ' (fun j₁ j₂ hj ↦ hρ_mono (Fin.succ_lt_succ_iff.mpr hj))
        (fun j ↦ hρ0 ▸ hρ_mono (Fin.succ_pos j))
        (by
          have hlast_eq : (⟨l - 1, by omega⟩ : Fin l).succ = ⟨l, Nat.lt_succ_self l⟩ :=
            Fin.ext (by dsimp; omega)
          simpa [ρ', hlast_eq] using hρl)
        hcond_dir
      rcases exists_alt_pos_real_seq hosc (2 * K_osc) with ⟨v, hv_mono, hv_pos, hv_alt⟩
      let iLast : Fin (2 * K_osc) := ⟨2 * K_osc - 1, by omega⟩
      let C_bd : ℝ := v iLast + 1
      have hC_bd : 0 < C_bd := by linarith [hv_pos iLast]
      have hv_in : ∀ i : Fin (2 * K_osc), s * v i ∈ Set.Ioo (-C_bd) C_bd := fun i ↦ by
        have hpos := hv_pos i
        have hle : v i ≤ v iLast :=
          hv_mono.monotone (Fin.le_def.mpr (by have := i.isLt; dsimp [iLast]; omega))
        rcases hs with rfl | rfl
        · simp only [one_mul]; exact ⟨by linarith, by dsimp [C_bd]; linarith⟩
        · simp only [neg_mul, one_mul]; exact ⟨by dsimp [C_bd]; linarith, by linarith⟩
      have hev_approx := (happrox C_bd hC_bd (η / 2) (half_pos hη)).filter_mono
        (inf_le_inf_left _ (Filter.principal_mono.mpr h𝓝₃_sub))
      have hev_N : ∀ᶠ N in Filter.atTop ⊓ Filter.principal 𝓝₃,
          N ∈ 𝓝₃ ∧ 1 ≤ N ∧ 2 * C_bd < (N : ℝ) :=
        (Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun _ h ↦ h)).and
          ((Filter.Eventually.filter_mono inf_le_left (Filter.eventually_ge_atTop 1)).and
            (Filter.Eventually.filter_mono inf_le_left
              ((tendsto_natCast_atTop_atTop :
                Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop).eventually
                (Filter.eventually_gt_atTop (2 * C_bd)))))
      rcases ((neBot_inf_princ h𝓝₃_inf).nonempty_of_mem (hev_approx.and hev_N)) with
        ⟨N, hN_app, hN_mem, hN1, hN_big⟩
      have hN₂ : N ∈ 𝓝₂ := h𝓝₃_sub hN_mem
      have hN : N ∈ 𝓝 := h𝓝₁_sub0 (h𝓝₂_sub hN₂)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      let α : Fin (2 * K_osc) → ℝ := fun i ↦ γ N + (s * v i) / (N : ℝ)
      have hα_mem : ∀ i : Fin (2 * K_osc), α i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
        have hγ01 := hγ_mem N (h𝓝₂_sub hN₂)
        have hvp : 0 < v i := hv_pos i
        have hv_ub : v i < C_bd := by
          have hle : v i ≤ v iLast :=
            hv_mono.monotone (Fin.le_def.mpr (show i.val ≤ 2 * K_osc - 1 by
              have := i.isLt; omega))
          have : C_bd = v iLast + 1 := rfl
          linarith
        have hdiv : v i / (N : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hNpos two_pos]; nlinarith
        rcases hs with rfl | rfl
        · have hlow := (hγ_half N hN_mem).1 rfl
          dsimp only [α]; rw [one_mul]; exact ⟨by linarith [hγ01.1, div_pos hvp hNpos], by linarith⟩
        · have hhi := (hγ_half N hN_mem).2 (by norm_num)
          dsimp only [α]; rw [neg_mul, one_mul, neg_div]
          exact ⟨by linarith, by linarith [hγ01.2, div_pos hvp hNpos]⟩
      have hα_inj : Function.Injective α := fun i₁ i₂ heq ↦ by
        have hv_eq : s * v i₁ = s * v i₂ := by
          dsimp only [α] at heq
          have h1 : (s * v i₁) / (N : ℝ) = (s * v i₂) / (N : ℝ) := by linarith
          exact (div_left_inj₀ hNpos.ne').mp h1
        have hv_eq' : v i₁ = v i₂ := by
          rcases hs with rfl | rfl <;> linarith
        exact hv_mono.injective hv_eq'
      have hG_cont : Continuous (G N) := by
        dsimp only [G]
        refine Complex.continuous_im.comp (continuous_finsetSum _ fun j _ ↦ ?_)
        have he_cont : ∀ ω : ℝ, Continuous (fun θ : ℝ ↦ eUnit (ω * θ)) := fun ω ↦ by
          simp_rw [eUnit_apply]
          exact Complex.continuous_exp.comp (((continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).mul
              continuous_const))
        have hB_cont : Continuous (B N j) :=
          continuous_finsetSum _ fun k _ ↦ continuous_const.mul (he_cont (freq N j k : ℝ))
        exact hB_cont.mul (he_cont (ρ j * (N : ℝ)))
      have hG_sign : ∀ i : Fin (2 * K_osc),
          (Even i.val → G N (α i) ≤ -(η / 2)) ∧ (Odd i.val → η / 2 ≤ G N (α i)) := fun i ↦ by
        have happ := hN_app (s * v i) (hv_in i)
        have him_le : |G N (α i) - H_dir (v i)| < η / 2 := by
          rw [hH_dir_eq (v i), hH_eq (s * v i)]
          change |(∑ j : Fin (l + 1), B N j (γ N + (s * v i) / (N : ℝ)) *
            eUnit (ρ j * (N : ℝ) * (γ N + (s * v i) / (N : ℝ)))).im -
            (∑ j : Fin (l + 1), b j * eUnit (ρ j * (s * v i))).im| < η / 2
          rw [← Complex.sub_im]
          exact (Complex.abs_im_le_norm _).trans_lt happ
        constructor
        · intro hev; linarith [(abs_lt.mp him_le).2, (hv_alt i).1 hev]
        · intro hodd; linarith [(abs_lt.mp him_le).1, (hv_alt i).2 hodd]
      have hex_zero : ∀ k : Fin (2 * K_osc - 1),
          ∃ θ ∈ Set.Ioo (min (α ⟨k.val, by omega⟩) (α ⟨k.val + 1, by omega⟩))
            (max (α ⟨k.val, by omega⟩) (α ⟨k.val + 1, by omega⟩)), G N θ = 0 := fun k ↦ by
        have h0lt : α ⟨k.val, by omega⟩ ≠ α ⟨k.val + 1, by omega⟩ := fun h ↦ by
          have := hα_inj h; simp [Fin.ext_iff] at this
        rcases lt_or_gt_of_ne h0lt with hlt | hlt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          rcases Nat.even_or_odd k.val with hev | hodd
          · have hodd1 : Odd (⟨k.val + 1, by omega⟩ : Fin (2 * K_osc)).val := by
              rcases hev with ⟨m, hm⟩; exact ⟨m, by dsimp; omega⟩
            exact intermediate_value_Ioo hlt.le hG_cont.continuousOn
              ⟨by linarith [(hG_sign ⟨k.val, by omega⟩).1 hev],
               by linarith [(hG_sign ⟨k.val + 1, by omega⟩).2 hodd1]⟩
          · have hev1 : Even (⟨k.val + 1, by omega⟩ : Fin (2 * K_osc)).val := by
              rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by dsimp; omega⟩
            exact intermediate_value_Ioo' hlt.le hG_cont.continuousOn
              ⟨by linarith [(hG_sign ⟨k.val + 1, by omega⟩).1 hev1],
               by linarith [(hG_sign ⟨k.val, by omega⟩).2 hodd]⟩
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          rcases Nat.even_or_odd k.val with hev | hodd
          · have hodd1 : Odd (⟨k.val + 1, by omega⟩ : Fin (2 * K_osc)).val := by
              rcases hev with ⟨m, hm⟩; exact ⟨m, by dsimp; omega⟩
            exact intermediate_value_Ioo' hlt.le hG_cont.continuousOn
              ⟨by linarith [(hG_sign ⟨k.val, by omega⟩).1 hev],
               by linarith [(hG_sign ⟨k.val + 1, by omega⟩).2 hodd1]⟩
          · have hev1 : Even (⟨k.val + 1, by omega⟩ : Fin (2 * K_osc)).val := by
              rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by dsimp; omega⟩
            exact intermediate_value_Ioo hlt.le hG_cont.continuousOn
              ⟨by linarith [(hG_sign ⟨k.val + 1, by omega⟩).1 hev1],
               by linarith [(hG_sign ⟨k.val, by omega⟩).2 hodd]⟩
      choose z hzIoo hz_zero using hex_zero
      have hz_mem : ∀ k : Fin (2 * K_osc - 1), z k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
        have hm0 := hα_mem ⟨k.val, by omega⟩
        have hm1 := hα_mem ⟨k.val + 1, by omega⟩
        have hmin : 0 ≤ min (α ⟨k.val, by omega⟩) (α ⟨k.val + 1, by omega⟩) := le_min hm0.1 hm1.1
        have hmax : max (α ⟨k.val, by omega⟩) (α ⟨k.val + 1, by omega⟩) ≤ 1 := max_le hm0.2 hm1.2
        exact ⟨le_trans hmin (hzIoo k).1.le, le_trans (hzIoo k).2.le hmax⟩
      have hz_inj : Function.Injective z := fun k₁ k₂ heq ↦ by
        by_contra hne
        have hlt_ord : ∀ a b : Fin (2 * K_osc - 1), a < b → z a ≠ z b := fun a b hab ↦ by
          rcases hs with rfl | rfl
          · have hmono : StrictMono α := fun i₁ i₂ hi ↦ by
              dsimp only [α]; rw [one_mul, one_mul]
              linarith [div_lt_div_of_pos_right (hv_mono hi) hNpos]
            have hm1 := hmono (Fin.lt_def.mpr (by dsimp; omega) :
              (⟨a.val, by omega⟩ : Fin (2 * K_osc)) < ⟨a.val + 1, by omega⟩)
            have hm2 := hmono (Fin.lt_def.mpr (by dsimp; omega) :
              (⟨b.val, by omega⟩ : Fin (2 * K_osc)) < ⟨b.val + 1, by omega⟩)
            have ha := hzIoo a; have hb := hzIoo b
            rw [max_eq_right hm1.le] at ha; rw [min_eq_left hm2.le] at hb
            have hle : α ⟨a.val + 1, by omega⟩ ≤ α ⟨b.val, by omega⟩ :=
              hmono.monotone (Fin.le_def.mpr (by dsimp; omega))
            linarith [ha.2, hb.1]
          · have hanti : StrictAnti α := fun i₁ i₂ hi ↦ by
              dsimp only [α]; rw [neg_mul, neg_mul, one_mul, one_mul, neg_div, neg_div]
              have hd := div_lt_div_of_pos_right (hv_mono hi) hNpos
              linarith
            have hm1 := hanti (Fin.lt_def.mpr (by dsimp; omega) :
              (⟨a.val, by omega⟩ : Fin (2 * K_osc)) < ⟨a.val + 1, by omega⟩)
            have hm2 := hanti (Fin.lt_def.mpr (by dsimp; omega) :
              (⟨b.val, by omega⟩ : Fin (2 * K_osc)) < ⟨b.val + 1, by omega⟩)
            have ha := hzIoo a; have hb := hzIoo b
            rw [min_eq_right hm1.le] at ha; rw [max_eq_left hm2.le] at hb
            have hle : α ⟨b.val, by omega⟩ ≤ α ⟨a.val + 1, by omega⟩ :=
              hanti.antitone (Fin.le_def.mpr (by dsimp; omega))
            linarith [ha.1, hb.2]
        rcases lt_or_gt_of_ne hne with h | h
        · exact hlt_ord k₁ k₂ h heq
        · exact hlt_ord k₂ k₁ h heq.symm
      refine ⟨N, hN, ?_⟩
      have hsub : Set.range z ⊆ {θ ∈ Set.Icc (0 : ℝ) 1 | G N θ = 0} := by
        rintro _ ⟨k, rfl⟩; exact ⟨hz_mem k, hz_zero k⟩
      calc ((C : ℕ) : ℕ∞) ≤ ((2 * K_osc - 1 : ℕ) : ℕ∞) := by
            exact_mod_cast (by dsimp [K_osc]; omega : C ≤ 2 * K_osc - 1)
        _ = (Set.range z).encard := by
            rw [← Set.image_univ, hz_inj.injOn.encard_image, Set.encard_univ,
              ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        _ ≤ {θ ∈ Set.Icc (0 : ℝ) 1 | G N θ = 0}.encard := encard_mono hsub
    rcases hhalf_choice with hlow | hhigh
    · exact hcommon (𝓝₃ := 𝓝₂_low) (Set.sep_subset _ _) hlow 1 (Or.inl rfl)
        (fun N (hN : N ∈ 𝓝₂_low) ↦ ⟨fun _ ↦ hN.2, fun h ↦ absurd h (by norm_num)⟩)
    · exact hcommon (𝓝₃ := 𝓝₂_high) (Set.sep_subset _ _) hhigh (-1) (Or.inr rfl)
        (fun N (hN : N ∈ 𝓝₂_high) ↦ ⟨fun h ↦ absurd h (by norm_num), fun _ ↦ hN.2⟩)

end

end Papers.arxiv_2312_04454
