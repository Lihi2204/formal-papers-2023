module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. M Rashid, Feras Bani-Ahmad, "An
   estimate for the numerical radius of the Hilbert space operators and a numerical radius
   inequality", arXiv:2307.11135 (v1), https://arxiv.org/abs/2307.11135. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.ConjExponents
public import Papers.arxiv_2307_11135.Defs

import PaperLib.Analysis.InnerProductSpace.HolderMcCarthy
import PaperLib.Analysis.InnerProductSpace.KatoInequality
import PaperLib.Analysis.PositiveOperator.JensenCFC
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Section 3 Mixed-Schwarz Numerical-Radius Refinements for `arXiv:2307.11135v1`

This module formalizes Section 3 (items 3.12–3.18) of M. H. M. Rashid and Feras Bani-Ahmad,
*An estimate for the numerical radius of the Hilbert space operators and a numerical radius
inequality* (`arXiv:2307.11135v1`, `MOHD-1.tex`), together with an intended-domain joint
non-vacuity and strict-refinement witness on `EuclideanSpace ℂ (Fin 2)`, all proved without
`sorry` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.11135».lemma_M_Cauchy`: Kato's generalized mixed Cauchy–Schwarz inequality
  for continuous factorizations `ψ(t) * φ(t) = t` on `[0, ∞)`.
* `Papers.«arxiv-2307.11135».thm_sch1`: mixed-Schwarz `2r`-th power numerical-radius inequality
  for operator sums, refined by `mixedSchwarzGapInf`.
* `Papers.«arxiv-2307.11135».cor_okasha1`, `Papers.«arxiv-2307.11135».cor_okasha2`,
  `Papers.«arxiv-2307.11135».cor_okasha3`: power-function (`t ^ λ`, `t ^ (1 - λ)`),
  identity-factor (`X_i = B_i = 1`), and single-operator specializations.
* `Papers.«arxiv-2307.11135».thm_sch2`: higher-order (`2k`-th power) mixed-Schwarz
  numerical-radius inequality refined by `higherMixedSchwarzGapInf`.
* `Papers.«arxiv-2307.11135».cor_sch2_equal_exponents`: equal-exponent (`k = 1`, `p = q = 2`)
  specialization of `thm_sch2`.
* `Papers.«arxiv-2307.11135».exists_noncommuting_mixedSchwarz_strict_refinement_finTwo`:
  explicit noncommuting witness on `EuclideanSpace ℂ (Fin 2)` with `A ∘L B ≠ B ∘L A` and
  `0 < mixedSchwarzGapInf ...`.

## Source correspondence

`MOHD-1.tex`:
- Lemma 3.12 (`\label{M-Cauchy}`, `\label{C11}`, `MOHD-1.tex:845-852`) → `lemma_M_Cauchy`.
- Theorem 3.13 (`\label{sch1}`, `\label{C1}`, `MOHD-1.tex:856-887`) → `thm_sch1`.
- Corollary 3.14 (`\label{okasha1}`, `MOHD-1.tex:892-901`) → `cor_okasha1`.
- Corollary 3.15 (`\label{okasha2}`, `MOHD-1.tex:904-913`) → `cor_okasha2`.
- Corollary 3.16 (`\label{okasha3}`, `MOHD-1.tex:917-926`) → `cor_okasha3`.
- Theorem 3.17 (`\label{sch2}`, `\label{C2}`, `MOHD-1.tex:928-960`) → `thm_sch2`.
- Corollary 3.18 (`\label{C2}`, `MOHD-1.tex:962-971`) → `cor_sch2_equal_exponents`.

## Formalization notes

* In `\label{okasha1}` (`MOHD-1.tex:893`) and `\label{okasha2}` (`MOHD-1.tex:905`), the
  prose writes `ψ and g` in place of `ψ and φ` from Lemma `\ref{M-Cauchy}`; in
  `\label{okasha1}`–`\label{okasha3}` (`MOHD-1.tex:890-926`), the power parameter range
  `λ ∈ (0, 1)` (`MOHD-1.tex:891`, omitted in `MOHD-1.tex:919`) is generalized to
  `rlam ∈ Set.Icc 0 1` in `cor_okasha1` and `cor_okasha3` since `t ^ rlam` and `t ^ (1 - rlam)`
  remain continuous on `[0, ∞)` at the endpoints `0` and `1`. In `\label{sch2}`
  (`MOHD-1.tex:956`), the final step of the proof writes `n^{2r-1}` in place of `n^{2k-1}`.
-/

public section

namespace Papers.arxiv_2307_11135

open scoped InnerProductSpace InnerProduct

/-! ### Private Sum and Inner-Product Helpers -/

private lemma sum_rpow_le_card_rpow_mul_sum_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ s, f i) ^ r ≤ (s.card : ℝ) ^ (r - 1) * ∑ i ∈ s, f i ^ r := by
  rcases Nat.eq_zero_or_pos s.card with hzero | hpos
  · rw [Finset.card_eq_zero.mp hzero]
    simp [show r ≠ 0 by linarith]
  · have hcard_pos : (0 : ℝ) < s.card := by exact_mod_cast hpos
    have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
    have hj := Real.rpow_arith_mean_le_arith_mean_rpow s
      (fun _ ↦ (s.card : ℝ)⁻¹) f (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, hcard_ne]) hf hr
    simp_rw [← Finset.mul_sum] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hcard_pos.le r)
    have hsum_nn : 0 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg hf)
    rw [← Real.mul_rpow hcard_pos.le hsum_nn, ← mul_assoc, mul_inv_cancel₀ hcard_ne,
      one_mul, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hcard_pos,
      ← sub_eq_add_neg] at hmul
    exact hmul

private lemma sum_pow_le_card_pow_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ s, f i) ^ k ≤ (s.card : ℝ) ^ (k - 1) * ∑ i ∈ s, f i ^ k := by
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := sum_rpow_le_card_rpow_mul_sum_rpow s f hf hk_real
  have hk_sub : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  simpa [Real.rpow_natCast, hk_sub] using h

private lemma continuousOn_rpow_Ici {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x : ℝ ↦ x ^ t) (Set.Ici 0) := by
  intro x _
  by_cases ht0 : t = 0
  · subst ht0
    simpa [Real.rpow_zero] using continuousWithinAt_const
  · exact (Real.continuousAt_rpow_const x t (Or.inr ht)).continuousWithinAt

private lemma rpow_mul_inv_self_Ici (t : ℝ) :
    ∀ x ≥ (0 : ℝ), x ^ t * x ^ (1 - t) = x := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hpos
  · by_cases ht0 : t = 0
    · simp [ht0]
    · rw [Real.zero_rpow ht0, zero_mul]
  · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

section InnerProductHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma one_comp_clm (T : H →L[ℂ] H) : (1 : H →L[ℂ] H) ∘L T = T := by
  rw [← ContinuousLinearMap.mul_def, one_mul]

private lemma comp_one_clm (T : H →L[ℂ] H) : T ∘L (1 : H →L[ℂ] H) = T := by
  rw [← ContinuousLinearMap.mul_def, mul_one]

private lemma re_inner_nonneg_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P) (ξ : H) :
    0 ≤ RCLike.re ⟪ξ, P ξ⟫_ℂ := by
  have h := (ContinuousLinearMap.le_def.mp hP).re_inner_nonneg_right ξ
  simpa using h

private lemma re_inner_le_opNorm_of_norm_eq_one {P : H →L[ℂ] H} {ξ : H} (hξ : ‖ξ‖ = 1) :
    RCLike.re ⟪ξ, P ξ⟫_ℂ ≤ ‖P‖ := by
  calc RCLike.re ⟪ξ, P ξ⟫_ℂ
      ≤ ‖⟪ξ, P ξ⟫_ℂ‖ := RCLike.re_le_norm _
    _ ≤ ‖ξ‖ * ‖P ξ‖ := norm_inner_le_norm _ _
    _ ≤ ‖ξ‖ * (‖P‖ * ‖ξ‖) := mul_le_mul_of_nonneg_left (P.le_opNorm ξ) (norm_nonneg ξ)
    _ = ‖P‖ := by rw [hξ, mul_one, one_mul]

private lemma sum_re_inner_le_norm_sum {n : ℕ} (M : Fin n → H →L[ℂ] H)
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    ∑ i : Fin n, RCLike.re ⟪ξ, M i ξ⟫_ℂ ≤ ‖∑ i : Fin n, M i‖ := by
  have hsum : ∑ i : Fin n, RCLike.re ⟪ξ, M i ξ⟫_ℂ =
      RCLike.re ⟪ξ, (∑ i : Fin n, M i) ξ⟫_ℂ := by
    simp [inner_sum, map_sum]
  rw [hsum]
  exact re_inner_le_opNorm_of_norm_eq_one hξ

end InnerProductHelpers

section MixedSchwarzRefinements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Generalized Mixed Cauchy–Schwarz Inequality -/

/-- Generalized mixed Cauchy–Schwarz inequality for continuous factorizations `ψ t * φ t = t`
on `[0, ∞)`. -/
theorem lemma_M_Cauchy (A : H →L[ℂ] H) {ψ φ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hψφ : ∀ t ∈ Set.Ici (0 : ℝ), ψ t * φ t = t) (ξ ζ : H) :
    ‖⟪ζ, A ξ⟫_ℂ‖ ≤ ‖cfc ψ A.modulus ξ‖ * ‖cfc φ (A†).modulus ζ‖ := by
  rw [norm_inner_symm]
  exact ContinuousLinearMap.norm_inner_le_norm_cfc_modulus_mul A hψ_cont hφ_cont
    (fun t ht ↦ hψφ t ht) ξ ζ

private lemma norm_inner_mixed_product_sq_le {m j : ℕ} (hj : j ∈ Finset.Icc 1 m)
    (A B X : H →L[ℂ] H) {ψ φ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψφ : ∀ t ≥ (0 : ℝ), ψ t * φ t = t) (ξ : H) :
    ‖⟪ξ, (X ∘L (A ^ m) ∘L B) ξ⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪ξ, mixedSchwarzLeftOp ψ A X j ξ⟫_ℂ *
        RCLike.re ⟪ξ, mixedSchwarzRightOp φ A B m j ξ⟫_ℂ := by
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  have hpow : A ^ m = (A ^ j) ∘L (A ^ (m - j)) := by
    rw [← ContinuousLinearMap.mul_def, ← pow_add, add_tsub_cancel_of_le hjm]
  have hinner : ⟪ξ, (X ∘L (A ^ m) ∘L B) ξ⟫_ℂ =
      ⟪((A ^ j)†) ((X†) ξ), ((A ^ (m - j)) ∘L B) ξ⟫_ℂ := by
    rw [hpow, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply]
  have hmc := lemma_M_Cauchy ((A ^ j)†) hψ_cont hφ_cont (fun t ht ↦ hψφ t ht)
    ((X†) ξ) (((A ^ (m - j)) ∘L B) ξ)
  rw [ContinuousLinearMap.adjoint_adjoint, norm_inner_symm, ← hinner] at hmc
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmc 2
  rw [mul_pow, norm_cfc_adjoint_apply_sq_eq_re_inner_mixedSchwarzLeftOp hψ_cont A X j ξ,
    norm_cfc_comp_apply_sq_eq_re_inner_mixedSchwarzRightOp hφ_cont A B m j ξ] at hsq
  exact hsq

/-! ### Mixed-Schwarz Power Numerical-Radius Inequalities -/

private lemma sInf_image_sphere_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E]
    [Subsingleton E] (f : E → ℝ) :
    sInf (f '' Metric.sphere (0 : E) 1) = 0 := by
  have hempty : Metric.sphere (0 : E) 1 = ∅ := by
    ext ξ
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_empty_iff_false, iff_false]
    intro hξ
    rw [Subsingleton.elim ξ 0, norm_zero] at hξ
    exact zero_ne_one hξ
  rw [hempty, Set.image_empty, Real.sInf_empty]

private lemma opNorm_eq_zero_of_subsingleton {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Subsingleton E] (T : E →L[ℂ] E) : ‖T‖ = 0 := by
  rw [Subsingleton.elim T 0, norm_zero]

/-- Mixed-Schwarz power numerical-radius inequality for operator sums with conjugate exponents
`p, q > 1` (`1 / p + 1 / q = 1`), continuous factorizations `ψ t * φ t = t` on `[0, ∞)`, and
`1 ≤ r`, refined by `mixedSchwarzGapInf`. -/
theorem thm_sch1 {n m : ℕ} (hm : 1 ≤ m) (A B X : Fin n → H →L[ℂ] H)
    {p q r : ℝ} (hpq : p.HolderConjugate q) (hr : 1 ≤ r) {ψ φ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hψφ : ∀ t ≥ (0 : ℝ), ψ t * φ t = t) :
    (∑ i : Fin n, X i ∘L (A i ^ m) ∘L B i).numericalRadius ^ (2 * r) ≤
      ((n : ℝ) ^ (2 * r - 1) / (m : ℝ)) *
        ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n,
            ((1 / p) • (mixedSchwarzLeftOp ψ (A i) (X i) j ^ (p * r)) +
              (1 / q) • (mixedSchwarzRightOp φ (A i) (B i) m j ^ (q * r)))‖ -
        min (1 / p) (1 / q) *
          mixedSchwarzGapInf m p q r
            (fun i j ↦ mixedSchwarzLeftOp ψ (A i) (X i) j)
            (fun i j ↦ mixedSchwarzRightOp φ (A i) (B i) m j) := by
  set W : H →L[ℂ] H := ∑ i : Fin n, X i ∘L (A i ^ m) ∘L B i
  set S : Fin n → ℕ → H →L[ℂ] H := fun i j ↦ mixedSchwarzLeftOp ψ (A i) (X i) j
  set T : Fin n → ℕ → H →L[ℂ] H := fun i j ↦ mixedSchwarzRightOp φ (A i) (B i) m j
  set RHS : ℝ :=
    ((n : ℝ) ^ (2 * r - 1) / (m : ℝ)) *
      ∑ j ∈ Finset.Icc 1 m,
        ‖∑ i : Fin n,
          ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r)))‖ -
      min (1 / p) (1 / q) * mixedSchwarzGapInf m p q r S T
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hr_nn : 0 ≤ r := by linarith
  have h2r_ge : 1 ≤ 2 * r := by linarith
  have h2r_pos : 0 < 2 * r := by linarith
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton,
      Real.zero_rpow h2r_pos.ne']
    have hsum0 :
        ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r)))‖ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ opNorm_eq_zero_of_subsingleton _
    have hgap0 : mixedSchwarzGapInf m p q r S T = 0 := by
      rw [mixedSchwarzGapInf_def, sInf_image_sphere_eq_zero_of_subsingleton]
    change 0 ≤ RHS
    dsimp only [RHS]
    rw [hsum0, hgap0, mul_zero, mul_zero, sub_zero]
  · have hp_pos : 0 < p := hpq.pos
    have hq_pos : 0 < q := hpq.symm.pos
    have hp_ge : 1 ≤ p := hpq.lt.le
    have hq_ge : 1 ≤ q := hpq.symm.lt.le
    have hsum_inv : 1 / p + 1 / q = 1 := by simpa [one_div] using hpq.inv_add_inv_eq_one
    have h1t : 1 - 1 / q = 1 / p := by linarith
    have hq_mem : 1 / q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by linarith [show 0 ≤ 1 / p by positivity]⟩
    have hr0_nn : 0 ≤ min (1 / p) (1 / q) := le_min (by positivity) (by positivity)
    have hpt : ∀ ξ : H, ‖ξ‖ = 1 → ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * r) ≤ RHS := by
      intro ξ hξ
      have hterm : ∀ j ∈ Finset.Icc 1 m, ∀ i : Fin n,
          ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * r) +
            min (1 / p) (1 / q) *
              ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
                (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2 ≤
            RCLike.re ⟪ξ, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))) ξ⟫_ℂ := by
        intro j hj i
        have hS_nn : 0 ≤ S i j := mixedSchwarzLeftOp_nonneg _ _ _ _
        have hT_nn : 0 ≤ T i j := mixedSchwarzRightOp_nonneg _ _ _ _ _
        have hSr_nn : 0 ≤ S i j ^ r := CFC.rpow_nonneg
        have hTr_nn : 0 ≤ T i j ^ r := CFC.rpow_nonneg
        have hs_nn : 0 ≤ RCLike.re ⟪ξ, S i j ξ⟫_ℂ := re_inner_nonneg_of_nonneg hS_nn ξ
        have ht_nn : 0 ≤ RCLike.re ⟪ξ, T i j ξ⟫_ℂ := re_inner_nonneg_of_nonneg hT_nn ξ
        set σ : ℝ := RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ
        set τ : ℝ := RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ
        have hσ_nn : 0 ≤ σ := re_inner_nonneg_of_nonneg hSr_nn ξ
        have hτ_nn : 0 ≤ τ := re_inner_nonneg_of_nonneg hTr_nn ξ
        have hsq := norm_inner_mixed_product_sq_le hj (A i) (B i) (X i) hψ_cont hφ_cont hψφ ξ
        have hrpow_sq : ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * r) ≤
            (RCLike.re ⟪ξ, S i j ξ⟫_ℂ) ^ r * (RCLike.re ⟪ξ, T i j ξ⟫_ℂ) ^ r := by
          rw [← Real.mul_rpow hs_nn ht_nn,
            show ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * r) =
              (‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ 2) ^ r by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat]]
          exact Real.rpow_le_rpow (sq_nonneg _) hsq hr_nn
        have hhm_S := ContinuousLinearMap.re_inner_rpow_le hS_nn hr hξ
        have hhm_T := ContinuousLinearMap.re_inner_rpow_le hT_nn hr hξ
        have hστ : ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * r) ≤ σ * τ :=
          hrpow_sq.trans (mul_le_mul hhm_S hhm_T (Real.rpow_nonneg ht_nn r) hσ_nn)
        have hyoung := Real.rpow_mul_rpow_add_min_sq_le (Real.rpow_nonneg hσ_nn p)
          (Real.rpow_nonneg hτ_nn q) hq_mem
        rw [h1t, ← Real.rpow_mul hσ_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
          ← Real.rpow_mul hτ_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hσ_nn, mul_one_div,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hτ_nn, mul_one_div] at hyoung
        have hhm_Sp := ContinuousLinearMap.re_inner_rpow_le hSr_nn hp_ge hξ
        have hhm_Tq := ContinuousLinearMap.re_inner_rpow_le hTr_nn hq_ge hξ
        rw [CFC.rpow_rpow_of_exponent_nonneg (S i j) r p hr_nn hp_pos.le hS_nn,
          mul_comm r p] at hhm_Sp
        rw [CFC.rpow_rpow_of_exponent_nonneg (T i j) r q hr_nn hq_pos.le hT_nn,
          mul_comm r q] at hhm_Tq
        have hrhs_inner :
            (1 / p) * σ ^ p + (1 / q) * τ ^ q ≤
              RCLike.re ⟪ξ, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))) ξ⟫_ℂ := by
          have hcomb : (1 / p) * σ ^ p + (1 / q) * τ ^ q ≤
              (1 / p) * RCLike.re ⟪ξ, (S i j ^ (p * r)) ξ⟫_ℂ +
                (1 / q) * RCLike.re ⟪ξ, (T i j ^ (q * r)) ξ⟫_ℂ :=
            add_le_add (mul_le_mul_of_nonneg_left hhm_Sp (by positivity))
              (mul_le_mul_of_nonneg_left hhm_Tq (by positivity))
          have hlin : (1 / p) * RCLike.re ⟪ξ, (S i j ^ (p * r)) ξ⟫_ℂ +
              (1 / q) * RCLike.re ⟪ξ, (T i j ^ (q * r)) ξ⟫_ℂ =
              RCLike.re ⟪ξ, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))) ξ⟫_ℂ := by
            rw [add_apply, smul_apply, smul_apply, inner_add_right, ← Complex.coe_smul,
              ← Complex.coe_smul, inner_smul_right, inner_smul_right, map_add]
            simp
          exact hcomb.trans_eq hlin
        calc ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * r) +
              min (1 / p) (1 / q) *
                ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
                  (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2
            ≤ σ * τ + min (1 / p) (1 / q) * (σ ^ (p / 2) - τ ^ (q / 2)) ^ 2 :=
              add_le_add hστ le_rfl
          _ ≤ (1 / p) * σ ^ p + (1 / q) * τ ^ q := hyoung
          _ ≤ RCLike.re ⟪ξ, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))) ξ⟫_ℂ :=
              hrhs_inner
      have hj_bound : ∀ j ∈ Finset.Icc 1 m,
          ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * r) +
            min (1 / p) (1 / q) * (n : ℝ) ^ (2 * r - 1) *
              ∑ i : Fin n,
                ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
                  (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2 ≤
            (n : ℝ) ^ (2 * r - 1) *
              ‖∑ i : Fin n, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r)))‖ := by
        intro j hj
        have hW_sum : ⟪ξ, W ξ⟫_ℂ = ∑ i : Fin n, ⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ := by
          simp [W, inner_sum]
        have hnorm_sum : ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * r) ≤
            (∑ i : Fin n, ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖) ^ (2 * r) := by
          rw [hW_sum]
          exact Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le _ _) (by linarith)
        have hjensen := sum_rpow_le_card_rpow_mul_sum_rpow Finset.univ
          (fun i : Fin n ↦ ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖)
          (fun _ _ ↦ norm_nonneg _) h2r_ge
        rw [Finset.card_univ, Fintype.card_fin] at hjensen
        have hsum_i := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm j hj i)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_i
        have hnr_nn : 0 ≤ (n : ℝ) ^ (2 * r - 1) := Real.rpow_nonneg (Nat.cast_nonneg n) _
        have hmul_n := mul_le_mul_of_nonneg_left hsum_i hnr_nn
        rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ (2 * r - 1)) (min (1 / p) (1 / q))] at hmul_n
        have hnorm_op := sum_re_inner_le_norm_sum
          (fun i : Fin n ↦ (1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))) hξ
        have hmul_op := mul_le_mul_of_nonneg_left hnorm_op hnr_nn
        calc ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * r) +
              min (1 / p) (1 / q) * (n : ℝ) ^ (2 * r - 1) *
                ∑ i : Fin n,
                  ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
                    (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2
            ≤ (n : ℝ) ^ (2 * r - 1) *
                ∑ i : Fin n, ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * r) +
              min (1 / p) (1 / q) * (n : ℝ) ^ (2 * r - 1) *
                ∑ i : Fin n,
                  ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
                    (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2 :=
              add_le_add (hnorm_sum.trans hjensen) le_rfl
          _ ≤ (n : ℝ) ^ (2 * r - 1) *
                ∑ i : Fin n,
                  RCLike.re ⟪ξ, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))) ξ⟫_ℂ :=
              hmul_n
          _ ≤ (n : ℝ) ^ (2 * r - 1) *
                ‖∑ i : Fin n, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r)))‖ :=
              hmul_op
      have hsum_j := Finset.sum_le_sum hj_bound
      have hcard_Icc : (Finset.Icc 1 m).card = m := by
        simp [Nat.card_Icc]
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard_Icc, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum_j
      have hdiv_m := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ 1 / (m : ℝ))
      have hlhs_simp : (1 / (m : ℝ)) * ((m : ℝ) * ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * r) +
          min (1 / p) (1 / q) * (n : ℝ) ^ (2 * r - 1) *
            ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
              ((RCLike.re ⟪ξ, (S i j ^ r) ξ⟫_ℂ) ^ (p / 2) -
                (RCLike.re ⟪ξ, (T i j ^ r) ξ⟫_ℂ) ^ (q / 2)) ^ 2) =
          ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * r) + min (1 / p) (1 / q) * mixedSchwarzGap m p q r S T ξ := by
        rw [mixedSchwarzGap_apply]
        field_simp [hm_ne]
      have hrhs_simp : (1 / (m : ℝ)) * ((n : ℝ) ^ (2 * r - 1) *
          ∑ j ∈ Finset.Icc 1 m,
            ‖∑ i : Fin n, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r)))‖) =
          ((n : ℝ) ^ (2 * r - 1) / (m : ℝ)) *
            ∑ j ∈ Finset.Icc 1 m,
              ‖∑ i : Fin n, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r)))‖ := by
        ring
      rw [hlhs_simp, hrhs_simp] at hdiv_m
      have hgap := mul_le_mul_of_nonneg_left (mixedSchwarzGapInf_le m p q r S T hξ) hr0_nn
      dsimp only [RHS]
      linarith
    obtain ⟨ξ₀, hξ₀_mem⟩ :=
      (NormedSpace.sphere_nonempty (x := (0 : H))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
    have hξ₀ : ‖ξ₀‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hξ₀_mem
    have hRHS_nn : 0 ≤ RHS := (Real.rpow_nonneg (norm_nonneg _) (2 * r)).trans (hpt ξ₀ hξ₀)
    have hw_le : W.numericalRadius ≤ RHS ^ (1 / (2 * r)) := by
      refine ContinuousLinearMap.numericalRadius_le_iff (Real.rpow_nonneg hRHS_nn _) |>.mpr ?_
      intro ξ hξ
      calc ‖⟪ξ, W ξ⟫_ℂ‖
          = (‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * r)) ^ (1 / (2 * r)) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h2r_pos.ne', Real.rpow_one]
        _ ≤ RHS ^ (1 / (2 * r)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hpt ξ hξ) (by positivity)
    calc W.numericalRadius ^ (2 * r)
        ≤ (RHS ^ (1 / (2 * r))) ^ (2 * r) :=
          Real.rpow_le_rpow W.numericalRadius_nonneg hw_le h2r_pos.le
      _ = RHS := by rw [← Real.rpow_mul hRHS_nn, one_div_mul_cancel h2r_pos.ne', Real.rpow_one]

/-- Power-function specialization (`ψ t = t ^ rlam`, `φ t = t ^ (1 - rlam)`) of the mixed-Schwarz
numerical-radius inequality for `rlam ∈ [0, 1]`. -/
theorem cor_okasha1 {n m : ℕ} (hm : 1 ≤ m) (A B X : Fin n → H →L[ℂ] H)
    {p q r rlam : ℝ} (hpq : p.HolderConjugate q) (hr : 1 ≤ r)
    (hrlam : rlam ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i : Fin n, X i ∘L (A i ^ m) ∘L B i).numericalRadius ^ (2 * r) ≤
      ((n : ℝ) ^ (2 * r - 1) / (m : ℝ)) *
        ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n,
            ((1 / p) • (mixedSchwarzPowerLeftOp rlam (A i) (X i) j ^ (p * r)) +
              (1 / q) • (mixedSchwarzPowerRightOp rlam (A i) (B i) m j ^ (q * r)))‖ -
        min (1 / p) (1 / q) *
          mixedSchwarzGapInf m p q r
            (fun i j ↦ mixedSchwarzPowerLeftOp rlam (A i) (X i) j)
            (fun i j ↦ mixedSchwarzPowerRightOp rlam (A i) (B i) m j) := by
  have h := thm_sch1 hm A B X hpq hr (continuousOn_rpow_Ici hrlam.1)
    (continuousOn_rpow_Ici (sub_nonneg.mpr hrlam.2)) (rpow_mul_inv_self_Ici rlam)
  simpa only [mixedSchwarzLeftOp_rpow, mixedSchwarzRightOp_rpow] using h

/-- Identity-factor specialization (`X_i = 1`, `B_i = 1`) of the mixed-Schwarz numerical-radius
inequality for operator power sums. -/
theorem cor_okasha2 {n m : ℕ} (hm : 1 ≤ m) (A : Fin n → H →L[ℂ] H)
    {p q r : ℝ} (hpq : p.HolderConjugate q) (hr : 1 ≤ r) {ψ φ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hψφ : ∀ t ≥ (0 : ℝ), ψ t * φ t = t) :
    (∑ i : Fin n, A i ^ m).numericalRadius ^ (2 * r) ≤
      ((n : ℝ) ^ (2 * r - 1) / (m : ℝ)) *
        ∑ j ∈ Finset.Icc 1 m,
          ‖∑ i : Fin n,
            ((1 / p) • ((cfc (fun t ↦ ψ t ^ 2) ((A i ^ j)†).modulus) ^ (p * r)) +
              (1 / q) •
                (((A i ^ (m - j))† ∘L cfc (fun t ↦ φ t ^ 2) (A i ^ j).modulus ∘L
                  (A i ^ (m - j))) ^ (q * r)))‖ -
        min (1 / p) (1 / q) *
          mixedSchwarzGapInf m p q r
            (fun i j ↦ cfc (fun t ↦ ψ t ^ 2) ((A i ^ j)†).modulus)
            (fun i j ↦ (A i ^ (m - j))† ∘L cfc (fun t ↦ φ t ^ 2) (A i ^ j).modulus ∘L
              (A i ^ (m - j))) := by
  have h := thm_sch1 hm A (fun _ ↦ 1) (fun _ ↦ 1) hpq hr hψ_cont hφ_cont hψφ
  simpa only [one_comp_clm, comp_one_clm, mixedSchwarzLeftOp_one, mixedSchwarzRightOp_one] using h

/-- Single-operator power specialization of the mixed-Schwarz numerical-radius inequality for
`rlam ∈ [0, 1]`. -/
theorem cor_okasha3 {m : ℕ} (hm : 1 ≤ m) (A : H →L[ℂ] H)
    {p q r rlam : ℝ} (hpq : p.HolderConjugate q) (hr : 1 ≤ r)
    (hrlam : rlam ∈ Set.Icc (0 : ℝ) 1) :
    (A ^ m).numericalRadius ^ (2 * r) ≤
      (1 / (m : ℝ)) *
        ∑ j ∈ Finset.Icc 1 m,
          ‖(1 / p) • ((((A ^ j)†).modulus ^ (2 * rlam)) ^ (p * r)) +
            (1 / q) •
              (((A ^ (m - j))† ∘L ((A ^ j).modulus ^ (2 * (1 - rlam))) ∘L
                (A ^ (m - j))) ^ (q * r))‖ -
        min (1 / p) (1 / q) *
          mixedSchwarzGapInf m p q r
            (fun _ : Fin 1 ↦ fun j ↦ ((A ^ j)†).modulus ^ (2 * rlam))
            (fun _ : Fin 1 ↦ fun j ↦
              (A ^ (m - j))† ∘L ((A ^ j).modulus ^ (2 * (1 - rlam))) ∘L (A ^ (m - j))) := by
  have h := cor_okasha2 hm (fun _ : Fin 1 ↦ A) hpq hr (continuousOn_rpow_Ici hrlam.1)
    (continuousOn_rpow_Ici (sub_nonneg.mpr hrlam.2)) (rpow_mul_inv_self_Ici rlam)
  have hL : ∀ j, cfc (fun t : ℝ ↦ (t ^ rlam) ^ 2) ((A ^ j)†).modulus =
      ((A ^ j)†).modulus ^ (2 * rlam) := fun j ↦ by
    rw [← mixedSchwarzLeftOp_one, mixedSchwarzLeftOp_rpow, mixedSchwarzPowerLeftOp_one]
  have hR : ∀ j, (A ^ (m - j))† ∘L cfc (fun t : ℝ ↦ (t ^ (1 - rlam)) ^ 2) (A ^ j).modulus ∘L
      (A ^ (m - j)) =
      (A ^ (m - j))† ∘L ((A ^ j).modulus ^ (2 * (1 - rlam))) ∘L (A ^ (m - j)) := fun j ↦ by
    rw [← mixedSchwarzRightOp_one, mixedSchwarzRightOp_rpow, mixedSchwarzPowerRightOp_one]
  simpa only [Fintype.sum_unique, Nat.cast_one, Real.one_rpow, one_div, hL, hR] using h

/-! ### Higher-Order Mixed-Schwarz Numerical-Radius Inequalities -/

/-- Higher-order mixed-Schwarz numerical-radius inequality for operator sums with integer power
`2 * k`, conjugate exponents `p, q > 1`, `1 ≤ r`, and unit-sphere remainder
`higherMixedSchwarzGapInf`. -/
theorem thm_sch2 {n m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (A B X : Fin n → H →L[ℂ] H) {p q r : ℝ} (hpq : p.HolderConjugate q) (hr : 1 ≤ r)
    {ψ φ : ℝ → ℝ} (hψ_cont : ContinuousOn ψ (Set.Ici 0))
    (hφ_cont : ContinuousOn φ (Set.Ici 0)) (hψφ : ∀ t ≥ (0 : ℝ), ψ t * φ t = t) :
    (∑ i : Fin n, X i ∘L (A i ^ m) ∘L B i).numericalRadius ^ (2 * k) ≤
      ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) *
        ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
          ‖(1 / p) • (mixedSchwarzLeftOp ψ (A i) (X i) j ^ (p * r)) +
            (1 / q) • (mixedSchwarzRightOp φ (A i) (B i) m j ^ (q * r))‖ ^ ((k : ℝ) / r) -
        min (1 / p) (1 / q) ^ k *
          higherMixedSchwarzGapInf m k p q
            (fun i j ↦ mixedSchwarzLeftOp ψ (A i) (X i) j)
            (fun i j ↦ mixedSchwarzRightOp φ (A i) (B i) m j) := by
  set W : H →L[ℂ] H := ∑ i : Fin n, X i ∘L (A i ^ m) ∘L B i
  set S : Fin n → ℕ → H →L[ℂ] H := fun i j ↦ mixedSchwarzLeftOp ψ (A i) (X i) j
  set T : Fin n → ℕ → H →L[ℂ] H := fun i j ↦ mixedSchwarzRightOp φ (A i) (B i) m j
  set RHS : ℝ :=
    ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) *
      ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
        ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ ^ ((k : ℝ) / r) -
      min (1 / p) (1 / q) ^ k * higherMixedSchwarzGapInf m k p q S T
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hk_ge : 1 ≤ 2 * k := by omega
  have h2k_pos : (0 : ℝ) < (2 * k : ℕ) := by exact_mod_cast hk_ge
  have hr_nn : 0 ≤ r := by linarith
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · rw [ContinuousLinearMap.numericalRadius_eq_zero_of_subsingleton,
      zero_pow (by omega : 2 * k ≠ 0)]
    have hk_pos : (0 : ℝ) < (k : ℝ) / r := div_pos (by exact_mod_cast hk) (zero_lt_one.trans_le hr)
    have hsum0 :
        ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
          ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ ^ ((k : ℝ) / r) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ by
        rw [opNorm_eq_zero_of_subsingleton, Real.zero_rpow hk_pos.ne']
    have hgap0 : higherMixedSchwarzGapInf m k p q S T = 0 := by
      rw [higherMixedSchwarzGapInf_def, sInf_image_sphere_eq_zero_of_subsingleton]
    change 0 ≤ RHS
    dsimp only [RHS]
    rw [hsum0, hgap0, mul_zero, mul_zero, sub_zero]
  · have hp_pos : 0 < p := hpq.pos
    have hq_pos : 0 < q := hpq.symm.pos
    have hp_ge : 1 ≤ p := hpq.lt.le
    have hq_ge : 1 ≤ q := hpq.symm.lt.le
    have hr0_nn : 0 ≤ min (1 / p) (1 / q) ^ k :=
      pow_nonneg (le_min (by positivity) (by positivity)) k
    have hpt : ∀ ξ : H, ‖ξ‖ = 1 → ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * k) ≤ RHS := by
      intro ξ hξ
      have hterm : ∀ j ∈ Finset.Icc 1 m, ∀ i : Fin n,
          ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * k) +
            min (1 / p) (1 / q) ^ k *
              ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
                (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2 ≤
            ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ ^ ((k : ℝ) / r) := by
        intro j hj i
        have hS_nn : 0 ≤ S i j := mixedSchwarzLeftOp_nonneg _ _ _ _
        have hT_nn : 0 ≤ T i j := mixedSchwarzRightOp_nonneg _ _ _ _ _
        have hSp_nn : 0 ≤ S i j ^ p := CFC.rpow_nonneg
        have hTq_nn : 0 ≤ T i j ^ q := CFC.rpow_nonneg
        have hs_nn : 0 ≤ RCLike.re ⟪ξ, S i j ξ⟫_ℂ := re_inner_nonneg_of_nonneg hS_nn ξ
        have ht_nn : 0 ≤ RCLike.re ⟪ξ, T i j ξ⟫_ℂ := re_inner_nonneg_of_nonneg hT_nn ξ
        set σ : ℝ := RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ
        set τ : ℝ := RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ
        have hσ_nn : 0 ≤ σ := re_inner_nonneg_of_nonneg hSp_nn ξ
        have hτ_nn : 0 ≤ τ := re_inner_nonneg_of_nonneg hTq_nn ξ
        have hsq := norm_inner_mixed_product_sq_le hj (A i) (B i) (X i) hψ_cont hφ_cont hψφ ξ
        have hpow_k : ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * k) ≤
            (RCLike.re ⟪ξ, S i j ξ⟫_ℂ * RCLike.re ⟪ξ, T i j ξ⟫_ℂ) ^ k := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) hsq k
        have hhm_S := ContinuousLinearMap.re_inner_rpow_le hS_nn hp_ge hξ
        have hhm_T := ContinuousLinearMap.re_inner_rpow_le hT_nn hq_ge hξ
        have hs_le : RCLike.re ⟪ξ, S i j ξ⟫_ℂ ≤ σ ^ (1 / p) := by
          calc RCLike.re ⟪ξ, S i j ξ⟫_ℂ
              = ((RCLike.re ⟪ξ, S i j ξ⟫_ℂ) ^ p) ^ (1 / p) := by
                rw [← Real.rpow_mul hs_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
            _ ≤ σ ^ (1 / p) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hs_nn _) hhm_S (by positivity)
        have ht_le : RCLike.re ⟪ξ, T i j ξ⟫_ℂ ≤ τ ^ (1 / q) := by
          calc RCLike.re ⟪ξ, T i j ξ⟫_ℂ
              = ((RCLike.re ⟪ξ, T i j ξ⟫_ℂ) ^ q) ^ (1 / q) := by
                rw [← Real.rpow_mul ht_nn, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
            _ ≤ τ ^ (1 / q) :=
                Real.rpow_le_rpow (Real.rpow_nonneg ht_nn _) hhm_T (by positivity)
        have hprod_k : ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * k) ≤
            (σ ^ (1 / p) * τ ^ (1 / q)) ^ k :=
          hpow_k.trans (pow_le_pow_left₀ (mul_nonneg hs_nn ht_nn)
            (mul_le_mul hs_le ht_le ht_nn (Real.rpow_nonneg hσ_nn _)) k)
        have hkm := Real.holderConjugate_rpow_pow_add_min_pow_sq_le hpq hσ_nn hτ_nn hk hr
        have hhm_Sr := ContinuousLinearMap.re_inner_rpow_le hSp_nn hr hξ
        have hhm_Tr := ContinuousLinearMap.re_inner_rpow_le hTq_nn hr hξ
        rw [CFC.rpow_rpow_of_exponent_nonneg (S i j) p r hp_pos.le hr_nn hS_nn] at hhm_Sr
        rw [CFC.rpow_rpow_of_exponent_nonneg (T i j) q r hq_pos.le hr_nn hT_nn] at hhm_Tr
        have hrhs_in : σ ^ r / p + τ ^ r / q ≤
            ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ := by
          have hcomb : σ ^ r / p + τ ^ r / q ≤
              (1 / p) * RCLike.re ⟪ξ, (S i j ^ (p * r)) ξ⟫_ℂ +
                (1 / q) * RCLike.re ⟪ξ, (T i j ^ (q * r)) ξ⟫_ℂ := by
            have h1p : σ ^ r / p = (1 / p) * σ ^ r := by ring
            have h1q : τ ^ r / q = (1 / q) * τ ^ r := by ring
            rw [h1p, h1q]
            exact add_le_add (mul_le_mul_of_nonneg_left hhm_Sr (by positivity))
              (mul_le_mul_of_nonneg_left hhm_Tr (by positivity))
          have hlin : (1 / p) * RCLike.re ⟪ξ, (S i j ^ (p * r)) ξ⟫_ℂ +
              (1 / q) * RCLike.re ⟪ξ, (T i j ^ (q * r)) ξ⟫_ℂ =
              RCLike.re ⟪ξ, ((1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))) ξ⟫_ℂ := by
            rw [add_apply, smul_apply, smul_apply, inner_add_right, ← Complex.coe_smul,
              ← Complex.coe_smul, inner_smul_right, inner_smul_right, map_add]
            simp
          exact (hcomb.trans_eq hlin).trans (re_inner_le_opNorm_of_norm_eq_one hξ)
        have hrhs_pow := Real.rpow_le_rpow
          (add_nonneg (div_nonneg (Real.rpow_nonneg hσ_nn _) hp_pos.le)
            (div_nonneg (Real.rpow_nonneg hτ_nn _) hq_pos.le))
          hrhs_in (by positivity : 0 ≤ (k : ℝ) / r)
        calc ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * k) +
              min (1 / p) (1 / q) ^ k *
                ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
                  (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2
            ≤ (σ ^ (1 / p) * τ ^ (1 / q)) ^ k +
                min (1 / p) (1 / q) ^ k * (σ ^ ((k : ℝ) / 2) - τ ^ ((k : ℝ) / 2)) ^ 2 :=
              add_le_add hprod_k le_rfl
          _ ≤ (σ ^ r / p + τ ^ r / q) ^ ((k : ℝ) / r) := hkm
          _ ≤ ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ ^ ((k : ℝ) / r) :=
              hrhs_pow
      have hj_bound : ∀ j ∈ Finset.Icc 1 m,
          ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * k) +
            min (1 / p) (1 / q) ^ k * (n : ℝ) ^ (2 * k - 1) *
              ∑ i : Fin n,
                ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
                  (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2 ≤
            (n : ℝ) ^ (2 * k - 1) *
              ∑ i : Fin n,
                ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ ^ ((k : ℝ) / r) := by
        intro j hj
        have hW_sum : ⟪ξ, W ξ⟫_ℂ = ∑ i : Fin n, ⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ := by
          simp [W, inner_sum]
        have hnorm_sum : ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * k) ≤
            (∑ i : Fin n, ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖) ^ (2 * k) := by
          rw [hW_sum]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) (2 * k)
        have hjensen := sum_pow_le_card_pow_mul_sum_pow Finset.univ
          (fun i : Fin n ↦ ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖)
          (fun _ _ ↦ norm_nonneg _) hk_ge
        rw [Finset.card_univ, Fintype.card_fin] at hjensen
        have hsum_i := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hterm j hj i)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_i
        have hnk_nn : 0 ≤ (n : ℝ) ^ (2 * k - 1) := pow_nonneg (Nat.cast_nonneg n) _
        have hmul_n := mul_le_mul_of_nonneg_left hsum_i hnk_nn
        rw [mul_add, ← mul_assoc, mul_comm ((n : ℝ) ^ (2 * k - 1)) (min (1 / p) (1 / q) ^ k)]
          at hmul_n
        calc ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * k) +
              min (1 / p) (1 / q) ^ k * (n : ℝ) ^ (2 * k - 1) *
                ∑ i : Fin n,
                  ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
                    (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2
            ≤ (n : ℝ) ^ (2 * k - 1) *
                ∑ i : Fin n, ‖⟪ξ, (X i ∘L (A i ^ m) ∘L B i) ξ⟫_ℂ‖ ^ (2 * k) +
              min (1 / p) (1 / q) ^ k * (n : ℝ) ^ (2 * k - 1) *
                ∑ i : Fin n,
                  ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
                    (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2 :=
              add_le_add (hnorm_sum.trans hjensen) le_rfl
          _ ≤ (n : ℝ) ^ (2 * k - 1) *
                ∑ i : Fin n,
                  ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ ^ ((k : ℝ) / r) :=
              hmul_n
      have hsum_j := Finset.sum_le_sum hj_bound
      have hcard_Icc : (Finset.Icc 1 m).card = m := by
        simp [Nat.card_Icc]
      rw [Finset.sum_add_distrib, Finset.sum_const, hcard_Icc, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum_j
      have hdiv_m := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ 1 / (m : ℝ))
      have hlhs_simp : (1 / (m : ℝ)) * ((m : ℝ) * ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * k) +
          min (1 / p) (1 / q) ^ k * (n : ℝ) ^ (2 * k - 1) *
            ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
              ((RCLike.re ⟪ξ, (S i j ^ p) ξ⟫_ℂ) ^ ((k : ℝ) / 2) -
                (RCLike.re ⟪ξ, (T i j ^ q) ξ⟫_ℂ) ^ ((k : ℝ) / 2)) ^ 2) =
          ‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * k) +
            min (1 / p) (1 / q) ^ k * higherMixedSchwarzGap m k p q S T ξ := by
        rw [higherMixedSchwarzGap_apply]
        field_simp [hm_ne]
      have hrhs_simp : (1 / (m : ℝ)) * ((n : ℝ) ^ (2 * k - 1) *
          ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
            ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ ^ ((k : ℝ) / r)) =
          ((n : ℝ) ^ (2 * k - 1) / (m : ℝ)) *
            ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
              ‖(1 / p) • (S i j ^ (p * r)) + (1 / q) • (T i j ^ (q * r))‖ ^ ((k : ℝ) / r) := by
        ring
      rw [hlhs_simp, hrhs_simp] at hdiv_m
      have hgap := mul_le_mul_of_nonneg_left (higherMixedSchwarzGapInf_le m k p q S T hξ) hr0_nn
      dsimp only [RHS]
      linarith
    obtain ⟨ξ₀, hξ₀_mem⟩ :=
      (NormedSpace.sphere_nonempty (x := (0 : H))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
    have hξ₀ : ‖ξ₀‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hξ₀_mem
    have hRHS_nn : 0 ≤ RHS := (pow_nonneg (norm_nonneg _) (2 * k)).trans (hpt ξ₀ hξ₀)
    have hw_le : W.numericalRadius ≤ RHS ^ (1 / ((2 * k : ℕ) : ℝ)) := by
      refine ContinuousLinearMap.numericalRadius_le_iff (Real.rpow_nonneg hRHS_nn _) |>.mpr ?_
      intro ξ hξ
      calc ‖⟪ξ, W ξ⟫_ℂ‖
          = ((‖⟪ξ, W ξ⟫_ℂ‖ ^ (2 * k) : ℝ)) ^ (1 / ((2 * k : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
              mul_one_div_cancel h2k_pos.ne', Real.rpow_one]
        _ ≤ RHS ^ (1 / ((2 * k : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) (hpt ξ hξ) (by positivity)
    calc W.numericalRadius ^ (2 * k)
        ≤ (RHS ^ (1 / ((2 * k : ℕ) : ℝ))) ^ (2 * k) :=
          pow_le_pow_left₀ W.numericalRadius_nonneg hw_le (2 * k)
      _ = RHS := by
          rw [← Real.rpow_natCast (RHS ^ _), ← Real.rpow_mul hRHS_nn,
            one_div_mul_cancel h2k_pos.ne', Real.rpow_one]

/-- Equal-exponent (`k = 1`, `p = q = 2`) specialization of the higher-order mixed-Schwarz
numerical-radius inequality. -/
theorem cor_sch2_equal_exponents {n m : ℕ} (hm : 1 ≤ m)
    (A B X : Fin n → H →L[ℂ] H) {r : ℝ} (hr : 1 ≤ r) {ψ φ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ici 0)) (hφ_cont : ContinuousOn φ (Set.Ici 0))
    (hψφ : ∀ t ≥ (0 : ℝ), ψ t * φ t = t) :
    (∑ i : Fin n, X i ∘L (A i ^ m) ∘L B i).numericalRadius ^ 2 ≤
      ((n : ℝ) / ((m : ℝ) * (2 : ℝ) ^ (1 / r))) *
        ∑ j ∈ Finset.Icc 1 m, ∑ i : Fin n,
          ‖mixedSchwarzLeftOp ψ (A i) (X i) j ^ (2 * r) +
            mixedSchwarzRightOp φ (A i) (B i) m j ^ (2 * r)‖ ^ (1 / r) -
        (1 / 2 : ℝ) *
          higherMixedSchwarzGapInf m 1 2 2
            (fun i j ↦ mixedSchwarzLeftOp ψ (A i) (X i) j)
            (fun i j ↦ mixedSchwarzRightOp φ (A i) (B i) m j) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := thm_sch2 hm (le_refl 1) A B X h22 hr hψ_cont hφ_cont hψφ
  have hnorm : ∀ U V : H →L[ℂ] H,
      ‖(1 / 2 : ℝ) • U + (1 / 2 : ℝ) • V‖ ^ ((1 : ℝ) / r) =
        ((2 : ℝ) ^ (1 / r))⁻¹ * ‖U + V‖ ^ (1 / r) := by
    intro U V
    rw [← smul_add (1 / 2 : ℝ) U V, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.mul_rpow (by norm_num) (norm_nonneg _), one_div (2 : ℝ), Real.inv_rpow (by norm_num)]
  simp only [mul_one, Nat.reduceSub, pow_one, Nat.cast_one, min_self, hnorm,
    ← Finset.mul_sum] at h
  simpa only [div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm] using h

end MixedSchwarzRefinements

/-! ### Intended-Domain Noncommuting Strict-Refinement Witness -/

section Witness

/-- Intended-domain joint non-vacuity and strict-refinement witness on `EuclideanSpace ℂ (Fin 2)`:
there exist noncommuting operators `A, B, X` (`A ∘L B ≠ B ∘L A`) for which the mixed-Schwarz
refinement gap `mixedSchwarzGapInf` is strictly positive. -/
theorem exists_noncommuting_mixedSchwarz_strict_refinement_finTwo :
    ∃ A B X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ∘L B ≠ B ∘L A ∧
        0 < mixedSchwarzGapInf 1 2 2 1
          (fun (_ : Fin 1) j ↦ mixedSchwarzLeftOp Real.sqrt A X j)
          (fun (_ : Fin 1) j ↦ mixedSchwarzRightOp Real.sqrt A B 1 j) := by
  let H₂ := EuclideanSpace ℂ (Fin 2)
  let e₀ : H₂ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : H₂ := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  let P₁ : H₂ →L[ℂ] H₂ := InnerProductSpace.rankOne ℂ e₁ e₁
  let A : H₂ →L[ℂ] H₂ := 1 + P₁
  let B : H₂ →L[ℂ] H₂ := (4 : ℂ) • (1 : H₂ →L[ℂ] H₂) + ContinuousLinearMap.jordanShiftFinTwo
  let X : H₂ →L[ℂ] H₂ := 1
  refine ⟨A, B, X, ?_, ?_⟩
  · have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
    have he₀_norm : ‖e₀‖ = 1 := horth.1 0
    have he₁_norm : ‖e₁‖ = 1 := horth.1 1
    have he₁_inner : ⟪e₁, e₁⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he₁_norm]; simp
    have he₁₀_inner : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
    have hAe₀ : A e₀ = e₀ := by
      simp [A, P₁, InnerProductSpace.rankOne_apply, he₁₀_inner]
    have hAe₁ : A e₁ = (2 : ℂ) • e₁ := by
      simp [A, P₁, InnerProductSpace.rankOne_apply, he₁_norm, two_smul]
    have hJe₁ : ContinuousLinearMap.jordanShiftFinTwo e₁ = e₀ := by
      rw [ContinuousLinearMap.jordanShiftFinTwo_def, InnerProductSpace.rankOne_apply]
      change ⟪e₁, e₁⟫_ℂ • e₀ = e₀
      rw [he₁_inner, one_smul]
    have hBe₁ : B e₁ = (4 : ℂ) • e₁ + e₀ := by
      simp [B, hJe₁]
    intro hcomm
    have h1 : (A ∘L B) e₁ = (8 : ℂ) • e₁ + e₀ := by
      rw [ContinuousLinearMap.comp_apply, hBe₁, map_add, map_smul, hAe₁, hAe₀, smul_smul]
      norm_num
    have h2 : (B ∘L A) e₁ = (8 : ℂ) • e₁ + (2 : ℂ) • e₀ := by
      rw [ContinuousLinearMap.comp_apply, hAe₁, map_smul, hBe₁, smul_add, smul_smul]
      norm_num
    have heq := congrArg (fun T : H₂ →L[ℂ] H₂ ↦ T e₁) hcomm
    rw [h1, h2] at heq
    have hsub : e₀ = 0 := by
      have h0 : (8 : ℂ) • e₁ + e₀ - ((8 : ℂ) • e₁ + e₀) =
          (8 : ℂ) • e₁ + (2 : ℂ) • e₀ - ((8 : ℂ) • e₁ + e₀) := by rw [heq]
      rw [sub_self] at h0
      have hrhs : (8 : ℂ) • e₁ + (2 : ℂ) • e₀ - ((8 : ℂ) • e₁ + e₀) = e₀ := by
        rw [two_smul]
        abel
      rw [hrhs] at h0
      exact h0.symm
    have hnorm0 : (1 : ℝ) = 0 := by
      rw [← he₀_norm, hsub, norm_zero]
    norm_num at hnorm0
  · have hP₁_idem : P₁ ∘L P₁ = P₁ := by
      ext v
      have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
      have he₁_norm : ‖e₁‖ = 1 := horth.1 1
      simp [P₁, InnerProductSpace.rankOne_apply, he₁_norm]
    have hP₁_adj : P₁† = P₁ := by
      symm
      rw [ContinuousLinearMap.eq_adjoint_iff]
      intro u v
      simp only [P₁, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
        inner_conj_symm]
      ring
    have hP₁_nn : 0 ≤ P₁ := by
      have hstar : 0 ≤ star P₁ * P₁ := star_mul_self_nonneg P₁
      rwa [ContinuousLinearMap.star_eq_adjoint, hP₁_adj, ContinuousLinearMap.mul_def,
        hP₁_idem] at hstar
    have hA_nn : 0 ≤ A := add_nonneg zero_le_one hP₁_nn
    have hA_pos : A.IsPositive := by simpa using ContinuousLinearMap.le_def.mp hA_nn
    have hA_adj : A† = A := hA_pos.isSelfAdjoint.adjoint_eq
    have hA_mod : A.modulus = A := hA_pos.modulus_eq
    have hcfc_sqrt : cfc (fun t : ℝ ↦ Real.sqrt t ^ 2) A = A := by
      have hspec : spectrum ℝ A ⊆ Set.Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hA_nn ht
      calc cfc (fun t : ℝ ↦ Real.sqrt t ^ 2) A
          = cfc (fun t : ℝ ↦ t) A := cfc_congr fun t ht ↦ Real.sq_sqrt (hspec ht)
        _ = A := cfc_id' ℝ A hA_pos.isSelfAdjoint
    have hS_eq : mixedSchwarzLeftOp Real.sqrt A X 1 = A := by
      simp only [X, mixedSchwarzLeftOp_one, pow_one, hA_adj, hA_mod, hcfc_sqrt]
    have hT_eq : mixedSchwarzRightOp Real.sqrt A B 1 1 = B† ∘L A ∘L B := by
      rw [mixedSchwarzRightOp_def, Nat.sub_self, pow_zero, one_comp_clm, pow_one, hA_mod,
        hcfc_sqrt]
    have hS_le : ∀ ξ : H₂, ‖ξ‖ = 1 →
        RCLike.re ⟪ξ, (mixedSchwarzLeftOp Real.sqrt A X 1 ^ (1 : ℝ)) ξ⟫_ℂ ≤ 2 := by
      intro ξ hξ
      rw [hS_eq, CFC.rpow_one A hA_nn]
      have hA_norm : ‖A‖ ≤ 2 := by
        have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
        have hP₁_norm : ‖P₁‖ = 1 := by
          rw [InnerProductSpace.norm_rankOne, horth.1 1, mul_one]
        calc ‖A‖ ≤ ‖(1 : H₂ →L[ℂ] H₂)‖ + ‖P₁‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le hP₁_norm.le
          _ = 2 := by norm_num
      exact (re_inner_le_opNorm_of_norm_eq_one hξ).trans hA_norm
    have hT_ge : ∀ ξ : H₂, ‖ξ‖ = 1 →
        9 ≤ RCLike.re ⟪ξ, (mixedSchwarzRightOp Real.sqrt A B 1 1 ^ (1 : ℝ)) ξ⟫_ℂ := by
      intro ξ hξ
      have hT_nn : 0 ≤ mixedSchwarzRightOp Real.sqrt A B 1 1 :=
        mixedSchwarzRightOp_nonneg _ _ _ _ _
      rw [CFC.rpow_one _ hT_nn, hT_eq, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      have hy_ge : ‖B ξ‖ ^ 2 ≤ RCLike.re ⟪B ξ, A (B ξ)⟫_ℂ := by
        have hA_apply : A (B ξ) = B ξ + P₁ (B ξ) := by simp [A]
        have h1 : RCLike.re ⟪B ξ, A (B ξ)⟫_ℂ =
            ‖B ξ‖ ^ 2 + RCLike.re ⟪B ξ, P₁ (B ξ)⟫_ℂ := by
          rw [hA_apply, inner_add_right, map_add, inner_self_eq_norm_sq_to_K]
          norm_cast
        have h2 : 0 ≤ RCLike.re ⟪B ξ, P₁ (B ξ)⟫_ℂ := re_inner_nonneg_of_nonneg hP₁_nn (B ξ)
        linarith
      have hB_norm : 3 ≤ ‖B ξ‖ := by
        have htri := norm_sub_norm_le ((4 : ℂ) • ξ) (-ContinuousLinearMap.jordanShiftFinTwo ξ)
        have hB_eq : B ξ = (4 : ℂ) • ξ - (-ContinuousLinearMap.jordanShiftFinTwo ξ) := by
          simp [B, sub_neg_eq_add]
        rw [← hB_eq] at htri
        have h4 : ‖(4 : ℂ) • ξ‖ = 4 := by
          rw [norm_smul, Complex.norm_ofNat, hξ, mul_one]
        have hJ : ‖-ContinuousLinearMap.jordanShiftFinTwo ξ‖ ≤ 1 := by
          rw [norm_neg]
          calc ‖ContinuousLinearMap.jordanShiftFinTwo ξ‖
              ≤ ‖ContinuousLinearMap.jordanShiftFinTwo‖ * ‖ξ‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ = 1 := by rw [ContinuousLinearMap.norm_jordanShiftFinTwo, hξ, mul_one]
        linarith
      nlinarith
    have hgap_ge : ∀ ξ ∈ Metric.sphere (0 : H₂) 1,
        (49 : ℝ) ≤
          mixedSchwarzGap 1 2 2 1
            (fun (_ : Fin 1) j ↦ mixedSchwarzLeftOp Real.sqrt A X j)
            (fun (_ : Fin 1) j ↦ mixedSchwarzRightOp Real.sqrt A B 1 j) ξ := by
      intro ξ hξ_mem
      have hξ : ‖ξ‖ = 1 := by rwa [Metric.mem_sphere, dist_zero_right] at hξ_mem
      rw [mixedSchwarzGap_fin_one]
      simp only [Nat.cast_one, div_one, one_mul, Finset.Icc_self, Finset.sum_singleton,
        show (2 : ℝ) / 2 = 1 by norm_num]
      rw [Real.rpow_one (RCLike.re ⟪ξ, (mixedSchwarzLeftOp Real.sqrt A X 1 ^ (1 : ℝ)) ξ⟫_ℂ),
        Real.rpow_one (RCLike.re ⟪ξ, (mixedSchwarzRightOp Real.sqrt A B 1 1 ^ (1 : ℝ)) ξ⟫_ℂ)]
      have h1 := hS_le ξ hξ
      have h2 := hT_ge ξ hξ
      nlinarith
    have hne : (mixedSchwarzGap 1 2 2 1
        (fun (_ : Fin 1) j ↦ mixedSchwarzLeftOp Real.sqrt A X j)
        (fun (_ : Fin 1) j ↦ mixedSchwarzRightOp Real.sqrt A B 1 j) ''
        Metric.sphere (0 : H₂) 1).Nonempty := by
      obtain ⟨ξ₀, hξ₀⟩ :=
        (NormedSpace.sphere_nonempty (x := (0 : H₂))).mpr (zero_le_one : (0 : ℝ) ≤ 1)
      exact ⟨_, ⟨ξ₀, hξ₀, rfl⟩⟩
    have hinf_ge : (49 : ℝ) ≤
        mixedSchwarzGapInf 1 2 2 1
          (fun (_ : Fin 1) j ↦ mixedSchwarzLeftOp Real.sqrt A X j)
          (fun (_ : Fin 1) j ↦ mixedSchwarzRightOp Real.sqrt A B 1 j) := by
      rw [mixedSchwarzGapInf_def]
      refine le_csInf hne ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hgap_ge ξ hξ
    linarith

end Witness

end Papers.arxiv_2307_11135
