module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11627.AbelLidskiiRing
public import Papers.arxiv_2303_11627.SectorialLoewner

import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
import PaperLib.Analysis.Fredholm.OuterSpectralSplitting
import PaperLib.Analysis.FredholmDeterminant.SingularValueBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Nth
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Adjoint

/-!
# Theorems 2 and 3 (Abel–Lidskii Basis Property) and Section 3.5 Remark

Formalization of Theorems 2, Theorem 3, the $0 < \alpha < 1$
intra-block bound, and the unconditional Schatten-star equivalence from the Section 3.5 Remark of
M. V. Kukushkin, *Schatten-von Neumann classes with more subtle asymptotics than one of the power
type* (`arXiv:2303.11627v1`), proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers.

## Main declarations

- `singularValue_realPart_two_mul_le`, `memSchattenStar_iff_realPart_of_isSectorialCLM`:
  unconditional equivalence $B \in \mathfrak{S}^\star_\rho \iff \mathfrak{Re}\,B \in
  \mathfrak{S}^\star_\rho$ for compact sectorial operators (Section 3.5 Remark, lines 1092--1108).
- `theorem2_abelLidskii` (`\label{T2}`, lines 839--845): Abel–Lidskii series expansion `(S1)` under
  $s_n(B) = o(n^{-1/\alpha})$.
- `theorem3_abelLidskii_with_gaps` (`\label{T3}`, lines 865--879 and 1033): Abel–Lidskii series
  expansion `(S1)` with power-type gaps and intra-block clustering under
  $(\ln^{1+1/\alpha} x)'_{s_m(B)^{-1}} = o(m^{-1/\alpha})$.
- `theorem3_abelLidskii_with_gaps_of_lt_one`: literal upper-index intra-block inequality (line 876)
  when $0 < \alpha < 1$.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1--1487):
- Section 3.5 (lines 839--864): `theorem2_abelLidskii`.
- Section 3.5 (lines 865--1091): `theorem3_abelLidskii_with_gaps`,
  `theorem3_abelLidskii_with_gaps_of_lt_one`.
- Section 3.5 Remark (lines 1092--1108): `singularValue_realPart_two_mul_le`,
  `memSchattenStar_iff_realPart_of_isSectorialCLM`.

## Formalization Notes

- At line 835 (`\label{eq11}` / Theorem 2), the displayed singular-value condition is printed as
  $s_m^{-1}(B) = o(m^{-1/\rho})$ in place of $s_m(B) = o(m^{-1/\rho})$ (as correctly stated in
  Theorem 2, lines 839--845); `theorem2_abelLidskii` uses the valid condition
  $s_n(B) = o((n+1)^{-1/\alpha})$.
- At line 876, the intra-block inequality is written with upper index
  $K |\lambda_{N_\nu + k}|^{\alpha - 1}$ in place of the proof's lower index
  $K |\lambda_{N_\nu + k - 1}|^{\alpha - 1}$ (line 1033). This holds when $0 < \alpha < 1$
  (`theorem3_abelLidskii_with_gaps_of_lt_one`), whereas `theorem3_abelLidskii_with_gaps` proves
  both line 872 and line 1033 for all positive non-integer $\alpha > 0$ (see
  `erratum_L876_alpha_gt_one` for $\alpha > 1$).
-/

open scoped InnerProductSpace NNReal ENNReal BigOperators ComplexStarModule
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Section 3.5 Remark: unconditional Schatten-star equivalence for `ℜ B` -/

private theorem memSchatten_of_two_mul_le' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S T : H →L[ℂ] H} {c p : ℝ} (hc : 0 ≤ c)
    (hle : ∀ n : ℕ, (S.singularValue (2 * n) : ℝ) ≤ c * (T.singularValue n : ℝ))
    (hT : T.MemSchatten p) : S.MemSchatten p := by
  have hp : 0 < p := hT.pos
  rw [ContinuousLinearMap.memSchatten_iff_tsum_ne_top] at hT ⊢
  refine ⟨hp, ?_⟩
  have hbound : ∀ n : ℕ, (S.singularValue (2 * n) : ℝ≥0∞) ^ p ≤
      (ENNReal.ofReal c) ^ p * (T.singularValue n : ℝ≥0∞) ^ p := fun n ↦ by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    refine ENNReal.rpow_le_rpow ?_ hp.le
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hodd : ∀ n : ℕ, (S.singularValue (2 * n + 1) : ℝ≥0∞) ^ p ≤
      (ENNReal.ofReal c) ^ p * (T.singularValue n : ℝ≥0∞) ^ p := fun n ↦
    (ENNReal.rpow_le_rpow
      (ENNReal.coe_le_coe.mpr (S.antitone_singularValue (Nat.le_succ (2 * n)))) hp.le).trans
      (hbound n)
  rw [← tsum_even_add_odd CompleteLattice.summable CompleteLattice.summable]
  have hle_sum : (∑' n, (S.singularValue (2 * n) : ℝ≥0∞) ^ p) +
      (∑' n, (S.singularValue (2 * n + 1) : ℝ≥0∞) ^ p) ≤
      2 * (ENNReal.ofReal c) ^ p * (∑' n, (T.singularValue n : ℝ≥0∞) ^ p) :=
    (add_le_add (tsum_le_tsum hbound) (tsum_le_tsum hodd)).trans_eq <| by
      rw [ENNReal.tsum_mul_left, ← two_mul, mul_assoc]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)) hT.2) hle_sum

/-- Universal Ky Fan bound $s_{2m}(\mathfrak{Re}\,B) \le s_m(B)$ for any bounded operator $B$
on a complex Hilbert space. -/
theorem singularValue_realPart_two_mul_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (B : H →L[ℂ] H) (m : ℕ) :
    ((ℜ B : H →L[ℂ] H).singularValue (2 * m) : ℝ) ≤ (B.singularValue m : ℝ) := by
  have hr : ((2 : ℝ)⁻¹ : ℝ) • (B + B.adjoint) = ((2 : ℂ)⁻¹) • (B + B.adjoint) :=
    ContinuousLinearMap.ext fun x ↦ by
      change ((2 : ℝ)⁻¹ : ℝ) • ((B + B.adjoint) x) = ((2 : ℂ)⁻¹) • ((B + B.adjoint) x)
      rw [← Complex.coe_smul]; norm_num
  rw [realPart_apply_coe, ContinuousLinearMap.star_eq_adjoint, hr,
    ContinuousLinearMap.singularValue_smul, NNReal.coe_mul, coe_nnNorm, norm_inv,
    Complex.norm_ofNat]
  have hadd : (B + B.adjoint).singularValue (2 * m) ≤ 2 * B.singularValue m := by
    rw [two_mul]
    calc (B + B.adjoint).singularValue (m + m)
        ≤ B.singularValue m + B.adjoint.singularValue m :=
          ContinuousLinearMap.singularValue_add_index_le B B.adjoint m m
      _ = B.singularValue m + B.singularValue m := by
          rw [ContinuousLinearMap.singularValue_adjoint]
      _ = 2 * B.singularValue m := (two_mul _).symm
  have hreal : ((B + B.adjoint).singularValue (2 * m) : ℝ) ≤ 2 * (B.singularValue m : ℝ) := by
    exact_mod_cast hadd
  linarith

/-- Unconditional Schatten-star equivalence (completing the Section 3.5 Remark, lines 1092--1108):
for every sectorial operator $B$ on a complex Hilbert space and every $\rho > 0$,
$B \in \mathfrak{S}^\star_\rho \iff \mathfrak{Re}\,B \in \mathfrak{S}^\star_\rho$. -/
theorem memSchattenStar_iff_realPart_of_isSectorialCLM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {θ ρ : ℝ}
    (hB : IsSectorialCLM B θ) :
    MemSchattenStar ρ B ↔ MemSchattenStar ρ (ℜ B : H →L[ℂ] H) := by
  obtain ⟨hθ0, hθpi, -⟩ := isSectorialCLM_iff.mp hB
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ0, Real.pi_pos], hθpi⟩
  have hiff_p : ∀ p : ℝ, B.MemSchatten p ↔ (ℜ B : H →L[ℂ] H).MemSchatten p := fun p ↦
    ⟨fun hBp ↦ memSchatten_of_two_mul_le' zero_le_one
        (fun m ↦ by simpa using singularValue_realPart_two_mul_le B m) hBp,
     fun hRep ↦ memSchatten_of_two_mul_le' (inv_nonneg.mpr hcos_pos.le)
        (fun m ↦ singularValue_two_mul_le_sec_mul_realPart hB m) hRep⟩
  simp only [memSchattenStar_iff, hiff_p]

/-! ### 2. Subsequence bracketing and arc summability helpers -/

private lemma exists_bracket_subseq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {ev : ℕ → ℂ} (hEv : IsEigenvalueEnum B ev) {R_tilde : ℕ → ℝ}
    (hR_mono : StrictMono R_tilde) (hR_tend : Tendsto R_tilde atTop atTop)
    (hR0 : ‖B‖⁻¹ ≤ R_tilde 0) (hR_av : ∀ k q : ℕ, ‖ev q‖⁻¹ ≠ R_tilde k) :
    ∃ (k : ℕ → ℕ) (N : ℕ → ℕ), StrictMono k ∧ N 0 = 0 ∧ StrictMono N ∧
      ‖B‖⁻¹ ≤ R_tilde (k 0) ∧ (∀ ν q : ℕ, ‖ev q‖⁻¹ ≠ R_tilde (k ν)) ∧
      (∀ ν q : ℕ, ‖ev q‖⁻¹ < R_tilde (k ν) ↔ q < N (ν + 1)) := by
  classical
  obtain ⟨hEv_inj, hEv_range, hEv_anti⟩ := isEigenvalueEnum_iff.mp hEv
  have hev_mem : ∀ q : ℕ, ev q ∈ spectrum ℂ B \ {0} := fun q ↦ hEv_range ▸ Set.mem_range_self q
  have htend_0 : Tendsto (fun q : ℕ ↦ ‖ev q‖) atTop (𝓝 0) :=
    tendsto_norm_zero_of_inj_mem_spectrum hBc hEv_inj hev_mem
  have htend_top : Tendsto (fun q : ℕ ↦ ‖ev q‖⁻¹) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ by
      rcases le_or_gt M 0 with hM | hM
      · exact ⟨0, fun q _ ↦ hM.trans (inv_nonneg.mpr (norm_nonneg _))⟩
      · obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp htend_0 M⁻¹ (inv_pos.mpr hM)
        refine ⟨Q, fun q hq ↦ (le_inv_comm₀ hM (norm_pos_iff.mpr (hev_mem q).2)).mpr ?_⟩
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hQ q hq).le
  let cnt (r : ℝ) : ℕ := Nat.find (tendsto_atTop.mp htend_top r).exists
  have hcnt_iff (r : ℝ) (q : ℕ) : q < cnt r ↔ ‖ev q‖⁻¹ < r := by
    constructor
    · intro hq; exact not_le.mp (Nat.find_min (tendsto_atTop.mp htend_top r).exists hq)
    · intro hlt; by_contra hle; push Not at hle
      have hspec : r ≤ ‖ev (cnt r)‖⁻¹ := Nat.find_spec (tendsto_atTop.mp htend_top r).exists
      have hmono : ‖ev (cnt r)‖⁻¹ ≤ ‖ev q‖⁻¹ :=
        inv_anti₀ (norm_pos_iff.mpr (hev_mem q).2) (hEv_anti hle)
      linarith
  let k : ℕ → ℕ := Nat.rec
    (Nat.find (tendsto_atTop.mp hR_tend (‖ev 0‖⁻¹ + 1)).exists)
    (fun ν kν ↦ max (kν + 1)
      (Nat.find (tendsto_atTop.mp hR_tend (‖ev (cnt (R_tilde kν))‖⁻¹ + 1)).exists))
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun ν ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let N : ℕ → ℕ := fun ν ↦ match ν with | 0 => 0 | ν + 1 => cnt (R_tilde (k ν))
  have hN0_lt : N 0 < N 1 := by
    change 0 < cnt (R_tilde (k 0))
    rw [hcnt_iff]
    have hsp := Nat.find_spec (tendsto_atTop.mp hR_tend (‖ev 0‖⁻¹ + 1)).exists
    change ‖ev 0‖⁻¹ + 1 ≤ R_tilde (k 0) at hsp
    linarith
  have hN_succ_lt (ν : ℕ) : N (ν + 1) < N (ν + 2) := by
    change cnt (R_tilde (k ν)) < cnt (R_tilde (k (ν + 1)))
    rw [hcnt_iff]
    let j := Nat.find (tendsto_atTop.mp hR_tend (‖ev (cnt (R_tilde (k ν)))‖⁻¹ + 1)).exists
    have hj_le : j ≤ k (ν + 1) := le_max_right _ _
    have hj_sp := Nat.find_spec (tendsto_atTop.mp hR_tend (‖ev (cnt (R_tilde (k ν)))‖⁻¹ + 1)).exists
    have hR_le : R_tilde j ≤ R_tilde (k (ν + 1)) := hR_mono.monotone hj_le
    linarith
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun ν ↦ match ν with
    | 0 => hN0_lt
    | ν + 1 => hN_succ_lt ν
  exact ⟨k, N, hk_mono, rfl, hN_mono, hR0.trans (hR_mono.monotone (Nat.zero_le _)),
    fun ν q ↦ hR_av (k ν) q, fun ν q ↦ (hcnt_iff (R_tilde (k ν)) q).symm⟩

private lemma tendsto_rpow_mul_exp_neg_rpow_zero {c α : ℝ} (hc : 0 < c) (hα : 0 < α) (M : ℝ) :
    Tendsto (fun u : ℝ ↦ u ^ M * Real.exp (-c * u ^ α)) atTop (𝓝 0) := by
  let N : ℕ := Nat.ceil (max M 0 / α)
  have hMN : M ≤ α * (N : ℝ) := by
    have hle : max M 0 / α ≤ (N : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ hα).mp hle
    exact (le_max_left M 0).trans (hmul.trans_eq (mul_comm _ _))
  have hy_tend : Tendsto (fun u : ℝ ↦ c * u ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).const_mul_atTop hc
  have hlim : Tendsto (fun u : ℝ ↦ c⁻¹ ^ N * ((c * u ^ α) ^ N * Real.exp (-(c * u ^ α))))
      atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp hy_tend).const_mul (c⁻¹ ^ N)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    exact mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans_le hu).le _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have huM : u ^ M ≤ (u ^ α) ^ N := by
      calc u ^ M ≤ u ^ (α * (N : ℝ)) := Real.rpow_le_rpow_of_exponent_le hu hMN
        _ = (u ^ α) ^ N := by rw [Real.rpow_mul hu0.le, Real.rpow_natCast]
    have hrew : c⁻¹ ^ N * ((c * u ^ α) ^ N * Real.exp (-(c * u ^ α))) =
        (u ^ α) ^ N * Real.exp (-c * u ^ α) := by
      calc c⁻¹ ^ N * ((c * u ^ α) ^ N * Real.exp (-(c * u ^ α)))
          = (c⁻¹ * c) ^ N * (u ^ α) ^ N * Real.exp (-c * u ^ α) := by rw [mul_pow, neg_mul]; ring
        _ = (u ^ α) ^ N * Real.exp (-c * u ^ α) := by
            rw [inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right huM (Real.exp_pos _).le

private lemma summable_hankelArc_of_tendsto_annularGamma {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {B : H →L[ℂ] H} {α θ ε t : ℝ} (hα : 0 < α) (hθ0 : 0 ≤ θ)
    (hε0 : 0 < ε) (hθε : θ + ε < Real.pi / 2) (hθα : θ + ε < Real.pi / (2 * α)) (ht : 0 < t)
    (f : H) {R_tilde γ_seq : ℕ → ℝ} (hR_tend : Tendsto R_tilde atTop atTop)
    (hR_lb : ∀ᶠ k : ℕ in atTop, (k + 1 : ℝ) ≤ (R_tilde k) ^ α)
    (hgamma : Tendsto γ_seq atTop (𝓝 0))
    (hres : ∀ᶠ k in atTop, ∀ z : ℂ, ‖z‖ = R_tilde k → ‖Ring.inverse (1 - z • B)‖ ≤
      ((⌊α⌋₊ : ℝ) + 1) * (1 + R_tilde k * ‖B‖) ^ ⌊α⌋₊ * Real.exp (γ_seq k * (R_tilde k) ^ α)) :
    Summable (fun k : ℕ ↦ ‖hankelArcIntegral (resolventKernel B α t f) (R_tilde k) (θ + ε)‖) := by
  let φ : ℝ := θ + ε
  have hφ_pos : 0 < φ := add_pos_of_nonneg_of_pos hθ0 hε0
  have hαφ_lt : α * φ < Real.pi / 2 := by
    have hlt := mul_lt_mul_of_pos_left hθα hα
    rwa [show α * (Real.pi / (2 * α)) = Real.pi / 2 by field_simp [hα.ne']] at hlt
  have hcos_pos : 0 < Real.cos (α * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, mul_pos hα hφ_pos], hαφ_lt⟩
  let c : ℝ := t * Real.cos (α * φ)
  have hc : 0 < c := mul_pos ht hcos_pos
  let C_fac : ℝ := 2 * φ * ‖B‖ * ‖f‖ * ((⌊α⌋₊ : ℝ) + 1) * (1 + ‖B‖) ^ ⌊α⌋₊
  have hC_nn : 0 ≤ C_fac := by positivity
  have hdecay : ∀ᶠ u : ℝ in atTop, u ^ (⌊α⌋₊ + 1 : ℝ) * Real.exp (-(c / 4) * u ^ α) < 1 :=
    (tendsto_rpow_mul_exp_neg_rpow_zero (by positivity : 0 < c / 4) hα (⌊α⌋₊ + 1 : ℝ)).eventually
      (gt_mem_nhds zero_lt_one)
  have hev : ∀ᶠ k : ℕ in atTop,
      ‖hankelArcIntegral (resolventKernel B α t f) (R_tilde k) φ‖ ≤
        C_fac * (Real.exp (-(c / 4))) ^ (k + 1) := by
    filter_upwards [hR_tend.eventually (eventually_ge_atTop (1 : ℝ)), hR_tend.eventually hdecay,
      hR_lb, hgamma.eventually (gt_mem_nhds (half_pos hc)), hres] with k hk1 hkd hklb hkg hres_k
    have hR0 : 0 < R_tilde k := zero_lt_one.trans_le hk1
    have harc := norm_hankelArcIntegral_le_of_resolvent_bound hα hθ0 hε0 hθε hθα ht hk1 hres_k f
    have hpow_eq : (R_tilde k) ^ (⌊α⌋₊ + 1) = (R_tilde k) ^ ((⌊α⌋₊ + 1 : ℕ) : ℝ) :=
      (Real.rpow_natCast (R_tilde k) (⌊α⌋₊ + 1)).symm
    have hexp_le : (R_tilde k) ^ (⌊α⌋₊ + 1) * Real.exp ((R_tilde k) ^ α * (γ_seq k - c)) ≤
        Real.exp (-(c / 4) * (R_tilde k) ^ α) := by
      have h1 : (R_tilde k) ^ α * (γ_seq k - c) ≤
          (-(c / 4) * (R_tilde k) ^ α) + (-(c / 4) * (R_tilde k) ^ α) := by
        have : γ_seq k - c ≤ -(c / 2) := by linarith
        have hmul := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hR0.le α)
        linarith
      calc (R_tilde k) ^ (⌊α⌋₊ + 1) * Real.exp ((R_tilde k) ^ α * (γ_seq k - c))
          ≤ (R_tilde k) ^ (⌊α⌋₊ + 1) *
              (Real.exp (-(c / 4) * (R_tilde k) ^ α) * Real.exp (-(c / 4) * (R_tilde k) ^ α)) := by
            rw [← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1)
              (pow_nonneg hR0.le _)
        _ = ((R_tilde k) ^ (⌊α⌋₊ + 1 : ℝ) * Real.exp (-(c / 4) * (R_tilde k) ^ α)) *
              Real.exp (-(c / 4) * (R_tilde k) ^ α) := by
            rw [← Real.rpow_natCast (R_tilde k) (⌊α⌋₊ + 1), Nat.cast_add, Nat.cast_one]; ring
        _ ≤ 1 * Real.exp (-(c / 4) * (R_tilde k) ^ α) :=
            mul_le_mul_of_nonneg_right (by simpa using hkd.le) (Real.exp_pos _).le
        _ = Real.exp (-(c / 4) * (R_tilde k) ^ α) := one_mul _
    have hexp_k : Real.exp (-(c / 4) * (R_tilde k) ^ α) ≤ (Real.exp (-(c / 4))) ^ (k + 1) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      push_cast; nlinarith [hklb, hc]
    calc ‖hankelArcIntegral (resolventKernel B α t f) (R_tilde k) φ‖
        ≤ C_fac * (R_tilde k) ^ (⌊α⌋₊ + 1) * Real.exp ((R_tilde k) ^ α * (γ_seq k - c)) := harc
      _ = C_fac * ((R_tilde k) ^ (⌊α⌋₊ + 1) * Real.exp ((R_tilde k) ^ α * (γ_seq k - c))) := by
          ring
      _ ≤ C_fac * (Real.exp (-(c / 4))) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (hexp_le.trans hexp_k) hC_nn
  have hgeom : Summable (fun k : ℕ ↦ C_fac * (Real.exp (-(c / 4))) ^ (k + 1)) := by
    have hlt : Real.exp (-(c / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h0 := (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left C_fac
    exact (summable_nat_add_iff (f := fun k : ℕ ↦ C_fac * (Real.exp (-(c / 4))) ^ k) 1).mpr h0
  exact Summable.of_norm_bounded_eventually hgeom (Nat.cofinite_eq_atTop ▸
    hev.mono fun k hk ↦ by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hk)

/-! ### 3. Theorem 2 (`\label{T2}`, lines 839--845) -/

/-- **Theorem 2 (`\label{T2}`, `main.tex` lines 839--845)**:
if $B$ is a compact sectorial operator ($\Theta(B) \subseteq \mathfrak{L}_0(\theta)$) with
$0 < \alpha$ non-integer, $\theta < \pi/(2\alpha)$, $B \in \mathfrak{S}^\star_\alpha$, and
$s_n(B) = o((n + 1)^{-1/\alpha})$, then the Abel–Lidskii statement `(S1)` holds for $B$. -/
theorem theorem2_abelLidskii {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L[ℂ] H} {θ α : ℝ} (hBc : IsCompactOperator B)
    (hB : IsSectorialCLM B θ) (hα : 0 < α) (hα_nonint : ∀ k : ℕ, α ≠ (k : ℝ))
    (hθα : θ < Real.pi / (2 * α)) (hBm : MemSchattenStar α B)
    (ho : (fun n : ℕ ↦ (B.singularValue n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n + 1 : ℝ) ^ (-1 / α))) :
    ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ, IsEigenvalueEnum B ev ∧ SatisfiesS1 B θ α ev N := by
  classical
  have hinf := infinite_spectrum_of_memSchattenStar_sectorial hB hα hθα hBm
  obtain ⟨ev, hEv, _⟩ := exists_isEigenvalueEnum_of_infinite_compact hBc hinf
  have hev_mem : ∀ q : ℕ, ev q ∈ spectrum ℂ B \ {0} :=
    fun q ↦ (isEigenvalueEnum_iff.mp hEv).2.1 ▸ Set.mem_range_self q
  have hB_pos : 0 < ‖B‖ :=
    (norm_pos_iff.mpr (hev_mem 0).2).trans_le (norm_le_of_mem_spectrum (hev_mem 0).1)
  let m : ℕ := ⌊α⌋₊
  let γ : ℝ := α / ((m : ℝ) + 1)
  let A : H →L[ℂ] H := B ^ (m + 1)
  have hm_lt_α : (m : ℝ) < α := lt_of_le_of_ne (Nat.floor_le hα.le) (Ne.symm (hα_nonint m))
  have hα_lt_m1 : α < (m : ℝ) + 1 := Nat.lt_floor_add_one α
  have hm_lt_γ : ((0 : ℕ) : ℝ) < γ := by simpa using div_pos hα (by positivity : (0 : ℝ) < m + 1)
  have hγ_lt_m1 : γ < ((0 : ℕ) : ℝ) + 1 := by
    simpa using (div_lt_one (by positivity : (0 : ℝ) < m + 1)).mpr hα_lt_m1
  have hAc : IsCompactOperator A := by
    let ε₀ : ℝ := ((m : ℝ) + 1 - α) / 2
    exact (ContinuousLinearMap.memSchatten_pow_of_memSchatten
      (hBm.memSchatten_add (half_pos (sub_pos.mpr hα_lt_m1))) m).isCompactOperator
  have hA_sv_tend : Tendsto (fun i : ℕ ↦ (A.singularValue i : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hAc.tendsto_singularValue
  obtain ⟨t₀, ht₀, hzero⟩ := exists_pos_seqCountingFun_eq_zero hA_sv_tend
  rw [seqCountingFun_singularValue_eq A] at hzero
  have hA_mono : Monotone (countingFun A) := countingFun_mono hAc
  have hcount := countingFun_pow_div_rpow_tendsto_zero hBc hα m ho
  let R₀ : ℝ := max 2 (2 * ‖B‖⁻¹)
  have hR₀_pos : 0 < R₀ := by positivity
  let σ : ℝ := 2 * Real.exp 1 / (1 - (1 / 2 : ℝ)) ^ (m + 1)
  have hstep : ∀ k : ℕ, ∃ R_tilde ∈ Set.Ioo ((1 - (1 / 2 : ℝ)) * ((2 : ℝ) ^ (k + 1) * R₀))
      ((2 : ℝ) ^ (k + 1) * R₀),
      ∀ z : ℂ, ‖z‖ = R_tilde →
        IsUnit (1 - z • B) ∧
        ‖Ring.inverse (1 - z • B)‖ ≤
          ((m : ℝ) + 1) * (1 + R_tilde * ‖B‖) ^ m *
            Real.exp (annularGamma B α (1 / 2) σ R_tilde * R_tilde ^ α) := fun k ↦
    exists_annular_resolvent_bound hBm hα hα_nonint hcount (by positivity)
      (by norm_num) (by norm_num) le_rfl
  let R_tilde : ℕ → ℝ := fun k ↦ (hstep k).choose
  have hR_mem : ∀ k : ℕ, R_tilde k ∈
      Set.Ioo ((2 : ℝ) ^ k * R₀) ((2 : ℝ) ^ (k + 1) * R₀) := fun k ↦ by
    have hs := (hstep k).choose_spec.1
    refine ⟨?_, hs.2⟩
    rw [← show (1 - (1 / 2 : ℝ)) * ((2 : ℝ) ^ (k + 1) * R₀) = (2 : ℝ) ^ k * R₀ by
      rw [pow_succ]; ring]
    exact hs.1
  have hR_mono : StrictMono R_tilde := strictMono_nat_of_lt_succ fun k ↦
    (hR_mem k).2.trans (hR_mem (k + 1)).1
  have hR_lb0 : ‖B‖⁻¹ ≤ R_tilde 0 := by
    have h1 := (hR_mem 0).1
    have h2 : ‖B‖⁻¹ ≤ R₀ := by
      dsimp [R₀]; linarith [le_max_right (2 : ℝ) (2 * ‖B‖⁻¹), inv_pos.mpr hB_pos]
    linarith [show (2 : ℝ) ^ 0 * R₀ = R₀ by simp]
  have hR_tend : Tendsto R_tilde atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hR_mem k).1.le)
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hR₀_pos)
  have hR_av : ∀ k q : ℕ, ‖ev q‖⁻¹ ≠ R_tilde k := fun k q heq ↦ by
    have hz_ne0 : (ev q)⁻¹ ≠ 0 := inv_ne_zero (hev_mem q).2
    have hunit := ((hstep k).choose_spec.2 (ev q)⁻¹ (by rw [norm_inv, heq])).1
    have hmul : (ev q) • (1 - (ev q)⁻¹ • B) = (ev q) • (1 : H →L[ℂ] H) - B := by
      ext x; simp [smul_sub, smul_smul, mul_inv_cancel₀ (hev_mem q).2]
    exact (spectrum.mem_iff.mp (hev_mem q).1) <| by
      rw [Algebra.algebraMap_eq_smul_one, ← hmul]
      exact (isUnit_smul_iff (Units.mk0 (ev q) (hev_mem q).2) _).mpr hunit
  obtain ⟨k_sub, N, hk_mono, hN0, hN_mono, hRk0, hRk_av, hRk_mem⟩ :=
    exists_bracket_subseq hBc hEv hR_mono hR_tend hR_lb0 hR_av
  have hgamma_tend : Tendsto (fun k : ℕ ↦ annularGamma B α (1 / 2) σ (R_tilde k)) atTop (𝓝 0) := by
    have hbeta := tendsto_betaIntegral_zero ht₀ hA_mono hzero hm_lt_γ hγ_lt_m1 hcount
    have hpow_t : Tendsto (fun k : ℕ ↦ (R_tilde k) ^ (m + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero m)).comp hR_tend
    have h1 := hbeta.comp hpow_t
    have h2 := hbeta.comp (hpow_t.const_mul_atTop (by positivity : 0 < σ))
    have hsum := h1.add ((h2.const_mul (2 + 2 * Real.log (8 * Real.exp 1 / (1 / 2 : ℝ)))).mul_const
      (σ ^ γ))
    simpa [annularGamma_def, m, γ, A, zero_add] using hsum
  have hR_k_lb : ∀ᶠ k : ℕ in atTop, (k + 1 : ℝ) ≤ (R_tilde k) ^ α := by
    let c₂ : ℝ := Real.log ((2 : ℝ) ^ α)
    have hc₂ : 0 < c₂ := Real.log_pos (Real.one_lt_rpow one_lt_two hα)
    have ht_zero : Tendsto (fun k : ℕ ↦
        ((k + 1 : ℝ) ^ (1 : ℝ)) * Real.exp (-c₂ * (k + 1 : ℝ) ^ (1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_rpow_zero hc₂ zero_lt_one 1).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_ev := ht_zero.eventually (gt_mem_nhds (mul_pos (Real.exp_pos (-c₂))
      (Real.rpow_pos_of_pos hR₀_pos α)))
    refine ht_ev.mono fun k hk ↦ ?_
    simp only [Real.rpow_one] at hk
    have hexp_eq : Real.exp (-c₂ * (k + 1 : ℝ)) = Real.exp (-c₂) * (((2 : ℝ) ^ α) ^ k)⁻¹ := by
      rw [mul_add, mul_one, Real.exp_add, show -c₂ * (k : ℝ) = (k : ℝ) * (-c₂) by ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_pow]
      ring
    rw [hexp_eq, ← mul_assoc] at hk
    have hmul : (k + 1 : ℝ) * (((2 : ℝ) ^ α) ^ k)⁻¹ ≤ R₀ ^ α := by
      linarith [mul_le_mul_of_nonneg_left hk.le (Real.exp_pos c₂).le,
        show Real.exp c₂ * (Real.exp (-c₂) * ((k + 1 : ℝ) * (((2 : ℝ) ^ α) ^ k)⁻¹)) =
          (k + 1 : ℝ) * (((2 : ℝ) ^ α) ^ k)⁻¹ by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul],
        show Real.exp c₂ * (Real.exp (-c₂) * R₀ ^ α) = R₀ ^ α by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]]
    have hk_le : (k + 1 : ℝ) ≤ ((2 : ℝ) ^ k * R₀) ^ α := by
      have hpow : ((2 : ℝ) ^ k * R₀) ^ α = ((2 : ℝ) ^ α) ^ k * R₀ ^ α := by
        rw [Real.mul_rpow (by positivity) hR₀_pos.le, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) α, Real.rpow_mul zero_le_two,
          Real.rpow_natCast]
      rw [hpow]
      have h1 := mul_le_mul_of_nonneg_left hmul
        (pow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ α) k)
      rwa [mul_comm (k + 1 : ℝ), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h1
    exact hk_le.trans (Real.rpow_le_rpow (by positivity) (hR_mem k).1.le hα.le)
  refine ⟨ev, N, hEv, satisfiesS1_of_ring_bounds hBc hB hα hEv hN0 hN_mono
    (hR_mono.comp hk_mono) hRk0 hRk_av hRk_mem fun ε t hε0 hθε hθα ht f ↦ ?_⟩
  have hsum_all := summable_hankelArc_of_tendsto_annularGamma hα (isSectorialCLM_iff.mp hB).1
    hε0 hθε hθα ht f hR_tend hR_k_lb hgamma_tend (Eventually.of_forall fun k z hz ↦
      ((hstep k).choose_spec.2 z hz).2)
  exact hsum_all.comp_injective hk_mono.injective

/-! ### 4. Theorem 3 (`\label{T3}`, lines 865--1091) and `0 < α < 1` corollary -/

/-- **Theorem 3 (`\label{T3}`, `main.tex` lines 865--879 and 1033)**:
if $B$ is a compact sectorial operator ($\Theta(B) \subseteq \mathfrak{L}_0(\theta)$) with
$0 < \alpha$ non-integer, $\theta < \pi/(2\alpha)$, $B \in \mathfrak{S}^\star_\alpha$, and
$(\ln^{1+1/\alpha} x)'_{s_m(B)^{-1}} = o((m + 1)^{-1/\alpha})$, then the Abel–Lidskii statement
`(S1)` holds with eigenvalue enumeration `ev` and bracket indices `N` satisfying both the
inter-block power gap (line 872) and the intra-block clustering bound (line 1033). -/
theorem theorem3_abelLidskii_with_gaps {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L[ℂ] H} {θ α : ℝ} (hBc : IsCompactOperator B)
    (hB : IsSectorialCLM B θ) (hα : 0 < α) (hα_nonint : ∀ k : ℕ, α ≠ (k : ℝ))
    (hθα : θ < Real.pi / (2 * α)) (hBm : MemSchattenStar α B)
    (ho : (fun m : ℕ ↦ logPowDeriv (1 / α) (B.singularValue m : ℝ)⁻¹) =o[atTop]
      (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / α))) :
    ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
      IsEigenvalueEnum B ev ∧ SatisfiesS1 B θ α ev N ∧
      (∀ ν : ℕ, K * ‖ev (N (ν + 1) - 1)‖ ^ (α - 1) ≤
        ‖ev (N (ν + 1))‖⁻¹ - ‖ev (N (ν + 1) - 1)‖⁻¹) ∧
      (∀ ν q : ℕ, N ν < q → q < N (ν + 1) →
        ‖ev q‖⁻¹ - ‖ev (q - 1)‖⁻¹ ≤ K * ‖ev (q - 1)‖ ^ (α - 1)) := by
  classical
  have hinf := infinite_spectrum_of_memSchattenStar_sectorial hB hα hθα hBm
  obtain ⟨ev, hEv, hev_tend⟩ := exists_isEigenvalueEnum_of_infinite_compact hBc hinf
  obtain ⟨hEv_inj, hEv_range, hEv_anti⟩ := isEigenvalueEnum_iff.mp hEv
  have hev_mem : ∀ q : ℕ, ev q ∈ spectrum ℂ B \ {0} := fun q ↦ hEv_range ▸ Set.mem_range_self q
  have hB_pos : 0 < ‖B‖ :=
    (norm_pos_iff.mpr (hev_mem 0).2).trans_le (norm_le_of_mem_spectrum (hev_mem 0).1)
  have heig : ∀ q : ℕ, ∃ v : H, v ≠ 0 ∧ B v = ev q • v := fun q ↦
    B.exists_eigenvector_of_essentialSpectralRadius_lt (hev_mem q).1 <| by
      rw [B.essentialSpectralRadiusReal_of_isCompactOperator hBc]
      exact norm_pos_iff.mpr (hev_mem q).2
  have hsv_o := singularValue_isLittleO_of_logPowDeriv hBc hα ho
  have hsv_o' : (fun n : ℕ ↦ (B.singularValue n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 / α)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsv_o
  have hev_o := B.isLittleO_eigenvalue_of_isLittleO_singularValue hα hsv_o' ev hEv_inj hEv_anti heig
  let μ : ℕ → ℝ := fun q ↦ ‖ev q‖⁻¹
  have hμ_pos : ∀ q : ℕ, 0 < μ q := fun q ↦ inv_pos.mpr (norm_pos_iff.mpr (hev_mem q).2)
  have hμ_lb0 : ‖B‖⁻¹ ≤ μ 0 :=
    inv_anti₀ (norm_pos_iff.mpr (hev_mem 0).2) (norm_le_of_mem_spectrum (hev_mem 0).1)
  have hμ_mono : Monotone μ := fun i j hij ↦
    inv_anti₀ (norm_pos_iff.mpr (hev_mem j).2) (hEv_anti hij)
  have hμ_not : ¬ Tendsto (fun q : ℕ ↦ μ q / (q + 1 : ℝ) ^ (1 / α)) atTop (𝓝 0) := by
    intro hlim
    obtain ⟨Q₁, hQ₁⟩ := ((Asymptotics.isLittleO_iff.mp hev_o) one_half_pos).exists_forall_of_atTop
    obtain ⟨Q₂, hQ₂⟩ := (hlim.eventually (gt_mem_nhds one_half_pos)).exists_forall_of_atTop
    let q := max Q₁ Q₂
    have hq_pos : (0 : ℝ) < (q + 1 : ℝ) := by positivity
    have h1 := hQ₁ q (le_max_left _ _)
    push_cast at h1
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)]
      at h1
    have h1' : ‖ev q‖ * (q + 1 : ℝ) ^ (1 / α) ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq_pos.le (1 / α))
      rwa [mul_assoc, ← Real.rpow_add hq_pos, neg_div, neg_add_cancel, Real.rpow_zero, mul_one]
        at hmul
    have h2 : μ q / (q + 1 : ℝ) ^ (1 / α) < 1 / 2 := hQ₂ q (le_max_right _ _)
    have h2' : μ q < (1 / 2) * (q + 1 : ℝ) ^ (1 / α) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hq_pos _)).mp h2
    have hprod : 1 = ‖ev q‖ * μ q := (mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hev_mem q).2)).symm
    have hlt : ‖ev q‖ * μ q < ‖ev q‖ * ((1 / 2) * (q + 1 : ℝ) ^ (1 / α)) :=
      mul_lt_mul_of_pos_left h2' (norm_pos_iff.mpr (hev_mem q).2)
    linarith
  obtain ⟨K, hK, hfreq⟩ :=
    exists_frequently_power_gap (one_div_pos.mpr hα) (hμ_pos 0) hμ_mono hμ_not
  have hfreq' : ∃ᶠ q in atTop, K * (μ q) ^ (1 - α) ≤ μ (q + 1) - μ q := by
    simpa only [show ((1 / α) - 1) / (1 / α) = 1 - α by field_simp [hα.ne']] using hfreq
  let G : Set ℕ := {q : ℕ | K * (μ q) ^ (1 - α) ≤ μ (q + 1) - μ q}
  have hG_inf : G.Infinite := Set.infinite_iff_exists_gt.mpr fun a ↦
    let ⟨b, hle, hb⟩ := (Filter.frequently_atTop.mp hfreq') (a + 1)
    ⟨b, hb, by omega⟩
  let q_seq : ℕ → ℕ := Nat.nth (· ∈ G)
  have hq_strict : StrictMono q_seq := Nat.nth_strictMono hG_inf
  have hq_mem : ∀ ν : ℕ, q_seq ν ∈ G := Nat.nth_mem_of_infinite hG_inf
  have hq_range : Set.range q_seq = G := Nat.range_nth_of_infinite hG_inf
  let N : ℕ → ℕ := fun ν ↦ match ν with | 0 => 0 | ν + 1 => q_seq ν + 1
  have hN0 : N 0 = 0 := rfl
  have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun ν ↦ match ν with
    | 0 => Nat.succ_pos _
    | ν + 1 => Nat.succ_lt_succ (hq_strict (Nat.lt_succ_self ν))
  let m : ℕ := ⌊α⌋₊
  let γ : ℝ := α / ((m : ℝ) + 1)
  let A : H →L[ℂ] H := B ^ (m + 1)
  have hm_lt_α : (m : ℝ) < α := lt_of_le_of_ne (Nat.floor_le hα.le) (Ne.symm (hα_nonint m))
  have hα_lt_m1 : α < (m : ℝ) + 1 := Nat.lt_floor_add_one α
  have hm_lt_γ : ((0 : ℕ) : ℝ) < γ := by simpa using div_pos hα (by positivity : (0 : ℝ) < m + 1)
  have hγ_lt_m1 : γ < ((0 : ℕ) : ℝ) + 1 := by
    simpa using (div_lt_one (by positivity : (0 : ℝ) < m + 1)).mpr hα_lt_m1
  have hAc : IsCompactOperator A :=
    (ContinuousLinearMap.memSchatten_pow_of_memSchatten
      (hBm.memSchatten_add (half_pos (sub_pos.mpr hα_lt_m1))) m).isCompactOperator
  have hA_sv_tend : Tendsto (fun i : ℕ ↦ (A.singularValue i : ℝ)) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp hAc.tendsto_singularValue
  obtain ⟨t₀, ht₀, hzero⟩ := exists_pos_seqCountingFun_eq_zero hA_sv_tend
  rw [seqCountingFun_singularValue_eq A] at hzero
  have hA_mono : Monotone (countingFun A) := countingFun_mono hAc
  have hcount := countingFun_pow_div_rpow_tendsto_zero hBc hα m hsv_o
  have hlog_count := log_mul_countingFun_pow_div_rpow_tendsto_zero hBc hα m ho
  let R_seq : ℕ → ℝ := fun ν ↦ μ (q_seq ν) + K * (μ (q_seq ν)) ^ (1 - α)
  let δ_seq : ℕ → ℝ := fun ν ↦ K * (μ (q_seq ν)) ^ (1 - α) / R_seq ν
  have hR_pos : ∀ ν : ℕ, 0 < R_seq ν := fun ν ↦ by
    have := hμ_pos (q_seq ν); dsimp only [R_seq]; positivity
  have hδ0 : ∀ ν : ℕ, 0 < δ_seq ν := fun ν ↦ by
    have := hμ_pos (q_seq ν); have := hR_pos ν; dsimp only [δ_seq]; positivity
  have h1mδ_eq : ∀ ν : ℕ, (1 - δ_seq ν) * R_seq ν = μ (q_seq ν) := fun ν ↦ by
    have hne : μ (q_seq ν) + K * (μ (q_seq ν)) ^ (1 - α) ≠ 0 := (hR_pos ν).ne'
    dsimp only [δ_seq, R_seq]; field_simp [hne]; ring
  have hδ1 : ∀ ν : ℕ, δ_seq ν < 1 := fun ν ↦ by
    have hpos := hμ_pos (q_seq ν)
    dsimp only [δ_seq, R_seq]; rw [div_lt_one (hR_pos ν)]; linarith
  have hδ_le_0 : ∀ ν : ℕ, 1 - δ_seq 0 ≤ 1 - δ_seq ν := fun ν ↦ by
    have hμ0_pos := hμ_pos (q_seq 0)
    have hμν_pos := hμ_pos (q_seq ν)
    have hle : μ (q_seq 0) ≤ μ (q_seq ν) := hμ_mono (hq_strict.monotone (Nat.zero_le ν))
    have hpow_le : (μ (q_seq ν)) ^ (-α) ≤ (μ (q_seq 0)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hμ0_pos hle (neg_nonpos.mpr hα.le)
    have hratio (k : ℕ) : 1 - δ_seq k = (1 + K * (μ (q_seq k)) ^ (-α))⁻¹ := by
      have hk := hμ_pos (q_seq k)
      have hpow : (μ (q_seq k)) ^ (1 - α) = μ (q_seq k) * (μ (q_seq k)) ^ (-α) := by
        conv_lhs => rw [sub_eq_add_neg, Real.rpow_add hk, Real.rpow_one]
      have hR_eq : R_seq k = μ (q_seq k) * (1 + K * (μ (q_seq k)) ^ (-α)) := by
        dsimp only [R_seq]; rw [hpow]; ring
      have h1m : 1 - δ_seq k = μ (q_seq k) / R_seq k := by
        dsimp only [δ_seq]; rw [one_sub_div (hR_pos k).ne']; dsimp only [R_seq]; ring
      rw [h1m, hR_eq]; field_simp [hk.ne']
    rw [hratio 0, hratio ν]
    exact inv_anti₀ (by positivity) (by gcongr)
  let σ₀ : ℝ := 2 * Real.exp 1 / (1 - δ_seq 0) ^ (m + 1)
  have hσ₀_pos : 0 < σ₀ := div_pos (by positivity) (pow_pos (sub_pos.mpr (hδ1 0)) _)
  have hstep : ∀ ν : ℕ, ∃ R_tilde ∈ Set.Ioo ((1 - δ_seq ν) * R_seq ν) (R_seq ν),
      ∀ z : ℂ, ‖z‖ = R_tilde →
        IsUnit (1 - z • B) ∧
        ‖Ring.inverse (1 - z • B)‖ ≤
          ((m : ℝ) + 1) * (1 + R_tilde * ‖B‖) ^ m *
            Real.exp (annularGamma B α (δ_seq ν) σ₀ R_tilde * R_tilde ^ α) := fun ν ↦
    exists_annular_resolvent_bound hBm hα hα_nonint hcount (hR_pos ν) (hδ0 ν) (hδ1 ν)
      (div_le_div_of_nonneg_left (by positivity) (pow_pos (sub_pos.mpr (hδ1 0)) _)
        (pow_le_pow_left₀ (sub_nonneg.mpr (hδ1 0).le) (hδ_le_0 ν) _))
  let R_tilde : ℕ → ℝ := fun ν ↦ (hstep ν).choose
  have hR_Ioo : ∀ ν : ℕ, R_tilde ν ∈ Set.Ioo (μ (q_seq ν)) (R_seq ν) := fun ν ↦ by
    have h := (hstep ν).choose_spec.1
    refine ⟨?_, h.2⟩
    rw [← h1mδ_eq ν]; exact h.1
  have hR_le_succ : ∀ ν : ℕ, R_seq ν ≤ μ (q_seq ν + 1) := fun ν ↦ by
    have hmem := hq_mem ν
    change K * (μ (q_seq ν)) ^ (1 - α) ≤ μ (q_seq ν + 1) - μ (q_seq ν) at hmem
    dsimp only [R_seq]; linarith
  have hR_mono : StrictMono R_tilde := strictMono_nat_of_lt_succ fun ν ↦ by
    have h1 := (hR_Ioo ν).2
    have h2 := hR_le_succ ν
    have h3 : μ (q_seq ν + 1) ≤ μ (q_seq (ν + 1)) :=
      hμ_mono (Nat.succ_le_of_lt (hq_strict (Nat.lt_succ_self ν)))
    have h4 := (hR_Ioo (ν + 1)).1
    linarith
  have hR_lb0 : ‖B‖⁻¹ ≤ R_tilde 0 :=
    hμ_lb0.trans ((hμ_mono (Nat.zero_le _)).trans (hR_Ioo 0).1.le)
  have hR_av : ∀ ν q : ℕ, ‖ev q‖⁻¹ ≠ R_tilde ν := fun ν q heq ↦ by
    have hunit := ((hstep ν).choose_spec.2 (ev q)⁻¹ (by rw [norm_inv, heq])).1
    have hmul : (ev q) • (1 - (ev q)⁻¹ • B) = (ev q) • (1 : H →L[ℂ] H) - B := by
      ext x; simp [smul_sub, smul_smul, mul_inv_cancel₀ (hev_mem q).2]
    exact (spectrum.mem_iff.mp (hev_mem q).1) <| by
      rw [Algebra.algebraMap_eq_smul_one, ← hmul]
      exact (isUnit_smul_iff (Units.mk0 (ev q) (hev_mem q).2) _).mpr hunit
  have hR_mem : ∀ ν q : ℕ, ‖ev q‖⁻¹ < R_tilde ν ↔ q < N (ν + 1) := fun ν q ↦ by
    change μ q < R_tilde ν ↔ q < q_seq ν + 1
    constructor
    · intro hlt; by_contra hge; push Not at hge
      have h1 : μ (q_seq ν + 1) ≤ μ q := hμ_mono hge
      linarith [(hR_Ioo ν).2, hR_le_succ ν]
    · intro hlt; exact (hμ_mono (Nat.lt_succ_iff.mp hlt)).trans_lt (hR_Ioo ν).1
  have hev_pow_lb : ∀ᶠ q : ℕ in atTop, (q + 1 : ℝ) ≤ (μ q) ^ α := by
    obtain ⟨Q, hQ⟩ := ((Asymptotics.isLittleO_iff.mp hev_o) zero_lt_one).exists_forall_of_atTop
    refine eventually_atTop.mpr ⟨Q, fun q hq ↦ ?_⟩
    have hq_pos : (0 : ℝ) < (q + 1 : ℝ) := by positivity
    have h1 := hQ q hq
    push_cast at h1
    rw [one_mul, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hq_pos.le _)] at h1
    have h2 : (q + 1 : ℝ) ^ (1 / α) ≤ μ q := by
      rw [neg_div, Real.rpow_neg hq_pos.le] at h1
      exact (le_inv_comm₀ (Real.rpow_pos_of_pos hq_pos (1 / α))
        (norm_pos_iff.mpr (hev_mem q).2)).mpr h1
    have h3 := Real.rpow_le_rpow (by positivity) h2 hα.le
    rwa [← Real.rpow_mul hq_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h3
  have hR_k_lb : ∀ᶠ ν : ℕ in atTop, (ν + 1 : ℝ) ≤ (R_tilde ν) ^ α := by
    refine (eventually_atTop.mpr ⟨(eventually_atTop.mp hev_pow_lb).choose, fun ν hν ↦ ?_⟩)
    have hq_ge : (eventually_atTop.mp hev_pow_lb).choose ≤ q_seq ν :=
      hν.trans (hq_strict.id_le ν)
    have h1 := (eventually_atTop.mp hev_pow_lb).choose_spec (q_seq ν) hq_ge
    have hνq : (ν + 1 : ℝ) ≤ (q_seq ν + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hq_strict.id_le ν)
    exact (hνq.trans h1).trans (Real.rpow_le_rpow (hμ_pos _).le (hR_Ioo ν).1.le hα.le)
  have hR_tend : Tendsto R_tilde atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun ν : ℕ ↦ (ν + 1 : ℝ) ^ (1 / α)) ?_ ?_
    · refine hR_k_lb.mono fun ν hν ↦ ?_
      rw [← Real.rpow_le_rpow_iff (by positivity) ((hμ_pos _).trans (hR_Ioo ν).1).le hα]
      have hpos : (0 : ℝ) < (ν + 1 : ℝ) := by positivity
      rwa [← Real.rpow_mul hpos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    · exact (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hgamma : Tendsto (fun ν : ℕ ↦ annularGamma B α (δ_seq ν) σ₀ (R_tilde ν)) atTop (𝓝 0) := by
    let u : ℕ → ℝ := fun ν ↦ σ₀ * (R_tilde ν) ^ (m + 1)
    have hu_tend : Tendsto u atTop atTop :=
      ((tendsto_pow_atTop (Nat.succ_ne_zero m)).comp hR_tend).const_mul_atTop hσ₀_pos
    have hbeta1 : Tendsto (fun ν ↦ betaIntegral (countingFun A) 0 γ ((R_tilde ν) ^ (m + 1)))
        atTop (𝓝 0) :=
      (tendsto_betaIntegral_zero ht₀ hA_mono hzero hm_lt_γ hγ_lt_m1 hcount).comp
        ((tendsto_pow_atTop (Nat.succ_ne_zero m)).comp hR_tend)
    have hbeta2 : Tendsto (fun ν ↦ 5 * σ₀ ^ γ *
        (Real.log (u ν) * betaIntegral (countingFun A) 0 γ (u ν))) atTop (𝓝 0) := by
      simpa using ((tendsto_log_mul_betaIntegral_zero ht₀ hA_mono hzero hm_lt_γ hγ_lt_m1
        hlog_count).comp hu_tend).const_mul (5 * σ₀ ^ γ)
    let Cδ : ℝ := 8 * Real.exp 1 * (1 / (σ₀ * K) + 1)
    have hCδ : 0 < Cδ := by positivity
    refine squeeze_zero' ?_ ?_ (by simpa using hbeta1.add hbeta2)
    · refine (hR_tend.eventually (eventually_ge_atTop (1 : ℝ))).mono fun ν hR1 ↦ ?_
      have hR0 : 0 < R_tilde ν := zero_lt_one.trans_le hR1
      have h1 : 0 ≤ betaIntegral (countingFun A) 0 γ ((R_tilde ν) ^ (m + 1)) := by
        rw [betaIntegral_def]; exact mul_nonneg (Real.rpow_nonneg (pow_nonneg hR0.le _) _)
          (add_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
            div_nonneg (countingFun_nonneg _ t) (pow_nonneg ht.1.le _))
            (mul_nonneg (pow_nonneg hR0.le _) (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
              div_nonneg (countingFun_nonneg _ t) (pow_nonneg ((pow_pos hR0 _).trans ht).le _))))
      have h2 : 0 ≤ betaIntegral (countingFun A) 0 γ (u ν) := by
        have hu0 : 0 < u ν := mul_pos hσ₀_pos (pow_pos hR0 _)
        rw [betaIntegral_def]; exact mul_nonneg (Real.rpow_nonneg hu0.le _)
          (add_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
            div_nonneg (countingFun_nonneg _ t) (pow_nonneg ht.1.le _))
            (mul_nonneg hu0.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
              div_nonneg (countingFun_nonneg _ t) (pow_nonneg (hu0.trans ht).le _))))
      have h3 : 0 ≤ 2 + 2 * Real.log (8 * Real.exp 1 / δ_seq ν) := by
        have hgt : 1 ≤ 8 * Real.exp 1 / δ_seq ν := (one_le_div (hδ0 ν)).mpr <|
          (hδ1 ν).le.trans (by linarith [Real.one_le_exp zero_le_one])
        linarith [Real.log_nonneg hgt]
      rw [annularGamma_def]; dsimp only [m, γ, A, u]
      exact add_nonneg h1 (mul_nonneg (mul_nonneg h3 h2) (Real.rpow_nonneg hσ₀_pos.le _))
    · filter_upwards [hR_tend.eventually (eventually_ge_atTop (1 : ℝ)),
        hu_tend.eventually (eventually_ge_atTop (max Cδ (Real.exp 2)))] with ν hR1 hu_big
      have hR0 : 0 < R_tilde ν := zero_lt_one.trans_le hR1
      have hC_le_u : Cδ ≤ u ν := (le_max_left _ _).trans hu_big
      have he2_le_u : Real.exp 2 ≤ u ν := (le_max_right _ _).trans hu_big
      have hu1 : 1 ≤ u ν := (Real.one_le_exp (by norm_num)).trans he2_le_u
      have hu0 : 0 < u ν := zero_lt_one.trans_le hu1
      have hlog_u : 2 ≤ Real.log (u ν) := by
        rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) he2_le_u
      have hδ_ub : 8 * Real.exp 1 / δ_seq ν ≤ Cδ * u ν := by
        have hinv_δ : (δ_seq ν)⁻¹ = (μ (q_seq ν)) ^ α / K + 1 := by
          have hμk := hμ_pos (q_seq ν)
          have hpow : (μ (q_seq ν)) ^ (1 - α) = μ (q_seq ν) * (μ (q_seq ν)) ^ (-α) := by
            conv_lhs => rw [sub_eq_add_neg, Real.rpow_add hμk, Real.rpow_one]
          have h1 : (δ_seq ν)⁻¹ = (μ (q_seq ν) + K * (μ (q_seq ν)) ^ (1 - α)) /
              (K * (μ (q_seq ν)) ^ (1 - α)) := by
            dsimp only [δ_seq, R_seq]; rw [inv_div]
          rw [h1, hpow, add_div, div_self (by positivity),
            show μ (q_seq ν) / (K * (μ (q_seq ν) * (μ (q_seq ν)) ^ (-α))) =
              ((μ (q_seq ν)) ^ (-α))⁻¹ / K by field_simp [hK.ne', hμk.ne'],
            ← Real.rpow_neg hμk.le, neg_neg]
        have hμ_pow : (μ (q_seq ν)) ^ α ≤ (R_tilde ν) ^ (m + 1) :=
          (Real.rpow_le_rpow (hμ_pos _).le (hR_Ioo ν).1.le hα.le).trans <|
            (Real.rpow_le_rpow_of_exponent_le hR1 (by exact_mod_cast hα_lt_m1.le)).trans_eq
              (by exact_mod_cast Real.rpow_natCast (R_tilde ν) (m + 1))
        calc 8 * Real.exp 1 / δ_seq ν = 8 * Real.exp 1 * ((μ (q_seq ν)) ^ α / K + 1) := by
              rw [div_eq_mul_inv, hinv_δ]
          _ ≤ 8 * Real.exp 1 * (u ν / (σ₀ * K) + u ν) := by
              have hdiv : (μ (q_seq ν)) ^ α / K ≤ u ν / (σ₀ * K) := by
                have hrew : u ν / (σ₀ * K) = (R_tilde ν) ^ (m + 1) / K := by
                  dsimp only [u]; field_simp [hσ₀_pos.ne', hK.ne']
                rw [hrew]; exact div_le_div_of_nonneg_right hμ_pow hK.le
              gcongr
          _ = Cδ * u ν := by dsimp only [Cδ]; ring
      have hlog_bd : 2 + 2 * Real.log (8 * Real.exp 1 / δ_seq ν) ≤ 5 * Real.log (u ν) := by
        have h1 : Real.log (8 * Real.exp 1 / δ_seq ν) ≤ Real.log (Cδ * u ν) :=
          Real.log_le_log (div_pos (by positivity) (hδ0 ν)) hδ_ub
        rw [Real.log_mul hCδ.ne' hu0.ne'] at h1
        have h2 : Real.log Cδ ≤ Real.log (u ν) := Real.log_le_log hCδ hC_le_u
        linarith
      have hbeta_nn : 0 ≤ betaIntegral (countingFun A) 0 γ (u ν) := by
        rw [betaIntegral_def]; exact mul_nonneg (Real.rpow_nonneg hu0.le _)
          (add_nonneg (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
            div_nonneg (countingFun_nonneg _ t) (pow_nonneg ht.1.le _))
            (mul_nonneg hu0.le (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
              div_nonneg (countingFun_nonneg _ t) (pow_nonneg (hu0.trans ht).le _))))
      rw [annularGamma_def]; dsimp only [m, γ, A, u]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlog_bd hbeta_nn) (Real.rpow_nonneg hσ₀_pos.le γ)
      linarith
  have hS1 := satisfiesS1_of_ring_bounds hBc hB hα hEv hN0 hN_mono hR_mono hR_lb0 hR_av hR_mem
    fun ε t hε0 hθε hθα ht f ↦
      summable_hankelArc_of_tendsto_annularGamma hα (isSectorialCLM_iff.mp hB).1 hε0 hθε hθα ht f
        hR_tend hR_k_lb hgamma (Eventually.of_forall fun ν z hz ↦ ((hstep ν).choose_spec.2 z hz).2)
  refine ⟨ev, N, K, hK, hEv, hS1, fun ν ↦ ?_, fun ν q hq_gt hq_lt ↦ ?_⟩
  · have hmem := hq_mem ν
    change K * (μ (q_seq ν)) ^ (1 - α) ≤ ‖ev (q_seq ν + 1)‖⁻¹ - ‖ev (q_seq ν)‖⁻¹ at hmem
    have hpow : (μ (q_seq ν)) ^ (1 - α) = ‖ev (q_seq ν)‖ ^ (α - 1) := by
      dsimp only [μ]; rw [← Real.rpow_neg_one, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    have hsub : N (ν + 1) - 1 = q_seq ν := rfl
    have hN1 : N (ν + 1) = q_seq ν + 1 := rfl
    rw [hsub, hN1, ← hpow]; exact hmem
  · have hq_sub_lt : q - 1 < q := Nat.sub_lt (Nat.zero_lt_of_lt hq_gt) zero_lt_one
    have hq_ge : N ν ≤ q - 1 := Nat.le_sub_one_of_lt hq_gt
    have hnotG : q - 1 ∉ G := by
      intro hmem; rw [← hq_range] at hmem; obtain ⟨j, hj⟩ := hmem
      cases ν with
      | zero =>
        change q < q_seq 0 + 1 at hq_lt
        have hj0 : q_seq 0 ≤ q_seq j := hq_strict.monotone (Nat.zero_le j)
        omega
      | succ ν' =>
        change q_seq ν' + 1 ≤ q - 1 at hq_ge
        change q < q_seq (ν' + 1) + 1 at hq_lt
        have hj_gt : ν' < j := hq_strict.lt_iff_lt.mp (by omega)
        have hj_lt : j < ν' + 1 := hq_strict.lt_iff_lt.mp (by omega)
        omega
    have hlt : μ ((q - 1) + 1) - μ (q - 1) < K * (μ (q - 1)) ^ (1 - α) := not_le.mp hnotG
    rw [Nat.sub_add_cancel (Nat.one_le_of_lt hq_gt)] at hlt
    have hpow : (μ (q - 1)) ^ (1 - α) = ‖ev (q - 1)‖ ^ (α - 1) := by
      dsimp only [μ]; rw [← Real.rpow_neg_one, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; ring
    rw [← hpow]; exact hlt.le

/-- Literal line-876 corollary of `theorem3_abelLidskii_with_gaps` when $0 < \alpha < 1$:
monotonicity of $x \mapsto x^{\alpha - 1}$ gives the upper-index intra-block inequality
$\|\lambda_{N_\nu + k}\|^{-1} - \|\lambda_{N_\nu + k - 1}\|^{-1} \le
K \|\lambda_{N_\nu + k}\|^{\alpha - 1}$. -/
theorem theorem3_abelLidskii_with_gaps_of_lt_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {θ α : ℝ} (hBc : IsCompactOperator B)
    (hB : IsSectorialCLM B θ) (hα0 : 0 < α) (hα1 : α < 1)
    (hθα : θ < Real.pi / (2 * α)) (hBm : MemSchattenStar α B)
    (ho : (fun m : ℕ ↦ logPowDeriv (1 / α) (B.singularValue m : ℝ)⁻¹) =o[atTop]
      (fun m : ℕ ↦ (m + 1 : ℝ) ^ (-1 / α))) :
    ∃ ev : ℕ → ℂ, ∃ N : ℕ → ℕ, ∃ K : ℝ, 0 < K ∧
      IsEigenvalueEnum B ev ∧ SatisfiesS1 B θ α ev N ∧
      (∀ ν : ℕ, K * ‖ev (N (ν + 1) - 1)‖ ^ (α - 1) ≤
        ‖ev (N (ν + 1))‖⁻¹ - ‖ev (N (ν + 1) - 1)‖⁻¹) ∧
      (∀ ν q : ℕ, N ν < q → q < N (ν + 1) →
        ‖ev q‖⁻¹ - ‖ev (q - 1)‖⁻¹ ≤ K * ‖ev q‖ ^ (α - 1)) := by
  have hα_nonint : ∀ k : ℕ, α ≠ (k : ℝ) := fun k heq ↦ by
    rcases k with _ | k
    · simp only [Nat.cast_zero] at heq; linarith
    · have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
  obtain ⟨ev, N, K, hK, hEv, hS1, hgap, hintra⟩ :=
    theorem3_abelLidskii_with_gaps hBc hB hα0 hα_nonint hθα hBm ho
  obtain ⟨-, hEv_range, hEv_anti⟩ := isEigenvalueEnum_iff.mp hEv
  refine ⟨ev, N, K, hK, hEv, hS1, hgap, fun ν q hq_gt hq_lt ↦ ?_⟩
  have hq0 : 0 < ‖ev q‖ := norm_pos_iff.mpr (hEv_range ▸ Set.mem_range_self q).2
  have hmono : ‖ev q‖ ≤ ‖ev (q - 1)‖ := hEv_anti (Nat.sub_le q 1)
  have hpow : ‖ev (q - 1)‖ ^ (α - 1) ≤ ‖ev q‖ ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos hq0 hmono (by linarith)
  exact (hintra ν q hq_gt hq_lt).trans (mul_le_mul_of_nonneg_left hpow hK.le)

end

end Papers.arxiv_2303_11627
