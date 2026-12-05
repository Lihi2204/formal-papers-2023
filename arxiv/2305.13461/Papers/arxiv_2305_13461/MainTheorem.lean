module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Lelis, Diego Marques, Carlos Gustavo
   Moreira, Pavel Trojovský, "A Note On Transcendental Analytic Functions With Rational
   Coefficients Mapping $\mathbb{Q}$ Into Itself", arXiv:2305.13461,
   https://arxiv.org/abs/2305.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13461.Defs
public import Papers.arxiv_2305_13461.PadeApprox

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Main Transcendence Obstruction Theorems for `arXiv:2305.13461`

Main analytic-Diophantine Padé obstruction theorems and corollaries for the formalization of
Jean Lelis, Diego Marques, Carlos Gustavo Moreira, and Pavel Trojovský, "A Note On Transcendental
Analytic Functions With Rational Coefficients Mapping $\mathbb{Q}$ Into Itself"
(`arXiv:2305.13461`), proved under standard Lean axioms.

## Main declarations

* `analyticAt_sub_poly_bound`: Local remainder bound $\|g(z) - F(z)\| \le C \|z\|^{t+1}$ around
  $0$ for an analytic function matching a rational polynomial $F$ of degree at most $t$ to order
  $t$.
* `not_transcendental_taylorSeries_of_rat_den_bound`,
  `not_transcendental_taylorSeries_of_isBigO_ratDen`, `not_transcendentalOn_of_isBigO_ratDen`:
  Local and connected-domain transcendence obstructions for functions analytic at $0$ with
  rational initial Taylor coefficients up to degree $t$, mapping $\mathbb{Q} \cap \Omega$ into
  $\mathbb{Q}$, and satisfying $\mathrm{den}(f(p/q)) = O(q^{t/2})$.
* `not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen`,
  `not_transcendental_taylorSeries_entire_of_rat_coeffs_of_isBigO`,
  `not_rationalDenGrowthQuestion_with_rat_coeffs`,
  `rationalDenGrowthQuestion_implies_exists_irrational_taylorCoeff`:
  Entire-function specializations showing no transcendental entire function with rational Taylor
  coefficients maps $\mathbb{Q}$ into $\mathbb{Q}$ with $\mathrm{den}(f(p/q)) = O(q^t)$ for any
  integer $t > 0$.
* `inv_one_sub_two_mul_witness`: Non-vacuity and sharpness witness $f(z) = (1 - 2z)^{-1}$ on
  $B(0, 1/2)$, satisfying every hypothesis except transcendence.

## Source correspondence

* Main theorem: `not_transcendental_taylorSeries_of_rat_den_bound`,
  `not_transcendental_taylorSeries_of_isBigO_ratDen`, and `not_transcendentalOn_of_isBigO_ratDen`,
  proved uniformly for all integers $t \ge 1$ (both even and odd).
* Corollary: `not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen`,
  `not_transcendental_taylorSeries_entire_of_rat_coeffs_of_isBigO`,
  `not_rationalDenGrowthQuestion_with_rat_coeffs`, and
  `rationalDenGrowthQuestion_implies_exists_irrational_taylorCoeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_13461

open Filter Asymptotics
open scoped Topology

private lemma ratCast_poly_coeff (F : Polynomial ℚ) (k : ℕ) :
    (F.map (algebraMap ℚ ℂ)).coeff k = ((F.coeff k : ℚ) : ℂ) := by
  rw [Polynomial.coeff_map, eq_ratCast]

private lemma algebraMap_poly_powerSeries (P : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) (PowerSeries ℂ) P = (P : PowerSeries ℂ) := by
  rw [PowerSeries.algebraMap_apply']
  exact congrArg (fun φ : PowerSeries ℂ → PowerSeries ℂ ↦ φ P) PowerSeries.map_id

private lemma polynomial_eval_bound_ball_one (P : Polynomial ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖P.eval z‖ ≤ C := by
  refine ⟨1 + ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖,
    by positivity, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz.le
  rw [Polynomial.eval_eq_sum_range]
  calc ‖∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * ‖z‖ ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * 1 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz1) (norm_nonneg _)
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ := by simp
    _ ≤ 1 + ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ := by linarith

private lemma one_div_natCast_den {M : ℕ} (hM : 0 < M) : ((1 : ℚ) / M).den = M := by
  let q : ℚ := (1 : ℚ) / M
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hmul_q : q * (M : ℚ) = 1 := by
    dsimp [q]
    rw [one_div, inv_mul_cancel₀ hM_ne]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul_z : q.num * (M : ℤ) = (q.den : ℤ) := by
    have hq : ((q.num : ℚ) / (q.den : ℚ)) * (M : ℚ) = 1 := by
      rwa [Rat.num_div_den]
    have hq2 : (q.num : ℚ) * (M : ℚ) = (q.den : ℚ) := by
      field_simp [hden_ne] at hq
      exact hq
    exact_mod_cast hq2
  have hnat : q.num.natAbs * M = q.den := by
    have h := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul] using h
  have hdvd : q.num.natAbs ∣ q.den := ⟨M, hnat.symm⟩
  have hnum1 : q.num.natAbs = 1 := Nat.eq_one_of_dvd_coprimes q.reduced dvd_rfl hdvd
  rw [hnum1, one_mul] at hnat
  exact hnat.symm

/-- Local Taylor remainder bound around `0`: if `g` is analytic at `0` and its formal Taylor
coefficients up to degree `t` agree with those of a rational polynomial `F` of degree at most `t`,
then `‖g z - F(z)‖ ≤ C * ‖z‖ ^ (t + 1)` on some open ball centered at `0`. -/
theorem analyticAt_sub_poly_bound {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (t : ℕ) (F : Polynomial ℚ) (hF_deg : F.natDegree ≤ t)
    (hF_coeff : ∀ k ≤ t, PowerSeries.coeff k (TauCeti.taylorSeries g 0) = (F.coeff k : ℂ)) :
    ∃ C : ℝ, ∃ r : ℝ, 0 < C ∧ 0 < r ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r,
        ‖g z - (F.map (algebraMap ℚ ℂ)).eval z‖ ≤ C * ‖z‖ ^ (t + 1) := by
  let Fℂ : Polynomial ℂ := F.map (algebraMap ℚ ℂ)
  obtain ⟨p, hp⟩ := hg
  have hFℂ_deg : Fℂ.natDegree < t + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hF_deg)
  have hpart_eq : ∀ z : ℂ, p.partialSum (t + 1) z = Fℂ.eval z := by
    intro z
    rw [FormalMultilinearSeries.partialSum, Polynomial.eval_eq_sum_range' hFℂ_deg]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hp_k : p.coeff k = Fℂ.coeff k := by
      rw [← hp.coeff_taylorSeries k, hF_coeff k hk_le, ratCast_poly_coeff]
    have hsmul : (fun _ : Fin k ↦ z) = fun _ : Fin k ↦ z • (1 : ℂ) := by
      ext i; simp
    rw [hsmul, (p k).map_smul_univ (fun _ ↦ z) (fun _ ↦ (1 : ℂ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    change z ^ k * p.coeff k = Fℂ.coeff k * z ^ k
    rw [hp_k, mul_comm]
  obtain ⟨R, hR_an, -, -, hrem⟩ := HasFPowerSeriesAt.exists_analyticAt_sub_partialSum_eq hp (t + 1)
  have hR_eval_cont : ContinuousAt (fun z ↦ R z (fun _ ↦ (1 : ℂ))) 0 :=
    ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (t + 1) ↦ ℂ) ℂ
      (fun _ ↦ (1 : ℂ))).continuous.continuousAt).comp hR_an.continuousAt
  let C : ℝ := ‖R 0 (fun _ ↦ (1 : ℂ))‖ + 1
  have hC_pos : 0 < C := by positivity
  have hbd_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ‖R z (fun _ ↦ (1 : ℂ))‖ ≤ C := by
    have hlt : ∀ᶠ z in 𝓝 (0 : ℂ),
        ‖R z (fun _ ↦ (1 : ℂ)) - R 0 (fun _ ↦ (1 : ℂ))‖ < 1 :=
      (hR_eval_cont.eventually (Metric.ball_mem_nhds _ one_pos)).mono fun z hz ↦ by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
    filter_upwards [hlt] with z hz
    have htri := norm_sub_norm_le (R z (fun _ ↦ (1 : ℂ))) (R 0 (fun _ ↦ (1 : ℂ)))
    linarith
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ),
      g z - Fℂ.eval z = R z (fun _ ↦ z) ∧ ‖R z (fun _ ↦ (1 : ℂ))‖ ≤ C := by
    filter_upwards [hrem, hbd_ev] with z hz1 hz2
    refine ⟨?_, hz2⟩
    simpa [sub_zero, hpart_eq z] using hz1
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨C, r, hC_pos, hr_pos, fun z hz ↦ ?_⟩
  obtain ⟨hz_eq, hz_bd⟩ := hr hz
  have hz_factor : R z (fun _ ↦ z) = z ^ (t + 1) * R z (fun _ ↦ (1 : ℂ)) := by
    have hsmul : (fun _ : Fin (t + 1) ↦ z) = fun _ : Fin (t + 1) ↦ z • (1 : ℂ) := by
      ext i; simp
    rw [hsmul, (R z).map_smul_univ (fun _ ↦ z) (fun _ ↦ (1 : ℂ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  change ‖g z - Fℂ.eval z‖ ≤ C * ‖z‖ ^ (t + 1)
  rw [hz_eq, hz_factor, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hz_bd (pow_nonneg (norm_nonneg z) (t + 1))

/-- Explicit denominator-bound formulation of the main transcendence obstruction: no function `f`
analytic on a neighborhood `Ω` of `0` with transcendental formal Taylor series at `0` can have
rational Taylor coefficients up to degree `t ≥ 1`, map `ℚ ∩ Ω` into `ℚ`, and satisfy
`den(f(r)) ≤ C * r.den ^ (t / 2)` for all `r ∈ ℚ ∩ Ω` with `r.den ≥ Q₀`. -/
theorem not_transcendental_taylorSeries_of_rat_den_bound {t : ℕ} (ht : 0 < t)
    {Ω : Set ℂ} (hΩ : Ω ∈ 𝓝 (0 : ℂ)) {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f Ω)
    (hf_tr : Transcendental (Polynomial ℂ) (TauCeti.taylorSeries f 0))
    (hf_coeff : ∀ k ≤ t,
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_rat : ∀ r : ℚ, (r : ℂ) ∈ Ω → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : ∃ C : ℝ, ∃ Q₀ : ℕ, 0 < C ∧
      ∀ r : ℚ, (r : ℂ) ∈ Ω → Q₀ ≤ r.den →
        (ratDenℂ (f (r : ℂ)) : ℝ) ≤ C * (r.den : ℝ) ^ ((t : ℝ) / 2)) :
    False := by
  classical
  have h0_mem : (0 : ℂ) ∈ Ω := mem_of_mem_nhds hΩ
  have hf0_an : AnalyticAt ℂ f 0 := hf_an 0 h0_mem
  let a₀ : ℚ := (hf_coeff 0 (Nat.zero_le t)).choose
  have ha₀_eq : (a₀ : ℂ) = f 0 := by
    dsimp [a₀]
    simpa [TauCeti.coeff_taylorSeries] using (hf_coeff 0 (Nat.zero_le t)).choose_spec
  let g : ℂ → ℂ := fun z ↦ f z - (a₀ : ℂ)
  have hg_an : AnalyticOnNhd ℂ g Ω := fun z hz ↦ (hf_an z hz).sub analyticAt_const
  have hg0_an : AnalyticAt ℂ g 0 := hg_an 0 h0_mem
  let a : ℕ → ℚ := fun k ↦ if k = 0 then 0 else if hk : k ≤ t then (hf_coeff k hk).choose else 0
  have ha0 : a 0 = 0 := by simp [a]
  have hts_g : TauCeti.taylorSeries g 0 =
      TauCeti.taylorSeries f 0 - PowerSeries.C (a₀ : ℂ) := by
    have hg_sub : g = f - fun _ ↦ (a₀ : ℂ) := rfl
    rw [hg_sub, TauCeti.taylorSeries_sub hf0_an analyticAt_const, TauCeti.taylorSeries_const]
  have hg_coeff : ∀ k ≤ t, PowerSeries.coeff k (TauCeti.taylorSeries g 0) = (a k : ℂ) := by
    intro k hk
    rw [hts_g, map_sub]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [a, PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries,
        ha₀_eq]
    · simp only [a, hk0, ↓reduceIte, hk, ↓reduceDIte]
      rw [PowerSeries.coeff_C, ite_eq_right hk0, sub_zero]
      exact ((hf_coeff k hk).choose_spec).symm
  obtain ⟨C, Q₀, hC_pos, hC_den⟩ := hf_den
  have hg_rat_den : ∀ r : ℚ, (r : ℂ) ∈ Ω →
      ∃ y : ℚ, (y : ℂ) = g (r : ℂ) ∧
        (Q₀ ≤ r.den → (y.den : ℝ) ≤ (a₀.den : ℝ) * C * (r.den : ℝ) ^ ((t : ℝ) / 2)) := by
    intro r hr
    obtain ⟨yf, hyf⟩ := hf_rat r hr
    refine ⟨yf - a₀, ?_, fun hr_den ↦ ?_⟩
    · simp [g, hyf]
    · have hdvd : (yf - a₀).den ∣ yf.den * a₀.den := Rat.sub_den_dvd yf a₀
      have hle : ((yf - a₀).den : ℝ) ≤ (yf.den : ℝ) * (a₀.den : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos yf.pos a₀.pos) hdvd
      have hf_bd := hC_den r hr hr_den
      rw [← hyf, ratDenℂ_ratCast] at hf_bd
      calc ((yf - a₀).den : ℝ)
          ≤ (yf.den : ℝ) * (a₀.den : ℝ) := hle
        _ ≤ (C * (r.den : ℝ) ^ ((t : ℝ) / 2)) * (a₀.den : ℝ) :=
            mul_le_mul_of_nonneg_right hf_bd (Nat.cast_nonneg _)
        _ = (a₀.den : ℝ) * C * (r.den : ℝ) ^ ((t : ℝ) / 2) := by ring
  let dQ : ℕ := (t + 1) / 2
  let F : Polynomial ℚ := ∑ k ∈ Finset.Icc 1 t, Polynomial.C (a k) * Polynomial.X ^ k
  have hF_coeff_rat : ∀ k ≤ t, F.coeff k = a k := by
    intro k hk
    dsimp [F]
    rw [Polynomial.finsetSum_coeff]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [ha0]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hi0 : 0 ≠ i := by omega
      simp [hi0]
    · have hk_mem : k ∈ Finset.Icc 1 t := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk⟩
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik
        simp [hik.symm]
      · intro hnot
        exact False.elim (hnot hk_mem)
  have hF_deg : F.natDegree ≤ t := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    dsimp [F]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hiN : N ≠ i := by omega
    simp [hiN]
  have hF_coeff : ∀ k ≤ t, PowerSeries.coeff k (TauCeti.taylorSeries g 0) = (F.coeff k : ℂ) := by
    intro k hk
    rw [hg_coeff k hk, hF_coeff_rat k hk]
  obtain ⟨j, P₁, Q₁, S, hj_le, hQ₁_zero, hQ₁_deg, hP₁_deg, h_pade⟩ :=
    exists_pade_approx_rat ht a ha0
  obtain ⟨D, hD_pos, hD_int⟩ := exists_common_den_poly_pair P₁ Q₁ (dQ - j) hP₁_deg hQ₁_deg
  have hQ_int : ∀ M : ℕ, 0 < M →
      (D : ℚ) * (M : ℚ) ^ (dQ - j) * Q₁.eval ((1 : ℚ) / M) ∈ Set.range ((↑) : ℤ → ℚ) :=
    fun M hM ↦ (hD_int M hM).1
  have hP_int : ∀ M : ℕ, 0 < M →
      (D : ℚ) * (M : ℚ) ^ (dQ - j) * P₁.eval ((1 : ℚ) / M) ∈ Set.range ((↑) : ℤ → ℚ) :=
    fun M hM ↦ (hD_int M hM).2
  let Q₁_ℂ : Polynomial ℂ := Q₁.map (algebraMap ℚ ℂ)
  let P₁_ℂ : Polynomial ℂ := P₁.map (algebraMap ℚ ℂ)
  let F_ℂ : Polynomial ℂ := F.map (algebraMap ℚ ℂ)
  let S_ℂ : Polynomial ℂ := S.map (algebraMap ℚ ℂ)
  obtain ⟨C_g, r_g, hC_g_pos, hr_g_pos, h_g_bd⟩ :=
    analyticAt_sub_poly_bound hg0_an t F hF_deg hF_coeff
  obtain ⟨C_Q, hC_Q_pos, h_Q_bd⟩ := polynomial_eval_bound_ball_one Q₁_ℂ
  obtain ⟨C_S, hC_S_pos, h_S_bd⟩ := polynomial_eval_bound_ball_one S_ℂ
  obtain ⟨r_Ω, hr_Ω_pos, hr_Ω⟩ := Metric.mem_nhds_iff.mp hΩ
  let r_up : ℝ := min (min r_g r_Ω) 1
  have hr_up_pos : 0 < r_up := lt_min (lt_min hr_g_pos hr_Ω_pos) one_pos
  let C_up : ℝ := C_Q * C_g + C_S
  have hC_up_pos : 0 < C_up := by positivity
  have hdQ_le_t : dQ ≤ t := by dsimp [dQ]; omega
  have hj_le_t1 : j ≤ t + 1 := by omega
  have h_upper : ∀ z ∈ Metric.ball (0 : ℂ) r_up,
      ‖Q₁_ℂ.eval z * g z - P₁_ℂ.eval z‖ ≤ C_up * ‖z‖ ^ (t + 1 - j) := by
    intro z hz
    have hz_g : z ∈ Metric.ball (0 : ℂ) r_g :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz
    have hz_1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (min_le_right _ _) hz
    have hz_norm_le : ‖z‖ ≤ 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz_1
      exact hz_1.le
    have hpoly_rel : Q₁_ℂ * F_ℂ - P₁_ℂ = Polynomial.X ^ (t + 1 - j) * S_ℂ := by
      have hmap : (Q₁ * F - P₁).map (algebraMap ℚ ℂ) =
          (Polynomial.X ^ (t + 1 - j) * S).map (algebraMap ℚ ℂ) := congrArg _ h_pade
      simpa [Q₁_ℂ, P₁_ℂ, F_ℂ, S_ℂ, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X] using hmap
    have hsplit : Q₁_ℂ.eval z * g z - P₁_ℂ.eval z =
        Q₁_ℂ.eval z * (g z - F_ℂ.eval z) + z ^ (t + 1 - j) * S_ℂ.eval z := by
      have hev : (Q₁_ℂ * F_ℂ - P₁_ℂ).eval z = z ^ (t + 1 - j) * S_ℂ.eval z := by
        rw [hpoly_rel, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      rw [Polynomial.eval_sub, Polynomial.eval_mul] at hev
      linear_combination hev
    have hpow_le : ‖z‖ ^ (t + 1) ≤ ‖z‖ ^ (t + 1 - j) :=
      pow_le_pow_of_le_one (norm_nonneg z) hz_norm_le (Nat.sub_le (t + 1) j)
    calc ‖Q₁_ℂ.eval z * g z - P₁_ℂ.eval z‖
        = ‖Q₁_ℂ.eval z * (g z - F_ℂ.eval z) + z ^ (t + 1 - j) * S_ℂ.eval z‖ := by rw [hsplit]
      _ ≤ ‖Q₁_ℂ.eval z * (g z - F_ℂ.eval z)‖ + ‖z ^ (t + 1 - j) * S_ℂ.eval z‖ :=
          norm_add_le _ _
      _ = ‖Q₁_ℂ.eval z‖ * ‖g z - F_ℂ.eval z‖ + ‖z‖ ^ (t + 1 - j) * ‖S_ℂ.eval z‖ := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ C_Q * (C_g * ‖z‖ ^ (t + 1)) + ‖z‖ ^ (t + 1 - j) * C_S := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (h_Q_bd z hz_1) (h_g_bd z hz_g) (norm_nonneg _) hC_Q_pos.le
          · exact mul_le_mul_of_nonneg_left (h_S_bd z hz_1) (pow_nonneg (norm_nonneg z) _)
      _ ≤ C_Q * (C_g * ‖z‖ ^ (t + 1 - j)) + ‖z‖ ^ (t + 1 - j) * C_S := by
          gcongr
      _ = C_up * ‖z‖ ^ (t + 1 - j) := by dsimp [C_up]; ring
  let K : ℝ := C_up * (D : ℝ) * (a₀.den : ℝ) * C
  have hK_pos : 0 < K := by
    have ha₀_pos : (0 : ℝ) < a₀.den := Nat.cast_pos.mpr a₀.pos
    have hD_pos_r : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
    positivity
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (max (max (max (Q₀ : ℝ) 1) r_up⁻¹) (K ^ 2))
  have h_zero_large : ∀ M : ℕ, M₁ ≤ M →
      Q₁_ℂ.eval (((1 : ℚ) / M : ℚ) : ℂ) * g (((1 : ℚ) / M : ℚ) : ℂ) -
        P₁_ℂ.eval (((1 : ℚ) / M : ℚ) : ℂ) = 0 := by
    intro M hM
    have hM_real : max (max (max (Q₀ : ℝ) 1) r_up⁻¹) (K ^ 2) < (M : ℝ) :=
      lt_of_lt_of_le hM₁ (Nat.cast_le.mpr hM)
    have hQ₀_le : Q₀ ≤ M := by
      have h : (Q₀ : ℝ) < (M : ℝ) :=
        lt_of_le_of_lt ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
          hM_real
      exact_mod_cast h.le
    have hM_gt_one : (1 : ℝ) < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
        hM_real
    have hM_pos : 0 < M := by
      have h : (1 : ℕ) < M := by exact_mod_cast hM_gt_one
      omega
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hr_up_lt : r_up⁻¹ < (M : ℝ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hM_real
    have hK2_lt : K ^ 2 < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_real
    have hden_eq : ((1 : ℚ) / M).den = M := one_div_natCast_den hM_pos
    have hz_ball : (((1 : ℚ) / M : ℚ) : ℂ) ∈ Metric.ball (0 : ℂ) r_up := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_ratCast]
      have hcast : (((1 : ℚ) / M : ℚ) : ℝ) = (M : ℝ)⁻¹ := by simp
      rw [hcast, abs_of_pos (inv_pos.mpr hM_pos_r)]
      exact inv_lt_of_inv_lt₀ hr_up_pos hr_up_lt
    have hz_Ω : (((1 : ℚ) / M : ℚ) : ℂ) ∈ Ω :=
      hr_Ω (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz_ball)
    obtain ⟨y, hy_eq, hy_den⟩ := hg_rat_den ((1 : ℚ) / M) hz_Ω
    have hy_den_bd : (y.den : ℝ) ≤ (a₀.den : ℝ) * C * (M : ℝ) ^ ((t : ℝ) / 2) := by
      have h := hy_den (hden_eq.symm ▸ hQ₀_le)
      rwa [hden_eq] at h
    by_contra hne_c
    have hne_q : Q₁.eval ((1 : ℚ) / M) * y - P₁.eval ((1 : ℚ) / M) ≠ 0 := by
      intro hzero
      apply hne_c
      have hQ_ev : Q₁_ℂ.eval (((1 : ℚ) / M : ℚ) : ℂ) = ((Q₁.eval ((1 : ℚ) / M) : ℚ) : ℂ) := by
        rw [Polynomial.eval_map, ← eq_ratCast (algebraMap ℚ ℂ) ((1 : ℚ) / M),
          Polynomial.eval₂_hom, eq_ratCast]
      have hP_ev : P₁_ℂ.eval (((1 : ℚ) / M : ℚ) : ℂ) = ((P₁.eval ((1 : ℚ) / M) : ℚ) : ℂ) := by
        rw [Polynomial.eval_map, ← eq_ratCast (algebraMap ℚ ℂ) ((1 : ℚ) / M),
          Polynomial.eval₂_hom, eq_ratCast]
      rw [← hy_eq, hQ_ev, hP_ev]
      have hcast : ((Q₁.eval ((1 : ℚ) / M) : ℚ) : ℂ) * (y : ℂ) -
          ((P₁.eval ((1 : ℚ) / M) : ℚ) : ℂ) =
          (((Q₁.eval ((1 : ℚ) / M) * y - P₁.eval ((1 : ℚ) / M) : ℚ) : ℂ)) := by
        push_cast; rfl
      rw [hcast, hzero, Rat.cast_zero]
    have hlow := pade_eval_lower_bound hD_pos hQ_int hP_int hM_pos hne_q
    rw [hy_eq] at hlow
    have hup := h_upper (((1 : ℚ) / M : ℚ) : ℂ) hz_ball
    have hnorm_z : ‖(((1 : ℚ) / M : ℚ) : ℂ)‖ = (M : ℝ)⁻¹ := by
      rw [Complex.norm_ratCast]
      have hcast : (((1 : ℚ) / M : ℚ) : ℝ) = (M : ℝ)⁻¹ := by simp
      rw [hcast, abs_of_pos (inv_pos.mpr hM_pos_r)]
    rw [hnorm_z, inv_pow] at hup
    have hcomb : ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ (dQ - j))⁻¹ ≤
        C_up * ((M : ℝ) ^ (t + 1 - j))⁻¹ := hlow.trans hup
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hy_pos_r : (0 : ℝ) < (y.den : ℝ) := Nat.cast_pos.mpr y.pos
    have hfac1 : 0 < (D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ (dQ - j) := by positivity
    have hfac2 : 0 < (M : ℝ) ^ (t + 1 - j) := by positivity
    have hmul_le : (M : ℝ) ^ (t + 1 - j) ≤
        C_up * ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ (dQ - j)) := by
      have h1 : 1 ≤ C_up * ((M : ℝ) ^ (t + 1 - j))⁻¹ *
          ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ (dQ - j)) := by
        rw [inv_le_iff_one_le_mul₀' hfac1] at hcomb
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hfac2.le
      rw [one_mul] at h2
      calc (M : ℝ) ^ (t + 1 - j)
          ≤ C_up * ((M : ℝ) ^ (t + 1 - j))⁻¹ *
              ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ (dQ - j)) * (M : ℝ) ^ (t + 1 - j) := h2
        _ = C_up * ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ (dQ - j)) *
              (((M : ℝ) ^ (t + 1 - j))⁻¹ * (M : ℝ) ^ (t + 1 - j)) := by ring
        _ = C_up * ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ (dQ - j)) := by
            rw [inv_mul_cancel₀ hfac2.ne', mul_one]
    have hpow_le : (M : ℝ) ^ (t + 1 - j) ≤
        K * ((M : ℝ) ^ ((t : ℝ) / 2) * (M : ℝ) ^ (dQ - j)) := by
      calc (M : ℝ) ^ (t + 1 - j)
          ≤ C_up * ((D : ℝ) * (y.den : ℝ) * (M : ℝ) ^ (dQ - j)) := hmul_le
        _ ≤ C_up * ((D : ℝ) * ((a₀.den : ℝ) * C * (M : ℝ) ^ ((t : ℝ) / 2)) *
              (M : ℝ) ^ (dQ - j)) := by
            gcongr
        _ = K * ((M : ℝ) ^ ((t : ℝ) / 2) * (M : ℝ) ^ (dQ - j)) := by dsimp [K]; ring
    let E₁ : ℝ := ((t + 1 - j : ℕ) : ℝ)
    let E₂ : ℝ := (t : ℝ) / 2 + ((dQ - j : ℕ) : ℝ)
    have hrpow_le : (M : ℝ) ^ E₁ ≤ K * (M : ℝ) ^ E₂ := by
      dsimp [E₁, E₂]
      rw [Real.rpow_add hM_pos_r, Real.rpow_natCast, Real.rpow_natCast]
      exact hpow_le
    have hsub_ge : (1 / 2 : ℝ) ≤ E₁ - E₂ := by
      have hdQ_twice : 2 * dQ ≤ t + 1 := by dsimp [dQ]; omega
      have h1 : (E₁ : ℝ) = (t : ℝ) + 1 - (j : ℝ) := by
        dsimp [E₁]
        rw [Nat.cast_sub hj_le_t1, Nat.cast_add, Nat.cast_one]
      have h2 : (E₂ : ℝ) = (t : ℝ) / 2 + ((dQ : ℝ) - (j : ℝ)) := by
        dsimp [E₂]
        rw [Nat.cast_sub hj_le]
      have h3 : (2 : ℝ) * (dQ : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hdQ_twice
      linarith
    have hE_diff : (M : ℝ) ^ (E₁ - E₂) ≤ K := by
      have hpos_neg : 0 < (M : ℝ) ^ (-E₂) := Real.rpow_pos_of_pos hM_pos_r (-E₂)
      have hmul := mul_le_mul_of_nonneg_right hrpow_le hpos_neg.le
      rw [← Real.rpow_add hM_pos_r, ← sub_eq_add_neg] at hmul
      calc (M : ℝ) ^ (E₁ - E₂)
          ≤ K * (M : ℝ) ^ E₂ * (M : ℝ) ^ (-E₂) := hmul
        _ = K * ((M : ℝ) ^ E₂ * (M : ℝ) ^ (-E₂)) := by ring
        _ = K := by rw [← Real.rpow_add hM_pos_r, add_neg_cancel, Real.rpow_zero, mul_one]
    have hsqrt_le : Real.sqrt (M : ℝ) ≤ K := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le hM_gt_one.le hsub_ge).trans hE_diff
    have hM_le_K2 : (M : ℝ) ≤ K ^ 2 := by
      have hsq : (Real.sqrt (M : ℝ)) ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      rwa [Real.sq_sqrt hM_pos_r.le] at hsq
    exact (not_le_of_gt hK2_lt) hM_le_K2
  let φ : ℂ → ℂ := fun z ↦ Q₁_ℂ.eval z * g z - P₁_ℂ.eval z
  have hφ_an : AnalyticAt ℂ φ 0 :=
    ((Polynomial.differentiable (p := Q₁_ℂ)).analyticAt 0).mul hg0_an |>.sub
      ((Polynomial.differentiable (p := P₁_ℂ)).analyticAt 0)
  let u : ℕ → ℂ := fun M ↦ (((1 : ℚ) / M : ℚ) : ℂ)
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have htend_inv : Filter.Tendsto (fun M : ℕ ↦ ((M : ℂ)⁻¹)) Filter.atTop (𝓝 (0 : ℂ)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [Function.comp_def, Complex.norm_natCast] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine htend_inv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [u, one_div]
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [u, Set.mem_compl_iff, Set.mem_singleton_iff, hM_ne]
  have hφ_freq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), φ z = 0 := by
    have hev : ∀ᶠ M in Filter.atTop, φ (u M) = 0 := by
      filter_upwards [Filter.eventually_ge_atTop M₁] with M hM
      exact h_zero_large M hM
    exact hu_tendsto.frequently hev.frequently
  have hφ_ev0 : φ =ᶠ[𝓝 (0 : ℂ)] 0 := hφ_an.frequently_zero_iff_eventually_zero.mp hφ_freq
  have hts_φ0 : TauCeti.taylorSeries φ 0 = 0 :=
    (TauCeti.taylorSeries_congr hφ_ev0).trans TauCeti.taylorSeries_zero
  have hts_φ : TauCeti.taylorSeries φ 0 =
      (Q₁_ℂ : PowerSeries ℂ) * TauCeti.taylorSeries g 0 - (P₁_ℂ : PowerSeries ℂ) := by
    have hφ_eq : φ = Q₁_ℂ.eval * g - P₁_ℂ.eval := rfl
    rw [hφ_eq,
      TauCeti.taylorSeries_sub
        (((Polynomial.differentiable (p := Q₁_ℂ)).analyticAt 0).mul hg0_an)
        ((Polynomial.differentiable (p := P₁_ℂ)).analyticAt 0),
      TauCeti.taylorSeries_mul ((Polynomial.differentiable (p := Q₁_ℂ)).analyticAt 0) hg0_an,
      taylorSeries_polynomial_eval Q₁_ℂ, taylorSeries_polynomial_eval P₁_ℂ]
  have hrel_ps : (Q₁_ℂ : PowerSeries ℂ) * TauCeti.taylorSeries f 0 -
      ((P₁_ℂ : PowerSeries ℂ) + (Q₁_ℂ : PowerSeries ℂ) * (Polynomial.C (a₀ : ℂ) : PowerSeries ℂ)) =
        0 := by
    have h0 : (Q₁_ℂ : PowerSeries ℂ) * (TauCeti.taylorSeries f 0 - PowerSeries.C (a₀ : ℂ)) -
        (P₁_ℂ : PowerSeries ℂ) = 0 := by
      rw [← hts_g, ← hts_φ, hts_φ0]
    rw [Polynomial.coe_C]
    linear_combination h0
  let H : Polynomial (Polynomial ℂ) :=
    Polynomial.C Q₁_ℂ * Polynomial.X - Polynomial.C (P₁_ℂ + Q₁_ℂ * Polynomial.C (a₀ : ℂ))
  have hH_eval : Polynomial.aeval (TauCeti.taylorSeries f 0) H = 0 := by
    dsimp [H]
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      algebraMap_poly_powerSeries, Polynomial.coe_add, Polynomial.coe_mul]
    exact hrel_ps
  have hQ₁_ne : Q₁_ℂ ≠ 0 := by
    intro hzero
    have hc0 : Q₁_ℂ.coeff 0 = 0 := by rw [hzero, Polynomial.coeff_zero]
    have hc1 : Q₁_ℂ.coeff 0 = 1 := by
      dsimp [Q₁_ℂ]
      rw [ratCast_poly_coeff, hQ₁_zero, Rat.cast_one]
    exact one_ne_zero (hc1.symm.trans hc0)
  have hH_ne : H ≠ 0 := by
    intro hzero
    have hc1 : H.coeff 1 = 0 := by rw [hzero, Polynomial.coeff_zero]
    have hcoeff1 : H.coeff 1 = Q₁_ℂ := by
      dsimp [H]
      simp
    exact hQ₁_ne (hcoeff1.symm.trans hc1)
  exact hH_ne (transcendental_iff.mp hf_tr H hH_eval)

/-- Asymptotic `=O` formulation of the main transcendence obstruction on a neighborhood `Ω` of
`0`. -/
theorem not_transcendental_taylorSeries_of_isBigO_ratDen {t : ℕ} (ht : 0 < t)
    {Ω : Set ℂ} (hΩ : Ω ∈ 𝓝 (0 : ℂ)) {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f Ω)
    (hf_tr : Transcendental (Polynomial ℂ) (TauCeti.taylorSeries f 0))
    (hf_coeff : ∀ k ≤ t,
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_rat : ∀ r : ℚ, (r : ℂ) ∈ Ω → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (ratDenℂ (f (r.1 : ℂ)) : ℝ)) =O[
      Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ r.1.den)]
      (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (r.1.den : ℝ) ^ ((t : ℝ) / 2))) :
    False := by
  obtain ⟨c, hc⟩ := hf_den.bound
  rw [Filter.eventually_comap] at hc
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp hc
  refine not_transcendental_taylorSeries_of_rat_den_bound ht hΩ hf_an hf_tr hf_coeff hf_rat
    ⟨max c 1, Q₀, lt_of_lt_of_le zero_lt_one (le_max_right c 1), fun r hr hr_den ↦ ?_⟩
  have hbd := hQ₀ r.den hr_den ⟨r, hr⟩ rfl
  have hr_pow_nonneg : 0 ≤ (r.den : ℝ) ^ ((t : ℝ) / 2) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hr_pow_nonneg] at hbd
  exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hr_pow_nonneg)

/-- Connected-domain formulation of the main transcendence obstruction: no function `f` analytic
and transcendental on a connected open neighborhood `Ω` of `0` can have rational Taylor
coefficients at `0` up to degree `t ≥ 1`, map `ℚ ∩ Ω` into `ℚ`, and satisfy
`den(f(r)) = O(r.den ^ (t / 2))`. -/
theorem not_transcendentalOn_of_isBigO_ratDen {t : ℕ} (ht : 0 < t)
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f Ω) (hf_tr : IsTranscendentalOn f Ω)
    (hf_coeff : ∀ k ≤ t,
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_rat : ∀ r : ℚ, (r : ℂ) ∈ Ω → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (ratDenℂ (f (r.1 : ℂ)) : ℝ)) =O[
      Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ r.1.den)]
      (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (r.1.den : ℝ) ^ ((t : ℝ) / 2))) :
    False :=
  not_transcendental_taylorSeries_of_isBigO_ratDen ht (hΩ_open.mem_nhds h0) hf_an
    ((isTranscendentalOn_iff_transcendental_taylorSeries hΩ_open hΩ_conn h0 hf_an).mp hf_tr)
    hf_coeff hf_rat hf_den

/-- No transcendental entire function with rational Taylor coefficients at `0` maps `ℚ` into
`ℚ` with `den(f(r)) = O(r.den ^ t)` for a positive integer `t`. -/
theorem not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen {t : ℕ} (ht : 0 < t)
    {f : ℂ → ℂ} (hf_tr : Complex.IsTranscendentalEntire f)
    (hf_coeff : ∀ k : ℕ,
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_rat : ∀ r : ℚ, f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : (fun r : ℚ ↦ (ratDenℂ (f (r : ℂ)) : ℝ)) =O[Filter.atTop.comap Rat.den]
      (fun r : ℚ ↦ (r.den : ℝ) ^ (t : ℝ))) :
    False := by
  have ht2 : 0 < 2 * t := by omega
  have hf_an : AnalyticOnNhd ℂ f Set.univ := fun z _ ↦ hf_tr.1.analyticAt z
  have hf_ts : Transcendental (Polynomial ℂ) (TauCeti.taylorSeries f 0) :=
    (isTranscendentalEntire_iff_transcendental_taylorSeries hf_tr.1).mp hf_tr
  obtain ⟨c, hc⟩ := hf_den.bound
  rw [Filter.eventually_comap] at hc
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp hc
  refine not_transcendental_taylorSeries_of_rat_den_bound ht2 Filter.univ_mem hf_an hf_ts
    (fun k _ ↦ hf_coeff k) (fun r _ ↦ hf_rat r)
    ⟨max c 1, Q₀, lt_of_lt_of_le zero_lt_one (le_max_right c 1), fun r _ hr_den ↦ ?_⟩
  have hbd := hQ₀ r.den hr_den r rfl
  have hr_pow_nonneg : 0 ≤ (r.den : ℝ) ^ (t : ℝ) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hr_pow_nonneg] at hbd
  have hexp : ((2 * t : ℕ) : ℝ) / 2 = (t : ℝ) := by push_cast; ring
  rw [hexp]
  exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) hr_pow_nonneg)

/-- Taylor-series formulation of the entire-function obstruction: an entire function `f` whose
Taylor series at `0` is transcendental over `ℂ[X]` and has rational coefficients cannot map `ℚ`
into `ℚ` with `den(f(r)) = O(r.den ^ t)` for `t > 0`. -/
theorem not_transcendental_taylorSeries_entire_of_rat_coeffs_of_isBigO {t : ℕ} (ht : 0 < t)
    {f : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hf_tr : Transcendental (Polynomial ℂ) (TauCeti.taylorSeries f 0))
    (hf_coeff : ∀ k : ℕ,
      PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_rat : ∀ r : ℚ, f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ))
    (hf_den : (fun r : ℚ ↦ (ratDenℂ (f (r : ℂ)) : ℝ)) =O[Filter.atTop.comap Rat.den]
      (fun r : ℚ ↦ (r.den : ℝ) ^ (t : ℝ))) :
    False :=
  not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen ht
    ((isTranscendentalEntire_iff_transcendental_taylorSeries hf_diff).mpr hf_tr)
    hf_coeff hf_rat hf_den

/-- No entire function with rational Taylor coefficients witnesses `RationalDenGrowthQuestion t`
for any positive integer `t`. -/
theorem not_rationalDenGrowthQuestion_with_rat_coeffs {t : ℕ} (ht : 0 < t) :
    ¬ ∃ f : ℂ → ℂ, Complex.IsTranscendentalEntire f ∧
      (∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∈ Set.range ((↑) : ℚ → ℂ)) ∧
      (∀ r : ℚ, f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ)) ∧
      (fun r : ℚ ↦ (ratDenℂ (f (r : ℂ)) : ℝ)) =O[Filter.atTop.comap Rat.den]
        (fun r : ℚ ↦ (r.den : ℝ) ^ (t : ℝ)) := by
  rintro ⟨f, hf_tr, hf_coeff, hf_rat, hf_den⟩
  exact not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen ht hf_tr hf_coeff hf_rat hf_den

/-- Any witness to `RationalDenGrowthQuestion t` for `t > 0` must possess at least one irrational
Taylor coefficient at `0`. -/
theorem rationalDenGrowthQuestion_implies_exists_irrational_taylorCoeff {t : ℕ} (ht : 0 < t)
    (hQ : RationalDenGrowthQuestion t) :
    ∃ f : ℂ → ℂ, Complex.IsTranscendentalEntire f ∧
      (∀ r : ℚ, f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ)) ∧
      ((fun r : ℚ ↦ (ratDenℂ (f (r : ℂ)) : ℝ)) =O[Filter.atTop.comap Rat.den]
        (fun r : ℚ ↦ (r.den : ℝ) ^ (t : ℝ))) ∧
      ∃ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries f 0) ∉ Set.range ((↑) : ℚ → ℂ) := by
  obtain ⟨f, hf_tr, hf_rat, hf_den⟩ := hQ
  refine ⟨f, hf_tr, hf_rat, hf_den, ?_⟩
  by_contra hno
  push Not at hno
  exact not_transcendentalEntire_of_rat_coeffs_of_isBigO_ratDen ht hf_tr hno hf_rat hf_den

/-- Non-vacuity and sharpness witness: `f z = (1 - 2 * z)⁻¹` on `Ω = Metric.ball 0 (1 / 2)` is
analytic on `Ω`, is not a polynomial on `Ω`, has rational Taylor coefficients `2 ^ k` at `0`,
maps `ℚ ∩ Ω` into `ℚ`, and satisfies `den(f(r)) = O(r.den ^ (2 / 2))` (demonstrating that the
transcendence hypothesis in the main theorem cannot be dropped). -/
theorem inv_one_sub_two_mul_witness :
    let f : ℂ → ℂ := fun z ↦ (1 - 2 * z)⁻¹
    let Ω : Set ℂ := Metric.ball (0 : ℂ) (1 / 2)
    Ω ∈ 𝓝 (0 : ℂ) ∧
    AnalyticOnNhd ℂ f Ω ∧
    (¬ ∃ P : Polynomial ℂ, ∀ z ∈ Ω, f z = P.eval z) ∧
    (∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries f 0) = ((2 ^ k : ℚ) : ℂ)) ∧
    (∀ r : ℚ, (r : ℂ) ∈ Ω → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ)) ∧
    ((fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (ratDenℂ (f (r.1 : ℂ)) : ℝ)) =O[
      Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ r.1.den)]
      (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (r.1.den : ℝ) ^ ((2 : ℝ) / 2))) := by
  intro f Ω
  have hΩ_nhds : Ω ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 (by norm_num)
  have h_ne : ∀ z ∈ Ω, (1 : ℂ) - 2 * z ≠ 0 := by
    intro z hz hzero
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h2z : 2 * z = 1 := sub_eq_zero.mp hzero |>.symm
    have hnorm : ‖2 * z‖ = 1 := by rw [h2z, norm_one]
    rw [norm_mul, Complex.norm_ofNat] at hnorm
    linarith
  have h_an : AnalyticOnNhd ℂ f Ω := by
    intro z hz
    have hlin : AnalyticAt ℂ (fun w : ℂ ↦ 1 - 2 * w) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact hlin.inv (h_ne z hz)
  have h_not_poly : ¬ ∃ P : Polynomial ℂ, ∀ z ∈ Ω, f z = P.eval z := by
    rintro ⟨P, hP⟩
    let Q : Polynomial ℂ := (1 - 2 * Polynomial.X) * P - 1
    have hQ_zero_on : ∀ z ∈ Ω, Q.eval z = 0 := by
      intro z hz
      have hfz : (1 - 2 * z) * f z = 1 := mul_inv_cancel₀ (h_ne z hz)
      have hPz := hP z hz
      dsimp [Q]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_ofNat, Polynomial.eval_X, ← hPz, hfz, sub_self]
    have hQ_eq : Q = 0 := by
      have hQ_an : AnalyticOnNhd ℂ Q.eval Set.univ :=
        fun z _ ↦ (Polynomial.differentiable (p := Q)).analyticAt z
      have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Q.eval z = 0 := by
        have hev : ∀ᶠ z in 𝓝 (0 : ℂ), Q.eval z = 0 := by
          filter_upwards [hΩ_nhds] with z hz
          exact hQ_zero_on z hz
        exact (hev.filter_mono nhdsWithin_le_nhds).frequently
      have h_all : ∀ z : ℂ, Q.eval z = 0 := fun z ↦
        hQ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
          (Set.mem_univ 0) hfreq (Set.mem_univ z)
      by_contra hne
      have hsub : ∀ n : ℕ, ((n + 3 : ℂ)⁻¹) ∈ Ω := by
        intro n
        rw [Metric.mem_ball, dist_zero_right, norm_inv]
        have h3 : (3 : ℝ) ≤ ‖(n : ℂ) + 3‖ := by
          have hcast : (n : ℂ) + 3 = (((n + 3 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact_mod_cast Nat.le_add_left 3 n
        have hpos : (0 : ℝ) < ‖(n : ℂ) + 3‖ := by linarith
        rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      have hinj : Function.Injective (fun n : ℕ ↦ ((n + 3 : ℂ)⁻¹)) := by
        intro m n hmn
        have hinv := inv_injective hmn
        have hmn' : (m : ℂ) = (n : ℂ) := add_right_cancel hinv
        exact Nat.cast_injective hmn'
      let S : Finset ℂ := (Finset.range (Q.natDegree + 1)).image (fun n : ℕ ↦ ((n + 3 : ℂ)⁻¹))
      have hS_card : S.card = Q.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      have hS_sub : S ⊆ Q.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact h_all z
      have hcard_le : S.card ≤ Q.roots.card :=
        (Finset.card_le_card hS_sub).trans (Multiset.toFinset_card_le _)
      have hdeg_le : Q.roots.card ≤ Q.natDegree := Polynomial.card_roots' Q
      omega
    have hev_half : Q.eval (1 / 2 : ℂ) = 0 := by rw [hQ_eq, Polynomial.eval_zero]
    dsimp [Q] at hev_half
    norm_num at hev_half
  have h_coeff : ∀ k : ℕ, PowerSeries.coeff k (TauCeti.taylorSeries f 0) = ((2 ^ k : ℚ) : ℂ) := by
    have hmul_ev : (fun z : ℂ ↦ 1 - 2 * z) * f =ᶠ[𝓝 (0 : ℂ)] 1 := by
      filter_upwards [hΩ_nhds] with z hz
      exact mul_inv_cancel₀ (h_ne z hz)
    have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ 1 - 2 * z) 0 :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hf0_an : AnalyticAt ℂ f 0 := h_an 0 (Metric.mem_ball_self (by norm_num))
    have hts_lin : TauCeti.taylorSeries (fun z : ℂ ↦ 1 - 2 * z) 0 =
        (1 : PowerSeries ℂ) - PowerSeries.C 2 * PowerSeries.X := by
      have heq : (fun z : ℂ ↦ 1 - 2 * z) =
          (Polynomial.C (1 : ℂ) - Polynomial.C (2 : ℂ) * Polynomial.X).eval := by
        ext z; simp
      rw [heq, taylorSeries_polynomial_eval]
      simp [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
    have hts_eq : ((1 : PowerSeries ℂ) - PowerSeries.C 2 * PowerSeries.X) *
        TauCeti.taylorSeries f 0 = 1 := by
      calc ((1 : PowerSeries ℂ) - PowerSeries.C 2 * PowerSeries.X) * TauCeti.taylorSeries f 0
          = TauCeti.taylorSeries (fun z : ℂ ↦ 1 - 2 * z) 0 * TauCeti.taylorSeries f 0 := by
            rw [hts_lin]
        _ = TauCeti.taylorSeries ((fun z : ℂ ↦ 1 - 2 * z) * f) 0 :=
            (TauCeti.taylorSeries_mul hlin_an hf0_an).symm
        _ = TauCeti.taylorSeries (1 : ℂ → ℂ) 0 := TauCeti.taylorSeries_congr hmul_ev
        _ = 1 := TauCeti.taylorSeries_one
    intro k
    induction k with
    | zero =>
      have h0 := congrArg (PowerSeries.coeff 0) hts_eq
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero, PowerSeries.coeff_one,
        ite_eq_left rfl] at h0
      simpa using h0
    | succ k ih =>
      have hk := congrArg (PowerSeries.coeff (k + 1)) hts_eq
      rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k)]
        at hk
      have hstep : PowerSeries.coeff (k + 1) (TauCeti.taylorSeries f 0) =
          2 * PowerSeries.coeff k (TauCeti.taylorSeries f 0) := sub_eq_zero.mp hk
      rw [hstep, ih]
      push_cast
      ring
  have h_rat : ∀ r : ℚ, (r : ℂ) ∈ Ω → f (r : ℂ) ∈ Set.range ((↑) : ℚ → ℂ) := by
    intro r _
    refine ⟨(1 - 2 * r)⁻¹, ?_⟩
    dsimp [f]
    push_cast
    rfl
  have h_den : (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (ratDenℂ (f (r.1 : ℂ)) : ℝ)) =O[
      Filter.atTop.comap (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ r.1.den)]
      (fun r : {r : ℚ // (r : ℂ) ∈ Ω} ↦ (r.1.den : ℝ) ^ ((2 : ℝ) / 2)) := by
    refine Asymptotics.IsBigO.of_bound 2 (Filter.Eventually.of_forall fun r ↦ ?_)
    have hr_mem : (r.1 : ℂ) ∈ Ω := r.2
    have hr_norm : |(r.1 : ℝ)| < 1 / 2 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_ratCast] at hr_mem
      exact hr_mem
    have hr_abs : 2 * |r.1.num| < (r.1.den : ℤ) := by
      have hden_pos : (0 : ℝ) < (r.1.den : ℝ) := Nat.cast_pos.mpr r.1.pos
      have hrat : |(r.1.num : ℝ)| / (r.1.den : ℝ) < 1 / 2 := by
        rwa [Rat.cast_def, abs_div, abs_of_pos hden_pos] at hr_norm
      have hmul : 2 * |(r.1.num : ℝ)| < (r.1.den : ℝ) := by
        rw [div_lt_div_iff₀ hden_pos two_pos] at hrat
        linarith
      exact_mod_cast hmul
    let m : ℤ := (r.1.den : ℤ) - 2 * r.1.num
    have hpos_z : 0 < m := by
      have hle : r.1.num ≤ |r.1.num| := le_abs_self _
      dsimp [m]
      omega
    let q : ℚ := ((r.1.den : ℤ) : ℚ) / (m : ℚ)
    have hq_eq : f (r.1 : ℂ) = (q : ℂ) := by
      have hden_ne_q : (r.1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.1.den_nz
      have hm_ne_q : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpos_z.ne'
      have hm_eq_q : (m : ℚ) = (r.1.den : ℚ) - 2 * (r.1.num : ℚ) := by
        dsimp [m]
        push_cast
        rfl
      have hsub_ne_q : (r.1.den : ℚ) - 2 * (r.1.num : ℚ) ≠ 0 := by
        rw [← hm_eq_q]
        exact hm_ne_q
      have hrat_id : (1 - 2 * r.1)⁻¹ = q := by
        dsimp [q]
        rw [hm_eq_q]
        conv_lhs => rw [← Rat.num_div_den r.1]
        field_simp [hden_ne_q, hsub_ne_q]
        push_cast
        rfl
      dsimp [f]
      rw [← hrat_id]
      push_cast
      rfl
    rw [hq_eq, ratDenℂ_ratCast]
    have hdvd : (q.den : ℤ) ∣ m := by
      simpa [q, Rat.divInt_eq_div] using Rat.den_dvd (r.1.den : ℤ) m
    have hle_z : (q.den : ℤ) ≤ m := Int.le_of_dvd hpos_z hdvd
    have hle_2den_z : m ≤ 2 * (r.1.den : ℤ) := by
      have hle : -r.1.num ≤ |r.1.num| := neg_le_abs _
      dsimp [m]
      omega
    have hle_2den : (q.den : ℝ) ≤ 2 * (r.1.den : ℝ) := by
      exact_mod_cast hle_z.trans hle_2den_z
    have hexp : ((2 : ℝ) / 2 : ℝ) = 1 := by norm_num
    rw [hexp, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact hle_2den
  exact ⟨hΩ_nhds, h_an, h_not_poly, h_coeff, h_rat, h_den⟩

end Papers.arxiv_2305_13461
