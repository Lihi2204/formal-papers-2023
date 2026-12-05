module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "On the convergence
   of an inertial proximal algorithm with a Tikhonov regularization term", arXiv:2302.02115,
   https://arxiv.org/abs/2302.02115v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.TikhonovRegularization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Bornology.Basic
public import Papers.arxiv_2302_02115.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2302_02115.TikhonovPath
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Strong Convergence Rates and Ergodic Bounds for (PIATR) when $1 < p \le q + 1$

Formalization of the strong convergence rates and ergodic bounds from Szilárd Csaba László's
preprint *On the convergence of an inertial proximal algorithm with a Tikhonov regularization
term* (`arXiv:2302.02115v1`), establishing boundedness, pointwise convergence rates, weighted
summability estimates, and ergodic-type bounds in both the subcritical regime $1 < p < q + 1$
and the critical regime $p = q + 1$. All results are proved under standard Lean axioms.

## Main declarations

- `strong_convergence_rates_subcritical`: in the subcritical regime $1 < p < q + 1$, boundedness
  of the (PIATR) iterates, $\mathcal{O}(k^{-p-\delta})$ objective decay,
  $\mathcal{O}(k^{-p/2})$ velocity decay, $\mathcal{O}(k^{-p/2-\delta})$ subgradient decay,
  weighted summability for every $s \in (1/2, p/2)$, and polynomial ergodic bounds.
- `strong_convergence_rates_critical`: in the critical regime $p = q + 1$,
  $\mathcal{O}(k^{-p-\delta} \ln k)$ objective decay, $\mathcal{O}(k^{-p/2} \sqrt{\ln k})$
  velocity decay, $\mathcal{O}(k^{-p/2-\delta} \sqrt{\ln k})$ subgradient decay, weighted
  summability for every $s \in (1/2, p/2)$, and logarithmic ergodic bounds (including the
  unregularized objective ergodic bound when $\delta < 0$).

## Source correspondence

- `\label{strconvergencerates}` (i): `strong_convergence_rates_subcritical`.
- `\label{strconvergencerates}` (ii): `strong_convergence_rates_critical`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace

namespace Papers.arxiv_2302_02115

/-! ### 1. Minimization infimum, iterate finiteness, asymptotic, and ergodic helpers -/

section Helpers

private lemma iInf_eq_of_isMinOn {H : Type*} {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) :
    (⨅ z : H, f z) = f xStar ∧ f xStar ≠ ⊥ ∧ f xStar ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hf_prop.exists_ne_top
  exact ⟨le_antisymm (iInf_le f xStar) (le_iInf (isMinOn_univ_iff.mp hxStar)),
    hf_prop.ne_bot xStar, ne_top_of_le_ne_top hz₀ (isMinOn_univ_iff.mp hxStar z₀)⟩

private lemma piatrSeq_apply_ne_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (α q c p : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    f (piatrSeq f α q c p lam delta x₀ x₁ k) ≠ ⊤ ∧
      0 ≤ (f (piatrSeq f α q c p lam delta x₀ x₁ k)).toReal - (f xStar).toReal := by
  have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk)
  have ⟨_, hbot, _⟩ := iInf_eq_of_isMinOn hf_prop hxStar
  exact ⟨htop, sub_nonneg.mpr (EReal.toReal_le_toReal (isMinOn_univ_iff.mp hxStar _) hbot htop)⟩

private lemma tikhonovFunc_gap_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    {xStar : H} (hxStar : IsMinOn f Set.univ xStar) (α q : ℝ) {c : ℝ} (hc : 0 < c) (p : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (delta : ℝ) (x₀ x₁ : H) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
        (piatrSeq f α q c p lam delta x₀ x₁ k)).toReal -
      (VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
        (VariationalAnalysis.tikhonovMin f (tikhSeq c p k))).toReal := by
  have hx_top := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta
    x₀ x₁ hk).1
  have hquad := tikhonovFunc_tikhSeq_add_sq_le hf_prop hf_conv hf_lsc hc p (by omega : 1 ≤ k) hx_top
  linarith [mul_nonneg (half_pos (tikhSeq_pos hc p (by omega : 1 ≤ k))).le
    (sq_nonneg ‖piatrSeq f α q c p lam delta x₀ x₁ k -
      VariationalAnalysis.tikhonovMin f (tikhSeq c p k)‖)]

private lemma limsup_ereal_lt_top_of_eventually_le {g : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, g n ≤ C) :
    Filter.limsup (fun n : ℕ ↦ (g n : EReal)) atTop < ⊤ :=
  (Filter.limsup_le_of_le (h := h.mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)).trans_lt
    (EReal.coe_lt_top C)

private lemma eventually_one_le_log : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with n hn
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    ((Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n)))

private lemma isBigO_sqrt_log_sub_one :
    (fun k : ℕ ↦ Real.sqrt (Real.log ((k - 1 : ℕ) : ℝ))) =O[atTop]
      fun k : ℕ ↦ Real.sqrt (Real.log (k : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 2).mono fun k hk ↦ ?_⟩
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_le : Real.log ((k - 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log hk1_pos (by exact_mod_cast Nat.sub_le k 1)
  rw [one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hlog_le

private lemma eventually_pos_mul_rpow_le_of_isTheta {g : ℕ → ℝ} {γ : ℝ}
    (hθ : g =Θ[atTop] fun k : ℕ ↦ (k : ℝ) ^ γ) (hpos : ∀ᶠ k : ℕ in atTop, 0 < g k) :
    ∃ c₀ > 0, ∀ᶠ k : ℕ in atTop, c₀ * (k : ℝ) ^ γ ≤ g k := by
  obtain ⟨C, hC_pos, hC⟩ := hθ.2.exists_pos
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hpos, hC.bound] with k _ hg hbd
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) γ), Real.norm_of_nonneg hg.le]
    at hbd
  exact (inv_mul_le_iff₀ hC_pos).mpr (by linarith)

private lemma limsup_sum_Icc_div_lt_top {w_term coeff denom : ℕ → ℝ} {k₀ K₁ : ℕ}
    {c₀ C_tot : ℝ} (hk₀ : k₀ ≤ K₁) (hK₁ : 1 ≤ K₁) (hc₀ : 0 < c₀)
    (hle : ∀ k ≥ K₁, c₀ * w_term k ≤ coeff k)
    (hbound : ∀ᶠ n : ℕ in atTop,
      1 ≤ denom n ∧ ∑ k ∈ Finset.Icc K₁ n, coeff k ≤ C_tot * denom n) :
    Filter.limsup (fun n : ℕ ↦
      (((∑ k ∈ Finset.Icc k₀ n, w_term k) / denom n : ℝ) : EReal)) atTop < ⊤ := by
  set C_init : ℝ := ∑ k ∈ Finset.Icc k₀ (K₁ - 1), w_term k
  refine limsup_ereal_lt_top_of_eventually_le (C := max C_init 0 + C_tot / c₀) ?_
  filter_upwards [eventually_ge_atTop K₁, hbound] with n hn ⟨hden1, hsum⟩
  have hsplit : Finset.Icc k₀ n = Finset.Icc k₀ (K₁ - 1) ∪ Finset.Icc K₁ n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc k₀ (K₁ - 1)) (Finset.Icc K₁ n) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by
      simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_eq : ∑ k ∈ Finset.Icc k₀ n, w_term k = C_init + ∑ k ∈ Finset.Icc K₁ n, w_term k := by
    rw [hsplit, Finset.sum_union hdisj]
  have hsum_tail : ∑ k ∈ Finset.Icc K₁ n, w_term k ≤ (C_tot / c₀) * denom n := by
    have h1 : c₀ * ∑ k ∈ Finset.Icc K₁ n, w_term k ≤ C_tot * denom n := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun k hk ↦ hle k (Finset.mem_Icc.mp hk).1).trans hsum
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hc₀).mpr h1
  have hinit_le : C_init ≤ max C_init 0 * denom n :=
    (le_max_left C_init 0).trans (le_mul_of_one_le_right (le_max_right C_init 0) hden1)
  have hden_pos : 0 < denom n := lt_of_lt_of_le zero_lt_one hden1
  exact (div_le_iff₀ hden_pos).mpr (by linarith)

private lemma summable_tikhSeq_pred_rpow_mul {c p γ : ℝ} (hγp : γ - p < -1)
    (M : ℝ) : Summable (fun k : ℕ ↦ (k : ℝ) ^ γ * ((tikhSeq c p (k - 1) / 2) * M)) := by
  have hbig : (fun k : ℕ ↦ (tikhSeq c p (k - 1) / 2) * M) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p) :=
    ((isBigO_rpow_comp_sub (tikhSeq_isBigO c p) 1).const_mul_left (1 / 2)).const_mul_left M
      |>.congr_left fun k ↦ by ring
  exact summable_rpow_mul_of_isBigO_natCast_rpow hbig (by linarith : γ + -p < -1)

end Helpers

/-! ### 2. Shared summability, velocity, and subgradient extraction lemmas -/

section SharedExtraction

private lemma sec3_summability_of_lt_half_p {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → EReal}
    (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p lam delta : ℝ}
    (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (hp1 : 1 < p) (hpq : p ≤ q + 1)
    (hc : 0 < c) (hlam : 0 < lam) (hδ : delta ≤ 0) (hδ0 : delta = 0 → lam < 1)
    (x₀ x₁ : H) {s : ℝ} (hs0 : 1 / 2 < s) (hs1 : s < p / 2) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    let u := sdiSubgrad f α q c p lam delta x
    Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
        ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2) := by
  intro x u; have ⟨xStar, hxStar⟩ := hne
  obtain ⟨hiInf, _, htopStar⟩ := iInf_eq_of_isMinOn hf_prop hxStar; rw [hiInf]
  set a : ℝ := q + 2; set sp : ℝ := c / (2 * α)
  have hs_q : s < (q + 1) / 2 := by linarith
  have hs_pos : 0 < sp := by positivity
  have hs_lt : sp < c / α := div_lt_div_of_pos_left hc (by positivity) (by linarith)
  obtain ⟨K₀, hK₀, hfrom⟩ := sec3Energy_rpow_sum_le_from hf_prop hf_conv hf_lsc hne hq0 hq1 hp1
    hpq hα hc hlam hδ hδ0 hs_q.le (by linarith : 1 + q < a) hs_pos hs_lt x u
    (fun _ hk ↦ sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk)
    (fun _ hk ↦ piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ hk)
  obtain ⟨c_xi, hc_xi, hxi_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Xi_rpow_isTheta_and_pos hlam delta s).1
    ((eventually_ge_atTop 2).mono fun k hk ↦ (sec3Xi_rpow_isTheta_and_pos hlam delta s).2 k hk)
  obtain ⟨c_m, hc_m, hm_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3M_rpow_isTheta_and_pos (q := q) (r := s) (a := a) hlam hδ hs_q.le
      (by linarith : 1 + q < a)).1
    (sec3M_rpow_isTheta_and_pos (q := q) (r := s) (a := a) hlam hδ hs_q.le
      (by linarith : 1 + q < a)).2
  obtain ⟨c_eta, hc_eta, heta_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Eta_rpow_isTheta_and_pos hq0 hq1 hp1 hα c s a).1
    (sec3Eta_rpow_isTheta_and_pos hq0 hq1 hp1 hα c s a).2
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop K₀).and (hxi_lo.and (hm_lo.and heta_lo)))
  obtain ⟨hpos_k, C₂, C₃, hC₂, hC₃, hbound⟩ := hfrom K₁ (hK₁ K₁ le_rfl).1
  have hK₁_3 : 3 ≤ K₁ := hK₀.trans (hK₁ K₁ le_rfl).1
  have hsum_rpow : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 1 - p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsum_S : Summable (sec3S f (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s)
      α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q))) :=
    summable_sec3S_rpow hf_prop hf_conv hf_lsc hne hq1 hp1 hpq hs_q.le (Or.inr hs_q)
      hα hc (by linarith : 0 < a) sp
  set C_rhs : ℝ := C₂ * (∑' k : ℕ, (k : ℝ) ^ (2 * s - 1 - p)) +
    (∑' k : ℕ, ‖sec3S f (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s)
      α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k‖) + C₃
  have hC_rhs_nn : 0 ≤ C_rhs := by
    have ht1 : 0 ≤ ∑' k : ℕ, (k : ℝ) ^ (2 * s - 1 - p) :=
      tsum_nonneg fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
    have ht2 : 0 ≤ ∑' k : ℕ, ‖sec3S f (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s)
        α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k‖ :=
      tsum_nonneg fun k ↦ norm_nonneg _
    dsimp only [C_rhs]; nlinarith
  have hIcc_le : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ s) lam delta k * ‖u k‖ ^ 2 +
        sec3M (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s) lam delta k *
          ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
            (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
              (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal) +
        sec3Eta (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s) α q c p k *
          ‖x k - x (k - 1)‖ ^ 2) ≤ C_rhs := fun n ↦ by
    by_cases hn : n < K₁
    · rw [Finset.Icc_eq_empty_of_lt hn, Finset.sum_empty]; exact hC_rhs_nn
    · have hn_ge : K₁ ≤ n := Nat.le_of_not_lt hn
      have hn_2 : 2 ≤ n + 1 := by omega
      have hnxt := hpos_k (n + 1) (by omega)
      simp only [Nat.add_one_sub_one] at hnxt
      have hx_top_n : f (x (n + 1 - 1)) ≠ ⊤ := by
        rw [Nat.add_one_sub_one]
        exact (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
          (by omega : 2 ≤ n)).1
      have hE_nn := sec3Energy_nonneg hf_prop hf_conv hf_lsc (fun j ↦ a * (j : ℝ) ^ (s - 1))
        (fun j ↦ (j : ℝ) ^ s) α q hc p lam delta x u (k := n + 1) hn_2 hx_top_n
        hnxt.1.le hnxt.2.1.le hnxt.2.2.1.le
      have hdrop : ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ s) lam delta k * ‖u k‖ ^ 2 +
          sec3M (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s) lam delta k *
            ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
              (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
                (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal) +
          sec3Eta (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s) α q c p k *
            ‖x k - x (k - 1)‖ ^ 2) ≤
          ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ s) lam delta k * ‖u k‖ ^ 2 +
            sec3M (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s) lam delta k *
              ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
                (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
                  (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal) +
            sec3N (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s) α q c p
              (fun j ↦ sp / (j : ℝ) ^ (p - q)) k *
              ‖x (k - 1) - VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1))‖ ^ 2 +
            sec3Eta (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s) α q c p k *
              ‖x k - x (k - 1)‖ ^ 2 +
            sec3T (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s) α q c p lam delta k *
              ‖x (k - 1)‖ ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_p := hpos_k k (Finset.mem_Icc.mp hk).1
        have hN := mul_nonneg hk_p.2.2.2.2.2.1.le
          (sq_nonneg ‖x (k - 1) - VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1))‖)
        have hT := mul_nonneg hk_p.2.2.2.2.2.2.2.1.le (sq_nonneg ‖x (k - 1)‖)
        linarith
      have h1 : ∑ k ∈ Finset.Icc K₁ n, (k : ℝ) ^ (2 * s - 1 - p) ≤
          ∑' k : ℕ, (k : ℝ) ^ (2 * s - 1 - p) :=
        hsum_rpow.sum_le_tsum _ fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
      have h2 : ∑ k ∈ Finset.Icc K₁ n, sec3S f (fun j ↦ a * (j : ℝ) ^ (s - 1))
          (fun j ↦ (j : ℝ) ^ s) α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k ≤
          ∑' k : ℕ, ‖sec3S f (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s)
            α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k‖ := by
        calc ∑ k ∈ Finset.Icc K₁ n, sec3S f (fun j ↦ a * (j : ℝ) ^ (s - 1))
              (fun j ↦ (j : ℝ) ^ s) α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k
            ≤ ∑ k ∈ Finset.Icc K₁ n, ‖sec3S f (fun j ↦ a * (j : ℝ) ^ (s - 1))
                (fun j ↦ (j : ℝ) ^ s) α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k‖ :=
              Finset.sum_le_sum fun k _ ↦ Real.le_norm_self _
          _ ≤ _ := hsum_S.norm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
      have hbd := hbound n hn_ge
      nlinarith [hC₂.le]
  have hsum_u : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2) :=
    summable_of_eventually_nonneg_of_sum_Icc_le (K := K₁) (C := C_rhs / c_xi)
      (a := fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2)
      (fun _ _ ↦ by positivity) fun n ↦ (le_div_iff₀' hc_xi).mpr (by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (hIcc_le n)
        have hkk := (Finset.mem_Icc.mp hk).1
        have hkp := hpos_k k hkk
        have hxi := (hK₁ k hkk).2.1
        have hm_nn : 0 ≤ sec3M (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s)
            lam delta k * ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
              (x (k - 1))).toReal - (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
              (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal) :=
          mul_nonneg hkp.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc
            hxStar α q hc p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))
        have heta_nn := mul_nonneg hkp.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖)
        have hxi_mul := mul_le_mul_of_nonneg_right hxi (sq_nonneg ‖u k‖)
        linarith)
  have hsum_v : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) :=
    summable_of_eventually_nonneg_of_sum_Icc_le (K := K₁) (C := C_rhs / c_eta)
      (a := fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2)
      (fun _ _ ↦ by positivity) fun n ↦ (le_div_iff₀' hc_eta).mpr (by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (hIcc_le n)
        have hkk := (Finset.mem_Icc.mp hk).1
        have hkp := hpos_k k hkk
        have heta := (hK₁ k hkk).2.2.2
        have hm_nn : 0 ≤ sec3M (fun j ↦ a * (j : ℝ) ^ (s - 1)) (fun j ↦ (j : ℝ) ^ s)
            lam delta k * ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
              (x (k - 1))).toReal - (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
              (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal) :=
          mul_nonneg hkp.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc
            hxStar α q hc p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))
        have hxi_nn := mul_nonneg hkp.2.2.2.1.le (sq_nonneg ‖u k‖)
        have heta_mul := mul_le_mul_of_nonneg_right heta (sq_nonneg ‖x k - x (k - 1)‖)
        linarith)
  have hsum_fT : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
      ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
        (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
          (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal)) :=
    summable_of_eventually_nonneg_of_sum_Icc_le (K := K₁) (C := C_rhs / c_m)
      (a := fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
        ((VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1)) (x (k - 1))).toReal -
          (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
            (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal))
      (fun k hk ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc p hlam delta x₀ x₁
          (by omega : 2 ≤ k - 1)))
      fun n ↦ (le_div_iff₀' hc_m).mpr (by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (hIcc_le n)
        have hkk := (Finset.mem_Icc.mp hk).1
        have hkp := hpos_k k hkk
        have hm := (hK₁ k hkk).2.2.1
        rw [show 2 * s - 1 + delta = 2 * s + delta - 1 by ring] at hm
        have hgap_nn : 0 ≤ (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
            (x (k - 1))).toReal - (VariationalAnalysis.tikhonovFunc f (tikhSeq c p (k - 1))
            (VariationalAnalysis.tikhonovMin f (tikhSeq c p (k - 1)))).toReal :=
          tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc p hlam delta
            x₀ x₁ (by omega : 2 ≤ k - 1)
        have hxi_nn := mul_nonneg hkp.2.2.2.1.le (sq_nonneg ‖u k‖)
        have heta_nn := mul_nonneg hkp.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖)
        have hm_mul := mul_le_mul_of_nonneg_right hm hgap_nn
        linarith)
  have hsum_rem : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
      ((tikhSeq c p (k - 1) / 2) * ‖xStar‖ ^ 2)) :=
    summable_tikhSeq_pred_rpow_mul (by linarith) (‖xStar‖ ^ 2)
  have hsum_f_pred : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
      ((f (x (k - 1))).toReal - (f xStar).toReal)) := by
    refine Summable.of_norm_bounded_eventually_nat (hsum_fT.add hsum_rem) ?_
    filter_upwards [eventually_ge_atTop 3] with k hk
    have hk1 : 1 ≤ k - 1 := by omega
    have hk2 : 2 ≤ k - 1 := by omega
    have ⟨hx_top, hx_nn⟩ := piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam
      delta x₀ x₁ hk2
    have hle := toReal_sub_toReal_le_tikhonovFunc_sub hf_prop hf_conv hf_lsc hc p hk1 hx_top
      htopStar
    have hpow_nn : 0 ≤ (k : ℝ) ^ (2 * s + delta - 1) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    rw [Real.norm_of_nonneg (mul_nonneg hpow_nn hx_nn), ← mul_add]
    exact mul_le_mul_of_nonneg_left hle hpow_nn
  have hsum_f : Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
      ((f (x k)).toReal - (f xStar).toReal)) := by
    have hshift := (summable_nat_add_iff 1).mpr hsum_f_pred
    simp only [Nat.add_sub_cancel] at hshift
    obtain ⟨C_sh, hC_sh_pos, hC_sh⟩ :=
      (isBigO_natCast_rpow_add 1 (2 * s + delta - 1)).exists_pos
    refine Summable.of_norm_bounded_eventually_nat (hshift.mul_left C_sh) ?_
    filter_upwards [eventually_ge_atTop 2, hC_sh.bound] with k hk hbd
    have hpow_nn : 0 ≤ (k : ℝ) ^ (2 * s + delta - 1) := Real.rpow_nonneg (Nat.cast_nonneg k) _
    have hpow1_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ (2 * s + delta - 1) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [Real.norm_of_nonneg hpow_nn, Real.norm_of_nonneg hpow1_nn] at hbd
    have hf_nn := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta
      x₀ x₁ hk).2
    rw [Real.norm_of_nonneg (mul_nonneg hpow_nn hf_nn), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbd hf_nn
  exact ⟨hsum_f, hsum_v, hsum_u⟩

private lemma vel_isBigO_of_sec3V_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → EReal} {α q c p lam delta a : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hp1 : 1 < p)
    (hpq : p ≤ q + 1) (hc : 0 < c) (hlam : 0 < lam) (x₀ x₁ : H) {w : ℕ → ℝ}
    (hw_nn : ∀ᶠ k : ℕ in atTop, 0 ≤ w k)
    (hx_w : piatrSeq f α q c p lam delta x₀ x₁ =O[atTop] w)
    (hxox_w : (fun k : ℕ ↦ piatrSeq f α q c p lam delta x₀ x₁ k -
      VariationalAnalysis.tikhonovMin f (tikhSeq c p k)) =O[atTop] w)
    (hV_bd : ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      sec3V f (fun j ↦ a * (j : ℝ) ^ ((q + 1) / 2 - 1)) (fun j ↦ (j : ℝ) ^ ((q + 1) / 2))
        c p lam delta (piatrSeq f α q c p lam delta x₀ x₁)
        (sdiSubgrad f α q c p lam delta (piatrSeq f α q c p lam delta x₀ x₁)) (n + 1) ≤
      L * (n : ℝ) ^ (q + 1 - p) * (w n) ^ 2) :
    (fun k : ℕ ↦ piatrSeq f α q c p lam delta x₀ x₁ k -
        piatrSeq f α q c p lam delta x₀ x₁ (k - 1)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) * w k := by
  set x := piatrSeq f α q c p lam delta x₀ x₁; set u := sdiSubgrad f α q c p lam delta x
  set ox := fun k : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
  set r : ℝ := (q + 1) / 2; set e : ℝ := (q + 1 - p) / 2
  obtain ⟨L, hL_pos, hV⟩ := hV_bd
  have hcomb_w : (fun n : ℕ ↦ (a * (n : ℝ) ^ (p / 2 - 1)) • (x n - ox n) +
      (n : ℝ) ^ (p / 2) • (alphaSeq α q n • (x n - x (n - 1)) - tikhSeq c p n • x n)) =O[atTop]
      w := by
    refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt L, ?_⟩
    filter_upwards [eventually_ge_atTop 1, hw_nn, hV] with n hn hwn hVn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpe : (n : ℝ) ^ (-e) * (n : ℝ) ^ r = (n : ℝ) ^ (p / 2) := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [r, e]; ring
    have hpe1 : (n : ℝ) ^ (-e) * (n : ℝ) ^ (r - 1) = (n : ℝ) ^ (p / 2 - 1) := by
      rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [r, e]; ring
    have hsdi := piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ (k := n + 1) (by omega)
    rw [Nat.add_one_sub_one, show n + 1 - 2 = n - 1 by omega] at hsdi
    change x (n + 1) = alphaSeq α q n • (x n - x (n - 1)) - stepSeq lam delta n • u (n + 1) +
      (1 - tikhSeq c p n) • x n at hsdi
    have hV_eq : sec3V f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) c p lam delta x
        u (n + 1) = ‖(a * (n : ℝ) ^ (r - 1)) • (x n - ox n) +
          (n : ℝ) ^ r • (alphaSeq α q n • (x n - x (n - 1)) - tikhSeq c p n • x n)‖ ^ 2 := by
      rw [sec3V_def, Nat.add_one_sub_one]
      congr 2; rw [show x (n + 1) - x n + stepSeq lam delta n • u (n + 1) =
        alphaSeq α q n • (x n - x (n - 1)) - tikhSeq c p n • x n by rw [hsdi]; module]
    have hscaled : (a * (n : ℝ) ^ (p / 2 - 1)) • (x n - ox n) +
        (n : ℝ) ^ (p / 2) • (alphaSeq α q n • (x n - x (n - 1)) - tikhSeq c p n • x n) =
        (n : ℝ) ^ (-e) • ((a * (n : ℝ) ^ (r - 1)) • (x n - ox n) +
          (n : ℝ) ^ r • (alphaSeq α q n • (x n - x (n - 1)) - tikhSeq c p n • x n)) := by
      rw [smul_add, smul_smul, smul_smul, ← hpe, ← hpe1]; module
    have hsq : ‖(n : ℝ) ^ (-e) • ((a * (n : ℝ) ^ (r - 1)) • (x n - ox n) +
        (n : ℝ) ^ r • (alphaSeq α q n • (x n - x (n - 1)) - tikhSeq c p n • x n))‖ ^ 2 ≤
        (Real.sqrt L * w n) ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), mul_pow, ← hV_eq,
        mul_pow, Real.sq_sqrt hL_pos.le]
      have h2e : ((n : ℝ) ^ (-e)) ^ 2 = ((n : ℝ) ^ (q + 1 - p))⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat,
          ← Real.rpow_neg hn_pos.le]; congr 1; dsimp only [e]; ring
      rw [h2e]
      have hdiv := mul_le_mul_of_nonneg_left hVn
        (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le (q + 1 - p)))
      rwa [← mul_assoc, mul_left_comm ((n : ℝ) ^ (q + 1 - p))⁻¹ L,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hn_pos _).ne', mul_one] at hdiv
    have hnorm := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hwn),
      ← hscaled] at hnorm
    rwa [Real.norm_of_nonneg hwn]
  have h1 : (fun n : ℕ ↦ (a * (n : ℝ) ^ (p / 2 - 1)) • (x n - ox n)) =O[atTop] w := by
    have hpow := (isBigO_natCast_rpow_of_le (by linarith : p / 2 - 1 ≤ 0)).const_mul_left a
    have hpow1 : (fun n : ℕ ↦ a * (n : ℝ) ^ (p / 2 - 1)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
      hpow.congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by simp)
    simpa only [smul_eq_mul, one_mul] using hpow1.smul hxox_w
  have h2 : (fun n : ℕ ↦ (n : ℝ) ^ (p / 2) • (tikhSeq c p n • x n)) =O[atTop] w := by
    have hsc : (fun n : ℕ ↦ (n : ℝ) ^ (p / 2) * tikhSeq c p n) =O[atTop]
        fun _ : ℕ ↦ (1 : ℝ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨c, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc ‖(n : ℝ) ^ (p / 2) * tikhSeq c p n‖
          = (n : ℝ) ^ (p / 2) * (c / (n : ℝ) ^ p) := by
            rw [tikhSeq_def, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
              (div_nonneg hc.le (Real.rpow_nonneg hn_pos.le _)))]
        _ = c * ((n : ℝ) ^ (p / 2) / (n : ℝ) ^ p) := by ring
        _ = c * (n : ℝ) ^ (-p / 2) := by
            rw [← Real.rpow_sub hn_pos, show p / 2 - p = -p / 2 by ring]
        _ ≤ c * ‖(1 : ℝ)‖ := by
            rw [norm_one]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos
              (Nat.one_le_cast.mpr hn) (by linarith)) hc.le
    simpa only [smul_eq_mul, one_mul, smul_smul] using hsc.smul hx_w
  have hmain : (fun n : ℕ ↦ ((n : ℝ) ^ (p / 2) * alphaSeq α q n) • (x n - x (n - 1))) =O[atTop]
      w := by
    have hdiff := (hcomb_w.sub h1).add h2
    exact hdiff.congr_left fun n ↦ by module
  obtain ⟨C, hC_pos, hC⟩ := hmain.exists_pos
  refine Asymptotics.isBigO_iff.mpr ⟨2 * C, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hw_nn, hC.bound,
    (tendsto_alphaSeq_one α hq0).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with n hn hwn hbd hα_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpn_pos : 0 < (n : ℝ) ^ (p / 2) := Real.rpow_pos_of_pos hn_pos _
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hpn_pos.le (by linarith)),
    Real.norm_of_nonneg hwn] at hbd
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hwn),
    show (-p / 2 : ℝ) = -(p / 2) by ring, Real.rpow_neg hn_pos.le]
  have h12 : (1 / 2 : ℝ) * (n : ℝ) ^ (p / 2) * ‖x n - x (n - 1)‖ ≤ C * w n := by
    have hmul : (1 / 2 : ℝ) * (n : ℝ) ^ (p / 2) ≤ (n : ℝ) ^ (p / 2) * alphaSeq α q n := by
      nlinarith [hpn_pos.le]
    exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans hbd
  have hdiv := mul_le_mul_of_nonneg_left h12 (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
    hpn_pos)).le
  rw [← mul_assoc, inv_mul_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hpn_pos).ne',
    one_mul] at hdiv
  exact hdiv.trans_eq (by ring)

private lemma sdiSubgrad_isBigO_of_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → EReal} {α q c p lam delta : ℝ} (hq0 : 0 < q) (hp1 : 1 < p)
    (x₀ x₁ : H) {w : ℕ → ℝ} (hw_sub : (fun k : ℕ ↦ w (k - 1)) =O[atTop] w)
    (hx_w : piatrSeq f α q c p lam delta x₀ x₁ =O[atTop] w)
    (hdx : (fun k : ℕ ↦ piatrSeq f α q c p lam delta x₀ x₁ k -
      piatrSeq f α q c p lam delta x₀ x₁ (k - 1)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) * w k) :
    sdiSubgrad f α q c p lam delta (piatrSeq f α q c p lam delta x₀ x₁) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2 - delta) * w k := by
  set x := piatrSeq f α q c p lam delta x₀ x₁; set u := sdiSubgrad f α q c p lam delta x
  have h1 : (fun k : ℕ ↦ alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2))) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) * w k := by
    have hα_bd : (fun k : ℕ ↦ alphaSeq α q (k - 1)) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
      (alphaSeq_isBigO_one α hq0).comp_tendsto (tendsto_sub_atTop_nat 1)
    have hdx_sub : (fun k : ℕ ↦ x (k - 1) - x (k - 2)) =O[atTop]
        fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ (-p / 2) * w (k - 1) :=
      (hdx.comp_tendsto (tendsto_sub_atTop_nat 1)).congr'
        ((eventually_ge_atTop 2).mono fun k hk ↦ by
          dsimp only [Function.comp_apply]; rw [show k - 1 - 1 = k - 2 by omega])
        EventuallyEq.rfl
    have hwt : (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ (-p / 2) * w (k - 1)) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) * w k :=
      (isBigO_natCast_sub_rpow 1 (-p / 2)).mul hw_sub
    simpa only [smul_eq_mul, one_mul] using hα_bd.smul (hdx_sub.trans hwt)
  have h2 : (fun k : ℕ ↦ tikhSeq c p (k - 1) • x (k - 1)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) * w k := by
    have htikh : (fun k : ℕ ↦ tikhSeq c p (k - 1)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) :=
      (isBigO_rpow_comp_sub (tikhSeq_isBigO c p) 1).trans
        (isBigO_natCast_rpow_of_le (by linarith : -p ≤ -p / 2))
    exact htikh.smul ((hx_w.comp_tendsto (tendsto_sub_atTop_nat 1)).trans hw_sub)
  have hnum : (fun k : ℕ ↦ alphaSeq α q (k - 1) • (x (k - 1) - x (k - 2)) - (x k - x (k - 1)) -
      tikhSeq c p (k - 1) • x (k - 1)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) * w k :=
    (h1.sub hdx).sub h2
  have hinv : (fun k : ℕ ↦ (stepSeq lam delta (k - 1))⁻¹) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-delta) := by
    refine ((isBigO_natCast_sub_rpow 1 (-delta)).const_mul_left lam⁻¹).congr'
      ((eventually_ge_atTop 2).mono fun k hk ↦ ?_) EventuallyEq.rfl
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only; rw [stepSeq_def, mul_inv, ← Real.rpow_neg hk1_pos.le]
  refine (hinv.smul hnum).congr' (Eventually.of_forall fun k ↦ ?_)
    ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  · dsimp only [u]; rw [sdiSubgrad_def]; congr 1; module
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    dsimp only; rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_add hk_pos,
      show -delta + -p / 2 = -p / 2 - delta by ring]

end SharedExtraction

/-! ### 3. Main strong convergence rates theorems -/

section MainTheorems

/-- Strong convergence rates, weighted summability, and polynomial ergodic bounds for (PIATR)
in the subcritical regime $1 < p < q + 1$. -/
theorem strong_convergence_rates_subcritical
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty)
    {α q c p lam delta : ℝ} (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (hp1 : 1 < p)
    (hc : 0 < c) (hlam : 0 < lam) (hδ : delta ≤ 0) (hδ0 : delta = 0 → lam < 1)
    (hpq : p < q + 1) (x₀ x₁ : H) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    let u := sdiSubgrad f α q c p lam delta x
    let ox := fun k : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
    let fT := fun k : ℕ ↦ VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
    Bornology.IsBounded (Set.range x) ∧
      (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-p - delta)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p / 2)) ∧
      u =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p / 2 - delta)) ∧
      (∀ s : ℝ, 1 / 2 < s → s < p / 2 →
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
            ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2)) ∧
      Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal)) /
        (n : ℝ) ^ (q + 1 - p) : ℝ) : EReal)) atTop < ⊤ ∧
      Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) /
        (n : ℝ) ^ (q + 1 - p) : ℝ) : EReal)) atTop < ⊤ ∧
      Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 2 n,
          (k : ℝ) ^ (q + 1 + 2 * delta) * ‖u k‖ ^ 2) /
        (n : ℝ) ^ (q + 1 - p) : ℝ) : EReal)) atTop < ⊤ := by
  intro x u ox fT; have ⟨xStar, hxStar⟩ := hne
  obtain ⟨hiInf, _, htopStar⟩ := iInf_eq_of_isMinOn hf_prop hxStar
  set r : ℝ := (q + 1) / 2; set a : ℝ := q + 2; set sp : ℝ := c / (2 * α)
  have hs_pos : 0 < sp := by positivity
  have hs_lt : sp < c / α := div_lt_div_of_pos_left hc (by positivity) (by linarith)
  obtain ⟨K₀, hK₀, hfrom⟩ := sec3Energy_rpow_sum_le_from hf_prop hf_conv hf_lsc hne hq0 hq1 hp1
    hpq.le hα hc hlam hδ hδ0 le_rfl (by linarith : 1 + q < a) hs_pos hs_lt x u
    (fun _ hk ↦ sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk)
    (fun _ hk ↦ piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ hk)
  obtain ⟨c_sig, hc_sig, hsig_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Sigma_rpow_isTheta_and_pos hq0 (by linarith : 0 < p) hc hδ hδ0 α r a).1
    (sec3Sigma_rpow_isTheta_and_pos hq0 (by linarith : 0 < p) hc hδ hδ0 α r a).2
  obtain ⟨c_mu, hc_mu, hmu_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Mu_rpow_isTheta hlam delta r)
    ((eventually_ge_atTop 2).mono fun _ hk ↦ sec3Mu_rpow_pos hlam delta r hk)
  obtain ⟨c_xi, hc_xi, hxi_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Xi_rpow_isTheta_and_pos hlam delta r).1
    ((eventually_ge_atTop 2).mono fun k hk ↦ (sec3Xi_rpow_isTheta_and_pos hlam delta r).2 k hk)
  obtain ⟨c_m, hc_m, hm_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3M_rpow_isTheta_and_pos (q := q) (r := r) (a := a) hlam hδ le_rfl
      (by linarith : 1 + q < a)).1
    (sec3M_rpow_isTheta_and_pos (q := q) (r := r) (a := a) hlam hδ le_rfl
      (by linarith : 1 + q < a)).2
  obtain ⟨c_eta, hc_eta, heta_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Eta_rpow_isTheta_and_pos hq0 hq1 hp1 hα c r a).1
    (sec3Eta_rpow_isTheta_and_pos hq0 hq1 hp1 hα c r a).2
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop K₀).and (hsig_lo.and (hmu_lo.and (hxi_lo.and (hm_lo.and heta_lo)))))
  obtain ⟨hpos_k, C₂, C₃, hC₂, hC₃, hbound⟩ := hfrom K₁ (hK₁ K₁ le_rfl).1
  have hK₁_3 : 3 ≤ K₁ := hK₀.trans (hK₁ K₁ le_rfl).1
  obtain ⟨Csum, hCsum, hIcc_rpow⟩ :=
    sum_Icc_natCast_rpow_le (by dsimp only [r]; linarith : -1 < 2 * r - 1 - p) (by omega : 1 ≤ K₁)
  have hsum_S : Summable (sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
      α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q))) :=
    summable_sec3S_rpow hf_prop hf_conv hf_lsc hne hq1 hp1 hpq.le le_rfl (Or.inl hpq)
      hα hc (by linarith : 0 < a) sp
  set C_S : ℝ := ∑' k : ℕ, ‖sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
    α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k‖
  set L : ℝ := C₂ * Csum + C_S + C₃
  have hL_pos : 0 < L := by
    have hCS_nn : 0 ≤ C_S := tsum_nonneg fun _ ↦ norm_nonneg _
    dsimp only [L]; nlinarith
  have hmaster_bd : ∀ n ≥ K₁, sec3Energy f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
      α q c p lam delta x u (n + 1) +
      ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
        sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
        sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
          ‖x k - x (k - 1)‖ ^ 2) ≤ L * (n : ℝ) ^ (q + 1 - p) := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ (q + 1 - p) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by linarith)
    have hdrop : ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
          sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
            ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
          sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
            ‖x k - x (k - 1)‖ ^ 2) ≤
        ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
          sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
            ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
          sec3N (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
            (fun j ↦ sp / (j : ℝ) ^ (p - q)) k * ‖x (k - 1) - ox (k - 1)‖ ^ 2 +
          sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
            ‖x k - x (k - 1)‖ ^ 2 +
          sec3T (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam delta k *
            ‖x (k - 1)‖ ^ 2) := Finset.sum_le_sum fun k hk ↦ by
      have hk_ge := (Finset.mem_Icc.mp hk).1
      have hk_p := hpos_k k hk_ge
      linarith [mul_nonneg hk_p.2.2.2.2.2.1.le (sq_nonneg ‖x (k - 1) - ox (k - 1)‖),
        mul_nonneg hk_p.2.2.2.2.2.2.2.1.le (sq_nonneg ‖x (k - 1)‖)]
    have hS_le : ∑ k ∈ Finset.Icc K₁ n, sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1))
        (fun j ↦ (j : ℝ) ^ r) α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k ≤ C_S :=
      (Finset.sum_le_sum fun k _ ↦ Real.le_norm_self _).trans
        (hsum_S.norm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _)
    have hrpow_n := hIcc_rpow n
    rw [show 2 * r - 1 - p + 1 = q + 1 - p by dsimp only [r]; ring] at hrpow_n
    have hCS_nn : 0 ≤ C_S := tsum_nonneg fun _ ↦ norm_nonneg _
    have hbd := hbound n hn
    have hconst : C_S + C₃ ≤ (C_S + C₃) * (n : ℝ) ^ (q + 1 - p) :=
      le_mul_of_one_le_right (add_nonneg hCS_nn hC₃.le) hn1
    dsimp only [L]; nlinarith [hC₂.le]
  have hsum_nn : ∀ n ≥ K₁, 0 ≤ ∑ k ∈ Finset.Icc K₁ n,
      (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
        sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
        sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
          ‖x k - x (k - 1)‖ ^ 2) := fun n hn ↦ Finset.sum_nonneg fun k hk ↦ by
    have hk_ge := (Finset.mem_Icc.mp hk).1
    have hk_p := hpos_k k hk_ge
    exact add_nonneg (add_nonneg (mul_nonneg hk_p.2.2.2.1.le (sq_nonneg ‖u k‖))
      (mul_nonneg hk_p.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc
        p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))))
      (mul_nonneg hk_p.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖))
  have hE_le : ∀ n ≥ K₁, sec3Energy f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
      α q c p lam delta x u (n + 1) ≤ L * (n : ℝ) ^ (q + 1 - p) := fun n hn ↦ by
    linarith [hmaster_bd n hn, hsum_nn n hn]
  have hcomp : ∀ n ≥ K₁,
      sec3Mu (fun j ↦ (j : ℝ) ^ r) lam delta n * ((fT n (x n)).toReal - (fT n (ox n)).toReal) ≤
          L * (n : ℝ) ^ (q + 1 - p) ∧
        sec3V f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) c p lam delta x u
          (n + 1) ≤ L * (n : ℝ) ^ (q + 1 - p) ∧
        sec3Sigma (fun j ↦ (j : ℝ) ^ r) (fun j ↦ a * (j : ℝ) ^ (r - 1)) α q c p lam delta n *
          ‖x n‖ ^ 2 ≤ L * (n : ℝ) ^ (q + 1 - p) := fun n hn ↦ by
    have hnxt := hpos_k (n + 1) (by omega); simp only [Nat.add_one_sub_one] at hnxt
    have hc_le := sec3Energy_components_le hf_prop hf_conv hf_lsc (fun j ↦ a * (j : ℝ) ^ (r - 1))
      (fun j ↦ (j : ℝ) ^ r) α q hc p lam delta x u (by omega : 2 ≤ n + 1)
      (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ n)).1 hnxt.1.le hnxt.2.1.le hnxt.2.2.1.le
    simp only [Nat.add_one_sub_one] at hc_le
    have hE := hE_le n hn
    exact ⟨hc_le.2.1.trans hE, hc_le.2.2.1.trans hE, hc_le.2.2.2.2.trans hE⟩
  have hx_bigO_one : x =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨Real.sqrt (L / c_sig), ?_⟩
    filter_upwards [eventually_ge_atTop K₁] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow_pos : 0 < (n : ℝ) ^ (q + 1 - p) := Real.rpow_pos_of_pos hn_pos _
    have hsig_n := (hK₁ n hn).2.1
    rw [show 2 * r - p = q + 1 - p by dsimp only [r]; ring] at hsig_n
    have hmul : c_sig * (n : ℝ) ^ (q + 1 - p) * ‖x n‖ ^ 2 ≤ L * (n : ℝ) ^ (q + 1 - p) :=
      (mul_le_mul_of_nonneg_right hsig_n (sq_nonneg ‖x n‖)).trans (hcomp n hn).2.2
    have hsq : ‖x n‖ ^ 2 ≤ L / c_sig := (le_div_iff₀' hc_sig).mpr
      (le_of_mul_le_mul_right (by linarith) hpow_pos)
    rw [norm_one, mul_one]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    obtain ⟨M, hM⟩ := isBigO_one_nat_iff_bddAbove.mp hx_bigO_one
    exact isBounded_iff_forall_norm_le.mpr ⟨M, fun _ ⟨k, hk⟩ ↦ hk ▸ hM k⟩
  have hf_bigO : (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p - delta) := by
    rw [hiInf]
    have hfT_bigO : (fun n : ℕ ↦ (fT n (x n)).toReal - (fT n (ox n)).toReal) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-p - delta) := by
      refine Asymptotics.isBigO_iff.mpr ⟨L / c_mu, ?_⟩
      filter_upwards [eventually_ge_atTop K₁] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hgap_nn := tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc p hlam delta
        x₀ x₁ (by omega : 2 ≤ n)
      have hmu_n := (hK₁ n hn).2.2.1
      rw [show 2 * r + delta = q + 1 + delta by dsimp only [r]; ring] at hmu_n
      have hmul : c_mu * (n : ℝ) ^ (q + 1 + delta) * ((fT n (x n)).toReal - (fT n (ox n)).toReal) ≤
          L * (n : ℝ) ^ (q + 1 - p) :=
        (mul_le_mul_of_nonneg_right hmu_n hgap_nn).trans (hcomp n hn).1
      have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hc_mu (Real.rpow_pos_of_pos hn_pos
        (q + 1 + delta))).le
      have hLHS : c_mu * (n : ℝ) ^ (q + 1 + delta) * ((fT n (x n)).toReal -
          (fT n (ox n)).toReal) / (c_mu * (n : ℝ) ^ (q + 1 + delta)) =
          (fT n (x n)).toReal - (fT n (ox n)).toReal := by
        field_simp [hc_mu.ne', (Real.rpow_pos_of_pos hn_pos (q + 1 + delta)).ne']
      have hRHS : L * (n : ℝ) ^ (q + 1 - p) / (c_mu * (n : ℝ) ^ (q + 1 + delta)) =
          (L / c_mu) * (n : ℝ) ^ (-p - delta) := by
        rw [div_mul_eq_div_div_swap, mul_div_assoc, ← Real.rpow_sub hn_pos,
          show (q + 1 - p) - (q + 1 + delta) = -p - delta by ring]
        ring
      rw [hLHS, hRHS] at hdiv
      rwa [Real.norm_of_nonneg hgap_nn, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    have hrem_bigO : (fun n : ℕ ↦ (tikhSeq c p n / 2) * ‖xStar‖ ^ 2) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-p - delta) :=
      (((tikhSeq_isBigO c p).const_mul_left (1 / 2)).const_mul_left (‖xStar‖ ^ 2)).congr_left
        (fun n ↦ by ring) |>.trans (isBigO_natCast_rpow_of_le (by linarith))
    obtain ⟨C_f, hC_f⟩ := (hfT_bigO.add hrem_bigO).bound
    refine Asymptotics.isBigO_iff.mpr ⟨C_f, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hC_f] with n hn hbd
    have ⟨hx_top, hx_nn⟩ := piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam
      delta x₀ x₁ hn
    have hle := toReal_sub_toReal_le_tikhonovFunc_sub hf_prop hf_conv hf_lsc hc p (by omega : 1 ≤ n)
      hx_top htopStar
    have hsum_nn' : 0 ≤ (fT n (x n)).toReal - (fT n (ox n)).toReal +
        (tikhSeq c p n / 2) * ‖xStar‖ ^ 2 := hx_nn.trans hle
    rw [Real.norm_of_nonneg hx_nn]
    exact hle.trans (by simpa only [Real.norm_of_nonneg hsum_nn'] using hbd)
  have hxox_bigO : (fun k : ℕ ↦ x k - ox k) =O[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    obtain ⟨M, hM⟩ := isBigO_one_nat_iff_bddAbove.mp hx_bigO_one
    refine Asymptotics.isBigO_iff.mpr ⟨M + ‖xStar‖, (eventually_ge_atTop 1).mono fun k hk ↦ ?_⟩
    rw [norm_one, mul_one]
    exact (norm_sub_le (x k) (ox k)).trans (add_le_add (hM k)
      (norm_tikhonovMin_tikhSeq_le_of_isMinOn hf_prop hf_conv hf_lsc hc p hk hxStar))
  have hdx_bigO : (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) :=
    (vel_isBigO_of_sec3V_le hq0 hq1 hp1 hpq.le hc hlam x₀ x₁
      (Eventually.of_forall fun _ ↦ zero_le_one) hx_bigO_one hxox_bigO
      ⟨L, hL_pos, (eventually_ge_atTop K₁).mono fun n hn ↦ by
        simpa only [one_pow, mul_one] using (hcomp n hn).2.1⟩).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  have hu_bigO : u =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ (-p / 2 - delta) :=
    (sdiSubgrad_isBigO_of_diff hq0 hp1 x₀ x₁ (Asymptotics.isBigO_refl _ atTop) hx_bigO_one
      (hdx_bigO.congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ (mul_one _).symm))).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)
  have hs_all : ∀ s : ℝ, 1 / 2 < s → s < p / 2 →
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
          ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2) := fun s hs0 hs1 ↦
    sec3_summability_of_lt_half_p hf_prop hf_conv hf_lsc hne hα hq0 hq1 hp1 hpq.le hc hlam hδ hδ0
      x₀ x₁ hs0 hs1
  have hsum_diss : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) ^ (q + 1 - p) ∧
      ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
        sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
        sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
          ‖x k - x (k - 1)‖ ^ 2) ≤ L * (n : ℝ) ^ (q + 1 - p) := by
    filter_upwards [eventually_ge_atTop K₁] with n hn
    have hnxt := hpos_k (n + 1) (by omega); simp only [Nat.add_one_sub_one] at hnxt
    have hx_top_n : f (x (n + 1 - 1)) ≠ ⊤ := by
      rw [Nat.add_one_sub_one]
      exact (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ n)).1
    have hE_nn := sec3Energy_nonneg hf_prop hf_conv hf_lsc (fun j ↦ a * (j : ℝ) ^ (r - 1))
      (fun j ↦ (j : ℝ) ^ r) α q hc p lam delta x u (k := n + 1) (by omega : 2 ≤ n + 1)
      hx_top_n hnxt.1.le hnxt.2.1.le hnxt.2.2.1.le
    exact ⟨Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by linarith),
      by linarith [hmaster_bd n hn]⟩
  have herg1 : Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
        ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal)) /
      (n : ℝ) ^ (q + 1 - p) : ℝ) : EReal)) atTop < ⊤ :=
    limsup_sum_Icc_div_lt_top (K₁ := K₁) hK₁_3 (by omega) hc_m (fun k hk ↦ by
      have hk_p := hpos_k k hk
      have hxi_nn := mul_nonneg hk_p.2.2.2.1.le (sq_nonneg ‖u k‖)
      have heta_nn := mul_nonneg hk_p.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖)
      have hgap_nn := tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc p hlam delta
        x₀ x₁ (by omega : 2 ≤ k - 1)
      have hm_k := (hK₁ k hk).2.2.2.2.1
      rw [show 2 * r - 1 + delta = q + delta by dsimp only [r]; ring] at hm_k
      linarith [mul_le_mul_of_nonneg_right hm_k hgap_nn]) hsum_diss
  have herg2 : Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) /
      (n : ℝ) ^ (q + 1 - p) : ℝ) : EReal)) atTop < ⊤ :=
    limsup_sum_Icc_div_lt_top (K₁ := K₁) (by omega) (by omega) hc_eta (fun k hk ↦ by
      have hk_p := hpos_k k hk
      have hxi_nn := mul_nonneg hk_p.2.2.2.1.le (sq_nonneg ‖u k‖)
      have hm_nn := mul_nonneg hk_p.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc
        hxStar α q hc p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))
      have heta_k := (hK₁ k hk).2.2.2.2.2
      rw [show 2 * r - q = 1 by dsimp only [r]; ring, Real.rpow_one] at heta_k
      linarith [mul_le_mul_of_nonneg_right heta_k (sq_nonneg ‖x k - x (k - 1)‖)]) hsum_diss
  have herg3 : Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 2 n,
        (k : ℝ) ^ (q + 1 + 2 * delta) * ‖u k‖ ^ 2) /
      (n : ℝ) ^ (q + 1 - p) : ℝ) : EReal)) atTop < ⊤ :=
    limsup_sum_Icc_div_lt_top (K₁ := K₁) (by omega) (by omega) hc_xi (fun k hk ↦ by
      have hk_p := hpos_k k hk
      have hm_nn := mul_nonneg hk_p.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc
        hxStar α q hc p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))
      have heta_nn := mul_nonneg hk_p.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖)
      have hxi_k := (hK₁ k hk).2.2.2.1
      rw [show 2 * r + 2 * delta = q + 1 + 2 * delta by dsimp only [r]; ring] at hxi_k
      linarith [mul_le_mul_of_nonneg_right hxi_k (sq_nonneg ‖u k‖)]) hsum_diss
  exact ⟨hx_bdd, hf_bigO, hdx_bigO, hu_bigO, hs_all, herg1, herg2, herg3⟩

/-- Strong convergence rates, weighted summability, and logarithmic ergodic bounds for (PIATR)
in the critical regime $p = q + 1$. -/
theorem strong_convergence_rates_critical
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty)
    {α q c p lam delta : ℝ} (hα : 0 < α) (hq0 : 0 < q) (hq1 : q < 1) (hp1 : 1 < p)
    (hc : 0 < c) (hlam : 0 < lam) (hδ : delta ≤ 0) (hδ0 : delta = 0 → lam < 1)
    (hp_crit : p = q + 1) (x₀ x₁ : H) :
    let x := piatrSeq f α q c p lam delta x₀ x₁
    let u := sdiSubgrad f α q c p lam delta x
    let ox := fun k : ℕ ↦ VariationalAnalysis.tikhonovMin f (tikhSeq c p k)
    let fT := fun k : ℕ ↦ VariationalAnalysis.tikhonovFunc f (tikhSeq c p k)
    (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-p - delta) * Real.log (k : ℝ)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) * Real.sqrt (Real.log (k : ℝ))) ∧
      u =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-p / 2 - delta) * Real.sqrt (Real.log (k : ℝ))) ∧
      (∀ s : ℝ, 1 / 2 < s → s < p / 2 →
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
            ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2)) ∧
      Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal)) /
        Real.log (n : ℝ) : ℝ) : EReal)) atTop < ⊤ ∧
      Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) /
        Real.log (n : ℝ) : ℝ) : EReal)) atTop < ⊤ ∧
      Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 2 n,
          (k : ℝ) ^ (q + 1 + 2 * delta) * ‖u k‖ ^ 2) /
        Real.log (n : ℝ) : ℝ) : EReal)) atTop < ⊤ ∧
      (delta < 0 → Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
          ((f (x (k - 1))).toReal - (⨅ z : H, f z).toReal)) /
        Real.log (n : ℝ) : ℝ) : EReal)) atTop < ⊤) := by
  intro x u ox fT; have ⟨xStar, hxStar⟩ := hne
  obtain ⟨hiInf, _, htopStar⟩ := iInf_eq_of_isMinOn hf_prop hxStar
  set r : ℝ := (q + 1) / 2; set a : ℝ := q + 2; set sp : ℝ := c / (2 * α)
  have hs_pos : 0 < sp := by positivity
  have hs_lt : sp < c / α := div_lt_div_of_pos_left hc (by positivity) (by linarith)
  obtain ⟨K₀, hK₀, hfrom⟩ := sec3Energy_rpow_sum_le_from hf_prop hf_conv hf_lsc hne hq0 hq1 hp1
    hp_crit.le hα hc hlam hδ hδ0 le_rfl (by linarith : 1 + q < a) hs_pos hs_lt x u
    (fun _ hk ↦ sdiSubgrad_mem_subdifferential hf_prop hf_conv hf_lsc α q c p hlam delta x₀ x₁ hk)
    (fun _ hk ↦ piatrSeq_eq_sdi f α q c p hlam delta x₀ x₁ hk)
  obtain ⟨c_nu, hc_nu, hnu_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Nu_rpow_isTheta_and_pos (a := a) hq1 hp1 hα (by linarith : 0 < a) c r).1
    (sec3Nu_rpow_isTheta_and_pos (a := a) hq1 hp1 hα (by linarith : 0 < a) c r).2
  obtain ⟨c_sig, hc_sig, hsig_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Sigma_rpow_isTheta_and_pos hq0 (by linarith : 0 < p) hc hδ hδ0 α r a).1
    (sec3Sigma_rpow_isTheta_and_pos hq0 (by linarith : 0 < p) hc hδ hδ0 α r a).2
  obtain ⟨c_mu, hc_mu, hmu_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Mu_rpow_isTheta hlam delta r)
    ((eventually_ge_atTop 2).mono fun _ hk ↦ sec3Mu_rpow_pos hlam delta r hk)
  obtain ⟨c_xi, hc_xi, hxi_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Xi_rpow_isTheta_and_pos hlam delta r).1
    ((eventually_ge_atTop 2).mono fun k hk ↦ (sec3Xi_rpow_isTheta_and_pos hlam delta r).2 k hk)
  obtain ⟨c_m, hc_m, hm_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3M_rpow_isTheta_and_pos (q := q) (r := r) (a := a) hlam hδ le_rfl
      (by linarith : 1 + q < a)).1
    (sec3M_rpow_isTheta_and_pos (q := q) (r := r) (a := a) hlam hδ le_rfl
      (by linarith : 1 + q < a)).2
  obtain ⟨c_eta, hc_eta, heta_lo⟩ := eventually_pos_mul_rpow_le_of_isTheta
    (sec3Eta_rpow_isTheta_and_pos hq0 hq1 hp1 hα c r a).1
    (sec3Eta_rpow_isTheta_and_pos hq0 hq1 hp1 hα c r a).2
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((eventually_ge_atTop K₀).and
    (hnu_lo.and (hsig_lo.and (hmu_lo.and (hxi_lo.and (hm_lo.and heta_lo))))))
  obtain ⟨hpos_k, C₂, C₃, hC₂, hC₃, hbound⟩ := hfrom K₁ (hK₁ K₁ le_rfl).1
  have hK₁_3 : 3 ≤ K₁ := hK₀.trans (hK₁ K₁ le_rfl).1
  have hS_crit : sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
      (fun j ↦ sp / (j : ℝ) ^ (p - q)) =O[atTop] fun k : ℕ ↦ (k : ℝ)⁻¹ :=
    sec3S_rpow_crit_isBigO hf_prop hf_conv hf_lsc hne hq0 hq1 hp_crit rfl hα hc
      (by linarith : 0 < a) sp
  obtain ⟨C_S, hC_S_pos, hC_S⟩ := (isBigO_nat_iff_exists_pos (K := 1) (fun _ hk ↦
    inv_pos.mpr (Nat.cast_pos.mpr hk))).mp hS_crit
  set L : ℝ := 2 * (C₂ + C_S) + C₃
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hmaster_bd : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) ∧
      sec3Energy f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam delta x u
        (n + 1) +
        ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
          sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
            ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
          sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
            ‖x k - x (k - 1)‖ ^ 2) ≤ L * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop K₁, eventually_one_le_log] with n hn hlog1
    have hdrop : ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
          sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
            ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
          sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
            ‖x k - x (k - 1)‖ ^ 2) ≤
        ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
          sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
            ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
          sec3N (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
            (fun j ↦ sp / (j : ℝ) ^ (p - q)) k * ‖x (k - 1) - ox (k - 1)‖ ^ 2 +
          sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
            ‖x k - x (k - 1)‖ ^ 2 +
          sec3T (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam delta k *
            ‖x (k - 1)‖ ^ 2) := Finset.sum_le_sum fun k hk ↦ by
      have hk_ge := (Finset.mem_Icc.mp hk).1
      have hk_p := hpos_k k hk_ge
      linarith [mul_nonneg hk_p.2.2.2.2.2.1.le (sq_nonneg ‖x (k - 1) - ox (k - 1)‖),
        mul_nonneg hk_p.2.2.2.2.2.2.2.1.le (sq_nonneg ‖x (k - 1)‖)]
    have hinv_sum : ∑ k ∈ Finset.Icc K₁ n, (k : ℝ) ^ (2 * r - 1 - p) ≤
        1 + Real.log (n : ℝ) := by
      have hsub : ∑ k ∈ Finset.Icc K₁ n, (k : ℝ) ^ (2 * r - 1 - p) ≤
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
          fun _ _ _ ↦ by positivity).trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [show 2 * r - 1 - p = -1 by dsimp only [r]; linarith,
          Real.rpow_neg (Nat.cast_nonneg k), Real.rpow_one]
      exact hsub.trans (sum_Icc_one_inv_le n)
    have hS_sum : ∑ k ∈ Finset.Icc K₁ n, sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1))
        (fun j ↦ (j : ℝ) ^ r) α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k ≤
        C_S * (1 + Real.log (n : ℝ)) := by
      calc ∑ k ∈ Finset.Icc K₁ n, sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1))
            (fun j ↦ (j : ℝ) ^ r) α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k
          ≤ ∑ k ∈ Finset.Icc K₁ n, C_S * (k : ℝ)⁻¹ := Finset.sum_le_sum fun k hk ↦
            (Real.le_norm_self _).trans (hC_S k (by have := (Finset.mem_Icc.mp hk).1; omega))
        _ = C_S * ∑ k ∈ Finset.Icc K₁ n, (k : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ C_S * (1 + Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
              fun _ _ _ ↦ by positivity).trans (sum_Icc_one_inv_le n)) hC_S_pos.le
    have h1log : 1 + Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
    have hC3log : C₃ ≤ C₃ * Real.log (n : ℝ) := le_mul_of_one_le_right hC₃.le hlog1
    have hE_add := add_le_add (le_refl (sec3Energy f (fun j ↦ a * (j : ℝ) ^ (r - 1))
      (fun j ↦ (j : ℝ) ^ r) α q c p lam delta x u (n + 1))) hdrop
    have h_bd : sec3Energy f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam
        delta x u (n + 1) +
        ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
          sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
            ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
          sec3N (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p
            (fun j ↦ sp / (j : ℝ) ^ (p - q)) k * ‖x (k - 1) - ox (k - 1)‖ ^ 2 +
          sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
            ‖x k - x (k - 1)‖ ^ 2 +
          sec3T (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p lam delta k *
            ‖x (k - 1)‖ ^ 2) ≤
        C₂ * ∑ k ∈ Finset.Icc K₁ n, (k : ℝ) ^ (2 * r - 1 - p) +
          ∑ k ∈ Finset.Icc K₁ n, sec3S f (fun j ↦ a * (j : ℝ) ^ (r - 1))
            (fun j ↦ (j : ℝ) ^ r) α q c p (fun j ↦ sp / (j : ℝ) ^ (p - q)) k + C₃ :=
      hbound n hn
    have h_rhs1 := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hinv_sum hC₂.le) hS_sum)
      (le_refl C₃)
    have h_rhs2 : C₂ * (1 + Real.log (n : ℝ)) + C_S * (1 + Real.log (n : ℝ)) + C₃ ≤
        L * Real.log (n : ℝ) := by
      dsimp only [L]
      nlinarith [mul_le_mul_of_nonneg_left h1log hC₂.le,
        mul_le_mul_of_nonneg_left h1log hC_S_pos.le]
    exact ⟨hlog1, hE_add.trans (h_bd.trans (h_rhs1.trans h_rhs2))⟩
  have hsum_nn : ∀ n ≥ K₁, 0 ≤ ∑ k ∈ Finset.Icc K₁ n,
      (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
        sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
        sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
          ‖x k - x (k - 1)‖ ^ 2) := fun n hn ↦ Finset.sum_nonneg fun k hk ↦ by
    have hk_ge := (Finset.mem_Icc.mp hk).1
    have hk_p := hpos_k k hk_ge
    exact add_nonneg (add_nonneg (mul_nonneg hk_p.2.2.2.1.le (sq_nonneg ‖u k‖))
      (mul_nonneg hk_p.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc
        p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))))
      (mul_nonneg hk_p.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖))
  have hcomp : ∀ᶠ n : ℕ in atTop,
      sec3Mu (fun j ↦ (j : ℝ) ^ r) lam delta n * ((fT n (x n)).toReal - (fT n (ox n)).toReal) ≤
          L * Real.log (n : ℝ) ∧
        sec3V f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) c p lam delta x u
          (n + 1) ≤ L * Real.log (n : ℝ) ∧
        sec3Nu (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p n *
          ‖x n - ox n‖ ^ 2 ≤ L * Real.log (n : ℝ) ∧
        sec3Sigma (fun j ↦ (j : ℝ) ^ r) (fun j ↦ a * (j : ℝ) ^ (r - 1)) α q c p lam delta n *
          ‖x n‖ ^ 2 ≤ L * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop K₁, hmaster_bd] with n hn ⟨_, hmb⟩
    have hnxt := hpos_k (n + 1) (by omega); simp only [Nat.add_one_sub_one] at hnxt
    have hc_le := sec3Energy_components_le hf_prop hf_conv hf_lsc (fun j ↦ a * (j : ℝ) ^ (r - 1))
      (fun j ↦ (j : ℝ) ^ r) α q hc p lam delta x u (by omega : 2 ≤ n + 1)
      (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ n)).1 hnxt.1.le hnxt.2.1.le hnxt.2.2.1.le
    simp only [Nat.add_one_sub_one] at hc_le
    have hE : sec3Energy f (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r)
        α q c p lam delta x u (n + 1) ≤ L * Real.log (n : ℝ) := by linarith [hsum_nn n hn]
    exact ⟨hc_le.2.1.trans hE, hc_le.2.2.1.trans hE, hc_le.2.2.2.1.trans hE, hc_le.2.2.2.2.trans hE⟩
  have hf_bigO : (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p - delta) * Real.log (k : ℝ) := by
    rw [hiInf]
    have hfT_bigO : (fun n : ℕ ↦ (fT n (x n)).toReal - (fT n (ox n)).toReal) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-p - delta) * Real.log (n : ℝ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨L / c_mu, ?_⟩
      filter_upwards [eventually_ge_atTop K₁, eventually_one_le_log, hcomp] with n hn hlog1 hc_n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hgap_nn := tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc p hlam delta
        x₀ x₁ (by omega : 2 ≤ n)
      have hmu_n := (hK₁ n hn).2.2.2.1
      rw [show 2 * r + delta = p + delta by dsimp only [r]; linarith] at hmu_n
      have hmul : c_mu * (n : ℝ) ^ (p + delta) * ((fT n (x n)).toReal - (fT n (ox n)).toReal) ≤
          L * Real.log (n : ℝ) := (mul_le_mul_of_nonneg_right hmu_n hgap_nn).trans hc_n.1
      have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hc_mu (Real.rpow_pos_of_pos hn_pos
        (p + delta))).le
      have hLHS : c_mu * (n : ℝ) ^ (p + delta) * ((fT n (x n)).toReal - (fT n (ox n)).toReal) /
          (c_mu * (n : ℝ) ^ (p + delta)) = (fT n (x n)).toReal - (fT n (ox n)).toReal := by
        field_simp [hc_mu.ne', (Real.rpow_pos_of_pos hn_pos (p + delta)).ne']
      have hRHS : L * Real.log (n : ℝ) / (c_mu * (n : ℝ) ^ (p + delta)) =
          (L / c_mu) * ((n : ℝ) ^ (-p - delta) * Real.log (n : ℝ)) := by
        rw [show (-p - delta : ℝ) = -(p + delta) by ring, Real.rpow_neg hn_pos.le]
        field_simp [hc_mu.ne', (Real.rpow_pos_of_pos hn_pos (p + delta)).ne']
      rw [hLHS, hRHS] at hdiv
      rw [Real.norm_of_nonneg hgap_nn, Real.norm_of_nonneg (mul_nonneg
        (Real.rpow_nonneg hn_pos.le _) (zero_le_one.trans hlog1))]
      exact hdiv
    have hrem_bigO : (fun n : ℕ ↦ (tikhSeq c p n / 2) * ‖xStar‖ ^ 2) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-p - delta) * Real.log (n : ℝ) := by
      have hpow_le : (fun n : ℕ ↦ (n : ℝ) ^ (-p)) =O[atTop]
          fun n : ℕ ↦ (n : ℝ) ^ (-p - delta) * Real.log (n : ℝ) :=
        Asymptotics.isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).and eventually_one_le_log |>.mono
          fun n ⟨hn, hlog1⟩ ↦ by
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.norm_of_nonneg
              (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (zero_le_one.trans hlog1))]
            calc (n : ℝ) ^ (-p) = (n : ℝ) ^ (-p) * 1 := (mul_one _).symm
              _ ≤ (n : ℝ) ^ (-p - delta) * Real.log (n : ℝ) := mul_le_mul
                  (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith))
                  hlog1 zero_le_one (Real.rpow_nonneg hn_pos.le _)⟩
      exact ((((tikhSeq_isBigO c p).const_mul_left (1 / 2)).const_mul_left (‖xStar‖ ^ 2)).congr_left
        fun n ↦ by ring).trans hpow_le
    obtain ⟨C_f, hC_f⟩ := (hfT_bigO.add hrem_bigO).bound
    refine Asymptotics.isBigO_iff.mpr ⟨C_f, ?_⟩
    filter_upwards [eventually_ge_atTop 2, hC_f] with n hn hbd
    have ⟨hx_top, hx_nn⟩ := piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam
      delta x₀ x₁ hn
    have hle := toReal_sub_toReal_le_tikhonovFunc_sub hf_prop hf_conv hf_lsc hc p (by omega : 1 ≤ n)
      hx_top htopStar
    have hsum_nn' : 0 ≤ (fT n (x n)).toReal - (fT n (ox n)).toReal +
        (tikhSeq c p n / 2) * ‖xStar‖ ^ 2 := hx_nn.trans hle
    rw [Real.norm_of_nonneg hx_nn]
    exact hle.trans (by simpa only [Real.norm_of_nonneg hsum_nn'] using hbd)
  have hx_bigO : x =O[atTop] fun k : ℕ ↦ Real.sqrt (Real.log (k : ℝ)) := by
    have hx_sq : (fun k : ℕ ↦ ‖x k‖ ^ 2) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (0 : ℝ) * Real.log (k : ℝ) :=
      Asymptotics.isBigO_iff.mpr ⟨L / c_sig,
        (eventually_ge_atTop K₁).and (eventually_one_le_log.and hcomp) |>.mono
          fun n ⟨hn, hlog1, hc_n⟩ ↦ by
            have hsig_n := (hK₁ n hn).2.2.1
            rw [show 2 * r - p = 0 by dsimp only [r]; linarith, Real.rpow_zero, mul_one] at hsig_n
            have hsq : ‖x n‖ ^ 2 ≤ (L / c_sig) * Real.log (n : ℝ) := by
              rw [div_mul_eq_mul_div]
              exact (le_div_iff₀' hc_sig).mpr (by nlinarith [sq_nonneg ‖x n‖, hc_n.2.2.2])
            rw [Real.rpow_zero, one_mul, Real.norm_of_nonneg (sq_nonneg _),
              Real.norm_of_nonneg (zero_le_one.trans hlog1)]
            exact hsq⟩
    simpa only [zero_div, Real.rpow_zero, one_mul] using isBigO_of_norm_sq_rpow_mul_log hx_sq
  have hxox_bigO : (fun k : ℕ ↦ x k - ox k) =O[atTop]
      fun k : ℕ ↦ Real.sqrt (Real.log (k : ℝ)) := by
    have h_sq : (fun k : ℕ ↦ ‖x k - ox k‖ ^ 2) =O[atTop]
        fun k : ℕ ↦ (k : ℝ) ^ (0 : ℝ) * Real.log (k : ℝ) :=
      Asymptotics.isBigO_iff.mpr ⟨L / c_nu,
        (eventually_ge_atTop K₁).and (eventually_one_le_log.and hcomp) |>.mono
          fun n ⟨hn, hlog1, hc_n⟩ ↦ by
            have hnu_n := (hK₁ n hn).2.1
            rw [show 2 * r - 1 - q = 0 by dsimp only [r]; ring, Real.rpow_zero, mul_one] at hnu_n
            have hsq : ‖x n - ox n‖ ^ 2 ≤ (L / c_nu) * Real.log (n : ℝ) := by
              rw [div_mul_eq_mul_div]
              exact (le_div_iff₀' hc_nu).mpr (by nlinarith [sq_nonneg ‖x n - ox n‖, hc_n.2.2.1])
            rw [Real.rpow_zero, one_mul, Real.norm_of_nonneg (sq_nonneg _),
              Real.norm_of_nonneg (zero_le_one.trans hlog1)]
            exact hsq⟩
    simpa only [zero_div, Real.rpow_zero, one_mul] using isBigO_of_norm_sq_rpow_mul_log h_sq
  have hdx_bigO : (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2) * Real.sqrt (Real.log (k : ℝ)) :=
    vel_isBigO_of_sec3V_le hq0 hq1 hp1 hp_crit.le hc hlam x₀ x₁
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hx_bigO hxox_bigO
      ⟨L, hL_pos, (eventually_one_le_log.and hcomp).mono fun n ⟨hlog1, hc_n⟩ ↦ by
        rw [show q + 1 - p = 0 by linarith, Real.rpow_zero, mul_one,
          Real.sq_sqrt (zero_le_one.trans hlog1)]
        exact hc_n.2.1⟩
  have hu_bigO : u =O[atTop]
      fun k : ℕ ↦ (k : ℝ) ^ (-p / 2 - delta) * Real.sqrt (Real.log (k : ℝ)) :=
    sdiSubgrad_isBigO_of_diff hq0 hp1 x₀ x₁ isBigO_sqrt_log_sub_one hx_bigO hdx_bigO
  have hs_all : ∀ s : ℝ, 1 / 2 < s → s < p / 2 →
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + delta - 1) *
          ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s + 2 * delta) * ‖u k‖ ^ 2) := fun s hs0 hs1 ↦
    sec3_summability_of_lt_half_p hf_prop hf_conv hf_lsc hne hα hq0 hq1 hp1 hp_crit.le hc hlam
      hδ hδ0 x₀ x₁ hs0 hs1
  have hsum_diss : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) ∧
      ∑ k ∈ Finset.Icc K₁ n, (sec3Xi (fun j ↦ (j : ℝ) ^ r) lam delta k * ‖u k‖ ^ 2 +
        sec3M (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) lam delta k *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
        sec3Eta (fun j ↦ a * (j : ℝ) ^ (r - 1)) (fun j ↦ (j : ℝ) ^ r) α q c p k *
          ‖x k - x (k - 1)‖ ^ 2) ≤ L * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop K₁, hmaster_bd] with n hn ⟨hlog1, hmb⟩
    have hnxt := hpos_k (n + 1) (by omega); simp only [Nat.add_one_sub_one] at hnxt
    have hx_top_n : f (x (n + 1 - 1)) ≠ ⊤ := by
      rw [Nat.add_one_sub_one]
      exact (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta x₀ x₁
        (by omega : 2 ≤ n)).1
    have hE_nn := sec3Energy_nonneg hf_prop hf_conv hf_lsc (fun j ↦ a * (j : ℝ) ^ (r - 1))
      (fun j ↦ (j : ℝ) ^ r) α q hc p lam delta x u (k := n + 1) (by omega : 2 ≤ n + 1)
      hx_top_n hnxt.1.le hnxt.2.1.le hnxt.2.2.1.le
    exact ⟨hlog1, by linarith⟩
  have herg1 : Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
        ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal)) /
      Real.log (n : ℝ) : ℝ) : EReal)) atTop < ⊤ :=
    limsup_sum_Icc_div_lt_top (K₁ := K₁) hK₁_3 (by omega) hc_m (fun k hk ↦ by
      have hk_p := hpos_k k hk
      have hxi_nn := mul_nonneg hk_p.2.2.2.1.le (sq_nonneg ‖u k‖)
      have heta_nn := mul_nonneg hk_p.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖)
      have hgap_nn := tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc p hlam delta
        x₀ x₁ (by omega : 2 ≤ k - 1)
      have hm_k := (hK₁ k hk).2.2.2.2.2.1
      rw [show 2 * r - 1 + delta = q + delta by dsimp only [r]; ring] at hm_k
      linarith [mul_le_mul_of_nonneg_right hm_k hgap_nn]) hsum_diss
  have herg2 : Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n,
        (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) /
      Real.log (n : ℝ) : ℝ) : EReal)) atTop < ⊤ :=
    limsup_sum_Icc_div_lt_top (K₁ := K₁) (by omega) (by omega) hc_eta (fun k hk ↦ by
      have hk_p := hpos_k k hk
      have hxi_nn := mul_nonneg hk_p.2.2.2.1.le (sq_nonneg ‖u k‖)
      have hm_nn := mul_nonneg hk_p.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc
        hxStar α q hc p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))
      have heta_k := (hK₁ k hk).2.2.2.2.2.2
      rw [show 2 * r - q = 1 by dsimp only [r]; ring, Real.rpow_one] at heta_k
      linarith [mul_le_mul_of_nonneg_right heta_k (sq_nonneg ‖x k - x (k - 1)‖)]) hsum_diss
  have herg3 : Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 2 n,
        (k : ℝ) ^ (q + 1 + 2 * delta) * ‖u k‖ ^ 2) /
      Real.log (n : ℝ) : ℝ) : EReal)) atTop < ⊤ :=
    limsup_sum_Icc_div_lt_top (K₁ := K₁) (by omega) (by omega) hc_xi (fun k hk ↦ by
      have hk_p := hpos_k k hk
      have hm_nn := mul_nonneg hk_p.2.2.2.2.1.le (tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc
        hxStar α q hc p hlam delta x₀ x₁ (by omega : 2 ≤ k - 1))
      have heta_nn := mul_nonneg hk_p.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖)
      have hxi_k := (hK₁ k hk).2.2.2.2.1
      rw [show 2 * r + 2 * delta = q + 1 + 2 * delta by dsimp only [r]; ring] at hxi_k
      linarith [mul_le_mul_of_nonneg_right hxi_k (sq_nonneg ‖u k‖)]) hsum_diss
  have herg4 : delta < 0 → Filter.limsup (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 3 n,
        (k : ℝ) ^ (q + delta) * ((f (x (k - 1))).toReal - (⨅ z : H, f z).toReal)) /
      Real.log (n : ℝ) : ℝ) : EReal)) atTop < ⊤ := fun hδ_neg ↦ by
    rw [hiInf]
    have hsum_rem : Summable (fun k : ℕ ↦ (k : ℝ) ^ (q + delta) *
        ((tikhSeq c p (k - 1) / 2) * ‖xStar‖ ^ 2)) :=
      summable_tikhSeq_pred_rpow_mul (by linarith) (‖xStar‖ ^ 2)
    set C_rem : ℝ := ∑' k : ℕ, (k : ℝ) ^ (q + delta) * ((tikhSeq c p (k - 1) / 2) * ‖xStar‖ ^ 2)
    set C_init : ℝ := ∑ k ∈ Finset.Icc 3 (K₁ - 1), (k : ℝ) ^ (q + delta) *
      ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal)
    refine limsup_ereal_lt_top_of_eventually_le (C := (max C_init 0 + L / c_m) + C_rem) ?_
    filter_upwards [eventually_ge_atTop K₁, hsum_diss] with n hn ⟨hlog1, hdiss⟩
    have hsplit : Finset.Icc 3 n = Finset.Icc 3 (K₁ - 1) ∪ Finset.Icc K₁ n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 3 (K₁ - 1)) (Finset.Icc K₁ n) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    have htail : ∑ k ∈ Finset.Icc K₁ n, (k : ℝ) ^ (q + delta) *
        ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) ≤
        (L / c_m) * Real.log (n : ℝ) := by
      have h1 : c_m * ∑ k ∈ Finset.Icc K₁ n, (k : ℝ) ^ (q + delta) *
          ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) ≤
          L * Real.log (n : ℝ) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans hdiss
        have hk_ge := (Finset.mem_Icc.mp hk).1
        have hk_p := hpos_k k hk_ge
        have hxi_nn := mul_nonneg hk_p.2.2.2.1.le (sq_nonneg ‖u k‖)
        have heta_nn := mul_nonneg hk_p.2.2.2.2.2.2.1.le (sq_nonneg ‖x k - x (k - 1)‖)
        have hgap_nn := tikhonovFunc_gap_nonneg hf_prop hf_conv hf_lsc hxStar α q hc p hlam delta
          x₀ x₁ (by omega : 2 ≤ k - 1)
        have hm_k := (hK₁ k hk_ge).2.2.2.2.2.1
        rw [show 2 * r - 1 + delta = q + delta by dsimp only [r]; ring] at hm_k
        linarith [mul_le_mul_of_nonneg_right hm_k hgap_nn]
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀' hc_m).mpr h1
    have hfT_sum : ∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
        ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) ≤
        (max C_init 0 + L / c_m) * Real.log (n : ℝ) := by
      rw [hsplit, Finset.sum_union hdisj]
      have hinit := (le_max_left C_init 0).trans (le_mul_of_one_le_right (le_max_right _ _) hlog1)
      linarith
    have hrem_sum : ∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
        ((tikhSeq c p (k - 1) / 2) * ‖xStar‖ ^ 2) ≤ C_rem * Real.log (n : ℝ) := by
      have hle_tsum : ∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
          ((tikhSeq c p (k - 1) / 2) * ‖xStar‖ ^ 2) ≤ C_rem :=
        hsum_rem.sum_le_tsum _ fun k _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
          (mul_nonneg (div_nonneg (tikhSeq_nonneg hc.le p (k - 1)) zero_le_two) (sq_nonneg _))
      have hC_rem_nn : 0 ≤ C_rem := tsum_nonneg fun k ↦ mul_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (mul_nonneg (div_nonneg (tikhSeq_nonneg hc.le p (k - 1)) zero_le_two) (sq_nonneg _))
      exact hle_tsum.trans (le_mul_of_one_le_right hC_rem_nn hlog1)
    have hfull_le : ∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
        ((f (x (k - 1))).toReal - (f xStar).toReal) ≤
        ((max C_init 0 + L / c_m) + C_rem) * Real.log (n : ℝ) := by
      have hpoint : ∑ k ∈ Finset.Icc 3 n, (k : ℝ) ^ (q + delta) *
          ((f (x (k - 1))).toReal - (f xStar).toReal) ≤
          ∑ k ∈ Finset.Icc 3 n, ((k : ℝ) ^ (q + delta) *
            ((fT (k - 1) (x (k - 1))).toReal - (fT (k - 1) (ox (k - 1))).toReal) +
            (k : ℝ) ^ (q + delta) * ((tikhSeq c p (k - 1) / 2) * ‖xStar‖ ^ 2)) :=
        Finset.sum_le_sum fun k (hk : k ∈ Finset.Icc 3 n) ↦ by
          have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
          have hx_top := (piatrSeq_apply_ne_top hf_prop hf_conv hf_lsc hxStar α q c p hlam delta
            x₀ x₁ (by omega : 2 ≤ k - 1)).1
          have hle := toReal_sub_toReal_le_tikhonovFunc_sub hf_prop hf_conv hf_lsc hc p
            (by omega : 1 ≤ k - 1) hx_top htopStar
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      rw [Finset.sum_add_distrib] at hpoint
      linarith
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hlog1)).mpr hfull_le
  exact ⟨hf_bigO, hdx_bigO, hu_bigO, hs_all, herg1, herg2, herg3, herg4⟩

end MainTheorems
end Papers.arxiv_2302_02115
end
