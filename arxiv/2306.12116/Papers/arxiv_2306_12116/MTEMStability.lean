module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqiang Lan, Qi Liu, "Mean square
   exponential stability of numerical methods for stochastic differential delay equations",
   arXiv:2306.12116v1, https://arxiv.org/abs/2306.12116. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_12116/README.md.
-/

public import Papers.arxiv_2306_12116.Defs
public import PaperLib.Probability.BrownianMotion.BesselProcess

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Mean Square and Almost-Sure Exponential Stability of the MTEM Method (`arXiv:2306.12116v1`)

Formalizes the modified truncated Euler–Maruyama (MTEM) existence and stability results from
Section 2 (`main.tex:138-145`) and Section 4 (`main.tex:426-578`) of Guangqiang Lan and Qi Liu,
*"Mean square exponential stability of numerical methods for stochastic differential delay
equations"* (`arXiv:2306.12116v1`):

* Discrete mean-square exponential stability implies discrete almost-sure exponential stability
  (`isDiscreteASES_of_isDiscreteMSES`) via Markov's inequality and Borel–Cantelli.
* Existence of a monotone local Lipschitz rate (`Assumption21.exists_monotone_lipschitz_bound`) and
  of an MTEM truncation rate `h` (`exists_isMTEMTruncationRate`).
* Preservation of the componentwise Khasminskii matrix condition under modified truncation
  (`lemma1`) and linear growth bounds (`lemma2_of_zero`,
  `assumption21_assumption22_eval_zero`, `lemma2_of_assumption22`).
* Mean-square and almost-sure exponential stability of `mtemScheme` (`theorem2` and
  `theorem2_of_assumption21`).

## Source correspondence

* `main.tex` (`arXiv:2306.12116v1`):
  Section 2 (`main.tex:138-167`), `\label{Lemma1}` (`main.tex:432-453`), `\label{Lemma2}`
  (`main.tex:455-467`), `\label{Theorem2}` (`main.tex:475-578`).

## Formalization notes

* `\label{Lemma2}` (`main.tex:455-467`) assumes only Assumption 2.1 while evaluating
  `f(0, 0) = 0` and `g(0, 0) = 0`; under Assumption 2.2, `assumption21_assumption22_eval_zero`
  proves both vanish automatically (`lemma2_of_assumption22`), while `lemma2_of_zero` isolates the
  explicit zero-at-origin assumption.
* `\label{Theorem2}` (`main.tex:475-477`) omits the matrix stability condition `\label{changshu}`
  (`ConditionChangshu`) and small-stepsize truncation-rate condition (`IsMTEMTruncationRate`);
  moreover `main.tex:535` asserts `1 - exp(-α Δ) + (a_{ii} + 2 L_{h(Δ)}^2 Δ) Δ > 0` for all
  `Δ > 0`, which requires `Δ` sufficiently small when `a_{ii} < 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2306_12116

/-! ### 1. Discrete Mean-Square to Almost-Sure Exponential Stability -/

section DiscreteASES

/-- Discrete mean-square exponential stability implies discrete almost-sure exponential stability,
via Markov's inequality and the first Borel–Cantelli lemma. -/
theorem isDiscreteASES_of_isDiscreteMSES {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Δ β : ℝ} (hΔ : 0 < Δ)
    {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hmses : IsDiscreteMSES P Δ β X) :
    IsDiscreteASES P Δ β X := by
  obtain ⟨hβ, hX_int, C, hC_pos, hC_bd⟩ := isDiscreteMSES_iff.mp hmses
  have hdecay : ∀ γ : ℝ, γ < β / 2 →
      ∀ᵐ ω ∂P, ∃ Cω : ℝ, 0 < Cω ∧
        ∀ k : ℕ, ‖X (k : ℤ) ω‖ ≤ Cω * Real.exp (-γ * (k : ℝ) * Δ) := by
    intro γ hγ
    let A (k : ℕ) : Set Ω := {ω | Real.exp (-γ * (k : ℝ) * Δ) ^ 2 ≤ ‖X (k : ℤ) ω‖ ^ 2}
    let r : ℝ := Real.exp (-(β - 2 * γ) * Δ)
    have hsum_real : Summable (fun k : ℕ ↦ C * r ^ k) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by nlinarith))).mul_left C
    have hmeas_le (k : ℕ) : P (A k) ≤ ENNReal.ofReal (C * r ^ k) := by
      have hε_pos : 0 < Real.exp (-γ * (k : ℝ) * Δ) ^ 2 := sq_pos_of_pos (Real.exp_pos _)
      have hmk := mul_meas_ge_le_integral_of_nonneg
        (.of_forall fun _ ↦ sq_nonneg _) (hX_int k) (Real.exp (-γ * (k : ℝ) * Δ) ^ 2)
      have hbd : Real.exp (-γ * (k : ℝ) * Δ) ^ 2 * P.real (A k) ≤
          C * Real.exp (-β * (k : ℝ) * Δ) := hmk.trans (hC_bd k)
      have hP_real : P.real (A k) ≤ C * r ^ k := by
        have h1 := (le_div_iff₀' hε_pos).mpr hbd
        have h_exp : Real.exp (-β * (k : ℝ) * Δ) / Real.exp (-γ * (k : ℝ) * Δ) ^ 2 = r ^ k := by
          rw [sq, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_sub]
          congr 1; ring
        rwa [mul_div_assoc, h_exp] at h1
      rw [← ENNReal.ofReal_toReal (measure_ne_top P (A k))]
      exact ENNReal.ofReal_le_ofReal hP_real
    have htsum_ne : (∑' k : ℕ, P (A k)) ≠ ∞ :=
      ((tsum_le_tsum hmeas_le).trans_lt hsum_real.tsum_ofReal_lt_top).ne
    filter_upwards [ae_eventually_notMem htsum_ne] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    let Cω : ℝ := 1 + ∑ k ∈ Finset.range N, ‖X (k : ℤ) ω‖ * Real.exp (γ * (k : ℝ) * Δ)
    have hsum_nn :
        0 ≤ ∑ k ∈ Finset.range N, ‖X (k : ℤ) ω‖ * Real.exp (γ * (k : ℝ) * Δ) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    refine ⟨Cω, by dsimp [Cω]; linarith, fun k ↦ ?_⟩
    by_cases hk : N ≤ k
    · have hnot : ‖X (k : ℤ) ω‖ ^ 2 < Real.exp (-γ * (k : ℝ) * Δ) ^ 2 := by
        simpa [A] using hN k hk
      have hlt : ‖X (k : ℤ) ω‖ < Real.exp (-γ * (k : ℝ) * Δ) := by
        have hsq := sq_lt_sq.mp hnot
        rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (Real.exp_pos _)] at hsq
      exact hlt.le.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by dsimp [Cω]; linarith))
    · have hk_lt : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hk)
      have hle : ‖X (k : ℤ) ω‖ * Real.exp (γ * (k : ℝ) * Δ) ≤ Cω := by
        dsimp only [Cω]
        exact (Finset.single_le_sum (s := Finset.range N)
          (f := fun m : ℕ ↦ ‖X (m : ℤ) ω‖ * Real.exp (γ * (m : ℝ) * Δ))
          (fun _ _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hk_lt).trans
            (le_add_of_nonneg_left zero_le_one)
      calc ‖X (k : ℤ) ω‖
          = (‖X (k : ℤ) ω‖ * Real.exp (γ * (k : ℝ) * Δ)) * Real.exp (-γ * (k : ℝ) * Δ) := by
            rw [mul_assoc, ← Real.exp_add, show γ * (k : ℝ) * Δ + -γ * (k : ℝ) * Δ = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ Cω * Real.exp (-γ * (k : ℝ) * Δ) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  refine isDiscreteASES_iff.mpr ⟨hβ, hdecay, fun i ↦ ?_⟩
  have hq : ∀ᵐ ω ∂P, ∀ q : ℕ, ∃ Cω : ℝ, 0 < Cω ∧
      ∀ k : ℕ, ‖X (k : ℤ) ω‖ ≤ Cω * Real.exp (-(β / 2 - 1 / ((q : ℝ) + 1)) * (k : ℝ) * Δ) :=
    ae_all_iff.mpr fun q ↦ hdecay (β / 2 - 1 / ((q : ℝ) + 1)) (by
      have hq_pos : (0 : ℝ) < 1 / ((q : ℝ) + 1) := by positivity
      linarith)
  filter_upwards [hq] with ω hω
  set L := Filter.limsup (fun k : ℕ ↦ erealLogAbsDiv ((X (k : ℤ) ω).ofLp i) k Δ) Filter.atTop
  have hL_le : ∀ q : ℕ, L ≤ ((-β / 2 + 2 / ((q : ℝ) + 1) : ℝ) : EReal) := by
    intro q
    obtain ⟨Cω, hCω_pos, hCω_bd⟩ := hω q
    let M : ℕ := max 1 (Nat.ceil (((q : ℝ) + 1) * max (Real.log Cω) 0 / Δ))
    refine Filter.limsup_le_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨M, fun k hk ↦ ?_⟩)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hk
    have hkΔ_pos : 0 < (k : ℝ) * Δ := mul_pos hk_pos hΔ
    by_cases hzero : (X (k : ℤ) ω).ofLp i = 0
    · rw [hzero, erealLogAbsDiv_zero]; exact bot_le
    · rw [erealLogAbsDiv_of_ne_zero hzero, EReal.coe_le_coe_iff]
      have hnorm_le : |(X (k : ℤ) ω).ofLp i| ≤ ‖X (k : ℤ) ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X (k : ℤ) ω) i
      have hlog : Real.log |(X (k : ℤ) ω).ofLp i| ≤
          Real.log Cω - (β / 2 - 1 / ((q : ℝ) + 1)) * ((k : ℝ) * Δ) := by
        calc Real.log |(X (k : ℤ) ω).ofLp i|
            ≤ Real.log (Cω * Real.exp (-(β / 2 - 1 / ((q : ℝ) + 1)) * (k : ℝ) * Δ)) :=
              Real.log_le_log (abs_pos.mpr hzero) (hnorm_le.trans (hCω_bd k))
          _ = Real.log Cω - (β / 2 - 1 / ((q : ℝ) + 1)) * ((k : ℝ) * Δ) := by
              rw [Real.log_mul hCω_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hdiv : Real.log |(X (k : ℤ) ω).ofLp i| / ((k : ℝ) * Δ) ≤
          Real.log Cω / ((k : ℝ) * Δ) - (β / 2 - 1 / ((q : ℝ) + 1)) := by
        calc Real.log |(X (k : ℤ) ω).ofLp i| / ((k : ℝ) * Δ)
            ≤ (Real.log Cω - (β / 2 - 1 / ((q : ℝ) + 1)) * ((k : ℝ) * Δ)) / ((k : ℝ) * Δ) :=
              div_le_div_of_nonneg_right hlog hkΔ_pos.le
          _ = Real.log Cω / ((k : ℝ) * Δ) - (β / 2 - 1 / ((q : ℝ) + 1)) := by
              rw [sub_div, mul_div_cancel_right₀ _ hkΔ_pos.ne']
      have hlogC : Real.log Cω / ((k : ℝ) * Δ) ≤ 1 / ((q : ℝ) + 1) := by
        have hceil : ((q : ℝ) + 1) * max (Real.log Cω) 0 / Δ ≤ (k : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hk)
        have h1 : max (Real.log Cω) 0 ≤ ((k : ℝ) * Δ) / ((q : ℝ) + 1) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)]
          rw [div_le_iff₀ hΔ] at hceil; linarith
        calc Real.log Cω / ((k : ℝ) * Δ)
            ≤ max (Real.log Cω) 0 / ((k : ℝ) * Δ) :=
              div_le_div_of_nonneg_right (le_max_left _ _) hkΔ_pos.le
          _ ≤ (((k : ℝ) * Δ) / ((q : ℝ) + 1)) / ((k : ℝ) * Δ) :=
              div_le_div_of_nonneg_right h1 hkΔ_pos.le
          _ = 1 / ((q : ℝ) + 1) := by rw [div_right_comm, div_self hkΔ_pos.ne']
      have hsplit : 2 / ((q : ℝ) + 1) = 1 / ((q : ℝ) + 1) + 1 / ((q : ℝ) + 1) := by ring
      linarith
  cases hL_eq : L with
  | bot => exact bot_le
  | top => have h0 := hL_le 0; rw [hL_eq] at h0; exact absurd h0 (by simp)
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨q, hq_lt⟩ := exists_nat_one_div_lt (div_pos hε zero_lt_two)
    have hq_r : r ≤ -β / 2 + 2 / ((q : ℝ) + 1) := by
      have h1 := hL_le q; rwa [hL_eq, EReal.coe_le_coe_iff] at h1
    have hsplit : 2 / ((q : ℝ) + 1) = 2 * (1 / ((q : ℝ) + 1)) := by ring
    linarith

end DiscreteASES

/-! ### 2. Monotone Local Lipschitz Bounds and Existence of MTEM Truncation Rate -/

section TruncationRate

/-- Any locally Lipschitz pair `(f, g)` admits a positive monotone local Lipschitz bound
`L_loc : ℝ → ℝ` on `(0, ∞)`. -/
theorem Assumption21.exists_monotone_lipschitz_bound {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) :
    ∃ L_loc : ℝ → ℝ, (∀ r > 0, 0 < L_loc r) ∧ MonotoneOn L_loc (Set.Ioi 0) ∧
      ∀ R : ℝ, 0 < R → ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
        ‖f x y - f x' y'‖ ≤ L_loc R * (‖x - x'‖ + ‖y - y'‖) ∧
          ∑ l : Fin m, ‖g x y l - g x' y' l‖ ^ 2 ≤ (L_loc R * (‖x - x'‖ + ‖y - y'‖)) ^ 2 := by
  classical
  choose L_nat hL_nat_pos hL_nat_bd using
    fun n : ℕ ↦ assumption21_iff.mp h21 ((n : ℝ) + 1) (by positivity)
  let M (n : ℕ) : ℝ :=
    (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ L_nat
  have hM_mono : Monotone M := fun _ _ hab ↦ by
    dsimp only [M]
    exact Finset.sup'_mono L_nat (Finset.range_mono (Nat.add_le_add_right hab 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hle_M (n : ℕ) : L_nat n ≤ M n :=
    Finset.le_sup' L_nat (Finset.mem_range.mpr (Nat.lt_succ_self n))
  let L_loc (R : ℝ) : ℝ := M (Nat.ceil (max R 0))
  refine ⟨L_loc, fun r _ ↦ (hL_nat_pos _).trans_le (hle_M _), fun _ _ _ _ hle ↦
    hM_mono (Nat.ceil_mono (max_le_max hle le_rfl)), fun R _ x y x' y' hx hy hx' hy' ↦ ?_⟩
  set n := Nat.ceil (max R 0)
  have hRn : R ≤ (n : ℝ) + 1 :=
    (le_max_left R 0).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨hf_bd, hg_bd⟩ := hL_nat_bd n x y x' y'
    (hx.trans hRn) (hy.trans hRn) (hx'.trans hRn) (hy'.trans hRn)
  have hxy_nn : 0 ≤ ‖x - x'‖ + ‖y - y'‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hLM : L_nat n ≤ L_loc R := hle_M n
  refine ⟨hf_bd.trans (mul_le_mul_of_nonneg_right hLM hxy_nn), hg_bd.trans ?_⟩
  exact pow_le_pow_left₀ (mul_nonneg (hL_nat_pos n).le hxy_nn)
    (mul_le_mul_of_nonneg_right hLM hxy_nn) 2

/-- For every positive monotone local Lipschitz bound `L_loc : ℝ → ℝ` on `(0, ∞)`, there exist
`Δstar > 0` and a truncation function `h : ℝ → ℝ` satisfying `IsMTEMTruncationRate Δstar L_loc h`.
-/
theorem exists_isMTEMTruncationRate (L_loc : ℝ → ℝ)
    (hL_pos : ∀ r > 0, 0 < L_loc r) (hL_mono : MonotoneOn L_loc (Set.Ioi 0)) :
    ∃ Δstar : ℝ, ∃ h : ℝ → ℝ, IsMTEMTruncationRate Δstar L_loc h := by
  classical
  let a (n : ℕ) : ℝ := 1 / ((2 : ℝ) ^ n * (L_loc ((n : ℝ) + 2) ^ 2 + 1))
  have ha_pos (n : ℕ) : 0 < a n := by
    have hL : 0 < L_loc ((n : ℝ) + 2) := hL_pos _ (by positivity)
    exact one_div_pos.mpr (by positivity)
  have ha_anti : StrictAnti a := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    have hL1 : 0 < L_loc ((n : ℝ) + 2) := hL_pos _ (by positivity)
    have hL_le : L_loc ((n : ℝ) + 2) ≤ L_loc (((n + 1 : ℕ) : ℝ) + 2) :=
      hL_mono (show (0 : ℝ) < (n : ℝ) + 2 by positivity)
        (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2 by positivity) (by push_cast; linarith)
    have hsq_le : L_loc ((n : ℝ) + 2) ^ 2 + 1 ≤ L_loc (((n + 1 : ℕ) : ℝ) + 2) ^ 2 + 1 := by
      gcongr
    have h2_lt : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; linarith [pow_pos (zero_lt_two (α := ℝ)) n]
    exact one_div_lt_one_div_of_lt (by positivity)
      ((mul_lt_mul_of_pos_right h2_lt (by positivity)).trans_le
        (mul_le_mul_of_nonneg_left hsq_le (by positivity)))
  have ha_le_half (n : ℕ) : a n ≤ (1 / 2 : ℝ) ^ n :=
    (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity)
      (by linarith [sq_nonneg (L_loc ((n : ℝ) + 2))]))).trans_eq (one_div_pow _ _).symm
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun n ↦ (ha_pos n).le) ha_le_half
  have hex_lt {Δ : ℝ} (hΔ : 0 < Δ) : ∃ k : ℕ, a k < Δ :=
    (ha_tendsto.eventually (gt_mem_nhds hΔ)).exists
  let idx (Δ : ℝ) : ℕ :=
    if h : 0 < Δ ∧ Δ ≤ a 0 then Nat.find (hex_lt h.1) - 1 else 0
  have hidx_spec {Δ : ℝ} (hΔ : Δ ∈ Set.Ioc 0 (a 0)) :
      a (idx Δ + 1) < Δ ∧ Δ ≤ a (idx Δ) := by
    have hmem : 0 < Δ ∧ Δ ≤ a 0 := hΔ
    let m := Nat.find (hex_lt hmem.1)
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have h0 : a 0 < Δ := hm_eq ▸ Nat.find_spec (hex_lt hmem.1)
      linarith [hmem.2]
    have hidx_eq : idx Δ + 1 = m := by dsimp only [idx]; rw [dite_eq_left hmem]; omega
    exact ⟨hidx_eq.symm ▸ Nat.find_spec (hex_lt hmem.1),
      not_lt.mp (Nat.find_min (hex_lt hmem.1) (by omega))⟩
  let h (Δ : ℝ) : ℝ :=
    if Δ ∈ Set.Ioc 0 (a 0) then
      (idx Δ : ℝ) + 1 + (a (idx Δ) - Δ) / (a (idx Δ) - a (idx Δ + 1))
    else 1
  have hh_bounds {Δ : ℝ} (hΔ : Δ ∈ Set.Ioc 0 (a 0)) :
      (idx Δ : ℝ) + 1 ≤ h Δ ∧ h Δ < (idx Δ : ℝ) + 2 := by
    obtain ⟨h1, h2⟩ := hidx_spec hΔ
    have hdiff_pos : 0 < a (idx Δ) - a (idx Δ + 1) := sub_pos.mpr (ha_anti (Nat.lt_succ_self _))
    have hfrac_nn : 0 ≤ (a (idx Δ) - Δ) / (a (idx Δ) - a (idx Δ + 1)) :=
      div_nonneg (sub_nonneg.mpr h2) hdiff_pos.le
    have hfrac_lt : (a (idx Δ) - Δ) / (a (idx Δ) - a (idx Δ + 1)) < 1 :=
      (div_lt_one hdiff_pos).mpr (by linarith)
    rw [show h Δ = (idx Δ : ℝ) + 1 + (a (idx Δ) - Δ) / (a (idx Δ) - a (idx Δ + 1)) from
      ite_eq_left hΔ]
    exact ⟨by linarith, by linarith⟩
  refine ⟨a 0, h, isMTEMTruncationRate_iff.mpr ⟨ha_pos 0, fun Δ hΔ ↦ ?_,
      fun Δ₁ hΔ₁ Δ₂ hΔ₂ hlt ↦ ?_, ?_, ?_⟩⟩
  · have := (hh_bounds hΔ).1; have h0 : (0 : ℝ) ≤ (idx Δ : ℝ) := Nat.cast_nonneg _; linarith
  · obtain ⟨h1₁, _⟩ := hidx_spec hΔ₁; obtain ⟨_, h2₂⟩ := hidx_spec hΔ₂
    have hidx_le : idx Δ₂ ≤ idx Δ₁ :=
      Nat.lt_succ_iff.mp (ha_anti.lt_iff_gt.mp (h1₁.trans (hlt.trans_le h2₂)))
    rcases eq_or_lt_of_le hidx_le with heq | _
    · have hh₁ : h Δ₁ = (idx Δ₁ : ℝ) + 1 + (a (idx Δ₁) - Δ₁) / (a (idx Δ₁) - a (idx Δ₁ + 1)) :=
        ite_eq_left hΔ₁
      have hh₂ : h Δ₂ = (idx Δ₂ : ℝ) + 1 + (a (idx Δ₂) - Δ₂) / (a (idx Δ₂) - a (idx Δ₂ + 1)) :=
        ite_eq_left hΔ₂
      rw [hh₁, hh₂, ← heq]
      have hdiff_pos : 0 < a (idx Δ₂) - a (idx Δ₂ + 1) := sub_pos.mpr (ha_anti (Nat.lt_succ_self _))
      have hdiv_lt := div_lt_div_of_pos_right (by linarith : a (idx Δ₂) - Δ₂ < a (idx Δ₂) - Δ₁)
        hdiff_pos
      linarith
    · have h2 : h Δ₂ < (idx Δ₂ : ℝ) + 2 := (hh_bounds hΔ₂).2
      have h1 : (idx Δ₁ : ℝ) + 1 ≤ h Δ₁ := (hh_bounds hΔ₁).1
      have hcast : (idx Δ₂ : ℝ) + 2 ≤ (idx Δ₁ : ℝ) + 1 := by
        exact_mod_cast (by omega : idx Δ₂ + 2 ≤ idx Δ₁ + 1)
      linarith
  · rw [tendsto_atTop]
    intro M; obtain ⟨N, hN⟩ := exists_nat_ge M
    filter_upwards [Ioo_mem_nhdsGT (ha_pos (N + 1))] with Δ hΔ
    have hΔ_mem : Δ ∈ Set.Ioc 0 (a 0) :=
      ⟨hΔ.1, hΔ.2.le.trans (ha_anti.antitone (Nat.zero_le _))⟩
    have hN_lt : N + 1 < idx Δ + 1 := ha_anti.lt_iff_gt.mp ((hidx_spec hΔ_mem).1.trans hΔ.2)
    have hle : (N : ℝ) ≤ (idx Δ : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ idx Δ + 1)
    exact hN.trans (hle.trans (hh_bounds hΔ_mem).1)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨N, hN⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
    filter_upwards [Ioo_mem_nhdsGT (ha_pos (N + 1))] with Δ hΔ
    have hΔ_mem : Δ ∈ Set.Ioc 0 (a 0) :=
      ⟨hΔ.1, hΔ.2.le.trans (ha_anti.antitone (Nat.zero_le _))⟩
    obtain ⟨hlow, hupp⟩ := hidx_spec hΔ_mem
    have hN_lt : N + 1 < idx Δ + 1 := ha_anti.lt_iff_gt.mp (hlow.trans hΔ.2)
    have hh_pos : 0 < h Δ := by
      have := (hh_bounds hΔ_mem).1; have h0 : (0 : ℝ) ≤ (idx Δ : ℝ) := Nat.cast_nonneg _; linarith
    have hL_le : L_loc (h Δ) ≤ L_loc ((idx Δ : ℝ) + 2) :=
      hL_mono hh_pos (show (0 : ℝ) < (idx Δ : ℝ) + 2 by positivity) (hh_bounds hΔ_mem).2.le
    have hL2 : 0 < L_loc ((idx Δ : ℝ) + 2) := hL_pos _ (by positivity)
    have hL_pos' : 0 < L_loc (h Δ) := hL_pos _ hh_pos
    have hden_pos : 0 < (2 : ℝ) ^ idx Δ * (L_loc ((idx Δ : ℝ) + 2) ^ 2 + 1) := by positivity
    have hprod_le : L_loc (h Δ) ^ 2 * Δ ≤ (1 / 2 : ℝ) ^ idx Δ := by
      calc L_loc (h Δ) ^ 2 * Δ
          ≤ L_loc ((idx Δ : ℝ) + 2) ^ 2 * a (idx Δ) :=
            mul_le_mul (sq_le_sq' (by linarith) hL_le) hupp hΔ.1.le (sq_nonneg _)
        _ = L_loc ((idx Δ : ℝ) + 2) ^ 2 /
              ((2 : ℝ) ^ idx Δ * (L_loc ((idx Δ : ℝ) + 2) ^ 2 + 1)) := by
            dsimp only [a]; rw [mul_one_div]
        _ ≤ (L_loc ((idx Δ : ℝ) + 2) ^ 2 + 1) /
              ((2 : ℝ) ^ idx Δ * (L_loc ((idx Δ : ℝ) + 2) ^ 2 + 1)) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
        _ = (1 / 2 : ℝ) ^ idx Δ := by
            have hne : L_loc ((idx Δ : ℝ) + 2) ^ 2 + 1 ≠ 0 := by positivity
            have h2ne : (2 : ℝ) ^ idx Δ ≠ 0 := by positivity
            rw [one_div_pow]; field_simp [hne, h2ne]
    have hpow_le : (1 / 2 : ℝ) ^ idx Δ ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hΔ.1.le)]
    exact hprod_le.trans_lt (hpow_le.trans_lt hN)

end TruncationRate

/-! ### 3. Khasminskii Preservation and Linear Growth of Modified Truncations -/

section ModifiedTruncationLemmas

/-- Modified truncation preserves `ComponentwiseKhasminskiiMatrix` with the exact same matrices
`(a, b)`. -/
theorem lemma1 {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {hΔ : ℝ} (hhΔ : 0 < hΔ) :
    ComponentwiseKhasminskiiMatrix (modifiedTruncatedFun hΔ f)
      (fun x y l ↦ modifiedTruncatedFun hΔ (fun u v ↦ g u v l) x y) a b := by
  obtain ⟨ha_nn, hb_nn, hmain⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  refine componentwiseKhasminskiiMatrix_iff.mpr ⟨ha_nn, hb_nn, fun x y i ↦ ?_⟩
  by_cases hle : max ‖x‖ ‖y‖ ≤ hΔ
  · simpa only [modifiedTruncatedFun_of_le hle] using hmain x y i
  · have hgt : hΔ < max ‖x‖ ‖y‖ := lt_of_not_ge hle
    let c : ℝ := hΔ / max ‖x‖ ‖y‖
    have hc_ne : c ≠ 0 := (div_pos hhΔ (hhΔ.trans hgt)).ne'
    have hcinv : max ‖x‖ ‖y‖ / hΔ = c⁻¹ := by simp [c, inv_div]
    rw [modifiedTruncatedFun_of_gt hgt]
    simp_rw [modifiedTruncatedFun_of_gt hgt, PiLp.smul_apply, smul_eq_mul, hcinv]
    have hcore := hmain (c • x) (c • y) i
    simp only [PiLp.smul_apply, smul_eq_mul] at hcore
    have hlhs :
        2 * x.ofLp i * (c⁻¹ * (f (c • x) (c • y)).ofLp i) +
            ∑ l : Fin m, (c⁻¹ * (g (c • x) (c • y) l).ofLp i) ^ 2 =
          (c⁻¹) ^ 2 * (2 * (c * x.ofLp i) * (f (c • x) (c • y)).ofLp i +
            ∑ l : Fin m, ((g (c • x) (c • y) l).ofLp i) ^ 2) := by
      have hterm : 2 * x.ofLp i * (c⁻¹ * (f (c • x) (c • y)).ofLp i) =
          (c⁻¹) ^ 2 * (2 * (c * x.ofLp i) * (f (c • x) (c • y)).ofLp i) := by field_simp [hc_ne]
      have hsum : ∑ l : Fin m, (c⁻¹ * (g (c • x) (c • y) l).ofLp i) ^ 2 =
          (c⁻¹) ^ 2 * ∑ l : Fin m, ((g (c • x) (c • y) l).ofLp i) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hterm, hsum, mul_add]
    have hrhs :
        (c⁻¹) ^ 2 * (∑ j : Fin d, a i j * (c * x.ofLp j) ^ 2 +
            ∑ j : Fin d, b i j * (c * y.ofLp j) ^ 2) =
          ∑ j : Fin d, a i j * (x.ofLp j) ^ 2 + ∑ j : Fin d, b i j * (y.ofLp j) ^ 2 := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_ <;> field_simp [hc_ne]
    exact hlhs.symm ▸ (mul_le_mul_of_nonneg_left hcore (sq_nonneg c⁻¹)).trans_eq hrhs

/-- Modified truncation satisfies global linear growth with the ball Lipschitz constant `L` when
`f 0 0 = 0` and `g 0 0 l = 0`. -/
theorem lemma2_of_zero {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {hΔ L : ℝ} (hhΔ : 0 < hΔ)
    (hLip : ∀ x y x' y', ‖x‖ ≤ hΔ → ‖y‖ ≤ hΔ → ‖x'‖ ≤ hΔ → ‖y'‖ ≤ hΔ →
      ‖f x y - f x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) ∧
        ∑ l : Fin m, ‖g x y l - g x' y' l‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2)
    (hf0 : f 0 0 = 0) (hg0 : ∀ l : Fin m, g 0 0 l = 0) :
    (∀ x y, ‖modifiedTruncatedFun hΔ f x y‖ ≤ L * (‖x‖ + ‖y‖)) ∧
      (∀ x y, ∑ l : Fin m, ‖modifiedTruncatedFun hΔ (fun u v ↦ g u v l) x y‖ ^ 2 ≤
        (L * (‖x‖ + ‖y‖)) ^ 2) := by
  have hball (x y : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ hΔ) (hy : ‖y‖ ≤ hΔ) :
      ‖f x y‖ ≤ L * (‖x‖ + ‖y‖) ∧
        ∑ l : Fin m, ‖g x y l‖ ^ 2 ≤ (L * (‖x‖ + ‖y‖)) ^ 2 := by
    simpa [hf0, hg0] using hLip x y 0 0 hx hy (by simp [hhΔ.le]) (by simp [hhΔ.le])
  have hrescale (x y : EuclideanSpace ℝ (Fin d)) (hgt : hΔ < max ‖x‖ ‖y‖) :
      let c := hΔ / max ‖x‖ ‖y‖
      0 < c ∧ (max ‖x‖ ‖y‖ / hΔ) * c = 1 ∧ ‖c • x‖ ≤ hΔ ∧ ‖c • y‖ ≤ hΔ := by
    have hM_pos : 0 < max ‖x‖ ‖y‖ := hhΔ.trans hgt
    have hc_pos : 0 < hΔ / max ‖x‖ ‖y‖ := div_pos hhΔ hM_pos
    refine ⟨hc_pos, by field_simp [hhΔ.ne', hM_pos.ne'], ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc_pos.le).trans_eq
        (div_mul_cancel₀ _ hM_pos.ne')
    · rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) hc_pos.le).trans_eq
        (div_mul_cancel₀ _ hM_pos.ne')
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hle : max ‖x‖ ‖y‖ ≤ hΔ
    · rw [modifiedTruncatedFun_of_le hle]
      exact (hball x y ((le_max_left _ _).trans hle) ((le_max_right _ _).trans hle)).1
    · have hgt : hΔ < max ‖x‖ ‖y‖ := lt_of_not_ge hle
      obtain ⟨hc_pos, hinv, hcx, hcy⟩ := hrescale x y hgt
      have h1 := (hball _ _ hcx hcy).1
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le] at h1
      rw [modifiedTruncatedFun_of_gt hgt, norm_smul,
        Real.norm_of_nonneg (div_pos (hhΔ.trans hgt) hhΔ).le]
      calc (max ‖x‖ ‖y‖ / hΔ) * ‖f _ _‖
          ≤ (max ‖x‖ ‖y‖ / hΔ) * (L * ((hΔ / max ‖x‖ ‖y‖) * ‖x‖ + (hΔ / max ‖x‖ ‖y‖) * ‖y‖)) :=
            mul_le_mul_of_nonneg_left h1 (div_pos (hhΔ.trans hgt) hhΔ).le
        _ = ((max ‖x‖ ‖y‖ / hΔ) * (hΔ / max ‖x‖ ‖y‖)) * (L * (‖x‖ + ‖y‖)) := by ring
        _ = L * (‖x‖ + ‖y‖) := by rw [hinv, one_mul]
  · by_cases hle : max ‖x‖ ‖y‖ ≤ hΔ
    · simp_rw [modifiedTruncatedFun_of_le hle]
      exact (hball x y ((le_max_left _ _).trans hle) ((le_max_right _ _).trans hle)).2
    · have hgt : hΔ < max ‖x‖ ‖y‖ := lt_of_not_ge hle
      obtain ⟨hc_pos, hinv, hcx, hcy⟩ := hrescale x y hgt
      have h2 := (hball _ _ hcx hcy).2
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hc_pos.le] at h2
      simp_rw [modifiedTruncatedFun_of_gt hgt, norm_smul,
        Real.norm_of_nonneg (div_pos (hhΔ.trans hgt) hhΔ).le, mul_pow]
      rw [← Finset.mul_sum]
      calc (max ‖x‖ ‖y‖ / hΔ) ^ 2 * ∑ l : Fin m, ‖g _ _ l‖ ^ 2
          ≤ (max ‖x‖ ‖y‖ / hΔ) ^ 2 *
              (L * ((hΔ / max ‖x‖ ‖y‖) * ‖x‖ + (hΔ / max ‖x‖ ‖y‖) * ‖y‖)) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = ((max ‖x‖ ‖y‖ / hΔ) * (hΔ / max ‖x‖ ‖y‖)) ^ 2 * (L * (‖x‖ + ‖y‖)) ^ 2 := by ring
        _ = L ^ 2 * (‖x‖ + ‖y‖) ^ 2 := by rw [hinv, one_pow, one_mul, mul_pow]

private lemma eval_zero_of_ball_lipschitz {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h22 : Assumption22 f g) {r L : ℝ} (hr : 0 < r) (hL_nonneg : 0 ≤ L)
    (hLip : ∀ x y x' y', ‖x‖ ≤ r → ‖y‖ ≤ r → ‖x'‖ ≤ r → ‖y'‖ ≤ r →
      ‖f x y - f x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) ∧
        ∑ l : Fin m, ‖g x y l - g x' y' l‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2) :
    f 0 0 = 0 ∧ ∀ l : Fin m, g 0 0 l = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := assumption22_iff.mp h22
  have hmain := (componentwiseKhasminskiiMatrix_iff.mp hab).2.2
  have hg0 : ∀ l : Fin m, g 0 0 l = 0 := by
    intro l; ext i
    have h0 := hmain 0 0 i
    simp only [PiLp.zero_apply, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add] at h0
    have hsum0 : ∑ k : Fin m, ((g 0 0 k).ofLp i) ^ 2 = 0 :=
      le_antisymm h0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 l (Finset.mem_univ l))
  have hf0 : f 0 0 = 0 := by
    ext i; simp only [PiLp.zero_apply]
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
    have he_norm : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i
    have he_diag : e.ofLp i = 1 := by
      change (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1; simp
    have he_off : ∀ j : Fin d, j ≠ i → e.ofLp j = 0 := fun j hj ↦ by
      change (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0; simp [hj]
    let K : ℝ := |a i i| / 2 + L + 1
    have hK_pos : 0 < K := by positivity
    have hbd_t : ∀ t : ℝ, 0 < t → t ≤ r → |(f 0 0).ofLp i| ≤ K * t := by
      intro t ht_pos ht_le
      have h0_norm : ‖(0 : EuclideanSpace ℝ (Fin d))‖ ≤ r := by simp only [norm_zero]; exact hr.le
      have hs_norm (s : ℝ) (hs : |s| ≤ r) : ‖s • e‖ ≤ r := by
        rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs]; exact hs
      have hsum_sq (s : ℝ) : ∑ j : Fin d, a i j * ((s • e).ofLp j) ^ 2 = a i i * s ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp [he_diag]
        · intro j _ hj; simp [he_off j hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hside (s : ℝ) : 2 * s * (f (s • e) 0).ofLp i ≤ a i i * s ^ 2 := by
        have hk := hmain (s • e) 0 i
        have hgs : 0 ≤ ∑ l : Fin m, ((g (s • e) 0 l).ofLp i) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [hsum_sq s] at hk
        simp only [PiLp.smul_apply, smul_eq_mul, he_diag, mul_one, PiLp.zero_apply, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          Finset.sum_const_zero, add_zero] at hk
        linarith
      have h2t : 2 * t ≠ 0 := by positivity
      have hf_p : (f (t • e) 0).ofLp i ≤ (a i i / 2) * t := by
        calc (f (t • e) 0).ofLp i = 2 * t * (f (t • e) 0).ofLp i / (2 * t) := by field_simp [h2t]
          _ ≤ (a i i * t ^ 2) / (2 * t) := div_le_div_of_nonneg_right (hside t) (by positivity)
          _ = (a i i / 2) * t := by field_simp [h2t]
      have hf_m : -(f ((-t) • e) 0).ofLp i ≤ (a i i / 2) * t := by
        have hm' : -2 * t * (f ((-t) • e) 0).ofLp i ≤ a i i * t ^ 2 := by
          simpa [neg_sq] using hside (-t)
        calc -(f ((-t) • e) 0).ofLp i = (-2 * t * (f ((-t) • e) 0).ofLp i) / (2 * t) := by
              field_simp [h2t]
          _ ≤ (a i i * t ^ 2) / (2 * t) := div_le_div_of_nonneg_right hm' (by positivity)
          _ = (a i i / 2) * t := by field_simp [h2t]
      have hlip_s (s : ℝ) (hs : |s| ≤ r) : |(f (s • e) 0).ofLp i - (f 0 0).ofLp i| ≤ L * |s| := by
        have h1 : |(f (s • e) 0 - f 0 0).ofLp i| ≤ ‖f (s • e) 0 - f 0 0‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f (s • e) 0 - f 0 0) i
        have h2 := (hLip (s • e) 0 0 0 (hs_norm s hs) h0_norm h0_norm h0_norm).1
        rw [sub_zero, sub_zero, norm_zero, add_zero, norm_smul, he_norm, mul_one,
          Real.norm_eq_abs] at h2
        exact h1.trans h2
      have hlip_p := (abs_le.mp (hlip_s t (by rwa [abs_of_pos ht_pos]))).1
      have hlip_m := (abs_le.mp (hlip_s (-t) (by rwa [abs_neg, abs_of_pos ht_pos]))).2
      rw [abs_of_pos ht_pos] at hlip_p
      rw [abs_neg, abs_of_pos ht_pos] at hlip_m
      have hm1 : (a i i / 2) * t ≤ (|a i i| / 2) * t :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self _) zero_le_two)
          ht_pos.le
      exact abs_le.mpr ⟨by dsimp [K]; linarith, by dsimp [K]; linarith⟩
    by_contra hne
    have hpos : 0 < |(f 0 0).ofLp i| := abs_pos.mpr hne
    let t := min r (|(f 0 0).ofLp i| / (2 * K))
    have hbd := hbd_t t (lt_min hr (by positivity)) (min_le_left _ _)
    have ht_le2 : K * t ≤ |(f 0 0).ofLp i| / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
    linarith
  exact ⟨hf0, hg0⟩

/-- Local Lipschitz continuity together with the componentwise Khasminskii condition forces
`f 0 0 = 0` and `g 0 0 l = 0` for every diffusion column `l`. -/
theorem assumption21_assumption22_eval_zero {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) (h22 : Assumption22 f g) :
    f 0 0 = 0 ∧ ∀ l : Fin m, g 0 0 l = 0 := by
  obtain ⟨L, hL_pos, hLip⟩ := assumption21_iff.mp h21 1 zero_lt_one
  exact eval_zero_of_ball_lipschitz h22 zero_lt_one hL_pos.le hLip

/-- Modified truncation satisfies global linear growth with ball Lipschitz constant `L` under
`Assumption22`, without an explicit `f 0 0 = 0` or `g 0 0 l = 0` hypothesis. -/
theorem lemma2_of_assumption22 {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h22 : Assumption22 f g) {hΔ L : ℝ} (hhΔ : 0 < hΔ) (hL_nonneg : 0 ≤ L)
    (hLip : ∀ x y x' y', ‖x‖ ≤ hΔ → ‖y‖ ≤ hΔ → ‖x'‖ ≤ hΔ → ‖y'‖ ≤ hΔ →
      ‖f x y - f x' y'‖ ≤ L * (‖x - x'‖ + ‖y - y'‖) ∧
        ∑ l : Fin m, ‖g x y l - g x' y' l‖ ^ 2 ≤ (L * (‖x - x'‖ + ‖y - y'‖)) ^ 2) :
    (∀ x y, ‖modifiedTruncatedFun hΔ f x y‖ ≤ L * (‖x‖ + ‖y‖)) ∧
      (∀ x y, ∑ l : Fin m, ‖modifiedTruncatedFun hΔ (fun u v ↦ g u v l) x y‖ ^ 2 ≤
        (L * (‖x‖ + ‖y‖)) ^ 2) := by
  obtain ⟨hf0, hg0⟩ := eval_zero_of_ball_lipschitz h22 hhΔ hL_nonneg hLip
  exact lemma2_of_zero hhΔ hLip hf0 hg0

end ModifiedTruncationLemmas

/-! ### 4. Mean-Square and Almost-Sure Exponential Stability of MTEM -/

section MTEMStability

private lemma continuous_of_ball_lipschitz {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {L_loc : ℝ → ℝ}
    (hL : ∀ R : ℝ, 0 < R → 0 < L_loc R ∧
      ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
        ‖f x y - f x' y'‖ ≤ L_loc R * (‖x - x'‖ + ‖y - y'‖) ∧
          ∑ l : Fin m, ‖g x y l - g x' y' l‖ ^ 2 ≤ (L_loc R * (‖x - x'‖ + ‖y - y'‖)) ^ 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2) ∧
      ∀ l : Fin m,
        Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l) := by
  have hcont_at :
      ∀ p₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ContinuousAt (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2) p₀ ∧
        ∀ l : Fin m,
          ContinuousAt
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l) p₀ := by
    intro ⟨x₀, y₀⟩
    let R : ℝ := max ‖x₀‖ ‖y₀‖ + 1
    obtain ⟨hLR, hLip⟩ := hL R (by positivity)
    have hx₀ : ‖x₀‖ ≤ R := (le_max_left _ _).trans (by linarith)
    have hy₀ : ‖y₀‖ ≤ R := (le_max_right _ _).trans (by linarith)
    have hnbhd {ε : ℝ} (hε : 0 < ε) {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
        (hp : dist p (x₀, y₀) < min 1 (ε / (3 * L_loc R))) :
        ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R ∧ L_loc R * (‖p.1 - x₀‖ + ‖p.2 - y₀‖) < ε := by
      have hp1 : dist p (x₀, y₀) < 1 := hp.trans_le (min_le_left _ _)
      have hp2 : dist p (x₀, y₀) < ε / (3 * L_loc R) := hp.trans_le (min_le_right _ _)
      rw [Prod.dist_eq, max_lt_iff] at hp1 hp2
      simp_rw [dist_eq_norm] at hp1 hp2
      have hx : ‖p.1‖ ≤ ‖x₀‖ + 1 := by
        calc ‖p.1‖ = ‖(p.1 - x₀) + x₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖p.1 - x₀‖ + ‖x₀‖ := norm_add_le _ _
          _ ≤ ‖x₀‖ + 1 := by linarith [hp1.1]
      have hy : ‖p.2‖ ≤ ‖y₀‖ + 1 := by
        calc ‖p.2‖ = ‖(p.2 - y₀) + y₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖p.2 - y₀‖ + ‖y₀‖ := norm_add_le _ _
          _ ≤ ‖y₀‖ + 1 := by linarith [hp1.2]
      refine ⟨hx.trans (by linarith [le_max_left ‖x₀‖ ‖y₀‖]),
        hy.trans (by linarith [le_max_right ‖x₀‖ ‖y₀‖]), ?_⟩
      calc L_loc R * (‖p.1 - x₀‖ + ‖p.2 - y₀‖)
          < L_loc R * (ε / (3 * L_loc R) + ε / (3 * L_loc R)) :=
            mul_lt_mul_of_pos_left (add_lt_add hp2.1 hp2.2) hLR
        _ = 2 / 3 * ε := by field_simp [hLR.ne']; ring
        _ < ε := by linarith
    refine ⟨Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨min 1 (ε / (3 * L_loc R)), lt_min zero_lt_one (by positivity), fun {p} hp ↦ ?_⟩,
      fun l ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨min 1 (ε / (3 * L_loc R)), lt_min zero_lt_one (by positivity), fun {p} hp ↦ ?_⟩⟩
    · obtain ⟨hx, hy, hlt⟩ := hnbhd hε hp
      rw [dist_eq_norm]
      exact (hLip p.1 p.2 x₀ y₀ hx hy hx₀ hy₀).1.trans_lt hlt
    · obtain ⟨hx, hy, hlt⟩ := hnbhd hε hp
      have hsingle : ‖g p.1 p.2 l - g x₀ y₀ l‖ ^ 2 ≤
          (L_loc R * (‖p.1 - x₀‖ + ‖p.2 - y₀‖)) ^ 2 :=
        (Finset.single_le_sum (f := fun j ↦ ‖g p.1 p.2 j - g x₀ y₀ j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)).trans (hLip p.1 p.2 x₀ y₀ hx hy hx₀ hy₀).2
      have hnorm : ‖g p.1 p.2 l - g x₀ y₀ l‖ ≤ L_loc R * (‖p.1 - x₀‖ + ‖p.2 - y₀‖) := by
        have hsq := sq_le_sq.mp hsingle
        rwa [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (mul_nonneg hLR.le (add_nonneg (norm_nonneg _) (norm_nonneg _)))] at hsq
      rw [dist_eq_norm]
      exact hnorm.trans_lt hlt
  exact ⟨continuous_iff_continuousAt.mpr fun p ↦ (hcont_at p).1,
    fun l ↦ continuous_iff_continuousAt.mpr fun p ↦ (hcont_at p).2 l⟩

private lemma measurable_modifiedTruncatedFun {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {hΔ : ℝ} {φ : E → E → F} (hφ : Continuous (fun p : E × E ↦ φ p.1 p.2)) :
    Measurable (fun p : E × E ↦ modifiedTruncatedFun hΔ φ p.1 p.2) := by
  have hmax_cont : Continuous (fun p : E × E ↦ max ‖p.1‖ ‖p.2‖) :=
    (continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd)
  have hset : MeasurableSet {p : E × E | max ‖p.1‖ ‖p.2‖ ≤ hΔ} :=
    (isClosed_le hmax_cont continuous_const).measurableSet
  have hmax : Measurable (fun p : E × E ↦ max ‖p.1‖ ‖p.2‖) := hmax_cont.measurable
  have hbr2 : Measurable (fun p : E × E ↦
      (max ‖p.1‖ ‖p.2‖ / hΔ) • φ ((hΔ / max ‖p.1‖ ‖p.2‖) • p.1)
        ((hΔ / max ‖p.1‖ ‖p.2‖) • p.2)) :=
    (hmax.div_const hΔ).smul (hφ.measurable.comp
      (((measurable_const.div hmax).smul continuous_fst.measurable).prodMk
        ((measurable_const.div hmax).smul continuous_snd.measurable)))
  simpa only [modifiedTruncatedFun_def] using hφ.measurable.ite hset hbr2

private lemma mtemScheme_nonpos_stronglyMeasurable_memLp {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} (B : Fin m → ℝ≥0 → Ω → ℝ)
    {τ : ℝ≥0} (τf : ℝ≥0 → ℝ) {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d))
    (hΔ Δ : ℝ) {k : ℤ} (hk : k ≤ 0) :
    StronglyMeasurable[ℱ 0] (mtemScheme B τ τf ξ f g hΔ Δ k) ∧
      MemLp (mtemScheme B τ τf ξ f g hΔ Δ k) 2 P := by
  have heq : mtemScheme B τ τf ξ f g hΔ Δ k =
      fun ω ↦ ξ ω (clampDelayTime τ ((k : ℝ) * Δ)) :=
    funext fun ω ↦ mtemScheme_nonpos hk ω
  rw [heq]
  have hsm : StronglyMeasurable[ℱ 0] (fun ω ↦ ξ ω (clampDelayTime τ ((k : ℝ) * Δ))) :=
    (continuous_eval_const (clampDelayTime τ ((k : ℝ) * Δ))).comp_stronglyMeasurable
      (boundedInitialHistory_iff.mp hξ).1
  obtain ⟨M, hM⟩ := (boundedInitialHistory_iff.mp hξ).2
  have hmem : MemLp (fun ω ↦ ξ ω (clampDelayTime τ ((k : ℝ) * Δ))) 2 P :=
    MemLp.of_bound (hsm.mono (ℱ.le 0)).aestronglyMeasurable M
      (.of_forall fun ω ↦ ((ξ ω).norm_coe_le_norm _).trans (hM ω))
  exact ⟨hsm, hmem⟩

private lemma mtemScheme_step_props {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    (B : Fin m → ℝ≥0 → Ω → ℝ) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (hf_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2))
    (hg_cont : ∀ l : Fin m,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l))
    {hΔ Δ L : ℝ} (hΔ_pos : 0 < Δ) (hL_nonneg : 0 ≤ L)
    (hf_bd : ∀ x y, ‖modifiedTruncatedFun hΔ f x y‖ ≤ L * (‖x‖ + ‖y‖))
    (hg_bd : ∀ x y, ∑ l : Fin m, ‖modifiedTruncatedFun hΔ (fun u v ↦ g u v l) x y‖ ^ 2 ≤
      (L * (‖x‖ + ‖y‖)) ^ 2) {k : ℕ}
    (hih : ∀ l ≤ k, StronglyMeasurable[ℱ (gridTime Δ l)] (mtemScheme B τ τf ξ f g hΔ Δ (l : ℤ)) ∧
      MemLp (mtemScheme B τ τf ξ f g hΔ Δ (l : ℤ)) 2 P) :
    let X := mtemScheme B τ τf ξ f g hΔ Δ
    let j := delayGridIdx τf Δ (k : ℤ)
    StronglyMeasurable[ℱ (gridTime Δ k)] (X j) ∧ MemLp (X j) 2 P ∧
      StronglyMeasurable[ℱ (gridTime Δ k)]
        (fun ω ↦ modifiedTruncatedFun hΔ f (X (k : ℤ) ω) (X j ω)) ∧
      MemLp (fun ω ↦ modifiedTruncatedFun hΔ f (X (k : ℤ) ω) (X j ω)) 2 P ∧
      (∀ l : Fin m, StronglyMeasurable[ℱ (gridTime Δ k)]
        (fun ω ↦ modifiedTruncatedFun hΔ (fun u v ↦ g u v l) (X (k : ℤ) ω) (X j ω)) ∧
        MemLp (fun ω ↦ modifiedTruncatedFun hΔ (fun u v ↦ g u v l) (X (k : ℤ) ω) (X j ω)) 2 P) := by
  let X := mtemScheme B τ τf ξ f g hΔ Δ
  let j := delayGridIdx τf Δ (k : ℤ)
  obtain ⟨hxk_sm, hxk_lp⟩ := hih k le_rfl
  have hj_le : j ≤ (k : ℤ) := by
    dsimp only [j]; rw [delayGridIdx_apply, Int.toNat_natCast]
    have hfl : (0 : ℤ) ≤ Int.floor (τf (gridTime Δ k) / Δ) :=
      Int.floor_nonneg.mpr (div_nonneg ((boundedDelay_iff.mp hτf).2 _).1 hΔ_pos.le)
    omega
  have hxj : StronglyMeasurable[ℱ (gridTime Δ k)] (X j) ∧ MemLp (X j) 2 P := by
    by_cases hj0 : j ≤ 0
    · obtain ⟨hsm0, hlp0⟩ :=
        mtemScheme_nonpos_stronglyMeasurable_memLp (P := P) B τf hξ f g hΔ Δ hj0
      exact ⟨hsm0.mono (ℱ.mono zero_le), hlp0⟩
    · have hj_nat : j.toNat ≤ k := by omega
      have hj_eq : (j.toNat : ℤ) = j := by omega
      obtain ⟨hsm_j, hlp_j⟩ := hih j.toNat hj_nat
      have hle_t : gridTime Δ j.toNat ≤ gridTime Δ k := by
        rw [← NNReal.coe_le_coe, coe_gridTime hΔ_pos.le, coe_gridTime hΔ_pos.le]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj_nat) hΔ_pos.le
      rw [hj_eq] at hsm_j hlp_j
      exact ⟨hsm_j.mono (ℱ.mono hle_t), hlp_j⟩
  obtain ⟨hxj_sm, hxj_lp⟩ := hxj
  have hf_sm : StronglyMeasurable[ℱ (gridTime Δ k)]
      (fun ω ↦ modifiedTruncatedFun hΔ f (X (k : ℤ) ω) (X j ω)) :=
    (measurable_modifiedTruncatedFun hf_cont).stronglyMeasurable.comp_measurable
      (hxk_sm.prodMk hxj_sm).measurable
  have hg_sm (l : Fin m) : StronglyMeasurable[ℱ (gridTime Δ k)]
      (fun ω ↦ modifiedTruncatedFun hΔ (fun u v ↦ g u v l) (X (k : ℤ) ω) (X j ω)) :=
    (measurable_modifiedTruncatedFun (hg_cont l)).stronglyMeasurable.comp_measurable
      (hxk_sm.prodMk hxj_sm).measurable
  have hxy_lp : MemLp (fun ω ↦ L * (‖X (k : ℤ) ω‖ + ‖X j ω‖)) 2 P :=
    (hxk_lp.norm.add hxj_lp.norm).const_mul L
  have hf_lp : MemLp (fun ω ↦ modifiedTruncatedFun hΔ f (X (k : ℤ) ω) (X j ω)) 2 P :=
    hxy_lp.mono ((hf_sm.mono (ℱ.le _)).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hL_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact hf_bd (X (k : ℤ) ω) (X j ω))
  have hg_lp (l : Fin m) :
      MemLp (fun ω ↦ modifiedTruncatedFun hΔ (fun u v ↦ g u v l) (X (k : ℤ) ω) (X j ω)) 2 P :=
    hxy_lp.mono (((hg_sm l).mono (ℱ.le _)).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hL_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      have hsq : ‖modifiedTruncatedFun hΔ (fun u v ↦ g u v l) (X (k : ℤ) ω) (X j ω)‖ ^ 2 ≤
          (L * (‖X (k : ℤ) ω‖ + ‖X j ω‖)) ^ 2 :=
        (Finset.single_le_sum (f := fun r ↦
          ‖modifiedTruncatedFun hΔ (fun u v ↦ g u v r) (X (k : ℤ) ω) (X j ω)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)).trans (hg_bd (X (k : ℤ) ω) (X j ω))
      have h1 := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hL_nonneg
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))] at h1)
  exact ⟨hxj_sm, hxj_lp, hf_sm, hf_lp, fun l ↦ ⟨hg_sm l, hg_lp l⟩⟩

private lemma mtemScheme_stronglyMeasurable_and_memLp {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (hf_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2))
    (hg_cont : ∀ l : Fin m,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l))
    {hΔ Δ L : ℝ} (hΔ_pos : 0 < Δ) (hL_nonneg : 0 ≤ L)
    (hf_bd : ∀ x y, ‖modifiedTruncatedFun hΔ f x y‖ ≤ L * (‖x‖ + ‖y‖))
    (hg_bd : ∀ x y, ∑ l : Fin m, ‖modifiedTruncatedFun hΔ (fun u v ↦ g u v l) x y‖ ^ 2 ≤
      (L * (‖x‖ + ‖y‖)) ^ 2) :
    ∀ k : ℕ, StronglyMeasurable[ℱ (gridTime Δ k)] (mtemScheme B τ τf ξ f g hΔ Δ (k : ℤ)) ∧
      MemLp (mtemScheme B τ τf ξ f g hΔ Δ (k : ℤ)) 2 P := by
  have := hB.isProbabilityMeasure
  let X := mtemScheme B τ τf ξ f g hΔ Δ
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have h0 := mtemScheme_nonpos_stronglyMeasurable_memLp (P := P) B τf hξ f g hΔ Δ
        (k := 0) le_rfl
      rwa [show gridTime Δ 0 = 0 by ext; simp]
    | succ k =>
      obtain ⟨hxk_sm, hxk_lp⟩ := ih k (Nat.lt_succ_self k)
      obtain ⟨-, -, hf_sm, hf_lp, hg_props⟩ := mtemScheme_step_props B hτf hξ hf_cont hg_cont
        hΔ_pos hL_nonneg hf_bd hg_bd (fun l hl ↦ ih l (Nat.lt_succ_of_le hl))
      let j := delayGridIdx τf Δ (k : ℤ)
      let f_k ω := modifiedTruncatedFun hΔ f (X (k : ℤ) ω) (X j ω)
      let g_k l ω := modifiedTruncatedFun hΔ (fun u v ↦ g u v l) (X (k : ℤ) ω) (X j ω)
      let ΔB l ω := B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω
      have hst : gridTime Δ k ≤ gridTime Δ (k + 1) := gridTime_le_succ hΔ_pos.le k
      have hΔB_sm (l : Fin m) : StronglyMeasurable[ℱ (gridTime Δ (k + 1))] (ΔB l) :=
        ((hB.coord_isFilteredPreBrownianReal l).adapted (gridTime Δ (k + 1))).stronglyMeasurable.sub
          (((hB.coord_isFilteredPreBrownianReal l).adapted (gridTime Δ k)).mono
            (ℱ.mono hst) le_rfl).stronglyMeasurable
      have hΔB_lp (l : Fin m) : MemLp (ΔB l) 2 P :=
        ((hB.coord_isFilteredPreBrownianReal l).toIsPreBrownianReal.hasLaw_sub_of_le hst).memLp
          (memLp_id_gaussianReal' 2 (by simp))
      have heq_succ : X ((k : ℤ) + 1) =
          fun ω ↦ X (k : ℤ) ω + Δ • f_k ω + ∑ l : Fin m, ΔB l ω • g_k l ω :=
        funext fun ω ↦ mtemScheme_succ (fun t ↦ ((boundedDelay_iff.mp hτf).2 t).1) hΔ_pos k ω
      have hsm_succ : StronglyMeasurable[ℱ (gridTime Δ (k + 1))] (X ((k : ℤ) + 1)) := by
        rw [heq_succ]
        refine ((hxk_sm.mono (ℱ.mono hst)).add ((hf_sm.mono (ℱ.mono hst)).const_smul Δ)).add ?_
        exact Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
          (hΔB_sm l).smul ((hg_props l).1.mono (ℱ.mono hst))
      have hterm_lp (l : Fin m) : MemLp (fun ω ↦ ΔB l ω • g_k l ω) 2 P := by
        have hind : IndepFun (g_k l) (ΔB l) P :=
          (IndepFun_iff_Indep _ _ _).mpr <| indep_of_indep_of_le_left
            ((hB.coord_isFilteredPreBrownianReal l).indep_sub hst).symm
            (hg_props l).1.measurable.comap_le
        have hint_sq : Integrable (fun ω ↦ ‖g_k l ω‖ ^ 2 * (ΔB l ω) ^ 2) P :=
          (hind.comp (continuous_norm.pow 2).measurable
            (continuous_pow 2).measurable).integrable_mul
            ((hg_props l).2.integrable_norm_pow (by norm_num)) (hΔB_lp l).integrable_sq
        refine (memLp_two_iff_integrable_sq_norm
          (((hΔB_sm l).smul ((hg_props l).1.mono (ℱ.mono hst))).mono
            (ℱ.le _)).aestronglyMeasurable).mpr ?_
        exact hint_sq.congr (.of_forall fun ω ↦ by
          change ‖g_k l ω‖ ^ 2 * (ΔB l ω) ^ 2 = ‖ΔB l ω • g_k l ω‖ ^ 2
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm])
      have hlp_succ : MemLp (X ((k : ℤ) + 1)) 2 P := by
        rw [heq_succ]
        exact (hxk_lp.add (hf_lp.const_smul Δ)).add
          (memLp_finsetSum Finset.univ fun l _ ↦ hterm_lp l)
      simpa only [Nat.cast_add, Nat.cast_one] using ⟨hsm_succ, hlp_succ⟩

private lemma coord_memLp_of_memLp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_sm : StronglyMeasurable[m'] Z) (hZ_lp : MemLp Z 2 P) (i : Fin d) :
    MemLp (fun ω ↦ (Z ω).ofLp i) 2 P :=
  hZ_lp.mono (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable hZ_sm
    |>.mono hm').aestronglyMeasurable) (.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) i)

private lemma mtemScheme_integral_coord_sq_succ_le {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (hf_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f p.1 p.2))
    (hg_cont : ∀ l : Fin m,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 l))
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {hΔ Δ L : ℝ} (hhΔ : 0 < hΔ) (hΔ_pos : 0 < Δ) (hL_nonneg : 0 ≤ L)
    (hf_bd : ∀ x y, ‖modifiedTruncatedFun hΔ f x y‖ ≤ L * (‖x‖ + ‖y‖))
    (hg_bd : ∀ x y, ∑ l : Fin m, ‖modifiedTruncatedFun hΔ (fun u v ↦ g u v l) x y‖ ^ 2 ≤
      (L * (‖x‖ + ‖y‖)) ^ 2) (k : ℕ) (i : Fin d) :
    let X := mtemScheme B τ τf ξ f g hΔ Δ
    let j := delayGridIdx τf Δ (k : ℤ)
    ∫ ω, ((X ((k : ℤ) + 1) ω).ofLp i) ^ 2 ∂P ≤
      ∫ ω, ((X (k : ℤ) ω).ofLp i) ^ 2 ∂P +
        Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * ∫ ω, ((X (k : ℤ) ω).ofLp r) ^ 2 ∂P +
        Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * ∫ ω, ((X j ω).ofLp r) ^ 2 ∂P := by
  classical
  have := hB.isProbabilityMeasure
  let X := mtemScheme B τ τf ξ f g hΔ Δ
  let j := delayGridIdx τf Δ (k : ℤ)
  let f_k ω := modifiedTruncatedFun hΔ f (X (k : ℤ) ω) (X j ω)
  let g_k l ω := modifiedTruncatedFun hΔ (fun u v ↦ g u v l) (X (k : ℤ) ω) (X j ω)
  let ΔB l ω := B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω
  have hmem := mtemScheme_stronglyMeasurable_and_memLp hB hτf hξ hf_cont hg_cont hΔ_pos hL_nonneg
    hf_bd hg_bd
  obtain ⟨hxk_sm, hxk_lp⟩ := hmem k
  obtain ⟨hxj_sm, hxj_lp, hf_sm, hf_lp, hg_props⟩ := mtemScheme_step_props B hτf hξ hf_cont
    hg_cont hΔ_pos hL_nonneg hf_bd hg_bd (fun l _ ↦ hmem l)
  have hst : gridTime Δ k ≤ gridTime Δ (k + 1) := gridTime_le_succ hΔ_pos.le k
  have htime : (gridTime Δ (k + 1) : ℝ) - (gridTime Δ k : ℝ) = Δ := by
    rw [coe_gridTime hΔ_pos.le, coe_gridTime hΔ_pos.le]; push_cast; ring
  let x_i ω := (X (k : ℤ) ω).ofLp i
  let f_i ω := (f_k ω).ofLp i
  let g_i l ω := (g_k l ω).ofLp i
  let a_i ω := x_i ω + Δ * f_i ω
  have hx_i_sm : StronglyMeasurable[ℱ (gridTime Δ k)] x_i :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable hxk_sm
  have hf_i_sm : StronglyMeasurable[ℱ (gridTime Δ k)] f_i :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable hf_sm
  have ha_i_sm : StronglyMeasurable[ℱ (gridTime Δ k)] a_i := hx_i_sm.add (hf_i_sm.const_mul Δ)
  have hg_i_sm (l : Fin m) : StronglyMeasurable[ℱ (gridTime Δ k)] (g_i l) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable (hg_props l).1
  have hx_i_lp : MemLp x_i 2 P := coord_memLp_of_memLp (ℱ.le _) hxk_sm hxk_lp i
  have hf_i_lp : MemLp f_i 2 P := coord_memLp_of_memLp (ℱ.le _) hf_sm hf_lp i
  have ha_i_lp : MemLp a_i 2 P := hx_i_lp.add (hf_i_lp.const_mul Δ)
  have hg_i_lp (l : Fin m) : MemLp (g_i l) 2 P :=
    coord_memLp_of_memLp (ℱ.le _) (hg_props l).1 (hg_props l).2 i
  have hgd_lp (l : Fin m) : MemLp (fun ω ↦ g_i l ω * ΔB l ω) 2 P :=
    (hB.coord_isFilteredPreBrownianReal l).memLp_mul_sub hst (hg_i_sm l) (hg_i_lp l)
  have hΔB_lp (l : Fin m) : MemLp (ΔB l) 2 P :=
    ((hB.coord_isFilteredPreBrownianReal l).toIsPreBrownianReal.hasLaw_sub_of_le hst).memLp
      (memLp_id_gaussianReal' 2 (by simp))
  have hexpand (ω : Ω) :
      ((X ((k : ℤ) + 1) ω).ofLp i) ^ 2 =
        a_i ω ^ 2 + (∑ l : Fin m, 2 * (a_i ω * g_i l ω) * ΔB l ω) +
          ∑ l₁ : Fin m, ∑ l₂ : Fin m, (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω) := by
    have hstep := mtemScheme_succ (B := B) (ξ := ξ) (f := f) (g := g) (hΔ := hΔ)
      (fun t ↦ ((boundedDelay_iff.mp hτf).2 t).1) hΔ_pos k ω
    have hcoord : (X ((k : ℤ) + 1) ω).ofLp i = a_i ω + ∑ l : Fin m, g_i l ω * ΔB l ω := by
      change (mtemScheme B τ τf ξ f g hΔ Δ ((k : ℤ) + 1) ω).ofLp i = _
      rw [hstep]; simp [a_i, x_i, f_i, g_i, ΔB, X, f_k, g_k, j, mul_comm]
    rw [hcoord, add_sq, sq (∑ l : Fin m, g_i l ω * ΔB l ω), Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hint_a : Integrable (fun ω ↦ a_i ω ^ 2) P := ha_i_lp.integrable_sq
  have hint_mid (l : Fin m) : Integrable (fun ω ↦ 2 * (a_i ω * g_i l ω) * ΔB l ω) P := by
    simpa [mul_assoc] using (ha_i_lp.integrable_mul (hgd_lp l)).const_mul 2
  have hint_cross (l₁ l₂ : Fin m) :
      Integrable (fun ω ↦ (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω)) P :=
    (hgd_lp l₁).integrable_mul (hgd_lp l₂)
  have hzero_mid (l : Fin m) : ∫ ω, 2 * (a_i ω * g_i l ω) * ΔB l ω ∂P = 0 :=
    (hB.coord_isFilteredPreBrownianReal l).integral_mul_sub_eq_zero hst
      ((ha_i_sm.mul (hg_i_sm l)).const_mul 2)
  have hdiag (l : Fin m) :
      ∫ ω, (g_i l ω * ΔB l ω) * (g_i l ω * ΔB l ω) ∂P = Δ * ∫ ω, g_i l ω ^ 2 ∂P := by
    have h1 : (fun ω ↦ (g_i l ω * ΔB l ω) * (g_i l ω * ΔB l ω)) =
        fun ω ↦ (g_i l ω * (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω)) ^ 2 := by
      ext ω; ring
    rw [h1, (hB.coord_isFilteredPreBrownianReal l).integral_sq_mul_sub hst (hg_i_sm l), htime,
      mul_comm]
  have hoff (l₁ l₂ : Fin m) (hne : l₁ ≠ l₂) :
      ∫ ω, (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω) ∂P = 0 := by
    have hsm_gg : StronglyMeasurable[ℱ (gridTime Δ k)] (fun ω ↦ g_i l₁ ω * g_i l₂ ω) :=
      (hg_i_sm l₁).mul (hg_i_sm l₂)
    have hm_dd : Measurable[MeasurableSpace.comap (fun ω l ↦ ΔB l ω) inferInstance]
        (fun ω ↦ ΔB l₁ ω * ΔB l₂ ω) :=
      ((measurable_pi_apply l₁).comp (comap_measurable (fun ω l ↦ ΔB l ω))).mul
        ((measurable_pi_apply l₂).comp (comap_measurable (fun ω l ↦ ΔB l ω)))
    have hind : IndepFun (fun ω ↦ g_i l₁ ω * g_i l₂ ω) (fun ω ↦ ΔB l₁ ω * ΔB l₂ ω) P :=
      (IndepFun_iff_Indep _ _ P).mpr <| (indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (hB.2.2.2 hst).2 hm_dd.comap_le)
        hsm_gg.measurable.comap_le).symm
    have hrew : (fun ω ↦ (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω)) =
        fun ω ↦ (g_i l₁ ω * g_i l₂ ω) * (ΔB l₁ ω * ΔB l₂ ω) := by ext ω; ring
    rw [hrew, hind.integral_fun_mul_eq_mul_integral ((hsm_gg.mono (ℱ.le _)).aestronglyMeasurable)
      ((hΔB_lp l₁).integrable_mul (hΔB_lp l₂)).aestronglyMeasurable,
      ((hB.2.2.2 hst).1.indepFun hne).integral_fun_mul_eq_mul_integral
        (hΔB_lp l₁).aestronglyMeasurable (hΔB_lp l₂).aestronglyMeasurable]
    have hd1_zero : ∫ ω, ΔB l₁ ω ∂P = 0 := by
      have hB1 := hB.coord_isFilteredPreBrownianReal l₁
      have heq : (fun ω ↦ ΔB l₁ ω) = B l₁ (gridTime Δ (k + 1)) - B l₁ (gridTime Δ k) := rfl
      rw [heq]
      exact (hB1.toIsPreBrownianReal.hasLaw_sub_of_le hst).integral_eq.trans
        integral_id_gaussianReal
    rw [hd1_zero, zero_mul, mul_zero]
  have heq_int : ∫ ω, ((X ((k : ℤ) + 1) ω).ofLp i) ^ 2 ∂P =
      ∫ ω, a_i ω ^ 2 ∂P + Δ * ∑ l : Fin m, ∫ ω, g_i l ω ^ 2 ∂P := by
    simp_rw [hexpand]
    have hint_mid_sum : Integrable (fun ω ↦ ∑ l : Fin m, 2 * (a_i ω * g_i l ω) * ΔB l ω) P :=
      integrable_finsetSum Finset.univ fun l _ ↦ hint_mid l
    have hint_left :
        Integrable (fun ω ↦ a_i ω ^ 2 + ∑ l : Fin m, 2 * (a_i ω * g_i l ω) * ΔB l ω) P :=
      hint_a.add hint_mid_sum
    have hint_right :
        Integrable (fun ω ↦ ∑ l₁ : Fin m, ∑ l₂ : Fin m,
          (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω)) P :=
      integrable_finsetSum Finset.univ fun l₁ _ ↦
        integrable_finsetSum Finset.univ fun l₂ _ ↦ hint_cross l₁ l₂
    rw [integral_add hint_left hint_right, integral_add hint_a hint_mid_sum,
      integral_finsetSum Finset.univ fun l _ ↦ hint_mid l,
      Finset.sum_eq_zero (fun l _ ↦ hzero_mid l), add_zero,
      integral_finsetSum Finset.univ fun l₁ _ ↦
        integrable_finsetSum Finset.univ fun l₂ _ ↦ hint_cross l₁ l₂]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l₂ _ ↦ hint_cross l₁ l₂,
      Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ hoff l₁ l₂ hne.symm)
        (fun hl ↦ absurd (Finset.mem_univ l₁) hl)]
    exact hdiag l₁
  change ∫ ω, ((X ((k : ℤ) + 1) ω).ofLp i) ^ 2 ∂P ≤ _
  rw [heq_int]
  have hxk_sq (r : Fin d) : Integrable (fun ω ↦ ((X (k : ℤ) ω).ofLp r) ^ 2) P :=
    (coord_memLp_of_memLp (ℱ.le _) hxk_sm hxk_lp r).integrable_sq
  have hxj_sq (r : Fin d) : Integrable (fun ω ↦ ((X j ω).ofLp r) ^ 2) P :=
    (coord_memLp_of_memLp (ℱ.le _) hxj_sm hxj_lp r).integrable_sq
  have hg_sq (l : Fin m) : Integrable (fun ω ↦ g_i l ω ^ 2) P := (hg_i_lp l).integrable_sq
  have h1 := (componentwiseKhasminskiiMatrix_iff.mp (lemma1 h22 hhΔ)).2.2
  have hpt (ω : Ω) :
      a_i ω ^ 2 + Δ * ∑ l : Fin m, g_i l ω ^ 2 ≤
        ((X (k : ℤ) ω).ofLp i) ^ 2 +
          Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * ((X (k : ℤ) ω).ofLp r) ^ 2 +
          Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * ((X j ω).ofLp r) ^ 2 := by
    have hkhas := h1 (X (k : ℤ) ω) (X j ω) i
    have hf2 : f_i ω ^ 2 ≤ 2 * L ^ 2 *
        (∑ r : Fin d, ((X (k : ℤ) ω).ofLp r) ^ 2 + ∑ r : Fin d, ((X j ω).ofLp r) ^ 2) := by
      have hc : |f_i ω| ≤ ‖f_k ω‖ := by
        simpa [f_i, Real.norm_eq_abs] using PiLp.norm_apply_le (f_k ω) i
      have hsq1 : f_i ω ^ 2 ≤ ‖f_k ω‖ ^ 2 := by
        simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
      have hsq2 : ‖f_k ω‖ ^ 2 ≤ (L * (‖X (k : ℤ) ω‖ + ‖X j ω‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hf_bd (X (k : ℤ) ω) (X j ω)) 2
      have h2sum : (‖X (k : ℤ) ω‖ + ‖X j ω‖) ^ 2 ≤ 2 * (‖X (k : ℤ) ω‖ ^ 2 + ‖X j ω‖ ^ 2) := by
        nlinarith [sq_nonneg (‖X (k : ℤ) ω‖ - ‖X j ω‖)]
      calc f_i ω ^ 2 ≤ L ^ 2 * (‖X (k : ℤ) ω‖ + ‖X j ω‖) ^ 2 :=
            (hsq1.trans hsq2).trans_eq (by ring)
        _ ≤ L ^ 2 * (2 * (‖X (k : ℤ) ω‖ ^ 2 + ‖X j ω‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2sum (sq_nonneg L)
        _ = 2 * L ^ 2 * (∑ r : Fin d, ((X (k : ℤ) ω).ofLp r) ^ 2 +
              ∑ r : Fin d, ((X j ω).ofLp r) ^ 2) := by
            simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]; ring
    have hexp : a_i ω ^ 2 + Δ * ∑ l : Fin m, g_i l ω ^ 2 =
        x_i ω ^ 2 + Δ * (2 * x_i ω * f_i ω + ∑ l : Fin m, g_i l ω ^ 2) + Δ ^ 2 * f_i ω ^ 2 := by
      dsimp [a_i]; ring
    have hrhs_eq :
        ((X (k : ℤ) ω).ofLp i) ^ 2 +
            Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * ((X (k : ℤ) ω).ofLp r) ^ 2 +
            Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * ((X j ω).ofLp r) ^ 2 =
          ((X (k : ℤ) ω).ofLp i) ^ 2 +
            Δ * (∑ r : Fin d, a i r * ((X (k : ℤ) ω).ofLp r) ^ 2 +
              ∑ r : Fin d, b i r * ((X j ω).ofLp r) ^ 2) +
            Δ ^ 2 * (2 * L ^ 2 * (∑ r : Fin d, ((X (k : ℤ) ω).ofLp r) ^ 2 +
              ∑ r : Fin d, ((X j ω).ofLp r) ^ 2)) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    rw [hexp, hrhs_eq]; dsimp only [x_i, f_i, g_i, f_k, g_k]; gcongr
  have hint_lhs : Integrable (fun ω ↦ a_i ω ^ 2 + Δ * ∑ l : Fin m, g_i l ω ^ 2) P :=
    hint_a.add ((integrable_finsetSum Finset.univ fun l _ ↦ hg_sq l).const_mul Δ)
  have hint_r1 : Integrable
      (fun ω ↦ Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * ((X (k : ℤ) ω).ofLp r) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun r _ ↦ (hxk_sq r).const_mul _).const_mul Δ
  have hint_r2 : Integrable
      (fun ω ↦ Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * ((X j ω).ofLp r) ^ 2) P :=
    (integrable_finsetSum Finset.univ fun r _ ↦ (hxj_sq r).const_mul _).const_mul Δ
  have hint_r12 : Integrable (fun ω ↦ ((X (k : ℤ) ω).ofLp i) ^ 2 +
      Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * ((X (k : ℤ) ω).ofLp r) ^ 2) P :=
    (hxk_sq i).add hint_r1
  have hint_rhs : Integrable (fun ω ↦ ((X (k : ℤ) ω).ofLp i) ^ 2 +
      Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * ((X (k : ℤ) ω).ofLp r) ^ 2 +
      Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * ((X j ω).ofLp r) ^ 2) P :=
    hint_r12.add hint_r2
  have hmono := integral_mono hint_lhs hint_rhs hpt
  have hleft_eq :
      ∫ ω, a_i ω ^ 2 + Δ * ∑ l : Fin m, g_i l ω ^ 2 ∂P =
        ∫ ω, a_i ω ^ 2 ∂P + Δ * ∑ l : Fin m, ∫ ω, g_i l ω ^ 2 ∂P := by
    rw [integral_add hint_a ((integrable_finsetSum Finset.univ fun l _ ↦ hg_sq l).const_mul Δ),
      integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hg_sq l]
  have hright_eq :
      ∫ ω, ((X (k : ℤ) ω).ofLp i) ^ 2 +
          Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * ((X (k : ℤ) ω).ofLp r) ^ 2 +
          Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * ((X j ω).ofLp r) ^ 2 ∂P =
        ∫ ω, ((X (k : ℤ) ω).ofLp i) ^ 2 ∂P +
          Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * ∫ ω, ((X (k : ℤ) ω).ofLp r) ^ 2 ∂P +
          Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * ∫ ω, ((X j ω).ofLp r) ^ 2 ∂P := by
    rw [integral_add hint_r12 hint_r2, integral_add (hxk_sq i) hint_r1,
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ (fun r _ ↦
        ((hxk_sq r).const_mul (a i r + 2 * L ^ 2 * Δ) :
          Integrable (fun ω ↦ (a i r + 2 * L ^ 2 * Δ) * ((X (k : ℤ) ω).ofLp r) ^ 2) P)),
      integral_finsetSum Finset.univ (fun r _ ↦
        ((hxj_sq r).const_mul (b i r + 2 * L ^ 2 * Δ) :
          Integrable (fun ω ↦ (b i r + 2 * L ^ 2 * Δ) * ((X j ω).ofLp r) ^ 2) P))]
    simp_rw [integral_const_mul]
  linarith [hmono, hleft_eq, hright_eq]

private lemma exists_changshu_margin {d : ℕ} [NeZero d] {a b : Fin d → Fin d → ℝ}
    {p : Fin d → ℝ} (hcs : ConditionChangshu a b p) (τ : ℝ≥0) :
    ∃ β ε : ℝ, 0 < β ∧ 0 < ε ∧
      ∀ i : Fin d, ∑ j : Fin d, (a i j + ε + Real.exp (β * (τ : ℝ)) * (b i j + ε)) * p j ≤
        -β * p i := by
  obtain ⟨hp_pos, hsum_neg⟩ := conditionChangshu_iff.mp hcs
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -(∑ j : Fin d, (a i j + b i j) * p j))
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ by
    linarith [hsum_neg i]
  have hδ_le (i : Fin d) : ∑ j : Fin d, (a i j + b i j) * p j ≤ -δ := by
    linarith [Finset.inf'_le (fun r ↦ -(∑ j : Fin d, (a r j + b r j) * p j)) (Finset.mem_univ i)]
  let P_max : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  let B_sum : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : Fin d, b i j * p j)
  let S_p : ℝ := ∑ j : Fin d, p j
  have hS_p_pos : 0 < S_p := Finset.sum_pos (fun j _ ↦ hp_pos j) Finset.univ_nonempty
  let φ (t : ℝ) : ℝ := (Real.exp (t * (τ : ℝ)) - 1) * B_sum + t * P_max
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    ((hφ_cont.continuousAt (x := 0)).preimage_mem_nhds
      (Iio_mem_nhds (show φ 0 < δ / 2 by simpa [φ] using half_pos hδ_pos)))
  let β : ℝ := r / 2
  have hβ_pos : 0 < β := half_pos hr_pos
  have hφβ : φ β < δ / 2 := hr_ball (show β ∈ Metric.ball 0 r by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hβ_pos]
    dsimp only [β]; linarith)
  let ε : ℝ := δ / (2 * (1 + Real.exp (β * (τ : ℝ))) * S_p)
  refine ⟨β, ε, hβ_pos, by positivity, fun i ↦ ?_⟩
  have hε_eq : ε * (1 + Real.exp (β * (τ : ℝ))) * S_p = δ / 2 := by
    dsimp [ε]
    have h1 : (1 + Real.exp (β * (τ : ℝ))) * S_p ≠ 0 := by positivity
    field_simp [h1]
  have h_expand :
      ∑ j : Fin d, (a i j + ε + Real.exp (β * (τ : ℝ)) * (b i j + ε)) * p j =
        (∑ j : Fin d, (a i j + b i j) * p j) +
          (Real.exp (β * (τ : ℝ)) - 1) * (∑ j : Fin d, b i j * p j) +
          ε * (1 + Real.exp (β * (τ : ℝ))) * S_p := by
    have hS : ε * (1 + Real.exp (β * (τ : ℝ))) * S_p =
        ∑ j : Fin d, ε * (1 + Real.exp (β * (τ : ℝ))) * p j := by
      dsimp [S_p]; rw [Finset.mul_sum]
    rw [hS, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h_exp_nn : 0 ≤ Real.exp (β * (τ : ℝ)) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg hβ_pos.le τ.coe_nonneg)]
  calc ∑ j : Fin d, (a i j + ε + Real.exp (β * (τ : ℝ)) * (b i j + ε)) * p j
      ≤ -δ + (Real.exp (β * (τ : ℝ)) - 1) * B_sum + δ / 2 := by
        rw [h_expand, hε_eq]; gcongr
        · exact hδ_le i
        · exact Finset.le_sup' (fun r ↦ ∑ j : Fin d, b r j * p j) (Finset.mem_univ i)
    _ = -δ + (φ β - β * P_max) + δ / 2 := by dsimp [φ]; ring
    _ ≤ -β * P_max := by linarith
    _ ≤ -β * p i := by
        linarith [mul_le_mul_of_nonneg_left (Finset.le_sup' p (Finset.mem_univ i)) hβ_pos.le]

private lemma one_sub_exp_neg_ge {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ 1 - Real.exp (-t) := by
  let ψ (x : ℝ) : ℝ := Real.exp (-x) - (1 - x + x ^ 2 / 2)
  have hderiv (x : ℝ) : HasDerivAt ψ (-Real.exp (-x) + (1 - x)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y + y ^ 2 / 2) (0 - 1 + 2 * x / 2) x := by
      simpa [Pi.sub_def, Pi.add_def] using
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)
    convert h1.sub h2 using 1; ring
  have hle : ψ t ≤ ψ 0 := antitone_of_hasDerivAt_nonpos hderiv
    (fun x ↦ show -Real.exp (-x) + (1 - x) ≤ 0 by linarith [Real.add_one_le_exp (-x)]) ht
  have h0 : ψ 0 = 0 := by simp [ψ]
  rw [h0] at hle; dsimp [ψ] at hle; linarith

private lemma mtem_exp_diff_bound {d : ℕ} {a b : Fin d → Fin d → ℝ}
    {p : Fin d → ℝ} {τ : ℝ≥0} {α β ε Δ L K₁ : ℝ}
    (hΔ_pos : 0 < Δ) (hK₁_pos : 0 < K₁) (hp_pos : ∀ i, 0 < p i)
    (ha_nn : ∀ i j, i ≠ j → 0 ≤ a i j) (hb_nn : ∀ i j, 0 ≤ b i j)
    (hdiag : ∀ i, 0 ≤ 1 - Real.exp (-α * Δ) + (a i i + 2 * L ^ 2 * Δ) * Δ)
    (h2L2Δ : 2 * L ^ 2 * Δ ≤ ε)
    (hcs_margin : ∀ i : Fin d,
      ∑ j : Fin d, (a i j + ε + Real.exp (β * (τ : ℝ)) * (b i j + ε)) * p j ≤ -β * p i)
    {M : ℤ → Fin d → ℝ} (i : Fin d) (l : ℕ) {j : ℤ}
    (hMl : ∀ r : Fin d, M (l : ℤ) r ≤ K₁ * p r * Real.exp (-β * (l : ℝ) * Δ))
    (hMj : ∀ r : Fin d, M j r ≤ K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ)))
    (hsucc : M ((l : ℤ) + 1) i ≤ M (l : ℤ) i +
      Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * M (l : ℤ) r +
      Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * M j r) :
    Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * M ((l : ℤ) + 1) i -
        Real.exp (α * (l : ℝ) * Δ) * M (l : ℤ) i ≤
      K₁ * p i * (Real.exp ((α - β) * ((l + 1 : ℕ) : ℝ) * Δ) -
        Real.exp ((α - β) * (l : ℝ) * Δ)) := by
  have hdiff_split :
      M ((l : ℤ) + 1) i - Real.exp (-α * Δ) * M (l : ℤ) i ≤
        (1 - Real.exp (-α * Δ) + (a i i + 2 * L ^ 2 * Δ) * Δ) * M (l : ℤ) i +
          Δ * ∑ r ∈ Finset.univ.erase i, (a i r + 2 * L ^ 2 * Δ) * M (l : ℤ) r +
          Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * M j r := by
    have hsum_er := Finset.add_sum_erase Finset.univ
      (fun r ↦ (a i r + 2 * L ^ 2 * Δ) * M (l : ℤ) r) (Finset.mem_univ i)
    rw [← hsum_er, mul_add] at hsucc; linarith
  have hsub_bd :
      M ((l : ℤ) + 1) i - Real.exp (-α * Δ) * M (l : ℤ) i ≤
        K₁ * Real.exp (-β * (l : ℝ) * Δ) * ((1 - Real.exp (-α * Δ)) * p i +
          Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ +
            Real.exp (β * (τ : ℝ)) * (b i r + 2 * L ^ 2 * Δ)) * p r) := by
    have h1 :
        (1 - Real.exp (-α * Δ) + (a i i + 2 * L ^ 2 * Δ) * Δ) * M (l : ℤ) i +
            Δ * ∑ r ∈ Finset.univ.erase i, (a i r + 2 * L ^ 2 * Δ) * M (l : ℤ) r +
            Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) * M j r ≤
          (1 - Real.exp (-α * Δ) + (a i i + 2 * L ^ 2 * Δ) * Δ) *
              (K₁ * p i * Real.exp (-β * (l : ℝ) * Δ)) +
            Δ * ∑ r ∈ Finset.univ.erase i,
              (a i r + 2 * L ^ 2 * Δ) * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)) +
            Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) *
              (K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ))) :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hMl i) (hdiag i))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦
          mul_le_mul_of_nonneg_left (hMl r)
            (add_nonneg (ha_nn i r (Finset.mem_erase.mp hr).1.symm) (by positivity))) hΔ_pos.le))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (hMj r)
            (add_nonneg (hb_nn i r) (by positivity))) hΔ_pos.le)
    have hsum_er := Finset.add_sum_erase Finset.univ
      (fun r ↦ (a i r + 2 * L ^ 2 * Δ) * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)))
      (Finset.mem_univ i)
    have hrew :
        (1 - Real.exp (-α * Δ) + (a i i + 2 * L ^ 2 * Δ) * Δ) *
              (K₁ * p i * Real.exp (-β * (l : ℝ) * Δ)) +
            Δ * ∑ r ∈ Finset.univ.erase i,
              (a i r + 2 * L ^ 2 * Δ) * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)) +
            Δ * ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) *
              (K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ))) =
          K₁ * Real.exp (-β * (l : ℝ) * Δ) * ((1 - Real.exp (-α * Δ)) * p i +
            Δ * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ +
              Real.exp (β * (τ : ℝ)) * (b i r + 2 * L ^ 2 * Δ)) * p r) := by
      have hs1 : ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)) =
          K₁ * Real.exp (-β * (l : ℝ) * Δ) * ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ) * p r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hs2 : ∑ r : Fin d, (b i r + 2 * L ^ 2 * Δ) *
            (K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ))) =
          K₁ * Real.exp (-β * (l : ℝ) * Δ) *
            ∑ r : Fin d, (Real.exp (β * (τ : ℝ)) * (b i r + 2 * L ^ 2 * Δ)) * p r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hmid :
          (1 - Real.exp (-α * Δ) + (a i i + 2 * L ^ 2 * Δ) * Δ) *
                (K₁ * p i * Real.exp (-β * (l : ℝ) * Δ)) +
              Δ * ∑ r ∈ Finset.univ.erase i,
                (a i r + 2 * L ^ 2 * Δ) * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)) =
            (1 - Real.exp (-α * Δ)) * (K₁ * p i * Real.exp (-β * (l : ℝ) * Δ)) +
              Δ * ∑ r : Fin d,
                (a i r + 2 * L ^ 2 * Δ) * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)) := by
        rw [← hsum_er]; ring
      rw [hmid, hs1, hs2]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
    exact (hdiff_split.trans h1).trans_eq hrew
  have hcs_bd :
      ∑ r : Fin d, (a i r + 2 * L ^ 2 * Δ + Real.exp (β * (τ : ℝ)) * (b i r + 2 * L ^ 2 * Δ)) *
        p r ≤ -β * p i := by
    refine (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right ?_ (hp_pos r).le).trans
      (hcs_margin i)
    have hexp_nn : 0 ≤ Real.exp (β * (τ : ℝ)) := (Real.exp_pos _).le
    nlinarith
  have h_u_eq : Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * M ((l : ℤ) + 1) i -
      Real.exp (α * (l : ℝ) * Δ) * M (l : ℤ) i =
      Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) *
        (M ((l : ℤ) + 1) i - Real.exp (-α * Δ) * M (l : ℤ) i) := by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, show α * ((l + 1 : ℕ) : ℝ) * Δ + -α * Δ =
      α * (l : ℝ) * Δ by push_cast; ring]
  have hexp_39 : Real.exp (α * Δ) - 1 - β * Δ * Real.exp (α * Δ) ≤ Real.exp ((α - β) * Δ) - 1 := by
    have h_le : 1 - β * Δ ≤ Real.exp (-β * Δ) := by linarith [Real.add_one_le_exp (-β * Δ)]
    calc Real.exp (α * Δ) - 1 - β * Δ * Real.exp (α * Δ)
        = (1 - β * Δ) * Real.exp (α * Δ) - 1 := by ring
      _ ≤ Real.exp (-β * Δ) * Real.exp (α * Δ) - 1 := by gcongr
      _ = Real.exp ((α - β) * Δ) - 1 := by rw [← Real.exp_add]; congr 2; ring
  have hexp_prod2 : Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * Real.exp (-β * (l : ℝ) * Δ) =
      Real.exp ((α - β) * (l : ℝ) * Δ) * Real.exp (α * Δ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have hexp_prod1 : Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * Real.exp (-β * (l : ℝ) * Δ) *
      (1 - Real.exp (-α * Δ)) = Real.exp ((α - β) * (l : ℝ) * Δ) * (Real.exp (α * Δ) - 1) := by
    rw [hexp_prod2, mul_assoc, mul_sub, mul_one, ← Real.exp_add,
      show α * Δ + -α * Δ = 0 by ring, Real.exp_zero]
  have hexp_diff : Real.exp ((α - β) * (l : ℝ) * Δ) * (Real.exp ((α - β) * Δ) - 1) =
      Real.exp ((α - β) * ((l + 1 : ℕ) : ℝ) * Δ) - Real.exp ((α - β) * (l : ℝ) * Δ) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; push_cast; ring
  calc Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * M ((l : ℤ) + 1) i -
        Real.exp (α * (l : ℝ) * Δ) * M (l : ℤ) i
      ≤ Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * (K₁ * Real.exp (-β * (l : ℝ) * Δ) *
          ((1 - Real.exp (-α * Δ)) * p i + Δ * (-β * p i))) := by
        rw [h_u_eq]
        exact mul_le_mul_of_nonneg_left (hsub_bd.trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs_bd hΔ_pos.le))
          (mul_nonneg hK₁_pos.le (Real.exp_pos _).le))) (Real.exp_pos _).le
    _ = K₁ * p i * ((Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * Real.exp (-β * (l : ℝ) * Δ) *
          (1 - Real.exp (-α * Δ))) - β * Δ *
          (Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * Real.exp (-β * (l : ℝ) * Δ))) := by ring
    _ = K₁ * p i * Real.exp ((α - β) * (l : ℝ) * Δ) *
          (Real.exp (α * Δ) - 1 - β * Δ * Real.exp (α * Δ)) := by
        rw [hexp_prod1, hexp_prod2]; ring
    _ ≤ K₁ * p i * Real.exp ((α - β) * (l : ℝ) * Δ) * (Real.exp ((α - β) * Δ) - 1) :=
        mul_le_mul_of_nonneg_left hexp_39
          (mul_nonneg (mul_nonneg hK₁_pos.le (hp_pos i).le) (Real.exp_pos _).le)
    _ = K₁ * p i * (Real.exp ((α - β) * ((l + 1 : ℕ) : ℝ) * Δ) -
          Real.exp ((α - β) * (l : ℝ) * Δ)) := by rw [mul_assoc, hexp_diff]

/-- Mean-square and almost-sure exponential stability of the MTEM method for any valid local
Lipschitz rate `L_loc`, truncation rate `h`, and matrix stability condition `ConditionChangshu`. -/
theorem theorem2 {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {L_loc : ℝ → ℝ}
    (hL : ∀ R : ℝ, 0 < R → 0 < L_loc R ∧
      ∀ x y x' y', ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x'‖ ≤ R → ‖y'‖ ≤ R →
        ‖f x y - f x' y'‖ ≤ L_loc R * (‖x - x'‖ + ‖y - y'‖) ∧
          ∑ l : Fin m, ‖g x y l - g x' y' l‖ ^ 2 ≤ (L_loc R * (‖x - x'‖ + ‖y - y'‖)) ^ 2)
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {p : Fin d → ℝ} (hcs : ConditionChangshu a b p)
    {Δstar : ℝ} {h : ℝ → ℝ} (hrate : IsMTEMTruncationRate Δstar L_loc h) :
    ∃ β > 0, ∃ Δ₀ ∈ Set.Ioc 0 Δstar, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
      (τ : ℝ) = (mBar : ℝ) * Δ →
        let X := mtemScheme B τ τf ξ f g (h Δ) Δ
        IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X := by
  have := hB.isProbabilityMeasure
  obtain ⟨hf_cont, hg_cont⟩ := continuous_of_ball_lipschitz hL
  obtain ⟨hΔstar_pos, hh_pos, _, _, hL_tend⟩ := isMTEMTruncationRate_iff.mp hrate
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, Δstar, ⟨hΔstar_pos, le_rfl⟩, fun Δ hΔ _ _ ↦ ?_⟩
    have hhΔ : 0 < h Δ := hh_pos Δ hΔ
    have hL_pos := (hL (h Δ) hhΔ).1
    have hgrowth := lemma2_of_assumption22 (assumption22_iff.mpr ⟨a, b, h22⟩) hhΔ hL_pos.le
      (hL (h Δ) hhΔ).2
    have hmem := mtemScheme_stronglyMeasurable_and_memLp hB hτf hξ hf_cont hg_cont hΔ.1
      hL_pos.le hgrowth.1 hgrowth.2
    have hmses : IsDiscreteMSES P Δ 1 (mtemScheme B τ τf ξ f g (h Δ) Δ) := by
      refine isDiscreteMSES_iff.mpr ⟨zero_lt_one,
        fun k ↦ (hmem k).2.integrable_norm_pow (by norm_num), 1, zero_lt_one, fun k ↦ ?_⟩
      have hzero : ∀ ω, ‖mtemScheme B τ τf ξ f g (h Δ) Δ (k : ℤ) ω‖ ^ 2 = 0 := fun ω ↦ by
        simp [EuclideanSpace.norm_sq_eq]
      simp_rw [hzero, integral_zero]
      exact mul_nonneg zero_le_one (Real.exp_pos _).le
    exact ⟨hmses, isDiscreteASES_of_isDiscreteMSES hΔ.1 hmses⟩
  have : NeZero d := ⟨hd⟩
  obtain ⟨ha_nn, hb_nn, _⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  obtain ⟨hp_pos, _⟩ := conditionChangshu_iff.mp hcs
  obtain ⟨β, ε, hβ_pos, hε_pos, hcs_margin⟩ := exists_changshu_margin hcs τ
  let α : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i i|) + β + 1
  have hα_pos : 0 < α := by
    obtain ⟨i₀⟩ := Finset.univ_nonempty (α := Fin d)
    dsimp [α]
    linarith [Finset.le_sup' (fun i ↦ |a i i|) (Finset.mem_univ i₀), abs_nonneg (a i₀ i₀)]
  have hα_diag (i : Fin d) : 1 ≤ α + a i i := by
    dsimp [α]
    linarith [Finset.le_sup' (fun j ↦ |a j j|) (Finset.mem_univ i), neg_le_abs (a i i)]
  obtain ⟨δ₁, hδ₁_pos, hδ₁_bd⟩ :=
    mem_nhdsGT_iff_exists_Ioc_subset.mp (hL_tend.eventually (ge_mem_nhds (half_pos hε_pos)))
  let Δ₀ : ℝ := min Δstar (min δ₁ (2 / α ^ 2))
  have hΔ₀_pos : 0 < Δ₀ := lt_min hΔstar_pos (lt_min hδ₁_pos (by positivity))
  refine ⟨β, hβ_pos, Δ₀, ⟨hΔ₀_pos, min_le_left _ _⟩, fun Δ hΔ mBar hτ_eq ↦ ?_⟩
  have hΔ_pos : 0 < Δ := hΔ.1
  let hΔ_val : ℝ := h Δ
  have hhΔ_pos : 0 < hΔ_val := hh_pos Δ ⟨hΔ_pos, hΔ.2.trans (min_le_left _ _)⟩
  let L : ℝ := L_loc hΔ_val
  obtain ⟨hL_pos, hLip⟩ := hL hΔ_val hhΔ_pos
  have hgrowth := lemma2_of_assumption22 (assumption22_iff.mpr ⟨a, b, h22⟩) hhΔ_pos hL_pos.le hLip
  have hΔ_δ₁ : Δ ∈ Set.Ioc 0 δ₁ := ⟨hΔ_pos, hΔ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have h2L2Δ : 2 * L ^ 2 * Δ ≤ ε := by linarith [show L ^ 2 * Δ ≤ ε / 2 from hδ₁_bd hΔ_δ₁]
  have hΔ_α : Δ ≤ 2 / α ^ 2 := hΔ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdiag_nonneg (i : Fin d) : 0 ≤ 1 - Real.exp (-α * Δ) + (a i i + 2 * L ^ 2 * Δ) * Δ := by
    have hexp_ge := one_sub_exp_neg_ge (mul_nonneg hα_pos.le hΔ_pos.le)
    rw [← neg_mul] at hexp_ge
    have h1 : α ^ 2 * Δ ≤ 2 := by rwa [le_div_iff₀ (sq_pos_of_pos hα_pos), mul_comm] at hΔ_α
    have hquad : 0 ≤ α * Δ - (α * Δ) ^ 2 / 2 + a i i * Δ := by
      have : 0 ≤ Δ * (α + a i i - α ^ 2 * Δ / 2) := mul_nonneg hΔ_pos.le (by linarith [hα_diag i])
      linarith
    have h3 : 0 ≤ 2 * L ^ 2 * Δ * Δ := by positivity
    linarith
  let X := mtemScheme B τ τf ξ f g hΔ_val Δ
  have hmem := mtemScheme_stronglyMeasurable_and_memLp hB hτf hξ hf_cont hg_cont hΔ_pos hL_pos.le
    hgrowth.1 hgrowth.2
  let p_min : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hp_pos j
  let K₁ : ℝ := max (∫ ω, ‖ξ ω‖ ^ 2 ∂P) 1 / p_min
  have hK₁_pos : 0 < K₁ := by positivity
  have h_nonpos (k : ℤ) (hk : k ≤ 0) (i : Fin d) :
      ∫ ω, ((X k ω).ofLp i) ^ 2 ∂P ≤ K₁ * p i * Real.exp (-β * (k : ℝ) * Δ) := by
    have heq : X k = fun ω ↦ ξ ω (clampDelayTime τ ((k : ℝ) * Δ)) :=
      funext fun ω ↦ mtemScheme_nonpos hk ω
    have hle_pt (ω : Ω) : ((X k ω).ofLp i) ^ 2 ≤ ‖ξ ω‖ ^ 2 := by
      have h1 : |(X k ω).ofLp i| ≤ ‖X k ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X k ω) i
      have h2 : ‖X k ω‖ ≤ ‖ξ ω‖ := by rw [heq]; exact (ξ ω).norm_coe_le_norm _
      simpa [sq_abs] using sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.trans h2)
    obtain ⟨hsm_xk, hlp_xk⟩ :=
      mtemScheme_nonpos_stronglyMeasurable_memLp (P := P) B τf hξ f g hΔ_val Δ hk
    have hint_le : ∫ ω, ((X k ω).ofLp i) ^ 2 ∂P ≤ ∫ ω, ‖ξ ω‖ ^ 2 ∂P :=
      integral_mono (coord_memLp_of_memLp (ℱ.le 0) hsm_xk hlp_xk i).integrable_sq
        (hξ.memLp.integrable_norm_pow (by norm_num)) hle_pt
    have hK₁p : ∫ ω, ‖ξ ω‖ ^ 2 ∂P ≤ K₁ * p i := by
      have hKm : max (∫ ω, ‖ξ ω‖ ^ 2 ∂P) 1 = K₁ * p_min := by
        dsimp [K₁]; field_simp [hp_min_pos.ne']
      exact (le_max_left _ 1).trans (hKm.le.trans
        (mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ i)) hK₁_pos.le))
    have hexp_ge : 1 ≤ Real.exp (-β * (k : ℝ) * Δ) := Real.one_le_exp_iff.mpr (by
      have hk_neg : 0 ≤ -(k : ℝ) := neg_nonneg.mpr (by exact_mod_cast hk)
      exact (mul_nonneg hk_neg (mul_nonneg hβ_pos.le hΔ_pos.le)).trans_eq (by ring))
    exact (hint_le.trans hK₁p).trans (le_mul_of_one_le_right
      (mul_nonneg hK₁_pos.le (hp_pos i).le) hexp_ge)
  have h_ind : ∀ n : ℕ, ∀ i : Fin d,
      ∫ ω, ((X (n : ℤ) ω).ofLp i) ^ 2 ∂P ≤ K₁ * p i * Real.exp (-β * (n : ℝ) * Δ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => intro i; simpa using h_nonpos 0 le_rfl i
      | succ n =>
        intro i
        let M (k : ℤ) (r : Fin d) : ℝ := ∫ ω, ((X k ω).ofLp r) ^ 2 ∂P
        let u (l : ℕ) : ℝ := Real.exp (α * (l : ℝ) * Δ) * M (l : ℤ) i
        have hstep_diff (l : ℕ) (hl : l ≤ n) :
            u (l + 1) - u l ≤
              K₁ * p i * (Real.exp ((α - β) * ((l + 1 : ℕ) : ℝ) * Δ) -
                Real.exp ((α - β) * (l : ℝ) * Δ)) := by
          let j := delayGridIdx τf Δ (l : ℤ)
          obtain ⟨_, hj_hi⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq l
          have hj_exp_le : Real.exp (-β * (j : ℝ) * Δ) ≤
              Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ) := by
            have hτ_bd : ((l : ℝ) - (j : ℝ)) * Δ ≤ (τ : ℝ) := by
              have hfl : (l : ℝ) - (j : ℝ) = (Int.floor (τf (gridTime Δ l) / Δ) : ℝ) := by
                dsimp [j]; rw [delayGridIdx_apply, Int.toNat_natCast]; push_cast; ring
              rw [hfl]
              exact ((mul_le_mul_of_nonneg_right (Int.floor_le _) hΔ_pos.le).trans_eq
                (div_mul_cancel₀ _ hΔ_pos.ne')).trans ((boundedDelay_iff.mp hτf).2 _).2
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          have hMj (r : Fin d) :
              M j r ≤ K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ)) := by
            have hj_raw : M j r ≤ K₁ * p r * Real.exp (-β * (j : ℝ) * Δ) := by
              by_cases hj0 : j ≤ 0
              · exact h_nonpos j hj0 r
              · have hj_nat : j.toNat < n + 1 := by omega
                have hj_eq : (j.toNat : ℤ) = j := by omega
                have hj_real : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hj_eq
                simpa [M, hj_eq, hj_real] using ih j.toNat hj_nat r
            exact hj_raw.trans (mul_le_mul_of_nonneg_left hj_exp_le
              (mul_nonneg hK₁_pos.le (hp_pos r).le))
          exact mtem_exp_diff_bound hΔ_pos hK₁_pos hp_pos ha_nn hb_nn hdiag_nonneg h2L2Δ
            hcs_margin i l (fun r ↦ ih l (Nat.lt_succ_of_le hl) r) hMj
            (mtemScheme_integral_coord_sq_succ_le hB hτf hξ hf_cont hg_cont h22 hhΔ_pos hΔ_pos
              hL_pos.le hgrowth.1 hgrowth.2 l i)
        have hsum_tele :
            u (n + 1) - u 0 ≤ K₁ * p i * (Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ) - 1) := by
          have hlhs : u (n + 1) - u 0 = ∑ l ∈ Finset.range (n + 1), (u (l + 1) - u l) := by
            simpa using (Finset.sum_range_sub u (n + 1)).symm
          have hrhs : K₁ * p i * (Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ) - 1) =
              ∑ l ∈ Finset.range (n + 1), K₁ * p i * (Real.exp ((α - β) * ((l + 1 : ℕ) : ℝ) * Δ) -
                Real.exp ((α - β) * (l : ℝ) * Δ)) := by
            rw [← Finset.mul_sum,
              Finset.sum_range_sub (fun l ↦ Real.exp ((α - β) * (l : ℝ) * Δ)) (n + 1)]
            simp
          rw [hlhs, hrhs]
          exact Finset.sum_le_sum fun l hl ↦
            hstep_diff l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
        have hu0 : u 0 ≤ K₁ * p i := by simpa [u] using h_nonpos 0 le_rfl i
        have hu_succ : u (n + 1) ≤ K₁ * p i * Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ) := by
          linarith
        have hpos_exp : 0 < Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δ) := Real.exp_pos _
        calc ∫ ω, ((X ((n + 1 : ℕ) : ℤ) ω).ofLp i) ^ 2 ∂P
            = u (n + 1) / Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δ) := by
              dsimp [u, M]; field_simp [hpos_exp.ne']
          _ ≤ (K₁ * p i * Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ)) /
                Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δ) :=
              div_le_div_of_nonneg_right hu_succ hpos_exp.le
          _ = K₁ * p i * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
              rw [mul_div_assoc, ← Real.exp_sub]; congr 2; push_cast; ring
  have hmses : IsDiscreteMSES P Δ β X := by
    let C : ℝ := K₁ * ∑ i : Fin d, p i
    refine isDiscreteMSES_iff.mpr ⟨hβ_pos, fun n ↦ (hmem n).2.integrable_norm_pow (by norm_num),
      C, mul_pos hK₁_pos (Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty), fun n ↦ ?_⟩
    have hnorm_eq :
        ∫ ω, ‖X (n : ℤ) ω‖ ^ 2 ∂P = ∑ i : Fin d, ∫ ω, ((X (n : ℤ) ω).ofLp i) ^ 2 ∂P := by
      simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact integral_finsetSum Finset.univ fun i _ ↦
        (coord_memLp_of_memLp (ℱ.le _) (hmem n).1 (hmem n).2 i).integrable_sq
    rw [hnorm_eq]
    exact (Finset.sum_le_sum fun i _ ↦ h_ind n i).trans_eq (by
      rw [← Finset.sum_mul]; congr 1; dsimp [C]; rw [Finset.mul_sum])
  exact ⟨hmses, isDiscreteASES_of_isDiscreteMSES hΔ_pos hmses⟩

/-- Mean-square and almost-sure exponential stability of the MTEM method directly from local
Lipschitz continuity (`Assumption21`), `ComponentwiseKhasminskiiMatrix`, and `ConditionChangshu`,
constructing a monotone local Lipschitz rate and truncation function `h`. -/
theorem theorem2_of_assumption21 {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g)
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {p : Fin d → ℝ} (hcs : ConditionChangshu a b p) :
    ∃ L_loc : ℝ → ℝ, ∃ Δstar : ℝ, ∃ h : ℝ → ℝ,
      IsMTEMTruncationRate Δstar L_loc h ∧
      ∃ β > 0, ∃ Δ₀ ∈ Set.Ioc 0 Δstar, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ,
        (τ : ℝ) = (mBar : ℝ) * Δ →
          let X := mtemScheme B τ τf ξ f g (h Δ) Δ
          IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X := by
  obtain ⟨L_loc, hL_pos, hL_mono, hL_bd⟩ := h21.exists_monotone_lipschitz_bound
  obtain ⟨Δstar, h, hrate⟩ := exists_isMTEMTruncationRate L_loc hL_pos hL_mono
  obtain ⟨β, hβ, Δ₀, hΔ₀, hstab⟩ :=
    theorem2 hB hτf hξ (fun R hR ↦ ⟨hL_pos R hR, hL_bd R hR⟩) h22 hcs hrate
  exact ⟨L_loc, Δstar, h, hrate, β, hβ, Δ₀, hΔ₀, hstab⟩

end MTEMStability

end Papers.arxiv_2306_12116

end
end
