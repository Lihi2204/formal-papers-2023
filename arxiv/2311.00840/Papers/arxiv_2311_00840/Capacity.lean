module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Gretta, Eric Price, "Sharp Noisy
   Binary Search with Monotonic Probabilities", arXiv:2311.00840,
   https://arxiv.org/abs/2311.00840. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00840.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Asymmetric Channel Capacity, Optimality, and Quantile Bounds

Formalizes the information capacity `C_{τ, ε}` of the `(τ, ε)`-binary asymmetric channel, its
characterization via `q = bacOptQ τ ε`, Lemma `lem:bayesgain`, Lemma `lem:capacitybounds`, and the
`|q - 1/2|` bound from Appendix A of Lucas Gretta and Eric Price, *Sharp Noisy Binary Search with
Monotonic Probabilities* (`arXiv:2311.00840`).

## Main results

* `bacOptQ_mem_Ioo`, `bacMutualInfo_eq_bacCapacity`, `bacMutualInfo_le_bacCapacity`,
  `bacCapacity_eq_sSup`: optimality of `q = bacOptQ τ ε` and equivalence of Eqs. (1), (11), (12).
* `bacCapacity_half`, `bacOptQ_half`, `dFactor_half`: specialization to `τ = 1 / 2`.
* `bacCapacity_eq_kl_high`, `bacCapacity_eq_kl_low`: Lemma `lem:bayesgain` (Appendix A).
* `bacCapacity_lower_bound`, `bacCapacity_upper_bound`: Lemma `lem:capacitybounds` (Appendix A).
* `abs_two_mul_bacOptQ_sub_one_le_half`, `abs_bacOptQ_sub_half_le`: bounds on `|q - 1 / 2|`
  (Appendix A unnumbered lemma).
-/

public section

namespace Papers.arxiv_2311_00840

/-! ### Helper derivatives and domain inequalities -/

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private theorem log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

private theorem hasDerivAt_const_add_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c + t) 1 x := by
  convert (hasDerivAt_const x c).add (hasDerivAt_id x) using 1
  · funext t; rfl
  · ring

private theorem hasDerivAt_const_sub_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ => c - t) (-1) x := by
  convert (hasDerivAt_const x c).sub (hasDerivAt_id x) using 1
  · funext t; rfl
  · ring

private theorem hasDerivAt_id_sub_const (c x : ℝ) :
    HasDerivAt (fun t : ℝ => t - c) 1 x := by
  convert (hasDerivAt_id x).sub (hasDerivAt_const x c) using 1
  · funext t; rfl
  · ring

private theorem hasDerivAt_binEntropy_add {τ t : ℝ} (hp0 : 0 < τ + t) (hp1 : τ + t < 1) :
    HasDerivAt (fun s => Real.binEntropy (τ + s))
      (Real.log (1 - (τ + t)) - Real.log (τ + t)) t := by
  simpa [Function.comp_def] using
    HasDerivAt.comp t (Real.hasDerivAt_binEntropy hp0.ne' hp1.ne) (hasDerivAt_const_add_id τ t)

private theorem hasDerivAt_binEntropy_sub {τ t : ℝ} (hm0 : 0 < τ - t) (hm1 : τ - t < 1) :
    HasDerivAt (fun s => Real.binEntropy (τ - s))
      (-(Real.log (1 - (τ - t)) - Real.log (τ - t))) t := by
  simpa [Function.comp_def] using
    HasDerivAt.comp t (Real.hasDerivAt_binEntropy hm0.ne' hm1.ne) (hasDerivAt_const_sub_id τ t)

private theorem hasDerivAt_log_one_sub_div {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => Real.log (1 - t) - Real.log t) (-1 / (x * (1 - x))) x := by
  have h2 : HasDerivAt (fun t => Real.log (1 - t)) (-1 / (1 - x)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_const_sub_id 1 x).log (sub_pos.2 hx1).ne'
  have hsub := h2.sub (Real.hasDerivAt_log hx0.ne')
  convert hsub using 1
  have h1x : 1 - x ≠ 0 := (sub_pos.2 hx1).ne'
  field_simp [hx0.ne', h1x]
  ring

private theorem strictAntiOn_deriv_binEntropy :
    StrictAntiOn (fun x => Real.log (1 - x) - Real.log x) (Set.Ioo 0 1) := by
  intro a ha b hb hab
  have h1 : Real.log (1 - b) < Real.log (1 - a) :=
    Real.log_lt_log (sub_pos.2 hb.2) (by linarith)
  have h2 : Real.log a < Real.log b := Real.log_lt_log ha.1 hab
  linarith

/-- Uniform bound `ε / (τ * (1 - τ)) ≤ 1` whenever `0 < τ < 1` and `ε ≤ min(τ, 1 - τ) / 2`. -/
theorem eps_div_tau_mul_one_sub_tau_le_one {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    ε / (τ * (1 - τ)) ≤ 1 := by
  have hden : 0 < τ * (1 - τ) := mul_pos hτ0 (sub_pos.2 hτ1)
  rw [div_le_one hden]
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  by_cases hhalf : τ ≤ 1 / 2 <;> nlinarith

/-! ### First-order optimality and BAC capacity maximization -/

/-- First-order optimality condition: `H'(τ + (2q - 1)ε) = (H(τ + ε) - H(τ - ε)) / (2ε)`. -/
theorem deriv_binEntropy_pBar_eq {τ ε : ℝ} (hε0 : 0 < ε) :
    Real.log (1 - (τ + (2 * bacOptQ τ ε - 1) * ε)) -
      Real.log (τ + (2 * bacOptQ τ ε - 1) * ε) =
      (Real.binEntropy (τ + ε) - Real.binEntropy (τ - ε)) / (2 * ε) := by
  have hz : 0 < bacZ τ ε := bacZ_pos τ ε
  have hz1 : 0 < 1 + bacZ τ ε := by linarith
  have h1p : τ + (2 * bacOptQ τ ε - 1) * ε = bacZ τ ε / (1 + bacZ τ ε) :=
    tau_add_two_mul_bacOptQ_sub_one_mul_eps_eq_div hε0
  have h2p : 1 - (τ + (2 * bacOptQ τ ε - 1) * ε) = 1 / (1 + bacZ τ ε) := by
    have := one_sub_tau_sub_two_mul_bacOptQ_sub_one_mul_eps (τ := τ) hε0
    linarith
  rw [h2p, h1p, Real.log_div one_ne_zero hz1.ne', Real.log_one, Real.log_div hz.ne' hz1.ne',
    log_bacZ]
  ring

/-- The capacity-achieving input bias `bacOptQ τ ε` lies strictly inside `(0, 1)`. -/
theorem bacOptQ_mem_Ioo {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hεl : ε < τ) (hεr : ε < 1 - τ) :
    bacOptQ τ ε ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlt : τ - ε < τ + ε := by linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Real.binEntropy
    (fun x => Real.log (1 - x) - Real.log x) hlt Real.binEntropy_continuous.continuousOn
    (fun x hx => Real.hasDerivAt_binEntropy (by linarith [hx.1]) (by linarith [hx.2]))
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  have hξ1 : ξ < 1 := by linarith [hξ.2]
  have hdenom : (τ + ε) - (τ - ε) = 2 * ε := by ring
  rw [hdenom] at hslope
  have hlog_eq : Real.log ((1 - ξ) / ξ) = Real.log (1 / bacZ τ ε) := by
    rw [Real.log_div (sub_pos.2 hξ1).ne' hξ0.ne', hslope, one_div, Real.log_inv, log_bacZ]
    ring
  have hratio : (1 - ξ) / ξ = 1 / bacZ τ ε :=
    Real.log_injOn_pos (div_pos (sub_pos.2 hξ1) hξ0) (one_div_pos.2 (bacZ_pos τ ε)) hlog_eq
  have hzpos : 0 < bacZ τ ε := bacZ_pos τ ε
  have hz1pos : 0 < 1 + bacZ τ ε := by linarith
  have hξeq : ξ = 1 - 1 / (1 + bacZ τ ε) := by
    have hmul : (1 - ξ) * bacZ τ ε = ξ := by
      have := congrArg (fun u => u * (ξ * bacZ τ ε)) hratio
      field_simp [hξ0.ne', hzpos.ne'] at this
      linarith
    field_simp [hz1pos.ne']
    linarith
  have hbar := tau_add_two_mul_bacOptQ_sub_one_mul_eps (τ := τ) hε0
  constructor <;> nlinarith [hξ.1, hξ.2]

/-- `bacOptQ τ ε` maximizes `bacMutualInfo τ ε q` over all `q ∈ [0, 1]`. -/
theorem bacMutualInfo_le_bacCapacity {τ ε q : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hεl : ε < τ) (hεr : ε < 1 - τ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bacMutualInfo τ ε q ≤ bacCapacity τ ε := by
  set qStar := bacOptQ τ ε
  have hqStar : qStar ∈ Set.Ioo (0 : ℝ) 1 := bacOptQ_mem_Ioo hτ0 hτ1 hε0 hεl hεr
  rw [← bacMutualInfo_eq_bacCapacity hε0]
  let f : ℝ → ℝ := fun x => bacMutualInfo τ ε x
  let f' : ℝ → ℝ := fun x =>
    (2 * ε * (Real.log (1 - (τ + (2 * x - 1) * ε)) - Real.log (τ + (2 * x - 1) * ε)) +
      Real.binEntropy (τ - ε) - Real.binEntropy (τ + ε)) / Real.log 2
  have hf_deriv : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x hx
    have hp0 : 0 < τ + (2 * x - 1) * ε := by nlinarith [hx.1]
    have hp1 : τ + (2 * x - 1) * ε < 1 := by nlinarith [hx.2]
    have hlin : HasDerivAt (fun t => (1 - t) * (τ - ε) + t * (τ + ε)) (2 * ε) x := by
      have h1 := (hasDerivAt_const_sub_id 1 x).mul_const (τ - ε)
      have h2 := (hasDerivAt_id x).mul_const (τ + ε)
      convert h1.add h2 using 1
      · funext t; simp [id]
      · ring
    have hcomp : HasDerivAt (fun t => Real.binEntropy ((1 - t) * (τ - ε) + t * (τ + ε)))
        ((Real.log (1 - (τ + (2 * x - 1) * ε)) - Real.log (τ + (2 * x - 1) * ε)) * (2 * ε)) x := by
      have hbe := Real.hasDerivAt_binEntropy hp0.ne' hp1.ne
      have hpt : (1 - x) * (τ - ε) + x * (τ + ε) = τ + (2 * x - 1) * ε := by ring
      rw [← hpt] at hbe
      simpa only [Function.comp_def, hpt] using HasDerivAt.comp x hbe hlin
    have h2 := (hasDerivAt_const_sub_id 1 x).mul_const (Real.binEntropy (τ - ε))
    have h3 := (hasDerivAt_id x).mul_const (Real.binEntropy (τ + ε))
    convert ((hcomp.sub h2).sub h3).div_const (Real.log 2) using 1
    · funext t
      simp only [f, Pi.sub_apply, id]
      exact (eq_div_iff log_two_ne_zero).2 (bacMutualInfo_mul_log_two τ ε t)
    · dsimp only [f']
      field_simp [log_two_ne_zero]
      ring
  have hf'_zero : f' qStar = 0 := by
    dsimp only [f']
    rw [deriv_binEntropy_pBar_eq hε0]
    field_simp [hε0.ne', log_two_ne_zero]
    ring
  rcases lt_trichotomy q qStar with hlt | rfl | hgt
  · have hcont : ContinuousOn f (Set.Icc q qStar) := fun x hx =>
      (hf_deriv x ⟨hq0.trans hx.1, hx.2.trans hqStar.2.le⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont
      (fun x hx => hf_deriv x ⟨hq0.trans hx.1.le, hx.2.le.trans hqStar.2.le⟩)
    have hfc_pos : 0 ≤ f' c := by
      rw [← hf'_zero]
      have hpc : τ + (2 * c - 1) * ε ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hc.1, hq0], by nlinarith [hc.2, hqStar.2]⟩
      have hpq : τ + (2 * qStar - 1) * ε ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hqStar.1], by nlinarith [hqStar.2]⟩
      have hanti := strictAntiOn_deriv_binEntropy hpc hpq (by nlinarith [hc.2])
      exact div_le_div_of_nonneg_right (by nlinarith) log_two_pos.le
    have hdiff : 0 ≤ f qStar - f q := by
      have : 0 ≤ (f qStar - f q) / (qStar - q) := by rw [← hslope]; exact hfc_pos
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => by linarith [h.2])
    linarith
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc qStar q) := fun x hx =>
      (hf_deriv x ⟨hqStar.1.le.trans hx.1, hx.2.trans hq1⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt hcont
      (fun x hx => hf_deriv x ⟨hqStar.1.le.trans hx.1.le, hx.2.le.trans hq1⟩)
    have hfc_nonpos : f' c ≤ 0 := by
      rw [← hf'_zero]
      have hpc : τ + (2 * c - 1) * ε ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hc.1, hqStar.1], by nlinarith [hc.2, hq1]⟩
      have hpq : τ + (2 * qStar - 1) * ε ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by nlinarith [hqStar.1], by nlinarith [hqStar.2]⟩
      have hanti := strictAntiOn_deriv_binEntropy hpq hpc (by nlinarith [hc.1])
      exact div_le_div_of_nonneg_right (by nlinarith) log_two_pos.le
    have hdiff : f q - f qStar ≤ 0 := by
      have : (f q - f qStar) / (q - qStar) ≤ 0 := by rw [← hslope]; exact hfc_nonpos
      have hpos : 0 < q - qStar := sub_pos.2 hgt
      exact (div_nonpos_iff.1 this).elim (fun h => by linarith [h.2]) (fun h => h.1)
    linarith

/-- Eq. `eq:Ctaueps`: `C_{τ, ε} = sup_{q ∈ [0, 1]} bacMutualInfo τ ε q`. -/
theorem bacCapacity_eq_sSup {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hεl : ε < τ) (hεr : ε < 1 - τ) :
    bacCapacity τ ε = sSup (bacMutualInfo τ ε '' Set.Icc 0 1) := by
  have hq := bacOptQ_mem_Ioo hτ0 hτ1 hε0 hεl hεr
  refine le_antisymm ?_ ?_
  · rw [← bacMutualInfo_eq_bacCapacity hε0]
    refine le_csSup ⟨bacCapacity τ ε, ?_⟩ ⟨bacOptQ τ ε, ⟨hq.1.le, hq.2.le⟩, rfl⟩
    rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
    exact bacMutualInfo_le_bacCapacity hτ0 hτ1 hε0 hεl hεr hq0 hq1
  · refine csSup_le ⟨bacMutualInfo τ ε 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
    exact bacMutualInfo_le_bacCapacity hτ0 hτ1 hε0 hεl hεr hq0 hq1

/-- `bacCapacity τ ε ≤ 1`. -/
theorem bacCapacity_le_one {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hεl : ε < τ) (hεr : ε < 1 - τ) :
    bacCapacity τ ε ≤ 1 := by
  rw [← bacMutualInfo_eq_bacCapacity hε0]
  have hq := bacOptQ_mem_Ioo hτ0 hτ1 hε0 hεl hεr
  exact bacMutualInfo_le_one hτ0 hτ1 hε0.le hεl hεr hq.1.le hq.2.le

/-! ### Lemma `lem:capacitybounds` (Appendix A) -/

/-- Lemma `lem:capacitybounds` (lower bound): for `0 < ε ≤ min(τ, 1 - τ) / 2`,
`ε² / (2 ln 2 · τ(1 - τ)) ≤ C_{τ, ε}`. -/
theorem bacCapacity_lower_bound {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    ε ^ 2 / (2 * Real.log 2 * τ * (1 - τ)) ≤ bacCapacity τ ε := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hεl : ε < τ := by linarith
  have hεr : ε < 1 - τ := by linarith
  have hhalf := bacMutualInfo_le_bacCapacity (q := 1 / 2) hτ0 hτ1 hε0 hεl hεr
    (by norm_num) (by norm_num)
  have hmi : bacMutualInfo τ ε (1 / 2) =
      (Real.binEntropy τ - (Real.binEntropy (τ + ε) + Real.binEntropy (τ - ε)) / 2) /
        Real.log 2 := by
    rw [eq_div_iff log_two_ne_zero, bacMutualInfo_mul_log_two]
    have hm : (1 - (1 / 2 : ℝ)) * (τ - ε) + (1 / 2 : ℝ) * (τ + ε) = τ := by ring
    rw [hm]; ring
  refine le_trans ?_ hhalf
  rw [hmi]
  have htarget : ε ^ 2 / (2 * τ * (1 - τ)) ≤
      Real.binEntropy τ - (Real.binEntropy (τ + ε) + Real.binEntropy (τ - ε)) / 2 := by
    let F : ℝ → ℝ := fun t =>
      Real.binEntropy τ - (Real.binEntropy (τ + t) + Real.binEntropy (τ - t)) / 2 -
        t ^ 2 / (2 * τ * (1 - τ))
    let F' : ℝ → ℝ := fun t =>
      -((Real.log (1 - (τ + t)) - Real.log (τ + t)) -
        (Real.log (1 - (τ - t)) - Real.log (τ - t))) / 2 - t / (τ * (1 - τ))
    let F'' : ℝ → ℝ := fun t =>
      (1 / ((τ + t) * (1 - (τ + t))) + 1 / ((τ - t) * (1 - (τ - t)))) / 2 -
        1 / (τ * (1 - τ))
    have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt F (F' t) t := by
      intro t ht
      have hplus := hasDerivAt_binEntropy_add (τ := τ) (t := t) (by linarith [ht.1])
        (by linarith [ht.2])
      have hminus := hasDerivAt_binEntropy_sub (τ := τ) (t := t) (by linarith [ht.2])
        (by linarith [ht.1])
      have hquad : HasDerivAt (fun s => s ^ 2 / (2 * τ * (1 - τ))) (t / (τ * (1 - τ))) t := by
        convert (hasDerivAt_pow 2 t).div_const (2 * τ * (1 - τ)) using 1
        have hd : τ * (1 - τ) ≠ 0 := (mul_pos hτ0 (sub_pos.2 hτ1)).ne'
        field_simp [hd]
        norm_num
        ring
      convert ((hasDerivAt_const t (Real.binEntropy τ)).sub
        ((hplus.add hminus).div_const 2)).sub hquad using 1
      simp only [F']; ring
    have hF'_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt F' (F'' t) t := by
      intro t ht
      have hp := hasDerivAt_log_one_sub_div (x := τ + t) (by linarith [ht.1]) (by linarith [ht.2])
      have hm := hasDerivAt_log_one_sub_div (x := τ - t) (by linarith [ht.2]) (by linarith [ht.1])
      have hplus : HasDerivAt (fun s => Real.log (1 - (τ + s)) - Real.log (τ + s))
          (-1 / ((τ + t) * (1 - (τ + t)))) t := by
        simpa [Function.comp_def] using HasDerivAt.comp t hp (hasDerivAt_const_add_id τ t)
      have hminus : HasDerivAt (fun s => Real.log (1 - (τ - s)) - Real.log (τ - s))
          (1 / ((τ - t) * (1 - (τ - t)))) t := by
        have hc := HasDerivAt.comp t hm (hasDerivAt_const_sub_id τ t)
        simpa [Function.comp_def, neg_div] using hc
      have hlin : HasDerivAt (fun s => s / (τ * (1 - τ))) (1 / (τ * (1 - τ))) t := by
        simpa using (hasDerivAt_id t).div_const (τ * (1 - τ))
      convert (((hplus.sub hminus).neg).div_const 2).sub hlin using 1
      simp only [F'']; ring
    have hF''_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) ε, 0 ≤ F'' t := by
      intro t ht
      simp only [F'']
      have hp1 : 0 < τ + t := by linarith [ht.1]
      have hp2 : 0 < 1 - (τ + t) := by linarith [ht.2]
      have hm1 : 0 < τ - t := by linarith [ht.2]
      have hm2 : 0 < 1 - (τ - t) := by linarith [ht.1]
      have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
      have hsplit : ∀ x : ℝ, 0 < x → 0 < 1 - x →
          1 / (x * (1 - x)) = 1 / x + 1 / (1 - x) := fun x hx1 hx2 => by
        field_simp [hx1.ne', hx2.ne']; ring
      rw [hsplit (τ + t) hp1 hp2, hsplit (τ - t) hm1 hm2, hsplit τ hτ0 h1τ]
      have hsum1 : 2 / τ ≤ 1 / (τ + t) + 1 / (τ - t) := by
        rw [← sub_nonneg, show 1 / (τ + t) + 1 / (τ - t) - 2 / τ =
          2 * t ^ 2 / (τ * (τ + t) * (τ - t)) by field_simp [hτ0.ne', hp1.ne', hm1.ne']; ring]
        positivity
      have hsum2 : 2 / (1 - τ) ≤ 1 / (1 - (τ + t)) + 1 / (1 - (τ - t)) := by
        rw [← sub_nonneg, show 1 / (1 - (τ + t)) + 1 / (1 - (τ - t)) - 2 / (1 - τ) =
          2 * t ^ 2 / ((1 - τ) * (1 - (τ + t)) * (1 - (τ - t))) by
          field_simp [h1τ.ne', hp2.ne', hm2.ne']; ring]
        positivity
      linarith [show (2 / τ + 2 / (1 - τ)) / 2 = 1 / τ + 1 / (1 - τ) by ring]
    have hF'_mono : MonotoneOn F' (Set.Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
      (fun t ht => (hF'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hF'_deriv t (interior_subset ht)).deriv ▸ hF''_nonneg t (interior_subset ht))
    have hF'_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) ε, 0 ≤ F' t := fun t ht =>
      (show F' 0 = 0 by simp [F']) ▸ hF'_mono ⟨le_rfl, hε0.le⟩ ht ht.1
    have hF_mono : MonotoneOn F (Set.Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
      (fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => (hF_deriv t (interior_subset ht)).deriv ▸ hF'_nonneg t (interior_subset ht))
    have hge : 0 ≤ F ε :=
      (show F 0 = 0 by simp [F]) ▸ hF_mono ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0.le
    dsimp only [F] at hge
    linarith
  have hdiv := div_le_div_of_nonneg_right htarget log_two_pos.le
  refine le_trans ?_ hdiv
  rw [div_div, show 2 * Real.log 2 * τ * (1 - τ) = 2 * τ * (1 - τ) * Real.log 2 by ring]

/-- Capacity `bacCapacity τ ε` is strictly positive whenever `0 < τ < 1` and
`0 < ε ≤ min(τ, 1 - τ) / 2`. -/
theorem bacCapacity_pos {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    0 < bacCapacity τ ε := by
  have hlo := bacCapacity_lower_bound hτ0 hτ1 hε0 hε
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  have hl2 : 0 < Real.log 2 := log_two_pos
  have hpos : 0 < ε ^ 2 / (2 * Real.log 2 * τ * (1 - τ)) := by positivity
  linarith

/-- Lemma `lem:capacitybounds` (upper bound): for `0 < ε ≤ min(τ, 1 - τ) / 2`,
`C_{τ, ε} ≤ ε² / (ln 2 · τ(1 - τ))`. -/
theorem bacCapacity_upper_bound {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    bacCapacity τ ε ≤ ε ^ 2 / (Real.log 2 * τ * (1 - τ)) := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hεl : ε < τ := by linarith
  have hεr : ε < 1 - τ := by linarith
  have hq := bacOptQ_mem_Ioo hτ0 hτ1 hε0 hεl hεr
  rw [← bacMutualInfo_eq_bacCapacity hε0]
  set q := bacOptQ τ ε
  let M : ℝ := 2 / (τ * (1 - τ))
  let ψ : ℝ → ℝ := fun x => Real.binEntropy x + (M / 2) * (x - τ) ^ 2
  let ψ' : ℝ → ℝ := fun x => (Real.log (1 - x) - Real.log x) + M * (x - τ)
  let ψ'' : ℝ → ℝ := fun x => -1 / (x * (1 - x)) + M
  have hψ_deriv : ∀ x ∈ Set.Icc (τ - ε) (τ + ε), HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : x < 1 := by linarith [hx.2]
    have hbe := Real.hasDerivAt_binEntropy (p := x) hx0.ne' hx1.ne
    have hsub := hasDerivAt_id_sub_const τ x
    have hsq : HasDerivAt (fun t => (t - τ) ^ 2) (2 * (x - τ)) x := by
      have hc := HasDerivAt.comp x (hasDerivAt_pow 2 (x - τ)) hsub
      convert hc using 1
      · funext t; rfl
      · norm_num
    have hquad : HasDerivAt (fun t => (M / 2) * (t - τ) ^ 2) (M * (x - τ)) x := by
      convert hsq.const_mul (M / 2) using 1; ring
    exact hbe.add hquad
  have hψ'_deriv : ∀ x ∈ Set.Icc (τ - ε) (τ + ε), HasDerivAt ψ' (ψ'' x) x := by
    intro x hx
    have hbe := hasDerivAt_log_one_sub_div (x := x) (by linarith [hx.1]) (by linarith [hx.2])
    have hlin : HasDerivAt (fun t => M * (t - τ)) M x := by
      simpa using (hasDerivAt_id_sub_const τ x).const_mul M
    exact hbe.add hlin
  have hψ''_nonneg : ∀ x ∈ Set.Icc (τ - ε) (τ + ε), 0 ≤ ψ'' x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
    have hprod : τ * (1 - τ) / 2 ≤ x * (1 - x) := by
      have hleft : τ * (1 - τ) / 2 ≤ (τ - ε) * (1 - (τ - ε)) := by nlinarith
      have hright : τ * (1 - τ) / 2 ≤ (τ + ε) * (1 - (τ + ε)) := by nlinarith
      have hconc : 0 ≤ (x - (τ - ε)) * ((τ + ε) - x) :=
        mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)
      have hid : 2 * ε * (x * (1 - x)) =
          ((τ + ε) - x) * ((τ - ε) * (1 - (τ - ε))) +
            (x - (τ - ε)) * ((τ + ε) * (1 - (τ + ε))) +
            2 * ε * ((x - (τ - ε)) * ((τ + ε) - x)) := by ring
      have hge : 2 * ε * (τ * (1 - τ) / 2) ≤ 2 * ε * (x * (1 - x)) := by
        rw [hid]
        nlinarith [hx.1, hx.2, hleft, hright, hconc]
      nlinarith
    simp only [ψ'', M]
    rw [neg_div, neg_add_eq_sub, sub_nonneg, div_le_div_iff₀ (mul_pos hx0 hx1) (mul_pos hτ0 h1τ)]
    linarith
  have hconv : ConvexOn ℝ (Set.Icc (τ - ε) (τ + ε)) ψ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (τ - ε) (τ + ε))
      (fun x hx => (hψ_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hψ_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hψ'_deriv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hψ''_nonneg x (interior_subset hx))
  have hle := hconv.2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (sub_nonneg.2 hq.2.le) hq.1.le
    (by ring)
  simp only [smul_eq_mul, ψ] at hle
  have hsq1 : ((1 - q) * (τ - ε) + q * (τ + ε) - τ) ^ 2 = (2 * q - 1) ^ 2 * ε ^ 2 := by ring
  have hsq2 : (τ - ε - τ) ^ 2 = ε ^ 2 := by ring
  have hsq3 : (τ + ε - τ) ^ 2 = ε ^ 2 := by ring
  rw [hsq1, hsq2, hsq3] at hle
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  have hMnn : 0 ≤ M / 2 := by dsimp [M]; positivity
  have hsqnn : 0 ≤ (M / 2) * ((2 * q - 1) ^ 2 * ε ^ 2) := by positivity
  have hmi_nats : Real.binEntropy ((1 - q) * (τ - ε) + q * (τ + ε)) -
      (1 - q) * Real.binEntropy (τ - ε) - q * Real.binEntropy (τ + ε) ≤ (M / 2) * ε ^ 2 := by
    linarith
  have hlhs : bacMutualInfo τ ε q =
      (Real.binEntropy ((1 - q) * (τ - ε) + q * (τ + ε)) -
        (1 - q) * Real.binEntropy (τ - ε) - q * Real.binEntropy (τ + ε)) / Real.log 2 :=
    (eq_div_iff log_two_ne_zero).2 (bacMutualInfo_mul_log_two τ ε q)
  rw [hlhs]
  refine (div_le_div_of_nonneg_right hmi_nats log_two_pos.le).trans_eq ?_
  dsimp [M]
  field_simp [(mul_pos hτ0 h1τ).ne', log_two_ne_zero]

/-! ### Bounds on `bacOptQ` (Appendix A unnumbered lemma and `|2q - 1| ≤ 1/2`) -/

private theorem hasDerivAt_binEntropy_symm {τ t : ℝ} (hp0 : 0 < τ + t) (hp1 : τ + t < 1)
    (hm0 : 0 < τ - t) (hm1 : τ - t < 1) :
    HasDerivAt (fun s => Real.binEntropy (τ + s) - Real.binEntropy (τ - s))
      (Real.log (((1 - τ) ^ 2 - t ^ 2) / (τ ^ 2 - t ^ 2))) t := by
  convert (hasDerivAt_binEntropy_add hp0 hp1).sub (hasDerivAt_binEntropy_sub hm0 hm1) using 1
  have hnum1 : 0 < 1 - (τ + t) := sub_pos.2 hp1
  have hnum2 : 0 < 1 - (τ - t) := sub_pos.2 hm1
  have hnum_eq : (1 - τ) ^ 2 - t ^ 2 = (1 - (τ + t)) * (1 - (τ - t)) := by ring
  have hden_eq : τ ^ 2 - t ^ 2 = (τ + t) * (τ - t) := by ring
  rw [hnum_eq, hden_eq, Real.log_div (mul_pos hnum1 hnum2).ne' (mul_pos hp0 hm0).ne',
    Real.log_mul hnum1.ne' hnum2.ne', Real.log_mul hp0.ne' hm0.ne']
  ring

/-- Tight uniform bound `|2q - 1| ≤ 1 / 2` (equivalently `q ∈ [1 / 4, 3 / 4]`) for all
`0 < ε ≤ min(τ, 1 - τ) / 2`. -/
theorem abs_two_mul_bacOptQ_sub_one_le_half {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    |2 * bacOptQ τ ε - 1| ≤ 1 / 2 := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hq := bacOptQ_mem_Ioo hτ0 hτ1 hε0 (by linarith) (by linarith)
  set q := bacOptQ τ ε
  set pBar := τ + (2 * q - 1) * ε
  have hpBar_mem : pBar ∈ Set.Ioo (0 : ℝ) 1 := ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
  have hpBar_eq := deriv_binEntropy_pBar_eq (τ := τ) hε0
  have hG_upper : Real.binEntropy (τ + ε) - Real.binEntropy (τ - ε) ≤
      2 * ε * (Real.log (1 - (τ - ε / 2)) - Real.log (τ - ε / 2)) := by
    let c := Real.log (1 - (τ - ε / 2)) - Real.log (τ - ε / 2)
    let D : ℝ → ℝ := fun t => 2 * t * c - (Real.binEntropy (τ + t) - Real.binEntropy (τ - t))
    have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt D
        (2 * c - Real.log (((1 - τ) ^ 2 - t ^ 2) / (τ ^ 2 - t ^ 2))) t := by
      intro t ht
      have hlin : HasDerivAt (fun s => 2 * s * c) (2 * c) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).mul_const c
      exact hlin.sub (hasDerivAt_binEntropy_symm (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith [ht.2]) (by linarith [ht.1]))
    have hD_mono : MonotoneOn D (Set.Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
      (fun t ht => (hD_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) <| by
        intro t ht
        have htI := interior_subset ht
        rw [(hD_deriv t htI).deriv, sub_nonneg]
        have ha : 0 < 1 - (τ - ε / 2) := by linarith
        have hb : 0 < τ - ε / 2 := by linarith
        have hsq : 2 * c = Real.log ((1 - (τ - ε / 2)) ^ 2 / (τ - ε / 2) ^ 2) := by
          dsimp only [c]
          rw [Real.log_div (pow_pos ha 2).ne' (pow_pos hb 2).ne', Real.log_pow, Real.log_pow]
          push_cast; ring
        rw [hsq]
        have hden1 : 0 < τ ^ 2 - t ^ 2 := by nlinarith [htI.1, htI.2]
        have hnum1 : 0 < (1 - τ) ^ 2 - t ^ 2 := by nlinarith [htI.1, htI.2]
        refine Real.log_le_log (div_pos hnum1 hden1) ?_
        rw [div_le_div_iff₀ hden1 (pow_pos hb 2)]
        have hle_num : (1 - τ) ^ 2 - t ^ 2 ≤ (1 - (τ - ε / 2)) ^ 2 := by nlinarith [htI.1, htI.2]
        have hge_den : (τ - ε / 2) ^ 2 ≤ τ ^ 2 - t ^ 2 := by nlinarith [htI.1, htI.2]
        nlinarith [pow_pos ha 2, pow_pos hb 2]
    have hge : 0 ≤ D ε :=
      (show D 0 = 0 by simp [D]) ▸ hD_mono ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0.le
    dsimp only [D, c] at hge
    linarith
  have hG_lower : 2 * ε * (Real.log (1 - (τ + ε / 2)) - Real.log (τ + ε / 2)) ≤
      Real.binEntropy (τ + ε) - Real.binEntropy (τ - ε) := by
    let c := Real.log (1 - (τ + ε / 2)) - Real.log (τ + ε / 2)
    let D : ℝ → ℝ := fun t => (Real.binEntropy (τ + t) - Real.binEntropy (τ - t)) - 2 * t * c
    have hD_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt D
        (Real.log (((1 - τ) ^ 2 - t ^ 2) / (τ ^ 2 - t ^ 2)) - 2 * c) t := by
      intro t ht
      have hlin : HasDerivAt (fun s => 2 * s * c) (2 * c) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).mul_const c
      exact (hasDerivAt_binEntropy_symm (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith [ht.2]) (by linarith [ht.1])).sub hlin
    have hD_mono : MonotoneOn D (Set.Icc 0 ε) := monotoneOn_of_deriv_nonneg (convex_Icc 0 ε)
      (fun t ht => (hD_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hD_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) <| by
        intro t ht
        have htI := interior_subset ht
        rw [(hD_deriv t htI).deriv, sub_nonneg]
        have ha : 0 < 1 - (τ + ε / 2) := by linarith
        have hb : 0 < τ + ε / 2 := by linarith
        have hsq : 2 * c = Real.log ((1 - (τ + ε / 2)) ^ 2 / (τ + ε / 2) ^ 2) := by
          dsimp only [c]
          rw [Real.log_div (pow_pos ha 2).ne' (pow_pos hb 2).ne', Real.log_pow, Real.log_pow]
          push_cast; ring
        rw [hsq]
        have hden1 : 0 < τ ^ 2 - t ^ 2 := by nlinarith [htI.1, htI.2]
        have hnum1 : 0 < (1 - τ) ^ 2 - t ^ 2 := by nlinarith [htI.1, htI.2]
        refine Real.log_le_log (div_pos (pow_pos ha 2) (pow_pos hb 2)) ?_
        rw [div_le_div_iff₀ (pow_pos hb 2) hden1]
        have hge_num : (1 - (τ + ε / 2)) ^ 2 ≤ (1 - τ) ^ 2 - t ^ 2 := by nlinarith [htI.1, htI.2]
        have hle_den : τ ^ 2 - t ^ 2 ≤ (τ + ε / 2) ^ 2 := by nlinarith [htI.1, htI.2]
        nlinarith [pow_pos ha 2, pow_pos hb 2]
    have hge : 0 ≤ D ε :=
      (show D 0 = 0 by simp [D]) ▸ hD_mono ⟨le_rfl, hε0.le⟩ ⟨hε0.le, le_rfl⟩ hε0.le
    dsimp only [D, c] at hge
    linarith
  have hle1 : Real.log (1 - pBar) - Real.log pBar ≤
      Real.log (1 - (τ - ε / 2)) - Real.log (τ - ε / 2) := by
    rw [hpBar_eq, div_le_iff₀ (by positivity)]; linarith
  have hge1 : Real.log (1 - (τ + ε / 2)) - Real.log (τ + ε / 2) ≤
      Real.log (1 - pBar) - Real.log pBar := by
    rw [hpBar_eq, le_div_iff₀ (by positivity)]; linarith
  have hp_ge : τ - ε / 2 ≤ pBar := by
    by_contra hlt; push Not at hlt
    linarith [strictAntiOn_deriv_binEntropy hpBar_mem ⟨by linarith, by linarith⟩ hlt]
  have hp_le : pBar ≤ τ + ε / 2 := by
    by_contra hlt; push Not at hlt
    linarith [strictAntiOn_deriv_binEntropy ⟨by linarith, by linarith⟩ hpBar_mem hlt]
  rw [abs_le]
  constructor <;> nlinarith

/-- Appendix A (unnumbered lemma): for `0 < ε ≤ min(τ, 1 - τ) / 2`,
`|q - 1 / 2| ≤ 2ε / (τ(1 - τ))`. -/
theorem abs_bacOptQ_sub_half_le {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hε0 : 0 < ε)
    (hε : ε ≤ min τ (1 - τ) / 2) :
    |bacOptQ τ ε - 1 / 2| ≤ 2 * ε / (τ * (1 - τ)) := by
  have h1 : ε ≤ τ / 2 := hε.trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have h2 : ε ≤ (1 - τ) / 2 :=
    hε.trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hhalf := abs_le.1 (abs_two_mul_bacOptQ_sub_one_le_half hτ0 hτ1 hε0 hε)
  set q := bacOptQ τ ε
  set pBar := τ + (2 * q - 1) * ε
  have hpBar_lo : τ - ε / 2 ≤ pBar := by nlinarith [hhalf.1]
  have hpBar_hi : pBar ≤ τ + ε / 2 := by nlinarith [hhalf.2]
  have hlog_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 4 → -2 * u ≤ Real.log (1 - u) ∧
      Real.log (1 - u) ≤ 0 := fun u hu0 hu4 => by
    refine ⟨?_, Real.log_nonpos (by linarith) (by linarith)⟩
    have hexp : Real.exp (-2 * u) ≤ 1 - u := by
      have hpos : 0 < 1 + 2 * u := by linarith
      rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
      exact (inv_anti₀ hpos (by linarith [Real.add_one_le_exp (2 * u)])).trans
        ((inv_le_iff_one_le_mul₀' hpos).2 (by nlinarith))
    rw [← Real.log_exp (-2 * u)]
    exact Real.log_le_log (Real.exp_pos _) hexp
  set M3 : ℝ := 2 * ε ^ 2 * max (1 / τ ^ 2) (1 / (1 - τ) ^ 2)
  have hG_diff : |Real.binEntropy (τ + ε) - Real.binEntropy (τ - ε) -
      2 * ε * (Real.log (1 - τ) - Real.log τ)| ≤ ε * M3 := by
    let c := Real.log (1 - τ) - Real.log τ
    let G : ℝ → ℝ := fun t => Real.binEntropy (τ + t) - Real.binEntropy (τ - t) - 2 * t * c
    let G' : ℝ → ℝ := fun t => Real.log (((1 - τ) ^ 2 - t ^ 2) / (τ ^ 2 - t ^ 2)) - 2 * c
    have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt G (G' t) t := by
      intro t ht
      have hlin : HasDerivAt (fun s => 2 * s * c) (2 * c) t := by
        simpa using ((hasDerivAt_id t).const_mul 2).mul_const c
      exact (hasDerivAt_binEntropy_symm (by linarith [ht.1]) (by linarith [ht.2])
        (by linarith [ht.2]) (by linarith [ht.1])).sub hlin
    have hG'_abs : ∀ t ∈ Set.Icc (0 : ℝ) ε, |G' t| ≤ M3 := by
      intro t ht
      have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
      have hu4 : t ^ 2 / (1 - τ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos h1τ 2)]; nlinarith [ht.1, ht.2]
      have hv4 : t ^ 2 / τ ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos hτ0 2)]; nlinarith [ht.1, ht.2]
      have hrew : G' t = Real.log (1 - t ^ 2 / (1 - τ) ^ 2) - Real.log (1 - t ^ 2 / τ ^ 2) := by
        dsimp only [G', c]
        have h1eq : (1 - τ) ^ 2 - t ^ 2 = (1 - τ) ^ 2 * (1 - t ^ 2 / (1 - τ) ^ 2) := by
          field_simp [h1τ.ne']
        have h2eq : τ ^ 2 - t ^ 2 = τ ^ 2 * (1 - t ^ 2 / τ ^ 2) := by field_simp [hτ0.ne']
        have hp1 : 0 < 1 - t ^ 2 / (1 - τ) ^ 2 := by linarith
        have hp2 : 0 < 1 - t ^ 2 / τ ^ 2 := by linarith
        rw [h1eq, h2eq, Real.log_div (mul_pos (pow_pos h1τ 2) hp1).ne'
          (mul_pos (pow_pos hτ0 2) hp2).ne', Real.log_mul (pow_pos h1τ 2).ne' hp1.ne',
          Real.log_mul (pow_pos hτ0 2).ne' hp2.ne', Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [hrew]
      have hbu := hlog_bound (t ^ 2 / (1 - τ) ^ 2) (by positivity) hu4
      have hbv := hlog_bound (t ^ 2 / τ ^ 2) (by positivity) hv4
      have ht2 : t ^ 2 ≤ ε ^ 2 := by nlinarith [ht.1, ht.2]
      have hule : 2 * (t ^ 2 / (1 - τ) ^ 2) ≤ M3 := by
        have hle : t ^ 2 / (1 - τ) ^ 2 ≤ ε ^ 2 * (1 / (1 - τ) ^ 2) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right ht2 (pow_pos h1τ 2).le
        have hle2 := mul_le_mul_of_nonneg_left (le_max_right (1 / τ ^ 2) (1 / (1 - τ) ^ 2))
          (by positivity : 0 ≤ 2 * ε ^ 2)
        dsimp only [M3]; linarith
      have hvle : 2 * (t ^ 2 / τ ^ 2) ≤ M3 := by
        have hle : t ^ 2 / τ ^ 2 ≤ ε ^ 2 * (1 / τ ^ 2) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right ht2 (pow_pos hτ0 2).le
        have hle2 := mul_le_mul_of_nonneg_left (le_max_left (1 / τ ^ 2) (1 / (1 - τ) ^ 2))
          (by positivity : 0 ≤ 2 * ε ^ 2)
        dsimp only [M3]; linarith
      rw [abs_le]; constructor <;> linarith
    obtain ⟨c0, hc0, hslope⟩ := exists_hasDerivAt_eq_slope G G' hε0
      (fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hG_deriv t ⟨ht.1.le, ht.2.le⟩)
    have hGe : G ε = ε * G' c0 := by
      have hG0 : G 0 = 0 := by simp [G]
      rw [hG0, sub_zero, sub_zero] at hslope
      have := congrArg (fun u => u * ε) hslope
      field_simp [hε0.ne'] at this; linarith
    change |G ε| ≤ ε * M3
    rw [hGe, abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left (hG'_abs c0 ⟨hc0.1.le, hc0.2.le⟩) hε0.le
  have hderiv_diff : |(Real.log (1 - pBar) - Real.log pBar) -
      (Real.log (1 - τ) - Real.log τ)| ≤ M3 / 2 := by
    rw [deriv_binEntropy_pBar_eq hε0]
    have heq : (Real.binEntropy (τ + ε) - Real.binEntropy (τ - ε)) / (2 * ε) -
        (Real.log (1 - τ) - Real.log τ) =
        (Real.binEntropy (τ + ε) - Real.binEntropy (τ - ε) -
          2 * ε * (Real.log (1 - τ) - Real.log τ)) / (2 * ε) := by field_simp [hε0.ne']
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * ε), div_le_iff₀ (by positivity)]
    linarith
  have hmvt : |2 * q - 1| * ε / (2 * τ * (1 - τ)) ≤
      |(Real.log (1 - pBar) - Real.log pBar) - (Real.log (1 - τ) - Real.log τ)| := by
    by_cases hpeq : pBar = τ
    · have h2q : 2 * q - 1 = 0 := by
        have : (2 * q - 1) * ε = 0 := by linarith [show pBar = τ + (2 * q - 1) * ε from rfl]
        exact (mul_eq_zero.1 this).resolve_right hε0.ne'
      simp [h2q]
    · have hbound_ξ : ∀ ξ ∈ Set.Icc (τ - ε / 2) (τ + ε / 2),
          ξ * (1 - ξ) ≤ 2 * τ * (1 - τ) := fun ξ hξ => by nlinarith [hξ.1, hξ.2]
      rcases lt_or_gt_of_ne hpeq with hlt | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun x => Real.log (1 - x) - Real.log x) (fun x => -1 / (x * (1 - x))) hlt
          (fun x hx => (hasDerivAt_log_one_sub_div (by linarith [hx.1])
            (by linarith [hx.2])).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_log_one_sub_div (by linarith [hx.1]) (by linarith [hx.2]))
        have hξ0 : 0 < ξ := by linarith [hξ.1]
        have hξ1 : 0 < 1 - ξ := by linarith [hξ.2]
        have hdiff_eq : (Real.log (1 - pBar) - Real.log pBar) - (Real.log (1 - τ) - Real.log τ) =
            (τ - pBar) / (ξ * (1 - ξ)) := by
          have := congrArg (fun u => u * (τ - pBar)) hslope
          field_simp [(sub_pos.2 hlt).ne', (mul_pos hξ0 hξ1).ne'] at this ⊢; linarith
        rw [hdiff_eq, abs_of_pos (div_pos (sub_pos.2 hlt) (mul_pos hξ0 hξ1))]
        have habs : |2 * q - 1| * ε = τ - pBar := by
          have hneg : 2 * q - 1 < 0 := by nlinarith [show pBar = τ + (2 * q - 1) * ε from rfl]
          rw [abs_of_neg hneg]; dsimp [pBar]; ring
        rw [habs]
        exact div_le_div_of_nonneg_left (sub_pos.2 hlt).le (mul_pos hξ0 hξ1)
          (hbound_ξ ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
          (fun x => Real.log (1 - x) - Real.log x) (fun x => -1 / (x * (1 - x))) hgt
          (fun x hx => (hasDerivAt_log_one_sub_div (by linarith [hx.1])
            (by linarith [hx.2])).continuousAt.continuousWithinAt)
          (fun x hx => hasDerivAt_log_one_sub_div (by linarith [hx.1]) (by linarith [hx.2]))
        have hξ0 : 0 < ξ := by linarith [hξ.1]
        have hξ1 : 0 < 1 - ξ := by linarith [hξ.2]
        have hdiff_eq : (Real.log (1 - pBar) - Real.log pBar) - (Real.log (1 - τ) - Real.log τ) =
            -((pBar - τ) / (ξ * (1 - ξ))) := by
          have := congrArg (fun u => u * (pBar - τ)) hslope
          field_simp [(sub_pos.2 hgt).ne', (mul_pos hξ0 hξ1).ne'] at this ⊢; linarith
        rw [hdiff_eq, abs_neg, abs_of_pos (div_pos (sub_pos.2 hgt) (mul_pos hξ0 hξ1))]
        have habs : |2 * q - 1| * ε = pBar - τ := by
          have hpos : 0 < 2 * q - 1 := by nlinarith [show pBar = τ + (2 * q - 1) * ε from rfl]
          rw [abs_of_pos hpos]; dsimp [pBar]; ring
        rw [habs]
        exact div_le_div_of_nonneg_left (sub_pos.2 hgt).le (mul_pos hξ0 hξ1)
          (hbound_ξ ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
  have h1τ : 0 < 1 - τ := sub_pos.2 hτ1
  have hmax : τ * (1 - τ) * max (1 / τ ^ 2) (1 / (1 - τ) ^ 2) ≤ 1 / (τ * (1 - τ)) := by
    rcases max_cases (1 / τ ^ 2) (1 / (1 - τ) ^ 2) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]
      calc τ * (1 - τ) * (1 / τ ^ 2) = (1 - τ) / τ := by field_simp [hτ0.ne']
        _ ≤ 1 / (τ * (1 - τ)) := by rw [div_le_div_iff₀ hτ0 (mul_pos hτ0 h1τ)]; nlinarith
    · rw [hm]
      calc τ * (1 - τ) * (1 / (1 - τ) ^ 2) = τ / (1 - τ) := by field_simp [h1τ.ne']
        _ ≤ 1 / (τ * (1 - τ)) := by rw [div_le_div_iff₀ h1τ (mul_pos hτ0 h1τ)]; nlinarith
  have h2q : |2 * q - 1| ≤ 2 * ε / (τ * (1 - τ)) := by
    have hmul : |2 * q - 1| * ε ≤ τ * (1 - τ) * M3 := by
      have hcomb := hmvt.trans hderiv_diff
      rw [div_le_iff₀ (by positivity : 0 < 2 * τ * (1 - τ))] at hcomb
      linarith
    have hmul2 : |2 * q - 1| * ε ≤ (2 * ε / (τ * (1 - τ))) * ε := by
      calc |2 * q - 1| * ε ≤ 2 * ε ^ 2 * (τ * (1 - τ) *
            max (1 / τ ^ 2) (1 / (1 - τ) ^ 2)) := by dsimp [M3] at hmul; linarith
        _ ≤ 2 * ε ^ 2 * (1 / (τ * (1 - τ))) := mul_le_mul_of_nonneg_left hmax (by positivity)
        _ = (2 * ε / (τ * (1 - τ))) * ε := by ring
    exact (mul_le_mul_iff_left₀ hε0).1 hmul2
  have hhalf_eq : |q - 1 / 2| = |2 * q - 1| / 2 := by
    rw [show 2 * q - 1 = 2 * (q - 1 / 2) by ring, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    ring
  rw [hhalf_eq]
  have hnn : 0 ≤ 2 * ε / (τ * (1 - τ)) := by positivity
  linarith

end Papers.arxiv_2311_00840
