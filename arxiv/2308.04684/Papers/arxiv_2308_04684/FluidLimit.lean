module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Myoung Ko, Jamol Pender, Jin Xu, "The
   Number of Overlapping Customers in Erlang-A Queues: An Asymptotic Approach",
   arXiv:2308.04684 (v1), https://arxiv.org/abs/2308.04684v1, DOI:
   https://doi.org/10.1017/S0269964824000251. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.Queueing.ErlangAFluid

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Erlang-A Fluid Limit Analysis (Section 2.1)

Formalization of Section 2.1 ("Fluid Analysis") of Ko, Pender, and Xu (2023),
`arXiv:2308.04684v1`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
integrating-factor solution and uniqueness (`ode_soln`), constant-rate/time-varying fluid drift
`\eqref{fldmean}`, explicit piecewise solution `fluidQueueLength` (`prop2.2`) with critical
boundary counterexamples, bridge to `PaperLib.Probability.Queueing.ErlangAFluid`, and
steady-state limit (`cCor`).

## Main declarations

- `Papers.arxiv_2308_04684.linearOdeSol`, `hasDerivWithinAt_linearOdeSol`,
  `eq_linearOdeSol_of_hasDerivWithinAt`
- `Papers.arxiv_2308_04684.erlangAFluidDrift`, `fluidDownSwitchTime`, `fluidUpSwitchTime`
- `Papers.arxiv_2308_04684.fluidQueueLength`, `hasDerivWithinAt_fluidQueueLength`,
  `eq_fluidQueueLength_of_hasDerivWithinAt`, `fluidQueueLength_no_switchTime_at_critical`
- `Papers.arxiv_2308_04684.fluidQueueSteadyState`, `tendsto_fluidQueueLength_atTop`

## Source correspondence

- Lemma `\label{ode_soln}` (`mainArxiv0809.tex:204-217`)
- Proposition `\label{prop2.2}` (`mainArxiv0809.tex:222-246`)
- Corollary `\label{cCor}` (`mainArxiv0809.tex:250-261`)

## Formalization Notes

At the critical arrival rate `lam = mu * c` with `q₀ > c`, the downward hitting time to `c` is
`+∞` rather than a finite real `t₁*`: for every candidate real threshold `t₁`, the post-switch
branch `lam / mu + (c - lam / mu) * exp (-mu * (t - t₁))` equals `c` for `t > t₁`, whereas the
unique ODE solution `c + (q₀ - c) * exp (-theta * t)` remains strictly above `c` for all `t ≥ 0`
(`fluidQueueLength_no_switchTime_at_critical`).
-/

public section

namespace Papers.arxiv_2308_04684

open Filter Real Set ProbabilityTheory
open scoped Topology

/-! ### 1. Linear ODE integrating-factor lemma (`ode_soln`) -/

section LinearODE
/-- Integrating-factor solution of `q'(t) = lam(t) - mu(t) q(t)` with `q(0) = q₀`. -/
noncomputable def linearOdeSol (q₀ : ℝ) (lam mu : ℝ → ℝ) (t : ℝ) : ℝ :=
  q₀ * Real.exp (-∫ s in (0 : ℝ)..t, mu s) + Real.exp (-∫ s in (0 : ℝ)..t, mu s) *
    ∫ s in (0 : ℝ)..t, lam s * Real.exp (∫ r in (0 : ℝ)..s, mu r)
/-- Unapplied definitional equality for `linearOdeSol`. -/
theorem linearOdeSol_def (q₀ : ℝ) (lam mu : ℝ → ℝ) : linearOdeSol q₀ lam mu = fun t ↦
    q₀ * Real.exp (-∫ s in (0 : ℝ)..t, mu s) + Real.exp (-∫ s in (0 : ℝ)..t, mu s) *
      ∫ s in (0 : ℝ)..t, lam s * Real.exp (∫ r in (0 : ℝ)..s, mu r) := by rfl
/-- Evaluation formula for `linearOdeSol`. -/
@[simp] theorem linearOdeSol_apply (q₀ : ℝ) (lam mu : ℝ → ℝ) (t : ℝ) :
    linearOdeSol q₀ lam mu t = q₀ * Real.exp (-∫ s in (0 : ℝ)..t, mu s) +
      Real.exp (-∫ s in (0 : ℝ)..t, mu s) *
        ∫ s in (0 : ℝ)..t, lam s * Real.exp (∫ r in (0 : ℝ)..s, mu r) := by rfl
/-- Initial value of `linearOdeSol` at `t = 0`. -/
theorem linearOdeSol_zero (q₀ : ℝ) (lam mu : ℝ → ℝ) : linearOdeSol q₀ lam mu 0 = q₀ := by simp
/-- Global derivative of `linearOdeSol` when `lam` and `mu` are continuous on `ℝ`. -/
theorem hasDerivAt_linearOdeSol {q₀ : ℝ} {lam mu : ℝ → ℝ} (hlam : Continuous lam)
    (hmu : Continuous mu) (t : ℝ) :
    HasDerivAt (linearOdeSol q₀ lam mu) (lam t - mu t * linearOdeSol q₀ lam mu t) t := by
  let M (x : ℝ) := ∫ s in (0 : ℝ)..x, mu s
  have hM (x : ℝ) : HasDerivAt M (mu x) x := (hmu.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hI := ((hlam.mul (continuous_iff_continuousAt.2 fun x ↦
    (hM x).continuousAt).rexp).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE : HasDerivAt (fun x ↦ Real.exp (-M x)) (-mu t * Real.exp (-M t)) t := by
    simpa [mul_comm] using (hM t).neg.exp
  rw [linearOdeSol_def]; convert (hE.const_mul q₀).add (hE.mul hI) using 1
  simp only [M, Pi.mul_apply]
  linear_combination -lam t * (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] :
    Real.exp (-∫ s in (0 : ℝ)..t, mu s) * Real.exp (∫ s in (0 : ℝ)..t, mu s) = 1)
private lemma linearOdeSol_congr_uIcc (q₀ : ℝ) {lam lam' mu mu' : ℝ → ℝ} {t : ℝ}
    (hlam : ∀ s ∈ uIcc (0 : ℝ) t, lam' s = lam s)
    (hmu : ∀ s ∈ uIcc (0 : ℝ) t, mu' s = mu s) :
    linearOdeSol q₀ lam' mu' t = linearOdeSol q₀ lam mu t := by
  have hmi (v) (hv : v ∈ uIcc (0 : ℝ) t) : ∫ s in (0 : ℝ)..v, mu' s = ∫ s in (0 : ℝ)..v, mu s :=
    intervalIntegral.integral_congr fun s hs ↦
      hmu s (ordConnected_uIcc.uIcc_subset left_mem_uIcc hv hs)
  simp only [linearOdeSol_apply, hmi t right_mem_uIcc]; congr 2
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [hlam s hs, hmi s hs]
/-- One-sided derivative of `linearOdeSol` on `[0, ∞)` for `lam`, `mu` continuous on `[0, ∞)`. -/
theorem hasDerivWithinAt_linearOdeSol {q₀ : ℝ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0)) (hmu : ContinuousOn mu (Ici 0))
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (linearOdeSol q₀ lam mu)
      (lam t - mu t * linearOdeSol q₀ lam mu t) (Ici 0) t := by
  let lam' (s : ℝ) := lam (max s 0); let mu' (s : ℝ) := mu (max s 0)
  have hc {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) : Continuous fun s ↦ f (max s 0) :=
    hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _
  have hcongr (u) (hu : u ∈ Ici (0 : ℝ)) :
      linearOdeSol q₀ lam' mu' u = linearOdeSol q₀ lam mu u := linearOdeSol_congr_uIcc q₀
    (fun s hs ↦ congrArg lam (max_eq_left (ordConnected_Ici.uIcc_subset self_mem_Ici hu hs)))
    (fun s hs ↦ congrArg mu (max_eq_left (ordConnected_Ici.uIcc_subset self_mem_Ici hu hs)))
  refine ((hasDerivAt_linearOdeSol (q₀ := q₀) (hc hlam) (hc hmu) t).hasDerivWithinAt.congr
    (fun u hu ↦ (hcongr u hu).symm) (hcongr t ht).symm).congr_deriv ?_
  simp only [lam', mu', max_eq_left ht, hcongr t ht]
/-- Interior derivative of `linearOdeSol` on `(0, ∞)` for `lam`, `mu` continuous on `[0, ∞)`. -/
theorem hasDerivAt_linearOdeSol_of_pos {q₀ : ℝ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0)) (hmu : ContinuousOn mu (Ici 0))
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (linearOdeSol q₀ lam mu) (lam t - mu t * linearOdeSol q₀ lam mu t) t :=
  (hasDerivWithinAt_linearOdeSol hlam hmu ht.le).hasDerivAt (Ici_mem_nhds ht)
/-- Uniqueness for `q'(t) = lam(t) - mu(t) q(t)` on any order-connected set `J` containing `0`. -/
theorem eq_linearOdeSol_of_hasDerivWithinAt_ordConnected {J : Set ℝ} (hJc : J.OrdConnected)
    {q : ℝ → ℝ} {q₀ : ℝ} {lam mu : ℝ → ℝ} (h0 : (0 : ℝ) ∈ J)
    (hlam : ContinuousOn lam J) (hmu : ContinuousOn mu J) (hq0 : q 0 = q₀)
    (hq : ∀ u ∈ J, HasDerivWithinAt q (lam u - mu u * q u) J u) {t : ℝ} (ht : t ∈ J) :
    q t = linearOdeSol q₀ lam mu t := by
  let a := min (0 : ℝ) t; let b := max (0 : ℝ) t; have hle : a ≤ b := min_le_max
  have hsub : Icc a b ⊆ J := by simpa [a, b, uIcc] using hJc.uIcc_subset h0 ht
  let lam' (s : ℝ) := lam (projIcc a b hle s); let mu' (s : ℝ) := mu (projIcc a b hle s)
  have hp {f : ℝ → ℝ} (hf : ContinuousOn f J) : Continuous fun s ↦ f (projIcc a b hle s) :=
    (hf.mono hsub).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.mem _
  have h0ab : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have htab : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hsol_eq (u) (hu : u ∈ Icc a b) :
      linearOdeSol q₀ lam' mu' u = linearOdeSol q₀ lam mu u := linearOdeSol_congr_uIcc q₀
    (fun s hs ↦ by simp only [lam', projIcc_of_mem hle (ordConnected_Icc.uIcc_subset h0ab hu hs)])
    (fun s hs ↦ by simp only [mu', projIcc_of_mem hle (ordConnected_Icc.uIcc_subset h0ab hu hs)])
  have hd (u) (hu : u ∈ Icc a b) : HasDerivWithinAt (fun v ↦ q v - linearOdeSol q₀ lam' mu' v)
      ((-mu u) • (q u - linearOdeSol q₀ lam' mu' u)) (Icc a b) u := by
    convert ((hq u (hsub hu)).mono hsub).sub ((hasDerivAt_linearOdeSol (q₀ := q₀) (hp hlam)
      (hp hmu) u).hasDerivWithinAt (s := Icc a b)) using 1
    simp only [lam', mu', projIcc_of_mem hle hu, smul_eq_mul]; ring
  have hdt := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_Icc
    (hmu.mono hsub).neg hd h0ab htab
  rw [hsol_eq t htab] at hdt; simpa [hq0, hsol_eq 0 h0ab, sub_eq_zero] using hdt
/-- Uniqueness for `q'(t) = lam(t) - mu(t) q(t)` on `[0, ∞)`. -/
theorem eq_linearOdeSol_of_hasDerivWithinAt {q : ℝ → ℝ} {q₀ : ℝ} {lam mu : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0)) (hmu : ContinuousOn mu (Ici 0)) (hq0 : q 0 = q₀)
    (hq : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt q (lam u - mu u * q u) (Ici 0) u)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : q t = linearOdeSol q₀ lam mu t :=
  eq_linearOdeSol_of_hasDerivWithinAt_ordConnected ordConnected_Ici self_mem_Ici
    hlam hmu hq0 hq ht
/-- Uniqueness for `q'(t) = lam(t) - mu(t) q(t)` on `[0, T]`. -/
theorem eq_linearOdeSol_of_hasDerivWithinAt_Icc {q : ℝ → ℝ} {q₀ T : ℝ} {lam mu : ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : ContinuousOn lam (Icc 0 T)) (hmu : ContinuousOn mu (Icc 0 T))
    (hq0 : q 0 = q₀) (hq : ∀ u ∈ Icc 0 T, HasDerivWithinAt q (lam u - mu u * q u) (Icc 0 T) u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : q t = linearOdeSol q₀ lam mu t :=
  eq_linearOdeSol_of_hasDerivWithinAt_ordConnected ordConnected_Icc ⟨le_rfl, hT⟩
    hlam hmu hq0 hq ht
/-- Global uniqueness for `q'(t) = lam(t) - mu(t) q(t)` on `ℝ`. -/
theorem eq_linearOdeSol_of_hasDerivAt {q : ℝ → ℝ} {q₀ : ℝ} {lam mu : ℝ → ℝ}
    (hlam : Continuous lam) (hmu : Continuous mu) (hq0 : q 0 = q₀)
    (hq : ∀ u : ℝ, HasDerivAt q (lam u - mu u * q u) u) (t : ℝ) :
    q t = linearOdeSol q₀ lam mu t :=
  eq_linearOdeSol_of_hasDerivWithinAt_ordConnected ordConnected_univ (mem_univ 0)
    hlam.continuousOn hmu.continuousOn hq0 (fun u _ ↦ (hq u).hasDerivWithinAt) (mem_univ t)
end LinearODE

/-! ### 2. Erlang-A fluid drift and switching times (`\eqref{fldmean}`) -/

section FluidDrift
/-- Constant-rate Erlang-A fluid drift `lam - mu * min q c - theta * max (q - c) 0`. -/
noncomputable def erlangAFluidDrift (lam mu theta c q : ℝ) : ℝ :=
  lam - mu * min q c - theta * max (q - c) 0
/-- Unapplied definitional equality for `erlangAFluidDrift`. -/
theorem erlangAFluidDrift_def (lam mu theta c : ℝ) : erlangAFluidDrift lam mu theta c =
    fun q ↦ lam - mu * min q c - theta * max (q - c) 0 := by rfl
/-- Evaluation formula for `erlangAFluidDrift`. -/
@[simp] theorem erlangAFluidDrift_apply (lam mu theta c q : ℝ) :
    erlangAFluidDrift lam mu theta c q = lam - mu * min q c - theta * max (q - c) 0 := by rfl
/-- Time-varying Erlang-A fluid drift `lam(t) - mu * min q c - theta * max (q - c) 0`. -/
noncomputable def erlangAFluidDriftTV (lam : ℝ → ℝ) (mu theta c t q : ℝ) : ℝ :=
  lam t - mu * min q c - theta * max (q - c) 0
/-- Unapplied definitional equality for `erlangAFluidDriftTV`. -/
theorem erlangAFluidDriftTV_def (lam : ℝ → ℝ) (mu theta c t : ℝ) : erlangAFluidDriftTV lam mu
    theta c t = fun q ↦ lam t - mu * min q c - theta * max (q - c) 0 := by rfl
/-- Evaluation formula for `erlangAFluidDriftTV`. -/
@[simp] theorem erlangAFluidDriftTV_apply (lam : ℝ → ℝ) (mu theta c t q : ℝ) :
    erlangAFluidDriftTV lam mu theta c t q =
      lam t - mu * min q c - theta * max (q - c) 0 := by rfl
/-- Fluid drift formula in the overloaded/saturated region `c ≤ q`. -/
theorem erlangAFluidDrift_of_ge {lam mu theta c q : ℝ} (hq : c ≤ q) :
    erlangAFluidDrift lam mu theta c q = lam - mu * c + theta * c - theta * q := by
  simp [min_eq_right hq, sub_nonneg.2 hq]; ring
/-- Fluid drift formula in the underloaded region `q ≤ c`. -/
theorem erlangAFluidDrift_of_le {lam mu theta c q : ℝ} (hq : q ≤ c) :
    erlangAFluidDrift lam mu theta c q = lam - mu * q := by
  simp [min_eq_left hq, sub_nonpos.2 hq]
/-- Global Lipschitz bound for `erlangAFluidDriftTV` with constant `max |mu| |theta|`. -/
theorem abs_erlangAFluidDriftTV_sub_le (lam : ℝ → ℝ) (mu theta c t q₁ q₂ : ℝ) :
    |erlangAFluidDriftTV lam mu theta c t q₁ - erlangAFluidDriftTV lam mu theta c t q₂| ≤
      max |mu| |theta| * |q₁ - q₂| := by
  wlog hle : q₁ ≤ q₂ generalizing q₁ q₂
  · rw [abs_sub_comm, abs_sub_comm q₁ q₂]; exact this q₂ q₁ (le_of_not_ge hle)
  set d₁ := min q₂ c - min q₁ c; set d₂ := max (q₂ - c) 0 - max (q₁ - c) 0
  have hd₁ : 0 ≤ d₁ := sub_nonneg.2 (min_le_min hle le_rfl)
  have hd₂ : 0 ≤ d₂ := sub_nonneg.2 (max_le_max (sub_le_sub_right hle c) le_rfl)
  have hs (q : ℝ) : min q c + max (q - c) 0 = q := by
    rw [← sub_self c, max_sub_sub_right]; linarith [min_add_max q c]
  rw [show erlangAFluidDriftTV lam mu theta c t q₁ - erlangAFluidDriftTV lam mu theta c t q₂ =
    mu * d₁ + theta * d₂ by simp only [erlangAFluidDriftTV_apply, d₁, d₂]; ring,
    show |q₁ - q₂| = d₁ + d₂ by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]; linarith [hs q₁, hs q₂]]
  have h1 := abs_add_le (mu * d₁) (theta * d₂)
  rw [abs_mul, abs_mul, abs_of_nonneg hd₁, abs_of_nonneg hd₂] at h1
  nlinarith [le_max_left |mu| |theta|, le_max_right |mu| |theta|]
/-- Global Lipschitz bound for `erlangAFluidDrift` with constant `max |mu| |theta|`. -/
theorem abs_erlangAFluidDrift_sub_le (lam mu theta c q₁ q₂ : ℝ) :
    |erlangAFluidDrift lam mu theta c q₁ - erlangAFluidDrift lam mu theta c q₂| ≤
      max |mu| |theta| * |q₁ - q₂| :=
  abs_erlangAFluidDriftTV_sub_le (fun _ ↦ lam) mu theta c 0 q₁ q₂
/-- `LipschitzWith` bound for `erlangAFluidDriftTV`. -/
theorem lipschitzWith_erlangAFluidDriftTV (lam : ℝ → ℝ) (mu theta c t : ℝ) :
    LipschitzWith ⟨max |mu| |theta|, by positivity⟩ (erlangAFluidDriftTV lam mu theta c t) :=
  LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact abs_erlangAFluidDriftTV_sub_le lam mu theta c t q₁ q₂
/-- `LipschitzWith` bound for `erlangAFluidDrift`. -/
theorem lipschitzWith_erlangAFluidDrift (lam mu theta c : ℝ) :
    LipschitzWith ⟨max |mu| |theta|, by positivity⟩ (erlangAFluidDrift lam mu theta c) :=
  lipschitzWith_erlangAFluidDriftTV (fun _ ↦ lam) mu theta c 0
/-- Downward switching time `t₁*` where `q` hits `c` from above (`q₀ > c`, `lam < mu * c`). -/
noncomputable def fluidDownSwitchTime (q₀ lam mu theta c : ℝ) : ℝ :=
  Real.log ((theta * q₀ - lam + mu * c - theta * c) / (mu * c - lam)) / theta
/-- Unapplied definitional equality for `fluidDownSwitchTime`. -/
theorem fluidDownSwitchTime_def (q₀ lam mu theta c : ℝ) : fluidDownSwitchTime q₀ lam mu theta c =
    Real.log ((theta * q₀ - lam + mu * c - theta * c) / (mu * c - lam)) / theta := by rfl
/-- Evaluation formula for `fluidDownSwitchTime`. -/
@[simp] theorem fluidDownSwitchTime_apply (q₀ lam mu theta c : ℝ) :
    fluidDownSwitchTime q₀ lam mu theta c =
      Real.log ((theta * q₀ - lam + mu * c - theta * c) / (mu * c - lam)) / theta := by rfl
/-- Upward switching time `t₂*` where `q` hits `c` from below (`q₀ ≤ c`, `mu * c < lam`). -/
noncomputable def fluidUpSwitchTime (q₀ lam mu c : ℝ) : ℝ :=
  Real.log ((q₀ - lam / mu) / (c - lam / mu)) / mu
/-- Unapplied definitional equality for `fluidUpSwitchTime`. -/
theorem fluidUpSwitchTime_def (q₀ lam mu c : ℝ) :
    fluidUpSwitchTime q₀ lam mu c = Real.log ((q₀ - lam / mu) / (c - lam / mu)) / mu := by rfl
/-- Evaluation formula for `fluidUpSwitchTime`. -/
@[simp] theorem fluidUpSwitchTime_apply (q₀ lam mu c : ℝ) :
    fluidUpSwitchTime q₀ lam mu c = Real.log ((q₀ - lam / mu) / (c - lam / mu)) / mu := by rfl
/-- Identification of `fluidDownSwitchTime` with `ProbabilityTheory.erlangAQueueEmptyingTime`. -/
theorem fluidDownSwitchTime_eq_erlangAQueueEmptyingTime (q₀ lam mu theta c : ℝ) :
    fluidDownSwitchTime q₀ lam mu theta c = erlangAQueueEmptyingTime (q₀ - c) lam mu theta c := by
  simp only [fluidDownSwitchTime_apply, erlangAQueueEmptyingTime_apply]
  by_cases h : mu * c - lam = 0 <;> [simp [h]; (congr 2; field_simp; ring)]
/-- Strict positivity of `fluidDownSwitchTime` when `c < q₀`, `lam < mu * c`, and `0 < theta`. -/
theorem fluidDownSwitchTime_pos {q₀ lam mu theta c : ℝ} (hq₀ : c < q₀) (hlam : lam < mu * c)
    (hθ : 0 < theta) : 0 < fluidDownSwitchTime q₀ lam mu theta c :=
  (fluidDownSwitchTime_eq_erlangAQueueEmptyingTime q₀ lam mu theta c).symm ▸
    erlangAQueueEmptyingTime_pos (sub_pos.2 hq₀) hlam hθ
/-- Nonnegativity of `fluidDownSwitchTime` when `c ≤ q₀`, `lam < mu * c`, and `0 < theta`. -/
theorem fluidDownSwitchTime_nonneg {q₀ lam mu theta c : ℝ} (hq₀ : c ≤ q₀) (hlam : lam < mu * c)
    (hθ : 0 < theta) : 0 ≤ fluidDownSwitchTime q₀ lam mu theta c :=
  (fluidDownSwitchTime_eq_erlangAQueueEmptyingTime q₀ lam mu theta c).symm ▸
    erlangAQueueEmptyingTime_nonneg (sub_nonneg.2 hq₀) hlam hθ
/-- `fluidUpSwitchTime` vanishes when starting on the server threshold `q₀ = c`. -/
theorem fluidUpSwitchTime_self (lam mu c : ℝ) : fluidUpSwitchTime c lam mu c = 0 := by
  simp only [fluidUpSwitchTime_apply]; by_cases h : c - lam / mu = 0 <;> simp [h]
/-- Nonnegativity of `fluidUpSwitchTime` when `q₀ ≤ c`, `mu * c < lam`, and `0 < mu`. -/
theorem fluidUpSwitchTime_nonneg {q₀ lam mu c : ℝ} (hq₀ : q₀ ≤ c) (hlam : mu * c < lam)
    (hmu : 0 < mu) : 0 ≤ fluidUpSwitchTime q₀ lam mu c := by
  refine div_nonneg (Real.log_nonneg ?_) hmu.le
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  exact (one_le_div (sub_pos.2 ((lt_div_iff₀ hmu).2 (by linarith)))).2 (by linarith)
/-- Strict positivity of `fluidUpSwitchTime` when `q₀ < c`, `mu * c < lam`, and `0 < mu`. -/
theorem fluidUpSwitchTime_pos {q₀ lam mu c : ℝ} (hq₀ : q₀ < c) (hlam : mu * c < lam)
    (hmu : 0 < mu) : 0 < fluidUpSwitchTime q₀ lam mu c := by
  refine div_pos (Real.log_pos ?_) hmu
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  exact (one_lt_div (sub_pos.2 ((lt_div_iff₀ hmu).2 (by linarith)))).2 (by linarith)
end FluidDrift

/-! ### 3. Explicit solution to the constant-rate Erlang-A fluid ODE (`prop2.2`) -/

section FluidTrajectory
/-- Explicit continuous solution `q(t)` to the constant-rate Erlang-A fluid ODE with `q(0) = q₀`,
handling the critical boundary `lam = mu * c` (`t₁* = ∞`) explicitly. -/
noncomputable def fluidQueueLength (q₀ lam mu theta c t : ℝ) : ℝ :=
  if c < q₀ then if mu * c < lam then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else if lam = mu * c then c + (q₀ - c) * Real.exp (-theta * t)
    else if t ≤ fluidDownSwitchTime q₀ lam mu theta c then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else lam / mu + (c - lam / mu) * Real.exp (-mu * (t - fluidDownSwitchTime q₀ lam mu theta c))
  else if lam ≤ mu * c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else if t ≤ fluidUpSwitchTime q₀ lam mu c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else (lam - mu * c + theta * c) / theta +
    ((-lam + mu * c) / theta) * Real.exp (-theta * (t - fluidUpSwitchTime q₀ lam mu c))
/-- Unapplied definitional equality for `fluidQueueLength`. -/
theorem fluidQueueLength_def (q₀ lam mu theta c : ℝ) : fluidQueueLength q₀ lam mu theta c =
  fun t ↦ if c < q₀ then if mu * c < lam then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else if lam = mu * c then c + (q₀ - c) * Real.exp (-theta * t)
    else if t ≤ fluidDownSwitchTime q₀ lam mu theta c then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else lam / mu + (c - lam / mu) * Real.exp (-mu * (t - fluidDownSwitchTime q₀ lam mu theta c))
  else if lam ≤ mu * c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else if t ≤ fluidUpSwitchTime q₀ lam mu c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else (lam - mu * c + theta * c) / theta +
    ((-lam + mu * c) / theta) * Real.exp (-theta * (t - fluidUpSwitchTime q₀ lam mu c)) := by rfl
/-- Evaluation formula for `fluidQueueLength`. -/
@[simp] theorem fluidQueueLength_apply (q₀ lam mu theta c t : ℝ) :
  fluidQueueLength q₀ lam mu theta c t = if c < q₀ then
    if mu * c < lam then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else if lam = mu * c then c + (q₀ - c) * Real.exp (-theta * t)
    else if t ≤ fluidDownSwitchTime q₀ lam mu theta c then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else lam / mu + (c - lam / mu) * Real.exp (-mu * (t - fluidDownSwitchTime q₀ lam mu theta c))
  else if lam ≤ mu * c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else if t ≤ fluidUpSwitchTime q₀ lam mu c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else (lam - mu * c + theta * c) / theta +
    ((-lam + mu * c) / theta) * Real.exp (-theta * (t - fluidUpSwitchTime q₀ lam mu c)) := by rfl
/-- Literal piecewise fluid formula treating `lam ≤ mu * c` uniformly via `fluidDownSwitchTime`
(which totalizes to `0` at the critical rate `lam = mu * c` where the true hitting time is `+∞`).
-/
noncomputable def fluidQueueLengthLiteral (q₀ lam mu theta c t : ℝ) : ℝ :=
  if c < q₀ then if mu * c < lam then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else if t ≤ fluidDownSwitchTime q₀ lam mu theta c then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else lam / mu + (c - lam / mu) * Real.exp (-mu * (t - fluidDownSwitchTime q₀ lam mu theta c))
  else if lam ≤ mu * c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else if t ≤ fluidUpSwitchTime q₀ lam mu c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else (lam - mu * c + theta * c) / theta +
    ((-lam + mu * c) / theta) * Real.exp (-theta * (t - fluidUpSwitchTime q₀ lam mu c))
/-- Unapplied definitional equality for `fluidQueueLengthLiteral`. -/
theorem fluidQueueLengthLiteral_def (q₀ lam mu theta c : ℝ) :
  fluidQueueLengthLiteral q₀ lam mu theta c = fun t ↦ if c < q₀ then
    if mu * c < lam then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else if t ≤ fluidDownSwitchTime q₀ lam mu theta c then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else lam / mu + (c - lam / mu) * Real.exp (-mu * (t - fluidDownSwitchTime q₀ lam mu theta c))
  else if lam ≤ mu * c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else if t ≤ fluidUpSwitchTime q₀ lam mu c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else (lam - mu * c + theta * c) / theta +
    ((-lam + mu * c) / theta) * Real.exp (-theta * (t - fluidUpSwitchTime q₀ lam mu c)) := by rfl
/-- Evaluation formula for `fluidQueueLengthLiteral`. -/
@[simp] theorem fluidQueueLengthLiteral_apply (q₀ lam mu theta c t : ℝ) :
  fluidQueueLengthLiteral q₀ lam mu theta c t = if c < q₀ then
    if mu * c < lam then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else if t ≤ fluidDownSwitchTime q₀ lam mu theta c then (lam - mu * c + theta * c) / theta +
      (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
    else lam / mu + (c - lam / mu) * Real.exp (-mu * (t - fluidDownSwitchTime q₀ lam mu theta c))
  else if lam ≤ mu * c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else if t ≤ fluidUpSwitchTime q₀ lam mu c then lam / mu + (q₀ - lam / mu) * Real.exp (-mu * t)
  else (lam - mu * c + theta * c) / theta +
    ((-lam + mu * c) / theta) * Real.exp (-theta * (t - fluidUpSwitchTime q₀ lam mu c)) := by rfl
/-- Agreement between `fluidQueueLength` and `fluidQueueLengthLiteral` away from
`(lam = mu * c ∧ c < q₀)`. -/
theorem fluidQueueLength_eq_literal_of_ne (q₀ lam mu theta c t : ℝ) (h : lam ≠ mu * c ∨ q₀ ≤ c) :
    fluidQueueLength q₀ lam mu theta c t = fluidQueueLengthLiteral q₀ lam mu theta c t := by
  simp only [fluidQueueLength_apply, fluidQueueLengthLiteral_apply]
  rcases h with hne | hle
  · by_cases hq : c < q₀ <;> by_cases hlam : mu * c < lam <;> simp [hq, hlam, hne]
  · simp [not_lt.2 hle]
/-- Counterexample at `c = 1, mu = 1, lam = 1, theta = 1, q₀ = 2`: the literal formula switches
at `t₁* = 0` to `1` for `t > 0`, failing right-continuity and the fluid ODE. -/
theorem fluidQueueLength_literal_fails_at_critical : fluidDownSwitchTime 2 1 1 1 1 = 0 ∧
    fluidQueueLengthLiteral 2 1 1 1 1 0 = 2 ∧
    (∀ t > 0, fluidQueueLengthLiteral 2 1 1 1 1 t = 1) ∧
    ¬ ContinuousWithinAt (fluidQueueLengthLiteral 2 1 1 1 1) (Ici 0) 0 ∧
    ¬ HasDerivWithinAt (fluidQueueLengthLiteral 2 1 1 1 1)
        (erlangAFluidDrift 1 1 1 1 (fluidQueueLengthLiteral 2 1 1 1 1 0)) (Ici 0) 0 ∧
    (∀ t > 0, fluidQueueLengthLiteral 2 1 1 1 1 t ≠ fluidQueueLength 2 1 1 1 1 t) := by
  have hgt (t : ℝ) (ht : t > 0) : fluidQueueLengthLiteral 2 1 1 1 1 t = 1 := by
    simp [show (1 : ℝ) < 2 by norm_num, ht.not_ge]
  have hnc : ¬ ContinuousWithinAt (fluidQueueLengthLiteral 2 1 1 1 1) (Ici 0) 0 := fun hc ↦ by
    simpa using tendsto_nhds_unique
      (hc.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      ((tendsto_const_nhds (x := (1 : ℝ))).congr'
        (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hgt t ht).symm))
  refine ⟨by simp, by simp, hgt, hnc, fun hd ↦ hnc hd.continuousWithinAt, fun t ht ↦ ?_⟩
  rw [hgt t ht]; simp [show (1 : ℝ) < 2 by norm_num]; linarith [Real.exp_pos (-1 * t)]
/-- Overloaded fluid evaluation starting above `c` (`c < q₀`, `mu * c < lam`). -/
theorem fluidQueueLength_of_gt_of_overloaded {q₀ lam mu theta c : ℝ} (hq₀ : c < q₀)
    (hlam : mu * c < lam) (t : ℝ) : fluidQueueLength q₀ lam mu theta c t =
      affineRelaxationFrom q₀ (lam - mu * c + theta * c) theta 0 t := by simp [hq₀, hlam]
/-- Critical fluid evaluation starting above `c` (`c < q₀`, `lam = mu * c`). -/
theorem fluidQueueLength_of_gt_of_crit {q₀ lam mu theta c : ℝ} (hq₀ : c < q₀)
    (hlam : lam = mu * c) (t : ℝ) : fluidQueueLength q₀ lam mu theta c t =
      c + (q₀ - c) * Real.exp (-theta * t) := by simp [hq₀, hlam]
/-- Underloaded pre-switch fluid evaluation starting above `c` (`c < q₀`, `lam < mu * c`,
`t ≤ t₁*`). -/
theorem fluidQueueLength_of_gt_of_underloaded_le {q₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (ht : t ≤ fluidDownSwitchTime q₀ lam mu theta c) :
    fluidQueueLength q₀ lam mu theta c t = affineRelaxationFrom q₀ (lam - mu * c + theta * c)
      theta 0 t := by simp [-fluidDownSwitchTime_apply, hq₀, hlam.not_gt, hlam.ne, ht]
/-- Underloaded post-switch fluid evaluation starting above `c` (`c < q₀`, `lam < mu * c`,
`t₁* < t`). -/
theorem fluidQueueLength_of_gt_of_underloaded_gt {q₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (ht : fluidDownSwitchTime q₀ lam mu theta c < t) :
    fluidQueueLength q₀ lam mu theta c t = affineRelaxationFrom c lam mu
      (fluidDownSwitchTime q₀ lam mu theta c) t := by
  simp [-fluidDownSwitchTime_apply, hq₀, hlam.not_gt, hlam.ne, ht.not_ge]
/-- Non-overloaded fluid evaluation starting at or below `c` (`q₀ ≤ c`, `lam ≤ mu * c`). -/
theorem fluidQueueLength_of_le_of_not_overloaded {q₀ lam mu theta c : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : lam ≤ mu * c) (t : ℝ) : fluidQueueLength q₀ lam mu theta c t =
      affineRelaxationFrom q₀ lam mu 0 t := by simp [hq₀.not_gt, hlam]
/-- Overloaded pre-switch fluid evaluation starting at or below `c` (`q₀ ≤ c`, `mu * c < lam`,
`t ≤ t₂*`). -/
theorem fluidQueueLength_of_le_of_overloaded_le {q₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (ht : t ≤ fluidUpSwitchTime q₀ lam mu c) :
    fluidQueueLength q₀ lam mu theta c t = affineRelaxationFrom q₀ lam mu 0 t := by
  simp [-fluidUpSwitchTime_apply, hq₀.not_gt, hlam.not_ge, ht]
/-- Overloaded post-switch fluid evaluation starting at or below `c` (`q₀ ≤ c`, `mu * c < lam`,
`t₂* < t`). -/
theorem fluidQueueLength_of_le_of_overloaded_gt {q₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (hθ : theta ≠ 0) (ht : fluidUpSwitchTime q₀ lam mu c < t) :
    fluidQueueLength q₀ lam mu theta c t = affineRelaxationFrom c (lam - mu * c + theta * c)
      theta (fluidUpSwitchTime q₀ lam mu c) t := by
  simp [-fluidUpSwitchTime_apply, hq₀.not_gt, hlam.not_ge, ht.not_ge]; field_simp; ring
/-- Bridge to `PaperLib.Probability.Queueing.ErlangAFluid`: when `c < q₀`, `lam < mu * c`,
and `0 < theta`, `fluidQueueLength` equals `erlangAQueue + erlangABusyShifted`. -/
theorem fluidQueueLength_eq_erlangA_add {q₀ lam mu theta c : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (hθ : 0 < theta) (t : ℝ) : fluidQueueLength q₀ lam mu theta c t =
      erlangAQueue (q₀ - c) lam mu theta c 0 t +
        erlangABusyShifted (q₀ - c) lam mu theta c 0 t := by
  have htstar := (fluidDownSwitchTime_eq_erlangAQueueEmptyingTime q₀ lam mu theta c).trans
    (zero_add _).symm
  by_cases ht : t ≤ fluidDownSwitchTime q₀ lam mu theta c
  · rw [fluidQueueLength_of_gt_of_underloaded_le hq₀ hlam ht, erlangAQueue_apply,
      erlangABusyShifted_apply]
    simp only [htstar ▸ ht, ↓reduceIte, affineRelaxationFrom_apply, sub_zero]
    field_simp [hθ.ne']; ring
  · rw [fluidQueueLength_of_gt_of_underloaded_gt hq₀ hlam (lt_of_not_ge ht),
      erlangAQueue_of_gt (htstar ▸ lt_of_not_ge ht),
      erlangABusyShifted_of_gt (htstar ▸ lt_of_not_ge ht), zero_add, htstar]
/-- Exact value `q(t₁*) = c` at the downward switching time. -/
theorem fluidQueueLength_at_downSwitchTime {q₀ lam mu theta c : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (hθ : 0 < theta) :
    fluidQueueLength q₀ lam mu theta c (fluidDownSwitchTime q₀ lam mu theta c) = c := by
  rw [fluidQueueLength_eq_erlangA_add hq₀ hlam hθ,
    fluidDownSwitchTime_eq_erlangAQueueEmptyingTime,
    ← zero_add (erlangAQueueEmptyingTime (q₀ - c) lam mu theta c),
    erlangAQueue_at_emptyingTime (sub_nonneg.2 hq₀.le) hlam hθ 0,
    erlangABusyShifted_of_le (t := 0 + erlangAQueueEmptyingTime (q₀ - c) lam mu theta c) le_rfl,
    zero_add]
/-- Exact value `q(t₂*) = c` at the upward switching time. -/
theorem fluidQueueLength_at_upSwitchTime {q₀ lam mu theta c : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (hmu : 0 < mu) :
    fluidQueueLength q₀ lam mu theta c (fluidUpSwitchTime q₀ lam mu c) = c := by
  rw [fluidQueueLength_of_le_of_overloaded_le hq₀ hlam le_rfl]
  have hc : c < lam / mu := (lt_div_iff₀ hmu).2 (by linarith)
  have hpos : 0 < (q₀ - lam / mu) / (c - lam / mu) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]; exact div_pos (by linarith) (by linarith)
  simpa [fluidUpSwitchTime_apply] using affineRelaxationFrom_hitting_target hmu.ne' hpos 0
/-- Initial condition `q(0) = q₀` when `0 < mu` and `0 < theta`. -/
theorem fluidQueueLength_zero {q₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) :
    fluidQueueLength q₀ lam mu theta c 0 = q₀ := by
  rcases lt_or_ge c q₀ with hq₀ | hq₀ <;>
    [rcases lt_trichotomy lam (mu * c) with h | h | h; rcases le_or_gt lam (mu * c) with h | h]
  · rw [fluidQueueLength_of_gt_of_underloaded_le hq₀ h (fluidDownSwitchTime_nonneg hq₀.le h hθ),
      affineRelaxationFrom_self]
  · simp [hq₀, h]
  · rw [fluidQueueLength_of_gt_of_overloaded hq₀ h, affineRelaxationFrom_self]
  · rw [fluidQueueLength_of_le_of_not_overloaded hq₀ h, affineRelaxationFrom_self]
  · rw [fluidQueueLength_of_le_of_overloaded_le hq₀ h (fluidUpSwitchTime_nonneg hq₀ h hmu),
      affineRelaxationFrom_self]
/-- Global continuity of `fluidQueueLength` on `ℝ` for `0 < mu` and `0 < theta`. -/
theorem continuous_fluidQueueLength {q₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) :
    Continuous (fluidQueueLength q₀ lam mu theta c) := by
  rcases lt_or_ge c q₀ with hq₀ | hq₀
  · rcases lt_trichotomy lam (mu * c) with hlam | hlam | hlam
    · exact ((continuous_erlangAQueue (sub_nonneg.2 hq₀.le) hlam hθ 0).add
        (continuous_erlangABusyShifted (q₀ - c) lam mu theta c 0)).congr
        fun t ↦ (fluidQueueLength_eq_erlangA_add hq₀ hlam hθ t).symm
    · exact (by fun_prop : Continuous fun t ↦ c + (q₀ - c) * Real.exp (-theta * t)).congr
        fun t ↦ (fluidQueueLength_of_gt_of_crit hq₀ hlam t).symm
    · exact (continuous_affineRelaxationFrom q₀ (lam - mu * c + theta * c) theta 0).congr
        fun t ↦ (fluidQueueLength_of_gt_of_overloaded hq₀ hlam t).symm
  · rcases le_or_gt lam (mu * c) with hlam | hlam
    · exact (continuous_affineRelaxationFrom q₀ lam mu 0).congr
        fun t ↦ (fluidQueueLength_of_le_of_not_overloaded hq₀ hlam t).symm
    · refine ((continuous_affineRelaxationFrom q₀ lam mu 0).if_le
        (continuous_affineRelaxationFrom c (lam - mu * c + theta * c) theta
          (fluidUpSwitchTime q₀ lam mu c)) continuous_id continuous_const fun t ht ↦ ?_).congr
        fun t ↦ by split_ifs with ht <;> [exact (fluidQueueLength_of_le_of_overloaded_le hq₀ hlam
          ht).symm; exact (fluidQueueLength_of_le_of_overloaded_gt hq₀ hlam hθ.ne'
            (lt_of_not_ge ht)).symm]
      have ht' : t = fluidUpSwitchTime q₀ lam mu c := ht
      rw [ht', affineRelaxationFrom_self,
        ← fluidQueueLength_of_le_of_overloaded_le (theta := theta) hq₀ hlam le_rfl,
        fluidQueueLength_at_upSwitchTime hq₀ hlam hmu]
/-- Continuity of `fluidQueueLength` on `[0, ∞)` for `0 < mu` and `0 < theta`. -/
theorem continuousOn_fluidQueueLength {q₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) :
    ContinuousOn (fluidQueueLength q₀ lam mu theta c) (Ici 0) :=
  (continuous_fluidQueueLength hmu hθ).continuousOn
private lemma le_affineRelaxationFrom_of_le {q₀ a b t m : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hm₁ : m ≤ q₀) (hm₂ : m ≤ a / b) : m ≤ affineRelaxationFrom q₀ a b 0 t :=
  (le_total (a / b) q₀).elim (fun h ↦ hm₂.trans (affineRelaxationFrom_mem_Icc_of_ge h hb ht).1)
    fun h ↦ hm₁.trans (affineRelaxationFrom_mem_Icc_of_le h hb ht).1
private lemma affineRelaxationFrom_le_of_le {q₀ a b t M : ℝ} (hb : 0 < b) (ht : 0 ≤ t)
    (hM₁ : q₀ ≤ M) (hM₂ : a / b ≤ M) : affineRelaxationFrom q₀ a b 0 t ≤ M :=
  (le_total (a / b) q₀).elim (fun h ↦ (affineRelaxationFrom_mem_Icc_of_ge h hb ht).2.trans hM₁)
    fun h ↦ (affineRelaxationFrom_mem_Icc_of_le h hb ht).2.trans hM₂
/-- Strictly above `c` when starting saturated under non-underloaded arrivals (`c < q₀`,
`mu * c ≤ lam`, `t ≥ 0`). -/
theorem c_lt_fluidQueueLength_of_gt_of_ge {q₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : mu * c ≤ lam) (hθ : 0 < theta) (ht : 0 ≤ t) :
    c < fluidQueueLength q₀ lam mu theta c t := by
  rcases eq_or_lt_of_le hlam with hcrit | hover
  · rw [fluidQueueLength_of_gt_of_crit hq₀ hcrit.symm]
    linarith [mul_pos (sub_pos.2 hq₀) (Real.exp_pos (-theta * t))]
  · rw [fluidQueueLength_of_gt_of_overloaded hq₀ hover]
    exact lt_of_lt_of_le (lt_min hq₀ ((lt_div_iff₀ hθ).2 (by linarith)))
      (le_affineRelaxationFrom_of_le hθ ht (min_le_left _ _) (min_le_right _ _))
/-- Strictly above `c` before `t₁*` in the underloaded downward-switching regime (`c < q₀`,
`lam < mu * c`, `t < t₁*`). -/
theorem c_lt_fluidQueueLength_of_lt_downSwitchTime {q₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (hθ : 0 < theta) (ht : t < fluidDownSwitchTime q₀ lam mu theta c) :
    c < fluidQueueLength q₀ lam mu theta c t := by
  rw [fluidQueueLength_eq_erlangA_add hq₀ hlam hθ]
  have ht' : t < 0 + erlangAQueueEmptyingTime (q₀ - c) lam mu theta c := by
    rwa [zero_add, ← fluidDownSwitchTime_eq_erlangAQueueEmptyingTime]
  linarith [erlangAQueue_pos_of_lt (sub_nonneg.2 hq₀.le) hlam hθ ht', erlangABusyShifted_of_le
    (q₀ := q₀ - c) (lam := lam) (μ := mu) (θ := theta) (m := c) (t₀ := 0) ht'.le]
/-- Strictly below `c` after `t₁*` in the underloaded downward-switching regime (`c < q₀`,
`lam < mu * c`, `t₁* < t`). -/
theorem fluidQueueLength_lt_of_downSwitchTime_lt {q₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (hmu : 0 < mu) (ht : fluidDownSwitchTime q₀ lam mu theta c < t) :
    fluidQueueLength q₀ lam mu theta c t < c := by
  rw [fluidQueueLength_of_gt_of_underloaded_gt hq₀ hlam ht, affineRelaxationFrom_apply]
  nlinarith [(div_lt_iff₀ hmu).2 (by linarith : lam < c * mu), Real.exp_lt_one_iff.2
    (show -mu * (t - fluidDownSwitchTime q₀ lam mu theta c) < 0 by nlinarith [sub_pos.2 ht])]
/-- At or below `c` from `t₁*` onward in the underloaded downward-switching regime (`c < q₀`,
`lam < mu * c`, `t₁* ≤ t`). -/
theorem fluidQueueLength_le_of_downSwitchTime_le {q₀ lam mu theta c t : ℝ} (hq₀ : c < q₀)
    (hlam : lam < mu * c) (hmu : 0 < mu) (hθ : 0 < theta)
    (ht : fluidDownSwitchTime q₀ lam mu theta c ≤ t) : fluidQueueLength q₀ lam mu theta c t ≤ c :=
  (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ (fluidQueueLength_at_downSwitchTime hq₀ hlam hθ).le)
    fun h ↦ (fluidQueueLength_lt_of_downSwitchTime_lt hq₀ hlam hmu h).le
/-- At or below `c` when starting non-overloaded at or below `c` (`q₀ ≤ c`, `lam ≤ mu * c`,
`t ≥ 0`). -/
theorem fluidQueueLength_le_of_le_of_le {q₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : lam ≤ mu * c) (hmu : 0 < mu) (ht : 0 ≤ t) :
    fluidQueueLength q₀ lam mu theta c t ≤ c := by
  rw [fluidQueueLength_of_le_of_not_overloaded hq₀ hlam]
  exact affineRelaxationFrom_le_of_le hmu ht hq₀ ((div_le_iff₀ hmu).2 (by linarith))
/-- Strictly below `c` before `t₂*` in the overloaded upward-switching regime (`q₀ ≤ c`,
`mu * c < lam`, `t < t₂*`). -/
theorem fluidQueueLength_lt_of_lt_upSwitchTime {q₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (hmu : 0 < mu) (ht : t < fluidUpSwitchTime q₀ lam mu c) :
    fluidQueueLength q₀ lam mu theta c t < c := by
  rw [fluidQueueLength_of_le_of_overloaded_le (theta := theta) hq₀ hlam ht.le]
  refine ((strictMono_affineRelaxationFrom (hq₀.trans_lt ((lt_div_iff₀ hmu).2 (by linarith)))
    hmu 0) ht).trans_eq ?_
  rw [← fluidQueueLength_of_le_of_overloaded_le (theta := theta) hq₀ hlam le_rfl]
  exact fluidQueueLength_at_upSwitchTime hq₀ hlam hmu
/-- At or below `c` up to `t₂*` in the overloaded upward-switching regime (`q₀ ≤ c`,
`mu * c < lam`, `t ≤ t₂*`). -/
theorem fluidQueueLength_le_of_le_upSwitchTime {q₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (hmu : 0 < mu) (ht : t ≤ fluidUpSwitchTime q₀ lam mu c) :
    fluidQueueLength q₀ lam mu theta c t ≤ c :=
  (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ (fluidQueueLength_at_upSwitchTime hq₀ hlam hmu).le)
    fun h ↦ (fluidQueueLength_lt_of_lt_upSwitchTime hq₀ hlam hmu h).le
/-- Strictly above `c` after `t₂*` in the overloaded upward-switching regime (`q₀ ≤ c`,
`mu * c < lam`, `t₂* < t`). -/
theorem c_lt_fluidQueueLength_of_upSwitchTime_lt {q₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (hθ : 0 < theta) (ht : fluidUpSwitchTime q₀ lam mu c < t) :
    c < fluidQueueLength q₀ lam mu theta c t := by
  rw [fluidQueueLength_of_le_of_overloaded_gt hq₀ hlam hθ.ne' ht]
  simpa [affineRelaxationFrom_self] using strictMono_affineRelaxationFrom
    ((lt_div_iff₀ hθ).2 (by linarith)) hθ (fluidUpSwitchTime q₀ lam mu c) ht
/-- At or above `c` from `t₂*` onward in the overloaded upward-switching regime (`q₀ ≤ c`,
`mu * c < lam`, `t₂* ≤ t`). -/
theorem c_le_fluidQueueLength_of_upSwitchTime_le {q₀ lam mu theta c t : ℝ} (hq₀ : q₀ ≤ c)
    (hlam : mu * c < lam) (hmu : 0 < mu) (hθ : 0 < theta)
    (ht : fluidUpSwitchTime q₀ lam mu c ≤ t) : c ≤ fluidQueueLength q₀ lam mu theta c t :=
  (eq_or_lt_of_le ht).elim (fun h ↦ h ▸ (fluidQueueLength_at_upSwitchTime hq₀ hlam hmu).symm.le)
    fun h ↦ (c_lt_fluidQueueLength_of_upSwitchTime_lt hq₀ hlam hθ h).le
/-- Nonnegativity of `fluidQueueLength` for `t ≥ 0` under standard parameter assumptions. -/
theorem fluidQueueLength_nonneg {q₀ lam mu theta c t : ℝ} (hq₀ : 0 ≤ q₀) (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (ht : 0 ≤ t) :
    0 ≤ fluidQueueLength q₀ lam mu theta c t := by
  rcases lt_or_ge c q₀ with hgt | hle
  · rcases le_or_gt (mu * c) lam with hover | hunder
    · exact hc.le.trans (c_lt_fluidQueueLength_of_gt_of_ge hgt hover hθ ht).le
    · rw [fluidQueueLength_eq_erlangA_add hgt hunder hθ]
      linarith [erlangAQueue_nonneg (sub_nonneg.2 hgt.le) hunder hθ 0 t, div_nonneg hlam hmu.le,
        (erlangABusyShifted_mem_Icc (q₀ := q₀ - c) (θ := theta) hunder hmu 0 t).1]
  · rcases le_or_gt lam (mu * c) with hnot | hover
    · rw [fluidQueueLength_of_le_of_not_overloaded hle hnot]
      exact le_affineRelaxationFrom_of_le hmu ht hq₀ (div_nonneg hlam hmu.le)
    · rcases le_or_gt t (fluidUpSwitchTime q₀ lam mu c) with hpre | hpost
      · rw [fluidQueueLength_of_le_of_overloaded_le hle hover hpre]
        exact le_affineRelaxationFrom_of_le hmu ht hq₀ (div_nonneg hlam hmu.le)
      · exact hc.le.trans (c_lt_fluidQueueLength_of_upSwitchTime_lt hle hover hθ hpost).le
private lemma hasDerivWithinAt_affine_congr {f : ℝ → ℝ} {s : Set ℝ} {x₀ a b t₀ t : ℝ}
    (hb : b ≠ 0) (ht : t ∈ s) (heq : ∀ u ∈ s, f u = affineRelaxationFrom x₀ a b t₀ u) :
    HasDerivWithinAt f (a - b * f t) s t := by
  rw [heq t ht]
  exact (hasDerivAt_affineRelaxationFrom hb x₀ a t₀ t).hasDerivWithinAt.congr heq (heq t ht)
private lemma hasDerivWithinAt_two_affine {f : ℝ → ℝ} {tstar x₁ a₁ b₁ a₂ b₂ t : ℝ}
    (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h1 : ∀ u ≤ tstar, f u = affineRelaxationFrom x₁ a₁ b₁ 0 u)
    (h2 : ∀ u > tstar, f u = affineRelaxationFrom (f tstar) a₂ b₂ tstar u)
    (hmatch : a₁ - b₁ * f tstar = a₂ - b₂ * f tstar) :
    HasDerivWithinAt f (if t < tstar then a₁ - b₁ * f t else a₂ - b₂ * f t) (Ici 0) t := by
  have hpre (hm : t ≤ tstar) := hasDerivWithinAt_affine_congr (s := Iic tstar) hb₁ hm h1
  have hpost (hm : tstar ≤ t) := hasDerivWithinAt_affine_congr (s := Ici tstar) hb₂ hm fun u hu ↦
    (eq_or_lt_of_le hu).elim (fun h ↦ by rw [← h, affineRelaxationFrom_self]) (h2 u)
  rcases lt_trichotomy t tstar with hlt | rfl | hgt
  · simpa [hlt] using ((hpre hlt.le).hasDerivAt (Iic_mem_nhds hlt)).hasDerivWithinAt
  · simpa using ((by rw [← hmatch]; exact hpre le_rfl :
      HasDerivWithinAt f (a₂ - b₂ * f t) (Iic t) t).union (hpost le_rfl)).mono
      (by rw [Iic_union_Ici]; exact subset_univ _)
  · simpa [hgt.not_gt] using ((hpost hgt.le).hasDerivAt (Ici_mem_nhds hgt)).hasDerivWithinAt
/-- `fluidQueueLength` solves the constant-rate Erlang-A fluid ODE within `[0, ∞)` at every
`t ≥ 0` (including the switching times `t₁*` and `t₂*`). -/
theorem hasDerivWithinAt_fluidQueueLength {q₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt (fluidQueueLength q₀ lam mu theta c)
      (erlangAFluidDrift lam mu theta c (fluidQueueLength q₀ lam mu theta c t)) (Ici 0) t := by
  have ht0 : 0 ≤ t := ht
  rcases lt_or_ge c q₀ with hq₀ | hq₀
  · rcases lt_trichotomy lam (mu * c) with hlam | hlam | hlam
    · have hv := fluidQueueLength_at_downSwitchTime hq₀ hlam hθ
      convert hasDerivWithinAt_two_affine (a₁ := lam - mu * c + theta * c) (a₂ := lam)
        hθ.ne' hmu.ne' (fun u hu ↦ fluidQueueLength_of_gt_of_underloaded_le hq₀ hlam hu)
        (fun u hu ↦ by rw [hv]; exact fluidQueueLength_of_gt_of_underloaded_gt hq₀ hlam hu)
        (by rw [hv]; ring) using 1
      split_ifs with hlt
      · rw [erlangAFluidDrift_of_ge
          (c_lt_fluidQueueLength_of_lt_downSwitchTime hq₀ hlam hθ hlt).le]
      · rw [erlangAFluidDrift_of_le
          (fluidQueueLength_le_of_downSwitchTime_le hq₀ hlam hmu hθ (not_lt.1 hlt))]
    · rw [erlangAFluidDrift_of_ge (c_lt_fluidQueueLength_of_gt_of_ge hq₀ hlam.symm.le hθ ht0).le,
        show lam - mu * c + theta * c - theta * fluidQueueLength q₀ lam mu theta c t =
          theta * c - theta * fluidQueueLength q₀ lam mu theta c t by rw [hlam]; ring]
      exact hasDerivWithinAt_affine_congr hθ.ne' ht fun u _ ↦ by
        rw [fluidQueueLength_of_gt_of_crit hq₀ hlam, affineRelaxationFrom_apply, sub_zero,
          mul_div_cancel_left₀ _ hθ.ne']
    · rw [erlangAFluidDrift_of_ge (c_lt_fluidQueueLength_of_gt_of_ge hq₀ hlam.le hθ ht0).le]
      exact hasDerivWithinAt_affine_congr hθ.ne' ht
        fun u _ ↦ fluidQueueLength_of_gt_of_overloaded hq₀ hlam u
  · rcases le_or_gt lam (mu * c) with hlam | hlam
    · rw [erlangAFluidDrift_of_le (fluidQueueLength_le_of_le_of_le hq₀ hlam hmu ht0)]
      exact hasDerivWithinAt_affine_congr hmu.ne' ht
        fun u _ ↦ fluidQueueLength_of_le_of_not_overloaded hq₀ hlam u
    · have hv := fluidQueueLength_at_upSwitchTime (theta := theta) hq₀ hlam hmu
      convert hasDerivWithinAt_two_affine (a₁ := lam) (a₂ := lam - mu * c + theta * c)
        hmu.ne' hθ.ne' (fun u hu ↦ fluidQueueLength_of_le_of_overloaded_le hq₀ hlam hu)
        (fun u hu ↦ by rw [hv]; exact fluidQueueLength_of_le_of_overloaded_gt hq₀ hlam hθ.ne' hu)
        (by rw [hv]; ring) using 1
      split_ifs with hlt
      · rw [erlangAFluidDrift_of_le (fluidQueueLength_le_of_le_upSwitchTime hq₀ hlam hmu hlt.le)]
      · rw [erlangAFluidDrift_of_ge
          (c_le_fluidQueueLength_of_upSwitchTime_le hq₀ hlam hmu hθ (not_lt.1 hlt))]
/-- Uniqueness on `[0, ∞)` for the constant-rate Erlang-A fluid ODE via Grönwall's inequality. -/
theorem eq_fluidQueueLength_of_hasDerivWithinAt {q : ℝ → ℝ} {q₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hq0 : q 0 = q₀) (hq : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt q (erlangAFluidDrift lam mu theta c (q t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : q t = fluidQueueLength q₀ lam mu theta c t :=
  dist_le_zero.1 <| (zero_mul (_ : ℝ)).symm ▸ dist_le_of_trajectories_ODE
    (fun _ ↦ lipschitzWith_erlangAFluidDrift lam mu theta c)
    (fun s hs ↦ (hq s hs.1).continuousWithinAt.mono fun _ hu ↦ hu.1)
    (fun s hs ↦ (hq s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (continuous_fluidQueueLength hmu hθ).continuousOn
    (fun s hs ↦ (hasDerivWithinAt_fluidQueueLength hmu hθ hs.1).mono (Ici_subset_Ici.2 hs.1))
    (by rw [hq0, fluidQueueLength_zero hmu hθ, dist_self]) t ⟨ht, le_rfl⟩
/-- Totalization-free critical-boundary counterexample: when `q₀ > c` and `lam = mu * c`
(`0 < mu`, `0 < theta`), for **every** finite real switching threshold `t₁ : ℝ`, the two-piece
underloaded formula fails to solve the Erlang-A fluid ODE on `[0, ∞)`. -/
theorem fluidQueueLength_no_switchTime_at_critical {q₀ lam mu theta c : ℝ}
    (hq₀ : c < q₀) (hlam : lam = mu * c) (hmu : 0 < mu) (hθ : 0 < theta) (t₁ : ℝ) :
    let qCand : ℝ → ℝ := fun t ↦
      if t ≤ t₁ then
        (lam - mu * c + theta * c) / theta +
          (q₀ - (lam - mu * c + theta * c) / theta) * Real.exp (-theta * t)
      else lam / mu + (c - lam / mu) * Real.exp (-mu * (t - t₁))
    qCand (max t₁ 0 + 1) ≠ fluidQueueLength q₀ lam mu theta c (max t₁ 0 + 1) ∧
      ¬ (qCand 0 = q₀ ∧ ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt qCand (erlangAFluidDrift lam mu theta c (qCand t)) (Ici 0) t) := by
  intro qCand
  set T := max t₁ 0 + 1
  have hT_gt : t₁ < T := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hT_nonneg : 0 ≤ T := le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
  have hcand : qCand T = c := by
    simp only [qCand, hT_gt.not_ge, ↓reduceIte, hlam, mul_div_cancel_left₀ _ hmu.ne',
      sub_self, zero_mul, add_zero]
  have htrue : c < fluidQueueLength q₀ lam mu theta c T :=
    c_lt_fluidQueueLength_of_gt_of_ge hq₀ hlam.symm.le hθ hT_nonneg
  have hne : qCand T ≠ fluidQueueLength q₀ lam mu theta c T := by linarith
  exact ⟨hne, fun ⟨h0, hd⟩ ↦ hne (eq_fluidQueueLength_of_hasDerivWithinAt hmu hθ h0 hd hT_nonneg)⟩
end FluidTrajectory

/-! ### 4. Steady-state fluid queue limit (`cCor`) -/

section SteadyState
/-- Steady-state fluid queue length `(lam - mu * c + theta * c) / theta` if `mu * c < lam`, and
`lam / mu` if `lam ≤ mu * c`. -/
noncomputable def fluidQueueSteadyState (lam mu theta c : ℝ) : ℝ :=
  if mu * c < lam then (lam - mu * c + theta * c) / theta else lam / mu
/-- Unapplied definitional equality for `fluidQueueSteadyState`. -/
theorem fluidQueueSteadyState_def (lam mu theta c : ℝ) : fluidQueueSteadyState lam mu theta c =
    if mu * c < lam then (lam - mu * c + theta * c) / theta else lam / mu := by rfl
/-- Evaluation formula for `fluidQueueSteadyState`. -/
@[simp] theorem fluidQueueSteadyState_apply (lam mu theta c : ℝ) :
    fluidQueueSteadyState lam mu theta c =
      if mu * c < lam then (lam - mu * c + theta * c) / theta else lam / mu := by rfl
/-- Nonnegativity of `fluidQueueSteadyState` when `0 ≤ lam`, `0 < mu`, `0 < theta`, `0 ≤ c`. -/
theorem fluidQueueSteadyState_nonneg {lam mu theta c : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 ≤ c) : 0 ≤ fluidQueueSteadyState lam mu theta c := by
  by_cases h : mu * c < lam <;> simp only [fluidQueueSteadyState_apply, h, ↓reduceIte]
  · exact div_nonneg (by nlinarith) hθ.le
  · exact div_nonneg hlam hmu.le
/-- `fluidQueueSteadyState` is an equilibrium of `erlangAFluidDrift`. -/
theorem erlangAFluidDrift_steadyState {mu theta : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) (lam c : ℝ) :
    erlangAFluidDrift lam mu theta c (fluidQueueSteadyState lam mu theta c) = 0 := by
  by_cases h : mu * c < lam <;> simp only [fluidQueueSteadyState_apply, h, ↓reduceIte]
  · rw [erlangAFluidDrift_of_ge ((le_div_iff₀ hθ).2 (by linarith))]; field_simp [hθ.ne']; ring
  · rw [erlangAFluidDrift_of_le ((div_le_iff₀ hmu).2 (by linarith [not_lt.1 h]))]
    field_simp [hmu.ne']; ring
/-- Convergence of `fluidQueueLength` to `fluidQueueSteadyState` as `t → ∞` across all regimes. -/
theorem tendsto_fluidQueueLength_atTop {q₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) :
    Tendsto (fluidQueueLength q₀ lam mu theta c) atTop
      (𝓝 (fluidQueueSteadyState lam mu theta c)) := by
  simp only [fluidQueueSteadyState_apply]
  rcases lt_or_ge c q₀ with hq₀ | hq₀
  · rcases lt_trichotomy lam (mu * c) with hlam | hlam | hlam
    · simp only [not_lt.2 hlam.le, ↓reduceIte]
      refine (tendsto_affineRelaxationFrom_atTop (x₀ := c) hmu
        (fluidDownSwitchTime q₀ lam mu theta c)).congr' ?_
      filter_upwards [eventually_gt_atTop (fluidDownSwitchTime q₀ lam mu theta c)] with t ht
      exact (fluidQueueLength_of_gt_of_underloaded_gt hq₀ hlam ht).symm
    · simp only [hlam, lt_self_iff_false, ↓reduceIte, mul_div_cancel_left₀ _ hmu.ne']
      have hlim := (tendsto_expDecayFrom_atTop (x₀ := q₀ - c) hθ 0).const_add c
      simpa only [add_zero] using hlim.congr fun t ↦ by
        rw [fluidQueueLength_of_gt_of_crit hq₀ rfl, expDecayFrom_apply, sub_zero]
    · simp only [hlam, ↓reduceIte]
      exact (tendsto_affineRelaxationFrom_atTop (x₀ := q₀) hθ 0).congr
        fun t ↦ (fluidQueueLength_of_gt_of_overloaded hq₀ hlam t).symm
  · rcases le_or_gt lam (mu * c) with hlam | hlam
    · simp only [not_lt.2 hlam, ↓reduceIte]
      exact (tendsto_affineRelaxationFrom_atTop (x₀ := q₀) hmu 0).congr
        fun t ↦ (fluidQueueLength_of_le_of_not_overloaded hq₀ hlam t).symm
    · simp only [hlam, ↓reduceIte]
      refine (tendsto_affineRelaxationFrom_atTop (x₀ := c) hθ
        (fluidUpSwitchTime q₀ lam mu c)).congr' ?_
      filter_upwards [eventually_gt_atTop (fluidUpSwitchTime q₀ lam mu c)] with t ht
      exact (fluidQueueLength_of_le_of_overloaded_gt hq₀ hlam hθ.ne' ht).symm
end SteadyState

end Papers.arxiv_2308_04684
