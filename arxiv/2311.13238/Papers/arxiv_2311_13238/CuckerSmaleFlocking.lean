module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Continelli, Cristina Pignotti,
   "Hegselmann-Krause and Cucker-Smale type models with attractive-repulsive interaction",
   arXiv:2311.13238, https://arxiv.org/abs/2311.13238, DOI:
   https://doi.org/10.4310/CMS.250607103236. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2311_13238.Defs
public import Papers.arxiv_2311_13238.CuckerSmalePrelim
public import Papers.arxiv_2311_13238.CuckerSmaleLyapunov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Cucker--Smale Model with Attractive--Repulsive Interaction: Asymptotic Flocking

Asymptotic flocking theorem (`\label{af}`, Theorem 6.1), improper-integral equivalence for the
heavy-tail condition `\eqref{infint}`, and intended-domain non-vacuity witness for the
Cucker--Smale flocking model with time-switching attractive--repulsive interaction on
$\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), proved under standard Lean axioms.

## Main declarations

* **Improper integral characterizations (`\eqref{infint}`)**:
  `tendsto_integral_sInf_atTop_iff_lintegral_eq_top`, `tendsto_integral_csSpatialWeight_atTop`.
* **Main asymptotic flocking theorem (Theorem 6.1)**:
  `cs_asymptotic_flocking`.
* **Intended-domain non-vacuity**:
  `cs_asymptotic_flocking_nonvacuous`.

## Source correspondence

* `main.tex` (`arXiv:2311.13238v1`), Sections 6--7
  (`lines 748--753`, `851--858`, `1092--1128`):
  - Display `\eqref{infint}` (line 750): `tendsto_integral_sInf_atTop_iff_lintegral_eq_top`,
    `tendsto_integral_csSpatialWeight_atTop`.
  - Theorem 6.1: `cs_asymptotic_flocking` (proved directly from the theorem's stated
    hypotheses without imposing an external upper bound `t (2 * n + 1) - t (2 * n) ≤ T`, by
    partitioning each attractive interval into subintervals of length at most `T` as indicated on
    lines 851--854).

## Formalization Notes

* In the statement of Theorem 6.1 (`\label{af}`, line 749 of `main.tex`, `arXiv:2311.13238v1`),
  $\tilde\psi$ is printed with domain $\mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ whereas
  line 729, display `\eqref{infint}` (line 750), and Section 7 use the scalar distance kernel
  $\tilde\psi : \mathbb{R} \to \mathbb{R}$. System `\eqref{onoffcs}` is formalized via the
  Cucker--Smale velocity-alignment equation `IsCSSolution` (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2311_13238

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal ENNReal Topology

/-! ### 1. Improper Integral Equivalence and Spatial Weight Divergence -/

section ImproperIntegral

private lemma csSpatialWeight_zero_eq_sInf {ψ : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    csSpatialWeight 0 (1 / (|ψ 0| + 1)) ψ r = sInf (ψ '' Set.Icc 0 r) := by
  let T₀ : ℝ := 1 / (|ψ 0| + 1)
  have hinv : 1 / T₀ = |ψ 0| + 1 := one_div_one_div (|ψ 0| + 1)
  rw [csSpatialWeight_def]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  rw [hinv, min_eq_left_iff]
  by_cases hbdd : BddBelow (ψ '' Set.Icc 0 r)
  · have hle0 : sInf (ψ '' Set.Icc 0 r) ≤ ψ 0 := csInf_le hbdd ⟨0, ⟨le_rfl, hr⟩, rfl⟩
    linarith [le_abs_self (ψ 0)]
  · rw [Real.sInf_of_not_bddBelow hbdd]
    linarith [abs_nonneg (ψ 0)]

private lemma sInf_Icc_pos {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r) (hcont : Continuous ψ) {r : ℝ}
    (hr : 0 ≤ r) : 0 < sInf (ψ '' Set.Icc 0 r) := by
  rw [← csSpatialWeight_zero_eq_sInf hr]
  exact csSpatialWeight_pos (by positivity) hpos hcont hr

private lemma antitoneOn_sInf_Icc {ψ : ℝ → ℝ} (hcont : Continuous ψ) :
    AntitoneOn (fun r ↦ sInf (ψ '' Set.Icc 0 r)) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  dsimp only
  rw [← csSpatialWeight_zero_eq_sInf hr₁, ← csSpatialWeight_zero_eq_sInf hr₂]
  exact antitoneOn_csSpatialWeight 0 (1 / (|ψ 0| + 1)) hcont hr₁ hr₂ hr₁₂

private lemma intervalIntegrable_sInf_Icc {ψ : ℝ → ℝ} (hcont : Continuous ψ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun r ↦ sInf (ψ '' Set.Icc 0 r)) volume a b := by
  have hc : ContinuousOn (fun r ↦ sInf (ψ '' Set.Icc 0 r)) (Set.Ici 0) :=
    (continuousOn_csSpatialWeight 0 (1 / (|ψ 0| + 1)) hcont).congr
      fun r hr ↦ (csSpatialWeight_zero_eq_sInf hr).symm
  refine (hc.mono ?_).intervalIntegrable
  intro r hr
  exact (le_min ha hb).trans hr.1

/-- Equivalence between improper Riemann-interval divergence and Lebesgue `lintegral` divergence on
`(0, ∞)` for the running minimum kernel `r ↦ sInf (ψ '' Set.Icc 0 r)`. -/
theorem tendsto_integral_sInf_atTop_iff_lintegral_eq_top {ψ : ℝ → ℝ}
    (hpos : ∀ r, 0 < ψ r) (hcont : Continuous ψ) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
      Filter.atTop Filter.atTop ↔
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (sInf (ψ '' Set.Icc 0 r)) = ⊤ := by
  let f : ℝ → ℝ := fun r ↦ sInf (ψ '' Set.Icc 0 r)
  let F : ℝ → ℝ := fun R ↦ ∫ r in (0 : ℝ)..R, f r
  have hF_mono : MonotoneOn F (Set.Ici 0) := by
    intro R₁ hR₁ R₂ hR₂ hR₁₂
    have hsplit : F R₁ + ∫ r in R₁..R₂, f r = F R₂ :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegrable_sInf_Icc hcont le_rfl hR₁)
        (intervalIntegrable_sInf_Icc hcont hR₁ hR₂)
    have hnn : 0 ≤ ∫ r in R₁..R₂, f r :=
      intervalIntegral.integral_nonneg hR₁₂ fun r hr ↦ (sInf_Icc_pos hpos hcont (hR₁.trans hr.1)).le
    linarith
  have hF_nn : ∀ n : ℕ, 0 ≤ F (n : ℝ) := fun n ↦
    intervalIntegral.integral_nonneg (Nat.cast_nonneg n)
      fun r hr ↦ (sInf_Icc_pos hpos hcont hr.1).le
  have hofReal_eq : ∀ n : ℕ,
      ENNReal.ofReal (F (n : ℝ)) = ∫⁻ r in Set.Ioc (0 : ℝ) (n : ℝ), ENNReal.ofReal (f r) := by
    intro n
    have hint_Ioc : IntegrableOn f (Set.Ioc 0 (n : ℝ)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
        (intervalIntegrable_sInf_Icc hcont le_rfl (Nat.cast_nonneg n))
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (n : ℝ))] f :=
      ae_restrict_of_forall_mem measurableSet_Ioc
        fun r hr ↦ (sInf_Icc_pos hpos hcont hr.1.le).le
    dsimp [F]
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn_ae]
  have hunion : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) (n : ℝ) := by
    ext r
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun hr ↦ ?_, fun ⟨_, hr, _⟩ ↦ hr⟩
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n, hr, hn.le⟩
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Set.Ioc (0 : ℝ) (n : ℝ)) :=
    Monotone.directed_le fun i j hij ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hij)
  have hlint_eq : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (f r)) =
      ⨆ n : ℕ, ENNReal.ofReal (F (n : ℝ)) := by
    rw [hunion, MeasureTheory.setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_congr fun n ↦ (hofReal_eq n).symm
  rw [hlint_eq]
  constructor
  · intro htend
    by_contra hne_top
    set S : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (F (n : ℝ))
    obtain ⟨R₀, hR₀⟩ := Filter.tendsto_atTop_atTop.mp htend (S.toReal + 1)
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 R₀)
    have hn_ge : R₀ ≤ (n : ℝ) := ((le_max_right 0 R₀).trans hn.le)
    have hFn_gt : S.toReal + 1 ≤ F (n : ℝ) := hR₀ (n : ℝ) hn_ge
    have hFn_le : F (n : ℝ) ≤ S.toReal := by
      rw [← ENNReal.toReal_ofReal (hF_nn n)]
      exact ENNReal.toReal_mono hne_top (le_iSup (fun k : ℕ ↦ ENNReal.ofReal (F (k : ℝ))) n)
    linarith
  · intro htop
    rw [Filter.tendsto_atTop]
    intro B
    have hlt_top : ENNReal.ofReal (max B 0) < ⨆ n : ℕ, ENNReal.ofReal (F (n : ℝ)) := by
      rw [htop]
      exact ENNReal.ofReal_lt_top
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt_top
    have hB_lt : max B 0 < F (n : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right B 0)).mp hn
    filter_upwards [Filter.eventually_ge_atTop (n : ℝ)] with R hR
    have hFn_le : F (n : ℝ) ≤ F R :=
      hF_mono (Nat.cast_nonneg n) ((Nat.cast_nonneg n).trans hR) hR
    linarith [le_max_left B 0]

/-- Divergence of `∫ r in 0..R, sInf (ψ '' Set.Icc 0 r)` as `R → +∞` implies divergence of the
truncated spatial weight integral `∫ r in 0..R, csSpatialWeight K T ψ r` for any `K`, `T > 0`, and
continuous `ψ`. -/
theorem tendsto_integral_csSpatialWeight_atTop {K T : ℝ} (hT : 0 < T) {ψ : ℝ → ℝ}
    (hcont : Continuous ψ)
    (hinfint : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, csSpatialWeight K T ψ r)
      Filter.atTop Filter.atTop := by
  let f : ℝ → ℝ := fun r ↦ sInf (ψ '' Set.Icc 0 r)
  let c : ℝ := Real.exp (-K * T) / T
  have hc_pos : 0 < c := div_pos (Real.exp_pos _) hT
  by_cases halways : ∀ r ≥ (0 : ℝ), c ≤ Real.exp (-K * T) * f r
  · have hlin : Filter.Tendsto (fun R : ℝ ↦ R * c) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_mul_const hc_pos Filter.tendsto_id
    refine hlin.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have hcongr : EqOn (csSpatialWeight K T ψ) (fun _ ↦ c) (Set.uIcc 0 R) := by
      rw [Set.uIcc_of_le hR]
      intro r hr
      rw [csSpatialWeight_def]
      exact min_eq_right (halways r hr.1)
    symm
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  · push Not at halways
    obtain ⟨r₀, hr₀_nn, hr₀_lt⟩ := halways
    let C₀ : ℝ := (∫ r in (0 : ℝ)..r₀, csSpatialWeight K T ψ r) -
      Real.exp (-K * T) * ∫ r in (0 : ℝ)..r₀, f r
    have htail : Filter.Tendsto
        (fun R : ℝ ↦ (∫ r in (0 : ℝ)..R, f r) * Real.exp (-K * T) + C₀)
        Filter.atTop Filter.atTop :=
      (Filter.Tendsto.atTop_mul_const (Real.exp_pos (-K * T)) hinfint).atTop_add tendsto_const_nhds
    refine htail.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r₀] with R hR
    have hR_nn : 0 ≤ R := hr₀_nn.trans hR
    have hg_split :
        (∫ r in (0 : ℝ)..r₀, csSpatialWeight K T ψ r) +
          ∫ r in r₀..R, csSpatialWeight K T ψ r =
        ∫ r in (0 : ℝ)..R, csSpatialWeight K T ψ r :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegrable_csSpatialWeight K T hcont le_rfl hr₀_nn)
        (intervalIntegrable_csSpatialWeight K T hcont hr₀_nn hR_nn)
    have hf_split :
        (∫ r in (0 : ℝ)..r₀, f r) + ∫ r in r₀..R, f r = ∫ r in (0 : ℝ)..R, f r :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegrable_sInf_Icc hcont le_rfl hr₀_nn)
        (intervalIntegrable_sInf_Icc hcont hr₀_nn hR_nn)
    have hcongr : EqOn (csSpatialWeight K T ψ) (fun r ↦ Real.exp (-K * T) * f r)
        (Set.uIcc r₀ R) := by
      rw [Set.uIcc_of_le hR]
      intro r hr
      rw [csSpatialWeight_def]
      refine min_eq_left ?_
      have hanti : f r ≤ f r₀ := antitoneOn_sInf_Icc hcont hr₀_nn (hr₀_nn.trans hr.1) hr.1
      exact (mul_le_mul_of_nonneg_left hanti (Real.exp_nonneg _)).trans hr₀_lt.le
    have htail_eq : ∫ r in r₀..R, csSpatialWeight K T ψ r =
        Real.exp (-K * T) * ∫ r in r₀..R, f r := by
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    have hmul := congrArg (Real.exp (-K * T) * ·) hf_split
    rw [mul_add, mul_comm (Real.exp (-K * T)) (∫ r in (0 : ℝ)..R, f r)] at hmul
    dsimp [C₀]
    linarith

end ImproperIntegral

/-! ### 2. Main Asymptotic Flocking Theorem -/

section FlockingTheorem

variable {N d : ℕ}

/-- **Asymptotic flocking for the attractive--repulsive Cucker--Smale model**: under positivity,
boundedness, continuity, and divergence of `∫ r in 0..R, sInf (ψ '' Set.Icc 0 r)` as `R → +∞` on
`ψ : ℝ → ℝ`, together with the repulsive-length bound
`t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ`, the attractive-length lower
bound `1 / influenceSupNorm ψ < t (2 * n + 1) - t (2 * n)`, and summability of
`Real.log (badGrowthFactor (influenceSupNorm ψ) t p)`, every solution `(x, v)` with `2 ≤ N`
exhibits asymptotic flocking. -/
theorem cs_asymptotic_flocking (hN : 2 ≤ N) {ψ : ℝ → ℝ} (hpos : ∀ r, 0 < ψ r)
    (hbdd : Bornology.IsBounded (Set.range ψ)) (hcont : Continuous ψ)
    (hinfint : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
      Filter.atTop Filter.atTop)
    {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    (htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ)
    (htgood : ∀ n : ℕ, 1 / influenceSupNorm ψ < t (2 * n + 1) - t (2 * n))
    (hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p))
    {x₀ v₀ : Fin N → EuclideanSpace ℝ (Fin d)} {x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hsol : IsCSSolution t ψ x₀ v₀ x v) :
    ExhibitsAsymptoticFlocking x v := by
  let K : ℝ := influenceSupNorm ψ
  have hK : 0 < K := influenceSupNorm_pos hpos hbdd
  let T : ℝ := 1 / K
  have hT : 0 < T := one_div_pos.mpr hK
  have hx : ∀ i : Fin N, ContinuousOn (x i) (Set.Ici 0) := fun i ↦ (isCSSolution_iff.mp hsol i).1
  let Ψ : ℝ → ℝ := fun R ↦ ∫ r in (0 : ℝ)..R, csSpatialWeight K T ψ r
  let E : ℝ → ℝ := fun s ↦ ensembleDiam v s + Ψ (csRunningMaxDiam x s)
  have hΨ_nn : ∀ R ≥ 0, 0 ≤ Ψ R := fun R hR ↦
    intervalIntegral.integral_nonneg hR fun r hr ↦ (csSpatialWeight_pos hT hpos hcont hr.1).le
  have hΨ_mono : MonotoneOn Ψ (Set.Ici 0) := by
    intro R₁ hR₁ R₂ hR₂ hR₁₂
    have hsplit : Ψ R₁ + ∫ r in R₁..R₂, csSpatialWeight K T ψ r = Ψ R₂ :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegrable_csSpatialWeight K T hcont le_rfl hR₁)
        (intervalIntegrable_csSpatialWeight K T hcont hR₁ hR₂)
    have hnn : 0 ≤ ∫ r in R₁..R₂, csSpatialWeight K T ψ r :=
      intervalIntegral.integral_nonneg hR₁₂
        fun r hr ↦ (csSpatialWeight_pos hT hpos hcont (hR₁.trans hr.1)).le
    linarith
  have hE_sub : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b - a ≤ T →
      IsPosAlignmentOn (fun i j s ↦ ψ ‖x i s - x j s‖) v a b → E b ≤ E a := by
    intro a b ha hab hbT hy
    have hdV := cs_posAlignment_diam_contraction_subinterval hN hpos hbdd hcont hx hT ha hab hbT hy
    have hΨ_split : Ψ (csRunningMaxDiam x a) +
        ∫ r in csRunningMaxDiam x a..csRunningMaxDiam x b, csSpatialWeight K T ψ r =
        Ψ (csRunningMaxDiam x b) :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegrable_csSpatialWeight K T hcont le_rfl (csRunningMaxDiam_nonneg x a))
        (intervalIntegrable_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x a)
          (csRunningMaxDiam_nonneg x b))
    have hdiss : ∫ r in csRunningMaxDiam x a..csRunningMaxDiam x b, csSpatialWeight K T ψ r ≤
        ensembleDiam v a * ∫ s in a..b, csPhi K T ψ x s := by
      refine cs_spatialWeight_integral_le hpos hcont hsol K hT ha hab (ensembleDiam_nonneg v a)
        fun s hs ↦ ?_
      simpa using posAlignment_diam_le hN hK.le hy
        (fun i j u _ ↦ ⟨(hpos _).le, le_influenceSupNorm hbdd _⟩) hs
    dsimp [E]
    linarith
  have hE_good : ∀ n : ℕ, E (t (2 * n + 1)) ≤ E (t (2 * n)) := by
    intro n
    let a : ℝ := t (2 * n)
    let b : ℝ := t (2 * n + 1)
    have ha : 0 ≤ a := ht.nonneg (2 * n)
    have hab : a ≤ b := (ht.strictMono (by omega)).le
    let m : ℕ := Nat.floor ((b - a) / T) + 1
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    let h : ℝ := (b - a) / (m : ℝ)
    have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hm_pos.le
    have hh_le_T : h ≤ T := by
      have hlt : (b - a) / T < (m : ℝ) := by
        dsimp [m]
        exact_mod_cast Nat.lt_floor_add_one ((b - a) / T)
      have hmul : b - a < (m : ℝ) * T := (div_lt_iff₀ hT).mp hlt
      exact ((div_lt_iff₀ hm_pos).mpr (by linarith)).le
    let τ : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have hτ0 : τ 0 = a := by simp [τ]
    have hτm : τ m = b := by dsimp [τ, h]; rw [mul_div_cancel₀ _ hm_pos.ne']; ring
    have hτ_step : ∀ k : ℕ, τ (k + 1) - τ k = h := fun k ↦ by dsimp [τ]; push_cast; ring
    have hτ_le_b : ∀ k ≤ m, τ k ≤ b := by
      intro k hk
      rw [← hτm]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_nn) a
    have hchain : ∀ k ≤ m, E (τ k) ≤ E a := by
      intro k hk
      induction k with
      | zero => rw [hτ0]
      | succ k ih =>
        have hk_le : k ≤ m := Nat.le_of_succ_le hk
        have hτk_nn : 0 ≤ τ k := add_nonneg ha (mul_nonneg (Nat.cast_nonneg k) hh_nn)
        have hτ_le : τ k ≤ τ (k + 1) := by linarith [hτ_step k]
        have hsub : Set.Icc (τ k) (τ (k + 1)) ⊆ Set.Icc a b := fun s hs ↦
          ⟨(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh_nn)).trans hs.1,
            hs.2.trans (hτ_le_b (k + 1) hk)⟩
        have hy_sub := (cs_posAlignment_good ht hsol n).mono_Icc hsub
        exact (hE_sub hτk_nn hτ_le (by rw [hτ_step k]; exact hh_le_T) hy_sub).trans (ih hk_le)
    simpa [hτm] using hchain m le_rfl
  let c : ℝ := Real.exp (-K * T) / T
  have hc_pos : 0 < c := div_pos (Real.exp_pos _) hT
  have hE_bad : ∀ n : ℕ,
      E (t (2 * n + 2)) ≤
        Real.exp (Real.log (badGrowthFactor K t n) + c * (t (2 * n + 2) - t (2 * n + 1))) *
          E (t (2 * n + 1)) := by
    intro n
    let Δ : ℝ := t (2 * n + 2) - t (2 * n + 1)
    have hΔ_pos : 0 < Δ := ht.bad_pos n
    have hB_gt : 1 < badGrowthFactor K t n := one_lt_badGrowthFactor hK ht (htn n)
    have hB_pos : 0 < badGrowthFactor K t n := zero_lt_one.trans hB_gt
    have hΨ_split : Ψ (csRunningMaxDiam x (t (2 * n + 1))) +
        ∫ r in csRunningMaxDiam x (t (2 * n + 1))..csRunningMaxDiam x (t (2 * n + 2)),
          csSpatialWeight K T ψ r =
        Ψ (csRunningMaxDiam x (t (2 * n + 2))) :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegrable_csSpatialWeight K T hcont le_rfl
          (csRunningMaxDiam_nonneg x (t (2 * n + 1))))
        (intervalIntegrable_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x (t (2 * n + 1)))
          (csRunningMaxDiam_nonneg x (t (2 * n + 2))))
    have hdiss : ∫ r in csRunningMaxDiam x (t (2 * n + 1))..csRunningMaxDiam x (t (2 * n + 2)),
        csSpatialWeight K T ψ r ≤
        ensembleDiam v (t (2 * n + 2)) * (c * Δ) := by
      have h1 : ∫ r in csRunningMaxDiam x (t (2 * n + 1))..csRunningMaxDiam x (t (2 * n + 2)),
          csSpatialWeight K T ψ r ≤
          ensembleDiam v (t (2 * n + 2)) *
            ∫ s in t (2 * n + 1)..t (2 * n + 2), csPhi K T ψ x s := by
        refine cs_spatialWeight_integral_le hpos hcont hsol K hT (ht.nonneg (2 * n + 1))
          (ht.strictMono (by omega)).le (ensembleDiam_nonneg v _) fun s hs ↦ ?_
        exact (ensembleDiam_le_iff (ensembleDiam_nonneg v _)).mpr fun i j ↦
          cs_bad_vel_norm_sub_le_diam hN hpos hbdd ht hsol n hs hs i j
      have h2 : ∫ s in t (2 * n + 1)..t (2 * n + 2), csPhi K T ψ x s ≤ c * Δ := by
        have hc_int : ∫ _s in t (2 * n + 1)..t (2 * n + 2), c = Δ * c := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [mul_comm c Δ, ← hc_int]
        exact intervalIntegral.integral_mono_on (ht.strictMono (by omega)).le
          (intervalIntegrable_csPhi K T hcont hx (ht.nonneg (2 * n + 1)) (ht.nonneg (2 * n + 2)))
          continuousOn_const.intervalIntegrable fun s _ ↦ by rw [csPhi_def]; exact min_le_right _ _
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (ensembleDiam_nonneg v _))
    have hdV_gr := cs_bad_vel_diam_growth hN hpos hbdd ht (htn n) hsol
    have h1_exp : 1 + c * Δ ≤ Real.exp (c * Δ) := by linarith [Real.add_one_le_exp (c * Δ)]
    have hfac_eq : badGrowthFactor K t n * Real.exp (c * Δ) =
        Real.exp (Real.log (badGrowthFactor K t n) + c * Δ) := by
      rw [Real.exp_add, Real.exp_log hB_pos]
    have h1_lt_fac : 1 ≤ badGrowthFactor K t n * Real.exp (c * Δ) := by
      have hexp_gt : 1 ≤ Real.exp (c * Δ) := Real.one_le_exp (mul_pos hc_pos hΔ_pos).le
      nlinarith
    have hdV_term : ensembleDiam v (t (2 * n + 2)) * (1 + c * Δ) ≤
        (badGrowthFactor K t n * Real.exp (c * Δ)) * ensembleDiam v (t (2 * n + 1)) := by
      calc ensembleDiam v (t (2 * n + 2)) * (1 + c * Δ)
        _ ≤ (badGrowthFactor K t n * ensembleDiam v (t (2 * n + 1))) * (1 + c * Δ) :=
          mul_le_mul_of_nonneg_right hdV_gr (by positivity)
        _ = (badGrowthFactor K t n * (1 + c * Δ)) * ensembleDiam v (t (2 * n + 1)) := by ring
        _ ≤ (badGrowthFactor K t n * Real.exp (c * Δ)) * ensembleDiam v (t (2 * n + 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_exp hB_pos.le)
            (ensembleDiam_nonneg v _)
    have hΨ_term : Ψ (csRunningMaxDiam x (t (2 * n + 1))) ≤
        (badGrowthFactor K t n * Real.exp (c * Δ)) * Ψ (csRunningMaxDiam x (t (2 * n + 1))) :=
      (one_mul _).symm.trans_le
        (mul_le_mul_of_nonneg_right h1_lt_fac (hΨ_nn _ (csRunningMaxDiam_nonneg x _)))
    dsimp [E]
    rw [← hfac_eq, mul_add, ← hΨ_split]
    linarith
  have hbad_sum : Summable fun p : ℕ ↦ t (2 * p + 2) - t (2 * p + 1) :=
    summable_bad_of_summable_log_badGrowthFactor hK ht htn hsum1
  let rate : ℕ → ℝ := fun p ↦
    Real.log (badGrowthFactor K t p) + c * (t (2 * p + 2) - t (2 * p + 1))
  have hrate_sum : Summable rate := hsum1.add (hbad_sum.mul_left c)
  have hrate_nn : ∀ p : ℕ, 0 ≤ rate p := fun p ↦
    add_nonneg (Real.log_nonneg (one_lt_badGrowthFactor hK ht (htn p)).le)
      (mul_nonneg hc_pos.le (ht.bad_pos p).le)
  have hE0_nn : 0 ≤ E 0 := add_nonneg (ensembleDiam_nonneg v 0)
    (hΨ_nn _ (csRunningMaxDiam_nonneg x 0))
  have hE_even : ∀ n : ℕ, E (t (2 * n)) ≤ Real.exp (∑' p : ℕ, rate p) * E 0 := by
    have hind : ∀ n : ℕ, E (t (2 * n)) ≤ Real.exp (∑ p ∈ Finset.range n, rate p) * E 0 := by
      intro n
      induction n with
      | zero => simp [ht.zero]
      | succ n ih =>
        have hstep : E (t (2 * (n + 1))) ≤ Real.exp (rate n) * E (t (2 * n)) :=
          (hE_bad n).trans (mul_le_mul_of_nonneg_left (hE_good n) (Real.exp_nonneg _))
        calc E (t (2 * (n + 1)))
          _ ≤ Real.exp (rate n) * (Real.exp (∑ p ∈ Finset.range n, rate p) * E 0) :=
            hstep.trans (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))
          _ = Real.exp (∑ p ∈ Finset.range (n + 1), rate p) * E 0 := by
            rw [← mul_assoc, ← Real.exp_add, Finset.sum_range_succ, add_comm]
    intro n
    refine (hind n).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hE0_nn)
    exact hrate_sum.sum_le_tsum (Finset.range n) fun p _ ↦ hrate_nn p
  let C_top : ℝ := Real.exp (∑' p : ℕ, rate p) * E 0
  have hΨ_all : ∀ s ≥ 0, Ψ (csRunningMaxDiam x s) ≤ C_top := by
    intro s hs
    obtain ⟨n, -, hs_lt⟩ := ht.exists_mem_Ico_even hs
    have hM_le : csRunningMaxDiam x s ≤ csRunningMaxDiam x (t (2 * (n + 1))) :=
      csRunningMaxDiam_mono hx hs (ht.nonneg _) hs_lt.le
    have h1 : Ψ (csRunningMaxDiam x s) ≤ Ψ (csRunningMaxDiam x (t (2 * (n + 1)))) :=
      hΨ_mono (csRunningMaxDiam_nonneg x s) (csRunningMaxDiam_nonneg x _) hM_le
    have h2 : Ψ (csRunningMaxDiam x (t (2 * (n + 1)))) ≤ E (t (2 * (n + 1))) := by
      dsimp [E]; linarith [ensembleDiam_nonneg v (t (2 * (n + 1)))]
    exact (h1.trans h2).trans (hE_even (n + 1))
  have hΨ_div := tendsto_integral_csSpatialWeight_atTop (K := K) hT hcont hinfint
  obtain ⟨R₀, hR₀⟩ := Filter.tendsto_atTop_atTop.mp hΨ_div (C_top + 1)
  let dStar : ℝ := max 1 R₀
  have hdStar_pos : 0 < dStar := lt_max_of_lt_left zero_lt_one
  have hΨ_dStar : C_top + 1 ≤ Ψ dStar := hR₀ dStar (le_max_right 1 R₀)
  have hM_le_dStar : ∀ s ≥ 0, csRunningMaxDiam x s ≤ dStar := by
    intro s hs
    by_contra hgt
    push Not at hgt
    have hmono : Ψ dStar ≤ Ψ (csRunningMaxDiam x s) :=
      hΨ_mono hdStar_pos.le (csRunningMaxDiam_nonneg x s) hgt.le
    linarith [hΨ_all s hs]
  rw [exhibitsAsymptoticFlocking_iff]
  refine ⟨⟨dStar, hdStar_pos, fun s hs ↦
    (ensembleDiam_le_csRunningMaxDiam hx ⟨hs, le_rfl⟩).trans (hM_le_dStar s hs)⟩, ?_⟩
  let ϕStar : ℝ := csSpatialWeight K T ψ dStar
  have hϕStar_pos : 0 < ϕStar := csSpatialWeight_pos hT hpos hcont hdStar_pos.le
  have hϕStar_le : ∀ s ≥ 0, ϕStar ≤ csPhi K T ψ x s := by
    intro s hs
    rw [← csSpatialWeight_csRunningMaxDiam]
    exact antitoneOn_csSpatialWeight K T hcont (csRunningMaxDiam_nonneg x s) hdStar_pos.le
      (hM_le_dStar s hs)
  let q : ℝ := 1 - T * ϕStar
  have hq_lt_one : q < 1 := by dsimp [q]; linarith [mul_pos hT hϕStar_pos]
  have hTϕ_lt_one : T * ϕStar < 1 := by
    have hI0 := cs_integral_csPhi_subinterval_mem_Ioo hK hpos hcont hx (ht.nonneg 0)
      (by linarith [hT] : t 0 < t 0 + T) (by linarith : t 0 + T - t 0 ≤ T)
    have hle_I0 : T * ϕStar ≤ ∫ s in t 0..(t 0 + T), csPhi K T ψ x s := by
      have hc_int : ∫ _s in t 0..(t 0 + T), ϕStar = T * ϕStar := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring_nf
      rw [← hc_int]
      exact intervalIntegral.integral_mono_on (by linarith [hT])
        continuousOn_const.intervalIntegrable
        (intervalIntegrable_csPhi K T hcont hx (ht.nonneg 0) (by linarith [ht.nonneg 0, hT]))
        fun s hs ↦ hϕStar_le s ((ht.nonneg 0).trans hs.1)
    exact hle_I0.trans_lt hI0.2
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hdV_good_q : ∀ n : ℕ, ensembleDiam v (t (2 * n + 1)) ≤ q * ensembleDiam v (t (2 * n)) := by
    intro n
    let bn : ℝ := t (2 * n) + T
    have hbn_lt : bn < t (2 * n + 1) := by
      dsimp [bn, T, K]
      linarith [htgood n]
    have hy_all := cs_posAlignment_good ht hsol n
    have hy1 := hy_all.mono_Icc (a' := t (2 * n)) (b' := bn) fun s hs ↦
      ⟨hs.1, hs.2.trans hbn_lt.le⟩
    have hy2 := hy_all.mono_Icc (a' := bn) (b' := t (2 * n + 1)) fun s hs ↦
      ⟨(by dsimp [bn]; linarith : t (2 * n) ≤ bn).trans hs.1, hs.2⟩
    have hd1 := cs_posAlignment_diam_contraction_subinterval hN hpos hbdd hcont hx hT
      (ht.nonneg (2 * n)) (by dsimp [bn]; linarith) (by dsimp [bn]; linarith) hy1
    have hd2 : ensembleDiam v (t (2 * n + 1)) ≤ ensembleDiam v bn := by
      simpa using posAlignment_diam_le hN hK.le hy2
        (fun i j u _ ↦ ⟨(hpos _).le, le_influenceSupNorm hbdd _⟩) ⟨hbn_lt.le, le_rfl⟩
    have hint_ge : T * ϕStar ≤ ∫ s in t (2 * n)..bn, csPhi K T ψ x s := by
      have hc_int : ∫ _s in t (2 * n)..bn, ϕStar = T * ϕStar := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp [bn]; ring
      rw [← hc_int]
      exact intervalIntegral.integral_mono_on (by dsimp [bn]; linarith)
        continuousOn_const.intervalIntegrable
        (intervalIntegrable_csPhi K T hcont hx (ht.nonneg (2 * n))
          (by dsimp [bn]; linarith [ht.nonneg (2 * n)]))
        fun s hs ↦ hϕStar_le s ((ht.nonneg (2 * n)).trans hs.1)
    exact hd2.trans (hd1.trans (mul_le_mul_of_nonneg_right (by dsimp [q]; linarith)
      (ensembleDiam_nonneg v _)))
  let D_amp : ℝ := Real.exp (∑' p : ℕ, Real.log (badGrowthFactor K t p)) * ensembleDiam v 0
  have hdV_even_q : ∀ n : ℕ, ensembleDiam v (t (2 * n)) ≤ D_amp * q ^ n := by
    have hind : ∀ n : ℕ,
        ensembleDiam v (t (2 * n)) ≤
          (Real.exp (∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) *
            ensembleDiam v 0) * q ^ n := by
      intro n
      induction n with
      | zero => simp [ht.zero]
      | succ n ih =>
        have hB_pos : 0 < badGrowthFactor K t n := badGrowthFactor_pos hK ht (htn n)
        have hstep : ensembleDiam v (t (2 * (n + 1))) ≤
            (badGrowthFactor K t n * q) * ensembleDiam v (t (2 * n)) := by
          calc ensembleDiam v (t (2 * (n + 1)))
            _ ≤ badGrowthFactor K t n * ensembleDiam v (t (2 * n + 1)) :=
              cs_bad_vel_diam_growth hN hpos hbdd ht (htn n) hsol
            _ ≤ badGrowthFactor K t n * (q * ensembleDiam v (t (2 * n))) :=
              mul_le_mul_of_nonneg_left (hdV_good_q n) hB_pos.le
            _ = (badGrowthFactor K t n * q) * ensembleDiam v (t (2 * n)) := by ring
        calc ensembleDiam v (t (2 * (n + 1)))
          _ ≤ (badGrowthFactor K t n * q) *
                ((Real.exp (∑ p ∈ Finset.range n, Real.log (badGrowthFactor K t p)) *
                  ensembleDiam v 0) * q ^ n) :=
            hstep.trans (mul_le_mul_of_nonneg_left ih (mul_pos hB_pos hq_pos).le)
          _ = (Real.exp (∑ p ∈ Finset.range (n + 1), Real.log (badGrowthFactor K t p)) *
                ensembleDiam v 0) * q ^ (n + 1) := by
            rw [pow_succ, ← Real.exp_log hB_pos, Finset.sum_range_succ, add_comm, Real.exp_add]
            ring
    intro n
    refine (hind n).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le n))
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (ensembleDiam_nonneg v 0)
    exact hsum1.sum_le_tsum (Finset.range n) fun p _ ↦
      Real.log_nonneg (one_lt_badGrowthFactor hK ht (htn p)).le
  have hqn_zero : Filter.Tendsto (fun n : ℕ ↦ D_amp * q ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt_one).const_mul D_amp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hqn_zero) ε hε
  refine ⟨t (2 * N₀), fun s hs ↦ ?_⟩
  have hs_nn : 0 ≤ s := (ht.nonneg (2 * N₀)).trans hs
  obtain ⟨n, htn_le, hs_lt⟩ := ht.exists_mem_Ico_even hs_nn
  have hN₀_le : N₀ ≤ n := by
    have hlt : 2 * N₀ < 2 * (n + 1) := ht.strictMono.lt_iff_lt.mp (hs.trans_lt hs_lt)
    omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ensembleDiam_nonneg v s)]
  rcases le_or_gt s (t (2 * n + 1)) with hs_good | hs_bad
  · have hd_le : ensembleDiam v s ≤ ensembleDiam v (t (2 * n)) :=
      (ensembleDiam_le_iff (ensembleDiam_nonneg v _)).mpr fun i j ↦
        cs_good_vel_norm_sub_le_diam hN hpos hbdd ht hsol n ⟨htn_le, hs_good⟩ ⟨htn_le, hs_good⟩ i j
    have hlt_ε : D_amp * q ^ n < ε := by
      have hd := hN₀ n hN₀_le
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    exact (hd_le.trans (hdV_even_q n)).trans_lt hlt_ε
  · have hd_le : ensembleDiam v s ≤ ensembleDiam v (t (2 * (n + 1))) :=
      (ensembleDiam_le_iff (ensembleDiam_nonneg v _)).mpr fun i j ↦
        cs_bad_vel_norm_sub_le_diam hN hpos hbdd ht hsol n
          ⟨hs_bad.le, hs_lt.le⟩ ⟨hs_bad.le, hs_lt.le⟩ i j
    have hlt_ε : D_amp * q ^ (n + 1) < ε := by
      have hd := hN₀ (n + 1) (Nat.le_succ_of_le hN₀_le)
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    exact (hd_le.trans (hdV_even_q (n + 1))).trans_lt hlt_ε

end FlockingTheorem

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private noncomputable def nvSwitchingSeq (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, if k % 2 = 0 then (2 : ℝ) else (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (k / 2)

private lemma nvSwitchingSeq_zero : nvSwitchingSeq 0 = 0 := by
  simp [nvSwitchingSeq]

private lemma nvSwitchingSeq_succ_sub (k : ℕ) :
    nvSwitchingSeq (k + 1) - nvSwitchingSeq k =
      if k % 2 = 0 then (2 : ℝ) else (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (k / 2) := by
  simp [nvSwitchingSeq, Finset.sum_range_succ]

private lemma nvSwitchingSeq_good_sub (n : ℕ) :
    nvSwitchingSeq (2 * n + 1) - nvSwitchingSeq (2 * n) = 2 := by
  simpa using nvSwitchingSeq_succ_sub (2 * n)

private lemma nvSwitchingSeq_bad_sub (n : ℕ) :
    nvSwitchingSeq (2 * n + 2) - nvSwitchingSeq (2 * n + 1) = (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ n := by
  have h := nvSwitchingSeq_succ_sub (2 * n + 1)
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simpa [hmod, hdiv] using h

private lemma isSwitchingSeq_nvSwitchingSeq : IsSwitchingSeq nvSwitchingSeq := by
  have hmono : StrictMono nvSwitchingSeq :=
    strictMono_nat_of_lt_succ fun k ↦ by
      have h := nvSwitchingSeq_succ_sub k
      have hb : 0 < (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ (k / 2) := by positivity
      split_ifs at h <;> linarith
  rw [isSwitchingSeq_iff]
  refine ⟨nvSwitchingSeq_zero, hmono, ?_⟩
  have heven : ∀ m : ℕ, (m : ℝ) * 2 ≤ nvSwitchingSeq (2 * m) := by
    intro m
    induction m with
    | zero => simp [nvSwitchingSeq_zero]
    | succ m ih =>
      have h1 := nvSwitchingSeq_good_sub m
      have h2 := nvSwitchingSeq_bad_sub m
      have hb : 0 < (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
      have hcast : ((m + 1 : ℕ) : ℝ) * 2 = (m : ℝ) * 2 + 2 := by push_cast; ring
      have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hcast, hidx]
      linarith
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (B / 2))
  refine ⟨2 * M, fun n hn ↦ ?_⟩
  have hBM : B ≤ (M : ℝ) * 2 := by
    have : B / 2 < (M : ℝ) := (le_max_right 0 (B / 2)).trans_lt hM
    linarith
  exact hBM.trans ((heven M).trans (hmono.monotone hn))

private lemma nv_switchingWeight_ae_eq_pow {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    ∀ᵐ u ∂volume, u ∈ Set.uIoc a b → switchingWeight t u = (-1 : ℝ) ^ n := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ b := by simp [ae_iff]
  filter_upwards [hne] with u hub hu
  rw [Set.uIoc_of_le hab] at hu
  have hu_Ioo : u ∈ Set.Ioo (t n) (t (n + 1)) :=
    ⟨ha.trans_lt hu.1, (hu.2.lt_of_ne hub).trans_le hb⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow]
    exact switchingWeight_of_mem_good ht hu_Ioo
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    exact switchingWeight_of_mem_bad ⟨hu_Ioo.1.le, hu_Ioo.2.le⟩

private lemma nv_intervalIntegrable_switchingWeight_sub {t : ℕ → ℝ} (ht : IsSwitchingSeq t)
    {n : ℕ} {a b : ℝ} (ha : t n ≤ a) (hab : a ≤ b) (hb : b ≤ t (n + 1)) :
    IntervalIntegrable (switchingWeight t) volume a b := by
  refine (intervalIntegrable_const (c := (-1 : ℝ) ^ n)).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [nv_switchingWeight_ae_eq_pow ht ha hab hb] with u hu hmem
  exact (hu hmem).symm

private lemma nv_intervalIntegrable_switchingWeight_zero_step {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    ∀ n : ℕ, IntervalIntegrable (switchingWeight t) volume 0 (t n)
  | 0 => by simp [ht.zero]
  | n + 1 =>
    (nv_intervalIntegrable_switchingWeight_zero_step ht n).trans
      (nv_intervalIntegrable_switchingWeight_sub ht le_rfl
        (ht.strictMono (Nat.lt_succ_self n)).le le_rfl)

private noncomputable def nvSwPrimitive (t : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, switchingWeight t u

private lemma nvSwPrimitive_piece {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (t n) (t (n + 1))) :
    nvSwPrimitive t s = nvSwPrimitive t (t n) + (s - t n) * (-1 : ℝ) ^ n := by
  have h1 := nv_intervalIntegrable_switchingWeight_zero_step ht n
  have h2 := nv_intervalIntegrable_switchingWeight_sub ht le_rfl hs.1 hs.2
  dsimp [nvSwPrimitive]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_congr_ae (nv_switchingWeight_ae_eq_pow ht le_rfl hs.1 hs.2),
    intervalIntegral.integral_const, smul_eq_mul]

private lemma nvSwPrimitive_continuousOn {t : ℕ → ℝ} (ht : IsSwitchingSeq t) :
    ContinuousOn (nvSwPrimitive t) (Set.Ici 0) := by
  have hgrid : ∀ m : ℕ, ContinuousOn (nvSwPrimitive t) (Set.Icc 0 (t m)) := by
    intro m
    induction m with
    | zero =>
      rw [ht.zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have hseg : ContinuousOn (nvSwPrimitive t) (Set.Icc (t m) (t (m + 1))) :=
        (continuousOn_const.add
          ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)).congr
          fun s hs ↦ nvSwPrimitive_piece ht m hs
      have hunion : Set.Icc 0 (t (m + 1)) = Set.Icc 0 (t m) ∪ Set.Icc (t m) (t (m + 1)) :=
        (Set.Icc_union_Icc_eq_Icc (ht.nonneg m)
          (ht.strictMono (Nat.lt_succ_self m)).le).symm
      rw [hunion]
      exact ih.union_of_isClosed hseg isClosed_Icc isClosed_Icc
  intro s hs
  obtain ⟨n, -, hs_lt⟩ := ht.exists_mem_Ico_step hs
  exact (hgrid (n + 1)).continuousWithinAt ⟨hs, hs_lt.le⟩ |>.mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hs_lt)))

private lemma nvSwPrimitive_hasDerivAt {t : ℕ → ℝ} (ht : IsSwitchingSeq t) (n : ℕ) {s : ℝ}
    (hs : s ∈ Set.Ioo (t n) (t (n + 1))) :
    HasDerivAt (nvSwPrimitive t) (switchingWeight t s) s := by
  have hsw : switchingWeight t s = (-1 : ℝ) ^ n := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [pow_mul, neg_one_sq, one_pow]
      exact switchingWeight_of_mem_good ht hs
    · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      exact switchingWeight_of_mem_bad ⟨hs.1.le, hs.2.le⟩
  have haff : HasDerivAt
      (fun r ↦ nvSwPrimitive t (t n) + (r - t n) * (-1 : ℝ) ^ n) ((-1 : ℝ) ^ n) s := by
    simpa using (((hasDerivAt_id s).sub_const (t n)).mul_const ((-1 : ℝ) ^ n)).const_add
      (nvSwPrimitive t (t n))
  rw [hsw]
  exact haff.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
    fun r hr ↦ nvSwPrimitive_piece ht n ⟨hr.1.le, hr.2.le⟩)

/-- **Intended-domain non-vacuity of `cs_asymptotic_flocking`**: there exist a non-constant
decaying radial kernel `ψ : ℝ → ℝ` (`AntitoneOn ψ (Set.Ici 0)`, `ψ r → 0` as `r → +∞`) with
diverging running-minimum integral `∫ r in 0..R, sInf (ψ '' Set.Icc 0 r) → +∞`, an admissible
switching sequence `t`, and a non-degenerate 3-agent planar (`N = 3, d = 2`) Cucker--Smale
trajectory `(x, v)` with `0 < ensembleDiam x 0` and `0 < ensembleDiam v 0` that jointly satisfy
all hypotheses of `cs_asymptotic_flocking` and exhibit asymptotic flocking. -/
theorem cs_asymptotic_flocking_nonvacuous :
    ∃ (ψ : ℝ → ℝ) (t : ℕ → ℝ) (x₀ v₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
      (x v : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ r, 0 < ψ r) ∧
      Bornology.IsBounded (Set.range ψ) ∧
      Continuous ψ ∧
      AntitoneOn ψ (Set.Ici 0) ∧
      Filter.Tendsto ψ Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
        Filter.atTop Filter.atTop ∧
      IsSwitchingSeq t ∧
      (∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ) ∧
      (∀ n : ℕ, 1 / influenceSupNorm ψ < t (2 * n + 1) - t (2 * n)) ∧
      Summable (fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p)) ∧
      IsCSSolution t ψ x₀ v₀ x v ∧
      0 < ensembleDiam x 0 ∧
      0 < ensembleDiam v 0 ∧
      ExhibitsAsymptoticFlocking x v := by
  let ψ : ℝ → ℝ := fun r ↦ (max 1 |r|)⁻¹
  have hmax_ge : ∀ r : ℝ, 1 ≤ max 1 |r| := fun r ↦ le_max_left 1 |r|
  have hmax_pos : ∀ r : ℝ, 0 < max 1 |r| := fun r ↦ zero_lt_one.trans_le (hmax_ge r)
  have hpos : ∀ r : ℝ, 0 < ψ r := fun r ↦ inv_pos.mpr (hmax_pos r)
  have hψ_le_one : ∀ r : ℝ, ψ r ≤ 1 := fun r ↦ inv_le_one_of_one_le₀ (hmax_ge r)
  have hbdd : Bornology.IsBounded (Set.range ψ) := by
    refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
    rintro _ ⟨r, rfl⟩
    exact ⟨(hpos r).le, hψ_le_one r⟩
  have hcont : Continuous ψ :=
    (continuous_const.max continuous_abs).inv₀ fun r ↦ (hmax_pos r).ne'
  have hanti : AntitoneOn ψ (Set.Ici 0) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    dsimp [ψ]
    rw [abs_of_nonneg hr₁, abs_of_nonneg hr₂]
    exact inv_anti₀ (zero_lt_one.trans_le (le_max_left 1 r₁)) (max_le_max_left 1 hr₁₂)
  have htend0 : Filter.Tendsto ψ Filter.atTop (nhds 0) := by
    refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    dsimp [ψ]
    rw [abs_of_nonneg (zero_le_one.trans hr), max_eq_right hr]
  have hsInf_eq : ∀ r ≥ (0 : ℝ), sInf (ψ '' Set.Icc 0 r) = ψ r := by
    intro r hr
    refine le_antisymm (csInf_le (isCompact_Icc.image hcont).bddBelow ⟨r, ⟨hr, le_rfl⟩, rfl⟩) ?_
    refine le_csInf ⟨ψ 0, 0, ⟨le_rfl, hr⟩, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hanti hu.1 hr hu.2
  have hinfint : Filter.Tendsto (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Real.tendsto_log_atTop
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    have hsplit : (∫ r in (0 : ℝ)..1, sInf (ψ '' Set.Icc 0 r)) +
        ∫ r in (1 : ℝ)..R, sInf (ψ '' Set.Icc 0 r) =
        ∫ r in (0 : ℝ)..R, sInf (ψ '' Set.Icc 0 r) :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (intervalIntegrable_sInf_Icc hcont le_rfl zero_le_one)
        (intervalIntegrable_sInf_Icc hcont zero_le_one (zero_le_one.trans hR))
    have hnn01 : 0 ≤ ∫ r in (0 : ℝ)..1, sInf (ψ '' Set.Icc 0 r) :=
      intervalIntegral.integral_nonneg zero_le_one
        fun r hr ↦ (sInf_Icc_pos hpos hcont hr.1).le
    have hcongr : EqOn (fun r ↦ sInf (ψ '' Set.Icc 0 r)) (fun r ↦ r⁻¹) (Set.uIcc 1 R) := by
      rw [Set.uIcc_of_le hR]
      intro r hr
      dsimp only
      rw [hsInf_eq r (zero_le_one.trans hr.1)]
      dsimp [ψ]
      rw [abs_of_nonneg (zero_le_one.trans hr.1), max_eq_right hr.1]
    have hlog : ∫ r in (1 : ℝ)..R, r⁻¹ = Real.log R := by
      have hd : ∀ r ∈ Set.uIcc 1 R, HasDerivAt Real.log (r⁻¹) r := by
        rw [Set.uIcc_of_le hR]
        exact fun r hr ↦ Real.hasDerivAt_log (zero_lt_one.trans_le hr.1).ne'
      have hint_inv : IntervalIntegrable (fun r : ℝ ↦ r⁻¹) volume 1 R := by
        refine (continuousOn_inv₀.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hR]
        exact fun r hr h0 ↦ (zero_lt_one.trans_le hr.1).ne' h0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_inv, Real.log_one, sub_zero]
    rw [← hsplit, intervalIntegral.integral_congr hcongr, hlog]
    linarith
  have hK : influenceSupNorm ψ = 1 := by
    have hψ0 : ψ 0 = 1 := by simp [ψ]
    refine le_antisymm ?_ ?_
    · rw [influenceSupNorm_def]
      refine csSup_le ⟨|ψ 0|, 0, rfl⟩ ?_
      rintro _ ⟨r, rfl⟩
      dsimp only
      rw [abs_of_pos (hpos r)]
      exact hψ_le_one r
    · have h := abs_le_influenceSupNorm hbdd 0
      rwa [hψ0, abs_one] at h
  let t : ℕ → ℝ := nvSwitchingSeq
  have ht : IsSwitchingSeq t := isSwitchingSeq_nvSwitchingSeq
  have hb_sum : Summable (fun m : ℕ ↦ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m) :=
    summable_geometric_two.mul_left (1 / 10)
  have htn : ∀ n : ℕ, t (2 * n + 2) - t (2 * n + 1) < Real.log 2 / influenceSupNorm ψ := by
    intro n
    rw [hK, div_one, nvSwitchingSeq_bad_sub]
    have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [Real.log_two_gt_d9]
  have htgood : ∀ n : ℕ, 1 / influenceSupNorm ψ < t (2 * n + 1) - t (2 * n) := by
    intro n
    rw [hK, div_one, nvSwitchingSeq_good_sub]
    norm_num
  have hsum1 : Summable fun p : ℕ ↦ Real.log (badGrowthFactor (influenceSupNorm ψ) t p) := by
    rw [hK]
    refine summable_log_badGrowthFactor_of_summable_bad zero_lt_one ht ?_
    simpa [t, nvSwitchingSeq_bad_sub] using hb_sum
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let u : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![(1 / 8 : ℝ) • e0, (1 / 8 : ℝ) • e1, (-1 / 8 : ℝ) • e0 + (-1 / 8 : ℝ) • e1]
  have hu_sum : ∑ j : Fin 3, u j = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [u]
    ext c
    fin_cases c <;> simp [e0, e1] <;> ring
  have hu_norm : ∀ i : Fin 3, ‖u i‖ ≤ 1 / 4 := by
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have he1 : ‖e1‖ = 1 := by simp [e1]
    intro i
    fin_cases i
    · dsimp [u]; rw [norm_smul, he0]; norm_num
    · dsimp [u]; rw [norm_smul, he1]; norm_num
    · dsimp [u]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, he0, he1]
      norm_num
  have hu_diff_le : ∀ i j : Fin 3, ‖u i - u j‖ ≤ 1 / 2 := fun i j ↦ by
    linarith [norm_sub_le (u i) (u j), hu_norm i, hu_norm j]
  have hu01_pos : 0 < ‖u 0 - u 1‖ := by
    rw [norm_pos_iff]
    intro h0
    have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [u, e0, e1] at hc0
  let S : ℝ → ℝ := fun s ↦ nvSwPrimitive t (max 0 s)
  have hS_cont : Continuous S :=
    (nvSwPrimitive_continuousOn ht).comp_continuous (continuous_const.max continuous_id)
      fun s ↦ le_max_left 0 s
  let w : ℝ → ℝ := fun s ↦ (1 / 10 : ℝ) * Real.exp (-(3 / 2 : ℝ) * S s)
  have hw_cont : Continuous w := by fun_prop
  have hw_pos : ∀ s : ℝ, 0 < w s := fun s ↦ mul_pos (by norm_num) (Real.exp_pos _)
  let q : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, w τ
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (w s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 s)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hw_cont.continuousAt
  have hq_cont : Continuous q :=
    continuous_iff_continuousAt.mpr fun s ↦ (hq_deriv s).continuousAt
  have hq_nn : ∀ s ≥ 0, 0 ≤ q s := fun s hs ↦
    intervalIntegral.integral_nonneg hs fun τ _ ↦ (hw_pos τ).le
  have hprim_even : ∀ k : ℕ, (k : ℝ) ≤ nvSwPrimitive t (t (2 * k)) := by
    intro k
    induction k with
    | zero => simp [nvSwPrimitive, ht.zero]
    | succ k ih =>
      have hg := nvSwPrimitive_piece ht (2 * k) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
      have hb := nvSwPrimitive_piece ht (2 * k + 1) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
      have hpow_even : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      have hpow_odd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      rw [hpow_even, nvSwitchingSeq_good_sub] at hg
      rw [hpow_odd, nvSwitchingSeq_bad_sub] at hb
      have hb_le : (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
        have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have hidx : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [hidx]
      push_cast
      linarith
  have hw_cycle : ∀ k : ℕ, ∀ τ ∈ Set.Icc (t (2 * k)) (t (2 * k + 2)),
      w τ ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k := by
    intro k τ hτ
    have hτ_nn : 0 ≤ τ := (ht.nonneg (2 * k)).trans hτ.1
    have hprim_ge : (k : ℝ) ≤ nvSwPrimitive t τ := by
      rcases le_or_gt τ (t (2 * k + 1)) with hτ1 | hτ1
      · have hg := nvSwPrimitive_piece ht (2 * k) ⟨hτ.1, hτ1⟩
        have hpow_even : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
        rw [hpow_even] at hg
        linarith [hprim_even k, hτ.1]
      · have hg := nvSwPrimitive_piece ht (2 * k) ⟨(ht.strictMono (by omega)).le, le_rfl⟩
        have hb := nvSwPrimitive_piece ht (2 * k + 1) ⟨hτ1.le, hτ.2⟩
        have hpow_even : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
        have hpow_odd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        rw [hpow_even, nvSwitchingSeq_good_sub] at hg
        rw [hpow_odd] at hb
        have hbad_len := nvSwitchingSeq_bad_sub k
        have hb_le : (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        linarith [hprim_even k, hτ.2]
    have hexp_base : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
      have h52 : (5 / 2 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 2) h52
      linarith
    have hexp_le : Real.exp (-(3 / 2 : ℝ) * S τ) ≤ (1 / 2 : ℝ) ^ k := by
      dsimp [S]
      rw [max_eq_right hτ_nn]
      calc Real.exp (-(3 / 2 : ℝ) * nvSwPrimitive t τ)
        _ ≤ Real.exp (-(3 / 2 : ℝ) * (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-(3 / 2 : ℝ))) ^ k := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_nonneg _) hexp_base k
    exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  have hq_le_one : ∀ s ≥ 0, q s ≤ 1 := by
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hq_even : ∀ m : ℕ,
        q (t (2 * m)) ≤ (3 / 10 : ℝ) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k := by
      intro m
      induction m with
      | zero => simp [q, ht.zero]
      | succ m ih =>
        have hsplit : q (t (2 * m)) + ∫ τ in t (2 * m)..t (2 * m + 2), w τ =
            q (t (2 * (m + 1))) := by
          have hidx : 2 * (m + 1) = 2 * m + 2 := by omega
          rw [hidx]
          exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hw_cont.intervalIntegrable 0 _) (hw_cont.intervalIntegrable _ _)
        have hlen_le : t (2 * m + 2) - t (2 * m) ≤ 3 := by
          have h1 := nvSwitchingSeq_good_sub m
          have h2 := nvSwitchingSeq_bad_sub m
          have hpow : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith
        have hstep : ∫ τ in t (2 * m)..t (2 * m + 2), w τ ≤ (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ m := by
          have hc_int : ∫ _τ in t (2 * m)..t (2 * m + 2), ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m) =
              (t (2 * m + 2) - t (2 * m)) * ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          refine (intervalIntegral.integral_mono_on (ht.strictMono (by omega)).le
            (hw_cont.intervalIntegrable _ _) continuousOn_const.intervalIntegrable
            (hw_cycle m)).trans ?_
          rw [hc_int]
          have hpos_m : 0 ≤ (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
          calc (t (2 * m + 2) - t (2 * m)) * ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m)
            _ ≤ 3 * ((1 / 10 : ℝ) * (1 / 2 : ℝ) ^ m) := mul_le_mul_of_nonneg_right hlen_le hpos_m
            _ = (3 / 10 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
        rw [Finset.sum_range_succ, mul_add (3 / 10 : ℝ), ← hsplit]
        linarith
    intro s hs
    obtain ⟨m, -, hs_lt⟩ := ht.exists_mem_Ico_even hs
    have hrest : 0 ≤ ∫ τ in s..t (2 * (m + 1)), w τ :=
      intervalIntegral.integral_nonneg hs_lt.le fun τ _ ↦ (hw_pos τ).le
    have hsplit : q s + ∫ τ in s..t (2 * (m + 1)), w τ = q (t (2 * (m + 1))) :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hw_cont.intervalIntegrable 0 s) (hw_cont.intervalIntegrable s _)
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
    have hbound := hq_even (m + 1)
    rw [hgeom (m + 1)] at hbound
    linarith
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := u
  let v₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦ (1 / 10 : ℝ) • u i
  let x : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i s ↦ (1 + q s) • u i
  let v : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i s ↦ w s • u i
  have hx_dist_le_one : ∀ s ≥ 0, ∀ i j : Fin 3, ‖x i s - x j s‖ ≤ 1 := by
    intro s hs i j
    have hsub : x i s - x j s = (1 + q s) • (u i - u j) := (smul_sub (1 + q s) (u i) (u j)).symm
    have h1q_nn : 0 ≤ 1 + q s := by linarith [hq_nn s hs]
    have h1q_le : 1 + q s ≤ 2 := by linarith [hq_le_one s hs]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1q_nn]
    nlinarith [hu_diff_le i j, norm_nonneg (u i - u j)]
  have hsol : IsCSSolution t ψ x₀ v₀ x v := by
    rw [isCSSolution_iff]
    have hq0 : q 0 = 0 := by simp [q]
    have hw0 : w 0 = 1 / 10 := by simp [w, S, nvSwPrimitive]
    intro i
    refine ⟨((continuous_const.add hq_cont).continuousOn).smul continuousOn_const,
      hw_cont.continuousOn.smul continuousOn_const,
      by simp [x, x₀, hq0], by simp [v, v₀, hw0], ?_, ?_⟩
    · intro s _
      simpa [x, v] using ((hq_deriv s).const_add 1).smul_const (u i)
    · intro n s hs
      have hs_pos : 0 < s := (ht.nonneg n).trans_lt hs.1
      have hS_loc : S =ᶠ[𝓝 s] nvSwPrimitive t := by
        filter_upwards [Ioi_mem_nhds hs_pos] with r hr
        simp [S, max_eq_right hr.le]
      have hS_deriv : HasDerivAt S (switchingWeight t s) s :=
        (nvSwPrimitive_hasDerivAt ht n hs).congr_of_eventuallyEq hS_loc
      have hw_deriv : HasDerivAt w (-(3 / 2 : ℝ) * switchingWeight t s * w s) s := by
        convert (((hS_deriv.const_mul (-(3 / 2 : ℝ))).exp).const_mul (1 / 10 : ℝ)) using 1
        dsimp [w]
        ring
      refine (hw_deriv.smul_const (u i)).congr_deriv ?_
      have hψ1 : ∀ j : Fin 3, ψ ‖x i s - x j s‖ = 1 := by
        intro j
        dsimp [ψ]
        rw [abs_of_nonneg (norm_nonneg _), max_eq_left (hx_dist_le_one s hs_pos.le i j), inv_one]
      have hsum_erase : ∑ j ∈ Finset.univ.erase i, (u j - u i) = (-3 : ℝ) • u i := by
        rw [Finset.sum_sub_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ i), hu_sum, zero_sub,
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
        ext c
        simp
        ring
      rw [csVelRHS_apply]
      have hcongr : ∑ j ∈ Finset.univ.erase i,
          (switchingWeight t s * distRate ψ x i j s) • (v j s - v i s) =
          (switchingWeight t s * (1 / 2 : ℝ) * w s) • ∑ j ∈ Finset.univ.erase i, (u j - u i) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [distRate_apply, hψ1 j]
        dsimp [v]
        rw [← smul_sub, smul_smul]
        congr 1
        norm_num
      rw [hcongr, hsum_erase, smul_smul]
      congr 1
      ring
  have hdx0 : 0 < ensembleDiam x 0 := by
    have hq0 : q 0 = 0 := by simp [q]
    have hx01 : x 0 0 - x 1 0 = u 0 - u 1 := by simp [x, hq0]
    exact (hx01 ▸ hu01_pos).trans_le (norm_sub_le_ensembleDiam x 0 1 0)
  have hdv0 : 0 < ensembleDiam v 0 := by
    have hw0 : w 0 = 1 / 10 := by simp [w, S, nvSwPrimitive]
    have hv01 : ‖v 0 0 - v 1 0‖ = (1 / 10 : ℝ) * ‖u 0 - u 1‖ := by
      have hsub : v 0 0 - v 1 0 = (1 / 10 : ℝ) • (u 0 - u 1) := by
        dsimp [v]; rw [hw0, ← smul_sub]
      rw [hsub, norm_smul]
      norm_num
    exact (mul_pos (by norm_num) hu01_pos).trans_le
      ((hv01.symm).trans_le (norm_sub_le_ensembleDiam v 0 1 0))
  exact ⟨ψ, t, x₀, v₀, x, v, hpos, hbdd, hcont, hanti, htend0, hinfint, ht, htn, htgood, hsum1,
    hsol, hdx0, hdv0,
    cs_asymptotic_flocking (by decide) hpos hbdd hcont hinfint ht htn htgood hsum1 hsol⟩

end NonVacuity

end Papers.arxiv_2311_13238
