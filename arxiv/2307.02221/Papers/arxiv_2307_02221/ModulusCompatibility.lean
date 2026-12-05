module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria del Pilar Romero de la Rosa, "On
   set-convergence statistically modulated", arXiv:2307.02221, https://arxiv.org/abs/2307.02221.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.ModulusDensity
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Compatible Modulus Functions and Modulated Scalar Summability

This module formalizes compatible modulus functions (`modulusPhi`, `IsCompatibleModulus`), all
concrete compatible and non-compatible modulus benchmarks from Section 2 of Romero de la Rosa
(`arXiv:2307.02221`), and the scalar $f$-statistical convergence (`IsModulusStatConv`), strong
Cesàro and $f$-strong Cesàro summability (`IsStrongCesaroConv`, `IsModulusCesaroConv`), and uniform
integrability (`IsUniformlyIntegrable`) results under standard Lean axioms underlying the Wijsman
set-convergence theorems of Section 2.

## Main declarations

* `modulusPhi`, `isBoundedUnder_modulusRatio`, `isCoboundedUnder_modulusRatio`, `modulusPhi_zero`,
  `modulusPhi_nonneg`, `modulusPhi_mono`, `IsCompatibleModulus`, `isCompatibleModulus_iff_nhdsGT`,
  `IsCompatibleModulus.isUnboundedModulus`,
  `exists_pos_forall_pos_lt_modulusPhi_of_not_isCompatibleModulus`,
  `exists_ge_mul_le_of_not_isCompatibleModulus`: asymptotic modulus-ratio profile
  $\varphi(\varepsilon) = \limsup_{n \to \infty} f(n\varepsilon)/f(n)$, boundedness guards,
  compatible modulus functions, automatic unboundedness, and uniform lower bounds when
  compatibility fails.
* `isCompatibleModulus_id`, `rpowAddModulus`, `isCompatibleModulus_rpowAddModulus`,
  `rpowAddLogModulus`, `tendsto_rpowAddLogModulus_one_ratio`,
  `isCompatibleModulus_rpowAddLogModulus`, `addBoundedFracModulus`,
  `isCompatibleModulus_addBoundedFracModulus`, `tendsto_logOneAddModulus_ratio`,
  `modulusPhi_logOneAddModulus_eq_one`, `not_isCompatibleModulus_logOneAddModulus`,
  `genLambertModulus`, `lambertWModulus`, `genLambertModulus_rpow_mul_exp`,
  `isUnboundedModulus_genLambertModulus`, `not_isCompatibleModulus_genLambertModulus`,
  `isUnboundedModulus_lambertWModulus`, `not_isCompatibleModulus_lambertWModulus`: concrete
  compatible and non-compatible modulus benchmarks including generalized Lambert $W$ moduli
  inverting $y \mapsto y^p e^y$ ($p \ge 1$).
* `IsModulusStatConv`, `IsStrongCesaroConv`, `IsModulusCesaroConv`,
  `IsModulusStatConv.isStatisticallyConvergentTo`,
  `IsCompatibleModulus.isModulusStatConv_iff_isStatisticallyConvergentTo`,
  `IsModulusCesaroConv.isStrongCesaroConv`,
  `IsCompatibleModulus.isModulusCesaroConv_iff_isStrongCesaroConv`,
  `IsStrongCesaroConv.isStatisticallyConvergentTo`, `IsModulusCesaroConv.isModulusStatConv`: scalar
  $f$-statistical and $f$-strong Cesàro convergence and their Maddox and
  León-Saavedra–Listán-García–Pérez Fernández–Romero de la Rosa equivalences.
* `IsUniformlyIntegrable`, `isUniformlyIntegrable_iff_forall_pos`,
  `IsUniformlyIntegrable.of_bounded`, `IsUniformlyIntegrable.sub_const`,
  `not_isUniformlyIntegrable_natCast`, `IsStrongCesaroConv.isUniformlyIntegrable`,
  `IsModulusCesaroConv.isUniformlyIntegrable`,
  `isStrongCesaroConv_of_isStatisticallyConvergentTo_of_isUniformlyIntegrable`,
  `IsCompatibleModulus.isModulusCesaroConv_of_isModulusStatConv_of_isUniformlyIntegrable`:
  uniform integrability of sequences in seminormed groups, shift invariance, and the Khan–Orhan /
  León-Saavedra–Listán-García–Pérez Fernández–Romero de la Rosa characterizations of strong and
  $f$-strong Cesàro convergence (all inside `namespace Papers.arxiv_2307_02221`).

## Source correspondence

Corresponds to Section 1 and Section 2 of Romero de la Rosa (`arXiv:2307.02221`):
* Scalar modulated statistical and strong Cesàro definitions (`main.tex` lines 122–149, 206–212,
  258–284): `IsModulusStatConv`, `IsStrongCesaroConv`, `IsModulusCesaroConv`, and scalar bridges
  connecting $f$-modulated and classical statistical and strong Cesàro convergence.
* Compatible modulus definition (`\label{compatible}`, `main.tex` lines 173–176) and lower-bound
  extraction (`main.tex` lines 219–222): `modulusPhi`, `IsCompatibleModulus`,
  `exists_pos_forall_pos_lt_modulusPhi_of_not_isCompatibleModulus`,
  `exists_ge_mul_le_of_not_isCompatibleModulus`.
* Concrete modulus examples (`main.tex` lines 178–191): `isCompatibleModulus_id`,
  `rpowAddModulus`, `rpowAddLogModulus`, `tendsto_rpowAddLogModulus_one_ratio`,
  `addBoundedFracModulus`, `tendsto_logOneAddModulus_ratio`,
  `not_isCompatibleModulus_logOneAddModulus`, `genLambertModulus`, `lambertWModulus`,
  `isUnboundedModulus_genLambertModulus`, `not_isCompatibleModulus_genLambertModulus`.
* Uniform integrability (`main.tex` lines 317–342): `IsUniformlyIntegrable`,
  `IsUniformlyIntegrable.sub_const`, `IsModulusCesaroConv.isUniformlyIntegrable`,
  `isStrongCesaroConv_of_isStatisticallyConvergentTo_of_isUniformlyIntegrable`,
  `IsCompatibleModulus.isModulusCesaroConv_of_isModulusStatConv_of_isUniformlyIntegrable`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open PaperLib
open scoped NNReal Topology ENNReal

namespace Papers.arxiv_2307_02221

/-! ### Compatible modulus functions and asymptotic ratio profile -/

section Compatibility

/-- The asymptotic upper modulus-ratio profile
$\varphi_f(\varepsilon) = \limsup_{n \to \infty} f(n\varepsilon) / f(n)$ of `f : ℝ≥0 → ℝ≥0` at
scale `ε : ℝ≥0`. -/
noncomputable def modulusPhi (f : ℝ≥0 → ℝ≥0) (ε : ℝ≥0) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (f ((n : ℝ≥0) * ε) : ℝ) / (f n : ℝ)) Filter.atTop

/-- Definitional unfolding of `modulusPhi`. -/
lemma modulusPhi_def (f : ℝ≥0 → ℝ≥0) (ε : ℝ≥0) :
    modulusPhi f ε =
      Filter.limsup (fun n : ℕ ↦ (f ((n : ℝ≥0) * ε) : ℝ) / (f n : ℝ)) Filter.atTop := rfl

private lemma modulusRatio_nonneg (f : ℝ≥0 → ℝ≥0) (ε : ℝ≥0) (n : ℕ) :
    0 ≤ (f ((n : ℝ≥0) * ε) : ℝ) / (f n : ℝ) := by positivity

private lemma modulusRatio_le_nat_of_le {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {ε : ℝ≥0} {m : ℕ} (hm : ε ≤ m) (n : ℕ) :
    (f ((n : ℝ≥0) * ε) : ℝ) / (f n : ℝ) ≤ m := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hf.map_zero]
  · have hfn_pos : 0 < (f n : ℝ) :=
      hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hmul : (n : ℝ≥0) * ε ≤ (m : ℝ≥0) * (n : ℝ≥0) := by
      rw [mul_comm (m : ℝ≥0)]
      exact mul_le_mul_of_nonneg_left hm zero_le
    have hle : f ((n : ℝ≥0) * ε) ≤ (m : ℝ≥0) * f n :=
      (hf.mono hmul).trans (hf.natCast_mul_le m n)
    exact (div_le_iff₀ hfn_pos).mpr (by exact_mod_cast hle)

/-- Explicit upper-boundedness guard for `Filter.limsup` in `modulusPhi` on `ℝ` for any modulus
function `f`. -/
theorem isBoundedUnder_modulusRatio {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) (ε : ℝ≥0) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (f ((n : ℝ≥0) * ε) : ℝ) / (f n : ℝ)) := by
  refine Filter.isBoundedUnder_of ⟨(⌈(ε : ℝ)⌉₊ + 1 : ℕ), fun n ↦ ?_⟩
  refine modulusRatio_le_nat_of_le hf ?_ n
  rw [← NNReal.coe_le_coe]; push_cast; linarith [Nat.le_ceil (ε : ℝ)]

/-- Explicit coboundedness guard for `Filter.limsup` in `modulusPhi` on `ℝ`. -/
theorem isCoboundedUnder_modulusRatio (f : ℝ≥0 → ℝ≥0) (ε : ℝ≥0) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ (f ((n : ℝ≥0) * ε) : ℝ) / (f n : ℝ)) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (modulusRatio_nonneg f ε)

/-- If `f 0 = 0`, the modulus-ratio profile `modulusPhi f` vanishes at `ε = 0`. -/
theorem modulusPhi_zero_of_map_zero {f : ℝ≥0 → ℝ≥0} (hf0 : f 0 = 0) :
    modulusPhi f 0 = 0 := by simp [modulusPhi_def, hf0]

/-- For every modulus function `f`, `modulusPhi f 0 = 0`. -/
@[simp]
theorem modulusPhi_zero {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    modulusPhi f 0 = 0 :=
  modulusPhi_zero_of_map_zero hf.map_zero

/-- For every modulus function `f` and scale `ε : ℝ≥0`, `0 ≤ modulusPhi f ε`. -/
theorem modulusPhi_nonneg {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) (ε : ℝ≥0) :
    0 ≤ modulusPhi f ε :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall (modulusRatio_nonneg f ε))
    (isBoundedUnder_modulusRatio hf ε)

/-- For every modulus function `f`, `modulusPhi f` is monotone on `ℝ≥0`. -/
theorem modulusPhi_mono {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    Monotone (modulusPhi f) := fun ε₁ ε₂ h12 ↦
  Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun n ↦
      div_le_div_of_nonneg_right
        (NNReal.coe_le_coe.mpr (hf.mono (mul_le_mul_of_nonneg_left h12 zero_le)))
        (f n).coe_nonneg)
    (isCoboundedUnder_modulusRatio f ε₁) (isBoundedUnder_modulusRatio hf ε₂)

/-- A map `f : ℝ≥0 → ℝ≥0` is a *compatible modulus function* (León-Saavedra–Listán-García–Pérez
Fernández–Romero de la Rosa 2019) if it is a modulus function and
$\lim_{\varepsilon \to 0} \varphi_f(\varepsilon) = 0$. -/
def IsCompatibleModulus (f : ℝ≥0 → ℝ≥0) : Prop :=
  Filter.IsModulusFunction f ∧ Filter.Tendsto (modulusPhi f) (𝓝 0) (𝓝 0)

/-- Definitional unfolding of `IsCompatibleModulus`. -/
lemma isCompatibleModulus_def (f : ℝ≥0 → ℝ≥0) :
    IsCompatibleModulus f =
      (Filter.IsModulusFunction f ∧ Filter.Tendsto (modulusPhi f) (𝓝 0) (𝓝 0)) := rfl

/-- Characterization of `IsCompatibleModulus`. -/
@[simp, grind =]
lemma isCompatibleModulus_iff {f : ℝ≥0 → ℝ≥0} :
    IsCompatibleModulus f ↔
      Filter.IsModulusFunction f ∧ Filter.Tendsto (modulusPhi f) (𝓝 0) (𝓝 0) := Iff.rfl

/-- Every compatible modulus function is a modulus function. -/
theorem IsCompatibleModulus.isModulusFunction {f : ℝ≥0 → ℝ≥0} (hf : IsCompatibleModulus f) :
    Filter.IsModulusFunction f := hf.1

/-- Compatibility of a modulus function is equivalent to right-hand convergence of
`ε ↦ modulusPhi f ε.toNNReal` to `0` along `𝓝[>] (0 : ℝ)`. -/
theorem isCompatibleModulus_iff_nhdsGT {f : ℝ≥0 → ℝ≥0} :
    IsCompatibleModulus f ↔
      Filter.IsModulusFunction f ∧
        Filter.Tendsto (fun ε : ℝ ↦ modulusPhi f ε.toNNReal) (𝓝[>] 0) (𝓝 0) := by
  rw [isCompatibleModulus_iff]
  refine and_congr_right fun hf ↦ ⟨fun hlim ↦ ?_, fun hgt ↦ ?_⟩
  · have hto : Filter.Tendsto Real.toNNReal (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h0 : Real.toNNReal 0 = 0 := Real.toNNReal_zero
      exact h0 ▸ continuous_real_toNNReal.continuousAt.tendsto
    exact (hlim.comp hto).mono_left nhdsWithin_le_nhds
  · rw [Metric.tendsto_nhdsWithin_nhds] at hgt
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨δ, hδ, hlt⟩ := hgt η hη
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
    rcases eq_or_ne y 0 with rfl | hy0
    · simpa [modulusPhi_zero hf] using hη
    · have hy_pos : (0 : ℝ) < (y : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy0)
      have hy_dist : dist (y : ℝ) 0 < δ := by simpa [NNReal.dist_eq] using hy
      simpa only [Real.toNNReal_coe] using hlt hy_pos hy_dist

/-- Every compatible modulus function is unbounded (`f n → +∞` as `n → ∞`). -/
theorem IsCompatibleModulus.isUnboundedModulus {f : ℝ≥0 → ℝ≥0} (hf : IsCompatibleModulus f) :
    Filter.IsUnboundedModulus f := by
  rw [Filter.isUnboundedModulus_iff]
  refine ⟨hf.1, ?_⟩
  have hmono_nat : Monotone (fun n : ℕ ↦ (f n : ℝ)) :=
    fun _ _ hmn ↦ NNReal.coe_le_coe.mpr (hf.1.mono (Nat.cast_le.mpr hmn))
  by_contra hnot
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ (f n : ℝ)) := by
    rw [Filter.tendsto_atTop_atTop] at hnot; push Not at hnot
    obtain ⟨B, hB⟩ := hnot
    refine ⟨B, ?_⟩; rintro _ ⟨m, rfl⟩
    obtain ⟨n, hmn, hnB⟩ := hB m
    exact (hmono_nat hmn).trans hnB.le
  let M : ℝ := ⨆ n : ℕ, (f n : ℝ)
  have hlim_nat : Filter.Tendsto (fun n : ℕ ↦ (f n : ℝ)) Filter.atTop (𝓝 M) :=
    tendsto_atTop_ciSup hmono_nat hbdd
  have hM_pos : 0 < M := by
    have hf1 : 0 < (f (1 : ℕ) : ℝ) := hf.1.coe_pos_iff.mpr (by norm_num)
    exact lt_of_lt_of_le hf1 (le_ciSup hbdd (1 : ℕ))
  have hlim_nnreal : Filter.Tendsto (fun x : ℝ≥0 ↦ (f x : ℝ)) Filter.atTop (𝓝 M) := by
    rw [Metric.tendsto_atTop] at hlim_nat ⊢
    intro η hη
    obtain ⟨N, hN⟩ := hlim_nat η hη
    refine ⟨(N : ℝ≥0), fun x hx ↦ ?_⟩
    have hlo : (f N : ℝ) ≤ (f x : ℝ) := NNReal.coe_le_coe.mpr (hf.1.mono hx)
    have hhi : (f x : ℝ) ≤ M := by
      have hx_ceil : x ≤ (⌈(x : ℝ)⌉₊ : ℝ≥0) := NNReal.coe_le_coe.mp (Nat.le_ceil (x : ℝ))
      exact (NNReal.coe_le_coe.mpr (hf.1.mono hx_ceil)).trans (le_ciSup hbdd ⌈(x : ℝ)⌉₊)
    have hdistN : dist (f N : ℝ) M < η := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hdistN ⊢
    exact ⟨by linarith, by linarith⟩
  have hphi_one : ∀ ε : ℝ≥0, 0 < ε → modulusPhi f ε = 1 := fun ε hε ↦ by
    have hmul_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ≥0) * ε) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b
      refine ⟨⌈(b : ℝ) / (ε : ℝ)⌉₊, fun n hn ↦ ?_⟩
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
      exact (div_le_iff₀ (NNReal.coe_pos.mpr hε)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
    have hnum : Filter.Tendsto (fun n : ℕ ↦ (f ((n : ℝ≥0) * ε) : ℝ)) Filter.atTop (𝓝 M) :=
      hlim_nnreal.comp hmul_top
    have hquot : Filter.Tendsto (fun n : ℕ ↦ (f ((n : ℝ≥0) * ε) : ℝ) / (f n : ℝ))
        Filter.atTop (𝓝 (M / M)) := hnum.div hlim_nat hM_pos.ne'
    rw [div_self hM_pos.ne'] at hquot
    exact hquot.limsup_eq
  have hgt := (isCompatibleModulus_iff_nhdsGT.mp hf).2
  have hev : (fun ε : ℝ ↦ modulusPhi f ε.toNNReal) =ᶠ[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hphi_one ε.toNNReal (Real.toNNReal_pos.mpr hε)
  exact zero_ne_one (tendsto_nhds_unique hgt (tendsto_const_nhds.congr' hev.symm))

/-- If a modulus function `f` is not compatible, there exists a uniform threshold `c > 0` such that
`c < modulusPhi f ε` for every `ε > 0`. -/
theorem exists_pos_forall_pos_lt_modulusPhi_of_not_isCompatibleModulus {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) (hnc : ¬ IsCompatibleModulus f) :
    ∃ c > 0, ∀ ε : ℝ≥0, 0 < ε → c < modulusPhi f ε := by
  by_contra! hle
  refine hnc ⟨hf, Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hle (η / 2) (half_pos hη)
  refine Metric.eventually_nhds_iff.mpr ⟨(δ : ℝ), NNReal.coe_pos.mpr hδ_pos, fun ε hε ↦ ?_⟩
  have hε_lt : ε < δ := by
    rwa [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg ε.coe_nonneg,
      NNReal.coe_lt_coe] at hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulusPhi_nonneg hf ε)]
  linarith [modulusPhi_mono hf hε_lt.le]

/-- Whenever `c < modulusPhi f ε` for a modulus function `f`, there exist arbitrarily large
positive indices `m ≥ N` with `c * f m ≤ f (m * ε)`. -/
theorem exists_ge_mul_le_of_lt_modulusPhi {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {ε : ℝ≥0} {c : ℝ} (hc : c < modulusPhi f ε) (N : ℕ) :
    ∃ m ≥ N, 1 ≤ m ∧ c * (f m : ℝ) ≤ (f ((m : ℝ≥0) * ε) : ℝ) := by
  have hfreq := Filter.frequently_lt_of_lt_limsup (isCoboundedUnder_modulusRatio f ε) hc
  obtain ⟨m, hm_ge, hm_lt⟩ := Filter.frequently_atTop.mp hfreq (max N 1)
  have hm1 : 1 ≤ m := (le_max_right N 1).trans hm_ge
  have hfm_pos : 0 < (f m : ℝ) := hf.coe_pos_iff.mpr (Nat.cast_pos.mpr hm1)
  exact ⟨m, (le_max_left N 1).trans hm_ge, hm1, ((lt_div_iff₀ hfm_pos).mp hm_lt).le⟩

/-- If a modulus function `f` is not compatible, there exists `c > 0` such that for every `ε > 0`
and every `N : ℕ`, some `m ≥ N` satisfies `c * f m ≤ f (m * ε)`. -/
theorem exists_ge_mul_le_of_not_isCompatibleModulus {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) (hnc : ¬ IsCompatibleModulus f) :
    ∃ c > 0, ∀ ε : ℝ≥0, 0 < ε → ∀ N : ℕ,
      ∃ m ≥ N, c * (f m : ℝ) ≤ (f ((m : ℝ≥0) * ε) : ℝ) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_forall_pos_lt_modulusPhi_of_not_isCompatibleModulus hf hnc
  refine ⟨c, hc_pos, fun ε hε N ↦ ?_⟩
  obtain ⟨m, hmN, _, hmul⟩ := exists_ge_mul_le_of_lt_modulusPhi hf (hc ε hε) N
  exact ⟨m, hmN, hmul⟩

end Compatibility

/-! ### Concrete compatible and non-compatible modulus benchmarks -/

section ConcreteModuli

private lemma isModulusFunction_add {f g : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (hg : Filter.IsModulusFunction g) : Filter.IsModulusFunction (fun x ↦ f x + g x) := by
  rw [Filter.isModulusFunction_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, hf.mono.add hg.mono,
    hf.continuousAt_zero.add hg.continuousAt_zero⟩
  · rw [add_eq_zero, hf.eq_zero_iff, hg.eq_zero_iff, and_self]
  · exact (add_le_add (hf.add_le x y) (hg.add_le x y)).trans_eq (add_add_add_comm _ _ _ _)

private lemma isUnboundedModulus_add_left {f g : ℝ≥0 → ℝ≥0} (hf : Filter.IsUnboundedModulus f)
    (hg : Filter.IsModulusFunction g) : Filter.IsUnboundedModulus (fun x ↦ f x + g x) := by
  rw [Filter.isUnboundedModulus_iff]
  refine ⟨isModulusFunction_add hf.isModulusFunction hg, ?_⟩
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_) hf.tendsto_natCast_atTop
  rw [NNReal.coe_add]; linarith [(g n).coe_nonneg]

/-- For the identity modulus `id`, `modulusPhi id ε = ε` for every `ε : ℝ≥0`. -/
@[simp]
theorem modulusPhi_id (ε : ℝ≥0) : modulusPhi id ε = (ε : ℝ) := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (id ((n : ℝ≥0) * ε) : ℝ) / (id n : ℝ))
      Filter.atTop (𝓝 (ε : ℝ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    simp [mul_div_cancel_left₀ _ hn_ne]
  exact hlim.limsup_eq

/-- The identity map `id : ℝ≥0 → ℝ≥0` is a compatible modulus function. -/
theorem isCompatibleModulus_id : IsCompatibleModulus id := by
  refine ⟨Filter.isModulusFunction_id, ?_⟩
  rw [funext modulusPhi_id]
  exact NNReal.tendsto_coe.mpr Filter.tendsto_id

/-- Sum of two real-power moduli `x ↦ x ^ p + x ^ q` on `ℝ≥0`. -/
noncomputable def rpowAddModulus (p q : ℝ) (x : ℝ≥0) : ℝ≥0 := x ^ p + x ^ q

/-- Definitional unfolding of `rpowAddModulus`. -/
lemma rpowAddModulus_def (p q : ℝ) (x : ℝ≥0) : rpowAddModulus p q x = x ^ p + x ^ q := rfl

/-- Evaluation of `rpowAddModulus`. -/
@[simp, grind =]
lemma rpowAddModulus_apply (p q : ℝ) (x : ℝ≥0) : rpowAddModulus p q x = x ^ p + x ^ q := rfl

/-- For `p, q ∈ (0, 1]`, `rpowAddModulus p q` (`x ↦ x ^ p + x ^ q`) is a modulus function. -/
theorem isModulusFunction_rpowAddModulus {p q : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hq : q ∈ Set.Ioc 0 1) : Filter.IsModulusFunction (rpowAddModulus p q) :=
  isModulusFunction_add (Filter.isModulusFunction_rpowModulus hp)
    (Filter.isModulusFunction_rpowModulus hq)

/-- For `p, q ∈ (0, 1]`, `rpowAddModulus p q` (`x ↦ x ^ p + x ^ q`) is an unbounded modulus
function. -/
theorem isUnboundedModulus_rpowAddModulus {p q : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hq : q ∈ Set.Ioc 0 1) : Filter.IsUnboundedModulus (rpowAddModulus p q) :=
  isUnboundedModulus_add_left (Filter.isUnboundedModulus_rpowModulus hp)
    (Filter.isModulusFunction_rpowModulus hq)

/-- For `p, q ∈ (0, 1]`, `rpowAddModulus p q` (`x ↦ x ^ p + x ^ q`) is a compatible modulus
function. -/
theorem isCompatibleModulus_rpowAddModulus {p q : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hq : q ∈ Set.Ioc 0 1) : IsCompatibleModulus (rpowAddModulus p q) := by
  have hmod := isModulusFunction_rpowAddModulus hp hq
  refine ⟨hmod, ?_⟩
  have hpow_lim : ∀ {r : ℝ}, 0 < r → Filter.Tendsto (fun ε : ℝ≥0 ↦ (ε : ℝ) ^ r) (𝓝 0) (𝓝 0) :=
    fun {r} hr ↦ by
      have h0 : (0 : ℝ) ^ r = 0 := Real.zero_rpow hr.ne'
      exact h0 ▸ ((Real.continuous_rpow_const hr.le).comp NNReal.continuous_coe).continuousAt
  have hmax_lim : Filter.Tendsto (fun ε : ℝ≥0 ↦ max ((ε : ℝ) ^ p) ((ε : ℝ) ^ q)) (𝓝 0) (𝓝 0) := by
    simpa only [max_self] using (hpow_lim hp.1).max (hpow_lim hq.1)
  refine squeeze_zero (modulusPhi_nonneg hmod) (fun ε ↦ ?_) hmax_lim
  refine Filter.limsup_le_of_le (isCoboundedUnder_modulusRatio _ ε) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [div_le_iff₀ (hmod.coe_pos_iff.mpr (Nat.cast_pos.mpr hn))]
  simp only [rpowAddModulus_apply, NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_mul,
    NNReal.coe_natCast, Real.mul_rpow (Nat.cast_nonneg n) ε.coe_nonneg]
  linarith [mul_le_mul_of_nonneg_left (le_max_left ((ε : ℝ) ^ p) ((ε : ℝ) ^ q))
      (Real.rpow_nonneg (Nat.cast_nonneg n) p),
    mul_le_mul_of_nonneg_left (le_max_right ((ε : ℝ) ^ p) ((ε : ℝ) ^ q))
      (Real.rpow_nonneg (Nat.cast_nonneg n) q)]

/-- Power-plus-logarithm modulus `x ↦ x ^ p + log (1 + x)` on `ℝ≥0`. -/
noncomputable def rpowAddLogModulus (p : ℝ) (x : ℝ≥0) : ℝ≥0 :=
  x ^ p + Filter.logOneAddModulus x

/-- Definitional unfolding of `rpowAddLogModulus`. -/
lemma rpowAddLogModulus_def (p : ℝ) (x : ℝ≥0) :
    rpowAddLogModulus p x = x ^ p + Filter.logOneAddModulus x := rfl

/-- Evaluation of `rpowAddLogModulus`. -/
@[simp, grind =]
lemma rpowAddLogModulus_apply (p : ℝ) (x : ℝ≥0) :
    rpowAddLogModulus p x = x ^ p + Filter.logOneAddModulus x := rfl

/-- For `p ∈ (0, 1]`, `rpowAddLogModulus p` (`x ↦ x ^ p + log (1 + x)`) is a modulus function. -/
theorem isModulusFunction_rpowAddLogModulus {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    Filter.IsModulusFunction (rpowAddLogModulus p) :=
  isModulusFunction_add (Filter.isModulusFunction_rpowModulus hp)
    Filter.isModulusFunction_logOneAddModulus

/-- For `p ∈ (0, 1]`, `rpowAddLogModulus p` (`x ↦ x ^ p + log (1 + x)`) is an unbounded modulus
function. -/
theorem isUnboundedModulus_rpowAddLogModulus {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    Filter.IsUnboundedModulus (rpowAddLogModulus p) :=
  isUnboundedModulus_add_left (Filter.isUnboundedModulus_rpowModulus hp)
    Filter.isModulusFunction_logOneAddModulus

private lemma tendsto_log_one_add_mul_div_rpow {p : ℝ} (hp : 0 < p) (ε : ℝ≥0) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ) * (ε : ℝ)) / (n : ℝ) ^ p)
      Filter.atTop (𝓝 0) := by
  have hlog_nat : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ p)
      Filter.atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst_nat : Filter.Tendsto (fun n : ℕ ↦ Real.log (1 + (ε : ℝ)) / (n : ℝ) ^ p)
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (1 + (ε : ℝ)) / (n : ℝ) ^ p + Real.log (n : ℝ) / (n : ℝ) ^ p)
      Filter.atTop (𝓝 0) := by simpa only [add_zero] using hconst_nat.add hlog_nat
  refine squeeze_zero' ?_ ?_ hupper
  · refine Filter.Eventually.of_forall fun n ↦
      div_nonneg ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) p)
    exact Real.log_nonneg (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ε.coe_nonneg])
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hle : 1 + (n : ℝ) * (ε : ℝ) ≤ (1 + (ε : ℝ)) * (n : ℝ) := by nlinarith [ε.coe_nonneg]
    have hlog_le : Real.log (1 + (n : ℝ) * (ε : ℝ)) ≤
        Real.log (1 + (ε : ℝ)) + Real.log (n : ℝ) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hle
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg (Nat.cast_nonneg n) p)

/-- For every `p > 0` and `ε : ℝ≥0`, `(rpowAddLogModulus p (n * ε)) / (rpowAddLogModulus p n)`
converges to `ε ^ p` as `n → ∞`. -/
theorem tendsto_rpowAddLogModulus_ratio {p : ℝ} (hp : 0 < p) (ε : ℝ≥0) :
    Filter.Tendsto
      (fun n : ℕ ↦ (rpowAddLogModulus p ((n : ℝ≥0) * ε) : ℝ) / (rpowAddLogModulus p n : ℝ))
      Filter.atTop (𝓝 ((ε : ℝ) ^ p)) := by
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ (ε : ℝ) ^ p + Real.log (1 + (n : ℝ) * (ε : ℝ)) / (n : ℝ) ^ p)
      Filter.atTop (𝓝 ((ε : ℝ) ^ p + 0)) :=
    tendsto_const_nhds.add (tendsto_log_one_add_mul_div_rpow hp ε)
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ (1 : ℝ) + Real.log (1 + (n : ℝ)) / (n : ℝ) ^ p)
      Filter.atTop (𝓝 (1 + 0)) := by
    simpa only [NNReal.coe_one, mul_one] using
      tendsto_const_nhds.add (tendsto_log_one_add_mul_div_rpow hp 1)
  have hquot := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
  rw [add_zero, add_zero, div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnp_pos : (0 : ℝ) < (n : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) p
  simp only [Pi.div_apply, rpowAddLogModulus_apply, NNReal.coe_add, NNReal.coe_rpow, NNReal.coe_mul,
    NNReal.coe_natCast, Filter.coe_logOneAddModulus]
  rw [Real.mul_rpow (Nat.cast_nonneg n) ε.coe_nonneg]
  field_simp [hnp_pos.ne']

/-- Exact modulus-ratio limit for `x ↦ x + log (1 + x)`:
`((n * ε) + log (1 + n * ε)) / (n + log (1 + n)) → ε` as `n → ∞`. -/
theorem tendsto_rpowAddLogModulus_one_ratio (ε : ℝ≥0) :
    Filter.Tendsto
      (fun n : ℕ ↦ (rpowAddLogModulus 1 ((n : ℝ≥0) * ε) : ℝ) / (rpowAddLogModulus 1 n : ℝ))
      Filter.atTop (𝓝 (ε : ℝ)) := by
  simpa only [Real.rpow_one] using tendsto_rpowAddLogModulus_ratio one_pos ε

/-- For `p ∈ (0, 1]`, `rpowAddLogModulus p` (`x ↦ x ^ p + log (1 + x)`) is a compatible modulus
function. -/
theorem isCompatibleModulus_rpowAddLogModulus {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    IsCompatibleModulus (rpowAddLogModulus p) := by
  refine ⟨isModulusFunction_rpowAddLogModulus hp, ?_⟩
  have hfun : modulusPhi (rpowAddLogModulus p) = fun ε : ℝ≥0 ↦ (ε : ℝ) ^ p :=
    funext fun ε ↦ (tendsto_rpowAddLogModulus_ratio hp.1 ε).limsup_eq
  rw [hfun]
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.1.ne'
  exact h0 ▸ ((Real.continuous_rpow_const hp.1.le).comp NNReal.continuous_coe).continuousAt

/-- Linear-plus-bounded-fraction modulus `x ↦ x + x / (1 + x)` on `ℝ≥0`. -/
noncomputable def addBoundedFracModulus (x : ℝ≥0) : ℝ≥0 := x + Filter.boundedFracModulus x

/-- Definitional unfolding of `addBoundedFracModulus`. -/
lemma addBoundedFracModulus_def (x : ℝ≥0) :
    addBoundedFracModulus x = x + Filter.boundedFracModulus x := rfl

/-- Evaluation of `addBoundedFracModulus`. -/
@[simp, grind =]
lemma addBoundedFracModulus_apply (x : ℝ≥0) :
    addBoundedFracModulus x = x + Filter.boundedFracModulus x := rfl

/-- `addBoundedFracModulus` (`x ↦ x + x / (1 + x)`) is a modulus function. -/
theorem isModulusFunction_addBoundedFracModulus :
    Filter.IsModulusFunction addBoundedFracModulus :=
  isModulusFunction_add Filter.isModulusFunction_id Filter.isModulusFunction_boundedFracModulus

/-- `addBoundedFracModulus` (`x ↦ x + x / (1 + x)`) is an unbounded modulus function. -/
theorem isUnboundedModulus_addBoundedFracModulus :
    Filter.IsUnboundedModulus addBoundedFracModulus :=
  isUnboundedModulus_add_left Filter.isUnboundedModulus_id
    Filter.isModulusFunction_boundedFracModulus

/-- `addBoundedFracModulus` (`x ↦ x + x / (1 + x)`) is a compatible modulus function. -/
theorem isCompatibleModulus_addBoundedFracModulus :
    IsCompatibleModulus addBoundedFracModulus := by
  refine ⟨isModulusFunction_addBoundedFracModulus, ?_⟩
  have hfrac_zero : ∀ α : ℝ≥0, Filter.Tendsto
      (fun n : ℕ ↦ (Filter.boundedFracModulus ((n : ℝ≥0) * α) : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) := fun α ↦
    squeeze_zero (fun _ ↦ by positivity)
      (fun n ↦ div_le_div_of_nonneg_right
        (NNReal.coe_lt_coe.mpr (Filter.boundedFracModulus_lt_one _)).le (Nat.cast_nonneg n))
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hphi_eq : ∀ ε : ℝ≥0, modulusPhi addBoundedFracModulus ε = (ε : ℝ) := fun ε ↦ by
    have hnum : Filter.Tendsto
        (fun n : ℕ ↦ (ε : ℝ) + (Filter.boundedFracModulus ((n : ℝ≥0) * ε) : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 ((ε : ℝ) + 0)) := tendsto_const_nhds.add (hfrac_zero ε)
    have hden : Filter.Tendsto
        (fun n : ℕ ↦ (1 : ℝ) + (Filter.boundedFracModulus n : ℝ) / (n : ℝ))
        Filter.atTop (𝓝 (1 + 0)) := by
      simpa only [NNReal.coe_one, mul_one] using tendsto_const_nhds.add (hfrac_zero 1)
    have hquot := hnum.div hden (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rw [add_zero, add_zero, div_one] at hquot
    refine (hquot.congr' ?_).limsup_eq
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    simp only [Pi.div_apply, addBoundedFracModulus_apply, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_natCast]
    field_simp [hn_ne]
  rw [funext hphi_eq]
  exact NNReal.tendsto_coe.mpr Filter.tendsto_id

/-- For every `ε > 0`, `log (1 + n * ε) / log (1 + n) → 1` as `n → ∞`. -/
theorem tendsto_logOneAddModulus_ratio {ε : ℝ≥0} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (Filter.logOneAddModulus ((n : ℝ≥0) * ε) : ℝ) /
        (Filter.logOneAddModulus n : ℝ))
      Filter.atTop (𝓝 1) := by
  let m : ℝ := min 1 (ε : ℝ)
  let M : ℝ := max 1 (ε : ℝ)
  have hm_pos : 0 < m := lt_min one_pos (NNReal.coe_pos.mpr hε)
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_left 1 (ε : ℝ))
  have hlog_top := Filter.isUnboundedModulus_logOneAddModulus.tendsto_natCast_atTop
  have hlo : Filter.Tendsto
      (fun n : ℕ ↦ 1 + Real.log m / (Filter.logOneAddModulus n : ℝ)) Filter.atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
  have hhi : Filter.Tendsto
      (fun n : ℕ ↦ 1 + Real.log M / (Filter.logOneAddModulus n : ℝ)) Filter.atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hden_pos : 0 < (Filter.logOneAddModulus n : ℝ) :=
      Filter.isModulusFunction_logOneAddModulus.coe_pos_iff.mpr (Nat.cast_pos.mpr hn)
    rw [one_add_div hden_pos.ne', div_le_div_iff_of_pos_right hden_pos]
    simp only [Filter.coe_logOneAddModulus, NNReal.coe_mul, NNReal.coe_natCast]
    rw [← Real.log_mul (by positivity) hm_pos.ne']
    refine Real.log_le_log (by positivity) ?_
    nlinarith [min_le_left 1 (ε : ℝ), min_le_right 1 (ε : ℝ), Nat.cast_nonneg (α := ℝ) n]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hden_pos : 0 < (Filter.logOneAddModulus n : ℝ) :=
      Filter.isModulusFunction_logOneAddModulus.coe_pos_iff.mpr (Nat.cast_pos.mpr hn)
    rw [one_add_div hden_pos.ne', div_le_div_iff_of_pos_right hden_pos]
    simp only [Filter.coe_logOneAddModulus, NNReal.coe_mul, NNReal.coe_natCast]
    rw [← Real.log_mul (by positivity) hM_pos.ne']
    refine Real.log_le_log (by positivity) ?_
    nlinarith [le_max_left 1 (ε : ℝ), le_max_right 1 (ε : ℝ), Nat.cast_nonneg (α := ℝ) n]

/-- For every `ε > 0`, `modulusPhi Filter.logOneAddModulus ε = 1`. -/
theorem modulusPhi_logOneAddModulus_eq_one {ε : ℝ≥0} (hε : 0 < ε) :
    modulusPhi Filter.logOneAddModulus ε = 1 :=
  (tendsto_logOneAddModulus_ratio hε).limsup_eq

/-- The logarithmic modulus `Filter.logOneAddModulus` (`x ↦ log (1 + x)`) is not compatible. -/
theorem not_isCompatibleModulus_logOneAddModulus :
    ¬ IsCompatibleModulus Filter.logOneAddModulus := by
  intro hc
  have hgt := (isCompatibleModulus_iff_nhdsGT.mp hc).2
  have hev : (fun ε : ℝ ↦ modulusPhi Filter.logOneAddModulus ε.toNNReal) =ᶠ[𝓝[>] 0]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact modulusPhi_logOneAddModulus_eq_one (Real.toNNReal_pos.mpr hε)
  exact zero_ne_one (tendsto_nhds_unique hgt (tendsto_const_nhds.congr' hev.symm))

/-! ### Generalized Lambert $W$ moduli -/

/-- The generalized Lambert $W$ modulus on `ℝ≥0` associated with parameter `p : ℝ`, inverting
`y ↦ y ^ p * exp y` on `[0, ∞)` for `p > 0` via `p * W₀(x ^ (1 / p) / p)`. -/
noncomputable def genLambertModulus (p : ℝ) (x : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (p * Real.lambertW ((x : ℝ) ^ (1 / p) / p))

/-- Definitional unfolding of `genLambertModulus`. -/
lemma genLambertModulus_def (p : ℝ) (x : ℝ≥0) :
    genLambertModulus p x = Real.toNNReal (p * Real.lambertW ((x : ℝ) ^ (1 / p) / p)) := rfl

/-- The principal Lambert $W$ modulus on `ℝ≥0`, defined as `genLambertModulus 1` (the inverse of
`y ↦ y * exp y` on `[0, ∞)`). -/
noncomputable abbrev lambertWModulus : ℝ≥0 → ℝ≥0 := genLambertModulus 1

/-- Real coercion of `genLambertModulus p x` for `p ≥ 0`. -/
theorem coe_genLambertModulus {p : ℝ} (hp : 0 ≤ p) (x : ℝ≥0) :
    (genLambertModulus p x : ℝ) = p * Real.lambertW ((x : ℝ) ^ (1 / p) / p) := by
  rw [genLambertModulus_def, Real.coe_toNNReal]
  exact mul_nonneg hp (Real.lambertW_nonneg (by positivity))

/-- Real coercion of `lambertWModulus` coincides with `Real.lambertW` on `ℝ≥0`. -/
@[simp, grind =]
theorem coe_lambertWModulus (x : ℝ≥0) :
    (lambertWModulus x : ℝ) = Real.lambertW (x : ℝ) := by
  rw [coe_genLambertModulus zero_le_one]; simp

/-- At `x = 0`, `genLambertModulus p 0 = 0` for `p > 0`. -/
@[simp]
theorem genLambertModulus_zero {p : ℝ} (hp : 0 < p) : genLambertModulus p 0 = 0 := by
  rw [← NNReal.coe_eq_zero, coe_genLambertModulus hp.le, NNReal.coe_zero,
    Real.zero_rpow (one_div_ne_zero hp.ne'), zero_div, Real.lambertW_zero, mul_zero]

/-- Inverse functional equation of `genLambertModulus`: for every `p ≥ 1` and `x : ℝ≥0`,
`(genLambertModulus p x) ^ p * exp (genLambertModulus p x) = x`. -/
theorem genLambertModulus_rpow_mul_exp {p : ℝ} (hp : 1 ≤ p) (x : ℝ≥0) :
    (genLambertModulus p x : ℝ) ^ p * Real.exp (genLambertModulus p x : ℝ) = (x : ℝ) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  set z : ℝ := (x : ℝ) ^ (1 / p) / p
  have hz0 : 0 ≤ z := by positivity
  have hz_ge : -Real.exp (-1) ≤ z := (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hz0
  have hw0 : 0 ≤ Real.lambertW z := Real.lambertW_nonneg hz0
  rw [coe_genLambertModulus hp0.le x]
  have hexp_pow : Real.exp (p * Real.lambertW z) = (Real.exp (Real.lambertW z)) ^ p := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
  rw [hexp_pow, ← Real.mul_rpow (mul_nonneg hp0.le hw0) (Real.exp_pos _).le]
  have hprod : p * Real.lambertW z * Real.exp (Real.lambertW z) = (x : ℝ) ^ (1 / p) := by
    rw [mul_assoc, Real.lambertW_mul_exp hz_ge, mul_div_cancel₀ _ hp0.ne']
  rw [hprod, ← Real.rpow_mul x.coe_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- Inverse functional equation of `lambertWModulus`: for every `x : ℝ≥0`,
`lambertWModulus x * exp (lambertWModulus x) = x`. -/
theorem lambertWModulus_mul_exp (x : ℝ≥0) :
    (lambertWModulus x : ℝ) * Real.exp (lambertWModulus x : ℝ) = (x : ℝ) := by
  simpa only [Real.rpow_one] using genLambertModulus_rpow_mul_exp le_rfl x

private lemma strictMonoOn_rpow_mul_exp {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun y : ℝ ↦ y ^ p * Real.exp y) (Set.Ici 0) := fun a ha _ _ hab ↦
  (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow ha hab hp) (Real.exp_pos a)).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab.le)
      (Real.rpow_pos_of_pos (lt_of_le_of_lt ha hab) p).le)

private lemma rpow_add_rpow_le_add_rpow {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : a ^ p + b ^ p ≤ (a + b) ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hsum0 | hsum_pos
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    simp [Real.zero_rpow hp0.ne']
  · set s : ℝ := a + b
    have hrpow_le_self : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t ^ p ≤ t := fun {t} ht0 ht1 ↦ by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp [Real.zero_rpow hp0.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hp
    have has : a / s ≤ 1 := (div_le_one hsum_pos).mpr (by dsimp [s]; linarith)
    have hbs : b / s ≤ 1 := (div_le_one hsum_pos).mpr (by dsimp [s]; linarith)
    have hdiv : (a ^ p + b ^ p) / s ^ p ≤ 1 := by
      calc (a ^ p + b ^ p) / s ^ p
          = (a / s) ^ p + (b / s) ^ p := by
              rw [add_div, ← Real.div_rpow ha hsum_pos.le, ← Real.div_rpow hb hsum_pos.le]
        _ ≤ a / s + b / s :=
              add_le_add (hrpow_le_self (div_nonneg ha hsum_pos.le) has)
                (hrpow_le_self (div_nonneg hb hsum_pos.le) hbs)
        _ = 1 := by rw [← add_div, div_self hsum_pos.ne']
    exact (div_le_one (Real.rpow_pos_of_pos hsum_pos p)).mp hdiv

private lemma superadditive_rpow_mul_exp {p : ℝ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    a ^ p * Real.exp a + b ^ p * Real.exp b ≤ (a + b) ^ p * Real.exp (a + b) := by
  calc a ^ p * Real.exp a + b ^ p * Real.exp b
      ≤ a ^ p * Real.exp (a + b) + b ^ p * Real.exp (a + b) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg ha p))
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.rpow_nonneg hb p))
    _ = (a ^ p + b ^ p) * Real.exp (a + b) := (add_mul _ _ _).symm
    _ ≤ (a + b) ^ p * Real.exp (a + b) :=
        mul_le_mul_of_nonneg_right (rpow_add_rpow_le_add_rpow hp ha hb) (Real.exp_pos _).le

/-- For every `p ≥ 1`, `genLambertModulus p` is a modulus function on `ℝ≥0`. -/
theorem isModulusFunction_genLambertModulus {p : ℝ} (hp : 1 ≤ p) :
    Filter.IsModulusFunction (genLambertModulus p) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hsmono := strictMonoOn_rpow_mul_exp hp0
  rw [Filter.isModulusFunction_iff]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y hxy ↦ ?_, ?_⟩
  · refine ⟨fun hx0 ↦ ?_, fun hx ↦ hx ▸ genLambertModulus_zero hp0⟩
    have hid := genLambertModulus_rpow_mul_exp hp x
    rw [hx0, NNReal.coe_zero, Real.zero_rpow hp0.ne', zero_mul] at hid
    exact NNReal.coe_eq_zero.mp hid.symm
  · rw [← NNReal.coe_le_coe, NNReal.coe_add]
    refine (hsmono.le_iff_le (genLambertModulus p (x + y)).coe_nonneg
      (add_nonneg (genLambertModulus p x).coe_nonneg (genLambertModulus p y).coe_nonneg)).mp ?_
    rw [genLambertModulus_rpow_mul_exp hp (x + y), NNReal.coe_add,
      ← genLambertModulus_rpow_mul_exp hp x, ← genLambertModulus_rpow_mul_exp hp y]
    exact superadditive_rpow_mul_exp hp (genLambertModulus p x).coe_nonneg
      (genLambertModulus p y).coe_nonneg
  · rw [← NNReal.coe_le_coe] at hxy ⊢
    refine (hsmono.le_iff_le (genLambertModulus p x).coe_nonneg
      (genLambertModulus p y).coe_nonneg).mp ?_
    rwa [genLambertModulus_rpow_mul_exp hp x, genLambertModulus_rpow_mul_exp hp y]
  · rw [ContinuousAt, ← NNReal.tendsto_coe]
    let g : ℝ≥0 → ℝ := fun x ↦ (x : ℝ) ^ (1 / p) / p
    have hg : Continuous g :=
      ((Real.continuous_rpow_const (by positivity)).comp NNReal.continuous_coe).div_const p
    have hg0 : g 0 = 0 := by
      dsimp [g]; rw [Real.zero_rpow (one_div_ne_zero hp0.ne'), zero_div]
    have hcontW : ContinuousAt Real.lambertW (g 0) :=
      hg0 ▸ Real.continuousAt_lambertW (neg_lt_zero.mpr (Real.exp_pos (-1)))
    have hcomp : ContinuousAt (fun x : ℝ≥0 ↦ p * Real.lambertW (g x)) 0 :=
      continuousAt_const.mul (ContinuousAt.comp hcontW hg.continuousAt)
    simpa only [coe_genLambertModulus hp0.le] using hcomp.tendsto

/-- For every `p ≥ 1`, `genLambertModulus p` is an unbounded modulus function on `ℝ≥0`. -/
theorem isUnboundedModulus_genLambertModulus {p : ℝ} (hp : 1 ≤ p) :
    Filter.IsUnboundedModulus (genLambertModulus p) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  refine ⟨isModulusFunction_genLambertModulus hp, ?_⟩
  rw [funext fun n : ℕ ↦ coe_genLambertModulus hp0.le n]
  have harg : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / p) / p) Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (one_div_pos.mpr hp0)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const hp0
  exact (Real.tendsto_lambertW_atTop.comp harg).const_mul_atTop' hp0

/-- For every `p ≥ 1` and `ε > 0`, `genLambertModulus p (n * ε) / genLambertModulus p n → 1` as
`n → ∞`. -/
theorem tendsto_genLambertModulus_ratio {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (genLambertModulus p ((n : ℝ≥0) * ε) : ℝ) / (genLambertModulus p n : ℝ))
      Filter.atTop (𝓝 1) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hsmono := strictMonoOn_rpow_mul_exp hp0
  have hmod := isModulusFunction_genLambertModulus hp
  have hy_top := (isUnboundedModulus_genLambertModulus hp).tendsto_natCast_atTop
  have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let c : ℝ := max (1 / 2) (1 - δ / 2)
  let C : ℝ := 1 + δ / 2
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc_lt1 : c < 1 := max_lt (by norm_num) (by linarith)
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hcp_le1 : c ^ p ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hc_pos.le hc_lt1.le hp0.le
  have h1_le_Cp : 1 ≤ C ^ p := Real.one_le_rpow (by dsimp [C]; linarith) hp0.le
  have hexp_lo : ∀ᶠ n : ℕ in Filter.atTop,
      1 / (ε : ℝ) ≤ Real.exp ((1 - c) * (genLambertModulus p n : ℝ)) :=
    (Real.tendsto_exp_atTop.comp (hy_top.const_mul_atTop' (sub_pos.mpr hc_lt1))).eventually
      (Filter.eventually_ge_atTop (1 / (ε : ℝ)))
  have hexp_hi : ∀ᶠ n : ℕ in Filter.atTop,
      (ε : ℝ) ≤ Real.exp ((C - 1) * (genLambertModulus p n : ℝ)) :=
    (Real.tendsto_exp_atTop.comp (hy_top.const_mul_atTop' (by dsimp [C]; linarith))).eventually
      (Filter.eventually_ge_atTop (ε : ℝ))
  filter_upwards [Filter.eventually_ge_atTop 1, hexp_lo, hexp_hi] with n hn hlo hhi
  set yn : ℝ := (genLambertModulus p n : ℝ)
  set wn : ℝ := (genLambertModulus p ((n : ℝ≥0) * ε) : ℝ)
  have hyn_pos : 0 < yn := hmod.coe_pos_iff.mpr (Nat.cast_pos.mpr hn)
  have hyn_eq : yn ^ p * Real.exp yn = (n : ℝ) := by
    simpa only [NNReal.coe_natCast] using genLambertModulus_rpow_mul_exp hp n
  have hwn_eq : wn ^ p * Real.exp wn = (n : ℝ) * (ε : ℝ) := by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast] using
      genLambertModulus_rpow_mul_exp hp ((n : ℝ≥0) * ε)
  have hc_le_ratio : c ≤ wn / yn := by
    rw [le_div_iff₀ hyn_pos]
    refine (hsmono.le_iff_le (mul_nonneg hc_pos.le hyn_pos.le)
      (genLambertModulus p ((n : ℝ≥0) * ε)).coe_nonneg).mp ?_
    rw [hwn_eq]
    have hsplit : Real.exp yn = Real.exp (c * yn) * Real.exp ((1 - c) * yn) := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : ((c * yn) ^ p * Real.exp (c * yn)) * Real.exp ((1 - c) * yn) ≤ (n : ℝ) := by
      calc ((c * yn) ^ p * Real.exp (c * yn)) * Real.exp ((1 - c) * yn)
          = c ^ p * (yn ^ p * (Real.exp (c * yn) * Real.exp ((1 - c) * yn))) := by
              rw [Real.mul_rpow hc_pos.le hyn_pos.le]; ring
        _ = c ^ p * (n : ℝ) := by rw [← hsplit, hyn_eq]
        _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right hcp_le1 (Nat.cast_nonneg n)
        _ = (n : ℝ) := one_mul _
    have h1 : 1 ≤ (ε : ℝ) * Real.exp ((1 - c) * yn) := by
      have h := (div_le_iff₀ hε_real).mp hlo
      linarith [mul_comm (Real.exp ((1 - c) * yn)) (ε : ℝ)]
    calc (c * yn) ^ p * Real.exp (c * yn)
        ≤ ((c * yn) ^ p * Real.exp (c * yn)) * ((ε : ℝ) * Real.exp ((1 - c) * yn)) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (((c * yn) ^ p * Real.exp (c * yn)) * Real.exp ((1 - c) * yn)) * (ε : ℝ) := by ring
      _ ≤ (n : ℝ) * (ε : ℝ) := mul_le_mul_of_nonneg_right hprod hε_real.le
  have hratio_le_C : wn / yn ≤ C := by
    rw [div_le_iff₀ hyn_pos]
    refine (hsmono.le_iff_le (genLambertModulus p ((n : ℝ≥0) * ε)).coe_nonneg
      (mul_nonneg hC_pos.le hyn_pos.le)).mp ?_
    rw [hwn_eq]
    have hsplit : Real.exp (C * yn) = Real.exp yn * Real.exp ((C - 1) * yn) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (n : ℝ) * (ε : ℝ)
        ≤ (n : ℝ) * Real.exp ((C - 1) * yn) := mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg n)
      _ = 1 * (yn ^ p * Real.exp yn) * Real.exp ((C - 1) * yn) := by rw [hyn_eq, one_mul]
      _ ≤ C ^ p * (yn ^ p * Real.exp yn) * Real.exp ((C - 1) * yn) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1_le_Cp (by positivity)) (Real.exp_pos _).le
      _ = (C * yn) ^ p * Real.exp (C * yn) := by
          rw [Real.mul_rpow hC_pos.le hyn_pos.le, hsplit]; ring
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (1 / 2) (1 - δ / 2)], by dsimp [C] at hratio_le_C; linarith⟩

/-- For every `p ≥ 1` and `ε > 0`, `modulusPhi (genLambertModulus p) ε = 1`. -/
theorem modulusPhi_genLambertModulus_eq_one {p : ℝ} (hp : 1 ≤ p) {ε : ℝ≥0} (hε : 0 < ε) :
    modulusPhi (genLambertModulus p) ε = 1 :=
  (tendsto_genLambertModulus_ratio hp hε).limsup_eq

/-- For every `p ≥ 1`, `genLambertModulus p` is not a compatible modulus function. -/
theorem not_isCompatibleModulus_genLambertModulus {p : ℝ} (hp : 1 ≤ p) :
    ¬ IsCompatibleModulus (genLambertModulus p) := by
  intro hc
  have hgt := (isCompatibleModulus_iff_nhdsGT.mp hc).2
  have hev : (fun ε : ℝ ↦ modulusPhi (genLambertModulus p) ε.toNNReal) =ᶠ[𝓝[>] 0]
      fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact modulusPhi_genLambertModulus_eq_one hp (Real.toNNReal_pos.mpr hε)
  exact zero_ne_one (tendsto_nhds_unique hgt (tendsto_const_nhds.congr' hev.symm))

/-- The principal Lambert $W$ modulus `lambertWModulus` is a modulus function on `ℝ≥0`. -/
theorem isModulusFunction_lambertWModulus : Filter.IsModulusFunction lambertWModulus :=
  isModulusFunction_genLambertModulus le_rfl

/-- The principal Lambert $W$ modulus `lambertWModulus` is an unbounded modulus function on
`ℝ≥0`. -/
theorem isUnboundedModulus_lambertWModulus : Filter.IsUnboundedModulus lambertWModulus :=
  isUnboundedModulus_genLambertModulus le_rfl

/-- The principal Lambert $W$ modulus `lambertWModulus` is not a compatible modulus function. -/
theorem not_isCompatibleModulus_lambertWModulus : ¬ IsCompatibleModulus lambertWModulus :=
  not_isCompatibleModulus_genLambertModulus le_rfl

end ConcreteModuli

/-! ### Modulated scalar statistical and strong Cesàro summability -/

section ModulatedSummability

private lemma tendsto_div_nat_zero_of_modulus_ratio_zero {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {a : ℕ → ℝ≥0}
    (ha : Filter.Tendsto (fun n : ℕ ↦ (f (a n) : ℝ) / (f n : ℝ)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp ha (1 / (m : ℝ)) (by positivity))
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hn_pos : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hfn_pos : 0 < (f n : ℝ) := hf.coe_pos_iff.mpr (Nat.cast_pos.mpr hn_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_trans ?_ (by simpa [m] using hk : 1 / (m : ℝ) < ε)
  by_contra! hge
  have hmul_nnreal : (n : ℝ≥0) ≤ (m : ℝ≥0) * a n := by
    have h := (div_le_div_iff₀ hm_pos (Nat.cast_pos.mpr hn_pos)).mp hge
    exact_mod_cast (show (n : ℝ) ≤ (m : ℝ) * (a n : ℝ) by linarith)
  have hf_bound : (f n : ℝ) ≤ (m : ℝ) * (f (a n) : ℝ) := by
    exact_mod_cast (hf.mono hmul_nnreal).trans (hf.natCast_mul_le m (a n))
  have hfn_lt : (f (a n) : ℝ) / (f n : ℝ) < 1 / (m : ℝ) := by
    have h := hN₀ n ((le_max_left N₀ 1).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have hcontra := (div_lt_div_iff₀ hfn_pos hm_pos).mp hfn_lt
  linarith

private lemma IsCompatibleModulus.tendsto_modulus_ratio_zero_of_div_nat_zero {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) {a : ℕ → ℝ≥0}
    (ha : Filter.Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n : ℕ ↦ (f (a n) : ℝ) / (f n : ℝ)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hf.2 (η / 2) (half_pos hη))
  let δ : ℝ≥0 := Real.toNNReal (r / 2)
  have hδ_pos : 0 < δ := Real.toNNReal_pos.mpr (half_pos hr_pos)
  have hδ_dist : dist δ 0 < r := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg δ.coe_nonneg,
      Real.coe_toNNReal _ (half_pos hr_pos).le]
    linarith
  have hphi_lt : modulusPhi f δ < η := by
    have h := hr hδ_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (modulusPhi_nonneg hf.1 δ)] at h; linarith
  have hev_phi : ∀ᶠ n : ℕ in Filter.atTop, (f ((n : ℝ≥0) * δ) : ℝ) / (f n : ℝ) < η :=
    Filter.eventually_lt_of_limsup_lt hphi_lt (isBoundedUnder_modulusRatio hf.1 δ)
  have hev_a : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) / (n : ℝ) < (δ : ℝ) :=
    ha.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hδ_pos))
  filter_upwards [Filter.eventually_ge_atTop 1, hev_phi, hev_a] with n hn hphi hlt
  have han_le : a n ≤ (n : ℝ≥0) * δ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, mul_comm]
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hlt).le
  have hratio_le : (f (a n) : ℝ) / (f n : ℝ) ≤ (f ((n : ℝ≥0) * δ) : ℝ) / (f n : ℝ) :=
    div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (hf.1.mono han_le)) (f n).coe_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hratio_le.trans_lt hphi

/-- For a compatible modulus function `f`, $f$-density `0` is equivalent to classical asymptotic
natural density `0`. -/
theorem IsCompatibleModulus.hasModulusDensity_zero_iff {f : ℝ≥0 → ℝ≥0} (hf : IsCompatibleModulus f)
    {A : Set ℕ} :
    Filter.HasModulusDensity f A 0 ↔ ProbabilityTheory.HasAsymptoticDensity A 0 := by
  refine ⟨fun h ↦ h.hasAsymptoticDensity_zero hf.isModulusFunction, fun h ↦ ?_⟩
  have ht := Order.Ideal.mem_statisticalIdeal_iff_tendsto_prefixCardIcc.mp
    (Order.Ideal.mem_statisticalIdeal_iff.mpr h)
  exact Filter.hasModulusDensity_iff.mpr (hf.tendsto_modulus_ratio_zero_of_div_nat_zero ht)

section PseudoMetric

variable {Y : Type*} [PseudoMetricSpace Y]

/-- A sequence `x : ℕ → Y` in a pseudo-metric space is *$f$-statistically convergent* to `L : Y` if
for every `ε > 0`, the set `{k : ℕ | ε < dist (x k) L}` has $f$-density `0`. -/
def IsModulusStatConv (f : ℝ≥0 → ℝ≥0) (x : ℕ → Y) (L : Y) : Prop :=
  ∀ ε > 0, Filter.HasModulusDensity f {k : ℕ | ε < dist (x k) L} 0

/-- Definitional unfolding of `IsModulusStatConv`. -/
lemma isModulusStatConv_def (f : ℝ≥0 → ℝ≥0) (x : ℕ → Y) (L : Y) :
    IsModulusStatConv f x L =
      ∀ ε > 0, Filter.HasModulusDensity f {k : ℕ | ε < dist (x k) L} 0 := rfl

/-- Characterization of `IsModulusStatConv`. -/
@[simp, grind =]
lemma isModulusStatConv_iff {f : ℝ≥0 → ℝ≥0} {x : ℕ → Y} {L : Y} :
    IsModulusStatConv f x L ↔
      ∀ ε > 0, Filter.HasModulusDensity f {k : ℕ | ε < dist (x k) L} 0 := Iff.rfl

/-- Strict-vs-nonstrict threshold equivalence for `IsModulusStatConv` under any modulus function
`f`. -/
theorem isModulusStatConv_iff_le {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {x : ℕ → Y} {L : Y} :
    IsModulusStatConv f x L ↔
      ∀ ε > 0, Filter.HasModulusDensity f {k : ℕ | ε ≤ dist (x k) L} 0 := by
  rw [isModulusStatConv_iff]
  refine ⟨fun hx ε hε ↦ (hx (ε / 2) (half_pos hε)).mono_zero hf fun k hk ↦ ?_,
    fun hx ε hε ↦ (hx ε hε).mono_zero hf fun k hk ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hk ⊢; linarith
  · rw [Set.mem_ofPred_eq] at hk ⊢; exact hk.le

/-- At the identity modulus `id`, `IsModulusStatConv id x L` coincides with classical statistical
convergence `Filter.IsStatisticallyConvergentTo x L`. -/
theorem isModulusStatConv_id_iff {x : ℕ → Y} {L : Y} :
    IsModulusStatConv id x L ↔ Filter.IsStatisticallyConvergentTo x L := by
  rw [isModulusStatConv_iff_le Filter.isModulusFunction_id,
    Filter.isStatisticallyConvergentTo_iff_compl_zero]
  simp only [Filter.hasModulusDensity_id_iff]

/-- Every constant sequence `k ↦ L` is $f$-statistically convergent to `L` for any modulus
function `f`. -/
theorem isModulusStatConv_const {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) (L : Y) :
    IsModulusStatConv f (fun _ : ℕ ↦ L) L := fun ε hε ↦ by
  have hempty : {k : ℕ | ε < dist L L} = ∅ := by ext k; simp [not_lt_of_ge hε.le]
  exact hempty ▸ Filter.hasModulusDensity_empty hf

/-- For any unbounded modulus function `f`, ordinary convergence implies $f$-statistical
convergence. -/
theorem Tendsto.isModulusStatConv {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsUnboundedModulus f)
    {x : ℕ → Y} {L : Y} (hx : Filter.Tendsto x Filter.atTop (𝓝 L)) :
    IsModulusStatConv f x L := by
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε hε)
  refine Filter.hasModulusDensity_zero_of_finite hf ((Set.finite_Iio N).subset fun k hk ↦ ?_)
  rw [Set.mem_ofPred_eq] at hk; rw [Set.mem_Iio]
  by_contra! hge; exact not_lt_of_ge hk.le (hN k hge)

/-- For any modulus function `f`, $f$-statistical convergence implies classical statistical
convergence. -/
theorem IsModulusStatConv.isStatisticallyConvergentTo {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {x : ℕ → Y} {L : Y} (hx : IsModulusStatConv f x L) :
    Filter.IsStatisticallyConvergentTo x L :=
  Filter.isStatisticallyConvergentTo_iff_compl_zero.mpr fun ε hε ↦
    ((isModulusStatConv_iff_le hf).mp hx ε hε).hasAsymptoticDensity_zero hf

/-- **León-Saavedra–Listán-García–Pérez Fernández–Romero de la Rosa Equivalence** (2019): for any
compatible modulus function `f`, $f$-statistical convergence is equivalent to classical statistical
convergence. -/
theorem IsCompatibleModulus.isModulusStatConv_iff_isStatisticallyConvergentTo
    {f : ℝ≥0 → ℝ≥0} (hf : IsCompatibleModulus f) {x : ℕ → Y} {L : Y} :
    IsModulusStatConv f x L ↔ Filter.IsStatisticallyConvergentTo x L := by
  rw [isModulusStatConv_iff_le hf.isModulusFunction,
    Filter.isStatisticallyConvergentTo_iff_compl_zero]
  exact forall₂_congr fun _ _ ↦ hf.hasModulusDensity_zero_iff

/-- A sequence `x : ℕ → Y` in a pseudo-metric space is *strong Cesàro convergent* to `L : Y` if
`(∑_{k=1}^n dist (x k) L) / n → 0` as `n → ∞`. -/
def IsStrongCesaroConv (x : ℕ → Y) (L : Y) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, dist (x k) L) / (n : ℝ)) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsStrongCesaroConv`. -/
lemma isStrongCesaroConv_def (x : ℕ → Y) (L : Y) :
    IsStrongCesaroConv x L =
      Filter.Tendsto
        (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, dist (x k) L) / (n : ℝ)) Filter.atTop (𝓝 0) := rfl

/-- Characterization of `IsStrongCesaroConv`. -/
@[simp, grind =]
lemma isStrongCesaroConv_iff {x : ℕ → Y} {L : Y} :
    IsStrongCesaroConv x L ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, dist (x k) L) / (n : ℝ)) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Every constant sequence `k ↦ L` is strong Cesàro convergent to `L`. -/
theorem isStrongCesaroConv_const (L : Y) : IsStrongCesaroConv (fun _ : ℕ ↦ L) L := by
  rw [isStrongCesaroConv_iff]; simp

/-- A sequence `x : ℕ → Y` in a pseudo-metric space is *$f$-strong Cesàro convergent* to `L : Y` if
`f (∑_{k=1}^n dist (x k) L) / f n → 0` as `n → ∞` (León-Saavedra–Listán-García–Pérez
Fernández–Romero de la Rosa 2019). -/
def IsModulusCesaroConv (f : ℝ≥0 → ℝ≥0) (x : ℕ → Y) (L : Y) : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ (f (∑ k ∈ Finset.Icc 1 n, Real.toNNReal (dist (x k) L)) : ℝ) / (f n : ℝ))
    Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsModulusCesaroConv`. -/
lemma isModulusCesaroConv_def (f : ℝ≥0 → ℝ≥0) (x : ℕ → Y) (L : Y) :
    IsModulusCesaroConv f x L =
      Filter.Tendsto
        (fun n : ℕ ↦ (f (∑ k ∈ Finset.Icc 1 n, Real.toNNReal (dist (x k) L)) : ℝ) / (f n : ℝ))
        Filter.atTop (𝓝 0) := rfl

/-- Characterization of `IsModulusCesaroConv`. -/
@[simp, grind =]
lemma isModulusCesaroConv_iff {f : ℝ≥0 → ℝ≥0} {x : ℕ → Y} {L : Y} :
    IsModulusCesaroConv f x L ↔
      Filter.Tendsto
        (fun n : ℕ ↦ (f (∑ k ∈ Finset.Icc 1 n, Real.toNNReal (dist (x k) L)) : ℝ) / (f n : ℝ))
        Filter.atTop (𝓝 0) := Iff.rfl

/-- Every constant sequence `k ↦ L` is $f$-strong Cesàro convergent to `L` for any modulus
function `f`. -/
theorem isModulusCesaroConv_const {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) (L : Y) :
    IsModulusCesaroConv f (fun _ : ℕ ↦ L) L := by
  rw [isModulusCesaroConv_iff]; simp [hf.map_zero]

private lemma coe_sum_toNNReal_dist (x : ℕ → Y) (L : Y) (n : ℕ) :
    ((∑ k ∈ Finset.Icc 1 n, Real.toNNReal (dist (x k) L) : ℝ≥0) : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, dist (x k) L := by
  rw [NNReal.coe_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Real.coe_toNNReal _ dist_nonneg

/-- At the identity modulus `id`, `IsModulusCesaroConv id x L` coincides with `IsStrongCesaroConv x
L`. -/
theorem isModulusCesaroConv_id_iff {x : ℕ → Y} {L : Y} :
    IsModulusCesaroConv id x L ↔ IsStrongCesaroConv x L := by
  simp only [isModulusCesaroConv_iff, isStrongCesaroConv_iff, id_eq, NNReal.coe_natCast,
    coe_sum_toNNReal_dist]

/-- For any modulus function `f`, $f$-strong Cesàro convergence implies strong Cesàro
convergence. -/
theorem IsModulusCesaroConv.isStrongCesaroConv {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {x : ℕ → Y} {L : Y} (hx : IsModulusCesaroConv f x L) : IsStrongCesaroConv x L := by
  rw [isStrongCesaroConv_iff]
  simpa only [coe_sum_toNNReal_dist] using
    tendsto_div_nat_zero_of_modulus_ratio_zero hf (isModulusCesaroConv_iff.mp hx)

/-- **León-Saavedra–Listán-García–Pérez Fernández–Romero de la Rosa Cesàro Equivalence** (2019):
for any compatible modulus function `f`, $f$-strong Cesàro convergence is equivalent to strong
Cesàro convergence. -/
theorem IsCompatibleModulus.isModulusCesaroConv_iff_isStrongCesaroConv {f : ℝ≥0 → ℝ≥0}
    (hf : IsCompatibleModulus f) {x : ℕ → Y} {L : Y} :
    IsModulusCesaroConv f x L ↔ IsStrongCesaroConv x L := by
  refine ⟨fun h ↦ h.isStrongCesaroConv hf.isModulusFunction, fun h ↦ ?_⟩
  rw [isModulusCesaroConv_iff]
  refine hf.tendsto_modulus_ratio_zero_of_div_nat_zero ?_
  simpa only [coe_sum_toNNReal_dist] using isStrongCesaroConv_iff.mp h

/-- **Maddox–León-Saavedra Theorem**: for any modulus function `f`, $f$-strong Cesàro convergence
implies $f$-statistical convergence. -/
theorem IsModulusCesaroConv.isModulusStatConv {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {x : ℕ → Y} {L : Y} (hx : IsModulusCesaroConv f x L) : IsModulusStatConv f x L := by
  classical
  intro ε hε
  rw [Filter.hasModulusDensity_iff]
  let m : ℕ := ⌈1 / ε⌉₊ + 1
  have hm_inv : (1 / Real.toNNReal ε : ℝ≥0) ≤ (m : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_one, Real.coe_toNNReal _ hε.le,
      NNReal.coe_natCast]
    have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil (1 / ε)
    have hm_coe : (m : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by dsimp [m]; push_cast; rfl
    linarith
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ (m : ℝ) *
        ((f (∑ k ∈ Finset.Icc 1 n, Real.toNNReal (dist (x k) L)) : ℝ) / (f n : ℝ)))
      Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using (isModulusCesaroConv_iff.mp hx).const_mul (m : ℝ)
  refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_) hupper
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (f n).coe_nonneg
  let A : Set ℕ := {k : ℕ | ε < dist (x k) L}
  let S : ℝ≥0 := ∑ k ∈ Finset.Icc 1 n, Real.toNNReal (dist (x k) L)
  have hmarkov : (Dynamics.prefixCardIcc A n : ℝ≥0) * Real.toNNReal ε ≤ S := by
    rw [Dynamics.prefixCardIcc_eq_card_filter, ← nsmul_eq_mul]
    exact (Finset.card_nsmul_le_sum _ _ _ fun k hk ↦
      Real.toNNReal_le_toNNReal (Finset.mem_filter.mp hk).2.le).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  have hcard_le : (Dynamics.prefixCardIcc A n : ℝ≥0) ≤ (m : ℝ≥0) * S := by
    have hε_nn : 0 < Real.toNNReal ε := Real.toNNReal_pos.mpr hε
    calc (Dynamics.prefixCardIcc A n : ℝ≥0)
        = (1 / Real.toNNReal ε) * (Real.toNNReal ε * (Dynamics.prefixCardIcc A n : ℝ≥0)) := by
            rw [one_div, inv_mul_cancel_left₀ hε_nn.ne']
      _ = (1 / Real.toNNReal ε) * ((Dynamics.prefixCardIcc A n : ℝ≥0) * Real.toNNReal ε) := by
            rw [mul_comm (Real.toNNReal ε)]
      _ ≤ (1 / Real.toNNReal ε) * S := mul_le_mul_of_nonneg_left hmarkov zero_le
      _ ≤ (m : ℝ≥0) * S := mul_le_mul_of_nonneg_right hm_inv zero_le
  exact_mod_cast (hf.mono hcard_le).trans (hf.natCast_mul_le m S)

/-- Strong Cesàro convergence implies statistical convergence in any pseudo-metric space. -/
theorem IsStrongCesaroConv.isStatisticallyConvergentTo {x : ℕ → Y} {L : Y}
    (hx : IsStrongCesaroConv x L) : Filter.IsStatisticallyConvergentTo x L :=
  isModulusStatConv_id_iff.mp
    ((isModulusCesaroConv_id_iff.mpr hx).isModulusStatConv Filter.isModulusFunction_id)

end PseudoMetric

/-! ### Uniform integrability and Khan–Orhan characterizations -/

section UniformIntegrability

variable {Y : Type*} [SeminormedAddCommGroup Y]

/-- A sequence `x : ℕ → Y` in a seminormed additive commutative group is *uniformly integrable*
(Khan–Orhan 2010) if
$\lim_{c \to \infty} \sup_{n \ge 1} \frac{1}{n} \sum_{1 \le k \le n,\, \|x_k\| \ge c} \|x_k\| = 0$,
formulated in `ℝ≥0∞` so the supremum over `n ≥ 1` never collapses an unbounded set to `0`. -/
def IsUniformlyIntegrable (x : ℕ → Y) : Prop :=
  Filter.Tendsto
    (fun c : ℝ ↦ ⨆ (n : ℕ) (_ : 1 ≤ n),
      ENNReal.ofReal ((∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k‖), ‖x k‖) / (n : ℝ)))
    Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsUniformlyIntegrable`. -/
lemma isUniformlyIntegrable_def (x : ℕ → Y) :
    IsUniformlyIntegrable x =
      Filter.Tendsto
        (fun c : ℝ ↦ ⨆ (n : ℕ) (_ : 1 ≤ n),
          ENNReal.ofReal ((∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k‖), ‖x k‖) / (n : ℝ)))
        Filter.atTop (𝓝 0) := rfl

/-- Real-valued $\varepsilon$-$c$ characterization of `IsUniformlyIntegrable`. -/
theorem isUniformlyIntegrable_iff_forall_pos {x : ℕ → Y} :
    IsUniformlyIntegrable x ↔
      ∀ ε > 0, ∀ᶠ c : ℝ in Filter.atTop, ∀ n : ℕ, 1 ≤ n →
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k‖), ‖x k‖) / (n : ℝ) < ε := by
  rw [isUniformlyIntegrable_def, ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    refine (h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))).mono
      fun c hc n hn ↦ ?_
    have hle := (le_iSup₂ (f := fun (n : ℕ) (_ : 1 ≤ n) ↦
      ENNReal.ofReal ((∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k‖), ‖x k‖) / (n : ℝ)))
      n hn).trans hc
    linarith [(ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp hle]
  · intro h δ hδ
    let ε : ℝ := (min δ 1).toReal / 2
    have hmin_ne_top : min δ 1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1)
    have hε_pos : 0 < ε := half_pos (ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne' hmin_ne_top)
    refine (h ε hε_pos).mono fun c hc ↦ iSup₂_le fun n hn ↦ ?_
    exact (ENNReal.ofReal_le_ofReal (hc n hn).le).trans
      ((ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans
        ((ENNReal.ofReal_toReal hmin_ne_top).le.trans (min_le_left δ 1)))

/-- Every norm-bounded sequence on `{k : ℕ | 1 ≤ k}` is uniformly integrable. -/
theorem IsUniformlyIntegrable.of_bounded {x : ℕ → Y}
    (hbdd : ∃ M : ℝ, ∀ k : ℕ, 1 ≤ k → ‖x k‖ ≤ M) : IsUniformlyIntegrable x := by
  obtain ⟨M, hM⟩ := hbdd
  rw [isUniformlyIntegrable_iff_forall_pos]
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with c hc n _
  have hfilt : (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k‖) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k hk ↦ by linarith [hM k (Finset.mem_Icc.mp hk).1]
  rw [hfilt, Finset.sum_empty, zero_div]; exact hε

/-- Every constant sequence in a seminormed group is uniformly integrable. -/
theorem isUniformlyIntegrable_const (L : Y) : IsUniformlyIntegrable (fun _ : ℕ ↦ L) :=
  IsUniformlyIntegrable.of_bounded ⟨‖L‖, fun _ _ ↦ le_rfl⟩

/-- Uniform integrability is invariant under subtracting any constant vector `L : Y`. -/
theorem IsUniformlyIntegrable.sub_const {x : ℕ → Y} (hx : IsUniformlyIntegrable x) (L : Y) :
    IsUniformlyIntegrable (fun k ↦ x k - L) := by
  rw [isUniformlyIntegrable_iff_forall_pos] at hx ⊢
  intro ε hε
  obtain ⟨C₀, hC₀⟩ := Filter.eventually_atTop.mp (hx (ε / 2) (half_pos hε))
  refine Filter.eventually_atTop.mpr ⟨max (2 * ‖L‖) (2 * C₀), fun c hc n hn ↦ ?_⟩
  have hcL : 2 * ‖L‖ ≤ c := (le_max_left _ _).trans hc
  have hcC : C₀ ≤ c / 2 := by linarith [(le_max_right (2 * ‖L‖) (2 * C₀)).trans hc]
  have hsum_le : ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), ‖x k - L‖ ≤
      2 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c / 2 ≤ ‖x k‖), ‖x k‖ := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), ‖x k - L‖
        ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), 2 * ‖x k‖ :=
          Finset.sum_le_sum fun k hk ↦ by
            linarith [(Finset.mem_filter.mp hk).2, norm_sub_le (x k) L]
      _ ≤ ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c / 2 ≤ ‖x k‖), 2 * ‖x k‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hk).1, by
              linarith [(Finset.mem_filter.mp hk).2, norm_sub_le (x k) L]⟩)
            fun _ _ _ ↦ by positivity
  calc (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), ‖x k - L‖) / (n : ℝ)
      ≤ 2 * ((∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c / 2 ≤ ‖x k‖), ‖x k‖) / (n : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg n)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left (hC₀ (c / 2) hcC n hn) two_pos
    _ = ε := mul_div_cancel₀ ε two_ne_zero

/-- Uniform integrability is invariant under adding any constant vector `L : Y`. -/
theorem IsUniformlyIntegrable.add_const {x : ℕ → Y} (hx : IsUniformlyIntegrable x) (L : Y) :
    IsUniformlyIntegrable (fun k ↦ x k + L) := by
  simpa only [sub_neg_eq_add] using hx.sub_const (-L)

/-- The unbounded real sequence `k ↦ (k : ℝ)` is not uniformly integrable. -/
theorem not_isUniformlyIntegrable_natCast :
    ¬ IsUniformlyIntegrable (fun k : ℕ ↦ (k : ℝ)) := by
  intro hui
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp
    (isUniformlyIntegrable_iff_forall_pos.mp hui (1 / 2) (by norm_num))
  let n : ℕ := max 1 ⌈C⌉₊
  have hn1 : 1 ≤ n := le_max_left 1 ⌈C⌉₊
  have hCn : C ≤ (n : ℝ) := (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_right 1 ⌈C⌉₊))
  have hlt := hC (n : ℝ) hCn n hn1
  let s : Finset ℕ := (Finset.Icc 1 n).filter (fun k : ℕ ↦ (n : ℝ) ≤ ‖(k : ℝ)‖)
  have hmem : n ∈ s := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn1, le_rfl⟩, by simp⟩
  have hsingle : (n : ℝ) ≤ ∑ k ∈ s, ‖(k : ℝ)‖ := by
    calc (n : ℝ) = ‖(n : ℝ)‖ := (Real.norm_of_nonneg (Nat.cast_nonneg n)).symm
      _ ≤ ∑ k ∈ s, ‖(k : ℝ)‖ :=
          Finset.single_le_sum (f := fun k : ℕ ↦ ‖(k : ℝ)‖) (fun _ _ ↦ norm_nonneg _) hmem
  have hge1 : 1 ≤ (∑ k ∈ s, ‖(k : ℝ)‖) / (n : ℝ) := (one_le_div (Nat.cast_pos.mpr hn1)).mpr hsingle
  change (∑ k ∈ s, ‖(k : ℝ)‖) / (n : ℝ) < 1 / 2 at hlt
  linarith

/-- Every strong Cesàro convergent sequence in a seminormed group is uniformly integrable. -/
theorem IsStrongCesaroConv.isUniformlyIntegrable {x : ℕ → Y} {L : Y}
    (hx : IsStrongCesaroConv x L) : IsUniformlyIntegrable x := by
  suffices hui_sub : IsUniformlyIntegrable (fun k ↦ x k - L) by
    simpa only [sub_add_cancel] using hui_sub.add_const L
  rw [isUniformlyIntegrable_iff_forall_pos]
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (isStrongCesaroConv_iff.mp hx) ε hε)
  refine Filter.eventually_atTop.mpr ⟨1 + ∑ k ∈ Finset.Icc 1 N, ‖x k - L‖, fun c hc n hn ↦ ?_⟩
  rcases lt_or_ge n N with hlt | hge
  · have hfilt : (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk
      have hkN : k ∈ Finset.Icc 1 N :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hlt.le⟩
      have hk_le : ‖x k - L‖ ≤ ∑ j ∈ Finset.Icc 1 N, ‖x j - L‖ :=
        Finset.single_le_sum (f := fun j : ℕ ↦ ‖x j - L‖) (fun _ _ ↦ norm_nonneg _) hkN
      linarith
    rw [hfilt, Finset.sum_empty, zero_div]; exact hε
  · have hsub : ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), ‖x k - L‖ ≤
        ∑ k ∈ Finset.Icc 1 n, dist (x k) L := by
      simpa only [dist_eq_norm] using
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
    have hlt_N := hN n hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt_N
    exact (div_le_div_of_nonneg_right hsub (Nat.cast_nonneg n)).trans_lt hlt_N

/-- For any modulus function `f`, every $f$-strong Cesàro convergent sequence in a seminormed group
is uniformly integrable. -/
theorem IsModulusCesaroConv.isUniformlyIntegrable {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    {x : ℕ → Y} {L : Y} (hx : IsModulusCesaroConv f x L) : IsUniformlyIntegrable x :=
  (hx.isStrongCesaroConv hf).isUniformlyIntegrable

/-- **Khan–Orhan Theorem** (2010): every statistically convergent and uniformly integrable sequence
in a seminormed group is strong Cesàro convergent to the same limit. -/
theorem isStrongCesaroConv_of_isStatisticallyConvergentTo_of_isUniformlyIntegrable
    {x : ℕ → Y} {L : Y} (hstat : Filter.IsStatisticallyConvergentTo x L)
    (hui : IsUniformlyIntegrable x) : IsStrongCesaroConv x L := by
  classical
  rw [isStrongCesaroConv_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.mp
    (isUniformlyIntegrable_iff_forall_pos.mp (hui.sub_const L) (ε / 3) (by positivity))
  let c : ℝ := max C 1
  have hc_pos : 0 < c := lt_of_lt_of_le one_pos (le_max_right C 1)
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := by positivity
  have hd_zero : Filter.Tendsto
      (fun n : ℕ ↦ (Dynamics.prefixCardIcc {k : ℕ | δ ≤ dist (x k) L} n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 0) :=
    Order.Ideal.mem_statisticalIdeal_iff_tendsto_prefixCardIcc.mp
      ((Filter.isStatisticallyConvergentTo_iff_mem_statisticalIdeal.mp hstat) δ hδ_pos)
  have hmid_zero : Filter.Tendsto
      (fun n : ℕ ↦ c * ((Dynamics.prefixCardIcc {k : ℕ | δ ≤ dist (x k) L} n : ℝ) / (n : ℝ)))
      Filter.atTop (𝓝 0) := by simpa only [mul_zero] using hd_zero.const_mul c
  filter_upwards [Filter.eventually_ge_atTop 1,
    hmid_zero.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with n hn hmid
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpt : ∀ k ∈ Finset.Icc 1 n, dist (x k) L ≤
      δ + (if δ ≤ dist (x k) L then c else 0) +
        (if c ≤ ‖x k - L‖ then ‖x k - L‖ else 0) := fun k _ ↦ by
    rw [← dist_eq_norm]; split_ifs <;> linarith [hδ_pos, hc_pos, @dist_nonneg _ _ (x k) L]
  have hsum_le : ∑ k ∈ Finset.Icc 1 n, dist (x k) L ≤
      (n : ℝ) * δ + c * (Dynamics.prefixCardIcc {k : ℕ | δ ≤ dist (x k) L} n : ℝ) +
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), ‖x k - L‖ := by
    calc ∑ k ∈ Finset.Icc 1 n, dist (x k) L
        ≤ ∑ k ∈ Finset.Icc 1 n, (δ + (if δ ≤ dist (x k) L then c else 0) +
            (if c ≤ ‖x k - L‖ then ‖x k - L‖ else 0)) := Finset.sum_le_sum hpt
      _ = (∑ _ ∈ Finset.Icc 1 n, δ) +
            (∑ k ∈ Finset.Icc 1 n, if δ ≤ dist (x k) L then c else 0) +
            (∑ k ∈ Finset.Icc 1 n, if c ≤ ‖x k - L‖ then ‖x k - L‖ else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = (n : ℝ) * δ + c * (Dynamics.prefixCardIcc {k : ℕ | δ ≤ dist (x k) L} n : ℝ) +
            ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), ‖x k - L‖ := by
          have h1 : ∑ _ ∈ Finset.Icc 1 n, δ = (n : ℝ) * δ := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          have h2 : (∑ k ∈ Finset.Icc 1 n, if δ ≤ dist (x k) L then c else 0) =
              c * (Dynamics.prefixCardIcc {k : ℕ | δ ≤ dist (x k) L} n : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            congr 1
            exact_mod_cast (Dynamics.prefixCardIcc_eq_card_filter
              {k : ℕ | δ ≤ dist (x k) L} n).symm
          rw [h1, h2, ← Finset.sum_filter]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hdiv : (∑ k ∈ Finset.Icc 1 n, dist (x k) L) / (n : ℝ) ≤
      δ + c * ((Dynamics.prefixCardIcc {k : ℕ | δ ≤ dist (x k) L} n : ℝ) / (n : ℝ)) +
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), ‖x k - L‖) / (n : ℝ) := by
    refine (div_le_div_of_nonneg_right hsum_le hn_pos.le).trans_eq ?_
    field_simp [hn_pos.ne']
  have htail : (∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ c ≤ ‖x k - L‖), ‖x k - L‖) / (n : ℝ) <
      ε / 3 := hC c (le_max_left C 1) n hn
  dsimp [δ] at hdiv; linarith

/-- **León-Saavedra–Listán-García–Pérez Fernández–Romero de la Rosa Theorem** (2019): for any
compatible modulus function `f`, every $f$-statistically convergent and uniformly integrable
sequence in a seminormed group is $f$-strong Cesàro convergent to the same limit. -/
theorem IsCompatibleModulus.isModulusCesaroConv_of_isModulusStatConv_of_isUniformlyIntegrable
    {f : ℝ≥0 → ℝ≥0} (hf : IsCompatibleModulus f) {x : ℕ → Y} {L : Y}
    (hstat : IsModulusStatConv f x L) (hui : IsUniformlyIntegrable x) :
    IsModulusCesaroConv f x L :=
  hf.isModulusCesaroConv_iff_isStrongCesaroConv.mpr
    (isStrongCesaroConv_of_isStatisticallyConvergentTo_of_isUniformlyIntegrable
      (hstat.isStatisticallyConvergentTo hf.isModulusFunction) hui)

end UniformIntegrability

end ModulatedSummability

end Papers.arxiv_2307_02221
