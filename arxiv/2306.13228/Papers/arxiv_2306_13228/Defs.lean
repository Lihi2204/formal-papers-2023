module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_13228.DelayCosine

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Delay Differential Equation Carriers, Essential Suprema, Semicycles, and Myshkis Scaling

Carathéodory solution, oscillation, and semicycle predicates for $x''(t) + p(t) x(t - \tau(t)) = 0$
($t \ge s$) under standard Lean axioms, with $L^\infty$ essential-supremum APIs, Volterra integral
identities, Myshkis time-scaling invariance, and autonomous delay-cosine instantiation.

## Source correspondence (`main.tex`, `arXiv:2306.13228v1`)
- `main.tex:112–135`, `\label{2.41}`: `maxDelay`, `IsDelayEqSolFrom`, `IsDelayEqSolOnIcc`,
  `IsOscillatoryFrom`, `IsSemicycleFrom`.
- `main.tex:340–362`, `\label{7.04}`, `\label{Lemma3.32}`: `essSup_abs_scale`, `maxDelay_scale`,
  `IsDelayEqSolFrom.comp_mul_left`.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### Essential-supremum helpers and tail maximum delay -/

local instance instNeZeroVolumeRestrictIci (s : ℝ) : NeZero (volume.restrict (Ici s)) :=
  ⟨fun h ↦ ENNReal.top_ne_zero <| by
    simpa [Measure.restrict_apply_univ, Real.volume_Ici] using congrArg (· univ) h⟩
private lemma isCoboundedUnder_ae_of_nonneg {μ : Measure ℝ} [NeZero μ] {f : ℝ → ℝ}
    (hf : ∀ᵐ t ∂μ, 0 ≤ f t) : IsCoboundedUnder (· ≤ ·) (ae μ) f := by
  refine ⟨0, fun a (ha : ∀ᵐ t ∂μ, f t ≤ a) ↦ ?_⟩; have := ae_neBot.mpr (NeZero.ne μ)
  obtain ⟨t, ht0, hta⟩ := (hf.and ha).exists; exact ht0.trans hta
private lemma isBoundedUnder_ae_abs_of_memLp_top {f : ℝ → ℝ} (hf : MemLp f ⊤ volume) :
    IsBoundedUnder (· ≤ ·) (ae volume) (fun t ↦ |f t|) := by
  have hlt : eLpNormEssSup f volume < ⊤ := by
    have h := hf.eLpNorm_lt_top; rwa [eLpNorm_exponent_top hf.aestronglyMeasurable] at h
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt; rw [eventually_map] at hC
  exact ⟨(C : ℝ), eventually_map.mpr (hC.mono fun _ ht ↦ by exact_mod_cast ht)⟩
private lemma isBoundedUnder_restrict_of_memLp_top {f : ℝ → ℝ} (hf : MemLp f ⊤ volume)
    (A : Set ℝ) : IsBoundedUnder (· ≤ ·) (ae (volume.restrict A)) f := by
  obtain ⟨C, hC⟩ := isBoundedUnder_ae_abs_of_memLp_top hf; rw [eventually_map] at hC
  exact ⟨C, eventually_map.mpr (ae_restrict_of_ae (hC.mono fun _ ht ↦ (le_abs_self _).trans ht))⟩
private lemma essSup_le_iff_of_nonneg {μ : Measure ℝ} [NeZero μ] {f : ℝ → ℝ} {M : ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_bdd : IsBoundedUnder (· ≤ ·) (ae μ) f) (hM : 0 ≤ M) :
    essSup f μ ≤ M ↔ ∀ᵐ t ∂μ, f t ≤ M := by
  rw [← ENNReal.ofReal_le_ofReal_iff hM,
    ENNReal.ofReal_essSup (isCoboundedUnder_ae_of_nonneg (.of_forall hf_nn)) hf_bdd]
  exact ⟨fun h ↦ (ENNReal.ae_le_essSup _).mono fun _ ht ↦
      (ENNReal.ofReal_le_ofReal_iff hM).mp (ht.trans h),
    fun h ↦ essSup_le_of_ae_le _ (h.mono fun _ ht ↦ ENNReal.ofReal_le_ofReal ht)⟩
private lemma essSup_affine_scale {f : ℝ → ℝ} {c k a : ℝ} (hc : 0 < c) (hk : 0 < k)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hpre_set : (fun t ↦ k * t + a) ⁻¹' B = A) :
    essSup (fun t ↦ c * f (k * t + a)) (volume.restrict A) = c * essSup f (volume.restrict B) := by
  simp only [essSup_eq_sInf, ← smul_eq_mul (a := c), ← Real.sInf_smul_of_nonneg hc.le]
  congr 1; ext r; simp only [mem_ofPred_eq, Set.mem_smul_set]
  have hvol (d : ℝ) : (volume.restrict A) {t | c * d < c * f (k * t + a)} = 0 ↔
      (volume.restrict B) {u | d < f u} = 0 := by
    rw [Measure.restrict_apply' hA, Measure.restrict_apply' hB]
    have hset : (fun t ↦ a + k • t) ⁻¹' ({u | d < f u} ∩ B) =
        {t | c * d < c * f (k * t + a)} ∩ A := by
      rw [preimage_inter]; congr 1
      · ext t; simp only [mem_preimage, mem_ofPred_eq, smul_eq_mul, add_comm a]
        exact ⟨fun h ↦ mul_lt_mul_of_pos_left h hc, fun h ↦ lt_of_mul_lt_mul_left h hc.le⟩
      · simpa [smul_eq_mul, add_comm a] using hpre_set
    have hm := Measure.addHaar_preimage_add_smul (μ := volume) a hk.ne' ({u | d < f u} ∩ B)
    rw [hset, Module.finrank_self ℝ, pow_one] at hm
    rw [hm, mul_eq_zero, or_iff_right
      (ENNReal.ofReal_ne_zero_iff.mpr (abs_pos.mpr (inv_ne_zero hk.ne')))]
  exact ⟨fun hr ↦ ⟨r / c, (hvol (r / c)).mp (by rwa [mul_div_cancel₀ _ hc.ne']),
    mul_div_cancel₀ _ hc.ne'⟩, by rintro ⟨d, hd, rfl⟩; exact (hvol d).mpr hd⟩

section EssSupAPI
variable {p τ T : ℝ → ℝ} {s s₁ s₂ c k Δ M : ℝ}
/-- Tail maximum delay $\tau_m(s) = \mathrm{ess\,sup}_{t \ge s} \tau(t)$ on $[s, +\infty)$. -/
noncomputable def maxDelay (τ : ℝ → ℝ) (s : ℝ) : ℝ :=
  essSup τ (MeasureTheory.volume.restrict (Set.Ici s))
/-- Explicit unfolding of `maxDelay` as the essential supremum on $[s, +\infty)$. -/
theorem maxDelay_def (τ : ℝ → ℝ) (s : ℝ) :
    maxDelay τ s = essSup τ (volume.restrict (Ici s)) := by rfl
/-- Under `MemLp τ ⊤ volume` and `0 ≤ τ`, `maxDelay τ s` is nonnegative. -/
theorem maxDelay_nonneg (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t) (s : ℝ) :
    0 ≤ maxDelay τ s := by
  have := ae_neBot.mpr (NeZero.ne (volume.restrict (Ici s)))
  obtain ⟨t, ht⟩ := (ae_le_essSup (isBoundedUnder_restrict_of_memLp_top hτ_lp (Ici s))).exists
  exact (hτ_nn t).trans ht
/-- Almost everywhere on $[s, +\infty)$, $\tau(t) \le \mathrm{maxDelay}\,\tau\,s$. -/
theorem ae_le_maxDelay (hτ_lp : MemLp τ ⊤ volume) (s : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ici s), τ t ≤ maxDelay τ s :=
  ae_le_essSup (isBoundedUnder_restrict_of_memLp_top hτ_lp (Ici s))
/-- Characterization of upper bounds `maxDelay τ s ≤ Δ` for `0 ≤ Δ`. -/
theorem maxDelay_le_iff (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t) (hΔ : 0 ≤ Δ) :
    maxDelay τ s ≤ Δ ↔ ∀ᵐ t ∂volume.restrict (Ici s), τ t ≤ Δ :=
  essSup_le_iff_of_nonneg hτ_nn (isBoundedUnder_restrict_of_memLp_top hτ_lp (Ici s)) hΔ
/-- `maxDelay τ s = 0` holds if and only if $\tau = 0$ almost everywhere on $[s, +\infty)$. -/
theorem maxDelay_eq_zero_iff (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t) (s : ℝ) :
    maxDelay τ s = 0 ↔ ∀ᵐ t ∂volume.restrict (Ici s), τ t = 0 := by
  rw [le_antisymm_iff, and_iff_left (maxDelay_nonneg hτ_lp hτ_nn s),
    maxDelay_le_iff hτ_lp hτ_nn le_rfl]
  exact ⟨fun h ↦ h.mono fun t ht ↦ le_antisymm ht (hτ_nn t), fun h ↦ h.mono fun _ ht ↦ ht.le⟩
/-- Monotonicity in the starting time: `s₁ ≤ s₂` implies `maxDelay τ s₂ ≤ maxDelay τ s₁`. -/
theorem maxDelay_anti (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t) (hs : s₁ ≤ s₂) :
    maxDelay τ s₂ ≤ maxDelay τ s₁ :=
  essSup_mono_measure' (Measure.restrict_mono (Ici_subset_Ici.mpr hs) le_rfl)
    (isCoboundedUnder_ae_of_nonneg (.of_forall hτ_nn))
    (isBoundedUnder_restrict_of_memLp_top hτ_lp (Ici s₁))
/-- Almost-everywhere comparison of delays on $[s, +\infty)$ transfers to `maxDelay`. -/
theorem maxDelay_mono_ae (hτ_nn : ∀ t, 0 ≤ τ t) (hT_lp : MemLp T ⊤ volume)
    (h : ∀ᵐ t ∂volume.restrict (Ici s), τ t ≤ T t) : maxDelay τ s ≤ maxDelay T s :=
  essSup_mono_ae h (isCoboundedUnder_ae_of_nonneg (.of_forall hτ_nn))
    (isBoundedUnder_restrict_of_memLp_top hT_lp (Ici s))
/-- The tail maximum delay of a nonnegative constant delay `c` equals `c`. -/
theorem maxDelay_const (hc : 0 ≤ c) (s : ℝ) : maxDelay (fun _ ↦ c) s = c :=
  le_antisymm
    ((maxDelay_le_iff (memLp_top_const c) (fun _ ↦ hc) hc).mpr (.of_forall fun _ ↦ le_rfl))
    (by rw [maxDelay_def, essSup_const'])
/-- Time-translation identity for `maxDelay`. -/
theorem maxDelay_shift (τ : ℝ → ℝ) (a s : ℝ) :
    maxDelay (fun t ↦ τ (t + a)) s = maxDelay τ (s + a) := by
  simpa [maxDelay_def, one_mul] using essSup_affine_scale (f := τ) (c := 1) (k := 1) (a := a)
    zero_lt_one zero_lt_one measurableSet_Ici measurableSet_Ici (by ext t; simp)
/-- Myshkis time-scaling identity for `maxDelay` when $k > 0$. -/
theorem maxDelay_scale (τ : ℝ → ℝ) (hk : 0 < k) (s : ℝ) :
    maxDelay (fun t ↦ (1 / k) * τ (k * t)) (s / k) = (1 / k) * maxDelay τ s := by
  simpa [maxDelay_def, add_zero] using essSup_affine_scale (f := τ) (c := 1 / k) (k := k) (a := 0)
    (one_div_pos.mpr hk) hk measurableSet_Ici measurableSet_Ici (by ext t; simp [div_le_iff₀' hk])

/-- $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)| \ge 0$ for every $p \in L^\infty(\mathbb{R})$. -/
theorem essSup_abs_nonneg (hp : MemLp p ⊤ volume) : 0 ≤ essSup (fun t ↦ |p t|) volume := by
  have : (ae (volume : Measure ℝ)).NeBot := ae_neBot.mpr (NeZero.ne _)
  obtain ⟨t, ht⟩ := (ae_le_essSup (isBoundedUnder_ae_abs_of_memLp_top hp)).exists
  exact (abs_nonneg (p t)).trans ht
/-- Almost everywhere on $\mathbb{R}$, $|p(t)| \le \mathrm{ess\,sup} |p|$. -/
theorem ae_abs_le_essSup (hp : MemLp p ⊤ volume) :
    ∀ᵐ t ∂volume, |p t| ≤ essSup (fun t ↦ |p t|) volume :=
  ae_le_essSup (isBoundedUnder_ae_abs_of_memLp_top hp)
/-- Characterization of upper bounds $\mathrm{ess\,sup} |p| \le M$ for $M \ge 0$. -/
theorem essSup_abs_le_iff (hp : MemLp p ⊤ volume) (hM : 0 ≤ M) :
    essSup (fun t ↦ |p t|) volume ≤ M ↔ ∀ᵐ t ∂volume, |p t| ≤ M :=
  essSup_le_iff_of_nonneg (fun t ↦ abs_nonneg (p t)) (isBoundedUnder_ae_abs_of_memLp_top hp) hM
/-- $\mathrm{ess\,sup} |p| = 0$ if and only if $p = 0$ almost everywhere on $\mathbb{R}$. -/
theorem essSup_abs_eq_zero_iff (hp : MemLp p ⊤ volume) :
    essSup (fun t ↦ |p t|) volume = 0 ↔ ∀ᵐ t ∂volume, p t = 0 := by
  rw [le_antisymm_iff, and_iff_left (essSup_abs_nonneg hp), essSup_abs_le_iff hp le_rfl]
  exact ⟨fun h ↦ h.mono fun _ ht ↦ abs_nonpos_iff.mp ht, fun h ↦ h.mono fun _ ht ↦ by simp [ht]⟩
/-- The essential supremum of a constant $|c|$ on $\mathbb{R}$ equals $|c|$. -/
theorem essSup_abs_const (c : ℝ) : essSup (fun _ : ℝ ↦ |c|) volume = |c| := essSup_const' |c|
/-- Time-translation invariance of $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|$. -/
theorem essSup_abs_shift (p : ℝ → ℝ) (a : ℝ) :
    essSup (fun t ↦ |p (t + a)|) volume = essSup (fun t ↦ |p t|) volume := by
  simpa [Measure.restrict_univ, one_mul] using essSup_affine_scale (f := fun u ↦ |p u|)
    (c := 1) (k := 1) (a := a) zero_lt_one zero_lt_one .univ .univ rfl
/-- Myshkis quadratic scaling of $\mathrm{ess\,sup}_{t \in \mathbb{R}} |p(t)|$ for $k > 0$. -/
theorem essSup_abs_scale (p : ℝ → ℝ) (hk : 0 < k) :
    essSup (fun t ↦ |k ^ 2 * p (k * t)|) volume = k ^ 2 * essSup (fun t ↦ |p t|) volume := by
  simpa [Measure.restrict_univ, add_zero, abs_mul, abs_of_pos (sq_pos_of_pos hk)] using
    essSup_affine_scale (f := fun u ↦ |p u|) (c := k ^ 2) (k := k) (a := 0)
      (sq_pos_of_pos hk) hk .univ .univ rfl
end EssSupAPI

/-! ### Carathéodory solution predicates and regularity -/

/-- Carathéodory solution of $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[s, +\infty)$. -/
def IsDelayEqSolFrom (p τ x : ℝ → ℝ) (s : ℝ) : Prop :=
  MeasureTheory.MemLp p ⊤ MeasureTheory.volume ∧
  MeasureTheory.MemLp τ ⊤ MeasureTheory.volume ∧ (∀ t, 0 ≤ τ t) ∧
  (∀ b ≥ s - maxDelay τ s, AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b ∧
    AbsolutelyContinuousOnInterval (derivWithin x (Set.Ici (s - maxDelay τ s)))
      (s - maxDelay τ s) b) ∧
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici s),
    HasDerivAt (derivWithin x (Set.Ici (s - maxDelay τ s))) (-p t * x (t - τ t)) t

/-- Explicit definition of `IsDelayEqSolFrom`. -/
theorem isDelayEqSolFrom_def (p τ x : ℝ → ℝ) (s : ℝ) :
    IsDelayEqSolFrom p τ x s = (MemLp p ⊤ volume ∧ MemLp τ ⊤ volume ∧ (∀ t, 0 ≤ τ t) ∧
      (∀ b ≥ s - maxDelay τ s, AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b ∧
        AbsolutelyContinuousOnInterval (derivWithin x (Ici (s - maxDelay τ s)))
          (s - maxDelay τ s) b) ∧
      ∀ᵐ t ∂volume.restrict (Ici s),
        HasDerivAt (derivWithin x (Ici (s - maxDelay τ s))) (-p t * x (t - τ t)) t) := by rfl
/-- Simp characterization of `IsDelayEqSolFrom`. -/
@[simp, grind =]
theorem isDelayEqSolFrom_iff (p τ x : ℝ → ℝ) (s : ℝ) :
    IsDelayEqSolFrom p τ x s ↔ MemLp p ⊤ volume ∧ MemLp τ ⊤ volume ∧ (∀ t, 0 ≤ τ t) ∧
      (∀ b ≥ s - maxDelay τ s, AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b ∧
        AbsolutelyContinuousOnInterval (derivWithin x (Ici (s - maxDelay τ s)))
          (s - maxDelay τ s) b) ∧
      ∀ᵐ t ∂volume.restrict (Ici s),
        HasDerivAt (derivWithin x (Ici (s - maxDelay τ s))) (-p t * x (t - τ t)) t := by rfl

/-- Carathéodory solution of $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[s, b]$ ($s \le b$). -/
def IsDelayEqSolOnIcc (p τ x : ℝ → ℝ) (s b : ℝ) : Prop :=
  s ≤ b ∧ MeasureTheory.MemLp p ⊤ MeasureTheory.volume ∧
  MeasureTheory.MemLp τ ⊤ MeasureTheory.volume ∧ (∀ t, 0 ≤ τ t) ∧
  AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b ∧
  AbsolutelyContinuousOnInterval (derivWithin x (Set.Ici (s - maxDelay τ s)))
    (s - maxDelay τ s) b ∧
  ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc s b),
    HasDerivAt (derivWithin x (Set.Ici (s - maxDelay τ s))) (-p t * x (t - τ t)) t

/-- Explicit definition of `IsDelayEqSolOnIcc`. -/
theorem isDelayEqSolOnIcc_def (p τ x : ℝ → ℝ) (s b : ℝ) :
    IsDelayEqSolOnIcc p τ x s b = (s ≤ b ∧ MemLp p ⊤ volume ∧ MemLp τ ⊤ volume ∧
      (∀ t, 0 ≤ τ t) ∧ AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b ∧
      AbsolutelyContinuousOnInterval (derivWithin x (Ici (s - maxDelay τ s)))
        (s - maxDelay τ s) b ∧
      ∀ᵐ t ∂volume.restrict (Icc s b),
        HasDerivAt (derivWithin x (Ici (s - maxDelay τ s))) (-p t * x (t - τ t)) t) := by rfl
/-- Simp characterization of `IsDelayEqSolOnIcc`. -/
@[simp, grind =]
theorem isDelayEqSolOnIcc_iff (p τ x : ℝ → ℝ) (s b : ℝ) :
    IsDelayEqSolOnIcc p τ x s b ↔ s ≤ b ∧ MemLp p ⊤ volume ∧ MemLp τ ⊤ volume ∧
      (∀ t, 0 ≤ τ t) ∧ AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b ∧
      AbsolutelyContinuousOnInterval (derivWithin x (Ici (s - maxDelay τ s)))
        (s - maxDelay τ s) b ∧
      ∀ᵐ t ∂volume.restrict (Icc s b),
        HasDerivAt (derivWithin x (Ici (s - maxDelay τ s))) (-p t * x (t - τ t)) t := by rfl

section SolAccessors
variable {p τ x : ℝ → ℝ} {s b : ℝ}
/-- Accessor for `MemLp p ⊤ volume` from `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.memLp_p (h : IsDelayEqSolFrom p τ x s) : MemLp p ⊤ volume := h.1
/-- Accessor for `MemLp τ ⊤ volume` from `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.memLp_delay (h : IsDelayEqSolFrom p τ x s) : MemLp τ ⊤ volume := h.2.1
/-- Accessor for `∀ t, 0 ≤ τ t` from `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.delay_nonneg (h : IsDelayEqSolFrom p τ x s) : ∀ t, 0 ≤ τ t := h.2.2.1
/-- Accessor for local absolute continuity of `x` from `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.ac (h : IsDelayEqSolFrom p τ x s) (hb : s - maxDelay τ s ≤ b) :
    AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b := (h.2.2.2.1 b hb).1
/-- Accessor for local absolute continuity of `derivWithin x` from `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.ac_deriv (h : IsDelayEqSolFrom p τ x s) (hb : s - maxDelay τ s ≤ b) :
    AbsolutelyContinuousOnInterval (derivWithin x (Ici (s - maxDelay τ s)))
      (s - maxDelay τ s) b := (h.2.2.2.1 b hb).2
/-- Accessor for the a.e. delay differential equation from `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.ae_hasDerivAt (h : IsDelayEqSolFrom p τ x s) :
    ∀ᵐ t ∂volume.restrict (Ici s),
      HasDerivAt (derivWithin x (Ici (s - maxDelay τ s))) (-p t * x (t - τ t)) t := h.2.2.2.2
/-- Accessor for `s ≤ b` from `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.le (h : IsDelayEqSolOnIcc p τ x s b) : s ≤ b := h.1
/-- Accessor for `MemLp p ⊤ volume` from `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.memLp_p (h : IsDelayEqSolOnIcc p τ x s b) : MemLp p ⊤ volume := h.2.1
/-- Accessor for `MemLp τ ⊤ volume` from `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.memLp_delay (h : IsDelayEqSolOnIcc p τ x s b) : MemLp τ ⊤ volume :=
  h.2.2.1
/-- Accessor for `∀ t, 0 ≤ τ t` from `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.delay_nonneg (h : IsDelayEqSolOnIcc p τ x s b) : ∀ t, 0 ≤ τ t :=
  h.2.2.2.1
/-- Accessor for `s - maxDelay τ s ≤ b` from `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.init_le_right (h : IsDelayEqSolOnIcc p τ x s b) : s - maxDelay τ s ≤ b :=
  (sub_le_self s (maxDelay_nonneg h.memLp_delay h.delay_nonneg s)).trans h.le
/-- Accessor for absolute continuity of `x` from `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.ac (h : IsDelayEqSolOnIcc p τ x s b) :
    AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b := h.2.2.2.2.1
/-- Accessor for absolute continuity of `derivWithin x` from `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.ac_deriv (h : IsDelayEqSolOnIcc p τ x s b) :
    AbsolutelyContinuousOnInterval (derivWithin x (Ici (s - maxDelay τ s)))
      (s - maxDelay τ s) b := h.2.2.2.2.2.1
/-- Accessor for the a.e. delay equation on `[s, b]` from `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.ae_hasDerivAt (h : IsDelayEqSolOnIcc p τ x s b) :
    ∀ᵐ t ∂volume.restrict (Icc s b),
      HasDerivAt (derivWithin x (Ici (s - maxDelay τ s))) (-p t * x (t - τ t)) t := h.2.2.2.2.2.2
/-- Restricting `IsDelayEqSolFrom` to `[s, b]` ($s \le b$) yields `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolFrom.isDelayEqSolOnIcc (h : IsDelayEqSolFrom p τ x s) (hsb : s ≤ b) :
    IsDelayEqSolOnIcc p τ x s b :=
  have hs0b := (sub_le_self s (maxDelay_nonneg h.memLp_delay h.delay_nonneg s)).trans hsb
  ⟨hsb, h.memLp_p, h.memLp_delay, h.delay_nonneg, h.ac hs0b, h.ac_deriv hs0b,
    ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self h.ae_hasDerivAt⟩
end SolAccessors

private lemma hasDerivWithinAt_Icc_of_ac_and_derivWithin {x : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hx' : ContinuousOn (derivWithin x (Ici a)) (Icc a b)) :
    ∀ t ∈ Icc a b, HasDerivWithinAt x (derivWithin x (Ici a) t) (Icc a b) t := fun t ht ↦ by
  let fc : C(Icc a b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hx'⟩
  have hf_cont : Continuous (IccExtend hab fc) := fc.continuous.Icc_extend'
  have h_eq : ∀ u ∈ Icc a b, x u = x a + ∫ r in a..u, IccExtend hab fc r := fun u hu ↦ by
    rcases hu.1.eq_or_lt with rfl | hau; · simp
    have h_sub := (hx.mono (by
      rw [uIcc_of_le hu.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hu.2)).integral_deriv_eq_sub
    have hcongr : ∀ᵐ r, r ∈ uIoc a u → deriv x r = IccExtend hab fc r := by
      filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ r : ℝ, r ≠ u)] with r _ hrm
      rw [uIoc_of_le hau.le] at hrm; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hrm.1)]
      exact (IccExtend_of_mem hab fc ⟨hrm.1.le, hrm.2.trans hu.2⟩).symm
    rw [intervalIntegral.integral_congr_ae hcongr] at h_sub; linarith
  have hd := (intervalIntegral.integral_hasStrictDerivAt_right (hf_cont.intervalIntegrable a t)
    (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt).hasDerivAt.const_add (x a)
  exact ((IccExtend_of_mem hab fc ht ▸ hd.hasDerivWithinAt).congr h_eq (h_eq t ht))

private lemma icc_mem_nhdsGE (a s t : ℝ) : Icc a (max s (t + 1)) ∈ 𝓝[Ici a] t :=
  mem_nhdsWithin.mpr ⟨Iio (max s (t + 1)), isOpen_Iio,
    (lt_add_one t).trans_le (le_max_right _ _), fun _ ⟨h1, h2⟩ ↦ ⟨h2, (mem_Iio.mp h1).le⟩⟩

section SolRegularity
variable {p τ x : ℝ → ℝ} {s b t : ℝ}
/-- Continuity of `x` on $[s - \tau_m(s), b]$ for `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.continuousOn (h : IsDelayEqSolOnIcc p τ x s b) :
    ContinuousOn x (Icc (s - maxDelay τ s) b) := by
  simpa [uIcc_of_le h.init_le_right] using h.ac.continuousOn
/-- Continuity of `derivWithin x (Ici (s - maxDelay τ s))` on $[s - \tau_m(s), b]$. -/
theorem IsDelayEqSolOnIcc.continuousOn_derivWithin (h : IsDelayEqSolOnIcc p τ x s b) :
    ContinuousOn (derivWithin x (Ici (s - maxDelay τ s))) (Icc (s - maxDelay τ s) b) := by
  simpa [uIcc_of_le h.init_le_right] using h.ac_deriv.continuousOn
/-- Within-interval derivative of `IsDelayEqSolOnIcc` on $[s - \tau_m(s), b]$. -/
theorem IsDelayEqSolOnIcc.hasDerivWithinAt (h : IsDelayEqSolOnIcc p τ x s b)
    (ht : t ∈ Icc (s - maxDelay τ s) b) :
    HasDerivWithinAt x (derivWithin x (Ici (s - maxDelay τ s)) t) (Icc (s - maxDelay τ s) b) t :=
  hasDerivWithinAt_Icc_of_ac_and_derivWithin h.init_le_right h.ac h.continuousOn_derivWithin t ht
/-- Two-sided differentiability of `x` on $(s - \tau_m(s), b)$ for `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.hasDerivAt_of_mem_Ioo (h : IsDelayEqSolOnIcc p τ x s b)
    (ht : t ∈ Ioo (s - maxDelay τ s) b) :
    HasDerivAt x (derivWithin x (Ici (s - maxDelay τ s)) t) t :=
  (h.hasDerivWithinAt (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
/-- Continuity of `x` on $[s - \tau_m(s), +\infty)$ for `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.continuousOn (h : IsDelayEqSolFrom p τ x s) :
    ContinuousOn x (Ici (s - maxDelay τ s)) := fun t ht ↦
  ((h.isDelayEqSolOnIcc (le_max_left s (t + 1))).continuousOn t
    ⟨ht, (lt_add_one t).le.trans (le_max_right _ _)⟩).mono_of_mem_nhdsWithin (icc_mem_nhdsGE _ _ _)
/-- Continuity of `derivWithin x (Ici (s - maxDelay τ s))` on $[s - \tau_m(s), +\infty)$. -/
theorem IsDelayEqSolFrom.continuousOn_derivWithin (h : IsDelayEqSolFrom p τ x s) :
    ContinuousOn (derivWithin x (Ici (s - maxDelay τ s))) (Ici (s - maxDelay τ s)) := fun t ht ↦
  ((h.isDelayEqSolOnIcc (le_max_left s (t + 1))).continuousOn_derivWithin t
    ⟨ht, (lt_add_one t).le.trans (le_max_right _ _)⟩).mono_of_mem_nhdsWithin (icc_mem_nhdsGE _ _ _)
/-- Right-ray derivative `derivWithin x (Ici (s - maxDelay τ s)) t` for $t \ge s - \tau_m(s)$. -/
theorem IsDelayEqSolFrom.hasDerivWithinAt (h : IsDelayEqSolFrom p τ x s)
    (ht : s - maxDelay τ s ≤ t) :
    HasDerivWithinAt x (derivWithin x (Ici (s - maxDelay τ s)) t) (Ici (s - maxDelay τ s)) t :=
  ((h.isDelayEqSolOnIcc (le_max_left s (t + 1))).hasDerivWithinAt
    ⟨ht, (lt_add_one t).le.trans (le_max_right _ _)⟩).mono_of_mem_nhdsWithin (icc_mem_nhdsGE _ _ _)
/-- Two-sided differentiability of `x` for all $t > s - \tau_m(s)$. -/
theorem IsDelayEqSolFrom.hasDerivAt_of_gt (h : IsDelayEqSolFrom p τ x s)
    (ht : s - maxDelay τ s < t) : HasDerivAt x (derivWithin x (Ici (s - maxDelay τ s)) t) t :=
  (h.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)
/-- For $t > s - \tau_m(s)$, `derivWithin x (Ici (s - maxDelay τ s)) t = deriv x t`. -/
theorem IsDelayEqSolFrom.derivWithin_eq_deriv_of_gt (h : IsDelayEqSolFrom p τ x s)
    (ht : s - maxDelay τ s < t) : derivWithin x (Ici (s - maxDelay τ s)) t = deriv x t :=
  (h.hasDerivAt_of_gt ht).deriv.symm

/-- Integrability of the delayed reaction term $r \mapsto p(r) x(r - \tau(r))$ on $[s, b]$. -/
theorem IsDelayEqSolOnIcc.integrableOn_mul_delay (h : IsDelayEqSolOnIcc p τ x s b) :
    IntegrableOn (fun r ↦ p r * x (r - τ r)) (Icc s b) volume := by
  let xc : C(Icc (s - maxDelay τ s) b, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp
    h.continuousOn⟩
  let x_ext : ℝ → ℝ := IccExtend h.init_le_right xc
  have hx_bdd : ∀ u, |x_ext u| ≤ ‖xc‖ := fun u ↦ by
    obtain ⟨y, hy⟩ := (IccExtend_range h.init_le_right xc ▸ mem_range_self u : x_ext u ∈ range xc)
    exact hy ▸ ContinuousMap.norm_coe_le_norm xc y
  have hae_eq : (fun r ↦ p r * x_ext (r - τ r)) =ᵐ[volume.restrict (Icc s b)]
      (fun r ↦ p r * x (r - τ r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc s b ⊆ Ici s)
        (ae_le_maxDelay h.memLp_delay s)] with r hr hτr
    have hmem : r - τ r ∈ Icc (s - maxDelay τ s) b :=
      ⟨by linarith [hr.1], by linarith [hr.2, h.delay_nonneg r]⟩
    simp only [x_ext, IccExtend_of_mem h.init_le_right xc hmem]; rfl
  have hx_cont : Continuous x_ext := xc.continuous.Icc_extend'
  refine ((integrableOn_const (C := essSup (fun u ↦ |p u|) volume * ‖xc‖)
    isCompact_Icc.measure_lt_top.ne).mono' (h.memLp_p.aestronglyMeasurable.restrict.mul
      ((hx_cont.measurable.comp_aemeasurable
        (aemeasurable_id.sub h.memLp_delay.aestronglyMeasurable.aemeasurable.restrict))
        |>.aestronglyMeasurable)) ?_).congr hae_eq
  filter_upwards [ae_restrict_of_ae (ae_abs_le_essSup h.memLp_p)] with r hpr
  simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul hpr (hx_bdd _) (abs_nonneg _) (essSup_abs_nonneg h.memLp_p)

/-- First-derivative integral equation on $[s, b]$ for `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.derivWithin_eq_sub_integral (h : IsDelayEqSolOnIcc p τ x s b)
    (ht : t ∈ Icc s b) :
    derivWithin x (Ici (s - maxDelay τ s)) t =
      derivWithin x (Ici (s - maxDelay τ s)) s - ∫ r in s..t, p r * x (r - τ r) := by
  have hs0s := sub_le_self s (maxDelay_nonneg h.memLp_delay h.delay_nonneg s)
  have hac_sb := h.ac_deriv.mono
    (by rw [uIcc_of_le h.le, uIcc_of_le h.init_le_right]; exact Icc_subset_Icc_left hs0s)
  have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    h.le h.integrableOn_mul_delay.neg).mp
    ⟨hac_sb, h.ae_hasDerivAt.mono fun r hr ↦ by simpa [neg_mul] using hr⟩ t ht
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at heq; linarith

/-- Position Volterra integral equation on $[s, b]$ for `IsDelayEqSolOnIcc`. -/
theorem IsDelayEqSolOnIcc.eq_add_mul_sub_integral (h : IsDelayEqSolOnIcc p τ x s b)
    (ht : t ∈ Icc s b) :
    x t = x s + derivWithin x (Ici (s - maxDelay τ s)) s * (t - s) -
      ∫ r in s..t, (t - r) * p r * x (r - τ r) := by
  set s₀ := s - maxDelay τ s; set x' := derivWithin x (Ici s₀)
  have hs0s := sub_le_self s (maxDelay_nonneg h.memLp_delay h.delay_nonneg s)
  have hsub_st : uIcc s t ⊆ uIcc s₀ b := by
    rw [uIcc_of_le ht.1, uIcc_of_le h.init_le_right]; exact Icc_subset_Icc hs0s ht.2
  have hx_diff : ∫ r in s..t, x' r = x t - x s := by
    rcases ht.1.eq_or_lt with rfl | hst; · simp
    have hcongr : ∀ᵐ r, r ∈ uIoc s t → x' r = deriv x r := by
      filter_upwards [(by simp [ae_iff, measure_singleton] : ∀ᵐ r : ℝ, r ≠ s)] with r _ hrm
      exact derivWithin_of_mem_nhds (Ici_mem_nhds (hs0s.trans_lt (uIoc_of_le hst.le ▸ hrm).1))
    rw [intervalIntegral.integral_congr_ae hcongr, (h.ac.mono hsub_st).integral_deriv_eq_sub]
  have hf_ac : AbsolutelyContinuousOnInterval (fun r ↦ t - r) s t :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
        show t - u - (t - v) = -(u - v) by ring, abs_neg]).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    (f' := fun _ ↦ -1) hf_ac (h.ac_deriv.mono hsub_st)
    (.of_forall fun r _ ↦ ((hasDerivAt_const r t).sub (hasDerivAt_id r)).congr_deriv (by ring))
    (by filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt] with r hr hrm
        exact hr ⟨(uIoc_of_le ht.1 ▸ hrm).1.le, (uIoc_of_le ht.1 ▸ hrm).2.trans ht.2⟩)
  have hlhs : (∫ r in s..t, (t - r) * (-p r * x (r - τ r))) =
      -(∫ r in s..t, (t - r) * p r * x (r - τ r)) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext r; ring
  rw [hlhs, show (∫ r in s..t, (-1 : ℝ) * x' r) = -(∫ r in s..t, x' r) by
    simp [intervalIntegral.integral_neg], sub_self, zero_mul, hx_diff] at hibp; linarith

/-- First-derivative integral equation on $[s, +\infty)$ for `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.derivWithin_eq_sub_integral (h : IsDelayEqSolFrom p τ x s) (ht : s ≤ t) :
    derivWithin x (Ici (s - maxDelay τ s)) t =
      derivWithin x (Ici (s - maxDelay τ s)) s - ∫ r in s..t, p r * x (r - τ r) :=
  (h.isDelayEqSolOnIcc ht).derivWithin_eq_sub_integral ⟨ht, le_rfl⟩
/-- Position Volterra integral equation on $[s, +\infty)$ for `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.eq_add_mul_sub_integral (h : IsDelayEqSolFrom p τ x s) (ht : s ≤ t) :
    x t = x s + derivWithin x (Ici (s - maxDelay τ s)) s * (t - s) -
      ∫ r in s..t, (t - r) * p r * x (r - τ r) :=
  (h.isDelayEqSolOnIcc ht).eq_add_mul_sub_integral ⟨ht, le_rfl⟩
end SolRegularity

/-! ### Algebra, shift, Myshkis scaling, and `delayCos` instantiation -/

private lemma ae_lt_of_restrict_Ici {s₀ s : ℝ} (hs : s₀ ≤ s) :
    ∀ᵐ t ∂volume.restrict (Ici s), s₀ < t := by
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ t : ℝ, t ≠ s)] with t ht hne
  exact hs.trans_lt (ht.lt_of_ne' hne)

private lemma eventuallyEq_of_eqOn_Ici {f g : ℝ → ℝ} {s₀ t : ℝ} (hst : s₀ < t)
    (hfg : EqOn f g (Ici s₀)) : f =ᶠ[𝓝 t] g := by
  filter_upwards [Ioi_mem_nhds hst] with u hu using hfg (mem_Ioi.mp hu).le

/-- Congruence of `IsDelayEqSolFrom` under equality on $[s - \tau_m(s), +\infty)$. -/
theorem IsDelayEqSolFrom.congr {p τ x y : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hxy : EqOn x y (Ici (s - maxDelay τ s))) :
    IsDelayEqSolFrom p τ y s := by
  set s₀ := s - maxDelay τ s
  have hderiv : EqOn (derivWithin x (Ici s₀)) (derivWithin y (Ici s₀)) (Ici s₀) :=
    fun t ht ↦ derivWithin_congr hxy (hxy ht)
  refine ⟨hx.memLp_p, hx.memLp_delay, hx.delay_nonneg, fun b hb ↦ ?_, ?_⟩
  · have hsub : uIcc s₀ b ⊆ Ici s₀ := uIcc_of_le hb ▸ Icc_subset_Ici_self
    exact ⟨(hx.ac hb).congr (hxy.mono hsub), (hx.ac_deriv hb).congr (hderiv.mono hsub)⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_lt_of_restrict_Ici (sub_le_self s (maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s)),
      ae_le_maxDelay hx.memLp_delay s, hx.ae_hasDerivAt] with t hts hlt hτt hd
    rw [← hxy (mem_Ici.mpr (by dsimp [s₀]; linarith [mem_Ici.mp hts, hτt]))]
    exact hd.congr_of_eventuallyEq (eventuallyEq_of_eqOn_Ici hlt hderiv.symm)

/-- Restricting the initial point forward from $s$ to $s' \ge s$ preserves `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.mono {p τ x : ℝ → ℝ} {s s' : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hss' : s ≤ s') : IsDelayEqSolFrom p τ x s' := by
  set s₀ := s - maxDelay τ s; set s₀' := s' - maxDelay τ s'
  have hs0_le : s₀ ≤ s₀' := by linarith [maxDelay_anti hx.memLp_delay hx.delay_nonneg hss']
  have hderiv : EqOn (derivWithin x (Ici s₀)) (derivWithin x (Ici s₀')) (Ici s₀') := fun t ht ↦
    (((hx.hasDerivWithinAt (hs0_le.trans ht)).mono
      (Ici_subset_Ici.mpr hs0_le)).derivWithin (uniqueDiffOn_Ici s₀' t ht)).symm
  refine ⟨hx.memLp_p, hx.memLp_delay, hx.delay_nonneg, fun b hb ↦ ?_, ?_⟩
  · have hb0 : s₀ ≤ b := hs0_le.trans hb
    have hsub : uIcc s₀' b ⊆ uIcc s₀ b := by
      rw [uIcc_of_le hb, uIcc_of_le hb0]; exact Icc_subset_Icc_left hs0_le
    exact ⟨(hx.ac hb0).mono hsub,
      ((hx.ac_deriv hb0).mono hsub).congr (uIcc_of_le hb ▸ hderiv.mono Icc_subset_Ici_self)⟩
  · filter_upwards [ae_lt_of_restrict_Ici
        (sub_le_self s' (maxDelay_nonneg hx.memLp_delay hx.delay_nonneg s')),
      ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr hss') hx.ae_hasDerivAt]
      with t hlt hd
    exact hd.congr_of_eventuallyEq (eventuallyEq_of_eqOn_Ici hlt hderiv.symm)

private lemma isDelayEqSolFrom_of_derivWithin {p τ x x' : ℝ → ℝ} {s : ℝ}
    (hp : MemLp p ⊤ volume) (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t)
    (hd : ∀ t ∈ Ici (s - maxDelay τ s), HasDerivWithinAt x (x' t) (Ici (s - maxDelay τ s)) t)
    (hac : ∀ b ≥ s - maxDelay τ s, AbsolutelyContinuousOnInterval x (s - maxDelay τ s) b ∧
      AbsolutelyContinuousOnInterval x' (s - maxDelay τ s) b)
    (hae : ∀ᵐ t ∂volume.restrict (Ici s), HasDerivAt x' (-p t * x (t - τ t)) t) :
    IsDelayEqSolFrom p τ x s := by
  set s₀ := s - maxDelay τ s
  have hderiv : ∀ t ∈ Ici s₀, derivWithin x (Ici s₀) t = x' t := fun t ht ↦
    (hd t ht).derivWithin (uniqueDiffOn_Ici s₀ t ht)
  refine ⟨hp, hτ_lp, hτ_nn, fun b hb ↦ ⟨(hac b hb).1,
    (hac b hb).2.congr fun u hu ↦ (hderiv u (uIcc_of_le hb ▸ hu).1).symm⟩, ?_⟩
  filter_upwards [ae_lt_of_restrict_Ici (sub_le_self s (maxDelay_nonneg hτ_lp hτ_nn s)), hae]
    with t hlt hdt
  exact hdt.congr_of_eventuallyEq (eventuallyEq_of_eqOn_Ici hlt hderiv)

private lemma isDelayEqSolFrom_comp_affine {p τ x : ℝ → ℝ} {s k a : ℝ} (hk : 0 < k)
    (hx : IsDelayEqSolFrom p τ x s) :
    IsDelayEqSolFrom (fun t ↦ k ^ 2 * p (k * t + a)) (fun t ↦ (1 / k) * τ (k * t + a))
      (fun t ↦ x (k * t + a)) ((s - a) / k) := by
  have hqmp : QuasiMeasurePreserving (fun t : ℝ ↦ k * t + a) volume volume := by
    simpa [add_comm a, smul_eq_mul] using Measure.quasiMeasurePreserving_add_smul volume a hk.ne'
  have hlp {g : ℝ → ℝ} (hg : MemLp g ⊤ volume) (c : ℝ) :
      MemLp (fun t ↦ c * g (k * t + a)) ⊤ volume :=
    (memLp_top_of_bound (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp) _
      (by simpa [Real.norm_eq_abs] using hqmp.ae (ae_abs_le_essSup hg))).const_mul c
  have hmax : maxDelay (fun t ↦ (1 / k) * τ (k * t + a)) ((s - a) / k) =
      (1 / k) * maxDelay τ s := by
    simpa [maxDelay_def] using essSup_affine_scale (f := τ) (c := 1 / k) (k := k) (a := a)
      (one_div_pos.mpr hk) hk measurableSet_Ici measurableSet_Ici (by ext t; simp [div_le_iff₀' hk])
  let s₀ := s - maxDelay τ s
  let s₀' := (s - a) / k - maxDelay (fun t ↦ (1 / k) * τ (k * t + a)) ((s - a) / k)
  have hs0' : s₀' = (s₀ - a) / k := by dsimp [s₀', s₀]; rw [hmax]; ring
  have hmap_s0 : ∀ u ∈ Ici s₀', k * u + a ∈ Ici s₀ := fun u hu ↦
    mem_Ici.mpr (by linarith [(div_le_iff₀' hk).mp (hs0' ▸ mem_Ici.mp hu)])
  refine isDelayEqSolFrom_of_derivWithin (x' := fun u ↦ k * derivWithin x (Ici s₀) (k * u + a))
    (hlp hx.memLp_p _) (hlp hx.memLp_delay _)
    (fun _ ↦ mul_nonneg (one_div_nonneg.mpr hk.le) (hx.delay_nonneg _))
    (fun t ht ↦ (((hx.hasDerivWithinAt (hmap_s0 t ht)).scomp t
      (((hasDerivAt_id t).const_mul k).add_const a).hasDerivWithinAt hmap_s0).congr_deriv
      (by ring)))
    (fun b hb ↦ by
      have hmaps : MapsTo (fun t : ℝ ↦ k * t + a) (uIcc s₀' b) (uIcc s₀ (k * b + a)) := by
        rw [uIcc_of_le hb, uIcc_of_le (hmap_s0 b hb)]
        exact fun u ⟨hu1, hu2⟩ ↦ ⟨hmap_s0 u hu1, by linarith [mul_le_mul_of_nonneg_left hu2 hk.le]⟩
      exact ⟨(hx.ac (hmap_s0 b hb)).comp_affine k a hmaps,
        ((hx.ac_deriv (hmap_s0 b hb)).comp_affine k a hmaps).const_mul k⟩) ?_
  have hm : Measurable (fun t : ℝ ↦ k * t + a) :=
    ((continuous_const.mul continuous_id).add continuous_const).measurable
  have hqmp_res : QuasiMeasurePreserving (fun t : ℝ ↦ k * t + a)
      (volume.restrict (Ici ((s - a) / k))) (volume.restrict (Ici s)) :=
    ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ by
      rw [Measure.restrict_apply hA] at hA0
      rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA),
        show (fun t ↦ k * t + a) ⁻¹' A ∩ Ici ((s - a) / k) =
          (fun t ↦ a + k • t) ⁻¹' (A ∩ Ici s) by ext t; simp [smul_eq_mul, add_comm a,
            div_le_iff₀' hk], Measure.addHaar_preimage_add_smul volume a hk.ne', hA0, mul_zero]⟩
  filter_upwards [hqmp_res.ae hx.ae_hasDerivAt] with t hd
  convert (hd.comp t (((hasDerivAt_id' t).const_mul k).add_const a)).const_mul k using 1
  · rfl
  · rw [show k * (t - (1 / k) * τ (k * t + a)) + a = k * t + a - τ (k * t + a) by
      field_simp [hk.ne']; ring]; ring

/-- Time-translation invariance of `IsDelayEqSolFrom` from $s$ to $s - a$. -/
theorem IsDelayEqSolFrom.shift {p τ x : ℝ → ℝ} {s : ℝ} (hx : IsDelayEqSolFrom p τ x s) (a : ℝ) :
    IsDelayEqSolFrom (fun t ↦ p (t + a)) (fun t ↦ τ (t + a)) (fun t ↦ x (t + a)) (s - a) := by
  simpa [one_mul, div_one] using isDelayEqSolFrom_comp_affine (k := 1) (a := a) zero_lt_one hx
/-- **Myshkis time-scaling invariance**: rescaling $t \mapsto kt$ ($k > 0$) maps solutions from $s$
to solutions from $s/k$ with $(p, \tau) \mapsto (k^2 p(k\cdot), \frac{1}{k}\tau(k\cdot))$. -/
theorem IsDelayEqSolFrom.comp_mul_left {p τ x : ℝ → ℝ} {s k : ℝ} (hk : 0 < k)
    (hx : IsDelayEqSolFrom p τ x s) :
    IsDelayEqSolFrom (fun t ↦ k ^ 2 * p (k * t)) (fun t ↦ (1 / k) * τ (k * t))
      (fun t ↦ x (k * t)) (s / k) := by
  simpa [add_zero, sub_zero] using isDelayEqSolFrom_comp_affine (k := k) (a := 0) hk hx

/-- Scalar multiplication of `IsDelayEqSolFrom` by $c \in \mathbb{R}$. -/
theorem IsDelayEqSolFrom.const_mul {p τ x : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (c : ℝ) : IsDelayEqSolFrom p τ (fun t ↦ c * x t) s :=
  isDelayEqSolFrom_of_derivWithin hx.memLp_p hx.memLp_delay hx.delay_nonneg
    (fun _ ht ↦ (hx.hasDerivWithinAt ht).const_mul c)
    (fun _ hb ↦ ⟨(hx.ac hb).const_mul c, (hx.ac_deriv hb).const_mul c⟩)
    (hx.ae_hasDerivAt.mono fun _ hd ↦ (hd.const_mul c).congr_deriv (by ring))
/-- Negation of a solution `IsDelayEqSolFrom`. -/
theorem IsDelayEqSolFrom.neg {p τ x : ℝ → ℝ} {s : ℝ} (hx : IsDelayEqSolFrom p τ x s) :
    IsDelayEqSolFrom p τ (fun t ↦ -x t) s := by simpa using hx.const_mul (-1)
/-- Pointwise sum of two solutions `IsDelayEqSolFrom` of the same equation. -/
theorem IsDelayEqSolFrom.add {p τ x y : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hy : IsDelayEqSolFrom p τ y s) :
    IsDelayEqSolFrom p τ (fun t ↦ x t + y t) s :=
  isDelayEqSolFrom_of_derivWithin hx.memLp_p hx.memLp_delay hx.delay_nonneg
    (fun _ ht ↦ (hx.hasDerivWithinAt ht).add (hy.hasDerivWithinAt ht))
    (fun _ hb ↦ ⟨(hx.ac hb).add (hy.ac hb), (hx.ac_deriv hb).add (hy.ac_deriv hb)⟩)
    ((hx.ae_hasDerivAt.and hy.ae_hasDerivAt).mono fun _ ⟨hdx, hdy⟩ ↦
      (hdx.add hdy).congr_deriv (by ring))
/-- Pointwise difference of two solutions `IsDelayEqSolFrom` of the same equation. -/
theorem IsDelayEqSolFrom.sub {p τ x y : ℝ → ℝ} {s : ℝ}
    (hx : IsDelayEqSolFrom p τ x s) (hy : IsDelayEqSolFrom p τ y s) :
    IsDelayEqSolFrom p τ (fun t ↦ x t - y t) s := by simpa [sub_eq_add_neg] using hx.add hy.neg

/-- The identically zero function solves $x''(t) + p(t) x(t - \tau(t)) = 0$ on $[s, +\infty)$. -/
theorem isDelayEqSolFrom_zero {p τ : ℝ → ℝ} (hp : MemLp p ⊤ volume)
    (hτ_lp : MemLp τ ⊤ volume) (hτ_nn : ∀ t, 0 ≤ τ t) (s : ℝ) :
    IsDelayEqSolFrom p τ (fun _ ↦ 0) s :=
  have hac0 : ∀ b, AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (0 : ℝ)) (s - maxDelay τ s) b :=
    fun _ ↦ (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  isDelayEqSolFrom_of_derivWithin hp hτ_lp hτ_nn (fun t _ ↦ hasDerivWithinAt_const t _ 0)
    (fun b _ ↦ ⟨hac0 b, hac0 b⟩) (.of_forall fun t ↦ by rw [mul_zero]; exact hasDerivAt_const t 0)

/-- `delayCos Δ` ($\Delta \ge 0$) solves $x''(t) + x(t - \Delta) = 0$ on $[0, +\infty)$. -/
theorem delayCos_isDelayEqSolFrom {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsDelayEqSolFrom (fun _ ↦ 1) (fun _ ↦ Δ) (delayCos Δ) 0 := by
  refine isDelayEqSolFrom_of_derivWithin (x' := delayCosDeriv Δ)
    (memLp_top_const 1) (memLp_top_const Δ) (fun _ ↦ hΔ)
    (fun t _ ↦ (hasDerivAt_delayCos hΔ t).hasDerivWithinAt)
    (fun b _ ↦ ⟨absolutelyContinuousOnInterval_delayCos hΔ _ b,
      absolutelyContinuousOnInterval_delayCosDeriv hΔ _ b⟩) ?_
  filter_upwards [ae_lt_of_restrict_Ici (le_rfl : (0 : ℝ) ≤ 0)] with t ht_pos
  exact (hasDerivAt_delayCosDeriv_of_pos hΔ ht_pos).congr_deriv (by ring)

/-! ### Oscillation and semicycles -/

/-- A function $x : \mathbb{R} \to \mathbb{R}$ is oscillatory from $s$ if it has arbitrarily large
zeros on $[s, +\infty)$. -/
def IsOscillatoryFrom (x : ℝ → ℝ) (s : ℝ) : Prop := ∀ T ≥ s, ∃ t ≥ T, x t = 0
/-- Explicit definition of `IsOscillatoryFrom`. -/
theorem isOscillatoryFrom_def (x : ℝ → ℝ) (s : ℝ) :
    IsOscillatoryFrom x s = ∀ T ≥ s, ∃ t ≥ T, x t = 0 := by rfl
/-- Simp characterization of `IsOscillatoryFrom`. -/
@[simp, grind =]
theorem isOscillatoryFrom_iff (x : ℝ → ℝ) (s : ℝ) :
    IsOscillatoryFrom x s ↔ ∀ T ≥ s, ∃ t ≥ T, x t = 0 := by rfl
/-- `IsOscillatoryFrom x s` holds if and only if `∃ᶠ t in atTop, x t = 0`. -/
theorem isOscillatoryFrom_iff_frequently (x : ℝ → ℝ) (s : ℝ) :
    IsOscillatoryFrom x s ↔ ∃ᶠ t in atTop, x t = 0 := by
  rw [isOscillatoryFrom_iff, Filter.frequently_atTop]
  exact ⟨fun h T ↦ let ⟨t, ht, hx⟩ := h (max T s) (le_max_right T s)
    ⟨t, (le_max_left T s).trans ht, hx⟩, fun h T _ ↦ h T⟩
/-- Advancing $s \le s'$ preserves `IsOscillatoryFrom`. -/
theorem IsOscillatoryFrom.mono {x : ℝ → ℝ} {s s' : ℝ}
    (hx : IsOscillatoryFrom x s) (hss' : s ≤ s') : IsOscillatoryFrom x s' :=
  fun T hT ↦ hx T (hss'.trans hT)
/-- Negating an oscillatory function preserves `IsOscillatoryFrom`. -/
theorem IsOscillatoryFrom.neg {x : ℝ → ℝ} {s : ℝ} (hx : IsOscillatoryFrom x s) :
    IsOscillatoryFrom (fun t ↦ -x t) s :=
  fun T hT ↦ let ⟨t, ht, hxt⟩ := hx T hT; ⟨t, ht, by simp [hxt]⟩
/-- Time-shifting an oscillatory function by $a$ moves the threshold to $s - a$. -/
theorem IsOscillatoryFrom.shift {x : ℝ → ℝ} {s : ℝ} (hx : IsOscillatoryFrom x s) (a : ℝ) :
    IsOscillatoryFrom (fun t ↦ x (t + a)) (s - a) :=
  fun T hT ↦ let ⟨t, ht, hxt⟩ := hx (T + a) (by linarith); ⟨t - a, by linarith, by simpa using hxt⟩
/-- Myshkis scaling of `IsOscillatoryFrom` for $k > 0$. -/
theorem IsOscillatoryFrom.comp_mul_left {x : ℝ → ℝ} {s k : ℝ} (hk : 0 < k)
    (hx : IsOscillatoryFrom x s) : IsOscillatoryFrom (fun t ↦ x (k * t)) (s / k) :=
  fun T hT ↦ let ⟨t, ht, hxt⟩ := hx (k * T) ((div_le_iff₀' hk).mp hT)
    ⟨t / k, (le_div_iff₀' hk).mpr ht, by dsimp; rwa [mul_div_cancel₀ _ hk.ne']⟩

/-- $[a, b]$ ($s \le a < b$) is a **semicycle** of $x$ from $s$ if $x(a) = x(b) = 0$ and
$x(t) \ne 0$ on $(a, b)$. -/
def IsSemicycleFrom (x : ℝ → ℝ) (s a b : ℝ) : Prop :=
  s ≤ a ∧ a < b ∧ x a = 0 ∧ x b = 0 ∧ ∀ t ∈ Set.Ioo a b, x t ≠ 0
/-- Explicit definition of `IsSemicycleFrom`. -/
theorem isSemicycleFrom_def (x : ℝ → ℝ) (s a b : ℝ) :
    IsSemicycleFrom x s a b = (s ≤ a ∧ a < b ∧ x a = 0 ∧ x b = 0 ∧ ∀ t ∈ Ioo a b, x t ≠ 0) := by
  rfl
/-- Simp characterization of `IsSemicycleFrom`. -/
@[simp, grind =]
theorem isSemicycleFrom_iff (x : ℝ → ℝ) (s a b : ℝ) :
    IsSemicycleFrom x s a b ↔ s ≤ a ∧ a < b ∧ x a = 0 ∧ x b = 0 ∧ ∀ t ∈ Ioo a b, x t ≠ 0 := by
  rfl

section SemicycleAccessors
variable {x : ℝ → ℝ} {s a b t : ℝ}
/-- Accessor `s ≤ a` from `IsSemicycleFrom`. -/
theorem IsSemicycleFrom.le (h : IsSemicycleFrom x s a b) : s ≤ a := h.1
/-- Accessor `a < b` from `IsSemicycleFrom`. -/
theorem IsSemicycleFrom.lt (h : IsSemicycleFrom x s a b) : a < b := h.2.1
/-- Left endpoint zero `x a = 0` from `IsSemicycleFrom`. -/
theorem IsSemicycleFrom.eq_zero_left (h : IsSemicycleFrom x s a b) : x a = 0 := h.2.2.1
/-- Right endpoint zero `x b = 0` from `IsSemicycleFrom`. -/
theorem IsSemicycleFrom.eq_zero_right (h : IsSemicycleFrom x s a b) : x b = 0 := h.2.2.2.1
/-- Interior nonvanishing `x t ≠ 0` on $(a, b)$ from `IsSemicycleFrom`. -/
theorem IsSemicycleFrom.ne_zero (h : IsSemicycleFrom x s a b) (ht : t ∈ Ioo a b) : x t ≠ 0 :=
  h.2.2.2.2 t ht
/-- Negating $x$ preserves `IsSemicycleFrom`. -/
theorem IsSemicycleFrom.neg (h : IsSemicycleFrom x s a b) :
    IsSemicycleFrom (fun t ↦ -x t) s a b :=
  ⟨h.le, h.lt, by simp [h.eq_zero_left], by simp [h.eq_zero_right],
    fun _ ht ↦ neg_ne_zero.mpr (h.ne_zero ht)⟩
/-- Time-shifting a semicycle $[a, b]$ by $c$ produces $[a - c, b - c]$ from $s - c$. -/
theorem IsSemicycleFrom.shift (h : IsSemicycleFrom x s a b) (c : ℝ) :
    IsSemicycleFrom (fun t ↦ x (t + c)) (s - c) (a - c) (b - c) :=
  ⟨by linarith [h.le], by linarith [h.lt], by simpa using h.eq_zero_left,
    by simpa using h.eq_zero_right, fun _ ht ↦ h.ne_zero ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
end SemicycleAccessors
/-- Myshkis scaling of a semicycle $[a, b]$ to $[a/k, b/k]$ for $k > 0$. -/
theorem IsSemicycleFrom.comp_mul_left {x : ℝ → ℝ} {s a b k : ℝ} (hk : 0 < k)
    (h : IsSemicycleFrom x s a b) :
    IsSemicycleFrom (fun t ↦ x (k * t)) (s / k) (a / k) (b / k) :=
  ⟨div_le_div_of_nonneg_right h.le hk.le, div_lt_div_of_pos_right h.lt hk,
    by dsimp; rw [mul_div_cancel₀ _ hk.ne', h.eq_zero_left],
    by dsimp; rw [mul_div_cancel₀ _ hk.ne', h.eq_zero_right],
    fun _ ht ↦ h.ne_zero ⟨(div_lt_iff₀' hk).mp ht.1, (lt_div_iff₀' hk).mp ht.2⟩⟩

private lemma semicycle_pos_of_midpoint_pos {x : ℝ → ℝ} {s a b : ℝ}
    (h : IsSemicycleFrom x s a b) (hcont : ContinuousOn x (Icc a b)) (hp : 0 < x ((a + b) / 2)) :
    ∀ t ∈ Ioo a b, 0 < x t := fun t ht ↦ by
  by_contra! hle
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [h.lt], by linarith [h.lt]⟩
  have hlt : x t < 0 := hle.lt_of_ne (h.ne_zero ht)
  have hsub : uIcc t ((a + b) / 2) ⊆ Ioo a b := Icc_subset_Ioo (lt_min ht.1 hm.1) (max_lt ht.2 hm.2)
  have h0 : (0 : ℝ) ∈ uIcc (x t) (x ((a + b) / 2)) := by
    rw [uIcc_of_le (hlt.le.trans hp.le)]; exact ⟨hlt.le, hp.le⟩
  obtain ⟨c, hc, hxc⟩ := intermediate_value_uIcc (hcont.mono (hsub.trans Ioo_subset_Icc_self)) h0
  exact h.ne_zero (hsub hc) hxc

/-- On any semicycle $[a, b]$, a continuous function $x$ has strict constant sign on $(a, b)$. -/
theorem IsSemicycleFrom.pos_or_neg {x : ℝ → ℝ} {s a b : ℝ}
    (h : IsSemicycleFrom x s a b) (hcont : ContinuousOn x (Icc a b)) :
    (∀ t ∈ Ioo a b, 0 < x t) ∨ (∀ t ∈ Ioo a b, x t < 0) := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [h.lt], by linarith [h.lt]⟩
  rcases lt_or_gt_of_ne (h.ne_zero hm) with hneg | hpos
  · exact Or.inr fun t ht ↦ neg_pos.mp (semicycle_pos_of_midpoint_pos h.neg hcont.neg
      (neg_pos.mpr hneg) t ht)
  · exact Or.inl (semicycle_pos_of_midpoint_pos h hcont hpos)

/-- **First-extremum extraction on a semicycle**: $|x|$ attains its maximum on $[a, b]$ at a
first interior point $w \in (a, b)$ satisfying $|x(u)| < |x(w)|$ on $[a, w)$ and $x'(w) = 0$. -/
theorem IsSemicycleFrom.exists_first_extremum {x : ℝ → ℝ} {s a b : ℝ}
    (h : IsSemicycleFrom x s a b) (hcont : ContinuousOn x (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ x t) :
    ∃ w ∈ Ioo a b, |x w| = sSup ((fun t ↦ |x t|) '' Icc a b) ∧ (∀ u ∈ Icc a b, |x u| ≤ |x w|) ∧
      (∀ u ∈ Icc a w, u < w → |x u| < |x w|) ∧ deriv x w = 0 := by
  let f : ℝ → ℝ := fun t ↦ |x t|
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.lt.le) hcont.abs
  let M := f t₀; let K := Icc a b ∩ f ⁻¹' {M}; let w := sInf K
  have hM_pos : 0 < M :=
    (abs_pos.mpr (h.ne_zero (t := (a + b) / 2) ⟨by linarith [h.lt], by linarith [h.lt]⟩)).trans_le
      (hmax ⟨by linarith [h.lt], by linarith [h.lt]⟩)
  have hM_sup : M = sSup (f '' Icc a b) := le_antisymm
    (le_csSup (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove ⟨t₀, ht₀, rfl⟩)
    (csSup_le (Nonempty.image f ⟨t₀, ht₀⟩) (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu))
  have hK_bdd : BddBelow K := bddBelow_Icc.mono inter_subset_left
  have hw_mem : w ∈ K := (hcont.abs.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨t₀, ht₀, rfl⟩ hK_bdd
  have hw_Ioo : w ∈ Ioo a b :=
    ⟨hw_mem.1.1.lt_of_ne' fun hwa ↦ by
        linarith [show |x w| = M from hw_mem.2, show |x w| = 0 by simp [hwa, h.eq_zero_left]],
      hw_mem.1.2.lt_of_ne fun hwb ↦ by
        linarith [show |x w| = M from hw_mem.2, show |x w| = 0 by simp [hwb, h.eq_zero_right]]⟩
  refine ⟨w, hw_Ioo, hw_mem.2.trans hM_sup, fun u hu ↦ (hmax hu).trans_eq hw_mem.2.symm,
    fun u hu huw ↦ ((hmax ⟨hu.1, hu.2.trans hw_mem.1.2⟩).trans_eq hw_mem.2.symm).lt_of_ne fun heq ↦
      huw.not_ge (csInf_le hK_bdd ⟨⟨hu.1, hu.2.trans hw_mem.1.2⟩, heq.trans hw_mem.2⟩), ?_⟩
  have hdiff := (hd w hw_Ioo).hasDerivAt
  rcases lt_or_gt_of_ne (h.ne_zero hw_Ioo) with hneg | hpos
  · refine hdiff.deriv.trans (IsLocalMin.hasDerivAt_eq_zero ?_ hdiff)
    filter_upwards [Icc_mem_nhds hw_Ioo.1 hw_Ioo.2] with u hu
    linarith [(abs_le.mp ((hmax hu).trans_eq (hw_mem.2.symm.trans (abs_of_neg hneg)))).1]
  · refine hdiff.deriv.trans (IsLocalMax.hasDerivAt_eq_zero ?_ hdiff)
    filter_upwards [Icc_mem_nhds hw_Ioo.1 hw_Ioo.2] with u hu
    exact (le_abs_self _).trans ((hmax hu).trans_eq (hw_mem.2.symm.trans (abs_of_pos hpos)))

/-- **Breakout semicycle extraction**: if $x$ is continuous on $[s, +\infty)$ and oscillatory from
$s$, and $x(\xi) = 0$ with $s \le \xi < u$ and $x(u) \ne 0$, then $u$ lies inside a semicycle
$[a, b]$ with $\xi \le a < u < b$. -/
theorem exists_isSemicycleFrom_of_ne_zero {x : ℝ → ℝ} {s ξ u : ℝ}
    (hcont : ContinuousOn x (Ici s)) (hosc : IsOscillatoryFrom x s)
    (hsξ : s ≤ ξ) (hxξ : x ξ = 0) (hξu : ξ < u) (hxu : x u ≠ 0) :
    ∃ a b, ξ ≤ a ∧ u ∈ Ioo a b ∧ IsSemicycleFrom x s a b := by
  obtain ⟨ζ, hζ_ge, hxζ⟩ := hosc u (hsξ.trans hξu.le)
  have huζ : u < ζ := hζ_ge.lt_of_ne fun h ↦ hxu (h ▸ hxζ)
  let ZL := Icc ξ u ∩ x ⁻¹' {0}; let ZR := Icc u ζ ∩ x ⁻¹' {0}
  have hZL_bdd : BddAbove ZL := bddAbove_Icc.mono inter_subset_left
  have hZR_bdd : BddBelow ZR := bddBelow_Icc.mono inter_subset_left
  have ha_mem : sSup ZL ∈ ZL := ((hcont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hsξ)))
    |>.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
    ⟨ξ, ⟨le_rfl, hξu.le⟩, hxξ⟩ hZL_bdd
  have hb_mem : sInf ZR ∈ ZR := ((hcont.mono (Icc_subset_Ici_self.trans
    (Ici_subset_Ici.mpr (hsξ.trans hξu.le)))).preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨ζ, ⟨huζ.le, le_rfl⟩, hxζ⟩ hZR_bdd
  have hau : sSup ZL < u := ha_mem.1.2.lt_of_ne fun h ↦ hxu (h ▸ ha_mem.2)
  have hub : u < sInf ZR := hb_mem.1.1.lt_of_ne' fun h ↦ hxu (h ▸ hb_mem.2)
  refine ⟨sSup ZL, sInf ZR, ha_mem.1.1, ⟨hau, hub⟩, hsξ.trans ha_mem.1.1, hau.trans hub,
    ha_mem.2, hb_mem.2, fun t ht hxt ↦ ?_⟩
  rcases le_or_gt t u with htu | hut
  · exact ht.1.not_ge (le_csSup hZL_bdd ⟨⟨ha_mem.1.1.trans ht.1.le, htu⟩, hxt⟩)
  · exact ht.2.not_ge (csInf_le hZR_bdd ⟨⟨hut.le, ht.2.le.trans hb_mem.1.2⟩, hxt⟩)

end Papers.arxiv_2306_13228
