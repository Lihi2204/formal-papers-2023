module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javad A. Asadzade, Jasarat J. Gasimov, and
Nazim I. Mahmudov, "Delayed Gronwall inequality with weakly singular kernel",
arXiv:2306.11131 (v1), https://arxiv.org/abs/2306.11131. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2306_11131.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Delayed Singular Volterra Generators, Picard Operator, and Step-Contraction Estimates

This module formalizes the Section 4 definitions, generator assumptions `(H)`, delayed Volterra
state equation `(4.1)`, Picard integral operator, Carathéodory superposition measurability, and
local $L^p$ step-contraction estimates from Javad A. Asadzade, Jasarat J. Gasimov, and
Nazim I. Mahmudov, *Delayed Gronwall inequality with weakly singular kernel* (`arXiv:2306.11131v1`).

## Main declarations

* `IsModulusOfContinuity`: right-continuous monotone modulus of continuity
  $\omega : \mathbb{R} \to \mathbb{R}$ on $[0, \infty)$ with $\omega(0) = 0$, nonnegativity
  (`IsModulusOfContinuity.nonneg`), and witnesses (`isModulusOfContinuity_zero`,
  `isModulusOfContinuity_id`).
* `IsDelayedVolterraKernelLp`: sharp all-$p \ge 1$ kernel-integrability predicate on $(L_0, L)$
  unifying $p > 1/(1 - \nu)$, $1 < p \le 1/(1 - \nu)$, and $p = 1$, with implication from `(4.2)`
  (`isDelayedVolterraKernelLp_of_eq4`) and exponent extraction
  (`IsDelayedVolterraKernelLp.exists_volterra_exponents`,
  `IsDelayedVolterraKernelLp.exists_gronwall_exponent`).
* `aestronglyMeasurable_caratheodory`: Carathéodory superposition measurability.
* `IsDelayedVolterraGenerator`, `IsSmoothDelayedVolterraGenerator`: Carathéodory-Lipschitz and
  full smooth `(H)` generator assumptions on $\Delta_T$, growth bound `(4.5)`
  (`IsDelayedVolterraGenerator.norm_le`), implication from `(H)`
  (`IsSmoothDelayedVolterraGenerator.isDelayedVolterraGenerator`), and linear witness
  (`isSmoothDelayedVolterraGenerator_linear`).
* `delayedVolterraIntegral`, `delayedVolterraPicard`, `IsDelayedVolterraSolution`: delayed
  Volterra integral, Picard operator $\mathscr{T}$, strong $L^p$ solution predicate for `(4.1)`,
  Picard equivalence (`isDelayedVolterraSolution_iff_ae_eq_picard`), and congruence
  (`IsDelayedVolterraSolution.congr_ae`).
* `volterraSlice_memLp_and_bound`, `delayedVolterraIntegral_memLp_and_bound`,
  `delayedVolterraPicard_memLp`, `delayedVolterraPicard_ae_eq_on_prefix`,
  `delayedVolterraPicard_sub_lp_bound_step`, `memLp_volterraNormSubIntegral`: joint measurability,
  $L^p$ mapping bounds `(4.9)`–`(4.11)`, prefix invariance, and step-contraction estimates.

## Source correspondence

* Section 4, `(4.1)` (`\label{eq3}`): `delayedVolterraIntegral`, `delayedVolterraPicard`,
  `IsDelayedVolterraSolution`.
* Section 4, `(H)` and `(4.2)`–`(4.6)` (`\label{eq4}`, `\label{eq5}`, `\label{eq6}`, `\label{eq7}`):
  `IsModulusOfContinuity`, `IsDelayedVolterraKernelLp`, `isDelayedVolterraKernelLp_of_eq4`,
  `IsDelayedVolterraGenerator`, `IsDelayedVolterraGenerator.norm_le`,
  `IsSmoothDelayedVolterraGenerator`.
* Section 4, proof of `\label{t4}` (`(4.9)`–`(4.12)`): `exists_volterra_exponents`,
  `exists_gronwall_exponent`, `delayedVolterraIntegral_memLp_and_bound`,
  `delayedVolterraPicard_memLp`, `delayedVolterraPicard_sub_lp_bound_step`,
  `memLp_volterraNormSubIntegral`.

## Formalization notes

None.
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2306_11131

open MeasureTheory

private lemma mem_volterraSimplex_pair_iff {T : ℝ} {q : ℝ × ℝ} :
    q ∈ volterraSimplex T ↔ 0 ≤ q.2 ∧ q.2 < q.1 ∧ q.1 ≤ T := by
  rw [← Prod.mk.eta (p := q), mem_volterraSimplex_iff]

private lemma measurePreserving_sub_const (h : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s - h) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-h)

private lemma eLpNorm_eq_ofReal_integral_rpow_norm {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : ℝ} (hs : 1 ≤ s)
    (hf : MemLp f (ENNReal.ofReal s) μ) :
    eLpNorm f (ENNReal.ofReal s) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs0.le, one_div]

private lemma integral_rpow_norm_nonneg {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) (f : α → F) (s : ℝ) :
    0 ≤ (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _

private lemma integral_rpow_le_of_eLpNorm_le {α β F G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : Measure α} {ν : Measure β} {f : α → F} {g : β → G} {s p c : ℝ}
    (hs : 1 ≤ s) (hp : 1 ≤ p) (hc : 0 ≤ c)
    (hf : MemLp f (ENNReal.ofReal s) μ) (hg : MemLp g (ENNReal.ofReal p) ν)
    (hle : eLpNorm f (ENNReal.ofReal s) μ ≤ ENNReal.ofReal c * eLpNorm g (ENNReal.ofReal p) ν) :
    (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) ≤ c * (∫ y, ‖g y‖ ^ p ∂ν) ^ (1 / p) := by
  rw [eLpNorm_eq_ofReal_integral_rpow_norm hs hf,
    eLpNorm_eq_ofReal_integral_rpow_norm hp hg, ← ENNReal.ofReal_mul hc] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_rpow_norm_nonneg ν g p))).mp hle

private lemma integral_rpow_le_of_eLpNorm_le_one {α β F G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {μ : Measure α} {ν : Measure β} {f : α → F} {g : β → G} {s : ℝ} (hs : 1 ≤ s)
    (hf : MemLp f (ENNReal.ofReal s) μ) (hg : MemLp g (ENNReal.ofReal s) ν)
    (hle : eLpNorm f (ENNReal.ofReal s) μ ≤ eLpNorm g (ENNReal.ofReal s) ν) :
    (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) ≤ (∫ y, ‖g y‖ ^ s ∂ν) ^ (1 / s) := by
  simpa only [one_mul] using integral_rpow_le_of_eLpNorm_le hs hs zero_le_one hf hg
    (by rwa [ENNReal.ofReal_one, one_mul])

private lemma integral_rpow_add_le {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f g : α → F} {s : ℝ} (hs : 1 ≤ s)
    (hf : MemLp f (ENNReal.ofReal s) μ) (hg : MemLp g (ENNReal.ofReal s) μ) :
    (∫ x, ‖f x + g x‖ ^ s ∂μ) ^ (1 / s) ≤
      (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) + (∫ x, ‖g x‖ ^ s ∂μ) ^ (1 / s) := by
  have hle : eLpNorm (f + g) (ENNReal.ofReal s) μ ≤
      eLpNorm f (ENNReal.ofReal s) μ + eLpNorm g (ENNReal.ofReal s) μ :=
    eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hs)
  rw [eLpNorm_eq_ofReal_integral_rpow_norm hs (hf.add hg),
    eLpNorm_eq_ofReal_integral_rpow_norm hs hf, eLpNorm_eq_ofReal_integral_rpow_norm hs hg,
    ← ENNReal.ofReal_add (integral_rpow_norm_nonneg μ f s)
      (integral_rpow_norm_nonneg μ g s)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_rpow_norm_nonneg μ f s)
    (integral_rpow_norm_nonneg μ g s))).mp hle

/-! ### Section 1: Modulus of Continuity -/

section ModulusOfContinuity

/-- A function $\omega : \mathbb{R} \to \mathbb{R}$ is a modulus of continuity on $[0, \infty)$ if
$\omega(0) = 0$, $\omega$ is monotone nondecreasing on $[0, \infty)$, and $\omega$ is
right-continuous at $0$. -/
def IsModulusOfContinuity (ω : ℝ → ℝ) : Prop :=
  ω 0 = 0 ∧ MonotoneOn ω (Set.Ici 0) ∧ ContinuousWithinAt ω (Set.Ici 0) 0

theorem isModulusOfContinuity_def (ω : ℝ → ℝ) :
    IsModulusOfContinuity ω =
      (ω 0 = 0 ∧ MonotoneOn ω (Set.Ici 0) ∧ ContinuousWithinAt ω (Set.Ici 0) 0) := by rfl

@[simp, grind =]
theorem isModulusOfContinuity_iff {ω : ℝ → ℝ} :
    IsModulusOfContinuity ω ↔
      ω 0 = 0 ∧ MonotoneOn ω (Set.Ici 0) ∧ ContinuousWithinAt ω (Set.Ici 0) 0 := by rfl

/-- A modulus of continuity vanishes at $0$. -/
theorem IsModulusOfContinuity.apply_zero {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    ω 0 = 0 := hω.1

/-- A modulus of continuity is monotone nondecreasing on $[0, \infty)$. -/
theorem IsModulusOfContinuity.monotoneOn {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    MonotoneOn ω (Set.Ici 0) := hω.2.1

/-- A modulus of continuity is right-continuous at $0$. -/
theorem IsModulusOfContinuity.continuousWithinAt_zero {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    ContinuousWithinAt ω (Set.Ici 0) 0 := hω.2.2

/-- Every modulus of continuity is nonnegative on $[0, \infty)$. -/
theorem IsModulusOfContinuity.nonneg {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ω r := by
  rw [← hω.apply_zero]
  exact hω.monotoneOn (le_rfl : (0 : ℝ) ≤ 0) hr hr

/-- The identically zero function is a modulus of continuity. -/
theorem isModulusOfContinuity_zero : IsModulusOfContinuity 0 :=
  ⟨rfl, monotoneOn_const, continuousWithinAt_const⟩

/-- The identity map on $\mathbb{R}$ is a modulus of continuity. -/
theorem isModulusOfContinuity_id : IsModulusOfContinuity id :=
  ⟨rfl, monotone_id.monotoneOn _, continuous_id.continuousWithinAt⟩

end ModulusOfContinuity

/-! ### Section 2: $L^p$-Regime Kernel Integrability -/

section KernelIntegrability

/-- Sharp all-$p \ge 1$ Lebesgue-integrability condition on the nonnegative drift and Lipschitz
weights $(L_0, L)$ on $(0, T)$:
* for $p = 1$, $L_0 \in L^{1+}(0, T)$ and $L \in L^\infty(0, T)$;
* for $p \ne 1$, $L_0 \in L^{\max(p / (1 + \nu p), 1)+}(0, T)$ and
  $L \in L^{\max(1 / \nu, p / (p - 1))+}(0, T)$. -/
def IsDelayedVolterraKernelLp (ν p T : ℝ) (L₀ L : ℝ → ℝ) : Prop :=
  (∀ s, 0 ≤ L₀ s) ∧ (∀ s, 0 ≤ L s) ∧
    if p = 1 then
      MemLpPlus L₀ 1 (volume.restrict (Set.Ioo 0 T)) ∧ MemLp L ⊤ (volume.restrict (Set.Ioo 0 T))
    else
      MemLpPlus L₀ (max (p / (1 + ν * p)) 1) (volume.restrict (Set.Ioo 0 T)) ∧
        MemLpPlus L (max (1 / ν) (p / (p - 1))) (volume.restrict (Set.Ioo 0 T))

theorem isDelayedVolterraKernelLp_def (ν p T : ℝ) (L₀ L : ℝ → ℝ) :
    IsDelayedVolterraKernelLp ν p T L₀ L =
      ((∀ s, 0 ≤ L₀ s) ∧ (∀ s, 0 ≤ L s) ∧
        if p = 1 then
          MemLpPlus L₀ 1 (volume.restrict (Set.Ioo 0 T)) ∧ MemLp L ⊤ (volume.restrict (Set.Ioo 0 T))
        else
          MemLpPlus L₀ (max (p / (1 + ν * p)) 1) (volume.restrict (Set.Ioo 0 T)) ∧
            MemLpPlus L (max (1 / ν) (p / (p - 1))) (volume.restrict (Set.Ioo 0 T))) := by rfl

@[simp, grind =]
theorem isDelayedVolterraKernelLp_iff {ν p T : ℝ} {L₀ L : ℝ → ℝ} :
    IsDelayedVolterraKernelLp ν p T L₀ L ↔
      (∀ s, 0 ≤ L₀ s) ∧ (∀ s, 0 ≤ L s) ∧
        if p = 1 then
          MemLpPlus L₀ 1 (volume.restrict (Set.Ioo 0 T)) ∧ MemLp L ⊤ (volume.restrict (Set.Ioo 0 T))
        else
          MemLpPlus L₀ (max (p / (1 + ν * p)) 1) (volume.restrict (Set.Ioo 0 T)) ∧
            MemLpPlus L (max (1 / ν) (p / (p - 1))) (volume.restrict (Set.Ioo 0 T)) := by rfl

/-- Characterization of `IsDelayedVolterraKernelLp` at $p = 1$. -/
theorem isDelayedVolterraKernelLp_one_iff {ν T : ℝ} {L₀ L : ℝ → ℝ} :
    IsDelayedVolterraKernelLp ν 1 T L₀ L ↔ (∀ s, 0 ≤ L₀ s) ∧ (∀ s, 0 ≤ L s) ∧
      MemLpPlus L₀ 1 (volume.restrict (Set.Ioo 0 T)) ∧
      MemLp L ⊤ (volume.restrict (Set.Ioo 0 T)) := by
  simp [isDelayedVolterraKernelLp_iff]

/-- Characterization of `IsDelayedVolterraKernelLp` when $p \ne 1$. -/
theorem isDelayedVolterraKernelLp_of_ne_one_iff {ν p T : ℝ} {L₀ L : ℝ → ℝ} (hp : p ≠ 1) :
    IsDelayedVolterraKernelLp ν p T L₀ L ↔ (∀ s, 0 ≤ L₀ s) ∧ (∀ s, 0 ≤ L s) ∧
      MemLpPlus L₀ (max (p / (1 + ν * p)) 1) (volume.restrict (Set.Ioo 0 T)) ∧
      MemLpPlus L (max (1 / ν) (p / (p - 1))) (volume.restrict (Set.Ioo 0 T)) := by
  simp [isDelayedVolterraKernelLp_iff, hp]

/-- Nonnegativity of the drift bound $L_0$ under `IsDelayedVolterraKernelLp`. -/
theorem IsDelayedVolterraKernelLp.nonneg_left {ν p T : ℝ} {L₀ L : ℝ → ℝ}
    (hK : IsDelayedVolterraKernelLp ν p T L₀ L) (s : ℝ) : 0 ≤ L₀ s := hK.1 s

/-- Nonnegativity of the Lipschitz weight $L$ under `IsDelayedVolterraKernelLp`. -/
theorem IsDelayedVolterraKernelLp.nonneg_right {ν p T : ℝ} {L₀ L : ℝ → ℝ}
    (hK : IsDelayedVolterraKernelLp ν p T L₀ L) (s : ℝ) : 0 ≤ L s := hK.2.1 s

private lemma memLpPlus_mono_measure {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {f : α → E} {p : ℝ} {μ₁ μ₂ : Measure α} (hμ : μ₁ ≤ μ₂) (hf : MemLpPlus f p μ₂) :
    MemLpPlus f p μ₁ := by
  rw [memLpPlus_iff] at hf ⊢
  obtain ⟨r, hr, hfr⟩ := hf
  exact ⟨r, hr, hfr.mono_measure hμ⟩

/-- Restriction of `IsDelayedVolterraKernelLp` to a smaller time horizon $S \le T$. -/
theorem IsDelayedVolterraKernelLp.mono_horizon {ν p S T : ℝ} {L₀ L : ℝ → ℝ}
    (hK : IsDelayedVolterraKernelLp ν p T L₀ L) (hST : S ≤ T) :
    IsDelayedVolterraKernelLp ν p S L₀ L := by
  have hμ : volume.restrict (Set.Ioo 0 S) ≤ volume.restrict (Set.Ioo 0 T) :=
    Measure.restrict_mono (Set.Ioo_subset_Ioo_right hST) le_rfl
  by_cases hp : p = 1
  · subst hp
    rw [isDelayedVolterraKernelLp_one_iff] at hK ⊢
    exact ⟨hK.1, hK.2.1, memLpPlus_mono_measure hμ hK.2.2.1, hK.2.2.2.mono_measure hμ⟩
  · rw [isDelayedVolterraKernelLp_of_ne_one_iff hp] at hK ⊢
    exact ⟨hK.1, hK.2.1, memLpPlus_mono_measure hμ hK.2.2.1,
      memLpPlus_mono_measure hμ hK.2.2.2⟩

/-- Implication from the supercritical condition `(4.2)`: if $\nu \in (0, 1)$, $p > 1 / \nu$,
$L_0 \in L^{(1/\nu)+}(0, T)$, and $L \in L^{(p / (p\nu - 1))+}(0, T)$ are nonnegative, then
$(L_0, L)$ satisfies `IsDelayedVolterraKernelLp ν p T L₀ L` and $L$ also belongs to the smaller
target space $L^{(1/\nu)+}(0, T)$ of $L_0$. -/
theorem isDelayedVolterraKernelLp_of_eq4 {ν p T : ℝ} {L₀ L : ℝ → ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 / ν < p)
    (hL₀_nn : ∀ s, 0 ≤ L₀ s) (hL_nn : ∀ s, 0 ≤ L s)
    (hL₀ : MemLpPlus L₀ (1 / ν) (volume.restrict (Set.Ioo 0 T)))
    (hL : MemLpPlus L (p / (p * ν - 1)) (volume.restrict (Set.Ioo 0 T))) :
    IsDelayedVolterraKernelLp ν p T L₀ L ∧
      MemLpPlus L (1 / ν) (volume.restrict (Set.Ioo 0 T)) := by
  have hν0 : 0 < ν := hν.1
  have h1ν : 1 < 1 / ν := one_lt_one_div hν0 hν.2
  have hp1 : 1 < p := h1ν.trans hp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpν1 : 0 < p * ν - 1 := by linarith [(div_lt_iff₀ hν0).mp hp]
  have hexp_L₀ : max (p / (1 + ν * p)) 1 ≤ 1 / ν := by
    refine max_le ?_ h1ν.le
    rw [div_le_div_iff₀ (by positivity) hν0]
    linarith
  have h1ν_le : 1 / ν ≤ p / (p * ν - 1) := by
    rw [div_le_div_iff₀ hν0 hpν1]
    linarith
  have hp_conj_le : p / (p - 1) ≤ p / (p * ν - 1) := by
    refine div_le_div_of_nonneg_left hp0.le hpν1 ?_
    nlinarith [hν.2]
  refine ⟨?_, hL.mono_exponent h1ν_le⟩
  rw [isDelayedVolterraKernelLp_of_ne_one_iff hp1.ne']
  exact ⟨hL₀_nn, hL_nn, hL₀.mono_exponent hexp_L₀,
    hL.mono_exponent (max_le h1ν_le hp_conj_le)⟩

private lemma holder_mul_bound_of_memLp {T p q : ℝ} {P_L : ℝ≥0∞} {L : ℝ → ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    [ENNReal.HolderTriple P_L (ENNReal.ofReal p) (ENNReal.ofReal q)]
    (hL : MemLp L P_L (volume.restrict (Set.Ioo 0 T))) :
    ∃ C_L ≥ 0, ∀ ⦃A : Set ℝ⦄, A ⊆ Set.Ioo 0 T → ∀ ⦃g : ℝ → ℝ⦄,
      MemLp g (ENNReal.ofReal p) (volume.restrict A) →
        MemLp (fun s ↦ L s * g s) (ENNReal.ofReal q) (volume.restrict A) ∧
        (∫ s in A, |L s * g s| ^ q) ^ (1 / q) ≤ C_L * (∫ s in A, |g s| ^ p) ^ (1 / p) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let C_L : ℝ := (eLpNorm L P_L μ₀).toReal
  refine ⟨C_L, ENNReal.toReal_nonneg, fun A hA g hg ↦ ?_⟩
  let μA : Measure ℝ := volume.restrict A
  have hLA : MemLp L P_L μA := hL.mono_measure (Measure.restrict_mono hA le_rfl)
  have hLg : MemLp (fun s ↦ L s * g s) (ENNReal.ofReal q) μA := hLA.fun_mul hg
  refine ⟨hLg, ?_⟩
  have hle : eLpNorm (fun s ↦ L s * g s) (ENNReal.ofReal q) μA ≤
      ENNReal.ofReal C_L * eLpNorm g (ENNReal.ofReal p) μA := by
    rw [ENNReal.ofReal_toReal hL.eLpNorm_lt_top.ne]
    refine (eLpNorm_smul_le_mul_eLpNorm (p := P_L) (q := ENNReal.ofReal p) (r := ENNReal.ofReal q)
      hLA.aestronglyMeasurable hg.aestronglyMeasurable).trans ?_
    gcongr; exact Measure.restrict_mono hA le_rfl
  simpa only [Real.norm_eq_abs] using
    integral_rpow_le_of_eLpNorm_le hq hp ENNReal.toReal_nonneg hLg hg hle

/-- Unified Volterra–Young and Hölder multiplier exponent extraction across all regimes $p \ge 1$
($p > 1 / (1 - \nu)$, $1 < p \le 1 / (1 - \nu)$, and $p = 1$): for $\nu \in (0, 1)$, $p \ge 1$,
and `IsDelayedVolterraKernelLp ν p T L₀ L`, there exist $q \ge 1$, $1 \le r < 1 / (1 - \nu)$, and
$C_L \ge 0$ such that $\frac{1}{p} + 1 = \frac{1}{q} + \frac{1}{r}$, $L_0 \in L^q(0, T)$, and
multiplication by $L$ maps $L^p(A) \to L^q(A)$ with norm at most $C_L$ on every subset
$A \subseteq (0, T)$. -/
theorem IsDelayedVolterraKernelLp.exists_volterra_exponents {ν p T : ℝ} {L₀ L : ℝ → ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 ≤ p) (hK : IsDelayedVolterraKernelLp ν p T L₀ L) :
    ∃ q ≥ 1, ∃ r ≥ 1, ∃ C_L ≥ 0,
      r < 1 / (1 - ν) ∧
      1 / p + 1 = 1 / q + 1 / r ∧
      MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)) ∧
      ∀ ⦃A : Set ℝ⦄, A ⊆ Set.Ioo 0 T → ∀ ⦃g : ℝ → ℝ⦄,
        MemLp g (ENNReal.ofReal p) (volume.restrict A) →
          MemLp (fun s ↦ L s * g s) (ENNReal.ofReal q) (volume.restrict A) ∧
          (∫ s in A, |L s * g s| ^ q) ^ (1 / q) ≤ C_L * (∫ s in A, |g s| ^ p) ^ (1 / p) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  have hν0 : 0 < ν := hν.1
  have h1ν_sub : 0 < 1 - ν := sub_pos.mpr hν.2
  rcases hp.eq_or_lt with rfl | hp1
  · rw [isDelayedVolterraKernelLp_one_iff] at hK
    have hht : ENNReal.HolderTriple ⊤ (ENNReal.ofReal 1) (ENNReal.ofReal 1) := ⟨by simp⟩
    obtain ⟨C_L, hCL0, hCL⟩ := holder_mul_bound_of_memLp le_rfl le_rfl hK.2.2.2
    exact ⟨1, le_rfl, 1, le_rfl, C_L, hCL0, one_lt_one_div h1ν_sub (by linarith),
      by ring, hK.2.2.1.memLp, hCL⟩
  · rw [isDelayedVolterraKernelLp_of_ne_one_iff hp1.ne'] at hK
    obtain ⟨q₁, hq₁_gt, hL₀_q₁⟩ := memLpPlus_iff.mp hK.2.2.1
    obtain ⟨m₁, hm₁_gt, hL_m₁⟩ := memLpPlus_iff.mp hK.2.2.2
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hq₁_gt1 : 1 < q₁ := (le_max_right _ _).trans_lt hq₁_gt
    have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁_gt1
    have hm₁_gt_ν : 1 / ν < m₁ := (le_max_left _ _).trans_lt hm₁_gt
    have hm₁_pos : 0 < m₁ := (div_pos zero_lt_one hν0).trans hm₁_gt_ν
    let δ_max : ℝ := min ((p - 1) / p) ν
    have hinv_m₁ : 1 / m₁ < δ_max := lt_min
      ((div_lt_div_iff₀ hm₁_pos hp0).mpr
        (by linarith [(div_lt_iff₀ (sub_pos.mpr hp1)).mp ((le_max_right _ _).trans_lt hm₁_gt)]))
      ((div_lt_iff₀ hm₁_pos).mpr ((div_lt_iff₀ hν0).mp hm₁_gt_ν |>.trans_eq (mul_comm _ _)))
    have hinv_q₁ : 1 / q₁ - 1 / p < δ_max := by
      refine lt_min ?_ ?_
      · have h2 : 1 - 1 / p = (p - 1) / p := by field_simp [hp0.ne']
        linarith [(div_lt_one hq₁_pos).mpr hq₁_gt1]
      · have hmul := (div_lt_iff₀ (by positivity)).mp ((le_max_left _ _).trans_lt hq₁_gt)
        have h3 : 1 / q₁ < 1 / p + ν := by
          rw [div_add' _ _ _ hp0.ne', div_lt_div_iff₀ hq₁_pos hp0]; nlinarith
        linarith
    let δ_min : ℝ := max 0 (max (1 / q₁ - 1 / p) (1 / m₁))
    have hδ_min_lt : δ_min < δ_max :=
      max_lt (lt_min (div_pos (sub_pos.mpr hp1) hp0) hν0) (max_lt hinv_q₁ hinv_m₁)
    let δ : ℝ := (δ_min + δ_max) / 2
    have hδ_gt_min : δ_min < δ := by dsimp [δ]; linarith
    have hδ_lt_max : δ < δ_max := by dsimp [δ]; linarith
    have hδ_pos : 0 < δ := (le_max_left 0 _).trans_lt hδ_gt_min
    have hδ_lt_ν : δ < ν := hδ_lt_max.trans_le (min_le_right _ _)
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr (hδ_lt_ν.trans hν.2)
    have hpδ_pos : 0 < 1 / p + δ := by positivity
    have hpδ_lt1 : 1 / p + δ < 1 := by
      have heq : 1 / p + (p - 1) / p = 1 := by field_simp [hp0.ne']; ring
      linarith [hδ_lt_max.trans_le (min_le_left _ _)]
    let q : ℝ := 1 / (1 / p + δ)
    let r : ℝ := 1 / (1 - δ)
    let m : ℝ := 1 / δ
    have hq1 : 1 ≤ q := (one_lt_one_div hpδ_pos hpδ_lt1).le
    have hr1 : 1 ≤ r := (one_lt_one_div h1δ_pos (by linarith)).le
    have hpqr : 1 / p + 1 = 1 / q + 1 / r := by
      dsimp [q, r]; rw [one_div_one_div, one_div_one_div]; ring
    have hq_le_q₁ : q ≤ q₁ := by
      have hlt := ((le_max_left _ _).trans (le_max_right 0 _)).trans_lt hδ_gt_min
      have h1 : 1 < (1 / p + δ) * q₁ := (div_lt_iff₀ hq₁_pos).mp (by linarith)
      exact ((div_lt_iff₀ hpδ_pos).mpr (h1.trans_eq (mul_comm _ _))).le
    have hm_le_m₁ : m ≤ m₁ := ((one_div_lt hm₁_pos hδ_pos).mp
      (((le_max_right _ _).trans (le_max_right 0 _)).trans_lt hδ_gt_min)).le
    have hL₀_q := hL₀_q₁.mono_exponent (ENNReal.ofReal_le_ofReal hq_le_q₁)
    have hL_m := hL_m₁.mono_exponent (ENNReal.ofReal_le_ofReal hm_le_m₁)
    have hht : ENNReal.HolderTriple (ENNReal.ofReal m) (ENNReal.ofReal p) (ENNReal.ofReal q) := by
      refine ⟨?_⟩
      rw [← ENNReal.ofReal_inv_of_pos (one_div_pos.mpr hδ_pos), ← ENNReal.ofReal_inv_of_pos hp0,
        ← ENNReal.ofReal_inv_of_pos (zero_lt_one.trans_le hq1),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [m, q]; simp only [one_div, inv_inv]; ring
    obtain ⟨C_L, hCL0, hCL⟩ := holder_mul_bound_of_memLp hp1.le hq1 hL_m
    exact ⟨q, hq1, r, hr1, C_L, hCL0, one_div_lt_one_div_of_lt h1ν_sub (by linarith),
      hpqr, hL₀_q, hCL⟩

/-- Grönwall exponent extraction in the strictly superlinear regime $p > 1$: under
`IsDelayedVolterraKernelLp ν p T L₀ L` with $\nu \in (0, 1)$, there exists $q_G > 1 / \nu$ such
that $q_G / (q_G - 1) < p$ and $L \in L^{q_G}(0, T)$. -/
theorem IsDelayedVolterraKernelLp.exists_gronwall_exponent {ν p T : ℝ} {L₀ L : ℝ → ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 < p) (hK : IsDelayedVolterraKernelLp ν p T L₀ L) :
    ∃ q_G : ℝ, 1 / ν < q_G ∧ q_G / (q_G - 1) < p ∧
      MemLp L (ENNReal.ofReal q_G) (volume.restrict (Set.Ioo 0 T)) := by
  rw [isDelayedVolterraKernelLp_of_ne_one_iff hp.ne'] at hK
  obtain ⟨q_G, hq_G, hLq⟩ := memLpPlus_iff.mp hK.2.2.2
  have h1ν : 1 / ν < q_G := (le_max_left _ _).trans_lt hq_G
  have hp_conj : p / (p - 1) < q_G := (le_max_right _ _).trans_lt hq_G
  have hq1 : 1 < q_G := (one_lt_one_div hν.1 hν.2).trans h1ν
  refine ⟨q_G, h1ν, ?_, hLq⟩
  rw [div_lt_iff₀ (sub_pos.mpr hq1)]
  linarith [(div_lt_iff₀ (sub_pos.mpr hp)).mp hp_conj]

end KernelIntegrability

/-! ### Section 3: Carathéodory Superposition and Generator Assumptions -/

section Caratheodory

/-- Carathéodory superposition measurability: if $a \mapsto \Phi(a, b)$ is $\mu$-almost everywhere
strongly measurable for every $b \in \beta$, $b \mapsto \Phi(a, b)$ is continuous for $\mu$-almost
every $a \in \alpha$, and $g : \alpha \to \beta$ is $\mu$-almost everywhere strongly measurable,
then $a \mapsto \Phi(a, g(a))$ is $\mu$-almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_caratheodory {α β E : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [NormedAddCommGroup E] {μ : Measure α}
    {Φ : α → β → E} {g : α → β}
    (hΦ_meas : ∀ b : β, AEStronglyMeasurable (fun a ↦ Φ a b) μ)
    (hΦ_cont : ∀ᵐ a ∂μ, Continuous (fun b ↦ Φ a b))
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun a ↦ Φ a (g a)) μ := by
  classical
  let s : ℕ → SimpleFunc α β := hg.stronglyMeasurable_mk.approx
  have hs_meas : ∀ n : ℕ, AEStronglyMeasurable (fun a ↦ Φ a (s n a)) μ := by
    intro n
    have hsum : (fun a ↦ Φ a (s n a)) =
        fun a ↦ ∑ b ∈ (s n).range, ((s n) ⁻¹' {b}).indicator (fun x ↦ Φ x b) a := by
      ext a; symm
      rw [Finset.sum_eq_single (s n a)]
      · simp
      · exact fun b _ hb ↦ Set.indicator_of_notMem (by simpa [eq_comm] using hb) _
      · exact fun hnot ↦ absurd ((s n).mem_range_self a) hnot
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun b _ ↦
      (hΦ_meas b).indicator ((s n).measurableSet_fiber b)
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop hs_meas ?_
  filter_upwards [hΦ_cont, hg.ae_eq_mk] with a hcont ha
  rw [ha]
  exact (hcont.tendsto _).comp (hg.stronglyMeasurable_mk.tendsto_approx a)

end Caratheodory

section Generator

variable {E U : Type*} [NormedAddCommGroup E] [MetricSpace U]

/-- Carathéodory-Lipschitz generator condition for the delayed singular Volterra state equation on
$\Delta_T = \{(t, s) \in \mathbb{R}^2 \mid 0 \le s < t \le T\}$:
1. $(t, s) \mapsto \kappa(t, s, x, y, u)$ is almost everywhere strongly measurable on $\Delta_T$
   for every $(x, y, u) \in E \times E \times U$;
2. $\|\kappa(t, s, 0, 0, u_0)\| \le L_0(s)$ for all $(t, s) \in \Delta_T$;
3. $\|\kappa(t, s, x, y, u) - \kappa(t, s, x', y', u')\| \le
   L(s)(\|x - x'\| + \|y - y'\| + \mathrm{dist}(u, u'))$ for all $(t, s) \in \Delta_T$;
4. $(L_0, L)$ satisfies `IsDelayedVolterraKernelLp ν p T L₀ L`. -/
def IsDelayedVolterraGenerator (ν p T : ℝ) (u₀ : U) (L₀ L : ℝ → ℝ)
    (κ : ℝ → ℝ → E → E → U → E) : Prop :=
  (∀ x y : E, ∀ u : U, AEStronglyMeasurable (fun q : ℝ × ℝ ↦ κ q.1 q.2 x y u)
    (volume.restrict (volterraSimplex T))) ∧
  (∀ q ∈ volterraSimplex T, ‖κ q.1 q.2 0 0 u₀‖ ≤ L₀ q.2) ∧
  (∀ q ∈ volterraSimplex T, ∀ x x' y y' : E, ∀ u u' : U,
    ‖κ q.1 q.2 x y u - κ q.1 q.2 x' y' u'‖ ≤ L q.2 * (‖x - x'‖ + ‖y - y'‖ + dist u u')) ∧
  IsDelayedVolterraKernelLp ν p T L₀ L

theorem isDelayedVolterraGenerator_def (ν p T : ℝ) (u₀ : U) (L₀ L : ℝ → ℝ)
    (κ : ℝ → ℝ → E → E → U → E) :
    IsDelayedVolterraGenerator ν p T u₀ L₀ L κ =
      ((∀ x y : E, ∀ u : U, AEStronglyMeasurable (fun q : ℝ × ℝ ↦ κ q.1 q.2 x y u)
          (volume.restrict (volterraSimplex T))) ∧
        (∀ q ∈ volterraSimplex T, ‖κ q.1 q.2 0 0 u₀‖ ≤ L₀ q.2) ∧
        (∀ q ∈ volterraSimplex T, ∀ x x' y y' : E, ∀ u u' : U,
          ‖κ q.1 q.2 x y u - κ q.1 q.2 x' y' u'‖ ≤ L q.2 * (‖x - x'‖ + ‖y - y'‖ + dist u u')) ∧
        IsDelayedVolterraKernelLp ν p T L₀ L) := by rfl

@[simp, grind =]
theorem isDelayedVolterraGenerator_iff {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} :
    IsDelayedVolterraGenerator ν p T u₀ L₀ L κ ↔
      (∀ x y : E, ∀ u : U, AEStronglyMeasurable (fun q : ℝ × ℝ ↦ κ q.1 q.2 x y u)
        (volume.restrict (volterraSimplex T))) ∧
      (∀ q ∈ volterraSimplex T, ‖κ q.1 q.2 0 0 u₀‖ ≤ L₀ q.2) ∧
      (∀ q ∈ volterraSimplex T, ∀ x x' y y' : E, ∀ u u' : U,
        ‖κ q.1 q.2 x y u - κ q.1 q.2 x' y' u'‖ ≤ L q.2 * (‖x - x'‖ + ‖y - y'‖ + dist u u')) ∧
      IsDelayedVolterraKernelLp ν p T L₀ L := by rfl

/-- Fixed-argument measurability of an `IsDelayedVolterraGenerator` on `volterraSimplex T`. -/
theorem IsDelayedVolterraGenerator.aestronglyMeasurable {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (x y : E) (u : U) :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ κ q.1 q.2 x y u)
      (volume.restrict (volterraSimplex T)) := hG.1 x y u

/-- Basepoint drift bound `(4.3)` on `volterraSimplex T`. -/
theorem IsDelayedVolterraGenerator.norm_zero_le {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    {q : ℝ × ℝ} (hq : q ∈ volterraSimplex T) : ‖κ q.1 q.2 0 0 u₀‖ ≤ L₀ q.2 := hG.2.1 q hq

/-- Joint state-and-control Lipschitz bound `(4.4)` on `volterraSimplex T`. -/
theorem IsDelayedVolterraGenerator.norm_sub_le {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    {q : ℝ × ℝ} (hq : q ∈ volterraSimplex T) (x x' y y' : E) (u u' : U) :
    ‖κ q.1 q.2 x y u - κ q.1 q.2 x' y' u'‖ ≤ L q.2 * (‖x - x'‖ + ‖y - y'‖ + dist u u') :=
  hG.2.2.1 q hq x x' y y' u u'

/-- Underlying `IsDelayedVolterraKernelLp` hypothesis of an `IsDelayedVolterraGenerator`. -/
theorem IsDelayedVolterraGenerator.kernelLp {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ) :
    IsDelayedVolterraKernelLp ν p T L₀ L := hG.2.2.2

private lemma volterraSimplex_mono {S T : ℝ} (hST : S ≤ T) :
    volterraSimplex S ⊆ volterraSimplex T := fun q hq ↦ by
  rw [mem_volterraSimplex_pair_iff] at hq ⊢
  exact ⟨hq.1, hq.2.1, hq.2.2.trans hST⟩

/-- Restriction of `IsDelayedVolterraGenerator` to any smaller horizon $S \le T$. -/
theorem IsDelayedVolterraGenerator.mono_horizon {ν p S T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hST : S ≤ T) : IsDelayedVolterraGenerator ν p S u₀ L₀ L κ := by
  have hsub : volterraSimplex S ⊆ volterraSimplex T := volterraSimplex_mono hST
  exact ⟨fun x y u ↦ (hG.aestronglyMeasurable x y u).mono_measure
      (Measure.restrict_mono hsub le_rfl),
    fun _ hq ↦ hG.norm_zero_le (hsub hq),
    fun _ hq ↦ hG.norm_sub_le (hsub hq),
    hG.kernelLp.mono_horizon hST⟩

/-- Linear growth bound `(4.5)` deduced from the basepoint bound `(4.3)` and Lipschitz bound
`(4.4)`: for all $(t, s) \in \Delta_T$, $(x, y) \in E \times E$, and $u \in U$,
$\|\kappa(t, s, x, y, u)\| \le L_0(s) + L(s)(\|x\| + \|y\| + \mathrm{dist}(u, u_0))$. -/
theorem IsDelayedVolterraGenerator.norm_le {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    {q : ℝ × ℝ} (hq : q ∈ volterraSimplex T) (x y : E) (u : U) :
    ‖κ q.1 q.2 x y u‖ ≤ L₀ q.2 + L q.2 * (‖x‖ + ‖y‖ + dist u u₀) := by
  calc ‖κ q.1 q.2 x y u‖
      = ‖κ q.1 q.2 0 0 u₀ + (κ q.1 q.2 x y u - κ q.1 q.2 0 0 u₀)‖ := by abel_nf
    _ ≤ ‖κ q.1 q.2 0 0 u₀‖ + ‖κ q.1 q.2 x y u - κ q.1 q.2 0 0 u₀‖ := norm_add_le _ _
    _ ≤ L₀ q.2 + L q.2 * (‖x - 0‖ + ‖y - 0‖ + dist u u₀) :=
        add_le_add (hG.norm_zero_le hq) (hG.norm_sub_le hq x 0 y 0 u u₀)
    _ = L₀ q.2 + L q.2 * (‖x‖ + ‖y‖ + dist u u₀) := by simp

/-- Continuity of $(x, y, u) \mapsto \kappa(t, s, x, y, u)$ on $E \times E \times U$ for every
$(t, s) \in \Delta_T$, deduced directly from the Lipschitz bound `(4.4)`. -/
theorem IsDelayedVolterraGenerator.continuous_uncurry {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    {q : ℝ × ℝ} (hq : q ∈ volterraSimplex T) :
    Continuous (fun w : E × E × U ↦ κ q.1 q.2 w.1 w.2.1 w.2.2) := by
  have hL0 : 0 ≤ 3 * L q.2 := mul_nonneg (by positivity) (hG.kernelLp.nonneg_right q.2)
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (3 * L q.2)) fun w w' ↦ ?_).continuous
  rw [dist_eq_norm, Real.coe_toNNReal _ hL0]
  have hd1 : ‖w.1 - w'.1‖ ≤ dist w w' := dist_eq_norm w.1 w'.1 ▸ le_max_left _ _
  have hd2 : ‖w.2.1 - w'.2.1‖ ≤ dist w w' :=
    dist_eq_norm w.2.1 w'.2.1 ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : dist w.2.2 w'.2.2 ≤ dist w w' := (le_max_right _ _).trans (le_max_right _ _)
  calc ‖κ q.1 q.2 w.1 w.2.1 w.2.2 - κ q.1 q.2 w'.1 w'.2.1 w'.2.2‖
      ≤ L q.2 * (‖w.1 - w'.1‖ + ‖w.2.1 - w'.2.1‖ + dist w.2.2 w'.2.2) :=
        hG.norm_sub_le hq w.1 w'.1 w.2.1 w'.2.1 w.2.2 w'.2.2
    _ ≤ L q.2 * (dist w w' + dist w w' + dist w w') :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hd1 hd2) hd3)
          (hG.kernelLp.nonneg_right q.2)
    _ = 3 * L q.2 * dist w w' := by ring

end Generator

section SmoothGenerator

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace U]

/-- Full smooth generator assumption `(H)` from Section 4 (`(4.2)`–`(4.6)`): $p > 1 / \nu$,
nonnegative weights $L_0 \in L^{(1/\nu)+}(0, T)$ and $L \in L^{(p / (p\nu - 1))+}(0, T)$,
measurability of $(t, s) \mapsto \kappa(t, s, x, y, u)$ on $[0, T]^2$, continuous Fréchet
differentiability in $(x, y)$ with joint continuity of $\kappa$ and its state Fréchet derivative
on $E \times E \times U$, basepoint bound `(4.3)`, Lipschitz bound `(4.4)` on $\Delta_T$, and
modulus-of-continuity bound `(4.6)` in $t$. -/
def IsSmoothDelayedVolterraGenerator (ν p T : ℝ) (u₀ : U) (L₀ L : ℝ → ℝ)
    (κ : ℝ → ℝ → E → E → U → E) : Prop :=
  1 / ν < p ∧ (∀ s, 0 ≤ L₀ s) ∧ (∀ s, 0 ≤ L s) ∧
  (∀ x y : E, ∀ u : U, AEStronglyMeasurable (fun q : ℝ × ℝ ↦ κ q.1 q.2 x y u)
    (volume.restrict (Set.Icc 0 T ×ˢ Set.Icc 0 T))) ∧
  (∀ q ∈ volterraSimplex T, ∀ u : U, ContDiff ℝ 1 (fun xy : E × E ↦ κ q.1 q.2 xy.1 xy.2 u)) ∧
  (∀ q ∈ volterraSimplex T, Continuous (fun w : E × E × U ↦ κ q.1 q.2 w.1 w.2.1 w.2.2) ∧
    Continuous (fun w : E × E × U ↦
      fderiv ℝ (fun xy : E × E ↦ κ q.1 q.2 xy.1 xy.2 w.2.2) (w.1, w.2.1))) ∧
  MemLpPlus L₀ (1 / ν) (volume.restrict (Set.Ioo 0 T)) ∧
  MemLpPlus L (p / (p * ν - 1)) (volume.restrict (Set.Ioo 0 T)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖κ t s 0 0 u₀‖ ≤ L₀ s) ∧
  (∀ q ∈ volterraSimplex T, ∀ x x' y y' : E, ∀ u u' : U,
    ‖κ q.1 q.2 x y u - κ q.1 q.2 x' y' u'‖ ≤ L q.2 * (‖x - x'‖ + ‖y - y'‖ + dist u u')) ∧
  ∃ K_ω ≥ 0, ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
    ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, ∀ u : U,
      ‖κ t s x y u - κ t' s x y u‖ ≤ K_ω * ω |t - t'| * (1 + ‖x‖ + ‖y‖)

theorem isSmoothDelayedVolterraGenerator_def (ν p T : ℝ) (u₀ : U) (L₀ L : ℝ → ℝ)
    (κ : ℝ → ℝ → E → E → U → E) :
    IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ =
      (1 / ν < p ∧ (∀ s, 0 ≤ L₀ s) ∧ (∀ s, 0 ≤ L s) ∧
        (∀ x y : E, ∀ u : U, AEStronglyMeasurable (fun q : ℝ × ℝ ↦ κ q.1 q.2 x y u)
          (volume.restrict (Set.Icc 0 T ×ˢ Set.Icc 0 T))) ∧
        (∀ q ∈ volterraSimplex T, ∀ u : U,
          ContDiff ℝ 1 (fun xy : E × E ↦ κ q.1 q.2 xy.1 xy.2 u)) ∧
        (∀ q ∈ volterraSimplex T, Continuous (fun w : E × E × U ↦ κ q.1 q.2 w.1 w.2.1 w.2.2) ∧
          Continuous (fun w : E × E × U ↦
            fderiv ℝ (fun xy : E × E ↦ κ q.1 q.2 xy.1 xy.2 w.2.2) (w.1, w.2.1))) ∧
        MemLpPlus L₀ (1 / ν) (volume.restrict (Set.Ioo 0 T)) ∧
        MemLpPlus L (p / (p * ν - 1)) (volume.restrict (Set.Ioo 0 T)) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖κ t s 0 0 u₀‖ ≤ L₀ s) ∧
        (∀ q ∈ volterraSimplex T, ∀ x x' y y' : E, ∀ u u' : U,
          ‖κ q.1 q.2 x y u - κ q.1 q.2 x' y' u'‖ ≤ L q.2 * (‖x - x'‖ + ‖y - y'‖ + dist u u')) ∧
        ∃ K_ω ≥ 0, ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
          ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, ∀ u : U,
            ‖κ t s x y u - κ t' s x y u‖ ≤ K_ω * ω |t - t'| * (1 + ‖x‖ + ‖y‖)) := by rfl

@[simp, grind =]
theorem isSmoothDelayedVolterraGenerator_iff {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → E → E → U → E} :
    IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ ↔
      1 / ν < p ∧ (∀ s, 0 ≤ L₀ s) ∧ (∀ s, 0 ≤ L s) ∧
      (∀ x y : E, ∀ u : U, AEStronglyMeasurable (fun q : ℝ × ℝ ↦ κ q.1 q.2 x y u)
        (volume.restrict (Set.Icc 0 T ×ˢ Set.Icc 0 T))) ∧
      (∀ q ∈ volterraSimplex T, ∀ u : U,
        ContDiff ℝ 1 (fun xy : E × E ↦ κ q.1 q.2 xy.1 xy.2 u)) ∧
      (∀ q ∈ volterraSimplex T, Continuous (fun w : E × E × U ↦ κ q.1 q.2 w.1 w.2.1 w.2.2) ∧
        Continuous (fun w : E × E × U ↦
          fderiv ℝ (fun xy : E × E ↦ κ q.1 q.2 xy.1 xy.2 w.2.2) (w.1, w.2.1))) ∧
      MemLpPlus L₀ (1 / ν) (volume.restrict (Set.Ioo 0 T)) ∧
      MemLpPlus L (p / (p * ν - 1)) (volume.restrict (Set.Ioo 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ‖κ t s 0 0 u₀‖ ≤ L₀ s) ∧
      (∀ q ∈ volterraSimplex T, ∀ x x' y y' : E, ∀ u u' : U,
        ‖κ q.1 q.2 x y u - κ q.1 q.2 x' y' u'‖ ≤ L q.2 * (‖x - x'‖ + ‖y - y'‖ + dist u u')) ∧
      ∃ K_ω ≥ 0, ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
        ∀ t ∈ Set.Icc 0 T, ∀ t' ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, ∀ u : U,
          ‖κ t s x y u - κ t' s x y u‖ ≤ K_ω * ω |t - t'| * (1 + ‖x‖ + ‖y‖) := by rfl

/-- Every smooth generator satisfying `(H)` (`IsSmoothDelayedVolterraGenerator`) with
$\nu \in (0, 1)$ satisfies the Carathéodory-Lipschitz generator condition
`IsDelayedVolterraGenerator`. -/
theorem IsSmoothDelayedVolterraGenerator.isDelayedVolterraGenerator
    {ν p T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    (hν : ν ∈ Set.Ioo 0 1) (hH : IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ) :
    IsDelayedVolterraGenerator ν p T u₀ L₀ L κ := by
  rw [isSmoothDelayedVolterraGenerator_iff] at hH
  rcases hH with ⟨hp, hL₀_nn, hL_nn, hmeas, -, -, hL₀_lp, hL_lp, hzero, hlip, -⟩
  have hsub : volterraSimplex T ⊆ Set.Icc 0 T ×ˢ Set.Icc 0 T := fun q hq ↦ by
    rw [mem_volterraSimplex_pair_iff] at hq
    exact ⟨⟨hq.1.trans hq.2.1.le, hq.2.2⟩, ⟨hq.1, hq.2.1.le.trans hq.2.2⟩⟩
  exact ⟨fun x y u ↦ (hmeas x y u).mono_measure (Measure.restrict_mono hsub le_rfl),
    fun q hq ↦ hzero q.1 (hsub hq).1 q.2 (hsub hq).2, hlip,
    (isDelayedVolterraKernelLp_of_eq4 hν hp hL₀_nn hL_nn hL₀_lp hL_lp).1⟩

/-- Concrete non-degenerate instantiation of `IsSmoothDelayedVolterraGenerator` on the autonomous
linear delayed generator $\kappa(t, s, x, y, u) = c_1 x + c_2 y$ for any $\nu \in \mathbb{R}$,
$p > 1 / \nu$, $T \in \mathbb{R}$, basepoint $u_0 \in U$, and scalars $c_1, c_2 \in \mathbb{R}$. -/
theorem isSmoothDelayedVolterraGenerator_linear {ν p : ℝ} (T : ℝ) (u₀ : U) (c₁ c₂ : ℝ)
    (hp : 1 / ν < p) :
    IsSmoothDelayedVolterraGenerator ν p T u₀ (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ max |c₁| |c₂|)
      (fun (_ _ : ℝ) (x y : E) (_ : U) ↦ c₁ • x + c₂ • y) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  let A : E × E →L[ℝ] E :=
    c₁ • ContinuousLinearMap.fst ℝ E E + c₂ • ContinuousLinearMap.snd ℝ E E
  have hA_eq : (fun xy : E × E ↦ c₁ • xy.1 + c₂ • xy.2) = A := rfl
  rw [isSmoothDelayedVolterraGenerator_iff]
  refine ⟨hp, fun _ ↦ le_rfl, fun _ ↦ (abs_nonneg c₁).trans (le_max_left _ _),
    fun _ _ _ ↦ aestronglyMeasurable_const,
    fun _ _ _ ↦ by rw [hA_eq]; exact A.contDiff,
    fun _ _ ↦ ⟨(continuous_const.smul continuous_fst).add
        (continuous_const.smul (continuous_fst.comp continuous_snd)),
      by simp_rw [hA_eq, A.fderiv]; exact continuous_const⟩,
    memLpPlus_iff.mpr ⟨1 / ν + 1, by linarith, memLp_const 0⟩,
    memLpPlus_iff.mpr ⟨p / (p * ν - 1) + 1, by linarith, memLp_const (max |c₁| |c₂|)⟩,
    fun _ _ _ _ ↦ by simp, ?_,
    0, le_rfl, 0, isModulusOfContinuity_zero, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩
  intro _ _ x x' y y' u u'
  have hrewrite : (c₁ • x + c₂ • y) - (c₁ • x' + c₂ • y') = c₁ • (x - x') + c₂ • (y - y') := by
    simp [smul_sub, add_sub_add_comm]
  rw [hrewrite]
  calc ‖c₁ • (x - x') + c₂ • (y - y')‖
      ≤ ‖c₁ • (x - x')‖ + ‖c₂ • (y - y')‖ := norm_add_le _ _
    _ = |c₁| * ‖x - x'‖ + |c₂| * ‖y - y'‖ := by simp [norm_smul]
    _ ≤ max |c₁| |c₂| * ‖x - x'‖ + max |c₁| |c₂| * ‖y - y'‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ ≤ max |c₁| |c₂| * (‖x - x'‖ + ‖y - y'‖ + dist u u') := by
        have hd : 0 ≤ dist u u' := dist_nonneg
        have hm : 0 ≤ max |c₁| |c₂| := (abs_nonneg c₁).trans (le_max_left _ _)
        nlinarith

end SmoothGenerator

/-! ### Section 4: Delayed Volterra Integral, Picard Operator, and $L^p$ Solutions -/

section PicardAndSolution

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weakly singular delayed Volterra integral operator
$(\mathcal{I} z)(t) = \int_0^t (t - s)^{-(1 - \nu)} \kappa(t, s, z(s), z(s - h), \upsilon(s))\,ds$
integrated over the open interval $(0, t)$. -/
noncomputable def delayedVolterraIntegral (ν h : ℝ) (κ : ℝ → ℝ → E → E → U → E)
    (υ : ℝ → U) (z : ℝ → E) (t : ℝ) : E :=
  ∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 - ν)) • κ t s (z s) (z (s - h)) (υ s)

theorem delayedVolterraIntegral_def (ν h : ℝ) (κ : ℝ → ℝ → E → E → U → E)
    (υ : ℝ → U) (z : ℝ → E) (t : ℝ) :
    delayedVolterraIntegral ν h κ υ z t =
      ∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 - ν)) • κ t s (z s) (z (s - h)) (υ s) := by rfl

/-- For $t \le 0$, the integration domain $(0, t)$ is empty and `delayedVolterraIntegral`
vanishes. -/
@[simp, grind =]
theorem delayedVolterraIntegral_of_nonpos {ν h : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {υ : ℝ → U} {z : ℝ → E} {t : ℝ} (ht : t ≤ 0) :
    delayedVolterraIntegral ν h κ υ z t = 0 := by
  rw [delayedVolterraIntegral_def, Set.Ioo_eq_empty_of_le ht, Measure.restrict_empty,
    integral_zero_measure]

/-- The Picard operator $\mathscr{T}[z]$ associated with the delayed singular Volterra state
equation `(4.1)`, vanishing for $t \le 0$ and equal to
$\zeta(t) + \int_0^t (t - s)^{-(1 - \nu)} \kappa(t, s, z(s), z(s - h), \upsilon(s))\,ds$
for $t > 0$. -/
noncomputable def delayedVolterraPicard (ν h : ℝ) (κ : ℝ → ℝ → E → E → U → E)
    (ζ : ℝ → E) (υ : ℝ → U) (z : ℝ → E) (t : ℝ) : E :=
  if t ≤ 0 then 0 else ζ t + delayedVolterraIntegral ν h κ υ z t

theorem delayedVolterraPicard_def (ν h : ℝ) (κ : ℝ → ℝ → E → E → U → E)
    (ζ : ℝ → E) (υ : ℝ → U) (z : ℝ → E) (t : ℝ) :
    delayedVolterraPicard ν h κ ζ υ z t =
      if t ≤ 0 then 0 else ζ t + delayedVolterraIntegral ν h κ υ z t := by rfl

/-- For $t \le 0$, `delayedVolterraPicard` evaluates to $0$. -/
@[simp, grind =]
theorem delayedVolterraPicard_of_nonpos {ν h : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {z : ℝ → E} {t : ℝ} (ht : t ≤ 0) :
    delayedVolterraPicard ν h κ ζ υ z t = 0 := by
  rw [delayedVolterraPicard_def]; split_ifs; rfl

/-- For $t > 0$, `delayedVolterraPicard` evaluates to $\zeta(t) + (\mathcal{I} z)(t)$. -/
@[simp, grind =]
theorem delayedVolterraPicard_of_pos {ν h : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {z : ℝ → E} {t : ℝ} (ht : 0 < t) :
    delayedVolterraPicard ν h κ ζ υ z t = ζ t + delayedVolterraIntegral ν h κ υ z t := by
  rw [delayedVolterraPicard_def]; split_ifs with h0; exacts [absurd h0 ht.not_ge, rfl]

/-- Strong $L^p$ solution predicate for the delayed singular Volterra state equation `(4.1)` on
$[-h, S]$: $\xi \in L^p([-h, S]; E)$, $\xi(t) = 0$ for almost every $t \in [-h, 0]$, and
$\xi(t) = \zeta(t) + (\mathcal{I} \xi)(t)$ for almost every $t \in [0, S]$. -/
def IsDelayedVolterraSolution (ν p h S : ℝ) (κ : ℝ → ℝ → E → E → U → E)
    (ζ : ℝ → E) (υ : ℝ → U) (ξ : ℝ → E) : Prop :=
  MemLp ξ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc (-h) 0), ξ t = 0) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 S), ξ t = ζ t + delayedVolterraIntegral ν h κ υ ξ t

theorem isDelayedVolterraSolution_def (ν p h S : ℝ) (κ : ℝ → ℝ → E → E → U → E)
    (ζ : ℝ → E) (υ : ℝ → U) (ξ : ℝ → E) :
    IsDelayedVolterraSolution ν p h S κ ζ υ ξ =
      (MemLp ξ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc (-h) 0), ξ t = 0) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc 0 S),
          ξ t = ζ t + delayedVolterraIntegral ν h κ υ ξ t) := by rfl

@[simp, grind =]
theorem isDelayedVolterraSolution_iff {ν p h S : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E} :
    IsDelayedVolterraSolution ν p h S κ ζ υ ξ ↔
      MemLp ξ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc (-h) 0), ξ t = 0) ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc 0 S),
          ξ t = ζ t + delayedVolterraIntegral ν h κ υ ξ t := by rfl

/-- $L^p([-h, S]; E)$ membership of a solution to `(4.1)`. -/
theorem IsDelayedVolterraSolution.memLp {ν p h S : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E} (hξ : IsDelayedVolterraSolution ν p h S κ ζ υ ξ) :
    MemLp ξ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S)) := hξ.1

/-- Almost-everywhere vanishing on $[-h, 0]$ of a solution to `(4.1)`. -/
theorem IsDelayedVolterraSolution.ae_zero_nonpos {ν p h S : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E} (hξ : IsDelayedVolterraSolution ν p h S κ ζ υ ξ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc (-h) 0), ξ t = 0 := hξ.2.1

/-- Almost-everywhere Volterra integral identity on $[0, S]$ of a solution to `(4.1)`. -/
theorem IsDelayedVolterraSolution.ae_eq_nonneg {ν p h S : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E} (hξ : IsDelayedVolterraSolution ν p h S κ ζ υ ξ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 S), ξ t = ζ t + delayedVolterraIntegral ν h κ υ ξ t := hξ.2.2

/-- Fixed-point characterization of `IsDelayedVolterraSolution`: for $h \ge 0$ and $S \ge 0$, $\xi$
solves `(4.1)` on $[-h, S]$ if and only if $\xi \in L^p([-h, S]; E)$ and $\xi$ coincides almost
everywhere on $[-h, S]$ with `delayedVolterraPicard ν h κ ζ υ ξ`. -/
theorem isDelayedVolterraSolution_iff_ae_eq_picard {ν p h S : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E} (hh : 0 ≤ h) (hS : 0 ≤ S) :
    IsDelayedVolterraSolution ν p h S κ ζ υ ξ ↔
      MemLp ξ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S)) ∧
        ξ =ᵐ[volume.restrict (Set.Icc (-h) S)] delayedVolterraPicard ν h κ ζ υ ξ := by
  have hunion : Set.Icc (-h) S = Set.Icc (-h) 0 ∪ Set.Icc 0 S :=
    (Set.Icc_union_Icc_eq_Icc (by linarith) hS).symm
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  rw [isDelayedVolterraSolution_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h0, hpos⟩ ↦ ?_, fun hae ↦ ?_⟩
  · rw [Filter.EventuallyEq, hunion, ae_restrict_union_iff]
    exact ⟨(ae_restrict_mem measurableSet_Icc).mp (h0.mono fun _ ht0 ht ↦ by
        rw [ht0, delayedVolterraPicard_of_nonpos ht.2]),
      by filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0, hpos]
          with t ht ht_ne ht_eq
         rw [ht_eq, delayedVolterraPicard_of_pos (lt_of_le_of_ne' ht.1 ht_ne)]⟩
  · rw [Filter.EventuallyEq, hunion, ae_restrict_union_iff] at hae
    exact ⟨(ae_restrict_mem measurableSet_Icc).mp (hae.1.mono fun _ ht_eq ht ↦ by
        rwa [delayedVolterraPicard_of_nonpos ht.2] at ht_eq),
      by filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0, hae.2]
          with t ht ht_ne ht_eq
         rwa [delayedVolterraPicard_of_pos (lt_of_le_of_ne' ht.1 ht_ne)] at ht_eq⟩

private lemma ae_shift_eq_on_Ioo {α : Type*} {h S t : ℝ} {z₁ z₂ : ℝ → α}
    (hh : 0 ≤ h) (ht : t ≤ S) (hz : z₁ =ᵐ[volume.restrict (Set.Icc (-h) S)] z₂) :
    (∀ᵐ s ∂volume.restrict (Set.Ioo 0 t), z₁ s = z₂ s) ∧
      (∀ᵐ s ∂volume.restrict (Set.Ioo 0 t), z₁ (s - h) = z₂ (s - h)) := by
  have hsub1 : Set.Ioo 0 t ⊆ Set.Icc (-h) S := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le.trans ht⟩
  have hz_all : ∀ᵐ u ∂volume, u ∈ Set.Icc (-h) S → z₁ u = z₂ u :=
    (ae_restrict_iff' measurableSet_Icc).mp hz
  have hz_shift : ∀ᵐ s ∂volume, s - h ∈ Set.Icc (-h) S → z₁ (s - h) = z₂ (s - h) :=
    (measurePreserving_sub_const h).quasiMeasurePreserving.ae hz_all
  refine ⟨ae_mono (Measure.restrict_mono hsub1 le_rfl) hz, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hz_shift] with s hs hsh
  exact hsh ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Pointwise invariance of `delayedVolterraIntegral` on $(-\infty, S]$ under almost-everywhere
modifications of $z$ on $[-h, S]$ and of $\upsilon$ on $(0, S)$. -/
theorem delayedVolterraIntegral_congr_ae {ν h S t : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {υ₁ υ₂ : ℝ → U} {z₁ z₂ : ℝ → E} (hh : 0 ≤ h) (ht : t ≤ S)
    (hυ : υ₁ =ᵐ[volume.restrict (Set.Ioo 0 S)] υ₂)
    (hz : z₁ =ᵐ[volume.restrict (Set.Icc (-h) S)] z₂) :
    delayedVolterraIntegral ν h κ υ₁ z₁ t = delayedVolterraIntegral ν h κ υ₂ z₂ t := by
  obtain ⟨hz0, hzh⟩ := ae_shift_eq_on_Ioo hh ht hz
  have hυ_t : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t), υ₁ s = υ₂ s :=
    ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht) le_rfl) hυ
  rw [delayedVolterraIntegral_def, delayedVolterraIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [hz0, hzh, hυ_t] with s hs1 hs2 hs3
  rw [hs1, hs2, hs3]

/-- Almost-everywhere invariance of `delayedVolterraPicard` on $[-h, S]$ under almost-everywhere
modifications of $\zeta$, $\upsilon$, and $z$. -/
theorem delayedVolterraPicard_congr_ae {ν h S : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ₁ ζ₂ : ℝ → E} {υ₁ υ₂ : ℝ → U} {z₁ z₂ : ℝ → E} (hh : 0 ≤ h)
    (hζ : ζ₁ =ᵐ[volume.restrict (Set.Icc (-h) S)] ζ₂)
    (hυ : υ₁ =ᵐ[volume.restrict (Set.Ioo 0 S)] υ₂)
    (hz : z₁ =ᵐ[volume.restrict (Set.Icc (-h) S)] z₂) :
    delayedVolterraPicard ν h κ ζ₁ υ₁ z₁ =ᵐ[volume.restrict (Set.Icc (-h) S)]
      delayedVolterraPicard ν h κ ζ₂ υ₂ z₂ := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, hζ] with t ht hζt
  by_cases ht0 : t ≤ 0
  · simp [ht0]
  · push Not at ht0
    rw [delayedVolterraPicard_of_pos ht0, delayedVolterraPicard_of_pos ht0, hζt,
      delayedVolterraIntegral_congr_ae hh ht.2 hυ hz]

/-- Almost-everywhere congruence of `IsDelayedVolterraSolution`: if $h \ge 0$, $S \ge 0$,
$\xi_1 = \xi_2$ almost everywhere on $[-h, S]$, and $\xi_1$ solves `(4.1)` on $[-h, S]$, then
$\xi_2$ also solves `(4.1)` on $[-h, S]$. -/
theorem IsDelayedVolterraSolution.congr_ae {ν p h S : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ₁ ξ₂ : ℝ → E} (hh : 0 ≤ h) (hS : 0 ≤ S)
    (hξ : IsDelayedVolterraSolution ν p h S κ ζ υ ξ₁)
    (hae : ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) S)] ξ₂) :
    IsDelayedVolterraSolution ν p h S κ ζ υ ξ₂ := by
  rw [isDelayedVolterraSolution_iff_ae_eq_picard hh hS] at hξ ⊢
  exact ⟨hξ.1.ae_eq hae, hae.symm.trans (hξ.2.trans
    (delayedVolterraPicard_congr_ae hh Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hae))⟩

/-- Restriction of a solution of `(4.1)` from $[-h, S_2]$ to any sub-horizon $[-h, S_1]$ with
$S_1 \le S_2$. -/
theorem IsDelayedVolterraSolution.mono_horizon {ν p h S₁ S₂ : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E} (hS : S₁ ≤ S₂)
    (hξ : IsDelayedVolterraSolution ν p h S₂ κ ζ υ ξ) :
    IsDelayedVolterraSolution ν p h S₁ κ ζ υ ξ :=
  ⟨hξ.memLp.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right hS) le_rfl),
    hξ.ae_zero_nonpos,
    ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hS) le_rfl) hξ.ae_eq_nonneg⟩

/-- Prefix invariance of `delayedVolterraPicard`: if $\xi$ solves `(4.1)` on $[-h, a]$ ($h \ge 0$,
$a \ge 0$) and $z$ agrees with $\xi$ almost everywhere on $[-h, a]$, then
`delayedVolterraPicard ν h κ ζ υ z` also agrees with $\xi$ almost everywhere on $[-h, a]$. -/
theorem delayedVolterraPicard_ae_eq_on_prefix {ν p h a : ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ z : ℝ → E} (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hξ : IsDelayedVolterraSolution ν p h a κ ζ υ ξ)
    (hz : z =ᵐ[volume.restrict (Set.Icc (-h) a)] ξ) :
    delayedVolterraPicard ν h κ ζ υ z =ᵐ[volume.restrict (Set.Icc (-h) a)] ξ :=
  (delayedVolterraPicard_congr_ae hh Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hz).trans
    ((isDelayedVolterraSolution_iff_ae_eq_picard hh ha).mp hξ).2.symm

end PicardAndSolution

/-! ### Section 5: Joint Slice Regularity, Global $L^p$ Mapping, and Local Step-Contraction -/

section SliceHelpers

private lemma aestronglyMeasurable_comp_snd_volterraSimplex {β : Type*} [PseudoMetricSpace β]
    {S : ℝ} (b₀ : β) {f : ℝ → β} (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 S))) :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.2) (volume.restrict (volterraSimplex S)) := by
  classical
  let f' : ℝ → β := (Set.Ioo 0 S).piecewise f (fun _ ↦ b₀)
  have hf' : AEStronglyMeasurable f' volume :=
    AEStronglyMeasurable.piecewise measurableSet_Ioo.nullMeasurableSet hf aestronglyMeasurable_const
  have hcomp : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f' q.2) volume := by
    rw [Measure.volume_eq_prod]; exact hf'.comp_snd (μ := volume)
  have hnull : volume ((Set.univ : Set ℝ) ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine (hcomp.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_volterraSimplex S),
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with q hq hq0
  rw [mem_volterraSimplex_pair_iff] at hq
  exact Set.piecewise_eq_of_mem _ _ _
    ⟨lt_of_le_of_ne' hq.1 fun hs0 ↦ hq0 ⟨trivial, hs0⟩, hq.2.1.trans_le hq.2.2⟩

private lemma aestronglyMeasurable_shift_Ioo {E : Type*} [NormedAddCommGroup E]
    {h a b : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) {z : ℝ → E}
    (hz : AEStronglyMeasurable z (volume.restrict (Set.Icc (-h) b))) :
    AEStronglyMeasurable (fun s ↦ z (s - h)) (volume.restrict (Set.Ioo a b)) := by
  have hind : AEStronglyMeasurable ((Set.Icc (-h) b).indicator z) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hz
  have hshift := hind.comp_quasiMeasurePreserving
    (measurePreserving_sub_const h).quasiMeasurePreserving
  refine (hshift.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hmem : s - h ∈ Set.Icc (-h) b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  exact Set.indicator_of_mem hmem z

private lemma memLp_and_eLpNorm_shift_le {E : Type*} [NormedAddCommGroup E]
    {p h a b : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) {z : ℝ → E}
    (hz : MemLp z (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) b))) :
    MemLp (fun s ↦ z (s - h)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b)) ∧
      eLpNorm (fun s ↦ z (s - h)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b)) ≤
        eLpNorm z (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) b)) := by
  let Z : ℝ → E := (Set.Icc (-h) b).indicator z
  have hZ : MemLp Z (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hz
  have hZ_shift : MemLp (fun s ↦ Z (s - h)) (ENNReal.ofReal p) volume :=
    hZ.comp_measurePreserving (measurePreserving_sub_const h)
  have hae : (fun s ↦ Z (s - h)) =ᵐ[volume.restrict (Set.Ioo a b)] fun s ↦ z (s - h) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hmem : s - h ∈ Set.Icc (-h) b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact Set.indicator_of_mem hmem z
  refine ⟨(hZ_shift.mono_measure Measure.restrict_le_self).ae_eq hae, ?_⟩
  calc eLpNorm (fun s ↦ z (s - h)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b))
      = eLpNorm (fun s ↦ Z (s - h)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a b)) :=
        eLpNorm_congr_ae hae.symm
    _ ≤ eLpNorm (fun s ↦ Z (s - h)) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm Z (ENNReal.ofReal p) volume :=
        eLpNorm_comp_measurePreserving hZ.aestronglyMeasurable (measurePreserving_sub_const h)
    _ = eLpNorm z (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) b)) :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet

private lemma memLp_and_eLpNorm_shift_sub_le_step {E : Type*} [NormedAddCommGroup E]
    {p h a δ : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) {z₁ z₂ : ℝ → E}
    (hz₁ : MemLp z₁ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ))))
    (hz₂ : MemLp z₂ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ))))
    (hagree : z₁ =ᵐ[volume.restrict (Set.Icc (-h) a)] z₂) :
    MemLp (fun s ↦ z₁ (s - h) - z₂ (s - h)) (ENNReal.ofReal p)
        (volume.restrict (Set.Ioo a (a + δ))) ∧
      eLpNorm (fun s ↦ z₁ (s - h) - z₂ (s - h)) (ENNReal.ofReal p)
          (volume.restrict (Set.Ioo a (a + δ))) ≤
        eLpNorm (z₁ - z₂) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a (a + δ))) := by
  have hsub : Set.Ioo a (a + δ) ⊆ Set.Icc (-h) (a + δ) := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  have hdiff_Ioo : MemLp (z₁ - z₂) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a (a + δ))) :=
    (hz₁.sub hz₂).mono_measure (Measure.restrict_mono hsub le_rfl)
  let D : ℝ → E := (Set.Ioo a (a + δ)).indicator (z₁ - z₂)
  have hD : MemLp D (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hdiff_Ioo
  have hD_shift : MemLp (fun s ↦ D (s - h)) (ENNReal.ofReal p) volume :=
    hD.comp_measurePreserving (measurePreserving_sub_const h)
  have hagree_shift : ∀ᵐ s ∂volume, s - h ∈ Set.Icc (-h) a → z₁ (s - h) = z₂ (s - h) :=
    (measurePreserving_sub_const h).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Icc).mp hagree)
  have hae : (fun s ↦ D (s - h)) =ᵐ[volume.restrict (Set.Ioo a (a + δ))]
      fun s ↦ z₁ (s - h) - z₂ (s - h) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hagree_shift]
      with s hs hsh
    by_cases hle : s - h ≤ a
    · have hnot : s - h ∉ Set.Ioo a (a + δ) := fun hm ↦ hle.not_gt hm.1
      have heq : z₁ (s - h) = z₂ (s - h) := hsh ⟨by linarith [hs.1], hle⟩
      simp [D, hnot, heq]
    · push Not at hle
      have hmem : s - h ∈ Set.Ioo a (a + δ) := ⟨hle, by linarith [hs.2]⟩
      simp [D, hmem]
  refine ⟨(hD_shift.mono_measure Measure.restrict_le_self).ae_eq hae, ?_⟩
  calc eLpNorm (fun s ↦ z₁ (s - h) - z₂ (s - h)) (ENNReal.ofReal p)
          (volume.restrict (Set.Ioo a (a + δ)))
      = eLpNorm (fun s ↦ D (s - h)) (ENNReal.ofReal p)
          (volume.restrict (Set.Ioo a (a + δ))) := eLpNorm_congr_ae hae.symm
    _ ≤ eLpNorm (fun s ↦ D (s - h)) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm D (ENNReal.ofReal p) volume :=
        eLpNorm_comp_measurePreserving hD.aestronglyMeasurable (measurePreserving_sub_const h)
    _ = eLpNorm (z₁ - z₂) (ENNReal.ofReal p) (volume.restrict (Set.Ioo a (a + δ))) :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet

/-- Two-parameter singular Volterra slice regularity and $L^p$ norm estimate: if
$K : \mathbb{R} \times \mathbb{R} \to F$ is almost everywhere strongly measurable on
`volterraSimplex b` and satisfies $\|K(t, s)\| \le \varphi(s)$ for all $t \in (a, a + \delta)$ and
$s \in (a, t)$ with $\varphi \in L^q(a, b)$, then for almost every $t \in (a, a + \delta)$ the
slice $s \mapsto (t - s)^{-(1 - \nu)} K(t, s)$ is integrable on $(a, t)$, and the slice integral
belongs to $L^p(a, a + \delta; F)$ with explicit fractional convolution norm bound. -/
theorem volterraSlice_memLp_and_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ν p q r a b δ : ℝ} (hν : ν ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - ν))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    (ha : 0 ≤ a) (hδ0 : 0 < δ) (hδ : δ ≤ b - a) {K : ℝ × ℝ → F} {φ : ℝ → ℝ}
    (hK : AEStronglyMeasurable K (volume.restrict (volterraSimplex b)))
    (hφ : MemLp φ (ENNReal.ofReal q) (volume.restrict (Set.Ioo a b)))
    (hdom : ∀ t ∈ Set.Ioo a (a + δ), ∀ s ∈ Set.Ioo a t, ‖K (t, s)‖ ≤ φ s) :
    (∀ᵐ t ∂volume.restrict (Set.Ioo a (a + δ)),
      IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • K (t, s)) (Set.Ioo a t) volume) ∧
    MemLp (fun t ↦ ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • K (t, s))
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo a (a + δ))) ∧
    (∫ t in Set.Ioo a (a + δ), ‖∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • K (t, s)‖ ^ p) ^
        (1 / p) ≤
      (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) *
        (∫ s in Set.Ioo a b, |φ s| ^ q) ^ (1 / q) := by
  let D : Set (ℝ × ℝ) := {q | q.1 ∈ Set.Ioo a (a + δ) ∧ q.2 ∈ Set.Ioo a q.1}
  have hD_meas : MeasurableSet D :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have hD_sub : D ⊆ volterraSimplex b := fun w hw ↦ by
    rw [mem_volterraSimplex_pair_iff]
    exact ⟨ha.trans hw.2.1.le, hw.2.2, hw.1.2.le.trans (by linarith)⟩
  let G : ℝ × ℝ → F := D.indicator fun w ↦ (w.1 - w.2) ^ (-(1 - ν)) • K w
  have hG_vol : AEStronglyMeasurable G volume :=
    (aestronglyMeasurable_indicator_iff hD_meas).mpr
      (((measurable_fst.sub measurable_snd).pow_const _).aestronglyMeasurable.smul
        (hK.mono_measure (Measure.restrict_mono hD_sub le_rfl)))
  have hG_prod : AEStronglyMeasurable G (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hG_ind : ∀ t ∈ Set.Ioo a (a + δ),
      (fun s ↦ G (t, s)) = (Set.Ioo a t).indicator fun s ↦ (t - s) ^ (-(1 - ν)) • K (t, s) := by
    intro t ht; ext s
    by_cases hs : s ∈ Set.Ioo a t
    · have hm : (t, s) ∈ D := ⟨ht, hs⟩; simp [G, hm, hs]
    · have hm : (t, s) ∉ D := fun h ↦ hs h.2; simp [G, hm, hs]
  have hslice_int_meas : AEStronglyMeasurable
      (fun t ↦ ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • K (t, s))
      (volume.restrict (Set.Ioo a (a + δ))) := by
    refine (hG_prod.integral_prod_right'.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hG_ind t ht, integral_indicator measurableSet_Ioo]
  obtain ⟨hae_φ, hmem_φ, hbound_φ⟩ :=
    singular_volterra_lp_bound hν hr1 hr2 hp hq hpqr hδ0 hδ hφ
  have hae_K : ∀ᵐ t ∂volume.restrict (Set.Ioo a (a + δ)),
      IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • K (t, s)) (Set.Ioo a t) volume ∧
      ‖∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • K (t, s)‖ ≤
        ∫ s in Set.Ioo a t, φ s / (t - s) ^ (1 - ν) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hG_prod.prodMk_left, hae_φ] with t ht hGt hφt
    rw [hG_ind t ht, aestronglyMeasurable_indicator_iff measurableSet_Ioo] at hGt
    have hpt_le : ∀ s ∈ Set.Ioo a t,
        ‖(t - s) ^ (-(1 - ν)) • K (t, s)‖ ≤ φ s / (t - s) ^ (1 - ν) := fun s hs ↦ by
      have hts : 0 < t - s := sub_pos.mpr hs.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hts.le _),
        Real.rpow_neg hts.le, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hdom t ht s hs) (Real.rpow_nonneg hts.le _)
    have hint_t : IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • K (t, s)) (Set.Ioo a t) volume :=
      hφt.mono' hGt ((ae_restrict_mem measurableSet_Ioo).mono hpt_le)
    exact ⟨hint_t, (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on hint_t.norm hφt measurableSet_Ioo hpt_le)⟩
  have hmem_K : MemLp (fun t ↦ ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • K (t, s))
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo a (a + δ))) :=
    hmem_φ.mono' hslice_int_meas (hae_K.mono fun _ ht ↦ ht.2)
  have hint_le := integral_rpow_le_of_eLpNorm_le_one hp hmem_K hmem_φ
    (eLpNorm_mono_ae hslice_int_meas (hae_K.mono fun _ ht ↦ ht.2.trans (le_abs_self _)))
  simp only [Real.norm_eq_abs] at hint_le
  exact ⟨hae_K.mono fun _ ht ↦ ht.1, hmem_K, hint_le.trans hbound_φ⟩

end SliceHelpers

section SimplexMeasurability

variable {E U : Type*} [NormedAddCommGroup E]
  [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U]

/-- Joint Carathéodory measurability on `volterraSimplex S` ($S \le T$) of the composed generator
$(t, s) \mapsto \kappa(t, s, z_1(s), z_2(s - h), \upsilon(s))$ when $U$ is a separable metric space
with measurable open sets, $z_1$ is almost everywhere strongly measurable on $(0, S)$, $z_2$ is
almost everywhere strongly measurable on $[-h, S]$, and $\upsilon$ is almost everywhere measurable
on $(0, S)$. -/
theorem aestronglyMeasurable_generator_comp_simplex
    {ν p h S T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {z₁ z₂ : ℝ → E} {υ : ℝ → U} (hh : 0 ≤ h) (hST : S ≤ T)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hz₁ : AEStronglyMeasurable z₁ (volume.restrict (Set.Ioo 0 S)))
    (hz₂ : AEStronglyMeasurable z₂ (volume.restrict (Set.Icc (-h) S)))
    (hυ : AEMeasurable υ (volume.restrict (Set.Ioo 0 S))) :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ κ q.1 q.2 (z₁ q.2) (z₂ (q.2 - h)) (υ q.2))
      (volume.restrict (volterraSimplex S)) := by
  have : SecondCountableTopology U := UniformSpace.secondCountable_of_separable U
  have hGS : IsDelayedVolterraGenerator ν p S u₀ L₀ L κ := hG.mono_horizon hST
  have hz₁_s := aestronglyMeasurable_comp_snd_volterraSimplex (0 : E) hz₁
  have hz₂_s := aestronglyMeasurable_comp_snd_volterraSimplex (0 : E)
    (aestronglyMeasurable_shift_Ioo hh le_rfl hz₂)
  have hυ_s := aestronglyMeasurable_comp_snd_volterraSimplex u₀ hυ.aestronglyMeasurable
  refine aestronglyMeasurable_caratheodory
    (Φ := fun q (w : E × E × U) ↦ κ q.1 q.2 w.1 w.2.1 w.2.2)
    (fun w ↦ hGS.aestronglyMeasurable w.1 w.2.1 w.2.2) ?_ (hz₁_s.prodMk (hz₂_s.prodMk hυ_s))
  filter_upwards [ae_restrict_mem (measurableSet_volterraSimplex S)] with q hq
  exact hGS.continuous_uncurry hq

/-- Almost-everywhere slice integrability and $L^p(0, S)$ membership of the scalar norm-difference
singular Volterra integral
$t \mapsto \int_0^t \frac{\|\kappa(t, s, z_1(s), z_1(s - h), \upsilon_1(s)) -
\kappa(t, s, z_2(s), z_2(s - h), \upsilon_2(s))\|}{(t - s)^{1 - \nu}}\,ds$ appearing in the
stability estimate `(4.8)`. -/
theorem memLp_volterraNormSubIntegral
    {ν p h S T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {υ₁ υ₂ : ℝ → U} {z₁ z₂ : ℝ → E}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 ≤ p) (hh : 0 ≤ h) (hS0 : 0 < S) (hST : S ≤ T)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hυ₁ : MemControlLp u₀ p T υ₁) (hυ₂ : MemControlLp u₀ p T υ₂)
    (hz₁ : MemLp z₁ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S)))
    (hz₂ : MemLp z₂ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S))) :
    (∀ᵐ t ∂volume.restrict (Set.Ioo 0 S), IntegrableOn
      (fun s ↦ ‖κ t s (z₁ s) (z₁ (s - h)) (υ₁ s) - κ t s (z₂ s) (z₂ (s - h)) (υ₂ s)‖ /
        (t - s) ^ (1 - ν)) (Set.Ioo 0 t) volume) ∧
    MemLp (fun t ↦ ∫ s in Set.Ioo 0 t,
      ‖κ t s (z₁ s) (z₁ (s - h)) (υ₁ s) - κ t s (z₂ s) (z₂ (s - h)) (υ₂ s)‖ /
        (t - s) ^ (1 - ν)) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 S)) := by
  obtain ⟨q, hq1, r, hr1, _, _, hr2, hpqr, -, hL_mul⟩ :=
    hG.kernelLp.exists_volterra_exponents hν hp
  let μS : Measure ℝ := volume.restrict (Set.Ioo 0 S)
  have hsub_ST : Set.Ioo 0 S ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right hST
  have hsub_Icc : Set.Ioo 0 S ⊆ Set.Icc (-h) S := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  obtain ⟨hυ₁_meas, hυ₁_lp⟩ := memControlLp_iff.mp hυ₁
  obtain ⟨hυ₂_meas, hυ₂_lp⟩ := memControlLp_iff.mp hυ₂
  have hυ₁_S : AEMeasurable υ₁ μS := hυ₁_meas.mono_measure (Measure.restrict_mono hsub_ST le_rfl)
  have hυ₂_S : AEMeasurable υ₂ μS := hυ₂_meas.mono_measure (Measure.restrict_mono hsub_ST le_rfl)
  have hdist_meas : AEStronglyMeasurable (fun s ↦ dist (υ₁ s) (υ₂ s)) μS :=
    (continuous_dist.measurable.comp_aemeasurable (hυ₁_S.prodMk hυ₂_S)).aestronglyMeasurable
  have hdist_lp : MemLp (fun s ↦ dist (υ₁ s) (υ₂ s)) (ENNReal.ofReal p) μS := by
    refine ((hυ₁_lp.mono_measure (Measure.restrict_mono hsub_ST le_rfl)).add
      (hυ₂_lp.mono_measure (Measure.restrict_mono hsub_ST le_rfl))).mono' hdist_meas ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact dist_triangle_right (υ₁ s) (υ₂ s) u₀
  have hdiff_S := (hz₁.sub hz₂).mono_measure (Measure.restrict_mono hsub_Icc le_rfl)
  obtain ⟨hshift_S, -⟩ := memLp_and_eLpNorm_shift_le hh le_rfl (hz₁.sub hz₂)
  let g : ℝ → ℝ := fun s ↦ ‖z₁ s - z₂ s‖ + ‖z₁ (s - h) - z₂ (s - h)‖ + dist (υ₁ s) (υ₂ s)
  obtain ⟨hLg_lp, -⟩ := hL_mul hsub_ST ((hdiff_S.norm.add hshift_S.norm).add hdist_lp)
  have hK₁_meas := aestronglyMeasurable_generator_comp_simplex hh hST hG
    (hz₁.mono_measure (Measure.restrict_mono hsub_Icc le_rfl)).aestronglyMeasurable
    hz₁.aestronglyMeasurable hυ₁_S
  have hK₂_meas := aestronglyMeasurable_generator_comp_simplex hh hST hG
    (hz₂.mono_measure (Measure.restrict_mono hsub_Icc le_rfl)).aestronglyMeasurable
    hz₂.aestronglyMeasurable hυ₂_S
  let Knorm : ℝ × ℝ → ℝ := fun w ↦
    ‖κ w.1 w.2 (z₁ w.2) (z₁ (w.2 - h)) (υ₁ w.2) - κ w.1 w.2 (z₂ w.2) (z₂ (w.2 - h)) (υ₂ w.2)‖
  have hKnorm_meas : AEStronglyMeasurable Knorm (volume.restrict (volterraSimplex S)) :=
    (hK₁_meas.sub hK₂_meas).norm
  have hdom : ∀ t ∈ Set.Ioo (0 : ℝ) (0 + S), ∀ s ∈ Set.Ioo 0 t, ‖Knorm (t, s)‖ ≤ L s * g s := by
    intro t ht s hs; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hG.norm_sub_le (mem_volterraSimplex_iff.mpr ⟨hs.1.le, hs.2, by linarith [ht.2]⟩)
      (z₁ s) (z₂ s) (z₁ (s - h)) (z₂ (s - h)) (υ₁ s) (υ₂ s)
  obtain ⟨hae_int, hmem_K, -⟩ :=
    volterraSlice_memLp_and_bound hν hr1 hr2 hp hq1 hpqr le_rfl hS0 (by linarith)
      hKnorm_meas hLg_lp hdom
  rw [zero_add] at hae_int hmem_K
  have hpt : ∀ t, Set.EqOn (fun s : ℝ ↦ (t - s) ^ (-(1 - ν)) • Knorm (t, s))
      (fun s : ℝ ↦ Knorm (t, s) / (t - s) ^ (1 - ν)) (Set.Ioo 0 t) := fun t s hs ↦ by
    dsimp only; rw [smul_eq_mul, Real.rpow_neg (sub_pos.mpr hs.2).le, inv_mul_eq_div]
  have hint_eq : ∀ t, (∫ s in Set.Ioo 0 t, (t - s) ^ (-(1 - ν)) • Knorm (t, s)) =
      ∫ s in Set.Ioo 0 t, Knorm (t, s) / (t - s) ^ (1 - ν) :=
    fun t ↦ setIntegral_congr_fun measurableSet_Ioo (hpt t)
  exact ⟨hae_int.mono fun t ht ↦ ht.congr_fun (hpt t) measurableSet_Ioo,
    by simpa only [hint_eq] using hmem_K⟩

end SimplexMeasurability

section RegularityAndStepContraction

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U]

/-- Global $L^p$ mapping and quantitative norm bound `(4.9)`–`(4.11)` for
`delayedVolterraIntegral` on $(0, S)$ ($0 < S \le T$): for any admissible control
$\upsilon \in \mathscr{U}^p[0, T]$ and trajectory $z \in L^p([-h, S]; E)$, the integrand of
`delayedVolterraIntegral` is integrable on $(0, t)$ for almost every $t \in (0, S)$, and
`delayedVolterraIntegral ν h κ υ z` belongs to $L^p((0, S); E)$ with the explicit `(4.11)` norm
estimate. -/
theorem delayedVolterraIntegral_memLp_and_bound
    {ν p q r h S T C_L : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {υ : ℝ → U} {z : ℝ → E}
    (hν : ν ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - ν))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    (hh : 0 ≤ h) (hS0 : 0 < S) (hST : S ≤ T) (hCL0 : 0 ≤ C_L)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hL₀_q : MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hL_mul : ∀ ⦃A : Set ℝ⦄, A ⊆ Set.Ioo 0 T → ∀ ⦃g : ℝ → ℝ⦄,
      MemLp g (ENNReal.ofReal p) (volume.restrict A) →
        MemLp (fun s ↦ L s * g s) (ENNReal.ofReal q) (volume.restrict A) ∧
        (∫ s in A, |L s * g s| ^ q) ^ (1 / q) ≤ C_L * (∫ s in A, |g s| ^ p) ^ (1 / p))
    (hυ : MemControlLp u₀ p T υ)
    (hz : MemLp z (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S))) :
    (∀ᵐ t ∂volume.restrict (Set.Ioo 0 S),
      IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • κ t s (z s) (z (s - h)) (υ s))
        (Set.Ioo 0 t) volume) ∧
    MemLp (delayedVolterraIntegral ν h κ υ z) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 S)) ∧
    (∫ t in Set.Ioo 0 S, ‖delayedVolterraIntegral ν h κ υ z t‖ ^ p) ^ (1 / p) ≤
      (S ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) *
        ((∫ s in Set.Ioo 0 T, |L₀ s| ^ q) ^ (1 / q) +
          C_L * (2 * (∫ s in Set.Icc (-h) S, ‖z s‖ ^ p) ^ (1 / p) +
            (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p))) := by
  let μS : Measure ℝ := volume.restrict (Set.Ioo 0 S)
  have hsub_ST : Set.Ioo 0 S ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right hST
  have hsub_Icc : Set.Ioo 0 S ⊆ Set.Icc (-h) S := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  obtain ⟨hυ_meas_T, hυ_lp_T⟩ := memControlLp_iff.mp hυ
  have hz_S : MemLp z (ENNReal.ofReal p) μS :=
    hz.mono_measure (Measure.restrict_mono hsub_Icc le_rfl)
  obtain ⟨hzh_S, hzh_norm⟩ := memLp_and_eLpNorm_shift_le hh le_rfl hz
  have hυ_S : MemLp (fun s ↦ dist (υ s) u₀) (ENNReal.ofReal p) μS :=
    hυ_lp_T.mono_measure (Measure.restrict_mono hsub_ST le_rfl)
  let g : ℝ → ℝ := fun s ↦ ‖z s‖ + ‖z (s - h)‖ + dist (υ s) u₀
  have hg_lp : MemLp g (ENNReal.ofReal p) μS := (hz_S.norm.add hzh_S.norm).add hυ_S
  obtain ⟨hLg_lp, hLg_bound⟩ := hL_mul hsub_ST hg_lp
  have hL₀_S : MemLp L₀ (ENNReal.ofReal q) μS :=
    hL₀_q.mono_measure (Measure.restrict_mono hsub_ST le_rfl)
  let φ : ℝ → ℝ := fun s ↦ L₀ s + L s * g s
  have hφ_lp : MemLp φ (ENNReal.ofReal q) μS := hL₀_S.add hLg_lp
  have hK_meas := aestronglyMeasurable_generator_comp_simplex hh hST hG hz_S.aestronglyMeasurable
    hz.aestronglyMeasurable (hυ_meas_T.mono_measure (Measure.restrict_mono hsub_ST le_rfl))
  have hdom : ∀ t ∈ Set.Ioo (0 : ℝ) (0 + S), ∀ s ∈ Set.Ioo 0 t,
      ‖κ t s (z s) (z (s - h)) (υ s)‖ ≤ φ s := fun t ht s hs ↦
    hG.norm_le (mem_volterraSimplex_iff.mpr ⟨hs.1.le, hs.2, by linarith [ht.2]⟩)
      (z s) (z (s - h)) (υ s)
  obtain ⟨hae_int, hmem_slice, hbound_slice⟩ :=
    volterraSlice_memLp_and_bound hν hr1 hr2 hp hq hpqr le_rfl hS0 (by linarith) hK_meas hφ_lp hdom
  rw [zero_add] at hae_int hmem_slice hbound_slice
  refine ⟨hae_int, hmem_slice, hbound_slice.trans ?_⟩
  have hfac_nn : 0 ≤ (S ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) := by
    have : 0 < 1 - r * (1 - ν) := by linarith [(lt_div_iff₀ (sub_pos.mpr hν.2)).mp hr2]
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hfac_nn
  have hL₀_mono : (∫ s in Set.Ioo 0 S, |L₀ s| ^ q) ^ (1 / q) ≤
      (∫ s in Set.Ioo 0 T, |L₀ s| ^ q) ^ (1 / q) := by
    simpa only [Real.norm_eq_abs] using integral_rpow_le_of_eLpNorm_le_one hq hL₀_S hL₀_q
      (eLpNorm_mono_measure L₀ (Measure.restrict_mono hsub_ST le_rfl))
  have hφ_real : (∫ s in Set.Ioo 0 S, |φ s| ^ q) ^ (1 / q) ≤
      (∫ s in Set.Ioo 0 T, |L₀ s| ^ q) ^ (1 / q) +
        (∫ s in Set.Ioo 0 S, |L s * g s| ^ q) ^ (1 / q) := by
    have htri := integral_rpow_add_le hq hL₀_S hLg_lp
    simp only [Real.norm_eq_abs] at htri
    exact htri.trans (add_le_add hL₀_mono le_rfl)
  have hz_le := integral_rpow_le_of_eLpNorm_le_one hp hz_S hz
    (eLpNorm_mono_measure z (Measure.restrict_mono hsub_Icc le_rfl))
  have hzh_le := integral_rpow_le_of_eLpNorm_le_one hp hzh_S hz hzh_norm
  have hυ_le : (∫ s in Set.Ioo 0 S, |dist (υ s) u₀| ^ p) ^ (1 / p) ≤
      (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
    simpa only [Real.norm_eq_abs] using integral_rpow_le_of_eLpNorm_le_one hp hυ_S hυ_lp_T
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub_ST le_rfl))
  have hg_real : (∫ s in Set.Ioo 0 S, |g s| ^ p) ^ (1 / p) ≤
      2 * (∫ s in Set.Icc (-h) S, ‖z s‖ ^ p) ^ (1 / p) +
        (∫ s in Set.Ioo 0 T, |dist (υ s) u₀| ^ p) ^ (1 / p) := by
    have ht1 := integral_rpow_add_le hp (hz_S.norm.add hzh_S.norm) hυ_S
    have ht2 := integral_rpow_add_le hp hz_S.norm hzh_S.norm
    simp only [Real.norm_eq_abs, Pi.add_apply, abs_norm] at ht1 ht2
    linarith [ht1, ht2, hz_le, hzh_le, hυ_le]
  exact hφ_real.trans (add_le_add le_rfl
    (hLg_bound.trans (mul_le_mul_of_nonneg_left hg_real hCL0)))

/-- Self-mapping of $L^p([-h, S]; E)$ by `delayedVolterraPicard` for every $0 \le S \le T$,
$\zeta \in L^p([-h, S]; E)$, and $\upsilon \in \mathscr{U}^p[0, T]$. -/
theorem delayedVolterraPicard_memLp
    {ν p h S T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {z : ℝ → E}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 ≤ p) (hh : 0 ≤ h) (hS0 : 0 ≤ S) (hST : S ≤ T)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hζ : MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S)))
    (hυ : MemControlLp u₀ p T υ)
    (hz : MemLp z (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) S))) :
    MemLp (delayedVolterraPicard ν h κ ζ υ z) (ENNReal.ofReal p)
      (volume.restrict (Set.Icc (-h) S)) := by
  rcases hS0.eq_or_lt with rfl | hS_pos
  · refine (MemLp.zero : MemLp (0 : ℝ → E) _ _).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (delayedVolterraPicard_of_nonpos ht.2).symm
  · obtain ⟨q, hq1, r, hr1, C_L, hCL0, hr2, hpqr, hL₀_q, hL_mul⟩ :=
      hG.kernelLp.exists_volterra_exponents hν hp
    obtain ⟨-, hmem_I, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp hq1 hpqr hh
      hS_pos hST hCL0 hG hL₀_q hL_mul hυ hz
    have hsub_Icc : Set.Ioo 0 S ⊆ Set.Icc (-h) S := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
    have hζ_Ioo := hζ.mono_measure (Measure.restrict_mono hsub_Icc le_rfl)
    have hind : MemLp ((Set.Ioo 0 S).indicator (ζ + delayedVolterraIntegral ν h κ υ z))
        (ENNReal.ofReal p) volume :=
      (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr (hζ_Ioo.add hmem_I)
    have hneS : ∀ᵐ t : ℝ ∂volume, t ≠ S := by simp [ae_iff]
    refine (hind.mono_measure Measure.restrict_le_self).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hneS] with t ht htS
    by_cases ht0 : t ≤ 0
    · rw [Set.indicator_of_notMem (s := Set.Ioo 0 S) fun hm ↦ ht0.not_gt hm.1,
        delayedVolterraPicard_of_nonpos ht0]
    · push Not at ht0
      rw [Set.indicator_of_mem (s := Set.Ioo 0 S) ⟨ht0, lt_of_le_of_ne ht.2 htS⟩, Pi.add_apply,
        delayedVolterraPicard_of_pos ht0]

/-- Unified local step-contraction bound on $[-h, a + \delta]$ ($h \ge 0$, $a \ge 0$, $\delta > 0$,
$a + \delta \le T$): if $z_1, z_2 \in L^p([-h, a + \delta]; E)$ agree almost everywhere on the
prefix $[-h, a]$, then `delayedVolterraPicard ν h κ ζ υ z₁` and
`delayedVolterraPicard ν h κ ζ υ z₂` agree almost everywhere on $[-h, a]$ and satisfy both the
`eLpNorm` and Bochner $L^p$ step-contraction estimates with constant
$2 C_L \bigl(\frac{\delta^{1 - r(1 - \nu)}}{1 - r(1 - \nu)}\bigr)^{1/r}$. -/
theorem delayedVolterraPicard_sub_lp_bound_step
    {ν p q r h a δ T C_L : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {z₁ z₂ : ℝ → E}
    (hν : ν ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - ν))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hδ0 : 0 < δ) (haδT : a + δ ≤ T) (hCL0 : 0 ≤ C_L)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hL₀_q : MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hL_mul : ∀ ⦃A : Set ℝ⦄, A ⊆ Set.Ioo 0 T → ∀ ⦃g : ℝ → ℝ⦄,
      MemLp g (ENNReal.ofReal p) (volume.restrict A) →
        MemLp (fun s ↦ L s * g s) (ENNReal.ofReal q) (volume.restrict A) ∧
        (∫ s in A, |L s * g s| ^ q) ^ (1 / q) ≤ C_L * (∫ s in A, |g s| ^ p) ^ (1 / p))
    (hυ : MemControlLp u₀ p T υ)
    (hz₁ : MemLp z₁ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ))))
    (hz₂ : MemLp z₂ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ))))
    (hagree : z₁ =ᵐ[volume.restrict (Set.Icc (-h) a)] z₂) :
    delayedVolterraPicard ν h κ ζ υ z₁ =ᵐ[volume.restrict (Set.Icc (-h) a)]
      delayedVolterraPicard ν h κ ζ υ z₂ ∧
    eLpNorm (delayedVolterraPicard ν h κ ζ υ z₁ - delayedVolterraPicard ν h κ ζ υ z₂)
        (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ))) ≤
      ENNReal.ofReal (2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r)) *
        eLpNorm (z₁ - z₂) (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ))) ∧
    (∫ t in Set.Icc (-h) (a + δ),
        ‖delayedVolterraPicard ν h κ ζ υ z₁ t - delayedVolterraPicard ν h κ ζ υ z₂ t‖ ^ p) ^
        (1 / p) ≤
      2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) *
        (∫ t in Set.Icc (-h) (a + δ), ‖z₁ t - z₂ t‖ ^ p) ^ (1 / p) := by
  have hprefix_ae : delayedVolterraPicard ν h κ ζ υ z₁ =ᵐ[volume.restrict (Set.Icc (-h) a)]
      delayedVolterraPicard ν h κ ζ υ z₂ :=
    delayedVolterraPicard_congr_ae hh Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl hagree
  have haδ_pos : 0 < a + δ := by linarith
  obtain ⟨hae_int₁, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp hq hpqr hh
    haδ_pos haδT hCL0 hG hL₀_q hL_mul hυ hz₁
  obtain ⟨hae_int₂, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp hq hpqr hh
    haδ_pos haδT hCL0 hG hL₀_q hL_mul hυ hz₂
  let μstep : Measure ℝ := volume.restrict (Set.Ioo a (a + δ))
  let μfull : Measure ℝ := volume.restrict (Set.Icc (-h) (a + δ))
  have hsub_step_Ioo : Set.Ioo a (a + δ) ⊆ Set.Ioo 0 (a + δ) := Set.Ioo_subset_Ioo_left ha
  have hsub_step_T : Set.Ioo a (a + δ) ⊆ Set.Ioo 0 T :=
    hsub_step_Ioo.trans (Set.Ioo_subset_Ioo_right haδT)
  have hsub_step_full : Set.Ioo a (a + δ) ⊆ Set.Icc (-h) (a + δ) := fun s hs ↦
    ⟨by linarith [hs.1], hs.2.le⟩
  have hdiff_step : MemLp (z₁ - z₂) (ENNReal.ofReal p) μstep :=
    (hz₁.sub hz₂).mono_measure (Measure.restrict_mono hsub_step_full le_rfl)
  obtain ⟨hshift_step, hshift_norm⟩ := memLp_and_eLpNorm_shift_sub_le_step hh ha hz₁ hz₂ hagree
  let g : ℝ → ℝ := fun s ↦ ‖z₁ s - z₂ s‖ + ‖z₁ (s - h) - z₂ (s - h)‖
  have hg_lp : MemLp g (ENNReal.ofReal p) μstep := hdiff_step.norm.add hshift_step.norm
  obtain ⟨hLg_lp, hLg_bound⟩ := hL_mul hsub_step_T hg_lp
  have hυ_meas_aδ : AEMeasurable υ (volume.restrict (Set.Ioo 0 (a + δ))) :=
    (memControlLp_iff.mp hυ).1.mono_measure
      (Measure.restrict_mono (Set.Ioo_subset_Ioo_right haδT) le_rfl)
  have hsub_0aδ : Set.Ioo 0 (a + δ) ⊆ Set.Icc (-h) (a + δ) := fun s hs ↦
    ⟨by linarith [hs.1], hs.2.le⟩
  have hK₁_meas := aestronglyMeasurable_generator_comp_simplex hh haδT hG
    (hz₁.mono_measure (Measure.restrict_mono hsub_0aδ le_rfl)).aestronglyMeasurable
    hz₁.aestronglyMeasurable hυ_meas_aδ
  have hK₂_meas := aestronglyMeasurable_generator_comp_simplex hh haδT hG
    (hz₂.mono_measure (Measure.restrict_mono hsub_0aδ le_rfl)).aestronglyMeasurable
    hz₂.aestronglyMeasurable hυ_meas_aδ
  let Kdiff : ℝ × ℝ → E := fun w ↦
    κ w.1 w.2 (z₁ w.2) (z₁ (w.2 - h)) (υ w.2) - κ w.1 w.2 (z₂ w.2) (z₂ (w.2 - h)) (υ w.2)
  have hKdiff_meas : AEStronglyMeasurable Kdiff (volume.restrict (volterraSimplex (a + δ))) :=
    hK₁_meas.sub hK₂_meas
  have hdom : ∀ t ∈ Set.Ioo a (a + δ), ∀ s ∈ Set.Ioo a t, ‖Kdiff (t, s)‖ ≤ L s * g s := by
    intro t ht s hs
    simpa [Kdiff, g, dist_self] using hG.norm_sub_le
      (mem_volterraSimplex_iff.mpr ⟨ha.trans hs.1.le, hs.2, ht.2.le.trans haδT⟩)
      (z₁ s) (z₂ s) (z₁ (s - h)) (z₂ (s - h)) (υ s) (υ s)
  obtain ⟨-, hmem_Kdiff, hbound_Kdiff⟩ :=
    volterraSlice_memLp_and_bound hν hr1 hr2 hp hq hpqr ha hδ0 (by linarith : δ ≤ a + δ - a)
      hKdiff_meas hLg_lp hdom
  let Pdiff : ℝ → E := delayedVolterraPicard ν h κ ζ υ z₁ - delayedVolterraPicard ν h κ ζ υ z₂
  have hae_pic_eq : Pdiff =ᵐ[μstep]
      fun t ↦ ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • Kdiff (t, s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub_step_Ioo le_rfl) hae_int₁,
      ae_mono (Measure.restrict_mono hsub_step_Ioo le_rfl) hae_int₂] with t ht hint₁ hint₂
    have ht_pos : 0 < t := ha.trans_lt ht.1
    change delayedVolterraPicard ν h κ ζ υ z₁ t - delayedVolterraPicard ν h κ ζ υ z₂ t = _
    rw [delayedVolterraPicard_of_pos ht_pos, delayedVolterraPicard_of_pos ht_pos,
      add_sub_add_left_eq_sub, delayedVolterraIntegral_def, delayedVolterraIntegral_def,
      ← integral_sub hint₁ hint₂]
    have hsmul_eq : (fun s ↦ (t - s) ^ (-(1 - ν)) • κ t s (z₁ s) (z₁ (s - h)) (υ s) -
          (t - s) ^ (-(1 - ν)) • κ t s (z₂ s) (z₂ (s - h)) (υ s)) =
        fun s ↦ (t - s) ^ (-(1 - ν)) • Kdiff (t, s) := funext fun _ ↦ (smul_sub _ _ _).symm
    rw [hsmul_eq]
    have hint_diff : IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • Kdiff (t, s))
        (Set.Ioo 0 t) volume := hsmul_eq ▸ hint₁.sub hint₂
    have hunion_ae : (Set.Ioo 0 a ∪ Set.Ioo a t : Set ℝ) =ᵐ[volume] Set.Ioo 0 t := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp
      · rw [← Set.Ioo_union_Ico_eq_Ioo ha_pos ht.1.le]
        refine Filter.EventuallyEqSet.union ?_ Ioo_ae_eq_Ico
        rfl
    have hdisj : Disjoint (Set.Ioo 0 a) (Set.Ioo a t) :=
      Set.disjoint_left.mpr fun _ hs₁ hs₂ ↦ hs₁.2.not_gt hs₂.1
    rw [← Measure.restrict_congr_set hunion_ae,
      setIntegral_union hdisj measurableSet_Ioo
        (hint_diff.mono_set (fun _ hs ↦ ⟨hs.1, hs.2.trans ht.1⟩))
        (hint_diff.mono_set (Set.Ioo_subset_Ioo_left ha))]
    obtain ⟨hz0, hzh⟩ := ae_shift_eq_on_Ioo hh le_rfl hagree
    have hzero_0a : (∫ s in Set.Ioo 0 a, (t - s) ^ (-(1 - ν)) • Kdiff (t, s)) = 0 :=
      integral_eq_zero_of_ae (by filter_upwards [hz0, hzh] with s hs1 hs2; simp [Kdiff, hs1, hs2])
    rw [hzero_0a, zero_add]
  have hind_eq : (Set.Icc (-h) (a + δ)).indicator Pdiff =ᵐ[volume]
      (Set.Ioo a (a + δ)).indicator Pdiff := by
    have hunion_full : (Set.Icc (-h) a ∪ Set.Ioo a (a + δ) : Set ℝ) =ᵐ[volume]
        Set.Icc (-h) (a + δ) := by
      rw [← Set.Icc_union_Ioc_eq_Icc (by linarith : -h ≤ a) (by linarith : a ≤ a + δ)]
      refine Filter.EventuallyEqSet.union ?_ Ioo_ae_eq_Ioc
      rfl
    have hpre_all : ∀ᵐ t ∂volume, t ∈ Set.Icc (-h) a → Pdiff t = 0 :=
      ((ae_restrict_iff' measurableSet_Icc).mp hprefix_ae).mono fun _ ht hm ↦
        sub_eq_zero.mpr (ht hm)
    filter_upwards [hunion_full.mem_iff, hpre_all] with t hiff ht0
    by_cases ht_step : t ∈ Set.Ioo a (a + δ)
    · rw [Set.indicator_of_mem (hsub_step_full ht_step), Set.indicator_of_mem ht_step]
    · rw [Set.indicator_of_notMem ht_step]
      by_cases ht_full : t ∈ Set.Icc (-h) (a + δ)
      · rcases hiff.mpr ht_full with ht_pre | ht_s
        · rw [Set.indicator_of_mem ht_full, ht0 ht_pre]
        · exact absurd ht_s ht_step
      · exact Set.indicator_of_notMem ht_full Pdiff
  have hmem_ind : MemLp ((Set.Ioo a (a + δ)).indicator Pdiff) (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
      (hmem_Kdiff.ae_eq hae_pic_eq.symm)
  have hmem_pic_full : MemLp Pdiff (ENNReal.ofReal p) μfull :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mp
      (hmem_ind.ae_eq hind_eq.symm)
  have heLp_eq_full_step : eLpNorm Pdiff (ENNReal.ofReal p) μfull =
      eLpNorm (fun t ↦ ∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • Kdiff (t, s))
        (ENNReal.ofReal p) μstep := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet,
      eLpNorm_congr_ae hind_eq,
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet]
    exact eLpNorm_congr_ae hae_pic_eq
  have hz_diff_full : MemLp (z₁ - z₂) (ENNReal.ofReal p) μfull := hz₁.sub hz₂
  have hm_full := eLpNorm_mono_measure (p := ENNReal.ofReal p) (z₁ - z₂)
    (Measure.restrict_mono hsub_step_full (le_rfl : volume ≤ volume))
  have hd_le : (∫ s in Set.Ioo a (a + δ), ‖z₁ s - z₂ s‖ ^ p) ^ (1 / p) ≤
      (∫ s in Set.Icc (-h) (a + δ), ‖z₁ s - z₂ s‖ ^ p) ^ (1 / p) := by
    simpa only [Pi.sub_apply] using
      integral_rpow_le_of_eLpNorm_le_one hp hdiff_step hz_diff_full hm_full
  have hsh_le : (∫ s in Set.Ioo a (a + δ), ‖z₁ (s - h) - z₂ (s - h)‖ ^ p) ^ (1 / p) ≤
      (∫ s in Set.Icc (-h) (a + δ), ‖z₁ s - z₂ s‖ ^ p) ^ (1 / p) := by
    simpa only [Pi.sub_apply] using
      integral_rpow_le_of_eLpNorm_le_one hp hshift_step hz_diff_full (hshift_norm.trans hm_full)
  have hg_real : (∫ s in Set.Ioo a (a + δ), |g s| ^ p) ^ (1 / p) ≤
      2 * (∫ s in Set.Icc (-h) (a + δ), ‖z₁ s - z₂ s‖ ^ p) ^ (1 / p) := by
    have htri := integral_rpow_add_le hp hdiff_step.norm hshift_step.norm
    simp only [Real.norm_eq_abs, Pi.sub_apply, abs_norm] at htri
    linarith [htri, hd_le, hsh_le]
  have hfac_nn : 0 ≤ (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) := by
    have : 0 < 1 - r * (1 - ν) := by linarith [(lt_div_iff₀ (sub_pos.mpr hν.2)).mp hr2]
    positivity
  have hstep_real : (∫ t in Set.Ioo a (a + δ),
        ‖∫ s in Set.Ioo a t, (t - s) ^ (-(1 - ν)) • Kdiff (t, s)‖ ^ p) ^ (1 / p) ≤
      2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) *
        (∫ t in Set.Icc (-h) (a + δ), ‖z₁ t - z₂ t‖ ^ p) ^ (1 / p) :=
    (hbound_Kdiff.trans (mul_le_mul_of_nonneg_left
      (hLg_bound.trans (mul_le_mul_of_nonneg_left hg_real hCL0)) hfac_nn)).trans_eq (by ring)
  have hconst_nn : 0 ≤ 2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) :=
    by positivity
  have heLp_bound : eLpNorm Pdiff (ENNReal.ofReal p) μfull ≤
      ENNReal.ofReal (2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r)) *
        eLpNorm (z₁ - z₂) (ENNReal.ofReal p) μfull := by
    rw [heLp_eq_full_step, eLpNorm_eq_ofReal_integral_rpow_norm hp hmem_Kdiff,
      eLpNorm_eq_ofReal_integral_rpow_norm hp hz_diff_full, ← ENNReal.ofReal_mul hconst_nn]
    exact ENNReal.ofReal_le_ofReal hstep_real
  refine ⟨hprefix_ae, heLp_bound, ?_⟩
  simpa only [Pdiff, Pi.sub_apply] using
    integral_rpow_le_of_eLpNorm_le hp hp hconst_nn hmem_pic_full hz_diff_full heLp_bound

end RegularityAndStepContraction

end Papers.arxiv_2306_11131
