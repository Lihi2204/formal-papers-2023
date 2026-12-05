module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad A. Asadzade, Jasarat J. Gasimov, and
   Nazim I. Mahmudov, "Delayed Gronwall inequality with weakly singular kernel",
   arXiv:2306.11131 (v1), https://arxiv.org/abs/2306.11131. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2306_11131.DelayedGronwall
public import Papers.arxiv_2306_11131.DelayedVolterraDefs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Well-Posedness and $L^p$ Stability for Delayed Weakly Singular Volterra Equations

This module formalizes Theorem 4.1 (`\label{t4}`) of Javad A. Asadzade, Jasarat J. Gasimov, and
Nazim I. Mahmudov, *Delayed Gronwall inequality with weakly singular kernel* (`arXiv:2306.11131v1`),
proving global existence, almost-everywhere uniqueness, and continuous dependence on initial
forcing and controls for the delayed weakly singular Volterra state equation `(4.1)` across all
$p \ge 1$ (see `DelayedVolterraBounds` for the global a priori $L^p$ trajectory bound `(4.7)`).

## Main declarations

* `exists_unique_delayedVolterraSolution_of_generator`, `exists_unique_delayedVolterraSolution`,
  `exists_unique_delayedVolterraSolution_euclidean`: global existence and almost-everywhere
  uniqueness of strong $L^p([-h, T]; E)$ solutions to `(4.1)` via step-by-step Banach
  contraction on closed prefix-constrained subspaces of $L^p([-h, a + \delta]; E)$.
* `delayedVolterraSolution_sub_lp_le_of_generator`, `delayedVolterraSolution_sub_lp_le`:
  continuous-dependence / stability estimate `(4.8)` (`\label{eq9}`) across all $p \ge 1$.
* `delayedVolterraSolution_sub_ae_gronwall_bound`: pointwise almost-everywhere delayed singular
  Grönwall bound for the difference of two solutions when $p > 1$ and $h > 0$.
* `delayedVolterra_wellPosed_witness`: unconditional non-degenerate joint-hypothesis witness
  exhibiting distinct solutions for distinct forcing-control pairs.

## Source correspondence

* Section 4, Theorem 4.1 (`\label{t4}`, `main.tex:319-331`):
  `exists_unique_delayedVolterraSolution`, `exists_unique_delayedVolterraSolution_euclidean`,
  and `delayedVolterraSolution_sub_lp_le`.
* Section 4, proof of Theorem 4.1 (`\label{eq12}`, lines 368-423): step-by-step Picard
  contraction extension and delayed Grönwall stability bound
  `delayedVolterraSolution_sub_ae_gronwall_bound`.

## Formalization notes

None for the statements proved in this module; see `DelayedVolterraBounds` and `README.md`
(`## Formalization Notes`) for the multiplicative constant on $\|\zeta\|_{L^p(-h, T)}$ in Eq.
`(4.7)` (`\label{eq8}`).
-/

public section

open scoped ENNReal Topology

namespace Papers.arxiv_2306_11131

open MeasureTheory

/-! ### Section 1: Contraction Step Size and Local Banach Fixed-Point Extension -/

section ContractionStep

private lemma volterraStepConst_nonneg {ν r C_L δ : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hr2 : r < 1 / (1 - ν)) (hCL0 : 0 ≤ C_L) (hδ0 : 0 ≤ δ) :
    0 ≤ 2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) := by
  have hα : 0 < 1 - r * (1 - ν) := by linarith [(lt_div_iff₀ (sub_pos.mpr hν.2)).mp hr2]
  positivity

/-- Existence of a positive local contraction step size $\delta > 0$ making the step Lipschitz
constant at most `1 / 2`. -/
lemma exists_contraction_step_size {ν r C_L : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - ν)) (hCL0 : 0 ≤ C_L) :
    ∃ δ > 0,
      2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) ≤ 1 / 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let α : ℝ := 1 - r * (1 - ν)
  have hα : 0 < α := by dsimp [α]; linarith [(lt_div_iff₀ (sub_pos.mpr hν.2)).mp hr2]
  rcases hCL0.eq_or_lt with rfl | hCL_pos
  · exact ⟨1, zero_lt_one, by norm_num⟩
  · let c : ℝ := α * (1 / (4 * C_L)) ^ r
    have hc_pos : 0 < c := by positivity
    let δ : ℝ := c ^ (1 / α)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hc_pos _
    refine ⟨δ, hδ_pos, ?_⟩
    have hδα : δ ^ α = c := by
      dsimp [δ]
      rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    have hdiv : δ ^ α / α = (1 / (4 * C_L)) ^ r := by
      rw [hδα]
      dsimp [c]
      field_simp [hα.ne']
    have hrpow : (δ ^ α / α) ^ (1 / r) = 1 / (4 * C_L) := by
      rw [hdiv, ← Real.rpow_mul (by positivity), mul_one_div_cancel hr0.ne', Real.rpow_one]
    dsimp [α] at hrpow
    rw [hrpow]
    have : 2 * C_L * (1 / (4 * C_L)) = 1 / 2 := by field_simp [hCL_pos.ne']; norm_num
    linarith

private lemma eLpNorm_eq_ofReal_integral_rpow {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : ℝ} (hs : 1 ≤ s)
    (hf : MemLp f (ENNReal.ofReal s) μ) :
    eLpNorm f (ENNReal.ofReal s) μ = ENNReal.ofReal ((∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hs0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs0.le, one_div]

private lemma integral_rpow_nonneg {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] (μ : Measure α) (f : α → F) (s : ℝ) :
    0 ≤ (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _

/-- Convert an `eLpNorm` inequality into a real $(∫ ‖f‖^s)^{1/s}$ inequality. -/
lemma integral_rpow_le_of_eLpNorm_le {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure α} {f : α → F} {g : α → G}
    {s c : ℝ} (hs : 1 ≤ s) (hc : 0 ≤ c)
    (hf : MemLp f (ENNReal.ofReal s) μ) (hg : MemLp g (ENNReal.ofReal s) μ)
    (hle : eLpNorm f (ENNReal.ofReal s) μ ≤ ENNReal.ofReal c * eLpNorm g (ENNReal.ofReal s) μ) :
    (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) ≤ c * (∫ x, ‖g x‖ ^ s ∂μ) ^ (1 / s) := by
  rw [eLpNorm_eq_ofReal_integral_rpow hs hf, eLpNorm_eq_ofReal_integral_rpow hs hg,
    ← ENNReal.ofReal_mul hc] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (integral_rpow_nonneg μ g s))).mp hle

private lemma eLpNorm_le_of_integral_rpow_le {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f g : α → F} {s c : ℝ}
    (hs : 1 ≤ s) (hc : 0 ≤ c)
    (hf : MemLp f (ENNReal.ofReal s) μ) (hg : MemLp g (ENNReal.ofReal s) μ)
    (hle : (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) ≤ c * (∫ x, ‖g x‖ ^ s ∂μ) ^ (1 / s)) :
    eLpNorm f (ENNReal.ofReal s) μ ≤ ENNReal.ofReal c * eLpNorm g (ENNReal.ofReal s) μ := by
  rw [eLpNorm_eq_ofReal_integral_rpow hs hf, eLpNorm_eq_ofReal_integral_rpow hs hg,
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal hle

/-- Minkowski triangle inequality for the real $(∫ ‖f‖^s)^{1/s}$ functional. -/
lemma integral_rpow_add_le {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f g : α → F} {s : ℝ} (hs : 1 ≤ s)
    (hf : MemLp f (ENNReal.ofReal s) μ) (hg : MemLp g (ENNReal.ofReal s) μ) :
    (∫ x, ‖f x + g x‖ ^ s ∂μ) ^ (1 / s) ≤
      (∫ x, ‖f x‖ ^ s ∂μ) ^ (1 / s) + (∫ x, ‖g x‖ ^ s ∂μ) ^ (1 / s) := by
  have hle : eLpNorm (f + g) (ENNReal.ofReal s) μ ≤
      eLpNorm f (ENNReal.ofReal s) μ + eLpNorm g (ENNReal.ofReal s) μ :=
    eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hs)
  rw [eLpNorm_eq_ofReal_integral_rpow hs (hf.add hg),
    eLpNorm_eq_ofReal_integral_rpow hs hf, eLpNorm_eq_ofReal_integral_rpow hs hg,
    ← ENNReal.ofReal_add (integral_rpow_nonneg μ f s) (integral_rpow_nonneg μ g s)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_rpow_nonneg μ f s)
    (integral_rpow_nonneg μ g s))).mp hle

private lemma eLpNorm_sub_eq_zero_of_le_half {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) μ)
    (hle : eLpNorm f (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (1 / 2) * eLpNorm f (ENNReal.ofReal p) μ) :
    f =ᵐ[μ] 0 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [← eLpNorm_eq_zero_iff hp_ne]
  have hreal : (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤
      (1 / 2 : ℝ) * (eLpNorm f (ENNReal.ofReal p) μ).toReal := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h1
  have hzero : (eLpNorm f (ENNReal.ofReal p) μ).toReal = 0 := by
    linarith [ENNReal.toReal_nonneg (a := eLpNorm f (ENNReal.ofReal p) μ)]
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hf.eLpNorm_lt_top.ne

section BanachStep

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U]

omit [CompleteSpace E] in
/-- Local uniqueness on `[-h, a + δ]` for solutions agreeing almost everywhere on `[-h, a]`
when the step contraction constant is at most `1 / 2`. -/
private lemma delayedVolterraSolution_ae_eq_step
    {ν p q r h a δ T C_L : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ₁ ξ₂ : ℝ → E}
    (hν : ν ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - ν))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hδ0 : 0 < δ) (haδT : a + δ ≤ T) (hCL0 : 0 ≤ C_L)
    (hθ : 2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) ≤ 1 / 2)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hL₀_q : MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hL_mul : ∀ ⦃A : Set ℝ⦄, A ⊆ Set.Ioo 0 T → ∀ ⦃g : ℝ → ℝ⦄,
      MemLp g (ENNReal.ofReal p) (volume.restrict A) →
        MemLp (fun s ↦ L s * g s) (ENNReal.ofReal q) (volume.restrict A) ∧
        (∫ s in A, |L s * g s| ^ q) ^ (1 / q) ≤ C_L * (∫ s in A, |g s| ^ p) ^ (1 / p))
    (hυ : MemControlLp u₀ p T υ)
    (hξ₁ : IsDelayedVolterraSolution ν p h (a + δ) κ ζ υ ξ₁)
    (hξ₂ : IsDelayedVolterraSolution ν p h (a + δ) κ ζ υ ξ₂)
    (hagree : ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) a)] ξ₂) :
    ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) (a + δ))] ξ₂ := by
  let μfull : Measure ℝ := volume.restrict (Set.Icc (-h) (a + δ))
  have haδ0 : 0 ≤ a + δ := by linarith
  have hfp₁ := ((isDelayedVolterraSolution_iff_ae_eq_picard hh haδ0).mp hξ₁).2
  have hfp₂ := ((isDelayedVolterraSolution_iff_ae_eq_picard hh haδ0).mp hξ₂).2
  obtain ⟨-, heLp_step, -⟩ := delayedVolterraPicard_sub_lp_bound_step hν hr1 hr2 hp hq hpqr
    hh ha hδ0 haδT hCL0 hG hL₀_q hL_mul hυ hξ₁.memLp hξ₂.memLp hagree
  have heLp_le : eLpNorm (ξ₁ - ξ₂) (ENNReal.ofReal p) μfull ≤
      ENNReal.ofReal (1 / 2) * eLpNorm (ξ₁ - ξ₂) (ENNReal.ofReal p) μfull := by
    conv_lhs => rw [eLpNorm_congr_ae (hfp₁.sub hfp₂)]
    exact heLp_step.trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hθ) zero_le)
  exact (eLpNorm_sub_eq_zero_of_le_half hp (hξ₁.memLp.sub hξ₂.memLp) heLp_le).mono fun _ h ↦
    sub_eq_zero.mp h

/-- Local existence on `[-h, a + δ]` extending a strong $L^p$ solution on `[-h, a]` via
Banach's contraction principle on the closed prefix-constrained subspace of
`Lp E (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ)))`. -/
private lemma exists_delayedVolterraSolution_step
    {ν p q r h a δ T C_L : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U} {ξ_pre : ℝ → E}
    (hν : ν ∈ Set.Ioo 0 1) (hr1 : 1 ≤ r) (hr2 : r < 1 / (1 - ν))
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpqr : 1 / p + 1 = 1 / q + 1 / r)
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hδ0 : 0 < δ) (haδT : a + δ ≤ T) (hCL0 : 0 ≤ C_L)
    (hθ : 2 * C_L * (δ ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) ≤ 1 / 2)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hL₀_q : MemLp L₀ (ENNReal.ofReal q) (volume.restrict (Set.Ioo 0 T)))
    (hL_mul : ∀ ⦃A : Set ℝ⦄, A ⊆ Set.Ioo 0 T → ∀ ⦃g : ℝ → ℝ⦄,
      MemLp g (ENNReal.ofReal p) (volume.restrict A) →
        MemLp (fun s ↦ L s * g s) (ENNReal.ofReal q) (volume.restrict A) ∧
        (∫ s in A, |L s * g s| ^ q) ^ (1 / q) ≤ C_L * (∫ s in A, |g s| ^ p) ^ (1 / p))
    (hζ : MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ))))
    (hυ : MemControlLp u₀ p T υ)
    (hξ_pre : IsDelayedVolterraSolution ν p h a κ ζ υ ξ_pre) :
    ∃ ξ_next : ℝ → E,
      IsDelayedVolterraSolution ν p h (a + δ) κ ζ υ ξ_next ∧
      ξ_next =ᵐ[volume.restrict (Set.Icc (-h) a)] ξ_pre := by
  let μpre : Measure ℝ := volume.restrict (Set.Icc (-h) a)
  let μfull : Measure ℝ := volume.restrict (Set.Icc (-h) (a + δ))
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  have hp_fact : Fact (1 ≤ pE) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hsub_pre : Set.Icc (-h) a ⊆ Set.Icc (-h) (a + δ) :=
    Set.Icc_subset_Icc_right (by linarith)
  have haδ0 : 0 ≤ a + δ := by linarith
  let S : Set (Lp E pE μfull) := {f | (f : ℝ → E) =ᵐ[μpre] ξ_pre}
  let ξ₀ : ℝ → E := (Set.Icc (-h) a).indicator ξ_pre
  have hξ₀_mem : MemLp ξ₀ pE μfull :=
    ((memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      hξ_pre.memLp).mono_measure Measure.restrict_le_self
  have hξ₀_pre : ξ₀ =ᵐ[μpre] ξ_pre := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Set.indicator_of_mem ht ξ_pre
  have hS_closed : IsClosed S := by
    let res : Lp E pE μfull → Lp E pE μpre := fun f ↦
      ((Lp.memLp f).mono_measure (Measure.restrict_mono hsub_pre le_rfl)).toLp (f : ℝ → E)
    have hres_edist : ∀ f g : Lp E pE μfull, edist (res f) (res g) ≤ edist f g := by
      intro f g
      rw [Lp.edist_def, Lp.edist_def]
      have hf_coe : ((res f : Lp E pE μpre) : ℝ → E) =ᵐ[μpre] (f : ℝ → E) := MemLp.coeFn_toLp _
      have hg_coe : ((res g : Lp E pE μpre) : ℝ → E) =ᵐ[μpre] (g : ℝ → E) := MemLp.coeFn_toLp _
      rw [eLpNorm_congr_ae (hf_coe.sub hg_coe)]
      exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub_pre le_rfl)
    have hres_cont : Continuous res :=
      EMetric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ (hres_edist g f).trans_lt hg⟩
    have hS_eq : S = res ⁻¹' {hξ_pre.memLp.toLp ξ_pre} := by
      ext f
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, res,
        MemLp.toLp_eq_toLp_iff]
    rw [hS_eq]
    exact isClosed_singleton.preimage hres_cont
  let f₀ : Lp E pE μfull := hξ₀_mem.toLp ξ₀
  have hf₀_mem : f₀ ∈ S :=
    Filter.EventuallyEq.trans
      (ae_mono (Measure.restrict_mono hsub_pre le_rfl) (MemLp.coeFn_toLp hξ₀_mem)) hξ₀_pre
  let Φ : Lp E pE μfull → Lp E pE μfull := fun f ↦
    (delayedVolterraPicard_memLp hν hp hh haδ0 haδT hG hζ hυ (Lp.memLp f)).toLp
      (delayedVolterraPicard ν h κ ζ υ f)
  have hΦ_coe : ∀ f : Lp E pE μfull,
      (Φ f : ℝ → E) =ᵐ[μfull] delayedVolterraPicard ν h κ ζ υ f := fun f ↦
    MemLp.coeFn_toLp _
  have hMaps : Set.MapsTo Φ S S := by
    intro f hf
    have h1 : (Φ f : ℝ → E) =ᵐ[μpre] delayedVolterraPicard ν h κ ζ υ f :=
      ae_mono (Measure.restrict_mono hsub_pre le_rfl) (hΦ_coe f)
    exact Filter.EventuallyEq.trans h1 (delayedVolterraPicard_ae_eq_on_prefix hh ha hξ_pre hf)
  let K_half : NNReal := ⟨1 / 2, by norm_num⟩
  have hContr : ContractingWith K_half hMaps.restrict := by
    refine ⟨show ((1 / 2 : ℝ) < 1) by norm_num, fun f g ↦ ?_⟩
    obtain ⟨-, heLp_step, -⟩ := delayedVolterraPicard_sub_lp_bound_step hν hr1 hr2 hp hq hpqr
      hh ha hδ0 haδT hCL0 hG hL₀_q hL_mul hυ (Lp.memLp (f : Lp E pE μfull))
      (Lp.memLp (g : Lp E pE μfull)) ((f.2).trans (g.2).symm)
    simp only [Set.MapsTo.val_restrict_apply, Subtype.edist_eq]
    rw [Lp.edist_def, Lp.edist_def, eLpNorm_congr_ae ((hΦ_coe f).sub (hΦ_coe g))]
    have hcoe_half : (K_half : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_eq_coe_nnreal]
      rfl
    rw [hcoe_half]
    exact heLp_step.trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hθ) zero_le)
  obtain ⟨y, hyS, hyFix, -, -⟩ :=
    hContr.exists_fixedPoint' hS_closed.isComplete hMaps hf₀_mem (edist_ne_top f₀ (Φ f₀))
  have hy_pic : (y : ℝ → E) =ᵐ[μfull] delayedVolterraPicard ν h κ ζ υ y := by
    have h1 : (y : ℝ → E) =ᵐ[μfull] (Φ y : ℝ → E) := by rw [hyFix]
    exact h1.trans (hΦ_coe y)
  exact ⟨(y : ℝ → E),
    (isDelayedVolterraSolution_iff_ae_eq_picard hh haδ0).mpr ⟨Lp.memLp y, hy_pic⟩, hyS⟩

end BanachStep

end ContractionStep

/-! ### Section 2: Global Existence and Uniqueness on `[-h, T]` -/

section GlobalWellPosedness

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U]

omit [CompleteSpace E] [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
  [TopologicalSpace.SeparableSpace U] in
private lemma exists_delayedVolterraSolution_zero
    {ν p h : ℝ} {κ : ℝ → ℝ → E → E → U → E} {ζ : ℝ → E} {υ : ℝ → U} :
    IsDelayedVolterraSolution ν p h 0 κ ζ υ 0 := by
  rw [isDelayedVolterraSolution_iff]
  refine ⟨MemLp.zero, Filter.Eventually.of_forall fun _ ↦ rfl, ?_⟩
  simp

omit [CompleteSpace E] [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
  [TopologicalSpace.SeparableSpace U] in
private lemma delayedVolterraSolution_ae_eq_zero
    {ν p h : ℝ} {κ : ℝ → ℝ → E → E → U → E} {ζ : ℝ → E} {υ : ℝ → U} {ξ : ℝ → E}
    (hξ : IsDelayedVolterraSolution ν p h 0 κ ζ υ ξ) :
    ξ =ᵐ[volume.restrict (Set.Icc (-h) 0)] 0 :=
  hξ.ae_zero_nonpos

/-- **Global well-posedness of `(4.1)` under `IsDelayedVolterraGenerator` across all $p \ge 1$.**
For $\nu \in (0, 1)$, $p \ge 1$, $h \ge 0$, $T > 0$, any Carathéodory–Lipschitz generator $\kappa$
satisfying `IsDelayedVolterraGenerator ν p T u₀ L₀ L κ`, any forcing
$\zeta \in L^p([-h, T]; E)$, and any control $\upsilon \in \mathscr{U}^p[0, T]$, equation `(4.1)`
admits a strong $L^p([-h, T]; E)$ solution $\xi$, and any two such solutions coincide almost
everywhere on $[-h, T]$. -/
theorem exists_unique_delayedVolterraSolution_of_generator
    {ν p h T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 ≤ p) (hh : 0 ≤ h) (hT : 0 < T)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hζ : MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)))
    (hυ : MemControlLp u₀ p T υ) :
    (∃ ξ : ℝ → E, IsDelayedVolterraSolution ν p h T κ ζ υ ξ) ∧
      ∀ ⦃ξ₁ ξ₂ : ℝ → E⦄,
        IsDelayedVolterraSolution ν p h T κ ζ υ ξ₁ →
        IsDelayedVolterraSolution ν p h T κ ζ υ ξ₂ →
        ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) T)] ξ₂ := by
  obtain ⟨q, hq1, r, hr1, C_L, hCL0, hr2, hpqr, hL₀_q, hL_mul⟩ :=
    hG.kernelLp.exists_volterra_exponents hν hp
  obtain ⟨δ, hδ0, hθ⟩ := exists_contraction_step_size hν hr1 hr2 hCL0
  have hind : ∀ m : ℕ,
      (∃ ξ : ℝ → E, IsDelayedVolterraSolution ν p h (min T ((m : ℝ) * δ)) κ ζ υ ξ) ∧
      ∀ ⦃ξ₁ ξ₂ : ℝ → E⦄,
        IsDelayedVolterraSolution ν p h (min T ((m : ℝ) * δ)) κ ζ υ ξ₁ →
        IsDelayedVolterraSolution ν p h (min T ((m : ℝ) * δ)) κ ζ υ ξ₂ →
        ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) (min T ((m : ℝ) * δ)))] ξ₂ := by
    intro m
    induction m with
    | zero =>
      have hmin0 : min T (((0 : ℕ) : ℝ) * δ) = 0 := by simp [hT.le]
      rw [hmin0]
      exact ⟨⟨0, exists_delayedVolterraSolution_zero⟩, fun ξ₁ ξ₂ h₁ h₂ ↦
        (delayedVolterraSolution_ae_eq_zero h₁).trans (delayedVolterraSolution_ae_eq_zero h₂).symm⟩
    | succ m ih =>
      obtain ⟨⟨ξ_m, hξ_m⟩, huniq_m⟩ := ih
      let a : ℝ := min T ((m : ℝ) * δ)
      let b : ℝ := min T (((m + 1 : ℕ) : ℝ) * δ)
      have ha0 : 0 ≤ a := le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδ0.le)
      have hab : a ≤ b := min_le_min_left T
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hδ0.le)
      have hbT : b ≤ T := min_le_left _ _
      rcases hab.eq_or_lt with h_eq | h_lt
      · refine ⟨⟨ξ_m, ?_⟩, fun ξ₁ ξ₂ h₁ h₂ ↦ ?_⟩
        · dsimp [a, b] at h_eq; rwa [← h_eq]
        · dsimp [a, b] at h_eq; rw [← h_eq] at h₁ h₂ ⊢; exact huniq_m h₁ h₂
      · let δ' : ℝ := b - a
        have hδ'0 : 0 < δ' := sub_pos.mpr h_lt
        have haδ'_eq : a + δ' = b := add_sub_cancel a b
        have hδ'_le : δ' ≤ δ := by
          have hb_le : b ≤ ((m + 1 : ℕ) : ℝ) * δ := min_le_right _ _
          have ha_eq : a = (m : ℝ) * δ := by
            rcases le_total T ((m : ℝ) * δ) with hTm | hmT
            · exact absurd (min_eq_left hTm) (by linarith [hbT])
            · exact min_eq_right hmT
          dsimp [δ']
          push_cast at hb_le
          linarith
        have hα_pos : 0 < 1 - r * (1 - ν) := by
          linarith [(lt_div_iff₀ (sub_pos.mpr hν.2)).mp hr2]
        have hθ' : 2 * C_L * (δ' ^ (1 - r * (1 - ν)) / (1 - r * (1 - ν))) ^ (1 / r) ≤ 1 / 2 := by
          refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_right (Real.rpow_le_rpow hδ'0.le hδ'_le hα_pos.le) hα_pos.le)
            (by positivity)) (by positivity)).trans hθ
        have hζ_b : MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) (a + δ'))) := by
          rw [haδ'_eq]
          exact hζ.mono_measure (Measure.restrict_mono (Set.Icc_subset_Icc_right hbT) le_rfl)
        obtain ⟨ξ_next, hξ_next, -⟩ := exists_delayedVolterraSolution_step hν hr1 hr2 hp hq1 hpqr
          hh ha0 hδ'0 (haδ'_eq.le.trans hbT) hCL0 hθ' hG hL₀_q hL_mul hζ_b hυ hξ_m
        refine ⟨⟨ξ_next, ?_⟩, fun ξ₁ ξ₂ h₁ h₂ ↦ ?_⟩
        · dsimp [b] at haδ'_eq; rwa [← haδ'_eq]
        · have hagree_a : ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) a)] ξ₂ :=
            huniq_m (h₁.mono_horizon hab) (h₂.mono_horizon hab)
          have h₁' : IsDelayedVolterraSolution ν p h (a + δ') κ ζ υ ξ₁ := by
            dsimp [b] at haδ'_eq; rwa [haδ'_eq]
          have h₂' : IsDelayedVolterraSolution ν p h (a + δ') κ ζ υ ξ₂ := by
            dsimp [b] at haδ'_eq; rwa [haδ'_eq]
          have hu := delayedVolterraSolution_ae_eq_step hν hr1 hr2 hp hq1 hpqr
            hh ha0 hδ'0 (haδ'_eq.le.trans hbT) hCL0 hθ' hG hL₀_q hL_mul hυ h₁' h₂' hagree_a
          dsimp [b] at haδ'_eq; rwa [haδ'_eq] at hu
  obtain ⟨m, hm⟩ := exists_nat_ge (T / δ)
  have hTm : T ≤ (m : ℝ) * δ := (div_le_iff₀ hδ0).mp hm
  have hmin_eq : min T ((m : ℝ) * δ) = T := min_eq_left hTm
  have hres := hind m
  rwa [hmin_eq] at hres

/-- **Theorem 4.1 (`\label{t4}`), Existence and Uniqueness under Assumption `(H)`.**
For $\nu \in (0, 1)$, $p > 1 / \nu$, $h \ge 0$, $T > 0$, any generator $\kappa$ satisfying
`IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ`, any $\zeta \in L^p([-h, T]; E)$, and any
$\upsilon \in \mathscr{U}^p[0, T]$, the delayed singular Volterra state equation `(4.1)` admits a
unique strong $L^p([-h, T]; E)$ solution up to almost-everywhere equality. -/
theorem exists_unique_delayedVolterraSolution
    {ν p h T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ : ℝ → E} {υ : ℝ → U}
    (hν : ν ∈ Set.Ioo 0 1) (hh : 0 ≤ h) (hT : 0 < T)
    (hH : IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hζ : MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)))
    (hυ : MemControlLp u₀ p T υ) :
    (∃ ξ : ℝ → E, IsDelayedVolterraSolution ν p h T κ ζ υ ξ) ∧
      ∀ ⦃ξ₁ ξ₂ : ℝ → E⦄,
        IsDelayedVolterraSolution ν p h T κ ζ υ ξ₁ →
        IsDelayedVolterraSolution ν p h T κ ζ υ ξ₂ →
        ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) T)] ξ₂ :=
  exists_unique_delayedVolterraSolution_of_generator hν
    ((one_lt_one_div hν.1 hν.2).trans (isSmoothDelayedVolterraGenerator_iff.mp hH).1).le
    hh hT (hH.isDelayedVolterraGenerator hν) hζ hυ

/-- Explicit $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) specialization of Theorem 4.1
(`\label{t4}`), matching the state space $L^p(-h, T; \mathbb{R}^n)$ in `main.tex`. -/
theorem exists_unique_delayedVolterraSolution_euclidean
    {n : ℕ} {ν p h T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ}
    {κ : ℝ → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → U →
      EuclideanSpace ℝ (Fin n)}
    {ζ : ℝ → EuclideanSpace ℝ (Fin n)} {υ : ℝ → U}
    (hν : ν ∈ Set.Ioo 0 1) (hh : 0 ≤ h) (hT : 0 < T)
    (hH : IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hζ : MemLp ζ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)))
    (hυ : MemControlLp u₀ p T υ) :
    (∃ ξ : ℝ → EuclideanSpace ℝ (Fin n), IsDelayedVolterraSolution ν p h T κ ζ υ ξ) ∧
      ∀ ⦃ξ₁ ξ₂ : ℝ → EuclideanSpace ℝ (Fin n)⦄,
        IsDelayedVolterraSolution ν p h T κ ζ υ ξ₁ →
        IsDelayedVolterraSolution ν p h T κ ζ υ ξ₂ →
        ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) T)] ξ₂ :=
  exists_unique_delayedVolterraSolution hν hh hT hH hζ hυ

end GlobalWellPosedness

/-! ### Section 3: Stability Estimate `(4.8)`, Grönwall Bound, and A Priori Bound `(4.7)` -/

section StabilityAndApriori

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace U] [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U]

/-- **Theorem 4.1 (`\label{t4}`), Stability Estimate `(4.8)` (`\label{eq9}`) across all $p \ge 1$.**
There exists a uniform constant $K > 0$ depending only on $(\nu, p, h, T, u_0, L_0, L, \kappa)$
(in fact $K = 1$) such that for any two forcing-control pairs $(\zeta_1, \upsilon_1),
(\zeta_2, \upsilon_2)$ and corresponding strong $L^p([-h, T]; E)$ solutions $\xi_1, \xi_2$ of
`(4.1)`,
$$\|\xi_1 - \xi_2\|_{L^p(-h, T)} \le K \left\{ \|\zeta_1 - \zeta_2\|_{L^p(-h, T)} +
  \left[\int_0^T \left(\int_0^t \frac{\|\kappa(t, s, \xi_1(s), \xi_1(s - h), \upsilon_1(s)) -
    \kappa(t, s, \xi_2(s), \xi_2(s - h), \upsilon_2(s))\|}{(t - s)^{1 - \nu}}\,ds\right)^p
  dt\right]^{1/p} \right\}.$$ -/
theorem delayedVolterraSolution_sub_lp_le_of_generator
    {ν p h T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 ≤ p) (hh : 0 ≤ h) (hT : 0 < T)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ) :
    ∃ K > 0, ∀ {ζ₁ ζ₂ : ℝ → E} {υ₁ υ₂ : ℝ → U} {ξ₁ ξ₂ : ℝ → E},
      MemLp ζ₁ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
      MemLp ζ₂ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
      MemControlLp u₀ p T υ₁ →
      MemControlLp u₀ p T υ₂ →
      IsDelayedVolterraSolution ν p h T κ ζ₁ υ₁ ξ₁ →
      IsDelayedVolterraSolution ν p h T κ ζ₂ υ₂ ξ₂ →
      (∫ t in Set.Icc (-h) T, ‖ξ₁ t - ξ₂ t‖ ^ p) ^ (1 / p) ≤
        K * ((∫ t in Set.Icc (-h) T, ‖ζ₁ t - ζ₂ t‖ ^ p) ^ (1 / p) +
          (∫ t in Set.Ioo 0 T,
            (∫ s in Set.Ioo 0 t,
              ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖ /
                (t - s) ^ (1 - ν)) ^ p) ^ (1 / p)) := by
  obtain ⟨q, hq1, r, hr1, C_L, hCL0, hr2, hpqr, hL₀_q, hL_mul⟩ :=
    hG.kernelLp.exists_volterra_exponents hν hp
  refine ⟨1, zero_lt_one, fun {ζ₁ ζ₂ υ₁ υ₂ ξ₁ ξ₂} hζ₁ hζ₂ hυ₁ hυ₂ hξ₁ hξ₂ ↦ ?_⟩
  rw [one_mul]
  let μfull : Measure ℝ := volume.restrict (Set.Icc (-h) T)
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  obtain ⟨hae_int₁, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp hq1 hpqr hh
    hT le_rfl hCL0 hG hL₀_q hL_mul hυ₁ hξ₁.memLp
  obtain ⟨hae_int₂, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp hq1 hpqr hh
    hT le_rfl hCL0 hG hL₀_q hL_mul hυ₂ hξ₂.memLp
  obtain ⟨-, hmem_norm⟩ :=
    memLp_volterraNormSubIntegral hν hp hh hT le_rfl hG hυ₁ hυ₂ hξ₁.memLp hξ₂.memLp
  let J_norm : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioo 0 t,
    ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖ /
      (t - s) ^ (1 - ν)
  let J_ext : ℝ → ℝ := (Set.Ioo 0 T).indicator J_norm
  have hJ_ext_mem : MemLp J_ext pE μfull :=
    ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hmem_norm).mono_measure
      Measure.restrict_le_self
  have hJ_ext_rpow : (∫ t in Set.Icc (-h) T, ‖J_ext t‖ ^ p) ^ (1 / p) =
      (∫ t in Set.Ioo 0 T, (J_norm t) ^ p) ^ (1 / p) := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hind : (fun t ↦ ‖J_ext t‖ ^ p) =
        (Set.Ioo 0 T).indicator (fun t ↦ (J_norm t) ^ p) := by
      ext t
      by_cases ht : t ∈ Set.Ioo 0 T
      · have hnn : 0 ≤ J_norm t := setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        simp [J_ext, Set.indicator_of_mem ht, Real.norm_eq_abs, abs_of_nonneg hnn]
      · simp [J_ext, Set.indicator_of_notMem ht, Real.zero_rpow hp0.ne']
    have hsub : Set.Ioo 0 T ⊆ Set.Icc (-h) T := fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
    rw [hind, setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub]
  have hpt_bound : ∀ᵐ t ∂μfull, ‖ξ₁ t - ξ₂ t‖ ≤ ‖(ζ₁ - ζ₂) t‖ + J_ext t := by
    have hunion : Set.Icc (-h) T = Set.Icc (-h) 0 ∪ Set.Icc 0 T :=
      (Set.Icc_union_Icc_eq_Icc (by linarith) hT.le).symm
    have h0_ae : ∀ᵐ t ∂volume.restrict (Set.Icc (-h) 0),
        ‖ξ₁ t - ξ₂ t‖ ≤ ‖(ζ₁ - ζ₂) t‖ + J_ext t := by
      filter_upwards [hξ₁.ae_zero_nonpos, hξ₂.ae_zero_nonpos,
        ae_restrict_mem measurableSet_Icc] with t h1 h2 ht
      have hnot : t ∉ Set.Ioo 0 T := fun hm ↦ ht.2.not_gt hm.1
      dsimp [J_ext]
      rw [h1, h2, sub_self, norm_zero, Set.indicator_of_notMem hnot, add_zero]
      exact norm_nonneg _
    have hpos_ae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ‖ξ₁ t - ξ₂ t‖ ≤ ‖(ζ₁ - ζ₂) t‖ + J_ext t := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hξ₁.ae_eq_nonneg,
        ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hξ₂.ae_eq_nonneg,
        hae_int₁, hae_int₂] with t ht h1 h2 hint1 hint2
      dsimp [J_ext]
      rw [h1, h2, add_sub_add_comm, Set.indicator_of_mem ht]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [delayedVolterraIntegral_def, delayedVolterraIntegral_def, ← integral_sub hint1 hint2]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (hint1.sub hint2).norm ?_ measurableSet_Ioo fun s hs ↦ ?_
      · have hpt_int : ∀ s ∈ Set.Ioo 0 t,
            ‖(t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) -
              (t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖ =
            ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖ /
              (t - s) ^ (1 - ν) := by
          intro s hs
          have hts : 0 < t - s := sub_pos.mpr hs.2
          rw [← smul_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg hts.le _), Real.rpow_neg hts.le, inv_mul_eq_div]
        exact IntegrableOn.congr_fun (hint1.sub hint2).norm hpt_int measurableSet_Ioo
      · have hts : 0 < t - s := sub_pos.mpr hs.2
        rw [← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hts.le _), Real.rpow_neg hts.le, inv_mul_eq_div]
    rw [show μfull = volume.restrict (Set.Icc (-h) T) from rfl, hunion, ae_restrict_union_iff]
    exact ⟨h0_ae, hpos_ae⟩
  have heLp_mono : eLpNorm (ξ₁ - ξ₂) pE μfull ≤
      eLpNorm ((fun t ↦ ‖ζ₁ t - ζ₂ t‖) + J_ext) pE μfull := by
    refine eLpNorm_mono_ae (hξ₁.memLp.sub hξ₂.memLp).aestronglyMeasurable ?_
    filter_upwards [hpt_bound] with t ht
    have hnn : 0 ≤ ‖ζ₁ t - ζ₂ t‖ + J_ext t := by
      refine add_nonneg (norm_nonneg _) ?_
      dsimp [J_ext]
      by_cases hmem : t ∈ Set.Ioo 0 T
      · rw [Set.indicator_of_mem hmem]
        exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
      · rw [Set.indicator_of_notMem hmem]
    dsimp only [Pi.add_apply, Pi.sub_apply] at ht ⊢
    rwa [Real.norm_eq_abs, abs_of_nonneg hnn]
  have heLp_mono' : eLpNorm (ξ₁ - ξ₂) (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) ≤
      ENNReal.ofReal 1 *
        eLpNorm ((fun t ↦ ‖ζ₁ t - ζ₂ t‖) + J_ext) (ENNReal.ofReal p)
          (volume.restrict (Set.Icc (-h) T)) := by
    rw [ENNReal.ofReal_one, one_mul]
    exact heLp_mono
  have h1 := integral_rpow_le_of_eLpNorm_le hp zero_le_one (hξ₁.memLp.sub hξ₂.memLp)
    ((hζ₁.sub hζ₂).norm.add hJ_ext_mem) heLp_mono'
  rw [one_mul] at h1
  have h2 := integral_rpow_add_le hp (hζ₁.sub hζ₂).norm hJ_ext_mem
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_norm, Pi.sub_apply] at h1 h2 hJ_ext_rpow
  rw [hJ_ext_rpow] at h2
  dsimp only [J_norm] at h2
  exact h1.trans h2

/-- **Theorem 4.1 (`\label{t4}`), Stability Estimate `(4.8)` (`\label{eq9}`) under `(H)`.** -/
theorem delayedVolterraSolution_sub_lp_le
    {ν p h T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    (hν : ν ∈ Set.Ioo 0 1) (hh : 0 ≤ h) (hT : 0 < T)
    (hH : IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ) :
    ∃ K > 0, ∀ {ζ₁ ζ₂ : ℝ → E} {υ₁ υ₂ : ℝ → U} {ξ₁ ξ₂ : ℝ → E},
      MemLp ζ₁ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
      MemLp ζ₂ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) →
      MemControlLp u₀ p T υ₁ →
      MemControlLp u₀ p T υ₂ →
      IsDelayedVolterraSolution ν p h T κ ζ₁ υ₁ ξ₁ →
      IsDelayedVolterraSolution ν p h T κ ζ₂ υ₂ ξ₂ →
      (∫ t in Set.Icc (-h) T, ‖ξ₁ t - ξ₂ t‖ ^ p) ^ (1 / p) ≤
        K * ((∫ t in Set.Icc (-h) T, ‖ζ₁ t - ζ₂ t‖ ^ p) ^ (1 / p) +
          (∫ t in Set.Ioo 0 T,
            (∫ s in Set.Ioo 0 t,
              ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖ /
                (t - s) ^ (1 - ν)) ^ p) ^ (1 / p)) :=
  delayedVolterraSolution_sub_lp_le_of_generator hν
    ((one_lt_one_div hν.1 hν.2).trans (isSmoothDelayedVolterraGenerator_iff.mp hH).1).le
    hh hT (hH.isDelayedVolterraGenerator hν)

/-- **Pointwise almost-everywhere delayed singular Grönwall stability bound** for two solutions
$\xi_1, \xi_2$ of `(4.1)` when $p > 1$ and $h > 0$, directly applying Theorem 3.1 (`\label{t12}`)
as in the proof of Theorem 4.1 (`main.tex:405-416`). -/
theorem delayedVolterraSolution_sub_ae_gronwall_bound
    {ν p h T : ℝ} {u₀ : U} {L₀ L : ℝ → ℝ} {κ : ℝ → ℝ → E → E → U → E}
    {ζ₁ ζ₂ : ℝ → E} {υ₁ υ₂ : ℝ → U} {ξ₁ ξ₂ : ℝ → E}
    (hν : ν ∈ Set.Ioo 0 1) (hp : 1 < p) (hh : 0 < h) (hT : 0 < T)
    (hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ)
    (hζ₁ : MemLp ζ₁ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)))
    (hζ₂ : MemLp ζ₂ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)))
    (hυ₁ : MemControlLp u₀ p T υ₁) (hυ₂ : MemControlLp u₀ p T υ₂)
    (hξ₁ : IsDelayedVolterraSolution ν p h T κ ζ₁ υ₁ ξ₁)
    (hξ₂ : IsDelayedVolterraSolution ν p h T κ ζ₂ υ₂ ξ₂) :
    ∃ (q K : ℝ), 1 / ν < q ∧ 0 < K ∧
      let ϑ : ℝ → ℝ := fun t ↦ if t < 0 then 0 else
        ‖ζ₁ t - ζ₂ t‖ + ∫ s in Set.Ioo 0 t,
          ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
            (t - s) ^ (1 - ν)
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        ‖ξ₁ t - ξ₂ t‖ ≤ delayedGronwallTerm ν h K L ϑ ⌊T / h⌋₊ t +
          K * ∫ s in Set.Ioo 0 t, L s * ϑ s / (t - s) ^ (1 - ν) := by
  obtain ⟨q_G, hqG_gt, hqG_conj, hL_qG⟩ := hG.kernelLp.exists_gronwall_exponent hν hp
  obtain ⟨q, hq1, r, hr1, C_L, hCL0, hr2, hpqr, hL₀_q, hL_mul⟩ :=
    hG.kernelLp.exists_volterra_exponents hν hp.le
  let q' : ℝ := q_G / (q_G - 1)
  have hqG1 : 1 < q_G := (one_lt_one_div hν.1 hν.2).trans hqG_gt
  have hq'1 : 1 < q' := by
    dsimp [q']; rw [one_lt_div (sub_pos.mpr hqG1)]; linarith
  have hq'p : ENNReal.ofReal q' ≤ ENNReal.ofReal p := ENNReal.ofReal_le_ofReal hqG_conj.le
  have hfin_Ico : IsFiniteMeasure (volume.restrict (Set.Ico (-h) T)) :=
    ⟨by simp [Real.volume_Ico]⟩
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  let ϑ : ℝ → ℝ := fun t ↦ if t < 0 then 0 else
    ‖ζ₁ t - ζ₂ t‖ + ∫ s in Set.Ioo 0 t,
      ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
        (t - s) ^ (1 - ν)
  let y : ℝ → ℝ := fun t ↦ if t < 0 then 0 else ‖ξ₁ t - ξ₂ t‖
  have hϑ_nn : ∀ t, 0 ≤ ϑ t := fun t ↦ by
    dsimp [ϑ]; split_ifs
    · exact le_rfl
    · refine add_nonneg (norm_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_)
      exact div_nonneg (norm_nonneg _) (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
  have hy_nn : ∀ t, 0 ≤ y t := fun t ↦ by
    dsimp [y]; split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  have hy_neg : ∀ t < 0, y t = 0 := fun t ht ↦ ite_eq_left ht
  have hsub_Ico : Set.Ico (-h) T ⊆ Set.Icc (-h) T := Set.Ico_subset_Icc_self
  obtain ⟨-, hctrl_lp⟩ :=
    memLp_volterraNormSubIntegral hν hp.le hh.le hT le_rfl hG hυ₁ hυ₂ hξ₁.memLp hξ₁.memLp
  have hϑ_mem_Ico : MemLp ϑ (ENNReal.ofReal q') (volume.restrict (Set.Ico (-h) T)) := by
    let Z_ctrl : ℝ → ℝ := (Set.Ioo 0 T).indicator fun t ↦ ‖ζ₁ t - ζ₂ t‖
    let J_ctrl : ℝ → ℝ := (Set.Ioo 0 T).indicator fun t ↦ ∫ s in Set.Ioo 0 t,
      ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
        (t - s) ^ (1 - ν)
    have hsub_0T_Ico : Set.Ioo 0 T ⊆ Set.Icc (-h) T := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
    have hZ_mem : MemLp Z_ctrl (ENNReal.ofReal p) (volume.restrict (Set.Ico (-h) T)) :=
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
        (((hζ₁.sub hζ₂).norm).mono_measure
          (Measure.restrict_mono hsub_0T_Ico le_rfl))).mono_measure
        Measure.restrict_le_self
    have hJ_mem : MemLp J_ctrl (ENNReal.ofReal p) (volume.restrict (Set.Ico (-h) T)) :=
      ((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr
        hctrl_lp).mono_measure Measure.restrict_le_self
    have hsum_mem := (hZ_mem.add hJ_mem).mono_exponent hq'p
    refine hsum_mem.ae_eq ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hne0] with t ht ht0
    dsimp [ϑ, Z_ctrl, J_ctrl]
    split_ifs with ht_neg
    · have hnot : t ∉ Set.Ioo 0 T := fun hm ↦ ht_neg.not_gt hm.1
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot, add_zero]
    · push Not at ht_neg
      have ht_pos : 0 < t := lt_of_le_of_ne' ht_neg ht0
      have ht_Ioo : t ∈ Set.Ioo 0 T := ⟨ht_pos, ht.2⟩
      rw [Set.indicator_of_mem ht_Ioo, Set.indicator_of_mem ht_Ioo]
  have hy_mem_Ico : MemLp y (ENNReal.ofReal q') (volume.restrict (Set.Ico (-h) T)) := by
    have hsub : Set.Ico (-h) T ⊆ Set.Icc (-h) T := Set.Ico_subset_Icc_self
    have hnorm_mem : MemLp (fun t ↦ ‖ξ₁ t - ξ₂ t‖) (ENNReal.ofReal q')
        (volume.restrict (Set.Ico (-h) T)) :=
      (((hξ₁.memLp.sub hξ₂.memLp).norm).mono_measure
        (Measure.restrict_mono hsub le_rfl)).mono_exponent hq'p
    refine hnorm_mem.ae_eq ?_
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae hne0,
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp hξ₁.ae_zero_nonpos),
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Icc).mp hξ₂.ae_zero_nonpos)]
      with t ht ht0 h01 h02
    dsimp [y]
    split_ifs with ht_neg
    · rw [h01 ⟨ht.1, ht_neg.le⟩, h02 ⟨ht.1, ht_neg.le⟩, sub_self, norm_zero]
    · rfl
  have hL_nn : ∀ t, 0 ≤ L t := hG.kernelLp.nonneg_right
  obtain ⟨hae_int₁, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp.le hq1 hpqr hh.le
    hT le_rfl hCL0 hG hL₀_q hL_mul hυ₁ hξ₁.memLp
  obtain ⟨hae_int₂, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp.le hq1 hpqr hh.le
    hT le_rfl hCL0 hG hL₀_q hL_mul hυ₂ hξ₂.memLp
  obtain ⟨hae_ctrl_int, -⟩ :=
    memLp_volterraNormSubIntegral hν hp.le hh.le hT le_rfl hG hυ₁ hυ₂ hξ₁.memLp hξ₁.memLp
  have hsub_0T : Set.Ioo 0 T ⊆ Set.Icc (-h) T := fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩
  have hdiff_0T : MemLp (ξ₁ - ξ₂) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 T)) :=
    (hξ₁.memLp.sub hξ₂.memLp).mono_measure (Measure.restrict_mono hsub_0T le_rfl)
  have hshift_0T : MemLp (fun s ↦ ξ₁ (s - h) - ξ₂ (s - h)) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo 0 T)) := by
    let Z : ℝ → E := (Set.Icc (-h) T).indicator (ξ₁ - ξ₂)
    have hZ : MemLp Z (ENNReal.ofReal p) volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
        (hξ₁.memLp.sub hξ₂.memLp)
    have hmp : MeasurePreserving (fun s : ℝ ↦ s - h) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-h)
    refine ((hZ.comp_measurePreserving hmp).mono_measure Measure.restrict_le_self).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp [Z]
    have hmem_s : s - h ∈ Set.Icc (-h) T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact Set.indicator_of_mem hmem_s _
  obtain ⟨hLg_0T, -⟩ := hL_mul Set.Subset.rfl (hdiff_0T.norm.add hshift_0T.norm)
  obtain ⟨hae_L_int_raw, -, -⟩ :=
    singular_volterra_lp_bound hν hr1 hr2 hp.le hq1 hpqr hT (sub_zero T).ge hLg_0T
  have hae_L_int : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      IntegrableOn
        (fun s ↦ L s * (‖ξ₁ s - ξ₂ s‖ + ‖ξ₁ (s - h) - ξ₂ (s - h)‖) / (t - s) ^ (1 - ν))
        (Set.Ioo 0 t) volume := by
    rw [zero_add] at hae_L_int_raw
    exact hae_L_int_raw
  have hshift_zero : ∀ᵐ s : ℝ ∂volume,
      s - h ∈ Set.Icc (-h) 0 → ξ₁ (s - h) = 0 ∧ ξ₂ (s - h) = 0 := by
    have hmp : MeasurePreserving (fun s : ℝ ↦ s - h) volume volume := by
      simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-h)
    have h0 : ∀ᵐ u ∂volume, u ∈ Set.Icc (-h) 0 → ξ₁ u = 0 ∧ ξ₂ u = 0 :=
      ((ae_restrict_iff' measurableSet_Icc).mp (hξ₁.ae_zero_nonpos.and hξ₂.ae_zero_nonpos))
    exact hmp.quasiMeasurePreserving.ae h0
  have hineq : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      y t ≤ ϑ t + (∫ s in Set.Ioo 0 t, L s * y s / (t - s) ^ (1 - ν)) +
        ∫ s in Set.Ioo 0 t, L s * y (s - h) / (t - s) ^ (1 - ν) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hξ₁.ae_eq_nonneg,
      ae_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) hξ₂.ae_eq_nonneg,
      hae_int₁, hae_int₂, hae_ctrl_int, hae_L_int]
      with t ht h1 h2 hint1 hint2 hint_ctrl hint_L
    have ht_not_neg : ¬ t < 0 := ht.1.not_gt
    dsimp [y, ϑ]
    rw [ite_eq_right ht_not_neg, ite_eq_right ht_not_neg, h1, h2, add_sub_add_comm,
      delayedVolterraIntegral_def, delayedVolterraIntegral_def, ← integral_sub hint1 hint2]
    refine (norm_add_le _ _).trans ?_
    have hsplit_L : (fun s ↦ L s * (‖ξ₁ s - ξ₂ s‖ + ‖ξ₁ (s - h) - ξ₂ (s - h)‖) /
          (t - s) ^ (1 - ν)) =
        (fun s ↦ L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν)) +
          fun s ↦ L s * ‖ξ₁ (s - h) - ξ₂ (s - h)‖ / (t - s) ^ (1 - ν) := by
      ext s
      simp only [Pi.add_apply]
      ring
    have hint_L₁ : IntegrableOn (fun s ↦ L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν))
        (Set.Ioo 0 t) volume := by
      have hmeas_L₁ : AEStronglyMeasurable
          (fun s ↦ L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν))
          (volume.restrict (Set.Ioo 0 t)) := by
        have hL_t := (hL_qG.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2.le) le_rfl))
        have hd_t := (hdiff_0T.norm.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono (Set.Ioo_subset_Ioo_right ht.2.le) le_rfl))
        have hpow_t : Measurable (fun s : ℝ ↦ (t - s) ^ (1 - ν)) :=
          (measurable_const.sub measurable_id).pow_const (1 - ν)
        exact ((hL_t.aemeasurable.mul hd_t.aemeasurable).div
          hpow_t.aemeasurable).aestronglyMeasurable
      refine hint_L.mono' hmeas_L₁ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < (t - s) ^ (1 - ν) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
      have hnn : 0 ≤ L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν) :=
        div_nonneg (mul_nonneg (hL_nn s) (norm_nonneg _)) hts.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (hL_nn s)) hts.le
    have hint_L₂ : IntegrableOn (fun s ↦ L s * ‖ξ₁ (s - h) - ξ₂ (s - h)‖ / (t - s) ^ (1 - ν))
        (Set.Ioo 0 t) volume := by
      rw [hsplit_L] at hint_L
      simpa only [add_sub_cancel_left] using hint_L.sub hint_L₁
    have hae_y0 : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t),
        L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν) =
          L s * (if s < 0 then 0 else ‖ξ₁ s - ξ₂ s‖) / (t - s) ^ (1 - ν) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [ite_eq_right hs.1.not_gt]
    have hae_yh : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 t),
        L s * ‖ξ₁ (s - h) - ξ₂ (s - h)‖ / (t - s) ^ (1 - ν) =
          L s * (if s - h < 0 then 0 else ‖ξ₁ (s - h) - ξ₂ (s - h)‖) / (t - s) ^ (1 - ν) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hshift_zero]
        with s hs hsh0
      split_ifs with hsh_neg
      · obtain ⟨hz1, hz2⟩ := hsh0 ⟨by linarith [hs.1], hsh_neg.le⟩
        rw [hz1, hz2, sub_self, norm_zero]
      · rfl
    have hint_y0 : IntegrableOn
        (fun s ↦ L s * (if s < 0 then 0 else ‖ξ₁ s - ξ₂ s‖) / (t - s) ^ (1 - ν))
        (Set.Ioo 0 t) volume := hint_L₁.congr_fun_ae hae_y0
    have hint_yh : IntegrableOn
        (fun s ↦ L s * (if s - h < 0 then 0 else ‖ξ₁ (s - h) - ξ₂ (s - h)‖) / (t - s) ^ (1 - ν))
        (Set.Ioo 0 t) volume := hint_L₂.congr_fun_ae hae_yh
    have hint_norm : ‖∫ s in Set.Ioo 0 t,
          ((t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) -
            (t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s))‖ ≤
        (∫ s in Set.Ioo 0 t,
          ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
            (t - s) ^ (1 - ν)) +
        (∫ s in Set.Ioo 0 t, L s * (if s < 0 then 0 else ‖ξ₁ s - ξ₂ s‖) / (t - s) ^ (1 - ν)) +
        ∫ s in Set.Ioo 0 t, L s * (if s - h < 0 then 0 else ‖ξ₁ (s - h) - ξ₂ (s - h)‖) /
          (t - s) ^ (1 - ν) := by
      have hmono_int : (∫ s in Set.Ioo 0 t,
            ‖(t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) -
              (t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖) ≤
          ∫ s in Set.Ioo 0 t,
            (‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
                (t - s) ^ (1 - ν) +
              L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν)) +
            L s * ‖ξ₁ (s - h) - ξ₂ (s - h)‖ / (t - s) ^ (1 - ν) := by
        refine integral_mono_ae (hint1.sub hint2).norm ((hint_ctrl.add hint_L₁).add hint_L₂) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        rw [← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg hts.le _), Real.rpow_neg hts.le, inv_mul_eq_div]
        have htri_k : ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖ ≤
            ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ +
              L s * (‖ξ₁ s - ξ₂ s‖ + ‖ξ₁ (s - h) - ξ₂ (s - h)‖) := by
          calc ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖
              ≤ ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ +
                  ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s) - κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ ≤ ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ +
                  L s * (‖ξ₁ s - ξ₂ s‖ + ‖ξ₁ (s - h) - ξ₂ (s - h)‖ + dist (υ₂ s) (υ₂ s)) := by
                gcongr
                exact hG.norm_sub_le (mem_volterraSimplex_iff.mpr ⟨hs.1.le, hs.2, ht.2.le⟩)
                  (ξ₁ s) (ξ₂ s) (ξ₁ (s - h)) (ξ₂ (s - h)) (υ₂ s) (υ₂ s)
            _ = ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ +
                  L s * (‖ξ₁ s - ξ₂ s‖ + ‖ξ₁ (s - h) - ξ₂ (s - h)‖) := by simp [dist_self]
        have hdiv := div_le_div_of_nonneg_right htri_k (Real.rpow_nonneg hts.le (1 - ν))
        linarith [show (‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ +
            L s * (‖ξ₁ s - ξ₂ s‖ + ‖ξ₁ (s - h) - ξ₂ (s - h)‖)) / (t - s) ^ (1 - ν) =
          ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
              (t - s) ^ (1 - ν) +
            L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν) +
            L s * ‖ξ₁ (s - h) - ξ₂ (s - h)‖ / (t - s) ^ (1 - ν) by ring]
      calc ‖∫ s in Set.Ioo 0 t,
            ((t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) -
              (t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s))‖
          ≤ ∫ s in Set.Ioo 0 t,
              ‖(t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) -
                (t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioo 0 t,
              (‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
                  (t - s) ^ (1 - ν) +
                L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν)) +
              L s * ‖ξ₁ (s - h) - ξ₂ (s - h)‖ / (t - s) ^ (1 - ν) := hmono_int
        _ = (∫ s in Set.Ioo 0 t,
              ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
                (t - s) ^ (1 - ν)) +
            (∫ s in Set.Ioo 0 t, L s * ‖ξ₁ s - ξ₂ s‖ / (t - s) ^ (1 - ν)) +
            ∫ s in Set.Ioo 0 t, L s * ‖ξ₁ (s - h) - ξ₂ (s - h)‖ / (t - s) ^ (1 - ν) := by
          have h1 := integral_add (hint_ctrl.add hint_L₁) hint_L₂
          have h2 := integral_add hint_ctrl hint_L₁
          simp only [Pi.add_apply] at h1 h2
          rw [h1, h2]
        _ = (∫ s in Set.Ioo 0 t,
              ‖κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) - κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₂ s)‖ /
                (t - s) ^ (1 - ν)) +
            (∫ s in Set.Ioo 0 t, L s * (if s < 0 then 0 else ‖ξ₁ s - ξ₂ s‖) / (t - s) ^ (1 - ν)) +
            ∫ s in Set.Ioo 0 t, L s * (if s - h < 0 then 0 else ‖ξ₁ (s - h) - ξ₂ (s - h)‖) /
              (t - s) ^ (1 - ν) := by
          rw [integral_congr_ae hae_y0, integral_congr_ae hae_yh]
    linarith
  obtain ⟨K, hK_pos, hgron⟩ :=
    delayed_singular_gronwall hν hh hqG_gt hL_nn hϑ_nn hy_nn hy_neg
      hL_qG hϑ_mem_Ico hy_mem_Ico hineq
  refine ⟨q_G, K, hqG_gt, hK_pos, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hgron] with t ht hgt
  simpa only [y, ite_eq_right ht.1.not_gt] using hgt

end StabilityAndApriori

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness exhibiting distinct
$L^p([-h, T]; \mathbb{R})$ solutions for distinct forcing and control pairs under a smooth
generator satisfying `(H)`. -/
theorem delayedVolterra_wellPosed_witness :
    let ν : ℝ := 1 / 2
    let p : ℝ := 3
    let h : ℝ := 1
    let T : ℝ := 2
    let u₀ : ℝ := 0
    let L₀ : ℝ → ℝ := fun _ ↦ 1
    let L : ℝ → ℝ := fun _ ↦ 2
    let κ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ x y u ↦ 1 + x / 2 + y / 2 + u / 2
    let ζ₁ : ℝ → ℝ := fun _ ↦ 1
    let ζ₂ : ℝ → ℝ := fun _ ↦ 2
    let υ₁ : ℝ → ℝ := fun _ ↦ 0
    let υ₂ : ℝ → ℝ := fun _ ↦ 1
    ν ∈ Set.Ioo 0 1 ∧ 0 < h ∧ h < T ∧ 1 / ν < p ∧
      IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ ∧
      IsDelayedVolterraGenerator ν p T u₀ L₀ L κ ∧
      MemLp ζ₁ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) ∧
      MemLp ζ₂ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) ∧
      MemControlLp u₀ p T υ₁ ∧ MemControlLp u₀ p T υ₂ ∧
      ∃ ξ₁ ξ₂ : ℝ → ℝ,
        IsDelayedVolterraSolution ν p h T κ ζ₁ υ₁ ξ₁ ∧
        IsDelayedVolterraSolution ν p h T κ ζ₂ υ₂ ξ₂ ∧
        ¬ (ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) T)] ξ₂) := by
  intro ν p h T u₀ L₀ L κ ζ₁ ζ₂ υ₁ υ₂
  have hh1 : h = 1 := rfl
  have hT2 : T = 2 := rfl
  have hν : ν ∈ Set.Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hh : 0 < h := by norm_num [h]
  have hhT : h < T := by norm_num [h, T]
  have hp1ν : 1 / ν < p := by norm_num [ν, p]
  have hp1 : 1 ≤ p := by norm_num [p]
  have hT0 : 0 < T := by norm_num [T]
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  have hfin_Icc : IsFiniteMeasure (volume.restrict (Set.Icc (-h) T)) :=
    ⟨by simp [Real.volume_Icc]⟩
  let A : ℝ × ℝ →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hκ_eq : ∀ t s u : ℝ,
      (fun xy : ℝ × ℝ ↦ κ t s xy.1 xy.2 u) = fun xy ↦ A xy + (1 + u / 2) := by
    intro t s u
    ext xy
    simp only [κ, A, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  have hH : IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L κ := by
    rw [isSmoothDelayedVolterraGenerator_iff]
    refine ⟨hp1ν, fun _ ↦ by norm_num [L₀], fun _ ↦ by norm_num [L],
      fun _ _ _ ↦ aestronglyMeasurable_const,
      fun q _ u ↦ by rw [hκ_eq q.1 q.2 u]; exact A.contDiff.add contDiff_const,
      fun q _ ↦ ⟨?_, ?_⟩,
      memLpPlus_iff.mpr ⟨1 / ν + 1, by linarith, memLp_const 1⟩,
      memLpPlus_iff.mpr ⟨p / (p * ν - 1) + 1, by linarith, memLp_const 2⟩,
      fun _ _ _ _ ↦ by norm_num [κ, u₀, L₀],
      fun q _ x x' y y' u u' ↦ ?_,
      0, le_rfl, 0, isModulusOfContinuity_zero, fun _ _ _ _ _ _ _ _ _ ↦ by simp [κ]⟩
    · have hcont : Continuous (fun w : ℝ × ℝ × ℝ ↦ 1 + w.1 / 2 + w.2.1 / 2 + w.2.2 / 2) := by
        fun_prop
      simpa only [κ] using hcont
    · have hfderiv_eq : ∀ w : ℝ × ℝ × ℝ,
          fderiv ℝ (fun xy : ℝ × ℝ ↦ κ q.1 q.2 xy.1 xy.2 w.2.2) (w.1, w.2.1) = A := by
        intro w
        rw [hκ_eq q.1 q.2 w.2.2]
        exact (A.hasFDerivAt.add_const (1 + w.2.2 / 2)).fderiv
      simp_rw [hfderiv_eq]
      exact continuous_const
    · dsimp [κ, L]
      rw [Real.dist_eq]
      have hsub : (1 + x / 2 + y / 2 + u / 2) - (1 + x' / 2 + y' / 2 + u' / 2) =
          (x - x') / 2 + (y - y') / 2 + (u - u') / 2 := by ring
      rw [hsub]
      calc |(x - x') / 2 + (y - y') / 2 + (u - u') / 2|
          ≤ |(x - x') / 2 + (y - y') / 2| + |(u - u') / 2| := abs_add_le _ _
        _ ≤ |(x - x') / 2| + |(y - y') / 2| + |(u - u') / 2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |x - x'| / 2 + |y - y'| / 2 + |u - u'| / 2 := by simp [abs_div]
        _ ≤ 2 * (|x - x'| + |y - y'| + |u - u'|) := by
            linarith [abs_nonneg (x - x'), abs_nonneg (y - y'), abs_nonneg (u - u')]
  have hG : IsDelayedVolterraGenerator ν p T u₀ L₀ L κ :=
    hH.isDelayedVolterraGenerator hν
  have hζ₁ : MemLp ζ₁ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) := memLp_const 1
  have hζ₂ : MemLp ζ₂ (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) := memLp_const 2
  have hυ₁ : MemControlLp u₀ p T υ₁ := memControlLp_const u₀ p T
  have hυ₂ : MemControlLp u₀ p T υ₂ :=
    memControlLp_iff.mpr ⟨aemeasurable_const, by dsimp [υ₂, u₀]; exact memLp_const _⟩
  obtain ⟨ξ₁, hξ₁⟩ := (exists_unique_delayedVolterraSolution hν hh.le hT0 hH hζ₁ hυ₁).1
  obtain ⟨ξ₂, hξ₂⟩ := (exists_unique_delayedVolterraSolution hν hh.le hT0 hH hζ₂ hυ₂).1
  refine ⟨hν, hh, hhT, hp1ν, hH, hG, hζ₁, hζ₂, hυ₁, hυ₂, ξ₁, ξ₂, hξ₁, hξ₂, fun h_eq ↦ ?_⟩
  obtain ⟨q, hq1, r, hr1, C_L, hCL0, hr2, hpqr, hL₀_q, hL_mul⟩ :=
    hG.kernelLp.exists_volterra_exponents hν hp1
  obtain ⟨hae_int₁, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp1 hq1 hpqr hh.le
    hT0 le_rfl hCL0 hG hL₀_q hL_mul hυ₁ hξ₁.memLp
  obtain ⟨hae_int₂, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hν hr1 hr2 hp1 hq1 hpqr hh.le
    hT0 le_rfl hCL0 hG hL₀_q hL_mul hυ₂ hξ₂.memLp
  have hsub_full : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-h) T := fun s hs ↦
    ⟨by linarith [hs.1, hh], by linarith [hs.2, hh1, hhT]⟩
  have hsub_0T : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) T :=
    Set.Ioo_subset_Ioo_right (by linarith [hh1, hhT])
  have hsub_Icc0T : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) T := fun s hs ↦
    ⟨hs.1.le, by linarith [hs.2, hh1, hhT]⟩
  have hmp : MeasurePreserving (fun s : ℝ ↦ s - h) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-h)
  have h_eq_all : ∀ᵐ u ∂volume, u ∈ Set.Icc (-h) T → ξ₁ u = ξ₂ u :=
    (ae_restrict_iff' measurableSet_Icc).mp h_eq
  have h_eq_shift : ∀ᵐ s ∂volume, s - h ∈ Set.Icc (-h) T → ξ₁ (s - h) = ξ₂ (s - h) :=
    hmp.quasiMeasurePreserving.ae h_eq_all
  have hae_t : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ ξ₁ t = ξ₂ t ∧
        ξ₁ t = ζ₁ t + delayedVolterraIntegral ν h κ υ₁ ξ₁ t ∧
        ξ₂ t = ζ₂ t + delayedVolterraIntegral ν h κ υ₂ ξ₂ t ∧
        IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s))
          (Set.Ioo 0 t) volume ∧
        IntegrableOn (fun s ↦ (t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s))
          (Set.Ioo 0 t) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub_full le_rfl) h_eq,
      ae_mono (Measure.restrict_mono hsub_Icc0T le_rfl) hξ₁.ae_eq_nonneg,
      ae_mono (Measure.restrict_mono hsub_Icc0T le_rfl) hξ₂.ae_eq_nonneg,
      ae_mono (Measure.restrict_mono hsub_0T le_rfl) hae_int₁,
      ae_mono (Measure.restrict_mono hsub_0T le_rfl) hae_int₂]
      with t ht h12 hsol₁ hsol₂ hint₁ hint₂
    exact ⟨ht, h12, hsol₁, hsol₂, hint₁, hint₂⟩
  have hneBot : (ae (volume.restrict (Set.Ioo (0 : ℝ) 1))).NeBot :=
    ae_neBot.mpr (by simp [Real.volume_Ioo])
  obtain ⟨t, ht, hξ_eq, hsol₁, hsol₂, hint₁, hint₂⟩ := hae_t.exists
  have hdiff_int_nonneg : 0 ≤
      ∫ s in Set.Ioo 0 t,
        ((t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s) -
          (t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h_eq_all,
      ae_restrict_of_ae h_eq_shift] with s hs hs_eq hsh_eq
    have hs1 : ξ₁ s = ξ₂ s :=
      hs_eq ⟨by linarith [hs.1, hh], by linarith [hs.2, ht.2, hh1, hhT]⟩
    have hs2 : ξ₁ (s - h) = ξ₂ (s - h) :=
      hsh_eq ⟨by linarith [hs.1], by linarith [hs.2, ht.2, hh1, hT2]⟩
    have hts : 0 ≤ (t - s) ^ (-(1 - ν)) := Real.rpow_nonneg (sub_pos.mpr hs.2).le _
    have hκ_diff : κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s) -
        κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) = 1 / 2 := by
      dsimp [κ, υ₁, υ₂]
      rw [hs1, hs2]
      ring
    calc (0 : ℝ)
        ≤ (t - s) ^ (-(1 - ν)) * (1 / 2) := by positivity
      _ = (t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s) -
            (t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s) := by
          rw [smul_eq_mul, smul_eq_mul, ← mul_sub, hκ_diff]
  have hsub_eq : ξ₂ t - ξ₁ t = 1 +
      ∫ s in Set.Ioo 0 t,
        ((t - s) ^ (-(1 - ν)) • κ t s (ξ₂ s) (ξ₂ (s - h)) (υ₂ s) -
          (t - s) ^ (-(1 - ν)) • κ t s (ξ₁ s) (ξ₁ (s - h)) (υ₁ s)) := by
    rw [hsol₂, hsol₁, delayedVolterraIntegral_def, delayedVolterraIntegral_def,
      add_sub_add_comm, ← integral_sub hint₂ hint₁]
    dsimp [ζ₁, ζ₂]
    ring
  linarith

end NonVacuityWitness

end Papers.arxiv_2306_11131
