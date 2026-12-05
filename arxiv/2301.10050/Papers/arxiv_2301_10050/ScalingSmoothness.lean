module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Rothermel, Thomas Schuster,
   "Development of a photothermal measurement model to determine layer thickness of
   multi-layered coating systems with unknown thermal properties", arXiv:2301.10050v1,
   https://arxiv.org/abs/2301.10050. Original paper Copyright (c) 2023 Dimitri Rothermel,
   Thomas Schuster, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties of any kind (Section 5 of CC BY 4.0; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2301_10050.MultiLayer

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Scaling Symmetries, Thick-Layer Limits, and Smoothness of Multi-Layered Stacks

Formalization of the scaling symmetries, thick-layer asymptotic reductions, $C^\infty$ smoothness
properties, and four-coating-layer stack witness for Section 3.4 and Section 4 of Dimitri Rothermel
and Thomas Schuster, *"Development of a photothermal measurement model to determine layer thickness
of multi-layered coating systems with unknown thermal properties"* (`arXiv:2301.10050v1`), proved
under standard Lean axioms:

1. **Scaling symmetries**:
   iso-effusive diffusivity-thickness scaling $(\alpha_i, L_i) \mapsto (c^2 \alpha_i, c L_i)$ and
   joint effusivity scaling $(e_0, e_i) \mapsto (\gamma e_0, \gamma e_i)$ for `effectiveGamma` and
   `surfacePhase`.
2. **Thick-layer reductions**:
   asymptotic reduction of an $(m + 2)$-layer stack to a single-layer coating as the second coating
   thickness $L_1 \to +\infty$ (`multiLayer_thickLayer_reduction`) and decay of `surfacePhase` to
   $0$ as the top coating thickness $L_0 \to +\infty$ (`tendsto_surfacePhase_topLayer_atTop`).
3. **Smoothness and multi-layer witness**:
   $C^\infty$ smoothness of `effectiveGamma` and `surfacePhase` on the positive thickness orthant,
   instantiated on a concrete four-coating-layer stack on a substrate (`fourLayerStack_witness`).

## Main declarations

* `Papers.arxiv_2301_10050.effectiveGamma_scale_diffusivity_thickness`,
  `Papers.arxiv_2301_10050.effectiveGamma_scale_effusivity`,
  `Papers.arxiv_2301_10050.surfacePhase_scale_diffusivity_thickness`,
  `Papers.arxiv_2301_10050.surfacePhase_scale_all_effusivities`.
* `Papers.arxiv_2301_10050.tendsto_effectiveGamma_secondLayer_atTop`,
  `Papers.arxiv_2301_10050.multiLayer_thickLayer_reduction`,
  `Papers.arxiv_2301_10050.tendsto_surfacePhase_topLayer_atTop`.
* `Papers.arxiv_2301_10050.contDiffAt_effectiveGamma`,
  `Papers.arxiv_2301_10050.contDiffAt_surfacePhase`,
  `Papers.arxiv_2301_10050.fourLayerStack_witness`.

## Source correspondence

* `thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`):
  - Section 3.4 (`\label{fig:mss}`, `\eqref{finalFormula}`) and Section 4.1–4.2:
    `effectiveGamma_scale_diffusivity_thickness`, `effectiveGamma_scale_effusivity`,
    `surfacePhase_scale_diffusivity_thickness`, `surfacePhase_scale_all_effusivities`,
    `multiLayer_thickLayer_reduction`, `tendsto_surfacePhase_topLayer_atTop`,
    `contDiffAt_effectiveGamma`, `contDiffAt_surfacePhase`, `fourLayerStack_witness`.

## Formalization Notes

None in Section 3.4; the role of the ambient air effusivity $e_0$ under all-parameter scaling in
Section 4.2 is analyzed in `ForwardInverse.lean` and `Errata.lean`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2301_10050

private lemma norm_mul_exp_neg_two_mul_waveNumber_lt_one {z : ℂ} {α₀ ω L₀ : ℝ}
    (hz : ‖z‖ < 1) (hα : 0 < α₀) (hω : 0 < ω) (hL : 0 < L₀) :
    ‖z * Complex.exp (-2 * waveNumber α₀ ω * (L₀ : ℂ))‖ < 1 := by
  rw [norm_mul]
  have hexp := norm_exp_neg_two_mul_waveNumber_lt_one hα hω hL
  nlinarith [norm_nonneg z, norm_nonneg (Complex.exp (-2 * waveNumber α₀ ω * (L₀ : ℂ)))]

private lemma waveNumber_scale_mul {α₀ ω L₀ c : ℝ} (hc : 0 < c) :
    waveNumber (c ^ 2 * α₀) ω * ((c * L₀ : ℝ) : ℂ) = waveNumber α₀ ω * (L₀ : ℂ) := by
  have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
  calc
    waveNumber (c ^ 2 * α₀) ω * ((c * L₀ : ℝ) : ℂ)
        = (waveNumber (c ^ 2 * α₀) ω * (c : ℂ)) * (L₀ : ℂ) := by push_cast; ring
    _ = waveNumber ((c ^ 2 * α₀) / c ^ 2) ω * (L₀ : ℂ) := by rw [waveNumber_mul_scale hc]
    _ = waveNumber α₀ ω * (L₀ : ℂ) := by congr 2; field_simp

/-- Iso-effusive diffusivity-thickness scaling invariance of `effectiveGamma`. -/
theorem effectiveGamma_scale_diffusivity_thickness (m : ℕ) (e : Fin (m + 2) → ℝ)
    (α L : Fin (m + 1) → ℝ) (ω : ℝ) {c : ℝ} (hc : 0 < c) :
    effectiveGamma m e (fun i ↦ c ^ 2 * α i) (fun i ↦ c * L i) ω =
      effectiveGamma m e α L ω := by
  induction m with
  | zero => simp only [effectiveGamma_zero]
  | succ m ih =>
      rw [effectiveGamma_succ, effectiveGamma_succ]
      have htailα : Fin.tail (fun i : Fin (m + 2) ↦ c ^ 2 * α i) =
          fun i : Fin (m + 1) ↦ c ^ 2 * Fin.tail α i := by rfl
      have htailL : Fin.tail (fun i : Fin (m + 2) ↦ c * L i) =
          fun i : Fin (m + 1) ↦ c * Fin.tail L i := by rfl
      rw [htailα, htailL, ih (Fin.tail e) (Fin.tail α) (Fin.tail L)]
      congr 2
      have hexp : -2 * waveNumber (c ^ 2 * α 1) ω * ((c * L 1 : ℝ) : ℂ) =
          -2 * waveNumber (α 1) ω * (L 1 : ℂ) := by
        calc
          -2 * waveNumber (c ^ 2 * α 1) ω * ((c * L 1 : ℝ) : ℂ)
              = -2 * (waveNumber (c ^ 2 * α 1) ω * ((c * L 1 : ℝ) : ℂ)) := by ring
          _ = -2 * (waveNumber (α 1) ω * (L 1 : ℂ)) := by rw [waveNumber_scale_mul hc]
          _ = -2 * waveNumber (α 1) ω * (L 1 : ℂ) := by ring
      rw [hexp]

/-- Uniform effusivity scaling invariance of `effectiveGamma` under $e_i \mapsto \gamma e_i$. -/
theorem effectiveGamma_scale_effusivity (m : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (e : Fin (m + 2) → ℝ) (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    effectiveGamma m (fun i ↦ γ * e i) α L ω = effectiveGamma m e α L ω := by
  induction m with
  | zero => rw [effectiveGamma_zero, effectiveGamma_zero, reflectionCoeff_scale hγ]
  | succ m ih =>
      rw [effectiveGamma_succ, effectiveGamma_succ, reflectionCoeff_scale hγ]
      have htaile : Fin.tail (fun i : Fin (m + 3) ↦ γ * e i) =
          fun i : Fin (m + 2) ↦ γ * Fin.tail e i := by rfl
      rw [htaile, ih (Fin.tail e) (Fin.tail α) (Fin.tail L)]

/-- Iso-effusive diffusivity-thickness scaling invariance of `surfacePhase`. -/
theorem surfacePhase_scale_diffusivity_thickness (m : ℕ) (e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α L : Fin (m + 1) → ℝ) (ω : ℝ) {c : ℝ} (hc : 0 < c) :
    surfacePhase m e₀ e (fun i ↦ c ^ 2 * α i) (fun i ↦ c * L i) ω =
      surfacePhase m e₀ e α L ω := by
  have hresp : surfaceResponse m e₀ e (fun i ↦ c ^ 2 * α i) (fun i ↦ c * L i) ω =
      surfaceResponse m e₀ e α L ω := by
    rw [surfaceResponse_def, surfaceResponse_def,
      effectiveGamma_scale_diffusivity_thickness m e α L ω hc]
    congr 3
    calc
      -2 * waveNumber (c ^ 2 * α 0) ω * ((c * L 0 : ℝ) : ℂ)
          = -2 * (waveNumber (c ^ 2 * α 0) ω * ((c * L 0 : ℝ) : ℂ)) := by ring
      _ = -2 * (waveNumber (α 0) ω * (L 0 : ℂ)) := by rw [waveNumber_scale_mul hc]
      _ = -2 * waveNumber (α 0) ω * (L 0 : ℂ) := by ring
  rw [surfacePhase_def, surfacePhase_def, hresp]

/-- Joint effusivity scaling invariance of `surfacePhase` under
$(e_0, e_i) \mapsto (\gamma e_0, \gamma e_i)$ for $\gamma \neq 0$. -/
theorem surfacePhase_scale_all_effusivities (m : ℕ) {γ : ℝ} (hγ : γ ≠ 0)
    (e₀ : ℝ) (e : Fin (m + 2) → ℝ) (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    surfacePhase m (γ * e₀) (fun i ↦ γ * e i) α L ω = surfacePhase m e₀ e α L ω := by
  have hresp : surfaceResponse m (γ * e₀) (fun i ↦ γ * e i) α L ω =
      surfaceResponse m e₀ e α L ω := by
    rw [surfaceResponse_def, surfaceResponse_def, reflectionCoeff_scale hγ,
      effectiveGamma_scale_effusivity m hγ e α L ω]
  rw [surfacePhase_def, surfacePhase_def, hresp]

private lemma tendsto_mul_exp_neg_two_mul_waveNumber_zero {f : ℝ → ℂ} {α₀ ω : ℝ}
    (hf : ∀ᶠ L₀ in atTop, ‖f L₀‖ ≤ 1) (hα : 0 < α₀) (hω : 0 < ω) :
    Tendsto (fun L₀ : ℝ ↦ f L₀ * Complex.exp (-2 * waveNumber α₀ ω * (L₀ : ℂ)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hexp : Tendsto (fun L₀ : ℝ ↦ ‖Complex.exp (-2 * waveNumber α₀ ω * (L₀ : ℂ))‖)
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_exp_neg_two_mul_waveNumber hα hω)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hf] with L₀ hL₀
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hL₀

private lemma continuousAt_mobiusReflect_zero (r : ℝ) : ContinuousAt (mobiusReflect r) 0 := by
  have hfn : mobiusReflect r = fun z : ℂ ↦ ((r : ℂ) + z) / (1 + (r : ℂ) * z) :=
    funext (mobiusReflect_def r)
  rw [hfn]
  exact (continuousAt_const.add continuousAt_id).div
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by simp)

private lemma continuousAt_surfaceTransfer_zero (r₀ : ℝ) :
    ContinuousAt (surfaceTransfer r₀) 0 := by
  have hfn : surfaceTransfer r₀ = fun w : ℂ ↦ (1 + w) / (1 - (r₀ : ℂ) * w) :=
    funext (surfaceTransfer_def r₀)
  rw [hfn]
  exact (continuousAt_const.add continuousAt_id).div
    (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simp)

private lemma forall_pos_update {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i, 0 < L i)
    (k : Fin n) {x : ℝ} (hx : 0 < x) : ∀ i, 0 < Function.update L k x i := by
  intro i
  by_cases hi : i = k
  · subst hi; simpa using hx
  · simp [Function.update_of_ne hi, hL i]

/-- Thick-layer asymptotic reduction of `effectiveGamma` as $L_1 \to +\infty$. -/
theorem tendsto_effectiveGamma_secondLayer_atTop (m : ℕ) {e : Fin (m + 3) → ℝ}
    {α L : Fin (m + 2) → ℝ} {ω : ℝ}
    (he : ∀ i, 0 < e i) (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    Tendsto (fun L₁ : ℝ ↦ effectiveGamma (m + 1) e α (Function.update L 1 L₁) ω)
      atTop (𝓝 (reflectionCoeff (e 0) (e 1) : ℂ)) := by
  have hfn : (fun L₁ : ℝ ↦ effectiveGamma (m + 1) e α (Function.update L 1 L₁) ω) =
      fun L₁ : ℝ ↦ mobiusReflect (reflectionCoeff (e 0) (e 1))
        (effectiveGamma m (Fin.tail e) (Fin.tail α) (Fin.tail (Function.update L 1 L₁)) ω *
          Complex.exp (-2 * waveNumber (α 1) ω * (L₁ : ℂ))) := by
    ext L₁; rw [effectiveGamma_succ]; simp
  rw [hfn, ← mobiusReflect_zero (reflectionCoeff (e 0) (e 1))]
  refine (continuousAt_mobiusReflect_zero (reflectionCoeff (e 0) (e 1))).tendsto.comp ?_
  refine tendsto_mul_exp_neg_two_mul_waveNumber_zero ?_ (hα 1) hω
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₁ hL₁
  exact (norm_effectiveGamma_lt_one m (fun i ↦ he i.succ) (fun i ↦ hα i.succ)
    (fun i ↦ forall_pos_update hL 1 hL₁ i.succ) hω).le

/-- Thick-layer asymptotic reduction of an $(m + 2)$-layer coating system to a single-layer
coating system as the second layer thickness $L_1 \to +\infty$. -/
theorem multiLayer_thickLayer_reduction (m : ℕ) (A₀ : ℝ) {e₀ : ℝ}
    {e : Fin (m + 3) → ℝ} {α L : Fin (m + 2) → ℝ} {ω : ℝ}
    (he₀ : 0 < e₀) (he : ∀ i, 0 < e i)
    (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    Tendsto
        (fun L₁ : ℝ ↦ effectiveGamma (m + 1) e α (Function.update L 1 L₁) ω)
        atTop (𝓝 (reflectionCoeff (e 0) (e 1) : ℂ)) ∧
      Tendsto
        (fun L₁ : ℝ ↦ surfacePhasor (m + 1) A₀ e₀ e α (Function.update L 1 L₁) ω)
        atTop (𝓝 (surfacePhasor 0 A₀ e₀ ![e 0, e 1] ![α 0] ![L 0] ω)) := by
  have hγ := tendsto_effectiveGamma_secondLayer_atTop m he hα hL hω
  refine ⟨hγ, ?_⟩
  set R₀ : ℝ := reflectionCoeff (e 0) e₀
  set R₁ : ℝ := reflectionCoeff (e 0) (e 1)
  set T₀ : ℝ := transmissionCoeff (e 0) e₀
  set E₀ : ℂ := Complex.exp (-2 * waveNumber (α 0) ω * (L 0 : ℂ))
  have hfn : (fun L₁ : ℝ ↦ surfacePhasor (m + 1) A₀ e₀ e α (Function.update L 1 L₁) ω) =
      fun L₁ : ℝ ↦ ((T₀ * A₀ : ℝ) : ℂ) *
        ((1 + effectiveGamma (m + 1) e α (Function.update L 1 L₁) ω * E₀) /
          (1 - (R₀ : ℂ) * (effectiveGamma (m + 1) e α (Function.update L 1 L₁) ω * E₀))) := by
    ext L₁
    rw [surfacePhasor_def, surfaceResponse_def, surfaceTransfer_def]
    have hL0 : Function.update L 1 L₁ 0 = L 0 := Function.update_of_ne Fin.zero_ne_one _ _
    dsimp only [R₀, R₁, T₀, E₀]
    rw [hL0]
  have hlim : surfacePhasor 0 A₀ e₀ ![e 0, e 1] ![α 0] ![L 0] ω =
      ((T₀ * A₀ : ℝ) : ℂ) * ((1 + (R₁ : ℂ) * E₀) / (1 - (R₀ : ℂ) * ((R₁ : ℂ) * E₀))) := by
    rw [surfacePhasor_def, surfaceResponse_def, effectiveGamma_zero, surfaceTransfer_def]
    dsimp only [R₀, R₁, T₀, E₀]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hfn, hlim]
  have hw : Tendsto
      (fun L₁ : ℝ ↦ effectiveGamma (m + 1) e α (Function.update L 1 L₁) ω * E₀)
      atTop (𝓝 ((R₁ : ℂ) * E₀)) := hγ.mul tendsto_const_nhds
  have hne : 1 - (R₀ : ℂ) * ((R₁ : ℂ) * E₀) ≠ 0 := by
    refine one_sub_mul_ne_zero_of_lt_one (abs_reflection_lt_one (he 0) he₀) ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hR₁ : |R₁| < 1 := abs_reflection_lt_one (he 0) (he 1)
    have hE₀ : ‖E₀‖ < 1 := norm_exp_neg_two_mul_waveNumber_lt_one (hα 0) hω (hL 0)
    calc
      |R₁| * ‖E₀‖ ≤ 1 * ‖E₀‖ := mul_le_mul_of_nonneg_right hR₁.le (norm_nonneg _)
      _ = ‖E₀‖ := one_mul _
      _ < 1 := hE₀
  exact tendsto_const_nhds.mul
    ((tendsto_const_nhds.add hw).div (tendsto_const_nhds.sub (tendsto_const_nhds.mul hw)) hne)

/-- Thick-layer decay of `surfacePhase` to $0$ as the top coating layer thickness
$L_0 \to +\infty$. -/
theorem tendsto_surfacePhase_topLayer_atTop (m : ℕ) (e₀ : ℝ) {e : Fin (m + 2) → ℝ}
    {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (he : ∀ i, 0 < e i) (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    Tendsto (fun L₀ : ℝ ↦ surfacePhase m e₀ e α (Function.update L 0 L₀) ω)
      atTop (𝓝 0) := by
  have hresp : Tendsto (fun L₀ : ℝ ↦ surfaceResponse m e₀ e α (Function.update L 0 L₀) ω)
      atTop (𝓝 1) := by
    have hfn : (fun L₀ : ℝ ↦ surfaceResponse m e₀ e α (Function.update L 0 L₀) ω) =
        fun L₀ : ℝ ↦ surfaceTransfer (reflectionCoeff (e 0) e₀)
          (effectiveGamma m e α (Function.update L 0 L₀) ω *
            Complex.exp (-2 * waveNumber (α 0) ω * (L₀ : ℂ))) := by
      ext L₀; rw [surfaceResponse_def]; simp
    rw [hfn, ← surfaceTransfer_zero (reflectionCoeff (e 0) e₀)]
    refine (continuousAt_surfaceTransfer_zero (reflectionCoeff (e 0) e₀)).tendsto.comp ?_
    refine tendsto_mul_exp_neg_two_mul_waveNumber_zero ?_ (hα 0) hω
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L₀ hL₀
    exact (norm_effectiveGamma_lt_one m he hα (forall_pos_update hL 0 hL₀) hω).le
  have him : Tendsto (fun L₀ : ℝ ↦ (surfaceResponse m e₀ e α (Function.update L 0 L₀) ω).im)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.one_im] using
      Complex.continuous_im.continuousAt.tendsto.comp hresp
  have hre : Tendsto (fun L₀ : ℝ ↦ (surfaceResponse m e₀ e α (Function.update L 0 L₀) ω).re)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.one_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hresp
  have hdiv : Tendsto
      (fun L₀ : ℝ ↦ (surfaceResponse m e₀ e α (Function.update L 0 L₀) ω).im /
        (surfaceResponse m e₀ e α (Function.update L 0 L₀) ω).re)
      atTop (𝓝 (0 / 1)) := him.div hre one_ne_zero
  rw [zero_div] at hdiv
  simp_rw [surfacePhase_def]
  simpa only [Function.comp_def, Real.arctan_zero] using
    Real.continuous_arctan.continuousAt.tendsto.comp hdiv

private lemma contDiffAt_exp_neg_two_mul_waveNumber {m : ℕ} (α₀ ω : ℝ) (i : Fin (m + 1))
    (L : Fin (m + 1) → ℝ) :
    ContDiffAt ℝ ⊤
      (fun L' : Fin (m + 1) → ℝ ↦ Complex.exp (-2 * waveNumber α₀ ω * (L' i : ℂ))) L := by
  let pr : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hproj : ContDiffAt ℝ ⊤ (fun L' : Fin (m + 1) → ℝ ↦ (L' i : ℂ)) L :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp L pr.contDiff.contDiffAt
  exact ((contDiffAt_const (c := -2 * waveNumber α₀ ω)).mul hproj).cexp

private lemma contDiffAt_finTail (m : ℕ) (L : Fin (m + 2) → ℝ) :
    ContDiffAt ℝ ⊤ (Fin.tail : (Fin (m + 2) → ℝ) → (Fin (m + 1) → ℝ)) L := by
  let pr : Fin (m + 2) → (Fin (m + 2) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ)
  exact contDiffAt_pi.mpr fun i ↦ (pr i.succ).contDiff.contDiffAt

private lemma contDiffAt_mobiusReflect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {w : E → ℂ} {x : E} (hr : |r| < 1) (hw : ContDiffAt ℝ ⊤ w x)
    (hw_norm : ‖w x‖ < 1) :
    ContDiffAt ℝ ⊤ (fun y ↦ mobiusReflect r (w y)) x := by
  simp_rw [mobiusReflect_def, div_eq_mul_inv]
  exact ((contDiffAt_const (c := (r : ℂ))).add hw).mul
    (((contDiffAt_const (c := (1 : ℂ))).add
      ((contDiffAt_const (c := (r : ℂ))).mul hw)).inv (one_add_mul_ne_zero_of_lt_one hr hw_norm))

private lemma contDiffAt_surfaceTransfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₀ : ℝ} {w : E → ℂ} {x : E} (hr₀ : |r₀| < 1) (hw : ContDiffAt ℝ ⊤ w x)
    (hw_norm : ‖w x‖ < 1) :
    ContDiffAt ℝ ⊤ (fun y ↦ surfaceTransfer r₀ (w y)) x := by
  simp_rw [surfaceTransfer_def, div_eq_mul_inv]
  exact ((contDiffAt_const (c := (1 : ℂ))).add hw).mul
    (((contDiffAt_const (c := (1 : ℂ))).sub
      ((contDiffAt_const (c := (r₀ : ℂ))).mul hw)).inv
        (one_sub_mul_ne_zero_of_lt_one hr₀ hw_norm))

/-- Real-analytic ($C^\infty$) smoothness of `effectiveGamma` in the positive thickness vector
$L \in \mathbb{R}^{m+1}$. -/
theorem contDiffAt_effectiveGamma (m : ℕ) {e : Fin (m + 2) → ℝ} {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (he : ∀ i, 0 < e i) (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    ContDiffAt ℝ ⊤ (fun L' : Fin (m + 1) → ℝ ↦ effectiveGamma m e α L' ω) L := by
  induction m with
  | zero => simp_rw [effectiveGamma_zero]; exact contDiffAt_const
  | succ m ih =>
      simp_rw [effectiveGamma_succ]
      have htail : ContDiffAt ℝ ⊤
          (fun L' : Fin (m + 2) → ℝ ↦
            effectiveGamma m (Fin.tail e) (Fin.tail α) (Fin.tail L') ω) L :=
        ContDiffAt.comp L
          (ih (fun i ↦ he i.succ) (fun i ↦ hα i.succ) (fun i ↦ hL i.succ))
          (contDiffAt_finTail m L)
      have hexp := contDiffAt_exp_neg_two_mul_waveNumber (α 1) ω 1 L
      have hw_norm : ‖effectiveGamma m (Fin.tail e) (Fin.tail α) (Fin.tail L) ω *
          Complex.exp (-2 * waveNumber (α 1) ω * (L 1 : ℂ))‖ < 1 :=
        norm_mul_exp_neg_two_mul_waveNumber_lt_one
          (norm_effectiveGamma_lt_one m (fun i ↦ he i.succ) (fun i ↦ hα i.succ)
            (fun i ↦ hL i.succ) hω)
          (hα 1) hω (hL 1)
      exact contDiffAt_mobiusReflect (abs_reflection_lt_one (he 0) (he 1))
        (htail.mul hexp) hw_norm

/-- Real-analytic ($C^\infty$) smoothness of `surfacePhase` in the positive thickness vector
$L \in \mathbb{R}^{m+1}$. -/
theorem contDiffAt_surfacePhase (m : ℕ) {e₀ : ℝ} {e : Fin (m + 2) → ℝ}
    {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (he₀ : 0 < e₀) (he : ∀ i, 0 < e i) (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    ContDiffAt ℝ ⊤ (fun L' : Fin (m + 1) → ℝ ↦ surfacePhase m e₀ e α L' ω) L := by
  have hresp : ContDiffAt ℝ ⊤ (fun L' : Fin (m + 1) → ℝ ↦ surfaceResponse m e₀ e α L' ω) L := by
    simp_rw [surfaceResponse_def]
    have hγ := contDiffAt_effectiveGamma m he hα hL hω
    have hexp := contDiffAt_exp_neg_two_mul_waveNumber (α 0) ω 0 L
    have hw_norm : ‖effectiveGamma m e α L ω *
        Complex.exp (-2 * waveNumber (α 0) ω * (L 0 : ℂ))‖ < 1 :=
      norm_mul_exp_neg_two_mul_waveNumber_lt_one
        (norm_effectiveGamma_lt_one m he hα hL hω) (hα 0) hω (hL 0)
    exact contDiffAt_surfaceTransfer (abs_reflection_lt_one (he 0) he₀)
      (hγ.mul hexp) hw_norm
  simp_rw [surfacePhase_def]
  have him : ContDiffAt ℝ ⊤ (fun L' : Fin (m + 1) → ℝ ↦ (surfaceResponse m e₀ e α L' ω).im) L :=
    Complex.imCLM.contDiff.contDiffAt.comp L hresp
  have hre : ContDiffAt ℝ ⊤ (fun L' : Fin (m + 1) → ℝ ↦ (surfaceResponse m e₀ e α L' ω).re) L :=
    Complex.reCLM.contDiff.contDiffAt.comp L hresp
  exact Real.contDiff_arctan.contDiffAt.comp L
    (him.div hre (re_surfaceResponse_pos m he₀ he hα hL hω).ne')

/-- Concrete non-vacuity witness for a four-coating-layer stack ($m = 3$) on a thermally thick
substrate exposed to ambient air, verifying positive effusivities and diffusivities, distinct
adjacent layer effusivities, unit-disk contraction $\|\Gamma_1\| < 1$, terminal reflection
$\Gamma_4 = R_4$, right-half-plane and amplitude positivity, polar factorization, thick-layer
reduction, and $C^\infty$ smoothness in the coating thickness vector. -/
theorem fourLayerStack_witness :
    let k : Fin 5 → ℝ := ![1, 2, 3, 4, 10]
    let c : Fin 5 → ℝ := ![1, 2, 3, 4, 10]
    let e : Fin 5 → ℝ := fun i ↦ effusivity (k i) (c i)
    let α : Fin 4 → ℝ := fun i ↦ diffusivity (k i.castSucc) (c i.castSucc)
    let L : Fin 4 → ℝ := ![1, 2, 1, 2]
    let e₀ : ℝ := 1 / 2
    let A₀ : ℝ := 1
    let ω : ℝ := angularFrequency 1
    (∀ i : Fin 5, 0 < e i) ∧
      (∀ i : Fin 4, e i.castSucc ≠ e i.succ) ∧
      (∀ i : Fin 4, 0 < α i) ∧
      ‖effectiveGamma 3 e α L ω‖ < 1 ∧
      layerGamma 3 e α L ω (Fin.last 3) = (reflectionCoeff (e 3) (e 4) : ℂ) ∧
      0 < (surfacePhasor 3 A₀ e₀ e α L ω).re ∧
      0 < surfaceAmplitude 3 A₀ e₀ e α L ω ∧
      surfacePhasor 3 A₀ e₀ e α L ω =
        ((surfaceAmplitude 3 A₀ e₀ e α L ω : ℝ) : ℂ) *
          Complex.exp ((surfacePhase 3 e₀ e α L ω : ℝ) * Complex.I) ∧
      Tendsto
        (fun L₁ : ℝ ↦ surfacePhasor 3 A₀ e₀ e α (Function.update L 1 L₁) ω)
        atTop (𝓝 (surfacePhasor 0 A₀ e₀ ![e 0, e 1] ![α 0] ![L 0] ω)) ∧
      ContDiffAt ℝ ⊤ (fun L' : Fin 4 → ℝ ↦ surfacePhase 3 e₀ e α L' ω) L := by
  intro k c e α L e₀ A₀ ω
  have hk : ∀ i : Fin 5, 0 < k i := fun i ↦ by dsimp only [k]; fin_cases i <;> norm_num
  have hc : ∀ i : Fin 5, 0 < c i := fun i ↦ by dsimp only [c]; fin_cases i <;> norm_num
  have he : ∀ i : Fin 5, 0 < e i := fun i ↦ effusivity_pos (hk i) (hc i)
  have he_val : ∀ i : Fin 5, e i = k i := fun i ↦ by
    dsimp only [e]; rw [effusivity_def, show c i = k i by rfl, Real.sqrt_mul_self (hk i).le]
  have he_ne : ∀ i : Fin 4, e i.castSucc ≠ e i.succ := fun i ↦ by
    rw [he_val, he_val]; dsimp only [k]; fin_cases i <;> norm_num
  have hα : ∀ i : Fin 4, 0 < α i :=
    fun i ↦ diffusivity_pos (hk i.castSucc) (hc i.castSucc)
  have hL : ∀ i : Fin 4, 0 < L i := fun i ↦ by dsimp only [L]; fin_cases i <;> norm_num
  have he₀ : 0 < e₀ := by dsimp only [e₀]; norm_num
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; norm_num
  have hω : 0 < ω := angularFrequency_pos (by norm_num)
  refine ⟨he, he_ne, hα, norm_effectiveGamma_lt_one 3 he hα hL hω,
    multiLayer_gamma_terminal 3 e α L ω,
    multiLayer_re_phasor_pos 3 hA₀ he₀ he hα hL hω,
    multiLayer_amplitude_pos 3 hA₀ he₀ he hα hL hω,
    (multiLayer_polar_eq 3 0 hA₀ he₀ he hα hL hω).1,
    (multiLayer_thickLayer_reduction 2 A₀ he₀ he hα hL hω).2,
    contDiffAt_surfacePhase 3 he₀ he hα hL hω⟩

end Papers.arxiv_2301_10050
