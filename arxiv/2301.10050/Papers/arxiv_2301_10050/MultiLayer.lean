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

public import Mathlib.Data.Fin.Tuple.Basic
public import Papers.arxiv_2301_10050.Defs

import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multi-Layered Coating Thermal-Wave Superposition

Formalization of Section 3.4 (`\eqref{finalFormula}`) of Dimitri Rothermel and
Thomas Schuster, *"Development of a photothermal measurement model to determine layer thickness of
multi-layered coating systems with unknown thermal properties"* (`arXiv:2301.10050v1`):

1. **Nested effective reflection coefficients**:
   recursive top-interface reflection `effectiveGamma` and indexed interface family `layerGamma`
   over `Fin (m + 1)` for an $(m + 1)$-coating-layer system on a thermally thick substrate,
   proving the substrate terminal condition $\Gamma_n = R_n$ (`multiLayer_gamma_terminal`),
   backward Möbius recurrence (`multiLayer_gamma_recurrence`), multiple-reflection geometric series
   expansion (`multiLayer_gamma_series`), and strict unit-disk contraction $\|\Gamma_j\| < 1$.
2. **Surface temperature phasor, field, amplitude, and phase**:
   `surfaceResponse`, `surfacePhasor`, `surfaceField`, `surfaceAmplitude`, and `surfacePhase`,
   establishing `multiLayer_surfaceTemp_eq`, strict right-half-plane positivity
   `multiLayer_re_phasor_pos`, strict amplitude positivity `multiLayer_amplitude_pos`, and polar
   amplitude-phase factorizations `multiLayer_polar_eq`.

## Main declarations

* `Papers.arxiv_2301_10050.effectiveGamma`, `Papers.arxiv_2301_10050.layerGamma`,
  `Papers.arxiv_2301_10050.layerGamma_top_eq_effectiveGamma`,
  `Papers.arxiv_2301_10050.multiLayer_gamma_terminal`,
  `Papers.arxiv_2301_10050.multiLayer_gamma_recurrence`,
  `Papers.arxiv_2301_10050.multiLayer_gamma_series`,
  `Papers.arxiv_2301_10050.norm_effectiveGamma_lt_one`,
  `Papers.arxiv_2301_10050.norm_layerGamma_lt_one`.
* `Papers.arxiv_2301_10050.surfaceResponse`, `Papers.arxiv_2301_10050.surfacePhasor`,
  `Papers.arxiv_2301_10050.surfaceField`, `Papers.arxiv_2301_10050.surfaceAmplitude`,
  `Papers.arxiv_2301_10050.surfacePhase`,
  `Papers.arxiv_2301_10050.multiLayer_surfaceTemp_eq`,
  `Papers.arxiv_2301_10050.multiLayer_re_phasor_pos`,
  `Papers.arxiv_2301_10050.multiLayer_amplitude_pos`,
  `Papers.arxiv_2301_10050.multiLayer_polar_eq`.

## Source correspondence

* `thermography_multi_layers_arXiv.tex` (`arXiv:2301.10050v1`):
  - Section 3.4 (`\label{fig:mss}`, `\eqref{finalFormula}`): `effectiveGamma`, `layerGamma`,
    `multiLayer_gamma_terminal`, `multiLayer_gamma_recurrence`, `multiLayer_gamma_series`,
    `surfaceResponse`, `surfacePhasor`, `surfaceField`, `surfaceAmplitude`, `surfacePhase`,
    `multiLayer_surfaceTemp_eq`, `multiLayer_re_phasor_pos`, `multiLayer_amplitude_pos`,
    `multiLayer_polar_eq`.

## Formalization Notes

None in Section 3.4.
-/

public section

namespace Papers.arxiv_2301_10050

section RecursiveReflection

/-- Effective thermal-wave reflection coefficient $\Gamma_1$ at the top subsurface interface of an
$(m + 1)$-coating-layer stack on a thermally thick substrate, with layer effusivities
$e \in \mathbb{R}^{m+2}$, coating diffusivities $\alpha \in \mathbb{R}^{m+1}$, coating thicknesses
$L \in \mathbb{R}^{m+1}$, and angular modulation frequency $\omega$. -/
noncomputable def effectiveGamma :
    (m : ℕ) → (Fin (m + 2) → ℝ) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ → ℂ
  | 0, e, _, _, _ => (reflectionCoeff (e 0) (e 1) : ℂ)
  | m + 1, e, α, L, ω =>
      mobiusReflect (reflectionCoeff (e 0) (e 1))
        (effectiveGamma m (Fin.tail e) (Fin.tail α) (Fin.tail L) ω *
          Complex.exp (-2 * waveNumber (α 1) ω * (L 1 : ℂ)))

@[simp]
theorem effectiveGamma_zero (e : Fin 2 → ℝ) (α L : Fin 1 → ℝ) (ω : ℝ) :
    effectiveGamma 0 e α L ω = (reflectionCoeff (e 0) (e 1) : ℂ) := by rfl

/-- Recursive Möbius step for `effectiveGamma` on an $(m + 2)$-coating-layer stack. -/
theorem effectiveGamma_succ (m : ℕ) (e : Fin (m + 3) → ℝ) (α L : Fin (m + 2) → ℝ) (ω : ℝ) :
    effectiveGamma (m + 1) e α L ω =
      mobiusReflect (reflectionCoeff (e 0) (e 1))
        (effectiveGamma m (Fin.tail e) (Fin.tail α) (Fin.tail L) ω *
          Complex.exp (-2 * waveNumber (α 1) ω * (L 1 : ℂ))) := by rfl

@[simp]
theorem effectiveGamma_const {c : ℝ} (hc : c ≠ 0) (m : ℕ) (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    effectiveGamma m (fun _ ↦ c) α L ω = 0 := by
  induction m with
  | zero => rw [effectiveGamma_zero, reflectionCoeff_self hc, Complex.ofReal_zero]
  | succ m ih =>
      rw [effectiveGamma_succ, reflectionCoeff_self hc]
      have htail : Fin.tail (fun _ : Fin (m + 3) ↦ c) = fun _ : Fin (m + 2) ↦ c := by rfl
      rw [htail, ih (Fin.tail α) (Fin.tail L), zero_mul, mobiusReflect_zero, Complex.ofReal_zero]

/-- Indexed nested effective reflection coefficient $\Gamma_j$ (`j : Fin (m + 1)`) across all
$m + 1$ subsurface interfaces of an $(m + 1)$-coating-layer system on a thermally thick
substrate. -/
noncomputable def layerGamma :
    (m : ℕ) → (Fin (m + 2) → ℝ) → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ → Fin (m + 1) → ℂ
  | 0, e, _, _, _, _ => (reflectionCoeff (e 0) (e 1) : ℂ)
  | m + 1, e, α, L, ω, j =>
      Fin.cases
        (mobiusReflect (reflectionCoeff (e 0) (e 1))
          (layerGamma m (Fin.tail e) (Fin.tail α) (Fin.tail L) ω 0 *
            Complex.exp (-2 * waveNumber (α 1) ω * (L 1 : ℂ))))
        (fun k ↦ layerGamma m (Fin.tail e) (Fin.tail α) (Fin.tail L) ω k)
        j

@[simp]
theorem layerGamma_zero (e : Fin 2 → ℝ) (α L : Fin 1 → ℝ) (ω : ℝ) (j : Fin 1) :
    layerGamma 0 e α L ω j = (reflectionCoeff (e 0) (e 1) : ℂ) := by rfl

@[simp]
theorem layerGamma_succ_zero (m : ℕ) (e : Fin (m + 3) → ℝ) (α L : Fin (m + 2) → ℝ) (ω : ℝ) :
    layerGamma (m + 1) e α L ω 0 =
      mobiusReflect (reflectionCoeff (e 0) (e 1))
        (layerGamma m (Fin.tail e) (Fin.tail α) (Fin.tail L) ω 0 *
          Complex.exp (-2 * waveNumber (α 1) ω * (L 1 : ℂ))) := by rfl

@[simp]
theorem layerGamma_succ_succ (m : ℕ) (e : Fin (m + 3) → ℝ) (α L : Fin (m + 2) → ℝ)
    (ω : ℝ) (k : Fin (m + 1)) :
    layerGamma (m + 1) e α L ω k.succ =
      layerGamma m (Fin.tail e) (Fin.tail α) (Fin.tail L) ω k := by rfl

/-- At the top subsurface interface $j = 0$, `layerGamma` coincides with `effectiveGamma`. -/
@[simp]
theorem layerGamma_top_eq_effectiveGamma (m : ℕ) (e : Fin (m + 2) → ℝ)
    (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    layerGamma m e α L ω 0 = effectiveGamma m e α L ω := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [layerGamma_succ_zero, effectiveGamma_succ, ih (Fin.tail e) (Fin.tail α) (Fin.tail L)]

/-- Terminal condition $\Gamma_n = R_n$ at the bottom coating-to-substrate interface
`Fin.last m`. -/
theorem multiLayer_gamma_terminal (m : ℕ) (e : Fin (m + 2) → ℝ)
    (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    layerGamma m e α L ω (Fin.last m) =
      (reflectionCoeff (e (Fin.castSucc (Fin.last m))) (e (Fin.last (m + 1))) : ℂ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [← Fin.succ_last m, layerGamma_succ_succ, ih (Fin.tail e) (Fin.tail α) (Fin.tail L)]
      have h1 : Fin.tail e (Fin.castSucc (Fin.last m)) =
          e (Fin.castSucc (Fin.last m).succ) := by
        simp [Fin.tail, Fin.succ_castSucc]
      have h2 : Fin.tail e (Fin.last (m + 1)) = e (Fin.last (m + 2)) := by
        simp [Fin.tail, Fin.succ_last]
      rw [h1, h2]

/-- Backward Möbius recurrence step for `layerGamma` at every interior interface `j : Fin m`:
$\Gamma_j = \frac{R_j + \Gamma_{j+1} \exp(-2\sigma_{j+1} L_{j+1})}
{1 + R_j \Gamma_{j+1} \exp(-2\sigma_{j+1} L_{j+1})}$. -/
theorem multiLayer_gamma_recurrence {m : ℕ} (j : Fin m)
    (e : Fin (m + 2) → ℝ) (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    let R_j : ℝ := reflectionCoeff (e j.castSucc.castSucc) (e j.succ.castSucc)
    let Γ_next : ℂ := layerGamma m e α L ω j.succ
    let σ_next : ℂ := waveNumber (α j.succ) ω
    let L_next : ℝ := L j.succ
    layerGamma m e α L ω j.castSucc =
      ((R_j : ℂ) + Γ_next * Complex.exp (-2 * σ_next * (L_next : ℂ))) /
        (1 + (R_j : ℂ) * Γ_next * Complex.exp (-2 * σ_next * (L_next : ℂ))) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · intro R_j Γ_next σ_next L_next
        change layerGamma (m + 1) e α L ω 0 = _
        rw [layerGamma_succ_zero, mobiusReflect_def]
        change ((R_j : ℂ) + Γ_next * Complex.exp (-2 * σ_next * (L_next : ℂ))) /
            (1 + (R_j : ℂ) * (Γ_next * Complex.exp (-2 * σ_next * (L_next : ℂ)))) = _
        ring
      · intro R_j Γ_next σ_next L_next
        have hstep := ih k (Fin.tail e) (Fin.tail α) (Fin.tail L)
        dsimp only [Fin.tail] at hstep
        dsimp only [R_j, Γ_next, σ_next, L_next]
        rw [← Fin.succ_castSucc, layerGamma_succ_succ, layerGamma_succ_succ]
        simpa only [Fin.succ_castSucc] using hstep

private lemma norm_mul_exp_neg_two_mul_waveNumber_lt_one {z : ℂ} {α₀ ω L₀ : ℝ}
    (hz : ‖z‖ < 1) (hα : 0 < α₀) (hω : 0 < ω) (hL : 0 < L₀) :
    ‖z * Complex.exp (-2 * waveNumber α₀ ω * (L₀ : ℂ))‖ < 1 := by
  rw [norm_mul]
  have hexp := norm_exp_neg_two_mul_waveNumber_lt_one hα hω hL
  nlinarith [norm_nonneg z, norm_nonneg (Complex.exp (-2 * waveNumber α₀ ω * (L₀ : ℂ)))]

/-- Strict unit-disk contraction $\|\Gamma_1\| < 1$ for `effectiveGamma` on any stack with positive
parameters. -/
theorem norm_effectiveGamma_lt_one (m : ℕ) {e : Fin (m + 2) → ℝ} {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (he : ∀ i, 0 < e i) (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    ‖effectiveGamma m e α L ω‖ < 1 := by
  induction m with
  | zero =>
      rw [effectiveGamma_zero, Complex.norm_real, Real.norm_eq_abs]
      exact abs_reflection_lt_one (he 0) (he 1)
  | succ m ih =>
      rw [effectiveGamma_succ]
      refine norm_mobiusReflect_lt_one (abs_reflection_lt_one (he 0) (he 1)) ?_
      exact norm_mul_exp_neg_two_mul_waveNumber_lt_one
        (ih (fun i ↦ he i.succ) (fun i ↦ hα i.succ) (fun i ↦ hL i.succ))
        (hα 1) hω (hL 1)

/-- Strict unit-disk contraction $\|\Gamma_j\| < 1$ at every subsurface interface `j : Fin (m + 1)`
on any stack with positive parameters. -/
theorem norm_layerGamma_lt_one (m : ℕ) {e : Fin (m + 2) → ℝ} {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (he : ∀ i, 0 < e i) (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω)
    (j : Fin (m + 1)) :
    ‖layerGamma m e α L ω j‖ < 1 := by
  induction m with
  | zero =>
      rw [layerGamma_zero, Complex.norm_real, Real.norm_eq_abs]
      exact abs_reflection_lt_one (he 0) (he 1)
  | succ m ih =>
      refine Fin.cases ?_ (fun k ↦ ?_) j
      · rw [layerGamma_succ_zero]
        refine norm_mobiusReflect_lt_one (abs_reflection_lt_one (he 0) (he 1)) ?_
        exact norm_mul_exp_neg_two_mul_waveNumber_lt_one
          (ih (fun i ↦ he i.succ) (fun i ↦ hα i.succ) (fun i ↦ hL i.succ) 0)
          (hα 1) hω (hL 1)
      · rw [layerGamma_succ_succ]
        exact ih (fun i ↦ he i.succ) (fun i ↦ hα i.succ) (fun i ↦ hL i.succ) k

/-- Multiple-reflection geometric series expansion of `layerGamma` at any interior interface
`j : Fin m`:
$\Gamma_j = R_j + T_j T_j' \Gamma_{j+1} \exp(-2\sigma_{j+1} L_{j+1})
\sum_{k=0}^{\infty} \bigl(R_j' \Gamma_{j+1} \exp(-2\sigma_{j+1} L_{j+1})\bigr)^k$. -/
theorem multiLayer_gamma_series {m : ℕ} (j : Fin m)
    {e : Fin (m + 2) → ℝ} {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (he : ∀ i, 0 < e i) (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    let R_j : ℝ := reflectionCoeff (e j.castSucc.castSucc) (e j.succ.castSucc)
    let R_j' : ℝ := reflectionCoeff (e j.succ.castSucc) (e j.castSucc.castSucc)
    let T_j : ℝ := transmissionCoeff (e j.castSucc.castSucc) (e j.succ.castSucc)
    let T_j' : ℝ := transmissionCoeff (e j.succ.castSucc) (e j.castSucc.castSucc)
    let Γ_next : ℂ := layerGamma m e α L ω j.succ
    let σ_next : ℂ := waveNumber (α j.succ) ω
    let L_next : ℝ := L j.succ
    layerGamma m e α L ω j.castSucc =
      (R_j : ℂ) + ((T_j * T_j' : ℝ) : ℂ) * Γ_next * Complex.exp (-2 * σ_next * (L_next : ℂ)) *
        ∑' k : ℕ, (((R_j' : ℂ) * Γ_next * Complex.exp (-2 * σ_next * (L_next : ℂ))) ^ k) := by
  intro R_j R_j' T_j T_j' Γ_next σ_next L_next
  set E : ℂ := Complex.exp (-2 * σ_next * (L_next : ℂ))
  have hrec_step := multiLayer_gamma_recurrence j e α L ω
  dsimp only at hrec_step
  have hm_eq : layerGamma m e α L ω j.castSucc = mobiusReflect R_j (Γ_next * E) := by
    rw [hrec_step, mobiusReflect_def]
    dsimp only [R_j, Γ_next, σ_next, L_next, E]
    ring
  have hR : |R_j| < 1 := abs_reflection_lt_one (he j.castSucc.castSucc) (he j.succ.castSucc)
  have hw : ‖Γ_next * E‖ < 1 :=
    norm_mul_exp_neg_two_mul_waveNumber_lt_one
      (norm_layerGamma_lt_one m he hα hL hω j.succ) (hα j.succ) hω (hL j.succ)
  rw [hm_eq, mobiusReflect_eq_tsum hR hw]
  have hrec : (1 : ℂ) - (R_j : ℂ) ^ 2 = ((T_j * T_j' : ℝ) : ℂ) := by
    exact_mod_cast (transmission_reciprocity (he j.castSucc.castSucc).ne'
      (he j.succ.castSucc).ne').symm
  have hswap : -(R_j : ℂ) = (R_j' : ℂ) := by
    exact_mod_cast (reflection_upward_eq_neg (he j.castSucc.castSucc).ne'
      (he j.succ.castSucc).ne').symm
  rw [hrec, hswap]
  have hterm : (fun k : ℕ ↦ (R_j' : ℂ) ^ k * (Γ_next * E) ^ (k + 1)) =
      fun k : ℕ ↦ (Γ_next * E) * (((R_j' : ℂ) * Γ_next * E) ^ k) := by
    ext k; ring
  rw [hterm, tsum_mul_left]
  ring

end RecursiveReflection

section SurfacePhasorAndPolar

/-- Normalized complex surface temperature transfer factor
$H = \frac{1 + \Gamma_1 \exp(-2\sigma_1 L_1)}{1 - R_0 \Gamma_1 \exp(-2\sigma_1 L_1)}$. -/
noncomputable def surfaceResponse (m : ℕ) (e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω : ℝ) : ℂ :=
  surfaceTransfer (reflectionCoeff (e 0) e₀)
    (effectiveGamma m e α L ω * Complex.exp (-2 * waveNumber (α 0) ω * (L 0 : ℂ)))

/-- Definitional unfolding for `surfaceResponse`. -/
theorem surfaceResponse_def (m : ℕ) (e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω : ℝ) :
    surfaceResponse m e₀ e α L ω =
      surfaceTransfer (reflectionCoeff (e 0) e₀)
        (effectiveGamma m e α L ω * Complex.exp (-2 * waveNumber (α 0) ω * (L 0 : ℂ))) := by rfl

@[simp]
theorem surfaceResponse_const {c : ℝ} (hc : c ≠ 0) (m : ℕ) (e₀ : ℝ)
    (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    surfaceResponse m e₀ (fun _ ↦ c) α L ω = 1 := by
  rw [surfaceResponse_def, effectiveGamma_const hc, zero_mul, surfaceTransfer_zero]

/-- Complex surface temperature phasor $\tilde{T}(x = 0) = T_0 A_0 H$ with the $-\pi / 4$
semi-infinite phase normalization factored out. -/
noncomputable def surfacePhasor (m : ℕ) (A₀ e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω : ℝ) : ℂ :=
  ((transmissionCoeff (e 0) e₀ * A₀ : ℝ) : ℂ) * surfaceResponse m e₀ e α L ω

/-- Definitional unfolding for `surfacePhasor`. -/
theorem surfacePhasor_def (m : ℕ) (A₀ e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω : ℝ) :
    surfacePhasor m A₀ e₀ e α L ω =
      ((transmissionCoeff (e 0) e₀ * A₀ : ℝ) : ℂ) * surfaceResponse m e₀ e α L ω := by rfl

/-- Time-dependent complex surface temperature
$T(x = 0, t) = \tilde{T}(x = 0) \exp\bigl[i(\omega t - \pi / 4)\bigr]$. -/
noncomputable def surfaceField (m : ℕ) (A₀ e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω t : ℝ) : ℂ :=
  surfacePhasor m A₀ e₀ e α L ω * Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding for `surfaceField`. -/
theorem surfaceField_def (m : ℕ) (A₀ e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω t : ℝ) :
    surfaceField m A₀ e₀ e α L ω t =
      surfacePhasor m A₀ e₀ e α L ω *
        Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by rfl

/-- Real surface temperature oscillation amplitude $A_{\tilde{T}} = |\tilde{T}(x = 0)|$. -/
noncomputable def surfaceAmplitude (m : ℕ) (A₀ e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω : ℝ) : ℝ :=
  ‖surfacePhasor m A₀ e₀ e α L ω‖

/-- Definitional unfolding for `surfaceAmplitude`. -/
theorem surfaceAmplitude_def (m : ℕ) (A₀ e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω : ℝ) :
    surfaceAmplitude m A₀ e₀ e α L ω = ‖surfacePhasor m A₀ e₀ e α L ω‖ := by rfl

/-- Surface temperature phase angle
$\varphi_{\tilde{T}} = \arctan(\mathrm{Im}(H) / \mathrm{Re}(H))$. -/
noncomputable def surfacePhase (m : ℕ) (e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω : ℝ) : ℝ :=
  Real.arctan ((surfaceResponse m e₀ e α L ω).im / (surfaceResponse m e₀ e α L ω).re)

/-- Definitional unfolding for `surfacePhase`. -/
theorem surfacePhase_def (m : ℕ) (e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α : Fin (m + 1) → ℝ) (L : Fin (m + 1) → ℝ) (ω : ℝ) :
    surfacePhase m e₀ e α L ω =
      Real.arctan ((surfaceResponse m e₀ e α L ω).im / (surfaceResponse m e₀ e α L ω).re) := by rfl

@[simp]
theorem surfacePhase_const {c : ℝ} (hc : c ≠ 0) (m : ℕ) (e₀ : ℝ)
    (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    surfacePhase m e₀ (fun _ ↦ c) α L ω = 0 := by
  rw [surfacePhase_def, surfaceResponse_const hc]
  simp

/-- General time-dependent surface temperature formula for an $(m + 1)$-layer coating system:
$T(x = 0, t) = A_0 T_0
\frac{1 + \Gamma_1 \exp(-2\sigma_1 L_1)}{1 - R_0 \Gamma_1 \exp(-2\sigma_1 L_1)}
\exp\bigl[i(\omega t - \pi / 4)\bigr]$. -/
theorem multiLayer_surfaceTemp_eq (m : ℕ) (A₀ e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α L : Fin (m + 1) → ℝ) (ω t : ℝ) :
    let T₀ : ℝ := transmissionCoeff (e 0) e₀
    let R₀ : ℝ := reflectionCoeff (e 0) e₀
    let σ₁ : ℂ := waveNumber (α 0) ω
    let Γ₁ : ℂ := effectiveGamma m e α L ω
    surfaceField m A₀ e₀ e α L ω t =
      ((A₀ * T₀ : ℝ) : ℂ) *
        ((1 + Γ₁ * Complex.exp (-2 * σ₁ * (L 0 : ℂ))) /
          (1 - (R₀ : ℂ) * Γ₁ * Complex.exp (-2 * σ₁ * (L 0 : ℂ)))) *
        Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  intro T₀ R₀ σ₁ Γ₁
  rw [surfaceField_def, surfacePhasor_def, surfaceResponse_def, surfaceTransfer_def]
  change ((T₀ * A₀ : ℝ) : ℂ) *
      ((1 + Γ₁ * Complex.exp (-2 * σ₁ * (L 0 : ℂ))) /
        (1 - (R₀ : ℂ) * (Γ₁ * Complex.exp (-2 * σ₁ * (L 0 : ℂ))))) *
      Complex.exp (((ω * t - Real.pi / 4 : ℝ) : ℂ) * Complex.I) = _
  push_cast; ring

/-- Strict right-half-plane positivity $\mathrm{Re}(H) > 0$ of `surfaceResponse`. -/
theorem re_surfaceResponse_pos (m : ℕ) {e₀ : ℝ} {e : Fin (m + 2) → ℝ}
    {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (he₀ : 0 < e₀) (he : ∀ i, 0 < e i) (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    0 < (surfaceResponse m e₀ e α L ω).re := by
  rw [surfaceResponse_def]
  refine re_surfaceTransfer_pos (abs_reflection_lt_one (he 0) he₀) ?_
  exact norm_mul_exp_neg_two_mul_waveNumber_lt_one
    (norm_effectiveGamma_lt_one m he hα hL hω) (hα 0) hω (hL 0)

/-- Strict right-half-plane positivity $\mathrm{Re}[\tilde{T}(x = 0)] > 0$ of `surfacePhasor`. -/
theorem multiLayer_re_phasor_pos (m : ℕ) {A₀ e₀ : ℝ} {e : Fin (m + 2) → ℝ}
    {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (hA₀ : 0 < A₀) (he₀ : 0 < e₀) (he : ∀ i, 0 < e i)
    (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    0 < (surfacePhasor m A₀ e₀ e α L ω).re := by
  rw [surfacePhasor_def, Complex.re_ofReal_mul]
  exact mul_pos (mul_pos (transmissionCoeff_pos (he 0) he₀) hA₀)
    (re_surfaceResponse_pos m he₀ he hα hL hω)

/-- Strict positivity $A_{\tilde{T}} \in \mathbb{R}_+$ of `surfaceAmplitude`. -/
theorem multiLayer_amplitude_pos (m : ℕ) {A₀ e₀ : ℝ} {e : Fin (m + 2) → ℝ}
    {α L : Fin (m + 1) → ℝ} {ω : ℝ}
    (hA₀ : 0 < A₀) (he₀ : 0 < e₀) (he : ∀ i, 0 < e i)
    (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    0 < surfaceAmplitude m A₀ e₀ e α L ω := by
  rw [surfaceAmplitude_def]
  exact lt_of_lt_of_le (multiLayer_re_phasor_pos m hA₀ he₀ he hα hL hω) (Complex.re_le_norm _)

/-- Euclidean square-root formula
$A_{\tilde{T}} = \sqrt{\mathrm{Re}[\tilde{T}(x = 0)]^2 + \mathrm{Im}[\tilde{T}(x = 0)]^2}$. -/
theorem surfaceAmplitude_eq_sqrt (m : ℕ) (A₀ e₀ : ℝ) (e : Fin (m + 2) → ℝ)
    (α L : Fin (m + 1) → ℝ) (ω : ℝ) :
    surfaceAmplitude m A₀ e₀ e α L ω =
      Real.sqrt ((surfacePhasor m A₀ e₀ e α L ω).re ^ 2 +
        (surfacePhasor m A₀ e₀ e α L ω).im ^ 2) := by
  rw [surfaceAmplitude_def, Complex.norm_def, Complex.normSq_apply, sq, sq]

/-- Expression of `surfacePhase` directly from `surfacePhasor`:
$\varphi_{\tilde{T}} = \arctan(\mathrm{Im}[\tilde{T}(x = 0)] / \mathrm{Re}[\tilde{T}(x = 0)])$. -/
theorem surfacePhase_eq_arctan_phasor (m : ℕ) {A₀ e₀ : ℝ} {e : Fin (m + 2) → ℝ}
    (α L : Fin (m + 1) → ℝ) (ω : ℝ)
    (hA₀ : 0 < A₀) (he₀ : 0 < e₀) (he : ∀ i, 0 < e i) :
    surfacePhase m e₀ e α L ω =
      Real.arctan ((surfacePhasor m A₀ e₀ e α L ω).im / (surfacePhasor m A₀ e₀ e α L ω).re) := by
  rw [surfacePhase_def, surfacePhasor_def, Complex.im_ofReal_mul, Complex.re_ofReal_mul]
  have hc : transmissionCoeff (e 0) e₀ * A₀ ≠ 0 :=
    (mul_pos (transmissionCoeff_pos (he 0) he₀) hA₀).ne'
  rw [mul_div_mul_left _ _ hc]

/-- Polar coordinate factorization $\tilde{T}(x = 0) = A_{\tilde{T}} \exp(i \varphi_{\tilde{T}})$
and $T(x = 0, t) = A_{\tilde{T}} \exp\bigl[i(\omega t + \varphi_{\tilde{T}} - \pi / 4)\bigr]$
for an $(m + 1)$-layer coating system. -/
theorem multiLayer_polar_eq (m : ℕ) {A₀ e₀ : ℝ} {e : Fin (m + 2) → ℝ}
    {α L : Fin (m + 1) → ℝ} {ω : ℝ} (t : ℝ)
    (hA₀ : 0 < A₀) (he₀ : 0 < e₀) (he : ∀ i, 0 < e i)
    (hα : ∀ i, 0 < α i) (hL : ∀ i, 0 < L i) (hω : 0 < ω) :
    surfacePhasor m A₀ e₀ e α L ω =
        ((surfaceAmplitude m A₀ e₀ e α L ω : ℝ) : ℂ) *
          Complex.exp ((surfacePhase m e₀ e α L ω : ℝ) * Complex.I) ∧
      surfaceField m A₀ e₀ e α L ω t =
        ((surfaceAmplitude m A₀ e₀ e α L ω : ℝ) : ℂ) *
          Complex.exp
            (((ω * t + surfacePhase m e₀ e α L ω - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  have hphasor : surfacePhasor m A₀ e₀ e α L ω =
      ((surfaceAmplitude m A₀ e₀ e α L ω : ℝ) : ℂ) *
        Complex.exp ((surfacePhase m e₀ e α L ω : ℝ) * Complex.I) := by
    have hpol := polar_eq_of_re_pos (multiLayer_re_phasor_pos m hA₀ he₀ he hα hL hω)
    rw [← surfaceAmplitude_def, ← surfacePhase_eq_arctan_phasor m α L ω hA₀ he₀ he] at hpol
    exact hpol
  refine ⟨hphasor, ?_⟩
  rw [surfaceField_def, hphasor, mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

end SurfacePhasorAndPolar

end Papers.arxiv_2301_10050
