module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasiia Emelianova, Vladimir Nekorkin,
   "Adaptation rules inducing synchronization of heterogeneous Kuramoto oscillator network with
   triadic couplings", arXiv:2311.06039 (v1), https://arxiv.org/abs/2311.06039v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06039.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stability Loss Borders, Synchronization Region, and Desynchronization Cascade

This module formalizes Section 6 and the synchronization-region geometry of Emelianova and
Nekorkin (`arXiv:2311.06039v1`) under standard Lean axioms:

1. **Stability-loss thresholds and $\arccos$ domains**: `leftBorderArg`, `rightBorderArg`,
   `InLeftBorderDomain`, `InRightBorderDomain`, and `leftStabilityBorder`, `rightStabilityBorder`
   valued in `[\pi, 2\pi]`.
2. **Saddle-node bifurcation characterizations**: inverse-cosine branch identities on
   `[\pi, 2\pi]` (`arccos_cos_of_mem_Icc`, `cos_eq_iff_of_mem_Icc`), equivalences between
   `\Gamma = \mp 1` and `\beta = \beta_{left}, \beta_{right}` inside the `\arccos` domain,
   vanishing Lyapunov exponents, branch coalescence (modulo `\pi/2` at `\Gamma = -1`), and
   parameter benchmarks.
3. **Synchronization intervals**: monotonicity of `2\pi - \arccos`, uniform-ensemble locking on
   `[-\Delta, \Delta]`, symmetry around Hebbian plasticity `\beta = 3\pi/2`, critical coupling
   `\Lambda > 2\Delta / R_2^2`, and interval widening as `\Lambda` increases.
4. **Frequency ordering and `$R_2$`-cascade desynchronization**: strict monotonicity in `\omega`,
   strict border shifts as `$R_2$` decreases, and sequential crossing of lower-frequency
   oscillators out of the synchronous equilibrium regime.

## Main declarations

- `leftBorderArg`, `rightBorderArg`, `InLeftBorderDomain`, `InRightBorderDomain`,
  `leftStabilityBorder`, `rightStabilityBorder`, `leftStabilityBorder_mem_Icc`,
  `rightStabilityBorder_mem_Icc`.
- `arccos_cos_of_mem_Icc`, `cos_eq_iff_of_mem_Icc`, `strictMonoOn_cos_Icc_pi_two_pi`,
  `triadicExcitationParam_eq_neg_one_iff_leftStabilityBorder`,
  `triadicExcitationParam_eq_one_iff_rightStabilityBorder`,
  `lyapunovExponentStable_leftStabilityBorder`, `stableStationaryPhase_leftStabilityBorder`,
  `lyapunovExponentStable_rightStabilityBorder`, `stableStationaryPhase_rightStabilityBorder`.
- `strictMonoOn_two_pi_sub_arccos`, `abs_triadicExcitationParam_lt_one_iff_cos`,
  `forall_mem_Icc_abs_excitation_lt_one_iff`,
  `leftStabilityBorder_add_rightStabilityBorder_neg`,
  `leftStabilityBorder_lt_rightStabilityBorder_iff`, `syncInterval_ssubset_of_lt_coupling`.
- `leftStabilityBorder_lt_of_lt_freq`, `rightStabilityBorder_lt_of_lt_freq`,
  `leftStabilityBorder_lt_of_lt_orderParam`, `rightStabilityBorder_lt_of_lt_orderParam`,
  `lt_leftStabilityBorder_and_excitation_lt_of_cascade`, `exists_cascade_crossing_of_lt_freq`.

## Source correspondence

- Equations `(14)`–`(15)`, domain limits,
  frequency ordering, and `$R_2$`-cascade mechanism in Section 6 (`\label{sec:loss}`,
  `aipsamp8.tex` lines 272–283) and Figure 6 (`\label{fig:beta_omegas_threshold}`, line 239).
- Critical coupling threshold and synchronization-region expansion in Section 5 (`aipsamp8.tex`
  line 233, Figure 3a `\label{fig:beta_K_R2}`).

## Formalization Notes

In Section 6 (`aipsamp8.tex` line 274), `\beta_{left}` and `\beta_{right}` are derived from the
literal double-root condition `\theta_i^{1*} = \theta_i^{2*}`, whereas at `\beta = \beta_{left}`,
`\Gamma = -1` and `\theta_i^{1*} - \theta_i^{2*} = \pi / 2 \neq 0` (coalescence modulo the
`\pi / 2` symmetry of Eq. 5); see `stableStationaryPhase_ne_unstable_leftBorder_benchmark` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2311_06039

open Real Set

/-! ### Left and right stability-loss borders and $\arccos$ domains -/

section BorderDefinitions

/-- Normalized argument $\frac{2}{\Lambda}(\omega - \frac{\Lambda R_2^2}{2})$ passed to
$\arccos$ in the left stability-loss threshold. -/
noncomputable def leftBorderArg (Λ R₂ ω : ℝ) : ℝ := (2 / Λ) * (ω - Λ * R₂ ^ 2 / 2)

@[simp] theorem leftBorderArg_apply (Λ R₂ ω : ℝ) :
    leftBorderArg Λ R₂ ω = (2 / Λ) * (ω - Λ * R₂ ^ 2 / 2) := by rfl

/-- Unapplied definitional equality for `leftBorderArg`. -/
theorem leftBorderArg_def :
    leftBorderArg = fun Λ R₂ ω ↦ (2 / Λ) * (ω - Λ * R₂ ^ 2 / 2) := by rfl

/-- Normalized argument $\frac{2}{\Lambda}(\omega + \frac{\Lambda R_2^2}{2})$ passed to
$\arccos$ in the right stability-loss threshold. -/
noncomputable def rightBorderArg (Λ R₂ ω : ℝ) : ℝ := (2 / Λ) * (ω + Λ * R₂ ^ 2 / 2)

@[simp] theorem rightBorderArg_apply (Λ R₂ ω : ℝ) :
    rightBorderArg Λ R₂ ω = (2 / Λ) * (ω + Λ * R₂ ^ 2 / 2) := by rfl

/-- Unapplied definitional equality for `rightBorderArg`. -/
theorem rightBorderArg_def :
    rightBorderArg = fun Λ R₂ ω ↦ (2 / Λ) * (ω + Λ * R₂ ^ 2 / 2) := by rfl

/-- Simplified form `leftBorderArg Λ R₂ ω = 2 * ω / Λ - R₂ ^ 2` for $\Lambda \ne 0$. -/
theorem leftBorderArg_eq_sub {Λ : ℝ} (hΛ : Λ ≠ 0) (R₂ ω : ℝ) :
    leftBorderArg Λ R₂ ω = 2 * ω / Λ - R₂ ^ 2 := by rw [leftBorderArg_apply]; field_simp [hΛ]

/-- Simplified form `rightBorderArg Λ R₂ ω = 2 * ω / Λ + R₂ ^ 2` for $\Lambda \ne 0$. -/
theorem rightBorderArg_eq_add {Λ : ℝ} (hΛ : Λ ≠ 0) (R₂ ω : ℝ) :
    rightBorderArg Λ R₂ ω = 2 * ω / Λ + R₂ ^ 2 := by rw [rightBorderArg_apply]; field_simp [hΛ]

/-- Reflection identity `leftBorderArg Λ R₂ ω = -rightBorderArg Λ R₂ (-ω)`. -/
theorem leftBorderArg_eq_neg_rightBorderArg_neg (Λ R₂ ω : ℝ) :
    leftBorderArg Λ R₂ ω = -rightBorderArg Λ R₂ (-ω) := by
  rw [leftBorderArg_apply, rightBorderArg_apply]; ring

/-- For $\Lambda > 0$ and $R_2 > 0$, `leftBorderArg Λ R₂ ω < rightBorderArg Λ R₂ ω`. -/
theorem leftBorderArg_lt_rightBorderArg {Λ R₂ : ℝ} (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (ω : ℝ) :
    leftBorderArg Λ R₂ ω < rightBorderArg Λ R₂ ω := by
  rw [leftBorderArg_eq_sub hΛ.ne', rightBorderArg_eq_add hΛ.ne']; linarith [sq_pos_of_pos hR₂]

/-- Domain predicate `leftBorderArg Λ R₂ ω ∈ [-1, 1]` for the left stability-loss threshold. -/
def InLeftBorderDomain (Λ R₂ ω : ℝ) : Prop := leftBorderArg Λ R₂ ω ∈ Set.Icc (-1 : ℝ) 1

@[simp] theorem inLeftBorderDomain_iff (Λ R₂ ω : ℝ) :
    InLeftBorderDomain Λ R₂ ω ↔ leftBorderArg Λ R₂ ω ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Unapplied definitional equality for `InLeftBorderDomain`. -/
theorem inLeftBorderDomain_def :
    InLeftBorderDomain = fun Λ R₂ ω ↦ leftBorderArg Λ R₂ ω ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Domain predicate `rightBorderArg Λ R₂ ω ∈ [-1, 1]` for the right stability-loss threshold. -/
def InRightBorderDomain (Λ R₂ ω : ℝ) : Prop := rightBorderArg Λ R₂ ω ∈ Set.Icc (-1 : ℝ) 1

@[simp] theorem inRightBorderDomain_iff (Λ R₂ ω : ℝ) :
    InRightBorderDomain Λ R₂ ω ↔ rightBorderArg Λ R₂ ω ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Unapplied definitional equality for `InRightBorderDomain`. -/
theorem inRightBorderDomain_def :
    InRightBorderDomain = fun Λ R₂ ω ↦ rightBorderArg Λ R₂ ω ∈ Set.Icc (-1 : ℝ) 1 := by rfl

/-- Domain symmetry under frequency reflection $\omega \mapsto -\omega$. -/
theorem inLeftBorderDomain_iff_inRightBorderDomain_neg (Λ R₂ ω : ℝ) :
    InLeftBorderDomain Λ R₂ ω ↔ InRightBorderDomain Λ R₂ (-ω) := by
  simp only [inLeftBorderDomain_iff, inRightBorderDomain_iff,
    leftBorderArg_eq_neg_rightBorderArg_neg, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Frequency-interval characterization of `InLeftBorderDomain` for $\Lambda > 0$. -/
theorem inLeftBorderDomain_iff_mem_Icc {Λ : ℝ} (hΛ : 0 < Λ) (R₂ ω : ℝ) :
    InLeftBorderDomain Λ R₂ ω ↔
      ω ∈ Set.Icc (Λ * R₂ ^ 2 / 2 - Λ / 2) (Λ * R₂ ^ 2 / 2 + Λ / 2) := by
  rw [inLeftBorderDomain_iff, leftBorderArg_eq_sub hΛ.ne', Set.mem_Icc, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩
  · have ha := (le_div_iff₀ hΛ).1 (by linarith : R₂ ^ 2 - 1 ≤ 2 * ω / Λ)
    have hb := (div_le_iff₀ hΛ).1 (by linarith : 2 * ω / Λ ≤ R₂ ^ 2 + 1)
    exact ⟨by linarith, by linarith⟩
  · have ha := (le_div_iff₀ hΛ).2 (by linarith : (R₂ ^ 2 - 1) * Λ ≤ 2 * ω)
    have hb := (div_le_iff₀ hΛ).2 (by linarith : 2 * ω ≤ (R₂ ^ 2 + 1) * Λ)
    exact ⟨by linarith, by linarith⟩

/-- Frequency-interval characterization of `InRightBorderDomain` for $\Lambda > 0$. -/
theorem inRightBorderDomain_iff_mem_Icc {Λ : ℝ} (hΛ : 0 < Λ) (R₂ ω : ℝ) :
    InRightBorderDomain Λ R₂ ω ↔
      ω ∈ Set.Icc (-(Λ * R₂ ^ 2 / 2) - Λ / 2) (-(Λ * R₂ ^ 2 / 2) + Λ / 2) := by
  rw [← neg_neg ω, ← inLeftBorderDomain_iff_inRightBorderDomain_neg,
    inLeftBorderDomain_iff_mem_Icc hΛ, Set.mem_Icc, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Left stability-loss threshold angle
$\beta_{\mathrm{left}}(\Lambda, R_2, \omega) =
  2\pi - \arccos\bigl[\frac{2}{\Lambda}(\omega - \frac{\Lambda R_2^2}{2})\bigr]$. -/
noncomputable def leftStabilityBorder (Λ R₂ ω : ℝ) : ℝ :=
  2 * Real.pi - Real.arccos ((2 / Λ) * (ω - Λ * R₂ ^ 2 / 2))

@[simp] theorem leftStabilityBorder_apply (Λ R₂ ω : ℝ) :
    leftStabilityBorder Λ R₂ ω =
      2 * Real.pi - Real.arccos ((2 / Λ) * (ω - Λ * R₂ ^ 2 / 2)) := by rfl

/-- Unapplied definitional equality for `leftStabilityBorder`. -/
theorem leftStabilityBorder_def :
    leftStabilityBorder =
      fun Λ R₂ ω ↦ 2 * Real.pi - Real.arccos ((2 / Λ) * (ω - Λ * R₂ ^ 2 / 2)) := by rfl

/-- Expresses `leftStabilityBorder` in terms of `leftBorderArg`. -/
theorem leftStabilityBorder_eq_two_pi_sub_arccos (Λ R₂ ω : ℝ) :
    leftStabilityBorder Λ R₂ ω = 2 * Real.pi - Real.arccos (leftBorderArg Λ R₂ ω) := by
  rw [leftStabilityBorder_apply, leftBorderArg_apply]

/-- Right stability-loss threshold angle
$\beta_{\mathrm{right}}(\Lambda, R_2, \omega) =
  2\pi - \arccos\bigl[\frac{2}{\Lambda}(\omega + \frac{\Lambda R_2^2}{2})\bigr]$. -/
noncomputable def rightStabilityBorder (Λ R₂ ω : ℝ) : ℝ :=
  2 * Real.pi - Real.arccos ((2 / Λ) * (ω + Λ * R₂ ^ 2 / 2))

@[simp] theorem rightStabilityBorder_apply (Λ R₂ ω : ℝ) :
    rightStabilityBorder Λ R₂ ω =
      2 * Real.pi - Real.arccos ((2 / Λ) * (ω + Λ * R₂ ^ 2 / 2)) := by rfl

/-- Unapplied definitional equality for `rightStabilityBorder`. -/
theorem rightStabilityBorder_def :
    rightStabilityBorder =
      fun Λ R₂ ω ↦ 2 * Real.pi - Real.arccos ((2 / Λ) * (ω + Λ * R₂ ^ 2 / 2)) := by rfl

/-- Expresses `rightStabilityBorder` in terms of `rightBorderArg`. -/
theorem rightStabilityBorder_eq_two_pi_sub_arccos (Λ R₂ ω : ℝ) :
    rightStabilityBorder Λ R₂ ω = 2 * Real.pi - Real.arccos (rightBorderArg Λ R₂ ω) := by
  rw [rightStabilityBorder_apply, rightBorderArg_apply]

/-- Every value of `leftStabilityBorder` lies in $[\pi, 2\pi]$. -/
theorem leftStabilityBorder_mem_Icc (Λ R₂ ω : ℝ) :
    leftStabilityBorder Λ R₂ ω ∈ Set.Icc Real.pi (2 * Real.pi) := by
  rw [leftStabilityBorder_apply, Set.mem_Icc]
  exact ⟨by linarith [Real.arccos_le_pi ((2 / Λ) * (ω - Λ * R₂ ^ 2 / 2))],
    by linarith [Real.arccos_nonneg ((2 / Λ) * (ω - Λ * R₂ ^ 2 / 2))]⟩

/-- Every value of `rightStabilityBorder` lies in $[\pi, 2\pi]$. -/
theorem rightStabilityBorder_mem_Icc (Λ R₂ ω : ℝ) :
    rightStabilityBorder Λ R₂ ω ∈ Set.Icc Real.pi (2 * Real.pi) := by
  rw [rightStabilityBorder_apply, Set.mem_Icc]
  exact ⟨by linarith [Real.arccos_le_pi ((2 / Λ) * (ω + Λ * R₂ ^ 2 / 2))],
    by linarith [Real.arccos_nonneg ((2 / Λ) * (ω + Λ * R₂ ^ 2 / 2))]⟩

end BorderDefinitions

/-! ### Inverse cosine on $[\pi, 2\pi]$ and saddle-node bifurcation borders -/

section SaddleNodeCharacterization

private lemma cos_two_pi_sub (x : ℝ) : Real.cos (2 * Real.pi - x) = Real.cos x := by
  rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring

private lemma two_pi_sub_arccos_mem_Icc (x : ℝ) :
    2 * Real.pi - Real.arccos x ∈ Set.Icc Real.pi (2 * Real.pi) :=
  ⟨by linarith [Real.arccos_le_pi x], by linarith [Real.arccos_nonneg x]⟩

private lemma cos_two_pi_sub_arccos {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Real.cos (2 * Real.pi - Real.arccos x) = x := by
  rw [cos_two_pi_sub, Real.cos_arccos hx.1 hx.2]

/-- Inverse cosine of $\cos \beta$ on the upper branch $\beta \in [\pi, 2\pi]$. -/
theorem arccos_cos_of_mem_Icc {β : ℝ} (hβ : β ∈ Set.Icc Real.pi (2 * Real.pi)) :
    Real.arccos (Real.cos β) = 2 * Real.pi - β := by
  rw [← cos_two_pi_sub β]; exact Real.arccos_cos (by linarith [hβ.2]) (by linarith [hβ.1])

/-- For $\beta \in [\pi, 2\pi]$, $\cos \beta = x$ iff $x \in [-1, 1]$ and
$\beta = 2\pi - \arccos x$. -/
theorem cos_eq_iff_of_mem_Icc {β x : ℝ} (hβ : β ∈ Set.Icc Real.pi (2 * Real.pi)) :
    Real.cos β = x ↔ x ∈ Set.Icc (-1 : ℝ) 1 ∧ β = 2 * Real.pi - Real.arccos x := by
  refine ⟨fun h ↦ ⟨h ▸ ⟨Real.neg_one_le_cos β, Real.cos_le_one β⟩, ?_⟩, ?_⟩
  · have harc : Real.arccos x = 2 * Real.pi - β := by rw [← h, arccos_cos_of_mem_Icc hβ]
    linarith
  · rintro ⟨hx, rfl⟩; exact cos_two_pi_sub_arccos hx

/-- $\cos$ is strictly increasing on $[\pi, 2\pi]$. -/
theorem strictMonoOn_cos_Icc_pi_two_pi :
    StrictMonoOn Real.cos (Set.Icc Real.pi (2 * Real.pi)) := by
  intro a ha b hb _
  rw [← cos_two_pi_sub a, ← cos_two_pi_sub b]
  exact Real.strictAntiOn_cos ⟨by linarith [hb.2], by linarith [hb.1]⟩
    ⟨by linarith [ha.2], by linarith [ha.1]⟩ (by linarith)

/-- The threshold map $x \mapsto 2\pi - \arccos x$ is strictly increasing on $[-1, 1]$. -/
theorem strictMonoOn_two_pi_sub_arccos :
    StrictMonoOn (fun x ↦ 2 * Real.pi - Real.arccos x) (Set.Icc (-1 : ℝ) 1) :=
  fun _ hx _ hy hxy ↦ by linarith [Real.arccos_lt_arccos hx.1 hxy hy.2]

/-- For $\beta \in [\pi, 2\pi]$ and $x \in [-1, 1]$, $2\pi - \arccos x < \beta$ iff
$x < \cos \beta$. -/
theorem two_pi_sub_arccos_lt_iff {β x : ℝ}
    (hβ : β ∈ Set.Icc Real.pi (2 * Real.pi)) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    2 * Real.pi - Real.arccos x < β ↔ x < Real.cos β := by
  simpa [cos_two_pi_sub_arccos hx] using
    (strictMonoOn_cos_Icc_pi_two_pi.lt_iff_lt (two_pi_sub_arccos_mem_Icc x) hβ).symm

/-- For $\beta \in [\pi, 2\pi]$ and $x \in [-1, 1]$, $\beta < 2\pi - \arccos x$ iff
$\cos \beta < x$. -/
theorem lt_two_pi_sub_arccos_iff {β x : ℝ}
    (hβ : β ∈ Set.Icc Real.pi (2 * Real.pi)) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    β < 2 * Real.pi - Real.arccos x ↔ Real.cos β < x := by
  simpa [cos_two_pi_sub_arccos hx] using
    (strictMonoOn_cos_Icc_pi_two_pi.lt_iff_lt hβ (two_pi_sub_arccos_mem_Icc x)).symm

private lemma triadicExcitationParam_sub_eq {Λ R₂ : ℝ} (hΛ : Λ ≠ 0) (hR₂ : R₂ ≠ 0)
    (β ω : ℝ) :
    triadicExcitationParam Λ R₂ β ω = (Real.cos β - 2 * ω / Λ) / R₂ ^ 2 := by
  rw [triadicExcitationParam_apply]; field_simp [hΛ, hR₂]; ring

/-- For nonzero $\Lambda, R_2$, $\Gamma = -1$ iff $\cos \beta = \mathrm{leftBorderArg}$. -/
theorem triadicExcitationParam_eq_neg_one_iff_cos {Λ R₂ : ℝ} (hΛ : Λ ≠ 0) (hR₂ : R₂ ≠ 0)
    (β ω : ℝ) :
    triadicExcitationParam Λ R₂ β ω = -1 ↔ Real.cos β = leftBorderArg Λ R₂ ω := by
  rw [triadicExcitationParam_sub_eq hΛ hR₂, leftBorderArg_eq_sub hΛ,
    div_eq_iff (pow_ne_zero 2 hR₂)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For nonzero $\Lambda, R_2$, $\Gamma = 1$ iff $\cos \beta = \mathrm{rightBorderArg}$. -/
theorem triadicExcitationParam_eq_one_iff_cos {Λ R₂ : ℝ} (hΛ : Λ ≠ 0) (hR₂ : R₂ ≠ 0)
    (β ω : ℝ) :
    triadicExcitationParam Λ R₂ β ω = 1 ↔ Real.cos β = rightBorderArg Λ R₂ ω := by
  rw [triadicExcitationParam_sub_eq hΛ hR₂, rightBorderArg_eq_add hΛ,
    div_eq_iff (pow_ne_zero 2 hR₂)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact left saddle-node border characterization on $\beta \in [\pi, 2\pi]$:
$\Gamma = -1$ iff `InLeftBorderDomain Λ R₂ ω` and $\beta = \beta_{\mathrm{left}}$. -/
theorem triadicExcitationParam_eq_neg_one_iff_leftStabilityBorder {Λ R₂ β ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hβ : β ∈ Set.Icc Real.pi (2 * Real.pi)) :
    triadicExcitationParam Λ R₂ β ω = -1 ↔
      InLeftBorderDomain Λ R₂ ω ∧ β = leftStabilityBorder Λ R₂ ω := by
  rw [triadicExcitationParam_eq_neg_one_iff_cos hΛ.ne' hR₂.ne', cos_eq_iff_of_mem_Icc hβ,
    inLeftBorderDomain_iff, leftStabilityBorder_eq_two_pi_sub_arccos]

/-- Exact right saddle-node border characterization on $\beta \in [\pi, 2\pi]$:
$\Gamma = 1$ iff `InRightBorderDomain Λ R₂ ω` and $\beta = \beta_{\mathrm{right}}$. -/
theorem triadicExcitationParam_eq_one_iff_rightStabilityBorder {Λ R₂ β ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hβ : β ∈ Set.Icc Real.pi (2 * Real.pi)) :
    triadicExcitationParam Λ R₂ β ω = 1 ↔
      InRightBorderDomain Λ R₂ ω ∧ β = rightStabilityBorder Λ R₂ ω := by
  rw [triadicExcitationParam_eq_one_iff_cos hΛ.ne' hR₂.ne', cos_eq_iff_of_mem_Icc hβ,
    inRightBorderDomain_iff, rightStabilityBorder_eq_two_pi_sub_arccos]

private lemma triadicExcitationParam_leftBorder_eq {Λ R₂ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hdom : InLeftBorderDomain Λ R₂ ω) :
    triadicExcitationParam Λ R₂ (leftStabilityBorder Λ R₂ ω) ω = -1 :=
  (triadicExcitationParam_eq_neg_one_iff_leftStabilityBorder hΛ hR₂
    (leftStabilityBorder_mem_Icc Λ R₂ ω)).2 ⟨hdom, rfl⟩

private lemma triadicExcitationParam_rightBorder_eq {Λ R₂ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hdom : InRightBorderDomain Λ R₂ ω) :
    triadicExcitationParam Λ R₂ (rightStabilityBorder Λ R₂ ω) ω = 1 :=
  (triadicExcitationParam_eq_one_iff_rightStabilityBorder hΛ hR₂
    (rightStabilityBorder_mem_Icc Λ R₂ ω)).2 ⟨hdom, rfl⟩

/-- At $\beta = \beta_{\mathrm{left}}$, the characteristic exponent of $\theta^{1*}$ vanishes. -/
theorem lyapunovExponentStable_leftStabilityBorder {Λ R₂ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hdom : InLeftBorderDomain Λ R₂ ω) :
    lyapunovExponentStable Λ R₂ (leftStabilityBorder Λ R₂ ω) ω = 0 := by
  have hΓ := triadicExcitationParam_leftBorder_eq hΛ hR₂ hdom
  exact (lyapunovExponentStable_eq_zero_iff hΛ hR₂ (by linarith) (by linarith)).2 (Or.inl hΓ)

/-- At $\beta = \beta_{\mathrm{left}}$, $\theta^{1*} = \theta^{2*} + \pi / 2$. -/
theorem stableStationaryPhase_leftStabilityBorder {Λ R₂ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hdom : InLeftBorderDomain Λ R₂ ω) :
    stableStationaryPhase Λ R₂ (leftStabilityBorder Λ R₂ ω) ω =
      unstableStationaryPhase Λ R₂ (leftStabilityBorder Λ R₂ ω) ω + Real.pi / 2 := by
  have hΓ := triadicExcitationParam_leftBorder_eq hΛ hR₂ hdom
  exact (stableStationaryPhase_eq_unstableStationaryPhase_add_pi_div_two_iff
    (by linarith) (by linarith)).2 hΓ

/-- At $\beta = \beta_{\mathrm{right}}$, the characteristic exponent of $\theta^{1*}$ vanishes. -/
theorem lyapunovExponentStable_rightStabilityBorder {Λ R₂ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hdom : InRightBorderDomain Λ R₂ ω) :
    lyapunovExponentStable Λ R₂ (rightStabilityBorder Λ R₂ ω) ω = 0 := by
  have hΓ := triadicExcitationParam_rightBorder_eq hΛ hR₂ hdom
  exact (lyapunovExponentStable_eq_zero_iff hΛ hR₂ (by linarith) (by linarith)).2 (Or.inr hΓ)

/-- At $\beta = \beta_{\mathrm{right}}$, the stable and unstable branches coalesce in
$\mathbb{R}$. -/
theorem stableStationaryPhase_rightStabilityBorder {Λ R₂ ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hdom : InRightBorderDomain Λ R₂ ω) :
    stableStationaryPhase Λ R₂ (rightStabilityBorder Λ R₂ ω) ω =
      unstableStationaryPhase Λ R₂ (rightStabilityBorder Λ R₂ ω) ω := by
  have hΓ := triadicExcitationParam_rightBorder_eq hΛ hR₂ hdom
  exact (stableStationaryPhase_eq_unstableStationaryPhase_iff (by linarith) (by linarith)).2 hΓ

/-- Benchmark domain check: `(4, 1, 1)` satisfies `InLeftBorderDomain`. -/
theorem inLeftBorderDomain_benchmark : InLeftBorderDomain 4 1 1 := by
  rw [inLeftBorderDomain_iff, leftBorderArg_apply, Set.mem_Icc]; norm_num

/-- Closed-form benchmark threshold: `leftStabilityBorder 4 1 1 = 4 * Real.pi / 3`. -/
theorem leftStabilityBorder_benchmark : leftStabilityBorder 4 1 1 = 4 * Real.pi / 3 := by
  rw [leftStabilityBorder_apply]
  have harg : (2 / (4 : ℝ)) * (1 - 4 * 1 ^ 2 / 2) = -(1 / 2 : ℝ) := by norm_num
  have harc : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
    rw [Real.arccos_neg, ← Real.cos_pi_div_three,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    ring
  rw [harg, harc]; ring

/-- Benchmark excitation check: at `(4, 1, 1)` and $\beta = \beta_{\mathrm{left}}$,
$\Gamma = -1$. -/
theorem triadicExcitationParam_leftBorder_benchmark :
    triadicExcitationParam 4 1 (leftStabilityBorder 4 1 1) 1 = -1 :=
  triadicExcitationParam_leftBorder_eq (by norm_num) (by norm_num) inLeftBorderDomain_benchmark

/-- Double-root discrepancy at `(4, 1, 1)`: $\theta^{1*} - \theta^{2*} = \pi / 2$ at
$\beta = \beta_{\mathrm{left}}(4, 1, 1)$. -/
theorem stableStationaryPhase_sub_unstable_leftBorder_benchmark :
    stableStationaryPhase 4 1 (leftStabilityBorder 4 1 1) 1 -
      unstableStationaryPhase 4 1 (leftStabilityBorder 4 1 1) 1 = Real.pi / 2 := by
  linarith [stableStationaryPhase_leftStabilityBorder (by norm_num) (by norm_num)
    inLeftBorderDomain_benchmark]

/-- At $\beta = \beta_{\mathrm{left}}(4, 1, 1)$, $\theta^{1*}$ and $\theta^{2*}$ are unequal
in $\mathbb{R}$. -/
theorem stableStationaryPhase_ne_unstable_leftBorder_benchmark :
    stableStationaryPhase 4 1 (leftStabilityBorder 4 1 1) 1 ≠
      unstableStationaryPhase 4 1 (leftStabilityBorder 4 1 1) 1 := by
  intro h; have hsub := stableStationaryPhase_sub_unstable_leftBorder_benchmark
  rw [h, sub_self] at hsub; linarith [Real.pi_pos]

/-- At $(\Lambda, R_2) = (4, 0.987)$, $\omega = -1$ lies outside `InLeftBorderDomain`. -/
theorem not_inLeftBorderDomain_fig6_neg_one : ¬ InLeftBorderDomain 4 (987 / 1000) (-1) := by
  rw [inLeftBorderDomain_iff, leftBorderArg_apply, Set.mem_Icc]; norm_num

/-- At $(\Lambda, R_2) = (4, 0.987)$, $\omega = 1$ lies outside `InRightBorderDomain`. -/
theorem not_inRightBorderDomain_fig6_one : ¬ InRightBorderDomain 4 (987 / 1000) 1 := by
  rw [inRightBorderDomain_iff, rightBorderArg_apply, Set.mem_Icc]; norm_num

/-- At $(\Lambda, R_2) = (4, 0.987)$, $\omega = 1$ satisfies `InLeftBorderDomain`. -/
theorem inLeftBorderDomain_fig6_one : InLeftBorderDomain 4 (987 / 1000) 1 := by
  rw [inLeftBorderDomain_iff, leftBorderArg_apply, Set.mem_Icc]; norm_num

/-- At $(\Lambda, R_2) = (4, 0.987)$, $\omega = -1$ satisfies `InRightBorderDomain`. -/
theorem inRightBorderDomain_fig6_neg_one : InRightBorderDomain 4 (987 / 1000) (-1) := by
  rw [inRightBorderDomain_iff, rightBorderArg_apply, Set.mem_Icc]; norm_num

end SaddleNodeCharacterization

/-! ### Single-oscillator locking and network synchronization interval -/

section SynchronizationInterval

/-- For $\Lambda > 0$ and $R_2 > 0$, $-1 < \Gamma$ iff `leftBorderArg Λ R₂ ω < cos β`. -/
theorem neg_one_lt_triadicExcitationParam_iff_cos {Λ R₂ : ℝ} (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (β ω : ℝ) :
    -1 < triadicExcitationParam Λ R₂ β ω ↔ leftBorderArg Λ R₂ ω < Real.cos β := by
  rw [triadicExcitationParam_sub_eq hΛ.ne' hR₂.ne', leftBorderArg_eq_sub hΛ.ne',
    lt_div_iff₀ (sq_pos_of_pos hR₂)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\Lambda > 0$ and $R_2 > 0$, $\Gamma < 1$ iff `cos β < rightBorderArg Λ R₂ ω`. -/
theorem triadicExcitationParam_lt_one_iff_cos {Λ R₂ : ℝ} (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (β ω : ℝ) :
    triadicExcitationParam Λ R₂ β ω < 1 ↔ Real.cos β < rightBorderArg Λ R₂ ω := by
  rw [triadicExcitationParam_sub_eq hΛ.ne' hR₂.ne', rightBorderArg_eq_add hΛ.ne',
    div_lt_iff₀ (sq_pos_of_pos hR₂)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Single-oscillator synchronization condition: $|\Gamma(\Lambda, R_2, \beta, \omega)| < 1$ iff
`leftBorderArg Λ R₂ ω < cos β ∧ cos β < rightBorderArg Λ R₂ ω`. -/
theorem abs_triadicExcitationParam_lt_one_iff_cos {Λ R₂ : ℝ} (hΛ : 0 < Λ) (hR₂ : 0 < R₂)
    (β ω : ℝ) :
    |triadicExcitationParam Λ R₂ β ω| < 1 ↔
      leftBorderArg Λ R₂ ω < Real.cos β ∧ Real.cos β < rightBorderArg Λ R₂ ω := by
  rw [abs_lt, neg_one_lt_triadicExcitationParam_iff_cos hΛ hR₂,
    triadicExcitationParam_lt_one_iff_cos hΛ hR₂]

/-- On $\beta \in [\pi, 2\pi]$, a single oscillator in both border domains satisfies
$|\Gamma| < 1$ iff $\beta \in (\beta_{\mathrm{left}}, \beta_{\mathrm{right}})$. -/
theorem abs_triadicExcitationParam_lt_one_iff {Λ R₂ β ω : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hL : InLeftBorderDomain Λ R₂ ω)
    (hR : InRightBorderDomain Λ R₂ ω) (hβ : β ∈ Set.Icc Real.pi (2 * Real.pi)) :
    |triadicExcitationParam Λ R₂ β ω| < 1 ↔
      β ∈ Set.Ioo (leftStabilityBorder Λ R₂ ω) (rightStabilityBorder Λ R₂ ω) := by
  rw [abs_triadicExcitationParam_lt_one_iff_cos hΛ hR₂, Set.mem_Ioo,
    leftStabilityBorder_eq_two_pi_sub_arccos, rightStabilityBorder_eq_two_pi_sub_arccos,
    two_pi_sub_arccos_lt_iff hβ hL, lt_two_pi_sub_arccos_iff hβ hR]

/-- Uniform-ensemble network synchronization interval theorem on $\omega \in [-\Delta, \Delta]$
for $\beta \in (\pi, 2\pi)$. -/
theorem forall_mem_Icc_abs_excitation_lt_one_iff {Λ R₂ Δ β : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hΔ : 0 < Δ)
    (hL : InLeftBorderDomain Λ R₂ Δ) (hR : InRightBorderDomain Λ R₂ (-Δ))
    (hβ : β ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    (∀ ω ∈ Set.Icc (-Δ) Δ, |triadicExcitationParam Λ R₂ β ω| < 1) ↔
      β ∈ Set.Ioo (leftStabilityBorder Λ R₂ Δ) (rightStabilityBorder Λ R₂ (-Δ)) := by
  have hβIcc : β ∈ Set.Icc Real.pi (2 * Real.pi) := ⟨hβ.1.le, hβ.2.le⟩
  rw [Set.mem_Ioo, leftStabilityBorder_eq_two_pi_sub_arccos,
    rightStabilityBorder_eq_two_pi_sub_arccos, two_pi_sub_arccos_lt_iff hβIcc hL,
    lt_two_pi_sub_arccos_iff hβIcc hR]
  refine ⟨fun hall ↦ ⟨((abs_triadicExcitationParam_lt_one_iff_cos hΛ hR₂ β Δ).1
      (hall Δ ⟨by linarith, le_rfl⟩)).1,
    ((abs_triadicExcitationParam_lt_one_iff_cos hΛ hR₂ β (-Δ)).1
      (hall (-Δ) ⟨le_rfl, by linarith⟩)).2⟩, ?_⟩
  rintro ⟨hleft, hright⟩ ω hω
  rw [abs_triadicExcitationParam_lt_one_iff_cos hΛ hR₂]
  have h1 : 2 * ω / Λ ≤ 2 * Δ / Λ := div_le_div_of_nonneg_right (by linarith [hω.2]) hΛ.le
  have h2 : 2 * (-Δ) / Λ ≤ 2 * ω / Λ := div_le_div_of_nonneg_right (by linarith [hω.1]) hΛ.le
  rw [leftBorderArg_eq_sub hΛ.ne'] at hleft ⊢; rw [rightBorderArg_eq_add hΛ.ne'] at hright ⊢
  exact ⟨by linarith, by linarith⟩

/-- Reflection symmetry around Hebbian plasticity $\beta = 3\pi / 2$:
$\beta_{\mathrm{left}}(\Lambda, R_2, \Delta) + \beta_{\mathrm{right}}(\Lambda, R_2, -\Delta)
= 3\pi$. -/
theorem leftStabilityBorder_add_rightStabilityBorder_neg (Λ R₂ Δ : ℝ) :
    leftStabilityBorder Λ R₂ Δ + rightStabilityBorder Λ R₂ (-Δ) = 3 * Real.pi := by
  rw [leftStabilityBorder_eq_two_pi_sub_arccos, rightStabilityBorder_eq_two_pi_sub_arccos,
    leftBorderArg_eq_neg_rightBorderArg_neg, Real.arccos_neg]; ring

/-- Midpoint of the network synchronization interval equals $3\pi / 2$. -/
theorem leftStabilityBorder_add_rightStabilityBorder_neg_div_two (Λ R₂ Δ : ℝ) :
    (leftStabilityBorder Λ R₂ Δ + rightStabilityBorder Λ R₂ (-Δ)) / 2 = 3 * Real.pi / 2 := by
  rw [leftStabilityBorder_add_rightStabilityBorder_neg]

/-- Critical coupling threshold: the synchronization interval is nonempty iff
$2\Delta < \Lambda R_2^2$. -/
theorem leftStabilityBorder_lt_rightStabilityBorder_iff {Λ : ℝ} (hΛ : 0 < Λ) (R₂ Δ : ℝ) :
    leftStabilityBorder Λ R₂ Δ < rightStabilityBorder Λ R₂ (-Δ) ↔ 2 * Δ < Λ * R₂ ^ 2 := by
  have hsum := leftStabilityBorder_add_rightStabilityBorder_neg Λ R₂ Δ
  rw [leftStabilityBorder_eq_two_pi_sub_arccos] at hsum ⊢
  have h1 : 2 * Real.pi - Real.arccos (leftBorderArg Λ R₂ Δ) <
        rightStabilityBorder Λ R₂ (-Δ) ↔ Real.pi / 2 < Real.arccos (leftBorderArg Λ R₂ Δ) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : Real.pi / 2 < Real.arccos (leftBorderArg Λ R₂ Δ) ↔ leftBorderArg Λ R₂ Δ < 0 := by
    rw [← not_le, ← not_le, Real.arccos_le_pi_div_two]
  have h3 : leftBorderArg Λ R₂ Δ < 0 ↔ 2 * Δ < Λ * R₂ ^ 2 := by
    rw [leftBorderArg_eq_sub hΛ.ne', sub_lt_zero, div_lt_iff₀ hΛ]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact h1.trans (h2.trans h3)

/-- The Hebbian angle $3\pi / 2$ lies inside the network synchronization interval iff
$2\Delta < \Lambda R_2^2$. -/
theorem three_pi_div_two_mem_syncInterval_iff {Λ : ℝ} (hΛ : 0 < Λ) (R₂ Δ : ℝ) :
    3 * Real.pi / 2 ∈ Set.Ioo (leftStabilityBorder Λ R₂ Δ) (rightStabilityBorder Λ R₂ (-Δ)) ↔
      2 * Δ < Λ * R₂ ^ 2 := by
  have hsum := leftStabilityBorder_add_rightStabilityBorder_neg Λ R₂ Δ
  rw [Set.mem_Ioo, ← leftStabilityBorder_lt_rightStabilityBorder_iff hΛ R₂ Δ]
  exact ⟨fun h ↦ by linarith [h.1, h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- For $0 \le R_2 \le 1$, exceeding $2\Delta < \Lambda R_2^2$ ($\Lambda, \Delta > 0$) implies
`InLeftBorderDomain Λ R₂ Δ`. -/
theorem inLeftBorderDomain_of_two_mul_lt {Λ R₂ Δ : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ)
    (hR₂0 : 0 ≤ R₂) (hR₂1 : R₂ ≤ 1) (hcrit : 2 * Δ < Λ * R₂ ^ 2) :
    InLeftBorderDomain Λ R₂ Δ := by
  rw [inLeftBorderDomain_iff, leftBorderArg_eq_sub hΛ.ne', Set.mem_Icc]
  have hsq1 : R₂ ^ 2 ≤ 1 := by nlinarith
  have hlt0 : 2 * Δ / Λ - R₂ ^ 2 < 0 := by rw [sub_lt_zero, div_lt_iff₀ hΛ]; linarith
  exact ⟨by linarith [(by positivity : 0 < 2 * Δ / Λ)], by linarith⟩

/-- Benchmark verification of $\Lambda_c = 2\Delta / R_2^2$ at $\Delta = 1$, $R_2 = 0.987$. -/
theorem fig3_critical_coupling_threshold :
    (2 : ℝ) * (987 / 1000) ^ 2 < 2 * 1 ∧ 2 * (1 : ℝ) < (21 / 10) * (987 / 1000) ^ 2 := by
  norm_num

/-- Increasing coupling strength $\Lambda_1 < \Lambda_2$ strictly lowers
$\beta_{\mathrm{left}}(\Lambda, R_2, \Delta)$. -/
theorem leftStabilityBorder_lt_of_lt_coupling {Λ₁ Λ₂ R₂ Δ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ < Λ₂) (hΔ : 0 < Δ)
    (h1 : InLeftBorderDomain Λ₁ R₂ Δ) (h2 : InLeftBorderDomain Λ₂ R₂ Δ) :
    leftStabilityBorder Λ₂ R₂ Δ < leftStabilityBorder Λ₁ R₂ Δ := by
  have hΛ₂ : 0 < Λ₂ := lt_trans hΛ₁ hΛ
  have hdiv : 2 * Δ / Λ₂ < 2 * Δ / Λ₁ := div_lt_div_of_pos_left (by linarith) hΛ₁ hΛ
  rw [leftStabilityBorder_eq_two_pi_sub_arccos, leftStabilityBorder_eq_two_pi_sub_arccos]
  refine strictMonoOn_two_pi_sub_arccos h2 h1 ?_
  rw [leftBorderArg_eq_sub hΛ₂.ne', leftBorderArg_eq_sub hΛ₁.ne']; linarith

/-- Increasing coupling strength $\Lambda_1 < \Lambda_2$ strictly raises
$\beta_{\mathrm{right}}(\Lambda, R_2, -\Delta)$. -/
theorem rightStabilityBorder_lt_of_lt_coupling {Λ₁ Λ₂ R₂ Δ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ < Λ₂) (hΔ : 0 < Δ)
    (h1 : InRightBorderDomain Λ₁ R₂ (-Δ)) (h2 : InRightBorderDomain Λ₂ R₂ (-Δ)) :
    rightStabilityBorder Λ₁ R₂ (-Δ) < rightStabilityBorder Λ₂ R₂ (-Δ) := by
  have hL := leftStabilityBorder_lt_of_lt_coupling hΛ₁ hΛ hΔ
    ((inLeftBorderDomain_iff_inRightBorderDomain_neg Λ₁ R₂ Δ).2 h1)
    ((inLeftBorderDomain_iff_inRightBorderDomain_neg Λ₂ R₂ Δ).2 h2)
  linarith [leftStabilityBorder_add_rightStabilityBorder_neg Λ₁ R₂ Δ,
    leftStabilityBorder_add_rightStabilityBorder_neg Λ₂ R₂ Δ]

/-- Above $2\Delta < \Lambda_1 R_2^2$ ($0 < R_2 \le 1$), increasing $\Lambda_1 < \Lambda_2$
strictly widens the network synchronization interval. -/
theorem syncInterval_ssubset_of_lt_coupling {Λ₁ Λ₂ R₂ Δ : ℝ}
    (hΛ₁ : 0 < Λ₁) (hΛ : Λ₁ < Λ₂) (hΔ : 0 < Δ) (hR₂ : 0 < R₂) (hR₂1 : R₂ ≤ 1)
    (hcrit : 2 * Δ < Λ₁ * R₂ ^ 2) :
    Set.Ioo (leftStabilityBorder Λ₁ R₂ Δ) (rightStabilityBorder Λ₁ R₂ (-Δ)) ⊂
      Set.Ioo (leftStabilityBorder Λ₂ R₂ Δ) (rightStabilityBorder Λ₂ R₂ (-Δ)) ∧
    rightStabilityBorder Λ₁ R₂ (-Δ) - leftStabilityBorder Λ₁ R₂ Δ <
      rightStabilityBorder Λ₂ R₂ (-Δ) - leftStabilityBorder Λ₂ R₂ Δ := by
  have h1L := inLeftBorderDomain_of_two_mul_lt hΛ₁ hΔ hR₂.le hR₂1 hcrit
  have h2L := inLeftBorderDomain_of_two_mul_lt (lt_trans hΛ₁ hΛ) hΔ hR₂.le hR₂1
    (by nlinarith [sq_nonneg R₂])
  have hL := leftStabilityBorder_lt_of_lt_coupling hΛ₁ hΛ hΔ h1L h2L
  have hR := rightStabilityBorder_lt_of_lt_coupling hΛ₁ hΛ hΔ
    ((inLeftBorderDomain_iff_inRightBorderDomain_neg Λ₁ R₂ Δ).1 h1L)
    ((inLeftBorderDomain_iff_inRightBorderDomain_neg Λ₂ R₂ Δ).1 h2L)
  have hne := (leftStabilityBorder_lt_rightStabilityBorder_iff hΛ₁ R₂ Δ).2 hcrit
  refine ⟨⟨fun β hβ ↦ ⟨lt_trans hL hβ.1, lt_trans hβ.2 hR⟩, fun hsub ↦ ?_⟩, by linarith⟩
  have hmem : (leftStabilityBorder Λ₂ R₂ Δ + leftStabilityBorder Λ₁ R₂ Δ) / 2 ∈
      Set.Ioo (leftStabilityBorder Λ₂ R₂ Δ) (rightStabilityBorder Λ₂ R₂ (-Δ)) :=
    ⟨by linarith, by linarith⟩
  linarith [(hsub hmem).1]

end SynchronizationInterval

/-! ### Frequency ordering and $R_2$-cascade desynchronization -/

section CascadeMonotonicity

/-- `leftStabilityBorder` is strictly increasing in $\omega$ on `InLeftBorderDomain`:
higher-frequency oscillators lie closer to the left synchronization boundary. -/
theorem leftStabilityBorder_lt_of_lt_freq {Λ R₂ ω₁ ω₂ : ℝ} (hΛ : 0 < Λ) (hω : ω₁ < ω₂)
    (h1 : InLeftBorderDomain Λ R₂ ω₁) (h2 : InLeftBorderDomain Λ R₂ ω₂) :
    leftStabilityBorder Λ R₂ ω₁ < leftStabilityBorder Λ R₂ ω₂ := by
  rw [leftStabilityBorder_eq_two_pi_sub_arccos, leftStabilityBorder_eq_two_pi_sub_arccos]
  refine strictMonoOn_two_pi_sub_arccos h1 h2 ?_
  rw [leftBorderArg_apply, leftBorderArg_apply]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- `rightStabilityBorder` is strictly increasing in $\omega$ on `InRightBorderDomain`:
lower-frequency oscillators lie closer to the right synchronization boundary. -/
theorem rightStabilityBorder_lt_of_lt_freq {Λ R₂ ω₁ ω₂ : ℝ} (hΛ : 0 < Λ) (hω : ω₁ < ω₂)
    (h1 : InRightBorderDomain Λ R₂ ω₁) (h2 : InRightBorderDomain Λ R₂ ω₂) :
    rightStabilityBorder Λ R₂ ω₁ < rightStabilityBorder Λ R₂ ω₂ := by
  rw [rightStabilityBorder_eq_two_pi_sub_arccos, rightStabilityBorder_eq_two_pi_sub_arccos]
  refine strictMonoOn_two_pi_sub_arccos h1 h2 ?_
  rw [rightBorderArg_apply, rightBorderArg_apply]
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

/-- On $[-\Delta, \Delta]$, $\omega = +\Delta$ maximizes `leftStabilityBorder`. -/
theorem leftStabilityBorder_le_of_mem_Icc {Λ R₂ Δ ω : ℝ} (hΛ : 0 < Λ)
    (hω : ω ∈ Set.Icc (-Δ) Δ) (hdomω : InLeftBorderDomain Λ R₂ ω)
    (hdomΔ : InLeftBorderDomain Λ R₂ Δ) :
    leftStabilityBorder Λ R₂ ω ≤ leftStabilityBorder Λ R₂ Δ := by
  rcases eq_or_lt_of_le hω.2 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (leftStabilityBorder_lt_of_lt_freq hΛ hlt hdomω hdomΔ)

/-- On $[-\Delta, \Delta]$, $\omega = -\Delta$ minimizes `rightStabilityBorder`. -/
theorem rightStabilityBorder_le_of_mem_Icc {Λ R₂ Δ ω : ℝ} (hΛ : 0 < Λ)
    (hω : ω ∈ Set.Icc (-Δ) Δ) (hdomΔ : InRightBorderDomain Λ R₂ (-Δ))
    (hdomω : InRightBorderDomain Λ R₂ ω) :
    rightStabilityBorder Λ R₂ (-Δ) ≤ rightStabilityBorder Λ R₂ ω := by
  rcases eq_or_lt_of_le hω.1 with heq | hlt
  · rw [← heq]
  · exact le_of_lt (rightStabilityBorder_lt_of_lt_freq hΛ hlt hdomΔ hdomω)

/-- $R_2$-cascade shift (left border): decreasing $0 < R_2' < R_2$ strictly increases
`leftStabilityBorder Λ R₂ ω` on `InLeftBorderDomain`. -/
theorem leftStabilityBorder_lt_of_lt_orderParam {Λ R₂ R₂' ω : ℝ} (hΛ : 0 < Λ)
    (hR₂' : 0 < R₂') (hR₂ : R₂' < R₂)
    (h1 : InLeftBorderDomain Λ R₂ ω) (h2 : InLeftBorderDomain Λ R₂' ω) :
    leftStabilityBorder Λ R₂ ω < leftStabilityBorder Λ R₂' ω := by
  have hsq : R₂' ^ 2 < R₂ ^ 2 := by nlinarith
  rw [leftStabilityBorder_eq_two_pi_sub_arccos, leftStabilityBorder_eq_two_pi_sub_arccos]
  refine strictMonoOn_two_pi_sub_arccos h1 h2 ?_
  rw [leftBorderArg_eq_sub hΛ.ne', leftBorderArg_eq_sub hΛ.ne']; linarith

/-- $R_2$-cascade shift (right border): decreasing $0 < R_2' < R_2$ strictly decreases
`rightStabilityBorder Λ R₂ ω` on `InRightBorderDomain`. -/
theorem rightStabilityBorder_lt_of_lt_orderParam {Λ R₂ R₂' ω : ℝ} (hΛ : 0 < Λ)
    (hR₂' : 0 < R₂') (hR₂ : R₂' < R₂)
    (h1 : InRightBorderDomain Λ R₂' ω) (h2 : InRightBorderDomain Λ R₂ ω) :
    rightStabilityBorder Λ R₂' ω < rightStabilityBorder Λ R₂ ω := by
  have hsq : R₂' ^ 2 < R₂ ^ 2 := by nlinarith
  rw [rightStabilityBorder_eq_two_pi_sub_arccos, rightStabilityBorder_eq_two_pi_sub_arccos]
  refine strictMonoOn_two_pi_sub_arccos h1 h2 ?_
  rw [rightBorderArg_eq_add hΛ.ne', rightBorderArg_eq_add hΛ.ne']; linarith

private lemma cos_lt_leftBorderArg_of_lt_border {Λ R₂ β ω : ℝ} (hΛ : 0 < Λ)
    (hdomlo : -Λ ≤ 2 * ω - Λ * R₂ ^ 2) (hβpi : Real.pi ≤ β)
    (hβlt : β < leftStabilityBorder Λ R₂ ω) :
    Real.cos β < leftBorderArg Λ R₂ ω := by
  have hβIcc : β ∈ Set.Icc Real.pi (2 * Real.pi) :=
    ⟨hβpi, le_of_lt (lt_of_lt_of_le hβlt (leftStabilityBorder_mem_Icc Λ R₂ ω).2)⟩
  by_cases hhi : leftBorderArg Λ R₂ ω ≤ 1
  · have hlo : -1 ≤ leftBorderArg Λ R₂ ω := by
      rw [leftBorderArg_eq_sub hΛ.ne']
      linarith [(le_div_iff₀ hΛ).2 (by linarith : (R₂ ^ 2 - 1) * Λ ≤ 2 * ω)]
    rw [leftStabilityBorder_eq_two_pi_sub_arccos] at hβlt
    exact (lt_two_pi_sub_arccos_iff hβIcc ⟨hlo, hhi⟩).1 hβlt
  · exact lt_of_le_of_lt (Real.cos_le_one β) (not_le.1 hhi)

/-- Deterministic cascade crossing: once $\Lambda (R_2')^2 < 2\omega_2 - \Lambda \cos \beta$ for
$\beta \in [\pi, 2\pi)$, oscillator $\omega_2$ crosses below `leftStabilityBorder Λ R₂' ω₂` and
has `triadicExcitationParam Λ R₂' β ω₂ < -1`. -/
theorem lt_leftStabilityBorder_and_excitation_lt_of_cascade {Λ R₂' β ω₂ : ℝ}
    (hΛ : 0 < Λ) (hR₂' : 0 < R₂') (hβ : β ∈ Set.Ico Real.pi (2 * Real.pi))
    (hdrop : Λ * R₂' ^ 2 < 2 * ω₂ - Λ * Real.cos β) :
    β < leftStabilityBorder Λ R₂' ω₂ ∧ triadicExcitationParam Λ R₂' β ω₂ < -1 := by
  have hcos : Real.cos β < leftBorderArg Λ R₂' ω₂ := by
    rw [leftBorderArg_eq_sub hΛ.ne', lt_sub_iff_add_lt, lt_div_iff₀ hΛ]; linarith
  have hΓ : triadicExcitationParam Λ R₂' β ω₂ < -1 := by
    rw [triadicExcitationParam_sub_eq hΛ.ne' hR₂'.ne', div_lt_iff₀ (sq_pos_of_pos hR₂')]
    rw [leftBorderArg_eq_sub hΛ.ne'] at hcos; linarith
  refine ⟨?_, hΓ⟩
  by_cases hhi : leftBorderArg Λ R₂' ω₂ ≤ 1
  · have hdom : leftBorderArg Λ R₂' ω₂ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_trans (Real.neg_one_le_cos β) hcos.le, hhi⟩
    rw [leftStabilityBorder_eq_two_pi_sub_arccos, lt_two_pi_sub_arccos_iff ⟨hβ.1, hβ.2.le⟩ hdom]
    exact hcos
  · rw [leftStabilityBorder_eq_two_pi_sub_arccos, Real.arccos_of_one_le (not_le.1 hhi).le,
      sub_zero]
    exact hβ.2

/-- Sequential desynchronization cascade: if $2\omega_1 - \Lambda R_2^2 \ge -\Lambda$,
$\beta \in [\pi, \beta_{\mathrm{left}}(\Lambda, R_2, \omega_1))$, and
$\cos \beta < 2\omega_2 / \Lambda$, then (1) $2\omega_2 + \Lambda > 0$, (2) $\omega_1$ has
already lost equilibrium ($\Gamma(\omega_1) < -1$), (3) any $R_2' > 0$ satisfying
$\Lambda (R_2')^2 < 2\omega_2 - \Lambda \cos \beta$ forces $\omega_2$ past its stability border
with $\Gamma(\omega_2) < -1$, and (4) such a smaller $0 < R_2' < R_2$ exists. -/
theorem exists_cascade_crossing_of_lt_freq {Λ R₂ β ω₁ ω₂ : ℝ}
    (hΛ : 0 < Λ) (hR₂ : 0 < R₂) (hdom₁ : -Λ ≤ 2 * ω₁ - Λ * R₂ ^ 2)
    (hβpi : Real.pi ≤ β) (hβlt : β < leftStabilityBorder Λ R₂ ω₁)
    (hcos : Real.cos β < 2 * ω₂ / Λ) :
    0 < 2 * ω₂ + Λ ∧ triadicExcitationParam Λ R₂ β ω₁ < -1 ∧
      (∀ R₂' : ℝ, 0 < R₂' → Λ * R₂' ^ 2 < 2 * ω₂ - Λ * Real.cos β →
        β < leftStabilityBorder Λ R₂' ω₂ ∧ triadicExcitationParam Λ R₂' β ω₂ < -1) ∧
      ∃ R₂' : ℝ, 0 < R₂' ∧ R₂' < R₂ ∧ Λ * R₂' ^ 2 < 2 * ω₂ - Λ * Real.cos β := by
  have h1 : -1 < 2 * ω₂ / Λ := lt_of_le_of_lt (Real.neg_one_le_cos β) hcos
  rw [lt_div_iff₀ hΛ] at h1
  have hβ2pi : β < 2 * Real.pi :=
    lt_of_lt_of_le hβlt (leftStabilityBorder_mem_Icc Λ R₂ ω₁).2
  have hcos₁ := cos_lt_leftBorderArg_of_lt_border hΛ hdom₁ hβpi hβlt
  have hΓ₁ : triadicExcitationParam Λ R₂ β ω₁ < -1 := by
    rw [triadicExcitationParam_sub_eq hΛ.ne' hR₂.ne', div_lt_iff₀ (sq_pos_of_pos hR₂)]
    rw [leftBorderArg_eq_sub hΛ.ne'] at hcos₁; linarith
  let q := (2 * ω₂ - Λ * Real.cos β) / Λ
  have hq : 0 < q := div_pos (by rw [lt_div_iff₀ hΛ] at hcos; linarith) hΛ
  let R₂' := min (R₂ / 2) (Real.sqrt q / 2)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsq : R₂' ^ 2 ≤ (Real.sqrt q / 2) ^ 2 := by
    have hpos' : 0 ≤ R₂' := le_min (by positivity) (by positivity)
    have hle : R₂' ≤ Real.sqrt q / 2 := min_le_right _ _
    nlinarith
  have hsq_q : (Real.sqrt q / 2) ^ 2 = q / 4 := by rw [div_pow, Real.sq_sqrt hq.le]; norm_num
  have hmul : Λ * R₂' ^ 2 < 2 * ω₂ - Λ * Real.cos β := by
    have h1' := mul_lt_mul_of_pos_left (by linarith : R₂' ^ 2 < q) hΛ
    have h2' : Λ * q = 2 * ω₂ - Λ * Real.cos β := by dsimp [q]; field_simp [hΛ.ne']
    linarith
  refine ⟨by linarith, hΓ₁, fun r hr hlt ↦
      lt_leftStabilityBorder_and_excitation_lt_of_cascade hΛ hr ⟨hβpi, hβ2pi⟩ hlt,
    R₂', lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith), hmul⟩

/-- Benchmark cascade witness at $\Lambda = 4$, $R_2 = 1$, $\beta = 4.15$, $\omega_1 = 1$,
$\omega_2 = 0.529$: $\beta \in (\pi, \beta_{\mathrm{left}}(4, 1, 1))$, and dropping $R_2$ to
$1/2$ forces $\omega_2$ past its stability border with $\Gamma < -1$. -/
theorem beta_415_benchmark_cascade :
    Real.pi < (415 / 100 : ℝ) ∧ (415 / 100 : ℝ) < leftStabilityBorder 4 1 1 ∧
      (415 / 100 : ℝ) < leftStabilityBorder 4 (1 / 2) (529 / 1000) ∧
      triadicExcitationParam 4 (1 / 2) (415 / 100) (529 / 1000) < -1 := by
  have hpi_lt : Real.pi < (415 / 100 : ℝ) := by linarith [Real.pi_lt_d4]
  have hlt_border : (415 / 100 : ℝ) < leftStabilityBorder 4 1 1 := by
    rw [leftStabilityBorder_benchmark]; linarith [Real.pi_gt_d4]
  have hcos_lt : Real.cos (415 / 100 : ℝ) < -(1 / 2 : ℝ) := by
    have hmem1 : (415 / 100 : ℝ) ∈ Set.Icc Real.pi (2 * Real.pi) :=
      ⟨le_of_lt hpi_lt, by linarith [Real.pi_gt_d4]⟩
    have hmem2 : 4 * Real.pi / 3 ∈ Set.Icc Real.pi (2 * Real.pi) :=
      leftStabilityBorder_benchmark ▸ leftStabilityBorder_mem_Icc 4 1 1
    have hcos_eq : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have harg : 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
      have harg2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, cos_two_pi_sub, harg2, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← hcos_eq]
    exact strictMonoOn_cos_Icc_pi_two_pi hmem1 hmem2 (by linarith [Real.pi_gt_d4])
  have hcasc := lt_leftStabilityBorder_and_excitation_lt_of_cascade (by norm_num) (by norm_num)
    ⟨le_of_lt hpi_lt, by linarith [Real.pi_gt_d4]⟩ (by linarith :
      (4 : ℝ) * (1 / 2) ^ 2 < 2 * (529 / 1000) - 4 * Real.cos (415 / 100))
  exact ⟨hpi_lt, hlt_border, hcasc.1, hcasc.2⟩

end CascadeMonotonicity

end Papers.arxiv_2311_06039
