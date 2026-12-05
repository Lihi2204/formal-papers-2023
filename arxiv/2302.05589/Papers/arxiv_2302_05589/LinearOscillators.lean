module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Dorodnitsyn, Roman V. Kozlov,
   Sergey V. Meleshko, "Lagrangian formalism and Noether-type theorems for second-order delay
   ODEs", arXiv:2302.05589 (arXiv:2302.05589v1), https://arxiv.org/abs/2302.05589v1, DOI:
   https://doi.org/10.1088/1751-8121/ace5f6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05589.NoetherTheorems

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Linear Delay Oscillators and Alternative Exact-Divergence First Integrals

Divergence symmetries, Elsgolts equations, difference and differential first integrals, algebraic
relations, harmonic/higher-mode solutions, and unconditional exact-divergence first integrals for
`arXiv:2302.05589v1` (Section 8, Subsections 1, 2, and 5), proved under standard Lean axioms.

## Main declarations
- **Modes & generators**: `cosVertGen`, `sinVertGen`, `oscSol`, `contDiff_oscSol`,
  `higherModeSol`, `contDiff_higherModeSol`.
- **Oscillator 1**: `linOsc1Lag`, `linOsc1DodeRhs`, `linOsc1IntCos`, `linOsc1IntSin`,
  `elsgoltsCurve_linOsc1Lag`, `linOsc1DodeRhs_genuine_and_symmetries`, `linOsc1_cos_noether`,
  `linOsc1_sin_noether`, `linOsc1_combined_algebraic_relation`,
  `oscSol_linOsc1_solution_and_repaired_constants`,
  `exists_oscSol_linOsc1_printed_relait_counterexample`, `higherModeSol_linOsc1_infinite_family`.
- **Alternative approach**: `linOsc1AltIntCos`, `linOsc1AltIntSin`, `linOsc1_alt_cos_noether`,
  `linOsc1_alt_sin_noether`, `linOsc1_alt_unconditional_first_integrals`.
- **Oscillator 2**: `linOsc2Lag`, `linOsc2DodeRhs`, `linOsc2IntCos`, `linOsc2IntSin`,
  `elsgoltsCurve_linOsc2Lag`, `linOsc2DodeRhs_genuine_and_symmetries`, `linOsc2_cos_noether`,
  `linOsc2_sin_noether`, `linOsc2_combined_algebraic_relation`,
  `oscSol_elsgolts_linOsc2_and_constants`.

## Source correspondence
`main.tex` (`arXiv:2302.05589v1`, Section 8.1, 8.2, 8.5):
`\label{Lag1}`,
`\label{relait}` (8.1); `\label{intel1}`,
`\label{const1}` (8.2); `\label{Lag2}`,
`\label{relait2}` (8.5).

## Formalization notes
- **Sign discrepancy in `\label{relait}` (line 1367)**: Substituting `u = α sin t + β cos t` into
  `\label{const}` (`u cos τ + u⁻ = A sin t + B cos t`) yields `B = 2 β cos τ - α sin τ`
  (`oscSol_linOsc1_solution_and_repaired_constants`), whereas line 1367 prints
  `2 β cos τ + α sin τ = B` (`α = 1, β = 0, τ = π/2, t = 0` gives `-1 ≠ +1`,
  `exists_oscSol_linOsc1_printed_relait_counterexample`; compare line 1612).
-/

public section

open Filter Manifold Set Topology
open scoped ContDiff

namespace Papers.arxiv_2302_05589

/-! ### 1. Harmonic Vertical Generators, Oscillating Solutions, and Linear Oscillator 1 -/

/-- Vertical point symmetry generator `cos t ∂_u`. -/
noncomputable def cosVertGen : PlanarVectorField := .vertical (fun t _ ↦ Real.cos t)
/-- Vertical point symmetry generator `sin t ∂_u`. -/
noncomputable def sinVertGen : PlanarVectorField := .vertical (fun t _ ↦ Real.sin t)
/-- Harmonic oscillating curve `u(t) = α sin t + β cos t`. -/
noncomputable def oscSol (α β t : ℝ) : ℝ := α * Real.sin t + β * Real.cos t
/-- Higher-frequency odd-harmonic mode `sin((2 k + 1) π t / (2 τ))`. -/
noncomputable def higherModeSol (τ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t / (2 * τ))
/-- First-order delay Lagrangian `L = u u⁻ - u̇ u̇⁻` for the first linear delay oscillator. -/
def linOsc1Lag (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ := q.2.2.1 * q.2.2.2.1 - q.2.2.2.2.1 * q.2.2.2.2.2
/-- Shifted second-order two-delay DODE right-hand side `-(u''^{--} + u + u^{--})`. -/
def linOsc1DodeRhs (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -(z.1 + z.2.2.2.2.2.2.1 + z.2.2.2.2.2.2.2.1)
/-- Differential first integral `cos t (u̇⁺ + u̇⁻) + u sin t⁻ + u⁻ sin t` for `linOsc1Lag`. -/
noncomputable def linOsc1IntCos (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) +
    u t * Real.sin (t - τ) + u (t - τ) * Real.sin t
/-- Differential first integral `-sin t (u̇⁺ + u̇⁻) + u cos t⁻ + u⁻ cos t` for `linOsc1Lag`. -/
noncomputable def linOsc1IntSin (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -Real.sin t * (deriv u (t + τ) + deriv u (t - τ)) +
    u t * Real.cos (t - τ) + u (t - τ) * Real.cos t

lemma cosVertGen_def : cosVertGen = PlanarVectorField.vertical (fun t _ ↦ Real.cos t) := by rfl
lemma sinVertGen_def : sinVertGen = PlanarVectorField.vertical (fun t _ ↦ Real.sin t) := by rfl
lemma oscSol_def (α β t : ℝ) : oscSol α β t = α * Real.sin t + β * Real.cos t := by rfl
lemma higherModeSol_def (τ : ℝ) (k : ℕ) (t : ℝ) :
    higherModeSol τ k t = Real.sin ((2 * (k : ℝ) + 1) * Real.pi * t / (2 * τ)) := by rfl
lemma linOsc1Lag_def (t tm u um v vm : ℝ) :
    linOsc1Lag (t, tm, u, um, v, vm) = u * um - v * vm := by rfl
lemma linOsc1DodeRhs_def (amm am vm v vmm um u umm t tm tmm : ℝ) :
    linOsc1DodeRhs (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) = -(amm + u + umm) := by rfl
lemma linOsc1IntCos_def (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : linOsc1IntCos τ u t =
    Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) +
      u t * Real.sin (t - τ) + u (t - τ) * Real.sin t := by rfl
lemma linOsc1IntSin_def (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : linOsc1IntSin τ u t =
    -Real.sin t * (deriv u (t + τ) + deriv u (t - τ)) +
      u t * Real.cos (t - τ) + u (t - τ) * Real.cos t := by rfl
@[simp] lemma cosVertGen_xi (t u : ℝ) : cosVertGen.xi t u = 0 := by simp [cosVertGen]
@[simp] lemma cosVertGen_eta (t u : ℝ) : cosVertGen.eta t u = Real.cos t := by simp [cosVertGen]
@[simp] lemma sinVertGen_xi (t u : ℝ) : sinVertGen.xi t u = 0 := by simp [sinVertGen]
@[simp] lemma sinVertGen_eta (t u : ℝ) : sinVertGen.eta t u = Real.sin t := by simp [sinVertGen]
@[simp] lemma oscSol_zero_zero (t : ℝ) : oscSol 0 0 t = 0 := by simp [oscSol_def]
@[simp] lemma linOsc1IntCos_zero (τ t) : linOsc1IntCos τ 0 t = 0 := by simp [linOsc1IntCos_def]
@[simp] lemma linOsc1IntSin_zero (τ t) : linOsc1IntSin τ 0 t = 0 := by simp [linOsc1IntSin_def]

/-- Smoothness (`C^∞`) of the harmonic oscillating curve `oscSol α β`. -/
theorem contDiff_oscSol (α β : ℝ) : ContDiff ℝ ⊤ (oscSol α β) := by unfold oscSol; fun_prop
/-- Smoothness (`C^∞`) of the higher-frequency mode `higherModeSol τ k`. -/
theorem contDiff_higherModeSol (τ : ℝ) (k : ℕ) : ContDiff ℝ ⊤ (higherModeSol τ k) := by
  unfold higherModeSol; fun_prop

section PrivateHelpers
private abbrev DelayJet := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private abbrev DodeJet := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private lemma hda_u {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (s : ℝ) : HasDerivAt u (deriv u s) s :=
  ((hu.of_le (by norm_num)).differentiable one_ne_zero s).hasDerivAt
private lemma hda_du {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (s : ℝ) :
    HasDerivAt (deriv u) (deriv (deriv u) s) s := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hu
  exact ((contDiff_succ_iff_deriv.mp hu).2.2.differentiable one_ne_zero s).hasDerivAt
private lemma hda_add {f : ℝ → ℝ} {df c t : ℝ} (hf : HasDerivAt f df (t + c)) :
    HasDerivAt (fun s ↦ f (s + c)) df t :=
  hf.comp_of_eq t ((hasDerivAt_id t).add_const c) rfl |>.congr_deriv (mul_one _)
private lemma hda_sub {f : ℝ → ℝ} {df c t : ℝ} (hf : HasDerivAt f df (t - c)) :
    HasDerivAt (fun s ↦ f (s - c)) df t :=
  hf.comp_of_eq t ((hasDerivAt_id t).sub_const c) rfl |>.congr_deriv (mul_one _)
private lemma deriv_cos_fn : deriv Real.cos = fun s ↦ -Real.sin s :=
  funext fun s ↦ (Real.hasDerivAt_cos s).deriv
private theorem prolong1_vertical_time (g : ℝ → ℝ) (hg : Differentiable ℝ g) (t u v : ℝ) :
    (PlanarVectorField.vertical (fun s _ ↦ g s)).prolong1 t u v = deriv g t := by
  rw [PlanarVectorField.prolong1_eq (X := PlanarVectorField.vertical (fun s _ ↦ g s)) (t := t)
    (u := u) (v := v) (differentiableAt_const 0) ((hg t).comp (t, u) differentiableAt_fst),
    planarPartialT_def, planarPartialU_def]; simp
private theorem prolong2_vertical_time (g : ℝ → ℝ) (hg1 : Differentiable ℝ g)
    (hg2 : Differentiable ℝ (deriv g)) (t u v a : ℝ) :
    (PlanarVectorField.vertical (fun s _ ↦ g s)).prolong2 t u v a = deriv (deriv g) t := by
  have hp1 : (fun q : ℝ × ℝ × ℝ ↦
      (PlanarVectorField.vertical (fun s _ ↦ g s)).prolong1 q.1 q.2.1 q.2.2) =
      deriv g ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) :=
    funext fun q ↦ prolong1_vertical_time g hg1 q.1 q.2.1 q.2.2
  have hf2 := ((hg2 t).hasDerivAt.hasFDerivAt.comp (t, u, v)
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).fderiv
  rw [PlanarVectorField.prolong2_def, hp1, planarTotalDeriv2_def, planarTotalDeriv1_def,
    PlanarVectorField.vertical_def, hf2]; simp
private lemma cosVertGen_prolong1 (t u v : ℝ) : cosVertGen.prolong1 t u v = -Real.sin t := by
  rw [cosVertGen_def, prolong1_vertical_time Real.cos Real.differentiable_cos, deriv_cos_fn]
private lemma sinVertGen_prolong1 (t u v : ℝ) : sinVertGen.prolong1 t u v = Real.cos t := by
  rw [sinVertGen_def, prolong1_vertical_time Real.sin Real.differentiable_sin, Real.deriv_sin]
private lemma cosVertGen_prolong2 (t u v a : ℝ) : cosVertGen.prolong2 t u v a = -Real.cos t := by
  rw [cosVertGen_def, prolong2_vertical_time Real.cos Real.differentiable_cos
    (by rw [deriv_cos_fn]; exact Real.differentiable_sin.neg), deriv_cos_fn]
  exact (Real.hasDerivAt_sin t).neg.deriv
private lemma sinVertGen_prolong2 (t u v a : ℝ) : sinVertGen.prolong2 t u v a = -Real.sin t := by
  rw [sinVertGen_def, prolong2_vertical_time Real.sin Real.differentiable_sin
    (by rw [Real.deriv_sin]; exact Real.differentiable_cos), Real.deriv_sin, deriv_cos_fn]
private lemma contDiff1_cos_eta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ cosVertGen.eta p.1 p.2) := by
  simp only [cosVertGen_eta]; fun_prop
private lemma contDiff1_sin_eta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ sinVertGen.eta p.1 p.2) := by
  simp only [sinVertGen_eta]; fun_prop
private lemma contDiff1_xi_zero {X : PlanarVectorField} (hξ : ∀ s w, X.xi s w = 0) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) = fun _ ↦ 0 from funext fun p ↦ hξ p.1 p.2]
  exact contDiff_const
private theorem harmonic_dode_genuine_and_symm {F : DodeJet → ℝ} (c τ : ℝ) (hF : F =
    fun z ↦ -(z.1 + c * z.2.1 + z.2.2.2.2.2.2.1 + c * z.2.2.2.2.2.1 + z.2.2.2.2.2.2.2.1)) :
    IsGenuineTwoDelayDode F ∧ cosVertGen.IsTwoDelayDodeSymmetry τ F ∧
      sinVertGen.IsTwoDelayDodeSymmetry τ F := by
  have hsymm : ∀ {X : PlanarVectorField}, (∀ s w, X.xi s w = 0) →
      (∀ s w v a, X.prolong2 s w v a = -X.eta s w) → X.IsTwoDelayDodeSymmetry τ F := by
    intro X hξ hp2; let fst := ContinuousLinearMap.fst ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ
    let s1 := snd (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)
    let s5 := (snd _).comp ((snd _).comp ((snd _).comp ((snd _).comp s1)))
    let s6 := (snd _).comp s5
    let Lc : DodeJet →L[ℝ] ℝ := -(fst _ + c • (fst _).comp s1 + (fst _).comp s6 +
      c • (fst _).comp s5 + (fst _).comp ((snd _).comp s6))
    have hFL : F = Lc := by
      rw [hF]; ext ⟨_, _, _, _, _, _, _, _, _, _, _⟩; simp [Lc, fst, snd, s1, s5, s6]
    refine ⟨fun _ _ _ _ ↦ by simp [hξ], fun amm am vm v vmm um u umm t ↦ ?_⟩; dsimp only
    rw [hp2, PlanarVectorField.prolongTwoDelayRhs_def, hFL, Lc.hasFDerivAt.fderiv, hp2, hp2]
    simp [Lc, fst, snd, s1, s5, s6]; ring
  refine ⟨(isGenuineTwoDelayDode_iff _).mpr ⟨0, Or.inr (Or.inr ?_)⟩,
    hsymm (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp [cosVertGen_prolong2]),
    hsymm (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ by simp [sinVertGen_prolong2])⟩
  have hd : dodePartialAmm F (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0) = -1 := by
    simp [dodePartialAmm_def, hF]
  exact fun h0 ↦ by linarith [show dodePartialAmm F 0 = -1 from hd]
private theorem vertical_noether_pos {X : PlanarVectorField} {L : DelayJet → ℝ}
    {u A D I : ℝ → ℝ} (Ds : ℝ → ℝ) {τ : ℝ} (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hξ : ∀ s w, X.xi s w = 0) (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hA : ∀ s, DifferentiableAt ℝ A s)
    (hdiv : ∀ s, X.delayLagInvarianceExpr L (delayJet1 u τ s) = deriv A s)
    (hD : ∀ s, delayDiffTerm X L τ u s = D s) (hDs : ∀ s, D (s + τ) = Ds s)
    (hI : ∀ s, I s = delayNoetherCharge X L τ u s - A s) :
    (∀ t, delayDiffTerm X L τ u t = D t ∧ shiftPlus τ (delayDiffTerm X L τ u) t = Ds t) ∧
    (∀ t, deriv I t = -X.eta t (u t) * elsgoltsCurve L τ u t - (D t - Ds t)) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve L τ u t = 0) →
      (∀ t ∈ S, D t = Ds t) → ∃ C₀ : ℝ, ∀ t ∈ S, I t = C₀) ∧
    (∀ t, X.eta t (u t) ≠ 0 → D t = Ds t → (deriv I t = 0 ↔ elsgoltsCurve L τ u t = 0)) := by
  have hxi := contDiff1_xi_zero hξ
  have hsh : ∀ s, shiftPlus τ (delayDiffTerm X L τ u) s = Ds s :=
    fun s ↦ by rw [shiftPlus_def, hD (s + τ), hDs s]
  have hderiv : ∀ t, deriv I t = -X.eta t (u t) * elsgoltsCurve L τ u t - (D t - Ds t) := by
    intro t; have hn : X.eta t (u t) * elsgoltsCurve L τ u t + deriv I t + (D t - Ds t) = 0 := by
      simpa [localExtremalCurve_def, hξ, ← funext hI, hD t, hsh t] using
        (noether_divergence_invariance_at (A := A) hL.contDiffAt hL.contDiffAt hu hxi heta
          (hA t) (hdiv t)).1
    linarith
  refine ⟨fun t ↦ ⟨hD t, hsh t⟩, hderiv, fun {S} hS hels hdiff ↦ ?_, fun t he hd0 ↦ ?_⟩
  · obtain ⟨C₀, hC₀⟩ := noether_divergence_invariance (A := A) hS (fun _ _ ↦ hL.contDiffAt)
      (fun _ _ ↦ hL.contDiffAt) hu hxi heta (fun s _ ↦ hA s) (fun s _ ↦ hdiv s)
      (fun s hs ↦ by simp [localExtremalCurve_def, hξ, hels s hs]) (fun s hs ↦
        ((hD s).trans ((hdiff s hs).trans (hsh s).symm)).trans (delayDiffTerm_shift_eq X L τ u s))
    exact ⟨C₀, fun s hs ↦ (hI s).trans (hC₀ s hs)⟩
  · rw [hderiv t, hd0, sub_self, sub_zero, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right he]
private theorem vertical_alt_pos {X : PlanarVectorField} {L : DelayJet → ℝ}
    {u A C I : ℝ → ℝ} {τ : ℝ} (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hξ : ∀ s w, X.xi s w = 0) (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hA : ∀ s, DifferentiableAt ℝ A s) (hC : ∀ s, DifferentiableAt ℝ C s)
    (hdiv : ∀ s, X.delayLagInvarianceExpr L (delayJet1 u τ s) = deriv A s)
    (hdifC : ∀ s, delayDiffTerm X L τ u s - shiftPlus τ (delayDiffTerm X L τ u) s = deriv C s)
    (hI : ∀ s, I s = delayNoetherCharge X L τ u s - A s + C s) :
    (∀ t, deriv I t = -X.eta t (u t) * elsgoltsCurve L τ u t) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve L τ u t = 0) →
      ∃ C₀ : ℝ, ∀ t ∈ S, I t = C₀) := by
  have hxi := contDiff1_xi_zero hξ; refine ⟨fun t ↦ ?_, fun {S} hS hels ↦ ?_⟩
  · rw [funext hI, noether_diff_term_total_deriv_at (A := A) (C := C) hL.contDiffAt hL.contDiffAt
      hu hxi heta (hA t) (hC t) (hdiv t) (hdifC t), localExtremalCurve_def, hξ]; ring
  · obtain ⟨C₀, hC₀⟩ := noether_unconditional_first_integral (A := A) (C := C) hS
      (fun _ _ ↦ hL.contDiffAt) (fun _ _ ↦ hL.contDiffAt) hu hxi heta (fun s _ ↦ hA s)
      (fun s _ ↦ hC s) (fun s _ ↦ hdiv s) (fun s _ ↦ hdifC s)
      (fun s hs ↦ by simp [localExtremalCurve_def, hξ, hels s hs])
    exact ⟨C₀, fun s hs ↦ (hI s).trans (hC₀ s hs)⟩
private lemma deriv2_oscSol (α β : ℝ) : deriv (deriv (oscSol α β)) = fun t ↦ -oscSol α β t := by
  have hd1 : deriv (oscSol α β) = fun t ↦ α * Real.cos t - β * Real.sin t := by
    rw [funext (oscSol_def α β)]; ext t; exact (((Real.hasDerivAt_sin t).const_mul α).add
      ((Real.hasDerivAt_cos t).const_mul β) |>.congr_deriv (by ring)).deriv
  rw [hd1]; ext t; exact (((Real.hasDerivAt_cos t).const_mul α).sub
    ((Real.hasDerivAt_sin t).const_mul β) |>.congr_deriv (by rw [oscSol_def]; ring)).deriv
private theorem contDiff_linOsc1Lag : ContDiff ℝ ⊤ linOsc1Lag := by unfold linOsc1Lag; fun_prop
private lemma linOsc1Lag_partials :
    lagPartialT linOsc1Lag = 0 ∧ lagPartialTm linOsc1Lag = 0 ∧
      lagPartialU linOsc1Lag = (fun q ↦ q.2.2.2.1) ∧ lagPartialUm linOsc1Lag = (fun q ↦ q.2.2.1) ∧
      lagPartialV linOsc1Lag = (fun q ↦ -q.2.2.2.2.2) ∧
      lagPartialVm linOsc1Lag = (fun q ↦ -q.2.2.2.2.1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext ⟨t, tm, u, um, v, vm⟩ <;>
    simp [lagPartialT_def, lagPartialTm_def, lagPartialU_def, lagPartialUm_def, lagPartialV_def,
      lagPartialVm_def, linOsc1Lag, mul_comm u, mul_comm v]
private lemma delayMomentumSum_linOsc1Lag (τ : ℝ) (u : ℝ → ℝ) :
    delayMomentumSum linOsc1Lag τ u = fun s ↦ -(deriv u (s + τ) + deriv u (s - τ)) := by
  rcases linOsc1Lag_partials with ⟨_, _, _, _, hV, hVm⟩
  ext s; rw [delayMomentumSum_def, hV, hVm, delayJet1_def, delayJet1_def]; ring
private lemma hda_osc1_cos {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ t : ℝ) :
    HasDerivAt (fun s ↦ u (s - τ) * Real.sin s + u s * Real.sin (s - τ))
      (deriv u (t - τ) * Real.sin t + u (t - τ) * Real.cos t +
        (deriv u t * Real.sin (t - τ) + u t * Real.cos (t - τ))) t :=
  ((hda_sub (hda_u hu (t - τ))).mul (Real.hasDerivAt_sin t)).add
    ((hda_u hu t).mul (hda_sub (Real.hasDerivAt_sin (t - τ))))
private lemma hda_osc1_sin {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ t : ℝ) :
    HasDerivAt (fun s ↦ u (s - τ) * Real.cos s + u s * Real.cos (s - τ))
      (deriv u (t - τ) * Real.cos t + u (t - τ) * (-Real.sin t) +
        (deriv u t * Real.cos (t - τ) + u t * (-Real.sin (t - τ)))) t :=
  ((hda_sub (hda_u hu (t - τ))).mul (Real.hasDerivAt_cos t)).add
    ((hda_u hu t).mul (hda_sub (Real.hasDerivAt_cos (t - τ))))
end PrivateHelpers

/-- **Elsgolts variational equation for `linOsc1Lag`.** For every `C²` curve `u : ℝ → ℝ`,
`elsgoltsCurve linOsc1Lag τ u t = u''(t + τ) + u''(t - τ) + u(t + τ) + u(t - τ)`, whose `-τ`-shift
coincides with `u''(t) = linOsc1DodeRhs (twoDelayJet2 u τ t)`. -/
theorem elsgoltsCurve_linOsc1Lag {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ t : ℝ) :
    elsgoltsCurve linOsc1Lag τ u t =
      deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ) + u (t + τ) + u (t - τ) ∧
    (elsgoltsCurve linOsc1Lag τ u (t - τ) = 0 ↔
      deriv (deriv u) t = linOsc1DodeRhs (twoDelayJet2 u τ t)) := by
  rcases linOsc1Lag_partials with ⟨_, _, hU, hUm, _, _⟩
  have hels : ∀ s, elsgoltsCurve linOsc1Lag τ u s =
      deriv (deriv u) (s + τ) + deriv (deriv u) (s - τ) + u (s + τ) + u (s - τ) := fun s ↦ by
    have hms : HasDerivAt (delayMomentumSum linOsc1Lag τ u)
        (-(deriv (deriv u) (s + τ) + deriv (deriv u) (s - τ))) s := by
      rw [delayMomentumSum_linOsc1Lag]
      exact ((hda_add (hda_du hu (s + τ))).add (hda_sub (hda_du hu (s - τ)))).neg
    rw [elsgoltsCurve_def, hU, hUm, hms.deriv, delayJet1_def, delayJet1_def]; ring
  refine ⟨hels t, ?_⟩; rw [hels (t - τ), twoDelayJet2_def, linOsc1DodeRhs_def, sub_add_cancel,
    show t - τ - τ = t - 2 * τ by ring]; constructor <;> intro h <;> linarith

/-- Nondegeneracy (`IsGenuineTwoDelayDode`) and invariance of `linOsc1DodeRhs` under both
`cosVertGen` and `sinVertGen`. -/
theorem linOsc1DodeRhs_genuine_and_symmetries (τ : ℝ) :
    IsGenuineTwoDelayDode linOsc1DodeRhs ∧ cosVertGen.IsTwoDelayDodeSymmetry τ linOsc1DodeRhs ∧
      sinVertGen.IsTwoDelayDodeSymmetry τ linOsc1DodeRhs :=
  harmonic_dode_genuine_and_symm 0 τ (by
    ext ⟨_, _, _, _, _, _, _, _, _, _, _⟩; simp [linOsc1DodeRhs])

/-- **Divergent invariance, difference flux, differential first integral `linOsc1IntCos`, convex
conservation, and Elsgolts equivalence for `cosVertGen` on `linOsc1Lag`.** -/
theorem linOsc1_cos_noether {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    (∀ t, cosVertGen.delayLagInvarianceExpr linOsc1Lag (delayJet1 u τ t) =
      deriv (fun s ↦ u (s - τ) * Real.sin s + u s * Real.sin (s - τ)) t) ∧
    (∀ t, delayDiffTerm cosVertGen linOsc1Lag τ u t = u t * Real.cos (t - τ) +
        deriv u t * Real.sin (t - τ) ∧ shiftPlus τ (delayDiffTerm cosVertGen linOsc1Lag τ u) t =
          u (t + τ) * Real.cos t + deriv u (t + τ) * Real.sin t) ∧
    (∀ t, linOsc1IntCos τ u t = -(delayNoetherCharge cosVertGen linOsc1Lag τ u t -
      (u (t - τ) * Real.sin t + u t * Real.sin (t - τ)))) ∧
    (∀ t, deriv (linOsc1IntCos τ u) t = Real.cos t * elsgoltsCurve linOsc1Lag τ u t +
      ((u t * Real.cos (t - τ) + deriv u t * Real.sin (t - τ)) -
        (u (t + τ) * Real.cos t + deriv u (t + τ) * Real.sin t))) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve linOsc1Lag τ u t = 0) →
      (∀ t ∈ S, u t * Real.cos (t - τ) + deriv u t * Real.sin (t - τ) = u (t + τ) * Real.cos t +
        deriv u (t + τ) * Real.sin t) → ∃ A₀ : ℝ, ∀ t ∈ S, linOsc1IntCos τ u t = A₀) ∧
    (∀ t, Real.cos t ≠ 0 → u t * Real.cos (t - τ) + deriv u t * Real.sin (t - τ) =
      u (t + τ) * Real.cos t + deriv u (t + τ) * Real.sin t →
      (deriv (linOsc1IntCos τ u) t = 0 ↔ elsgoltsCurve linOsc1Lag τ u t = 0)) := by
  rcases linOsc1Lag_partials with ⟨hT, hTm, hU, hUm, hV, hVm⟩
  let A : ℝ → ℝ := fun s ↦ u (s - τ) * Real.sin s + u s * Real.sin (s - τ)
  have hdiv : ∀ s, cosVertGen.delayLagInvarianceExpr linOsc1Lag (delayJet1 u τ s) =
      deriv A s := fun s ↦ by
    rw [(hda_osc1_cos hu τ s).deriv, PlanarVectorField.delayLagInvarianceExpr_def,
      PlanarVectorField.prolongDelayLag_def, delayJet1_def, hT, hTm, hU, hUm, hV, hVm,
      cosVertGen_prolong1, cosVertGen_prolong1, planarTotalDeriv1_def]; simp; ring
  have hD : ∀ s, delayDiffTerm cosVertGen linOsc1Lag τ u s =
      u s * Real.cos (s - τ) + deriv u s * Real.sin (s - τ) := fun s ↦ by
    rw [delayDiffTerm_def, hTm, hUm, hVm, cosVertGen_prolong1, delayJet1_def]; simp; ring
  have hP := vertical_noether_pos (X := cosVertGen) (A := A)
    (fun s ↦ u (s + τ) * Real.cos s + deriv u (s + τ) * Real.sin s)
    (I := fun s ↦ delayNoetherCharge cosVertGen linOsc1Lag τ u s - A s)
    (contDiff_linOsc1Lag.of_le le_top) hu (fun _ _ ↦ rfl) contDiff1_cos_eta
    (fun s ↦ (hda_osc1_cos hu τ s).differentiableAt) hdiv hD
    (fun s ↦ by simp [add_sub_cancel_right]) (fun _ ↦ rfl)
  have hrel : ∀ s, linOsc1IntCos τ u s =
      -(delayNoetherCharge cosVertGen linOsc1Lag τ u s - A s) := fun s ↦ by
    simp [linOsc1IntCos_def, delayNoetherCharge_def, delayMomentumSum_linOsc1Lag, A]; ring
  have hneg : linOsc1IntCos τ u =
      -(fun s ↦ delayNoetherCharge cosVertGen linOsc1Lag τ u s - A s) := funext hrel
  exact ⟨hdiv, hP.1, hrel, fun t ↦ by rw [hneg, deriv.neg, hP.2.1 t, cosVertGen_eta]; ring,
    fun hS hels hd ↦ let ⟨C₀, hC₀⟩ := hP.2.2.1 hS hels hd
      ⟨-C₀, fun s hs ↦ by rw [hrel, hC₀ s hs]⟩,
    fun t hcos hd ↦ by rw [hneg, deriv.neg, neg_eq_zero]; exact hP.2.2.2 t hcos hd⟩

/-- **Divergent invariance, difference flux, differential first integral `linOsc1IntSin`, convex
conservation, and Elsgolts equivalence for `sinVertGen` on `linOsc1Lag`.** -/
theorem linOsc1_sin_noether {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    (∀ t, sinVertGen.delayLagInvarianceExpr linOsc1Lag (delayJet1 u τ t) =
      -deriv (fun s ↦ u (s - τ) * Real.cos s + u s * Real.cos (s - τ)) t) ∧
    (∀ t, delayDiffTerm sinVertGen linOsc1Lag τ u t = u t * Real.sin (t - τ) -
        deriv u t * Real.cos (t - τ) ∧ shiftPlus τ (delayDiffTerm sinVertGen linOsc1Lag τ u) t =
          u (t + τ) * Real.sin t - deriv u (t + τ) * Real.cos t) ∧
    (∀ t, linOsc1IntSin τ u t = delayNoetherCharge sinVertGen linOsc1Lag τ u t -
      (-(u (t - τ) * Real.cos t + u t * Real.cos (t - τ)))) ∧
    (∀ t, deriv (linOsc1IntSin τ u) t = -Real.sin t * elsgoltsCurve linOsc1Lag τ u t -
      ((u t * Real.sin (t - τ) - deriv u t * Real.cos (t - τ)) -
        (u (t + τ) * Real.sin t - deriv u (t + τ) * Real.cos t))) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve linOsc1Lag τ u t = 0) →
      (∀ t ∈ S, u t * Real.sin (t - τ) - deriv u t * Real.cos (t - τ) = u (t + τ) * Real.sin t -
        deriv u (t + τ) * Real.cos t) → ∃ B₀ : ℝ, ∀ t ∈ S, linOsc1IntSin τ u t = B₀) ∧
    (∀ t, Real.sin t ≠ 0 → u t * Real.sin (t - τ) - deriv u t * Real.cos (t - τ) =
      u (t + τ) * Real.sin t - deriv u (t + τ) * Real.cos t →
      (deriv (linOsc1IntSin τ u) t = 0 ↔ elsgoltsCurve linOsc1Lag τ u t = 0)) := by
  rcases linOsc1Lag_partials with ⟨hT, hTm, hU, hUm, hV, hVm⟩
  let A : ℝ → ℝ := fun s ↦ -(u (s - τ) * Real.cos s + u s * Real.cos (s - τ))
  have hdiv0 : ∀ s, sinVertGen.delayLagInvarianceExpr linOsc1Lag (delayJet1 u τ s) =
      -deriv (fun r ↦ u (r - τ) * Real.cos r + u r * Real.cos (r - τ)) s := fun s ↦ by
    rw [(hda_osc1_sin hu τ s).deriv, PlanarVectorField.delayLagInvarianceExpr_def,
      PlanarVectorField.prolongDelayLag_def, delayJet1_def, hT, hTm, hU, hUm, hV, hVm,
      sinVertGen_prolong1, sinVertGen_prolong1, planarTotalDeriv1_def]; simp; ring
  have hD : ∀ s, delayDiffTerm sinVertGen linOsc1Lag τ u s =
      u s * Real.sin (s - τ) - deriv u s * Real.cos (s - τ) := fun s ↦ by
    rw [delayDiffTerm_def, hTm, hUm, hVm, sinVertGen_prolong1, delayJet1_def]; simp; ring
  have hrel : ∀ s, linOsc1IntSin τ u s =
      delayNoetherCharge sinVertGen linOsc1Lag τ u s - A s := fun s ↦ by
    simp [linOsc1IntSin_def, delayNoetherCharge_def, delayMomentumSum_linOsc1Lag, A]; ring
  have hP := vertical_noether_pos (X := sinVertGen) (A := A)
    (fun s ↦ u (s + τ) * Real.sin s - deriv u (s + τ) * Real.cos s)
    (I := linOsc1IntSin τ u) (contDiff_linOsc1Lag.of_le le_top) hu (fun _ _ ↦ rfl)
    contDiff1_sin_eta (fun s ↦ (hda_osc1_sin hu τ s).neg.differentiableAt)
    (fun s ↦ (hdiv0 s).trans deriv.neg.symm) hD (fun s ↦ by simp [add_sub_cancel_right]) hrel
  exact ⟨hdiv0, hP.1, hrel, hP.2.1, hP.2.2.1, hP.2.2.2⟩

/-- **Combined algebraic relation eliminating derivatives between `linOsc1IntCos` and
`linOsc1IntSin`.** -/
theorem linOsc1_combined_algebraic_relation (τ : ℝ) (u : ℝ → ℝ) :
    (∀ t : ℝ, linOsc1IntCos τ u t * Real.sin t + linOsc1IntSin τ u t * Real.cos t =
      u t * Real.cos τ + u (t - τ)) ∧
    (∀ {S : Set ℝ} {A B : ℝ}, (∀ t ∈ S, linOsc1IntCos τ u t = A) →
      (∀ t ∈ S, linOsc1IntSin τ u t = B) →
      ∀ t ∈ S, u t * Real.cos τ + u (t - τ) = A * Real.sin t + B * Real.cos t) := by
  have hid : ∀ t : ℝ, linOsc1IntCos τ u t * Real.sin t + linOsc1IntSin τ u t * Real.cos t =
      u t * Real.cos τ + u (t - τ) := fun t ↦ by
    rw [linOsc1IntCos_def, linOsc1IntSin_def, Real.sin_sub, Real.cos_sub]
    linear_combination (u t * Real.cos τ + u (t - τ)) * Real.sin_sq_add_cos_sq t
  exact ⟨hid, fun hA hB t ht ↦ by rw [← hid t, hA t ht, hB t ht]⟩

/-- **Harmonic oscillating solution and sharp repaired constant relation for `linOsc1Lag`.** Every
`oscSol α β` solves `elsgoltsCurve linOsc1Lag τ (oscSol α β) t = 0` and satisfies
`oscSol α β t * cos τ + oscSol α β (t - τ) = A sin t + B cos t` with `A = 2 α cos τ + β sin τ` and
`B = 2 β cos τ - α sin τ` (carrying `- α sin τ`). -/
theorem oscSol_linOsc1_solution_and_repaired_constants (α β τ t : ℝ) :
    elsgoltsCurve linOsc1Lag τ (oscSol α β) t = 0 ∧
    IsTwoDelayDodeSolutionOn linOsc1DodeRhs τ univ (oscSol α β) ∧
    oscSol α β t * Real.cos τ + oscSol α β (t - τ) =
      (2 * α * Real.cos τ + β * Real.sin τ) * Real.sin t +
        (2 * β * Real.cos τ - α * Real.sin τ) * Real.cos t := by
  have hu2 : ContDiff ℝ 2 (oscSol α β) := (contDiff_oscSol α β).of_le le_top
  have hels : ∀ s, elsgoltsCurve linOsc1Lag τ (oscSol α β) s = 0 := fun s ↦ by
    rw [(elsgoltsCurve_linOsc1Lag hu2 τ s).1, deriv2_oscSol]; ring
  refine ⟨hels t, fun s _ ↦ (elsgoltsCurve_linOsc1Lag hu2 τ s).2.mp (hels (s - τ)), ?_⟩
  rw [oscSol_def, oscSol_def, Real.sin_sub, Real.cos_sub]; ring

/-- **Counterexample to the `+ α sin τ` sign in `B = 2 β cos τ + α sin τ`.** For `α = 1, β = 0`,
`τ = π / 2 > 0`, `t = 0`, `oscSol 1 0 = sin` solves the Elsgolts equation, yet
`oscSol 1 0 0 * cos(π / 2) + oscSol 1 0 (0 - π / 2) = -1` while `+ α sin τ` gives `+1 ≠ -1`. -/
theorem exists_oscSol_linOsc1_printed_relait_counterexample :
    0 < Real.pi / 2 ∧ ContDiff ℝ ⊤ (oscSol 1 0) ∧
      (∀ t : ℝ, elsgoltsCurve linOsc1Lag (Real.pi / 2) (oscSol 1 0) t = 0) ∧
      oscSol 1 0 0 * Real.cos (Real.pi / 2) + oscSol 1 0 (0 - Real.pi / 2) = -1 ∧
      (2 * (1 : ℝ) * Real.cos (Real.pi / 2) + 0 * Real.sin (Real.pi / 2)) * Real.sin 0 +
        (2 * (0 : ℝ) * Real.cos (Real.pi / 2) + 1 * Real.sin (Real.pi / 2)) * Real.cos 0 = 1 ∧
      oscSol 1 0 0 * Real.cos (Real.pi / 2) + oscSol 1 0 (0 - Real.pi / 2) ≠
        (2 * (1 : ℝ) * Real.cos (Real.pi / 2) + 0 * Real.sin (Real.pi / 2)) * Real.sin 0 +
          (2 * (0 : ℝ) * Real.cos (Real.pi / 2) + 1 * Real.sin (Real.pi / 2)) * Real.cos 0 :=
  ⟨by positivity, contDiff_oscSol 1 0,
    fun t ↦ (oscSol_linOsc1_solution_and_repaired_constants 1 0 _ t).1,
    by simp [oscSol_def], by simp, by norm_num [oscSol_def]⟩

/-- **Countably infinite family of non-harmonic solutions of `linOsc1Lag`.** For every `τ > 0`,
`k ↦ higherModeSol τ k` is an injective family of smooth solutions of
`elsgoltsCurve linOsc1Lag τ (higherModeSol τ k) t = 0`, and `higherModeSol π 1` (`sin(3 t / 2)`)
does not belong to `{oscSol α β | α β : ℝ}`. -/
theorem higherModeSol_linOsc1_infinite_family :
    (∀ {τ : ℝ}, 0 < τ → (∀ k : ℕ, ContDiff ℝ ⊤ (higherModeSol τ k) ∧
        ∀ t : ℝ, elsgoltsCurve linOsc1Lag τ (higherModeSol τ k) t = 0) ∧
      Function.Injective (higherModeSol τ)) ∧
    higherModeSol Real.pi 1 ∉ {u : ℝ → ℝ | ∃ α β : ℝ, u = oscSol α β} := by
  refine ⟨fun {τ} hτ ↦ ?_, ?_⟩
  · let w : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi / (2 * τ)
    have hfn : ∀ k, higherModeSol τ k = fun s ↦ Real.sin (w k * s) := fun k ↦ by
      ext s; rw [higherModeSol_def]; dsimp only [w]; ring_nf
    have hlin : ∀ k s, HasDerivAt (fun r ↦ w k * r) (w k) s :=
      fun k s ↦ ((hasDerivAt_id s).const_mul (w k)).congr_deriv (mul_one _)
    have hd1 : ∀ k, deriv (higherModeSol τ k) = fun s ↦ w k * Real.cos (w k * s) := fun k ↦ by
      rw [hfn k]; ext s
      exact (((Real.hasDerivAt_sin _).comp_of_eq s (hlin k s) rfl).congr_deriv (by ring)).deriv
    refine ⟨fun k ↦ ⟨contDiff_higherModeSol τ k, fun t ↦ ?_⟩, fun j k hjk ↦ ?_⟩
    · have hd2 : deriv (deriv (higherModeSol τ k)) = fun s ↦ -(w k ^ 2 * Real.sin (w k * s)) := by
        rw [hd1 k]; ext s; exact ((((Real.hasDerivAt_cos _).comp_of_eq s (hlin k s)
          rfl).const_mul (w k)).congr_deriv (by ring)).deriv
      have hcos : Real.cos (w k * τ) = 0 := by
        rw [show w k * τ = Real.pi / 2 + (k : ℝ) * Real.pi by
          dsimp only [w]; field_simp [hτ.ne']; ring,
          Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
      have hsum : Real.sin (w k * (t + τ)) + Real.sin (w k * (t - τ)) = 0 := by
        rw [show w k * (t + τ) = w k * t + w k * τ by ring,
          show w k * (t - τ) = w k * t - w k * τ by ring, Real.sin_add, Real.sin_sub]
        linear_combination 2 * Real.sin (w k * t) * hcos
      rw [(elsgoltsCurve_linOsc1Lag ((contDiff_higherModeSol τ k).of_le le_top) τ t).1,
        hd2, hfn k]; dsimp only; linear_combination (1 - w k ^ 2) * hsum
    · have hw : w j = w k := by simpa [hd1] using congr_fun (congrArg deriv hjk) 0
      dsimp only [w] at hw; field_simp [hτ.ne', Real.pi_ne_zero] at hw
      exact Nat.cast_injective (by linarith : (j : ℝ) = (k : ℝ))
  · rintro ⟨α, β, hαβ⟩
    have hspi : higherModeSol Real.pi 1 Real.pi = -1 := by
      rw [higherModeSol_def]; simp only [Nat.cast_one]
      rw [show (2 * (1 : ℝ) + 1) * Real.pi * Real.pi / (2 * Real.pi) = Real.pi / 2 + Real.pi by
        field_simp [Real.pi_ne_zero]; ring, Real.sin_add_pi, Real.sin_pi_div_two]
    linarith [congr_fun hαβ 0, congr_fun hαβ Real.pi, hspi,
      show higherModeSol Real.pi 1 0 = 0 by simp [higherModeSol_def],
      show oscSol α β 0 = β by simp [oscSol_def],
      show oscSol α β Real.pi = -β by simp [oscSol_def]]

/-! ### 2. Alternative Exact-Divergence Approach to Linear Oscillator 1 -/

/-- Unconditional differential first integral `cos t (u̇⁺ + u̇⁻) + sin t (u⁻ + u⁺)`. -/
noncomputable def linOsc1AltIntCos (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) + Real.sin t * (u (t - τ) + u (t + τ))
/-- Unconditional differential first integral `-sin t (u̇⁺ + u̇⁻) + cos t (u⁻ + u⁺)`. -/
noncomputable def linOsc1AltIntSin (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -Real.sin t * (deriv u (t + τ) + deriv u (t - τ)) + Real.cos t * (u (t - τ) + u (t + τ))
lemma linOsc1AltIntCos_def (τ u t) : linOsc1AltIntCos τ u t =
    Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) + Real.sin t * (u (t - τ) + u (t + τ)) := by
  rfl
lemma linOsc1AltIntSin_def (τ u t) : linOsc1AltIntSin τ u t =
    -Real.sin t * (deriv u (t + τ) + deriv u (t - τ)) + Real.cos t * (u (t - τ) + u (t + τ)) := by
  rfl
@[simp] lemma linOsc1AltIntCos_zero (τ t) : linOsc1AltIntCos τ 0 t = 0 := by
  simp [linOsc1AltIntCos_def]
@[simp] lemma linOsc1AltIntSin_zero (τ t) : linOsc1AltIntSin τ 0 t = 0 := by
  simp [linOsc1AltIntSin_def]

/-- Exact-divergence difference identity, Noether charge decomposition, total derivative, and
unconditional convex conservation for `linOsc1AltIntCos`. -/
theorem linOsc1_alt_cos_noether {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    (∀ t, delayDiffTerm cosVertGen linOsc1Lag τ u t -
        shiftPlus τ (delayDiffTerm cosVertGen linOsc1Lag τ u) t =
      deriv (fun s ↦ u s * Real.sin (s - τ) - u (s + τ) * Real.sin s) t) ∧
    (∀ t, linOsc1AltIntCos τ u t = -(delayNoetherCharge cosVertGen linOsc1Lag τ u t -
      (u (t - τ) * Real.sin t + u t * Real.sin (t - τ)) +
      (u t * Real.sin (t - τ) - u (t + τ) * Real.sin t))) ∧
    (∀ t, -deriv (linOsc1AltIntCos τ u) t = -Real.cos t * elsgoltsCurve linOsc1Lag τ u t) ∧
    (∀ t, Real.cos t ≠ 0 →
      (deriv (linOsc1AltIntCos τ u) t = 0 ↔ elsgoltsCurve linOsc1Lag τ u t = 0)) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve linOsc1Lag τ u t = 0) →
      ∃ A₀ : ℝ, ∀ t ∈ S, linOsc1AltIntCos τ u t = A₀) := by
  let A : ℝ → ℝ := fun s ↦ u (s - τ) * Real.sin s + u s * Real.sin (s - τ)
  let C : ℝ → ℝ := fun s ↦ u s * Real.sin (s - τ) - u (s + τ) * Real.sin s
  have hC : ∀ s, HasDerivAt C ((u s * Real.cos (s - τ) + deriv u s * Real.sin (s - τ)) -
      (u (s + τ) * Real.cos s + deriv u (s + τ) * Real.sin s)) s := fun s ↦
    (((hda_u hu s).mul (hda_sub (Real.hasDerivAt_sin (s - τ)))).sub
      ((hda_add (hda_u hu (s + τ))).mul (Real.hasDerivAt_sin s))).congr_deriv (by ring)
  have hdifC : ∀ s, delayDiffTerm cosVertGen linOsc1Lag τ u s -
      shiftPlus τ (delayDiffTerm cosVertGen linOsc1Lag τ u) s = deriv C s := fun s ↦ by
    rcases (linOsc1_cos_noether hu τ).2.1 s with ⟨hD, hDs⟩; rw [hD, hDs, (hC s).deriv]
  have hrel : ∀ s, linOsc1AltIntCos τ u s =
      -(delayNoetherCharge cosVertGen linOsc1Lag τ u s - A s + C s) := fun s ↦ by
    simp [linOsc1AltIntCos_def, delayNoetherCharge_def, delayMomentumSum_linOsc1Lag, A, C]; ring
  have hV := vertical_alt_pos (X := cosVertGen) (A := A) (C := C)
    (I := fun s ↦ -linOsc1AltIntCos τ u s) (contDiff_linOsc1Lag.of_le le_top) hu (fun _ _ ↦ rfl)
    contDiff1_cos_eta (fun s ↦ (hda_osc1_cos hu τ s).differentiableAt)
    (fun s ↦ (hC s).differentiableAt) (linOsc1_cos_noether hu τ).1 hdifC
    (fun s ↦ by simp [hrel s])
  have hmain : ∀ t, -deriv (linOsc1AltIntCos τ u) t =
      -Real.cos t * elsgoltsCurve linOsc1Lag τ u t := fun t ↦ by
    simpa [show (fun s ↦ -linOsc1AltIntCos τ u s) = -linOsc1AltIntCos τ u from rfl,
      deriv.neg] using hV.1 t
  exact ⟨hdifC, hrel, hmain,
    fun t hcos ↦ by rw [show deriv (linOsc1AltIntCos τ u) t =
      Real.cos t * elsgoltsCurve linOsc1Lag τ u t by linarith [hmain t],
      mul_eq_zero, or_iff_right hcos],
    fun hS hels ↦ let ⟨C₀, hC₀⟩ := hV.2 hS hels; ⟨-C₀, fun s hs ↦ by linarith [hC₀ s hs]⟩⟩

/-- Exact-divergence difference identity, Noether charge decomposition, total derivative, and
unconditional convex conservation for `linOsc1AltIntSin`. -/
theorem linOsc1_alt_sin_noether {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    (∀ t, delayDiffTerm sinVertGen linOsc1Lag τ u t -
        shiftPlus τ (delayDiffTerm sinVertGen linOsc1Lag τ u) t =
      deriv (fun s ↦ u (s + τ) * Real.cos s - u s * Real.cos (s - τ)) t) ∧
    (∀ t, linOsc1AltIntSin τ u t = delayNoetherCharge sinVertGen linOsc1Lag τ u t -
      (-(u (t - τ) * Real.cos t + u t * Real.cos (t - τ))) +
      (u (t + τ) * Real.cos t - u t * Real.cos (t - τ))) ∧
    (∀ t, deriv (linOsc1AltIntSin τ u) t = -Real.sin t * elsgoltsCurve linOsc1Lag τ u t) ∧
    (∀ t, Real.sin t ≠ 0 →
      (deriv (linOsc1AltIntSin τ u) t = 0 ↔ elsgoltsCurve linOsc1Lag τ u t = 0)) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve linOsc1Lag τ u t = 0) →
      ∃ B₀ : ℝ, ∀ t ∈ S, linOsc1AltIntSin τ u t = B₀) := by
  let A : ℝ → ℝ := fun s ↦ -(u (s - τ) * Real.cos s + u s * Real.cos (s - τ))
  let C : ℝ → ℝ := fun s ↦ u (s + τ) * Real.cos s - u s * Real.cos (s - τ)
  have hC : ∀ s, HasDerivAt C ((u s * Real.sin (s - τ) - deriv u s * Real.cos (s - τ)) -
      (u (s + τ) * Real.sin s - deriv u (s + τ) * Real.cos s)) s := fun s ↦
    (((hda_add (hda_u hu (s + τ))).mul (Real.hasDerivAt_cos s)).sub
      ((hda_u hu s).mul (hda_sub (Real.hasDerivAt_cos (s - τ))))).congr_deriv (by ring)
  have hdifC : ∀ s, delayDiffTerm sinVertGen linOsc1Lag τ u s -
      shiftPlus τ (delayDiffTerm sinVertGen linOsc1Lag τ u) s = deriv C s := fun s ↦ by
    rcases (linOsc1_sin_noether hu τ).2.1 s with ⟨hD, hDs⟩; rw [hD, hDs, (hC s).deriv]
  have hrel : ∀ s, linOsc1AltIntSin τ u s =
      delayNoetherCharge sinVertGen linOsc1Lag τ u s - A s + C s := fun s ↦ by
    simp [linOsc1AltIntSin_def, delayNoetherCharge_def, delayMomentumSum_linOsc1Lag, A, C]; ring
  have hV := vertical_alt_pos (X := sinVertGen) (A := A) (C := C) (I := linOsc1AltIntSin τ u)
    (contDiff_linOsc1Lag.of_le le_top) hu (fun _ _ ↦ rfl) contDiff1_sin_eta
    (fun s ↦ (hda_osc1_sin hu τ s).neg.differentiableAt) (fun s ↦ (hC s).differentiableAt)
    (fun s ↦ ((linOsc1_sin_noether hu τ).1 s).trans deriv.neg.symm) hdifC hrel
  have hmain : ∀ t, deriv (linOsc1AltIntSin τ u) t =
      -Real.sin t * elsgoltsCurve linOsc1Lag τ u t := fun t ↦ by simpa using hV.1 t
  exact ⟨hdifC, hrel, hmain,
    fun t hsin ↦ by rw [hmain t, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right hsin], hV.2⟩

/-- **Unconditional first integrals and `u(t + τ) + u(t - τ) = A sin t + B cos t` for
`linOsc1Lag`.** Via `noether_unconditional_first_integral`, both `linOsc1AltIntCos` and
`linOsc1AltIntSin` are constant on any convex `S` for **every** `C²` solution of
`elsgoltsCurve linOsc1Lag τ u t = 0`, with zero difference-integral restriction. -/
theorem linOsc1_alt_unconditional_first_integrals {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    (∀ t : ℝ, linOsc1AltIntCos τ u t * Real.sin t + linOsc1AltIntSin τ u t * Real.cos t =
      u (t + τ) + u (t - τ)) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve linOsc1Lag τ u t = 0) →
      ∃ A B : ℝ, (∀ t ∈ S, linOsc1AltIntCos τ u t = A) ∧
        (∀ t ∈ S, linOsc1AltIntSin τ u t = B) ∧
        ∀ t ∈ S, u (t + τ) + u (t - τ) = A * Real.sin t + B * Real.cos t) := by
  have hid : ∀ t : ℝ, linOsc1AltIntCos τ u t * Real.sin t + linOsc1AltIntSin τ u t * Real.cos t =
      u (t + τ) + u (t - τ) := fun t ↦ by
    rw [linOsc1AltIntCos_def, linOsc1AltIntSin_def]
    linear_combination (u (t + τ) + u (t - τ)) * Real.sin_sq_add_cos_sq t
  refine ⟨hid, fun hS hels ↦ ?_⟩
  obtain ⟨A, hA⟩ := (linOsc1_alt_cos_noether hu τ).2.2.2.2 hS hels
  obtain ⟨B, hB⟩ := (linOsc1_alt_sin_noether hu τ).2.2.2.2 hS hels
  exact ⟨A, B, hA, hB, fun t ht ↦ by rw [← hid t, hA t ht, hB t ht]⟩

/-! ### 3. Linear Oscillator 2 (`L = (u̇ + u̇⁻)² / 2 - (u + u⁻)² / 2`) -/

/-- First-order delay Lagrangian `L = (u̇ + u̇⁻)² / 2 - (u + u⁻)² / 2`. -/
noncomputable def linOsc2Lag (q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  (q.2.2.2.2.1 + q.2.2.2.2.2) ^ 2 / 2 - (q.2.2.1 + q.2.2.2.1) ^ 2 / 2
/-- Shifted two-delay DODE right-hand side `-(u''^{--} + 2 u''^- + u + 2 u^- + u^{--})`. -/
def linOsc2DodeRhs (z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -(z.1 + 2 * z.2.1 + z.2.2.2.2.2.2.1 + 2 * z.2.2.2.2.2.1 + z.2.2.2.2.2.2.2.1)
/-- Differential first integral `cos t (u̇⁺ + 2 u̇ + u̇⁻) + (u + u⁻)(sin t⁻ + sin t)`. -/
noncomputable def linOsc2IntCos (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos t * (deriv u (t + τ) + 2 * deriv u t + deriv u (t - τ)) +
    (u t + u (t - τ)) * (Real.sin (t - τ) + Real.sin t)
/-- Differential first integral `sin t (u̇⁺ + 2 u̇ + u̇⁻) - (u + u⁻)(cos t⁻ + cos t)`. -/
noncomputable def linOsc2IntSin (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin t * (deriv u (t + τ) + 2 * deriv u t + deriv u (t - τ)) -
    (u t + u (t - τ)) * (Real.cos (t - τ) + Real.cos t)
lemma linOsc2Lag_def (t tm u um v vm : ℝ) :
    linOsc2Lag (t, tm, u, um, v, vm) = (v + vm) ^ 2 / 2 - (u + um) ^ 2 / 2 := by rfl
lemma linOsc2DodeRhs_def (amm am vm v vmm um u umm t tm tmm : ℝ) :
    linOsc2DodeRhs (amm, am, vm, v, vmm, um, u, umm, t, tm, tmm) =
      -(amm + 2 * am + u + 2 * um + umm) := by rfl
lemma linOsc2IntCos_def (τ u t) : linOsc2IntCos τ u t = Real.cos t *
    (deriv u (t + τ) + 2 * deriv u t + deriv u (t - τ)) +
    (u t + u (t - τ)) * (Real.sin (t - τ) + Real.sin t) := by rfl
lemma linOsc2IntSin_def (τ u t) : linOsc2IntSin τ u t = Real.sin t *
    (deriv u (t + τ) + 2 * deriv u t + deriv u (t - τ)) -
    (u t + u (t - τ)) * (Real.cos (t - τ) + Real.cos t) := by rfl
@[simp] lemma linOsc2IntCos_zero (τ t) : linOsc2IntCos τ 0 t = 0 := by simp [linOsc2IntCos_def]
@[simp] lemma linOsc2IntSin_zero (τ t) : linOsc2IntSin τ 0 t = 0 := by simp [linOsc2IntSin_def]

section Osc2Helpers
private theorem contDiff_linOsc2Lag : ContDiff ℝ ⊤ linOsc2Lag := by unfold linOsc2Lag; fun_prop
private lemma linOsc2Lag_partials :
    lagPartialT linOsc2Lag = 0 ∧ lagPartialTm linOsc2Lag = 0 ∧
      lagPartialU linOsc2Lag = (fun q ↦ -(q.2.2.1 + q.2.2.2.1)) ∧
      lagPartialUm linOsc2Lag = (fun q ↦ -(q.2.2.1 + q.2.2.2.1)) ∧
      lagPartialV linOsc2Lag = (fun q ↦ q.2.2.2.2.1 + q.2.2.2.2.2) ∧
      lagPartialVm linOsc2Lag = (fun q ↦ q.2.2.2.2.1 + q.2.2.2.2.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext ⟨t, tm, u, um, v, vm⟩ <;>
    simp [lagPartialT_def, lagPartialTm_def, lagPartialU_def, lagPartialUm_def, lagPartialV_def,
      lagPartialVm_def, linOsc2Lag, add_comm u, add_comm v]
private lemma delayMomentumSum_linOsc2Lag (τ : ℝ) (u : ℝ → ℝ) :
    delayMomentumSum linOsc2Lag τ u =
      fun s ↦ deriv u (s + τ) + 2 * deriv u s + deriv u (s - τ) := by
  rcases linOsc2Lag_partials with ⟨_, _, _, _, hV, hVm⟩
  ext s; simp [delayMomentumSum_def, hV, hVm, delayJet1_def, add_sub_cancel_right]; ring
end Osc2Helpers

/-- **Elsgolts variational equation for `linOsc2Lag`.** For every `C²` curve `u : ℝ → ℝ`,
`elsgoltsCurve linOsc2Lag τ u t = -(u''(t + τ) + 2 u''(t) + u''(t - τ) + u(t + τ) + 2 u(t) +
u(t - τ))`, whose `-τ`-shift coincides with `u''(t) = linOsc2DodeRhs (twoDelayJet2 u τ t)`. -/
theorem elsgoltsCurve_linOsc2Lag {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ t : ℝ) :
    elsgoltsCurve linOsc2Lag τ u t = -(deriv (deriv u) (t + τ) + 2 * deriv (deriv u) t +
      deriv (deriv u) (t - τ) + u (t + τ) + 2 * u t + u (t - τ)) ∧
    (elsgoltsCurve linOsc2Lag τ u (t - τ) = 0 ↔
      deriv (deriv u) t = linOsc2DodeRhs (twoDelayJet2 u τ t)) := by
  rcases linOsc2Lag_partials with ⟨_, _, hU, hUm, _, _⟩
  have hels : ∀ s, elsgoltsCurve linOsc2Lag τ u s = -(deriv (deriv u) (s + τ) +
      2 * deriv (deriv u) s + deriv (deriv u) (s - τ) + u (s + τ) + 2 * u s + u (s - τ)) := by
    intro s; have hms : HasDerivAt (delayMomentumSum linOsc2Lag τ u)
        (deriv (deriv u) (s + τ) + 2 * deriv (deriv u) s + deriv (deriv u) (s - τ)) s := by
      rw [delayMomentumSum_linOsc2Lag]
      exact ((hda_add (hda_du hu (s + τ))).add ((hda_du hu s).const_mul 2)).add
        (hda_sub (hda_du hu (s - τ)))
    simp [elsgoltsCurve_def, hU, hUm, hms.deriv, delayJet1_def, add_sub_cancel_right]; ring
  refine ⟨hels t, ?_⟩; rw [hels (t - τ), twoDelayJet2_def, linOsc2DodeRhs_def, sub_add_cancel,
    show t - τ - τ = t - 2 * τ by ring]
  constructor <;> intro h <;> linarith

/-- Nondegeneracy (`IsGenuineTwoDelayDode`) and invariance of `linOsc2DodeRhs` under both
`cosVertGen` and `sinVertGen`. -/
theorem linOsc2DodeRhs_genuine_and_symmetries (τ : ℝ) :
    IsGenuineTwoDelayDode linOsc2DodeRhs ∧ cosVertGen.IsTwoDelayDodeSymmetry τ linOsc2DodeRhs ∧
      sinVertGen.IsTwoDelayDodeSymmetry τ linOsc2DodeRhs :=
  harmonic_dode_genuine_and_symm 2 τ (by ext ⟨_, _, _, _, _, _, _, _, _, _, _⟩; rfl)

/-- **Divergent invariance, difference flux, differential first integral `linOsc2IntCos`, convex
conservation, and Elsgolts equivalence for `cosVertGen` on `linOsc2Lag`.** -/
theorem linOsc2_cos_noether {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    (∀ t, cosVertGen.delayLagInvarianceExpr linOsc2Lag (delayJet1 u τ t) =
      -deriv (fun s ↦ (u s + u (s - τ)) * (Real.sin s + Real.sin (s - τ))) t) ∧
    (∀ t, delayDiffTerm cosVertGen linOsc2Lag τ u t = -((u t + u (t - τ)) * Real.cos (t - τ) +
        (deriv u t + deriv u (t - τ)) * Real.sin (t - τ)) ∧
      shiftPlus τ (delayDiffTerm cosVertGen linOsc2Lag τ u) t =
        -((u (t + τ) + u t) * Real.cos t + (deriv u (t + τ) + deriv u t) * Real.sin t)) ∧
    (∀ t, linOsc2IntCos τ u t = delayNoetherCharge cosVertGen linOsc2Lag τ u t -
      (-((u t + u (t - τ)) * (Real.sin t + Real.sin (t - τ))))) ∧
    (∀ t, deriv (linOsc2IntCos τ u) t = -Real.cos t * elsgoltsCurve linOsc2Lag τ u t +
      (((u t + u (t - τ)) * Real.cos (t - τ) + (deriv u t + deriv u (t - τ)) * Real.sin (t - τ)) -
        ((u (t + τ) + u t) * Real.cos t + (deriv u (t + τ) + deriv u t) * Real.sin t))) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve linOsc2Lag τ u t = 0) →
      (∀ t ∈ S, (u t + u (t - τ)) * Real.cos (t - τ) + (deriv u t + deriv u (t - τ)) *
        Real.sin (t - τ) = (u t + u (t + τ)) * Real.cos t + (deriv u t + deriv u (t + τ)) *
          Real.sin t) → ∃ A₀ : ℝ, ∀ t ∈ S, linOsc2IntCos τ u t = A₀) ∧
    (∀ t, Real.cos t ≠ 0 → (u t + u (t - τ)) * Real.cos (t - τ) +
        (deriv u t + deriv u (t - τ)) * Real.sin (t - τ) =
          (u t + u (t + τ)) * Real.cos t + (deriv u t + deriv u (t + τ)) * Real.sin t →
      (deriv (linOsc2IntCos τ u) t = 0 ↔ elsgoltsCurve linOsc2Lag τ u t = 0)) := by
  rcases linOsc2Lag_partials with ⟨hT, hTm, hU, hUm, hV, hVm⟩
  let A : ℝ → ℝ := fun s ↦ -((u s + u (s - τ)) * (Real.sin s + Real.sin (s - τ)))
  have hda : ∀ s, HasDerivAt (fun r ↦ (u r + u (r - τ)) * (Real.sin r + Real.sin (r - τ)))
      ((deriv u s + deriv u (s - τ)) * (Real.sin s + Real.sin (s - τ)) +
        (u s + u (s - τ)) * (Real.cos s + Real.cos (s - τ))) s := fun s ↦
    ((hda_u hu s).add (hda_sub (hda_u hu (s - τ)))).mul
      ((Real.hasDerivAt_sin s).add (hda_sub (Real.hasDerivAt_sin (s - τ))))
  have hdiv0 : ∀ s, cosVertGen.delayLagInvarianceExpr linOsc2Lag (delayJet1 u τ s) =
      -deriv (fun r ↦ (u r + u (r - τ)) * (Real.sin r + Real.sin (r - τ))) s := fun s ↦ by
    rw [(hda s).deriv, PlanarVectorField.delayLagInvarianceExpr_def,
      PlanarVectorField.prolongDelayLag_def, delayJet1_def, hT, hTm, hU, hUm, hV, hVm,
      cosVertGen_prolong1, cosVertGen_prolong1, planarTotalDeriv1_def]; simp; ring
  have hD : ∀ s, delayDiffTerm cosVertGen linOsc2Lag τ u s =
      -((u s + u (s - τ)) * Real.cos (s - τ) +
        (deriv u s + deriv u (s - τ)) * Real.sin (s - τ)) := fun s ↦ by
    rw [delayDiffTerm_def, hTm, hUm, hVm, cosVertGen_prolong1, delayJet1_def]; simp; ring
  have hrel : ∀ s, linOsc2IntCos τ u s =
      delayNoetherCharge cosVertGen linOsc2Lag τ u s - A s := fun s ↦ by
    rw [linOsc2IntCos_def, delayNoetherCharge_def, delayMomentumSum_linOsc2Lag]
    simp only [A, cosVertGen_xi, cosVertGen_eta]; ring
  have hP := vertical_noether_pos (X := cosVertGen) (A := A)
    (fun s ↦ -((u (s + τ) + u s) * Real.cos s + (deriv u (s + τ) + deriv u s) * Real.sin s))
    (I := linOsc2IntCos τ u) (contDiff_linOsc2Lag.of_le le_top) hu (fun _ _ ↦ rfl)
    contDiff1_cos_eta (fun s ↦ (hda s).neg.differentiableAt)
    (fun s ↦ (hdiv0 s).trans deriv.neg.symm) hD (fun s ↦ by simp [add_sub_cancel_right]) hrel
  exact ⟨hdiv0, hP.1, hrel, fun t ↦ by rw [hP.2.1 t, cosVertGen_eta]; ring,
    fun hS hels hd ↦ hP.2.2.1 hS hels fun s hs ↦ by linarith [hd s hs],
    fun t hcos hd ↦ hP.2.2.2 t hcos (by linarith)⟩

/-- **Divergent invariance, difference flux, differential first integral `linOsc2IntSin`, convex
conservation, and Elsgolts equivalence for `sinVertGen` on `linOsc2Lag`.** -/
theorem linOsc2_sin_noether {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (τ : ℝ) :
    (∀ t, sinVertGen.delayLagInvarianceExpr linOsc2Lag (delayJet1 u τ t) =
      deriv (fun s ↦ (u s + u (s - τ)) * (Real.cos s + Real.cos (s - τ))) t) ∧
    (∀ t, delayDiffTerm sinVertGen linOsc2Lag τ u t = -Real.sin (t - τ) * (u (t - τ) + u t) +
        Real.cos (t - τ) * (deriv u t + deriv u (t - τ)) ∧
      shiftPlus τ (delayDiffTerm sinVertGen linOsc2Lag τ u) t =
        -Real.sin t * (u t + u (t + τ)) + Real.cos t * (deriv u (t + τ) + deriv u t)) ∧
    (∀ t, linOsc2IntSin τ u t = delayNoetherCharge sinVertGen linOsc2Lag τ u t -
      (u t + u (t - τ)) * (Real.cos t + Real.cos (t - τ))) ∧
    (∀ t, deriv (linOsc2IntSin τ u) t = -Real.sin t * elsgoltsCurve linOsc2Lag τ u t -
      ((-Real.sin (t - τ) * (u (t - τ) + u t) +
          Real.cos (t - τ) * (deriv u t + deriv u (t - τ))) -
        (-Real.sin t * (u t + u (t + τ)) + Real.cos t * (deriv u (t + τ) + deriv u t)))) ∧
    (∀ {S : Set ℝ}, Convex ℝ S → (∀ t ∈ S, elsgoltsCurve linOsc2Lag τ u t = 0) →
      (∀ t ∈ S, -Real.sin (t - τ) * (u (t - τ) + u t) + Real.cos (t - τ) *
        (deriv u t + deriv u (t - τ)) = -Real.sin t * (u (t + τ) + u t) + Real.cos t *
          (deriv u t + deriv u (t + τ))) → ∃ B₀ : ℝ, ∀ t ∈ S, linOsc2IntSin τ u t = B₀) ∧
    (∀ t, Real.sin t ≠ 0 → -Real.sin (t - τ) * (u (t - τ) + u t) +
        Real.cos (t - τ) * (deriv u t + deriv u (t - τ)) =
          -Real.sin t * (u (t + τ) + u t) + Real.cos t * (deriv u t + deriv u (t + τ)) →
      (deriv (linOsc2IntSin τ u) t = 0 ↔ elsgoltsCurve linOsc2Lag τ u t = 0)) := by
  rcases linOsc2Lag_partials with ⟨hT, hTm, hU, hUm, hV, hVm⟩
  let A : ℝ → ℝ := fun s ↦ (u s + u (s - τ)) * (Real.cos s + Real.cos (s - τ))
  have hda : ∀ s, HasDerivAt A ((deriv u s + deriv u (s - τ)) * (Real.cos s + Real.cos (s - τ)) +
      (u s + u (s - τ)) * (-Real.sin s + -Real.sin (s - τ))) s := fun s ↦
    ((hda_u hu s).add (hda_sub (hda_u hu (s - τ)))).mul
      ((Real.hasDerivAt_cos s).add (hda_sub (Real.hasDerivAt_cos (s - τ))))
  have hdiv : ∀ s, sinVertGen.delayLagInvarianceExpr linOsc2Lag (delayJet1 u τ s) =
      deriv A s := fun s ↦ by
    rw [(hda s).deriv, PlanarVectorField.delayLagInvarianceExpr_def,
      PlanarVectorField.prolongDelayLag_def, delayJet1_def, hT, hTm, hU, hUm, hV, hVm,
      sinVertGen_prolong1, sinVertGen_prolong1, planarTotalDeriv1_def]; simp; ring
  have hD : ∀ s, delayDiffTerm sinVertGen linOsc2Lag τ u s = -Real.sin (s - τ) *
      (u (s - τ) + u s) + Real.cos (s - τ) * (deriv u s + deriv u (s - τ)) := fun s ↦ by
    rw [delayDiffTerm_def, hTm, hUm, hVm, sinVertGen_prolong1, delayJet1_def]; simp; ring
  have hrel : ∀ s, linOsc2IntSin τ u s =
      delayNoetherCharge sinVertGen linOsc2Lag τ u s - A s := fun s ↦ by
    rw [linOsc2IntSin_def, delayNoetherCharge_def, delayMomentumSum_linOsc2Lag]
    simp only [A, sinVertGen_xi, sinVertGen_eta]; ring
  have hP := vertical_noether_pos (X := sinVertGen) (A := A)
    (fun s ↦ -Real.sin s * (u s + u (s + τ)) + Real.cos s * (deriv u (s + τ) + deriv u s))
    (I := linOsc2IntSin τ u) (contDiff_linOsc2Lag.of_le le_top) hu (fun _ _ ↦ rfl)
    contDiff1_sin_eta (fun s ↦ (hda s).differentiableAt) hdiv hD
    (fun s ↦ by simp [add_sub_cancel_right]) hrel
  exact ⟨hdiv, hP.1, hrel, hP.2.1,
    fun hS hels hd ↦ hP.2.2.1 hS hels fun s hs ↦ by linarith [hd s hs],
    fun t hsin hd ↦ hP.2.2.2 t hsin (by linarith)⟩

/-- **Combined algebraic relation eliminating derivatives between `linOsc2IntCos` and
`linOsc2IntSin`.** -/
theorem linOsc2_combined_algebraic_relation (τ : ℝ) (u : ℝ → ℝ) :
    (∀ t : ℝ, linOsc2IntCos τ u t * Real.sin t - linOsc2IntSin τ u t * Real.cos t =
      (u t + u (t - τ)) * (1 + Real.cos τ)) ∧
    (∀ {S : Set ℝ} {A B : ℝ}, (∀ t ∈ S, linOsc2IntCos τ u t = A) →
      (∀ t ∈ S, linOsc2IntSin τ u t = B) →
      ∀ t ∈ S, (u t + u (t - τ)) * (1 + Real.cos τ) = A * Real.sin t - B * Real.cos t) := by
  have hid : ∀ t : ℝ, linOsc2IntCos τ u t * Real.sin t - linOsc2IntSin τ u t * Real.cos t =
      (u t + u (t - τ)) * (1 + Real.cos τ) := fun t ↦ by
    rw [linOsc2IntCos_def, linOsc2IntSin_def, Real.sin_sub, Real.cos_sub]
    linear_combination (u t + u (t - τ)) * (1 + Real.cos τ) * Real.sin_sq_add_cos_sq t
  exact ⟨hid, fun hA hB t ht ↦ by rw [← hid t, hA t ht, hB t ht]⟩

/-- **Harmonic oscillating solution and constant relations for `linOsc2Lag`.** Every `oscSol α β`
solves `elsgoltsCurve linOsc2Lag τ (oscSol α β) t = 0` and satisfies
`(oscSol α β t + oscSol α β (t - τ)) * (1 + cos τ) = A * sin t - B * cos t` with
`A = (α + α cos τ + β sin τ) * (1 + cos τ)` and `-B = (β + β cos τ - α sin τ) * (1 + cos τ)`. -/
theorem oscSol_elsgolts_linOsc2_and_constants (α β τ t : ℝ) :
    elsgoltsCurve linOsc2Lag τ (oscSol α β) t = 0 ∧
    IsTwoDelayDodeSolutionOn linOsc2DodeRhs τ univ (oscSol α β) ∧
    (oscSol α β t + oscSol α β (t - τ)) * (1 + Real.cos τ) =
      ((α + α * Real.cos τ + β * Real.sin τ) * (1 + Real.cos τ)) * Real.sin t -
        (-((β + β * Real.cos τ - α * Real.sin τ) * (1 + Real.cos τ))) * Real.cos t := by
  have hu2 : ContDiff ℝ 2 (oscSol α β) := (contDiff_oscSol α β).of_le le_top
  have hels : ∀ s, elsgoltsCurve linOsc2Lag τ (oscSol α β) s = 0 := fun s ↦ by
    rw [(elsgoltsCurve_linOsc2Lag hu2 τ s).1, deriv2_oscSol]; ring
  refine ⟨hels t, fun s _ ↦ (elsgoltsCurve_linOsc2Lag hu2 τ s).2.mp (hels (s - τ)), ?_⟩
  rw [oscSol_def, oscSol_def, Real.sin_sub, Real.cos_sub]; ring

end Papers.arxiv_2302_05589
