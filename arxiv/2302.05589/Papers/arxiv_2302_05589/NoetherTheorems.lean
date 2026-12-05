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

public import Papers.arxiv_2302_05589.VariationalEquations

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Differential and Difference First Integrals and the Delay Noether Theorem

Differential and difference first integrals for second-order two-delay DODEs, the variable-delay
chain rule, the Noether-type operator identity on jet coordinates and curves, the delay Noether
theorem for local extremal equations, divergence generalizations, vertical and horizontal
corollaries, and disproofs and repairs of the two first-integral discrepancies
in `arXiv:2302.05589v1` under standard Lean axioms.

## Main declarations
- **Section 6**: `IsDiffFirstIntegralOn`, `IsDodeDiffFirstIntegralOn`, `triJet1Gen`,
  `hasDerivAt_triJet1_general_delays`, `hasDerivAt_triJet1_of_delay_conditions`,
  `delay_conditions_const_shifts`, `isDiffFirstIntegralOn_of_triTotalDerivBar_eq_zero`,
  `isDiffFirstIntegralOn_iff_triTotalDerivBar_eq_zero`,
  `isDodeDiffFirstIntegralOn_univ_of_triTotalDerivBar_eq_zero`, `twoPointJet2`,
  `IsDifferenceFirstIntegralOn`, `exists_contDiff_periodic_not_const`,
  `example61_diffFirstIntegral`, `example61_repairedDiffIntegral`,
  `example61_repairedDiffIntegral_nonconst`,
  `exists_example61_printedDiffIntegral_not_differenceFirstIntegral`.
- **Section 7**: `delayNoetherChargeTri`, `noether_operator_identity_jet`,
  `noether_operator_identity_curve`, `noether_operator_identity_curve_of_contDiff`,
  `delay_noether_deriv_eq_zero_at`, `delay_noether_const_on_at`, `delay_noether_deriv_eq_zero`,
  `delay_noether_isDiffFirstIntegralOn`, `noether_combined_divergence_invariance_at`,
  `noether_divergence_invariance_at`, `noether_divergence_invariance`,
  `noether_diff_divergence_invariance_at`, `noether_diff_term_total_deriv_at`,
  `noether_unconditional_first_integral`, `noether_vertical_elsgolts_at`,
  `noether_vertical_elsgolts`, `secondSpecialNoetherPrinted`, `noether_temporal_horiz_at`,
  `noether_temporal_horiz`, `exists_secondSpecialNoetherPrinted_not_conserved`.

All results are proved under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2302.05589v1`)
- `\label{differential_first_integral}`, `\label{1}`: `IsDiffFirstIntegralOn`,
  `IsDodeDiffFirstIntegralOn`, `example61_diffFirstIntegral`.
- `\label{differentiation}`, `\label{delay_conditions}`: `triJet1Gen`,
  `hasDerivAt_triJet1_general_delays`, `hasDerivAt_triJet1_of_delay_conditions`,
  `delay_conditions_const_shifts`, `isDiffFirstIntegralOn_of_triTotalDerivBar_eq_zero`,
  `isDiffFirstIntegralOn_iff_triTotalDerivBar_eq_zero`.
- `\label{deference_first_integral}`: `twoPointJet2`, `IsDifferenceFirstIntegralOn`,
  `exists_contDiff_periodic_not_const`, `example61_repairedDiffIntegral`,
  `exists_example61_printedDiffIntegral_not_differenceFirstIntegral`.
- `\label{lem_D3}`, `\label{identity1}`: `delayNoetherChargeTri`, `noether_operator_identity_jet`,
  `noether_operator_identity_curve`, `noether_operator_identity_curve_of_contDiff`.
- `\label{thm_D3}`, `\label{differInt}`: `delay_noether_deriv_eq_zero_at`,
  `delay_noether_const_on_at`, `delay_noether_deriv_eq_zero`, `delay_noether_isDiffFirstIntegralOn`.
- `\label{dif21}`: `noether_combined_divergence_invariance_at`, `noether_divergence_invariance_at`,
  `noether_divergence_invariance`, `noether_diff_divergence_invariance_at`,
  `noether_diff_term_total_deriv_at`, `noether_unconditional_first_integral`.
- `\label{a1}`, `\label{differInt3}`: `noether_vertical_elsgolts_at`,
  `noether_vertical_elsgolts`.
- `\label{b1}`, `\label{differInt5}`: `secondSpecialNoetherPrinted`,
  `exists_secondSpecialNoetherPrinted_not_conserved`, `noether_temporal_horiz_at`,
  `noether_temporal_horiz`.

## Formalization notes
- **Note 2 (`u''⁺ = u''⁻`, lines 972–985)**: `J_printed = u'' - u''⁻` fails `(S₊ - 1) J = 0` on
  `τ = π, u = cos` (`(S₊ - 1) J_printed (0) = 4 ≠ 0`,
  `exists_example61_printedDiffIntegral_not_differenceFirstIntegral`); `J_repaired = u'' + u''⁻`
  satisfies `(S₊ - 1) J_repaired = 0`, while `(S₊ + 1) J_printed = 0` and `(S_{2τ,+} - 1) J_printed
  = 0` (`example61_repairedDiffIntegral`).
- **Sign convention note (Section 7, Consequence 2, lines 1135–1139)**: Moving `(S₊ - 1) B =
  -(1 - S₊) B` across `=` into `(1 - S₊) delayDiffTerm` gives `(1 - S₊)(delayDiffTerm + B)`, whereas
  `(1 - S₊) B` gives `(1 - S₊)(delayDiffTerm - B)` (`noether_diff_divergence_invariance_at`).
- **Note 3 (`\label{b1}`, lines 1205–1236)**: For `η = 0`, `\label{b1}` prints `+ u̇ ξ` instead
  of `- u̇ ξ` from `\label{differC}`; on `L = u u⁻ - u̇ u̇⁻`, `X = ∂_t`, `τ = π`, `u = cos`, all
  hypotheses hold yet `deriv (secondSpecialNoetherPrinted ...) (π / 4) = 4 ≠ 0`
  (`exists_secondSpecialNoetherPrinted_not_conserved`), whereas `- u̇ ξ` is conserved
  (`noether_temporal_horiz_at`, `noether_temporal_horiz`).
-/

@[expose] public section

open Filter Manifold Set Topology
open scoped ContDiff

namespace Papers.arxiv_2302_05589

section PrivateHelpers
private abbrev TriJet := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private abbrev DelayJet := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
private theorem contDiff_deriv_of_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num] at hu; exact (contDiff_succ_iff_deriv.mp hu).2.2
private theorem exists_const_of_convex_hasDerivAt_zero {S : Set ℝ} (hS : Convex ℝ S)
    {g : ℝ → ℝ} (hg : ∀ t ∈ S, HasDerivAt g 0 t) : ∃ A₀ : ℝ, ∀ t ∈ S, g t = A₀ := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun _ h ↦ h.elim⟩
  · refine ⟨g t₀, fun t ht ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ?_)⟩
    have hle := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f' := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ (hg s hs).hasDerivWithinAt) (fun _ _ ↦ by simp) ht₀ ht
    simpa using hle
private lemma hda_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E} {g : ℝ → F} {df : E} {dg : F} {t : ℝ}
    (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s ↦ (f s, g s)) (df, dg) t := hf.prodMk hg
private theorem slice_deriv_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {γ : ℝ → E} {q e : E} {s : ℝ} (hF : DifferentiableAt ℝ F q)
    (hγ : HasDerivAt γ e s) (hq : γ s = q) : deriv (fun r ↦ F (γ r)) s = fderiv ℝ F q e :=
  (hF.hasFDerivAt.comp_hasDerivAt_of_eq s hγ hq.symm).deriv
private lemma hc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : ℝ) (c : F) :
    HasDerivAt (fun _ : ℝ ↦ c) 0 x := hasDerivAt_const x c
private theorem fderiv_triJet_eq {I : TriJet → ℝ} {tp t tm u_p u um vp v vm : ℝ}
    (hI : DifferentiableAt ℝ I (tp, t, tm, u_p, u, um, vp, v, vm))
    (δtp δt δtm δup δu δum δvp δv δvm : ℝ) :
    fderiv ℝ I (tp, t, tm, u_p, u, um, vp, v, vm) (δtp, δt, δtm, δup, δu, δum, δvp, δv, δvm) =
      deriv (fun s ↦ I (s, t, tm, u_p, u, um, vp, v, vm)) tp * δtp +
      deriv (fun s ↦ I (tp, s, tm, u_p, u, um, vp, v, vm)) t * δt +
      deriv (fun s ↦ I (tp, t, s, u_p, u, um, vp, v, vm)) tm * δtm +
      deriv (fun s ↦ I (tp, t, tm, s, u, um, vp, v, vm)) u_p * δup +
      deriv (fun s ↦ I (tp, t, tm, u_p, s, um, vp, v, vm)) u * δu +
      deriv (fun s ↦ I (tp, t, tm, u_p, u, s, vp, v, vm)) um * δum +
      deriv (fun s ↦ I (tp, t, tm, u_p, u, um, s, v, vm)) vp * δvp +
      deriv (fun s ↦ I (tp, t, tm, u_p, u, um, vp, s, vm)) v * δv +
      deriv (fun s ↦ I (tp, t, tm, u_p, u, um, vp, v, s)) vm * δvm := by
  let q : TriJet := (tp, t, tm, u_p, u, um, vp, v, vm)
  have hd : (δtp, δt, δtm, δup, δu, δum, δvp, δv, δvm) =
      δtp • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
      δt • (0, (1 : ℝ), 0, 0, 0, 0, 0, 0, 0) + δtm • (0, 0, (1 : ℝ), 0, 0, 0, 0, 0, 0) +
      δup • (0, 0, 0, (1 : ℝ), 0, 0, 0, 0, 0) + δu • (0, 0, 0, 0, (1 : ℝ), 0, 0, 0, 0) +
      δum • (0, 0, 0, 0, 0, (1 : ℝ), 0, 0, 0) + δvp • (0, 0, 0, 0, 0, 0, (1 : ℝ), 0, 0) +
      δv • (0, 0, 0, 0, 0, 0, 0, (1 : ℝ), 0) + δvm • (0, 0, 0, 0, 0, 0, 0, 0, (1 : ℝ)) := by
    ext <;> simp
  have e1 := slice_deriv_eq_fderiv hI
    (hda_prod (hasDerivAt_id tp) (hc tp (t, tm, u_p, u, um, vp, v, vm))) rfl
  have e2 := slice_deriv_eq_fderiv hI
    (hda_prod (hc t tp) (hda_prod (hasDerivAt_id t) (hc t (tm, u_p, u, um, vp, v, vm)))) rfl
  have e3 := slice_deriv_eq_fderiv hI (hda_prod (hc tm tp)
    (hda_prod (hc tm t) (hda_prod (hasDerivAt_id tm) (hc tm (u_p, u, um, vp, v, vm))))) rfl
  have e4 := slice_deriv_eq_fderiv hI (hda_prod (hc u_p tp) (hda_prod (hc u_p t)
    (hda_prod (hc u_p tm) (hda_prod (hasDerivAt_id u_p) (hc u_p (u, um, vp, v, vm)))))) rfl
  have e5 := slice_deriv_eq_fderiv hI (hda_prod (hc u tp) (hda_prod (hc u t) (hda_prod (hc u tm)
    (hda_prod (hc u u_p) (hda_prod (hasDerivAt_id u) (hc u (um, vp, v, vm))))))) rfl
  have e6 := slice_deriv_eq_fderiv hI (hda_prod (hc um tp) (hda_prod (hc um t) (hda_prod (hc um tm)
    (hda_prod (hc um u_p) (hda_prod (hc um u) (hda_prod (hasDerivAt_id um)
      (hc um (vp, v, vm)))))))) rfl
  have e7 := slice_deriv_eq_fderiv hI (hda_prod (hc vp tp) (hda_prod (hc vp t) (hda_prod (hc vp tm)
    (hda_prod (hc vp u_p) (hda_prod (hc vp u) (hda_prod (hc vp um)
      (hda_prod (hasDerivAt_id vp) (hc vp (v, vm))))))))) rfl
  have e8 := slice_deriv_eq_fderiv hI (hda_prod (hc v tp) (hda_prod (hc v t) (hda_prod (hc v tm)
    (hda_prod (hc v u_p) (hda_prod (hc v u) (hda_prod (hc v um)
      (hda_prod (hc v vp) (hda_prod (hasDerivAt_id v) (hc v vm))))))))) rfl
  have e9 := slice_deriv_eq_fderiv hI (hda_prod (hc vm tp) (hda_prod (hc vm t) (hda_prod (hc vm tm)
    (hda_prod (hc vm u_p) (hda_prod (hc vm u) (hda_prod (hc vm um)
      (hda_prod (hc vm vp) (hda_prod (hc vm v) (hasDerivAt_id vm))))))))) rfl
  change fderiv ℝ I q (δtp, δt, δtm, δup, δu, δum, δvp, δv, δvm) = _; conv_lhs => rw [hd]
  rw [map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  erw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9]; dsimp only [id_eq]; ring

private theorem triTotalDerivBar_eq_fderiv {I : TriJet → ℝ} {tp t tm u_p u um vp v vm : ℝ}
    (hI : DifferentiableAt ℝ I (tp, t, tm, u_p, u, um, vp, v, vm)) (ap a am : ℝ) :
    triTotalDerivBar I (tp, t, tm, u_p, u, um, vp, v, vm) ap a am =
      fderiv ℝ I (tp, t, tm, u_p, u, um, vp, v, vm) (1, 1, 1, vp, v, vm, ap, a, am) := by
  rw [fderiv_triJet_eq hI, triTotalDerivBar_def, triTotalDerivMinus_def, triTotalDerivCurr_def,
    triTotalDerivPlus_def]; ring

private theorem hasDerivAt_delayLag_ray {G : DelayJet → ℝ} {t tm u um v vm a am : ℝ}
    (hG : DifferentiableAt ℝ G (t, tm, u, um, v, vm)) :
    HasDerivAt (fun s : ℝ ↦ G (t + s, tm + s, u + s * v, um + s * vm, v + s * a, vm + s * am))
      (delayTotalDeriv G (t, tm, u, um, v, vm) a am) 0 := by
  have hd_aff : ∀ c d : ℝ, HasDerivAt (fun s : ℝ ↦ c + s * d) d 0 := fun c d ↦
    (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c).congr_deriv (one_mul d)
  have hd_one : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ c + s) 1 0 := fun c ↦
    (hasDerivAt_id (0 : ℝ)).const_add c
  have hqs : HasDerivAt
      (fun s : ℝ ↦ (t + s, tm + s, u + s * v, um + s * vm, v + s * a, vm + s * am))
      (1, 1, v, vm, a, am) 0 := (hd_one t).prodMk ((hd_one tm).prodMk
    ((hd_aff u v).prodMk ((hd_aff um vm).prodMk ((hd_aff v a).prodMk (hd_aff vm am)))))
  refine (hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hqs (by simp)).congr_deriv ?_
  rw [fderiv_delayLag_eq hG, delayTotalDeriv_def, delayTotalDerivCurr_def,
    delayTotalDerivMinus_def]; ring

private lemma deriv_cos_eq : deriv Real.cos = fun s ↦ -Real.sin s :=
  funext fun s ↦ (Real.hasDerivAt_cos s).deriv

private lemma deriv_deriv_cos_eq : deriv (deriv Real.cos) = fun s ↦ -Real.cos s := by
  rw [deriv_cos_eq]; ext s; exact (Real.hasDerivAt_sin s).neg.deriv

private lemma hasDerivAt_sin_sq (t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * Real.sin t * Real.cos t) t :=
  (((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)).congr_deriv
    (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ pow_two (Real.sin s))
end PrivateHelpers

/-! ### 1. Differential First Integrals and Variable-Delay Chain Rule -/

/-- Differential first integral predicate on `S` for `Sol`. -/
def IsDiffFirstIntegralOn (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (τ : ℝ) (S : Set ℝ) (Sol : (ℝ → ℝ) → Prop) : Prop :=
  ∀ u, Sol u → ∃ A₀ : ℝ, ∀ t ∈ S, I (triJet1 u τ t) = A₀
@[simp, grind =] lemma isDiffFirstIntegralOn_iff
    (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (S : Set ℝ) (Sol : (ℝ → ℝ) → Prop) :
    IsDiffFirstIntegralOn I τ S Sol ↔ ∀ u, Sol u → ∃ A₀ : ℝ, ∀ t ∈ S, I (triJet1 u τ t) = A₀ :=
  Iff.rfl

/-- Specialization of `IsDiffFirstIntegralOn` to `C²` solutions of `IsTwoDelayDodeSolutionOn F τ
S`. -/
def IsDodeDiffFirstIntegralOn (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (S : Set ℝ) : Prop :=
  IsDiffFirstIntegralOn I τ S (fun u ↦ ContDiff ℝ 2 u ∧ IsTwoDelayDodeSolutionOn F τ S u)
@[simp, grind =] lemma isDodeDiffFirstIntegralOn_iff
    (I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (S : Set ℝ) :
    IsDodeDiffFirstIntegralOn I F τ S ↔ ∀ u, ContDiff ℝ 2 u → IsTwoDelayDodeSolutionOn F τ S u →
      ∃ A₀ : ℝ, ∀ t ∈ S, I (triJet1 u τ t) = A₀ := by simp [IsDodeDiffFirstIntegralOn]

/-- Variable-delay 3-point 1-jet along shifted-time maps `τp, τm`. -/
noncomputable def triJet1Gen (u τp τm : ℝ → ℝ) (t : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (τp t, t, τm t, u (τp t), u t, u (τm t), deriv u (τp t), deriv u t, deriv u (τm t))
lemma triJet1Gen_def (u τp τm : ℝ → ℝ) (t : ℝ) : triJet1Gen u τp τm t =
    (τp t, t, τm t, u (τp t), u t, u (τm t), deriv u (τp t), deriv u t, deriv u (τm t)) := rfl
@[simp] lemma triJet1Gen_const_shifts (u : ℝ → ℝ) (τ t : ℝ) :
    triJet1Gen u (fun s ↦ s + τ) (fun s ↦ s - τ) t = triJet1 u τ t := rfl

/-- **General variable-delay chain rule.** Differentiating `I` along `(τp(s), s, τm(s))` yields
`(D⁺ I) · τp'(t) + D I + (D⁻ I) · τm'(t)`. -/
theorem hasDerivAt_triJet1_general_delays
    {I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u τp τm : ℝ → ℝ} {dtp dtm t : ℝ}
    (hI : DifferentiableAt ℝ I (triJet1Gen u τp τm t))
    (hτp : HasDerivAt τp dtp t) (hτm : HasDerivAt τm dtm t)
    (hup : DifferentiableAt ℝ u (τp t)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (τm t)) (hvp : DifferentiableAt ℝ (deriv u) (τp t))
    (hv : DifferentiableAt ℝ (deriv u) t) (hvm : DifferentiableAt ℝ (deriv u) (τm t)) :
    HasDerivAt (fun s ↦ I (triJet1Gen u τp τm s))
      (triTotalDerivPlus I (triJet1Gen u τp τm t) (deriv (deriv u) (τp t)) * dtp +
        triTotalDerivCurr I (triJet1Gen u τp τm t) (deriv (deriv u) t) +
        triTotalDerivMinus I (triJet1Gen u τp τm t) (deriv (deriv u) (τm t)) * dtm) t := by
  have hjet : HasDerivAt (fun s ↦ triJet1Gen u τp τm s)
      (dtp, 1, dtm, deriv u (τp t) * dtp, deriv u t, deriv u (τm t) * dtm,
        deriv (deriv u) (τp t) * dtp, deriv (deriv u) t, deriv (deriv u) (τm t) * dtm) t :=
    hτp.prodMk ((hasDerivAt_id t).prodMk (hτm.prodMk ((hup.hasDerivAt.comp t hτp).prodMk
      (hu.hasDerivAt.prodMk ((hum.hasDerivAt.comp t hτm).prodMk ((hvp.hasDerivAt.comp t hτp).prodMk
        (hv.hasDerivAt.prodMk (hvm.hasDerivAt.comp t hτm))))))))
  refine (hI.hasFDerivAt.comp_hasDerivAt t hjet).congr_deriv ?_
  rw [triJet1Gen_def] at hI ⊢
  rw [fderiv_triJet_eq hI, triTotalDerivPlus_def, triTotalDerivCurr_def, triTotalDerivMinus_def]
  ring

/-- **Reduction under unit-rate delay conditions `dt⁺/dt = 1, dt⁻/dt = 1`.** -/
theorem hasDerivAt_triJet1_of_delay_conditions
    {I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u τp τm : ℝ → ℝ} {t : ℝ}
    (hI : DifferentiableAt ℝ I (triJet1Gen u τp τm t))
    (hτp : HasDerivAt τp 1 t) (hτm : HasDerivAt τm 1 t)
    (hup : DifferentiableAt ℝ u (τp t)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (τm t)) (hvp : DifferentiableAt ℝ (deriv u) (τp t))
    (hv : DifferentiableAt ℝ (deriv u) t) (hvm : DifferentiableAt ℝ (deriv u) (τm t)) :
    HasDerivAt (fun s ↦ I (triJet1Gen u τp τm s))
      (triTotalDerivBar I (triJet1Gen u τp τm t)
        (deriv (deriv u) (τp t)) (deriv (deriv u) t) (deriv (deriv u) (τm t))) t := by
  refine (hasDerivAt_triJet1_general_delays hI hτp hτm hup hu hum hvp hv hvm).congr_deriv ?_
  rw [triTotalDerivBar_def]; ring

/-- **Integration of unit-rate shift conditions `τp' = 1, τm' = 1` on convex intervals.** -/
theorem delay_conditions_const_shifts {S : Set ℝ} (hS : Convex ℝ S) {τp τm : ℝ → ℝ}
    (hcond : ∀ t ∈ S, HasDerivAt τp 1 t ∧ HasDerivAt τm 1 t) :
    ∃ cp cm : ℝ, ∀ t ∈ S, τp t = t + cp ∧ τm t = t - cm := by
  obtain ⟨cp, hcp⟩ := exists_const_of_convex_hasDerivAt_zero hS (g := τp - id) fun t ht ↦
    ((hcond t ht).1.sub (hasDerivAt_id t)).congr_deriv (sub_self 1)
  obtain ⟨cm, hcm⟩ := exists_const_of_convex_hasDerivAt_zero hS (g := id - τm) fun t ht ↦
    ((hasDerivAt_id t).sub (hcond t ht).2).congr_deriv (sub_self 1)
  refine ⟨cp, cm, fun t ht ↦ ⟨?_, ?_⟩⟩
  · have h := hcp t ht; simp only [Pi.sub_apply, id_eq] at h; linarith
  · have h := hcm t ht; simp only [Pi.sub_apply, id_eq] at h; linarith

/-- **Sufficient criterion for `IsDiffFirstIntegralOn`.** -/
theorem isDiffFirstIntegralOn_of_triTotalDerivBar_eq_zero
    {I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {S : Set ℝ} {Sol : (ℝ → ℝ) → Prop}
    (hS : Convex ℝ S) (hreg : ∀ u, Sol u → ContDiff ℝ 2 u)
    (hI : ∀ u, Sol u → ∀ t ∈ S, DifferentiableAt ℝ I (triJet1 u τ t))
    (hD : ∀ u, Sol u → ∀ t ∈ S, triTotalDerivBar I (triJet1 u τ t)
      (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ)) = 0) :
    IsDiffFirstIntegralOn I τ S Sol := by
  intro u hu; have hu2 := hreg u hu
  have hu_d : ∀ s, DifferentiableAt ℝ u s := (hu2.of_le (by norm_num)).differentiable one_ne_zero
  have hdu_d := (contDiff_deriv_of_two hu2).differentiable one_ne_zero
  refine exists_const_of_convex_hasDerivAt_zero hS fun t ht ↦ ?_
  have hd := hasDerivAt_comp_triJet1 (hI u hu t ht)
    (hu_d (t + τ)) (hu_d t) (hu_d (t - τ)) (hdu_d (t + τ)) (hdu_d t) (hdu_d (t - τ))
  rwa [hD u hu t ht] at hd

/-- **Necessary and sufficient criterion for `IsDiffFirstIntegralOn` on open convex sets.** -/
theorem isDiffFirstIntegralOn_iff_triTotalDerivBar_eq_zero
    {I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {S : Set ℝ} {Sol : (ℝ → ℝ) → Prop}
    (hS_conv : Convex ℝ S) (hS_open : IsOpen S) (hreg : ∀ u, Sol u → ContDiff ℝ 2 u)
    (hI : ∀ u, Sol u → ∀ t ∈ S, DifferentiableAt ℝ I (triJet1 u τ t)) :
    IsDiffFirstIntegralOn I τ S Sol ↔ ∀ u, Sol u → ∀ t ∈ S, triTotalDerivBar I (triJet1 u τ t)
      (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ)) = 0 := by
  refine ⟨fun hfirst u hu t ht ↦ ?_,
    isDiffFirstIntegralOn_of_triTotalDerivBar_eq_zero hS_conv hreg hI⟩
  obtain ⟨A₀, hconst⟩ := hfirst u hu; have hu2 := hreg u hu
  have hu_d : ∀ s, DifferentiableAt ℝ u s := (hu2.of_le (by norm_num)).differentiable one_ne_zero
  have hdu_d := (contDiff_deriv_of_two hu2).differentiable one_ne_zero
  exact (hasDerivAt_comp_triJet1 (hI u hu t ht) (hu_d (t + τ)) (hu_d t) (hu_d (t - τ))
    (hdu_d (t + τ)) (hdu_d t) (hdu_d (t - τ))).unique ((hasDerivAt_const t A₀).congr_of_eventuallyEq
      (eventually_of_mem (hS_open.mem_nhds ht) fun s hs ↦ hconst s hs))

/-- Global DODE specialization on `Set.univ`. -/
theorem isDodeDiffFirstIntegralOn_univ_of_triTotalDerivBar_eq_zero
    {I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ}
    {F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} (hI : Differentiable ℝ I)
    (hD : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → IsTwoDelayDodeSolutionOn F τ univ u → ∀ t : ℝ,
      triTotalDerivBar I (triJet1 u τ t) (F (twoDelayJet2 u τ (t + τ)))
        (F (twoDelayJet2 u τ t)) (F (twoDelayJet2 u τ (t - τ))) = 0) :
    IsDodeDiffFirstIntegralOn I F τ univ := by
  refine isDiffFirstIntegralOn_of_triTotalDerivBar_eq_zero convex_univ
    (fun _ h ↦ h.1) (fun u _ t _ ↦ hI (triJet1 u τ t)) fun u ⟨hu2, hsol⟩ t _ ↦ ?_
  have hs := hsol; rw [isTwoDelayDodeSolutionOn_iff] at hs
  rw [hs (t + τ) trivial, hs t trivial, hs (t - τ) trivial]; exact hD u hu2 hsol t

/-! ### 2. Difference First Integrals, Periodic Non-Constancy, and Note 2 -/

/-- Two-point second-order delay jet for two-point second-order difference integrals `J`. -/
noncomputable def twoPointJet2 (u : ℝ → ℝ) (τ t : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ), deriv (deriv u) t, deriv (deriv u) (t - τ))
lemma twoPointJet2_def (u : ℝ → ℝ) (τ t : ℝ) :
    twoPointJet2 u τ t = (t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ),
      deriv (deriv u) t, deriv (deriv u) (t - τ)) := rfl

/-- Difference first integral predicate `(S₊ - 1) J = 0`. -/
def IsDifferenceFirstIntegralOn (J : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (τ : ℝ) (S : Set ℝ) (Sol : (ℝ → ℝ) → Prop) : Prop :=
  ∀ u, Sol u → ∀ t ∈ S, shiftPlus τ (fun s ↦ J (twoPointJet2 u τ s)) t - J (twoPointJet2 u τ t) = 0
@[simp, grind =] lemma isDifferenceFirstIntegralOn_iff
    (J : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (S : Set ℝ) (Sol : (ℝ → ℝ) → Prop) :
    IsDifferenceFirstIntegralOn J τ S Sol ↔ ∀ u, Sol u → ∀ t ∈ S,
      shiftPlus τ (fun s ↦ J (twoPointJet2 u τ s)) t - J (twoPointJet2 u τ t) = 0 := Iff.rfl

/-- **Non-constancy of periodic difference integrals.** For `τ > 0`, there exists a smooth
non-constant `τ`-periodic function satisfying `(S₊ - 1) g = 0`. -/
theorem exists_contDiff_periodic_not_const {τ : ℝ} (hτ : 0 < τ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ⊤ g ∧ (∀ t : ℝ, shiftPlus τ g t - g t = 0) ∧
      ¬ ∃ A₀ : ℝ, ∀ t : ℝ, g t = A₀ := by
  let g : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * t / τ)
  refine ⟨g, Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const τ),
    fun t ↦ ?_, fun ⟨A₀, hconst⟩ ↦ ?_⟩
  · rw [shiftPlus_def]
    have harg : 2 * Real.pi * (t + τ) / τ = 2 * Real.pi * t / τ + 2 * Real.pi := by
      field_simp [hτ.ne']
    simp [g, harg, Real.cos_add_two_pi]
  · have h0 : g 0 = 1 := by simp [g]
    have hhalf : g (τ / 2) = -1 := by
      have harg : 2 * Real.pi * (τ / 2) / τ = Real.pi := by field_simp [hτ.ne']
      simp [g, harg, Real.cos_pi]
    linarith [hconst 0, hconst (τ / 2)]

/-- **Differential first integral for `u''⁺ = u''⁻`.** -/
theorem example61_diffFirstIntegral (τ : ℝ) :
    let I : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2.2.2.2.1 - q.2.2.2.2.2.2.2.2
    (∀ q ap a am, triTotalDerivBar I q ap a am = ap - am) ∧
    IsDiffFirstIntegralOn I τ univ
      (fun u ↦ ContDiff ℝ 2 u ∧ ∀ t : ℝ, deriv (deriv u) (t + τ) = deriv (deriv u) (t - τ)) := by
  intro I
  have hbar : ∀ q ap a am, triTotalDerivBar I q ap a am = ap - am := by
    rintro ⟨tp, t, tm, u_p, u, um, vp, v, vm⟩ ap a am
    have hvp : deriv (fun s : ℝ ↦ s - vm) vp = 1 := ((hasDerivAt_id vp).sub_const vm).deriv
    have hvm : deriv (fun s : ℝ ↦ vp - s) vm = -1 :=
      (((hasDerivAt_const vm vp).sub (hasDerivAt_id vm)).congr_deriv (by ring)).deriv
    rw [triTotalDerivBar_def, triTotalDerivMinus_def, triTotalDerivCurr_def, triTotalDerivPlus_def]
    simp only [I, deriv_const, hvp, hvm]; ring
  have s3 : Differentiable ℝ (fun q : TriJet ↦ q.2.2.2) :=
    differentiable_snd.comp (differentiable_snd.comp differentiable_snd)
  have s6 := differentiable_snd.comp (differentiable_snd.comp (differentiable_snd.comp s3))
  have hI_diff : Differentiable ℝ I :=
    (differentiable_fst.comp s6).sub (differentiable_snd.comp (differentiable_snd.comp s6))
  refine ⟨hbar, isDiffFirstIntegralOn_of_triTotalDerivBar_eq_zero convex_univ
    (fun _ h ↦ h.1) (fun u _ t _ ↦ hI_diff (triJet1 u τ t)) fun u ⟨_, hsol⟩ t _ ↦ ?_⟩
  rw [hbar, hsol t, sub_self]

/-- **Disproof of the printed difference first integral `J = u'' - u''⁻` on smooth solutions of
`u''(t + τ) = u''(t - τ)`.** -/
theorem exists_example61_printedDiffIntegral_not_differenceFirstIntegral :
    let J_printed : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2.2.2.2.1 - q.2.2.2.2.2.2.2
    0 < Real.pi ∧ ContDiff ℝ ⊤ Real.cos ∧
      (∀ t : ℝ, deriv (deriv Real.cos) (t + Real.pi) = deriv (deriv Real.cos) (t - Real.pi)) ∧
      shiftPlus Real.pi (fun s ↦ J_printed (twoPointJet2 Real.cos Real.pi s)) 0 -
        J_printed (twoPointJet2 Real.cos Real.pi 0) = 4 ∧
      ¬ IsDifferenceFirstIntegralOn J_printed Real.pi univ (fun u ↦ ContDiff ℝ ⊤ u ∧
        ∀ t : ℝ, deriv (deriv u) (t + Real.pi) = deriv (deriv u) (t - Real.pi)) := by
  intro J_printed
  have hsol : ∀ t, deriv (deriv Real.cos) (t + Real.pi) = deriv (deriv Real.cos) (t - Real.pi) :=
    fun t ↦ by rw [deriv_deriv_cos_eq]; simp [Real.cos_add_pi, Real.cos_sub_pi]
  have hval : shiftPlus Real.pi (fun s ↦ J_printed (twoPointJet2 Real.cos Real.pi s)) 0 -
      J_printed (twoPointJet2 Real.cos Real.pi 0) = 4 := by
    rw [shiftPlus_def, twoPointJet2_def, twoPointJet2_def]
    simp only [J_printed, deriv_deriv_cos_eq, zero_add, sub_self, zero_sub,
      Real.cos_pi, Real.cos_zero, Real.cos_neg]; norm_num
  exact ⟨Real.pi_pos, Real.contDiff_cos, hsol, hval, fun hdiff ↦ by
    linarith [hdiff Real.cos ⟨Real.contDiff_cos, hsol⟩ 0 trivial]⟩

/-- **Difference-integral identities for `u''(t + τ) = u''(t - τ)`.** For `u''(t + τ) = u''(t -
τ)`: `J_repaired = u'' + u''⁻` satisfies `(S₊ - 1) J_repaired = u''⁺ - u''⁻ = 0`, while
`J_printed = u'' - u''⁻` satisfies `(S₊ + 1) J_printed = 0` and `(S_{2τ,+} - 1) J_printed = 0`. -/
theorem example61_repairedDiffIntegral (τ : ℝ) :
    let J_repaired : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2.2.2.2.1 + q.2.2.2.2.2.2.2
    let J_printed : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2.2.2.2.1 - q.2.2.2.2.2.2.2
    (∀ u t, shiftPlus τ (fun s ↦ J_repaired (twoPointJet2 u τ s)) t -
      J_repaired (twoPointJet2 u τ t) = deriv (deriv u) (t + τ) - deriv (deriv u) (t - τ)) ∧
    IsDifferenceFirstIntegralOn J_repaired τ univ
      (fun u ↦ ∀ t : ℝ, deriv (deriv u) (t + τ) = deriv (deriv u) (t - τ)) ∧
    (∀ u, (∀ s, deriv (deriv u) (s + τ) = deriv (deriv u) (s - τ)) → ∀ t,
      shiftPlus τ (fun s ↦ J_printed (twoPointJet2 u τ s)) t + J_printed (twoPointJet2 u τ t) = 0) ∧
    (∀ u, (∀ s, deriv (deriv u) (s + τ) = deriv (deriv u) (s - τ)) → ∀ t,
      shiftPlus (2 * τ) (fun s ↦ J_printed (twoPointJet2 u τ s)) t -
        J_printed (twoPointJet2 u τ t) = 0) := by
  intro J_repaired J_printed
  have hid : ∀ u t, shiftPlus τ (fun s ↦ J_repaired (twoPointJet2 u τ s)) t -
      J_repaired (twoPointJet2 u τ t) = deriv (deriv u) (t + τ) - deriv (deriv u) (t - τ) :=
    fun u t ↦ by
      rw [shiftPlus_def, twoPointJet2_def, twoPointJet2_def]
      simp only [J_repaired, add_sub_cancel_right]; ring
  refine ⟨hid, fun u hsol t _ ↦ by rw [hid, hsol t, sub_self], fun u hsol t ↦ ?_, fun u hsol t ↦ ?_⟩
  · rw [shiftPlus_def, twoPointJet2_def, twoPointJet2_def]
    simp only [J_printed, add_sub_cancel_right]; linarith [hsol t]
  · rw [shiftPlus_def, twoPointJet2_def, twoPointJet2_def]; dsimp only [J_printed]
    have hs1 : deriv (deriv u) (t + 2 * τ) = deriv (deriv u) t := by
      have h := hsol (t + τ); rwa [show t + τ + τ = t + 2 * τ by ring, add_sub_cancel_right] at h
    have hs2 : deriv (deriv u) (t + 2 * τ - τ) = deriv (deriv u) (t - τ) := by
      rw [show t + 2 * τ - τ = t + τ by ring, hsol t]
    rw [hs1, hs2, sub_self]

/-- **Non-constant `C^∞` witness for the repaired difference integral `J_repaired = u'' + u''⁻`.**
On `u(t) = cos (2 t)` at `τ = π`, `u''(t + π) = u''(t - π)` holds everywhere and
`J_repaired(t) = -8 cos (2 t)` satisfies `(S₊ - 1) J_repaired = 0` while taking distinct values
`-8` at `t = 0` and `8` at `t = π / 2` (whereas `u = cos` gives `J_repaired ≡ 0`). -/
theorem example61_repairedDiffIntegral_nonconst :
    let u : ℝ → ℝ := fun t ↦ Real.cos (2 * t)
    let J_repaired : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.2.2.2.2.1 + q.2.2.2.2.2.2.2
    0 < Real.pi ∧ ContDiff ℝ ⊤ u ∧
      (∀ t : ℝ, deriv (deriv u) (t + Real.pi) = deriv (deriv u) (t - Real.pi)) ∧
      (∀ t : ℝ, J_repaired (twoPointJet2 u Real.pi t) = -8 * Real.cos (2 * t)) ∧
      (∀ t : ℝ, shiftPlus Real.pi (fun s ↦ J_repaired (twoPointJet2 u Real.pi s)) t -
        J_repaired (twoPointJet2 u Real.pi t) = 0) ∧
      J_repaired (twoPointJet2 u Real.pi 0) = -8 ∧
      J_repaired (twoPointJet2 u Real.pi (Real.pi / 2)) = 8 ∧
      ¬ ∃ c : ℝ, ∀ t : ℝ, J_repaired (twoPointJet2 u Real.pi t) = c := by
  intro u J_repaired
  have hu_cd : ContDiff ℝ ⊤ u := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hu_d1 : deriv u = fun s ↦ -2 * Real.sin (2 * s) := funext fun s ↦ by
    have hd := (Real.hasDerivAt_cos (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
    simp [u, mul_comm]
  have hu_d2 : deriv (deriv u) = fun s ↦ -4 * Real.cos (2 * s) := by
    rw [hu_d1]; ext s
    have hd := ((Real.hasDerivAt_sin (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).const_mul
      (-2 : ℝ)
    have hd' : HasDerivAt (fun y ↦ -2 * Real.sin (2 * y)) (-4 * Real.cos (2 * s)) s := by
      simpa [Function.comp_def, mul_assoc] using hd.congr_deriv (by ring)
    exact hd'.deriv
  have hsol : ∀ t : ℝ, deriv (deriv u) (t + Real.pi) = deriv (deriv u) (t - Real.pi) := by
    intro t; rw [hu_d2]; dsimp only
    have h1 : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    have h2 : 2 * (t - Real.pi) = 2 * t - 2 * Real.pi := by ring
    rw [h1, h2, Real.cos_add_two_pi, Real.cos_sub_two_pi]
  have hJ : ∀ t : ℝ, J_repaired (twoPointJet2 u Real.pi t) = -8 * Real.cos (2 * t) := by
    intro t; rw [twoPointJet2_def]; dsimp only [J_repaired]; rw [hu_d2]; dsimp only
    have h2 : 2 * (t - Real.pi) = 2 * t - 2 * Real.pi := by ring
    rw [h2, Real.cos_sub_two_pi]; ring
  have hdiff : ∀ t : ℝ, shiftPlus Real.pi (fun s ↦ J_repaired (twoPointJet2 u Real.pi s)) t -
      J_repaired (twoPointJet2 u Real.pi t) = 0 :=
    fun t ↦ (example61_repairedDiffIntegral Real.pi).2.1 u hsol t trivial
  have h0 : J_repaired (twoPointJet2 u Real.pi 0) = -8 := by rw [hJ 0]; simp
  have hpi2 : J_repaired (twoPointJet2 u Real.pi (Real.pi / 2)) = 8 := by
    rw [hJ (Real.pi / 2), show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]; norm_num
  exact ⟨Real.pi_pos, hu_cd, hsol, hJ, hdiff, h0, hpi2, fun ⟨c, hc⟩ ↦ by
    linarith [hc 0, hc (Real.pi / 2)]⟩

/-! ### 3. Noether-Type Operator Identity, Delay Noether Theorem, and Consequences -/

/-- Three-point 1-jet Noether quantity `ξ L + (η - u̇ ξ)(∂L/∂u̇ + ∂L⁺/∂u̇)`. -/
noncomputable def delayNoetherChargeTri (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let (tp, t, tm, u_p, u, um, vp, v, vm) := r
  delayNoetherChargeJet X L (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v)
lemma delayNoetherChargeTri_def (X : PlanarVectorField) (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (tp t tm u_p u um vp v vm : ℝ) :
    delayNoetherChargeTri X L (tp, t, tm, u_p, u, um, vp, v, vm) =
      delayNoetherChargeJet X L (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) := rfl
@[simp] lemma delayNoetherChargeTri_comp_triJet1 (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    delayNoetherChargeTri X L (triJet1 u τ t) = delayNoetherCharge X L τ u t := by
  simp [delayNoetherChargeTri_def, triJet1_def, delayNoetherCharge_eq_jet, delayJet1_def]

private theorem differentiableAt_delayNoetherChargeTri {X : PlanarVectorField}
    {L : DelayJet → ℝ} {tp t tm u_p u um vp v vm : ℝ}
    (hL : ContDiffAt ℝ 2 L (t, tm, u, um, v, vm)) (hLp : ContDiffAt ℝ 2 L (tp, t, u_p, u, vp, v))
    (hxi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) (t, u))
    (heta : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) (t, u)) :
    DifferentiableAt ℝ (delayNoetherChargeTri X L) (tp, t, tm, u_p, u, um, vp, v, vm) := by
  let r₀ : TriJet := (tp, t, tm, u_p, u, um, vp, v, vm)
  have s1 : Differentiable ℝ (fun r : TriJet ↦ r.2) := differentiable_snd
  have s2 := differentiable_snd.comp s1; have s3 := differentiable_snd.comp s2
  have s4 := differentiable_snd.comp s3; have s5 := differentiable_snd.comp s4
  have s6 := differentiable_snd.comp s5; have s7 := differentiable_snd.comp s6
  have p_t := differentiable_fst.comp s1; have p_u := differentiable_fst.comp s4
  have p_v := differentiable_fst.comp s7; have p_vm := differentiable_snd.comp s7
  have hbase := (p_t.prodMk p_u).differentiableAt (x := r₀)
  have hq := (p_t.prodMk ((differentiable_fst.comp s2).prodMk (p_u.prodMk
    ((differentiable_fst.comp s5).prodMk (p_v.prodMk p_vm))))).differentiableAt (x := r₀)
  have hqp := (differentiable_fst.prodMk (p_t.prodMk ((differentiable_fst.comp s3).prodMk
    (p_u.prodMk ((differentiable_fst.comp s6).prodMk p_v))))).differentiableAt (x := r₀)
  have d_xi := hxi.comp r₀ hbase; have d_eta := heta.comp r₀ hbase
  have d_L := (hL.differentiableAt (by norm_num)).comp r₀ hq
  have d_LV := ((contDiffAt_lagPartialV (n := 1) hL).differentiableAt (by norm_num)).comp r₀ hq
  have d_LVm := ((contDiffAt_lagPartialVm (n := 1) hLp).differentiableAt (by norm_num)).comp r₀ hqp
  refine ((d_xi.fun_mul d_L).fun_add ((d_eta.fun_sub (p_v.differentiableAt.fun_mul d_xi)).fun_mul
    (d_LV.fun_add d_LVm))).congr_of_eventuallyEq (Eventually.of_forall ?_)
  rintro ⟨tp', t', tm', up', u', um', vp', v', vm'⟩
  rw [delayNoetherChargeTri_def, delayNoetherChargeJet_def, delayMomentumSumJet_def]; rfl

/-- **Jet-level Noether-type operator identity.** -/
theorem noether_operator_identity_jet (X : PlanarVectorField)
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {tp t tm u_p u um vp v vm : ℝ} (ap a am : ℝ)
    (hL : ContDiffAt ℝ 2 L (t, tm, u, um, v, vm)) (hLp : ContDiffAt ℝ 2 L (tp, t, u_p, u, vp, v))
    (hxi : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) (t, u))
    (heta : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) (t, u)) :
    X.delayLagInvarianceExpr L (t, tm, u, um, v, vm) =
      localExtremalJet X L (t, tm, u, um, v, vm) (tp, t, u_p, u, vp, v) ap a am +
        triTotalDerivBar (delayNoetherChargeTri X L) (tp, t, tm, u_p, u, um, vp, v, vm) ap a am +
        (delayDiffTermJet X L (t, tm, u, um, v, vm) -
          delayDiffTermJet X L (tp, t, u_p, u, vp, v)) := by
  have hQ_diff := differentiableAt_delayNoetherChargeTri hL hLp hxi heta
  have hd_aff : ∀ c d : ℝ, HasDerivAt (fun s : ℝ ↦ c + s * d) d 0 := fun c d ↦
    (((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c).congr_deriv (one_mul d)
  have hd_one : ∀ c : ℝ, HasDerivAt (fun s : ℝ ↦ c + s) 1 0 := fun c ↦
    (hasDerivAt_id (0 : ℝ)).const_add c
  let γ : ℝ → TriJet := fun s ↦ (tp + s, t + s, tm + s, u_p + s * vp, u + s * v, um + s * vm,
    vp + s * ap, v + s * a, vm + s * am)
  have hγ : HasDerivAt γ (1, 1, 1, vp, v, vm, ap, a, am) 0 :=
    (hd_one tp).prodMk ((hd_one t).prodMk ((hd_one tm).prodMk ((hd_aff u_p vp).prodMk
      ((hd_aff u v).prodMk ((hd_aff um vm).prodMk ((hd_aff vp ap).prodMk
        ((hd_aff v a).prodMk (hd_aff vm am))))))))
  have hd_bar : HasDerivAt (fun s ↦ delayNoetherChargeTri X L (γ s))
      (triTotalDerivBar (delayNoetherChargeTri X L)
        (tp, t, tm, u_p, u, um, vp, v, vm) ap a am) 0 := by
    rw [triTotalDerivBar_eq_fderiv hQ_diff]
    exact hQ_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp [γ])
  have hbase_d := hda_prod (hd_one t) (hd_aff u v)
  have hxi_d : HasDerivAt (fun s ↦ X.xi (t + s) (u + s * v))
      (planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t u v) 0 := by
    rw [planarTotalDeriv1_def]; exact hxi.hasFDerivAt.comp_hasDerivAt_of_eq 0 hbase_d (by simp)
  have heta_d : HasDerivAt (fun s ↦ X.eta (t + s) (u + s * v))
      (planarTotalDeriv1 (fun p ↦ X.eta p.1 p.2) t u v) 0 := by
    rw [planarTotalDeriv1_def]; exact heta.hasFDerivAt.comp_hasDerivAt_of_eq 0 hbase_d (by simp)
  have hL_r := hasDerivAt_delayLag_ray (a := a) (am := am) (hL.differentiableAt (by norm_num))
  have hLV_r := hasDerivAt_delayLag_ray (a := a) (am := am)
    ((contDiffAt_lagPartialV (n := 1) hL).differentiableAt (by norm_num))
  have hLVm_r := hasDerivAt_delayLag_ray (a := ap) (am := a)
    ((contDiffAt_lagPartialVm (n := 1) hLp).differentiableAt (by norm_num))
  have hraw : HasDerivAt (fun s ↦ delayNoetherChargeTri X L (γ s)) _ 0 :=
    ((hxi_d.mul hL_r).add ((heta_d.sub ((hd_aff v a).mul hxi_d)).mul
      (hLV_r.add hLVm_r))).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [γ, delayNoetherChargeTri_def, delayNoetherChargeJet_def, delayMomentumSumJet_def,
          Pi.add_apply, Pi.sub_apply, Pi.mul_apply])
  rw [hd_bar.unique hraw, PlanarVectorField.delayLagInvarianceExpr_def,
    PlanarVectorField.prolongDelayLag_def, localExtremalJet_def, horizJet_def, elsgoltsJet_def,
    delayMomentumSumJet_def, delayDiffTermJet_def, delayDiffTermJet_def]
  simp only [add_zero, zero_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  repeat rw [PlanarVectorField.prolong1_def]
  ring

private theorem hasDerivAt_delayNoetherCharge_at {X : PlanarVectorField}
    {L : DelayJet → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    HasDerivAt (delayNoetherCharge X L τ u)
      (triTotalDerivBar (delayNoetherChargeTri X L) (triJet1 u τ t)
        (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ))) t := by
  have hu_d := (hu.of_le (by norm_num)).differentiable one_ne_zero
  have hdu_d := (contDiff_deriv_of_two hu).differentiable one_ne_zero
  have hQ_diff : DifferentiableAt ℝ (delayNoetherChargeTri X L) (triJet1 u τ t) := by
    rw [triJet1_def]; exact differentiableAt_delayNoetherChargeTri
      (by simpa [delayJet1_def] using hL) (by simpa [delayJet1_def] using hLp)
      (hxi.differentiable one_ne_zero (t, u t)) (heta.differentiable one_ne_zero (t, u t))
  simpa only [delayNoetherChargeTri_comp_triJet1] using hasDerivAt_comp_triJet1 hQ_diff
    (hu_d (t + τ)) (hu_d t) (hu_d (t - τ)) (hdu_d (t + τ)) (hdu_d t) (hdu_d (t - τ))

/-- **Curve-level Noether-type operator identity.** -/
theorem noether_operator_identity_curve (X : PlanarVectorField)
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    X.delayLagInvarianceExpr L (delayJet1 u τ t) =
      localExtremalCurve X L τ u t + deriv (delayNoetherCharge X L τ u) t +
        (delayDiffTerm X L τ u t - shiftPlus τ (delayDiffTerm X L τ u) t) := by
  have hu_d := (hu.of_le (by norm_num)).differentiable one_ne_zero
  have hdu_d := (contDiff_deriv_of_two hu).differentiable one_ne_zero
  have hQ := hasDerivAt_delayNoetherCharge_at hL hLp hu hxi heta
  have hloc := localExtremalCurve_eq_localExtremalJet X hL hLp
    (hu_d (t + τ)) (hu_d t) (hu_d (t - τ)) (hdu_d (t + τ)) (hdu_d t) (hdu_d (t - τ))
  have hjet := noether_operator_identity_jet X
    (deriv (deriv u) (t + τ)) (deriv (deriv u) t) (deriv (deriv u) (t - τ))
    (by simpa [delayJet1_def] using hL) (by simpa [delayJet1_def] using hLp)
    (hxi.differentiable one_ne_zero (t, u t)) (heta.differentiable one_ne_zero (t, u t))
  rw [hQ.deriv, hloc, shiftPlus_def, delayDiffTerm_eq_jet, delayDiffTerm_eq_jet]
  simpa only [delayJet1_def, triJet1_def, add_sub_cancel_right] using hjet

/-- Global `C²` specialization of `noether_operator_identity_curve`. -/
theorem noether_operator_identity_curve_of_contDiff (X : PlanarVectorField)
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} (τ t : ℝ) (hL : ContDiff ℝ 2 L)
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) :
    X.delayLagInvarianceExpr L (delayJet1 u τ t) = localExtremalCurve X L τ u t +
      deriv (delayNoetherCharge X L τ u) t +
      (delayDiffTerm X L τ u t - shiftPlus τ (delayDiffTerm X L τ u) t) :=
  noether_operator_identity_curve X hL.contDiffAt hL.contDiffAt hu hxi heta

section PointwiseCurveNoether
variable {X : PlanarVectorField} {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ t : ℝ}

/-- **Pointwise Delay Noether Theorem.** -/
theorem delay_noether_deriv_eq_zero_at
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hinv : X.delayLagInvarianceExpr L (delayJet1 u τ t) = 0)
    (hext : localExtremalCurve X L τ u t = 0)
    (hdiff : delayDiffTerm X L τ u t = X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
      X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
      X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ))) :
    HasDerivAt (delayNoetherCharge X L τ u) 0 t ∧ deriv (delayNoetherCharge X L τ u) t = 0 := by
  have hQ := hasDerivAt_delayNoetherCharge_at hL hLp hu hxi heta
  have hid := noether_operator_identity_curve X hL hLp hu hxi heta
  rw [hinv, hext, shiftPlus_def, delayDiffTerm_shift_eq, ← hdiff, sub_self, zero_add, add_zero]
    at hid
  have hd := hQ.congr_deriv (hQ.deriv.symm.trans hid.symm); exact ⟨hd, hd.deriv⟩

/-- **Global `C²` Delay Noether Theorem.** -/
theorem delay_noether_deriv_eq_zero (hL : ContDiff ℝ 2 L) (hu : ContDiff ℝ 2 u)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (hinv : X.IsDelayLagInvariant L)
    (hext : localExtremalCurve X L τ u t = 0)
    (hdiff : delayDiffTerm X L τ u t = X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
      X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
      X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ))) :
    deriv (delayNoetherCharge X L τ u) t = 0 :=
  (delay_noether_deriv_eq_zero_at hL.contDiffAt hL.contDiffAt hu hxi heta
    (by rw [PlanarVectorField.isDelayLagInvariant_iff] at hinv; exact hinv _) hext hdiff).2

/-- **Combined total-derivative and difference-divergence Noether theorem.** -/
theorem noether_combined_divergence_invariance_at {A B : ℝ → ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (hA : DifferentiableAt ℝ A t)
    (hAB : X.delayLagInvarianceExpr L (delayJet1 u τ t) = deriv A t + (shiftPlus τ B t - B t)) :
    (localExtremalCurve X L τ u t + deriv (fun s ↦ delayNoetherCharge X L τ u s - A s) t +
        ((delayDiffTerm X L τ u t + B t) -
          shiftPlus τ (fun s ↦ delayDiffTerm X L τ u s + B s) t) = 0) ∧
    (localExtremalCurve X L τ u t = 0 →
      delayDiffTerm X L τ u t + B t = shiftPlus τ (fun s ↦ delayDiffTerm X L τ u s + B s) t →
      deriv (fun s ↦ delayNoetherCharge X L τ u s - A s) t = 0) := by
  have hQ_d := (hasDerivAt_delayNoetherCharge_at hL hLp hu hxi heta).differentiableAt
  have hid := noether_operator_identity_curve X hL hLp hu hxi heta
  have hsub := deriv_fun_sub hQ_d hA
  have hmain : localExtremalCurve X L τ u t + deriv (fun s ↦ delayNoetherCharge X L τ u s - A s) t +
      ((delayDiffTerm X L τ u t + B t) - shiftPlus τ (fun s ↦ delayDiffTerm X L τ u s + B s) t) =
      0 := by rw [shiftPlus_def] at hAB hid ⊢; linarith
  exact ⟨hmain, fun hext hdiff ↦ by linarith⟩

/-- **Bessel-Hagen divergence-invariance Noether theorem.** -/
theorem noether_divergence_invariance_at {A : ℝ → ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (hA : DifferentiableAt ℝ A t)
    (hdiv : X.delayLagInvarianceExpr L (delayJet1 u τ t) = deriv A t) :
    (localExtremalCurve X L τ u t + deriv (fun s ↦ delayNoetherCharge X L τ u s - A s) t +
        (delayDiffTerm X L τ u t - shiftPlus τ (delayDiffTerm X L τ u) t) = 0) ∧
    (localExtremalCurve X L τ u t = 0 →
      delayDiffTerm X L τ u t = X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
        X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
        X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ)) →
      deriv (fun s ↦ delayNoetherCharge X L τ u s - A s) t = 0) := by
  have hc := noether_combined_divergence_invariance_at (B := 0) hL hLp hu hxi heta hA
    (by simpa [shiftPlus_def] using hdiv)
  exact ⟨by simpa [shiftPlus_def] using hc.1, fun hext hdiff ↦ hc.2 hext
    (by simpa [shiftPlus_def, delayDiffTerm_shift_eq] using hdiff)⟩

/-- **Difference-divergence Noether identity.** Moving `(S₊ - 1) B = shiftPlus τ B t - B t`
across `=` into `(1 - S₊) delayDiffTerm` yields `(1 - S₊)(delayDiffTerm + B)` (whereas `(1 - S₊)
B` yields `(1 - S₊)(delayDiffTerm - B)`). -/
theorem noether_diff_divergence_invariance_at {B : ℝ → ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hB : X.delayLagInvarianceExpr L (delayJet1 u τ t) = shiftPlus τ B t - B t) :
    (localExtremalCurve X L τ u t + deriv (delayNoetherCharge X L τ u) t +
        ((delayDiffTerm X L τ u t + B t) -
          shiftPlus τ (fun s ↦ delayDiffTerm X L τ u s + B s) t) = 0) ∧
    (localExtremalCurve X L τ u t = 0 →
      delayDiffTerm X L τ u t + B t = shiftPlus τ (fun s ↦ delayDiffTerm X L τ u s + B s) t →
      deriv (delayNoetherCharge X L τ u) t = 0) := by
  simpa using noether_combined_divergence_invariance_at (A := 0) hL hLp hu hxi heta
    (differentiableAt_const 0) (by simpa using hB)

/-- **Exact-divergence difference term identity.** -/
theorem noether_diff_term_total_deriv_at {A C : ℝ → ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hA : DifferentiableAt ℝ A t) (hC : DifferentiableAt ℝ C t)
    (hdiv : X.delayLagInvarianceExpr L (delayJet1 u τ t) = deriv A t)
    (hdifC : delayDiffTerm X L τ u t - shiftPlus τ (delayDiffTerm X L τ u) t = deriv C t) :
    deriv (fun s ↦ delayNoetherCharge X L τ u s - A s + C s) t = -localExtremalCurve X L τ u t := by
  have hQ := hasDerivAt_delayNoetherCharge_at hL hLp hu hxi heta
  have hid := noether_operator_identity_curve X hL hLp hu hxi heta
  have hcomb : HasDerivAt (fun s ↦ delayNoetherCharge X L τ u s - A s + C s)
      (deriv (delayNoetherCharge X L τ u) t - deriv A t + deriv C t) t :=
    (((hQ.sub hA.hasDerivAt).add hC.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [hQ.deriv])
  rw [hcomb.deriv]; linarith
end PointwiseCurveNoether

section ConvexCurveNoether
variable {X : PlanarVectorField} {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ : ℝ} {S : Set ℝ}

/-- **Convex-interval constancy under pointwise `ContDiffAt ℝ 2 L`.** -/
theorem delay_noether_const_on_at (hS : Convex ℝ S)
    (hL : ∀ t ∈ S, ContDiffAt ℝ 2 L (delayJet1 u τ t))
    (hLp : ∀ t ∈ S, ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hinv : ∀ t ∈ S, X.delayLagInvarianceExpr L (delayJet1 u τ t) = 0)
    (hext : ∀ t ∈ S, localExtremalCurve X L τ u t = 0)
    (hdiff : ∀ t ∈ S, delayDiffTerm X L τ u t =
      X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
        X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
        X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ))) :
    ∃ A₀ : ℝ, ∀ t ∈ S, delayNoetherCharge X L τ u t = A₀ :=
  exists_const_of_convex_hasDerivAt_zero hS fun t ht ↦ (delay_noether_deriv_eq_zero_at
    (hL t ht) (hLp t ht) hu hxi heta (hinv t ht) (hext t ht) (hdiff t ht)).1

/-- Convex-interval constancy of `delayNoetherCharge - A`. -/
theorem noether_divergence_invariance {A : ℝ → ℝ} (hS : Convex ℝ S)
    (hL : ∀ t ∈ S, ContDiffAt ℝ 2 L (delayJet1 u τ t))
    (hLp : ∀ t ∈ S, ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (hA : ∀ t ∈ S, DifferentiableAt ℝ A t)
    (hdiv : ∀ t ∈ S, X.delayLagInvarianceExpr L (delayJet1 u τ t) = deriv A t)
    (hext : ∀ t ∈ S, localExtremalCurve X L τ u t = 0)
    (hdiff : ∀ t ∈ S, delayDiffTerm X L τ u t =
      X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
        X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
        X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ))) :
    ∃ A₀ : ℝ, ∀ t ∈ S, delayNoetherCharge X L τ u t - A t = A₀ := by
  refine exists_const_of_convex_hasDerivAt_zero hS fun t ht ↦ ?_
  have hd0 := (noether_divergence_invariance_at (hL t ht) (hLp t ht) hu hxi heta
    (hA t ht) (hdiv t ht)).2 (hext t ht) (hdiff t ht)
  have hsub : HasDerivAt (fun s ↦ delayNoetherCharge X L τ u s - A s) _ t :=
    (hasDerivAt_delayNoetherCharge_at (hL t ht) (hLp t ht) hu hxi heta).sub (hA t ht).hasDerivAt
  exact hsub.congr_deriv (hsub.deriv.symm.trans hd0)

/-- **Unconditional differential first integral when the difference flux is an exact time
derivative.** When `(1 - S₊) delayDiffTerm = deriv C t`, `delayNoetherCharge - A + C` is
constant on convex `S` for **all** `C²` solutions of `localExtremalCurve = 0`, with no periodic
restriction. -/
theorem noether_unconditional_first_integral {A C : ℝ → ℝ} (hS : Convex ℝ S)
    (hL : ∀ t ∈ S, ContDiffAt ℝ 2 L (delayJet1 u τ t))
    (hLp : ∀ t ∈ S, ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hA : ∀ t ∈ S, DifferentiableAt ℝ A t) (hC : ∀ t ∈ S, DifferentiableAt ℝ C t)
    (hdiv : ∀ t ∈ S, X.delayLagInvarianceExpr L (delayJet1 u τ t) = deriv A t)
    (hdifC : ∀ t ∈ S, delayDiffTerm X L τ u t - shiftPlus τ (delayDiffTerm X L τ u) t = deriv C t)
    (hext : ∀ t ∈ S, localExtremalCurve X L τ u t = 0) :
    ∃ A₀ : ℝ, ∀ t ∈ S, delayNoetherCharge X L τ u t - A t + C t = A₀ := by
  refine exists_const_of_convex_hasDerivAt_zero hS fun t ht ↦ ?_
  have hd_val := noether_diff_term_total_deriv_at (hL t ht) (hLp t ht) hu hxi heta
    (hA t ht) (hC t ht) (hdiv t ht) (hdifC t ht)
  rw [hext t ht, neg_zero] at hd_val
  have hcomb : HasDerivAt (fun s ↦ delayNoetherCharge X L τ u s - A s + C s) _ t :=
    (((hasDerivAt_delayNoetherCharge_at (hL t ht) (hLp t ht) hu hxi heta).sub
      (hA t ht).hasDerivAt).add (hC t ht).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  exact hcomb.congr_deriv (hcomb.deriv.symm.trans hd_val)
end ConvexCurveNoether

/-- **Delay Noether Theorem as `IsDiffFirstIntegralOn` on convex intervals.** -/
theorem delay_noether_isDiffFirstIntegralOn {X : PlanarVectorField}
    {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {τ : ℝ} {S : Set ℝ} (hS : Convex ℝ S) (hL : ContDiff ℝ 2 L)
    (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2)) (hinv : X.IsDelayLagInvariant L) :
    IsDiffFirstIntegralOn (delayNoetherChargeTri X L) τ S
      (fun u ↦ ContDiff ℝ 2 u ∧ (∀ t ∈ S, localExtremalCurve X L τ u t = 0) ∧
        ∀ t ∈ S, delayDiffTerm X L τ u t = X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
          X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
          X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ))) := by
  intro u ⟨hu, hext, hdiff⟩; rw [PlanarVectorField.isDelayLagInvariant_iff] at hinv
  obtain ⟨A₀, hA₀⟩ := delay_noether_const_on_at hS (fun _ _ ↦ hL.contDiffAt)
    (fun _ _ ↦ hL.contDiffAt) hu hxi heta (fun t _ ↦ hinv (delayJet1 u τ t)) hext hdiff
  exact ⟨A₀, fun t ht ↦ by rw [delayNoetherChargeTri_comp_triJet1]; exact hA₀ t ht⟩

/-! ### 4. First & Second Special Corollaries (`ξ = 0`, `η = 0`) and Note 3 -/

section SpecialCorollaries
variable {X : PlanarVectorField} {L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {τ : ℝ}

/-- **First special version of the Delay Noether Theorem (`ξ = 0`, pointwise `ContDiffAt`
form).** -/
theorem noether_vertical_elsgolts_at {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hξ : ∀ s w : ℝ, X.xi s w = 0) (hinv : X.delayLagInvarianceExpr L (delayJet1 u τ t) = 0)
    (hels : elsgoltsCurve L τ u t = 0)
    (hdiff : X.eta (t - τ) (u (t - τ)) * lagPartialUm L (delayJet1 u τ t) +
        X.prolong1 (t - τ) (u (t - τ)) (deriv u (t - τ)) * lagPartialVm L (delayJet1 u τ t) =
      X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
        X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ))) :
    HasDerivAt (fun s ↦ X.eta s (u s) * delayMomentumSum L τ u s) 0 t ∧
      deriv (fun s ↦ X.eta s (u s) * delayMomentumSum L τ u s) t = 0 := by
  have hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ X.xi p.1 p.2) = fun _ ↦ 0 from funext fun p ↦ hξ p.1 p.2]
    exact contDiff_const
  have hext : localExtremalCurve X L τ u t = 0 := by simp [localExtremalCurve_def, hξ, hels]
  have hdiff_full : delayDiffTerm X L τ u t =
      X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
        X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
        X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ)) := by
    simp only [delayDiffTerm_def, hξ, zero_mul, zero_add]; exact hdiff
  have hQ_eq : delayNoetherCharge X L τ u = fun s ↦ X.eta s (u s) * delayMomentumSum L τ u s := by
    ext s; simp [delayNoetherCharge_def, hξ]
  have hd := (delay_noether_deriv_eq_zero_at hL hLp hu hxi heta hinv hext hdiff_full).1
  rw [hQ_eq] at hd; exact ⟨hd, hd.deriv⟩

/-- **First special version of the Delay Noether Theorem (`ξ = 0`, global `C²` form with
convex-interval constancy).** -/
theorem noether_vertical_elsgolts {S : Set ℝ} (hS : Convex ℝ S) (hL : ContDiff ℝ 2 L)
    (hu : ContDiff ℝ 2 u) (heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2))
    (hξ : ∀ s w : ℝ, X.xi s w = 0) (hinv : X.IsDelayLagInvariant L)
    (hels : ∀ t ∈ S, elsgoltsCurve L τ u t = 0)
    (hdiff : ∀ t ∈ S, X.eta (t - τ) (u (t - τ)) * lagPartialUm L (delayJet1 u τ t) +
        X.prolong1 (t - τ) (u (t - τ)) (deriv u (t - τ)) * lagPartialVm L (delayJet1 u τ t) =
      X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
        X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ))) :
    (∀ t ∈ S, deriv (fun s ↦ X.eta s (u s) * delayMomentumSum L τ u s) t = 0) ∧
      ∃ A₀ : ℝ, ∀ t ∈ S, X.eta t (u t) * delayMomentumSum L τ u t = A₀ := by
  rw [PlanarVectorField.isDelayLagInvariant_iff] at hinv
  have hpt : ∀ t ∈ S, HasDerivAt (fun s ↦ X.eta s (u s) * delayMomentumSum L τ u s) 0 t :=
    fun t ht ↦ (noether_vertical_elsgolts_at hL.contDiffAt hL.contDiffAt hu heta hξ
      (hinv (delayJet1 u τ t)) (hels t ht) (hdiff t ht)).1
  exact ⟨fun t ht ↦ (hpt t ht).deriv, exists_const_of_convex_hasDerivAt_zero hS hpt⟩

/-- **Repaired second special version of the Delay Noether Theorem (`η = 0`, pointwise
`ContDiffAt` form).** -/
theorem noether_temporal_horiz_at {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (delayJet1 u τ t)) (hLp : ContDiffAt ℝ 2 L (delayJet1 u τ (t + τ)))
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (hη : ∀ s w : ℝ, X.eta s w = 0) (hinv : X.delayLagInvarianceExpr L (delayJet1 u τ t) = 0)
    (hhor : horizCurve L τ u t = 0)
    (hdiff : X.xi (t - τ) (u (t - τ)) * lagPartialTm L (delayJet1 u τ t) -
        deriv u (t - τ) * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) (t - τ) (u (t - τ))
          (deriv u (t - τ)) * lagPartialVm L (delayJet1 u τ t) =
      X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) -
        deriv u t * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t (u t) (deriv u t) *
          lagPartialVm L (delayJet1 u τ (t + τ))) :
    HasDerivAt (fun s ↦ X.xi s (u s) * L (delayJet1 u τ s) -
        deriv u s * X.xi s (u s) * delayMomentumSum L τ u s) 0 t ∧
      deriv (fun s ↦ X.xi s (u s) * L (delayJet1 u τ s) -
        deriv u s * X.xi s (u s) * delayMomentumSum L τ u s) t = 0 := by
  have heta : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) = fun _ ↦ 0 from funext fun p ↦ hη p.1 p.2]
    exact contDiff_const
  have hext : localExtremalCurve X L τ u t = 0 := by simp [localExtremalCurve_def, hη, hhor]
  have hprol : ∀ s w v : ℝ,
      X.prolong1 s w v = -v * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) s w v := fun s w v ↦ by
    rw [PlanarVectorField.prolong1_def,
      show (fun p : ℝ × ℝ ↦ X.eta p.1 p.2) = 0 from funext fun p ↦ hη p.1 p.2,
      planarTotalDeriv1_zero]; ring
  have hdiff_full : delayDiffTerm X L τ u t =
      X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) +
        X.eta t (u t) * lagPartialUm L (delayJet1 u τ (t + τ)) +
        X.prolong1 t (u t) (deriv u t) * lagPartialVm L (delayJet1 u τ (t + τ)) := by
    rw [delayDiffTerm_def, hη, hη, hprol, hprol]; linarith
  have hQ_eq : delayNoetherCharge X L τ u = fun s ↦ X.xi s (u s) * L (delayJet1 u τ s) -
      deriv u s * X.xi s (u s) * delayMomentumSum L τ u s := by
    ext s; rw [delayNoetherCharge_def, hη]; ring
  have hd := (delay_noether_deriv_eq_zero_at hL hLp hu hxi heta hinv hext hdiff_full).1
  rw [hQ_eq] at hd; exact ⟨hd, hd.deriv⟩

/-- **Repaired second special version of the Delay Noether Theorem (`η = 0`, global `C²` form
with convex-interval constancy).** -/
theorem noether_temporal_horiz {S : Set ℝ} (hS : Convex ℝ S) (hL : ContDiff ℝ 2 L)
    (hu : ContDiff ℝ 2 u) (hxi : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ X.xi p.1 p.2))
    (hη : ∀ s w : ℝ, X.eta s w = 0) (hinv : X.IsDelayLagInvariant L)
    (hhor : ∀ t ∈ S, horizCurve L τ u t = 0)
    (hdiff : ∀ t ∈ S, X.xi (t - τ) (u (t - τ)) * lagPartialTm L (delayJet1 u τ t) -
        deriv u (t - τ) * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) (t - τ) (u (t - τ))
          (deriv u (t - τ)) * lagPartialVm L (delayJet1 u τ t) =
      X.xi t (u t) * lagPartialTm L (delayJet1 u τ (t + τ)) -
        deriv u t * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t (u t) (deriv u t) *
          lagPartialVm L (delayJet1 u τ (t + τ))) :
    (∀ t ∈ S, deriv (fun s ↦ X.xi s (u s) * L (delayJet1 u τ s) -
        deriv u s * X.xi s (u s) * delayMomentumSum L τ u s) t = 0) ∧
      ∃ A₀ : ℝ, ∀ t ∈ S, X.xi t (u t) * L (delayJet1 u τ t) -
        deriv u t * X.xi t (u t) * delayMomentumSum L τ u t = A₀ := by
  rw [PlanarVectorField.isDelayLagInvariant_iff] at hinv
  have hpt : ∀ t ∈ S, HasDerivAt (fun s ↦ X.xi s (u s) * L (delayJet1 u τ s) -
      deriv u s * X.xi s (u s) * delayMomentumSum L τ u s) 0 t :=
    fun t ht ↦ (noether_temporal_horiz_at hL.contDiffAt hL.contDiffAt hu hxi hη
      (hinv (delayJet1 u τ t)) (hhor t ht) (hdiff t ht)).1
  exact ⟨fun t ht ↦ (hpt t ht).deriv, exists_const_of_convex_hasDerivAt_zero hS hpt⟩
end SpecialCorollaries

/-- Literal translation of `ξ L + u̇ ξ (∂L/∂u̇ + ∂L⁺/∂u̇)` with `+ u̇ ξ` sign. -/
noncomputable def secondSpecialNoetherPrinted (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  X.xi t (u t) * L (delayJet1 u τ t) + deriv u t * X.xi t (u t) * delayMomentumSum L τ u t
lemma secondSpecialNoetherPrinted_def (X : PlanarVectorField)
    (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    secondSpecialNoetherPrinted X L τ u t = X.xi t (u t) * L (delayJet1 u τ t) +
      deriv u t * X.xi t (u t) * delayMomentumSum L τ u t := rfl
@[simp] lemma secondSpecialNoetherPrinted_zero_left (L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ)
    (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : secondSpecialNoetherPrinted 0 L τ u t = 0 := by
  simp [secondSpecialNoetherPrinted_def]
@[simp] lemma secondSpecialNoetherPrinted_zero_lag (X : PlanarVectorField)
    (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : secondSpecialNoetherPrinted X 0 τ u t = 0 := by
  simp [secondSpecialNoetherPrinted_def, delayMomentumSum_def]

/-- **Non-conservation of `secondSpecialNoetherPrinted` (`+ u̇ ξ` sign) and conservation of
`delayNoetherCharge` (`- u̇ ξ` sign) on `L = u u⁻ - u̇ u̇⁻`, `X = ∂_t`, `τ = π`, `u = cos`.** -/
theorem exists_secondSpecialNoetherPrinted_not_conserved :
    let L : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.2.1 * q.2.2.2.1 - q.2.2.2.2.1 * q.2.2.2.2.2
    let X : PlanarVectorField := PlanarVectorField.paramTrans
    ContDiff ℝ ⊤ L ∧ (∀ q, lagPartialVm (lagPartialV L) q = -1) ∧ 0 < Real.pi ∧
      ContDiff ℝ ⊤ Real.cos ∧ X.IsDelayLagInvariant L ∧ (∀ t w : ℝ, X.eta t w = 0) ∧
      (∀ t : ℝ, horizCurve L Real.pi Real.cos t = 0) ∧
      (∀ t : ℝ, X.xi (t - Real.pi) (Real.cos (t - Real.pi)) *
            lagPartialTm L (delayJet1 Real.cos Real.pi t) -
          deriv Real.cos (t - Real.pi) * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) (t - Real.pi)
            (Real.cos (t - Real.pi)) (deriv Real.cos (t - Real.pi)) *
            lagPartialVm L (delayJet1 Real.cos Real.pi t) =
        X.xi t (Real.cos t) * lagPartialTm L (delayJet1 Real.cos Real.pi (t + Real.pi)) -
          deriv Real.cos t * planarTotalDeriv1 (fun p ↦ X.xi p.1 p.2) t (Real.cos t)
            (deriv Real.cos t) * lagPartialVm L (delayJet1 Real.cos Real.pi (t + Real.pi))) ∧
      deriv (secondSpecialNoetherPrinted X L Real.pi Real.cos) (Real.pi / 4) = 4 ∧
      (∀ t : ℝ, delayNoetherCharge X L Real.pi Real.cos t = -1) := by
  intro L X
  have hL_cd : ContDiff ℝ ⊤ L := by
    have s2 : ContDiff ℝ ⊤ (fun q : DelayJet ↦ q.2.2) := contDiff_snd.comp contDiff_snd
    have s4 := contDiff_snd.comp (contDiff_snd.comp s2)
    exact ((contDiff_fst.comp s2).mul (contDiff_fst.comp (contDiff_snd.comp s2))).sub
      ((contDiff_fst.comp s4).mul (contDiff_snd.comp s4))
  have hLT : lagPartialT L = 0 := by ext ⟨t, tm, u0, um, v, vm⟩; simp [lagPartialT_def, L]
  have hLTm : lagPartialTm L = 0 := by ext ⟨t, tm, u0, um, v, vm⟩; simp [lagPartialTm_def, L]
  have hLV : lagPartialV L = fun q ↦ -q.2.2.2.2.2 := by
    ext ⟨t, tm, u0, um, v, vm⟩; rw [lagPartialV_def]
    exact ((((hasDerivAt_id v).mul_const vm).const_sub (u0 * um)).congr_deriv (by ring)).deriv
  have hLVm : lagPartialVm L = fun q ↦ -q.2.2.2.2.1 := by
    ext ⟨t, tm, u0, um, v, vm⟩; rw [lagPartialVm_def]
    exact ((((hasDerivAt_id vm).const_mul v).const_sub (u0 * um)).congr_deriv (by ring)).deriv
  have hLVVm : ∀ q, lagPartialVm (lagPartialV L) q = -1 := by
    rintro ⟨t, tm, u0, um, v, vm⟩; rw [hLV, lagPartialVm_def]; dsimp only
    exact (((hasDerivAt_id vm).const_sub 0 |>.congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (zero_sub s).symm)).deriv
  have hinv : X.IsDelayLagInvariant L := by
    rw [PlanarVectorField.isDelayLagInvariant_iff]; rintro ⟨t, tm, u0, um, v, vm⟩
    rw [PlanarVectorField.delayLagInvarianceExpr_def, PlanarVectorField.prolongDelayLag_def]
    simp [X, hLT, hLTm]
  have hmom : delayMomentumSum L Real.pi Real.cos = fun s ↦ -2 * Real.sin s := by
    ext s; rw [delayMomentumSum_def, hLV, hLVm, delayJet1_def, delayJet1_def]
    simp only [deriv_cos_eq, Real.sin_sub_pi, Real.sin_add_pi]; ring
  have hL_curve : (fun s ↦ L (delayJet1 Real.cos Real.pi s)) = fun s ↦ 2 * Real.sin s ^ 2 - 1 := by
    ext s; rw [delayJet1_def]; simp only [L, deriv_cos_eq, Real.cos_sub_pi, Real.sin_sub_pi]
    nlinarith [Real.sin_sq_add_cos_sq s]
  have hhoriz : ∀ t : ℝ, horizCurve L Real.pi Real.cos t = 0 := fun t ↦ by
    have hprod : (fun s ↦ deriv Real.cos s * delayMomentumSum L Real.pi Real.cos s) =
        fun s ↦ 2 * Real.sin s ^ 2 := by ext s; rw [hmom, deriv_cos_eq]; ring
    have hd1 := (hasDerivAt_sin_sq t).const_mul 2
    have hd2 : HasDerivAt (fun s ↦ 2 * Real.sin s ^ 2 - 1)
        (2 * (2 * Real.sin t * Real.cos t)) t := by simpa using hd1.sub_const (1 : ℝ)
    rw [horizCurve_def, hLT, hLTm, hprod, hL_curve, hd1.deriv, hd2.deriv]; simp
  have hd_printed : deriv (secondSpecialNoetherPrinted X L Real.pi Real.cos) (Real.pi / 4) = 4 := by
    have hfn : secondSpecialNoetherPrinted X L Real.pi Real.cos =
        fun s ↦ 4 * Real.sin s ^ 2 - 1 := by
      ext s; rw [secondSpecialNoetherPrinted_def, congr_fun hL_curve s, hmom, deriv_cos_eq]
      simp only [X, PlanarVectorField.paramTrans_xi]; ring
    have hd4 : HasDerivAt (fun s ↦ 4 * Real.sin s ^ 2 - 1)
        (4 * (2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4))) (Real.pi / 4) := by
      simpa using ((hasDerivAt_sin_sq (Real.pi / 4)).const_mul 4).sub_const (1 : ℝ)
    have h2 : 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 := by
      rw [← Real.sin_two_mul, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hfn, hd4.deriv]; linarith
  refine ⟨hL_cd, hLVVm, Real.pi_pos, Real.contDiff_cos, hinv, fun _ _ ↦ rfl, hhoriz,
    fun t ↦ by simp [X, hLTm], hd_printed, fun t ↦ ?_⟩
  rw [delayNoetherCharge_def, congr_fun hL_curve t, hmom, deriv_cos_eq]
  simp only [X, PlanarVectorField.paramTrans_xi, PlanarVectorField.paramTrans_eta]; ring
end Papers.arxiv_2302_05589
