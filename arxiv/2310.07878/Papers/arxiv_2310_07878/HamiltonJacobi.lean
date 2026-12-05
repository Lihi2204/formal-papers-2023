module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Smita Sahu, "Coupled Scheme for Linear and
   Hamilton-Jacobi Equations: Theoretical and Numerical Aspects", arXiv:2310.07878 (v1),
   https://arxiv.org/abs/2310.07878. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07878.AdvectionExamples
public import Papers.arxiv_2310_07878.Consistency
public import Papers.arxiv_2310_07878.Stability
public import Papers.arxiv_2310_07878.SwitchingVariation
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Lagrangian / Ultra-Bee Hamilton–Jacobi Schemes, Example 4, and Joint Non-Vacuity

Formalizes Subsection 2.1 (`main_v3.tex:180-202`), Subsection 2.2 (`main_v3.tex:206-222`),
Example 4 (`main_v3.tex:1164-1264`), and the joint non-vacuous instantiation of Propositions 1, 2,
and 3 from Smita Sahu, *"Coupled Scheme for Linear and Hamilton-Jacobi Equations: Theoretical and
Numerical Aspects"* (`arXiv:2310.07878v1`):

1. **Control Hamiltonian & Legendre-transform $P_1$-SL step**: `csSup_control_mul_eq_max`
   (two-speed reduction $\sup_{\alpha \in \mathcal{A}} f(x,\alpha) u_x = \max\{f_m u_x, f_M u_x\}$),
   `fenchelConjugate_linear_hamiltonian`, `fenchelConjugate_abs_hamiltonian`, `slControlStep`,
   minimum attainment, monotonicity, unconditional $L^\infty$ interval invariance, and full-line
   Legendre infimum identity `iInf_legendre_linear_eq_slAdvectStep`.
2. **Example 4**: `hjAbsStep`, `slHJAbsStep`, Legendre infimum bridge
   `iInf_legendre_abs_eq_slHJAbsStep`, 3-point and regular-cell 2-point CFL reductions, coupled
   SL+UB Hamilton–Jacobi updates `coupledHJAbsWBarNext` and `coupledHJAbsWNext` with interval
   preservation, exact Hopf–Lax kink formula `hopfLax_v0Smooth_eq`, non-differentiability at
   $x = 0$, and discrete singularity detection `regularityIndicator_hopfLax_v0Smooth_zero`.
3. **Joint non-vacuity (`joint_propositions_nonvacuous_witness`)**: simultaneously instantiates
   Propositions 1, 2, and 3 on `v0Smooth` with $c = 1$, $\Delta x = 1/20$, $\Delta t = 9/200$, and
   $\delta = 10$.

## Main declarations

- `Papers.arxiv_2310_07878.csSup_control_mul_eq_max`
- `Papers.arxiv_2310_07878.fenchelConjugate_linear_hamiltonian`
- `Papers.arxiv_2310_07878.fenchelConjugate_abs_hamiltonian`
- `Papers.arxiv_2310_07878.slControlStep`
- `Papers.arxiv_2310_07878.isMonotoneGridOperator_slControlStep`
- `Papers.arxiv_2310_07878.slControlStep_mem_Icc`
- `Papers.arxiv_2310_07878.iInf_legendre_linear_eq_slAdvectStep`
- `Papers.arxiv_2310_07878.hjAbsStep`
- `Papers.arxiv_2310_07878.slHJAbsStep`
- `Papers.arxiv_2310_07878.iInf_legendre_abs_eq_slHJAbsStep`
- `Papers.arxiv_2310_07878.slHJAbsStep_eq_min_of_cfl`
- `Papers.arxiv_2310_07878.slHJAbsStep_eq_min_two_of_isRegularCell`
- `Papers.arxiv_2310_07878.coupledHJAbsWBarNext`
- `Papers.arxiv_2310_07878.coupledHJAbsWNext`
- `Papers.arxiv_2310_07878.coupledHJAbsStep_mem_Icc`
- `Papers.arxiv_2310_07878.hopfLax_v0Smooth_eq`
- `Papers.arxiv_2310_07878.not_differentiableAt_hopfLax_v0Smooth_zero`
- `Papers.arxiv_2310_07878.regularityIndicator_hopfLax_v0Smooth_zero`
- `Papers.arxiv_2310_07878.joint_propositions_nonvacuous_witness`

## Source correspondence

Anchored to `main_v3.tex` (`arXiv:2310.07878v1`):
- Subsection 2.1 (lines 180–202): `fenchelConjugate_*`, `slControlStep`,
  `isMonotoneGridOperator_slControlStep`, `slControlStep_mem_Icc`,
  `iInf_legendre_linear_eq_slAdvectStep`, `iInf_legendre_abs_eq_slHJAbsStep`.
- Subsection 2.2 (lines 206–222): `csSup_control_mul_eq_max`.
- Section 4, Example 4 (lines 1164–1264): `hjAbsStep`, `slHJAbsStep`, `coupledHJAbsWBarNext`,
  `coupledHJAbsWNext`, `hopfLax_v0Smooth_eq`, `not_differentiableAt_hopfLax_v0Smooth_zero`,
  `regularityIndicator_hopfLax_v0Smooth_zero`.
-/

public section

namespace Papers.arxiv_2310_07878

open NumericalAnalysis NumericalAnalysis.FiniteVolume

/-! ### 1. Control Hamiltonian Reduction, Legendre Transforms, and General $P_1$-SL Step -/

section ControlSemiLagrangian

/-- Two-speed reduction of a linear-in-gradient optimal-control Hamiltonian: for any nonempty
control set `A` on which `g` is bounded below and above,
`sSup ((fun a ↦ g a * p) '' A) = max (sInf (g '' A) * p) (sSup (g '' A) * p)`. -/
theorem csSup_control_mul_eq_max {α : Type*} {A : Set α} (hA : A.Nonempty) {g : α → ℝ}
    (hBddBelow : BddBelow (g '' A)) (hBddAbove : BddAbove (g '' A)) (p : ℝ) :
    sSup ((fun a ↦ g a * p) '' A) = max (sInf (g '' A) * p) (sSup (g '' A) * p) := by
  set S := (fun a ↦ g a * p) '' A
  have hS : S.Nonempty := hA.image _
  have hgA : (g '' A).Nonempty := hA.image _
  have hInf_le_Sup : sInf (g '' A) ≤ sSup (g '' A) := by
    obtain ⟨a₀, ha₀⟩ := hA
    exact (csInf_le hBddBelow ⟨a₀, ha₀, rfl⟩).trans (le_csSup hBddAbove ⟨a₀, ha₀, rfl⟩)
  rcases lt_trichotomy 0 p with hp | rfl | hp
  · rw [max_eq_right (mul_le_mul_of_nonneg_right hInf_le_Sup hp.le)]
    have hUpper : ∀ y ∈ S, y ≤ sSup (g '' A) * p := by
      rintro _ ⟨a, ha, rfl⟩
      exact mul_le_mul_of_nonneg_right (le_csSup hBddAbove ⟨a, ha, rfl⟩) hp.le
    refine le_antisymm (csSup_le hS hUpper) ((le_div_iff₀ hp).mp (csSup_le hgA ?_))
    rintro _ ⟨a, ha, rfl⟩
    exact (le_div_iff₀ hp).mpr (le_csSup ⟨sSup (g '' A) * p, hUpper⟩ ⟨a, ha, rfl⟩)
  · obtain ⟨a₀, ha₀⟩ := hA
    have hS0 : S = {0} := Set.Subset.antisymm (by rintro _ ⟨a, _, rfl⟩; simp)
      (by rintro _ rfl; exact ⟨a₀, ha₀, by simp⟩)
    simp [S, hS0]
  · rw [max_eq_left (mul_le_mul_of_nonpos_right hInf_le_Sup hp.le)]
    have hnp : 0 < -p := neg_pos.mpr hp
    have hUpper : ∀ y ∈ S, y ≤ sInf (g '' A) * p := by
      rintro _ ⟨a, ha, rfl⟩
      exact mul_le_mul_of_nonpos_right (csInf_le hBddBelow ⟨a, ha, rfl⟩) hp.le
    refine le_antisymm (csSup_le hS hUpper) ?_
    have hdiv : (-sSup S) / (-p) ≤ sInf (g '' A) := by
      refine le_csInf hgA ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [div_le_iff₀ hnp]
      have hle := le_csSup ⟨sInf (g '' A) * p, hUpper⟩ ⟨a, ha, rfl⟩
      linarith
    have hmul := (div_le_iff₀ hnp).mp hdiv
    linarith

private lemma ereal_eq_top_of_forall_gt {z : EReal} (h0 : (0 : EReal) ≤ z)
    (hgt : ∀ r : ℝ, ∃ s : ℝ, |r| + 1 ≤ s ∧ (s : EReal) ≤ z) : z = ⊤ := by
  induction z using EReal.rec with
  | bot => simp at h0
  | coe r =>
    obtain ⟨s, hs, hle⟩ := hgt r
    rw [EReal.coe_le_coe_iff] at hle
    linarith [le_abs_self r]
  | top => rfl

/-- Legendre transform $H^*(a) = \sup_{p \in \mathbb{R}} (a p - c p)$ of $H(p) = c p$: equals $0$
at $a = c$ and $+\infty$ elsewhere, restricting `slControlStep` to `{c}` with $L = 0$. -/
theorem fenchelConjugate_linear_hamiltonian (c a : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun p : ℝ ↦ ((c * p : ℝ) : EReal)) a =
      if a = c then 0 else ⊤ := by
  have h0 : (0 : EReal) ≤
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun p : ℝ ↦ ((c * p : ℝ) : EReal)) a := by
    simpa using TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
      (fun p : ℝ ↦ ((c * p : ℝ) : EReal)) 0 a
  split_ifs with hac
  · subst hac
    refine le_antisymm (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun p ↦ ?_) h0
    rw [LinearMap.mul_apply', ← EReal.coe_sub]
    simp [mul_comm]
  · refine ereal_eq_top_of_forall_gt h0 fun r ↦ ⟨(|r| + 1) / (a - c) * a -
        c * ((|r| + 1) / (a - c)), ?_, ?_⟩
    · have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
      have heq : (|r| + 1) / (a - c) * a - c * ((|r| + 1) / (a - c)) = |r| + 1 := by
        calc _ = (a - c) * ((|r| + 1) / (a - c)) := by ring
          _ = |r| + 1 := mul_div_cancel₀ _ hne
      linarith
    · simpa only [LinearMap.mul_apply', EReal.coe_sub] using
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          (fun q : ℝ ↦ ((c * q : ℝ) : EReal)) ((|r| + 1) / (a - c)) a

/-- Legendre transform $H^*(a) = \sup_{p \in \mathbb{R}} (a p - |c p|)$ of $H(p) = |c p|$: equals
$0$ on $[-|c|, |c|]$ and $+\infty$ outside, justifying control domain `Set.Icc (-|c|) (|c|)`. -/
theorem fenchelConjugate_abs_hamiltonian (c a : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun p : ℝ ↦ ((|c * p| : ℝ) : EReal)) a =
      if |a| ≤ |c| then 0 else ⊤ := by
  have h0 : (0 : EReal) ≤
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun p : ℝ ↦ ((|c * p| : ℝ) : EReal)) a := by
    simpa using TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
      (fun p : ℝ ↦ ((|c * p| : ℝ) : EReal)) 0 a
  split_ifs with habs
  · refine le_antisymm (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun p ↦ ?_) h0
    rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_nonpos]
    have h1 : p * a ≤ |p| * |a| := by rw [← abs_mul]; exact le_abs_self (p * a)
    have h2 : |p| * |a| ≤ |c * p| := by
      rw [abs_mul, mul_comm |c| |p|]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg p)
    linarith
  · have hd : 0 < |a| - |c| := sub_pos.mpr (lt_of_not_ge habs)
    refine ereal_eq_top_of_forall_gt h0 fun r ↦ ?_
    let t : ℝ := (|r| + 1) / (|a| - |c|)
    have ht_pos : 0 < t := div_pos (by positivity) hd
    let p : ℝ := if 0 ≤ a then t else -t
    refine ⟨p * a - |c * p|, ?_, ?_⟩
    · rw [abs_mul]; dsimp [p]; split_ifs with ha
      · rw [abs_of_nonneg ht_pos.le, show t * a - |c| * t = (|a| - |c|) * t by
          rw [abs_of_nonneg ha]; ring, mul_div_cancel₀ _ hd.ne']
      · rw [abs_neg, abs_of_nonneg ht_pos.le, show -t * a - |c| * t = (|a| - |c|) * t by
          rw [abs_of_neg (lt_of_not_ge ha)]; ring, mul_div_cancel₀ _ hd.ne']
    · simpa only [LinearMap.mul_apply', EReal.coe_sub] using
        TauCeti.sub_le_fenchelConjugate (B := LinearMap.mul ℝ ℝ)
          (fun q : ℝ ↦ ((|c * q| : ℝ) : EReal)) p a

/-- General one-step $P_1$ semi-Lagrangian Hamilton–Jacobi / optimal-control update
$u_j^{n+1} = \inf_{a \in A} \{ I_1[u^n](x_j - a \Delta t) + \Delta t \, L(a) \}$. -/
noncomputable def slControlStep (dx dt : ℝ) (A : Set ℝ) (L : ℝ → ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  sInf ((fun a ↦ linearGridInterp dx u (uniformGridNode dx j - a * dt) + dt * L a) '' A)

lemma slControlStep_def (dx dt : ℝ) (A : Set ℝ) (L : ℝ → ℝ) (u : ℤ → ℝ) :
    slControlStep dx dt A L u = fun j : ℤ ↦
      sInf ((fun a ↦ linearGridInterp dx u (uniformGridNode dx j - a * dt) + dt * L a) '' A) := by
  rfl

@[simp, grind =] lemma slControlStep_apply (dx dt : ℝ) (A : Set ℝ) (L : ℝ → ℝ) (u : ℤ → ℝ)
    (j : ℤ) : slControlStep dx dt A L u j =
      sInf ((fun a ↦ linearGridInterp dx u (uniformGridNode dx j - a * dt) + dt * L a) '' A) := by
  rfl

private lemma continuousOn_slControlObj {dx : ℝ} (hdx : 0 < dx) (dt : ℝ) {A : Set ℝ}
    {L : ℝ → ℝ} (hL : ContinuousOn L A) (u : ℤ → ℝ) (j : ℤ) :
    ContinuousOn (fun a ↦ linearGridInterp dx u (uniformGridNode dx j - a * dt) + dt * L a) A :=
  ((continuous_linearGridInterp hdx u).comp
    (continuous_const.sub (continuous_id.mul continuous_const))).continuousOn.add
    (continuousOn_const.mul hL)

/-- For `0 < dx`, nonempty compact `A`, and `ContinuousOn L A`, `slControlStep` attains its
minimum on `A`. -/
theorem exists_mem_eq_slControlStep {dx : ℝ} (hdx : 0 < dx) (dt : ℝ) {A : Set ℝ}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) {L : ℝ → ℝ} (hL : ContinuousOn L A)
    (u : ℤ → ℝ) (j : ℤ) :
    ∃ a ∈ A, linearGridInterp dx u (uniformGridNode dx j - a * dt) + dt * L a =
      slControlStep dx dt A L u j :=
  (hA_comp.image_of_continuousOn (continuousOn_slControlObj hdx dt hL u j)).sInf_mem
    (hA_ne.image _)

/-- `slControlStep` is a monotone grid operator for arbitrary Courant numbers (`0 < dx`). -/
theorem isMonotoneGridOperator_slControlStep {dx : ℝ} (hdx : 0 < dx) (dt : ℝ) {A : Set ℝ}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) {L : ℝ → ℝ} (hL : ContinuousOn L A) :
    IsMonotoneGridOperator (slControlStep dx dt A L) := by
  rw [isMonotoneGridOperator_iff]
  intro u v huv j
  obtain ⟨a, ha, hv_eq⟩ := exists_mem_eq_slControlStep hdx dt hA_ne hA_comp hL v j
  rw [← hv_eq, slControlStep_apply]
  have hbdd := (hA_comp.image_of_continuousOn (continuousOn_slControlObj hdx dt hL u j)).bddBelow
  have hmono := isMonotoneGridInterpolator_linearGridInterp dx huv (uniformGridNode dx j - a * dt)
  exact (csInf_le hbdd ⟨a, ha, rfl⟩).trans (by dsimp only; linarith)

/-- Unconditional $L^\infty$ interval invariance of `slControlStep` for arbitrary Courant numbers
when `L ≥ 0` on compact `A` and `L a₀ = 0` for some `a₀ ∈ A`. -/
theorem slControlStep_mem_Icc {dx dt m M : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt) {A : Set ℝ}
    (hA_comp : IsCompact A) {L : ℝ → ℝ} (hL : ContinuousOn L A)
    (hL_nn : ∀ a ∈ A, 0 ≤ L a) (hL_zero : ∃ a₀ ∈ A, L a₀ = 0) {u : ℤ → ℝ}
    (hu : ∀ k : ℤ, u k ∈ Set.Icc m M) (j : ℤ) :
    slControlStep dx dt A L u j ∈ Set.Icc m M := by
  obtain ⟨a₀, ha₀, hLa₀⟩ := hL_zero
  obtain ⟨a, ha, ha_eq⟩ := exists_mem_eq_slControlStep hdx dt ⟨a₀, ha₀⟩ hA_comp hL u j
  refine ⟨?_, ?_⟩
  · rw [← ha_eq]
    have hI := (linearGridInterp_mem_Icc dx hu (uniformGridNode dx j - a * dt)).1
    linarith [mul_nonneg hdt (hL_nn a ha)]
  · rw [slControlStep_apply]
    have hbdd := (hA_comp.image_of_continuousOn (continuousOn_slControlObj hdx dt hL u j)).bddBelow
    refine (csInf_le hbdd ⟨a₀, ha₀, rfl⟩).trans ?_
    dsimp only; rw [hLa₀, mul_zero, add_zero]
    exact (linearGridInterp_mem_Icc dx hu (uniformGridNode dx j - a₀ * dt)).2

/-- On singleton `{c}` with zero running cost, `slControlStep` specializes to `slAdvectStep`. -/
theorem slControlStep_singleton_zero (dx dt c : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    slControlStep dx dt {c} (fun _ ↦ 0) u j = slAdvectStep dx dt c u j := by
  simp [slControlStep_apply, slAdvectStep_apply]

/-- Full-line Legendre-transform infimum representation for $H(p) = c p$: for `0 < dt`, minimizing
$I_1[u](x_j - a \Delta t) + \Delta t H^*(a)$ over all $a \in \mathbb{R}$ in `EReal` recovers
`slAdvectStep dx dt c u j`. -/
theorem iInf_legendre_linear_eq_slAdvectStep {dt : ℝ} (hdt : 0 < dt) (dx c : ℝ) (u : ℤ → ℝ)
    (j : ℤ) :
    (⨅ a : ℝ, ((linearGridInterp dx u (uniformGridNode dx j - a * dt) : EReal) +
      (dt : EReal) * TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun p : ℝ ↦ ((c * p : ℝ) : EReal)) a)) = (slAdvectStep dx dt c u j : EReal) := by
  have hdt_pos : (0 : EReal) < (dt : EReal) := EReal.coe_pos.mpr hdt
  refine le_antisymm ?_ (le_iInf fun a ↦ ?_)
  · refine (iInf_le _ c).trans ?_
    rw [fenchelConjugate_linear_hamiltonian, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      mul_zero, add_zero, slAdvectStep_apply]
  · rw [fenchelConjugate_linear_hamiltonian]
    split_ifs with hac
    · subst hac; rw [mul_zero, add_zero, slAdvectStep_apply]
    · rw [EReal.mul_top_of_pos hdt_pos, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

end ControlSemiLagrangian

/-! ### 2. Evolutive Hamilton–Jacobi Equation $v_t + |c v_x| = 0$, Coupling, and Kink Onset -/

section EvolutiveHamiltonJacobi

/-- Ultra-Bee Hamilton–Jacobi step for $v_t + |c v_x| = 0$ with extremal speeds $-|c|$ and
$|c|$. -/
noncomputable def hjAbsStep (dx dt c : ℝ) (uBar : ℤ → ℝ) (j : ℤ) : ℝ :=
  ubHJStep (fun _ ↦ courantNumber (-|c|) dt dx) (fun _ ↦ courantNumber (|c|) dt dx) uBar j

lemma hjAbsStep_def (dx dt c : ℝ) (uBar : ℤ → ℝ) : hjAbsStep dx dt c uBar = fun j : ℤ ↦
    ubHJStep (fun _ ↦ courantNumber (-|c|) dt dx) (fun _ ↦ courantNumber (|c|) dt dx) uBar j := by
  rfl

@[simp, grind =] lemma hjAbsStep_apply (dx dt c : ℝ) (uBar : ℤ → ℝ) (j : ℤ) :
    hjAbsStep dx dt c uBar j =
      ubHJStep (fun _ ↦ courantNumber (-|c|) dt dx) (fun _ ↦ courantNumber (|c|) dt dx) uBar j := by
  rfl

/-- $P_1$ semi-Lagrangian Hamilton–Jacobi step for $v_t + |c v_x| = 0$ via `slControlStep` on
`Set.Icc (-|c|) (|c|)` with $L \equiv 0$. -/
noncomputable def slHJAbsStep (dx dt c : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  slControlStep dx dt (Set.Icc (-|c|) (|c|)) (fun _ ↦ 0) u j

lemma slHJAbsStep_def (dx dt c : ℝ) (u : ℤ → ℝ) : slHJAbsStep dx dt c u =
    fun j : ℤ ↦ slControlStep dx dt (Set.Icc (-|c|) (|c|)) (fun _ ↦ 0) u j := by rfl

@[simp, grind =] lemma slHJAbsStep_apply (dx dt c : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    slHJAbsStep dx dt c u j = slControlStep dx dt (Set.Icc (-|c|) (|c|)) (fun _ ↦ 0) u j := by
  rfl

/-- Full-line Legendre-transform infimum representation for $H(p) = |c p|$: for `0 < dx` and
`0 < dt`, minimizing $I_1[u](x_j - a \Delta t) + \Delta t H^*(a)$ over all $a \in \mathbb{R}$ in
`EReal` recovers `slHJAbsStep dx dt c u j`. -/
theorem iInf_legendre_abs_eq_slHJAbsStep {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt) (c : ℝ)
    (u : ℤ → ℝ) (j : ℤ) :
    (⨅ a : ℝ, ((linearGridInterp dx u (uniformGridNode dx j - a * dt) : EReal) +
      (dt : EReal) * TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
        (fun p : ℝ ↦ ((|c * p| : ℝ) : EReal)) a)) = (slHJAbsStep dx dt c u j : EReal) := by
  have hdt_pos : (0 : EReal) < (dt : EReal) := EReal.coe_pos.mpr hdt
  obtain ⟨a₀, ha₀, ha₀_eq⟩ := exists_mem_eq_slControlStep (A := Set.Icc (-|c|) (|c|))
    (L := fun _ ↦ (0 : ℝ)) hdx dt (Set.nonempty_Icc.mpr (by linarith [abs_nonneg c]))
    isCompact_Icc continuousOn_const u j
  have hbdd := (isCompact_Icc.image_of_continuousOn
    (continuousOn_slControlObj (A := Set.Icc (-|c|) (|c|)) (L := fun _ ↦ (0 : ℝ))
      hdx dt continuousOn_const u j)).bddBelow
  refine le_antisymm ?_ (le_iInf fun a ↦ ?_)
  · refine (iInf_le _ a₀).trans ?_
    have ha₀_abs : |a₀| ≤ |c| := abs_le.mpr ha₀
    rw [fenchelConjugate_abs_hamiltonian, ite_eq_left_iff.mpr fun hc ↦ absurd ha₀_abs hc,
      mul_zero, add_zero, slHJAbsStep_apply, ← ha₀_eq, mul_zero, add_zero]
  · rw [fenchelConjugate_abs_hamiltonian]
    split_ifs with habs
    · rw [mul_zero, add_zero, slHJAbsStep_apply, slControlStep_apply, EReal.coe_le_coe_iff]
      exact (csInf_le hbdd ⟨a, abs_le.mp habs, rfl⟩).trans_eq (by simp)
    · rw [EReal.mul_top_of_pos hdt_pos, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Interval preservation for `hjAbsStep` under `|courantNumber c dt dx| ≤ 1`. -/
theorem hjAbsStep_mem_Icc {dx dt c m M : ℝ} (hcfl : |courantNumber c dt dx| ≤ 1)
    {uBar : ℤ → ℝ} (hu : ∀ k : ℤ, uBar k ∈ Set.Icc m M) (j : ℤ) :
    hjAbsStep dx dt c uBar j ∈ Set.Icc m M :=
  ubHJStep_mem_Icc (fun _ ↦ by simpa [courantNumber_apply, abs_div, abs_mul] using hcfl)
    (fun _ ↦ by simpa [courantNumber_apply, abs_div, abs_mul] using hcfl) hu j

/-- `slHJAbsStep` is a monotone grid operator for arbitrary Courant numbers when `0 < dx`. -/
theorem isMonotoneGridOperator_slHJAbsStep {dx : ℝ} (hdx : 0 < dx) (dt c : ℝ) :
    IsMonotoneGridOperator (slHJAbsStep dx dt c) :=
  isMonotoneGridOperator_slControlStep hdx dt
    (Set.nonempty_Icc.mpr (by linarith [abs_nonneg c])) isCompact_Icc continuousOn_const

/-- Unconditional $L^\infty$ interval preservation for `slHJAbsStep` (`0 < dx`, `0 ≤ dt`). -/
theorem slHJAbsStep_mem_Icc {dx dt c m M : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    {u : ℤ → ℝ} (hu : ∀ k : ℤ, u k ∈ Set.Icc m M) (j : ℤ) :
    slHJAbsStep dx dt c u j ∈ Set.Icc m M :=
  slControlStep_mem_Icc hdx hdt isCompact_Icc continuousOn_const (fun _ _ ↦ le_rfl)
    ⟨0, ⟨neg_nonpos.mpr (abs_nonneg c), abs_nonneg c⟩, rfl⟩ hu j

/-- Coupled dual-grid cell-average update for $v_t + |c v_x| = 0$ combining `slHJAbsStep` on
regular cells with `hjAbsStep` on singular cells. -/
noncomputable def coupledHJAbsWBarNext (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) : ℝ :=
  let σ := regularityIndicator δ dx w
  let uIn := coupledSLInput w wBar σPrev
  let ubIn := coupledUBInput w wBar σPrev
  if σ j = 1 ∧ σ (j + 1) = 1 then
    projUB (slHJAbsStep dx dt c uIn j) (slHJAbsStep dx dt c uIn (j + 1))
  else
    hjAbsStep dx dt c ubIn j

lemma coupledHJAbsWBarNext_def (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) :
    coupledHJAbsWBarNext δ dx dt c w wBar σPrev = fun j : ℤ ↦
      let σ := regularityIndicator δ dx w
      let uIn := coupledSLInput w wBar σPrev
      let ubIn := coupledUBInput w wBar σPrev
      if σ j = 1 ∧ σ (j + 1) = 1 then
        projUB (slHJAbsStep dx dt c uIn j) (slHJAbsStep dx dt c uIn (j + 1))
      else
        hjAbsStep dx dt c ubIn j := by rfl

@[simp, grind =] lemma coupledHJAbsWBarNext_apply (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) :
    coupledHJAbsWBarNext δ dx dt c w wBar σPrev j =
      let σ := regularityIndicator δ dx w
      let uIn := coupledSLInput w wBar σPrev
      let ubIn := coupledUBInput w wBar σPrev
      if σ j = 1 ∧ σ (j + 1) = 1 then
        projUB (slHJAbsStep dx dt c uIn j) (slHJAbsStep dx dt c uIn (j + 1))
      else
        hjAbsStep dx dt c ubIn j := by rfl

/-- Coupled nodal update for $v_t + |c v_x| = 0$ using `slHJAbsStep` where `σ_j = 1` and
reconstructing via `projSLGrid` from `coupledHJAbsWBarNext` where `σ_j = 0`. -/
noncomputable def coupledHJAbsWNext (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) : ℝ :=
  if regularityIndicator δ dx w j = 1 then
    slHJAbsStep dx dt c (coupledSLInput w wBar σPrev) j
  else
    projSLGrid (coupledHJAbsWBarNext δ dx dt c w wBar σPrev) j

lemma coupledHJAbsWNext_def (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) :
    coupledHJAbsWNext δ dx dt c w wBar σPrev = fun j : ℤ ↦
      if regularityIndicator δ dx w j = 1 then
        slHJAbsStep dx dt c (coupledSLInput w wBar σPrev) j
      else
        projSLGrid (coupledHJAbsWBarNext δ dx dt c w wBar σPrev) j := by rfl

@[simp, grind =] lemma coupledHJAbsWNext_apply (δ dx dt c : ℝ) (w wBar σPrev : ℤ → ℝ) (j : ℤ) :
    coupledHJAbsWNext δ dx dt c w wBar σPrev j =
      if regularityIndicator δ dx w j = 1 then
        slHJAbsStep dx dt c (coupledSLInput w wBar σPrev) j
      else
        projSLGrid (coupledHJAbsWBarNext δ dx dt c w wBar σPrev) j := by rfl

/-- Global interval preservation for the coupled SL+UB Hamilton–Jacobi update on `[m, M]` under
`0 < dx`, `0 ≤ dt`, and `|courantNumber c dt dx| ≤ 1`. -/
theorem coupledHJAbsStep_mem_Icc {δ dx dt c m M : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hcfl : |courantNumber c dt dx| ≤ 1) {w wBar σPrev : ℤ → ℝ}
    (hw : ∀ k : ℤ, w k ∈ Set.Icc m M) (hwBar : ∀ k : ℤ, wBar k ∈ Set.Icc m M) (j : ℤ) :
    coupledHJAbsWNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M ∧
      coupledHJAbsWBarNext δ dx dt c w wBar σPrev j ∈ Set.Icc m M := by
  have hwBarNext : ∀ i : ℤ, coupledHJAbsWBarNext δ dx dt c w wBar σPrev i ∈ Set.Icc m M :=
      fun i ↦ by
    rw [coupledHJAbsWBarNext_apply]; dsimp only
    split_ifs
    · have h1 := slHJAbsStep_mem_Icc (c := c) hdx hdt
        (coupledSLInput_mem_Icc (σPrev := σPrev) hw hwBar) i
      have h2 := slHJAbsStep_mem_Icc (c := c) hdx hdt
        (coupledSLInput_mem_Icc (σPrev := σPrev) hw hwBar) (i + 1)
      have hp := projUB_mem_Icc
        (slHJAbsStep dx dt c (coupledSLInput w wBar σPrev) i)
        (slHJAbsStep dx dt c (coupledSLInput w wBar σPrev) (i + 1))
      exact ⟨le_trans (le_min h1.1 h2.1) hp.1, le_trans hp.2 (max_le h1.2 h2.2)⟩
    · exact hjAbsStep_mem_Icc hcfl (coupledUBInput_mem_Icc (σPrev := σPrev) hw hwBar) i
  refine ⟨?_, hwBarNext j⟩
  rw [coupledHJAbsWNext_apply]
  split_ifs
  · exact slHJAbsStep_mem_Icc (c := c) hdx hdt
      (coupledSLInput_mem_Icc (σPrev := σPrev) hw hwBar) j
  · exact projSLGrid_mem_Icc_global hwBarNext j

private lemma linearGridInterp_ge_min_on_cell {dx : ℝ} (hdx : 0 < dx) (u : ℤ → ℝ) (k : ℤ)
    (y₁ y₂ y : ℝ) (hy₁ : y₁ ∈ Set.Icc (uniformGridNode dx k) (uniformGridNode dx (k + 1)))
    (hy₂ : y₂ ∈ Set.Icc (uniformGridNode dx k) (uniformGridNode dx (k + 1)))
    (hy : y ∈ Set.Icc y₁ y₂) :
    min (linearGridInterp dx u y₁) (linearGridInterp dx u y₂) ≤ linearGridInterp dx u y := by
  have hy_cell : y ∈ Set.Icc (uniformGridNode dx k) (uniformGridNode dx (k + 1)) :=
    ⟨hy₁.1.trans hy.1, hy.2.trans hy₂.2⟩
  rw [linearGridInterp_eq_cell_convex hdx u k hy₁, linearGridInterp_eq_cell_convex hdx u k hy₂,
    linearGridInterp_eq_cell_convex hdx u k hy_cell]
  set s := (u (k + 1) - u k) / dx
  have haff : ∀ z : ℝ, ((uniformGridNode dx (k + 1) - z) / dx) * u k +
      ((z - uniformGridNode dx k) / dx) * u (k + 1) = u k + s * (z - uniformGridNode dx k) := by
    intro z; have hd : dx ≠ 0 := hdx.ne'
    rw [uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
    dsimp [s]; field_simp; ring
  rw [haff y₁, haff y₂, haff y]
  rcases le_total 0 s with hs | hs
  · exact (min_le_left _ _).trans (by nlinarith [hy.1])
  · exact (min_le_right _ _).trans (by nlinarith [hy.2])

/-- Under CFL (`0 < dx`, `0 ≤ dt`, `|courantNumber c dt dx| ≤ 1`), `slHJAbsStep` equals the
3-point minimum of `u j` and the two extremal advection steps at `±|c|`. -/
theorem slHJAbsStep_eq_min_of_cfl {dx dt c : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hcfl : |courantNumber c dt dx| ≤ 1) (u : ℤ → ℝ) (j : ℤ) :
    slHJAbsStep dx dt c u j =
      min (u j) (min (slAdvectStep dx dt (-|c|) u j) (slAdvectStep dx dt (|c|) u j)) := by
  set S := (fun a ↦ linearGridInterp dx u (uniformGridNode dx j - a * dt) + dt * 0) ''
    Set.Icc (-|c|) (|c|)
  set m₀ := min (u j) (min (slAdvectStep dx dt (-|c|) u j) (slAdvectStep dx dt (|c|) u j))
  have hd_le : |c| * dt ≤ dx := (div_le_one hdx).mp (by
    simpa only [courantNumber_apply, abs_div, abs_mul, abs_of_nonneg hdt, abs_of_pos hdx]
      using hcfl)
  have hnod : linearGridInterp dx u (uniformGridNode dx j) = u j :=
    isNodalGridInterpolator_linearGridInterp hdx.ne' u j
  have hlow : ∀ y ∈ S, m₀ ≤ y := by
    rintro _ ⟨a, ha, rfl⟩
    dsimp only; rw [mul_zero, add_zero]
    rcases le_total 0 a with ha0 | ha0
    · have hmin := linearGridInterp_ge_min_on_cell hdx u (j - 1)
        (uniformGridNode dx j - |c| * dt) (uniformGridNode dx j) (uniformGridNode dx j - a * dt)
        (by rw [show j - 1 + 1 = j by omega, Set.mem_Icc, uniformGridNode_apply,
              uniformGridNode_apply, Int.cast_sub, Int.cast_one]
            exact ⟨by linarith, by nlinarith [abs_nonneg c]⟩)
        (by rw [show j - 1 + 1 = j by omega, Set.mem_Icc, uniformGridNode_apply,
              uniformGridNode_apply, Int.cast_sub, Int.cast_one]; exact ⟨by linarith, le_rfl⟩)
        ⟨by nlinarith [ha.2], by nlinarith⟩
      rw [hnod, ← slAdvectStep_apply] at hmin
      exact le_trans (le_min ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _)) hmin
    · have hmin := linearGridInterp_ge_min_on_cell hdx u j
        (uniformGridNode dx j) (uniformGridNode dx j - (-|c|) * dt) (uniformGridNode dx j - a * dt)
        (by rw [Set.mem_Icc, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add,
              Int.cast_one]; exact ⟨le_rfl, by linarith⟩)
        (by rw [Set.mem_Icc, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add,
              Int.cast_one]; exact ⟨by nlinarith [abs_nonneg c], by linarith⟩)
        ⟨by nlinarith, by nlinarith [ha.1]⟩
      rw [hnod, ← slAdvectStep_apply] at hmin
      exact le_trans (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))) hmin
  have hbdd : BddBelow S := ⟨m₀, hlow⟩
  have hm0 : u j ∈ S := ⟨0, ⟨neg_nonpos.mpr (abs_nonneg c), abs_nonneg c⟩, by
    dsimp only; rw [zero_mul, sub_zero, mul_zero, add_zero, hnod]⟩
  have hmL : slAdvectStep dx dt (-|c|) u j ∈ S :=
    ⟨-|c|, ⟨le_rfl, by linarith [abs_nonneg c]⟩, by simp [slAdvectStep_apply]⟩
  have hmR : slAdvectStep dx dt (|c|) u j ∈ S :=
    ⟨|c|, ⟨by linarith [abs_nonneg c], le_rfl⟩, by simp [slAdvectStep_apply]⟩
  rw [slHJAbsStep_apply, slControlStep_apply]
  exact le_antisymm (le_min (csInf_le hbdd hm0) (le_min (csInf_le hbdd hmL) (csInf_le hbdd hmR)))
    (le_csInf ⟨u j, hm0⟩ hlow)

/-- When `0 ≤ (u j - u (j - 1)) * (u (j + 1) - u j)`, `slHJAbsStep` under CFL reduces to the
2-point minimum of `slAdvectStep` at `-|c|` and `|c|`. -/
theorem slHJAbsStep_eq_min_two_of_monotone {dx dt c : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u : ℤ → ℝ} {j : ℤ}
    (hmono : 0 ≤ (u j - u (j - 1)) * (u (j + 1) - u j)) :
    slHJAbsStep dx dt c u j =
      min (slAdvectStep dx dt (-|c|) u j) (slAdvectStep dx dt (|c|) u j) := by
  rw [slHJAbsStep_eq_min_of_cfl hdx hdt hcfl, min_eq_right_iff]
  have hcfl_pos : |courantNumber (|c|) dt dx| ≤ 1 := by
    simpa [courantNumber_apply, abs_div, abs_mul] using hcfl
  have hcfl_neg : |courantNumber (-|c|) dt dx| ≤ 1 := by
    simpa [courantNumber_apply, abs_div, abs_mul] using hcfl
  have hν_nn : 0 ≤ courantNumber (|c|) dt dx := by rw [courantNumber_apply]; positivity
  have hpos_step : slAdvectStep dx dt (|c|) u j =
      u j - courantNumber (|c|) dt dx * (u j - u (j - 1)) := by
    rw [slAdvectStep_eq_slCFLStep hdx hcfl_pos, slCFLStep_apply,
      ite_eq_left_iff.mpr fun hc ↦ absurd hν_nn hc]; ring
  have hneg_step : slAdvectStep dx dt (-|c|) u j =
      u j + courantNumber (|c|) dt dx * (u (j + 1) - u j) := by
    rw [slAdvectStep_eq_slCFLStep hdx hcfl_neg, slCFLStep_apply, show courantNumber (-|c|) dt dx =
      -courantNumber (|c|) dt dx by simp [courantNumber_apply]; ring]
    split_ifs with h0
    · rw [show courantNumber (|c|) dt dx = 0 by linarith]; ring
    · ring
  by_cases hL : 0 ≤ u j - u (j - 1)
  · exact (min_le_right _ _).trans (by rw [hpos_step]; nlinarith [mul_nonneg hν_nn hL])
  · have hR : u (j + 1) - u j ≤ 0 := by
      by_contra hR_pos
      linarith [mul_neg_of_neg_of_pos (lt_of_not_ge hL) (lt_of_not_ge hR_pos)]
    exact (min_le_left _ _).trans
      (by rw [hneg_step]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hν_nn hR])

/-- Specialization of `slHJAbsStep_eq_min_two_of_monotone` to any regular cell `IsRegularCell`. -/
theorem slHJAbsStep_eq_min_two_of_isRegularCell {δ dx dt c : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hcfl : |courantNumber c dt dx| ≤ 1) {u : ℤ → ℝ} {j : ℤ}
    (hreg : IsRegularCell δ dx u j) :
    slHJAbsStep dx dt c u j =
      min (slAdvectStep dx dt (-|c|) u j) (slAdvectStep dx dt (|c|) u j) := by
  refine slHJAbsStep_eq_min_two_of_monotone hdx hdt hcfl ?_
  have hpos := ((isRegularCell_iff δ dx u j).mp hreg).2.2
  rw [backwardDiff_def, backwardDiff_def, add_sub_cancel_right, smul_eq_mul, smul_eq_mul,
    show (dx⁻¹ * (u j - u (j - 1))) * (dx⁻¹ * (u (j + 1) - u j)) =
      (dx⁻¹) ^ 2 * ((u j - u (j - 1)) * (u (j + 1) - u j)) by ring] at hpos
  have hd2 : 0 < (dx⁻¹) ^ 2 := by positivity
  nlinarith

private lemma v0Smooth_antitone_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    v0Smooth b ≤ v0Smooth a := by
  by_cases hb1 : b ≤ 1
  · have ha1 : |a| ≤ 1 := by rw [abs_of_nonneg ha]; linarith
    have hb_abs : |b| ≤ 1 := by rw [abs_of_nonneg (ha.trans hab)]; exact hb1
    rw [v0Smooth_apply, v0Smooth_apply, ite_eq_left_iff.mpr fun hc ↦ absurd hb_abs hc,
      ite_eq_left_iff.mpr fun hc ↦ absurd ha1 hc]
    exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) 4
  · rw [v0Smooth_eq_zero_of_abs_gt_one (by rw [abs_of_nonneg (ha.trans hab)]; linarith)]
    exact (v0Smooth_mem_Icc a).1

/-- Exact Hopf–Lax evaluation for $v_t + |v_x| = 0$ with initial condition `v0Smooth`: for every
$t \ge 0$ and $x \in \mathbb{R}$, $\inf_{y \in [x - t, x + t]} v_0(y) = v_0(|x| + t)$. -/
theorem hopfLax_v0Smooth_eq {x t : ℝ} (ht : 0 ≤ t) :
    sInf (v0Smooth '' Set.Icc (x - t) (x + t)) = v0Smooth (|x| + t) := by
  let y₀ : ℝ := if 0 ≤ x then x + t else x - t
  have hy₀_mem : y₀ ∈ Set.Icc (x - t) (x + t) := by
    dsimp [y₀]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hy₀_abs : |y₀| = |x| + t := by
    dsimp [y₀]; split_ifs with hx
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
    · rw [abs_of_neg (by linarith), abs_of_neg (lt_of_not_ge hx)]; ring
  have hval_mem : v0Smooth (|x| + t) ∈ v0Smooth '' Set.Icc (x - t) (x + t) :=
    ⟨y₀, hy₀_mem, by simp [v0Smooth_apply, ← hy₀_abs]⟩
  have hlow : ∀ z ∈ v0Smooth '' Set.Icc (x - t) (x + t), v0Smooth (|x| + t) ≤ z := by
    rintro _ ⟨y, hy, rfl⟩
    have hy_abs : |y| ≤ |x| + t :=
      abs_le.mpr ⟨by linarith [hy.1, neg_abs_le x], by linarith [hy.2, le_abs_self x]⟩
    rw [show v0Smooth y = v0Smooth |y| by simp [v0Smooth_apply]]
    exact v0Smooth_antitone_nonneg (abs_nonneg y) hy_abs
  exact le_antisymm (csInf_le ⟨v0Smooth (|x| + t), hlow⟩ hval_mem) (le_csInf ⟨_, hval_mem⟩ hlow)

private lemma not_differentiableAt_of_left_right_deriv {f fL fR : ℝ → ℝ} {x r dL dR : ℝ}
    (hr : 0 < r) (hne : dL ≠ dR)
    (hL_eq : ∀ y ∈ Set.Ioc (x - r) x, f y = fL y) (hL_deriv : HasDerivAt fL dL x)
    (hR_eq : ∀ y ∈ Set.Ico x (x + r), f y = fR y) (hR_deriv : HasDerivAt fR dR x) :
    ¬ DifferentiableAt ℝ f x := by
  intro hd
  have h := hd.hasDerivAt
  have hevL : f =ᶠ[nhdsWithin x (Set.Iio x)] fL :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith)) fun y hy ↦ hL_eq y ⟨hy.1, hy.2.le⟩
  have hevR : f =ᶠ[nhdsWithin x (Set.Ioi x)] fR :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith)) fun y hy ↦ hR_eq y ⟨hy.1.le, hy.2⟩
  have hwL := hL_deriv.hasDerivWithinAt.congr_of_eventuallyEq hevL (hL_eq x ⟨by linarith, le_rfl⟩)
  have hwR := hR_deriv.hasDerivWithinAt.congr_of_eventuallyEq hevR (hR_eq x ⟨le_rfl, by linarith⟩)
  have eqL : dL = deriv f x := by
    simpa using congr_arg (fun L ↦ L 1) ((uniqueDiffWithinAt_Iio x).eq hwL h.hasDerivWithinAt)
  have eqR : dR = deriv f x := by
    simpa using congr_arg (fun L ↦ L 1) ((uniqueDiffWithinAt_Ioi x).eq hwR h.hasDerivWithinAt)
  exact hne (eqL.trans eqR.symm)

/-- Analytical kink onset for $v_t + |v_x| = 0$: for every $t \in (0, 1)$, the Hopf–Lax solution
$x \mapsto \inf_{y \in [x-t, x+t]} v_0(y)$ starting from `v0Smooth` fails to be differentiable at
$x = 0$. -/
theorem not_differentiableAt_hopfLax_v0Smooth_zero {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ¬ DifferentiableAt ℝ (fun x ↦ sInf (v0Smooth '' Set.Icc (x - t) (x + t))) 0 := by
  have hfun : (fun x ↦ sInf (v0Smooth '' Set.Icc (x - t) (x + t))) =
      fun x ↦ v0Smooth (|x| + t) := funext fun _ ↦ hopfLax_v0Smooth_eq ht.1.le
  rw [hfun]
  have ht0 : 0 < t := ht.1
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hd_pos : 0 < 8 * t * (1 - t ^ 2) ^ 3 := by positivity
  have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht.2.le
  refine not_differentiableAt_of_left_right_deriv
    (fL := fun y ↦ v0Smooth (t - y)) (fR := fun y ↦ v0Smooth (y + t))
    (r := 1 - t) (dL := 8 * t * (1 - t ^ 2) ^ 3) (dR := -8 * t * (1 - t ^ 2) ^ 3)
    (by linarith [ht.2]) (by linarith) ?_ ?_ ?_ ?_
  · intro y hy; rw [abs_of_nonpos hy.2, show -y + t = t - y by ring]
  · have hc := (show HasDerivAt v0Smooth
        (if |t - 0| ≤ 1 then -8 * (t - 0) * (1 - (t - 0) ^ 2) ^ 3 else 0) (t - 0) by
        simpa only [sub_zero] using hasDerivAt_v0Smooth_eq t).comp (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id (0 : ℝ)))
    rw [sub_zero, ite_eq_left_iff.mpr fun hc' ↦ absurd ht_abs hc'] at hc
    exact hc.congr_deriv (by ring)
  · intro y hy; rw [abs_of_nonneg hy.1]
  · have hc := (show HasDerivAt v0Smooth
        (if |0 + t| ≤ 1 then -8 * (0 + t) * (1 - (0 + t) ^ 2) ^ 3 else 0) (0 + t) by
        simpa only [zero_add] using hasDerivAt_v0Smooth_eq t).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).add (hasDerivAt_const (0 : ℝ) t))
    rw [zero_add, ite_eq_left_iff.mpr fun hc' ↦ absurd ht_abs hc'] at hc
    exact hc.congr_deriv (by ring)

/-- Discrete singularity detection at the origin $x_0 = 0$: for any threshold `δ : ℝ`, `0 < dx`,
and `0 ≤ t` with `t < 1`, sampling the Hopf–Lax solution of $v_t + |v_x| = 0$ from `v0Smooth` on
`sampleUniformGrid dx` produces `regularityIndicator δ dx ... 0 = 0`, triggering a switch to the
Ultra-Bee branch at cell `0`. -/
theorem regularityIndicator_hopfLax_v0Smooth_zero (δ : ℝ) {dx t : ℝ} (hdx : 0 < dx)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    regularityIndicator δ dx
      (sampleUniformGrid dx (fun x ↦ sInf (v0Smooth '' Set.Icc (x - t) (x + t)))) 0 = 0 := by
  have hfun : (fun x ↦ sInf (v0Smooth '' Set.Icc (x - t) (x + t))) =
      fun x ↦ v0Smooth (|x| + t) := funext fun _ ↦ hopfLax_v0Smooth_eq ht0
  rw [hfun, regularityIndicator_eq_zero_iff, isRegularCell_iff]
  rintro ⟨_, _, hsign⟩
  set u := sampleUniformGrid dx (fun x ↦ v0Smooth (|x| + t))
  have hu0 : u 0 = v0Smooth t := by
    simp [u, sampleUniformGrid_apply, uniformGridNode_apply]
  have hum1 : u (0 - 1) = v0Smooth (dx + t) := by
    simp [u, sampleUniformGrid_apply, uniformGridNode_apply, abs_of_pos hdx]
  have hu1 : u 1 = v0Smooth (dx + t) := by
    simp [u, sampleUniformGrid_apply, uniformGridNode_apply, abs_of_pos hdx]
  change 0 < backwardDiff dx u 0 * backwardDiff dx u (0 + 1) at hsign
  rw [zero_add, backwardDiff_def, backwardDiff_def, show (1 : ℤ) - 1 = 0 by omega,
    hu0, hum1, hu1, smul_eq_mul, smul_eq_mul] at hsign
  have hlt : v0Smooth (dx + t) < v0Smooth t := by
    have ht_abs : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; linarith
    have hpos_t : 0 < v0Smooth t := by
      rw [v0Smooth_apply, ite_eq_left_iff.mpr fun hc ↦ absurd ht_abs hc]
      exact pow_pos (by nlinarith) 4
    by_cases hsum : dx + t ≤ 1
    · have hsum_abs : |dx + t| ≤ 1 := by rw [abs_of_pos (by linarith)]; exact hsum
      rw [v0Smooth_apply, v0Smooth_apply,
        ite_eq_left_iff.mpr fun hc ↦ absurd hsum_abs hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd ht_abs hc]
      exact pow_lt_pow_left₀ (by nlinarith) (by nlinarith) (by norm_num)
    · rw [v0Smooth_eq_zero_of_abs_gt_one (by rw [abs_of_pos (by linarith)]; linarith)]
      exact hpos_t
  have hprod_neg : (dx⁻¹ * (v0Smooth t - v0Smooth (dx + t))) *
      (dx⁻¹ * (v0Smooth (dx + t) - v0Smooth t)) < 0 := by
    rw [show (dx⁻¹ * (v0Smooth t - v0Smooth (dx + t))) *
        (dx⁻¹ * (v0Smooth (dx + t) - v0Smooth t)) =
      -((dx⁻¹ * (v0Smooth t - v0Smooth (dx + t))) ^ 2) by ring]
    have hpos : 0 < dx⁻¹ * (v0Smooth t - v0Smooth (dx + t)) :=
      mul_pos (inv_pos.mpr hdx) (sub_pos.mpr hlt)
    linarith [pow_pos hpos 2]
  linarith

end EvolutiveHamiltonJacobi

/-! ### 3. Joint Non-Vacuous Instantiation of Stability, Total Variation, and Consistency -/

section JointNonVacuity

private lemma ubCellAverage_v0Smooth_mem_Icc {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    ubCellAverage dx v0Smooth j ∈ Set.Icc 0 1 := by
  set a := uniformGridNode dx j
  set b := uniformGridNode dx (j + 1)
  have hba : b - a = dx := by
    simp only [a, b, uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hab : a ≤ b := by linarith
  have hint : IntervalIntegrable v0Smooth MeasureTheory.volume a b :=
    contDiff_two_v0Smooth.continuous.intervalIntegrable a b
  have hlow : (0 : ℝ) ≤ ∫ x in a..b, v0Smooth x :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ (v0Smooth_mem_Icc x).1
  have hupp : ∫ x in a..b, v0Smooth x ≤ dx := by
    calc ∫ x in a..b, v0Smooth x ≤ ∫ _x in a..b, (1 : ℝ) :=
          intervalIntegral.integral_mono hab hint (continuous_const.intervalIntegrable a b)
            fun x ↦ (v0Smooth_mem_Icc x).2
      _ = dx := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hba]
  rw [ubCellAverage_apply, Set.mem_Icc]
  exact ⟨mul_nonneg (inv_nonneg.mpr hdx.le) hlow,
    (mul_le_mul_of_nonneg_left hupp (inv_nonneg.mpr hdx.le)).trans_eq (inv_mul_cancel₀ hdx.ne')⟩

private lemma hasBoundedDiscreteTV_of_zero_outside {v : ℤ → ℝ} (jMin jMax : ℤ)
    (hz : ∀ k : ℤ, k < jMin ∨ jMax < k → v k = 0) : HasBoundedDiscreteTV v := by
  rw [hasBoundedDiscreteTV_iff]
  refine summable_of_ne_finset_zero (s := Finset.Icc (jMin - 1) jMax) fun k hk ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  rw [hz k (by omega), hz (k + 1) (by omega), sub_self, abs_zero]

/-- Joint non-vacuous instantiation on `v0Smooth` with $c = 1$, $\Delta x = 1/20$,
$\Delta t = 9/200$ ($\nu = 9/10 \le 1$), and $\delta = 10$: `w0` and `wBar0` exhibit non-trivial
values and genuine switching ($\sigma_{10} = 1$, $\sigma_0 = 0$), multi-step `[0, 1]` $L^\infty$
stability, bounded discrete total variation with one-step bound `94` and multi-step
`IsTVBOnHorizon` on `[0, 2]` with bound `610`, linear-transport PDE satisfaction, and both
characteristic SL and UB-to-SL switched $O(\Delta x^2)$ consistency bounds. -/
theorem joint_propositions_nonvacuous_witness :
    let c : ℝ := 1
    let dx : ℝ := 1 / 20
    let dt : ℝ := 9 / 200
    let δ : ℝ := 10
    let w0 : ℤ → ℝ := sampleUniformGrid dx v0Smooth
    let wBar0 : ℤ → ℝ := ubCellAverage dx v0Smooth
    let wNext : ℤ → ℝ := coupledWNext δ dx dt c w0 wBar0 (regularityIndicator δ dx w0)
    let u : ℝ → ℝ → ℝ := fun x t ↦ v0Smooth (x - t)
    let X : ℝ → ℝ → ℝ → ℝ := fun x t s ↦ x + c * (s - t)
    (w0 0 = 1 ∧ w0 20 = 0 ∧ regularityIndicator δ dx w0 10 = 1 ∧
        regularityIndicator δ dx w0 0 = 0) ∧
      (∀ (n : ℕ) (k : ℤ),
        (coupledIter δ dx dt c w0 wBar0 n).1 k ∈ Set.Icc 0 1 ∧
          (coupledIter δ dx dt c w0 wBar0 n).2.1 k ∈ Set.Icc 0 1) ∧
      (HasBoundedDiscreteTV w0 ∧ HasBoundedDiscreteTV wBar0 ∧
        HasBoundedDiscreteTV wNext ∧ discreteTotalVariation wNext ≤ 94 ∧
        IsTVBOnHorizon (fun n ↦ (coupledIter δ dx dt c w0 wBar0 n).1) dt 2 610) ∧
      IsLinearTransportOn (fun _ : ℝ × ℝ ↦ c) Set.univ u v0Smooth ∧
      (∀ (n : ℕ) (j : ℤ),
        |advectiveSLConsistencyError u (linearGridInterp dx) X dx dt n j| ≤
          (1 / 8 : ℝ) * 56 * dx ^ 2 / dt) ∧
      |coupledWNext δ dx dt c w0 wBar0 (fun _ ↦ 0) 10 -
          v0Smooth (uniformGridNode dx 10 - c * dt)| ≤
        (7 / 24 : ℝ) * 56 * dx ^ 2 := by
  intro c dx dt δ w0 wBar0 wNext u X
  have hdx : 0 < dx := by norm_num [dx]
  have hdt : 0 < dt := by norm_num [dt]
  have hcfl : |courantNumber c dt dx| ≤ 1 := by rw [courantNumber_apply]; norm_num [c, dt, dx]
  have hw0_Icc : ∀ k : ℤ, w0 k ∈ Set.Icc 0 1 := fun _ ↦ v0Smooth_mem_Icc _
  have hwBar0_Icc : ∀ k : ℤ, wBar0 k ∈ Set.Icc 0 1 := ubCellAverage_v0Smooth_mem_Icc hdx
  have hw0_abs : ∀ k : ℤ, |w0 k| ≤ 1 :=
    fun k ↦ abs_le.mpr ⟨by linarith [(hw0_Icc k).1], (hw0_Icc k).2⟩
  have hwBar0_abs : ∀ k : ℤ, |wBar0 k| ≤ 1 :=
    fun k ↦ abs_le.mpr ⟨by linarith [(hwBar0_Icc k).1], (hwBar0_Icc k).2⟩
  have hreg10 : regularityIndicator δ dx w0 10 = 1 := by
    rw [regularityIndicator_eq_one_iff, isRegularCell_iff]
    simp only [backwardDiff_def, w0, sampleUniformGrid_apply, uniformGridNode_apply,
      v0Smooth_apply, smul_eq_mul, δ, dx]; norm_num
  have hreg0 : regularityIndicator δ dx w0 0 = 0 := by
    rw [regularityIndicator_eq_zero_iff, isRegularCell_iff]
    simp only [backwardDiff_def, w0, sampleUniformGrid_apply, uniformGridNode_apply,
      v0Smooth_apply, smul_eq_mul, δ, dx]; norm_num
  have htail : ∀ k : ℤ, k < -20 ∨ 19 < k → w0 k = 0 ∧ wBar0 k = 0 := by
    intro k hk
    have hcell : ∀ x ∈ Set.Icc (uniformGridNode dx k) (uniformGridNode dx (k + 1)), 1 ≤ |x| := by
      intro x hx
      simp only [Set.mem_Icc, uniformGridNode_apply, Int.cast_add, Int.cast_one, dx] at hx
      rcases hk with hlt | hgt
      · have hle : (k : ℝ) ≤ -21 := by exact_mod_cast (show k ≤ -21 by omega)
        rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]
      · have hge : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 20 ≤ k by omega)
        rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1]
    have hab : uniformGridNode dx k ≤ uniformGridNode dx (k + 1) := by
      simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; linarith
    refine ⟨v0Smooth_eq_zero_of_one_le_abs (hcell _ ⟨le_rfl, hab⟩), ?_⟩
    dsimp [wBar0]
    rw [ubCellAverage_apply, intervalIntegral.integral_congr (g := fun _ : ℝ ↦ (0 : ℝ))
      (fun x hx ↦ v0Smooth_eq_zero_of_one_le_abs (hcell x (by rwa [Set.uIcc_of_le hab] at hx))),
      intervalIntegral.integral_zero, mul_zero]
  have htv_step := prop2_one_step_const_tail_tv_le (δ := δ) (σPrev := regularityIndicator δ dx w0)
    hdx hcfl (-20) 19 hw0_abs hwBar0_abs htail
  have htvb_raw := prop2_coupledIter_compact_isTVBOnHorizon (δ := δ) (T := 2)
    hdx hdt (by norm_num) hcfl (-20) 19 hw0_abs hwBar0_abs htail
  have hfloor : ⌊(2 : ℝ) / dt⌋₊ = 44 := by
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num [dt]
  have htvb : IsTVBOnHorizon (fun n ↦ (coupledIter δ dx dt c w0 wBar0 n).1) dt 2 610 := by
    convert htvb_raw using 1
    rw [hfloor, Int.card_Icc]
    norm_num
  have hv0_diff : Differentiable ℝ v0Smooth := contDiff_two_v0Smooth.differentiable (by norm_num)
  have hu_tr : IsLinearTransportOn (fun _ : ℝ × ℝ ↦ c) Set.univ u v0Smooth := by
    simpa [c, u] using isLinearTransportOn_travellingWave (1 : ℝ) Set.univ hv0_diff
  have hu_diff : Differentiable ℝ (Function.uncurry u) :=
    hv0_diff.comp (differentiable_fst.sub differentiable_snd)
  have hp3 := prop3_consistency (δ := δ) (c := c) (dt := dt) hdx hcfl
    contDiff_two_v0Smooth abs_iteratedDeriv_two_v0Smooth_le
  have hp3_0 := (hp3.2.2.1 0 (fun _ ↦ 0) 10
    (by simpa only [mul_zero, sub_zero] using hreg10) rfl).2
  refine ⟨⟨by simp [w0, sampleUniformGrid_apply, uniformGridNode_apply],
      by simp [w0, sampleUniformGrid_apply, uniformGridNode_apply, dx], hreg10, hreg0⟩,
    prop1_coupledIter_mem_Icc hdx hcfl hw0_Icc hwBar0_Icc,
    ⟨hasBoundedDiscreteTV_of_zero_outside (-20) 19 (fun k hk ↦ (htail k hk).1),
      hasBoundedDiscreteTV_of_zero_outside (-20) 19 (fun k hk ↦ (htail k hk).2),
      htv_step.2.1, htv_step.2.2.1.trans (by rw [Int.card_Icc]; norm_num), htvb⟩,
    hu_tr,
    fun n j ↦ (prop3_case1_sl_characteristic_consistency hdx hdt hu_tr hu_diff
      contDiff_two_v0Smooth abs_iteratedDeriv_two_v0Smooth_le n j).2,
    by simpa only [mul_zero, sub_zero, zero_add] using hp3_0⟩

end JointNonVacuity

end Papers.arxiv_2310_07878
