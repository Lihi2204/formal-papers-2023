module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger R Dullin, "The Lagrange top and the
   fifth Painlev\'e equation", arXiv:2310.05533 (v1), https://arxiv.org/abs/2310.05533v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Papers.arxiv_2310_05533.ConfluentHeun
public import Papers.arxiv_2310_05533.PainleveV

import PaperLib.Analysis.SpecialFunctions.Airy
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Pole Linearization, Bessel–Kummer Reductions, and Gyroscopic Hopf Stability

Formalization of the pole linearization, Bessel/Kummer reductions, gyroscopic Hopf stability
threshold, and nonlinear pole blow-up equation in Section 6 (`eqn:axiay` and lines 410–453) of
Holger R. Dullin, *"The Lagrange top and the fifth Painlevé equation"* (`arXiv:2310.05533v1`),
under standard Lean axioms. (The qualitative asymptotic regimes for $\tau \to \pm\infty$ at lines
454–504 live in `Papers.arxiv_2310_05533.PainleveVAsymptotics`.)

## Main declarations

- **Pole linearization & time change $t = e^\tau$ (`eqn:axiay`)**: `IsLinearizedPoleTauODE`,
  `IsLinearizedPoleTimeODE`, `isLinearizedPoleTauODE_conj_iff`,
  `isLinearizedPoleTimeODE_conj_iff`, `isLinearizedPoleTimeODE_iff_tauODE`,
  `isLinearizedPoleTauODE_iff_timeODE`, `regularPoleNonlinearTauODE_of_c2sys`,
  `regularPoleNonlinearTimeODE_of_c2sys`, `printed_regularPoleNonlinear_fails_witness`.
- **Bessel ($\delta = 0$) and Kummer ($d \neq 0$) reductions**:
  `regularizedHGFun_zero_singleton_ode`, `linearizedPoleBesselSol`,
  `isLinearizedPoleTimeODE_zero_besselSol`, `isLinearizedPoleTauODE_zero_besselSol`,
  `linearizedPoleBesselSol_zero_ne_zero`, `besselJ_eq_cpow_mul_linearizedPoleBesselSol`,
  `linearizedPoleBesselSol_eq_cpow_neg_mul_besselJ`, `kummer_regularizedHGFun_ode`,
  `linearizedPoleKummerSol`, `linearizedPoleKummerSol_neg`, `isLinearizedPoleTimeODE_kummerSol`,
  `isLinearizedPoleTauODE_kummerSol`, `linearizedPoleKummerSol_zero_ne_zero`,
  `exists_kummer_scale_of_ne_zero`.
- **Autonomous ($t = 1$) gyroscopic / Hopf stability threshold**: `IsAutonomousPoleODE`,
  `autonomousPoleCharPoly`, `isAutonomousPoleODE_exp_iff`,
  `autonomousPoleCharPoly_roots_purelyImaginary_iff`,
  `exists_autonomousPoleCharPoly_root_re_pos_iff`,
  `exists_autonomousPoleCharPoly_root_re_neg_iff`, `norm_exp_autonomousPole_eq_one_of_stable`,
  `exists_unstable_and_stable_autonomousPole_modes`, `upright_sleepingTop_gyroscopic_iff`,
  `hanging_sleepingTop_linearly_stable`.

## Source correspondence & errata

Matches lines 410–453 of Section 6 in `PainleveLagrange.tex`
(`arXiv:2310.05533v1`). In the nonlinear regular pole equation (line 443), eliminating $l$ via
`eqn:C2sys` yields $-\frac{a \dot{\bar a} + \bar a \dot a}{2 a_z^2} (t \dot a + i l_z a)$
without the printed factor of $i$ (`printed_regularPoleNonlinear_fails_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2310_05533

open Filter Set
open scoped ContDiff InnerProductSpace Topology

/-! ### 1. Pole Linearization, Time Change $t = e^\tau$, and Regular Pole Equation -/

section PoleLinearization

private lemma contDiffOn_two_of_hasDerivAt_vec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {y y' y'' : ℝ → E} {s : Set ℝ} (hs : IsOpen s)
    (hy : ∀ t ∈ s, HasDerivAt y (y' t) t) (hy' : ∀ t ∈ s, HasDerivAt (deriv y) (y'' t) t)
    (hy'' : ContinuousOn y'' s) : ContDiffOn ℝ 2 y s := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun t ht ↦ (hy t ht).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
  rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  refine ⟨fun t ht ↦ (hy' t ht).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hy''.congr fun t ht ↦ (hy' t ht).deriv

private lemma hasDerivAt_complex_comp_real {F : ℂ → ℂ} {g : ℝ → ℂ} {F' g' : ℂ} {t : ℝ}
    (hF : HasDerivAt F F' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x : ℝ ↦ F (g x)) (F' * g') t := by
  refine ((hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hg).congr_deriv ?_
  simp [mul_comm]

private lemma log_image_eq_preimage_exp' {s : Set ℝ} (hs_pos : s ⊆ Set.Ioi 0) :
    Real.log '' s = Real.exp ⁻¹' s := by
  ext τ; exact ⟨by rintro ⟨t, ht, rfl⟩; change Real.exp _ ∈ s; rwa [Real.exp_log (hs_pos ht)],
    fun hτ ↦ ⟨Real.exp τ, hτ, Real.log_exp τ⟩⟩

private lemma isOpen_log_image_iff' {s : Set ℝ} (hs_pos : s ⊆ Set.Ioi 0) :
    IsOpen (Real.log '' s) ↔ IsOpen s := by
  constructor
  · intro hu
    have hs_eq : s = Set.Ioi 0 ∩ Real.log ⁻¹' (Real.log '' s) := by
      ext t; exact ⟨fun ht ↦ ⟨hs_pos ht, mem_image_of_mem _ ht⟩,
        fun ⟨ht, ⟨ξ, hξ, hlog⟩⟩ ↦ (Real.log_injOn_pos ht (hs_pos hξ) hlog.symm) ▸ hξ⟩
    rw [hs_eq]
    exact isOpen_iff_mem_nhds.mpr fun t ⟨ht_pos, ht_log⟩ ↦ inter_mem (isOpen_Ioi.mem_nhds ht_pos)
      ((Real.continuousAt_log ht_pos.ne').preimage_mem_nhds (hu.mem_nhds ht_log))
  · intro hs; rw [log_image_eq_preimage_exp' hs_pos]; exact hs.preimage Real.continuous_exp

/-- Classical $C^2$ solution predicate for the pole-linearized $S^2$ ODE in logarithmic time
$\tau$: $a''(\tau) + i l_z a'(\tau) - s_z (c e^\tau + 2 d e^{2\tau} s_z) a(\tau) = 0$. -/
def IsLinearizedPoleTauODE (sz lz c d : ℝ) (a : ℝ → ℂ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
    ∀ τ ∈ s, deriv (deriv a) τ + Complex.I * (lz : ℂ) * deriv a τ -
      (sz : ℂ) * ((c : ℂ) * (Real.exp τ : ℂ) +
        2 * (d : ℂ) * (Real.exp (2 * τ) : ℂ) * (sz : ℂ)) * a τ = 0

/-- Definitional expansion of `IsLinearizedPoleTauODE`. -/
theorem isLinearizedPoleTauODE_def (sz lz c d : ℝ) (a : ℝ → ℂ) (s : Set ℝ) :
    IsLinearizedPoleTauODE sz lz c d a s = (IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
      ∀ τ ∈ s, deriv (deriv a) τ + Complex.I * (lz : ℂ) * deriv a τ -
        (sz : ℂ) * ((c : ℂ) * (Real.exp τ : ℂ) +
          2 * (d : ℂ) * (Real.exp (2 * τ) : ℂ) * (sz : ℂ)) * a τ = 0) := rfl

/-- Characterization of `IsLinearizedPoleTauODE`. -/
@[simp, grind =]
theorem isLinearizedPoleTauODE_iff {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ} :
    IsLinearizedPoleTauODE sz lz c d a s ↔ IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
      ∀ τ ∈ s, deriv (deriv a) τ + Complex.I * (lz : ℂ) * deriv a τ -
        (sz : ℂ) * ((c : ℂ) * (Real.exp τ : ℂ) +
          2 * (d : ℂ) * (Real.exp (2 * τ) : ℂ) * (sz : ℂ)) * a τ = 0 := Iff.rfl

/-- Classical $C^2$ solution predicate for the pole-linearized $S^2$ ODE in original time
$t = e^\tau$ (`eqn:axiay`):
$t \ddot{a}(t) + (1 + i l_z) \dot{a}(t) - s_z (c + 2 d t s_z) a(t) = 0$. -/
def IsLinearizedPoleTimeODE (sz lz c d : ℝ) (a : ℝ → ℂ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
    ∀ t ∈ s, (t : ℂ) * deriv (deriv a) t + (1 + Complex.I * (lz : ℂ)) * deriv a t -
      (sz : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (sz : ℂ)) * a t = 0

/-- Definitional expansion of `IsLinearizedPoleTimeODE`. -/
theorem isLinearizedPoleTimeODE_def (sz lz c d : ℝ) (a : ℝ → ℂ) (s : Set ℝ) :
    IsLinearizedPoleTimeODE sz lz c d a s = (IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
      ∀ t ∈ s, (t : ℂ) * deriv (deriv a) t + (1 + Complex.I * (lz : ℂ)) * deriv a t -
        (sz : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (sz : ℂ)) * a t = 0) := rfl

/-- Characterization of `IsLinearizedPoleTimeODE`. -/
@[simp, grind =]
theorem isLinearizedPoleTimeODE_iff {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ} :
    IsLinearizedPoleTimeODE sz lz c d a s ↔ IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
      ∀ t ∈ s, (t : ℂ) * deriv (deriv a) t + (1 + Complex.I * (lz : ℂ)) * deriv a t -
        (sz : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (sz : ℂ)) * a t = 0 := Iff.rfl

/-- Openness of the domain of `IsLinearizedPoleTauODE`. -/
theorem IsLinearizedPoleTauODE.isOpen {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ}
    (ha : IsLinearizedPoleTauODE sz lz c d a s) : IsOpen s := ha.1

/-- $C^2$ regularity of `IsLinearizedPoleTauODE`. -/
theorem IsLinearizedPoleTauODE.contDiffOn {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ}
    (ha : IsLinearizedPoleTauODE sz lz c d a s) : ContDiffOn ℝ 2 a s := ha.2.1

/-- Pointwise differential equation for `IsLinearizedPoleTauODE`. -/
theorem IsLinearizedPoleTauODE.ode_eq {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ}
    (ha : IsLinearizedPoleTauODE sz lz c d a s) {τ : ℝ} (hτ : τ ∈ s) :
    deriv (deriv a) τ + Complex.I * (lz : ℂ) * deriv a τ -
      (sz : ℂ) * ((c : ℂ) * (Real.exp τ : ℂ) +
        2 * (d : ℂ) * (Real.exp (2 * τ) : ℂ) * (sz : ℂ)) * a τ = 0 := ha.2.2 τ hτ

/-- Openness of the domain of `IsLinearizedPoleTimeODE`. -/
theorem IsLinearizedPoleTimeODE.isOpen {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ}
    (ha : IsLinearizedPoleTimeODE sz lz c d a s) : IsOpen s := ha.1

/-- $C^2$ regularity of `IsLinearizedPoleTimeODE`. -/
theorem IsLinearizedPoleTimeODE.contDiffOn {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ}
    (ha : IsLinearizedPoleTimeODE sz lz c d a s) : ContDiffOn ℝ 2 a s := ha.2.1

/-- Pointwise differential equation for `IsLinearizedPoleTimeODE`. -/
theorem IsLinearizedPoleTimeODE.ode_eq {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ}
    (ha : IsLinearizedPoleTimeODE sz lz c d a s) {t : ℝ} (ht : t ∈ s) :
    (t : ℂ) * deriv (deriv a) t + (1 + Complex.I * (lz : ℂ)) * deriv a t -
      (sz : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (sz : ℂ)) * a t = 0 := ha.2.2 t ht

private lemma deriv_conj_eq {a : ℝ → ℂ} {s : Set ℝ} (hs : IsOpen s) (ha : ContDiffOn ℝ 2 a s)
    {x : ℝ} (hx : x ∈ s) :
    deriv (fun u ↦ starRingEnd ℂ (a u)) x = starRingEnd ℂ (deriv a x) ∧
      deriv (deriv (fun u ↦ starRingEnd ℂ (a u))) x = starRingEnd ℂ (deriv (deriv a) x) := by
  have hd1 : ∀ u ∈ s, HasDerivAt (fun v ↦ starRingEnd ℂ (a v)) (starRingEnd ℂ (deriv a u)) u :=
    fun u hu ↦ Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u
      ((ha.contDiffAt (hs.mem_nhds hu)).differentiableAt (by decide)).hasDerivAt
  have had_d := ((ha.deriv_of_isOpen hs (by decide)).contDiffAt
    (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hd2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    had_d.hasDerivAt).congr_of_eventuallyEq
    (eventuallyEq_of_mem (hs.mem_nhds hx) fun u hu ↦ (hd1 u hu).deriv)
  exact ⟨(hd1 x hx).deriv, hd2.deriv⟩

/-- Complex conjugation reverses the sign of $l_z$ in `IsLinearizedPoleTauODE` (bridging
$a = a_x + i a_y$ and $\bar a = a_x - i a_y$). -/
theorem isLinearizedPoleTauODE_conj_iff {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ} :
    IsLinearizedPoleTauODE sz lz c d (fun τ ↦ starRingEnd ℂ (a τ)) s ↔
      IsLinearizedPoleTauODE sz (-lz) c d a s := by
  have haux : ∀ {l : ℝ} {f : ℝ → ℂ}, IsLinearizedPoleTauODE sz l c d f s →
      IsLinearizedPoleTauODE sz (-l) c d (fun τ ↦ starRingEnd ℂ (f τ)) s := by
    intro l f hf
    refine ⟨hf.isOpen, Complex.conjCLE.contDiff.comp_contDiffOn hf.contDiffOn, fun τ hτ ↦ ?_⟩
    obtain ⟨hd1, hd2⟩ := deriv_conj_eq hf.isOpen hf.contDiffOn hτ
    have hc := congrArg (starRingEnd ℂ) (hf.ode_eq hτ)
    simp only [map_sub, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
      map_zero] at hc
    rw [hd1, hd2]; push_cast at hc ⊢; linear_combination hc
  exact ⟨fun h ↦ by simpa using haux h, fun h ↦ by simpa using haux h⟩

/-- Complex conjugation reverses the sign of $l_z$ in `IsLinearizedPoleTimeODE`. -/
theorem isLinearizedPoleTimeODE_conj_iff {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ} :
    IsLinearizedPoleTimeODE sz lz c d (fun t ↦ starRingEnd ℂ (a t)) s ↔
      IsLinearizedPoleTimeODE sz (-lz) c d a s := by
  have haux : ∀ {l : ℝ} {f : ℝ → ℂ}, IsLinearizedPoleTimeODE sz l c d f s →
      IsLinearizedPoleTimeODE sz (-l) c d (fun t ↦ starRingEnd ℂ (f t)) s := by
    intro l f hf
    refine ⟨hf.isOpen, Complex.conjCLE.contDiff.comp_contDiffOn hf.contDiffOn, fun t ht ↦ ?_⟩
    obtain ⟨hd1, hd2⟩ := deriv_conj_eq hf.isOpen hf.contDiffOn ht
    have hc := congrArg (starRingEnd ℂ) (hf.ode_eq ht)
    simp only [map_sub, map_add, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat, map_zero] at hc
    rw [hd1, hd2]; push_cast at hc ⊢; linear_combination hc
  exact ⟨fun h ↦ by simpa using haux h, fun h ↦ by simpa using haux h⟩

/-- **Exact equivalence between `eqn:axiay` and the $\tau$-linearized pole ODE:** for
`s ⊆ Set.Ioi 0`, `a` solves `IsLinearizedPoleTimeODE` on `s` iff $\tau \mapsto a(e^\tau)$
solves `IsLinearizedPoleTauODE` on `Real.log '' s`. -/
theorem isLinearizedPoleTimeODE_iff_tauODE {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ}
    (hs_pos : s ⊆ Set.Ioi 0) :
    IsLinearizedPoleTimeODE sz lz c d a s ↔
      IsLinearizedPoleTauODE sz lz c d (fun τ ↦ a (Real.exp τ)) (Real.log '' s) := by
  have hu_eq := log_image_eq_preimage_exp' hs_pos
  have mem_s : ∀ {τ : ℝ}, τ ∈ Real.log '' s → Real.exp τ ∈ s := fun hτ ↦ by
    rw [hu_eq] at hτ; exact hτ
  constructor
  · intro ha; have hu_open := (isOpen_log_image_iff' hs_pos).mpr ha.isOpen
    refine ⟨hu_open, ha.contDiffOn.comp Real.contDiff_exp.contDiffOn (fun _ hτ ↦ mem_s hτ),
      fun τ hτ ↦ ?_⟩
    have ht := mem_s hτ
    have hd1 : ∀ x ∈ Real.log '' s, HasDerivAt (fun u ↦ a (Real.exp u))
        ((Real.exp x : ℂ) * deriv a (Real.exp x)) x := fun x hx ↦ by
      refine ((((ha.contDiffOn.contDiffAt (ha.isOpen.mem_nhds (mem_s hx))).differentiableAt
        (by decide)).hasDerivAt.scomp x (Real.hasDerivAt_exp x)).congr_deriv ?_)
      rw [Complex.real_smul]
    have had_d := ((ha.contDiffOn.deriv_of_isOpen ha.isOpen (by decide)).contDiffAt
      (ha.isOpen.mem_nhds ht)).differentiableAt one_ne_zero
    have had_comp : HasDerivAt (fun u ↦ deriv a (Real.exp u))
        ((Real.exp τ : ℂ) * deriv (deriv a) (Real.exp τ)) τ := by
      refine (had_d.hasDerivAt.scomp τ (Real.hasDerivAt_exp τ)).congr_deriv ?_
      rw [Complex.real_smul]
    have hd2 := (((Real.hasDerivAt_exp τ).ofReal_comp.mul had_comp).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hu_open.mem_nhds hτ) fun x hx ↦ (hd1 x hx).deriv))
    have hexp2 : (Real.exp (2 * τ) : ℂ) = (Real.exp τ : ℂ) ^ 2 := by
      rw [two_mul, Real.exp_add]; push_cast; ring
    rw [hd2.deriv, (hd1 τ hτ).deriv, hexp2]
    linear_combination (Real.exp τ : ℂ) * ha.ode_eq ht
  · intro hb; have hs_open := (isOpen_log_image_iff' hs_pos).mp hb.isOpen
    have ha_eqOn : EqOn (fun t ↦ a (Real.exp (Real.log t))) a s := fun t ht ↦ by
      dsimp only; rw [Real.exp_log (hs_pos ht)]
    refine ⟨hs_open, (hb.contDiffOn.comp (Real.contDiffOn_log.mono fun t ht ↦ (hs_pos ht).ne')
      (fun t ht ↦ mem_image_of_mem Real.log ht)).congr ha_eqOn.symm, fun t ht ↦ ?_⟩
    have ht_pos := hs_pos ht; have ht0 : t ≠ 0 := ht_pos.ne'
    have hlog_mem := mem_image_of_mem Real.log ht
    have hd1 : ∀ ξ ∈ s, HasDerivAt a
        (((ξ⁻¹ : ℝ) : ℂ) * deriv (fun u ↦ a (Real.exp u)) (Real.log ξ)) ξ := fun ξ hξ ↦ by
      refine (((((hb.contDiffOn.contDiffAt (hb.isOpen.mem_nhds
        (mem_image_of_mem Real.log hξ))).differentiableAt (by decide)).hasDerivAt.scomp ξ
        (Real.hasDerivAt_log (hs_pos hξ).ne')).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hs_open.mem_nhds hξ) fun _ hx ↦ (ha_eqOn hx).symm)).congr_deriv ?_)
      rw [Complex.real_smul]
    have hbd_d := ((hb.contDiffOn.deriv_of_isOpen hb.isOpen (by decide)).contDiffAt
      (hb.isOpen.mem_nhds hlog_mem)).differentiableAt one_ne_zero
    have hbd_comp : HasDerivAt (fun ξ ↦ deriv (fun u ↦ a (Real.exp u)) (Real.log ξ))
        (((t⁻¹ : ℝ) : ℂ) * deriv (deriv (fun u ↦ a (Real.exp u))) (Real.log t)) t := by
      refine (hbd_d.hasDerivAt.scomp t (Real.hasDerivAt_log ht0)).congr_deriv ?_
      rw [Complex.real_smul]
    have hd2 := (((hasDerivAt_inv ht0).ofReal_comp.mul hbd_comp).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hs_open.mem_nhds ht) fun ξ hξ ↦ (hd1 ξ hξ).deriv))
    have hode := hb.ode_eq hlog_mem
    have hexp_log : (Real.exp (Real.log t) : ℂ) = (t : ℂ) := by rw [Real.exp_log ht_pos]
    have hexp2_log : (Real.exp (2 * Real.log t) : ℂ) = (t : ℂ) ^ 2 := by
      rw [two_mul, Real.exp_add, Real.exp_log ht_pos]; push_cast; ring
    rw [hexp_log, hexp2_log, Real.exp_log ht_pos] at hode
    rw [hd2.deriv, (hd1 t ht).deriv]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    push_cast; field_simp [htC]
    linear_combination hode

/-- Inverse reparameterization between `IsLinearizedPoleTauODE` on `s` and
`IsLinearizedPoleTimeODE` on `Real.exp '' s`. -/
theorem isLinearizedPoleTauODE_iff_timeODE {sz lz c d : ℝ} {a : ℝ → ℂ} {s : Set ℝ} :
    IsLinearizedPoleTauODE sz lz c d a s ↔
      IsLinearizedPoleTimeODE sz lz c d (fun t ↦ a (Real.log t)) (Real.exp '' s) := by
  have hpos : Real.exp '' s ⊆ Set.Ioi 0 := by rintro _ ⟨τ, _, rfl⟩; exact Real.exp_pos τ
  rw [isLinearizedPoleTimeODE_iff_tauODE hpos]
  have himg : Real.log '' (Real.exp '' s) = s := by
    ext τ; exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu,
      fun hτ ↦ ⟨Real.exp τ, mem_image_of_mem _ hτ, Real.log_exp τ⟩⟩
  rw [himg]; refine ⟨fun h ↦ ⟨h.1, h.2.1.congr (fun τ _ ↦ by simp), fun τ hτ ↦ ?_⟩,
    fun h ↦ ⟨h.1, h.2.1.congr (fun τ _ ↦ by simp), fun τ hτ ↦ ?_⟩⟩
  · have hev : (fun u ↦ a (Real.log (Real.exp u))) =ᶠ[𝓝 τ] a :=
      Eventually.of_forall fun u ↦ by simp
    rw [hev.deriv.deriv_eq, hev.deriv_eq]; simpa using h.ode_eq hτ
  · have hev : (fun u ↦ a (Real.log (Real.exp u))) =ᶠ[𝓝 τ] a :=
      Eventually.of_forall fun u ↦ by simp
    have hode := h.ode_eq hτ; rw [hev.deriv.deriv_eq, hev.deriv_eq] at hode; simpa using hode

/-- **Exact nonlinear regular pole equation in $\tau$ (Section 6, lines 438–444):** eliminating
$l$ from `eqn:C2sys` with $a_z^2 + |a|^2 = 1$ ($a_z \neq 0$) yields
$a'' + i l_z a' - a_z U'(a_z) a = -\frac{a \bar a' + \bar a a'}{2 a_z^2} (a' + i l_z a)$
(without an extra factor of $i$). -/
theorem regularPoleNonlinearTauODE_of_c2sys {lz u' az az' : ℝ} {a a' a'' l l' : ℂ}
    (haz : az ≠ 0) (hsphere : 2 * az * az' + (a * starRingEnd ℂ a' + starRingEnd ℂ a * a').re = 0)
    (hreal_im : (a * starRingEnd ℂ a' + starRingEnd ℂ a * a').im = 0)
    (ha1 : a' = Complex.I * (-(lz : ℂ) * a + (az : ℂ) * l))
    (ha2 : a'' = Complex.I * (-(lz : ℂ) * a' + (az' : ℂ) * l + (az : ℂ) * l'))
    (hl1 : l' = Complex.I * (-(u' : ℂ) * a)) :
    a'' + Complex.I * (lz : ℂ) * a' - (az : ℂ) * (u' : ℂ) * a =
      -((a * starRingEnd ℂ a' + starRingEnd ℂ a * a') / (2 * (az : ℂ) ^ 2)) *
        (a' + Complex.I * (lz : ℂ) * a) := by
  have hazC : (az : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haz
  have hnum : a * starRingEnd ℂ a' + starRingEnd ℂ a * a' = (-2 * (az : ℂ) * (az' : ℂ)) := by
    refine Complex.ext ?_ ?_
    · simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
        Complex.ofReal_re, Complex.ofReal_im]; linarith
    · simp [hreal_im]
  rw [hnum, ha2, hl1, ha1]
  field_simp [hazC]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Exact nonlinear regular pole equation in original time $t$ (lines 438–444):**
$t \ddot a + (1 + i l_z) \dot a - a_z (c + 2 d t a_z) a =
-\frac{a \dot{\bar a} + \bar a \dot a}{2 a_z^2} (t \dot a + i l_z a)$. -/
theorem regularPoleNonlinearTimeODE_of_c2sys {t lz c d az azDot : ℝ} {a aDot aDDot l lDot : ℂ}
    (ht : t ≠ 0) (haz : az ≠ 0)
    (hsphere : 2 * az * azDot + (a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot).re = 0)
    (hreal_im : (a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot).im = 0)
    (ha1 : (t : ℂ) * aDot = Complex.I * (-(lz : ℂ) * a + (az : ℂ) * l))
    (ha2 : (t : ℂ) ^ 2 * aDDot + (t : ℂ) * aDot =
      Complex.I * (-(lz : ℂ) * ((t : ℂ) * aDot) + ((t * azDot : ℝ) : ℂ) * l +
        (az : ℂ) * ((t : ℂ) * lDot)))
    (hl1 : (t : ℂ) * lDot = Complex.I * (-((c * t + 2 * d * t ^ 2 * az : ℝ) : ℂ) * a)) :
    (t : ℂ) * aDDot + (1 + Complex.I * (lz : ℂ)) * aDot -
        (az : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (az : ℂ)) * a =
      -((a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot) / (2 * (az : ℂ) ^ 2)) *
        ((t : ℂ) * aDot + Complex.I * (lz : ℂ) * a) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hazC : (az : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr haz
  have htau := regularPoleNonlinearTauODE_of_c2sys (lz := lz) (u' := c * t + 2 * d * t ^ 2 * az)
    (az := az) (az' := t * azDot) (a := a) (a' := (t : ℂ) * aDot)
    (a'' := (t : ℂ) ^ 2 * aDDot + (t : ℂ) * aDot) (l := l) (l' := (t : ℂ) * lDot) haz
    (by
      have hre : (a * starRingEnd ℂ ((t : ℂ) * aDot) +
          starRingEnd ℂ a * ((t : ℂ) * aDot)).re =
          t * (a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot).re := by
        simp only [map_mul, Complex.conj_ofReal]
        have heq : a * ((t : ℂ) * starRingEnd ℂ aDot) + starRingEnd ℂ a * ((t : ℂ) * aDot) =
            (t : ℂ) * (a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot) := by ring
        rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre]; linear_combination t * hsphere)
    (by
      simp only [map_mul, Complex.conj_ofReal]
      have heq : a * ((t : ℂ) * starRingEnd ℂ aDot) + starRingEnd ℂ a * ((t : ℂ) * aDot) =
          (t : ℂ) * (a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot) := by ring
      rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hreal_im]; ring)
    ha1 ha2 hl1
  simp only [map_mul, Complex.conj_ofReal] at htau
  push_cast at htau
  field_simp [htC, hazC] at htau ⊢
  linear_combination htau

/-- **Counterexample witness to the printed $i$ factor on line 443:** on the free $S^2$ geodesic
$a(t) = \sin(\log t)$, $a_z(t) = \cos(\log t)$, $l(t) = -i$ ($l_z = c = d = 0$) at
$t = e^{\pi / 6}$, the exact nonlinear equation holds while the printed RHS with factor $i$
fails. -/
theorem printed_regularPoleNonlinear_fails_witness :
    let θ : ℝ := Real.pi / 6
    let t : ℝ := Real.exp θ
    let a : ℂ := (Real.sin θ : ℂ)
    let az : ℝ := Real.cos θ
    let aDot : ℂ := ((Real.cos θ / t : ℝ) : ℂ)
    let aDDot : ℂ := ((-(Real.sin θ + Real.cos θ) / t ^ 2 : ℝ) : ℂ)
    (t : ℂ) * aDDot + aDot = -((a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot) /
        (2 * (az : ℂ) ^ 2)) * ((t : ℂ) * aDot) ∧
      (t : ℂ) * aDDot + aDot ≠ Complex.I * (((a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot) /
        (2 * (az : ℂ) ^ 2)) * ((t : ℂ) * aDot)) := by
  intro θ t a az aDot aDDot
  have ht : t ≠ 0 := Real.exp_ne_zero θ
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have haz : az ≠ 0 := by dsimp only [az, θ]; rw [Real.cos_pi_div_six]; positivity
  have h1 : (t : ℂ) * aDDot + aDot = (-(Real.sin θ / t) : ℝ) := by
    dsimp only [aDDot, aDot]; push_cast; field_simp [htC]; ring
  have h2_real : ((Real.sin θ * (Real.cos θ / t) + Real.sin θ * (Real.cos θ / t)) /
      (2 * az ^ 2)) * (t * (Real.cos θ / t)) = Real.sin θ / t := by
    have hcos : Real.cos θ ≠ 0 := haz
    dsimp only [az]
    rw [show Real.sin θ * (Real.cos θ / t) + Real.sin θ * (Real.cos θ / t) =
      2 * Real.sin θ * Real.cos θ / t by ring,
      show t * (Real.cos θ / t) = Real.cos θ by field_simp [ht]]
    field_simp [ht, hcos]
  have h2 : ((a * starRingEnd ℂ aDot + starRingEnd ℂ a * aDot) / (2 * (az : ℂ) ^ 2)) *
      ((t : ℂ) * aDot) = ((Real.sin θ / t : ℝ) : ℂ) := by
    dsimp only [a, aDot]; simp only [Complex.conj_ofReal]
    exact_mod_cast h2_real
  refine ⟨by rw [h1, neg_mul, h2]; push_cast; ring, ?_⟩
  rw [h1, h2]; intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re] at him
  have hsin : 0 < Real.sin θ := by dsimp only [θ]; rw [Real.sin_pi_div_six]; norm_num
  have hpos : 0 < Real.sin θ / t := div_pos hsin (Real.exp_pos θ)
  linarith

end PoleLinearization

/-! ### 2. Bessel Reduction ($\delta = 0$) and Confluent Hypergeometric Reduction ($d \neq 0$) -/

section BesselAndKummer

/-- Differential equation $z F''(z) + b F'(z) - F(z) = 0$ for the regularized Bessel-Clifford
hypergeometric function $F(z) = {}_0\tilde{F}_1(; b; z)$ on all of $\mathbb{C}$. -/
theorem regularizedHGFun_zero_singleton_ode (b z : ℂ) :
    z * deriv (deriv (Complex.regularizedHGFun 0 {b})) z +
      b * deriv (Complex.regularizedHGFun 0 {b}) z -
      Complex.regularizedHGFun 0 {b} z = 0 := by
  have hd1 : deriv (Complex.regularizedHGFun 0 {b}) = Complex.regularizedHGFun 0 {b + 1} :=
    funext (Complex.deriv_regularizedHGFun_zero_singleton b)
  have hd2 : deriv (deriv (Complex.regularizedHGFun 0 {b})) z =
      Complex.regularizedHGFun 0 {b + 2} z := by
    rw [hd1, Complex.deriv_regularizedHGFun_zero_singleton, show b + 1 + 1 = b + 2 by ring]
  rw [hd2, Complex.deriv_regularizedHGFun_zero_singleton,
    Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul b z]
  ring

/-- Entire Bessel-Clifford solution $a(t) = {}_0\tilde{F}_1(; 1 + i l_z; s_z c t)$ of the
$\delta = 0$ ($d = 0$) linearized pole ODE `eqn:axiay`. -/
noncomputable def linearizedPoleBesselSol (sz lz c t : ℝ) : ℂ :=
  Complex.regularizedHGFun 0 {1 + Complex.I * (lz : ℂ)} ((sz : ℂ) * (c : ℂ) * (t : ℂ))

/-- Definitional expansion of `linearizedPoleBesselSol`. -/
theorem linearizedPoleBesselSol_def (sz lz c t : ℝ) :
    linearizedPoleBesselSol sz lz c t =
      Complex.regularizedHGFun 0 {1 + Complex.I * (lz : ℂ)} ((sz : ℂ) * (c : ℂ) * (t : ℂ)) := rfl

/-- Evaluation formula for `linearizedPoleBesselSol`. -/
@[simp, grind =]
theorem linearizedPoleBesselSol_apply (sz lz c t : ℝ) :
    linearizedPoleBesselSol sz lz c t =
      Complex.regularizedHGFun 0 {1 + Complex.I * (lz : ℂ)} ((sz : ℂ) * (c : ℂ) * (t : ℂ)) := rfl

/-- **Global Bessel-type solution of `eqn:axiay` for $d = 0$:** `linearizedPoleBesselSol sz lz c`
is a classical $C^2$ solution of `IsLinearizedPoleTimeODE sz lz c 0` on all of `ℝ`. -/
theorem isLinearizedPoleTimeODE_zero_besselSol (sz lz c : ℝ) :
    IsLinearizedPoleTimeODE sz lz c 0 (linearizedPoleBesselSol sz lz c) Set.univ := by
  let b : ℂ := 1 + Complex.I * (lz : ℂ)
  let κ : ℂ := (sz : ℂ) * (c : ℂ)
  have hg : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ κ * (u : ℂ)) κ t := fun t ↦ by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul κ
  have hd1 : ∀ t : ℝ, HasDerivAt (linearizedPoleBesselSol sz lz c)
      (κ * Complex.regularizedHGFun 0 {b + 1} (κ * (t : ℂ))) t := fun t ↦ by
    refine (hasDerivAt_complex_comp_real
      (Complex.hasDerivAt_regularizedHGFun_zero_singleton b (κ * (t : ℂ))) (hg t)).congr_deriv ?_
    ring
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv (linearizedPoleBesselSol sz lz c))
      (κ ^ 2 * Complex.regularizedHGFun 0 {b + 2} (κ * (t : ℂ))) t := fun t ↦ by
    have hdeq : deriv (linearizedPoleBesselSol sz lz c) =
        fun u : ℝ ↦ κ * Complex.regularizedHGFun 0 {b + 1} (κ * (u : ℂ)) :=
      funext fun u ↦ (hd1 u).deriv
    rw [hdeq]
    refine ((hasDerivAt_complex_comp_real
      (Complex.hasDerivAt_regularizedHGFun_zero_singleton (b + 1) (κ * (t : ℂ)))
      (hg t)).const_mul κ).congr_deriv ?_
    rw [show b + 1 + 1 = b + 2 by ring]; ring
  have hcont2 : Continuous (fun t : ℝ ↦ κ ^ 2 *
      Complex.regularizedHGFun 0 {b + 2} (κ * (t : ℂ))) :=
    continuous_const.mul ((Complex.analyticOnNhd_regularizedHGFun_zero (b := {b + 2})).continuousOn
      |>.comp_continuous (continuous_const.mul Complex.continuous_ofReal) fun _ ↦ mem_univ _)
  refine ⟨isOpen_univ, contDiffOn_two_of_hasDerivAt_vec isOpen_univ (fun t _ ↦ hd1 t)
    (fun t _ ↦ hd2 t) hcont2.continuousOn, fun t _ ↦ ?_⟩
  rw [(hd2 t).deriv, (hd1 t).deriv, linearizedPoleBesselSol_apply]
  have hrel := Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul b (κ * (t : ℂ))
  dsimp only [b, κ] at hrel ⊢
  push_cast
  linear_combination -((sz : ℂ) * (c : ℂ)) * hrel

/-- Global $\tau$-domain Bessel-type solution of `IsLinearizedPoleTauODE sz lz c 0` on `ℝ`. -/
theorem isLinearizedPoleTauODE_zero_besselSol (sz lz c : ℝ) :
    IsLinearizedPoleTauODE sz lz c 0 (fun τ ↦ linearizedPoleBesselSol sz lz c (Real.exp τ))
      Set.univ := by
  have htime := (isLinearizedPoleTimeODE_zero_besselSol sz lz c)
  have hsub : Set.Ioi (0 : ℝ) ⊆ Set.univ := subset_univ _
  have hopen : IsLinearizedPoleTimeODE sz lz c 0 (linearizedPoleBesselSol sz lz c) (Set.Ioi 0) :=
    ⟨isOpen_Ioi, htime.contDiffOn.mono hsub, fun t ht ↦ htime.ode_eq (hsub ht)⟩
  have hlog : Real.log '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext τ; exact ⟨fun _ ↦ mem_univ τ, fun _ ↦ ⟨Real.exp τ, Real.exp_pos τ, Real.log_exp τ⟩⟩
  simpa [hlog] using (isLinearizedPoleTimeODE_iff_tauODE Subset.rfl).mp hopen

/-- Non-triviality of `linearizedPoleBesselSol`: at $t = 0$, $a(0) = \Gamma(1 + i l_z)^{-1} \neq 0$
for all $s_z, l_z, c \in \mathbb{R}$. -/
theorem linearizedPoleBesselSol_zero_ne_zero (sz lz c : ℝ) :
    linearizedPoleBesselSol sz lz c 0 ≠ 0 := by
  rw [linearizedPoleBesselSol_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.regularizedHGFun_zero,
    Complex.regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero, Nat.cast_one, one_mul]
  exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp))

/-- **Explicit identity linking `Complex.besselJ` to `linearizedPoleBesselSol`:** whenever
$(w / 2)^2 = -s_z c t$, $J_{i l_z}(w) = (w / 2)^{i l_z} \, a(t)$. -/
theorem besselJ_eq_cpow_mul_linearizedPoleBesselSol (sz lz c t : ℝ) {w : ℂ}
    (hw : (w / 2) ^ 2 = -((sz : ℂ) * (c : ℂ) * (t : ℂ))) :
    Complex.besselJ (Complex.I * (lz : ℂ)) w =
      (w / 2) ^ (Complex.I * (lz : ℂ)) * linearizedPoleBesselSol sz lz c t := by
  rw [Complex.besselJ_def]
  dsimp only
  rw [hw, neg_neg, linearizedPoleBesselSol_apply, add_comm (Complex.I * (lz : ℂ)) 1]

/-- Solved-for-`a(t)` Bessel identity when $w \neq 0$ and $(w / 2)^2 = -s_z c t$:
$a(t) = (w / 2)^{-i l_z} J_{i l_z}(w)$. -/
theorem linearizedPoleBesselSol_eq_cpow_neg_mul_besselJ (sz lz c t : ℝ) {w : ℂ} (hw0 : w ≠ 0)
    (hw : (w / 2) ^ 2 = -((sz : ℂ) * (c : ℂ) * (t : ℂ))) :
    linearizedPoleBesselSol sz lz c t =
      (w / 2) ^ (-Complex.I * (lz : ℂ)) * Complex.besselJ (Complex.I * (lz : ℂ)) w := by
  have hw2 : w / 2 ≠ 0 := div_ne_zero hw0 two_ne_zero
  rw [besselJ_eq_cpow_mul_linearizedPoleBesselSol sz lz c t hw, ← mul_assoc,
    show -Complex.I * (lz : ℂ) = -(Complex.I * (lz : ℂ)) by ring,
    ← Complex.cpow_add _ _ hw2, neg_add_cancel, Complex.cpow_zero, one_mul]

/-- **Kummer's confluent hypergeometric ODE** $z M''(z) + (b_0 - z) M'(z) - a_0 M(z) = 0$ for the
regularized confluent hypergeometric function $M(z) = {}_1\tilde{F}_1(a_0; b_0; z)$. -/
theorem kummer_regularizedHGFun_ode (a₀ b₀ z : ℂ) :
    z * deriv (deriv (Complex.regularizedHGFun {a₀} {b₀})) z +
      (b₀ - z) * deriv (Complex.regularizedHGFun {a₀} {b₀}) z -
      a₀ * Complex.regularizedHGFun {a₀} {b₀} z = 0 :=
  Complex.regularizedHGFun_singleton_ode a₀ b₀ z

/-- Entire Kummer confluent hypergeometric solution
$a(t) = \exp(-\alpha t) \, {}_1\tilde{F}_1(b_0 / 2 + s_z c / (2 \alpha); b_0; 2 \alpha t)$
($b_0 = 1 + i l_z$) of the general linearized pole ODE `eqn:axiay`. -/
noncomputable def linearizedPoleKummerSol (sz lz c : ℝ) (α : ℂ) (t : ℝ) : ℂ :=
  let b₀ : ℂ := 1 + Complex.I * (lz : ℂ)
  let a₀ : ℂ := b₀ / 2 + (sz : ℂ) * (c : ℂ) / (2 * α)
  Complex.exp (-α * (t : ℂ)) * Complex.regularizedHGFun {a₀} {b₀} (2 * α * (t : ℂ))

/-- Definitional expansion of `linearizedPoleKummerSol`. -/
theorem linearizedPoleKummerSol_def (sz lz c : ℝ) (α : ℂ) (t : ℝ) :
    linearizedPoleKummerSol sz lz c α t =
      Complex.exp (-α * (t : ℂ)) *
        Complex.regularizedHGFun
          {(1 + Complex.I * (lz : ℂ)) / 2 + (sz : ℂ) * (c : ℂ) / (2 * α)}
          {1 + Complex.I * (lz : ℂ)} (2 * α * (t : ℂ)) := rfl

/-- Evaluation formula for `linearizedPoleKummerSol`. -/
@[simp, grind =]
theorem linearizedPoleKummerSol_apply (sz lz c : ℝ) (α : ℂ) (t : ℝ) :
    linearizedPoleKummerSol sz lz c α t =
      Complex.exp (-α * (t : ℂ)) *
        Complex.regularizedHGFun
          {(1 + Complex.I * (lz : ℂ)) / 2 + (sz : ℂ) * (c : ℂ) / (2 * α)}
          {1 + Complex.I * (lz : ℂ)} (2 * α * (t : ℂ)) := rfl

/-- Sign invariance of `linearizedPoleKummerSol` under $\alpha \mapsto -\alpha$ via Kummer's first
transformation ($\exp(\alpha t) \, {}_1\tilde{F}_1(b_0/2 - s_z c/(2\alpha); b_0; -2\alpha t) =
\exp(-\alpha t) \, {}_1\tilde{F}_1(b_0/2 + s_z c/(2\alpha); b_0; 2\alpha t)$). -/
theorem linearizedPoleKummerSol_neg (sz lz c : ℝ) {α : ℂ} (hα : α ≠ 0) (t : ℝ) :
    linearizedPoleKummerSol sz lz c (-α) t = linearizedPoleKummerSol sz lz c α t := by
  simp only [linearizedPoleKummerSol_apply]
  set b₀ : ℂ := 1 + Complex.I * (lz : ℂ)
  have ha_sub : b₀ - (b₀ / 2 + (sz : ℂ) * (c : ℂ) / (2 * α)) =
      b₀ / 2 + (sz : ℂ) * (c : ℂ) / (2 * -α) := by field_simp [hα]; ring
  rw [Complex.regularizedHGFun_singleton_kummer_transform
    (b₀ / 2 + (sz : ℂ) * (c : ℂ) / (2 * α)) b₀ (2 * α * (t : ℂ)), ha_sub,
    ← mul_assoc, ← Complex.exp_add]
  congr 2 <;> ring

/-- **Global Kummer solution of `eqn:axiay` for general $d$:** for any $\alpha \in \mathbb{C}$ with
$\alpha^2 = 2 d s_z^2$ and $\alpha \neq 0$, `linearizedPoleKummerSol sz lz c α` solves
`IsLinearizedPoleTimeODE sz lz c d` on all of `ℝ`. -/
theorem isLinearizedPoleTimeODE_kummerSol (sz lz c d : ℝ) {α : ℂ}
    (hα2 : α ^ 2 = 2 * (d : ℂ) * (sz : ℂ) ^ 2) (hα0 : α ≠ 0) :
    IsLinearizedPoleTimeODE sz lz c d (linearizedPoleKummerSol sz lz c α) Set.univ := by
  let b₀ : ℂ := 1 + Complex.I * (lz : ℂ)
  let a₀ : ℂ := b₀ / 2 + (sz : ℂ) * (c : ℂ) / (2 * α)
  let M : ℂ → ℂ := Complex.regularizedHGFun {a₀} {b₀}
  have hM_d1 : ∀ z : ℂ, HasDerivAt M (deriv M z) z := fun z ↦
    (Complex.analyticOnNhd_regularizedHGFun_singleton a₀ b₀ z (mem_univ z)).differentiableAt
      |>.hasDerivAt
  have hM_d1_eq : deriv M = fun z ↦ a₀ * Complex.regularizedHGFun {a₀ + 1} {b₀ + 1} z :=
    funext (Complex.deriv_regularizedHGFun_singleton a₀ b₀)
  have hM_d2 : ∀ z : ℂ, HasDerivAt (deriv M) (deriv (deriv M) z) z := fun z ↦ by
    have hd : DifferentiableAt ℂ (deriv M) z := by
      rw [hM_d1_eq]
      exact (Complex.analyticOnNhd_regularizedHGFun_singleton (a₀ + 1) (b₀ + 1) z
        (mem_univ z)).differentiableAt.const_mul a₀
    exact hd.hasDerivAt
  have hM_d2_cont : Continuous (deriv (deriv M)) := by
    have h2eq : deriv (deriv M) =
        fun z ↦ a₀ * (a₀ + 1) * Complex.regularizedHGFun {a₀ + 2} {b₀ + 2} z := by
      ext z; rw [hM_d1_eq, deriv_const_mul _ (Complex.analyticOnNhd_regularizedHGFun_singleton
        (a₀ + 1) (b₀ + 1) z (mem_univ z)).differentiableAt,
        Complex.deriv_regularizedHGFun_singleton,
        show a₀ + 1 + 1 = a₀ + 2 by ring, show b₀ + 1 + 1 = b₀ + 2 by ring]; ring
    rw [h2eq]
    exact continuous_const.mul ((Complex.analyticOnNhd_regularizedHGFun_singleton
      (a₀ + 2) (b₀ + 2)).continuousOn.comp_continuous continuous_id fun _ ↦ mem_univ _)
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp (-α * (u : ℂ)))
      (-α * Complex.exp (-α * (t : ℂ))) t := fun t ↦ by
    refine (((hasDerivAt_id t).ofReal_comp.const_mul (-α)).cexp).congr_deriv ?_; simp; ring
  have hlin_d : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ 2 * α * (u : ℂ)) (2 * α) t := fun t ↦ by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul (2 * α)
  have hMc_d1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ M (2 * α * (u : ℂ)))
      (2 * α * deriv M (2 * α * (t : ℂ))) t := fun t ↦ by
    refine (hasDerivAt_complex_comp_real (hM_d1 _) (hlin_d t)).congr_deriv ?_; ring
  have hMc_d2 : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ deriv M (2 * α * (u : ℂ)))
      (2 * α * deriv (deriv M) (2 * α * (t : ℂ))) t := fun t ↦ by
    refine (hasDerivAt_complex_comp_real (hM_d2 _) (hlin_d t)).congr_deriv ?_; ring
  have hd1 : ∀ t : ℝ, HasDerivAt (linearizedPoleKummerSol sz lz c α)
      (Complex.exp (-α * (t : ℂ)) *
        (-α * M (2 * α * (t : ℂ)) + 2 * α * deriv M (2 * α * (t : ℂ)))) t := fun t ↦
    ((hexp_d t).mul (hMc_d1 t)).congr_deriv (by ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv (linearizedPoleKummerSol sz lz c α))
      (Complex.exp (-α * (t : ℂ)) * (α ^ 2 * M (2 * α * (t : ℂ)) -
        4 * α ^ 2 * deriv M (2 * α * (t : ℂ)) +
        4 * α ^ 2 * deriv (deriv M) (2 * α * (t : ℂ)))) t := fun t ↦ by
    have hdeq : deriv (linearizedPoleKummerSol sz lz c α) =
        fun u : ℝ ↦ Complex.exp (-α * (u : ℂ)) *
          (-α * M (2 * α * (u : ℂ)) + 2 * α * deriv M (2 * α * (u : ℂ))) :=
      funext fun u ↦ (hd1 u).deriv
    rw [hdeq]
    exact ((hexp_d t).mul (((hMc_d1 t).const_mul (-α)).add
      ((hMc_d2 t).const_mul (2 * α)))).congr_deriv (by dsimp only [Pi.add_apply]; ring)
  have hcont_M : Continuous M :=
    (Complex.analyticOnNhd_regularizedHGFun_singleton a₀ b₀).continuousOn.comp_continuous
      continuous_id fun _ ↦ mem_univ _
  have hcont_dM : Continuous (deriv M) := by
    rw [hM_d1_eq]
    exact continuous_const.mul ((Complex.analyticOnNhd_regularizedHGFun_singleton (a₀ + 1)
      (b₀ + 1)).continuousOn.comp_continuous continuous_id fun _ ↦ mem_univ _)
  have hcont2 : Continuous (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ)) *
      (α ^ 2 * M (2 * α * (t : ℂ)) - 4 * α ^ 2 * deriv M (2 * α * (t : ℂ)) +
        4 * α ^ 2 * deriv (deriv M) (2 * α * (t : ℂ)))) := by fun_prop
  refine ⟨isOpen_univ, contDiffOn_two_of_hasDerivAt_vec isOpen_univ (fun t _ ↦ hd1 t)
    (fun t _ ↦ hd2 t) hcont2.continuousOn, fun t _ ↦ ?_⟩
  rw [(hd2 t).deriv, (hd1 t).deriv, linearizedPoleKummerSol_apply]
  change (t : ℂ) * (Complex.exp (-α * (t : ℂ)) * (α ^ 2 * M (2 * α * (t : ℂ)) -
      4 * α ^ 2 * deriv M (2 * α * (t : ℂ)) + 4 * α ^ 2 * deriv (deriv M) (2 * α * (t : ℂ)))) +
    b₀ * (Complex.exp (-α * (t : ℂ)) *
      (-α * M (2 * α * (t : ℂ)) + 2 * α * deriv M (2 * α * (t : ℂ)))) -
    (sz : ℂ) * ((c : ℂ) + 2 * (d : ℂ) * (t : ℂ) * (sz : ℂ)) *
      (Complex.exp (-α * (t : ℂ)) * M (2 * α * (t : ℂ))) = 0
  have hkum := kummer_regularizedHGFun_ode a₀ b₀ (2 * α * (t : ℂ))
  change (2 * α * (t : ℂ)) * deriv (deriv M) (2 * α * (t : ℂ)) +
    (b₀ - 2 * α * (t : ℂ)) * deriv M (2 * α * (t : ℂ)) - a₀ * M (2 * α * (t : ℂ)) = 0 at hkum
  have ha0_mul : 2 * α * a₀ = α * b₀ + (sz : ℂ) * (c : ℂ) := by
    dsimp only [a₀]; field_simp [hα0]
  linear_combination 2 * α * Complex.exp (-α * (t : ℂ)) * hkum +
    (t : ℂ) * Complex.exp (-α * (t : ℂ)) * M (2 * α * (t : ℂ)) * hα2 +
    Complex.exp (-α * (t : ℂ)) * M (2 * α * (t : ℂ)) * ha0_mul

/-- Global $\tau$-domain Kummer solution of `IsLinearizedPoleTauODE sz lz c d` on `ℝ`. -/
theorem isLinearizedPoleTauODE_kummerSol (sz lz c d : ℝ) {α : ℂ}
    (hα2 : α ^ 2 = 2 * (d : ℂ) * (sz : ℂ) ^ 2) (hα0 : α ≠ 0) :
    IsLinearizedPoleTauODE sz lz c d
      (fun τ ↦ linearizedPoleKummerSol sz lz c α (Real.exp τ)) Set.univ := by
  have htime := isLinearizedPoleTimeODE_kummerSol sz lz c d hα2 hα0
  have hopen : IsLinearizedPoleTimeODE sz lz c d (linearizedPoleKummerSol sz lz c α)
      (Set.Ioi 0) :=
    ⟨isOpen_Ioi, htime.contDiffOn.mono (subset_univ _), fun t ht ↦ htime.ode_eq (mem_univ t)⟩
  have hlog : Real.log '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext τ; exact ⟨fun _ ↦ mem_univ τ, fun _ ↦ ⟨Real.exp τ, Real.exp_pos τ, Real.log_exp τ⟩⟩
  simpa [hlog] using (isLinearizedPoleTimeODE_iff_tauODE Subset.rfl).mp hopen

/-- Non-triviality of `linearizedPoleKummerSol`: at $t = 0$, $a(0) = \Gamma(1 + i l_z)^{-1} \neq 0$
for all $s_z, l_z, c \in \mathbb{R}$ and $\alpha \in \mathbb{C}$. -/
theorem linearizedPoleKummerSol_zero_ne_zero (sz lz c : ℝ) (α : ℂ) :
    linearizedPoleKummerSol sz lz c α 0 ≠ 0 := by
  rw [linearizedPoleKummerSol_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    Complex.regularizedHGFun_zero, Complex.regularizedHGFunCoeff, Multiset.map_singleton,
    ascPochhammer_zero, Polynomial.eval_one, Multiset.prod_singleton, Nat.factorial_zero,
    Nat.cast_one, one_mul, one_div]
  exact inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp))

/-- Non-vacuity of the Kummer scaling hypothesis: whenever $d \neq 0$ and $s_z \neq 0$, there
exists $\alpha \in \mathbb{C} \setminus \{0\}$ with $\alpha^2 = 2 d s_z^2$. -/
theorem exists_kummer_scale_of_ne_zero {sz d : ℝ} (hsz : sz ≠ 0) (hd : d ≠ 0) :
    ∃ α : ℂ, α ^ 2 = 2 * (d : ℂ) * (sz : ℂ) ^ 2 ∧ α ≠ 0 := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · refine ⟨Complex.I * ((Real.sqrt (-2 * d) * sz : ℝ) : ℂ), ?_, ?_⟩
    · have hsq : Real.sqrt (-2 * d) ^ 2 = -2 * d := Real.sq_sqrt (by linarith)
      have hsqC : ((Real.sqrt (-2 * d) : ℝ) : ℂ) ^ 2 = ((-2 * d : ℝ) : ℂ) := by exact_mod_cast hsq
      push_cast
      rw [show (Complex.I * ((Real.sqrt (-2 * d) : ℂ) * (sz : ℂ))) ^ 2 =
        Complex.I ^ 2 * ((Real.sqrt (-2 * d) : ℂ) ^ 2) * (sz : ℂ) ^ 2 by ring,
        Complex.I_sq, hsqC]
      push_cast; ring
    · have hrt : 0 < Real.sqrt (-2 * d) := Real.sqrt_pos.mpr (by linarith)
      exact mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (mul_ne_zero hrt.ne' hsz))
  · refine ⟨((Real.sqrt (2 * d) * sz : ℝ) : ℂ), ?_, ?_⟩
    · have hsq : Real.sqrt (2 * d) ^ 2 = 2 * d := Real.sq_sqrt (by linarith)
      have hsqC : ((Real.sqrt (2 * d) : ℝ) : ℂ) ^ 2 = ((2 * d : ℝ) : ℂ) := by exact_mod_cast hsq
      push_cast
      rw [show ((Real.sqrt (2 * d) : ℂ) * (sz : ℂ)) ^ 2 =
        ((Real.sqrt (2 * d) : ℂ) ^ 2) * (sz : ℂ) ^ 2 by ring, hsqC]
      push_cast; ring
    · have hrt : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.mpr (by linarith)
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hrt.ne' hsz)

end BesselAndKummer

/-! ### 3. Autonomous ($t = 1$) Gyroscopic / Hopf Stability Threshold -/

section AutonomousHopfStability

/-- Autonomous ($t = 1$ / frozen-time) linearized pole ODE
$a''(\tau) + i l_z a'(\tau) - \omega_0 a(\tau) = 0$. -/
def IsAutonomousPoleODE (lz ω₀ : ℝ) (a : ℝ → ℂ) (s : Set ℝ) : Prop :=
  IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
    ∀ τ ∈ s, deriv (deriv a) τ + Complex.I * (lz : ℂ) * deriv a τ - (ω₀ : ℂ) * a τ = 0

/-- Definitional expansion of `IsAutonomousPoleODE`. -/
theorem isAutonomousPoleODE_def (lz ω₀ : ℝ) (a : ℝ → ℂ) (s : Set ℝ) :
    IsAutonomousPoleODE lz ω₀ a s = (IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
      ∀ τ ∈ s, deriv (deriv a) τ + Complex.I * (lz : ℂ) * deriv a τ - (ω₀ : ℂ) * a τ = 0) := rfl

/-- Characterization of `IsAutonomousPoleODE`. -/
@[simp, grind =]
theorem isAutonomousPoleODE_iff {lz ω₀ : ℝ} {a : ℝ → ℂ} {s : Set ℝ} :
    IsAutonomousPoleODE lz ω₀ a s ↔ IsOpen s ∧ ContDiffOn ℝ 2 a s ∧
      ∀ τ ∈ s, deriv (deriv a) τ + Complex.I * (lz : ℂ) * deriv a τ - (ω₀ : ℂ) * a τ = 0 :=
  Iff.rfl

/-- Characteristic polynomial $\mu^2 + i l_z \mu - \omega_0$ of `IsAutonomousPoleODE lz ω₀`. -/
def autonomousPoleCharPoly (lz ω₀ : ℝ) (μ : ℂ) : ℂ :=
  μ ^ 2 + Complex.I * (lz : ℂ) * μ - (ω₀ : ℂ)

/-- Definitional expansion of `autonomousPoleCharPoly`. -/
theorem autonomousPoleCharPoly_def (lz ω₀ : ℝ) (μ : ℂ) :
    autonomousPoleCharPoly lz ω₀ μ = μ ^ 2 + Complex.I * (lz : ℂ) * μ - (ω₀ : ℂ) := rfl

/-- Evaluation formula for `autonomousPoleCharPoly`. -/
@[simp, grind =]
theorem autonomousPoleCharPoly_apply (lz ω₀ : ℝ) (μ : ℂ) :
    autonomousPoleCharPoly lz ω₀ μ = μ ^ 2 + Complex.I * (lz : ℂ) * μ - (ω₀ : ℂ) := rfl

/-- Exponential mode characterization: $\tau \mapsto \exp(\mu \tau)$ solves
`IsAutonomousPoleODE lz ω₀` on `ℝ` iff $\mu^2 + i l_z \mu - \omega_0 = 0$. -/
theorem isAutonomousPoleODE_exp_iff (lz ω₀ : ℝ) (μ : ℂ) :
    IsAutonomousPoleODE lz ω₀ (fun τ ↦ Complex.exp (μ * (τ : ℂ))) Set.univ ↔
      autonomousPoleCharPoly lz ω₀ μ = 0 := by
  have hd1 : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ Complex.exp (μ * (u : ℂ)))
      (μ * Complex.exp (μ * (τ : ℂ))) τ := fun τ ↦ by
    refine (((hasDerivAt_id τ).ofReal_comp.const_mul μ).cexp).congr_deriv ?_; simp; ring
  have hd2 : ∀ τ : ℝ, HasDerivAt (deriv (fun u : ℝ ↦ Complex.exp (μ * (u : ℂ))))
      (μ ^ 2 * Complex.exp (μ * (τ : ℂ))) τ := fun τ ↦ by
    have hdeq : deriv (fun u : ℝ ↦ Complex.exp (μ * (u : ℂ))) =
        fun u : ℝ ↦ μ * Complex.exp (μ * (u : ℂ)) := funext fun u ↦ (hd1 u).deriv
    rw [hdeq]; exact ((hd1 τ).const_mul μ).congr_deriv (by ring)
  have hcont2 : Continuous (fun τ : ℝ ↦ μ ^ 2 * Complex.exp (μ * (τ : ℂ))) := by fun_prop
  constructor
  · intro h
    have h0 := h.2.2 0 (mem_univ 0)
    rw [(hd2 0).deriv, (hd1 0).deriv] at h0
    simpa [autonomousPoleCharPoly_apply] using h0
  · intro hchar
    refine ⟨isOpen_univ, contDiffOn_two_of_hasDerivAt_vec isOpen_univ (fun τ _ ↦ hd1 τ)
      (fun τ _ ↦ hd2 τ) hcont2.continuousOn, fun τ _ ↦ ?_⟩
    rw [(hd2 τ).deriv, (hd1 τ).deriv]
    rw [autonomousPoleCharPoly_apply] at hchar
    linear_combination Complex.exp (μ * (τ : ℂ)) * hchar

private lemma charPoly_re_im_iff (lz ω₀ : ℝ) (μ : ℂ) :
    autonomousPoleCharPoly lz ω₀ μ = 0 ↔
      μ.re ^ 2 - (μ.im + lz / 2) ^ 2 = ω₀ - lz ^ 2 / 4 ∧ μ.re * (2 * μ.im + lz) = 0 := by
  rw [autonomousPoleCharPoly_apply, Complex.ext_iff]
  have hμ : (μ.re : ℂ) + (μ.im : ℂ) * Complex.I = μ := Complex.re_add_im μ
  conv_lhs => rw [← hμ]
  simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.sub_im,
    Complex.add_im, Complex.mul_im, Complex.zero_im]
  exact ⟨fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hre, him⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Gyroscopic / Hopf oscillatory stability threshold:** every characteristic root of
$\mu^2 + i l_z \mu - \omega_0 = 0$ is purely imaginary ($\mathrm{Re}(\mu) = 0$) iff
$4 \omega_0 \le l_z^2$. -/
theorem autonomousPoleCharPoly_roots_purelyImaginary_iff (lz ω₀ : ℝ) :
    (∀ μ : ℂ, autonomousPoleCharPoly lz ω₀ μ = 0 → μ.re = 0) ↔ 4 * ω₀ ≤ lz ^ 2 := by
  constructor
  · intro hall
    by_contra hlt; push Not at hlt
    let r : ℝ := Real.sqrt (4 * ω₀ - lz ^ 2) / 2
    let muPlus : ℂ := (r : ℂ) - ((lz / 2 : ℝ) : ℂ) * Complex.I
    have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
    have hroot : autonomousPoleCharPoly lz ω₀ muPlus = 0 := by
      rw [charPoly_re_im_iff]
      have hre : muPlus.re = r := by simp [muPlus]
      have him : muPlus.im = -lz / 2 := by simp [muPlus]; ring
      rw [hre, him]
      have hsq : Real.sqrt (4 * ω₀ - lz ^ 2) ^ 2 = 4 * ω₀ - lz ^ 2 := Real.sq_sqrt (by linarith)
      refine ⟨by dsimp only [r]; nlinarith [hsq], by ring⟩
    have h0 := hall muPlus hroot
    simp only [muPlus, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero] at h0
    linarith
  · intro hge μ hroot
    obtain ⟨hre, him⟩ := (charPoly_re_im_iff lz ω₀ μ).mp hroot
    rcases mul_eq_zero.mp him with hx0 | hy
    · exact hx0
    · have hy0 : μ.im + lz / 2 = 0 := by linarith
      rw [hy0] at hre
      have hnonpos : μ.re ^ 2 ≤ 0 := by linarith
      nlinarith [sq_nonneg μ.re]

/-- **Hopf destabilization ($\mathrm{Re}(\mu) > 0$) threshold:** there exists a characteristic root
with $\mathrm{Re}(\mu) > 0$ iff $l_z^2 < 4 \omega_0$. -/
theorem exists_autonomousPoleCharPoly_root_re_pos_iff (lz ω₀ : ℝ) :
    (∃ μ : ℂ, autonomousPoleCharPoly lz ω₀ μ = 0 ∧ 0 < μ.re) ↔ lz ^ 2 < 4 * ω₀ := by
  constructor
  · rintro ⟨μ, hroot, hpos⟩
    by_contra hge; push Not at hge
    have h0 := (autonomousPoleCharPoly_roots_purelyImaginary_iff lz ω₀).mpr hge μ hroot
    linarith
  · intro hlt
    let r : ℝ := Real.sqrt (4 * ω₀ - lz ^ 2) / 2
    refine ⟨(r : ℂ) - ((lz / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rw [charPoly_re_im_iff]
      have hsq : Real.sqrt (4 * ω₀ - lz ^ 2) ^ 2 = 4 * ω₀ - lz ^ 2 := Real.sq_sqrt (by linarith)
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.sub_im, Complex.mul_im, mul_one,
        add_zero]
      exact ⟨by dsimp only [r]; nlinarith [hsq], by ring⟩
    · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero]
      have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
      linarith

/-- **Stable-manifold root ($\mathrm{Re}(\mu) < 0$) threshold:** there exists a characteristic root
with $\mathrm{Re}(\mu) < 0$ iff $l_z^2 < 4 \omega_0$. -/
theorem exists_autonomousPoleCharPoly_root_re_neg_iff (lz ω₀ : ℝ) :
    (∃ μ : ℂ, autonomousPoleCharPoly lz ω₀ μ = 0 ∧ μ.re < 0) ↔ lz ^ 2 < 4 * ω₀ := by
  constructor
  · rintro ⟨μ, hroot, hneg⟩
    by_contra hge; push Not at hge
    have h0 := (autonomousPoleCharPoly_roots_purelyImaginary_iff lz ω₀).mpr hge μ hroot
    linarith
  · intro hlt
    let r : ℝ := Real.sqrt (4 * ω₀ - lz ^ 2) / 2
    refine ⟨-(r : ℂ) - ((lz / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · rw [charPoly_re_im_iff]
      have hsq : Real.sqrt (4 * ω₀ - lz ^ 2) ^ 2 = 4 * ω₀ - lz ^ 2 := Real.sq_sqrt (by linarith)
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.sub_im,
        Complex.neg_im, Complex.mul_im, mul_one, add_zero]
      exact ⟨by dsimp only [r]; nlinarith [hsq], by ring⟩
    · simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
      have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (by linarith)) (by norm_num)
      linarith

/-- Above the gyroscopic stability threshold $4 \omega_0 \le l_z^2$, every exponential mode of
`IsAutonomousPoleODE lz ω₀` has constant unit modulus $|\exp(\mu \tau)| = 1$. -/
theorem norm_exp_autonomousPole_eq_one_of_stable {lz ω₀ : ℝ} (hge : 4 * ω₀ ≤ lz ^ 2) {μ : ℂ}
    (hroot : autonomousPoleCharPoly lz ω₀ μ = 0) (τ : ℝ) :
    ‖Complex.exp (μ * (τ : ℂ))‖ = 1 := by
  have hre0 := (autonomousPoleCharPoly_roots_purelyImaginary_iff lz ω₀).mpr hge μ hroot
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    hre0, zero_mul, Real.exp_zero]

/-- Below the gyroscopic stability threshold $l_z^2 < 4 \omega_0$, `IsAutonomousPoleODE lz ω₀`
admits both an exponentially growing mode ($|\exp(\mu_+ \tau)| \to +\infty$) and an exponentially
decaying stable-manifold mode ($|\exp(\mu_- \tau)| \to 0$) as $\tau \to +\infty$. -/
theorem exists_unstable_and_stable_autonomousPole_modes {lz ω₀ : ℝ} (hlt : lz ^ 2 < 4 * ω₀) :
    ∃ muPlus muMinus : ℂ,
      IsAutonomousPoleODE lz ω₀ (fun τ ↦ Complex.exp (muPlus * (τ : ℂ))) Set.univ ∧
      IsAutonomousPoleODE lz ω₀ (fun τ ↦ Complex.exp (muMinus * (τ : ℂ))) Set.univ ∧
      Filter.Tendsto (fun τ : ℝ ↦ ‖Complex.exp (muPlus * (τ : ℂ))‖) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun τ : ℝ ↦ ‖Complex.exp (muMinus * (τ : ℂ))‖) Filter.atTop (𝓝 0) := by
  obtain ⟨muPlus, hrPlus, hpos⟩ := (exists_autonomousPoleCharPoly_root_re_pos_iff lz ω₀).mpr hlt
  obtain ⟨muMinus, hrMinus, hneg⟩ := (exists_autonomousPoleCharPoly_root_re_neg_iff lz ω₀).mpr hlt
  refine ⟨muPlus, muMinus, (isAutonomousPoleODE_exp_iff lz ω₀ muPlus).mpr hrPlus,
    (isAutonomousPoleODE_exp_iff lz ω₀ muMinus).mpr hrMinus, ?_, ?_⟩
  · have hnorm : (fun τ : ℝ ↦ ‖Complex.exp (muPlus * (τ : ℂ))‖) =
        fun τ : ℝ ↦ Real.exp (muPlus.re * τ) := by
      ext τ; rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [hnorm]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hpos)
  · have hnorm : (fun τ : ℝ ↦ ‖Complex.exp (muMinus * (τ : ℂ))‖) =
        fun τ : ℝ ↦ Real.exp (muMinus.re * τ) := by
      ext τ; rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [hnorm]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)

/-- **Upright sleeping top ($s_z = +1, U(z) = g z, g > 0$):** $\omega_0 = s_z U'(1) = g > 0$, so
all modes are purely imaginary iff $l_z^2 \ge 4 g$ and an unstable mode exists iff $l_z^2 < 4 g$. -/
theorem upright_sleepingTop_gyroscopic_iff (lz g : ℝ) :
    let ω₀ := 1 * deriv (harmonicPotential g 0) 1
    ω₀ = g ∧ ((∀ μ : ℂ, autonomousPoleCharPoly lz ω₀ μ = 0 → μ.re = 0) ↔ 4 * g ≤ lz ^ 2) ∧
      ((∃ μ : ℂ, autonomousPoleCharPoly lz ω₀ μ = 0 ∧ 0 < μ.re) ↔ lz ^ 2 < 4 * g) := by
  intro ω₀
  have hω : ω₀ = g := by
    dsimp only [ω₀]; rw [(hasDerivAt_harmonicPotential g 0 1).deriv]; ring
  rw [hω]
  exact ⟨rfl, autonomousPoleCharPoly_roots_purelyImaginary_iff lz g,
    exists_autonomousPoleCharPoly_root_re_pos_iff lz g⟩

/-- **Hanging sleeping top ($s_z = -1, U(z) = g z, g \ge 0$):** $\omega_0 = s_z U'(-1) = -g \le 0$,
which is linearly stable (purely imaginary characteristic roots) for every spin rate $l_z \in ℝ$. -/
theorem hanging_sleepingTop_linearly_stable (lz : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    let ω₀ := (-1 : ℝ) * deriv (harmonicPotential g 0) (-1)
    ω₀ = -g ∧ ∀ μ : ℂ, autonomousPoleCharPoly lz ω₀ μ = 0 → μ.re = 0 := by
  intro ω₀
  have hω : ω₀ = -g := by
    dsimp only [ω₀]; rw [(hasDerivAt_harmonicPotential g 0 (-1)).deriv]; ring
  exact ⟨hω, hω ▸ (autonomousPoleCharPoly_roots_purelyImaginary_iff lz (-g)).mpr
    (by nlinarith [sq_nonneg lz])⟩

end AutonomousHopfStability

end Papers.arxiv_2310_05533
