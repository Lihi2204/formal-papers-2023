module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Zachary Serlin, Makai Mann, Jake
   Gonzales, Kwesi Rutledge, Nicholas Roy, Chuchu Fan, "How to Train Your Neural Control Barrier
   Function: Learning Safety Filters for Complex Input-Constrained Systems", arXiv:2310.15478,
   https://arxiv.org/abs/2310.15478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15478.PolicyValueCBF
public import PaperLib.Analysis.Viscosity.Semijet

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient

/-!
# Discounted Policy Value Function, Bellman Contraction, and Hamilton–Jacobi Viscosity PDE

Formalization of Section III-C and Appendix A of So et al. (`arXiv:2310.15478v1`):

1. **Discounted maximum-over-time value function (Eqs. `(16)`–`(17)`)**:
   - `discountedIntegralTerm h φ lam t x₀ := ∫ s in 0..t, lam * exp (-lam * s) * h (φ s x₀)`
   - `discountedStepReturn h φ lam t x₀ :=`
     `discountedIntegralTerm h φ lam t x₀ + exp (-lam * t) * h (φ t x₀)`
   - `discountedPolicyValue h φ lam x₀ :=`
     `sSup (Set.range fun t : ℝ≥0 ↦ discountedStepReturn h φ lam t x₀)`
   - Undiscounted specialization `discountedPolicyValue_zero` (`λ = 0` recovers `policyValue`),
     boundedness `IsTrajCostBounded`, and lower bound `self_le_discountedPolicyValue`.
2. **Discounted dynamic programming and Bellman contraction (Eq. `(A.8)`, Section III-C)**:
   - `discountedPolicyValue_dynamicProgramming` proving Eq. `(A.8)`;
   - `not_eq_pncbf_disc_loss` witnessing that Eq. `(19)` fails when
     $h \equiv -1$ because it omits $+ e^{-\lambda s} h(x_s)$ inside $\sup_{0 \le s \le t}$;
   - `discountedBellmanOp` and its strict contraction estimate `abs_discountedBellmanOp_sub_le`
     with rate $e^{-\lambda t} < 1$ for $\lambda > 0, t > 0$.
3. **Theorem 3 (Eq. `(A.9)`): Viscosity solution of the discounted HJ PDE**:
   - `discountedHJHamiltonian` for
     $\max\{h(x) - V(x),\; \langle \nabla V(x), f(x) + g(x)\pi(x) \rangle - \lambda(V(x) - h(x))\}$;
   - `discountedPolicyValue_viscosity_supersolution` (`F ≤ 0` when touched from below);
   - `discountedPolicyValue_viscosity_subsolution` (`0 ≤ F` when touched from above);
   - `discountedPolicyValue_viscosity_solution` (Theorem 3) and the undiscounted corollary
     `policyValue_viscosity_solution` (`λ = 0`, Eq. `(12)`).

## Main declarations

* `Papers.arxiv_2310_15478.discountedIntegralTerm`,
  `Papers.arxiv_2310_15478.discountedStepReturn`,
  `Papers.arxiv_2310_15478.discountedPolicyValue`,
  `Papers.arxiv_2310_15478.IsTrajCostBounded`.
* `Papers.arxiv_2310_15478.discountedPolicyValue_zero`,
  `Papers.arxiv_2310_15478.self_le_discountedPolicyValue`,
  `Papers.arxiv_2310_15478.discountedPolicyValue_dynamicProgramming`,
  `Papers.arxiv_2310_15478.not_eq_pncbf_disc_loss`.
* `Papers.arxiv_2310_15478.discountedBellmanOp`,
  `Papers.arxiv_2310_15478.abs_discountedBellmanOp_sub_le`.
* `Papers.arxiv_2310_15478.discountedHJHamiltonian`,
  `Papers.arxiv_2310_15478.discountedPolicyValue_viscosity_supersolution`,
  `Papers.arxiv_2310_15478.discountedPolicyValue_viscosity_subsolution`,
  `Papers.arxiv_2310_15478.discountedPolicyValue_viscosity_solution`,
  `Papers.arxiv_2310_15478.policyValue_viscosity_solution`.

## Source correspondence

- `arXiv:2310.15478v1`:
  - Section III-C Eqs. `(16)`–`(19)`: `discountedIntegralTerm`,
    `discountedPolicyValue`, `discountedPolicyValue_zero`, `discountedBellmanOp`,
    `abs_discountedBellmanOp_sub_le`, `not_eq_pncbf_disc_loss`.
  - Appendix A Eqs. `(A.1)`–`(A.8)`: `discountedPolicyValue_dynamicProgramming`.
  - Appendix A Theorem 3 (Eq. `(A.9)`):
    `discountedHJHamiltonian`, `discountedPolicyValue_viscosity_supersolution`,
    `discountedPolicyValue_viscosity_subsolution`, `discountedPolicyValue_viscosity_solution`.
-/

public section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient NNReal

namespace Papers.arxiv_2310_15478

/-! ## 1. Discounted Maximum-Over-Time Cost and Dynamic Programming -/

section DiscountedValue

variable {E U : Type*}

/-- Running discounted integral term `∫₀ᵗ λ e^{-λ s} h(φ(s, x₀)) ds` (Eq. `(17)`). -/
noncomputable def discountedIntegralTerm (h : E → ℝ) (φ : ℝ → E → E) (lam t : ℝ) (x₀ : E) : ℝ :=
  ∫ s in (0 : ℝ)..t, lam * Real.exp (-lam * s) * h (φ s x₀)

/-- Definitional equality for `discountedIntegralTerm`. -/
theorem discountedIntegralTerm_def (h : E → ℝ) (φ : ℝ → E → E) (lam t : ℝ) (x₀ : E) :
    discountedIntegralTerm h φ lam t x₀ =
      ∫ s in (0 : ℝ)..t, lam * Real.exp (-lam * s) * h (φ s x₀) := by
  rw [discountedIntegralTerm]

@[simp] theorem discountedIntegralTerm_zero_left (h : E → ℝ) (φ : ℝ → E → E) (t : ℝ) (x₀ : E) :
    discountedIntegralTerm h φ 0 t x₀ = 0 := by
  simp [discountedIntegralTerm_def]

@[simp] theorem discountedIntegralTerm_zero_right (h : E → ℝ) (φ : ℝ → E → E) (lam : ℝ) (x₀ : E) :
    discountedIntegralTerm h φ lam 0 x₀ = 0 := by
  simp [discountedIntegralTerm_def]

/-- Finite-horizon discounted return `∫₀ᵗ λ e^{-λ s} h(φ(s, x₀)) ds + e^{-λ t} h(φ(t, x₀))`. -/
noncomputable def discountedStepReturn (h : E → ℝ) (φ : ℝ → E → E) (lam t : ℝ) (x₀ : E) : ℝ :=
  discountedIntegralTerm h φ lam t x₀ + Real.exp (-lam * t) * h (φ t x₀)

/-- Definitional equality for `discountedStepReturn`. -/
theorem discountedStepReturn_def (h : E → ℝ) (φ : ℝ → E → E) (lam t : ℝ) (x₀ : E) :
    discountedStepReturn h φ lam t x₀ =
      discountedIntegralTerm h φ lam t x₀ + Real.exp (-lam * t) * h (φ t x₀) := by
  simp only [discountedStepReturn]

@[simp] theorem discountedStepReturn_zero_left (h : E → ℝ) (φ : ℝ → E → E) (t : ℝ) (x₀ : E) :
    discountedStepReturn h φ 0 t x₀ = h (φ t x₀) := by
  simp [discountedStepReturn_def]

@[simp] theorem discountedStepReturn_zero_right (h : E → ℝ) (φ : ℝ → E → E) (lam : ℝ) (x₀ : E) :
    discountedStepReturn h φ lam 0 x₀ = h (φ 0 x₀) := by
  simp [discountedStepReturn_def]

/-- Discounted maximum-over-time policy value function
`V^{h,π}_λ(x₀) := sup_{t ≥ 0} { ∫₀ᵗ λ e^{-λ s} h(φ(s, x₀)) ds + e^{-λ t} h(φ(t, x₀)) }`
(Eq. `(16)`). -/
noncomputable def discountedPolicyValue (h : E → ℝ) (φ : ℝ → E → E) (lam : ℝ) (x₀ : E) : ℝ :=
  sSup (Set.range fun t : ℝ≥0 ↦ discountedStepReturn h φ lam t x₀)

/-- Definitional equality for `discountedPolicyValue`. -/
theorem discountedPolicyValue_def (h : E → ℝ) (φ : ℝ → E → E) (lam : ℝ) (x₀ : E) :
    discountedPolicyValue h φ lam x₀ =
      sSup (Set.range fun t : ℝ≥0 ↦ discountedStepReturn h φ lam t x₀) := by
  simp only [discountedPolicyValue]

/-- Setting `λ = 0` recovers the undiscounted policy value function `policyValue h φ x₀`. -/
@[simp] theorem discountedPolicyValue_zero (h : E → ℝ) (φ : ℝ → E → E) (x₀ : E) :
    discountedPolicyValue h φ 0 x₀ = policyValue h φ x₀ := by
  simp [discountedPolicyValue_def, policyValue_def]

/-- Uniform boundedness of `|h(φ(t, x₀))|` along trajectories starting in `X`, guaranteeing
finiteness of `discountedPolicyValue` for every `λ ≥ 0`. -/
def IsTrajCostBounded (h : E → ℝ) (X : Set E) (φ : ℝ → E → E) : Prop :=
  ∀ x₀ ∈ X, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |h (φ t x₀)| ≤ M

/-- Definitional equality for `IsTrajCostBounded`. -/
theorem isTrajCostBounded_def (h : E → ℝ) (X : Set E) (φ : ℝ → E → E) :
    IsTrajCostBounded h X φ =
      ∀ x₀ ∈ X, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → |h (φ t x₀)| ≤ M := by
  rw [IsTrajCostBounded]

/-- Uniform trajectory boundedness implies boundedness above for the undiscounted value. -/
theorem IsTrajCostBounded.isTrajCostBddAbove {h : E → ℝ} {X : Set E} {φ : ℝ → E → E}
    (hb : IsTrajCostBounded h X φ) : IsTrajCostBddAbove h X φ := by
  rw [isTrajCostBounded_def] at hb
  rw [isTrajCostBddAbove_iff]
  intro x₀ hx₀
  obtain ⟨M, _, hM⟩ := hb x₀ hx₀
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (le_abs_self _).trans (hM t t.2)

private lemma integral_mul_exp_neg (lam t : ℝ) :
    ∫ s in (0 : ℝ)..t, lam * Real.exp (-lam * s) = 1 - Real.exp (-lam * t) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ -Real.exp (-lam * r)) (lam * Real.exp (-lam * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ -lam * r) (-lam) s := by
      simpa using (hasDerivAt_id s).const_mul (-lam)
    convert (h1.exp.neg) using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ lam * Real.exp (-lam * s))
      MeasureTheory.volume 0 t := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

section NormedFlow

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommMonoid U] [Module ℝ U]
variable [TopologicalSpace U]
variable {f : E → E} {g : E → U →L[ℝ] E} {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}

private lemma continuousOn_traj_cost (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    {x₀ : E} (hx₀ : x₀ ∈ X) :
    ContinuousOn (fun s : ℝ ↦ h (φ s x₀)) (Ici 0) :=
  hh.comp (hφ.continuousOn hx₀) fun _ hs ↦ hφ.mem_domain hx₀ hs

private lemma intervalIntegrable_discounted_traj (hφ : IsClosedLoopFlow f g X π φ)
    (hh : ContinuousOn h X) {x₀ : E} (hx₀ : x₀ ∈ X) (lam : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ lam * Real.exp (-lam * s) * h (φ s x₀))
      MeasureTheory.volume a b := by
  have hcont : ContinuousOn (fun s : ℝ ↦ lam * Real.exp (-lam * s) * h (φ s x₀)) (Ici 0) := by
    refine ContinuousOn.mul ?_ (continuousOn_traj_cost hφ hh hx₀)
    fun_prop
  refine (hcont.mono ?_).intervalIntegrable
  intro s hs
  rw [Set.mem_uIcc] at hs
  rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact ha.trans h1
  · exact hb.trans h1

/-- Boundedness above of `t ↦ discountedStepReturn h φ lam t x₀` on `ℝ≥0` when `0 ≤ lam`. -/
theorem bddAbove_discountedStepReturn (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    (hb : IsTrajCostBounded h X φ) {x₀ : E} (hx₀ : x₀ ∈ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    BddAbove (Set.range fun t : ℝ≥0 ↦ discountedStepReturn h φ lam t x₀) := by
  obtain ⟨M, _, hM⟩ := hb x₀ hx₀
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  have ht : 0 ≤ (t : ℝ) := t.2
  rw [discountedStepReturn_def, discountedIntegralTerm_def]
  have hint_le : ∫ s in (0 : ℝ)..(t : ℝ), lam * Real.exp (-lam * s) * h (φ s x₀) ≤
      ∫ s in (0 : ℝ)..(t : ℝ), lam * Real.exp (-lam * s) * M := by
    refine intervalIntegral.integral_mono_on ht
      (intervalIntegrable_discounted_traj hφ hh hx₀ lam le_rfl ht) ?_ fun s hs ↦ ?_
    · exact (by fun_prop : Continuous fun s : ℝ ↦ lam * Real.exp (-lam * s) * M).intervalIntegrable
        0 t
    · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM s hs.1))
        (mul_nonneg hlam (Real.exp_pos _).le)
  have hint_const : ∫ s in (0 : ℝ)..(t : ℝ), lam * Real.exp (-lam * s) * M =
      (1 - Real.exp (-lam * t)) * M := by
    rw [intervalIntegral.integral_mul_const, integral_mul_exp_neg]
  have hexp_le : Real.exp (-lam * t) * h (φ t x₀) ≤ Real.exp (-lam * t) * M :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM t ht)) (Real.exp_pos _).le
  linarith

/-- Pointwise lower bound `discountedStepReturn h φ lam t x₀ ≤ discountedPolicyValue h φ lam x₀`
for `0 ≤ t` and `0 ≤ lam`. -/
theorem le_discountedPolicyValue (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    (hb : IsTrajCostBounded h X φ) {x₀ : E} (hx₀ : x₀ ∈ X) {lam t : ℝ}
    (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    discountedStepReturn h φ lam t x₀ ≤ discountedPolicyValue h φ lam x₀ :=
  le_csSup (bddAbove_discountedStepReturn hφ hh hb hx₀ hlam) ⟨(⟨t, ht⟩ : ℝ≥0), rfl⟩

/-- Upper bound characterization `discountedPolicyValue h φ lam x₀ ≤ c ↔ ∀ t ≥ 0, ...`. -/
theorem discountedPolicyValue_le_iff (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    (hb : IsTrajCostBounded h X φ) {x₀ : E} (hx₀ : x₀ ∈ X) {lam c : ℝ} (hlam : 0 ≤ lam) :
    discountedPolicyValue h φ lam x₀ ≤ c ↔
      ∀ t : ℝ, 0 ≤ t → discountedStepReturn h φ lam t x₀ ≤ c := by
  rw [discountedPolicyValue_def,
    csSup_le_iff (bddAbove_discountedStepReturn hφ hh hb hx₀ hlam) (Set.range_nonempty _)]
  refine ⟨fun hle t ht ↦ hle (discountedStepReturn h φ lam t x₀) ⟨(⟨t, ht⟩ : ℝ≥0), rfl⟩, ?_⟩
  rintro hle _ ⟨t, rfl⟩
  exact hle t t.2

/-- **Lower bound by instantaneous cost (Eq. `(A.11)`)**: `h(x₀) ≤ V^{h,π}_λ(x₀)`. -/
theorem self_le_discountedPolicyValue (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    (hb : IsTrajCostBounded h X φ) {x₀ : E} (hx₀ : x₀ ∈ X) {lam : ℝ} (hlam : 0 ≤ lam) :
    h x₀ ≤ discountedPolicyValue h φ lam x₀ := by
  have h0 := le_discountedPolicyValue hφ hh hb hx₀ hlam le_rfl
  simpa [hφ.apply_zero hx₀] using h0

/-- Semigroup splitting identity for `discountedStepReturn` on `0 ≤ t, Δ`. -/
theorem discountedStepReturn_add (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    {x₀ : E} (hx₀ : x₀ ∈ X) (lam : ℝ) {t Δ : ℝ} (ht : 0 ≤ t) (hΔ : 0 ≤ Δ) :
    discountedStepReturn h φ lam (t + Δ) x₀ =
      discountedIntegralTerm h φ lam t x₀ +
        Real.exp (-lam * t) * discountedStepReturn h φ lam Δ (φ t x₀) := by
  rw [discountedStepReturn_def, discountedIntegralTerm_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_discounted_traj hφ hh hx₀ lam le_rfl ht)
      (intervalIntegrable_discounted_traj hφ hh hx₀ lam ht (add_nonneg ht hΔ))]
  have hshift :
      ∫ s in t..(t + Δ), lam * Real.exp (-lam * s) * h (φ s x₀) =
        ∫ u in (0 : ℝ)..Δ, lam * Real.exp (-lam * (t + u)) * h (φ (t + u) x₀) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun s : ℝ ↦ lam * Real.exp (-lam * s) * h (φ s x₀)) t (a := 0) (b := Δ)
    simpa [add_zero] using hcomp.symm
  have hcongr :
      ∫ u in (0 : ℝ)..Δ, lam * Real.exp (-lam * (t + u)) * h (φ (t + u) x₀) =
        ∫ u in (0 : ℝ)..Δ,
          Real.exp (-lam * t) * (lam * Real.exp (-lam * u) * h (φ u (φ t x₀))) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hΔ] at hu
    rw [hφ.semigroup hx₀ hu.1 ht,
      show -lam * (t + u) = -lam * t + -lam * u by ring, Real.exp_add]
    ring
  rw [hshift, hcongr, intervalIntegral.integral_const_mul,
    hφ.semigroup hx₀ hΔ ht, show -lam * (t + Δ) = -lam * t + -lam * Δ by ring, Real.exp_add]
  simp only [discountedStepReturn_def, discountedIntegralTerm_def]
  ring

/-- **Discounted dynamic programming equation (Eq. `(A.8)`)**:
for `0 ≤ lam`, `x₀ ∈ X`, and `0 ≤ t`,
`V^{h,π}_λ(x₀) = max (sSup {discountedStepReturn h φ lam r x₀ | 0 ≤ r ≤ t})`
`(discountedIntegralTerm h φ lam t x₀ + exp (-lam * t) * V^{h,π}_λ(φ t x₀))`. -/
theorem discountedPolicyValue_dynamicProgramming (hφ : IsClosedLoopFlow f g X π φ)
    (hh : ContinuousOn h X) (hb : IsTrajCostBounded h X φ)
    {x₀ : E} (hx₀ : x₀ ∈ X) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) :
    discountedPolicyValue h φ lam x₀ =
      max (sSup {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ y = discountedStepReturn h φ lam r x₀})
        (discountedIntegralTerm h φ lam t x₀ +
          Real.exp (-lam * t) * discountedPolicyValue h φ lam (φ t x₀)) := by
  set S : Set ℝ :=
    {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ y = discountedStepReturn h φ lam r x₀}
  have hS_ne : S.Nonempty := ⟨discountedStepReturn h φ lam 0 x₀, 0, le_rfl, ht, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨discountedPolicyValue h φ lam x₀, ?_⟩
    rintro _ ⟨r, hr, _, rfl⟩
    exact le_discountedPolicyValue hφ hh hb hx₀ hlam hr
  refine le_antisymm ?_ ?_
  · rw [discountedPolicyValue_le_iff hφ hh hb hx₀ hlam]
    intro r hr
    rcases le_total r t with hrt | htr
    · exact le_sup_of_le_left (le_csSup hS_bdd ⟨r, hr, hrt, rfl⟩)
    · have hdecomp : r = t + (r - t) := by ring
      rw [hdecomp, discountedStepReturn_add hφ hh hx₀ lam ht (sub_nonneg.mpr htr)]
      refine le_sup_of_le_right ?_
      gcongr
      exact le_discountedPolicyValue hφ hh hb (hφ.mem_domain hx₀ ht) hlam (sub_nonneg.mpr htr)
  · refine max_le (csSup_le hS_ne ?_) ?_
    · rintro _ ⟨r, hr, _, rfl⟩
      exact le_discountedPolicyValue hφ hh hb hx₀ hlam hr
    · have hexp_pos : 0 < Real.exp (-lam * t) := Real.exp_pos _
      rw [← le_sub_iff_add_le', mul_comm (Real.exp (-lam * t)), ← le_div_iff₀ hexp_pos,
        discountedPolicyValue_le_iff hφ hh hb (hφ.mem_domain hx₀ ht) hlam]
      intro Δ hΔ
      rw [le_div_iff₀ hexp_pos, mul_comm _ (Real.exp (-lam * t)), le_sub_iff_add_le',
        ← discountedStepReturn_add hφ hh hx₀ lam ht hΔ]
      exact le_discountedPolicyValue hφ hh hb hx₀ hlam (add_nonneg ht hΔ)

end NormedFlow

/-- **Disproof of Eq. `(19)`**: omitting `+ e^{-λ s} h(x_s)` inside
`sup_{0 ≤ s ≤ t}` fails on the constant negative cost `h ≡ -1` at `λ = 1, t = 0`, where
`V^{h,π}_λ(x₀) = -1` while the right-hand side of Eq. `(19)` evaluates to `0`. -/
theorem not_eq_pncbf_disc_loss :
    let φ : ℝ → ℝ → ℝ := fun _ x ↦ x
    let h : ℝ → ℝ := fun _ ↦ -1
    let lam : ℝ := 1
    let x₀ : ℝ := 0
    let t : ℝ := 0
    discountedPolicyValue h φ lam x₀ ≠
      max (sSup {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ y = discountedIntegralTerm h φ lam s x₀})
        (discountedIntegralTerm h φ lam t x₀ +
          Real.exp (-lam * t) * discountedPolicyValue h φ lam (φ t x₀)) := by
  intro φ h lam x₀ t
  have hstep : ∀ r : ℝ, discountedStepReturn h φ lam r x₀ = -1 := fun r ↦ by
    rw [discountedStepReturn_def, discountedIntegralTerm_def]
    have hint : ∫ s in (0 : ℝ)..r, lam * Real.exp (-lam * s) * (-1) =
        -(1 - Real.exp (-lam * r)) := by
      rw [intervalIntegral.integral_mul_const, integral_mul_exp_neg]
      ring
    simp only [φ, h, hint, lam, x₀]
    ring
  have hval : discountedPolicyValue h φ lam x₀ = -1 := by
    rw [discountedPolicyValue_def]
    have hrange : (Set.range fun r : ℝ≥0 ↦ discountedStepReturn h φ lam r x₀) = {-1} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff, hstep]
      exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hy ↦ ⟨0, hy.symm⟩⟩
    rw [hrange, csSup_singleton]
  have hset0 :
      {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s ≤ t ∧ y = discountedIntegralTerm h φ lam s x₀} = {0} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, t]
    constructor
    · rintro ⟨s, hs0, hsle, rfl⟩
      have hs : s = 0 := le_antisymm hsle hs0
      simp [hs]
    · rintro rfl
      exact ⟨0, le_rfl, le_rfl, by simp⟩
  rw [hval, hset0, csSup_singleton]
  simp [φ, t]

end DiscountedValue

/-! ## 2. Discounted Bellman Operator Contraction (Section III-C) -/

section BellmanContraction

variable {E U : Type*}

/-- Finite-step discounted Bellman operator `T_{λ,t}` (Eq. `(A.8)` right-hand side). -/
noncomputable def discountedBellmanOp (h : E → ℝ) (φ : ℝ → E → E) (lam t : ℝ)
    (W : E → ℝ) (x₀ : E) : ℝ :=
  max (sSup {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ y = discountedStepReturn h φ lam r x₀})
    (discountedIntegralTerm h φ lam t x₀ + Real.exp (-lam * t) * W (φ t x₀))

/-- Definitional equality for `discountedBellmanOp`. -/
theorem discountedBellmanOp_def (h : E → ℝ) (φ : ℝ → E → E) (lam t : ℝ) (W : E → ℝ) (x₀ : E) :
    discountedBellmanOp h φ lam t W x₀ =
      max (sSup {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ y = discountedStepReturn h φ lam r x₀})
        (discountedIntegralTerm h φ lam t x₀ + Real.exp (-lam * t) * W (φ t x₀)) := by
  simp only [discountedBellmanOp]

/-- **Pointwise contraction bound**: for every `t ≥ 0` and any `W₁, W₂ : E → ℝ`,
`|T_{λ,t} W₁(x₀) - T_{λ,t} W₂(x₀)| ≤ e^{-λ t} |W₁(φ(t, x₀)) - W₂(φ(t, x₀))|`. -/
theorem abs_discountedBellmanOp_sub_le (h : E → ℝ) (φ : ℝ → E → E) (lam t : ℝ)
    (W₁ W₂ : E → ℝ) (x₀ : E) :
    |discountedBellmanOp h φ lam t W₁ x₀ - discountedBellmanOp h φ lam t W₂ x₀| ≤
      Real.exp (-lam * t) * |W₁ (φ t x₀) - W₂ (φ t x₀)| := by
  simp only [discountedBellmanOp_def]
  set c := sSup {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ t ∧ y = discountedStepReturn h φ lam r x₀}
  set a := discountedIntegralTerm h φ lam t x₀
  set e := Real.exp (-lam * t)
  have he_nonneg : 0 ≤ e := (Real.exp_pos _).le
  have h1 : max c (a + e * W₁ (φ t x₀)) - max c (a + e * W₂ (φ t x₀)) ≤
      e * |W₁ (φ t x₀) - W₂ (φ t x₀)| := by
    rcases le_total c (a + e * W₁ (φ t x₀)) with hle | hge
    · rw [max_eq_right hle]
      have h2 : a + e * W₂ (φ t x₀) ≤ max c (a + e * W₂ (φ t x₀)) := le_max_right _ _
      have hdiff : e * (W₁ (φ t x₀) - W₂ (φ t x₀)) ≤ e * |W₁ (φ t x₀) - W₂ (φ t x₀)| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) he_nonneg
      linarith
    · rw [max_eq_left hge]
      have h2 : c ≤ max c (a + e * W₂ (φ t x₀)) := le_max_left _ _
      have hpos : 0 ≤ e * |W₁ (φ t x₀) - W₂ (φ t x₀)| := mul_nonneg he_nonneg (abs_nonneg _)
      linarith
  have h2 : max c (a + e * W₂ (φ t x₀)) - max c (a + e * W₁ (φ t x₀)) ≤
      e * |W₁ (φ t x₀) - W₂ (φ t x₀)| := by
    rcases le_total c (a + e * W₂ (φ t x₀)) with hle | hge
    · rw [max_eq_right hle]
      have h1' : a + e * W₁ (φ t x₀) ≤ max c (a + e * W₁ (φ t x₀)) := le_max_right _ _
      have hdiff : e * (W₂ (φ t x₀) - W₁ (φ t x₀)) ≤ e * |W₁ (φ t x₀) - W₂ (φ t x₀)| := by
        rw [abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) he_nonneg
      linarith
    · rw [max_eq_left hge]
      have h1' : c ≤ max c (a + e * W₁ (φ t x₀)) := le_max_left _ _
      have hpos : 0 ≤ e * |W₁ (φ t x₀) - W₂ (φ t x₀)| := mul_nonneg he_nonneg (abs_nonneg _)
      linarith
  rw [abs_le]
  exact ⟨by linarith, h1⟩

/-- Uniform `L^∞` contraction of `discountedBellmanOp` on `X` with contraction factor `e^{-λ t}`
(strictly `< 1` whenever `0 < lam` and `0 < t`). -/
theorem abs_discountedBellmanOp_sub_le_sup [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U]
    {f : E → E} {g : E → U →L[ℝ] E} {X : Set E} {π : E → U} {φ : ℝ → E → E}
    (hφ : IsClosedLoopFlow f g X π φ)
    {h : E → ℝ} {lam t M : ℝ} (ht : 0 ≤ t) {W₁ W₂ : E → ℝ}
    (hM : ∀ x ∈ X, |W₁ x - W₂ x| ≤ M) {x₀ : E} (hx₀ : x₀ ∈ X) :
    |discountedBellmanOp h φ lam t W₁ x₀ - discountedBellmanOp h φ lam t W₂ x₀| ≤
      Real.exp (-lam * t) * M :=
  (abs_discountedBellmanOp_sub_le h φ lam t W₁ W₂ x₀).trans
    (mul_le_mul_of_nonneg_left (hM (φ t x₀) (hφ.mem_domain hx₀ ht)) (Real.exp_pos _).le)

end BellmanContraction

/-! ## 3. Viscosity Solution of the Discounted Hamilton–Jacobi PDE (Theorem 3) -/

section ViscosityHJ

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [AddCommMonoid U] [Module ℝ U] [TopologicalSpace U]

/-- Obstacle Hamilton–Jacobi operator
`F(x, r, p) = max (h(x) - r) (⟪p, v(x)⟫ - λ (r - h(x)))` (Eq. `(A.9)`). -/
def discountedHJHamiltonian (v : E → E) (h : E → ℝ) (lam : ℝ) (x : E) (r : ℝ) (p : E) : ℝ :=
  max (h x - r) (⟪p, v x⟫_ℝ - lam * (r - h x))

omit [CompleteSpace E] in
/-- Definitional equality for `discountedHJHamiltonian`. -/
theorem discountedHJHamiltonian_def (v : E → E) (h : E → ℝ) (lam : ℝ) (x : E) (r : ℝ) (p : E) :
    discountedHJHamiltonian v h lam x r p =
      max (h x - r) (⟪p, v x⟫_ℝ - lam * (r - h x)) := by
  simp only [discountedHJHamiltonian]

omit [CompleteSpace E] in
private lemma continuousOn_discountedIntegralTerm {f : E → E} {g : E → U →L[ℝ] E}
    {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    {x₀ : E} (hx₀ : x₀ ∈ X) (lam : ℝ) {T : ℝ} :
    ContinuousOn (fun r : ℝ ↦ discountedIntegralTerm h φ lam r x₀) (Icc 0 T) := by
  let integrand : ℝ → ℝ := fun s ↦ lam * Real.exp (-lam * s) * h (φ s x₀)
  have hcont_Icc : ContinuousOn integrand (Icc 0 T) := by
    refine (ContinuousOn.mul ?_ (continuousOn_traj_cost hφ hh hx₀)).mono Icc_subset_Ici_self
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_Icc
  let C' : NNReal := ⟨max C 0, le_max_right C 0⟩
  have hlip : LipschitzOnWith C' (fun r : ℝ ↦ discountedIntegralTerm h φ lam r x₀) (Icc 0 T) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro a ha b hb
    have hsub : discountedIntegralTerm h φ lam a x₀ - discountedIntegralTerm h φ lam b x₀ =
        ∫ s in b..a, integrand s := by
      simp only [discountedIntegralTerm_def]
      rcases le_total a b with hab | hba
      · rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_discounted_traj hφ hh hx₀ lam le_rfl ha.1)
          (intervalIntegrable_discounted_traj hφ hh hx₀ lam ha.1 hb.1),
          intervalIntegral.integral_symm a b]
        ring
      · rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_discounted_traj hφ hh hx₀ lam le_rfl hb.1)
          (intervalIntegrable_discounted_traj hφ hh hx₀ lam hb.1 ha.1)]
        ring
    rw [hsub]
    rcases le_total b a with hba | hab
    · have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (C' : ℝ))
        (a := b) (b := a) fun s hs ↦ by
          rw [Set.uIoc_of_le hba] at hs
          exact (hC s ⟨hb.1.trans hs.1.le, hs.2.trans ha.2⟩).trans (le_max_left C 0)
      simpa [Real.norm_eq_abs] using hnorm
    · rw [intervalIntegral.integral_symm a b, norm_neg]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := (C' : ℝ))
        (a := a) (b := b) fun s hs ↦ by
          rw [Set.uIoc_of_le hab] at hs
          exact (hC s ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩).trans (le_max_left C 0)
      simpa [Real.norm_eq_abs, abs_sub_comm] using hnorm
  exact hlip.continuousOn

omit [CompleteSpace E] in
private lemma hasDerivWithinAt_discountedIntegralTerm_zero {f : E → E} {g : E → U →L[ℝ] E}
    {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    {x₀ : E} (hx₀ : x₀ ∈ X) (lam : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ discountedIntegralTerm h φ lam t x₀)
      (lam * h x₀) (Ici 0) 0 := by
  let integrand : ℝ → ℝ := fun s ↦ lam * Real.exp (-lam * s) * h (φ s x₀)
  have hcont_Ici : ContinuousOn integrand (Ici 0) := by
    refine ContinuousOn.mul ?_ (continuousOn_traj_cost hφ hh hx₀)
    fun_prop
  have hcont0 : Tendsto integrand (𝓝[Ici 0] 0) (𝓝 (integrand 0)) := hcont_Ici 0 le_rfl
  rw [hasDerivWithinAt_iff_tendsto]
  rw [Metric.tendsto_nhdsWithin_nhds] at hcont0 ⊢
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hcont0 (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht_mem ht_dist ↦ ?_⟩
  have ht0 : 0 ≤ t := ht_mem
  rw [Real.dist_eq, sub_zero] at ht_dist
  rw [abs_of_nonneg ht0] at ht_dist
  simp only [discountedIntegralTerm_def, intervalIntegral.integral_same, sub_zero]
  have hint_const : ∫ _ in (0 : ℝ)..t, integrand 0 = t * integrand 0 := by
    simp [intervalIntegral.integral_const]
  have hval0 : integrand 0 = lam * h x₀ := by simp [integrand, hφ.apply_zero hx₀]
  have hsub : (∫ s in (0 : ℝ)..t, integrand s) - t • (lam * h x₀) =
      ∫ s in (0 : ℝ)..t, (integrand s - integrand 0) := by
    rw [smul_eq_mul, ← hval0, ← hint_const,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_discounted_traj hφ hh hx₀ lam le_rfl ht0)
        (intervalIntegrable_const)]
  rw [Real.dist_eq, hsub]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [hε]
  · have hnorm_le : ‖∫ s in (0 : ℝ)..t, (integrand s - integrand 0)‖ ≤ (ε / 2) * |t - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [Set.uIoc_of_le ht0] at hs
      have hs_Ici : s ∈ Ici (0 : ℝ) := hs.1.le
      have hs_dist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_Ici]
        exact hs.2.trans_lt ht_dist
      exact (hball hs_Ici hs_dist).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos ht_pos] at hnorm_le
    have hhalf : (ε / 2) * t < t * ε := by
      rw [mul_comm t]
      exact mul_lt_mul_of_pos_right (half_lt_self hε) ht_pos
    have hdiv : |∫ s in (0 : ℝ)..t, (integrand s - integrand 0)| / t < ε := by
      rw [div_lt_iff₀' ht_pos]
      exact hnorm_le.trans_lt hhalf
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos ht_pos]
    rwa [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr ht0) (abs_nonneg _)), ← div_eq_inv_mul]

private lemma hasDerivWithinAt_discountedTest {f : E → E} {g : E → U →L[ℝ] E}
    {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X)
    {x₀ : E} (hx₀ : x₀ ∈ X) (lam : ℝ) {ψ : E → ℝ} (hψ : DifferentiableAt ℝ ψ x₀) :
    HasDerivWithinAt
      (fun t : ℝ ↦ discountedIntegralTerm h φ lam t x₀ + Real.exp (-lam * t) * ψ (φ t x₀))
      (⟪∇ ψ x₀, closedLoopField f g π x₀⟫_ℝ - lam * (ψ x₀ - h x₀)) (Ici 0) 0 := by
  have h1 := hasDerivWithinAt_discountedIntegralTerm_zero hφ hh hx₀ lam
  have hexp : HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) (Ici 0) 0 := by
    have hd : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
    simpa using hd.exp.hasDerivWithinAt
  have hψ0 : DifferentiableAt ℝ ψ (φ 0 x₀) := by rwa [hφ.apply_zero hx₀]
  have hψ_traj : HasDerivWithinAt (fun t : ℝ ↦ ψ (φ t x₀))
      (⟪∇ ψ x₀, closedLoopField f g π x₀⟫_ℝ) (Ici 0) 0 := by
    have hd := hψ0.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (hφ.hasDerivWithinAt hx₀ le_rfl)
    rw [Function.comp_def, hφ.apply_zero hx₀, ← InnerProductSpace.toDual_symm_apply] at hd
    exact hd
  have hprod := hexp.mul hψ_traj
  have hsum := h1.add hprod
  convert hsum using 1
  rw [hφ.apply_zero hx₀, mul_zero, Real.exp_zero]
  ring

/-- **Theorem 3, Part 1 (viscosity supersolution)**:
if `ψ` is differentiable at `x₀ ∈ X` and touches `V^{h,π}_λ` from below on `X`
(`TauCeti.PDE.TouchesFromBelowOn`), then
`max {h(x₀) - ψ(x₀), ⟪∇ ψ(x₀), f(x₀) + g(x₀) π(x₀)⟫ - λ (ψ(x₀) - h(x₀))} ≤ 0`. -/
theorem discountedPolicyValue_viscosity_supersolution {f : E → E} {g : E → U →L[ℝ] E}
    {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X) (hb : IsTrajCostBounded h X φ)
    {lam : ℝ} (hlam : 0 ≤ lam) {x₀ : E} {ψ : E → ℝ}
    (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TauCeti.PDE.TouchesFromBelowOn X (discountedPolicyValue h φ lam) ψ x₀) :
    discountedHJHamiltonian (closedLoopField f g π) h lam x₀ (ψ x₀) (∇ ψ x₀) ≤ 0 := by
  rcases TauCeti.PDE.touchesFromBelowOn_iff.mp htouch with ⟨hx₀, heq0, hev⟩
  rw [discountedHJHamiltonian_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [self_le_discountedPolicyValue hφ hh hb hx₀ hlam]
  · let J : ℝ → ℝ := fun t ↦
      discountedIntegralTerm h φ lam t x₀ + Real.exp (-lam * t) * ψ (φ t x₀)
    have hd := hasDerivWithinAt_discountedTest hφ hh hx₀ lam hψ
    have hsl : Tendsto (slope J 0) (𝓝[>] (0 : ℝ))
        (𝓝 (⟪∇ ψ x₀, closedLoopField f g π x₀⟫_ℝ - lam * (ψ x₀ - h x₀))) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd
      have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext s; simp [lt_iff_le_and_ne, eq_comm]
      rwa [hset] at h1
    have hcont_traj : ContinuousWithinAt (fun t : ℝ ↦ φ t x₀) (Ici 0) 0 :=
      hφ.continuousOn hx₀ 0 le_rfl
    have hcont_Ioi : Tendsto (fun t : ℝ ↦ φ t x₀) (𝓝[>] (0 : ℝ)) (𝓝[X] x₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ hφ.mem_domain hx₀ ht.le⟩
      have h0 : Tendsto (fun t : ℝ ↦ φ t x₀) (𝓝[>] (0 : ℝ)) (𝓝 (φ 0 x₀)) :=
        hcont_traj.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rwa [hφ.apply_zero hx₀] at h0
    have hne : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
    refine le_of_tendsto hsl ?_
    filter_upwards [hcont_Ioi.eventually hev, self_mem_nhdsWithin] with t htouch_t ht_pos
    have ht0 : (0 : ℝ) ≤ t := ht_pos.le
    have hdp := discountedPolicyValue_dynamicProgramming hφ hh hb hx₀ hlam ht0
    have hge_dp : discountedIntegralTerm h φ lam t x₀ +
        Real.exp (-lam * t) * discountedPolicyValue h φ lam (φ t x₀) ≤
        discountedPolicyValue h φ lam x₀ := by
      rw [hdp]; exact le_max_right _ _
    have hJ0 : J 0 = ψ x₀ := by simp [J, hφ.apply_zero hx₀]
    have hJt_le : J t ≤ J 0 := by
      rw [hJ0, ← heq0]
      exact (add_le_add_right
        (mul_le_mul_of_nonneg_left htouch_t (Real.exp_pos _).le) _).trans hge_dp
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hJt_le) (sub_nonneg.mpr ht0)

/-- **Theorem 3, Part 2 (viscosity subsolution)**:
if `V^{h,π}_λ` is continuous on `X` and `ψ` is differentiable at `x₀ ∈ X` touching `V^{h,π}_λ`
from above on `X` (`TauCeti.PDE.TouchesFromAboveOn`), then
`0 ≤ max {h(x₀) - ψ(x₀), ⟪∇ ψ(x₀), f(x₀) + g(x₀) π(x₀)⟫ - λ (ψ(x₀) - h(x₀))}`. -/
theorem discountedPolicyValue_viscosity_subsolution {f : E → E} {g : E → U →L[ℝ] E}
    {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X) (hb : IsTrajCostBounded h X φ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hV_cont : ContinuousOn (discountedPolicyValue h φ lam) X)
    {x₀ : E} {ψ : E → ℝ} (hψ : DifferentiableAt ℝ ψ x₀)
    (htouch : TauCeti.PDE.TouchesFromAboveOn X (discountedPolicyValue h φ lam) ψ x₀) :
    0 ≤ discountedHJHamiltonian (closedLoopField f g π) h lam x₀ (ψ x₀) (∇ ψ x₀) := by
  rcases TauCeti.PDE.touchesFromAboveOn_iff.mp htouch with ⟨hx₀, heq0, hev⟩
  rw [discountedHJHamiltonian_def, le_max_iff]
  by_cases hcase : ψ x₀ ≤ h x₀
  · left; linarith
  · right
    push Not at hcase
    have hlt0 : h x₀ < discountedPolicyValue h φ lam x₀ := heq0 ▸ hcase
    have hcont_traj : Tendsto (fun t : ℝ ↦ φ t x₀) (𝓝[Ici 0] 0) (𝓝[X] x₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht ↦ hφ.mem_domain hx₀ ht⟩
      have h0 : Tendsto (fun t : ℝ ↦ φ t x₀) (𝓝[Ici 0] 0) (𝓝 (φ 0 x₀)) :=
        hφ.continuousOn hx₀ 0 le_rfl
      rwa [hφ.apply_zero hx₀] at h0
    have hstrict_ev : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0,
        h (φ t x₀) < discountedPolicyValue h φ lam (φ t x₀) := by
      have hdiff_cont : ContinuousWithinAt
          (fun x ↦ discountedPolicyValue h φ lam x - h x) X x₀ :=
        (hV_cont x₀ hx₀).sub (hh x₀ hx₀)
      have hpos_ev : ∀ᶠ x in 𝓝[X] x₀, 0 < discountedPolicyValue h φ lam x - h x :=
        hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hlt0))
      exact (hcont_traj.eventually hpos_ev).mono fun _ hr ↦ sub_pos.mp hr
    have hcomb := hstrict_ev.and (hcont_traj.eventually hev)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
    obtain ⟨δ, hδ, hball⟩ := hcomb
    let t₁ : ℝ := δ / 2
    have ht₁_pos : 0 < t₁ := half_pos hδ
    have hIcc_good : ∀ r ∈ Icc (0 : ℝ) t₁,
        h (φ r x₀) < discountedPolicyValue h φ lam (φ r x₀) ∧
          discountedPolicyValue h φ lam (φ r x₀) ≤ ψ (φ r x₀) := by
      intro r hr
      refine hball ?_ hr.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2, show t₁ = δ / 2 from rfl]
    have hstep_cont :
        ContinuousOn (fun r : ℝ ↦ discountedStepReturn h φ lam r x₀) (Icc 0 t₁) := by
      refine (continuousOn_discountedIntegralTerm hφ hh hx₀ lam).add ?_
      refine ContinuousOn.mul (by fun_prop) ?_
      exact (continuousOn_traj_cost hφ hh hx₀).mono Icc_subset_Ici_self
    obtain ⟨r_star, hr_star, hmax_star⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht₁_pos.le⟩ hstep_cont
    have hr_star_lt :
        discountedStepReturn h φ lam r_star x₀ < discountedPolicyValue h φ lam x₀ := by
      have hstrict_r : discountedStepReturn h φ lam r_star x₀ <
          discountedIntegralTerm h φ lam r_star x₀ +
            Real.exp (-lam * r_star) * discountedPolicyValue h φ lam (φ r_star x₀) := by
        rw [discountedStepReturn_def]
        exact add_lt_add_right
          (mul_lt_mul_of_pos_left (hIcc_good r_star hr_star).1 (Real.exp_pos _)) _
      have hle_dp : discountedIntegralTerm h φ lam r_star x₀ +
          Real.exp (-lam * r_star) * discountedPolicyValue h φ lam (φ r_star x₀) ≤
          discountedPolicyValue h φ lam x₀ := by
        rw [discountedPolicyValue_dynamicProgramming hφ hh hb hx₀ hlam hr_star.1]
        exact le_max_right _ _
      exact hstrict_r.trans_le hle_dp
    let J : ℝ → ℝ := fun t ↦
      discountedIntegralTerm h φ lam t x₀ + Real.exp (-lam * t) * ψ (φ t x₀)
    have hd := hasDerivWithinAt_discountedTest hφ hh hx₀ lam hψ
    have hsl : Tendsto (slope J 0) (𝓝[>] (0 : ℝ))
        (𝓝 (⟪∇ ψ x₀, closedLoopField f g π x₀⟫_ℝ - lam * (ψ x₀ - h x₀))) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd
      have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext s; simp [lt_iff_le_and_ne, eq_comm]
      rwa [hset] at h1
    have hne : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
    refine ge_of_tendsto hsl ?_
    filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with s hs
    have hs0 : (0 : ℝ) ≤ s := hs.1.le
    set Ss : Set ℝ :=
      {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ s ∧ y = discountedStepReturn h φ lam r x₀}
    have hSs_ne : Ss.Nonempty := ⟨discountedStepReturn h φ lam 0 x₀, 0, le_rfl, hs0, rfl⟩
    have hSs_lt : sSup Ss < discountedPolicyValue h φ lam x₀ := by
      refine (csSup_le hSs_ne ?_).trans_lt hr_star_lt
      rintro _ ⟨r, hr0, hrs, rfl⟩
      exact hmax_star ⟨hr0, hrs.trans hs.2.le⟩
    have hdp_s := discountedPolicyValue_dynamicProgramming hφ hh hb hx₀ hlam hs0
    have heq_right : discountedPolicyValue h φ lam x₀ =
        discountedIntegralTerm h φ lam s x₀ +
          Real.exp (-lam * s) * discountedPolicyValue h φ lam (φ s x₀) := by
      rcases le_total (sSup Ss)
        (discountedIntegralTerm h φ lam s x₀ +
          Real.exp (-lam * s) * discountedPolicyValue h φ lam (φ s x₀)) with hle | hge
      · rw [max_eq_right hle] at hdp_s
        exact hdp_s
      · exfalso
        rw [hdp_s, max_eq_left hge] at hSs_lt
        exact lt_irrefl _ hSs_lt
    have hJ0 : J 0 = ψ x₀ := by simp [J, hφ.apply_zero hx₀]
    have hJ0_le : J 0 ≤ J s := by
      rw [hJ0, ← heq0, heq_right]
      exact add_le_add_right
        (mul_le_mul_of_nonneg_left (hIcc_good s ⟨hs0, hs.2.le⟩).2 (Real.exp_pos _).le) _
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr hJ0_le) (sub_nonneg.mpr hs0)

/-- **Theorem 3 (Eq. `(A.9)`)**: for `0 ≤ lam`, if `h` and `V^{h,π}_λ` are
continuous on `X` and `|h|` is bounded along trajectories of `φ` on `X`, then `V^{h,π}_λ` is a
viscosity solution of the discounted Hamilton–Jacobi obstacle PDE
`max {h(x) - V(x), ⟪∇ V(x), f(x) + g(x) π(x)⟫ - λ (V(x) - h(x))} = 0` on `X`. -/
theorem discountedPolicyValue_viscosity_solution {f : E → E} {g : E → U →L[ℝ] E}
    {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X) (hb : IsTrajCostBounded h X φ)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hV_cont : ContinuousOn (discountedPolicyValue h φ lam) X) :
    (∀ x₀ ∈ X, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ →
      TauCeti.PDE.TouchesFromBelowOn X (discountedPolicyValue h φ lam) ψ x₀ →
        discountedHJHamiltonian (closedLoopField f g π) h lam x₀ (ψ x₀) (∇ ψ x₀) ≤ 0) ∧
    (∀ x₀ ∈ X, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ →
      TauCeti.PDE.TouchesFromAboveOn X (discountedPolicyValue h φ lam) ψ x₀ →
        0 ≤ discountedHJHamiltonian (closedLoopField f g π) h lam x₀ (ψ x₀) (∇ ψ x₀)) :=
  ⟨fun _ _ _ hψ ht ↦ discountedPolicyValue_viscosity_supersolution hφ hh hb hlam hψ ht,
   fun _ _ _ hψ ht ↦ discountedPolicyValue_viscosity_subsolution hφ hh hb hlam hV_cont hψ ht⟩

/-- **Undiscounted Hamilton–Jacobi PDE corollary (Eq. `(12)`)**: setting `λ = 0` in
Theorem 3 shows that the undiscounted policy value function `V^{h,π}` is a viscosity solution of
`max {h(x) - V(x), ⟪∇ V(x), f(x) + g(x) π(x)⟫} = 0` on `X`. -/
theorem policyValue_viscosity_solution {f : E → E} {g : E → U →L[ℝ] E}
    {X : Set E} {π : E → U} {φ : ℝ → E → E} {h : E → ℝ}
    (hφ : IsClosedLoopFlow f g X π φ) (hh : ContinuousOn h X) (hb : IsTrajCostBounded h X φ)
    (hV_cont : ContinuousOn (policyValue h φ) X) :
    (∀ x₀ ∈ X, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ →
      TauCeti.PDE.TouchesFromBelowOn X (policyValue h φ) ψ x₀ →
        max (h x₀ - ψ x₀) ⟪∇ ψ x₀, closedLoopField f g π x₀⟫_ℝ ≤ 0) ∧
    (∀ x₀ ∈ X, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ →
      TauCeti.PDE.TouchesFromAboveOn X (policyValue h φ) ψ x₀ →
        0 ≤ max (h x₀ - ψ x₀) ⟪∇ ψ x₀, closedLoopField f g π x₀⟫_ℝ) := by
  have hV0 : ContinuousOn (discountedPolicyValue h φ 0) X := by
    convert hV_cont using 2
    ext x
    exact discountedPolicyValue_zero h φ x
  have h0 := discountedPolicyValue_viscosity_solution hφ hh hb le_rfl hV0
  refine ⟨fun x₀ hx₀ ψ hψ ht ↦ ?_, fun x₀ hx₀ ψ hψ ht ↦ ?_⟩
  · have hsup := h0.1 x₀ hx₀ ψ hψ (by simpa [discountedPolicyValue_zero] using ht)
    simpa [discountedHJHamiltonian_def] using hsup
  · have hsub := h0.2 x₀ hx₀ ψ hψ (by simpa [discountedPolicyValue_zero] using ht)
    simpa [discountedHJHamiltonian_def] using hsub

end ViscosityHJ

end Papers.arxiv_2310_15478
