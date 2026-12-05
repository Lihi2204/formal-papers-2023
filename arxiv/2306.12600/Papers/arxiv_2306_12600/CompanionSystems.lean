module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600 (v1), https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12600.AlgorithmCore
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Higher-Order Volterra IDE Companion Systems (Appendix A.1)

Formalization of the companion-system reduction in Appendix A of J. S. C. Prentice, *"Stability
analysis of an implicit and explicit numerical method for Volterra integro-differential equations
with kernel $K(x, y(t), t)$"* (`arXiv:2306.12600`), on top of
`Papers.arxiv_2306_12600.AlgorithmCore` under standard Lean axioms:

1. **Companion vectors and system operators**: `companionVectorWithin`, `companionVector`,
   agreement theorems on $(x_0, \infty)$ and at $x_0$, `companionFSys`, `companionKSys`,
   `IsFirstOrderVolterraSysSol`, and the bridge to `MeasureTheory.IsVolterraIntegroDiffSolOn`.
2. **Order-$(m + 1)$ companion reductions and specializations**:
   `companionVectorWithin_isFirstOrderVolterraSysSol` (purely from `IsHigherOrderVolterraIDESol`
   on $[x_0, \infty)$), `companionVector_isFirstOrderVolterraSysSol`, $n = 2$ and $n = 3$
   specializations (`companionVectorWithin_two_sys`, `companionVectorWithin_three_sys`,
   `companionVector_two_sys`, `companionVector_three_sys`), initial-condition identity
   `companionVector_three_init_last`, `appendixA_order3_init_typo_counterexample`, and
   witnesses `companionSystem_nonlinear_witness` and
   `companionSystem_nonlinear_isVolterraIntegroDiffSolOn`.
-/

public section

open Filter MeasureTheory PaperLib Set
open scoped Topology

namespace Papers.arxiv_2306_12600

/-! ### Higher-Order Companion Reductions (Appendix A) -/

section CompanionSystems

/-- Right-sided companion vector `(y(x), y'(x), ..., y⁽ⁿ⁻¹⁾(x))` on `[x₀, ∞)`. -/
noncomputable def companionVectorWithin (n : ℕ) (y : ℝ → ℝ) (x₀ x : ℝ) : Fin n → ℝ :=
  fun k : Fin n ↦ iteratedDerivWithin k.val y (Set.Ici x₀) x

theorem companionVectorWithin_def (n : ℕ) (y : ℝ → ℝ) (x₀ x : ℝ) :
    companionVectorWithin n y x₀ x =
      fun k : Fin n ↦ iteratedDerivWithin k.val y (Set.Ici x₀) x := by rfl

@[simp, grind =]
theorem companionVectorWithin_apply (n : ℕ) (y : ℝ → ℝ) (x₀ x : ℝ) (k : Fin n) :
    companionVectorWithin n y x₀ x k = iteratedDerivWithin k.val y (Set.Ici x₀) x := by rfl

/-- Ambient companion vector `(y(x), y'(x), ..., y⁽ⁿ⁻¹⁾(x))`. -/
noncomputable def companionVector (n : ℕ) (y : ℝ → ℝ) (x : ℝ) : Fin n → ℝ :=
  fun k : Fin n ↦ iteratedDeriv k.val y x

theorem companionVector_def (n : ℕ) (y : ℝ → ℝ) (x : ℝ) :
    companionVector n y x = fun k : Fin n ↦ iteratedDeriv k.val y x := by rfl

@[simp, grind =]
theorem companionVector_apply (n : ℕ) (y : ℝ → ℝ) (x : ℝ) (k : Fin n) :
    companionVector n y x k = iteratedDeriv k.val y x := by rfl

/-- On `(x₀, ∞)`, `companionVectorWithin` agrees with `companionVector`. -/
theorem companionVectorWithin_eq_companionVector_of_lt (n : ℕ) (y : ℝ → ℝ) {x₀ x : ℝ}
    (hx : x₀ < x) : companionVectorWithin n y x₀ x = companionVector n y x := by
  ext k
  rw [companionVectorWithin_apply, companionVector_apply,
    iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_congr_set (eventuallyEqSet_univ.mpr (Ici_mem_nhds hx)),
    iteratedFDerivWithin_univ, ← iteratedDeriv_eq_iteratedFDeriv]

/-- At `x₀`, if `y` is `C^(n - 1)` near `x₀`, `companionVectorWithin` equals `companionVector`. -/
theorem companionVectorWithin_eq_companionVector_of_contDiffAt (n : ℕ) (y : ℝ → ℝ) (x₀ : ℝ)
    (hy : ContDiffAt ℝ (n - 1) y x₀) :
    companionVectorWithin n y x₀ x₀ = companionVector n y x₀ := by
  ext k; rw [companionVectorWithin_apply, companionVector_apply]
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici x₀)
    (hy.of_le (Nat.cast_le.mpr (Nat.le_pred_of_lt k.isLt))) (Set.mem_Ici.mpr le_rfl)

/-- Local source term `fSys` of the `(m + 1)`-component companion system. -/
def companionFSys (m : ℕ) (f : ℝ → ℝ → ℝ) (x : ℝ) (v : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ :=
  fun r ↦ if h : r.val < m then v ⟨r.val + 1, Nat.succ_lt_succ h⟩ else f x (v 0)

theorem companionFSys_def (m : ℕ) (f : ℝ → ℝ → ℝ) (x : ℝ) (v : Fin (m + 1) → ℝ) :
    companionFSys m f x v =
      fun r ↦ if h : r.val < m then v ⟨r.val + 1, Nat.succ_lt_succ h⟩ else f x (v 0) := by rfl

@[simp, grind =]
theorem companionFSys_apply (m : ℕ) (f : ℝ → ℝ → ℝ) (x : ℝ) (v : Fin (m + 1) → ℝ)
    (r : Fin (m + 1)) : companionFSys m f x v r =
      if h : r.val < m then v ⟨r.val + 1, Nat.succ_lt_succ h⟩ else f x (v 0) := by rfl

/-- Kernel term `KSys` of the `(m + 1)`-component companion system. -/
def companionKSys (m : ℕ) (K : ℝ → ℝ → ℝ → ℝ) (x : ℝ) (v : Fin (m + 1) → ℝ) (t : ℝ) :
    Fin (m + 1) → ℝ := fun r ↦ if r.val < m then 0 else K x (v 0) t

theorem companionKSys_def (m : ℕ) (K : ℝ → ℝ → ℝ → ℝ) (x : ℝ) (v : Fin (m + 1) → ℝ) (t : ℝ) :
    companionKSys m K x v t = fun r ↦ if r.val < m then 0 else K x (v 0) t := by rfl

@[simp, grind =]
theorem companionKSys_apply (m : ℕ) (K : ℝ → ℝ → ℝ → ℝ) (x : ℝ) (v : Fin (m + 1) → ℝ) (t : ℝ)
    (r : Fin (m + 1)) :
    companionKSys m K x v t r = if r.val < m then 0 else K x (v 0) t := by rfl

/-- Solution predicate for an `m`-component first-order Volterra IDE system. -/
def IsFirstOrderVolterraSysSol {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ)
    (Y : ℝ → Fin m → ℝ) : Prop :=
  Y x₀ = y₀ ∧ ContinuousOn Y (Set.Ici x₀) ∧
    (∀ x, x₀ ≤ x → ∀ r : Fin m,
      IntervalIntegrable (fun t ↦ KSys x (Y t) t r) MeasureTheory.volume x₀ x) ∧
    ∀ x, x₀ < x → ∀ r : Fin m,
      HasDerivAt (fun s ↦ Y s r) (fSys x (Y x) r + ∫ t in x₀..x, KSys x (Y t) t r) x

theorem isFirstOrderVolterraSysSol_def {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (Y : ℝ → Fin m → ℝ) :
    IsFirstOrderVolterraSysSol fSys KSys x₀ y₀ Y = (Y x₀ = y₀ ∧ ContinuousOn Y (Set.Ici x₀) ∧
      (∀ x, x₀ ≤ x → ∀ r : Fin m,
        IntervalIntegrable (fun t ↦ KSys x (Y t) t r) MeasureTheory.volume x₀ x) ∧
      ∀ x, x₀ < x → ∀ r : Fin m, HasDerivAt (fun s ↦ Y s r)
        (fSys x (Y x) r + ∫ t in x₀..x, KSys x (Y t) t r) x) := by rfl

@[simp, grind =]
theorem isFirstOrderVolterraSysSol_iff {m : ℕ} (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ))
    (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)) (x₀ : ℝ) (y₀ : Fin m → ℝ) (Y : ℝ → Fin m → ℝ) :
    IsFirstOrderVolterraSysSol fSys KSys x₀ y₀ Y ↔ Y x₀ = y₀ ∧ ContinuousOn Y (Set.Ici x₀) ∧
      (∀ x, x₀ ≤ x → ∀ r : Fin m,
        IntervalIntegrable (fun t ↦ KSys x (Y t) t r) MeasureTheory.volume x₀ x) ∧
      ∀ x, x₀ < x → ∀ r : Fin m, HasDerivAt (fun s ↦ Y s r)
        (fSys x (Y x) r + ∫ t in x₀..x, KSys x (Y t) t r) x := by
  rw [isFirstOrderVolterraSysSol_def]

/-- Vector-valued `HasDerivAt` characterization of `IsFirstOrderVolterraSysSol`. -/
theorem isFirstOrderVolterraSysSol_iff_hasDerivAt {m : ℕ}
    (fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)) (KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ))
    (x₀ : ℝ) (y₀ : Fin m → ℝ) (Y : ℝ → Fin m → ℝ) :
    IsFirstOrderVolterraSysSol fSys KSys x₀ y₀ Y ↔ Y x₀ = y₀ ∧ ContinuousOn Y (Set.Ici x₀) ∧
      (∀ x, x₀ ≤ x → ∀ r : Fin m,
        IntervalIntegrable (fun t ↦ KSys x (Y t) t r) MeasureTheory.volume x₀ x) ∧
      ∀ x, x₀ < x → HasDerivAt Y (fun r ↦ fSys x (Y x) r + ∫ t in x₀..x, KSys x (Y t) t r) x := by
  simp only [isFirstOrderVolterraSysSol_iff, hasDerivAt_pi]

private lemma intervalIntegral_pi_apply {m : ℕ} (g : ℝ → Fin m → ℝ) (a b : ℝ)
    (hg : ∀ r : Fin m, IntervalIntegrable (fun t ↦ g t r) MeasureTheory.volume a b)
    (r : Fin m) :
    (∫ t in a..b, g t) r = ∫ t in a..b, g t r := by
  have hint : ∀ i : Fin m,
      Integrable (fun t ↦ g t i) (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    fun i ↦ intervalIntegrable_iff.mp (hg i)
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc,
    intervalIntegral.intervalIntegral_eq_integral_uIoc, Pi.smul_apply,
    MeasureTheory.eval_integral hint r]

/-- Bridge from `MeasureTheory.IsVolterraIntegroDiffSolOn` on `[x₀, ∞)` to
`IsFirstOrderVolterraSysSol`. -/
theorem isFirstOrderVolterraSysSol_of_isVolterraIntegroDiffSolOn
    {m : ℕ} {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : ℝ} {y₀ : Fin m → ℝ}
    {Y : ℝ → Fin m → ℝ}
    (hsol : MeasureTheory.IsVolterraIntegroDiffSolOn fSys (fun x t v ↦ KSys x v t) x₀ y₀
      (Set.Ici x₀) Y)
    (hInt : ∀ x, x₀ ≤ x → ∀ r : Fin m,
      IntervalIntegrable (fun t ↦ KSys x (Y t) t r) MeasureTheory.volume x₀ x) :
    IsFirstOrderVolterraSysSol fSys KSys x₀ y₀ Y := by
  refine ⟨hsol.apply_initial, hsol.continuousOn, hInt, fun x hx r ↦ ?_⟩
  have hd := (hasDerivAt_pi.mp ((hsol.hasDerivWithinAt hx.le).hasDerivAt (Ici_mem_nhds hx))) r
  rw [Pi.add_apply, intervalIntegral_pi_apply _ x₀ x (hInt x hx.le) r] at hd
  exact hd

/-- Bridge from `IsFirstOrderVolterraSysSol` to `MeasureTheory.IsVolterraIntegroDiffSolOn` on
`[x₀, ∞)`, given the right-hand derivative at `x₀`. -/
theorem isVolterraIntegroDiffSolOn_of_isFirstOrderVolterraSysSol
    {m : ℕ} {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : ℝ} {y₀ : Fin m → ℝ}
    {Y : ℝ → Fin m → ℝ}
    (hsol : IsFirstOrderVolterraSysSol fSys KSys x₀ y₀ Y)
    (hderiv₀ : HasDerivWithinAt Y (fSys x₀ y₀) (Set.Ici x₀) x₀) :
    MeasureTheory.IsVolterraIntegroDiffSolOn fSys (fun x t v ↦ KSys x v t) x₀ y₀
      (Set.Ici x₀) Y := by
  rw [MeasureTheory.isVolterraIntegroDiffSolOn_iff]
  rcases hsol with ⟨hy0, hcont, hInt, hderiv⟩
  refine ⟨hcont, hy0, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with hxe | hlt
  · rw [← hxe, hy0, intervalIntegral.integral_same, add_zero]
    exact hderiv₀
  · have hd : HasDerivAt Y (fSys x (Y x) + ∫ t in x₀..x, KSys x (Y t) t) x := by
      refine hasDerivAt_pi.mpr fun r ↦ ?_
      rw [Pi.add_apply, intervalIntegral_pi_apply _ x₀ x (hInt x hlt.le) r]
      exact hderiv x hlt r
    exact hd.hasDerivWithinAt

/-- Equivalence between `MeasureTheory.IsVolterraIntegroDiffSolOn` on `[x₀, ∞)` and
`IsFirstOrderVolterraSysSol` assuming kernel integrability and a right derivative at `x₀`. -/
theorem isVolterraIntegroDiffSolOn_iff_isFirstOrderVolterraSysSol
    {m : ℕ} {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)}
    {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)} {x₀ : ℝ} {y₀ : Fin m → ℝ}
    {Y : ℝ → Fin m → ℝ}
    (hInt : ∀ x, x₀ ≤ x → ∀ r : Fin m,
      IntervalIntegrable (fun t ↦ KSys x (Y t) t r) MeasureTheory.volume x₀ x)
    (hderiv₀ : HasDerivWithinAt Y (fSys x₀ y₀) (Set.Ici x₀) x₀) :
    MeasureTheory.IsVolterraIntegroDiffSolOn fSys (fun x t v ↦ KSys x v t) x₀ y₀
        (Set.Ici x₀) Y ↔
      IsFirstOrderVolterraSysSol fSys KSys x₀ y₀ Y :=
  ⟨fun h ↦ isFirstOrderVolterraSysSol_of_isVolterraIntegroDiffSolOn h hInt,
    fun h ↦ isVolterraIntegroDiffSolOn_of_isFirstOrderVolterraSysSol h hderiv₀⟩

private lemma isFirstOrderVolterraSysSol_congr {m : ℕ}
    {fSys : ℝ → (Fin m → ℝ) → (Fin m → ℝ)} {KSys : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ)}
    {x₀ : ℝ} {y₀ : Fin m → ℝ} {Y₁ Y₂ : ℝ → Fin m → ℝ}
    (hEq : Set.EqOn Y₁ Y₂ (Set.Ici x₀))
    (hsol : IsFirstOrderVolterraSysSol fSys KSys x₀ y₀ Y₁) :
    IsFirstOrderVolterraSysSol fSys KSys x₀ y₀ Y₂ := by
  rcases (isFirstOrderVolterraSysSol_iff fSys KSys x₀ y₀ Y₁).mp hsol with ⟨h0, hCont, hInt, hDeriv⟩
  refine (isFirstOrderVolterraSysSol_iff fSys KSys x₀ y₀ Y₂).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← hEq (Set.mem_Ici.mpr le_rfl), h0]
  · exact hCont.congr fun x hx ↦ (hEq hx).symm
  · intro x hx r
    refine (hInt x hx r).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hx] at ht; dsimp only; rw [hEq (Set.mem_Ici.mpr ht.1.le)]
  · intro x hx r
    have hev : (fun s ↦ Y₁ s r) =ᶠ[𝓝 x] fun s ↦ Y₂ s r := by
      filter_upwards [Ici_mem_nhds hx] with s hs; exact congrFun (hEq hs) r
    have hint : (∫ t in x₀..x, KSys x (Y₁ t) t r) = ∫ t in x₀..x, KSys x (Y₂ t) t r :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le hx.le] at ht; rw [hEq (Set.mem_Ici.mpr ht.1)]
    rw [← hEq (Set.mem_Ici.mpr hx.le), ← hint]
    exact (hDeriv x hx r).congr_of_eventuallyEq hev.symm

/-- General companion reduction of an `(m + 1)`-st order scalar Volterra IDE using right-sided
derivatives on `[x₀, ∞)`, requiring no smoothness outside `[x₀, ∞)`. -/
theorem companionVectorWithin_isFirstOrderVolterraSysSol {m : ℕ} {f : ℝ → ℝ → ℝ}
    {K : ℝ → ℝ → ℝ → ℝ} {x₀ : ℝ} {y : ℝ → ℝ}
    (hsol : IsHigherOrderVolterraIDESol (m + 1) f K x₀ y) :
    IsFirstOrderVolterraSysSol (companionFSys m f) (companionKSys m K)
      x₀ (companionVectorWithin (m + 1) y x₀ x₀) (companionVectorWithin (m + 1) y x₀) := by
  rcases (isHigherOrderVolterraIDESol_iff (m + 1) f K x₀ y).mp hsol with ⟨hyC, hInt, hEq⟩
  refine (isFirstOrderVolterraSysSol_iff _ _ _ _ _).mpr ⟨rfl, ?_, ?_, ?_⟩
  · rw [continuousOn_pi]; intro r
    exact hyC.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr r.isLt.le) (uniqueDiffOn_Ici x₀)
  · intro x hx r
    simp only [companionKSys_apply, companionVectorWithin_apply, Fin.val_zero,
      iteratedDerivWithin_zero]
    split_ifs <;> [exact intervalIntegrable_const; exact hInt x hx]
  · intro x hx r
    simp only [companionFSys_apply, companionKSys_apply]
    have h0 : ∀ t, companionVectorWithin (m + 1) y x₀ t 0 = y t := fun t ↦ by
      simp [companionVectorWithin_apply]
    simp_rw [h0]
    have hev : (fun s ↦ companionVectorWithin (m + 1) y x₀ s r) =ᶠ[𝓝 x]
        iteratedDeriv r.val y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with s hs
      exact congrFun (companionVectorWithin_eq_companionVector_of_lt (m + 1) y hs) r
    have hd := (contDiffOn_Ici_hasDerivAt_iteratedDeriv hyC r.isLt hx).congr_of_eventuallyEq hev
    split_ifs with hrm
    · have hnext : iteratedDeriv (r.val + 1) y x =
          companionVectorWithin (m + 1) y x₀ x ⟨r.val + 1, Nat.succ_lt_succ hrm⟩ :=
        (congrFun (companionVectorWithin_eq_companionVector_of_lt (m + 1) y hx)
          ⟨r.val + 1, Nat.succ_lt_succ hrm⟩).symm
      simpa [intervalIntegral.integral_zero, hnext] using hd
    · have hrEq : r.val = m := by omega
      have hEq' := hEq x hx; rw [← hrEq] at hEq'; simpa [hEq'] using hd

/-- Second-order (`n = 2`) specialization of `companionVectorWithin_isFirstOrderVolterraSysSol`. -/
theorem companionVectorWithin_two_sys {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {y : ℝ → ℝ} (hsol : IsHigherOrderVolterraIDESol 2 f K x₀ y) :
    IsFirstOrderVolterraSysSol (companionFSys 1 f) (companionKSys 1 K)
        x₀ (companionVectorWithin 2 y x₀ x₀) (companionVectorWithin 2 y x₀) ∧
      (∀ x, x₀ < x → HasDerivAt (fun t ↦ companionVectorWithin 2 y x₀ t 0)
          (companionVectorWithin 2 y x₀ x 1) x ∧
        HasDerivAt (fun t ↦ companionVectorWithin 2 y x₀ t 1)
          (f x (companionVectorWithin 2 y x₀ x 0) +
            ∫ t in x₀..x, K x (companionVectorWithin 2 y x₀ t 0) t) x) ∧
      companionVectorWithin 2 y x₀ x₀ 1 =
        derivWithin (fun t ↦ companionVectorWithin 2 y x₀ t 0) (Set.Ici x₀) x₀ := by
  have hsys := companionVectorWithin_isFirstOrderVolterraSysSol hsol
  refine ⟨hsys, fun x hx ↦ ?_, ?_⟩
  · have h0 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 0
    have h1 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 1
    simp only [companionFSys_apply, companionKSys_apply, Fin.val_zero, zero_lt_one, ↓reduceDIte,
      ↓reduceIte, intervalIntegral.integral_zero, add_zero, Fin.val_one, lt_self_iff_false]
      at h0 h1
    exact ⟨h0, h1⟩
  · have hy0 : (fun t ↦ companionVectorWithin 2 y x₀ t 0) = y := by
      ext t; simp [companionVectorWithin_apply]
    rw [hy0, companionVectorWithin_apply, Fin.val_one, iteratedDerivWithin_one]

/-- Third-order (`n = 3`) specialization of `companionVectorWithin_isFirstOrderVolterraSysSol`. -/
theorem companionVectorWithin_three_sys {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ : ℝ}
    {y : ℝ → ℝ} (hsol : IsHigherOrderVolterraIDESol 3 f K x₀ y) :
    IsFirstOrderVolterraSysSol (companionFSys 2 f) (companionKSys 2 K)
        x₀ (companionVectorWithin 3 y x₀ x₀) (companionVectorWithin 3 y x₀) ∧
      ∀ x, x₀ < x → HasDerivAt (fun t ↦ companionVectorWithin 3 y x₀ t 0)
          (companionVectorWithin 3 y x₀ x 1) x ∧
        HasDerivAt (fun t ↦ companionVectorWithin 3 y x₀ t 1)
          (companionVectorWithin 3 y x₀ x 2) x ∧
        HasDerivAt (fun t ↦ companionVectorWithin 3 y x₀ t 2)
          (f x (companionVectorWithin 3 y x₀ x 0) +
            ∫ t in x₀..x, K x (companionVectorWithin 3 y x₀ t 0) t) x := by
  have hsys := companionVectorWithin_isFirstOrderVolterraSysSol hsol
  refine ⟨hsys, fun x hx ↦ ?_⟩
  have h0 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 0
  have h1 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 1
  have h2 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 2
  simp only [companionFSys_apply, companionKSys_apply, Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte,
    ↓reduceIte, intervalIntegral.integral_zero, add_zero, Fin.val_one, Nat.one_lt_ofNat,
    Fin.val_two, lt_self_iff_false] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- General companion reduction of an `(m + 1)`-st order scalar Volterra IDE. -/
theorem companionVector_isFirstOrderVolterraSysSol {m : ℕ} {f : ℝ → ℝ → ℝ}
    {K : ℝ → ℝ → ℝ → ℝ} {x₀ : ℝ} {y : ℝ → ℝ}
    (hsol : IsHigherOrderVolterraIDESol (m + 1) f K x₀ y) (hy0 : m = 0 ∨ ContDiffAt ℝ m y x₀) :
    IsFirstOrderVolterraSysSol (companionFSys m f) (companionKSys m K)
      x₀ (companionVector (m + 1) y x₀) (companionVector (m + 1) y) := by
  have hEqOn : Set.EqOn (companionVectorWithin (m + 1) y x₀) (companionVector (m + 1) y)
      (Set.Ici x₀) := fun x hx ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hlt
    · rcases hy0 with rfl | hyAt
      · ext r; fin_cases r; simp
      · exact companionVectorWithin_eq_companionVector_of_contDiffAt (m + 1) y x₀ hyAt
    · exact companionVectorWithin_eq_companionVector_of_lt (m + 1) y hlt
  rw [← hEqOn (Set.mem_Ici.mpr le_rfl)]
  exact isFirstOrderVolterraSysSol_congr hEqOn
    (companionVectorWithin_isFirstOrderVolterraSysSol hsol)

/-- Second-order (`n = 2`) specialization of the companion system reduction. -/
theorem companionVector_two_sys {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ : ℝ} {y : ℝ → ℝ}
    (hsol : IsHigherOrderVolterraIDESol 2 f K x₀ y) (hy0 : ContDiffAt ℝ 1 y x₀) :
    IsFirstOrderVolterraSysSol (companionFSys 1 f) (companionKSys 1 K)
        x₀ (companionVector 2 y x₀) (companionVector 2 y) ∧
      (∀ x, x₀ < x → HasDerivAt (fun t ↦ companionVector 2 y t 0) (companionVector 2 y x 1) x ∧
        HasDerivAt (fun t ↦ companionVector 2 y t 1)
          (f x (companionVector 2 y x 0) + ∫ t in x₀..x, K x (companionVector 2 y t 0) t) x) ∧
      companionVector 2 y x₀ 1 = deriv (fun t ↦ companionVector 2 y t 0) x₀ := by
  have hsys := companionVector_isFirstOrderVolterraSysSol hsol (Or.inr hy0)
  refine ⟨hsys, fun x hx ↦ ?_, by simp [companionVector_apply, iteratedDeriv_one]⟩
  have h0 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 0
  have h1 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 1
  simp only [companionFSys_apply, companionKSys_apply, Fin.val_zero, zero_lt_one, ↓reduceDIte,
    ↓reduceIte, intervalIntegral.integral_zero, add_zero, Fin.val_one, lt_self_iff_false]
    at h0 h1
  exact ⟨h0, h1⟩

/-- Third-order (`n = 3`) specialization of the companion system reduction. -/
theorem companionVector_three_sys {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ} {x₀ : ℝ} {y : ℝ → ℝ}
    (hsol : IsHigherOrderVolterraIDESol 3 f K x₀ y) (hy0 : ContDiffAt ℝ 2 y x₀) :
    IsFirstOrderVolterraSysSol (companionFSys 2 f) (companionKSys 2 K)
        x₀ (companionVector 3 y x₀) (companionVector 3 y) ∧
      ∀ x, x₀ < x → HasDerivAt (fun t ↦ companionVector 3 y t 0) (companionVector 3 y x 1) x ∧
        HasDerivAt (fun t ↦ companionVector 3 y t 1) (companionVector 3 y x 2) x ∧
        HasDerivAt (fun t ↦ companionVector 3 y t 2)
          (f x (companionVector 3 y x 0) + ∫ t in x₀..x, K x (companionVector 3 y t 0) t) x := by
  have hsys := companionVector_isFirstOrderVolterraSysSol hsol (Or.inr hy0)
  refine ⟨hsys, fun x hx ↦ ?_⟩
  have h0 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 0
  have h1 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 1
  have h2 := ((isFirstOrderVolterraSysSol_iff _ _ _ _ _).mp hsys).2.2.2 x hx 2
  simp only [companionFSys_apply, companionKSys_apply, Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte,
    ↓reduceIte, intervalIntegral.integral_zero, add_zero, Fin.val_one, Nat.one_lt_ofNat,
    Fin.val_two, lt_self_iff_false] at h0 h1 h2
  exact ⟨h0, h1, h2⟩

/-- In `Y = companionVector 3 y`, `Y x₀ 2 = deriv (deriv y₁) x₀`. -/
theorem companionVector_three_init_last (y : ℝ → ℝ) (x₀ : ℝ) :
    companionVector 3 y x₀ 2 = deriv (deriv (fun t ↦ companionVector 3 y t 0)) x₀ := by
  have hy0 : (fun t ↦ companionVector 3 y t 0) = y := by ext t; simp [companionVector_apply]
  rw [hy0, companionVector_apply]; change iteratedDeriv 2 y x₀ = deriv (deriv y) x₀
  rw [iteratedDeriv_eq_iterate]; rfl

/-- Witness addressing `y₃(x₀) = y₂''(x₀)` vs `y₃(x₀) = y₁''(x₀)`. -/
theorem appendixA_order3_init_typo_counterexample (x₀ : ℝ) :
    let y : ℝ → ℝ := fun x ↦ x ^ 2; let Y := companionVector 3 y
    Y x₀ 2 = 2 ∧ deriv (deriv (fun t ↦ Y t 0)) x₀ = Y x₀ 2 ∧
      deriv (deriv (fun t ↦ Y t 1)) x₀ ≠ Y x₀ 2 := by
  intro y Y
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x; simp [(hasDerivAt_pow 2 x).deriv]
  have hy1 : (fun t ↦ Y t 1) = fun t ↦ 2 * t := by ext t; simp [Y, companionVector_apply, y]
  have hy2 : Y x₀ 2 = 2 := by
    simp only [Y, companionVector_apply, Fin.val_two, iteratedDeriv_eq_iterate,
      Function.iterate_succ, Function.iterate_zero, Function.comp_def, y]
    rw [hd1]; exact (by simpa using (hasDerivAt_id x₀).const_mul 2 :
      HasDerivAt (fun x : ℝ ↦ 2 * x) 2 x₀).deriv
  refine ⟨hy2, (companionVector_three_init_last y x₀).symm, ?_⟩
  rw [hy1, hy2]
  have hd2 : deriv (fun t : ℝ ↦ 2 * t) = fun _ : ℝ ↦ (2 : ℝ) := by ext t; simp
  rw [hd2, deriv_const]; norm_num

/-- Non-vacuity witness for `IsHigherOrderVolterraIDESol 2` and `companionVectorWithin_two_sys`
with nonzero kernel `K(x, u, t) = u - t ^ 2` and `y(x) = x ^ 2 + 1`. -/
theorem companionSystem_nonlinear_witness :
    let f : ℝ → ℝ → ℝ := fun x _ ↦ 2 - x
    let K : ℝ → ℝ → ℝ → ℝ := fun _ u t ↦ u - t ^ 2
    let y : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    K ≠ 0 ∧ IsHigherOrderVolterraIDESol 2 f K 0 y ∧
      (IsFirstOrderVolterraSysSol (companionFSys 1 f) (companionKSys 1 K)
          0 (companionVectorWithin 2 y 0 0) (companionVectorWithin 2 y 0) ∧
        (∀ x, 0 < x → HasDerivAt (fun t ↦ companionVectorWithin 2 y 0 t 0)
            (companionVectorWithin 2 y 0 x 1) x ∧
          HasDerivAt (fun t ↦ companionVectorWithin 2 y 0 t 1)
            (f x (companionVectorWithin 2 y 0 x 0) +
              ∫ t in (0 : ℝ)..x, K x (companionVectorWithin 2 y 0 t 0) t) x) ∧
        companionVectorWithin 2 y 0 0 1 =
          derivWithin (fun t ↦ companionVectorWithin 2 y 0 t 0) (Set.Ici 0) 0) := by
  intro f K y
  have hKne : K ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun (congrFun h 0) 1) 0; norm_num [K] at h0
  have hyC2 : ContDiffOn ℝ 2 y (Set.Ici 0) :=
    ((contDiff_id.pow 2).add contDiff_const).contDiffOn
  have hsol : IsHigherOrderVolterraIDESol 2 f K 0 y := by
    refine (isHigherOrderVolterraIDESol_iff 2 f K 0 y).mpr
      ⟨hyC2, fun _ _ ↦ by simp [K, y], fun x _ ↦ ?_⟩
    have hd1 : deriv y = fun s : ℝ ↦ 2 * s := by ext s; simp [y]
    have hd2 : iteratedDeriv 2 y x = 2 := by rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]; simp
    have hint : (∫ t in (0 : ℝ)..x, K x (y t) t) = x := by
      simp [K, y, intervalIntegral.integral_const]
    rw [hd2, hint]; dsimp [f]; ring
  exact ⟨hKne, hsol, companionVectorWithin_two_sys hsol⟩

/-- Concrete non-vacuity witness for `MeasureTheory.IsVolterraIntegroDiffSolOn` on `[0, ∞)` for
the companion reduction of `y(x) = x ^ 2 + 1` with `f(x, u) = 2 - x` and
`K(x, u, t) = u - t ^ 2`. -/
theorem companionSystem_nonlinear_isVolterraIntegroDiffSolOn :
    let f : ℝ → ℝ → ℝ := fun x _ ↦ 2 - x
    let K : ℝ → ℝ → ℝ → ℝ := fun _ u t ↦ u - t ^ 2
    let y : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    MeasureTheory.IsVolterraIntegroDiffSolOn (companionFSys 1 f)
      (fun x t v ↦ companionKSys 1 K x v t) 0 (companionVectorWithin 2 y 0 0) (Set.Ici 0)
      (companionVectorWithin 2 y 0) := by
  intro f K y
  refine isVolterraIntegroDiffSolOn_of_isFirstOrderVolterraSysSol
    companionSystem_nonlinear_witness.2.2.1 ?_
  let Y₀ : ℝ → Fin 2 → ℝ := fun t r ↦ if r = 0 then t ^ 2 + 1 else 2 * t
  have hYeq : ∀ t ∈ Set.Ici (0 : ℝ), companionVectorWithin 2 y 0 t = Y₀ t := by
    intro t ht
    ext r
    fin_cases r
    · simp [companionVectorWithin_apply, Y₀, y]
    · have hdy : HasDerivWithinAt y (2 * t) (Set.Ici 0) t := by
        convert ((hasDerivAt_pow 2 t).add_const (1 : ℝ)).hasDerivWithinAt (s := Set.Ici 0) using 1
        simp
      simp [companionVectorWithin_apply, iteratedDerivWithin_one,
        hdy.derivWithin (uniqueDiffOn_Ici 0 t ht), Y₀]
  have hderivY₀ : HasDerivWithinAt Y₀ (companionFSys 1 f 0 (companionVectorWithin 2 y 0 0))
      (Set.Ici 0) 0 := by
    refine (hasDerivAt_pi.mpr fun r ↦ ?_).hasDerivWithinAt
    fin_cases r <;> dsimp
    · have h0 : companionFSys 1 f 0 (companionVectorWithin 2 y 0 0) 0 = 0 := by
        rw [hYeq 0 (Set.mem_Ici.mpr le_rfl)]
        simp [companionFSys_apply, Y₀]
      rw [h0]
      convert (hasDerivAt_pow 2 (0 : ℝ)).add_const (1 : ℝ) using 1
      · ext t; simp [Y₀]
      · norm_num
    · have h1 : companionFSys 1 f 0 (companionVectorWithin 2 y 0 0) 1 = 2 := by
        rw [hYeq 0 (Set.mem_Ici.mpr le_rfl)]
        simp [companionFSys_apply, Y₀, f]
      rw [h1]
      convert (hasDerivAt_id (0 : ℝ)).const_mul 2 using 1
      · ext t; simp [Y₀]
      · norm_num
  exact hderivY₀.congr hYeq (hYeq 0 (Set.mem_Ici.mpr le_rfl))

end CompanionSystems

end Papers.arxiv_2306_12600
