module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Beneduci, Giovanni Mascali,
   "Forest fire spreading: a nonlinear stochastic model continuous in space and time",
   arXiv:2309.00660 (v1), https://arxiv.org/abs/2309.00660. Original paper copyright (c) 2023
   Roberto Beneduci, Giovanni Mascali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2309_00660.BanachFieldSpace
public import Papers.arxiv_2309_00660.BurningProcess
public import Papers.arxiv_2309_00660.MemorylessModel
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Memoryless Integral Operators, Windowed Assumptions, and Invariant Domain

Formalization in Lean 4 (under standard Lean axioms) of the global memoryless integral operator
$\hat{F}$, the windowed integral operator $\hat{F}_{[a, b]}$, the windowed regularity and
small-step assumptions, and the closed invariant subset
$S_{[a, b]} \subset \mathcal{L}^\infty([a, b])$ together with its measurability and
integrability properties from the Appendix of Roberto Beneduci and Giovanni Mascali,
*Forest fire spreading: a nonlinear stochastic model continuous in space and time*
(`arXiv:2309.00660v1`).

## Main declarations

* `Papers.arxiv_2309_00660.memorylessIntegralOpF`,
  `Papers.arxiv_2309_00660.memorylessIntegralOpG`,
  `Papers.arxiv_2309_00660.memorylessIntegralOp`,
  `Papers.arxiv_2309_00660.memoryless_isFixedPt_iff_solves_system1`,
  `Papers.arxiv_2309_00660.memoryless_isFixedPt_initial_iff`:
  global memoryless integral operator $\hat{F}$ and fixed-point characterizations.
* `Papers.arxiv_2309_00660.memorylessWindowBurnt`,
  `Papers.arxiv_2309_00660.memorylessWindowIgnited`,
  `Papers.arxiv_2309_00660.memorylessWindowOpF`,
  `Papers.arxiv_2309_00660.memorylessWindowOpG`,
  `Papers.arxiv_2309_00660.memorylessWindowOp`:
  windowed memoryless integral operator $\hat{F}_{[a, b]}$ starting at time $a$.
* `Papers.arxiv_2309_00660.MemorylessWindowAssumptions`,
  `Papers.arxiv_2309_00660.memorylessInvariantSet`,
  `Papers.arxiv_2309_00660.mem_memorylessInvariantSet_iff`,
  `Papers.arxiv_2309_00660.isClosed_memorylessInvariantSet`,
  `Papers.arxiv_2309_00660.isComplete_memorylessInvariantSet`:
  windowed assumptions on $[a, b]$ and closedness/completeness of $S_{[a, b]}$ in
  `BoundedTimePair X a b`.
* `Papers.arxiv_2309_00660.intervalIntegrable_windowBurnt_of_mem`,
  `Papers.arxiv_2309_00660.integrable_flux_integrand_of_mem`,
  `Papers.arxiv_2309_00660.measurable_fireSpreadingFlux_of_mem`,
  `Papers.arxiv_2309_00660.intervalIntegrable_fireSpreadingFlux_of_mem`:
  spatial integrability, joint measurability, and time-interval integrability of the burning and
  fire-spreading integrands for trajectories in $S_{[a, b]}$.

## Source correspondence

- `Beneduci_Mascali_Manuscript_Arxiv.tex`, Appendix Subsection "Existence and uniqueness of
  solutions I" (`\label{system1}`,
  lines 834–949).

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set Function
open scoped Topology Interval NNReal ENNReal BoundedContinuousFunction

namespace Papers.arxiv_2309_00660

/-! ### 1. Global Operator $\hat{F}$ and Windowed Operator $\hat{F}_{[a, b]}$ -/

section IntegralOperators

variable {X : Type*}

/-- Windowed burnt-tree density increment
$\int_a^t \alpha(\tau, \mathbf{x})\psi^F(\tau, \mathbf{x})\,d\tau$ starting at time $a$. -/
noncomputable def memorylessWindowBurnt (alpha : ℝ → X → ℝ) (a : ℝ)
    (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ tau in a..t, alpha tau x * psiF tau x

/-- Definitional unfolding of `memorylessWindowBurnt`. -/
theorem memorylessWindowBurnt_def (alpha : ℝ → X → ℝ) (a : ℝ)
    (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessWindowBurnt alpha a psiF t x = ∫ tau in a..t, alpha tau x * psiF tau x := by rfl

/-- The windowed burnt-tree density increment vanishes at the initial endpoint $t = a$. -/
@[simp, grind =]
theorem memorylessWindowBurnt_self (alpha : ℝ → X → ℝ) (a : ℝ)
    (psiF : ℝ → X → ℝ) (x : X) :
    memorylessWindowBurnt alpha a psiF a x = 0 := by
  simp [memorylessWindowBurnt_def]

/-- At initial endpoint $a = 0$, `memorylessWindowBurnt` coincides with `burntDensity`. -/
@[simp, grind =]
theorem memorylessWindowBurnt_zero (alpha : ℝ → X → ℝ)
    (psiF : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessWindowBurnt alpha 0 psiF t x = burntDensity alpha psiF t x := by
  rw [memorylessWindowBurnt_def, burntDensity_def]

variable [MeasurableSpace X]

/-- Firing component $\widetilde{\psi}^F(t, \mathbf{x})$ of the global memoryless integral
operator $\hat{F}$:
$$\widetilde{\psi}^F(t, \mathbf{x}) = f(\mathbf{x}) - \psi^B(t, \mathbf{x}) +
  \int_0^t \int_X \psi^G(\tau, \mathbf{x}) W(\tau, \mathbf{x}, \mathbf{y})
  |\psi^F(\tau, \mathbf{y})|\,d\mu(\mathbf{y})\,d\tau.$$ -/
noncomputable def memorylessIntegralOpF (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  f x - burntDensity alpha psiF t x +
    cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x

/-- Definitional unfolding of `memorylessIntegralOpF`. -/
theorem memorylessIntegralOpF_def (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessIntegralOpF μ alpha W f psiF psiG t x =
      f x - burntDensity alpha psiF t x +
        cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x := by rfl

/-- At $t = 0$, `memorylessIntegralOpF` evaluates to the initial firing density
$f(\mathbf{x})$. -/
@[simp, grind =]
theorem memorylessIntegralOpF_zero (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f : X → ℝ) (psiF psiG : ℝ → X → ℝ) (x : X) :
    memorylessIntegralOpF μ alpha W f psiF psiG 0 x = f x := by
  simp [memorylessIntegralOpF_def]

/-- Green component $\widetilde{\psi}^G(t, \mathbf{x})$ of the global memoryless integral operator
$\hat{F}$:
$$\widetilde{\psi}^G(t, \mathbf{x}) = g(\mathbf{x}) -
  \int_0^t \int_X \psi^G(\tau, \mathbf{x}) W(\tau, \mathbf{x}, \mathbf{y})
  |\psi^F(\tau, \mathbf{y})|\,d\mu(\mathbf{y})\,d\tau.$$ -/
noncomputable def memorylessIntegralOpG (μ : Measure X)
    (W : ℝ → X → X → ℝ) (g : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  g x - cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x

/-- Definitional unfolding of `memorylessIntegralOpG`. -/
theorem memorylessIntegralOpG_def (μ : Measure X)
    (W : ℝ → X → X → ℝ) (g : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessIntegralOpG μ W g psiF psiG t x =
      g x - cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x := by rfl

/-- At $t = 0$, `memorylessIntegralOpG` evaluates to the initial green density $g(\mathbf{x})$. -/
@[simp, grind =]
theorem memorylessIntegralOpG_zero (μ : Measure X)
    (W : ℝ → X → X → ℝ) (g : X → ℝ) (psiF psiG : ℝ → X → ℝ) (x : X) :
    memorylessIntegralOpG μ W g psiF psiG 0 x = g x := by
  simp [memorylessIntegralOpG_def]

/-- Global memoryless integral operator $\hat{F}$ acting on state pairs $(\psi^F, \psi^G)$ with
prescribed initial densities $(f, g)$. -/
noncomputable def memorylessIntegralOp (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f g : X → ℝ)
    (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) : (ℝ → X → ℝ) × (ℝ → X → ℝ) :=
  (memorylessIntegralOpF μ alpha W f psi.1 psi.2,
    memorylessIntegralOpG μ W g psi.1 psi.2)

/-- Definitional unfolding of `memorylessIntegralOp`. -/
theorem memorylessIntegralOp_def (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f g : X → ℝ) (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    memorylessIntegralOp μ alpha W f g psi =
      (memorylessIntegralOpF μ alpha W f psi.1 psi.2,
        memorylessIntegralOpG μ W g psi.1 psi.2) := by rfl

/-- First component of `memorylessIntegralOp`. -/
@[simp, grind =]
theorem memorylessIntegralOp_fst (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f g : X → ℝ) (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    (memorylessIntegralOp μ alpha W f g psi).1 =
      memorylessIntegralOpF μ alpha W f psi.1 psi.2 := by rfl

/-- Second component of `memorylessIntegralOp`. -/
@[simp, grind =]
theorem memorylessIntegralOp_snd (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f g : X → ℝ) (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    (memorylessIntegralOp μ alpha W f g psi).2 =
      memorylessIntegralOpG μ W g psi.1 psi.2 := by rfl

/-- A state pair $(\psi^F, \psi^G)$ is a fixed point of $\hat{F}$ with initial condition
$(\psi^F(0, \cdot), \psi^G(0, \cdot))$ if and only if it satisfies the nonlinear memoryless
integral system with $|\psi^F|$ for all $(t, \mathbf{x})$. -/
theorem memoryless_isFixedPt_iff_solves_system1 (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (psiF psiG : ℝ → X → ℝ) :
    IsFixedPt (memorylessIntegralOp μ alpha W (psiF 0) (psiG 0)) (psiF, psiG) ↔
      ∀ t x,
        psiF t x = psiF 0 x - burntDensity alpha psiF t x +
          cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x ∧
        psiG t x = psiG 0 x -
          cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x := by
  constructor
  · intro h t x
    have hF := congr_fun (congr_fun (congr_arg Prod.fst h.eq) t) x
    have hG := congr_fun (congr_fun (congr_arg Prod.snd h.eq) t) x
    rw [memorylessIntegralOp_fst, memorylessIntegralOpF_def] at hF
    rw [memorylessIntegralOp_snd, memorylessIntegralOpG_def] at hG
    exact ⟨hF.symm, hG.symm⟩
  · intro h
    ext t x
    · rw [memorylessIntegralOp_fst, memorylessIntegralOpF_def]
      exact (h t x).1.symm
    · rw [memorylessIntegralOp_snd, memorylessIntegralOpG_def]
      exact (h t x).2.symm

/-- Fixed-point characterization of $\hat{F}$ with prescribed initial densities $(f, g)$:
$(\psi^F, \psi^G)$ is a fixed point of `memorylessIntegralOp μ alpha W f g` if and only if
$\psi^F(0, \cdot) = f$, $\psi^G(0, \cdot) = g$, and $(\psi^F, \psi^G)$ satisfies the nonlinear
memoryless integral system for all $(t, \mathbf{x})$. -/
theorem memoryless_isFixedPt_initial_iff (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f g : X → ℝ) (psiF psiG : ℝ → X → ℝ) :
    IsFixedPt (memorylessIntegralOp μ alpha W f g) (psiF, psiG) ↔
      (∀ x, psiF 0 x = f x) ∧ (∀ x, psiG 0 x = g x) ∧
      ∀ t x,
        psiF t x = psiF 0 x - burntDensity alpha psiF t x +
          cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x ∧
        psiG t x = psiG 0 x -
          cumulativeIgnitedDensity μ psiG W (fun tau y ↦ |psiF tau y|) t x := by
  constructor
  · intro h
    have hF : ∀ t x, psiF t x = memorylessIntegralOpF μ alpha W f psiF psiG t x := fun t x ↦ by
      have heq := congr_fun (congr_fun (congr_arg Prod.fst h.eq) t) x
      rw [memorylessIntegralOp_fst] at heq
      exact heq.symm
    have hG : ∀ t x, psiG t x = memorylessIntegralOpG μ W g psiF psiG t x := fun t x ↦ by
      have heq := congr_fun (congr_fun (congr_arg Prod.snd h.eq) t) x
      rw [memorylessIntegralOp_snd] at heq
      exact heq.symm
    have hF0 : ∀ x, psiF 0 x = f x := fun x ↦ by
      simpa using hF 0 x
    have hG0 : ∀ x, psiG 0 x = g x := fun x ↦ by
      simpa using hG 0 x
    refine ⟨hF0, hG0, fun t x ↦ ⟨?_, ?_⟩⟩
    · rw [hF0 x, ← memorylessIntegralOpF_def]
      exact hF t x
    · rw [hG0 x, ← memorylessIntegralOpG_def]
      exact hG t x
  · rintro ⟨hF0, hG0, hsys⟩
    ext t x
    · rw [memorylessIntegralOp_fst, memorylessIntegralOpF_def, ← hF0 x]
      exact (hsys t x).1.symm
    · rw [memorylessIntegralOp_snd, memorylessIntegralOpG_def, ← hG0 x]
      exact (hsys t x).2.symm

/-- Windowed cumulative ignited density increment
$\int_a^t \int_X \psi^G(\tau, \mathbf{x}) W(\tau, \mathbf{x}, \mathbf{y})
|\psi^F(\tau, \mathbf{y})|\,d\mu(\mathbf{y})\,d\tau$ starting at time $a$. -/
noncomputable def memorylessWindowIgnited (μ : Measure X) (W : ℝ → X → X → ℝ) (a : ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ∫ tau in a..t, fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x

/-- Definitional unfolding of `memorylessWindowIgnited`. -/
theorem memorylessWindowIgnited_def (μ : Measure X) (W : ℝ → X → X → ℝ) (a : ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessWindowIgnited μ W a psiF psiG t x =
      ∫ tau in a..t, fireSpreadingFlux μ psiG W (fun s y ↦ |psiF s y|) tau x := by rfl

/-- The windowed cumulative ignited density increment vanishes at the initial endpoint $t = a$. -/
@[simp, grind =]
theorem memorylessWindowIgnited_self (μ : Measure X) (W : ℝ → X → X → ℝ) (a : ℝ)
    (psiF psiG : ℝ → X → ℝ) (x : X) :
    memorylessWindowIgnited μ W a psiF psiG a x = 0 := by
  simp [memorylessWindowIgnited_def]

/-- At initial endpoint $a = 0$, `memorylessWindowIgnited` coincides with
`cumulativeIgnitedDensity` evaluated at $|\psi^F|$. -/
@[simp, grind =]
theorem memorylessWindowIgnited_zero (μ : Measure X) (W : ℝ → X → X → ℝ)
    (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessWindowIgnited μ W 0 psiF psiG t x =
      cumulativeIgnitedDensity μ psiG W (fun s y ↦ |psiF s y|) t x := by
  rw [memorylessWindowIgnited_def, cumulativeIgnitedDensity_def]

/-- Firing component of the windowed memoryless integral operator $\hat{F}_{[a, b]}$ starting at
time $a$ with initial datum $f_a(\mathbf{x})$. -/
noncomputable def memorylessWindowOpF (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (a : ℝ) (fa : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  fa x - memorylessWindowBurnt alpha a psiF t x + memorylessWindowIgnited μ W a psiF psiG t x

/-- Definitional unfolding of `memorylessWindowOpF`. -/
theorem memorylessWindowOpF_def (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (a : ℝ) (fa : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessWindowOpF μ alpha W a fa psiF psiG t x =
      fa x - memorylessWindowBurnt alpha a psiF t x +
        memorylessWindowIgnited μ W a psiF psiG t x := by rfl

/-- At $t = a$, `memorylessWindowOpF` evaluates to $f_a(\mathbf{x})$. -/
@[simp, grind =]
theorem memorylessWindowOpF_self (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (a : ℝ) (fa : X → ℝ) (psiF psiG : ℝ → X → ℝ) (x : X) :
    memorylessWindowOpF μ alpha W a fa psiF psiG a x = fa x := by
  simp [memorylessWindowOpF_def]

/-- At $a = 0$, `memorylessWindowOpF` reduces to `memorylessIntegralOpF`. -/
@[simp, grind =]
theorem memorylessWindowOpF_zero (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessWindowOpF μ alpha W 0 f psiF psiG t x =
      memorylessIntegralOpF μ alpha W f psiF psiG t x := by
  simp [memorylessWindowOpF_def, memorylessIntegralOpF_def]

/-- Green component of the windowed memoryless integral operator $\hat{F}_{[a, b]}$ starting at
time $a$ with initial datum $g_a(\mathbf{x})$. -/
noncomputable def memorylessWindowOpG (μ : Measure X)
    (W : ℝ → X → X → ℝ) (a : ℝ) (ga : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  ga x - memorylessWindowIgnited μ W a psiF psiG t x

/-- Definitional unfolding of `memorylessWindowOpG`. -/
theorem memorylessWindowOpG_def (μ : Measure X)
    (W : ℝ → X → X → ℝ) (a : ℝ) (ga : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessWindowOpG μ W a ga psiF psiG t x =
      ga x - memorylessWindowIgnited μ W a psiF psiG t x := by rfl

/-- At $t = a$, `memorylessWindowOpG` evaluates to $g_a(\mathbf{x})$. -/
@[simp, grind =]
theorem memorylessWindowOpG_self (μ : Measure X)
    (W : ℝ → X → X → ℝ) (a : ℝ) (ga : X → ℝ) (psiF psiG : ℝ → X → ℝ) (x : X) :
    memorylessWindowOpG μ W a ga psiF psiG a x = ga x := by
  simp [memorylessWindowOpG_def]

/-- At $a = 0$, `memorylessWindowOpG` reduces to `memorylessIntegralOpG`. -/
@[simp, grind =]
theorem memorylessWindowOpG_zero (μ : Measure X)
    (W : ℝ → X → X → ℝ) (g : X → ℝ) (psiF psiG : ℝ → X → ℝ) (t : ℝ) (x : X) :
    memorylessWindowOpG μ W 0 g psiF psiG t x =
      memorylessIntegralOpG μ W g psiF psiG t x := by
  simp [memorylessWindowOpG_def, memorylessIntegralOpG_def]

/-- Windowed memoryless integral operator $\hat{F}_{[a, b]}$ starting at time $a$ with initial
densities $(f_a, g_a)$. -/
noncomputable def memorylessWindowOp (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (a : ℝ) (fa ga : X → ℝ)
    (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) : (ℝ → X → ℝ) × (ℝ → X → ℝ) :=
  (memorylessWindowOpF μ alpha W a fa psi.1 psi.2,
    memorylessWindowOpG μ W a ga psi.1 psi.2)

/-- Definitional unfolding of `memorylessWindowOp`. -/
theorem memorylessWindowOp_def (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (a : ℝ) (fa ga : X → ℝ) (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    memorylessWindowOp μ alpha W a fa ga psi =
      (memorylessWindowOpF μ alpha W a fa psi.1 psi.2,
        memorylessWindowOpG μ W a ga psi.1 psi.2) := by rfl

/-- First component of `memorylessWindowOp`. -/
@[simp, grind =]
theorem memorylessWindowOp_fst (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (a : ℝ) (fa ga : X → ℝ) (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    (memorylessWindowOp μ alpha W a fa ga psi).1 =
      memorylessWindowOpF μ alpha W a fa psi.1 psi.2 := by rfl

/-- Second component of `memorylessWindowOp`. -/
@[simp, grind =]
theorem memorylessWindowOp_snd (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (a : ℝ) (fa ga : X → ℝ) (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    (memorylessWindowOp μ alpha W a fa ga psi).2 =
      memorylessWindowOpG μ W a ga psi.1 psi.2 := by rfl

/-- At $a = 0$, `memorylessWindowOp` reduces to `memorylessIntegralOp`. -/
@[simp, grind =]
theorem memorylessWindowOp_zero (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (f g : X → ℝ) (psi : (ℝ → X → ℝ) × (ℝ → X → ℝ)) :
    memorylessWindowOp μ alpha W 0 f g psi =
      memorylessIntegralOp μ alpha W f g psi := by
  ext t x <;> simp

end IntegralOperators

/-! ### 2. Windowed Assumptions, Invariant Domain $S_{[a, b]}$, and Integrability -/

section WindowAssumptionsAndInvariantDomain

variable {X : Type*} [MeasurableSpace X]

/-- Assumptions on a finite-measure spatial domain $(X, \mu)$ and time window $[a, b]$
($T = b - a > 0$) with initial densities $(f_a, g_a)$:
* $\mu(X) \ne \top$, $M > 0$, $0 \le f_a(\mathbf{x})$, $0 \le g_a(\mathbf{x})$, and
  $f_a(\mathbf{x}) + g_a(\mathbf{x}) \le M$,
* $0 \le W(\tau, \mathbf{x}, \mathbf{y}) \le \overline{W}$ with $\overline{W} \ge 0$,
* $0 \le \alpha(\tau, \mathbf{x})$ and $\int_a^b \alpha(\tau, \mathbf{x})\,d\tau \le 1/2$,
* $2 M \mu.\mathrm{real}(X)\,\overline{W}\,(b - a) \le 1/4$,
together with measurability and interval integrability ensuring the windowed integral operator is
well-defined on $[a, b]$. -/
structure MemorylessWindowAssumptions (μ : Measure X) (alpha : ℝ → X → ℝ)
    (W : ℝ → X → X → ℝ) (a b M W_bar : ℝ) (fa ga : X → ℝ) : Prop where
  /-- Strictly positive time step $T = b - a > 0$. -/
  a_lt_b : a < b
  /-- Positive uniform density cap $M > 0$. -/
  M_pos : 0 < M
  /-- Non-negative kernel bound $\overline{W} \ge 0$. -/
  W_bar_nonneg : 0 ≤ W_bar
  /-- Finiteness of total spatial measure $\mu(X) \ne \top$, guarding $\mu.\mathrm{real}(X)$. -/
  univ_ne_top : μ Set.univ ≠ ⊤
  /-- Non-negative initial firing density $f_a(\mathbf{x}) \ge 0$. -/
  fa_nonneg : ∀ x, 0 ≤ fa x
  /-- Non-negative initial green density $g_a(\mathbf{x}) \ge 0$. -/
  ga_nonneg : ∀ x, 0 ≤ ga x
  /-- Total initial density cap $f_a(\mathbf{x}) + g_a(\mathbf{x}) \le M$. -/
  fa_add_ga_le : ∀ x, fa x + ga x ≤ M
  /-- Measurability of the initial firing density $f_a$. -/
  fa_meas : Measurable fa
  /-- Measurability of the initial green density $g_a$. -/
  ga_meas : Measurable ga
  /-- Non-negativity of the kernel $W(\tau, \mathbf{x}, \mathbf{y}) \ge 0$ on $[a, b]$. -/
  W_nonneg : ∀ tau ∈ Icc a b, ∀ x y, 0 ≤ W tau x y
  /-- Uniform kernel bound $W(\tau, \mathbf{x}, \mathbf{y}) \le \overline{W}$ on $[a, b]$. -/
  W_le : ∀ tau ∈ Icc a b, ∀ x y, W tau x y ≤ W_bar
  /-- Joint measurability of $W(\tau, \mathbf{x}, \mathbf{y})$ on
  $\mathbb{R} \times X \times X$. -/
  W_meas : Measurable (fun p : ℝ × X × X ↦ W p.1 p.2.1 p.2.2)
  /-- Non-negativity of the burning rate $\alpha(\tau, \mathbf{x}) \ge 0$ on $[a, b]$. -/
  alpha_nonneg : ∀ tau ∈ Icc a b, ∀ x, 0 ≤ alpha tau x
  /-- Joint measurability of $\alpha(\tau, \mathbf{x})$ in $(\tau, \mathbf{x})$. -/
  alpha_meas : Measurable (Function.uncurry alpha)
  /-- Interval integrability of $\alpha(\cdot, \mathbf{x})$ on $[a, b]$. -/
  alpha_intervalIntegrable : ∀ x, IntervalIntegrable (fun tau ↦ alpha tau x) volume a b
  /-- Windowed burning-rate bound $\int_a^b \alpha(\tau, \mathbf{x})\,d\tau \le 1/2$. -/
  alpha_integral_le : ∀ x, ∫ tau in a..b, alpha tau x ≤ 1 / 2
  /-- Contraction time-step smallness condition
  $2 M \mu.\mathrm{real}(X)\,\overline{W}\,(b - a) \le 1/4$. -/
  step_small : 2 * M * μ.real Set.univ * W_bar * (b - a) ≤ 1 / 4

/-- `MemorylessWindowAssumptions` entails `IsFiniteMeasure μ` via `univ_ne_top`. -/
theorem MemorylessWindowAssumptions.isFiniteMeasure
    {μ : Measure X} {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ}
    {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) :
    IsFiniteMeasure μ :=
  ⟨hp.univ_ne_top.lt_top⟩

/-- Pointwise bound $g_a(\mathbf{x}) \le M$ implied by $f_a(\mathbf{x}) \ge 0$ and
$f_a(\mathbf{x}) + g_a(\mathbf{x}) \le M$. -/
theorem MemorylessWindowAssumptions.ga_le_M
    {μ : Measure X} {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ}
    {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga) (x : X) :
    ga x ≤ M := by
  linarith [hp.fa_nonneg x, hp.fa_add_ga_le x]

/-- Invariant subset $S_{[a, b]} \subset \mathcal{L}^\infty([a, b])$ of pairs
$(\psi^F, \psi^G) : \mathrm{BoundedTimePair}\,X\,a\,b$ such that for all $t \in [a, b]$ and
$\mathbf{x} \in X$:
* $0 \le \psi^G(t, \mathbf{x}) \le g_a(\mathbf{x})$,
* $|\psi^F(t, \mathbf{x})| \le 2M$,
* $\psi^F(t, \cdot)$ and $\psi^G(t, \cdot)$ are measurable on $X$. -/
@[expose] def memorylessInvariantSet (a b M : ℝ) (ga : X → ℝ) :
    Set (BoundedTimePair X a b) :=
  {psi | (∀ (t : Icc a b) (x : X), 0 ≤ psi.2 x t ∧ psi.2 x t ≤ ga x) ∧
    (∀ (t : Icc a b) (x : X), |psi.1 x t| ≤ 2 * M) ∧
    (∀ t : Icc a b, Measurable (fun x ↦ psi.1 x t)) ∧
    (∀ t : Icc a b, Measurable (fun x ↦ psi.2 x t))}

/-- Definitional unfolding of `memorylessInvariantSet`. -/
theorem memorylessInvariantSet_def (a b M : ℝ) (ga : X → ℝ) :
    memorylessInvariantSet a b M ga =
      {psi : BoundedTimePair X a b |
        (∀ (t : Icc a b) (x : X), 0 ≤ psi.2 x t ∧ psi.2 x t ≤ ga x) ∧
        (∀ (t : Icc a b) (x : X), |psi.1 x t| ≤ 2 * M) ∧
        (∀ t : Icc a b, Measurable (fun x ↦ psi.1 x t)) ∧
        (∀ t : Icc a b, Measurable (fun x ↦ psi.2 x t))} := rfl

/-- Membership characterization for `memorylessInvariantSet`. -/
@[simp, grind =]
theorem mem_memorylessInvariantSet_iff {a b M : ℝ} {ga : X → ℝ}
    {psi : BoundedTimePair X a b} :
    psi ∈ memorylessInvariantSet a b M ga ↔
      (∀ (t : Icc a b) (x : X), 0 ≤ psi.2 x t ∧ psi.2 x t ≤ ga x) ∧
      (∀ (t : Icc a b) (x : X), |psi.1 x t| ≤ 2 * M) ∧
      (∀ t : Icc a b, Measurable (fun x ↦ psi.1 x t)) ∧
      (∀ t : Icc a b, Measurable (fun x ↦ psi.2 x t)) := Iff.rfl

/-- `memorylessInvariantSet` is sequentially closed, hence closed in the Banach space
`BoundedTimePair X a b`. -/
theorem isClosed_memorylessInvariantSet (a b M : ℝ) (ga : X → ℝ) :
    IsClosed (memorylessInvariantSet a b M ga) := by
  refine IsSeqClosed.isClosed fun u psi hu hlim ↦ ?_
  have h1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 psi.1) := (continuous_fst.tendsto psi).comp hlim
  have h2 : Tendsto (fun n ↦ (u n).2) atTop (𝓝 psi.2) := (continuous_snd.tendsto psi).comp hlim
  have hpt1 := fun t x ↦ tendsto_boundedTimeField_apply h1 t x
  have hpt2 := fun t x ↦ tendsto_boundedTimeField_apply h2 t x
  refine ⟨fun t x ↦ ⟨?_, ?_⟩, fun t x ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ge_of_tendsto (hpt2 t x) (Filter.Eventually.of_forall fun n ↦ ((hu n).1 t x).1)
  · exact le_of_tendsto (hpt2 t x) (Filter.Eventually.of_forall fun n ↦ ((hu n).1 t x).2)
  · exact le_of_tendsto (hpt1 t x).abs (Filter.Eventually.of_forall fun n ↦ (hu n).2.1 t x)
  · exact measurable_of_tendsto_metrizable (fun n ↦ (hu n).2.2.1 t)
      (tendsto_pi_nhds.mpr fun x ↦ hpt1 t x)
  · exact measurable_of_tendsto_metrizable (fun n ↦ (hu n).2.2.2 t)
      (tendsto_pi_nhds.mpr fun x ↦ hpt2 t x)

/-- `memorylessInvariantSet` is a complete subset of the Banach space `BoundedTimePair X a b`. -/
theorem isComplete_memorylessInvariantSet (a b M : ℝ) (ga : X → ℝ) :
    IsComplete (memorylessInvariantSet a b M ga) :=
  (isClosed_memorylessInvariantSet a b M ga).isComplete

/-- The windowed burnt integrand $\tau \mapsto \alpha(\tau, \mathbf{x}) \psi^F(\tau, \mathbf{x})$
is interval-integrable on $[a, b]$ for any `u : BoundedTimeField X a b`. -/
theorem intervalIntegrable_windowBurnt_of_mem {μ : Measure X} {alpha : ℝ → X → ℝ}
    {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    (u : BoundedTimeField X a b) (x : X) :
    IntervalIntegrable
      (fun tau ↦ alpha tau x * boundedTimeFieldExtend hp.a_lt_b.le u tau x) volume a b :=
  (hp.alpha_intervalIntegrable x).mul_continuousOn
    (continuous_boundedTimeFieldExtend hp.a_lt_b.le u x).continuousOn

/-- Spatial integrability of $y \mapsto \psi^G(\tau, \mathbf{x}) W(\tau, \mathbf{x}, y)
|\psi^F(\tau, y)|$ under $\mu$ when $(\psi^F, \psi^G) \in S_{[a, b]}$. -/
theorem integrable_flux_integrand_of_mem {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memorylessInvariantSet a b M ga)
    {tau : ℝ} (htau : tau ∈ Icc a b) (x : X) :
    Integrable (fun y ↦
      boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y *
        |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y|) μ := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hF_meas : Measurable (fun y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y|) := by
    simp_rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau]
    exact (hpsi.2.2.1 ⟨tau, htau⟩).norm
  have hW_meas : Measurable (fun y ↦ W tau x y) :=
    hp.W_meas.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmeas : Measurable (fun y ↦
      boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y *
        |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y|) :=
    (measurable_const.mul hW_meas).mul hF_meas
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (M * W_bar * (2 * M)) (Filter.Eventually.of_forall fun y ↦ ?_)
  have hGx : 0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ∧
      boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ≤ M := by
    rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.2 htau]
    have hG := hpsi.1 ⟨tau, htau⟩ x
    exact ⟨hG.1, hG.2.trans (hp.ga_le_M x)⟩
  have hFy : |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y| ≤ 2 * M := by
    rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau]
    exact hpsi.2.1 ⟨tau, htau⟩ y
  have hW_b : 0 ≤ W tau x y ∧ W tau x y ≤ W_bar :=
    ⟨hp.W_nonneg tau htau x y, hp.W_le tau htau x y⟩
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs, abs_of_nonneg hGx.1, abs_of_nonneg hW_b.1]
  exact mul_le_mul (mul_le_mul hGx.2 hW_b.2 hW_b.1 hp.M_pos.le) hFy (abs_nonneg _)
    (mul_nonneg hp.M_pos.le hp.W_bar_nonneg)

/-- Joint measurability of `fireSpreadingFlux` in $(\tau, \mathbf{x})$ for
$(\psi^F, \psi^G) \in S_{[a, b]}$. -/
theorem measurable_fireSpreadingFlux_of_mem {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memorylessInvariantSet a b M ga) :
    Measurable (fun p : ℝ × X ↦
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 s y|) p.1 p.2) := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hF_m : Measurable (fun p : ℝ × X ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 p.1 p.2|) :=
    (measurable_boundedTimeFieldExtend_of_measurable hp.a_lt_b.le hpsi.2.2.1).norm
  have hG_m : Measurable (fun p : ℝ × X ↦ boundedTimeFieldExtend hp.a_lt_b.le psi.2 p.1 p.2) :=
    measurable_boundedTimeFieldExtend_of_measurable hp.a_lt_b.le hpsi.2.2.2
  have hprod_m : StronglyMeasurable (fun q : (ℝ × X) × X ↦
      boundedTimeFieldExtend hp.a_lt_b.le psi.2 q.1.1 q.1.2 * W q.1.1 q.1.2 q.2 *
        |boundedTimeFieldExtend hp.a_lt_b.le psi.1 q.1.1 q.2|) := by
    have h1 : Measurable (fun q : (ℝ × X) × X ↦
        boundedTimeFieldExtend hp.a_lt_b.le psi.2 q.1.1 q.1.2) :=
      hG_m.comp measurable_fst
    have h2 : Measurable (fun q : (ℝ × X) × X ↦ W q.1.1 q.1.2 q.2) :=
      hp.W_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h3 : Measurable (fun q : (ℝ × X) × X ↦
        |boundedTimeFieldExtend hp.a_lt_b.le psi.1 q.1.1 q.2|) :=
      hF_m.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    exact ((h1.mul h2).mul h3).stronglyMeasurable
  have hint := hprod_m.integral_prod_right' (ν := μ)
  simpa only [fireSpreadingFlux_def] using hint.measurable

/-- Interval integrability of $\tau \mapsto a(\tau, \mathbf{x})$ on $[a, b]$ for
$(\psi^F, \psi^G) \in S_{[a, b]}$. -/
theorem intervalIntegrable_fireSpreadingFlux_of_mem {μ : Measure X}
    {alpha : ℝ → X → ℝ} {W : ℝ → X → X → ℝ} {a b M W_bar : ℝ} {fa ga : X → ℝ}
    (hp : MemorylessWindowAssumptions μ alpha W a b M W_bar fa ga)
    {psi : BoundedTimePair X a b} (hpsi : psi ∈ memorylessInvariantSet a b M ga) (x : X) :
    IntervalIntegrable (fun tau ↦
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 s y|) tau x) volume a b := by
  have : IsFiniteMeasure μ := hp.isFiniteMeasure
  have hmeas : Measurable (fun tau ↦
      fireSpreadingFlux μ (boundedTimeFieldExtend hp.a_lt_b.le psi.2) W
        (fun s y ↦ |boundedTimeFieldExtend hp.a_lt_b.le psi.1 s y|) tau x) :=
    (measurable_fireSpreadingFlux_of_mem hp hpsi).comp (measurable_id.prodMk measurable_const)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hp.a_lt_b.le]
  refine IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable
    (μ.real Set.univ * (M * W_bar * (2 * M))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with tau htau
  rw [Real.norm_eq_abs, fireSpreadingFlux_def]
  have hint := integrable_flux_integrand_of_mem hp hpsi htau x
  calc |∫ y, boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y *
          |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y| ∂μ|
      = ‖∫ y, boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y *
          |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y| ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x * W tau x y *
          |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y|‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _, M * W_bar * (2 * M) ∂μ := by
        refine integral_mono hint.norm (integrable_const _) fun y ↦ ?_
        have hGx : 0 ≤ boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ∧
            boundedTimeFieldExtend hp.a_lt_b.le psi.2 tau x ≤ M := by
          rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.2 htau]
          have hG := hpsi.1 ⟨tau, htau⟩ x
          exact ⟨hG.1, hG.2.trans (hp.ga_le_M x)⟩
        have hFy : |boundedTimeFieldExtend hp.a_lt_b.le psi.1 tau y| ≤ 2 * M := by
          rw [boundedTimeFieldExtend_of_mem hp.a_lt_b.le psi.1 htau]
          exact hpsi.2.1 ⟨tau, htau⟩ y
        have hW_b : 0 ≤ W tau x y ∧ W tau x y ≤ W_bar :=
          ⟨hp.W_nonneg tau htau x y, hp.W_le tau htau x y⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
          abs_of_nonneg hGx.1, abs_of_nonneg hW_b.1]
        exact mul_le_mul (mul_le_mul hGx.2 hW_b.2 hW_b.1 hp.M_pos.le) hFy (abs_nonneg _)
          (mul_nonneg hp.M_pos.le hp.W_bar_nonneg)
    _ = μ.real Set.univ * (M * W_bar * (2 * M)) := by
        rw [integral_const, smul_eq_mul]

end WindowAssumptionsAndInvariantDomain

end Papers.arxiv_2309_00660

end
