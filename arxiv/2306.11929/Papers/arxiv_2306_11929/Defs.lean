module
/- Source paper attribution (adapted work):
George Spahn and Doron Zeilberger, "Experimenting with Discrete Dynamical Systems",
arXiv:2306.11929 (2023-06-20; manuscript dated 2023-06-21, staged without version-pinned
metadata), https://arxiv.org/abs/2306.11929.
Copyright © 2023 George Spahn and Doron Zeilberger.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import PaperLib.Dynamics.DifferenceEquation.Contraction
public import PaperLib.Dynamics.DifferenceEquation.MonotoneDelay
public import PaperLib.Dynamics.DifferenceEquation.Stability
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shared Step Operators, Companion Maps, and Cycle Templates (`arXiv:2306.11929`)

This module collects the canonical delay-equation step operators, companion shift maps,
planar rational transformations, positivity and forward-invariance lemmas, and asymptotic
period-cycle templates appearing throughout George Spahn and Doron Zeilberger,
*Experimenting with Discrete Dynamical Systems* (`arXiv:2306.11929`).

## Main declarations

- **Preface recurrences**: `Papers.arxiv_2306_11929.logisticDelayStep`,
  `Papers.arxiv_2306_11929.logisticDelayOrbit_eq_iterate`,
  `Papers.arxiv_2306_11929.logisticDelayOrbit_mem_Icc`,
  `Papers.arxiv_2306_11929.logisticMap_half_gt_one`,
  `Papers.arxiv_2306_11929.posLinearFractional_orbit_pos`.
- **Amleh–Ladas step operators and cycle templates**:
  `Papers.arxiv_2306_11929.amlehLadas1Step`, `Papers.arxiv_2306_11929.amlehLadas1Map`,
  `Papers.arxiv_2306_11929.amlehLadas2Step`, `Papers.arxiv_2306_11929.amlehLadas3Step`,
  `Papers.arxiv_2306_11929.amlehLadas4Step`,
  `Papers.arxiv_2306_11929.conj2Period4Template`,
  `Papers.arxiv_2306_11929.conj3Period5Template`,
  `Papers.arxiv_2306_11929.conj4Period6Template`,
  `Papers.arxiv_2306_11929.conj4MisprintedTemplate`.
- **Lyness and generalized Lyness operators**:
  `Papers.arxiv_2306_11929.lyness2Step`, `Papers.arxiv_2306_11929.lyness3Step`,
  `Papers.arxiv_2306_11929.lyness4Step`, `Papers.arxiv_2306_11929.genLyness2Step`,
  `Papers.arxiv_2306_11929.genLynessStep`.
- **Random rational examples**:
  `Papers.arxiv_2306_11929.randomEq1Num`, `Papers.arxiv_2306_11929.randomEq1Den`,
  `Papers.arxiv_2306_11929.randomEq1Step`, `Papers.arxiv_2306_11929.randomEq2Step`,
  `Papers.arxiv_2306_11929.planarRRTMap`, `Papers.arxiv_2306_11929.planarRRTEucMap`.
- **Periodic-limit bridge**:
  `Papers.arxiv_2306_11929.periodicSeqOfFin`,
  `Papers.arxiv_2306_11929.tendsto_sub_periodicSeqOfFin_of_residues`.

## Source correspondence

Corresponds to the problem setup and definitions in `main.tex`
(Preface, Experimenting with Some Random Rational Difference Equations, The Amleh–Ladas
Fascinating Conjectures, Recalling Some Basics, Periodic Difference Equations, and Automated
Discovery of Invariants).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2306_11929/Errata.lean` for the
misprinted third entry of the period-six template in Amleh–Ladas Conjecture 4 (captured by
`conj4MisprintedTemplate` versus `conj4Period6Template`), as well as the numerator non-degeneracy
guard in `posLinearFractional_orbit_pos`.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2306_11929

/-! ### 1. Preface recurrences: logistic map and positive linear-fractional equations -/

section PrefaceRecurrences

/-- Delay-form step operator for the logistic difference equation
$x_{n+1} = \lambda x_n (1 - x_n)$ on `Fin 1 → ℝ`. -/
@[expose] def logisticDelayStep (lam : ℝ) (w : Fin 1 → ℝ) : ℝ :=
  Dynamics.logisticMap lam (w 0)

/-- Definitional unfolding of `logisticDelayStep`. -/
theorem logisticDelayStep_def (lam : ℝ) :
    logisticDelayStep lam = fun w ↦ Dynamics.logisticMap lam (w 0) :=
  rfl

/-- Evaluation formula for `logisticDelayStep`. -/
@[simp, grind =]
theorem logisticDelayStep_apply (lam : ℝ) (w : Fin 1 → ℝ) :
    logisticDelayStep lam w = lam * w 0 * (1 - w 0) :=
  rfl

/-- Equivalence between `Dynamics.delayOrbit (logisticDelayStep lam) ![x₀]` and iterates of
`Dynamics.logisticMap lam`. -/
theorem logisticDelayOrbit_eq_iterate (lam x₀ : ℝ) (n : ℕ) :
    Dynamics.delayOrbit (logisticDelayStep lam) ![x₀] n =
      (Dynamics.logisticMap lam)^[n] x₀ := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [Dynamics.delayOrbit_lt _ _ zero_lt_one]
    rfl
  | succ n ih =>
    rw [Dynamics.delayOrbit_add, Function.iterate_succ_apply', logisticDelayStep_apply,
      Fin.val_zero, Nat.add_zero, ih, Dynamics.logisticMap_apply]

/-- Forward invariance of `[0, 1]` for the logistic difference equation whenever `0 ≤ lam ≤ 4`
and the initial condition lies in `[0, 1]`. -/
theorem logisticDelayOrbit_mem_Icc {lam x₀ : ℝ} (hlam0 : 0 ≤ lam) (hlam4 : lam ≤ 4)
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Dynamics.delayOrbit (logisticDelayStep lam) ![x₀] n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [logisticDelayOrbit_eq_iterate]
  exact (Dynamics.mapsTo_logisticMap_unitInterval hlam0 hlam4).iterate n hx₀

/-- Sharpness of the parameter upper bound `lam ≤ 4`: if `4 < lam`, then `1 / 2 ∈ [0, 1]` maps
strictly outside `[0, 1]`. -/
theorem logisticMap_half_gt_one {lam : ℝ} (hlam : 4 < lam) :
    1 < Dynamics.logisticMap lam (1 / 2) := by
  rw [Dynamics.logisticMap_apply]
  linarith

/-- Every orbit of a degree-$1$ positive rational difference equation
$x_{n+1} = (a_0 + \sum_{i=1}^k a_i x_{n+1-i}) / (b_0 + \sum_{i=1}^k b_i x_{n+1-i})$ with
nonnegative coefficients, at least one strictly positive numerator and denominator coefficient,
and positive initial conditions `init : Fin k → ℝ` remains strictly positive for all `n : ℕ`. -/
theorem posLinearFractional_orbit_pos {k : ℕ} {a₀ : ℝ} {a : Fin k → ℝ}
    {b₀ : ℝ} {b : Fin k → ℝ}
    (ha₀ : 0 ≤ a₀) (ha : ∀ i, 0 ≤ a i) (ha_pos : 0 < a₀ ∨ ∃ i, 0 < a i)
    (hb₀ : 0 ≤ b₀) (hb : ∀ i, 0 ≤ b i) (hb_pos : 0 < b₀ ∨ ∃ i, 0 < b i)
    {init : Fin k → ℝ} (hinit : ∀ i, 0 < init i) (n : ℕ) :
    0 < Dynamics.delayOrbit (Dynamics.posLinearFractionalStep a₀ a b₀ b) init n :=
  Dynamics.delayOrbit_posLinearFractionalStep_pos ha₀ ha ha_pos hb₀ hb hb_pos hinit n

end PrefaceRecurrences

/-! ### 2. Amleh–Ladas step operators, invariants, and periodic templates -/

section AmlehLadasOperators

/-- Step operator for Amleh–Ladas Conjecture 1: $y_{n+3} = y_{n+1} / (y_{n+1} + y_n)$. -/
@[expose] noncomputable def amlehLadas1Step (w : Fin 3 → ℝ) : ℝ :=
  w 1 / (w 1 + w 0)

/-- Definitional unfolding of `amlehLadas1Step`. -/
theorem amlehLadas1Step_def :
    amlehLadas1Step = fun w : Fin 3 → ℝ ↦ w 1 / (w 1 + w 0) :=
  rfl

/-- Pointwise evaluation formula for `amlehLadas1Step`. -/
@[simp, grind =]
theorem amlehLadas1Step_apply (w : Fin 3 → ℝ) :
    amlehLadas1Step w = w 1 / (w 1 + w 0) :=
  rfl

/-- Companion shift map $T(x, y, z) = (y, z, y / (x + y))$ on `Fin 3 → ℝ` for Amleh–Ladas
Conjecture 1. -/
@[expose] noncomputable def amlehLadas1Map : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  Dynamics.companionShift amlehLadas1Step

/-- Definitional unfolding of `amlehLadas1Map`. -/
theorem amlehLadas1Map_def :
    amlehLadas1Map = Dynamics.companionShift amlehLadas1Step :=
  rfl

/-- Vector-level application of `amlehLadas1Map`. -/
theorem amlehLadas1Map_eq (w : Fin 3 → ℝ) :
    amlehLadas1Map w = Dynamics.companionShift amlehLadas1Step w :=
  rfl

/-- Evaluation of `amlehLadas1Map` at coordinate `i : Fin 3`. -/
@[simp, grind =]
theorem amlehLadas1Map_apply (w : Fin 3 → ℝ) (i : Fin 3) :
    amlehLadas1Map w i = Dynamics.companionShift amlehLadas1Step w i :=
  rfl

/-- For positive entries, `amlehLadas1Step w` lies strictly inside `(0, 1)`. -/
theorem amlehLadas1Step_mem_Ioo {w : Fin 3 → ℝ} (hw : ∀ i : Fin 3, 0 < w i) :
    amlehLadas1Step w ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : 0 < w 0 := hw 0
  have h1 : 0 < w 1 := hw 1
  rw [amlehLadas1Step_apply, Set.mem_Ioo]
  refine ⟨div_pos h1 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Every positive trajectory of `amlehLadas1Step` stays strictly positive for all `n : ℕ`. -/
theorem delayOrbit_amlehLadas1Step_pos {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit amlehLadas1Step init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ (amlehLadas1Step_mem_Ioo fun i ↦ hw i trivial).1) hinit n

/-- For `n ≥ 3`, every positive trajectory of `amlehLadas1Step` satisfies `0 < y n < 1`. -/
theorem delayOrbit_amlehLadas1Step_mem_Ioo {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    {n : ℕ} (hn : 3 ≤ n) :
    Dynamics.delayOrbit amlehLadas1Step init n ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rw [Dynamics.delayOrbit_add]
  exact amlehLadas1Step_mem_Ioo fun i ↦ delayOrbit_amlehLadas1Step_pos hinit (k + i.1)

/-- Step operator for Amleh–Ladas Conjecture 2: $y_{n+3} = (y_{n+2} + y_n) / y_{n+1}$. -/
@[expose] noncomputable def amlehLadas2Step (w : Fin 3 → ℝ) : ℝ :=
  (w 2 + w 0) / w 1

/-- Definitional unfolding of `amlehLadas2Step`. -/
theorem amlehLadas2Step_def :
    amlehLadas2Step = fun w : Fin 3 → ℝ ↦ (w 2 + w 0) / w 1 :=
  rfl

/-- Pointwise evaluation formula for `amlehLadas2Step`. -/
@[simp, grind =]
theorem amlehLadas2Step_apply (w : Fin 3 → ℝ) :
    amlehLadas2Step w = (w 2 + w 0) / w 1 :=
  rfl

/-- Every positive trajectory of `amlehLadas2Step` remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_amlehLadas2Step_pos {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit amlehLadas2Step init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ div_pos (add_pos (hw 2 trivial) (hw 0 trivial)) (hw 1 trivial)) hinit n

/-- Period-four cycle template $(\phi, \psi, (\phi + \psi^2)/(\phi\psi - 1),
(\phi^2 + \psi)/(\phi\psi - 1))$ for Amleh–Ladas Conjecture 2. -/
@[expose] noncomputable def conj2Period4Template (φ ψ : ℝ) : Fin 4 → ℝ :=
  ![φ, ψ, (φ + ψ ^ 2) / (φ * ψ - 1), (φ ^ 2 + ψ) / (φ * ψ - 1)]

/-- Definitional unfolding of `conj2Period4Template`. -/
theorem conj2Period4Template_def (φ ψ : ℝ) :
    conj2Period4Template φ ψ =
      ![φ, ψ, (φ + ψ ^ 2) / (φ * ψ - 1), (φ ^ 2 + ψ) / (φ * ψ - 1)] :=
  rfl

/-- Coordinate evaluation formula for `conj2Period4Template`. -/
@[simp, grind =]
theorem conj2Period4Template_apply (φ ψ : ℝ) (i : Fin 4) :
    conj2Period4Template φ ψ i =
      ![φ, ψ, (φ + ψ ^ 2) / (φ * ψ - 1), (φ ^ 2 + ψ) / (φ * ψ - 1)] i :=
  rfl

/-- Step operator for Amleh–Ladas Conjecture 3: $y_{n+3} = (1 + y_n) / y_{n+2}$. -/
@[expose] noncomputable def amlehLadas3Step (w : Fin 3 → ℝ) : ℝ :=
  (1 + w 0) / w 2

/-- Definitional unfolding of `amlehLadas3Step`. -/
theorem amlehLadas3Step_def :
    amlehLadas3Step = fun w : Fin 3 → ℝ ↦ (1 + w 0) / w 2 :=
  rfl

/-- Pointwise evaluation formula for `amlehLadas3Step`. -/
@[simp, grind =]
theorem amlehLadas3Step_apply (w : Fin 3 → ℝ) :
    amlehLadas3Step w = (1 + w 0) / w 2 :=
  rfl

/-- Every positive trajectory of `amlehLadas3Step` remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_amlehLadas3Step_pos {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit amlehLadas3Step init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ div_pos (add_pos zero_lt_one (hw 0 trivial)) (hw 2 trivial)) hinit n

/-- Period-five cycle template $(\phi, \psi, (1 + \phi)/(\phi\psi - 1), \phi\psi - 1,
(1 + \psi)/(\phi\psi - 1))$ for Amleh–Ladas Conjecture 3. -/
@[expose] noncomputable def conj3Period5Template (φ ψ : ℝ) : Fin 5 → ℝ :=
  ![φ, ψ, (1 + φ) / (φ * ψ - 1), φ * ψ - 1, (1 + ψ) / (φ * ψ - 1)]

/-- Definitional unfolding of `conj3Period5Template`. -/
theorem conj3Period5Template_def (φ ψ : ℝ) :
    conj3Period5Template φ ψ =
      ![φ, ψ, (1 + φ) / (φ * ψ - 1), φ * ψ - 1, (1 + ψ) / (φ * ψ - 1)] :=
  rfl

/-- Coordinate evaluation formula for `conj3Period5Template`. -/
@[simp, grind =]
theorem conj3Period5Template_apply (φ ψ : ℝ) (i : Fin 5) :
    conj3Period5Template φ ψ i =
      ![φ, ψ, (1 + φ) / (φ * ψ - 1), φ * ψ - 1, (1 + ψ) / (φ * ψ - 1)] i :=
  rfl

/-- Step operator for Amleh–Ladas Conjecture 4: $y_{n+3} = (1 + y_{n+2}) / (y_{n+1} + y_n)$. -/
@[expose] noncomputable def amlehLadas4Step (w : Fin 3 → ℝ) : ℝ :=
  (1 + w 2) / (w 1 + w 0)

/-- Definitional unfolding of `amlehLadas4Step`. -/
theorem amlehLadas4Step_def :
    amlehLadas4Step = fun w : Fin 3 → ℝ ↦ (1 + w 2) / (w 1 + w 0) :=
  rfl

/-- Pointwise evaluation formula for `amlehLadas4Step`. -/
@[simp, grind =]
theorem amlehLadas4Step_apply (w : Fin 3 → ℝ) :
    amlehLadas4Step w = (1 + w 2) / (w 1 + w 0) :=
  rfl

/-- Every positive trajectory of `amlehLadas4Step` remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_amlehLadas4Step_pos {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit amlehLadas4Step init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ div_pos (add_pos zero_lt_one (hw 2 trivial))
      (add_pos (hw 1 trivial) (hw 0 trivial)))
    hinit n

/-- Repaired period-six cycle template $(\phi, \psi, \psi/\phi, 1/\phi, 1/\psi, \phi/\psi)$
for Amleh–Ladas Conjecture 4. -/
@[expose] noncomputable def conj4Period6Template (φ ψ : ℝ) : Fin 6 → ℝ :=
  ![φ, ψ, ψ / φ, 1 / φ, 1 / ψ, φ / ψ]

/-- Definitional unfolding of `conj4Period6Template`. -/
theorem conj4Period6Template_def (φ ψ : ℝ) :
    conj4Period6Template φ ψ = ![φ, ψ, ψ / φ, 1 / φ, 1 / ψ, φ / ψ] :=
  rfl

/-- Coordinate evaluation formula for `conj4Period6Template`. -/
@[simp, grind =]
theorem conj4Period6Template_apply (φ ψ : ℝ) (i : Fin 6) :
    conj4Period6Template φ ψ i = ![φ, ψ, ψ / φ, 1 / φ, 1 / ψ, φ / ψ] i :=
  rfl

/-- Literal period-six template $(\phi, \psi, \phi/\psi, 1/\phi, 1/\psi, \phi/\psi)$ printed in
`arXiv:2306.11929` (with $\phi/\psi$ in place of $\psi/\phi$ in coordinate $2$). -/
@[expose] noncomputable def conj4MisprintedTemplate (φ ψ : ℝ) : Fin 6 → ℝ :=
  ![φ, ψ, φ / ψ, 1 / φ, 1 / ψ, φ / ψ]

/-- Definitional unfolding of `conj4MisprintedTemplate`. -/
theorem conj4MisprintedTemplate_def (φ ψ : ℝ) :
    conj4MisprintedTemplate φ ψ = ![φ, ψ, φ / ψ, 1 / φ, 1 / ψ, φ / ψ] :=
  rfl

/-- Coordinate evaluation formula for `conj4MisprintedTemplate`. -/
@[simp, grind =]
theorem conj4MisprintedTemplate_apply (φ ψ : ℝ) (i : Fin 6) :
    conj4MisprintedTemplate φ ψ i = ![φ, ψ, φ / ψ, 1 / φ, 1 / ψ, φ / ψ] i :=
  rfl

end AmlehLadasOperators

/-! ### 3. Periodic sequence bridge -/

section PeriodicBridge

/-- Canonical `p`-periodic sequence `ℕ → ℝ` generated by repeating `c : Fin p → ℝ` (`0 < p`). -/
@[expose] def periodicSeqOfFin {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ) (n : ℕ) : ℝ :=
  c ⟨n % p, Nat.mod_lt n hp⟩

/-- Definitional unfolding of `periodicSeqOfFin`. -/
theorem periodicSeqOfFin_def {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ) :
    periodicSeqOfFin hp c = fun n ↦ c ⟨n % p, Nat.mod_lt n hp⟩ :=
  rfl

/-- Evaluation of `periodicSeqOfFin` at residue index `n : ℕ`. -/
@[simp, grind =]
theorem periodicSeqOfFin_apply {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ) (n : ℕ) :
    periodicSeqOfFin hp c n = c ⟨n % p, Nat.mod_lt n hp⟩ :=
  rfl

/-- `periodicSeqOfFin hp c` is `Function.Periodic` of period `p`. -/
theorem periodic_periodicSeqOfFin {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ) :
    Function.Periodic (periodicSeqOfFin hp c) p := fun n ↦ by
  simp only [periodicSeqOfFin_apply, Nat.add_mod_right]

/-- Evaluating `periodicSeqOfFin hp c` at `r : Fin p` recovers `c r`. -/
theorem periodicSeqOfFin_fin {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ) (r : Fin p) :
    periodicSeqOfFin hp c r.1 = c r := by
  simp only [periodicSeqOfFin_apply, Nat.mod_eq_of_lt r.isLt, Fin.eta]

/-- If every residue subsequence `j ↦ y (p * j + r)` (`r : Fin p`) converges to `c r`, then
`y n - periodicSeqOfFin hp c n → 0` as `n → ∞`. -/
theorem tendsto_sub_periodicSeqOfFin_of_residues {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ)
    {y : ℕ → ℝ} (hres : ∀ r : Fin p, Tendsto (fun j : ℕ ↦ y (p * j + r.1)) atTop (𝓝 (c r))) :
    Tendsto (fun n : ℕ ↦ y n - periodicSeqOfFin hp c n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hstep : ∀ r : Fin p, ∃ J : ℕ, ∀ j ≥ J, |y (p * j + r.1) - c r| < ε := by
    intro r
    have hr := Metric.tendsto_atTop.mp (hres r) ε hε
    simpa only [Real.dist_eq] using hr
  choose J_fn hJ_fn using hstep
  have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩
  let Jmax : ℕ := Finset.univ.sup' hne J_fn
  refine ⟨p * Jmax, fun n hn ↦ ?_⟩
  let r : Fin p := ⟨n % p, Nat.mod_lt n hp⟩
  have hsplit : p * (n / p) + r.1 = n := Nat.div_add_mod n p
  have hdiv_ge : Jmax ≤ n / p :=
    (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using hn)
  have hr_ge : J_fn r ≤ n / p := (Finset.le_sup' J_fn (Finset.mem_univ r)).trans hdiv_ge
  have hbound := hJ_fn r (n / p) hr_ge
  rw [hsplit] at hbound
  simpa only [Real.dist_eq, sub_zero, periodicSeqOfFin_apply] using hbound

end PeriodicBridge

/-! ### 4. Lyness and generalized Lyness operators -/

section LynessOperators

/-- Step operator for the second-order Lyness equation $x_{n+1} = (1 + x_n) / x_{n-1}$. -/
@[expose] noncomputable def lyness2Step (w : Fin 2 → ℝ) : ℝ :=
  (1 + w 1) / w 0

/-- Definitional unfolding of `lyness2Step`. -/
theorem lyness2Step_def : lyness2Step = fun w : Fin 2 → ℝ ↦ (1 + w 1) / w 0 :=
  rfl

/-- Pointwise evaluation formula for `lyness2Step`. -/
@[simp, grind =]
theorem lyness2Step_apply (w : Fin 2 → ℝ) : lyness2Step w = (1 + w 1) / w 0 :=
  rfl

/-- Every positive trajectory of `lyness2Step` remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_lyness2Step_pos {init : Fin 2 → ℝ} (hinit : ∀ i : Fin 2, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit lyness2Step init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ div_pos (add_pos zero_lt_one (hw 1 trivial)) (hw 0 trivial)) hinit n

/-- Step operator for the third-order Lyness equation $x_{n+1} = (1 + x_n + x_{n-1}) / x_{n-2}$.
-/
@[expose] noncomputable def lyness3Step (w : Fin 3 → ℝ) : ℝ :=
  (1 + w 2 + w 1) / w 0

/-- Definitional unfolding of `lyness3Step`. -/
theorem lyness3Step_def : lyness3Step = fun w : Fin 3 → ℝ ↦ (1 + w 2 + w 1) / w 0 :=
  rfl

/-- Pointwise evaluation formula for `lyness3Step`. -/
@[simp, grind =]
theorem lyness3Step_apply (w : Fin 3 → ℝ) : lyness3Step w = (1 + w 2 + w 1) / w 0 :=
  rfl

/-- Every positive trajectory of `lyness3Step` remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_lyness3Step_pos {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit lyness3Step init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ div_pos (add_pos (add_pos zero_lt_one (hw 2 trivial)) (hw 1 trivial))
      (hw 0 trivial))
    hinit n

/-- Step operator for the fourth-order Lyness equation
$x_{n+1} = (1 + x_n + x_{n-1} + x_{n-2}) / x_{n-3}$. -/
@[expose] noncomputable def lyness4Step (w : Fin 4 → ℝ) : ℝ :=
  (1 + w 3 + w 2 + w 1) / w 0

/-- Definitional unfolding of `lyness4Step`. -/
theorem lyness4Step_def : lyness4Step = fun w : Fin 4 → ℝ ↦ (1 + w 3 + w 2 + w 1) / w 0 :=
  rfl

/-- Pointwise evaluation formula for `lyness4Step`. -/
@[simp, grind =]
theorem lyness4Step_apply (w : Fin 4 → ℝ) : lyness4Step w = (1 + w 3 + w 2 + w 1) / w 0 :=
  rfl

/-- Every positive trajectory of `lyness4Step` remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_lyness4Step_pos {init : Fin 4 → ℝ} (hinit : ∀ i : Fin 4, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit lyness4Step init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ div_pos
      (add_pos (add_pos (add_pos zero_lt_one (hw 3 trivial)) (hw 2 trivial)) (hw 1 trivial))
      (hw 0 trivial))
    hinit n

/-- Step operator for the second-order generalized Lyness equation
$x_{n+1} = (p + x_n) / x_{n-1}$. -/
@[expose] noncomputable def genLyness2Step (p : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  (p + w 1) / w 0

/-- Definitional unfolding of `genLyness2Step`. -/
theorem genLyness2Step_def (p : ℝ) : genLyness2Step p = fun w : Fin 2 → ℝ ↦ (p + w 1) / w 0 :=
  rfl

/-- Pointwise evaluation formula for `genLyness2Step`. -/
@[simp, grind =]
theorem genLyness2Step_apply (p : ℝ) (w : Fin 2 → ℝ) : genLyness2Step p w = (p + w 1) / w 0 :=
  rfl

/-- Every positive trajectory of `genLyness2Step p` (`0 < p`) remains strictly positive. -/
theorem delayOrbit_genLyness2Step_pos {p : ℝ} (hp : 0 < p) {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, 0 < init i) (n : ℕ) :
    0 < Dynamics.delayOrbit (genLyness2Step p) init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ div_pos (add_pos hp (hw 1 trivial)) (hw 0 trivial)) hinit n

/-- Step operator for the $(k+1)$-th order generalized Lyness equation
$x_{n+k+1} = (p + \sum_{j=1}^k x_{n+j}) / x_n$ on `Fin (k + 1) → ℝ`. -/
@[expose] noncomputable def genLynessStep (k : ℕ) (p : ℝ) (w : Fin (k + 1) → ℝ) : ℝ :=
  (p + ∑ i : Fin k, w i.succ) / w 0

/-- Definitional unfolding of `genLynessStep`. -/
theorem genLynessStep_def (k : ℕ) (p : ℝ) :
    genLynessStep k p = fun w : Fin (k + 1) → ℝ ↦ (p + ∑ i : Fin k, w i.succ) / w 0 :=
  rfl

/-- Pointwise evaluation formula for `genLynessStep`. -/
@[simp, grind =]
theorem genLynessStep_apply (k : ℕ) (p : ℝ) (w : Fin (k + 1) → ℝ) :
    genLynessStep k p w = (p + ∑ i : Fin k, w i.succ) / w 0 :=
  rfl

/-- For `0 < p` and positive initial conditions `init : Fin (k + 1) → ℝ`, every term of the
$(k+1)$-th order generalized Lyness orbit remains strictly positive. -/
theorem delayOrbit_genLynessStep_pos {k : ℕ} {p : ℝ} (hp : 0 < p) {init : Fin (k + 1) → ℝ}
    (hinit : ∀ i : Fin (k + 1), 0 < init i) (n : ℕ) :
    0 < Dynamics.delayOrbit (genLynessStep k p) init n :=
  Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ))
    (fun _ hw ↦ div_pos
      (add_pos_of_pos_of_nonneg hp (Finset.sum_nonneg fun i _ ↦ (hw i.succ trivial).le))
      (hw 0 trivial))
    hinit n

end LynessOperators

/-! ### 5. Random third-order equations and two-dimensional rational transformation -/

section RandomExamples

/-- Numerator of the random quadratic third-order rational difference equation (Eq. (1)):
evaluated on `a = w 2` ($x_n$), `b = w 1` ($x_{n-1}$), `c = w 0` ($x_{n-2}$). -/
@[expose] def randomEq1Num (a b c : ℝ) : ℝ :=
  17 * a ^ 2 + 2 * a * c + 20 * a * b + 21 * c ^ 2 + 25 * c * b + 17 * b ^ 2 +
    8 * a + 23 * c + 6 * b + 13

/-- Definitional unfolding of `randomEq1Num`. -/
theorem randomEq1Num_def :
    randomEq1Num = fun a b c : ℝ ↦
      17 * a ^ 2 + 2 * a * c + 20 * a * b + 21 * c ^ 2 + 25 * c * b + 17 * b ^ 2 +
        8 * a + 23 * c + 6 * b + 13 :=
  rfl

/-- Pointwise evaluation formula for `randomEq1Num`. -/
@[simp, grind =]
theorem randomEq1Num_apply (a b c : ℝ) :
    randomEq1Num a b c =
      17 * a ^ 2 + 2 * a * c + 20 * a * b + 21 * c ^ 2 + 25 * c * b + 17 * b ^ 2 +
        8 * a + 23 * c + 6 * b + 13 :=
  rfl

/-- Denominator of the random quadratic third-order rational difference equation (Eq. (1)):
evaluated on `a = w 2` ($x_n$), `b = w 1` ($x_{n-1}$), `c = w 0` ($x_{n-2}$). -/
@[expose] def randomEq1Den (a b c : ℝ) : ℝ :=
  4 * a ^ 2 + 4 * a * c + 29 * a * b + 10 * c ^ 2 + 4 * c * b + 4 * b ^ 2 +
    9 * a + 6 * c + 19 * b + 9

/-- Definitional unfolding of `randomEq1Den`. -/
theorem randomEq1Den_def :
    randomEq1Den = fun a b c : ℝ ↦
      4 * a ^ 2 + 4 * a * c + 29 * a * b + 10 * c ^ 2 + 4 * c * b + 4 * b ^ 2 +
        9 * a + 6 * c + 19 * b + 9 :=
  rfl

/-- Pointwise evaluation formula for `randomEq1Den`. -/
@[simp, grind =]
theorem randomEq1Den_apply (a b c : ℝ) :
    randomEq1Den a b c =
      4 * a ^ 2 + 4 * a * c + 29 * a * b + 10 * c ^ 2 + 4 * c * b + 4 * b ^ 2 +
        9 * a + 6 * c + 19 * b + 9 :=
  rfl

/-- Delay step operator for the random quadratic third-order rational difference equation
(Eq. (1)) on `Fin 3 → ℝ`. -/
@[expose] noncomputable def randomEq1Step (w : Fin 3 → ℝ) : ℝ :=
  randomEq1Num (w 2) (w 1) (w 0) / randomEq1Den (w 2) (w 1) (w 0)

/-- Definitional unfolding of `randomEq1Step`. -/
theorem randomEq1Step_def :
    randomEq1Step = fun w : Fin 3 → ℝ ↦
      randomEq1Num (w 2) (w 1) (w 0) / randomEq1Den (w 2) (w 1) (w 0) :=
  rfl

/-- Pointwise evaluation formula for `randomEq1Step`. -/
@[simp, grind =]
theorem randomEq1Step_apply (w : Fin 3 → ℝ) :
    randomEq1Step w = randomEq1Num (w 2) (w 1) (w 0) / randomEq1Den (w 2) (w 1) (w 0) :=
  rfl

/-- Every positive trajectory of `randomEq1Step` remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_randomEq1Step_pos {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit randomEq1Step init n := by
  refine Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ)) (fun w hw ↦ ?_) hinit n
  have h0 : 0 < w 0 := hw 0 trivial
  have h1 : 0 < w 1 := hw 1 trivial
  have h2 : 0 < w 2 := hw 2 trivial
  rw [Set.mem_Ioi, randomEq1Step_apply, randomEq1Num_apply, randomEq1Den_apply]
  positivity

/-- Delay step operator for the random linear-fractional third-order rational difference
equation (Eq. (2)) on `Fin 3 → ℝ`. -/
@[expose] noncomputable def randomEq2Step (w : Fin 3 → ℝ) : ℝ :=
  (17 + 5 * w 2 + 24 * w 1 + 16 * w 0) / (23 + 4 * w 2 + 19 * w 1 + 2 * w 0)

/-- Definitional unfolding of `randomEq2Step`. -/
theorem randomEq2Step_def :
    randomEq2Step = fun w : Fin 3 → ℝ ↦
      (17 + 5 * w 2 + 24 * w 1 + 16 * w 0) / (23 + 4 * w 2 + 19 * w 1 + 2 * w 0) :=
  rfl

/-- Pointwise evaluation formula for `randomEq2Step`. -/
@[simp, grind =]
theorem randomEq2Step_apply (w : Fin 3 → ℝ) :
    randomEq2Step w =
      (17 + 5 * w 2 + 24 * w 1 + 16 * w 0) / (23 + 4 * w 2 + 19 * w 1 + 2 * w 0) :=
  rfl

/-- Every positive trajectory of `randomEq2Step` remains strictly positive for all `n : ℕ`. -/
theorem delayOrbit_randomEq2Step_pos {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    0 < Dynamics.delayOrbit randomEq2Step init n := by
  refine Dynamics.delayOrbit_mem_of_mapsTo (s := Set.Ioi (0 : ℝ)) (fun w hw ↦ ?_) hinit n
  have h0 : 0 < w 0 := hw 0 trivial
  have h1 : 0 < w 1 := hw 1 trivial
  have h2 : 0 < w 2 := hw 2 trivial
  rw [Set.mem_Ioi, randomEq2Step_apply]
  positivity

/-- Two-dimensional random rational transformation `RRT(x, 2, 1, 30)` on `ℝ × ℝ`. -/
@[expose] noncomputable def planarRRTMap (z : ℝ × ℝ) : ℝ × ℝ :=
  ((18 + 20 * z.1 + 24 * z.2) / (11 + 19 * z.1 + 25 * z.2),
   (26 + 29 * z.1 + 28 * z.2) / (29 + 14 * z.1 + 18 * z.2))

/-- Definitional unfolding of `planarRRTMap`. -/
theorem planarRRTMap_def :
    planarRRTMap = fun z : ℝ × ℝ ↦
      ((18 + 20 * z.1 + 24 * z.2) / (11 + 19 * z.1 + 25 * z.2),
       (26 + 29 * z.1 + 28 * z.2) / (29 + 14 * z.1 + 18 * z.2)) :=
  rfl

/-- Pointwise evaluation formula for `planarRRTMap`. -/
@[simp, grind =]
theorem planarRRTMap_apply (z : ℝ × ℝ) :
    planarRRTMap z =
      ((18 + 20 * z.1 + 24 * z.2) / (11 + 19 * z.1 + 25 * z.2),
       (26 + 29 * z.1 + 28 * z.2) / (29 + 14 * z.1 + 18 * z.2)) :=
  rfl

/-- Forward invariance of `(0, ∞) × (0, ∞)` under `planarRRTMap`. -/
theorem planarRRTMap_mapsTo_pos :
    Set.MapsTo planarRRTMap {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2} := by
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  rw [Set.mem_ofPred_eq, planarRRTMap_apply]
  exact ⟨div_pos (by positivity) (by positivity), div_pos (by positivity) (by positivity)⟩

/-- Euclidean `PiLp 2` formulation of `planarRRTMap` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def planarRRTEucMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    (18 + 20 * x 0 + 24 * x 1) / (11 + 19 * x 0 + 25 * x 1),
    (26 + 29 * x 0 + 28 * x 1) / (29 + 14 * x 0 + 18 * x 1)
  ]

/-- Definitional unfolding of `planarRRTEucMap`. -/
theorem planarRRTEucMap_def :
    planarRRTEucMap = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![
        (18 + 20 * x 0 + 24 * x 1) / (11 + 19 * x 0 + 25 * x 1),
        (26 + 29 * x 0 + 28 * x 1) / (29 + 14 * x 0 + 18 * x 1)
      ] :=
  rfl

/-- First coordinate evaluation of `planarRRTEucMap`. -/
@[simp, grind =]
theorem planarRRTEucMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarRRTEucMap x 0 = (18 + 20 * x 0 + 24 * x 1) / (11 + 19 * x 0 + 25 * x 1) :=
  rfl

/-- Second coordinate evaluation of `planarRRTEucMap`. -/
@[simp, grind =]
theorem planarRRTEucMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarRRTEucMap x 1 = (26 + 29 * x 0 + 28 * x 1) / (29 + 14 * x 0 + 18 * x 1) :=
  rfl

/-- Forward invariance of the positive orthant `{x : EuclideanSpace ℝ (Fin 2) | ∀ i, 0 < x i}`
under `planarRRTEucMap`. -/
theorem planarRRTEucMap_mapsTo_pos :
    Set.MapsTo planarRRTEucMap
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i}
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, 0 < x i} := by
  intro x hx i
  have hx0 : 0 < x 0 := hx 0
  have hx1 : 0 < x 1 := hx 1
  fin_cases i <;> dsimp <;> positivity

end RandomExamples

end Papers.arxiv_2306_11929
