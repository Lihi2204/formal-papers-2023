module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Rastegaev, "On the sufficient
   conditions for the S-shaped Buckley--Leverett function", arXiv:2303.16803,
   https://arxiv.org/abs/2303.16803. Original paper copyright (c) 2023 Nikita Rastegaev,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Core Definitions and Calculus API for the Buckley--Leverett Fractional Flow Function

This module establishes the foundational definitions and differential-calculus API for the
Buckley--Leverett fractional flow function associated with two relative phase mobilities
`mₐ, m_b : ℝ → ℝ` on `[0, 1]`:

- `Papers.«arxiv-2303.16803».fractionalFlow`, the fractional flow
  $f(s) = m_a(s) / (m_a(s) + m_b(1 - s))$, together with its boundary values at $0, 1$, its value
  at $1/2$, and its symmetry identity for $m_b = m_a$.
- `Papers.«arxiv-2303.16803».IsSShaped`, asserting that $f''$ has a unique zero in $(0, 1)$.
- `Papers.«arxiv-2303.16803».HasC4Star`, the logarithmic-derivative monotonicity condition `(C4*)`
  requiring both $m'/m$ and $m''/m'$ to be strictly antitone on $(0, 1)$.
- `Papers.«arxiv-2303.16803».IsConvexMobility`, the convex relative mobility class satisfying
  `(C1)`--`(C3)` with $C^1$ regularity on $[0, 1]$ and $C^2$ regularity on $(0, 1)$ (so power laws
  $s^a$ for all $a > 1$ are included), together with closure under positive scaling and
  multiplication and a full calculus API.
- `Papers.«arxiv-2303.16803».IsMobilityClass`, the class $\mathcal{M}$ of convex mobilities
  satisfying condition `(C4)` ($m''/m'$ strictly antitone on $(0, 1)$).
- `Papers.«arxiv-2303.16803».sumMob` and `Papers.«arxiv-2303.16803».fluxNumer`, the total mobility
  $m(s) = m_a(s) + m_b(1 - s)$ and flux numerator
  $h(s) = m_a'(s) m_b(1 - s) + m_a(s) m_b'(1 - s)$, together with positivity, interior
  first/second/third derivative formulas, closed-interval boundary derivatives at $0$ and $1$, and
  symmetric identities for $m_b = m_a$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2303.16803»`:

- `fractionalFlow`, `fractionalFlow_def`, `fractionalFlow_zero_of_zero`,
  `fractionalFlow_one_of_zero`, `fractionalFlow_half_self`, `fractionalFlow_one_sub_self`.
- `IsSShaped`, `isSShaped_def`, `isSShaped_iff`, `isSShaped_iff_iteratedDeriv`.
- `HasC4Star`, `hasC4Star_def`, `hasC4Star_iff`, `HasC4Star.strictAntiOn_deriv_div`,
  `HasC4Star.strictAntiOn_deriv_deriv_div_deriv`.
- `IsConvexMobility`, `isConvexMobility_def`, `isConvexMobility_iff`,
  `isConvexMobility_of_contDiffOn`, `isConvexMobility_of_contDiffOn_two`,
  `IsConvexMobility.continuousOn_Icc`, `IsConvexMobility.continuousOn_derivWithin_Icc`,
  `IsConvexMobility.continuousOn_deriv_Ioo`, `IsConvexMobility.continuousOn_deriv_deriv_Ioo`,
  `IsConvexMobility.hasDerivAt_of_mem_Ioo`, `IsConvexMobility.hasDerivAt_deriv_of_mem_Ioo`,
  `IsConvexMobility.hasDerivWithinAt_Icc_zero`, `IsConvexMobility.strictMonoOn_derivWithin_Icc`,
  `IsConvexMobility.strictMonoOn_Icc`, `IsConvexMobility.strictMonoOn_deriv_Ioo`,
  `IsConvexMobility.pos_of_mem_Ioc`, `IsConvexMobility.pos_of_mem_Ioo`,
  `IsConvexMobility.deriv_pos_of_mem_Ioo`, `IsConvexMobility.deriv_deriv_pos_of_mem_Ioo`,
  `isConvexMobility_const_mul`, `isConvexMobility_mul`.
- `IsMobilityClass`, `isMobilityClass_def`, `isMobilityClass_iff`,
  `IsMobilityClass.isConvexMobility`, `IsMobilityClass.strictAntiOn_deriv_deriv_div_deriv`.
- `sumMob`, `sumMob_def`, `fluxNumer`, `fluxNumer_def`, `sumMob_pos_of_mem_Icc`,
  `fluxNumer_pos_of_mem_Ioo`, `hasDerivAt_sumMob`, `deriv_sumMob`, `hasDerivAt_deriv_sumMob`,
  `deriv_deriv_sumMob`, `hasDerivAt_fluxNumer`, `deriv_fluxNumer`, `hasDerivAt_fractionalFlow`,
  `deriv_fractionalFlow`, `hasDerivAt_deriv_fractionalFlow`, `deriv_deriv_fractionalFlow`,
  `continuousOn_deriv_deriv_fractionalFlow_Ioo`, `hasDerivWithinAt_fractionalFlow_Icc_zero`,
  `hasDerivWithinAt_fractionalFlow_Icc_one`, `derivWithin_fractionalFlow_Icc_zero`,
  `derivWithin_fractionalFlow_Icc_one`, `continuousOn_derivWithin_fractionalFlow_Icc`,
  `deriv_fractionalFlow_one_sub_self`, `deriv_deriv_fractionalFlow_one_sub_self`,
  `deriv_deriv_fractionalFlow_half_self`, `deriv_deriv_deriv_fractionalFlow_half_self`.

## Source correspondence

- `main.tex`:
  - Section 1 (Buckley--Leverett fractional flow formula): `fractionalFlow`.
  - Section 2, `\label{main_def}` (conditions `(C1)`--`(C4)` and class $\mathcal{M}$):
    `IsConvexMobility`, `IsMobilityClass`.
  - Section 2, `\label{lemma_on_C4}` (condition `(C4*)`): `HasC4Star`.
  - Section 2, `\label{main_theorem}`, `\label{main_eq}`, `\label{ddfrewrite}` (S-shapedness and
    the derivatives of $m$, $h$, and $f$): `IsSShaped`, `sumMob`, `fluxNumer`,
    `deriv_fractionalFlow`, `deriv_deriv_fractionalFlow`.
  - Section 3, `\label{counterexample_property}` (third derivative at $s = 1/2$ for $m_a = m_b$):
    `deriv_deriv_fractionalFlow_half_self`, `deriv_deriv_deriv_fractionalFlow_half_self`.
-/

public section

namespace Papers.arxiv_2303_16803

noncomputable section

open Set
open scoped Topology

/-! ### Fractional flow function and S-shapedness -/

section FractionalFlow

/-- The Buckley--Leverett fractional flow function `mₐ s / (mₐ s + m_b (1 - s))`. -/
def fractionalFlow (mₐ m_b : ℝ → ℝ) (s : ℝ) : ℝ :=
  mₐ s / (mₐ s + m_b (1 - s))

/-- Definitional expansion of `Papers.«arxiv-2303.16803».fractionalFlow`. -/
theorem fractionalFlow_def (mₐ m_b : ℝ → ℝ) (s : ℝ) :
    fractionalFlow mₐ m_b s = mₐ s / (mₐ s + m_b (1 - s)) := by rfl

/-- If `mₐ 0 = 0`, then `fractionalFlow mₐ m_b 0 = 0`. -/
@[simp, grind =]
theorem fractionalFlow_zero_of_zero {mₐ m_b : ℝ → ℝ} (hmₐ : mₐ 0 = 0) :
    fractionalFlow mₐ m_b 0 = 0 := by
  simp [fractionalFlow_def, hmₐ]

/-- If `mₐ 1 ≠ 0` and `m_b 0 = 0`, then `fractionalFlow mₐ m_b 1 = 1`. -/
@[simp, grind =]
theorem fractionalFlow_one_of_zero {mₐ m_b : ℝ → ℝ} (hmₐ : mₐ 1 ≠ 0) (hm_b : m_b 0 = 0) :
    fractionalFlow mₐ m_b 1 = 1 := by
  simp [fractionalFlow_def, hm_b, hmₐ]

/-- For equal mobilities `m` with `m (1 / 2) ≠ 0`, `fractionalFlow m m (1 / 2) = 1 / 2`. -/
theorem fractionalFlow_half_self {m : ℝ → ℝ} (hm : m (1 / 2) ≠ 0) :
    fractionalFlow m m (1 / 2) = 1 / 2 := by
  rw [fractionalFlow_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← two_mul]
  field_simp

/-- Symmetry identity `fractionalFlow m m (1 - s) = 1 - fractionalFlow m m s` whenever
`m s + m (1 - s) ≠ 0`. -/
theorem fractionalFlow_one_sub_self {m : ℝ → ℝ} {s : ℝ} (hs : m s + m (1 - s) ≠ 0) :
    fractionalFlow m m (1 - s) = 1 - fractionalFlow m m s := by
  rw [fractionalFlow_def, fractionalFlow_def, sub_sub_cancel]
  have hs' : m (1 - s) + m s ≠ 0 := by rwa [add_comm]
  field_simp
  ring

/-- A function `f : ℝ → ℝ` is S-shaped on `(0, 1)` when `deriv (deriv f)` has a unique zero
in `Set.Ioo (0 : ℝ) 1`. -/
def IsSShaped (f : ℝ → ℝ) : Prop :=
  ∃! s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv f) s = 0

/-- Definitional expansion of `Papers.«arxiv-2303.16803».IsSShaped`. -/
theorem isSShaped_def (f : ℝ → ℝ) :
    IsSShaped f ↔ ∃! s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv f) s = 0 := Iff.rfl

/-- Characterization of `Papers.«arxiv-2303.16803».IsSShaped`. -/
@[simp, grind =]
theorem isSShaped_iff (f : ℝ → ℝ) :
    IsSShaped f ↔ ∃! s ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv f) s = 0 := Iff.rfl

/-- Reformulation of `Papers.«arxiv-2303.16803».IsSShaped` in terms of `iteratedDeriv 2`. -/
theorem isSShaped_iff_iteratedDeriv (f : ℝ → ℝ) :
    IsSShaped f ↔ ∃! s ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 f s = 0 := by
  rw [isSShaped_iff, iteratedDeriv_succ, iteratedDeriv_one]

end FractionalFlow

/-! ### Condition `(C4*)` and relative mobility classes -/

section MobilityClasses

/-- Condition `(C4*)`: both `deriv m / m` and `deriv (deriv m) / deriv m` are strictly antitone
on `Set.Ioo (0 : ℝ) 1`. -/
def HasC4Star (m : ℝ → ℝ) : Prop :=
  StrictAntiOn (fun s ↦ deriv m s / m s) (Set.Ioo 0 1) ∧
    StrictAntiOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».HasC4Star`. -/
theorem hasC4Star_def (m : ℝ → ℝ) :
    HasC4Star m ↔
      StrictAntiOn (fun s ↦ deriv m s / m s) (Set.Ioo 0 1) ∧
        StrictAntiOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1) := Iff.rfl

/-- Characterization of `Papers.«arxiv-2303.16803».HasC4Star`. -/
@[simp, grind =]
theorem hasC4Star_iff (m : ℝ → ℝ) :
    HasC4Star m ↔
      StrictAntiOn (fun s ↦ deriv m s / m s) (Set.Ioo 0 1) ∧
        StrictAntiOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1) := Iff.rfl

/-- Strict antitonicity of `deriv m / m` on `Set.Ioo (0 : ℝ) 1` from `HasC4Star m`. -/
theorem HasC4Star.strictAntiOn_deriv_div {m : ℝ → ℝ} (hm : HasC4Star m) :
    StrictAntiOn (fun s ↦ deriv m s / m s) (Set.Ioo 0 1) := hm.1

/-- Strict antitonicity of `deriv (deriv m) / deriv m` on `Set.Ioo (0 : ℝ) 1` from
`HasC4Star m`. -/
theorem HasC4Star.strictAntiOn_deriv_deriv_div_deriv {m : ℝ → ℝ} (hm : HasC4Star m) :
    StrictAntiOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1) := hm.2

/-- Convex relative mobility predicate capturing `(C1)`--`(C3)` with `C^1` regularity on
`Set.Icc (0 : ℝ) 1` and `C^2` regularity on `Set.Ioo (0 : ℝ) 1`. -/
def IsConvexMobility (m : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 m (Set.Icc 0 1) ∧
    ContDiffOn ℝ 2 m (Set.Ioo 0 1) ∧
    (m 0 = 0 ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < m s) ∧
    (derivWithin m (Set.Icc 0 1) 0 = 0 ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < derivWithin m (Set.Icc 0 1) s) ∧
    (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv m) s)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».IsConvexMobility`. -/
theorem isConvexMobility_def (m : ℝ → ℝ) :
    IsConvexMobility m ↔
      ContDiffOn ℝ 1 m (Set.Icc 0 1) ∧
        ContDiffOn ℝ 2 m (Set.Ioo 0 1) ∧
        (m 0 = 0 ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < m s) ∧
        (derivWithin m (Set.Icc 0 1) 0 = 0 ∧
          ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < derivWithin m (Set.Icc 0 1) s) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv m) s) := Iff.rfl

/-- Characterization of `Papers.«arxiv-2303.16803».IsConvexMobility`. -/
@[simp, grind =]
theorem isConvexMobility_iff (m : ℝ → ℝ) :
    IsConvexMobility m ↔
      ContDiffOn ℝ 1 m (Set.Icc 0 1) ∧
        ContDiffOn ℝ 2 m (Set.Ioo 0 1) ∧
        (m 0 = 0 ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < m s) ∧
        (derivWithin m (Set.Icc 0 1) 0 = 0 ∧
          ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < derivWithin m (Set.Icc 0 1) s) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv m) s) := Iff.rfl

/-- Construct `IsConvexMobility m` from `C^1` regularity on `Set.Icc (0 : ℝ) 1`, `C^2` regularity
on `Set.Ioo (0 : ℝ) 1`, vanishing value and within-derivative at `0`, and strict positivity of
`deriv (deriv m)` on `Set.Ioo (0 : ℝ) 1`. -/
theorem isConvexMobility_of_contDiffOn {m : ℝ → ℝ}
    (hm1 : ContDiffOn ℝ 1 m (Set.Icc 0 1)) (hm2 : ContDiffOn ℝ 2 m (Set.Ioo 0 1))
    (hm0 : m 0 = 0) (hm'0 : derivWithin m (Set.Icc 0 1) 0 = 0)
    (hm'' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv m) s) :
    IsConvexMobility m := by
  have hc1 : ContinuousOn (derivWithin m (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hm1.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl
  have hderiv_eq : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      deriv (derivWithin m (Set.Icc 0 1)) s = deriv (deriv m) s := by
    intro s hs
    have hev : derivWithin m (Set.Icc 0 1) =ᶠ[𝓝 s] deriv m := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    exact hev.deriv_eq
  have hmono_d : StrictMonoOn (derivWithin m (Set.Icc 0 1)) (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc1 fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [hderiv_eq s hs]
    exact hm'' s hs
  have hpos_d : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < derivWithin m (Set.Icc 0 1) s := fun s hs ↦
    lt_of_eq_of_lt hm'0.symm (hmono_d (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self hs) hs.1)
  have hmono : StrictMonoOn m (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hm1.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
    exact hpos_d s (Ioo_subset_Ioc_self hs)
  have hpos : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < m s := by
    intro s hs
    rw [← hm0]
    exact hmono (left_mem_Icc.2 zero_le_one) (Ioc_subset_Icc_self hs) hs.1
  exact ⟨hm1, hm2, ⟨hm0, hpos⟩, ⟨hm'0, hpos_d⟩, hm''⟩

/-- Construct `IsConvexMobility m` from `C^2` regularity on `Set.Icc (0 : ℝ) 1`, vanishing
value and within-derivative at `0`, and strict positivity of `deriv (deriv m)` on
`Set.Ioo (0 : ℝ) 1`. -/
theorem isConvexMobility_of_contDiffOn_two {m : ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (Set.Icc 0 1)) (hm0 : m 0 = 0)
    (hm'0 : derivWithin m (Set.Icc 0 1) 0 = 0)
    (hm'' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv (deriv m) s) :
    IsConvexMobility m :=
  isConvexMobility_of_contDiffOn (hm.of_le one_le_two) (hm.mono Ioo_subset_Icc_self)
    hm0 hm'0 hm''

namespace IsConvexMobility

variable {m : ℝ → ℝ} (hm : IsConvexMobility m)

include hm in
/-- `C^1` regularity on `Set.Icc (0 : ℝ) 1`. -/
theorem contDiffOn_one_Icc : ContDiffOn ℝ 1 m (Set.Icc 0 1) := hm.1

include hm in
/-- `C^2` regularity on `Set.Ioo (0 : ℝ) 1`. -/
theorem contDiffOn_two_Ioo : ContDiffOn ℝ 2 m (Set.Ioo 0 1) := hm.2.1

include hm in
/-- Value at `0`: `m 0 = 0`. -/
theorem zero_eq : m 0 = 0 := hm.2.2.1.1

include hm in
/-- Strict positivity of `m` on `Set.Ioc (0 : ℝ) 1`. -/
theorem pos_of_mem_Ioc {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) : 0 < m s :=
  hm.2.2.1.2 s hs

include hm in
/-- Strict positivity of `m` on `Set.Ioo (0 : ℝ) 1`. -/
theorem pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < m s :=
  hm.pos_of_mem_Ioc (Ioo_subset_Ioc_self hs)

include hm in
/-- Nonnegativity of `m` on `Set.Icc (0 : ℝ) 1`. -/
theorem nonneg_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ m s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · exact hm.zero_eq.ge
  · exact (hm.pos_of_mem_Ioc ⟨hs0, hs.2⟩).le

include hm in
/-- Within-derivative at `0`: `derivWithin m (Set.Icc 0 1) 0 = 0`. -/
theorem derivWithin_Icc_zero : derivWithin m (Set.Icc 0 1) 0 = 0 := hm.2.2.2.1.1

include hm in
/-- Strict positivity of `derivWithin m (Set.Icc 0 1)` on `Set.Ioc (0 : ℝ) 1`. -/
theorem derivWithin_Icc_pos_of_mem_Ioc {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    0 < derivWithin m (Set.Icc 0 1) s :=
  hm.2.2.2.1.2 s hs

include hm in
/-- Continuity of `m` on `Set.Icc (0 : ℝ) 1`. -/
theorem continuousOn_Icc : ContinuousOn m (Set.Icc 0 1) :=
  hm.1.continuousOn

include hm in
/-- Continuity of `derivWithin m (Set.Icc 0 1)` on `Set.Icc (0 : ℝ) 1`. -/
theorem continuousOn_derivWithin_Icc :
    ContinuousOn (derivWithin m (Set.Icc 0 1)) (Set.Icc 0 1) :=
  hm.1.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl

include hm in
/-- Continuity of `deriv m` on `Set.Ioo (0 : ℝ) 1`. -/
theorem continuousOn_deriv_Ioo : ContinuousOn (deriv m) (Set.Ioo 0 1) :=
  hm.2.1.continuousOn_deriv_of_isOpen isOpen_Ioo one_le_two

include hm in
/-- Continuity of `deriv (deriv m)` on `Set.Ioo (0 : ℝ) 1`. -/
theorem continuousOn_deriv_deriv_Ioo : ContinuousOn (deriv (deriv m)) (Set.Ioo 0 1) :=
  (hm.2.1.deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl

include hm in
/-- Strict positivity of `deriv m` on `Set.Ioo (0 : ℝ) 1`. -/
theorem deriv_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < deriv m s := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  exact hm.derivWithin_Icc_pos_of_mem_Ioc (Ioo_subset_Ioc_self hs)

include hm in
/-- Strict positivity of `deriv (deriv m)` on `Set.Ioo (0 : ℝ) 1`. -/
theorem deriv_deriv_pos_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < deriv (deriv m) s :=
  hm.2.2.2.2 s hs

include hm in
/-- Differentiability of `m` at interior points `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt m (deriv m s) s :=
  ((hm.2.1 s hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt (by norm_num) |>.hasDerivAt

include hm in
/-- Differentiability of `deriv m` at interior points `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_deriv_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv m) (deriv (deriv m) s) s := by
  have h1 : ContDiffOn ℝ 1 (deriv m) (Set.Ioo 0 1) :=
    hm.2.1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact ((h1 s hs).contDiffAt (Ioo_mem_nhds hs.1 hs.2)).differentiableAt one_ne_zero |>.hasDerivAt

include hm in
/-- Within-differentiability of `m` on `Set.Icc (0 : ℝ) 1` at `s ∈ Set.Icc (0 : ℝ) 1`. -/
theorem hasDerivWithinAt_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt m (derivWithin m (Set.Icc 0 1) s) (Set.Icc 0 1) s :=
  (hm.1.differentiableOn one_ne_zero s hs).hasDerivWithinAt

include hm in
/-- Within-differentiability of `m` on `Set.Icc (0 : ℝ) 1` at `0` with derivative `0`. -/
theorem hasDerivWithinAt_Icc_zero : HasDerivWithinAt m 0 (Set.Icc 0 1) 0 := by
  simpa [hm.derivWithin_Icc_zero] using hm.hasDerivWithinAt_Icc (left_mem_Icc.2 zero_le_one)

include hm in
/-- Strict monotonicity of `derivWithin m (Set.Icc 0 1)` on `Set.Icc (0 : ℝ) 1`. -/
theorem strictMonoOn_derivWithin_Icc :
    StrictMonoOn (derivWithin m (Set.Icc 0 1)) (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hm.continuousOn_derivWithin_Icc fun s hs ↦ ?_
  rw [interior_Icc] at hs
  have hev : derivWithin m (Set.Icc 0 1) =ᶠ[𝓝 s] deriv m := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
  rw [hev.deriv_eq]
  exact hm.deriv_deriv_pos_of_mem_Ioo hs

include hm in
/-- Strict monotonicity of `m` on `Set.Icc (0 : ℝ) 1`. -/
theorem strictMonoOn_Icc : StrictMonoOn m (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hm.continuousOn_Icc fun s hs ↦ ?_
  rw [interior_Icc] at hs
  exact hm.deriv_pos_of_mem_Ioo hs

include hm in
/-- Strict monotonicity of `deriv m` on `Set.Ioo (0 : ℝ) 1`. -/
theorem strictMonoOn_deriv_Ioo : StrictMonoOn (deriv m) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
  exact hm.strictMonoOn_derivWithin_Icc (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy

end IsConvexMobility

/-- Scaling a convex mobility by a positive constant `c > 0` yields a convex mobility. -/
theorem isConvexMobility_const_mul {m : ℝ → ℝ} (hm : IsConvexMobility m) {c : ℝ} (hc : 0 < c) :
    IsConvexMobility (fun s ↦ c * m s) := by
  refine isConvexMobility_of_contDiffOn (contDiffOn_const.mul hm.contDiffOn_one_Icc)
    (contDiffOn_const.mul hm.contDiffOn_two_Ioo) (by simp [hm.zero_eq]) ?_ ?_
  · have h0 : HasDerivWithinAt (fun s ↦ c * m s) (c * 0) (Set.Icc 0 1) 0 :=
      hm.hasDerivWithinAt_Icc_zero.const_mul c
    simpa using h0.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))
  · intro s hs
    have h1 : deriv (fun y ↦ c * m y) = fun y ↦ c * deriv m y := by
      ext y
      exact deriv_const_mul_field c
    rw [h1]
    rw [deriv_const_mul_field c]
    exact mul_pos hc (hm.deriv_deriv_pos_of_mem_Ioo hs)

/-- Product of two convex mobilities is a convex mobility. -/
theorem isConvexMobility_mul {m₁ m₂ : ℝ → ℝ}
    (hm₁ : IsConvexMobility m₁) (hm₂ : IsConvexMobility m₂) :
    IsConvexMobility (fun s ↦ m₁ s * m₂ s) := by
  refine isConvexMobility_of_contDiffOn (hm₁.contDiffOn_one_Icc.mul hm₂.contDiffOn_one_Icc)
    (hm₁.contDiffOn_two_Ioo.mul hm₂.contDiffOn_two_Ioo)
    (by simp [hm₁.zero_eq, hm₂.zero_eq]) ?_ ?_
  · have h0 : HasDerivWithinAt (fun s ↦ m₁ s * m₂ s) (0 * m₂ 0 + m₁ 0 * 0) (Set.Icc 0 1) 0 :=
      hm₁.hasDerivWithinAt_Icc_zero.mul hm₂.hasDerivWithinAt_Icc_zero
    simpa using h0.derivWithin (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))
  · intro s hs
    have hev : deriv (fun y ↦ m₁ y * m₂ y) =ᶠ[𝓝 s]
        fun y ↦ deriv m₁ y * m₂ y + m₁ y * deriv m₂ y := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      exact ((hm₁.hasDerivAt_of_mem_Ioo hy).mul (hm₂.hasDerivAt_of_mem_Ioo hy)).deriv
    have hd : HasDerivAt (fun y ↦ deriv m₁ y * m₂ y + m₁ y * deriv m₂ y)
        ((deriv (deriv m₁) s * m₂ s + deriv m₁ s * deriv m₂ s) +
          (deriv m₁ s * deriv m₂ s + m₁ s * deriv (deriv m₂) s)) s :=
      ((hm₁.hasDerivAt_deriv_of_mem_Ioo hs).mul (hm₂.hasDerivAt_of_mem_Ioo hs)).add
        ((hm₁.hasDerivAt_of_mem_Ioo hs).mul (hm₂.hasDerivAt_deriv_of_mem_Ioo hs))
    rw [hev.deriv_eq, hd.deriv]
    have hm1p := hm₁.pos_of_mem_Ioo hs
    have hm2p := hm₂.pos_of_mem_Ioo hs
    have hd1p := hm₁.deriv_pos_of_mem_Ioo hs
    have hd2p := hm₂.deriv_pos_of_mem_Ioo hs
    have hdd1p := hm₁.deriv_deriv_pos_of_mem_Ioo hs
    have hdd2p := hm₂.deriv_deriv_pos_of_mem_Ioo hs
    positivity

/-- Mobility class `ℳ`: convex mobilities satisfying condition `(C4)` (`deriv (deriv m) / deriv m`
is strictly antitone on `Set.Ioo (0 : ℝ) 1`). -/
def IsMobilityClass (m : ℝ → ℝ) : Prop :=
  IsConvexMobility m ∧ StrictAntiOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».IsMobilityClass`. -/
theorem isMobilityClass_def (m : ℝ → ℝ) :
    IsMobilityClass m ↔
      IsConvexMobility m ∧
        StrictAntiOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1) := Iff.rfl

/-- Characterization of `Papers.«arxiv-2303.16803».IsMobilityClass`. -/
@[simp, grind =]
theorem isMobilityClass_iff (m : ℝ → ℝ) :
    IsMobilityClass m ↔
      IsConvexMobility m ∧
        StrictAntiOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1) := Iff.rfl

/-- Underlying `IsConvexMobility` from `IsMobilityClass m`. -/
theorem IsMobilityClass.isConvexMobility {m : ℝ → ℝ} (hm : IsMobilityClass m) :
    IsConvexMobility m := hm.1

/-- Condition `(C4)` (`deriv (deriv m) / deriv m` strictly antitone on `Set.Ioo (0 : ℝ) 1`)
from `IsMobilityClass m`. -/
theorem IsMobilityClass.strictAntiOn_deriv_deriv_div_deriv {m : ℝ → ℝ} (hm : IsMobilityClass m) :
    StrictAntiOn (fun s ↦ deriv (deriv m) s / deriv m s) (Set.Ioo 0 1) := hm.2

end MobilityClasses

/-! ### Auxiliary total mobility, flux numerator, and derivative formulas -/

section DerivativeFormulas

private lemma one_sub_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    1 - s ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩

private lemma one_sub_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    1 - s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩

private lemma hasDerivAt_one_sub (s : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) s :=
  ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).congr_deriv (by ring)

private lemma hasDerivWithinAt_one_sub_Icc (s : ℝ) :
    HasDerivWithinAt (fun y : ℝ ↦ 1 - y) (-1) (Set.Icc 0 1) s :=
  (hasDerivAt_one_sub s).hasDerivWithinAt

/-- Total mobility `sumMob mₐ m_b s = mₐ s + m_b (1 - s)`. -/
def sumMob (mₐ m_b : ℝ → ℝ) (s : ℝ) : ℝ :=
  mₐ s + m_b (1 - s)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».sumMob`. -/
theorem sumMob_def (mₐ m_b : ℝ → ℝ) (s : ℝ) :
    sumMob mₐ m_b s = mₐ s + m_b (1 - s) := by rfl

/-- Numerator of the first derivative of `fractionalFlow`:
`fluxNumer mₐ m_b s = deriv mₐ s * m_b (1 - s) + mₐ s * deriv m_b (1 - s)`. -/
def fluxNumer (mₐ m_b : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv mₐ s * m_b (1 - s) + mₐ s * deriv m_b (1 - s)

/-- Definitional expansion of `Papers.«arxiv-2303.16803».fluxNumer`. -/
theorem fluxNumer_def (mₐ m_b : ℝ → ℝ) (s : ℝ) :
    fluxNumer mₐ m_b s = deriv mₐ s * m_b (1 - s) + mₐ s * deriv m_b (1 - s) := by rfl

/-- Positivity of `sumMob mₐ m_b` on the closed interval `Set.Icc (0 : ℝ) 1`. -/
theorem sumMob_pos_of_mem_Icc {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < sumMob mₐ m_b s := by
  rw [sumMob_def]
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hm1 : 0 < m_b (1 - 0) := by
      simpa using hm_b.pos_of_mem_Ioc (right_mem_Ioc.2 zero_lt_one)
    linarith [hmₐ.nonneg_of_mem_Icc hs]
  · have hma : 0 < mₐ s := hmₐ.pos_of_mem_Ioc ⟨hs0, hs.2⟩
    have hmb : 0 ≤ m_b (1 - s) := hm_b.nonneg_of_mem_Icc (one_sub_mem_Icc hs)
    linarith

/-- Positivity of `fluxNumer mₐ m_b` on `Set.Ioo (0 : ℝ) 1`. -/
theorem fluxNumer_pos_of_mem_Ioo {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) : 0 < fluxNumer mₐ m_b s := by
  rw [fluxNumer_def]
  have hs' := one_sub_mem_Ioo hs
  have ha := hmₐ.pos_of_mem_Ioo hs
  have hda := hmₐ.deriv_pos_of_mem_Ioo hs
  have hb := hm_b.pos_of_mem_Ioo hs'
  have hdb := hm_b.deriv_pos_of_mem_Ioo hs'
  positivity

/-- First derivative of `sumMob mₐ m_b` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_sumMob {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (sumMob mₐ m_b) (deriv mₐ s - deriv m_b (1 - s)) s := by
  have hb : HasDerivAt (fun y ↦ m_b (1 - y)) (-deriv m_b (1 - s)) s :=
    ((hm_b.hasDerivAt_of_mem_Ioo (one_sub_mem_Ioo hs)).comp s
      (hasDerivAt_one_sub s)).congr_deriv (by ring)
  exact ((hmₐ.hasDerivAt_of_mem_Ioo hs).fun_add hb).congr_deriv (by ring)

/-- Formula for `deriv (sumMob mₐ m_b) s` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem deriv_sumMob {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (sumMob mₐ m_b) s = deriv mₐ s - deriv m_b (1 - s) :=
  (hasDerivAt_sumMob hmₐ hm_b hs).deriv

/-- Derivative of `deriv (sumMob mₐ m_b)` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_deriv_sumMob {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (sumMob mₐ m_b)) (deriv (deriv mₐ) s + deriv (deriv m_b) (1 - s)) s := by
  have hev : deriv (sumMob mₐ m_b) =ᶠ[𝓝 s] fun y ↦ deriv mₐ y - deriv m_b (1 - y) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact deriv_sumMob hmₐ hm_b hy
  have hb : HasDerivAt (fun y ↦ deriv m_b (1 - y)) (-deriv (deriv m_b) (1 - s)) s :=
    ((hm_b.hasDerivAt_deriv_of_mem_Ioo (one_sub_mem_Ioo hs)).comp s
      (hasDerivAt_one_sub s)).congr_deriv (by ring)
  have hsub : HasDerivAt (fun y ↦ deriv mₐ y - deriv m_b (1 - y))
      (deriv (deriv mₐ) s + deriv (deriv m_b) (1 - s)) s :=
    ((hmₐ.hasDerivAt_deriv_of_mem_Ioo hs).fun_sub hb).congr_deriv (by ring)
  exact hsub.congr_of_eventuallyEq hev

/-- Formula for `deriv (deriv (sumMob mₐ m_b)) s` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem deriv_deriv_sumMob {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (sumMob mₐ m_b)) s = deriv (deriv mₐ) s + deriv (deriv m_b) (1 - s) :=
  (hasDerivAt_deriv_sumMob hmₐ hm_b hs).deriv

/-- Derivative of `fluxNumer mₐ m_b` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_fluxNumer {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fluxNumer mₐ m_b)
      (deriv (deriv mₐ) s * m_b (1 - s) - mₐ s * deriv (deriv m_b) (1 - s)) s := by
  have hs' := one_sub_mem_Ioo hs
  have ha := hmₐ.hasDerivAt_of_mem_Ioo hs
  have hda := hmₐ.hasDerivAt_deriv_of_mem_Ioo hs
  have hb : HasDerivAt (fun y ↦ m_b (1 - y)) (-deriv m_b (1 - s)) s :=
    ((hm_b.hasDerivAt_of_mem_Ioo hs').comp s (hasDerivAt_one_sub s)).congr_deriv (by ring)
  have hdb : HasDerivAt (fun y ↦ deriv m_b (1 - y)) (-deriv (deriv m_b) (1 - s)) s :=
    ((hm_b.hasDerivAt_deriv_of_mem_Ioo hs').comp s (hasDerivAt_one_sub s)).congr_deriv (by ring)
  exact ((hda.fun_mul hb).fun_add (ha.fun_mul hdb)).congr_deriv (by ring)

/-- Formula for `deriv (fluxNumer mₐ m_b) s` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem deriv_fluxNumer {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fluxNumer mₐ m_b) s =
      deriv (deriv mₐ) s * m_b (1 - s) - mₐ s * deriv (deriv m_b) (1 - s) :=
  (hasDerivAt_fluxNumer hmₐ hm_b hs).deriv

/-- First derivative of `fractionalFlow mₐ m_b` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_fractionalFlow {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fractionalFlow mₐ m_b) (fluxNumer mₐ m_b s / sumMob mₐ m_b s ^ 2) s := by
  have hden : sumMob mₐ m_b s ≠ 0 :=
    (sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)).ne'
  have hdiv := (hmₐ.hasDerivAt_of_mem_Ioo hs).fun_div (hasDerivAt_sumMob hmₐ hm_b hs) hden
  refine hdiv.congr_deriv ?_
  rw [fluxNumer_def, sumMob_def]
  ring

/-- Formula for `deriv (fractionalFlow mₐ m_b) s` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem deriv_fractionalFlow {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fractionalFlow mₐ m_b) s = fluxNumer mₐ m_b s / sumMob mₐ m_b s ^ 2 :=
  (hasDerivAt_fractionalFlow hmₐ hm_b hs).deriv

/-- Derivative of `deriv (fractionalFlow mₐ m_b)` at `s ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem hasDerivAt_deriv_fractionalFlow {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (fractionalFlow mₐ m_b))
      ((deriv (fluxNumer mₐ m_b) s * sumMob mₐ m_b s -
        2 * deriv (sumMob mₐ m_b) s * fluxNumer mₐ m_b s) / sumMob mₐ m_b s ^ 3) s := by
  have hev : deriv (fractionalFlow mₐ m_b) =ᶠ[𝓝 s]
      fun y ↦ fluxNumer mₐ m_b y / sumMob mₐ m_b y ^ 2 := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact deriv_fractionalFlow hmₐ hm_b hy
  have hM : sumMob mₐ m_b s ≠ 0 :=
    (sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)).ne'
  have hM2 : sumMob mₐ m_b s ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hh := hasDerivAt_fluxNumer hmₐ hm_b hs
  have hM' := hasDerivAt_sumMob hmₐ hm_b hs
  have hdiv := hh.fun_div (hM'.fun_pow 2) hM2
  refine (hdiv.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [deriv_fluxNumer hmₐ hm_b hs, deriv_sumMob hmₐ hm_b hs]
  field_simp
  ring

/-- Formula for `deriv (deriv (fractionalFlow mₐ m_b)) s` at `s ∈ Set.Ioo (0 : ℝ) 1` in terms
of `fluxNumer` and `sumMob`. -/
theorem deriv_deriv_fractionalFlow {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (fractionalFlow mₐ m_b)) s =
      (deriv (fluxNumer mₐ m_b) s * sumMob mₐ m_b s -
        2 * deriv (sumMob mₐ m_b) s * fluxNumer mₐ m_b s) / sumMob mₐ m_b s ^ 3 :=
  (hasDerivAt_deriv_fractionalFlow hmₐ hm_b hs).deriv

/-- Continuity of `deriv (deriv (fractionalFlow mₐ m_b))` on `Set.Ioo (0 : ℝ) 1`. -/
theorem continuousOn_deriv_deriv_fractionalFlow_Ioo {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b) :
    ContinuousOn (deriv (deriv (fractionalFlow mₐ m_b))) (Set.Ioo 0 1) := by
  have hsub : ContinuousOn (fun s : ℝ ↦ 1 - s) (Set.Ioo 0 1) :=
    continuous_const.sub continuous_id |>.continuousOn
  have hmap : MapsTo (fun s : ℝ ↦ 1 - s) (Set.Ioo 0 1) (Set.Ioo 0 1) :=
    fun s hs ↦ one_sub_mem_Ioo hs
  have hma : ContinuousOn mₐ (Set.Ioo 0 1) := hmₐ.continuousOn_Icc.mono Ioo_subset_Icc_self
  have hmb : ContinuousOn (fun s ↦ m_b (1 - s)) (Set.Ioo 0 1) :=
    (hm_b.continuousOn_Icc.mono Ioo_subset_Icc_self).comp hsub hmap
  have hdma : ContinuousOn (deriv mₐ) (Set.Ioo 0 1) := hmₐ.continuousOn_deriv_Ioo
  have hdmb : ContinuousOn (fun s ↦ deriv m_b (1 - s)) (Set.Ioo 0 1) :=
    hm_b.continuousOn_deriv_Ioo.comp hsub hmap
  have hddma : ContinuousOn (deriv (deriv mₐ)) (Set.Ioo 0 1) := hmₐ.continuousOn_deriv_deriv_Ioo
  have hddmb : ContinuousOn (fun s ↦ deriv (deriv m_b) (1 - s)) (Set.Ioo 0 1) :=
    hm_b.continuousOn_deriv_deriv_Ioo.comp hsub hmap
  have hsum : ContinuousOn (sumMob mₐ m_b) (Set.Ioo 0 1) := hma.add hmb
  have hflux : ContinuousOn (fluxNumer mₐ m_b) (Set.Ioo 0 1) :=
    (hdma.mul hmb).add (hma.mul hdmb)
  have hexpr : ContinuousOn
      (fun s ↦ ((deriv (deriv mₐ) s * m_b (1 - s) - mₐ s * deriv (deriv m_b) (1 - s)) *
        sumMob mₐ m_b s - 2 * (deriv mₐ s - deriv m_b (1 - s)) * fluxNumer mₐ m_b s) /
        sumMob mₐ m_b s ^ 3) (Set.Ioo 0 1) := by
    refine ContinuousOn.div ?_ (hsum.pow 3) fun s hs ↦
      pow_ne_zero 3 (sumMob_pos_of_mem_Icc hmₐ hm_b (Ioo_subset_Icc_self hs)).ne'
    exact (((hddma.mul hmb).sub (hma.mul hddmb)).mul hsum).sub
      (((continuousOn_const.mul (hdma.sub hdmb)).mul hflux))
  refine hexpr.congr fun s hs ↦ ?_
  rw [deriv_deriv_fractionalFlow hmₐ hm_b hs, deriv_fluxNumer hmₐ hm_b hs,
    deriv_sumMob hmₐ hm_b hs]

private lemma hasDerivWithinAt_sumMob_Icc {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (sumMob mₐ m_b)
      (derivWithin mₐ (Set.Icc 0 1) s - derivWithin m_b (Set.Icc 0 1) (1 - s))
      (Set.Icc 0 1) s := by
  have hb : HasDerivWithinAt (fun y ↦ m_b (1 - y))
      (-derivWithin m_b (Set.Icc 0 1) (1 - s)) (Set.Icc 0 1) s :=
    ((hm_b.hasDerivWithinAt_Icc (one_sub_mem_Icc hs)).comp s (hasDerivWithinAt_one_sub_Icc s)
      (fun y hy ↦ one_sub_mem_Icc hy)).congr_deriv (by ring)
  exact ((hmₐ.hasDerivWithinAt_Icc hs).fun_add hb).congr_deriv (by ring)

/-- Within-derivative of `fractionalFlow mₐ m_b` on `Set.Icc (0 : ℝ) 1` at `0` is `0`. -/
theorem hasDerivWithinAt_fractionalFlow_Icc_zero {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b) :
    HasDerivWithinAt (fractionalFlow mₐ m_b) 0 (Set.Icc 0 1) 0 := by
  have hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hden : sumMob mₐ m_b 0 ≠ 0 := (sumMob_pos_of_mem_Icc hmₐ hm_b hs0).ne'
  have hdiv := (hmₐ.hasDerivWithinAt_Icc hs0).fun_div
    (hasDerivWithinAt_sumMob_Icc hmₐ hm_b hs0) hden
  refine hdiv.congr_deriv ?_
  simp [hmₐ.zero_eq, hmₐ.derivWithin_Icc_zero]

/-- Within-derivative of `fractionalFlow mₐ m_b` on `Set.Icc (0 : ℝ) 1` at `1` is `0`. -/
theorem hasDerivWithinAt_fractionalFlow_Icc_one {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b) :
    HasDerivWithinAt (fractionalFlow mₐ m_b) 0 (Set.Icc 0 1) 1 := by
  have hs1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hden : sumMob mₐ m_b 1 ≠ 0 := (sumMob_pos_of_mem_Icc hmₐ hm_b hs1).ne'
  have hdiv := (hmₐ.hasDerivWithinAt_Icc hs1).fun_div
    (hasDerivWithinAt_sumMob_Icc hmₐ hm_b hs1) hden
  refine hdiv.congr_deriv ?_
  simp only [sumMob_def, sub_self, hm_b.zero_eq, hm_b.derivWithin_Icc_zero, add_zero, sub_zero,
    div_eq_zero_iff]
  left
  ring

/-- Value of `derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1) 0` is `0`. -/
theorem derivWithin_fractionalFlow_Icc_zero {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b) :
    derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1) 0 = 0 :=
  (hasDerivWithinAt_fractionalFlow_Icc_zero hmₐ hm_b).derivWithin
    (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.2 zero_le_one))

/-- Value of `derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1) 1` is `0`. -/
theorem derivWithin_fractionalFlow_Icc_one {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b) :
    derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1) 1 = 0 :=
  (hasDerivWithinAt_fractionalFlow_Icc_one hmₐ hm_b).derivWithin
    (uniqueDiffOn_Icc_zero_one 1 (right_mem_Icc.2 zero_le_one))

/-- Continuity of `derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1)` on `Set.Icc (0 : ℝ) 1`. -/
theorem continuousOn_derivWithin_fractionalFlow_Icc {mₐ m_b : ℝ → ℝ}
    (hmₐ : IsConvexMobility mₐ) (hm_b : IsConvexMobility m_b) :
    ContinuousOn (derivWithin (fractionalFlow mₐ m_b) (Set.Icc 0 1)) (Set.Icc 0 1) := by
  have hsub : ContDiffOn ℝ 1 (fun s : ℝ ↦ 1 - s) (Set.Icc 0 1) :=
    (contDiff_const.sub contDiff_id).contDiffOn
  have hmb : ContDiffOn ℝ 1 (fun s ↦ m_b (1 - s)) (Set.Icc 0 1) :=
    hm_b.contDiffOn_one_Icc.comp hsub (fun s hs ↦ one_sub_mem_Icc hs)
  have hsum : ContDiffOn ℝ 1 (sumMob mₐ m_b) (Set.Icc 0 1) :=
    hmₐ.contDiffOn_one_Icc.add hmb
  have hc1 : ContDiffOn ℝ 1 (fractionalFlow mₐ m_b) (Set.Icc 0 1) := by
    change ContDiffOn ℝ 1 (fun s ↦ mₐ s / sumMob mₐ m_b s) (Set.Icc 0 1)
    exact hmₐ.contDiffOn_one_Icc.div hsum fun s hs ↦
      (sumMob_pos_of_mem_Icc hmₐ hm_b hs).ne'
  exact hc1.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl

/-- Symmetry of the first derivative of `fractionalFlow m m` around `1 / 2`. -/
theorem deriv_fractionalFlow_one_sub_self {m : ℝ → ℝ} (hm : IsConvexMobility m)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (fractionalFlow m m) (1 - s) = deriv (fractionalFlow m m) s := by
  rw [deriv_fractionalFlow hm hm (one_sub_mem_Ioo hs), deriv_fractionalFlow hm hm hs,
    fluxNumer_def, fluxNumer_def, sumMob_def, sumMob_def, sub_sub_cancel]
  ring

/-- Antisymmetry of the second derivative of `fractionalFlow m m` around `1 / 2`. -/
theorem deriv_deriv_fractionalFlow_one_sub_self {m : ℝ → ℝ} (hm : IsConvexMobility m)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (deriv (fractionalFlow m m)) (1 - s) = -deriv (deriv (fractionalFlow m m)) s := by
  have hs' := one_sub_mem_Ioo hs
  rw [deriv_deriv_fractionalFlow hm hm hs', deriv_deriv_fractionalFlow hm hm hs,
    deriv_fluxNumer hm hm hs', deriv_fluxNumer hm hm hs,
    deriv_sumMob hm hm hs', deriv_sumMob hm hm hs,
    fluxNumer_def, fluxNumer_def, sumMob_def, sumMob_def, sub_sub_cancel]
  ring

/-- For equal convex mobilities `m`, the second derivative of `fractionalFlow m m` vanishes
at `1 / 2`. -/
theorem deriv_deriv_fractionalFlow_half_self {m : ℝ → ℝ} (hm : IsConvexMobility m) :
    deriv (deriv (fractionalFlow m m)) (1 / 2) = 0 := by
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hsym := deriv_deriv_fractionalFlow_one_sub_self hm hs
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsym
  linarith

/-- Third derivative of `fractionalFlow m m` at `1 / 2` in terms of the derivative of
`m'' / m ^ 3` at `1 / 2`. -/
theorem deriv_deriv_deriv_fractionalFlow_half_self {m : ℝ → ℝ} (hm : IsConvexMobility m)
    (hm'' : DifferentiableAt ℝ (deriv (deriv m)) (1 / 2)) :
    deriv (deriv (deriv (fractionalFlow m m))) (1 / 2) =
      (m (1 / 2) ^ 2 / 2) * deriv (fun s ↦ deriv (deriv m) s / m s ^ 3) (1 / 2) := by
  have hs₀ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hev_f'' : deriv (deriv (fractionalFlow m m)) =ᶠ[𝓝 (1 / 2)]
      fun y ↦ (deriv (fluxNumer m m) y * sumMob m m y -
        2 * deriv (sumMob m m) y * fluxNumer m m y) / sumMob m m y ^ 3 := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with y hy
    exact deriv_deriv_fractionalFlow hm hm hy
  have hev_h' : deriv (fluxNumer m m) =ᶠ[𝓝 (1 / 2)]
      fun y ↦ deriv (deriv m) y * m (1 - y) - m y * deriv (deriv m) (1 - y) := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with y hy
    exact deriv_fluxNumer hm hm hy
  have hm0 : HasDerivAt m (deriv m (1 / 2)) (1 / 2) := hm.hasDerivAt_of_mem_Ioo hs₀
  have hm0_sub : HasDerivAt (fun y ↦ m (1 - y)) (-deriv m (1 / 2)) (1 / 2) := by
    have h := (hm.hasDerivAt_of_mem_Ioo (one_sub_mem_Ioo hs₀)).comp (1 / 2 : ℝ)
      (hasDerivAt_one_sub (1 / 2))
    refine h.congr_deriv ?_
    rw [h12]
    ring
  have hm''_at : HasDerivAt (deriv (deriv m)) (deriv (deriv (deriv m)) (1 / 2)) (1 / 2) :=
    hm''.hasDerivAt
  have hm''_sub : HasDerivAt (fun y ↦ deriv (deriv m) (1 - y))
      (-deriv (deriv (deriv m)) (1 / 2)) (1 / 2) := by
    have h : HasDerivAt (deriv (deriv m)) (deriv (deriv (deriv m)) (1 - 1 / 2)) (1 - 1 / 2) := by
      rw [h12]
      exact hm''_at
    refine (h.comp (1 / 2 : ℝ) (hasDerivAt_one_sub (1 / 2))).congr_deriv ?_
    rw [h12]
    ring
  have hh' : HasDerivAt (deriv (fluxNumer m m))
      (2 * deriv (deriv (deriv m)) (1 / 2) * m (1 / 2) -
        2 * deriv (deriv m) (1 / 2) * deriv m (1 / 2)) (1 / 2) := by
    have hraw := (hm''_at.fun_mul hm0_sub).fun_sub (hm0.fun_mul hm''_sub)
    refine (hraw.congr_of_eventuallyEq hev_h').congr_deriv ?_
    rw [h12]
    ring
  have hM : HasDerivAt (sumMob m m) 0 (1 / 2) := by
    refine (hasDerivAt_sumMob hm hm hs₀).congr_deriv ?_
    rw [h12]
    ring
  have hM' : HasDerivAt (deriv (sumMob m m)) (2 * deriv (deriv m) (1 / 2)) (1 / 2) := by
    refine (hasDerivAt_deriv_sumMob hm hm hs₀).congr_deriv ?_
    rw [h12]
    ring
  have hh : HasDerivAt (fluxNumer m m) 0 (1 / 2) := by
    refine (hasDerivAt_fluxNumer hm hm hs₀).congr_deriv ?_
    rw [h12]
    ring
  have hMpos : 0 < sumMob m m (1 / 2) :=
    sumMob_pos_of_mem_Icc hm hm (Ioo_subset_Icc_self hs₀)
  have hM3 : sumMob m m (1 / 2) ^ 3 ≠ 0 := pow_ne_zero 3 hMpos.ne'
  have hterm1 : HasDerivAt (fun y ↦ deriv (fluxNumer m m) y * sumMob m m y)
      ((2 * deriv (deriv (deriv m)) (1 / 2) * m (1 / 2) -
        2 * deriv (deriv m) (1 / 2) * deriv m (1 / 2)) * sumMob m m (1 / 2) +
        deriv (fluxNumer m m) (1 / 2) * 0) (1 / 2) := hh'.fun_mul hM
  have hterm2 : HasDerivAt (fun y ↦ 2 * deriv (sumMob m m) y * fluxNumer m m y)
      ((2 * (2 * deriv (deriv m) (1 / 2))) * fluxNumer m m (1 / 2) +
        (2 * deriv (sumMob m m) (1 / 2)) * 0) (1 / 2) :=
    (((hasDerivAt_const (1 / 2 : ℝ) (2 : ℝ)).fun_mul hM').congr_deriv (by ring)).fun_mul hh
  have hnum := hterm1.fun_sub hterm2
  have hpow : HasDerivAt (fun y ↦ sumMob m m y ^ 3) (3 * sumMob m m (1 / 2) ^ 2 * 0) (1 / 2) :=
    (hM.fun_pow 3).congr_deriv (by ring)
  have hquot := (hnum.fun_div hpow hM3).congr_of_eventuallyEq hev_f''
  have hm_pos : m (1 / 2) ≠ 0 := (hm.pos_of_mem_Ioo hs₀).ne'
  have hrhs : HasDerivAt (fun s ↦ deriv (deriv m) s / m s ^ 3)
      ((deriv (deriv (deriv m)) (1 / 2) * m (1 / 2) ^ 3 -
        deriv (deriv m) (1 / 2) * (3 * m (1 / 2) ^ 2 * deriv m (1 / 2))) /
        (m (1 / 2) ^ 3) ^ 2) (1 / 2) :=
    hm''_at.fun_div ((hm0.fun_pow 3).congr_deriv (by ring)) (pow_ne_zero 3 hm_pos)
  rw [hquot.deriv, hrhs.deriv]
  rw [sumMob_def, fluxNumer_def, h12]
  field_simp
  ring

end DerivativeFormulas

end

end Papers.arxiv_2303_16803

end
