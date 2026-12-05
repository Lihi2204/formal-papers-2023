module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Abkar, "Polyanalytic Besov spaces and
   approximation by dilatations", arXiv:2303.08688, https://arxiv.org/abs/2303.08688. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Definitions for Polyanalytic Besov Spaces and Approximation by Dilatations

This module defines the domains, Wirtinger differential operators, $q$-analytic functions,
polyanalytic polynomials, dilatations, weight conditions, and weighted polyanalytic Bergman,
Dirichlet, and Besov spaces on the unit disk $\mathbb{D}$ and the upper half-plane $\mathbb{C}^+$
introduced in Ali Abkar, *Polyanalytic Besov spaces and approximation by dilatations*
(`arXiv:2303.08688`, Section 1 and Section 3), together with the quasi-triangle estimate
`norm_sub_rpow_le` used across the $0 < p < \infty$ approximation proofs.
-/

public section

namespace Papers.arxiv_2303_08688

open MeasureTheory Complex

/-! ### Domains and polar angle -/

/-- The open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$. -/
noncomputable def unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

theorem unitDisk_def : unitDisk = Metric.ball (0 : ℂ) 1 := by rfl

@[simp]
theorem mem_unitDisk_iff {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  simp [unitDisk]

theorem isOpen_unitDisk : IsOpen unitDisk := Metric.isOpen_ball

theorem measurableSet_unitDisk : MeasurableSet unitDisk := isOpen_unitDisk.measurableSet

/-- The open upper half-plane $\mathbb{C}^+ = \{z \in \mathbb{C} : \mathrm{Im}(z) > 0\}$. -/
def upperHalfPlane : Set ℂ := UpperHalfPlane.upperHalfPlaneSet

theorem upperHalfPlane_def : upperHalfPlane = UpperHalfPlane.upperHalfPlaneSet := by rfl

@[simp]
theorem mem_upperHalfPlane_iff {z : ℂ} : z ∈ upperHalfPlane ↔ 0 < z.im := Iff.rfl

theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane :=
  UpperHalfPlane.isOpen_upperHalfPlaneSet

theorem measurableSet_upperHalfPlane : MeasurableSet upperHalfPlane :=
  isOpen_upperHalfPlane.measurableSet

/-- Polar angle in $[0, 2\pi)$ obtained by shifting `Complex.arg` from $(-\pi, \pi]$ to
$[0, 2\pi)$. -/
noncomputable def angle2Pi (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

theorem angle2Pi_def (z : ℂ) :
    angle2Pi z = if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi := by
  rfl

theorem angle2Pi_nonneg (z : ℂ) : 0 ≤ angle2Pi z := by
  rw [angle2Pi_def]
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

theorem angle2Pi_lt_two_pi (z : ℂ) : angle2Pi z < 2 * Real.pi := by
  rw [angle2Pi_def]
  split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · push Not at h
    linarith

@[simp]
theorem angle2Pi_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) :
    angle2Pi z = Complex.arg z := by
  rw [angle2Pi_def]
  have harg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (mem_upperHalfPlane_iff.mp hz).le
  split_ifs
  rfl

theorem angle2Pi_real_mul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    angle2Pi ((r : ℂ) * z) = angle2Pi z := by
  simp [angle2Pi_def, Complex.arg_real_mul z hr]

theorem angle2Pi_div_real {r : ℝ} (hr : 0 < r) (z : ℂ) :
    angle2Pi (z / (r : ℂ)) = angle2Pi z := by
  have h : z / (r : ℂ) = ((r⁻¹ : ℝ) : ℂ) * z := by
    rw [div_eq_inv_mul, Complex.ofReal_inv]
  rw [h, angle2Pi_real_mul (inv_pos.mpr hr)]

/-! ### Wirtinger derivatives, $q$-analytic functions, and dilatations -/

/-- The holomorphic Wirtinger derivative
$\partial_z f(z) = \frac{1}{2}(\partial_x f(z) - i \partial_y f(z))$. -/
noncomputable def delZ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.wirtingerDeriv f z 1

theorem delZ_def (f : ℂ → ℂ) (z : ℂ) : delZ f z = TauCeti.wirtingerDeriv f z 1 := by rfl

/-- The antiholomorphic Wirtinger derivative
$\partial_{\bar{z}} f(z) = \frac{1}{2}(\partial_x f(z) + i \partial_y f(z))$. -/
noncomputable def delBar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  TauCeti.conjWirtingerDeriv f z 1

theorem delBar_def (f : ℂ → ℂ) (z : ℂ) : delBar f z = TauCeti.conjWirtingerDeriv f z 1 := by rfl

/-- Iterated antiholomorphic Wirtinger derivative $(\partial_{\bar{z}})^n f$. -/
noncomputable def iteratedDelBar : ℕ → (ℂ → ℂ) → (ℂ → ℂ)
  | 0, f => f
  | n + 1, f => delBar (iteratedDelBar n f)

@[simp]
theorem iteratedDelBar_zero (f : ℂ → ℂ) : iteratedDelBar 0 f = f := by rfl

@[simp]
theorem iteratedDelBar_succ (n : ℕ) (f : ℂ → ℂ) :
    iteratedDelBar (n + 1) f = delBar (iteratedDelBar n f) := by rfl

/-- A function $f : \Omega \to \mathbb{C}$ is $q$-analytic (polyanalytic of degree $q$) on
$\Omega$ if $f \in C^q(\Omega)$ and $(\partial_{\bar{z}})^q f = 0$ on $\Omega$. -/
def IsPolyanalyticOn (q : ℕ) (f : ℂ → ℂ) (Ω : Set ℂ) : Prop :=
  ContDiffOn ℝ q f Ω ∧ ∀ z ∈ Ω, iteratedDelBar q f z = 0

theorem isPolyanalyticOn_iff {q : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsPolyanalyticOn q f Ω ↔ ContDiffOn ℝ q f Ω ∧ ∀ z ∈ Ω, iteratedDelBar q f z = 0 :=
  Iff.rfl

/-- A $q$-analytic polynomial $p(z) = \sum_{j=0}^{q-1} \bar{z}^j P_j(z)$ with complex polynomials
$P_j \in \mathbb{C}[X]$. -/
def IsPolyanalyticPoly (q : ℕ) (P : ℂ → ℂ) : Prop :=
  ∃ h : Fin q → Polynomial ℂ, ∀ z : ℂ, P z = ∑ k : Fin q, (starRingEnd ℂ z) ^ k.val * (h k).eval z

theorem isPolyanalyticPoly_iff {q : ℕ} {P : ℂ → ℂ} :
    IsPolyanalyticPoly q P ↔
      ∃ h : Fin q → Polynomial ℂ,
        ∀ z : ℂ, P z = ∑ k : Fin q, (starRingEnd ℂ z) ^ k.val * (h k).eval z :=
  Iff.rfl

/-- The radial dilatation $f_r(z) = f(r z)$. -/
def dilatation (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f ((r : ℂ) * z)

@[simp]
theorem dilatation_apply (r : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    dilatation r f z = f ((r : ℂ) * z) := by rfl

theorem dilatation_zero (r : ℝ) (f : ℂ → ℂ) :
    dilatation r f 0 = f 0 := by
  simp [dilatation]

/-! ### Weight conditions -/

/-- Condition (2) on the unit disk $\mathbb{D}$: there exist $C > 0$, $k \in \mathbb{N}$, and
$r_0 \in (0, 1)$ such that $r^k w(z / r) \le C w(z)$ for all $r_0 \le r < 1$ and $|z| < r$. -/
def SatisfiesDiskWeightCond (w : ℂ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
    ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ z : ℂ, ‖z‖ < r → r ^ k * w (z / (r : ℂ)) ≤ C * w z

theorem satisfiesDiskWeightCond_iff {w : ℂ → ℝ} :
    SatisfiesDiskWeightCond w ↔
      ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
        ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ z : ℂ, ‖z‖ < r → r ^ k * w (z / (r : ℂ)) ≤ C * w z :=
  Iff.rfl

/-- Condition (2) on the upper half-plane $\mathbb{C}^+$: there exist $C > 0$, $k \in \mathbb{N}$,
and $r_0 \in (0, 1)$ such that $r^k w(z / r) \le C w(z)$ for all $r_0 \le r < 1$ and
$z \in \mathbb{C}^+$. -/
def SatisfiesUHPWeightCond (w : ℂ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
    ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ z ∈ upperHalfPlane, r ^ k * w (z / (r : ℂ)) ≤ C * w z

theorem satisfiesUHPWeightCond_iff {w : ℂ → ℝ} :
    SatisfiesUHPWeightCond w ↔
      ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
        ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ z ∈ upperHalfPlane, r ^ k * w (z / (r : ℂ)) ≤ C * w z :=
  Iff.rfl

/-- Radial Condition (2) on $(0, 1)$: there exist $C > 0$, $k \in \mathbb{N}$, and
$r_0 \in (0, 1)$ such that $r^k \omega(s / r) \le C \omega(s)$ for $r_0 \le r < 1$ and
$0 < s < r$. -/
def SatisfiesRadialDiskCond (ω : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
    ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ s : ℝ, 0 < s → s < r → r ^ k * ω (s / r) ≤ C * ω s

theorem satisfiesRadialDiskCond_iff {ω : ℝ → ℝ} :
    SatisfiesRadialDiskCond ω ↔
      ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
        ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ s : ℝ, 0 < s → s < r → r ^ k * ω (s / r) ≤ C * ω s :=
  Iff.rfl

/-- Radial Condition (2) on $(0, \infty)$: there exist $C > 0$, $k \in \mathbb{N}$, and
$r_0 \in (0, 1)$ such that $r^k \omega(s / r) \le C \omega(s)$ for $r_0 \le r < 1$ and
$s > 0$. -/
def SatisfiesRadialUHPCond (ω : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
    ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ s : ℝ, 0 < s → r ^ k * ω (s / r) ≤ C * ω s

theorem satisfiesRadialUHPCond_iff {ω : ℝ → ℝ} :
    SatisfiesRadialUHPCond ω ↔
      ∃ (C : ℝ) (k : ℕ) (r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧ r₀ < 1 ∧
        ∀ r : ℝ, r₀ ≤ r → r < 1 → ∀ s : ℝ, 0 < s → r ^ k * ω (s / r) ≤ C * ω s :=
  Iff.rfl

/-! ### Weighted polyanalytic spaces on the unit disk $\mathbb{D}$ -/

/-- Membership in the weighted polyanalytic Bergman space $\mathcal{A}^p_{q,w}(\mathbb{D})$. -/
def MemPolyBergmanDisk (p : ℝ) (q : ℕ) (w : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  IsPolyanalyticOn q f unitDisk ∧
    IntegrableOn (fun z => ‖f z‖ ^ p * w z) unitDisk volume

theorem memPolyBergmanDisk_iff {p : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ} :
    MemPolyBergmanDisk p q w f ↔
      IsPolyanalyticOn q f unitDisk ∧
        IntegrableOn (fun z => ‖f z‖ ^ p * w z) unitDisk volume :=
  Iff.rfl

/-- The $L^p$ (quasi-)norm on the weighted polyanalytic Bergman space
$\mathcal{A}^p_{q,w}(\mathbb{D})$. -/
noncomputable def polyBergmanDiskNorm (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) : ℝ :=
  (∫ z in unitDisk, ‖f z‖ ^ p * w z) ^ (1 / p)

theorem polyBergmanDiskNorm_def (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    polyBergmanDiskNorm p w f = (∫ z in unitDisk, ‖f z‖ ^ p * w z) ^ (1 / p) := by rfl

/-- Membership in the weighted polyanalytic Dirichlet space $\mathcal{D}^p_{q,w}$ on
$\mathbb{D}$. -/
def MemPolyDirichletDisk (p : ℝ) (q : ℕ) (w : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  IsPolyanalyticOn q f unitDisk ∧
    IntegrableOn (fun z => (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) unitDisk volume

theorem memPolyDirichletDisk_iff {p : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ} :
    MemPolyDirichletDisk p q w f ↔
      IsPolyanalyticOn q f unitDisk ∧
        IntegrableOn (fun z => (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) unitDisk volume :=
  Iff.rfl

/-- The (quasi-)norm on the weighted polyanalytic Dirichlet space $\mathcal{D}^p_{q,w}$ on
$\mathbb{D}$. -/
noncomputable def polyDirichletDiskNorm (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) : ℝ :=
  (‖f 0‖ ^ p + ∫ z in unitDisk, (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) ^ (1 / p)

theorem polyDirichletDiskNorm_def (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    polyDirichletDiskNorm p w f =
      (‖f 0‖ ^ p + ∫ z in unitDisk, (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) ^ (1 / p) := by
  rfl

/-- The Hilbert inner product on $\mathcal{D}^2_{q,w}$ (`main.tex:176-178`). -/
noncomputable def polyDirichletDiskInner (w : ℂ → ℝ) (f g : ℂ → ℂ) : ℂ :=
  f 0 * starRingEnd ℂ (g 0) +
    ∫ z in unitDisk,
      (delZ f z * starRingEnd ℂ (delZ g z) + delBar f z * starRingEnd ℂ (delBar g z)) * (w z : ℂ)

theorem polyDirichletDiskInner_def (w : ℂ → ℝ) (f g : ℂ → ℂ) :
    polyDirichletDiskInner w f g =
      f 0 * starRingEnd ℂ (g 0) +
        ∫ z in unitDisk,
          (delZ f z * starRingEnd ℂ (delZ g z) + delBar f z * starRingEnd ℂ (delBar g z)) *
            (w z : ℂ) := by
  rfl

/-- Membership in the weighted polyanalytic Besov space $\mathcal{B}^p_{q,w}$ on $\mathbb{D}$. -/
def MemPolyBesovDisk (p : ℝ) (q : ℕ) (w : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  IsPolyanalyticOn q f unitDisk ∧
    IntegrableOn
      (fun z => (1 - ‖z‖ ^ 2) ^ (p - 2) * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z)
      unitDisk volume

theorem memPolyBesovDisk_iff {p : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ} :
    MemPolyBesovDisk p q w f ↔
      IsPolyanalyticOn q f unitDisk ∧
        IntegrableOn
          (fun z => (1 - ‖z‖ ^ 2) ^ (p - 2) * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z)
          unitDisk volume :=
  Iff.rfl

/-- The (quasi-)norm on the weighted polyanalytic Besov space $\mathcal{B}^p_{q,w}$ on
$\mathbb{D}$. -/
noncomputable def polyBesovDiskNorm (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) : ℝ :=
  (‖f 0‖ ^ p +
    ∫ z in unitDisk,
      (1 - ‖z‖ ^ 2) ^ (p - 2) * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) ^ (1 / p)

theorem polyBesovDiskNorm_def (p : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    polyBesovDiskNorm p w f =
      (‖f 0‖ ^ p +
        ∫ z in unitDisk,
          (1 - ‖z‖ ^ 2) ^ (p - 2) * (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z) ^ (1 / p) := by
  rfl

/-- When $p = 2$, the weighted polyanalytic Besov space on $\mathbb{D}$ reduces to the weighted
polyanalytic Dirichlet space. -/
theorem memPolyBesovDisk_two_iff (q : ℕ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    MemPolyBesovDisk 2 q w f ↔ MemPolyDirichletDisk 2 q w f := by
  simp [MemPolyBesovDisk, MemPolyDirichletDisk]

theorem polyBesovDiskNorm_two (w : ℂ → ℝ) (f : ℂ → ℂ) :
    polyBesovDiskNorm 2 w f = polyDirichletDiskNorm 2 w f := by
  simp [polyBesovDiskNorm, polyDirichletDiskNorm]

/-! ### Weighted polyanalytic spaces on the upper half-plane $\mathbb{C}^+$ -/

/-- The upper half-plane weight factor $\mathrm{Im}(z)^\alpha e^{-\beta |z|^2}$. -/
noncomputable def uhpFactor (α β : ℝ) (z : ℂ) : ℝ :=
  z.im ^ α * Real.exp (-β * ‖z‖ ^ 2)

theorem uhpFactor_def (α β : ℝ) (z : ℂ) :
    uhpFactor α β z = z.im ^ α * Real.exp (-β * ‖z‖ ^ 2) := by rfl

theorem uhpFactor_nonneg {α β : ℝ} {z : ℂ} (hz : z ∈ upperHalfPlane) :
    0 ≤ uhpFactor α β z := by
  rw [uhpFactor_def]
  exact mul_nonneg (Real.rpow_nonneg (mem_upperHalfPlane_iff.mp hz).le α) (Real.exp_nonneg _)

/-- Membership in the weighted polyanalytic Bergman space $\mathcal{A}^p_{q,w}(\mathbb{C}^+)$. -/
def MemPolyBergmanUHP (p α β : ℝ) (q : ℕ) (w : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  IsPolyanalyticOn q f upperHalfPlane ∧
    IntegrableOn (fun z => ‖f z‖ ^ p * w z * uhpFactor α β z) upperHalfPlane volume

theorem memPolyBergmanUHP_iff {p α β : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ} :
    MemPolyBergmanUHP p α β q w f ↔
      IsPolyanalyticOn q f upperHalfPlane ∧
        IntegrableOn (fun z => ‖f z‖ ^ p * w z * uhpFactor α β z) upperHalfPlane volume :=
  Iff.rfl

/-- The (quasi-)norm on the weighted polyanalytic Bergman space
$\mathcal{A}^p_{q,w}(\mathbb{C}^+)$. -/
noncomputable def polyBergmanUHPNorm (p α β : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) : ℝ :=
  (∫ z in upperHalfPlane, ‖f z‖ ^ p * w z * uhpFactor α β z) ^ (1 / p)

theorem polyBergmanUHPNorm_def (p α β : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    polyBergmanUHPNorm p α β w f =
      (∫ z in upperHalfPlane, ‖f z‖ ^ p * w z * uhpFactor α β z) ^ (1 / p) := by rfl

/-- Membership in the weighted polyanalytic Dirichlet space
$\mathcal{D}^p_{q,w}(\mathbb{C}^+)$. -/
def MemPolyDirichletUHP (p α β : ℝ) (q : ℕ) (w : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  IsPolyanalyticOn q f upperHalfPlane ∧
    IntegrableOn
      (fun z => (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z * uhpFactor α β z)
      upperHalfPlane volume

theorem memPolyDirichletUHP_iff {p α β : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ} :
    MemPolyDirichletUHP p α β q w f ↔
      IsPolyanalyticOn q f upperHalfPlane ∧
        IntegrableOn
          (fun z => (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z * uhpFactor α β z)
          upperHalfPlane volume :=
  Iff.rfl

/-- The (quasi-)norm on the weighted polyanalytic Dirichlet space
$\mathcal{D}^p_{q,w}(\mathbb{C}^+)$. -/
noncomputable def polyDirichletUHPNorm (p α β : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) : ℝ :=
  (‖f Complex.I‖ ^ p +
    ∫ z in upperHalfPlane,
      (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z * uhpFactor α β z) ^ (1 / p)

theorem polyDirichletUHPNorm_def (p α β : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    polyDirichletUHPNorm p α β w f =
      (‖f Complex.I‖ ^ p +
        ∫ z in upperHalfPlane,
          (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z * uhpFactor α β z) ^ (1 / p) := by
  rfl

/-- Membership in the weighted polyanalytic Besov space $\mathcal{B}^p_{q,w}(\mathbb{C}^+)$. -/
def MemPolyBesovUHP (p α β : ℝ) (q : ℕ) (w : ℂ → ℝ) (f : ℂ → ℂ) : Prop :=
  IsPolyanalyticOn q f upperHalfPlane ∧
    IntegrableOn
      (fun z => (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z * uhpFactor (α + p - 2) β z)
      upperHalfPlane volume

theorem memPolyBesovUHP_iff {p α β : ℝ} {q : ℕ} {w : ℂ → ℝ} {f : ℂ → ℂ} :
    MemPolyBesovUHP p α β q w f ↔
      IsPolyanalyticOn q f upperHalfPlane ∧
        IntegrableOn
          (fun z => (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z * uhpFactor (α + p - 2) β z)
          upperHalfPlane volume :=
  Iff.rfl

/-- The (quasi-)norm on the weighted polyanalytic Besov space
$\mathcal{B}^p_{q,w}(\mathbb{C}^+)$. -/
noncomputable def polyBesovUHPNorm (p α β : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) : ℝ :=
  (‖f Complex.I‖ ^ p +
    ∫ z in upperHalfPlane,
      (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z * uhpFactor (α + p - 2) β z) ^ (1 / p)

theorem polyBesovUHPNorm_def (p α β : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    polyBesovUHPNorm p α β w f =
      (‖f Complex.I‖ ^ p +
        ∫ z in upperHalfPlane,
          (‖delZ f z‖ ^ p + ‖delBar f z‖ ^ p) * w z * uhpFactor (α + p - 2) β z) ^ (1 / p) := by
  rfl

/-- When $p = 2$, the weighted polyanalytic Besov space on $\mathbb{C}^+$ reduces to the
weighted polyanalytic Dirichlet space (`main.tex:284, 289`). -/
theorem memPolyBesovUHP_two_iff (α β : ℝ) (q : ℕ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    MemPolyBesovUHP 2 α β q w f ↔ MemPolyDirichletUHP 2 α β q w f := by
  simp [MemPolyBesovUHP, MemPolyDirichletUHP]

theorem polyBesovUHPNorm_two (α β : ℝ) (w : ℂ → ℝ) (f : ℂ → ℂ) :
    polyBesovUHPNorm 2 α β w f = polyDirichletUHPNorm 2 α β w f := by
  simp [polyBesovUHPNorm, polyDirichletUHPNorm]

/-! ### Elementary $L^p$ quasi-triangle inequality ($0 < p < \infty$) -/

/-- For all $0 < p$ and $a, b \ge 0$, $(a + b)^p \le 2^p (a^p + b^p)$. -/
theorem add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  have h2 : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) h1 hp.le
  rw [Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))] at h2
  have h3 : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left hba]
      linarith [Real.rpow_nonneg hb p]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) p))

/-- For all $0 < p$ and $x, y \in \mathbb{C}$, $\|x + y\|^p \le 2^p (\|x\|^p + \|y\|^p)$. -/
theorem norm_add_rpow_le {p : ℝ} (hp : 0 < p) (x y : ℂ) :
    ‖x + y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le x y) hp.le).trans
    (add_rpow_le_two_rpow_mul hp (norm_nonneg x) (norm_nonneg y))

/-- For all $0 < p$ and $x, y \in \mathbb{C}$, $\|x - y\|^p \le 2^p (\|x\|^p + \|y\|^p)$. -/
theorem norm_sub_rpow_le {p : ℝ} (hp : 0 < p) (x y : ℂ) :
    ‖x - y‖ ^ p ≤ 2 ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_rpow_le hp x (-y)

end Papers.arxiv_2303_08688
