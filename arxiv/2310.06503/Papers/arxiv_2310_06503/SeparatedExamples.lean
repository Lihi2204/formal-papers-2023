module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Polychrou, "Functional separation
   solutions of the Sinh-Gordon type equations", arXiv:2310.06503 (v4),
   https://arxiv.org/abs/2310.06503, DOI: https://doi.org/10.4153/S0008439525100799. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06503.FirstSeparatedFamily
public import Papers.arxiv_2310_06503.SecondSeparatedFamily

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Explicit Examples for the Separated Variable Families

Explicit hyperbolic and elliptic sine-Gordon and sinh-Gordon solutions for the first and second
separated variable families (Section 4, Examples 1 and 2) of G. Polychrou,
*Functional separation solutions of the Sinh-Gordon type equations* (`arXiv:2310.06503v4`,
`Functionally_separation.tex`, lines 633–689 and 776–811), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Example 1** (multiplicative separated family, lines 638–689):
  * `Papers.arxiv_2310_06503.example1HypSinSol`,
    `Papers.arxiv_2310_06503.contDiff_example1HypSinSol`,
    `Papers.arxiv_2310_06503.isGenSinhGordonSol_example1HypSinSol`,
    `Papers.arxiv_2310_06503.example1HypSinSol_pde`: global smooth hyperbolic sine-Gordon
    solution `2 arctan(sinh(√5 x) / (√5 cosh y))` (`δ = 1, κ = i`, Figure 1).
  * `Papers.arxiv_2310_06503.example1EllipticSinhDomain`,
    `Papers.arxiv_2310_06503.example1EllipticSinhSol`,
    `Papers.arxiv_2310_06503.isOpen_and_nonempty_example1EllipticSinhDomain`,
    `Papers.arxiv_2310_06503.isGenSinhGordonSol_example1EllipticSinhSol`: local smooth elliptic
    sinh-Gordon solution `2 artanh(sinh(√3 x) / (√3 cosh y))` (`δ = i, κ = 1`, Figure 2).
  * `Papers.arxiv_2310_06503.example1HypSinhDomain`,
    `Papers.arxiv_2310_06503.example1HypSinhSol`,
    `Papers.arxiv_2310_06503.isOpen_and_nonempty_example1HypSinhDomain`,
    `Papers.arxiv_2310_06503.isGenSinhGordonSol_example1HypSinhSol`: local smooth hyperbolic
    sinh-Gordon solution `2 artanh(sinh(√3 x) / (√3 cos y))` (`δ = 1, κ = 1`).
  * `Papers.arxiv_2310_06503.example1EllipticSinDomain`,
    `Papers.arxiv_2310_06503.example1EllipticSinSol`,
    `Papers.arxiv_2310_06503.isOpen_and_nonempty_example1EllipticSinDomain`,
    `Papers.arxiv_2310_06503.isGenSinhGordonSol_example1EllipticSinSol`: local smooth elliptic
    sine-Gordon solution `2 arctan(sinh(√5 x) / (√5 cos y))` (`δ = i, κ = i`).
* **Example 2** (additive-tangent separated family, lines 777–811):
  * `Papers.arxiv_2310_06503.example2_parametric_odes`: unified verification of the constant-slope
    parameters `A'(x) = 1`, `B'(y) = √(4 + δ^2)`, separated ODEs, and algebraic constraint
    `16 a^2 + κ^2 (c₃ - c₂) = 4 a c₁` for all `δ, κ ∈ {1, i}`.
  * `Papers.arxiv_2310_06503.example2Domain`,
    `Papers.arxiv_2310_06503.example2Sol`,
    `Papers.arxiv_2310_06503.isOpen_and_nonempty_example2Domain`,
    `Papers.arxiv_2310_06503.example2_general_sol`: unified smooth solution
    `sinh(κ w(x, y)) = tan(κ (x + √(4 + δ^2) y))` with `a = -δ^2 κ^2` for all four
    combinations `(δ, κ) ∈ {1, i}²`.
  * `Papers.arxiv_2310_06503.example2HypSinhDomain`,
    `Papers.arxiv_2310_06503.example2HypSinhSol`,
    `Papers.arxiv_2310_06503.isOpen_and_nonempty_example2HypSinhDomain`,
    `Papers.arxiv_2310_06503.isGenSinhGordonSol_example2HypSinhSol`,
    `Papers.arxiv_2310_06503.example2HypSinhSol_pde`: local smooth hyperbolic sinh-Gordon
    solution `arsinh(tan(x + √5 y))` (`δ = 1, κ = 1, a = -1`, Figure 3).
  * `Papers.arxiv_2310_06503.example2HypSinSol`,
    `Papers.arxiv_2310_06503.contDiff_example2HypSinSol`,
    `Papers.arxiv_2310_06503.isGenSinhGordonSol_example2HypSinSol`,
    `Papers.arxiv_2310_06503.example2HypSinSol_pde`: global smooth hyperbolic sine-Gordon
    solution `arcsin(tanh(x + √5 y))` (`δ = 1, κ = i, a = 1`, Figure 4).
  * `Papers.arxiv_2310_06503.example2_literal_slope_counterexample`: refutation of the literal
    display `B'(y) = √(4 + κ^2 δ^2)` at line 780 (`δ = 1, κ = i, a = 1, c₁ = -2, c₂ = 1, c₃ = 25`),
    showing that `B_lit(y) = √3 y` violates both the separated `B`-ODE (`0 ≠ 4`) and the hyperbolic
    sine-Gordon PDE.

## Source correspondence

* `Functionally_separation.tex` (`arXiv:2310.06503v4`):
  * Lines 633–689 (Section 4, Example 1, Figures 1–2): `example1HypSinSol`,
    `example1EllipticSinhSol`, `example1HypSinhSol`, `example1EllipticSinSol`.
  * Lines 776–811 (Section 4, Example 2, Figures 3–4): `example2_parametric_odes`,
    `example2_general_sol`, `example2HypSinhSol`, `example2HypSinSol`,
    `example2_literal_slope_counterexample`.

## Formalization notes

* In Example 2 (`Functionally_separation.tex`, line 780), the printed formula writes
  `B'(y) = √(4 + κ^2 δ^2)`, whereas the immediately following solution display (line 785) and the
  hyperbolic sine-Gordon specialization (lines 800–805, Figure 4) use the consistent slope
  `B'(y) = √(4 + δ^2)` (`example2_parametric_odes`, `example2HypSinSol`).
  `example2_literal_slope_counterexample` proves that at `(δ, κ) = (1, i)` the literal slope `√3`
  fails both the separated `B`-ODE and the hyperbolic sine-Gordon PDE.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Local Calculus Helpers (Internal) -/

private lemma ideriv2_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma ideriv2_of_hd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f₁ : ℝ → E} {f₂ : E} {x₀ : ℝ}
    (h₁ : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f₁ x) x) (h₂ : HasDerivAt f₁ f₂ x₀) :
    iteratedDeriv 2 f x₀ = f₂ := by
  rw [ideriv2_eq]; exact (h₂.congr_of_eventuallyEq (h₁.mono fun _ hx ↦ hx.deriv)).deriv

private lemma abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 := by
  have h1 := Real.one_sub_tanh_sq t; have hpos : (0 : ℝ) < 1 / Real.cosh t ^ 2 := by positivity
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma tanh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  simpa [Real.tanh_zero] using Real.tanh_strictMono ht

private lemma sinh_div_odes {k : ℝ} (hk0 : k ≠ 0) :
    let F : ℝ → ℝ := fun x ↦ Real.sinh (k * x) / k
    ContDiffOn ℝ 2 F Set.univ ∧
    (∀ x, deriv F x ^ 2 = k ^ 2 * F x ^ 2 + 1) ∧
    (∀ x, iteratedDeriv 2 F x = k ^ 2 * F x) := by
  intro F
  have hd1 : ∀ x, HasDerivAt F (Real.cosh (k * x)) x := fun x ↦ by
    have h := ((Real.hasDerivAt_sinh (k * x)).comp x
      (by simpa using (hasDerivAt_id' x).const_mul k)).div_const k
    simpa [F, Function.comp_def, mul_div_cancel_right₀ _ hk0] using h
  refine ⟨((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const k).contDiffOn,
    fun x ↦ by
      rw [(hd1 x).deriv]; dsimp only [F]
      have hc : Real.cosh (k * x) ^ 2 = 1 + Real.sinh (k * x) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (k * x)]
      rw [hc, div_pow]; field_simp [hk0]; ring,
    fun x ↦ ideriv2_of_hd (Filter.Eventually.of_forall hd1) (by
      have h := (Real.hasDerivAt_cosh (k * x)).comp x
        (by simpa using (hasDerivAt_id' x).const_mul k)
      have heq : Real.sinh (k * x) * k = k ^ 2 * F x := by dsimp only [F]; field_simp [hk0]
      simpa [Function.comp_def, heq] using h)⟩

private lemma inv_cosh_odes :
    let G : ℝ → ℝ := fun y ↦ (Real.cosh y)⁻¹
    ContDiffOn ℝ 2 G Set.univ ∧
    (∀ y, deriv G y ^ 2 = -G y ^ 4 + G y ^ 2) ∧
    (∀ y, iteratedDeriv 2 G y = -2 * G y ^ 3 + G y) := by
  intro G
  refine ⟨(Real.contDiff_cosh.inv fun y ↦ (Real.cosh_pos y).ne').contDiffOn,
    fun y ↦ by
      rw [(Real.hasDerivAt_inv_cosh y).deriv, Real.tanh_eq_sinh_div_cosh]
      dsimp only [G]; have hc0 : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
      field_simp [hc0]; linear_combination -Real.cosh_sq_sub_sinh_sq y,
    fun y ↦ ideriv2_of_hd (Filter.Eventually.of_forall Real.hasDerivAt_inv_cosh) (by
      have hnt : HasDerivAt (fun z ↦ -Real.tanh z) (-(1 / Real.cosh y ^ 2)) y := by
        simpa using (Real.hasDerivAt_tanh y).const_mul (-1 : ℝ)
      convert hnt.mul (Real.hasDerivAt_inv_cosh y) using 1
      dsimp only [G]; rw [Real.tanh_eq_sinh_div_cosh]
      have hc0 : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
      field_simp [hc0]; linear_combination Real.cosh_sq_sub_sinh_sq y)⟩

private lemma inv_cos_odes :
    let J : Set ℝ := {y : ℝ | Real.cos y ≠ 0}
    let G : ℝ → ℝ := fun y ↦ 1 / Real.cos y
    IsOpen J ∧ ContDiffOn ℝ 2 G J ∧
    (∀ y ∈ J, deriv G y ^ 2 = G y ^ 4 - G y ^ 2) ∧
    (∀ y ∈ J, iteratedDeriv 2 G y = 2 * G y ^ 3 - G y) := by
  intro J G
  have hJ : IsOpen J := isOpen_ne_fun Real.continuous_cos continuous_const
  have hG_d1 : ∀ y ∈ J, HasDerivAt G (Real.sin y / Real.cos y ^ 2) y := fun y hy ↦ by
    convert (hasDerivAt_const y (1 : ℝ)).div (Real.hasDerivAt_cos y) hy using 1; ring
  refine ⟨hJ, contDiffOn_const.div Real.contDiff_cos.contDiffOn fun _ hy ↦ hy,
    fun y hy ↦ by
      rw [(hG_d1 y hy).deriv]; dsimp only [G]
      have hcy : Real.cos y ≠ 0 := hy
      field_simp [hcy]; linear_combination Real.sin_sq_add_cos_sq y,
    fun y hy ↦ ideriv2_of_hd (Filter.eventually_of_mem (hJ.mem_nhds hy) fun z hz ↦ hG_d1 z hz) (by
      have hsq : HasDerivAt (fun z ↦ Real.cos z ^ 2) (-2 * Real.cos y * Real.sin y) y := by
        convert (Real.hasDerivAt_cos y).pow 2 using 1; ring
      convert (Real.hasDerivAt_sin y).div hsq (pow_ne_zero 2 hy) using 1
      dsimp only [G]; have hcy : Real.cos y ≠ 0 := hy
      field_simp [hcy]; linear_combination -2 * Real.sin_sq_add_cos_sq y)⟩

/-! ### 2. Smooth Solutions of the First Separated Family -/

/-- Global smooth solution `w(x, y) = 2 arctan(sinh(√5 x) / (√5 cosh y))` of the hyperbolic
sine-Gordon equation (`δ = 1, κ = i, a = 1`). -/
noncomputable def example1HypSinSol (p : ℝ × ℝ) : ℝ :=
  2 * Real.arctan (Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cosh p.2))

/-- Definitional unfolding of `example1HypSinSol`. -/
theorem example1HypSinSol_def : example1HypSinSol = fun p : ℝ × ℝ ↦
    2 * Real.arctan (Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cosh p.2)) := by rfl

@[simp, grind =]
theorem example1HypSinSol_apply (p : ℝ × ℝ) : example1HypSinSol p =
    2 * Real.arctan (Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cosh p.2)) := by rfl

/-- `example1HypSinSol` is `C^∞` smooth on the entire plane `ℝ × ℝ`. -/
theorem contDiff_example1HypSinSol : ContDiff ℝ ∞ example1HypSinSol :=
  contDiff_const.mul (Real.contDiff_arctan.comp
    ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_fst)).div
      (contDiff_const.mul (Real.contDiff_cosh.comp contDiff_snd))
      fun p ↦ mul_ne_zero (by positivity) (Real.cosh_pos p.2).ne'))

/-- `example1HypSinSol` solves the hyperbolic sine-Gordon equation
`IsGenSinhGordonSol Set.univ 1 Complex.I 1 example1HypSinSol`. -/
theorem isGenSinhGordonSol_example1HypSinSol :
    IsGenSinhGordonSol Set.univ 1 Complex.I 1 example1HypSinSol := by
  set k := Real.sqrt 5
  have hk0 : k ≠ 0 := by positivity
  have hk2 : k ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨hF2, hF1, hF''⟩ := sinh_div_odes hk0
  obtain ⟨hG2, hG1, hG''⟩ := inv_cosh_odes
  set F : ℝ → ℝ := fun x ↦ Real.sinh (k * x) / k
  set G : ℝ → ℝ := fun y ↦ (Real.cosh y)⁻¹
  have hsol := (first_family_arctan_sol isOpen_univ isOpen_univ isOpen_univ
    (fun _ _ ↦ ⟨trivial, trivial⟩) isUnitImag_one (rfl : Complex.I = Complex.I)
    (a := 1) (A := 0) (B := 5) (C := 1) hF2 hG2
    (fun x _ ↦ by rw [hF1 x, hk2]; ring)
    (fun x _ ↦ by rw [hF'' x, hk2]; ring)
    (fun y _ ↦ by rw [hG1 y, unitImagSign_I, unitImagSign_one]; ring)
    (fun y _ ↦ by rw [hG'' y, unitImagSign_I, unitImagSign_one]; ring)).2
  exact (show example1HypSinSol = fun p : ℝ × ℝ ↦ 2 * Real.arctan (F p.1 * G p.2) by
    ext p; dsimp only [example1HypSinSol, F, G, k]; ring_nf) ▸ hsol

/-- Explicit hyperbolic sine-Gordon PDE identity `w_xx - w_yy = 2 sin(2 w)` satisfied everywhere
on `ℝ × ℝ` by `example1HypSinSol`. -/
theorem example1HypSinSol_pde (p : ℝ × ℝ) :
    iteratedPartialFst 2 example1HypSinSol p - iteratedPartialSnd 2 example1HypSinSol p =
      2 * Real.sin (2 * example1HypSinSol p) := by
  have h := ((isGenSinhGordonSol_one_I_iff Set.univ 1 example1HypSinSol).mp
    isGenSinhGordonSol_example1HypSinSol).2 p (mem_univ p)
  linarith

/-- Open planar domain `{p | |sinh(√3 x) / (√3 cosh y)| < 1}` for the `(δ, κ) = (i, 1)`
elliptic sinh-Gordon specialization of the first separated family. -/
def example1EllipticSinhDomain : Set (ℝ × ℝ) :=
  {p | |Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cosh p.2)| < 1}

/-- Definitional unfolding of `example1EllipticSinhDomain`. -/
theorem example1EllipticSinhDomain_def : example1EllipticSinhDomain =
    {p | |Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cosh p.2)| < 1} := by rfl

@[simp, grind =]
theorem mem_example1EllipticSinhDomain_iff (p : ℝ × ℝ) : p ∈ example1EllipticSinhDomain ↔
    |Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cosh p.2)| < 1 := by rfl

/-- Local smooth solution `w(x, y) = 2 artanh(sinh(√3 x) / (√3 cosh y))` of the elliptic
sinh-Gordon equation (`δ = i, κ = 1, a = 1`) on `example1EllipticSinhDomain`. -/
noncomputable def example1EllipticSinhSol (p : ℝ × ℝ) : ℝ :=
  2 * Real.artanh (Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cosh p.2))

/-- Definitional unfolding of `example1EllipticSinhSol`. -/
theorem example1EllipticSinhSol_def : example1EllipticSinhSol = fun p : ℝ × ℝ ↦
    2 * Real.artanh (Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cosh p.2)) := by rfl

@[simp, grind =]
theorem example1EllipticSinhSol_apply (p : ℝ × ℝ) : example1EllipticSinhSol p =
    2 * Real.artanh (Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cosh p.2)) := by rfl

/-- `example1EllipticSinhDomain` is open and nonempty (containing the origin `(0, 0)`). -/
theorem isOpen_and_nonempty_example1EllipticSinhDomain :
    IsOpen example1EllipticSinhDomain ∧ example1EllipticSinhDomain.Nonempty := by
  refine ⟨?_, ⟨(0, 0), by simp⟩⟩
  have hcont : Continuous
      (fun p : ℝ × ℝ ↦ |Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cosh p.2)|) :=
    ((Real.continuous_sinh.comp (continuous_const.mul continuous_fst)).div
      (continuous_const.mul (Real.continuous_cosh.comp continuous_snd))
      fun p ↦ mul_ne_zero (by positivity) (Real.cosh_pos p.2).ne').abs
  exact isOpen_lt hcont continuous_const

/-- `example1EllipticSinhSol` solves the elliptic sinh-Gordon equation
`IsGenSinhGordonSol example1EllipticSinhDomain Complex.I 1 1 example1EllipticSinhSol`. -/
theorem isGenSinhGordonSol_example1EllipticSinhSol :
    IsGenSinhGordonSol example1EllipticSinhDomain Complex.I 1 1 example1EllipticSinhSol := by
  set k := Real.sqrt 3
  have hk0 : k ≠ 0 := by positivity
  have hk2 : k ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hF2, hF1, hF''⟩ := sinh_div_odes hk0
  obtain ⟨hG2, hG1, hG''⟩ := inv_cosh_odes
  set F : ℝ → ℝ := fun x ↦ Real.sinh (k * x) / k
  set G : ℝ → ℝ := fun y ↦ (Real.cosh y)⁻¹
  have hsol := (first_family_artanh_sol isOpen_univ isOpen_univ
    isOpen_and_nonempty_example1EllipticSinhDomain.1 (fun _ _ ↦ ⟨trivial, trivial⟩)
    isUnitImag_I (rfl : (1 : ℂ) = 1) (a := 1) (A := 0) (B := 3) (C := 1) hF2 hG2
    (fun x _ ↦ by rw [hF1 x, hk2]; ring)
    (fun x _ ↦ by rw [hF'' x, hk2]; ring)
    (fun y _ ↦ by rw [hG1 y, unitImagSign_one, unitImagSign_I]; ring)
    (fun y _ ↦ by rw [hG'' y, unitImagSign_one, unitImagSign_I]; ring)
    (fun p hp ↦ by
      rw [show F p.1 * G p.2 = Real.sinh (k * p.1) / (k * Real.cosh p.2) by
        dsimp only [F, G]; ring]
      exact hp)).2
  exact (show example1EllipticSinhSol = fun p : ℝ × ℝ ↦ 2 * Real.artanh (F p.1 * G p.2) by
    ext p; dsimp only [example1EllipticSinhSol, F, G, k]; ring_nf) ▸ hsol

/-- Open planar domain `{p | |sinh(√3 x) / (√3 cos y)| < 1 ∧ cos y ≠ 0}` for the `(δ, κ) = (1, 1)`
hyperbolic sinh-Gordon specialization of the first separated family. -/
def example1HypSinhDomain : Set (ℝ × ℝ) :=
  {p | |Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cos p.2)| < 1 ∧ Real.cos p.2 ≠ 0}

/-- Definitional unfolding of `example1HypSinhDomain`. -/
theorem example1HypSinhDomain_def : example1HypSinhDomain =
    {p | |Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cos p.2)| < 1 ∧
      Real.cos p.2 ≠ 0} := by rfl

@[simp, grind =]
theorem mem_example1HypSinhDomain_iff (p : ℝ × ℝ) : p ∈ example1HypSinhDomain ↔
    |Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cos p.2)| < 1 ∧
      Real.cos p.2 ≠ 0 := by rfl

/-- Local smooth solution `w(x, y) = 2 artanh(sinh(√3 x) / (√3 cos y))` of the hyperbolic
sinh-Gordon equation (`δ = 1, κ = 1, a = 1`) on `example1HypSinhDomain`. -/
noncomputable def example1HypSinhSol (p : ℝ × ℝ) : ℝ :=
  2 * Real.artanh (Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cos p.2))

/-- Definitional unfolding of `example1HypSinhSol`. -/
theorem example1HypSinhSol_def : example1HypSinhSol = fun p : ℝ × ℝ ↦
    2 * Real.artanh (Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cos p.2)) := by rfl

@[simp, grind =]
theorem example1HypSinhSol_apply (p : ℝ × ℝ) : example1HypSinhSol p =
    2 * Real.artanh (Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cos p.2)) := by rfl

/-- `example1HypSinhDomain` is open and nonempty (containing the origin `(0, 0)`). -/
theorem isOpen_and_nonempty_example1HypSinhDomain :
    IsOpen example1HypSinhDomain ∧ example1HypSinhDomain.Nonempty := by
  refine ⟨?_, ⟨(0, 0), by simp⟩⟩
  have hopen_cos : IsOpen {p : ℝ × ℝ | Real.cos p.2 ≠ 0} :=
    isOpen_ne_fun (Real.continuous_cos.comp continuous_snd) continuous_const
  rw [show example1HypSinhDomain = {p : ℝ × ℝ | Real.cos p.2 ≠ 0} ∩
      {p : ℝ × ℝ | |Real.sinh (Real.sqrt 3 * p.1) / (Real.sqrt 3 * Real.cos p.2)| < 1} by
    ext p; simp [and_comm]]
  exact (ContinuousOn.abs (ContinuousOn.div
    (Real.continuous_sinh.comp (continuous_const.mul continuous_fst)).continuousOn
    (continuous_const.mul (Real.continuous_cos.comp continuous_snd)).continuousOn
    fun p hp ↦ mul_ne_zero (by positivity) hp)).isOpen_inter_preimage hopen_cos
    (isOpen_Iio (a := (1 : ℝ)))

/-- `example1HypSinhSol` solves the hyperbolic sinh-Gordon equation
`IsGenSinhGordonSol example1HypSinhDomain 1 1 1 example1HypSinhSol`. -/
theorem isGenSinhGordonSol_example1HypSinhSol :
    IsGenSinhGordonSol example1HypSinhDomain 1 1 1 example1HypSinhSol := by
  set k := Real.sqrt 3
  have hk0 : k ≠ 0 := by positivity
  have hk2 : k ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hF2, hF1, hF''⟩ := sinh_div_odes hk0
  obtain ⟨hJ, hG2, hG1, hG''⟩ := inv_cos_odes
  set F : ℝ → ℝ := fun x ↦ Real.sinh (k * x) / k
  set G : ℝ → ℝ := fun y ↦ 1 / Real.cos y
  have hsol := (first_family_artanh_sol isOpen_univ hJ isOpen_and_nonempty_example1HypSinhDomain.1
    (fun _ hp ↦ ⟨trivial, hp.2⟩) isUnitImag_one (rfl : (1 : ℂ) = 1)
    (a := 1) (A := 0) (B := 3) (C := 1) hF2 hG2
    (fun x _ ↦ by rw [hF1 x, hk2]; ring)
    (fun x _ ↦ by rw [hF'' x, hk2]; ring)
    (fun y hy ↦ by rw [hG1 y hy, unitImagSign_one]; ring)
    (fun y hy ↦ by rw [hG'' y hy, unitImagSign_one]; ring)
    (fun p hp ↦ by
      rw [show F p.1 * G p.2 = Real.sinh (k * p.1) / (k * Real.cos p.2) by
        dsimp only [F, G]; ring]
      exact hp.1)).2
  exact (show example1HypSinhSol = fun p : ℝ × ℝ ↦ 2 * Real.artanh (F p.1 * G p.2) by
    ext p; dsimp only [example1HypSinhSol, F, G, k]; ring_nf) ▸ hsol

/-- Open planar domain `{p | cos y ≠ 0}` for the `(δ, κ) = (i, i)` elliptic sine-Gordon
specialization of the first separated family. -/
def example1EllipticSinDomain : Set (ℝ × ℝ) :=
  {p | Real.cos p.2 ≠ 0}

/-- Definitional unfolding of `example1EllipticSinDomain`. -/
theorem example1EllipticSinDomain_def :
    example1EllipticSinDomain = {p | Real.cos p.2 ≠ 0} := by rfl

@[simp, grind =]
theorem mem_example1EllipticSinDomain_iff (p : ℝ × ℝ) :
    p ∈ example1EllipticSinDomain ↔ Real.cos p.2 ≠ 0 := by rfl

/-- Local smooth solution `w(x, y) = 2 arctan(sinh(√5 x) / (√5 cos y))` of the elliptic
sine-Gordon equation (`δ = i, κ = i, a = 1`) on `example1EllipticSinDomain`. -/
noncomputable def example1EllipticSinSol (p : ℝ × ℝ) : ℝ :=
  2 * Real.arctan (Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cos p.2))

/-- Definitional unfolding of `example1EllipticSinSol`. -/
theorem example1EllipticSinSol_def : example1EllipticSinSol = fun p : ℝ × ℝ ↦
    2 * Real.arctan (Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cos p.2)) := by rfl

@[simp, grind =]
theorem example1EllipticSinSol_apply (p : ℝ × ℝ) : example1EllipticSinSol p =
    2 * Real.arctan (Real.sinh (Real.sqrt 5 * p.1) / (Real.sqrt 5 * Real.cos p.2)) := by rfl

/-- `example1EllipticSinDomain` is open and nonempty (containing the origin `(0, 0)`). -/
theorem isOpen_and_nonempty_example1EllipticSinDomain :
    IsOpen example1EllipticSinDomain ∧ example1EllipticSinDomain.Nonempty :=
  ⟨isOpen_ne_fun (Real.continuous_cos.comp continuous_snd) continuous_const, ⟨(0, 0), by simp⟩⟩

/-- `example1EllipticSinSol` solves the elliptic sine-Gordon equation
`IsGenSinhGordonSol example1EllipticSinDomain Complex.I Complex.I 1 example1EllipticSinSol`. -/
theorem isGenSinhGordonSol_example1EllipticSinSol :
    IsGenSinhGordonSol example1EllipticSinDomain Complex.I Complex.I 1 example1EllipticSinSol := by
  set k := Real.sqrt 5
  have hk0 : k ≠ 0 := by positivity
  have hk2 : k ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  obtain ⟨hF2, hF1, hF''⟩ := sinh_div_odes hk0
  obtain ⟨hJ, hG2, hG1, hG''⟩ := inv_cos_odes
  set F : ℝ → ℝ := fun x ↦ Real.sinh (k * x) / k
  set G : ℝ → ℝ := fun y ↦ 1 / Real.cos y
  have hsol := (first_family_arctan_sol isOpen_univ hJ
    isOpen_and_nonempty_example1EllipticSinDomain.1 (fun _ hp ↦ ⟨trivial, hp⟩)
    isUnitImag_I (rfl : Complex.I = Complex.I)
    (a := 1) (A := 0) (B := 5) (C := 1) hF2 hG2
    (fun x _ ↦ by rw [hF1 x, hk2]; ring)
    (fun x _ ↦ by rw [hF'' x, hk2]; ring)
    (fun y hy ↦ by rw [hG1 y hy, unitImagSign_I]; ring)
    (fun y hy ↦ by rw [hG'' y hy, unitImagSign_I]; ring)).2
  exact (show example1EllipticSinSol = fun p : ℝ × ℝ ↦ 2 * Real.arctan (F p.1 * G p.2) by
    ext p; dsimp only [example1EllipticSinSol, F, G, k]; ring_nf) ▸ hsol

/-! ### 3. Smooth Solutions and Literal-Slope Counterexample of the Second Separated Family -/

/-- Unified constant-slope ODE verification for the second separated family: for arbitrary
`δ, κ ∈ {1, i}`, setting `a = -δ^2 κ^2`, `c₁ = 2 κ^2`, `c₂ = -κ^2`, `c₃ = -8 κ^2 δ^2 - 17 κ^2`,
`A(x) = x`, and `B(y) = √(4 + δ^2) y` satisfies `0 < 4 + δ^2`, `A'(x)^2 = 1`,
`B'(y)^2 = 4 + δ^2`, both separated second-order ODEs, and the algebraic constraint
`16 a^2 + κ^2 (c₃ - c₂) = 4 a c₁`. -/
theorem example2_parametric_odes {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ : IsUnitImag κ) :
    let a : ℝ := -(unitImagSign δ * unitImagSign κ)
    let c₁ : ℝ := 2 * unitImagSign κ
    let c₂ : ℝ := -unitImagSign κ
    let c₃ : ℝ := -8 * unitImagSign κ * unitImagSign δ - 17 * unitImagSign κ
    let A : ℝ → ℝ := fun x ↦ x
    let B : ℝ → ℝ := fun y ↦ Real.sqrt (4 + unitImagSign δ) * y
    0 < 4 + unitImagSign δ ∧
    (∀ x : ℝ, deriv A x ^ 2 = 1) ∧
    (∀ y : ℝ, deriv B y ^ 2 = 4 + unitImagSign δ) ∧
    (∀ x : ℝ, iteratedDeriv 2 A x ^ 2 =
      -unitImagSign κ * deriv A x ^ 4 + c₁ * deriv A x ^ 2 + c₂) ∧
    (∀ y : ℝ, iteratedDeriv 2 B y ^ 2 =
      -unitImagSign κ * deriv B y ^ 4 +
        unitImagSign δ * (c₁ - 8 * a) * deriv B y ^ 2 + c₃) ∧
    16 * a ^ 2 + unitImagSign κ * (c₃ - c₂) = 4 * a * c₁ := by
  intro a c₁ c₂ c₃ A B
  have hpos : 0 < 4 + unitImagSign δ := by
    rcases hδ.unitImagSign_eq with h | h <;> rw [h] <;> norm_num
  have hA1 : ∀ x : ℝ, HasDerivAt A 1 x := fun x ↦ hasDerivAt_id' x
  have hB1 : ∀ y : ℝ, HasDerivAt B (Real.sqrt (4 + unitImagSign δ)) y := fun y ↦ by
    simpa [B] using (hasDerivAt_id' y).const_mul (Real.sqrt (4 + unitImagSign δ))
  have hA2 : ∀ x : ℝ, iteratedDeriv 2 A x = 0 := fun x ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hA1) (hasDerivAt_const x 1)
  have hB2 : ∀ y : ℝ, iteratedDeriv 2 B y = 0 := fun y ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hB1)
      (hasDerivAt_const y (Real.sqrt (4 + unitImagSign δ)))
  have hsq : Real.sqrt (4 + unitImagSign δ) ^ 2 = 4 + unitImagSign δ := Real.sq_sqrt hpos.le
  have hpow4 : Real.sqrt (4 + unitImagSign δ) ^ 4 = (4 + unitImagSign δ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  refine ⟨hpos, fun x ↦ by rw [(hA1 x).deriv]; norm_num,
    fun y ↦ by rw [(hB1 y).deriv, hsq],
    fun x ↦ by rw [(hA1 x).deriv, hA2 x]; dsimp only [c₁, c₂]; ring,
    fun y ↦ ?_, ?_⟩
  · rw [(hB1 y).deriv, hB2 y, hpow4, hsq]
    dsimp only [a, c₁, c₃]
    rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> rcases hκ.unitImagSign_eq with hκ1 | hκ1 <;>
      rw [hδ1, hκ1] <;> ring
  · dsimp only [a, c₁, c₂, c₃]
    rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> rcases hκ.unitImagSign_eq with hκ1 | hκ1 <;>
      rw [hδ1, hκ1] <;> ring

/-- Open planar domain `{p | cos(κ (x + √(4 + δ^2) y)) ≠ 0}` for the unified solution of the
second separated family across all parameter choices `δ, κ ∈ {1, i}`. -/
def example2Domain (δ κ : ℂ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    Complex.cos (κ * Complex.ofReal (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2)) ≠ 0}

/-- Definitional unfolding of `example2Domain`. -/
theorem example2Domain_def (δ κ : ℂ) : example2Domain δ κ =
    {p : ℝ × ℝ |
      Complex.cos (κ * Complex.ofReal (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2)) ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_example2Domain_iff (δ κ : ℂ) (p : ℝ × ℝ) : p ∈ example2Domain δ κ ↔
    Complex.cos (κ * Complex.ofReal (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2)) ≠ 0 := by
  rfl

/-- `example2Domain δ κ` is open and nonempty (containing the origin `(0, 0)`). -/
theorem isOpen_and_nonempty_example2Domain {δ κ : ℂ} (hδ : IsUnitImag δ) :
    IsOpen (example2Domain δ κ) ∧ (example2Domain δ κ).Nonempty := by
  refine ⟨?_, ⟨(0, 0), ?_⟩⟩
  · exact isOpen_ne_fun
      (Complex.continuous_cos.comp
        (continuous_const.mul
          (Complex.continuous_ofReal.comp
            (continuous_fst.add (continuous_const.mul continuous_snd)))))
      continuous_const
  · rcases hδ.unitImagSign_eq with h | h <;> rw [mem_example2Domain_iff, h] <;> simp

/-- Unified local smooth solution `w(x, y)` of the generalized sinh-Gordon equation
`sinh(κ w(x, y)) = tan(κ (x + √(4 + δ^2) y))` (`a = -δ^2 κ^2`) for `(δ, κ) ∈ {1, i}²`, given by
`arsinh(tan(x + √(4 + δ^2) y))` when `κ = 1` and `arcsin(tanh(x + √(4 + δ^2) y))` when `κ = i`. -/
noncomputable def example2Sol (δ κ : ℂ) (p : ℝ × ℝ) : ℝ :=
  if κ = 1 then Real.arsinh (Real.tan (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2))
  else Real.arcsin (Real.tanh (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2))

/-- Definitional unfolding of `example2Sol`. -/
theorem example2Sol_def (δ κ : ℂ) : example2Sol δ κ = fun p : ℝ × ℝ ↦
    if κ = 1 then Real.arsinh (Real.tan (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2))
    else Real.arcsin (Real.tanh (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2)) := by
  rfl

@[simp, grind =]
theorem example2Sol_apply (δ κ : ℂ) (p : ℝ × ℝ) : example2Sol δ κ p =
    if κ = 1 then Real.arsinh (Real.tan (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2))
    else Real.arcsin (Real.tanh (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2)) := by
  rfl

/-- **Unified Example 2 solution** covering all four parameter pairs `(δ, κ) ∈ {1, i}²`:
with `a = -δ^2 κ^2`, `example2Sol δ κ` satisfies `sinh(κ w(x, y)) = tan(κ (x + √(4 + δ^2) y))`
and solves `IsGenSinhGordonSol (example2Domain δ κ) δ κ a (example2Sol δ κ)`. -/
theorem example2_general_sol {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ : IsUnitImag κ) :
    let a : ℝ := -(unitImagSign δ * unitImagSign κ)
    (∀ p ∈ example2Domain δ κ,
      Complex.sinh (κ * (example2Sol δ κ p : ℂ)) =
        Complex.tan (κ * Complex.ofReal (p.1 + Real.sqrt (4 + unitImagSign δ) * p.2))) ∧
    IsGenSinhGordonSol (example2Domain δ κ) δ κ a (example2Sol δ κ) := by
  intro a
  set s := Real.sqrt (4 + unitImagSign δ)
  have hpos : 0 < 4 + unitImagSign δ := by
    rcases hδ.unitImagSign_eq with h | h <;> rw [h] <;> norm_num
  have hs2 : s ^ 2 = 4 + unitImagSign δ := Real.sq_sqrt hpos.le
  set A : ℝ → ℝ := fun x ↦ x
  set B : ℝ → ℝ := fun y ↦ s * y
  have hA1 : ∀ x : ℝ, HasDerivAt A 1 x := fun x ↦ hasDerivAt_id' x
  have hB1 : ∀ y : ℝ, HasDerivAt B s y := fun y ↦ by
    simpa [B] using (hasDerivAt_id' y).const_mul s
  have hA2 : ∀ x : ℝ, iteratedDeriv 2 A x = 0 := fun x ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hA1) (hasDerivAt_const x 1)
  have hB2 : ∀ y : ℝ, iteratedDeriv 2 B y = 0 := fun y ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hB1) (hasDerivAt_const y s)
  have hA_cd : ContDiffOn ℝ 2 A Set.univ := contDiff_id.contDiffOn
  have hB_cd : ContDiffOn ℝ 2 B Set.univ := (contDiff_const.mul contDiff_id).contDiffOn
  have hδ2 : unitImagSign δ ^ 2 = 1 := hδ.unitImagSign_sq
  rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
  · have hw_eq : example2Sol δ 1 = fun p ↦ Real.arsinh (Real.tan (A p.1 + B p.2)) := by
      ext p; simp [example2Sol, A, B, s]
    have hcos : ∀ p ∈ example2Domain δ 1, Real.cos (A p.1 + B p.2) ≠ 0 := fun p hp ↦ by
      rw [mem_example2Domain_iff, one_mul, ← Complex.ofReal_cos] at hp
      exact Complex.ofReal_ne_zero.mp hp
    have hsol := second_family_arsinh_tan_sol isOpen_univ isOpen_univ (Ω := example2Domain δ 1)
      (isOpen_and_nonempty_example2Domain (κ := 1) hδ).1 (fun _ _ ↦ ⟨trivial, trivial⟩)
      (δ := δ) (rfl : (1 : ℂ) = 1) (a := a) (A := A) (B := B) hA_cd hB_cd hcos
      (fun p _ ↦ by
        rw [(hA1 p.1).deriv, (hB1 p.2).deriv, hA2 p.1, hB2 p.2, hs2]
        have hzero : 4 * a - (1 : ℝ) ^ 2 + unitImagSign δ * (4 + unitImagSign δ) = 0 := by
          dsimp only [a]; rw [unitImagSign_one]; linear_combination hδ2
        rw [hzero, mul_zero]; ring)
    rw [hw_eq]
    exact hsol
  · have hI1 : Complex.I ≠ (1 : ℂ) := fun h ↦ by simpa using congrArg Complex.im h
    have hw_eq : example2Sol δ Complex.I =
        fun p ↦ Real.arcsin (Real.tanh (A p.1 + B p.2)) := by
      ext p; simp [example2Sol, hI1, A, B, s]
    have hsol := second_family_arcsin_tanh_sol isOpen_univ isOpen_univ
      (Ω := example2Domain δ Complex.I)
      (isOpen_and_nonempty_example2Domain (κ := Complex.I) hδ).1 (fun _ _ ↦ ⟨trivial, trivial⟩)
      (δ := δ) (rfl : Complex.I = Complex.I) (a := a) (A := A) (B := B) hA_cd hB_cd
      (fun p _ ↦ by
        rw [(hA1 p.1).deriv, (hB1 p.2).deriv, hA2 p.1, hB2 p.2, hs2]
        have hzero : 4 * a + (1 : ℝ) ^ 2 - unitImagSign δ * (4 + unitImagSign δ) = 0 := by
          dsimp only [a]; rw [unitImagSign_I]; linear_combination -hδ2
        rw [hzero, mul_zero]; ring)
    rw [hw_eq]
    exact hsol

/-- Open planar domain `{p | cos(x + √5 y) ≠ 0}` for the `(δ, κ) = (1, 1)` hyperbolic
sinh-Gordon specialization of the second separated family. -/
def example2HypSinhDomain : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | Real.cos (p.1 + Real.sqrt 5 * p.2) ≠ 0}

/-- Definitional unfolding of `example2HypSinhDomain`. -/
theorem example2HypSinhDomain_def :
    example2HypSinhDomain = {p : ℝ × ℝ | Real.cos (p.1 + Real.sqrt 5 * p.2) ≠ 0} := by rfl

@[simp, grind =]
theorem mem_example2HypSinhDomain_iff (p : ℝ × ℝ) :
    p ∈ example2HypSinhDomain ↔ Real.cos (p.1 + Real.sqrt 5 * p.2) ≠ 0 := by rfl

/-- `example2HypSinhDomain` is open and nonempty (containing the origin `(0, 0)`). -/
theorem isOpen_and_nonempty_example2HypSinhDomain :
    IsOpen example2HypSinhDomain ∧ example2HypSinhDomain.Nonempty :=
  ⟨isOpen_ne_fun
    (Real.continuous_cos.comp (continuous_fst.add (continuous_const.mul continuous_snd)))
    continuous_const, ⟨(0, 0), by simp⟩⟩

/-- Local smooth solution `w(x, y) = arsinh(tan(x + √5 y))` of the hyperbolic sinh-Gordon
equation (`δ = 1, κ = 1, a = -1`) on `example2HypSinhDomain`. -/
noncomputable def example2HypSinhSol (p : ℝ × ℝ) : ℝ :=
  Real.arsinh (Real.tan (p.1 + Real.sqrt 5 * p.2))

/-- Definitional unfolding of `example2HypSinhSol`. -/
theorem example2HypSinhSol_def : example2HypSinhSol = fun p : ℝ × ℝ ↦
    Real.arsinh (Real.tan (p.1 + Real.sqrt 5 * p.2)) := by rfl

@[simp, grind =]
theorem example2HypSinhSol_apply (p : ℝ × ℝ) :
    example2HypSinhSol p = Real.arsinh (Real.tan (p.1 + Real.sqrt 5 * p.2)) := by rfl

/-- `example2HypSinhSol` solves the hyperbolic sinh-Gordon equation
`IsGenSinhGordonSol example2HypSinhDomain 1 1 (-1) example2HypSinhSol`. -/
theorem isGenSinhGordonSol_example2HypSinhSol :
    IsGenSinhGordonSol example2HypSinhDomain 1 1 (-1) example2HypSinhSol := by
  set A : ℝ → ℝ := fun x ↦ x
  set B : ℝ → ℝ := fun y ↦ Real.sqrt 5 * y
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hA1 : ∀ x : ℝ, HasDerivAt A 1 x := fun x ↦ hasDerivAt_id' x
  have hB1 : ∀ y : ℝ, HasDerivAt B (Real.sqrt 5) y := fun y ↦ by
    simpa [B] using (hasDerivAt_id' y).const_mul (Real.sqrt 5)
  have hA2 : ∀ x : ℝ, iteratedDeriv 2 A x = 0 := fun x ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hA1) (hasDerivAt_const x 1)
  have hB2 : ∀ y : ℝ, iteratedDeriv 2 B y = 0 := fun y ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hB1) (hasDerivAt_const y (Real.sqrt 5))
  have hsol := second_family_arsinh_tan_sol isOpen_univ isOpen_univ
    isOpen_and_nonempty_example2HypSinhDomain.1 (fun _ _ ↦ ⟨trivial, trivial⟩)
    (δ := 1) (rfl : (1 : ℂ) = 1) (a := -1) (A := A) (B := B)
    contDiff_id.contDiffOn (contDiff_const.mul contDiff_id).contDiffOn
    (fun _ hp ↦ hp)
    (fun p _ ↦ by
      rw [unitImagSign_one, (hA1 p.1).deriv, (hB1 p.2).deriv, hA2 p.1, hB2 p.2, h5]
      ring)
  exact hsol.2

/-- Explicit hyperbolic sinh-Gordon PDE identity `w_xx - w_yy = -2 sinh(2 w)` satisfied on
`example2HypSinhDomain` by `example2HypSinhSol`. -/
theorem example2HypSinhSol_pde (p : ℝ × ℝ) (hp : p ∈ example2HypSinhDomain) :
    iteratedPartialFst 2 example2HypSinhSol p - iteratedPartialSnd 2 example2HypSinhSol p =
      -2 * Real.sinh (2 * example2HypSinhSol p) := by
  have h := ((isGenSinhGordonSol_one_one_iff example2HypSinhDomain (-1) example2HypSinhSol).mp
    isGenSinhGordonSol_example2HypSinhSol).2 p hp
  linarith

/-- Global smooth solution `w(x, y) = arcsin(tanh(x + √5 y))` of the hyperbolic sine-Gordon
equation (`δ = 1, κ = i, a = 1`). -/
noncomputable def example2HypSinSol (p : ℝ × ℝ) : ℝ :=
  Real.arcsin (Real.tanh (p.1 + Real.sqrt 5 * p.2))

/-- Definitional unfolding of `example2HypSinSol`. -/
theorem example2HypSinSol_def : example2HypSinSol = fun p : ℝ × ℝ ↦
    Real.arcsin (Real.tanh (p.1 + Real.sqrt 5 * p.2)) := by rfl

@[simp, grind =]
theorem example2HypSinSol_apply (p : ℝ × ℝ) :
    example2HypSinSol p = Real.arcsin (Real.tanh (p.1 + Real.sqrt 5 * p.2)) := by rfl

/-- `example2HypSinSol` is `C^∞` smooth on the entire plane `ℝ × ℝ`. -/
theorem contDiff_example2HypSinSol : ContDiff ℝ ∞ example2HypSinSol :=
  contDiff_iff_contDiffAt.mpr fun p ↦ by
    have hbd := abs_lt.mp (abs_tanh_lt_one (p.1 + Real.sqrt 5 * p.2))
    have hth : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.tanh (q.1 + Real.sqrt 5 * q.2)) p :=
      (Real.contDiff_tanh (n := (∞ : ℕ∞ω))).contDiffAt.comp p
        (contDiffAt_fst.add (contDiffAt_const.mul contDiffAt_snd))
    exact (Real.contDiffAt_arcsin (n := (∞ : ℕ∞ω)) hbd.1.ne' hbd.2.ne).comp p hth

/-- `example2HypSinSol` solves the hyperbolic sine-Gordon equation
`IsGenSinhGordonSol Set.univ 1 Complex.I 1 example2HypSinSol`. -/
theorem isGenSinhGordonSol_example2HypSinSol :
    IsGenSinhGordonSol Set.univ 1 Complex.I 1 example2HypSinSol := by
  set A : ℝ → ℝ := fun x ↦ x
  set B : ℝ → ℝ := fun y ↦ Real.sqrt 5 * y
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hA1 : ∀ x : ℝ, HasDerivAt A 1 x := fun x ↦ hasDerivAt_id' x
  have hB1 : ∀ y : ℝ, HasDerivAt B (Real.sqrt 5) y := fun y ↦ by
    simpa [B] using (hasDerivAt_id' y).const_mul (Real.sqrt 5)
  have hA2 : ∀ x : ℝ, iteratedDeriv 2 A x = 0 := fun x ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hA1) (hasDerivAt_const x 1)
  have hB2 : ∀ y : ℝ, iteratedDeriv 2 B y = 0 := fun y ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hB1) (hasDerivAt_const y (Real.sqrt 5))
  have hsol := second_family_arcsin_tanh_sol isOpen_univ isOpen_univ isOpen_univ
    (fun _ _ ↦ ⟨trivial, trivial⟩) (δ := 1) (rfl : Complex.I = Complex.I)
    (a := 1) (A := A) (B := B)
    contDiff_id.contDiffOn (contDiff_const.mul contDiff_id).contDiffOn
    (fun p _ ↦ by
      rw [unitImagSign_one, (hA1 p.1).deriv, (hB1 p.2).deriv, hA2 p.1, hB2 p.2, h5]
      ring)
  exact hsol.2

/-- Explicit hyperbolic sine-Gordon PDE identity `w_xx - w_yy = 2 sin(2 w)` satisfied everywhere
on `ℝ × ℝ` by `example2HypSinSol`. -/
theorem example2HypSinSol_pde (p : ℝ × ℝ) :
    iteratedPartialFst 2 example2HypSinSol p - iteratedPartialSnd 2 example2HypSinSol p =
      2 * Real.sin (2 * example2HypSinSol p) := by
  have h := ((isGenSinhGordonSol_one_I_iff Set.univ 1 example2HypSinSol).mp
    isGenSinhGordonSol_example2HypSinSol).2 p (mem_univ p)
  linarith

/-- Refutation of the literal slope `B'(y) = √(4 + κ^2 δ^2)` at `δ = 1, κ = i, a = 1, c₁ = -2,
c₂ = 1, c₃ = 25`: `B_lit(y) = √3 y` violates the separated `B`-ODE at `0` (`0 ≠ 4`), and
`w_lit(x, y) = arcsin(tanh(x + √3 y))` fails the hyperbolic sine-Gordon PDE on `ℝ × ℝ`. -/
theorem example2_literal_slope_counterexample :
    let a : ℝ := 1; let c₁ : ℝ := -2; let c₃ : ℝ := 25
    let B_lit : ℝ → ℝ := fun y ↦ Real.sqrt 3 * y
    let w_lit : ℝ × ℝ → ℝ := fun p ↦ Real.arcsin (Real.tanh (p.1 + B_lit p.2))
    iteratedDeriv 2 B_lit 0 ^ 2 ≠
      -unitImagSign Complex.I * deriv B_lit 0 ^ 4 +
        unitImagSign 1 * (c₁ - 8 * a) * deriv B_lit 0 ^ 2 + c₃ ∧
    ¬IsGenSinhGordonSol Set.univ 1 Complex.I 1 w_lit := by
  intro a c₁ c₃ B_lit w_lit
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_4 : Real.sqrt 3 ^ 4 = 9 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h3]; norm_num
  have hB_d1 : ∀ y : ℝ, HasDerivAt B_lit (Real.sqrt 3) y := fun y ↦ by
    simpa [B_lit] using (hasDerivAt_id' y).const_mul (Real.sqrt 3)
  have hB_d2 : ∀ y : ℝ, iteratedDeriv 2 B_lit y = 0 := fun y ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hB_d1) (hasDerivAt_const y (Real.sqrt 3))
  refine ⟨?_, ?_⟩
  · rw [hB_d2 0, (hB_d1 0).deriv, h3_4, h3, unitImagSign_I, unitImagSign_one]
    dsimp only [a, c₁, c₃]
    norm_num
  · intro hsol
    set A : ℝ → ℝ := fun x ↦ x
    have hA2 : ContDiffOn ℝ 2 A Set.univ := contDiff_id.contDiffOn
    have hB2 : ContDiffOn ℝ 2 B_lit Set.univ := (contDiff_const.mul contDiff_id).contDiffOn
    have hA_d1 : ∀ x : ℝ, HasDerivAt A 1 x := fun x ↦ hasDerivAt_id' x
    have hA_d2 : ∀ x : ℝ, iteratedDeriv 2 A x = 0 := fun x ↦
      ideriv2_of_hd (Filter.Eventually.of_forall hA_d1) (hasDerivAt_const x 1)
    have hansatz : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
        Complex.sinh (Complex.I * (w_lit p : ℂ)) =
          Complex.tan (Complex.I * Complex.ofReal (A p.1 + B_lit p.2)) := fun p _ ↦ by
      have hbd := abs_lt.mp (abs_tanh_lt_one (p.1 + B_lit p.2))
      rw [mul_comm Complex.I (w_lit p : ℂ),
        mul_comm Complex.I (Complex.ofReal (A p.1 + B_lit p.2)),
        Complex.sinh_mul_I, Complex.tan_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_tanh]
      dsimp only [w_lit, A]
      rw [Real.sin_arcsin hbd.1.le hbd.2.le]
    have hcos : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
        Complex.cos (Complex.I * Complex.ofReal (A p.1 + B_lit p.2)) ≠ 0 := fun p _ ↦ by
      rw [mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    have hcompat := (second_family_ansatz_pde_iff isOpen_univ isUnitImag_I
      (fun _ _ ↦ ⟨trivial, trivial⟩) hA2 hB2 isOpen_univ isOpen_univ
      ((isGenSinhGordonSol_iff _ _ _ _ _).mp hsol).1 hansatz hcos).mp hsol (1, 0) (mem_univ _)
    have hAB10 : A 1 + B_lit 0 = 1 := by dsimp only [A, B_lit]; ring
    rw [hAB10, mul_comm Complex.I (Complex.ofReal 1), Complex.tan_mul_I, ← Complex.ofReal_tanh,
      unitImagSign_I, unitImagSign_one, (hA_d1 1).deriv, (hB_d1 0).deriv,
      hA_d2 1, hB_d2 0, h3] at hcompat
    have hzero : Real.tanh 1 * 2 = 0 := by
      apply Complex.ofReal_injective
      apply mul_left_cancel₀ Complex.I_ne_zero
      push_cast at hcompat ⊢
      linear_combination hcompat
    have ht1 : 0 < Real.tanh 1 := tanh_pos_of_pos one_pos
    linarith

end Papers.arxiv_2310_06503
