module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08969.SpatialCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-!
# Nonlinear Operators, Gâteaux Derivatives, and First Commutators

This module formalizes the operator decompositions (`\eqref{eq:GPE}`, `\eqref{eq:Parabolic}`,
`\eqref{eq:F1F2}`), Gâteaux directional derivatives (`\eqref{eq:Gateaux}`), and first nonlinear
commutators $G_1$ (`\eqref{eq:IteratedCommutator}`, Section 4) of Blanes, Casas, González, and
Thalhammer (`arXiv:2310.08969`) on finite-dimensional real inner product spaces `E` under
standard Lean axioms.

## Main declarations

* `gpeParabolicOpF₁` (`gpeParabolicOpF₁_def`), `gpeParabolicOpF₂` (`gpeParabolicOpF₂_def`),
  `gpeParabolicOpF₂_eq_normSq`, `parabolicOpF₁` (`parabolicOpF₁_def`,
  `gpeParabolicOpF₁_ofReal`), and `parabolicOpF₂` (`parabolicOpF₂_def`,
  `gpeParabolicOpF₂_ofReal`): the linear differential operator $F_1(v) = c \Delta v$ and
  nonlinear cubic multiplication operator $F_2(v) = \bar{c} (V + \vartheta |v|^2) v$ for the
  Gross--Pitaevskii equation ($c = \mathrm{i}$) and its real parabolic counterpart ($c = 1$).
* `gpe_pde_iff_op_sum` and `parabolic_pde_eq_op_sum`: equivalence of the right-hand sides of
  `\eqref{eq:GPE1}` and `\eqref{eq:Parabolic1}` with $F_1 + F_2$ in `\eqref{eq:F1F2}`.
* `gateauxOpF₁` (`gateauxOpF₁_def`), `gateauxOpF₂` (`gateauxOpF₂_def`),
  `gateauxParabolicOpF₁` (`gateauxParabolicOpF₁_def`), `gateauxParabolicOpF₂`
  (`gateauxParabolicOpF₂_def`), `hasDerivAt_gpeParabolicOpF₁`, `hasDerivAt_gpeParabolicOpF₂`,
  `hasDerivAt_parabolicOpF₁`, `hasDerivAt_parabolicOpF₂`, `tendsto_slope_gpeParabolicOpF₁`, and
  `tendsto_slope_gpeParabolicOpF₂`: exact Gâteaux directional derivatives $F_1'(v) w$ and
  $F_2'(v) w$ along $w$ and their difference-quotient limits (`\eqref{eq:Gateaux}`).
* `firstCommutatorGeneral` (`firstCommutatorGeneral_def`, `firstCommutatorGeneral_eq`),
  `firstCommutatorParabolic` (`firstCommutatorParabolic_def`, `firstCommutator_parabolic`,
  `firstCommutatorParabolic_eq_commutator`), and `firstCommutatorGPE`
  (`firstCommutatorGPE_def`, `firstCommutator_gpe`): the first nonlinear commutator
  $G_1(v) = F_2'(v) F_1(v) - F_1'(v) F_2(v)$ for general $c \in \mathbb{C}$ and its
  specializations to the parabolic ($c = 1$) and Gross--Pitaevskii ($c = \mathrm{i}$) cases.

## Source correspondence

* Section 1, `\eqref{eq:GPE}`, `\eqref{eq:GPE1}`, `\eqref{eq:Parabolic}`, `\eqref{eq:Parabolic1}`,
  `\eqref{eq:F1F2}` (lines 108–151 of `DoubleCommmutator_GPE_Parabolic_October2023.tex`):
  operators $F_1$ and $F_2$ and PDE operator-splitting reformulations.
* Section 3, `\eqref{eq:Gateaux}` (lines 420–425): Gâteaux derivative as difference-quotient limit.
* Section 4, lines 452–462: Gâteaux derivatives $F_1'(v) w$ and $F_2'(v) w$.
* Section 4, lines 464–504: first commutators $G_1(v)$ for general $c$, $c = 1$, and
  $c = \mathrm{i}$.

## Formalization Notes

* None in the sections formalized here.
-/

public section

namespace Papers.arxiv_2310_08969

open scoped ContDiff
open InnerProductSpace Laplacian

section GateauxHelpers

private lemma hasDerivAt_ofReal_zero (a₀ a₁ a₂ a₃ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃) a₁ 0 := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ a₀) 0 0 := hasDerivAt_const 0 a₀
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε * a₁) a₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a₁
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * a₂) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a₂)
  have h3 : HasDerivAt (fun ε : ℝ ↦ ε ^ 3 * a₃) 0 0 := by
    simpa using ((hasDerivAt_pow 3 (0 : ℝ)).mul_const a₃)
  simpa using ((h0.fun_add h1).fun_add h2).fun_add h3

private lemma hasDerivAt_complex_poly_zero (a₀ a₁ a₂ a₃ : ℂ) :
    HasDerivAt
      (fun ε : ℝ ↦ a₀ + (ε : ℂ) * a₁ + (ε : ℂ) ^ 2 * a₂ + (ε : ℂ) ^ 3 * a₃) a₁ 0 := by
  have hε : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 0 := by
    have h : HasDerivAt (fun s : ℝ ↦ Complex.ofRealCLM s) (Complex.ofRealCLM 1) 0 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa using h
  have h0 : HasDerivAt (fun _ : ℝ ↦ a₀) 0 0 := hasDerivAt_const 0 a₀
  have h1 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) * a₁) a₁ 0 := by
    simpa using hε.mul_const a₁
  have h2 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 2 * a₂) 0 0 := by
    simpa using (hε.pow 2).mul_const a₂
  have h3 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 3 * a₃) 0 0 := by
    simpa using (hε.pow 3).mul_const a₃
  simpa using ((h0.fun_add h1).fun_add h2).fun_add h3

end GateauxHelpers

section OperatorsAndGateaux

/-- Nonlinear potential and cubic multiplication operator
$(F_2(v))(x) = \bar{c} \, (V(x) v(x) + \vartheta \, v(x)^2 \overline{v(x)})$
from `\eqref{eq:F1F2}` and line 458. -/
noncomputable def gpeParabolicOpF₂ {E : Type*} (c : ℂ) (V : E → ℝ) (ϑ : ℝ)
    (v : E → ℂ) (x : E) : ℂ :=
  star c * ((V x : ℂ) * v x + (ϑ : ℂ) * ((v x) ^ 2 * star (v x)))

/-- Definitional unfolding of `gpeParabolicOpF₂`. -/
theorem gpeParabolicOpF₂_def {E : Type*} (c : ℂ) (V : E → ℝ) (ϑ : ℝ)
    (v : E → ℂ) (x : E) :
    gpeParabolicOpF₂ c V ϑ v x =
      star c * ((V x : ℂ) * v x + (ϑ : ℂ) * ((v x) ^ 2 * star (v x))) := by
  unfold gpeParabolicOpF₂
  rfl

/-- Equivalence of `gpeParabolicOpF₂` with the modulus-squared form
$\bar{c} (V(x) + \vartheta |v(x)|^2) v(x)$ in `\eqref{eq:F1F2}`. -/
theorem gpeParabolicOpF₂_eq_normSq {E : Type*} (c : ℂ) (V : E → ℝ) (ϑ : ℝ)
    (v : E → ℂ) (x : E) :
    gpeParabolicOpF₂ c V ϑ v x =
      star c * ((V x : ℂ) + (ϑ : ℂ) * (Complex.normSq (v x) : ℂ)) * v x := by
  simp only [gpeParabolicOpF₂_def, RCLike.star_def]
  have h : (v x) ^ 2 * starRingEnd ℂ (v x) = (Complex.normSq (v x) : ℂ) * v x := by
    calc
      (v x) ^ 2 * starRingEnd ℂ (v x) = (v x * starRingEnd ℂ (v x)) * v x := by ring
      _ = (Complex.normSq (v x) : ℂ) * v x := by rw [Complex.mul_conj]
  rw [h]
  ring

/-- Real parabolic nonlinear multiplication operator
$(F_2(v))(x) = (V(x) + \vartheta v(x)^2) v(x)$ from `\eqref{eq:Parabolic}`. -/
def parabolicOpF₂ {E : Type*} (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) : ℝ :=
  (V x + ϑ * (v x) ^ 2) * v x

/-- Definitional unfolding of `parabolicOpF₂`. -/
theorem parabolicOpF₂_def {E : Type*} (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) :
    parabolicOpF₂ V ϑ v x = (V x + ϑ * (v x) ^ 2) * v x := by
  unfold parabolicOpF₂
  rfl

/-- Compatibility of `gpeParabolicOpF₂` at $c = 1$ with `parabolicOpF₂` on real-valued functions. -/
theorem gpeParabolicOpF₂_ofReal {E : Type*} (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) :
    gpeParabolicOpF₂ 1 V ϑ (fun y ↦ (v y : ℂ)) x = (parabolicOpF₂ V ϑ v x : ℂ) := by
  simp only [gpeParabolicOpF₂_def, parabolicOpF₂_def, star_one, one_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow]
  ring

/-- Gâteaux directional derivative
$(F_2'(v) w)(x) = \bar{c} \, (V(x) w(x) + 2 \vartheta \overline{v(x)} v(x) w(x)
  + \vartheta v(x)^2 \overline{w(x)})$ from line 459. -/
noncomputable def gateauxOpF₂ {E : Type*} (c : ℂ) (V : E → ℝ) (ϑ : ℝ)
    (v w : E → ℂ) (x : E) : ℂ :=
  star c * ((V x : ℂ) * w x + 2 * (ϑ : ℂ) * star (v x) * v x * w x +
    (ϑ : ℂ) * (v x) ^ 2 * star (w x))

/-- Definitional unfolding of `gateauxOpF₂`. -/
theorem gateauxOpF₂_def {E : Type*} (c : ℂ) (V : E → ℝ) (ϑ : ℝ)
    (v w : E → ℂ) (x : E) :
    gateauxOpF₂ c V ϑ v w x =
      star c * ((V x : ℂ) * w x + 2 * (ϑ : ℂ) * star (v x) * v x * w x +
        (ϑ : ℂ) * (v x) ^ 2 * star (w x)) := by
  unfold gateauxOpF₂
  rfl

/-- Real parabolic Gâteaux derivative $(F_2'(v) w)(x) = (V(x) + 3 \vartheta v(x)^2) w(x)$. -/
def gateauxParabolicOpF₂ {E : Type*} (V : E → ℝ) (ϑ : ℝ) (v w : E → ℝ) (x : E) : ℝ :=
  (V x + 3 * ϑ * (v x) ^ 2) * w x

/-- Definitional unfolding of `gateauxParabolicOpF₂`. -/
theorem gateauxParabolicOpF₂_def {E : Type*} (V : E → ℝ) (ϑ : ℝ) (v w : E → ℝ) (x : E) :
    gateauxParabolicOpF₂ V ϑ v w x = (V x + 3 * ϑ * (v x) ^ 2) * w x := by
  unfold gateauxParabolicOpF₂
  rfl

/-- Exact Gâteaux derivative of `gpeParabolicOpF₂` along `w` at $\varepsilon = 0$ (line 459). -/
theorem hasDerivAt_gpeParabolicOpF₂ {E : Type*} (c : ℂ) (V : E → ℝ) (ϑ : ℝ)
    (v w : E → ℂ) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ gpeParabolicOpF₂ c V ϑ (fun y ↦ v y + (ε : ℂ) * w y) x)
      (gateauxOpF₂ c V ϑ v w x) 0 := by
  let a₂ : ℂ := star c * (ϑ : ℂ) * ((w x) ^ 2 * star (v x) + 2 * v x * w x * star (w x))
  let a₃ : ℂ := star c * (ϑ : ℂ) * ((w x) ^ 2 * star (w x))
  have heq : (fun ε : ℝ ↦ gpeParabolicOpF₂ c V ϑ (fun y ↦ v y + (ε : ℂ) * w y) x) =
      fun ε : ℝ ↦ gpeParabolicOpF₂ c V ϑ v x + (ε : ℂ) * gateauxOpF₂ c V ϑ v w x +
        (ε : ℂ) ^ 2 * a₂ + (ε : ℂ) ^ 3 * a₃ := by
    ext ε
    simp only [gpeParabolicOpF₂_def, gateauxOpF₂_def, a₂, a₃, star_add, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    ring
  rw [heq]
  exact hasDerivAt_complex_poly_zero _ _ _ _

/-- Difference-quotient limit characterization `\eqref{eq:Gateaux}` for the Gâteaux derivative
of `gpeParabolicOpF₂` along `w`. -/
theorem tendsto_slope_gpeParabolicOpF₂ {E : Type*} (c : ℂ) (V : E → ℝ) (ϑ : ℝ)
    (v w : E → ℂ) (x : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        ε⁻¹ • (gpeParabolicOpF₂ c V ϑ (fun y ↦ v y + (ε : ℂ) * w y) x -
          gpeParabolicOpF₂ c V ϑ v x))
      (nhdsWithin 0 {0}ᶜ) (nhds (gateauxOpF₂ c V ϑ v w x)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_gpeParabolicOpF₂ c V ϑ v w x)
  have heq : (fun y ↦ v y + ((0 : ℝ) : ℂ) * w y) = v := by
    ext y
    simp
  simpa only [zero_add, heq] using h

/-- Exact Gâteaux derivative of `parabolicOpF₂` along `w` at $\varepsilon = 0$. -/
theorem hasDerivAt_parabolicOpF₂ {E : Type*} (V : E → ℝ) (ϑ : ℝ) (v w : E → ℝ) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ parabolicOpF₂ V ϑ (fun y ↦ v y + ε * w y) x)
      (gateauxParabolicOpF₂ V ϑ v w x) 0 := by
  have heq : (fun ε : ℝ ↦ parabolicOpF₂ V ϑ (fun y ↦ v y + ε * w y) x) =
      fun ε : ℝ ↦ parabolicOpF₂ V ϑ v x + ε * gateauxParabolicOpF₂ V ϑ v w x +
        ε ^ 2 * (3 * ϑ * v x * (w x) ^ 2) + ε ^ 3 * (ϑ * (w x) ^ 3) := by
    ext ε
    simp only [parabolicOpF₂_def, gateauxParabolicOpF₂_def]
    ring
  rw [heq]
  exact hasDerivAt_ofReal_zero _ _ _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Linear Laplacian operator $(F_1(v))(x) = c \, \Delta v(x)$ from `\eqref{eq:F1F2}`
(with $c = \mathrm{i}$ for Gross--Pitaevskii and $c = 1$ for the parabolic equation). -/
noncomputable def gpeParabolicOpF₁ (c : ℂ) (v : E → ℂ) (x : E) : ℂ :=
  c * Δ v x

/-- Definitional unfolding of `gpeParabolicOpF₁`. -/
theorem gpeParabolicOpF₁_def (c : ℂ) (v : E → ℂ) (x : E) :
    gpeParabolicOpF₁ c v x = c * Δ v x := by
  unfold gpeParabolicOpF₁
  rfl

/-- Real parabolic linear Laplacian operator $(F_1(v))(x) = \Delta v(x)$
from `\eqref{eq:Parabolic}`. -/
noncomputable def parabolicOpF₁ (v : E → ℝ) (x : E) : ℝ :=
  Δ v x

/-- Definitional unfolding of `parabolicOpF₁`. -/
theorem parabolicOpF₁_def (v : E → ℝ) (x : E) :
    parabolicOpF₁ v x = Δ v x := by
  unfold parabolicOpF₁
  rfl

/-- Compatibility of `gpeParabolicOpF₁` at $c = 1$ with `parabolicOpF₁` on real-valued functions. -/
theorem gpeParabolicOpF₁_ofReal {v : E → ℝ} (hv : ContDiff ℝ 2 v) (x : E) :
    gpeParabolicOpF₁ 1 (fun y ↦ (v y : ℂ)) x = (parabolicOpF₁ v x : ℂ) := by
  simp [gpeParabolicOpF₁_def, parabolicOpF₁_def, laplacian_ofReal hv x]

/-- Operator-splitting reformulation `\eqref{eq:GPE1} ↔ \eqref{eq:F1F2}` for the
time-dependent Gross--Pitaevskii equation ($c = \mathrm{i}$):
$\mathrm{i} \partial_t \Psi = -\Delta \Psi + V \Psi + \vartheta |\Psi|^2 \Psi
\iff \partial_t \Psi = F_1(\Psi) + F_2(\Psi)$. -/
theorem gpe_pde_iff_op_sum (V : E → ℝ) (ϑ : ℝ) (Ψ : E → ℂ) (x : E) (dtΨ : ℂ) :
    Complex.I * dtΨ =
        -Δ Ψ x + (V x : ℂ) * Ψ x + (ϑ : ℂ) * (Complex.normSq (Ψ x) : ℂ) * Ψ x ↔
      dtΨ = gpeParabolicOpF₁ Complex.I Ψ x + gpeParabolicOpF₂ Complex.I V ϑ Ψ x := by
  rw [gpeParabolicOpF₁_def, gpeParabolicOpF₂_eq_normSq]
  simp only [Complex.star_def, Complex.conj_I]
  constructor
  · intro h
    calc
      dtΨ = -Complex.I * (Complex.I * dtΨ) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      _ = -Complex.I *
            (-Δ Ψ x + (V x : ℂ) * Ψ x + (ϑ : ℂ) * (Complex.normSq (Ψ x) : ℂ) * Ψ x) := by
        rw [h]
      _ = Complex.I * Δ Ψ x +
            -Complex.I * ((V x : ℂ) + (ϑ : ℂ) * (Complex.normSq (Ψ x) : ℂ)) * Ψ x := by
        ring
  · intro h
    rw [h]
    calc
      Complex.I *
          (Complex.I * Δ Ψ x +
            -Complex.I * ((V x : ℂ) + (ϑ : ℂ) * (Complex.normSq (Ψ x) : ℂ)) * Ψ x)
        = (Complex.I * Complex.I) * Δ Ψ x +
            -(Complex.I * Complex.I) *
              ((V x : ℂ) + (ϑ : ℂ) * (Complex.normSq (Ψ x) : ℂ)) * Ψ x := by
        ring
      _ = -Δ Ψ x + (V x : ℂ) * Ψ x + (ϑ : ℂ) * (Complex.normSq (Ψ x) : ℂ) * Ψ x := by
        rw [Complex.I_mul_I]
        ring

/-- Operator-splitting identity `\eqref{eq:Parabolic1}` for the nonlinear parabolic equation
($c = 1$): $\Delta U + (V + \vartheta U^2) U = F_1(U) + F_2(U)$. -/
theorem parabolic_pde_eq_op_sum (V : E → ℝ) (ϑ : ℝ) (U : E → ℝ) (x : E) :
    Δ U x + (V x + ϑ * (U x) ^ 2) * U x = parabolicOpF₁ U x + parabolicOpF₂ V ϑ U x := by
  unfold parabolicOpF₁ parabolicOpF₂
  rfl

/-- Gâteaux directional derivative $(F_1'(v) w)(x) = c \, \Delta w(x)$ from line 457. -/
noncomputable def gateauxOpF₁ (c : ℂ) (w : E → ℂ) (x : E) : ℂ :=
  c * Δ w x

/-- Definitional unfolding of `gateauxOpF₁`. -/
theorem gateauxOpF₁_def (c : ℂ) (w : E → ℂ) (x : E) :
    gateauxOpF₁ c w x = c * Δ w x := by
  unfold gateauxOpF₁
  rfl

/-- Real parabolic Gâteaux derivative $(F_1'(v) w)(x) = \Delta w(x)$. -/
noncomputable def gateauxParabolicOpF₁ (w : E → ℝ) (x : E) : ℝ :=
  Δ w x

/-- Definitional unfolding of `gateauxParabolicOpF₁`. -/
theorem gateauxParabolicOpF₁_def (w : E → ℝ) (x : E) :
    gateauxParabolicOpF₁ w x = Δ w x := by
  unfold gateauxParabolicOpF₁
  rfl

/-- Exact Gâteaux derivative of `gpeParabolicOpF₁` along `w` at $\varepsilon = 0$ (line 457). -/
theorem hasDerivAt_gpeParabolicOpF₁ (c : ℂ) {v w : E → ℂ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ gpeParabolicOpF₁ c (fun y ↦ v y + (ε : ℂ) * w y) x)
      (gateauxOpF₁ c w x) 0 := by
  have heq : (fun ε : ℝ ↦ gpeParabolicOpF₁ c (fun y ↦ v y + (ε : ℂ) * w y) x) =
      fun ε : ℝ ↦ (c * Δ v x) + (ε : ℂ) * (gateauxOpF₁ c w x) +
        (ε : ℂ) ^ 2 * 0 + (ε : ℂ) ^ 3 * 0 := by
    ext ε
    have hadd : Δ (v + (ε : ℂ) • w) x = Δ v x + Δ ((ε : ℂ) • w) x :=
      hv.contDiffAt.laplacian_add (hw.const_smul (ε : ℂ)).contDiffAt (x := x)
    have hsmul := InnerProductSpace.laplacian_smul (ε : ℂ) hw.contDiffAt (x := x)
    have hlap : Δ (fun y ↦ v y + (ε : ℂ) * w y) x = Δ v x + (ε : ℂ) * Δ w x := by
      change Δ (v + (ε : ℂ) • w) x = Δ v x + (ε : ℂ) * Δ w x
      rw [hadd, hsmul, smul_eq_mul]
    simp only [gpeParabolicOpF₁_def, gateauxOpF₁_def, hlap]
    ring
  rw [heq]
  exact hasDerivAt_complex_poly_zero _ _ _ _

/-- Difference-quotient limit characterization `\eqref{eq:Gateaux}` for the Gâteaux derivative
of `gpeParabolicOpF₁` along `w`. -/
theorem tendsto_slope_gpeParabolicOpF₁ (c : ℂ) {v w : E → ℂ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    Filter.Tendsto
      (fun ε : ℝ ↦
        ε⁻¹ • (gpeParabolicOpF₁ c (fun y ↦ v y + (ε : ℂ) * w y) x -
          gpeParabolicOpF₁ c v x))
      (nhdsWithin 0 {0}ᶜ) (nhds (gateauxOpF₁ c w x)) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_gpeParabolicOpF₁ c hv hw x)
  have heq : (fun y ↦ v y + ((0 : ℝ) : ℂ) * w y) = v := by
    ext y
    simp
  simpa only [zero_add, heq] using h

/-- Exact Gâteaux derivative of `parabolicOpF₁` along `w` at $\varepsilon = 0$. -/
theorem hasDerivAt_parabolicOpF₁ {v w : E → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ parabolicOpF₁ (fun y ↦ v y + ε * w y) x)
      (gateauxParabolicOpF₁ w x) 0 := by
  have heq : (fun ε : ℝ ↦ parabolicOpF₁ (fun y ↦ v y + ε * w y) x) =
      fun ε : ℝ ↦ Δ v x + ε * gateauxParabolicOpF₁ w x + ε ^ 2 * 0 + ε ^ 3 * 0 := by
    ext ε
    have hadd : Δ (v + ε • w) x = Δ v x + Δ (ε • w) x :=
      hv.contDiffAt.laplacian_add (hw.const_smul ε).contDiffAt (x := x)
    have hsmul := InnerProductSpace.laplacian_smul ε hw.contDiffAt (x := x)
    have hlap : Δ (fun y ↦ v y + ε * w y) x = Δ v x + ε * Δ w x := by
      change Δ (v + ε • w) x = Δ v x + ε * Δ w x
      rw [hadd, hsmul, smul_eq_mul]
    simp only [parabolicOpF₁_def, gateauxParabolicOpF₁_def, hlap]
    ring
  rw [heq]
  exact hasDerivAt_ofReal_zero _ _ _ _

end OperatorsAndGateaux

section FirstCommutators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- General first nonlinear commutator $G_1(v) = F_2'(v) F_1(v) - F_1'(v) F_2(v)$
from `\eqref{eq:IteratedCommutator}` and line 488. -/
noncomputable def firstCommutatorGeneral (c : ℂ) (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) : ℂ :=
  gateauxOpF₂ c V ϑ v (gpeParabolicOpF₁ c v) x - gateauxOpF₁ c (gpeParabolicOpF₂ c V ϑ v) x

/-- Definitional unfolding of `firstCommutatorGeneral`. -/
theorem firstCommutatorGeneral_def (c : ℂ) (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) :
    firstCommutatorGeneral c V ϑ v x =
      gateauxOpF₂ c V ϑ v (gpeParabolicOpF₁ c v) x -
        gateauxOpF₁ c (gpeParabolicOpF₂ c V ϑ v) x := by
  unfold firstCommutatorGeneral
  rfl

/-- Explicit expansion of the first commutator $G_1(v)$ for general $c \in \mathbb{C}$
(lines 488–493 of `DoubleCommmutator_GPE_Parabolic_October2023.tex`). -/
theorem firstCommutatorGeneral_eq (c : ℂ) {V : E → ℝ} (hV : ContDiff ℝ 2 V) (ϑ : ℝ)
    {v : E → ℂ} (hv : ContDiff ℝ 2 v) (x : E) :
    firstCommutatorGeneral c V ϑ v x =
      -(Complex.normSq c : ℂ) * ((Δ V x : ℂ) * v x + 2 * gradPair (fun y ↦ (V y : ℂ)) v x) +
        (star c ^ 2 - (Complex.normSq c : ℂ)) * (ϑ : ℂ) *
          Δ (fun y ↦ star (v y)) x * (v x) ^ 2 -
        2 * (Complex.normSq c : ℂ) * (ϑ : ℂ) *
          (gradPair v v x * star (v x) + 2 * gradPair v (fun y ↦ star (v y)) x * v x) := by
  let Vℂ : E → ℂ := fun y ↦ (V y : ℂ)
  have hVℂ : ContDiff ℝ 2 Vℂ := by
    change ContDiff ℝ 2 (Complex.ofRealCLM ∘ V)
    exact Complex.ofRealCLM.contDiff.comp hV
  have hvstar : ContDiff ℝ 2 (fun y ↦ star (v y)) := by
    change ContDiff ℝ 2 (Complex.conjCLE ∘ v)
    exact Complex.conjCLE.contDiff.comp hv
  have hF2_fun : gpeParabolicOpF₂ c V ϑ v =
      (star c) • ((fun y ↦ Vℂ y * v y) + (ϑ : ℂ) • (fun y ↦ (v y) ^ 2 * star (v y))) := by
    ext y
    simp [gpeParabolicOpF₂_def, Vℂ, smul_eq_mul]
  have hlapF2 : Δ (gpeParabolicOpF₂ c V ϑ v) x =
      star c * (Δ (fun y ↦ Vℂ y * v y) x +
        (ϑ : ℂ) * Δ (fun y ↦ (v y) ^ 2 * star (v y)) x) := by
    have h1 : ContDiffAt ℝ 2 (fun y ↦ Vℂ y * v y) x := (hVℂ.mul hv).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun y ↦ (v y) ^ 2 * star (v y)) x :=
      ((hv.pow 2).mul hvstar).contDiffAt
    have h2s : ContDiffAt ℝ 2 ((ϑ : ℂ) • (fun y ↦ (v y) ^ 2 * star (v y))) x :=
      h2.const_smul (ϑ : ℂ)
    have hsmul0 :
        Δ ((star c) • ((fun y ↦ Vℂ y * v y) + (ϑ : ℂ) • (fun y ↦ (v y) ^ 2 * star (v y)))) x =
          (star c) •
            Δ ((fun y ↦ Vℂ y * v y) + (ϑ : ℂ) • (fun y ↦ (v y) ^ 2 * star (v y))) x :=
      InnerProductSpace.laplacian_smul (star c) (h1.add h2s) (x := x)
    have hadd := h1.laplacian_add h2s (x := x)
    have hsmul1 := InnerProductSpace.laplacian_smul (ϑ : ℂ) h2 (x := x)
    rw [hF2_fun, hsmul0, smul_eq_mul, hadd, hsmul1, smul_eq_mul]
  have hF21 : gateauxOpF₂ c V ϑ v (gpeParabolicOpF₁ c v) x =
      (Complex.normSq c : ℂ) *
        ((V x : ℂ) * Δ v x + 2 * (ϑ : ℂ) * star (v x) * v x * Δ v x) +
        star c ^ 2 * (ϑ : ℂ) * Δ (fun y ↦ star (v y)) x * (v x) ^ 2 := by
    simp only [gateauxOpF₂_def, gpeParabolicOpF₁_def, star_mul, laplacian_star]
    have hc : star c * c = (Complex.normSq c : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj]
    calc
      star c * ((V x : ℂ) * (c * Δ v x) +
          2 * (ϑ : ℂ) * star (v x) * v x * (c * Δ v x) +
          (ϑ : ℂ) * (v x) ^ 2 * (star (Δ v x) * star c))
        = (star c * c) * ((V x : ℂ) * Δ v x + 2 * (ϑ : ℂ) * star (v x) * v x * Δ v x) +
            star c ^ 2 * (ϑ : ℂ) * star (Δ v x) * (v x) ^ 2 := by ring
      _ = (Complex.normSq c : ℂ) *
            ((V x : ℂ) * Δ v x + 2 * (ϑ : ℂ) * star (v x) * v x * Δ v x) +
            star c ^ 2 * (ϑ : ℂ) * star (Δ v x) * (v x) ^ 2 := by rw [hc]
  have hF12 : gateauxOpF₁ c (gpeParabolicOpF₂ c V ϑ v) x =
      (Complex.normSq c : ℂ) *
        ((Δ V x : ℂ) * v x + 2 * gradPair Vℂ v x + (V x : ℂ) * Δ v x +
          (ϑ : ℂ) * (2 * Δ v x * star (v x) * v x + Δ (fun y ↦ star (v y)) x * (v x) ^ 2 +
            2 * gradPair v v x * star (v x) + 4 * gradPair v (fun y ↦ star (v y)) x * v x)) := by
    simp only [gateauxOpF₁_def]
    rw [hlapF2, laplacian_mul hVℂ hv x, laplacian_sq_mul_star hv x]
    have hVlap : Δ Vℂ x = (Δ V x : ℂ) := laplacian_ofReal hV x
    have hc : c * star c = (Complex.normSq c : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj]
    rw [hVlap]
    calc
      c * (star c * (((Δ V x : ℂ) * v x + 2 * gradPair Vℂ v x + (V x : ℂ) * Δ v x) +
          (ϑ : ℂ) * (2 * Δ v x * star (v x) * v x + Δ (fun y ↦ star (v y)) x * (v x) ^ 2 +
            2 * gradPair v v x * star (v x) + 4 * gradPair v (fun y ↦ star (v y)) x * v x)))
        = (c * star c) *
            ((Δ V x : ℂ) * v x + 2 * gradPair Vℂ v x + (V x : ℂ) * Δ v x +
              (ϑ : ℂ) * (2 * Δ v x * star (v x) * v x + Δ (fun y ↦ star (v y)) x * (v x) ^ 2 +
                2 * gradPair v v x * star (v x) +
                4 * gradPair v (fun y ↦ star (v y)) x * v x)) := by ring
      _ = (Complex.normSq c : ℂ) *
            ((Δ V x : ℂ) * v x + 2 * gradPair Vℂ v x + (V x : ℂ) * Δ v x +
              (ϑ : ℂ) * (2 * Δ v x * star (v x) * v x + Δ (fun y ↦ star (v y)) x * (v x) ^ 2 +
                2 * gradPair v v x * star (v x) +
                4 * gradPair v (fun y ↦ star (v y)) x * v x)) := by rw [hc]
  rw [firstCommutatorGeneral_def, hF21, hF12]
  dsimp [Vℂ]
  ring

/-- First commutator $G_1(v)$ for the real parabolic equation ($c = 1$, line 497):
$$G_1(v) = -\Delta V \, v - 2 (\nabla V)^{\mathsf{T}} \nabla v
  - 6 \vartheta (\nabla v)^{\mathsf{T}} (\nabla v) \, v.$$ -/
noncomputable def firstCommutatorParabolic (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) : ℝ :=
  -Δ V x * v x - 2 * gradPair V v x - 6 * ϑ * gradPair v v x * v x

/-- Definitional unfolding of `firstCommutatorParabolic`. -/
theorem firstCommutatorParabolic_def (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) :
    firstCommutatorParabolic V ϑ v x =
      -Δ V x * v x - 2 * gradPair V v x - 6 * ϑ * gradPair v v x * v x := by
  unfold firstCommutatorParabolic
  rfl

/-- Specialization of `firstCommutatorGeneral` at $c = 1$ for real-valued $v$ (line 497). -/
theorem firstCommutator_parabolic {V : E → ℝ} (hV : ContDiff ℝ 2 V) (ϑ : ℝ)
    {v : E → ℝ} (hv : ContDiff ℝ 2 v) (x : E) :
    firstCommutatorGeneral 1 V ϑ (fun y ↦ (v y : ℂ)) x =
      (firstCommutatorParabolic V ϑ v x : ℂ) := by
  have hV1 : DifferentiableAt ℝ V x := hV.differentiable (by norm_num) x
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hvℂ : ContDiff ℝ 2 (fun y ↦ (v y : ℂ)) := Complex.ofRealCLM.contDiff.comp hv
  rw [firstCommutatorGeneral_eq 1 hV ϑ hvℂ x]
  simp only [Complex.normSq_one, Complex.ofReal_one, star_one, one_pow, sub_self, zero_mul,
    add_zero, Complex.star_def, Complex.conj_ofReal, gradPair_ofReal_ofReal hV1 hv1,
    gradPair_ofReal_ofReal hv1 hv1, firstCommutatorParabolic_def, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Direct real-valued commutator identity
$F_2'(v) F_1(v) - F_1'(v) F_2(v) = G_1(v)$ for the parabolic equation. -/
theorem firstCommutatorParabolic_eq_commutator {V : E → ℝ} (hV : ContDiff ℝ 2 V) (ϑ : ℝ)
    {v : E → ℝ} (hv : ContDiff ℝ 2 v) (x : E) :
    gateauxParabolicOpF₂ V ϑ v (parabolicOpF₁ v) x -
      gateauxParabolicOpF₁ (parabolicOpF₂ V ϑ v) x =
      firstCommutatorParabolic V ϑ v x := by
  have hfun : parabolicOpF₂ V ϑ v = (fun y ↦ V y * v y) + ϑ • (fun y ↦ (v y) ^ 3) := by
    ext y
    simp only [parabolicOpF₂_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlap : Δ (parabolicOpF₂ V ϑ v) x =
      Δ (fun y ↦ V y * v y) x + ϑ * Δ (fun y ↦ (v y) ^ 3) x := by
    have h1 : ContDiffAt ℝ 2 (fun y ↦ V y * v y) x := (hV.mul hv).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun y ↦ (v y) ^ 3) x := (hv.pow 3).contDiffAt
    have h2s : ContDiffAt ℝ 2 (ϑ • (fun y ↦ (v y) ^ 3)) x := h2.const_smul ϑ
    have hadd := h1.laplacian_add h2s (x := x)
    have hsmul := InnerProductSpace.laplacian_smul ϑ h2 (x := x)
    rw [hfun, hadd, hsmul, smul_eq_mul]
  simp only [gateauxParabolicOpF₂_def, parabolicOpF₁_def, gateauxParabolicOpF₁_def,
    firstCommutatorParabolic_def]
  rw [hlap, laplacian_mul hV hv x, laplacian_cube_real hv x]
  ring

/-- First commutator $G_1(v)$ for the Gross--Pitaevskii equation ($c = \mathrm{i}$,
lines 501–503):
$$G_1(v) = -\Delta V \, v - 2 (\nabla V)^{\mathsf{T}} \nabla v
  - 2 \vartheta \big(\Delta \bar{v} \, v^2 + (\nabla v)^{\mathsf{T}} (\nabla v) \, \bar{v}
    + 2 (\nabla v)^{\mathsf{T}} (\nabla \bar{v}) \, v\big).$$ -/
noncomputable def firstCommutatorGPE (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) : ℂ :=
  -(Δ V x : ℂ) * v x - 2 * gradPair (fun y ↦ (V y : ℂ)) v x -
    2 * (ϑ : ℂ) * (Δ (fun y ↦ star (v y)) x * (v x) ^ 2 +
      gradPair v v x * star (v x) + 2 * gradPair v (fun y ↦ star (v y)) x * v x)

/-- Definitional unfolding of `firstCommutatorGPE`. -/
theorem firstCommutatorGPE_def (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) :
    firstCommutatorGPE V ϑ v x =
      -(Δ V x : ℂ) * v x - 2 * gradPair (fun y ↦ (V y : ℂ)) v x -
        2 * (ϑ : ℂ) * (Δ (fun y ↦ star (v y)) x * (v x) ^ 2 +
          gradPair v v x * star (v x) + 2 * gradPair v (fun y ↦ star (v y)) x * v x) := by
  unfold firstCommutatorGPE
  rfl

/-- Specialization of `firstCommutatorGeneral` at $c = \mathrm{i}$ (lines 501–503). -/
theorem firstCommutator_gpe {V : E → ℝ} (hV : ContDiff ℝ 2 V) (ϑ : ℝ)
    {v : E → ℂ} (hv : ContDiff ℝ 2 v) (x : E) :
    firstCommutatorGeneral Complex.I V ϑ v x = firstCommutatorGPE V ϑ v x := by
  rw [firstCommutatorGeneral_eq Complex.I hV ϑ hv x, firstCommutatorGPE_def]
  have hstarI : star Complex.I ^ 2 - (Complex.normSq Complex.I : ℂ) = -2 := by
    simp only [Complex.star_def, Complex.conj_I, Complex.normSq_I, Complex.ofReal_one]
    calc
      (-Complex.I) ^ 2 - 1 = Complex.I ^ 2 - 1 := by ring
      _ = -1 - 1 := by rw [Complex.I_sq]
      _ = -2 := by norm_num
  rw [hstarI]
  simp only [Complex.normSq_I, Complex.ofReal_one]
  ring

end FirstCommutators

end Papers.arxiv_2310_08969
