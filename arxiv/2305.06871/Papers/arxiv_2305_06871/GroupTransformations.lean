module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Kozlov, "Conservation laws of mean
   field games equations", arXiv:2305.06871 (v1), https://arxiv.org/abs/2305.06871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06871.Defs
public import Papers.arxiv_2305_06871.Generators
public import Papers.arxiv_2305_06871.Noether
public import Papers.arxiv_2305_06871.DeterminingEqs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite Group Transformations, Quadratic Control, Exact Solutions, and Errata Counterexamples

Formalizes the quadratic Legendre transform and optimal feedback control, all six finite
one-parameter Lie point symmetry group transformations (initial conditions, Lie ODEs, group
composition laws, and invariance of classical `C^2` MFG solutions), explicit non-constant exact
solutions witnessing joint intended-domain non-vacuity, and formal counterexamples to three
classification discrepancies in `arXiv:2305.06871v1`.

## Main declarations

- `quadratic_optimal_control`, `quadratic_legendre_hamiltonian`, `quadratic_optimal_feedback`:
  quadratic Legendre transform and optimal feedback control `α* = -p = -H'(p)`.
- `flowX1`–`flowXc5`, `actX1`–`actXc5M`, `flow*_zero`, `flow*_hasDerivAt`, `flow*_comp`,
  `flow*_preserves_mfg`, `flowYc4_preserves_integral`, `flowXc5_preserves_integral`: finite group
  flows and PDE/normalization invariance.
- `quad_soliton_isMfgSolution`, `log_mfg_exact_isMfgSolution`, `zlogz_mfg_exact_isMfgSolution`:
  non-constant `C^∞` exact classical MFG solutions witnessing joint intended-domain non-vacuity.
- `IsListedSpecialH`, `erratum1_log_counterexample`, `erratum1_zlogz_counterexample`,
  `erratum2_quadratic_power_scaling_counterexample`,
  `erratum3_power_three_halves_counterexample`,
  `erratum3_power_three_halves_log_counterexample`: formal counterexamples on genuine carriers
  satisfying all standing assumptions of the paper.

## Source correspondence

Corresponds to Section 6 (`\label{Interpretation}`, `\ref{example_system}`, `\ref{control}`),
Appendix A, and the classification discrepancies in Theorem 4.1, Section 5.2(a),
Theorem 5.1, and Appendix B of Roman Kozlov, *Conservation laws of mean field games equations*
(`arXiv:2305.06871v1`, `main.tex`).
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### Shared Calculus and 4D Coordinate-Derivative Helpers -/

private lemma deriv_eq_of_eqOn {f g : ℝ → ℝ} {I : Set ℝ} {z : ℝ} (hOpen : IsOpen I) (hz : z ∈ I)
    (h : ∀ y ∈ I, f y = g y) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hOpen.mem_nhds hz) h)

private lemma hasDerivAt_const_mul (a x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a
private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
  simpa using (hasDerivAt_id x).const_mul a
private lemma hasDerivAt_const_add_mul (b a x : ℝ) : HasDerivAt (fun y : ℝ ↦ b + a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a
private lemma deriv_id_fun : deriv (fun y : ℝ ↦ y) = fun _ ↦ 1 :=
  funext fun z ↦ (hasDerivAt_id z).deriv
private lemma deriv_one_fun : deriv (fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 :=
  funext fun z ↦ deriv_const z (1 : ℝ)
private lemma deriv_quad_half : deriv (fun y : ℝ ↦ y ^ 2 / 2) = fun y ↦ y :=
  funext fun z ↦ (((hasDerivAt_pow 2 z).div_const (2 : ℝ)).congr_deriv (by norm_num)).deriv
private lemma deriv2_quad_half : deriv (deriv (fun y : ℝ ↦ y ^ 2 / 2)) = fun _ ↦ 1 := by
  rw [deriv_quad_half, deriv_id_fun]
private lemma deriv_log_on {z : ℝ} (hz : 0 < z) : deriv Real.log z = z⁻¹ :=
  (Real.hasDerivAt_log (ne_of_gt hz)).deriv

private lemma deriv2_log_on {z : ℝ} (hz : 0 < z) : deriv (deriv Real.log) z = -(z ^ 2)⁻¹ := by
  rw [deriv_eq_of_eqOn isOpen_Ioi hz fun _ hy ↦ deriv_log_on hy]
  exact (hasDerivAt_inv (ne_of_gt hz)).deriv

private lemma deriv3_log_on {z : ℝ} (hz : 0 < z) :
    deriv (deriv (deriv Real.log)) z = 2 / z ^ 3 := by
  rw [deriv_eq_of_eqOn isOpen_Ioi hz fun _ hy ↦ deriv2_log_on hy]
  have hz0 : z ≠ 0 := ne_of_gt hz
  exact ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz0)).neg.deriv.trans
    (by norm_num; field_simp [hz0])

private lemma deriv4_log_on {z : ℝ} (hz : 0 < z) :
    deriv (deriv (deriv (deriv Real.log))) z = -6 / z ^ 4 := by
  rw [deriv_eq_of_eqOn isOpen_Ioi hz fun _ hy ↦ deriv3_log_on hy]
  have hz0 : z ≠ 0 := ne_of_gt hz
  rw [show (fun y : ℝ ↦ (2 : ℝ) / y ^ 3) = fun y ↦ 2 * (y ^ 3)⁻¹ from
    funext fun _ ↦ div_eq_mul_inv _ _]
  exact (((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz0)).const_mul (2 : ℝ)).deriv.trans
    (by norm_num; field_simp [hz0]; ring)

private lemma deriv_zlogz_on {z : ℝ} (hz : 0 < z) :
    deriv (fun y : ℝ ↦ y * Real.log y) z = Real.log z + 1 :=
  ((hasDerivAt_id z).mul (Real.hasDerivAt_log (ne_of_gt hz))).deriv.trans (by
    change 1 * Real.log z + z * z⁻¹ = Real.log z + 1; rw [one_mul, mul_inv_cancel₀ (ne_of_gt hz)])

private lemma deriv2_zlogz_on {z : ℝ} (hz : 0 < z) :
    deriv (deriv (fun y : ℝ ↦ y * Real.log y)) z = z⁻¹ := by
  rw [deriv_eq_of_eqOn isOpen_Ioi hz fun _ hy ↦ deriv_zlogz_on hy, deriv_add_const,
    deriv_log_on hz]

private lemma deriv3_zlogz_on {z : ℝ} (hz : 0 < z) :
    deriv (deriv (deriv (fun y : ℝ ↦ y * Real.log y))) z = -(z ^ 2)⁻¹ := by
  rw [deriv_eq_of_eqOn isOpen_Ioi hz fun _ hy ↦ deriv2_zlogz_on hy]
  exact (hasDerivAt_inv (ne_of_gt hz)).deriv

private lemma deriv4_zlogz_on {z : ℝ} (hz : 0 < z) :
    deriv (deriv (deriv (deriv (fun y : ℝ ↦ y * Real.log y)))) z = 2 / z ^ 3 := by
  rw [deriv_eq_of_eqOn isOpen_Ioi hz fun _ hy ↦ deriv3_zlogz_on hy]
  have hz0 : z ≠ 0 := ne_of_gt hz
  exact ((hasDerivAt_pow 2 z).inv (pow_ne_zero 2 hz0)).neg.deriv.trans
    (by norm_num; field_simp [hz0])

private lemma pT_const (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : pT (fun _ ↦ c) p = 0 :=
  (pT_def _ ▸ deriv_const p.1 c)
private lemma pX_const (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : pX (fun _ ↦ c) p = 0 :=
  (pX_def _ ▸ deriv_const p.2.1 c)
private lemma pU_const (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : pU (fun _ ↦ c) p = 0 :=
  (pU_def _ ▸ deriv_const p.2.2.1 c)
private lemma pM_const (c : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : pM (fun _ ↦ c) p = 0 :=
  (pM_def _ ▸ deriv_const p.2.2.2 c)

private lemma lin_partials {g : ℝ × ℝ × ℝ × ℝ → ℝ} (at_ ax au am : ℝ)
    (h : ∀ q, g q = at_ * q.1 + ax * q.2.1 + au * q.2.2.1 + am * q.2.2.2) :
    pT g = (fun _ ↦ at_) ∧ pX g = (fun _ ↦ ax) ∧ pU g = (fun _ ↦ au) ∧ pM g = (fun _ ↦ am) := by
  rw [funext h]
  refine ⟨funext fun ⟨t, x, u, m⟩ ↦ ?_, funext fun ⟨t, x, u, m⟩ ↦ ?_,
    funext fun ⟨t, x, u, m⟩ ↦ ?_, funext fun ⟨t, x, u, m⟩ ↦ ?_⟩
  · rw [pT_apply]; dsimp only
    exact ((((hasDerivAt_const_mul at_ t).add_const _).add_const _).add_const _).deriv
  · rw [pX_apply]; dsimp only
    exact ((((hasDerivAt_const_mul ax x).const_add _).add_const _).add_const _).deriv
  · rw [pU_apply]; dsimp only
    exact (((hasDerivAt_const_mul au u).const_add _).add_const _).deriv
  · rw [pM_apply]; dsimp only
    exact ((hasDerivAt_const_mul am m).const_add _).deriv

/-! ### Part 1: Quadratic Control and Legendre Transform (Section 6 & Appendix A) -/

/-- Pointwise optimality for the quadratic running cost `L(α, m) = α² / 2 + f(m)` with drift
`b(α) = α`: `-α p - (α² / 2 + f(m)) ≤ p² / 2 - f(m)`, with equality iff `α = -p`. -/
theorem quadratic_optimal_control (p f_val a : ℝ) :
    -a * p - (a ^ 2 / 2 + f_val) ≤ p ^ 2 / 2 - f_val ∧
      (-a * p - (a ^ 2 / 2 + f_val) = p ^ 2 / 2 - f_val ↔ a = -p) := by
  have hsq : (p ^ 2 / 2 - f_val) - (-a * p - (a ^ 2 / 2 + f_val)) = (a + p) ^ 2 / 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (a + p)], ⟨fun hEq ↦ ?_, fun hEq ↦ by subst hEq; ring⟩⟩
  linarith [sq_eq_zero_iff.mp (show (a + p) ^ 2 = 0 by linarith)]

/-- Legendre transform derivation of the quadratic MFG Hamiltonian (`main.tex`, Section 6,
L2104, and Appendix A, L2938–2941):
`sup_{α ∈ ℝ} (-α p - (α² / 2 + f_val)) = p² / 2 - f_val`. -/
theorem quadratic_legendre_hamiltonian (p f_val : ℝ) :
    sSup (Set.range (fun a : ℝ ↦ -a * p - (a ^ 2 / 2 + f_val))) = p ^ 2 / 2 - f_val := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨-p, by ring⟩, ?_⟩
  rintro _ ⟨a, rfl⟩; exact (quadratic_optimal_control p f_val a).1

/-- Optimal feedback control law `α* = -H'(p) = -p` for `H(z) = z² / 2`
(`main.tex`, `\ref{control}`, L2116, and Appendix A, L2948). -/
theorem quadratic_optimal_feedback (p : ℝ) : -deriv (fun z : ℝ ↦ z ^ 2 / 2) p = -p := by
  rw [deriv_quad_half]

/-! ### Part 2: Finite 1-Parameter Lie Group Transformations (Section 6) -/

/-- Finite 1-parameter time translation generated by `X₁ = ∂_t` (`main.tex`, L2197). -/
def flowX1 (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.1 + a, p.2.1, p.2.2.1, p.2.2.2)
/-- Finite 1-parameter space translation generated by `X₂ = ∂_x` (`main.tex`, L2130). -/
def flowX2 (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.1, p.2.1 + a, p.2.2.1, p.2.2.2)
/-- Finite 1-parameter value shift generated by `X₃ = ∂_u` (`main.tex`, L2150). -/
def flowX3 (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ := (p.1, p.2.1, p.2.2.1 + a, p.2.2.2)
/-- Finite 1-parameter Galilean boost generated by `X^c = t ∂_x - x ∂_u` (`main.tex`, L2173). -/
noncomputable def flowXc (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1, p.2.1 + a * p.1, p.2.2.1 - a * p.2.1 - a ^ 2 * p.1 / 2, p.2.2.2)
/-- Finite 1-parameter scaling transformation generated by `Y₄^c = X₄^c` (`main.tex`, L2211). -/
noncomputable def flowYc4 (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (Real.exp (2 * a) * p.1, Real.exp a * p.2.1, p.2.2.1, Real.exp (-a) * p.2.2.2)
/-- Finite 1-parameter projective transformation generated by `X₅^c` (`main.tex`, L2225–2241),
defined for `1 - a * t > 0`. -/
noncomputable def flowXc5 (ε a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p.1 / (1 - a * p.1), p.2.1 / (1 - a * p.1),
   p.2.2.1 - a * p.2.1 ^ 2 / (2 * (1 - a * p.1)) - ε * Real.log (1 - a * p.1),
   (1 - a * p.1) * p.2.2.2)

@[simp] lemma flowX1_apply (a t x u m : ℝ) : flowX1 a (t, x, u, m) = (t + a, x, u, m) := by rfl
@[simp] lemma flowX2_apply (a t x u m : ℝ) : flowX2 a (t, x, u, m) = (t, x + a, u, m) := by rfl
@[simp] lemma flowX3_apply (a t x u m : ℝ) : flowX3 a (t, x, u, m) = (t, x, u + a, m) := by rfl
@[simp] lemma flowXc_apply (a t x u m : ℝ) :
    flowXc a (t, x, u, m) = (t, x + a * t, u - a * x - a ^ 2 * t / 2, m) := by rfl
@[simp] lemma flowYc4_apply (a t x u m : ℝ) :
    flowYc4 a (t, x, u, m) = (Real.exp (2 * a) * t, Real.exp a * x, u, Real.exp (-a) * m) := by rfl
@[simp] lemma flowXc5_apply (ε a t x u m : ℝ) :
    flowXc5 ε a (t, x, u, m) = (t / (1 - a * t), x / (1 - a * t),
      u - a * x ^ 2 / (2 * (1 - a * t)) - ε * Real.log (1 - a * t), (1 - a * t) * m) := by rfl

/-- Induced action of `flowX1` on a field `g(t, x)`: `ḡ(t̄, x̄) = g(t̄ - a, x̄)`. -/
def actX1 (a : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := g (q.1 - a, q.2)
/-- Induced action of `flowX2` on a field `g(t, x)`: `ḡ(t̄, x̄) = g(t̄, x̄ - a)`. -/
def actX2 (a : ℝ) (g : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := g (q.1, q.2 - a)
/-- Induced action of `flowX3` on `u(t, x)`: `ū(t̄, x̄) = u(t̄, x̄) + a`. -/
def actX3U (a : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := u q + a
/-- Induced action of `flowXc` on `u(t, x)`: `ū(t̄, x̄) = u(t̄, x̄ - a t̄) - a x̄ + a² t̄ / 2`. -/
noncomputable def actXcU (a : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  u (q.1, q.2 - a * q.1) - a * q.2 + a ^ 2 * q.1 / 2
/-- Induced action of `flowXc` on `m(t, x)`: `m̄(t̄, x̄) = m(t̄, x̄ - a t̄)`. -/
def actXcM (a : ℝ) (m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := m (q.1, q.2 - a * q.1)
/-- Induced action of `flowYc4` on `u(t, x)`: `ū(t̄, x̄) = u(e^{-2a} t̄, e^{-a} x̄)`. -/
noncomputable def actYc4U (a : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  u (Real.exp (-2 * a) * q.1, Real.exp (-a) * q.2)
/-- Induced action of `flowYc4` on `m(t, x)`: `m̄(t̄, x̄) = e^{-a} m(e^{-2a} t̄, e^{-a} x̄)`. -/
noncomputable def actYc4M (a : ℝ) (m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-a) * m (Real.exp (-2 * a) * q.1, Real.exp (-a) * q.2)
/-- Induced action of `flowXc5` on `u(t, x)` for `1 + a t̄ > 0`. -/
noncomputable def actXc5U (ε a : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  u (q.1 / (1 + a * q.1), q.2 / (1 + a * q.1)) -
    a * q.2 ^ 2 / (2 * (1 + a * q.1)) + ε * Real.log (1 + a * q.1)
/-- Induced action of `flowXc5` on `m(t, x)` for `1 + a t̄ > 0`. -/
noncomputable def actXc5M (a : ℝ) (m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  m (q.1 / (1 + a * q.1), q.2 / (1 + a * q.1)) / (1 + a * q.1)

@[simp] lemma actX1_apply (a g q) : actX1 a g q = g (q.1 - a, q.2) := by rfl
@[simp] lemma actX2_apply (a g q) : actX2 a g q = g (q.1, q.2 - a) := by rfl
@[simp] lemma actX3U_apply (a u q) : actX3U a u q = u q + a := by rfl
@[simp] lemma actXcU_apply (a u q) :
    actXcU a u q = u (q.1, q.2 - a * q.1) - a * q.2 + a ^ 2 * q.1 / 2 := by rfl
@[simp] lemma actXcM_apply (a m q) : actXcM a m q = m (q.1, q.2 - a * q.1) := by rfl
@[simp] lemma actYc4U_apply (a u q) :
    actYc4U a u q = u (Real.exp (-2 * a) * q.1, Real.exp (-a) * q.2) := by rfl
@[simp] lemma actYc4M_apply (a m q) :
    actYc4M a m q = Real.exp (-a) * m (Real.exp (-2 * a) * q.1, Real.exp (-a) * q.2) := by rfl
@[simp] lemma actXc5U_apply (ε a u q) :
    actXc5U ε a u q = u (q.1 / (1 + a * q.1), q.2 / (1 + a * q.1)) -
      a * q.2 ^ 2 / (2 * (1 + a * q.1)) + ε * Real.log (1 + a * q.1) := by rfl
@[simp] lemma actXc5M_apply (a m q) :
    actXc5M a m q = m (q.1 / (1 + a * q.1), q.2 / (1 + a * q.1)) / (1 + a * q.1) := by rfl

/-! #### Initial Conditions, Lie ODEs, and Group Composition Laws -/

/-- `flowX1` satisfies the identity initial condition at `a = 0`. -/
theorem flowX1_zero (p : ℝ × ℝ × ℝ × ℝ) : flowX1 0 p = p := by rcases p with ⟨t, x, u, m⟩; simp
/-- `flowX2` satisfies the identity initial condition at `a = 0`. -/
theorem flowX2_zero (p : ℝ × ℝ × ℝ × ℝ) : flowX2 0 p = p := by rcases p with ⟨t, x, u, m⟩; simp
/-- `flowX3` satisfies the identity initial condition at `a = 0`. -/
theorem flowX3_zero (p : ℝ × ℝ × ℝ × ℝ) : flowX3 0 p = p := by rcases p with ⟨t, x, u, m⟩; simp
/-- `flowXc` satisfies the identity initial condition at `a = 0`. -/
theorem flowXc_zero (p : ℝ × ℝ × ℝ × ℝ) : flowXc 0 p = p := by rcases p with ⟨t, x, u, m⟩; simp
/-- `flowYc4` satisfies the identity initial condition at `a = 0`. -/
theorem flowYc4_zero (p : ℝ × ℝ × ℝ × ℝ) : flowYc4 0 p = p := by rcases p with ⟨t, x, u, m⟩; simp
/-- `flowXc5` satisfies the identity initial condition at `a = 0`. -/
theorem flowXc5_zero (ε : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : flowXc5 ε 0 p = p := by
  rcases p with ⟨t, x, u, m⟩; simp

/-- `flowX1` solves the Lie ODE system for `genX1`. -/
theorem flowX1_hasDerivAt (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    HasDerivAt (fun s ↦ (flowX1 s p).1) (genX1.ξt (flowX1 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX1 s p).2.1) (genX1.ξx (flowX1 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX1 s p).2.2.1) (genX1.ηu (flowX1 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX1 s p).2.2.2) (genX1.ηm (flowX1 a p)) a := by
  rcases p with ⟨t, x, u, m⟩
  exact ⟨by simpa using (hasDerivAt_id a).const_add t, by simpa using hasDerivAt_const a x,
    by simpa using hasDerivAt_const a u, by simpa using hasDerivAt_const a m⟩

/-- `flowX2` solves the Lie ODE system for `genX2`. -/
theorem flowX2_hasDerivAt (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    HasDerivAt (fun s ↦ (flowX2 s p).1) (genX2.ξt (flowX2 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX2 s p).2.1) (genX2.ξx (flowX2 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX2 s p).2.2.1) (genX2.ηu (flowX2 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX2 s p).2.2.2) (genX2.ηm (flowX2 a p)) a := by
  rcases p with ⟨t, x, u, m⟩
  exact ⟨by simpa using hasDerivAt_const a t, by simpa using (hasDerivAt_id a).const_add x,
    by simpa using hasDerivAt_const a u, by simpa using hasDerivAt_const a m⟩

/-- `flowX3` solves the Lie ODE system for `genX3`. -/
theorem flowX3_hasDerivAt (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    HasDerivAt (fun s ↦ (flowX3 s p).1) (genX3.ξt (flowX3 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX3 s p).2.1) (genX3.ξx (flowX3 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX3 s p).2.2.1) (genX3.ηu (flowX3 a p)) a ∧
    HasDerivAt (fun s ↦ (flowX3 s p).2.2.2) (genX3.ηm (flowX3 a p)) a := by
  rcases p with ⟨t, x, u, m⟩
  exact ⟨by simpa using hasDerivAt_const a t, by simpa using hasDerivAt_const a x,
    by simpa using (hasDerivAt_id a).const_add u, by simpa using hasDerivAt_const a m⟩

/-- `flowXc` solves the Lie ODE system for `genXc`. -/
theorem flowXc_hasDerivAt (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    HasDerivAt (fun s ↦ (flowXc s p).1) (genXc.ξt (flowXc a p)) a ∧
    HasDerivAt (fun s ↦ (flowXc s p).2.1) (genXc.ξx (flowXc a p)) a ∧
    HasDerivAt (fun s ↦ (flowXc s p).2.2.1) (genXc.ηu (flowXc a p)) a ∧
    HasDerivAt (fun s ↦ (flowXc s p).2.2.2) (genXc.ηm (flowXc a p)) a := by
  rcases p with ⟨t, x, u, m⟩
  refine ⟨by simpa using hasDerivAt_const a t,
    by simpa [flowXc_apply, genXc_ξx] using ((hasDerivAt_id a).mul_const t).const_add x,
    (((hasDerivAt_const a u).sub ((hasDerivAt_id a).mul_const x)).sub
      (((hasDerivAt_pow 2 a).mul_const t).div_const 2)).congr_deriv
      (by simp only [flowXc_apply, genXc_ηu]; norm_num; ring),
    by simpa using hasDerivAt_const a m⟩

/-- `flowYc4` solves the Lie ODE system for `genXc4`. -/
theorem flowYc4_hasDerivAt (a : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    HasDerivAt (fun s ↦ (flowYc4 s p).1) (genXc4.ξt (flowYc4 a p)) a ∧
    HasDerivAt (fun s ↦ (flowYc4 s p).2.1) (genXc4.ξx (flowYc4 a p)) a ∧
    HasDerivAt (fun s ↦ (flowYc4 s p).2.2.1) (genXc4.ηu (flowYc4 a p)) a ∧
    HasDerivAt (fun s ↦ (flowYc4 s p).2.2.2) (genXc4.ηm (flowYc4 a p)) a := by
  rcases p with ⟨t, x, u, m⟩
  exact ⟨(((Real.hasDerivAt_exp (2 * a)).comp a (hasDerivAt_const_mul 2 a)).mul_const
      t).congr_deriv (by simp only [flowYc4_apply, genXc4_ξt]; ring),
    by simpa [flowYc4_apply, genXc4_ξx] using (Real.hasDerivAt_exp a).mul_const x,
    by simpa using hasDerivAt_const a u,
    (((Real.hasDerivAt_exp (-a)).comp a (hasDerivAt_id a).neg).mul_const m).congr_deriv
      (by simp only [flowYc4_apply, genXc4_ηm]; ring)⟩

/-- `flowXc5` solves the Lie ODE system for `genXc5 ε` wherever `1 - a * t > 0`. -/
theorem flowXc5_hasDerivAt {ε a : ℝ} {p : ℝ × ℝ × ℝ × ℝ} (hpos : 0 < 1 - a * p.1) :
    HasDerivAt (fun s ↦ (flowXc5 ε s p).1) ((genXc5 ε).ξt (flowXc5 ε a p)) a ∧
    HasDerivAt (fun s ↦ (flowXc5 ε s p).2.1) ((genXc5 ε).ξx (flowXc5 ε a p)) a ∧
    HasDerivAt (fun s ↦ (flowXc5 ε s p).2.2.1) ((genXc5 ε).ηu (flowXc5 ε a p)) a ∧
    HasDerivAt (fun s ↦ (flowXc5 ε s p).2.2.2) ((genXc5 ε).ηm (flowXc5 ε a p)) a := by
  rcases p with ⟨t, x, u, m⟩
  change 0 < 1 - a * t at hpos
  have hne : 1 - a * t ≠ 0 := ne_of_gt hpos
  have hD : HasDerivAt (fun s : ℝ ↦ 1 - s * t) (-t) a :=
    ((hasDerivAt_const a (1 : ℝ)).sub ((hasDerivAt_id a).mul_const t)).congr_deriv (by ring)
  have h2D : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s * t)) (-2 * t) a :=
    (hD.const_mul 2).congr_deriv (by ring)
  refine ⟨((hasDerivAt_const a t).div hD hne).congr_deriv
      (by simp only [flowXc5_apply, genXc5_ξt]; field_simp [hne]; ring),
    ((hasDerivAt_const a x).div hD hne).congr_deriv
      (by simp only [flowXc5_apply, genXc5_ξx]; field_simp [hne]; ring),
    (((hasDerivAt_const a u).sub (((hasDerivAt_id a).mul_const (x ^ 2)).div h2D
      (mul_ne_zero two_ne_zero hne))).sub ((hD.log hne).const_mul ε)).congr_deriv
      (by simp only [flowXc5_apply, genXc5_ηu, id_eq]; field_simp [hne]; ring),
    (hD.mul_const m).congr_deriv (by
      simp only [flowXc5_apply, genXc5_ηm]
      rw [neg_mul, neg_mul, ← mul_assoc, div_mul_cancel₀ _ hne])⟩

/-- One-parameter group composition law for `flowX1`. -/
theorem flowX1_comp (a b : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : flowX1 b (flowX1 a p) = flowX1 (a + b) p := by
  rcases p with ⟨t, x, u, m⟩; simp only [flowX1_apply]; ring_nf
/-- One-parameter group composition law for `flowX2`. -/
theorem flowX2_comp (a b : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : flowX2 b (flowX2 a p) = flowX2 (a + b) p := by
  rcases p with ⟨t, x, u, m⟩; simp only [flowX2_apply]; ring_nf
/-- One-parameter group composition law for `flowX3`. -/
theorem flowX3_comp (a b : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : flowX3 b (flowX3 a p) = flowX3 (a + b) p := by
  rcases p with ⟨t, x, u, m⟩; simp only [flowX3_apply]; ring_nf
/-- One-parameter group composition law for `flowXc`. -/
theorem flowXc_comp (a b : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : flowXc b (flowXc a p) = flowXc (a + b) p := by
  rcases p with ⟨t, x, u, m⟩
  simp only [flowXc_apply, Prod.mk.injEq, true_and, and_true]; exact ⟨by ring, by ring⟩
/-- One-parameter group composition law for `flowYc4`. -/
theorem flowYc4_comp (a b : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    flowYc4 b (flowYc4 a p) = flowYc4 (a + b) p := by
  rcases p with ⟨t, x, u, m⟩; simp only [flowYc4_apply, Prod.mk.injEq]
  exact ⟨by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring,
    by rw [← mul_assoc, ← Real.exp_add, add_comm], trivial,
    by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring⟩

/-- Local one-parameter group composition law for `flowXc5` when `1 - a * t > 0` and
`1 - (a + b) * t > 0`. -/
theorem flowXc5_comp {ε a b : ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (ha : 0 < 1 - a * p.1) (hab : 0 < 1 - (a + b) * p.1) :
    flowXc5 ε b (flowXc5 ε a p) = flowXc5 ε (a + b) p := by
  rcases p with ⟨t, x, u, m⟩
  change 0 < 1 - a * t at ha; change 0 < 1 - (a + b) * t at hab
  have ha0 : 1 - a * t ≠ 0 := ne_of_gt ha; have hab0 : 1 - (a + b) * t ≠ 0 := ne_of_gt hab
  have h1b : 1 - b * (t / (1 - a * t)) = (1 - (a + b) * t) / (1 - a * t) := by
    rw [eq_div_iff ha0, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ ha0]; ring
  simp only [flowXc5_apply, h1b, Prod.mk.injEq]
  refine ⟨div_div_div_cancel_right₀ ha0 t _, div_div_div_cancel_right₀ ha0 x _, ?_, ?_⟩
  · rw [Real.log_div hab0 ha0]
    have hterm : b * (x / (1 - a * t)) ^ 2 / (2 * ((1 - (a + b) * t) / (1 - a * t))) =
        b * x ^ 2 / (2 * (1 - a * t) * (1 - (a + b) * t)) := by
      rw [div_pow, mul_div_assoc', mul_div_assoc', div_div_div_eq]; field_simp [ha0, hab0]
    have hden : 2 * (1 - a * t) * (1 - (a + b) * t) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero ha0) hab0
    have hq : b * (x / (1 - a * t)) ^ 2 / (2 * ((1 - (a + b) * t) / (1 - a * t))) +
        a * x ^ 2 / (2 * (1 - a * t)) = (a + b) * x ^ 2 / (2 * (1 - (a + b) * t)) := by
      rw [hterm]; apply mul_right_cancel₀ hden; rw [add_mul, div_mul_cancel₀ _ hden]
      have h2 : a * x ^ 2 / (2 * (1 - a * t)) * (2 * (1 - a * t) * (1 - (a + b) * t)) =
          a * x ^ 2 * (1 - (a + b) * t) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero ha0)]
      have h3 : (a + b) * x ^ 2 / (2 * (1 - (a + b) * t)) *
            (2 * (1 - a * t) * (1 - (a + b) * t)) = (a + b) * x ^ 2 * (1 - a * t) := by
        rw [show 2 * (1 - a * t) * (1 - (a + b) * t) =
          (2 * (1 - (a + b) * t)) * (1 - a * t) by ring,
          ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hab0)]
      rw [h2, h3]; ring
    linarith
  · rw [← mul_assoc, div_mul_cancel₀ _ ha0]

/-- Graph compatibility of `actXc5U` and `actXc5M` with `flowXc5`. -/
theorem flowXc5_graph_compat {ε a t x : ℝ} {u m : ℝ × ℝ → ℝ} (hpos : 0 < 1 - a * t) :
    let q' : ℝ × ℝ := (t / (1 - a * t), x / (1 - a * t))
    0 < 1 + a * q'.1 ∧
      actXc5U ε a u q' = (flowXc5 ε a (t, x, u (t, x), m (t, x))).2.2.1 ∧
      actXc5M a m q' = (flowXc5 ε a (t, x, u (t, x), m (t, x))).2.2.2 := by
  have hne : 1 - a * t ≠ 0 := ne_of_gt hpos
  have hinv : 1 + a * (t / (1 - a * t)) = (1 - a * t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hne]; ring
  have hq1 : t / (1 - a * t) / (1 - a * t)⁻¹ = t := by rw [div_inv_eq_mul, div_mul_cancel₀ _ hne]
  have hq2 : x / (1 - a * t) / (1 - a * t)⁻¹ = x := by rw [div_inv_eq_mul, div_mul_cancel₀ _ hne]
  refine ⟨by dsimp only; rw [hinv]; exact inv_pos.mpr hpos, ?_, ?_⟩
  · rw [actXc5U_apply, flowXc5_apply, hinv, hq1, hq2, Real.log_inv]
    have hq : a * (x / (1 - a * t)) ^ 2 / (2 * (1 - a * t)⁻¹) =
        a * x ^ 2 / (2 * (1 - a * t)) := by
      rw [div_pow, div_eq_mul_inv (a * _), mul_inv, inv_inv]; field_simp [hne]
    rw [hq]; ring
  · rw [actXc5M_apply, flowXc5_apply, hinv, hq1, hq2, div_inv_eq_mul, mul_comm]

/-! #### PDE Solution Invariance Under All Six Finite Group Flows -/

/-- Time translation `flowX1` maps classical `C^2` MFG solutions to MFG solutions for arbitrary
`H` and `f`. -/
theorem flowX1_preserves_mfg {ε a : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hSol : IsMfgSolution ε H f U I_H I_f u m) :
    IsMfgSolution ε H f ((fun q : ℝ × ℝ ↦ (q.1 - a, q.2)) ⁻¹' U) I_H I_f
      (actX1 a u) (actX1 a m) := by
  rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
  have hmap : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 - a, q.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  refine isMfgSolution_iff.mpr
    ⟨hu.comp hmap.contDiffOn (Set.mapsTo_preimage _ U),
     hm.comp hmap.contDiffOn (Set.mapsTo_preimage _ U), fun ⟨t, x⟩ hq ↦ ?_⟩
  rcases hEq (t - a, x) hq with ⟨hIH, hIf, hF1, hF2⟩
  have hpt : ∀ g, pt (actX1 a g) (t, x) = pt g (t - a, x) := fun g ↦ by
    simp only [pt_apply, actX1_apply]; exact deriv_comp_sub_const (fun s ↦ g (s, x)) a t
  have hpx_all : ∀ g x', px (actX1 a g) (t, x') = px g (t - a, x') := fun g x' ↦ by
    simp only [px_apply, actX1_apply]
  have hpxx : ∀ g, pxx (actX1 a g) (t, x) = pxx g (t - a, x) := fun g ↦ by
    rw [pxx_apply, pxx_apply, px_apply, px_apply, funext (hpx_all g)]
  refine ⟨by rw [hpx_all]; exact hIH, hIf, ?_, ?_⟩
  · simp only [mfgF1_apply, actX1_apply, hpt, hpx_all, hpxx] at hF1 ⊢; exact hF1
  · simp only [mfgF2_apply, actX1_apply, hpt, hpx_all, hpxx] at hF2 ⊢; exact hF2

/-- Space translation `flowX2` maps classical `C^2` MFG solutions to MFG solutions for arbitrary
`H` and `f`. -/
theorem flowX2_preserves_mfg {ε a : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hSol : IsMfgSolution ε H f U I_H I_f u m) :
    IsMfgSolution ε H f ((fun q : ℝ × ℝ ↦ (q.1, q.2 - a)) ⁻¹' U) I_H I_f
      (actX2 a u) (actX2 a m) := by
  rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
  have hmap : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, q.2 - a)) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  refine isMfgSolution_iff.mpr
    ⟨hu.comp hmap.contDiffOn (Set.mapsTo_preimage _ U),
     hm.comp hmap.contDiffOn (Set.mapsTo_preimage _ U), fun ⟨t, x⟩ hq ↦ ?_⟩
  rcases hEq (t, x - a) hq with ⟨hIH, hIf, hF1, hF2⟩
  have hpt : ∀ g, pt (actX2 a g) (t, x) = pt g (t, x - a) := fun g ↦ by
    simp only [pt_apply, actX2_apply]
  have hpx_all : ∀ g x', px (actX2 a g) (t, x') = px g (t, x' - a) := fun g x' ↦ by
    simp only [px_apply, actX2_apply]; exact deriv_comp_sub_const (fun s ↦ g (t, s)) a x'
  have hpxx : ∀ g, pxx (actX2 a g) (t, x) = pxx g (t, x - a) := fun g ↦ by
    rw [pxx_apply, pxx_apply, px_apply, px_apply, funext (hpx_all g)]
    exact deriv_comp_sub_const (fun s ↦ px g (t, s)) a x
  refine ⟨by rw [hpx_all]; exact hIH, hIf, ?_, ?_⟩
  · simp only [mfgF1_apply, actX2_apply, hpt, hpx_all, hpxx] at hF1 ⊢; exact hF1
  · simp only [mfgF2_apply, actX2_apply, hpt, hpx_all, hpxx] at hF2 ⊢; exact hF2

/-- Value-function shift `flowX3` maps classical `C^2` MFG solutions to MFG solutions for
arbitrary `H` and `f`. -/
theorem flowX3_preserves_mfg {ε a : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hSol : IsMfgSolution ε H f U I_H I_f u m) :
    IsMfgSolution ε H f U I_H I_f (actX3U a u) m := by
  rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
  refine isMfgSolution_iff.mpr ⟨hu.add contDiffOn_const, hm, fun ⟨t, x⟩ hq ↦ ?_⟩
  rcases hEq (t, x) hq with ⟨hIH, hIf, hF1, hF2⟩
  have hpt : pt (actX3U a u) (t, x) = pt u (t, x) := by
    rw [pt_apply, pt_apply]; exact deriv_add_const a
  have hpx_all : ∀ x', px (actX3U a u) (t, x') = px u (t, x') := fun x' ↦ by
    rw [px_apply, px_apply]; exact deriv_add_const a
  have hpxx : pxx (actX3U a u) (t, x) = pxx u (t, x) := by
    rw [pxx_apply, pxx_apply, px_apply, px_apply, funext hpx_all]
  refine ⟨by rw [hpx_all]; exact hIH, hIf, ?_, ?_⟩
  · simp only [mfgF1_apply, hpt, hpx_all, hpxx] at hF1 ⊢; exact hF1
  · simp only [mfgF2_apply, hpx_all, hpxx] at hF2 ⊢; exact hF2

/-- Galilean boost `flowXc` maps classical `C^2` solutions of the quadratic MFG system
(`H(z) = z² / 2`, arbitrary `f`) to solutions on the sheared domain. -/
theorem flowXc_preserves_mfg {ε a : ℝ} {f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hU : IsOpen U)
    (hSol : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) f U I_H I_f u m) :
    IsMfgSolution ε (fun z ↦ z ^ 2 / 2) f
      ((fun q : ℝ × ℝ ↦ (q.1, q.2 - a * q.1)) ⁻¹' U) Set.univ I_f (actXcU a u) (actXcM a m) := by
  have hSolUniv : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) f U Set.univ I_f u m := by
    rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
    exact isMfgSolution_iff.mpr ⟨hu, hm, fun q hq ↦
      ⟨Set.mem_univ _, (hEq q hq).2.1, (hEq q hq).2.2.1, (hEq q hq).2.2.2⟩⟩
  have h3 := equivTrans3_preserves_mfg (h1 := a) hU isOpen_univ
    ((differentiable_id.pow 2).div_const 2).differentiableOn hSolUniv
  have hU3 : IsOpen ((fun q : ℝ × ℝ ↦ (q.1, q.2 - a * q.1)) ⁻¹' U) :=
    hU.preimage (continuous_fst.prodMk (continuous_snd.sub (continuous_const.mul continuous_fst)))
  have h2 := equivTrans2_preserves_mfg (B := a ^ 2 / 2) hU3
    (equivTrans1_preserves_mfg (A := -a) hU3 h3)
  rw [show (fun z : ℝ ↦ (z - -a) ^ 2 / 2 - a * (z - -a) + a ^ 2 / 2) = fun z ↦ z ^ 2 / 2 from
      funext fun z ↦ by ring,
    show equivTrans2 (a ^ 2 / 2) (equivTrans1 (-a) (equivTrans3 a u)) = actXcU a u from
      funext fun q ↦ by
        rw [equivTrans2_apply, equivTrans1_apply, equivTrans3_apply, actXcU_apply]; ring,
    show equivTrans3 a m = actXcM a m from funext fun q ↦ by
      rw [equivTrans3_apply, actXcM_apply]] at h2
  simpa only [Set.preimage_univ] using h2

/-- Scaling transformation `flowYc4` maps classical `C^2` solutions of the quadratic-Hamiltonian,
quadratic-coupling MFG system (`H(z) = z² / 2`, `f(m) = α m²`) to solutions. -/
theorem flowYc4_preserves_mfg {ε α a : ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ}
    (hSol : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun y ↦ α * y ^ 2) U I_H I_f u m) :
    IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun y ↦ α * y ^ 2)
      ((fun q : ℝ × ℝ ↦ (Real.exp (-2 * a) * q.1, Real.exp (-a) * q.2)) ⁻¹' U)
      ((fun z ↦ Real.exp a * z) ⁻¹' I_H) ((fun y ↦ Real.exp a * y) ⁻¹' I_f)
      (actYc4U a u) (actYc4M a m) := by
  have h4 := equivTrans4_preserves_mfg
    (C1 := Real.exp (2 * a)) (C2 := Real.exp a) (C3 := 1) (C4 := Real.exp (-a))
    (Real.exp_ne_zero _) (Real.exp_ne_zero _) one_ne_zero (Real.exp_ne_zero _) hSol
  have h2a : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [show (Real.exp a ^ 2 / Real.exp (2 * a)) * ε = ε by
      rw [h2a, div_self (pow_ne_zero 2 (Real.exp_ne_zero _)), one_mul],
    show (fun z : ℝ ↦ 1 / Real.exp (2 * a) * ((Real.exp a / 1 * z) ^ 2 / 2)) = fun z ↦ z ^ 2 / 2
      from funext fun z ↦ by rw [div_one, mul_pow, h2a]; field_simp [Real.exp_ne_zero a],
    show (fun y : ℝ ↦ 1 / Real.exp (2 * a) * (α * (y / Real.exp (-a)) ^ 2)) = fun y ↦ α * y ^ 2
      from funext fun y ↦ by
        rw [Real.exp_neg, div_inv_eq_mul, mul_pow, h2a]; field_simp [Real.exp_ne_zero a],
    show (fun q : ℝ × ℝ ↦ (q.1 / Real.exp (2 * a), q.2 / Real.exp a)) =
      fun q ↦ (Real.exp (-2 * a) * q.1, Real.exp (-a) * q.2) from funext fun _ ↦ by
        rw [div_eq_inv_mul, div_eq_inv_mul, ← Real.exp_neg, ← Real.exp_neg, neg_mul],
    show (fun z : ℝ ↦ Real.exp a / 1 * z) = fun z ↦ Real.exp a * z from
      funext fun z ↦ by rw [div_one],
    show (fun y : ℝ ↦ y / Real.exp (-a)) = fun y ↦ Real.exp a * y from funext fun _ ↦ by
      rw [Real.exp_neg, div_inv_eq_mul, mul_comm],
    show equivTrans4 (Real.exp (2 * a)) (Real.exp a) 1 u = actYc4U a u from funext fun _ ↦ by
      simp only [equivTrans4_apply, actYc4U_apply, one_mul, div_eq_inv_mul, ← Real.exp_neg,
        neg_mul],
    show equivTrans4M (Real.exp (2 * a)) (Real.exp a) (Real.exp (-a)) m = actYc4M a m from
      funext fun _ ↦ by
        simp only [equivTrans4M_apply, actYc4M_apply, div_eq_inv_mul, ← Real.exp_neg,
          neg_mul]] at h4
  exact h4

/-- `flowYc4` preserves the spatial integral `∫ m dx` (probability normalization). -/
theorem flowYc4_preserves_integral (a t : ℝ) (m : ℝ × ℝ → ℝ) :
    (∫ x : ℝ, actYc4M a m (t, x)) = ∫ x : ℝ, m (Real.exp (-2 * a) * t, x) := by
  have hM : equivTrans4M (Real.exp (2 * a)) (Real.exp a) (Real.exp (-a)) m = actYc4M a m :=
    funext fun q ↦ by
      simp only [equivTrans4M_apply, actYc4M_apply, div_eq_inv_mul, ← Real.exp_neg, neg_mul]
  rw [← hM, equivTrans4_preserves_integral (Real.exp_pos a)
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]),
    div_eq_inv_mul, ← Real.exp_neg, neg_mul]

private lemma deriv_div_const_comp (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun s : ℝ ↦ f (s / c)) x = c⁻¹ * deriv f (x / c) := by
  rw [show (fun s : ℝ ↦ f (s / c)) = fun s ↦ f (c⁻¹ * s) from funext fun _ ↦ by rw [div_eq_inv_mul],
    deriv_comp_mul_left (f := f) (c := c⁻¹) (x := x), smul_eq_mul, div_eq_inv_mul]

private lemma proj_derivs {a t x : ℝ} {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (hpos : 0 < 1 + a * t)
    (hq : (t / (1 + a * t), x / (1 + a * t)) ∈ U) :
    let s := 1 + a * t
    let q' := (t / s, x / s)
    pt (fun r : ℝ × ℝ ↦ g (r.1 / (1 + a * r.1), r.2 / (1 + a * r.1))) (t, x) =
      (1 / s ^ 2) * pt g q' - (a * x / s ^ 2) * px g q' ∧
    px (fun r : ℝ × ℝ ↦ g (r.1 / (1 + a * r.1), r.2 / (1 + a * r.1))) (t, x) =
      (1 / s) * px g q' ∧
    pxx (fun r : ℝ × ℝ ↦ g (r.1 / (1 + a * r.1), r.2 / (1 + a * r.1))) (t, x) =
      (1 / s ^ 2) * pxx g q' := by
  set s : ℝ := 1 + a * t
  set q' : ℝ × ℝ := (t / s, x / s)
  have hs0 : s ≠ 0 := ne_of_gt hpos
  have hdiff : DifferentiableAt ℝ g q' :=
    (hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hpt : pt (fun r : ℝ × ℝ ↦ g (r.1 / (1 + a * r.1), r.2 / (1 + a * r.1))) (t, x) =
      (1 / s ^ 2) * pt g q' - (a * x / s ^ 2) * px g q' := by
    have hD : HasDerivAt (fun t' : ℝ ↦ 1 + a * t') a t := hasDerivAt_const_add_mul 1 a t
    have h1 : HasDerivAt (fun t' : ℝ ↦ t' / (1 + a * t')) (1 / s ^ 2) t :=
      ((hasDerivAt_id t).div hD hs0).congr_deriv
        (by change (1 * s - t * a) / s ^ 2 = 1 / s ^ 2; dsimp only [s]; ring)
    have h2 : HasDerivAt (fun t' : ℝ ↦ x / (1 + a * t')) (-(a * x / s ^ 2)) t :=
      ((hasDerivAt_const t x).div hD hs0).congr_deriv
        (by change (0 * s - x * a) / s ^ 2 = -(a * x / s ^ 2); ring)
    have hpair : HasDerivAt (fun t' : ℝ ↦ (t' / (1 + a * t'), x / (1 + a * t')))
        (1 / s ^ 2, -(a * x / s ^ 2)) t := h1.prodMk h2
    have hcomp : deriv (fun t' : ℝ ↦ g (t' / (1 + a * t'), x / (1 + a * t'))) t =
        fderiv ℝ g q' (1 / s ^ 2, -(a * x / s ^ 2)) :=
      (hdiff.hasFDerivAt.comp_hasDerivAt t hpair).deriv
    have hvec : (1 / s ^ 2, -(a * x / s ^ 2)) =
        (1 / s ^ 2) • ((1 : ℝ), (0 : ℝ)) + (-(a * x / s ^ 2)) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [pt_apply]; dsimp only
    rw [hcomp, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← pt_eq_fderiv hdiff, ← px_eq_fderiv hdiff]; ring
  have hpx_all : ∀ x' : ℝ,
      px (fun r : ℝ × ℝ ↦ g (r.1 / (1 + a * r.1), r.2 / (1 + a * r.1))) (t, x') =
        (1 / s) * px g (t / s, x' / s) := fun x' ↦ by
    rw [px_apply, px_apply, deriv_div_const_comp (fun y ↦ g (t / s, y)) s x', one_div]
  have hpxx : pxx (fun r : ℝ × ℝ ↦ g (r.1 / (1 + a * r.1), r.2 / (1 + a * r.1))) (t, x) =
      (1 / s ^ 2) * pxx g q' := by
    rw [pxx_apply, pxx_apply, px_apply, px_apply, funext hpx_all, deriv_const_mul_field,
      deriv_div_const_comp (fun y ↦ px g (t / s, y)) s x]; field_simp [hs0]
  exact ⟨hpt, hpx_all x, hpxx⟩

/-- Projective transformation `flowXc5` maps classical `C^2` solutions of the
quadratic-Hamiltonian, quadratic-coupling MFG system (`H(z) = z² / 2`, `f(m) = α m²`) to solutions
on `{q | 0 < 1 + a q.1} ∩ Φ_a⁻¹(U)`. -/
theorem flowXc5_preserves_mfg {ε α a : ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hU : IsOpen U)
    (hSol : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun y ↦ α * y ^ 2) U I_H I_f u m) :
    IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun y ↦ α * y ^ 2)
      ({q : ℝ × ℝ | 0 < 1 + a * q.1} ∩
        ((fun q : ℝ × ℝ ↦ (q.1 / (1 + a * q.1), q.2 / (1 + a * q.1))) ⁻¹' U))
      Set.univ Set.univ (actXc5U ε a u) (actXc5M a m) := by
  rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
  set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < 1 + a * q.1} ∩
    ((fun q : ℝ × ℝ ↦ (q.1 / (1 + a * q.1), q.2 / (1 + a * q.1))) ⁻¹' U)
  have hD_c : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ 1 + a * q.1) S :=
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)
  have hD_ne : ∀ q ∈ S, 1 + a * q.1 ≠ 0 := fun q hq ↦ ne_of_gt hq.1
  have hmap_c : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 / (1 + a * q.1), q.2 / (1 + a * q.1))) S :=
    (contDiffOn_fst.div hD_c hD_ne).prodMk (contDiffOn_snd.div hD_c hD_ne)
  have hu_c : ContDiffOn ℝ 2 (actXc5U ε a u) S :=
    ((hu.comp hmap_c fun _ hq ↦ hq.2).sub ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div
      (contDiffOn_const.mul hD_c) fun q hq ↦ mul_ne_zero two_ne_zero (hD_ne q hq))).add
      (contDiffOn_const.mul (hD_c.log hD_ne))
  refine isMfgSolution_iff.mpr
    ⟨hu_c, (hm.comp hmap_c fun _ hq ↦ hq.2).div hD_c hD_ne, fun ⟨t, x⟩ hq ↦ ?_⟩
  rcases hq with ⟨hpos, hqU⟩
  set s : ℝ := 1 + a * t
  set q' : ℝ × ℝ := (t / s, x / s)
  have hs0 : s ≠ 0 := ne_of_gt hpos
  rcases hEq q' hqU with ⟨_, _, hF1, hF2⟩
  rw [mfgF1_apply] at hF1
  rw [mfgF2_apply, deriv2_quad_half, deriv_quad_half] at hF2
  rcases proj_derivs (a := a) hU hu hpos hqU with ⟨hptu0, _, _⟩
  rcases proj_derivs (a := a) hU hm hpos hqU with ⟨hptm0, _, _⟩
  have hD : HasDerivAt (fun t' : ℝ ↦ 1 + a * t') a t := hasDerivAt_const_add_mul 1 a t
  have hγd : DifferentiableAt ℝ (fun t' : ℝ ↦ (t' / (1 + a * t'), x / (1 + a * t'))) t :=
    ((hasDerivAt_id t).div hD hs0).differentiableAt.prodMk
      ((hasDerivAt_const t x).div hD hs0).differentiableAt
  have hdiffU : DifferentiableAt ℝ (fun t' : ℝ ↦ u (t' / (1 + a * t'), x / (1 + a * t'))) t :=
    ((hu.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).comp t hγd
  have hdiffM : DifferentiableAt ℝ (fun t' : ℝ ↦ m (t' / (1 + a * t'), x / (1 + a * t'))) t :=
    ((hm.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)).comp t hγd
  have hptu : pt (actXc5U ε a u) (t, x) =
      (1 / s ^ 2) * pt u q' - (a * x / s ^ 2) * px u q' + a ^ 2 * x ^ 2 / (2 * s ^ 2) +
        ε * a / s := by
    have hq2 : HasDerivAt (fun t' : ℝ ↦ a * x ^ 2 / (2 * (1 + a * t')))
        (-(a ^ 2 * x ^ 2 / (2 * s ^ 2))) t :=
      ((hasDerivAt_const t (a * x ^ 2)).div (hD.const_mul 2)
        (mul_ne_zero two_ne_zero hs0)).congr_deriv (by
          change (0 * (2 * s) - a * x ^ 2 * (2 * a)) / (2 * s) ^ 2 = -(a ^ 2 * x ^ 2 / (2 * s ^ 2))
          field_simp [hs0]; ring)
    have hlog : HasDerivAt (fun t' : ℝ ↦ ε * Real.log (1 + a * t')) (ε * a / s) t :=
      ((hD.log hs0).const_mul ε).congr_deriv (by change ε * (a / s) = ε * a / s; ring)
    rw [pt_apply]
    have hsum := ((hdiffU.hasDerivAt.sub hq2).add hlog).deriv
    rw [← pt_apply (fun r : ℝ × ℝ ↦ u (r.1 / (1 + a * r.1), r.2 / (1 + a * r.1))) t x, hptu0]
      at hsum
    exact hsum.trans (by ring)
  have hpxu_all : ∀ x' : ℝ, (t / s, x' / s) ∈ U →
      px (actXc5U ε a u) (t, x') = (1 / s) * px u (t / s, x' / s) - a * x' / s := fun x' hx' ↦ by
    have hdU : DifferentiableAt ℝ (fun y : ℝ ↦ u (t / s, y / s)) x' :=
      ((hu.contDiffAt (hU.mem_nhds hx')).differentiableAt (by simp)).comp x'
        ((differentiableAt_const _).prodMk (differentiableAt_id.div_const s))
    have hdQ : HasDerivAt (fun y : ℝ ↦ a * y ^ 2 / (2 * s)) (a * x' / s) x' :=
      (((hasDerivAt_pow 2 x').const_mul a).div_const (2 * s)).congr_deriv
        (by norm_num; field_simp [hs0])
    rw [px_apply, show (fun y : ℝ ↦ actXc5U ε a u (t, y)) =
      fun y ↦ u (t / s, y / s) - a * y ^ 2 / (2 * s) + ε * Real.log s from rfl, deriv_add_const]
    exact (hdU.hasDerivAt.sub hdQ).deriv.trans (by
      rw [deriv_div_const_comp (fun y ↦ u (t / s, y)) s x', ← px_apply, one_div])
  have hpxu : px (actXc5U ε a u) (t, x) = (1 / s) * px u q' - a * x / s := hpxu_all x hqU
  have hpxxu : pxx (actXc5U ε a u) (t, x) = (1 / s ^ 2) * pxx u q' - a / s := by
    have hev : (fun x' : ℝ ↦ px (actXc5U ε a u) (t, x')) =ᶠ[nhds x]
        fun x' ↦ (1 / s) * px u (t / s, x' / s) - a * x' / s :=
      Filter.Eventually.mono
        ((continuousAt_const.prodMk (continuousAt_id.div_const s)).preimage_mem_nhds
          (hU.mem_nhds hqU)) hpxu_all
    have hdiff_px : DifferentiableAt ℝ (fun x' : ℝ ↦ (1 / s) * px u (t / s, x' / s)) x :=
      (((contDiffAt_px (m := 1) (hu.contDiffAt (hU.mem_nhds hqU))).differentiableAt
        (by simp)).comp x ((differentiableAt_const _).prodMk
        (differentiableAt_id.div_const s))).const_mul (1 / s)
    rw [pxx_apply, px_apply, hev.deriv_eq]
    exact (hdiff_px.hasDerivAt.sub ((hasDerivAt_const_mul a x).div_const s)).deriv.trans (by
      rw [deriv_const_mul_field, deriv_div_const_comp (fun y ↦ px u (t / s, y)) s x,
        ← px_apply, ← pxx_apply]; change 1 / s * (s⁻¹ * pxx u q') - a / s = _; field_simp [hs0])
  have hptm : pt (actXc5M a m) (t, x) =
      (1 / s ^ 3) * pt m q' - (a * x / s ^ 3) * px m q' - (a / s ^ 2) * m q' := by
    rw [pt_apply]
    have hdiv := (hdiffM.hasDerivAt.div hD hs0).deriv
    rw [← pt_apply (fun r : ℝ × ℝ ↦ m (r.1 / (1 + a * r.1), r.2 / (1 + a * r.1))) t x, hptm0]
      at hdiv
    refine hdiv.trans ?_
    change ((1 / s ^ 2 * pt m q' - a * x / s ^ 2 * px m q') * s - m q' * a) / s ^ 2 = _
    field_simp [hs0]
  have hpxm_all : ∀ x' : ℝ,
      px (actXc5M a m) (t, x') = (1 / s ^ 2) * px m (t / s, x' / s) := fun x' ↦ by
    rw [px_apply, show (fun y : ℝ ↦ actXc5M a m (t, y)) =
      fun y ↦ s⁻¹ * m (t / s, y / s) from funext fun _ ↦ by rw [actXc5M_apply, div_eq_inv_mul],
      deriv_const_mul_field, deriv_div_const_comp (fun y ↦ m (t / s, y)) s x', ← px_apply]
    field_simp [hs0]
  have hpxxm : pxx (actXc5M a m) (t, x) = (1 / s ^ 3) * pxx m q' := by
    rw [pxx_apply, px_apply, funext hpxm_all, deriv_const_mul_field,
      deriv_div_const_comp (fun y ↦ px m (t / s, y)) s x, ← px_apply, ← pxx_apply]
    change 1 / s ^ 2 * (s⁻¹ * pxx m q') = 1 / s ^ 3 * pxx m q'; field_simp [hs0]
  refine ⟨Set.mem_univ _, Set.mem_univ _, ?_, ?_⟩
  · simp only [mfgF1_apply, actXc5M_apply, hptu, hpxu, hpxxu]
    have hid : -((1 / s ^ 2) * pt u q' - (a * x / s ^ 2) * px u q' +
          a ^ 2 * x ^ 2 / (2 * s ^ 2) + ε * a / s) -
        ε * ((1 / s ^ 2) * pxx u q' - a / s) +
        ((1 / s) * px u q' - a * x / s) ^ 2 / 2 - α * (m q' / s) ^ 2 =
      (1 / s ^ 2) * (-pt u q' - ε * pxx u q' + px u q' ^ 2 / 2 - α * m q' ^ 2) := by
      field_simp [hs0]; ring
    change _ = 0
    rw [show m (t / (1 + a * t), x / (1 + a * t)) / (1 + a * t) = m q' / s from rfl,
      hid, hF1, mul_zero]
  · simp only [mfgF2_apply, deriv_quad_half, deriv_id_fun, actXc5M_apply,
      hptm, hpxm_all x, hpxxm, hpxu, hpxxu]
    have hid : (1 / s ^ 3) * pt m q' - (a * x / s ^ 3) * px m q' - (a / s ^ 2) * m q' -
        ε * ((1 / s ^ 3) * pxx m q') -
        (1 / s ^ 2) * px m q' * ((1 / s) * px u q' - a * x / s) -
        (m q' / s) * 1 * ((1 / s ^ 2) * pxx u q' - a / s) =
      (1 / s ^ 3) * (pt m q' - ε * pxx m q' - px m q' * px u q' - m q' * 1 * pxx u q') := by
      field_simp [hs0]; ring
    change _ = 0
    rw [show m (t / (1 + a * t), x / (1 + a * t)) / (1 + a * t) = m q' / s from rfl,
      show px m (t / s, x / s) = px m q' from rfl, hid, hF2, mul_zero]

/-- `flowXc5` preserves strict positivity of the density `m` on `0 < 1 + a t`. -/
theorem flowXc5_preserves_mfg_pos {ε α a : ℝ} {U : Set (ℝ × ℝ)} {I_H : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hU : IsOpen U)
    (hSol : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun y ↦ α * y ^ 2) U I_H (Set.Ioi 0) u m) :
    IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun y ↦ α * y ^ 2)
      ({q : ℝ × ℝ | 0 < 1 + a * q.1} ∩
        ((fun q : ℝ × ℝ ↦ (q.1 / (1 + a * q.1), q.2 / (1 + a * q.1))) ⁻¹' U))
      Set.univ (Set.Ioi 0) (actXc5U ε a u) (actXc5M a m) := by
  rcases isMfgSolution_iff.mp (flowXc5_preserves_mfg (a := a) hU hSol) with ⟨hu, hm, hEq⟩
  rcases isMfgSolution_iff.mp hSol with ⟨_, _, hOrig⟩
  refine isMfgSolution_iff.mpr ⟨hu, hm, fun q hq ↦ ?_⟩
  rcases hEq q hq with ⟨hIH, _, hF1, hF2⟩
  exact ⟨hIH, div_pos (hOrig _ hq.2).2.1 hq.1, hF1, hF2⟩

/-- `flowXc5` preserves the spatial integral `∫ m dx` when `0 < 1 + a t`. -/
theorem flowXc5_preserves_integral {a t : ℝ} (hpos : 0 < 1 + a * t) (m : ℝ × ℝ → ℝ) :
    (∫ x : ℝ, actXc5M a m (t, x)) = ∫ x : ℝ, m (t / (1 + a * t), x) := by
  simp only [actXc5M_apply, div_eq_inv_mul (m _)]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_div (fun x ↦ m (t / (1 + a * t), x)) (1 + a * t),
    smul_eq_mul, abs_of_pos hpos, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]

/-! ### Part 3: Joint Intended-Domain Non-Vacuity Exact Solutions -/

/-- Exact stationary-density soliton value function `u(t, x) = ε ln(cosh x) + (ε² / 2) t`
for `H(z) = z² / 2` and `f(m) = -(3/2) ε² m²`. -/
noncomputable def quadSolitonU (ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  ε * Real.log (Real.cosh q.2) + (1 / 2) * ε ^ 2 * q.1

/-- Exact stationary soliton density `m(t, x) = (cosh x)⁻¹`. -/
noncomputable def quadSolitonM (q : ℝ × ℝ) : ℝ := (Real.cosh q.2)⁻¹

/-- Joint intended-domain non-vacuity for the quadratic-Hamiltonian, quadratic-coupling MFG
system: for every `ε > 0`, `(quadSolitonU ε, quadSolitonM)` is a global non-constant `C^∞`
strictly positive solution of a genuinely coupled MFG system. -/
theorem quad_soliton_isMfgSolution {ε : ℝ} (hε : 0 < ε) :
    IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun m ↦ -(3 / 2) * ε ^ 2 * m ^ 2)
      Set.univ Set.univ (Set.Ioi 0) (quadSolitonU ε) quadSolitonM ∧
    IsGenuinelyCoupled (fun z ↦ z ^ 2 / 2) (fun m ↦ -(3 / 2) * ε ^ 2 * m ^ 2)
      Set.univ (Set.Ioi 0) ∧
    (∀ q : ℝ × ℝ, 0 < quadSolitonM q) ∧
    quadSolitonU ε (0, 0) ≠ quadSolitonU ε (1, 0) ∧
    quadSolitonM (0, 0) ≠ quadSolitonM (0, 1) := by
  have hcosh_c : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ Real.cosh q.2) :=
    Real.contDiff_cosh.comp contDiff_snd
  have hu_c : ContDiffOn ℝ 2 (quadSolitonU ε) Set.univ :=
    ((contDiff_const.mul (hcosh_c.log fun q ↦ ne_of_gt (Real.cosh_pos q.2))).add
      (contDiff_const.mul contDiff_fst)).contDiffOn
  have hm_c : ContDiffOn ℝ 2 quadSolitonM Set.univ :=
    (hcosh_c.inv fun q ↦ ne_of_gt (Real.cosh_pos q.2)).contDiffOn
  have hsol : IsMfgSolution ε (fun z ↦ z ^ 2 / 2) (fun m ↦ -(3 / 2) * ε ^ 2 * m ^ 2)
      Set.univ Set.univ (Set.Ioi 0) (quadSolitonU ε) quadSolitonM := by
    refine isMfgSolution_iff.mpr ⟨hu_c, hm_c, fun ⟨t, x⟩ _ ↦ ?_⟩
    have hcpos : 0 < Real.cosh x := Real.cosh_pos x
    have hc0 : Real.cosh x ≠ 0 := ne_of_gt hcpos
    have hcsq : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hptu : pt (quadSolitonU ε) (t, x) = (1 / 2) * ε ^ 2 :=
      (pt_apply _ t x).trans
        (hasDerivAt_const_add_mul (ε * Real.log (Real.cosh x)) ((1 / 2) * ε ^ 2) t).deriv
    have hpxu_all : ∀ x' : ℝ, px (quadSolitonU ε) (t, x') = ε * (Real.sinh x' / Real.cosh x') :=
      fun x' ↦ (px_apply _ t x').trans ((((Real.hasDerivAt_cosh x').log
        (ne_of_gt (Real.cosh_pos x'))).const_mul ε).add_const ((1 / 2) * ε ^ 2 * t)).deriv
    have hpxxu : pxx (quadSolitonU ε) (t, x) = ε / Real.cosh x ^ 2 := by
      rw [pxx_apply, px_apply, funext hpxu_all]
      exact (((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc0).const_mul ε).deriv.trans
        (by field_simp [hc0]; nlinarith [hcsq])
    have hptm : pt quadSolitonM (t, x) = 0 := (pt_apply _ t x).trans (deriv_const t (Real.cosh x)⁻¹)
    have hpxm_all : ∀ x' : ℝ, px quadSolitonM (t, x') = -(Real.sinh x' / Real.cosh x' ^ 2) :=
      fun x' ↦ (px_apply _ t x').trans
        (((Real.hasDerivAt_cosh x').inv (ne_of_gt (Real.cosh_pos x'))).deriv.trans (by ring))
    have hpxxm : pxx quadSolitonM (t, x) =
        (2 * Real.sinh x ^ 2 - Real.cosh x ^ 2) / Real.cosh x ^ 3 := by
      rw [pxx_apply, px_apply, funext hpxm_all]
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2) (2 * Real.cosh x * Real.sinh x) x :=
        ((Real.hasDerivAt_cosh x).pow 2).congr_deriv (by norm_num)
      exact ((Real.hasDerivAt_sinh x).div h2 (pow_ne_zero 2 hc0)).neg.deriv.trans
        (by field_simp [hc0]; ring)
    refine ⟨Set.mem_univ _, inv_pos.mpr hcpos, ?_, ?_⟩
    · simp only [mfgF1_apply, quadSolitonM, hptu, hpxu_all x, hpxxu]
      field_simp [hc0]; nlinarith [hcsq]
    · simp only [mfgF2_apply, deriv_quad_half, deriv_id_fun, quadSolitonM,
        hptm, hpxm_all x, hpxxm, hpxu_all x, hpxxu]
      field_simp [hc0]; nlinarith [hcsq]
  have hcoup : IsGenuinelyCoupled (fun z ↦ z ^ 2 / 2) (fun m ↦ -(3 / 2) * ε ^ 2 * m ^ 2)
      Set.univ (Set.Ioi 0) := by
    refine isGenuinelyCoupled_iff.mpr ⟨⟨0, Set.mem_univ _, by rw [deriv2_quad_half]; norm_num⟩,
      ⟨1, zero_lt_one, ?_⟩⟩
    have hf : deriv (fun m : ℝ ↦ -(3 / 2) * ε ^ 2 * m ^ 2) 1 = -(3 * ε ^ 2) :=
      (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (-(3 / 2) * ε ^ 2)).congr_deriv
        (by norm_num; ring)).deriv
    rw [hf]; exact neg_ne_zero.mpr (ne_of_gt (by positivity))
  have hU_nc : quadSolitonU ε (0, 0) ≠ quadSolitonU ε (1, 0) := by
    simp only [quadSolitonU, Real.cosh_zero, Real.log_one, mul_zero, zero_add, mul_one]
    exact ne_of_lt (by positivity)
  have hM_nc : quadSolitonM (0, 0) ≠ quadSolitonM (0, 1) := by
    simp only [quadSolitonM, Real.cosh_zero, inv_one]
    have hgt : 1 < Real.cosh 1 := by
      have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      have hsq : (Real.exp 1 - 1) ^ 2 > 0 := sq_pos_of_pos (by linarith)
      rw [Real.cosh_eq, Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos 1)]; nlinarith
    exact ne_of_gt (inv_lt_one_of_one_lt₀ hgt)
  exact ⟨hsol, hcoup, fun q ↦ inv_pos.mpr (Real.cosh_pos q.2), hU_nc, hM_nc⟩

/-- Exact value function `u(t, x) = (x + 1)² / 2 - t` for the logarithmic MFG system
(`ε = 1`, `H(z) = ln z`, `f(m) = -ln m`) on `ℝ × (-1, ∞)`. -/
noncomputable def logExactU (q : ℝ × ℝ) : ℝ := (q.2 + 1) ^ 2 / 2 - q.1
/-- Exact density `m(t, x) = (x + 1)⁻¹` for the logarithmic MFG system on `ℝ × (-1, ∞)`. -/
noncomputable def logExactM (q : ℝ × ℝ) : ℝ := (q.2 + 1)⁻¹

/-- Joint intended-domain non-vacuity for the logarithmic Hamiltonian `H(z) = ln z` and
logarithmic coupling `f(m) = -ln m` on `ℝ × (-1, ∞)`. -/
theorem log_mfg_exact_isMfgSolution :
    IsMfgSolution 1 Real.log (fun m ↦ -Real.log m)
      (Set.univ ×ˢ Set.Ioi (-1 : ℝ)) (Set.Ioi 0) (Set.Ioi 0) logExactU logExactM ∧
    IsGenuinelyCoupled Real.log (fun m ↦ -Real.log m) (Set.Ioi 0) (Set.Ioi 0) ∧
    ((0, 0) ∈ Set.univ ×ˢ Set.Ioi (-1 : ℝ) ∧ (0, 1) ∈ Set.univ ×ˢ Set.Ioi (-1 : ℝ) ∧
      logExactU (0, 0) ≠ logExactU (0, 1) ∧ logExactM (0, 0) ≠ logExactM (0, 1)) := by
  set U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (-1 : ℝ)
  have hu_c : ContDiffOn ℝ 2 logExactU U :=
    (((contDiffOn_snd.add contDiffOn_const).pow 2).div_const 2).sub contDiffOn_fst
  have hm_c : ContDiffOn ℝ 2 logExactM U :=
    (contDiffOn_snd.add contDiffOn_const).inv fun q hq ↦ by have hx : -1 < q.2 := hq.2; linarith
  have hsol : IsMfgSolution 1 Real.log (fun m ↦ -Real.log m) U (Set.Ioi 0) (Set.Ioi 0)
      logExactU logExactM := by
    refine isMfgSolution_iff.mpr ⟨hu_c, hm_c, fun ⟨t, x⟩ hq ↦ ?_⟩
    have hxpos : 0 < x + 1 := by have : -1 < x := hq.2; linarith
    have hx0 : x + 1 ≠ 0 := ne_of_gt hxpos
    have hptu : pt logExactU (t, x) = -1 := (pt_apply _ t x).trans
      (((hasDerivAt_const t ((x + 1) ^ 2 / 2)).sub (hasDerivAt_id t)).congr_deriv (by ring)).deriv
    have hpxu_all : ∀ x' : ℝ, px logExactU (t, x') = x' + 1 := fun x' ↦ (px_apply _ t x').trans
      ((((((hasDerivAt_id x').add_const 1).pow 2).div_const 2).sub_const t).congr_deriv
        (by norm_num)).deriv
    have hpxxu : pxx logExactU (t, x) = 1 := by
      rw [pxx_apply, px_apply, funext hpxu_all]; exact ((hasDerivAt_id x).add_const 1).deriv
    have hptm : pt logExactM (t, x) = 0 := (pt_apply _ t x).trans (deriv_const t (x + 1)⁻¹)
    have hpxm_on : ∀ x' ∈ Set.Ioi (-1 : ℝ), px logExactM (t, x') = -((x' + 1) ^ 2)⁻¹ :=
      fun x' hx' ↦ (px_apply _ t x').trans ((((hasDerivAt_id x').add_const 1).inv
        (by change -1 < x' at hx'; simp only [id_eq]; linarith)).deriv.trans
        (by simp only [id_eq]; ring))
    have hpxxm : pxx logExactM (t, x) = 2 / (x + 1) ^ 3 := by
      rw [pxx_apply, px_apply, deriv_eq_of_eqOn isOpen_Ioi hq.2 hpxm_on]
      exact (((((hasDerivAt_id x).add_const 1).pow 2).inv (pow_ne_zero 2 hx0)).neg.congr_deriv
        (by norm_num; field_simp [hx0])).deriv
    refine ⟨by rw [hpxu_all]; exact hxpos, inv_pos.mpr hxpos, ?_, ?_⟩
    · simp only [mfgF1_apply, logExactM, hptu, hpxu_all x, hpxxu, Real.log_inv]; ring
    · simp only [mfgF2_apply, logExactM, hptm, hpxm_on x hq.2, hpxxm, hpxu_all x, hpxxu,
        deriv_log_on hxpos, deriv2_log_on hxpos]
      field_simp [hx0]; ring
  have hcoup : IsGenuinelyCoupled Real.log (fun m ↦ -Real.log m) (Set.Ioi 0) (Set.Ioi 0) := by
    refine isGenuinelyCoupled_iff.mpr
      ⟨⟨1, zero_lt_one, by rw [deriv2_log_on zero_lt_one]; norm_num⟩, ⟨1, zero_lt_one, ?_⟩⟩
    have hneg : deriv (fun m : ℝ ↦ -Real.log m) 1 = -1 :=
      (Real.hasDerivAt_log one_ne_zero).neg.deriv.trans (by norm_num)
    rw [hneg]; norm_num
  exact ⟨hsol, hcoup, ⟨Set.mem_univ _, by norm_num⟩, ⟨Set.mem_univ _, by norm_num⟩,
    by simp only [logExactU]; norm_num, by simp only [logExactM]; norm_num⟩

/-- Exact traveling-wave value function for the entropic MFG system
(`H(z) = z ln z`, `f(m) = α / m`). -/
noncomputable def zlogzExactU (α c m₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  c * q.2 + (c * Real.log c - α / m₀) * q.1
/-- Constant positive density `m(t, x) = m₀` for the entropic MFG system. -/
def zlogzExactM (m₀ : ℝ) (_q : ℝ × ℝ) : ℝ := m₀

/-- Joint intended-domain non-vacuity for the entropic Hamiltonian `H(z) = z ln z` and
inverse coupling `f(m) = α / m`. -/
theorem zlogz_mfg_exact_isMfgSolution {ε α c m₀ : ℝ}
    (hα : α ≠ 0) (hc : 0 < c) (hm₀ : 0 < m₀) :
    IsMfgSolution ε (fun z ↦ z * Real.log z) (fun m ↦ α / m)
      Set.univ (Set.Ioi 0) (Set.Ioi 0) (zlogzExactU α c m₀) (zlogzExactM m₀) ∧
    IsGenuinelyCoupled (fun z ↦ z * Real.log z) (fun m ↦ α / m) (Set.Ioi 0) (Set.Ioi 0) ∧
    zlogzExactU α c m₀ (0, 0) ≠ zlogzExactU α c m₀ (0, 1) := by
  have hu_c : ContDiffOn ℝ 2 (zlogzExactU α c m₀) Set.univ :=
    ((contDiff_const.mul contDiff_snd).add (contDiff_const.mul contDiff_fst)).contDiffOn
  have hsol : IsMfgSolution ε (fun z ↦ z * Real.log z) (fun m ↦ α / m)
      Set.univ (Set.Ioi 0) (Set.Ioi 0) (zlogzExactU α c m₀) (zlogzExactM m₀) := by
    refine isMfgSolution_iff.mpr ⟨hu_c, contDiffOn_const, fun ⟨t, x⟩ _ ↦ ?_⟩
    have hptu : pt (zlogzExactU α c m₀) (t, x) = c * Real.log c - α / m₀ := (pt_apply _ t x).trans
      (hasDerivAt_const_add_mul (c * x) (c * Real.log c - α / m₀) t).deriv
    have hpxu_all : ∀ x' : ℝ, px (zlogzExactU α c m₀) (t, x') = c := fun x' ↦
      (px_apply _ t x').trans (hasDerivAt_affine c ((c * Real.log c - α / m₀) * t) x').deriv
    have hpxxu : pxx (zlogzExactU α c m₀) (t, x) = 0 := by
      rw [pxx_apply, px_apply, funext hpxu_all]; exact deriv_const x c
    have hptm : pt (zlogzExactM m₀) (t, x) = 0 := (pt_apply _ t x).trans (deriv_const t m₀)
    have hpxm_all : ∀ x' : ℝ, px (zlogzExactM m₀) (t, x') = 0 :=
      fun x' ↦ (px_apply _ t x').trans (deriv_const x' m₀)
    have hpxxm : pxx (zlogzExactM m₀) (t, x) = 0 := by
      rw [pxx_apply, px_apply, funext hpxm_all]; exact deriv_const x 0
    refine ⟨by rw [hpxu_all]; exact hc, hm₀, ?_, ?_⟩
    · simp only [mfgF1_apply, zlogzExactM, hptu, hpxu_all x, hpxxu]; ring
    · simp only [mfgF2_apply, hptm, hpxm_all x, hpxxm, hpxxu]; ring
  have hcoup : IsGenuinelyCoupled (fun z ↦ z * Real.log z) (fun m ↦ α / m)
      (Set.Ioi 0) (Set.Ioi 0) := by
    refine isGenuinelyCoupled_iff.mpr
      ⟨⟨1, zero_lt_one, by rw [deriv2_zlogz_on zero_lt_one]; norm_num⟩, ⟨1, zero_lt_one, ?_⟩⟩
    have hf : deriv (fun m : ℝ ↦ α / m) 1 = -α :=
      (((hasDerivAt_const (1 : ℝ) α).div (hasDerivAt_id (1 : ℝ)) one_ne_zero).congr_deriv
        (by norm_num)).deriv
    rw [hf]; exact neg_ne_zero.mpr hα
  refine ⟨hsol, hcoup, ?_⟩
  simp only [zlogzExactU, mul_zero, add_zero, mul_one]; exact ne_of_lt hc

/-! ### Part 4: Formal Errata Counterexamples on Genuine Carriers -/

/-- The four special Hamiltonian families listed in Section 4 (`\ref{form_2}`–`\ref{form_5}`)
and Appendix B (`\ref{A_form_1a}`, `\ref{A_form_1b}`, `\ref{A_form_2}`, `\ref{A_form_3}`):
quadratic (including degree ≤ 2), cubic, exponential, and power (`p ∉ {0, 1, 2, 3}`). -/
def IsListedSpecialH (H : ℝ → ℝ) (I_H : Set ℝ) : Prop :=
  (∃ h2 h1 h0 : ℝ, ∀ z ∈ I_H, H z = h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h h2 h1 h0 : ℝ, h ≠ 0 ∧ ∀ z ∈ I_H, H z = h * z ^ 3 + h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h k h2 h1 h0 : ℝ, h ≠ 0 ∧ k ≠ 0 ∧
    ∀ z ∈ I_H, H z = h * Real.exp (k * z) + h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h q p h2 h1 h0 : ℝ, h ≠ 0 ∧ p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 3 ∧
    ((∀ z ∈ I_H, H z = h * |z + q| ^ p + h2 * z ^ 2 + h1 * z + h0) ∨
     (∀ z ∈ I_H, H z = h * (z + q) ^ p + h2 * z ^ 2 + h1 * z + h0)))

@[simp]
lemma isListedSpecialH_iff {H : ℝ → ℝ} {I_H : Set ℝ} :
    IsListedSpecialH H I_H ↔
      (∃ h2 h1 h0 : ℝ, ∀ z ∈ I_H, H z = h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h h2 h1 h0 : ℝ, h ≠ 0 ∧ ∀ z ∈ I_H, H z = h * z ^ 3 + h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h k h2 h1 h0 : ℝ, h ≠ 0 ∧ k ≠ 0 ∧
        ∀ z ∈ I_H, H z = h * Real.exp (k * z) + h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h q p h2 h1 h0 : ℝ, h ≠ 0 ∧ p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 3 ∧
        ((∀ z ∈ I_H, H z = h * |z + q| ^ p + h2 * z ^ 2 + h1 * z + h0) ∨
         (∀ z ∈ I_H, H z = h * (z + q) ^ p + h2 * z ^ 2 + h1 * z + h0))) := by rfl

private lemma deriv_iter3_eq_of_eqOn {f g : ℝ → ℝ} {I : Set ℝ} {z : ℝ}
    (hOpen : IsOpen I) (hz : z ∈ I) (h : ∀ y ∈ I, f y = g y) :
    deriv (deriv (deriv f)) z = deriv (deriv (deriv g)) z :=
  deriv_eq_of_eqOn hOpen hz fun _ hy ↦
    deriv_eq_of_eqOn hOpen hy fun _ hw ↦ deriv_eq_of_eqOn hOpen hw h

private lemma deriv_iter4_eq_of_eqOn {f g : ℝ → ℝ} {I : Set ℝ} {z : ℝ}
    (hOpen : IsOpen I) (hz : z ∈ I) (h : ∀ y ∈ I, f y = g y) :
    deriv (deriv (deriv (deriv f))) z = deriv (deriv (deriv (deriv g))) z :=
  deriv_eq_of_eqOn hOpen hz fun _ hy ↦ deriv_iter3_eq_of_eqOn hOpen hy h

private lemma deriv3_quad (h2 h1 h0 : ℝ) :
    deriv (deriv (deriv (fun z : ℝ ↦ h2 * z ^ 2 + h1 * z + h0))) = fun _ ↦ 0 := by
  rw [show deriv (fun z : ℝ ↦ h2 * z ^ 2 + h1 * z + h0) = fun z ↦ 2 * h2 * z + h1 from
      funext fun z ↦ (((((hasDerivAt_pow 2 z).const_mul h2).add
        (hasDerivAt_const_mul h1 z)).add_const h0).congr_deriv (by norm_num; ring)).deriv,
    show deriv (fun z : ℝ ↦ 2 * h2 * z + h1) = fun _ ↦ 2 * h2 from
      funext fun z ↦ (hasDerivAt_affine (2 * h2) h1 z).deriv]
  exact funext fun z ↦ deriv_const z (2 * h2)

private lemma deriv34_cubic (h h2 h1 h0 : ℝ) :
    deriv (deriv (deriv (fun z : ℝ ↦ h * z ^ 3 + h2 * z ^ 2 + h1 * z + h0))) =
      fun _ ↦ 6 * h := by
  rw [show deriv (fun z : ℝ ↦ h * z ^ 3 + h2 * z ^ 2 + h1 * z + h0) =
      fun z ↦ 3 * h * z ^ 2 + 2 * h2 * z + h1 from funext fun z ↦
      ((((((hasDerivAt_pow 3 z).const_mul h).add ((hasDerivAt_pow 2 z).const_mul h2)).add
        (hasDerivAt_const_mul h1 z)).add_const h0).congr_deriv (by norm_num; ring)).deriv,
    show deriv (fun z : ℝ ↦ 3 * h * z ^ 2 + 2 * h2 * z + h1) = fun z ↦ 6 * h * z + 2 * h2 from
      funext fun z ↦ (((((hasDerivAt_pow 2 z).const_mul (3 * h)).add
        (hasDerivAt_const_mul (2 * h2) z)).add_const h1).congr_deriv (by norm_num; ring)).deriv]
  exact funext fun z ↦ (hasDerivAt_affine (6 * h) (2 * h2) z).deriv

private lemma deriv34_exp (h k h2 h1 h0 z : ℝ) :
    deriv (deriv (deriv (fun y : ℝ ↦ h * Real.exp (k * y) + h2 * y ^ 2 + h1 * y + h0))) z =
      h * k ^ 3 * Real.exp (k * z) ∧
    deriv (deriv (deriv (deriv
        (fun y : ℝ ↦ h * Real.exp (k * y) + h2 * y ^ 2 + h1 * y + h0)))) z =
      h * k ^ 4 * Real.exp (k * z) := by
  have hE : ∀ (c y : ℝ), HasDerivAt (fun s : ℝ ↦ c * Real.exp (k * s))
      (c * k * Real.exp (k * y)) y := fun c y ↦
    (((Real.hasDerivAt_exp (k * y)).comp y (hasDerivAt_const_mul k y)).const_mul c).congr_deriv
      (by ring)
  rw [show deriv (fun y : ℝ ↦ h * Real.exp (k * y) + h2 * y ^ 2 + h1 * y + h0) =
      fun y ↦ h * k * Real.exp (k * y) + 2 * h2 * y + h1 from funext fun y ↦
      (((((hE h y).add ((hasDerivAt_pow 2 y).const_mul h2)).add
        (hasDerivAt_const_mul h1 y)).add_const h0).congr_deriv (by norm_num; ring)).deriv,
    show deriv (fun y : ℝ ↦ h * k * Real.exp (k * y) + 2 * h2 * y + h1) =
      fun y ↦ h * k ^ 2 * Real.exp (k * y) + 2 * h2 from funext fun y ↦
      ((((hE (h * k) y).add (hasDerivAt_const_mul (2 * h2) y)).add_const h1).congr_deriv
        (by ring)).deriv,
    show deriv (fun y : ℝ ↦ h * k ^ 2 * Real.exp (k * y) + 2 * h2) =
      fun y ↦ h * k ^ 3 * Real.exp (k * y) from funext fun y ↦
      (((hE (h * k ^ 2) y).add_const (2 * h2)).congr_deriv (by ring)).deriv,
    show deriv (fun y : ℝ ↦ h * k ^ 3 * Real.exp (k * y)) =
      fun y ↦ h * k ^ 4 * Real.exp (k * y) from funext fun y ↦
      ((hE (h * k ^ 3) y).congr_deriv (by ring)).deriv]
  exact ⟨rfl, rfl⟩

private lemma deriv34_rpow_on {h q p h2 h1 h0 M z : ℝ} (hz : z ∈ Set.Ioi M) (hM : -q ≤ M) :
    (z + q) * deriv (deriv (deriv (deriv
        (fun y : ℝ ↦ h * (y + q) ^ p + h2 * y ^ 2 + h1 * y + h0)))) z =
      (p - 3) * deriv (deriv (deriv
        (fun y : ℝ ↦ h * (y + q) ^ p + h2 * y ^ 2 + h1 * y + h0))) z := by
  have hpos : ∀ y ∈ Set.Ioi M, 0 < y + q := fun y hy ↦ by change M < y at hy; linarith
  have hstep : ∀ (c t y : ℝ), 0 < y + q →
      HasDerivAt (fun s : ℝ ↦ c * (s + q) ^ t) (c * t * (y + q) ^ (t - 1)) y :=
    fun c t y hy ↦ ((((hasDerivAt_id y).add_const q).rpow_const (p := t)
      (Or.inl (ne_of_gt hy))).const_mul c).congr_deriv (by simp only [id_eq]; ring)
  have d1 : ∀ y ∈ Set.Ioi M, deriv (fun s : ℝ ↦ h * (s + q) ^ p + h2 * s ^ 2 + h1 * s + h0) y =
      h * p * (y + q) ^ (p - 1) + 2 * h2 * y + h1 := fun y hy ↦
    (((((hstep h p y (hpos y hy)).add ((hasDerivAt_pow 2 y).const_mul h2)).add
      (hasDerivAt_const_mul h1 y)).add_const h0).congr_deriv (by norm_num; ring)).deriv
  have d2 : ∀ y ∈ Set.Ioi M,
      deriv (deriv (fun s : ℝ ↦ h * (s + q) ^ p + h2 * s ^ 2 + h1 * s + h0)) y =
        h * p * (p - 1) * (y + q) ^ (p - 2) + 2 * h2 := fun y hy ↦ by
    rw [deriv_eq_of_eqOn isOpen_Ioi hy d1]
    exact ((((hstep (h * p) (p - 1) y (hpos y hy)).add
      (hasDerivAt_const_mul (2 * h2) y)).add_const h1).congr_deriv
      (by rw [show p - 1 - 1 = p - 2 by ring])).deriv
  have d3 : ∀ y ∈ Set.Ioi M,
      deriv (deriv (deriv (fun s : ℝ ↦ h * (s + q) ^ p + h2 * s ^ 2 + h1 * s + h0))) y =
        h * p * (p - 1) * (p - 2) * (y + q) ^ (p - 3) := fun y hy ↦ by
    rw [deriv_eq_of_eqOn isOpen_Ioi hy d2]
    exact (((hstep (h * p * (p - 1)) (p - 2) y (hpos y hy)).add_const (2 * h2)).congr_deriv
      (by rw [show p - 2 - 1 = p - 3 by ring])).deriv
  have d4 : deriv (deriv (deriv (deriv
      (fun s : ℝ ↦ h * (s + q) ^ p + h2 * s ^ 2 + h1 * s + h0)))) z =
      h * p * (p - 1) * (p - 2) * (p - 3) * (z + q) ^ (p - 4) := by
    rw [deriv_eq_of_eqOn isOpen_Ioi hz d3]
    exact ((hstep (h * p * (p - 1) * (p - 2)) (p - 3) z (hpos z hz)).congr_deriv
      (by rw [show p - 3 - 1 = p - 4 by ring])).deriv
  rw [d3 z hz, d4]
  have hpow : (z + q) ^ (p - 4) * (z + q) = (z + q) ^ (p - 3) := by
    rw [← Real.rpow_add_one (ne_of_gt (hpos z hz)), show p - 4 + 1 = p - 3 by ring]
  linear_combination h * p * (p - 1) * (p - 2) * (p - 3) * hpow

private lemma not_isListedSpecialH_of_ode {H : ℝ → ℝ} {r : ℝ}
    (hr0 : r ≠ 0) (hr : r = -3 ∨ r = -2)
    (hode : ∀ z ∈ Set.Ioi (0 : ℝ), deriv (deriv (deriv H)) z ≠ 0 ∧
      z * deriv (deriv (deriv (deriv H))) z = r * deriv (deriv (deriv H)) z) :
    ¬ IsListedSpecialH H (Set.Ioi 0) := by
  rintro (⟨h2, h1, h0, hEq⟩ | ⟨h, h2, h1, h0, _, hEq⟩ | ⟨h, k, h2, h1, h0, _, _, hEq⟩ |
    ⟨h, q, p, h2, h1, h0, _, hp0, hp1, _, _, hEq⟩)
  · have h3 := deriv_iter3_eq_of_eqOn isOpen_Ioi (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0) hEq
    rw [deriv3_quad] at h3; exact (hode 1 zero_lt_one).1 h3
  · have h4 := deriv_iter4_eq_of_eqOn isOpen_Ioi (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0) hEq
    rw [deriv34_cubic, deriv_const] at h4
    have h1 := (hode 1 zero_lt_one).2
    rw [h4, mul_zero] at h1
    exact (hode 1 zero_lt_one).1 ((mul_eq_zero.mp h1.symm).resolve_left hr0)
  · have hzk : ∀ z ∈ Set.Ioi (0 : ℝ), z * k = r := fun z hz ↦ by
      have h3 := deriv_iter3_eq_of_eqOn isOpen_Ioi hz hEq
      have h4 := deriv_iter4_eq_of_eqOn isOpen_Ioi hz hEq
      rcases deriv34_exp h k h2 h1 h0 z with ⟨he3, he4⟩; rw [he3] at h3; rw [he4] at h4
      have hrel := (hode z hz).2; rw [h3, h4] at hrel
      have hne : h * k ^ 3 * Real.exp (k * z) ≠ 0 := by rw [← h3]; exact (hode z hz).1
      have hfac : (z * k - r) * (h * k ^ 3 * Real.exp (k * z)) = 0 := by linear_combination hrel
      linarith [(mul_eq_zero.mp hfac).resolve_right hne]
    exact hr0 (by linarith [hzk 1 zero_lt_one, hzk 2 (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)])
  · set M : ℝ := max 0 (-q)
    have hEqJ : ∀ z ∈ Set.Ioi M, H z = h * (z + q) ^ p + h2 * z ^ 2 + h1 * z + h0 := by
      intro z hz; have hz0 : z ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_lt (le_max_left 0 (-q)) hz
      rcases hEq with hAbs | hPow
      · rw [hAbs z hz0, abs_of_pos (by change M < z at hz; linarith [le_max_right 0 (-q)])]
      · exact hPow z hz0
    have hlin : ∀ z ∈ Set.Ioi M, z * (p - 3) = (z + q) * r := fun z hz ↦ by
      have hz0 : z ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_lt (le_max_left 0 (-q)) hz
      have hG := deriv34_rpow_on (h := h) (q := q) (p := p) (h2 := h2) (h1 := h1) (h0 := h0)
        hz (le_max_right 0 (-q))
      rw [← deriv_iter3_eq_of_eqOn isOpen_Ioi hz hEqJ,
        ← deriv_iter4_eq_of_eqOn isOpen_Ioi hz hEqJ] at hG
      have hfac : (z * (p - 3) - (z + q) * r) * deriv (deriv (deriv H)) z = 0 := by
        linear_combination -z * hG + (z + q) * (hode z hz0).2
      linarith [(mul_eq_zero.mp hfac).resolve_right (hode z hz0).1]
    have h1 := hlin (M + 1) (by change M < M + 1; linarith)
    have h2' := hlin (M + 2) (by change M < M + 2; linarith)
    rcases hr with rfl | rfl <;> [exact hp0 (by linarith); exact hp1 (by linarith)]

private lemma span_base_xc_props {Y : PointGenerator}
    (hY : Y ∈ Submodule.span ℝ ({genX1, genX2, genX3, genXc} : Set PointGenerator)) :
    (∀ p q : ℝ × ℝ × ℝ × ℝ, Y.ξt p = Y.ξt q) ∧ (∀ p : ℝ × ℝ × ℝ × ℝ, Y.ηm p = 0) := by
  refine Submodule.span_induction
    (p := fun X _ ↦ (∀ p q, X.ξt p = X.ξt q) ∧ (∀ p, X.ηm p = 0)) ?_ ?_ ?_ ?_ hY
  · intro X hX; rcases hX with rfl | rfl | rfl | rfl <;> exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  · exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  · rintro X₁ X₂ _ _ ⟨h1t, h1m⟩ ⟨h2t, h2m⟩
    exact ⟨fun p q ↦ by simp only [add_ξt, Pi.add_apply, h1t p q, h2t p q],
      fun p ↦ by simp only [add_ηm, Pi.add_apply, h1m p, h2m p, add_zero]⟩
  · rintro c X _ ⟨ht, hm⟩
    exact ⟨fun p q ↦ by simp only [smul_ξt, Pi.smul_apply, smul_eq_mul, ht p q],
      fun p ↦ by simp only [smul_ηm, Pi.smul_apply, smul_eq_mul, hm p, mul_zero]⟩

private lemma span_base_props {Y : PointGenerator}
    (hY : Y ∈ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator)) :
    (∀ p q : ℝ × ℝ × ℝ × ℝ, Y.ξt p = Y.ξt q) ∧ (∀ p : ℝ × ℝ × ℝ × ℝ, Y.ηm p = 0) :=
  span_base_xc_props (Submodule.span_mono (by intro X hX; simp at hX ⊢; tauto) hY)

private lemma gen_lin_partials (Y : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ)
    (at_ ax au am bt bx bu bm ct cx cu cm dt dx du dm : ℝ)
    (ht : ∀ q, Y.ξt q = at_ * q.1 + ax * q.2.1 + au * q.2.2.1 + am * q.2.2.2)
    (hx : ∀ q, Y.ξx q = bt * q.1 + bx * q.2.1 + bu * q.2.2.1 + bm * q.2.2.2)
    (hu : ∀ q, Y.ηu q = ct * q.1 + cx * q.2.1 + cu * q.2.2.1 + cm * q.2.2.2)
    (hm : ∀ q, Y.ηm q = dt * q.1 + dx * q.2.1 + du * q.2.2.1 + dm * q.2.2.2) :
    (pT Y.ξt = (fun _ ↦ at_) ∧ pX Y.ξt = (fun _ ↦ ax) ∧
      pU Y.ξt = (fun _ ↦ au) ∧ pM Y.ξt = (fun _ ↦ am)) ∧
    (pT Y.ξx = (fun _ ↦ bt) ∧ pX Y.ξx = (fun _ ↦ bx) ∧
      pU Y.ξx = (fun _ ↦ bu) ∧ pM Y.ξx = (fun _ ↦ bm)) ∧
    (pT Y.ηu = (fun _ ↦ ct) ∧ pX Y.ηu = (fun _ ↦ cx) ∧
      pU Y.ηu = (fun _ ↦ cu) ∧ pM Y.ηu = (fun _ ↦ cm)) ∧
    (pT Y.ηm = (fun _ ↦ dt) ∧ pX Y.ηm = (fun _ ↦ dx) ∧
      pU Y.ηm = (fun _ ↦ du) ∧ pM Y.ηm = (fun _ ↦ dm)) ∧
    (pT (0 : ℝ × ℝ × ℝ × ℝ → ℝ) p = 0 ∧ pX (0 : ℝ × ℝ × ℝ × ℝ → ℝ) p = 0 ∧
      pU (0 : ℝ × ℝ × ℝ × ℝ → ℝ) p = 0 ∧ pM (0 : ℝ × ℝ × ℝ × ℝ → ℝ) p = 0) :=
  ⟨lin_partials at_ ax au am ht, lin_partials bt bx bu bm hx,
    lin_partials ct cx cu cm hu, lin_partials dt dx du dm hm,
    ⟨pT_const 0 p, pX_const 0 p, pU_const 0 p, pM_const 0 p⟩⟩

/-- Erratum 1a counterexample: `H(z) = ln z` on `(0, ∞)` satisfies all standing genuine-coupling
assumptions, does not belong to any of the four listed special Hamiltonian families, yet admits
the Lie point symmetry `genXLog` (for arbitrary `f`) and the variational symmetry `genYLog (-1)`
(for `f(m) = -ln m`), neither lying in `span {genX1, genX2, genX3}` (even on `Ω`). -/
theorem erratum1_log_counterexample (f : ℝ → ℝ) :
    IsGenuinelyCoupled Real.log (fun m ↦ -Real.log m) (Set.Ioi 0) (Set.Ioi 0) ∧
    ¬ IsListedSpecialH Real.log (Set.Ioi 0) ∧
    IsLieSymmetry 1 Real.log f
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) genXLog ∧
    genXLog ∉ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator) ∧
    (¬ ∃ Y ∈ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator),
      ∀ p ∈ Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ), Y.ξt p = genXLog.ξt p) ∧
    IsVariationalSymmetry 1 Real.log (fun m ↦ -(m * Real.log m - m))
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) (genYLog (-1)) ∧
    genYLog (-1) ∉ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator) := by
  set Ω : Set (ℝ × ℝ × ℝ × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0
  have hNotListed : ¬ IsListedSpecialH Real.log (Set.Ioi 0) :=
    not_isListedSpecialH_of_ode (r := -3) (by norm_num) (Or.inl rfl) fun z hz ↦ by
      rw [deriv3_log_on hz, deriv4_log_on hz]
      exact ⟨div_ne_zero two_ne_zero (pow_ne_zero 3 (ne_of_gt hz)), by
        have hz0 : z ≠ 0 := ne_of_gt hz; field_simp [hz0]; ring⟩
  have hLie : IsLieSymmetry 1 Real.log f Ω (Set.Ioi 0) genXLog := by
    refine isLieSymmetry_iff.mpr ⟨isSmoothGenerator_genXLog Ω, fun p _ ux hux ut mt mx utx mtx ↦ ?_⟩
    have hux0 : ux ≠ 0 := ne_of_gt hux
    rcases gen_lin_partials genXLog p 2 0 0 0 0 1 0 0 1 0 2 0 0 0 0 0
      (fun q ↦ by rw [genXLog_ξt]; ring) (fun q ↦ by rw [genXLog_ξx]; ring)
      (fun q ↦ by rw [genXLog_ηu]; ring) (fun q ↦ by rw [genXLog_ηm]; ring) with
      ⟨⟨hTt, hXt, hUt, hMt⟩, ⟨hTx, hXx, hUx, hMx⟩, ⟨hTu, hXu, hUu, hMu⟩, ⟨hTm, hXm, hUm, hMm⟩,
        ⟨_, _, _, _⟩⟩
    constructor
    · simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
        jetDxx_apply, hTt, hXt, hUt, hMt, hTx, hXx, hUx, hMx, hTu, hXu, hUu, hMu, genXLog_ηm,
        pX_const _ p, pU_const _ p, pM_const _ p, deriv_log_on hux]
      field_simp [hux0]; ring
    · simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply,
        zetaUxx_apply, jetDt_apply, jetDx_apply, jetDxx_apply, mfgUxxSubst_apply,
        mfgMxxSubst_apply, hTt, hXt, hUt, hMt, hTx, hXx, hUx, hMx, hXu, hUu, hMu, hTm, hXm, hUm,
        hMm, genXLog_ηm, pX_const _ p, pU_const _ p, pM_const _ p, deriv_log_on hux,
        deriv2_log_on hux, deriv3_log_on hux]
      field_simp [hux0]; ring
  have hVar : IsVariationalSymmetry 1 Real.log (fun m ↦ -(m * Real.log m - m))
      Ω (Set.Ioi 0) (genYLog (-1)) := by
    refine isVariationalSymmetry_iff.mpr (isDivergenceSymmetry_iff.mpr
      ⟨isSmoothGenerator_genYLog (-1) Ω, contDiffOn_const, contDiffOn_const,
        fun p hp ux hux ut mt mx ↦ ?_⟩)
    have hux0 : ux ≠ 0 := ne_of_gt hux
    have hF' : deriv (fun m : ℝ ↦ -(m * Real.log m - m)) p.2.2.2 = -Real.log p.2.2.2 :=
      (((hasDerivAt_id p.2.2.2).mul (Real.hasDerivAt_log (ne_of_gt hp.2.2.2))).sub
        (hasDerivAt_id p.2.2.2)).neg.deriv.trans (by
          change -(1 * Real.log p.2.2.2 + p.2.2.2 * p.2.2.2⁻¹ - 1) = -Real.log p.2.2.2
          rw [one_mul, mul_inv_cancel₀ (ne_of_gt hp.2.2.2)]; ring)
    rcases gen_lin_partials (genYLog (-1)) p 2 0 0 0 0 1 0 0 (-2) 0 2 0 0 0 0 (-3)
      (fun q ↦ by rw [genYLog_ξt]; ring) (fun q ↦ by rw [genYLog_ξx]; ring)
      (fun q ↦ by rw [genYLog_ηu]; ring) (fun q ↦ by rw [genYLog_ηm]; ring) with
      ⟨⟨hTt, hXt, hUt, hMt⟩, ⟨hTx, hXx, hUx, hMx⟩, ⟨hTu, hXu, hUu, hMu⟩, ⟨_, hXm, hUm, hMm⟩,
        ⟨h0T, h0X, h0U, h0M⟩⟩
    simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply, jetDt_apply,
      jetDx_apply, mfgLagrangian_apply, genYLog_ηm, hF', deriv_log_on hux, hTt, hXt, hUt, hMt, hTx,
      hXx, hUx, hMx, hTu, hXu, hUu, hMu, hXm, hUm, hMm, h0T, h0X, h0U, h0M]
    field_simp [hux0]; ring
  have hNotDom : ¬ ∃ Y ∈ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator),
      ∀ p ∈ Ω, Y.ξt p = genXLog.ξt p := by
    rintro ⟨Y, hY, hEq⟩
    have h0 := hEq (0, 0, 0, 1) ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, zero_lt_one⟩
    have h1 := hEq (1, 0, 0, 1) ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, zero_lt_one⟩
    have hc := (span_base_props hY).1 (0, 0, 0, 1) (1, 0, 0, 1)
    simp only [genXLog_ξt] at h0 h1; linarith
  have hNotSpanLog : genXLog ∉ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator) :=
    fun h ↦ hNotDom ⟨genXLog, h, fun _ _ ↦ rfl⟩
  have hNotSpanYLog :
      genYLog (-1) ∉ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator) := by
    intro h; have hm := (span_base_props h).2 (0, 0, 0, 1); simp only [genYLog_ηm] at hm
    norm_num at hm
  exact ⟨log_mfg_exact_isMfgSolution.2.1, hNotListed, hLie, hNotSpanLog, hNotDom, hVar,
    hNotSpanYLog⟩

/-- Erratum 1b counterexample: strictly convex `H(z) = z ln z` on `(0, ∞)` with `f(m) = m⁻¹`
satisfies all standing assumptions, does not belong to any of the four listed special Hamiltonian
families, yet admits the divergence and Lie point symmetry `genYZLog ∉ span {genX1, genX2, genX3}`
(even on `Ω`). -/
theorem erratum1_zlogz_counterexample :
    IsGenuinelyCoupled (fun z ↦ z * Real.log z) (fun m ↦ m⁻¹) (Set.Ioi 0) (Set.Ioi 0) ∧
    (∀ z ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv (fun z ↦ z * Real.log z)) z) ∧
    ¬ IsListedSpecialH (fun z ↦ z * Real.log z) (Set.Ioi 0) ∧
    IsLieSymmetry 1 (fun z ↦ z * Real.log z) (fun m ↦ m⁻¹)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) genYZLog ∧
    IsDivergenceSymmetry 1 (fun z ↦ z * Real.log z) Real.log
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) genYZLog (fun p ↦ p.1) 0 ∧
    genYZLog ∉ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator) ∧
    (¬ ∃ Y ∈ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator),
      ∀ p ∈ Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ), Y.ηm p = genYZLog.ηm p) := by
  set Ω : Set (ℝ × ℝ × ℝ × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0
  have hConv : ∀ z ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv (fun z ↦ z * Real.log z)) z :=
    fun z hz ↦ by rw [deriv2_zlogz_on hz]; exact inv_pos.mpr hz
  have hCoup : IsGenuinelyCoupled (fun z ↦ z * Real.log z) (fun m ↦ m⁻¹)
      (Set.Ioi 0) (Set.Ioi 0) :=
    isGenuinelyCoupled_iff.mpr ⟨⟨1, zero_lt_one, ne_of_gt (hConv 1 zero_lt_one)⟩,
      ⟨1, zero_lt_one, by rw [(hasDerivAt_inv one_ne_zero).deriv]; norm_num⟩⟩
  have hNotListed : ¬ IsListedSpecialH (fun z ↦ z * Real.log z) (Set.Ioi 0) :=
    not_isListedSpecialH_of_ode (r := -2) (by norm_num) (Or.inr rfl) fun z hz ↦ by
      rw [deriv3_zlogz_on hz, deriv4_zlogz_on hz]
      exact ⟨neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (ne_of_gt hz))), by
        have hz0 : z ≠ 0 := ne_of_gt hz; field_simp [hz0]⟩
  have hDiv : IsDivergenceSymmetry 1 (fun z ↦ z * Real.log z) Real.log
      Ω (Set.Ioi 0) genYZLog (fun p ↦ p.1) 0 := by
    refine isDivergenceSymmetry_iff.mpr ⟨isSmoothGenerator_genYZLog Ω,
      contDiffOn_fst, contDiffOn_const, fun p hp ux hux ut mt mx ↦ ?_⟩
    have hm0 : p.2.2.2 ≠ 0 := ne_of_gt hp.2.2.2
    rcases gen_lin_partials genYZLog p 0 0 0 0 (-1) 0 0 0 0 0 1 0 0 0 0 (-1)
      (fun q ↦ by rw [genYZLog_ξt]; ring) (fun q ↦ by rw [genYZLog_ξx]; ring)
      (fun q ↦ by rw [genYZLog_ηu]; ring) (fun q ↦ by rw [genYZLog_ηm]; ring) with
      ⟨⟨hTt, hXt, hUt, hMt⟩, ⟨hTx, hXx, hUx, hMx⟩, ⟨hTu, hXu, hUu, hMu⟩, ⟨_, hXm, hUm, hMm⟩,
        ⟨_, h0X, h0U, h0M⟩⟩
    rcases lin_partials 1 0 0 0 (fun q ↦ by ring) with ⟨hTVt, _, hUVt, hMVt⟩
    simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply, jetDt_apply,
      jetDx_apply, mfgLagrangian_apply, genYZLog_ηm, deriv_zlogz_on hux, deriv_log_on hp.2.2.2,
      hTt, hXt, hUt, hMt, hTx, hXx, hUx, hMx, hTu, hXu, hUu, hMu, hXm, hUm, hMm, hTVt, hUVt, hMVt,
      h0X, h0U, h0M]
    field_simp [hm0]; ring
  have hLie : IsLieSymmetry 1 (fun z ↦ z * Real.log z) (fun m ↦ m⁻¹) Ω (Set.Ioi 0) genYZLog :=
    bessel_hagen_isLieSymmetry
      (isOpen_univ.prod (isOpen_univ.prod (isOpen_univ.prod isOpen_Ioi))) isOpen_Ioi isOpen_Ioi
      (fun _ hp ↦ hp.2.2.2) one_ne_zero
      (contDiffOn_id.mul fun z hz ↦ (Real.contDiffAt_log.mpr (ne_of_gt hz)).contDiffWithinAt)
      (fun m hm ↦ (Real.contDiffAt_log.mpr (ne_of_gt hm)).contDiffWithinAt)
      (fun _ hm ↦ deriv_log_on hm) hDiv
  have hNotDom : ¬ ∃ Y ∈ Submodule.span ℝ ({genX1, genX2, genX3} : Set PointGenerator),
      ∀ p ∈ Ω, Y.ηm p = genYZLog.ηm p := by
    rintro ⟨Y, hY, hEq⟩
    have h1 := hEq (0, 0, 0, 1) ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, zero_lt_one⟩
    rw [(span_base_props hY).2 (0, 0, 0, 1), genYZLog_ηm] at h1; norm_num at h1
  exact ⟨hCoup, hConv, hNotListed, hLie, hDiv, fun h ↦ hNotDom ⟨genYZLog, h, fun _ _ ↦ rfl⟩,
    hNotDom⟩

/-- Erratum 2 counterexample: for quadratic `H(z) = z² / 2` and cubic coupling `f(m) = m³`
(`γ = 3 ≠ 2`), the scaling generator `genXa4 2 3` is an admitted Lie point symmetry outside
`span {genX1, genX2, genX3, genXc}` (even on `Ω`), omitted from the text of Theorem 4.1(c). -/
theorem erratum2_quadratic_power_scaling_counterexample :
    IsGenuinelyCoupled (fun z ↦ z ^ 2 / 2) (fun m ↦ m ^ 3) Set.univ (Set.Ioi 0) ∧
    IsLieSymmetry 1 (fun z ↦ z ^ 2 / 2) (fun m ↦ m ^ 3)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) Set.univ (genXa4 2 3) ∧
    genXa4 2 3 ∉ Submodule.span ℝ ({genX1, genX2, genX3, genXc} : Set PointGenerator) ∧
    (¬ ∃ Y ∈ Submodule.span ℝ ({genX1, genX2, genX3, genXc} : Set PointGenerator),
      ∀ p ∈ Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ),
        Y.ηm p = (genXa4 2 3).ηm p) := by
  set Ω : Set (ℝ × ℝ × ℝ × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0
  have hCoup : IsGenuinelyCoupled (fun z ↦ z ^ 2 / 2) (fun m ↦ m ^ 3) Set.univ (Set.Ioi 0) :=
    isGenuinelyCoupled_iff.mpr ⟨⟨0, Set.mem_univ _, by rw [deriv2_quad_half]; norm_num⟩,
      ⟨1, zero_lt_one, by rw [(hasDerivAt_pow 3 (1 : ℝ)).deriv]; norm_num⟩⟩
  have hLie : IsLieSymmetry 1 (fun z ↦ z ^ 2 / 2) (fun m ↦ m ^ 3) Ω Set.univ (genXa4 2 3) := by
    refine isLieSymmetry_iff.mpr
      ⟨isSmoothGenerator_genXa4 2 3 Ω, fun p _ ux _ ut mt mx utx mtx ↦ ?_⟩
    rcases gen_lin_partials (genXa4 2 3) p 2 0 0 0 0 1 0 0 0 0 0 0 0 0 0 (-(2 / 3))
      (fun q ↦ by rw [genXa4_ξt]; ring) (fun q ↦ by rw [genXa4_ξx]; ring)
      (fun q ↦ by rw [genXa4_ηu]; ring) (fun q ↦ by rw [genXa4_ηm]; ring) with
      ⟨⟨hTt, hXt, hUt, hMt⟩, ⟨hTx, hXx, hUx, hMx⟩, ⟨hTu, hXu, hUu, hMu⟩, ⟨hTm, hXm, hUm, hMm⟩,
        ⟨_, _, _, _⟩⟩
    have hf' : deriv (fun m : ℝ ↦ m ^ 3) p.2.2.2 = 3 * p.2.2.2 ^ 2 := by
      rw [(hasDerivAt_pow 3 p.2.2.2).deriv]; norm_num
    constructor
    · simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
        jetDxx_apply, mfgUxxSubst_apply, hTt, hXt, hUt, hMt, hTx, hXx, hUx, hMx, hTu, hXu, hUu, hMu,
        genXa4_ηm, pX_const _ p, pU_const _ p, pM_const _ p, deriv_quad_half, hf']
      ring
    · simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply,
        zetaUxx_apply, jetDt_apply, jetDx_apply, jetDxx_apply, mfgUxxSubst_apply,
        mfgMxxSubst_apply, hTt, hXt, hUt, hMt, hTx, hXx, hUx, hMx, hXu, hUu, hMu, hTm, hXm, hUm,
        hMm, genXa4_ηm, pX_const _ p, pU_const _ p, pM_const _ p, deriv_quad_half, deriv_id_fun,
        deriv_one_fun]
      ring
  have hNotDom : ¬ ∃ Y ∈ Submodule.span ℝ ({genX1, genX2, genX3, genXc} : Set PointGenerator),
      ∀ p ∈ Ω, Y.ηm p = (genXa4 2 3).ηm p := by
    rintro ⟨Y, hY, hEq⟩
    have h1 := hEq (0, 0, 0, 1) ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, zero_lt_one⟩
    rw [(span_base_xc_props hY).2 (0, 0, 0, 1), genXa4_ηm] at h1; norm_num at h1
  exact ⟨hCoup, hLie, fun h ↦ hNotDom ⟨genXa4 2 3, h, fun _ _ ↦ rfl⟩, hNotDom⟩

private lemma deriv_three_halves {z : ℝ} (hz : 0 < z) :
    deriv (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ (3 / 2 : ℝ)) z = z ^ (1 / 2 : ℝ) ∧
    deriv (deriv (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ (3 / 2 : ℝ))) z =
      (1 / 2 : ℝ) * z ^ (-(1 / 2) : ℝ) ∧
    deriv (deriv (deriv (fun y : ℝ ↦ (2 / 3 : ℝ) * y ^ (3 / 2 : ℝ)))) z =
      -(1 / 4 : ℝ) * z ^ (-(3 / 2) : ℝ) := by
  have hd1 : ∀ y ∈ Set.Ioi (0 : ℝ),
      deriv (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ (3 / 2 : ℝ)) y = y ^ (1 / 2 : ℝ) := fun y hy ↦
    (((Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl (ne_of_gt hy))).const_mul
      (2 / 3 : ℝ)).congr_deriv (by rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring)).deriv
  have hd2 : ∀ y ∈ Set.Ioi (0 : ℝ),
      deriv (deriv (fun s : ℝ ↦ (2 / 3 : ℝ) * s ^ (3 / 2 : ℝ))) y =
        (1 / 2 : ℝ) * y ^ (-(1 / 2) : ℝ) := fun y hy ↦ by
    rw [deriv_eq_of_eqOn isOpen_Ioi hy hd1]
    exact ((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hy))).congr_deriv
      (by rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num])).deriv
  refine ⟨hd1 z hz, hd2 z hz, ?_⟩
  rw [deriv_eq_of_eqOn isOpen_Ioi hz hd2]
  exact (((Real.hasDerivAt_rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl (ne_of_gt hz))).const_mul
    (1 / 2 : ℝ)).congr_deriv (by rw [show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num]; ring)).deriv

private lemma rpow_mul_self {x a b : ℝ} (hx : 0 < x) (hab : a + 1 = b) : x ^ a * x = x ^ b := by
  rw [← Real.rpow_add_one (ne_of_gt hx), hab]

private lemma isLieSymmetry_genXa4_three_halves {ε α γ : ℝ} (hε : 0 < ε) (hγ : γ ≠ 0) :
    IsLieSymmetry ε (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) (fun m ↦ α * m ^ γ)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) (genXa4 (3 / 2) γ) := by
  set Ω : Set (ℝ × ℝ × ℝ × ℝ) := Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0
  refine isLieSymmetry_iff.mpr ⟨isSmoothGenerator_genXa4 (3 / 2) γ Ω,
    fun p hp ux hux ut mt mx utx mtx ↦ ?_⟩
  rcases gen_lin_partials (genXa4 (3 / 2) γ) p 1 0 0 0 0 (1 / 2) 0 0 0 0 (-(1 / 2)) 0 0 0 0
    (-(3 / (2 * γ))) (fun q ↦ by rw [genXa4_ξt]; ring) (fun q ↦ by rw [genXa4_ξx]; ring)
    (fun q ↦ by rw [genXa4_ηu]; ring) (fun q ↦ by rw [genXa4_ηm]; ring) with
    ⟨⟨hTt, hXt, hUt, hMt⟩, ⟨hTx, hXx, hUx, hMx⟩, ⟨hTu, hXu, hUu, hMu⟩, ⟨hTm, hXm, hUm, hMm⟩,
      ⟨_, _, _, _⟩⟩
  rcases deriv_three_halves hux with ⟨hH1, hH2, hH3⟩
  have hε0 : ε ≠ 0 := ne_of_gt hε; have hmpos : 0 < p.2.2.2 := hp.2.2.2
  have hf' : deriv (fun m : ℝ ↦ α * m ^ γ) p.2.2.2 = α * γ * p.2.2.2 ^ (γ - 1) :=
    (((Real.hasDerivAt_rpow_const (p := γ) (Or.inl (ne_of_gt hmpos))).const_mul α).congr_deriv
      (by ring)).deriv
  have hux1 : ux ^ (1 / 2 : ℝ) * ux = ux ^ (3 / 2 : ℝ) := rpow_mul_self hux (by norm_num)
  have hux2 : ux ^ (-(1 / 2) : ℝ) * ux = ux ^ (1 / 2 : ℝ) := rpow_mul_self hux (by norm_num)
  have hux3 : ux ^ (-(3 / 2) : ℝ) * ux = ux ^ (-(1 / 2) : ℝ) := rpow_mul_self hux (by norm_num)
  constructor
  · simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
      jetDxx_apply, mfgUxxSubst_apply, hTt, hXt, hUt, hMt, hTx, hXx, hUx, hMx, hTu, hXu, hUu, hMu,
      genXa4_ηm, pX_const _ p, pU_const _ p, pM_const _ p, hH1, hf']
    field_simp [hε0, hγ]
    linear_combination -6 * hux1 + 9 * α * rpow_mul_self hmpos (sub_add_cancel γ 1)
  · simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply,
      zetaUxx_apply, jetDt_apply, jetDx_apply, jetDxx_apply, mfgUxxSubst_apply, mfgMxxSubst_apply,
      hTt, hXt, hUt, hMt, hTx, hXx, hUx, hMx, hXu, hUu, hMu, hTm, hXm, hUm, hMm, genXa4_ηm,
      pX_const _ p, pU_const _ p, pM_const _ p, hH1, hH2, hH3]
    field_simp [hε0, hγ]
    linear_combination 24 * ε ^ 2 * γ * mx * hux2 +
      12 * ε * γ * p.2.2.2 * (ut - 2 / 3 * ux ^ (3 / 2 : ℝ) + α * p.2.2.2 ^ γ) * hux3

private lemma no_divSym_three_halves {ε γ c w : ℝ} {F : ℝ → ℝ}
    (hε : 0 < ε) (hγ : γ ≠ 0) (hc : c ≠ 0)
    (hFrel : (3 * c / (2 * γ)) * deriv F 1 - (3 * c / 2 + 3 * c / (2 * γ)) * F 1 - w = 0) :
    ¬ ∃ Vt Vx, IsDivergenceSymmetry ε (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) F
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0)
      (c • genXa4 (3 / 2) γ) Vt Vx := by
  set H : ℝ → ℝ := fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)
  set p₀ : ℝ × ℝ × ℝ × ℝ := (0, 0, 0, 1)
  have hp₀ : p₀ ∈ Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ) :=
    ⟨Set.mem_univ _, Set.mem_univ _, Set.mem_univ _, zero_lt_one⟩
  set Wt : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ w * p.1
  have hscale : ∀ ux ∈ Set.Ioi (0 : ℝ), ∀ ut mt mx : ℝ,
      divSymResidual ε H F (c • genXa4 (3 / 2) γ) Wt 0 p₀ ut mt ux mx =
        (-(3 * c) / (2 * γ)) * mfgLagrangian ε H F p₀.1 p₀.2.1 p₀.2.2.1 p₀.2.2.2 ut mt ux mx := by
    intro ux hux ut mt mx
    have hH1 : deriv H ux = ux ^ (1 / 2 : ℝ) := (deriv_three_halves hux).1
    have hux1 : ux ^ (1 / 2 : ℝ) * ux = ux ^ (3 / 2 : ℝ) := rpow_mul_self hux (by norm_num)
    rcases gen_lin_partials (c • genXa4 (3 / 2) γ) p₀ c 0 0 0 0 (c / 2) 0 0 0 0 (-(c / 2)) 0
      0 0 0 (-(3 * c / (2 * γ)))
      (fun q ↦ by simp only [smul_ξt, Pi.smul_apply, smul_eq_mul, genXa4_ξt]; ring)
      (fun q ↦ by simp only [smul_ξx, Pi.smul_apply, smul_eq_mul, genXa4_ξx]; ring)
      (fun q ↦ by simp only [smul_ηu, Pi.smul_apply, smul_eq_mul, genXa4_ηu]; ring)
      (fun q ↦ by simp only [smul_ηm, Pi.smul_apply, smul_eq_mul, genXa4_ηm]; ring) with
      ⟨⟨hTt, hXt, hUt, hMt⟩, ⟨hTx, hXx, hUx, hMx⟩, ⟨hTu, hXu, hUu, hMu⟩, ⟨_, hXm, hUm, hMm⟩,
        ⟨_, h0X, h0U, h0M⟩⟩
    rcases lin_partials (g := Wt) w 0 0 0 (fun q ↦ by dsimp only [Wt]; ring) with
      ⟨hTWt, _, hUWt, hMWt⟩
    simp only [divSymResidual_apply, zetaUt_apply, zetaUx_apply, zetaMx_apply, jetDt_apply,
      jetDx_apply, mfgLagrangian_apply, hTt, hXt, hUt, hMt, hTx, hXx, hUx, hMx, hTu, hXu, hUu, hMu,
      hXm, hUm, hMm, hTWt, hUWt, hMWt, h0X, h0U, h0M, hH1]
    simp only [smul_ηm, Pi.smul_apply, smul_eq_mul, genXa4_ηm]
    dsimp only [p₀, H]
    have hF' : 3 * c * deriv F 1 - (3 * c * γ + 3 * c) * F 1 - 2 * γ * w = 0 := by
      have h' := hFrel; field_simp [hγ] at h'; linear_combination h'
    field_simp [hγ]
    linear_combination -6 * γ * c * hux1 + 3 * hF'
  exact not_isDivergenceSymmetry_of_scale_lagrangian (ne_of_gt hε)
    (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hc)) (mul_ne_zero two_ne_zero hγ))
    hp₀ (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num)
    hscale

private lemma coupled_three_halves {α γ : ℝ} (hα : α ≠ 0) (hγ : γ ≠ 0) :
    IsGenuinelyCoupled (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) (fun m ↦ α * m ^ γ)
      (Set.Ioi 0) (Set.Ioi 0) := by
  refine isGenuinelyCoupled_iff.mpr ⟨⟨1, zero_lt_one, ?_⟩, ⟨1, zero_lt_one, ?_⟩⟩
  · rw [(deriv_three_halves zero_lt_one).2.1, Real.one_rpow]; norm_num
  · have hf1 : deriv (fun m : ℝ ↦ α * m ^ γ) 1 = α * γ :=
      (((Real.hasDerivAt_rpow_const (p := γ) (Or.inl one_ne_zero)).const_mul α).congr_deriv
        (by rw [Real.one_rpow]; ring)).deriv
    rw [hf1]; exact mul_ne_zero hα hγ

/-- Erratum 3 counterexample (general `γ ≠ 0, -1`): at the singular power exponent `p = 3/2`, the
denominator `2p - 3` in `γ_* = p / (2p - 3)` vanishes; for `H(z) = (2/3) z^{3/2}` and
`f(m) = α m^γ` (`α ≠ 0`, `γ ≠ 0, -1`), the system is genuinely coupled and admits `genXa4 (3/2) γ`
as a Lie point symmetry, yet no nonzero multiple `c • genXa4 (3/2) γ` is a divergence symmetry. -/
theorem erratum3_power_three_halves_counterexample {ε α γ : ℝ}
    (hε : 0 < ε) (hα : α ≠ 0) (hγ : γ ≠ 0) (hγ1 : γ ≠ -1) :
    (2 : ℝ) * (3 / 2 : ℝ) - 3 = 0 ∧
    IsGenuinelyCoupled (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) (fun m ↦ α * m ^ γ)
      (Set.Ioi 0) (Set.Ioi 0) ∧
    IsLieSymmetry ε (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) (fun m ↦ α * m ^ γ)
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) (genXa4 (3 / 2) γ) ∧
    ∀ c : ℝ, c ≠ 0 →
      ¬ ∃ Vt Vx, IsDivergenceSymmetry ε (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ))
        (fun m ↦ (α / (γ + 1)) * m ^ (γ + 1))
        (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0)
        (c • genXa4 (3 / 2) γ) Vt Vx := by
  have hγ1' : γ + 1 ≠ 0 := by intro h; exact hγ1 (by linarith)
  refine ⟨by norm_num, coupled_three_halves hα hγ, isLieSymmetry_genXa4_three_halves hε hγ,
    fun c hc ↦ ?_⟩
  have hF1 : deriv (fun m : ℝ ↦ (α / (γ + 1)) * m ^ (γ + 1)) 1 = α :=
    (((Real.hasDerivAt_rpow_const (p := γ + 1) (Or.inl one_ne_zero)).const_mul
      (α / (γ + 1))).congr_deriv (by rw [Real.one_rpow]; field_simp [hγ1'])).deriv
  have hFrel : (3 * c / (2 * γ)) * deriv (fun m : ℝ ↦ (α / (γ + 1)) * m ^ (γ + 1)) 1 -
      (3 * c / 2 + 3 * c / (2 * γ)) * ((α / (γ + 1)) * (1 : ℝ) ^ (γ + 1)) - 0 = 0 := by
    rw [hF1, Real.one_rpow]; field_simp [hγ, hγ1']; ring
  exact no_divSym_three_halves hε hγ hc hFrel

/-- Erratum 3 companion counterexample for `γ = -1` (`f(m) = α m⁻¹`, `F(m) = α ln m`):
even in the logarithmic-potential case `γ = -1`, no nonzero multiple of `genXa4 (3/2) (-1)` is a
divergence symmetry for `H(z) = (2/3) z^{3/2}`. -/
theorem erratum3_power_three_halves_log_counterexample {ε α : ℝ}
    (hε : 0 < ε) (hα : α ≠ 0) :
    IsGenuinelyCoupled (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) (fun m ↦ α * m ^ (-1 : ℝ))
      (Set.Ioi 0) (Set.Ioi 0) ∧
    IsLieSymmetry ε (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ)) (fun m ↦ α * m ^ (-1 : ℝ))
      (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0) (genXa4 (3 / 2) (-1)) ∧
    ∀ c : ℝ, c ≠ 0 →
      ¬ ∃ Vt Vx, IsDivergenceSymmetry ε (fun z ↦ (2 / 3 : ℝ) * z ^ (3 / 2 : ℝ))
        (fun m ↦ α * Real.log m)
        (Set.univ ×ˢ Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (Set.Ioi 0)
        (c • genXa4 (3 / 2) (-1)) Vt Vx := by
  refine ⟨coupled_three_halves hα (by norm_num), isLieSymmetry_genXa4_three_halves hε (by norm_num),
    fun c hc ↦ ?_⟩
  have hF1 : deriv (fun m : ℝ ↦ α * Real.log m) 1 = α :=
    (((Real.hasDerivAt_log one_ne_zero).const_mul α).congr_deriv (by ring)).deriv
  exact no_divSym_three_halves (w := -(3 / 2) * c * α) hε (by norm_num) hc
    (by rw [hF1, Real.log_one]; ring)

end

end Papers.arxiv_2305_06871
