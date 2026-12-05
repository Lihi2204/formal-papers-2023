module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v1), https://arxiv.org/abs/2305.18155v1, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Two-Point Ward Operators & Power-Exponential Ansatz (`arXiv:2305.18155v1`, Sec. 5)

Shared differential Ward operators and the power-exponential two-point kernel used in Section 5
(`sec:cov-2point`) of Henkel and Stoimenov,
*Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model*
(`arXiv:2305.18155v1`, *Nucl. Phys. B* **997**, 116379 (2023)):
1. Four-variable coordinate derivatives (`dt4A`, `dt4B`, `dq4A`, `dq4Asq`, `dp4A`, `dp4Asq`).
2. Full and reduced two-point Ward operators `mcTwoPtFullOp`, `msTwoPtFullOp`,
   `mcTwoPtWard`, `msTwoPtWard`, `msTwoPtWardRadial`, and radial bridge `msTwoPtWard_eq_radial`.
3. Distributional integration-by-parts reduction along momentum conservation `q_a + q_b = 0`.
4. General power-exponential two-point Ward ansatz `twoPtPowerExpKernel` and its partial
   derivatives.
5. Chain-rule (`hasDerivAt_sub_comp`, `hasDerivAt_const_sub_comp`, `hasDerivAt_sq_comp`),
   power-derivative (`ofReal_cpow_hasDerivAt`), and integrating-factor ODE (`ode_mul_const_on_Ioi`)
   helpers shared across the Ward PDE files.

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open MeasureTheory Set Complex
open scoped Topology

section TwoPointWardOps

/-- Chain-rule derivative for $x \mapsto f(x^2)$ at $p$. -/
theorem hasDerivAt_sq_comp {f : ℝ → ℂ} {d : ℂ} {p : ℝ} (hf : HasDerivAt f d (p ^ 2)) :
    HasDerivAt (fun x : ℝ => f (x ^ 2)) ((2 * p : ℝ) • d) p :=
  (HasDerivAt.scomp (h := fun x : ℝ => x ^ 2) p hf (hasDerivAt_pow 2 p)).congr_deriv
    (by simp only [real_smul]; push_cast; ring)

/-- Coordinate partial derivative $\partial_{t_a} G(t_a, t_b, q, p)$. -/
def dt4A (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) : ℂ := deriv (fun s => G (s, t_b, q, p)) t_a
theorem dt4A_def (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) :
    dt4A G t_a t_b q p = deriv (fun s => G (s, t_b, q, p)) t_a := by rfl
/-- Coordinate partial derivative $\partial_{t_b} G(t_a, t_b, q, p)$. -/
def dt4B (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) : ℂ := deriv (fun s => G (t_a, s, q, p)) t_b
theorem dt4B_def (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) :
    dt4B G t_a t_b q p = deriv (fun s => G (t_a, s, q, p)) t_b := by rfl
/-- Coordinate partial derivative $\partial_q G(t_a, t_b, q, p)$. -/
def dq4A (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) : ℂ := deriv (fun r => G (t_a, t_b, r, p)) q
theorem dq4A_def (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) :
    dq4A G t_a t_b q p = deriv (fun r => G (t_a, t_b, r, p)) q := by rfl
/-- Second derivative $\partial_q^2 G(t_a, t_b, q, p)$. -/
def dq4Asq (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) : ℂ := deriv (fun r => dq4A G t_a t_b r p) q
theorem dq4Asq_def (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) :
    dq4Asq G t_a t_b q p = deriv (fun r => dq4A G t_a t_b r p) q := by rfl
/-- Coordinate partial derivative $\partial_p G(t_a, t_b, q, p)$. -/
def dp4A (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) : ℂ := deriv (fun r => G (t_a, t_b, q, r)) p
theorem dp4A_def (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) :
    dp4A G t_a t_b q p = deriv (fun r => G (t_a, t_b, q, r)) p := by rfl
/-- Second derivative $\partial_p^2 G(t_a, t_b, q, p)$. -/
def dp4Asq (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) : ℂ := deriv (fun r => dp4A G t_a t_b q r) p
theorem dp4Asq_def (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) :
    dp4Asq G t_a t_b q p = deriv (fun r => dp4A G t_a t_b q r) p := by rfl

/-- Unreduced two-point meta-conformal Ward operator summing `mcGenOp` on $(t_a, q_a)$ and
$(t_b, q_b)$. -/
def mcTwoPtFullOp (β_a β_b : ℂ) (par_a par_b : OpParams) (tag : MCGenTag)
    (F : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q_a q_b : ℝ) : ℂ :=
  mcGenOp β_a par_a tag (fun p => F (p.1, t_b, p.2, q_b)) (t_a, q_a) +
    mcGenOp β_b par_b tag (fun p => F (t_a, p.1, q_a, p.2)) (t_b, q_b)
theorem mcTwoPtFullOp_def (β_a β_b : ℂ) (par_a par_b : OpParams) (tag : MCGenTag)
    (F : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q_a q_b : ℝ) :
    mcTwoPtFullOp β_a β_b par_a par_b tag F t_a t_b q_a q_b =
      mcGenOp β_a par_a tag (fun p => F (p.1, t_b, p.2, q_b)) (t_a, q_a) +
        mcGenOp β_b par_b tag (fun p => F (t_a, p.1, q_a, p.2)) (t_b, q_b) := by rfl
/-- Unreduced two-point meta-Schrödinger Ward operator summing `msGenOp` on $(t_a, q_a, p_a)$
and $(t_b, q_b, p_b)$. -/
def msTwoPtFullOp (β_a β_b mass_a mass_b : ℂ) (par_a par_b : OpParams) (tag : MSGenTag)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q_a q_b p_a p_b : ℝ) : ℂ :=
  msGenOp β_a mass_a par_a tag (fun x => F (x.1, t_b, x.2.1, q_b, x.2.2, p_b)) (t_a, q_a, p_a) +
    msGenOp β_b mass_b par_b tag (fun x => F (t_a, x.1, q_a, x.2.1, p_a, x.2.2)) (t_b, q_b, p_b)
theorem msTwoPtFullOp_def (β_a β_b mass_a mass_b : ℂ) (par_a par_b : OpParams) (tag : MSGenTag)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q_a q_b p_a p_b : ℝ) :
    msTwoPtFullOp β_a β_b mass_a mass_b par_a par_b tag F t_a t_b q_a q_b p_a p_b =
      msGenOp β_a mass_a par_a tag (fun x => F (x.1, t_b, x.2.1, q_b, x.2.2, p_b))
          (t_a, q_a, p_a) +
        msGenOp β_b mass_b par_b tag (fun x => F (t_a, x.1, q_a, x.2.1, p_a, x.2.2))
          (t_b, q_b, p_b) := by rfl

/-- Spatial translation covariance (`Y_{-1}`) on `mcTwoPtFullOp` forces $q_a + q_b = 0$. -/
theorem mcTwoPtFullOp_ym1 (β_a β_b : ℂ) (par_a par_b : OpParams) (F : ℝ × ℝ × ℝ × ℝ → ℂ)
    (t_a t_b q_a q_b : ℝ) :
    mcTwoPtFullOp β_a β_b par_a par_b .ym1 F t_a t_b q_a q_b =
      -Complex.I * ((q_a + q_b : ℝ) : ℂ) * F (t_a, t_b, q_a, q_b) := by
  rw [mcTwoPtFullOp_def, mcGenOp_def, mcGenOp_def]; push_cast; ring

/-- Momentum and mass conservation identities for `msTwoPtFullOp`. -/
theorem msTwoPtFullOp_conservation (β_a β_b mass_a mass_b : ℂ) (par_a par_b : OpParams)
    (F : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q_a q_b p_a p_b : ℝ) :
    (msTwoPtFullOp β_a β_b mass_a mass_b par_a par_b .ym1 F t_a t_b q_a q_b p_a p_b =
      -Complex.I * ((q_a + q_b : ℝ) : ℂ) * F (t_a, t_b, q_a, q_b, p_a, p_b)) ∧
    (msTwoPtFullOp β_a β_b mass_a mass_b par_a par_b .ypm F t_a t_b q_a q_b p_a p_b =
      -Complex.I * ((p_a + p_b : ℝ) : ℂ) * F (t_a, t_b, q_a, q_b, p_a, p_b)) ∧
    (msTwoPtFullOp β_a β_b mass_a mass_b par_a par_b .m0 F t_a t_b q_a q_b p_a p_b =
      -(mass_a + mass_b) * F (t_a, t_b, q_a, q_b, p_a, p_b)) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [msTwoPtFullOp_def, msGenOp_def, msGenOp_def] <;> push_cast <;> ring

/-- Reduced two-point meta-conformal Ward operator acting on $G(t_a, t_b, q_a)$ after
distributional reduction along $\delta(q_a + q_b)$ with $\beta_a = \beta_b = \beta$. -/
def mcTwoPtWard (β : ℂ) (par_a par_b : OpParams) :
    MCGenTag → (ℝ × ℝ × ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ
  | .xm1 => fun G a b q => -dt3 G a b q + (par_a.xi / (a : ℂ)) * G (a, b, q) - dq3 G a b q +
      (par_b.xi / (b : ℂ)) * G (a, b, q)
  | .x0 => fun G a b q => -(a : ℂ) * dt3 G a b q - (b : ℂ) * dq3 G a b q + (q : ℂ) * dp3 G a b q +
      (-par_a.delta - par_b.delta + par_a.xi + par_b.xi + 1) * G (a, b, q)
  | .x1 => fun G a b q => -((a : ℂ) ^ 2) * dt3 G a b q - ((b : ℂ) ^ 2) * dq3 G a b q + I * β *
      (q : ℂ) * dp3sq G a b q + 2 * (a : ℂ) * (q : ℂ) * dp3 G a b q - 2 * I * (par_a.gamma - β) *
      dp3 G a b q - (2 * par_a.delta - par_a.xi - 2) * (a : ℂ) * G (a, b, q) - (2 * par_b.delta -
      par_b.xi) * (b : ℂ) * G (a, b, q)
  | .ym1 => fun _ _ _ _ => 0
  | .y0 => fun G a b q => -I * ((a : ℂ) - (b : ℂ)) * (q : ℂ) * G (a, b, q) + β * (q : ℂ) *
      dp3 G a b q - (par_a.gamma + par_b.gamma - β) * G (a, b, q)
  | .y1 => fun G a b q => -I * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) * (q : ℂ) * G (a, b, q) + 2 * β *
      (a : ℂ) * (q : ℂ) * dp3 G a b q - 2 * I * β * (par_a.gamma - β) * dp3 G a b q + I *
      (β ^ 2) * (q : ℂ) * dp3sq G a b q - 2 * (a : ℂ) * (par_a.gamma - β) * G (a, b, q) - 2 *
      (b : ℂ) * par_b.gamma * G (a, b, q)
theorem mcTwoPtWard_def (β : ℂ) (par_a par_b : OpParams) (tag : MCGenTag)
    (G : ℝ × ℝ × ℝ → ℂ) (t_a t_b q : ℝ) :
    mcTwoPtWard β par_a par_b tag G t_a t_b q = match tag with
      | .xm1 => -dt3 G t_a t_b q + (par_a.xi / (t_a : ℂ)) * G (t_a, t_b, q) - dq3 G t_a t_b q +
          (par_b.xi / (t_b : ℂ)) * G (t_a, t_b, q)
      | .x0 => -(t_a : ℂ) * dt3 G t_a t_b q - (t_b : ℂ) * dq3 G t_a t_b q + (q : ℂ) *
          dp3 G t_a t_b q + (-par_a.delta - par_b.delta + par_a.xi + par_b.xi + 1) *
          G (t_a, t_b, q)
      | .x1 => -((t_a : ℂ) ^ 2) * dt3 G t_a t_b q - ((t_b : ℂ) ^ 2) * dq3 G t_a t_b q +
          Complex.I * β * (q : ℂ) * dp3sq G t_a t_b q + 2 * (t_a : ℂ) * (q : ℂ) * dp3 G t_a t_b q -
          2 * Complex.I * (par_a.gamma - β) * dp3 G t_a t_b q - (2 * par_a.delta - par_a.xi - 2) *
          (t_a : ℂ) * G (t_a, t_b, q) - (2 * par_b.delta - par_b.xi) * (t_b : ℂ) * G (t_a, t_b, q)
      | .ym1 => 0
      | .y0 => -Complex.I * ((t_a : ℂ) - (t_b : ℂ)) * (q : ℂ) * G (t_a, t_b, q) + β * (q : ℂ) *
          dp3 G t_a t_b q - (par_a.gamma + par_b.gamma - β) * G (t_a, t_b, q)
      | .y1 => -Complex.I * ((t_a : ℂ) ^ 2 - (t_b : ℂ) ^ 2) * (q : ℂ) * G (t_a, t_b, q) + 2 * β *
          (t_a : ℂ) * (q : ℂ) * dp3 G t_a t_b q - 2 * Complex.I * β * (par_a.gamma - β) *
          dp3 G t_a t_b q + Complex.I * (β ^ 2) * (q : ℂ) * dp3sq G t_a t_b q - 2 * (t_a : ℂ) *
          (par_a.gamma - β) * G (t_a, t_b, q) - 2 * (t_b : ℂ) * par_b.gamma * G (t_a, t_b, q) := by
  cases tag <;> rfl

/-- Reduced 1D transverse two-point meta-Schrödinger Ward operator acting on
$G(t_a, t_b, q_a, p_a)$ (including the repaired $-3/2$ shift in $X_0$). -/
def msTwoPtWard (β mass : ℂ) (par_a par_b : OpParams) :
    MSGenTag → (ℝ × ℝ × ℝ × ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℂ
  | .xm1 => fun G a b q p => -dt4A G a b q p + (par_a.xi / (a : ℂ)) * G (a, b, q, p) -
      dt4B G a b q p + (par_b.xi / (b : ℂ)) * G (a, b, q, p)
  | .x0 => fun G a b q p => -(a : ℂ) * dt4A G a b q p - (b : ℂ) * dt4B G a b q p + (q : ℂ) *
      dq4A G a b q p + ((p : ℂ) / 2) * dp4A G a b q p +
      (-par_a.delta - par_b.delta + par_a.xi + par_b.xi + (3 / 2 : ℂ)) * G (a, b, q, p)
  | .x1 => fun G a b q p => -((a : ℂ) ^ 2) * dt4A G a b q p - ((b : ℂ) ^ 2) * dt4B G a b q p +
      I * β * (q : ℂ) * dq4Asq G a b q p + 2 * (a : ℂ) * (q : ℂ) * dq4A G a b q p - 2 * I *
      (par_a.gamma - β) * dq4A G a b q p + (a : ℂ) * (p : ℂ) * dp4A G a b q p + (mass / 2) *
      dp4Asq G a b q p - (2 * par_a.delta - par_a.xi - 3) * (a : ℂ) * G (a, b, q, p) -
      (2 * par_b.delta - par_b.xi) * (b : ℂ) * G (a, b, q, p)
  | .y0 => fun G a b q p => -I * ((a : ℂ) - (b : ℂ)) * (q : ℂ) * G (a, b, q, p) + β * (q : ℂ) *
      dq4A G a b q p - (par_a.gamma + par_b.gamma - β) * G (a, b, q, p)
  | .y1 => fun G a b q p => -I * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) * (q : ℂ) * G (a, b, q, p) + 2 * β *
      (a : ℂ) * (q : ℂ) * dq4A G a b q p - 2 * I * β * (par_a.gamma - β) * dq4A G a b q p + I *
      (β ^ 2) * (q : ℂ) * dq4Asq G a b q p - 2 * (a : ℂ) * (par_a.gamma - β) * G (a, b, q, p) -
      2 * (b : ℂ) * par_b.gamma * G (a, b, q, p)
  | .ypp => fun G a b q p =>
      -I * ((a : ℂ) - (b : ℂ)) * (p : ℂ) * G (a, b, q, p) - I * mass * dp4A G a b q p
  | .ym1 | .ypm | .m0 => fun _ _ _ _ _ => 0
theorem msTwoPtWard_def (β mass : ℂ) (par_a par_b : OpParams) (tag : MSGenTag)
    (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q p : ℝ) :
    msTwoPtWard β mass par_a par_b tag G t_a t_b q p = match tag with
      | .xm1 => -dt4A G t_a t_b q p + (par_a.xi / (t_a : ℂ)) * G (t_a, t_b, q, p) -
          dt4B G t_a t_b q p + (par_b.xi / (t_b : ℂ)) * G (t_a, t_b, q, p)
      | .x0 => -(t_a : ℂ) * dt4A G t_a t_b q p - (t_b : ℂ) * dt4B G t_a t_b q p + (q : ℂ) *
          dq4A G t_a t_b q p + ((p : ℂ) / 2) * dp4A G t_a t_b q p + (-par_a.delta - par_b.delta +
          par_a.xi + par_b.xi + (3 / 2 : ℂ)) * G (t_a, t_b, q, p)
      | .x1 => -((t_a : ℂ) ^ 2) * dt4A G t_a t_b q p - ((t_b : ℂ) ^ 2) * dt4B G t_a t_b q p +
          Complex.I * β * (q : ℂ) * dq4Asq G t_a t_b q p + 2 * (t_a : ℂ) * (q : ℂ) *
          dq4A G t_a t_b q p - 2 * Complex.I * (par_a.gamma - β) * dq4A G t_a t_b q p +
          (t_a : ℂ) * (p : ℂ) * dp4A G t_a t_b q p + (mass / 2) * dp4Asq G t_a t_b q p -
          (2 * par_a.delta - par_a.xi - 3) * (t_a : ℂ) * G (t_a, t_b, q, p) -
          (2 * par_b.delta - par_b.xi) * (t_b : ℂ) * G (t_a, t_b, q, p)
      | .y0 => -Complex.I * ((t_a : ℂ) - (t_b : ℂ)) * (q : ℂ) * G (t_a, t_b, q, p) + β * (q : ℂ) *
          dq4A G t_a t_b q p - (par_a.gamma + par_b.gamma - β) * G (t_a, t_b, q, p)
      | .y1 => -Complex.I * ((t_a : ℂ) ^ 2 - (t_b : ℂ) ^ 2) * (q : ℂ) * G (t_a, t_b, q, p) + 2 *
          β * (t_a : ℂ) * (q : ℂ) * dq4A G t_a t_b q p - 2 * Complex.I * β * (par_a.gamma - β) *
          dq4A G t_a t_b q p + Complex.I * (β ^ 2) * (q : ℂ) * dq4Asq G t_a t_b q p - 2 *
          (t_a : ℂ) * (par_a.gamma - β) * G (t_a, t_b, q, p) - 2 * (t_b : ℂ) * par_b.gamma *
          G (t_a, t_b, q, p)
      | .ypp => -Complex.I * ((t_a : ℂ) - (t_b : ℂ)) * (p : ℂ) * G (t_a, t_b, q, p) -
          Complex.I * mass * dp4A G t_a t_b q p
      | .ym1 | .ypm | .m0 => 0 := by cases tag <;> rfl

/-- Reduced rotationally invariant two-point meta-Schrödinger Ward operator in arbitrary
transverse dimension $d_\perp$, acting on $G(t_a, t_b, q_a, p_\perp^2)$. -/
def msTwoPtWardRadial (dPerp β mass : ℂ) (par_a par_b : OpParams) :
    MSGenTag → (ℝ × ℝ × ℝ × ℝ → ℂ) → ℝ → ℝ → ℝ → ℝ → ℂ
  | .xm1 => fun G a b q s => -dt4A G a b q s + (par_a.xi / (a : ℂ)) * G (a, b, q, s) -
      dt4B G a b q s + (par_b.xi / (b : ℂ)) * G (a, b, q, s)
  | .x0 => fun G a b q s => -(a : ℂ) * dt4A G a b q s - (b : ℂ) * dt4B G a b q s + (q : ℂ) *
      dq4A G a b q s + (s : ℂ) * dp4A G a b q s +
      (-par_a.delta - par_b.delta + par_a.xi + par_b.xi + 1 + dPerp / 2) * G (a, b, q, s)
  | .x1 => fun G a b q s => -((a : ℂ) ^ 2) * dt4A G a b q s - ((b : ℂ) ^ 2) * dt4B G a b q s +
      I * β * (q : ℂ) * dq4Asq G a b q s + 2 * (a : ℂ) * (q : ℂ) * dq4A G a b q s - 2 * I *
      (par_a.gamma - β) * dq4A G a b q s + 2 * (a : ℂ) * (s : ℂ) * dp4A G a b q s + mass * dPerp *
      dp4A G a b q s + 2 * mass * (s : ℂ) * dp4Asq G a b q s - (2 * par_a.delta - par_a.xi - (2 +
      dPerp)) * (a : ℂ) * G (a, b, q, s) - (2 * par_b.delta - par_b.xi) * (b : ℂ) * G (a, b, q, s)
  | .y0 => fun G a b q s => -I * ((a : ℂ) - (b : ℂ)) * (q : ℂ) * G (a, b, q, s) + β * (q : ℂ) *
      dq4A G a b q s - (par_a.gamma + par_b.gamma - β) * G (a, b, q, s)
  | .y1 => fun G a b q s => -I * ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) * (q : ℂ) * G (a, b, q, s) + 2 * β *
      (a : ℂ) * (q : ℂ) * dq4A G a b q s - 2 * I * β * (par_a.gamma - β) * dq4A G a b q s + I *
      (β ^ 2) * (q : ℂ) * dq4Asq G a b q s - 2 * (a : ℂ) * (par_a.gamma - β) * G (a, b, q, s) -
      2 * (b : ℂ) * par_b.gamma * G (a, b, q, s)
  | .ypp => fun G a b q s =>
      -I * ((a : ℂ) - (b : ℂ)) * G (a, b, q, s) - 2 * I * mass * dp4A G a b q s
  | .ym1 | .ypm | .m0 => fun _ _ _ _ _ => 0
theorem msTwoPtWardRadial_def (dPerp β mass : ℂ) (par_a par_b : OpParams) (tag : MSGenTag)
    (G : ℝ × ℝ × ℝ × ℝ → ℂ) (t_a t_b q pSq : ℝ) :
    msTwoPtWardRadial dPerp β mass par_a par_b tag G t_a t_b q pSq = match tag with
      | .xm1 => -dt4A G t_a t_b q pSq + (par_a.xi / (t_a : ℂ)) * G (t_a, t_b, q, pSq) -
          dt4B G t_a t_b q pSq + (par_b.xi / (t_b : ℂ)) * G (t_a, t_b, q, pSq)
      | .x0 => -(t_a : ℂ) * dt4A G t_a t_b q pSq - (t_b : ℂ) * dt4B G t_a t_b q pSq + (q : ℂ) *
          dq4A G t_a t_b q pSq + (pSq : ℂ) * dp4A G t_a t_b q pSq + (-par_a.delta - par_b.delta +
          par_a.xi + par_b.xi + 1 + dPerp / 2) * G (t_a, t_b, q, pSq)
      | .x1 => -((t_a : ℂ) ^ 2) * dt4A G t_a t_b q pSq - ((t_b : ℂ) ^ 2) * dt4B G t_a t_b q pSq +
          Complex.I * β * (q : ℂ) * dq4Asq G t_a t_b q pSq + 2 * (t_a : ℂ) * (q : ℂ) *
          dq4A G t_a t_b q pSq - 2 * Complex.I * (par_a.gamma - β) * dq4A G t_a t_b q pSq + 2 *
          (t_a : ℂ) * (pSq : ℂ) * dp4A G t_a t_b q pSq + mass * dPerp * dp4A G t_a t_b q pSq + 2 *
          mass * (pSq : ℂ) * dp4Asq G t_a t_b q pSq - (2 * par_a.delta - par_a.xi - (2 + dPerp)) *
          (t_a : ℂ) * G (t_a, t_b, q, pSq) - (2 * par_b.delta - par_b.xi) * (t_b : ℂ) *
          G (t_a, t_b, q, pSq)
      | .y0 => -Complex.I * ((t_a : ℂ) - (t_b : ℂ)) * (q : ℂ) * G (t_a, t_b, q, pSq) + β *
          (q : ℂ) * dq4A G t_a t_b q pSq - (par_a.gamma + par_b.gamma - β) * G (t_a, t_b, q, pSq)
      | .y1 => -Complex.I * ((t_a : ℂ) ^ 2 - (t_b : ℂ) ^ 2) * (q : ℂ) * G (t_a, t_b, q, pSq) + 2 *
          β * (t_a : ℂ) * (q : ℂ) * dq4A G t_a t_b q pSq - 2 * Complex.I * β * (par_a.gamma - β) *
          dq4A G t_a t_b q pSq + Complex.I * (β ^ 2) * (q : ℂ) * dq4Asq G t_a t_b q pSq - 2 *
          (t_a : ℂ) * (par_a.gamma - β) * G (t_a, t_b, q, pSq) - 2 * (t_b : ℂ) * par_b.gamma *
          G (t_a, t_b, q, pSq)
      | .ypp => -Complex.I * ((t_a : ℂ) - (t_b : ℂ)) * G (t_a, t_b, q, pSq) -
          2 * Complex.I * mass * dp4A G t_a t_b q pSq
      | .ym1 | .ypm | .m0 => 0 := by cases tag <;> rfl

/-- Bridge reducing 1D `msTwoPtWard` on $p \mapsto g(t_a, t_b, q, p^2)$ to
`msTwoPtWardRadial 1`. -/
theorem msTwoPtWard_eq_radial (β mass : ℂ) (par_a par_b : OpParams) (tag : MSGenTag)
    (g : ℝ × ℝ × ℝ × ℝ → ℂ) {t_a t_b q p : ℝ}
    (hp : ∀ r : ℝ, DifferentiableAt ℝ (fun s => g (t_a, t_b, q, s)) r)
    (hp2 : DifferentiableAt ℝ (fun s => dp4A g t_a t_b q s) (p ^ 2)) :
    msTwoPtWard β mass par_a par_b tag (fun (a, b, r, x) => g (a, b, r, x ^ 2)) t_a t_b q p =
      if tag = .ypp then (p : ℂ) * msTwoPtWardRadial 1 β mass par_a par_b tag g t_a t_b q (p ^ 2)
      else msTwoPtWardRadial 1 β mass par_a par_b tag g t_a t_b q (p ^ 2) := by
  let f : ℝ × ℝ × ℝ × ℝ → ℂ := fun (a, b, r, x) => g (a, b, r, x ^ 2)
  have hdp : ∀ r, dp4A f t_a t_b q r = 2 * (r : ℂ) * dp4A g t_a t_b q (r ^ 2) := fun r => by
    rw [dp4A_def]
    simpa [f, real_smul, ← dp4A_def] using (hasDerivAt_sq_comp (hp (r ^ 2)).hasDerivAt).deriv
  have hdpp : dp4Asq f t_a t_b q p =
      2 * dp4A g t_a t_b q (p ^ 2) + 4 * (p : ℂ) ^ 2 * dp4Asq g t_a t_b q (p ^ 2) := by
    have hc := hasDerivAt_sq_comp hp2.hasDerivAt; rw [← dp4Asq_def] at hc
    rw [dp4Asq_def, funext hdp, (((hasDerivAt_id' p).ofReal_comp.const_mul 2).fun_mul hc).deriv,
      real_smul]; push_cast; ring
  change msTwoPtWard β mass par_a par_b tag f t_a t_b q p = _
  cases tag <;> simp only [msTwoPtWard_def, msTwoPtWardRadial_def, f, dt4A_def, dt4B_def,
    dq4A_def, dq4Asq_def, hdp p, hdpp] <;> push_cast <;> ring

/-- Integration-by-parts identity explaining why $(q_a \partial_{q_a} + q_b \partial_{q_b})$
acting on $\delta(q_a + q_b) G(q_a)$ shifts the scaling constant by $-1$. -/
theorem distributional_scale_shift_ibp {a b : ℝ} {G G' φ φ' : ℝ → ℂ}
    (hG : ∀ q ∈ uIcc a b, HasDerivAt G (G' q) q) (hφ : ∀ q ∈ uIcc a b, HasDerivAt φ (φ' q) q)
    (hG' : ContinuousOn G' (uIcc a b)) (hφ' : ContinuousOn φ' (uIcc a b))
    (ha : φ a = 0) (hb : φ b = 0) :
    ∫ q in a..b, G q * (-φ q - (q : ℂ) * φ' q) = ∫ q in a..b, ((q : ℂ) * G' q) * φ q := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (v' := fun q => φ q + (q : ℂ) * φ' q) hG
    (fun q hq => (((hasDerivAt_id' q).ofReal_comp).fun_mul (hφ q hq)).congr_deriv (by simp))
    hG'.intervalIntegrable ((ContinuousOn.add (fun q hq =>
      (hφ q hq).continuousAt.continuousWithinAt)
      (continuous_ofReal.continuousOn.mul hφ'))).intervalIntegrable
  simp only [ha, hb, mul_zero, sub_self, zero_sub] at hibp
  exact (intervalIntegral.integral_congr fun q _ => show G q * (-φ q - (q : ℂ) * φ' q) =
      -(G q * (φ q + (q : ℂ) * φ' q)) by ring).trans
    (by rw [intervalIntegral.integral_neg, hibp, neg_neg]
        exact intervalIntegral.integral_congr fun _ _ => by ring)

/-- Distributional reduction of two-point scaling constants for $X_0$ and $Y_0$ along
$q_a + q_b = 0$ (meta-conformal $-1$, $Y_0$ $\gamma_a+\gamma_b-\beta_b$, and repaired $-3/2$). -/
theorem distributional_twoPt_x0_y0_shift {a b : ℝ} {G G' φ φ1 φ2 : ℝ → ℂ}
    (hG : ∀ q ∈ uIcc a b, HasDerivAt G (G' q) q)
    (hφ : ∀ q ∈ uIcc a b, HasDerivAt φ (φ1 q - φ2 q) q) (hG' : ContinuousOn G' (uIcc a b))
    (hφ1 : ContinuousOn φ1 (uIcc a b)) (hφ2 : ContinuousOn φ2 (uIcc a b))
    (ha : φ a = 0) (hb : φ b = 0) (par_a par_b : OpParams) (β_a β_b : ℂ) :
    (∫ q in a..b, G q * (-2 * φ q - (q : ℂ) * φ1 q + (q : ℂ) * φ2 q +
        ((-par_a.delta + par_a.xi + 1) + (-par_b.delta + par_b.xi + 1)) * φ q) =
      ∫ q in a..b, ((q : ℂ) * G' q +
        (-par_a.delta - par_b.delta + par_a.xi + par_b.xi + 1) * G q) * φ q) ∧
    (∫ q in a..b, G q * (-β_a * (φ q + (q : ℂ) * φ1 q) - β_b * (φ q - (q : ℂ) * φ2 q) -
        ((par_a.gamma - β_a) + (par_b.gamma - β_b)) * φ q) =
      (∫ q in a..b, (β_a * (q : ℂ) * G' q - (par_a.gamma + par_b.gamma - β_b) * G q) * φ q) +
        ∫ q in a..b, (β_b - β_a) * G q * ((q : ℂ) * φ2 q - φ q)) ∧
    ((-par_a.delta + par_a.xi + (3 / 2 : ℂ)) + (-par_b.delta + par_b.xi + (3 / 2 : ℂ)) -
        1 - (1 / 2 : ℂ) =
      -par_a.delta - par_b.delta + par_a.xi + par_b.xi + (3 / 2 : ℂ)) := by
  have hibp := distributional_scale_shift_ibp hG hφ hG' (hφ1.sub hφ2) ha hb
  have hGc : ContinuousOn G (uIcc a b) := fun q hq => (hG q hq).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (uIcc a b) := fun q hq => (hφ q hq).continuousAt.continuousWithinAt
  have hGφ : IntervalIntegrable (fun q => G q * φ q) volume a b :=
    (hGc.mul hφc).intervalIntegrable
  have hqG' : IntervalIntegrable (fun q => ((q : ℂ) * G' q) * φ q) volume a b :=
    ((continuous_ofReal.continuousOn.mul hG').mul hφc).intervalIntegrable
  have h1 : IntervalIntegrable (fun q => G q * (-φ q - (q : ℂ) * (φ1 q - φ2 q))) volume a b :=
    (hGc.mul (hφc.neg.sub (continuous_ofReal.continuousOn.mul (hφ1.sub hφ2)))).intervalIntegrable
  have h2 : IntervalIntegrable (fun q => (β_b - β_a) * G q * ((q : ℂ) * φ2 q - φ q))
      volume a b := ((continuousOn_const.mul hGc).mul
        ((continuous_ofReal.continuousOn.mul hφ2).sub hφc)).intervalIntegrable
  refine ⟨?_, ?_, by ring⟩
  · rw [intervalIntegral.integral_congr (g := fun q => G q * (-φ q - (q : ℂ) * (φ1 q - φ2 q)) +
        (-par_a.delta - par_b.delta + par_a.xi + par_b.xi + 1) * (G q * φ q)) fun _ _ => by ring,
      intervalIntegral.integral_add h1 (hGφ.const_mul _), hibp,
      intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hqG' (hGφ.const_mul _)]
    exact intervalIntegral.integral_congr fun _ _ => by ring
  · rw [intervalIntegral.integral_congr (g := fun q => (β_a * (G q * (-φ q - (q : ℂ) *
        (φ1 q - φ2 q))) + (-(par_a.gamma + par_b.gamma - β_b)) * (G q * φ q)) +
        (β_b - β_a) * G q * ((q : ℂ) * φ2 q - φ q)) fun _ _ => by ring,
      intervalIntegral.integral_add ((h1.const_mul _).add (hGφ.const_mul _)) h2,
      intervalIntegral.integral_add (h1.const_mul _) (hGφ.const_mul _),
      intervalIntegral.integral_const_mul, hibp, intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hqG'.const_mul _) (hGφ.const_mul _)]
    congr 1; exact intervalIntegral.integral_congr fun _ _ => by ring

end TwoPointWardOps

section GenKernelToolkit

/-- Integrating factor uniqueness on $(a, \infty)$: if $(f \cdot m)' = 0$ then $f m$ is
constant on $(a, \infty)$. -/
theorem ode_mul_const_on_Ioi {f m m' : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x > a, DifferentiableAt ℝ f x) (hm : ∀ x > a, HasDerivAt m (m' x) x)
    (hd : ∀ x > a, deriv f x * m x + f x * m' x = 0) {x y : ℝ} (hx : a < x) (hy : a < y) :
    f x * m x = f y * m y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z hz => ((hf z hz).mul (hm z hz).differentiableAt).differentiableWithinAt)
    (fun z hz => by
      simpa only [Pi.zero_apply] using ((hf z hz).hasDerivAt.mul (hm z hz)).deriv.trans (hd z hz))
    hx hy

private lemma deriv_eq_of_Ioi {f g : ℝ → ℂ} {d : ℂ} {x : ℝ} (hx : 0 < x)
    (heq : ∀ y > 0, f y = g y) (hg : HasDerivAt g d x) : deriv f x = d := by
  rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) heq).deriv_eq, hg.deriv]

/-- Derivative of $y \mapsto (y : \mathbb{C})^c$ for $x > 0$. -/
theorem ofReal_cpow_hasDerivAt {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) ((c / (x : ℂ)) * (x : ℂ) ^ c) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hsl : (x : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simpa
  have hadd : (x : ℂ) ^ c = (x : ℂ) * (x : ℂ) ^ (c - 1) := by
    conv_lhs => rw [show c = 1 + (c - 1) by ring]; rw [cpow_add 1 (c - 1) hx0, cpow_one]
  exact (((hasDerivAt_id' (x : ℂ)).cpow_const (c := c) hsl).comp_ofReal).congr_deriv
    (by rw [hadd]; field_simp [hx0])

/-- Chain-rule shift $x \mapsto f(x - a)$. -/
theorem hasDerivAt_sub_comp {f : ℝ → ℂ} {d : ℂ} {t a : ℝ} (hf : HasDerivAt f d (t - a)) :
    HasDerivAt (fun x => f (x - a)) d t := by
  simpa [Function.comp_def] using hf.scomp t ((hasDerivAt_id' t).sub_const a)

/-- Chain-rule reflection $x \mapsto f(a - x)$. -/
theorem hasDerivAt_const_sub_comp {f : ℝ → ℂ} {d : ℂ} {t a : ℝ}
    (hf : HasDerivAt f d (a - t)) : HasDerivAt (fun x => f (a - x)) (-d) t :=
  (hf.scomp t ((hasDerivAt_const t a).fun_sub (hasDerivAt_id' t))).congr_deriv
    (by rw [real_smul]; push_cast; ring)

/-- Universal power-exponential two-point Ward ansatz
$F_0 t_a^a t_b^b (t_a - t_b)^c q^d \exp((\alpha q + \kappa s)(t_a - t_b))$. -/
def twoPtPowerExpKernel (F₀ a b c d α κ : ℂ) (t_a t_b q s : ℝ) : ℂ :=
  F₀ * (t_a : ℂ) ^ a * (t_b : ℂ) ^ b * ((t_a - t_b : ℝ) : ℂ) ^ c * (q : ℂ) ^ d *
    exp (α * ((t_a - t_b : ℝ) : ℂ) * (q : ℂ) + κ * (s : ℂ) * ((t_a - t_b : ℝ) : ℂ))

theorem twoPtPowerExpKernel_def (F₀ a b c d α κ : ℂ) (t_a t_b q s : ℝ) :
    twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s =
      F₀ * (t_a : ℂ) ^ a * (t_b : ℂ) ^ b * ((t_a - t_b : ℝ) : ℂ) ^ c * (q : ℂ) ^ d *
        exp (α * ((t_a - t_b : ℝ) : ℂ) * (q : ℂ) + κ * (s : ℂ) * ((t_a - t_b : ℝ) : ℂ)) := by
  unfold twoPtPowerExpKernel; rfl

/-- Derivative of `twoPtPowerExpKernel` with respect to $t_a$. -/
theorem twoPtPowerExpKernel_hasDerivAt_tA (F₀ a b c d α κ : ℂ) {t_a t_b q s : ℝ}
    (hta : 0 < t_a) (hτ : t_b < t_a) :
    HasDerivAt (fun x => twoPtPowerExpKernel F₀ a b c d α κ x t_b q s)
      ((a / (t_a : ℂ) + c / ((t_a - t_b : ℝ) : ℂ) + α * (q : ℂ) + κ * (s : ℂ)) *
        twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s) t_a := by
  have hx : HasDerivAt (fun x : ℝ => ((x - t_b : ℝ) : ℂ)) 1 t_a := by
    simpa using ((hasDerivAt_id' t_a).sub_const t_b).ofReal_comp
  exact (((((ofReal_cpow_hasDerivAt hta a).mul_const ((t_b : ℂ) ^ b)).fun_mul
      (hasDerivAt_sub_comp (ofReal_cpow_hasDerivAt (sub_pos.mpr hτ) c))).mul_const ((q : ℂ) ^ d)
      ).fun_mul (((hx.const_mul α).mul_const (q : ℂ)).fun_add
      (hx.const_mul (κ * (s : ℂ)))).cexp |>.const_mul F₀ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp [twoPtPowerExpKernel_def]; ring)).congr_deriv
    (by simp only [twoPtPowerExpKernel_def]; ring)

/-- Derivative of `twoPtPowerExpKernel` with respect to $t_b$. -/
theorem twoPtPowerExpKernel_hasDerivAt_tB (F₀ a b c d α κ : ℂ) {t_a t_b q s : ℝ}
    (htb : 0 < t_b) (hτ : t_b < t_a) :
    HasDerivAt (fun y => twoPtPowerExpKernel F₀ a b c d α κ t_a y q s)
      ((b / (t_b : ℂ) - c / ((t_a - t_b : ℝ) : ℂ) - α * (q : ℂ) - κ * (s : ℂ)) *
        twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s) t_b := by
  have hy : HasDerivAt (fun y : ℝ => ((t_a - y : ℝ) : ℂ)) (-1) t_b := by
    simpa using ((hasDerivAt_const t_b t_a).fun_sub (hasDerivAt_id' t_b)).ofReal_comp
  exact (((((ofReal_cpow_hasDerivAt htb b).const_mul ((t_a : ℂ) ^ a)).fun_mul
      (hasDerivAt_const_sub_comp (ofReal_cpow_hasDerivAt (sub_pos.mpr hτ) c))).mul_const
      ((q : ℂ) ^ d)).fun_mul (((hy.const_mul α).mul_const (q : ℂ)).fun_add
      (hy.const_mul (κ * (s : ℂ)))).cexp |>.const_mul F₀ |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp [twoPtPowerExpKernel_def]; ring)).congr_deriv
    (by simp only [twoPtPowerExpKernel_def]; ring)

/-- Derivative of `twoPtPowerExpKernel` with respect to $q$. -/
theorem twoPtPowerExpKernel_hasDerivAt_q (F₀ a b c d α κ : ℂ) {t_a t_b q s : ℝ} (hq : 0 < q) :
    HasDerivAt (fun r => twoPtPowerExpKernel F₀ a b c d α κ t_a t_b r s)
      ((d / (q : ℂ) + α * ((t_a - t_b : ℝ) : ℂ)) *
        twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s) q := by
  have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 q := by simpa using (hasDerivAt_id' q).ofReal_comp
  exact ((((ofReal_cpow_hasDerivAt hq d).fun_mul (((hr.const_mul (α * ((t_a - t_b : ℝ) : ℂ))
      ).add_const (κ * (s : ℂ) * ((t_a - t_b : ℝ) : ℂ))).cexp)).const_mul
      (F₀ * (t_a : ℂ) ^ a * (t_b : ℂ) ^ b * ((t_a - t_b : ℝ) : ℂ) ^ c)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp [twoPtPowerExpKernel_def]; ring)).congr_deriv
    (by simp only [twoPtPowerExpKernel_def]; ring)

private lemma twoPtPowerExpKernel_dq2 (F₀ a b c d α κ : ℂ) {t_a t_b q s : ℝ} (hq : 0 < q) :
    deriv (fun r => deriv (fun x => twoPtPowerExpKernel F₀ a b c d α κ t_a t_b x s) r) q =
      (d * (d - 1) / (q : ℂ) ^ 2 + 2 * d * α * ((t_a - t_b : ℝ) : ℂ) / (q : ℂ) +
        (α * ((t_a - t_b : ℝ) : ℂ)) ^ 2) * twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s := by
  have hq0 : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hq) fun _ hr =>
        (twoPtPowerExpKernel_hasDerivAt_q F₀ a b c d α κ hr).deriv).deriv_eq,
    ((((hasDerivAt_const q d).fun_div ((hasDerivAt_id' q).ofReal_comp) hq0).add_const
      (α * ((t_a - t_b : ℝ) : ℂ))).fun_mul
      (twoPtPowerExpKernel_hasDerivAt_q F₀ a b c d α κ hq)).deriv]
  simp only [ofReal_one]; field_simp [hq0]; ring

/-- Derivative of `twoPtPowerExpKernel` with respect to $s$. -/
theorem twoPtPowerExpKernel_hasDerivAt_s (F₀ a b c d α κ : ℂ) (t_a t_b q s : ℝ) :
    HasDerivAt (fun r => twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q r)
      (κ * ((t_a - t_b : ℝ) : ℂ) * twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s) s := by
  have hr : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 s := by simpa using (hasDerivAt_id' s).ofReal_comp
  exact ((((((hr.const_mul κ).mul_const ((t_a - t_b : ℝ) : ℂ)).const_add
      (α * ((t_a - t_b : ℝ) : ℂ) * (q : ℂ))).cexp).const_mul
      (F₀ * (t_a : ℂ) ^ a * (t_b : ℂ) ^ b * ((t_a - t_b : ℝ) : ℂ) ^ c * (q : ℂ) ^ d)
      ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => by simp [twoPtPowerExpKernel_def])).congr_deriv
    (by simp only [twoPtPowerExpKernel_def]; ring)

private lemma twoPtPowerExpKernel_ds2 (F₀ a b c d α κ : ℂ) (t_a t_b q s : ℝ) :
    deriv (fun r => deriv (fun x => twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q x) r) s =
      (κ * ((t_a - t_b : ℝ) : ℂ)) ^ 2 * twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s := by
  rw [show (fun r => deriv (fun x => twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q x) r) =
      fun r => κ * ((t_a - t_b : ℝ) : ℂ) * twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q r from
      funext fun r => (twoPtPowerExpKernel_hasDerivAt_s F₀ a b c d α κ t_a t_b q r).deriv,
    ((twoPtPowerExpKernel_hasDerivAt_s F₀ a b c d α κ t_a t_b q s).const_mul _).deriv]; ring

/-- Nonvanishing of `twoPtPowerExpKernel` on $\{t_a > t_b > 0, q > 0\}$ when $F_0 \ne 0$. -/
theorem twoPtPowerExpKernel_ne_zero {F₀ a b c d α κ : ℂ} (hF : F₀ ≠ 0) {t_a t_b q s : ℝ}
    (htb : 0 < t_b) (hτ : t_b < t_a) (hq : 0 < q) :
    twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s ≠ 0 := by
  simp only [twoPtPowerExpKernel_def, ne_eq, mul_eq_zero, not_or]
  refine ⟨⟨⟨⟨⟨hF, ?_⟩, ?_⟩, ?_⟩, ?_⟩, exp_ne_zero _⟩ <;>
    exact cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr (by linarith)))

/-- All four-variable first and second partial derivatives of `twoPtPowerExpKernel`. -/
theorem twoPtPowerExpKernel_deriv4 (F₀ a b c d α κ : ℂ) {t_a t_b q : ℝ} (htb : 0 < t_b)
    (hτ : t_b < t_a) (hq : 0 < q) (s : ℝ) :
    let G : ℝ × ℝ × ℝ × ℝ → ℂ :=
      fun p => twoPtPowerExpKernel F₀ a b c d α κ p.1 p.2.1 p.2.2.1 p.2.2.2
    let K := twoPtPowerExpKernel F₀ a b c d α κ t_a t_b q s
    dt4A G t_a t_b q s =
      (a / (t_a : ℂ) + c / ((t_a - t_b : ℝ) : ℂ) + α * (q : ℂ) + κ * (s : ℂ)) * K ∧
    dt4B G t_a t_b q s =
      (b / (t_b : ℂ) - c / ((t_a - t_b : ℝ) : ℂ) - α * (q : ℂ) - κ * (s : ℂ)) * K ∧
    dq4A G t_a t_b q s = (d / (q : ℂ) + α * ((t_a - t_b : ℝ) : ℂ)) * K ∧
    dq4Asq G t_a t_b q s = (d * (d - 1) / (q : ℂ) ^ 2 +
      2 * d * α * ((t_a - t_b : ℝ) : ℂ) / (q : ℂ) + (α * ((t_a - t_b : ℝ) : ℂ)) ^ 2) * K ∧
    dp4A G t_a t_b q s = κ * ((t_a - t_b : ℝ) : ℂ) * K ∧
    dp4Asq G t_a t_b q s = (κ * ((t_a - t_b : ℝ) : ℂ)) ^ 2 * K :=
  ⟨by rw [dt4A_def, (twoPtPowerExpKernel_hasDerivAt_tA F₀ a b c d α κ (htb.trans hτ) hτ).deriv],
   by rw [dt4B_def, (twoPtPowerExpKernel_hasDerivAt_tB F₀ a b c d α κ htb hτ).deriv],
   by rw [dq4A_def, (twoPtPowerExpKernel_hasDerivAt_q F₀ a b c d α κ hq).deriv],
   by rw [dq4Asq_def]; simp_rw [dq4A_def]; exact twoPtPowerExpKernel_dq2 F₀ a b c d α κ hq,
   by rw [dp4A_def, (twoPtPowerExpKernel_hasDerivAt_s F₀ a b c d α κ t_a t_b q s).deriv],
   by rw [dp4Asq_def]; simp_rw [dp4A_def]; exact twoPtPowerExpKernel_ds2 F₀ a b c d α κ t_a t_b q s⟩

/-- Three-variable partial derivatives of `twoPtPowerExpKernel` at $s = 0$. -/
theorem twoPtPowerExpKernel_deriv3 (F₀ a b c d α : ℂ) {t_a t_b q : ℝ} (htb : 0 < t_b)
    (hτ : t_b < t_a) (hq : 0 < q) :
    let G : ℝ × ℝ × ℝ → ℂ := fun p => twoPtPowerExpKernel F₀ a b c d α 0 p.1 p.2.1 p.2.2 0
    let K := twoPtPowerExpKernel F₀ a b c d α 0 t_a t_b q 0
    dt3 G t_a t_b q = (a / (t_a : ℂ) + c / ((t_a - t_b : ℝ) : ℂ) + α * (q : ℂ)) * K ∧
    dq3 G t_a t_b q = (b / (t_b : ℂ) - c / ((t_a - t_b : ℝ) : ℂ) - α * (q : ℂ)) * K ∧
    dp3 G t_a t_b q = (d / (q : ℂ) + α * ((t_a - t_b : ℝ) : ℂ)) * K ∧
    dp3sq G t_a t_b q = (d * (d - 1) / (q : ℂ) ^ 2 +
      2 * d * α * ((t_a - t_b : ℝ) : ℂ) / (q : ℂ) + (α * ((t_a - t_b : ℝ) : ℂ)) ^ 2) * K := by
  have h := twoPtPowerExpKernel_deriv4 F₀ a b c d α 0 htb hτ hq 0
  exact ⟨by simpa [dt3_def, dt4A_def] using h.1, by simpa [dq3_def, dt4B_def] using h.2.1,
    by simpa [dp3_def, dq4A_def] using h.2.2.1,
    by simpa [dp3sq_def, dp3_def, dq4Asq_def, dq4A_def] using h.2.2.2.1⟩

/-- Derivative in $\tau > 0$ of a function coinciding with `twoPtPowerExpKernel` at $t_b = 0$. -/
theorem twoPtPowerExpKernel_deriv_tA0 {f : ℝ → ℂ} {F₀ c d α κ : ℂ} {τ q s : ℝ} (hτ : 0 < τ)
    (hf : ∀ u > 0, f u = twoPtPowerExpKernel F₀ 0 0 c d α κ u 0 q s) : deriv f τ =
      (c / (τ : ℂ) + α * (q : ℂ) + κ * (s : ℂ)) * twoPtPowerExpKernel F₀ 0 0 c d α κ τ 0 q s :=
  (deriv_eq_of_Ioi hτ hf (twoPtPowerExpKernel_hasDerivAt_tA F₀ 0 0 c d α κ hτ hτ)).trans (by simp)

/-- Derivative in $q > 0$ of a function coinciding with `twoPtPowerExpKernel` at $t_b = 0$. -/
theorem twoPtPowerExpKernel_deriv_q0 {f : ℝ → ℂ} {F₀ c d α κ : ℂ} {τ q s : ℝ} (hq : 0 < q)
    (hf : ∀ r > 0, f r = twoPtPowerExpKernel F₀ 0 0 c d α κ τ 0 r s) :
    deriv f q = (d / (q : ℂ) + α * (τ : ℂ)) * twoPtPowerExpKernel F₀ 0 0 c d α κ τ 0 q s :=
  (deriv_eq_of_Ioi hq hf (twoPtPowerExpKernel_hasDerivAt_q F₀ 0 0 c d α κ hq)).trans (by simp)

end GenKernelToolkit

end Papers.arxiv_2305_18155

end
