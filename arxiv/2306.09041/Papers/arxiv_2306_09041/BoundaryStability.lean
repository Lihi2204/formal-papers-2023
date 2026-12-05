module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09041.JacobianStability

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 & Appendix 2.1–2.3: Boundary Equilibrium Stability at $E_6, E_5$, and $E_4$

Boundary Jacobian and stability analysis for `arXiv:2306.09041v1` (`LD_preprint.tex`):

1. **Boundary sub-Jacobians and trace criteria at $E_6$ and $E_5$** (`subJacobianE6`,
   `subJacobianE5`, `trace_subJacobianE6_neg_iff`, `trace_subJacobianE5_neg_iff`,
   `writtenApp21_sign_iff`, `writtenApp22_sign_iff`):
   along the invariant $m_1 = 0$ (resp. $m_2 = 0$) face, the restricted $2 \times 2$ Jacobian at
   $E_6$ (resp. $E_5$) has strictly negative trace iff $\alpha - \beta < 1$, matching the
   cleared-factor sign conditions in Appendices 2.1–2.2 Eqs. (33)–(34).
2. **Transverse instability of $E_6$ and $E_5$ for $\alpha - \beta < 1$**
   (`rhsM1_pos_near_eqE6`, `rhsM2_pos_near_eqE5`):
   for every $\alpha - \beta < 1$, transverse inflow $\dot m_1 > 0$ near $E_6$ and $\dot m_2 > 0$
   near $E_5$ repels interior trajectories away from $E_6$ and $E_5$.
3. **Exact Fréchet derivative at $E_4(m_1^*)$**
   (`hasFDerivAt_reducedVecField_eqE4_of_one_lt_alpha`, `jacobian2DE4AlphaOne`,
   `hasFDerivAt_reducedVecField_eqE4_of_alpha_eq_one`, `jacobian2DE4AlphaOne_ne_zero`):
   for $\alpha > 1$, the reduced $2 \times 2$ Jacobian of `reducedVecField` at
   $E_4(m_1^*) = (m_1^*, 1 - m_1^*, 0)$ vanishes identically; at the boundary $\alpha = 1$,
   it equals `jacobian2DE4AlphaOne p m₁`, which is nonzero with determinant $0$ and strictly
   positive trace (and eigenvalue) $\lambda s_B ((m_1^*)^{\beta+1} + (1 - m_1^*)^{\beta+1}) > 0$.
-/

public section

namespace Papers.arxiv_2306_09041

open Filter Matrix Polynomial Set
open scoped Topology

/-! ### 1. Boundary Sub-Jacobians and Transverse Instability at $E_6$ and $E_5$ -/

section BoundaryEquilibriaAnalysis

/-- The $2 \times 2$ boundary sub-Jacobian $J_6$ (for $(m_2, b)$ on the $m_1 = 0$ face) at $E_6$. -/
@[expose] noncomputable def subJacobianE6 (p : ModelParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  let m₂ := eqE6 p 1
  let b := eqE6 p 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => derivM2M2 p m₂ b
    | 0, 1 => derivM2B p m₂ b
    | 1, 0 => -derivM2M2 p m₂ b
    | 1, 1 => -derivM2B p m₂ b

theorem subJacobianE6_def (p : ModelParams) :
    subJacobianE6 p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => derivM2M2 p (eqE6 p 1) (eqE6 p 2)
        | 0, 1 => derivM2B p (eqE6 p 1) (eqE6 p 2)
        | 1, 0 => -derivM2M2 p (eqE6 p 1) (eqE6 p 2)
        | 1, 1 => -derivM2B p (eqE6 p 1) (eqE6 p 2) := rfl

@[simp, grind =]
theorem subJacobianE6_zero_zero (p : ModelParams) :
    subJacobianE6 p 0 0 =
      p.rate * p.alpha * p.sM2 * eqE6 p 1 ^ (p.alpha - 1) * eqE6 p 2 ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sB * eqE6 p 2 ^ p.alpha * eqE6 p 1 ^ p.beta := rfl

@[simp, grind =]
theorem subJacobianE6_zero_one (p : ModelParams) :
    subJacobianE6 p 0 1 =
      p.rate * (p.beta + 1) * p.sM2 * eqE6 p 1 ^ p.alpha * eqE6 p 2 ^ p.beta -
        p.rate * p.alpha * p.sB * eqE6 p 2 ^ (p.alpha - 1) * eqE6 p 1 ^ (p.beta + 1) := rfl

@[simp, grind =]
theorem subJacobianE6_one_zero (p : ModelParams) :
    subJacobianE6 p 1 0 =
      p.rate * (p.beta + 1) * p.sB * eqE6 p 2 ^ p.alpha * eqE6 p 1 ^ p.beta -
        p.rate * p.alpha * p.sM2 * eqE6 p 1 ^ (p.alpha - 1) * eqE6 p 2 ^ (p.beta + 1) := by
  simp only [subJacobianE6_def, Matrix.of_apply, derivM2M2_apply, neg_sub]

@[simp, grind =]
theorem subJacobianE6_one_one (p : ModelParams) :
    subJacobianE6 p 1 1 =
      p.rate * p.alpha * p.sB * eqE6 p 2 ^ (p.alpha - 1) * eqE6 p 1 ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sM2 * eqE6 p 1 ^ p.alpha * eqE6 p 2 ^ p.beta := by
  simp only [subJacobianE6_def, Matrix.of_apply, derivM2B_apply, neg_sub]

/-- The $2 \times 2$ boundary sub-Jacobian $J_5$ (for $(m_1, b)$ on the $m_2 = 0$ face) at $E_5$. -/
@[expose] noncomputable def subJacobianE5 (p : ModelParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  let m₁ := eqE5 p 0
  let b := eqE5 p 2
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => derivM1M1 p m₁ b
    | 0, 1 => derivM1B p m₁ b
    | 1, 0 => -derivM1M1 p m₁ b
    | 1, 1 => -derivM1B p m₁ b

theorem subJacobianE5_def (p : ModelParams) :
    subJacobianE5 p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => derivM1M1 p (eqE5 p 0) (eqE5 p 2)
        | 0, 1 => derivM1B p (eqE5 p 0) (eqE5 p 2)
        | 1, 0 => -derivM1M1 p (eqE5 p 0) (eqE5 p 2)
        | 1, 1 => -derivM1B p (eqE5 p 0) (eqE5 p 2) := rfl

@[simp, grind =]
theorem subJacobianE5_zero_zero (p : ModelParams) :
    subJacobianE5 p 0 0 =
      p.rate * p.alpha * p.sM1 * eqE5 p 0 ^ (p.alpha - 1) * eqE5 p 2 ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sB * eqE5 p 2 ^ p.alpha * eqE5 p 0 ^ p.beta := rfl

@[simp, grind =]
theorem subJacobianE5_zero_one (p : ModelParams) :
    subJacobianE5 p 0 1 =
      p.rate * (p.beta + 1) * p.sM1 * eqE5 p 0 ^ p.alpha * eqE5 p 2 ^ p.beta -
        p.rate * p.alpha * p.sB * eqE5 p 2 ^ (p.alpha - 1) * eqE5 p 0 ^ (p.beta + 1) := rfl

@[simp, grind =]
theorem subJacobianE5_one_zero (p : ModelParams) :
    subJacobianE5 p 1 0 =
      p.rate * (p.beta + 1) * p.sB * eqE5 p 2 ^ p.alpha * eqE5 p 0 ^ p.beta -
        p.rate * p.alpha * p.sM1 * eqE5 p 0 ^ (p.alpha - 1) * eqE5 p 2 ^ (p.beta + 1) := by
  simp only [subJacobianE5_def, Matrix.of_apply, derivM1M1_apply, neg_sub]

@[simp, grind =]
theorem subJacobianE5_one_one (p : ModelParams) :
    subJacobianE5 p 1 1 =
      p.rate * p.alpha * p.sB * eqE5 p 2 ^ (p.alpha - 1) * eqE5 p 0 ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sM1 * eqE5 p 0 ^ p.alpha * eqE5 p 2 ^ p.beta := by
  simp only [subJacobianE5_def, Matrix.of_apply, derivM1B_apply, neg_sub]

private lemma deriv_at_balanced {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1)
    {s m b : ℝ} (hs : 0 < s) (hm : 0 < m) (hb : 0 < b)
    (hmb : m = (s / p.sB) ^ deltaExp p * b) :
    let K := p.rate * s * m ^ p.alpha * b ^ (p.beta + 1)
    (p.rate * p.alpha * s * m ^ (p.alpha - 1) * b ^ (p.beta + 1) -
        p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m ^ p.beta) =
      (-p.alpha + p.beta + 1) * (-K / m) ∧
    (p.rate * (p.beta + 1) * s * m ^ p.alpha * b ^ p.beta -
        p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m ^ (p.beta + 1)) =
      (-p.alpha + p.beta + 1) * (K / b) := by
  intro K
  have hbal := (flow_eq_zero_iff_ratio hαβ hs hm hb).mpr hmb
  rw [transitionProb_apply, transitionProb_apply] at hbal
  have hba : b * (p.rate * s * m ^ p.alpha * b ^ p.beta) =
      p.rate * s * m ^ p.alpha * b ^ (p.beta + 1) := by
    rw [Real.rpow_add_one' hb.le (by linarith [p.one_le_beta])]; ring
  have hma : m * (p.rate * p.sB * b ^ p.alpha * m ^ p.beta) =
      p.rate * p.sB * b ^ p.alpha * m ^ (p.beta + 1) := by
    rw [Real.rpow_add_one' hm.le (by linarith [p.one_le_beta])]; ring
  have hKeq : K = p.rate * p.sB * b ^ p.alpha * m ^ (p.beta + 1) := by
    dsimp only [K]; linarith [hbal, hba, hma]
  have h1 : p.rate * p.alpha * s * m ^ (p.alpha - 1) * b ^ (p.beta + 1) =
      p.alpha * K / m := by
    rw [Real.rpow_sub hm, Real.rpow_one]
    dsimp only [K]; field_simp [hm.ne']
  have h2 : p.rate * (p.beta + 1) * p.sB * b ^ p.alpha * m ^ p.beta =
      (p.beta + 1) * K / m := by
    rw [hKeq, Real.rpow_add_one' hm.le (by linarith [p.one_le_beta])]
    field_simp [hm.ne']
  have h3 : p.rate * (p.beta + 1) * s * m ^ p.alpha * b ^ p.beta =
      (p.beta + 1) * K / b := by
    dsimp only [K]
    rw [Real.rpow_add_one' hb.le (by linarith [p.one_le_beta])]
    field_simp [hb.ne']
  have h4 : p.rate * p.alpha * p.sB * b ^ (p.alpha - 1) * m ^ (p.beta + 1) =
      p.alpha * K / b := by
    rw [hKeq, Real.rpow_sub hb, Real.rpow_one]
    field_simp [hb.ne']
  constructor
  · rw [h1, h2]; ring
  · rw [h3, h4]; ring

private lemma eqE6_pos_entries (p : ModelParams) : 0 < eqE6 p 1 ∧ 0 < eqE6 p 2 := by
  have hr₂ : 0 < (p.sM2 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hd : 0 < 1 + (p.sM2 / p.sB) ^ deltaExp p := by positivity
  simp only [eqE6_def, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨div_pos hr₂ hd, div_pos one_pos hd⟩

private lemma eqE5_pos_entries (p : ModelParams) : 0 < eqE5 p 0 ∧ 0 < eqE5 p 2 := by
  have hr₁ : 0 < (p.sM1 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hd : 0 < 1 + (p.sM1 / p.sB) ^ deltaExp p := by positivity
  simp only [eqE5_def, Matrix.cons_val_zero, Matrix.cons_val]
  exact ⟨div_pos hr₁ hd, div_pos one_pos hd⟩

/-- Trace condition for the $m_1 = 0$ face restriction at $E_6$:
for $\alpha - \beta \ne 1$, $\mathrm{Tr}(J_6(E_6)) < 0 \iff \alpha - \beta < 1$. -/
theorem trace_subJacobianE6_neg_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    (subJacobianE6 p).trace < 0 ↔ p.alpha - p.beta < 1 := by
  obtain ⟨hm₂, hb⟩ := eqE6_pos_entries p
  have hrat : eqE6 p 1 = (p.sM2 / p.sB) ^ deltaExp p * eqE6 p 2 := by
    simp only [eqE6_def, Matrix.cons_val_one, Matrix.cons_val]; ring
  obtain ⟨h22, h2b⟩ := deriv_at_balanced hαβ p.sM2_pos hm₂ hb hrat
  set c := -p.alpha + p.beta + 1
  set K₂ := p.rate * p.sM2 * eqE6 p 1 ^ p.alpha * eqE6 p 2 ^ (p.beta + 1)
  have hK₂ : 0 < K₂ := by
    have : 0 < eqE6 p 1 ^ p.alpha := Real.rpow_pos_of_pos hm₂ _
    have : 0 < eqE6 p 2 ^ (p.beta + 1) := Real.rpow_pos_of_pos hb _
    positivity [p.rate_pos, p.sM2_pos]
  rw [Matrix.trace_fin_two]
  simp only [subJacobianE6_def, Matrix.of_apply, derivM2M2_def, derivM2B_def]
  rw [h22, h2b]
  have hid : c * (-K₂ / eqE6 p 1) + -(c * (K₂ / eqE6 p 2)) =
      -c * (K₂ * (1 / eqE6 p 1 + 1 / eqE6 p 2)) := by ring
  rw [hid]
  have hpos : 0 < K₂ * (1 / eqE6 p 1 + 1 / eqE6 p 2) := by positivity
  constructor
  · intro hneg
    have : 0 < c := by nlinarith
    linarith
  · intro hlt
    have : 0 < c := by linarith
    nlinarith

/-- Trace condition for the $m_2 = 0$ face restriction at $E_5$:
for $\alpha - \beta \ne 1$, $\mathrm{Tr}(J_5(E_5)) < 0 \iff \alpha - \beta < 1$. -/
theorem trace_subJacobianE5_neg_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    (subJacobianE5 p).trace < 0 ↔ p.alpha - p.beta < 1 := by
  obtain ⟨hm₁, hb⟩ := eqE5_pos_entries p
  have hrat : eqE5 p 0 = (p.sM1 / p.sB) ^ deltaExp p * eqE5 p 2 := by
    simp only [eqE5_def, Matrix.cons_val_zero, Matrix.cons_val]; ring
  obtain ⟨h11, h1b⟩ := deriv_at_balanced hαβ p.sM1_pos hm₁ hb hrat
  set c := -p.alpha + p.beta + 1
  set K₁ := p.rate * p.sM1 * eqE5 p 0 ^ p.alpha * eqE5 p 2 ^ (p.beta + 1)
  have hK₁ : 0 < K₁ := by
    have : 0 < eqE5 p 0 ^ p.alpha := Real.rpow_pos_of_pos hm₁ _
    have : 0 < eqE5 p 2 ^ (p.beta + 1) := Real.rpow_pos_of_pos hb _
    positivity [p.rate_pos, p.sM1_pos]
  rw [Matrix.trace_fin_two]
  simp only [subJacobianE5_def, Matrix.of_apply, derivM1M1_def, derivM1B_def]
  rw [h11, h1b]
  have hid : c * (-K₁ / eqE5 p 0) + -(c * (K₁ / eqE5 p 2)) =
      -c * (K₁ * (1 / eqE5 p 0 + 1 / eqE5 p 2)) := by ring
  rw [hid]
  have hpos : 0 < K₁ * (1 / eqE5 p 0 + 1 / eqE5 p 2) := by positivity
  constructor
  · intro hneg
    have : 0 < c := by nlinarith
    linarith
  · intro hlt
    have : 0 < c := by linarith
    nlinarith

/-- **Instability of $E_6$ for ALL $\alpha - \beta < 1$**: whenever $\alpha - \beta < 1$, for
every $b > 0$ and every sufficiently small $m_1 > 0$ (specifically $m_1 < (s_{M_1}/s_B)^\delta b$),
the transverse derivative satisfies $\dot m_1 = \mathrm{rhsM1}\, p\, m_1\, b > 0$, repelling
interior trajectories away from $E_6 = (0, m_2^*, b^*)$. -/
theorem rhsM1_pos_near_eqE6 {p : ModelParams} (hαβ : p.alpha - p.beta < 1) {m₁ b : ℝ}
    (hm₁ : 0 < m₁) (hb : 0 < b) (hlt : m₁ < (p.sM1 / p.sB) ^ deltaExp p * b) :
    0 < rhsM1 p m₁ b := by
  rw [rhsM1_eq_rpow p hm₁.le hb.le]
  have hc : 0 < p.beta + 1 - p.alpha := by linarith
  have hpow1 : m₁ ^ (p.beta + 1) = m₁ ^ p.alpha * m₁ ^ (p.beta + 1 - p.alpha) := by
    rw [← Real.rpow_add hm₁]; ring_nf
  have hpow2 : b ^ (p.beta + 1) = b ^ p.alpha * b ^ (p.beta + 1 - p.alpha) := by
    rw [← Real.rpow_add hb]; ring_nf
  rw [hpow1, hpow2]
  have hlt1 : m₁ / b < (p.sM1 / p.sB) ^ deltaExp p := (div_lt_iff₀ hb).mpr hlt
  have hr_pow : ((p.sM1 / p.sB) ^ deltaExp p) ^ (p.beta + 1 - p.alpha) = p.sM1 / p.sB := by
    rw [← Real.rpow_mul (div_pos p.sM1_pos p.sB_pos).le, deltaExp_def]
    have hne : -p.alpha + p.beta + 1 ≠ 0 := by linarith
    have hexp : 1 / (-p.alpha + p.beta + 1) * (p.beta + 1 - p.alpha) = 1 := by
      field_simp [hne]; ring
    rw [hexp, Real.rpow_one]
  have hratio : (m₁ / b) ^ (p.beta + 1 - p.alpha) < p.sM1 / p.sB := by
    rw [← hr_pow]
    exact Real.rpow_lt_rpow (div_pos hm₁ hb).le hlt1 hc
  rw [Real.div_rpow hm₁.le hb.le,
    div_lt_div_iff₀ (Real.rpow_pos_of_pos hb _) p.sB_pos] at hratio
  have hfac : 0 < p.rate * m₁ ^ p.alpha * b ^ p.alpha := by
    have : 0 < m₁ ^ p.alpha := Real.rpow_pos_of_pos hm₁ _
    have : 0 < b ^ p.alpha := Real.rpow_pos_of_pos hb _
    positivity [p.rate_pos]
  nlinarith

/-- **Instability of $E_5$ for ALL $\alpha - \beta < 1$**: symmetrically, whenever
$\alpha - \beta < 1$, $b > 0$, and $0 < m_2 < (s_{M_2}/s_B)^\delta b$, $\dot m_2 > 0$. -/
theorem rhsM2_pos_near_eqE5 {p : ModelParams} (hαβ : p.alpha - p.beta < 1) {m₂ b : ℝ}
    (hm₂ : 0 < m₂) (hb : 0 < b) (hlt : m₂ < (p.sM2 / p.sB) ^ deltaExp p * b) :
    0 < rhsM2 p m₂ b := by
  rw [rhsM2_eq_rpow p hm₂.le hb.le]
  have hc : 0 < p.beta + 1 - p.alpha := by linarith
  have hpow1 : m₂ ^ (p.beta + 1) = m₂ ^ p.alpha * m₂ ^ (p.beta + 1 - p.alpha) := by
    rw [← Real.rpow_add hm₂]; ring_nf
  have hpow2 : b ^ (p.beta + 1) = b ^ p.alpha * b ^ (p.beta + 1 - p.alpha) := by
    rw [← Real.rpow_add hb]; ring_nf
  rw [hpow1, hpow2]
  have hlt1 : m₂ / b < (p.sM2 / p.sB) ^ deltaExp p := (div_lt_iff₀ hb).mpr hlt
  have hr_pow : ((p.sM2 / p.sB) ^ deltaExp p) ^ (p.beta + 1 - p.alpha) = p.sM2 / p.sB := by
    rw [← Real.rpow_mul (div_pos p.sM2_pos p.sB_pos).le, deltaExp_def]
    have hne : -p.alpha + p.beta + 1 ≠ 0 := by linarith
    have hexp : 1 / (-p.alpha + p.beta + 1) * (p.beta + 1 - p.alpha) = 1 := by
      field_simp [hne]; ring
    rw [hexp, Real.rpow_one]
  have hratio : (m₂ / b) ^ (p.beta + 1 - p.alpha) < p.sM2 / p.sB := by
    rw [← hr_pow]
    exact Real.rpow_lt_rpow (div_pos hm₂ hb).le hlt1 hc
  rw [Real.div_rpow hm₂.le hb.le,
    div_lt_div_iff₀ (Real.rpow_pos_of_pos hb _) p.sB_pos] at hratio
  have hfac : 0 < p.rate * m₂ ^ p.alpha * b ^ p.alpha := by
    have : 0 < m₂ ^ p.alpha := Real.rpow_pos_of_pos hm₂ _
    have : 0 < b ^ p.alpha := Real.rpow_pos_of_pos hb _
    positivity [p.rate_pos]
  nlinarith

/-! ### 2. Exact Fréchet Derivative at the Bilingual Extinction Family $E_4(m_1^*)$ -/

private lemma hasFDerivAt_proj_rpow {n : ℕ} (i : Fin n) {x : Fin n → ℝ} (hx : 0 < x i)
    (q : ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ (z i) ^ q)
      ((q * (x i) ^ (q - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
      x := by
  have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt (x := x)
  have hr := (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := q)).comp_hasFDerivAt x hpi
  convert hr using 1
  ext u
  simp

private lemma hasDerivAt_rpow_at_zero_of_one_lt {q : ℝ} (hq : 1 < q) :
    HasDerivAt (fun x : ℝ ↦ x ^ q) 0 0 := by
  have h := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := q) (Or.inr hq.le)
  have h0 : q * (0 : ℝ) ^ (q - 1) = 0 := by
    rw [Real.zero_rpow (by linarith), mul_zero]
  simpa only [h0] using h

private lemma hasFDerivAt_zero_of_isLittleO_at_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → ℝ} {x₀ : E} (hg : DifferentiableAt ℝ g x₀) (hg0 : g x₀ = 0)
    (hh : ContinuousAt h x₀) (hh0 : h x₀ = 0) :
    HasFDerivAt (fun x ↦ g x * h x) (0 : E →L[ℝ] ℝ) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have ht : Tendsto (fun x' : E ↦ x₀ + x') (𝓝 0) (𝓝 x₀) := by
    have h0 : ContinuousAt (fun x' : E ↦ x₀ + x') 0 :=
      (continuous_const.add continuous_id).continuousAt
    rw [ContinuousAt, add_zero] at h0
    exact h0
  have h1 : (fun x' : E ↦ g (x₀ + x')) =O[𝓝 0] fun x' : E ↦ ‖x'‖ := by
    have hdx : (fun x ↦ g x - g x₀) =O[𝓝 x₀] fun x ↦ x - x₀ := hg.hasFDerivAt.isBigO_sub
    have hdx' := (hdx.comp_tendsto ht).norm_right
    simpa only [Function.comp_def, hg0, sub_zero, add_sub_cancel_left] using hdx'
  have h2 : (fun x' : E ↦ h (x₀ + x')) =o[𝓝 0] fun _ : E ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    simpa only [Function.comp_def, hh0] using hh.tendsto.comp ht
  filter_upwards [Asymptotics.isLittleO_iff.mp (h1.mul_isLittleO h2) hc] with x' hx'
  simpa only [zero_apply, sub_zero, hg0, hh0, zero_mul, mul_one, norm_norm] using hx'

private lemma hasFDerivAt_one_sub_sum (y₀ : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦ 1 - y 0 - y 1)
      (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) y₀ := by
  have heq : (fun y : Fin 2 → ℝ ↦ 1 - y 0 - y 1) =
      fun y : Fin 2 → ℝ ↦ (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) y) + 1 := by
    ext y; simp; ring
  rw [heq]
  exact (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)).hasFDerivAt.add_const 1

private lemma hasFDerivAt_flow_at_b_zero {p : ModelParams} (s : ℝ) (k : Fin 2) {m₁ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : m₁ < 1)
    {bα' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hbα : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 - y 0 - y 1) ^ p.alpha) bα' ![m₁, 1 - m₁]) :
    HasFDerivAt (fun y : Fin 2 → ℝ ↦
        (1 - y 0 - y 1) * transitionProb p s (y k) (1 - y 0 - y 1) -
          y k * transitionProb p p.sB (1 - y 0 - y 1) (y k))
      (-(p.rate * p.sB * (![m₁, 1 - m₁] k) ^ (p.beta + 1)) • bα') ![m₁, 1 - m₁] := by
  set y₀ : Fin 2 → ℝ := ![m₁, 1 - m₁]
  have hyk : 0 < y₀ k := by fin_cases k <;> simp [y₀] <;> linarith
  have hb_fderiv := hasFDerivAt_one_sub_sum y₀
  have hb0 : 1 - y₀ 0 - y₀ 1 = 0 := by simp [y₀]
  have hb_beta : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 - y 0 - y 1) * (1 - y 0 - y 1) ^ p.beta)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) y₀ := by
    have hsub : Continuous (fun y : Fin 2 → ℝ ↦ 1 - y 0 - y 1) :=
      (continuous_const.sub (continuous_apply 0)).sub (continuous_apply 1)
    have hcont : ContinuousAt (fun y : Fin 2 → ℝ ↦ (1 - y 0 - y 1) ^ p.beta) y₀ :=
      (hsub.rpow_const (fun _ ↦ Or.inr (by linarith [p.one_le_beta]))).continuousAt
    exact hasFDerivAt_zero_of_isLittleO_at_zero hb_fderiv.differentiableAt hb0 hcont
      (by rw [hb0, Real.zero_rpow (by linarith [p.one_le_beta])])
  have hy_α : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y k) ^ p.alpha)
      ((p.alpha * (y₀ k) ^ (p.alpha - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) y₀ :=
    hasFDerivAt_proj_rpow k hyk p.alpha
  have hy_β1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y k * (y k) ^ p.beta)
      (((p.beta + 1) * (y₀ k) ^ p.beta) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) y₀ := by
    have hmem : ∀ᶠ y in nhds y₀, 0 < y k :=
      ((continuous_apply k).tendsto y₀).eventually (eventually_gt_nhds hyk)
    have heq : ∀ᶠ y in nhds y₀, y k * (y k) ^ p.beta = (y k) ^ (p.beta + 1) := by
      filter_upwards [hmem] with y hy
      rw [Real.rpow_add_one' hy.le (by linarith [p.one_le_beta])]
      ring
    exact ((hasFDerivAt_proj_rpow k hyk (p.beta + 1)).congr_of_eventuallyEq heq).congr_fderiv
      (by simp)
  have hterm1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦
      (p.rate * s * (y k) ^ p.alpha) *
        ((1 - y 0 - y 1) * (1 - y 0 - y 1) ^ p.beta)) (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) y₀ := by
    have hm := (hy_α.const_mul (p.rate * s)).mul hb_beta
    convert hm using 1
    ext u
    simp [hb0]
  have hterm2 : HasFDerivAt (fun y : Fin 2 → ℝ ↦
      (p.rate * p.sB * (1 - y 0 - y 1) ^ p.alpha) * (y k * (y k) ^ p.beta))
      ((p.rate * p.sB * (y₀ k) ^ (p.beta + 1)) • bα') y₀ := by
    have hm := (hbα.const_mul (p.rate * p.sB)).mul hy_β1
    have hpow : y₀ k * y₀ k ^ p.beta = y₀ k ^ (p.beta + 1) := by
      rw [Real.rpow_add_one' hyk.le (by linarith [p.one_le_beta])]; ring
    have hclm : ((p.rate * p.sB * (y₀ k) ^ (p.beta + 1)) • bα') =
        ((p.rate * p.sB * (1 - y₀ 0 - y₀ 1) ^ p.alpha) •
            (((p.beta + 1) * (y₀ k) ^ p.beta) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k) +
          (y₀ k * (y₀ k) ^ p.beta) • ((p.rate * p.sB) • bα')) := by
      ext u
      simp [hb0, Real.zero_rpow (by linarith [p.one_le_alpha] : p.alpha ≠ 0), hpow]
      ring
    exact hclm ▸ hm
  have hfun : (fun y : Fin 2 → ℝ ↦
        (1 - y 0 - y 1) * transitionProb p s (y k) (1 - y 0 - y 1) -
          y k * transitionProb p p.sB (1 - y 0 - y 1) (y k)) =
      fun y : Fin 2 → ℝ ↦
        (p.rate * s * (y k) ^ p.alpha) * ((1 - y 0 - y 1) * (1 - y 0 - y 1) ^ p.beta) -
          (p.rate * p.sB * (1 - y 0 - y 1) ^ p.alpha) * (y k * (y k) ^ p.beta) := by
    ext y
    simp only [transitionProb_apply]
    ring
  rw [hfun]
  have hsub := hterm1.sub hterm2
  convert hsub using 1
  ext u
  simp

/-- At any interior point $E_4(m_1^*) = (m_1^*, 1 - m_1^*, 0)$ with $0 < m_1^* < 1$,
the reduced $2 \times 2$ Jacobian of `reducedVecField p` is identically the zero matrix $J_4 = 0$
whenever $\alpha > 1$. -/
theorem hasFDerivAt_reducedVecField_eqE4_of_one_lt_alpha {p : ModelParams} (hα : 1 < p.alpha)
    {m₁ : ℝ} (hm₁ : 0 < m₁) (hm₂ : m₁ < 1) :
    HasFDerivAt (reducedVecField p) (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ![m₁, 1 - m₁] := by
  set y₀ : Fin 2 → ℝ := ![m₁, 1 - m₁]
  have hb_fderiv := hasFDerivAt_one_sub_sum y₀
  have hb0 : 1 - y₀ 0 - y₀ 1 = 0 := by simp [y₀]
  have hbα : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 - y 0 - y 1) ^ p.alpha)
      (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) y₀ := by
    have hrpow0 : HasDerivAt (fun x : ℝ ↦ x ^ p.alpha) 0 (1 - y₀ 0 - y₀ 1) := by
      rw [hb0]
      exact hasDerivAt_rpow_at_zero_of_one_lt hα
    have hcomp := hrpow0.comp_hasFDerivAt y₀ hb_fderiv
    have h0 : (0 : ℝ) •
        (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) =
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) := zero_smul ℝ _
    exact h0 ▸ hcomp
  have h0 := hasFDerivAt_flow_at_b_zero p.sM1 0 hm₁ hm₂ hbα
  have h1 := hasFDerivAt_flow_at_b_zero p.sM2 1 hm₁ hm₂ hbα
  have hpi : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun k : Fin 2 ↦ reducedVecField p y k)
      (ContinuousLinearMap.pi (fun _ : Fin 2 ↦ (0 : (Fin 2 → ℝ) →L[ℝ] ℝ))) y₀ := by
    rw [hasFDerivAt_pi]
    intro k
    fin_cases k
    · simpa [reducedVecField_zero, rhsM1_def] using h0
    · simpa [reducedVecField_one, rhsM2_def] using h1
  convert hpi using 1
  ext u k; simp

/-- Exact reduced $2 \times 2$ Jacobian matrix at $E_4(m_1^*)$ in the boundary case $\alpha = 1$:
$$J_4^{(\alpha=1)}(m_1^*) = \lambda s_B \begin{bmatrix}
(m_1^*)^{\beta+1} & (m_1^*)^{\beta+1} \\
(1 - m_1^*)^{\beta+1} & (1 - m_1^*)^{\beta+1}
\end{bmatrix}.$$ -/
@[expose] noncomputable def jacobian2DE4AlphaOne (p : ModelParams) (m₁ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i _ ↦
    match i with
    | 0 => p.rate * p.sB * m₁ ^ (p.beta + 1)
    | 1 => p.rate * p.sB * (1 - m₁) ^ (p.beta + 1)

theorem jacobian2DE4AlphaOne_def (p : ModelParams) (m₁ : ℝ) :
    jacobian2DE4AlphaOne p m₁ =
      Matrix.of fun i _ ↦
        match i with
        | 0 => p.rate * p.sB * m₁ ^ (p.beta + 1)
        | 1 => p.rate * p.sB * (1 - m₁) ^ (p.beta + 1) := rfl

@[simp, grind =]
theorem jacobian2DE4AlphaOne_zero_zero (p : ModelParams) (m₁ : ℝ) :
    jacobian2DE4AlphaOne p m₁ 0 0 = p.rate * p.sB * m₁ ^ (p.beta + 1) := rfl

@[simp, grind =]
theorem jacobian2DE4AlphaOne_zero_one (p : ModelParams) (m₁ : ℝ) :
    jacobian2DE4AlphaOne p m₁ 0 1 = p.rate * p.sB * m₁ ^ (p.beta + 1) := rfl

@[simp, grind =]
theorem jacobian2DE4AlphaOne_one_zero (p : ModelParams) (m₁ : ℝ) :
    jacobian2DE4AlphaOne p m₁ 1 0 = p.rate * p.sB * (1 - m₁) ^ (p.beta + 1) := rfl

@[simp, grind =]
theorem jacobian2DE4AlphaOne_one_one (p : ModelParams) (m₁ : ℝ) :
    jacobian2DE4AlphaOne p m₁ 1 1 = p.rate * p.sB * (1 - m₁) ^ (p.beta + 1) := rfl

/-- At the boundary parameter $\alpha = 1$, the reduced $2 \times 2$ Jacobian of
`reducedVecField p` at $E_4(m_1^*) = (m_1^*, 1 - m_1^*, 0)$ ($0 < m_1^* < 1$) equals
`jacobian2DE4AlphaOne p m₁`. -/
theorem hasFDerivAt_reducedVecField_eqE4_of_alpha_eq_one {p : ModelParams} (hα : p.alpha = 1)
    {m₁ : ℝ} (hm₁ : 0 < m₁) (hm₂ : m₁ < 1) :
    HasFDerivAt (reducedVecField p)
      (LinearMap.toContinuousLinearMap (jacobian2DE4AlphaOne p m₁).mulVecLin)
      ![m₁, 1 - m₁] := by
  set y₀ : Fin 2 → ℝ := ![m₁, 1 - m₁]
  have hb_fderiv := hasFDerivAt_one_sub_sum y₀
  have hbα : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (1 - y 0 - y 1) ^ p.alpha)
      (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) y₀ := by
    simpa only [hα, Real.rpow_one] using hb_fderiv
  have h0 := hasFDerivAt_flow_at_b_zero p.sM1 0 hm₁ hm₂ hbα
  have h1 := hasFDerivAt_flow_at_b_zero p.sM2 1 hm₁ hm₂ hbα
  have hpi : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fun k : Fin 2 ↦ reducedVecField p y k)
      (ContinuousLinearMap.pi ![
        -(p.rate * p.sB * (y₀ 0) ^ (p.beta + 1)) •
          (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)),
        -(p.rate * p.sB * (y₀ 1) ^ (p.beta + 1)) •
          (-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))]) y₀ := by
    rw [hasFDerivAt_pi]
    intro k
    fin_cases k
    · simpa [reducedVecField_zero, rhsM1_def, y₀] using h0
    · simpa [reducedVecField_one, rhsM2_def, y₀] using h1
  have hfun : reducedVecField p = fun y : Fin 2 → ℝ ↦ fun k : Fin 2 ↦ reducedVecField p y k :=
    rfl
  rw [hfun]
  convert hpi using 1
  ext u k
  fin_cases k <;>
    simp [jacobian2DE4AlphaOne_def, y₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- At $\alpha = 1$, $J_4^{(\alpha=1)}(m_1^*)$ is nonzero, has determinant $0$, and has strictly
positive trace $\lambda s_B ((m_1^*)^{\beta+1} + (1 - m_1^*)^{\beta+1}) > 0$, which is therefore a
strictly positive eigenvalue (root of its characteristic polynomial). -/
theorem jacobian2DE4AlphaOne_ne_zero (p : ModelParams) {m₁ : ℝ} (hm₁ : 0 < m₁)
    (hm₂ : m₁ ≤ 1) :
    jacobian2DE4AlphaOne p m₁ ≠ 0 ∧
      (jacobian2DE4AlphaOne p m₁).det = 0 ∧
      0 < (jacobian2DE4AlphaOne p m₁).trace ∧
      (jacobian2DE4AlphaOne p m₁).charpoly.eval (jacobian2DE4AlphaOne p m₁).trace = 0 := by
  have h00 : 0 < jacobian2DE4AlphaOne p m₁ 0 0 := by
    rw [jacobian2DE4AlphaOne_zero_zero]
    have : 0 < m₁ ^ (p.beta + 1) := Real.rpow_pos_of_pos hm₁ _
    positivity [p.rate_pos, p.sB_pos]
  have h11 : 0 ≤ jacobian2DE4AlphaOne p m₁ 1 1 := by
    rw [jacobian2DE4AlphaOne_one_one]
    exact mul_nonneg (mul_nonneg p.rate_pos.le p.sB_pos.le)
      (Real.rpow_nonneg (sub_nonneg.mpr hm₂) _)
  have hdet : (jacobian2DE4AlphaOne p m₁).det = 0 := by
    rw [Matrix.det_fin_two, jacobian2DE4AlphaOne_zero_zero, jacobian2DE4AlphaOne_zero_one,
      jacobian2DE4AlphaOne_one_zero, jacobian2DE4AlphaOne_one_one, sub_self]
  have htr : 0 < (jacobian2DE4AlphaOne p m₁).trace := by
    rw [Matrix.trace_fin_two]
    linarith
  have heig : (jacobian2DE4AlphaOne p m₁).charpoly.eval (jacobian2DE4AlphaOne p m₁).trace = 0 := by
    rw [Matrix.charpoly_fin_two, hdet]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, map_zero, add_zero]
    ring
  exact ⟨fun h ↦ by rw [h, Matrix.trace_zero] at htr; exact lt_irrefl 0 htr, hdet, htr, heig⟩

end BoundaryEquilibriaAnalysis

/-! ### 3. Boundary Sign Equivalences (Appendices 2.1–2.2) -/

section BoundarySignEquivalences

private lemma neg_inv_delta_lt_zero_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    1 / (-deltaExp p) < 0 ↔ p.alpha - p.beta < 1 := by
  rw [one_div, inv_lt_zero, neg_lt_zero]
  exact ⟨fun hδ ↦ by
    by_contra hge
    have hgt : 1 < p.alpha - p.beta := lt_of_le_of_ne (not_lt.mp hge) hαβ.symm
    exact (deltaExp_neg hgt).not_gt hδ,
    fun hlt ↦ deltaExp_pos hlt⟩

/-- Sign equivalence for the cleared-factor boundary trace inequality at $E_6$: the inequality
holds if and only if $\mathrm{Tr}(J_6(E_6)) < 0$ (equivalently, $\alpha - \beta < 1$). -/
theorem writtenApp21_sign_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    let δ := deltaExp p
    let printedSum :=
      p.sM2 ^ ((p.beta + 2) / (-p.alpha + p.beta + 1)) /
          p.sB ^ ((p.alpha + 1) / (-p.alpha + p.beta + 1)) +
        p.sM2 ^ ((p.beta + 1) / (-p.alpha + p.beta + 1)) /
          p.sB ^ (p.alpha / (-p.alpha + p.beta + 1))
    let printed := (1 / (-δ)) * (p.sM2 / p.sB) ^ (-δ) * printedSum
    (printed < 0 ↔ (subJacobianE6 p).trace < 0) ∧
      ((subJacobianE6 p).trace < 0 ↔ p.alpha - p.beta < 1) := by
  intro δ printedSum printed
  have h2 : 0 < (p.sM2 / p.sB) ^ (-δ) := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hs2a : 0 < p.sM2 ^ ((p.beta + 2) / (-p.alpha + p.beta + 1)) /
      p.sB ^ ((p.alpha + 1) / (-p.alpha + p.beta + 1)) :=
    div_pos (Real.rpow_pos_of_pos p.sM2_pos _) (Real.rpow_pos_of_pos p.sB_pos _)
  have hs2b : 0 < p.sM2 ^ ((p.beta + 1) / (-p.alpha + p.beta + 1)) /
      p.sB ^ (p.alpha / (-p.alpha + p.beta + 1)) :=
    div_pos (Real.rpow_pos_of_pos p.sM2_pos _) (Real.rpow_pos_of_pos p.sB_pos _)
  have hsum : 0 < printedSum := by dsimp only [printedSum]; positivity
  have hpos_fac : 0 < (p.sM2 / p.sB) ^ (-δ) * printedSum := by positivity
  have hprinted_iff : printed < 0 ↔ p.alpha - p.beta < 1 := by
    have hmul : printed = (1 / (-δ)) * ((p.sM2 / p.sB) ^ (-δ) * printedSum) := by
      dsimp only [printed]; ring
    rw [hmul, mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hlt, _⟩)
      · exact False.elim (hneg.not_ge hpos_fac.le)
      · exact (neg_inv_delta_lt_zero_iff hαβ).mp hlt
    · intro hlt
      exact Or.inr ⟨(neg_inv_delta_lt_zero_iff hαβ).mpr hlt, hpos_fac⟩
  rw [trace_subJacobianE6_neg_iff hαβ]
  exact ⟨hprinted_iff, Iff.rfl⟩

/-- Sign equivalence for the cleared-factor boundary trace inequality at $E_5$: the inequality
holds if and only if $\mathrm{Tr}(J_5(E_5)) < 0$ (equivalently, $\alpha - \beta < 1$). -/
theorem writtenApp22_sign_iff {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    let δ := deltaExp p
    let printedSum :=
      p.sM1 ^ ((p.beta + 2) / (-p.alpha + p.beta + 1)) /
          p.sB ^ ((p.alpha + 1) / (-p.alpha + p.beta + 1)) +
        p.sM1 ^ ((p.beta + 1) / (-p.alpha + p.beta + 1)) /
          p.sB ^ (p.alpha / (-p.alpha + p.beta + 1))
    let printed := (1 / (-δ)) * (p.sM1 / p.sB) ^ (-δ) * printedSum
    (printed < 0 ↔ (subJacobianE5 p).trace < 0) ∧
      ((subJacobianE5 p).trace < 0 ↔ p.alpha - p.beta < 1) := by
  intro δ printedSum printed
  have h1 : 0 < (p.sM1 / p.sB) ^ (-δ) := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hs1a : 0 < p.sM1 ^ ((p.beta + 2) / (-p.alpha + p.beta + 1)) /
      p.sB ^ ((p.alpha + 1) / (-p.alpha + p.beta + 1)) :=
    div_pos (Real.rpow_pos_of_pos p.sM1_pos _) (Real.rpow_pos_of_pos p.sB_pos _)
  have hs1b : 0 < p.sM1 ^ ((p.beta + 1) / (-p.alpha + p.beta + 1)) /
      p.sB ^ (p.alpha / (-p.alpha + p.beta + 1)) :=
    div_pos (Real.rpow_pos_of_pos p.sM1_pos _) (Real.rpow_pos_of_pos p.sB_pos _)
  have hsum : 0 < printedSum := by dsimp only [printedSum]; positivity
  have hpos_fac : 0 < (p.sM1 / p.sB) ^ (-δ) * printedSum := by positivity
  have hprinted_iff : printed < 0 ↔ p.alpha - p.beta < 1 := by
    have hmul : printed = (1 / (-δ)) * ((p.sM1 / p.sB) ^ (-δ) * printedSum) := by
      dsimp only [printed]; ring
    rw [hmul, mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hlt, _⟩)
      · exact False.elim (hneg.not_ge hpos_fac.le)
      · exact (neg_inv_delta_lt_zero_iff hαβ).mp hlt
    · intro hlt
      exact Or.inr ⟨(neg_inv_delta_lt_zero_iff hαβ).mpr hlt, hpos_fac⟩
  rw [trace_subJacobianE5_neg_iff hαβ]
  exact ⟨hprinted_iff, Iff.rfl⟩

end BoundarySignEquivalences

end Papers.arxiv_2306_09041
