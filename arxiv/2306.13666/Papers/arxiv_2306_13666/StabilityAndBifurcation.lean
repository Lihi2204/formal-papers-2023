module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhava Srivastava, Kwadwo Antwi-Fordjour,
   Rana D. Parshad, "Exploring unique dynamics in a predator-prey model with generalist predator
   and group defence in prey", arXiv:2306.13666 (v1), https://arxiv.org/abs/2306.13666. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13666.EquilibriaAndJacobian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Basic

/-!
# Nonlinear Lyapunov Stability and Hopf Bifurcation Analysis

This module formalizes Section 6 (`Theorems 8–9`, `Example 1`, `Remark 2`, and `Conjectures 3–5`) of
Srivastava, Antwi-Fordjour, and Parshad (`arXiv:2306.13666v1`) under standard Lean axioms, building
on `Papers.arxiv_2306_13666.EquilibriaAndJacobian`:

- **Nonlinear Lyapunov Stability (`Theorem 8`, lines 708–714)**: local exponential asymptotic
  stability of `E₂` for classical solutions of `\eqref{model}` when `C > C_H` via an explicit
  quadratic Lyapunov matrix `P` solving `Jᵀ P + P J = -I` and quadratic remainder bounds.
- **Hopf Bifurcation Spectral Crossing & Transversality (`Theorem 9`, lines 718–724)**: pure
  imaginary eigenvalues `± i √(det J(E₂))` at `C = C_H` and non-zero transversality derivative
  `d(trace J(E₂))/dC |_{C = C_H} < 0`.
- **Worked Numerical Parameter Sets (`Example 1`, lines 728–737; `Remark 2`, lines 291–296)** and
  **Conjecture Implications (`Conjectures 3–5`, lines 741–756)**.
-/

@[expose] public section

namespace Papers.arxiv_2306_13666

open Filter Topology

noncomputable section

/-! ### Explicit Quadratic Lyapunov Matrix and Remainder Bounds for `Theorem 8` -/

/-- Explicit symmetric `2 × 2` Lyapunov matrix entries `(p₁₁, p₁₂, p₂₂)` solving `Jᵀ P + P J = -I`
for `J = [[a, b], [d₀, 0]]` with `a < 0`, `b < 0`, and `0 < d₀`. -/
private def lyapunovCoeffs (a b d₀ : ℝ) : ℝ × ℝ × ℝ :=
  ((d₀ - b) / (2 * a * b), -(1 / (2 * b)), (a ^ 2 + b ^ 2 - b * d₀) / (2 * a * b * d₀))

private lemma lyapunovCoeffs_pos_and_det {a b d₀ : ℝ}
    (ha : a < 0) (hb : b < 0) (hd₀ : 0 < d₀) :
    let (p11, p12, p22) := lyapunovCoeffs a b d₀
    0 < p11 ∧ 0 < p12 ∧ 0 < p22 ∧ 0 < p11 * p22 - p12 ^ 2 := by
  dsimp only [lyapunovCoeffs]
  have hab : 0 < 2 * a * b := by nlinarith
  have habd : 0 < 2 * a * b * d₀ := mul_pos hab hd₀
  have hp11 : 0 < (d₀ - b) / (2 * a * b) := div_pos (by linarith) hab
  have hp12 : 0 < -(1 / (2 * b)) := by
    rw [neg_pos]
    exact div_neg_of_pos_of_neg zero_lt_one (by linarith)
  have hp22 : 0 < (a ^ 2 + b ^ 2 - b * d₀) / (2 * a * b * d₀) :=
    div_pos (by nlinarith [sq_pos_of_neg ha, sq_pos_of_neg hb]) habd
  have hdet : (d₀ - b) / (2 * a * b) * ((a ^ 2 + b ^ 2 - b * d₀) / (2 * a * b * d₀)) -
      (-(1 / (2 * b))) ^ 2 = (a ^ 2 + (d₀ - b) ^ 2) / (4 * a ^ 2 * (-b) * d₀) := by
    field_simp [ne_of_lt ha, ne_of_lt hb, ne_of_gt hd₀]
    ring
  refine ⟨hp11, hp12, hp22, ?_⟩
  rw [hdet]
  exact div_pos (add_pos (sq_pos_of_neg ha) (sq_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_neg ha)) (by linarith)) hd₀)

private lemma lyapunov_form_bounds {p11 p12 p22 : ℝ}
    (hp11 : 0 < p11) (hp12 : 0 < p12) (hp22 : 0 < p22) (hdet : 0 < p11 * p22 - p12 ^ 2) :
    ∃ (mu1 mu2 : ℝ), 0 < mu1 ∧ 0 < mu2 ∧
      ∀ u v : ℝ,
        mu1 * (u ^ 2 + v ^ 2) ≤ p11 * u ^ 2 + 2 * p12 * u * v + p22 * v ^ 2 ∧
        p11 * u ^ 2 + 2 * p12 * u * v + p22 * v ^ 2 ≤ mu2 * (u ^ 2 + v ^ 2) := by
  let alpha : ℝ := (p11 * p22 + p12 ^ 2) / (2 * p22)
  have halpha_pos : 0 < alpha :=
    div_pos (add_pos (mul_pos hp11 hp22) (sq_pos_of_pos hp12)) (by linarith)
  have hc1 : 0 < p11 - alpha := by
    have : p11 - alpha = (p11 * p22 - p12 ^ 2) / (2 * p22) := by
      dsimp only [alpha]; field_simp [ne_of_gt hp22]; ring
    rw [this]; exact div_pos hdet (by linarith)
  have hc2 : 0 < p22 - p12 ^ 2 / alpha := by
    have : p22 - p12 ^ 2 / alpha =
        p22 * (p11 * p22 - p12 ^ 2) / (p11 * p22 + p12 ^ 2) := by
      dsimp only [alpha]; field_simp [ne_of_gt hp22]; ring
    rw [this]; exact div_pos (mul_pos hp22 hdet) (add_pos (mul_pos hp11 hp22) (sq_pos_of_pos hp12))
  refine ⟨min (p11 - alpha) (p22 - p12 ^ 2 / alpha), p11 + p12 + p22,
    lt_min hc1 hc2, by linarith, ?_⟩
  intro u v
  constructor
  · have hcross : 0 ≤ alpha * u ^ 2 + 2 * p12 * u * v + p12 ^ 2 / alpha * v ^ 2 := by
      have hsq : alpha * u ^ 2 + 2 * p12 * u * v + p12 ^ 2 / alpha * v ^ 2 =
          alpha * (u + p12 / alpha * v) ^ 2 := by field_simp [ne_of_gt halpha_pos]; ring
      rw [hsq]; exact mul_nonneg (le_of_lt halpha_pos) (sq_nonneg _)
    have hmin1 : min (p11 - alpha) (p22 - p12 ^ 2 / alpha) ≤ p11 - alpha := min_le_left _ _
    have hmin2 : min (p11 - alpha) (p22 - p12 ^ 2 / alpha) ≤ p22 - p12 ^ 2 / alpha :=
      min_le_right _ _
    nlinarith [sq_nonneg u, sq_nonneg v]
  · nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u - v)]

private lemma lyapunov_linear_deriv {a b d₀ u v : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd₀ : d₀ ≠ 0) :
    let (p11, p12, p22) := lyapunovCoeffs a b d₀
    (2 * p11 * u + 2 * p12 * v) * (a * u + b * v) +
      (2 * p12 * u + 2 * p22 * v) * (d₀ * u) = -(u ^ 2 + v ^ 2) := by
  dsimp only [lyapunovCoeffs]
  field_simp [ha, hb, hd₀]
  ring

private lemma functionalResponse_quadratic_bound {C p Xstar : ℝ}
    (hC : 0 < C) (hXstar : 0 < Xstar) :
    ∃ B₁ B₂ : ℝ, 0 < B₁ ∧ 0 < B₂ ∧
      ∀ u : ℝ, |u| ≤ Xstar / 2 →
        |(Xstar + u) / ((Xstar + u) ^ p + C) - Xstar / (Xstar ^ p + C)| ≤ B₁ * |u| ∧
        |(Xstar + u) / ((Xstar + u) ^ p + C) - Xstar / (Xstar ^ p + C) -
            (((1 - p) * Xstar ^ p + C) / (Xstar ^ p + C) ^ 2) * u| ≤ B₂ * u ^ 2 := by
  let lo : ℝ := Xstar / 2
  let hi : ℝ := 3 * Xstar / 2
  let phi : ℝ → ℝ := fun x ↦ x / (x ^ p + C)
  let dphi : ℝ → ℝ := fun x ↦ ((1 - p) * x ^ p + C) / (x ^ p + C) ^ 2
  let ddphi : ℝ → ℝ := fun x ↦
    p * x ^ (p - 1) * ((p - 1) * x ^ p - (p + 1) * C) / (x ^ p + C) ^ 3
  have hpos_on : ∀ x ∈ Set.Icc lo hi, 0 < x ∧ 0 < x ^ p + C := by
    intro x hx
    have hxlo : Xstar / 2 ≤ x := hx.1
    have hxpos : 0 < x := by linarith
    exact ⟨hxpos, add_pos (Real.rpow_pos_of_pos hxpos p) hC⟩
  have hdphi_deriv : ∀ x ∈ Set.Icc lo hi, HasDerivAt phi (dphi x) x := by
    intro x hx
    obtain ⟨hxpos, hden⟩ := hpos_on x hx
    have hxp : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
    dsimp only [phi, dphi]
    convert (hasDerivAt_id x).div (hxp.add_const C) (ne_of_gt hden) using 1
    · rfl
    · have h1 : x * x ^ (p - 1) = x ^ p := by
        conv_rhs => rw [← sub_add_cancel p 1]
        rw [Real.rpow_add_one (ne_of_gt hxpos)]
        ring
      field_simp [ne_of_gt hden]
      simp only [id_eq]
      rw [show p * x * x ^ (p - 1) = p * (x * x ^ (p - 1)) by ring, h1]
      ring
  have hddphi_deriv : ∀ x ∈ Set.Icc lo hi, HasDerivAt dphi (ddphi x) x := by
    intro x hx
    obtain ⟨hxpos, hden⟩ := hpos_on x hx
    have hxp : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hxpos))
    have hsq : HasDerivAt (fun t : ℝ ↦ (t ^ p + C) ^ 2)
        (2 * (x ^ p + C) * (p * x ^ (p - 1))) x := by
      convert (hxp.add_const C).pow 2 using 1
      ring
    convert ((hxp.const_mul (1 - p)).add_const C).div hsq (pow_ne_zero 2 (ne_of_gt hden)) using 1
    dsimp only [ddphi]
    field_simp [ne_of_gt hden]
    ring
  have hdphi_cont : ContinuousOn dphi (Set.Icc lo hi) := fun x hx ↦
    (hddphi_deriv x hx).continuousAt.continuousWithinAt
  have hddphi_cont : ContinuousOn ddphi (Set.Icc lo hi) := by
    have hrpow_cont : ContinuousOn (fun x : ℝ ↦ x ^ (p - 1)) (Set.Icc lo hi) := fun x hx ↦
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (hpos_on x hx).1))).continuousWithinAt
    have hrpowp_cont : ContinuousOn (fun x : ℝ ↦ x ^ p) (Set.Icc lo hi) := fun x hx ↦
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (hpos_on x hx).1))).continuousWithinAt
    exact ((continuousOn_const.mul hrpow_cont).mul
      ((continuousOn_const.mul hrpowp_cont).sub continuousOn_const)).div
      ((hrpowp_cont.add continuousOn_const).pow 3)
      (fun x hx ↦ pow_ne_zero 3 (ne_of_gt (hpos_on x hx).2))
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hdphi_cont
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hddphi_cont
  let B₁ : ℝ := max M1 1
  let B₂ : ℝ := max M2 1
  refine ⟨B₁, B₂, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro u hu
  have hX_mem : Xstar ∈ Set.Icc lo hi := ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
  have hXu_mem : Xstar + u ∈ Set.Icc lo hi := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hu
    exact ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩
  have h1 : ‖phi (Xstar + u) - phi Xstar‖ ≤ B₁ * ‖(Xstar + u) - Xstar‖ :=
    (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hdphi_deriv x hx).hasDerivWithinAt)
      (fun x hx ↦ le_trans (hM1 x hx) (le_max_left _ _)) hX_mem hXu_mem
  have hseg_sub : Set.uIcc Xstar (Xstar + u) ⊆ Set.Icc lo hi := by
    intro x hx
    rw [Set.mem_uIcc] at hx
    obtain ⟨hlo, hhi⟩ := abs_le.mp hu
    rcases hx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> constructor <;> dsimp [lo, hi] <;> linarith
  have hdphi_lip : ∀ x ∈ Set.uIcc Xstar (Xstar + u), ‖dphi x - dphi Xstar‖ ≤ B₂ * |u| := by
    intro x hx
    have hlip : ‖dphi x - dphi Xstar‖ ≤ B₂ * ‖x - Xstar‖ :=
      (convex_Icc lo hi).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t ht ↦ (hddphi_deriv t ht).hasDerivWithinAt)
        (fun t ht ↦ le_trans (hM2 t ht) (le_max_left _ _)) hX_mem (hseg_sub hx)
    have hdist : ‖x - Xstar‖ ≤ |u| := by
      rw [Real.norm_eq_abs, abs_le]
      rw [Set.mem_uIcc] at hx
      have hneg_u : -|u| ≤ u := neg_abs_le u
      have hpos_u : u ≤ |u| := le_abs_self u
      rcases hx with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> constructor <;> linarith
    exact le_trans hlip (mul_le_mul_of_nonneg_left hdist (by positivity))
  let psi : ℝ → ℝ := fun x ↦ phi x - phi Xstar - dphi Xstar * (x - Xstar)
  have hpsi_deriv : ∀ x ∈ Set.uIcc Xstar (Xstar + u),
      HasDerivWithinAt psi (dphi x - dphi Xstar) (Set.uIcc Xstar (Xstar + u)) x := by
    intro x hx
    have hsub : HasDerivAt (fun t : ℝ ↦ t - Xstar) 1 x := (hasDerivAt_id x).sub_const Xstar
    convert ((hdphi_deriv x (hseg_sub hx)).sub_const (phi Xstar) |>.sub
      (hsub.const_mul (dphi Xstar))).hasDerivWithinAt using 1
    ring
  have h2 : ‖psi (Xstar + u) - psi Xstar‖ ≤ B₂ * |u| * ‖(Xstar + u) - Xstar‖ :=
    (convex_uIcc Xstar (Xstar + u)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hpsi_deriv hdphi_lip Set.left_mem_uIcc Set.right_mem_uIcc
  simp only [psi, phi, dphi, sub_self, mul_zero, sub_zero, Real.norm_eq_abs,
    add_sub_cancel_left] at h1 h2
  refine ⟨h1, ?_⟩
  calc
    |(Xstar + u) / ((Xstar + u) ^ p + C) - Xstar / (Xstar ^ p + C) -
        ((1 - p) * Xstar ^ p + C) / (Xstar ^ p + C) ^ 2 * u| ≤ B₂ * |u| * |u| := h2
    _ = B₂ * u ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

private lemma vectorField_quadratic_remainder {R K M C D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hAD : A * D < E) (hDK : E < D * (A + K)) :
    let Xstar := interiorPreyEq D E A
    let Ystar := interiorPredatorEq R K M C D E A p
    let J := jacobianMatrix R K M C D E A p Xstar Ystar
    ∃ (r₀ K₁ K₂ : ℝ), 0 < r₀ ∧ 0 < K₁ ∧ 0 < K₂ ∧
      ∀ u v : ℝ, u ^ 2 + v ^ 2 ≤ r₀ ^ 2 →
        |preyRhs R K M C p (Xstar + u) (Ystar + v) - (J 0 0 * u + J 0 1 * v)| ≤
          K₁ * (u ^ 2 + v ^ 2) ∧
        |predatorRhs D E A (Xstar + u) (Ystar + v) - (J 1 0 * u + J 1 1 * v)| ≤
          K₂ * (u ^ 2 + v ^ 2) := by
  dsimp only
  set Xstar : ℝ := interiorPreyEq D E A
  set Ystar : ℝ := interiorPredatorEq R K M C D E A p
  set J : Matrix (Fin 2) (Fin 2) ℝ := jacobianMatrix R K M C D E A p Xstar Ystar
  have hpos := (interiorEq_pos_iff (E := E) (A := A) (p := p) hR hK hM hC hD).mpr ⟨hAD, hDK⟩
  have hXpos : 0 < Xstar := hpos.1
  have hYpos : 0 < Ystar := hpos.2
  obtain ⟨B₁, B₂, hB₁, hB₂, hphi⟩ := functionalResponse_quadratic_bound hC hXpos
  let r₀ : ℝ := Xstar / 2
  have hr₀ : 0 < r₀ := half_pos hXpos
  have hden0 : 0 < Xstar ^ p + C := add_pos (Real.rpow_pos_of_pos hXpos p) hC
  have heq1 : preyRhs R K M C p Xstar Ystar = 0 :=
    congrArg Prod.fst (interiorEq_isEquilibrium (ne_of_gt hD) (ne_of_gt hE)
      (ne_of_gt hK) (ne_of_gt hM) (ne_of_gt hden0))
  let K₁ : ℝ := R / K + M * B₁ / 2 + M * Ystar * B₂
  let K₂ : ℝ := E * (2 * (Xstar + A) * Ystar + (Xstar + A) * r₀ + Ystar ^ 2) /
    ((Xstar + A) ^ 2 * (A + r₀))
  have hK₁ : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; positivity
  refine ⟨r₀, K₁, K₂, hr₀, hK₁, hK₂, ?_⟩
  intro u v huv
  have hu2 : |u| ≤ r₀ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg v]) (le_of_lt hr₀))
  have hv2 : |v| ≤ r₀ :=
    abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg u]) (le_of_lt hr₀))
  obtain ⟨hphi1, hphi2⟩ := hphi u hu2
  let phi : ℝ → ℝ := fun x ↦ x / (x ^ p + C)
  let dphi0 : ℝ := ((1 - p) * Xstar ^ p + C) / (Xstar ^ p + C) ^ 2
  have hrem1 : preyRhs R K M C p (Xstar + u) (Ystar + v) - (J 0 0 * u + J 0 1 * v) =
      -(R / K) * u ^ 2 - M * v * (phi (Xstar + u) - phi Xstar) -
        M * Ystar * (phi (Xstar + u) - phi Xstar - dphi0 * u) := by
    have hcomm : C + Xstar ^ p = Xstar ^ p + C := add_comm C (Xstar ^ p)
    have hp_uv : preyRhs R K M C p (Xstar + u) (Ystar + v) =
        R * (Xstar + u) * (1 - (Xstar + u) / K) - M * (Ystar + v) * phi (Xstar + u) := by
      dsimp only [phi]; rw [preyRhs_def]; ring
    have hp_0 : preyRhs R K M C p Xstar Ystar =
        R * Xstar * (1 - Xstar / K) - M * Ystar * phi Xstar := by
      dsimp only [phi]; rw [preyRhs_def]; ring
    have hlin1 : J 0 0 * u + J 0 1 * v =
        (-M * Ystar * dphi0 - 2 * R * Xstar / K + R) * u - M * phi Xstar * v := by
      dsimp only [J, phi, dphi0]
      rw [jacobianMatrix_zero_zero, jacobianMatrix_zero_one, hcomm]
      ring
    have hdiff : (R * (Xstar + u) * (1 - (Xstar + u) / K) - M * (Ystar + v) * phi (Xstar + u)) -
        ((-M * Ystar * dphi0 - 2 * R * Xstar / K + R) * u - M * phi Xstar * v) -
        (R * Xstar * (1 - Xstar / K) - M * Ystar * phi Xstar) =
        -(R / K) * u ^ 2 - M * v * (phi (Xstar + u) - phi Xstar) -
          M * Ystar * (phi (Xstar + u) - phi Xstar - dphi0 * u) := by
      field_simp [ne_of_gt hK]; ring
    linarith [heq1, hp_uv, hp_0, hlin1, hdiff]
  have hbound1 : |preyRhs R K M C p (Xstar + u) (Ystar + v) - (J 0 0 * u + J 0 1 * v)| ≤
      K₁ * (u ^ 2 + v ^ 2) := by
    rw [hrem1]
    have huv_cross : |v| * |u| ≤ (u ^ 2 + v ^ 2) / 2 := by
      nlinarith [sq_abs u, sq_abs v, sq_nonneg (|u| - |v|)]
    calc
      |-(R / K) * u ^ 2 - M * v * (phi (Xstar + u) - phi Xstar) -
          M * Ystar * (phi (Xstar + u) - phi Xstar - dphi0 * u)|
        ≤ |-(R / K) * u ^ 2 - M * v * (phi (Xstar + u) - phi Xstar)| +
            |M * Ystar * (phi (Xstar + u) - phi Xstar - dphi0 * u)| := abs_sub _ _
      _ ≤ |-(R / K) * u ^ 2| + |M * v * (phi (Xstar + u) - phi Xstar)| +
            |M * Ystar * (phi (Xstar + u) - phi Xstar - dphi0 * u)| := by
          linarith [abs_sub (-(R / K) * u ^ 2) (M * v * (phi (Xstar + u) - phi Xstar))]
      _ = (R / K) * u ^ 2 + M * |v| * |phi (Xstar + u) - phi Xstar| +
            M * Ystar * |phi (Xstar + u) - phi Xstar - dphi0 * u| := by
          simp only [abs_neg, abs_mul, abs_of_pos hR, abs_of_pos hK, abs_of_pos hM,
            abs_of_pos hYpos, abs_div]
          rw [abs_of_nonneg (sq_nonneg u)]
      _ ≤ (R / K) * u ^ 2 + M * |v| * (B₁ * |u|) + M * Ystar * (B₂ * u ^ 2) := by
          have t1 : M * |v| * |phi (Xstar + u) - phi Xstar| ≤ M * |v| * (B₁ * |u|) :=
            mul_le_mul_of_nonneg_left hphi1 (by positivity)
          have t2 : M * Ystar * |phi (Xstar + u) - phi Xstar - dphi0 * u| ≤
              M * Ystar * (B₂ * u ^ 2) :=
            mul_le_mul_of_nonneg_left hphi2 (by positivity)
          linarith
      _ ≤ K₁ * (u ^ 2 + v ^ 2) := by
          have t0 : (R / K) * u ^ 2 ≤ (R / K) * (u ^ 2 + v ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg v]) (by positivity)
          have t1 : M * |v| * (B₁ * |u|) ≤ (M * B₁ / 2) * (u ^ 2 + v ^ 2) := by
            calc
              M * |v| * (B₁ * |u|) = (M * B₁) * (|v| * |u|) := by ring
              _ ≤ (M * B₁) * ((u ^ 2 + v ^ 2) / 2) :=
                  mul_le_mul_of_nonneg_left huv_cross (by positivity)
              _ = (M * B₁ / 2) * (u ^ 2 + v ^ 2) := by ring
          have t2 : M * Ystar * (B₂ * u ^ 2) ≤ (M * Ystar * B₂) * (u ^ 2 + v ^ 2) := by
            calc
              M * Ystar * (B₂ * u ^ 2) = (M * Ystar * B₂) * u ^ 2 := by ring
              _ ≤ (M * Ystar * B₂) * (u ^ 2 + v ^ 2) :=
                  mul_le_mul_of_nonneg_left (by linarith [sq_nonneg v]) (by positivity)
          dsimp only [K₁]
          linarith
  have hXA : Xstar + A = E / D := by dsimp only [Xstar]; rw [interiorPreyEq_def]; ring
  have hXA_pos : 0 < Xstar + A := add_pos hXpos hA
  have hXAu_pos : 0 < Xstar + A + u := by
    have := (abs_le.mp hu2).1; dsimp only [r₀] at this; linarith
  have hrem2 : predatorRhs D E A (Xstar + u) (Ystar + v) - (J 1 0 * u + J 1 1 * v) =
      E * u * ((Xstar + A) * (2 * Ystar * v + v ^ 2) - Ystar ^ 2 * u) /
        ((Xstar + A) ^ 2 * (Xstar + A + u)) := by
    have hD_eq : D = E / (Xstar + A) := by rw [hXA]; field_simp [ne_of_gt hD, ne_of_gt hE]
    dsimp only [J]
    simp only [predatorRhs_def, jacobianMatrix_one_zero, jacobianMatrix_one_one]
    have hcomm1 : Xstar + u + A = Xstar + A + u := by ring
    have hcomm2 : A + Xstar = Xstar + A := add_comm A Xstar
    rw [hcomm1, hcomm2, hD_eq]
    field_simp [ne_of_gt hXA_pos, ne_of_gt hXAu_pos]
    ring
  have hbound2 : |predatorRhs D E A (Xstar + u) (Ystar + v) - (J 1 0 * u + J 1 1 * v)| ≤
      K₂ * (u ^ 2 + v ^ 2) := by
    rw [hrem2, abs_div, abs_mul, abs_mul, abs_of_pos hE,
      abs_of_pos (mul_pos (sq_pos_of_pos hXA_pos) hXAu_pos)]
    have hpoly : |u| * |(Xstar + A) * (2 * Ystar * v + v ^ 2) - Ystar ^ 2 * u| ≤
        (2 * (Xstar + A) * Ystar + (Xstar + A) * r₀ + Ystar ^ 2) * (u ^ 2 + v ^ 2) := by
      have htri : |(Xstar + A) * (2 * Ystar * v + v ^ 2) - Ystar ^ 2 * u| ≤
          2 * (Xstar + A) * Ystar * |v| + (Xstar + A) * v ^ 2 + Ystar ^ 2 * |u| := by
        calc
          |(Xstar + A) * (2 * Ystar * v + v ^ 2) - Ystar ^ 2 * u|
            ≤ |(Xstar + A) * (2 * Ystar * v + v ^ 2)| + |Ystar ^ 2 * u| := abs_sub _ _
          _ = (Xstar + A) * |2 * Ystar * v + v ^ 2| + Ystar ^ 2 * |u| := by
              rw [abs_mul, abs_of_pos hXA_pos, abs_mul, abs_of_nonneg (sq_nonneg Ystar)]
          _ ≤ (Xstar + A) * (|2 * Ystar * v| + |v ^ 2|) + Ystar ^ 2 * |u| := by
              linarith [mul_le_mul_of_nonneg_left (abs_add_le (2 * Ystar * v) (v ^ 2))
                (le_of_lt hXA_pos)]
          _ = 2 * (Xstar + A) * Ystar * |v| + (Xstar + A) * v ^ 2 + Ystar ^ 2 * |u| := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hYpos,
                abs_of_nonneg (sq_nonneg v)]
              ring
      have huv_cross : |u| * |v| ≤ u ^ 2 + v ^ 2 := by
        have hsq : 0 ≤ (|u| - |v|) ^ 2 := sq_nonneg _
        have hnonneg : 0 ≤ |u| * |v| := mul_nonneg (abs_nonneg u) (abs_nonneg v)
        have hexp : (|u| - |v|) ^ 2 = u ^ 2 - 2 * |u| * |v| + v ^ 2 := by
          rw [sub_sq, sq_abs, sq_abs]
        linarith
      have t1 : 2 * (Xstar + A) * Ystar * (|u| * |v|) ≤
          2 * (Xstar + A) * Ystar * (u ^ 2 + v ^ 2) :=
        mul_le_mul_of_nonneg_left huv_cross (by positivity)
      have t2 : (Xstar + A) * (|u| * v ^ 2) ≤ (Xstar + A) * (r₀ * (u ^ 2 + v ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hu2 (sq_nonneg v))
          (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg u]) (le_of_lt hr₀))) (le_of_lt hXA_pos)
      have t3 : Ystar ^ 2 * u ^ 2 ≤ Ystar ^ 2 * (u ^ 2 + v ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg v]) (sq_nonneg Ystar)
      calc
        |u| * |(Xstar + A) * (2 * Ystar * v + v ^ 2) - Ystar ^ 2 * u|
          ≤ |u| * (2 * (Xstar + A) * Ystar * |v| + (Xstar + A) * v ^ 2 + Ystar ^ 2 * |u|) :=
            mul_le_mul_of_nonneg_left htri (abs_nonneg u)
        _ = 2 * (Xstar + A) * Ystar * (|u| * |v|) + (Xstar + A) * (|u| * v ^ 2) +
              Ystar ^ 2 * (|u| * |u|) := by ring
        _ = 2 * (Xstar + A) * Ystar * (|u| * |v|) + (Xstar + A) * (|u| * v ^ 2) +
              Ystar ^ 2 * u ^ 2 := by rw [← sq, sq_abs]
        _ ≤ 2 * (Xstar + A) * Ystar * (u ^ 2 + v ^ 2) + (Xstar + A) * (r₀ * (u ^ 2 + v ^ 2)) +
              Ystar ^ 2 * (u ^ 2 + v ^ 2) := by linarith
        _ = (2 * (Xstar + A) * Ystar + (Xstar + A) * r₀ + Ystar ^ 2) * (u ^ 2 + v ^ 2) := by ring
    have hdenom_lb : (Xstar + A) ^ 2 * (A + r₀) ≤ (Xstar + A) ^ 2 * (Xstar + A + u) := by
      have := (abs_le.mp hu2).1
      dsimp only [r₀] at *
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (Xstar + A))
    have hnum_le : E * |u| * |(Xstar + A) * (2 * Ystar * v + v ^ 2) - Ystar ^ 2 * u| ≤
        E * ((2 * (Xstar + A) * Ystar + (Xstar + A) * r₀ + Ystar ^ 2) * (u ^ 2 + v ^ 2)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpoly (le_of_lt hE)
    calc
      E * |u| * |(Xstar + A) * (2 * Ystar * v + v ^ 2) - Ystar ^ 2 * u| /
          ((Xstar + A) ^ 2 * (Xstar + A + u))
        ≤ E * ((2 * (Xstar + A) * Ystar + (Xstar + A) * r₀ + Ystar ^ 2) * (u ^ 2 + v ^ 2)) /
            ((Xstar + A) ^ 2 * (Xstar + A + u)) :=
          div_le_div_of_nonneg_right hnum_le
            (le_of_lt (mul_pos (sq_pos_of_pos hXA_pos) hXAu_pos))
      _ ≤ E * ((2 * (Xstar + A) * Ystar + (Xstar + A) * r₀ + Ystar ^ 2) * (u ^ 2 + v ^ 2)) /
            ((Xstar + A) ^ 2 * (A + r₀)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom_lb
      _ = K₂ * (u ^ 2 + v ^ 2) := by dsimp only [K₂]; ring
  exact ⟨hbound1, hbound2⟩

private lemma lyapunov_ode_exp_decay
    {R K M C D E A p Xstar Ystar j00 j01 j10 p11 p12 p22 mu1 mu2 K₁ K₂ r₀ : ℝ}
    (hXpos : 0 < Xstar) (hYpos : 0 < Ystar)
    (hp11 : 0 < p11) (hp12 : 0 < p12) (hp22 : 0 < p22)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2)
    (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (hr₀ : 0 < r₀)
    (hV : ∀ u v : ℝ,
      mu1 * (u ^ 2 + v ^ 2) ≤ p11 * u ^ 2 + 2 * p12 * u * v + p22 * v ^ 2 ∧
      p11 * u ^ 2 + 2 * p12 * u * v + p22 * v ^ 2 ≤ mu2 * (u ^ 2 + v ^ 2))
    (hlin : ∀ u v : ℝ,
      (2 * p11 * u + 2 * p12 * v) * (j00 * u + j01 * v) +
        (2 * p12 * u + 2 * p22 * v) * (j10 * u) = -(u ^ 2 + v ^ 2))
    (hrem : ∀ u v : ℝ, u ^ 2 + v ^ 2 ≤ r₀ ^ 2 →
      |preyRhs R K M C p (Xstar + u) (Ystar + v) - (j00 * u + j01 * v)| ≤
        K₁ * (u ^ 2 + v ^ 2) ∧
      |predatorRhs D E A (Xstar + u) (Ystar + v) - (j10 * u)| ≤
        K₂ * (u ^ 2 + v ^ 2)) :
    ∃ (delta c C₀ : ℝ), 0 < delta ∧ 0 < c ∧ 0 < C₀ ∧
      ∀ (T : ℝ) (X Y : ℝ → ℝ),
        IsClassicalSolution R K M C D E A p T X Y →
        ‖(X 0, Y 0) - (Xstar, Ystar)‖ < delta →
        ∀ t ∈ Set.Ico 0 T,
          0 < X t ∧ 0 < Y t ∧
          ‖(X t, Y t) - (Xstar, Ystar)‖ ≤
            C₀ * ‖(X 0, Y 0) - (Xstar, Ystar)‖ * Real.exp (-c * t) := by
  let K₃ : ℝ := 2 * (p11 + p12) * K₁ + 2 * (p12 + p22) * K₂
  have hK₃ : 0 < K₃ := by dsimp only [K₃]; positivity
  let r : ℝ := min (min r₀ (1 / (2 * K₃))) (min (Xstar / 2) (Ystar / 2))
  have hr : 0 < r := lt_min (lt_min hr₀ (div_pos zero_lt_one (by linarith)))
    (lt_min (half_pos hXpos) (half_pos hYpos))
  let gamma : ℝ := 1 / (2 * mu2)
  have hgamma : 0 < gamma := div_pos zero_lt_one (by linarith)
  let c : ℝ := gamma / 2
  have hc : 0 < c := half_pos hgamma
  let C₀ : ℝ := Real.sqrt (2 * mu2 / mu1)
  have hC₀ : 0 < C₀ := Real.sqrt_pos.mpr (div_pos (by linarith) hmu1)
  let delta : ℝ := min (r / 2) (r * Real.sqrt (mu1 / (2 * mu2)))
  have hdelta : 0 < delta := lt_min (half_pos hr)
    (mul_pos hr (Real.sqrt_pos.mpr (div_pos hmu1 (by linarith))))
  refine ⟨delta, c, C₀, hdelta, hc, hC₀, ?_⟩
  intro T X Y hsol hinit
  let W : ℝ → ℝ := fun t ↦
    p11 * (X t - Xstar) ^ 2 + 2 * p12 * (X t - Xstar) * (Y t - Ystar) + p22 * (Y t - Ystar) ^ 2
  have hW_deriv : ∀ t ∈ Set.Ico 0 T,
      HasDerivAt W
        ((2 * p11 * (X t - Xstar) + 2 * p12 * (Y t - Ystar)) *
            preyRhs R K M C p (X t) (Y t) +
          (2 * p12 * (X t - Xstar) + 2 * p22 * (Y t - Ystar)) *
            predatorRhs D E A (X t) (Y t)) t := by
    intro t ht
    obtain ⟨hdX, hdY⟩ := hsol t ht
    have hdu := hdX.sub_const Xstar
    have hdv := hdY.sub_const Ystar
    have ht1 : HasDerivAt (fun s ↦ p11 * (X s - Xstar) ^ 2)
        (2 * p11 * (X t - Xstar) * preyRhs R K M C p (X t) (Y t)) t := by
      convert (hdu.pow 2).const_mul p11 using 1; ring
    have ht2 : HasDerivAt (fun s ↦ 2 * p12 * (X s - Xstar) * (Y s - Ystar))
        (2 * p12 * preyRhs R K M C p (X t) (Y t) * (Y t - Ystar) +
          2 * p12 * (X t - Xstar) * predatorRhs D E A (X t) (Y t)) t := by
      convert ((hdu.const_mul (2 * p12)).mul hdv) using 1
    have ht3 : HasDerivAt (fun s ↦ p22 * (Y s - Ystar) ^ 2)
        (2 * p22 * (Y t - Ystar) * predatorRhs D E A (X t) (Y t)) t := by
      convert (hdv.pow 2).const_mul p22 using 1
      norm_num
      ring
    convert (ht1.add ht2).add ht3 using 1; ring
  have hW_decay_step : ∀ t ∈ Set.Ico 0 T,
      (X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2 ≤ r ^ 2 →
      deriv (fun s ↦ Real.exp (gamma * s) * W s) t ≤ 0 := by
    intro t ht hball
    have hr_le_r0 : r ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
    have hr_le_K3 : r ≤ 1 / (2 * K₃) := le_trans (min_le_left _ _) (min_le_right _ _)
    have hball0 : (X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2 ≤ r₀ ^ 2 :=
      le_trans hball (sq_le_sq.mpr (by rw [abs_of_pos hr, abs_of_pos hr₀]; exact hr_le_r0))
    obtain ⟨hb1, hb2⟩ := hrem (X t - Xstar) (Y t - Ystar) hball0
    rw [add_sub_cancel, add_sub_cancel] at hb1 hb2
    have hlin_uv := hlin (X t - Xstar) (Y t - Ystar)
    have hu_abs : |X t - Xstar| ≤ r :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (Y t - Ystar)]) (le_of_lt hr))
    have hv_abs : |Y t - Ystar| ≤ r :=
      abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (X t - Xstar)]) (le_of_lt hr))
    have hcross1 : |2 * p11 * (X t - Xstar) + 2 * p12 * (Y t - Ystar)| ≤ 2 * (p11 + p12) * r := by
      calc
        |2 * p11 * (X t - Xstar) + 2 * p12 * (Y t - Ystar)|
          ≤ |2 * p11 * (X t - Xstar)| + |2 * p12 * (Y t - Ystar)| := abs_add_le _ _
        _ = 2 * p11 * |X t - Xstar| + 2 * p12 * |Y t - Ystar| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
              abs_of_pos hp11, abs_of_pos hp12]
        _ ≤ 2 * (p11 + p12) * r := by
            have h1 := mul_le_mul_of_nonneg_left hu_abs (by positivity : 0 ≤ 2 * p11)
            have h2 := mul_le_mul_of_nonneg_left hv_abs (by positivity : 0 ≤ 2 * p12)
            linarith
    have hcross2 : |2 * p12 * (X t - Xstar) + 2 * p22 * (Y t - Ystar)| ≤ 2 * (p12 + p22) * r := by
      calc
        |2 * p12 * (X t - Xstar) + 2 * p22 * (Y t - Ystar)|
          ≤ |2 * p12 * (X t - Xstar)| + |2 * p22 * (Y t - Ystar)| := abs_add_le _ _
        _ = 2 * p12 * |X t - Xstar| + 2 * p22 * |Y t - Ystar| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
              abs_of_pos hp12, abs_of_pos hp22]
        _ ≤ 2 * (p12 + p22) * r := by
            have h1 := mul_le_mul_of_nonneg_left hu_abs (by positivity : 0 ≤ 2 * p12)
            have h2 := mul_le_mul_of_nonneg_left hv_abs (by positivity : 0 ≤ 2 * p22)
            linarith
    have hrem_tot :
        (2 * p11 * (X t - Xstar) + 2 * p12 * (Y t - Ystar)) *
            (preyRhs R K M C p (X t) (Y t) - (j00 * (X t - Xstar) + j01 * (Y t - Ystar))) +
          (2 * p12 * (X t - Xstar) + 2 * p22 * (Y t - Ystar)) *
            (predatorRhs D E A (X t) (Y t) - j10 * (X t - Xstar)) ≤
          (1 / 2) * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2) := by
      have ht1 : (2 * p11 * (X t - Xstar) + 2 * p12 * (Y t - Ystar)) *
          (preyRhs R K M C p (X t) (Y t) - (j00 * (X t - Xstar) + j01 * (Y t - Ystar))) ≤
          2 * (p11 + p12) * r * (K₁ * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2)) :=
        le_trans (by rw [← abs_mul]; exact le_abs_self _)
          (mul_le_mul hcross1 hb1 (abs_nonneg _) (by positivity))
      have ht2 : (2 * p12 * (X t - Xstar) + 2 * p22 * (Y t - Ystar)) *
          (predatorRhs D E A (X t) (Y t) - j10 * (X t - Xstar)) ≤
          2 * (p12 + p22) * r * (K₂ * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2)) :=
        le_trans (by rw [← abs_mul]; exact le_abs_self _)
          (mul_le_mul hcross2 hb2 (abs_nonneg _) (by positivity))
      have hrK3 : K₃ * r ≤ 1 / 2 := by
        have := (le_div_iff₀ (by linarith : 0 < 2 * K₃)).mp hr_le_K3
        linarith
      calc
        _ ≤ (K₃ * r) * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2) := by dsimp only [K₃]; linarith
        _ ≤ (1 / 2) * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2) :=
            mul_le_mul_of_nonneg_right hrK3 (by positivity)
    have hW'_le :
        (2 * p11 * (X t - Xstar) + 2 * p12 * (Y t - Ystar)) * preyRhs R K M C p (X t) (Y t) +
          (2 * p12 * (X t - Xstar) + 2 * p22 * (Y t - Ystar)) * predatorRhs D E A (X t) (Y t) ≤
          -(1 / 2) * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2) := by linarith
    have hW_le : gamma * W t ≤ (1 / 2) * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2) := by
      dsimp only [gamma]
      calc
        1 / (2 * mu2) * W t ≤ 1 / (2 * mu2) * (mu2 * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2)) :=
          mul_le_mul_of_nonneg_left (hV (X t - Xstar) (Y t - Ystar)).2 (by positivity)
        _ = (1 / 2) * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2) := by field_simp [ne_of_gt hmu2]
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (gamma * s) * W s)
        (Real.exp (gamma * t) * (gamma * W t +
          ((2 * p11 * (X t - Xstar) + 2 * p12 * (Y t - Ystar)) *
              preyRhs R K M C p (X t) (Y t) +
            (2 * p12 * (X t - Xstar) + 2 * p22 * (Y t - Ystar)) *
              predatorRhs D E A (X t) (Y t)))) t := by
      have he : HasDerivAt (fun s ↦ Real.exp (gamma * s)) (Real.exp (gamma * t) * gamma) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul gamma).exp
      convert he.mul (hW_deriv t ht) using 1; ring
    rw [hexp_d.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hnorm0 : |X 0 - Xstar| < delta ∧ |Y 0 - Ystar| < delta := by
    rw [Prod.norm_def, max_lt_iff] at hinit
    simpa [Real.norm_eq_abs] using hinit
  have hW0_lt : W 0 < mu1 * r ^ 2 := by
    have hdelta_le : delta ≤ r * Real.sqrt (mu1 / (2 * mu2)) := min_le_right _ _
    have hsq : delta ^ 2 ≤ r ^ 2 * (mu1 / (2 * mu2)) := by
      calc
        delta ^ 2 ≤ (r * Real.sqrt (mu1 / (2 * mu2))) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos hdelta, abs_of_pos (mul_pos hr (Real.sqrt_pos.mpr
            (div_pos hmu1 (by linarith))))]; exact hdelta_le)
        _ = r ^ 2 * (mu1 / (2 * mu2)) := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hmu1) (by linarith))]
    have hu0 : (X 0 - Xstar) ^ 2 < delta ^ 2 := by
      rw [← sq_abs (X 0 - Xstar)]
      exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hdelta]; exact hnorm0.1)
    have hv0 : (Y 0 - Ystar) ^ 2 < delta ^ 2 := by
      rw [← sq_abs (Y 0 - Ystar)]
      exact sq_lt_sq.mpr (by rw [abs_abs, abs_of_pos hdelta]; exact hnorm0.2)
    have hmu_eq : mu2 * (2 * (r ^ 2 * (mu1 / (2 * mu2)))) = mu1 * r ^ 2 := by
      field_simp [ne_of_gt hmu2]
    calc
      W 0 ≤ mu2 * ((X 0 - Xstar) ^ 2 + (Y 0 - Ystar) ^ 2) :=
          (hV (X 0 - Xstar) (Y 0 - Ystar)).2
      _ < mu2 * (2 * delta ^ 2) := mul_lt_mul_of_pos_left (by linarith) hmu2
      _ ≤ mu2 * (2 * (r ^ 2 * (mu1 / (2 * mu2)))) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hmu2)
      _ = mu1 * r ^ 2 := hmu_eq
  have hW_stay : ∀ t ∈ Set.Ico 0 T, W t < mu1 * r ^ 2 := by
    intro t ht
    by_contra hge
    push Not at hge
    let S : Set ℝ := Set.Icc 0 t ∩ W ⁻¹' Set.Ici (mu1 * r ^ 2)
    have hW_cont : ContinuousOn W (Set.Icc 0 t) := fun s hs ↦
      (hW_deriv s ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩).continuousAt.continuousWithinAt
    have hS_closed : IsClosed S :=
      hW_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_refl t⟩, hge⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    set tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_pos : 0 < tstar := by
      rcases eq_or_lt_of_le htstar_mem.1.1 with h0 | hpos_t
      · have hge0 : mu1 * r ^ 2 ≤ W 0 := by simpa [← h0] using htstar_mem.2
        linarith
      · exact hpos_t
    have hmono : AntitoneOn (fun s ↦ Real.exp (gamma * s) * W s) (Set.Icc 0 tstar) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 tstar)
      · exact (Continuous.continuousOn (by fun_prop)).mul
          (hW_cont.mono (Set.Icc_subset_Icc_right htstar_mem.1.2))
      · intro s hs
        rw [interior_Icc] at hs
        have hsT : s ∈ Set.Ico 0 T :=
          ⟨le_of_lt hs.1, lt_of_lt_of_le hs.2 (le_trans htstar_mem.1.2 (le_of_lt ht.2))⟩
        have he : DifferentiableAt ℝ (fun τ ↦ Real.exp (gamma * τ)) s := by fun_prop
        exact (he.mul (hW_deriv s hsT).differentiableAt).differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hsT : s ∈ Set.Ico 0 T :=
          ⟨le_of_lt hs.1, lt_of_lt_of_le hs.2 (le_trans htstar_mem.1.2 (le_of_lt ht.2))⟩
        have hs_not_S : s ∉ S := fun hmem ↦ not_lt_of_ge (csInf_le hS_bdd hmem) hs.2
        have hWs : W s < mu1 * r ^ 2 := by
          by_contra hge_s
          push Not at hge_s
          exact hs_not_S ⟨⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) htstar_mem.1.2⟩, hge_s⟩
        have hball_s : (X s - Xstar) ^ 2 + (Y s - Ystar) ^ 2 ≤ r ^ 2 :=
          le_of_mul_le_mul_left (le_trans (hV (X s - Xstar) (Y s - Ystar)).1 (le_of_lt hWs)) hmu1
        exact hW_decay_step s hsT hball_s
    have hdec := hmono ⟨le_refl 0, le_of_lt htstar_pos⟩ ⟨le_of_lt htstar_pos, le_refl tstar⟩
      (le_of_lt htstar_pos)
    simp only [mul_zero, Real.exp_zero, one_mul] at hdec
    have hexp_gt : 1 < Real.exp (gamma * tstar) :=
      Real.one_lt_exp_iff.mpr (mul_pos hgamma htstar_pos)
    have hW_pos_tstar : 0 < W tstar := lt_of_lt_of_le (mul_pos hmu1 (sq_pos_of_pos hr)) htstar_mem.2
    have hcontra : W tstar < Real.exp (gamma * tstar) * W tstar := by
      simpa using mul_lt_mul_of_pos_right hexp_gt hW_pos_tstar
    have hge_tstar : mu1 * r ^ 2 ≤ W tstar := htstar_mem.2
    linarith
  have hmono_all : AntitoneOn (fun s ↦ Real.exp (gamma * s) * W s) (Set.Ico 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico 0 T)
    · intro s hs
      have he : ContinuousAt (fun τ ↦ Real.exp (gamma * τ)) s := by fun_prop
      exact (he.mul (hW_deriv s hs).continuousAt).continuousWithinAt
    · intro s hs
      have hs_ico : s ∈ Set.Ico 0 T := interior_subset hs
      have he : DifferentiableAt ℝ (fun τ ↦ Real.exp (gamma * τ)) s := by fun_prop
      exact (he.mul (hW_deriv s hs_ico).differentiableAt).differentiableWithinAt
    · intro s hs
      have hs_ico : s ∈ Set.Ico 0 T := interior_subset hs
      have hball_s : (X s - Xstar) ^ 2 + (Y s - Ystar) ^ 2 ≤ r ^ 2 :=
        le_of_mul_le_mul_left (le_trans (hV (X s - Xstar) (Y s - Ystar)).1
          (le_of_lt (hW_stay s hs_ico))) hmu1
      exact hW_decay_step s hs_ico hball_s
  intro t ht
  have hball_t : (X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2 < r ^ 2 :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt (hV (X t - Xstar) (Y t - Ystar)).1 (hW_stay t ht))
      (le_of_lt hmu1)
  have hr_X : r ≤ Xstar / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hr_Y : r ≤ Ystar / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hXt_pos : 0 < X t := by
    have hle := abs_le_of_sq_le_sq' (a := X t - Xstar) (b := r)
      (by linarith [sq_nonneg (Y t - Ystar)]) (le_of_lt hr)
    linarith [hle.1]
  have hYt_pos : 0 < Y t := by
    have hle := abs_le_of_sq_le_sq' (a := Y t - Ystar) (b := r)
      (by linarith [sq_nonneg (X t - Xstar)]) (le_of_lt hr)
    linarith [hle.1]
  have hdec_t := hmono_all ⟨le_refl 0, lt_of_le_of_lt ht.1 ht.2⟩ ht ht.1
  simp only [mul_zero, Real.exp_zero, one_mul] at hdec_t
  have hWt_le : W t ≤ W 0 * Real.exp (-gamma * t) := by
    have h1 : W t ≤ W 0 / Real.exp (gamma * t) := (le_div_iff₀' (Real.exp_pos _)).mpr hdec_t
    rwa [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at h1
  let n0 : ℝ := ‖(X 0, Y 0) - (Xstar, Ystar)‖
  let nt : ℝ := ‖(X t, Y t) - (Xstar, Ystar)‖
  have hnt_sq : nt ^ 2 ≤ (X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2 := by
    have hnt_le : nt ≤ max |X t - Xstar| |Y t - Ystar| := by
      have h1 : (X t, Y t) - (Xstar, Ystar) = (X t - Xstar, Y t - Ystar) := rfl
      dsimp only [nt]
      rw [h1, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    have hnt_nn : 0 ≤ nt := norm_nonneg _
    rcases le_total |X t - Xstar| |Y t - Ystar| with hle | hle
    · rw [max_eq_right hle] at hnt_le
      have hy_sq : nt ^ 2 ≤ (Y t - Ystar) ^ 2 := by
        rw [← sq_abs (Y t - Ystar)]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hnt_nn]; exact hnt_le)
      linarith [sq_nonneg (X t - Xstar)]
    · rw [max_eq_left hle] at hnt_le
      have hx_sq : nt ^ 2 ≤ (X t - Xstar) ^ 2 := by
        rw [← sq_abs (X t - Xstar)]
        exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hnt_nn]; exact hnt_le)
      linarith [sq_nonneg (Y t - Ystar)]
  have hn0_sq : (X 0 - Xstar) ^ 2 + (Y 0 - Ystar) ^ 2 ≤ 2 * n0 ^ 2 := by
    have hx0 : |X 0 - Xstar| ≤ n0 := by
      simp [Real.norm_eq_abs, n0]
    have hy0 : |Y 0 - Ystar| ≤ n0 := by
      simp [Real.norm_eq_abs, n0]
    have hn0_nn : 0 ≤ n0 := norm_nonneg ((X 0, Y 0) - (Xstar, Ystar))
    have hx0_sq : (X 0 - Xstar) ^ 2 ≤ n0 ^ 2 := by
      rw [← sq_abs (X 0 - Xstar)]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hn0_nn]; exact hx0)
    have hy0_sq : (Y 0 - Ystar) ^ 2 ≤ n0 ^ 2 := by
      rw [← sq_abs (Y 0 - Ystar)]
      exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hn0_nn]; exact hy0)
    linarith
  have hsq_bound : nt ^ 2 ≤ (C₀ * n0 * Real.exp (-c * t)) ^ 2 := by
    have hlb := (hV (X t - Xstar) (Y t - Ystar)).1
    have hub := (hV (X 0 - Xstar) (Y 0 - Ystar)).2
    have hC₀_sq : C₀ ^ 2 = 2 * mu2 / mu1 :=
      Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hmu1))
    have hexp_sq : (Real.exp (-c * t)) ^ 2 = Real.exp (-gamma * t) := by
      rw [← Real.exp_nat_mul]; congr 1; dsimp only [c]; ring
    have hW0_exp : W 0 * Real.exp (-gamma * t) ≤
        mu2 * (2 * n0 ^ 2) * Real.exp (-gamma * t) :=
      mul_le_mul_of_nonneg_right
        (le_trans hub (mul_le_mul_of_nonneg_left hn0_sq (le_of_lt hmu2)))
        (le_of_lt (Real.exp_pos _))
    have hdiv : (X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2 ≤
        (2 * mu2 / mu1) * n0 ^ 2 * Real.exp (-gamma * t) := by
      have : mu1 * ((X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2) ≤
          mu1 * ((2 * mu2 / mu1) * n0 ^ 2 * Real.exp (-gamma * t)) := by
        have h1 : mu1 * ((2 * mu2 / mu1) * n0 ^ 2 * Real.exp (-gamma * t)) =
            mu2 * (2 * n0 ^ 2) * Real.exp (-gamma * t) := by field_simp [ne_of_gt hmu1]
        linarith
      exact le_of_mul_le_mul_left this hmu1
    calc
      nt ^ 2 ≤ (X t - Xstar) ^ 2 + (Y t - Ystar) ^ 2 := hnt_sq
      _ ≤ (2 * mu2 / mu1) * n0 ^ 2 * Real.exp (-gamma * t) := hdiv
      _ = (C₀ * n0 * Real.exp (-c * t)) ^ 2 := by rw [mul_pow, mul_pow, hC₀_sq, hexp_sq]
  exact ⟨hXt_pos, hYt_pos, (abs_le_of_sq_le_sq' hsq_bound (by positivity)).2⟩

/-- **Theorem 8** (`\label{thm:stable_int}`, lines 708–714): when `C > C_H` and
`A * D < E < D * (A + K)` (with positive parameters), the interior equilibrium
`E₂ = (X*, Y*)` is nonlinearly locally asymptotically stable: there exist `δ > 0`, `c > 0`, and
`C₀ > 0` such that any classical solution `(X, Y)` of `\eqref{model}` on `[0, T)` starting within
`δ` of `E₂` remains in `(0, ∞)²` and decays exponentially to `E₂` at rate `c`. -/
theorem interiorEq_nonlinear_lyapunov_stable
    {R K M C D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M) (hC : 0 < C)
    (hD : 0 < D) (hE : 0 < E) (hA : 0 < A)
    (hAD : A * D < E) (hDK : E < D * (A + K))
    (hCH : hopfThreshold K D E A p < C) :
    ∃ (δ c C₀ : ℝ), 0 < δ ∧ 0 < c ∧ 0 < C₀ ∧
      ∀ (T : ℝ) (X Y : ℝ → ℝ),
        IsClassicalSolution R K M C D E A p T X Y →
        ‖(X 0, Y 0) - interiorEq R K M C D E A p‖ < δ →
        ∀ t ∈ Set.Ico 0 T,
          0 < X t ∧ 0 < Y t ∧
          ‖(X t, Y t) - interiorEq R K M C D E A p‖ ≤
            C₀ * ‖(X 0, Y 0) - interiorEq R K M C D E A p‖ * Real.exp (-c * t) := by
  have hpos := (interiorEq_pos_iff (E := E) (A := A) (p := p) hR hK hM hC hD).mpr ⟨hAD, hDK⟩
  have hden0 : 0 < (E / D - A) ^ p + C :=
    add_pos (Real.rpow_pos_of_pos (sub_pos.mpr ((lt_div_iff₀ hD).mpr hAD)) p) hC
  obtain ⟨_, h01, h10, h11⟩ := jacobian_interiorEq_entries (R := R)
    (ne_of_gt hD) (ne_of_gt hE) (ne_of_gt hK) (ne_of_gt hM) (ne_of_gt hden0)
  have htr_neg : jacobianMatrix R K M C D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p) 0 0 < 0 := by
    have htr := (trace_jacobian_interiorEq_neg_iff hR hK hM hC hD hE hAD).mpr hCH
    rw [Matrix.trace_fin_two, h11, add_zero] at htr
    exact htr
  have h01_neg : jacobianMatrix R K M C D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p) 0 1 < 0 := by
    rw [h01, neg_lt_zero]
    exact div_pos (mul_pos hM (sub_pos.mpr hAD)) (mul_pos hD hden0)
  have h10_pos : 0 < jacobianMatrix R K M C D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p) 1 0 := by
    rw [h10]
    have hne : E - D * (A + K) ≠ 0 := by linarith
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hR) (sq_pos_of_ne_zero hne))
      (sq_pos_of_pos hden0)) (mul_pos (mul_pos hE (sq_pos_of_pos hK)) (sq_pos_of_pos hM))
  obtain ⟨hp11, hp12, hp22, hpdet⟩ := lyapunovCoeffs_pos_and_det htr_neg h01_neg h10_pos
  obtain ⟨mu1, mu2, hmu1, hmu2, hV⟩ := lyapunov_form_bounds hp11 hp12 hp22 hpdet
  obtain ⟨r₀, K₁, K₂, hr₀, hK₁, hK₂, hrem⟩ :=
    vectorField_quadratic_remainder hR hK hM hC hD hE hA hAD hDK
  have hrem' : ∀ u v : ℝ, u ^ 2 + v ^ 2 ≤ r₀ ^ 2 →
      |preyRhs R K M C p (interiorPreyEq D E A + u) (interiorPredatorEq R K M C D E A p + v) -
          (jacobianMatrix R K M C D E A p
            (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p) 0 0 * u +
           jacobianMatrix R K M C D E A p
            (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p) 0 1 * v)| ≤
        K₁ * (u ^ 2 + v ^ 2) ∧
      |predatorRhs D E A (interiorPreyEq D E A + u) (interiorPredatorEq R K M C D E A p + v) -
          jacobianMatrix R K M C D E A p
            (interiorPreyEq D E A) (interiorPredatorEq R K M C D E A p) 1 0 * u| ≤
        K₂ * (u ^ 2 + v ^ 2) := by
    intro u v huv
    obtain ⟨hb1, hb2⟩ := hrem u v huv
    rw [h11, zero_mul, add_zero] at hb2
    exact ⟨hb1, hb2⟩
  obtain ⟨δ, c, C₀, hδ, hc, hC₀, hdecay⟩ :=
    lyapunov_ode_exp_decay hpos.1 hpos.2 hp11 hp12 hp22 hmu1 hmu2 hK₁ hK₂ hr₀ hV
      (fun u v ↦ lyapunov_linear_deriv (ne_of_lt htr_neg) (ne_of_lt h01_neg) (ne_of_gt h10_pos))
      hrem'
  refine ⟨δ, c, C₀, hδ, hc, hC₀, ?_⟩
  intro T X Y hsol hinit t ht
  have heq_E2 : interiorEq R K M C D E A p =
      (interiorPreyEq D E A, interiorPredatorEq R K M C D E A p) :=
    Prod.ext (interiorEq_fst R K M C D E A p) (interiorEq_snd R K M C D E A p)
  rw [heq_E2] at hinit ⊢
  exact hdecay T X Y hsol hinit t ht

/-! ### Hopf Bifurcation Spectral Crossing and Transversality (`Theorem 9`, lines 718–724) -/

/-- **Theorem 9, Part I** (`\label{thm:hopf-bif}`, lines 718–724): at `C = C_H > 0` (with
`A * D < E < D * (A + K)`), the trace of `J(E₂)` vanishes, `0 < det J(E₂)`, and the characteristic
polynomial of `J(E₂)` factors as `λ^2 + ω₀^2` with `ω₀ = √(det J(E₂)) > 0`. -/
theorem hopf_bifurcation_pure_imaginary_eigenvalues
    {R K M D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M)
    (hD : 0 < D) (hE : 0 < E)
    (hAD : A * D < E) (hDK : E < D * (A + K))
    (hCH : 0 < hopfThreshold K D E A p) :
    let C_H := hopfThreshold K D E A p
    let J := jacobianMatrix R K M C_H D E A p
      (interiorPreyEq D E A) (interiorPredatorEq R K M C_H D E A p)
    let ω₀ := Real.sqrt J.det
    J.trace = 0 ∧ 0 < J.det ∧ 0 < ω₀ ∧
      ∀ lam : ℂ, (lam - J 0 0) * (lam - J 1 1) - J 0 1 * J 1 0 = lam ^ 2 + (ω₀ : ℂ) ^ 2 := by
  dsimp only
  set C_H : ℝ := hopfThreshold K D E A p
  set J : Matrix (Fin 2) (Fin 2) ℝ := jacobianMatrix R K M C_H D E A p
    (interiorPreyEq D E A) (interiorPredatorEq R K M C_H D E A p)
  have hX : 0 < E / D - A := sub_pos.mpr ((lt_div_iff₀ hD).mpr hAD)
  have hden : 0 < (E / D - A) ^ p + C_H := add_pos (Real.rpow_pos_of_pos hX p) hCH
  have hEAD : E - A * D ≠ 0 := by linarith
  have htr : J.trace = 0 := by
    rw [trace_jacobian_interiorEq (ne_of_gt hD) (ne_of_gt hE) (ne_of_gt hK) (ne_of_gt hM)
      (ne_of_gt hden)]
    apply div_eq_zero_iff.mpr
    left
    have hCH_eq : C_H * (E - A * D) =
        (E / D - A) ^ p * (A * D * p + A * D + D * K * p - E * p - E) := by
      dsimp only [C_H]
      rw [hopfThreshold_def, div_mul_cancel₀ _ hEAD]
    linear_combination -R * hCH_eq
  have hdet : 0 < J.det :=
    det_jacobian_interiorEq_pos hR hK hM hCH hD hE hAD hDK
  refine ⟨htr, hdet, Real.sqrt_pos.mpr hdet, ?_⟩
  intro lam
  have hchar : (lam - J 0 0) * (lam - J 1 1) - J 0 1 * J 1 0 =
      lam ^ 2 - (J.trace : ℂ) * lam + (J.det : ℂ) := by
    simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rw [hchar, htr, Complex.ofReal_zero, zero_mul, sub_zero]
  have hsq : ((Real.sqrt J.det : ℝ) : ℂ) ^ 2 = (J.det : ℂ) := by
    exact_mod_cast Real.sq_sqrt (le_of_lt hdet)
  rw [hsq]

/-- **Theorem 9, Part II — Transversality** (`\label{thm:hopf-bif}`, lines 718–724): the trace of
`J(E₂)` is differentiable with respect to `C` at `C = C_H` with strictly negative derivative
`R * (A * D - E) / (D * K * ((E / D - A) ^ p + C_H)) < 0` (in particular, `≠ 0`). -/
theorem hopf_bifurcation_transversality
    {R K M D E A p : ℝ}
    (hR : 0 < R) (hK : 0 < K) (hM : 0 < M)
    (hD : 0 < D) (hE : 0 < E)
    (hAD : A * D < E)
    (hCH : 0 < hopfThreshold K D E A p) :
    let C_H := hopfThreshold K D E A p
    let dtr := R * (A * D - E) / (D * K * ((E / D - A) ^ p + C_H))
    HasDerivAt
      (fun C' ↦ (jacobianMatrix R K M C' D E A p
        (interiorPreyEq D E A) (interiorPredatorEq R K M C' D E A p)).trace)
      dtr C_H ∧ dtr < 0 ∧ dtr ≠ 0 := by
  dsimp only
  set C_H : ℝ := hopfThreshold K D E A p
  set S₀ : ℝ := (E / D - A) ^ p
  have hX : 0 < E / D - A := sub_pos.mpr ((lt_div_iff₀ hD).mpr hAD)
  have hden_CH : 0 < S₀ + C_H := add_pos (Real.rpow_pos_of_pos hX p) hCH
  set alpha : ℝ := R * (A * D - E)
  set beta : ℝ := R * S₀ * (A * D * (p + 1) + D * K * p - E * (p + 1))
  set gamma : ℝ := D * K
  have hgamma : gamma ≠ 0 := mul_ne_zero (ne_of_gt hD) (ne_of_gt hK)
  have hvanish : alpha * C_H + beta = 0 := by
    have hEAD : E - A * D ≠ 0 := by linarith
    dsimp only [alpha, beta, C_H, S₀]
    rw [hopfThreshold_def]
    field_simp [hEAD]
    ring
  have hderiv_rat : HasDerivAt (fun C' : ℝ ↦ (alpha * C' + beta) / (gamma * (S₀ + C')))
      (alpha / (gamma * (S₀ + C_H))) C_H := by
    have hnum : HasDerivAt (fun C' : ℝ ↦ alpha * C' + beta) alpha C_H := by
      simpa using ((hasDerivAt_id C_H).const_mul alpha).add_const beta
    have hden : HasDerivAt (fun C' : ℝ ↦ gamma * (S₀ + C')) gamma C_H := by
      simpa using ((hasDerivAt_id C_H).const_add S₀).const_mul gamma
    have hq := hnum.div hden (mul_ne_zero hgamma (ne_of_gt hden_CH))
    convert hq using 1
    rw [hvanish, zero_mul, sub_zero]
    field_simp [hgamma, ne_of_gt hden_CH]
  have hev : (fun C' : ℝ ↦ (alpha * C' + beta) / (gamma * (S₀ + C'))) =ᶠ[𝓝 C_H]
      (fun C' ↦ (jacobianMatrix R K M C' D E A p
        (interiorPreyEq D E A) (interiorPredatorEq R K M C' D E A p)).trace) := by
    filter_upwards [Ioi_mem_nhds (by linarith : -S₀ < C_H)] with C' hC'
    have hlt : -S₀ < C' := hC'
    rw [trace_jacobian_interiorEq (ne_of_gt hD) (ne_of_gt hE) (ne_of_gt hK) (ne_of_gt hM)
      (by linarith : S₀ + C' ≠ 0)]
    dsimp only [alpha, beta, gamma, S₀]
    ring
  have hdtr_neg : R * (A * D - E) / (D * K * ((E / D - A) ^ p + C_H)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hR (by linarith))
      (mul_pos (mul_pos hD hK) hden_CH)
  exact ⟨hderiv_rat.congr_of_eventuallyEq hev.symm, hdtr_neg, ne_of_lt hdtr_neg⟩

/-! ### Worked Numerical Examples (`Example 1`, lines 728–737; `Remark 2`, lines 291–296) -/

/-- **Example 1** (`\label{exam1}`, lines 728–737): for `K = 1, D = 0.4, E = 0.2, A = 0.2, p = 2`,
the critical Hopf threshold is `C_H = 0.33 = 33 / 100`. -/
theorem example1_hopfThreshold :
    hopfThreshold 1 (4 / 10) (2 / 10) (2 / 10) 2 = 33 / 100 := by
  rw [hopfThreshold_def]
  have hbase : (2 / 10 : ℝ) / (4 / 10) - 2 / 10 = 3 / 10 := by norm_num
  have hpow : ((3 / 10 : ℝ) ^ (2 : ℝ)) = 9 / 100 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hbase, hpow]
  norm_num

/-- **Remark 2** (lines 291–296): for `R = 1, K = 1, M = 1.2, C = 0.3, D = 0.5, E = 0.2, A = 0.2`,
`p = 2`, we have `C_H = 0.28 < 0.3 = C` and `E₂ = (0.2, 34 / 150)`. -/
theorem remark2_interior_stable :
    hopfThreshold 1 (5 / 10) (2 / 10) (2 / 10) 2 = 28 / 100 ∧
    hopfThreshold 1 (5 / 10) (2 / 10) (2 / 10) 2 < 3 / 10 ∧
    interiorEq 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2 = (2 / 10, 34 / 150) := by
  have hbase : (2 / 10 : ℝ) / (5 / 10) - 2 / 10 = 1 / 5 := by norm_num
  have hpow : ((1 / 5 : ℝ) ^ (2 : ℝ)) = 1 / 25 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hCH : hopfThreshold 1 (5 / 10) (2 / 10) (2 / 10) 2 = 28 / 100 := by
    rw [hopfThreshold_def, hbase, hpow]
    norm_num
  refine ⟨hCH, by linarith, ?_⟩
  ext
  · simp [interiorEq_fst, interiorPreyEq_def]
    norm_num
  · simp only [interiorEq_snd, interiorPredatorEq_def, interiorPreyEq_def, hbase, hpow]
    norm_num

/-- **Remark 2** (lines 291–296) and unconditional non-vacuity witness for **Theorem 8**:
for `R = 1, K = 1, M = 1.2, C = 0.3, D = 0.5, E = 0.2, A = 0.2, p = 2`, the interior equilibrium
`E₂ = (2 / 10, 34 / 150)` is nonlinearly locally asymptotically stable. -/
theorem remark2_nonlinear_lyapunov_stable :
    ∃ (δ c C₀ : ℝ), 0 < δ ∧ 0 < c ∧ 0 < C₀ ∧
      ∀ (T : ℝ) (X Y : ℝ → ℝ),
        IsClassicalSolution 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2 T X Y →
        ‖(X 0, Y 0) - interiorEq 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2‖ < δ →
        ∀ t ∈ Set.Ico 0 T,
          0 < X t ∧ 0 < Y t ∧
          ‖(X t, Y t) - interiorEq 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2‖ ≤
            C₀ * ‖(X 0, Y 0) - interiorEq 1 1 (12 / 10) (3 / 10) (5 / 10) (2 / 10) (2 / 10) 2‖ *
              Real.exp (-c * t) :=
  interiorEq_nonlinear_lyapunov_stable
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) remark2_interior_stable.2.1

/-! ### Conjecture Implications (`Conjectures 3–5`, lines 741–756) -/

/-- `Conjecture 4` (existence of a Bautin generalized Hopf bifurcation point) implies
`Conjecture 3` (existence of parameter regimes with at least two concurrent limit cycles). -/
theorem bautinBifurcation_implies_twoLimitCycles :
    BautinBifurcationConjecture → TwoLimitCyclesConjecture := by
  rintro ⟨R, K, M, E, A, p, D₀, C₀, hR, hK, hM, _, _, hE, hA, hp, _, _, _, hnear⟩
  obtain ⟨D, C, _, _, hD, hC, ω₁, ω₂, X₁, Y₁, X₂, Y₂, hlc₁, hlc₂, hdisj⟩ :=
    hnear 1 zero_lt_one
  exact ⟨R, K, M, D, E, A, p, C, hR, hK, hM, hC, hD, hE, hA, hp,
    ω₁, ω₂, X₁, Y₁, X₂, Y₂, hlc₁, hlc₂, hdisj⟩

/-- `Conjecture 5` (existence of a cyclical fold / limit point cycle bifurcation threshold)
implies `Conjecture 3` (existence of parameter regimes with at least two concurrent limit cycles).
-/
theorem cyclicalFold_implies_twoLimitCycles :
    CyclicalFoldBifurcationConjecture → TwoLimitCyclesConjecture := by
  rintro ⟨R, K, M, C, E, A, p, Dc, hR, hK, hM, hC, _, hE, hA, hp, hnear⟩
  obtain ⟨D₁, _, _, _, hD₁, _, ⟨ω₁, ω₂, X₁, Y₁, X₂, Y₂, hlc₁, hlc₂, hdisj⟩, _⟩ :=
    hnear 1 zero_lt_one
  exact ⟨R, K, M, D₁, E, A, p, C, hR, hK, hM, hC, hD₁, hE, hA, hp,
    ω₁, ω₂, X₁, Y₁, X₂, Y₂, hlc₁, hlc₂, hdisj⟩

end

end Papers.arxiv_2306_13666
