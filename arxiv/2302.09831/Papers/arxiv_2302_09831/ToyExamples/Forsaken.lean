module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Pethick, Puya Latafat, Panagiotis Patrinos, Olivier Fercoq, and Volkan Cevher, "Escaping
limit cycles: Global convergence for constrained nonconvex-nonconcave minimax problems",
arXiv:2302.09831, https://arxiv.org/abs/2302.09831. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Polynomial Minimax Toy Examples: GlobalForsaken and Forsaken

Formalization of the constrained nonconvex-nonconcave polynomial minimax examples `GlobalForsaken`
and `Forsaken` on `EuclideanSpace ℝ (Fin 2)` from `arXiv:2302.09831`.

## Main declarations

- **GlobalForsaken**: `globalForsakenPsi`, `globalForsakenPhi`, `globalForsakenOp`,
  `globalForsakenBox`, `globalForsakenL`, `globalForsakenOp_eq_grad`,
  `isNashEquilibrium_globalForsakenPhi_zero`, `lipschitzOnWith_globalForsakenOp`,
  `weakMVI_globalForsakenOp_in_box`.
- **GlobalForsaken polar dynamics and stability**: `globalForsakenRDot`, `globalForsakenThetaDot`,
  `globalForsakenOp_polar_radial`, `globalForsakenOp_polar_angular`,
  `globalForsakenThetaDot_ge`, `globalForsakenRDot_sqrt_three_halves`,
  `globalForsakenRDot_sqrt_three_halves_pos`, `globalForsakenRDot_two`,
  `globalForsakenRDot_two_neg`, `globalForsakenRDot_small_neg`,
  `globalForsakenRDot_ge_two_neg`, `globalForsakenOp_eq_zero_iff`,
  `globalForsaken_origin_exponentially_stable`.
- **Forsaken**: `forsakenPsi`, `forsakenPhi`, `forsakenOp`, `forsakenBox`, `forsakenL`,
  `forsakenOp_eq_grad`, `lipschitzOnWith_forsakenOp`, `existsUnique_forsakenOp_zero_in_box`,
  `forsaken_not_weakMVI_gt_neg_inv_two_mul_L`.

## Source correspondence

- `\label{ex:globalforsaken}` and `\label{eq:globalforsaken}`
  (`TeX/ICLRText/Sections/Experiments.tex`), `\label{app:GlobalForsaken}`
  (`TeX/ICLRText/Supp/SuppToyExamples.tex`): `globalForsakenPsi`, `globalForsakenPhi`,
  `globalForsakenOp`, `globalForsakenBox`, `globalForsakenL`, `globalForsakenOp_eq_grad`,
  `isNashEquilibrium_globalForsakenPhi_zero`, `lipschitzOnWith_globalForsakenOp`,
  `weakMVI_globalForsakenOp_in_box`.
- Polar reduction, uniqueness of the critical point, barrier bounds, and local exponential
  stability (`TeX/ICLRText/Supp/SuppToyExamples.tex`, lines 158–192): `globalForsakenRDot`,
  `globalForsakenThetaDot`, `globalForsakenOp_polar_radial`, `globalForsakenOp_polar_angular`,
  `globalForsakenThetaDot_ge`, `globalForsakenRDot_sqrt_three_halves_pos`,
  `globalForsakenRDot_two_neg`, `globalForsakenRDot_small_neg`,
  `globalForsakenOp_eq_zero_iff`, `globalForsaken_origin_exponentially_stable`.
- `\label{app:Forsaken}` and `\label{eq:forsaken}` (`TeX/ICLRText/Supp/SuppToyExamples.tex`):
  `forsakenPsi`, `forsakenPhi`, `forsakenOp`, `forsakenBox`, `forsakenL`,
  `lipschitzOnWith_forsakenOp`, `existsUnique_forsakenOp_zero_in_box`,
  `forsaken_not_weakMVI_gt_neg_inv_two_mul_L`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_09831

/-! ### Shared Algebraic and Jacobian Spectral-Norm Helpers -/

private lemma hasDerivAt_poly6 (c6 c5 c4 c3 c2 c1 c0 t : ℝ) :
    HasDerivAt (fun x ↦ c6 * x ^ 6 + c5 * x ^ 5 + c4 * x ^ 4 + c3 * x ^ 3 +
        c2 * x ^ 2 + c1 * x + c0)
      (6 * c6 * t ^ 5 + 5 * c5 * t ^ 4 + 4 * c4 * t ^ 3 + 3 * c3 * t ^ 2 +
        2 * c2 * t + c1) t := by
  have h := (((((((hasDerivAt_pow 6 t).const_mul c6).add
    ((hasDerivAt_pow 5 t).const_mul c5)).add ((hasDerivAt_pow 4 t).const_mul c4)).add
    ((hasDerivAt_pow 3 t).const_mul c3)).add ((hasDerivAt_pow 2 t).const_mul c2)).add
    ((hasDerivAt_id t).const_mul c1)).add_const c0
  refine h.congr_deriv ?_
  simp; ring

private lemma concave_quad_nonneg (d0 a0 d b c e : ℝ) (hd0 : d0 ≤ d) (hda : d ≤ a0)
    (hc : 0 ≤ c) (h0 : 0 ≤ -c * d0 ^ 2 + b * d0 + e) (h1 : 0 ≤ -c * a0 ^ 2 + b * a0 + e) :
    0 ≤ -c * d ^ 2 + b * d + e := by
  by_cases hda_eq : d0 = a0
  · subst hda_eq; have hd_eq : d = d0 := le_antisymm hda hd0; rwa [hd_eq]
  · have hdiff : 0 < a0 - d0 := sub_pos.mpr (lt_of_le_of_ne (hd0.trans hda) hda_eq)
    have hid : (a0 - d0) * (-c * d ^ 2 + b * d + e) =
        (a0 - d) * (-c * d0 ^ 2 + b * d0 + e) + (d - d0) * (-c * a0 ^ 2 + b * a0 + e) +
          c * (a0 - d0) * (d - d0) * (a0 - d) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hda) h0, mul_nonneg (sub_nonneg.mpr hd0) h1,
      mul_nonneg (mul_nonneg (mul_nonneg hc hdiff.le) (sub_nonneg.mpr hd0))
        (sub_nonneg.mpr hda)]

private lemma concave_rect_nonneg {d0 a0 a b : ℝ} (ha : d0 ≤ a ∧ a ≤ a0) (hb : d0 ≤ b ∧ b ≤ a0)
    (F : ℝ → ℝ → ℝ)
    (hF_x : ∀ y, y = d0 ∨ y = a0 → ∃ b1 c1 e1, 0 ≤ c1 ∧ ∀ x, F x y = -c1 * x ^ 2 + b1 * x + e1)
    (hF_y : ∃ b2 c2 e2, 0 ≤ c2 ∧ ∀ y, F a y = -c2 * y ^ 2 + b2 * y + e2)
    (h00 : 0 ≤ F d0 d0) (h01 : 0 ≤ F d0 a0) (h10 : 0 ≤ F a0 d0) (h11 : 0 ≤ F a0 a0) :
    0 ≤ F a b := by
  have hrow : ∀ y, y = d0 ∨ y = a0 → 0 ≤ F d0 y → 0 ≤ F a0 y → 0 ≤ F a y := by
    intro y hy hy0 hy1
    obtain ⟨b1, c1, e1, hc1, hpol⟩ := hF_x y hy
    rw [hpol a]
    exact concave_quad_nonneg d0 a0 a b1 c1 e1 ha.1 ha.2 hc1 (hpol d0 ▸ hy0) (hpol a0 ▸ hy1)
  obtain ⟨b2, c2, e2, hc2, hpol⟩ := hF_y
  rw [hpol b]
  exact concave_quad_nonneg d0 a0 b b2 c2 e2 hb.1 hb.2 hc2
    (hpol d0 ▸ hrow d0 (Or.inl rfl) h00 h10) (hpol a0 ▸ hrow a0 (Or.inr rfl) h01 h11)

private lemma quad_form_nonneg_of_det_nonneg (A B C u w : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdet : 0 ≤ A * C - B ^ 2) : 0 ≤ A * u ^ 2 + 2 * B * u * w + C * w ^ 2 := by
  rcases hA.lt_or_eq with hApos | rfl
  · have hid : A * (A * u ^ 2 + 2 * B * u * w + C * w ^ 2) =
        (A * u + B * w) ^ 2 + (A * C - B ^ 2) * w ^ 2 := by ring
    nlinarith [sq_nonneg (A * u + B * w), mul_nonneg hdet (sq_nonneg w)]
  · have hB0 : B = 0 := by nlinarith [sq_nonneg B]
    subst hB0; nlinarith [mul_nonneg hC (sq_nonneg w)]

private lemma sq_add_one_le_of_mem_Icc {d0 a0 x Λ : ℝ} (hd0 : d0 ≤ x) (ha0 : x ≤ a0)
    (hA0 : a0 ^ 2 + 1 ≤ Λ) (hD0 : d0 ^ 2 + 1 ≤ Λ) : x ^ 2 + 1 ≤ Λ := by
  rcases le_total x 0 with hx | hx
  · nlinarith [mul_nonneg (sub_nonneg.mpr hd0) (neg_nonneg.mpr hx),
      mul_nonneg (sub_nonneg.mpr hd0) (sub_nonneg.mpr (le_trans hd0 hx))]
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr ha0)]

private lemma saddle_jac_norm_sq_le_of_bounds (d0 a0 Λ a d : ℝ) (hd0 : d0 ≤ a) (ha0 : a ≤ a0)
    (hd1 : d0 ≤ d) (ha1 : d ≤ a0) (hA0 : a0 ^ 2 + 1 ≤ Λ) (hD0 : d0 ^ 2 + 1 ≤ Λ)
    (hQ0 : Λ ^ 2 - (a0 ^ 2 + d0 ^ 2 + 2) * Λ + (a0 * d0 + 1) ^ 2 = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    (a * v 0 + v 1) ^ 2 + (-v 0 + d * v 1) ^ 2 ≤ Λ * ‖v‖ ^ 2 := by
  have ha_bd := sq_add_one_le_of_mem_Icc hd0 ha0 hA0 hD0
  have hd_bd := sq_add_one_le_of_mem_Icc hd1 ha1 hA0 hD0
  let Q (x y : ℝ) : ℝ := Λ ^ 2 - (x ^ 2 + y ^ 2 + 2) * Λ + (x * y + 1) ^ 2
  have hQ_diag : ∀ x : ℝ, 0 ≤ Q x x := fun x ↦ by
    have hid : Q x x = (Λ - (x ^ 2 + 1)) ^ 2 := by simp [Q]; ring
    rw [hid]; exact sq_nonneg _
  have hQ_ad : 0 ≤ Q a d := by
    refine concave_rect_nonneg ⟨hd0, ha0⟩ ⟨hd1, ha1⟩ Q (fun y hy ↦ ?_) ?_
      (hQ_diag d0) ?_ (by simpa [Q] using hQ0.ge) (hQ_diag a0)
    · refine ⟨2 * y, Λ - y ^ 2, Λ ^ 2 - (y ^ 2 + 2) * Λ + 1, ?_, fun x ↦ by simp [Q]; ring⟩
      rcases hy with rfl | rfl <;> linarith
    · exact ⟨2 * a, Λ - a ^ 2, Λ ^ 2 - (a ^ 2 + 2) * Λ + 1, by linarith,
        fun y ↦ by simp [Q]; ring⟩
    · have hsym : Q d0 a0 = Q a0 d0 := by simp [Q]; ring
      rw [hsym]; simpa [Q] using hQ0.ge
  have hdet : 0 ≤ (Λ - (a ^ 2 + 1)) * (Λ - (d ^ 2 + 1)) - (-(a - d)) ^ 2 := by
    have hid : (Λ - (a ^ 2 + 1)) * (Λ - (d ^ 2 + 1)) - (-(a - d)) ^ 2 = Q a d := by simp [Q]; ring
    linarith
  have hqf := quad_form_nonneg_of_det_nonneg (Λ - (a ^ 2 + 1)) (-(a - d)) (Λ - (d ^ 2 + 1))
    (v 0) (v 1) (by linarith) (by linarith) hdet
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith

private lemma convex_box_of_abs_le (R : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ R ∧ |z 1| ≤ R} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : ∀ u v : ℝ, |u| ≤ R → |v| ≤ R → |a * u + b * v| ≤ R := fun u v hu hv ↦ by
    have ha1 := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 ha
    have ha2 := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 ha
    have hb1 := mul_le_mul_of_nonneg_left (abs_le.mp hv).1 hb
    have hb2 := mul_le_mul_of_nonneg_left (abs_le.mp hv).2 hb
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  exact ⟨h1 (x 0) (y 0) hx.1 hy.1, h1 (x 1) (y 1) hx.2 hy.2⟩

private lemma lipschitzOnWith_saddleOp {g g' : ℝ → ℝ} {c₀ d₀ a₀ L : ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : Convex ℝ s) (hL : 0 ≤ L)
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hbd : ∀ z ∈ s, d₀ ≤ g' (z 0) ∧ g' (z 0) ≤ a₀ ∧ d₀ ≤ g' (z 1) ∧ g' (z 1) ≤ a₀)
    (hA₀ : a₀ ^ 2 + 1 ≤ L ^ 2) (hD₀ : d₀ ^ 2 + 1 ≤ L ^ 2)
    (hQ₀ : (L ^ 2) ^ 2 - (a₀ ^ 2 + d₀ ^ 2 + 2) * L ^ 2 + (a₀ * d₀ + 1) ^ 2 = 0) :
    LipschitzOnWith L.toNNReal
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ !₂[g (z 0) + z 1 + c₀, -z 0 + g (z 1)]) s := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ !₂[g (z 0) + z 1 + c₀, -z 0 + g (z 1)]
  let DF (z : EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ !₂[g' (z 0) * v 0 + v 1, -v 0 + g' (z 1) * v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hDF : ∀ z, HasFDerivAt F (DF z) z := by
    intro z
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i; rw [hasFDerivWithinAt_univ]
    fin_cases i
    · have h0 := (((hg (z 0)).comp_hasFDerivAt z p0.hasFDerivAt).add p1.hasFDerivAt).add_const c₀
      refine h0.congr_fderiv ?_; ext v; simp [DF, p0, p1, add_comm]
    · have h1 := p0.hasFDerivAt.neg.add ((hg (z 1)).comp_hasFDerivAt z p1.hasFDerivAt)
      refine h1.congr_fderiv ?_; ext v; simp [DF, p0, p1]
  refine hs.lipschitzOnWith_of_nnNorm_fderiv_le (fun z _ ↦ (hDF z).differentiableAt) ?_
  intro z hz
  rw [(hDF z).fderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL]
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
  have hsq : ‖DF z v‖ ^ 2 ≤ (L * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow]
    simp only [DF, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    have hzc := hbd z hz
    exact saddle_jac_norm_sq_le_of_bounds d₀ a₀ (L ^ 2) (g' (z 0)) (g' (z 1))
      hzc.1 hzc.2.1 hzc.2.2.1 hzc.2.2.2 hA₀ hD₀ hQ₀ v
  have hle := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg hL (norm_nonneg v))] at hle

/-! ### Part 1: GlobalForsaken -/

section GlobalForsaken

/-- One-dimensional potential $\psi(z) = \frac{2}{21} z^6 - \frac{1}{3} z^4 + \frac{1}{3} z^2$
for the GlobalForsaken minimax example. -/
noncomputable def globalForsakenPsi (z : ℝ) : ℝ :=
  (2 / 21) * z ^ 6 - (1 / 3) * z ^ 4 + (1 / 3) * z ^ 2

/-- Definitional unfolding of `globalForsakenPsi`. -/
theorem globalForsakenPsi_def (z : ℝ) :
    globalForsakenPsi z = (2 / 21) * z ^ 6 - (1 / 3) * z ^ 4 + (1 / 3) * z ^ 2 := rfl

/-- Minimax objective $\phi(x, y) = x y + \psi(x) - \psi(y)$ for GlobalForsaken. -/
noncomputable def globalForsakenPhi (x y : ℝ) : ℝ :=
  x * y + globalForsakenPsi x - globalForsakenPsi y

/-- Definitional unfolding of `globalForsakenPhi`. -/
theorem globalForsakenPhi_def (x y : ℝ) :
    globalForsakenPhi x y = x * y + globalForsakenPsi x - globalForsakenPsi y := rfl

/-- Saddle gradient operator $F(x, y) = (\partial_x \phi(x, y), -\partial_y \phi(x, y))$ for
GlobalForsaken on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def globalForsakenOp (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[(4 / 7) * z 0 ^ 5 - (4 / 3) * z 0 ^ 3 + (2 / 3) * z 0 + z 1,
    -z 0 + (4 / 7) * z 1 ^ 5 - (4 / 3) * z 1 ^ 3 + (2 / 3) * z 1]

/-- Definitional unfolding of `globalForsakenOp`. -/
theorem globalForsakenOp_def (z : EuclideanSpace ℝ (Fin 2)) :
    globalForsakenOp z =
      !₂[(4 / 7) * z 0 ^ 5 - (4 / 3) * z 0 ^ 3 + (2 / 3) * z 0 + z 1,
        -z 0 + (4 / 7) * z 1 ^ 5 - (4 / 3) * z 1 ^ 3 + (2 / 3) * z 1] := rfl

/-- First coordinate of `globalForsakenOp`. -/
@[simp, grind =]
theorem globalForsakenOp_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    globalForsakenOp z 0 = (4 / 7) * z 0 ^ 5 - (4 / 3) * z 0 ^ 3 + (2 / 3) * z 0 + z 1 := rfl

/-- Second coordinate of `globalForsakenOp`. -/
@[simp, grind =]
theorem globalForsakenOp_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    globalForsakenOp z 1 = -z 0 + (4 / 7) * z 1 ^ 5 - (4 / 3) * z 1 ^ 3 + (2 / 3) * z 1 := rfl

/-- Value of `globalForsakenOp` at the origin. -/
@[simp]
theorem globalForsakenOp_zero : globalForsakenOp 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Box constraint $\{z \in \mathbb{R}^2 \mid \|z\|_\infty \le 4 / 3\}$ for GlobalForsaken. -/
def globalForsakenBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 0| ≤ 4 / 3 ∧ |z 1| ≤ 4 / 3}

/-- Membership characterization for `globalForsakenBox`. -/
@[simp]
theorem mem_globalForsakenBox_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ globalForsakenBox ↔ |z 0| ≤ 4 / 3 ∧ |z 1| ≤ 4 / 3 := Iff.rfl

/-- Exact Lipschitz constant of `globalForsakenOp` on `globalForsakenBox`. -/
noncomputable def globalForsakenL : ℝ :=
  Real.sqrt ((1 / 2) * (9409 * Real.sqrt 59721901 + 74125591)) / 2835

/-- Nonnegativity of `globalForsakenL`. -/
theorem globalForsakenL_nonneg : 0 ≤ globalForsakenL := by
  unfold globalForsakenL; positivity

/-- Positivity of `globalForsakenL`. -/
theorem globalForsakenL_pos : 0 < globalForsakenL := by
  unfold globalForsakenL; positivity

/-- The operator `globalForsakenOp` matches $(\partial_x \phi, -\partial_y \phi)$. -/
theorem globalForsakenOp_eq_grad (z : EuclideanSpace ℝ (Fin 2)) :
    globalForsakenOp z =
      !₂[deriv (fun t ↦ globalForsakenPhi t (z 1)) (z 0),
        -deriv (fun t ↦ globalForsakenPhi (z 0) t) (z 1)] := by
  have hx : HasDerivAt (fun t ↦ globalForsakenPhi t (z 1))
      ((4 / 7) * z 0 ^ 5 - (4 / 3) * z 0 ^ 3 + (2 / 3) * z 0 + z 1) (z 0) := by
    refine ((hasDerivAt_poly6 (2 / 21) 0 (-(1 / 3)) 0 (1 / 3) (z 1)
      (-globalForsakenPsi (z 1)) (z 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    simp [globalForsakenPhi_def, globalForsakenPsi_def]; ring
  have hy : HasDerivAt (fun t ↦ globalForsakenPhi (z 0) t)
      (z 0 - ((4 / 7) * z 1 ^ 5 - (4 / 3) * z 1 ^ 3 + (2 / 3) * z 1)) (z 1) := by
    refine ((hasDerivAt_poly6 (-(2 / 21)) 0 (1 / 3) 0 (-(1 / 3)) (z 0)
      (globalForsakenPsi (z 0)) (z 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    simp [globalForsakenPhi_def, globalForsakenPsi_def]; ring
  rw [hx.deriv, hy.deriv]
  ext i; fin_cases i
  · simp
  · simp; ring

/-- The origin $(0, 0)$ is a global Nash equilibrium of `globalForsakenPhi` on $\mathbb{R}^2$. -/
theorem isNashEquilibrium_globalForsakenPhi_zero (x y : ℝ) :
    globalForsakenPhi 0 y ≤ globalForsakenPhi 0 0 ∧
      globalForsakenPhi 0 0 ≤ globalForsakenPhi x 0 := by
  have hpsi : ∀ t : ℝ, 0 ≤ globalForsakenPsi t := fun t ↦ by
    have hid : globalForsakenPsi t = (t ^ 2 / 21) * (2 * (t ^ 2 - 7 / 4) ^ 2 + 7 / 8) := by
      simp [globalForsakenPsi_def]; ring
    rw [hid]; positivity
  have h00 : globalForsakenPhi 0 0 = 0 := by simp [globalForsakenPhi_def]
  have h0y : globalForsakenPhi 0 y = -globalForsakenPsi y := by
    simp [globalForsakenPhi_def, globalForsakenPsi_def]
  have hx0 : globalForsakenPhi x 0 = globalForsakenPsi x := by
    simp [globalForsakenPhi_def, globalForsakenPsi_def]
  rw [h00, h0y, hx0]
  exact ⟨neg_nonpos.mpr (hpsi y), hpsi x⟩

private lemma globalForsaken_g_hasDerivAt (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (4 / 7) * x ^ 5 - (4 / 3) * x ^ 3 + (2 / 3) * x)
      ((20 / 7) * t ^ 4 - 4 * t ^ 2 + 2 / 3) t :=
  ((hasDerivAt_poly6 0 (4 / 7) 0 (-(4 / 3)) 0 (2 / 3) 0 t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)

private lemma globalForsaken_gp_bounds {t : ℝ} (ht : |t| ≤ 4 / 3) :
    -(11 / 15 : ℝ) ≤ (20 / 7) * t ^ 4 - 4 * t ^ 2 + 2 / 3 ∧
      (20 / 7) * t ^ 4 - 4 * t ^ 2 + 2 / 3 ≤ 1466 / 567 := by
  have htsq : t ^ 2 ≤ 16 / 9 := by nlinarith [abs_le.mp ht]
  have hlo : (20 / 7) * t ^ 4 - 4 * t ^ 2 + 2 / 3 + 11 / 15 =
      (20 / 7) * (t ^ 2 - 7 / 10) ^ 2 := by ring
  have hhi : 1466 / 567 - ((20 / 7) * t ^ 4 - 4 * t ^ 2 + 2 / 3) =
      (20 / 7) * (16 / 9 - t ^ 2) * (t ^ 2 + 17 / 45) := by ring
  exact ⟨by nlinarith [sq_nonneg (t ^ 2 - 7 / 10)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr htsq) (by positivity : 0 ≤ t ^ 2 + 17 / 45)]⟩

/-- `globalForsakenOp` is `globalForsakenL`-Lipschitz on `globalForsakenBox`. -/
theorem lipschitzOnWith_globalForsakenOp :
    LipschitzOnWith globalForsakenL.toNNReal globalForsakenOp globalForsakenBox := by
  have hconv : Convex ℝ globalForsakenBox := convex_box_of_abs_le (4 / 3)
  have hLsq : globalForsakenL ^ 2 =
      ((1 / 2) * (9409 * Real.sqrt 59721901 + 74125591)) / 2835 ^ 2 := by
    rw [globalForsakenL, div_pow, Real.sq_sqrt (by positivity)]
  have hs_lt : (7727 : ℝ) < Real.sqrt 59721901 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hL_ge : (9 : ℝ) ≤ globalForsakenL ^ 2 := by rw [hLsq]; linarith
  have hQ0 : (globalForsakenL ^ 2) ^ 2 - ((1466 / 567 : ℝ) ^ 2 + (-(11 / 15)) ^ 2 + 2) *
      globalForsakenL ^ 2 + ((1466 / 567) * (-(11 / 15)) + 1) ^ 2 = 0 := by
    have hsq59 : Real.sqrt 59721901 ^ 2 = 59721901 := Real.sq_sqrt (by norm_num)
    rw [hLsq]; linear_combination (9409 ^ 2 / (4 * 2835 ^ 4)) * hsq59
  have hlip := lipschitzOnWith_saddleOp (c₀ := 0) (d₀ := -(11 / 15)) (a₀ := 1466 / 567)
    hconv globalForsakenL_nonneg globalForsaken_g_hasDerivAt
    (fun z hz ↦ ⟨(globalForsaken_gp_bounds hz.1).1, (globalForsaken_gp_bounds hz.1).2,
      (globalForsaken_gp_bounds hz.2).1, (globalForsaken_gp_bounds hz.2).2⟩)
    (by linarith) (by linarith) hQ0
  convert hlip using 1
  ext z i; fin_cases i
  · simp
  · simp; ring

/-- `globalForsakenOp` satisfies the Weak MVI on `globalForsakenBox` around `0` with parameter
$\rho = -1 / 8 > -1 / (2 L)$. -/
theorem weakMVI_globalForsakenOp_in_box :
    ∃ ρ > -1 / (2 * globalForsakenL),
      ∀ z ∈ globalForsakenBox, ρ * ‖globalForsakenOp z‖ ^ 2 ≤ ⟪globalForsakenOp z, z - 0⟫_ℝ := by
  refine ⟨-(1 / 8), ?_, ?_⟩
  · have hsqrt_lt : Real.sqrt 59721901 < 7730 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hL_lt : globalForsakenL < 4 := by
      rw [globalForsakenL, div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]; linarith
    have h2L : 0 < 2 * globalForsakenL := mul_pos zero_lt_two globalForsakenL_pos
    rw [gt_iff_lt, neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by norm_num) h2L]; linarith
  · intro z hz
    have hxsq : (z 0) ^ 2 ≤ 16 / 9 := by nlinarith [abs_le.mp hz.1]
    have hysq : (z 1) ^ 2 ≤ 16 / 9 := by nlinarith [abs_le.mp hz.2]
    let p (u : ℝ) : ℝ := (4 / 7) * u ^ 2 - (4 / 3) * u + 2 / 3
    have hp_bounds : ∀ u : ℝ, 0 ≤ u → u ≤ 16 / 9 → -(1 / 9 : ℝ) ≤ p u ∧ p u ≤ 2 / 3 := by
      intro u hu0 hu1
      have hlo : p u + 1 / 9 = (4 / 7) * (u - 7 / 6) ^ 2 := by simp [p]; ring
      have hhi : 2 / 3 - p u = (4 / 7) * u * (7 / 3 - u) := by simp [p]; ring
      exact ⟨by nlinarith [sq_nonneg (u - 7 / 6)],
        by nlinarith [mul_nonneg hu0 (by linarith : 0 ≤ 7 / 3 - u)]⟩
    have ha := hp_bounds ((z 0) ^ 2) (sq_nonneg _) hxsq
    have hb := hp_bounds ((z 1) ^ 2) (sq_nonneg _) hysq
    let a := p ((z 0) ^ 2)
    let b := p ((z 1) ^ 2)
    let H (u v : ℝ) : ℝ := (8 * u + 1) * (8 * v + 1) - (u - v) ^ 2
    have hcorner : 0 ≤ H a b := by
      refine concave_rect_nonneg ha hb H (fun v _ ↦ ⟨66 * v + 8, 1, 8 * v + 1 - v ^ 2,
        zero_le_one, fun u ↦ by simp [H]; ring⟩)
        ⟨66 * a + 8, 1, 8 * a + 1 - a ^ 2, zero_le_one, fun v ↦ by simp [H]; ring⟩ ?_ ?_ ?_ ?_
      all_goals simp only [H]; norm_num
    have hdet : 0 ≤ ((a ^ 2 + 8 * a + 1) / 8) * ((b ^ 2 + 8 * b + 1) / 8) -
        ((a - b) / 8) ^ 2 := by
      have ha8 : 0 ≤ 8 * a + 1 := by linarith [ha.1]
      have hb8 : 0 ≤ 8 * b + 1 := by linarith [hb.1]
      change 0 ≤ (8 * a + 1) * (8 * b + 1) - (a - b) ^ 2 at hcorner
      nlinarith [mul_nonneg (sq_nonneg a) hb8, mul_nonneg (sq_nonneg b) ha8,
        mul_nonneg (sq_nonneg a) (sq_nonneg b)]
    have hqf := quad_form_nonneg_of_det_nonneg ((a ^ 2 + 8 * a + 1) / 8) ((a - b) / 8)
      ((b ^ 2 + 8 * b + 1) / 8) (z 0) (z 1)
      (by nlinarith [sq_nonneg a, ha.1]) (by nlinarith [sq_nonneg b, hb.1]) hdet
    have hid : ⟪globalForsakenOp z, z - 0⟫_ℝ - (-(1 / 8 : ℝ)) * ‖globalForsakenOp z‖ ^ 2 =
        ((a ^ 2 + 8 * a + 1) / 8) * (z 0) ^ 2 + 2 * ((a - b) / 8) * (z 0) * (z 1) +
          ((b ^ 2 + 8 * b + 1) / 8) * (z 1) ^ 2 := by
      rw [sub_zero, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [globalForsakenOp_apply_zero, globalForsakenOp_apply_one,
        RCLike.inner_apply, conj_trivial, a, b, p]
      ring
    linarith

end GlobalForsaken

/-! ### Part 2: GlobalForsaken Polar Identities, Uniqueness, and Stability -/

section GlobalForsakenPolar

/-- Radial vector field component $\dot{r}(r, \theta)$ of $\dot{z} = -F(z)$ in polar
coordinates for GlobalForsaken. -/
noncomputable def globalForsakenRDot (r θ : ℝ) : ℝ :=
  -(1 / 42) * r * (9 * r ^ 4 * Real.cos (4 * θ) - 14 * r ^ 2 * Real.cos (4 * θ) +
    15 * r ^ 4 - 42 * r ^ 2 + 28)

/-- Angular velocity component $\dot{\theta}(r, \theta)$ of $\dot{z} = -F(z)$ in polar
coordinates for GlobalForsaken. -/
noncomputable def globalForsakenThetaDot (r θ : ℝ) : ℝ :=
  1 + r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3)

private lemma cos_four_mul (θ : ℝ) :
    Real.cos (4 * θ) = 1 - 8 * Real.cos θ ^ 2 * Real.sin θ ^ 2 := by
  have h4 : 4 * θ = 2 * (2 * θ) := by ring
  rw [h4, Real.cos_two_mul, Real.cos_two_mul]
  linear_combination (8 * Real.cos θ ^ 2) * (Real.cos_sq_add_sin_sq θ)

private lemma sin_four_mul (θ : ℝ) :
    Real.sin (4 * θ) = 4 * Real.cos θ * Real.sin θ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
  have h4 : 4 * θ = 2 * (2 * θ) := by ring
  rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (4 * Real.cos θ * Real.sin θ) * (Real.cos_sq_add_sin_sq θ)

/-- Exact Cartesian-to-polar radial identity for $-F$ in GlobalForsaken. -/
theorem globalForsakenOp_polar_radial (r θ : ℝ) :
    (r * Real.cos θ) * (-globalForsakenOp !₂[r * Real.cos θ, r * Real.sin θ] 0) +
      (r * Real.sin θ) * (-globalForsakenOp !₂[r * Real.cos θ, r * Real.sin θ] 1) =
        r * globalForsakenRDot r θ := by
  simp only [globalForsakenOp_apply_zero, globalForsakenOp_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    globalForsakenRDot, cos_four_mul]
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
  have hs4 : Real.sin θ ^ 4 = (1 - Real.cos θ ^ 2) ^ 2 := by
    linear_combination (Real.sin θ ^ 2 + (1 - Real.cos θ ^ 2)) * hs2
  have hs6 : Real.sin θ ^ 6 = (1 - Real.cos θ ^ 2) ^ 3 := by
    linear_combination
      (Real.sin θ ^ 4 + Real.sin θ ^ 2 * (1 - Real.cos θ ^ 2) + (1 - Real.cos θ ^ 2) ^ 2) * hs2
  ring_nf; rw [hs6, hs4, hs2]; ring

/-- Exact Cartesian-to-polar angular identity for $-F$ in GlobalForsaken. -/
theorem globalForsakenOp_polar_angular (r θ : ℝ) :
    (r * Real.cos θ) * (-globalForsakenOp !₂[r * Real.cos θ, r * Real.sin θ] 1) -
      (r * Real.sin θ) * (-globalForsakenOp !₂[r * Real.cos θ, r * Real.sin θ] 0) =
        r ^ 2 * globalForsakenThetaDot r θ := by
  simp only [globalForsakenOp_apply_zero, globalForsakenOp_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    globalForsakenThetaDot, sin_four_mul]
  linear_combination (r ^ 2 + (4 / 7) * r ^ 6 * Real.cos θ * Real.sin θ *
    (Real.cos θ ^ 2 - Real.sin θ ^ 2)) * (Real.cos_sq_add_sin_sq θ)

/-- Uniform positive lower bound $\dot{\theta}(r, \theta) \ge 1 / 21$ for $r \in [0, 2]$. -/
theorem globalForsakenThetaDot_ge {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (θ : ℝ) :
    1 / 21 ≤ globalForsakenThetaDot r θ := by
  have hu4 : r ^ 2 ≤ 4 := by nlinarith
  have hhi : r ^ 2 * (r ^ 2 / 7 - 1 / 3) ≤ 20 / 21 := by
    have hid : 20 / 21 - r ^ 2 * (r ^ 2 / 7 - 1 / 3) =
        (1 / 21) * (4 - r ^ 2) * (3 * r ^ 2 + 5) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hu4) (by linarith [sq_nonneg r] : 0 ≤ 3 * r ^ 2 + 5)]
  have hlo : -(20 / 21 : ℝ) ≤ r ^ 2 * (r ^ 2 / 7 - 1 / 3) := by
    have hid : r ^ 2 * (r ^ 2 / 7 - 1 / 3) + 20 / 21 =
        (1 / 7) * (r ^ 2 - 7 / 6) ^ 2 + 191 / 252 := by ring
    nlinarith [sq_nonneg (r ^ 2 - 7 / 6)]
  have habs : |r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3)| ≤ 20 / 21 := by
    calc |r ^ 2 * Real.sin (4 * θ) * (r ^ 2 / 7 - 1 / 3)|
        = |Real.sin (4 * θ)| * |r ^ 2 * (r ^ 2 / 7 - 1 / 3)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ 1 * (20 / 21) :=
          mul_le_mul (Real.abs_sin_le_one _) (abs_le.mpr ⟨hlo, hhi⟩) (abs_nonneg _) zero_le_one
      _ = 20 / 21 := one_mul _
  rw [globalForsakenThetaDot]
  linarith [(abs_le.mp habs).1]

/-- Exact formula for $\dot{r}(\sqrt{3 / 2}, \theta)$. -/
theorem globalForsakenRDot_sqrt_three_halves (θ : ℝ) :
    globalForsakenRDot (Real.sqrt (3 / 2)) θ =
      (3 * Real.cos (4 * θ) + 5) / (56 * Real.sqrt 6) := by
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hmul : Real.sqrt (3 / 2) * Real.sqrt 6 = 3 := by
    have h9 : (3 / 2 : ℝ) * 6 = 3 ^ 2 := by norm_num
    rw [← Real.sqrt_mul (by norm_num), h9, Real.sqrt_sq (by norm_num)]
  have hred : globalForsakenRDot (Real.sqrt (3 / 2)) θ =
      Real.sqrt (3 / 2) * (3 * Real.cos (4 * θ) + 5) / 168 := by
    rw [globalForsakenRDot]
    have h4 : Real.sqrt (3 / 2) ^ 4 = (Real.sqrt (3 / 2) ^ 2) ^ 2 := by ring
    rw [h4, hsq]; ring
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hred]
  calc Real.sqrt (3 / 2) * (3 * Real.cos (4 * θ) + 5) / 168
      = (Real.sqrt (3 / 2) * Real.sqrt 6) * (3 * Real.cos (4 * θ) + 5) / (168 * Real.sqrt 6) := by
        field_simp [hs6]
    _ = (3 * Real.cos (4 * θ) + 5) / (56 * Real.sqrt 6) := by rw [hmul]; ring

/-- Strict positivity $\dot{r}(\sqrt{3 / 2}, \theta) > 0$ on the inner barrier circle. -/
theorem globalForsakenRDot_sqrt_three_halves_pos (θ : ℝ) :
    0 < globalForsakenRDot (Real.sqrt (3 / 2)) θ := by
  rw [globalForsakenRDot_sqrt_three_halves]
  have hnum : 0 < 3 * Real.cos (4 * θ) + 5 := by linarith [Real.neg_one_le_cos (4 * θ)]
  positivity

/-- Exact formula for $\dot{r}(2, \theta)$. -/
theorem globalForsakenRDot_two (θ : ℝ) :
    globalForsakenRDot 2 θ = -(4 / 21) * (22 * Real.cos (4 * θ) + 25) := by
  rw [globalForsakenRDot]; ring

/-- Strict negativity $\dot{r}(2, \theta) < 0$ on the outer barrier circle. -/
theorem globalForsakenRDot_two_neg (θ : ℝ) :
    globalForsakenRDot 2 θ < 0 := by
  rw [globalForsakenRDot_two]
  linarith [Real.neg_one_le_cos (4 * θ)]

private lemma globalForsakenRDot_neg_of_sq_mem {r : ℝ} (hr : 0 < r)
    (hu : (0 ≤ r ^ 2 ∧ r ^ 2 ≤ 1 / 2) ∨ 4 ≤ r ^ 2) (θ : ℝ) :
    globalForsakenRDot r θ < 0 := by
  let u := r ^ 2
  let c := Real.cos (4 * θ)
  have hc1 : -1 ≤ c := Real.neg_one_le_cos _
  have hc2 : c ≤ 1 := Real.cos_le_one _
  have hid : (9 * c + 15) * u ^ 2 - (14 * c + 42) * u + 28 =
      ((1 + c) / 2) * (24 * u ^ 2 - 56 * u + 28) +
        ((1 - c) / 2) * (6 * u ^ 2 - 28 * u + 28) := by ring
  have hpos : 0 < (9 * c + 15) * u ^ 2 - (14 * c + 42) * u + 28 := by
    rw [hid]
    have h1 : 0 ≤ (1 + c) / 2 := by linarith
    have h2 : 0 ≤ (1 - c) / 2 := by linarith
    rcases hu with ⟨_, hu12⟩ | hu4
    · have hp1 : 6 ≤ 24 * u ^ 2 - 56 * u + 28 := by
        have hfac : 24 * u ^ 2 - 56 * u + 28 - 6 = 2 * (1 - 2 * u) * (11 - 6 * u) := by ring
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - 2 * u) (by linarith : 0 ≤ 11 - 6 * u)]
      have hp2 : 6 ≤ 6 * u ^ 2 - 28 * u + 28 := by
        have hfac : 6 * u ^ 2 - 28 * u + 28 - 6 = 2 * (1 - u) * (11 - 3 * u) := by ring
        nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - u) (by linarith : 0 ≤ 11 - 3 * u)]
      nlinarith [mul_nonneg h1 (sub_nonneg.mpr hp1), mul_nonneg h2 (sub_nonneg.mpr hp2)]
    · have hp1 : 12 ≤ 24 * u ^ 2 - 56 * u + 28 := by
        have hfac : 24 * u ^ 2 - 56 * u + 28 - 12 = 4 * (u - 4) * (6 * u + 10) + 176 := by ring
        nlinarith [mul_nonneg (by linarith : 0 ≤ u - 4) (by linarith : 0 ≤ 6 * u + 10)]
      have hp2 : 12 ≤ 6 * u ^ 2 - 28 * u + 28 := by
        have hfac : 6 * u ^ 2 - 28 * u + 28 - 12 = 2 * (u - 4) * (3 * u - 2) := by ring
        nlinarith [mul_nonneg (by linarith : 0 ≤ u - 4) (by linarith : 0 ≤ 3 * u - 2)]
      nlinarith [mul_nonneg h1 (sub_nonneg.mpr hp1), mul_nonneg h2 (sub_nonneg.mpr hp2)]
  have hfac : globalForsakenRDot r θ = -(1 / 42) * r *
      ((9 * c + 15) * u ^ 2 - (14 * c + 42) * u + 28) := by rw [globalForsakenRDot]; ring
  rw [hfac]; nlinarith

private lemma sq_le_half_of_le_inv_sqrt_two {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ 1 / Real.sqrt 2) : x ^ 2 ≤ 1 / 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hmul : x * Real.sqrt 2 ≤ 1 := by rwa [← le_div_iff₀ hs2]
  have hsq : (x * Real.sqrt 2) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx0 hs2.le]
  rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq; linarith

/-- Strict negativity $\dot{r}(r, \theta) < 0$ for $0 < r \le 1 / \sqrt{2}$. -/
theorem globalForsakenRDot_small_neg {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / Real.sqrt 2) (θ : ℝ) :
    globalForsakenRDot r θ < 0 :=
  globalForsakenRDot_neg_of_sq_mem hr0
    (Or.inl ⟨sq_nonneg r, sq_le_half_of_le_inv_sqrt_two hr0.le hr1⟩) θ

/-- Strict negativity $\dot{r}(r, \theta) < 0$ for $r \ge 2$. -/
theorem globalForsakenRDot_ge_two_neg {r : ℝ} (hr2 : 2 ≤ r) (θ : ℝ) :
    globalForsakenRDot r θ < 0 :=
  globalForsakenRDot_neg_of_sq_mem (by linarith) (Or.inr (by nlinarith)) θ

/-- The origin $(0, 0)$ is the unique stationary point of `globalForsakenOp` on $\mathbb{R}^2$. -/
theorem globalForsakenOp_eq_zero_iff (z : EuclideanSpace ℝ (Fin 2)) :
    globalForsakenOp z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  have hz0 : globalForsakenOp z 0 = 0 := by rw [hz]; rfl
  have hz1 : globalForsakenOp z 1 = 0 := by rw [hz]; rfl
  let p (u : ℝ) : ℝ := (4 / 7) * u ^ 2 - (4 / 3) * u + 2 / 3
  have hy_eq : z 1 = -(z 0 * p ((z 0) ^ 2)) := by
    simp only [globalForsakenOp_apply_zero] at hz0; simp only [p]; linarith
  have hx_eq : z 0 = z 1 * p ((z 1) ^ 2) := by
    simp only [globalForsakenOp_apply_one] at hz1; simp only [p]; linarith
  have hp_lo : ∀ u : ℝ, -(1 / 9 : ℝ) ≤ p u := fun u ↦ by
    have hid : p u + 1 / 9 = (4 / 7) * (u - 7 / 6) ^ 2 := by simp [p]; ring
    nlinarith [sq_nonneg (u - 7 / 6)]
  have hp_le : ∀ u : ℝ, 0 ≤ u → u ≤ 7 / 3 → |p u| ≤ 2 / 3 := fun u hu0 hu1 ↦ by
    have hhi : 2 / 3 - p u = (4 / 7) * u * (7 / 3 - u) := by simp [p]; ring
    exact abs_le.mpr ⟨by linarith [hp_lo u], by nlinarith [mul_nonneg hu0 (by linarith)]⟩
  have hp_ge : ∀ u : ℝ, 7 / 3 ≤ u → 2 / 3 ≤ p u := fun u hu ↦ by
    have hhi : p u - 2 / 3 = (4 / 7) * u * (u - 7 / 3) := by simp [p]; ring
    nlinarith [mul_nonneg (by linarith : 0 ≤ u) (by linarith : 0 ≤ u - 7 / 3)]
  have hzero : z 0 = 0 ∧ z 1 = 0 := by
    by_cases hx : (z 0) ^ 2 ≤ 7 / 3 <;> by_cases hy : (z 1) ^ 2 ≤ 7 / 3
    · have hpx := hp_le _ (sq_nonneg _) hx; have hpy := hp_le _ (sq_nonneg _) hy
      have h1 : |z 1| ≤ (2 / 3) * |z 0| := by rw [hy_eq, abs_neg, abs_mul, mul_comm]; gcongr
      have h2 : |z 0| ≤ (2 / 3) * |z 1| := by rw [hx_eq, abs_mul, mul_comm]; gcongr
      have hx0 : z 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (z 0), abs_nonneg (z 1)])
      exact ⟨hx0, by rw [hy_eq, hx0, zero_mul, neg_zero]⟩
    · have hpx := hp_le _ (sq_nonneg _) hx
      have h1 : |z 1| ≤ (2 / 3) * |z 0| := by rw [hy_eq, abs_neg, abs_mul, mul_comm]; gcongr
      exfalso; nlinarith [abs_nonneg (z 1), abs_nonneg (z 0), sq_abs (z 1), sq_abs (z 0)]
    · have hpy := hp_le _ (sq_nonneg _) hy
      have h1 : |z 0| ≤ (2 / 3) * |z 1| := by rw [hx_eq, abs_mul, mul_comm]; gcongr
      exfalso; nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), sq_abs (z 0), sq_abs (z 1)]
    · have hpx := hp_ge _ (le_of_not_ge hx); have hpy := hp_ge _ (le_of_not_ge hy)
      have hid : z 0 * (1 + p ((z 0) ^ 2) * p ((z 1) ^ 2)) = 0 := by
        linear_combination hx_eq + p ((z 1) ^ 2) * hy_eq
      rcases mul_eq_zero.mp hid with hx0 | h0
      · exfalso; rw [hx0] at hx; norm_num at hx
      · exfalso; nlinarith
  ext i; fin_cases i <;> simp [hzero.1, hzero.2]

/-- Exponential stability of `(0, 0)` for trajectories $\dot{z} = -F(z)$ of GlobalForsaken
starting in the ball $\|z(0)\| \le 1 / \sqrt{2}$. -/
theorem globalForsaken_origin_exponentially_stable {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ t ≥ 0, HasDerivAt z (-globalForsakenOp (z t)) t)
    (hz0 : ‖z 0‖ ≤ 1 / Real.sqrt 2) {t : ℝ} (ht : 0 ≤ t) :
    ‖z t‖ ^ 2 ≤ ‖z 0‖ ^ 2 * Real.exp (-(2 / 7) * t) := by
  have hz0_sq := sq_le_half_of_le_inv_sqrt_two (norm_nonneg _) hz0
  have hinner_bound : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 ≤ 1 / 2 →
      2 * ⟪v, -globalForsakenOp v⟫_ℝ + (2 / 7) * ‖v‖ ^ 2 ≤ 0 := by
    intro v hv
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hv ⊢
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.neg_apply, globalForsakenOp_apply_zero, globalForsakenOp_apply_one,
      RCLike.inner_apply, conj_trivial]
    have hsplit : 2 * (-((4 / 7) * v 0 ^ 5 - (4 / 3) * v 0 ^ 3 + (2 / 3) * v 0 + v 1) * v 0 +
        -(-v 0 + (4 / 7) * v 1 ^ 5 - (4 / 3) * v 1 ^ 3 + (2 / 3) * v 1) * v 1) +
        (2 / 7) * (v 0 ^ 2 + v 1 ^ 2) =
        -(2 / 21) * v 0 ^ 2 * (1 - 2 * v 0 ^ 2) * (11 - 6 * v 0 ^ 2) -
          (2 / 21) * v 1 ^ 2 * (1 - 2 * v 1 ^ 2) * (11 - 6 * v 1 ^ 2) := by ring
    rw [hsplit]
    have hv0 : v 0 ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (v 1)]
    have hv1 : v 1 ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (v 0)]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (v 0)) (by linarith : 0 ≤ 1 - 2 * v 0 ^ 2))
      (by linarith : 0 ≤ 11 - 6 * v 0 ^ 2),
      mul_nonneg (mul_nonneg (sq_nonneg (v 1)) (by linarith : 0 ≤ 1 - 2 * v 1 ^ 2))
      (by linarith : 0 ≤ 11 - 6 * v 1 ^ 2)]
  have hcont_norm : ContinuousOn (fun s ↦ ‖z s‖ ^ 2) (Icc 0 t) :=
    fun s hs ↦ ((hz s hs.1).norm_sq).continuousAt.continuousWithinAt
  have hderiv_norm : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun u ↦ ‖z u‖ ^ 2) (2 * ⟪z s, -globalForsakenOp (z s)⟫_ℝ) (Ici s) s :=
    fun s hs ↦ ((hz s hs.1).norm_sq).hasDerivWithinAt
  have hball : ∀ s ∈ Icc 0 t, ‖z s‖ ^ 2 ≤ 1 / 2 :=
    image_le_of_deriv_right_lt_deriv_boundary hcont_norm hderiv_norm hz0_sq
      (fun s ↦ hasDerivAt_const s (1 / 2 : ℝ)) fun s _ hseq ↦ by
      linarith [hinner_bound (z s) hseq.le]
  let w (s : ℝ) : ℝ := ‖z s‖ ^ 2 * Real.exp ((2 / 7) * s)
  have hw_cont : ContinuousOn w (Icc 0 t) :=
    hcont_norm.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hw_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt w
      ((2 * ⟪z s, -globalForsakenOp (z s)⟫_ℝ + (2 / 7) * ‖z s‖ ^ 2) *
        Real.exp ((2 / 7) * s)) (Ici s) s := fun s hs ↦ by
    refine (((hz s hs.1).norm_sq).mul (((hasDerivAt_id s).const_mul (2 / 7)).exp)).congr_deriv
      (by simp only [id]; ring) |>.hasDerivWithinAt
  have hw_le : w t ≤ ‖z 0‖ ^ 2 :=
    image_le_of_deriv_right_le_deriv_boundary hw_cont hw_deriv (by simp [w])
      (fun _ _ ↦ continuousWithinAt_const)
      (fun s _ ↦ hasDerivWithinAt_const s (Ici s) (‖z 0‖ ^ 2))
      (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
        (hinner_bound (z s) (hball s (Ico_subset_Icc_self hs))) (Real.exp_pos _).le)
      (right_mem_Icc.mpr ht)
  calc ‖z t‖ ^ 2 = w t * Real.exp (-(2 / 7) * t) := by
        simp only [w, mul_assoc, ← Real.exp_add]
        have hsum : (2 / 7) * t + -(2 / 7) * t = 0 := by ring
        rw [hsum, Real.exp_zero, mul_one]
    _ ≤ ‖z 0‖ ^ 2 * Real.exp (-(2 / 7) * t) :=
        mul_le_mul_of_nonneg_right hw_le (Real.exp_pos _).le

end GlobalForsakenPolar

/-! ### Part 3: Forsaken -/

section Forsaken

/-- One-dimensional potential $\psi(z) = \frac{1}{4} z^2 - \frac{1}{2} z^4 + \frac{1}{6} z^6$
for the Forsaken minimax example. -/
noncomputable def forsakenPsi (z : ℝ) : ℝ :=
  (1 / 4) * z ^ 2 - (1 / 2) * z ^ 4 + (1 / 6) * z ^ 6

/-- Definitional unfolding of `forsakenPsi`. -/
theorem forsakenPsi_def (z : ℝ) :
    forsakenPsi z = (1 / 4) * z ^ 2 - (1 / 2) * z ^ 4 + (1 / 6) * z ^ 6 := rfl

/-- Minimax objective $\phi(x, y) = x (y - 9 / 20) + \psi(x) - \psi(y)$ for Forsaken. -/
noncomputable def forsakenPhi (x y : ℝ) : ℝ :=
  x * (y - 9 / 20) + forsakenPsi x - forsakenPsi y

/-- Definitional unfolding of `forsakenPhi`. -/
theorem forsakenPhi_def (x y : ℝ) :
    forsakenPhi x y = x * (y - 9 / 20) + forsakenPsi x - forsakenPsi y := rfl

/-- Saddle gradient operator $F(x, y) = (\partial_x \phi(x, y), -\partial_y \phi(x, y))$ for
Forsaken on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def forsakenOp (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z 0 ^ 5 - 2 * z 0 ^ 3 + (1 / 2) * z 0 + z 1 - 9 / 20,
    -z 0 + z 1 ^ 5 - 2 * z 1 ^ 3 + (1 / 2) * z 1]

/-- Definitional unfolding of `forsakenOp`. -/
theorem forsakenOp_def (z : EuclideanSpace ℝ (Fin 2)) :
    forsakenOp z =
      !₂[z 0 ^ 5 - 2 * z 0 ^ 3 + (1 / 2) * z 0 + z 1 - 9 / 20,
        -z 0 + z 1 ^ 5 - 2 * z 1 ^ 3 + (1 / 2) * z 1] := rfl

/-- First coordinate of `forsakenOp`. -/
@[simp, grind =]
theorem forsakenOp_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    forsakenOp z 0 = z 0 ^ 5 - 2 * z 0 ^ 3 + (1 / 2) * z 0 + z 1 - 9 / 20 := rfl

/-- Second coordinate of `forsakenOp`. -/
@[simp, grind =]
theorem forsakenOp_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    forsakenOp z 1 = -z 0 + z 1 ^ 5 - 2 * z 1 ^ 3 + (1 / 2) * z 1 := rfl

/-- Box constraint $\{z \in \mathbb{R}^2 \mid \|z\|_\infty \le 3 / 2\}$ for Forsaken. -/
def forsakenBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | |z 0| ≤ 3 / 2 ∧ |z 1| ≤ 3 / 2}

/-- Membership characterization for `forsakenBox`. -/
@[simp]
theorem mem_forsakenBox_iff (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ forsakenBox ↔ |z 0| ≤ 3 / 2 ∧ |z 1| ≤ 3 / 2 := Iff.rfl

/-- Exact Lipschitz constant of `forsakenOp` on `forsakenBox`. -/
noncomputable def forsakenL : ℝ :=
  (1 / 80) * Real.sqrt ((1 / 2) * (1089 * Real.sqrt 801761 + 993841))

/-- Nonnegativity of `forsakenL`. -/
theorem forsakenL_nonneg : 0 ≤ forsakenL := by
  unfold forsakenL; positivity

/-- Positivity of `forsakenL`. -/
theorem forsakenL_pos : 0 < forsakenL := by
  unfold forsakenL; positivity

/-- The operator `forsakenOp` matches $(\partial_x \phi, -\partial_y \phi)$. -/
theorem forsakenOp_eq_grad (z : EuclideanSpace ℝ (Fin 2)) :
    forsakenOp z =
      !₂[deriv (fun t ↦ forsakenPhi t (z 1)) (z 0),
        -deriv (fun t ↦ forsakenPhi (z 0) t) (z 1)] := by
  have hx : HasDerivAt (fun t ↦ forsakenPhi t (z 1))
      (z 0 ^ 5 - 2 * z 0 ^ 3 + (1 / 2) * z 0 + z 1 - 9 / 20) (z 0) := by
    refine ((hasDerivAt_poly6 (1 / 6) 0 (-(1 / 2)) 0 (1 / 4) (z 1 - 9 / 20)
      (-forsakenPsi (z 1)) (z 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    simp [forsakenPhi_def, forsakenPsi_def]; ring
  have hy : HasDerivAt (fun t ↦ forsakenPhi (z 0) t)
      (z 0 - (z 1 ^ 5 - 2 * z 1 ^ 3 + (1 / 2) * z 1)) (z 1) := by
    refine ((hasDerivAt_poly6 (-(1 / 6)) 0 (1 / 2) 0 (-(1 / 4)) (z 0)
      (z 0 * (-(9 / 20)) + forsakenPsi (z 0)) (z 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv (by ring)
    simp [forsakenPhi_def, forsakenPsi_def]; ring
  rw [hx.deriv, hy.deriv]
  ext i; fin_cases i
  · simp
  · simp; ring

private noncomputable def forsakenG (t : ℝ) : ℝ := t ^ 5 - 2 * t ^ 3 + (1 / 2) * t

private lemma forsakenG_hasDerivAt (t : ℝ) :
    HasDerivAt forsakenG (5 * t ^ 4 - 6 * t ^ 2 + 1 / 2) t :=
  ((hasDerivAt_poly6 0 1 0 (-2) 0 (1 / 2) 0 t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [forsakenG]; ring)).congr_deriv (by ring)

private lemma forsakenGp_bounds {t : ℝ} (ht : |t| ≤ 3 / 2) :
    -(13 / 10 : ℝ) ≤ 5 * t ^ 4 - 6 * t ^ 2 + 1 / 2 ∧
      5 * t ^ 4 - 6 * t ^ 2 + 1 / 2 ≤ 197 / 16 := by
  have htsq : t ^ 2 ≤ 9 / 4 := by nlinarith [abs_le.mp ht]
  have hlo : 5 * t ^ 4 - 6 * t ^ 2 + 1 / 2 + 13 / 10 = 5 * (t ^ 2 - 3 / 5) ^ 2 := by ring
  have hhi : 197 / 16 - (5 * t ^ 4 - 6 * t ^ 2 + 1 / 2) =
      5 * (9 / 4 - t ^ 2) * (t ^ 2 + 21 / 20) := by ring
  exact ⟨by nlinarith [sq_nonneg (t ^ 2 - 3 / 5)],
    by nlinarith [mul_nonneg (sub_nonneg.mpr htsq) (by positivity : 0 ≤ t ^ 2 + 21 / 20)]⟩

/-- `forsakenOp` is `forsakenL`-Lipschitz on `forsakenBox`. -/
theorem lipschitzOnWith_forsakenOp :
    LipschitzOnWith forsakenL.toNNReal forsakenOp forsakenBox := by
  have hconv : Convex ℝ forsakenBox := convex_box_of_abs_le (3 / 2)
  have hLsq : forsakenL ^ 2 = ((1 / 2) * (1089 * Real.sqrt 801761 + 993841)) / 6400 := by
    rw [forsakenL, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hs_gt : (895 : ℝ) < Real.sqrt 801761 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hL_ge : (153 : ℝ) ≤ forsakenL ^ 2 := by rw [hLsq]; linarith
  have hQ0 : (forsakenL ^ 2) ^ 2 - ((197 / 16 : ℝ) ^ 2 + (-(13 / 10)) ^ 2 + 2) *
      forsakenL ^ 2 + ((197 / 16) * (-(13 / 10)) + 1) ^ 2 = 0 := by
    have hsq80 : Real.sqrt 801761 ^ 2 = 801761 := Real.sq_sqrt (by norm_num)
    rw [hLsq]; linear_combination (1089 ^ 2 / (4 * 6400 ^ 2)) * hsq80
  have hlip := lipschitzOnWith_saddleOp (c₀ := -(9 / 20)) (d₀ := -(13 / 10)) (a₀ := 197 / 16)
    hconv forsakenL_nonneg forsakenG_hasDerivAt
    (fun z hz ↦ ⟨(forsakenGp_bounds hz.1).1, (forsakenGp_bounds hz.1).2,
      (forsakenGp_bounds hz.2).1, (forsakenGp_bounds hz.2).2⟩)
    (by linarith) (by linarith) hQ0
  convert hlip using 1
  ext z i; fin_cases i
  · simp [forsakenG]; ring
  · simp [forsakenG]; ring

private lemma forsakenG_eq_mul (t : ℝ) :
    forsakenG t = t * ((t ^ 2 - 1) ^ 2 - 1 / 2) := by simp [forsakenG]; ring

private lemma forsakenG_abs_le_of_abs_le {t R : ℝ} (hR0 : 0 ≤ R) (ht : |t| ≤ R) (hR2 : R ^ 2 ≤ 2) :
    |forsakenG t| ≤ R / 2 := by
  have htsq : t ^ 2 ≤ 2 := by nlinarith [abs_le.mp ht]
  have hq : |(t ^ 2 - 1) ^ 2 - 1 / 2| ≤ 1 / 2 := by
    rw [abs_le]; exact ⟨by nlinarith [sq_nonneg (t ^ 2 - 1)],
      by nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 2 - t ^ 2)]⟩
  rw [forsakenG_eq_mul, abs_mul]
  calc |t| * |(t ^ 2 - 1) ^ 2 - 1 / 2| ≤ R * (1 / 2) := mul_le_mul ht hq (abs_nonneg _) hR0
    _ = R / 2 := by ring

private lemma forsakenOp_zero_bounds {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ forsakenBox) (h0 : forsakenOp z = 0) : |z 0| ≤ 2 / 5 ∧ |z 1| ≤ 1 := by
  have hz0 : forsakenOp z 0 = 0 := by rw [h0]; rfl
  have hz1 : forsakenOp z 1 = 0 := by rw [h0]; rfl
  have hy_eq : z 1 = 9 / 20 - forsakenG (z 0) := by
    simp only [forsakenOp_apply_zero] at hz0; simp only [forsakenG]; linarith
  have hx_eq : z 0 = forsakenG (z 1) := by
    simp only [forsakenOp_apply_one] at hz1; simp only [forsakenG]; linarith
  have hx_le43 : |z 0| ≤ 4 / 3 := by
    by_contra hgt; rw [not_le] at hgt
    have hxsq : 16 / 9 < (z 0) ^ 2 := by nlinarith [sq_abs (z 0)]
    have hq_pos : 0 < (z 0 ^ 2 - 1) ^ 2 - 1 / 2 := by nlinarith
    have hxsq_le : z 0 ^ 2 ≤ 9 / 4 := by nlinarith [abs_le.mp hz.1]
    rcases le_or_gt (z 0) 0 with hxneg | hxpos
    · have hxlt : z 0 < -(4 / 3) := by linarith [abs_of_nonpos hxneg]
      have hy_pos : 9 / 20 < z 1 := by
        have hgx_neg : forsakenG (z 0) < 0 := by rw [forsakenG_eq_mul]; nlinarith
        linarith
      by_cases hy43 : z 1 ≤ 4 / 3
      · have hgx : |forsakenG (z 1)| ≤ 2 / 3 := (forsakenG_abs_le_of_abs_le (by norm_num)
          (abs_le.mpr ⟨by linarith, hy43⟩) (by norm_num)).trans (by norm_num)
        rw [← hx_eq] at hgx; linarith
      · have hysq : 16 / 9 < (z 1) ^ 2 := by nlinarith
        have hq_y : 0 < (z 1 ^ 2 - 1) ^ 2 - 1 / 2 := by nlinarith
        have hgy_pos : 0 < forsakenG (z 1) := by rw [forsakenG_eq_mul]; nlinarith
        linarith
    · have hxle : z 0 ≤ 3 / 2 := (abs_le.mp hz.1).2
      have hgx_pos : 0 < forsakenG (z 0) := by rw [forsakenG_eq_mul]; nlinarith
      have hgx_le : forsakenG (z 0) ≤ 51 / 32 := by rw [forsakenG_eq_mul]; nlinarith
      have hgx : |forsakenG (z 1)| ≤ 2 / 3 := (forsakenG_abs_le_of_abs_le (by norm_num)
        (abs_le.mpr ⟨by linarith, by linarith⟩ : |z 1| ≤ 4 / 3) (by norm_num)).trans (by norm_num)
      rw [← hx_eq] at hgx; linarith
  have hstep : ∀ {R : ℝ}, 0 ≤ R → R ≤ 4 / 3 → |z 0| ≤ R →
      |z 0| ≤ 9 / 40 + R / 4 ∧ |z 1| ≤ 9 / 20 + R / 2 := by
    intro R hR0 hR43 hxR
    have hgx := forsakenG_abs_le_of_abs_le hR0 hxR (by nlinarith)
    have hyR : |z 1| ≤ 9 / 20 + R / 2 := abs_le.mpr
      ⟨by linarith [(abs_le.mp hgx).2], by linarith [(abs_le.mp hgx).1]⟩
    have hgy := forsakenG_abs_le_of_abs_le (by linarith) hyR (by nlinarith)
    exact ⟨by rw [hx_eq]; linarith, hyR⟩
  have hx_23 : |z 0| ≤ 2 / 3 := by
    have h1 := (hstep (by norm_num) le_rfl hx_le43).1; linarith
  have h2 := hstep (by norm_num) (by norm_num) hx_23
  exact ⟨by linarith [h2.1], by linarith [h2.2]⟩

private lemma forsakenG_lipschitz_Icc {R C : ℝ}
    (hbd : ∀ w ∈ Icc (-R) R, |5 * w ^ 4 - 6 * w ^ 2 + 1 / 2| ≤ C)
    {u v : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) : |forsakenG u - forsakenG v| ≤ C * |u - v| := by
  have hmv := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ ↦ (forsakenG_hasDerivAt w).hasDerivWithinAt)
    (fun w hw ↦ by simpa [Real.norm_eq_abs] using hbd w hw) (abs_le.mp hv) (abs_le.mp hu)
  simpa [Real.norm_eq_abs] using hmv

private lemma forsakenG_lipschitz_small {u v : ℝ} (hu : |u| ≤ 2 / 5) (hv : |v| ≤ 2 / 5) :
    |forsakenG u - forsakenG v| ≤ (1 / 2) * |u - v| := by
  refine forsakenG_lipschitz_Icc (R := 2 / 5) (C := 1 / 2) (fun w hw ↦ ?_) hu hv
  rw [abs_le]
  have hwsq : w ^ 2 ≤ 4 / 25 := by nlinarith [hw.1, hw.2]
  have h1 : 5 * w ^ 4 - 6 * w ^ 2 + 1 = (1 - w ^ 2) * (1 - 5 * w ^ 2) := by ring
  have h2 : 1 / 2 - (5 * w ^ 4 - 6 * w ^ 2 + 1 / 2) = w ^ 2 * (6 - 5 * w ^ 2) := by ring
  exact ⟨by nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - w ^ 2) (by linarith : 0 ≤ 1 - 5 * w ^ 2)],
    by nlinarith [mul_nonneg (sq_nonneg w) (by linarith : 0 ≤ 6 - 5 * w ^ 2)]⟩

private lemma forsakenG_lipschitz_unit {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |forsakenG u - forsakenG v| ≤ (3 / 2) * |u - v| := by
  refine forsakenG_lipschitz_Icc (R := 1) (C := 3 / 2) (fun w hw ↦ ?_) hu hv
  rw [abs_le]
  have hwsq : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
  have h1 : 5 * w ^ 4 - 6 * w ^ 2 + 2 = 5 * (w ^ 2 - 3 / 5) ^ 2 + 1 / 5 := by ring
  have h2 : 3 / 2 - (5 * w ^ 4 - 6 * w ^ 2 + 1 / 2) = 1 + w ^ 2 * (6 - 5 * w ^ 2) := by ring
  exact ⟨by nlinarith [sq_nonneg (w ^ 2 - 3 / 5)],
    by nlinarith [mul_nonneg (sq_nonneg w) (by linarith : 0 ≤ 6 - 5 * w ^ 2)]⟩

/-- `forsakenOp` has a unique zero $z^\star \in \mathrm{forsakenBox}$, and it satisfies
$z^\star_0 \in [7 / 100, 8 / 100]$ and $z^\star_1 \in [41 / 100, 42 / 100]$. -/
theorem existsUnique_forsakenOp_zero_in_box :
    (∃! zStar, zStar ∈ forsakenBox ∧ forsakenOp zStar = 0) ∧
      (∀ zStar ∈ forsakenBox, forsakenOp zStar = 0 →
        zStar 0 ∈ Set.Icc (7 / 100) (8 / 100) ∧ zStar 1 ∈ Set.Icc (41 / 100) (42 / 100)) := by
  let h (x : ℝ) : ℝ := forsakenG (9 / 20 - forsakenG x) - x
  have hcont : Continuous h := by unfold h forsakenG; fun_prop
  have h0_mem : (0 : ℝ) ∈ Icc (h (8 / 100)) (h (7 / 100)) :=
    ⟨by simp only [h, forsakenG]; norm_num, by simp only [h, forsakenG]; norm_num⟩
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := intermediate_value_Icc'
    (by norm_num : (7 / 100 : ℝ) ≤ 8 / 100) hcont.continuousOn h0_mem
  let yStar : ℝ := 9 / 20 - forsakenG xStar
  have hyStar_mem : yStar ∈ Set.Icc (41 / 100 : ℝ) (42 / 100) := by
    have hx0 : 0 ≤ xStar := (by norm_num : (0 : ℝ) ≤ 7 / 100).trans hxStar_mem.1
    have hx3 := pow_le_pow_left₀ hx0 hxStar_mem.2 3
    have hx3_lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 100) hxStar_mem.1 3
    have hx5 := pow_le_pow_left₀ hx0 hxStar_mem.2 5
    have hx5_lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 100) hxStar_mem.1 5
    have hgx_lo : 3 / 100 ≤ forsakenG xStar := by
      simp only [forsakenG]; linarith [hxStar_mem.1, hx3, hx5_lo]
    have hgx_hi : forsakenG xStar ≤ 4 / 100 := by
      simp only [forsakenG]; linarith [hxStar_mem.2, hx3_lo, hx5]
    exact ⟨by simp only [yStar]; linarith, by simp only [yStar]; linarith⟩
  let zStar : EuclideanSpace ℝ (Fin 2) := !₂[xStar, yStar]
  have hzStar_box : zStar ∈ forsakenBox := by
    simp only [mem_forsakenBox_iff, zStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨abs_le.mpr ⟨by linarith [hxStar_mem.1], by linarith [hxStar_mem.2]⟩,
      abs_le.mpr ⟨by linarith [hyStar_mem.1], by linarith [hyStar_mem.2]⟩⟩
  have hyStar_eq : forsakenG yStar = xStar := sub_eq_zero.mp hxStar_eq
  have hzStar_zero : forsakenOp zStar = 0 := by
    ext i; fin_cases i
    · change forsakenOp zStar 0 = 0
      simp only [forsakenOp_apply_zero, zStar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, yStar, forsakenG]; ring
    · change forsakenOp zStar 1 = 0
      simp only [forsakenOp_apply_one, zStar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h1 := hyStar_eq; simp only [forsakenG] at h1; linarith
  have huniq : ∀ z ∈ forsakenBox, forsakenOp z = 0 → z = zStar := by
    intro z hz h0
    have hzb := forsakenOp_zero_bounds hz h0
    have hzStar_b := forsakenOp_zero_bounds hzStar_box hzStar_zero
    have hyz : z 1 = 9 / 20 - forsakenG (z 0) := by
      have hz0 : forsakenOp z 0 = 0 := by rw [h0]; rfl
      simp only [forsakenOp_apply_zero] at hz0; simp only [forsakenG]; linarith
    have hxz : z 0 = forsakenG (z 1) := by
      have hz1 : forsakenOp z 1 = 0 := by rw [h0]; rfl
      simp only [forsakenOp_apply_one] at hz1; simp only [forsakenG]; linarith
    have hx_diff : |z 0 - xStar| ≤ (3 / 4) * |z 0 - xStar| := by
      calc |z 0 - xStar|
          = |forsakenG (z 1) - forsakenG yStar| := by rw [hxz, hyStar_eq]
        _ ≤ (3 / 2) * |z 1 - yStar| := forsakenG_lipschitz_unit hzb.2 hzStar_b.2
        _ = (3 / 2) * |forsakenG (z 0) - forsakenG xStar| := by
            have hd : z 1 - yStar = -(forsakenG (z 0) - forsakenG xStar) := by
              simp only [hyz, yStar]; ring
            rw [hd, abs_neg]
        _ ≤ (3 / 2) * ((1 / 2) * |z 0 - xStar|) := by
            gcongr; exact forsakenG_lipschitz_small hzb.1 hzStar_b.1
        _ = (3 / 4) * |z 0 - xStar| := by ring
    have hx_eq' : z 0 = xStar :=
      sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (z 0 - xStar)]))
    have hy_eq' : z 1 = yStar := by rw [hyz, hx_eq']
    ext i; fin_cases i <;> simp [zStar, hx_eq', hy_eq']
  refine ⟨⟨zStar, ⟨hzStar_box, hzStar_zero⟩, fun z hz ↦ huniq z hz.1 hz.2⟩, ?_⟩
  intro z hz h0; rw [huniq z hz h0]; exact ⟨hxStar_mem, hyStar_mem⟩

/-- For the unique critical point $z^\star \in \mathrm{forsakenBox}$, `forsakenOp` fails the
Weak MVI condition on `forsakenBox` for every $\rho > -1 / (2 L)$, witnessed explicitly by
$z' = (-1, -1 / 10) \in \mathrm{forsakenBox}$. -/
theorem forsaken_not_weakMVI_gt_neg_inv_two_mul_L {zStar : EuclideanSpace ℝ (Fin 2)}
    (hzStar : zStar ∈ forsakenBox) (hzero : forsakenOp zStar = 0)
    {ρ : ℝ} (hρ : -1 / (2 * forsakenL) < ρ) :
    ¬ (∀ z ∈ forsakenBox, ρ * ‖forsakenOp z‖ ^ 2 ≤ ⟪forsakenOp z, z - zStar⟫_ℝ) := by
  have hmem := existsUnique_forsakenOp_zero_in_box.2 zStar hzStar hzero
  have hL_gt : (5 : ℝ) < forsakenL := by
    have hLsq : forsakenL ^ 2 = ((1 / 2) * (1089 * Real.sqrt 801761 + 993841)) / 6400 := by
      rw [forsakenL, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsq_gt : (25 : ℝ) < forsakenL ^ 2 := by rw [hLsq]; linarith [Real.sqrt_nonneg 801761]
    nlinarith [forsakenL_pos]
  have hρ_gt : -(1 / 10 : ℝ) < ρ := by
    have hinv : -(1 / 10 : ℝ) < -1 / (2 * forsakenL) := by
      rw [neg_div, neg_lt_neg_iff, div_lt_div_iff₀ (by linarith [forsakenL_pos]) (by norm_num)]
      linarith
    exact hinv.trans hρ
  intro hall
  let z' : EuclideanSpace ℝ (Fin 2) := !₂[-1, -(1 / 10)]
  have hz'_mem : z' ∈ forsakenBox := by
    simp only [mem_forsakenBox_iff, z', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; norm_num
  have hfz'0 : forsakenOp z' 0 = -(1 / 20) := by simp [forsakenOp_apply_zero, z']; norm_num
  have hfz'1 : forsakenOp z' 1 = 95199 / 100000 := by simp [forsakenOp_apply_one, z']; norm_num
  have hnorm2 : ‖forsakenOp z'‖ ^ 2 = (-(1 / 20)) ^ 2 + (95199 / 100000) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hfz'0, hfz'1]
  have hinner : ⟪forsakenOp z', z' - zStar⟫_ℝ =
      -(1 / 20) * (-1 - zStar 0) + (95199 / 100000) * (-(1 / 10) - zStar 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, z', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hfz'0, hfz'1, RCLike.inner_apply, conj_trivial]; ring
  have hinner_le : ⟪forsakenOp z', z' - zStar⟫_ℝ ≤ -(2 / 5) := by
    rw [hinner]; nlinarith [hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2]
  have hmul : -(1 / 10 : ℝ) * ‖forsakenOp z'‖ ^ 2 < ρ * ‖forsakenOp z'‖ ^ 2 :=
    mul_lt_mul_of_pos_right hρ_gt (by rw [hnorm2]; norm_num)
  have hnorm2_lt : ‖forsakenOp z'‖ ^ 2 < 1 := by rw [hnorm2]; norm_num
  nlinarith [hall z' hz'_mem]

end Forsaken

end Papers.arxiv_2302_09831
