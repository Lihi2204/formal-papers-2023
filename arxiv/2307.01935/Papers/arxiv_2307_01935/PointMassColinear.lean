module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv-2307.01935/README.md. -/

public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Papers.arxiv_2307_01935.PointMassDumbbell

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Planar Dumbbell and Point-Mass Problem: Collinear Relative Equilibria and Stability

Formalization of Chapter 4, Section 4.3.1 (lines 549–765) of Jodin Morey, *Relative Equilibria of
Dumbbells Orbiting in a Planar Newtonian Gravitational System* (`arXiv:2307.01935v1`), proved
under standard Lean axioms. -/

@[expose] public section
namespace Papers.arxiv_2307_01935
open Filter Set Matrix Polynomial
open scoped Topology

/-! ### 1. Univariate Calculus, Monotonicity, IVT, and Descartes Helpers -/
private lemma mul_neg_iff_pos_left {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 :=
  ⟨fun h ↦ neg_of_mul_neg_right h ha.le, mul_neg_of_pos_of_neg ha⟩
private lemma div_neg_iff_pos_right {a b : ℝ} (hb : 0 < b) : a / b < 0 ↔ a < 0 :=
  (div_lt_iff₀ hb).trans (by rw [zero_mul])
private lemma exists_Ioo_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (ha : f a < 0) (hb : 0 < f b) : ∃ x ∈ Ioo a b, f x = 0 :=
  let ⟨x, hx, hfx⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.2 hab.le)
    (right_mem_Icc.2 hab.le) hc ⟨ha.le, hb.le⟩
  ⟨x, ⟨hx.1.lt_of_ne (by rintro rfl; exact ha.ne hfx),
    hx.2.lt_of_ne (by rintro rfl; exact hb.ne' hfx)⟩, hfx⟩
private lemma existsUnique_Ioo_anti_top {f : ℝ → ℝ} {b y : ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Ioc 0 b)) (ha : StrictAntiOn f (Ioc 0 b))
    (ht : Tendsto f (𝓝[>] 0) atTop) (hy : f b < y) : ∃! x, x ∈ Ioo 0 b ∧ f x = y :=
  let ⟨x, hx, hfx⟩ := isPreconnected_Ioc.intermediate_value_Ici (right_mem_Ioc.2 hb)
    (le_principal_iff.2 (Ioc_mem_nhdsGT hb)) hc ht hy.le
  ⟨x, ⟨⟨hx.1, hx.2.lt_of_ne (by rintro rfl; exact hy.ne hfx)⟩, hfx⟩,
    fun _ ⟨hz, hfz⟩ ↦ ha.injOn ⟨hz.1, hz.2.le⟩ hx (hfz.trans hfx.symm)⟩
private lemma existsUnique_Ioo_mono_Icc {f : ℝ → ℝ} {a b y : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b))
    (hy : y ∈ Ioo (f a) (f b)) : ∃! x, x ∈ Ioo a b ∧ f x = y :=
  let ⟨x, hx, hfx⟩ := exists_Ioo_zero hab (hc.sub continuousOn_const) (sub_neg.2 hy.1)
    (sub_pos.2 hy.2)
  ⟨x, ⟨hx, sub_eq_zero.1 hfx⟩, fun _ ⟨hz, hfz⟩ ↦ hm.injOn (Ioo_subset_Icc_self hz)
    (Ioo_subset_Icc_self hx) (hfz.trans (sub_eq_zero.1 hfx).symm)⟩
private lemma neg_on_convex_of_no_zero {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (hc : Continuous f)
    (hno : ∀ x ∈ s, f x ≠ 0) {c : ℝ} (hc_mem : c ∈ s) (hfc : f c < 0) : ∀ x ∈ s, f x < 0 := by
  intro x hx; by_contra! hge
  obtain ⟨z, hz, hfz⟩ := hs.isPreconnected.intermediate_value hc_mem hx hc.continuousOn
    ⟨hfc.le, hge⟩
  exact hno z hz hfz
/-- Degree-6 univariate real polynomial with coefficients `c₆, ..., c₀`. -/
noncomputable abbrev poly6 (c₆ c₅ c₄ c₃ c₂ c₁ c₀ : ℝ) : ℝ[X] :=
  C c₆ * X ^ 6 + C c₅ * X ^ 5 + C c₄ * X ^ 4 + C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
private lemma poly6_eval (c₆ c₅ c₄ c₃ c₂ c₁ c₀ x : ℝ) : (poly6 c₆ c₅ c₄ c₃ c₂ c₁ c₀).eval x =
    c₆ * x ^ 6 + c₅ * x ^ 5 + c₄ * x ^ 4 + c₃ * x ^ 3 + c₂ * x ^ 2 + c₁ * x + c₀ := by
  simp only [poly6, eval_add, eval_mul, eval_C, eval_X_pow, eval_X]
private lemma poly6_coeff (c₆ c₅ c₄ c₃ c₂ c₁ c₀ : ℝ) (n : ℕ) :
    (poly6 c₆ c₅ c₄ c₃ c₂ c₁ c₀).coeff n = [c₀, c₁, c₂, c₃, c₄, c₅, c₆].getD n 0 := by
  simp only [poly6, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp
private lemma poly6_signVariations {c₆ c₅ c₄ c₃ c₂ c₁ c₀ : ℝ} (hc₆ : c₆ < 0) (hc₅ : c₅ < 0)
    (hc₄ : c₄ < 0) (hc₂ : c₂ < 0) (hc₁ : c₁ < 0) (hc₀ : c₀ < 0) :
    let p := poly6 c₆ c₅ c₄ c₃ c₂ c₁ c₀
    p ≠ 0 ∧ p.signVariations = (if 0 < c₃ then 2 else 0) ∧
      p.roots.countP (0 < ·) ≤ (if 0 < c₃ then 2 else 0) := by
  intro p; have h6 : p.coeff 6 = c₆ := by simp [p]
  have hp : p ≠ 0 := fun h ↦ hc₆.ne (by simpa [h] using h6.symm)
  have hdeg : p.natDegree = 6 := le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun n hn ↦ by
      rw [poly6_coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl)
    (le_natDegree_of_ne_zero (h6 ▸ hc₆.ne))
  have hsv : p.signVariations = if 0 < c₃ then 2 else 0 := by
    rw [Polynomial.signVariations, coeffList_of_ne_zero hp, hdeg]
    simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, p, poly6_coeff, List.getD_cons_zero,
      List.getD_cons_succ, List.signVariations, sign_neg hc₆, sign_neg hc₅, sign_neg hc₄,
      sign_neg hc₂, sign_neg hc₁, sign_neg hc₀]
    rcases lt_trichotomy 0 c₃ with h | rfl | h
    · simp only [h, ↓reduceIte, sign_pos h]; decide
    · simp only [lt_self_iff_false, ↓reduceIte, sign_zero]; decide
    · simp only [not_lt.2 h.le, ↓reduceIte, sign_neg h]; decide
  exact ⟨hp, hsv, hsv ▸ Polynomial.roots_countP_pos_le_signVariations p⟩
private lemma exists_roots_eq_two_of_le_two {p : ℝ[X]} (hp : p ≠ 0)
    (hle : p.roots.countP (0 < ·) ≤ 2) {R₁ R₂ : ℝ} (h1 : 0 < R₁) (h12 : R₁ < R₂)
    (hr1 : p.eval R₁ = 0) (hr2 : p.eval R₂ = 0) :
    ∀ R > 0, p.eval R = 0 ↔ R = R₁ ∨ R = R₂ := fun R hR ↦ ⟨fun hrev ↦ by
  by_contra! hne
  have hle3 : ({R₁, R₂, R} : Finset ℝ).val.card ≤ p.roots.countP (0 < ·) := by
    rw [Multiset.countP_eq_card_filter]; refine Multiset.card_le_card <|
      (Multiset.le_iff_subset (Finset.nodup _)).2 fun x hx ↦ ?_
    simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      exact Multiset.mem_filter.2 ⟨(mem_roots hp).2 ‹_›, by linarith⟩
  rw [Finset.card_val, Finset.card_insert_of_notMem (by simp [h12.ne, hne.1.symm]),
    Finset.card_insert_of_notMem (by simp [hne.2.symm]), Finset.card_singleton] at hle3
  omega, fun h ↦ h.elim (fun e ↦ e ▸ hr1) (fun e ↦ e ▸ hr2)⟩
private lemma hasDerivAt_poly_div (p q : ℝ[X]) {d den t : ℝ} (hq : q.eval t ≠ 0) (hden : den ≠ 0)
    (hid : (p.derivative.eval t * q.eval t - p.eval t * q.derivative.eval t) * den =
      d * (q.eval t) ^ 2) : HasDerivAt (fun u ↦ p.eval u / q.eval u) (d / den) t :=
  ((p.hasDerivAt t).fun_div (q.hasDerivAt t) hq).congr_deriv
    ((div_eq_div_iff (pow_ne_zero 2 hq) hden).2 hid)
private lemma hasDerivAt_single_term {a b B t : ℝ} (ha : 0 < t + a) (hb : 0 < t + b) :
    HasDerivAt (fun u ↦ ((u + a) ^ 2 + B) ^ 2 / ((u + a) * (u + b) ^ 2)) (((t + a) ^ 2 + B) *
      (3 * (t + a) ^ 2 * (t + b) - 2 * (t + a) ^ 3 - B * (t + b) - 2 * B * (t + a)) /
      ((t + a) ^ 2 * (t + b) ^ 3)) t :=
  (hasDerivAt_poly_div (((X + C a) ^ 2 + C B) ^ 2) ((X + C a) * (X + C b) ^ 2)
    (by simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]; positivity) (by positivity)
    (by simp [derivative_pow_succ]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp)
private lemma hasDerivAt_deriv_single_term {a b B t : ℝ} (ha : 0 < t + a) (hb : 0 < t + b)
    (hB : 0 < B) : ∃ d > 0,
    HasDerivAt (deriv fun u ↦ ((u + a) ^ 2 + B) ^ 2 / ((u + a) * (u + b) ^ 2)) d t := by
  set r := t + a; set s := t + b
  let p : ℝ[X] := ((X + C a) ^ 2 + C B) * (C 3 * (X + C a) ^ 2 * (X + C b) - C 2 * (X + C a) ^ 3 -
    C B * (X + C b) - C (2 * B) * (X + C a))
  refine ⟨(6 * r ^ 4 * (r - s) ^ 2 + 2 * B * r ^ 3 * (6 * r - 4 * s) + B ^ 2 * (6 * r ^ 2 +
      4 * r * s + 2 * s ^ 2)) / (r ^ 3 * s ^ 4), div_pos ?_ (by positivity),
    (hasDerivAt_poly_div p ((X + C a) ^ 2 * (X + C b) ^ 3)
      (by simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]; positivity) (by positivity)
      (by simp [p, r, s, derivative_pow_succ, map_sub]; ring)).congr_of_eventuallyEq
      (((eventually_gt_nhds (by linarith : -a < t)).and (eventually_gt_nhds (by linarith : -b < t)))
        |>.mono fun u ⟨_, _⟩ ↦ by
          rw [(hasDerivAt_single_term (by linarith : 0 < u + a) (by linarith : 0 < u + b)).deriv]
          simp [p])⟩
  by_cases h32 : 4 * s ≤ 6 * r
  · have : 0 ≤ 6 * r - 4 * s := sub_nonneg.2 h32; positivity
  · have hdisc : 0 < 3 * s ^ 2 - 4 * r ^ 2 := by nlinarith
    exact pos_of_mul_pos_right (show 0 < (6 * r ^ 2 + 4 * r * s + 2 * s ^ 2) * _ by
      rw [show (6 * r ^ 2 + 4 * r * s + 2 * s ^ 2) * (6 * r ^ 4 * (r - s) ^ 2 + 2 * B * r ^ 3 *
        (6 * r - 4 * s) + B ^ 2 * (6 * r ^ 2 + 4 * r * s + 2 * s ^ 2)) = (B * (6 * r ^ 2 +
        4 * r * s + 2 * s ^ 2) + r ^ 3 * (6 * r - 4 * s)) ^ 2 + 4 * r ^ 4 * s ^ 2 *
        (3 * s ^ 2 - 4 * r ^ 2) by ring]; positivity) (by positivity)

/-! ### 2. Collinear `θ = 0` Specialization (`\label{eq:1DB_Colinear_L_Squared}`) -/
namespace PointMassDumbbell
variable (P : PointMassDumbbell)
@[simp] theorem dist₁_zero (r : ℝ) : P.dist₁ r 0 = |r - P.x₂| := by
  rw [← sq_eq_sq₀ (P.dist₁_nonneg r 0) (abs_nonneg _), sq_dist₁, P.distSq₁_eq_add_sq,
    Real.sin_zero, Real.cos_zero, sq_abs]; ring
@[simp] theorem dist₂_zero_of_nonneg {r : ℝ} (hr : 0 ≤ r) : P.dist₂ r 0 = r + P.x₁ := by
  rw [← sq_eq_sq₀ (P.dist₂_nonneg r 0) (by linarith [P.hx₁]), sq_dist₂, P.distSq₂_eq_add_sq,
    Real.sin_zero, Real.cos_zero]; ring
private lemma dist_zero_pos {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂) :
    0 < P.dist₁ r 0 ∧ 0 < P.dist₂ r 0 := ⟨by rw [P.dist₁_zero]; exact abs_pos.2 (sub_ne_zero.2 hne),
  by rw [P.dist₂_zero_of_nonneg hr.le]; linarith [P.hx₁]⟩
theorem mem_collisionFreeSet1DB_zero_iff (r : ℝ) :
    ![r, 0] ∈ P.collisionFreeSet1DB ↔ 0 < r ∧ r ≠ P.x₂ := by
  rw [mem_collisionFreeSet1DB_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, P.dist₁_zero, abs_pos, sub_ne_zero]
  exact ⟨fun ⟨hr, hne, _⟩ ↦ ⟨hr, hne⟩, fun ⟨hr, hne⟩ ↦ ⟨hr, hne, (P.dist_zero_pos hr hne).2⟩⟩
theorem deriv_amendedPotential1DB_θ_zero (L : ℝ) {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂) :
    deriv (fun θ' ↦ P.amendedPotential1DB L r θ') 0 = 0 := by
  rw [P.deriv_amendedPotential1DB_θ L (P.dist_zero_pos hr hne).1 (P.dist_zero_pos hr hne).2,
    Real.sin_zero, mul_zero, zero_mul]
/-- Collinear squared angular momentum curve `L²(r)` at `θ = 0` (line 568). -/
noncomputable def collinearAngMomSq1DB (r : ℝ) : ℝ := P.angMomSq1DB r 0
/-- Explicit formula `\label{eq:1DB_Colinear_L_Squared}` (line 568) for `0 < r`. -/
theorem collinearAngMomSq1DB_eq {r : ℝ} (hr : 0 < r) : P.collinearAngMomSq1DB r =
    ((r ^ 2 + P.moi) ^ 2 / r) * (P.x₁ / ((r - P.x₂) * |r - P.x₂|) + P.x₂ / (r + P.x₁) ^ 2) := by
  rw [collinearAngMomSq1DB, angMomSq1DB_def, Real.cos_zero, mul_one, mul_one, P.dist₁_zero,
    P.dist₂_zero_of_nonneg hr.le, show P.x₂ * (r + P.x₁) / (r + P.x₁) ^ 3 = P.x₂ / (r + P.x₁) ^ 2
      by field_simp [(by linarith [P.hx₁] : r + P.x₁ ≠ 0)]]
  congr 1; rcases eq_or_ne r P.x₂ with rfl | hrx
  · simp
  · rw [show |r - P.x₂| ^ 3 = |r - P.x₂| * |r - P.x₂| ^ 2 by ring, sq_abs]
    field_simp [sub_ne_zero.2 hrx, abs_ne_zero.2 (sub_ne_zero.2 hrx)]
/-- Complete equivalence for collinear (`θ = 0`) relative equilibria of `cyclicLagrangian1DB`. -/
theorem isRelativeEquilibrium_collinear_iff (L r ω : ℝ) :
    P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![r, 0] ω ↔
      0 < r ∧ r ≠ P.x₂ ∧ ω = L / (r ^ 2 + P.moi) ∧ L ^ 2 = P.collinearAngMomSq1DB r := by
  rw [P.isRelativeEquilibrium_1DB_iff L r 0 ω, P.dist₁_zero, abs_pos, sub_ne_zero]
  exact ⟨fun ⟨hr, hne, _, hω, _, hL⟩ ↦ ⟨hr, hne, hω, hL⟩,
    fun ⟨hr, hne, hω, hL⟩ ↦ ⟨hr, hne, (P.dist_zero_pos hr hne).2, hω, .inl Real.sin_zero, hL⟩⟩

/-! ### 3. Subcase 1: Non-Overlapped `r > x₂` (lines 605–627) -/
/-- Shifted non-overlapped collinear angular momentum `L²(R)` where `r = R + x₂` (`R > 0`). -/
noncomputable def nonOverlapAngMomSq1DB (R : ℝ) : ℝ := P.collinearAngMomSq1DB (R + P.x₂)
theorem nonOverlapAngMomSq1DB_eq {R : ℝ} (hR : 0 < R) : P.nonOverlapAngMomSq1DB R =
    ((R + P.x₂) ^ 2 + P.moi) ^ 2 / (R + P.x₂) * (P.x₁ / R ^ 2 + P.x₂ / (R + 1) ^ 2) := by
  rw [nonOverlapAngMomSq1DB, P.collinearAngMomSq1DB_eq (by linarith [P.hx₂]),
    show R + P.x₂ - P.x₂ = R by ring, abs_of_pos hR,
    show R + P.x₂ + P.x₁ = R + 1 by linarith [P.hx_sum]]; ring
theorem nonOverlapAngMomSq1DB_pos {R : ℝ} (hR : 0 < R) : 0 < P.nonOverlapAngMomSq1DB R := by
  rw [P.nonOverlapAngMomSq1DB_eq hR]; have := P.hx₁; have := P.hx₂
  exact mul_pos (div_pos (sq_pos_of_pos (P.rotInertia_pos _)) (by linarith)) (by positivity)
/-- Degree-6 numerator polynomial of `(L²)'(R)` in the non-overlapped regime (lines 621–624). -/
noncomputable def nonOverlapDerivPoly (P : PointMassDumbbell) : Polynomial ℝ :=
  poly6 P.M₁ (3 * P.M₁) (3 * P.M₁ * (P.x₁ ^ 2 + P.x₁ * P.x₂ + P.x₂ ^ 2) - 3 * P.x₁ * P.x₂)
    (P.M₁ * (P.x₁ ^ 3 - 2 * P.x₁ * P.x₂ * (5 * P.x₂ - 1) + P.x₂ ^ 3) - 3 * P.x₁ * P.x₂ *
      (2 * P.x₁ + 1)) (-(3 * P.x₁ * P.x₂ * (3 + 2 * P.x₂) * (P.M₁ * P.x₂ + P.x₁)))
    (-(3 * P.x₁ * P.x₂ * (2 * P.x₂ + 1) * (P.M₁ * P.x₂ + P.x₁)))
    (-(2 * P.x₁ * P.x₂ ^ 2 * (P.M₁ * P.x₂ + P.x₁)))
private lemma nonOverlapAngMomSq1DB_eq_sum_single {R : ℝ} (hR : 0 < R) :
    P.nonOverlapAngMomSq1DB R = P.x₁ * (((R + P.x₂) ^ 2 + P.moi) ^ 2 / ((R + P.x₂) * (R + 0) ^ 2)) +
      P.x₂ * (((R + P.x₂) ^ 2 + P.moi) ^ 2 / ((R + P.x₂) * (R + 1) ^ 2)) := by
  rw [P.nonOverlapAngMomSq1DB_eq hR, add_zero]
  field_simp [(by linarith [P.hx₂] : R + P.x₂ ≠ 0), hR.ne', (by linarith : R + 1 ≠ 0)]
private lemma hasDerivAt_nonOverlap {R : ℝ} (hR : 0 < R) :
    HasDerivAt P.nonOverlapAngMomSq1DB ((P.M₁ * (R + P.x₂) ^ 2 + P.x₁ * P.x₂) *
      P.nonOverlapDerivPoly.eval R / (P.M₁ ^ 2 * (R + P.x₂) ^ 2 * R ^ 3 * (R + 1) ^ 3)) R := by
  refine ((((hasDerivAt_single_term (a := P.x₂) (b := 0) (B := P.moi) (by linarith [P.hx₂])
    (by linarith)).const_mul P.x₁).fun_add ((hasDerivAt_single_term (a := P.x₂) (b := 1)
    (B := P.moi) (by linarith [P.hx₂]) (by linarith)).const_mul P.x₂)).congr_of_eventuallyEq
    ((eventually_gt_nhds hR).mono fun _ ht ↦ P.nonOverlapAngMomSq1DB_eq_sum_single ht)
    |>.congr_deriv ?_)
  rw [P.moi_def, nonOverlapDerivPoly, poly6_eval]
  field_simp [P.hM₁.ne', (by linarith [P.hx₂] : R + P.x₂ ≠ 0), hR.ne', (by linarith : R + 1 ≠ 0)]
  rw [show P.x₁ = 1 - P.x₂ by linarith [P.hx_sum]]; ring
theorem deriv_nonOverlapAngMomSq1DB {R : ℝ} (hR : 0 < R) : deriv P.nonOverlapAngMomSq1DB R =
    (P.M₁ * (R + P.x₂) ^ 2 + P.x₁ * P.x₂) * P.nonOverlapDerivPoly.eval R /
      (P.M₁ ^ 2 * (R + P.x₂) ^ 2 * R ^ 3 * (R + 1) ^ 3) := (P.hasDerivAt_nonOverlap hR).deriv
theorem deriv_nonOverlapAngMomSq1DB_eq_deriv_collinear {R : ℝ} (hR : 0 < R) :
    deriv P.nonOverlapAngMomSq1DB R = deriv P.collinearAngMomSq1DB (R + P.x₂) := by
  have hr : 0 < R + P.x₂ := by linarith [P.hx₂]
  exact (((P.differentiableAt_angMomSq1DB_r hr (P.dist_zero_pos hr (by linarith)).1
    (P.dist_zero_pos hr (by linarith)).2).hasDerivAt.comp R
    ((hasDerivAt_id' R).add_const P.x₂)).deriv).trans (mul_one _)
private lemma hasDerivAt_deriv_nonOverlapAngMomSq1DB_pos {R : ℝ} (hR : 0 < R) :
    ∃ d > 0, HasDerivAt (deriv P.nonOverlapAngMomSq1DB) d R := by
  obtain ⟨_, hp1, hd1⟩ := hasDerivAt_deriv_single_term (a := P.x₂) (b := 0) (t := R)
    (by linarith [P.hx₂]) (by linarith) P.moi_pos
  obtain ⟨_, hp2, hd2⟩ := hasDerivAt_deriv_single_term (a := P.x₂) (b := 1) (t := R)
    (by linarith [P.hx₂]) (by linarith) P.moi_pos
  let hs (t b : ℝ) (ht : 0 < t) (hb : 0 ≤ b) := hasDerivAt_single_term (a := P.x₂) (b := b)
    (B := P.moi) (by linarith [P.hx₂]) (by linarith : 0 < t + b)
  refine ⟨_, add_pos (mul_pos P.hx₁ hp1) (mul_pos P.hx₂ hp2),
    ((hd1.const_mul P.x₁).fun_add (hd2.const_mul P.x₂)).congr_of_eventuallyEq
      ((eventually_gt_nhds hR).mono fun t ht ↦ by
        dsimp only; rw [((((hs t 0 ht le_rfl).const_mul P.x₁).fun_add
          ((hs t 1 ht zero_le_one).const_mul P.x₂)).congr_of_eventuallyEq
          ((eventually_gt_nhds ht).mono fun _ hu ↦ P.nonOverlapAngMomSq1DB_eq_sum_single hu)).deriv,
          (hs t 0 ht le_rfl).deriv, (hs t 1 ht zero_le_one).deriv])⟩
/-- Strict convexity `(L²)''(R) > 0` for all `R > 0` in the non-overlapped regime (line 610). -/
theorem deriv_deriv_nonOverlapAngMomSq1DB_pos {R : ℝ} (hR : 0 < R) :
    0 < deriv (deriv P.nonOverlapAngMomSq1DB) R := by
  obtain ⟨_, hd, h⟩ := P.hasDerivAt_deriv_nonOverlapAngMomSq1DB_pos hR; rwa [h.deriv]
theorem tendsto_nonOverlapAngMomSq1DB_nhdsGT_zero :
    Tendsto P.nonOverlapAngMomSq1DB (𝓝[>] 0) atTop := by
  have := P.hx₁; have := P.hx₂; have := P.moi_pos
  let g : ℝ → ℝ := fun R ↦ ((R + P.x₂) ^ 2 + P.moi) ^ 2 / (R + P.x₂) *
    (P.x₁ + P.x₂ * R ^ 2 / (R + 1) ^ 2)
  refine (Tendsto.pos_mul_atTop (by dsimp [g]; positivity : 0 < g 0)
    (by dsimp [g]; fun_prop (disch := positivity) : ContinuousAt g 0).continuousWithinAt
    (tendsto_inv_nhdsGT_zero.atTop_mul_atTop₀ tendsto_inv_nhdsGT_zero)).congr'
    (eventually_mem_nhdsWithin.mono fun R (hR : 0 < R) ↦ ?_)
  rw [P.nonOverlapAngMomSq1DB_eq hR]; dsimp [g]; field_simp [hR.ne', (by linarith : R + 1 ≠ 0)]
theorem tendsto_nonOverlapAngMomSq1DB_atTop : Tendsto P.nonOverlapAngMomSq1DB atTop atTop := by
  have hx1 := P.hx₁; have hx2 := P.hx₂; have hB := P.moi_pos
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ ?_)
    (tendsto_id.const_mul_atTop P.hx₁)
  have hR0 : 0 < R := by linarith
  have h2 : R ^ 3 ≤ ((R + P.x₂) ^ 2 + P.moi) ^ 2 / (R + P.x₂) := (le_div_iff₀ (by linarith)).2 <| by
    nlinarith [pow_le_pow_left₀ hR0.le (by linarith : R ≤ R + P.x₂) 3,
      pow_nonneg (by linarith : 0 ≤ R + P.x₂) 3,
      show (R + P.x₂) ^ 4 ≤ ((R + P.x₂) ^ 2 + P.moi) ^ 2 by
        nlinarith [sq_nonneg (R + P.x₂), sq_nonneg P.moi]]
  rw [P.nonOverlapAngMomSq1DB_eq hR0, id_eq, show P.x₁ * R = R ^ 3 * (P.x₁ / R ^ 2) by
    field_simp [hR0.ne']]
  exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
/-- Single bifurcation of non-overlapped collinear RE (lines 606–627). -/
theorem nonOverlap_collinear_bifurcation :
    ∃ r_b > P.x₂, ∃ L_b > 0, L_b ^ 2 = P.collinearAngMomSq1DB r_b ∧
      (∀ L ∈ Ico 0 L_b, {r | P.x₂ < r ∧ L ^ 2 = P.collinearAngMomSq1DB r} = ∅) ∧
      ({r | P.x₂ < r ∧ L_b ^ 2 = P.collinearAngMomSq1DB r} = {r_b}) ∧
      (∀ L > L_b, ∃ r₁ r₂, P.x₂ < r₁ ∧ r₁ < r_b ∧ r_b < r₂ ∧
        {r | P.x₂ < r ∧ L ^ 2 = P.collinearAngMomSq1DB r} = {r₁, r₂} ∧
        deriv P.collinearAngMomSq1DB r₁ < 0 ∧ 0 < deriv P.collinearAngMomSq1DB r₂) ∧
      (∀ r' > P.x₂, deriv P.collinearAngMomSq1DB r' = 0 ↔ r' = r_b) := by
  have hd_on : DifferentiableOn ℝ P.nonOverlapAngMomSq1DB (Ioi 0) :=
    fun _ hR ↦ (P.hasDerivAt_nonOverlap hR).differentiableAt.differentiableWithinAt
  have hc_f := hd_on.continuousOn
  have hc_d : ContinuousOn (deriv P.nonOverlapAngMomSq1DB) (Ioi 0) := fun _ hR ↦
    (P.hasDerivAt_deriv_nonOverlapAngMomSq1DB_pos hR).choose_spec.2.continuousAt.continuousWithinAt
  have hmono_d := strictMonoOn_of_deriv_pos (convex_Ioi 0) hc_d fun R hR ↦
    P.deriv_deriv_nonOverlapAngMomSq1DB_pos (interior_Ioi.subset hR)
  obtain ⟨a, ha_lt, ha_pos⟩ := ((P.tendsto_nonOverlapAngMomSq1DB_nhdsGT_zero.eventually
    (eventually_gt_atTop (P.nonOverlapAngMomSq1DB 1))).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨b, hb_lt, hb_gt⟩ := ((P.tendsto_nonOverlapAngMomSq1DB_atTop.eventually
    (eventually_gt_atTop (P.nonOverlapAngMomSq1DB 1))).and (eventually_gt_atTop (1 : ℝ))).exists
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_slope P.nonOverlapAngMomSq1DB ha_pos.2
    (hc_f.mono fun _ h ↦ ha_pos.1.trans_le h.1) (hd_on.mono fun _ h ↦ ha_pos.1.trans h.1)
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_slope P.nonOverlapAngMomSq1DB hb_gt
    (hc_f.mono fun _ h ↦ zero_lt_one.trans_le h.1) (hd_on.mono fun _ h ↦ zero_lt_one.trans h.1)
  obtain ⟨R_b, hR_b_mem, hR_b_crit⟩ := exists_Ioo_zero (hc₁.2.trans hc₂.1)
    (hc_d.mono fun _ h ↦ (ha_pos.1.trans hc₁.1).trans_le h.1)
    (hdc₁ ▸ div_neg_of_neg_of_pos (sub_neg.2 ha_lt) (sub_pos.2 ha_pos.2))
    (hdc₂ ▸ div_pos (sub_pos.2 hb_lt) (sub_pos.2 hb_gt))
  have hR_b_pos : 0 < R_b := (ha_pos.1.trans hc₁.1).trans hR_b_mem.1
  let r_b := R_b + P.x₂; let L_b := Real.sqrt (P.nonOverlapAngMomSq1DB R_b)
  have hLb_pos := Real.sqrt_pos.2 (P.nonOverlapAngMomSq1DB_pos hR_b_pos)
  have hLb_sq := Real.sq_sqrt (P.nonOverlapAngMomSq1DB_pos hR_b_pos).le
  have hanti := strictAntiOn_of_deriv_neg (convex_Ioc 0 R_b) (hc_f.mono Ioc_subset_Ioi_self)
    fun R hR ↦ by rw [interior_Ioc] at hR; simpa [hR_b_crit] using hmono_d hR.1 hR_b_pos hR.2
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici R_b) (hc_f.mono (Ici_subset_Ioi.2 hR_b_pos))
    fun R hR ↦ by
      rw [interior_Ici] at hR; simpa [hR_b_crit] using hmono_d hR_b_pos (hR_b_pos.trans hR) hR
  have hgt_min : ∀ R > 0, R ≠ R_b → P.nonOverlapAngMomSq1DB R_b < P.nonOverlapAngMomSq1DB R :=
    fun R hR hne ↦ hne.lt_or_gt.elim (fun h ↦ hanti ⟨hR, h.le⟩ (right_mem_Ioc.2 hR_b_pos) h)
      fun h ↦ hmono (le_rfl : R_b ∈ Ici R_b) h.le h
  have hsh : ∀ r, P.nonOverlapAngMomSq1DB (r - P.x₂) = P.collinearAngMomSq1DB r := fun r ↦ by
    rw [nonOverlapAngMomSq1DB, sub_add_cancel]
  refine ⟨r_b, by dsimp [r_b]; linarith, L_b, hLb_pos, hLb_sq, fun L hL ↦ ?_, ?_, fun L hL ↦ ?_, ?_⟩
  · ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro hr hLsq
    linarith [(eq_or_ne (r - P.x₂) R_b).elim (fun e ↦ e ▸ le_rfl)
      fun h ↦ (hgt_min _ (sub_pos.2 hr) h).le, sq_lt_sq' (by linarith [hL.1, hLb_pos]) hL.2,
      hsh r ▸ hLsq]
  · ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hr, heq⟩ ↦ by_contra fun hne ↦ ?_, fun e ↦ e ▸ ⟨by dsimp [r_b]; linarith, hLb_sq⟩⟩
    linarith [hgt_min _ (sub_pos.2 hr) fun h ↦ hne (by dsimp [r_b]; linarith), hsh r, hLb_sq, heq]
  · have hLsq_gt := hLb_sq ▸ sq_lt_sq' (by linarith [hLb_pos]) hL
    obtain ⟨R₁, ⟨hR₁_mem, hR₁_eq⟩, hR₁_uniq⟩ := existsUnique_Ioo_anti_top hR_b_pos
      (hc_f.mono Ioc_subset_Ioi_self) hanti P.tendsto_nonOverlapAngMomSq1DB_nhdsGT_zero hLsq_gt
    obtain ⟨R₂, hR₂_ge, hR₂_eq⟩ := isPreconnected_Ici.intermediate_value_Ici self_mem_Ici
      (le_principal_iff.2 (Ici_mem_atTop R_b)) (hc_f.mono (Ici_subset_Ioi.2 hR_b_pos))
      P.tendsto_nonOverlapAngMomSq1DB_atTop hLsq_gt.le
    have hR₂_gt : R_b < R₂ := hR₂_ge.lt_of_ne (by rintro rfl; exact hLsq_gt.ne hR₂_eq)
    refine ⟨R₁ + P.x₂, R₂ + P.x₂, by linarith [hR₁_mem.1], by dsimp [r_b]; linarith [hR₁_mem.2],
      by dsimp [r_b]; linarith, ?_,
      by rw [← P.deriv_nonOverlapAngMomSq1DB_eq_deriv_collinear hR₁_mem.1]
         simpa [hR_b_crit] using hmono_d hR₁_mem.1 hR_b_pos hR₁_mem.2,
      by rw [← P.deriv_nonOverlapAngMomSq1DB_eq_deriv_collinear (hR_b_pos.trans hR₂_gt)]
         simpa [hR_b_crit] using hmono_d hR_b_pos (hR_b_pos.trans hR₂_gt) hR₂_gt⟩
    ext r; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hr, hLsq⟩ ↦ (lt_trichotomy (r - P.x₂) R_b).elim
      (fun h ↦ .inl (by linarith [hR₁_uniq _ ⟨⟨sub_pos.2 hr, h⟩, (hsh r).trans hLsq.symm⟩]))
      fun h ↦ h.elim (fun e ↦ by linarith [e ▸ (hsh r).trans hLsq.symm]) fun h ↦ .inr (by
        linarith [hmono.injOn h.le hR₂_ge (((hsh r).trans hLsq.symm).trans hR₂_eq.symm)]),
      fun h ↦ h.elim (fun e ↦ e ▸ ⟨by linarith [hR₁_mem.1], hR₁_eq.symm⟩)
        fun e ↦ e ▸ ⟨by linarith [hR_b_pos, hR₂_gt], hR₂_eq.symm⟩⟩
  · intro r' hr'; have hR' : 0 < r' - P.x₂ := sub_pos.2 hr'
    rw [show deriv P.collinearAngMomSq1DB r' = deriv P.nonOverlapAngMomSq1DB (r' - P.x₂) by
      simpa [sub_add_cancel] using (P.deriv_nonOverlapAngMomSq1DB_eq_deriv_collinear hR').symm]
    exact ⟨fun h0 ↦ by linarith [hmono_d.injOn hR' hR_b_pos (h0.trans hR_b_crit.symm)],
      fun e ↦ by rw [e]; simpa [r_b] using hR_b_crit⟩

/-! ### 4. Subcase 2: Overlap `0 < r < x₂` (lines 629–722) -/
/-- Overlap radius parameterization `r(R) = x₂ * R / (R + 1)` mapping `(0, ∞)` onto `(0, x₂)`. -/
noncomputable def overlapRadius (R : ℝ) : ℝ := P.x₂ * R / (R + 1)
/-- Inverse overlap coordinate `R(r) = r / (x₂ - r)` mapping `(0, x₂)` onto `(0, ∞)`. -/
noncomputable def overlapCoord (r : ℝ) : ℝ := r / (P.x₂ - r)
theorem overlapRadius_mem_Ioo {R : ℝ} (hR : 0 < R) : P.overlapRadius R ∈ Ioo 0 P.x₂ :=
  ⟨div_pos (mul_pos P.hx₂ hR) (by linarith), (div_lt_iff₀ (by linarith)).2 (by linarith [P.hx₂])⟩
theorem overlapCoord_overlapRadius {R : ℝ} (hR : 0 < R) :
    P.overlapCoord (P.overlapRadius R) = R := by
  have hR1 : R + 1 ≠ 0 := by linarith
  rw [overlapCoord, overlapRadius, show P.x₂ - P.x₂ * R / (R + 1) = P.x₂ / (R + 1) by
    field_simp [hR1]; ring]; field_simp [hR1, P.hx₂.ne']
theorem overlapRadius_overlapCoord {r : ℝ} (hr : r ∈ Ioo 0 P.x₂) :
    P.overlapRadius (P.overlapCoord r) = r := by
  have hsub := (sub_pos.2 hr.2).ne'
  rw [overlapRadius, overlapCoord, show r / (P.x₂ - r) + 1 = P.x₂ / (P.x₂ - r) by
    field_simp [hsub]; ring]; field_simp [hsub, P.hx₂.ne']
theorem bijOn_overlapRadius : BijOn P.overlapRadius (Ioi 0) (Ioo 0 P.x₂) :=
  ⟨fun _ hR ↦ P.overlapRadius_mem_Ioo hR, fun _ hR₁ _ hR₂ heq ↦ by
    simpa [P.overlapCoord_overlapRadius hR₁, P.overlapCoord_overlapRadius hR₂] using
      congr_arg P.overlapCoord heq,
    fun r hr ↦ ⟨P.overlapCoord r, div_pos hr.1 (sub_pos.2 hr.2), P.overlapRadius_overlapCoord hr⟩⟩
theorem strictMonoOn_overlapRadius : StrictMonoOn P.overlapRadius (Ioi 0) := fun x hx y hy hlt ↦ by
  have hx' : 0 < x := hx; have hy' : 0 < y := hy
  rw [overlapRadius, overlapRadius, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [P.hx₂]
/-- Overlapped collinear squared angular momentum `L²(R)` (`r = x₂ R / (R + 1)`). -/
noncomputable def overlapAngMomSq1DB (R : ℝ) : ℝ := P.collinearAngMomSq1DB (P.overlapRadius R)
/-- Paper's unfactored overlap formula `\label{eq:1DB_Colinear_L_Squared_Overlap}` (line 648). -/
theorem overlapAngMomSq1DB_eq_paper {R : ℝ} (hR : 0 < R) : P.overlapAngMomSq1DB R =
    (R + 1) / (P.x₂ * R) * (P.moi + P.x₂ ^ 2 * (R ^ 2 / (R + 1) ^ 2)) ^ 2 *
      (P.x₂ / (P.x₂ * (R / (R + 1)) + P.x₁) ^ 2 - P.x₁ / (P.x₂ * (R / (R + 1)) - P.x₂) ^ 2) := by
  have hr := P.overlapRadius_mem_Ioo hR; have hsub := sub_ne_zero.2 hr.2.ne
  rw [overlapAngMomSq1DB, P.collinearAngMomSq1DB_eq hr.1, abs_of_neg (sub_neg.2 hr.2)]
  rw [overlapRadius] at hsub ⊢; field_simp [(by linarith : R + 1 ≠ 0), P.hx₂.ne', hR.ne', hsub]
  ring
theorem overlapAngMomSq1DB_eq_factored {R : ℝ} (hR : 0 < R) : P.overlapAngMomSq1DB R =
    (P.M₁ * P.x₂ * R ^ 2 + P.x₁ * (R + 1) ^ 2) ^ 2 * (P.x₂ ^ 3 - P.x₁ * (R + P.x₁) ^ 2) /
      (P.M₁ ^ 2 * P.x₂ * R * (R + 1) * (R + P.x₁) ^ 2) := by
  have hR1 : R + 1 ≠ 0 := by linarith
  rw [P.overlapAngMomSq1DB_eq_paper hR, P.moi_def, show P.x₂ * (R / (R + 1)) + P.x₁ =
    (R + P.x₁) / (R + 1) by field_simp [hR1]; linear_combination R * P.hx_sum,
    show P.x₂ * (R / (R + 1)) - P.x₂ = -P.x₂ / (R + 1) by field_simp [hR1]; ring]
  field_simp [P.hM₁.ne', P.hx₂.ne', hR.ne', hR1, (by linarith [P.hx₁] : R + P.x₁ ≠ 0)]; ring
theorem overlapAngMomSq1DB_eq_repaired {R : ℝ} (hR : 0 < R) : P.overlapAngMomSq1DB R =
    -(((P.x₂ ^ 2 + P.moi) * R ^ 2 + (2 * R + 1) * P.moi) ^ 2 *
      ((R + 2 * P.x₁) * P.x₁ * R + (P.x₁ ^ 3 - P.x₂ ^ 3))) /
      (P.x₂ ^ 3 * R * (R + 1) * (R + P.x₁) ^ 2) := by
  rw [P.overlapAngMomSq1DB_eq_factored hR, P.moi_def]
  field_simp [P.hM₁.ne', P.hx₂.ne', hR.ne', (by linarith : R + 1 ≠ 0),
    (by linarith [P.hx₁] : R + P.x₁ ≠ 0)]; ring
theorem deriv_overlapAngMomSq1DB_eq_deriv_collinear {R : ℝ} (hR : 0 < R) :
    deriv P.overlapAngMomSq1DB R =
      deriv P.collinearAngMomSq1DB (P.overlapRadius R) * (P.x₂ / (R + 1) ^ 2) := by
  have hr := P.overlapRadius_mem_Ioo hR; have hd := P.dist_zero_pos hr.1 hr.2.ne
  exact ((P.differentiableAt_angMomSq1DB_r hr.1 hd.1 hd.2).hasDerivAt.comp R
    ((((hasDerivAt_id' R).const_mul P.x₂).fun_div ((hasDerivAt_id' R).add_const 1)
      (by linarith)).congr_deriv (by simp; ring))).deriv
/-- **Subcase 2b** (`x₂ ≤ x₁`, lines 712–722): `overlapAngMomSq1DB R < 0` for all `R > 0`. -/
theorem overlapAngMomSq1DB_neg_of_x₂_le_x₁ (hx : P.x₂ ≤ P.x₁) {R : ℝ} (hR : 0 < R) :
    P.overlapAngMomSq1DB R < 0 := by
  rw [P.overlapAngMomSq1DB_eq_factored hR]; have hx1 := P.hx₁; have hx2 := P.hx₂; have := P.hM₁
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
    (by nlinarith [pow_le_pow_left₀ hx2.le hx 3, show P.x₁ ^ 2 < (R + P.x₁) ^ 2 by nlinarith]))
    (by positivity)
theorem overlap_collinear_empty_of_x₂_le_x₁ (hx : P.x₂ ≤ P.x₁) (L : ℝ) :
    {r ∈ Ioo 0 P.x₂ | L ^ 2 = P.collinearAngMomSq1DB r} = ∅ := by
  ext r; simp only [mem_sep_iff, mem_empty_iff_false, iff_false, not_and]; intro hr hL
  have hneg := P.overlapAngMomSq1DB_neg_of_x₂_le_x₁ hx (div_pos hr.1 (sub_pos.2 hr.2))
  rw [overlapAngMomSq1DB, ← overlapCoord, P.overlapRadius_overlapCoord hr, ← hL] at hneg
  linarith [sq_nonneg L]
/-- Zero-crossing coordinate `R_max = √(x₂³ / x₁) - x₁` of `overlapAngMomSq1DB` when `x₁ < x₂`. -/
noncomputable def overlapMaxCoord : ℝ := Real.sqrt (P.x₂ ^ 3 / P.x₁) - P.x₁
theorem overlapMaxCoord_pos (hx : P.x₁ < P.x₂) : 0 < P.overlapMaxCoord := by
  rw [overlapMaxCoord, sub_pos]; conv_lhs => rw [← Real.sqrt_sq P.hx₁.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) ((lt_div_iff₀ P.hx₁).2 <| by
    rw [show P.x₁ ^ 2 * P.x₁ = P.x₁ ^ 3 by ring]; exact pow_lt_pow_left₀ hx P.hx₁.le three_ne_zero)
private lemma x₁_mul_sq_overlapMaxCoord_add : P.x₁ * (P.overlapMaxCoord + P.x₁) ^ 2 = P.x₂ ^ 3 := by
  rw [overlapMaxCoord, sub_add_cancel,
    Real.sq_sqrt (div_nonneg (pow_nonneg P.hx₂.le 3) P.hx₁.le), mul_div_cancel₀ _ P.hx₁.ne']
theorem overlapAngMomSq1DB_overlapMaxCoord (hx : P.x₁ < P.x₂) :
    P.overlapAngMomSq1DB P.overlapMaxCoord = 0 := by
  rw [P.overlapAngMomSq1DB_eq_factored (P.overlapMaxCoord_pos hx), P.x₁_mul_sq_overlapMaxCoord_add,
    sub_self, mul_zero, zero_div]
theorem overlapAngMomSq1DB_pos_iff (hx : P.x₁ < P.x₂) {R : ℝ} (hR : 0 < R) :
    0 < P.overlapAngMomSq1DB R ↔ R < P.overlapMaxCoord := by
  rw [P.overlapAngMomSq1DB_eq_factored hR]; have hx1 := P.hx₁; have := P.hx₂; have := P.hM₁
  rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left (by positivity), sub_pos,
    ← P.x₁_mul_sq_overlapMaxCoord_add, mul_lt_mul_iff_right₀ hx1,
    sq_lt_sq₀ (by linarith) (by linarith [P.overlapMaxCoord_pos hx]), add_lt_add_iff_right]
theorem tendsto_overlapAngMomSq1DB_nhdsGT_zero (hx : P.x₁ < P.x₂) :
    Tendsto P.overlapAngMomSq1DB (𝓝[>] 0) atTop := by
  have := P.hM₁; have := P.hx₁; have := P.hx₂
  let g : ℝ → ℝ := fun R ↦ (P.M₁ * P.x₂ * R ^ 2 + P.x₁ * (R + 1) ^ 2) ^ 2 *
    (P.x₂ ^ 3 - P.x₁ * (R + P.x₁) ^ 2) / (P.M₁ ^ 2 * P.x₂ * (R + 1) * (R + P.x₁) ^ 2)
  have hx3 : 0 < P.x₂ ^ 3 - P.x₁ * (0 + P.x₁) ^ 2 := by
    nlinarith [pow_lt_pow_left₀ hx P.hx₁.le three_ne_zero]
  refine (Tendsto.pos_mul_atTop (by dsimp [g]; positivity : 0 < g 0)
    (by dsimp [g]; fun_prop (disch := positivity) : ContinuousAt g 0).continuousWithinAt
    tendsto_inv_nhdsGT_zero).congr' (eventually_mem_nhdsWithin.mono fun R (hR : 0 < R) ↦ ?_)
  rw [P.overlapAngMomSq1DB_eq_factored hR]; dsimp [g]
  field_simp [P.hM₁.ne', P.hx₂.ne', hR.ne', (by linarith : R + 1 ≠ 0), (by linarith : R + P.x₁ ≠ 0)]
/-- Degree-6 numerator polynomial `k(R)` of `(L²)'(R)` in the overlap regime (lines 652–655). -/
noncomputable def overlapDerivPoly (P : PointMassDumbbell) : Polynomial ℝ :=
  poly6 (-(2 * P.x₁ * (P.M₁ * P.x₂ + P.x₁))) (-(3 * P.x₁ * (2 * P.x₁ + 1) * (P.M₁ * P.x₂ + P.x₁)))
    (-(3 * P.x₁ ^ 2 * (2 * P.x₁ + 3) * (P.M₁ * P.x₂ + P.x₁)))
    (-10 * P.x₁ ^ 5 - (11 * P.M₁ + 6) * P.x₁ ^ 4 * P.x₂ + 3 * (1 - 3 * P.M₁) * P.x₁ ^ 3 * P.x₂ ^ 2 +
      3 * (P.M₁ - 1) * P.x₁ * P.x₂ ^ 4 + P.M₁ * P.x₂ ^ 5)
    (-(3 * P.x₁ * P.x₂ * (P.x₂ - P.x₁) * ((2 - P.M₁) * (P.x₁ ^ 2 + P.x₁ * P.x₂ + P.x₂ ^ 2) +
      P.x₁ * P.x₂))) (-(3 * P.x₁ * (P.x₂ - P.x₁) * (P.x₁ ^ 2 + P.x₁ * P.x₂ + P.x₂ ^ 2)))
    (-(P.x₁ ^ 2 * (P.x₂ - P.x₁) * (P.x₁ ^ 2 + P.x₁ * P.x₂ + P.x₂ ^ 2)))
theorem overlapDerivPoly_eval (R : ℝ) : P.overlapDerivPoly.eval R =
    -2 * P.x₁ * (P.M₁ * P.x₂ + P.x₁) * R ^ 6 - 3 * P.x₁ * (2 * P.x₁ + 1) * (P.M₁ * P.x₂ + P.x₁) *
      R ^ 5 - 3 * P.x₁ ^ 2 * (2 * P.x₁ + 3) * (P.M₁ * P.x₂ + P.x₁) * R ^ 4 +
      (-10 * P.x₁ ^ 5 - (11 * P.M₁ + 6) * P.x₁ ^ 4 * P.x₂ + 3 * (1 - 3 * P.M₁) * P.x₁ ^ 3 *
        P.x₂ ^ 2 + 3 * (P.M₁ - 1) * P.x₁ * P.x₂ ^ 4 + P.M₁ * P.x₂ ^ 5) * R ^ 3 -
      3 * P.x₁ * P.x₂ * (P.x₂ - P.x₁) * ((2 - P.M₁) * (P.x₁ ^ 2 + P.x₁ * P.x₂ + P.x₂ ^ 2) +
        P.x₁ * P.x₂) * R ^ 2 - 3 * P.x₁ * (P.x₂ - P.x₁) * (P.x₁ ^ 2 + P.x₁ * P.x₂ + P.x₂ ^ 2) * R -
      P.x₁ ^ 2 * (P.x₂ - P.x₁) * (P.x₁ ^ 2 + P.x₁ * P.x₂ + P.x₂ ^ 2) := by
  rw [overlapDerivPoly, poly6_eval]; ring
theorem overlapDerivPoly_coeff_three : P.overlapDerivPoly.coeff 3 = -10 * P.x₁ ^ 5 -
    (11 * P.M₁ + 6) * P.x₁ ^ 4 * P.x₂ + 3 * (1 - 3 * P.M₁) * P.x₁ ^ 3 * P.x₂ ^ 2 +
    3 * (P.M₁ - 1) * P.x₁ * P.x₂ ^ 4 + P.M₁ * P.x₂ ^ 5 := by rw [overlapDerivPoly, poly6_coeff]; rfl
private lemma overlapDen_pos {R : ℝ} (hR : 0 < R) :
    0 < P.M₁ ^ 2 * P.x₂ * R ^ 2 * (R + 1) ^ 2 * (R + P.x₁) ^ 3 := by
  have := P.hM₁; have := P.hx₂; have := P.hx₁; positivity
private lemma overlapNumB_pos {R : ℝ} (hR : 0 < R) :
    0 < P.M₁ * P.x₂ * R ^ 2 + P.x₁ * (R + 1) ^ 2 := by
  have := P.hM₁; have := P.hx₁; have := P.hx₂; positivity
private theorem hasDerivAt_overlapAngMomSq1DB {R : ℝ} (hR : 0 < R) :
    HasDerivAt P.overlapAngMomSq1DB ((P.M₁ * P.x₂ * R ^ 2 + P.x₁ * (R + 1) ^ 2) *
      P.overlapDerivPoly.eval R / (P.M₁ ^ 2 * P.x₂ * R ^ 2 * (R + 1) ^ 2 * (R + P.x₁) ^ 3)) R := by
  have := P.hM₁; have := P.hx₂; have := P.hx₁
  let p : ℝ[X] := (C (P.M₁ * P.x₂) * X ^ 2 + C P.x₁ * (X + 1) ^ 2) ^ 2 *
    (C (P.x₂ ^ 3) - C P.x₁ * (X + C P.x₁) ^ 2)
  let q : ℝ[X] := C (P.M₁ ^ 2 * P.x₂) * X * (X + 1) * (X + C P.x₁) ^ 2
  exact (hasDerivAt_poly_div p q
    (by simp only [q, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one]; positivity)
    (P.overlapDen_pos hR).ne' (by
      simp [p, q, derivative_pow_succ, map_sub, P.overlapDerivPoly_eval,
        show P.x₂ = 1 - P.x₁ by linarith [P.hx_sum]]; ring)).congr_of_eventuallyEq
    ((eventually_gt_nhds hR).mono fun _ hu ↦ by
      rw [P.overlapAngMomSq1DB_eq_factored hu]; simp [p, q])
theorem deriv_overlapAngMomSq1DB {R : ℝ} (hR : 0 < R) : deriv P.overlapAngMomSq1DB R =
    (P.M₁ * P.x₂ * R ^ 2 + P.x₁ * (R + 1) ^ 2) * P.overlapDerivPoly.eval R /
      (P.M₁ ^ 2 * P.x₂ * R ^ 2 * (R + 1) ^ 2 * (R + P.x₁) ^ 3) :=
  (P.hasDerivAt_overlapAngMomSq1DB hR).deriv
theorem deriv_overlapAngMomSq1DB_mul_eq {R : ℝ} (hR : 0 < R) :
    deriv P.overlapAngMomSq1DB R * (P.M₁ ^ 2 * P.x₂ * R ^ 2 * (R + 1) ^ 2 * (R + P.x₁) ^ 3 /
      (P.M₁ * P.x₂ * R ^ 2 + P.x₁ * (R + 1) ^ 2)) = P.overlapDerivPoly.eval R := by
  rw [P.deriv_overlapAngMomSq1DB hR, ← mul_div_assoc,
    div_mul_cancel₀ _ (P.overlapDen_pos hR).ne',
    mul_div_cancel_left₀ _ (P.overlapNumB_pos hR).ne']
/-- **Descartes' Rule of Signs Bound** (line 684): at most `2` positive roots (and `0` when
`coeff 3 ≤ 0`) for `overlapDerivPoly` whenever `x₁ < x₂`. -/
theorem roots_pos_overlapDerivPoly_le_two (hx : P.x₁ < P.x₂) : P.overlapDerivPoly ≠ 0 ∧
    (-P.overlapDerivPoly).signVariations = (if 0 < P.overlapDerivPoly.coeff 3 then 2 else 0) ∧
    P.overlapDerivPoly.roots.countP (0 < ·) ≤
      (if 0 < P.overlapDerivPoly.coeff 3 then 2 else 0) := by
  have := P.hx₁; have := P.hx₂; have := P.hM₁; have := sub_pos.2 hx
  have : 0 < 2 - P.M₁ := by linarith [P.M₁_lt_one]
  rw [Polynomial.signVariations_neg, P.overlapDerivPoly_coeff_three]; dsimp only [overlapDerivPoly]
  refine poly6_signVariations ?_ ?_ ?_ ?_ ?_ ?_ <;> exact neg_neg_of_pos (by positivity)
private lemma overlapDerivPoly_eval_zero_neg (hx : P.x₁ < P.x₂) :
    P.overlapDerivPoly.eval 0 < 0 := by
  rw [P.overlapDerivPoly_eval]; have := P.hx₁; have := P.hx₂; have := sub_pos.2 hx
  linarith [show 0 < P.x₁ ^ 2 * (P.x₂ - P.x₁) * (P.x₁ ^ 2 + P.x₁ * P.x₂ + P.x₂ ^ 2) by positivity]
private lemma existsUnique_overlap_of_coord {S : Set ℝ} (hS : S ⊆ Ioi 0) {L : ℝ}
    (huniq : ∃! R, R ∈ S ∧ P.overlapAngMomSq1DB R = L ^ 2)
    (hmem : ∀ r ∈ Ioo 0 P.x₂, L ^ 2 = P.collinearAngMomSq1DB r → P.overlapCoord r ∈ S) :
    ∃! r, r ∈ Ioo 0 P.x₂ ∧ L ^ 2 = P.collinearAngMomSq1DB r :=
  let ⟨R, ⟨hRS, hRL⟩, hRu⟩ := huniq
  ⟨P.overlapRadius R, ⟨P.overlapRadius_mem_Ioo (hS hRS), hRL.symm⟩, fun r ⟨hr, hrL⟩ ↦
    (P.overlapRadius_overlapCoord hr).symm.trans (congr_arg P.overlapRadius (hRu _
      ⟨hmem r hr hrL, by rw [overlapAngMomSq1DB, P.overlapRadius_overlapCoord hr, hrL]⟩))⟩
/-- Unique overlapped collinear RE when `coeff 3 ≤ 0` (lines 666–668). -/
theorem overlap_collinear_unique_of_coeff_three_nonpos (hx : P.x₁ < P.x₂)
    (hc₃ : P.overlapDerivPoly.coeff 3 ≤ 0) : (∀ R > 0, deriv P.overlapAngMomSq1DB R < 0) ∧
      ∀ L > 0, ∃! r, r ∈ Ioo 0 P.x₂ ∧ L ^ 2 = P.collinearAngMomSq1DB r := by
  obtain ⟨hne, _, hcnt⟩ := P.roots_pos_overlapDerivPoly_le_two hx
  have hcnt0 := Multiset.countP_eq_zero.1 <|
    Nat.eq_zero_of_le_zero (by simpa [not_lt.2 hc₃] using hcnt)
  have hd_neg : ∀ R > 0, deriv P.overlapAngMomSq1DB R < 0 := fun R hR ↦ by
    rw [P.deriv_overlapAngMomSq1DB hR, div_neg_iff_pos_right (P.overlapDen_pos hR),
      mul_neg_iff_pos_left (P.overlapNumB_pos hR)]
    exact neg_on_convex_of_no_zero (convex_Ici 0) P.overlapDerivPoly.differentiable.continuous
      (fun x (hx0 : 0 ≤ x) hz ↦ hx0.eq_or_lt.elim (fun e ↦ (P.overlapDerivPoly_eval_zero_neg hx).ne
        (e ▸ hz)) fun hxp ↦ hcnt0 x ((mem_roots hne).2 hz) hxp)
      (le_rfl : (0 : ℝ) ∈ Ici 0) (P.overlapDerivPoly_eval_zero_neg hx) R hR.le
  refine ⟨hd_neg, fun L hL ↦ ?_⟩
  have hcf : ContinuousOn P.overlapAngMomSq1DB (Ioi 0) :=
    fun _ hR ↦ (P.hasDerivAt_overlapAngMomSq1DB hR).continuousAt.continuousWithinAt
  have hanti := strictAntiOn_of_deriv_neg (convex_Ioi 0) hcf fun R hR ↦
    hd_neg R (interior_Ioi.subset hR)
  obtain ⟨R, ⟨hR_mem, hR_eq⟩, _⟩ := existsUnique_Ioo_anti_top (P.overlapMaxCoord_pos hx)
    (hcf.mono Ioc_subset_Ioi_self) (hanti.mono Ioc_subset_Ioi_self)
    (P.tendsto_overlapAngMomSq1DB_nhdsGT_zero hx)
    (by rw [P.overlapAngMomSq1DB_overlapMaxCoord hx]; exact sq_pos_of_pos hL)
  exact P.existsUnique_overlap_of_coord (fun _ h ↦ h) ⟨R, ⟨hR_mem.1, hR_eq⟩,
    fun R' ⟨hR', hR'q⟩ ↦ hanti.injOn hR' hR_mem.1 (hR'q.trans hR_eq.symm)⟩
    fun r hr _ ↦ div_pos hr.1 (sub_pos.2 hr.2)
/-- One-or-three overlapped collinear RE structural theorem (lines 666–685). -/
theorem overlap_collinear_one_or_three_of_eval_pos (hx : P.x₁ < P.x₂) {R₀ : ℝ}
    (hR₀ : R₀ ∈ Ioo 0 P.overlapMaxCoord) (hk₀ : 0 < P.overlapDerivPoly.eval R₀) :
    ∃ R₁ R₂, 0 < R₁ ∧ R₁ < R₀ ∧ R₀ < R₂ ∧ R₂ < P.overlapMaxCoord ∧
      (∀ R > 0, deriv P.overlapAngMomSq1DB R < 0 ↔ R ∈ Ioo 0 R₁ ∪ Ioi R₂) ∧
      (∀ R > 0, 0 < deriv P.overlapAngMomSq1DB R ↔ R ∈ Ioo R₁ R₂) ∧
      StrictMonoOn P.overlapAngMomSq1DB (Icc R₁ R₂) ∧
      0 < P.overlapAngMomSq1DB R₁ ∧ P.overlapAngMomSq1DB R₁ < P.overlapAngMomSq1DB R₂ ∧
      (∀ L > 0, L ^ 2 ∈ Ioo (P.overlapAngMomSq1DB R₁) (P.overlapAngMomSq1DB R₂) →
        ∃ r₁ r₂ r₃, r₁ ∈ Ioo 0 P.x₂ ∧ r₂ ∈ Ioo 0 P.x₂ ∧ r₃ ∈ Ioo 0 P.x₂ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
          {r ∈ Ioo 0 P.x₂ | L ^ 2 = P.collinearAngMomSq1DB r} = {r₁, r₂, r₃} ∧
          deriv P.collinearAngMomSq1DB r₁ < 0 ∧ 0 < deriv P.collinearAngMomSq1DB r₂ ∧
          deriv P.collinearAngMomSq1DB r₃ < 0) ∧
      (∀ L > 0, L ^ 2 ∈ Ioo 0 (P.overlapAngMomSq1DB R₁) ∪ Ioi (P.overlapAngMomSq1DB R₂) →
        ∃! r, r ∈ Ioo 0 P.x₂ ∧ L ^ 2 = P.collinearAngMomSq1DB r) := by
  have hk_cont := P.overlapDerivPoly.differentiable.continuous
  have hk_zero := P.overlapDerivPoly_eval_zero_neg hx; let Rm := P.overlapMaxCoord
  have hk_max : P.overlapDerivPoly.eval Rm < 0 := by
    have := P.hx₁; have := P.hx₂; have := P.hM₁; have := P.overlapMaxCoord_pos hx
    let q := P.M₁ * P.x₂ * Rm ^ 2 + P.x₁ * (Rm + 1) ^ 2
    have hId : P.overlapDerivPoly.eval Rm + 2 * P.x₁ * q * Rm * (Rm + 1) * (Rm + P.x₁) ^ 2 =
        (P.x₂ ^ 3 - P.x₁ * (Rm + P.x₁) ^ 2) * (4 * (P.M₁ * P.x₂ * Rm + P.x₁ * (Rm + 1)) * Rm *
          (Rm + 1) * (Rm + P.x₁) - q * ((2 * Rm + 1) * (Rm + P.x₁) + 2 * Rm * (Rm + 1))) := by
      dsimp [Rm, q]; rw [P.overlapDerivPoly_eval, show P.x₂ = 1 - P.x₁ by linarith [P.hx_sum]]; ring
    rw [sub_eq_zero.2 P.x₁_mul_sq_overlapMaxCoord_add.symm, zero_mul] at hId
    linarith [show 0 < 2 * P.x₁ * q * Rm * (Rm + 1) * (Rm + P.x₁) ^ 2 by positivity]
  obtain ⟨R₁, hR₁_mem, hk₁⟩ := exists_Ioo_zero hR₀.1 hk_cont.continuousOn hk_zero hk₀
  obtain ⟨R₂, hR₂_mem, hk₂'⟩ := exists_Ioo_zero (f := fun R ↦ -P.overlapDerivPoly.eval R)
    hR₀.2 hk_cont.neg.continuousOn (neg_lt_zero.2 hk₀) (neg_pos.2 hk_max)
  have hk₂ := neg_eq_zero.1 hk₂'; have hR₁₂ := hR₁_mem.2.trans hR₂_mem.1
  obtain ⟨hp_ne, _, hroots_le⟩ := P.roots_pos_overlapDerivPoly_le_two hx
  have hroots_iff := exists_roots_eq_two_of_le_two hp_ne
    (hroots_le.trans (by split_ifs <;> omega)) hR₁_mem.1 hR₁₂ hk₁ hk₂
  have hk_neg : ∀ R ∈ Ioo 0 R₁ ∪ Ioi R₂, P.overlapDerivPoly.eval R < 0 := fun R hR ↦ hR.elim
    (fun h ↦ neg_on_convex_of_no_zero (convex_Ico 0 R₁) hk_cont (fun x hxI hz ↦ hxI.1.eq_or_lt.elim
      (fun e ↦ hk_zero.ne (e ▸ hz)) fun hp ↦ by rcases (hroots_iff x hp).1 hz with rfl | rfl <;>
        linarith [hxI.2]) (left_mem_Ico.2 hR₁_mem.1) hk_zero R ⟨h.1.le, h.2⟩)
    (neg_on_convex_of_no_zero (convex_Ioi R₂) hk_cont (fun x (hxI : R₂ < x) hz ↦ by
      rcases (hroots_iff x (hR₁_mem.1.trans (hR₁₂.trans hxI))).1 hz with rfl | rfl <;> linarith)
      hR₂_mem.2 hk_max R)
  have hk_pos : ∀ R ∈ Ioo R₁ R₂, 0 < P.overlapDerivPoly.eval R := fun R hR ↦
    neg_lt_zero.1 <| neg_on_convex_of_no_zero (convex_Ioo R₁ R₂) hk_cont.neg (fun x hxI hz ↦ by
      rcases (hroots_iff x (hR₁_mem.1.trans hxI.1)).1 (neg_eq_zero.1 hz) with rfl | rfl <;>
        linarith [hxI.1, hxI.2]) ⟨hR₁_mem.2, hR₂_mem.1⟩ (neg_lt_zero.2 hk₀) R hR
  have hd_neg_iff : ∀ R > 0, deriv P.overlapAngMomSq1DB R < 0 ↔ R ∈ Ioo 0 R₁ ∪ Ioi R₂ :=
    fun R hR ↦ by
      rw [P.deriv_overlapAngMomSq1DB hR, div_neg_iff_pos_right (P.overlapDen_pos hR),
        mul_neg_iff_pos_left (P.overlapNumB_pos hR)]
      refine ⟨fun hn ↦ (lt_trichotomy R R₁).elim (fun h1 ↦ .inl ⟨hR, h1⟩) fun h ↦ h.elim
        (fun e ↦ (hn.ne (e ▸ hk₁)).elim) fun h1 ↦ (lt_trichotomy R R₂).elim
          (fun h2 ↦ (hn.not_gt (hk_pos R ⟨h1, h2⟩)).elim) fun h' ↦ h'.elim
            (fun e ↦ (hn.ne (e ▸ hk₂)).elim) .inr, hk_neg R⟩
  have hd_pos_iff : ∀ R > 0, 0 < deriv P.overlapAngMomSq1DB R ↔ R ∈ Ioo R₁ R₂ := fun R hR ↦ by
    rw [P.deriv_overlapAngMomSq1DB hR, div_pos_iff_of_pos_right (P.overlapDen_pos hR),
      mul_pos_iff_of_pos_left (P.overlapNumB_pos hR)]
    refine ⟨fun hp ↦ (lt_trichotomy R R₁).elim
      (fun h1 ↦ (hp.not_gt (hk_neg R (.inl ⟨hR, h1⟩))).elim) fun h ↦ h.elim
        (fun e ↦ (hp.ne' (e ▸ hk₁)).elim) fun h1 ↦ (lt_trichotomy R R₂).elim
          (fun h2 ↦ ⟨h1, h2⟩) fun h' ↦ h'.elim (fun e ↦ (hp.ne' (e ▸ hk₂)).elim)
            fun h2 ↦ (hp.not_gt (hk_neg R (.inr h2))).elim, hk_pos R⟩
  have hcf : ContinuousOn P.overlapAngMomSq1DB (Ioi 0) :=
    fun _ hR ↦ (P.hasDerivAt_overlapAngMomSq1DB hR).continuousAt.continuousWithinAt
  have hanti1 := strictAntiOn_of_deriv_neg (convex_Ioc 0 R₁) (hcf.mono Ioc_subset_Ioi_self)
    fun R hR ↦ (hd_neg_iff R (interior_Ioc.subset hR).1).2 (.inl (interior_Ioc.subset hR))
  have hmono2 := strictMonoOn_of_deriv_pos (convex_Icc R₁ R₂)
    (hcf.mono fun _ h ↦ hR₁_mem.1.trans_le h.1) fun R hR ↦
      (hd_pos_iff R (hR₁_mem.1.trans (interior_Icc.subset hR).1)).2 (interior_Icc.subset hR)
  have hanti3 := strictAntiOn_of_deriv_neg (convex_Ici R₂)
    (hcf.mono fun _ h ↦ (hR₁_mem.1.trans hR₁₂).trans_le h) fun R hR ↦
      (hd_neg_iff R ((hR₁_mem.1.trans hR₁₂).trans (interior_Ici.subset hR))).2
        (.inr (interior_Ici.subset hR))
  have hfR₁₂ := hmono2 (left_mem_Icc.2 hR₁₂.le) (right_mem_Icc.2 hR₁₂.le) hR₁₂
  have huniq3 : ∀ {y : ℝ}, y ∈ Ioo 0 (P.overlapAngMomSq1DB R₂) →
      ∃! Rc, Rc ∈ Ioo R₂ P.overlapMaxCoord ∧ P.overlapAngMomSq1DB Rc = y := fun hy ↦ by
    simpa only [neg_inj] using existsUnique_Ioo_mono_Icc (f := fun R ↦ -P.overlapAngMomSq1DB R)
      hR₂_mem.2 (hcf.neg.mono fun _ h ↦ (hR₁_mem.1.trans hR₁₂).trans_le h.1)
      (fun _ ha _ hb hlt ↦ neg_lt_neg (hanti3 ha.1 hb.1 hlt))
      ⟨neg_lt_neg hy.2, by rw [P.overlapAngMomSq1DB_overlapMaxCoord hx]; exact neg_lt_neg hy.1⟩
  have hfc : ∀ {r L}, r ∈ Ioo 0 P.x₂ → L ^ 2 = P.collinearAngMomSq1DB r →
      P.overlapAngMomSq1DB (P.overlapCoord r) = L ^ 2 := fun hr h ↦ by
    rw [overlapAngMomSq1DB, P.overlapRadius_overlapCoord hr, h]
  refine ⟨R₁, R₂, hR₁_mem.1, hR₁_mem.2, hR₂_mem.1, hR₂_mem.2, hd_neg_iff, hd_pos_iff, hmono2,
    (P.overlapAngMomSq1DB_pos_iff hx hR₁_mem.1).2 (hR₁₂.trans hR₂_mem.2), hfR₁₂,
    fun L hL hy ↦ ?_, fun L _ hy ↦ ?_⟩
  · obtain ⟨Ra, ⟨hRa_mem, hRa_eq⟩, hRa_uniq⟩ := existsUnique_Ioo_anti_top hR₁_mem.1
      (hcf.mono Ioc_subset_Ioi_self) hanti1 (P.tendsto_overlapAngMomSq1DB_nhdsGT_zero hx) hy.1
    obtain ⟨Rb, ⟨hRb_mem, hRb_eq⟩, hRb_uniq⟩ := existsUnique_Ioo_mono_Icc hR₁₂
      (hcf.mono fun _ h ↦ hR₁_mem.1.trans_le h.1) hmono2 hy
    obtain ⟨Rc, ⟨hRc_mem, hRc_eq⟩, hRc_uniq⟩ := huniq3 ⟨sq_pos_of_pos hL, hy.2⟩
    have hRb := hR₁_mem.1.trans hRb_mem.1; have hRc := (hR₁_mem.1.trans hR₁₂).trans hRc_mem.1
    refine ⟨P.overlapRadius Ra, P.overlapRadius Rb, P.overlapRadius Rc,
      P.overlapRadius_mem_Ioo hRa_mem.1, P.overlapRadius_mem_Ioo hRb, P.overlapRadius_mem_Ioo hRc,
      P.strictMonoOn_overlapRadius hRa_mem.1 hRb (hRa_mem.2.trans hRb_mem.1),
      P.strictMonoOn_overlapRadius hRb hRc (hRb_mem.2.trans hRc_mem.1), ?_,
      neg_of_mul_neg_left (P.deriv_overlapAngMomSq1DB_eq_deriv_collinear hRa_mem.1 ▸
        (hd_neg_iff Ra hRa_mem.1).2 (.inl hRa_mem)) (by have := P.hx₂; positivity),
      pos_of_mul_pos_left (P.deriv_overlapAngMomSq1DB_eq_deriv_collinear hRb ▸
        (hd_pos_iff Rb hRb).2 hRb_mem) (by have := P.hx₂; positivity),
      neg_of_mul_neg_left (P.deriv_overlapAngMomSq1DB_eq_deriv_collinear hRc ▸
        (hd_neg_iff Rc hRc).2 (.inr hRc_mem.1)) (by have := P.hx₂; positivity)⟩
    ext r; simp only [mem_sep_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hr, hr_eq⟩ ↦ ?_, fun h ↦ h.elim (fun e ↦ e ▸ ⟨P.overlapRadius_mem_Ioo hRa_mem.1,
      hRa_eq.symm⟩) fun h ↦ h.elim (fun e ↦ e ▸ ⟨P.overlapRadius_mem_Ioo hRb, hRb_eq.symm⟩)
      fun e ↦ e ▸ ⟨P.overlapRadius_mem_Ioo hRc, hRc_eq.symm⟩⟩
    have hR : 0 < P.overlapCoord r := div_pos hr.1 (sub_pos.2 hr.2)
    have hRf := hfc hr hr_eq; have hrR := (P.overlapRadius_overlapCoord hr).symm
    exact (lt_trichotomy (P.overlapCoord r) R₁).elim (fun h1 ↦ .inl (hrR.trans (congr_arg _
      (hRa_uniq _ ⟨⟨hR, h1⟩, hRf⟩)))) fun h ↦ h.elim (fun e ↦ by linarith [e ▸ hRf, hy.1])
      fun h1 ↦ (lt_trichotomy (P.overlapCoord r) R₂).elim (fun h2 ↦ .inr (.inl (hrR.trans
        (congr_arg _ (hRb_uniq _ ⟨⟨h1, h2⟩, hRf⟩))))) fun h' ↦ h'.elim
          (fun e ↦ by linarith [e ▸ hRf, hy.2]) fun h2 ↦ .inr (.inr (hrR.trans (congr_arg _
            (hRc_uniq _ ⟨⟨h2, (P.overlapAngMomSq1DB_pos_iff hx hR).1 (hRf ▸ sq_pos_of_pos hL)⟩,
              hRf⟩))))
  · rcases hy with hy_lo | hy_hi
    · refine P.existsUnique_overlap_of_coord (S := Ioo R₂ P.overlapMaxCoord)
        (fun _ h ↦ (hR₁_mem.1.trans hR₁₂).trans h.1) (huniq3 ⟨hy_lo.1, hy_lo.2.trans hfR₁₂⟩)
        fun r hr hr_eq ↦ ⟨?_, (P.overlapAngMomSq1DB_pos_iff hx (div_pos hr.1 (sub_pos.2 hr.2))).1
          (hfc hr hr_eq ▸ hy_lo.1)⟩
      by_contra! hle2; exact hy_lo.2.not_ge <| hfc hr hr_eq ▸ (le_total (P.overlapCoord r) R₁).elim
        (fun h1 ↦ hanti1.antitoneOn ⟨div_pos hr.1 (sub_pos.2 hr.2), h1⟩
          (right_mem_Ioc.2 hR₁_mem.1) h1)
        (fun h1 ↦ hmono2.monotoneOn (left_mem_Icc.2 hR₁₂.le) ⟨h1, hle2⟩ h1)
    · refine P.existsUnique_overlap_of_coord (S := Ioo 0 R₁) (fun _ h ↦ h.1)
        (existsUnique_Ioo_anti_top hR₁_mem.1 (hcf.mono Ioc_subset_Ioi_self) hanti1
          (P.tendsto_overlapAngMomSq1DB_nhdsGT_zero hx) (hfR₁₂.trans hy_hi))
        fun r hr hr_eq ↦ ⟨div_pos hr.1 (sub_pos.2 hr.2), ?_⟩
      by_contra! hge1; linarith [(le_total (P.overlapCoord r) R₂).elim
        (fun h2 ↦ hmono2.monotoneOn ⟨hge1, h2⟩ (right_mem_Icc.2 hR₁₂.le) h2)
        (fun h2 ↦ hanti3.antitoneOn (le_rfl : R₂ ∈ Ici R₂) h2 h2),
        show P.overlapAngMomSq1DB R₂ < L ^ 2 from hy_hi, hfc hr hr_eq]

/-! ### 5. Energetic & Linear Stability of Collinear RE -/
theorem coordHessian_collinear_zero_one (L : ℝ) {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 0 1 = 0 := by
  rw [P.coordHessian_amendedPotential1DB_zero_one L hr (P.dist_zero_pos hr hne).1
    (P.dist_zero_pos hr hne).2, Real.sin_zero]; ring
theorem coordHessian_collinear_one_zero (L : ℝ) {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 1 0 = 0 := by
  rw [P.coordHessian_amendedPotential1DB_one_zero L hr (P.dist_zero_pos hr hne).1
    (P.dist_zero_pos hr hne).2, P.coordHessian_collinear_zero_one L hr hne]
theorem coordHessian_collinear_zero_zero_of_re (L : ℝ) {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂)
    (hre : L ^ 2 = P.collinearAngMomSq1DB r) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 0 0 =
      r / (r ^ 2 + P.moi) ^ 2 * deriv P.collinearAngMomSq1DB r :=
  P.coordHessian_amendedPotential1DB_zero_zero_of_radial_re L hr (P.dist_zero_pos hr hne).1
    (P.dist_zero_pos hr hne).2 hre
theorem coordHessian_collinear_one_one (L : ℝ) {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 1 1 =
      P.x₁ * P.x₂ * r * (1 / |r - P.x₂| ^ 3 - 1 / (r + P.x₁) ^ 3) := by
  rw [P.coordHessian_amendedPotential1DB_one_one L hr (P.dist_zero_pos hr hne).1
    (P.dist_zero_pos hr hne).2, Real.cos_zero, Real.sin_zero, P.dist₁_zero,
    P.dist₂_zero_of_nonneg hr.le]; ring
theorem coordHessian_collinear_one_one_pos_iff (L : ℝ) {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂) :
    0 < coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 1 1 ↔
      (P.x₂ - P.x₁) / 2 < r := by
  rw [P.coordHessian_collinear_one_one L hr hne, mul_pos_iff_of_pos_left (mul_pos P.x₁_mul_x₂_pos
    hr), sub_pos, one_div_lt_one_div (pow_pos (by linarith [P.hx₁]) 3) (pow_pos (abs_pos.2
    (sub_ne_zero.2 hne)) 3), pow_lt_pow_iff_left₀ (abs_nonneg _) (by linarith [P.hx₁])
    three_ne_zero, abs_lt]
  exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith [P.hx₁, P.hx₂]⟩⟩
theorem coordHessian_collinear_one_one_neg_iff (L : ℝ) {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂) :
    coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 1 1 < 0 ↔
      r < (P.x₂ - P.x₁) / 2 := by
  rw [P.coordHessian_collinear_one_one L hr hne, mul_neg_iff_pos_left (mul_pos P.x₁_mul_x₂_pos hr),
    sub_neg, one_div_lt_one_div (pow_pos (abs_pos.2 (sub_ne_zero.2 hne)) 3) (pow_pos
    (by linarith [P.hx₁]) 3), pow_lt_pow_iff_left₀ (by linarith [P.hx₁]) (abs_nonneg _)
    three_ne_zero, lt_abs]
  exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith [P.hx₁, P.hx₂]) fun _ ↦ by linarith,
    fun _ ↦ .inr (by linarith)⟩
theorem half_sub_lt_x₂ : (P.x₂ - P.x₁) / 2 < P.x₂ := by linarith [P.hx₁, P.hx₂]
/-- **Collinear Energetic Stability Theorem** (`\label{1DB_Colinear_Energetic_Stability}`). -/
theorem collinear_energetic_stability_of_slope_pos {L r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂)
    (hgt : (P.x₂ - P.x₁) / 2 < r) (hre : L ^ 2 = P.collinearAngMomSq1DB r)
    (hslope : 0 < deriv P.collinearAngMomSq1DB r) :
    (coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0]).PosDef ∧
      Optimization.IsStrictLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L)
        P.collisionFreeSet1DB ![r, 0] ∧
      ∀ ε > 0, ∃ δ > 0, Metric.ball (![r, 0], (0 : Fin 2 → ℝ)) δ ⊆
        P.collisionFreeSet1DB ×ˢ Set.univ ∧ ∀ (J : Set ℝ), IsPreconnected J → ∀ t₀ ∈ J,
          ∀ (q dq : ℝ → Fin 2 → ℝ) (dφ : ℝ → ℝ), ContinuousOn q J → ContinuousOn dq J →
            (∀ t ∈ J, q t ∈ P.collisionFreeSet1DB) →
            (∀ t ∈ J, P.cyclicLagrangian1DB.angularMomentum (q t) (dq t) (dφ t) = L) →
            (∀ t ∈ J, P.cyclicLagrangian1DB.hamiltonian (q t) (dq t) (dφ t) ≤
              P.cyclicLagrangian1DB.hamiltonian (q t₀) (dq t₀) (dφ t₀)) →
            ‖(q t₀, dq t₀) - (![r, 0], 0)‖ < δ → ∀ t ∈ J, ‖(q t, dq t) - (![r, 0], 0)‖ < ε := by
  have hq := (P.mem_collisionFreeSet1DB_zero_iff r).2 ⟨hr, hne⟩
  have hV2 := P.contDiffAt_amendedPotential1DB L (n := 2) hq
  have h00 : 0 < coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 0 0 :=
    (P.coordHessian_collinear_zero_zero_of_re L hr hne hre).symm ▸
      mul_pos (div_pos hr (sq_pos_of_pos (P.rotInertia_pos r))) hslope
  have hpd := (posDef_fin2_iff (coordHessian_isSymm hV2)).2 ⟨h00, by
    rw [Matrix.det_fin_two, P.coordHessian_collinear_zero_one L hr hne,
      P.coordHessian_collinear_one_zero L hr hne]
    linarith [mul_pos h00 ((P.coordHessian_collinear_one_one_pos_iff L hr hne).2 hgt)]⟩
  have hmin := isStrictLocalMinOn_of_posDef_coordHessian hq hV2
    ((P.cyclicLagrangian1DB.isRelativeEquilibrium_iff_fderiv_amendedPotential_eq_zero L
      (((differentiableAt_apply 0 ![r, 0]).pow 2).add (differentiableAt_const P.moi))
      ((P.contDiffOn_potential1DB (n := 1).contDiffAt (P.isOpen_collisionFreeSet1DB.mem_nhds hq)
        |>.differentiableAt one_ne_zero)) (P.rotInertia_pos r).ne').1
        ((P.isRelativeEquilibrium_collinear_iff L r _).2 ⟨hr, hne, rfl, hre⟩)).2.2 hpd
  exact ⟨hpd, hmin, fun ε hε ↦ P.cyclicLagrangian1DB.smale_energetic_stability
    P.isOpen_collisionFreeSet1DB continuousOn_const continuousOn_const
    (((continuous_apply 0).pow 2).add continuous_const).continuousOn
    (P.contDiffOn_potential1DB (n := 0)).continuousOn (fun q _ ↦ (P.rotInertia_pos (q 0)).ne') hmin
    (fun _ hq' _ hdq ↦ P.reducedKinetic_pos hq'.1 hdq) hε⟩
private lemma not_min_of_diag_neg {L r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂) (i : Fin 2)
    (hneg : coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] i i < 0) :
    ¬ IsLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L) P.collisionFreeSet1DB ![r, 0] := by
  have hq := (P.mem_collisionFreeSet1DB_zero_iff r).2 ⟨hr, hne⟩; intro hm
  exact hneg.not_ge (TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
    (((P.contDiffAt_amendedPotential1DB L (n := 2) hq).eventually (by norm_num)).mono
      fun _ hy ↦ hy.differentiableAt (by norm_num))
    (hm.isLocalMin (P.isOpen_collisionFreeSet1DB.mem_nhds hq)) (Pi.single i 1))
theorem collinear_not_isLocalMinOn_of_slope_neg {L r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂)
    (hre : L ^ 2 = P.collinearAngMomSq1DB r) (hslope : deriv P.collinearAngMomSq1DB r < 0) :
    ¬ IsLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L) P.collisionFreeSet1DB ![r, 0] :=
  P.not_min_of_diag_neg hr hne 0 ((P.coordHessian_collinear_zero_zero_of_re L hr hne hre).symm ▸
    mul_neg_of_pos_of_neg (div_pos hr (sq_pos_of_pos (P.rotInertia_pos r))) hslope)
theorem collinear_not_isLocalMinOn_of_lt_half_sub (L : ℝ) {r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂)
    (hlt : r < (P.x₂ - P.x₁) / 2) :
    ¬ IsLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L) P.collisionFreeSet1DB ![r, 0] :=
  P.not_min_of_diag_neg hr hne 1 ((P.coordHessian_collinear_one_one_neg_iff L hr hne).2 hlt)
/-- Overlapped collinear RE (`r < (x₂ - x₁) / 2`) with `(L²)'(r) < 0` is a local maximum of `V`
(Section 4.3.1, line 730). -/
theorem collinear_isLocalMaxOn_of_lt_half_sub_of_slope_neg {L r : ℝ} (hr : 0 < r)
    (hlt : r < (P.x₂ - P.x₁) / 2) (hre : L ^ 2 = P.collinearAngMomSq1DB r)
    (hslope : deriv P.collinearAngMomSq1DB r < 0) :
    let V := P.cyclicLagrangian1DB.amendedPotential L
    (-coordHessian V ![r, 0]).PosDef ∧
      Optimization.IsStrictLocalMinOn (-V) P.collisionFreeSet1DB ![r, 0] ∧
      IsLocalMaxOn V P.collisionFreeSet1DB ![r, 0] := by
  intro V; have hne : r ≠ P.x₂ := (hlt.trans P.half_sub_lt_x₂).ne
  have hq := (P.mem_collisionFreeSet1DB_zero_iff r).2 ⟨hr, hne⟩
  have hV2 : ContDiffAt ℝ 2 V ![r, 0] := P.contDiffAt_amendedPotential1DB L (n := 2) hq
  have hcrit := ((P.cyclicLagrangian1DB.isRelativeEquilibrium_iff_fderiv_amendedPotential_eq_zero L
    (((differentiableAt_apply 0 ![r, 0]).pow 2).add (differentiableAt_const P.moi))
    ((P.contDiffOn_potential1DB (n := 1).contDiffAt (P.isOpen_collisionFreeSet1DB.mem_nhds hq)
      |>.differentiableAt one_ne_zero)) (P.rotInertia_pos r).ne').1
      ((P.isRelativeEquilibrium_collinear_iff L r _).2 ⟨hr, hne, rfl, hre⟩)).2.2
  have h00 : 0 < (-coordHessian V ![r, 0]) 0 0 := by
    rw [Matrix.neg_apply, neg_pos]
    change coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 0 0 < 0
    rw [P.coordHessian_collinear_zero_zero_of_re L hr hne hre]
    exact mul_neg_of_pos_of_neg (div_pos hr (sq_pos_of_pos (P.rotInertia_pos r))) hslope
  have h11 : 0 < (-coordHessian V ![r, 0]) 1 1 := by
    rw [Matrix.neg_apply, neg_pos]
    exact (P.coordHessian_collinear_one_one_neg_iff L hr hne).2 hlt
  have h01 : (-coordHessian V ![r, 0]) 0 1 = 0 := by
    rw [Matrix.neg_apply, neg_eq_zero]; exact P.coordHessian_collinear_zero_one L hr hne
  have h10 : (-coordHessian V ![r, 0]) 1 0 = 0 := by
    rw [Matrix.neg_apply, neg_eq_zero]; exact P.coordHessian_collinear_one_zero L hr hne
  have hpd := (posDef_fin2_iff (coordHessian_isSymm hV2).neg).2
    ⟨h00, by rw [Matrix.det_fin_two, h01, h10]; nlinarith [mul_pos h00 h11]⟩
  exact ⟨hpd, isLocalMaxOn_of_neg_posDef_coordHessian hq hV2 hcrit hpd⟩
/-- Overlapped collinear RE (`r < (x₂ - x₁) / 2`) with `0 < (L²)'(r)` is a strict saddle of `V`
(Section 4.3.1, line 730). -/
theorem collinear_amendedPotential_saddle_of_lt_half_sub_of_slope_pos {L r : ℝ} (hr : 0 < r)
    (hlt : r < (P.x₂ - P.x₁) / 2) (hre : L ^ 2 = P.collinearAngMomSq1DB r)
    (hslope : 0 < deriv P.collinearAngMomSq1DB r) :
    let V := P.cyclicLagrangian1DB.amendedPotential L
    let H := coordHessian V ![r, 0]
    0 < H 0 0 ∧ H 1 1 < 0 ∧ H.det < 0 ∧
      ¬ IsLocalMinOn V P.collisionFreeSet1DB ![r, 0] ∧
      ¬ IsLocalMaxOn V P.collisionFreeSet1DB ![r, 0] := by
  intro V H; have hne : r ≠ P.x₂ := (hlt.trans P.half_sub_lt_x₂).ne
  have hq := (P.mem_collisionFreeSet1DB_zero_iff r).2 ⟨hr, hne⟩
  have hV2 : ContDiffAt ℝ 2 V ![r, 0] := P.contDiffAt_amendedPotential1DB L (n := 2) hq
  have h00 : 0 < H 0 0 := by
    change 0 < coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] 0 0
    rw [P.coordHessian_collinear_zero_zero_of_re L hr hne hre]
    exact mul_pos (div_pos hr (sq_pos_of_pos (P.rotInertia_pos r))) hslope
  have h11 : H 1 1 < 0 := (P.coordHessian_collinear_one_one_neg_iff L hr hne).2 hlt
  have h01 : H 0 1 = 0 := P.coordHessian_collinear_zero_one L hr hne
  have h10 : H 1 0 = 0 := P.coordHessian_collinear_one_zero L hr hne
  have hdet : H.det < 0 := by
    rw [Matrix.det_fin_two, h01, h10]; nlinarith [mul_neg_of_pos_of_neg h00 h11]
  refine ⟨h00, h11, hdet, P.collinear_not_isLocalMinOn_of_lt_half_sub L hr hne hlt, fun hmax ↦ ?_⟩
  have hfn : fderiv ℝ (-V) = -fderiv ℝ V := funext fun y ↦ fderiv_neg
  have hnn := TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
    (((ContDiffAt.neg hV2).eventually (by norm_num)).mono
      fun _ hy ↦ hy.differentiableAt (by norm_num))
    (show IsLocalMin (-V) ![r, 0] from
      (hmax.isLocalMax (P.isOpen_collisionFreeSet1DB.mem_nhds hq)).mono fun _ h ↦ neg_le_neg h)
    (Pi.single 0 1)
  have heq : fderiv ℝ (fderiv ℝ (-V)) ![r, 0] (Pi.single 0 1) (Pi.single 0 1) = -H 0 0 := by
    change _ = -coordHessian V ![r, 0] 0 0
    rw [coordHessian_apply, hfn, fderiv_neg]; rfl
  linarith [show 0 ≤ -H 0 0 from heq ▸ hnn]
/-- Every overlapped collinear configuration with `r < (x₂ - x₁) / 2` is a strict saddle on the
reduced energy manifold `reducedEnergy L` (Section 4.3.1, line 730). -/
theorem collinear_reducedEnergy_saddle_of_lt_half_sub (L : ℝ) {r : ℝ} (hr : 0 < r)
    (hlt : r < (P.x₂ - P.x₁) / 2) :
    r < P.x₂ ∧
      (∀ dq : Fin 2 → ℝ, dq ≠ 0 → P.cyclicLagrangian1DB.reducedEnergy L ![r, 0] 0 <
        P.cyclicLagrangian1DB.reducedEnergy L ![r, 0] dq) ∧
      ¬ IsLocalMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        P.cyclicLagrangian1DB.reducedEnergy L p.1 p.2) (P.collisionFreeSet1DB ×ˢ Set.univ)
        (![r, 0], 0) ∧
      ¬ IsLocalMaxOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        P.cyclicLagrangian1DB.reducedEnergy L p.1 p.2) (P.collisionFreeSet1DB ×ˢ Set.univ)
        (![r, 0], 0) := by
  have hlt_x₂ : r < P.x₂ := hlt.trans P.half_sub_lt_x₂
  have hnhds : P.collisionFreeSet1DB ×ˢ Set.univ ∈ 𝓝 (![r, 0], (0 : Fin 2 → ℝ)) :=
    (P.isOpen_collisionFreeSet1DB.prod isOpen_univ).mem_nhds
      ⟨(P.mem_collisionFreeSet1DB_zero_iff r).2 ⟨hr, hlt_x₂.ne⟩, trivial⟩
  have hvel : ∀ dq : Fin 2 → ℝ, dq ≠ 0 → P.cyclicLagrangian1DB.reducedEnergy L ![r, 0] 0 <
      P.cyclicLagrangian1DB.reducedEnergy L ![r, 0] dq := fun dq hdq ↦ by
    rw [CyclicLagrangian.reducedEnergy_zero, CyclicLagrangian.reducedEnergy_def]
    linarith [P.reducedKinetic_pos (q := ![r, 0]) hr hdq]
  refine ⟨hlt_x₂, hvel, fun hmin ↦ ?_, fun hmax ↦ ?_⟩
  · have hmin_un : IsLocalMin (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0] :=
      ((continuous_id.prodMk (continuous_const (y := (0 : Fin 2 → ℝ)))).continuousAt.eventually
        (hmin.isLocalMin hnhds)).mono fun _ hq_le ↦ by simpa using hq_le
    exact P.collinear_not_isLocalMinOn_of_lt_half_sub L hr hlt_x₂.ne hlt
      (hmin_un.filter_mono nhdsWithin_le_nhds)
  · have h0 : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    have hvec : Continuous fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ) :=
      continuous_pi fun i ↦ by fin_cases i; exacts [continuous_id, continuous_const]
    obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.1 ((continuousAt_const.prodMk
      hvec.continuousAt).eventually (show ∀ᶠ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) in
        𝓝 (![r, 0], ![(0 : ℝ), 0]), P.cyclicLagrangian1DB.reducedEnergy L p.1 p.2 ≤
          P.cyclicLagrangian1DB.reducedEnergy L ![r, 0] 0 from h0.symm ▸ hmax.isLocalMax hnhds))
    linarith [hle (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
                                   exact half_lt_self hε),
      hvel ![ε / 2, 0] fun hc ↦ (half_pos hε).ne' (congr_fun hc 0)]
/-- **Exact Coincidence of Energetic and Spectral Linear Stability** on `(x₂ - x₁) / 2 < r`. -/
theorem collinear_energetic_iff_linear_stability {L r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂)
    (hgt : (P.x₂ - P.x₁) / 2 < r) (hL : L ≠ 0) (hre : L ^ 2 = P.collinearAngMomSq1DB r) :
    let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0]
    let c₁ := charPolyC1_1DB P.moi r L (H 0 0) (H 1 1)
    let c₀ := charPolyC0_1DB P.moi r (H 0 0) (H 0 1) (H 1 1)
    (H.PosDef ↔ 0 < deriv P.collinearAngMomSq1DB r) ∧
      (0 < deriv P.collinearAngMomSq1DB r ↔ 4 * c₀ < c₁ ^ 2 ∧ 0 < c₁ ∧ 0 < c₀) ∧
      (0 < deriv P.collinearAngMomSq1DB r ↔ ∃ ω₁ ω₂ : ℝ, 0 < ω₁ ∧ ω₁ < ω₂ ∧
        ∀ z : ℂ, aeval z (linearizedMatrix1DB P.moi r L (H 0 0) (H 0 1) (H 1 1)).charpoly = 0 ↔
          z = Complex.I * ω₁ ∨ z = -(Complex.I * ω₁) ∨
            z = Complex.I * ω₂ ∨ z = -(Complex.I * ω₂)) := by
  intro H c₁ c₀; have hq := (P.mem_collisionFreeSet1DB_zero_iff r).2 ⟨hr, hne⟩
  have h00_eq : H 0 0 = _ := P.coordHessian_collinear_zero_zero_of_re L hr hne hre
  have h11_pos : 0 < H 1 1 := (P.coordHessian_collinear_one_one_pos_iff L hr hne).2 hgt
  have h01_eq : H 0 1 = 0 := P.coordHessian_collinear_zero_one L hr hne
  have hI := P.rotInertia_pos r; have hB := P.moi_pos; have hfr := div_pos hr (sq_pos_of_pos hI)
  have hpd_iff : H.PosDef ↔ 0 < deriv P.collinearAngMomSq1DB r := by
    dsimp [H]; rw [posDef_fin2_iff (coordHessian_isSymm (P.contDiffAt_amendedPotential1DB L hq)),
      Matrix.det_fin_two, P.coordHessian_collinear_zero_one L hr hne,
      P.coordHessian_collinear_one_zero L hr hne, P.coordHessian_collinear_zero_zero_of_re L hr hne
      hre]
    exact ⟨fun ⟨h, _⟩ ↦ pos_of_mul_pos_right h hfr.le,
      fun h ↦ ⟨mul_pos hfr h, by linarith [mul_pos (mul_pos hfr h) h11_pos]⟩⟩
  have hlin_iff : 0 < deriv P.collinearAngMomSq1DB r ↔ 4 * c₀ < c₁ ^ 2 ∧ 0 < c₁ ∧ 0 < c₀ := by
    refine ⟨fun hsl ↦ ?_, fun ⟨_, _, hc0⟩ ↦ ?_⟩
    · have h00 : 0 < H 0 0 := h00_eq ▸ mul_pos hfr hsl
      set α := (r ^ 2 + P.moi) / (P.moi * r ^ 2); set β := 4 * P.moi * L ^ 2 / (r ^ 2 + P.moi) ^ 3
      have hc0 : c₀ = α * H 1 1 * H 0 0 := by
        change α * (H 1 1 * H 0 0 - H 0 1 ^ 2) = _; rw [h01_eq]; ring
      exact ⟨by change 4 * c₀ < (H 0 0 + β + α * H 1 1) ^ 2; rw [hc0, ← sub_pos]
                rw [show (H 0 0 + β + α * H 1 1) ^ 2 - 4 * (α * H 1 1 * H 0 0) =
                  (H 0 0 - α * H 1 1) ^ 2 + 2 * β * (H 0 0 + α * H 1 1) + β ^ 2 by ring]
                positivity,
        by change 0 < H 0 0 + β + α * H 1 1; positivity, by rw [hc0]; positivity⟩
    · change 0 < (r ^ 2 + P.moi) / (P.moi * r ^ 2) * (H 1 1 * H 0 0 - H 0 1 ^ 2) at hc0
      rw [h01_eq, h00_eq] at hc0
      exact pos_of_mul_pos_right (by linarith) (by positivity : 0 ≤ (r ^ 2 + P.moi) /
        (P.moi * r ^ 2) * (H 1 1 * (r / (r ^ 2 + P.moi) ^ 2)))
  refine ⟨hpd_iff, hlin_iff, hlin_iff.trans ?_⟩
  rw [← biquadratic_distinct_imaginary_roots_iff c₁ c₀,
    charpoly_linearizedMatrix1DB L (H 0 0) (H 0 1) (H 1 1) hB.ne' hr.ne' hI.ne']
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun _ ↦ iff_congr
      (by simp [c₁, c₀, aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]) Iff.rfl
theorem collinear_linear_instability_of_slope_neg {L r : ℝ} (hr : 0 < r) (hne : r ≠ P.x₂)
    (hgt : (P.x₂ - P.x₁) / 2 < r) (hre : L ^ 2 = P.collinearAngMomSq1DB r)
    (hslope : deriv P.collinearAngMomSq1DB r < 0) :
    let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r, 0]
    charPolyC0_1DB P.moi r (H 0 0) (H 0 1) (H 1 1) < 0 ∧ ∃ z : ℂ,
      aeval z (linearizedMatrix1DB P.moi r L (H 0 0) (H 0 1) (H 1 1)).charpoly = 0 ∧ z.re ≠ 0 := by
  intro H; have hc0_neg : charPolyC0_1DB P.moi r (H 0 0) (H 0 1) (H 1 1) < 0 := by
    change (r ^ 2 + P.moi) / (P.moi * r ^ 2) * (H 1 1 * H 0 0 - H 0 1 ^ 2) < 0
    rw [show H 0 1 = 0 from P.coordHessian_collinear_zero_one L hr hne,
      show H 0 0 = _ from P.coordHessian_collinear_zero_zero_of_re L hr hne hre]
    have := P.moi_pos; have : 0 < (r ^ 2 + P.moi) / (P.moi * r ^ 2) := by positivity
    nlinarith [mul_neg_of_pos_of_neg ((P.coordHessian_collinear_one_one_pos_iff L hr hne).2 hgt)
      (mul_neg_of_pos_of_neg (div_pos hr (sq_pos_of_pos (P.rotInertia_pos r))) hslope)]
  refine ⟨hc0_neg, ?_⟩; by_contra! hall
  linarith [((linearizedMatrix1DB_purelyImaginary_eigenvalues_iff L (H 0 0) (H 0 1) (H 1 1)
    P.moi_pos.ne' hr.ne' (P.rotInertia_pos r).ne').1 hall).2.2]
end PointMassDumbbell

/-! ### 6. Mass-Ratio Regimes & Concrete Overlapped Stable RE Witness (lines 666–765) -/
theorem exists_x₁_near_half_coeff_three_neg {M₁ : ℝ} (hM₁ : M₁ ∈ Ioo 0 1) :
    ∃ δ ∈ Ioo 0 (1 / 2), ∀ P : PointMassDumbbell, P.M₁ = M₁ → P.x₁ ∈ Ioo (1 / 2 - δ) (1 / 2) →
      P.x₁ < P.x₂ ∧ P.overlapDerivPoly.coeff 3 < 0 := by
  let φ : ℝ → ℝ := fun x ↦ -10 * x ^ 5 - (11 * M₁ + 6) * x ^ 4 * (1 - x) +
    3 * (1 - 3 * M₁) * x ^ 3 * (1 - x) ^ 2 + 3 * (M₁ - 1) * x * (1 - x) ^ 4 + M₁ * (1 - x) ^ 5
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (((by dsimp [φ]; fun_prop :
    Continuous φ).continuousAt (x := 1 / 2)).eventually (Iio_mem_nhds (by
      dsimp [φ]; linarith [hM₁.1] : φ (1 / 2) < 0)))
  refine ⟨min (r / 2) (1 / 4), ⟨lt_min (half_pos hr) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun P hPM hx1 ↦ ⟨by linarith [P.hx_sum, hx1.2], ?_⟩⟩
  rw [P.overlapDerivPoly_coeff_three, hPM, show P.x₂ = 1 - P.x₁ by linarith [P.hx_sum]]
  exact hball <| by
    rw [Real.dist_eq, abs_of_neg (by linarith [hx1.2])]
    linarith [hx1.1, min_le_left (r / 2) (1 / 4), half_lt_self hr]
/-- Overlapped collinear RE multiplicity (`x₁ ≪ x₂`, lines 666–685): `3` overlapped RE on
`(L²(R₁), L²(R₂))` and `1` overlapped RE on `(0, L²(R₁)) ∪ (L²(R₂), ∞)` for small `x₁ > 0`. -/
theorem overlap_collinear_one_or_three_of_x₁_small {M₁ : ℝ} (hM₁ : M₁ ∈ Ioo 0 1) :
    ∃ x_small ∈ Ioo 0 (1 / 2), ∀ P : PointMassDumbbell, P.M₁ = M₁ → P.x₁ < x_small →
      P.x₁ < P.x₂ ∧ 1 < P.overlapMaxCoord ∧ 0 < P.overlapDerivPoly.eval 1 ∧
        ∃ R₁ R₂, 0 < R₁ ∧ R₁ < 1 ∧ 1 < R₂ ∧ R₂ < P.overlapMaxCoord ∧
          0 < P.overlapAngMomSq1DB R₁ ∧ P.overlapAngMomSq1DB R₁ < P.overlapAngMomSq1DB R₂ ∧
          (∀ L > 0, L ^ 2 ∈ Ioo (P.overlapAngMomSq1DB R₁) (P.overlapAngMomSq1DB R₂) →
            ∃ r₁ r₂ r₃, r₁ ∈ Ioo 0 P.x₂ ∧ r₂ ∈ Ioo 0 P.x₂ ∧ r₃ ∈ Ioo 0 P.x₂ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧
              {r ∈ Ioo 0 P.x₂ | L ^ 2 = P.collinearAngMomSq1DB r} = {r₁, r₂, r₃} ∧
              deriv P.collinearAngMomSq1DB r₁ < 0 ∧ 0 < deriv P.collinearAngMomSq1DB r₂ ∧
              deriv P.collinearAngMomSq1DB r₃ < 0) ∧
          (∀ L > 0, L ^ 2 ∈ Ioo 0 (P.overlapAngMomSq1DB R₁) ∪ Ioi (P.overlapAngMomSq1DB R₂) →
            ∃! r, r ∈ Ioo 0 P.x₂ ∧ L ^ 2 = P.collinearAngMomSq1DB r) := by
  let ψ : ℝ → ℝ := fun x ↦ M₁ - (12 + 4 * M₁) * x + (36 - 24 * M₁) * x ^ 2 -
    (60 - 26 * M₁) * x ^ 3 + (12 - 9 * M₁) * x ^ 4 - (8 - 10 * M₁) * x ^ 5
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (((by dsimp [ψ]; fun_prop :
    Continuous ψ).continuousAt (x := 0)).eventually (Ioi_mem_nhds (by
      dsimp [ψ]; linarith [hM₁.1] : 0 < ψ 0)))
  refine ⟨min (r / 2) (1 / 5), ⟨lt_min (half_pos hr) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num)⟩, fun P hPM hx_sm ↦ ?_⟩
  have h5 := hx_sm.trans_le (min_le_right _ _); have hx12 : P.x₁ < P.x₂ := by linarith [P.hx_sum]
  have h1_max : 1 < P.overlapMaxCoord := by
    rw [PointMassDumbbell.overlapMaxCoord, lt_sub_iff_add_lt,
      ← Real.sqrt_sq (by linarith [P.hx₁] : 0 ≤ 1 + P.x₁)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) ((lt_div_iff₀ P.hx₁).2 <| by
      nlinarith [P.hx₁, show (1 + P.x₁) ^ 2 < (6 / 5 : ℝ) ^ 2 by nlinarith [P.hx₁],
        pow_lt_pow_left₀ (by linarith [P.hx_sum] : 4 / 5 < P.x₂) (by norm_num) three_ne_zero])
  have hk1 : 0 < P.overlapDerivPoly.eval 1 := by
    rw [show P.overlapDerivPoly.eval 1 = ψ P.x₁ by
      rw [P.overlapDerivPoly_eval, hPM, show P.x₂ = 1 - P.x₁ by linarith [P.hx_sum]]
      dsimp [ψ]; ring]
    exact hball <| by
      rw [Real.dist_eq, sub_zero, abs_of_pos P.hx₁]
      linarith [hx_sm, min_le_left (r / 2) (1 / 5), half_lt_self hr]
  obtain ⟨R₁, R₂, h1, h2, h3, h4, _, _, _, hf1, hf12, hthree, hone⟩ :=
    P.overlap_collinear_one_or_three_of_eval_pos hx12 ⟨zero_lt_one, h1_max⟩ hk1
  exact ⟨hx12, h1_max, hk1, R₁, R₂, h1, h2, h3, h4, hf1, hf12, hthree, hone⟩
/-- **Concrete Overlapped Energetically & Linearly Stable RE Witness**
(line 732, `\label{fig:1DB_Colinear_Stable}`). -/
theorem exists_overlapped_collinear_stable_re :
    let P := PointMassDumbbell.ofRatios (1 / 2) (8 / 1000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let L := Real.sqrt (7 / 10)
    ∃ r₁ r₂ r₃ : ℝ, r₁ ∈ Ioo 0 P.x₂ ∧ r₂ ∈ Ioo (72 / 100) (73 / 100) ∧ r₃ ∈ Ioo 0 P.x₂ ∧
      r₁ < r₂ ∧ r₂ < r₃ ∧ (P.x₂ - P.x₁) / 2 < r₂ ∧
      {r ∈ Ioo 0 P.x₂ | L ^ 2 = P.collinearAngMomSq1DB r} = {r₁, r₂, r₃} ∧
      P.cyclicLagrangian1DB.IsRelativeEquilibrium P.collisionFreeSet1DB L ![r₂, 0]
        (L / (r₂ ^ 2 + P.moi)) ∧
      Optimization.IsStrictLocalMinOn (P.cyclicLagrangian1DB.amendedPotential L)
        P.collisionFreeSet1DB ![r₂, 0] ∧
      let H := coordHessian (P.cyclicLagrangian1DB.amendedPotential L) ![r₂, 0]
      ∃ ω₁ ω₂ : ℝ, 0 < ω₁ ∧ ω₁ < ω₂ ∧
        ∀ z : ℂ, aeval z (linearizedMatrix1DB P.moi r₂ L (H 0 0) (H 0 1) (H 1 1)).charpoly = 0 ↔
          z = Complex.I * ω₁ ∨ z = -(Complex.I * ω₁) ∨
            z = Complex.I * ω₂ ∨ z = -(Complex.I * ω₂) := by
  intro P L
  obtain ⟨R₁, R₂, _, _, _, _, _, hd_pos, hmono, _, _, hthree, _⟩ :=
    P.overlap_collinear_one_or_three_of_eval_pos (by norm_num [P]) ⟨zero_lt_one, by
      rw [PointMassDumbbell.overlapMaxCoord, lt_sub_iff_add_lt,
        ← Real.sqrt_sq (by norm_num [P] : (0 : ℝ) ≤ 1 + P.x₁)]
      exact Real.sqrt_lt_sqrt (by norm_num [P]) (by norm_num [P])⟩
      (by rw [P.overlapDerivPoly_eval]; norm_num [P])
  have hRa : (45 / 17 : ℝ) ∈ Ioo R₁ R₂ := (hd_pos _ (by norm_num)).1 <| by
    rw [P.deriv_overlapAngMomSq1DB (by norm_num), P.overlapDerivPoly_eval]; norm_num [P]
  have hRb : (365 / 131 : ℝ) ∈ Ioo R₁ R₂ := (hd_pos _ (by norm_num)).1 <| by
    rw [P.deriv_overlapAngMomSq1DB (by norm_num), P.overlapDerivPoly_eval]; norm_num [P]
  have hfRa : P.overlapAngMomSq1DB (45 / 17) < 7 / 10 := by
    rw [P.overlapAngMomSq1DB_eq_factored (by norm_num)]; norm_num [P]
  have hfRb : 7 / 10 < P.overlapAngMomSq1DB (365 / 131) := by
    rw [P.overlapAngMomSq1DB_eq_factored (by norm_num)]; norm_num [P]
  have hL2 : L ^ 2 = 7 / 10 := Real.sq_sqrt (by norm_num)
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hr12, hr23, hset, _, hsl₂, _⟩ := hthree L
    (Real.sqrt_pos.2 (by norm_num)) (hL2 ▸ ⟨(hmono (left_mem_Icc.2 (hRa.1.trans hRa.2).le)
      (Ioo_subset_Icc_self hRa) hRa.1).trans hfRa, hfRb.trans (hmono (Ioo_subset_Icc_self hRb)
        (right_mem_Icc.2 (hRa.1.trans hRa.2).le) hRb.2)⟩)
  have hr₂_re : L ^ 2 = P.collinearAngMomSq1DB r₂ := ((Set.ext_iff.1 hset r₂).2 (.inr (.inl rfl))).2
  have hRp : 0 < P.overlapCoord r₂ := div_pos hr₂.1 (sub_pos.2 hr₂.2)
  have hrc := P.overlapRadius_overlapCoord hr₂
  have hRm : P.overlapCoord r₂ ∈ Icc R₁ R₂ := Ioo_subset_Icc_self <| (hd_pos _ hRp).1
    (by rw [P.deriv_overlapAngMomSq1DB_eq_deriv_collinear hRp, hrc]
        exact mul_pos hsl₂ (by have := P.hx₂; positivity))
  have hfR : P.overlapAngMomSq1DB (P.overlapCoord r₂) = 7 / 10 := by
    rw [PointMassDumbbell.overlapAngMomSq1DB, hrc, ← hr₂_re, hL2]
  have hbd : r₂ ∈ Ioo (72 / 100) (73 / 100) :=
    ⟨(show (72 / 100 : ℝ) = P.overlapRadius (45 / 17) by
        norm_num [PointMassDumbbell.overlapRadius, P]).trans_lt <| hrc ▸
      P.strictMonoOn_overlapRadius (by norm_num) hRp
        ((hmono.lt_iff_lt (Ioo_subset_Icc_self hRa) hRm).1 (hfR ▸ hfRa)),
    (hrc ▸ P.strictMonoOn_overlapRadius hRp (by norm_num)
      ((hmono.lt_iff_lt hRm (Ioo_subset_Icc_self hRb)).1 (hfR ▸ hfRb))).trans_eq <| by
      norm_num [PointMassDumbbell.overlapRadius, P]⟩
  have hgt : (P.x₂ - P.x₁) / 2 < r₂ :=
    (show (P.x₂ - P.x₁) / 2 < 72 / 100 by norm_num [P]).trans hbd.1
  exact ⟨r₁, r₂, r₃, hr₁, hbd, hr₃, hr12, hr23, hgt, hset,
    (P.isRelativeEquilibrium_collinear_iff L r₂ _).2 ⟨hr₂.1, hr₂.2.ne, rfl, hr₂_re⟩,
    (P.collinear_energetic_stability_of_slope_pos hr₂.1 hr₂.2.ne hgt hr₂_re hsl₂).2.1,
    (P.collinear_energetic_iff_linear_stability hr₂.1 hr₂.2.ne hgt
      (Real.sqrt_pos.2 (by norm_num)).ne' hr₂_re).2.2.1 hsl₂⟩
end Papers.arxiv_2307_01935
