module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.SpiderCharts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# 2-Leg Corner Coordinate Charts on `SpiderConfiguration` (`arXiv:2301.09314v1`)

This module constructs the explicit $C^\infty$ algebraic 2-leg corner chart `cornerLeg12Chart`
around transverse corner points of `SpiderConfiguration`, together with its ambient $C^\infty$
inverse formula, Jacobian determinant sign at interior configurations, and interior-point density
in every chart target.

## Main declarations

- `Papers.arxiv_2301_09314.cornerAmb`, `Papers.arxiv_2301_09314.cornerLeg12Chart`: algebraic
  $C^\infty$ 2-leg corner chart with source/target/forward equations and ambient inverse
  smoothness, determinant sign, and interior-density theorems.

## Source correspondence

- Section 2.5 (`Spider3Leg_Jan12.tex`, lines 226–265): local smooth manifold charts on the 3-leg
  spider configuration space $\mathcal{C}$ at transverse corner points.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace ContDiff

namespace Papers.arxiv_2301_09314

section CornerCharts

private lemma plane_inner_eq (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_planeBasisVec0 : ‖planeBasisVec0‖ = 1 := by
  have hsq : ‖planeBasisVec0‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, plane_inner_eq]; simp
  nlinarith [norm_nonneg planeBasisVec0]

private lemma norm_planeBasisVec1 : ‖planeBasisVec1‖ = 1 := by
  have hsq : ‖planeBasisVec1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, plane_inner_eq]; simp
  nlinarith [norm_nonneg planeBasisVec1]

private lemma plane_eq_coord_smul (v : Plane) :
    v = v 0 • planeBasisVec0 + v 1 • planeBasisVec1 := by
  ext i
  fin_cases i <;> simp

private lemma planarCross_eq_proj (u v : Plane) :
    EuclideanGeometry.planarCross u v = proj0CLM u * proj1CLM v - proj1CLM u * proj0CLM v := by
  simp [EuclideanGeometry.planarCross_def]

private lemma continuous_planarCross {α : Type*} [TopologicalSpace α] {f g : α → Plane}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ EuclideanGeometry.planarCross (f x) (g x) := by
  have h : (fun x ↦ EuclideanGeometry.planarCross (f x) (g x)) =
      fun x ↦ proj0CLM (f x) * proj1CLM (g x) - proj1CLM (f x) * proj0CLM (g x) :=
    funext fun x ↦ planarCross_eq_proj (f x) (g x)
  rw [h]
  fun_prop

private lemma continuous_circleArcPoint (A u : Plane) (a : ℝ) :
    Continuous (circleArcPoint A u a) := by
  have h : circleArcPoint A u a =
      fun y : ℝ ↦ A + Real.sqrt (a ^ 2 - y ^ 2) • u + y • EuclideanGeometry.rot90 u :=
    funext fun y ↦ circleArcPoint_def A u a y
  rw [h]
  fun_prop

private lemma continuousOn_circleInter_center {c₁ : Plane} (r₁ r₂ s : ℝ) {X : Plane → Plane}
    {U : Set Plane} (hcX : ContinuousOn X U) (hne : ∀ y ∈ U, c₁ ≠ X y) :
    ContinuousOn (fun z ↦ circleInterSigned c₁ (X z) r₁ r₂ s) U :=
  (continuousOn_circleInterSigned r₁ r₂ s).comp (continuousOn_const.prodMk hcX)
    fun y hy ↦ hne y hy

private lemma contDiffAt_circleInter_center {c₁ : Plane} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (s : ℝ) {X : Plane → Plane} {y : Plane} (hcX : ContDiffAt ℝ ∞ X y)
    (hlo : |r₁ - r₂| < dist (X y) c₁) (hhi : dist (X y) c₁ < r₁ + r₂) :
    ContDiffAt ℝ ∞ (fun z ↦ circleInterSigned c₁ (X z) r₁ r₂ s) y := by
  rw [dist_comm] at hlo hhi
  exact (contDiffAt_circleInterSigned hr₁ hr₂ s hlo hhi).comp y (contDiffAt_const.prodMk hcX)

private lemma corner_dense_interior (A B u₁ u₂ : Plane) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hne₁ : a₁ ≠ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (σ₁₂ flip : Bool) (y : Plane) {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ z ∈ Metric.ball y δ, |orientReflect flip z 0| < a₁ ∧
      |orientReflect flip z 1| < a₂ ∧
      |b₁ - b₂| < dist (cornerP A u₁ a₁ flip z) (cornerQ B u₂ a₂ flip z) ∧
      dist (cornerP A u₁ a₁ flip z) (cornerQ B u₂ a₂ flip z) < b₁ + b₂) :
    ∃ y' ∈ Metric.ball y δ,
      EuclideanGeometry.planarCross
        (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y' - A)
        (cornerP A u₁ a₁ flip y' - A) ≠ 0 ∧
      EuclideanGeometry.planarCross
        (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y' - B)
        (cornerQ B u₂ a₂ flip y' - B) ≠ 0 := by
  have hQne : ∃ ystar ∈ Metric.ball y (δ / 2), cornerQ B u₂ a₂ flip ystar ≠ A := by
    by_cases h0 : cornerQ B u₂ a₂ flip y = A
    · refine ⟨y + (δ / 4) • planeBasisVec1, ?_, fun h1 ↦ ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          norm_planeBasisVec1, mul_one, abs_of_pos (by positivity)]
        linarith
      · have h1' : circleArcPoint B u₂ a₂ (orientReflect flip (y + (δ / 4) • planeBasisVec1) 1) =
            circleArcPoint B u₂ a₂ (orientReflect flip y 1) := by
          simpa only [cornerQ_def] using h1.trans h0.symm
        have hinj := circleArcPoint_injective hu₂ a₂ h1'
        simp only [orientReflect_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          planeBasisVec1_apply, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one] at hinj
        have hzero : signBool flip * (δ / 4) = 0 := by linarith
        rcases mul_eq_zero.mp hzero with hs | hd
        · exact signBool_ne_zero flip hs
        · linarith
    · exact ⟨y, Metric.mem_ball_self (half_pos hδ), h0⟩
  obtain ⟨ystar, hystar_b, hQstar_ne⟩ := hQne
  set Qstar := cornerQ B u₂ a₂ flip ystar
  let yi : Fin 9 → Plane := fun i ↦ ystar + (((i : ℝ) - 4) * (δ / 16)) • planeBasisVec0
  have hyi_ball : ∀ i : Fin 9, yi i ∈ Metric.ball y δ := by
    intro i
    have hi_le : |((i : ℝ) - 4) * (δ / 16)| ≤ δ / 4 := by
      have hi1 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hi2 : (i : ℝ) ≤ 8 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
      have hi3 : |(i : ℝ) - 4| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_pos (by positivity : 0 < δ / 16)]
      nlinarith
    have hd1 : dist (yi i) ystar ≤ δ / 4 := by
      rw [dist_eq_norm, show yi i - ystar = (((i : ℝ) - 4) * (δ / 16)) • planeBasisVec0 by
        simp [yi], norm_smul, Real.norm_eq_abs, norm_planeBasisVec0, mul_one]
      exact hi_le
    have hd2 : dist ystar y < δ / 2 := Metric.mem_ball.mp hystar_b
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle (yi i) ystar y) (by linarith))
  let Pi : Fin 9 → Plane := fun i ↦ cornerP A u₁ a₁ flip (yi i)
  let Xi : Fin 9 → Plane := fun i ↦ cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip (yi i)
  have hQ_const : ∀ i : Fin 9, cornerQ B u₂ a₂ flip (yi i) = Qstar := by
    intro i
    simp [Qstar, cornerQ_def, yi]
  have hPi_inj : Function.Injective Pi := by
    intro i j hij
    have hij' : circleArcPoint A u₁ a₁ (orientReflect flip (yi i) 0) =
        circleArcPoint A u₁ a₁ (orientReflect flip (yi j) 0) := by
      simpa only [Pi, cornerP_def] using hij
    have heq := circleArcPoint_injective hu₁ a₁ hij'
    simp only [orientReflect_apply_zero, yi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planeBasisVec0_apply, ↓reduceIte, mul_one] at heq
    have hcast : (i : ℝ) = (j : ℝ) := by
      have h0 : ((i : ℝ) - (j : ℝ)) * (δ / 16) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (by positivity))
    exact Fin.ext (Nat.cast_injective hcast)
  let X1a := EuclideanGeometry.circleInterPos A Qstar |a₁ - b₁| b₂
  let X1b := EuclideanGeometry.circleInterNeg A Qstar |a₁ - b₁| b₂
  let X2a := EuclideanGeometry.circleInterPos A Qstar (a₁ + b₁) b₂
  let X2b := EuclideanGeometry.circleInterNeg A Qstar (a₁ + b₁) b₂
  let f1 : Plane → Plane := fun X ↦ A + (a₁ / (a₁ - b₁)) • (X - A)
  let f2 : Plane → Plane := fun X ↦ A + (a₁ / (a₁ + b₁)) • (X - A)
  let uQ := a₂⁻¹ • (Qstar - B)
  let Y1 := Qstar + b₂ • uQ
  let Y2 := Qstar + (-b₂) • uQ
  let bad : Fin 8 → Plane := fun k ↦
    match k with
    | 0 => f1 X1a
    | 1 => f1 X1b
    | 2 => f2 X2a
    | 3 => f2 X2b
    | 4 => EuclideanGeometry.circleInterPos A Y1 a₁ b₁
    | 5 => EuclideanGeometry.circleInterNeg A Y1 a₁ b₁
    | 6 => EuclideanGeometry.circleInterPos A Y2 a₁ b₁
    | 7 => EuclideanGeometry.circleInterNeg A Y2 a₁ b₁
  have hex : ∃ i : Fin 9, ∀ k : Fin 8, Pi i ≠ bad k := by
    by_contra hall
    push Not at hall
    choose k hk using hall
    have hk_inj : Function.Injective k := fun i j hij ↦
      hPi_inj ((hk i).trans ((congrArg bad hij).trans (hk j).symm))
    have hc := Fintype.card_le_of_injective k hk_inj
    simp at hc
  obtain ⟨i, hiS⟩ := hex
  have hyi_b := hball (yi i) (hyi_ball i)
  have hQ_i : Qstar = cornerQ B u₂ a₂ flip (yi i) := (hQ_const i).symm
  have hPQl : |b₁ - b₂| < dist (Pi i) Qstar := by
    rw [← hQ_const i]; exact hyi_b.2.2.1
  have hPQh : dist (Pi i) Qstar < b₁ + b₂ := by
    rw [← hQ_const i]; exact hyi_b.2.2.2
  have hPQ_ne : Pi i ≠ Qstar := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hPQl)
  have hPA : dist (Pi i) A = a₁ := by
    dsimp only [Pi]; rw [cornerP_def]
    exact dist_circleArcPoint hu₁ ha₁ hyi_b.1.le
  have hQB : dist Qstar B = a₂ := by
    rw [hQ_i, cornerQ_def]
    exact dist_circleArcPoint hu₂ ha₂ hyi_b.2.1.le
  have hXP : dist (Xi i) (Pi i) = b₁ := by
    dsimp only [Xi, Pi]
    rw [cornerProj_def, hQ_const i]
    exact dist_circleInterSigned_left hPQ_ne hb₁.le hb₂.le hPQl.le hPQh.le
  have hXQ : dist (Xi i) Qstar = b₂ := by
    dsimp only [Xi]
    rw [cornerProj_def, hQ_const i]
    exact dist_circleInterSigned_right hPQ_ne hb₁.le hb₂.le hPQl.le hPQh.le
  refine ⟨yi i, hyi_ball i, ?_, ?_⟩
  · intro hcr1
    have hbnd := boundary_of_planarCross_eq_zero hPA hXP hcr1
    have hAQ : A ≠ Qstar := hQstar_ne.symm
    obtain ⟨-, hPA_eq, hdirs⟩ := fold_unit_dir_of_boundary ha₁ hb₁ hPA hXP hbnd
    have hPA_id : Pi i - A = a₁ • (a₁⁻¹ • (Pi i - A)) := by
      rw [smul_smul, mul_inv_cancel₀ ha₁.ne', one_smul]
    rcases hbnd with hXA | hXA
    · have hPi_eq : Pi i = f1 (Xi i) := by
        rcases hdirs with ⟨habs, -⟩ | ⟨_, hXP_eq⟩
        · exfalso; rw [hXA] at habs
          have : (a₁ - b₁) ^ 2 = (a₁ + b₁) ^ 2 := by rw [← sq_abs, habs]
          nlinarith
        · have hXA_vec : Xi i - A = (a₁ - b₁) • (a₁⁻¹ • (Pi i - A)) := by
            calc
              Xi i - A = (Xi i - Pi i) + (Pi i - A) := by abel
              _ = (-b₁) • (a₁⁻¹ • (Pi i - A)) + a₁ • (a₁⁻¹ • (Pi i - A)) :=
                congrArg₂ (· + ·) hXP_eq hPA_id
              _ = _ := by module
          dsimp only [f1]
          rw [hXA_vec, smul_smul, smul_smul,
            show a₁ / (a₁ - b₁) * (a₁ - b₁) * a₁⁻¹ = 1 from by
              field_simp [sub_ne_zero.mpr hne₁, ha₁.ne'],
            one_smul]
          abel
      rcases EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq hAQ hXA hXQ with
          h | h
      · exact hiS 0 (hPi_eq.trans (congrArg f1 h))
      · exact hiS 1 (hPi_eq.trans (congrArg f1 h))
    · have hPi_eq : Pi i = f2 (Xi i) := by
        rcases hdirs with ⟨_, hXP_eq⟩ | ⟨habs, -⟩
        · have hXA_vec : Xi i - A = (a₁ + b₁) • (a₁⁻¹ • (Pi i - A)) := by
            calc
              Xi i - A = (Xi i - Pi i) + (Pi i - A) := by abel
              _ = b₁ • (a₁⁻¹ • (Pi i - A)) + a₁ • (a₁⁻¹ • (Pi i - A)) :=
                congrArg₂ (· + ·) hXP_eq hPA_id
              _ = _ := by module
          dsimp only [f2]
          rw [hXA_vec, smul_smul, smul_smul,
            show a₁ / (a₁ + b₁) * (a₁ + b₁) * a₁⁻¹ = 1 from by
              field_simp [(by linarith : a₁ + b₁ ≠ 0), ha₁.ne'],
            one_smul]
          abel
        · exfalso; rw [hXA] at habs
          have : (a₁ - b₁) ^ 2 = (a₁ + b₁) ^ 2 := by rw [← sq_abs, ← habs]
          nlinarith
      rcases EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq hAQ hXA hXQ with
          h | h
      · exact hiS 2 (hPi_eq.trans (congrArg f2 h))
      · exact hiS 3 (hPi_eq.trans (congrArg f2 h))
  · intro hcr2
    rw [hQ_const i] at hcr2
    have hbnd := boundary_of_planarCross_eq_zero hQB hXQ hcr2
    obtain ⟨-, -, hdirs⟩ := fold_unit_dir_of_boundary ha₂ hb₂ hQB hXQ hbnd
    have hAX : A ≠ Xi i := by
      intro heq
      rw [← heq, dist_comm] at hXP
      exact hne₁ (hPA.symm.trans hXP)
    have hPX : dist (Pi i) (Xi i) = b₁ := by rw [dist_comm]; exact hXP
    rcases hdirs with ⟨_, hXQ_eq⟩ | ⟨_, hXQ_eq⟩
    · have hXY1 : Xi i = Y1 := by
        calc
          Xi i = Qstar + (Xi i - Qstar) := by abel
          _ = Y1 := by rw [hXQ_eq]
      rw [hXY1] at hAX hPX
      rcases EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq hAX hPA hPX with
          h | h
      · exact hiS 4 h
      · exact hiS 5 h
    · have hXY2 : Xi i = Y2 := by
        calc
          Xi i = Qstar + (Xi i - Qstar) := by abel
          _ = Y2 := by rw [hXQ_eq]
      rw [hXY2] at hAX hPX
      rcases EuclideanGeometry.eq_circleInterPos_or_circleInterNeg_of_dist_eq hAX hPA hPX with
          h | h
      · exact hiS 6 h
      · exact hiS 7 h

private lemma coord0_basis_combo (x y : ℝ) :
    (x • planeBasisVec0 + y • planeBasisVec1) 0 = x := by
  simp

private lemma coord1_basis_combo (x y : ℝ) :
    (x • planeBasisVec0 + y • planeBasisVec1) 1 = y := by
  simp

/-- Ambient 4-tuple inverse of `cornerLeg12Chart`. -/
noncomputable def cornerAmb (A B C u₁ u₂ : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (σ₁₂ s₃ : Bool) (y : Plane) : Plane × Plane × Plane × Plane :=
  let flip := xor σ₁₂ s₃
  let P := cornerP A u₁ a₁ flip y
  let Q := cornerQ B u₂ a₂ flip y
  let X := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y
  (X, P, Q, circleInterSigned C X a₃ b₃ (signBool s₃))

theorem cornerAmb_def (A B C u₁ u₂ : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (σ₁₂ s₃ : Bool)
    (y : Plane) :
    cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃ y =
      let flip := xor σ₁₂ s₃
      let P := cornerP A u₁ a₁ flip y
      let Q := cornerQ B u₂ a₂ flip y
      let X := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y
      (X, P, Q, circleInterSigned C X a₃ b₃ (signBool s₃)) := by
  rfl

/-- Target coordinate domain of `cornerLeg12Chart`. -/
noncomputable def cornerTarget (A B C u₁ u₂ : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (σ₁₂ s₃ : Bool) : Set Plane :=
  let flip := xor σ₁₂ s₃
  { y | |orientReflect flip y 0| < a₁ ∧ |orientReflect flip y 1| < a₂ ∧
        |b₁ - b₂| < dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) ∧
        dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) < b₁ + b₂ ∧
        |a₃ - b₃| < dist (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y) C ∧
        dist (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y) C < a₃ + b₃ }

/-- Source domain of `cornerLeg12Chart`. -/
def cornerSource (A B C u₁ u₂ : Plane) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ)
    (σ₁₂ s₃ : Bool) : Set (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :=
  { c | 0 < ⟪c.P - A, u₁⟫ ∧ 0 < ⟪c.Q - B, u₂⟫ ∧
        |b₁ - b₂| < dist c.P c.Q ∧ dist c.P c.Q < b₁ + b₂ ∧
        0 < signBool σ₁₂ * EuclideanGeometry.planarCross (c.Q - c.P) (c.X - c.P) ∧
        0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) }

theorem cornerAmb_mem (A B C u₁ u₂ : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (σ₁₂ s₃ : Bool) {y : Plane}
    (hy : y ∈ cornerTarget A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃) :
    let flip := xor σ₁₂ s₃
    let P := cornerP A u₁ a₁ flip y
    let Q := cornerQ B u₂ a₂ flip y
    let X := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y
    dist P A = a₁ ∧ dist X P = b₁ ∧
    dist Q B = a₂ ∧ dist X Q = b₂ ∧
    dist (circleInterSigned C X a₃ b₃ (signBool s₃)) C = a₃ ∧
    dist X (circleInterSigned C X a₃ b₃ (signBool s₃)) = b₃ := by
  simp only [cornerTarget, Set.mem_ofPred_eq] at hy
  rcases hy with ⟨hy0, hy1, hPQl, hPQh, h3l, h3h⟩
  have hPQ := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hPQl)
  rw [dist_comm _ C] at h3l h3h
  have hC := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) h3l)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [cornerP_def] using dist_circleArcPoint hu₁ ha₁ hy0.le
  · simpa only [cornerProj_def] using
      dist_circleInterSigned_left hPQ hb₁.le hb₂.le hPQl.le hPQh.le
  · simpa only [cornerQ_def] using dist_circleArcPoint hu₂ ha₂ hy1.le
  · simpa only [cornerProj_def] using
      dist_circleInterSigned_right hPQ hb₁.le hb₂.le hPQl.le hPQh.le
  · exact dist_circleInterSigned_left hC ha₃ hb₃ h3l.le h3h.le
  · rw [dist_comm]; exact dist_circleInterSigned_right hC ha₃ hb₃ h3l.le h3h.le

/-- Explicit inverse map of `cornerLeg12Chart`. -/
noncomputable def cornerLeg12ChartInv (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] (y : Plane) :
    SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ := by
  classical
  exact if hy : y ∈ cornerTarget A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃ then
    let flip := xor σ₁₂ s₃
    let P := cornerP A u₁ a₁ flip y
    let Q := cornerQ B u₂ a₂ flip y
    let X := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y
    have h := cornerAmb_mem A B C u₁ u₂ ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ hu₁ hu₂ σ₁₂ s₃ hy
    ⟨X, P, Q, circleInterSigned C X a₃ b₃ (signBool s₃),
      h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  else Classical.arbitrary _

theorem cornerLeg12ChartInv_toProd_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ cornerTarget A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃) :
    (cornerLeg12ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ y).toProd =
      cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃ y := by
  simp only [cornerLeg12ChartInv, dite_eq_left hy, SpiderConfiguration.toProd_def, cornerAmb_def]

theorem cornerLeg12ChartInv_X_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ cornerTarget A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃) :
    (cornerLeg12ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ y).X =
      cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ (xor σ₁₂ s₃) y := by
  simp only [cornerLeg12ChartInv, dite_eq_left hy]

theorem cornerLeg12ChartInv_P_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ cornerTarget A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃) :
    (cornerLeg12ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ y).P =
      cornerP A u₁ a₁ (xor σ₁₂ s₃) y := by
  simp only [cornerLeg12ChartInv, dite_eq_left hy]

theorem cornerLeg12ChartInv_Q_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ cornerTarget A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃) :
    (cornerLeg12ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ y).Q =
      cornerQ B u₂ a₂ (xor σ₁₂ s₃) y := by
  simp only [cornerLeg12ChartInv, dite_eq_left hy]

theorem cornerLeg12ChartInv_R_of_mem (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ cornerTarget A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃) :
    (cornerLeg12ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ y).R =
      circleInterSigned C (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ (xor σ₁₂ s₃) y)
        a₃ b₃ (signBool s₃) := by
  simp only [cornerLeg12ChartInv, dite_eq_left hy]

/-- Algebraic $C^\infty$ 2-leg corner chart around a transverse corner configuration on legs 1 and
2. -/
noncomputable def cornerLeg12Chart (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    OpenPartialHomeomorph (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) Plane :=
  let flip := xor σ₁₂ s₃
  let amb := cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃
  let target := cornerTarget A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃
  let source := cornerSource A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃
  have hX : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦ c.X) := by
    simp only [← spiderProj_def]
    exact continuous_spiderProj
  have hPcont : Continuous (cornerP A u₁ a₁ flip) := by
    have heq : cornerP A u₁ a₁ flip =
        circleArcPoint A u₁ a₁ ∘ (proj0CLM.comp (orientReflectCLM flip)) :=
      funext fun y ↦ by simp [cornerP_def]
    rw [heq]
    exact (continuous_circleArcPoint A u₁ a₁).comp
      (proj0CLM.comp (orientReflectCLM flip)).continuous
  have hQcont : Continuous (cornerQ B u₂ a₂ flip) := by
    have heq : cornerQ B u₂ a₂ flip =
        circleArcPoint B u₂ a₂ ∘ (proj1CLM.comp (orientReflectCLM flip)) :=
      funext fun y ↦ by simp [cornerQ_def]
    rw [heq]
    exact (continuous_circleArcPoint B u₂ a₂).comp
      (proj1CLM.comp (orientReflectCLM flip)).continuous
  let U₂ : Set Plane := { y | |orientReflect flip y 0| < a₁ ∧ |orientReflect flip y 1| < a₂ ∧
    |b₁ - b₂| < dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) ∧
    dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) < b₁ + b₂ }
  have hU₂ : IsOpen U₂ := by
    have hc0 : Continuous (fun y : Plane ↦ |orientReflect flip y 0|) := by
      simpa only [← proj0CLM_apply, ← orientReflectCLM_apply,
        ← ContinuousLinearMap.comp_apply] using
        (proj0CLM.comp (orientReflectCLM flip)).continuous.abs
    have hc1 : Continuous (fun y : Plane ↦ |orientReflect flip y 1|) := by
      simpa only [← proj1CLM_apply, ← orientReflectCLM_apply,
        ← ContinuousLinearMap.comp_apply] using
        (proj1CLM.comp (orientReflectCLM flip)).continuous.abs
    have h0 : IsOpen { y : Plane | |orientReflect flip y 0| < a₁ } :=
      isOpen_lt hc0 continuous_const
    have h1 : IsOpen { y : Plane | |orientReflect flip y 1| < a₂ } :=
      isOpen_lt hc1 continuous_const
    have hl : IsOpen { y : Plane |
        |b₁ - b₂| < dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) } :=
      isOpen_lt continuous_const (hPcont.dist hQcont)
    have hh : IsOpen { y : Plane |
        dist (cornerP A u₁ a₁ flip y) (cornerQ B u₂ a₂ flip y) < b₁ + b₂ } :=
      isOpen_lt (hPcont.dist hQcont) continuous_const
    simpa only [U₂, Set.ofPred_and, Set.inter_assoc] using h0.inter (h1.inter (hl.inter hh))
  have hXcont : ContinuousOn (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) U₂ := by
    have heq : cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip =
        (fun p : Plane × Plane ↦ circleInterSigned p.1 p.2 b₁ b₂ (signBool σ₁₂)) ∘
          fun y ↦ (cornerP A u₁ a₁ flip y, cornerQ B u₂ a₂ flip y) :=
      funext fun y ↦ by simp [cornerProj_def]
    rw [heq]
    exact (continuousOn_circleInterSigned b₁ b₂ _).comp
      (hPcont.continuousOn.prodMk hQcont.continuousOn) fun _ hy ↦ by
        simp only [U₂, Set.mem_ofPred_eq] at hy
        exact dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hy.2.2.1)
  have htarget : IsOpen target := by
    have ht_eq : target = U₂ ∩
        (fun y ↦ dist (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y) C) ⁻¹'
          Ioo |a₃ - b₃| (a₃ + b₃) := by
      ext y
      dsimp only [flip]
      simp only [target, cornerTarget, U₂, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_Ioo]
      tauto
    rw [ht_eq]
    exact (continuous_dist.comp_continuousOn
      (hXcont.prodMk continuousOn_const)).isOpen_inter_preimage hU₂ isOpen_Ioo
  have hsource : IsOpen source := by
    have hc0 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        ⟪c.P - A, u₁⟫) := (continuous_spiderP.sub continuous_const).inner continuous_const
    have hc1 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        ⟪c.Q - B, u₂⟫) := (continuous_spiderQ.sub continuous_const).inner continuous_const
    have h0 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ | 0 < ⟪c.P - A, u₁⟫ } :=
      isOpen_lt continuous_const hc0
    have h1 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ | 0 < ⟪c.Q - B, u₂⟫ } :=
      isOpen_lt continuous_const hc1
    have hPQ1 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        |b₁ - b₂| < dist c.P c.Q } :=
      isOpen_lt continuous_const (continuous_spiderP.dist continuous_spiderQ)
    have hPQ2 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        dist c.P c.Q < b₁ + b₂ } :=
      isOpen_lt (continuous_spiderP.dist continuous_spiderQ) continuous_const
    have h12 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        0 < signBool σ₁₂ * EuclideanGeometry.planarCross (c.Q - c.P) (c.X - c.P) } :=
      isOpen_lt continuous_const (continuous_const.mul
        (continuous_planarCross (continuous_spiderQ.sub continuous_spiderP)
          (hX.sub continuous_spiderP)))
    have h3 : IsOpen { c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ |
        0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) } :=
      isOpen_lt continuous_const (continuous_const.mul
        (continuous_planarCross (hX.sub continuous_const)
          (continuous_spiderR.sub continuous_const)))
    simpa only [source, cornerSource, Set.ofPred_and, Set.inter_assoc] using
      h0.inter (h1.inter (hPQ1.inter (hPQ2.inter (h12.inter h3))))
  have htoFun : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
      orientReflect flip (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
        ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)) := by
    have hc0 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        ⟪c.P - A, EuclideanGeometry.rot90 u₁⟫) :=
      (continuous_spiderP.sub continuous_const).inner continuous_const
    have hc1 : Continuous (fun c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃ ↦
        ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫) :=
      (continuous_spiderQ.sub continuous_const).inner continuous_const
    have hrf : Continuous (fun y : Plane ↦ orientReflect flip y) := by
      rw [show (fun y ↦ orientReflect flip y) = orientReflectCLM flip from
        funext fun y ↦ (orientReflectCLM_apply flip y).symm]
      exact (orientReflectCLM flip).continuous
    exact hrf.comp ((hc0.smul continuous_const).add (hc1.smul continuous_const))
  have ht_sub : target ⊆ U₂ := fun _ hy ↦ ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1⟩
  have hamb_cont : ContinuousOn amb target :=
    (hXcont.mono ht_sub).prodMk (hPcont.continuousOn.prodMk (hQcont.continuousOn.prodMk
      (continuousOn_circleInter_center a₃ b₃ _ (hXcont.mono ht_sub) fun y hy ↦
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm _ C ▸ hy.2.2.2.2.1)))))
  have hmap_coords : ∀ c ∈ source,
      |⟪c.P - A, EuclideanGeometry.rot90 u₁⟫| < a₁ ∧
      |⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫| < a₂ := by
    rintro c ⟨hc0, hc1, -⟩
    have hPsq := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu₁ (c.P - A)
    rw [← dist_eq_norm, c.dist_P_A] at hPsq
    have hQsq := EuclideanGeometry.norm_sq_eq_inner_sq_add_inner_rot90_sq hu₂ (c.Q - B)
    rw [← dist_eq_norm, c.dist_Q_B] at hQsq
    have h0sq : ⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ ^ 2 < a₁ ^ 2 := by
      nlinarith [sq_pos_of_pos hc0]
    have h1sq : ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ ^ 2 < a₂ ^ 2 := by
      nlinarith [sq_pos_of_pos hc1]
    exact ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩⟩
  have hPQX : ∀ c ∈ source,
      let y := orientReflect flip (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
        ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)
      cornerP A u₁ a₁ flip y = c.P ∧ cornerQ B u₂ a₂ flip y = c.Q ∧
        cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y = c.X ∧ y ∈ target := by
    intro c hc
    obtain ⟨h0, h1⟩ := hmap_coords c hc
    have hPeq : cornerP A u₁ a₁ flip (orientReflect flip
        (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)) = c.P := by
      simp only [cornerP_def, orientReflect_orientReflect, coord0_basis_combo]
      exact (eq_circleArcPoint_of_dist_eq hu₁ c.dist_P_A hc.1).symm
    have hQeq : cornerQ B u₂ a₂ flip (orientReflect flip
        (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)) = c.Q := by
      simp only [cornerQ_def, orientReflect_orientReflect, coord1_basis_combo]
      exact (eq_circleArcPoint_of_dist_eq hu₂ c.dist_Q_B hc.2.1).symm
    have hPQ : c.P ≠ c.Q := dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) hc.2.2.1)
    have hXeq : cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip (orientReflect flip
        (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)) = c.X := by
      simp only [cornerProj_def, hPeq, hQeq]
      exact (eq_circleInterSigned_of_dist_eq hPQ c.dist_X_P c.dist_X_Q hc.2.2.2.2.1).symm
    have h3 := annulus_strict_of_planarCross_ne_zero c.dist_R_C c.dist_X_R fun hz ↦ by
      have h := hc.2.2.2.2.2; rw [hz, mul_zero] at h; exact lt_irrefl 0 h
    refine ⟨hPeq, hQeq, hXeq, ?_⟩
    dsimp only [flip] at hPeq hQeq hXeq h0 h1 ⊢
    simp only [target, cornerTarget, Set.mem_ofPred_eq, orientReflect_orientReflect,
      coord0_basis_combo, coord1_basis_combo, hPeq, hQeq, hXeq]
    exact ⟨h0, h1, hc.2.2.1, hc.2.2.2.1, h3.1, h3.2⟩
  { toFun := fun c ↦ orientReflect flip
      (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
        ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)
    invFun := cornerLeg12ChartInv A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃
    source := source
    target := target
    map_source' := fun c hc ↦ (hPQX c hc).2.2.2
    map_target' := by
      intro y hy
      have hy' := hy
      simp only [target, cornerTarget, Set.mem_ofPred_eq] at hy'
      rcases hy' with ⟨hy0, hy1, hPQl, hPQh, h3l, h3h⟩
      rw [dist_comm _ C] at h3l h3h
      simp only [source, cornerSource, Set.mem_ofPred_eq,
        cornerLeg12ChartInv_X_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy,
        cornerLeg12ChartInv_P_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy,
        cornerLeg12ChartInv_Q_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy,
        cornerLeg12ChartInv_R_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy]
      have hPu : 0 < ⟪cornerP A u₁ a₁ flip y - A, u₁⟫ := by
        rw [cornerP_def, inner_circleArcPoint_sub hu₁]
        exact Real.sqrt_pos.mpr (by
          have : orientReflect flip y 0 ^ 2 < a₁ ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 0)]
          linarith)
      have hQu : 0 < ⟪cornerQ B u₂ a₂ flip y - B, u₂⟫ := by
        rw [cornerQ_def, inner_circleArcPoint_sub hu₂]
        exact Real.sqrt_pos.mpr (by
          have : orientReflect flip y 1 ^ 2 < a₂ ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 1)]
          linarith)
      dsimp only [flip] at hPu hQu
      exact ⟨hPu, hQu, hPQl, hPQh,
        by simpa only [cornerProj_def] using
          planarCross_circleInterSigned_pos_of_strict (signBool_ne_zero σ₁₂) hb₁.le hb₂.le
            hPQl hPQh,
        planarCross_circleInterSigned_pos_of_strict (signBool_ne_zero s₃) ha₃ hb₃ h3l h3h⟩
    left_inv' := by
      intro c hc
      obtain ⟨hPeq, hQeq, hXeq, hy⟩ := hPQX c hc
      have hy' := hy
      simp only [target, cornerTarget, Set.mem_ofPred_eq] at hy'
      dsimp only [flip] at hPeq hQeq hXeq
      rw [hXeq] at hy'
      have hC : C ≠ c.X :=
        dist_pos.mp (lt_of_le_of_lt (abs_nonneg _) (dist_comm c.X C ▸ hy'.2.2.2.2.1))
      refine SpiderConfiguration.ext ?_ ?_ ?_ ?_
      · rw [cornerLeg12ChartInv_X_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy,
          hXeq]
      · rw [cornerLeg12ChartInv_P_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy,
          hPeq]
      · rw [cornerLeg12ChartInv_Q_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy,
          hQeq]
      · rw [cornerLeg12ChartInv_R_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy,
          hXeq]
        exact (eq_circleInterSigned_of_dist_eq hC c.dist_R_C
          (dist_comm c.R c.X ▸ c.dist_X_R) hc.2.2.2.2.2).symm
    right_inv' := by
      intro y hy
      rw [cornerLeg12ChartInv_P_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy,
        cornerLeg12ChartInv_Q_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy]
      dsimp only [flip]
      simp only [cornerP_def, cornerQ_def, inner_circleArcPoint_rot90 hu₁,
        inner_circleArcPoint_rot90 hu₂]
      rw [← plane_eq_coord_smul (orientReflect (xor σ₁₂ s₃) y), orientReflect_orientReflect]
    open_source := hsource
    open_target := htarget
    continuousOn_toFun := htoFun.continuousOn
    continuousOn_invFun := by
      rw [SpiderConfiguration.isInducing_toProd.continuousOn_iff]
      refine hamb_cont.congr fun y hy ↦ ?_
      exact cornerLeg12ChartInv_toProd_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃
        hy }

@[simp]
theorem cornerLeg12Chart_source (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).source =
      { c | 0 < ⟪c.P - A, u₁⟫ ∧ 0 < ⟪c.Q - B, u₂⟫ ∧
            |b₁ - b₂| < dist c.P c.Q ∧ dist c.P c.Q < b₁ + b₂ ∧
            0 < signBool σ₁₂ * EuclideanGeometry.planarCross (c.Q - c.P) (c.X - c.P) ∧
            0 < signBool s₃ * EuclideanGeometry.planarCross (c.X - C) (c.R - C) } := by
  rfl

@[simp]
theorem cornerLeg12Chart_target (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).target =
      { y | let flip := xor σ₁₂ s₃
            let P := cornerP A u₁ a₁ flip y
            let Q := cornerQ B u₂ a₂ flip y
            let X := cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y
            |orientReflect flip y 0| < a₁ ∧ |orientReflect flip y 1| < a₂ ∧
            |b₁ - b₂| < dist P Q ∧ dist P Q < b₁ + b₂ ∧
            |a₃ - b₃| < dist X C ∧ dist X C < a₃ + b₃ } := by
  rfl

@[simp]
theorem cornerLeg12Chart_apply (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ c =
      orientReflect (xor σ₁₂ s₃)
        (⟪c.P - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.Q - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1) := by
  rfl

theorem cornerLeg12Chart_symm_toProd (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).target) :
    ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).toProd =
      cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃ y := by
  exact cornerLeg12ChartInv_toProd_of_mem A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy

theorem cornerLeg12Chart_symm_X (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).target) :
    ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).X =
      cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ (xor σ₁₂ s₃) y := by
  simpa [SpiderConfiguration.toProd_def, cornerAmb_def] using congrArg Prod.fst
    (cornerLeg12Chart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy)

theorem cornerLeg12Chart_contDiff_fwd (A B u₁ u₂ : Plane) (σ₁₂ s₃ : Bool) :
    ContDiff ℝ ∞ (fun p : Plane × Plane × Plane × Plane ↦ orientReflectCLM (xor σ₁₂ s₃)
      (⟪p.2.1 - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
        ⟪p.2.2.1 - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1)) := by
  have hc0 : ContDiff ℝ ∞ (fun p : Plane × Plane × Plane × Plane ↦
      ⟪p.2.1 - A, EuclideanGeometry.rot90 u₁⟫) :=
    ((contDiff_fst.comp contDiff_snd).sub contDiff_const).inner ℝ contDiff_const
  have hc1 : ContDiff ℝ ∞ (fun p : Plane × Plane × Plane × Plane ↦
      ⟪p.2.2.1 - B, EuclideanGeometry.rot90 u₂⟫) :=
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub contDiff_const).inner ℝ
      contDiff_const
  exact (orientReflectCLM (xor σ₁₂ s₃)).contDiff.comp
    ((hc0.smul contDiff_const).add (hc1.smul contDiff_const))

theorem cornerLeg12Chart_eq_fwd (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)]
    (c : SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃) :
    cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ c =
      orientReflectCLM (xor σ₁₂ s₃)
        (⟪c.toProd.2.1 - A, EuclideanGeometry.rot90 u₁⟫ • planeBasisVec0 +
          ⟪c.toProd.2.2.1 - B, EuclideanGeometry.rot90 u₂⟫ • planeBasisVec1) := by
  simp [SpiderConfiguration.toProd_def]

theorem cornerLeg12Chart_contDiffOn_amb (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] :
    ContDiffOn ℝ ∞ (cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃)
      (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).target := by
  intro y hy
  simp only [cornerLeg12Chart_target, Set.mem_ofPred_eq] at hy
  rcases hy with ⟨hy0, hy1, hPQl, hPQh, h3l, h3h⟩
  let flip := xor σ₁₂ s₃
  obtain ⟨hcP, hcQ, hcX, -, -⟩ :=
    cornerProj_setup A B u₁ u₂ hb₁.le hb₂.le σ₁₂ flip hy0 hy1 hPQl hPQh
  have hfun : cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃ =
      fun z ↦ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip z,
        cornerP A u₁ a₁ flip z, cornerQ B u₂ a₂ flip z,
        circleInterSigned C (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip z) a₃ b₃
          (signBool s₃)) :=
    funext fun z ↦ cornerAmb_def A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃ z
  rw [hfun]
  exact (hcX.prodMk (hcP.prodMk (hcQ.prodMk
    (contDiffAt_circleInter_center ha₃ hb₃ _ hcX h3l h3h)))).contDiffWithinAt

theorem cornerLeg12Chart_det_pos (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).target)
    (hint : IsInteriorConfig
      ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y)) :
    0 < orientSign ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y) *
      LinearMap.det (fderiv ℝ
        (fun z ↦ (cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃ z).1) y :
          Plane →ₗ[ℝ] Plane) := by
  have hy' := hy
  simp only [cornerLeg12Chart_target, Set.mem_ofPred_eq] at hy'
  rcases hy' with ⟨hy0, hy1, hPQl, hPQh, -⟩
  let flip := xor σ₁₂ s₃
  have hm := (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).map_target hy
  simp only [cornerLeg12Chart_source, Set.mem_ofPred_eq] at hm
  have htp := cornerLeg12Chart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy
  have hXeq :
      ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).X =
        cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y := by
    simpa [SpiderConfiguration.toProd_def, cornerAmb_def] using congrArg Prod.fst htp
  have hPeq :
      ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).P =
        cornerP A u₁ a₁ flip y := by
    simpa [SpiderConfiguration.toProd_def, cornerAmb_def] using congrArg (fun p ↦ p.2.1) htp
  have hQeq :
      ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).Q =
        cornerQ B u₂ a₂ flip y := by
    simpa [SpiderConfiguration.toProd_def, cornerAmb_def] using congrArg (fun p ↦ p.2.2.1) htp
  have hos :
      orientSign ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y) =
        signBool (crossSignBool (EuclideanGeometry.planarCross
          (((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).X -
            A)
          (((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).P -
            A))) *
        signBool (crossSignBool (EuclideanGeometry.planarCross
          (((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).X -
            B)
          (((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).Q -
            B))) *
        signBool s₃ := by
    simp only [orientSign_def, crossSignBool_eq_of_pos hm.2.2.2.2.2]
  have hdet := det_fderiv_cornerProj A B u₁ u₂ ha₁ hb₁.le ha₂ hb₂.le σ₁₂ flip hy0 hy1 hPQl hPQh
  have hpos12 : 0 < signBool σ₁₂ * EuclideanGeometry.planarCross
      (cornerQ B u₂ a₂ flip y - cornerP A u₁ a₁ flip y)
      (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y - cornerP A u₁ a₁ flip y) := by
    rw [← hXeq, ← hPeq, ← hQeq]; exact hm.2.2.2.2.1
  have hint' := isInteriorConfig_iff.mp hint
  have hpos1 := mul_crossSignBool_pos hint'.1
  have hpos2 := mul_crossSignBool_pos hint'.2.1
  have hs1 : 0 < Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2) := Real.sqrt_pos.mpr (by
    have : orientReflect flip y 0 ^ 2 < a₁ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 0)]
    linarith)
  have hs2 : 0 < Real.sqrt (a₂ ^ 2 - orientReflect flip y 1 ^ 2) := Real.sqrt_pos.mpr (by
    have : orientReflect flip y 1 ^ 2 < a₂ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (orientReflect flip y 1)]
    linarith)
  have hfl : signBool σ₁₂ * signBool s₃ * signBool flip = 1 := by
    simp [flip, signBool_xor, ← mul_assoc]; have := signBool_sq σ₁₂; have := signBool_sq s₃
    nlinarith
  have hf : (fun z ↦ (cornerAmb A B C u₁ u₂ a₁ b₁ a₂ b₂ a₃ b₃ σ₁₂ s₃ z).1) =
      cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip :=
    funext fun z ↦ by simp [cornerAmb_def, flip]
  set D := LinearMap.det (fderiv ℝ (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip) y :
    Plane →ₗ[ℝ] Plane)
  set C12 := EuclideanGeometry.planarCross (cornerQ B u₂ a₂ flip y - cornerP A u₁ a₁ flip y)
    (cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y - cornerP A u₁ a₁ flip y)
  set C1 := EuclideanGeometry.planarCross
    (((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).X - A)
    (((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).P - A)
  set C2 := EuclideanGeometry.planarCross
    (((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).X - B)
    (((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y).Q - B)
  have hdet' : C12 * D = signBool flip * (C1 * C2) /
      (Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2) *
        Real.sqrt (a₂ ^ 2 - orientReflect flip y 1 ^ 2)) := by
    dsimp only [C12, C1, C2, D]
    rw [hXeq, hPeq, hQeq]
    simpa only [] using hdet
  have hprod : (signBool σ₁₂ * C12) *
      (orientSign ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y) *
        D) =
      (signBool (crossSignBool C1) * C1) * (signBool (crossSignBool C2) * C2) /
        (Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2) *
          Real.sqrt (a₂ ^ 2 - orientReflect flip y 1 ^ 2)) := by
    rw [hos, show (signBool σ₁₂ * C12) * ((signBool (crossSignBool C1) *
        signBool (crossSignBool C2) * signBool s₃) * D) =
        (signBool σ₁₂ * signBool s₃) * (signBool (crossSignBool C1) *
        signBool (crossSignBool C2)) * (C12 * D) by ring, hdet']
    have hfl' : (signBool σ₁₂ * signBool s₃) * signBool flip = 1 := by linear_combination hfl
    rw [show (signBool σ₁₂ * signBool s₃) * (signBool (crossSignBool C1) *
        signBool (crossSignBool C2)) * (signBool flip * (C1 * C2) /
        (Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2) *
          Real.sqrt (a₂ ^ 2 - orientReflect flip y 1 ^ 2))) =
        ((signBool σ₁₂ * signBool s₃) * signBool flip) *
        ((signBool (crossSignBool C1) * C1) * (signBool (crossSignBool C2) * C2)) /
        (Real.sqrt (a₁ ^ 2 - orientReflect flip y 0 ^ 2) *
          Real.sqrt (a₂ ^ 2 - orientReflect flip y 1 ^ 2)) by ring, hfl', one_mul]
  have hrhs : 0 < (signBool σ₁₂ * C12) *
      (orientSign ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y) *
        D) := by
    rw [hprod]
    exact div_pos (mul_pos hpos1 hpos2) (mul_pos hs1 hs2)
  rw [hf]
  exact pos_of_mul_pos_right hrhs hpos12.le

theorem cornerLeg12Chart_dense_interior (A B C : Plane) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (hne₁ : a₁ ≠ b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂)
    (ha₃ : 0 ≤ a₃) (hb₃ : 0 ≤ b₃) (u₁ : Plane) (hu₁ : ‖u₁‖ = 1) (u₂ : Plane) (hu₂ : ‖u₂‖ = 1)
    (σ₁₂ s₃ : Bool) [Nonempty (SpiderConfiguration A B C a₁ b₁ a₂ b₂ a₃ b₃)] {y : Plane}
    (hy : y ∈ (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).target)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ y' ∈ (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).target ∩
        Metric.ball y δ,
      IsInteriorConfig
        ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y') := by
  let flip := xor σ₁₂ s₃
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).open_target y hy
  let δ₁ := min δ ε
  have hδ₁ : 0 < δ₁ := lt_min hδ hε
  have hsub : ∀ z ∈ Metric.ball y δ₁,
      z ∈ (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).target ∩
        Metric.ball y δ :=
    fun z hz ↦ ⟨hball (Metric.ball_subset_ball (min_le_right δ ε) hz),
      Metric.ball_subset_ball (min_le_left δ ε) hz⟩
  obtain ⟨y', hy'b, hcr1, hcr2⟩ := corner_dense_interior A B u₁ u₂ ha₁ hb₁ hne₁ ha₂ hb₂ hu₁ hu₂
    σ₁₂ flip y hδ₁ fun z hz ↦ by
      have hzt := (hsub z hz).1
      simp only [cornerLeg12Chart_target, Set.mem_ofPred_eq] at hzt
      exact ⟨hzt.1, hzt.2.1, hzt.2.2.1, hzt.2.2.2.1⟩
  have hy' := hsub y' hy'b
  have hm := (cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).map_target hy'.1
  simp only [cornerLeg12Chart_source, Set.mem_ofPred_eq] at hm
  have htp := cornerLeg12Chart_symm_toProd A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃ hy'.1
  have hXeq :
      ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y').X =
        cornerProj A B u₁ u₂ a₁ b₁ a₂ b₂ σ₁₂ flip y' := by
    simpa [SpiderConfiguration.toProd_def, cornerAmb_def] using congrArg Prod.fst htp
  have hPeq :
      ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y').P =
        cornerP A u₁ a₁ flip y' := by
    simpa [SpiderConfiguration.toProd_def, cornerAmb_def] using congrArg (fun p ↦ p.2.1) htp
  have hQeq :
      ((cornerLeg12Chart A B C ha₁ hb₁ ha₂ hb₂ ha₃ hb₃ u₁ hu₁ u₂ hu₂ σ₁₂ s₃).symm y').Q =
        cornerQ B u₂ a₂ flip y' := by
    simpa [SpiderConfiguration.toProd_def, cornerAmb_def] using congrArg (fun p ↦ p.2.2.1) htp
  refine ⟨y', hy', isInteriorConfig_iff.mpr ⟨?_, ?_, fun hz ↦ ?_⟩⟩
  · rw [hXeq, hPeq]; exact hcr1
  · rw [hXeq, hQeq]; exact hcr2
  · have h := hm.2.2.2.2.2; rw [hz, mul_zero] at h; exact lt_irrefl 0 h

end CornerCharts

end Papers.arxiv_2301_09314
