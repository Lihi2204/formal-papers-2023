module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08251.OptimalControl
import PaperLib.Analysis.ODE.Caratheodory

/-!
# Existence of Optimal Control for the HIV/AIDS Epidemic System

This module formalizes Section 7 of `arXiv:2304.08251v1` (*Stability analysis and optimal control
of an HIV/AIDS epidemic model* by Nouar Chorfi, Salem Abdelmalek, and Samir Bendoukha),
establishing:

* Global Carathéodory existence, uniqueness, and invariant population-strip confinement for
  controlled trajectories of system (4) (`existsUnique_controlled_trajectory`).
* Verification of the four Fleming–Rishel conditions (C1)–(C4)
  (`flemingRishel_C1_nonempty`, `flemingRishel_C2_convex_compact_closed`,
  `flemingRishel_C3_controlAffine_bounded`, `flemingRishel_C4_convex_coercive`).
* Existence of an optimal control pair $(u^*, x^*)$ minimizing the quadratic objective functional
  $J(u_1, u_2, u_3)$ over the admissible control set $U$ (`exists_optimal_control`, Lemma 2),
  proved under standard Lean axioms via an epigraph control-affine lift and
  `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`.

## Source correspondence

* `Corr_paper_ODE.tex` (`arXiv:2304.08251v1`):
  - Section 7, conditions (C1)–(C4) (L755–798): `flemingRishel_C1_nonempty`,
    `flemingRishel_C2_convex_compact_closed`, `flemingRishel_C3_controlAffine_bounded`,
    `flemingRishel_C4_convex_coercive`.
  - Section 7, Lemma 2 (L740–805): `exists_optimal_control`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_08251

/-! ### Private Clamped Field, Lipschitz Bound, and Invariance Helpers -/

private noncomputable def coordCLM' (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((EuclideanSpace.equiv (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ))

private lemma coordCLM'_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordCLM' i x = x i := rfl

private noncomputable def totalPopCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  coordCLM' 0 + coordCLM' 1 + coordCLM' 2 + coordCLM' 3

private lemma totalPopCLM_apply (x : EuclideanSpace ℝ (Fin 4)) :
    totalPopCLM x = totalPop x := by
  rw [totalPop_apply]; rfl

private noncomputable def localClamp (N_max : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  ODE.clampCube (le_max_left (0 : ℝ) N_max) x

private noncomputable def localBeta0 (β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  let y := localClamp N_max x
  weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y / max N_min (totalPop y)

private noncomputable def localClampedField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let y := localClamp N_max x
  let βm := (1 - u 0) * localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x
  hivState
    (Q₀ - βm * y 0 - μ * y 0)
    (βm * y 0 - (u 1 * θ + μ + δ) * y 1)
    (u 1 * θ * y 1 - (δ + μ + u 2 * π) * y 2)
    (δ * y 1 + δ * y 2 + u 2 * π * y 2 - (α + μ) * y 3)

private lemma localClamp_eq_self {N_min N_max : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ invariantPopStrip N_min N_max) :
    localClamp N_max x = x := by
  have hx' := mem_invariantPopStrip_iff.mp hx
  apply ODE.clampCube_eq_self
  intro i
  exact ⟨(hx'.1 i).1, (hx'.1 i).2.trans (le_max_right 0 N_max)⟩

private lemma localClampedField_eq_on_invariantPopStrip
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ) {N_min N_max : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ invariantPopStrip N_min N_max) (u : Fin 3 → ℝ) :
    localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u =
      controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u := by
  have hx' := mem_invariantPopStrip_iff.mp hx
  have hcl : localClamp N_max x = x := localClamp_eq_self hx
  have hβ : (1 - u 0) * localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x =
      infectionForce β₁ β₂ β₃ c₁ c₂ c₃ (u 0) x := by
    simp only [localBeta0, hcl, max_eq_right hx'.2.1, infectionForce_apply,
      weightedInfectious_apply, mul_div_assoc]
  ext i
  fin_cases i <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      localClampedField, controlledHivField_def, hcl, hβ]

private lemma totalPop_localClampedField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    totalPop (localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u) =
      Q₀ - μ * totalPop (localClamp N_max x) - α * localClamp N_max x 3 := by
  simp only [totalPop_apply, localClampedField, hivState_apply_zero, hivState_apply_one,
    hivState_apply_two, hivState_apply_three]
  ring

private lemma totalPop_controlledHivField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    totalPop (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u) =
      Q₀ - μ * totalPop x - α * x 3 := by
  simp only [totalPop_apply, controlledHivField_apply_zero, controlledHivField_apply_one,
    controlledHivField_apply_two, controlledHivField_apply_three]
  ring

private lemma localClamp_coord_bounds (N_max : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    0 ≤ localClamp N_max x i ∧ localClamp N_max x i ≤ max 0 N_max :=
  ODE.mem_boxCube_iff.mp (ODE.clampCube_mem_boxCube (le_max_left (0 : ℝ) N_max) x) i

private lemma abs_localClamp_sub_le (N_max : ℝ) (x y : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    |localClamp N_max x i - localClamp N_max y i| ≤ ‖x - y‖ := by
  have hlip := LipschitzWith.dist_le_mul
    (ODE.lipschitzWith_one_clampCube (ι := Fin 4) (le_max_left (0 : ℝ) N_max)) x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
  have hpi : ‖(localClamp N_max x - localClamp N_max y) i‖ ≤
      ‖localClamp N_max x - localClamp N_max y‖ :=
    PiLp.norm_apply_le _ i
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hpi.trans hlip

private lemma exists_lipschitz_localClampedField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ) {N_min N_max : ℝ} (hN_min : 0 < N_min) :
    ∃ L ≥ 0, ∀ u ∈ controlValueBox, ∀ x y : EuclideanSpace ℝ (Fin 4),
      ‖localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
        localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u‖ ≤
      L * ‖x - y‖ := by
  let M : ℝ := max 0 N_max
  have hM : 0 ≤ M := le_max_left 0 N_max
  let KW : ℝ := |β₁ * c₁| + |β₂ * c₂| + |β₃ * c₃|
  let Bβ : ℝ := KW * M / N_min
  let Lβ : ℝ := KW / N_min + 4 * KW * M / N_min ^ 2
  let Linf : ℝ := Lβ * M + Bβ
  let Lc : ℝ := Linf + |θ| + |π| + 2 * |δ| + |α| + |μ|
  have hKW : 0 ≤ KW := by positivity
  have hLinf : 0 ≤ Linf := by positivity
  have hLc : 0 ≤ Lc := by positivity
  refine ⟨2 * Lc, by positivity, fun u hu x y ↦ ?_⟩
  set x' := localClamp N_max x
  set y' := localClamp N_max y
  have hx' := localClamp_coord_bounds N_max x
  have hy' := localClamp_coord_bounds N_max y
  have hsub := abs_localClamp_sub_le N_max x y
  have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hW_bnd : |weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y'| ≤ KW * M := by
    rw [weightedInfectious_apply]
    have hm : ∀ (r : ℝ) (i : Fin 4), |r * y' i| ≤ |r| * M := fun r i ↦ by
      rw [abs_mul, abs_of_nonneg (hy' i).1]
      exact mul_le_mul_of_nonneg_left (hy' i).2 (abs_nonneg r)
    have ht := abs_add_le (β₁ * c₁ * y' 1 + β₂ * c₂ * y' 2) (β₃ * c₃ * y' 3)
    have ht' := abs_add_le (β₁ * c₁ * y' 1) (β₂ * c₂ * y' 2)
    nlinarith [hm (β₁ * c₁) 1, hm (β₂ * c₂) 2, hm (β₃ * c₃) 3]
  have hW_lip : |weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x' -
      weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y'| ≤ KW * ‖x - y‖ := by
    have heq : weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x' -
        weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y' =
        β₁ * c₁ * (x' 1 - y' 1) + β₂ * c₂ * (x' 2 - y' 2) + β₃ * c₃ * (x' 3 - y' 3) := by
      simp only [weightedInfectious_apply]; ring
    rw [heq]
    have h1 : |β₁ * c₁ * (x' 1 - y' 1)| ≤ |β₁ * c₁| * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsub 1) (abs_nonneg _)
    have h2 : |β₂ * c₂ * (x' 2 - y' 2)| ≤ |β₂ * c₂| * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsub 2) (abs_nonneg _)
    have h3 : |β₃ * c₃ * (x' 3 - y' 3)| ≤ |β₃ * c₃| * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsub 3) (abs_nonneg _)
    have ht := abs_add_le (β₁ * c₁ * (x' 1 - y' 1) + β₂ * c₂ * (x' 2 - y' 2))
      (β₃ * c₃ * (x' 3 - y' 3))
    have ht' := abs_add_le (β₁ * c₁ * (x' 1 - y' 1)) (β₂ * c₂ * (x' 2 - y' 2))
    nlinarith
  have hN_lip : |totalPop x' - totalPop y'| ≤ 4 * ‖x - y‖ := by
    have heq : totalPop x' - totalPop y' =
        (x' 0 - y' 0) + (x' 1 - y' 1) + (x' 2 - y' 2) + (x' 3 - y' 3) := by
      simp only [totalPop_apply]; ring
    rw [heq]
    linarith [abs_add_le ((x' 0 - y' 0) + (x' 1 - y' 1) + (x' 2 - y' 2)) (x' 3 - y' 3),
      abs_add_le ((x' 0 - y' 0) + (x' 1 - y' 1)) (x' 2 - y' 2),
      abs_add_le (x' 0 - y' 0) (x' 1 - y' 1), hsub 0, hsub 1, hsub 2, hsub 3]
  set Dx := max N_min (totalPop x')
  set Dy := max N_min (totalPop y')
  have hDx : N_min ≤ Dx := le_max_left _ _
  have hDy : N_min ≤ Dy := le_max_left _ _
  have hDx_pos : 0 < Dx := lt_of_lt_of_le hN_min hDx
  have hDy_pos : 0 < Dy := lt_of_lt_of_le hN_min hDy
  have hD_lip : |Dy - Dx| ≤ 4 * ‖x - y‖ := by
    have hmax : |Dy - Dx| ≤ |totalPop x' - totalPop y'| := by
      rcases le_total N_min (totalPop x') with hx1 | hx1 <;>
        rcases le_total N_min (totalPop y') with hy1 | hy1 <;>
        simp only [Dx, Dy, max_eq_right, max_eq_left, hx1, hy1, sub_self, abs_zero]
      · rw [abs_sub_comm]
      · rw [abs_le]; constructor <;> linarith [le_abs_self (totalPop x' - totalPop y'),
          neg_le_abs (totalPop x' - totalPop y')]
      · rw [abs_le]; constructor <;> linarith [le_abs_self (totalPop x' - totalPop y'),
          neg_le_abs (totalPop x' - totalPop y')]
      · exact abs_nonneg _
    exact hmax.trans hN_lip
  have hβ_bnd : |localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y| ≤ Bβ := by
    change |weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y' / Dy| ≤ KW * M / N_min
    rw [abs_div, abs_of_pos hDy_pos]
    exact div_le_div₀ (by positivity) hW_bnd hN_min hDy
  have hβ_lip : |localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x -
      localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y| ≤ Lβ * ‖x - y‖ := by
    have heq : localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x -
        localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y =
        (weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x' -
          weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y') / Dx +
        weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y' * (Dy - Dx) / (Dx * Dy) := by
      change weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x' / Dx -
        weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y' / Dy = _
      field_simp [hDx_pos.ne', hDy_pos.ne']; ring
    rw [heq]
    have h1 := abs_add_le
      ((weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x' -
        weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y') / Dx)
      (weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y' * (Dy - Dx) / (Dx * Dy))
    have h2 : |(weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x' -
        weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y') / Dx| ≤ KW * ‖x - y‖ / N_min := by
      rw [abs_div, abs_of_pos hDx_pos]
      exact div_le_div₀ (by positivity) hW_lip hN_min hDx
    have h3 : |weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ y' * (Dy - Dx) / (Dx * Dy)| ≤
        KW * M * (4 * ‖x - y‖) / N_min ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hDx_pos hDy_pos)]
      refine div_le_div₀ (by positivity)
        (mul_le_mul hW_bnd hD_lip (abs_nonneg _) (by positivity)) (sq_pos_of_pos hN_min) ?_
      rw [sq]; exact mul_le_mul hDx hDy hN_min.le hDx_pos.le
    have hL : KW * ‖x - y‖ / N_min + KW * M * (4 * ‖x - y‖) / N_min ^ 2 = Lβ * ‖x - y‖ := by
      simp only [Lβ]; ring
    linarith
  have hinf_lip : |localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * x' 0 -
      localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * y' 0| ≤ Linf * ‖x - y‖ := by
    have heq : localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * x' 0 -
        localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * y' 0 =
        (localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x -
          localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y) * x' 0 +
        localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * (x' 0 - y' 0) := by ring
    rw [heq]
    have h1 := abs_add_le
      ((localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x -
        localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y) * x' 0)
      (localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * (x' 0 - y' 0))
    have h2 : |(localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x -
        localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y) * x' 0| ≤ Lβ * ‖x - y‖ * M := by
      rw [abs_mul, abs_of_nonneg (hx' 0).1]
      exact mul_le_mul hβ_lip (hx' 0).2 (hx' 0).1 (by positivity)
    have h3 : |localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * (x' 0 - y' 0)| ≤ Bβ * ‖x - y‖ := by
      rw [abs_mul]; exact mul_le_mul hβ_bnd (hsub 0) (abs_nonneg _) (by positivity)
    have hL : Lβ * ‖x - y‖ * M + Bβ * ‖x - y‖ = Linf * ‖x - y‖ := by simp only [Linf]; ring
    linarith
  have hu0 := (mem_controlValueBox_iff.mp hu) 0
  have hu1 := (mem_controlValueBox_iff.mp hu) 1
  have hu2 := (mem_controlValueBox_iff.mp hu) 2
  have h1u0 : |1 - u 0| ≤ 1 := abs_le.mpr ⟨by linarith [hu0.1, hu0.2], by linarith [hu0.1, hu0.2]⟩
  have h1u1 : |u 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu1.1], hu1.2⟩
  have h1u2 : |u 2| ≤ 1 := abs_le.mpr ⟨by linarith [hu2.1], hu2.2⟩
  have hinf_u : |(1 - u 0) * (localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * x' 0 -
      localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * y' 0)| ≤ Linf * ‖x - y‖ := by
    rw [abs_mul]
    calc _ ≤ 1 * (Linf * ‖x - y‖) := mul_le_mul h1u0 hinf_lip (abs_nonneg _) zero_le_one
      _ = Linf * ‖x - y‖ := one_mul _
  have hu1θ : |u 1| * |θ| ≤ |θ| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1u1 (abs_nonneg θ)
  have hu2π : |u 2| * |π| ≤ |π| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1u2 (abs_nonneg π)
  have hcoord : ∀ i : Fin 4,
      |(localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
        localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) i| ≤
      Lc * ‖x - y‖ := by
    intro i
    fin_cases i
    · have heq : (localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
          localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) 0 =
          -((1 - u 0) * (localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * x' 0 -
            localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * y' 0)) - μ * (x' 0 - y' 0) := by
        simp only [PiLp.sub_apply, localClampedField, hivState_apply_zero, x', y']; ring
      change |(localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
        localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) 0| ≤ _
      rw [heq]
      have h1 := abs_sub
        (-((1 - u 0) * (localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * x' 0 -
          localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * y' 0)))
        (μ * (x' 0 - y' 0))
      rw [abs_neg] at h1
      have h3 : |μ * (x' 0 - y' 0)| ≤ |μ| * ‖x - y‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsub 0) (abs_nonneg _)
      have hle : (Linf + |μ|) * ‖x - y‖ ≤ Lc * ‖x - y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        dsimp only [Lc]
        linarith [abs_nonneg θ, abs_nonneg π, abs_nonneg δ, abs_nonneg α]
      linarith
    · have heq : (localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
          localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) 1 =
          (1 - u 0) * (localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * x' 0 -
            localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * y' 0) -
          (u 1 * θ + μ + δ) * (x' 1 - y' 1) := by
        simp only [PiLp.sub_apply, localClampedField, hivState_apply_one, x', y']; ring
      change |(localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
        localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) 1| ≤ _
      rw [heq]
      have h1 := abs_sub
        ((1 - u 0) * (localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * x' 0 -
          localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max y * y' 0))
        ((u 1 * θ + μ + δ) * (x' 1 - y' 1))
      have hc : |u 1 * θ + μ + δ| ≤ |θ| + |μ| + |δ| := by
        have hm : |u 1 * θ| ≤ |θ| := by rw [abs_mul]; exact hu1θ
        linarith [abs_add_le (u 1 * θ + μ) δ, abs_add_le (u 1 * θ) μ]
      have h3 : |(u 1 * θ + μ + δ) * (x' 1 - y' 1)| ≤ (|θ| + |μ| + |δ|) * ‖x - y‖ := by
        rw [abs_mul]; exact mul_le_mul hc (hsub 1) (abs_nonneg _) (by positivity)
      have hle : (Linf + (|θ| + |μ| + |δ|)) * ‖x - y‖ ≤ Lc * ‖x - y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        dsimp only [Lc]
        linarith [abs_nonneg π, abs_nonneg δ, abs_nonneg α]
      linarith
    · have heq : (localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
          localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) 2 =
          u 1 * θ * (x' 1 - y' 1) - (δ + μ + u 2 * π) * (x' 2 - y' 2) := by
        simp only [PiLp.sub_apply, localClampedField, hivState_apply_two, x', y']; ring
      change |(localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
        localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) 2| ≤ _
      rw [heq]
      have h1 := abs_sub (u 1 * θ * (x' 1 - y' 1)) ((δ + μ + u 2 * π) * (x' 2 - y' 2))
      have h2 : |u 1 * θ * (x' 1 - y' 1)| ≤ |θ| * ‖x - y‖ := by
        rw [abs_mul, abs_mul]; exact mul_le_mul hu1θ (hsub 1) (abs_nonneg _) (abs_nonneg _)
      have hc : |δ + μ + u 2 * π| ≤ |δ| + |μ| + |π| := by
        have hm : |u 2 * π| ≤ |π| := by rw [abs_mul]; exact hu2π
        linarith [abs_add_le (δ + μ) (u 2 * π), abs_add_le δ μ]
      have h3 : |(δ + μ + u 2 * π) * (x' 2 - y' 2)| ≤ (|δ| + |μ| + |π|) * ‖x - y‖ := by
        rw [abs_mul]; exact mul_le_mul hc (hsub 2) (abs_nonneg _) (by positivity)
      have hle : (|θ| + (|δ| + |μ| + |π|)) * ‖x - y‖ ≤ Lc * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [Lc]; linarith [abs_nonneg δ, abs_nonneg α]) hnn
      linarith
    · have heq : (localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
          localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) 3 =
          δ * (x' 1 - y' 1) + (δ + u 2 * π) * (x' 2 - y' 2) - (α + μ) * (x' 3 - y' 3) := by
        simp only [PiLp.sub_apply, localClampedField, hivState_apply_three, x', y']; ring
      change |(localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
        localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) 3| ≤ _
      rw [heq]
      have h1 := abs_sub (δ * (x' 1 - y' 1) + (δ + u 2 * π) * (x' 2 - y' 2))
        ((α + μ) * (x' 3 - y' 3))
      have h1' := abs_add_le (δ * (x' 1 - y' 1)) ((δ + u 2 * π) * (x' 2 - y' 2))
      have h2 : |δ * (x' 1 - y' 1)| ≤ |δ| * ‖x - y‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsub 1) (abs_nonneg _)
      have hc : |δ + u 2 * π| ≤ |δ| + |π| := by
        have hm : |u 2 * π| ≤ |π| := by rw [abs_mul]; exact hu2π
        linarith [abs_add_le δ (u 2 * π)]
      have h3 : |(δ + u 2 * π) * (x' 2 - y' 2)| ≤ (|δ| + |π|) * ‖x - y‖ := by
        rw [abs_mul]; exact mul_le_mul hc (hsub 2) (abs_nonneg _) (by positivity)
      have h4 : |(α + μ) * (x' 3 - y' 3)| ≤ (|α| + |μ|) * ‖x - y‖ := by
        rw [abs_mul]; exact mul_le_mul (abs_add_le α μ) (hsub 3) (abs_nonneg _) (by positivity)
      have hle : (|δ| + (|δ| + |π|) + (|α| + |μ|)) * ‖x - y‖ ≤ Lc * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [Lc]; linarith [abs_nonneg θ]) hnn
      linarith
  have hRHS : 0 ≤ 2 * Lc * ‖x - y‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) hRHS, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  have hsq : ∀ i : Fin 4,
      ((localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x u -
        localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max y u) i) ^ 2 ≤
      (Lc * ‖x - y‖) ^ 2 := fun i ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  have h4sq : 4 * (Lc * ‖x - y‖) ^ 2 = (2 * Lc * ‖x - y‖) ^ 2 := by ring
  linarith [hsq 0, hsq 1, hsq 2, hsq 3]

private lemma continuous_hivState' :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2) =
      fun p : ℝ × ℝ × ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2.1, p.2.2.1, p.2.2.2] :=
    funext fun p ↦ hivState_def p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [h]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

private lemma isCaratheodoryLipschitzOn_localClampedField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ) {T N_min N_max : ℝ}
    (hT : 0 ≤ T) (hN_min : 0 < N_min)
    {u : ℝ → (Fin 3 → ℝ)} (hu : u ∈ admissibleControlSet T) :
    ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn
      (fun t x ↦ localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x (u t))
      0 T (fun _ ↦ L) := by
  obtain ⟨L, hL, hlip⟩ :=
    exists_lipschitz_localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (N_max := N_max) hN_min
  refine ⟨L, hL, (ODE.isCaratheodoryLipschitzOn_iff _ _ _ _).mpr ?_⟩
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Filter.Eventually.of_forall fun _ ↦ hL, ?_, ?_, ?_⟩
  · intro x
    have hcont_u : Continuous (fun v : Fin 3 → ℝ ↦
        localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max x v) := by
      have hu0 : Continuous fun v : Fin 3 → ℝ ↦ v 0 := continuous_apply 0
      have hu1 : Continuous fun v : Fin 3 → ℝ ↦ v 1 := continuous_apply 1
      have hu2 : Continuous fun v : Fin 3 → ℝ ↦ v 2 := continuous_apply 2
      have h0 : Continuous fun v : Fin 3 → ℝ ↦
          Q₀ - (1 - v 0) * localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * localClamp N_max x 0 -
            μ * localClamp N_max x 0 := by fun_prop
      have h1 : Continuous fun v : Fin 3 → ℝ ↦
          (1 - v 0) * localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max x * localClamp N_max x 0 -
            (v 1 * θ + μ + δ) * localClamp N_max x 1 := by fun_prop
      have h2 : Continuous fun v : Fin 3 → ℝ ↦
          v 1 * θ * localClamp N_max x 1 - (δ + μ + v 2 * π) * localClamp N_max x 2 := by fun_prop
      have h3 : Continuous fun v : Fin 3 → ℝ ↦
          δ * localClamp N_max x 1 + δ * localClamp N_max x 2 +
            v 2 * π * localClamp N_max x 2 - (α + μ) * localClamp N_max x 3 := by fun_prop
      exact continuous_hivState'.comp (h0.prodMk (h1.prodMk (h2.prodMk h3)))
    exact hcont_u.comp_aestronglyMeasurable (mem_admissibleControlSet_iff.mp hu).1
  · have hzero : (fun t ↦ localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max 0 (u t)) =
        fun _ ↦ hivState Q₀ 0 0 0 := by
      ext t i
      have h0 : localClamp N_max 0 = 0 :=
        ODE.clampCube_eq_self _ fun _ ↦ ⟨le_rfl, le_max_left 0 N_max⟩
      fin_cases i <;>
        simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, localClampedField, h0]
    rw [hzero]
    exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    exact hlip (u t) (mem_controlValueBox_iff.mpr ((mem_admissibleControlSet_iff.mp hu).2 t ht))
      x y

private lemma nonneg_of_eq_add_intervalIntegral_of_neg_imp_nonneg
    {T : ℝ} {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 T))
    (hg_int : IntegrableOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, f t = f 0 + ∫ s in (0 : ℝ)..t, g s)
    (hf0 : 0 ≤ f 0)
    (hsign : ∀ᵐ s ∂volume.restrict (Icc 0 T), f s < 0 → 0 ≤ g s) :
    ∀ t ∈ Icc 0 T, 0 ≤ f t := by
  intro t₁ ht₁
  by_contra hneg
  push Not at hneg
  let S : Set ℝ := Icc 0 t₁ ∩ f ⁻¹' Ici 0
  have hSne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁.1⟩, hf0⟩
  have hSbdd : BddAbove S := ⟨t₁, fun s hs ↦ hs.1.2⟩
  have hSclosed : IsClosed S :=
    (hf_cont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let t₀ : ℝ := sSup S
  have ht₀S : t₀ ∈ S := hSclosed.csSup_mem hSne hSbdd
  have ht₀_ge : 0 ≤ t₀ := ht₀S.1.1
  have ht₀_le : t₀ ≤ t₁ := ht₀S.1.2
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_le fun he ↦ not_le_of_gt hneg (he ▸ ht₀S.2)
  have hneg_Ioc : ∀ s ∈ Ioc t₀ t₁, f s < 0 := by
    intro s hs
    by_contra hns
    push Not at hns
    exact not_le_of_gt hs.1 (le_csSup hSbdd ⟨⟨ht₀_ge.trans hs.1.le, hs.2⟩, hns⟩)
  have hft₀_le : f t₀ ≤ 0 := by
    let seq : ℕ → ℝ := fun n ↦ t₀ + (t₁ - t₀) / ((n : ℝ) + 1)
    have hseq_mem : ∀ n : ℕ, seq n ∈ Ioc t₀ t₁ := fun n ↦ by
      refine ⟨lt_add_of_pos_right t₀ (div_pos (sub_pos.mpr ht₀_lt) (by positivity)), ?_⟩
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv : (t₁ - t₀) / ((n : ℝ) + 1) ≤ t₁ - t₀ := div_le_self (sub_nonneg.mpr ht₀_le) h1
      dsimp only [seq]; linarith
    have hseq_tend : Tendsto seq atTop (𝓝[Icc 0 T] t₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall fun n ↦
          ⟨ht₀_ge.trans (hseq_mem n).1.le, (hseq_mem n).2.trans ht₁.2⟩)
      have h0 : Tendsto (fun n : ℕ ↦ (t₁ - t₀) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (t₁ - t₀)).comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      simpa only [add_zero] using tendsto_const_nhds.add h0
    exact le_of_tendsto ((hf_cont t₀ ⟨ht₀_ge, ht₀_le.trans ht₁.2⟩).tendsto.comp hseq_tend)
      (Filter.Eventually.of_forall fun n ↦ (hneg_Ioc _ (hseq_mem n)).le)
  have hft₀ : f t₀ = 0 := le_antisymm hft₀_le ht₀S.2
  have hg0 : IntervalIntegrable g volume 0 t₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_ge).mpr
      (hg_int.mono_set (Icc_subset_Icc_right (ht₀_le.trans ht₁.2)))
  have hg1 : IntervalIntegrable g volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_le).mpr
      (hg_int.mono_set (Icc_subset_Icc ht₀_ge ht₁.2))
  have hdiff : f t₁ - f t₀ = ∫ s in t₀..t₁, g s := by
    rw [heq t₁ ht₁, heq t₀ ⟨ht₀_ge, ht₀_le.trans ht₁.2⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hg0 hg1]
    ring
  have hsub_meas : volume.restrict (Ioc t₀ t₁) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀_ge ht₁.2)) le_rfl
  have hg_nonneg : ∀ᵐ s ∂volume.restrict (Ioc t₀ t₁), 0 ≤ g s := by
    filter_upwards [ae_mono hsub_meas hsign, ae_restrict_mem measurableSet_Ioc] with s hs hsm
    exact hs (hneg_Ioc s hsm)
  have hint_nonneg : 0 ≤ ∫ s in t₀..t₁, g s := by
    rw [intervalIntegral.integral_of_le ht₀_le]
    exact integral_nonneg_of_ae hg_nonneg
  linarith

private lemma map_eq_add_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} {x F : ℝ → E} {x₀ : E} (L : E →L[ℝ] ℝ)
    (hF_int : IntegrableOn F (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, F s)
    (hx0 : x 0 = x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    L (x t) = L (x 0) + ∫ s in (0 : ℝ)..t, L (F s) := by
  have hint : IntervalIntegrable F volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hF_int.mono_set (Icc_subset_Icc_right ht.2))
  have h1 := congrArg L (heq t ht)
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm L hint, ← hx0] at h1
  exact h1

private lemma totalPop_localClamp_ge_of_nonneg_of_gt {N_max : ℝ} (hN_max : 0 ≤ N_max)
    {x : EuclideanSpace ℝ (Fin 4)} (hx_nn : ∀ i : Fin 4, 0 ≤ x i) (hx_gt : N_max < totalPop x) :
    N_max ≤ totalPop (localClamp N_max x) := by
  by_cases hbig : ∃ i : Fin 4, N_max ≤ x i
  · obtain ⟨i, hi⟩ := hbig
    have hcl_i : localClamp N_max x i = N_max := by
      simp only [localClamp, ODE.clampCube_apply, Set.coe_projIcc, max_eq_right hN_max]
      rw [min_eq_left hi, max_eq_right hN_max]
    have hnn := fun j ↦ (localClamp_coord_bounds N_max x j).1
    rw [totalPop_apply]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hcl_i <;>
      linarith [hnn 0, hnn 1, hnn 2, hnn 3]
  · push Not at hbig
    have hcl : localClamp N_max x = x :=
      ODE.clampCube_eq_self _ fun i ↦ ⟨hx_nn i, (hbig i).le.trans (le_max_right 0 N_max)⟩
    rw [hcl]; exact hx_gt.le

private lemma integrableOn_controlledHivField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx : ContinuousOn x (Icc 0 T))
    (hN : ∀ t ∈ Icc 0 T, totalPop (x t) ≠ 0)
    {u : ℝ → (Fin 3 → ℝ)} (hu : u ∈ admissibleControlSet T) :
    IntegrableOn
      (fun t ↦ controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t)) (Icc 0 T) := by
  have hβ_c : ContinuousOn (fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t)) (Icc 0 T) := by
    have hfn : (fun t ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t)) =
        fun t ↦ weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ (x t) / totalPop (x t) := by
      ext t; simp [infectionForce_apply, weightedInfectious_apply]
    rw [hfn]
    exact ((continuous_weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃).comp_continuousOn hx).div
      (continuous_totalPop.comp_continuousOn hx) hN
  have hc0 : ContinuousOn (fun t ↦ x t 0) (Icc 0 T) := (coordCLM' 0).continuous.comp_continuousOn hx
  have hc1 : ContinuousOn (fun t ↦ x t 1) (Icc 0 T) := (coordCLM' 1).continuous.comp_continuousOn hx
  have hc2 : ContinuousOn (fun t ↦ x t 2) (Icc 0 T) := (coordCLM' 2).continuous.comp_continuousOn hx
  have hc3 : ContinuousOn (fun t ↦ x t 3) (Icc 0 T) := (coordCLM' 3).continuous.comp_continuousOn hx
  have hF0 : ContinuousOn
      (fun t ↦ controlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ (x t)) (Icc 0 T) := by
    have hfn : (fun t ↦ controlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ (x t)) =
        fun t ↦ (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) * x t 0 - μ * x t 0,
           infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) * x t 0 - (μ + δ) * x t 1,
           -(δ + μ) * x t 2, δ * x t 1 + δ * x t 2 - (α + μ) * x t 3) :=
      funext fun t ↦ controlledDriftF0_def _ _ _ _ _ _ _ _ _ _ (x t)
    rw [hfn]
    exact continuous_hivState'.comp_continuousOn
      (((continuousOn_const.sub (hβ_c.mul hc0)).sub (continuousOn_const.mul hc0)).prodMk
        (((hβ_c.mul hc0).sub (continuousOn_const.mul hc1)).prodMk
          ((continuousOn_const.mul hc2).prodMk
            (((continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)).sub
              (continuousOn_const.mul hc3)))))
  have hFk_int : ∀ k : Fin 3,
      ContinuousOn (fun t ↦ controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π k (x t)) (Icc 0 T) →
      IntegrableOn
        (fun t ↦ u t k • controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π k (x t)) (Icc 0 T) := by
    intro k hFk
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFk
    have huk : AEStronglyMeasurable (fun t ↦ u t k) (volume.restrict (Icc 0 T)) :=
      (continuous_apply k).comp_aestronglyMeasurable (mem_admissibleControlSet_iff.mp hu).1
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (huk.smul (hFk.aestronglyMeasurable measurableSet_Icc)) (max 0 C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [norm_smul, Real.norm_eq_abs]
    have hu_k := (mem_admissibleControlSet_iff.mp hu).2 t ht k
    have habs : |u t k| ≤ 1 := abs_le.mpr ⟨by linarith [hu_k.1], hu_k.2⟩
    calc |u t k| * ‖controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π k (x t)‖
      _ ≤ 1 * max 0 C := mul_le_mul habs ((hC t ht).trans (le_max_right 0 C))
            (norm_nonneg _) zero_le_one
      _ = max 0 C := one_mul _
  have hF1 : ContinuousOn (fun t ↦ controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 0 (x t)) (Icc 0 T) := by
    have hfn : (fun t ↦ controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 0 (x t)) =
        fun t ↦ (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2)
          (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) * x t 0,
           -(infectionForce β₁ β₂ β₃ c₁ c₂ c₃ 0 (x t) * x t 0), 0, 0) := by
      ext t; simp [controlledChannelF_zero]
    rw [hfn]
    exact continuous_hivState'.comp_continuousOn
      ((hβ_c.mul hc0).prodMk ((hβ_c.mul hc0).neg.prodMk
        (continuousOn_const.prodMk continuousOn_const)))
  have hF2 : ContinuousOn (fun t ↦ controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 1 (x t)) (Icc 0 T) := by
    have hfn : (fun t ↦ controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 1 (x t)) =
        fun t ↦ (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2)
          (0, -θ * x t 1, θ * x t 1, 0) := by ext t; simp [controlledChannelF_one]
    rw [hfn]
    exact continuous_hivState'.comp_continuousOn
      (continuousOn_const.prodMk ((continuousOn_const.mul hc1).prodMk
        ((continuousOn_const.mul hc1).prodMk continuousOn_const)))
  have hF3 : ContinuousOn (fun t ↦ controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 2 (x t)) (Icc 0 T) := by
    have hfn : (fun t ↦ controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 2 (x t)) =
        fun t ↦ (fun p : ℝ × ℝ × ℝ × ℝ ↦ hivState p.1 p.2.1 p.2.2.1 p.2.2.2)
          (0, 0, -π * x t 2, π * x t 2) := by ext t; simp [controlledChannelF_two]
    rw [hfn]
    exact continuous_hivState'.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_const.prodMk
        ((continuousOn_const.mul hc2).prodMk (continuousOn_const.mul hc2))))
  have hfn : (fun t ↦ controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t)) =
      fun t ↦ controlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ (x t) +
        (u t 0 • controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 0 (x t) +
          u t 1 • controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 1 (x t) +
          u t 2 • controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π 2 (x t)) := by
    ext t i; rw [controlledHivField_eq_controlAffine, Fin.sum_univ_three]
  rw [hfn]
  exact hF0.integrableOn_Icc.add
    (((hFk_int 0 hF1).add (hFk_int 1 hF2)).add (hFk_int 2 hF3))

private lemma totalPop_le_and_ge_of_integral
    {Q₀ α μ T N_min N_max : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hN_min_Q : N_min ≤ Q₀ / (μ + α))
    {x F : ℝ → EuclideanSpace ℝ (Fin 4)} {x₀ : EuclideanSpace ℝ (Fin 4)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx0 : x 0 = x₀)
    (hF_int : IntegrableOn F (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, F s)
    (hx_nn : ∀ t ∈ Icc 0 T, ∀ i : Fin 4, 0 ≤ x t i)
    (hN0_le : totalPop x₀ ≤ N_max) (hN0_ge : N_min ≤ totalPop x₀)
    (hup : ∀ t ∈ Icc 0 T, N_max < totalPop (x t) → totalPop (F t) ≤ 0)
    (hlo : ∀ t ∈ Icc 0 T, totalPop (x t) ≤ N_max →
      totalPop (F t) = Q₀ - μ * totalPop (x t) - α * x t 3) :
    ∀ t ∈ Icc 0 T, x t ∈ invariantPopStrip N_min N_max := by
  have hF_tot : IntegrableOn (fun s ↦ totalPop (F s)) (Icc 0 T) := by
    change Integrable (fun s ↦ totalPop (F s)) (volume.restrict (Icc 0 T))
    simpa only [totalPopCLM_apply] using totalPopCLM.integrable_comp hF_int
  have htot_eq : ∀ s ∈ Icc 0 T, totalPop (x s) = totalPop (x 0) +
      ∫ r in (0 : ℝ)..s, totalPop (F r) := fun s hs ↦ by
    simpa only [totalPopCLM_apply] using map_eq_add_intervalIntegral totalPopCLM hF_int heq hx0 hs
  have hx_upper : ∀ t ∈ Icc 0 T, totalPop (x t) ≤ N_max := by
    intro t ht
    have hge := nonneg_of_eq_add_intervalIntegral_of_neg_imp_nonneg
      (f := fun s ↦ N_max - totalPop (x s))
      (g := fun s ↦ -totalPop (F s))
      (continuousOn_const.sub (continuous_totalPop.comp_continuousOn hx_cont))
      hF_tot.neg
      (fun s hs ↦ by rw [intervalIntegral.integral_neg, htot_eq s hs]; ring)
      (by rw [hx0]; linarith)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hneg
          linarith [hup s hs (by linarith)]) t ht
    linarith
  have hx_lower : ∀ t ∈ Icc 0 T, N_min ≤ totalPop (x t) := by
    intro t ht
    have hge := nonneg_of_eq_add_intervalIntegral_of_neg_imp_nonneg
      (f := fun s ↦ totalPop (x s) - N_min)
      (g := fun s ↦ totalPop (F s))
      ((continuous_totalPop.comp_continuousOn hx_cont).sub continuousOn_const)
      hF_tot
      (fun s hs ↦ by rw [htot_eq s hs]; ring)
      (by rw [hx0]; linarith)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hneg
          rw [hlo s hs (hx_upper s hs)]
          have hx3 : x s 3 ≤ totalPop (x s) := by
            rw [totalPop_apply]; linarith [hx_nn s hs 0, hx_nn s hs 1, hx_nn s hs 2]
          have hμα : 0 < μ + α := by linarith
          have hltQ : totalPop (x s) ≤ Q₀ / (μ + α) :=
            le_trans (show totalPop (x s) ≤ N_min by linarith) hN_min_Q
          have hprod : (μ + α) * totalPop (x s) ≤ Q₀ := by
            have := mul_le_mul_of_nonneg_left hltQ hμα.le
            rwa [mul_div_cancel₀ Q₀ hμα.ne'] at this
          nlinarith) t ht
    linarith
  intro t ht
  refine mem_invariantPopStrip_iff.mpr ⟨fun i ↦ ⟨hx_nn t ht i, ?_⟩, hx_lower t ht, hx_upper t ht⟩
  have hup_t := hx_upper t ht
  rw [totalPop_apply] at hup_t
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    linarith [hx_nn t ht 0, hx_nn t ht 1, hx_nn t ht 2, hx_nn t ht 3]

/-! ### Controlled Trajectory Existence, Uniqueness, and Strip Invariance -/

/-- **Existence, uniqueness, and invariant-strip confinement for controlled HIV/AIDS
trajectories.** For any measurable control $u \in U$ on $[0, T]$ and nonnegative initial state
$x_0$ with $N(x_0) > 0$, the controlled ODE system (4) admits a unique Carathéodory solution
$x : [0, T] \to \mathbb{R}^4$ starting at $x_0$, which remains confined to the compact strip
`invariantPopStrip (min (totalPop x₀) (Q₀ / (μ + α))) (max (totalPop x₀) (Q₀ / μ))`. -/
theorem existsUnique_controlled_trajectory
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ T : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 4))
    (hN₀ : 0 < totalPop x₀)
    {u : ℝ → (Fin 3 → ℝ)} (hu : u ∈ admissibleControlSet T) :
    let N_min := min (totalPop x₀) (Q₀ / (μ + α))
    let N_max := max (totalPop x₀) (Q₀ / μ)
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      AbsolutelyContinuousOnInterval x 0 T ∧
      x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t ∈ invariantPopStrip N_min N_max) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ +
        ∫ s in (0 : ℝ)..t,
          controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x s) (u s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt x (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (y t)) →
        (∀ t ∈ Icc 0 T, y t = x₀ +
          ∫ s in (0 : ℝ)..t,
            controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (y s) (u s)) →
        EqOn y x (Icc 0 T) := by
  intro N_min N_max
  have hN_min_pos : 0 < N_min := lt_min hN₀ (div_pos hQ₀ (by linarith))
  have hN_max_pos : 0 < N_max := lt_of_lt_of_le hN₀ (le_max_left _ _)
  obtain ⟨L, _, hf⟩ := isCaratheodoryLipschitzOn_localClampedField
    Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (N_max := N_max) hT hN_min_pos hu
  let x := hf.forwardSol x₀
  have hx_cont : ContinuousOn x (Icc 0 T) := hf.continuousOn_forwardSol x₀
  have hx_init : x 0 = x₀ := hf.forwardSol_initial x₀
  have hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t,
      localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max (x s) (u s) :=
    hf.forwardSol_eq_add_intervalIntegral x₀
  have hx_int := hf.integrableOn_comp hx_cont
  have hx_nn : ∀ t ∈ Icc 0 T, ∀ i : Fin 4, 0 ≤ x t i := by
    intro t ht i
    refine nonneg_of_eq_add_intervalIntegral_of_neg_imp_nonneg
      (f := fun s ↦ x s i)
      (g := fun s ↦ localClampedField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ N_min N_max (x s) (u s) i)
      ((coordCLM' i).continuous.comp_continuousOn hx_cont)
      ((coordCLM' i).integrable_comp hx_int)
      (fun s hs ↦ map_eq_add_intervalIntegral (coordCLM' i) hx_int hx_eq hx_init hs)
      (by rw [hx_init]; exact ODE.mem_nonnegOrthant_iff.mp hx₀ i) ?_ t ht
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hneg
    have hcl_i : localClamp N_max (x s) i = 0 :=
      ODE.clampCube_apply_eq_left_of_le (le_max_left (0 : ℝ) N_max) hneg.le
    have hy_nn := fun j ↦ (localClamp_coord_bounds N_max (x s) j).1
    have hβ0_nn : 0 ≤ localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max (x s) := by
      dsimp only [localBeta0]
      refine div_nonneg ?_ (le_trans hN_min_pos.le (le_max_left _ _))
      rw [weightedInfectious_apply]
      have := hy_nn 1; have := hy_nn 2; have := hy_nn 3; positivity
    have hu0 := (mem_admissibleControlSet_iff.mp hu).2 s hs 0
    have hu1 := (mem_admissibleControlSet_iff.mp hu).2 s hs 1
    have hu2 := (mem_admissibleControlSet_iff.mp hu).2 s hs 2
    have hβm_nn : 0 ≤ (1 - u s 0) * localBeta0 β₁ β₂ β₃ c₁ c₂ c₃ N_min N_max (x s) :=
      mul_nonneg (sub_nonneg.mpr hu0.2) hβ0_nn
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at hcl_i ⊢
      simp only [localClampedField, hivState_apply_zero, hcl_i, mul_zero, sub_zero]
      exact hQ₀.le
    · simp only [Fin.mk_one, Fin.isValue] at hcl_i ⊢
      simp only [localClampedField, hivState_apply_one, hcl_i, mul_zero, sub_zero]
      exact mul_nonneg hβm_nn (hy_nn 0)
    · simp only [Fin.reduceFinMk, Fin.isValue] at hcl_i ⊢
      simp only [localClampedField, hivState_apply_two, hcl_i, mul_zero, sub_zero]
      have := hu1.1; have := hy_nn 1; positivity
    · simp only [Fin.reduceFinMk, Fin.isValue] at hcl_i ⊢
      simp only [localClampedField, hivState_apply_three, hcl_i, mul_zero, sub_zero]
      have := hu2.1; have := hy_nn 1; have := hy_nn 2; positivity
  have hx_strip : ∀ t ∈ Icc 0 T, x t ∈ invariantPopStrip N_min N_max := by
    refine totalPop_le_and_ge_of_integral hα hμ (min_le_right _ _)
      hx_cont hx_init hx_int hx_eq hx_nn (le_max_left _ _) (min_le_left _ _) ?_ ?_
    · intro s hs hgt
      rw [totalPop_localClampedField]
      have hgeQ : Q₀ / μ ≤ totalPop (localClamp N_max (x s)) :=
        (le_max_right (totalPop x₀) (Q₀ / μ)).trans
          (totalPop_localClamp_ge_of_nonneg_of_gt hN_max_pos.le (hx_nn s hs) hgt)
      have hμN : Q₀ ≤ μ * totalPop (localClamp N_max (x s)) := by
        have := mul_le_mul_of_nonneg_left hgeQ hμ.le; rwa [mul_div_cancel₀ Q₀ hμ.ne'] at this
      have hy3 := (localClamp_coord_bounds N_max (x s) 3).1
      nlinarith
    · intro s hs hle
      have hcl : localClamp N_max (x s) = x s := by
        apply ODE.clampCube_eq_self
        intro i
        refine ⟨hx_nn s hs i, ?_⟩
        rw [totalPop_apply] at hle
        have hle' : x s i ≤ N_max := by
          fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
            linarith [hx_nn s hs 0, hx_nn s hs 1, hx_nn s hs 2, hx_nn s hs 3]
        exact hle'.trans (le_max_right 0 N_max)
      rw [totalPop_localClampedField, hcl]
  refine ⟨x, hf.absolutelyContinuousOnInterval_forwardSol x₀, hx_init, hx_strip, ?_, ?_, ?_⟩
  · intro t ht
    rw [hx_eq t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact localClampedField_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ _ _ _ _
      (hx_strip s ⟨hs.1, hs.2.trans ht.2⟩) (u s)
  · filter_upwards [hf.ae_hasDerivAt_forwardSol x₀, ae_restrict_mem measurableSet_Icc] with t hd ht
    rwa [localClampedField_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ _ _ _ _ (hx_strip t ht)] at hd
  · intro y hy_cont hy_pos hy_eq
    have hy0 : y 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hy_eq 0 ⟨le_rfl, hT⟩
    have hy_int := integrableOn_controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ hy_cont
      (fun t ht ↦ (hy_pos t ht).2.ne') hu
    have hy_strip : ∀ t ∈ Icc 0 T, y t ∈ invariantPopStrip N_min N_max := by
      refine totalPop_le_and_ge_of_integral hα hμ (min_le_right _ _)
        hy_cont hy0 hy_int hy_eq (fun t ht ↦ ODE.mem_nonnegOrthant_iff.mp (hy_pos t ht).1)
        (le_max_left _ _) (min_le_left _ _) ?_ ?_
      · intro s hs hgt
        rw [totalPop_controlledHivField]
        have hgeQ : Q₀ / μ ≤ totalPop (y s) :=
          (le_max_right (totalPop x₀) (Q₀ / μ)).trans hgt.le
        have hμN : Q₀ ≤ μ * totalPop (y s) := by
          have := mul_le_mul_of_nonneg_left hgeQ hμ.le; rwa [mul_div_cancel₀ Q₀ hμ.ne'] at this
        have hy3 : 0 ≤ y s 3 := ODE.mem_nonnegOrthant_iff.mp (hy_pos s hs).1 3
        nlinarith
      · intro s _ _
        exact totalPop_controlledHivField _ _ _ _ _ _ _ _ _ _ _ _ (y s) (u s)
    refine hf.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont fun t ht ↦ ?_
    rw [hy_eq t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact (localClampedField_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ _ _ _ _
      (hy_strip s ⟨hs.1, hs.2.trans ht.2⟩) (u s)).symm

/-! ### Section 7: Fleming–Rishel Conditions (C1)–(C4) -/

/-- **Fleming–Rishel condition (C1)**: the set of admissible control-state pairs solving system (4)
on $[0, T]$ is nonempty. -/
theorem flemingRishel_C1_nonempty
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ T : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 4))
    (hN₀ : 0 < totalPop x₀) :
    ∃ u ∈ admissibleControlSet T, ∃ x : ℝ → EuclideanSpace ℝ (Fin 4),
      AbsolutelyContinuousOnInterval x 0 T ∧
      x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x t)) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ +
        ∫ s in (0 : ℝ)..t,
          controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x s) (u s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt x (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x t) (u t)) t) := by
  let u₀ : ℝ → (Fin 3 → ℝ) := fun _ _ ↦ 0
  have hu₀ : u₀ ∈ admissibleControlSet T :=
    mem_admissibleControlSet_iff.mpr
      ⟨aestronglyMeasurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨x, hx_ac, hx_init, hx_strip, hx_eq, hx_deriv, _⟩ :=
    existsUnique_controlled_trajectory hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hT hx₀ hN₀ hu₀
  have hN_min_pos : 0 < min (totalPop x₀) (Q₀ / (μ + α)) :=
    lt_min hN₀ (div_pos hQ₀ (by linarith))
  refine ⟨u₀, hu₀, x, hx_ac, hx_init, fun t ht ↦ ?_, hx_eq, hx_deriv⟩
  exact ⟨ODE.mem_nonnegOrthant_iff.mpr fun i ↦
      ((mem_invariantPopStrip_iff.mp (hx_strip t ht)).1 i).1,
    totalPop_pos_of_mem_invariantPopStrip hN_min_pos (hx_strip t ht)⟩

/-- **Fleming–Rishel condition (C2)**: the pointwise control cube $[0, 1]^3$ is convex, compact,
and closed, and the admissible control set $U$ is convex. -/
theorem flemingRishel_C2_convex_compact_closed (T : ℝ) :
    Convex ℝ controlValueBox ∧ IsCompact controlValueBox ∧ IsClosed controlValueBox ∧
      Convex ℝ (admissibleControlSet T) := by
  have hconv_box : Convex ℝ controlValueBox := by
    rw [controlValueBox_def]; exact convex_pi fun _ _ ↦ convex_Icc (0 : ℝ) 1
  have hcomp_box : IsCompact controlValueBox := by
    rw [controlValueBox_def]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine ⟨hconv_box, hcomp_box, hcomp_box.isClosed, ?_⟩
  intro u hu v hv a b ha hb hab
  rw [admissibleControlSet_def] at hu hv ⊢
  exact ⟨(hu.1.const_smul a).add (hv.1.const_smul b),
    fun t ht ↦ hconv_box (hu.2 t ht) (hv.2 t ht) ha hb hab⟩

/-- **Fleming–Rishel condition (C3)**: the controlled right-hand side is affine in the control
vector $u$, continuous on the compact product `invariantPopStrip N_min N_max ×ˢ controlValueBox`,
and uniformly bounded in norm thereon. -/
theorem flemingRishel_C3_controlAffine_bounded
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ) {N_min : ℝ} (hN_min : 0 < N_min) (N_max : ℝ) :
    (∀ x u, controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u =
        controlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ x +
          ∑ k : Fin 3, u k • controlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π k x) ∧
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin 4) × (Fin 3 → ℝ) ↦
          controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ p.1 p.2)
        (invariantPopStrip N_min N_max ×ˢ controlValueBox) ∧
      ∃ C ≥ 0, ∀ x ∈ invariantPopStrip N_min N_max, ∀ u ∈ controlValueBox,
        ‖controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u‖ ≤ C := by
  have hch : ∀ k : Fin 3, Continuous (fun p : EuclideanSpace ℝ (Fin 4) × (Fin 3 → ℝ) ↦
      p.2 k • clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max k p.1) := fun k ↦
    ((continuous_apply k).comp continuous_snd).smul
      ((continuous_clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π hN_min N_max k).comp
        continuous_fst)
  have hcont_clamped : Continuous
      (fun p : EuclideanSpace ℝ (Fin 4) × (Fin 3 → ℝ) ↦
        clampedControlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ N_min N_max p.1 +
          (p.2 0 • clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max 0 p.1 +
            p.2 1 • clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max 1 p.1 +
            p.2 2 • clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max 2 p.1)) :=
    ((continuous_clampedControlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ hN_min N_max).comp
      continuous_fst).add (((hch 0).add (hch 1)).add (hch 2))
  have hcont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin 4) × (Fin 3 → ℝ) ↦
        controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ p.1 p.2)
      (invariantPopStrip N_min N_max ×ˢ controlValueBox) := by
    refine hcont_clamped.continuousOn.congr fun p hp ↦ ?_
    dsimp only
    rw [controlledHivField_eq_controlAffine, Fin.sum_univ_three,
      clampedControlledDriftF0_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ _ _ hp.1,
      clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 0 hp.1,
      clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 1 hp.1,
      clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 2 hp.1]
  have hcomp : IsCompact (invariantPopStrip N_min N_max ×ˢ controlValueBox) :=
    (isCompact_invariantPopStrip N_min N_max).prod (flemingRishel_C2_convex_compact_closed 0).2.1
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨controlledHivField_eq_controlAffine Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ, hcont,
    max 0 C, le_max_left 0 C, fun x hx u hu ↦ (hC (x, u) ⟨hx, hu⟩).trans (le_max_right 0 C)⟩

/-- **Fleming–Rishel condition (C4)**: the running cost integrand $L(x, u)$ is convex in $u$ on
$[0, 1]^3$ and satisfies the quadratic coercivity lower bound
$c_1 (u_1^2 + u_2^2 + u_3^2) - c_2 \le L(x, u)$ with $c_1, c_2 > 0$. -/
theorem flemingRishel_C4_convex_coercive
    {a b₁ b₂ b₃ : ℝ} (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    (∀ x : EuclideanSpace ℝ (Fin 4),
      ConvexOn ℝ controlValueBox (fun u ↦ controlRunningCost a b₁ b₂ b₃ x u)) ∧
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ x ∈ ODE.nonnegOrthant (Fin 4), ∀ u : Fin 3 → ℝ,
        c₁ * ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) - c₂ ≤ controlRunningCost a b₁ b₂ b₃ x u := by
  refine ⟨fun x ↦ ⟨(flemingRishel_C2_convex_compact_closed 0).1, ?_⟩,
    min b₁ (min b₂ b₃), lt_min hb₁ (lt_min hb₂ hb₃), 1, zero_lt_one, ?_⟩
  · intro u _ v _ s t hs ht hst
    simp only [smul_eq_mul, controlRunningCost_apply, Pi.add_apply, Pi.smul_apply]
    have hsq : ∀ r q : ℝ, (s * r + t * q) ^ 2 ≤ s * r ^ 2 + t * q ^ 2 := fun r q ↦ by
      have hid : s * r ^ 2 + t * q ^ 2 - (s * r + t * q) ^ 2 = s * t * (r - q) ^ 2 := by
        have hs' : s = 1 - t := by linarith
        rw [hs']; ring
      nlinarith [sq_nonneg (r - q), mul_nonneg hs ht]
    have h0 := mul_le_mul_of_nonneg_left (hsq (u 0) (v 0)) hb₁.le
    have h1 := mul_le_mul_of_nonneg_left (hsq (u 1) (v 1)) hb₂.le
    have h2 := mul_le_mul_of_nonneg_left (hsq (u 2) (v 2)) hb₃.le
    have ha_eq : a * x 1 = s * (a * x 1) + t * (a * x 1) := by
      have : (s + t) * (a * x 1) = a * x 1 := by rw [hst, one_mul]
      linarith
    linarith
  · intro x hx u
    rw [controlRunningCost_apply]
    have hx1 : 0 ≤ a * x 1 := mul_nonneg ha (ODE.mem_nonnegOrthant_iff.mp hx 1)
    have h0 : min b₁ (min b₂ b₃) * (u 0) ^ 2 ≤ b₁ * (u 0) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h1 : min b₁ (min b₂ b₃) * (u 1) ^ 2 ≤ b₂ * (u 1) ^ 2 :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg _)
    have h2 : min b₁ (min b₂ b₃) * (u 2) ^ 2 ≤ b₃ * (u 2) ^ 2 :=
      mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)
    linarith

/-! ### Section 7: Lemma 2 — Existence of an Optimal Control -/

private def epiControlSet : Set (Fin 6 → ℝ) :=
  {v | (∀ k : Fin 6, v k ∈ Icc (0 : ℝ) 1) ∧
    (v 0) ^ 2 ≤ v 3 ∧ (v 1) ^ 2 ≤ v 4 ∧ (v 2) ^ 2 ≤ v 5}

private lemma zero_mem_epiControlSet : (0 : Fin 6 → ℝ) ∈ epiControlSet := by
  refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_⟩ <;> norm_num

private lemma isCompact_epiControlSet : IsCompact epiControlSet := by
  have hcube : IsCompact (Set.pi Set.univ fun _ : Fin 6 ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed : IsClosed epiControlSet := by
    have heq : epiControlSet =
        (Set.pi Set.univ fun _ : Fin 6 ↦ Icc (0 : ℝ) 1) ∩
          ({v : Fin 6 → ℝ | (v 0) ^ 2 ≤ v 3} ∩
            ({v : Fin 6 → ℝ | (v 1) ^ 2 ≤ v 4} ∩ {v : Fin 6 → ℝ | (v 2) ^ 2 ≤ v 5})) := by
      ext v
      simp only [epiControlSet, mem_inter_iff, Set.mem_ofPred_eq, Set.mem_pi, mem_univ,
        true_implies]
    rw [heq]
    refine hcube.isClosed.inter
      ((isClosed_le ((continuous_apply 0).pow 2) (continuous_apply 3)).inter
        ((isClosed_le ((continuous_apply 1).pow 2) (continuous_apply 4)).inter
          (isClosed_le ((continuous_apply 2).pow 2) (continuous_apply 5))))
  exact hcube.of_isClosed_subset hclosed fun v hv k _ ↦ hv.1 k

private lemma convex_epiControlSet : Convex ℝ epiControlSet := by
  intro v hv w hw s t hs ht hst
  have hsq : ∀ r q : ℝ, (s * r + t * q) ^ 2 ≤ s * r ^ 2 + t * q ^ 2 := fun r q ↦ by
    have hid : s * r ^ 2 + t * q ^ 2 - (s * r + t * q) ^ 2 = s * t * (r - q) ^ 2 := by
      have hs' : s = 1 - t := by linarith
      rw [hs']; ring
    nlinarith [sq_nonneg (r - q), mul_nonneg hs ht]
  refine ⟨fun k ↦ convex_Icc (0 : ℝ) 1 (hv.1 k) (hw.1 k) hs ht hst, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (s * v 0 + t * w 0) ^ 2 ≤ s * (v 0) ^ 2 + t * (w 0) ^ 2 := hsq _ _
      _ ≤ s * v 3 + t * w 3 := add_le_add (mul_le_mul_of_nonneg_left hv.2.1 hs)
          (mul_le_mul_of_nonneg_left hw.2.1 ht)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (s * v 1 + t * w 1) ^ 2 ≤ s * (v 1) ^ 2 + t * (w 1) ^ 2 := hsq _ _
      _ ≤ s * v 4 + t * w 4 := add_le_add (mul_le_mul_of_nonneg_left hv.2.2.1 hs)
          (mul_le_mul_of_nonneg_left hw.2.2.1 ht)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (s * v 2 + t * w 2) ^ 2 ≤ s * (v 2) ^ 2 + t * (w 2) ^ 2 := hsq _ _
      _ ≤ s * v 5 + t * w 5 := add_le_add (mul_le_mul_of_nonneg_left hv.2.2.2 hs)
          (mul_le_mul_of_nonneg_left hw.2.2.2 ht)

private def liftControl (w : Fin 3 → ℝ) (k : Fin 6) : ℝ :=
  match k with
  | ⟨0, _⟩ => w 0
  | ⟨1, _⟩ => w 1
  | ⟨2, _⟩ => w 2
  | ⟨3, _⟩ => (w 0) ^ 2
  | ⟨4, _⟩ => (w 1) ^ 2
  | ⟨5, _⟩ => (w 2) ^ 2

private lemma continuous_liftControl : Continuous liftControl := by
  refine continuous_pi fun k ↦ ?_
  fin_cases k
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact (continuous_apply 0).pow 2
  · exact (continuous_apply 1).pow 2
  · exact (continuous_apply 2).pow 2

private lemma liftControl_mem_epiControlSet {w : Fin 3 → ℝ} (hw : w ∈ controlValueBox) :
    liftControl w ∈ epiControlSet := by
  have hw' := mem_controlValueBox_iff.mp hw
  have hsq : ∀ k : Fin 3, (w k) ^ 2 ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨sq_nonneg _, by nlinarith [(hw' k).1, (hw' k).2]⟩
  refine ⟨fun k ↦ ?_, le_rfl, le_rfl, le_rfl⟩
  fin_cases k
  · exact hw' 0
  · exact hw' 1
  · exact hw' 2
  · exact hsq 0
  · exact hsq 1
  · exact hsq 2

private lemma runningCost_le_bound {a b₁ b₂ b₃ N_min N_max : ℝ}
    (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ invariantPopStrip N_min N_max)
    {u : Fin 3 → ℝ} (hu : ∀ k : Fin 3, u k ∈ Icc (0 : ℝ) 1) :
    0 ≤ controlRunningCost a b₁ b₂ b₃ x u ∧
      controlRunningCost a b₁ b₂ b₃ x u ≤ a * N_max + b₁ + b₂ + b₃ := by
  have hx1 := (mem_invariantPopStrip_iff.mp hx).1 1
  rw [controlRunningCost_apply]
  refine ⟨by have := hx1.1; positivity, ?_⟩
  have hax : a * x 1 ≤ a * N_max := mul_le_mul_of_nonneg_left hx1.2 ha
  have h0 : (u 0) ^ 2 ≤ 1 := by nlinarith [(hu 0).1, (hu 0).2]
  have h1 : (u 1) ^ 2 ≤ 1 := by nlinarith [(hu 1).1, (hu 1).2]
  have h2 : (u 2) ^ 2 ≤ 1 := by nlinarith [(hu 2).1, (hu 2).2]
  nlinarith

private lemma integrableOn_controlRunningCost {a b₁ b₂ b₃ T N_min N_max : ℝ}
    (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃)
    {x : ℝ → EuclideanSpace ℝ (Fin 4)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_strip : ∀ t ∈ Icc 0 T, x t ∈ invariantPopStrip N_min N_max)
    {u : ℝ → (Fin 3 → ℝ)} (hu : u ∈ admissibleControlSet T) :
    IntegrableOn (fun s ↦ controlRunningCost a b₁ b₂ b₃ (x s) (u s)) (Icc 0 T) := by
  have hu_k : ∀ k : Fin 3, AEStronglyMeasurable (fun s ↦ u s k) (volume.restrict (Icc 0 T)) :=
    fun k ↦ (continuous_apply k).comp_aestronglyMeasurable (mem_admissibleControlSet_iff.mp hu).1
  have hx1 : AEStronglyMeasurable (fun s ↦ x s 1) (volume.restrict (Icc 0 T)) :=
    ((coordCLM' 1).continuous.comp_continuousOn hx_cont).aestronglyMeasurable measurableSet_Icc
  have hm : AEStronglyMeasurable
      (fun s ↦ controlRunningCost a b₁ b₂ b₃ (x s) (u s)) (volume.restrict (Icc 0 T)) := by
    have hfn : (fun s ↦ controlRunningCost a b₁ b₂ b₃ (x s) (u s)) =
        fun s ↦ a * x s 1 + b₁ * (u s 0) ^ 2 + b₂ * (u s 1) ^ 2 + b₃ * (u s 2) ^ 2 :=
      funext fun s ↦ controlRunningCost_apply _ _ _ _ _ _
    rw [hfn]
    exact (((hx1.const_mul a).add (((hu_k 0).pow 2).const_mul b₁)).add
      (((hu_k 1).pow 2).const_mul b₂)).add (((hu_k 2).pow 2).const_mul b₃)
  refine IntegrableOn.of_bound measure_Icc_lt_top hm (a * N_max + b₁ + b₂ + b₃) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hb := runningCost_le_bound ha hb₁ hb₂ hb₃ (hx_strip s hs)
    ((mem_admissibleControlSet_iff.mp hu).2 s hs)
  rw [Real.norm_of_nonneg hb.1]
  exact hb.2

/-- **Lemma 2 (Existence of an optimal control for the HIV/AIDS system)**. Under positive
recruitment $Q_0 > 0$, positive natural death rate $\mu > 0$, nonnegative epidemiological rates,
nonnegative infection weight $a \ge 0$, positive control weights $b_1, b_2, b_3 > 0$, positive
horizon $T > 0$, and nonnegative initial state $x_0$ with $N(x_0) > 0$, there exists an
admissible control $u^* \in U$ and associated state trajectory $x^*$ minimizing the quadratic
objective functional $J(x, u)$ over all admissible control-state pairs solving system (4) on
$[0, T]$. -/
theorem exists_optimal_control
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ T : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 4))
    (hN₀ : 0 < totalPop x₀) :
    ∃ u_star ∈ admissibleControlSet T, ∃ x_star : ℝ → EuclideanSpace ℝ (Fin 4),
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      x_star 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x_star t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x_star t)) ∧
      (∀ t ∈ Icc 0 T, x_star t = x₀ +
        ∫ s in (0 : ℝ)..t,
          controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_star s) (u_star s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt x_star
          (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_star t) (u_star t)) t) ∧
      ∀ u ∈ admissibleControlSet T, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
        ContinuousOn x (Icc 0 T) → x 0 = x₀ →
        (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x t)) →
        (∀ t ∈ Icc 0 T, x t = x₀ +
          ∫ s in (0 : ℝ)..t,
            controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x s) (u s)) →
        controlObjective a b₁ b₂ b₃ T x_star u_star ≤ controlObjective a b₁ b₂ b₃ T x u := by
  classical
  let N_min : ℝ := min (totalPop x₀) (Q₀ / (μ + α))
  let N_max : ℝ := max (totalPop x₀) (Q₀ / μ)
  have hN_min_pos : 0 < N_min := lt_min hN₀ (div_pos hQ₀ (by linarith))
  have hN_max_pos : 0 < N_max := lt_of_lt_of_le hN₀ (le_max_left _ _)
  let isAdmPair : (ℝ → Fin 3 → ℝ) → (ℝ → EuclideanSpace ℝ (Fin 4)) → Prop :=
    fun u x ↦ u ∈ admissibleControlSet T ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x t)) ∧
      (∀ t ∈ Icc 0 T, x t = x₀ +
        ∫ s in (0 : ℝ)..t,
          controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x s) (u s))
  let S_val : Set ℝ := {J | ∃ u x, isAdmPair u x ∧ J = controlObjective a b₁ b₂ b₃ T x u}
  have hS_ne : S_val.Nonempty := by
    obtain ⟨u, hu, x, hx_ac, hx0, hxpos, hxeq, _⟩ :=
      flemingRishel_C1_nonempty hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hT.le hx₀ hN₀
    have hx_cont : ContinuousOn x (Icc 0 T) := by
      simpa only [uIcc_of_le hT.le] using hx_ac.continuousOn
    exact ⟨controlObjective a b₁ b₂ b₃ T x u, u, x, ⟨hu, hx_cont, hx0, hxpos, hxeq⟩, rfl⟩
  have hS_bdd : BddBelow S_val := by
    refine ⟨0, ?_⟩
    rintro J ⟨u, x, ⟨_, _, _, hxpos, _⟩, rfl⟩
    rw [controlObjective_def]
    refine intervalIntegral.integral_nonneg hT.le fun t ht ↦ ?_
    rw [controlRunningCost_apply]
    have hx1 : 0 ≤ x t 1 := ODE.mem_nonnegOrthant_iff.mp (hxpos t ht).1 1
    positivity
  let J_inf : ℝ := sInf S_val
  have hseq_ex : ∀ j : ℕ, ∃ p : (ℝ → Fin 3 → ℝ) × (ℝ → EuclideanSpace ℝ (Fin 4)),
      isAdmPair p.1 p.2 ∧
        controlObjective a b₁ b₂ b₃ T p.2 p.1 < J_inf + 1 / ((j : ℝ) + 1) := fun j ↦ by
    have hlt : J_inf < J_inf + 1 / ((j : ℝ) + 1) := lt_add_of_pos_right J_inf (by positivity)
    obtain ⟨J, ⟨u, x, hadm, rfl⟩, hJ⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨(u, x), hadm, hJ⟩
  choose p_seq hp_adm hp_lt using hseq_ex
  let u_seq : ℕ → ℝ → (Fin 3 → ℝ) := fun j ↦ (p_seq j).1
  let x_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4) := fun j ↦ (p_seq j).2
  have hx_seq_strip : ∀ j, ∀ t ∈ Icc 0 T, x_seq j t ∈ invariantPopStrip N_min N_max := by
    intro j t ht
    obtain ⟨x_can, _, _, hx_can_strip, _, _, hx_uniq⟩ :=
      existsUnique_controlled_trajectory hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hT.le
        hx₀ hN₀ (hp_adm j).1
    rw [hx_uniq (x_seq j) (hp_adm j).2.1 (hp_adm j).2.2.2.1 (hp_adm j).2.2.2.2 ht]
    exact hx_can_strip t ht
  let v_seq : ℕ → ℝ → (Fin 6 → ℝ) := fun j t ↦ liftControl (u_seq j t)
  have hv_meas : ∀ j, AEStronglyMeasurable (v_seq j) (volume.restrict (Icc 0 T)) := fun j ↦
    continuous_liftControl.comp_aestronglyMeasurable
      (mem_admissibleControlSet_iff.mp (hp_adm j).1).1
  have hv_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T), v_seq j t ∈ epiControlSet := fun j ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact liftControl_mem_epiControlSet
      (mem_controlValueBox_iff.mpr ((mem_admissibleControlSet_iff.mp (hp_adm j).1).2 t ht))
  have hcost_int : ∀ j, IntegrableOn
      (fun s ↦ controlRunningCost a b₁ b₂ b₃ (x_seq j s) (u_seq j s)) (Icc 0 T) := fun j ↦
    integrableOn_controlRunningCost ha hb₁ hb₂ hb₃ (hp_adm j).2.1 (hx_seq_strip j) (hp_adm j).1
  let z_seq : ℕ → ℝ → ℝ := fun j t ↦
    ∫ s in (0 : ℝ)..t, controlRunningCost a b₁ b₂ b₃ (x_seq j s) (u_seq j s)
  let y_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun j t ↦ (x_seq j t, z_seq j t)
  let F₀_aug : EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun p ↦
    (clampedControlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ N_min N_max p.1,
      a * clampPopState N_max p.1 1)
  let F_aug : Fin 6 → EuclideanSpace ℝ (Fin 4) × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun k p ↦
    match k with
    | ⟨0, _⟩ => (clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max 0 p.1, (0 : ℝ))
    | ⟨1, _⟩ => (clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max 1 p.1, (0 : ℝ))
    | ⟨2, _⟩ => (clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π N_min N_max 2 p.1, (0 : ℝ))
    | ⟨3, _⟩ => ((0 : EuclideanSpace ℝ (Fin 4)), b₁)
    | ⟨4, _⟩ => ((0 : EuclideanSpace ℝ (Fin 4)), b₂)
    | ⟨5, _⟩ => ((0 : EuclideanSpace ℝ (Fin 4)), b₃)
  have hF₀_cont : Continuous F₀_aug :=
    ((continuous_clampedControlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ hN_min_pos N_max).comp
      continuous_fst).prodMk
      (continuous_const.mul (((coordCLM' 1).continuous.comp (continuous_clampPopState N_max)).comp
        continuous_fst))
  have hF_cont : ∀ k : Fin 6, Continuous (F_aug k) := by
    intro k
    fin_cases k
    · exact ((continuous_clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π hN_min_pos N_max 0).comp
        continuous_fst).prodMk continuous_const
    · exact ((continuous_clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π hN_min_pos N_max 1).comp
        continuous_fst).prodMk continuous_const
    · exact ((continuous_clampedControlledChannelF β₁ β₂ β₃ c₁ c₂ c₃ θ π hN_min_pos N_max 2).comp
        continuous_fst).prodMk continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hy_bdd : ∃ R, ∀ j, ∀ t ∈ Icc 0 T, ‖y_seq j t‖ ≤ R := by
    refine ⟨max (2 * N_max) (T * (a * N_max + b₁ + b₂ + b₃)), fun j t ht ↦ ?_⟩
    rw [Prod.norm_def]
    refine max_le_max ?_ ?_
    · have hM : 0 ≤ 2 * N_max := by positivity
      rw [← sq_le_sq₀ (norm_nonneg _) hM, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      have hst := (mem_invariantPopStrip_iff.mp (hx_seq_strip j t ht)).1
      nlinarith [(hst 0).1, (hst 0).2, (hst 1).1, (hst 1).2,
        (hst 2).1, (hst 2).2, (hst 3).1, (hst 3).2]
    · have hlo : 0 ≤ z_seq j t :=
        intervalIntegral.integral_nonneg ht.1 fun s hs ↦
          (runningCost_le_bound ha hb₁ hb₂ hb₃
            (hx_seq_strip j s ⟨hs.1, hs.2.trans ht.2⟩)
            ((mem_admissibleControlSet_iff.mp (hp_adm j).1).2 s ⟨hs.1, hs.2.trans ht.2⟩)).1
      have hhi : z_seq j t ≤ T * (a * N_max + b₁ + b₂ + b₃) := by
        have hint : IntervalIntegrable
            (fun s ↦ controlRunningCost a b₁ b₂ b₃ (x_seq j s) (u_seq j s)) volume 0 t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hcost_int j).mono_set (Icc_subset_Icc_right ht.2))
        have hle := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
          fun s hs ↦ (runningCost_le_bound ha hb₁ hb₂ hb₃
            (hx_seq_strip j s ⟨hs.1, hs.2.trans ht.2⟩)
            ((mem_admissibleControlSet_iff.mp (hp_adm j).1).2 s ⟨hs.1, hs.2.trans ht.2⟩)).2
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
      rw [Real.norm_of_nonneg hlo]; exact hhi
  have hy_eq : ∀ j, ∀ t ∈ Icc 0 T, y_seq j t = y_seq j 0 +
      ∫ s in (0 : ℝ)..t, (F₀_aug (y_seq j s) + ∑ k : Fin 6, v_seq j s k • F_aug k (y_seq j s)) := by
    intro j t ht
    have hfst_int : IntervalIntegrable
        (fun s ↦ controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_seq j s) (u_seq j s))
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((integrableOn_controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ
          (hp_adm j).2.1 (fun s hs ↦ ((hp_adm j).2.2.2.1 s hs).2.ne') (hp_adm j).1).mono_set
          (Icc_subset_Icc_right ht.2))
    have hsnd_int : IntervalIntegrable
        (fun s ↦ controlRunningCost a b₁ b₂ b₃ (x_seq j s) (u_seq j s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hcost_int j).mono_set (Icc_subset_Icc_right ht.2))
    have hcongr : EqOn
        (fun s ↦ F₀_aug (y_seq j s) + ∑ k : Fin 6, v_seq j s k • F_aug k (y_seq j s))
        (fun s ↦ (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_seq j s) (u_seq j s),
          controlRunningCost a b₁ b₂ b₃ (x_seq j s) (u_seq j s))) (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hst := hx_seq_strip j s ⟨hs.1, hs.2.trans ht.2⟩
      apply Prod.ext
      · simp only [Fin.sum_univ_six, F₀_aug, F_aug, y_seq, v_seq, liftControl, Prod.fst_add,
          Prod.smul_fst, smul_zero, add_zero]
        rw [clampedControlledDriftF0_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ _ _ hst,
          clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 0 hst,
          clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 1 hst,
          clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 2 hst,
          controlledHivField_eq_controlAffine, Fin.sum_univ_three]
      · simp only [Fin.sum_univ_six, F₀_aug, F_aug, y_seq, v_seq, liftControl, Prod.snd_add,
          Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, zero_add, clampPopState_eq_self hst,
          controlRunningCost_apply]
        ring
    rw [intervalIntegral.integral_congr hcongr]
    have hprod_int : IntervalIntegrable
        (fun s ↦ (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_seq j s) (u_seq j s),
          controlRunningCost a b₁ b₂ b₃ (x_seq j s) (u_seq j s))) volume 0 t :=
      ⟨hfst_int.1.prodMk hsnd_int.1, hfst_int.2.prodMk hsnd_int.2⟩
    apply Prod.ext
    · have h1 := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℝ) hprod_int
      simp only [ContinuousLinearMap.coe_fst'] at h1
      dsimp only [y_seq]
      rw [Prod.fst_add, ← h1]
      dsimp only [x_seq]
      rw [(hp_adm j).2.2.1]
      exact (hp_adm j).2.2.2.2 t ht
    · have h2 := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ) hprod_int
      simp only [ContinuousLinearMap.coe_snd'] at h2
      dsimp only [y_seq]
      rw [Prod.snd_add, ← h2]
      dsimp only [z_seq]
      simp only [intervalIntegral.integral_same, zero_add]
  obtain ⟨φ, y_lim, v_lim, hφ_mono, hv_lim_meas, hv_lim_mem, hy_lim_ac, hy_unif, hy_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT
      isCompact_epiControlSet convex_epiControlSet hF₀_cont hF_cont hv_meas hv_mem hy_bdd hy_eq
  let v_clean : ℝ → (Fin 6 → ℝ) := fun t ↦ if v_lim t ∈ epiControlSet then v_lim t else 0
  have hv_ae_eq : v_clean =ᵐ[volume.restrict (Icc 0 T)] v_lim := by
    filter_upwards [hv_lim_mem] with t ht
    exact ite_eq_left_iff.mpr fun h ↦ (h ht).elim
  have hv_clean_meas : AEStronglyMeasurable v_clean (volume.restrict (Icc 0 T)) :=
    hv_lim_meas.congr hv_ae_eq.symm
  have hv_clean_mem : ∀ t, v_clean t ∈ epiControlSet := fun t ↦ by
    dsimp only [v_clean]; split_ifs with h <;> [exact h; exact zero_mem_epiControlSet]
  let u_star : ℝ → (Fin 3 → ℝ) := fun t ↦ ![v_clean t 0, v_clean t 1, v_clean t 2]
  have hu_star : u_star ∈ admissibleControlSet T := by
    refine mem_admissibleControlSet_iff.mpr ⟨?_, fun t _ k ↦ ?_⟩
    · have hproj : Continuous (fun w : Fin 6 → ℝ ↦ (![w 0, w 1, w 2] : Fin 3 → ℝ)) := by
        refine continuous_pi fun k ↦ ?_
        fin_cases k
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_apply 2
      exact hproj.comp_aestronglyMeasurable hv_clean_meas
    · fin_cases k
      · exact (hv_clean_mem t).1 0
      · exact (hv_clean_mem t).1 1
      · exact (hv_clean_mem t).1 2
  let x_lim : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ (y_lim t).1
  let z_lim : ℝ → ℝ := fun t ↦ (y_lim t).2
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hy_lim_ac.continuousOn
  have hx_lim_tend : ∀ t ∈ Icc 0 T, Tendsto (fun r ↦ x_seq (φ r) t) atTop (𝓝 (x_lim t)) :=
    fun t ht ↦ continuous_fst.continuousAt.tendsto.comp (hy_unif.tendsto_at ht)
  have hz_lim_tend : ∀ t ∈ Icc 0 T, Tendsto (fun r ↦ z_seq (φ r) t) atTop (𝓝 (z_lim t)) :=
    fun t ht ↦ continuous_snd.continuousAt.tendsto.comp (hy_unif.tendsto_at ht)
  have hx_lim_0 : x_lim 0 = x₀ := by
    have h0 := hx_lim_tend 0 ⟨le_rfl, hT.le⟩
    have hc : (fun r ↦ x_seq (φ r) 0) = fun _ ↦ x₀ := funext fun r ↦ (hp_adm (φ r)).2.2.1
    rw [hc] at h0; exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hz_lim_0 : z_lim 0 = 0 := by
    have h0 := hz_lim_tend 0 ⟨le_rfl, hT.le⟩
    have hc : (fun r ↦ z_seq (φ r) 0) = fun _ ↦ 0 :=
      funext fun _ ↦ intervalIntegral.integral_same
    rw [hc] at h0; exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hx_lim_strip : ∀ t ∈ Icc 0 T, x_lim t ∈ invariantPopStrip N_min N_max := fun t ht ↦
    (isClosed_invariantPopStrip N_min N_max).mem_of_tendsto (hx_lim_tend t ht)
      (Filter.Eventually.of_forall fun r ↦ hx_seq_strip (φ r) t ht)
  have hx_lim_cont : ContinuousOn x_lim (Icc 0 T) := continuous_fst.comp_continuousOn hy_lim_cont
  have haug_k : ∀ k : Fin 6,
      IntegrableOn (fun s ↦ v_clean s k • F_aug k (y_lim s)) (Icc 0 T) := by
    intro k
    have hFk := (hF_cont k).comp_continuousOn hy_lim_cont
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFk
    have hvk : AEStronglyMeasurable (fun s ↦ v_clean s k) (volume.restrict (Icc 0 T)) :=
      (continuous_apply k).comp_aestronglyMeasurable hv_clean_meas
    refine IntegrableOn.of_bound measure_Icc_lt_top
      (hvk.smul (hFk.aestronglyMeasurable measurableSet_Icc)) (max 0 C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_smul, Real.norm_eq_abs]
    have hv_k := (hv_clean_mem s).1 k
    have habs : |v_clean s k| ≤ 1 := abs_le.mpr ⟨by linarith [hv_k.1], hv_k.2⟩
    calc |v_clean s k| * ‖F_aug k (y_lim s)‖
      _ ≤ 1 * max 0 C := mul_le_mul habs ((hC s hs).trans (le_max_right 0 C))
            (norm_nonneg _) zero_le_one
      _ = max 0 C := one_mul _
  have haug_int : IntegrableOn
      (fun s ↦ F₀_aug (y_lim s) + ∑ k : Fin 6, v_clean s k • F_aug k (y_lim s)) (Icc 0 T) := by
    have htot : (fun s ↦ F₀_aug (y_lim s) + ∑ k : Fin 6, v_clean s k • F_aug k (y_lim s)) =
        fun s ↦ F₀_aug (y_lim s) +
          (v_clean s 0 • F_aug 0 (y_lim s) + (v_clean s 1 • F_aug 1 (y_lim s) +
            (v_clean s 2 • F_aug 2 (y_lim s) + (v_clean s 3 • F_aug 3 (y_lim s) +
              (v_clean s 4 • F_aug 4 (y_lim s) + v_clean s 5 • F_aug 5 (y_lim s)))))) := by
      funext s; simp only [Fin.sum_univ_six, add_assoc]
    rw [htot]
    exact (hF₀_cont.comp_continuousOn hy_lim_cont).integrableOn_Icc.add
      ((haug_k 0).add ((haug_k 1).add ((haug_k 2).add
        ((haug_k 3).add ((haug_k 4).add (haug_k 5))))))
  have hy_lim_clean : ∀ t ∈ Icc 0 T, y_lim t = y_lim 0 +
      ∫ s in (0 : ℝ)..t, (F₀_aug (y_lim s) + ∑ k : Fin 6, v_clean s k • F_aug k (y_lim s)) := by
    intro t ht
    rw [hy_lim_eq t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : volume.restrict (uIoc 0 t) ≤ volume.restrict (Icc 0 T) := by
      rw [uIoc_of_le ht.1]
      exact Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl
    filter_upwards [ae_imp_of_ae_restrict (ae_mono hsub hv_ae_eq)] with s hs hsm
    rw [hs hsm]
  have hx_lim_eq : ∀ t ∈ Icc 0 T, x_lim t = x₀ +
      ∫ s in (0 : ℝ)..t,
        controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_lim s) (u_star s) := by
    intro t ht
    have hint_t : IntervalIntegrable
        (fun s ↦ F₀_aug (y_lim s) + ∑ k : Fin 6, v_clean s k • F_aug k (y_lim s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (haug_int.mono_set (Icc_subset_Icc_right ht.2))
    have h1 := congrArg (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℝ)
      (hy_lim_clean t ht)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_t] at h1
    simp only [ContinuousLinearMap.coe_fst'] at h1
    change x_lim t = x_lim 0 + _ at h1
    rw [h1, hx_lim_0]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hst := hx_lim_strip s ⟨hs.1, hs.2.trans ht.2⟩
    simp only [Fin.sum_univ_six, F₀_aug, F_aug, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]
    rw [clampedControlledDriftF0_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ _ _ hst,
      clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 0 hst,
      clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 1 hst,
      clampedControlledChannelF_eq_on_invariantPopStrip _ _ _ _ _ _ _ _ 2 hst,
      controlledHivField_eq_controlAffine, Fin.sum_univ_three]
    change controlledDriftF0 Q₀ β₁ β₂ β₃ c₁ c₂ c₃ δ α μ (x_lim s) + _ = _
    simp only [u_star, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  have hz_lim_T : z_lim T = ∫ s in (0 : ℝ)..T,
      (a * x_lim s 1 + b₁ * v_clean s 3 + b₂ * v_clean s 4 + b₃ * v_clean s 5) := by
    have hint_T : IntervalIntegrable
        (fun s ↦ F₀_aug (y_lim s) + ∑ k : Fin 6, v_clean s k • F_aug k (y_lim s)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr haug_int
    have h2 := congrArg (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ)
      (hy_lim_clean T ⟨hT.le, le_rfl⟩)
    rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint_T] at h2
    simp only [ContinuousLinearMap.coe_snd'] at h2
    change z_lim T = z_lim 0 + _ at h2
    rw [h2, hz_lim_0, zero_add]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hT.le] at hs
    have hst := hx_lim_strip s hs
    simp only [Fin.sum_univ_six, F₀_aug, F_aug, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero, zero_add]
    have hcl : clampPopState N_max (y_lim s).1 = x_lim s := clampPopState_eq_self hst
    rw [hcl]
    ring
  have hJ_le_z : controlObjective a b₁ b₂ b₃ T x_lim u_star ≤ z_lim T := by
    rw [controlObjective_def, hz_lim_T]
    have hleft_int : IntervalIntegrable
        (fun s ↦ controlRunningCost a b₁ b₂ b₃ (x_lim s) (u_star s)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (integrableOn_controlRunningCost ha hb₁ hb₂ hb₃ hx_lim_cont hx_lim_strip hu_star)
    have hright_int : IntervalIntegrable
        (fun s ↦ a * x_lim s 1 + b₁ * v_clean s 3 + b₂ * v_clean s 4 + b₃ * v_clean s 5)
        volume 0 T := by
      have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).integrable_comp haug_int
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hsnd.congr ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hst := hx_lim_strip s hs
      simp only [ContinuousLinearMap.coe_snd', Fin.sum_univ_six, F₀_aug, F_aug, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, mul_zero, add_zero, zero_add]
      have hcl : clampPopState N_max (y_lim s).1 = x_lim s := clampPopState_eq_self hst
      rw [hcl]
      ring
    refine intervalIntegral.integral_mono_on hT.le hleft_int hright_int fun s _ ↦ ?_
    rw [controlRunningCost_apply]
    have hvc := hv_clean_mem s
    have h0 : (u_star s 0) ^ 2 ≤ v_clean s 3 := hvc.2.1
    have h1 : (u_star s 1) ^ 2 ≤ v_clean s 4 := hvc.2.2.1
    have h2 : (u_star s 2) ^ 2 ≤ v_clean s 5 := hvc.2.2.2
    nlinarith
  have hz_le_inf : z_lim T ≤ J_inf := by
    have h0 : Tendsto (fun r : ℕ ↦ J_inf + 1 / ((r : ℝ) + 1)) atTop (𝓝 J_inf) := by
      have hdiv : Tendsto (fun r : ℕ ↦ (1 : ℝ) / ((r : ℝ) + 1)) atTop (𝓝 0) :=
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun r ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    refine le_of_tendsto_of_tendsto (hz_lim_tend T ⟨hT.le, le_rfl⟩) h0
      (Filter.Eventually.of_forall fun r ↦ ?_)
    have hlt := hp_lt (φ r)
    have hφ_ge : (r : ℝ) + 1 ≤ (φ r : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le r) 1
    have hinv : 1 / ((φ r : ℝ) + 1) ≤ 1 / ((r : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hφ_ge
    have hz_eq : z_seq (φ r) T = controlObjective a b₁ b₂ b₃ T (x_seq (φ r)) (u_seq (φ r)) :=
      (controlObjective_def a b₁ b₂ b₃ T (x_seq (φ r)) (u_seq (φ r))).symm
    linarith
  obtain ⟨x_star, hx_ac, hx_init, hx_strip, hx_eq, hx_deriv, hx_uniq⟩ :=
    existsUnique_controlled_trajectory hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hT.le
      hx₀ hN₀ hu_star
  have hx_eqOn : EqOn x_lim x_star (Icc 0 T) :=
    hx_uniq x_lim hx_lim_cont
      (fun t ht ↦ ⟨ODE.mem_nonnegOrthant_iff.mpr fun i ↦
          ((mem_invariantPopStrip_iff.mp (hx_lim_strip t ht)).1 i).1,
        totalPop_pos_of_mem_invariantPopStrip hN_min_pos (hx_lim_strip t ht)⟩)
      hx_lim_eq
  have hobj_eq : controlObjective a b₁ b₂ b₃ T x_star u_star =
      controlObjective a b₁ b₂ b₃ T x_lim u_star := by
    rw [controlObjective_def, controlObjective_def]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hT.le] at hs
    rw [hx_eqOn hs]
  refine ⟨u_star, hu_star, x_star, hx_ac, hx_init,
    fun t ht ↦ ⟨ODE.mem_nonnegOrthant_iff.mpr fun i ↦
        ((mem_invariantPopStrip_iff.mp (hx_strip t ht)).1 i).1,
      totalPop_pos_of_mem_invariantPopStrip hN_min_pos (hx_strip t ht)⟩,
    hx_eq, hx_deriv, ?_⟩
  intro u hu x hx_cont hx0 hxpos hxeq
  have hmem : controlObjective a b₁ b₂ b₃ T x u ∈ S_val :=
    ⟨u, x, ⟨hu, hx_cont, hx0, hxpos, hxeq⟩, rfl⟩
  exact hobj_eq.le.trans (hJ_le_z.trans (hz_le_inf.trans (csInf_le hS_bdd hmem)))

end Papers.arxiv_2304_08251
