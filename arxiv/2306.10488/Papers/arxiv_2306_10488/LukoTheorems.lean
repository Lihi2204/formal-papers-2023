module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.ConvexityReduction

/-!
# Lükő Step-Chord Theorems, Affine-Regular Rigidity, and Half-Power Kernel

Formalization of Section 5 preliminaries from Shiu-Yuen Cheng and Zhongzi Wang, *Distributions of
points on non-extensible closed curves in $\mathbb{R}^3$ realizing maximum energies*
(`arXiv:2306.10488`): the half-power kernel `g_α`, Lükő's concave and quadratic step-chord theorems
(Theorems `\label{1}` and `\label{2}`), equilateral affine-regular rigidity (Lemma `\label{3}`),
and regularity-congruence equivalence for unit-edge polygons. All results are proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.10488».halfPowerKernel`: half-exponent kernel `g_α(x) = c_α f_{α/2}(x)`,
  with monotonicity (`strictMonoOn_halfPowerKernel`), concavity (`concaveOn_halfPowerKernel`,
  `strictConcaveOn_halfPowerKernel`), and step-energy bridge (`stepEnergyWithBot_powerKernel_eq`).
* `Papers.«arxiv-2306.10488».isRegular_iff_isCongruentToRegular_of_isUnitEdges`: equivalence of
  planar regularity and congruence to `Polygon.unitRegular n 0 0` for unit-edge polygons (`3 ≤ n`).
* `Papers.«arxiv-2306.10488».thm_luko_two_le`,
  `Papers.«arxiv-2306.10488».thm_luko_two_le_avg`,
  `Papers.«arxiv-2306.10488».thm_luko_two_le_avg_of_injective`,
  `Papers.«arxiv-2306.10488».thm_luko_two_eq_iff`,
  `Papers.«arxiv-2306.10488».thm_luko_two_avg_eq_iff_of_injective`,
  `Papers.«arxiv-2306.10488».thm_luko_two_eq_iff_four_two`: Theorem 5.2 (`\label{1}`).
* `Papers.«arxiv-2306.10488».thm_luko_three_le`,
  `Papers.«arxiv-2306.10488».thm_luko_three_eq_iff`: Theorem 5.3 (`\label{2}`).
* `Papers.«arxiv-2306.10488».lemma_luko_affine_rigidity`,
  `Papers.«arxiv-2306.10488».lemma_luko_affine_rigidity_space`: Lemma 5.4 (`\label{3}`).

## Source correspondence

* Section 5 (`Cheng-Wang_4.tex`, lines 682–770): Theorem `\label{1}`, Theorem `\label{2}`,
  Lemma `\label{3}`, and equations `(5.13)` (`halfPowerKernel`). See
  `README.md#formalization-notes` for the sign typo `-x^{-\alpha/2}` in `g_\alpha`
  (`Cheng-Wang_4.tex`, line 753) and the omitted `k ≥ 2` / `n = 4` strict-concavity hypotheses in
  the equality cases of Theorems `\label{1}` and `\label{2}` (`Cheng-Wang_4.tex`, lines 682–695).
-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Half-Power Kernel `g_α` and Step-Energy Bridge -/

section HalfPowerKernel

/-- Half-exponent power kernel `g_α(x) = c_α * powerKernel (α / 2) x` on `(0, ∞)`, satisfying
`powerKernel α (√x) = halfPowerKernel α x` for `0 < x`, where `c_0 = 1 / 2` and `c_α = 1` for
`α ≠ 0`. -/
noncomputable def halfPowerKernel (α x : ℝ) : ℝ :=
  (if α = 0 then (1 / 2 : ℝ) else 1) * powerKernel (α / 2) x

/-- Definitional unfolding of `halfPowerKernel`. -/
theorem halfPowerKernel_def (α x : ℝ) :
    halfPowerKernel α x = (if α = 0 then (1 / 2 : ℝ) else 1) * powerKernel (α / 2) x := by rfl

/-- Evaluation of `halfPowerKernel` for positive exponents (`0 < α`). -/
@[simp] theorem halfPowerKernel_pos {α : ℝ} (hα : 0 < α) (x : ℝ) :
    halfPowerKernel α x = x ^ (α / 2) := by
  rw [halfPowerKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne', one_mul,
    powerKernel_pos (α / 2) (half_pos hα)]

/-- Evaluation of `halfPowerKernel` at `α = 0`. -/
@[simp] theorem halfPowerKernel_zero (x : ℝ) :
    halfPowerKernel 0 x = (1 / 2 : ℝ) * Real.log x := by
  simp [halfPowerKernel_def]

/-- Evaluation of `halfPowerKernel` for negative exponents (`α < 0`). -/
@[simp] theorem halfPowerKernel_neg {α : ℝ} (hα : α < 0) (x : ℝ) :
    halfPowerKernel α x = -(x ^ (α / 2)) := by
  rw [halfPowerKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne, one_mul,
    powerKernel_neg (α / 2) (by linarith)]

/-- For every `α : ℝ`, `halfPowerKernel α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_halfPowerKernel (α : ℝ) :
    StrictMonoOn (halfPowerKernel α) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hc : 0 < (if α = 0 then (1 / 2 : ℝ) else 1) := by split_ifs <;> norm_num
  rw [halfPowerKernel_def, halfPowerKernel_def]
  exact mul_lt_mul_of_pos_left (strictMonoOn_powerKernel (α / 2) hx hy hxy) hc

/-- For every `α : ℝ`, `halfPowerKernel α` is monotone on `(0, ∞)`. -/
theorem monotoneOn_halfPowerKernel (α : ℝ) :
    MonotoneOn (halfPowerKernel α) (Set.Ioi 0) :=
  (strictMonoOn_halfPowerKernel α).monotoneOn

/-- For every `α ≤ 2`, `halfPowerKernel α` is concave on `(0, ∞)`. -/
theorem concaveOn_halfPowerKernel {α : ℝ} (hα : α ≤ 2) :
    ConcaveOn ℝ (Set.Ioi 0) (halfPowerKernel α) := by
  have hc : 0 ≤ (if α = 0 then (1 / 2 : ℝ) else 1) := by split_ifs <;> norm_num
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconc := (concaveOn_powerKernel (α := α / 2) (by linarith)).2 hx hy ha hb hab
  simp only [halfPowerKernel_def, smul_eq_mul] at hconc ⊢
  nlinarith

/-- For every `α < 2`, `halfPowerKernel α` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_halfPowerKernel {α : ℝ} (hα : α < 2) :
    StrictConcaveOn ℝ (Set.Ioi 0) (halfPowerKernel α) := by
  have hc : 0 < (if α = 0 then (1 / 2 : ℝ) else 1) := by split_ifs <;> norm_num
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hconc := (strictConcaveOn_powerKernel (α := α / 2) (by linarith)).2 hx hy hxy ha hb hab
  simp only [halfPowerKernel_def, smul_eq_mul] at hconc ⊢
  nlinarith

/-- Guarded `WithBot ℝ` bridge
`evalIoiWithBot (powerKernel α) d = evalIoiWithBot (halfPowerKernel α) (d ^ 2)` for `0 ≤ d`. -/
theorem evalIoiWithBot_powerKernel_eq_halfPowerKernel (α : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    Polygon.evalIoiWithBot (powerKernel α) d =
      Polygon.evalIoiWithBot (halfPowerKernel α) (d ^ 2) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · norm_num only
    rcases lt_or_ge 0 α with hα | hα
    · obtain ⟨hbdd₁, hinf₁⟩ := sInf_powerKernel_Ioi_of_pos hα
      obtain ⟨hbdd₂, hinf₂⟩ := sInf_powerKernel_Ioi_of_pos (half_pos hα)
      have hcongr : halfPowerKernel α = powerKernel (α / 2) := funext fun x ↦ by
        rw [halfPowerKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne', one_mul]
      rw [Polygon.evalIoiWithBot_of_nonpos_of_bddBelow _ le_rfl hbdd₁, hinf₁, hcongr,
        Polygon.evalIoiWithBot_of_nonpos_of_bddBelow _ le_rfl hbdd₂, hinf₂]
    · have hnb₁ := not_bddBelow_powerKernel_Ioi_of_nonpos hα
      have hnb₂ : ¬ BddBelow (halfPowerKernel α '' Set.Ioi 0) := by
        rintro ⟨M, hM⟩
        apply not_bddBelow_powerKernel_Ioi_of_nonpos (show α / 2 ≤ 0 by linarith)
        set c : ℝ := if α = 0 then (1 / 2 : ℝ) else 1
        have hc_pos : 0 < c := by dsimp [c]; split_ifs <;> norm_num
        refine ⟨M / c, ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        have hmx := hM ⟨x, hx, rfl⟩
        rw [halfPowerKernel_def] at hmx
        exact (div_le_iff₀' hc_pos).mpr hmx
      rw [Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow _ le_rfl hnb₁,
        Polygon.evalIoiWithBot_of_nonpos_of_not_bddBelow _ le_rfl hnb₂]
  · have hsq : 0 < d ^ 2 := sq_pos_of_pos hd_pos
    rw [Polygon.evalIoiWithBot_of_pos _ hd_pos, Polygon.evalIoiWithBot_of_pos _ hsq,
      WithBot.coe_inj]
    conv_lhs => rw [← Real.sqrt_sq hd_pos.le]
    exact (powerKernel_sqrt_eq α hsq).trans (halfPowerKernel_def α (d ^ 2)).symm

/-- Guarded `WithBot ℝ` equivalence between `stepEnergyWithBot (powerKernel α)` and
`Polygon.stepChordConcaveSumWithBot` for `halfPowerKernel α`. -/
theorem stepEnergyWithBot_powerKernel_eq {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    (α : ℝ) (k : ℕ) (poly : Polygon P n) :
    stepEnergyWithBot (powerKernel α) k poly =
      poly.stepChordConcaveSumWithBot k (halfPowerKernel α) := by
  rw [stepEnergyWithBot_def, Polygon.stepChordConcaveSumWithBot_def]
  exact Finset.sum_congr rfl fun i _ ↦
    evalIoiWithBot_powerKernel_eq_halfPowerKernel α dist_nonneg

/-- Real-valued equivalence between `stepEnergy (powerKernel α) k poly` and
`∑ i, halfPowerKernel α (dist (poly i) (poly^[k] i) ^ 2)` when `0 < α`. -/
theorem stepEnergy_powerKernel_eq_of_pos_alpha {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {α : ℝ} (hα : 0 < α) (k : ℕ) (poly : Polygon P n) :
    stepEnergy (powerKernel α) k poly =
      ∑ i : Fin n, halfPowerKernel α (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) := by
  rw [stepEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : halfPowerKernel α (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) =
      powerKernel (α / 2) (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) := by
    rw [halfPowerKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h hα.ne', one_mul]
  rw [hcongr]
  conv_lhs => rw [← Real.sqrt_sq (dist_nonneg (x := poly i) (y := poly ((finRotate n)^[k] i)))]
  exact powerKernel_sqrt_of_pos_alpha hα (sq_nonneg _)

end HalfPowerKernel

/-! ### Section 2: Planar Regularity and Congruence Equivalence (`3 ≤ n`) -/

section RegularCongruenceBridge

private lemma cos_sin_fin_neg_mod {n : ℕ} (k : Fin n) :
    Real.cos (2 * Real.pi * ((-k : Fin n) : ℕ) / n) = Real.cos (2 * Real.pi * k / n) ∧
      Real.sin (2 * Real.pi * ((-k : Fin n) : ℕ) / n) = -Real.sin (2 * Real.pi * k / n) := by
  rcases n with _ | m
  · exact k.elim0
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hn0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hval : ((-k : Fin (m + 1)) : ℕ) = (m + 1) - (k : ℕ) := by
    rw [Fin.val_neg]; simp [hk0]
  have hang : 2 * Real.pi * ((-k : Fin (m + 1)) : ℕ) / (m + 1 : ℕ) =
      (-(2 * Real.pi * k / (m + 1 : ℕ))) + (1 : ℤ) * (2 * Real.pi) := by
    rw [hval, Nat.cast_sub k.isLt.le]
    push_cast
    field_simp [hn0]
    ring
  exact ⟨by rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg],
    by rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_neg]⟩

private lemma isRegular_map_unitRegular_of_isometry {n : ℕ}
    {τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} (hiso : Isometry τ) :
    ((Polygon.unitRegular n 0 0).map τ).IsRegular EuclideanGeometry.stdPlaneOrientation := by
  let u₀ := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  let u₁ := τ.linear (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have he_isom : ∀ v : EuclideanSpace ℝ (Fin 2), ‖τ.linear v‖ = ‖v‖ := fun v ↦ by
    have h := hiso.dist_eq v 0
    rwa [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)), ← AffineMap.linear_apply_vsub,
      vsub_eq_sub, sub_zero, dist_zero_right] at h
  have hu0 : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (he_isom (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simpa [u₀, EuclideanSpace.basisFun_apply] using h
  have hu1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (he_isom (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simpa [u₁, EuclideanSpace.basisFun_apply] using h
  have hu01 : u₀ 0 * u₁ 0 + u₀ 1 * u₁ 1 = 0 := by
    have h := congrArg (· ^ 2)
      (he_isom (EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1))
    rw [map_add, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two] at h
    simp only [PiLp.add_apply] at h
    change (u₀ 0 + u₁ 0) ^ 2 + (u₀ 1 + u₁ 1) ^ 2 = _ at h
    have hb00 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 0 = 1 := by
      simp [EuclideanSpace.basisFun_apply]
    have hb01 : (EuclideanSpace.basisFun (Fin 2) ℝ 0) 1 = 0 := by
      simp [EuclideanSpace.basisFun_apply]
    have hb10 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0 := by
      simp [EuclideanSpace.basisFun_apply]
    have hb11 : (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = 1 := by
      simp [EuclideanSpace.basisFun_apply]
    simp only [hb00, hb01, hb10, hb11] at h
    norm_num at h
    linarith
  have hdet_sq : (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) ^ 2 = 1 := by
    nlinarith [sq_nonneg (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0)]
  have hdet_cases : u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 = 1 ∨ u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0 = -1 :=
    sq_eq_one_iff.mp hdet_sq
  have hlin_apply : ∀ x y : ℝ, τ.linear !₂[x, y] = x • u₀ + y • u₁ := fun x y ↦ by
    have hvec : !₂[x, y] =
        x • EuclideanSpace.basisFun (Fin 2) ℝ 0 + y • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext c; fin_cases c <;> simp [EuclideanSpace.basisFun_apply]
    rw [hvec, map_add, map_smul, map_smul]
  have hrot90 : ∀ v : EuclideanSpace ℝ (Fin 2),
      EuclideanGeometry.stdPlaneOrientation.rightAngleRotation v = !₂[-v 1, v 0] := fun v ↦ by
    apply ext_inner_right ℝ
    intro w
    rw [Orientation.inner_rightAngleRotation_left,
      EuclideanGeometry.stdPlaneOrientation_areaForm_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp
    ring
  rw [Polygon.isRegular_iff, Polygon.isPosRegular_iff, Polygon.isPosRegular_iff]
  rcases hdet_cases with hdet1 | hdetm1
  · have hu1_0 : u₁ 0 = -u₀ 1 := by
      linear_combination -u₁ 0 * hu0 + u₀ 0 * hu01 - u₀ 1 * hdet1
    have hu1_1 : u₁ 1 = u₀ 0 := by
      linear_combination -u₁ 1 * hu0 + u₀ 1 * hu01 + u₀ 0 * hdet1
    left
    refine ⟨τ 0, Polygon.unitRegularRadius n • u₀, fun k ↦ ?_⟩
    rw [Polygon.map_apply, vadd_eq_add]
    have hk_eq : τ (Polygon.unitRegular n 0 0 k) =
        τ 0 + τ.linear (Polygon.unitRegular n 0 0 k) := by
      calc
        τ (Polygon.unitRegular n 0 0 k) =
            τ (Polygon.unitRegular n 0 0 k +ᵥ (0 : EuclideanSpace ℝ (Fin 2))) := by simp
        _ = τ.linear (Polygon.unitRegular n 0 0 k) +ᵥ τ 0 := τ.map_vadd _ _
        _ = τ 0 + τ.linear (Polygon.unitRegular n 0 0 k) := by simp [vadd_eq_add, add_comm]
    rw [hk_eq, add_comm (τ 0)]
    congr 1
    have hur : Polygon.unitRegular n 0 0 k =
        !₂[Polygon.unitRegularRadius n * Real.cos (2 * Real.pi * k / n),
          Polygon.unitRegularRadius n * Real.sin (2 * Real.pi * k / n)] := by
      ext c; fin_cases c <;> simp [Polygon.unitRegular_def, Polygon.regular_apply]
    rw [hur, hlin_apply, Orientation.rotation_apply, map_smul, hrot90, Real.Angle.cos_coe,
      Real.Angle.sin_coe]
    ext c
    fin_cases c <;> simp [hu1_0, hu1_1] <;> ring
  · have hu1_0 : u₁ 0 = u₀ 1 := by
      linear_combination -u₁ 0 * hu0 + u₀ 0 * hu01 - u₀ 1 * hdetm1
    have hu1_1 : u₁ 1 = -u₀ 0 := by
      linear_combination -u₁ 1 * hu0 + u₀ 1 * hu01 + u₀ 0 * hdetm1
    right
    refine ⟨τ 0, Polygon.unitRegularRadius n • u₀, fun k ↦ ?_⟩
    rw [Polygon.reverse_apply, Polygon.map_apply, vadd_eq_add]
    have hk_eq : τ (Polygon.unitRegular n 0 0 (-k)) =
        τ 0 + τ.linear (Polygon.unitRegular n 0 0 (-k)) := by
      calc
        τ (Polygon.unitRegular n 0 0 (-k)) =
            τ (Polygon.unitRegular n 0 0 (-k) +ᵥ (0 : EuclideanSpace ℝ (Fin 2))) := by simp
        _ = τ.linear (Polygon.unitRegular n 0 0 (-k)) +ᵥ τ 0 := τ.map_vadd _ _
        _ = τ 0 + τ.linear (Polygon.unitRegular n 0 0 (-k)) := by simp [vadd_eq_add, add_comm]
    rw [hk_eq, add_comm (τ 0)]
    congr 1
    obtain ⟨hcos_neg, hsin_neg⟩ := cos_sin_fin_neg_mod k
    have hur : Polygon.unitRegular n 0 0 (-k) =
        !₂[Polygon.unitRegularRadius n * Real.cos (2 * Real.pi * k / n),
          -(Polygon.unitRegularRadius n * Real.sin (2 * Real.pi * k / n))] := by
      ext c; fin_cases c <;>
        simp [Polygon.unitRegular_def, Polygon.regular_apply, hcos_neg, hsin_neg]
    rw [hur, hlin_apply, Orientation.rotation_apply, map_smul, hrot90, Real.Angle.cos_coe,
      Real.Angle.sin_coe]
    ext c
    fin_cases c <;> simp [hu1_0, hu1_1] <;> ring

private lemma isCongruentToRegular_of_eq_unitRegular_or_reverse {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (c : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ)
    (h : poly = Polygon.unitRegular n c θ₀ ∨ poly.reverse = Polygon.unitRegular n c θ₀) :
    IsCongruentToRegular poly := by
  let L_rot : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := rotVec θ₀
      map_add' := fun x y ↦ by
        simp only [rotVec_def, rot90_def, PiLp.add_apply]
        ext j; fin_cases j <;> simp [EuclideanSpace.basisFun_apply] <;> ring
      map_smul' := fun r x ↦ by
        simp only [rotVec_def, rot90_def, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ext j; fin_cases j <;> simp [EuclideanSpace.basisFun_apply] <;> ring }
  let τ_rot : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v ↦ c + L_rot v
      linear := L_rot
      map_vadd' := fun p v ↦ by
        change c + L_rot (v + p) = L_rot v +ᵥ (c + L_rot p)
        rw [map_add, vadd_eq_add]
        abel }
  have hτ_rot_iso : Isometry τ_rot := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : τ_rot x - τ_rot y = rotVec θ₀ (x - y) := by
      change (c + L_rot x) - (c + L_rot y) = L_rot (x - y)
      rw [add_sub_add_left_eq_sub, ← L_rot.map_sub]
    rw [hsub, rotVec_norm]
  have hrot_u0 : ∀ k : Fin n, τ_rot (Polygon.unitRegular n 0 0 k) =
      Polygon.unitRegular n c θ₀ k := fun k ↦ by
    have h0 : rotVec θ₀ (Polygon.unitRegular n 0 0 k) 0 =
        Polygon.unitRegularRadius n * Real.cos (θ₀ + 2 * Real.pi * k / n) := by
      rw [rotVec_def, rot90_def]
      simp [EuclideanSpace.basisFun_apply, Polygon.unitRegular_def, Polygon.regular_apply,
        Real.cos_add]
      ring
    have h1 : rotVec θ₀ (Polygon.unitRegular n 0 0 k) 1 =
        Polygon.unitRegularRadius n * Real.sin (θ₀ + 2 * Real.pi * k / n) := by
      rw [rotVec_def, rot90_def]
      simp [EuclideanSpace.basisFun_apply, Polygon.unitRegular_def, Polygon.regular_apply,
        Real.sin_add]
      ring
    ext j; fin_cases j
    · change c 0 + rotVec θ₀ (Polygon.unitRegular n 0 0 k) 0 = _
      rw [h0]; simp [Polygon.unitRegular_def, Polygon.regular_apply]
    · change c 1 + rotVec θ₀ (Polygon.unitRegular n 0 0 k) 1 = _
      rw [h1]; simp [Polygon.unitRegular_def, Polygon.regular_apply]
  rcases h with rfl | hrev
  · exact isCongruentToRegular_iff.mpr ⟨τ_rot, hτ_rot_iso, Polygon.ext fun k ↦
      by rw [Polygon.map_apply, hrot_u0 k]⟩
  · let L_refl : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun v ↦ v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 -
          v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1
        map_add' := fun x y ↦ by simp only [PiLp.add_apply, add_smul]; abel
        map_smul' := fun r x ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul] }
    let reflY : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := L_refl.toAffineMap
    have hreflY_iso : Isometry reflY := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hsub : reflY x - reflY y = L_refl (x - y) := (L_refl.map_sub x y).symm
      rw [hsub, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [L_refl, EuclideanSpace.basisFun_apply]
      ring
    have hrefl_u0 : ∀ k : Fin n, reflY (Polygon.unitRegular n 0 0 k) =
        Polygon.unitRegular n 0 0 (-k) := fun k ↦ by
      obtain ⟨hc, hs⟩ := cos_sin_fin_neg_mod k
      ext j; fin_cases j
      · simp [reflY, L_refl, EuclideanSpace.basisFun_apply, Polygon.unitRegular_def,
          Polygon.regular_apply, hc]
      · simp [reflY, L_refl, EuclideanSpace.basisFun_apply, Polygon.unitRegular_def,
          Polygon.regular_apply, hs]
    refine isCongruentToRegular_iff.mpr ⟨τ_rot.comp reflY, hτ_rot_iso.comp hreflY_iso,
      Polygon.ext fun k ↦ ?_⟩
    have hk := congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 2)) n ↦ p (-k)) hrev
    rw [Polygon.reverse_apply, neg_neg] at hk
    rw [Polygon.map_apply, AffineMap.comp_apply, hrefl_u0 k, hrot_u0 (-k), ← hk]

/-- For any unit-edge planar `n`-gon (`3 ≤ n`), intrinsic regularity `Polygon.IsRegular` is
equivalent to congruence `IsCongruentToRegular` to `Polygon.unitRegular n 0 0`. -/
theorem isRegular_iff_isCongruentToRegular_of_isUnitEdges {n : ℕ} (hn : 3 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hu : IsUnitEdges poly) :
    poly.IsRegular EuclideanGeometry.stdPlaneOrientation ↔ IsCongruentToRegular poly := by
  constructor
  · intro hreg
    obtain ⟨c, θ₀, hcases⟩ :=
      (Polygon.isRegular_and_unitEdges_iff_exists_unitRegular hn).mp
        ⟨hreg, isUnitEdges_iff.mp hu⟩
    exact isCongruentToRegular_of_eq_unitRegular_or_reverse c θ₀ hcases
  · intro hcongr
    obtain ⟨τ, hτ, rfl⟩ := isCongruentToRegular_iff.mp hcongr
    exact isRegular_map_unitRegular_of_isometry hτ

end RegularCongruenceBridge

/-! ### Section 3: Lükő Concave and Quadratic Step-Chord Bounds and Affine Rigidity -/

section LukoAndAffineRigidity

/-- Guarded `WithBot ℝ` concave step-chord upper bound: for any planar unit-edge `n`-gon
(`4 ≤ n`), `1 ≤ k ≤ n / 2`, and monotone concave `g : (0, ∞) → ℝ`,
`poly.stepChordConcaveSumWithBot k g ≤ n * g ((sin (kπ/n) / sin (π/n)) ^ 2)`. -/
theorem thm_luko_two_le {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hu : IsUnitEdges poly)
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g) :
    poly.stepChordConcaveSumWithBot k g ≤
      (((n : ℝ) * g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) : ℝ) :
        WithBot ℝ) :=
  Polygon.stepChordConcaveSumWithBot_le (E := EuclideanSpace ℝ (Fin 2)) hn hk1 hk2
    (isUnitBoundedEdges_iff.mp hu.isUnitBoundedEdges) hg_mono hg_conc

/-- Real-valued average concave step-chord upper bound under positive `k`-step chord lengths for a
planar unit-edge `n`-gon (`4 ≤ n`, `1 ≤ k ≤ n / 2`). -/
theorem thm_luko_two_le_avg {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hu : IsUnitEdges poly)
    (hpos : ∀ i : Fin n, 0 < dist (poly i) (poly ((finRotate n)^[k] i)))
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) ≤
      g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) :=
  Polygon.stepChordConcaveSum_le_of_concaveOn (E := EuclideanSpace ℝ (Fin 2)) hn hk1 hk2
    (isUnitBoundedEdges_iff.mp hu.isUnitBoundedEdges) hpos hg_mono hg_conc

private lemma finRotate_iterate_ne_self {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    (finRotate n)^[k] i ≠ i := by
  intro heq
  have hv : ((finRotate n)^[k] i : ℕ) = i.val := congrArg Fin.val heq
  have h1 : (finRotate n)^[k] i = (finRotate n ^ k) i := by rw [Equiv.Perm.coe_pow]
  rw [h1, Fin.coe_finRotate_pow] at hv
  rcases lt_or_ge (i.val + k) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : (i.val + k) % n = i.val + k - n := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [this] at hv; omega

/-- Real-valued average concave step-chord upper bound for injective unit-edge `n`-gons in `ℝ²`
(`4 ≤ n`, `1 ≤ k ≤ n / 2`). -/
theorem thm_luko_two_le_avg_of_injective {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hinj : Function.Injective poly) (hu : IsUnitEdges poly)
    {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) ≤
      g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) :=
  thm_luko_two_le_avg hn hk1 hk2 hu
    (fun i ↦ dist_pos.mpr (hinj.ne (finRotate_iterate_ne_self hk1 (by omega) i)).symm)
    hg_mono hg_conc

/-- Sharp concave step-chord equality characterization for `5 ≤ n`, `2 ≤ k ≤ n / 2`: for strictly
increasing concave `g` on `(0, ∞)` and a planar unit-edge `n`-gon `poly`, equality holds iff
`poly` is regular and congruent to `Polygon.unitRegular n 0 0`. -/
theorem thm_luko_two_eq_iff {n k : ℕ} (hn : 5 ≤ n) (hk1 : 2 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hu : IsUnitEdges poly)
    {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g) :
    poly.stepChordConcaveSumWithBot k g =
        (((n : ℝ) * g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) : ℝ) :
          WithBot ℝ) ↔
      poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧ IsCongruentToRegular poly := by
  have heq := Polygon.stepChordConcaveSumWithBot_eq_iff (E := EuclideanSpace ℝ (Fin 2)) hn hk1 hk2
    (isUnitBoundedEdges_iff.mp hu.isUnitBoundedEdges) hg_mono hg_conc
  refine heq.trans ⟨fun ⟨_, τ, hτ, hmap⟩ ↦ ?_, fun ⟨_, hcongr⟩ ↦ ?_⟩
  · have hcongr : IsCongruentToRegular poly := isCongruentToRegular_iff.mpr ⟨τ, hτ, hmap⟩
    exact ⟨(isRegular_iff_isCongruentToRegular_of_isUnitEdges (by omega) hu).mpr hcongr, hcongr⟩
  · obtain ⟨τ, hτ, hmap⟩ := isCongruentToRegular_iff.mp hcongr
    exact ⟨isUnitEdges_iff.mp hu, τ, hτ, hmap⟩

/-- Real-valued average equality characterization for injective unit-edge `n`-gons in `ℝ²`
(`5 ≤ n`, `2 ≤ k ≤ n / 2`). -/
theorem thm_luko_two_avg_eq_iff_of_injective {n k : ℕ} (hn : 5 ≤ n) (hk1 : 2 ≤ k)
    (hk2 : k ≤ n / 2) {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hinj : Function.Injective poly) (hu : IsUnitEdges poly)
    {g : ℝ → ℝ} (hg_mono : StrictMonoOn g (Set.Ioi 0)) (hg_conc : ConcaveOn ℝ (Set.Ioi 0) g) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, g (dist (poly i) (poly ((finRotate n)^[k] i)) ^ 2) =
        g ((Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2) ↔
      poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧ IsCongruentToRegular poly := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpos : ∀ i : Fin n, 0 < dist (poly i) (poly ((finRotate n)^[k] i)) :=
    fun i ↦ dist_pos.mpr (hinj.ne (finRotate_iterate_ne_self (by omega) (by omega) i)).symm
  rw [← thm_luko_two_eq_iff hn hk1 hk2 hu hg_mono hg_conc,
    Polygon.stepChordConcaveSumWithBot_eq_coe_of_pos poly k g hpos, WithBot.coe_inj,
    ← inv_mul_eq_iff_eq_mul₀ hn_pos.ne']

/-- Sharp concave step-chord equality at `n = 4, k = 2`: for a planar unit-edge `4`-gon and
monotone strictly concave `g` on `(0, ∞)`, equality holds iff `poly` is a unit square (`IsRegular`
and `IsCongruentToRegular`). -/
theorem thm_luko_two_eq_iff_four_two {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hu : IsUnitEdges poly) {g : ℝ → ℝ} (hg_mono : MonotoneOn g (Set.Ioi 0))
    (hg_sconc : StrictConcaveOn ℝ (Set.Ioi 0) g) :
    poly.stepChordConcaveSumWithBot 2 g =
        (((4 : ℝ) * g ((Real.sin (2 * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) : ℝ) :
          WithBot ℝ) ↔
      poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧ IsCongruentToRegular poly := by
  have heq := Polygon.stepChordConcaveSumWithBot_eq_iff_four_two (E := EuclideanSpace ℝ (Fin 2))
    (isUnitBoundedEdges_iff.mp hu.isUnitBoundedEdges) hg_mono hg_sconc
  refine heq.trans ⟨fun ⟨_, τ, hτ, hmap⟩ ↦ ?_, fun ⟨_, hcongr⟩ ↦ ?_⟩
  · have hcongr : IsCongruentToRegular poly := isCongruentToRegular_iff.mpr ⟨τ, hτ, hmap⟩
    exact ⟨(isRegular_iff_isCongruentToRegular_of_isUnitEdges (by omega) hu).mpr hcongr, hcongr⟩
  · obtain ⟨τ, hτ, hmap⟩ := isCongruentToRegular_iff.mp hcongr
    exact ⟨isUnitEdges_iff.mp hu, τ, hτ, hmap⟩

/-- Quadratic step-chord upper bound: for `4 ≤ n`, `1 ≤ k ≤ n / 2`, and a planar unit-edge `n`-gon
`poly`, `poly.stepChordSqSum k ≤ (sin (kπ/n) / sin (π/n)) ^ 2 * n`. -/
theorem thm_luko_three_le {n k : ℕ} (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hu : IsUnitEdges poly) :
    poly.stepChordSqSum k ≤
      (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n :=
  Polygon.stepChordSqSum_le_of_edgeLength_le_one (E := EuclideanSpace ℝ (Fin 2)) (by omega) hk1 hk2
    (isUnitBoundedEdges_iff.mp hu.isUnitBoundedEdges)

/-- Quadratic step-chord equality characterization: for `4 ≤ n`, `2 ≤ k ≤ n / 2`, and a planar
unit-edge `n`-gon `poly`, equality holds iff `poly` is an affine image of
`Polygon.unitRegular n 0 0`. -/
theorem thm_luko_three_eq_iff {n k : ℕ} (hn : 4 ≤ n) (hk1 : 2 ≤ k) (hk2 : k ≤ n / 2)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hu : IsUnitEdges poly) :
    poly.stepChordSqSum k =
        (Real.sin (k * Real.pi / n) / Real.sin (Real.pi / n)) ^ 2 * n ↔
      ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        poly = (Polygon.unitRegular n 0 0).map τ := by
  have heq := Polygon.stepChordSqSum_eq_iff_exists_affineMap_unitRegular
    (E := EuclideanSpace ℝ (Fin 2)) hn hk1 hk2 (isUnitBoundedEdges_iff.mp hu.isUnitBoundedEdges)
  exact heq.trans ⟨fun ⟨_, hτ⟩ ↦ hτ, fun hτ ↦ ⟨isUnitEdges_iff.mp hu, hτ⟩⟩

/-- Equilateral affine-regular rigidity in `ℝ²`: for `5 ≤ n`, if a unit-edge `n`-gon `poly` in
`ℝ²` is an affine image `(Polygon.unitRegular n 0 0).map τ`, then `τ` is an isometry, `poly` is
regular, and `poly` is congruent to `Polygon.unitRegular n 0 0`. -/
theorem lemma_luko_affine_rigidity {n : ℕ} (hn : 5 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hu : IsUnitEdges poly)
    {τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hmap : poly = (Polygon.unitRegular n 0 0).map τ) :
    Isometry τ ∧ poly.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      IsCongruentToRegular poly := by
  have hu' : ∀ i : Fin n, ((Polygon.unitRegular n 0 0).map τ).edgeLength i = 1 :=
    fun i ↦ hmap ▸ isUnitEdges_iff.mp hu i
  have hiso : Isometry τ := Polygon.isometry_of_isEquilateral_map_unitRegular hn hu'
  have hreg : poly.IsRegular EuclideanGeometry.stdPlaneOrientation :=
    Polygon.isRegular_of_eq_map_unitRegular hn τ hmap (isUnitEdges_iff.mp hu)
  exact ⟨hiso, hreg, isCongruentToRegular_iff.mpr ⟨τ, hiso, hmap⟩⟩

/-- Spatial equilateral affine-regular rigidity in `ℝ³`: for `5 ≤ n`, any unit-edge affine image
`poly = (Polygon.unitRegular n 0 0).map τ` in `ℝ³` has isometric `τ`, is a convex space `n`-gon,
and is congruent to `Polygon.unitRegular n 0 0`. -/
theorem lemma_luko_affine_rigidity_space {n : ℕ} (hn : 5 ≤ n)
    {poly : Polygon (EuclideanSpace ℝ (Fin 3)) n} (hu : IsUnitEdges poly)
    {τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hmap : poly = (Polygon.unitRegular n 0 0).map τ) :
    Isometry τ ∧ IsConvexSpacePolygon poly ∧ IsCongruentToRegular poly := by
  have hu' : ∀ i : Fin n, ((Polygon.unitRegular n 0 0).map τ).edgeLength i = 1 :=
    fun i ↦ hmap ▸ isUnitEdges_iff.mp hu i
  have hiso : Isometry τ := Polygon.isometry_of_isEquilateral_map_unitRegular hn hu'
  exact ⟨hiso,
    isConvexSpacePolygon_iff.mpr
      ⟨τ, Polygon.unitRegular n 0 0, hiso, isPlanarConvexPolygon_unitRegular (by omega), hmap⟩,
    isCongruentToRegular_iff.mpr ⟨τ, hiso, hmap⟩⟩

end LukoAndAffineRigidity

end Papers.arxiv_2306_10488
