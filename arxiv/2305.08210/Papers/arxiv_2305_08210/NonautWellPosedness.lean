module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abdallah Alsammani, "Mathematical Analysis of Autonomous and Nonautonomous Hepatitis B Virus
Transmission Models", arXiv:2305.08210 (v1), https://arxiv.org/abs/2305.08210,
DOI: 10.1007/978-3-031-37108-0_21. Original paper copyright (c) 2023 Abdallah Alsammani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2305_08210.LocalAndPositivity

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Global Well-Posedness and Uniform Bounds for the Nonautonomous HBV Model (`arXiv:2305.08210`)

Formalization of the nonautonomous contraction conditions (`\label{cond11}`–`\label{cond31}`),
the sharp subthreshold inequality, the Section 5.1 oscillatory parameter witness,
global existence and uniqueness, uniform invariant and `L¹` bounds (Lemma 4.1), cocycle law,
and finite-time closed-ball Grönwall comparison for Abdallah Alsammani, *Mathematical Analysis of
Autonomous and Nonautonomous Hepatitis B Virus Transmission Models* (`arXiv:2305.08210v1`,
`Main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_08210.HBV.NonautContractingCond`,
  `Papers.arxiv_2305_08210.HBV.NonautSubthreshold`: paper contraction inequalities
  (`\label{cond11}`–`\label{cond31}`) and the sharp subthreshold condition implied by them for
  every `b₁ ≥ 0`.
- `Papers.arxiv_2305_08210.HBV.exampleNonautParams`: oscillatory Section 5.1 witness
  `Λ(t) = cos (2 * t + π / 3) + 10 ∈ [9, 11]` satisfying `NonautContractingCond` at `b₁ = 15`.
- `Papers.arxiv_2305_08210.HBV.existsUnique_global_nonautSol`,
  `Papers.arxiv_2305_08210.HBV.nonautSol`, `Papers.arxiv_2305_08210.HBV.nonautSol_comp`:
  global existence, uniqueness, and cocycle property on `[t₀, ∞)` for `u₀ ∈ nonnegOrthant`.
- `Papers.arxiv_2305_08210.HBV.nonautSol_sum_exp_le`,
  `Papers.arxiv_2305_08210.HBV.nonautSol_sum_le`,
  `Papers.arxiv_2305_08210.HBV.nonautSol_z_exp_le`,
  `Papers.arxiv_2305_08210.HBV.nonautSol_z_le_max`,
  `Papers.arxiv_2305_08210.HBV.nonautSol_l1_le`: exponential and uniform invariant bounds
  (including the `L¹` decay bound when `(1 - ε) * p < μ₂`).
- `Papers.arxiv_2305_08210.HBV.nonautSol_dist_le_of_closedBall`,
  `Papers.arxiv_2305_08210.HBV.wait_sum_le_of_closedBall`: finite-time Grönwall comparison and
  uniform waiting-time absorption estimate on bounded orthant subsets.

## Source correspondence

- `\label{nonauto}`, `\label{NS1}`–`\label{NS3}`, Section 4.3 Lemma 4.1:
  `HBV.existsUnique_global_nonautSol`, `HBV.nonautSol`, `HBV.nonautSol_mem_nonnegOrthant`,
  `HBV.nonautSol_pos_of_pos_init`, `HBV.nonautSol_sum_le`, `HBV.nonautSol_z_le_max`,
  `HBV.nonautSol_l1_le`.
- Section 4.4 and Section 5.1: `HBV.NonautContractingCond`, `HBV.NonautSubthreshold`,
  `HBV.NonautContractingCond.nonautSubthreshold`, `HBV.exampleNonautParams`.

## Formalization Notes

See `README.md#formalization-notes` regarding `\label{set1}` (`\label{cond11}` fails at
`b₁ = 0` for `Λ(t) = cos (2 * t + π / 3) + 10` while holding at `b₁ = 15`) and the omitted
subthreshold hypothesis in Theorem 4.1 (captured sharply by `HBV.NonautSubthreshold`).
-/

public section

namespace Papers.arxiv_2305_08210

open Filter Function Metric Real Set
open scoped NNReal Topology

namespace HBV

/-! ## 1. Contraction Conditions, Subthreshold Inequality, and Section 5.1 Witness -/

/-- Sufficient contraction inequalities for the nonautonomous HBV model with parameter
`b₁ : ℝ`. -/
def NonautContractingCond (Q : NonautParams) (b₁ : ℝ) : Prop :=
  Q.effBeta * (Q.ΛM / Q.muStar) + Q.q < 2 * Q.μ₁ + Q.effBeta * b₁ ∧
    Q.effBeta * (b₁ + Q.ΛM / Q.muStar) + Q.effProd < 2 * Q.μ₂ + Q.q ∧
    Q.effProd + Q.effBeta * (Q.ΛM / Q.muStar) < 2 * Q.μ₃

/-- Defining equality for `HBV.NonautContractingCond`. -/
theorem nonautContractingCond_def (Q : NonautParams) (b₁ : ℝ) :
    NonautContractingCond Q b₁ =
      (Q.effBeta * (Q.ΛM / Q.muStar) + Q.q < 2 * Q.μ₁ + Q.effBeta * b₁ ∧
        Q.effBeta * (b₁ + Q.ΛM / Q.muStar) + Q.effProd < 2 * Q.μ₂ + Q.q ∧
        Q.effProd + Q.effBeta * (Q.ΛM / Q.muStar) < 2 * Q.μ₃) := by rfl

@[grind =]
theorem nonautContractingCond_iff {Q : NonautParams} {b₁ : ℝ} :
    NonautContractingCond Q b₁ ↔
      Q.effBeta * (Q.ΛM / Q.muStar) + Q.q < 2 * Q.μ₁ + Q.effBeta * b₁ ∧
        Q.effBeta * (b₁ + Q.ΛM / Q.muStar) + Q.effProd < 2 * Q.μ₂ + Q.q ∧
        Q.effProd + Q.effBeta * (Q.ΛM / Q.muStar) < 2 * Q.μ₃ := by rfl

/-- Sharp nonautonomous subthreshold inequality
`(1 - η) * β * (ΛM / min μ₁ μ₂) * (1 - ε) * p < (μ₂ + q) * μ₃`, ensuring uniform strict
contraction of the nonautonomous HBV process and convergence to a unique bounded disease-free
entire solution. -/
def NonautSubthreshold (Q : NonautParams) : Prop :=
  Q.effBeta * (Q.ΛM / Q.muStar) * Q.effProd < (Q.μ₂ + Q.q) * Q.μ₃

/-- Defining equality for `HBV.NonautSubthreshold`. -/
theorem nonautSubthreshold_def (Q : NonautParams) :
    NonautSubthreshold Q =
      (Q.effBeta * (Q.ΛM / Q.muStar) * Q.effProd < (Q.μ₂ + Q.q) * Q.μ₃) := by rfl

@[grind =]
theorem nonautSubthreshold_iff {Q : NonautParams} :
    NonautSubthreshold Q ↔
      Q.effBeta * (Q.ΛM / Q.muStar) * Q.effProd < (Q.μ₂ + Q.q) * Q.μ₃ := by rfl

/-- For any `b₁ ≥ 0`, `HBV.NonautContractingCond Q b₁` implies the sharp subthreshold condition
`HBV.NonautSubthreshold Q`. -/
theorem NonautContractingCond.nonautSubthreshold {Q : NonautParams} {b₁ : ℝ} (hb₁ : 0 ≤ b₁)
    (h : NonautContractingCond Q b₁) : NonautSubthreshold Q := by
  rw [nonautSubthreshold_iff]
  rw [nonautContractingCond_iff] at h
  set a : ℝ := Q.effBeta * (Q.ΛM / Q.muStar)
  set c : ℝ := Q.effProd
  have ha : 0 < a := mul_pos Q.effBeta_pos (div_pos Q.ΛM_pos Q.muStar_pos)
  have hc : 0 < c := Q.effProd_pos
  have h1 : a + c < 2 * (Q.μ₂ + Q.q) := by
    have hnonneg : 0 ≤ Q.effBeta * b₁ := mul_nonneg Q.effBeta_pos.le hb₁
    have h2 : a + c ≤ Q.effBeta * (b₁ + Q.ΛM / Q.muStar) + c := by
      dsimp only [a]; linarith [mul_add Q.effBeta b₁ (Q.ΛM / Q.muStar)]
    linarith [h.2.1, Q.hq]
  have h3 : a + c < 2 * Q.μ₃ := by linarith [h.2.2]
  have ham : 4 * (a * c) ≤ (a + c) ^ 2 := by nlinarith [sq_nonneg (a - c)]
  have hpos : 0 < a + c := by positivity
  nlinarith

/-- Explicit genuinely nonautonomous parameter instance with oscillatory production rate
`Λ(t) = Real.cos (2 * t + Real.pi / 3) + 10 ∈ [9, 11]` and `μ₁ = 2`, `μ₂ = 3`, `μ₃ = 7`,
`β = 0.2`, `η = 0.2`, `ε = 0.5`, `p = 0.01`, `q = 5`. -/
noncomputable def exampleNonautParams : NonautParams :=
  { μ₁ := 2, μ₂ := 3, μ₃ := 7, β := 1 / 5, η := 1 / 5, ε := 1 / 2, p := 1 / 100, q := 5
    hμ₁ := by norm_num, hμ₂ := by norm_num, hμ₃ := by norm_num, hβ := by norm_num
    hη₀ := by norm_num, hη₁ := by norm_num, hε₀ := by norm_num, hε₁ := by norm_num
    hp := by norm_num, hq := by norm_num
    Λ := fun t ↦ Real.cos (2 * t + Real.pi / 3) + 10, Λm := 9, ΛM := 11
    hΛm_pos := by norm_num, hΛ_le := by norm_num
    hΛ_cont := (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add
      continuous_const)).add continuous_const
    hΛ_mem := fun t ↦ ⟨by linarith [Real.neg_one_le_cos (2 * t + Real.pi / 3)],
      by linarith [Real.cos_le_one (2 * t + Real.pi / 3)]⟩ }

/-- Strict ordering `0 < exampleNonautParams.Λm < exampleNonautParams.ΛM` and non-constancy of
`exampleNonautParams.Λ`. -/
theorem exampleNonautParams_active :
    0 < exampleNonautParams.Λm ∧ exampleNonautParams.Λm < exampleNonautParams.ΛM ∧
      exampleNonautParams.Λ 0 ≠ exampleNonautParams.Λ (Real.pi / 2) := by
  refine ⟨by dsimp only [exampleNonautParams]; norm_num,
    by dsimp only [exampleNonautParams]; norm_num, ?_⟩
  change Real.cos (2 * 0 + Real.pi / 3) + 10 ≠
    Real.cos (2 * (Real.pi / 2) + Real.pi / 3) + 10
  rw [mul_zero, zero_add, show 2 * (Real.pi / 2) + Real.pi / 3 = Real.pi / 3 + Real.pi by ring,
    Real.cos_add_pi, Real.cos_pi_div_three]
  norm_num

/-- `HBV.exampleNonautParams` satisfies `(1 - ε) * p < μ₂`, `HBV.NonautContractingCond` at
`b₁ = 15`, and `HBV.NonautSubthreshold`. -/
theorem exampleNonautParams_conds :
    exampleNonautParams.effProd < exampleNonautParams.μ₂ ∧
      NonautContractingCond exampleNonautParams 15 ∧
      NonautSubthreshold exampleNonautParams := by
  have hmu : exampleNonautParams.muStar = 2 := by
    rw [Params.muStar_def]
    exact min_eq_left (by dsimp only [exampleNonautParams]; norm_num)
  have hcc : NonautContractingCond exampleNonautParams 15 := by
    rw [nonautContractingCond_iff, Params.effBeta_def, Params.effProd_def, hmu]
    dsimp only [exampleNonautParams]
    norm_num
  exact ⟨by rw [Params.effProd_def]; dsimp only [exampleNonautParams]; norm_num, hcc,
    hcc.nonautSubthreshold (by norm_num)⟩

/-! ## 2. Global Existence, Uniqueness, and Uniform Bounds -/

/-- Coordinatewise continuity on `S : Set ℝ` for a `State`-valued curve. -/
theorem coord_continuousOn {u : ℝ → State} {S : Set ℝ} (hu : ContinuousOn u S) (i : Fin 3) :
    ContinuousOn (fun t ↦ u t i) S :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hu

/-- Convex combination upper bound `a * exp (-μ * Δ) + b * (1 - exp (-μ * Δ)) ≤ max a b`
for `μ > 0` and `Δ ≥ 0`. -/
theorem nonaut_convex_comb_exp_le {a b μ Δ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ Δ) :
    a * Real.exp (-μ * Δ) + b * (1 - Real.exp (-μ * Δ)) ≤ max a b := by
  have h0 : 0 ≤ Real.exp (-μ * Δ) := (Real.exp_pos _).le
  have h1m : 0 ≤ 1 - Real.exp (-μ * Δ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  calc a * Real.exp (-μ * Δ) + b * (1 - Real.exp (-μ * Δ))
    _ ≤ max a b * Real.exp (-μ * Δ) + max a b * (1 - Real.exp (-μ * Δ)) := by
        gcongr; exacts [le_max_left a b, le_max_right a b]
    _ = max a b := by ring

/-- **Uniqueness on `[t₀, ∞)` for nonautonomous HBV solutions** with continuous `Λ`. -/
theorem eqOn_Ici_of_isNonautSolOnIci {P : Params} {Λ : ℝ → ℝ} {t₀ : ℝ} {u₀ : State}
    {u v : ℝ → State} (hu : IsNonautSolOnIci P Λ t₀ u₀ u)
    (hv : IsNonautSolOnIci P Λ t₀ u₀ v) :
    EqOn u v (Ici t₀) := by
  intro t ht
  obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn.mono Icc_subset_Ici_self)
  obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hv.continuousOn.mono Icc_subset_Ici_self)
  let R : ℝ := max (max Cu Cv) 0
  have hbox (w : ℝ → State) {Cw : ℝ} (hw : ∀ s ∈ Icc t₀ t, ‖w s‖ ≤ Cw) (hCw : Cw ≤ R) :
      ∀ s ∈ Ioo t₀ t, w s ∈ ODE.boxCube (Fin 3) (-R) R := fun s hs ↦ by
    rw [ODE.mem_boxCube_iff]
    exact fun i ↦ abs_le.mp ((abs_coord_le_norm (w s) i).trans
      ((hw s (Ioo_subset_Icc_self hs)).trans hCw))
  have hgr := ODE.norm_sol_sub_le_of_perturbed
    (v₁ := nonautField P Λ) (v₂ := nonautField P Λ) (s := fun _ ↦ ODE.boxCube (Fin 3) (-R) R)
    (L := (boxLipConst P R : ℝ)) (δ := 0)
    (hu.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hu.hasDerivAt hs.1)
    (hbox u hCu ((le_max_left Cu Cv).trans (le_max_left _ 0)))
    (hv.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hv.hasDerivAt hs.1)
    (hbox v hCv ((le_max_right Cu Cv).trans (le_max_left _ 0)))
    (fun s _ x hx y hy ↦ (lipschitzOnWith_nonautField_boxCube P Λ R s).norm_sub_le hx hy)
    (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  rw [hu.init, hv.init, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Explicit invariant upper bound `max (u₀ 0 + u₀ 1) (Q.ΛM / Q.muStar)` for `x(t) + y(t)`. -/
noncomputable def nonautXYBound (Q : NonautParams) (u₀ : State) : ℝ :=
  max (u₀ 0 + u₀ 1) (Q.ΛM / Q.muStar)

/-- Defining equality for `HBV.nonautXYBound`. -/
theorem nonautXYBound_def (Q : NonautParams) (u₀ : State) :
    nonautXYBound Q u₀ = max (u₀ 0 + u₀ 1) (Q.ΛM / Q.muStar) := by rfl

/-- Explicit invariant upper bound `max (u₀ 2) (Q.effProd * nonautXYBound Q u₀ / Q.μ₃)` for
`z(t)`. -/
noncomputable def nonautZBound (Q : NonautParams) (u₀ : State) : ℝ :=
  max (u₀ 2) (Q.effProd * nonautXYBound Q u₀ / Q.μ₃)

/-- Defining equality for `HBV.nonautZBound`. -/
theorem nonautZBound_def (Q : NonautParams) (u₀ : State) :
    nonautZBound Q u₀ = max (u₀ 2) (Q.effProd * nonautXYBound Q u₀ / Q.μ₃) := by rfl

/-- Strict positivity of `HBV.nonautXYBound Q u₀`. -/
theorem nonautXYBound_pos (Q : NonautParams) (u₀ : State) : 0 < nonautXYBound Q u₀ :=
  lt_max_of_lt_right (div_pos Q.ΛM_pos Q.muStar_pos)

/-- Nonnegativity of `HBV.nonautZBound Q u₀`. -/
theorem nonautZBound_nonneg (Q : NonautParams) (u₀ : State) : 0 ≤ nonautZBound Q u₀ :=
  le_max_of_le_right <| div_nonneg
    (mul_nonneg Q.effProd_pos.le (nonautXYBound_pos Q u₀).le) Q.hμ₃.le

private lemma clamped_nonautField_inward {Q : NonautParams} {R : ℝ} (h0R : 0 ≤ R) {t : ℝ}
    {y : State} {i : Fin 3} (hyi : y i = 0) :
    0 ≤ nonautField Q.toParams Q.Λ t (ODE.clampCube h0R y) i := by
  let y' : State := ODE.clampCube h0R y
  have hy'_nn : ∀ j : Fin 3, 0 ≤ y' j := fun j ↦ (ODE.clampCube_mem_boxCube h0R y j).1
  have hy'_i : y' i = 0 := ODE.clampCube_apply_eq_left_of_le h0R hyi.le
  fin_cases i <;> [change 0 ≤ nonautField Q.toParams Q.Λ t y' 0;
    change 0 ≤ nonautField Q.toParams Q.Λ t y' 1; change 0 ≤ nonautField Q.toParams Q.Λ t y' 2]
  · change y' 0 = 0 at hy'_i; rw [nonautField_apply_zero, hy'_i]
    simp only [mul_zero, zero_mul, sub_zero]
    exact add_nonneg (Q.Λ_nonneg t) (mul_nonneg Q.hq.le (hy'_nn 1))
  · change y' 1 = 0 at hy'_i; rw [nonautField_apply_one, hy'_i]; simp only [mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg Q.effBeta_pos.le (hy'_nn 0)) (hy'_nn 2)
  · change y' 2 = 0 at hy'_i; rw [nonautField_apply_two, hy'_i]; simp only [mul_zero, sub_zero]
    exact mul_nonneg Q.effProd_pos.le (hy'_nn 1)

private lemma nonaut_sum_affine_on_Ico {Q : NonautParams} {a T : ℝ} {u : ℝ → State}
    (hu_cont : ContinuousOn u (Ico a T))
    (hu_deriv : ∀ s ∈ Ico a T, HasDerivWithinAt u (nonautField Q.toParams Q.Λ s (u s)) (Ici s) s)
    (hu_nn : ∀ s ∈ Ico a T, u s ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t ∈ Ico a T) :
    u t 0 + u t 1 ≤ (u a 0 + u a 1) * Real.exp (-Q.muStar * (t - a)) +
      (Q.ΛM / Q.muStar) * (1 - Real.exp (-Q.muStar * (t - a))) := by
  let V : ℝ → ℝ := fun s ↦ u s 0 + u s 1
  let V' : ℝ → ℝ := fun s ↦
    nonautField Q.toParams Q.Λ s (u s) 0 + nonautField Q.toParams Q.Λ s (u s) 1
  have hVle : ∀ s ∈ Ico a T, V' s ≤ -Q.muStar * V s + Q.ΛM := fun s hs ↦ by
    have hsnn := mem_nonnegOrthant_iff_coords.mp (hu_nn s hs)
    have hV'eq : V' s = Q.Λ s - Q.μ₁ * u s 0 - Q.μ₂ * u s 1 := by
      dsimp only [V']; simp only [nonautField_apply_zero, nonautField_apply_one]; ring
    have h1 := mul_le_mul_of_nonneg_right Q.muStar_le_mu₁ hsnn.1
    have h2 := mul_le_mul_of_nonneg_right Q.muStar_le_mu₂ hsnn.2.1
    dsimp only [V]; linarith [Q.Λ_le s]
  exact ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico Q.muStar_pos
    ((coord_continuousOn hu_cont 0).add (coord_continuousOn hu_cont 1))
    (fun s hs ↦ (hasDerivWithinAt_coord (hu_deriv s hs) 0).add
      (hasDerivWithinAt_coord (hu_deriv s hs) 1)) hVle ht

private lemma nonaut_z_affine_on_Ico {Q : NonautParams} {a T M : ℝ} {u : ℝ → State}
    (hu_cont : ContinuousOn u (Ico a T))
    (hu_deriv : ∀ s ∈ Ico a T, HasDerivWithinAt u (nonautField Q.toParams Q.Λ s (u s)) (Ici s) s)
    (hu_y_le : ∀ s ∈ Ico a T, u s 1 ≤ M) {t : ℝ} (ht : t ∈ Ico a T) :
    u t 2 ≤ Real.exp (-Q.μ₃ * (t - a)) * u a 2 +
      Q.effProd * M * ((1 - Real.exp (-Q.μ₃ * (t - a))) / Q.μ₃) :=
  (ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico Q.hμ₃ (c := Q.effProd * M)
    (coord_continuousOn hu_cont 2)
    (fun s hs ↦ hasDerivWithinAt_coord (hu_deriv s hs) 2) (fun s hs ↦ by
      rw [nonautField_apply_two]
      linarith [mul_le_mul_of_nonneg_left (hu_y_le s hs) Q.effProd_pos.le]) ht).trans_eq (by ring)

/-- **Global existence and uniqueness for the nonautonomous HBV system**: for any initial time
`t₀ : ℝ` and nonnegative initial state `u₀ ∈ ODE.nonnegOrthant (Fin 3)`, there exists a unique
global forward solution `u` on `[t₀, ∞)` remaining in `ODE.nonnegOrthant (Fin 3)`. -/
theorem existsUnique_global_nonautSol (Q : NonautParams) (t₀ : ℝ) {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    ∃ u : ℝ → State, IsNonautSolOnIci Q.toParams Q.Λ t₀ u₀ u ∧
      (∀ t ∈ Ici t₀, u t ∈ ODE.nonnegOrthant (Fin 3)) ∧
      ∀ v : ℝ → State, IsNonautSolOnIci Q.toParams Q.Λ t₀ u₀ v → EqOn v u (Ici t₀) := by
  let Mxy : ℝ := nonautXYBound Q u₀
  let Mz : ℝ := nonautZBound Q u₀
  let R : ℝ := max Mxy Mz + 1
  have h0R : 0 ≤ R := by
    have := (nonautXYBound_pos Q u₀).le
    have := nonautZBound_nonneg Q u₀
    dsimp only [R]; positivity
  let F : ℝ → State → State := fun t y ↦ nonautField Q.toParams Q.Λ t (ODE.clampCube h0R y)
  have hF_cont : Continuous (uncurry F) := (continuous_nonautField Q.toParams Q.hΛ_cont).comp
    (continuous_fst.prodMk ((ODE.continuous_clampCube h0R).comp continuous_snd))
  have hF_lip : ∀ t : ℝ, ∀ y z : State,
      ‖F t y - F t z‖ ≤ (boxLipConst Q.toParams R : ℝ) * ‖y - z‖ := fun t y z ↦ by
    have hsub : ODE.boxCube (Fin 3) 0 R ⊆ ODE.boxCube (Fin 3) (-R) R := fun w hw i ↦
      ⟨by linarith [h0R, (hw i).1], (hw i).2⟩
    have h1 := (lipschitzOnWith_nonautField_boxCube Q.toParams Q.Λ R t).dist_le_mul
      (ODE.clampCube h0R y) (hsub (ODE.clampCube_mem_boxCube h0R y))
      (ODE.clampCube h0R z) (hsub (ODE.clampCube_mem_boxCube h0R z))
    have h2 := (ODE.lipschitzWith_one_clampCube (ι := Fin 3) h0R).dist_le_mul y z
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (boxLipConst Q.toParams R).2)
  let u : ℝ → State := ODE.nonautFlowGlobal F t₀ u₀
  have hu_init : u t₀ = u₀ := ODE.nonautFlowGlobal_init F t₀ u₀
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (F t (u t)) t :=
    ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip t₀ u₀
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  have hu_nn : ∀ t ∈ Ici t₀, u t ∈ ODE.nonnegOrthant (Fin 3) := fun t ht ↦
    ODE.mem_nonnegOrthant_of_inward (a := t₀) (b := t) hu_cont.continuousOn
      (fun s _ ↦ hu_deriv s) (hu_init.symm ▸ hu₀) (fun s _ ↦ hF_lip s)
      (fun s _ _ _ _ hyi ↦ clamped_nonautField_inward h0R hyi) t ⟨ht, le_rfl⟩
  have hu_box_all : ∀ t ∈ Ici t₀, u t ∈ ODE.boxCube (Fin 3) 0 R := fun b hb ↦ by
    let S : Set ℝ := {t ∈ Icc t₀ b | Mxy + 1 / 2 ≤ u t 0 + u t 1 ∨ Mz + 1 / 2 ≤ u t 2}
    have hS_closed : IsClosed S := isClosed_Icc.inter
      ((isClosed_le continuous_const ((EuclideanSpace.proj 0).continuous.comp hu_cont |>.add
        ((EuclideanSpace.proj 1).continuous.comp hu_cont))).union
      (isClosed_le continuous_const ((EuclideanSpace.proj 2).continuous.comp hu_cont)))
    have hmk_box : ∀ s ≥ t₀, u s 0 + u s 1 < Mxy + 1 / 2 → u s 2 < Mz + 1 / 2 →
        u s ∈ ODE.boxCube (Fin 3) 0 R := fun s hs h1 h2 ↦ by
      have hsnn := mem_nonnegOrthant_iff_coords.mp (hu_nn s hs)
      have hMR : Mxy + 1 / 2 ≤ R := by dsimp only [R]; linarith [le_max_left Mxy Mz]
      have hZR : Mz + 1 / 2 ≤ R := by dsimp only [R]; linarith [le_max_right Mxy Mz]
      rw [mem_boxCube_iff_coords]
      exact ⟨⟨hsnn.1, by linarith⟩, ⟨hsnn.2.1, by linarith⟩, ⟨hsnn.2.2, by linarith⟩⟩
    have hS_empty : S = ∅ := by
      by_contra hne
      let t_star : ℝ := sInf S
      have hmem : t_star ∈ S :=
        hS_closed.csInf_mem (nonempty_iff_ne_empty.mpr hne) ⟨t₀, fun _ h ↦ h.1.1⟩
      have ht₀_lt : t₀ < t_star := lt_of_le_of_ne hmem.1.1 (fun heq ↦ by
        have h_at := hmem.2
        rw [← heq, hu_init] at h_at
        rcases h_at with h1 | h2
        · dsimp only [Mxy] at h1; rw [nonautXYBound_def] at h1
          linarith [le_max_left (u₀ 0 + u₀ 1) (Q.ΛM / Q.muStar)]
        · dsimp only [Mz] at h2; rw [nonautZBound_def] at h2
          linarith [le_max_left (u₀ 2) (Q.effProd * Mxy / Q.μ₃)])
      have h_in_box : ∀ s ∈ Ico t₀ t_star, u s ∈ ODE.boxCube (Fin 3) 0 R := fun s hs ↦ by
        have hnotS : s ∉ S := fun hsS ↦ (not_le_of_gt hs.2) (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ hsS)
        exact hmk_box s hs.1
          (lt_of_not_ge fun h ↦ hnotS ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, Or.inl h⟩)
          (lt_of_not_ge fun h ↦ hnotS ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, Or.inr h⟩)
      have hd_unclamped : ∀ s ∈ Ico t₀ t_star,
          HasDerivWithinAt u (nonautField Q.toParams Q.Λ s (u s)) (Ici s) s := fun s hs ↦ by
        have heq : F s (u s) = nonautField Q.toParams Q.Λ s (u s) := by
          dsimp only [F]; rw [ODE.clampCube_eq_self h0R (h_in_box s hs)]
        exact heq ▸ (hu_deriv s).hasDerivWithinAt
      have hsum_Ico : ∀ s ∈ Ico t₀ t_star, u s 0 + u s 1 ≤ Mxy := fun s hs ↦ by
        have h1 := nonaut_sum_affine_on_Ico hu_cont.continuousOn hd_unclamped
          (fun r hr ↦ hu_nn r hr.1) hs
        rw [hu_init] at h1
        exact h1.trans (nonaut_convex_comb_exp_le Q.muStar_pos (sub_nonneg.mpr hs.1))
      have hz_Ico : ∀ s ∈ Ico t₀ t_star, u s 2 ≤ Mz := fun s hs ↦ by
        have h1 := nonaut_z_affine_on_Ico (M := Mxy) hu_cont.continuousOn hd_unclamped
          (fun r hr ↦ by
            linarith [hsum_Ico r hr, (mem_nonnegOrthant_iff_coords.mp (hu_nn r hr.1)).1]) hs
        rw [hu_init, show Real.exp (-Q.μ₃ * (s - t₀)) * u₀ 2 + Q.effProd * Mxy *
            ((1 - Real.exp (-Q.μ₃ * (s - t₀))) / Q.μ₃) = u₀ 2 * Real.exp (-Q.μ₃ * (s - t₀)) +
              (Q.effProd * Mxy / Q.μ₃) * (1 - Real.exp (-Q.μ₃ * (s - t₀))) by ring] at h1
        exact h1.trans (nonaut_convex_comb_exp_le Q.hμ₃ (sub_nonneg.mpr hs.1))
      have hne_nhds : (𝓝[Ico t₀ t_star] t_star).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht₀_lt]; infer_instance
      have hlim_sum : u t_star 0 + u t_star 1 ≤ Mxy := le_of_tendsto
        ((((EuclideanSpace.proj 0).continuous.comp hu_cont).add
          ((EuclideanSpace.proj 1).continuous.comp hu_cont)).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hsum_Ico)
      have hlim_z : u t_star 2 ≤ Mz := le_of_tendsto
        (((EuclideanSpace.proj 2).continuous.comp hu_cont).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall hz_Ico)
      rcases hmem.2 with h1 | h2 <;> linarith
    have hnotS : b ∉ S := fun h ↦ by rw [hS_empty] at h; exact h
    exact hmk_box b hb (lt_of_not_ge fun h ↦ hnotS ⟨⟨hb, le_rfl⟩, Or.inl h⟩)
      (lt_of_not_ge fun h ↦ hnotS ⟨⟨hb, le_rfl⟩, Or.inr h⟩)
  have hu_sol : IsNonautSolOnIci Q.toParams Q.Λ t₀ u₀ u :=
    isNonautSolOnIci_iff.mpr ⟨hu_init, fun t ht ↦ by
      have heq : F t (u t) = nonautField Q.toParams Q.Λ t (u t) := by
        dsimp only [F]; rw [ODE.clampCube_eq_self h0R (hu_box_all t ht)]
      exact heq ▸ (hu_deriv t).hasDerivWithinAt⟩
  exact ⟨u, hu_sol, hu_nn, fun v hv ↦ eqOn_Ici_of_isNonautSolOnIci hv hu_sol⟩

/-- Canonical global forward solution of the nonautonomous HBV ODE starting at `u₀` at time `t₀`
when `u₀ ∈ ODE.nonnegOrthant (Fin 3)` (and defaulting to `fun _ ↦ u₀` otherwise). -/
noncomputable def nonautSol (Q : NonautParams) (t₀ : ℝ) (u₀ : State) : ℝ → State :=
  @dite _ (u₀ ∈ ODE.nonnegOrthant (Fin 3)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_global_nonautSol Q t₀ h)) (fun _ _ ↦ u₀)

/-- Defining equality for `HBV.nonautSol`. -/
theorem nonautSol_def (Q : NonautParams) (t₀ : ℝ) (u₀ : State) :
    nonautSol Q t₀ u₀ =
      @dite _ (u₀ ∈ ODE.nonnegOrthant (Fin 3)) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_global_nonautSol Q t₀ h)) (fun _ _ ↦ u₀) := by
  rfl

/-- `HBV.nonautSol Q t₀ u₀` is a global forward solution on `[t₀, ∞)` whenever
`u₀ ∈ ODE.nonnegOrthant (Fin 3)`. -/
theorem nonautSol_spec (Q : NonautParams) (t₀ : ℝ) {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) :
    IsNonautSolOnIci Q.toParams Q.Λ t₀ u₀ (nonautSol Q t₀ u₀) := by
  rw [nonautSol_def]; split_ifs
  exact (Classical.choose_spec (existsUnique_global_nonautSol Q t₀ hu₀)).1

/-- Any global nonautonomous HBV solution starting at `u₀ ∈ ODE.nonnegOrthant (Fin 3)` coincides
with `HBV.nonautSol Q t₀ u₀` on `[t₀, ∞)`. -/
theorem nonautSol_eq_of_isNonautSolOnIci {Q : NonautParams} {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {v : ℝ → State}
    (hv : IsNonautSolOnIci Q.toParams Q.Λ t₀ u₀ v) :
    EqOn v (nonautSol Q t₀ u₀) (Ici t₀) :=
  eqOn_Ici_of_isNonautSolOnIci hv (nonautSol_spec Q t₀ hu₀)

@[simp, grind =]
theorem nonautSol_init (Q : NonautParams) (t₀ : ℝ) (u₀ : State) :
    nonautSol Q t₀ u₀ t₀ = u₀ := by
  rw [nonautSol_def]; split_ifs with hu₀
  · exact (Classical.choose_spec (existsUnique_global_nonautSol Q t₀ hu₀)).1.init
  · rfl

/-- Nonnegativity invariance: `HBV.nonautSol Q t₀ u₀ t ∈ ODE.nonnegOrthant (Fin 3)` for all
`t ≥ t₀` whenever `u₀ ∈ ODE.nonnegOrthant (Fin 3)`. -/
theorem nonautSol_mem_nonnegOrthant (Q : NonautParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    nonautSol Q t₀ u₀ t ∈ ODE.nonnegOrthant (Fin 3) :=
  nonautSol_mem_nonnegOrthant_Ici (fun s _ ↦ Q.Λ_nonneg s) hu₀ (nonautSol_spec Q t₀ hu₀) t ht

/-- Strict positivity of all three coordinates along `HBV.nonautSol` from strictly positive
initial data. -/
theorem nonautSol_pos_of_pos_init (Q : NonautParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : 0 < u₀ 0 ∧ 0 < u₀ 1 ∧ 0 < u₀ 2) {t : ℝ} (ht : t₀ ≤ t) :
    0 < nonautSol Q t₀ u₀ t 0 ∧ 0 < nonautSol Q t₀ u₀ t 1 ∧ 0 < nonautSol Q t₀ u₀ t 2 :=
  nonautSol_pos_of_pos_init_Ici (fun s _ ↦ Q.Λ_nonneg s) hu₀
    (nonautSol_spec Q t₀ (mem_nonnegOrthant_iff_coords.mpr ⟨hu₀.1.le, hu₀.2.1.le, hu₀.2.2.le⟩))
    t ht

/-- Sharp exponential upper bound for `x(t) + y(t)` along `HBV.nonautSol`. -/
theorem nonautSol_sum_exp_le (Q : NonautParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    nonautSol Q t₀ u₀ t 0 + nonautSol Q t₀ u₀ t 1 ≤
      (u₀ 0 + u₀ 1) * Real.exp (-Q.muStar * (t - t₀)) +
        (Q.ΛM / Q.muStar) * (1 - Real.exp (-Q.muStar * (t - t₀))) := by
  have hu := nonautSol_spec Q t₀ hu₀
  simpa only [nonautSol_init] using nonaut_sum_affine_on_Ico (a := t₀) (T := t + 1)
    (hu.continuousOn.mono Ico_subset_Ici_self) (fun s hs ↦ hu.hasDerivWithinAt_Ici hs.1)
    (fun s hs ↦ nonautSol_mem_nonnegOrthant Q hu₀ hs.1) ⟨ht, by linarith⟩

/-- Uniform upper and lower bounds
`0 ≤ nonautSol Q t₀ u₀ t 0 + nonautSol Q t₀ u₀ t 1 ≤ HBV.nonautXYBound Q u₀` for all `t ≥ t₀`. -/
theorem nonautSol_sum_le (Q : NonautParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ nonautSol Q t₀ u₀ t 0 + nonautSol Q t₀ u₀ t 1 ∧
      nonautSol Q t₀ u₀ t 0 + nonautSol Q t₀ u₀ t 1 ≤ nonautXYBound Q u₀ := by
  have hnn := mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hu₀ ht)
  exact ⟨add_nonneg hnn.1 hnn.2.1, (nonautSol_sum_exp_le Q hu₀ ht).trans
    (nonaut_convex_comb_exp_le Q.muStar_pos (sub_nonneg.mpr ht))⟩

/-- Sharp exponential upper bound for `z(t)` along `HBV.nonautSol`. -/
theorem nonautSol_z_exp_le (Q : NonautParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ nonautSol Q t₀ u₀ t 2 ∧
      nonautSol Q t₀ u₀ t 2 ≤ Real.exp (-Q.μ₃ * (t - t₀)) * u₀ 2 +
        Q.effProd * nonautXYBound Q u₀ * ((1 - Real.exp (-Q.μ₃ * (t - t₀))) / Q.μ₃) := by
  have hnn := mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hu₀ ht)
  refine ⟨hnn.2.2, ?_⟩
  have hu := nonautSol_spec Q t₀ hu₀
  simpa only [nonautSol_init] using nonaut_z_affine_on_Ico (a := t₀) (T := t + 1)
    (M := nonautXYBound Q u₀) (hu.continuousOn.mono Ico_subset_Ici_self)
    (fun s hs ↦ hu.hasDerivWithinAt_Ici hs.1) (fun s hs ↦ by
      linarith [(nonautSol_sum_le Q hu₀ hs.1).2,
        (mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hu₀ hs.1)).1])
    ⟨ht, by linarith⟩

/-- Uniform upper bound `nonautSol Q t₀ u₀ t 2 ≤ HBV.nonautZBound Q u₀` for all `t ≥ t₀`. -/
theorem nonautSol_z_le_max (Q : NonautParams) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    nonautSol Q t₀ u₀ t 2 ≤ nonautZBound Q u₀ := by
  have h := (nonautSol_z_exp_le Q hu₀ ht).2
  rw [show Real.exp (-Q.μ₃ * (t - t₀)) * u₀ 2 + Q.effProd * nonautXYBound Q u₀ *
      ((1 - Real.exp (-Q.μ₃ * (t - t₀))) / Q.μ₃) = u₀ 2 * Real.exp (-Q.μ₃ * (t - t₀)) +
        (Q.effProd * nonautXYBound Q u₀ / Q.μ₃) * (1 - Real.exp (-Q.μ₃ * (t - t₀))) by ring] at h
  exact h.trans (nonaut_convex_comb_exp_le Q.hμ₃ (sub_nonneg.mpr ht))

/-- Exponential `L¹` upper bound for `x(t) + y(t) + z(t)` when `Q.effProd < Q.μ₂` with decay rate
`α = min Q.μ₁ (min (Q.μ₂ - Q.effProd) Q.μ₃)`. -/
theorem nonautSol_l1_exp_le (Q : NonautParams) (hprod : Q.effProd < Q.μ₂) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    let α := min Q.μ₁ (min (Q.μ₂ - Q.effProd) Q.μ₃)
    nonautSol Q t₀ u₀ t 0 + nonautSol Q t₀ u₀ t 1 + nonautSol Q t₀ u₀ t 2 ≤
      (u₀ 0 + u₀ 1 + u₀ 2) * Real.exp (-α * (t - t₀)) +
        (Q.ΛM / α) * (1 - Real.exp (-α * (t - t₀))) := by
  intro α
  have hα_pos : 0 < α := lt_min Q.hμ₁ (lt_min (sub_pos.mpr hprod) Q.hμ₃)
  let u := nonautSol Q t₀ u₀
  have hu := nonautSol_spec Q t₀ hu₀
  let L : ℝ → ℝ := fun s ↦ u s 0 + u s 1 + u s 2
  let L' : ℝ → ℝ := fun s ↦ nonautField Q.toParams Q.Λ s (u s) 0 +
    nonautField Q.toParams Q.Λ s (u s) 1 + nonautField Q.toParams Q.Λ s (u s) 2
  have hLle : ∀ s ∈ Ici t₀, L' s ≤ -α * L s + Q.ΛM := fun s hs ↦ by
    have hsnn := mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hu₀ hs)
    have hL'eq : L' s = Q.Λ s - Q.μ₁ * u s 0 - (Q.μ₂ - Q.effProd) * u s 1 - Q.μ₃ * u s 2 := by
      dsimp only [L']; simp only [nonautField_apply_zero, nonautField_apply_one,
        nonautField_apply_two]; ring
    have h1 := mul_le_mul_of_nonneg_right (min_le_left Q.μ₁ (min (Q.μ₂ - Q.effProd) Q.μ₃)) hsnn.1
    have h2 := mul_le_mul_of_nonneg_right
      ((min_le_right Q.μ₁ _).trans (min_le_left (Q.μ₂ - Q.effProd) Q.μ₃)) hsnn.2.1
    have h3 := mul_le_mul_of_nonneg_right
      ((min_le_right Q.μ₁ _).trans (min_le_right (Q.μ₂ - Q.effProd) Q.μ₃)) hsnn.2.2
    dsimp only [L]; linarith [Q.Λ_le s]
  simpa only [L, u, nonautSol_init] using
    ODE.le_affine_exp_of_hasDerivWithinAt_le (V := L) (V' := L') hα_pos
      (((coord_continuousOn hu.continuousOn 0).add (coord_continuousOn hu.continuousOn 1)).add
        (coord_continuousOn hu.continuousOn 2))
      (fun s hs ↦ ((hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici hs) 0).add
        (hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici hs) 1)).add
        (hasDerivWithinAt_coord (hu.hasDerivWithinAt_Ici hs) 2)) hLle ht

/-- Uniform `L¹` upper bound when `Q.effProd < Q.μ₂`: `x(t) + y(t) + z(t)` is bounded by
`max (u₀ 0 + u₀ 1 + u₀ 2) (Q.ΛM / min Q.μ₁ (min (Q.μ₂ - Q.effProd) Q.μ₃))`. -/
theorem nonautSol_l1_le (Q : NonautParams) (hprod : Q.effProd < Q.μ₂) {t₀ : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) {t : ℝ} (ht : t₀ ≤ t) :
    let α := min Q.μ₁ (min (Q.μ₂ - Q.effProd) Q.μ₃)
    nonautSol Q t₀ u₀ t 0 + nonautSol Q t₀ u₀ t 1 + nonautSol Q t₀ u₀ t 2 ≤
      max (u₀ 0 + u₀ 1 + u₀ 2) (Q.ΛM / α) := by
  intro α
  have hα_pos : 0 < α := lt_min Q.hμ₁ (lt_min (sub_pos.mpr hprod) Q.hμ₃)
  exact (nonautSol_l1_exp_le Q hprod hu₀ ht).trans
    (nonaut_convex_comb_exp_le hα_pos (sub_nonneg.mpr ht))

/-- **Flow cocycle law** for `HBV.nonautSol`: restarting at `s ≥ t₀` from `nonautSol Q t₀ u₀ s`
reproduces `nonautSol Q t₀ u₀ t` for all `t ≥ s`. -/
theorem nonautSol_comp (Q : NonautParams) {t₀ s t : ℝ} {u₀ : State}
    (hu₀ : u₀ ∈ ODE.nonnegOrthant (Fin 3)) (hs : t₀ ≤ s) (ht : s ≤ t) :
    nonautSol Q s (nonautSol Q t₀ u₀ s) t = nonautSol Q t₀ u₀ t :=
  (nonautSol_eq_of_isNonautSolOnIci (nonautSol_mem_nonnegOrthant Q hu₀ hs)
    (isNonautSolOnIci_iff.mpr ⟨rfl, fun _ hr ↦ ((nonautSol_spec Q t₀ hu₀).hasDerivWithinAt
      (hs.trans hr)).mono (Ici_subset_Ici.mpr hs)⟩) ht).symm

/-- Uniform box radius covering all trajectories starting in
`ODE.nonnegOrthant (Fin 3) ∩ closedBall 0 R`. -/
noncomputable def ballBoxRadius (Q : NonautParams) (R : ℝ) : ℝ :=
  max (max (2 * R) (Q.ΛM / Q.muStar))
    (max R (Q.effProd * max (2 * R) (Q.ΛM / Q.muStar) / Q.μ₃))

/-- Defining equality for `HBV.ballBoxRadius`. -/
theorem ballBoxRadius_def (Q : NonautParams) (R : ℝ) :
    ballBoxRadius Q R =
      max (max (2 * R) (Q.ΛM / Q.muStar))
        (max R (Q.effProd * max (2 * R) (Q.ΛM / Q.muStar) / Q.μ₃)) := by rfl

private lemma nonautSol_mem_boxCube_of_closedBall (Q : NonautParams) {c : State} {R : ℝ}
    {t₀ : ℝ} {x : State} (hx : x ∈ ODE.nonnegOrthant (Fin 3))
    (hx_ball : x ∈ Metric.closedBall c R) {t : ℝ} (ht : t₀ ≤ t) :
    nonautSol Q t₀ x t ∈
      ODE.boxCube (Fin 3) (-ballBoxRadius Q (‖c‖ + R)) (ballBoxRadius Q (‖c‖ + R)) := by
  have hnorm : ‖x‖ ≤ ‖c‖ + R := by
    have hd : dist x c ≤ R := Metric.mem_closedBall.mp hx_ball
    rw [dist_eq_norm] at hd; linarith [norm_le_norm_sub_add x c]
  have hbd : ∀ i : Fin 3, x i ≤ ‖c‖ + R := fun i ↦
    (abs_le.mp ((abs_coord_le_norm x i).trans hnorm)).2
  let Mxy := max (2 * (‖c‖ + R)) (Q.ΛM / Q.muStar)
  let Mz := max (‖c‖ + R) (Q.effProd * Mxy / Q.μ₃)
  have hxy : nonautXYBound Q x ≤ Mxy :=
    max_le (le_max_of_le_left (by linarith [hbd 0, hbd 1])) (le_max_right _ _)
  have hz : nonautZBound Q x ≤ Mz := max_le (le_max_of_le_left (hbd 2)) (le_max_of_le_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy Q.effProd_pos.le) Q.hμ₃.le))
  have hnn := mem_nonnegOrthant_iff_coords.mp (nonautSol_mem_nonnegOrthant Q hx ht)
  have hsum : nonautSol Q t₀ x t 0 + nonautSol Q t₀ x t 1 ≤ ballBoxRadius Q (‖c‖ + R) := by
    rw [ballBoxRadius_def]; exact (nonautSol_sum_le Q hx ht).2.trans (hxy.trans (le_max_left _ _))
  have hzle : nonautSol Q t₀ x t 2 ≤ ballBoxRadius Q (‖c‖ + R) := by
    rw [ballBoxRadius_def]; exact (nonautSol_z_le_max Q hx ht).trans (hz.trans (le_max_right _ _))
  have hB0 : 0 ≤ ballBoxRadius Q (‖c‖ + R) := by
    rw [ballBoxRadius_def]
    exact le_max_of_le_left (le_max_of_le_right (div_pos Q.ΛM_pos Q.muStar_pos).le)
  rw [mem_boxCube_iff_coords]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, hzle⟩⟩

/-- **Finite-time exponential Lipschitz comparison on bounded subsets of `ODE.nonnegOrthant`**:
solutions starting in `ODE.nonnegOrthant (Fin 3) ∩ closedBall c R` satisfy an explicit Grönwall
bound with Lipschitz constant `HBV.boxLipConst Q.toParams (HBV.ballBoxRadius Q (‖c‖ + R))`. -/
theorem nonautSol_dist_le_of_closedBall (Q : NonautParams) {c : State} {R : ℝ}
    {t₀ t : ℝ} (ht : t₀ ≤ t) {x y : State}
    (hx : x ∈ ODE.nonnegOrthant (Fin 3) ∩ Metric.closedBall c R)
    (hy : y ∈ ODE.nonnegOrthant (Fin 3) ∩ Metric.closedBall c R) :
    dist (nonautSol Q t₀ x t) (nonautSol Q t₀ y t) ≤
      dist x y *
        Real.exp ((boxLipConst Q.toParams (ballBoxRadius Q (‖c‖ + R)) : ℝ) * (t - t₀)) := by
  let B : ℝ := ballBoxRadius Q (‖c‖ + R)
  have hx_sol := nonautSol_spec Q t₀ hx.1
  have hy_sol := nonautSol_spec Q t₀ hy.1
  have hgr := ODE.norm_sol_sub_le_of_perturbed (a := t₀) (b := t)
    (v₁ := nonautField Q.toParams Q.Λ) (v₂ := nonautField Q.toParams Q.Λ)
    (s := fun _ ↦ ODE.boxCube (Fin 3) (-B) B) (L := (boxLipConst Q.toParams B : ℝ)) (δ := 0)
    (hx_sol.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hx_sol.hasDerivAt hs.1)
    (fun s hs ↦ nonautSol_mem_boxCube_of_closedBall Q hx.1 hx.2 hs.1.le)
    (hy_sol.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hy_sol.hasDerivAt hs.1)
    (fun s hs ↦ nonautSol_mem_boxCube_of_closedBall Q hy.1 hy.2 hs.1.le)
    (fun s _ u hu v hv ↦
      (lipschitzOnWith_nonautField_boxCube Q.toParams Q.Λ B s).norm_sub_le hu hv)
    (fun _ _ ↦ by simp) t ⟨ht, le_rfl⟩
  simpa only [nonautSol_init, gronwallBound_ε0, dist_eq_norm] using hgr

/-- Exponential decay threshold estimate: if `Δ ≥ log (max (a / b) 1) / γ`, then
`exp (-γ * Δ) ≤ b / a`. -/
theorem exp_neg_mul_le_div {a b γ Δ T : ℝ} (ha : 0 < a) (hb : 0 < b) (hγ : 0 < γ)
    (hT : T = Real.log (max (a / b) 1) / γ) (hΔ : T ≤ Δ) : Real.exp (-γ * Δ) ≤ b / a := by
  have harg : Real.log (max (a / b) 1) ≤ γ * Δ :=
    (by rw [hT]; field_simp [hγ.ne'] : Real.log _ = γ * T).trans_le
      (mul_le_mul_of_nonneg_left hΔ hγ.le)
  calc Real.exp (-γ * Δ) ≤ Real.exp (-Real.log (max (a / b) 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = (max (a / b) 1)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ ≤ (a / b)⁻¹ := inv_anti₀ (by positivity) (le_max_left _ _)
    _ = b / a := inv_div a b

/-- Uniform waiting-time bound for `x(τ) + y(τ) ≤ Q.ΛM / Q.muStar + δ` from initial states in
`ODE.nonnegOrthant (Fin 3) ∩ Metric.closedBall 0 R`. -/
theorem wait_sum_le_of_closedBall (Q : NonautParams) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    0 ≤ Real.log (max (2 * R / δ) 1) / Q.muStar ∧
      ∀ t₀ : ℝ, ∀ x ∈ ODE.nonnegOrthant (Fin 3) ∩ Metric.closedBall 0 R,
        ∀ τ ≥ t₀ + Real.log (max (2 * R / δ) 1) / Q.muStar,
          nonautSol Q t₀ x τ 0 + nonautSol Q t₀ x τ 1 ≤ Q.ΛM / Q.muStar + δ := by
  have hT₁_nn : 0 ≤ Real.log (max (2 * R / δ) 1) / Q.muStar :=
    div_nonneg (Real.log_nonneg (le_max_right _ _)) Q.muStar_pos.le
  refine ⟨hT₁_nn, fun t₀ x hx τ hτ ↦ ?_⟩
  have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.2
  have hx0 : x 0 ≤ R := (abs_le.mp ((abs_coord_le_norm x 0).trans hnorm)).2
  have hx1 : x 1 ≤ R := (abs_le.mp ((abs_coord_le_norm x 1).trans hnorm)).2
  have h1 := nonautSol_sum_exp_le Q hx.1 (t₀ := t₀) (t := τ) (by linarith)
  have hexp_le : Real.exp (-Q.muStar * (τ - t₀)) ≤ δ / (2 * R) :=
    exp_neg_mul_le_div (mul_pos zero_lt_two hR) hδ Q.muStar_pos rfl (by linarith)
  have hterm1 : (x 0 + x 1) * Real.exp (-Q.muStar * (τ - t₀)) ≤ δ :=
    (mul_le_mul (show x 0 + x 1 ≤ 2 * R by linarith) hexp_le (Real.exp_pos _).le
      (by positivity)).trans_eq (by field_simp [hR.ne'])
  have hterm2 := mul_le_of_le_one_right (div_nonneg Q.ΛM_pos.le Q.muStar_pos.le)
    (by linarith [Real.exp_pos (-Q.muStar * (τ - t₀))] : 1 - Real.exp (-Q.muStar * (τ - t₀)) ≤ 1)
  linarith

end HBV

end Papers.arxiv_2305_08210

end
