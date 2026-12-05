module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giacomo Albi and Federica Ferrarese, "Kinetic description of swarming dynamics with topological
interaction and transient leaders", arXiv:2307.12044 (2023), https://arxiv.org/abs/2307.12044.
Original paper copyright (c) 2023 Giacomo Albi and Federica Ferrarese, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_12044/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Shared Definitions, Interaction Forces, and Binary Kernel (`arXiv:2307.12044`)

Shared microscopic and binary interaction definitions from Giacomo Albi and Federica Ferrarese,
*Kinetic description of swarming dynamics with topological interaction and transient leaders*
(`AF_arxiv.tex`, `arXiv:2307.12044`):

- Binary follower/leader label indicator (`labelIndicator`) on `Fin 2`.
- Smooth sigmoid perception weight (`perceptionSigmoid`) around a threshold, linked to
  `Real.sigmoid`.
- Pairwise repulsion, alignment, attraction, leader self-propulsion, fixed-source attraction, and
  centre-of-mass return forces (`repulsionForce`, `alignmentForce`, `attractionForce`,
  `selfPropulsion`, `sourceForce`, `centreForce`).
- Parameter bundle (`SwarmParams`), 2D/3D Table 1 benchmark configurations (`params2D`, `params3D`),
  combined binary interaction kernel (`binaryKernel`), and post-interaction velocity map
  (`binaryPostVel`, `binaryVelMap`).

## Source correspondence
- Section 2, eqs. (2.2)–(2.8) (`eq:repulsion`–`eq:centre_of_mass`)
- Section 3.1, eqs. (3.5)–(3.6) (`eq:binary`, `eq:binary2`)
- Section 5, Table 1 (`tab:all_parameters`), eqs. in Sections 5.1.2 and 5.2

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2307_12044

open Filter
open scoped RealInnerProductSpace Topology

section Labels

/-- Indicator on binary leadership labels (`0` = follower, `1` = leader). -/
def labelIndicator (lam : Fin 2) : ℝ := if lam = 0 then 0 else 1

/-- Unfolding lemma for `labelIndicator`. -/
theorem labelIndicator_def (lam : Fin 2) :
    labelIndicator lam = if lam = 0 then 0 else 1 := by rfl

@[simp, grind =] theorem labelIndicator_zero : labelIndicator 0 = 0 := by
  simp [labelIndicator_def]

@[simp, grind =] theorem labelIndicator_one : labelIndicator 1 = 1 := by
  simp [labelIndicator_def]

/-- Nonnegativity of `labelIndicator`. -/
theorem labelIndicator_nonneg (lam : Fin 2) : 0 ≤ labelIndicator lam := by
  fin_cases lam <;> simp

/-- Upper bound `1` on `labelIndicator`. -/
theorem labelIndicator_le_one (lam : Fin 2) : labelIndicator lam ≤ 1 := by
  fin_cases lam <;> simp

end Labels

section Sigmoid

/-- Sigmoid perception weight `φ_ε(r; r̄) = (1 + exp ((r - r̄) / ε))⁻¹`. -/
noncomputable def perceptionSigmoid (r rBar eps : ℝ) : ℝ :=
  (1 + Real.exp ((r - rBar) / eps))⁻¹

/-- Unfolding lemma for `perceptionSigmoid`. -/
theorem perceptionSigmoid_def (r rBar eps : ℝ) :
    perceptionSigmoid r rBar eps = (1 + Real.exp ((r - rBar) / eps))⁻¹ := by rfl

/-- Connection between `perceptionSigmoid` and Mathlib's `Real.sigmoid`. -/
theorem perceptionSigmoid_eq_realSigmoid (r rBar eps : ℝ) :
    perceptionSigmoid r rBar eps = Real.sigmoid (-((r - rBar) / eps)) := by
  rw [perceptionSigmoid_def, Real.sigmoid_def, neg_neg]

/-- Strict positivity of `perceptionSigmoid`. -/
theorem perceptionSigmoid_pos (r rBar eps : ℝ) : 0 < perceptionSigmoid r rBar eps := by
  rw [perceptionSigmoid_eq_realSigmoid]; exact Real.sigmoid_pos _

/-- Nonnegativity of `perceptionSigmoid`. -/
theorem perceptionSigmoid_nonneg (r rBar eps : ℝ) : 0 ≤ perceptionSigmoid r rBar eps :=
  (perceptionSigmoid_pos r rBar eps).le

/-- Strict upper bound `1` for `perceptionSigmoid`. -/
theorem perceptionSigmoid_lt_one (r rBar eps : ℝ) : perceptionSigmoid r rBar eps < 1 := by
  rw [perceptionSigmoid_eq_realSigmoid]; exact Real.sigmoid_lt_one _

/-- At `r = rBar` with `eps ≠ 0`, `perceptionSigmoid` equals `1 / 2`. -/
theorem perceptionSigmoid_at_threshold (rBar eps : ℝ) (heps : eps ≠ 0) :
    perceptionSigmoid rBar rBar eps = 1 / 2 := by
  have h0 : (rBar - rBar) / eps = 0 := (div_eq_iff heps).mpr (by ring)
  rw [perceptionSigmoid_eq_realSigmoid, h0, neg_zero, Real.sigmoid_zero, one_div]

/-- When `0 < eps`, `perceptionSigmoid r rBar eps` is strictly antitone in `r`. -/
theorem perceptionSigmoid_strictAnti (rBar eps : ℝ) (heps : 0 < eps) :
    StrictAnti (fun r ↦ perceptionSigmoid r rBar eps) := by
  intro a b hab; dsimp only
  rw [perceptionSigmoid_eq_realSigmoid, perceptionSigmoid_eq_realSigmoid]
  exact Real.sigmoid_strictMono
    (neg_lt_neg (div_lt_div_of_pos_right (sub_lt_sub_right hab rBar) heps))

/-- Complement of `perceptionSigmoid` expressed via `Real.sigmoid`. -/
theorem one_sub_perceptionSigmoid (r rBar eps : ℝ) :
    1 - perceptionSigmoid r rBar eps = Real.sigmoid ((r - rBar) / eps) := by
  rw [perceptionSigmoid_eq_realSigmoid, ← Real.sigmoid_neg, neg_neg]

/-- For `0 < eps`, `perceptionSigmoid r rBar eps` tends to `0` as `r → +∞`. -/
theorem tendsto_perceptionSigmoid_atTop (rBar eps : ℝ) (heps : 0 < eps) :
    Tendsto (fun r ↦ perceptionSigmoid r rBar eps) atTop (𝓝 0) := by
  simp_rw [perceptionSigmoid_eq_realSigmoid]
  refine Real.tendsto_sigmoid_atBot.comp (tendsto_neg_atBot_iff.mpr ?_)
  exact (tendsto_atTop_add_const_right atTop (-rBar) tendsto_id).atTop_div_const heps

/-- For `0 < eps`, `perceptionSigmoid r rBar eps` tends to `1` as `r → -∞`. -/
theorem tendsto_perceptionSigmoid_atBot (rBar eps : ℝ) (heps : 0 < eps) :
    Tendsto (fun r ↦ perceptionSigmoid r rBar eps) atBot (𝓝 1) := by
  simp_rw [perceptionSigmoid_eq_realSigmoid]
  refine Real.tendsto_sigmoid_atTop.comp (tendsto_neg_atTop_iff.mpr ?_)
  exact (tendsto_atBot_add_const_right atBot (-rBar) tendsto_id).atBot_div_const heps

end Sigmoid

section Forces

variable {d nSrc : ℕ}

/-- Pairwise repulsion force `A^{rep}(x, x') = -C_{rep} (x' - x) / ‖x' - x‖^2`. -/
noncomputable def repulsionForce (cRep : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (-cRep / ‖x' - x‖ ^ 2) • (x' - x)

/-- Unfolding lemma for `repulsionForce`. -/
theorem repulsionForce_def (cRep : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    repulsionForce cRep x x' = (-cRep / ‖x' - x‖ ^ 2) • (x' - x) := by rfl

@[simp, grind =] theorem repulsionForce_self (cRep : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    repulsionForce cRep x x = 0 := by simp [repulsionForce_def]

/-- Antisymmetry of `repulsionForce` under swapping agents. -/
theorem repulsionForce_swap (cRep : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    repulsionForce cRep x' x = -repulsionForce cRep x x' := by
  rw [repulsionForce_def, repulsionForce_def, norm_sub_rev x x', ← neg_sub x' x, smul_neg]

/-- Euclidean norm of `repulsionForce`. -/
theorem norm_repulsionForce (cRep : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    ‖repulsionForce cRep x x'‖ = |cRep| / ‖x' - x‖ := by
  rw [repulsionForce_def, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_norm]
  by_cases h : ‖x' - x‖ = 0 <;> [simp [h]; field_simp]

/-- Euclidean norm of `repulsionForce` when `0 ≤ cRep`. -/
theorem norm_repulsionForce_of_nonneg {cRep : ℝ} (hc : 0 ≤ cRep)
    (x x' : EuclideanSpace ℝ (Fin d)) : ‖repulsionForce cRep x x'‖ = cRep / ‖x' - x‖ := by
  rw [norm_repulsionForce, abs_of_nonneg hc]

/-- Inner product of `repulsionForce cRep x x'` with `x' - x` when `x ≠ x'`. -/
theorem inner_repulsionForce_sub (cRep : ℝ) {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ≠ x') :
    ⟪repulsionForce cRep x x', x' - x⟫ = -cRep := by
  have hnorm : ‖x' - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.symm)
  rw [repulsionForce_def, real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp

/-- Nonpositivity of `⟪repulsionForce cRep x x', x' - x⟫` for `0 ≤ cRep`. -/
theorem inner_repulsionForce_sub_nonpos {cRep : ℝ} (hc : 0 ≤ cRep)
    (x x' : EuclideanSpace ℝ (Fin d)) : ⟪repulsionForce cRep x x', x' - x⟫ ≤ 0 := by
  by_cases hx : x = x'
  · subst hx; simp
  · rw [inner_repulsionForce_sub cRep hx]; linarith

/-- Pairwise velocity alignment force `A^{ali}(v, v') = C_{ali} (v' - v)`. -/
noncomputable def alignmentForce (cAli : ℝ) (v v' : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := cAli • (v' - v)

/-- Unfolding lemma for `alignmentForce`. -/
theorem alignmentForce_def (cAli : ℝ) (v v' : EuclideanSpace ℝ (Fin d)) :
    alignmentForce cAli v v' = cAli • (v' - v) := by rfl

@[simp, grind =] theorem alignmentForce_self (cAli : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    alignmentForce cAli v v = 0 := by simp [alignmentForce_def]

@[simp, grind =] theorem alignmentForce_zero_coeff (v v' : EuclideanSpace ℝ (Fin d)) :
    alignmentForce 0 v v' = 0 := by simp [alignmentForce_def]

/-- Antisymmetry of `alignmentForce` under swapping velocities. -/
theorem alignmentForce_swap (cAli : ℝ) (v v' : EuclideanSpace ℝ (Fin d)) :
    alignmentForce cAli v' v = -alignmentForce cAli v v' := by
  rw [alignmentForce_def, alignmentForce_def, ← neg_sub v' v, smul_neg]

/-- Pairwise spatial attraction force `A^{att}(x, x') = C_{att} (x' - x)`. -/
noncomputable def attractionForce (cAtt : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := cAtt • (x' - x)

/-- Unfolding lemma for `attractionForce`. -/
theorem attractionForce_def (cAtt : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    attractionForce cAtt x x' = cAtt • (x' - x) := by rfl

@[simp, grind =] theorem attractionForce_self (cAtt : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    attractionForce cAtt x x = 0 := by simp [attractionForce_def]

@[simp, grind =] theorem attractionForce_zero_coeff (x x' : EuclideanSpace ℝ (Fin d)) :
    attractionForce 0 x x' = 0 := by simp [attractionForce_def]

/-- Antisymmetry of `attractionForce` under swapping positions. -/
theorem attractionForce_swap (cAtt : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    attractionForce cAtt x' x = -attractionForce cAtt x x' := by
  rw [attractionForce_def, attractionForce_def, ← neg_sub x' x, smul_neg]

/-- Leader self-propulsion / Rayleigh friction force `S(v) = C_v (s - ‖v‖^2) v`. -/
noncomputable def selfPropulsion (cV s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (cV * (s - ‖v‖ ^ 2)) • v

/-- Unfolding lemma for `selfPropulsion`. -/
theorem selfPropulsion_def (cV s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    selfPropulsion cV s v = (cV * (s - ‖v‖ ^ 2)) • v := by rfl

@[simp, grind =] theorem selfPropulsion_zero (cV s : ℝ) :
    selfPropulsion cV s (0 : EuclideanSpace ℝ (Fin d)) = 0 := by simp [selfPropulsion_def]

@[simp, grind =] theorem selfPropulsion_zero_coeff (s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    selfPropulsion 0 s v = 0 := by simp [selfPropulsion_def]

/-- Vanishing of `selfPropulsion` on the characteristic speed sphere `‖v‖^2 = s`. -/
theorem selfPropulsion_eq_zero_of_norm_sq_eq (cV s : ℝ) {v : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ ^ 2 = s) : selfPropulsion cV s v = 0 := by
  rw [selfPropulsion_def, hv, sub_self, mul_zero, zero_smul]

/-- Inner product of `selfPropulsion cV s v` with `v`. -/
theorem inner_selfPropulsion_self (cV s : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪selfPropulsion cV s v, v⟫ = cV * (s - ‖v‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [selfPropulsion_def, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Leader attraction force toward fixed target sources (food / nest). -/
noncomputable def sourceForce (cSrc rBar eps : ℝ)
    (sources : Fin nSrc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  cSrc • ∑ k, (perceptionSigmoid ‖sources k - x‖ rBar eps / ‖sources k - x‖) • (sources k - x)

/-- Unfolding lemma for `sourceForce`. -/
theorem sourceForce_def (cSrc rBar eps : ℝ)
    (sources : Fin nSrc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    sourceForce cSrc rBar eps sources x = cSrc • ∑ k,
      (perceptionSigmoid ‖sources k - x‖ rBar eps / ‖sources k - x‖) • (sources k - x) := by rfl

@[simp, grind =] theorem sourceForce_zero_coeff (rBar eps : ℝ)
    (sources : Fin nSrc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    sourceForce 0 rBar eps sources x = 0 := by simp [sourceForce_def]

@[simp, grind =] theorem sourceForce_zero_sources (cSrc rBar eps : ℝ)
    (sources : Fin 0 → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    sourceForce cSrc rBar eps sources x = 0 := by simp [sourceForce_def]

/-- Norm bound `‖sourceForce ...‖ ≤ cSrc * nSrc` for nonnegative strength `0 ≤ cSrc`. -/
theorem norm_sourceForce_le {cSrc : ℝ} (hc : 0 ≤ cSrc) (rBar eps : ℝ)
    (sources : Fin nSrc → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖sourceForce cSrc rBar eps sources x‖ ≤ cSrc * nSrc := by
  rw [sourceForce_def, norm_smul, Real.norm_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hc
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin nSrc)),
      ‖(perceptionSigmoid ‖sources k - x‖ rBar eps / ‖sources k - x‖) •
        (sources k - x)‖ ≤ (1 : ℝ) := fun k _ ↦ by
    by_cases h0 : ‖sources k - x‖ = 0
    · simp [norm_eq_zero.mp h0]
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (perceptionSigmoid_pos _ _ _),
        abs_norm, div_mul_cancel₀ _ h0]
      exact (perceptionSigmoid_lt_one _ _ _).le
  simpa using (Finset.sum_le_sum hterm).trans_eq (by simp)

/-- Leader return force toward the flock centre of mass `xCenter`. -/
noncomputable def centreForce (cCtr rUnder eps : ℝ)
    (xCenter x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (cCtr * (1 - perceptionSigmoid ‖xCenter - x‖ rUnder eps) / ‖xCenter - x‖) • (xCenter - x)

/-- Unfolding lemma for `centreForce`. -/
theorem centreForce_def (cCtr rUnder eps : ℝ) (xCenter x : EuclideanSpace ℝ (Fin d)) :
    centreForce cCtr rUnder eps xCenter x = (cCtr *
      (1 - perceptionSigmoid ‖xCenter - x‖ rUnder eps) / ‖xCenter - x‖) • (xCenter - x) := by rfl

@[simp, grind =] theorem centreForce_self (cCtr rUnder eps : ℝ)
    (xCenter : EuclideanSpace ℝ (Fin d)) : centreForce cCtr rUnder eps xCenter xCenter = 0 := by
  simp [centreForce_def]

@[simp, grind =] theorem centreForce_zero_coeff (rUnder eps : ℝ)
    (xCenter x : EuclideanSpace ℝ (Fin d)) : centreForce 0 rUnder eps xCenter x = 0 := by
  simp [centreForce_def]

/-- Norm bound `‖centreForce ...‖ ≤ cCtr` for nonnegative strength `0 ≤ cCtr`. -/
theorem norm_centreForce_le {cCtr : ℝ} (hc : 0 ≤ cCtr) (rUnder eps : ℝ)
    (xCenter x : EuclideanSpace ℝ (Fin d)) :
    ‖centreForce cCtr rUnder eps xCenter x‖ ≤ cCtr := by
  by_cases h0 : ‖xCenter - x‖ = 0
  · rw [centreForce_def, norm_eq_zero.mp h0, smul_zero, norm_zero]; exact hc
  · have hcomp_nonneg := sub_nonneg.mpr (perceptionSigmoid_lt_one ‖xCenter - x‖ rUnder eps).le
    have hcomp_le : 1 - perceptionSigmoid ‖xCenter - x‖ rUnder eps ≤ 1 := by
      linarith [perceptionSigmoid_pos ‖xCenter - x‖ rUnder eps]
    rw [centreForce_def, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (mul_nonneg hc hcomp_nonneg), abs_norm, div_mul_cancel₀ _ h0]
    exact mul_le_of_le_one_right hc hcomp_le

/-- Nonnegativity of `⟪centreForce ..., xCenter - x⟫` for `0 ≤ cCtr`. -/
theorem inner_centreForce_nonneg {cCtr : ℝ} (hc : 0 ≤ cCtr) (rUnder eps : ℝ)
    (xCenter x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪centreForce cCtr rUnder eps xCenter x, xCenter - x⟫ := by
  rw [centreForce_def, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcomp := sub_nonneg.mpr (perceptionSigmoid_lt_one ‖xCenter - x‖ rUnder eps).le
  positivity

end Forces

section BinaryKernel

/-- Parameter bundle for the microscopic and binary swarming model in dimension `d` with
`nSrc` fixed target sources. -/
@[ext]
structure SwarmParams (d nSrc : ℕ) where
  /-- Repulsion strength `C_{rep}`. -/
  cRep : ℝ
  /-- Velocity alignment strength `C_{ali}`. -/
  cAli : ℝ
  /-- Spatial attraction strength `C_{att}`. -/
  cAtt : ℝ
  /-- Leader self-propulsion relaxation strength `C_v`. -/
  cV : ℝ
  /-- Characteristic squared speed `s`. -/
  s : ℝ
  /-- Source attraction strength `C_{src}`. -/
  cSrc : ℝ
  /-- Centre-of-mass attraction strength `C_{ctr}`. -/
  cCtr : ℝ
  /-- Source perception radius threshold `r̄`. -/
  rBar : ℝ
  /-- Centre-of-mass activation threshold `r̲`. -/
  rUnder : ℝ
  /-- Sigmoid regularization parameter `ε`. -/
  eps : ℝ
  /-- Fixed target source locations `x_k^{src}`. -/
  sources : Fin nSrc → EuclideanSpace ℝ (Fin d)
  /-- Reference flock centre of mass `x_c`. -/
  xCenter : EuclideanSpace ℝ (Fin d)

/-- Concrete 2D parameter instantiation combining Table 1 constants, the Section 5.1.2 two-source
positions and strengths, and a reference centre of mass at `(500, 500)`. -/
noncomputable def params2D : SwarmParams 2 2 where
  cRep := 100; cAli := 12; cAtt := 0.7; cV := 5; s := 10; cSrc := 0.75; cCtr := 0.75
  rBar := 200; rUnder := 1; eps := 200
  sources := ![!₂[300, 500], !₂[1000, 500]]; xCenter := !₂[500, 500]

/-- Unfolding lemma for `params2D`. -/
theorem params2D_def : params2D =
    { cRep := 100, cAli := 12, cAtt := 0.7, cV := 5, s := 10, cSrc := 0.75, cCtr := 0.75,
      rBar := 200, rUnder := 1, eps := 200,
      sources := ![!₂[300, 500], !₂[1000, 500]], xCenter := !₂[500, 500] } := by rfl

/-- Concrete 3D parameter instantiation combining Table 1 constants, the Section 5.2 two-source
positions and strengths, and initial flock mean `(500, 500, 500)` as reference centre. -/
noncomputable def params3D : SwarmParams 3 2 where
  cRep := 100; cAli := 12; cAtt := 0.7; cV := 5; s := 10; cSrc := 0.75; cCtr := 4
  rBar := 350; rUnder := 20; eps := 150
  sources := ![!₂[200, 500, 500], !₂[800, 500, 500]]; xCenter := !₂[500, 500, 500]

/-- Unfolding lemma for `params3D`. -/
theorem params3D_def : params3D =
    { cRep := 100, cAli := 12, cAtt := 0.7, cV := 5, s := 10, cSrc := 0.75, cCtr := 4,
      rBar := 350, rUnder := 20, eps := 150,
      sources := ![!₂[200, 500, 500], !₂[800, 500, 500]], xCenter := !₂[500, 500, 500] } := by rfl

variable {d nSrc : ℕ}

/-- Combined binary interaction kernel `F_λ(x, x_*, v, v_*)` (eq. 3.6). -/
noncomputable def binaryKernel (P : SwarmParams d nSrc) (lam : Fin 2)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  repulsionForce P.cRep x xStar +
    (1 - labelIndicator lam) • (alignmentForce P.cAli v vStar + attractionForce P.cAtt x xStar) +
    labelIndicator lam • (sourceForce P.cSrc P.rBar P.eps P.sources x +
      centreForce P.cCtr P.rUnder P.eps P.xCenter x + selfPropulsion P.cV P.s v)

/-- Unfolding lemma for `binaryKernel`. -/
theorem binaryKernel_def (P : SwarmParams d nSrc) (lam : Fin 2)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    binaryKernel P lam x xStar v vStar = repulsionForce P.cRep x xStar +
      (1 - labelIndicator lam) • (alignmentForce P.cAli v vStar + attractionForce P.cAtt x xStar) +
      labelIndicator lam • (sourceForce P.cSrc P.rBar P.eps P.sources x +
        centreForce P.cCtr P.rUnder P.eps P.xCenter x + selfPropulsion P.cV P.s v) := by rfl

@[simp, grind =] theorem binaryKernel_zero (P : SwarmParams d nSrc)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) : binaryKernel P 0 x xStar v vStar =
      repulsionForce P.cRep x xStar +
        (alignmentForce P.cAli v vStar + attractionForce P.cAtt x xStar) := by
  simp [binaryKernel_def]

@[simp, grind =] theorem binaryKernel_one (P : SwarmParams d nSrc)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) : binaryKernel P 1 x xStar v vStar =
      repulsionForce P.cRep x xStar + (sourceForce P.cSrc P.rBar P.eps P.sources x +
        centreForce P.cCtr P.rUnder P.eps P.xCenter x + selfPropulsion P.cV P.s v) := by
  simp [binaryKernel_def]

/-- Post-interaction velocity `v' = v + α F_λ(x, x_*, v, v_*)` for interaction step `α`. -/
noncomputable def binaryPostVel (P : SwarmParams d nSrc) (α : ℝ) (lam : Fin 2)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v + α • binaryKernel P lam x xStar v vStar

/-- Unfolding lemma for `binaryPostVel`. -/
theorem binaryPostVel_def (P : SwarmParams d nSrc) (α : ℝ) (lam : Fin 2)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    binaryPostVel P α lam x xStar v vStar = v + α • binaryKernel P lam x xStar v vStar := by rfl

@[simp, grind =] theorem binaryPostVel_zero_alpha (P : SwarmParams d nSrc) (lam : Fin 2)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    binaryPostVel P 0 lam x xStar v vStar = v := by simp [binaryPostVel_def]

/-- Follower specialization of `binaryPostVel`. -/
theorem binaryPostVel_zero (P : SwarmParams d nSrc) (α : ℝ)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    binaryPostVel P α 0 x xStar v vStar = v + α • (repulsionForce P.cRep x xStar +
      (alignmentForce P.cAli v vStar + attractionForce P.cAtt x xStar)) := by
  rw [binaryPostVel_def, binaryKernel_zero]

/-- Leader specialization of `binaryPostVel`. -/
theorem binaryPostVel_one (P : SwarmParams d nSrc) (α : ℝ)
    (x xStar v vStar : EuclideanSpace ℝ (Fin d)) :
    binaryPostVel P α 1 x xStar v vStar = v + α • (repulsionForce P.cRep x xStar +
      (sourceForce P.cSrc P.rBar P.eps P.sources x +
        centreForce P.cCtr P.rUnder P.eps P.xCenter x + selfPropulsion P.cV P.s v)) := by
  rw [binaryPostVel_def, binaryKernel_one]

/-- Pairwise velocity collision map `(v, v_*) ↦ (v', v_*)` (eq. 3.5). -/
noncomputable def binaryVelMap (P : SwarmParams d nSrc) (α : ℝ) (lam : Fin 2)
    (x xStar : EuclideanSpace ℝ (Fin d))
    (vv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (binaryPostVel P α lam x xStar vv.1 vv.2, vv.2)

/-- Unfolding lemma for `binaryVelMap`. -/
theorem binaryVelMap_def (P : SwarmParams d nSrc) (α : ℝ) (lam : Fin 2)
    (x xStar : EuclideanSpace ℝ (Fin d))
    (vv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    binaryVelMap P α lam x xStar vv = (binaryPostVel P α lam x xStar vv.1 vv.2, vv.2) := by rfl

@[simp, grind =] theorem binaryVelMap_fst (P : SwarmParams d nSrc) (α : ℝ) (lam : Fin 2)
    (x xStar : EuclideanSpace ℝ (Fin d))
    (vv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (binaryVelMap P α lam x xStar vv).1 = binaryPostVel P α lam x xStar vv.1 vv.2 := by rfl

@[simp, grind =] theorem binaryVelMap_snd (P : SwarmParams d nSrc) (α : ℝ) (lam : Fin 2)
    (x xStar : EuclideanSpace ℝ (Fin d))
    (vv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (binaryVelMap P α lam x xStar vv).2 = vv.2 := by rfl

end BinaryKernel

end Papers.arxiv_2307_12044
