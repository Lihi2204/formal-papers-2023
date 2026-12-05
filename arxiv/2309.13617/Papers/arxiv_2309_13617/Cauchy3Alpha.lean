module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3FrozenNewton
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Problem 3b: Fractionally Regularised All-at-Once Forward Operator (`2309.13617`)

Formalizes the first part of Section 3(b) (`eqn:Ftilj_alpha` and `cor:convfrozenNewton_alpha`,
`fracCauchy.tex:1180–1215`) of Kaltenbacher and Rundell (`arXiv:2309.13617v1`):
1. Constructors, continuous linear projections, norm identities, and the bounded collapse map
   `collapseState3AlphaCLM : State3Alpha L lbar s →L[ℝ] State3 L lbar s`.
2. Explicit discrepancy witnesses for the six source typos in `eqn:Ftilj_alpha` and
   `cor:convfrozenNewton_alpha` (signs in rows 1, 2, 4; missing excitation index `j` on `f, g` in
   rows 3–4 and on `γ̃` in row 6; undefined symbol `w_{+j}` for `u_{+j}` in row 5; and the ball
   center `B_ρ(ξ†)` vs `B_ρ(ξ^{α,†})` in `cor:convfrozenNewton_alpha`).
3. The repaired forward map `ftilAlphaOp`, data embedding `dataVec3Alpha` with `L²` perturbation
   bound `norm_dataVec3Alpha_sub_le`, frozen linearisation `ftilAlphaLinCLM`, and penalty operator
   `penaltyOp3Alpha`.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. `State3Alpha` Constructors, Projections, and Collapse to `State3` -/

/-- Construct an element `(u_{+1}, u_{-1}, u_{+2}, u_{-2}, ℓ, γ̃₁, γ̃₂)` of
`State3Alpha L lbar s`. -/
def mkState3Alpha {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    State3Alpha L lbar s :=
  WithLp.toLp 2
    (WithLp.toLp 2 (WithLp.toLp 2 (up₁, um₁), WithLp.toLp 2 (up₂, um₂)),
      WithLp.toLp 2 (ℓ, WithLp.toLp 2 (gam₁, gam₂)))

/-- Continuous linear projection `ξ ↦ u_{+1}` on `State3Alpha`. -/
def state3AlphaUp1 {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] HoldAllSobolev L lbar s :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ _ _).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))))

/-- Continuous linear projection `ξ ↦ u_{-1}` on `State3Alpha`. -/
def state3AlphaUm1 {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] HoldAllSobolev L lbar s :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ _ _).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))))

/-- Continuous linear projection `ξ ↦ u_{+2}` on `State3Alpha`. -/
def state3AlphaUp2 {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] HoldAllSobolev L lbar s :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ _ _).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))))

/-- Continuous linear projection `ξ ↦ u_{-2}` on `State3Alpha`. -/
def state3AlphaUm2 {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] HoldAllSobolev L lbar s :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          ((ContinuousLinearMap.fst ℝ _ _).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))))

/-- Continuous linear projection `ξ ↦ ℓ` on `State3Alpha`. -/
def state3AlphaEll {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] IntervalH1 L :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))

/-- Continuous linear projection `ξ ↦ γ̃₁` on `State3Alpha`. -/
def state3AlphaGam1 {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] IntervalL2 L :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          ((ContinuousLinearMap.snd ℝ _ _).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))))

/-- Continuous linear projection `ξ ↦ γ̃₂` on `State3Alpha`. -/
def state3AlphaGam2 {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] IntervalL2 L :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap.comp
          ((ContinuousLinearMap.snd ℝ _ _).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap))))

@[simp]
theorem state3AlphaUp1_mk {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    state3AlphaUp1 (mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂) = up₁ := by rfl

@[simp]
theorem state3AlphaUm1_mk {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    state3AlphaUm1 (mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂) = um₁ := by rfl

@[simp]
theorem state3AlphaUp2_mk {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    state3AlphaUp2 (mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂) = up₂ := by rfl

@[simp]
theorem state3AlphaUm2_mk {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    state3AlphaUm2 (mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂) = um₂ := by rfl

@[simp↓]
theorem state3AlphaEll_mk {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    state3AlphaEll (mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂) = ℓ := by rfl

@[simp]
theorem state3AlphaGam1_mk {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    state3AlphaGam1 (mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂) = gam₁ := by rfl

@[simp]
theorem state3AlphaGam2_mk {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    state3AlphaGam2 (mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂) = gam₂ := by rfl

@[simp↓]
theorem mkState3Alpha_eta {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ : State3Alpha L lbar s) :
    mkState3Alpha (state3AlphaUp1 ξ) (state3AlphaUm1 ξ) (state3AlphaUp2 ξ) (state3AlphaUm2 ξ)
      (state3AlphaEll ξ) (state3AlphaGam1 ξ) (state3AlphaGam2 ξ) = ξ := by rfl

@[simp]
theorem mkState3Alpha_zero {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    mkState3Alpha (0 : HoldAllSobolev L lbar s) 0 0 0 0 0 0 = 0 := by rfl

theorem mkState3Alpha_add {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ up₁' um₁ um₁' up₂ up₂' um₂ um₂' : HoldAllSobolev L lbar s) (ℓ ℓ' : IntervalH1 L)
    (gam₁ gam₁' gam₂ gam₂' : IntervalL2 L) :
    mkState3Alpha (up₁ + up₁') (um₁ + um₁') (up₂ + up₂') (um₂ + um₂') (ℓ + ℓ')
        (gam₁ + gam₁') (gam₂ + gam₂') =
      mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂ +
        mkState3Alpha up₁' um₁' up₂' um₂' ℓ' gam₁' gam₂' := by rfl

theorem mkState3Alpha_sub {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ up₁' um₁ um₁' up₂ up₂' um₂ um₂' : HoldAllSobolev L lbar s) (ℓ ℓ' : IntervalH1 L)
    (gam₁ gam₁' gam₂ gam₂' : IntervalL2 L) :
    mkState3Alpha (up₁ - up₁') (um₁ - um₁') (up₂ - up₂') (um₂ - um₂') (ℓ - ℓ')
        (gam₁ - gam₁') (gam₂ - gam₂') =
      mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂ -
        mkState3Alpha up₁' um₁' up₂' um₂' ℓ' gam₁' gam₂' := by rfl

theorem norm_mkState3Alpha_sq {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up₁ um₁ up₂ um₂ : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    ‖mkState3Alpha up₁ um₁ up₂ um₂ ℓ gam₁ gam₂‖ ^ 2 =
      ‖up₁‖ ^ 2 + ‖um₁‖ ^ 2 + ‖up₂‖ ^ 2 + ‖um₂‖ ^ 2 + ‖ℓ‖ ^ 2 + ‖gam₁‖ ^ 2 + ‖gam₂‖ ^ 2 := by
  simp only [mkState3Alpha, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
  ring

theorem norm_state3Alpha_sq {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ : State3Alpha L lbar s) :
    ‖ξ‖ ^ 2 = ‖state3AlphaUp1 ξ‖ ^ 2 + ‖state3AlphaUm1 ξ‖ ^ 2 + ‖state3AlphaUp2 ξ‖ ^ 2 +
      ‖state3AlphaUm2 ξ‖ ^ 2 + ‖state3AlphaEll ξ‖ ^ 2 + ‖state3AlphaGam1 ξ‖ ^ 2 +
      ‖state3AlphaGam2 ξ‖ ^ 2 := by
  conv_lhs => rw [← mkState3Alpha_eta ξ]
  exact norm_mkState3Alpha_sq _ _ _ _ _ _ _

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma mkStripState3_smul {L l_lo l_hi s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (c : ℝ)
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    mkStripState3 (c • u₁) (c • u₂) (c • ℓ) (c • gam₁) (c • gam₂) =
      c • mkStripState3 u₁ u₂ ℓ gam₁ gam₂ := by
  have heta := mkStripState3_eta (c • mkStripState3 u₁ u₂ ℓ gam₁ gam₂)
  simpa only [map_smul, stripState3U1_mk, stripState3U2_mk, stripState3Ell_mk,
    stripState3Gam1_mk, stripState3Gam2_mk] using heta

private def collapseState3AlphaFun {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    State3 L lbar s :=
  mkStripState3 (state3AlphaUp1 ξ + state3AlphaUm1 ξ)
    (state3AlphaUp2 ξ + state3AlphaUm2 ξ) (state3AlphaEll ξ)
    (state3AlphaGam1 ξ) (state3AlphaGam2 ξ)

private lemma collapseState3AlphaFun_add {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ η : State3Alpha L lbar s) :
    collapseState3AlphaFun (ξ + η) =
      collapseState3AlphaFun ξ + collapseState3AlphaFun η := by
  calc collapseState3AlphaFun (ξ + η)
      = mkStripState3
          ((state3AlphaUp1 ξ + state3AlphaUm1 ξ) + (state3AlphaUp1 η + state3AlphaUm1 η))
          ((state3AlphaUp2 ξ + state3AlphaUm2 ξ) + (state3AlphaUp2 η + state3AlphaUm2 η))
          (state3AlphaEll ξ + state3AlphaEll η)
          (state3AlphaGam1 ξ + state3AlphaGam1 η)
          (state3AlphaGam2 ξ + state3AlphaGam2 η) := by
        dsimp only [collapseState3AlphaFun]
        congr 1
        · rw [state3AlphaUp1.map_add, state3AlphaUm1.map_add]; abel
        · rw [state3AlphaUp2.map_add, state3AlphaUm2.map_add]; abel
    _ = collapseState3AlphaFun ξ + collapseState3AlphaFun η :=
        mkStripState3_add _ _ _ _ _ _ _ _ _ _

private lemma collapseState3AlphaFun_smul {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (c : ℝ) (ξ : State3Alpha L lbar s) :
    collapseState3AlphaFun (c • ξ) = c • collapseState3AlphaFun ξ := by
  calc collapseState3AlphaFun (c • ξ)
      = mkStripState3
          (c • (state3AlphaUp1 ξ + state3AlphaUm1 ξ))
          (c • (state3AlphaUp2 ξ + state3AlphaUm2 ξ))
          (c • state3AlphaEll ξ) (c • state3AlphaGam1 ξ) (c • state3AlphaGam2 ξ) := by
        dsimp only [collapseState3AlphaFun]
        congr 1
        · rw [state3AlphaUp1.map_smul, state3AlphaUm1.map_smul, smul_add]
        · rw [state3AlphaUp2.map_smul, state3AlphaUm2.map_smul, smul_add]
    _ = c • collapseState3AlphaFun ξ := mkStripState3_smul c _ _ _ _ _

private lemma collapseState3AlphaFun_norm {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    ‖collapseState3AlphaFun ξ‖ ≤ √2 * ‖ξ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  dsimp only [collapseState3AlphaFun]
  rw [norm_mkStripState3_sq, mul_pow, Real.sq_sqrt (by norm_num), norm_state3Alpha_sq]
  have h1 := norm_add_sq_le_two_mul (state3AlphaUp1 ξ) (state3AlphaUm1 ξ)
  have h2 := norm_add_sq_le_two_mul (state3AlphaUp2 ξ) (state3AlphaUm2 ξ)
  nlinarith [sq_nonneg ‖state3AlphaEll ξ‖, sq_nonneg ‖state3AlphaGam1 ξ‖,
    sq_nonneg ‖state3AlphaGam2 ξ‖]

/-- Continuous linear collapse `(u_{+1}, u_{-1}, u_{+2}, u_{-2}, ℓ, γ̃₁, γ̃₂) ↦
(u_{+1} + u_{-1}, u_{+2} + u_{-2}, ℓ, γ̃₁, γ̃₂)` from `State3Alpha` to `State3`. -/
def collapseState3AlphaCLM {L lbar s : ℝ} [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] State3 L lbar s :=
  LinearMap.mkContinuous
    { toFun := collapseState3AlphaFun
      map_add' := collapseState3AlphaFun_add
      map_smul' := collapseState3AlphaFun_smul }
    √2 collapseState3AlphaFun_norm

theorem collapseState3AlphaCLM_apply {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    collapseState3AlphaCLM ξ =
      mkStripState3 (state3AlphaUp1 ξ + state3AlphaUm1 ξ)
        (state3AlphaUp2 ξ + state3AlphaUm2 ξ) (state3AlphaEll ξ)
        (state3AlphaGam1 ξ) (state3AlphaGam2 ξ) := by rfl

@[simp]
theorem stripState3U1_collapseState3AlphaCLM {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    stripState3U1 (collapseState3AlphaCLM ξ) = state3AlphaUp1 ξ + state3AlphaUm1 ξ := by
  rw [collapseState3AlphaCLM_apply, stripState3U1_mk]

@[simp]
theorem stripState3U2_collapseState3AlphaCLM {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    stripState3U2 (collapseState3AlphaCLM ξ) = state3AlphaUp2 ξ + state3AlphaUm2 ξ := by
  rw [collapseState3AlphaCLM_apply, stripState3U2_mk]

theorem stripState3Ell_collapseState3AlphaCLM {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    stripState3Ell (collapseState3AlphaCLM ξ) = state3AlphaEll ξ := by
  rw [collapseState3AlphaCLM_apply, stripState3Ell_mk]

@[simp]
theorem stripState3Gam1_collapseState3AlphaCLM {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    stripState3Gam1 (collapseState3AlphaCLM ξ) = state3AlphaGam1 ξ := by
  rw [collapseState3AlphaCLM_apply, stripState3Gam1_mk]

@[simp]
theorem stripState3Gam2_collapseState3AlphaCLM {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    stripState3Gam2 (collapseState3AlphaCLM ξ) = state3AlphaGam2 ξ := by
  rw [collapseState3AlphaCLM_apply, stripState3Gam2_mk]

/-- Operator norm bound `‖collapseState3AlphaCLM ξ‖ ≤ √2 * ‖ξ‖`. -/
theorem norm_collapseState3AlphaCLM_le {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    ‖collapseState3AlphaCLM ξ‖ ≤ √2 * ‖ξ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [collapseState3AlphaCLM_apply, norm_mkStripState3_sq, mul_pow,
    Real.sq_sqrt (by norm_num), norm_state3Alpha_sq]
  have h1 := norm_add_sq_le_two_mul (state3AlphaUp1 ξ) (state3AlphaUm1 ξ)
  have h2 := norm_add_sq_le_two_mul (state3AlphaUp2 ξ) (state3AlphaUm2 ξ)
  nlinarith [sq_nonneg ‖state3AlphaEll ξ‖, sq_nonneg ‖state3AlphaGam1 ξ‖,
    sq_nonneg ‖state3AlphaGam2 ξ‖]

/-! ### 2. Discrepancy Witnesses for `eqn:Ftilj_alpha` and `cor:convfrozenNewton_alpha` -/

/-- Discrepancy witness for row 1 of `eqn:Ftilj_alpha` (`fracCauchy.tex:1184`): on the `k`-th
Dirichlet mode profile `w_α(t) = E_{α,1}(-√λ_k t^α)` (`t = lbar - y > 0`), the repaired operator
`∂_y^α ū + √(-Δ_x) ū` vanishes whereas the literal printed sign `∂_y^α ū - √(-Δ_x) ū` equals
`-2 √λ_k w_α(t) < 0`. -/
theorem ftilAlpha_row1_sign_discrepancy {L α t : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) (k : ℕ) :
    let w : ℝ → ℝ := fun τ ↦ Real.mittagLefflerOne α (-√(dirEigVal L k) * τ ^ α)
    MeasureTheory.caputoDeriv α 0 w t + √(dirEigVal L k) * w t = 0 ∧
      MeasureTheory.caputoDeriv α 0 w t - √(dirEigVal L k) * w t =
        -2 * √(dirEigVal L k) * w t ∧
      MeasureTheory.caputoDeriv α 0 w t - √(dirEigVal L k) * w t < 0 := by
  intro w
  have hrep : MeasureTheory.caputoDeriv α 0 w t + √(dirEigVal L k) * w t = 0 := by
    let μ : ℝ := √(dirEigVal L k)
    have hcap : MeasureTheory.caputoDeriv α 0 w t = -μ * w t := by
      have hcongr : MeasureTheory.caputoDeriv α 0 w t =
          (-μ) * Real.causalConv (Real.abelKernel (1 - α))
            (Real.mittagLefflerKernel α α μ) t := by
        rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_def,
          Real.causalConv_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hdw : deriv w s = (-μ) * s ^ (α - 1) * Real.mittagLeffler α α (-μ * s ^ α) :=
          (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-μ) hs.1).deriv
        rw [smul_eq_mul, hdw, Real.abelKernel_of_pos (sub_pos.mpr hs.2),
          Real.mittagLefflerKernel_of_pos hs.1]
        ring
      rw [hcongr, Real.causalConv_comm,
        Real.causalConv_mittagLefflerKernel_abelKernel hα0 hα0 (sub_pos.mpr hα1) μ t,
        add_sub_cancel, Real.mittagLefflerKernel_of_pos ht, sub_self, Real.rpow_zero, one_mul,
        ← Real.mittagLefflerOne_def]
    rw [hcap]; ring
  have hlit : MeasureTheory.caputoDeriv α 0 w t - √(dirEigVal L k) * w t =
      -2 * √(dirEigVal L k) * w t := by linarith
  have hpos : 0 < √(dirEigVal L k) * w t :=
    mul_pos (Real.sqrt_pos.mpr (dirEigVal_pos hL k))
      (mlOne_neg_pos hα0 hα1 (Real.sqrt_nonneg _) ht.le)
  exact ⟨hrep, hlit, by linarith⟩

/-- Discrepancy witness for row 2 of `eqn:Ftilj_alpha` (`fracCauchy.tex:1185`): on the decaying
mode profile `v(y) = exp(-√λ_k y)`, the repaired operator `∂_y v + √(-Δ_x) v` vanishes whereas the
literal printed sign `∂_y v - √(-Δ_x) v` equals `-2 √λ_k v(y) < 0`. -/
theorem ftilAlpha_row2_sign_discrepancy {L : ℝ} (hL : 0 < L) (k : ℕ) (y : ℝ) :
    let v : ℝ → ℝ := fun τ ↦ Real.exp (-√(dirEigVal L k) * τ)
    deriv v y + √(dirEigVal L k) * v y = 0 ∧
      deriv v y - √(dirEigVal L k) * v y = -2 * √(dirEigVal L k) * v y ∧
      deriv v y - √(dirEigVal L k) * v y < 0 := by
  intro v
  have hd : HasDerivAt v (-√(dirEigVal L k) * v y) y := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -√(dirEigVal L k) * τ) (-√(dirEigVal L k)) y :=
      ((hasDerivAt_id y).const_mul (-√(dirEigVal L k))).congr_deriv (mul_one _)
    exact h1.exp.congr_deriv (by dsimp only [v]; ring)
  have hrep : deriv v y + √(dirEigVal L k) * v y = 0 := by rw [hd.deriv]; ring
  have hlit : deriv v y - √(dirEigVal L k) * v y = -2 * √(dirEigVal L k) * v y := by
    rw [hd.deriv]; ring
  have hpos : 0 < √(dirEigVal L k) * v y :=
    mul_pos (Real.sqrt_pos.mpr (dirEigVal_pos hL k)) (Real.exp_pos _)
  exact ⟨hrep, hlit, by linarith⟩

/-- Nonvanishing of `invSqrtNegLapXIntervalCLM hL` on any function with a nonzero Dirichlet sine
mode (in particular on every basis vector `dirSineL_L2 hL k`). -/
theorem invSqrtNegLapXIntervalCLM_ne_zero_of_inner_ne_zero {L : ℝ} (hL : 0 < L)
    {g : IntervalL2 L} {k : ℕ} (hk : inner ℝ (dirSineL_L2 hL k) g ≠ 0) :
    invSqrtNegLapXIntervalCLM hL g ≠ 0 := by
  intro hzero
  have h := inner_dirSineL_invSqrtNegLapXIntervalCLM hL k g
  rw [hzero, inner_zero_right] at h
  have hpos : 0 < 1 / √(dirEigVal L k) :=
    one_div_pos.mpr (Real.sqrt_pos.mpr (dirEigVal_pos hL k))
  exact hk ((mul_eq_zero.mp h.symm).resolve_left hpos.ne')

/-- Discrepancy witness for row 4 of `eqn:Ftilj_alpha` (`fracCauchy.tex:1187`): replacing
`-(1/2)(-Δ_x)^{-1/2} g` by `+(1/2)(-Δ_x)^{-1/2} g` introduces the residual `(-Δ_x)^{-1/2} g`,
which is nonzero on every Dirichlet sine mode `g = dirSineL_L2 hL k`. -/
theorem ftilAlpha_row4_sign_discrepancy {L : ℝ} (hL : 0 < L) (f g : IntervalL2 L) :
    ((1 / 2 : ℝ) • (f + invSqrtNegLapXIntervalCLM hL g) -
        (1 / 2 : ℝ) • (f - invSqrtNegLapXIntervalCLM hL g) =
      invSqrtNegLapXIntervalCLM hL g) ∧
    (∀ k : ℕ, (1 / 2 : ℝ) • (f + invSqrtNegLapXIntervalCLM hL (dirSineL_L2 hL k)) -
        (1 / 2 : ℝ) • (f - invSqrtNegLapXIntervalCLM hL (dirSineL_L2 hL k)) ≠ 0) := by
  have halg : ∀ h : IntervalL2 L,
      (1 / 2 : ℝ) • (f + invSqrtNegLapXIntervalCLM hL h) -
        (1 / 2 : ℝ) • (f - invSqrtNegLapXIntervalCLM hL h) =
        invSqrtNegLapXIntervalCLM hL h := fun h ↦ by
    rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ, smul_smul]; norm_num
  refine ⟨halg g, fun k ↦ ?_⟩
  rw [halg (dirSineL_L2 hL k)]
  refine invSqrtNegLapXIntervalCLM_ne_zero_of_inner_ne_zero hL (k := k) ?_
  rw [real_inner_self_eq_norm_sq, (dirSineL_intervalL2 hL).1 k, one_pow]
  exact one_ne_zero

/-- Discrepancy witness for row 6 of `eqn:Ftilj_alpha` (`fracCauchy.tex:1189`): dropping the
excitation index `j` on `γ̃_j` introduces the nonvanishing graph-impedance discrepancy
`(γ̃₁ - γ̃₂) u(·, ℓ(·))` whenever `γ̃₁ ≠ γ̃₂` and `u` does not vanish along `Γ₀(ℓ)`. -/
theorem ftilAlpha_row6_gam_index_discrepancy {L lbar s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam₁ gam₂ : IntervalL2 L) :
    ((impedanceGraphL2 hL hs u ℓ gam₁ - impedanceGraphL2 hL hs u ℓ gam₂ : IntervalL2 L) :
        ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      (fun x ↦ (gam₁ x - gam₂ x) * FractionalSobolev.c2Ext (stripRect L 0 lbar) u
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x)))) ∧
    (gam₁ ≠ gam₂ →
      (∀ x ∈ Ioo 0 L, FractionalSobolev.c2Ext (stripRect L 0 lbar) u
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) ≠ 0) →
      impedanceGraphL2 hL hs u ℓ gam₁ ≠ impedanceGraphL2 hL hs u ℓ gam₂) := by
  have hae : ((impedanceGraphL2 hL hs u ℓ gam₁ - impedanceGraphL2 hL hs u ℓ gam₂ : IntervalL2 L) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ (gam₁ x - gam₂ x) * FractionalSobolev.c2Ext (stripRect L 0 lbar) u
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) := by
    filter_upwards [Lp.coeFn_sub (impedanceGraphL2 hL hs u ℓ gam₁)
        (impedanceGraphL2 hL hs u ℓ gam₂),
      impedanceGraphL2_ae_eq hL hs u ℓ gam₁, impedanceGraphL2_ae_eq hL hs u ℓ gam₂] with x hs0 h1 h2
    rw [hs0, Pi.sub_apply, h1, h2]; ring
  refine ⟨hae, fun hne hu_ne heq ↦ hne ?_⟩
  refine Lp.ext ?_
  have hz : ((impedanceGraphL2 hL hs u ℓ gam₁ - impedanceGraphL2 hL hs u ℓ gam₂ : IntervalL2 L) :
      ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 L)] 0 := by
    rw [heq, sub_self]; exact Lp.coeFn_zero ℝ 2 _
  filter_upwards [hae, hz, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  have hprod : (gam₁ x - gam₂ x) * FractionalSobolev.c2Ext (stripRect L 0 lbar) u
      (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) = 0 :=
    h1.symm.trans h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (hu_ne x hx))

/-- Modal separation between the fractional `α`-solution profile `E_{α,1}(-μ t^α)` (`0 < α < 1`)
and the classical `α = 1` profile `exp(-μ t)`: they cannot coincide on `(0, lbar)`. -/
theorem exists_mlOne_ne_exp {α μ lbar : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ)
    (hl : 0 < lbar) :
    ∃ t ∈ Ioo 0 lbar, Real.mittagLefflerOne α (-μ * t ^ α) ≠ Real.exp (-μ * t) := by
  by_contra h
  push Not at h
  have hderiv_eq : ∀ t ∈ Ioo 0 lbar,
      Real.mittagLeffler α α (-μ * t ^ α) = t ^ (1 - α) * Real.exp (-μ * t) := fun t ht ↦ by
    have hcongr : (fun τ ↦ Real.mittagLefflerOne α (-μ * τ ^ α)) =ᶠ[𝓝 t]
        (fun τ ↦ Real.exp (-μ * τ)) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo 0 lbar, isOpen_Ioo.mem_nhds ht, h⟩
    have hd1 : HasDerivAt (fun τ ↦ Real.mittagLefflerOne α (-μ * τ ^ α))
        (-μ * (t ^ (α - 1) * Real.mittagLeffler α α (-μ * t ^ α))) t :=
      (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-μ) ht.1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun τ ↦ Real.exp (-μ * τ)) (-μ * Real.exp (-μ * t)) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -μ * τ) (-μ) t :=
        ((hasDerivAt_id t).const_mul (-μ)).congr_deriv (mul_one _)
      exact hlin.exp.congr_deriv (by ring)
    have heq := (hd1.congr_of_eventuallyEq hcongr.symm).unique hd2
    have hmul : t ^ (α - 1) * Real.mittagLeffler α α (-μ * t ^ α) = Real.exp (-μ * t) :=
      mul_left_cancel₀ (neg_ne_zero.mpr hμ.ne') heq
    have hpow : t ^ (1 - α) * t ^ (α - 1) = 1 := by
      rw [← Real.rpow_add ht.1, show (1 - α) + (α - 1) = 0 by ring, Real.rpow_zero]
    calc Real.mittagLeffler α α (-μ * t ^ α)
        = (t ^ (1 - α) * t ^ (α - 1)) * Real.mittagLeffler α α (-μ * t ^ α) := by
          rw [hpow, one_mul]
      _ = t ^ (1 - α) * (t ^ (α - 1) * Real.mittagLeffler α α (-μ * t ^ α)) := by ring
      _ = t ^ (1 - α) * Real.exp (-μ * t) := by rw [hmul]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hne : (nhdsWithin (0 : ℝ) (Ioo 0 lbar)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hl.ne]; exact left_mem_Icc.mpr hl.le)
  have ht_lhs : Tendsto (fun t : ℝ ↦ Real.mittagLeffler α α (-μ * t ^ α))
      (nhdsWithin 0 (Ioo 0 lbar)) (𝓝 ((Real.Gamma α)⁻¹)) := by
    have h0 : ContinuousWithinAt (fun t : ℝ ↦ Real.mittagLeffler α α (-μ * t ^ α)) (Ici 0) 0 :=
      (Real.contDiff_mittagLeffler hα0 α).continuous.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.mul
          (ContinuousWithinAt.rpow_const continuousWithinAt_id (Or.inr hα0.le)))
    have hval : Real.mittagLeffler α α (-μ * (0 : ℝ) ^ α) = (Real.Gamma α)⁻¹ := by
      rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLeffler_zero]
    have ht0 := h0.tendsto.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioo 0 lbar) (t := Ici 0) fun _ hx ↦ hx.1.le)
    rwa [hval] at ht0
  have ht_rhs : Tendsto (fun t : ℝ ↦ t ^ (1 - α) * Real.exp (-μ * t))
      (nhdsWithin 0 (Ioo 0 lbar)) (𝓝 0) := by
    have h0 : ContinuousWithinAt (fun t : ℝ ↦ t ^ (1 - α) * Real.exp (-μ * t)) (Ici 0) 0 :=
      (ContinuousWithinAt.rpow_const continuousWithinAt_id (Or.inr h1α.le)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
    have hval : (0 : ℝ) ^ (1 - α) * Real.exp (-μ * 0) = 0 := by
      rw [Real.zero_rpow h1α.ne', zero_mul]
    have ht0 := h0.tendsto.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioo 0 lbar) (t := Ici 0) fun _ hx ↦ hx.1.le)
    rwa [hval] at ht0
  have hcongr_nhds : (fun t : ℝ ↦ Real.mittagLeffler α α (-μ * t ^ α)) =ᶠ[
      nhdsWithin 0 (Ioo 0 lbar)] (fun t : ℝ ↦ t ^ (1 - α) * Real.exp (-μ * t)) :=
    eventually_nhdsWithin_of_forall hderiv_eq
  have hgamma0 : (Real.Gamma α)⁻¹ = 0 := tendsto_nhds_unique (ht_lhs.congr' hcongr_nhds) ht_rhs
  exact inv_ne_zero (Real.Gamma_pos_of_pos hα0).ne' hgamma0

/-- Discrepancy witness for `cor:convfrozenNewton_alpha` (`fracCauchy.tex:1210`): whenever two
limit candidates `ξ_alpha ≠ ξ_dag` in `State3Alpha` are distinct, the balls `B_ρ(ξ_alpha)` and
`B_ρ(ξ_dag)` of radius `ρ = ‖ξ_alpha - ξ_dag‖ / 2 > 0` are disjoint, so iterates converging to
`ξ_alpha` cannot remain in `B_ρ(ξ_dag)`. -/
theorem cor_convfrozenNewton_alpha_ball_center_discrepancy {L lbar s : ℝ}
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {ξ_alpha ξ_dag : State3Alpha L lbar s} (hne : ξ_alpha ≠ ξ_dag) :
    let ρ := ‖ξ_alpha - ξ_dag‖ / 2
    0 < ρ ∧ ξ_alpha ∈ Metric.ball ξ_alpha ρ ∧
      Disjoint (Metric.ball ξ_alpha ρ) (Metric.ball ξ_dag ρ) ∧
      ∀ {u : ℕ → State3Alpha L lbar s}, Tendsto u atTop (𝓝 ξ_alpha) →
        ¬ ∀ n, u n ∈ Metric.ball ξ_dag ρ := by
  intro ρ
  have hρ : 0 < ρ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hdisj : Disjoint (Metric.ball ξ_alpha ρ) (Metric.ball ξ_dag ρ) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [Metric.mem_ball] at hx1 hx2
    have htri := dist_triangle ξ_alpha x ξ_dag
    rw [dist_comm x ξ_alpha] at hx1
    rw [dist_eq_norm] at htri
    dsimp only [ρ] at hx1 hx2
    linarith
  refine ⟨hρ, Metric.mem_ball_self hρ, hdisj, fun hu hall ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) ρ hρ
  exact Set.disjoint_left.mp hdisj (Metric.mem_ball.mpr (hN N le_rfl)) (hall N)

/-! ### 3. Repaired `eqn:Ftilj_alpha` Forward Map, Data Shift, Penalty, and Linearisation -/

/-- Construct a single-excitation observation vector in `ObsSingle3Alpha L l_lo l_hi`. -/
def mkObsSingle3Alpha {L l_lo l_hi : ℝ}
    (pdeP pdeM : StripL2 L l_lo l_hi) (bP bM : IntervalL2 L)
    (latP latM : LateralL2 l_lo l_hi) (top : IntervalL2 L) : ObsSingle3Alpha L l_lo l_hi :=
  WithLp.toLp 2 (WithLp.toLp 2 (pdeP, pdeM),
    WithLp.toLp 2 (WithLp.toLp 2 (bP, bM), WithLp.toLp 2 (WithLp.toLp 2 (latP, latM), top)))

theorem mkObsSingle3Alpha_def {L l_lo l_hi : ℝ}
    (pdeP pdeM : StripL2 L l_lo l_hi) (bP bM : IntervalL2 L)
    (latP latM : LateralL2 l_lo l_hi) (top : IntervalL2 L) :
    mkObsSingle3Alpha pdeP pdeM bP bM latP latM top =
      WithLp.toLp 2 (WithLp.toLp 2 (pdeP, pdeM),
        WithLp.toLp 2 (WithLp.toLp 2 (bP, bM),
          WithLp.toLp 2 (WithLp.toLp 2 (latP, latM), top))) := by rfl

/-- Repaired single-excitation data embedding for `eqn:Ftilj_alpha` (`fracCauchy.tex:1186–1188`),
placing `(1/2)(f + (-Δ_x)^{-1/2} g)` in row 3, `(1/2)(f - (-Δ_x)^{-1/2} g)` in row 4, and
lateral Dirichlet data `(h2P, h2M)` in row 5. -/
def dataVecSingle3Alpha (L lbar : ℝ) (hL : 0 < L) (f g : IntervalL2 L)
    (h2P h2M : LateralL2 0 lbar) : ObsSingle3Alpha L 0 lbar :=
  mkObsSingle3Alpha 0 0
    ((1 / 2 : ℝ) • (f + invSqrtNegLapXIntervalCLM hL g))
    ((1 / 2 : ℝ) • (f - invSqrtNegLapXIntervalCLM hL g))
    h2P h2M 0

theorem dataVecSingle3Alpha_def (L lbar : ℝ) (hL : 0 < L) (f g : IntervalL2 L)
    (h2P h2M : LateralL2 0 lbar) :
    dataVecSingle3Alpha L lbar hL f g h2P h2M =
      mkObsSingle3Alpha 0 0
        ((1 / 2 : ℝ) • (f + invSqrtNegLapXIntervalCLM hL g))
        ((1 / 2 : ℝ) • (f - invSqrtNegLapXIntervalCLM hL g))
        h2P h2M 0 := by rfl

/-- Repaired two-excitation data embedding into `Obs3Alpha L lbar` (`eqn:Ftilj_alpha`). -/
def dataVec3Alpha (L lbar : ℝ) (hL : 0 < L) (f₁ g₁ f₂ g₂ : IntervalL2 L)
    (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) : Obs3Alpha L lbar :=
  WithLp.toLp 2
    (dataVecSingle3Alpha L lbar hL f₁ g₁ h2P₁ h2M₁,
      dataVecSingle3Alpha L lbar hL f₂ g₂ h2P₂ h2M₂)

theorem dataVec3Alpha_def (L lbar : ℝ) (hL : 0 < L) (f₁ g₁ f₂ g₂ : IntervalL2 L)
    (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) :
    dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ =
      WithLp.toLp 2
        (dataVecSingle3Alpha L lbar hL f₁ g₁ h2P₁ h2M₁,
          dataVecSingle3Alpha L lbar hL f₂ g₂ h2P₂ h2M₂) := by rfl

/-- Discrepancy witness for missing excitation indices on `(f, g)` in rows 3–4 of
`eqn:Ftilj_alpha` (`fracCauchy.tex:1186–1187`): replacing `(f₂, g₂)` by `(f₁, g₁)` gives a
strictly nonzero data perturbation whenever `f₁ ≠ f₂` or `(-Δ_x)^{-1/2} g₁ ≠ (-Δ_x)^{-1/2} g₂`. -/
theorem ftilAlpha_data_index_discrepancy {L lbar : ℝ} (hL : 0 < L)
    {f₁ g₁ f₂ g₂ : IntervalL2 L} (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    (hne : f₁ ≠ f₂ ∨ invSqrtNegLapXIntervalCLM hL g₁ ≠ invSqrtNegLapXIntervalCLM hL g₂) :
    dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ≠
      dataVec3Alpha L lbar hL f₁ g₁ f₁ g₁ h2P₁ h2M₁ h2P₂ h2M₂ := by
  intro heq
  have h2 := congrArg (fun z : Obs3Alpha L lbar ↦ z.snd.snd.fst) heq
  have hp : (1 / 2 : ℝ) • (f₂ + invSqrtNegLapXIntervalCLM hL g₂) =
      (1 / 2 : ℝ) • (f₁ + invSqrtNegLapXIntervalCLM hL g₁) :=
    congrArg (fun z : WithLp 2 (IntervalL2 L × IntervalL2 L) ↦ z.fst) h2
  have hm : (1 / 2 : ℝ) • (f₂ - invSqrtNegLapXIntervalCLM hL g₂) =
      (1 / 2 : ℝ) • (f₁ - invSqrtNegLapXIntervalCLM hL g₁) :=
    congrArg (fun z : WithLp 2 (IntervalL2 L × IntervalL2 L) ↦ z.snd) h2
  have hsum : f₂ = f₁ := by
    have h := congrArg₂ (· + ·) hp hm
    rw [← smul_add, ← smul_add, add_add_sub_cancel, add_add_sub_cancel, ← two_smul ℝ,
      ← two_smul ℝ, smul_smul, smul_smul] at h
    simpa only [one_div_mul_cancel (two_ne_zero (α := ℝ)), one_smul] using h
  have hdif : invSqrtNegLapXIntervalCLM hL g₂ = invSqrtNegLapXIntervalCLM hL g₁ := by
    have h := congrArg₂ (· - ·) hp hm
    rw [← smul_sub, ← smul_sub, add_sub_sub_cancel, add_sub_sub_cancel, ← two_smul ℝ,
      ← two_smul ℝ, smul_smul, smul_smul] at h
    simpa only [one_div_mul_cancel (two_ne_zero (α := ℝ)), one_smul] using h
  exact hne.elim (fun hf ↦ hf hsum.symm) (fun hg ↦ hg hdif.symm)

private lemma norm_dataVecSingle3Alpha_sub_sq {L lbar : ℝ} (hL : 0 < L)
    (f δf g δg : IntervalL2 L) (h2P h2M : LateralL2 0 lbar) :
    ‖dataVecSingle3Alpha L lbar hL δf δg h2P h2M -
        dataVecSingle3Alpha L lbar hL f g h2P h2M‖ ^ 2 =
      (1 / 2 : ℝ) * (‖δf - f‖ ^ 2 + ‖invSqrtNegLapXIntervalCLM hL (δg - g)‖ ^ 2) := by
  have hp : (1 / 2 : ℝ) • (δf + invSqrtNegLapXIntervalCLM hL δg) -
      (1 / 2 : ℝ) • (f + invSqrtNegLapXIntervalCLM hL g) =
      (1 / 2 : ℝ) • ((δf - f) + invSqrtNegLapXIntervalCLM hL (δg - g)) := by
    rw [map_sub, ← smul_sub]; congr 1; abel
  have hm : (1 / 2 : ℝ) • (δf - invSqrtNegLapXIntervalCLM hL δg) -
      (1 / 2 : ℝ) • (f - invSqrtNegLapXIntervalCLM hL g) =
      (1 / 2 : ℝ) • ((δf - f) - invSqrtNegLapXIntervalCLM hL (δg - g)) := by
    rw [map_sub, ← smul_sub]; congr 1; abel
  have hpara :=
    parallelogram_law_with_norm (𝕜 := ℝ) (δf - f) (invSqrtNegLapXIntervalCLM hL (δg - g))
  have hpara_sq : ‖(δf - f) + invSqrtNegLapXIntervalCLM hL (δg - g)‖ ^ 2 +
      ‖(δf - f) - invSqrtNegLapXIntervalCLM hL (δg - g)‖ ^ 2 =
      2 * (‖δf - f‖ ^ 2 + ‖invSqrtNegLapXIntervalCLM hL (δg - g)‖ ^ 2) := by
    linarith [sq ‖(δf - f) + invSqrtNegLapXIntervalCLM hL (δg - g)‖,
      sq ‖(δf - f) - invSqrtNegLapXIntervalCLM hL (δg - g)‖,
      sq ‖δf - f‖, sq ‖invSqrtNegLapXIntervalCLM hL (δg - g)‖]
  simp only [dataVecSingle3Alpha_def, mkObsSingle3Alpha_def, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero, hp, hm,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
  linarith

/-- Perturbation bound on `dataVec3Alpha` when lateral data `(h2P_j, h2M_j)` are held fixed. -/
theorem norm_dataVec3Alpha_sub_le {L lbar : ℝ} (hL : 0 < L)
    (f₁ δf₁ g₁ δg₁ f₂ δf₂ g₂ δg₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar) :
    ‖dataVec3Alpha L lbar hL δf₁ δg₁ δf₂ δg₂ h2P₁ h2M₁ h2P₂ h2M₂ -
        dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂‖ ≤
      max 1 ‖invSqrtNegLapXIntervalCLM hL‖ *
        √(‖δf₁ - f₁‖ ^ 2 + ‖δg₁ - g₁‖ ^ 2 + ‖δf₂ - f₂‖ ^ 2 + ‖δg₂ - g₂‖ ^ 2) := by
  let c := max 1 ‖invSqrtNegLapXIntervalCLM hL‖
  have hc1 : (1 : ℝ) ≤ c := le_max_left _ _
  have hcS : ‖invSqrtNegLapXIntervalCLM hL‖ ≤ c := le_max_right _ _
  have hc_nn : 0 ≤ c := zero_le_one.trans hc1
  have hS_sq : ∀ dg : IntervalL2 L, ‖invSqrtNegLapXIntervalCLM hL dg‖ ^ 2 ≤ c ^ 2 * ‖dg‖ ^ 2 :=
    fun dg ↦ by
      have hle : ‖invSqrtNegLapXIntervalCLM hL dg‖ ≤ c * ‖dg‖ :=
        ((invSqrtNegLapXIntervalCLM hL).le_opNorm dg).trans
          (mul_le_mul_of_nonneg_right hcS (norm_nonneg dg))
      exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle).trans_eq (mul_pow _ _ _)
  have hf_sq : ∀ df : IntervalL2 L, ‖df‖ ^ 2 ≤ c ^ 2 * ‖df‖ ^ 2 := fun df ↦ by
    have h1c : (1 : ℝ) ≤ c ^ 2 := by nlinarith
    nlinarith [sq_nonneg ‖df‖]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [dataVec3Alpha_def, dataVec3Alpha_def, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_fst, WithLp.toLp_snd,
    WithLp.toLp_snd, norm_dataVecSingle3Alpha_sub_sq, norm_dataVecSingle3Alpha_sub_sq,
    mul_pow, Real.sq_sqrt (by positivity)]
  have h1 := hf_sq (δf₁ - f₁)
  have h2 := hS_sq (δg₁ - g₁)
  have h3 := hf_sq (δf₂ - f₂)
  have h4 := hS_sq (δg₂ - g₂)
  nlinarith [sq_nonneg ‖δf₁ - f₁‖, sq_nonneg ‖δg₁ - g₁‖, sq_nonneg ‖δf₂ - f₂‖,
    sq_nonneg ‖δg₂ - g₂‖, sq_nonneg ‖invSqrtNegLapXIntervalCLM hL (δg₁ - g₁)‖,
    sq_nonneg ‖invSqrtNegLapXIntervalCLM hL (δg₂ - g₂)‖]

/-- Repaired single-excitation unshifted fractionally regularised forward map `F̃^α_{raw,j}`
(`eqn:Ftilj_alpha`, `fracCauchy.tex:1182–1190`): fixes the `-` signs in rows 1–2 to `+`, fixes
the undefined lateral typo `w_{+j}` in row 5 (`fracCauchy.tex:1188`) to `u_{+j}`, and retains the
per-excitation impedance `γ̃_j` in row 6. -/
def ftilAlphaSingleRawOp {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up um : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam : IntervalL2 L) :
    ObsSingle3Alpha L 0 lbar :=
  mkObsSingle3Alpha
    (caputoRevYCLM hL hl hs hα0 hα1 up + sqrtNegLapXRevYCLM hL hl hs up)
    (derivYCLM hL hl hs um + sqrtNegLapXCLM hL hl hs um)
    (horizTraceValCLM hL hs 0 up)
    (horizTraceValCLM hL hs 0 um)
    (lateralRobinCLM hl hs α₀ 0 α_L 0 up)
    (lateralRobinCLM hl hs α₀ 0 α_L 0 um)
    (impedanceGraphL2 hL hs (up + um) ℓ gam)

theorem ftilAlphaSingleRawOp_def {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (up um : HoldAllSobolev L lbar s) (ℓ : IntervalH1 L) (gam : IntervalL2 L) :
    ftilAlphaSingleRawOp hL hl hs hα0 hα1 α₀ α_L up um ℓ gam =
      mkObsSingle3Alpha
        (caputoRevYCLM hL hl hs hα0 hα1 up + sqrtNegLapXRevYCLM hL hl hs up)
        (derivYCLM hL hl hs um + sqrtNegLapXCLM hL hl hs um)
        (horizTraceValCLM hL hs 0 up)
        (horizTraceValCLM hL hs 0 um)
        (lateralRobinCLM hl hs α₀ 0 α_L 0 up)
        (lateralRobinCLM hl hs α₀ 0 α_L 0 um)
        (impedanceGraphL2 hL hs (up + um) ℓ gam) := by rfl

/-- Repaired two-excitation unshifted fractionally regularised forward map `F̃^α_raw`
(`eqn:Ftilj_alpha`, `fracCauchy.tex:1182–1190`). -/
def ftilAlphaRawOp {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ : State3Alpha L lbar s) : Obs3Alpha L lbar :=
  WithLp.toLp 2
    (ftilAlphaSingleRawOp hL hl hs hα0 hα1 α₀ α_L
        (state3AlphaUp1 ξ) (state3AlphaUm1 ξ) (state3AlphaEll ξ) (state3AlphaGam1 ξ),
      ftilAlphaSingleRawOp hL hl hs hα0 hα1 α₀ α_L
        (state3AlphaUp2 ξ) (state3AlphaUm2 ξ) (state3AlphaEll ξ) (state3AlphaGam2 ξ))

theorem ftilAlphaRawOp_def {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ : State3Alpha L lbar s) :
    ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L ξ =
      WithLp.toLp 2
        (ftilAlphaSingleRawOp hL hl hs hα0 hα1 α₀ α_L
            (state3AlphaUp1 ξ) (state3AlphaUm1 ξ) (state3AlphaEll ξ) (state3AlphaGam1 ξ),
          ftilAlphaSingleRawOp hL hl hs hα0 hα1 α₀ α_L
            (state3AlphaUp2 ξ) (state3AlphaUm2 ξ) (state3AlphaEll ξ) (state3AlphaGam2 ξ)) := by
  rfl

/-- Repaired data-shifted fractionally regularised all-at-once forward map `F̃^α`
(`eqn:Ftilj_alpha`, `fracCauchy.tex:1182–1190`). -/
def ftilAlphaOp {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    (ξ : State3Alpha L lbar s) : Obs3Alpha L lbar :=
  ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L ξ -
    dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂

theorem ftilAlphaOp_def {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    (ξ : State3Alpha L lbar s) :
    ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ =
      ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L ξ -
        dataVec3Alpha L lbar hL f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ := by rfl

theorem ftilAlphaOp_sub_eq_ftilAlphaRawOp_sub {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar)
    (hs : 3 < s) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h2P₁ h2M₁ h2P₂ h2M₂ : LateralL2 0 lbar)
    (ξ₁ ξ₂ : State3Alpha L lbar s) :
    ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ₁ -
        ftilAlphaOp hL hl hs hα0 hα1 α₀ α_L f₁ g₁ f₂ g₂ h2P₁ h2M₁ h2P₂ h2M₂ ξ₂ =
      ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L ξ₁ -
        ftilAlphaRawOp hL hl hs hα0 hα1 α₀ α_L ξ₂ := by
  rw [ftilAlphaOp_def, ftilAlphaOp_def]; abel

/-- Single-excitation frozen linearisation `(F̃^α_j)'(u_{0,j}, ℓ₀, γ̃_{0,j})` (`eqn:Ftilj_alpha`).
Rows 1–5 are already linear in `(u_{+j}, u_{-j})`; row 6 differentiates `impedanceGraphL2`. -/
def ftilAlphaSingleLinCLM {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) :
    WithLp 2 (WithLp 2 (HoldAllSobolev L lbar s × HoldAllSobolev L lbar s) ×
        WithLp 2 (IntervalH1 L × IntervalL2 L)) →L[ℝ] ObsSingle3Alpha L 0 lbar :=
  let UV := WithLp 2 (HoldAllSobolev L lbar s × HoldAllSobolev L lbar s)
  let LG := WithLp 2 (IntervalH1 L × IntervalL2 L)
  let prPM : WithLp 2 (UV × LG) →L[ℝ] UV :=
    (ContinuousLinearMap.fst ℝ UV LG).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ UV LG).toContinuousLinearMap
  let prP : WithLp 2 (UV × LG) →L[ℝ] HoldAllSobolev L lbar s :=
    (ContinuousLinearMap.fst ℝ (HoldAllSobolev L lbar s) (HoldAllSobolev L lbar s)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (HoldAllSobolev L lbar s)
        (HoldAllSobolev L lbar s)).toContinuousLinearMap.comp prPM)
  let prM : WithLp 2 (UV × LG) →L[ℝ] HoldAllSobolev L lbar s :=
    (ContinuousLinearMap.snd ℝ (HoldAllSobolev L lbar s) (HoldAllSobolev L lbar s)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (HoldAllSobolev L lbar s)
        (HoldAllSobolev L lbar s)).toContinuousLinearMap.comp prPM)
  let prLG : WithLp 2 (UV × LG) →L[ℝ] LG :=
    (ContinuousLinearMap.snd ℝ UV LG).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ UV LG).toContinuousLinearMap
  clmProdLp
    (clmProdLp
      ((caputoRevYCLM hL hl hs hα0 hα1 + sqrtNegLapXRevYCLM hL hl hs).comp prP)
      ((derivYCLM hL hl hs + sqrtNegLapXCLM hL hl hs).comp prM))
    (clmProdLp
      (clmProdLp ((horizTraceValCLM hL hs 0).comp prP) ((horizTraceValCLM hL hs 0).comp prM))
      (clmProdLp
        (clmProdLp ((lateralRobinCLM hl hs α₀ 0 α_L 0).comp prP)
          ((lateralRobinCLM hl hs α₀ 0 α_L 0).comp prM))
        ((impedanceGraphLinU hL hs ℓ₀ gam₀).comp (prP + prM) -
          (shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀).comp prLG)))

/-- Full two-excitation frozen linearisation `(F̃^α)'(ξ₀)` on `State3Alpha L lbar s`. -/
def ftilAlphaLinCLM {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ : State3Alpha L lbar s) :
    State3Alpha L lbar s →L[ℝ] Obs3Alpha L lbar :=
  clmProdLp
    ((ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L
        (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)).comp
      (clmProdLp (clmProdLp state3AlphaUp1 state3AlphaUm1)
        (clmProdLp state3AlphaEll state3AlphaGam1)))
    ((ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)).comp
      (clmProdLp (clmProdLp state3AlphaUp2 state3AlphaUm2)
        (clmProdLp state3AlphaEll state3AlphaGam2)))

@[simp]
theorem ftilAlphaLinCLM_fst_apply {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ dξ : State3Alpha L lbar s) :
    (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ dξ).fst =
      ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L
        (state3AlphaUp1 ξ₀ + state3AlphaUm1 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam1 ξ₀)
        (WithLp.toLp 2 (WithLp.toLp 2 (state3AlphaUp1 dξ, state3AlphaUm1 dξ),
          WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam1 dξ))) := by
  simp only [ftilAlphaLinCLM, clmProdLp_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_fst]

@[simp]
theorem ftilAlphaLinCLM_snd_apply {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ dξ : State3Alpha L lbar s) :
    (ftilAlphaLinCLM hL hl hs hα0 hα1 α₀ α_L ξ₀ dξ).snd =
      ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L
        (state3AlphaUp2 ξ₀ + state3AlphaUm2 ξ₀) (state3AlphaEll ξ₀) (state3AlphaGam2 ξ₀)
        (WithLp.toLp 2 (WithLp.toLp 2 (state3AlphaUp2 dξ, state3AlphaUm2 dξ),
          WithLp.toLp 2 (state3AlphaEll dξ, state3AlphaGam2 dξ))) := by
  simp only [ftilAlphaLinCLM, clmProdLp_apply, ContinuousLinearMap.comp_apply, WithLp.toLp_snd]

theorem ftilAlphaSingleLinCLM_pde1 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).fst.fst =
      caputoRevYCLM hL hl hs hα0 hα1 dup + sqrtNegLapXRevYCLM hL hl hs dup := by
  simp [ftilAlphaSingleLinCLM]

theorem ftilAlphaSingleLinCLM_pde2 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).fst.snd =
      derivYCLM hL hl hs dum + sqrtNegLapXCLM hL hl hs dum := by
  simp [ftilAlphaSingleLinCLM]

theorem ftilAlphaSingleLinCLM_b1 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.fst.fst =
      horizTraceValCLM hL hs 0 dup := by
  simp [ftilAlphaSingleLinCLM]

theorem ftilAlphaSingleLinCLM_b2 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.fst.snd =
      horizTraceValCLM hL hs 0 dum := by
  simp [ftilAlphaSingleLinCLM]

theorem ftilAlphaSingleLinCLM_lat1 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.snd.fst.fst =
      lateralRobinCLM hl hs α₀ 0 α_L 0 dup := by
  simp [ftilAlphaSingleLinCLM]

theorem ftilAlphaSingleLinCLM_lat2 {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.snd.fst.snd =
      lateralRobinCLM hl hs α₀ 0 α_L 0 dum := by
  simp [ftilAlphaSingleLinCLM]

theorem ftilAlphaSingleLinCLM_top {L lbar s : ℝ} (hL : 0 < L) (hl : 0 < lbar) (hs : 3 < s)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (α₀ α_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : HoldAllSobolev L lbar s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L)
    (dup dum : HoldAllSobolev L lbar s) (dl : IntervalH1 L) (dgam : IntervalL2 L) :
    (ftilAlphaSingleLinCLM hL hl hs hα0 hα1 α₀ α_L u₀ ℓ₀ gam₀
        (WithLp.toLp 2 (WithLp.toLp 2 (dup, dum), WithLp.toLp 2 (dl, dgam)))).snd.snd.snd =
      impedanceGraphLinU hL hs ℓ₀ gam₀ (dup + dum) -
        shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (dl, dgam)) := by
  rw [map_add (impedanceGraphLinU hL hs ℓ₀ gam₀) dup dum]
  simp [ftilAlphaSingleLinCLM, -impedanceGraphLinU_apply, -map_add]

/-- Bounded linear penalty operator `P₀^α(ξ) = (γ̃₁ - γ̃₂, ℓ(0))` on `State3Alpha L lbar s`. -/
def penaltyOp3Alpha {L : ℝ} (hL : 0 < L) (lbar s : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    State3Alpha L lbar s →L[ℝ] PenaltySpace3 L :=
  (penaltyOp3 hL 0 lbar s).comp collapseState3AlphaCLM

theorem penaltyOp3Alpha_def {L : ℝ} (hL : 0 < L) (lbar s : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] :
    penaltyOp3Alpha hL lbar s = (penaltyOp3 hL 0 lbar s).comp collapseState3AlphaCLM := by rfl

@[simp]
theorem fst_penaltyOp3Alpha_apply {L : ℝ} (hL : 0 < L) (lbar s : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    (penaltyOp3Alpha hL lbar s ξ).fst = state3AlphaGam1 ξ - state3AlphaGam2 ξ := by
  rw [penaltyOp3Alpha_def, ContinuousLinearMap.comp_apply, fst_penaltyOp3_apply,
    stripState3Gam1_collapseState3AlphaCLM, stripState3Gam2_collapseState3AlphaCLM]

@[simp]
theorem snd_penaltyOp3Alpha_apply {L : ℝ} (hL : 0 < L) (lbar s : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ : State3Alpha L lbar s) :
    (penaltyOp3Alpha hL lbar s ξ).snd =
      TauCeti.W1p.intervalRepresentativeL hL (state3AlphaEll ξ)
        ⟨0, left_mem_Icc.mpr hL.le⟩ := by
  rw [penaltyOp3Alpha_def, ContinuousLinearMap.comp_apply, snd_penaltyOp3_apply,
    stripState3Ell_collapseState3AlphaCLM]

end Papers.arxiv_2309_13617
