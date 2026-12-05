module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Fernanda Torres, "A
   nonautonomous $C^r-$topological equivalence involving contractions and unbounded
   nonlinearities", arXiv:2310.09936v1, https://arxiv.org/abs/2310.09936. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09936.Section2
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3: Palmer--Lin Construction, Conjugacies, and Fixed-Time Estimates

This module formalizes the constructions and sound results of Section 3 (together with the joint
continuity core of Section 4) of Álvaro Castañeda and Fernanda Torres, *A nonautonomous
$C^r-$topological equivalence involving contractions and unbounded nonlinearities*
(`arXiv:2310.09936v1`, `main.tex:225-680`, `753-865`), using only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_09936.gammaOp` and `Papers.arxiv_2310_09936.contractingWith_gammaOp`:
  contraction operator `Γ_{(τ, ξ)}` on `BC(ℝ⁺, ℝ^n)` (`main.tex:267-270`).
* `Papers.arxiv_2310_09936.zStar`, `Papers.arxiv_2310_09936.zStar_eq_integral`,
  `Papers.arxiv_2310_09936.zStar_hasDerivWithinAt`, `Papers.arxiv_2310_09936.zStar_unique`,
  and `Papers.arxiv_2310_09936.zStarIter_tendsto_zStar_uniform`: fixed point `z^*(s; (τ, ξ))`
  solving the integral equation (3.2) and IVP (3.3), and uniform convergence of the Picard
  iterates (3.5) (`main.tex:255-278`).
* `Papers.arxiv_2310_09936.remark_3_2_zStarIter_zero_ode` and
  `Papers.arxiv_2310_09936.remark_3_2_zStarIter_succ_ode`: Remark 3.2 (`main.tex:280-303`).
* `Papers.arxiv_2310_09936.mapH`, `Papers.arxiv_2310_09936.wStar_hasDerivWithinAt`,
  `Papers.arxiv_2310_09936.mapG_eq_phi_y0`, `Papers.arxiv_2310_09936.mapH_eq_y_phi0`,
  `Papers.arxiv_2310_09936.mapG_conjugacy`, `Papers.arxiv_2310_09936.mapH_conjugacy`,
  `Papers.arxiv_2310_09936.mapG_mapH`, `Papers.arxiv_2310_09936.mapH_mapG`,
  `Papers.arxiv_2310_09936.mapH_mapsSolutions`, `Papers.arxiv_2310_09936.mapG_mapsSolutions`,
  `Papers.arxiv_2310_09936.mapG_lipschitz_fixed_time`,
  `Papers.arxiv_2310_09936.mapH_lipschitz_fixed_time`,
  `Papers.arxiv_2310_09936.mapH_mapG_spatialHomeomorphismPair`, and
  `Papers.arxiv_2310_09936.mapH_mapG_continuousOn`: Palmer--Lin maps `H` and `G`, conjugacy
  identities, inverse relations, solution-mapping property (Definition 3.1 (i)), fixed-time
  Lipschitz bounds, spatial homeomorphism (Definition 3.1 (iv)), and joint continuity on
  `ℝ⁺ × ℝ^n` (Definition 4.1 (v)).
* `Papers.arxiv_2310_09936.lemma_3_4_zStarIter_bounded`: Lemma 3.4 (`\label{bounded}`,
  `main.tex:439-486`).
* `Papers.arxiv_2310_09936.lemma_3_5_zStarIter_lipschitz_fixed_time` and
  `Papers.arxiv_2310_09936.lemma_3_5_zStarIter_uniformContinuous_fixed_time`: fixed-time
  Lipschitz and uniform continuity of the Picard iterates (Lemma 3.5 `\label{zj uc}`,
  `main.tex:490-492`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal BoundedContinuousFunction

noncomputable section

namespace Papers.arxiv_2310_09936

/-! ### 1. Contraction Operator `Γ_{(τ, ξ)}` -/

/-- Auxiliary continuous kernel `g(s, z, ()) = f(s, x(s, τ, ξ) + z)` for `gammaOp`. -/
private theorem continuous_shifted_f {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} (hΦ : IsTransitionMatrix A Φ)
    (hf : Continuous (Function.uncurry f)) (τ : ℝ) (ξ : Vec n) :
    Continuous (fun p : ℝ × Vec n × Unit ↦ f p.1 (linearSol Φ p.1 τ ξ + p.2.1)) := by
  have hlin : Continuous (fun p : ℝ × Vec n × Unit ↦ linearSol Φ p.1 τ ξ) := by
    have hc : Continuous (fun p : ℝ × Vec n × Unit ↦ Φ p.1 τ ξ) :=
      (hΦ.continuous_phi.comp (continuous_fst.prodMk continuous_const)).clm_apply continuous_const
    simpa only [linearSol_apply] using hc
  exact hf.comp (continuous_fst.prodMk (hlin.add (continuous_fst.comp continuous_snd)))

/-- Contraction operator `Γ_{(τ, ξ)} : BC(ℝ⁺, ℝ^n) → BC(ℝ⁺, ℝ^n)` defined in Section 3
(`main.tex:267-270`):
`(Γ_{(τ, ξ)} φ)(t) = ∫_0^t Φ(t, s) f(s, x(s, τ, ξ) + φ(s)) ds`. -/
def gammaOp {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (τ : ℝ) (hτ : 0 ≤ τ) (ξ : Vec n) (φ : ℝ≥0 →ᵇ Vec n) : ℝ≥0 →ᵇ Vec n :=
  volterraOp hΦ hP1
    (fun s z (_ : Unit) ↦ f s (linearSol Φ s τ ξ + z))
    (continuous_shifted_f hΦ ((satisfiesP2_iff f γ).mp hP2).1 τ ξ)
    ((satisfiesP2_iff f γ).mp hP2).2.1
    (fun s hs _ z₁ z₂ ↦ by
      simpa [add_sub_add_left_eq_sub] using
        ((satisfiesP2_iff f γ).mp hP2).2.2 s hs (linearSol Φ s τ ξ + z₁)
          (linearSol Φ s τ ξ + z₂))
    (add_nonneg (mul_nonneg ((satisfiesP2_iff f γ).mp hP2).2.1
      (linearSol_bounded_on_Ici hΦ hA hP1 hτ ξ).choose_spec.1)
      ((satisfiesP3_iff f μ).mp hP3).1)
    (fun s hs _ ↦ by
      rw [add_zero]
      exact (norm_f_le_of_satisfiesP2_satisfiesP3 hP2 hP3 hs _).trans
        (add_le_add (mul_le_mul_of_nonneg_left
          ((linearSol_bounded_on_Ici hΦ hA hP1 hτ ξ).choose_spec.2 s hs)
          ((satisfiesP2_iff f γ).mp hP2).2.1) le_rfl))
    0 () φ

@[simp]
theorem gammaOp_apply {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (τ : ℝ) (hτ : 0 ≤ τ) (ξ : Vec n) (φ : ℝ≥0 →ᵇ Vec n) (t : ℝ≥0) :
    gammaOp hΦ hA hP1 hP2 hP3 τ hτ ξ φ t =
      ∫ s in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) s (f s (linearSol Φ s τ ξ + φ s.toNNReal)) := by
  simp [gammaOp, volterraOp_apply]

/-- Contraction estimate for `gammaOp` with Lipschitz constant `K * γ / α < 1`
(`main.tex:267-270`). -/
theorem contractingWith_gammaOp {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) (τ : ℝ) (hτ : 0 ≤ τ) (ξ : Vec n) :
    ContractingWith (Real.toNNReal (K * γ / α))
      (gammaOp hΦ hA hP1 hP2 hP3 τ hτ ξ) :=
  contractingWith_volterraOp hΦ hP1
    (fun s z (_ : Unit) ↦ f s (linearSol Φ s τ ξ + z))
    (continuous_shifted_f hΦ ((satisfiesP2_iff f γ).mp hP2).1 τ ξ)
    ((satisfiesP2_iff f γ).mp hP2).2.1
    (fun s hs _ z₁ z₂ ↦ by
      simpa [add_sub_add_left_eq_sub] using
        ((satisfiesP2_iff f γ).mp hP2).2.2 s hs (linearSol Φ s τ ξ + z₁)
          (linearSol Φ s τ ξ + z₂))
    (add_nonneg (mul_nonneg ((satisfiesP2_iff f γ).mp hP2).2.1
      (linearSol_bounded_on_Ici hΦ hA hP1 hτ ξ).choose_spec.1)
      ((satisfiesP3_iff f μ).mp hP3).1)
    (fun s hs _ ↦ by
      rw [add_zero]
      exact (norm_f_le_of_satisfiesP2_satisfiesP3 hP2 hP3 hs _).trans
        (add_le_add (mul_le_mul_of_nonneg_left
          ((linearSol_bounded_on_Ici hΦ hA hP1 hτ ξ).choose_spec.2 s hs)
          ((satisfiesP2_iff f γ).mp hP2).2.1) le_rfl))
    hsmall 0 ()

/-! ### 2. Fixed Point `z^*(s; (τ, ξ))` and Picard Convergence -/

/-- Bounded continuous fixed point of `gammaOp` for `τ ≥ 0`. -/
private def zStarFixedPoint {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) (τ : ℝ) (hτ : 0 ≤ τ) (ξ : Vec n) : ℝ≥0 →ᵇ Vec n :=
  (contractingWith_gammaOp hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ).fixedPoint
    (gammaOp hΦ hA hP1 hP2 hP3 τ hτ ξ)

/-- Fixed point `z^*(s; (τ, ξ))` solving the Volterra integral equation (3.2) (`\label{z^+}`,
`main.tex:255-270`). For `s, τ ≥ 0`, it agrees with the fixed point of `gammaOp` evaluated at
`s.toNNReal`; the integral representation also matches the smooth boundary extension at `s = 0`. -/
def zStar {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) (s τ : ℝ) (ξ : Vec n) : Vec n :=
  ∫ r in (0 : ℝ)..s, Φ s r (f r (linearSol Φ r τ ξ +
    zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall (τ.toNNReal : ℝ) τ.toNNReal.2 ξ r.toNNReal))

/-- For `τ ≥ 0`, `zStarFixedPoint` evaluated at `(τ.toNNReal : ℝ)` agrees with `zStarFixedPoint`
at `τ`. -/
private theorem zStarFixedPoint_toNNReal {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Vec n) :
    zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall (τ.toNNReal : ℝ) τ.toNNReal.2 ξ =
      zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ := by
  have hcontr := contractingWith_gammaOp hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ
  refine hcontr.fixedPoint_unique ?_
  refine BoundedContinuousFunction.ext fun t ↦ ?_
  have hfix := congr_arg (fun φ : ℝ≥0 →ᵇ Vec n ↦ φ t)
    (contractingWith_gammaOp hΦ hA hP1 hP2 hP3 hsmall
      (τ.toNNReal : ℝ) τ.toNNReal.2 ξ).fixedPoint_isFixedPt
  change gammaOp hΦ hA hP1 hP2 hP3 τ hτ ξ
      (zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall (τ.toNNReal : ℝ) τ.toNNReal.2 ξ) t =
    zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall (τ.toNNReal : ℝ) τ.toNNReal.2 ξ t
  rw [gammaOp_apply]
  simpa [zStarFixedPoint, gammaOp_apply, Real.coe_toNNReal τ hτ] using hfix

/-- On `s ≥ 0` and `τ ≥ 0`, `zStar` equals the Banach fixed point of `gammaOp`. -/
private theorem zStar_eq_fixedPoint {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (ξ : Vec n) :
    zStar hΦ hA hP1 hP2 hP3 hsmall s τ ξ =
      zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ s.toNNReal := by
  have hfix := congr_arg (fun φ : ℝ≥0 →ᵇ Vec n ↦ φ s.toNNReal)
    (contractingWith_gammaOp hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ).fixedPoint_isFixedPt
  rw [zStar, zStarFixedPoint_toNNReal hΦ hA hP1 hP2 hP3 hsmall hτ ξ]
  simpa [zStarFixedPoint, gammaOp_apply, Real.coe_toNNReal s hs] using hfix

/-- Integral equation (3.2) (`\label{z^+}`, `main.tex:255-257`): for `s, τ ≥ 0`,
`z^*(s; (τ, ξ)) = ∫_0^s Φ(s, r) f(r, x(r, τ, ξ) + z^*(r; (τ, ξ))) dr`. -/
theorem zStar_eq_integral {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (ξ : Vec n) :
    zStar hΦ hA hP1 hP2 hP3 hsmall s τ ξ =
      ∫ r in (0 : ℝ)..s, Φ s r (f r (linearSol Φ r τ ξ +
        zStar hΦ hA hP1 hP2 hP3 hsmall r τ ξ)) := by
  rw [zStar, zStarFixedPoint_toNNReal hΦ hA hP1 hP2 hP3 hsmall hτ ξ]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hs] at hr
  rw [zStar_eq_fixedPoint hΦ hA hP1 hP2 hP3 hsmall hr.1 hτ ξ]

/-- Initial condition `z^*(0; (τ, ξ)) = 0` (`main.tex:263`). -/
theorem zStar_at_zero {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) (τ : ℝ) (ξ : Vec n) :
    zStar hΦ hA hP1 hP2 hP3 hsmall 0 τ ξ = 0 := by
  simp [zStar]

/-- Boundedness of `s ↦ z^*(s; (τ, ξ))` on `ℝ⁺` (`main.tex:267-271`). -/
theorem zStar_bounded {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Vec n) :
    ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → ‖zStar hΦ hA hP1 hP2 hP3 hsmall s τ ξ‖ ≤ C := by
  refine ⟨‖zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ‖, fun s hs ↦ ?_⟩
  rw [zStar_eq_fixedPoint hΦ hA hP1 hP2 hP3 hsmall hs hτ ξ]
  exact BoundedContinuousFunction.norm_coe_le_norm _ _

/-- `s ↦ z^*(s; (τ, ξ))` solves the initial value problem (3.3) (`\label{pivote1}`,
`main.tex:259-265`) on `Ici 0`. -/
theorem zStar_hasDerivWithinAt {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (ξ : Vec n) :
    HasDerivWithinAt (fun u ↦ zStar hΦ hA hP1 hP2 hP3 hsmall u τ ξ)
      (A s (zStar hΦ hA hP1 hP2 hP3 hsmall s τ ξ) +
        f s (linearSol Φ s τ ξ + zStar hΦ hA hP1 hP2 hP3 hsmall s τ ξ))
      (Ici (0 : ℝ)) s := by
  set φ := zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ
  have hcont_z : ContinuousOn (fun u ↦ zStar hΦ hA hP1 hP2 hP3 hsmall u τ ξ) (Ici (0 : ℝ)) := by
    have hc : Continuous (fun u : ℝ ↦ φ u.toNNReal) :=
      φ.continuous.comp continuous_real_toNNReal
    exact hc.continuousOn.congr fun u hu ↦
      zStar_eq_fixedPoint hΦ hA hP1 hP2 hP3 hsmall hu hτ ξ
  have hcont_lin : ContinuousOn (fun u ↦ linearSol Φ u τ ξ) (Ici (0 : ℝ)) := by
    have hc : Continuous (fun u : ℝ ↦ Φ u τ ξ) :=
      (hΦ.continuous_phi.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    simpa only [linearSol_apply] using hc.continuousOn
  have hcont_h : ContinuousOn
      (fun u ↦ f u (linearSol Φ u τ ξ + zStar hΦ hA hP1 hP2 hP3 hsmall u τ ξ))
      (Ici (0 : ℝ)) :=
    ((satisfiesP2_iff f γ).mp hP2).1.comp_continuousOn
      (continuousOn_id.prodMk (hcont_lin.add hcont_z))
  have hd := hasDerivWithinAt_duhamelIntegral hΦ hcont_h hs
  refine (hd.congr (fun u hu ↦ zStar_eq_integral hΦ hA hP1 hP2 hP3 hsmall hu hτ ξ)
    (zStar_eq_integral hΦ hA hP1 hP2 hP3 hsmall hs hτ ξ)).congr_deriv ?_
  rw [← zStar_eq_integral hΦ hA hP1 hP2 hP3 hsmall hs hτ ξ]

/-- Uniqueness of the bounded continuous solution of the Volterra integral equation (3.2)
(`main.tex:255-270`). -/
theorem zStar_unique {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Vec n) (φ : ℝ≥0 →ᵇ Vec n)
    (hφ : ∀ t : ℝ≥0, φ t =
      ∫ r in (0 : ℝ)..(t : ℝ), Φ (t : ℝ) r (f r (linearSol Φ r τ ξ + φ r.toNNReal))) :
    ∀ s : ℝ, 0 ≤ s → φ s.toNNReal = zStar hΦ hA hP1 hP2 hP3 hsmall s τ ξ := by
  have heq : φ = zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ := by
    refine (contractingWith_gammaOp hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ).fixedPoint_unique ?_
    refine BoundedContinuousFunction.ext fun t ↦ ?_
    rw [gammaOp_apply]
    exact (hφ t).symm
  intro s hs
  rw [zStar_eq_fixedPoint hΦ hA hP1 hP2 hP3 hsmall hs hτ ξ, heq]

/-- Identification of the recursive Picard iterates (3.5) (`\label{induccion}`, `main.tex:273-278`)
with iterates of `gammaOp` starting from `0`. -/
theorem zStarIter_eq_iterate_gammaOp {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (j : ℕ) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (ξ : Vec n) :
    zStarIter Φ f j s τ ξ =
      ((gammaOp hΦ hA hP1 hP2 hP3 τ hτ ξ)^[j + 1] 0) s.toNNReal := by
  induction j generalizing s with
  | zero =>
    simp [zStarIter_zero, gammaOp_apply, Real.coe_toNNReal s hs]
  | succ j ih =>
    rw [Function.iterate_succ_apply', gammaOp_apply, Real.coe_toNNReal s hs, zStarIter_succ]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs] at hr
    rw [ih hr.1]

/-- Uniform convergence on `ℝ⁺` of the Picard iterates `z_j^*(s; (τ, ξ))` to `z^*(s; (τ, ξ))`
(`main.tex:271-278`). -/
theorem zStarIter_tendsto_zStar_uniform {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {τ : ℝ} (hτ : 0 ≤ τ) (ξ : Vec n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ s : ℝ, 0 ≤ s →
      ‖zStarIter Φ f j s τ ξ - zStar hΦ hA hP1 hP2 hP3 hsmall s τ ξ‖ < ε := by
  intro ε hε
  have hcontr := contractingWith_gammaOp hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ
  have htend := hcontr.tendsto_iterate_fixedPoint (0 : ℝ≥0 →ᵇ Vec n)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, fun j hj s hs ↦ ?_⟩
  rw [zStarIter_eq_iterate_gammaOp hΦ hA hP1 hP2 hP3 j hs hτ ξ,
    zStar_eq_fixedPoint hΦ hA hP1 hP2 hP3 hsmall hs hτ ξ, ← dist_eq_norm]
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist s.toNNReal)
    (hN (j + 1) (Nat.le_succ_of_le hj))

/-! ### 3. Remark 3.2: Differential Equations for the Picard Iterates -/

/-- Continuity of `r ↦ z_j^*(r; (t, ξ))` on `Ici 0` for every `j : ℕ`. -/
theorem continuousOn_zStarIter {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n}
    (hΦ : IsTransitionMatrix A Φ) (hf : Continuous (Function.uncurry f))
    (j : ℕ) (t : ℝ) (ξ : Vec n) :
    ContinuousOn (fun r ↦ zStarIter Φ f j r t ξ) (Ici (0 : ℝ)) := by
  have hlin : ContinuousOn (fun r ↦ linearSol Φ r t ξ) (Ici (0 : ℝ)) := by
    have hc : Continuous (fun r : ℝ ↦ Φ r t ξ) :=
      (hΦ.continuous_phi.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    simpa only [linearSol_apply] using hc.continuousOn
  induction j with
  | zero =>
    have hc : ContinuousOn (fun r ↦ f r (linearSol Φ r t ξ)) (Ici (0 : ℝ)) :=
      hf.comp_continuousOn (continuousOn_id.prodMk hlin)
    intro r hr
    simpa only [zStarIter_zero] using
      (hasDerivWithinAt_duhamelIntegral hΦ hc hr).continuousWithinAt
  | succ j ih =>
    have hc : ContinuousOn (fun r ↦ f r (linearSol Φ r t ξ + zStarIter Φ f j r t ξ))
        (Ici (0 : ℝ)) :=
      hf.comp_continuousOn (continuousOn_id.prodMk (hlin.add ih))
    intro r hr
    simpa only [zStarIter_succ] using
      (hasDerivWithinAt_duhamelIntegral hΦ hc hr).continuousWithinAt

/-- **Remark 3.2 (base case `j = 0`)** (`main.tex:280-287`):
`r ↦ z_0^*(r; (t, ξ))` solves `z' = A(r) z + f(r, x(r, t, ξ))` on `Ici 0` with `z(0) = 0`. -/
theorem remark_3_2_zStarIter_zero_ode {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n}
    (hΦ : IsTransitionMatrix A Φ) (hf : Continuous (Function.uncurry f))
    (t : ℝ) (ξ : Vec n) :
    zStarIter Φ f 0 0 t ξ = 0 ∧
      ∀ r : ℝ, 0 ≤ r →
        HasDerivWithinAt (fun u ↦ zStarIter Φ f 0 u t ξ)
          (A r (zStarIter Φ f 0 r t ξ) + f r (linearSol Φ r t ξ)) (Ici (0 : ℝ)) r := by
  refine ⟨zStarIter_at_zero Φ f 0 t ξ, fun r hr ↦ ?_⟩
  have hlin : ContinuousOn (fun u ↦ linearSol Φ u t ξ) (Ici (0 : ℝ)) := by
    have hc : Continuous (fun u : ℝ ↦ Φ u t ξ) :=
      (hΦ.continuous_phi.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    simpa only [linearSol_apply] using hc.continuousOn
  have hc : ContinuousOn (fun u ↦ f u (linearSol Φ u t ξ)) (Ici (0 : ℝ)) :=
    hf.comp_continuousOn (continuousOn_id.prodMk hlin)
  simpa only [zStarIter_zero] using hasDerivWithinAt_duhamelIntegral hΦ hc hr

/-- **Remark 3.2 (inductive step `j + 1`)** (`main.tex:288-303`):
`r ↦ z_{j+1}^*(r; (t, ξ))` solves `z' = A(r) z + f(r, x(r, t, ξ) + z_j^*(r; (t, ξ)))` on `Ici 0`
with `z(0) = 0`. -/
theorem remark_3_2_zStarIter_succ_ode {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n}
    (hΦ : IsTransitionMatrix A Φ) (hf : Continuous (Function.uncurry f))
    (j : ℕ) (t : ℝ) (ξ : Vec n) :
    zStarIter Φ f (j + 1) 0 t ξ = 0 ∧
      ∀ r : ℝ, 0 ≤ r →
        HasDerivWithinAt (fun u ↦ zStarIter Φ f (j + 1) u t ξ)
          (A r (zStarIter Φ f (j + 1) r t ξ) +
            f r (linearSol Φ r t ξ + zStarIter Φ f j r t ξ)) (Ici (0 : ℝ)) r := by
  refine ⟨zStarIter_at_zero Φ f (j + 1) t ξ, fun r hr ↦ ?_⟩
  have hlin : ContinuousOn (fun u ↦ linearSol Φ u t ξ) (Ici (0 : ℝ)) := by
    have hc : Continuous (fun u : ℝ ↦ Φ u t ξ) :=
      (hΦ.continuous_phi.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    simpa only [linearSol_apply] using hc.continuousOn
  have hc : ContinuousOn (fun u ↦ f u (linearSol Φ u t ξ + zStarIter Φ f j u t ξ))
      (Ici (0 : ℝ)) :=
    hf.comp_continuousOn (continuousOn_id.prodMk (hlin.add (continuousOn_zStarIter hΦ hf j t ξ)))
  simpa only [zStarIter_succ] using hasDerivWithinAt_duhamelIntegral hΦ hc hr

/-! ### 4. Palmer--Lin Maps `H` and `G`, Conjugacies, Inversion, and Continuity -/

/-- The Palmer--Lin map `H(t, ξ) := ξ + z^*(t; (t, ξ))` defined in equation (3.1)
(`\label{Homeo-H}`, `main.tex:247-253`). -/
def mapH {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) (t : ℝ) (ξ : Vec n) : Vec n :=
  ξ + zStar hΦ hA hP1 hP2 hP3 hsmall t t ξ

theorem mapH_def {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) :
    mapH hΦ hA hP1 hP2 hP3 hsmall =
      fun t ξ ↦ ξ + zStar hΦ hA hP1 hP2 hP3 hsmall t t ξ := by rfl

@[simp]
theorem mapH_apply {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) (t : ℝ) (ξ : Vec n) :
    mapH hΦ hA hP1 hP2 hP3 hsmall t ξ =
      ξ + zStar hΦ hA hP1 hP2 hP3 hsmall t t ξ := by rfl

theorem mapH_at_zero {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) (ξ : Vec n) :
    mapH hΦ hA hP1 hP2 hP3 hsmall 0 ξ = ξ := by
  rw [mapH_apply, zStar_at_zero, add_zero]

/-- `r ↦ w^*(r; (τ, η))` solves the initial value problem (3.7) (`\label{pivote2}`,
`main.tex:318-327`) on `Ici 0`. -/
theorem wStar_hasDerivWithinAt {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n}
    (hΦ : IsTransitionMatrix A Φ) (hy : IsNonlinearFlow A f y)
    (hf : Continuous (Function.uncurry f)) (τ : ℝ) (η : Vec n) :
    wStar Φ f y 0 τ η = 0 ∧
      ∀ r : ℝ, 0 ≤ r →
        HasDerivWithinAt (fun u ↦ wStar Φ f y u τ η)
          (A r (wStar Φ f y r τ η) - f r (y r τ η)) (Ici (0 : ℝ)) r := by
  refine ⟨wStar_at_zero Φ f y τ η, fun r hr ↦ ?_⟩
  have hyc : Continuous (fun u ↦ y u τ η) :=
    hy.continuous_y.comp (continuous_id.prodMk (continuous_const (y := (τ, η))))
  have hc : ContinuousOn (fun u ↦ f u (y u τ η)) (Ici (0 : ℝ)) :=
    (hf.comp (continuous_id.prodMk hyc)).continuousOn
  have hd := (hasDerivWithinAt_duhamelIntegral hΦ hc hr).neg
  have heq : ∀ u ∈ Ici (0 : ℝ),
      wStar Φ f y u τ η = -∫ s in (0 : ℝ)..u, Φ u s (f s (y s τ η)) :=
    fun u _ ↦ wStar_apply Φ f y u τ η
  refine (hd.congr heq (heq r hr)).congr_deriv ?_
  rw [wStar_apply, map_neg]
  abel

/-- Closed-form identity `G(t, η) = Φ(t, 0) y(0, t, η)` for all `t ≥ 0`. -/
theorem mapG_eq_phi_y0 {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n}
    (hΦ : IsTransitionMatrix A Φ) (hy : IsNonlinearFlow A f y)
    (hf : Continuous (Function.uncurry f)) {t : ℝ} (ht : 0 ≤ t) (η : Vec n) :
    mapG Φ f y t η = Φ t 0 (y 0 t η) := by
  have hyc : Continuous (fun r ↦ y r t η) :=
    hy.continuous_y.comp (continuous_id.prodMk (continuous_const (y := (t, η))))
  have hc : ContinuousOn (fun r ↦ f r (y r t η)) (Ici (0 : ℝ)) :=
    (hf.comp (continuous_id.prodMk hyc)).continuousOn
  have hvoc := variation_of_constants hΦ hc (fun r hr ↦ hy.hasDerivAt_y r t hr ht η) ht le_rfl
  rw [hy.y_self t ht η] at hvoc
  rw [mapG_apply]
  exact sub_eq_of_eq_add hvoc

/-- Conjugacy identity for `G` (`main.tex:338`):
`G(t, y(t, τ, η)) = x(t, τ, G(τ, η))` for all `t, τ ≥ 0`. -/
theorem mapG_conjugacy {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n}
    (hΦ : IsTransitionMatrix A Φ) (hy : IsNonlinearFlow A f y)
    (hf : Continuous (Function.uncurry f)) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (η : Vec n) :
    mapG Φ f y t (y t τ η) = linearSol Φ t τ (mapG Φ f y τ η) := by
  rw [mapG_eq_phi_y0 hΦ hy hf ht, mapG_eq_phi_y0 hΦ hy hf hτ,
    hy.y_comp 0 t τ le_rfl ht hτ η, linearSol_apply]
  exact (congr_arg (fun L : LinOp n ↦ L (y 0 τ η)) (hΦ.phi_comp t τ 0 ht hτ le_rfl)).symm

/-- Grönwall uniqueness for two solutions of `u' = A(r) u + f(r, u)` on `[0, s]` with the same
value at `r = 0`. -/
private theorem eq_of_nonlinear_ode_eq_zero {n : ℕ} {A : ℝ → LinOp n} {f : ℝ → Vec n → Vec n}
    {M γ : ℝ} (hA : IsUniformlyBoundedMatrix A M) (hP2 : SatisfiesP2 f γ)
    {u v : ℝ → Vec n} {s : ℝ} (hs : 0 ≤ s)
    (hu_cont : ContinuousOn u (Icc (0 : ℝ) s)) (hv_cont : ContinuousOn v (Icc (0 : ℝ) s))
    (h0 : u 0 = v 0)
    (hu : ∀ r ∈ Ico (0 : ℝ) s, HasDerivWithinAt u (A r (u r) + f r (u r)) (Ici r) r)
    (hv : ∀ r ∈ Ico (0 : ℝ) s, HasDerivWithinAt v (A r (v r) + f r (v r)) (Ici r) r) :
    u s = v s := by
  have hP2' := (satisfiesP2_iff f γ).mp hP2
  set d : ℝ → Vec n := fun r ↦ u r - v r
  set d' : ℝ → Vec n := fun r ↦ (A r (u r) + f r (u r)) - (A r (v r) + f r (v r))
  have hd_cont : ContinuousOn d (Icc 0 s) := hu_cont.sub hv_cont
  have hd_deriv : ∀ r ∈ Ico (0 : ℝ) s, HasDerivWithinAt d (d' r) (Ici r) r := fun r hr ↦
    (hu r hr).sub (hv r hr)
  have hd_zero : d 0 = 0 := sub_eq_zero.mpr h0
  have hd_bound : ∀ r ∈ Ico (0 : ℝ) s, ‖d' r‖ ≤ (M + γ) * ‖d r‖ := by
    intro r hr
    have hrew : d' r = A r (d r) + (f r (u r) - f r (v r)) := by
      simp only [d', d, map_sub]; abel
    rw [hrew]
    calc ‖A r (d r) + (f r (u r) - f r (v r))‖
        ≤ ‖A r (d r)‖ + ‖f r (u r) - f r (v r)‖ := norm_add_le _ _
      _ ≤ ‖A r‖ * ‖d r‖ + γ * ‖d r‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) (hP2'.2.2 r hr.1 (u r) (v r))
      _ ≤ M * ‖d r‖ + γ * ‖d r‖ := by gcongr; exact hA.norm_le hr.1
      _ = (M + γ) * ‖d r‖ := by ring
  exact sub_eq_zero.mp
    (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hd_cont hd_deriv hd_zero hd_bound s
      ⟨hs, le_rfl⟩)

/-- Fundamental identification `x(s, τ, ξ) + z^*(s; (τ, ξ)) = y(s, 0, Φ(0, τ) ξ)` for `s, τ ≥ 0`. -/
theorem linearSol_add_zStar_eq_y {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 ≤ τ) (ξ : Vec n) :
    linearSol Φ s τ ξ + zStar hΦ hA hP1 hP2 hP3 hsmall s τ ξ = y s 0 (Φ 0 τ ξ) := by
  set u : ℝ → Vec n := fun r ↦ linearSol Φ r τ ξ + zStar hΦ hA hP1 hP2 hP3 hsmall r τ ξ
  set v : ℝ → Vec n := fun r ↦ y r 0 (Φ 0 τ ξ)
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) s) := by
    have hlin : Continuous (fun r : ℝ ↦ linearSol Φ r τ ξ) := by
      have hc : Continuous (fun r : ℝ ↦ Φ r τ ξ) :=
        (hΦ.continuous_phi.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
      simpa only [linearSol_apply] using hc
    have hz : ContinuousOn (fun r ↦ zStar hΦ hA hP1 hP2 hP3 hsmall r τ ξ) (Ici (0 : ℝ)) :=
      ((zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall τ hτ ξ).continuous.comp
        continuous_real_toNNReal).continuousOn.congr fun r hr ↦
          zStar_eq_fixedPoint hΦ hA hP1 hP2 hP3 hsmall hr hτ ξ
    exact (hlin.continuousOn.add hz).mono fun r hr ↦ hr.1
  have hv_cont : ContinuousOn v (Icc (0 : ℝ) s) :=
    (hy.continuous_y.comp
      (continuous_id.prodMk (continuous_const (y := (0, Φ 0 τ ξ))))).continuousOn
  have h0 : u 0 = v 0 := by
    simp [u, v, zStar_at_zero, hy.y_self 0 le_rfl]
  have hu : ∀ r ∈ Ico (0 : ℝ) s, HasDerivWithinAt u (A r (u r) + f r (u r)) (Ici r) r := by
    intro r hr
    have h1 : HasDerivWithinAt (fun w ↦ linearSol Φ w τ ξ) (A r (linearSol Φ r τ ξ))
        (Ici r) r := by
      simpa only [linearSol_apply] using
        (hΦ.hasDerivAt_left r τ hr.1 hτ ξ).hasDerivWithinAt (s := Ici r)
    have h2 : HasDerivWithinAt (fun w ↦ zStar hΦ hA hP1 hP2 hP3 hsmall w τ ξ)
        (A r (zStar hΦ hA hP1 hP2 hP3 hsmall r τ ξ) + f r (u r)) (Ici r) r :=
      (zStar_hasDerivWithinAt hΦ hA hP1 hP2 hP3 hsmall hr.1 hτ ξ).mono (Ici_subset_Ici.mpr hr.1)
    refine (h1.add h2).congr_deriv ?_
    simp only [u, map_add]
    abel
  have hv : ∀ r ∈ Ico (0 : ℝ) s, HasDerivWithinAt v (A r (v r) + f r (v r)) (Ici r) r :=
    fun r hr ↦ (hy.hasDerivAt_y r 0 hr.1 le_rfl (Φ 0 τ ξ)).hasDerivWithinAt
  exact eq_of_nonlinear_ode_eq_zero hA hP2 hs hu_cont hv_cont h0 hu hv

/-- Closed-form identity `H(t, ξ) = y(t, 0, Φ(0, t) ξ)` for all `t ≥ 0`. -/
theorem mapH_eq_y_phi0 {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {t : ℝ} (ht : 0 ≤ t) (ξ : Vec n) :
    mapH hΦ hA hP1 hP2 hP3 hsmall t ξ = y t 0 (Φ 0 t ξ) := by
  rw [mapH_apply]
  have hself : linearSol Φ t t ξ = ξ := linearSol_self hΦ ht ξ
  simpa only [hself] using linearSol_add_zStar_eq_y hΦ hA hy hP1 hP2 hP3 hsmall ht ht ξ

/-- Conjugacy identity for `H` (`main.tex:333`):
`H(t, x(t, τ, ξ)) = y(t, τ, H(τ, ξ))` for all `t, τ ≥ 0`. -/
theorem mapH_conjugacy {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (ξ : Vec n) :
    mapH hΦ hA hP1 hP2 hP3 hsmall t (linearSol Φ t τ ξ) =
      y t τ (mapH hΦ hA hP1 hP2 hP3 hsmall τ ξ) := by
  rw [mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall ht,
    mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall hτ,
    hy.y_comp t τ 0 ht hτ le_rfl (Φ 0 τ ξ), linearSol_apply]
  congr 1
  exact congr_arg (fun L : LinOp n ↦ L ξ) (hΦ.phi_comp 0 t τ le_rfl ht hτ)

/-- Left inverse relation `G(t, H(t, ξ)) = ξ` for all `t ≥ 0`. -/
theorem mapG_mapH {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {t : ℝ} (ht : 0 ≤ t) (ξ : Vec n) :
    mapG Φ f y t (mapH hΦ hA hP1 hP2 hP3 hsmall t ξ) = ξ := by
  rw [mapG_eq_phi_y0 hΦ hy ((satisfiesP2_iff f γ).mp hP2).1 ht,
    mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall ht,
    hy.y_comp 0 t 0 le_rfl ht le_rfl (Φ 0 t ξ), hy.y_self 0 le_rfl]
  have hc := congr_arg (fun L : LinOp n ↦ L ξ) (hΦ.phi_comp t 0 t ht le_rfl ht)
  rw [hΦ.phi_self t ht, ContinuousLinearMap.id_apply] at hc
  exact hc

/-- Right inverse relation `H(t, G(t, η)) = η` for all `t ≥ 0`. -/
theorem mapH_mapG {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {t : ℝ} (ht : 0 ≤ t) (η : Vec n) :
    mapH hΦ hA hP1 hP2 hP3 hsmall t (mapG Φ f y t η) = η := by
  rw [mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall ht,
    mapG_eq_phi_y0 hΦ hy ((satisfiesP2_iff f γ).mp hP2).1 ht]
  have hc := congr_arg (fun L : LinOp n ↦ L (y 0 t η)) (hΦ.phi_comp 0 t 0 le_rfl ht le_rfl)
  rw [hΦ.phi_self 0 le_rfl, ContinuousLinearMap.id_apply] at hc
  rw [show Φ 0 t (Φ t 0 (y 0 t η)) = y 0 t η from hc,
    hy.y_comp t 0 t ht le_rfl ht η, hy.y_self t ht η]

/-- Two-sided derivative at `s = 0` of a parameter-dependent integral `s ↦ ∫_0^s g(s, r) dr`
when `g` is jointly continuous at `(0, 0)` and integrable in `r` on `0..s`. -/
private theorem hasDerivAt_integral_zero_of_continuousAt {n : ℕ} {g : ℝ → ℝ → Vec n}
    (hg : ContinuousAt (Function.uncurry g) (0, 0))
    (hint : ∀ s : ℝ, IntervalIntegrable (g s) volume 0 s) :
    HasDerivAt (fun s ↦ ∫ r in (0 : ℝ)..s, g s r) (g 0 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hg (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs hne
  have hs0 : s ≠ 0 := hne
  have hs_abs : |s| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hconst : (∫ _r in (0 : ℝ)..s, g 0 0) = s • g 0 0 := by
    simp [intervalIntegral.integral_const]
  have hsub : s⁻¹ • ((∫ r in (0 : ℝ)..s, g s r) - ∫ r in (0 : ℝ)..0, g 0 r) - g 0 0 =
      s⁻¹ • ∫ r in (0 : ℝ)..s, (g s r - g 0 0) := by
    rw [intervalIntegral.integral_same, sub_zero,
      intervalIntegral.integral_sub (hint s) intervalIntegrable_const, hconst, smul_sub,
      inv_smul_smul₀ hs0]
  simp only [zero_add]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_inv]
  have hbound : ‖∫ r in (0 : ℝ)..s, (g s r - g 0 0)‖ ≤ (ε / 2) * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
    have hr_abs : |r| ≤ |s| := by
      rw [Set.mem_uIoc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1.le, abs_of_nonneg (h1.le.trans h2)]
        exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.le.trans h2)]
        linarith
    have hdist : dist (s, r) ((0 : ℝ), (0 : ℝ)) < δ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt hs_abs (lt_of_le_of_lt hr_abs hs_abs)
    have hlt := hball hdist
    simpa [Function.uncurry, dist_eq_norm] using hlt.le
  calc |s|⁻¹ * ‖∫ r in (0 : ℝ)..s, (g s r - g 0 0)‖
      ≤ |s|⁻¹ * ((ε / 2) * |s - 0|) := by gcongr
    _ = ε / 2 := by
        rw [sub_zero]
        have hpos : |s| ≠ 0 := abs_ne_zero.mpr hs0
        field_simp
    _ < ε := half_lt_self hε

/-- **Definition 3.1 (i) for `H`** (`main.tex:232, 620`): `H` maps every solution of the linear
system (2.1) `x' = A(t) x` on `ℝ⁺` to a solution of the nonlinear system (2.2)
`y' = A(t) y + f(t, y)` on `ℝ⁺`. -/
theorem mapH_mapsSolutions {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) :
    MapsSolutions A (fun _ _ ↦ 0) f (mapH hΦ hA hP1 hP2 hP3 hsmall) := by
  rw [mapsSolutions_iff]
  intro x hx t ht
  have hx_eq : ∀ s : ℝ, 0 ≤ s → x s = Φ s 0 (x 0) := by
    intro s hs
    have hvoc := variation_of_constants hΦ (h := fun _ ↦ 0) continuousOn_const hx hs le_rfl
    simpa using hvoc
  have hpos_eq : ∀ s : ℝ, 0 ≤ s → mapH hΦ hA hP1 hP2 hP3 hsmall s (x s) = y s 0 (x 0) := by
    intro s hs
    rw [mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall hs, hx_eq s hs]
    have hc := congr_arg (fun L : LinOp n ↦ L (x 0)) (hΦ.phi_comp 0 s 0 le_rfl hs le_rfl)
    rw [hΦ.phi_self 0 le_rfl, ContinuousLinearMap.id_apply] at hc
    rw [show Φ 0 s (Φ s 0 (x 0)) = x 0 from hc]
  rcases ht.lt_or_eq with ht_pos | rfl
  · have hev : (fun s ↦ mapH hΦ hA hP1 hP2 hP3 hsmall s (x s)) =ᶠ[𝓝 t] fun s ↦ y s 0 (x 0) := by
      filter_upwards [Ici_mem_nhds ht_pos] with s hs
      exact hpos_eq s hs
    have hd := (hy.hasDerivAt_y t 0 ht_pos.le le_rfl (x 0)).congr_of_eventuallyEq hev
    rwa [← hpos_eq t ht_pos.le] at hd
  · have hIci : HasDerivWithinAt (fun s ↦ mapH hΦ hA hP1 hP2 hP3 hsmall s (x s))
        (A 0 (mapH hΦ hA hP1 hP2 hP3 hsmall 0 (x 0)) +
          f 0 (mapH hΦ hA hP1 hP2 hP3 hsmall 0 (x 0))) (Ici (0 : ℝ)) 0 := by
      have hd := (hy.hasDerivAt_y 0 0 le_rfl le_rfl (x 0)).hasDerivWithinAt (s := Ici (0 : ℝ))
      refine (hd.congr hpos_eq (hpos_eq 0 le_rfl)).congr_deriv ?_
      rw [hpos_eq 0 le_rfl]
    have hIic : HasDerivWithinAt (fun s ↦ mapH hΦ hA hP1 hP2 hP3 hsmall s (x s))
        (A 0 (mapH hΦ hA hP1 hP2 hP3 hsmall 0 (x 0)) +
          f 0 (mapH hΦ hA hP1 hP2 hP3 hsmall 0 (x 0))) (Iic (0 : ℝ)) 0 := by
      set g : ℝ → ℝ → Vec n := fun s r ↦ Φ s r (f r (Φ r s (x s)))
      have hg_cont : ContinuousAt (Function.uncurry g) (0, 0) := by
        have hx0 : ContinuousAt x 0 := (hx 0 le_rfl).continuousAt
        have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (0, 0) :=
          hΦ.continuous_phi.continuousAt
        have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ Φ p.2 p.1 (x p.1)) (0, 0) :=
          (hΦ.continuous_phi.comp (continuous_snd.prodMk continuous_fst)).continuousAt.clm_apply
            (ContinuousAt.comp (f := Prod.fst) hx0 continuousAt_fst)
        have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ f p.2 (Φ p.2 p.1 (x p.1))) (0, 0) :=
          ((satisfiesP2_iff f γ).mp hP2).1.continuousAt.comp (continuousAt_snd.prodMk h2)
        exact h1.clm_apply h3
      have hint : ∀ s : ℝ, IntervalIntegrable (g s) volume 0 s := by
        intro s
        have hc : Continuous (g s) := by
          have h1 : Continuous (fun r : ℝ ↦ Φ s r) :=
            hΦ.continuous_phi.comp (continuous_const.prodMk continuous_id)
          have h2 : Continuous (fun r : ℝ ↦ Φ r s (x s)) :=
            (hΦ.continuous_phi.comp (continuous_id.prodMk continuous_const)).clm_apply
              continuous_const
          exact h1.clm_apply
            (((satisfiesP2_iff f γ).mp hP2).1.comp (continuous_id.prodMk h2))
        exact hc.intervalIntegrable 0 s
      have hd_int := (hasDerivAt_integral_zero_of_continuousAt hg_cont hint).hasDerivWithinAt
        (s := Iic (0 : ℝ))
      have hd_x := (hx 0 le_rfl).hasDerivWithinAt (s := Iic (0 : ℝ))
      have heq_Iic : ∀ s ∈ Iic (0 : ℝ),
          mapH hΦ hA hP1 hP2 hP3 hsmall s (x s) = x s + ∫ r in (0 : ℝ)..s, g s r := by
        intro s hs
        rw [mapH_apply, zStar]
        congr 1
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        have hr0 : r ≤ 0 := by
          rw [uIcc_of_ge hs] at hr
          exact hr.2
        have hfix0 : zStarFixedPoint hΦ hA hP1 hP2 hP3 hsmall
            (s.toNNReal : ℝ) s.toNNReal.2 (x s) r.toNNReal = 0 := by
          rw [Real.toNNReal_of_nonpos hr0]
          have hfix := congr_arg (fun φ : ℝ≥0 →ᵇ Vec n ↦ φ 0)
            (contractingWith_gammaOp hΦ hA hP1 hP2 hP3 hsmall
              (s.toNNReal : ℝ) s.toNNReal.2 (x s)).fixedPoint_isFixedPt
          simpa [zStarFixedPoint, gammaOp_apply] using hfix.symm
        rw [hfix0, add_zero, linearSol_apply]
      refine ((hd_x.add hd_int).congr heq_Iic (heq_Iic 0 le_rfl)).congr_deriv ?_
      rw [mapH_at_zero]
      simp [g, hΦ.phi_self 0 le_rfl]
    have hunion := hIic.union hIci
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion

/-- **Definition 3.1 (i) for `G`** (`main.tex:237, 620`): `G` maps every solution of the nonlinear
system (2.2) `y' = A(t) y + f(t, y)` on `ℝ⁺` to a solution of the linear system (2.1)
`x' = A(t) x` on `ℝ⁺`. -/
theorem mapG_mapsSolutions {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {M γ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y) (hP2 : SatisfiesP2 f γ) :
    MapsSolutions A f (fun _ _ ↦ 0) (mapG Φ f y) := by
  rw [mapsSolutions_iff]
  intro u hu t ht
  have hf := ((satisfiesP2_iff f γ).mp hP2).1
  have hu_eq : ∀ s : ℝ, 0 ≤ s → u s = y s 0 (u 0) := by
    intro s hs
    have hu_cont : ContinuousOn u (Icc (0 : ℝ) s) := fun r hr ↦
      (hu r hr.1).continuousAt.continuousWithinAt
    have hv_cont : ContinuousOn (fun r ↦ y r 0 (u 0)) (Icc (0 : ℝ) s) :=
      (hy.continuous_y.comp
        (continuous_id.prodMk (continuous_const (y := (0, u 0))))).continuousOn
    exact eq_of_nonlinear_ode_eq_zero hA hP2 hs hu_cont hv_cont (by simp [hy.y_self 0 le_rfl])
      (fun r hr ↦ (hu r hr.1).hasDerivWithinAt)
      (fun r hr ↦ (hy.hasDerivAt_y r 0 hr.1 le_rfl (u 0)).hasDerivWithinAt)
  have hpos_eq : ∀ s : ℝ, 0 ≤ s → mapG Φ f y s (u s) = Φ s 0 (u 0) := by
    intro s hs
    rw [mapG_eq_phi_y0 hΦ hy hf hs, hu_eq s hs,
      hy.y_comp 0 s 0 le_rfl hs le_rfl (u 0), hy.y_self 0 le_rfl]
  rcases ht.lt_or_eq with ht_pos | rfl
  · have hev : (fun s ↦ mapG Φ f y s (u s)) =ᶠ[𝓝 t] fun s ↦ Φ s 0 (u 0) := by
      filter_upwards [Ici_mem_nhds ht_pos] with s hs
      exact hpos_eq s hs
    have hd := (hΦ.hasDerivAt_left t 0 ht_pos.le le_rfl (u 0)).congr_of_eventuallyEq hev
    simpa only [← hpos_eq t ht_pos.le, add_zero] using hd
  · set g : ℝ → ℝ → Vec n := fun s r ↦ Φ s r (f r (y r s (u s)))
    have hg_cont : ContinuousAt (Function.uncurry g) (0, 0) := by
      have hu0 : ContinuousAt u 0 := (hu 0 le_rfl).continuousAt
      have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ Φ p.1 p.2) (0, 0) :=
        hΦ.continuous_phi.continuousAt
      have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ y p.2 p.1 (u p.1)) (0, 0) :=
        hy.continuous_y.continuousAt.comp
          (continuousAt_snd.prodMk (continuousAt_fst.prodMk
            (ContinuousAt.comp (f := Prod.fst) hu0 continuousAt_fst)))
      have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ f p.2 (y p.2 p.1 (u p.1))) (0, 0) :=
        hf.continuousAt.comp (continuousAt_snd.prodMk h2)
      exact h1.clm_apply h3
    have hint : ∀ s : ℝ, IntervalIntegrable (g s) volume 0 s := by
      intro s
      have hc : Continuous (g s) := by
        have h1 : Continuous (fun r : ℝ ↦ Φ s r) :=
          hΦ.continuous_phi.comp (continuous_const.prodMk continuous_id)
        have h2 : Continuous (fun r : ℝ ↦ y r s (u s)) :=
          hy.continuous_y.comp (continuous_id.prodMk (continuous_const (y := (s, u s))))
        exact h1.clm_apply (hf.comp (continuous_id.prodMk h2))
      exact hc.intervalIntegrable 0 s
    have hd_int := hasDerivAt_integral_zero_of_continuousAt hg_cont hint
    have hd := (hu 0 le_rfl).sub hd_int
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [g, mapG_apply]
    · simp [g, hΦ.phi_self 0 le_rfl, hy.y_self 0 le_rfl]

/-- Exact evaluation of `K * γ * ∫_0^t e^{(c - α)(t - s)} ds = theta0 K γ α c t`. -/
private theorem integral_exp_mul_sub (K γ α c t : ℝ) :
    K * γ * (∫ s in (0 : ℝ)..t, Real.exp ((c - α) * (t - s))) = theta0 K γ α c t := by
  by_cases h : α = c
  · rw [theta0_of_eq h]
    have h0 : c - α = 0 := sub_eq_zero.mpr h.symm
    simp [h0]
  · rw [theta0_of_ne h]
    have hne : c - α ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ -Real.exp ((c - α) * (t - s)) / (c - α))
      (f' := fun s ↦ Real.exp ((c - α) * (t - s)))
      (fun s _ ↦ by
        have hinner : HasDerivAt (fun x : ℝ ↦ (c - α) * (t - x)) (-(c - α)) s := by
          have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s := by
            simpa using (hasDerivAt_id s).const_sub t
          simpa using h1.const_mul (c - α)
        have hd := ((Real.hasDerivAt_exp ((c - α) * (t - s))).comp s hinner).neg.div_const (c - α)
        refine hd.congr_deriv ?_
        field_simp)
      ((by fun_prop : Continuous fun s ↦ Real.exp ((c - α) * (t - s))).intervalIntegrable 0 t)
    rw [hftc]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    ring

/-- Fixed-time Lipschitz bound for `G` (`main.tex:646-676`, Case i estimate):
`‖G(t, η) - G(t, η̄)‖ ≤ θ(t) ‖η - η̄‖` for all `t ≥ 0`. -/
theorem mapG_lipschitz_fixed_time {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ)
    {t : ℝ} (ht : 0 ≤ t) (η ηbar : Vec n) :
    ‖mapG Φ f y t η - mapG Φ f y t ηbar‖ ≤ theta K γ α M t * ‖η - ηbar‖ := by
  obtain ⟨hK, _, hΦb⟩ := (satisfiesP1_iff Φ K α).mp hP1
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hc1 : ContinuousOn (fun s ↦ f s (y s t η)) (Ici (0 : ℝ)) :=
    (hf_cont.comp (continuous_id.prodMk
      (hy.continuous_y.comp (continuous_id.prodMk (continuous_const (y := (t, η))))))).continuousOn
  have hc2 : ContinuousOn (fun s ↦ f s (y s t ηbar)) (Ici (0 : ℝ)) :=
    (hf_cont.comp (continuous_id.prodMk
      (hy.continuous_y.comp
        (continuous_id.prodMk (continuous_const (y := (t, ηbar))))))).continuousOn
  have hi1 := intervalIntegrable_phi_apply hΦ hc1 le_rfl ht (t := t)
  have hi2 := intervalIntegrable_phi_apply hΦ hc2 le_rfl ht (t := t)
  have hdiff : mapG Φ f y t η - mapG Φ f y t ηbar =
      (η - ηbar) - ∫ s in (0 : ℝ)..t, Φ t s (f s (y s t η) - f s (y s t ηbar)) := by
    rw [mapG_apply, mapG_apply]
    have hsub : (∫ s in (0 : ℝ)..t, Φ t s (f s (y s t η))) -
        (∫ s in (0 : ℝ)..t, Φ t s (f s (y s t ηbar))) =
        ∫ s in (0 : ℝ)..t, Φ t s (f s (y s t η) - f s (y s t ηbar)) :=
      (intervalIntegral.integral_sub hi1 hi2).symm.trans
        (intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm)
    rw [← hsub]
    abel
  have hint_exp : IntervalIntegrable
      (fun s : ℝ ↦ K * γ * ‖η - ηbar‖ * Real.exp ((M + γ - α) * (t - s))) volume 0 t := by
    have hc : Continuous (fun s : ℝ ↦ K * γ * ‖η - ηbar‖ * Real.exp ((M + γ - α) * (t - s))) := by
      fun_prop
    exact hc.intervalIntegrable 0 t
  have hint_bound : ‖∫ s in (0 : ℝ)..t, Φ t s (f s (y s t η) - f s (y s t ηbar))‖ ≤
      ∫ s in (0 : ℝ)..t, K * γ * ‖η - ηbar‖ * Real.exp ((M + γ - α) * (t - s)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs ↦ ?_) hint_exp
    have hs0 : 0 ≤ s := hs.1.le
    have hst : s ≤ t := hs.2
    have hgr := (proposition_2_4_repaired_gronwall hy (fun u hu ↦ hA.norm_le hu) hf_lip
      hs0 ht η ηbar).2
    have habs : |s - t| = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    rw [habs] at hgr
    calc ‖Φ t s (f s (y s t η) - f s (y s t ηbar))‖
        ≤ ‖Φ t s‖ * ‖f s (y s t η) - f s (y s t ηbar)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * (t - s))) * (γ * ‖y s t η - y s t ηbar‖) :=
          mul_le_mul (hΦb t s hs0 hst) (hf_lip s hs0 _ _) (norm_nonneg _) (by positivity)
      _ ≤ (K * Real.exp (-α * (t - s))) *
            (γ * (‖η - ηbar‖ * Real.exp ((M + γ) * (t - s)))) := by gcongr
      _ = K * γ * ‖η - ηbar‖ * Real.exp ((M + γ - α) * (t - s)) := by
          have hexp : Real.exp (-α * (t - s)) * Real.exp ((M + γ) * (t - s)) =
              Real.exp ((M + γ - α) * (t - s)) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (K * Real.exp (-α * (t - s))) *
                (γ * (‖η - ηbar‖ * Real.exp ((M + γ) * (t - s))))
              = K * γ * ‖η - ηbar‖ *
                (Real.exp (-α * (t - s)) * Real.exp ((M + γ) * (t - s))) := by ring
            _ = K * γ * ‖η - ηbar‖ * Real.exp ((M + γ - α) * (t - s)) := by rw [hexp]
  rw [hdiff]
  calc ‖(η - ηbar) - ∫ s in (0 : ℝ)..t, Φ t s (f s (y s t η) - f s (y s t ηbar))‖
      ≤ ‖η - ηbar‖ + ‖∫ s in (0 : ℝ)..t, Φ t s (f s (y s t η) - f s (y s t ηbar))‖ :=
        norm_sub_le _ _
    _ ≤ ‖η - ηbar‖ +
        ∫ s in (0 : ℝ)..t, K * γ * ‖η - ηbar‖ * Real.exp ((M + γ - α) * (t - s)) :=
        add_le_add le_rfl hint_bound
    _ = ‖η - ηbar‖ +
        (K * γ * ∫ s in (0 : ℝ)..t, Real.exp ((M + γ - α) * (t - s))) * ‖η - ηbar‖ := by
        rw [intervalIntegral.integral_const_mul]
        ring
    _ = theta K γ α M t * ‖η - ηbar‖ := by
        rw [integral_exp_mul_sub K γ α (M + γ) t, theta_def]
        ring

/-- Fixed-time Lipschitz bound for `H`:
`‖H(t, ξ) - H(t, ξ̄)‖ ≤ e^{(2 M + γ) t} ‖ξ - ξ̄‖` for all `t ≥ 0`. -/
theorem mapH_lipschitz_fixed_time {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) {t : ℝ} (ht : 0 ≤ t) (ξ ξbar : Vec n) :
    ‖mapH hΦ hA hP1 hP2 hP3 hsmall t ξ - mapH hΦ hA hP1 hP2 hP3 hsmall t ξbar‖ ≤
      Real.exp ((2 * M + γ) * t) * ‖ξ - ξbar‖ := by
  rw [mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall ht ξ,
    mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall ht ξbar]
  have hf_lip := ((satisfiesP2_iff f γ).mp hP2).2.2
  have h1 := (proposition_2_4_repaired_gronwall hy (fun u hu ↦ hA.norm_le hu) hf_lip
    ht le_rfl (Φ 0 t ξ) (Φ 0 t ξbar)).2
  have h2 := (corollary_2_5 hΦ hA le_rfl ht ξ ξbar).2
  simp only [linearSol_apply, sub_zero, zero_sub, abs_neg, abs_of_nonneg ht] at h1 h2
  calc ‖y t 0 (Φ 0 t ξ) - y t 0 (Φ 0 t ξbar)‖
      ≤ ‖Φ 0 t ξ - Φ 0 t ξbar‖ * Real.exp ((M + γ) * t) := h1
    _ ≤ (‖ξ - ξbar‖ * Real.exp (M * t)) * Real.exp ((M + γ) * t) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp ((2 * M + γ) * t) * ‖ξ - ξbar‖ := by
        have hexp : Real.exp (M * t) * Real.exp ((M + γ) * t) =
            Real.exp ((2 * M + γ) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (‖ξ - ξbar‖ * Real.exp (M * t)) * Real.exp ((M + γ) * t)
            = (Real.exp (M * t) * Real.exp ((M + γ) * t)) * ‖ξ - ξbar‖ := by ring
          _ = Real.exp ((2 * M + γ) * t) * ‖ξ - ξbar‖ := by rw [hexp]

/-- **Definition 3.1 (iv)** (`main.tex:235-237, 621`): for every fixed `τ ∈ ℝ⁺`, `H(τ, ·)` and
`G(τ, ·)` are inverse homeomorphisms of `ℝ^n`. -/
theorem mapH_mapG_spatialHomeomorphismPair {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) :
    IsSpatialHomeomorphismPair (mapH hΦ hA hP1 hP2 hP3 hsmall) (mapG Φ f y) := by
  rw [isSpatialHomeomorphismPair_iff]
  intro τ hτ
  have hf := ((satisfiesP2_iff f γ).mp hP2).1
  refine ⟨?_, ?_, fun u ↦ mapG_mapH hΦ hA hy hP1 hP2 hP3 hsmall hτ u,
    fun v ↦ mapH_mapG hΦ hA hy hP1 hP2 hP3 hsmall hτ v⟩
  · have heq : mapH hΦ hA hP1 hP2 hP3 hsmall τ = fun u ↦ y τ 0 (Φ 0 τ u) :=
      funext fun u ↦ mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall hτ u
    rw [heq]
    exact hy.continuous_y.comp
      (continuous_const.prodMk (continuous_const.prodMk (Φ 0 τ).continuous))
  · have heq : mapG Φ f y τ = fun v ↦ Φ τ 0 (y 0 τ v) :=
      funext fun v ↦ mapG_eq_phi_y0 hΦ hy hf hτ v
    rw [heq]
    exact (Φ τ 0).continuous.comp
      (hy.continuous_y.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))

/-- **Definition 4.1 (v)** (sound core of Section 4, `main.tex:774-863`):
both `H` and `G` are jointly continuous on `ℝ⁺ × ℝ^n`. -/
theorem mapH_mapG_continuousOn {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {y : ℝ → ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hy : IsNonlinearFlow A f y)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (hsmall : K * γ < α) :
    ContinuousOn (Function.uncurry (mapH hΦ hA hP1 hP2 hP3 hsmall)) (Ici (0 : ℝ) ×ˢ univ) ∧
    ContinuousOn (Function.uncurry (mapG Φ f y)) (Ici (0 : ℝ) ×ˢ univ) := by
  have hf := ((satisfiesP2_iff f γ).mp hP2).1
  constructor
  · have hc : Continuous (fun p : ℝ × Vec n ↦ y p.1 0 (Φ 0 p.1 p.2)) :=
      hy.continuous_y.comp (continuous_fst.prodMk (continuous_const.prodMk
        ((hΦ.continuous_phi.comp (continuous_const.prodMk continuous_fst)).clm_apply
          continuous_snd)))
    exact hc.continuousOn.congr fun p hp ↦
      mapH_eq_y_phi0 hΦ hA hy hP1 hP2 hP3 hsmall hp.1 p.2
  · have hc : Continuous (fun p : ℝ × Vec n ↦ Φ p.1 0 (y 0 p.1 p.2)) :=
      (hΦ.continuous_phi.comp (continuous_fst.prodMk continuous_const)).clm_apply
        (hy.continuous_y.comp
          (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    exact hc.continuousOn.congr fun p hp ↦
      mapG_eq_phi_y0 hΦ hy hf hp.1 p.2

/-! ### 5. Lemma 3.4: Boundedness of Picard Iterates -/

/-- **Lemma 3.4** (`\label{bounded}`, `main.tex:439-486`):
Under **(P1)--(P3)** and (2.3), for every `j : ℕ`, `t ≥ 0`, and `ξ ∈ ℝ^n`, the iterate
`s ↦ z_j^*(s; (t, ξ))` is bounded on `ℝ⁺`, and satisfies the explicit supremum estimates
* `‖z_0^*(s; (t, ξ))‖ ≤ (K / α) (γ sup_{r ≥ 0} ‖x(r, t, ξ)‖ + μ)`,
* `‖z_{j+1}^*(s; (t, ξ))‖ ≤ (K / α) (γ sup_{r ≥ 0} ‖x(r, t, ξ) + z_j^*(r; (t, ξ))‖ + μ)`. -/
theorem lemma_3_4_zStarIter_bounded {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ μ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ) (hP3 : SatisfiesP3 f μ)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) (ξ : Vec n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ‖zStarIter Φ f j s t ξ‖ ≤ C) ∧
    (∀ s : ℝ, 0 ≤ s →
      ‖zStarIter Φ f 0 s t ξ‖ ≤
        (K / α) * (γ * sSup ((fun r : ℝ ↦ ‖linearSol Φ r t ξ‖) '' Ici (0 : ℝ)) + μ)) ∧
    (∀ s : ℝ, 0 ≤ s →
      ‖zStarIter Φ f (j + 1) s t ξ‖ ≤
        (K / α) * (γ * sSup ((fun r : ℝ ↦
          ‖linearSol Φ r t ξ + zStarIter Φ f j r t ξ‖) '' Ici (0 : ℝ)) + μ)) := by
  obtain ⟨hK, hα, _⟩ := (satisfiesP1_iff Φ K α).mp hP1
  obtain ⟨_, hγ, _⟩ := (satisfiesP2_iff f γ).mp hP2
  obtain ⟨hμ, _, _⟩ := (satisfiesP3_iff f μ).mp hP3
  obtain ⟨Cx, hCx0, hCx⟩ := linearSol_bounded_on_Ici hΦ hA hP1 ht ξ
  have hbdd_x : BddAbove ((fun r : ℝ ↦ ‖linearSol Φ r t ξ‖) '' Ici (0 : ℝ)) :=
    ⟨Cx, fun y hy ↦ by obtain ⟨r, hr, rfl⟩ := hy; exact hCx r hr⟩
  have hsup_x_nonneg : 0 ≤ sSup ((fun r : ℝ ↦ ‖linearSol Φ r t ξ‖) '' Ici (0 : ℝ)) :=
    le_trans (norm_nonneg (linearSol Φ 0 t ξ)) (le_csSup hbdd_x ⟨0, le_rfl, rfl⟩)
  have hb0 : ∀ s : ℝ, 0 ≤ s →
      ‖zStarIter Φ f 0 s t ξ‖ ≤
        (K / α) * (γ * sSup ((fun r : ℝ ↦ ‖linearSol Φ r t ξ‖) '' Ici (0 : ℝ)) + μ) := by
    intro s hs
    rw [zStarIter_zero]
    have hB : 0 ≤ γ * sSup ((fun r : ℝ ↦ ‖linearSol Φ r t ξ‖) '' Ici (0 : ℝ)) + μ := by
      positivity
    have hdu := norm_duhamelIntegral_le hP1 hs hB fun r hr ↦ by
      have hle : ‖linearSol Φ r t ξ‖ ≤
          sSup ((fun r : ℝ ↦ ‖linearSol Φ r t ξ‖) '' Ici (0 : ℝ)) :=
        le_csSup hbdd_x ⟨r, hr.1, rfl⟩
      exact (norm_f_le_of_satisfiesP2_satisfiesP3 hP2 hP3 hr.1 _).trans
        (add_le_add (mul_le_mul_of_nonneg_left hle hγ) le_rfl)
    simpa [mul_div_assoc, div_mul_eq_mul_div] using hdu
  have hstep : ∀ k : ℕ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ‖zStarIter Φ f k s t ξ‖ ≤ C) →
      ∀ s : ℝ, 0 ≤ s →
        ‖zStarIter Φ f (k + 1) s t ξ‖ ≤
          (K / α) * (γ * sSup ((fun r : ℝ ↦
            ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖) '' Ici (0 : ℝ)) + μ) := by
    intro k ⟨Ck, _, hCk⟩ s hs
    have hbdd_k : BddAbove
        ((fun r : ℝ ↦ ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖) '' Ici (0 : ℝ)) :=
      ⟨Cx + Ck, fun y hy ↦ by
        obtain ⟨r, hr, rfl⟩ := hy
        exact (norm_add_le _ _).trans (add_le_add (hCx r hr) (hCk r hr))⟩
    have hsup_k_nonneg : 0 ≤ sSup
        ((fun r : ℝ ↦ ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖) '' Ici (0 : ℝ)) :=
      le_trans (norm_nonneg _) (le_csSup hbdd_k ⟨0, le_rfl, rfl⟩)
    rw [zStarIter_succ]
    have hB : 0 ≤ γ * sSup ((fun r : ℝ ↦
        ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖) '' Ici (0 : ℝ)) + μ := by
      positivity
    have hdu := norm_duhamelIntegral_le hP1 hs hB fun r hr ↦ by
      have hle : ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖ ≤
          sSup ((fun r : ℝ ↦ ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖) '' Ici (0 : ℝ)) :=
        le_csSup hbdd_k ⟨r, hr.1, rfl⟩
      exact (norm_f_le_of_satisfiesP2_satisfiesP3 hP2 hP3 hr.1 _).trans
        (add_le_add (mul_le_mul_of_nonneg_left hle hγ) le_rfl)
    simpa [mul_div_assoc, div_mul_eq_mul_div] using hdu
  have hex : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ‖zStarIter Φ f k s t ξ‖ ≤ C := by
    intro k
    induction k with
    | zero =>
      exact ⟨(K / α) * (γ * sSup ((fun r : ℝ ↦ ‖linearSol Φ r t ξ‖) '' Ici (0 : ℝ)) + μ),
        by positivity, hb0⟩
    | succ k ih =>
      obtain ⟨Ck, hCk0, hCk⟩ := ih
      have hbdd_k : BddAbove
          ((fun r : ℝ ↦ ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖) '' Ici (0 : ℝ)) :=
        ⟨Cx + Ck, fun y hy ↦ by
          obtain ⟨r, hr, rfl⟩ := hy
          exact (norm_add_le _ _).trans (add_le_add (hCx r hr) (hCk r hr))⟩
      have hsup_k_nonneg : 0 ≤ sSup
          ((fun r : ℝ ↦ ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖) '' Ici (0 : ℝ)) :=
        le_trans (norm_nonneg _) (le_csSup hbdd_k ⟨0, le_rfl, rfl⟩)
      exact ⟨(K / α) * (γ * sSup ((fun r : ℝ ↦
          ‖linearSol Φ r t ξ + zStarIter Φ f k r t ξ‖) '' Ici (0 : ℝ)) + μ),
        by positivity, hstep k ⟨Ck, hCk0, hCk⟩⟩
  exact ⟨hex j, hb0, hstep j (hex j)⟩

/-! ### 6. Lemma 3.5 (Fixed-Time Version): Lipschitz and Uniform Continuity of Iterates -/

/-- Stronger interval-uniform Lipschitz bound on `s ∈ [0, t]` used to prove fixed-time
Lemma 3.5 by induction on `j`. -/
private theorem zStarIter_lipschitz_on_Icc {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (0 : ℝ) t, ∀ ξ ξbar : Vec n,
      ‖zStarIter Φ f j s t ξ - zStarIter Φ f j s t ξbar‖ ≤ L * ‖ξ - ξbar‖ := by
  obtain ⟨hK, hα, _⟩ := (satisfiesP1_iff Φ K α).mp hP1
  obtain ⟨hf_cont, hγ, hf_lip⟩ := (satisfiesP2_iff f γ).mp hP2
  have hlin_cont : ∀ ξ : Vec n, ContinuousOn (fun r ↦ linearSol Φ r t ξ) (Ici (0 : ℝ)) := by
    intro ξ
    have hc : Continuous (fun r : ℝ ↦ Φ r t ξ) :=
      (hΦ.continuous_phi.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    simpa only [linearSol_apply] using hc.continuousOn
  have hlin_lip : ∀ r ∈ Icc (0 : ℝ) t, ∀ ξ ξbar : Vec n,
      ‖linearSol Φ r t ξ - linearSol Φ r t ξbar‖ ≤ Real.exp (M * t) * ‖ξ - ξbar‖ := by
    intro r hr ξ ξbar
    have hcor := (corollary_2_5 hΦ hA hr.1 ht ξ ξbar).2
    have habs : |r - t| = t - r := by rw [abs_of_nonpos (sub_nonpos.mpr hr.2), neg_sub]
    rw [habs] at hcor
    have hexp : Real.exp (M * (t - r)) ≤ Real.exp (M * t) := by
      apply Real.exp_le_exp.mpr
      have hM : 0 ≤ M := hA.M_pos.le
      nlinarith [hr.1]
    calc ‖linearSol Φ r t ξ - linearSol Φ r t ξbar‖
        ≤ ‖ξ - ξbar‖ * Real.exp (M * (t - r)) := hcor
      _ ≤ ‖ξ - ξbar‖ * Real.exp (M * t) := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = Real.exp (M * t) * ‖ξ - ξbar‖ := mul_comm _ _
  induction j with
  | zero =>
    refine ⟨(K * γ / α) * Real.exp (M * t), by positivity, fun s hs ξ ξbar ↦ ?_⟩
    have hc1 : ContinuousOn (fun r ↦ f r (linearSol Φ r t ξ)) (Ici (0 : ℝ)) :=
      hf_cont.comp_continuousOn (continuousOn_id.prodMk (hlin_cont ξ))
    have hc2 : ContinuousOn (fun r ↦ f r (linearSol Φ r t ξbar)) (Ici (0 : ℝ)) :=
      hf_cont.comp_continuousOn (continuousOn_id.prodMk (hlin_cont ξbar))
    have hi1 := intervalIntegrable_phi_apply hΦ hc1 le_rfl hs.1 (t := s)
    have hi2 := intervalIntegrable_phi_apply hΦ hc2 le_rfl hs.1 (t := s)
    rw [zStarIter_zero, zStarIter_zero, ← intervalIntegral.integral_sub hi1 hi2]
    have hcongr : (∫ r in (0 : ℝ)..s,
        (Φ s r (f r (linearSol Φ r t ξ)) - Φ s r (f r (linearSol Φ r t ξbar)))) =
        ∫ r in (0 : ℝ)..s,
          Φ s r (f r (linearSol Φ r t ξ) - f r (linearSol Φ r t ξbar)) :=
      intervalIntegral.integral_congr fun r _ ↦ (map_sub _ _ _).symm
    rw [hcongr]
    have hdu := norm_duhamelIntegral_le hP1 hs.1 (B := γ * Real.exp (M * t) * ‖ξ - ξbar‖)
      (by positivity) fun r hr ↦ by
        have hrt : r ∈ Icc (0 : ℝ) t := ⟨hr.1, hr.2.trans hs.2⟩
        calc ‖f r (linearSol Φ r t ξ) - f r (linearSol Φ r t ξbar)‖
            ≤ γ * ‖linearSol Φ r t ξ - linearSol Φ r t ξbar‖ := hf_lip r hr.1 _ _
          _ ≤ γ * (Real.exp (M * t) * ‖ξ - ξbar‖) :=
              mul_le_mul_of_nonneg_left (hlin_lip r hrt ξ ξbar) hγ
          _ = γ * Real.exp (M * t) * ‖ξ - ξbar‖ := by ring
    exact hdu.trans (le_of_eq (by ring))
  | succ j ih =>
    obtain ⟨Lj, hLj, hLj_bound⟩ := ih
    refine ⟨(K * γ / α) * (Real.exp (M * t) + Lj), by positivity, fun s hs ξ ξbar ↦ ?_⟩
    have hc1 : ContinuousOn (fun r ↦ f r (linearSol Φ r t ξ + zStarIter Φ f j r t ξ))
        (Ici (0 : ℝ)) :=
      hf_cont.comp_continuousOn
        (continuousOn_id.prodMk ((hlin_cont ξ).add (continuousOn_zStarIter hΦ hf_cont j t ξ)))
    have hc2 : ContinuousOn (fun r ↦ f r (linearSol Φ r t ξbar + zStarIter Φ f j r t ξbar))
        (Ici (0 : ℝ)) :=
      hf_cont.comp_continuousOn
        (continuousOn_id.prodMk
          ((hlin_cont ξbar).add (continuousOn_zStarIter hΦ hf_cont j t ξbar)))
    have hi1 := intervalIntegrable_phi_apply hΦ hc1 le_rfl hs.1 (t := s)
    have hi2 := intervalIntegrable_phi_apply hΦ hc2 le_rfl hs.1 (t := s)
    rw [zStarIter_succ, zStarIter_succ, ← intervalIntegral.integral_sub hi1 hi2]
    have hcongr : (∫ r in (0 : ℝ)..s,
        (Φ s r (f r (linearSol Φ r t ξ + zStarIter Φ f j r t ξ)) -
          Φ s r (f r (linearSol Φ r t ξbar + zStarIter Φ f j r t ξbar)))) =
        ∫ r in (0 : ℝ)..s,
          Φ s r (f r (linearSol Φ r t ξ + zStarIter Φ f j r t ξ) -
            f r (linearSol Φ r t ξbar + zStarIter Φ f j r t ξbar)) :=
      intervalIntegral.integral_congr fun r _ ↦ (map_sub _ _ _).symm
    rw [hcongr]
    have hdu := norm_duhamelIntegral_le hP1 hs.1
      (B := γ * (Real.exp (M * t) + Lj) * ‖ξ - ξbar‖) (by positivity) fun r hr ↦ by
        have hrt : r ∈ Icc (0 : ℝ) t := ⟨hr.1, hr.2.trans hs.2⟩
        have harg : ‖(linearSol Φ r t ξ + zStarIter Φ f j r t ξ) -
            (linearSol Φ r t ξbar + zStarIter Φ f j r t ξbar)‖ ≤
            (Real.exp (M * t) + Lj) * ‖ξ - ξbar‖ := by
          have hrew : (linearSol Φ r t ξ + zStarIter Φ f j r t ξ) -
              (linearSol Φ r t ξbar + zStarIter Φ f j r t ξbar) =
              (linearSol Φ r t ξ - linearSol Φ r t ξbar) +
                (zStarIter Φ f j r t ξ - zStarIter Φ f j r t ξbar) := by abel
          rw [hrew]
          calc ‖(linearSol Φ r t ξ - linearSol Φ r t ξbar) +
                  (zStarIter Φ f j r t ξ - zStarIter Φ f j r t ξbar)‖
              ≤ ‖linearSol Φ r t ξ - linearSol Φ r t ξbar‖ +
                  ‖zStarIter Φ f j r t ξ - zStarIter Φ f j r t ξbar‖ := norm_add_le _ _
            _ ≤ Real.exp (M * t) * ‖ξ - ξbar‖ + Lj * ‖ξ - ξbar‖ :=
                add_le_add (hlin_lip r hrt ξ ξbar) (hLj_bound r hrt ξ ξbar)
            _ = (Real.exp (M * t) + Lj) * ‖ξ - ξbar‖ := by ring
        calc ‖f r (linearSol Φ r t ξ + zStarIter Φ f j r t ξ) -
                f r (linearSol Φ r t ξbar + zStarIter Φ f j r t ξbar)‖
            ≤ γ * ‖(linearSol Φ r t ξ + zStarIter Φ f j r t ξ) -
                (linearSol Φ r t ξbar + zStarIter Φ f j r t ξbar)‖ := hf_lip r hr.1 _ _
          _ ≤ γ * ((Real.exp (M * t) + Lj) * ‖ξ - ξbar‖) :=
              mul_le_mul_of_nonneg_left harg hγ
          _ = γ * (Real.exp (M * t) + Lj) * ‖ξ - ξbar‖ := by ring
    exact hdu.trans (le_of_eq (by ring))

/-- **Lemma 3.5 (fixed-time Lipschitz estimate)** (`\label{zj uc}`, `main.tex:490-492`):
Under **(P1)--(P2)** and (2.3), for every `j : ℕ` and fixed `t ≥ 0`, the map
`ξ ↦ z_j^*(t; (t, ξ))` is globally Lipschitz on `ℝ^n`. -/
theorem lemma_3_5_zStarIter_lipschitz_fixed_time {n : ℕ} {A : ℝ → LinOp n} {Φ : ℝ → ℝ → LinOp n}
    {f : ℝ → Vec n → Vec n} {K α M γ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ξ ξbar : Vec n,
      ‖zStarIter Φ f j t t ξ - zStarIter Φ f j t t ξbar‖ ≤ L * ‖ξ - ξbar‖ := by
  obtain ⟨L, hL, hbound⟩ := zStarIter_lipschitz_on_Icc hΦ hA hP1 hP2 j ht
  exact ⟨L, hL, fun ξ ξbar ↦ hbound t ⟨ht, le_rfl⟩ ξ ξbar⟩

/-- **Lemma 3.5 (fixed-time uniform continuity)** (`\label{zj uc}`, `main.tex:490-492`):
Under **(P1)--(P2)** and (2.3), for every `j : ℕ` and fixed `t ≥ 0`, the map
`ξ ↦ z_j^*(t; (t, ξ))` is uniformly continuous on `ℝ^n`. -/
theorem lemma_3_5_zStarIter_uniformContinuous_fixed_time {n : ℕ} {A : ℝ → LinOp n}
    {Φ : ℝ → ℝ → LinOp n} {f : ℝ → Vec n → Vec n} {K α M γ : ℝ}
    (hΦ : IsTransitionMatrix A Φ) (hA : IsUniformlyBoundedMatrix A M)
    (hP1 : SatisfiesP1 Φ K α) (hP2 : SatisfiesP2 f γ)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    UniformContinuous (fun ξ ↦ zStarIter Φ f j t t ξ) := by
  obtain ⟨L, hL, hlip⟩ := lemma_3_5_zStarIter_lipschitz_fixed_time hΦ hA hP1 hP2 j ht
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun ξ ξbar ↦ ?_).uniformContinuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
  exact hlip ξ ξbar

end Papers.arxiv_2310_09936

end
