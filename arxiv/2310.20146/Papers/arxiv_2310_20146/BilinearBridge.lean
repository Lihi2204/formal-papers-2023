module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "A Note on the Convergence of
   the OGAProx", arXiv:2310.20146 (v1), https://arxiv.org/abs/2310.20146v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_20146.Counterexample
public import Papers.arxiv_2310_20146.ConvexConcaveConvergence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bridge Between the Bilinear Counterexample and Hilbert-Space OGAProx Convergence

Bridges the scalar bilinear saddle-point problem `f(x, y) = x * y` of Section 2
(`Papers.arxiv_2310_20146.Counterexample`) with the general Hilbert-space OGAProx convergence
framework of Section 3 (`Papers.arxiv_2310_20146.ConvexConcaveConvergence`) of
`arXiv:2310.20146v1`, proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20146.bilinearPhi`, `Papers.arxiv_2310_20146.bilinearRegG`,
  `Papers.arxiv_2310_20146.saddleObj_bilinearPhi_eq`,
  `Papers.arxiv_2310_20146.gradYPhi_bilinearPhi`,
  `Papers.arxiv_2310_20146.bilinearPhi_isOGAProxCoupling`: extended-real embedding of
  `bilinearObj`, partial gradient `∇_y Φ(x, y) = x`, and verification of Assumption 1 with `(ν,
  L_yx, L_yy) = (0, 1, 0)`.
* `Papers.arxiv_2310_20146.ogaProxIter_bilinear_eq`,
  `Papers.arxiv_2310_20146.ogaProxX_bilinear_eq`,
  `Papers.arxiv_2310_20146.ogaProxY_bilinear_eq`,
  `Papers.arxiv_2310_20146.ergodicAvg_bilinear_eq`: exact trajectory and ergodic-average
  identification between `ogaProxIter bilinearPhi bilinearRegG` and `bilinearOGAProxIter`.
* `Papers.arxiv_2310_20146.exists_scheduleParams_bilinear_of_mul_lt_one`,
  `Papers.arxiv_2310_20146.example_counterexample_ii_ogaProx_convergence`: direct instantiation
  of `theorem_convexconcave` on `(bilinearPhi, bilinearRegG)` from `(1, 1)` under `τ * σ < 1`.
* `Papers.arxiv_2310_20146.example_counterexample_assump2_ogaProx`: Hilbert-space formulation of
  Example 2.1(iii) on `ogaProxIter bilinearPhi
  bilinearRegG`.

## Source correspondence

Read against `fconvergence.tex` (`arXiv:2310.20146v1`):

* Lines 329–336: `bilinearPhi`, `bilinearRegG`, `saddleObj_bilinearPhi_eq`,
  `gradYPhi_bilinearPhi`, `bilinearPhi_isOGAProxCoupling`.
* Lines 345–366 (Eqs. (2.2)–(2.3)):
  `ogaProxIter_bilinear_eq`, `ogaProxX_bilinear_eq`, `ogaProxY_bilinear_eq`,
  `ergodicAvg_bilinear_eq`.
* Lines 422–465:
  `exists_scheduleParams_bilinear_of_mul_lt_one`,
  `example_counterexample_ii_ogaProx_convergence`.
* Lines 431–454, 506–513:
  `example_counterexample_assump2_ogaProx`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_20146

/-! ### 1. Extended-real bilinear objective, partial gradient, and Assumption 1 -/

/-- Extended-real bilinear coupling functional `Φ(x, y) := ((bilinearObj x y : ℝ) : EReal)`
on `ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def bilinearPhi (x y : ℝ) : EReal := ((bilinearObj x y : ℝ) : EReal)

/-- Definitional unfolding of `bilinearPhi`. -/
theorem bilinearPhi_def (x y : ℝ) : bilinearPhi x y = ((bilinearObj x y : ℝ) : EReal) := rfl

/-- Evaluation formula for `bilinearPhi`. -/
@[simp, grind =]
theorem bilinearPhi_apply (x y : ℝ) : bilinearPhi x y = ((bilinearObj x y : ℝ) : EReal) := rfl

/-- Extended-real identically zero regularizer `g(y) := (0 : EReal)` on `ℝ`. -/
@[expose, nolint defsWithUnderscore]
def bilinearRegG (_ : ℝ) : EReal := (0 : EReal)

/-- Definitional unfolding of `bilinearRegG`. -/
theorem bilinearRegG_def (y : ℝ) : bilinearRegG y = (0 : EReal) := rfl

/-- Evaluation formula for `bilinearRegG`. -/
@[simp, grind =]
theorem bilinearRegG_apply (y : ℝ) : bilinearRegG y = (0 : EReal) := rfl

/-- On `ℝ × ℝ`, the coupling saddle objective `saddleObj bilinearPhi bilinearRegG x y` equals
`((bilinearObj x y : ℝ) : EReal)`. -/
theorem saddleObj_bilinearPhi_eq (x y : ℝ) :
    saddleObj bilinearPhi bilinearRegG x y = ((bilinearObj x y : ℝ) : EReal) := by
  simp [saddleObj_apply]

private lemma isSaddlePointOn_bilinearPhi_zero :
    IsSaddlePointOn Set.univ Set.univ (saddleObj bilinearPhi bilinearRegG) 0 0 := by
  rw [isSaddlePointOn_univ_iff_forall_le]; intro x y; simp

private lemma bilinearPhi_hasGradientAt_y (x y : ℝ) :
    HasGradientAt (fun z : ℝ ↦ (bilinearPhi x z).toReal) x y := by
  have hfun : (fun z : ℝ ↦ (bilinearPhi x z).toReal) = fun z : ℝ ↦ x * z := by
    ext z
    rw [bilinearPhi_apply, bilinearObj_apply, EReal.toReal_coe]
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_id y).const_mul x).congr_fderiv ?_
  ext
  simp [mul_comm]

/-- Partial `y`-gradient of `bilinearPhi`: `∇_y Φ(x, y) = x` for all `(x, y) ∈ ℝ × ℝ`. -/
theorem gradYPhi_bilinearPhi (x y : ℝ) : gradYPhi bilinearPhi x y = x :=
  (bilinearPhi_hasGradientAt_y x y).gradient

/-- Verification of Assumption 1 for `Φ(x, y) = x * y` and `g(y) ≡ 0`
on `ℝ × ℝ` with parameters `ν = 0`, `L_yx = 1`, and `L_yy = 0`. -/
theorem bilinearPhi_isOGAProxCoupling :
    IsOGAProxCoupling bilinearPhi bilinearRegG 0 1 0 := by
  have hg_sconv : VariationalAnalysis.IsStronglyConvexWith (0 : ℝ) bilinearRegG := by
    rw [VariationalAnalysis.isStronglyConvexWith_zero_iff]
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, bilinearRegG_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    nlinarith
  have hphi_x_conv : ∀ y : ℝ, Convex ℝ {p : ℝ × ℝ | bilinearPhi p.1 y ≤ (p.2 : EReal)} := by
    intro y p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, bilinearPhi_apply, bilinearObj_apply, EReal.coe_le_coe_iff,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    nlinarith [show (a * p.1 + b * q.1) * y = a * (p.1 * y) + b * (q.1 * y) by ring]
  have hphi_x_cont : ∀ y : ℝ, Continuous (fun x : ℝ ↦ bilinearPhi x y) := by
    intro y
    simp only [bilinearPhi_apply, bilinearObj_apply]
    exact EReal.continuous_coe_iff.2 (by fun_prop)
  have hphi_y_conc : ∀ x : ℝ, ConcaveOn ℝ Set.univ (fun y : ℝ ↦ (bilinearPhi x y).toReal) := by
    refine fun x ↦ ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
    simp only [bilinearPhi_apply, bilinearObj_apply, EReal.toReal_coe, smul_eq_mul]
    linarith [show a * (x * y) + b * (x * z) = x * (a * y + b * z) by ring]
  have hdom : domPhiProj bilinearPhi = Set.univ := by
    ext x
    simp only [mem_domPhiProj, bilinearPhi_apply, ne_eq, EReal.coe_ne_top, not_false_eq_true,
      exists_const, Set.mem_univ]
  refine ⟨fun _ _ ↦ EReal.coe_ne_bot _, ⟨(0, 0), EReal.coe_ne_top _⟩,
    le_rfl, zero_le_one, le_rfl,
    TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot 0, 0, EReal.coe_ne_top 0⟩,
    lowerSemicontinuous_const, hg_sconv,
    fun _ _ ↦ TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    fun y _ ↦ hphi_x_conv y,
    fun y _ ↦ (hphi_x_cont y).lowerSemicontinuous,
    hdom ▸ isClosed_univ,
    fun _ _ _ ↦ EReal.coe_ne_top _,
    fun x _ ↦ hphi_y_conc x,
    fun x _ y ↦ (bilinearPhi_hasGradientAt_y x y).differentiableAt,
    ?_⟩
  intro x x' _ _ y y' _ _
  simp [gradYPhi_bilinearPhi]

/-! ### 2. Identification of general OGAProx iterates and ergodic averages with Section 2 -/

private lemma ogaProxIter_and_prev_bilinear_eq (x0 y0 : ℝ) {σ τ : ℕ → ℝ} (θ : ℕ → ℝ)
    (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) (k : ℕ) :
    ogaProxIter bilinearPhi bilinearRegG σ τ θ x0 y0 k = bilinearOGAProxIter x0 y0 σ τ θ k ∧
      prevIdx (ogaProxX bilinearPhi bilinearRegG σ τ θ x0 y0) k =
        bilinearPrev (fun i ↦ (bilinearOGAProxIter x0 y0 σ τ θ i).1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hxk :
        ogaProxX bilinearPhi bilinearRegG σ τ θ x0 y0 k =
          (bilinearOGAProxIter x0 y0 σ τ θ k).1 := congrArg Prod.fst ih.1
    have hyk :
        ogaProxY bilinearPhi bilinearRegG σ τ θ x0 y0 k =
          (bilinearOGAProxIter x0 y0 σ τ θ k).2 := congrArg Prod.snd ih.1
    have hy_next :
        ogaProxY bilinearPhi bilinearRegG σ τ θ x0 y0 (k + 1) =
          (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).2 := by
      rw [ogaProxY_succ_of_nonneg bilinearPhi bilinearRegG τ θ x0 y0 (hσ k).le,
        show TauCeti.proximalMap bilinearRegG = TauCeti.proximalMap (0 : ℝ → EReal) from rfl,
        proximalMap_zero_ereal (hσ k), gradYPhi_bilinearPhi, gradYPhi_bilinearPhi,
        hxk, hyk, ih.2]
      simp only [smul_eq_mul]
      rw [← bilinearOGAProxIter_succ_snd]
    have hx_next :
        ogaProxX bilinearPhi bilinearRegG σ τ θ x0 y0 (k + 1) =
          (bilinearOGAProxIter x0 y0 σ τ θ (k + 1)).1 := by
      rw [ogaProxX_succ_of_nonneg bilinearPhi bilinearRegG σ θ x0 y0 (hτ k).le]
      simp only [saddleObj_bilinearPhi_eq, hy_next]
      rw [proximalMap_bilinearObj_fst (hτ k), hxk, ← bilinearOGAProxIter_succ_fst]
    exact ⟨by rw [ogaProxIter_eq_mk]; exact Prod.ext hx_next hy_next,
      by rw [prevIdx_succ, bilinearPrev_succ]; exact hxk⟩

/-- For positive step-size sequences `σ` and `τ`, the Hilbert-space OGAProx iterate sequence
`ogaProxIter bilinearPhi bilinearRegG σ τ θ x0 y0 k` coincides with `bilinearOGAProxIter`
for every `k : ℕ`. -/
theorem ogaProxIter_bilinear_eq (x0 y0 : ℝ) {σ τ : ℕ → ℝ} (θ : ℕ → ℝ)
    (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) (k : ℕ) :
    ogaProxIter bilinearPhi bilinearRegG σ τ θ x0 y0 k = bilinearOGAProxIter x0 y0 σ τ θ k :=
  (ogaProxIter_and_prev_bilinear_eq x0 y0 θ hσ hτ k).1

/-- Primal coordinate identification `ogaProxX bilinearPhi bilinearRegG σ τ θ x0 y0 k =
(bilinearOGAProxIter x0 y0 σ τ θ k).1` under positive step sizes. -/
theorem ogaProxX_bilinear_eq (x0 y0 : ℝ) {σ τ : ℕ → ℝ} (θ : ℕ → ℝ)
    (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) (k : ℕ) :
    ogaProxX bilinearPhi bilinearRegG σ τ θ x0 y0 k = (bilinearOGAProxIter x0 y0 σ τ θ k).1 :=
  congrArg Prod.fst (ogaProxIter_bilinear_eq x0 y0 θ hσ hτ k)

/-- Dual coordinate identification `ogaProxY bilinearPhi bilinearRegG σ τ θ x0 y0 k =
(bilinearOGAProxIter x0 y0 σ τ θ k).2` under positive step sizes. -/
theorem ogaProxY_bilinear_eq (x0 y0 : ℝ) {σ τ : ℕ → ℝ} (θ : ℕ → ℝ)
    (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) (k : ℕ) :
    ogaProxY bilinearPhi bilinearRegG σ τ θ x0 y0 k = (bilinearOGAProxIter x0 y0 σ τ θ k).2 :=
  congrArg Prod.snd (ogaProxIter_bilinear_eq x0 y0 θ hσ hτ k)

/-- Identification of weighted ergodic averages `ergodicAvg` of `ogaProxX` and `ogaProxY` with
`bilinearErgodicX` and `bilinearErgodicY` for all `0 < k` under positive step sizes. -/
theorem ergodicAvg_bilinear_eq (x0 y0 : ℝ) {σ τ : ℕ → ℝ} (θ t : ℕ → ℝ)
    (hσ : ∀ k, 0 < σ k) (hτ : ∀ k, 0 < τ k) {k : ℕ} (hk : 0 < k) :
    ergodicAvg t (ogaProxX bilinearPhi bilinearRegG σ τ θ x0 y0) k =
        bilinearErgodicX x0 y0 σ τ θ t k ∧
      ergodicAvg t (ogaProxY bilinearPhi bilinearRegG σ τ θ x0 y0) k =
        bilinearErgodicY x0 y0 σ τ θ t k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  refine ⟨?_, ?_⟩
  · simp only [ergodicAvg_def, bilinearErgodicX_apply, scalarErgodicAvg_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ogaProxX_bilinear_eq x0 y0 θ hσ hτ (j + 1)]
  · simp only [ergodicAvg_def, bilinearErgodicY_apply, scalarErgodicAvg_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ogaProxY_bilinear_eq x0 y0 θ hσ hτ (j + 1)]

/-! ### 3. Instantiation of Section 3 convergence and Section 2 counterexample -/

/-- For any positive constant step sizes `0 < τ` and `0 < σ` with `τ * σ < 1`, choosing
`cAlpha = (1 + (τ * σ)⁻¹) / 2 > 1` yields admissible convex–concave schedule parameters
`IsOGAProxScheduleParams 0 1 0 cAlpha τ σ`. -/
theorem exists_scheduleParams_bilinear_of_mul_lt_one {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1) :
    ∃ cAlpha : ℝ, 1 < cAlpha ∧ IsOGAProxScheduleParams 0 1 0 cAlpha τ σ := by
  have hτσ_pos : 0 < τ * σ := mul_pos hτ hσ
  have hinv : 1 < (τ * σ)⁻¹ := (one_lt_inv₀ hτσ_pos).2 hτσ
  have hτσ_ne : τ * σ ≠ 0 := hτσ_pos.ne'
  have hprod : ((1 + (τ * σ)⁻¹) / 2 * 1 * τ + 2 * 0) * σ = (τ * σ + 1) / 2 := by
    field_simp; ring
  refine ⟨(1 + (τ * σ)⁻¹) / 2, by linarith, ?_⟩
  rw [isOGAProxScheduleParams_def]
  exact ⟨le_rfl, zero_le_one, by linarith, le_rfl, hτ, hσ, by linarith⟩

/-- Direct instantiation of `theorem_convexconcave` on `(bilinearPhi, bilinearRegG)` starting
from `(1, 1)` under `0 < τ`, `0 < σ`, and `τ * σ < 1`. -/
theorem example_counterexample_ii_ogaProx_convergence {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hτσ : τ * σ < 1) :
    let xHat := ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
      (ogaProxX bilinearPhi bilinearRegG (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) 1 1);
    let yHat := ergodicAvg (fun _ : ℕ ↦ (1 : ℝ))
      (ogaProxY bilinearPhi bilinearRegG (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) 1 1);
    Bornology.IsBounded
        (Set.range (ogaProxIter bilinearPhi bilinearRegG (fun _ ↦ σ) (fun _ ↦ τ) (fun _ ↦ 1) 1 1)) ∧
    Bornology.IsBounded (Set.range (fun k : ℕ ↦ (xHat (k + 1), yHat (k + 1)))) ∧
    (∀ {k : ℕ}, 0 < k →
      -(1 / (k : ℝ)) * ((1 / (2 * τ)) * ‖xHat k - 1‖ ^ 2 + (1 / (2 * σ)) * ‖(0 : ℝ) - 1‖ ^ 2) ≤
        (saddleObj bilinearPhi bilinearRegG (xHat k) (yHat k)).toReal -
          (saddleObj bilinearPhi bilinearRegG 0 0).toReal ∧
      (saddleObj bilinearPhi bilinearRegG (xHat k) (yHat k)).toReal -
          (saddleObj bilinearPhi bilinearRegG 0 0).toReal ≤
        (1 / (k : ℝ)) * ((1 / (2 * τ)) * ‖(0 : ℝ) - 1‖ ^ 2 + (1 / (2 * σ)) * ‖yHat k - 1‖ ^ 2)) ∧
    ((fun k : ℕ ↦ (saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1))).toReal -
      (saddleObj bilinearPhi bilinearRegG 0 0).toReal) =O[atTop]
        (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ))) ∧
    Tendsto (fun k : ℕ ↦ (saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1))).toReal)
      atTop (𝓝 (saddleObj bilinearPhi bilinearRegG 0 0).toReal) ∧
    Tendsto (fun k : ℕ ↦ saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1)))
      atTop (𝓝 (saddleObj bilinearPhi bilinearRegG 0 0)) := by
  obtain ⟨cAlpha, -, hp⟩ := exists_scheduleParams_bilinear_of_mul_lt_one hτ hσ hτσ
  exact theorem_convexconcave bilinearPhi_isOGAProxCoupling hp isSaddlePointOn_bilinearPhi_zero
    ⟨0, EReal.coe_ne_top _⟩ (EReal.coe_ne_top 0)

/-- Full Hilbert-space formulation of Example 2.1(iii):
for `ε ∈ (0, 6 / (2 * π^2))` and `t0 > 0`, the general iteration
`ogaProxIter bilinearPhi bilinearRegG` from `(1, 1)` with `σ_k = ε`,
`τ_k = counterexampleAssump2Tau ε k`, `θ_k = ε`, and `t_k = t0` satisfies Assumption 1, the
global saddle-point condition at `(0, 0)`, domain membership at `(1, 1)`, strict step-size
positivity `σ_k, τ_k > 0` with `θ_k ∈ (0, 1]`, and convergence of the ergodic minimax gap to
`0`, while the ergodic objective values stay strictly above `(1 - ε^2) / 2 > 0` and fail to
converge to `saddleObj bilinearPhi bilinearRegG 0 0` in both `ℝ` and `EReal`. -/
theorem example_counterexample_assump2_ogaProx {ε t0 : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (6 / (2 * Real.pi ^ 2))) (ht0 : 0 < t0) :
    let σ : ℕ → ℝ := fun _ ↦ ε
    let τ : ℕ → ℝ := counterexampleAssump2Tau ε
    let θ : ℕ → ℝ := fun _ ↦ ε
    let t : ℕ → ℝ := fun _ ↦ t0
    let xHat := ergodicAvg t (ogaProxX bilinearPhi bilinearRegG σ τ θ 1 1)
    let yHat := ergodicAvg t (ogaProxY bilinearPhi bilinearRegG σ τ θ 1 1)
    IsOGAProxCoupling bilinearPhi bilinearRegG 0 1 0 ∧
      IsSaddlePointOn Set.univ Set.univ (saddleObj bilinearPhi bilinearRegG) 0 0 ∧
      ((1 : ℝ) ∈ domPhiProj bilinearPhi ∧ bilinearRegG 1 ≠ ⊤) ∧
      (∀ k : ℕ, 0 < σ k ∧ 0 < τ k ∧ θ k ∈ Set.Ioc 0 1) ∧
      Tendsto (fun k : ℕ ↦
        (saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) 0).toReal -
          (saddleObj bilinearPhi bilinearRegG 0 (yHat (k + 1))).toReal)
        atTop (𝓝 (saddleObj bilinearPhi bilinearRegG 0 0).toReal) ∧
      (∀ k : ℕ,
        (1 - ε ^ 2) / 2 <
          (saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1))).toReal ∧
          0 < (1 - ε ^ 2) / 2) ∧
      ¬ Tendsto (fun k : ℕ ↦
        (saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1))).toReal)
        atTop (𝓝 (saddleObj bilinearPhi bilinearRegG 0 0).toReal) ∧
      ¬ Tendsto (fun k : ℕ ↦
        saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1)))
        atTop (𝓝 (saddleObj bilinearPhi bilinearRegG 0 0)) := by
  intro σ τ θ t xHat yHat
  have hσ_pos : ∀ k : ℕ, 0 < σ k := fun _ ↦ hε.1
  have hτ_pos : ∀ k : ℕ, 0 < τ k := fun k ↦ counterexampleAssump2Tau_pos hε k
  have hε_le : ε ≤ 1 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpi2 : 6 < 2 * Real.pi ^ 2 := by nlinarith
    exact (hε.2.trans ((div_lt_one (by positivity)).2 hpi2)).le
  have hxHat_eq (k : ℕ) : xHat (k + 1) = bilinearErgodicX 1 1 σ τ θ t (k + 1) :=
    (ergodicAvg_bilinear_eq 1 1 θ t hσ_pos hτ_pos (Nat.succ_pos k)).1
  have hyHat_eq (k : ℕ) : yHat (k + 1) = bilinearErgodicY 1 1 σ τ θ t (k + 1) :=
    (ergodicAvg_bilinear_eq 1 1 θ t hσ_pos hτ_pos (Nat.succ_pos k)).2
  have hgap_tendsto : Tendsto (fun k : ℕ ↦
      (saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) 0).toReal -
        (saddleObj bilinearPhi bilinearRegG 0 (yHat (k + 1))).toReal)
      atTop (𝓝 (saddleObj bilinearPhi bilinearRegG 0 0).toReal) := by
    simp only [saddleObj_bilinearPhi_eq, EReal.toReal_coe, hxHat_eq, hyHat_eq]
    exact example_counterexample_minimax_gap_tendsto σ τ θ t0
  have herg_gt : ∀ k : ℕ,
      (1 - ε ^ 2) / 2 < (saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1))).toReal ∧
        0 < (1 - ε ^ 2) / 2 := fun k ↦ by
    obtain ⟨hval, hgt, hpos⟩ := example_counterexample_assump2_ergodic_gt hε ht0 (Nat.succ_pos k)
    rw [saddleObj_bilinearPhi_eq, EReal.toReal_coe, hxHat_eq, hyHat_eq]
    exact ⟨hval ▸ hgt, hpos⟩
  have hnot_real : ¬ Tendsto (fun k : ℕ ↦
      (saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1))).toReal)
      atTop (𝓝 (saddleObj bilinearPhi bilinearRegG 0 0).toReal) := by
    simp only [saddleObj_bilinearPhi_eq, EReal.toReal_coe, hxHat_eq, hyHat_eq]
    exact (example_counterexample_assump2_not_tendsto hε ht0).2
  have hnot_ereal : ¬ Tendsto (fun k : ℕ ↦
      saddleObj bilinearPhi bilinearRegG (xHat (k + 1)) (yHat (k + 1)))
      atTop (𝓝 (saddleObj bilinearPhi bilinearRegG 0 0)) := by
    intro hlim
    have hlt0 : saddleObj bilinearPhi bilinearRegG 0 0 < (((1 - ε ^ 2) / 2 : ℝ) : EReal) := by
      rw [saddleObj_bilinearPhi_eq, bilinearObj_apply, mul_zero]
      exact EReal.coe_lt_coe_iff.2 (herg_gt 0).2
    obtain ⟨k, hk⟩ := (hlim.eventually (Iio_mem_nhds hlt0)).exists
    rw [saddleObj_bilinearPhi_eq, EReal.coe_lt_coe_iff] at hk
    have hk_gt := (herg_gt k).1
    rw [saddleObj_bilinearPhi_eq, EReal.toReal_coe] at hk_gt
    linarith [hk]
  exact ⟨bilinearPhi_isOGAProxCoupling, isSaddlePointOn_bilinearPhi_zero,
    ⟨⟨0, EReal.coe_ne_top _⟩, EReal.coe_ne_top 0⟩,
    fun k ↦ ⟨hσ_pos k, hτ_pos k, ⟨hε.1, hε_le⟩⟩,
    hgap_tendsto, herg_gt, hnot_real, hnot_ereal⟩

end Papers.arxiv_2310_20146
