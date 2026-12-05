module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes J Brust, Philip E Gill, "An
   $LDL^T$ Trust-Region Quasi-Newton Method", arXiv:2312.06884 (v1),
   https://arxiv.org/abs/2312.06884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Moré–Sorensen Trust-Region Optimality, Cauchy Decrease, and Secular Newton Iteration

Formalization of Section 2.2 of Johannes J. Brust and Philip E. Gill,
*"An $LDL^T$ Trust-Region Quasi-Newton Method"*, `arXiv:2312.06884v1`, under standard Lean axioms.

## Main declarations

- **Global optimality & uniqueness**: `isMinOn_trQuadModel_of_isTrBallKKT_posSemidef`,
  `trQuadModel_lt_of_isTrBallKKT_shifted_posDef`, `unique_isMinOn_trQuadModel_of_shifted_posDef`,
  `isMinOn_trQuadModel_iff_exists_isTrBallKKT_posSemidef`,
  `exists_isTrBallKKT_posSemidef_of_isHermitian`.
- **Cauchy decrease**: `trPredDec_ge_cauchy_of_isMinOn_trQuadModel`,
  `trPredDec_ge_cauchy_of_isTrBallKKT`.
- **Secular equation & Algorithm 1**: `msStep`, `msSecular`, `shifted_mulVec_msStep`,
  `msStep_eq_of_shifted_mulVec`, `isTrBallKKT_msStep`, `isMinOn_trQuadModel_msStep`,
  `msSecular_eq_zero_iff`, `hasDerivAt_msStep`, `dotProduct_msStep_deriv_eq_neg_norm_sq`,
  `dotProduct_msStep_deriv_neg`, `hasDerivAt_msSecular`, `msNewtonStep_eq`,
  `moreSorensenAlg1Step`, `moreSorensenAlg1StepR`, `moreSorensenAlg1Iter`,
  `moreSorensenAlg1StepR_eq_moreSorensenAlg1Step`, `moreSorensenAlg1StepR_eq_newton`,
  `moreSorensenAlg1Step_eq_self_of_norm_eq`, `moreSorensen_indefinite_fin_two_example`.

## Source correspondence

- `article.tex` (`arXiv:2312.06884v1`), Section 2.2
  (`\label{eq:shift}`, lines 221–248, eqs. `\label{eq:moreSorensenOpt}`, Algorithm 1).
  Formalization notes: None.
-/

public section

namespace Papers.arxiv_2312_06884

open Filter Matrix Optimization Set
open scoped RealInnerProductSpace Topology

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  refine Finset.induction_on Finset.univ ?_ fun i s hi ih ↦ ?_
  · simp only [Finset.sum_empty]; exact continuous_const
  · simp only [Finset.sum_insert hi]; exact (hf i).add ih
private lemma continuous_dot_const {X m : Type*} [TopologicalSpace X] [Fintype m]
    (c : m → ℝ) {p : X → m → ℝ} (hp : Continuous p) : Continuous (fun x ↦ dotProduct c (p x)) :=
  continuous_sum_univ fun i ↦ continuous_const.mul ((continuous_apply i).comp hp)
private lemma continuous_quadForm {X m : Type*} [TopologicalSpace X] [Fintype m]
    (B : Matrix m m ℝ) {p : X → m → ℝ} (hp : Continuous p) :
    Continuous (fun x ↦ dotProduct (p x) (B *ᵥ p x)) :=
  continuous_sum_univ fun i ↦ ((continuous_apply i).comp hp).mul
    (continuous_sum_univ fun j ↦ continuous_const.mul ((continuous_apply j).comp hp))
private lemma norm_toLp_two_sq {m : Type*} [Fintype m] (z : m → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = dotProduct z z := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, pow_two]
private lemma norm_toLp_two_eq_sqrt {m : Type*} [Fintype m] (z : m → ℝ) :
    ‖WithLp.toLp 2 z‖ = Real.sqrt (dotProduct z z) := by
  rw [← norm_toLp_two_sq, Real.sqrt_sq (norm_nonneg _)]
private lemma norm_toLp_two_pos_of_ne_zero {m : Type*} [Fintype m] {z : m → ℝ} (hz : z ≠ 0) :
    0 < ‖WithLp.toLp 2 z‖ :=
  lt_of_le_of_ne (norm_nonneg _) fun h ↦
    hz (by simpa using congrArg WithLp.ofLp (norm_eq_zero.mp h.symm))
private lemma dotProduct_self_pos_of_ne_zero {m : Type*} [Fintype m] {z : m → ℝ} (hz : z ≠ 0) :
    0 < dotProduct z z := by
  rw [← norm_toLp_two_sq]; exact sq_pos_of_pos (norm_toLp_two_pos_of_ne_zero hz)
private lemma eq_zero_of_dotProduct_self_eq_zero {m : Type*} [Fintype m] {z : m → ℝ}
    (hz : dotProduct z z = 0) : z = 0 := by
  by_contra hne; exact (ne_of_gt (dotProduct_self_pos_of_ne_zero hne)) hz
private lemma isHermitian_shifted {m : Type*} [DecidableEq m] {B : Matrix m m ℝ}
    (hB : B.IsHermitian) (σ : ℝ) : (B + σ • (1 : Matrix m m ℝ)).IsHermitian := by
  have hBt : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hB
  simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hBt]
private lemma isUnit_of_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos))
private lemma rt_mulVec_inv_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {B R : Matrix m m ℝ} {σ : ℝ} (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef)
    (hchol : Rᵀ * R = B + σ • (1 : Matrix m m ℝ)) (s : m → ℝ) : Rᵀ *ᵥ ((Rᵀ)⁻¹ *ᵥ s) = s := by
  have hunitR : IsUnit Rᵀ := isUnit_of_mul_isUnit_left (hchol.symm ▸ isUnit_of_posDef hpos)
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv Rᵀ ((Matrix.isUnit_iff_isUnit_det Rᵀ).mp hunitR),
    one_mulVec]
private lemma linear_eq_zero_and_quad_nonneg {a b δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, |t| ≤ δ → 0 ≤ a * t + (1 / 2) * b * t ^ 2) : a = 0 ∧ 0 ≤ b := by
  have hb : 0 ≤ b := by
    have h1 := h δ (by rw [abs_of_pos hδ])
    have h2 := h (-δ) (by rw [abs_neg, abs_of_pos hδ])
    nlinarith [sq_pos_of_pos hδ]
  refine ⟨?_, hb⟩; by_contra ha_ne
  have hM_pos : 0 < b + 1 := by linarith
  set ε := min δ (|a| / (b + 1))
  have hε_pos : 0 < ε := lt_min hδ (div_pos (abs_pos.mpr ha_ne) hM_pos)
  have hε_le_δ : ε ≤ δ := min_le_left _ _
  have hε_bound : ε * (b + 1) ≤ |a| := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  have hpos_t := h ε (by rw [abs_of_pos hε_pos]; exact hε_le_δ)
  have hneg_t := h (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact hε_le_δ)
  rcases le_or_gt 0 a with ha0 | ha0
  · have habs : |a| = a := abs_of_nonneg ha0; nlinarith [sq_pos_of_pos hε_pos]
  · have habs : |a| = -a := abs_of_neg ha0; nlinarith [sq_pos_of_pos hε_pos]
private lemma hasDerivAt_one_div_norm_toLp_two {m : Type*} [Fintype m] {f : ℝ → m → ℝ}
    {f' : m → ℝ} {σ : ℝ} (hf : HasDerivAt f f' σ) (hf0 : f σ ≠ 0) :
    HasDerivAt (fun t ↦ 1 / ‖WithLp.toLp 2 (f t)‖)
      (-(dotProduct f' (f σ)) / ‖WithLp.toLp 2 (f σ)‖ ^ 3) σ := by
  have hpi := hasDerivAt_pi.mp hf
  have hsum : HasDerivAt (fun t ↦ dotProduct (f t) (f t)) (2 * dotProduct f' (f σ)) σ :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hpi i).mul (hpi i)).congr_deriv <| by
      simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot_ne : dotProduct (f σ) (f σ) ≠ 0 := ne_of_gt (dotProduct_self_pos_of_ne_zero hf0)
  have hn : ‖WithLp.toLp 2 (f σ)‖ ≠ 0 := (norm_toLp_two_pos_of_ne_zero hf0).ne'
  have hnorm : HasDerivAt (fun t ↦ ‖WithLp.toLp 2 (f t)‖)
      (dotProduct f' (f σ) / ‖WithLp.toLp 2 (f σ)‖) σ := by
    rw [show (fun t ↦ ‖WithLp.toLp 2 (f t)‖) = Real.sqrt ∘ fun t ↦ dotProduct (f t) (f t) from
      funext fun t ↦ norm_toLp_two_eq_sqrt (f t)]
    convert (Real.hasDerivAt_sqrt hdot_ne).comp σ hsum using 1
    rw [← norm_toLp_two_eq_sqrt]; field_simp [hn]
  rw [show (fun t ↦ 1 / ‖WithLp.toLp 2 (f t)‖) = fun t ↦ (‖WithLp.toLp 2 (f t)‖)⁻¹ from
    funext fun _ ↦ one_div _]
  convert hnorm.inv hn using 1; field_simp [hn]
private lemma boundary_radial_nonpos {m : Type*} [Fintype m] {B : Matrix m m ℝ}
    (hB : B.IsHermitian) (g : m → ℝ) {Δ : ℝ} {sStar : m → ℝ} (heq : ‖WithLp.toLp 2 sStar‖ = Δ)
    (hmin : IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar) :
    dotProduct (B *ᵥ sStar + g) sStar ≤ 0 := by
  by_contra hpos; push Not at hpos
  set r := B *ᵥ sStar + g; set q := dotProduct sStar (B *ᵥ sStar)
  have hM_pos : 0 < |q| + 1 := by positivity
  set θ := min 1 (dotProduct r sStar / (|q| + 1))
  have hθ_pos : 0 < θ := lt_min zero_lt_one (div_pos hpos hM_pos)
  have hθ_le_one : θ ≤ 1 := min_le_left _ _
  have hθ_bound : θ * (|q| + 1) ≤ dotProduct r sStar := (le_div_iff₀ hM_pos).mp (min_le_right _ _)
  have hfeas : ‖WithLp.toLp 2 ((1 - θ) • sStar)‖ ≤ Δ := by
    change ‖(1 - θ) • WithLp.toLp 2 sStar‖ ≤ Δ
    rw [norm_smul, Real.norm_eq_abs, heq, abs_of_nonneg (sub_nonneg.mpr hθ_le_one)]
    have hΔ_nn : 0 ≤ Δ := heq ▸ norm_nonneg _; nlinarith
  have hge := sub_nonneg.mpr (isMinOn_iff.mp hmin _ hfeas)
  have hdiff_vec : (1 - θ) • sStar - sStar = (-θ) • sStar := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [trQuadModel_sub_eq_of_isHermitian hB g sStar ((1 - θ) • sStar), hdiff_vec,
    dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul] at hge
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self q) (sq_nonneg θ)]
private lemma boundary_orthog_nonneg {m : Type*} [Fintype m] {B : Matrix m m ℝ}
    (hB : B.IsHermitian) (g : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {sStar v : m → ℝ}
    (heq : ‖WithLp.toLp 2 sStar‖ = Δ)
    (hmin : IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar)
    (horth : dotProduct sStar v = 0) : 0 ≤ dotProduct (B *ᵥ sStar + g) v := by
  set r := B *ᵥ sStar + g; set c := dotProduct v v / Δ ^ 2
  have hc_nn : 0 ≤ c := div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) (sq_nonneg Δ)
  have hs_sq : dotProduct sStar sStar = Δ ^ 2 := by rw [← norm_toLp_two_sq, heq]
  have hv_sq : dotProduct v v = c * Δ ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hΔ.ne')).symm
  let p : ℝ → m → ℝ := fun t ↦ v - (c * t) • sStar
  let η : ℝ → ℝ := fun t ↦ 2 * t / (1 + c * t ^ 2)
  let w : ℝ → m → ℝ := fun t ↦ sStar + η t • p t
  have hden_pos : ∀ t : ℝ, 0 < 1 + c * t ^ 2 := fun t ↦ by nlinarith [sq_nonneg t]
  have hw_feas : ∀ t : ℝ, ‖WithLp.toLp 2 (w t)‖ ≤ Δ := fun t ↦ by
    have hsp : dotProduct sStar (p t) = -c * t * Δ ^ 2 := by
      simp only [p, dotProduct_sub, dotProduct_smul, smul_eq_mul, horth, hs_sq]; ring
    have hpp : dotProduct (p t) (p t) = c * Δ ^ 2 * (1 + c * t ^ 2) := by
      simp only [p, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, horth, dotProduct_comm v sStar, hs_sq, hv_sq]; ring
    have hww : dotProduct (w t) (w t) = Δ ^ 2 := by
      simp only [w, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hs_sq, hsp, dotProduct_comm (p t) sStar, hpp]
      dsimp only [η]; have hne := (hden_pos t).ne'; field_simp [hne]; ring
    rw [norm_toLp_two_eq_sqrt, hww, Real.sqrt_sq hΔ.le]
  let F : ℝ → ℝ := fun t ↦ dotProduct r (p t) + (1 / 2) * η t * dotProduct (p t) (B *ᵥ p t)
  have hF_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ F t := fun t (ht : 0 < t) ↦ by
    have hge := sub_nonneg.mpr (isMinOn_iff.mp hmin _ (hw_feas t))
    rw [trQuadModel_sub_eq_of_isHermitian hB g sStar (w t), add_sub_cancel_left, dotProduct_smul,
      smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at hge
    have hη_pos : 0 < η t := div_pos (by linarith) (hden_pos t)
    exact nonneg_of_mul_nonneg_right (by dsimp only [F]; linarith) hη_pos
  have hp_cont : Continuous p := continuous_const.sub
    ((continuous_const.mul continuous_id).smul continuous_const)
  have hη_cont : ContinuousAt η 0 := (continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2))) (by norm_num)
  have hF_cont : ContinuousAt F 0 := (continuous_dot_const r hp_cont).continuousAt.add
    ((continuousAt_const.mul hη_cont).mul (continuous_quadForm B hp_cont).continuousAt)
  rw [show dotProduct r v = F 0 by simp [F, p, η]]
  exact ge_of_tendsto (hF_cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hF_nonneg))

private lemma exists_isMinOn_ball {m : Type*} [Fintype m]
    (B : Matrix m m ℝ) (g : m → ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ sStar : m → ℝ, ‖WithLp.toLp 2 sStar‖ ≤ Δ ∧
      IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar := by
  let K : Set (EuclideanSpace ℝ m) := Metric.closedBall 0 Δ
  let q : EuclideanSpace ℝ m → ℝ := fun x ↦ trQuadModel B g x.ofLp
  have hofLp : Continuous (fun x : EuclideanSpace ℝ m ↦ x.ofLp) := PiLp.continuous_ofLp 2 _
  have hq_cont : Continuous q := by
    rw [show q = fun x ↦ dotProduct g x.ofLp + (1 / 2) * dotProduct x.ofLp (B *ᵥ x.ofLp) from
      funext fun x ↦ trQuadModel_def B g x.ofLp]
    exact (continuous_dot_const g hofLp).add (continuous_const.mul (continuous_quadForm B hofLp))
  obtain ⟨xStar, hx_mem, hx_min⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ m) Δ).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hΔ⟩ hq_cont.continuousOn
  refine ⟨xStar.ofLp, by simpa [K, mem_closedBall_zero_iff] using hx_mem, isMinOn_iff.mpr ?_⟩
  exact fun w hw ↦ isMinOn_iff.mp hx_min (WithLp.toLp 2 w)
    (by simpa [K, mem_closedBall_zero_iff] using hw)

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Sufficiency of the Moré–Sorensen optimality conditions for arbitrary symmetric `B`: if
`IsTrBallKKT B g Δ sStar σStar` and `(B + σStar • 1).PosSemidef`, then `sStar` globally minimizes
`trQuadModel B g` over `{w | ‖w‖₂ ≤ Δ}`. -/
theorem isMinOn_trQuadModel_of_isTrBallKKT_posSemidef {B : Matrix m m ℝ} (hB : B.IsHermitian)
    {g : m → ℝ} {Δ : ℝ} {sStar : m → ℝ} {σStar : ℝ} (hKKT : IsTrBallKKT B g Δ sStar σStar)
    (hpsd : (B + σStar • (1 : Matrix m m ℝ)).PosSemidef) :
    IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar := by
  rw [isMinOn_iff]; intro w (hw : ‖WithLp.toLp 2 w‖ ≤ Δ)
  have hdiff := trQuadModel_sub_eq_of_isTrBallKKT hB hKKT w
  have hquad : 0 ≤ dotProduct (w - sStar) ((B + σStar • (1 : Matrix m m ℝ)) *ᵥ (w - sStar)) := by
    simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (w - sStar)
  have hsq := sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 w)]) hw
  linarith [mul_nonneg (div_nonneg hKKT.lam_nonneg zero_le_two) (sub_nonneg.mpr hsq)]

/-- Strict global optimality when `B + σStar • 1` is positive definite: every feasible `w ≠ sStar`
satisfies `trQuadModel B g sStar < trQuadModel B g w`. -/
theorem trQuadModel_lt_of_isTrBallKKT_shifted_posDef {B : Matrix m m ℝ} (hB : B.IsHermitian)
    {g : m → ℝ} {Δ : ℝ} {sStar w : m → ℝ} {σStar : ℝ} (hKKT : IsTrBallKKT B g Δ sStar σStar)
    (hpd : (B + σStar • (1 : Matrix m m ℝ)).PosDef)
    (hw : ‖WithLp.toLp 2 w‖ ≤ Δ) (hne : w ≠ sStar) :
    trQuadModel B g sStar < trQuadModel B g w := by
  have hdiff := trQuadModel_sub_eq_of_isTrBallKKT hB hKKT w
  have hquad : 0 < dotProduct (w - sStar) ((B + σStar • (1 : Matrix m m ℝ)) *ᵥ (w - sStar)) := by
    simpa [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hsq := sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 w)]) hw
  linarith [mul_nonneg (div_nonneg hKKT.lam_nonneg zero_le_two) (sub_nonneg.mpr hsq)]

/-- Uniqueness of the global trust-region minimizer when `B + σStar • 1` is positive definite. -/
theorem unique_isMinOn_trQuadModel_of_shifted_posDef {B : Matrix m m ℝ} (hB : B.IsHermitian)
    {g : m → ℝ} {Δ : ℝ} {sStar w : m → ℝ} {σStar : ℝ} (hKKT : IsTrBallKKT B g Δ sStar σStar)
    (hpd : (B + σStar • (1 : Matrix m m ℝ)).PosDef) (hw_norm : ‖WithLp.toLp 2 w‖ ≤ Δ)
    (hw_min : IsMinOn (trQuadModel B g) {z | ‖WithLp.toLp 2 z‖ ≤ Δ} w) : w = sStar := by
  by_contra hne
  linarith [isMinOn_iff.mp hw_min _ hKKT.norm_le,
    trQuadModel_lt_of_isTrBallKKT_shifted_posDef hB hKKT hpd hw_norm hne]

private lemma exists_kkt_posSemidef_of_isMinOn_lt {B : Matrix m m ℝ} (hB : B.IsHermitian)
    (g : m → ℝ) {Δ : ℝ} {sStar : m → ℝ} (hlt : ‖WithLp.toLp 2 sStar‖ < Δ)
    (hmin : IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar) :
    IsTrBallKKT B g Δ sStar 0 ∧ (B + (0 : ℝ) • (1 : Matrix m m ℝ)).PosSemidef := by
  have hpert : ∀ v : m → ℝ,
      dotProduct (B *ᵥ sStar + g) v = 0 ∧ 0 ≤ dotProduct v (B *ᵥ v) := fun v ↦ by
    have hden_pos : 0 < ‖WithLp.toLp 2 v‖ + 1 := by positivity
    set δ := (Δ - ‖WithLp.toLp 2 sStar‖) / (‖WithLp.toLp 2 v‖ + 1)
    refine linear_eq_zero_and_quad_nonneg (div_pos (sub_pos.mpr hlt) hden_pos) fun t ht ↦ ?_
    have hfeas : ‖WithLp.toLp 2 (sStar + t • v)‖ ≤ Δ := by
      have htri : ‖WithLp.toLp 2 sStar + t • WithLp.toLp 2 v‖ ≤
          ‖WithLp.toLp 2 sStar‖ + |t| * ‖WithLp.toLp 2 v‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using
          norm_add_le (WithLp.toLp 2 sStar) (t • WithLp.toLp 2 v)
      have hmul := (mul_le_mul_of_nonneg_left
          (show ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 v‖ + 1 by linarith) (abs_nonneg t)).trans
        (mul_le_mul_of_nonneg_right ht hden_pos.le)
      have hcancel : δ * (‖WithLp.toLp 2 v‖ + 1) = Δ - ‖WithLp.toLp 2 sStar‖ :=
        div_mul_cancel₀ _ hden_pos.ne'
      change ‖WithLp.toLp 2 sStar + t • WithLp.toLp 2 v‖ ≤ Δ; linarith
    have hge := sub_nonneg.mpr (isMinOn_iff.mp hmin _ hfeas)
    rw [trQuadModel_sub_eq_of_isHermitian hB g sStar (sStar + t • v), add_sub_cancel_left,
      dotProduct_smul, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul] at hge
    linarith
  have hgrad_zero := eq_zero_of_dotProduct_self_eq_zero (hpert (B *ᵥ sStar + g)).1
  have hstat : (B + (0 : ℝ) • (1 : Matrix m m ℝ)) *ᵥ sStar = -g := by
    rw [zero_smul, add_zero]; ext i
    have hi := congrFun hgrad_zero i
    simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢; linarith
  refine ⟨⟨le_rfl, hstat, hlt.le, by simp⟩, ?_⟩
  rw [zero_smul, add_zero]
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hB fun x ↦ by
    simpa [star_trivial] using (hpert x).2

private lemma boundary_shifted_posSemidef {B : Matrix m m ℝ} (hB : B.IsHermitian)
    {g : m → ℝ} {Δ : ℝ} (hΔ : 0 < Δ) {sStar : m → ℝ} {σStar : ℝ}
    (heq : ‖WithLp.toLp 2 sStar‖ = Δ)
    (hmin : IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar)
    (hKKT : IsTrBallKKT B g Δ sStar σStar) :
    (B + σStar • (1 : Matrix m m ℝ)).PosSemidef := by
  set A := B + σStar • (1 : Matrix m m ℝ)
  have hs_sq : dotProduct sStar sStar = Δ ^ 2 := by rw [← norm_toLp_two_sq, heq]
  have hsphere : ∀ w : m → ℝ, dotProduct w w = Δ ^ 2 →
      0 ≤ dotProduct (w - sStar) (A *ᵥ (w - sStar)) := fun w hw_sq ↦ by
    have hw_norm : ‖WithLp.toLp 2 w‖ = Δ := by
      rw [norm_toLp_two_eq_sqrt, hw_sq, Real.sqrt_sq hΔ.le]
    have hge := sub_nonneg.mpr (isMinOn_iff.mp hmin _ hw_norm.le)
    rw [trQuadModel_sub_eq_of_isTrBallKKT hB hKKT w, hw_norm, sub_self, mul_zero, add_zero] at hge
    linarith
  have hnonorth : ∀ u : m → ℝ, dotProduct sStar u ≠ 0 → 0 ≤ dotProduct u (A *ᵥ u) := fun u hsu ↦ by
    have huu_pos := dotProduct_self_pos_of_ne_zero (z := u)
      (fun hu0 ↦ hsu (by rw [hu0, dotProduct_zero]))
    set α := 2 * dotProduct sStar u / dotProduct u u
    have hα_ne : α ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hsu) huu_pos.ne'
    let w : m → ℝ := sStar - α • u
    have hw_sq : dotProduct w w = Δ ^ 2 := by
      simp only [w, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, hs_sq, dotProduct_comm u sStar]
      dsimp only [α]; field_simp [huu_pos.ne']; ring
    have hquad := hsphere w hw_sq
    have hw_sub : w - sStar = (-α) • u := by
      ext i; simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hw_sub, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul] at hquad
    have hα2_pos : 0 < (-α) * (-α) := by
      rw [show (-α) * (-α) = α ^ 2 by ring]; exact sq_pos_of_ne_zero hα_ne
    exact nonneg_of_mul_nonneg_left (by linarith) hα2_pos
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_shifted hB σStar) fun u ↦ ?_
  rw [star_trivial]
  by_cases hsu : dotProduct sStar u ≠ 0
  · exact hnonorth u hsu
  · push Not at hsu
    let q : ℝ → m → ℝ := fun t ↦ u - t • sStar
    let G : ℝ → ℝ := fun t ↦ dotProduct (q t) (A *ᵥ q t)
    have hG_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ G t := fun t (ht : 0 < t) ↦ hnonorth (q t) (by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hsu, zero_sub, hs_sq]
      exact neg_ne_zero.mpr (mul_ne_zero ht.ne' (pow_ne_zero 2 hΔ.ne')))
    have hG_cont : Continuous G :=
      continuous_quadForm A (continuous_const.sub (continuous_id.smul continuous_const))
    rw [show dotProduct u (A *ᵥ u) = G 0 by simp [G, q]]
    exact ge_of_tendsto (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hG_nonneg))

/-- Complete Moré–Sorensen global optimality characterization for arbitrary symmetric (possibly
indefinite) `B` and `Δ > 0`: `sStar` is feasible and globally minimizes `trQuadModel B g` over
`{w | ‖w‖₂ ≤ Δ}` if and only if there exists `σStar` satisfying `IsTrBallKKT B g Δ sStar σStar`
with `(B + σStar • 1).PosSemidef`. -/
theorem isMinOn_trQuadModel_iff_exists_isTrBallKKT_posSemidef {B : Matrix m m ℝ}
    (hB : B.IsHermitian) (g : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (sStar : m → ℝ) :
    (‖WithLp.toLp 2 sStar‖ ≤ Δ ∧
      IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar) ↔
      ∃ σStar, IsTrBallKKT B g Δ sStar σStar ∧
        (B + σStar • (1 : Matrix m m ℝ)).PosSemidef := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    rcases lt_or_eq_of_le hfeas with hlt | heq
    · exact ⟨0, exists_kkt_posSemidef_of_isMinOn_lt hB g hlt hmin⟩
    · set r := B *ᵥ sStar + g; set σStar := -(dotProduct r sStar) / Δ ^ 2
      have hσ_nn := div_nonneg (neg_nonneg.mpr (boundary_radial_nonpos hB g heq hmin)) (sq_nonneg Δ)
      have horth_eq : ∀ v : m → ℝ, dotProduct sStar v = 0 → dotProduct r v = 0 := fun v hv ↦ by
        have h1 := boundary_orthog_nonneg hB g hΔ heq hmin hv
        have h2 := boundary_orthog_nonneg hB g hΔ heq hmin (by rw [dotProduct_neg, hv, neg_zero])
        rw [dotProduct_neg] at h2; linarith
      have hs_sq : dotProduct sStar sStar = Δ ^ 2 := by rw [← norm_toLp_two_sq, heq]
      have hstat_zero : r + σStar • sStar = 0 := by
        refine eq_zero_of_dotProduct_self_eq_zero ?_
        set u := r + σStar • sStar
        let v : m → ℝ := u - (dotProduct sStar u / Δ ^ 2) • sStar
        have hv_orth : dotProduct sStar v = 0 := by
          simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, hs_sq]
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hΔ.ne'), sub_self]
        have hrv : dotProduct r v = 0 := horth_eq v hv_orth
        simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hrv
        have hmul : dotProduct sStar u / Δ ^ 2 * dotProduct r sStar =
            -(σStar * dotProduct sStar u) := by
          dsimp only [σStar]; have hne := pow_ne_zero 2 hΔ.ne'; field_simp [hne]
        rw [show dotProduct u u = dotProduct (r + σStar • sStar) u from rfl,
          add_dotProduct, smul_dotProduct, smul_eq_mul]
        linarith
      have hstat : (B + σStar • (1 : Matrix m m ℝ)) *ᵥ sStar = -g := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ext i
        have hi := congrFun hstat_zero i
        simp only [r, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢; linarith
      have hKKT : IsTrBallKKT B g Δ sStar σStar :=
        ⟨hσ_nn, hstat, heq.le, by rw [heq, sub_self, mul_zero]⟩
      exact ⟨σStar, hKKT, boundary_shifted_posSemidef hB hΔ heq hmin hKKT⟩
  · rintro ⟨σStar, hKKT, hpsd⟩
    exact ⟨hKKT.norm_le, isMinOn_trQuadModel_of_isTrBallKKT_posSemidef hB hKKT hpsd⟩

/-- Unconditional existence of a Moré–Sorensen KKT pair `(sStar, σStar)` with
`(B + σStar • 1).PosSemidef` for every symmetric (possibly indefinite) `B` and `Δ > 0`. -/
theorem exists_isTrBallKKT_posSemidef_of_isHermitian {B : Matrix m m ℝ} (hB : B.IsHermitian)
    (g : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ sStar σStar, IsTrBallKKT B g Δ sStar σStar ∧
      (B + σStar • (1 : Matrix m m ℝ)).PosSemidef := by
  obtain ⟨sStar, hfeas, hmin⟩ := exists_isMinOn_ball B g hΔ.le
  obtain ⟨σStar, hKKT, hpsd⟩ :=
    (isMinOn_trQuadModel_iff_exists_isTrBallKKT_posSemidef hB g hΔ sStar).mp ⟨hfeas, hmin⟩
  exact ⟨sStar, σStar, hKKT, hpsd⟩

/-- Cauchy predicted-decrease bound for any global minimizer of `trQuadModel B g` on
`{w | ‖w‖₂ ≤ Δ}`: when `0 < Δ`, `0 < M`, and `‖B‖₂ ≤ M`,
`(1 / 2) * ‖g‖₂ * min Δ (‖g‖₂ / M) ≤ trPredDec B g sStar`. -/
theorem trPredDec_ge_cauchy_of_isMinOn_trQuadModel
    {B : Matrix m m ℝ} (g : m → ℝ) {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 < M)
    (hB_norm : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ M) {sStar : m → ℝ}
    (hmin : IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 g‖ * min Δ (‖WithLp.toLp 2 g‖ / M) ≤
      trPredDec B g sStar := by
  set gLp := WithLp.toLp 2 g
  by_cases hg : g = 0
  · subst hg
    have hle := isMinOn_iff.mp hmin 0 (by simpa using hΔ.le)
    rw [trQuadModel_zero] at hle
    simp only [gLp, WithLp.toLp_zero, norm_zero, zero_div, mul_zero, zero_mul, trPredDec_def]
    linarith
  · have hg_pos : 0 < ‖gLp‖ := norm_toLp_two_pos_of_ne_zero hg
    set t := min (Δ / ‖gLp‖) (1 / M)
    have ht_pos : 0 < t := lt_min (div_pos hΔ hg_pos) (one_div_pos.mpr hM)
    let w : m → ℝ := (-t) • g
    have hw_feas : ‖WithLp.toLp 2 w‖ ≤ Δ := by
      change ‖(-t) • gLp‖ ≤ Δ; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      exact (le_div_iff₀ hg_pos).mp (min_le_left _ _)
    have hle : trQuadModel B g sStar ≤ trQuadModel B g w := isMinOn_iff.mp hmin w hw_feas
    have hBg : dotProduct g (B *ᵥ g) ≤ M * ‖gLp‖ ^ 2 := by
      have hinner : dotProduct g (B *ᵥ g) = ⟪gLp, B.toEuclideanLin.toContinuousLinearMap gLp⟫ := by
        change dotProduct g (B *ᵥ g) = ⟪gLp, WithLp.toLp 2 (B *ᵥ g)⟫
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [hinner]
      calc ⟪gLp, B.toEuclideanLin.toContinuousLinearMap gLp⟫
          ≤ ‖gLp‖ * ‖B.toEuclideanLin.toContinuousLinearMap gLp‖ := real_inner_le_norm _ _
        _ ≤ ‖gLp‖ * (‖B.toEuclideanLin.toContinuousLinearMap‖ * ‖gLp‖) :=
            mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.le_opNorm B.toEuclideanLin.toContinuousLinearMap gLp) hg_pos.le
        _ ≤ ‖gLp‖ * (M * ‖gLp‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB_norm hg_pos.le) hg_pos.le
        _ = M * ‖gLp‖ ^ 2 := by ring
    have htM : t * M ≤ 1 := (le_div_iff₀ hM).mp (min_le_right _ _)
    have hw_mod : trQuadModel B g w ≤ -(1 / 2 : ℝ) * t * ‖gLp‖ ^ 2 := by
      rw [trQuadModel_smul B g g (-t), ← norm_toLp_two_sq g]
      change (-t) * ‖gLp‖ ^ 2 + (1 / 2) * (-t) ^ 2 * dotProduct g (B *ᵥ g) ≤
        -(1 / 2 : ℝ) * t * ‖gLp‖ ^ 2
      have hq : (-t) ^ 2 * dotProduct g (B *ᵥ g) ≤ t ^ 2 * (M * ‖gLp‖ ^ 2) := by
        rw [neg_sq]; exact mul_le_mul_of_nonneg_left hBg (sq_nonneg t)
      linarith [mul_le_mul_of_nonneg_right htM (show 0 ≤ t * ‖gLp‖ ^ 2 by positivity)]
    have hmin_eq : t * ‖gLp‖ = min Δ (‖gLp‖ / M) := by
      dsimp only [t]
      rw [min_mul_of_nonneg _ _ hg_pos.le, div_mul_cancel₀ _ hg_pos.ne', one_div_mul_eq_div]
    rw [trPredDec_def, show (1 / 2 : ℝ) * ‖gLp‖ * min Δ (‖gLp‖ / M) =
      (1 / 2 : ℝ) * t * ‖gLp‖ ^ 2 by rw [← hmin_eq]; ring]
    linarith

/-- Cauchy predicted-decrease bound for any Moré–Sorensen KKT point `(sStar, σStar)` with
`(B + σStar • 1).PosSemidef`. -/
theorem trPredDec_ge_cauchy_of_isTrBallKKT
    {B : Matrix m m ℝ} (hB : B.IsHermitian) {g : m → ℝ} {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 < M)
    (hB_norm : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ M) {sStar : m → ℝ} {σStar : ℝ}
    (hKKT : IsTrBallKKT B g Δ sStar σStar)
    (hpsd : (B + σStar • (1 : Matrix m m ℝ)).PosSemidef) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 g‖ * min Δ (‖WithLp.toLp 2 g‖ / M) ≤
      trPredDec B g sStar :=
  trPredDec_ge_cauchy_of_isMinOn_trQuadModel g hΔ hM hB_norm
    (isMinOn_trQuadModel_of_isTrBallKKT_posSemidef hB hKKT hpsd)

/-- The shifted Moré–Sorensen step `s(σ) = -((B + σ • 1)⁻¹ *ᵥ g)`. -/
noncomputable def msStep (B : Matrix m m ℝ) (g : m → ℝ) (σ : ℝ) : m → ℝ :=
  -((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ g)
lemma msStep_def (B : Matrix m m ℝ) (g : m → ℝ) (σ : ℝ) :
    msStep B g σ = -((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ g) := by rfl
@[simp, grind =] lemma msStep_zero_grad (B : Matrix m m ℝ) (σ : ℝ) : msStep B 0 σ = 0 := by
  simp [msStep]

/-- The Moré–Sorensen secular function `φ(σ) = 1 / Δ - 1 / ‖msStep B g σ‖₂`. -/
noncomputable def msSecular (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ : ℝ) : ℝ :=
  1 / Δ - 1 / ‖WithLp.toLp 2 (msStep B g σ)‖
lemma msSecular_def (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ : ℝ) :
    msSecular B g Δ σ = 1 / Δ - 1 / ‖WithLp.toLp 2 (msStep B g σ)‖ := by rfl
@[simp, grind =] lemma msSecular_zero_grad (B : Matrix m m ℝ) (Δ σ : ℝ) :
    msSecular B 0 Δ σ = 1 / Δ := by simp [msSecular]

/-- When `B + σ • 1` is positive definite, `msStep B g σ` solves `(B + σ • 1) *ᵥ s = -g`. -/
theorem shifted_mulVec_msStep {B : Matrix m m ℝ} {σ : ℝ}
    (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef) (g : m → ℝ) :
    (B + σ • (1 : Matrix m m ℝ)) *ᵥ msStep B g σ = -g := by
  have hmul := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  rw [msStep_def, mulVec_neg, mulVec_mulVec, hmul, one_mulVec]

/-- Uniqueness of the shifted solve when `B + σ • 1` is positive definite. -/
theorem msStep_eq_of_shifted_mulVec {B : Matrix m m ℝ} {g s : m → ℝ} {σ : ℝ}
    (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef)
    (hs : (B + σ • (1 : Matrix m m ℝ)) *ᵥ s = -g) : msStep B g σ = s := by
  have hmul := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hpos.det_pos.ne')
  rw [msStep_def, ← mulVec_neg, ← hs, mulVec_mulVec, hmul, one_mulVec]

/-- Feasibility and complementarity of `(msStep B g σ, σ)` imply `IsTrBallKKT`. -/
theorem isTrBallKKT_msStep {B : Matrix m m ℝ} {g : m → ℝ} {Δ σ : ℝ}
    (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef) (hσ : 0 ≤ σ)
    (hnorm : ‖WithLp.toLp 2 (msStep B g σ)‖ ≤ Δ)
    (hcompl : σ * (‖WithLp.toLp 2 (msStep B g σ)‖ - Δ) = 0) :
    IsTrBallKKT B g Δ (msStep B g σ) σ :=
  ⟨hσ, shifted_mulVec_msStep hpos g, hnorm, hcompl⟩

/-- Global trust-region optimality of `msStep B g σ` for symmetric `B` with `(B + σ • 1).PosDef`. -/
theorem isMinOn_trQuadModel_msStep {B : Matrix m m ℝ} (hB : B.IsHermitian) (g : m → ℝ)
    {Δ σ : ℝ} (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef) (hσ : 0 ≤ σ)
    (hnorm : ‖WithLp.toLp 2 (msStep B g σ)‖ ≤ Δ)
    (hcompl : σ * (‖WithLp.toLp 2 (msStep B g σ)‖ - Δ) = 0) :
    IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} (msStep B g σ) :=
  isMinOn_trQuadModel_of_isTrBallKKT_posSemidef hB (isTrBallKKT_msStep hpos hσ hnorm hcompl)
    hpos.posSemidef

/-- `msSecular B g Δ σ = 0` holds if and only if `‖msStep B g σ‖₂ = Δ`. -/
theorem msSecular_eq_zero_iff (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ : ℝ) :
    msSecular B g Δ σ = 0 ↔ ‖WithLp.toLp 2 (msStep B g σ)‖ = Δ := by
  rw [msSecular_def, sub_eq_zero, one_div, one_div, _root_.inv_inj, eq_comm]

/-- Derivative of `σ ↦ msStep B g σ` when `B` is symmetric and `B + σ • 1` is positive definite:
`s'(σ) = -((B + σ • 1)⁻¹ *ᵥ msStep B g σ)`. -/
theorem hasDerivAt_msStep {B : Matrix m m ℝ} (hB : B.IsHermitian) (g : m → ℝ) {σ : ℝ}
    (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef) :
    HasDerivAt (msStep B g) (-((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ msStep B g σ)) σ := by
  set U : Matrix m m ℝ := (hB.eigenvectorUnitary : Matrix m m ℝ)
  set β : m → ℝ := hB.eigenvalues; set a : m → ℝ := Uᵀ *ᵥ g
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, hstar] using Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hspec : B = U * Matrix.diagonal β * Uᵀ := by
    simpa [U, β, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hB.spectral_theorem
  have hshifted : ∀ t : ℝ,
      B + t • (1 : Matrix m m ℝ) = U * Matrix.diagonal (fun i ↦ β i + t) * Uᵀ := fun t ↦ by
    have hdiag_add : Matrix.diagonal (fun i ↦ β i + t) =
        Matrix.diagonal β + t • (1 : Matrix m m ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
    rw [hdiag_add, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hUUt, ← hspec]
  have hdiag_pd : (Matrix.diagonal (fun i ↦ β i + σ)).PosDef := by
    refine (Matrix.IsUnit.posDef_star_left_conjugate_iff ⟨⟨Uᵀ, U, hUtU, hUUt⟩, rfl⟩).mp ?_
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_transpose, Matrix.mul_assoc, ← hshifted σ] using hpos
  have hβσ : ∀ i : m, β i + σ ≠ 0 := fun i ↦ (Matrix.posDef_diagonal_iff.mp hdiag_pd i).ne'
  have hinv_eq : ∀ t : ℝ, (∀ i : m, β i + t ≠ 0) →
      (B + t • (1 : Matrix m m ℝ))⁻¹ = U * Matrix.diagonal (fun i ↦ (β i + t)⁻¹) * Uᵀ :=
      fun t ht ↦ Matrix.inv_eq_right_inv <| by
    rw [hshifted t]
    have hdiag_inv : Matrix.diagonal (fun i ↦ β i + t) *
        Matrix.diagonal (fun i ↦ (β i + t)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal,
        show (fun i ↦ (β i + t) * (β i + t)⁻¹) = fun _ ↦ (1 : ℝ) from
          funext fun i ↦ mul_inv_cancel₀ (ht i), Matrix.diagonal_one]
    calc (U * Matrix.diagonal (fun i ↦ β i + t) * Uᵀ) *
          (U * Matrix.diagonal (fun i ↦ (β i + t)⁻¹) * Uᵀ)
        = U * Matrix.diagonal (fun i ↦ β i + t) * (Uᵀ * U) *
          Matrix.diagonal (fun i ↦ (β i + t)⁻¹) * Uᵀ := by simp [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ β i + t) *
          Matrix.diagonal (fun i ↦ (β i + t)⁻¹)) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hdiag_inv, Matrix.mul_one, hUUt]
  have hstep_eq : ∀ t : ℝ, (∀ i : m, β i + t ≠ 0) →
      msStep B g t = -(U *ᵥ fun j ↦ a j / (β j + t)) := fun t ht ↦ by
    rw [msStep_def, hinv_eq t ht]; congr 1
    calc (U * Matrix.diagonal (fun i ↦ (β i + t)⁻¹) * Uᵀ) *ᵥ g
        = U *ᵥ (Matrix.diagonal (fun i ↦ (β i + t)⁻¹) *ᵥ a) := by
          simp [a, Matrix.mul_assoc, mulVec_mulVec]
      _ = U *ᵥ fun j ↦ a j / (β j + t) := by congr 1; ext j; rw [mulVec_diagonal, div_eq_inv_mul]
  have hopen : IsOpen {t : ℝ | ∀ i : m, β i + t ≠ 0} := by
    rw [show {t : ℝ | ∀ i : m, β i + t ≠ 0} = ⋂ i : m, {t : ℝ | β i + t ≠ 0} by ext; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_const.add continuous_id)
  have hev : msStep B g =ᶠ[𝓝 σ] fun t ↦ -(U *ᵥ fun j ↦ a j / (β j + t)) := by
    filter_upwards [hopen.mem_nhds hβσ] with t ht using hstep_eq t ht
  have hderiv_spec : HasDerivAt (fun t ↦ -(U *ᵥ fun j ↦ a j / (β j + t)))
      (U *ᵥ fun j ↦ a j / (β j + σ) ^ 2) σ := by
    rw [hasDerivAt_pi]; intro k
    rw [show (fun t ↦ (-(U *ᵥ fun j ↦ a j / (β j + t))) k) =
      fun t ↦ -∑ j : m, U k j * (a j / (β j + t)) by ext t; simp [mulVec, dotProduct]]
    have hterm : ∀ j : m, HasDerivAt (fun t ↦ U k j * (a j / (β j + t)))
        (-(U k j * (a j / (β j + σ) ^ 2))) σ := fun j ↦ by
      have hlin : HasDerivAt (fun t ↦ β j + t) 1 σ :=
        (hasDerivAt_const σ (β j)).add (hasDerivAt_id σ) |>.congr_deriv (zero_add 1)
      have hdiv : HasDerivAt (fun t ↦ a j / (β j + t)) (-a j / (β j + σ) ^ 2) σ := by
        convert (hasDerivAt_const σ (a j)).div hlin (hβσ j) using 1; ring
      convert hdiv.const_mul (U k j) using 1; ring
    exact ((HasDerivAt.fun_sum fun j _ ↦ hterm j).neg).congr_deriv (by simp [mulVec, dotProduct])
  have hderiv_val : -((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ msStep B g σ) =
      U *ᵥ fun j ↦ a j / (β j + σ) ^ 2 := by
    rw [hstep_eq σ hβσ, hinv_eq σ hβσ, mulVec_neg, neg_neg]
    calc (U * Matrix.diagonal (fun i ↦ (β i + σ)⁻¹) * Uᵀ) *ᵥ (U *ᵥ fun j ↦ a j / (β j + σ))
        = U *ᵥ (Matrix.diagonal (fun i ↦ (β i + σ)⁻¹) *ᵥ
          ((Uᵀ * U) *ᵥ fun j ↦ a j / (β j + σ))) := by simp [Matrix.mul_assoc, mulVec_mulVec]
      _ = U *ᵥ fun j ↦ a j / (β j + σ) ^ 2 := by
          rw [hUtU, one_mulVec]; congr 1; ext j; rw [mulVec_diagonal]
          have hne := hβσ j; field_simp [hne]
  rw [hderiv_val]; exact hderiv_spec.congr_of_eventuallyEq hev

/-- Negative-norm inner-product identity: if `Rᵀ * R = B + σ • 1` is positive definite and
`Rᵀ *ᵥ q = s`, then `s ⬝ᵥ (-((B + σ • 1)⁻¹ *ᵥ s)) = -‖q‖₂²`. -/
theorem dotProduct_msStep_deriv_eq_neg_norm_sq {B R : Matrix m m ℝ} {s q : m → ℝ} {σ : ℝ}
    (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef)
    (hchol : Rᵀ * R = B + σ • (1 : Matrix m m ℝ)) (hq : Rᵀ *ᵥ q = s) :
    dotProduct s (-((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ s)) = -‖WithLp.toLp 2 q‖ ^ 2 := by
  set s' : m → ℝ := -((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ s)
  have hunit : IsUnit (B + σ • (1 : Matrix m m ℝ)) := isUnit_of_posDef hpos
  have hmul := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hBs' : (B + σ • (1 : Matrix m m ℝ)) *ᵥ s' = -s := by
    simp only [s', mulVec_neg, mulVec_mulVec, hmul, one_mulVec]
  obtain ⟨U, hU⟩ := isUnit_of_mul_isUnit_left (hchol.symm ▸ hunit)
  have hRt : Rᵀ *ᵥ (R *ᵥ s') = Rᵀ *ᵥ (-q) := by rw [mulVec_mulVec, hchol, hBs', mulVec_neg, hq]
  have hRs' : R *ᵥ s' = -q := by
    calc R *ᵥ s' = ((↑U⁻¹ : Matrix m m ℝ) * Rᵀ) *ᵥ (R *ᵥ s') := by
          rw [← hU, Units.inv_mul, one_mulVec]
      _ = ((↑U⁻¹ : Matrix m m ℝ) * Rᵀ) *ᵥ (-q) := by rw [← mulVec_mulVec, hRt, mulVec_mulVec]
      _ = -q := by rw [← hU, Units.inv_mul, one_mulVec]
  rw [← hq, mulVec_transpose, ← dotProduct_mulVec q R s', hRs', dotProduct_neg, norm_toLp_two_sq]

/-- Strict negativity `s ⬝ᵥ (-((B + σ • 1)⁻¹ *ᵥ s)) < 0` whenever `s ≠ 0`. -/
theorem dotProduct_msStep_deriv_neg {B R : Matrix m m ℝ} {s q : m → ℝ} {σ : ℝ}
    (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef)
    (hchol : Rᵀ * R = B + σ • (1 : Matrix m m ℝ)) (hq : Rᵀ *ᵥ q = s) (hs_ne : s ≠ 0) :
    dotProduct s (-((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ s)) < 0 := by
  rw [dotProduct_msStep_deriv_eq_neg_norm_sq hpos hchol hq]
  have hq_ne : q ≠ 0 := fun hq0 ↦ hs_ne (by rw [← hq, hq0, mulVec_zero])
  linarith [sq_pos_of_pos (norm_toLp_two_pos_of_ne_zero hq_ne)]

/-- Derivative of `φ(σ) = 1 / Δ - 1 / ‖s(σ)‖₂`: `φ'(σ) = -‖q‖₂² / ‖s‖₂³`. -/
theorem hasDerivAt_msSecular {B R : Matrix m m ℝ} (hB : B.IsHermitian) {g s q : m → ℝ}
    {Δ σ : ℝ} (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef)
    (hchol : Rᵀ * R = B + σ • (1 : Matrix m m ℝ))
    (hs : (Rᵀ * R) *ᵥ s = -g) (hq : Rᵀ *ᵥ q = s) (hs_ne : s ≠ 0) :
    HasDerivAt (msSecular B g Δ) (-(‖WithLp.toLp 2 q‖ ^ 2) / ‖WithLp.toLp 2 s‖ ^ 3) σ := by
  have hs_eq : msStep B g σ = s := msStep_eq_of_shifted_mulVec hpos (by rwa [← hchol])
  have hinv := hasDerivAt_one_div_norm_toLp_two (hasDerivAt_msStep hB g hpos) (by rwa [hs_eq])
  have hsec : HasDerivAt (msSecular B g Δ)
      (0 - -(dotProduct (-((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ msStep B g σ)) (msStep B g σ)) /
        ‖WithLp.toLp 2 (msStep B g σ)‖ ^ 3) σ := (hasDerivAt_const σ (1 / Δ)).sub hinv
  convert hsec using 1
  rw [hs_eq, dotProduct_comm (-((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ s)) s,
    dotProduct_msStep_deriv_eq_neg_norm_sq hpos hchol hq]
  ring

/-- Exact Newton update identity for `msSecular`:
`σ - φ(σ) / (-‖q‖₂² / ‖s‖₂³) = σ + (‖s‖₂² / ‖q‖₂²) * ((‖s‖₂ - Δ) / Δ)`. -/
theorem msNewtonStep_eq {B R : Matrix m m ℝ} {g s q : m → ℝ} {Δ σ : ℝ}
    (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef)
    (hchol : Rᵀ * R = B + σ • (1 : Matrix m m ℝ))
    (hs : (Rᵀ * R) *ᵥ s = -g) (hq : Rᵀ *ᵥ q = s) (hs_ne : s ≠ 0) (hΔ : Δ ≠ 0) :
    σ - msSecular B g Δ σ / (-(‖WithLp.toLp 2 q‖ ^ 2) / ‖WithLp.toLp 2 s‖ ^ 3) =
      σ + (‖WithLp.toLp 2 s‖ ^ 2 / ‖WithLp.toLp 2 q‖ ^ 2) *
        ((‖WithLp.toLp 2 s‖ - Δ) / Δ) := by
  have hs_eq : msStep B g σ = s := msStep_eq_of_shifted_mulVec hpos (by rwa [← hchol])
  have hq_ne : q ≠ 0 := fun hq0 ↦ hs_ne (by rw [← hq, hq0, mulVec_zero])
  have hns := (norm_toLp_two_pos_of_ne_zero hs_ne).ne'
  have hnq := (norm_toLp_two_pos_of_ne_zero hq_ne).ne'
  rw [msSecular_def, hs_eq]; field_simp [hΔ, hns, hnq]; ring

/-- Single shift-update step of the Moré–Sorensen Newton method in terms of `B`, `g`, `Δ`, `σ`. -/
noncomputable def moreSorensenAlg1Step (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ : ℝ) : ℝ :=
  let s := msStep B g σ; let denom := dotProduct s ((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ s)
  σ + (‖WithLp.toLp 2 s‖ ^ 2 / denom) * ((‖WithLp.toLp 2 s‖ - Δ) / Δ)
lemma moreSorensenAlg1Step_def (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ : ℝ) :
    moreSorensenAlg1Step B g Δ σ =
      let s := msStep B g σ; let denom := dotProduct s ((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ s)
      σ + (‖WithLp.toLp 2 s‖ ^ 2 / denom) * ((‖WithLp.toLp 2 s‖ - Δ) / Δ) := by rfl

/-- Single shift-update step of the Cholesky-factored Moré–Sorensen method in terms of `R`. -/
noncomputable def moreSorensenAlg1StepR (R : Matrix m m ℝ) (g : m → ℝ) (Δ σ : ℝ) : ℝ :=
  let s := (Rᵀ * R)⁻¹ *ᵥ (-g); let q := (Rᵀ)⁻¹ *ᵥ s
  σ + (‖WithLp.toLp 2 s‖ ^ 2 / ‖WithLp.toLp 2 q‖ ^ 2) * ((‖WithLp.toLp 2 s‖ - Δ) / Δ)
lemma moreSorensenAlg1StepR_def (R : Matrix m m ℝ) (g : m → ℝ) (Δ σ : ℝ) :
    moreSorensenAlg1StepR R g Δ σ =
      let s := (Rᵀ * R)⁻¹ *ᵥ (-g); let q := (Rᵀ)⁻¹ *ᵥ s
      σ + (‖WithLp.toLp 2 s‖ ^ 2 / ‖WithLp.toLp 2 q‖ ^ 2) * ((‖WithLp.toLp 2 s‖ - Δ) / Δ) := by rfl

/-- Multi-step Moré–Sorensen shift sequence starting from initial shift `σ₀`. -/
noncomputable def moreSorensenAlg1Iter (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ₀ : ℝ) : ℕ → ℝ
  | 0 => σ₀
  | i + 1 => moreSorensenAlg1Step B g Δ (moreSorensenAlg1Iter B g Δ σ₀ i)
@[simp, grind =] lemma moreSorensenAlg1Iter_zero (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ₀ : ℝ) :
    moreSorensenAlg1Iter B g Δ σ₀ 0 = σ₀ := by rfl
@[simp, grind =] lemma moreSorensenAlg1Iter_succ (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ₀ : ℝ) (i : ℕ) :
    moreSorensenAlg1Iter B g Δ σ₀ (i + 1) =
      moreSorensenAlg1Step B g Δ (moreSorensenAlg1Iter B g Δ σ₀ i) := by rfl

/-- Whenever `Rᵀ * R = B + σ • 1` is positive definite, `moreSorensenAlg1StepR` agrees with
`moreSorensenAlg1Step`. -/
theorem moreSorensenAlg1StepR_eq_moreSorensenAlg1Step {B R : Matrix m m ℝ}
    (g : m → ℝ) (Δ : ℝ) {σ : ℝ} (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef)
    (hchol : Rᵀ * R = B + σ • (1 : Matrix m m ℝ)) :
    moreSorensenAlg1StepR R g Δ σ = moreSorensenAlg1Step B g Δ σ := by
  have hs_eq : (Rᵀ * R)⁻¹ *ᵥ (-g) = msStep B g σ := by rw [hchol, mulVec_neg, ← msStep_def]
  set s := msStep B g σ
  have hdot := dotProduct_msStep_deriv_eq_neg_norm_sq hpos hchol (rt_mulVec_inv_mulVec hpos hchol s)
  rw [dotProduct_neg] at hdot
  rw [moreSorensenAlg1StepR_def, moreSorensenAlg1Step_def]; dsimp only
  rw [hs_eq, show ‖WithLp.toLp 2 ((Rᵀ)⁻¹ *ᵥ s)‖ ^ 2 =
    dotProduct s ((B + σ • (1 : Matrix m m ℝ))⁻¹ *ᵥ s) by linarith]

/-- Exact Newton-step characterization of `moreSorensenAlg1StepR` on `msSecular`. -/
theorem moreSorensenAlg1StepR_eq_newton {B R : Matrix m m ℝ} (hB : B.IsHermitian)
    {g : m → ℝ} {Δ σ : ℝ} (hpos : (B + σ • (1 : Matrix m m ℝ)).PosDef)
    (hchol : Rᵀ * R = B + σ • (1 : Matrix m m ℝ)) (hs_ne : msStep B g σ ≠ 0) (hΔ : Δ ≠ 0) :
    moreSorensenAlg1StepR R g Δ σ =
      σ - msSecular B g Δ σ / deriv (msSecular B g Δ) σ := by
  set s := msStep B g σ
  have hs_eq : (Rᵀ * R)⁻¹ *ᵥ (-g) = s := by rw [hchol, mulVec_neg, ← msStep_def]
  have hq := rt_mulVec_inv_mulVec hpos hchol s
  have hs_sol : (Rᵀ * R) *ᵥ s = -g := by rw [hchol]; exact shifted_mulVec_msStep hpos g
  rw [(hasDerivAt_msSecular hB hpos hchol hs_sol hq hs_ne).deriv,
    msNewtonStep_eq hpos hchol hs_sol hq hs_ne hΔ, moreSorensenAlg1StepR_def]
  dsimp only; rw [hs_eq]

/-- Any boundary shift `σ` with `‖msStep B g σ‖₂ = Δ` is a fixed point of `moreSorensenAlg1Step`. -/
theorem moreSorensenAlg1Step_eq_self_of_norm_eq (B : Matrix m m ℝ) (g : m → ℝ) (Δ σ : ℝ)
    (hnorm : ‖WithLp.toLp 2 (msStep B g σ)‖ = Δ) :
    moreSorensenAlg1Step B g Δ σ = σ := by
  rw [moreSorensenAlg1Step_def]; dsimp only; rw [hnorm, sub_self, zero_div, mul_zero, add_zero]

/-- Concrete `Fin 2` witness on the indefinite diagonal matrix `B = diagonal ![-1, 2]` with
`g = ![-1, 0]`, `Δ = 1`, `sStar = ![1, 0]`, and `σStar = 2`, demonstrating `¬ B.PosSemidef`,
`(B + σStar • 1).PosDef`, `IsTrBallKKT`, global optimality, strict uniqueness, Cauchy decrease,
and fixed-point stationarity of `moreSorensenAlg1Step`. -/
theorem moreSorensen_indefinite_fin_two_example :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 2]
    let g : Fin 2 → ℝ := ![-1, 0]; let Δ : ℝ := 1
    let sStar : Fin 2 → ℝ := ![1, 0]; let σStar : ℝ := 2
    B.IsHermitian ∧ ¬ B.PosSemidef ∧
      (B + σStar • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      IsTrBallKKT B g Δ sStar σStar ∧
      IsMinOn (trQuadModel B g) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} sStar ∧
      (∀ w : Fin 2 → ℝ, ‖WithLp.toLp 2 w‖ ≤ Δ → w ≠ sStar →
        trQuadModel B g sStar < trQuadModel B g w) ∧
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 g‖ * min Δ (‖WithLp.toLp 2 g‖ / 2) ≤
        trPredDec B g sStar ∧
      moreSorensenAlg1Step B g Δ σStar = σStar := by
  intro B g Δ sStar σStar
  have hB_herm : B.IsHermitian := by
    simp [B, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hB_not_psd : ¬ B.PosSemidef := fun hpsd ↦ by
    have hnn := hpsd.dotProduct_mulVec_nonneg sStar
    have hval : star sStar ⬝ᵥ (B *ᵥ sStar) = -1 := by
      rw [star_trivial]; simp [B, sStar, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two]
    linarith
  have hshifted_eq : B + σStar • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [B, σStar, Matrix.diagonal]
  have hpd : (B + σStar • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    rw [hshifted_eq, Matrix.posDef_diagonal_iff]
    exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hnorm_s : ‖WithLp.toLp 2 sStar‖ = 1 := by
    rw [norm_toLp_two_eq_sqrt,
      show dotProduct sStar sStar = 1 by norm_num [sStar, Fin.sum_univ_two, dotProduct],
      Real.sqrt_one]
  have hstat : (B + σStar • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ sStar = -g := by
    rw [hshifted_eq]; ext i; fin_cases i <;> norm_num [sStar, g, Matrix.mulVec_diagonal]
  have hKKT : IsTrBallKKT B g Δ sStar σStar :=
    ⟨by norm_num [σStar], hstat, by rw [hnorm_s],
      by dsimp only [Δ]; rw [hnorm_s, sub_self, mul_zero]⟩
  have hmin := isMinOn_trQuadModel_of_isTrBallKKT_posSemidef hB_herm hKKT hpd.posSemidef
  have hB_norm : ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hsq : ‖B.toEuclideanLin.toContinuousLinearMap x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      change ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ^ 2 ≤ (2 * ‖x‖) ^ 2
      have hx_sq : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two]
      rw [norm_toLp_two_sq, mul_pow, hx_sq]
      simp only [B, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    nlinarith [norm_nonneg (B.toEuclideanLin.toContinuousLinearMap x), norm_nonneg x]
  exact ⟨hB_herm, hB_not_psd, hpd, hKKT, hmin,
    fun w hw hne ↦ trQuadModel_lt_of_isTrBallKKT_shifted_posDef hB_herm hKKT hpd hw hne,
    trPredDec_ge_cauchy_of_isTrBallKKT hB_herm (by norm_num [Δ]) (by norm_num) hB_norm hKKT
      hpd.posSemidef,
    moreSorensenAlg1Step_eq_self_of_norm_eq B g Δ σStar
      (by rw [msStep_eq_of_shifted_mulVec hpd hstat, hnorm_s])⟩

end Papers.arxiv_2312_06884
