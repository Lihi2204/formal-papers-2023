module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Eva G. Villalba, Juan R.
   Torregrosa, Paula Triguero-Navarro, "Introducing memory to a family of multi-step
   multidimensional iterative methods with weight function", arXiv:2301.07991,
   https://arxiv.org/abs/2301.07991, DOI: https://doi.org/10.1016/j.exmath.2023.04.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07991.ConvergenceOrder
public import Papers.arxiv_2301_07991.MultiStepScheme

/-!
# Local Convergence Analysis of Memoryless Multi-Step Iterative Schemes

Local operator-parameterized error bounds and Q-order / R-order convergence of the `m`-step
derivative-free family `SW_m` and Newton's method on Banach spaces and finite-dimensional
Euclidean spaces from A. Cordero, E. G. Villalba, J. R. Torregrosa, and P. Triguero-Navarro,
*Introducing memory to a family of multi-step multidimensional iterative methods with weight
function* (`arXiv:2301.07991`, `arXiv:2301.07991v1`, *Expositiones Mathematicae*, 2023),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_07991.exists_ball_swOpStep_firstOrder_le`: local `2m`-order step bound for
  `swOpStep` under `IsFirstOrderWeight H (-1)` for `C²` maps on Banach spaces.
* `Papers.arxiv_2301_07991.add_smul_ne_self_of_ne_zero`,
  `Papers.arxiv_2301_07991.exists_ball_hasQOrderAtLeast_swIterates`,
  `Papers.arxiv_2301_07991.exists_ball_hasQOrderAtLeast_swIterates_matrix`: node distinctness and
  local Q-order and R-order `2m` convergence of `swIterates` on Banach spaces and for matrix weight
  functions on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2301_07991.newtonStep_eq_swStep`,
  `Papers.arxiv_2301_07991.exists_ball_hasQOrderAtLeast_newtonIterates`: realization of Newton's
  method within `SW_1` (`β = δ = 0`) and quadratic local Q-order and R-order convergence.
* `Papers.arxiv_2301_07991.exists_ball_swOpStep_secondOrder_le`,
  `Papers.arxiv_2301_07991.exists_ball_swOpStep_secondOrder_corr_le`: factorized step-error
  bounds under `IsSecondOrderWeight H (-1) 2` for `C³` maps.

## Source correspondence

* Section 1 (`\label{New}`, lines 49–72): `newtonStep_eq_swStep`,
  `exists_ball_hasQOrderAtLeast_newtonIterates`.
* Section 2 (`\label{Teorema1}`, lines 95–217):
  `exists_ball_swOpStep_firstOrder_le`, `exists_ball_hasQOrderAtLeast_swIterates`,
  `exists_ball_hasQOrderAtLeast_swIterates_matrix`, `add_smul_ne_self_of_ne_zero`.
* Section 2 & Section 3 (`\label{eq:Error3}`, lines 218–237):
  `exists_ball_swOpStep_secondOrder_le`, `exists_ball_swOpStep_secondOrder_corr_le`.

## Formalization Notes

In `\label{Teorema1}` (`Articulo_sinformato.tex`, line 116), the hypotheses on the weight function
are printed as `H(0) = 1`, `H_1 = -1`, and `‖H''(0)‖ < ∞`, whereas the expansion and proof in
lines 105–106 and 178–179 expand `H(t)` around the identity operator `I` (`1`) with `H(I) = I` and
`H'(I) = -I`, formalized via `IsFirstOrderWeight H (-1)`.
-/

public section

namespace Papers.arxiv_2301_07991

open Filter Metric Set
open scoped ContDiff Matrix.Norms.L2Operator Topology

/-! ### 1. Local Secant, First-Substep, and Multi-Substep Induction Helpers -/

private lemma pow_three_le_sq_of_le_one {e : ℝ} (he1 : e ≤ 1) :
    e ^ 3 ≤ e ^ 2 := by
  calc e ^ 3 = e ^ 2 * e := pow_succ e 2
    _ ≤ e ^ 2 * 1 := mul_le_mul_of_nonneg_left he1 (sq_nonneg e)
    _ = e ^ 2 := mul_one _

private lemma pow_two_lt_of_le_one {e ρ : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (he_lt : e < ρ) :
    e ^ 2 < ρ := by
  calc e ^ 2 = e * e := sq e
    _ ≤ 1 * e := mul_le_mul_of_nonneg_right he1 he0
    _ = e := one_mul e
    _ < ρ := he_lt

private lemma pow_four_le_three_of_le_one {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    e ^ 4 ≤ e ^ 3 := by
  calc e ^ 4 = e ^ 3 * e := pow_succ e 3
    _ ≤ e ^ 3 * 1 := mul_le_mul_of_nonneg_left he1 (pow_nonneg he0 3)
    _ = e ^ 3 := mul_one _

private lemma exists_pos_le6 {a₁ a₂ a₃ a₄ a₅ a₆ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) (h₄ : 0 < a₄) (h₅ : 0 < a₅) (h₆ : 0 < a₆) :
    ∃ ρ > 0, ρ ≤ a₁ ∧ ρ ≤ a₂ ∧ ρ ≤ a₃ ∧ ρ ≤ a₄ ∧ ρ ≤ a₅ ∧ ρ ≤ a₆ := by
  let m4 := min a₅ a₆
  let m3 := min a₄ m4
  let m2 := min a₃ m3
  let m1 := min a₂ m2
  refine ⟨min a₁ m1, lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min h₄ (lt_min h₅ h₆)))),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

private lemma exists_ball_norm_fderiv_two_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E} (hF : ContDiffOn ℝ 2 F D) :
    ∃ r > 0, ∃ M₂ > 0, r ≤ 1 ∧ Metric.ball α r ⊆ D ∧ ContDiffOn ℝ 2 F (Metric.ball α r) ∧
      ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂ := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hD α hα
  have hF₁ : ContDiffOn ℝ 1 (fderiv ℝ F) D := hF.fderiv_of_isOpen hD (by norm_num)
  have hF₂ : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ F)) D := hF₁.fderiv_of_isOpen hD (by norm_num)
  have hcont₂ : ContinuousAt (fderiv ℝ (fderiv ℝ F)) α :=
    (hF₂.continuousOn α hα).continuousAt (hD.mem_nhds hα)
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont₂.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ (fderiv ℝ F) α‖)))
  let r : ℝ := min 1 (min r₁ r₂)
  have hsub : Metric.ball α r ⊆ D :=
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hball₁
  refine ⟨r, lt_min zero_lt_one (lt_min hr₁ hr₂), ‖fderiv ℝ (fderiv ℝ F) α‖ + 1, by positivity,
    min_le_left _ _, hsub, hF.mono hsub, fun z hz ↦ ?_⟩
  exact (hb₂ z (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)).le

private lemma secant_eq_and_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r M₂ : ℝ} (hr1 : r ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r)) (hroot : F α = 0)
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    {z : E} (hz : z ∈ Metric.ball α r) :
    F z = genocchiDivDiff F z α (z - α) ∧
      ‖genocchiDivDiff F z α - fderiv ℝ F α‖ ≤ (M₂ / 2) * ‖z - α‖ ∧
      ‖F z‖ ≤ (‖fderiv ℝ F α‖ + M₂ / 2) * ‖z - α‖ := by
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hz)
  have hα_mem : α ∈ Metric.ball α r := Metric.mem_ball_self hr
  have hseg : segment ℝ α z ⊆ Metric.ball α r := (convex_ball α r).segment_subset hα_mem hz
  have hsec : F z = genocchiDivDiff F z α (z - α) := by
    have h := genocchiDivDiff_apply_sub Metric.isOpen_ball hseg (hF.of_le (by norm_num))
    rwa [hroot, sub_zero, eq_comm] at h
  have hdiff : ‖genocchiDivDiff F z α - fderiv ℝ F α‖ ≤ (M₂ / 2) * ‖z - α‖ := by
    simpa [sub_self, norm_zero, add_zero] using
      norm_genocchiDivDiff_sub_fderiv_le hF hM₂ hz hα_mem
  have hz_le1 : ‖z - α‖ ≤ 1 := by
    have h := Metric.mem_ball.mp hz; rw [dist_eq_norm] at h; exact h.le.trans hr1
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ α hα_mem)
  have hop_norm : ‖genocchiDivDiff F z α‖ ≤ ‖fderiv ℝ F α‖ + M₂ / 2 := by
    calc ‖genocchiDivDiff F z α‖
        = ‖fderiv ℝ F α + (genocchiDivDiff F z α - fderiv ℝ F α)‖ := by congr 1; abel
      _ ≤ ‖fderiv ℝ F α‖ + ‖genocchiDivDiff F z α - fderiv ℝ F α‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ F α‖ + (M₂ / 2) * ‖z - α‖ := add_le_add le_rfl hdiff
      _ ≤ ‖fderiv ℝ F α‖ + (M₂ / 2) * 1 := by gcongr
      _ = ‖fderiv ℝ F α‖ + M₂ / 2 := by ring
  refine ⟨hsec, hdiff, ?_⟩
  rw [hsec]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hop_norm (norm_nonneg _))

private lemma node_mem_ball_and_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {α z : E} {L B r : ℝ} (hFz : ‖F z‖ ≤ L * ‖z - α‖)
    {γ : E →L[ℝ] E} (hγ : ‖γ‖ ≤ B) (hlt : (1 + B * L) * ‖z - α‖ < r) :
    ‖(z + γ (F z)) - α‖ ≤ (1 + B * L) * ‖z - α‖ ∧ z + γ (F z) ∈ Metric.ball α r := by
  have hB0 : 0 ≤ B := (norm_nonneg γ).trans hγ
  have hnorm : ‖(z + γ (F z)) - α‖ ≤ (1 + B * L) * ‖z - α‖ := by
    rw [show (z + γ (F z)) - α = (z - α) + γ (F z) by abel]
    calc ‖(z - α) + γ (F z)‖
        ≤ ‖z - α‖ + ‖γ (F z)‖ := norm_add_le _ _
      _ ≤ ‖z - α‖ + ‖γ‖ * ‖F z‖ := add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖z - α‖ + B * (L * ‖z - α‖) :=
          add_le_add le_rfl (mul_le_mul hγ hFz (norm_nonneg _) hB0)
      _ = (1 + B * L) * ‖z - α‖ := by ring
  exact ⟨hnorm, Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hnorm.trans_lt hlt)⟩

private lemma inv_genocchi_and_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r M₂ K : ℝ}
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r))
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (hinv : (fderiv ℝ F α).IsInvertible) (hK : ‖(fderiv ℝ F α).inverse‖ ≤ K)
    {w x : E} (hw : w ∈ Metric.ball α r) (hx : x ∈ Metric.ball α r)
    (hle : K * ((M₂ / 2) * (‖w - α‖ + ‖x - α‖)) ≤ 1 / 2) :
    (genocchiDivDiff F w x).IsInvertible ∧ ‖(genocchiDivDiff F w x).inverse‖ ≤ 2 * K := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hlt : K * ((M₂ / 2) * (‖w - α‖ + ‖x - α‖)) < 1 := hle.trans_lt (by norm_num)
  refine ⟨isInvertible_genocchiDivDiff_of_norm_lt hF hM₂ hinv hK hw hx hlt, ?_⟩
  refine (norm_inverse_genocchiDivDiff_le hF hM₂ hinv hK hw hx hlt).trans ?_
  calc K / (1 - K * ((M₂ / 2) * (‖w - α‖ + ‖x - α‖)))
      ≤ K / (1 / 2) := div_le_div_of_nonneg_left hK0 (by norm_num) (by linarith)
    _ = 2 * K := by ring

private lemma first_substep_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {α x : E} {A : E →L[ℝ] E} (hA : A.IsInvertible)
    (hFx : F x = genocchiDivDiff F x α (x - α)) :
    ‖(x - A.inverse (F x)) - α‖ ≤
      ‖A.inverse‖ * ‖A - genocchiDivDiff F x α‖ * ‖x - α‖ := by
  have heq : (x - A.inverse (F x)) - α = A.inverse ((A - genocchiDivDiff F x α) (x - α)) := by
    rw [hFx, sub_apply, A.inverse.map_sub, hA.inverse_apply_self]
    abel
  rw [heq]
  calc ‖A.inverse ((A - genocchiDivDiff F x α) (x - α))‖
      ≤ ‖A.inverse‖ * ‖(A - genocchiDivDiff F x α) (x - α)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖A.inverse‖ * (‖A - genocchiDivDiff F x α‖ * ‖x - α‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖A.inverse‖ * ‖A - genocchiDivDiff F x α‖ * ‖x - α‖ := by ring

private lemma swSubstep_sub_root_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r M₂ : ℝ} (hr1 : r ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r)) (hroot : F α = 0)
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (M_op : E →L[ℝ] E) {z : E} (hz : z ∈ Metric.ball α r) :
    ‖swSubstep F M_op z - α‖ ≤
      (‖M_op.comp (fderiv ℝ F α) - 1‖ + ‖M_op‖ * (M₂ / 2) * ‖z - α‖) * ‖z - α‖ := by
  obtain ⟨hFz, hdiff, _⟩ := secant_eq_and_norm_le hr1 hF hroot hM₂ hz
  let J := fderiv ℝ F α
  let D_zα := genocchiDivDiff F z α
  have h1 : (M_op.comp J - 1) (z - α) = M_op (J (z - α)) - (z - α) := by
    rw [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  have h2 : M_op (D_zα (z - α)) = M_op (J (z - α)) + M_op ((D_zα - J) (z - α)) := by
    rw [sub_apply, M_op.map_sub]; abel
  have heq : swSubstep F M_op z - α =
      -((M_op.comp J - 1) (z - α)) - M_op ((D_zα - J) (z - α)) := by
    rw [swSubstep_def, hFz, h1, h2]; abel
  rw [heq]
  have hr : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hz)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ α (Metric.mem_ball_self hr))
  calc ‖-((M_op.comp J - 1) (z - α)) - M_op ((D_zα - J) (z - α))‖
      ≤ ‖-((M_op.comp J - 1) (z - α))‖ + ‖M_op ((D_zα - J) (z - α))‖ := norm_sub_le _ _
    _ = ‖(M_op.comp J - 1) (z - α)‖ + ‖M_op ((D_zα - J) (z - α))‖ := by rw [norm_neg]
    _ ≤ ‖M_op.comp J - 1‖ * ‖z - α‖ + ‖M_op‖ * ‖(D_zα - J) (z - α)‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ ‖M_op.comp J - 1‖ * ‖z - α‖ + ‖M_op‖ * (‖D_zα - J‖ * ‖z - α‖) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ ‖M_op.comp J - 1‖ * ‖z - α‖ + ‖M_op‖ * (((M₂ / 2) * ‖z - α‖) * ‖z - α‖) := by gcongr
    _ = (‖M_op.comp (fderiv ℝ F α) - 1‖ + ‖M_op‖ * (M₂ / 2) * ‖z - α‖) * ‖z - α‖ := by ring

private lemma swOpStep_induct_from
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {H : (E →L[ℝ] E) → (E →L[ℝ] E)} {α x : E} {β δ : E →L[ℝ] E}
    {r M₂ Base Q : ℝ} (hr1 : r ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Metric.ball α r)) (hroot : F α = 0)
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    {j₀ : ℕ} (hj₀ : 1 ≤ j₀) (hBase_lt : Base < r) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1)
    (h0 : ‖swOpStep F H j₀ β δ x - α‖ ≤ Base)
    (hfac :
      let Dwx := genocchiDivDiff F (x + β (F x)) x
      let z₁ := x - Dwx.inverse (F x)
      let Dzv := genocchiDivDiff F z₁ (z₁ + δ (F z₁))
      let M_op := (H (Dwx.inverse.comp Dzv)).comp Dwx.inverse
      ∀ u, 0 ≤ u → u ≤ Base → ‖M_op.comp (fderiv ℝ F α) - 1‖ + ‖M_op‖ * (M₂ / 2) * u ≤ Q)
    (d : ℕ) :
    ‖swOpStep F H (j₀ + d) β δ x - α‖ ≤ Base * Q ^ d ∧
      ‖swOpStep F H (j₀ + d) β δ x - α‖ ≤ Base := by
  induction d with
  | zero => simp only [Nat.add_zero, pow_zero, mul_one]; exact ⟨h0, h0⟩
  | succ d ih =>
    have hj : 1 ≤ j₀ + d := le_trans hj₀ (Nat.le_add_right j₀ d)
    have hstep_eq := swOpStep_step_eq F H hj β δ x
    have hzj_r : swOpStep F H (j₀ + d) β δ x ∈ Metric.ball α r :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact ih.2.trans_lt hBase_lt)
    let Dwx := genocchiDivDiff F (x + β (F x)) x
    let z₁ := x - Dwx.inverse (F x)
    let Dzv := genocchiDivDiff F z₁ (z₁ + δ (F z₁))
    let M_op := (H (Dwx.inverse.comp Dzv)).comp Dwx.inverse
    have hsub := swSubstep_sub_root_norm_le hr1 hF hroot hM₂ M_op hzj_r
    have hf := hfac ‖swOpStep F H (j₀ + d) β δ x - α‖ (norm_nonneg _) ih.2
    have hnext : ‖swOpStep F H (j₀ + (d + 1)) β δ x - α‖ ≤
        Q * ‖swOpStep F H (j₀ + d) β δ x - α‖ := by
      rw [show j₀ + (d + 1) = (j₀ + d) + 1 by omega, hstep_eq]
      exact hsub.trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
    refine ⟨?_, ?_⟩
    · calc ‖swOpStep F H (j₀ + (d + 1)) β δ x - α‖
          ≤ Q * (Base * Q ^ d) := hnext.trans (mul_le_mul_of_nonneg_left ih.1 hQ0)
        _ = Base * Q ^ (d + 1) := by rw [pow_succ]; ring
    · calc ‖swOpStep F H (j₀ + (d + 1)) β δ x - α‖
          ≤ 1 * Base := hnext.trans (mul_le_mul hQ1 ih.2 (norm_nonneg _) zero_le_one)
        _ = Base := one_mul Base

/-! ### 2. First-Order Weight Operator Step Bound (`C²` Maps) -/

private lemma firstOrder_frozenOp_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} {r_H C_H : ℝ} (hC_H0 : 0 ≤ C_H)
    (hH_tay : ∀ Δ : E →L[ℝ] E, ‖Δ‖ < r_H → ‖H (1 + Δ) - (1 + (-1 : ℝ) • Δ)‖ ≤ C_H * ‖Δ‖ ^ 2)
    {A B_op J : E →L[ℝ] E} (hA_inv : A.IsInvertible) {K C_A C_B e : ℝ}
    (hK0 : 0 ≤ K) (hC_A0 : 0 ≤ C_A) (hC_B0 : 0 ≤ C_B) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hAinv_le : ‖A.inverse‖ ≤ 2 * K) (hAJ : ‖A - J‖ ≤ C_A * e) (hBJ : ‖B_op - J‖ ≤ C_B * e ^ 2)
    (hΔ_lt : 2 * K * (C_B + C_A) * e < r_H) :
    let M_op := (H (A.inverse.comp B_op)).comp A.inverse
    let C_Δ := 2 * K * (C_B + C_A)
    ‖M_op‖ ≤ (1 + C_Δ + C_H * C_Δ ^ 2) * (2 * K) ∧
      ‖M_op.comp J - 1‖ ≤
        (C_H * C_Δ ^ 2 * (2 * K) * ‖J‖ + 2 * K * C_B + C_Δ * (2 * K * C_A)) * e ^ 2 := by
  intro M_op C_Δ
  let Δ : E →L[ℝ] E := A.inverse * B_op - 1
  have hAA : A.inverse * A = 1 := hA_inv.inverse_comp_self
  have hΔ_eq : Δ = A.inverse * (B_op - A) := by simp [Δ, mul_sub, hAA]
  have hBA : ‖B_op - A‖ ≤ (C_B + C_A) * e := by
    calc ‖B_op - A‖ = ‖(B_op - J) - (A - J)‖ := by congr 1; abel
      _ ≤ ‖B_op - J‖ + ‖A - J‖ := norm_sub_le _ _
      _ ≤ C_B * e ^ 2 + C_A * e := add_le_add hBJ hAJ
      _ ≤ C_B * e + C_A * e := by gcongr; nlinarith
      _ = (C_B + C_A) * e := by ring
  have hΔ_norm : ‖Δ‖ ≤ C_Δ * e := by
    rw [hΔ_eq]
    calc ‖A.inverse * (B_op - A)‖ ≤ ‖A.inverse‖ * ‖B_op - A‖ := norm_mul_le _ _
      _ ≤ (2 * K) * ((C_B + C_A) * e) :=
          mul_le_mul hAinv_le hBA (norm_nonneg _) (by positivity)
      _ = C_Δ * e := by ring
  have h1Δ : A.inverse.comp B_op = 1 + Δ := by
    change A.inverse * B_op = 1 + (A.inverse * B_op - 1); abel
  have htay := hH_tay Δ (hΔ_norm.trans_lt hΔ_lt)
  have hT1 : (1 : E →L[ℝ] E) + (-1 : ℝ) • Δ = 1 - Δ := by simp [sub_eq_add_neg]
  rw [hT1] at htay
  have hC_Δ0 : 0 ≤ C_Δ := by positivity
  have hΔ_le_C : ‖Δ‖ ≤ C_Δ := hΔ_norm.trans (mul_le_of_le_one_right hC_Δ0 he1)
  have hH_norm : ‖H (1 + Δ)‖ ≤ 1 + C_Δ + C_H * C_Δ ^ 2 := by
    calc ‖H (1 + Δ)‖ = ‖(1 - Δ) + (H (1 + Δ) - (1 - Δ))‖ := by congr 1; abel
      _ ≤ ‖(1 : E →L[ℝ] E) - Δ‖ + ‖H (1 + Δ) - (1 - Δ)‖ := norm_add_le _ _
      _ ≤ (‖(1 : E →L[ℝ] E)‖ + ‖Δ‖) + C_H * ‖Δ‖ ^ 2 := add_le_add (norm_sub_le _ _) htay
      _ ≤ (1 + C_Δ) + C_H * C_Δ ^ 2 := by
          have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          gcongr
      _ = 1 + C_Δ + C_H * C_Δ ^ 2 := by ring
  have hM_norm : ‖M_op‖ ≤ (1 + C_Δ + C_H * C_Δ ^ 2) * (2 * K) := by
    change ‖H (A.inverse.comp B_op) * A.inverse‖ ≤ _
    rw [h1Δ]
    exact (norm_mul_le _ _).trans (mul_le_mul hH_norm hAinv_le (norm_nonneg _) (by positivity))
  have hlin_id := weight_linear_comp_inv_sub_id_eq (J := J) (B := B_op) hAA
  have hdecomp : M_op.comp J - 1 =
      ((H (1 + Δ) - (1 - Δ)) * A.inverse) * J + (((1 - Δ) * A.inverse) * J - 1) := by
    change (H (A.inverse.comp B_op) * A.inverse) * J - 1 = _
    rw [h1Δ, sub_mul, sub_mul]; abel
  refine ⟨hM_norm, ?_⟩
  rw [hdecomp, hlin_id]
  have ht1 : ‖((H (1 + Δ) - (1 - Δ)) * A.inverse) * J‖ ≤
      (C_H * C_Δ ^ 2 * (2 * K) * ‖J‖) * e ^ 2 := by
    calc ‖((H (1 + Δ) - (1 - Δ)) * A.inverse) * J‖
        ≤ ‖H (1 + Δ) - (1 - Δ)‖ * ‖A.inverse‖ * ‖J‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (C_H * ‖Δ‖ ^ 2) * (2 * K) * ‖J‖ := by gcongr
      _ ≤ (C_H * (C_Δ * e) ^ 2) * (2 * K) * ‖J‖ := by gcongr
      _ = (C_H * C_Δ ^ 2 * (2 * K) * ‖J‖) * e ^ 2 := by ring
  have ht2 : ‖A.inverse * (J - B_op)‖ ≤ (2 * K * C_B) * e ^ 2 := by
    calc ‖A.inverse * (J - B_op)‖ ≤ ‖A.inverse‖ * ‖J - B_op‖ := norm_mul_le _ _
      _ = ‖A.inverse‖ * ‖B_op - J‖ := by rw [norm_sub_rev]
      _ ≤ (2 * K) * (C_B * e ^ 2) := mul_le_mul hAinv_le hBJ (norm_nonneg _) (by positivity)
      _ = (2 * K * C_B) * e ^ 2 := by ring
  have ht3 : ‖(A.inverse * (B_op - A)) * (A.inverse * (A - J))‖ ≤
      (C_Δ * (2 * K * C_A)) * e ^ 2 := by
    rw [← hΔ_eq]
    calc ‖Δ * (A.inverse * (A - J))‖ ≤ ‖Δ‖ * (‖A.inverse‖ * ‖A - J‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (C_Δ * e) * ((2 * K) * (C_A * e)) :=
          mul_le_mul hΔ_norm (mul_le_mul hAinv_le hAJ (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)
      _ = (C_Δ * (2 * K * C_A)) * e ^ 2 := by ring
  calc ‖((H (1 + Δ) - (1 - Δ)) * A.inverse) * J +
          (A.inverse * (J - B_op) + (A.inverse * (B_op - A)) * (A.inverse * (A - J)))‖
      ≤ ‖((H (1 + Δ) - (1 - Δ)) * A.inverse) * J‖ +
          (‖A.inverse * (J - B_op)‖ +
            ‖(A.inverse * (B_op - A)) * (A.inverse * (A - J))‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (C_H * C_Δ ^ 2 * (2 * K) * ‖J‖) * e ^ 2 +
          ((2 * K * C_B) * e ^ 2 + (C_Δ * (2 * K * C_A)) * e ^ 2) :=
        add_le_add ht1 (add_le_add ht2 ht3)
    _ = (C_H * C_Δ ^ 2 * (2 * K) * ‖J‖ + 2 * K * C_B + C_Δ * (2 * K * C_A)) * e ^ 2 := by ring

/-- Local `2m`-order error bound for one `m`-step operator-parameterized update `swOpStep` of a
`C²` map `F` around a simple zero `α` on a Banach space, uniformly over bounded linear parameters
`‖β‖ ≤ B` and `‖δ‖ ≤ B`, under the first-order weight condition `IsFirstOrderWeight H (-1)`. -/
theorem exists_ball_swOpStep_firstOrder_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 2 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsFirstOrderWeight H (-1))
    (B : ℝ) (hB : 0 ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ρ > 0, ∃ C > 0, Metric.ball α ρ ⊆ D ∧
      ∀ x ∈ Metric.ball α ρ, ∀ β δ : E →L[ℝ] E, ‖β‖ ≤ B → ‖δ‖ ≤ B →
        (genocchiDivDiff F (x + β (F x)) x).IsInvertible ∧
        ‖swOpStep F H m β δ x - α‖ ≤ C * ‖x - α‖ ^ (2 * m) := by
  obtain ⟨r, hr, M₂, hM₂_pos, hr1, hball_D, hF_r, hM₂⟩ :=
    exists_ball_norm_fderiv_two_le hD hα hF
  obtain ⟨r_H, hr_H, C_H, hC_H0, hH_tay⟩ := norm_weight_taylor1_le hH
  let J := fderiv ℝ F α
  obtain ⟨L, hL_pos, hL_eq⟩ : ∃ L > 0, L = ‖J‖ + M₂ / 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨K_B, hKB_ge1, hKB_pos, hKB_eq⟩ : ∃ K_B, 1 ≤ K_B ∧ 0 < K_B ∧ K_B = 1 + B * L :=
    ⟨1 + B * L, le_add_of_nonneg_right (mul_nonneg hB hL_pos.le), by positivity, rfl⟩
  obtain ⟨K, hK_pos, hK_eq⟩ : ∃ K > 0, K = ‖J.inverse‖ + 1 := ⟨_, by positivity, rfl⟩
  obtain ⟨C_A, hCA_pos, hCA_eq⟩ : ∃ C_A > 0, C_A = (M₂ / 2) * (K_B + 1) := ⟨_, by positivity, rfl⟩
  obtain ⟨C₁, hC1_pos, hC1_eq⟩ : ∃ C₁ > 0, C₁ = K * M₂ * (K_B + 2) := ⟨_, by positivity, rfl⟩
  obtain ⟨C_B, hCB_pos, hCB_eq⟩ : ∃ C_B > 0, C_B = (M₂ / 2) * (1 + K_B) * C₁ :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_Δ, hCΔ_pos, hCΔ_eq⟩ : ∃ C_Δ > 0, C_Δ = 2 * K * (C_B + C_A) := ⟨_, by positivity, rfl⟩
  obtain ⟨S, hS_pos, hS_ge⟩ : ∃ S > 0,
      (C_H * C_Δ ^ 2 * (2 * K) * ‖J‖ + 2 * K * C_B + C_Δ * (2 * K * C_A)) +
        ((1 + C_Δ + C_H * C_Δ ^ 2) * (2 * K)) * (M₂ / 2) * C₁ ≤ S :=
    ⟨_, by positivity, le_of_lt (lt_add_one _)⟩
  obtain ⟨ρ, hρ_pos, hρ_KB, hρ_inv, hρ_z, hρ_H, hρ1, hρ_S⟩ := exists_pos_le6
    (div_pos hr hKB_pos) (by positivity : 0 < 1 / (2 * K * C_A))
    (div_pos hr (mul_pos hKB_pos hC1_pos)) (div_pos hr_H hCΔ_pos) zero_lt_one
    (one_div_pos.mpr hS_pos)
  have hρ_le_r : ρ ≤ r := hρ_KB.trans (div_le_self hr.le hKB_ge1)
  refine ⟨ρ, hρ_pos, C₁ * S ^ (m - 1), by positivity,
    (Metric.ball_subset_ball hρ_le_r).trans hball_D, fun x hx β δ hβ hδ ↦ ?_⟩
  let e : ℝ := ‖x - α‖
  have he_lt_ρ : e < ρ := by simpa [e, Metric.mem_ball, dist_eq_norm] using hx
  have he0 : 0 ≤ e := norm_nonneg _
  have he1 : e ≤ 1 := he_lt_ρ.le.trans hρ1
  have hx_r : x ∈ Metric.ball α r := Metric.ball_subset_ball hρ_le_r hx
  obtain ⟨hFx, hDxα, hFx_norm⟩ := secant_eq_and_norm_le hr1 hF_r hroot hM₂ hx_r
  have hFx_L : ‖F x‖ ≤ L * e := by rwa [hL_eq]
  have hKBe_lt_r : K_B * e < r := by
    calc K_B * e < K_B * (r / K_B) := mul_lt_mul_of_pos_left (he_lt_ρ.trans_le hρ_KB) hKB_pos
      _ = r := mul_div_cancel₀ r hKB_pos.ne'
  obtain ⟨hw_norm0, hw_r⟩ := node_mem_ball_and_norm_le (r := r) hFx_L hβ (by rwa [← hKB_eq])
  have hw_norm : ‖(x + β (F x)) - α‖ ≤ K_B * e := by rwa [hKB_eq]
  let w := x + β (F x)
  let A := genocchiDivDiff F w x
  have hAJ : ‖A - J‖ ≤ C_A * e := by
    refine (norm_genocchiDivDiff_sub_fderiv_le hF_r hM₂ hw_r hx_r).trans ?_
    calc (M₂ / 2) * (‖w - α‖ + e) ≤ (M₂ / 2) * (K_B * e + e) := by gcongr
      _ = C_A * e := by rw [hCA_eq]; ring
  have hinv_cond : K * ((M₂ / 2) * (‖w - α‖ + e)) ≤ 1 / 2 := by
    calc K * ((M₂ / 2) * (‖w - α‖ + e))
        ≤ K * ((M₂ / 2) * (K_B * e + e)) := by gcongr
      _ = (K * C_A) * e := by rw [hCA_eq]; ring
      _ ≤ (K * C_A) * (1 / (2 * K * C_A)) :=
          mul_le_mul_of_nonneg_left (he_lt_ρ.le.trans hρ_inv) (by positivity)
      _ = 1 / 2 := by field_simp [hK_pos.ne', hCA_pos.ne']
  obtain ⟨hA_inv, hAinv_le⟩ := inv_genocchi_and_norm_le hF_r hM₂ hinv
    ((le_add_of_nonneg_right zero_le_one).trans_eq hK_eq.symm) hw_r hx_r hinv_cond
  refine ⟨hA_inv, ?_⟩
  let z₁ := x - A.inverse (F x)
  have hz₁_bound : ‖z₁ - α‖ ≤ C₁ * e ^ 2 := by
    have hAD : ‖A - genocchiDivDiff F x α‖ ≤ (M₂ / 2) * (K_B + 2) * e := by
      calc ‖A - genocchiDivDiff F x α‖
          = ‖(A - J) - (genocchiDivDiff F x α - J)‖ := by congr 1; abel
        _ ≤ ‖A - J‖ + ‖genocchiDivDiff F x α - J‖ := norm_sub_le _ _
        _ ≤ C_A * e + (M₂ / 2) * e := add_le_add hAJ hDxα
        _ = (M₂ / 2) * (K_B + 2) * e := by rw [hCA_eq]; ring
    calc ‖z₁ - α‖ ≤ ‖A.inverse‖ * ‖A - genocchiDivDiff F x α‖ * e :=
          first_substep_norm_le hA_inv hFx
      _ ≤ (2 * K) * ((M₂ / 2) * (K_B + 2) * e) * e :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hAinv_le hAD (norm_nonneg _) (by positivity)) he0
      _ = C₁ * e ^ 2 := by rw [hC1_eq]; ring
  have he2_lt_ρ : e ^ 2 < ρ := by
    calc e ^ 2 = e * e := sq e
      _ ≤ 1 * e := mul_le_mul_of_nonneg_right he1 he0
      _ = e := one_mul e
      _ < ρ := he_lt_ρ
  have hC1e2_lt_r : K_B * (C₁ * e ^ 2) < r := by
    calc K_B * (C₁ * e ^ 2) = (K_B * C₁) * e ^ 2 := by ring
      _ < (K_B * C₁) * (r / (K_B * C₁)) :=
          mul_lt_mul_of_pos_left (he2_lt_ρ.trans_le hρ_z) (mul_pos hKB_pos hC1_pos)
      _ = r := mul_div_cancel₀ r (mul_pos hKB_pos hC1_pos).ne'
  have hz₁_lt_r : C₁ * e ^ 2 < r :=
    (le_mul_of_one_le_left (by positivity) hKB_ge1).trans_lt hC1e2_lt_r
  have hz₁_r : z₁ ∈ Metric.ball α r :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz₁_bound.trans_lt hz₁_lt_r)
  obtain ⟨_, _, hFz₁_norm⟩ := secant_eq_and_norm_le hr1 hF_r hroot hM₂ hz₁_r
  have hFz₁_L : ‖F z₁‖ ≤ L * ‖z₁ - α‖ := by rwa [hL_eq]
  obtain ⟨hv_norm0, hv_r⟩ := node_mem_ball_and_norm_le (r := r) hFz₁_L hδ (by
    rw [← hKB_eq]
    exact (mul_le_mul_of_nonneg_left hz₁_bound hKB_pos.le).trans_lt hC1e2_lt_r)
  have hv_norm : ‖(z₁ + δ (F z₁)) - α‖ ≤ K_B * ‖z₁ - α‖ := by rwa [hKB_eq]
  let v := z₁ + δ (F z₁)
  let B_op := genocchiDivDiff F z₁ v
  have hBJ : ‖B_op - J‖ ≤ C_B * e ^ 2 := by
    refine (norm_genocchiDivDiff_sub_fderiv_le hF_r hM₂ hz₁_r hv_r).trans ?_
    calc (M₂ / 2) * (‖z₁ - α‖ + ‖v - α‖)
        ≤ (M₂ / 2) * (‖z₁ - α‖ + K_B * ‖z₁ - α‖) := by gcongr
      _ = (M₂ / 2) * (1 + K_B) * ‖z₁ - α‖ := by ring
      _ ≤ (M₂ / 2) * (1 + K_B) * (C₁ * e ^ 2) :=
          mul_le_mul_of_nonneg_left hz₁_bound (by positivity)
      _ = C_B * e ^ 2 := by rw [hCB_eq]; ring
  have hΔ_lt : C_Δ * e < r_H := by
    calc C_Δ * e < C_Δ * (r_H / C_Δ) := mul_lt_mul_of_pos_left (he_lt_ρ.trans_le hρ_H) hCΔ_pos
      _ = r_H := mul_div_cancel₀ r_H hCΔ_pos.ne'
  obtain ⟨hM_norm, hMJ_norm⟩ := firstOrder_frozenOp_bounds hC_H0 hH_tay hA_inv hK_pos.le
    hCA_pos.le hCB_pos.le he0 he1 hAinv_le hAJ hBJ (by rwa [← hCΔ_eq])
  rw [← hCΔ_eq] at hM_norm hMJ_norm
  have hSe2_le1 : S * e ^ 2 ≤ 1 := by
    calc S * e ^ 2 ≤ S * (1 / S) :=
          mul_le_mul_of_nonneg_left (he2_lt_ρ.le.trans hρ_S) hS_pos.le
      _ = 1 := mul_one_div_cancel hS_pos.ne'
  have hind := (swOpStep_induct_from hr1 hF_r hroot hM₂ (le_rfl : 1 ≤ 1) hz₁_lt_r
    (mul_nonneg hS_pos.le (sq_nonneg e)) hSe2_le1
    (by simpa [swOpStep_one] using hz₁_bound)
    (fun u hu0 hu ↦ by
      calc ‖((H (A.inverse.comp B_op)).comp A.inverse).comp J - 1‖ +
              ‖(H (A.inverse.comp B_op)).comp A.inverse‖ * (M₂ / 2) * u
          ≤ (C_H * C_Δ ^ 2 * (2 * K) * ‖J‖ + 2 * K * C_B + C_Δ * (2 * K * C_A)) * e ^ 2 +
              ((1 + C_Δ + C_H * C_Δ ^ 2) * (2 * K)) * (M₂ / 2) * (C₁ * e ^ 2) := by
            refine add_le_add hMJ_norm ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_right hM_norm (by positivity)) hu hu0
              (by positivity)
        _ = ((C_H * C_Δ ^ 2 * (2 * K) * ‖J‖ + 2 * K * C_B + C_Δ * (2 * K * C_A)) +
              ((1 + C_Δ + C_H * C_Δ ^ 2) * (2 * K)) * (M₂ / 2) * C₁) * e ^ 2 := by ring
        _ ≤ S * e ^ 2 := mul_le_mul_of_nonneg_right hS_ge (sq_nonneg e))
    (m - 1)).1
  rw [Nat.add_sub_of_le hm] at hind
  refine hind.trans_eq ?_
  rw [mul_pow, mul_mul_mul_comm, ← pow_succ', Nat.sub_add_cancel hm, ← pow_mul]

/-! ### 3. Local Convergence of `SW_m` and Newton's Method -/

/-- Node distinctness for Steffensen-type auxiliary points: when `β ≠ 0` and `F x ≠ 0`, the node
`x + β • F x` is distinct from `x`. -/
theorem add_smul_ne_self_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : E} {β : ℝ} (hβ : β ≠ 0) (hFx : F x ≠ 0) :
    x + β • F x ≠ x := by
  rw [ne_eq, add_eq_left]
  exact smul_ne_zero hβ hFx

private lemma norm_smul_id_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) :
    ‖c • ContinuousLinearMap.id ℝ E‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le

private lemma exists_ball_swIterates_full
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 2 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsFirstOrderWeight H (-1))
    (β δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swIterates F H m β δ x₀ k ∈ Metric.ball α δ₀) ∧
        (∀ k, (genocchiDivDiff F
          (swIterates F H m β δ x₀ k + β • F (swIterates F H m β δ x₀ k))
          (swIterates F H m β δ x₀ k)).IsInvertible) ∧
        HasQOrderAtLeast (swIterates F H m β δ x₀) α (2 * (m : ℝ)) ∧
        HasROrderAtLeast (swIterates F H m β δ x₀) α (2 * (m : ℝ)) := by
  let B : ℝ := max |β| |δ|
  have hB : 0 ≤ B := le_trans (abs_nonneg β) (le_max_left _ _)
  obtain ⟨ρ, hρ, C, hC, hρ_D, hstep⟩ :=
    exists_ball_swOpStep_firstOrder_le hD hα hF hroot hinv hH B hB hm
  let δ₀ : ℝ := min ρ (min 1 (1 / (2 * C)))
  have hδ₀_pos : 0 < δ₀ := lt_min hρ (lt_min zero_lt_one (by positivity))
  have hδ₀_ρ : δ₀ ≤ ρ := min_le_left _ _
  have hδ₀_1 : δ₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_C : C * δ₀ ≤ 1 / 2 := by
    have h1 : δ₀ ≤ 1 / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
    calc C * δ₀ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
      _ = 1 / 2 := by field_simp [hC.ne']
  have hβ_le : ‖β • ContinuousLinearMap.id ℝ E‖ ≤ B :=
    (norm_smul_id_le β).trans (le_max_left _ _)
  have hδ_le : ‖δ • ContinuousLinearMap.id ℝ E‖ ≤ B :=
    (norm_smul_id_le δ).trans (le_max_right _ _)
  refine ⟨δ₀, hδ₀_pos, (Metric.ball_subset_ball hδ₀_ρ).trans hρ_D, fun x₀ hx₀ ↦ ?_⟩
  let xSeq : ℕ → E := swIterates F H m β δ x₀
  have hone_step : ∀ y ∈ Metric.ball α δ₀,
      (genocchiDivDiff F (y + β • F y) y).IsInvertible ∧
      ‖swStep F H m β δ y - α‖ ≤ C * ‖y - α‖ ^ (2 * m) ∧
      ‖swStep F H m β δ y - α‖ ≤ (1 / 2 : ℝ) * ‖y - α‖ ∧
      swStep F H m β δ y ∈ Metric.ball α δ₀ := by
    intro y hy
    have hy_lt : ‖y - α‖ < δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hy_1 : ‖y - α‖ ≤ 1 := hy_lt.le.trans hδ₀_1
    have hst := hstep y (Metric.ball_subset_ball hδ₀_ρ hy) _ _ hβ_le hδ_le
    have hinv_y : (genocchiDivDiff F (y + β • F y) y).IsInvertible := by simpa using hst.1
    have hpow_bound : ‖swStep F H m β δ y - α‖ ≤ C * ‖y - α‖ ^ (2 * m) := by
      rw [swStep_def]; exact hst.2
    have hpow_le : ‖y - α‖ ^ (2 * m - 1) ≤ δ₀ := by
      calc ‖y - α‖ ^ (2 * m - 1) ≤ ‖y - α‖ ^ 1 :=
            pow_le_pow_of_le_one (norm_nonneg _) hy_1 (by omega)
        _ = ‖y - α‖ := pow_one _
        _ ≤ δ₀ := hy_lt.le
    have hhalf : ‖swStep F H m β δ y - α‖ ≤ (1 / 2 : ℝ) * ‖y - α‖ := by
      refine hpow_bound.trans ?_
      rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ, ← mul_assoc]
      calc (C * ‖y - α‖ ^ (2 * m - 1)) * ‖y - α‖
          ≤ (C * δ₀) * ‖y - α‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC.le) (norm_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ‖y - α‖ :=
            mul_le_mul_of_nonneg_right hδ₀_C (norm_nonneg _)
    have hmem : swStep F H m β δ y ∈ Metric.ball α δ₀ := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith [norm_nonneg (y - α)]
    exact ⟨hinv_y, hpow_bound, hhalf, hmem⟩
  have hmem_and_geom : ∀ k : ℕ,
      xSeq k ∈ Metric.ball α δ₀ ∧ ‖xSeq k - α‖ ≤ (1 / 2 : ℝ) ^ k * ‖x₀ - α‖ := by
    intro k
    induction k with
    | zero => simpa [xSeq] using hx₀
    | succ k ih =>
      have hs := hone_step (xSeq k) ih.1
      refine ⟨by simpa [xSeq, swIterates_succ] using hs.2.2.2, ?_⟩
      calc ‖xSeq (k + 1) - α‖ = ‖swStep F H m β δ (xSeq k) - α‖ := by
            simp [xSeq, swIterates_succ]
        _ ≤ (1 / 2 : ℝ) * ‖xSeq k - α‖ := hs.2.2.1
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖x₀ - α‖) :=
            mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖x₀ - α‖ := by rw [pow_succ']; ring
  have hhalf_tend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖x₀ - α‖) atTop (𝓝 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        |>.mul_const ‖x₀ - α‖)
  have htend : Tendsto xSeq atTop (𝓝 α) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhalf_tend
        (fun k ↦ norm_nonneg _) (fun k ↦ (hmem_and_geom k).2))
  have hQ : HasQOrderAtLeast xSeq α (2 * (m : ℝ)) := by
    rw [hasQOrderAtLeast_iff]
    refine ⟨htend, C, hC, 0, fun k _ ↦ ?_⟩
    have h1 := (hone_step (xSeq k) (hmem_and_geom k).1).2.1
    have hexp : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast]
    simpa [xSeq, swIterates_succ] using h1
  have hp_gt1 : 1 < 2 * (m : ℝ) := by
    have hm_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact ⟨fun k ↦ (hmem_and_geom k).1, fun k ↦ (hone_step (xSeq k) (hmem_and_geom k).1).1,
    hQ, hasROrderAtLeast_of_hasQOrderAtLeast hp_gt1 hQ⟩

/-- Local `2m`-order Q-convergence and R-convergence of `swIterates F H m β δ x₀` around a simple
zero `α` of a `C²` map `F` on a Banach space `E` under `IsFirstOrderWeight H (-1)`. -/
theorem exists_ball_hasQOrderAtLeast_swIterates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 2 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsFirstOrderWeight H (-1))
    (β δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swIterates F H m β δ x₀ k ∈ Metric.ball α δ₀) ∧
        HasQOrderAtLeast (swIterates F H m β δ x₀) α (2 * (m : ℝ)) ∧
        HasROrderAtLeast (swIterates F H m β δ x₀) α (2 * (m : ℝ)) := by
  obtain ⟨δ₀, hδ₀, hD_sub, h⟩ :=
    exists_ball_swIterates_full hD hα hF hroot hinv hH β δ hm
  exact ⟨δ₀, hδ₀, hD_sub, fun x₀ hx₀ ↦
    ⟨(h x₀ hx₀).1, (h x₀ hx₀).2.2.1, (h x₀ hx₀).2.2.2⟩⟩

/-- Finite-dimensional matrix-weight specialization of `exists_ball_hasQOrderAtLeast_swIterates`:
for `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` and a matrix weight function
`Hmat : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ` satisfying
`IsFirstOrderWeight Hmat (-1)`, the `m`-step iterates `swIterates F (ofMatrixWeightFun Hmat) m β δ`
converge locally with Q-order and R-order at least `2m`. -/
theorem exists_ball_hasQOrderAtLeast_swIterates_matrix
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ∈ D)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 2 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {Hmat : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hH : IsFirstOrderWeight Hmat (-1))
    (β δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swIterates F (ofMatrixWeightFun Hmat) m β δ x₀ k ∈ Metric.ball α δ₀) ∧
        HasQOrderAtLeast (swIterates F (ofMatrixWeightFun Hmat) m β δ x₀) α (2 * (m : ℝ)) ∧
        HasROrderAtLeast (swIterates F (ofMatrixWeightFun Hmat) m β δ x₀) α (2 * (m : ℝ)) :=
  exists_ball_hasQOrderAtLeast_swIterates hD hα hF hroot hinv
    (isFirstOrderWeight_ofMatrixWeightFun hH) β δ hm

/-- On a Banach space `E`, Newton's update `newtonStep F x` coincides with the `1`-step scheme
`swStep F H 1 0 0 x` for any weight function `H`, since `[x, x; F] = fderiv ℝ F x`. -/
theorem newtonStep_eq_swStep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : E → E) (H : (E →L[ℝ] E) → (E →L[ℝ] E)) (x : E) :
    newtonStep F x = swStep F H 1 0 0 x := by
  rw [newtonStep_def, swStep_def, swOpStep_one]
  simp [genocchiDivDiff_self]

/-- Local quadratic (`p = 2`) Q-order and R-order convergence of `newtonIterates F x₀` around a
simple zero `α` of a `C²` map `F` on a Banach space `E`. -/
theorem exists_ball_hasQOrderAtLeast_newtonIterates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 2 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, newtonIterates F x₀ k ∈ Metric.ball α δ₀) ∧
        (∀ k, (fderiv ℝ F (newtonIterates F x₀ k)).IsInvertible) ∧
        HasQOrderAtLeast (newtonIterates F x₀) α 2 ∧
        HasROrderAtLeast (newtonIterates F x₀) α 2 := by
  let H₀ := polyWeightFun (X := E →L[ℝ] E)
  have hH1 : IsFirstOrderWeight H₀ (-1) :=
    (isSecondOrderWeight_polyWeightFun (X := E →L[ℝ] E)).isFirstOrderWeight
  obtain ⟨δ₀, hδ₀, hδ₀_D, hconv⟩ :=
    exists_ball_swIterates_full hD hα hF hroot hinv hH1 0 0 (le_rfl : 1 ≤ 1)
  have hstepeq : newtonStep F = swStep F H₀ 1 0 0 := funext (newtonStep_eq_swStep F H₀)
  have hiteq : ∀ x₀, newtonIterates F x₀ = swIterates F H₀ 1 0 0 x₀ := fun x₀ ↦
    funext fun k ↦ by rw [newtonIterates_def, swIterates_def, hstepeq]
  refine ⟨δ₀, hδ₀, hδ₀_D, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨hmem, hinv_k, hQ, hR⟩ := hconv x₀ hx₀
  rw [hiteq x₀]
  refine ⟨hmem, fun k ↦ ?_, by simpa using hQ, by simpa using hR⟩
  simpa [genocchiDivDiff_self] using hinv_k k

/-! ### 4. Second-Order Weight Factorized Step Bounds (`C³` Maps) -/

private lemma secondOrder_frozenOp_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} {r_H C_H : ℝ} (hC_H0 : 0 ≤ C_H)
    (hH_tay : ∀ Δ : E →L[ℝ] E, ‖Δ‖ < r_H →
      ‖H (1 + Δ) - (1 + (-1 : ℝ) • Δ + (2 / 2 : ℝ) • (Δ * Δ))‖ ≤ C_H * ‖Δ‖ ^ 3)
    {A B_op J : E →L[ℝ] E} (hA_inv : A.IsInvertible) {K C_A C_B e : ℝ}
    (hK0 : 0 ≤ K) (hC_A0 : 0 ≤ C_A) (hC_B0 : 0 ≤ C_B) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hAinv_le : ‖A.inverse‖ ≤ 2 * K) (hAJ : ‖A - J‖ ≤ C_A * e) (hBJ : ‖B_op - J‖ ≤ C_B * e ^ 2)
    (hΔ_lt : 2 * K * (C_B + C_A) * e < r_H) :
    let M_op := (H (A.inverse.comp B_op)).comp A.inverse
    let C_Δ := 2 * K * (C_B + C_A)
    ‖M_op‖ ≤ (1 + C_Δ + C_Δ ^ 2 + C_H * C_Δ ^ 3) * (2 * K) ∧
      ‖M_op.comp J - 1‖ ≤
        (2 * K + C_Δ * (2 * K)) * ‖B_op - J‖ +
          (C_H * C_Δ ^ 3 * (2 * K) * ‖J‖ + C_Δ ^ 2 * (2 * K * C_A)) * e ^ 3 := by
  intro M_op C_Δ
  let Δ : E →L[ℝ] E := A.inverse * B_op - 1
  have hAA : A.inverse * A = 1 := hA_inv.inverse_comp_self
  have hΔ_eq : Δ = A.inverse * (B_op - A) := by simp [Δ, mul_sub, hAA]
  have hBA : ‖B_op - A‖ ≤ (C_B + C_A) * e := by
    calc ‖B_op - A‖ = ‖(B_op - J) - (A - J)‖ := by congr 1; abel
      _ ≤ ‖B_op - J‖ + ‖A - J‖ := norm_sub_le _ _
      _ ≤ C_B * e ^ 2 + C_A * e := add_le_add hBJ hAJ
      _ ≤ C_B * e + C_A * e := by gcongr; nlinarith
      _ = (C_B + C_A) * e := by ring
  have hΔ_norm : ‖Δ‖ ≤ C_Δ * e := by
    rw [hΔ_eq]
    calc ‖A.inverse * (B_op - A)‖ ≤ ‖A.inverse‖ * ‖B_op - A‖ := norm_mul_le _ _
      _ ≤ (2 * K) * ((C_B + C_A) * e) :=
          mul_le_mul hAinv_le hBA (norm_nonneg _) (by positivity)
      _ = C_Δ * e := by ring
  have h1Δ : A.inverse.comp B_op = 1 + Δ := by
    change A.inverse * B_op = 1 + (A.inverse * B_op - 1); abel
  have htay := hH_tay Δ (hΔ_norm.trans_lt hΔ_lt)
  have hT2 : (1 : E →L[ℝ] E) + (-1 : ℝ) • Δ + (2 / 2 : ℝ) • (Δ * Δ) = 1 - Δ + Δ * Δ := by
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), one_smul, neg_one_smul]; abel
  rw [hT2] at htay
  have hC_Δ0 : 0 ≤ C_Δ := by positivity
  have hΔ_le_C : ‖Δ‖ ≤ C_Δ := hΔ_norm.trans (mul_le_of_le_one_right hC_Δ0 he1)
  have hΔ2_le : ‖Δ * Δ‖ ≤ C_Δ ^ 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hΔ_le_C hΔ_le_C (norm_nonneg _) hC_Δ0).trans_eq (by ring))
  have hH_norm : ‖H (1 + Δ)‖ ≤ 1 + C_Δ + C_Δ ^ 2 + C_H * C_Δ ^ 3 := by
    calc ‖H (1 + Δ)‖ = ‖(1 - Δ + Δ * Δ) + (H (1 + Δ) - (1 - Δ + Δ * Δ))‖ := by congr 1; abel
      _ ≤ ‖(1 : E →L[ℝ] E) - Δ + Δ * Δ‖ + ‖H (1 + Δ) - (1 - Δ + Δ * Δ)‖ := norm_add_le _ _
      _ ≤ (‖(1 : E →L[ℝ] E) - Δ‖ + ‖Δ * Δ‖) + C_H * ‖Δ‖ ^ 3 :=
          add_le_add (norm_add_le _ _) htay
      _ ≤ ((‖(1 : E →L[ℝ] E)‖ + ‖Δ‖) + ‖Δ * Δ‖) + C_H * ‖Δ‖ ^ 3 :=
          add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ ((1 + C_Δ) + C_Δ ^ 2) + C_H * C_Δ ^ 3 := by
          have h1 : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          gcongr
      _ = 1 + C_Δ + C_Δ ^ 2 + C_H * C_Δ ^ 3 := by ring
  have hM_norm : ‖M_op‖ ≤ (1 + C_Δ + C_Δ ^ 2 + C_H * C_Δ ^ 3) * (2 * K) := by
    change ‖H (A.inverse.comp B_op) * A.inverse‖ ≤ _
    rw [h1Δ]
    exact (norm_mul_le _ _).trans (mul_le_mul hH_norm hAinv_le (norm_nonneg _) (by positivity))
  have hquad_id := weight_quad_comp_inv_sub_id_eq (J := J) (B := B_op) hAA
  have hdecomp : M_op.comp J - 1 =
      ((H (1 + Δ) - (1 - Δ + Δ * Δ)) * A.inverse) * J +
        (((1 - Δ + Δ * Δ) * A.inverse) * J - 1) := by
    change (H (A.inverse.comp B_op) * A.inverse) * J - 1 = _
    rw [h1Δ, sub_mul, sub_mul]; abel
  refine ⟨hM_norm, ?_⟩
  rw [hdecomp, hquad_id]
  have ht1 : ‖((H (1 + Δ) - (1 - Δ + Δ * Δ)) * A.inverse) * J‖ ≤
      (C_H * C_Δ ^ 3 * (2 * K) * ‖J‖) * e ^ 3 := by
    calc ‖((H (1 + Δ) - (1 - Δ + Δ * Δ)) * A.inverse) * J‖
        ≤ ‖H (1 + Δ) - (1 - Δ + Δ * Δ)‖ * ‖A.inverse‖ * ‖J‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (C_H * ‖Δ‖ ^ 3) * (2 * K) * ‖J‖ := by gcongr
      _ ≤ (C_H * (C_Δ * e) ^ 3) * (2 * K) * ‖J‖ := by gcongr
      _ = (C_H * C_Δ ^ 3 * (2 * K) * ‖J‖) * e ^ 3 := by ring
  have ht2 : ‖A.inverse * (J - B_op)‖ ≤ (2 * K) * ‖B_op - J‖ := by
    calc ‖A.inverse * (J - B_op)‖ ≤ ‖A.inverse‖ * ‖J - B_op‖ := norm_mul_le _ _
      _ = ‖A.inverse‖ * ‖B_op - J‖ := by rw [norm_sub_rev]
      _ ≤ (2 * K) * ‖B_op - J‖ := mul_le_mul_of_nonneg_right hAinv_le (norm_nonneg _)
  have ht3 : ‖(A.inverse * (B_op - A)) *
        (A.inverse * (B_op - J) - (A.inverse * (B_op - A)) * (A.inverse * (A - J)))‖ ≤
      (C_Δ * (2 * K)) * ‖B_op - J‖ + (C_Δ ^ 2 * (2 * K * C_A)) * e ^ 3 := by
    rw [← hΔ_eq, mul_sub]
    have hp1 : ‖Δ * (A.inverse * (B_op - J))‖ ≤ (C_Δ * (2 * K)) * ‖B_op - J‖ := by
      calc ‖Δ * (A.inverse * (B_op - J))‖ ≤ ‖Δ‖ * (‖A.inverse‖ * ‖B_op - J‖) :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ C_Δ * ((2 * K) * ‖B_op - J‖) :=
            mul_le_mul hΔ_le_C (mul_le_mul_of_nonneg_right hAinv_le (norm_nonneg _))
              (by positivity) hC_Δ0
        _ = (C_Δ * (2 * K)) * ‖B_op - J‖ := by ring
    have hp2 : ‖Δ * (Δ * (A.inverse * (A - J)))‖ ≤ (C_Δ ^ 2 * (2 * K * C_A)) * e ^ 3 := by
      have hA_part : ‖A.inverse * (A - J)‖ ≤ (2 * K * C_A) * e :=
        (norm_mul_le _ _).trans ((mul_le_mul hAinv_le hAJ (norm_nonneg _) (by positivity)).trans_eq
          (by ring))
      have hΔA : ‖Δ * (A.inverse * (A - J))‖ ≤ (C_Δ * (2 * K * C_A)) * e ^ 2 :=
        (norm_mul_le _ _).trans ((mul_le_mul hΔ_norm hA_part (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
      exact (norm_mul_le _ _).trans ((mul_le_mul hΔ_norm hΔA (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    exact (norm_sub_le _ _).trans (add_le_add hp1 hp2)
  calc ‖((H (1 + Δ) - (1 - Δ + Δ * Δ)) * A.inverse) * J +
          (A.inverse * (J - B_op) + (A.inverse * (B_op - A)) *
            (A.inverse * (B_op - J) - (A.inverse * (B_op - A)) * (A.inverse * (A - J))))‖
      ≤ ‖((H (1 + Δ) - (1 - Δ + Δ * Δ)) * A.inverse) * J‖ +
          (‖A.inverse * (J - B_op)‖ +
            ‖(A.inverse * (B_op - A)) *
              (A.inverse * (B_op - J) - (A.inverse * (B_op - A)) * (A.inverse * (A - J)))‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (C_H * C_Δ ^ 3 * (2 * K) * ‖J‖) * e ^ 3 +
          ((2 * K) * ‖B_op - J‖ +
            ((C_Δ * (2 * K)) * ‖B_op - J‖ + (C_Δ ^ 2 * (2 * K * C_A)) * e ^ 3)) :=
        add_le_add ht1 (add_le_add ht2 ht3)
    _ = (2 * K + C_Δ * (2 * K)) * ‖B_op - J‖ +
          (C_H * C_Δ ^ 3 * (2 * K) * ‖J‖ + C_Δ ^ 2 * (2 * K * C_A)) * e ^ 3 := by ring

private lemma exists_secondOrder_step_setup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > 0, ∃ ρ₀ > 0, ∃ M₂ > 0, ∃ C₁ > 0, ∃ M_bd > 0, ∃ C_ME1 > 0, ∃ C_ME2 > 0,
      r ≤ 1 ∧ ρ₀ ≤ r ∧ ρ₀ ≤ 1 ∧ Metric.ball α r ⊆ D ∧
      ContDiffOn ℝ 2 F (Metric.ball α r) ∧
      (∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂) ∧
      ∀ x ∈ Metric.ball α ρ₀, ∀ β δ : E →L[ℝ] E, ‖β‖ ≤ B → ‖δ‖ ≤ B →
        let J := fderiv ℝ F α
        let e := ‖x - α‖
        let E₁ := ‖(1 : E →L[ℝ] E) + β.comp J‖ * e ^ 2 + e ^ 3
        let E₂ := ‖(2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp J‖ *
          ‖(1 : E →L[ℝ] E) + β.comp J‖ * e ^ 2 + e ^ 3
        let Dwx := genocchiDivDiff F (x + β (F x)) x
        let z₁ := x - Dwx.inverse (F x)
        let Dzv := genocchiDivDiff F z₁ (z₁ + δ (F z₁))
        let M_op := (H (Dwx.inverse.comp Dzv)).comp Dwx.inverse
        ‖z₁ - α‖ ≤ C₁ * E₁ ∧ ‖M_op‖ ≤ M_bd ∧
          ‖M_op.comp J - 1‖ ≤ C_ME1 * E₁ ∧ ‖M_op.comp J - 1‖ ≤ C_ME2 * E₂ := by
  obtain ⟨r₀, hr₀, M₂₀, hM₂₀, M₃, hM₃₀, hball₀, hM₂₀_bd, hM₃_bd⟩ :=
    exists_ball_norm_fderiv_two_three_le hD hα hF
  obtain ⟨r_H, hr_H, C_H, hC_H0, hH_tay⟩ := norm_weight_taylor2_le hH
  let r : ℝ := min 1 r₀
  have hr : 0 < r := lt_min zero_lt_one hr₀
  have hr1 : r ≤ 1 := min_le_left _ _
  have hsub_r₀ : Metric.ball α r ⊆ Metric.ball α r₀ := Metric.ball_subset_ball (min_le_right _ _)
  have hball_D : Metric.ball α r ⊆ D := hsub_r₀.trans hball₀
  have hF3_r : ContDiffOn ℝ 3 F (Metric.ball α r) := hF.mono hball_D
  have hF2_r : ContDiffOn ℝ 2 F (Metric.ball α r) := hF3_r.of_le (by norm_num)
  let M₂ : ℝ := M₂₀ + 1
  have hM₂_pos : 0 < M₂ := by positivity
  have hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂ := fun z hz ↦
    (hM₂₀_bd z (hsub_r₀ hz)).trans (le_add_of_nonneg_right zero_le_one)
  have hM₃ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z‖ ≤ M₃ := fun z hz ↦
    hM₃_bd z (hsub_r₀ hz)
  let J := fderiv ℝ F α
  let S₂ := fderiv ℝ (fderiv ℝ F) α
  have hS₂_le : ‖S₂‖ ≤ M₂ := hM₂ α (Metric.mem_ball_self hr)
  obtain ⟨L, hL_pos, hL_eq⟩ : ∃ L > 0, L = ‖J‖ + M₂ / 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨K_B, hKB_ge1, hKB_pos, hKB_eq⟩ : ∃ K_B, 1 ≤ K_B ∧ 0 < K_B ∧ K_B = 1 + B * L :=
    ⟨1 + B * L, le_add_of_nonneg_right (by positivity), by positivity, rfl⟩
  obtain ⟨K, hK_pos, hK_eq⟩ : ∃ K > 0, K = ‖J.inverse‖ + 1 := ⟨_, by positivity, rfl⟩
  obtain ⟨C_A, hCA_pos, hCA_eq⟩ : ∃ C_A > 0, C_A = (M₂ / 2) * (K_B + 1) := ⟨_, by positivity, rfl⟩
  obtain ⟨C_diff, hCdiff_nonneg, hCdiff_eq⟩ :
      ∃ C_diff ≥ 0, C_diff = (M₂ / 2) * (B * M₂ / 2) + (M₃ / 2) * ((K_B + 1) ^ 2 + 1) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C₁, hC1_pos, hC1_1, hC1_2⟩ :
      ∃ C₁ > 0, K * M₂ ≤ C₁ ∧ 2 * K * C_diff ≤ C₁ :=
    ⟨K * M₂ + 2 * K * C_diff + 1, by positivity,
      by linarith [show 0 ≤ 2 * K * C_diff by positivity],
      by linarith [show 0 ≤ K * M₂ by positivity]⟩
  obtain ⟨Q_B, hQB_ge1, hQB_pos, hQB_eq⟩ : ∃ Q_B, 1 ≤ Q_B ∧ 0 < Q_B ∧ Q_B = 2 + B * ‖J‖ :=
    ⟨2 + B * ‖J‖, by linarith [mul_nonneg hB (norm_nonneg J)], by positivity, rfl⟩
  obtain ⟨C_zv2, hCzv2_nonneg, hCzv2_eq⟩ :
      ∃ C_zv2 ≥ 0, C_zv2 = (M₂ / 2) * (B * M₂ / 2) + (M₃ / 2) * (1 + K_B) ^ 2 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_BE1, hCBE1_pos, hCBE1_ge⟩ :
      ∃ C_BE1 > 0, (M₂ / 2) * Q_B * C₁ + C_zv2 * (C₁ ^ 2 * Q_B) ≤ C_BE1 :=
    ⟨_, by positivity, le_of_lt (lt_add_one _)⟩
  obtain ⟨C_BE2, hCBE2_pos, hCBE2_ge⟩ :
      ∃ C_BE2 > 0, (M₂ / 2) * (C₁ * Q_B) + C_zv2 * (C₁ * Q_B) ^ 2 ≤ C_BE2 :=
    ⟨_, by positivity, le_of_lt (lt_add_one _)⟩
  obtain ⟨C_B, hCB_pos, hCB_eq⟩ : ∃ C_B > 0, C_B = C_BE1 * Q_B := ⟨_, by positivity, rfl⟩
  obtain ⟨C_Δ, hCΔ_pos, hCΔ_eq⟩ : ∃ C_Δ > 0, C_Δ = 2 * K * (C_B + C_A) := ⟨_, by positivity, rfl⟩
  obtain ⟨M_bd, hMbd_pos, hMbd_ge⟩ :
      ∃ M_bd > 0, (1 + C_Δ + C_Δ ^ 2 + C_H * C_Δ ^ 3) * (2 * K) ≤ M_bd :=
    ⟨_, by positivity, le_of_lt (lt_add_one _)⟩
  obtain ⟨C_M1, hCM1_pos, hCM1_eq⟩ : ∃ C_M1 > 0, C_M1 = 2 * K + C_Δ * (2 * K) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_M2, hCM2_nonneg, hCM2_eq⟩ :
      ∃ C_M2 ≥ 0, C_M2 = C_H * C_Δ ^ 3 * (2 * K) * ‖J‖ + C_Δ ^ 2 * (2 * K * C_A) :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_ME1, hCME1_pos, hCME1_ge⟩ : ∃ C_ME1 > 0, C_M1 * C_BE1 + C_M2 ≤ C_ME1 :=
    ⟨_, by positivity, le_of_lt (lt_add_one _)⟩
  obtain ⟨C_ME2, hCME2_pos, hCME2_ge⟩ : ∃ C_ME2 > 0, C_M1 * C_BE2 + C_M2 ≤ C_ME2 :=
    ⟨_, by positivity, le_of_lt (lt_add_one _)⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_KB, hρ₀_inv, hρ₀_z, hρ₀_H, hρ₀_1, _⟩ := exists_pos_le6
    (div_pos hr hKB_pos) (by positivity : 0 < 1 / (2 * K * C_A))
    (div_pos hr (mul_pos hKB_pos (mul_pos hC1_pos hQB_pos)))
    (div_pos hr_H hCΔ_pos) zero_lt_one zero_lt_one
  have hρ₀_r : ρ₀ ≤ r := hρ₀_KB.trans (div_le_self hr.le hKB_ge1)
  refine ⟨r, hr, ρ₀, hρ₀_pos, M₂, hM₂_pos, C₁, hC1_pos, M_bd, hMbd_pos, C_ME1, hCME1_pos,
    C_ME2, hCME2_pos, hr1, hρ₀_r, hρ₀_1, hball_D, hF2_r, hM₂, fun x hx β δ hβ hδ ↦ ?_⟩
  intro _ _ E₁ E₂ w_op z₁ Dzv M_op
  let e : ℝ := ‖x - α‖
  let β_err : ℝ := ‖(1 : E →L[ℝ] E) + β.comp J‖
  let δ_err : ℝ := ‖(2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp J‖
  have he_lt : e < ρ₀ := by simpa [e, Metric.mem_ball, dist_eq_norm] using hx
  have he0 : 0 ≤ e := norm_nonneg _
  have he1 : e ≤ 1 := he_lt.le.trans hρ₀_1
  have hβ_err_le : β_err ≤ 1 + B * ‖J‖ := by
    calc ‖(1 : E →L[ℝ] E) + β.comp J‖
        ≤ ‖(1 : E →L[ℝ] E)‖ + ‖β.comp J‖ := norm_add_le _ _
      _ ≤ 1 + ‖β‖ * ‖J‖ := add_le_add ContinuousLinearMap.norm_id_le
          (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 + B * ‖J‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))
  have h2id : ‖(2 : ℝ) • (1 : E →L[ℝ] E)‖ ≤ 2 :=
    (norm_smul_id_le (E := E) 2).trans_eq (by norm_num)
  have hδ_err_le : δ_err ≤ Q_B := by
    calc ‖(2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp J‖
        ≤ ‖(2 : ℝ) • (1 : E →L[ℝ] E)‖ + ‖δ.comp J‖ := norm_add_le _ _
      _ ≤ 2 + ‖δ‖ * ‖J‖ := add_le_add h2id (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 2 + B * ‖J‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))
      _ = Q_B := hQB_eq.symm
  have he3_le : e ^ 3 ≤ e ^ 2 := pow_three_le_sq_of_le_one he1
  have hE1_le : E₁ ≤ Q_B * e ^ 2 := by
    calc β_err * e ^ 2 + e ^ 3 ≤ (1 + B * ‖J‖) * e ^ 2 + 1 * e ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hβ_err_le (sq_nonneg e)) (by linarith)
      _ = Q_B * e ^ 2 := by rw [hQB_eq]; ring
  have hx_r : x ∈ Metric.ball α r := Metric.ball_subset_ball hρ₀_r hx
  have hα_r : α ∈ Metric.ball α r := Metric.mem_ball_self hr
  obtain ⟨hFx, hDxα, hFx_norm⟩ := secant_eq_and_norm_le hr1 hF2_r hroot hM₂ hx_r
  have hFx_L : ‖F x‖ ≤ L * e := by rwa [hL_eq]
  have hKBe_lt_r : K_B * e < r := by
    calc K_B * e < K_B * (r / K_B) := mul_lt_mul_of_pos_left (he_lt.trans_le hρ₀_KB) hKB_pos
      _ = r := mul_div_cancel₀ r hKB_pos.ne'
  obtain ⟨hw_crude0, hw_r⟩ := node_mem_ball_and_norm_le hFx_L hβ (by rwa [← hKB_eq])
  have hw_crude : ‖(x + β (F x)) - α‖ ≤ K_B * e := by rwa [hKB_eq]
  let w := x + β (F x)
  have hw_sharp : ‖w - α‖ ≤ β_err * e + (B * M₂ / 2) * e ^ 2 := by
    let D_xα := genocchiDivDiff F x α
    have hw_eq : w - α = ((1 : E →L[ℝ] E) + β.comp J) (x - α) + β ((D_xα - J) (x - α)) := by
      dsimp only [w]
      rw [hFx, add_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply, sub_apply, β.map_sub]
      abel
    rw [hw_eq]
    calc ‖((1 : E →L[ℝ] E) + β.comp J) (x - α) + β ((D_xα - J) (x - α))‖
        ≤ ‖((1 : E →L[ℝ] E) + β.comp J) (x - α)‖ + ‖β ((D_xα - J) (x - α))‖ := norm_add_le _ _
      _ ≤ β_err * e + ‖β‖ * (‖D_xα - J‖ * e) := add_le_add (ContinuousLinearMap.le_opNorm _ _)
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
      _ ≤ β_err * e + B * (((M₂ / 2) * e) * e) :=
          add_le_add le_rfl (mul_le_mul hβ (mul_le_mul_of_nonneg_right hDxα he0)
            (mul_nonneg (norm_nonneg _) he0) hB)
      _ = β_err * e + (B * M₂ / 2) * e ^ 2 := by ring
  let A := genocchiDivDiff F w x
  have hAJ : ‖A - J‖ ≤ C_A * e := by
    refine (norm_genocchiDivDiff_sub_fderiv_le hF2_r hM₂ hw_r hx_r).trans ?_
    calc (M₂ / 2) * (‖w - α‖ + e) ≤ (M₂ / 2) * (K_B * e + e) := by gcongr
      _ = C_A * e := by rw [hCA_eq]; ring
  have hinv_cond : K * ((M₂ / 2) * (‖w - α‖ + e)) ≤ 1 / 2 := by
    calc K * ((M₂ / 2) * (‖w - α‖ + e)) ≤ K * ((M₂ / 2) * (K_B * e + e)) := by gcongr
      _ = (K * C_A) * e := by rw [hCA_eq]; ring
      _ ≤ (K * C_A) * (1 / (2 * K * C_A)) :=
          mul_le_mul_of_nonneg_left (he_lt.le.trans hρ₀_inv) (by positivity)
      _ = 1 / 2 := by field_simp [hK_pos.ne', hCA_pos.ne']
  obtain ⟨hA_inv, hAinv_le⟩ :=
    inv_genocchi_and_norm_le hF2_r hM₂ hinv
      ((le_add_of_nonneg_right zero_le_one).trans_eq hK_eq.symm) hw_r hx_r hinv_cond
  have hz₁_E1 : ‖z₁ - α‖ ≤ C₁ * E₁ := by
    let D_xα := genocchiDivDiff F x α
    let R_wx := A - J - (1 / 2 : ℝ) • S₂ ((w - α) + (x - α))
    let R_xα := D_xα - J - (1 / 2 : ℝ) • S₂ ((x - α) + (α - α))
    have hR_wx : ‖R_wx‖ ≤ (M₃ / 2) * (K_B + 1) ^ 2 * e ^ 2 := by
      refine (norm_genocchiDivDiff_sub_secondDeriv_le hF3_r hM₃ hw_r hx_r).trans ?_
      have hsum : ‖w - α‖ + e ≤ (K_B + 1) * e := by linarith
      calc (M₃ / 2) * (‖w - α‖ + e) ^ 2
          ≤ (M₃ / 2) * ((K_B + 1) * e) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) (by positivity)
        _ = (M₃ / 2) * (K_B + 1) ^ 2 * e ^ 2 := by ring
    have hR_xα : ‖R_xα‖ ≤ (M₃ / 2) * e ^ 2 := by
      simpa [R_xα, D_xα, sub_self, norm_zero, add_zero] using
        norm_genocchiDivDiff_sub_secondDeriv_le hF3_r hM₃ hx_r hα_r
    have hAD_eq : A - D_xα = (1 / 2 : ℝ) • S₂ (w - α) + (R_wx - R_xα) := by
      dsimp only [R_wx, R_xα]; rw [sub_self, add_zero, S₂.map_add, smul_add]; abel
    have hAD_norm : ‖A - D_xα‖ ≤ (M₂ / 2) * β_err * e + C_diff * e ^ 2 := by
      rw [hAD_eq]
      have hS_part : ‖(1 / 2 : ℝ) • S₂ (w - α)‖ ≤
          (M₂ / 2) * (β_err * e + (B * M₂ / 2) * e ^ 2) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        calc (1 / 2 : ℝ) * ‖S₂ (w - α)‖ ≤ (1 / 2) * (‖S₂‖ * ‖w - α‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
          _ ≤ (1 / 2) * (M₂ * (β_err * e + (B * M₂ / 2) * e ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hS₂_le hw_sharp (norm_nonneg _) hM₂_pos.le) (by norm_num)
          _ = (M₂ / 2) * (β_err * e + (B * M₂ / 2) * e ^ 2) := by ring
      calc ‖(1 / 2 : ℝ) • S₂ (w - α) + (R_wx - R_xα)‖
          ≤ ‖(1 / 2 : ℝ) • S₂ (w - α)‖ + (‖R_wx‖ + ‖R_xα‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
        _ ≤ (M₂ / 2) * (β_err * e + (B * M₂ / 2) * e ^ 2) +
              ((M₃ / 2) * (K_B + 1) ^ 2 * e ^ 2 + (M₃ / 2) * e ^ 2) :=
            add_le_add hS_part (add_le_add hR_wx hR_xα)
        _ = (M₂ / 2) * β_err * e + C_diff * e ^ 2 := by rw [hCdiff_eq]; ring
    calc ‖z₁ - α‖ ≤ ‖A.inverse‖ * ‖A - D_xα‖ * e := first_substep_norm_le hA_inv hFx
      _ ≤ (2 * K) * ((M₂ / 2) * β_err * e + C_diff * e ^ 2) * e :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hAinv_le hAD_norm (norm_nonneg _) (by positivity)) he0
      _ = (K * M₂) * (β_err * e ^ 2) + (2 * K * C_diff) * e ^ 3 := by ring
      _ ≤ C₁ * (β_err * e ^ 2) + C₁ * e ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right hC1_1 (by positivity))
            (mul_le_mul_of_nonneg_right hC1_2 (by positivity))
      _ = C₁ * E₁ := by dsimp [E₁]; ring
  have he2_lt_ρ₀ : e ^ 2 < ρ₀ := pow_two_lt_of_le_one he0 he1 he_lt
  have hz₁_crude_lt_r : K_B * (C₁ * (Q_B * e ^ 2)) < r := by
    calc K_B * (C₁ * (Q_B * e ^ 2)) = (K_B * (C₁ * Q_B)) * e ^ 2 := by ring
      _ < (K_B * (C₁ * Q_B)) * (r / (K_B * (C₁ * Q_B))) :=
          mul_lt_mul_of_pos_left (he2_lt_ρ₀.trans_le hρ₀_z) (by positivity)
      _ = r := mul_div_cancel₀ r (by positivity)
  have hz₁_lt_r : ‖z₁ - α‖ < r :=
    (hz₁_E1.trans (mul_le_mul_of_nonneg_left hE1_le hC1_pos.le)).trans_lt
      ((le_mul_of_one_le_left (by positivity) hKB_ge1).trans_lt hz₁_crude_lt_r)
  have hz₁_r : z₁ ∈ Metric.ball α r := Metric.mem_ball.mpr (by rwa [dist_eq_norm])
  obtain ⟨hFz₁, hDz₁α, hFz₁_norm⟩ := secant_eq_and_norm_le hr1 hF2_r hroot hM₂ hz₁_r
  have hFz₁_L : ‖F z₁‖ ≤ L * ‖z₁ - α‖ := by rwa [hL_eq]
  obtain ⟨hv_crude0, hv_r⟩ := node_mem_ball_and_norm_le hFz₁_L hδ (by
    rw [← hKB_eq]
    exact (mul_le_mul_of_nonneg_left
      (hz₁_E1.trans (mul_le_mul_of_nonneg_left hE1_le hC1_pos.le)) hKB_pos.le).trans_lt
      hz₁_crude_lt_r)
  have hv_crude : ‖(z₁ + δ (F z₁)) - α‖ ≤ K_B * ‖z₁ - α‖ := by rwa [hKB_eq]
  let v := z₁ + δ (F z₁)
  let ez := ‖z₁ - α‖
  have hBJ_sharp : ‖Dzv - J‖ ≤ (M₂ / 2) * δ_err * ez + C_zv2 * ez ^ 2 := by
    let D_z₁α := genocchiDivDiff F z₁ α
    have hzv_eq : (z₁ - α) + (v - α) =
        ((2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp J) (z₁ - α) + δ ((D_z₁α - J) (z₁ - α)) := by
      dsimp only [v]
      rw [hFz₁, add_apply, smul_apply,
        one_apply_eq_self, two_smul, ContinuousLinearMap.comp_apply, sub_apply, δ.map_sub]
      abel
    have hzv_norm : ‖(z₁ - α) + (v - α)‖ ≤ δ_err * ez + (B * M₂ / 2) * ez ^ 2 := by
      rw [hzv_eq]
      calc ‖((2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp J) (z₁ - α) + δ ((D_z₁α - J) (z₁ - α))‖
          ≤ ‖((2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp J) (z₁ - α)‖ +
              ‖δ ((D_z₁α - J) (z₁ - α))‖ := norm_add_le _ _
        _ ≤ δ_err * ez + ‖δ‖ * (‖D_z₁α - J‖ * ez) :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _)
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)))
        _ ≤ δ_err * ez + B * (((M₂ / 2) * ez) * ez) :=
            add_le_add le_rfl (mul_le_mul hδ
              (mul_le_mul_of_nonneg_right hDz₁α (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB)
        _ = δ_err * ez + (B * M₂ / 2) * ez ^ 2 := by ring
    let R_zv := Dzv - J - (1 / 2 : ℝ) • S₂ ((z₁ - α) + (v - α))
    have hR_zv : ‖R_zv‖ ≤ (M₃ / 2) * (1 + K_B) ^ 2 * ez ^ 2 := by
      refine (norm_genocchiDivDiff_sub_secondDeriv_le hF3_r hM₃ hz₁_r hv_r).trans ?_
      have hsum : ez + ‖v - α‖ ≤ (1 + K_B) * ez := by linarith
      calc (M₃ / 2) * (ez + ‖v - α‖) ^ 2 ≤ (M₃ / 2) * ((1 + K_B) * ez) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 2) (by positivity)
        _ = (M₃ / 2) * (1 + K_B) ^ 2 * ez ^ 2 := by ring
    have hB_eq : Dzv - J = (1 / 2 : ℝ) • S₂ ((z₁ - α) + (v - α)) + R_zv := by
      dsimp only [R_zv]; abel
    rw [hB_eq]
    have hS_part : ‖(1 / 2 : ℝ) • S₂ ((z₁ - α) + (v - α))‖ ≤
        (M₂ / 2) * (δ_err * ez + (B * M₂ / 2) * ez ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc (1 / 2 : ℝ) * ‖S₂ ((z₁ - α) + (v - α))‖
          ≤ (1 / 2) * (M₂ * (δ_err * ez + (B * M₂ / 2) * ez ^ 2)) :=
            mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hS₂_le hzv_norm (norm_nonneg _) hM₂_pos.le)) (by norm_num)
        _ = (M₂ / 2) * (δ_err * ez + (B * M₂ / 2) * ez ^ 2) := by ring
    calc ‖(1 / 2 : ℝ) • S₂ ((z₁ - α) + (v - α)) + R_zv‖
        ≤ (M₂ / 2) * (δ_err * ez + (B * M₂ / 2) * ez ^ 2) + (M₃ / 2) * (1 + K_B) ^ 2 * ez ^ 2 :=
          (norm_add_le _ _).trans (add_le_add hS_part hR_zv)
      _ = (M₂ / 2) * δ_err * ez + C_zv2 * ez ^ 2 := by rw [hCzv2_eq]; ring
  have hBJ_E1 : ‖Dzv - J‖ ≤ C_BE1 * E₁ := by
    have hez_1 : ez ≤ C₁ * Q_B := by
      have he2_le1 : e ^ 2 ≤ 1 := by
        calc e ^ 2 = e * e := sq e
          _ ≤ 1 * 1 := mul_le_mul he1 he1 he0 zero_le_one
          _ = 1 := one_mul 1
      calc ez ≤ C₁ * (Q_B * e ^ 2) := hz₁_E1.trans (mul_le_mul_of_nonneg_left hE1_le hC1_pos.le)
        _ ≤ C₁ * (Q_B * 1) := by gcongr
        _ = C₁ * Q_B := by ring
    have hez_sq : ez ^ 2 ≤ (C₁ ^ 2 * Q_B) * E₁ := by
      calc ez ^ 2 = ez * ez := sq ez
        _ ≤ (C₁ * Q_B) * (C₁ * E₁) :=
            mul_le_mul hez_1 hz₁_E1 (norm_nonneg _) (by positivity)
        _ = (C₁ ^ 2 * Q_B) * E₁ := by ring
    calc ‖Dzv - J‖ ≤ (M₂ / 2) * δ_err * ez + C_zv2 * ez ^ 2 := hBJ_sharp
      _ ≤ (M₂ / 2) * Q_B * (C₁ * E₁) + C_zv2 * ((C₁ ^ 2 * Q_B) * E₁) :=
          add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hδ_err_le (by positivity)) hz₁_E1
            (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left (by simpa [sq] using hez_sq) (by positivity))
      _ = ((M₂ / 2) * Q_B * C₁ + C_zv2 * (C₁ ^ 2 * Q_B)) * E₁ := by ring
      _ ≤ C_BE1 * E₁ := mul_le_mul_of_nonneg_right hCBE1_ge (by positivity)
  have hBJ_E2 : ‖Dzv - J‖ ≤ C_BE2 * E₂ := by
    have h1 : δ_err * ez ≤ (C₁ * Q_B) * E₂ := by
      calc δ_err * ez ≤ δ_err * (C₁ * (β_err * e ^ 2 + e ^ 3)) :=
            mul_le_mul_of_nonneg_left hz₁_E1 (norm_nonneg _)
        _ = C₁ * (1 * (δ_err * β_err * e ^ 2) + δ_err * e ^ 3) := by ring
        _ ≤ C₁ * (Q_B * (δ_err * β_err * e ^ 2) + Q_B * e ^ 3) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hQB_ge1 (by positivity))
              (mul_le_mul_of_nonneg_right hδ_err_le (by positivity))) hC1_pos.le
        _ = (C₁ * Q_B) * E₂ := by dsimp [E₂]; ring
    have h2 : ez ^ 2 ≤ (C₁ * Q_B) ^ 2 * E₂ := by
      have hez_e2 : ez ≤ (C₁ * Q_B) * e ^ 2 :=
        (hz₁_E1.trans (mul_le_mul_of_nonneg_left hE1_le hC1_pos.le)).trans_eq (by ring)
      have he4_le : e ^ 4 ≤ E₂ :=
        (pow_four_le_three_of_le_one he0 he1).trans (le_add_of_nonneg_left (by positivity))
      calc ez ^ 2 ≤ ((C₁ * Q_B) * e ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hez_e2 2
        _ = (C₁ * Q_B) ^ 2 * e ^ 4 := by ring
        _ ≤ (C₁ * Q_B) ^ 2 * E₂ := mul_le_mul_of_nonneg_left he4_le (by positivity)
    calc ‖Dzv - J‖ ≤ (M₂ / 2) * (δ_err * ez) + C_zv2 * ez ^ 2 := by linarith [hBJ_sharp]
      _ ≤ (M₂ / 2) * ((C₁ * Q_B) * E₂) + C_zv2 * ((C₁ * Q_B) ^ 2 * E₂) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
            (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ((M₂ / 2) * (C₁ * Q_B) + C_zv2 * (C₁ * Q_B) ^ 2) * E₂ := by ring
      _ ≤ C_BE2 * E₂ := mul_le_mul_of_nonneg_right hCBE2_ge (by positivity)
  have hBJ_e2 : ‖Dzv - J‖ ≤ C_B * e ^ 2 :=
    (hBJ_E1.trans (mul_le_mul_of_nonneg_left hE1_le hCBE1_pos.le)).trans_eq (by rw [hCB_eq]; ring)
  have hΔ_lt : C_Δ * e < r_H := by
    calc C_Δ * e < C_Δ * (r_H / C_Δ) := mul_lt_mul_of_pos_left (he_lt.trans_le hρ₀_H) hCΔ_pos
      _ = r_H := mul_div_cancel₀ r_H hCΔ_pos.ne'
  obtain ⟨hM_norm, hMJ_raw⟩ := secondOrder_frozenOp_bounds hC_H0 hH_tay hA_inv hK_pos.le
    hCA_pos.le hCB_pos.le he0 he1 hAinv_le hAJ hBJ_e2 (by rwa [← hCΔ_eq])
  rw [← hCΔ_eq] at hM_norm hMJ_raw
  have hMJ_raw' : ‖M_op.comp J - 1‖ ≤ C_M1 * ‖Dzv - J‖ + C_M2 * e ^ 3 := by
    rwa [hCM1_eq, hCM2_eq]
  have he3_E1 : e ^ 3 ≤ E₁ := le_add_of_nonneg_left (by positivity)
  have he3_E2 : e ^ 3 ≤ E₂ := le_add_of_nonneg_left (by positivity)
  refine ⟨hz₁_E1, hM_norm.trans hMbd_ge, ?_, ?_⟩
  · calc ‖M_op.comp J - 1‖ ≤ C_M1 * ‖Dzv - J‖ + C_M2 * e ^ 3 := hMJ_raw'
      _ ≤ C_M1 * (C_BE1 * E₁) + C_M2 * E₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hBJ_E1 (by positivity))
            (mul_le_mul_of_nonneg_left he3_E1 (by positivity))
      _ = (C_M1 * C_BE1 + C_M2) * E₁ := by ring
      _ ≤ C_ME1 * E₁ := mul_le_mul_of_nonneg_right hCME1_ge (by positivity)
  · calc ‖M_op.comp J - 1‖ ≤ C_M1 * ‖Dzv - J‖ + C_M2 * e ^ 3 := hMJ_raw'
      _ ≤ C_M1 * (C_BE2 * E₂) + C_M2 * E₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hBJ_E2 (by positivity))
            (mul_le_mul_of_nonneg_left he3_E2 (by positivity))
      _ = (C_M1 * C_BE2 + C_M2) * E₂ := by ring
      _ ≤ C_ME2 * E₂ := mul_le_mul_of_nonneg_right hCME2_ge (by positivity)

/-- Factorized `m`-step local error bound for `swOpStep` on a `C³` map `F` under the second-order
weight condition `IsSecondOrderWeight H (-1) 2`, valid for all `m ≥ 1`. -/
theorem exists_ball_swOpStep_secondOrder_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    (B : ℝ) (hB : 0 ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    ∃ ρ > 0, ∃ C > 0, Metric.ball α ρ ⊆ D ∧
      ∀ x ∈ Metric.ball α ρ, ∀ β δ : E →L[ℝ] E, ‖β‖ ≤ B → ‖δ‖ ≤ B →
        ‖swOpStep F H m β δ x - α‖ ≤
          C * (‖(1 : E →L[ℝ] E) + β.comp (fderiv ℝ F α)‖ * ‖x - α‖ ^ 2 + ‖x - α‖ ^ 3) ^ m := by
  obtain ⟨r, hr, ρ₀, hρ₀, M₂, hM₂_pos, C₁, hC₁, M_bd, hM_bd, C_ME1, hCME1, _, _,
    hr1, hρ₀_r, hρ₀_1, hball_D, hF2_r, hM₂, hsetup⟩ :=
    exists_secondOrder_step_setup hD hα hF hroot hinv hH B hB
  let J := fderiv ℝ F α
  obtain ⟨Q_B, hQB_pos, hQB_eq⟩ : ∃ Q_B > 0, Q_B = 2 + B * ‖J‖ := ⟨_, by positivity, rfl⟩
  obtain ⟨S₁, hS₁_pos, hS₁_ge⟩ : ∃ S₁ > 0, C_ME1 + M_bd * (M₂ / 2) * C₁ ≤ S₁ :=
    ⟨_, by positivity, le_of_lt (lt_add_one _)⟩
  let ρ : ℝ := min ρ₀ (min (r / (C₁ * Q_B)) (1 / (S₁ * Q_B)))
  have hρ_pos : 0 < ρ := lt_min hρ₀ (lt_min (div_pos hr (by positivity)) (by positivity))
  have hρ_ρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  refine ⟨ρ, hρ_pos, C₁ * S₁ ^ (m - 1), by positivity,
    (Metric.ball_subset_ball (hρ_ρ₀.trans hρ₀_r)).trans hball_D, fun x hx β δ hβ hδ ↦ ?_⟩
  let e : ℝ := ‖x - α‖
  let E₁ : ℝ := ‖(1 : E →L[ℝ] E) + β.comp J‖ * e ^ 2 + e ^ 3
  have he_lt : e < ρ := by simpa [e, Metric.mem_ball, dist_eq_norm] using hx
  have he0 : 0 ≤ e := norm_nonneg _
  have he1 : e ≤ 1 := he_lt.le.trans (hρ_ρ₀.trans hρ₀_1)
  have hβ_err_le : ‖(1 : E →L[ℝ] E) + β.comp J‖ ≤ 1 + B * ‖J‖ :=
    (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))))
  have hE1_0 : 0 ≤ E₁ := by positivity
  have he3_le : e ^ 3 ≤ e ^ 2 := pow_three_le_sq_of_le_one he1
  have hE1_le : E₁ ≤ Q_B * e ^ 2 := by
    calc ‖(1 : E →L[ℝ] E) + β.comp J‖ * e ^ 2 + e ^ 3
        ≤ (1 + B * ‖J‖) * e ^ 2 + 1 * e ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hβ_err_le (sq_nonneg e)) (by linarith)
      _ = Q_B * e ^ 2 := by rw [hQB_eq]; ring
  have he2_lt_ρ : e ^ 2 < ρ := pow_two_lt_of_le_one he0 he1 he_lt
  have hBase_lt : C₁ * E₁ < r := by
    have hρ_r1 : ρ ≤ r / (C₁ * Q_B) := (min_le_right _ _).trans (min_le_left _ _)
    calc C₁ * E₁ ≤ (C₁ * Q_B) * e ^ 2 :=
          (mul_le_mul_of_nonneg_left hE1_le hC₁.le).trans_eq (by ring)
      _ < (C₁ * Q_B) * (r / (C₁ * Q_B)) :=
          mul_lt_mul_of_pos_left (he2_lt_ρ.trans_le hρ_r1) (by positivity)
      _ = r := mul_div_cancel₀ r (by positivity)
  have hQ1 : S₁ * E₁ ≤ 1 := by
    have hρ_S1 : ρ ≤ 1 / (S₁ * Q_B) := (min_le_right _ _).trans (min_le_right _ _)
    calc S₁ * E₁ ≤ (S₁ * Q_B) * e ^ 2 :=
          (mul_le_mul_of_nonneg_left hE1_le hS₁_pos.le).trans_eq (by ring)
      _ ≤ (S₁ * Q_B) * (1 / (S₁ * Q_B)) :=
          mul_le_mul_of_nonneg_left (he2_lt_ρ.le.trans hρ_S1) (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  obtain ⟨hz₁, hM_norm, hMJ_E1, _⟩ :=
    hsetup x (Metric.ball_subset_ball hρ_ρ₀ hx) β δ hβ hδ
  have hind := (swOpStep_induct_from hr1 hF2_r hroot hM₂ (le_rfl : 1 ≤ 1) hBase_lt
    (mul_nonneg hS₁_pos.le hE1_0) hQ1 (by simpa [swOpStep_one] using hz₁)
    (fun u hu0 hu ↦ by
      calc _ ≤ C_ME1 * E₁ + M_bd * (M₂ / 2) * (C₁ * E₁) :=
            add_le_add hMJ_E1 (mul_le_mul (mul_le_mul_of_nonneg_right hM_norm (by positivity)) hu
              hu0 (by positivity))
        _ = (C_ME1 + M_bd * (M₂ / 2) * C₁) * E₁ := by ring
        _ ≤ S₁ * E₁ := mul_le_mul_of_nonneg_right hS₁_ge hE1_0)
    (m - 1)).1
  rw [Nat.add_sub_of_le hm] at hind
  refine hind.trans_eq ?_
  rw [mul_pow, mul_mul_mul_comm, ← pow_succ', Nat.sub_add_cancel hm]

/-- Refined `m`-step (`m ≥ 2`) factorized local error bound for `swOpStep` on a `C³` map `F` under
`IsSecondOrderWeight H (-1) 2`, separating the quadratic first-two-step factor from the `(m - 2)`
higher-step factor involving `(2 : ℝ) • 1 + δ.comp (fderiv ℝ F α)`. -/
theorem exists_ball_swOpStep_secondOrder_corr_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    (B : ℝ) (hB : 0 ≤ B) {m : ℕ} (hm : 2 ≤ m) :
    ∃ ρ > 0, ∃ C > 0, Metric.ball α ρ ⊆ D ∧
      ∀ x ∈ Metric.ball α ρ, ∀ β δ : E →L[ℝ] E, ‖β‖ ≤ B → ‖δ‖ ≤ B →
        ‖swOpStep F H m β δ x - α‖ ≤
          C * (‖(1 : E →L[ℝ] E) + β.comp (fderiv ℝ F α)‖ * ‖x - α‖ ^ 2 + ‖x - α‖ ^ 3) ^ 2 *
            (‖(2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp (fderiv ℝ F α)‖ *
              ‖(1 : E →L[ℝ] E) + β.comp (fderiv ℝ F α)‖ * ‖x - α‖ ^ 2 +
              ‖x - α‖ ^ 3) ^ (m - 2) := by
  obtain ⟨r, hr, ρ₀, hρ₀, M₂, hM₂_pos, _, _, M_bd, hM_bd, _, _, C_ME2, hCME2,
    hr1, hρ₀_r, hρ₀_1, hball_D, hF2_r, hM₂, hsetup⟩ :=
    exists_secondOrder_step_setup hD hα hF hroot hinv hH B hB
  obtain ⟨ρ₂, hρ₂, C₂, hC₂, _, hstep₂⟩ :=
    exists_ball_swOpStep_secondOrder_le hD hα hF hroot hinv hH B hB (by omega : 1 ≤ 2)
  let J := fderiv ℝ F α
  obtain ⟨Q_B, hQB_pos, hQB_eq⟩ : ∃ Q_B > 0, Q_B = 2 + B * ‖J‖ := ⟨_, by positivity, rfl⟩
  obtain ⟨Q_E2, hQE2_pos, hQE2_eq⟩ : ∃ Q_E2 > 0, Q_E2 = Q_B * (1 + B * ‖J‖) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨S₂, hS₂_pos, hS₂_ge⟩ : ∃ S₂ > 0, C_ME2 + M_bd * (M₂ / 2) * (C₂ * Q_B ^ 2) ≤ S₂ :=
    ⟨_, by positivity, le_of_lt (lt_add_one _)⟩
  let ρ : ℝ := min (min ρ₀ ρ₂) (min (r / (C₂ * Q_B ^ 2)) (1 / (S₂ * Q_E2)))
  have hρ_pos : 0 < ρ := lt_min (lt_min hρ₀ hρ₂)
    (lt_min (div_pos hr (by positivity)) (by positivity))
  have hρ_ρ₀ : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_ρ₂ : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ρ, hρ_pos, C₂ * S₂ ^ (m - 2), by positivity,
    (Metric.ball_subset_ball (hρ_ρ₀.trans hρ₀_r)).trans hball_D, fun x hx β δ hβ hδ ↦ ?_⟩
  let e : ℝ := ‖x - α‖
  let E₁ : ℝ := ‖(1 : E →L[ℝ] E) + β.comp J‖ * e ^ 2 + e ^ 3
  let E₂ : ℝ := ‖(2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp J‖ *
    ‖(1 : E →L[ℝ] E) + β.comp J‖ * e ^ 2 + e ^ 3
  have he_lt : e < ρ := by simpa [e, Metric.mem_ball, dist_eq_norm] using hx
  have he0 : 0 ≤ e := norm_nonneg _
  have he1 : e ≤ 1 := he_lt.le.trans (hρ_ρ₀.trans hρ₀_1)
  have hβ_err_le : ‖(1 : E →L[ℝ] E) + β.comp J‖ ≤ 1 + B * ‖J‖ :=
    (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hβ (norm_nonneg _))))
  have h2id : ‖(2 : ℝ) • (1 : E →L[ℝ] E)‖ ≤ 2 :=
    (norm_smul_id_le (E := E) 2).trans_eq (by norm_num)
  have hδ_err_le : ‖(2 : ℝ) • (1 : E →L[ℝ] E) + δ.comp J‖ ≤ Q_B :=
    ((norm_add_le _ _).trans (add_le_add h2id (ContinuousLinearMap.opNorm_comp_le _ _))).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))).trans_eq hQB_eq.symm)
  have hE1_0 : 0 ≤ E₁ := by positivity
  have he3_le : e ^ 3 ≤ e ^ 2 := pow_three_le_sq_of_le_one he1
  have hE1_le : E₁ ≤ Q_B * e ^ 2 := by
    calc ‖(1 : E →L[ℝ] E) + β.comp J‖ * e ^ 2 + e ^ 3
        ≤ (1 + B * ‖J‖) * e ^ 2 + 1 * e ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hβ_err_le (sq_nonneg e)) (by linarith)
      _ = Q_B * e ^ 2 := by rw [hQB_eq]; ring
  have hE2_0 : 0 ≤ E₂ := by positivity
  have hE2_le : E₂ ≤ Q_E2 * e ^ 2 := by
    calc E₂ ≤ (Q_B * (1 + B * ‖J‖)) * e ^ 2 + 1 * e ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul hδ_err_le hβ_err_le (norm_nonneg _) hQB_pos.le) (sq_nonneg e))
            (by linarith)
      _ = Q_E2 * e ^ 2 := by rw [hQE2_eq]; ring
  have he4_e3 : e ^ 4 ≤ e ^ 3 := pow_four_le_three_of_le_one he0 he1
  have hE1_sq_E2 : E₁ ^ 2 ≤ Q_B ^ 2 * E₂ := by
    calc E₁ ^ 2 ≤ (Q_B * e ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hE1_le 2
      _ = Q_B ^ 2 * e ^ 4 := by ring
      _ ≤ Q_B ^ 2 * E₂ := mul_le_mul_of_nonneg_left
          (he4_e3.trans (le_add_of_nonneg_left (by positivity))) (by positivity)
  have he2_lt_ρ : e ^ 2 < ρ := pow_two_lt_of_le_one he0 he1 he_lt
  have he4_lt_ρ : e ^ 4 < ρ :=
    he4_e3.trans_lt (he3_le.trans_lt he2_lt_ρ)
  have hBase_lt : C₂ * E₁ ^ 2 < r := by
    have hρ_r2 : ρ ≤ r / (C₂ * Q_B ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
    have hE1_sq_e4 : E₁ ^ 2 ≤ Q_B ^ 2 * e ^ 4 :=
      (pow_le_pow_left₀ (by positivity) hE1_le 2).trans_eq (by ring)
    calc C₂ * E₁ ^ 2 ≤ (C₂ * Q_B ^ 2) * e ^ 4 :=
          (mul_le_mul_of_nonneg_left hE1_sq_e4 hC₂.le).trans_eq (by ring)
      _ < (C₂ * Q_B ^ 2) * (r / (C₂ * Q_B ^ 2)) :=
          mul_lt_mul_of_pos_left (he4_lt_ρ.trans_le hρ_r2) (by positivity)
      _ = r := mul_div_cancel₀ r (by positivity)
  have hQ1 : S₂ * E₂ ≤ 1 := by
    have hρ_S2 : ρ ≤ 1 / (S₂ * Q_E2) := (min_le_right _ _).trans (min_le_right _ _)
    calc S₂ * E₂ ≤ (S₂ * Q_E2) * e ^ 2 :=
          (mul_le_mul_of_nonneg_left hE2_le hS₂_pos.le).trans_eq (by ring)
      _ ≤ (S₂ * Q_E2) * (1 / (S₂ * Q_E2)) :=
          mul_le_mul_of_nonneg_left (he2_lt_ρ.le.trans hρ_S2) (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have hz₂ : ‖swOpStep F H 2 β δ x - α‖ ≤ C₂ * E₁ ^ 2 :=
    hstep₂ x (Metric.ball_subset_ball hρ_ρ₂ hx) β δ hβ hδ
  obtain ⟨_, hM_norm, _, hMJ_E2⟩ :=
    hsetup x (Metric.ball_subset_ball hρ_ρ₀ hx) β δ hβ hδ
  have hind := (swOpStep_induct_from hr1 hF2_r hroot hM₂ (by omega : 1 ≤ 2) hBase_lt
    (mul_nonneg hS₂_pos.le hE2_0) hQ1 hz₂
    (fun u hu0 hu ↦ by
      have hu_E2 : u ≤ (C₂ * Q_B ^ 2) * E₂ :=
        hu.trans ((mul_le_mul_of_nonneg_left hE1_sq_E2 hC₂.le).trans_eq (by ring))
      calc _ ≤ C_ME2 * E₂ + M_bd * (M₂ / 2) * ((C₂ * Q_B ^ 2) * E₂) :=
            add_le_add hMJ_E2 (mul_le_mul (mul_le_mul_of_nonneg_right hM_norm (by positivity))
              hu_E2 hu0 (by positivity))
        _ = (C_ME2 + M_bd * (M₂ / 2) * (C₂ * Q_B ^ 2)) * E₂ := by ring
        _ ≤ S₂ * E₂ := mul_le_mul_of_nonneg_right hS₂_ge hE2_0)
    (m - 2)).1
  rw [Nat.add_sub_of_le hm] at hind
  refine hind.trans_eq ?_
  rw [mul_pow]
  ring

end Papers.arxiv_2301_07991
