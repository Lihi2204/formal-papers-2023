module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BarbalatSplit
public import Papers.arxiv_2303_06221.PersistentExcitation
public import Papers.arxiv_2303_06221.ProblemFormulation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MSAC High-Order Tuner Stability and Saturation-Order Tracking Bounds

Formalization in Lean with standard axioms of Section IV.A.1 and the High-Order Tuner Lyapunov
analysis of Section IV.A.2 of Sunbochen Tang and Anuradha M. Annaswamy, *Indirect Adaptive
Optimal Control in the Presence of Input Saturation*, `arXiv:2303.06221` (closed-loop state
boundedness and saturation-order tracking bounds in `\label{thm: stability}` continue in
`Papers.arxiv_2303_06221.MSACBoundedness`):

1. **Reference model**: `refSystemRHS`,
   `IsHurwitzLyapunov`, `referenceInput`, `refSystem_apply_referenceInput`,
   `hasDerivAt_refTrackingError`, `norm_refTrackingError_le_exp`, `tendsto_refTrackingError_zero`.
2. **MSAC control and error dynamics**: `IsPlantMatched`, `msacControl`,
   `satDiscrepancy`, `auxErrorRHS`, `hasDerivAt_trackingError`, `hasDerivAt_augError`.
3. **High-Order Tuner and Lyapunov stability**:
   `augRegressor`, `augParamTrue`, `augParamEst`, `augParamMask`, `augBlockWeight`,
   `hotNormFactor`, `IsMSACHOTSol`, `msacLyapunov`, `hasDerivAt_msacLyapunov`,
   `deriv_msacLyapunov_le_zero`, `deriv_msacLyapunov_nonpos`, `msacLyapunov_le_initial`,
   `norm_augError_sq_le_of_lyapunov`, `norm_augParamErr_le_of_lyapunov`,
   `tendsto_augError_and_hotDiff_zero`, `isMSACHOTSol_sat_augParamEst_fin2`,
   `printedFullMatrixHOT_unsat_augParamEst_fin2`, and `printedHotNormGain_insufficient_fin1`.

## Source correspondence

Anchored to `main.tex` (lines 244–352): `\label{equ:ref_sys}`, and `\label{equ:Lyapunov}`.

## Formalization notes

1. In `\label{equ:HT_adap}`, the printed matrix ODE `Ξ̇_a = -γ B_pᵀ P e_u Φ_aᵀ` applies to the
   active parameter entries `[K_x, K_r, diag(λ)]` (`augParamMask i j = true`), while off-diagonal
   entries of the `diag(λ)` block vanish identically
   (`printedFullMatrixHOT_unsat_augParamEst_fin2`).
2. In `\label{equ:HT_2}` (`main.tex`, line 295), the printed gain threshold
   `μ ≥ (2 * γ / β) * ‖P * B_p‖_F ^ 2` omits the block-weight factor `max(λ_max, 1)` and
   `q_min` (`deriv_msacLyapunov_nonpos` requires
   `2 * γ * max(λ_max, 1) * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ`, while
   `printedHotNormGain_insufficient_fin1` witnesses `V̇ = 14 / 3 > 0` under
   `μ = (2 * γ / β) * frobNormSq (P * B_p)`).
-/

@[expose] public section

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2303_06221

section PrivateHelpers

private theorem toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem two_inner_P_A_eq_neg_Q {n_x : ℕ} {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hSym : P.IsSymm) (hLyap : A_mᵀ * P + P * A_m = -Q) (v : EuclideanSpace ℝ (Fin n_x)) :
    2 * ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ = -Optimization.weightedNormSq Q v := by
  have h1 : ⟪v, (A_mᵀ * P).toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    rw [toEuclideanLin_mul_apply, ← Optimization.isAdjointPair_toEuclideanLin_transpose,
      real_inner_comm]
  have h2 : ⟪v, (P * A_m).toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    rw [toEuclideanLin_mul_apply, Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq]
  have hsum : Optimization.weightedNormSq (A_mᵀ * P + P * A_m) v =
      2 * ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    rw [Optimization.weightedNormSq_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      inner_add_right]; linarith
  rw [hLyap, Optimization.weightedNormSq_def, map_neg Matrix.toEuclideanLin,
    LinearMap.neg_apply, inner_neg_right] at hsum; exact hsum.symm

private theorem hasDerivAt_const_weightedNormSq {n_x : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hSym : P.IsSymm) {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {dx : EuclideanSpace ℝ (Fin n_x)}
    {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ Optimization.weightedNormSq P (x s))
      (2 * ⟪P.toEuclideanLin (x t), dx⟫_ℝ) t := by
  refine (hx.inner ℝ ((matCLM P).hasFDerivAt.comp_hasDerivAt t hx)).congr_deriv ?_
  dsimp only [Function.comp_apply, matCLM_apply]
  rw [show ⟪x t, P.toEuclideanLin dx⟫_ℝ = ⟪P.toEuclideanLin (x t), dx⟫_ℝ by
      rw [real_inner_comm, Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq,
        real_inner_comm],
    real_inner_comm dx (P.toEuclideanLin (x t))]; ring

private theorem antitoneOn_Ici_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ t ≥ a, HasDerivAt f (f' t) t) (hnonpos : ∀ t ≥ a, f' t ≤ 0) :
    AntitoneOn f (Ici a) :=
  antitoneOn_of_deriv_nonpos (convex_Ici a) (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_Ici (a := a) ▸ ht).le).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by rw [interior_Ici] at ht; rw [(hf t ht.le).deriv]; exact hnonpos t ht.le

private theorem continuousOn_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    {s : Set ℝ} (hf : ∀ i, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i : ι, f i t) s := by
  classical
  have hmem : ∀ T : Finset ι, ContinuousOn (fun t ↦ ∑ i ∈ T, f i t) s := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a S hna ih => simpa only [Finset.sum_insert hna, Pi.add_def] using (hf a).add ih
  exact hmem Finset.univ

private theorem norm_euclid_le_sum {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  rw [EuclideanSpace.norm_eq]; simp only [Real.norm_eq_abs]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := fun i : Fin n ↦ |v i|) fun _ _ ↦ abs_nonneg _)).trans
    (by rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)])

private theorem entry_le_double_sum {m n : ℕ} {f : Fin m → Fin n → ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (i : Fin m) (j : Fin n) : f i j ≤ ∑ i', ∑ j', f i' j' :=
  (Finset.single_le_sum (fun j' _ ↦ hf i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hf i' j') (Finset.mem_univ i))

private theorem lipschitz_uniformContinuousOn_Ici {f f' : ℝ → ℝ} {t₀ C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ s ∈ Ici t₀, HasDerivAt f (f' s) s) (hbound : ∀ s ∈ Ici t₀, ‖f' s‖ ≤ C) :
    UniformContinuousOn f (Ici t₀) := by
  refine Metric.uniformContinuousOn_iff.mpr fun ε hε ↦
    ⟨ε / (C + 1), by positivity, fun x hx y hy hxy ↦ ?_⟩
  have h1 : |f y - f x| ≤ C * |y - x| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf s hs).hasDerivWithinAt) hbound (convex_Ici t₀) hx hy
  rw [Real.dist_eq, abs_sub_comm x y] at hxy; rw [Real.dist_eq, abs_sub_comm]
  nlinarith [mul_lt_mul_of_pos_left hxy (show 0 < C + 1 by positivity),
    mul_div_cancel₀ ε (show C + 1 ≠ 0 by positivity),
    mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith) (abs_nonneg (y - x))]

private theorem integrableOn_Ici_of_lyapunov_dissipation {V dV f : ℝ → ℝ} {t₀ c : ℝ}
    (hc : 0 < c) (hdV : ∀ s ≥ t₀, HasDerivAt V (dV s) s)
    (hdV_cont : ContinuousOn dV (Ici t₀)) (hf_cont : ContinuousOn f (Ici t₀))
    (hf_nn : ∀ s ≥ t₀, 0 ≤ f s) (hV_nn : ∀ s ≥ t₀, 0 ≤ V s)
    (hdiss : ∀ s ≥ t₀, c * f s ≤ -dV s) : IntegrableOn f (Ici t₀) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (V t₀ / c) t₀
    (fun _ : ℕ ↦ (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (tendsto_atTop_add_const_left atTop t₀ tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n : ℕ ↦ ?_)
  set b := t₀ + (n : ℝ); have hb : t₀ ≤ b := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hdV_int : IntervalIntegrable (fun s ↦ -dV s) volume t₀ b :=
    ((uIcc_of_le hb).symm ▸ (hdV_cont.neg.mono Icc_subset_Ici_self)).intervalIntegrable
  have hcf_int : IntervalIntegrable (fun s ↦ c * f s) volume t₀ b := ((uIcc_of_le hb).symm ▸
    ((continuousOn_const.mul hf_cont).mono Icc_subset_Ici_self)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (hdV s ((uIcc_of_le hb ▸ hs).1)).neg) hdV_int
  have hmono := intervalIntegral.integral_mono_on hb hcf_int hdV_int fun s hs ↦ hdiss s hs.1
  rw [intervalIntegral.integral_const_mul] at hmono
  rw [intervalIntegral.integral_congr fun s hs ↦
      Real.norm_of_nonneg (hf_nn s ((uIcc_of_le hb ▸ hs).1)), le_div_iff₀' hc]
  dsimp only [Pi.neg_apply] at hftc; linarith [hftc, hmono, hV_nn b hb]

end PrivateHelpers

/-! ### Part 1: Reference Model, Hurwitz Lyapunov Equation, and Reference Input -/

/-- Known linear reference system right-hand side `A_m x_m + B_m r`. -/
noncomputable def refSystemRHS {n_x n_u : ℕ} (A_m : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_m : Matrix (Fin n_x) (Fin n_u) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n_x)) (r : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_x) :=
  A_m.toEuclideanLin x_m + B_m.toEuclideanLin r
/-- Definitional unfolding of `refSystemRHS`. -/
theorem refSystemRHS_def {n_x n_u : ℕ} (A_m : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_m : Matrix (Fin n_x) (Fin n_u) ℝ)
    (x_m : EuclideanSpace ℝ (Fin n_x)) (r : EuclideanSpace ℝ (Fin n_u)) :
    refSystemRHS A_m B_m x_m r = A_m.toEuclideanLin x_m + B_m.toEuclideanLin r := rfl

/-- Hurwitz continuous-time Lyapunov equation `A_mᵀ P + P A_m = -Q` with SPD `P, Q`. -/
def IsHurwitzLyapunov {n_x : ℕ} (A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ) : Prop :=
  P.IsSymm ∧ P.PosDef ∧ Q.IsSymm ∧ Q.PosDef ∧ A_mᵀ * P + P * A_m = -Q
/-- Definitional unfolding of `IsHurwitzLyapunov`. -/
theorem isHurwitzLyapunov_def {n_x : ℕ} (A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ) :
    IsHurwitzLyapunov A_m P Q ↔
      P.IsSymm ∧ P.PosDef ∧ Q.IsSymm ∧ Q.PosDef ∧ A_mᵀ * P + P * A_m = -Q := Iff.rfl

/-- Pseudoinverse reference input `r = (B_mᵀ B_m)⁻¹ B_mᵀ (-A_m x_d + dx_d)`. -/
noncomputable def referenceInput {n_x n_u : ℕ} (A_m : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_m : Matrix (Fin n_x) (Fin n_u) ℝ) (x_d dx_d : EuclideanSpace ℝ (Fin n_x)) :
    EuclideanSpace ℝ (Fin n_u) :=
  ((B_mᵀ * B_m)⁻¹ * B_mᵀ).toEuclideanLin (-(A_m.toEuclideanLin x_d) + dx_d)
/-- Definitional unfolding of `referenceInput`. -/
theorem referenceInput_def {n_x n_u : ℕ} (A_m : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_m : Matrix (Fin n_x) (Fin n_u) ℝ) (x_d dx_d : EuclideanSpace ℝ (Fin n_x)) :
    referenceInput A_m B_m x_d dx_d =
      ((B_mᵀ * B_m)⁻¹ * B_mᵀ).toEuclideanLin (-(A_m.toEuclideanLin x_d) + dx_d) := rfl

/-- When `B_mᵀ * B_m` is invertible and `-A_m x_d + dx_d ∈ range B_m`, applying `B_m` to
`referenceInput` recovers `-A_m x_d + dx_d`. -/
theorem toEuclideanLin_referenceInput_eq {n_x n_u : ℕ} {A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_m : Matrix (Fin n_x) (Fin n_u) ℝ} {x_d dx_d : EuclideanSpace ℝ (Fin n_x)}
    (hGram : IsUnit (B_mᵀ * B_m))
    (hRange : -(A_m.toEuclideanLin x_d) + dx_d ∈ LinearMap.range B_m.toEuclideanLin) :
    B_m.toEuclideanLin (referenceInput A_m B_m x_d dx_d) = -(A_m.toEuclideanLin x_d) + dx_d := by
  obtain ⟨w, hw⟩ := hRange
  have hinv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hGram)
  have hmat : B_m * ((B_mᵀ * B_m)⁻¹ * B_mᵀ) * B_m = B_m := by
    rw [Matrix.mul_assoc B_m, Matrix.mul_assoc ((B_mᵀ * B_m)⁻¹), hinv, Matrix.mul_one]
  rw [referenceInput_def, ← hw, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hmat]

/-- Algebraic cancellation for `refSystemRHS` driven by `referenceInput`. -/
theorem refSystem_apply_referenceInput {n_x n_u : ℕ} {A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_m : Matrix (Fin n_x) (Fin n_u) ℝ} {x_m x_d dx_d : EuclideanSpace ℝ (Fin n_x)}
    (hMatch : B_m.toEuclideanLin (referenceInput A_m B_m x_d dx_d) =
      -(A_m.toEuclideanLin x_d) + dx_d) :
    refSystemRHS A_m B_m x_m (referenceInput A_m B_m x_d dx_d) - dx_d =
      A_m.toEuclideanLin (x_m - x_d) := by
  rw [refSystemRHS_def, hMatch, map_sub]; abel

/-- Reference tracking error ODE: `e_m = x_m - x_d` satisfies `HasDerivAt e_m (A_m (e_m t)) t`. -/
theorem hasDerivAt_refTrackingError {n_x n_u : ℕ} {A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_m : Matrix (Fin n_x) (Fin n_u) ℝ} {x_m x_d dx_d : ℝ → EuclideanSpace ℝ (Fin n_x)} {t : ℝ}
    (hxm : HasDerivAt x_m
      (refSystemRHS A_m B_m (x_m t) (referenceInput A_m B_m (x_d t) (dx_d t))) t)
    (hxd : HasDerivAt x_d (dx_d t) t)
    (hMatch : B_m.toEuclideanLin (referenceInput A_m B_m (x_d t) (dx_d t)) =
      -(A_m.toEuclideanLin (x_d t)) + dx_d t) :
    HasDerivAt (fun s ↦ x_m s - x_d s) (A_m.toEuclideanLin (x_m t - x_d t)) t :=
  (hxm.sub hxd).congr_deriv (refSystem_apply_referenceInput hMatch)

/-- Exponential Lyapunov bound for the reference tracking error `e_m` under `IsHurwitzLyapunov`. -/
theorem norm_refTrackingError_le_exp {n_x : ℕ} {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {p_min p_max q_min t₀ : ℝ} {e_m : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hp_min : 0 < p_min) (hp_max : p_min ≤ p_max)
    (hq_min : 0 < q_min) (hP_bounds : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
      Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (he_m : ∀ t ≥ t₀, HasDerivAt e_m (A_m.toEuclideanLin (e_m t)) t) {t : ℝ} (ht : t₀ ≤ t) :
    ‖e_m t‖ ≤ Real.sqrt (p_max / p_min) * ‖e_m t₀‖ *
      Real.exp (-(q_min / (2 * p_max)) * (t - t₀)) := by
  have hp_max_pos : 0 < p_max := lt_of_lt_of_le hp_min hp_max
  let rate := q_min / p_max; let V : ℝ → ℝ := fun s ↦ Optimization.weightedNormSq P (e_m s)
  let g : ℝ → ℝ := fun s ↦ V s * Real.exp (rate * (s - t₀))
  have hg_ant : AntitoneOn g (Ici t₀) := antitoneOn_Ici_of_hasDerivAt_nonpos
    (f' := fun s ↦ (-Optimization.weightedNormSq Q (e_m s) + rate * V s) *
      Real.exp (rate * (s - t₀)))
    (fun s hs ↦ ((by simpa [V, two_inner_P_A_eq_neg_Q hLyap.1 hLyap.2.2.2.2 (e_m s)] using
        hasDerivAt_const_weightedNormSq hLyap.1 (he_m s hs) :
        HasDerivAt V (-Optimization.weightedNormSq Q (e_m s)) s).mul
      ((hasDerivAt_id s).sub_const t₀ |>.const_mul rate).exp).congr_deriv (by dsimp; ring))
    (fun s _ ↦ by
      have h1 := hQ_lower (e_m s); have h2 := (hP_bounds (e_m s)).2
      have h3 : rate * V s ≤ q_min * ‖e_m s‖ ^ 2 := by
        dsimp [rate]; rw [div_mul_eq_mul_div, div_le_iff₀ hp_max_pos]; nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _))
  have hV_le : V t ≤ p_max * ‖e_m t₀‖ ^ 2 * Real.exp (-rate * (t - t₀)) := by
    have hg_le : g t ≤ V t₀ := by simpa [g] using hg_ant le_rfl ht ht
    have hmul := mul_le_mul_of_nonneg_right hg_le (Real.exp_nonneg (-rate * (t - t₀)))
    rw [show g t * Real.exp (-rate * (t - t₀)) = V t by
        dsimp [g]; rw [mul_assoc, ← Real.exp_add]; simp] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (hP_bounds (e_m t₀)).2 (Real.exp_nonneg _))
  let R := Real.sqrt (p_max / p_min) * ‖e_m t₀‖ * Real.exp (-(q_min / (2 * p_max)) * (t - t₀))
  have hdiv : ‖e_m t‖ ^ 2 ≤ R ^ 2 := by
    have hp_le := (hP_bounds (e_m t)).1.trans hV_le
    have hR_sq : R ^ 2 = (p_max / p_min) * ‖e_m t₀‖ ^ 2 * Real.exp (-rate * (t - t₀)) := by
      dsimp [R, rate]; rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hp_max_pos.le hp_min.le),
        ← Real.exp_nat_mul]; congr 2; ring
    rw [hR_sq, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hp_min]; linarith
  nlinarith [norm_nonneg (e_m t), (by positivity : 0 ≤ R)]

/-- Asymptotic convergence `‖e_m t‖ → 0` as `t → +∞` under `IsHurwitzLyapunov`. -/
theorem tendsto_refTrackingError_zero {n_x : ℕ} {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {p_min p_max q_min t₀ : ℝ} {e_m : ℝ → EuclideanSpace ℝ (Fin n_x)}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hp_min : 0 < p_min) (hp_max : p_min ≤ p_max)
    (hq_min : 0 < q_min) (hP_bounds : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
      Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (he_m : ∀ t ≥ t₀, HasDerivAt e_m (A_m.toEuclideanLin (e_m t)) t) :
    Tendsto (fun t ↦ ‖e_m t‖) atTop (𝓝 0) := by
  have hp_max_pos : 0 < p_max := lt_of_lt_of_le hp_min hp_max
  have hlim_exp := (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
    (neg_lt_zero.mpr (by positivity : 0 < q_min / (2 * p_max)))
    (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))).const_mul
    (Real.sqrt (p_max / p_min) * ‖e_m t₀‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [sub_eq_add_neg] using hlim_exp) (Eventually.of_forall fun t ↦ norm_nonneg (e_m t)) ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  simpa [sub_eq_add_neg] using
    norm_refTrackingError_le_exp hLyap hp_min hp_max hq_min hP_bounds hQ_lower he_m ht

/-! ### Part 2: MSAC Control Law, Auxiliary Error, and Augmented Error Dynamics -/

/-- Model-matching condition `A_p + B_p Λ K_x = A_m` and `B_p Λ K_r = B_m`. -/
def IsPlantMatched {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (A_m : Matrix (Fin n_x) (Fin n_x) ℝ) (B_m : Matrix (Fin n_x) (Fin n_u) ℝ)
    (K_x : Matrix (Fin n_u) (Fin n_x) ℝ) (K_r : Matrix (Fin n_u) (Fin n_u) ℝ) : Prop :=
  A_p + effInputMatrix B_p lam * K_x = A_m ∧ effInputMatrix B_p lam * K_r = B_m
/-- Definitional unfolding of `IsPlantMatched`. -/
theorem isPlantMatched_def {n_x n_u : ℕ} (A_p : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ)
    (A_m : Matrix (Fin n_x) (Fin n_x) ℝ) (B_m : Matrix (Fin n_x) (Fin n_u) ℝ)
    (K_x : Matrix (Fin n_u) (Fin n_x) ℝ) (K_r : Matrix (Fin n_u) (Fin n_u) ℝ) :
    IsPlantMatched A_p B_p lam A_m B_m K_x K_r ↔
      A_p + effInputMatrix B_p lam * K_x = A_m ∧ effInputMatrix B_p lam * K_r = B_m := Iff.rfl

/-- Adaptive control law `u = K̂_x x_p + K̂_r r`. -/
noncomputable def msacControl {n_x n_u : ℕ} (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x_p : EuclideanSpace ℝ (Fin n_x)) (r : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_u) :=
  K_x_hat.toEuclideanLin x_p + K_r_hat.toEuclideanLin r
/-- Definitional unfolding of `msacControl`. -/
theorem msacControl_def {n_x n_u : ℕ} (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x_p : EuclideanSpace ℝ (Fin n_x)) (r : EuclideanSpace ℝ (Fin n_u)) :
    msacControl K_x_hat K_r_hat x_p r = K_x_hat.toEuclideanLin x_p + K_r_hat.toEuclideanLin r := rfl

/-- Saturation discrepancy `Δu = ballSat u_max u - u`. -/
noncomputable def satDiscrepancy {n_u : ℕ} (u_max : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_u) := ballSat u_max u - u
/-- Definitional unfolding of `satDiscrepancy`. -/
theorem satDiscrepancy_def {n_u : ℕ} (u_max : ℝ) (u : EuclideanSpace ℝ (Fin n_u)) :
    satDiscrepancy u_max u = ballSat u_max u - u := rfl

/-- Auxiliary saturation-compensation error dynamics `A_m e_Δ + B_p diag(λ̂) Δu`. -/
noncomputable def auxErrorRHS {n_x n_u : ℕ} (A_m : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ)
    (e_Δ : EuclideanSpace ℝ (Fin n_x)) (du : EuclideanSpace ℝ (Fin n_u)) :
    EuclideanSpace ℝ (Fin n_x) :=
  A_m.toEuclideanLin e_Δ + (effInputMatrix B_p lam_hat).toEuclideanLin du
/-- Definitional unfolding of `auxErrorRHS`. -/
theorem auxErrorRHS_def {n_x n_u : ℕ} (A_m : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ)
    (e_Δ : EuclideanSpace ℝ (Fin n_x)) (du : EuclideanSpace ℝ (Fin n_u)) :
    auxErrorRHS A_m B_p lam_hat e_Δ du =
      A_m.toEuclideanLin e_Δ + (effInputMatrix B_p lam_hat).toEuclideanLin du := rfl

/-- Exact closed-loop tracking error differential equation for
`e = x_p - x_m`. -/
theorem hasDerivAt_trackingError {n_x n_u : ℕ} {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ} {lam : Fin n_u → ℝ}
    {K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r : Matrix (Fin n_u) (Fin n_u) ℝ} {u_max t : ℝ}
    {x_p x_m : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hxp : HasDerivAt x_p
      (plantRHS A_p B_p lam u_max (x_p t) (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) t)
    (hxm : HasDerivAt x_m (refSystemRHS A_m B_m (x_m t) (r t)) t) :
    HasDerivAt (fun s ↦ x_p s - x_m s)
      (A_m.toEuclideanLin (x_p t - x_m t) +
        B_p.toEuclideanLin
          ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
            (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) +
            (Matrix.diagonal lam).toEuclideanLin
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t := by
  refine (hxp.sub hxm).congr_deriv ?_
  have hball : ballSat u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)) =
      msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t) +
        satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)) := by
    simp [satDiscrepancy_def]
  rw [plantRHS_def, refSystemRHS_def, hball, msacControl_def,
    (add_sub_cancel K_x (K_x_hat t)).symm, (add_sub_cancel K_r (K_r_hat t)).symm,
    effInputMatrix_def, ← hMatch.1, ← hMatch.2, effInputMatrix_def]
  simp only [map_add Matrix.toEuclideanLin, map_sub Matrix.toEuclideanLin, LinearMap.add_apply,
    LinearMap.sub_apply, map_add, map_sub, toEuclideanLin_mul_apply]; abel

/-- Exact augmented error differential equation for
`e_u = (x_p - x_m) - e_Δ`. -/
theorem hasDerivAt_augError {n_x n_u : ℕ} {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ} {lam : Fin n_u → ℝ}
    {K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r : Matrix (Fin n_u) (Fin n_u) ℝ} {u_max t : ℝ}
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ} (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hxp : HasDerivAt x_p
      (plantRHS A_p B_p lam u_max (x_p t) (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) t)
    (hxm : HasDerivAt x_m (refSystemRHS A_m B_m (x_m t) (r t)) t)
    (heΔ : HasDerivAt e_Δ
      (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t)
        (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) t) :
    HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
        B_p.toEuclideanLin
          ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
            (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
            (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t := by
  refine ((hasDerivAt_trackingError hMatch hxp hxm).sub heΔ).congr_deriv ?_
  rw [auxErrorRHS_def, effInputMatrix_def, show Matrix.diagonal (lam_hat t - lam) =
      Matrix.diagonal (lam_hat t) - Matrix.diagonal lam by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij],
    map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
  simp only [map_add, map_sub, toEuclideanLin_mul_apply]; abel

/-! ### Part 3: High-Order Tuner Adaptation Laws and Lyapunov Stability -/

/-- Column block decomposition for `Fin (n_x + 2 * n_u)`. -/
def splitAugCol {n_x n_u : ℕ} (j : Fin (n_x + 2 * n_u)) : (Fin n_x ⊕ Fin n_u) ⊕ Fin n_u :=
  Sum.map finSumFinEquiv.symm id (finSumFinEquiv.symm (finCongr (by omega) j))

/-- Definitional unfolding of `splitAugCol`. -/
theorem splitAugCol_def {n_x n_u : ℕ} (j : Fin (n_x + 2 * n_u)) :
    splitAugCol j =
      Sum.map finSumFinEquiv.symm id (finSumFinEquiv.symm (finCongr (by omega) j)) := rfl

/-- Column index embedding for the `K_x` block in `Fin (n_x + 2 * n_u)`. -/
def augColKx {n_x n_u : ℕ} (ix : Fin n_x) : Fin (n_x + 2 * n_u) :=
  finCongr (show n_x + n_u + n_u = n_x + 2 * n_u by omega) <|
    finSumFinEquiv (m := n_x + n_u) (n := n_u) <|
      Sum.inl <| finSumFinEquiv (m := n_x) (n := n_u) (Sum.inl ix)
/-- Column index embedding for the `K_r` block in `Fin (n_x + 2 * n_u)`. -/
def augColKr {n_x n_u : ℕ} (ir : Fin n_u) : Fin (n_x + 2 * n_u) :=
  finCongr (show n_x + n_u + n_u = n_x + 2 * n_u by omega) <|
    finSumFinEquiv (m := n_x + n_u) (n := n_u) <|
      Sum.inl <| finSumFinEquiv (m := n_x) (n := n_u) (Sum.inr ir)
/-- Column index embedding for the `diag(λ)` block in `Fin (n_x + 2 * n_u)`. -/
def augColLam {n_x n_u : ℕ} (iu : Fin n_u) : Fin (n_x + 2 * n_u) :=
  finCongr (show n_x + n_u + n_u = n_x + 2 * n_u by omega) <|
    finSumFinEquiv (m := n_x + n_u) (n := n_u) (Sum.inr iu)

/-- `splitAugCol (augColKx ix) = Sum.inl (Sum.inl ix)`. -/
@[simp] theorem splitAugCol_augColKx {n_x n_u : ℕ} (ix : Fin n_x) :
    splitAugCol (augColKx (n_u := n_u) ix) = Sum.inl (Sum.inl ix) := by
  simp [splitAugCol_def, augColKx]
/-- `splitAugCol (augColKr ir) = Sum.inl (Sum.inr ir)`. -/
@[simp] theorem splitAugCol_augColKr {n_x n_u : ℕ} (ir : Fin n_u) :
    splitAugCol (augColKr (n_x := n_x) ir) = Sum.inl (Sum.inr ir) := by
  simp [splitAugCol_def, augColKr]
/-- `splitAugCol (augColLam iu) = Sum.inr iu`. -/
@[simp] theorem splitAugCol_augColLam {n_x n_u : ℕ} (iu : Fin n_u) :
    splitAugCol (augColLam (n_x := n_x) iu) = Sum.inr iu := by
  simp [splitAugCol_def, augColLam]

/-- Injectivity of `augColKx`. -/
theorem augColKx_injective {n_x n_u : ℕ} : Function.Injective (@augColKx n_x n_u) :=
  fun _ _ h ↦ by simpa using congr_arg splitAugCol h
/-- Injectivity of `augColKr`. -/
theorem augColKr_injective {n_x n_u : ℕ} : Function.Injective (@augColKr n_x n_u) :=
  fun _ _ h ↦ by simpa using congr_arg splitAugCol h
/-- Injectivity of `augColLam`. -/
theorem augColLam_injective {n_x n_u : ℕ} : Function.Injective (@augColLam n_x n_u) :=
  fun _ _ h ↦ by simpa using congr_arg splitAugCol h

/-- Augmented regressor vector `Φ_a = [x_pᵀ, rᵀ, -Δuᵀ]ᵀ`. -/
noncomputable def augRegressor {n_x n_u : ℕ} (x_p : EuclideanSpace ℝ (Fin n_x))
    (r du : EuclideanSpace ℝ (Fin n_u)) : EuclideanSpace ℝ (Fin (n_x + 2 * n_u)) :=
  WithLp.toLp 2 fun j ↦ match splitAugCol j with
    | Sum.inl (Sum.inl ix) => x_p ix | Sum.inl (Sum.inr ir) => r ir | Sum.inr iu => -du iu
/-- Definitional unfolding of `augRegressor`. -/
theorem augRegressor_def {n_x n_u : ℕ} (x_p : EuclideanSpace ℝ (Fin n_x))
    (r du : EuclideanSpace ℝ (Fin n_u)) :
    augRegressor x_p r du = WithLp.toLp 2 fun j ↦ match splitAugCol j with
      | Sum.inl (Sum.inl ix) => x_p ix | Sum.inl (Sum.inr ir) => r ir | Sum.inr iu => -du iu := rfl

/-- True augmented parameter matrix `Θ_a = [K_x, K_r, diag(λ)]`. -/
def augParamTrue {n_x n_u : ℕ} (K_x : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r : Matrix (Fin n_u) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) :
    Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ :=
  Matrix.of fun i j ↦ match splitAugCol j with
    | Sum.inl (Sum.inl ix) => K_x i ix | Sum.inl (Sum.inr ir) => K_r i ir
    | Sum.inr iu => Matrix.diagonal lam i iu
/-- Definitional unfolding of `augParamTrue`. -/
theorem augParamTrue_def {n_x n_u : ℕ} (K_x : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r : Matrix (Fin n_u) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) :
    augParamTrue K_x K_r lam = Matrix.of fun i j ↦ match splitAugCol j with
      | Sum.inl (Sum.inl ix) => K_x i ix | Sum.inl (Sum.inr ir) => K_r i ir
      | Sum.inr iu => Matrix.diagonal lam i iu := rfl

/-- Entry of `augParamTrue` on the `K_x` block. -/
@[simp] theorem augParamTrue_augColKx {n_x n_u : ℕ} (K_x : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r : Matrix (Fin n_u) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) (i : Fin n_u) (ix : Fin n_x) :
    augParamTrue K_x K_r lam i (augColKx ix) = K_x i ix := by simp [augParamTrue_def]
/-- Entry of `augParamTrue` on the `K_r` block. -/
@[simp] theorem augParamTrue_augColKr {n_x n_u : ℕ} (K_x : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r : Matrix (Fin n_u) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) (i ir : Fin n_u) :
    augParamTrue K_x K_r lam i (augColKr ir) = K_r i ir := by simp [augParamTrue_def]
/-- Entry of `augParamTrue` on the `diag(λ)` block. -/
@[simp] theorem augParamTrue_augColLam {n_x n_u : ℕ} (K_x : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r : Matrix (Fin n_u) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) (i iu : Fin n_u) :
    augParamTrue K_x K_r lam i (augColLam iu) = Matrix.diagonal lam i iu := by
      simp [augParamTrue_def]

/-- Estimated augmented parameter matrix `Θ̂_a = [K̂_x, K̂_r, diag(λ̂)]`. -/
def augParamEst {n_x n_u : ℕ} (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ) :
    Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ := augParamTrue K_x_hat K_r_hat lam_hat
/-- Definitional unfolding of `augParamEst`. -/
theorem augParamEst_def {n_x n_u : ℕ} (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ) :
    augParamEst K_x_hat K_r_hat lam_hat = augParamTrue K_x_hat K_r_hat lam_hat := rfl

/-- Entry of `augParamEst` on the `K_x` block. -/
@[simp] theorem augParamEst_augColKx {n_x n_u : ℕ} (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ)
    (i : Fin n_u) (ix : Fin n_x) :
    augParamEst K_x_hat K_r_hat lam_hat i (augColKx ix) = K_x_hat i ix := by simp [augParamEst_def]
/-- Entry of `augParamEst` on the `K_r` block. -/
@[simp] theorem augParamEst_augColKr {n_x n_u : ℕ} (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ) (i ir : Fin n_u) :
    augParamEst K_x_hat K_r_hat lam_hat i (augColKr ir) = K_r_hat i ir := by simp [augParamEst_def]
/-- Entry of `augParamEst` on the `diag(λ)` block. -/
@[simp] theorem augParamEst_augColLam {n_x n_u : ℕ} (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ) (lam_hat : Fin n_u → ℝ) (i iu : Fin n_u) :
    augParamEst K_x_hat K_r_hat lam_hat i (augColLam iu) = Matrix.diagonal lam_hat i iu := by
  simp [augParamEst_def]

/-- Active-entry mask for the block-diagonal parameter matrix `[K_x, K_r, diag(λ)]`: `true` on
the `K_x` and `K_r` blocks and on the diagonal `i = iu` of the `diag(λ)` block, and `false` on
off-diagonal entries `i ≠ iu` of the `diag(λ)` block. -/
def augParamMask {n_x n_u : ℕ} (i : Fin n_u) (j : Fin (n_x + 2 * n_u)) : Bool :=
  match splitAugCol j with | Sum.inl _ => true | Sum.inr iu => decide (i = iu)
/-- Definitional unfolding of `augParamMask`. -/
theorem augParamMask_def {n_x n_u : ℕ} (i : Fin n_u) (j : Fin (n_x + 2 * n_u)) :
    augParamMask i j =
      match splitAugCol j with | Sum.inl _ => true | Sum.inr iu => decide (i = iu) := rfl

/-- Entry of `augParamMask` on the `K_x` block. -/
@[simp] theorem augParamMask_augColKx {n_x n_u : ℕ} (i : Fin n_u) (ix : Fin n_x) :
    augParamMask (n_x := n_x) (n_u := n_u) i (augColKx ix) = true := by simp [augParamMask_def]
/-- Entry of `augParamMask` on the `K_r` block. -/
@[simp] theorem augParamMask_augColKr {n_x n_u : ℕ} (i ir : Fin n_u) :
    augParamMask (n_x := n_x) (n_u := n_u) i (augColKr ir) = true := by simp [augParamMask_def]
/-- Entry of `augParamMask` on the `diag(λ)` block. -/
@[simp] theorem augParamMask_augColLam {n_x n_u : ℕ} (i iu : Fin n_u) :
    augParamMask (n_x := n_x) (n_u := n_u) i (augColLam iu) = decide (i = iu) := by
  simp [augParamMask_def]

/-- Off-diagonal entries in the `diag(λ)` block of `augParamTrue` vanish identically. -/
theorem augParamTrue_eq_zero_of_mask_false {n_x n_u : ℕ}
    (K_x : Matrix (Fin n_u) (Fin n_x) ℝ) (K_r : Matrix (Fin n_u) (Fin n_u) ℝ)
    (lam : Fin n_u → ℝ) {i : Fin n_u} {j : Fin (n_x + 2 * n_u)}
    (hmask : augParamMask i j = false) : augParamTrue K_x K_r lam i j = 0 := by
  rw [augParamTrue_def, Matrix.of_apply]; rw [augParamMask_def] at hmask
  cases hsplit : splitAugCol j with
  | inl _ => simp [hsplit] at hmask
  | inr iu =>
    simp only [hsplit, decide_eq_false_iff_not] at hmask
    simp [Matrix.diagonal_apply_ne _ hmask]

/-- Off-diagonal entries in the `diag(λ)` block of `augParamEst` vanish identically. -/
theorem augParamEst_eq_zero_of_mask_false {n_x n_u : ℕ}
    (K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ) (K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ)
    (lam_hat : Fin n_u → ℝ) {i : Fin n_u} {j : Fin (n_x + 2 * n_u)}
    (hmask : augParamMask i j = false) : augParamEst K_x_hat K_r_hat lam_hat i j = 0 :=
  augParamTrue_eq_zero_of_mask_false K_x_hat K_r_hat lam_hat hmask

/-- Block-diagonal Lyapunov weight `w_{i, j}` (`λ_i` on `[K_x, K_r]` and `1` on `diag(λ)`). -/
def augBlockWeight {n_x n_u : ℕ} (lam : Fin n_u → ℝ) (i : Fin n_u)
    (j : Fin (n_x + 2 * n_u)) : ℝ :=
  match splitAugCol j with | Sum.inl _ => lam i | Sum.inr _ => 1
/-- Definitional unfolding of `augBlockWeight`. -/
theorem augBlockWeight_def {n_x n_u : ℕ} (lam : Fin n_u → ℝ) (i : Fin n_u)
    (j : Fin (n_x + 2 * n_u)) :
    augBlockWeight lam i j = match splitAugCol j with | Sum.inl _ => lam i | Sum.inr _ => 1 := rfl

/-- Entrywise scaling of `M : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ` by `augBlockWeight lam`,
representing `[Λ M_{K_x}, Λ M_{K_r}, M_λ]`. -/
def augBlockMul {n_x n_u : ℕ} (lam : Fin n_u → ℝ)
    (M : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ :=
  Matrix.of fun i j ↦ augBlockWeight lam i j * M i j
/-- Entrywise evaluation of `augBlockMul`. -/
@[simp] theorem augBlockMul_apply {n_x n_u : ℕ} (lam : Fin n_u → ℝ)
    (M : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) (i : Fin n_u) (j : Fin (n_x + 2 * n_u)) :
    augBlockMul lam M i j = augBlockWeight lam i j * M i j := rfl

private def augColEquiv {n_x n_u : ℕ} : Fin (n_x + 2 * n_u) ≃ (Fin n_x ⊕ Fin n_u) ⊕ Fin n_u :=
  ((finCongr (by omega : n_x + 2 * n_u = (n_x + n_u) + n_u)).trans
    finSumFinEquiv.symm).trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))

private theorem splitAugCol_augColEquiv_symm {n_x n_u : ℕ} (s : (Fin n_x ⊕ Fin n_u) ⊕ Fin n_u) :
    splitAugCol (augColEquiv.symm s) = s := by
  rcases s with (_ | _) | _ <;> simp [splitAugCol_def, augColEquiv]

private theorem eq_augCol_cases {n_x n_u : ℕ} (j : Fin (n_x + 2 * n_u)) :
    (∃ ix, j = augColKx ix) ∨ (∃ ir, j = augColKr ir) ∨ (∃ iu, j = augColLam iu) := by
  rcases h : splitAugCol j with (ix | ir) | iu
  · exact Or.inl ⟨ix, augColEquiv.injective (h.trans (splitAugCol_augColKx ix).symm)⟩
  · exact Or.inr (Or.inl ⟨ir, augColEquiv.injective (h.trans (splitAugCol_augColKr ir).symm)⟩)
  · exact Or.inr (Or.inr ⟨iu, augColEquiv.injective (h.trans (splitAugCol_augColLam iu).symm)⟩)

/-- Squared Euclidean norm decomposition `‖augRegressor x_p r du‖^2 = ‖x_p‖^2 + ‖r‖^2 + ‖du‖^2`. -/
theorem norm_sq_augRegressor {n_x n_u : ℕ} (x_p : EuclideanSpace ℝ (Fin n_x))
    (r du : EuclideanSpace ℝ (Fin n_u)) :
    ‖augRegressor x_p r du‖ ^ 2 = ‖x_p‖ ^ 2 + ‖r‖ ^ 2 + ‖du‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← Equiv.sum_comp augColEquiv.symm]
  simp only [Fintype.sum_sum_type, augRegressor_def, WithLp.ofLp_toLp,
    splitAugCol_augColEquiv_symm, neg_sq]

private theorem augWeightedErr_row_eq {n_x n_u : ℕ} (lam lam_hat : Fin n_u → ℝ)
    (K_x K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x_p : EuclideanSpace ℝ (Fin n_x)) (r du : EuclideanSpace ℝ (Fin n_u)) (i : Fin n_u) :
    ∑ j : Fin (n_x + 2 * n_u),
      augBlockWeight lam i j *
        (augParamEst K_x_hat K_r_hat lam_hat i j - augParamTrue K_x K_r lam i j) *
        augRegressor x_p r du j =
      ((Matrix.diagonal lam * (K_x_hat - K_x)).toEuclideanLin x_p +
        (Matrix.diagonal lam * (K_r_hat - K_r)).toEuclideanLin r -
        (Matrix.diagonal (lam_hat - lam)).toEuclideanLin du) i := by
  rw [← Equiv.sum_comp augColEquiv.symm]
  simp only [Fintype.sum_sum_type, augBlockWeight_def, augParamEst_def, augParamTrue_def,
    augRegressor_def, Matrix.of_apply, WithLp.ofLp_toLp, splitAugCol_augColEquiv_symm,
    PiLp.add_apply, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal, Pi.sub_apply]
  have hdiag : ∀ {m : ℕ} (M N : Matrix (Fin n_u) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)),
      ∑ ix, lam i * (M i ix - N i ix) * v ix =
        ∑ ix, (∑ k, (if i = k then lam i else 0) * (M k ix - N k ix)) * v ix :=
    fun M N v ↦ Finset.sum_congr rfl fun ix _ ↦ by simp [mul_assoc]
  rw [hdiag K_x_hat K_x x_p, hdiag K_r_hat K_r r, show ∑ iu : Fin n_u,
      1 * ((if i = iu then lam_hat i else 0) - (if i = iu then lam i else 0)) * -du iu =
      -(∑ iu : Fin n_u, (if i = iu then lam_hat i - lam i else 0) * du iu) by
    simp only [one_mul, mul_neg, Finset.sum_neg_distrib]; exact congr_arg Neg.neg
      (Finset.sum_congr rfl fun iu _ ↦ by by_cases h : i = iu <;> simp [h, sub_mul])]; ring

/-- Unconditional algebraic identity connecting the block-weighted parameter error action
`B_p ((augBlockMul lam (Θ̂_a - Θ_a)) Φ_a)` to the exact augmented tracking-error dynamics
`\label{equ:e_u_dyn}`, valid under arbitrary input saturation without any `hunsat` hypothesis. -/
theorem effInputMatrix_augParamErr_eq {n_x n_u : ℕ}
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam lam_hat : Fin n_u → ℝ)
    (K_x K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ)
    (x_p : EuclideanSpace ℝ (Fin n_x)) (r du : EuclideanSpace ℝ (Fin n_u)) :
    B_p.toEuclideanLin
        ((augBlockMul lam
          (augParamEst K_x_hat K_r_hat lam_hat - augParamTrue K_x K_r lam)).toEuclideanLin
          (augRegressor x_p r du)) =
      B_p.toEuclideanLin
        ((Matrix.diagonal lam * (K_x_hat - K_x)).toEuclideanLin x_p +
          (Matrix.diagonal lam * (K_r_hat - K_r)).toEuclideanLin r -
          (Matrix.diagonal (lam_hat - lam)).toEuclideanLin du) := by
  congr 1; apply WithLp.ofLp_injective; ext i
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, augBlockMul_apply, Matrix.sub_apply] using
    augWeightedErr_row_eq lam lam_hat K_x K_x_hat K_r K_r_hat x_p r du i

/-- High-Order Tuner (HOT) normalization factor `N_t = 1 + μ ‖Φ_a‖^2`. -/
noncomputable def hotNormFactor {n : ℕ} (mu : ℝ) (phi_a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 + mu * ‖phi_a‖ ^ 2
/-- Definitional unfolding of `hotNormFactor`. -/
theorem hotNormFactor_def {n : ℕ} (mu : ℝ) (phi_a : EuclideanSpace ℝ (Fin n)) :
    hotNormFactor mu phi_a = 1 + mu * ‖phi_a‖ ^ 2 := rfl

/-- High-Order Tuner adaptation differential equations: for active entries
`augParamMask i j = true` of `[K_x, K_r, diag(λ)]`, `Ξ_a` and `Θ̂_a` satisfy the coupled HOT ODEs
for all `t ≥ t₀`; for off-diagonal entries `augParamMask i j = false` of the `diag(λ)` block, both
`Ξ_a` and `Θ̂_a` vanish identically on `ℝ`. -/
def IsMSACHOTSol {n_x n_u : ℕ} (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (γ β μ t₀ : ℝ)
    (e_u : ℝ → EuclideanSpace ℝ (Fin n_x)) (phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u)))
    (Ξ_a Θ_hat_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) : Prop :=
  (∀ t ≥ t₀, ∀ i j, augParamMask i j = true →
    HasDerivAt (fun s ↦ Ξ_a s i j)
      (-γ * ((B_pᵀ * P).toEuclideanLin (e_u t) i) * phi_a t j) t ∧
    HasDerivAt (fun s ↦ Θ_hat_a s i j)
      (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j)) t) ∧
  (∀ i j, augParamMask i j = false → ∀ s : ℝ, Ξ_a s i j = 0 ∧ Θ_hat_a s i j = 0)

/-- Definitional unfolding of `IsMSACHOTSol`. -/
theorem isMSACHOTSol_def {n_x n_u : ℕ} (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (γ β μ t₀ : ℝ)
    (e_u : ℝ → EuclideanSpace ℝ (Fin n_x)) (phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u)))
    (Ξ_a Θ_hat_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    IsMSACHOTSol B_p P γ β μ t₀ e_u phi_a Ξ_a Θ_hat_a ↔
      (∀ t ≥ t₀, ∀ i j, augParamMask i j = true →
        HasDerivAt (fun s ↦ Ξ_a s i j)
          (-γ * ((B_pᵀ * P).toEuclideanLin (e_u t) i) * phi_a t j) t ∧
        HasDerivAt (fun s ↦ Θ_hat_a s i j)
          (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j)) t) ∧
      (∀ i j, augParamMask i j = false → ∀ s : ℝ, Ξ_a s i j = 0 ∧ Θ_hat_a s i j = 0) :=
  Iff.rfl

/-- Active-entry `Ξ_a` derivative equation extracted from `IsMSACHOTSol`. -/
theorem isMSACHOTSol_hasDerivAt_xi {n_x n_u : ℕ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {γ β μ t₀ t : ℝ}
    {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)} {phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    {Ξ_a Θ_hat_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ e_u phi_a Ξ_a Θ_hat_a) (ht : t₀ ≤ t)
    {i : Fin n_u} {j : Fin (n_x + 2 * n_u)} (hmask : augParamMask i j = true) :
    HasDerivAt (fun s ↦ Ξ_a s i j)
      (-γ * ((B_pᵀ * P).toEuclideanLin (e_u t) i) * phi_a t j) t :=
  (hHOT.1 t ht i j hmask).1

/-- Active-entry `Θ̂_a` derivative equation extracted from `IsMSACHOTSol`. -/
theorem isMSACHOTSol_hasDerivAt_theta {n_x n_u : ℕ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {γ β μ t₀ t : ℝ}
    {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)} {phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    {Ξ_a Θ_hat_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ e_u phi_a Ξ_a Θ_hat_a) (ht : t₀ ≤ t)
    {i : Fin n_u} {j : Fin (n_x + 2 * n_u)} (hmask : augParamMask i j = true) :
    HasDerivAt (fun s ↦ Θ_hat_a s i j)
      (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j)) t :=
  (hHOT.1 t ht i j hmask).2

/-- Off-diagonal `diag(λ)` vanishing extracted from `IsMSACHOTSol`. -/
theorem isMSACHOTSol_eq_zero_of_mask_false {n_x n_u : ℕ}
    {B_p : Matrix (Fin n_x) (Fin n_u) ℝ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    {γ β μ t₀ : ℝ} {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    {Ξ_a Θ_hat_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ e_u phi_a Ξ_a Θ_hat_a)
    {i : Fin n_u} {j : Fin (n_x + 2 * n_u)} (hmask : augParamMask i j = false) (s : ℝ) :
    Ξ_a s i j = 0 ∧ Θ_hat_a s i j = 0 :=
  hHOT.2 i j hmask s

private theorem hasDerivAt_hotDiff_sq {n_x n_u : ℕ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {γ β μ t₀ t : ℝ}
    {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)} {phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    {Ξ_a Θ_hat_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ e_u phi_a Ξ_a Θ_hat_a) (ht : t₀ ≤ t)
    (i : Fin n_u) (j : Fin (n_x + 2 * n_u)) :
    HasDerivAt (fun s ↦ (Θ_hat_a s i j - Ξ_a s i j) ^ 2)
      (2 * (Θ_hat_a t i j - Ξ_a t i j) *
        (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j) -
          (-γ * ((B_pᵀ * P).toEuclideanLin (e_u t) i) * phi_a t j))) t := by
  cases hmask : augParamMask i j with
  | true =>
    refine (((isMSACHOTSol_hasDerivAt_theta hHOT ht hmask).sub
      (isMSACHOTSol_hasDerivAt_xi hHOT ht hmask)).pow 2).congr_deriv ?_
    dsimp only [Pi.sub_apply]; simp only [Nat.add_one_sub_one, pow_one]; ring
  | false =>
    have h0 := isMSACHOTSol_eq_zero_of_mask_false hHOT hmask
    rw [show (fun s ↦ (Θ_hat_a s i j - Ξ_a s i j) ^ 2) = fun _ ↦ 0 from
      funext fun s ↦ by simp [(h0 s).1, (h0 s).2]]
    simpa [(h0 t).1, (h0 t).2] using hasDerivAt_const t (0 : ℝ)

/-- Composite MSAC High-Order Tuner Lyapunov function. -/
noncomputable def msacLyapunov {n_x n_u : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ) (γ : ℝ)
    (lam : Fin n_u → ℝ) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) : ℝ :=
  Optimization.weightedNormSq P e_u +
    (1 / γ) * ∑ i, ∑ j, augBlockWeight lam i j * (Ξ_a i j - Θ_a i j) ^ 2 +
    (1 / γ) * ∑ i, ∑ j, augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2
/-- Definitional unfolding of `msacLyapunov`. -/
theorem msacLyapunov_def {n_x n_u : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ) (γ : ℝ)
    (lam : Fin n_u → ℝ) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    msacLyapunov P γ lam e_u Ξ_a Θ_a Θ_hat_a =
      Optimization.weightedNormSq P e_u +
        (1 / γ) * ∑ i, ∑ j, augBlockWeight lam i j * (Ξ_a i j - Θ_a i j) ^ 2 +
        (1 / γ) * ∑ i, ∑ j, augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2 := rfl

/-- Identification of `msacLyapunov` with shifted `blockHotLyapunov` under `augBlockWeight lam`. -/
theorem msacLyapunov_eq_blockHotLyapunov {n_x n_u : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ) (γ : ℝ)
    (lam : Fin n_u → ℝ) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    msacLyapunov P γ lam e_u Ξ_a Θ_a Θ_hat_a =
      blockHotLyapunov P (augBlockWeight lam) γ e_u (Ξ_a - Θ_a) (Θ_hat_a - Θ_a) := by
  simp only [msacLyapunov_def, blockHotLyapunov_def, blockFrobSq_def, Matrix.sub_apply,
    sub_sub_sub_cancel_right]

private theorem augBlockWeight_ge_min {n_x n_u : ℕ} {lam : Fin n_u → ℝ} {lam_min : ℝ}
    (hlam : ∀ i, lam_min ≤ lam i) (i : Fin n_u) (j : Fin (n_x + 2 * n_u)) :
    min lam_min 1 ≤ augBlockWeight (n_x := n_x) lam i j := by
  rw [augBlockWeight_def]; cases splitAugCol j with
  | inl _ => exact (min_le_left lam_min 1).trans (hlam i) | inr _ => exact min_le_right lam_min 1

private theorem min_weight_mul_sum_sq_le {n_x n_u : ℕ} {lam : Fin n_u → ℝ} {lam_min : ℝ}
    (hlam : ∀ i, lam_min ≤ lam i) (M : Fin n_u → Fin (n_x + 2 * n_u) → ℝ) :
    min lam_min 1 * ∑ i, ∑ j, M i j ^ 2 ≤
      ∑ i, ∑ j, augBlockWeight (n_x := n_x) lam i j * M i j ^ 2 := by
  simp only [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (augBlockWeight_ge_min (n_x := n_x) hlam i j) (sq_nonneg _)

private theorem augBlockWeight_le_max {n_x n_u : ℕ} {lam : Fin n_u → ℝ} {lam_max : ℝ}
    (hlam : ∀ i, lam i ≤ lam_max) (i : Fin n_u) (j : Fin (n_x + 2 * n_u)) :
    augBlockWeight (n_x := n_x) lam i j ≤ max lam_max 1 := by
  rw [augBlockWeight_def]; cases splitAugCol j with
  | inl _ => exact (hlam i).trans (le_max_left lam_max 1) | inr _ => exact le_max_right lam_max 1

private theorem augBlockWeight_sum_sq_nonneg {n_x n_u : ℕ} {lam : Fin n_u → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (M : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    0 ≤ ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), augBlockWeight lam i j * M i j ^ 2 :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg
    ((le_min le_rfl zero_le_one).trans (augBlockWeight_ge_min (n_x := n_x) hlam i j)) (sq_nonneg _)

/-- Nonnegativity of `msacLyapunov` when `P` is positive semidefinite, `0 < γ`, and `0 ≤ lam i`. -/
theorem msacLyapunov_nonneg {n_x n_u : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ} {γ : ℝ}
    {lam : Fin n_u → ℝ} (hP : P.PosSemidef) (hγ : 0 < γ) (hlam : ∀ i, 0 ≤ lam i)
    (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    0 ≤ msacLyapunov P γ lam e_u Ξ_a Θ_a Θ_hat_a :=
  msacLyapunov_eq_blockHotLyapunov P γ lam e_u Ξ_a Θ_a Θ_hat_a ▸ blockHotLyapunov_nonneg hP hγ
    (fun i j ↦ (le_min le_rfl zero_le_one).trans (augBlockWeight_ge_min (n_x := n_x) hlam i j))
    e_u (Ξ_a - Θ_a) (Θ_hat_a - Θ_a)

/-- Exact time derivative of `msacLyapunov` along the augmented error and HOT adaptation laws. -/
theorem hasDerivAt_msacLyapunov {n_x n_u : ℕ} {A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_p : Matrix (Fin n_x) (Fin n_u) ℝ} {P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ} {γ β μ t₀ t : ℝ} (hLyap : IsHurwitzLyapunov A_m P Q)
    (hγ : γ ≠ 0) {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {r : ℝ → EuclideanSpace ℝ (Fin n_u)} {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ} {lam_hat : ℝ → Fin n_u → ℝ}
    {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ} {u_max : ℝ} (ht : t₀ ≤ t)
    (he_u : HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
        B_p.toEuclideanLin
          ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
            (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
            (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s))) :
    HasDerivAt
      (fun s ↦ msacLyapunov P γ lam ((x_p s - x_m s) - e_Δ s) (Ξ_a s)
        (augParamTrue K_x K_r lam) (augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)))
      (-Optimization.weightedNormSq Q ((x_p t - x_m t) - e_Δ t) +
        4 * ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
          augBlockWeight lam i j *
            (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) i j - Ξ_a t i j) *
            ((B_pᵀ * P).toEuclideanLin ((x_p t - x_m t) - e_Δ t) i) *
            augRegressor (x_p t) (r t)
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) j -
        (2 * β / γ) * hotNormFactor μ
          (augRegressor (x_p t) (r t)
            (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) *
          ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
            augBlockWeight lam i j *
              (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) i j - Ξ_a t i j) ^ 2) t := by
  let e_u : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (x_p s - x_m s) - e_Δ s
  let du : ℝ → EuclideanSpace ℝ (Fin n_u) :=
    fun s ↦ satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))
  let phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u)) :=
    fun s ↦ augRegressor (x_p s) (r s) (du s)
  let Θ_a := augParamTrue K_x K_r lam
  let Θ_hat_a := fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)
  let errVec := (Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
    (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
    (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin (du t)
  let bp : Fin n_u → ℝ := fun i ↦ (B_pᵀ * P).toEuclideanLin (e_u t) i
  let w := augBlockWeight (n_x := n_x) lam
  have hV_quad : HasDerivAt (fun s ↦ Optimization.weightedNormSq P (e_u s))
      (-Optimization.weightedNormSq Q (e_u t) +
        2 * ⟪(B_pᵀ * P).toEuclideanLin (e_u t), errVec⟫_ℝ) t :=
    (hasDerivAt_const_weightedNormSq hLyap.1 he_u).congr_deriv <| by
      rw [inner_add_right, mul_add, two_inner_P_A_eq_neg_Q hLyap.1 hLyap.2.2.2.2 (e_u t),
        show ⟪P.toEuclideanLin (e_u t), B_p.toEuclideanLin errVec⟫_ℝ =
          ⟪(B_pᵀ * P).toEuclideanLin (e_u t), errVec⟫_ℝ by
        rw [real_inner_comm, Optimization.isAdjointPair_toEuclideanLin_transpose,
          ← toEuclideanLin_mul_apply, real_inner_comm]]
  have hS1 : HasDerivAt (fun s ↦ (1 / γ) * ∑ i, ∑ j, w i j * (Ξ_a s i j - Θ_a i j) ^ 2)
      ((1 / γ) * ∑ i, ∑ j, w i j * (2 * (Ξ_a t i j - Θ_a i j) * (-γ * bp i * phi_a t j))) t :=
    HasDerivAt.const_mul (1 / γ) (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ by
      cases hmask : augParamMask i j with
      | true =>
        exact HasDerivAt.const_mul (w i j)
          ((((isMSACHOTSol_hasDerivAt_xi hHOT ht hmask).sub_const (Θ_a i j)).pow 2).congr_deriv
            (by dsimp [bp, e_u, phi_a, du]; ring))
      | false =>
        have h0 := isMSACHOTSol_eq_zero_of_mask_false hHOT hmask
        have hΘ0 : Θ_a i j = 0 := augParamTrue_eq_zero_of_mask_false K_x K_r lam hmask
        rw [show (fun s ↦ w i j * (Ξ_a s i j - Θ_a i j) ^ 2) = fun _ ↦ 0 from
          funext fun s ↦ by simp [(h0 s).1, hΘ0]]
        simpa [(h0 t).1, hΘ0] using hasDerivAt_const t (0 : ℝ))
  have hS2 : HasDerivAt (fun s ↦ (1 / γ) * ∑ i, ∑ j, w i j * (Θ_hat_a s i j - Ξ_a s i j) ^ 2)
      ((1 / γ) * ∑ i, ∑ j, w i j * (2 * (Θ_hat_a t i j - Ξ_a t i j) *
        (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j) -
          (-γ * bp i * phi_a t j)))) t :=
    HasDerivAt.const_mul (1 / γ) (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      HasDerivAt.const_mul (w i j) (hasDerivAt_hotDiff_sq hHOT ht i j))
  refine ((hV_quad.add hS1).add hS2).congr_deriv ?_
  rw [show ⟪(B_pᵀ * P).toEuclideanLin (e_u t), errVec⟫_ℝ =
      ∑ i, ∑ j, w i j * (Θ_hat_a t i j - Θ_a i j) * bp i * phi_a t j by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← augWeightedErr_row_eq lam (lam_hat t) K_x (K_x_hat t) K_r (K_r_hat t)
      (x_p t) (r t) (du t) i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w, bp]; ring]
  have h_tot := congr_arg (-Optimization.weightedNormSq Q (e_u t) + ·) (show ∑ i, ∑ j,
      (2 * (w i j * (Θ_hat_a t i j - Θ_a i j) * bp i * phi_a t j) +
        (1 / γ) * (w i j * (2 * (Ξ_a t i j - Θ_a i j) * (-γ * bp i * phi_a t j))) +
        (1 / γ) * (w i j * (2 * (Θ_hat_a t i j - Ξ_a t i j) *
          (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j) -
            (-γ * bp i * phi_a t j))))) =
      4 * ∑ i, ∑ j, w i j * (Θ_hat_a t i j - Ξ_a t i j) * bp i * phi_a t j -
      (2 * β / γ) * hotNormFactor μ (phi_a t) * ∑ i, ∑ j, w i j * (Θ_hat_a t i j - Ξ_a t i j) ^ 2 by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by field_simp [hγ]; ring)
  dsimp only [e_u, Θ_a, Θ_hat_a, phi_a, du, bp, w] at h_tot ⊢
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, add_assoc] at h_tot ⊢; linarith

private theorem deriv_msacLyapunov_bound {n_x n_u : ℕ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ}
    {q_min lam_min lam_max γ β μ c_e : ℝ} (hc_e : 0 < c_e) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * c_e) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (e_u : EuclideanSpace ℝ (Fin n_x)) (phi_a : EuclideanSpace ℝ (Fin (n_x + 2 * n_u)))
    (Ξ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    -Optimization.weightedNormSq Q e_u +
      4 * ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) *
          ((B_pᵀ * P).toEuclideanLin e_u i) * phi_a j -
      (2 * β / γ) * hotNormFactor μ phi_a *
        ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
          augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2 ≤
    -(q_min - c_e) * ‖e_u‖ ^ 2 - (2 * β * min lam_min 1 / γ) *
      ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), (Θ_hat_a i j - Ξ_a i j) ^ 2 := by
  let w_min := min lam_min 1; let w_max := max lam_max 1; let C_PB := ‖matCLM (B_pᵀ * P)‖
  have hw_min_pos : 0 < w_min := lt_min hlam_min zero_lt_one
  have hw_max_pos : 0 < w_max := lt_of_lt_of_le zero_lt_one (le_max_right lam_max 1)
  have hw_nn : ∀ i j, 0 ≤ augBlockWeight (n_x := n_x) lam i j := fun i j ↦
    hw_min_pos.le.trans (augBlockWeight_ge_min (n_x := n_x) (fun k ↦ (hlam_bounds k).1) i j)
  let SE := ∑ i, ∑ j, augBlockWeight (n_x := n_x) lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2
  let SB := ∑ i, ∑ j,
    augBlockWeight (n_x := n_x) lam i j * ((B_pᵀ * P).toEuclideanLin e_u i * phi_a j) ^ 2
  let S_sum := ∑ i, ∑ j, augBlockWeight (n_x := n_x) lam i j * (Θ_hat_a i j - Ξ_a i j) *
    ((B_pᵀ * P).toEuclideanLin e_u i) * phi_a j
  let S_raw := ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), (Θ_hat_a i j - Ξ_a i j) ^ 2
  have hSE_nn : 0 ≤ SE :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn i j) (sq_nonneg _)
  have hSB_le : SB ≤ w_max * C_PB ^ 2 * ‖e_u‖ ^ 2 * ‖phi_a‖ ^ 2 := by
    have hprod : ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        w_max * (((B_pᵀ * P).toEuclideanLin e_u i) ^ 2 * (phi_a j) ^ 2) =
        w_max * ‖(B_pᵀ * P).toEuclideanLin e_u‖ ^ 2 * ‖phi_a‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    have hsum : SB ≤ w_max * ‖(B_pᵀ * P).toEuclideanLin e_u‖ ^ 2 * ‖phi_a‖ ^ 2 :=
      hprod ▸ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        have hw := augBlockWeight_le_max (n_x := n_x) (fun k ↦ (hlam_bounds k).2) i j
        nlinarith [sq_nonneg ((B_pᵀ * P).toEuclideanLin e_u i * phi_a j),
          show ((B_pᵀ * P).toEuclideanLin e_u i * phi_a j) ^ 2 =
            ((B_pᵀ * P).toEuclideanLin e_u i) ^ 2 * (phi_a j) ^ 2 by ring]
    have h2 : ‖(B_pᵀ * P).toEuclideanLin e_u‖ ^ 2 ≤ C_PB ^ 2 * ‖e_u‖ ^ 2 := by
      nlinarith [norm_toEuclideanLin_le (B_pᵀ * P) e_u,
        norm_nonneg ((B_pᵀ * P).toEuclideanLin e_u), norm_nonneg e_u,
        norm_nonneg (matCLM (B_pᵀ * P))]
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖phi_a‖)) hw_max_pos.le]
  have hcross_sq : S_sum ^ 2 ≤ SE * SB := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ (α := Fin n_u × Fin (n_x + 2 * n_u)))
      (fun p ↦ Real.sqrt (augBlockWeight lam p.1 p.2) * (Θ_hat_a p.1 p.2 - Ξ_a p.1 p.2))
      (fun p ↦ Real.sqrt (augBlockWeight lam p.1 p.2) *
        ((B_pᵀ * P).toEuclideanLin e_u p.1 * phi_a p.2))
    have hsq : ∀ f : Fin n_u → Fin (n_x + 2 * n_u) → ℝ,
        ∑ p : Fin n_u × Fin (n_x + 2 * n_u),
          (Real.sqrt (augBlockWeight lam p.1 p.2) * f p.1 p.2) ^ 2 =
        ∑ i, ∑ j, augBlockWeight lam i j * f i j ^ 2 := fun f ↦ by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl
        fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn i j)]
    rw [Fintype.sum_prod_type, hsq (fun i j ↦ Θ_hat_a i j - Ξ_a i j),
      hsq (fun i j ↦ (B_pᵀ * P).toEuclideanLin e_u i * phi_a j)] at hcs
    refine (le_of_eq ?_).trans hcs
    dsimp only [S_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (Real.sqrt (augBlockWeight lam i j) * (Θ_hat_a i j - Ξ_a i j)) *
        (Real.sqrt (augBlockWeight lam i j) * ((B_pᵀ * P).toEuclideanLin e_u i * phi_a j)) =
        (Real.sqrt (augBlockWeight lam i j)) ^ 2 * (Θ_hat_a i j - Ξ_a i j) *
          ((B_pᵀ * P).toEuclideanLin e_u i) * phi_a j by ring, Real.sq_sqrt (hw_nn i j)]
  have hcross_bound : 4 * S_sum ≤
      c_e * ‖e_u‖ ^ 2 + (4 * w_max * C_PB ^ 2 * ‖phi_a‖ ^ 2 / c_e) * SE := by
    have hprod : 16 * S_sum ^ 2 ≤ 4 * (c_e * ‖e_u‖ ^ 2) *
        ((4 * w_max * C_PB ^ 2 * ‖phi_a‖ ^ 2 / c_e) * SE) := by
      rw [show 4 * (c_e * ‖e_u‖ ^ 2) * ((4 * w_max * C_PB ^ 2 * ‖phi_a‖ ^ 2 / c_e) * SE) =
        16 * (SE * (w_max * C_PB ^ 2 * ‖e_u‖ ^ 2 * ‖phi_a‖ ^ 2)) by field_simp [hc_e.ne']; ring]
      exact mul_le_mul_of_nonneg_left (hcross_sq.trans (mul_le_mul_of_nonneg_left hSB_le hSE_nn))
        (by norm_num)
    nlinarith [sq_nonneg (c_e * ‖e_u‖ ^ 2 - (4 * w_max * C_PB ^ 2 * ‖phi_a‖ ^ 2 / c_e) * SE),
      show 0 ≤ c_e * ‖e_u‖ ^ 2 by positivity,
      show 0 ≤ (4 * w_max * C_PB ^ 2 * ‖phi_a‖ ^ 2 / c_e) * SE by positivity]
  have hμ_bound : (4 * w_max * C_PB ^ 2 * ‖phi_a‖ ^ 2 / c_e) * SE ≤
      (2 * β * μ * ‖phi_a‖ ^ 2 / γ) * SE := by
    refine mul_le_mul_of_nonneg_right ?_ hSE_nn
    have hμ' := (div_le_iff₀ (mul_pos hβ hc_e)).mp hμ; rw [div_le_div_iff₀ hc_e hγ]
    linarith [mul_le_mul_of_nonneg_left hμ' (show 0 ≤ 2 * ‖phi_a‖ ^ 2 by positivity)]
  have hSE_lower : (2 * β * w_min / γ) * S_raw ≤ (2 * β / γ) * SE :=
    (show (2 * β * w_min / γ) * S_raw = (2 * β / γ) * (w_min * S_raw) by ring) ▸
      mul_le_mul_of_nonneg_left
        (min_weight_mul_sum_sq_le (n_x := n_x) (fun k ↦ (hlam_bounds k).1) _) (by positivity)
  have hN_expand : (2 * β / γ) * hotNormFactor μ phi_a * SE =
      (2 * β / γ) * SE + (2 * β * μ * ‖phi_a‖ ^ 2 / γ) * SE := by rw [hotNormFactor_def]; ring
  change -Optimization.weightedNormSq Q e_u + 4 * S_sum -
    (2 * β / γ) * hotNormFactor μ phi_a * SE ≤
      -(q_min - c_e) * ‖e_u‖ ^ 2 - (2 * β * w_min / γ) * S_raw
  linarith [show -Optimization.weightedNormSq Q e_u ≤ -q_min * ‖e_u‖ ^ 2 by linarith [hQ_lower e_u],
    hcross_bound, hμ_bound, hSE_lower, hN_expand]

/-- Negative-semidefinite Lyapunov dissipation bound: when
`μ ≥ 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min)`, `V̇(t)` is bounded above by
`-(q_min / 2) * ‖e_u t‖ ^ 2 - (2 * β * min lam_min 1 / γ) * ∑ i, ∑ j, (Θ̂_a t i j - Ξ_a t i j) ^ 2`.
-/
theorem deriv_msacLyapunov_le_zero {n_x n_u : ℕ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ} {q_min lam_min lam_max γ β μ : ℝ}
    (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (e_u : EuclideanSpace ℝ (Fin n_x)) (phi_a : EuclideanSpace ℝ (Fin (n_x + 2 * n_u)))
    (Ξ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    -Optimization.weightedNormSq Q e_u +
      4 * ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) *
          ((B_pᵀ * P).toEuclideanLin e_u i) * phi_a j -
      (2 * β / γ) * hotNormFactor μ phi_a *
        ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
          augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2 ≤
    -(q_min / 2) * ‖e_u‖ ^ 2 - (2 * β * min lam_min 1 / γ) *
      ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), (Θ_hat_a i j - Ξ_a i j) ^ 2 :=
  (deriv_msacLyapunov_bound (half_pos hq_min) hlam_min hlam_bounds hγ hβ
    (by simpa only [show 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * (q_min / 2)) =
      4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) by ring] using hμ)
    hQ_lower e_u phi_a Ξ_a Θ_hat_a).trans_eq (by ring)

/-- Sharp non-positivity of the MSAC Lyapunov derivative: when
`μ ≥ 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min)`, `V̇(t)` is bounded above
by `-(2 * β * min lam_min 1 / γ) * ∑ i, ∑ j, (Θ̂_a i j - Ξ_a i j) ^ 2 ≤ 0`. -/
theorem deriv_msacLyapunov_nonpos {n_x n_u : ℕ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ} {q_min lam_min lam_max γ β μ : ℝ}
    (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (e_u : EuclideanSpace ℝ (Fin n_x)) (phi_a : EuclideanSpace ℝ (Fin (n_x + 2 * n_u)))
    (Ξ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    -Optimization.weightedNormSq Q e_u +
      4 * ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) *
          ((B_pᵀ * P).toEuclideanLin e_u i) * phi_a j -
      (2 * β / γ) * hotNormFactor μ phi_a *
        ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
          augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2 ≤ 0 := by
  have hb := deriv_msacLyapunov_bound hq_min hlam_min hlam_bounds hγ hβ hμ hQ_lower
    e_u phi_a Ξ_a Θ_hat_a
  have hw : 0 ≤ 2 * β * min lam_min 1 / γ :=
    div_nonneg (mul_nonneg (by positivity) (le_min hlam_min.le zero_le_one)) hγ.le
  have hs : 0 ≤ ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), (Θ_hat_a i j - Ξ_a i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [mul_nonneg hw hs]

/-- Monotonicity `V(t) ≤ V(t₀)` for all `t ≥ t₀` along MSAC High-Order Tuner trajectories. -/
theorem msacLyapunov_le_initial {n_x n_u : ℕ} {A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_p : Matrix (Fin n_x) (Fin n_u) ℝ} {P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ} {q_min lam_min lam_max γ β μ t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hμ : 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ} {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ} {u_max : ℝ}
    (he_u : ∀ t ≥ t₀, HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
        B_p.toEuclideanLin
          ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
            (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
            (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)))
    {t : ℝ} (ht : t₀ ≤ t) :
    msacLyapunov P γ lam ((x_p t - x_m t) - e_Δ t) (Ξ_a t)
        (augParamTrue K_x K_r lam) (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t)) ≤
      msacLyapunov P γ lam ((x_p t₀ - x_m t₀) - e_Δ t₀) (Ξ_a t₀)
        (augParamTrue K_x K_r lam) (augParamEst (K_x_hat t₀) (K_r_hat t₀) (lam_hat t₀)) :=
  (antitoneOn_Ici_of_hasDerivAt_nonpos
    (fun s hs ↦ hasDerivAt_msacLyapunov hLyap hγ.ne' hs (he_u s hs) hHOT) fun _ _ ↦
    deriv_msacLyapunov_nonpos hq_min hlam_min hlam_bounds hγ hβ hμ hQ_lower _ _ _ _)
    le_rfl ht ht

/-- Uniform `ℒ_∞` bound on the augmented error `‖e_u t‖ ^ 2 ≤ V(t) / p_min`. -/
theorem norm_augError_sq_le_of_lyapunov {n_x n_u : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    {γ p_min : ℝ} {lam : Fin n_u → ℝ} (hp_min : 0 < p_min) (hγ : 0 < γ)
    (hlam : ∀ i, 0 ≤ lam i) (hP_lower : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v)
    (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    ‖e_u‖ ^ 2 ≤ msacLyapunov P γ lam e_u Ξ_a Θ_a Θ_hat_a / p_min := by
  rw [le_div_iff₀ hp_min, mul_comm, msacLyapunov_def]
  have h1 := augBlockWeight_sum_sq_nonneg (n_x := n_x) hlam (Ξ_a - Θ_a)
  have h2 := augBlockWeight_sum_sq_nonneg (n_x := n_x) hlam (Θ_hat_a - Ξ_a)
  simp only [Matrix.sub_apply] at h1 h2; nlinarith [hP_lower e_u, show 0 ≤ 1 / γ by positivity]

/-- Uniform `ℒ_∞` bound on the squared Frobenius parameter estimation error
`∑ i, ∑ j, (Θ̂_a i j - Θ_a i j)^2 ≤ (2 * γ / min lam_min 1) * V`. -/
theorem norm_augParamErr_le_of_lyapunov {n_x n_u : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    {γ lam_min : ℝ} {lam : Fin n_u → ℝ} (hP : P.PosSemidef) (hγ : 0 < γ)
    (hlam_min : 0 < lam_min) (hlam : ∀ i, lam_min ≤ lam i) (e_u : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ) :
    ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), (Θ_hat_a i j - Θ_a i j) ^ 2 ≤
      (2 * γ / min lam_min 1) * msacLyapunov P γ lam e_u Ξ_a Θ_a Θ_hat_a := by
  let w_min := min lam_min 1; have hw_min_pos : 0 < w_min := lt_min hlam_min zero_lt_one
  let W1 := ∑ i, ∑ j, augBlockWeight (n_x := n_x) lam i j * (Ξ_a i j - Θ_a i j) ^ 2
  let W2 := ∑ i, ∑ j, augBlockWeight (n_x := n_x) lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2
  have htri : ∑ i, ∑ j, (Θ_hat_a i j - Θ_a i j) ^ 2 ≤
      2 * (∑ i, ∑ j, (Ξ_a i j - Θ_a i j) ^ 2) + 2 * (∑ i, ∑ j, (Θ_hat_a i j - Ξ_a i j) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [show Θ_hat_a i j - Θ_a i j = (Ξ_a i j - Θ_a i j) + (Θ_hat_a i j - Ξ_a i j) by ring]
    nlinarith [sq_nonneg ((Ξ_a i j - Θ_a i j) - (Θ_hat_a i j - Ξ_a i j))]
  let hW := fun M ↦ min_weight_mul_sum_sq_le (n_x := n_x) hlam M
  rw [msacLyapunov_def, div_mul_eq_mul_div, le_div_iff₀' hw_min_pos]
  change w_min * (∑ i, ∑ j, (Θ_hat_a i j - Θ_a i j) ^ 2) ≤
    (2 * γ) * (Optimization.weightedNormSq P e_u + (1 / γ) * W1 + (1 / γ) * W2)
  rw [show (2 * γ) * (Optimization.weightedNormSq P e_u + (1 / γ) * W1 + (1 / γ) * W2) =
      2 * γ * Optimization.weightedNormSq P e_u + 2 * W1 + 2 * W2 by field_simp [hγ.ne']]
  nlinarith [htri, hW (fun i j ↦ Ξ_a i j - Θ_a i j), hW (fun i j ↦ Θ_hat_a i j - Ξ_a i j),
    Optimization.weightedNormSq_nonneg hP e_u]

/-- Barbalat convergence of the augmented tracking error `‖e_u t‖ → 0` and HOT auxiliary difference
`∑ i, ∑ j, (Θ̂_a t i j - Ξ_a t i j) ^ 2 → 0` when `Φ_a` is continuous and bounded on `[t₀, ∞)`. -/
theorem tendsto_augError_and_hotDiff_zero {n_x n_u : ℕ} {A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_p : Matrix (Fin n_x) (Fin n_u) ℝ} {P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ} {p_min q_min lam_min lam_max γ β μ M_φ t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hp_min : 0 < p_min) (hq_min : 0 < q_min)
    (hlam_min : 0 < lam_min) (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max)
    (hγ : 0 < γ) (hβ : 0 < β) (hM_φ : 0 ≤ M_φ)
    (hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hP_lower : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ} {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ} {u_max : ℝ}
    (he_u : ∀ t ≥ t₀, HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
        B_p.toEuclideanLin
          ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
            (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
            (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)))
    (hPhi_cont : ContinuousOn
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s)))) (Ici t₀))
    (hPhi_bound : ∀ t ≥ t₀,
      ‖augRegressor (x_p t) (r t)
        (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))‖ ≤ M_φ) :
    Tendsto (fun t ↦ ‖(x_p t - x_m t) - e_Δ t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) i j - Ξ_a t i j) ^ 2) atTop (𝓝 0) := by
  let e_u := fun s ↦ (x_p s - x_m s) - e_Δ s
  let du := fun s ↦ satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))
  let phi_a := fun s ↦ augRegressor (x_p s) (r s) (du s)
  let Θ_a := augParamTrue K_x K_r lam; let f := fun s ↦ ‖e_u s‖ ^ 2
  let Θ_hat_a := fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)
  let V := fun s ↦ msacLyapunov P γ lam (e_u s) (Ξ_a s) Θ_a (Θ_hat_a s)
  let g := fun s ↦ ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), (Θ_hat_a s i j - Ξ_a s i j) ^ 2
  let w_min := min lam_min 1; let w_max := max lam_max 1
  let c1 := q_min / 2; let c2 := 2 * β * w_min / γ
  have hw_min_pos : 0 < w_min := lt_min hlam_min zero_lt_one
  have hc1_pos : 0 < c1 := half_pos hq_min; have hc2_pos : 0 < c2 := by positivity
  let dV := fun s ↦ -Optimization.weightedNormSq Q (e_u s) +
    4 * ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
      augBlockWeight lam i j * (Θ_hat_a s i j - Ξ_a s i j) *
        ((B_pᵀ * P).toEuclideanLin (e_u s) i) * phi_a s j -
    (2 * β / γ) * hotNormFactor μ (phi_a s) * ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
      augBlockWeight lam i j * (Θ_hat_a s i j - Ξ_a s i j) ^ 2
  have hdV_bound : ∀ s ≥ t₀, c1 * f s + c2 * g s ≤ -dV s := fun s _ ↦ by
    have hle := deriv_msacLyapunov_le_zero hq_min hlam_min hlam_bounds hγ hβ hμ hQ_lower
      (e_u s) (phi_a s) (Ξ_a s) (Θ_hat_a s)
    dsimp [dV, c1, c2, w_min, f, g] at hle ⊢; linarith
  have he_u_cont : ContinuousOn e_u (Ici t₀) :=
    fun s hs ↦ (he_u s hs).continuousAt.continuousWithinAt
  have hΞΘ_cont : ∀ i j, ContinuousOn (fun s ↦ Ξ_a s i j) (Ici t₀) ∧
      ContinuousOn (fun s ↦ Θ_hat_a s i j) (Ici t₀) := fun i j ↦ by
    cases hmask : augParamMask i j with
    | true => exact ⟨fun s hs ↦
        (isMSACHOTSol_hasDerivAt_xi hHOT hs hmask).continuousAt.continuousWithinAt, fun s hs ↦
        (isMSACHOTSol_hasDerivAt_theta hHOT hs hmask).continuousAt.continuousWithinAt⟩
    | false =>
      have h0 := isMSACHOTSol_eq_zero_of_mask_false hHOT hmask
      rw [show (fun s ↦ Ξ_a s i j) = fun _ ↦ 0 from funext fun s ↦ (h0 s).1,
        show (fun s ↦ Θ_hat_a s i j) = fun _ ↦ 0 from funext fun s ↦ (h0 s).2]
      exact ⟨continuousOn_const, continuousOn_const⟩
  have hdV_cont : ContinuousOn dV (Ici t₀) := by
    have hCLM : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin n_x) ℝ),
        ContinuousOn (fun s ↦ M.toEuclideanLin (e_u s)) (Ici t₀) :=
      fun M ↦ (continuous_matCLM.comp_continuousOn continuousOn_const).clm_apply he_u_cont
    have hP1 : ∀ i, Continuous (fun v : EuclideanSpace ℝ (Fin n_u) ↦ v i) :=
      fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n_u) →L[ℝ] ℝ).continuous
    have hP2 : ∀ j, Continuous (fun v : EuclideanSpace ℝ (Fin (n_x + 2 * n_u)) ↦ v j) :=
      fun j ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (n_x + 2 * n_u)) →L[ℝ] ℝ).continuous
    let wc := fun i j ↦
      continuousOn_const (s := Ici t₀) (c := augBlockWeight (n_x := n_x) lam i j)
    let hD := fun i j ↦ (hΞΘ_cont i j).2.sub (hΞΘ_cont i j).1
    exact ((he_u_cont.inner (hCLM Q)).neg.add (continuousOn_const.mul (continuousOn_sum_univ
      fun i ↦ continuousOn_sum_univ fun j ↦ (((wc i j).mul (hD i j)).mul
        ((hP1 i).comp_continuousOn (hCLM (B_pᵀ * P)))).mul
        ((hP2 j).comp_continuousOn hPhi_cont)))).sub ((continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul (hPhi_cont.norm.pow 2)))).mul
      (continuousOn_sum_univ fun i ↦ continuousOn_sum_univ fun j ↦
        (wc i j).mul ((hD i j).pow 2)))
  have hV_nn : ∀ s ≥ t₀, 0 ≤ V s := fun s _ ↦ msacLyapunov_nonneg hLyap.2.1.posSemidef hγ
    (fun i ↦ hlam_min.le.trans (hlam_bounds i).1) _ _ _ _
  have hg_nn : ∀ s, 0 ≤ g s :=
    fun s ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hV_deriv : ∀ s ≥ t₀, HasDerivAt V (dV s) s :=
    fun s hs ↦ hasDerivAt_msacLyapunov hLyap hγ.ne' hs (he_u s hs) hHOT
  have hf_int : IntegrableOn f (Ici t₀) volume :=
    integrableOn_Ici_of_lyapunov_dissipation hc1_pos hV_deriv hdV_cont (he_u_cont.norm.pow 2)
      (fun _ _ ↦ sq_nonneg _) hV_nn fun s hs ↦ by
        linarith [hdV_bound s hs, mul_nonneg hc2_pos.le (hg_nn s)]
  have hg_int : IntegrableOn g (Ici t₀) volume :=
    integrableOn_Ici_of_lyapunov_dissipation hc2_pos hV_deriv hdV_cont
      (continuousOn_sum_univ fun i ↦ continuousOn_sum_univ fun j ↦
        ((hΞΘ_cont i j).2.sub (hΞΘ_cont i j).1).pow 2) (fun s _ ↦ hg_nn s) hV_nn
      fun s hs ↦ by linarith [hdV_bound s hs, show 0 ≤ c1 * f s by positivity]
  have hμ2 : 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ := by
    have hw_max_nn : 0 ≤ max lam_max 1 := zero_le_one.trans (le_max_right _ _)
    exact le_trans (by gcongr; norm_num) hμ
  have hV_bound : ∀ s ≥ t₀, V s ≤ V t₀ := fun s hs ↦
    msacLyapunov_le_initial hLyap hq_min hlam_min hlam_bounds hγ hβ hμ2 hQ_lower he_u hHOT hs
  let M_eu := Real.sqrt (V t₀ / p_min); let M_err := Real.sqrt ((2 * γ / w_min) * V t₀)
  have heu_bound : ∀ s ≥ t₀, ‖e_u s‖ ≤ M_eu := fun s hs ↦ by
    have hsq := (norm_augError_sq_le_of_lyapunov hp_min hγ
        (fun i ↦ hlam_min.le.trans (hlam_bounds i).1) hP_lower (e_u s) (Ξ_a s) Θ_a
        (Θ_hat_a s)).trans (div_le_div_of_nonneg_right (hV_bound s hs) hp_min.le)
    rw [← Real.sq_sqrt (div_nonneg (hV_nn t₀ le_rfl) hp_min.le)] at hsq
    nlinarith [norm_nonneg (e_u s), Real.sqrt_nonneg (V t₀ / p_min)]
  have hw_nonneg : ∀ i j, 0 ≤ augBlockWeight (n_x := n_x) lam i j := fun i j ↦
    hw_min_pos.le.trans (augBlockWeight_ge_min (n_x := n_x) (fun k ↦ (hlam_bounds k).1) i j)
  have hPhi_j : ∀ s ≥ t₀, ∀ j, |phi_a s j| ≤ M_φ :=
    fun s hs j ↦ (PiLp.norm_apply_le (phi_a s) j).trans (hPhi_bound s hs)
  have hVt0 := hV_nn t₀ le_rfl
  have h_entry_le_Merr : ∀ M : Fin n_u → Fin (n_x + 2 * n_u) → ℝ,
      (∑ i', ∑ j', M i' j' ^ 2) ≤ (2 * γ / w_min) * V t₀ → ∀ i j, |M i j| ≤ M_err :=
    fun M hM i j ↦ by
      have hsq : |M i j| ^ 2 ≤ M_err ^ 2 := by
        rw [sq_abs]; dsimp [M_err]; rw [Real.sq_sqrt (mul_nonneg (by positivity) hVt0)]
        linarith [entry_le_double_sum (fun i' j' ↦ sq_nonneg (M i' j')) i j]
      nlinarith [abs_nonneg (M i j), Real.sqrt_nonneg (2 * γ / w_min * V t₀)]
  have hDiff_entry : ∀ s ≥ t₀, ∀ i j, |Θ_hat_a s i j - Ξ_a s i j| ≤ M_err := fun s hs ↦
    h_entry_le_Merr (fun i' j' ↦ Θ_hat_a s i' j' - Ξ_a s i' j') <| by
      have hw := min_weight_mul_sum_sq_le (n_x := n_x) (fun k ↦ (hlam_bounds k).1)
        (fun i' j' ↦ Θ_hat_a s i' j' - Ξ_a s i' j')
      have hV := hV_bound s hs; dsimp [V] at hV; rw [msacLyapunov_def] at hV
      have hq := Optimization.weightedNormSq_nonneg hLyap.2.1.posSemidef (e_u s)
      have h1 := augBlockWeight_sum_sq_nonneg (n_x := n_x)
        (fun k ↦ hlam_min.le.trans (hlam_bounds k).1) (Ξ_a s - Θ_a)
      simp only [Matrix.sub_apply] at h1
      have hW2 : (1 / γ) * (w_min * g s) ≤ V t₀ := by
        nlinarith [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 1 / γ),
          mul_nonneg (by positivity : 0 ≤ 1 / γ) h1]
      have hmul := mul_le_mul_of_nonneg_left hW2 hγ.le
      rw [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul] at hmul
      rw [div_mul_eq_mul_div, le_div_iff₀' hw_min_pos]; dsimp [g] at hmul
      linarith [mul_nonneg hγ.le hVt0]
  have hΘerr_entry : ∀ s ≥ t₀, ∀ i j, |Θ_hat_a s i j - Θ_a i j| ≤ M_err := fun s hs ↦
    h_entry_le_Merr (fun i' j' ↦ Θ_hat_a s i' j' - Θ_a i' j') <|
      (norm_augParamErr_le_of_lyapunov hLyap.2.1.posSemidef hγ hlam_min
        (fun k ↦ (hlam_bounds k).1) (e_u s) (Ξ_a s) Θ_a (Θ_hat_a s)).trans
        (mul_le_mul_of_nonneg_left (hV_bound s hs) (by positivity))
  let errVec : ℝ → EuclideanSpace ℝ (Fin n_u) := fun s ↦
    (Matrix.diagonal lam * (K_x_hat s - K_x)).toEuclideanLin (x_p s) +
      (Matrix.diagonal lam * (K_r_hat s - K_r)).toEuclideanLin (r s) -
      (Matrix.diagonal (lam_hat s - lam)).toEuclideanLin (du s)
  let C_deu := ‖matCLM A_m‖ * M_eu +
    ‖matCLM B_p‖ * (↑n_u * (↑(n_x + 2 * n_u) * (w_max * M_err * M_φ)))
  have hw_nn : 0 ≤ w_max := le_trans zero_le_one (le_max_right lam_max 1)
  have hdeu_bound : ∀ s ≥ t₀,
      ‖A_m.toEuclideanLin (e_u s) + B_p.toEuclideanLin (errVec s)‖ ≤ C_deu := fun s hs ↦ by
    have hrow : ∀ i, |errVec s i| ≤ ↑(n_x + 2 * n_u) * (w_max * M_err * M_φ) := fun i ↦ by
      rw [← augWeightedErr_row_eq lam (lam_hat s) K_x (K_x_hat s) K_r (K_r_hat s)
        (x_p s) (r s) (du s) i]
      have hterm : ∀ j, |augBlockWeight lam i j *
          (augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) i j -
            augParamTrue K_x K_r lam i j) * augRegressor (x_p s) (r s) (du s) j| ≤
          w_max * M_err * M_φ := fun j ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul ((abs_of_nonneg (hw_nonneg i j)).trans_le
            (augBlockWeight_le_max (n_x := n_x) (fun k ↦ (hlam_bounds k).2) i j))
          (hΘerr_entry s hs i j) (abs_nonneg _) hw_nn) (hPhi_j s hs j)
          (abs_nonneg _) (mul_nonneg hw_nn (Real.sqrt_nonneg _))
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hterm j).trans (by simp))
    have hrow_norm : ‖errVec s‖ ≤ ↑n_u * (↑(n_x + 2 * n_u) * (w_max * M_err * M_φ)) :=
      (norm_euclid_le_sum _).trans ((Finset.sum_le_sum fun i _ ↦ hrow i).trans (by simp))
    exact (norm_add_le _ _).trans (add_le_add ((norm_toEuclideanLin_le A_m _).trans
      (mul_le_mul_of_nonneg_left (heu_bound s hs) (norm_nonneg _)))
      ((norm_toEuclideanLin_le B_p _).trans (mul_le_mul_of_nonneg_left hrow_norm (norm_nonneg _))))
  have hf_uc : UniformContinuousOn f (Ici t₀) :=
    lipschitz_uniformContinuousOn_Ici (by positivity : 0 ≤ 2 * M_eu * C_deu)
      (f' := fun s ↦ 2 * ⟪e_u s, A_m.toEuclideanLin (e_u s) + B_p.toEuclideanLin (errVec s)⟫_ℝ)
      (fun s hs ↦ by
        simpa only [f, real_inner_self_eq_norm_sq] using
          (((he_u s hs).inner ℝ (he_u s hs)).congr_deriv
            (by rw [real_inner_comm (A_m.toEuclideanLin (e_u s) + _), ← two_mul])))
      (fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num)]
        linarith [(abs_real_inner_le_norm (e_u s) _).trans
          (mul_le_mul (heu_bound s hs) (hdeu_bound s hs) (norm_nonneg _) (Real.sqrt_nonneg _))])
  let C_dE := β * (1 + |μ| * M_φ ^ 2) * M_err + γ * (‖matCLM (B_pᵀ * P)‖ * M_eu) * M_φ
  let C_dg := ↑n_u * ↑(n_x + 2 * n_u) * (2 * M_err * C_dE)
  have hg_uc : UniformContinuousOn g (Ici t₀) :=
    lipschitz_uniformContinuousOn_Ici (by positivity : 0 ≤ C_dg)
      (f' := fun s ↦ ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        2 * (Θ_hat_a s i j - Ξ_a s i j) *
          (-β * hotNormFactor μ (phi_a s) * (Θ_hat_a s i j - Ξ_a s i j) -
            (-γ * ((B_pᵀ * P).toEuclideanLin (e_u s) i) * phi_a s j)))
      (fun s hs ↦ HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        hasDerivAt_hotDiff_sq hHOT hs i j)
      (fun s hs ↦ by
        have hN_abs : |hotNormFactor μ (phi_a s)| ≤ 1 + |μ| * M_φ ^ 2 := by
          rw [hotNormFactor_def]; refine (abs_add_le _ _).trans ?_
          rw [abs_one, abs_mul, abs_pow, abs_norm]; gcongr; exact hPhi_bound s hs
        have hBP_i : ∀ i, |(B_pᵀ * P).toEuclideanLin (e_u s) i| ≤ ‖matCLM (B_pᵀ * P)‖ * M_eu :=
          fun i ↦ (PiLp.norm_apply_le _ i).trans ((norm_toEuclideanLin_le (B_pᵀ * P) (e_u s)).trans
            (mul_le_mul_of_nonneg_left (heu_bound s hs) (norm_nonneg _)))
        have hterm : ∀ i j, |2 * (Θ_hat_a s i j - Ξ_a s i j) *
            (-β * hotNormFactor μ (phi_a s) * (Θ_hat_a s i j - Ξ_a s i j) -
              (-γ * ((B_pᵀ * P).toEuclideanLin (e_u s) i) * phi_a s j))| ≤
            2 * M_err * C_dE := fun i j ↦ by
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hDiff_entry s hs i j) (by norm_num))
            ((abs_sub _ _).trans (add_le_add
              (by rw [abs_mul, abs_mul, abs_neg, abs_of_pos hβ]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hN_abs hβ.le)
                    (hDiff_entry s hs i j) (abs_nonneg _) (by positivity))
              (by rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hBP_i i) hγ.le)
                    (hPhi_j s hs j) (abs_nonneg _) (by positivity))))
            (abs_nonneg _) (by positivity)
        rw [Real.norm_eq_abs]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ ↦ hterm i j)).trans_eq (by simp [C_dg, mul_assoc]))
  refine ⟨?_, ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hg_int hg_uc⟩
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hf_int hf_uc)
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (e_u t))

/-- Non-trivial satisfiability witness on `Fin 1 × Fin 2` for `IsMSACHOTSol` with
`Θ̂_a s = augParamEst (K̂_x s) (K̂_r s) (λ̂ s)`, nonzero tracking error `e_u t₀ ≠ 0`, and nonzero
saturation discrepancy `Δu t₀ ≠ 0`. -/
theorem isMSACHOTSol_sat_augParamEst_fin2 :
    ∃ (B_p : Matrix (Fin 1) (Fin 2) ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ) (γ β μ t₀ : ℝ)
      (e_u x_p : ℝ → EuclideanSpace ℝ (Fin 1)) (r du : ℝ → EuclideanSpace ℝ (Fin 2))
      (K_x_hat : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (K_r_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (lam_hat : ℝ → Fin 2 → ℝ) (Ξ_a : ℝ → Matrix (Fin 2) (Fin (1 + 2 * 2)) ℝ),
      0 < γ ∧ 0 < β ∧ 0 ≤ μ ∧ e_u t₀ ≠ 0 ∧ du t₀ ≠ 0 ∧
      IsMSACHOTSol B_p P γ β μ t₀ e_u (fun s ↦ augRegressor (x_p s) (r s) (du s))
        Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)) := by
  let B_p : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let e_u : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ !₂[2 * Real.exp (-2 * s)]
  let du : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[0, 1]
  let lam_hat : ℝ → Fin 2 → ℝ := fun s iu ↦ if iu = 1 then Real.exp (-2 * s) else 0
  let Ξ_a : ℝ → Matrix (Fin 2) (Fin (1 + 2 * 2)) ℝ :=
    fun s i j ↦ if i = 1 ∧ j = augColLam 1 then -Real.exp (-2 * s) else 0
  refine ⟨B_p, P, 1, 1, 0, 0, e_u, fun _ ↦ 0, fun _ ↦ 0, du,
    fun _ ↦ 0, fun _ ↦ 0, lam_hat, Ξ_a, zero_lt_one, zero_lt_one, le_rfl,
    fun h ↦ by simpa [e_u] using congr_fun (congr_arg WithLp.ofLp h) 0,
    fun h ↦ by simpa [du] using congr_fun (congr_arg WithLp.ofLp h) 1, ?_, ?_⟩
  · intro t _ i j hmask
    have hd : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    have hBP : (B_pᵀ * P).toEuclideanLin (e_u t) i = 2 * Real.exp (-2 * t) := by
      simp [B_p, P, e_u, Matrix.toLpLin_apply]
    rcases eq_augCol_cases j with ⟨ix, rfl⟩ | ⟨ir, rfl⟩ | ⟨iu, rfl⟩
    · simp [Ξ_a, augRegressor_def, show augColKx (n_u := 2) ix ≠ augColLam 1 from
        fun h ↦ by have := congr_arg splitAugCol h; simp at this, hasDerivAt_const]
    · simp [Ξ_a, augRegressor_def, show augColKr (n_x := 1) ir ≠ augColLam 1 from
        fun h ↦ by have := congr_arg splitAugCol h; simp at this, hasDerivAt_const]
    · have heq : i = iu := by simpa only [augParamMask_augColLam, decide_eq_true_eq] using hmask
      subst heq; fin_cases i
      · simp [Ξ_a, lam_hat, augRegressor_def, du, augColLam_injective.eq_iff, hasDerivAt_const]
      · change HasDerivAt (fun s ↦ Ξ_a s 1 (augColLam 1)) _ t ∧
          HasDerivAt (fun s ↦ augParamEst 0 0 (lam_hat s) 1 (augColLam 1)) _ t
        rw [show (fun s ↦ Ξ_a s (1 : Fin 2) (augColLam (1 : Fin 2))) = fun s ↦ -Real.exp (-2 * s)
          from funext fun s ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h,
          show (fun s ↦ augParamEst (0 : Matrix (Fin 2) (Fin 1) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ)
              (lam_hat s) (1 : Fin 2) (augColLam (1 : Fin 2))) =
            fun s ↦ Real.exp (-2 * s) from funext fun s ↦ by simp [lam_hat]]
        exact ⟨hd.neg.congr_deriv (by rw [hBP]; simp [augRegressor_def, du]),
          hd.congr_deriv (by simp [lam_hat, Ξ_a, hotNormFactor_def]; ring)⟩
  · intro i j hmask s; rcases eq_augCol_cases j with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨iu, rfl⟩ <;>
      [simp at hmask; simp at hmask; fin_cases i <;> fin_cases iu <;>
        simp [Ξ_a, lam_hat, augColLam_injective.eq_iff] at hmask ⊢]

/-- Unsatisfiability witness on `Fin 1 × Fin 2`: without restricting the `diag(λ)` block to
diagonal entries (`augParamMask i j = true`), the printed full-matrix High-Order Tuner
differential equations on `Θ̂_a s = augParamEst (K̂_x s) (K̂_r s) (λ̂ s)` are unsatisfiable
whenever `γ ≠ 0`, `β ≠ 0`, `0 ≤ μ`, `e_u t₀ ≠ 0`, and `Δu t₀ ≠ 0`. -/
theorem printedFullMatrixHOT_unsat_augParamEst_fin2
    {γ β μ t₀ : ℝ} (hγ : γ ≠ 0) (hβ : β ≠ 0) (hμ : 0 ≤ μ)
    (e_u x_p : ℝ → EuclideanSpace ℝ (Fin 1)) (r du : ℝ → EuclideanSpace ℝ (Fin 2))
    (K_x_hat : ℝ → Matrix (Fin 2) (Fin 1) ℝ) (K_r_hat : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (lam_hat : ℝ → Fin 2 → ℝ) (Ξ_a : ℝ → Matrix (Fin 2) (Fin (1 + 2 * 2)) ℝ)
    (he_u : e_u t₀ ≠ 0) (hdu : du t₀ ≠ 0) :
    let B_p : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let phi_a : ℝ → EuclideanSpace ℝ (Fin (1 + 2 * 2)) :=
      fun s ↦ augRegressor (x_p s) (r s) (du s)
    let Θ_hat_a : ℝ → Matrix (Fin 2) (Fin (1 + 2 * 2)) ℝ :=
      fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)
    ¬ (∀ t ≥ t₀,
      (∀ i j, HasDerivAt (fun s ↦ Ξ_a s i j)
        (-γ * ((B_pᵀ * P).toEuclideanLin (e_u t) i) * phi_a t j) t) ∧
      (∀ i j, HasDerivAt (fun s ↦ Θ_hat_a s i j)
        (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j)) t)) := by
  intro B_p P phi_a Θ_hat_a hSol
  have he_u0 : e_u t₀ 0 ≠ 0 := fun h0 ↦ he_u (by ext k; fin_cases k; exact h0)
  obtain ⟨iu, hiu⟩ : ∃ iu : Fin 2, du t₀ iu ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hdu (by ext k; exact hnone k)
  let i : Fin 2 := ⟨1 - iu.val, by omega⟩; let j : Fin (1 + 2 * 2) := augColLam iu
  have hmask : augParamMask i j = false := by
    simp [j, decide_eq_false (show i ≠ iu by fin_cases iu <;> decide)]
  have hΘ0 : ∀ s : ℝ, Θ_hat_a s i j = 0 :=
    fun s ↦ augParamEst_eq_zero_of_mask_false (K_x_hat s) (K_r_hat s) (lam_hat s) hmask
  have hΞ0 : ∀ t ≥ t₀, Ξ_a t i j = 0 := fun t ht ↦ by
    have heq := HasDerivAt.unique (by simpa [hΘ0] using hasDerivAt_const t (0 : ℝ))
      ((hSol t ht).2 i j)
    have hN : 0 < hotNormFactor μ (phi_a t) := by rw [hotNormFactor_def]; positivity
    have hprod : β * hotNormFactor μ (phi_a t) * Ξ_a t i j = 0 := by rw [hΘ0 t] at heq; linarith
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hβ hN.ne')
  have hd_eq : -γ * ((B_pᵀ * P).toEuclideanLin (e_u t₀) i) * phi_a t₀ j = 0 :=
    UniqueDiffWithinAt.eq_deriv (Ici t₀) (uniqueDiffWithinAt_Ici t₀)
      ((hSol t₀ le_rfl).1 i j).hasDerivWithinAt
      ((hasDerivAt_const t₀ (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall hΞ0) (hΞ0 t₀ le_rfl))
  rw [show (B_pᵀ * P).toEuclideanLin (e_u t₀) i = e_u t₀ 0 by
      simp [B_p, P, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct],
    show phi_a t₀ j = -du t₀ iu by simp [phi_a, j, augRegressor_def]] at hd_eq
  exact absurd (show γ * e_u t₀ 0 * du t₀ iu = 0 by linarith)
    (mul_ne_zero (mul_ne_zero hγ he_u0) hiu)

/-- Case-1 counterexample (`\label{equ:HT_2}`, `main.tex` line 295): the printed gain threshold
`(2 * γ / β) * frobNormSq (P * B_p) ≤ μ` omits `max(λ_max, 1)` and `q_min`. On `Fin 1 × Fin 1`
with `A_m = -1`, `P = 1`, `B_p = 1`, `Q = 2 • 1`, `lam = ![10]`, `γ = 1`, `β = 1`, `μ = 2`,
`e_u = !₂[1]`, `phi_a = !₂[1, 0, 0]`, `Ξ_a = 0`, and `Θ̂_a = !![1 / 3, 0, 0]`, the Hurwitz
Lyapunov equation and `(2 * γ / β) * frobNormSq (P * B_p) = μ = 2` hold, yet the exact
Lyapunov time derivative equals `14 / 3 > 0`. -/
theorem printedHotNormGain_insufficient_fin1 :
    let A_m : Matrix (Fin 1) (Fin 1) ℝ := -1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let B_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := ![10]
    let γ : ℝ := 1
    let β : ℝ := 1
    let μ : ℝ := 2
    let e_u : EuclideanSpace ℝ (Fin 1) := !₂[1]
    let phi_a : EuclideanSpace ℝ (Fin (1 + 2 * 1)) := !₂[1, 0, 0]
    let Ξ_a : Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ := 0
    let Θ_hat_a : Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ := Matrix.of ![![1 / 3, 0, 0]]
    let dV : ℝ :=
      -Optimization.weightedNormSq Q e_u +
        4 * ∑ i : Fin 1, ∑ j : Fin (1 + 2 * 1),
          augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) *
            ((B_pᵀ * P).toEuclideanLin e_u i) * phi_a j -
        (2 * β / γ) * hotNormFactor μ phi_a *
          ∑ i : Fin 1, ∑ j : Fin (1 + 2 * 1),
            augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2
    IsHurwitzLyapunov A_m P Q ∧
      (∀ v, (2 : ℝ) * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v) ∧
      (2 * γ / β) * frobNormSq (P * B_p) = μ ∧ dV = 14 / 3 ∧ 0 < dV := by
  intro A_m P Q B_p lam γ β μ e_u phi_a Ξ_a Θ_hat_a dV
  have hLyap : IsHurwitzLyapunov A_m P Q := ⟨Matrix.isSymm_one, Matrix.PosDef.one,
    Matrix.isSymm_one.smul 2, Matrix.PosDef.one.smul (by norm_num),
    by ext i j; fin_cases i; fin_cases j; simp [A_m, P, Q]; norm_num⟩
  have hQ_lo : ∀ v, (2 : ℝ) * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v := fun v ↦ by
    simp [Q, Optimization.weightedNormSq_smul_matrix, Optimization.weightedNormSq_one]
  have hw0 : augBlockWeight (n_x := 1) lam 0 0 = 10 := by
    rw [show (0 : Fin (1 + 2 * 1)) = augColKx 0 by decide, augBlockWeight_def,
      splitAugCol_augColKx 0]; simp [lam]
  have hbp0 : (B_pᵀ * P).toEuclideanLin e_u 0 = 1 := by simp [B_p, P, e_u]
  have hdV : dV = 14 / 3 := by
    dsimp only [dV]
    rw [Fin.sum_univ_one, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_three]
    simp only [hw0, hbp0, hotNormFactor_def,
      show Optimization.weightedNormSq Q e_u = 2 by
        simp [Q, e_u, Optimization.weightedNormSq_smul_matrix, Optimization.weightedNormSq_one,
          EuclideanSpace.norm_sq_eq],
      show ‖phi_a‖ ^ 2 = 1 by simp [phi_a, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]]
    simp [Θ_hat_a, Ξ_a, phi_a, γ, β, μ]; norm_num
  exact ⟨hLyap, hQ_lo, by simp [P, B_p, γ, β, μ, frobNormSq_def], hdV, by linarith⟩

end Papers.arxiv_2303_06221
