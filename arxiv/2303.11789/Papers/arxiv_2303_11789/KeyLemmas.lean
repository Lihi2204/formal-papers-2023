module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Zhang, Tao Li, Yan Chen, Qianyuan
   Long, "Decentralized Online Learning for Random Inverse Problems Over Graphs",
   arXiv:2303.11789 (v12), https://arxiv.org/abs/2303.11789v12. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2303_11789.AlgorithmDefs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2303_11789.RobbinsSiegmundHelper

/-! # Section 3.1 Stability Remarks and Appendix D Key Lemmas (`arXiv:2303.11789v12`) -/
public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right comp_apply id_apply
  isSelfAdjoint_iff' isSelfAdjoint_iff_isSymmetric le_opNorm norm_id_le opNorm_comp_le
  opNorm_le_bound reApplyInnerSelf_apply)
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2303_11789
private abbrev lp2 := lp (fun _ : ℕ ↦ ℝ) 2

/-! ### 1. `L_p`-exponential stability bridge and Remark 3.1 (`L886–931`) -/

/-- `L_p`-exponential stability of `{A(k), k ≥ 0}` (`ZLCL-arXiv-2026-3-30.tex` L886–887). -/
def IsLpExpStable {Ω X : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (P : Measure Ω) (p : ℝ) (A : ℕ → Ω → X →L[ℝ] X) : Prop :=
  0 < p ∧ ∃ M > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃n m : ℕ⦄, n < m →
    Integrable (fun ω ↦ ‖opProd (fun k ↦ A k ω) m (n + 1)‖ ^ p) P ∧
      (∫ ω, ‖opProd (fun k ↦ A k ω) m (n + 1)‖ ^ p ∂P) ≤ M * lam ^ (m - n)

@[simp, grind =]
theorem isLpExpStable_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : Measure Ω} {p : ℝ} {A : ℕ → Ω → X →L[ℝ] X} :
    IsLpExpStable P p A ↔ 0 < p ∧ ∃ M > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃n m : ℕ⦄, n < m →
      Integrable (fun ω ↦ ‖opProd (fun k ↦ A k ω) m (n + 1)‖ ^ p) P ∧
        (∫ ω, ‖opProd (fun k ↦ A k ω) m (n + 1)‖ ^ p ∂P) ≤ M * lam ^ (m - n) := by rfl

private lemma inL0Sub_aesm {Ω X : Type*} {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup X]
    {P : Measure Ω} {G : MeasurableSpace Ω} {f : Ω → X} (hf : InL0Sub P G f) :
    AEStronglyMeasurable (m := mΩ) f P :=
  let ⟨hm, h⟩ := inL0Sub_iff.mp hf
  ⟨h.mk f, h.stronglyMeasurable_mk.mono hm, ae_eq_of_ae_eq_trim h.ae_eq_mk⟩

/-- `L_p`-exponential stability implies `L_r^s`-stability (`ZLCL-arXiv-2026-3-30.tex` L889–891). -/
theorem isLpqStable_of_isLpExpStable {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Measure Ω} {p a b r s : ℝ}
    {F : ℕ → MeasurableSpace Ω} {A : ℕ → Ω → X →L[ℝ] X} (hExp : IsLpExpStable P p A)
    (ha : 0 < a) (hb : 0 < b) (hab : a⁻¹ + b⁻¹ = 1) (hr : r = p * a⁻¹) (hs : s = p * b * a⁻¹)
    (hF : IsFilterSeq mΩ F) (hmeas : ∀ n m (y : Ω → X), AEStronglyMeasurable y P →
      AEStronglyMeasurable (fun ω ↦ opProd (fun k ↦ A k ω) m (n + 1) (y ω)) P) :
    IsLpqStable P r s F A := by
  subst hr; subst hs; obtain ⟨hp, M, _, lam, ⟨h0, h1⟩, hA⟩ := isLpExpStable_iff.mp hExp
  have hai : 0 < a⁻¹ := inv_pos.mpr ha; have hbi : 0 < b⁻¹ := inv_pos.mpr hb
  have hcj := Real.holderConjugate_iff.mpr
    ⟨(inv_lt_one_iff₀.mp (by linarith)).resolve_left ha.not_ge, hab⟩
  refine isLpqStable_iff.mpr ⟨mul_pos hp hai, mul_pos (mul_pos hp hb) hai, hF, fun x hxa hxb n ↦ ?_⟩
  obtain ⟨_, hxi, C, hC⟩ := isLpBounded_iff.mp hxb
  have hxm := inL0Sub_aesm ((isAdaptiveSeq_iff.mp hxa).2 n)
  have hlim : Tendsto (fun m ↦ (M * lam ^ (m - n)) ^ a⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, Real.zero_rpow hai.ne'] using
      (Real.continuous_rpow_const hai.le).continuousAt.tendsto.comp
        (((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
          (tendsto_sub_atTop_nat n)).const_mul M)
  have hint (m : ℕ) (hnm : n < m) :
      Integrable (fun ω ↦ ‖opProd (fun k ↦ A k ω) m (n + 1) (x n ω)‖ ^ (p * a⁻¹)) P ∧
        (∫ ω, ‖opProd (fun k ↦ A k ω) m (n + 1) (x n ω)‖ ^ (p * a⁻¹) ∂P) ≤
          (M * lam ^ (m - n)) ^ a⁻¹ * (max C 0) ^ b⁻¹ := by
    obtain ⟨hΦi, hΦl⟩ := hA hnm
    let f : Ω → ℝ := fun ω ↦ ‖opProd (fun k ↦ A k ω) m (n + 1)‖ ^ (p * a⁻¹)
    let g : Ω → ℝ := fun ω ↦ ‖x n ω‖ ^ (p * a⁻¹)
    have hfm : MemLp f (ENNReal.ofReal a) P := (integrable_norm_rpow_iff
      (((Real.continuous_rpow_const hai.le).comp_aestronglyMeasurable
        hΦi.aestronglyMeasurable).congr <| ae_of_all _ fun ω ↦ by
          dsimp [f]; rw [← Real.rpow_mul (norm_nonneg _)])
      (by simp [ha]) ENNReal.ofReal_ne_top).mp <| hΦi.congr <| ae_of_all _ fun ω ↦ by
        dsimp [f]; rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg _),
          ENNReal.toReal_ofReal ha.le, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
    have hgm : MemLp g (ENNReal.ofReal b) P := (integrable_norm_rpow_iff
      ((Real.continuous_rpow_const (mul_pos hp hai).le).comp_aestronglyMeasurable hxm.norm)
      (by simp [hb]) ENNReal.ofReal_ne_top).mp <| (hxi n).congr <| ae_of_all _ fun ω ↦ by
        dsimp [g]; rw [abs_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg _),
          ENNReal.toReal_ofReal hb.le, mul_right_comm]
    have : (ENNReal.ofReal a).HolderTriple (ENNReal.ofReal b) 1 := ⟨by
      rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
        ← ENNReal.ofReal_add hai.le hbi.le, hab, ENNReal.ofReal_one, inv_one]⟩
    have hpi := hfm.integrable_mul hgm
    have hpt (ω : Ω) : ‖opProd (fun k ↦ A k ω) m (n + 1) (x n ω)‖ ^ (p * a⁻¹) ≤ f ω * g ω := by
      dsimp [f, g]; rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) ((opProd _ m (n + 1)).le_opNorm (x n ω))
        (by positivity)
    have hyi := hpi.mono'
      ((Real.continuous_rpow_const (mul_pos hp hai).le).comp_aestronglyMeasurable
        (hmeas n m (x n) hxm).norm)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
    have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hcj
      (ae_of_all _ fun _ ↦ by dsimp [f]; positivity)
      (ae_of_all _ fun _ ↦ by dsimp [g]; positivity) hfm hgm
    simp only [one_div] at hhol
    refine ⟨hyi, (integral_mono hyi hpi hpt).trans (hhol.trans (mul_le_mul ?_ ?_
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ by dsimp [g]; positivity) _) (by positivity)))⟩
    · refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by dsimp [f]; positivity) ?_ hai.le
      exact le_of_eq_of_le (integral_congr_ae <| ae_of_all _ fun ω ↦ by
        dsimp [f]; rw [← Real.rpow_mul (norm_nonneg _), mul_assoc, inv_mul_cancel₀ ha.ne', mul_one])
        hΦl
    · refine Real.rpow_le_rpow (integral_nonneg fun _ ↦ by dsimp [g]; positivity) ?_ hbi.le
      exact le_of_eq_of_le (integral_congr_ae <| ae_of_all _ fun ω ↦ by
        dsimp [g]; rw [← Real.rpow_mul (norm_nonneg _), mul_right_comm])
        ((hC n).trans (le_max_left _ _))
  refine ⟨fun m hnm ↦ (hint m hnm).1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [zero_mul] using hlim.mul_const ((max C 0) ^ b⁻¹))
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    ((eventually_gt_atTop n).mono fun m hnm ↦ (hint m hnm).2)⟩

/-- Mean-square exponential stability of `{A(k), k ≥ 0}` (, L920–922). -/
def IsMeanSquareExpStable {Ω X : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (P : Measure Ω) (A : ℕ → Ω → X →L[ℝ] X) : Prop :=
  ∃ M > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃n m : ℕ⦄, n < m → ∀ x : X,
    Integrable (fun ω ↦ ‖opProd (fun k ↦ A k ω) m (n + 1) x‖ ^ 2) P ∧
      (∫ ω, ‖opProd (fun k ↦ A k ω) m (n + 1) x‖ ^ 2 ∂P) ≤ M * lam ^ (m - n) * ‖x‖ ^ 2

@[simp, grind =]
theorem isMeanSquareExpStable_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {P : Measure Ω} {A : ℕ → Ω → X →L[ℝ] X} :
    IsMeanSquareExpStable P A ↔ ∃ M > 0, ∃ lam ∈ Set.Ioo (0 : ℝ) 1, ∀ ⦃n m : ℕ⦄, n < m → ∀ x : X,
      Integrable (fun ω ↦ ‖opProd (fun k ↦ A k ω) m (n + 1) x‖ ^ 2) P ∧
        (∫ ω, ‖opProd (fun k ↦ A k ω) m (n + 1) x‖ ^ 2 ∂P) ≤ M * lam ^ (m - n) * ‖x‖ ^ 2 := by rfl

private lemma lp2_norm_le {y x : lp2} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n : ℕ, |y n| ≤ C * |x n|) :
    ‖y‖ ≤ C * ‖x‖ := by
  have hsq (z : lp2) : ‖z‖ ^ 2 = ∑' n : ℕ, (z n) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]; exact tsum_congr fun n ↦ by simp [sq]
  have hsum (z : lp2) : Summable (fun n ↦ (z n) ^ 2) :=
    (lp.summable_inner (𝕜 := ℝ) z z).congr fun n ↦ by simp [sq]
  have hle : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hsq y, mul_pow, hsq x, ← tsum_mul_left]
    refine (hsum y).tsum_le_tsum (fun n ↦ ?_) ((hsum x).mul_left (C ^ 2))
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h n) 2
  nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg x)]

/-- Concrete self-adjoint compact strictly positive contraction on `ℓ²(ℕ)` (`L923`). -/
noncomputable def compactDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ ((n : ℝ) + 2)⁻¹ * x n, by
        change Memℓp (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ * x n) 2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ Real.rpow_le_rpow
          (norm_nonneg _) (by
            rw [norm_mul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_left (norm_nonneg _)
              (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])))
          (by positivity))
          ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x))⟩
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        change ((n : ℝ) + 2)⁻¹ * (x n + y n) = ((n : ℝ) + 2)⁻¹ * x n + ((n : ℝ) + 2)⁻¹ * y n
        ring
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        change ((n : ℝ) + 2)⁻¹ * (c * x n) = c * (((n : ℝ) + 2)⁻¹ * x n); ring }
    1 fun x ↦ lp2_norm_le zero_le_one fun n ↦ by
      change |((n : ℝ) + 2)⁻¹ * x n| ≤ 1 * |x n|; rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])) (abs_nonneg _)

@[simp, grind =]
theorem compactDiagOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    compactDiagOp x n = ((n : ℝ) + 2)⁻¹ * x n := by rfl

/-- `compactDiagOp` is self-adjoint on `ℓ²(ℕ)`. -/
theorem isSelfAdjoint_compactDiagOp : IsSelfAdjoint compactDiagOp := by
  rw [isSelfAdjoint_iff']; refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun n ↦ by simp [compactDiagOp_apply]; ring

/-- `compactDiagOp` is strictly positive (`compactDiagOp > 0`) on `ℓ²(ℕ)`. -/
theorem isStrictlyPositive_compactDiagOp : IsStrictlyPositive compactDiagOp := by
  refine isStrictlyPositive_iff.mpr ⟨isSelfAdjoint_compactDiagOp, fun x hx ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, x n₀ ≠ 0 := by by_contra! h; exact hx (lp.ext (funext h))
  have ht (n : ℕ) : ⟪compactDiagOp x n, x n⟫_ℝ = ((n : ℝ) + 2)⁻¹ * (x n) ^ 2 := by
    simp [compactDiagOp_apply]; ring
  have hpos : 0 < ⟪compactDiagOp x n₀, x n₀⟫_ℝ := by
    rw [ht]; exact mul_pos (by positivity) (sq_pos_of_ne_zero hn₀)
  rw [lp.inner_eq_tsum]; exact lt_of_lt_of_le hpos
    ((lp.summable_inner (𝕜 := ℝ) (compactDiagOp x) x).le_tsum n₀ fun n _ ↦ by
      rw [ht]; positivity)

/-- `compactDiagOp` is a contraction (`‖compactDiagOp‖ ≤ 1`). -/
theorem norm_compactDiagOp_le_one : ‖compactDiagOp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `compactDiagOp` is a compact operator on `ℓ²(ℕ)`. -/
theorem isCompactOperator_compactDiagOp : IsCompactOperator compactDiagOp := by
  let coord : ℕ → lp2 →L[ℝ] ℝ := fun j ↦ LinearMap.mkContinuous
    { toFun := fun x ↦ x j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun x ↦ by
      rw [one_mul]; exact lp.norm_apply_le_norm (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) x j
  let r1 : ℕ → lp2 →L[ℝ] lp2 := fun j ↦
    ((j : ℝ) + 2)⁻¹ • ((lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 j).comp (coord j))
  have hterm (j : ℕ) (x : lp2) (n : ℕ) : r1 j x n = if n = j then ((j : ℝ) + 2)⁻¹ * x j else 0 := by
    dsimp only [r1]; rw [smul_apply, comp_apply, show coord j x = x j from rfl, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lp.singleContinuousLinearMap_apply, lp.single_apply]
    by_cases hnj : n = j <;> simp [hnj]
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun N ↦ ∑ j ∈ Finset.range N, r1 j) ?_
    (Eventually.of_forall fun N ↦ Submodule.sum_mem (compactOperator (RingHom.id ℝ) _ _) fun j _ ↦
      Submodule.smul_mem _ _ ((isCompactOperator_of_locallyCompactSpace_dom (coord j)).clm_comp
        (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 j)))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))) ε hε
  refine ⟨N₀, fun N hN ↦ ?_⟩; have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  rw [dist_eq_norm]; refine lt_of_le_of_lt (opNorm_le_bound _ (inv_nonneg.mpr hN2.le) fun x ↦
    lp2_norm_le (inv_nonneg.mpr hN2.le) fun n ↦ ?_)
    (by simpa [dist_zero_right, abs_of_pos hN2] using hN₀ N hN)
  have hsn : (∑ j ∈ Finset.range N, r1 j) x n = ∑ j ∈ Finset.range N, r1 j x n := by
    change coord n ((∑ j ∈ Finset.range N, r1 j) x) = _; rw [sum_apply, map_sum]; rfl
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hsn, compactDiagOp_apply]
  simp_rw [hterm, Finset.sum_ite_eq (Finset.range N) n (fun j ↦ ((j : ℝ) + 2)⁻¹ * x j)]
  split_ifs with hnN
  · rw [sub_self, abs_zero]; positivity
  · have hle : (N : ℝ) + 2 ≤ (n : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right (le_of_not_gt (mt Finset.mem_range.mpr hnN)) 2
    rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hN2 hle) (abs_nonneg _)

private lemma norm_opProd_compactDiagOp_facts {n m : ℕ} (hnm : n < m) :
    (∀ (x : lp2) (j : ℕ),
      (opProd (fun _ ↦ ContinuousLinearMap.id ℝ _ - compactDiagOp) m (n + 1) x) j =
        (1 - ((j : ℝ) + 2)⁻¹) ^ (m - n) * x j) ∧
    (∀ j : ℕ, 0 ≤ 1 - ((j : ℝ) + 2)⁻¹ ∧ 1 - ((j : ℝ) + 2)⁻¹ ≤ 1) ∧
    (∀ j : ℕ, ‖opProd (fun _ ↦ ContinuousLinearMap.id ℝ _ - compactDiagOp) m (n + 1)
      (lp.single 2 j (1 : ℝ))‖ = (1 - ((j : ℝ) + 2)⁻¹) ^ (m - n)) ∧
    Tendsto (fun j : ℕ ↦ (1 - ((j : ℝ) + 2)⁻¹) ^ (m - n)) atTop (𝓝 1) := by
  have happ (x : lp2) (j : ℕ) :
      (opProd (fun _ ↦ ContinuousLinearMap.id ℝ _ - compactDiagOp) m (n + 1) x) j =
        (1 - ((j : ℝ) + 2)⁻¹) ^ (m - n) * x j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    rw [opProd_def, opProdIco_def, Nat.succ_sub_succ, show n + d + 1 - n = d + 1 by omega]
    clear hnm; induction d with
    | zero => simp [compactDiagOp_apply]; ring
    | succ k ih => rw [opProdRange_succ, comp_apply, sub_apply, id_apply, lp.coeFn_sub,
        Pi.sub_apply, compactDiagOp_apply, ih, pow_succ]; ring
  have hbds (j : ℕ) : 0 ≤ 1 - ((j : ℝ) + 2)⁻¹ ∧ 1 - ((j : ℝ) + 2)⁻¹ ≤ 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [j.cast_nonneg (α := ℝ)])),
     sub_le_self _ (by positivity)⟩
  refine ⟨happ, hbds, fun j ↦ ?_, ?_⟩
  · have hsing : opProd (fun _ ↦ ContinuousLinearMap.id ℝ _ - compactDiagOp) m (n + 1)
        (lp.single 2 j (1 : ℝ)) = (1 - ((j : ℝ) + 2)⁻¹) ^ (m - n) • lp.single 2 j (1 : ℝ) :=
      lp.ext <| funext fun i ↦ by
        rw [happ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
        by_cases hij : i = j <;> simp [hij]
    rw [hsing, norm_smul, Real.norm_of_nonneg (pow_nonneg (hbds j).1 _),
      show ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 j 1‖ = 1 by simp [lp.norm_single], mul_one]
  · simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
        tendsto_const_nhds))).pow (m - n)

/-- Every finite product `∏_{k=n+1}^m (I - compactDiagOp)` (`m > n`) has operator norm `1`. -/
theorem norm_opProd_id_sub_compactDiagOp {n m : ℕ} (hnm : n < m) :
    ‖opProd (fun _ ↦ ContinuousLinearMap.id ℝ _ - compactDiagOp) m (n + 1)‖ = 1 := by
  obtain ⟨happ, hbds, hsing, htend⟩ := norm_opProd_compactDiagOp_facts hnm
  refine le_antisymm (opNorm_le_bound _ zero_le_one fun x ↦ lp2_norm_le zero_le_one fun j ↦ ?_)
    (le_of_tendsto' htend fun j ↦ ?_)
  · rw [happ, abs_mul, abs_of_nonneg (pow_nonneg (hbds j).1 _)]
    exact mul_le_mul_of_nonneg_right (pow_le_one₀ (hbds j).1 (hbds j).2) (abs_nonneg _)
  · have hle := (opProd (fun _ ↦ ContinuousLinearMap.id ℝ _ - compactDiagOp) m (n + 1)).le_opNorm
      (lp.single 2 j (1 : ℝ))
    rwa [hsing j, show ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 j 1‖ = 1 by simp [lp.norm_single],
      mul_one] at hle

/-- Remark 3.1 (, L923–930): `A(k) ≡ I - compactDiagOp` is not
mean-square exponentially stable. -/
theorem not_isMeanSquareExpStable_id_sub_compactDiagOp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬IsMeanSquareExpStable P (fun _ _ ↦ ContinuousLinearMap.id ℝ _ - compactDiagOp) := by
  intro hExp; obtain ⟨M, _, lam, ⟨hlam0, hlam1⟩, hbound⟩ := isMeanSquareExpStable_iff.mp hExp
  have h1_le (m : ℕ) (hm : 0 < m) : 1 ≤ M * lam ^ m := by
    obtain ⟨_, _, hsing, htend⟩ := norm_opProd_compactDiagOp_facts hm
    refine le_of_tendsto' (by simpa using htend.pow 2) fun j ↦ ?_
    have hint := (hbound hm (lp.single 2 j (1 : ℝ))).2
    rwa [hsing j, Nat.sub_zero, integral_const, probReal_univ, one_smul,
      show ‖lp.single (E := fun _ : ℕ ↦ ℝ) 2 j 1‖ = 1 by simp [lp.norm_single],
      one_pow, mul_one] at hint
  have htend_m : Tendsto (fun m : ℕ ↦ M * lam ^ (m + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hlam0.le hlam1).comp
      (tendsto_add_atTop_nat 1)).const_mul M
  linarith [ge_of_tendsto' htend_m fun m ↦ h1_le (m + 1) (Nat.succ_pos m)]

/-! ### 2. Lemma D.1: Robbins–Siegmund almost-supermartingale lemma (`L3358–3364`) -/

private lemma inL0Sub_sm_nn {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {G : MeasurableSpace Ω} {g : Ω → ℝ} (hg : InL0Sub P G g) (h0 : 0 ≤ᵐ[P] g) :
    ∃ g' : Ω → ℝ, StronglyMeasurable[G] g' ∧ (∀ ω, 0 ≤ g' ω) ∧ g =ᵐ[P] g' := by
  obtain ⟨_, h⟩ := inL0Sub_iff.mp hg
  refine ⟨fun ω ↦ max 0 (h.mk g ω),
    @StronglyMeasurable.sup _ _ _ _ G _ _ _ stronglyMeasurable_const h.stronglyMeasurable_mk,
    fun _ ↦ le_max_left _ _, ?_⟩
  filter_upwards [ae_eq_of_ae_eq_trim h.ae_eq_mk, h0] with ω hmk hω
  rw [← hmk]; exact (max_eq_right hω).symm

/-- Lemma D.1 (, `ZLCL-arXiv-2026-3-30.tex` L3358–3364). -/
theorem robbins_siegmund_lemmaA3 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {x α β γ : ℕ → Ω → ℝ}
    (hx_adap : IsAdaptiveSeq P ℱ x) (hα_adap : IsAdaptiveSeq P ℱ α)
    (hβ_adap : IsAdaptiveSeq P ℱ β) (hγ_adap : IsAdaptiveSeq P ℱ γ)
    (hx_int : ∀ k, Integrable (x k) P) (hx_nn : ∀ k, 0 ≤ᵐ[P] x k) (hα_nn : ∀ k, 0 ≤ᵐ[P] α k)
    (hβ_nn : ∀ k, 0 ≤ᵐ[P] β k) (hγ_nn : ∀ k, 0 ≤ᵐ[P] γ k)
    (hcond : ∀ k, P[x (k + 1) | ℱ k] ≤ᵐ[P] fun ω ↦ (1 + α k ω) * x k ω - β k ω + γ k ω)
    (hsum : ∀ᵐ ω ∂P, Summable (fun k ↦ α k ω + γ k ω)) :
    (∃ x_lim : Ω → ℝ, AEStronglyMeasurable x_lim P ∧ 0 ≤ᵐ[P] x_lim ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (𝓝 (x_lim ω))) ∧
      (∀ᵐ ω ∂P, Summable (fun k ↦ β k ω)) := by
  classical
  have mkAdp := fun {u : ℕ → Ω → ℝ} (ha : IsAdaptiveSeq P ℱ u) (hn : ∀ k, 0 ≤ᵐ[P] u k) ↦
    show ∃ u' : ℕ → Ω → ℝ, StronglyAdapted ℱ u' ∧ (∀ k ω, 0 ≤ u' k ω) ∧ ∀ k, u k =ᵐ[P] u' k from
      have h := fun k ↦ inL0Sub_sm_nn ((isAdaptiveSeq_iff.mp ha).2 k) (hn k)
      ⟨fun k ↦ (h k).choose, fun k ↦ (h k).choose_spec.1, fun k ↦ (h k).choose_spec.2.1,
        fun k ↦ (h k).choose_spec.2.2⟩
  obtain ⟨x', hx'_adp, hx'_0, hx'_eq⟩ := mkAdp hx_adap hx_nn
  obtain ⟨α', hα'_adp, hα'_0, hα'_eq⟩ := mkAdp hα_adap hα_nn
  obtain ⟨β', hβ'_adp, hβ'_0, hβ'_eq⟩ := mkAdp hβ_adap hβ_nn
  obtain ⟨γ', hγ'_adp, hγ'_0, hγ'_eq⟩ := mkAdp hγ_adap hγ_nn
  have hαγ : (∀ᵐ ω ∂P, Summable (fun k ↦ α' k ω)) ∧ ∀ᵐ ω ∂P, Summable (fun k ↦ γ' k ω) := by
    constructor <;> filter_upwards [hsum, ae_all_iff.mpr hα'_eq,
      ae_all_iff.mpr hγ'_eq] with ω hs hα hγ
    · exact Summable.of_nonneg_of_le (fun k ↦ hα'_0 k ω)
        (fun k ↦ le_add_of_nonneg_right (hγ'_0 k ω)) (by simpa only [← hα, ← hγ] using hs)
    · exact Summable.of_nonneg_of_le (fun k ↦ hγ'_0 k ω)
        (fun k ↦ le_add_of_nonneg_left (hα'_0 k ω)) (by simpa only [← hα, ← hγ] using hs)
  obtain ⟨hβ'_sum, hx'_conv⟩ := robbinsSiegmund_ae_summable_and_exists_tendsto
    hx'_adp hα'_adp hβ'_adp hγ'_adp (fun k ↦ (hx_int k).congr (hx'_eq k))
    (fun k ↦ ae_of_all _ (hx'_0 k)) (fun k ↦ ae_of_all _ (hα'_0 k))
    (fun k ↦ ae_of_all _ (hβ'_0 k)) (fun k ↦ ae_of_all _ (hγ'_0 k))
    (fun k ↦ by
      filter_upwards [condExp_congr_ae (hx'_eq (k + 1)), hcond k, hx'_eq k, hα'_eq k, hβ'_eq k,
        hγ'_eq k] with ω hc hle hxk hαk hβk hγk
      rwa [← hc, ← hxk, ← hαk, ← hβk, ← hγk])
    hαγ.1 hαγ.2
  have hx_conv : ∀ᵐ ω ∂P, ∃ v ≥ 0, Tendsto (fun k ↦ x k ω) atTop (𝓝 v) := by
    filter_upwards [hx'_conv, ae_all_iff.mpr hx'_eq] with ω ⟨v, hv, ht⟩ hxω
    exact ⟨v, hv, by simpa only [hxω] using ht⟩
  let x_lim : Ω → ℝ := fun ω ↦
    if h : ∃ v ≥ 0, Tendsto (fun k ↦ x k ω) atTop (𝓝 v) then h.choose else 0
  have hx_lim_t : ∀ᵐ ω ∂P, Tendsto (fun k ↦ x k ω) atTop (𝓝 (x_lim ω)) := by
    filter_upwards [hx_conv] with ω h
    rw [show x_lim ω = h.choose by dsimp only [x_lim]; split_ifs; rfl]; exact h.choose_spec.2
  refine ⟨⟨x_lim, aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hx_int k).aestronglyMeasurable)
    hx_lim_t, ae_of_all _ fun ω ↦ by
      dsimp only [x_lim]; split_ifs with h <;> [exact h.choose_spec.1; exact le_rfl],
    hx_lim_t⟩, ?_⟩
  filter_upwards [hβ'_sum, ae_all_iff.mpr hβ'_eq] with ω hs hβω using by simpa only [hβω] using hs

/-! ### 3. Lemma D.2: Dominated `ℓ¹` series decay (`L3367–3384`) -/

/-- Lemma D.2 (, `ZLCL-arXiv-2026-3-30.tex` L3367–3384). -/
theorem lemma6_tsum_tendsto_zero {Λ : Set ℕ} {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {c : ℝ}
    (ha_nn : ∀ i ∈ Λ, 0 ≤ a i) (ha_sum : Summable (fun i : Λ ↦ a i))
    (hb_lim : ∀ i ∈ Λ, Tendsto (fun k ↦ b k i) atTop (𝓝 0))
    (hc : 0 < c) (hb_bdd : ∀ k, ∀ i ∈ Λ, |b k i| ≤ c) :
    Tendsto (fun k ↦ ∑' i : Λ, a i * b k i) atTop (𝓝 0) := by
  have hunit : Tendsto (fun k ↦ ∑' i : Λ, a i * (b k i / c)) atTop (𝓝 0) := by
    rw [← tsum_zero (β := Λ)]
    exact tendsto_tsum_of_dominated_convergence ha_sum
      (fun i ↦ by simpa using ((hb_lim i.1 i.2).div_const c).const_mul (a i.1))
      (Eventually.of_forall fun k i ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nn i.1 i.2), abs_div, abs_of_pos hc]
        exact mul_le_of_le_one_right (ha_nn i.1 i.2) ((div_le_one hc).mpr (hb_bdd k i.1 i.2)))
  refine (by simpa using hunit.const_mul c : Tendsto _ atTop (𝓝 (0 : ℝ))).congr fun k ↦ ?_
  rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by field_simp [hc.ne']

/-- Finite-window `Finset.Ico m (k + 1)` corollary of `lemma6_tsum_tendsto_zero`. -/
theorem tendsto_sum_Ico_mul_of_bdd_tendsto_zero {γ : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {c : ℝ} (m : ℕ)
    (hγ_nn : ∀ i, 0 ≤ γ i) (hγ_sum : Summable γ)
    (hb_lim : ∀ i, Tendsto (fun k ↦ b k i) atTop (𝓝 0)) (hb_bdd : ∀ k i, |b k i| ≤ c) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.Ico m (k + 1), γ i * b k i) atTop (𝓝 0) := by
  have hc0 : 0 ≤ c := (abs_nonneg (b 0 0)).trans (hb_bdd 0 0)
  let b' : ℕ → ℕ → ℝ := fun k i ↦ if i ∈ Finset.Ico m (k + 1) then b k i else 0
  have hb'_lim : ∀ i ∈ (Set.univ : Set ℕ), Tendsto (fun k ↦ b' k i) atTop (𝓝 0) := fun i _ ↦ by
    by_cases hmi : m ≤ i
    · refine (hb_lim i).congr' ?_; filter_upwards [eventually_ge_atTop i] with k hik
      have hmem : i ∈ Finset.Ico m (k + 1) := Finset.mem_Ico.mpr ⟨hmi, Nat.lt_succ_of_le hik⟩
      simp only [b', hmem, ↓reduceIte]
    · refine tendsto_const_nhds.congr' <| Eventually.of_forall fun k ↦ ?_
      have hnot : i ∉ Finset.Ico m (k + 1) := fun h ↦ hmi (Finset.mem_Ico.mp h).1
      simp only [b', hnot, ↓reduceIte]
  refine (lemma6_tsum_tendsto_zero (Λ := Set.univ) (a := γ) (b := b') (c := c + 1)
    (fun i _ ↦ hγ_nn i) ((Equiv.Set.univ ℕ).summable_iff.mpr hγ_sum) hb'_lim (by positivity)
    (fun k i _ ↦ by
      dsimp only [b']; split_ifs <;> [linarith [hb_bdd k i]; (rw [abs_zero]; positivity)])).congr
    fun k ↦ ?_
  rw [tsum_univ fun i ↦ γ i * b' k i, tsum_eq_sum (s := Finset.Ico m (k + 1)) fun i hi ↦ by
    simp only [b', hi, ↓reduceIte, mul_zero]]
  exact Finset.sum_congr rfl fun i hi ↦ by simp only [b', hi, ↓reduceIte]

/-! ### 4. Lemma D.3 and Lemma D.4: Strictly positive operator products (`L3387–3487`) -/

private lemma id_sub_smul_dissip {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {H : X →L[ℝ] X} (hH : IsStrictlyPositive H) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c * ‖H‖ ≤ 1) (u : X) : ‖(ContinuousLinearMap.id ℝ X - c • H) u‖ ≤ ‖u‖ ∧
      c * ‖H u‖ ^ 2 ≤ ⟪H u, u⟫_ℝ -
        ⟪H ((ContinuousLinearMap.id ℝ X - c • H) u), (ContinuousLinearMap.id ℝ X - c • H) u⟫_ℝ := by
  have hsa : H.adjoint = H := isSelfAdjoint_iff'.mp (isStrictlyPositive_iff.mp hH).1
  have hpos (w : X) : 0 ≤ ⟪H w, w⟫_ℝ := by simpa [reApplyInnerSelf_apply] using hH.isPositive.2 w
  have hsymm : ⟪H (H u), u⟫_ℝ = ‖H u‖ ^ 2 := by
    rw [← adjoint_inner_right, hsa, real_inner_self_eq_norm_sq]
  have hHHu : ⟪H (H u), H u⟫_ℝ ≤ ‖H‖ * ‖H u‖ ^ 2 := (real_inner_le_norm _ _).trans
    (by simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right (H.le_opNorm (H u)) (norm_nonneg _))
  have hquad (s : ℝ) : ⟪H (u - s • H u), u - s • H u⟫_ℝ =
      ⟪H u, u⟫_ℝ - 2 * s * ‖H u‖ ^ 2 + s ^ 2 * ⟪H (H u), H u⟫_ℝ := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hsymm]; ring
  have hcs : ‖H u‖ ^ 2 ≤ ‖H‖ * ⟪H u, u⟫_ℝ := by
    by_cases hHu : ‖H u‖ = 0
    · rw [hHu, zero_pow two_ne_zero]; exact mul_nonneg (norm_nonneg H) (hpos u)
    · have hHp : 0 < ‖H‖ := lt_of_le_of_ne (norm_nonneg H)
        fun h0 ↦ hHu (by simp [norm_eq_zero.mp h0.symm])
      have hi : 0 ≤ ⟪H u, u⟫_ℝ - 2 * ‖H‖⁻¹ * ‖H u‖ ^ 2 + ‖H‖⁻¹ ^ 2 * (‖H‖ * ‖H u‖ ^ 2) :=
        (hquad ‖H‖⁻¹ ▸ hpos (u - ‖H‖⁻¹ • H u)).trans
          (by linarith [mul_le_mul_of_nonneg_left hHHu (sq_nonneg ‖H‖⁻¹)])
      have hsimp : -2 * ‖H‖⁻¹ * ‖H u‖ ^ 2 + ‖H‖⁻¹ ^ 2 * (‖H‖ * ‖H u‖ ^ 2) =
          -(‖H u‖ ^ 2 / ‖H‖) := by field_simp [hHp.ne']; ring
      exact (div_le_iff₀' hHp).mp (by linarith)
  refine ⟨?_, ?_⟩
  · have hnorm : ‖(ContinuousLinearMap.id ℝ X - c • H) u‖ ^ 2 =
        ‖u‖ ^ 2 - 2 * c * ⟪H u, u⟫_ℝ + c ^ 2 * ‖H u‖ ^ 2 := by
      change ‖u - c • H u‖ ^ 2 = _; rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hc0, mul_pow, real_inner_comm u (H u)]; ring
    have hcH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 hc0) (hpos u)
    have h1 : c ^ 2 * ‖H u‖ ^ 2 ≤ c * ⟪H u, u⟫_ℝ :=
      (mul_le_mul_of_nonneg_left hcs (sq_nonneg c)).trans (by linarith)
    nlinarith [norm_nonneg ((ContinuousLinearMap.id ℝ X - c • H) u), norm_nonneg u, hpos u]
  · change c * ‖H u‖ ^ 2 ≤ ⟪H u, u⟫_ℝ - ⟪H (u - c • H u), u - c • H u⟫_ℝ; rw [hquad c]
    have hcHH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1 hc0) (sq_nonneg ‖H u‖)
    linarith [mul_le_mul_of_nonneg_left hHHu (sq_nonneg c)]

private lemma lemmaA7_core {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {H : X →L[ℝ] X} (hH : IsStrictlyPositive H) {μ : ℕ → ℝ}
    (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_ev : ∃ K : ℕ, ∀ j ≥ K, μ j * ‖H‖ ≤ 1) (hμ_div : ¬Summable μ) :
    (∃ M > (0 : ℝ), ∃ d > (0 : ℝ), ∀ (t s : ℕ) (x : X),
      ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) s t x‖ ≤ M ^ d * ‖x‖) ∧
      ∀ (m : ℕ) (x : X),
        Tendsto (fun k ↦ opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) k m x)
          atTop (𝓝 0) := by
  set B : ℕ → X →L[ℝ] X := fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H
  obtain ⟨K, hK⟩ := hμ_ev; let c : ℕ → ℝ := fun j ↦ if j < K then μ j * ‖H‖ else 0
  have hc_nn (j : ℕ) : 0 ≤ c j := by
    dsimp [c]; split_ifs <;> [exact mul_nonneg (hμ_nn j) (norm_nonneg H); exact le_rfl]
  have hc_sum : Summable c := summable_of_ne_finset_zero (s := Finset.range K) fun j hj ↦ by
    dsimp [c]; split_ifs with h <;> [exact (hj (Finset.mem_range.mpr h)).elim; rfl]
  have hB_le (j : ℕ) : ‖B j‖ ≤ Real.exp (c j) := by
    dsimp [c]; split_ifs with hj
    · exact ((norm_sub_le _ _).trans (add_le_add norm_id_le (by
        rw [norm_smul, Real.norm_of_nonneg (hμ_nn j)]))).trans
        (by linarith [Real.add_one_le_exp (μ j * ‖H‖)])
    · rw [Real.exp_zero]; refine opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [one_mul]; exact (id_sub_smul_dissip hH (hμ_nn j) (hK j (le_of_not_gt hj)) u).1
  set C_prod : ℝ := Real.exp (∑' j, c j)
  have hprod_norm (t s : ℕ) : ‖opProd B s t‖ ≤ C_prod := by
    rw [opProd_def, opProdIco_def]
    have hrange (len : ℕ) :
        ‖opProdRange B t len‖ ≤ ∏ i ∈ Finset.range len, Real.exp (c (t + i)) := by
      induction len with
      | zero => simpa using norm_id_le
      | succ l ih => rw [opProdRange_succ, Finset.prod_range_succ, mul_comm (∏ i ∈ _, _)]; exact
          (opNorm_comp_le _ _).trans (mul_le_mul (hB_le _) ih (norm_nonneg _) (Real.exp_nonneg _))
    refine (hrange (s + 1 - t)).trans ?_; rw [← Real.exp_sum, (Finset.sum_image fun _ _ _ _ h ↦
      add_left_cancel h : (∑ j ∈ (Finset.range (s + 1 - t)).image (t + ·), c j) = _).symm]
    exact Real.exp_le_exp.mpr (hc_sum.sum_le_tsum _ fun j _ ↦ hc_nn j)
  refine ⟨⟨C_prod, Real.exp_pos _, 1, zero_lt_one, fun t s x ↦ by
    rw [Real.rpow_one]; exact ((opProd B s t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hprod_norm t s) (norm_nonneg x))⟩, fun m x ↦ ?_⟩
  have hcomm (l : ℕ) (z : X) : opProdRange B m l (H z) = H (opProdRange B m l z) := by
    induction l with | zero => simp | succ l ih => simp [opProdRange_succ, B, ih, map_sub, map_smul]
  have hrange_conv (z : X) : Tendsto (fun k ↦ opProd B k m (H z)) atTop (𝓝 0) := by
    let u : ℕ → X := fun j ↦ opProdIco B m j z
    let α : ℕ → ℝ := fun j ↦ ⟪H (u j), u j⟫_ℝ; let β : ℕ → ℝ := fun j ↦ ‖H (u j)‖ ^ 2
    have hα_nn (j : ℕ) : 0 ≤ α j := by simpa [α, reApplyInnerSelf_apply] using hH.isPositive.2 (u j)
    set K' := max K m
    have hstep (j : ℕ) (hj : K' ≤ j) : β (j + 1) ≤ β j ∧ μ j * β j ≤ α j - α (j + 1) := by
      have hu_succ : u (j + 1) = B j (u j) := by
        simp [u, opProdIco_succ_right B ((le_max_right K m).trans hj)]
      obtain ⟨_, hdiss⟩ := id_sub_smul_dissip hH (hμ_nn j) (hK j ((le_max_left K m).trans hj)) (u j)
      have hcH := (id_sub_smul_dissip hH (hμ_nn j) (hK j ((le_max_left K m).trans hj)) (H (u j))).1
      refine ⟨?_, by dsimp only [α, β]; rwa [hu_succ]⟩; dsimp only [β]
      rw [hu_succ, show H (B j (u j)) = B j (H (u j)) by simp [B, map_sub, map_smul]]
      exact pow_le_pow_left₀ (norm_nonneg _) hcH 2
    have hβ_anti : ∀ ⦃j r : ℕ⦄, K' ≤ j → j ≤ r → β r ≤ β j := fun j r hjK hjr ↦ by
      induction hjr with
      | refl => exact le_rfl
      | @step l hjl ih => exact (hstep l (hjK.trans hjl)).1.trans ih
    have hsum_bound (k : ℕ) (hk : K' ≤ k) :
        (∑ j ∈ Finset.Ico K' (k + 1), μ j) * β (k + 1) ≤ α K' := by
      have htele := Finset.sum_Ico_sub (fun j ↦ -α j) (hk.trans (Nat.le_succ k))
      simp_rw [neg_sub_neg] at htele; rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (htele.trans_le (sub_le_self _ (hα_nn _)))
      obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
      exact (mul_le_mul_of_nonneg_left (hβ_anti hj1 hj2.le) (hμ_nn j)).trans (hstep j hj1).2
    have hsum_atTop : Tendsto (fun k ↦ ∑ j ∈ Finset.Ico K' (k + 1), μ j) atTop atTop := by
      refine ((((not_summable_iff_tendsto_nat_atTop_of_nonneg hμ_nn).mp hμ_div).comp
        (tendsto_add_atTop_nat 1)).atTop_add
          (tendsto_const_nhds (x := -∑ j ∈ Finset.range K', μ j))).congr' ?_
      filter_upwards [eventually_ge_atTop K'] with k hk; dsimp only [Function.comp_def]
      rw [Finset.sum_Ico_eq_sub _ (hk.trans (Nat.le_succ k)), sub_eq_add_neg]
    have hβ_tendsto : Tendsto (fun k ↦ β (k + 1)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [mul_zero] using (tendsto_inv_atTop_zero.comp hsum_atTop).const_mul (α K'))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      filter_upwards [eventually_ge_atTop K', hsum_atTop.eventually_gt_atTop 0] with k hk hpos
      rw [← div_eq_mul_inv]; exact (le_div_iff₀' hpos).mpr (hsum_bound k hk)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, β, u, opProd_def, opProdIco_def, hcomm,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hβ_tendsto
  let W : Submodule ℝ X := LinearMap.range H.toLinearMap
  have hW_dense : W.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro v hv; by_contra hv0
    linarith [(Submodule.mem_orthogonal W v).mp hv (H v) ⟨v, rfl⟩,
      (isStrictlyPositive_iff.mp hH).2 v hv0]
  rw [Metric.tendsto_atTop]; intro ε hε; have hC_pos : 0 < C_prod := Real.exp_pos _
  have hmem : x ∈ closure (W : Set X) := by
    change x ∈ (W.topologicalClosure : Set X); rw [hW_dense]; trivial
  obtain ⟨_, ⟨z, rfl⟩, hyx⟩ := Metric.mem_closure_iff.mp hmem (ε / (2 * C_prod)) (by positivity)
  rw [dist_eq_norm] at hyx
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hrange_conv z)) (ε / 2) (by positivity)
  refine ⟨N₂, fun k hk ↦ ?_⟩
  have hk_lt : ‖opProd B k m (H z)‖ < ε / 2 := by simpa [dist_zero_right] using hN₂ k hk
  rw [dist_zero_right, show opProd B k m x = opProd B k m (x - H z) + opProd B k m (H z) by
    rw [← map_add, sub_add_cancel]]
  calc ‖opProd B k m (x - H z) + opProd B k m (H z)‖
      ≤ C_prod * ‖x - H z‖ + ‖opProd B k m (H z)‖ := (norm_add_le _ _).trans (add_le_add
          (((opProd B k m).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hprod_norm m k) (norm_nonneg _))) le_rfl)
    _ < C_prod * (ε / (2 * C_prod)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hyx hC_pos) hk_lt
    _ = ε := by field_simp [hC_pos.ne']; ring

/-- `∏_{k=n+1}^m (I - compactDiagOp)` converges strongly to `0` as `m → ∞` for every `x ∈ ℓ²(ℕ)`. -/
theorem tendsto_opProd_id_sub_compactDiagOp (n : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun m ↦ opProd (fun _ ↦ ContinuousLinearMap.id ℝ _ - compactDiagOp) m (n + 1) x)
      atTop (𝓝 0) := by
  have hdiv : ¬Summable (fun _ : ℕ ↦ (1 : ℝ)) := fun hs ↦
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)
  simpa only [one_smul] using (lemmaA7_core isStrictlyPositive_compactDiagOp (fun _ ↦ zero_le_one)
    ⟨0, fun _ _ ↦ by simpa using norm_compactDiagOp_le_one⟩ hdiv).2 (n + 1) x

/-- Generalized Lemma D.3 ( without monotonicity of `μ`). -/
theorem lemmaA7_general {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {H : X →L[ℝ] X} (hH : IsStrictlyPositive H) {μ : ℕ → ℝ}
    (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_zero : Tendsto μ atTop (𝓝 0)) (hμ_div : ¬Summable μ) :
    (∃ M > (0 : ℝ), ∃ d > (0 : ℝ), ∀ (t s : ℕ) (x : X),
      ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) s t x‖ ≤ M ^ d * ‖x‖) ∧
      ∀ (m : ℕ) (x : X),
        Tendsto (fun k ↦ opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) k m x)
          atTop (𝓝 0) := by
  have hμH : Tendsto (fun j ↦ μ j * ‖H‖) atTop (𝓝 0) := by simpa using hμ_zero.mul_const ‖H‖
  obtain ⟨K, hK⟩ := ((tendsto_order.mp hμH).2 1 zero_lt_one).exists_forall_of_atTop
  exact lemmaA7_core hH hμ_nn ⟨K, fun j hj ↦ (hK j hj).le⟩ hμ_div

/-- Lemma D.3 (, `ZLCL-arXiv-2026-3-30.tex` L3387–3398). -/
theorem lemmaA7 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {H : X →L[ℝ] X} (hH : IsStrictlyPositive H) {μ : ℕ → ℝ} (hμ_anti : Antitone μ)
    (hμ_zero : Tendsto μ atTop (𝓝 0)) (hμ_div : ¬Summable μ) :
    (∃ M > (0 : ℝ), ∃ d > (0 : ℝ), ∀ (t s : ℕ) (x : X),
      ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) s t x‖ ≤ M ^ d * ‖x‖) ∧
      ∀ x : X, Tendsto (fun k ↦ opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) k 0 x)
        atTop (𝓝 0) :=
  let ⟨hbdd, hconv⟩ := lemmaA7_general hH
    (fun k ↦ le_of_tendsto hμ_zero ((eventually_ge_atTop k).mono fun _ hkn ↦ hμ_anti hkn))
    hμ_zero hμ_div
  ⟨hbdd, hconv 0⟩

/-- Generalized Lemma D.4 ( without monotonicity of `μ` or `γ`). -/
theorem lemmaA8_general {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {P : Measure Ω} {H : X →L[ℝ] X} (hH : IsStrictlyPositive H)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, AEStronglyMeasurable (x k) P) (hx_bdd : IsLpBounded P 2 x)
    {μ γ : ℕ → ℝ} (hμ_nn : ∀ k, 0 ≤ μ k) (hμ_zero : Tendsto μ atTop (𝓝 0))
    (hμ_div : ¬Summable μ) (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_sum : Summable γ) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1),
      γ i * (∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) k (i + 1)
        (x i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨⟨M, _, d, _, hMd⟩, hconv⟩ := lemmaA7_general hH hμ_nn hμ_zero hμ_div
  obtain ⟨_, hx_int_rpow, C, hC⟩ := isLpBounded_iff.mp hx_bdd
  have hx_int (i : ℕ) : Integrable (fun ω ↦ ‖x i ω‖ ^ 2) P := by simpa using hx_int_rpow i
  set K₀ : ℝ := M ^ d; set C₀ : ℝ := max C 0
  let b : ℕ → ℕ → ℝ := fun k i ↦
    (∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) k (i + 1)
      (x i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)
  have hdom (i k : ℕ) (ω : Ω) :
      ‖‖opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) k (i + 1) (x i ω)‖ ^ 2‖ ≤
        K₀ ^ 2 * ‖x i ω‖ ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMd (i + 1) k (x i ω)) 2
  have hb_lim (i : ℕ) : Tendsto (fun k ↦ b k i) atTop (𝓝 0) := by
    have hint_lim := tendsto_integral_of_dominated_convergence (fun ω ↦ K₀ ^ 2 * ‖x i ω‖ ^ 2)
      (fun k ↦ (((opProd _ k (i + 1)).continuous.comp_aestronglyMeasurable (hx_meas i)).norm).pow 2)
      ((hx_int i).const_mul (K₀ ^ 2)) (fun k ↦ ae_of_all _ (hdom i k))
      (ae_of_all _ fun ω ↦ by simpa using ((hconv (i + 1) (x i ω)).norm).pow 2)
    rw [integral_zero] at hint_lim
    simpa [b, Function.comp_def] using
      (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp
        hint_lim
  have hb_bdd (k i : ℕ) : |b k i| ≤ (K₀ ^ 2 * C₀) ^ (1 / 2 : ℝ) := by
    have hint_nn : 0 ≤ ∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) k (i + 1)
        (x i ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [abs_of_nonneg (Real.rpow_nonneg hint_nn _)]
    refine Real.rpow_le_rpow hint_nn ?_ (by positivity)
    have h1 := integral_mono (((hx_int i).const_mul (K₀ ^ 2)).mono'
      ((((opProd _ k (i + 1)).continuous.comp_aestronglyMeasurable (hx_meas i)).norm).pow 2)
      (ae_of_all _ (hdom i k))) ((hx_int i).const_mul (K₀ ^ 2)) fun ω ↦ by
        simpa [Real.norm_of_nonneg (sq_nonneg _)] using hdom i k ω
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((by simpa using hC i : (∫ ω, ‖x i ω‖ ^ 2 ∂P) ≤ C).trans (le_max_left _ _)) (sq_nonneg K₀))
  simpa only [Nat.Ico_zero_eq_range, b] using
    tendsto_sum_Ico_mul_of_bdd_tendsto_zero 0 hγ_nn hγ_sum hb_lim hb_bdd

/-- Lemma D.4 (, `ZLCL-arXiv-2026-3-30.tex` L3459–3464). -/
theorem lemmaA8 {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {P : Measure Ω} {H : X →L[ℝ] X} (hH : IsStrictlyPositive H)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, AEStronglyMeasurable (x k) P) (hx_bdd : IsLpBounded P 2 x)
    {μ γ : ℕ → ℝ} (hμ_anti : Antitone μ) (hμ_zero : Tendsto μ atTop (𝓝 0))
    (hμ_div : ¬Summable μ) (hγ_anti : Antitone γ) (hγ_zero : Tendsto γ atTop (𝓝 0))
    (hγ_sum : Summable γ) :
    Tendsto (fun k ↦ ∑ i ∈ Finset.range (k + 1),
      γ i * (∫ ω, ‖opProd (fun j ↦ ContinuousLinearMap.id ℝ X - μ j • H) k (i + 1)
        (x i ω)‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
  lemmaA8_general hH hx_meas hx_bdd
    (fun k ↦ le_of_tendsto hμ_zero ((eventually_ge_atTop k).mono fun _ hkn ↦ hμ_anti hkn))
    hμ_zero hμ_div
    (fun k ↦ le_of_tendsto hγ_zero ((eventually_ge_atTop k).mono fun _ hkn ↦ hγ_anti hkn)) hγ_sum

/-! ### 5. Lemma D.5: Strict positivity of `diag(H_i) + L_G ⊗ I_X` (`L3490–3526`) -/

/-- Lemma D.5 (, `ZLCL-arXiv-2026-3-30.tex` L3490–3526). -/
theorem lemmaA10_strictlyPositive {V X : Type*} [Fintype V]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) (hconn : (supportGraph A hA).Connected)
    {H : V → X →L[ℝ] X} (hH_pos : ∀ i, (H i).IsPositive)
    (hH_sum : IsStrictlyPositive (∑ i : V, H i)) :
    IsStrictlyPositive (diagOp H + kroneckerId (lapMatrix A)) := by
  have hsa_diag : IsSelfAdjoint (diagOp H) := isSelfAdjoint_iff'.mpr <|
    ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
      rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := isSelfAdjoint_iff'.mp (isSelfAdjoint_iff_isSymmetric.mpr (hH_pos i).1)
      rw [diagOp_ofLp_apply, diagOp_ofLp_apply, ← adjoint_inner_left, hi]
  refine isStrictlyPositive_iff.mpr ⟨hsa_diag.add
    (isSelfAdjoint_iff_isSymmetric.mpr (isPositive_kroneckerId_lapMatrix hA).1), fun x hx ↦ ?_⟩
  rw [add_apply, inner_add_left]
  have hdiag_nn (i : V) : 0 ≤ ⟪H i (x.ofLp i), x.ofLp i⟫_ℝ := by
    simpa [reApplyInnerSelf_apply] using (hH_pos i).2 (x.ofLp i)
  by_cases hconst : ∀ i j : V, x.ofLp i = x.ofLp j
  · let i₀ : V := hconn.nonempty.some; let a : X := x.ofLp i₀
    have hx_eq : x = onesTensor V a := by ext i; simp [a, hconst i i₀]
    have ha_ne : a ≠ 0 := fun ha0 ↦ hx (by ext i; simp [hx_eq, ha0])
    rw [hx_eq, kroneckerId_lapMatrix_onesTensor, inner_zero_left, add_zero, PiLp.inner_apply,
      show (∑ i : V, ⟪(diagOp H (onesTensor V a)).ofLp i, (onesTensor V a).ofLp i⟫_ℝ) =
        ⟪(∑ i : V, H i) a, a⟫_ℝ by
        rw [sum_apply, sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ by simp]
    exact (isStrictlyPositive_iff.mp hH_sum).2 a ha_ne
  · simp only [not_forall] at hconst; obtain ⟨i₀, j₀, hij⟩ := hconst
    have hwalk : ∀ {a b : V} (p : (supportGraph A hA).Walk a b),
        x.ofLp a ≠ x.ofLp b → ∃ u v : V, (supportGraph A hA).Adj u v ∧ x.ofLp u ≠ x.ofLp v := by
      intro a b p hne; induction p with
      | nil => exact (hne rfl).elim
      | @cons u w _ hadj _ ih =>
        by_cases huw : x.ofLp u = x.ofLp w <;> [exact ih (huw ▸ hne); exact ⟨u, w, hadj, huw⟩]
    obtain ⟨u, v, hadj, huv⟩ := hwalk (hconn i₀ j₀).some hij
    have hA_nn := (isWeightedAdjMatrix_iff.mp hA).2.2
    have hdiag_sum_nn : 0 ≤ ⟪diagOp H x, x⟫_ℝ := by
      rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ by simpa using hdiag_nn i
    have h1 : A u v * ‖x.ofLp u - x.ofLp v‖ ^ 2 ≤
        ∑ j : V, A u j * ‖x.ofLp u - x.ofLp j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j ↦ A u j * ‖x.ofLp u - x.ofLp j‖ ^ 2)
        (fun j _ ↦ mul_nonneg (hA_nn u j) (sq_nonneg _)) (Finset.mem_univ v)
    have h2 : (∑ j : V, A u j * ‖x.ofLp u - x.ofLp j‖ ^ 2) ≤
        ∑ i : V, ∑ j : V, A i j * ‖x.ofLp i - x.ofLp j‖ ^ 2 :=
      Finset.single_le_sum (f := fun i ↦ ∑ j : V, A i j * ‖x.ofLp i - x.ofLp j‖ ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA_nn i j) (sq_nonneg _))
        (Finset.mem_univ u)
    have hlap_pos : 0 < ⟪kroneckerId (lapMatrix A) x, x⟫_ℝ := by
      rw [lapMatrix_kroneckerId_inner_self hA x]
      exact mul_pos (by norm_num) (lt_of_lt_of_le (mul_pos ((supportGraph_adj hA u v).mp hadj)
        (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)) 2)) (h1.trans h2))
    linarith

/-! ### 6. Lemma D.6: Step-size block-averaging coupling bound (`L3529–3588`) -/

/-- Repaired Lemma D.6 (, `ZLCL-arXiv-2026-3-30.tex` L3529–3588). -/
theorem lemmaA11_step_coupling {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hcoup : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, max (a k - a (k + 1)) |b k - a k| ≤ C * (a k ^ 2 + b k ^ 2))
    (h : ℕ) (hh : 0 < h) :
    ∃ C_h : ℝ, 0 < C_h ∧ ∀ i : ℕ, ∀ s ∈ Finset.Ico (i * h) ((i + 1) * h),
      ((1 / (h : ℝ)) * (∑ u ∈ Finset.Ico (i * h) ((i + 1) * h), b u) - a s) ^ 2 ≤
        C_h * (a i ^ 4 + b i ^ 4) := by
  obtain ⟨ha_pos, hb_pos, ha_anti, hb_anti⟩ := condition1_iff.mp hc1
  obtain ⟨C, hC, hmax⟩ := hcoup; have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  refine ⟨2 * ((1 + (h : ℝ)) * C) ^ 2, by positivity, fun i s hs ↦ ?_⟩
  obtain ⟨hs_lo, hs_hi⟩ := Finset.mem_Ico.mp hs
  have hstep_sq (t : ℕ) (ht : i * h ≤ t) : a t ^ 2 + b t ^ 2 ≤ a i ^ 2 + b i ^ 2 := add_le_add
    (pow_le_pow_left₀ (ha_pos t).le (ha_anti ((Nat.le_mul_of_pos_right i hh).trans ht)) 2)
    (pow_le_pow_left₀ (hb_pos t).le (hb_anti ((Nat.le_mul_of_pos_right i hh).trans ht)) 2)
  set top := i * h + (h - 1)
  have htop_eq : top + 1 = (i + 1) * h := by dsimp [top]; rw [Nat.succ_mul]; omega
  have hvar_a : a (i * h) - a top ≤ (h : ℝ) * C * (a i ^ 2 + b i ^ 2) := by
    have htele := Finset.sum_Ico_sub (fun t ↦ -a t) (Nat.le_add_right (i * h) (h - 1))
    simp_rw [neg_sub_neg] at htele; rw [← htele]
    refine (Finset.sum_le_sum (g := fun _ ↦ C * (a i ^ 2 + b i ^ 2)) fun t ht ↦
      (le_max_left _ _).trans ((hmax t).trans
        (mul_le_mul_of_nonneg_left (hstep_sq t (Finset.mem_Ico.mp ht).1) hC.le))).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : top - i * h ≤ h))
      (mul_nonneg hC.le (by positivity))
  have hcard : ((Finset.Ico (i * h) ((i + 1) * h)).card : ℝ) = h := by
    rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
  have habs_le : |(1 / (h : ℝ)) * (∑ u ∈ Finset.Ico (i * h) ((i + 1) * h), b u) - a s| ≤
      (1 + (h : ℝ)) * C * (a i ^ 2 + b i ^ 2) := by
    have hdiff : (1 / (h : ℝ)) * (∑ u ∈ Finset.Ico (i * h) ((i + 1) * h), b u) - a s =
        (1 / (h : ℝ)) * ∑ u ∈ Finset.Ico (i * h) ((i + 1) * h), (b u - a s) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hh_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hh_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (g := fun _ ↦ (1 + (h : ℝ)) * C * (a i ^ 2 + b i ^ 2)) fun u hu ↦ ?_))
        (one_div_nonneg.mpr hh_pos.le)).trans ?_
    · obtain ⟨hu_lo, hu_hi⟩ := Finset.mem_Ico.mp hu
      have hbu := (le_max_right _ _).trans
        ((hmax u).trans (mul_le_mul_of_nonneg_left (hstep_sq u hu_lo) hC.le))
      have haus : |a u - a s| ≤ a (i * h) - a top := abs_sub_le_iff.mpr
        ⟨by linarith [ha_anti hu_lo, ha_anti (Nat.le_of_lt_succ (hs_hi.trans_eq htop_eq.symm))],
         by linarith [ha_anti hs_lo, ha_anti (Nat.le_of_lt_succ (hu_hi.trans_eq htop_eq.symm))]⟩
      linarith [abs_sub_le (b u) (a u) (a s)]
    · rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, one_div_mul_cancel hh_pos.ne']; simp
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs_le 2).trans
    (by nlinarith [sq_nonneg (a i ^ 2 - b i ^ 2), sq_nonneg ((1 + (h : ℝ)) * C)])

/-- Specialization of `lemmaA11_step_coupling` under `Condition1` and `Condition3`. -/
theorem lemmaA11_of_condition3 {a b : ℕ → ℝ} (hc1 : Condition1 a b) (hc3 : Condition3 a b)
    (h : ℕ) (hh : 0 < h) :
    ∃ C_h : ℝ, 0 < C_h ∧ ∀ i : ℕ, ∀ s ∈ Finset.Ico (i * h) ((i + 1) * h),
      ((1 / (h : ℝ)) * (∑ u ∈ Finset.Ico (i * h) ((i + 1) * h), b u) - a s) ^ 2 ≤
        C_h * (a i ^ 4 + b i ^ 4) :=
  lemmaA11_step_coupling hc1 (condition3_iff.mp hc3).2 h hh

/-! ### 7. Lemma D.7 and Lemma D.8: Conditional moment and block product bounds (`L3591–3754`) -/

/-- `diagOp (fun j ↦ H k j ω)` is `(algFiltration H v hH hv k, strongOpBorel)`-measurable. -/
theorem algFiltration_measurable_diagOp {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]
    (H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j) (v : ℕ → Ω → PiLp 2 Y)
    (hH : ∀ i, @Measurable Ω (NodeSpace V X →L[ℝ] PiLp 2 Y) mΩ
      (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) (fun ω ↦ diagOp fun j ↦ H i j ω))
    (hv : ∀ i, @Measurable Ω (PiLp 2 Y) mΩ (@borel (PiLp 2 Y) inferInstance) (v i)) (k : ℕ) :
    @Measurable Ω (NodeSpace V X →L[ℝ] PiLp 2 Y) (algFiltration H v hH hv k)
      (strongOpBorel (NodeSpace V X) (PiLp 2 Y)) (fun ω ↦ diagOp fun j ↦ H k j ω) := by
  intro s hs
  have hle : genSigma (strongOpTopology (NodeSpace V X) (PiLp 2 Y))
      (fun ω ↦ diagOp fun j ↦ H k j ω) ≤ algFiltration H v hH hv k := by
    rw [algFiltration_apply]; exact le_iSup₂_of_le k le_rfl le_sup_left
  apply hle; rw [genSigma_def, ← strongOpBorel_def]; exact ⟨s, hs, rfl⟩

private lemma inL0Sub_mono {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    {P : Measure Ω} {G₁ G₂ : MeasurableSpace Ω} (h₁₂ : G₁ ≤ G₂) (h₂ : G₂ ≤ mΩ)
    {f : Ω → E} (hf : InL0Sub P G₁ f) : InL0Sub P G₂ f := by
  obtain ⟨h₁, h⟩ := inL0Sub_iff.mp hf
  refine inL0Sub_iff.mpr ⟨h₂, (h.stronglyMeasurable_mk.mono h₁₂).aestronglyMeasurable.congr ?_⟩
  have htrim : (P.trim h₂).trim h₁₂ = P.trim h₁ := @Measure.ext _ G₁ _ _ fun s hs ↦ by
    rw [trim_measurableSet_eq h₁₂ hs, trim_measurableSet_eq h₂ (h₁₂ s hs),
      trim_measurableSet_eq h₁ hs]
  exact (ae_eq_of_ae_eq_trim (by rw [htrim]; exact h.ae_eq_mk : f =ᵐ[(P.trim h₂).trim h₁₂] _)).symm

private lemma inL0Sub_apply_clm {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {T : Ω → E →L[ℝ] E} (hT : ∀ u : E, InL0Sub P G (fun ω ↦ T ω u))
    {z : Ω → E} (hz : InL0Sub P G z) : InL0Sub P G (fun ω ↦ T ω (z ω)) := by
  classical
  obtain ⟨_, hz_aesm⟩ := inL0Sub_iff.mp hz; rw [inL0Sub_iff]; refine ⟨hG, ?_⟩
  set z' := hz_aesm.mk z; have hz'_sm : StronglyMeasurable[G] z' := hz_aesm.stronglyMeasurable_mk
  have happrox (n : ℕ) :
      AEStronglyMeasurable (m := G) (fun ω ↦ T ω (hz'_sm.approx n ω)) (P.trim hG) := by
    let sn : @SimpleFunc Ω G E := hz'_sm.approx n
    rw [show (fun ω ↦ T ω (sn ω)) = ∑ u ∈ sn.range, (sn ⁻¹' {u}).indicator (fun ω ↦ T ω u) by
      ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (sn ω) (fun u _ hu ↦ Set.indicator_of_notMem
        (by simpa [eq_comm] using hu) _) (fun h ↦ (h (SimpleFunc.mem_range_self sn ω)).elim),
        Set.indicator_of_mem rfl]]
    exact Finset.aestronglyMeasurable_sum sn.range fun u _ ↦ ((inL0Sub_iff.mp (hT u)).2).indicator
      (sn.measurableSet_fiber u)
  refine (aestronglyMeasurable_of_tendsto_ae (m₀ := G) (μ := P.trim hG) atTop happrox
    (ae_of_all _ fun ω ↦ ((T ω).continuous.tendsto (z' ω)).comp (hz'_sm.tendsto_approx ω))).congr ?_
  filter_upwards [hz_aesm.ae_eq_mk] with ω hω using by simp [z', hω]

private lemma condExp_sq_le_of_max_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G : MeasurableSpace Ω} {U : Ω → ℝ}
    {h : ℕ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 < ρ) (hU_nn : ∀ ω, 0 ≤ U ω)
    (hU_int : Integrable (fun ω ↦ U ω ^ (2 ^ max h 2)) P)
    (hU_mom : (fun ω ↦ (P[fun ω' ↦ U ω' ^ (2 ^ max h 2) | G] ω) ^
      ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ) :
    Integrable (fun ω ↦ U ω ^ 2) P ∧ P[fun ω ↦ U ω ^ 2 | G] ≤ᵐ[P] fun _ ↦ ρ ^ 2 := by
  set r : ℕ := 2 ^ (max h 2 - 1); have hr : 1 ≤ r := Nat.one_le_pow _ 2 two_pos
  have hq_eq : 2 ^ max h 2 = 2 * r := by
    have hge : 1 ≤ max h 2 := hh.trans_le (le_max_left h 2)
    conv_lhs => rw [← Nat.sub_add_cancel hge, pow_succ']
  rw [hq_eq] at hU_int hU_mom
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have h2r_pos : (0 : ℝ) < (2 * r : ℕ) := by exact_mod_cast Nat.mul_pos two_pos hr
  have hU2_int : Integrable (fun ω ↦ U ω ^ 2) P :=
    ((integrable_const (1 : ℝ)).add hU_int).mono'
      (((Real.continuous_rpow_const (inv_nonneg.mpr hr_pos.le)).comp_aestronglyMeasurable
        hU_int.aestronglyMeasurable).congr (ae_of_all _ fun ω ↦ by
          dsimp; rw [pow_mul, ← Real.rpow_natCast (U ω ^ 2) r, ← Real.rpow_mul (sq_nonneg _),
            mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; change U ω ^ 2 ≤ 1 + U ω ^ (2 * r)
        by_cases h1 : U ω ≤ 1
        · linarith [pow_le_one₀ (n := 2) (hU_nn ω) h1, pow_nonneg (hU_nn ω) (2 * r)]
        · have hpow := pow_le_pow_right₀ (by nlinarith : 1 ≤ U ω ^ 2) hr
          rw [pow_one, ← pow_mul] at hpow; linarith)
  have hrpow_eq : (fun ω ↦ ‖U ω ^ 2‖ ^ (r : ℝ)) = fun ω ↦ U ω ^ (2 * r) := by
    ext ω; rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_natCast, ← pow_mul]
  have hjensen := Integrable.norm_condExp_rpow_le (m := G) (p := (r : ℝ)) (by exact_mod_cast hr)
    (f := fun ω ↦ U ω ^ 2) (by rwa [hrpow_eq])
  rw [hrpow_eq] at hjensen; refine ⟨hU2_int, ?_⟩
  filter_upwards [condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (U ω)),
    condExp_nonneg (ae_of_all _ fun ω ↦ pow_nonneg (hU_nn ω) (2 * r)),
    hjensen, hU_mom] with ω h0_2 h0_2r hj hm
  have h0_2' : (0 : ℝ) ≤ P[fun ω' ↦ U ω' ^ 2 | G] ω := h0_2
  have h0_2r' : (0 : ℝ) ≤ P[fun ω' ↦ U ω' ^ (2 * r) | G] ω := h0_2r
  have hmp := Real.rpow_le_rpow (Real.rpow_nonneg h0_2r' _) hm h2r_pos.le
  rw [← Real.rpow_mul h0_2r', one_div_mul_cancel h2r_pos.ne', Real.rpow_one, Real.rpow_natCast,
    pow_mul, ← Real.rpow_natCast (ρ ^ 2) r] at hmp
  rw [Real.norm_of_nonneg h0_2'] at hj
  exact (Real.rpow_le_rpow_iff h0_2' (pow_nonneg hρ.le 2) hr_pos).mp (hj.trans hmp)

private lemma integrable_and_condExp_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G₀ G : MeasurableSpace Ω}
    (hG₀G : G₀ ≤ G) (hG : G ≤ mΩ) {f g : Ω → ℝ} {C : ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f P) (hf_cond : P[f | G] ≤ᵐ[P] fun _ ↦ C)
    (hC : 0 ≤ C) (hg_nn : ∀ ω, 0 ≤ g ω) (hg_meas : InL0Sub P G g) (hg_int : Integrable g P) :
    Integrable (fun ω ↦ f ω * g ω) P ∧
      P[fun ω ↦ f ω * g ω | G₀] ≤ᵐ[P] fun ω ↦ C * P[g | G₀] ω := by
  obtain ⟨g', hg'_sm, hg'_nn, hg_eq⟩ := inL0Sub_sm_nn hg_meas (ae_of_all _ hg_nn)
  let gM : ℕ → Ω → ℝ := fun M ω ↦ min (g' ω) (M : ℝ)
  have hgM_sm (M : ℕ) : StronglyMeasurable[G] (gM M) :=
    @StronglyMeasurable.inf _ _ _ _ G _ _ _ hg'_sm stronglyMeasurable_const
  have hgM_nn (M : ℕ) (ω : Ω) : 0 ≤ gM M ω := le_min (hg'_nn ω) (Nat.cast_nonneg M)
  have hfgM_int (M : ℕ) : Integrable (fun ω ↦ f ω * gM M ω) P :=
    (hf_int.bdd_mul ((hgM_sm M).mono hG).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hgM_nn M ω)]; exact min_le_right _ _)).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hfg'_int : Integrable (fun ω ↦ f ω * g' ω) P := by
    refine ⟨hf_int.aestronglyMeasurable.mul (hg'_sm.mono hG).aestronglyMeasurable, ?_⟩
    have hsup : (fun ω ↦ ENNReal.ofReal (f ω * g' ω)) =
        fun ω ↦ ⨆ M : ℕ, ENNReal.ofReal (f ω * gM M ω) := by
      ext ω; refine le_antisymm ?_ (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (hf_nn ω)))
      obtain ⟨M, hM⟩ := exists_nat_ge (g' ω); exact le_iSup_of_le M (by simp [gM, min_eq_left hM])
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ mul_nonneg (hf_nn ω) (hg'_nn ω)), hsup,
      lintegral_iSup' (fun M ↦ (hfgM_int M).aemeasurable.ennreal_ofReal)
        (ae_of_all _ fun ω _ _ h₁₂ ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (min_le_min_left _ (by exact_mod_cast h₁₂)) (hf_nn ω)))]
    refine (iSup_le fun M ↦ ?_ : _ ≤ ENNReal.ofReal (∫ ω, C * g' ω ∂P)).trans_lt
      ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal (hfgM_int M)
      (ae_of_all _ fun ω ↦ mul_nonneg (hf_nn ω) (hgM_nn M ω)), ← integral_condExp hG]
    refine ENNReal.ofReal_le_ofReal
      (integral_mono_ae integrable_condExp ((hg_int.congr hg_eq).const_mul C) ?_)
    filter_upwards [condExp_mul_of_stronglyMeasurable_right (hgM_sm M) (hfgM_int M) hf_int,
      hf_cond] with ω hp hle
    change P[f * gM M | G] ω ≤ _; rw [hp, Pi.mul_apply]
    exact (mul_le_mul_of_nonneg_right hle (hgM_nn M ω)).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)
  have hfg_int : Integrable (f * g) P :=
    hfg'_int.congr (by filter_upwards [hg_eq] with ω hω using by simp [hω])
  refine ⟨hfg_int, ?_⟩
  have hle_G : P[f * g | G] ≤ᵐ[P] C • g := by
    filter_upwards [condExp_mul_of_aestronglyMeasurable_right ⟨g', hg'_sm, hg_eq⟩ hfg_int hf_int,
      hf_cond] with ω hp hle
    rw [hp, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hle (hg_nn ω)
  have : SigmaFinite (P.trim (hG₀G.trans hG)) := inferInstance
  have : SigmaFinite (P.trim hG) := inferInstance
  filter_upwards [condExp_condExp_of_le hG₀G hG (f := f * g),
    condExp_mono (m := G₀) integrable_condExp (hg_int.smul C) hle_G,
    condExp_smul C g G₀] with ω ht hm hsm
  change P[f * g | G₀] ω ≤ _; rw [← ht]; exact hm.trans_eq (by simpa [smul_eq_mul] using hsm)

private lemma opProdIco_drift_condExp_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {Gstep : ℕ → MeasurableSpace Ω}
    (hG_le : ∀ j, Gstep j ≤ mΩ) (hG_mono : Monotone Gstep)
    {D : ℕ → Ω → E →L[ℝ] E} (hD_adap : ∀ j (u : E), InL0Sub P (Gstep (j + 1)) (fun ω ↦ D j ω u))
    {F : ℕ → Ω → ℝ} {c : ℕ → ℝ} (hc_nn : ∀ j, 0 ≤ c j) (hc_sum : Summable c)
    (hF_nn : ∀ j ω, 0 ≤ F j ω) (hF_int : ∀ j, Integrable (F j) P)
    (hF_cond : ∀ j, P[F j | Gstep j] ≤ᵐ[P] fun _ ↦ 1 + c j)
    (hD_sq : ∀ j ω (z : E), ‖(ContinuousLinearMap.id ℝ E - D j ω) z‖ ^ 2 ≤ F j ω * ‖z‖ ^ 2)
    (s t : ℕ) {x : Ω → E} (hx_sub : InL0Sub P (Gstep s) x) (hx_lp : MemLp x 2 P) :
    MemLp (fun ω ↦ opProdIco (fun j ↦ ContinuousLinearMap.id ℝ E - D j ω) s t (x ω)) 2 P ∧
      P[fun ω ↦ ‖opProdIco (fun j ↦ ContinuousLinearMap.id ℝ E - D j ω) s t (x ω)‖ ^ 2 |
        Gstep s] ≤ᵐ[P] fun ω ↦ Real.exp (∑' j, c j) * ‖x ω‖ ^ 2 := by
  let Bop : ℕ → Ω → E →L[ℝ] E := fun j ω ↦ ContinuousLinearMap.id ℝ E - D j ω
  have hx_sq_sub : InL0Sub P (Gstep s) (fun ω ↦ ‖x ω‖ ^ 2) :=
    let ⟨hms, hxs⟩ := inL0Sub_iff.mp hx_sub; inL0Sub_iff.mpr ⟨hms, (hxs.norm).pow 2⟩
  have hx_sq_int := (memLp_two_iff_integrable_sq_norm hx_lp.aestronglyMeasurable).mp hx_lp
  have hx_cond_eq : P[fun ω ↦ ‖x ω‖ ^ 2 | Gstep s] =ᵐ[P] fun ω ↦ ‖x ω‖ ^ 2 := by
    obtain ⟨g', hg'_sm, _, hmk_eq⟩ := inL0Sub_sm_nn hx_sq_sub (ae_of_all _ fun _ ↦ sq_nonneg _)
    filter_upwards [condExp_congr_ae hmk_eq, hmk_eq] with ω hc hm
    rw [hc, condExp_of_stronglyMeasurable (hG_le s) hg'_sm (hx_sq_int.congr hmk_eq), hm]
  by_cases hts : t ≤ s
  · simp only [opProdIco_of_le _ hts, id_apply]; refine ⟨hx_lp, ?_⟩
    filter_upwards [hx_cond_eq] with ω hω
    rw [hω]; exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (tsum_nonneg hc_nn))
  · obtain ⟨len, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hts)
    suffices h_ind : ∀ l : ℕ,
        InL0Sub P (Gstep (s + l)) (fun ω ↦ opProdIco (fun j ↦ Bop j ω) s (s + l) (x ω)) ∧
        MemLp (fun ω ↦ opProdIco (fun j ↦ Bop j ω) s (s + l) (x ω)) 2 P ∧
        P[fun ω ↦ ‖opProdIco (fun j ↦ Bop j ω) s (s + l) (x ω)‖ ^ 2 | Gstep s] ≤ᵐ[P]
          fun ω ↦ (∏ j ∈ Finset.Ico s (s + l), (1 + c j)) * ‖x ω‖ ^ 2 by
      obtain ⟨_, hlp, hcond⟩ := h_ind len; refine ⟨hlp, ?_⟩
      filter_upwards [hcond] with ω hω
      refine hω.trans (mul_le_mul_of_nonneg_right ((Finset.prod_le_prod₀
        (fun j _ ↦ add_nonneg zero_le_one (hc_nn j))
        fun j _ ↦ by linarith [Real.add_one_le_exp (c j)]).trans
          ((Real.exp_sum _ c).symm.trans_le
            (Real.exp_le_exp.mpr (hc_sum.sum_le_tsum _ fun j _ ↦ hc_nn j)))) (sq_nonneg _))
    intro l; induction l with
    | zero => simp only [Nat.add_zero, opProdIco_of_le _ le_rfl, id_apply, Finset.Ico_self,
        Finset.prod_empty, one_mul]; exact ⟨hx_sub, hx_lp, hx_cond_eq.le⟩
    | succ m ih =>
      obtain ⟨hw_sub, hw_lp, hw_cond⟩ := ih; set k := s + m
      let w : Ω → E := fun ω ↦ opProdIco (fun j ↦ Bop j ω) s k (x ω)
      let w' : Ω → E := fun ω ↦ opProdIco (fun j ↦ Bop j ω) s (k + 1) (x ω)
      have hw'_eq (ω : Ω) : w' ω = Bop k ω (w ω) := by
        dsimp [w', w, k]; rw [opProdIco_succ_right (fun j ↦ Bop j ω) (Nat.le_add_right s m)]; rfl
      have hw'_sub : InL0Sub P (Gstep (k + 1)) w' := by
        have hb : InL0Sub P (Gstep (k + 1)) (fun ω ↦ Bop k ω (w ω)) :=
          inL0Sub_apply_clm (hG_le (k + 1)) (fun u ↦ by
            obtain ⟨hm, hd⟩ := inL0Sub_iff.mp (hD_adap k u)
            exact inL0Sub_iff.mpr ⟨hm, aestronglyMeasurable_const.sub hd⟩)
            (inL0Sub_mono (hG_mono (Nat.le_succ k)) (hG_le (k + 1)) hw_sub)
        rwa [show (fun ω ↦ Bop k ω (w ω)) = w' from funext fun ω ↦ (hw'_eq ω).symm] at hb
      have hw_sq_sub : InL0Sub P (Gstep k) (fun ω ↦ ‖w ω‖ ^ 2) :=
        let ⟨hmk, hws⟩ := inL0Sub_iff.mp hw_sub; inL0Sub_iff.mpr ⟨hmk, (hws.norm).pow 2⟩
      obtain ⟨hFw_int, hFw_cond⟩ := integrable_and_condExp_mul_le (hG_mono (Nat.le_add_right s m))
        (hG_le k) (hF_nn k) (hF_int k) (hF_cond k) (by linarith [hc_nn k]) (fun _ ↦ sq_nonneg _)
        hw_sq_sub ((memLp_two_iff_integrable_sq_norm hw_lp.aestronglyMeasurable).mp hw_lp)
      have hw'_pt (ω : Ω) : ‖w' ω‖ ^ 2 ≤ F k ω * ‖w ω‖ ^ 2 := by
        rw [hw'_eq ω]; exact hD_sq k ω (w ω)
      have hw'_meas : AEStronglyMeasurable w' P := inL0Sub_aesm hw'_sub
      have hw'_sq_int : Integrable (fun ω ↦ ‖w' ω‖ ^ 2) P := hFw_int.mono' ((hw'_meas.norm).pow 2)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hw'_pt ω)
      rw [Nat.add_succ]
      refine ⟨hw'_sub, (memLp_two_iff_integrable_sq_norm hw'_meas).mpr hw'_sq_int, ?_⟩
      have : SigmaFinite (P.trim (hG_le s)) := inferInstance
      rw [Finset.prod_Ico_succ_top (Nat.le_add_right s m)]
      filter_upwards [condExp_mono (m := Gstep s) hw'_sq_int hFw_int (ae_of_all _ hw'_pt),
        hFw_cond, hw_cond] with ω hm hfc hwc
      exact (hm.trans hfc).trans
        ((mul_le_mul_of_nonneg_left hwc (by linarith [hc_nn k])).trans_eq (by ring))

private lemma condExp_const_add_mul_sum_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {G₀ : MeasurableSpace Ω} (hG₀ : G₀ ≤ mΩ)
    {G : ι → MeasurableSpace Ω} (S : Finset ι) (hGS : ∀ s ∈ S, G₀ ≤ G s ∧ G s ≤ mΩ)
    (α β : ℝ) (hβ : 0 ≤ β) {g : ι → Ω → ℝ} {M : ℝ} (hg_int : ∀ s ∈ S, Integrable (g s) P)
    (hg_cond : ∀ s ∈ S, P[g s | G s] ≤ᵐ[P] fun _ ↦ M) :
    Integrable (fun ω ↦ α + β * ∑ s ∈ S, g s ω) P ∧
      P[fun ω ↦ α + β * ∑ s ∈ S, g s ω | G₀] ≤ᵐ[P] fun _ ↦ α + β * ((S.card : ℝ) * M) := by
  classical
  have : SigmaFinite (P.trim hG₀) := inferInstance
  have hg₀ (s : ι) (hs : s ∈ S) : P[g s | G₀] ≤ᵐ[P] fun _ ↦ M := by
    obtain ⟨h₁, h₂⟩ := hGS s hs; have : SigmaFinite (P.trim h₂) := inferInstance
    filter_upwards [condExp_condExp_of_le h₁ h₂ (f := g s),
      condExp_mono (m := G₀) integrable_condExp (integrable_const M) (hg_cond s hs)] with ω ht hle
    rwa [ht, condExp_const hG₀] at hle
  have hS_int : Integrable (fun ω ↦ ∑ s ∈ S, g s ω) P :=
    (integrable_finsetSum' S hg_int).congr (ae_of_all _ fun _ ↦ by simp)
  have hsum_le : P[fun ω ↦ ∑ s ∈ S, g s ω | G₀] ≤ᵐ[P] fun _ ↦ (S.card : ℝ) * M := by
    filter_upwards [condExp_congr_ae (ae_of_all _ fun ω ↦ (Finset.sum_apply ω S g).symm),
      condExp_finsetSum hg_int G₀, S.eventually_all.mpr hg₀] with ω hc h1 h2
    rw [hc, h1, Finset.sum_apply]; exact (Finset.sum_le_sum h2).trans (by simp [nsmul_eq_mul])
  refine ⟨(integrable_const α).add (hS_int.const_mul β), ?_⟩
  rw [show (fun ω ↦ α + β * ∑ s ∈ S, g s ω) = (fun _ ↦ α) + β • fun ω ↦ ∑ s ∈ S, g s ω from rfl]
  filter_upwards [condExp_add (integrable_const α) (hS_int.smul β) G₀,
    condExp_smul β (fun ω ↦ ∑ s ∈ S, g s ω) G₀, hsum_le] with ω ha hs hle
  rw [ha, Pi.add_apply, condExp_const hG₀ α, hs, Pi.smul_apply, smul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hβ)

private lemma block_drift_condExp_bound {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j}
    (hH_adap : ∀ k (u : NodeSpace V X), InL0Sub P (ℱ k) (fun ω ↦ algDriftOp A a b H k ω u))
    {h : ℕ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 < ρ)
    (hH_int : ∀ k, Integrable
      (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ (2 ^ max h 2)) P)
    (hH_mom : ∀ k, (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H k j ω').adjoint ∘L
      diagOp fun j ↦ H k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱ k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ) (M : ℕ) (hM : 0 < M) :
    ∃ d > (0 : ℝ), ∀ (s t : ℕ) (x : Ω → NodeSpace V X),
      InL0Sub P (prevSigma ℱ (s * M)) x → MemLp x 2 P →
        MemLp (fun ω ↦ opProdIco (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
          ∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), algDriftOp A a b H r ω) s t (x ω)) 2 P ∧
        P[fun ω ↦ ‖opProdIco (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
          ∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), algDriftOp A a b H r ω) s t (x ω)‖ ^ 2 |
            prevSigma ℱ (s * M)] ≤ᵐ[P] fun ω ↦ d * ‖x ω‖ ^ 2 := by
  obtain ⟨ha_pos, hb_pos, ha_anti, hb_anti⟩ := condition1_iff.mp hc1
  obtain ⟨ha_sum, hb_sum⟩ := condition2_iff.mp hc2
  let U : ℕ → Ω → ℝ := fun k ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖
  have hU2 (k : ℕ) := condExp_sq_le_of_max_pow hh hρ (fun _ ↦ norm_nonneg _) (hH_int k) (hH_mom k)
  set L := kroneckerId (X := X) (lapMatrix A)
  have hD_bn (k : ℕ) (ω : Ω) (z : NodeSpace V X) : 0 ≤ ⟪algDriftOp A a b H k ω z, z⟫_ℝ ∧
      ‖algDriftOp A a b H k ω z‖ ≤ (a k * U k ω + b k * ‖L‖) * ‖z‖ := by
    rw [algDriftOp_apply, add_apply, smul_apply, smul_apply]; refine ⟨?_, ?_⟩
    · rw [comp_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        adjoint_inner_left, real_inner_self_eq_norm_sq]
      exact add_nonneg (mul_nonneg (ha_pos k).le (sq_nonneg _)) (mul_nonneg (hb_pos k).le
        (by simpa [reApplyInnerSelf_apply] using (isPositive_kroneckerId_lapMatrix hA).2 z))
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (ha_pos k).le,
        Real.norm_of_nonneg (hb_pos k).le, add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_opNorm _ z) (ha_pos k).le)
        (mul_le_mul_of_nonneg_left (le_opNorm _ z) (hb_pos k).le)
  let cBlk : ℕ → ℝ := fun j ↦ (M : ℝ) ^ 2 * (2 * ρ ^ 2 * a j ^ 2 + 2 * ‖L‖ ^ 2 * b j ^ 2)
  let Fj : ℕ → Ω → ℝ := fun j ω ↦ (1 + 2 * (M : ℝ) ^ 2 * ‖L‖ ^ 2 * b j ^ 2) +
    (2 * (M : ℝ) * a j ^ 2) * ∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), U r ω ^ 2
  let Dblk : ℕ → Ω → NodeSpace V X →L[ℝ] NodeSpace V X :=
    fun j ω ↦ ∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), algDriftOp A a b H r ω
  have hcard (j : ℕ) : ((Finset.Ico (j * M) ((j + 1) * M)).card : ℝ) = M := by
    rw [Nat.card_Ico, Nat.succ_mul, Nat.add_sub_cancel_left]
  have hFj := fun j ↦ condExp_const_add_mul_sum_le (prevSigma_le_ambient ℱ (j * M))
    (Finset.Ico (j * M) ((j + 1) * M))
    (fun r hr ↦ ⟨prevSigma_mono ℱ (Finset.mem_Ico.mp hr).1, prevSigma_le_ambient ℱ r⟩)
    (1 + 2 * (M : ℝ) ^ 2 * ‖L‖ ^ 2 * b j ^ 2) (2 * (M : ℝ) * a j ^ 2) (by positivity)
    (fun r _ ↦ (hU2 r).1) (fun r _ ↦ (hU2 r).2)
  have hD_adap (j : ℕ) (u : NodeSpace V X) :
      InL0Sub P (prevSigma ℱ ((j + 1) * M)) (fun ω ↦ Dblk j ω u) := by
    refine inL0Sub_iff.mpr ⟨prevSigma_le_ambient ℱ ((j + 1) * M), ?_⟩
    rw [show (fun ω ↦ Dblk j ω u) =
      ∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), fun ω ↦ algDriftOp A a b H r ω u by
        ext ω; simp [Dblk, sum_apply]]
    exact Finset.aestronglyMeasurable_sum _ fun r hr ↦ (inL0Sub_iff.mp (inL0Sub_mono
      (by rw [← prevSigma_succ]; exact prevSigma_mono ℱ (Finset.mem_Ico.mp hr).2)
      (prevSigma_le_ambient ℱ ((j + 1) * M)) (hH_adap r u))).2
  have hD_sq (j : ℕ) (ω : Ω) (z : NodeSpace V X) :
      ‖(ContinuousLinearMap.id ℝ (NodeSpace V X) - Dblk j ω) z‖ ^ 2 ≤ Fj j ω * ‖z‖ ^ 2 := by
    change ‖z - Dblk j ω z‖ ^ 2 ≤ _; rw [norm_sub_sq_real, real_inner_comm _ z]
    have hpos : 0 ≤ ⟪Dblk j ω z, z⟫_ℝ := by
      dsimp [Dblk]; rw [sum_apply, sum_inner]; exact Finset.sum_nonneg fun r _ ↦ (hD_bn r ω z).1
    have hnorm : ‖Dblk j ω z‖ ≤
        (∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), (a r * U r ω + b r * ‖L‖)) * ‖z‖ := by
      dsimp [Dblk]; rw [sum_apply, Finset.sum_mul]; exact (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun r _ ↦ (hD_bn r ω z).2)
    have hsum_le : (∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), (a r * U r ω + b r * ‖L‖)) ^ 2 ≤
        2 * (M : ℝ) ^ 2 * ‖L‖ ^ 2 * b j ^ 2 +
          (2 * (M : ℝ) * a j ^ 2) * ∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), U r ω ^ 2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico (j * M) ((j + 1) * M))
        (f := fun r ↦ a r * U r ω + b r * ‖L‖)
      rw [hcard j] at hcs
      refine hcs.trans (le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        (g := fun r ↦ 2 * a j ^ 2 * U r ω ^ 2 + 2 * ‖L‖ ^ 2 * b j ^ 2) fun r hr ↦ ?_)
        (Nat.cast_nonneg M)) ?_)
      · have hjr : j ≤ r := (Nat.le_mul_of_pos_right j hM).trans (Finset.mem_Ico.mp hr).1
        have ha_le : a r ^ 2 ≤ a j ^ 2 := pow_le_pow_left₀ (ha_pos r).le (ha_anti hjr) 2
        have hb_le : b r ^ 2 ≤ b j ^ 2 := pow_le_pow_left₀ (hb_pos r).le (hb_anti hjr) 2
        nlinarith [sq_nonneg (a r * U r ω - b r * ‖L‖), sq_nonneg (U r ω), sq_nonneg ‖L‖]
      · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard j, ← Finset.mul_sum]
        ring_nf; exact le_rfl
    have hsq : ‖Dblk j ω z‖ ^ 2 ≤ (2 * (M : ℝ) ^ 2 * ‖L‖ ^ 2 * b j ^ 2 +
        (2 * (M : ℝ) * a j ^ 2) * ∑ r ∈ Finset.Ico (j * M) ((j + 1) * M), U r ω ^ 2) * ‖z‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
        (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _))
    dsimp [Fj]; linarith
  exact ⟨Real.exp (∑' j, cBlk j), Real.exp_pos _, fun s t x hx_sub hx_lp ↦
    opProdIco_drift_condExp_le (fun j ↦ prevSigma_le_ambient ℱ (j * M))
      (fun _ _ hij ↦ prevSigma_mono ℱ (Nat.mul_le_mul_right M hij)) hD_adap
      (fun j ↦ show 0 ≤ cBlk j by positivity)
      (((ha_sum.mul_left (2 * ρ ^ 2)).add (hb_sum.mul_left (2 * ‖L‖ ^ 2))).mul_left ((M : ℝ) ^ 2))
      (fun j ω ↦ add_nonneg (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (fun j ↦ (hFj j).1) (fun j ↦ by
        filter_upwards [(hFj j).2] with ω hle; exact hle.trans_eq (by rw [hcard j]; ring))
      hD_sq s t hx_sub hx_lp⟩

/-- Lemma D.7 (, `ZLCL-arXiv-2026-3-30.tex` L3591–3605): uniform conditional
second-moment bounds for block-aligned and short-horizon products. -/
theorem lemma1_condExp_bounds {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j}
    (hH_adap : ∀ k (u : NodeSpace V X), InL0Sub P (ℱ k) (fun ω ↦ algDriftOp A a b H k ω u))
    {h : ℕ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 < ρ)
    (hH_int : ∀ k, Integrable
      (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ (2 ^ max h 2)) P)
    (hH_mom : ∀ k, (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H k j ω').adjoint ∘L
      diagOp fun j ↦ H k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱ k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ) :
    (∃ d₁ > (0 : ℝ), ∀ (n m : ℕ) (x : Ω → NodeSpace V X),
      InL0Sub P (prevSigma ℱ (n * h)) x → MemLp x 2 P →
        MemLp (fun ω ↦ opProdIco
          (fun k ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω)
          (n * h) (m * h) (x ω)) 2 P ∧
        P[fun ω ↦ ‖opProdIco
          (fun k ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω)
          (n * h) (m * h) (x ω)‖ ^ 2 | prevSigma ℱ (n * h)] ≤ᵐ[P] fun ω ↦ d₁ * ‖x ω‖ ^ 2) ∧
    (∃ d₂ > (0 : ℝ), ∀ (n m : ℕ), m ≤ n + h → ∀ (x : Ω → NodeSpace V X),
      InL0Sub P (prevSigma ℱ n) x → MemLp x 2 P →
        MemLp (fun ω ↦ opProd
          (fun k ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω)
          m n (x ω)) 2 P ∧
        P[fun ω ↦ ‖opProd
          (fun k ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) - algDriftOp A a b H k ω)
          m n (x ω)‖ ^ 2 | prevSigma ℱ n] ≤ᵐ[P] fun ω ↦ d₂ * ‖x ω‖ ^ 2) := by
  obtain ⟨d, hd, hgen⟩ := block_drift_condExp_bound hA hc1 hc2 hH_adap hh hρ hH_int hH_mom 1 one_pos
  have heq (j : ℕ) (ω : Ω) :
      ∑ r ∈ Finset.Ico (j * 1) ((j + 1) * 1), algDriftOp A a b H r ω =
        algDriftOp A a b H j ω := by
    rw [mul_one, mul_one, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty,
      zero_add]
  simp_rw [heq, mul_one] at hgen
  exact ⟨⟨d, hd, fun n m x hx_sub hx_lp ↦ hgen (n * h) (m * h) x hx_sub hx_lp⟩,
    ⟨d, hd, fun n m _ x hx_sub hx_lp ↦ by
      simpa only [opProd_def] using hgen n (m + 1) x hx_sub hx_lp⟩⟩

/-- Lemma D.8 (, `ZLCL-arXiv-2026-3-30.tex` L3660–3671): uniform second-moment
bound for block-summed products `∏_{j=i+1}^k (I - ∑_{s=jh}^{(j+1)h-1} D(s)) y`. -/
theorem hhhlemma_block_bound {Ω V X : Type*} [Fintype V] {mΩ : MeasurableSpace Ω}
    {Y : V → Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℝ (Y j)] [∀ j, CompleteSpace (Y j)]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {A : Matrix V V ℝ} (hA : IsWeightedAdjMatrix A) {a b : ℕ → ℝ} (hc1 : Condition1 a b)
    (hc2 : Condition2 a b) {H : ℕ → ∀ j : V, Ω → X →L[ℝ] Y j}
    (hH_adap : ∀ k (u : NodeSpace V X), InL0Sub P (ℱ k) (fun ω ↦ algDriftOp A a b H k ω u))
    {h : ℕ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 < ρ)
    (hH_int : ∀ k, Integrable
      (fun ω ↦ ‖(diagOp fun j ↦ H k j ω).adjoint ∘L diagOp fun j ↦ H k j ω‖ ^ (2 ^ max h 2)) P)
    (hH_mom : ∀ k, (fun ω ↦ (P[fun ω' ↦ ‖(diagOp fun j ↦ H k j ω').adjoint ∘L
      diagOp fun j ↦ H k j ω'‖ ^ (2 ^ max h 2) | prevSigma ℱ k] ω) ^
        ((1 : ℝ) / (2 ^ max h 2 : ℕ))) ≤ᵐ[P] fun _ ↦ ρ) :
    ∃ d₃ > (0 : ℝ), ∀ (i k : ℕ) (y : Ω → NodeSpace V X),
      InL0Sub P (prevSigma ℱ ((i + 1) * h)) y → MemLp y 2 P →
        MemLp (fun ω ↦ opProd
          (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
            ∑ s ∈ Finset.Ico (j * h) ((j + 1) * h), algDriftOp A a b H s ω)
          k (i + 1) (y ω)) 2 P ∧
        (∫ ω, ‖opProd
          (fun j ↦ ContinuousLinearMap.id ℝ (NodeSpace V X) -
            ∑ s ∈ Finset.Ico (j * h) ((j + 1) * h), algDriftOp A a b H s ω)
          k (i + 1) (y ω)‖ ^ 2 ∂P) ≤ d₃ * ∫ ω, ‖y ω‖ ^ 2 ∂P := by
  obtain ⟨d₃, hd₃, hgen⟩ := block_drift_condExp_bound hA hc1 hc2 hH_adap hh hρ hH_int hH_mom h hh
  refine ⟨d₃, hd₃, fun i k y hy_sub hy_lp ↦ ?_⟩
  obtain ⟨hlp, hcond⟩ := hgen (i + 1) (k + 1) y hy_sub hy_lp
  refine ⟨by simpa only [opProd_def] using hlp, ?_⟩
  have hy_sq_int := (memLp_two_iff_integrable_sq_norm hy_lp.aestronglyMeasurable).mp hy_lp
  simp_rw [opProd_def]
  rw [← integral_condExp (prevSigma_le_ambient ℱ ((i + 1) * h)), ← integral_const_mul]
  exact integral_mono_ae integrable_condExp (hy_sq_int.const_mul _) hcond

end Papers.arxiv_2303_11789
