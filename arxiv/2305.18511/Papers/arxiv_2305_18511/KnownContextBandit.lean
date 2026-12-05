module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.SelfNormalized.RidgeEllipsoid
public import Papers.arxiv_2305_18511.PrimalDual
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.BigOperators.Fin

/-!
# Contextual Bandits with Budgeted Information Reveal: Algorithm 2 & Ridge Concentration

This module formalizes the closed-form UCB ellipsoid optimizer, the online trajectory and
filtration adaptedness of Algorithm 2 (`alg:learning-reward`), the self-normalized ridge
concentration bound (Proposition D.2, `prop:concentration`), and the sublinear threshold sum rate
(Remark D.1, `remark:regret`), under standard Lean axioms.

## Main declarations
- `ellipsoid`, `ucbIndex`, `ucbBestAction`, `ucbBestTheta`, `ucbBestPair`: confidence ellipsoid,
  UCB index, deterministic exact maximizer, measurability, and diameter bounds.
- `alg3Radius`, `alg3Gamma`, `alg3Prefix`, `alg3TildeV`, `alg3TildeThetaBar`, `alg3TildeRadius`,
  `alg3HatV`, `alg3HatThetaBar`, `alg3HatRadius`, `alg3TildePair`, `alg3HatPair`,
  `alg3TildePrimePair`, `alg3PDStep`, `alg3RevealProb`, `alg3BetaFinal`, `alg3Action`,
  `alg3FullCovariates`, `alg3FullResponses`: Algorithm 2 trajectory, filtration measurability,
  and primal-dual feasibility invariants.
- `alg3_ridge_concentration`, `alg3_ridge_concentration_bounded`: Proposition D.2
  (`prop:concentration`).
- `sum_inv_sqrt_le`, `sum_beta_sqrt_le`: Remark D.1 (`remark:regret`) threshold sum bounds.

## Source correspondence
- Compiled source `arXiv:2305.18511v1`:
- Section 3 (`sec:auxiliary`) & Section 4 (`UCB.tex`), Algorithm 2 (`alg:learning-reward`),
  invoking Algorithm 1 (`alg:primal-dual-step-constraint`).
- Appendix D (`proofs.tex`), Proposition D.2 (`prop:concentration`) and Remark D.1
  (`remark:regret`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2305_18511

open Filter MeasureTheory Set
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

/-! ### 1. Confidence Ellipsoid and Exact UCB Optimizer -/

section EllipsoidUCB

/-- Confidence ellipsoid `{θ | quadNorm V (θ - thetaBar) ≤ r}` centered at `thetaBar`. -/
def ellipsoid {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (thetaBar : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {θ | Matrix.quadNorm V (θ - thetaBar) ≤ r}

theorem ellipsoid_def {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (thetaBar : EuclideanSpace ℝ (Fin d))
    (r : ℝ) : ellipsoid V thetaBar r = {θ | Matrix.quadNorm V (θ - thetaBar) ≤ r} := by rfl

@[simp]
theorem mem_ellipsoid_iff {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    {thetaBar θ : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    θ ∈ ellipsoid V thetaBar r ↔ Matrix.quadNorm V (θ - thetaBar) ≤ r := by rfl

/-- UCB index `⟪v a, thetaBar⟫ + r * ‖v a‖_{V⁻¹}` for action `a`. -/
noncomputable def ucbIndex {A d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d))
    (a : Fin A) : ℝ :=
  inner ℝ (v a) thetaBar + r * Matrix.quadNorm V⁻¹ (v a)

theorem ucbIndex_def {A d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d))
    (a : Fin A) :
    ucbIndex V thetaBar r v a = inner ℝ (v a) thetaBar + r * Matrix.quadNorm V⁻¹ (v a) := by rfl

/-- Deterministic action maximizing `ucbIndex V thetaBar r v` via `Fin.foldl`. -/
noncomputable def ucbBestAction {A d : ℕ} [NeZero A] (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d)) :
    Fin A :=
  let := Classical.propDecidable
  Fin.foldl A
    (fun best a ↦ if ucbIndex V thetaBar r v best < ucbIndex V thetaBar r v a then a else best)
    0

theorem ucbBestAction_def {A d : ℕ} [NeZero A] (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d)) :
    ucbBestAction V thetaBar r v =
      let := Classical.propDecidable
      Fin.foldl A (fun best a ↦
        if ucbIndex V thetaBar r v best < ucbIndex V thetaBar r v a then a else best) 0 := by
  rfl

private theorem fin_foldl_induction {α : Type*} {n : ℕ} (f : α → Fin n → α) (init : α)
    (P : ℕ → α → Prop) (h0 : P 0 init)
    (hstep : ∀ acc (i : Fin n), P i.1 acc → P (i.1 + 1) (f acc i)) :
    P n (Fin.foldl n f init) := by
  induction n generalizing init with
  | zero => simpa using h0
  | succ n ih =>
    rw [Fin.foldl_succ_last]
    exact hstep _ (Fin.last n)
      (ih (fun a i ↦ f a i.castSucc) init h0 fun acc i h ↦ hstep acc i.castSucc h)

/-- Optimality of `ucbBestAction`: `ucbIndex V thetaBar r v a ≤ ucbIndex ... (ucbBestAction ...)`.
-/
theorem le_ucbIndex_ucbBestAction {A d : ℕ} [NeZero A] (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d))
    (a : Fin A) :
    ucbIndex V thetaBar r v a ≤ ucbIndex V thetaBar r v (ucbBestAction V thetaBar r v) := by
  classical
  let f : Fin A → ℝ := ucbIndex V thetaBar r v
  rw [ucbBestAction_def]
  refine fin_foldl_induction (fun best (x : Fin A) ↦ if f best < f x then x else best) 0
    (fun i acc ↦ ∀ j : Fin A, j.1 < i → f j ≤ f acc)
    (fun j hj ↦ absurd hj (Nat.not_lt_zero _)) (fun acc i ih j hj ↦ ?_) a a.isLt
  have h1 : f acc ≤ f (if f acc < f i then i else acc) := by
    split_ifs with h <;> [exact h.le; exact le_rfl]
  have h2 : f i ≤ f (if f acc < f i then i else acc) := by
    split_ifs with h <;> [exact le_rfl; exact not_lt.mp h]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
  · exact (ih j hjlt).trans h1
  · rw [Fin.ext hjeq]; exact h2

/-- Closed-form maximizer `θ` in `ellipsoid V thetaBar r` along direction `v`. -/
noncomputable def ucbBestTheta {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar v : EuclideanSpace ℝ (Fin d)) (r : ℝ) : EuclideanSpace ℝ (Fin d) :=
  thetaBar + if Matrix.quadNorm V⁻¹ v = 0 then 0
    else (r / Matrix.quadNorm V⁻¹ v) • WithLp.toLp 2 (V⁻¹ *ᵥ v.ofLp)

theorem ucbBestTheta_def {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ucbBestTheta V thetaBar v r = thetaBar + if Matrix.quadNorm V⁻¹ v = 0 then 0
      else (r / Matrix.quadNorm V⁻¹ v) • WithLp.toLp 2 (V⁻¹ *ᵥ v.ofLp) := by rfl

private theorem quadNorm_inv_mulVec_eq {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.quadNorm V (WithLp.toLp 2 (V⁻¹ *ᵥ v.ofLp)) = Matrix.quadNorm V⁻¹ v ∧
      inner ℝ v (WithLp.toLp 2 (V⁻¹ *ᵥ v.ofLp)) = Matrix.quadNormSq V⁻¹ v := by
  let _ := hV.isUnit.invertible
  refine ⟨?_, ?_⟩
  · rw [Matrix.quadNorm_def, Matrix.quadNorm_def]; congr 1
    simp only [Matrix.quadNormSq_def, Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible,
      Matrix.one_mulVec]
    exact dotProduct_comm _ _
  · rw [Matrix.quadNormSq_def]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Membership of the closed-form maximizer `ucbBestTheta` in `ellipsoid V thetaBar r`. -/
theorem ucbBestTheta_mem {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (thetaBar v : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ucbBestTheta V thetaBar v r ∈ ellipsoid V thetaBar r := by
  rw [mem_ellipsoid_iff, ucbBestTheta_def, add_sub_cancel_left]
  split_ifs with hq
  · simpa using hr
  · have hq_pos : 0 < Matrix.quadNorm V⁻¹ v :=
      lt_of_le_of_ne (Matrix.quadNorm_nonneg V⁻¹ v) (Ne.symm hq)
    rw [Matrix.quadNorm_smul_right, (quadNorm_inv_mulVec_eq hV v).1,
      abs_of_nonneg (div_nonneg hr hq_pos.le), div_mul_cancel₀ _ hq]

/-- Exact value of `⟪v, ucbBestTheta V thetaBar v r⟫`. -/
theorem inner_ucbBestTheta_eq {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (thetaBar v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    inner ℝ v (ucbBestTheta V thetaBar v r) = inner ℝ v thetaBar + r * Matrix.quadNorm V⁻¹ v := by
  rw [ucbBestTheta_def]
  split_ifs with hq
  · have hv0 : v = 0 := by
      by_contra hne
      have hpos := Matrix.quadNormSq_pos_of_posDef hV.inv hne
      rw [Matrix.quadNorm_def,
        Real.sqrt_eq_zero (Matrix.quadNormSq_nonneg_of_posSemidef hV.inv.posSemidef v)] at hq
      linarith
    simp [hv0]
  · rw [inner_add_right, inner_smul_right, (quadNorm_inv_mulVec_eq hV v).2,
      ← Matrix.sq_quadNorm_of_posSemidef hV.inv.posSemidef v]
    field_simp [hq]

/-- Joint UCB optimizer `(aBest, θBest)` over `Fin A × ellipsoid V thetaBar r`. -/
noncomputable def ucbBestPair {A d : ℕ} [NeZero A] (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d)) :
    Fin A × EuclideanSpace ℝ (Fin d) :=
  let aBest := ucbBestAction V thetaBar r v
  (aBest, ucbBestTheta V thetaBar (v aBest) r)

theorem ucbBestPair_def {A d : ℕ} [NeZero A] (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d)) :
    ucbBestPair V thetaBar r v =
      (ucbBestAction V thetaBar r v,
        ucbBestTheta V thetaBar (v (ucbBestAction V thetaBar r v)) r) := by rfl

@[simp]
theorem ucbBestPair_fst {A d : ℕ} [NeZero A] (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d)) :
    (ucbBestPair V thetaBar r v).1 = ucbBestAction V thetaBar r v := by rfl

@[simp]
theorem ucbBestPair_snd {A d : ℕ} [NeZero A] (V : Matrix (Fin d) (Fin d) ℝ)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d)) :
    (ucbBestPair V thetaBar r v).2 =
      ucbBestTheta V thetaBar (v (ucbBestAction V thetaBar r v)) r := by rfl

/-- The parameter component `(ucbBestPair V thetaBar r v).2` belongs to `ellipsoid`. -/
theorem ucbBestPair_mem {A d : ℕ} [NeZero A] {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (thetaBar : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (v : Fin A → EuclideanSpace ℝ (Fin d)) :
    (ucbBestPair V thetaBar r v).2 ∈ ellipsoid V thetaBar r :=
  ucbBestTheta_mem hV thetaBar _ hr

/-- Optimality of `ucbBestPair` over all `(a, θ) ∈ Fin A × ellipsoid V thetaBar r`. -/
theorem ucbBestPair_isMax {A d : ℕ} [NeZero A] {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef)
    (thetaBar : EuclideanSpace ℝ (Fin d)) (r : ℝ) (v : Fin A → EuclideanSpace ℝ (Fin d))
    (a : Fin A) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ ellipsoid V thetaBar r) :
    inner ℝ (v a) θ ≤
      inner ℝ (v (ucbBestPair V thetaBar r v).1) (ucbBestPair V thetaBar r v).2 := by
  have hcs := Matrix.inner_le_quadNorm_mul_quadNorm_inv hV (θ - thetaBar) (v a)
  have hsplit : inner ℝ (v a) θ = inner ℝ (v a) thetaBar + inner ℝ (θ - thetaBar) (v a) := by
    rw [real_inner_comm (v a) (θ - thetaBar), ← inner_add_right]; congr 1; abel
  have hle_idx : inner ℝ (v a) θ ≤ ucbIndex V thetaBar r v a := by
    rw [hsplit, ucbIndex_def]
    linarith [(le_abs_self _).trans (hcs.trans (mul_le_mul_of_nonneg_right
      (mem_ellipsoid_iff.mp hθ) (Matrix.quadNorm_nonneg V⁻¹ (v a))))]
  rw [ucbBestPair_fst, ucbBestPair_snd, inner_ucbBestTheta_eq hV, ← ucbIndex_def]
  exact hle_idx.trans (le_ucbIndex_ucbBestAction V thetaBar r v a)

private theorem fin_foldl_fun_apply {α Ω : Type*} (n : ℕ) (f : Ω → α → Fin n → α)
    (init : Ω → α) (ω : Ω) :
    Fin.foldl n (f ω) (init ω) = Fin.foldl n (fun g i ω' ↦ f ω' (g ω') i) init ω := by
  induction n generalizing init with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]; congr 1
    exact ih (fun ω a i ↦ f ω a i.castSucc) init

private theorem measurable_euclid_apply {d : ℕ} (i : Fin d) :
    Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private theorem measurable_inner_pair {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ inner ℝ p.1 p.2) :=
  (continuous_fst.inner continuous_snd : Continuous
    fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ inner ℝ p.1 p.2).measurable

private theorem measurable_det_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) :
    Measurable[m] (fun ω ↦ (A ω).det) := by
  rw [show (fun ω ↦ (A ω).det) = fun ω ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A ω (σ i) i from
    funext fun ω ↦ Matrix.det_apply' (A ω)]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i)

private theorem measurable_matrix_inv_entry {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} (hV : Measurable[m] V) (i j : Fin d) :
    Measurable[m] (fun ω ↦ (V ω)⁻¹ i j) := by
  have hVe : ∀ r c : Fin d, Measurable[m] (fun ω ↦ V ω r c) := fun r c ↦
    (@Matrix.measurable_apply (Fin d) (Fin d) ℝ _ r c).comp hV
  have hadj : Measurable[m] (fun ω ↦ (V ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_det_of_entries fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [measurable_const]
    · simpa [Matrix.updateRow_ne hr] using hVe r c
  rw [show (fun ω ↦ (V ω)⁻¹ i j) = fun ω ↦ (V ω).det⁻¹ * (V ω).adjugate i j from by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact (measurable_det_of_entries hVe).inv.mul hadj

private theorem measurable_quadNorm_inv {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable[m] V) (hw : Measurable[m] w) :
    Measurable[m] (fun ω ↦ Matrix.quadNorm (V ω)⁻¹ (w ω)) := by
  simp only [Matrix.quadNorm_def, Matrix.quadNormSq_def, dotProduct, Matrix.mulVec]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_euclid_apply i).comp hw).mul ?_).sqrt
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_matrix_inv_entry hV i j).mul ((measurable_euclid_apply j).comp hw)

private theorem measurable_eval_fin {Ω : Type*} {m : MeasurableSpace Ω} {A : ℕ}
    {f : Fin A → Ω → ℝ} (hf : ∀ a, Measurable[m] (f a))
    {idx : Ω → Fin A} (hidx : Measurable[m] idx) : Measurable[m] (fun ω ↦ f (idx ω) ω) := by
  rw [show (fun ω ↦ f (idx ω) ω) = fun ω ↦ ∑ a : Fin A, if idx ω = a then f a ω else 0 from by
    ext ω; simp]
  exact Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite (hidx (measurableSet_singleton a)) (hf a) measurable_const

/-- Joint `m`-measurability of both components of `ucbBestPair` from `m`-measurable inputs. -/
theorem measurable_ucbBestPair {Ω : Type*} {m : MeasurableSpace Ω} {A d : ℕ} [NeZero A]
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} {thetaBar : Ω → EuclideanSpace ℝ (Fin d)}
    {r : Ω → ℝ} {v : Ω → Fin A → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable[m] V) (hthetaBar : Measurable[m] thetaBar) (hr : Measurable[m] r)
    (hv : ∀ a, Measurable[m] (fun ω ↦ v ω a)) :
    Measurable[m] (fun ω ↦ (ucbBestPair (V ω) (thetaBar ω) (r ω) (v ω)).1) ∧
      Measurable[m] (fun ω ↦ (ucbBestPair (V ω) (thetaBar ω) (r ω) (v ω)).2) := by
  have hidx : ∀ a : Fin A, Measurable[m] (fun ω ↦ ucbIndex (V ω) (thetaBar ω) (r ω) (v ω) a) :=
    fun a ↦ by
      simp only [ucbIndex_def]
      exact (measurable_inner_pair.comp ((hv a).prodMk hthetaBar)).add
        (hr.mul (measurable_quadNorm_inv hV (hv a)))
  have haBest : Measurable[m] (fun ω ↦ ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω)) := by
    classical
    simp_rw [ucbBestAction_def]
    rw [show (fun ω ↦ Fin.foldl A (fun best a ↦
        if ucbIndex (V ω) (thetaBar ω) (r ω) (v ω) best <
          ucbIndex (V ω) (thetaBar ω) (r ω) (v ω) a then a else best) 0) =
      fun ω ↦ Fin.foldl A (fun g a ω' ↦
        if ucbIndex (V ω') (thetaBar ω') (r ω') (v ω') (g ω') <
          ucbIndex (V ω') (thetaBar ω') (r ω') (v ω') a then a else g ω') (fun _ ↦ 0) ω from
      funext fun ω ↦ fin_foldl_fun_apply A (fun ω' best a ↦
        if ucbIndex (V ω') (thetaBar ω') (r ω') (v ω') best <
          ucbIndex (V ω') (thetaBar ω') (r ω') (v ω') a then a else best) (fun _ ↦ 0) ω]
    refine fin_foldl_induction _ (fun _ ↦ (0 : Fin A)) (fun _ acc ↦ Measurable[m] acc)
      measurable_const fun acc a ih ↦ Measurable.ite
        (measurableSet_lt (measurable_eval_fin hidx ih) (hidx a)) measurable_const ih
  have hvBest : Measurable[m]
      (fun ω ↦ v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω))) :=
    (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      measurable_eval_fin (fun a ↦ (measurable_euclid_apply i).comp (hv a)) haBest)
  have hθBest : Measurable[m]
      (fun ω ↦ ucbBestTheta (V ω) (thetaBar ω)
        (v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω))) (r ω)) := by
    have hq := measurable_quadNorm_inv hV hvBest
    have hinv : Measurable[m] (fun ω ↦ (WithLp.toLp 2 ((V ω)⁻¹ *ᵥ
        (v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω))).ofLp) :
        EuclideanSpace ℝ (Fin d))) := by
      refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_matrix_inv_entry hV i j).mul ((measurable_euclid_apply j).comp hvBest)
    have hcoeff : Measurable[m] (fun ω ↦
        if Matrix.quadNorm (V ω)⁻¹ (v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω))) = 0
        then 0 else r ω / Matrix.quadNorm (V ω)⁻¹
          (v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω)))) :=
      Measurable.ite (hq (measurableSet_singleton 0)) measurable_const (hr.div hq)
    have hrew : (fun ω ↦ ucbBestTheta (V ω) (thetaBar ω)
        (v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω))) (r ω)) =
      fun ω ↦ thetaBar ω +
        (if Matrix.quadNorm (V ω)⁻¹ (v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω))) = 0
         then 0 else r ω / Matrix.quadNorm (V ω)⁻¹
           (v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω)))) •
          WithLp.toLp 2 ((V ω)⁻¹ *ᵥ
            (v ω (ucbBestAction (V ω) (thetaBar ω) (r ω) (v ω))).ofLp) := by
      ext ω i; simp only [ucbBestTheta_def]; split_ifs <;> simp
    rw [hrew]
    exact hthetaBar.add (hcoeff.smul hinv)
  exact ⟨haBest, hθBest⟩

/-- Euclidean diameter bound `‖θ₁ - θ₂‖ ≤ 2 * r * W` on `ellipsoid (ridgeDesign (1/W^2) x t)`. -/
theorem norm_sub_le_two_mul_r_mul_W {d : ℕ} {W r : ℝ} (hW : 0 < W)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) {thetaBar θ₁ θ₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : θ₁ ∈ ellipsoid (Matrix.ridgeDesign (1 / W ^ 2) x t) thetaBar r)
    (h2 : θ₂ ∈ ellipsoid (Matrix.ridgeDesign (1 / W ^ 2) x t) thetaBar r) :
    ‖θ₁ - θ₂‖ ≤ 2 * r * W := by
  have hlam : 0 < 1 / W ^ 2 := by positivity
  have hV := Matrix.posDef_ridgeDesign hlam x t
  have hsqrt := Matrix.sqrt_lam_mul_norm_le_quadNorm_ridgeDesign hlam.le x t (θ₁ - θ₂)
  rw [show Real.sqrt (1 / W ^ 2) = W⁻¹ by rw [one_div, Real.sqrt_inv, Real.sqrt_sq hW.le]] at hsqrt
  have htri : Matrix.quadNorm (Matrix.ridgeDesign (1 / W ^ 2) x t) (θ₁ - θ₂) ≤ 2 * r := by
    rw [show θ₁ - θ₂ = (θ₁ - thetaBar) - (θ₂ - thetaBar) from by abel]
    exact (Matrix.quadNorm_sub_le_of_posDef hV (θ₁ - thetaBar) (θ₂ - thetaBar)).trans
      (by linarith [mem_ellipsoid_iff.mp h1, mem_ellipsoid_iff.mp h2])
  calc ‖θ₁ - θ₂‖ = W * (W⁻¹ * ‖θ₁ - θ₂‖) := by field_simp [hW.ne']
    _ ≤ W * (2 * r) := mul_le_mul_of_nonneg_left (hsqrt.trans htri) hW.le
    _ = 2 * r * W := by ring

/-- Euclidean norm bound `‖θ‖ ≤ (1 + 2 * r) * W` when `‖θ_*‖ ≤ W` and both lie in the ellipsoid.
-/
theorem norm_le_one_add_two_mul_r_mul_W {d : ℕ} {W r : ℝ} (hW : 0 < W)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) {thetaBar θStar θ : EuclideanSpace ℝ (Fin d)}
    (hθStar_norm : ‖θStar‖ ≤ W)
    (h1 : θStar ∈ ellipsoid (Matrix.ridgeDesign (1 / W ^ 2) x t) thetaBar r)
    (h2 : θ ∈ ellipsoid (Matrix.ridgeDesign (1 / W ^ 2) x t) thetaBar r) :
    ‖θ‖ ≤ (1 + 2 * r) * W := by
  calc ‖θ‖ = ‖θStar + (θ - θStar)‖ := by congr 1; abel
    _ ≤ ‖θStar‖ + ‖θ - θStar‖ := norm_add_le _ _
    _ ≤ W + 2 * r * W := add_le_add hθStar_norm (norm_sub_le_two_mul_r_mul_W hW x t h2 h1)
    _ = (1 + 2 * r) * W := by ring

end EllipsoidUCB

/-! ### 2. Algorithm 2 Online Trajectory, Measurability, and Invariants -/

section Algorithm3

/-- Confidence ellipsoid radius `1 + √(2 log(1/δ) + log(det V / λ^d))`. -/
noncomputable def alg3Radius (d : ℕ) (lam δ : ℝ) (V : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  1 + Real.sqrt (2 * Real.log (1 / δ) + Real.log (V.det / lam ^ d))

theorem alg3Radius_def (d : ℕ) (lam δ : ℝ) (V : Matrix (Fin d) (Fin d) ℝ) :
    alg3Radius d lam δ V = 1 + Real.sqrt (2 * Real.log (1 / δ) + Real.log (V.det / lam ^ d)) :=
  by rfl

theorem one_le_alg3Radius (d : ℕ) (lam δ : ℝ) (V : Matrix (Fin d) (Fin d) ℝ) :
    1 ≤ alg3Radius d lam δ V := by
  rw [alg3Radius_def]
  linarith [Real.sqrt_nonneg (2 * Real.log (1 / δ) + Real.log (V.det / lam ^ d))]

/-- Uniform bounded-covariate width `γ = 1 + √(2 log(1/δ) + d log(1 + T W^2 L^2 / d))`. -/
noncomputable def alg3Gamma (d T : ℕ) (W L δ : ℝ) : ℝ :=
  1 + Real.sqrt (2 * Real.log (1 / δ) + (d : ℝ) * Real.log (1 + (T : ℝ) * W ^ 2 * L ^ 2 / d))

theorem alg3Gamma_def (d T : ℕ) (W L δ : ℝ) :
    alg3Gamma d T W L δ = 1 + Real.sqrt
      (2 * Real.log (1 / δ) + (d : ℝ) * Real.log (1 + (T : ℝ) * W ^ 2 * L ^ 2 / d)) := by rfl

theorem one_le_alg3Gamma (d T : ℕ) (W L δ : ℝ) : 1 ≤ alg3Gamma d T W L δ := by
  rw [alg3Gamma_def]
  linarith [Real.sqrt_nonneg
    (2 * Real.log (1 / δ) + (d : ℝ) * Real.log (1 + (T : ℝ) * W ^ 2 * L ^ 2 / d))]

/-- Monotonicity `alg3Radius ≤ alg3Gamma` for `n ≤ T` and covariates of norm at most `L`. -/
theorem alg3Radius_le_alg3Gamma {d n T : ℕ} [NeZero d] {W L δ : ℝ} (hW : 0 < W)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (hnT : n ≤ T) (hx : ∀ k < n, ‖x k‖ ≤ L) :
    alg3Radius d (1 / W ^ 2) δ (Matrix.ridgeDesign (1 / W ^ 2) x n) ≤ alg3Gamma d T W L δ := by
  have hlam : 0 < 1 / W ^ 2 := by positivity
  have hlog_n := Matrix.log_det_ridgeDesign_div_pow_le_of_norm_le hlam x n hx
  simp only [Fintype.card_fin] at hlog_n
  have hW_ne : W ≠ 0 := hW.ne'
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hnum_le : (n : ℝ) * L ^ 2 ≤ (T : ℝ) * L ^ 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnT) (sq_nonneg L)
  have harg_le : 1 + (n : ℝ) * L ^ 2 / (1 / W ^ 2 * (d : ℝ)) ≤
      1 + (T : ℝ) * L ^ 2 / (1 / W ^ 2 * (d : ℝ)) :=
    add_le_add_right (div_le_div_of_nonneg_right hnum_le (by positivity)) 1
  have hlog := hlog_n.trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) harg_le) hd_pos.le)
  rw [show (T : ℝ) * L ^ 2 / (1 / W ^ 2 * (d : ℝ)) = (T : ℝ) * W ^ 2 * L ^ 2 / d by field_simp]
    at hlog
  rw [alg3Radius_def, alg3Gamma_def]
  exact add_le_add_right (Real.sqrt_le_sqrt (add_le_add_right hlog _)) 1

section TrajectoryDefs

variable {Ω : Type*} {K A d : ℕ} [NeZero A] (M : LinearContextualBandit K A d)
  (B W δ : ℝ) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ)

/-- Prefix state `(acts, pdState, lastRevealIdx)` produced by Algorithm 2 prior to round `t`. -/
noncomputable def alg3Prefix : ℕ → Ω → (ℕ → Fin A) × PrimalDualState × ℕ
  | 0, _ => (fun _ ↦ 0, ⟨0, 0⟩, 0)
  | t + 1, ω =>
    let prev := alg3Prefix t ω
    let lam := 1 / W ^ 2
    let x : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ M.phi (S k ω) (prev.1 k)
    let y : ℕ → ℝ := fun k ↦ inner ℝ M.thetaStar (x k) + η k ω
    let tildeV := Matrix.ridgeDesign lam x t
    let tildeTheta := Matrix.ridgeEstimator lam x y t
    let tildeR := alg3Radius d lam δ tildeV
    let hatV := Matrix.ridgeDesign lam x prev.2.2
    let hatTheta := Matrix.ridgeEstimator lam x y prev.2.2
    let hatR := alg3Radius d lam δ hatV
    let tildePair := ucbBestPair tildeV tildeTheta tildeR M.barPhi
    let hatPair := ucbBestPair hatV hatTheta hatR M.barPhi
    let tildePrimePair := ucbBestPair tildeV tildeTheta tildeR (M.phi (S t ω))
    let pdOut := primalDualLearnStep B (fun _ ↦ tildePair.1 = hatPair.1)
      (fun _ ↦ inner ℝ (M.phi (S t ω) tildePrimePair.1) tildePrimePair.2 -
        inner ℝ (M.barPhi tildePair.1) tildePair.2)
      (fun _ ↦ M.learnDiff tildePair.1 hatPair.1) beta0 t prev.2.1
    (Function.update prev.1 t (if O t ω = 1 then tildePrimePair.1 else hatPair.1),
      pdOut.1, if O t ω = 1 then t else prev.2.2)

@[simp] theorem alg3Prefix_zero (ω : Ω) :
    alg3Prefix M B W δ beta0 S O η 0 ω = (fun _ ↦ 0, ⟨0, 0⟩, 0) := by rfl

/-- Revealer ridge design matrix `Ṽ_t` at round `t`. -/
noncomputable def alg3TildeV (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.ridgeDesign (1 / W ^ 2)
    (fun k ↦ M.phi (S k ω) ((alg3Prefix M B W δ beta0 S O η t ω).1 k)) t

theorem alg3TildeV_def (t : ℕ) (ω : Ω) :
    alg3TildeV M B W δ beta0 S O η t ω = Matrix.ridgeDesign (1 / W ^ 2)
      (fun k ↦ M.phi (S k ω) ((alg3Prefix M B W δ beta0 S O η t ω).1 k)) t := by rfl

/-- Revealer ridge estimator `θ̄_t` at round `t`. -/
noncomputable def alg3TildeThetaBar (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let x := fun k ↦ M.phi (S k ω) ((alg3Prefix M B W δ beta0 S O η t ω).1 k)
  Matrix.ridgeEstimator (1 / W ^ 2) x (fun k ↦ inner ℝ M.thetaStar (x k) + η k ω) t

theorem alg3TildeThetaBar_def (t : ℕ) (ω : Ω) :
    alg3TildeThetaBar M B W δ beta0 S O η t ω =
      let x := fun k ↦ M.phi (S k ω) ((alg3Prefix M B W δ beta0 S O η t ω).1 k)
      Matrix.ridgeEstimator (1 / W ^ 2) x (fun k ↦ inner ℝ M.thetaStar (x k) + η k ω) t := by rfl

/-- Revealer confidence radius at round `t`. -/
noncomputable def alg3TildeRadius (t : ℕ) (ω : Ω) : ℝ :=
  alg3Radius d (1 / W ^ 2) δ (alg3TildeV M B W δ beta0 S O η t ω)

theorem alg3TildeRadius_def (t : ℕ) (ω : Ω) :
    alg3TildeRadius M B W δ beta0 S O η t ω =
      alg3Radius d (1 / W ^ 2) δ (alg3TildeV M B W δ beta0 S O η t ω) := by rfl

/-- Recommender ridge design matrix `V̂_t` at round `t`. -/
noncomputable def alg3HatV (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  let prev := alg3Prefix M B W δ beta0 S O η t ω
  Matrix.ridgeDesign (1 / W ^ 2) (fun k ↦ M.phi (S k ω) (prev.1 k)) prev.2.2

theorem alg3HatV_def (t : ℕ) (ω : Ω) :
    alg3HatV M B W δ beta0 S O η t ω =
      let prev := alg3Prefix M B W δ beta0 S O η t ω
      Matrix.ridgeDesign (1 / W ^ 2) (fun k ↦ M.phi (S k ω) (prev.1 k)) prev.2.2 := by rfl

/-- Recommender ridge estimator `θ̂_t` at round `t`. -/
noncomputable def alg3HatThetaBar (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let prev := alg3Prefix M B W δ beta0 S O η t ω
  let x := fun k ↦ M.phi (S k ω) (prev.1 k)
  Matrix.ridgeEstimator (1 / W ^ 2) x (fun k ↦ inner ℝ M.thetaStar (x k) + η k ω) prev.2.2

theorem alg3HatThetaBar_def (t : ℕ) (ω : Ω) :
    alg3HatThetaBar M B W δ beta0 S O η t ω =
      let prev := alg3Prefix M B W δ beta0 S O η t ω
      let x := fun k ↦ M.phi (S k ω) (prev.1 k)
      Matrix.ridgeEstimator (1 / W ^ 2) x (fun k ↦ inner ℝ M.thetaStar (x k) + η k ω) prev.2.2 := by
  rfl

/-- Recommender confidence radius at round `t`. -/
noncomputable def alg3HatRadius (t : ℕ) (ω : Ω) : ℝ :=
  alg3Radius d (1 / W ^ 2) δ (alg3HatV M B W δ beta0 S O η t ω)

theorem alg3HatRadius_def (t : ℕ) (ω : Ω) :
    alg3HatRadius M B W δ beta0 S O η t ω =
      alg3Radius d (1 / W ^ 2) δ (alg3HatV M B W δ beta0 S O η t ω) := by rfl

/-- Revealer context-unaware UCB optimizer `(Ã_t, θ̃_t)`. -/
noncomputable def alg3TildePair (t : ℕ) (ω : Ω) : Fin A × EuclideanSpace ℝ (Fin d) :=
  ucbBestPair (alg3TildeV M B W δ beta0 S O η t ω) (alg3TildeThetaBar M B W δ beta0 S O η t ω)
    (alg3TildeRadius M B W δ beta0 S O η t ω) M.barPhi

theorem alg3TildePair_def (t : ℕ) (ω : Ω) :
    alg3TildePair M B W δ beta0 S O η t ω = ucbBestPair (alg3TildeV M B W δ beta0 S O η t ω)
      (alg3TildeThetaBar M B W δ beta0 S O η t ω) (alg3TildeRadius M B W δ beta0 S O η t ω)
      M.barPhi := by rfl

/-- Recommender context-unaware UCB optimizer `(Â_t, θ̂_t)`. -/
noncomputable def alg3HatPair (t : ℕ) (ω : Ω) : Fin A × EuclideanSpace ℝ (Fin d) :=
  ucbBestPair (alg3HatV M B W δ beta0 S O η t ω) (alg3HatThetaBar M B W δ beta0 S O η t ω)
    (alg3HatRadius M B W δ beta0 S O η t ω) M.barPhi

theorem alg3HatPair_def (t : ℕ) (ω : Ω) :
    alg3HatPair M B W δ beta0 S O η t ω = ucbBestPair (alg3HatV M B W δ beta0 S O η t ω)
      (alg3HatThetaBar M B W δ beta0 S O η t ω) (alg3HatRadius M B W δ beta0 S O η t ω)
      M.barPhi := by rfl

/-- Revealer context-aware UCB optimizer `(Ã'_t, θ̃'_t)`. -/
noncomputable def alg3TildePrimePair (t : ℕ) (ω : Ω) : Fin A × EuclideanSpace ℝ (Fin d) :=
  ucbBestPair (alg3TildeV M B W δ beta0 S O η t ω) (alg3TildeThetaBar M B W δ beta0 S O η t ω)
    (alg3TildeRadius M B W δ beta0 S O η t ω) (M.phi (S t ω))

theorem alg3TildePrimePair_def (t : ℕ) (ω : Ω) :
    alg3TildePrimePair M B W δ beta0 S O η t ω = ucbBestPair (alg3TildeV M B W δ beta0 S O η t ω)
      (alg3TildeThetaBar M B W δ beta0 S O η t ω) (alg3TildeRadius M B W δ beta0 S O η t ω)
      (M.phi (S t ω)) := by rfl

/-- Primal-dual step output `(nextState, o_t, z_t, e_t, betaFinal_t)` at round `t`. -/
noncomputable def alg3PDStep (t : ℕ) (ω : Ω) : PrimalDualState × ℝ × ℝ × ℝ × ℝ :=
  let tildeP := alg3TildePair M B W δ beta0 S O η t ω
  let hatP := alg3HatPair M B W δ beta0 S O η t ω
  let tildePP := alg3TildePrimePair M B W δ beta0 S O η t ω
  primalDualLearnStep B (fun _ ↦ tildeP.1 = hatP.1)
    (fun _ ↦ inner ℝ (M.phi (S t ω) tildePP.1) tildePP.2 -
      inner ℝ (M.barPhi tildeP.1) tildeP.2)
    (fun _ ↦ M.learnDiff tildeP.1 hatP.1) beta0 t (alg3Prefix M B W δ beta0 S O η t ω).2.1

theorem alg3PDStep_def (t : ℕ) (ω : Ω) :
    alg3PDStep M B W δ beta0 S O η t ω =
      let tildeP := alg3TildePair M B W δ beta0 S O η t ω
      let hatP := alg3HatPair M B W δ beta0 S O η t ω
      let tildePP := alg3TildePrimePair M B W δ beta0 S O η t ω
      primalDualLearnStep B (fun _ ↦ tildeP.1 = hatP.1)
        (fun _ ↦ inner ℝ (M.phi (S t ω) tildePP.1) tildePP.2 -
          inner ℝ (M.barPhi tildeP.1) tildeP.2)
        (fun _ ↦ M.learnDiff tildeP.1 hatP.1) beta0 t
        (alg3Prefix M B W δ beta0 S O η t ω).2.1 := by rfl

/-- Reveal probability `o_t` produced at round `t` by Algorithm 2. -/
noncomputable def alg3RevealProb (t : ℕ) (ω : Ω) : ℝ := (alg3PDStep M B W δ beta0 S O η t ω).2.1

theorem alg3RevealProb_def (t : ℕ) (ω : Ω) :
    alg3RevealProb M B W δ beta0 S O η t ω = (alg3PDStep M B W δ beta0 S O η t ω).2.1 := by rfl

/-- Auto-adjusted learning threshold `β_t` produced at round `t` by Algorithm 2. -/
noncomputable def alg3BetaFinal (t : ℕ) (ω : Ω) : ℝ :=
  (alg3PDStep M B W δ beta0 S O η t ω).2.2.2.2

theorem alg3BetaFinal_def (t : ℕ) (ω : Ω) :
    alg3BetaFinal M B W δ beta0 S O η t ω = (alg3PDStep M B W δ beta0 S O η t ω).2.2.2.2 := by rfl

/-- Action `A_t` executed by Algorithm 2 at round `t`. -/
noncomputable def alg3Action (t : ℕ) (ω : Ω) : Fin A :=
  if O t ω = 1 then (alg3TildePrimePair M B W δ beta0 S O η t ω).1
  else (alg3HatPair M B W δ beta0 S O η t ω).1

theorem alg3Action_def (t : ℕ) (ω : Ω) :
    alg3Action M B W δ beta0 S O η t ω =
      if O t ω = 1 then (alg3TildePrimePair M B W δ beta0 S O η t ω).1
      else (alg3HatPair M B W δ beta0 S O η t ω).1 := by rfl

/-- Realized covariate vector `φ(S_t, A_t)` at round `t`. -/
noncomputable def alg3FullCovariates (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  M.phi (S t ω) (alg3Action M B W δ beta0 S O η t ω)

theorem alg3FullCovariates_def (t : ℕ) (ω : Ω) :
    alg3FullCovariates M B W δ beta0 S O η t ω =
      M.phi (S t ω) (alg3Action M B W δ beta0 S O η t ω) := by rfl

/-- Realized scalar reward `X_t = ⟨θ_*, φ(S_t, A_t)⟩ + η_t` at round `t`. -/
noncomputable def alg3FullResponses (t : ℕ) (ω : Ω) : ℝ :=
  inner ℝ M.thetaStar (alg3FullCovariates M B W δ beta0 S O η t ω) + η t ω

theorem alg3FullResponses_def (t : ℕ) (ω : Ω) :
    alg3FullResponses M B W δ beta0 S O η t ω =
      inner ℝ M.thetaStar (alg3FullCovariates M B W δ beta0 S O η t ω) + η t ω := by rfl

/-- One-step action-history update for `alg3Prefix`. -/
theorem alg3Prefix_succ_fst (t : ℕ) (ω : Ω) :
    (alg3Prefix M B W δ beta0 S O η (t + 1) ω).1 =
      Function.update (alg3Prefix M B W δ beta0 S O η t ω).1 t
        (alg3Action M B W δ beta0 S O η t ω) := by rfl

/-- One-step primal-dual state update for `alg3Prefix`. -/
theorem alg3Prefix_succ_pd (t : ℕ) (ω : Ω) :
    (alg3Prefix M B W δ beta0 S O η (t + 1) ω).2.1 =
      (alg3PDStep M B W δ beta0 S O η t ω).1 := by rfl

/-- One-step last-reveal-index update for `alg3Prefix`. -/
theorem alg3Prefix_succ_lastIdx (t : ℕ) (ω : Ω) :
    (alg3Prefix M B W δ beta0 S O η (t + 1) ω).2.2 =
      if O t ω = 1 then t else (alg3Prefix M B W δ beta0 S O η t ω).2.2 := by rfl

/-- Prefix action consistency: for `k < t`, the `k`-th recorded action equals `alg3Action k`. -/
theorem alg3Prefix_acts_eq_of_lt {k t : ℕ} (hkt : k < t) (ω : Ω) :
    (alg3Prefix M B W δ beta0 S O η t ω).1 k = alg3Action M B W δ beta0 S O η k ω := by
  induction t with
  | zero => exact absurd hkt (Nat.not_lt_zero _)
  | succ t ih =>
    rw [alg3Prefix_succ_fst]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkt with hklt | rfl
    · rw [Function.update_of_ne hklt.ne, ih hklt]
    · simp

private theorem ridgeDesign_congr_lt {d : ℕ} (lam : ℝ) (x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin d))
    {n : ℕ} (hx : ∀ k < n, x₁ k = x₂ k) :
    Matrix.ridgeDesign lam x₁ n = Matrix.ridgeDesign lam x₂ n := by
  rw [Matrix.ridgeDesign_def, Matrix.ridgeDesign_def]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hx k (Finset.mem_range.mp hk)]

private theorem ridgeEstimator_congr_lt {d : ℕ} (lam : ℝ) (x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin d))
    (y₁ y₂ : ℕ → ℝ) {n : ℕ} (hx : ∀ k < n, x₁ k = x₂ k) (hy : ∀ k < n, y₁ k = y₂ k) :
    Matrix.ridgeEstimator lam x₁ y₁ n = Matrix.ridgeEstimator lam x₂ y₂ n := by
  rw [Matrix.ridgeEstimator_def, Matrix.ridgeEstimator_def, ridgeDesign_congr_lt lam x₁ x₂ hx]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    have hklt := Finset.mem_range.mp hk; rw [hx k hklt, hy k hklt]

/-- Equivalence between `alg3TildeV` and `ridgeDesign (1 / W^2) alg3FullCovariates t`. -/
theorem alg3TildeV_eq_full (t : ℕ) (ω : Ω) :
    alg3TildeV M B W δ beta0 S O η t ω =
      Matrix.ridgeDesign (1 / W ^ 2) (fun k ↦ alg3FullCovariates M B W δ beta0 S O η k ω) t :=
  ridgeDesign_congr_lt _ _ _ fun k hk ↦ by
    dsimp only [alg3FullCovariates]; rw [alg3Prefix_acts_eq_of_lt M B W δ beta0 S O η hk ω]

/-- Equivalence between `alg3TildeThetaBar` and `ridgeEstimator` on `alg3FullCovariates`. -/
theorem alg3TildeThetaBar_eq_full (t : ℕ) (ω : Ω) :
    alg3TildeThetaBar M B W δ beta0 S O η t ω = Matrix.ridgeEstimator (1 / W ^ 2)
      (fun k ↦ alg3FullCovariates M B W δ beta0 S O η k ω)
      (fun k ↦ alg3FullResponses M B W δ beta0 S O η k ω) t :=
  ridgeEstimator_congr_lt _ _ _ _ _
    (fun k hk ↦ by
      dsimp only [alg3FullCovariates]; rw [alg3Prefix_acts_eq_of_lt M B W δ beta0 S O η hk ω])
    (fun k hk ↦ by
      dsimp only [alg3FullResponses, alg3FullCovariates]
      rw [alg3Prefix_acts_eq_of_lt M B W δ beta0 S O η hk ω])

/-- The last reveal index recorded in `alg3Prefix t` is always at most `t`. -/
theorem alg3Prefix_lastIdx_le (t : ℕ) (ω : Ω) :
    (alg3Prefix M B W δ beta0 S O η t ω).2.2 ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [alg3Prefix_succ_lastIdx]; split_ifs <;> omega

end TrajectoryDefs

/-- Measurability of `Matrix.ridgeDesign` at step `n` from `m`-measurable covariate steps. -/
theorem measurable_ridgeDesign_of_steps {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    (lam : ℝ) {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hx : ∀ k, Measurable[m] (x k)) (n : ℕ) :
    Measurable[m] (fun ω ↦ Matrix.ridgeDesign lam (fun k ↦ x k ω) n) := by
  refine Matrix.measurable_iff.mpr fun i j ↦ ?_
  simp only [Matrix.ridgeDesign_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.vecMulVec_apply]
  exact (Finset.measurable_sum (Finset.range n) fun k _ ↦
    ((measurable_euclid_apply i).comp (hx k)).mul
      ((measurable_euclid_apply j).comp (hx k))).const_add _

/-- Measurability of `Matrix.ridgeEstimator` at step `n` from `m`-measurable inputs. -/
theorem measurable_ridgeEstimator_of_steps {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    (lam : ℝ) {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → ℝ}
    (hx : ∀ k, Measurable[m] (x k)) (hy : ∀ k, Measurable[m] (y k)) (n : ℕ) :
    Measurable[m] (fun ω ↦ Matrix.ridgeEstimator lam (fun k ↦ x k ω) (fun k ↦ y k ω) n) := by
  have hV := measurable_ridgeDesign_of_steps lam hx n
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hrew : (fun ω ↦ (Matrix.ridgeEstimator lam (fun k ↦ x k ω) (fun k ↦ y k ω) n).ofLp i) =
      fun ω ↦ ∑ j : Fin d, (Matrix.ridgeDesign lam (fun k ↦ x k ω) n)⁻¹ i j *
        ∑ k ∈ Finset.range n, y k ω * (x k ω).ofLp j := by
    ext ω
    rw [Matrix.ridgeEstimator_def]
    change ((Matrix.ridgeDesign lam (fun k ↦ x k ω) n)⁻¹ *ᵥ
      (∑ k ∈ Finset.range n, y k ω • x k ω).ofLp) i = _
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
  exact hrew ▸ Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_matrix_inv_entry hV i j).mul
    (Finset.measurable_sum (Finset.range n) fun k _ ↦
      (hy k).mul ((measurable_euclid_apply j).comp (hx k)))

/-- Measurability of `alg3Radius` from an `m`-measurable matrix process `V`. -/
theorem measurable_alg3Radius {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    (lam δ : ℝ) {V : Ω → Matrix (Fin d) (Fin d) ℝ} (hV : Measurable[m] V) :
    Measurable[m] (fun ω ↦ alg3Radius d lam δ (V ω)) := by
  simp only [alg3Radius_def]
  have hdiv : Measurable[m] (fun ω ↦ (V ω).det / lam ^ d) :=
    (measurable_det_of_entries fun i j ↦
      (@Matrix.measurable_apply (Fin d) (Fin d) ℝ _ i j).comp hV).div_const _
  exact ((Real.measurable_log.comp hdiv).const_add (2 * Real.log (1 / δ))).sqrt.const_add 1

private theorem measurable_eval_nat_le {Ω α : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α]
    {f : ℕ → Ω → α} {idx : Ω → ℕ} :
    ∀ T, (∀ n ≤ T, Measurable[m] (f n)) → Measurable[m] idx → (∀ ω, idx ω ≤ T) →
      Measurable[m] (fun ω ↦ f (idx ω) ω)
  | 0, hf, _, hle => by
    rw [show (fun ω ↦ f (idx ω) ω) = f 0 from funext fun ω ↦ by rw [Nat.le_zero.mp (hle ω)]]
    exact hf 0 le_rfl
  | T + 1, hf, hidx, hle => by
    let idx' : Ω → ℕ := fun ω ↦ min (idx ω) T
    have ih := measurable_eval_nat_le T (fun n hn ↦ hf n (Nat.le_succ_of_le hn))
      (hidx.min measurable_const) (fun ω ↦ min_le_right _ _)
    rw [show (fun ω ↦ f (idx ω) ω) =
        fun ω ↦ if idx ω = T + 1 then f (T + 1) ω else f (idx' ω) ω from funext fun ω ↦ by
      by_cases h : idx ω = T + 1
      · simp [h]
      · simp [h, idx', min_eq_left (Nat.lt_succ_iff.mp (lt_of_le_of_ne (hle ω) h))]]
    exact Measurable.ite (hidx (measurableSet_singleton (T + 1))) (hf (T + 1) le_rfl) ih

/-- Joint `m`-measurability of the outputs of `primalDualLearnStep` from `m`-measurable inputs. -/
theorem measurable_pdStep_out {Ω : Type*} {m : MeasurableSpace Ω} (B : ℝ)
    (beta0 : ℕ → ℝ) (t : ℕ) {sameAct : Ω → Prop} {delta dVec y sumO : Ω → ℝ}
    (hsame : MeasurableSet[m] {ω | sameAct ω}) (hdelta : Measurable[m] delta)
    (hd : Measurable[m] dVec) (hy : Measurable[m] y) (hsum : Measurable[m] sumO) :
    let out := fun ω ↦ primalDualLearnStep B (fun _ ↦ sameAct ω) (fun _ ↦ delta ω)
      (fun _ ↦ dVec ω) beta0 t ⟨y ω, sumO ω⟩
    Measurable[m] (fun ω ↦ (out ω).1.y) ∧ Measurable[m] (fun ω ↦ (out ω).1.sumO) ∧
      Measurable[m] (fun ω ↦ (out ω).2.1) ∧ Measurable[m] (fun ω ↦ (out ω).2.2.2.2) := by
  classical
  let c1 : Ω → ℝ := fun ω ↦
    (primalDualLearnCandidate (fun _ ↦ sameAct ω) (fun _ ↦ delta ω) (fun _ ↦ dVec ω) beta0 t
      (y ω)).1
  let c2 : Ω → ℝ := fun ω ↦
    (primalDualLearnCandidate (fun _ ↦ sameAct ω) (fun _ ↦ delta ω) (fun _ ↦ dVec ω) beta0 t
      (y ω)).2
  have hcond1 : MeasurableSet[m] {ω | ¬ sameAct ω ∧ beta0 t < dVec ω ∧ 0 < delta ω} :=
    hsame.compl.inter ((measurableSet_lt measurable_const hd).inter
      (measurableSet_lt measurable_const hdelta))
  have hcond2 : MeasurableSet[m] {ω | delta ω - y ω ≤ 0} :=
    measurableSet_le (hdelta.sub hy) measurable_const
  have hc1 : Measurable[m] c1 := by
    rw [show c1 = fun ω ↦ if ¬ sameAct ω ∧ beta0 t < dVec ω ∧ 0 < delta ω then
        (if delta ω - y ω ≤ 0 then dVec ω else beta0 t) else dVec ω from by
      ext ω; dsimp only [c1]; rw [primalDualLearnCandidate_def]; split_ifs <;> rfl]
    exact Measurable.ite hcond1 (Measurable.ite hcond2 hd measurable_const) hd
  have hc2 : Measurable[m] c2 := by
    rw [show c2 = fun ω ↦ if ¬ sameAct ω ∧ beta0 t < dVec ω ∧ 0 < delta ω then
        (if delta ω - y ω ≤ 0 then 0 else 1 / dVec ω - beta0 t / dVec ω ^ 2) else 0 from by
      ext ω; dsimp only [c2]; rw [primalDualLearnCandidate_def]; split_ifs <;> rfl]
    exact Measurable.ite hcond1 (Measurable.ite hcond2 measurable_const
      ((measurable_const.div hd).sub (measurable_const.div (hd.pow_const 2)))) measurable_const
  let ot : Ω → ℝ := fun ω ↦ min (delta ω + dVec ω * c2 ω) (min (B - sumO ω) 1)
  have hot : Measurable[m] ot :=
    (hdelta.add (hd.mul hc2)).min ((measurable_const.sub hsum).min measurable_const)
  have hcond_step : MeasurableSet[m] {ω | y ω < 1 ∧ 0 < delta ω - y ω + dVec ω * c2 ω} :=
    (measurableSet_lt hy measurable_const).inter
      (measurableSet_lt measurable_const ((hdelta.sub hy).add (hd.mul hc2)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (fun ω ↦ (primalDualLearnStep B (fun _ ↦ sameAct ω) (fun _ ↦ delta ω)
        (fun _ ↦ dVec ω) beta0 t ⟨y ω, sumO ω⟩).1.y) =
        fun ω ↦ if y ω < 1 ∧ 0 < delta ω - y ω + dVec ω * c2 ω then
          y ω * (1 + ot ω / B) + ot ω / (((1 + 1 / B) ^ B - 1) * B) else y ω from by
      ext ω; rw [primalDualLearnStep_def]; dsimp only [c2, ot]; split_ifs <;> rfl]
    exact Measurable.ite hcond_step
      ((hy.mul (measurable_const.add (hot.div_const B))).add (hot.div_const _)) hy
  · rw [show (fun ω ↦ (primalDualLearnStep B (fun _ ↦ sameAct ω) (fun _ ↦ delta ω)
        (fun _ ↦ dVec ω) beta0 t ⟨y ω, sumO ω⟩).1.sumO) =
        fun ω ↦ if y ω < 1 ∧ 0 < delta ω - y ω + dVec ω * c2 ω then sumO ω + ot ω else sumO ω from
      by ext ω; rw [primalDualLearnStep_def]; dsimp only [c2, ot]; split_ifs <;> rfl]
    exact Measurable.ite hcond_step (hsum.add hot) hsum
  · rw [show (fun ω ↦ (primalDualLearnStep B (fun _ ↦ sameAct ω) (fun _ ↦ delta ω)
        (fun _ ↦ dVec ω) beta0 t ⟨y ω, sumO ω⟩).2.1) =
        fun ω ↦ if y ω < 1 ∧ 0 < delta ω - y ω + dVec ω * c2 ω then ot ω else 0 from by
      ext ω; rw [primalDualLearnStep_def]; dsimp only [c2, ot]; split_ifs <;> rfl]
    exact Measurable.ite hcond_step hot measurable_const
  · rw [show (fun ω ↦ (primalDualLearnStep B (fun _ ↦ sameAct ω) (fun _ ↦ delta ω)
        (fun _ ↦ dVec ω) beta0 t ⟨y ω, sumO ω⟩).2.2.2.2) =
        fun ω ↦ if y ω < 1 ∧ 0 < delta ω - y ω + dVec ω * c2 ω then
          max (c1 ω) (dVec ω * (1 - B + sumO ω)) else dVec ω from by
      ext ω; rw [primalDualLearnStep_def]; dsimp only [c1, c2]; split_ifs <;> rfl]
    exact Measurable.ite hcond_step (hc1.max (hd.mul (hsum.const_add (1 - B)))) hd

private def Alg3PrefMeas {Ω : Type*} (ℱ_pre : ℕ → MeasurableSpace Ω)
    {K A d : ℕ} [NeZero A] (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) (u : ℕ) : Prop :=
  (∀ k, Measurable[ℱ_pre u] (fun ω ↦ (alg3Prefix M B W δ beta0 S O η u ω).1 k)) ∧
    Measurable[ℱ_pre u] (fun ω ↦ (alg3Prefix M B W δ beta0 S O η u ω).2.1.y) ∧
    Measurable[ℱ_pre u] (fun ω ↦ (alg3Prefix M B W δ beta0 S O η u ω).2.1.sumO) ∧
    Measurable[ℱ_pre u] (fun ω ↦ (alg3Prefix M B W δ beta0 S O η u ω).2.2)

private theorem alg3_step_meas {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ} (hS : ∀ t, Measurable[ℱ_ctx t] (S t))
    (hO : ∀ t, Measurable[ℱ_act t] (O t)) (hη : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) (u : ℕ)
    (hpref : Alg3PrefMeas ℱ_pre M B W δ beta0 S O η u) :
    Measurable[ℱ_pre u] (alg3TildeV M B W δ beta0 S O η u) ∧
      Measurable[ℱ_pre u] (alg3TildeThetaBar M B W δ beta0 S O η u) ∧
      Measurable[ℱ_pre u] (alg3TildeRadius M B W δ beta0 S O η u) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg3TildePair M B W δ beta0 S O η u ω).1) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg3TildePair M B W δ beta0 S O η u ω).2) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg3HatPair M B W δ beta0 S O η u ω).1) ∧
      Measurable[ℱ_pre u] (fun ω ↦ (alg3HatPair M B W δ beta0 S O η u ω).2) ∧
      Measurable[ℱ_ctx u] (fun ω ↦ (alg3TildePrimePair M B W δ beta0 S O η u ω).1) ∧
      Measurable[ℱ_ctx u] (fun ω ↦ (alg3TildePrimePair M B W δ beta0 S O η u ω).2) ∧
      Measurable[ℱ_ctx u] (alg3RevealProb M B W δ beta0 S O η u) ∧
      Measurable[ℱ_ctx u] (alg3BetaFinal M B W δ beta0 S O η u) ∧
      Measurable[ℱ_act u] (alg3Action M B W δ beta0 S O η u) ∧
      Measurable[ℱ_act u] (alg3FullCovariates M B W δ beta0 S O η u) ∧
      Alg3PrefMeas ℱ_pre M B W δ beta0 S O η (u + 1) := by
  have hpre_mono : Monotone ℱ_pre := monotone_nat_of_le_succ fun k ↦
    (h_pre_ctx k).trans ((h_ctx_act k).trans (h_act_pre k))
  obtain ⟨hacts, hy, hsum, hlast⟩ := hpref
  let xPad : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦
    if k < u then M.phi (S k ω) ((alg3Prefix M B W δ beta0 S O η u ω).1 k) else 0
  let yPad : ℕ → Ω → ℝ := fun k ω ↦ if k < u then inner ℝ M.thetaStar (xPad k ω) + η k ω else 0
  have hxPad : ∀ k, Measurable[ℱ_pre u] (xPad k) := fun k ↦ by
    dsimp only [xPad]; split_ifs with hku
    · exact (Measurable.of_discrete (f := fun p : Fin K × Fin A ↦ M.phi p.1 p.2)).comp
        (((hS k).mono ((h_ctx_act k).trans ((h_act_pre k).trans (hpre_mono hku))) le_rfl).prodMk
          (hacts k))
    · exact measurable_const
  have hyPad : ∀ k, Measurable[ℱ_pre u] (yPad k) := fun k ↦ by
    dsimp only [yPad]; split_ifs with hku
    · exact ((continuous_const.inner continuous_id).measurable.comp (hxPad k)).add
        ((hη k).mono (hpre_mono hku) le_rfl)
    · exact measurable_const
  have htV : Measurable[ℱ_pre u] (alg3TildeV M B W δ beta0 S O η u) := by
    rw [show alg3TildeV M B W δ beta0 S O η u = fun ω ↦
        Matrix.ridgeDesign (1 / W ^ 2) (fun k ↦ xPad k ω) u from funext fun ω ↦
      ridgeDesign_congr_lt _ _ _ fun k hk ↦ by simp [xPad, hk]]
    exact measurable_ridgeDesign_of_steps (1 / W ^ 2) hxPad u
  have htTh : Measurable[ℱ_pre u] (alg3TildeThetaBar M B W δ beta0 S O η u) := by
    rw [show alg3TildeThetaBar M B W δ beta0 S O η u = fun ω ↦
        Matrix.ridgeEstimator (1 / W ^ 2) (fun k ↦ xPad k ω) (fun k ↦ yPad k ω) u from
      funext fun ω ↦ ridgeEstimator_congr_lt _ _ _ _ _
        (fun k hk ↦ by simp [xPad, hk]) (fun k hk ↦ by simp [yPad, xPad, hk])]
    exact measurable_ridgeEstimator_of_steps (1 / W ^ 2) hxPad hyPad u
  have htR := measurable_alg3Radius (1 / W ^ 2) δ htV
  have hhV : Measurable[ℱ_pre u] (alg3HatV M B W δ beta0 S O η u) := by
    rw [show alg3HatV M B W δ beta0 S O η u = fun ω ↦ Matrix.ridgeDesign (1 / W ^ 2)
        (fun k ↦ xPad k ω) (alg3Prefix M B W δ beta0 S O η u ω).2.2 from funext fun ω ↦
      ridgeDesign_congr_lt _ _ _ fun k hk ↦ by
        simp [xPad, hk.trans_le (alg3Prefix_lastIdx_le M B W δ beta0 S O η u ω)]]
    exact measurable_eval_nat_le u (fun n _ ↦ measurable_ridgeDesign_of_steps (1 / W ^ 2) hxPad n)
      hlast (alg3Prefix_lastIdx_le M B W δ beta0 S O η u)
  have hhTh : Measurable[ℱ_pre u] (alg3HatThetaBar M B W δ beta0 S O η u) := by
    rw [show alg3HatThetaBar M B W δ beta0 S O η u = fun ω ↦ Matrix.ridgeEstimator (1 / W ^ 2)
        (fun k ↦ xPad k ω) (fun k ↦ yPad k ω) (alg3Prefix M B W δ beta0 S O η u ω).2.2 from
      funext fun ω ↦ ridgeEstimator_congr_lt _ _ _ _ _
        (fun k hk ↦ by simp [xPad, hk.trans_le (alg3Prefix_lastIdx_le M B W δ beta0 S O η u ω)])
        (fun k hk ↦ by
          simp [yPad, xPad, hk.trans_le (alg3Prefix_lastIdx_le M B W δ beta0 S O η u ω)])]
    exact measurable_eval_nat_le u
      (fun n _ ↦ measurable_ridgeEstimator_of_steps (1 / W ^ 2) hxPad hyPad n)
      hlast (alg3Prefix_lastIdx_le M B W δ beta0 S O η u)
  have hhR := measurable_alg3Radius (1 / W ^ 2) δ hhV
  obtain ⟨htP1, htP2⟩ := measurable_ucbBestPair (v := fun _ ↦ M.barPhi) htV htTh htR
    fun _ ↦ measurable_const
  obtain ⟨hhP1, hhP2⟩ := measurable_ucbBestPair (v := fun _ ↦ M.barPhi) hhV hhTh hhR
    fun _ ↦ measurable_const
  obtain ⟨htp1, htp2⟩ := measurable_ucbBestPair (htV.mono (h_pre_ctx u) le_rfl)
    (htTh.mono (h_pre_ctx u) le_rfl) (htR.mono (h_pre_ctx u) le_rfl)
    fun a ↦ (Measurable.of_discrete (f := fun k : Fin K ↦ M.phi k a)).comp (hS u)
  have hsame := measurableSet_eq_fun (htP1.mono (h_pre_ctx u) le_rfl)
    (hhP1.mono (h_pre_ctx u) le_rfl)
  have hphi_tp := (Measurable.of_discrete (f := fun p : Fin K × Fin A ↦ M.phi p.1 p.2)).comp
    ((hS u).prodMk htp1)
  have hbar_t := (Measurable.of_discrete (f := M.barPhi)).comp (htP1.mono (h_pre_ctx u) le_rfl)
  have hdelta := (measurable_inner_pair.comp (hphi_tp.prodMk htp2)).sub
    (measurable_inner_pair.comp (hbar_t.prodMk (htP2.mono (h_pre_ctx u) le_rfl)))
  have hdVec := (Measurable.of_discrete (f := fun p : Fin A × Fin A ↦ M.learnDiff p.1 p.2)).comp
    ((htP1.mono (h_pre_ctx u) le_rfl).prodMk (hhP1.mono (h_pre_ctx u) le_rfl))
  have hpd := measurable_pdStep_out B beta0 u hsame hdelta hdVec
    (hy.mono (h_pre_ctx u) le_rfl) (hsum.mono (h_pre_ctx u) le_rfl)
  have hact : Measurable[ℱ_act u] (alg3Action M B W δ beta0 S O η u) :=
    Measurable.ite ((hO u) (measurableSet_singleton 1))
      (htp1.mono (h_ctx_act u) le_rfl) (hhP1.mono ((h_pre_ctx u).trans (h_ctx_act u)) le_rfl)
  have hcov : Measurable[ℱ_act u] (alg3FullCovariates M B W δ beta0 S O η u) :=
    (Measurable.of_discrete (f := fun p : Fin K × Fin A ↦ M.phi p.1 p.2)).comp
      (((hS u).mono (h_ctx_act u) le_rfl).prodMk hact)
  have hacts' : ∀ k, Measurable[ℱ_pre (u + 1)]
      (fun ω ↦ (alg3Prefix M B W δ beta0 S O η (u + 1) ω).1 k) := fun k ↦ by
    simp_rw [alg3Prefix_succ_fst]
    by_cases hku : k = u
    · subst hku; simpa [Function.update] using hact.mono (h_act_pre k) le_rfl
    · simpa [Function.update, hku] using (hacts k).mono (hpre_mono (Nat.le_succ u)) le_rfl
  have hlast' : Measurable[ℱ_pre (u + 1)]
      (fun ω ↦ (alg3Prefix M B W δ beta0 S O η (u + 1) ω).2.2) := by
    simp_rw [alg3Prefix_succ_lastIdx]
    exact (Measurable.ite ((hO u) (measurableSet_singleton 1)) measurable_const
      (hlast.mono ((h_pre_ctx u).trans (h_ctx_act u)) le_rfl)).mono (h_act_pre u) le_rfl
  exact ⟨htV, htTh, htR, htP1, htP2, hhP1, hhP2, htp1, htp2, hpd.2.2.1, hpd.2.2.2, hact, hcov,
    hacts', hpd.1.mono ((h_ctx_act u).trans (h_act_pre u)) le_rfl,
    hpd.2.1.mono ((h_ctx_act u).trans (h_act_pre u)) le_rfl, hlast'⟩

/-- Filtration adaptedness of every Algorithm 2 trajectory component at round `t`. -/
theorem alg3_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ} (hS : ∀ t, Measurable[ℱ_ctx t] (S t))
    (hO : ∀ t, Measurable[ℱ_act t] (O t)) (hη : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) (t : ℕ) :
    Measurable[ℱ_pre t] (alg3TildeV M B W δ beta0 S O η t) ∧
      Measurable[ℱ_pre t] (alg3TildeThetaBar M B W δ beta0 S O η t) ∧
      Measurable[ℱ_pre t] (alg3TildeRadius M B W δ beta0 S O η t) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg3TildePair M B W δ beta0 S O η t ω).1) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg3TildePair M B W δ beta0 S O η t ω).2) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg3HatPair M B W δ beta0 S O η t ω).1) ∧
      Measurable[ℱ_pre t] (fun ω ↦ (alg3HatPair M B W δ beta0 S O η t ω).2) ∧
      Measurable[ℱ_ctx t] (fun ω ↦ (alg3TildePrimePair M B W δ beta0 S O η t ω).1) ∧
      Measurable[ℱ_ctx t] (fun ω ↦ (alg3TildePrimePair M B W δ beta0 S O η t ω).2) ∧
      Measurable[ℱ_ctx t] (alg3RevealProb M B W δ beta0 S O η t) ∧
      Measurable[ℱ_ctx t] (alg3BetaFinal M B W δ beta0 S O η t) ∧
      Measurable[ℱ_act t] (alg3Action M B W δ beta0 S O η t) ∧
      Measurable[ℱ_act t] (alg3FullCovariates M B W δ beta0 S O η t) := by
  have hpref : ∀ u, Alg3PrefMeas ℱ_pre M B W δ beta0 S O η u := by
    intro u; induction u with
    | zero => exact ⟨fun _ ↦ measurable_const, measurable_const, measurable_const, measurable_const⟩
    | succ u ih =>
      exact (alg3_step_meas h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη u
        ih).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hm := alg3_step_meas h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη t (hpref t)
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1,
    hm.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Single-step primal-dual feasibility and learning-constraint invariant for `primalDualLearnStep`.
-/
theorem primalDualLearnStep_invariant {B : ℝ} (hB : 0 < B) (sameAct : ℕ → Prop)
    (delta d beta0 : ℕ → ℝ) (t : ℕ) (st : PrimalDualState) (hy : 0 ≤ st.y) (hsum : st.sumO ≤ B)
    (hd0 : 0 ≤ d t) (hb0 : 0 ≤ beta0 t) :
    let res := primalDualLearnStep B sameAct delta d beta0 t st
    0 ≤ res.1.y ∧ res.1.sumO ≤ B ∧ res.1.sumO = st.sumO + res.2.1 ∧ 0 ≤ res.2.1 ∧
      res.2.1 ≤ 1 ∧ d t * (1 - res.2.1) ≤ res.2.2.2.2 ∧ 0 ≤ res.2.2.2.2 ∧ res.2.2.2.2 ≤ d t := by
  classical
  dsimp only
  have hc1_pos : 0 < (1 + 1 / B) ^ B - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (lt_add_of_pos_right 1 (one_div_pos.mpr hB)) hB)
  let cand := primalDualLearnCandidate sameAct delta d beta0 t st.y
  have hcand : 0 ≤ cand.1 ∧ cand.1 ≤ d t ∧ 0 ≤ cand.2 ∧ (cand.2 = 0 → cand.1 = d t) ∧
      (cand.2 = 0 ∨ (beta0 t < d t ∧ 0 < delta t ∧ cand.1 = beta0 t ∧
        d t * cand.2 = 1 - beta0 t / d t)) := by
    dsimp only [cand]; rw [primalDualLearnCandidate_def]
    split_ifs with h1 h2
    · exact ⟨hd0, le_rfl, le_rfl, fun _ ↦ rfl, Or.inl rfl⟩
    · have hd_pos : 0 < d t := lt_of_le_of_lt hb0 h1.2.1
      have hdiv : beta0 t / d t ^ 2 < 1 / d t := by
        have := div_lt_div_of_pos_right h1.2.1 (sq_pos_of_pos hd_pos)
        rwa [show d t / d t ^ 2 = 1 / d t from by field_simp] at this
      have hde : d t * (1 / d t - beta0 t / d t ^ 2) = 1 - beta0 t / d t := by field_simp
      exact ⟨hb0, h1.2.1.le, (sub_pos.mpr hdiv).le, fun h0 ↦ absurd h0 (sub_pos.mpr hdiv).ne',
        Or.inr ⟨h1.2.1, h1.2.2, rfl, hde⟩⟩
    · exact ⟨hd0, le_rfl, le_rfl, fun _ ↦ rfl, Or.inl rfl⟩
  obtain ⟨hc1_nn, hc1_le, hc2_nn, hc_zero, hc_cases⟩ := hcand
  rw [primalDualLearnStep_def]; dsimp only
  split_ifs with hcond
  · set ot := min (delta t + d t * cand.2) (min (B - st.sumO) 1)
    have hot_nn : 0 ≤ ot := le_min (by linarith) (le_min (sub_nonneg.mpr hsum) zero_le_one)
    have hsum' : st.sumO + ot ≤ B := by
      linarith
        [(min_le_right (delta t + d t * cand.2) (min (B - st.sumO) 1)).trans (min_le_left _ _)]
    have hy' : 0 ≤ st.y * (1 + ot / B) + ot / (((1 + 1 / B) ^ B - 1) * B) := by positivity
    have hlearn : d t * (1 - ot) ≤ max cand.1 (d t * (1 - B + st.sumO)) := by
      rcases le_total (delta t + d t * cand.2) (min (B - st.sumO) 1) with hle | hle
      · rw [show ot = delta t + d t * cand.2 from min_eq_left hle]
        refine le_trans ?_ (le_max_left _ _)
        rcases hc_cases with h0 | ⟨hbd, hd_pos, hc1_eq, hde⟩
        · rw [h0, mul_zero, add_zero, hc_zero h0]
          have hcond2 : 0 < delta t - st.y + d t * cand.2 := hcond.2
          rw [h0, mul_zero, add_zero] at hcond2
          exact mul_le_of_le_one_right hd0 (by linarith)
        · rw [hc1_eq, hde]
          have hd_pos' : 0 < d t := lt_of_le_of_lt hb0 hbd
          have hcalc : d t * (1 - (delta t + (1 - beta0 t / d t))) = beta0 t - d t * delta t := by
            field_simp; ring
          rw [hcalc]; linarith [mul_nonneg hd_pos'.le hd_pos.le]
      · rw [show ot = min (B - st.sumO) 1 from min_eq_right hle]
        rcases le_total (B - st.sumO) 1 with hrem | hrem
        · rw [min_eq_left hrem, show 1 - (B - st.sumO) = 1 - B + st.sumO from by ring]
          exact le_max_right _ _
        · rw [min_eq_right hrem, sub_self, mul_zero]; exact hc1_nn.trans (le_max_left _ _)
    exact ⟨hy', hsum', rfl, hot_nn, (min_le_right _ _).trans (min_le_right _ _), hlearn,
      hc1_nn.trans (le_max_left _ _), max_le hc1_le (mul_le_of_le_one_right hd0 (by linarith))⟩
  · exact ⟨hy, hsum, (add_zero _).symm, le_rfl, zero_le_one, by simp, hd0, le_rfl⟩

/-- Pathwise primal-dual feasibility and learning-constraint invariants for Algorithm 2. -/
theorem alg3Prefix_pd_invariants {Ω : Type*} {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) {B : ℝ} (hB : 0 < B) (W δ : ℝ) {beta0 : ℕ → ℝ}
    (hβ : ∀ t, 0 ≤ beta0 t) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ (alg3Prefix M B W δ beta0 S O η t ω).2.1.y ∧
      (alg3Prefix M B W δ beta0 S O η t ω).2.1.sumO ≤ B ∧
      (alg3Prefix M B W δ beta0 S O η (t + 1) ω).2.1.sumO =
        (alg3Prefix M B W δ beta0 S O η t ω).2.1.sumO +
          alg3RevealProb M B W δ beta0 S O η t ω ∧
      0 ≤ alg3RevealProb M B W δ beta0 S O η t ω ∧
      alg3RevealProb M B W δ beta0 S O η t ω ≤ 1 ∧
      M.learnDiff (alg3TildePair M B W δ beta0 S O η t ω).1
          (alg3HatPair M B W δ beta0 S O η t ω).1 *
          (1 - alg3RevealProb M B W δ beta0 S O η t ω) ≤
        alg3BetaFinal M B W δ beta0 S O η t ω ∧
      0 ≤ alg3BetaFinal M B W δ beta0 S O η t ω ∧
      alg3BetaFinal M B W δ beta0 S O η t ω ≤
        M.learnDiff (alg3TildePair M B W δ beta0 S O η t ω).1
          (alg3HatPair M B W δ beta0 S O η t ω).1 := by
  let dlt : ℕ → ℝ := fun u ↦
    inner ℝ (M.phi (S u ω) (alg3TildePrimePair M B W δ beta0 S O η u ω).1)
      (alg3TildePrimePair M B W δ beta0 S O η u ω).2 -
      inner ℝ (M.barPhi (alg3TildePair M B W δ beta0 S O η u ω).1)
        (alg3TildePair M B W δ beta0 S O η u ω).2
  let dVec : ℕ → ℝ := fun u ↦
    M.learnDiff (alg3TildePair M B W δ beta0 S O η u ω).1
      (alg3HatPair M B W δ beta0 S O η u ω).1
  have hstate : ∀ u, 0 ≤ (alg3Prefix M B W δ beta0 S O η u ω).2.1.y ∧
      (alg3Prefix M B W δ beta0 S O η u ω).2.1.sumO ≤ B := by
    intro u; induction u with
    | zero => exact ⟨le_rfl, hB.le⟩
    | succ u ih =>
      rw [alg3Prefix_succ_pd]; dsimp only [alg3PDStep]
      have hs := primalDualLearnStep_invariant hB (fun _ ↦
        (alg3TildePair M B W δ beta0 S O η u ω).1 = (alg3HatPair M B W δ beta0 S O η u ω).1)
        (fun _ ↦ dlt u) (fun _ ↦ dVec u) beta0 u
        (alg3Prefix M B W δ beta0 S O η u ω).2.1 ih.1 ih.2 (M.learnDiff_nonneg _ _) (hβ u)
      exact ⟨hs.1, hs.2.1⟩
  have hs := primalDualLearnStep_invariant hB (fun _ ↦
    (alg3TildePair M B W δ beta0 S O η t ω).1 = (alg3HatPair M B W δ beta0 S O η t ω).1)
    (fun _ ↦ dlt t) (fun _ ↦ dVec t) beta0 t
    (alg3Prefix M B W δ beta0 S O η t ω).2.1 (hstate t).1 (hstate t).2
    (M.learnDiff_nonneg _ _) (hβ t)
  rw [alg3Prefix_succ_pd]; exact ⟨(hstate t).1, (hstate t).2, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
    hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2⟩

/-- Total reveal-budget feasibility `∑ t : Fin T, alg3RevealProb ... t ω ≤ B`. -/
theorem sum_alg3RevealProb_le {Ω : Type*} {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) {B : ℝ} (hB : 0 < B) (W δ : ℝ) {beta0 : ℕ → ℝ}
    (hβ : ∀ t, 0 ≤ beta0 t) (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) (ω : Ω) :
    ∑ t : Fin T, alg3RevealProb M B W δ beta0 S O η t.1 ω ≤ B := by
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ alg3RevealProb M B W δ beta0 S O η t ω)]
  have hsum : ∀ n, ∑ t ∈ Finset.range n, alg3RevealProb M B W δ beta0 S O η t ω =
      (alg3Prefix M B W δ beta0 S O η n ω).2.1.sumO := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, (alg3Prefix_pd_invariants M hB W δ hβ S O η n ω).2.2.1]
  rw [hsum T]; exact (alg3Prefix_pd_invariants M hB W δ hβ S O η T ω).2.1

end Algorithm3

/-! ### 3. Proposition D.2: Self-Normalized Ridge Concentration (`prop:concentration`) -/

section ConcentrationProp2

/-- Proposition D.2 (`prop:concentration`): simultaneous time-uniform ridge confidence ellipsoid
for Algorithm 2's revealer estimator `θ̄_t` under `λ = 1 / W^2`. -/
theorem alg3_ridge_concentration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖M.thetaStar‖ ≤ W) :
    P.real {ω | ∃ n, alg3TildeRadius M B W δ beta0 S O η n ω <
      Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
        (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω)} ≤ δ := by
  have hlam : 0 < 1 / W ^ 2 := by positivity
  have hx : StronglyAdapted ℱ_act (alg3FullCovariates M B W δ beta0 S O η) :=
    fun k ↦ (alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas
      k).2.2.2.2.2.2.2.2.2.2.2.2.stronglyMeasurable
  have hconc := ProbabilityTheory.measureReal_exists_quadNorm_sub_ridgeEstimator_gt_le
    ℱ_act P hx hη zero_lt_one hlam hδ M.thetaStar
  simp only [Fintype.card_fin] at hconc
  have hsub : {ω | ∃ n, alg3TildeRadius M B W δ beta0 S O η n ω <
      Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
        (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω)} ⊆
      {ω | ∃ n, Matrix.quadNorm (Matrix.ridgeDesign (1 / W ^ 2)
          (fun k ↦ alg3FullCovariates M B W δ beta0 S O η k ω) n)
          (M.thetaStar - Matrix.ridgeEstimator (1 / W ^ 2)
            (fun k ↦ alg3FullCovariates M B W δ beta0 S O η k ω)
            (fun k ↦ inner ℝ M.thetaStar (alg3FullCovariates M B W δ beta0 S O η k ω) + η k ω) n) >
        Real.sqrt (1 / W ^ 2) * ‖M.thetaStar‖ +
          1 * Real.sqrt (2 * Real.log (1 / δ) +
            Real.log ((Matrix.ridgeDesign (1 / W ^ 2)
              (fun k ↦ alg3FullCovariates M B W δ beta0 S O η k ω) n).det /
                (1 / W ^ 2) ^ d))} := by
    rintro ω ⟨n, hn⟩
    rw [alg3TildeV_eq_full, alg3TildeThetaBar_eq_full] at hn
    have hlam_theta : Real.sqrt (1 / W ^ 2) * ‖M.thetaStar‖ ≤ 1 := by
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq hW.le]
      exact (mul_le_mul_of_nonneg_left hθ (inv_nonneg.mpr hW.le)).trans_eq (inv_mul_cancel₀ hW.ne')
    have hrad : alg3TildeRadius M B W δ beta0 S O η n ω = 1 + Real.sqrt (2 * Real.log (1 / δ) +
        Real.log ((Matrix.ridgeDesign (1 / W ^ 2)
          (fun k ↦ alg3FullCovariates M B W δ beta0 S O η k ω) n).det / (1 / W ^ 2) ^ d)) := by
      rw [alg3TildeRadius, alg3Radius_def, alg3TildeV_eq_full]
    refine ⟨n, ?_⟩
    change _ < _
    dsimp only [alg3FullResponses] at hn
    linarith
  exact (measureReal_mono hsub).trans hconc

/-- Positive definiteness of Algorithm 2's revealer ridge design matrix `alg3TildeV` when
`0 < W`. -/
theorem posDef_alg3TildeV {Ω : Type*} {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) {B W δ : ℝ} (hW : 0 < W) (beta0 : ℕ → ℝ)
    (S : ℕ → Ω → Fin K) (O η : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    (alg3TildeV M B W δ beta0 S O η t ω).PosDef := by
  rw [alg3TildeV_def]
  exact Matrix.posDef_ridgeDesign (by positivity) _ t

/-- Uniform finite-horizon confidence-radius upper bound `alg3TildeRadius ≤ alg3Gamma` for
Algorithm 2 under bounded feature vectors `‖M.phi k a‖ ≤ L`. -/
theorem alg3TildeRadius_le_alg3Gamma {Ω : Type*} {K A d : ℕ} [NeZero A] [NeZero d]
    (M : LinearContextualBandit K A d) {n T : ℕ} (hnT : n ≤ T) (B : ℝ) {W L δ : ℝ}
    (hW : 0 < W) (hφ : ∀ k a, ‖M.phi k a‖ ≤ L) (beta0 : ℕ → ℝ) (S : ℕ → Ω → Fin K)
    (O η : ℕ → Ω → ℝ) (ω : Ω) :
    alg3TildeRadius M B W δ beta0 S O η n ω ≤ alg3Gamma d T W L δ := by
  rw [alg3TildeRadius_def, alg3TildeV_eq_full]
  exact alg3Radius_le_alg3Gamma hW _ hnT fun k _ ↦ hφ _ _

/-- Bounded-covariate finite-horizon specialization of Proposition D.2 with `γ = alg3Gamma`. -/
theorem alg3_ridge_concentration_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A] [NeZero d]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W L δ : ℝ) (beta0 : ℕ → ℝ)
    {P : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t))
    (hη : ProbabilityTheory.IsCondSubgaussian ℱ_act P η 1)
    (hW : 0 < W) (hδ : 0 < δ) (hθ : ‖M.thetaStar‖ ≤ W) (hφ : ∀ k a, ‖M.phi k a‖ ≤ L) :
    P.real {ω | ∃ n ≤ T, alg3Gamma d T W L δ <
      Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
        (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω)} ≤ δ := by
  have hsub : {ω | ∃ n ≤ T, alg3Gamma d T W L δ <
      Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
        (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω)} ⊆
      {ω | ∃ n, alg3TildeRadius M B W δ beta0 S O η n ω <
        Matrix.quadNorm (alg3TildeV M B W δ beta0 S O η n ω)
          (M.thetaStar - alg3TildeThetaBar M B W δ beta0 S O η n ω)} := by
    rintro ω ⟨n, hnT, hn⟩; refine ⟨n, lt_of_le_of_lt ?_ hn⟩
    rw [alg3TildeRadius, alg3TildeV_eq_full]
    exact alg3Radius_le_alg3Gamma hW _ hnT fun k _ ↦ hφ _ _
  exact (measureReal_mono hsub).trans
    (alg3_ridge_concentration h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas hη hW hδ hθ)

end ConcentrationProp2

/-! ### 4. Remark D.1: Sublinear Learning-Threshold Sum Bound (`remark:regret`) -/

section Remark1

/-- Elementary telescoping bound `∑_{t < T} 1 / √(t + 1) ≤ 2 √T`. -/
theorem sum_inv_sqrt_le (T : ℕ) :
    ∑ t ∈ Finset.range T, 1 / Real.sqrt ((t : ℝ) + 1) ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hsqrt_pos : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hdiff : (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) *
        (Real.sqrt ((T : ℝ) + 1) + Real.sqrt T) = 1 := by
      have h1 : Real.sqrt ((T : ℝ) + 1) ^ 2 = (T : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
      nlinarith
    have hsum_le : Real.sqrt ((T : ℝ) + 1) + Real.sqrt T ≤ 2 * Real.sqrt ((T : ℝ) + 1) := by
      linarith [Real.sqrt_le_sqrt (by linarith : (T : ℝ) ≤ (T : ℝ) + 1)]
    have hnn : 0 ≤ Real.sqrt ((T : ℝ) + 1) - Real.sqrt T :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hmul : 1 ≤ 2 * Real.sqrt ((T : ℝ) + 1) * (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) := by
      calc 1 = (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) *
            (Real.sqrt ((T : ℝ) + 1) + Real.sqrt T) := hdiff.symm
        _ ≤ (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) * (2 * Real.sqrt ((T : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsum_le hnn
        _ = 2 * Real.sqrt ((T : ℝ) + 1) * (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) := by ring
    have hstep : 1 / Real.sqrt ((T : ℝ) + 1) ≤ 2 * (Real.sqrt ((T : ℝ) + 1) - Real.sqrt T) :=
      (div_le_div_of_nonneg_right hmul hsqrt_pos.le).trans_eq (by field_simp [hsqrt_pos.ne'])
    linarith

/-- Remark D.1 (`remark:regret`): `β_t = c / (√(t + 1) * log B)` yields `O(√T / log B)` sum. -/
theorem sum_beta_sqrt_le (T : ℕ) {c B : ℝ} (hc : 0 ≤ c) (hB : 1 < B) :
    ∑ t : Fin T, c / (Real.sqrt ((t : ℝ) + 1) * Real.log B) ≤
      2 * c * Real.sqrt T / Real.log B := by
  have hlog_pos : 0 < Real.log B := Real.log_pos hB
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ c / (Real.sqrt ((t : ℝ) + 1) * Real.log B))]
  rw [show ∑ t ∈ Finset.range T, c / (Real.sqrt ((t : ℝ) + 1) * Real.log B) =
      (c / Real.log B) * ∑ t ∈ Finset.range T, 1 / Real.sqrt ((t : ℝ) + 1) from by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring]
  exact (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le T)
    (div_nonneg hc hlog_pos.le)).trans_eq (by ring)

end Remark1

end Papers.arxiv_2305_18511

end
