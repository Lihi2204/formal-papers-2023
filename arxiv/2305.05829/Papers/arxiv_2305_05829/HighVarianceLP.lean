module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, "Constant Approximation for
   Network Revenue Management with Markovian-Correlated Customer Arrivals", arXiv:2305.05829
   (v1), https://arxiv.org/abs/2305.05829v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2305_05829.LinearApproxLP

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# High-Variance Arrival Model, Upper-Bound Fluid LP, and ADP Comparison

This module formalizes the high-variance Markovian arrival embedding (`sec:OtherUB`,
`sec:Corremodel`) and the LP duality + ADP comparison portion of Appendix B (`sec:pf3`, `lp:UF`,
`lp:DualUF`, `lp:ADP-HV`, repaired `eqn:043101`–`eqn:043104`) of Jiashuo Jiang's *"Constant
Approximation for Network Revenue Management with Markovian-Correlated Customer Arrivals"*
(`arXiv:2305.05829v1`) under standard Lean axioms:

1. **High-variance correlated model (`HVModel`)**: arrival-count distribution `D` with `D 0 = 0`,
   survival rates `ρ_t`, type distributions `λ_{·, t}`, Markov embedding `hvNRMInstance` with
   `p_t(j, j') = ρ_t · λ_{j', t+1}`, and marginals `P(s_t = j) = P(D ≥ t) λ_{j, t}`.
2. **Upper-bound fluid LP (`lp:UF`) and dual (`lp:DualUF`)**: feasibility, objectives, and
   unconditional strong duality via `PaperLib.Optimization.LinearProgramming.StrongDuality`.
3. **Repaired ADP–fluid LP comparison**: construction of a feasible solution `(θ̂, β̂)` to
   `lp:ADP` proving `adpLPVal ≤ (1 + 1 / min_i C_i) * ufLPVal` (fixing the last-active-period
   boundary in `eqn:043101`–`eqn:043102`).
-/

public section

open Filter Finset LinearProgramming
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2305_05829

/-! ### 1. High-Variance Correlated Arrival Model (`HVModel`) and Markov Embedding -/

section HighVarianceModel

/-- High-variance correlated customer arrival model (`sec:OtherUB`): `T` periods, `m` resources
with positive initial capacities `C_i > 0`, `n` product types with rewards `r_j` and binary usage
matrix `a`, total arrival count `D : PMF ℕ` with `D 0 = 0` (`P(s_1 > 0) = 1`), and conditional
arrival type distributions `lam t`. -/
structure HVModel where
  /-- Number of discrete periods `T`. -/ T : ℕ
  /-- Number of resources `m`. -/ m : ℕ
  /-- Number of customer types `n`. -/ n : ℕ
  /-- Positive initial resource capacities `C_i > 0`. -/ C : Fin m → ℝ
  /-- Positivity of initial capacities. -/ hC : ∀ i, 0 < C i
  /-- Product rewards `r_j`. -/ r : Fin n → ℝ
  /-- Binary resource-consumption matrix `a_{j,i}`. -/ a : Fin n → Fin m → Bool
  /-- Distribution of total customer arrivals `D`. -/ D : PMF ℕ
  /-- At least one customer arrives (`P(s_1 > 0) = 1`). -/ hD0 : D 0 = 0
  /-- Conditional type probabilities `λ_{j,t}` at period `t`. -/ lam : ℕ → Fin n → ℝ
  /-- Nonnegativity of `λ_{j,t}`. -/ hlam_nn : ∀ t j, 0 ≤ lam t j
  /-- Normalization `∑_j λ_{j,t} = 1` for each `t`. -/ hlam_sum : ∀ t, ∑ j : Fin n, lam t j = 1

lemma HVModel.lam_le_one (hv : HVModel) (t : ℕ) (j : Fin hv.n) : hv.lam t j ≤ 1 :=
  (single_le_sum (fun j' _ ↦ hv.hlam_nn t j') (mem_univ j)).trans_eq (hv.hlam_sum t)
lemma HVModel.n_pos (hv : HVModel) : 0 < hv.n := Nat.pos_of_ne_zero fun _ ↦ by
  have hz : ∑ j : Fin hv.n, hv.lam 0 j = 0 := sum_eq_zero fun j _ ↦ absurd j.2 (by omega)
  linarith [hv.hlam_sum 0]

/-- Minimum initial capacity `min_i C_i` across resources (returning `0` if `m = 0`). -/
noncomputable def minCap (hv : HVModel) : ℝ :=
  if hm : 0 < hv.m then univ.inf' ⟨⟨0, hm⟩, mem_univ _⟩ hv.C else 0
lemma minCap_def (hv : HVModel) : minCap hv =
    if hm : 0 < hv.m then univ.inf' ⟨⟨0, hm⟩, mem_univ _⟩ hv.C else 0 := by rfl
lemma minCap_pos (hv : HVModel) (hm : 0 < hv.m) : 0 < minCap hv := by
  rw [minCap_def]; split_ifs; exact (lt_inf'_iff ⟨⟨0, hm⟩, mem_univ _⟩).mpr fun i _ ↦ hv.hC i
lemma minCap_le (hv : HVModel) (i : Fin hv.m) : minCap hv ≤ hv.C i := by
  rw [minCap_def]; split_ifs with hm
  exacts [inf'_le hv.C (mem_univ i), absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2) hm]

/-- Arrival probability `P(s_t > 0) = P(D ≥ t + 1) = 1 - ∑_{d ≤ t} P(D = d)` (0-indexed `t`). -/
noncomputable def arrivalProb (hv : HVModel) (t : ℕ) : ℝ :=
  1 - ∑ d ∈ range (t + 1), (hv.D d).toReal
lemma arrivalProb_def (hv : HVModel) (t : ℕ) :
    arrivalProb hv t = 1 - ∑ d ∈ range (t + 1), (hv.D d).toReal := by rfl
lemma arrivalProb_zero (hv : HVModel) : arrivalProb hv 0 = 1 := by
  rw [arrivalProb_def, sum_range_one, hv.hD0, ENNReal.toReal_zero, sub_zero]
lemma arrivalProb_nonneg (hv : HVModel) (t : ℕ) : 0 ≤ arrivalProb hv t := by
  rw [arrivalProb_def, sub_nonneg, ← ENNReal.toReal_sum fun d _ ↦ hv.D.apply_ne_top d,
    ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top ((sum_le_tsum _).trans_eq hv.D.tsum_coe)
lemma arrivalProb_le_one (hv : HVModel) (t : ℕ) : arrivalProb hv t ≤ 1 :=
  arrivalProb_def hv t ▸ sub_le_self _ (sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
lemma arrivalProb_antitone (hv : HVModel) : Antitone (arrivalProb hv) := fun _ _ ht ↦ by
  rw [arrivalProb_def, arrivalProb_def]
  exact sub_le_sub_left (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ ht))
    fun _ _ _ ↦ ENNReal.toReal_nonneg) _
lemma arrivalProb_sub_succ (hv : HVModel) (t : ℕ) :
    arrivalProb hv t - arrivalProb hv (t + 1) = (hv.D (t + 1)).toReal := by
  rw [arrivalProb_def, arrivalProb_def]; linarith [sum_range_succ (fun d ↦ (hv.D d).toReal) (t + 1)]
lemma arrivalProb_eq_tsum (hv : HVModel) (t : ℕ) :
    arrivalProb hv t = ∑' d : ℕ, if t + 1 ≤ d then (hv.D d).toReal else 0 := by
  let f : ℕ → ℝ := fun d ↦ if t + 1 ≤ d then (hv.D d).toReal else 0
  have hs := ENNReal.summable_toReal (hv.D.tsum_coe ▸ ENNReal.one_ne_top)
  have hsf : Summable f := hs.of_nonneg_of_le (fun _ ↦ by dsimp [f]; split_ifs <;> positivity)
    fun _ ↦ by dsimp [f]; split_ifs <;> simp [ENNReal.toReal_nonneg]
  have h1 : ∑' d, (hv.D d).toReal = 1 :=
    (ENNReal.tsum_toReal_eq hv.D.apply_ne_top).symm.trans (by simp [hv.D.tsum_coe])
  have hsh : (∑' d, (hv.D (d + (t + 1))).toReal) = ∑' d, f d := by
    rw [← hsf.sum_add_tsum_nat_add (t + 1), sum_eq_zero (fun d hd ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (mem_range.mp hd) (not_lt.mpr h)), zero_add]
    exact tsum_congr fun d ↦ by dsimp [f]; split_ifs <;> [rfl; omega]
  linarith [hs.sum_add_tsum_nat_add (t + 1), h1, arrivalProb_def hv t, hsh]

/-- Conditional survival rate `ρ_t = P(D ≥ t + 2 | D ≥ t + 1)` (`0` when `arrivalProb hv t = 0`).
-/
noncomputable def survivalRate (hv : HVModel) (t : ℕ) : ℝ :=
  @ite ℝ (arrivalProb hv t = 0) (Classical.propDecidable _) 0
    (arrivalProb hv (t + 1) / arrivalProb hv t)
lemma survivalRate_def (hv : HVModel) (t : ℕ) : survivalRate hv t =
    @ite ℝ (arrivalProb hv t = 0) (Classical.propDecidable _) 0
      (arrivalProb hv (t + 1) / arrivalProb hv t) := by rfl
lemma survivalRate_nonneg (hv : HVModel) (t : ℕ) : 0 ≤ survivalRate hv t := by
  classical
  rw [survivalRate_def]; split_ifs
  exacts [le_rfl, div_nonneg (arrivalProb_nonneg hv _) (arrivalProb_nonneg hv _)]
lemma survivalRate_le_one (hv : HVModel) (t : ℕ) : survivalRate hv t ≤ 1 := by
  classical
  rw [survivalRate_def]; split_ifs with h0
  exacts [zero_le_one, (div_le_one (lt_of_le_of_ne (arrivalProb_nonneg hv t)
    (Ne.symm h0))).mpr (arrivalProb_antitone hv (Nat.le_succ t))]
lemma arrivalProb_mul_survivalRate (hv : HVModel) (t : ℕ) :
    arrivalProb hv t * survivalRate hv t = arrivalProb hv (t + 1) := by
  classical
  rw [survivalRate_def]; split_ifs with h0
  exacts [by linarith [arrivalProb_antitone hv (Nat.le_succ t), arrivalProb_nonneg hv (t + 1)],
    mul_div_cancel₀ _ h0]

/-- Initial state PMF for `hvNRMInstance hv`: `0 ↦ 0`, `j.succ ↦ λ_{j, 0}`. -/
noncomputable def hvInitDist (hv : HVModel) : PMF (Fin (hv.n + 1)) :=
  PMF.ofFintype (Fin.cases (0 : ℝ≥0∞) fun j ↦ ENNReal.ofReal (hv.lam 0 j)) <| by
    rw [Fin.sum_univ_succ, Fin.cases_zero, zero_add]; simp_rw [Fin.cases_succ]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hv.hlam_nn 0 j), hv.hlam_sum 0,
      ENNReal.ofReal_one]

/-- Transition kernel for `hvNRMInstance hv`: `0` absorbs, `j.succ ↦ j'.succ` with
`ρ_t λ_{j', t+1}`. -/
noncomputable def hvTrans (hv : HVModel) (t : ℕ) : Fin (hv.n + 1) → PMF (Fin (hv.n + 1)) :=
  Fin.cases (PMF.pure 0) fun _ ↦ PMF.ofFintype (Fin.cases (ENNReal.ofReal (1 - survivalRate hv t))
      fun j' ↦ ENNReal.ofReal (survivalRate hv t * hv.lam (t + 1) j')) <| by
    rw [Fin.sum_univ_succ, Fin.cases_zero]; simp_rw [Fin.cases_succ]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j' _ ↦ mul_nonneg (survivalRate_nonneg hv t)
        (hv.hlam_nn (t + 1) j')), ← mul_sum, hv.hlam_sum (t + 1), mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (survivalRate_le_one hv t)) (survivalRate_nonneg hv t),
      sub_add_cancel, ENNReal.ofReal_one]

/-- Markovian NRM embedding of `HVModel` (`sec:OtherUB`, `sec:Corremodel`) on `Fin (hv.n + 1)`.
-/
@[expose] noncomputable def hvNRMInstance (hv : HVModel) : NRMInstance (Fin (hv.n + 1)) where
  T := hv.T; m := hv.m; n := hv.n + 1; C := hv.C; hC := fun i ↦ (hv.hC i).le
  r := Fin.cases 0 hv.r; a := Fin.cases (fun _ ↦ false) hv.a; typeOf := id
  initDist := hvInitDist hv; trans := hvTrans hv

lemma hvNRMInstance_initDist_zero (hv : HVModel) :
    ((hvNRMInstance hv).initDist 0).toReal = 0 := by simp [hvNRMInstance, hvInitDist]
lemma hvNRMInstance_initDist_succ (hv : HVModel) (j : Fin hv.n) :
    ((hvNRMInstance hv).initDist j.succ).toReal = hv.lam 0 j := by
  change (hvInitDist hv j.succ).toReal = hv.lam 0 j
  rw [hvInitDist, PMF.ofFintype_apply, Fin.cases_succ, ENNReal.toReal_ofReal (hv.hlam_nn 0 j)]
lemma hvNRMInstance_trans_zero_zero (hv : HVModel) (t : ℕ) :
    ((hvNRMInstance hv).trans t 0 0).toReal = 1 := by simp [hvNRMInstance, hvTrans]
lemma hvNRMInstance_trans_zero_succ (hv : HVModel) (t : ℕ) (j' : Fin hv.n) :
    ((hvNRMInstance hv).trans t 0 j'.succ).toReal = 0 := by
  simp [hvNRMInstance, hvTrans, Fin.succ_ne_zero]
lemma hvNRMInstance_trans_succ_zero (hv : HVModel) (t : ℕ) (j : Fin hv.n) :
    ((hvNRMInstance hv).trans t j.succ 0).toReal = 1 - survivalRate hv t := by
  change (hvTrans hv t j.succ 0).toReal = 1 - survivalRate hv t
  rw [hvTrans, Fin.cases_succ, PMF.ofFintype_apply, Fin.cases_zero,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (survivalRate_le_one hv t))]
lemma hvNRMInstance_trans_succ_succ (hv : HVModel) (t : ℕ) (j j' : Fin hv.n) :
    ((hvNRMInstance hv).trans t j.succ j'.succ).toReal =
      survivalRate hv t * hv.lam (t + 1) j' := by
  change (hvTrans hv t j.succ j'.succ).toReal = survivalRate hv t * hv.lam (t + 1) j'
  rw [hvTrans, Fin.cases_succ, PMF.ofFintype_apply, Fin.cases_succ,
    ENNReal.toReal_ofReal (mul_nonneg (survivalRate_nonneg hv t) (hv.hlam_nn (t + 1) j'))]
lemma hvNRMInstance_T (hv : HVModel) : (hvNRMInstance hv).T = hv.T := by rfl
lemma hvNRMInstance_m (hv : HVModel) : (hvNRMInstance hv).m = hv.m := by rfl
lemma hvNRMInstance_r_zero (hv : HVModel) :
    (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf 0) = 0 := by rfl
lemma hvNRMInstance_r_succ (hv : HVModel) (j : Fin hv.n) :
    (hvNRMInstance hv).r ((hvNRMInstance hv).typeOf j.succ) = hv.r j := by rfl
lemma hvNRMInstance_a_zero (hv : HVModel) (i : Fin (hvNRMInstance hv).m) :
    (hvNRMInstance hv).a ((hvNRMInstance hv).typeOf 0) i = false := by rfl
lemma hvNRMInstance_a_succ (hv : HVModel) (j : Fin hv.n) (i : Fin (hvNRMInstance hv).m) :
    (hvNRMInstance hv).a ((hvNRMInstance hv).typeOf j.succ) i =
      hv.a j (Fin.cast (hvNRMInstance_m hv) i) := by rfl

/-- Initial no-arrival marginal vanishes (`P(s_1 = 0) = 0`). -/
theorem hv_marginalProb_zero_zero (hv : HVModel) : marginalProb (hvNRMInstance hv) 0 0 = 0 := by
  rw [marginalProb_zero, hvNRMInstance_initDist_zero]

/-- Exact marginal state probability `P(s_t = j) = P(D ≥ t) · λ_{j, t}`. -/
theorem hv_marginalProb_succ (hv : HVModel) (t : ℕ) (j : Fin hv.n) :
    marginalProb (hvNRMInstance hv) t j.succ = arrivalProb hv t * hv.lam t j := by
  induction t generalizing j with
  | zero => rw [marginalProb_zero, hvNRMInstance_initDist_succ, arrivalProb_zero, one_mul]
  | succ t ih =>
    rw [marginalProb_succ, Fin.sum_univ_succ, hvNRMInstance_trans_zero_succ, mul_zero, zero_add]
    simp_rw [ih, hvNRMInstance_trans_succ_succ, mul_mul_mul_comm (arrivalProb hv t),
      ← mul_sum, ← sum_mul, hv.hlam_sum t, one_mul, arrivalProb_mul_survivalRate]

/-- Total arrival probability identity `∑_{j ∈ [n]} P(s_t = j) = P(s_t > 0)`. -/
theorem hv_marginalProb_pos_sum (hv : HVModel) (t : ℕ) :
    ∑ j : Fin hv.n, marginalProb (hvNRMInstance hv) t j.succ = arrivalProb hv t := by
  simp_rw [hv_marginalProb_succ, ← mul_sum, hv.hlam_sum t, mul_one]

lemma hv_marginalProb_zero (hv : HVModel) (t : ℕ) :
    marginalProb (hvNRMInstance hv) t 0 = 1 - arrivalProb hv t := by
  have h1 := sum_marginalProb (hvNRMInstance hv) t
  rw [Fin.sum_univ_succ, hv_marginalProb_pos_sum] at h1; linarith

end HighVarianceModel

/-! ### 2. Upper-Bound Fluid LP (`lp:UF`), Dual (`lp:DualUF`), and Strong Duality -/

section FluidLPDuality

/-- Primal feasibility in the upper-bound fluid LP (`lp:UF`, `const:UF1`–`const:UF2`). -/
def IsUFFeasible (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ) : Prop :=
  (∀ t j, 0 ≤ x t j ∧ x t j ≤ hv.lam t.1 j) ∧
  ∀ i : Fin hv.m, ∑ t : Fin hv.T, ∑ j : Fin hv.n, (if hv.a j i then x t j else 0) ≤ hv.C i
lemma isUFFeasible_def (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ) :
    IsUFFeasible hv x = ((∀ t j, 0 ≤ x t j ∧ x t j ≤ hv.lam t.1 j) ∧ ∀ i : Fin hv.m,
      ∑ t : Fin hv.T, ∑ j : Fin hv.n, (if hv.a j i then x t j else 0) ≤ hv.C i) := by rfl
@[simp, grind =] lemma isUFFeasible_iff {hv : HVModel} {x : Fin hv.T → Fin hv.n → ℝ} :
    IsUFFeasible hv x ↔ (∀ t j, 0 ≤ x t j ∧ x t j ≤ hv.lam t.1 j) ∧ ∀ i : Fin hv.m,
      ∑ t : Fin hv.T, ∑ j : Fin hv.n, (if hv.a j i then x t j else 0) ≤ hv.C i := Iff.rfl

/-- Objective value `∑_{t, j} P(s_t > 0) r_j x_{j, t}` of `lp:UF`. -/
noncomputable def ufObj (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ) : ℝ :=
  ∑ t : Fin hv.T, ∑ j : Fin hv.n, arrivalProb hv t.1 * hv.r j * x t j
lemma ufObj_def (hv : HVModel) (x : Fin hv.T → Fin hv.n → ℝ) :
    ufObj hv x = ∑ t : Fin hv.T, ∑ j : Fin hv.n, arrivalProb hv t.1 * hv.r j * x t j := by rfl

/-- Optimal objective value `V^{UF}` of `lp:UF`. -/
noncomputable def ufLPVal (hv : HVModel) : ℝ := sSup (ufObj hv '' {x | IsUFFeasible hv x})
lemma ufLPVal_def (hv : HVModel) :
    ufLPVal hv = sSup (ufObj hv '' {x | IsUFFeasible hv x}) := by rfl
lemma isUFFeasible_zero (hv : HVModel) : IsUFFeasible hv (fun _ _ ↦ 0) :=
  isUFFeasible_iff.mpr ⟨fun t j ↦ ⟨le_rfl, hv.hlam_nn t.1 j⟩, fun i ↦ by simp [(hv.hC i).le]⟩
lemma ufLPVal_bddAbove (hv : HVModel) :
    BddAbove (ufObj hv '' {x | IsUFFeasible hv x}) := by
  refine ⟨∑ _t : Fin hv.T, ∑ j : Fin hv.n, |hv.r j|, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  refine sum_le_sum fun t _ ↦ sum_le_sum fun j _ ↦ ?_
  have hle : arrivalProb hv t.1 * x t j ≤ 1 := (mul_le_mul (arrivalProb_le_one hv t.1)
    ((hx.1 t j).2.trans (hv.lam_le_one t.1 j)) (hx.1 t j).1 zero_le_one).trans_eq (one_mul 1)
  rw [mul_right_comm]; exact (mul_le_mul_of_nonneg_left (le_abs_self _)
    (mul_nonneg (arrivalProb_nonneg hv t.1) (hx.1 t j).1)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hle)
lemma ufLPVal_nonneg (hv : HVModel) : 0 ≤ ufLPVal hv :=
  le_csSup (ufLPVal_bddAbove hv) ⟨fun _ _ ↦ 0, isUFFeasible_zero hv, by simp [ufObj_def]⟩

/-- Dual feasibility in `lp:DualUF`. -/
def IsDualUFFeasible (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ) : Prop :=
  (∀ t j, 0 ≤ y t j) ∧ (∀ i, 0 ≤ μ i) ∧
  ∀ t j, arrivalProb hv t.1 * hv.r j - ∑ i : Fin hv.m, (if hv.a j i then μ i else 0) ≤ y t j
lemma isDualUFFeasible_def (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ) :
    IsDualUFFeasible hv y μ = ((∀ t j, 0 ≤ y t j) ∧ (∀ i, 0 ≤ μ i) ∧ ∀ t j,
      arrivalProb hv t.1 * hv.r j - ∑ i : Fin hv.m, (if hv.a j i then μ i else 0) ≤ y t j) := by
  rfl
@[simp, grind =] lemma isDualUFFeasible_iff {hv : HVModel} {y : Fin hv.T → Fin hv.n → ℝ}
    {μ : Fin hv.m → ℝ} : IsDualUFFeasible hv y μ ↔ (∀ t j, 0 ≤ y t j) ∧ (∀ i, 0 ≤ μ i) ∧ ∀ t j,
      arrivalProb hv t.1 * hv.r j - ∑ i : Fin hv.m, (if hv.a j i then μ i else 0) ≤ y t j :=
  Iff.rfl

/-- Objective value `∑_{t, j} λ_{j, t} y_{j, t} + ∑_i C_i μ_i` of `lp:DualUF`. -/
noncomputable def dualUFObj (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ) : ℝ :=
  ∑ t : Fin hv.T, ∑ j : Fin hv.n, hv.lam t.1 j * y t j + ∑ i : Fin hv.m, hv.C i * μ i
lemma dualUFObj_def (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ) :
    dualUFObj hv y μ = ∑ t : Fin hv.T, ∑ j : Fin hv.n, hv.lam t.1 j * y t j +
      ∑ i : Fin hv.m, hv.C i * μ i := by rfl

/-- Optimal objective value `V^{Dual}` of `lp:DualUF`. -/
noncomputable def dualUFLPVal (hv : HVModel) : ℝ :=
  sInf {v : ℝ | ∃ y μ, IsDualUFFeasible hv y μ ∧ v = dualUFObj hv y μ}
lemma dualUFLPVal_def (hv : HVModel) : dualUFLPVal hv =
    sInf {v : ℝ | ∃ y μ, IsDualUFFeasible hv y μ ∧ v = dualUFObj hv y μ} := by rfl

private abbrev UFRow (hv : HVModel) : Type := Fin hv.T × Fin hv.n
private abbrev UFVar (hv : HVModel) : Type := (Fin hv.T × Fin hv.n) ⊕ Fin hv.m
private noncomputable def ufMatrix (hv : HVModel) : Matrix (UFRow hv) (UFVar hv) ℝ := Matrix.of
  fun row ↦ Sum.elim (fun c ↦ if row = c then 1 else 0) (fun i ↦ if hv.a row.2 i then 1 else 0)
private noncomputable def ufRHS (hv : HVModel) : UFRow hv → ℝ :=
  fun p ↦ arrivalProb hv p.1.1 * hv.r p.2
private noncomputable def ufCost (hv : HVModel) : UFVar hv → ℝ :=
  Sum.elim (fun p ↦ hv.lam p.1.1 p.2) hv.C
private lemma ufMatrix_mulVec (hv : HVModel) (z : UFVar hv → ℝ) (t : Fin hv.T) (j : Fin hv.n) :
    (ufMatrix hv *ᵥ z) (t, j) =
      z (.inl (t, j)) + ∑ i : Fin hv.m, (if hv.a j i then z (.inr i) else 0) := by
  simp only [ufMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  congr 1
  · simp
  · exact sum_congr rfl fun i _ ↦ by split_ifs <;> simp
private lemma ufMatrix_transpose_mulVec_inr (hv : HVModel) (w : UFRow hv → ℝ) (i : Fin hv.m) :
    ((ufMatrix hv)ᵀ *ᵥ w) (.inr i) =
      ∑ t : Fin hv.T, ∑ j : Fin hv.n, (if hv.a j i then w (t, j) else 0) := by
  simp only [ufMatrix, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
    Sum.elim_inr, Fintype.sum_prod_type]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun j _ ↦ by split_ifs <;> simp
private lemma ufCost_dotProduct (hv : HVModel) (z : UFVar hv → ℝ) :
    ufCost hv ⬝ᵥ z = dualUFObj hv (fun t j ↦ z (.inl (t, j))) (fun i ↦ z (.inr i)) := by
  simp [ufCost, dualUFObj_def, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
private lemma ufRHS_dotProduct (hv : HVModel) (w : UFRow hv → ℝ) :
    ufRHS hv ⬝ᵥ w = ufObj hv (fun t j ↦ w (t, j)) := by
  simp [ufRHS, ufObj_def, dotProduct, Fintype.sum_prod_type]
private lemma isIneqPrimalFeasible_uf_iff (hv : HVModel) (z : UFVar hv → ℝ) :
    IsIneqPrimalFeasible (ufMatrix hv) (ufRHS hv) z ↔
      IsDualUFFeasible hv (fun t j ↦ z (.inl (t, j))) (fun i ↦ z (.inr i)) := by
  rw [isIneqPrimalFeasible_iff, isDualUFFeasible_iff]
  refine ⟨fun ⟨hle, hnn⟩ ↦ ⟨fun t j ↦ hnn (.inl (t, j)), fun i ↦ hnn (.inr i), fun t j ↦ ?_⟩,
    fun ⟨hy, hμ, hle⟩ ↦ ⟨fun ⟨t, j⟩ ↦ ?_, Sum.rec (fun ⟨t, j⟩ ↦ hy t j) hμ⟩⟩
  · have h := hle (t, j); rw [ufMatrix_mulVec, ufRHS] at h; linarith
  · rw [ufMatrix_mulVec, ufRHS]; linarith [hle t j]
private lemma isIneqDualFeasible_uf_iff (hv : HVModel) (w : UFRow hv → ℝ) :
    IsIneqDualFeasible (ufMatrix hv) (ufCost hv) w ↔ IsUFFeasible hv (fun t j ↦ w (t, j)) := by
  have hinl : ∀ t j, ((ufMatrix hv)ᵀ *ᵥ w) (.inl (t, j)) = w (t, j) :=
    fun t j ↦ by simp [ufMatrix, Matrix.mulVec, dotProduct]
  rw [isIneqDualFeasible_iff, isUFFeasible_iff, Sum.forall, Prod.forall]
  refine ⟨fun ⟨hle, hnn⟩ ↦ ⟨fun t j ↦ ⟨hnn (t, j), by simpa [hinl, ufCost] using hle.1 t j⟩,
      fun i ↦ by simpa [ufMatrix_transpose_mulVec_inr, ufCost] using hle.2 i⟩,
    fun ⟨hlam, hC⟩ ↦ ⟨⟨fun t j ↦ by simpa [hinl, ufCost] using (hlam t j).2,
      fun i ↦ by simpa [ufMatrix_transpose_mulVec_inr, ufCost] using hC i⟩,
      fun p ↦ (hlam p.1 p.2).1⟩⟩
private lemma uf_primal_feas (hv : HVModel) :
    ∃ z : UFVar hv → ℝ, IsIneqPrimalFeasible (ufMatrix hv) (ufRHS hv) z :=
  ⟨Sum.elim (fun p ↦ max (arrivalProb hv p.1.1 * hv.r p.2) 0) (fun _ ↦ 0),
    (isIneqPrimalFeasible_uf_iff hv _).mpr ⟨fun _ _ ↦ le_max_right _ _, fun _ ↦ le_rfl,
      fun _ _ ↦ by simp⟩⟩
private lemma uf_dual_feas (hv : HVModel) :
    ∃ w : UFRow hv → ℝ, IsIneqDualFeasible (ufMatrix hv) (ufCost hv) w :=
  ⟨fun _ ↦ 0, (isIneqDualFeasible_uf_iff hv _).mpr (isUFFeasible_zero hv)⟩
private lemma uf_dual_img (hv : HVModel) : ((fun x ↦ ufRHS hv ⬝ᵥ x) ''
    {w : UFRow hv → ℝ | IsIneqDualFeasible (ufMatrix hv) (ufCost hv) w}) =
    ufObj hv '' {x | IsUFFeasible hv x} := Set.ext fun _ ↦
  ⟨fun ⟨w, hw, h⟩ ↦ ⟨fun t j ↦ w (t, j), (isIneqDualFeasible_uf_iff hv w).mp hw,
      (ufRHS_dotProduct hv w).symm.trans h⟩,
    fun ⟨x, hx, h⟩ ↦ ⟨fun p ↦ x p.1 p.2, (isIneqDualFeasible_uf_iff hv _).mpr hx,
      (ufRHS_dotProduct hv _).trans h⟩⟩

/-- Strong LP duality between `lp:UF` and `lp:DualUF`: `V^{UF} = V^{Dual}`. -/
theorem ufLPVal_eq_dualUFLPVal (hv : HVModel) : ufLPVal hv = dualUFLPVal hv := by
  have himgP : ((fun x ↦ ufCost hv ⬝ᵥ x) '' {z : UFVar hv → ℝ | IsIneqPrimalFeasible
      (ufMatrix hv) (ufRHS hv) z}) =
      {v : ℝ | ∃ y μ, IsDualUFFeasible hv y μ ∧ v = dualUFObj hv y μ} := Set.ext fun _ ↦
    ⟨fun ⟨z, hz, h⟩ ↦ ⟨fun t j ↦ z (.inl (t, j)), fun i ↦ z (.inr i),
        (isIneqPrimalFeasible_uf_iff hv z).mp hz, h.symm.trans (ufCost_dotProduct hv z)⟩,
      fun ⟨y, μ, h, h2⟩ ↦ ⟨Sum.elim (Function.uncurry y) μ,
        (isIneqPrimalFeasible_uf_iff hv _).mpr h,
        by simpa [h2] using ufCost_dotProduct hv (Sum.elim (Function.uncurry y) μ)⟩⟩
  rw [ufLPVal_def, dualUFLPVal_def, ← himgP, ← uf_dual_img hv]
  exact (sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible
    (uf_primal_feas hv) (uf_dual_feas hv)).symm

/-- Simultaneous existence of primal optimal `x*` and dual optimal `(y*, μ*)` with zero gap. -/
theorem exists_uf_primal_and_dual_optimal (hv : HVModel) :
    ∃ (x : Fin hv.T → Fin hv.n → ℝ) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ),
      IsUFFeasible hv x ∧ IsDualUFFeasible hv y μ ∧
        ufObj hv x = ufLPVal hv ∧ dualUFObj hv y μ = ufLPVal hv := by
  obtain ⟨z, w, hzOpt, hwOpt, hEq⟩ := exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
    (uf_primal_feas hv) (uf_dual_feas hv)
  have hObjW : ufObj hv (fun t j ↦ w (t, j)) = ufLPVal hv := by
    have h := hwOpt.dotProduct_eq_sSup; rw [uf_dual_img hv, ← ufLPVal_def] at h
    rw [← ufRHS_dotProduct, h]
  refine ⟨fun t j ↦ w (t, j), fun t j ↦ z (.inl (t, j)), fun i ↦ z (.inr i),
    (isIneqDualFeasible_uf_iff hv w).mp hwOpt.isIneqDualFeasible,
    (isIneqPrimalFeasible_uf_iff hv z).mp hzOpt.isIneqPrimalFeasible, hObjW, ?_⟩
  rw [← ufCost_dotProduct, hEq, ufRHS_dotProduct, hObjW]

end FluidLPDuality

/-! ### 3. Repaired ADP–Fluid LP Comparison (`adpLPVal ≤ (1 + 1 / min_i C_i) V^{UF}`) -/

section ADPLPComparison

/-- Dual-derived ADP slope parameters `β̂^t_i(j+1) = μ_i / P(s_t > 0)`. -/
noncomputable def hvADPBeta (hv : HVModel) (μ : Fin hv.m → ℝ) (t : Fin (hvNRMInstance hv).T)
    (i : Fin (hvNRMInstance hv).m) : Fin (hv.n + 1) → ℝ := Fin.cases 0 fun _ ↦
  @ite ℝ (arrivalProb hv t.1 = 0) (Classical.propDecidable _) 0
    (μ (Fin.cast (hvNRMInstance_m hv) i) / arrivalProb hv t.1)
lemma hvADPBeta_zero (hv : HVModel) (μ : Fin hv.m → ℝ) (t : Fin (hvNRMInstance hv).T)
    (i : Fin (hvNRMInstance hv).m) : hvADPBeta hv μ t i 0 = 0 := by rw [hvADPBeta, Fin.cases_zero]
lemma hvADPBeta_succ (hv : HVModel) (μ : Fin hv.m → ℝ) (t : Fin (hvNRMInstance hv).T)
    (i : Fin (hvNRMInstance hv).m) (j : Fin hv.n) : hvADPBeta hv μ t i j.succ =
      @ite ℝ (arrivalProb hv t.1 = 0) (Classical.propDecidable _) 0
        (μ (Fin.cast (hvNRMInstance_m hv) i) / arrivalProb hv t.1) := by
  rw [hvADPBeta, Fin.cases_succ]
lemma hvADPBeta_nonneg (hv : HVModel) {μ : Fin hv.m → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    (t : Fin (hvNRMInstance hv).T) (i : Fin (hvNRMInstance hv).m) (s : Fin (hv.n + 1)) :
    0 ≤ hvADPBeta hv μ t i s := by
  classical
  refine Fin.cases (by rw [hvADPBeta_zero]) (fun _ ↦ ?_) s
  rw [hvADPBeta_succ]; split_ifs
  exacts [le_rfl, div_nonneg (hμ _) (arrivalProb_nonneg hv t.1)]

/-- Auxiliary backward recursion for `θ̂^t` (`eqn:043102` with last-active-period repair). -/
noncomputable def hvADPThetaAux (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ)
    (μ : Fin hv.m → ℝ) (t : ℕ) : Fin (hv.n + 1) → ℝ :=
  if ht : t < hv.T then Fin.cases 0 fun j ↦
    @ite ℝ (arrivalProb hv t = 0) (Classical.propDecidable _) (posPart (hv.r j))
      (@ite ℝ (t + 1 < hv.T ∧ 0 < arrivalProb hv (t + 1)) (Classical.propDecidable _)
        (y ⟨t, ht⟩ j / arrivalProb hv t + survivalRate hv t *
          ∑ j' : Fin hv.n, hv.lam (t + 1) j' * hvADPThetaAux hv y μ (t + 1) j'.succ)
        ((y ⟨t, ht⟩ j + ∑ i : Fin hv.m, if hv.a j i then μ i else 0) / arrivalProb hv t))
  else fun _ ↦ 0
termination_by hv.T - t

/-- Dual-derived ADP intercept parameters `θ̂^t` (`eqn:043102`, repaired at last active period).
-/
noncomputable def hvADPTheta (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ)
    (t : Fin (hvNRMInstance hv).T) : Fin (hv.n + 1) → ℝ := hvADPThetaAux hv y μ t.1
lemma hvADPThetaAux_zero_state (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ)
    (μ : Fin hv.m → ℝ) (t : ℕ) : hvADPThetaAux hv y μ t 0 = 0 := by
  classical
  (conv_lhs => rw [hvADPThetaAux]); by_cases ht : t < hv.T <;> simp [ht]
lemma hvADPThetaAux_succ (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ)
    {t : ℕ} (ht : t < hv.T) (j : Fin hv.n) :
    hvADPThetaAux hv y μ t j.succ =
      @ite ℝ (arrivalProb hv t = 0) (Classical.propDecidable _) (posPart (hv.r j))
        (@ite ℝ (t + 1 < hv.T ∧ 0 < arrivalProb hv (t + 1)) (Classical.propDecidable _)
          (y ⟨t, ht⟩ j / arrivalProb hv t + survivalRate hv t *
            ∑ j' : Fin hv.n, hv.lam (t + 1) j' * hvADPThetaAux hv y μ (t + 1) j'.succ)
          ((y ⟨t, ht⟩ j + ∑ i : Fin hv.m, if hv.a j i then μ i else 0) / arrivalProb hv t)) := by
  (conv_lhs => rw [hvADPThetaAux]); simp only [ht, ↓reduceDIte, Fin.cases_succ]
lemma hvADPTheta_zero_state (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ)
    (t : Fin (hvNRMInstance hv).T) :
    hvADPTheta hv y μ t 0 = 0 := hvADPThetaAux_zero_state hv y μ t.1
lemma hvADPTheta_succ (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ)
    (t : Fin (hvNRMInstance hv).T) (j : Fin hv.n) :
    hvADPTheta hv y μ t j.succ = hvADPThetaAux hv y μ t.1 j.succ := by rfl
lemma hvADPThetaAux_nonneg (hv : HVModel) {y : Fin hv.T → Fin hv.n → ℝ} {μ : Fin hv.m → ℝ}
    (hy : ∀ t j, 0 ≤ y t j) (hμ : ∀ i, 0 ≤ μ i) (t : ℕ) (s : Fin (hv.n + 1)) :
    0 ≤ hvADPThetaAux hv y μ t s := by
  classical
  induction d : hv.T - t generalizing t s with
  | zero => rw [hvADPThetaAux, dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by omega))]
  | succ _ ih =>
    have ht : t < hv.T := by omega
    refine Fin.cases (by rw [hvADPThetaAux_zero_state]) (fun j ↦ ?_) s
    rw [hvADPThetaAux_succ hv y μ ht]; split_ifs
    exacts [posPart_nonneg _,
      add_nonneg (div_nonneg (hy ⟨t, ht⟩ j) (arrivalProb_nonneg hv t))
        (mul_nonneg (survivalRate_nonneg hv t) (sum_nonneg fun j' _ ↦
          mul_nonneg (hv.hlam_nn (t + 1) j') (ih (t + 1) j'.succ (by omega)))),
      div_nonneg (add_nonneg (hy ⟨t, ht⟩ j) (sum_nonneg fun i _ ↦ by
        split_ifs <;> [exact hμ i; exact le_rfl])) (arrivalProb_nonneg hv t)]

private lemma nextBeta_zero_state (hv : HVModel) (μ : Fin hv.m → ℝ)
    (t : Fin (hvNRMInstance hv).T) (i : Fin (hvNRMInstance hv).m) :
    nextBeta (hvNRMInstance hv) (hvADPBeta hv μ) t i 0 = 0 := by
  by_cases h : t.1 + 1 < (hvNRMInstance hv).T
  exacts [by rw [nextBeta_of_lt _ _ h, hvADPBeta_zero], nextBeta_of_le _ _ (not_lt.mp h) _ _]
private lemma nextTheta_zero_state (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ) (μ : Fin hv.m → ℝ)
    (t : Fin (hvNRMInstance hv).T) : nextTheta (hvNRMInstance hv) (hvADPTheta hv y μ) t 0 = 0 := by
  by_cases h : t.1 + 1 < (hvNRMInstance hv).T
  exacts [by rw [nextTheta_of_lt _ _ h, hvADPTheta_zero_state], nextTheta_of_le _ _ (not_lt.mp h) _]

private lemma sum_trans_nextBeta_succ (hv : HVModel) (μ : Fin hv.m → ℝ)
    (t : Fin (hvNRMInstance hv).T) (i : Fin (hvNRMInstance hv).m) (j : Fin hv.n) :
    (∑ s' : Fin (hv.n + 1), ((hvNRMInstance hv).trans t.1 j.succ s').toReal *
        nextBeta (hvNRMInstance hv) (hvADPBeta hv μ) t i s') =
      @ite ℝ (t.1 + 1 < hv.T ∧ 0 < arrivalProb hv (t.1 + 1)) (Classical.propDecidable _)
        (μ (Fin.cast (hvNRMInstance_m hv) i) / arrivalProb hv t.1) 0 := by
  classical
  rw [Fin.sum_univ_succ, nextBeta_zero_state, mul_zero, zero_add]
  by_cases hc : t.1 + 1 < hv.T ∧ 0 < arrivalProb hv (t.1 + 1)
  · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hn ↦ absurd hc hn]
    have hp0 := lt_of_lt_of_le hc.2 (arrivalProb_antitone hv (Nat.le_succ t.1))
    simp_rw [hvNRMInstance_trans_succ_succ, nextBeta_of_lt _ _ hc.1, hvADPBeta_succ,
      ite_eq_right_iff.mpr fun h ↦ absurd h hc.2.ne', ← sum_mul, ← mul_sum,
      hv.hlam_sum (t.1 + 1), mul_one]
    field_simp [hp0.ne', hc.2.ne']; rw [← arrivalProb_mul_survivalRate hv t.1]; ring
  · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hy ↦ absurd hy hc]
    refine sum_eq_zero fun j' _ ↦ ?_
    by_cases hlt : t.1 + 1 < (hvNRMInstance hv).T
    · have hp0 := le_antisymm (not_lt.mp fun hp ↦ hc ⟨hlt, hp⟩) (arrivalProb_nonneg hv _)
      rw [nextBeta_of_lt _ _ hlt, hvADPBeta_succ, ite_eq_left_iff.mpr (by simp [hp0]), mul_zero]
    · rw [nextBeta_of_le _ _ (not_lt.mp hlt), mul_zero]

private lemma sum_trans_nextTheta_succ (hv : HVModel) (y : Fin hv.T → Fin hv.n → ℝ)
    (μ : Fin hv.m → ℝ) (t : Fin (hvNRMInstance hv).T) (j : Fin hv.n) :
    (∑ s' : Fin (hv.n + 1), ((hvNRMInstance hv).trans t.1 j.succ s').toReal *
        nextTheta (hvNRMInstance hv) (hvADPTheta hv y μ) t s') =
      @ite ℝ (t.1 + 1 < hv.T ∧ 0 < arrivalProb hv (t.1 + 1)) (Classical.propDecidable _)
        (survivalRate hv t.1 * ∑ j' : Fin hv.n,
          hv.lam (t.1 + 1) j' * hvADPThetaAux hv y μ (t.1 + 1) j'.succ) 0 := by
  classical
  rw [Fin.sum_univ_succ, nextTheta_zero_state, mul_zero, zero_add]
  by_cases hc : t.1 + 1 < hv.T ∧ 0 < arrivalProb hv (t.1 + 1)
  · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hn ↦ absurd hc hn, mul_sum]
    refine sum_congr rfl fun j' _ ↦ ?_
    rw [hvNRMInstance_trans_succ_succ, nextTheta_of_lt _ _ hc.1, hvADPTheta_succ]; ring
  · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hy ↦ absurd hy hc]
    refine sum_eq_zero fun j' _ ↦ ?_
    by_cases hlt : t.1 + 1 < (hvNRMInstance hv).T
    · have hp0 := le_antisymm (not_lt.mp fun hp ↦ hc ⟨hlt, hp⟩) (arrivalProb_nonneg hv _)
      have hs0 : survivalRate hv t.1 = 0 := by
        rw [survivalRate_def]; split_ifs <;> [rfl; rw [hp0, zero_div]]
      rw [hvNRMInstance_trans_succ_succ, hs0, zero_mul, zero_mul]
    · rw [nextTheta_of_le _ _ (not_lt.mp hlt), mul_zero]

/-- Dual-derived `(hvADPTheta, hvADPBeta)` is feasible in `lp:ADP` (`isADPFeasible_def`). -/
theorem isADPFeasible_hvADP (hv : HVModel) {y : Fin hv.T → Fin hv.n → ℝ} {μ : Fin hv.m → ℝ}
    (hdual : IsDualUFFeasible hv y μ) :
    IsADPFeasible (hvNRMInstance hv) (hvADPTheta hv y μ) (hvADPBeta hv μ) := by
  classical
  obtain ⟨hy, hμ, hcon⟩ := hdual; rw [isADPFeasible_def]
  refine ⟨fun t s ↦ hvADPThetaAux_nonneg hv hy hμ t.1 s,
    fun t i s ↦ hvADPBeta_nonneg hv hμ t i s, fun t s ↦ Fin.cases ?_ (fun j ↦ ?_) s⟩
  · have hz0 : ∀ f : Fin (hv.n + 1) → ℝ, f 0 = 0 →
        (∑ s', ((hvNRMInstance hv).trans t.1 0 s').toReal * f s') = 0 := fun f hf ↦ by
      rw [Fin.sum_univ_succ, hf, mul_zero, zero_add]
      exact sum_eq_zero fun _ _ ↦ by rw [hvNRMInstance_trans_zero_succ, zero_mul]
    simp_rw [hvNRMInstance_r_zero, reqVal_apply, hvNRMInstance_a_zero]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, sum_const_zero, mul_zero, sub_zero,
      posPart_apply, max_self, zero_add]
    rw [hz0 _ (nextTheta_zero_state hv y μ t), hvADPTheta_zero_state, sub_zero]
    exact sum_nonpos fun i _ ↦ by
      rw [hz0 _ (nextBeta_zero_state hv μ t i), hvADPBeta_zero, sub_self, max_self, mul_zero]
  · have hcomm : (∑ s', ((hvNRMInstance hv).trans t.1 j.succ s').toReal * ∑ i,
        reqVal (hvNRMInstance hv) ((hvNRMInstance hv).typeOf j.succ) i *
          nextBeta (hvNRMInstance hv) (hvADPBeta hv μ) t i s') = ∑ i,
        reqVal (hvNRMInstance hv) ((hvNRMInstance hv).typeOf j.succ) i * ∑ s',
          ((hvNRMInstance hv).trans t.1 j.succ s').toReal *
            nextBeta (hvNRMInstance hv) (hvADPBeta hv μ) t i s' := by
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    rw [hcomm, hvNRMInstance_r_succ, hvADPTheta_succ, hvADPThetaAux_succ hv y μ t.2]
    simp_rw [sum_trans_nextBeta_succ, sum_trans_nextTheta_succ, hvADPBeta_succ]
    by_cases hp0 : arrivalProb hv t.1 = 0
    · have hnot : ¬ (t.1 + 1 < hv.T ∧ 0 < arrivalProb hv (t.1 + 1)) :=
        fun h ↦ by linarith [arrivalProb_antitone hv (Nat.le_succ t.1), h.2]
      simp [hp0, hnot]
    · have hp_pos := lt_of_le_of_ne (arrivalProb_nonneg hv t.1) (Ne.symm hp0)
      have hμ_eq : (∑ i : Fin (hvNRMInstance hv).m, reqVal (hvNRMInstance hv)
          ((hvNRMInstance hv).typeOf j.succ) i * (μ (Fin.cast (hvNRMInstance_m hv) i) /
            arrivalProb hv t.1)) =
          (∑ i : Fin hv.m, if hv.a j i then μ i else 0) / arrivalProb hv t.1 := by
        rw [sum_div]; refine Fintype.sum_equiv (finCongr (hvNRMInstance_m hv)) _ _ fun i ↦ ?_
        rw [reqVal_apply, hvNRMInstance_a_succ, finCongr_apply]; split_ifs <;> ring
      simp_rw [ite_eq_right_iff.mpr fun hy' ↦ absurd hy' hp0]
      by_cases hcond : t.1 + 1 < hv.T ∧ 0 < arrivalProb hv (t.1 + 1)
      · simp_rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hn ↦
          absurd hcond hn]; rw [hμ_eq]
        simp_rw [sub_self, show posPart 0 = 0 by rw [posPart_apply, max_self], mul_zero,
          sum_const_zero, add_zero, add_sub_cancel_right]
        refine posPart_le_iff.mpr ⟨?_, div_nonneg (hy ⟨t.1, t.2⟩ j) hp_pos.le⟩
        have hc := hcon ⟨t.1, t.2⟩ j
        rw [le_div_iff₀ hp_pos, sub_mul, div_mul_cancel₀ _ hp_pos.ne']; linarith
      · simp_rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hy' ↦
            absurd hy' hcond, mul_zero, sum_const_zero, sub_zero, zero_sub]
        have hneg : ∀ i : Fin (hvNRMInstance hv).m, posPart
            (-(μ (Fin.cast (hvNRMInstance_m hv) i) / arrivalProb hv t.1)) = 0 := fun i ↦ by
          rw [posPart_apply, max_eq_right (neg_nonpos.mpr (div_nonneg (hμ _) hp_pos.le))]
        simp_rw [hneg, mul_zero, sum_const_zero, add_zero]
        exact posPart_le_iff.mpr ⟨(le_div_iff₀ hp_pos).mpr (by linarith [hcon ⟨t.1, t.2⟩ j]),
          div_nonneg (add_nonneg (hy ⟨t.1, t.2⟩ j) (sum_nonneg fun i _ ↦ by
            split_ifs <;> [exact hμ i; exact le_rfl])) hp_pos.le⟩

private lemma hvADPThetaAux_weighted_sum_le (hv : HVModel) {y : Fin hv.T → Fin hv.n → ℝ}
    {μ : Fin hv.m → ℝ} (hy : ∀ t j, 0 ≤ y t j) (hμ : ∀ i, 0 ≤ μ i) :
    ∀ (t : ℕ) (_ht : t < hv.T), 0 < arrivalProb hv t →
      arrivalProb hv t * ∑ j : Fin hv.n, hv.lam t j * hvADPThetaAux hv y μ t j.succ ≤
        (∑ u : Fin hv.T, if t ≤ u.1 then ∑ j : Fin hv.n, hv.lam u.1 j * y u j else 0) +
          ∑ i : Fin hv.m, μ i := by
  classical
  intro t; induction d : hv.T - t generalizing t with
  | zero => intro ht _; omega
  | succ _ ih =>
    intro ht hp_pos; by_cases hcond : t + 1 < hv.T ∧ 0 < arrivalProb hv (t + 1)
    · have hlhs : arrivalProb hv t * ∑ j, hv.lam t j * hvADPThetaAux hv y μ t j.succ =
          (∑ j, hv.lam t j * y ⟨t, ht⟩ j) + arrivalProb hv (t + 1) *
            ∑ j', hv.lam (t + 1) j' * hvADPThetaAux hv y μ (t + 1) j'.succ := by
        rw [mul_sum]; simp_rw [hvADPThetaAux_succ hv y μ ht,
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp_pos.ne',
          @ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hn ↦ absurd hcond hn,
          mul_add, sum_add_distrib]; congr 1
        · exact sum_congr rfl fun j _ ↦ by
            rw [mul_left_comm (arrivalProb hv t), mul_div_cancel₀ _ hp_pos.ne']
        · simp_rw [← mul_assoc]; rw [← sum_mul]
          simp_rw [mul_right_comm (arrivalProb hv t), ← mul_sum, hv.hlam_sum t, mul_one,
            arrivalProb_mul_survivalRate]
      have hsplit : (∑ u : Fin hv.T, if t ≤ u.1 then ∑ j, hv.lam u.1 j * y u j else 0) =
          (∑ j, hv.lam t j * y ⟨t, ht⟩ j) +
            ∑ u : Fin hv.T, if t + 1 ≤ u.1 then ∑ j, hv.lam u.1 j * y u j else 0 := by
        let g : Fin hv.T → ℝ := fun u ↦ ∑ j, hv.lam u.1 j * y u j
        rw [← add_sum_erase _ (fun u ↦ if t ≤ u.1 then g u else 0) (mem_univ (⟨t, ht⟩ : Fin hv.T)),
          ← add_sum_erase _ (fun u ↦ if t + 1 ≤ u.1 then g u else 0) (mem_univ ⟨t, ht⟩)]
        dsimp; simp only [le_rfl, ↓reduceIte, show ¬ t + 1 ≤ t by omega, zero_add]
        refine congrArg _ (sum_congr rfl fun u hu ↦ ?_)
        have hne : u.1 ≠ t := Fin.val_ne_of_ne (mem_erase.mp hu).1
        simp [show t ≤ u.1 ↔ t + 1 ≤ u.1 by omega]
      linarith [hlhs, ih (t + 1) (by omega) hcond.1 hcond.2, hsplit]
    · have hlhs : arrivalProb hv t * ∑ j, hv.lam t j * hvADPThetaAux hv y μ t j.succ =
          (∑ j, hv.lam t j * y ⟨t, ht⟩ j) +
            ∑ i, μ i * ∑ j, if hv.a j i then hv.lam t j else 0 := by
        simp_rw [hvADPThetaAux_succ hv y μ ht, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hp_pos.ne',
          @ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun hy' ↦ absurd hy' hcond,
          mul_sum, mul_left_comm (arrivalProb hv t), mul_div_cancel₀ _ hp_pos.ne', mul_add,
          sum_add_distrib]
        refine congrArg _ ?_; simp_rw [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      have hμ_le : (∑ i, μ i * ∑ j, if hv.a j i then hv.lam t j else 0) ≤ ∑ i, μ i :=
        sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ by
          split_ifs <;> [exact le_rfl; exact hv.hlam_nn t j]) (hμ i)).trans_eq
            (by rw [hv.hlam_sum t, mul_one])
      have hsingle : (∑ j, hv.lam t j * y ⟨t, ht⟩ j) ≤
          ∑ u : Fin hv.T, if t ≤ u.1 then ∑ j, hv.lam u.1 j * y u j else 0 := by
        simpa using single_le_sum (f := fun u : Fin hv.T ↦
          if t ≤ u.1 then ∑ j, hv.lam u.1 j * y u j else 0) (fun u _ ↦ by
          by_cases hu : t ≤ u.1 <;> simp [hu, sum_nonneg,
            fun j ↦ mul_nonneg (hv.hlam_nn u.1 j) (hy u j)]) (mem_univ ⟨t, ht⟩)
      linarith

/-- Comparison between `adpObj` at `(hvADPTheta, hvADPBeta)` and `dualUFObj` + `∑_i μ_i`. -/
theorem adpObj_hvADP_le (hv : HVModel) {y : Fin hv.T → Fin hv.n → ℝ} {μ : Fin hv.m → ℝ}
    (hdual : IsDualUFFeasible hv y μ) :
    adpObj (hvNRMInstance hv) (hvADPTheta hv y μ) (hvADPBeta hv μ) ≤
      dualUFObj hv y μ + ∑ i : Fin hv.m, μ i := by
  classical
  obtain ⟨hy, hμ, _⟩ := hdual; rw [adpObj_def, dualUFObj_def]; split_ifs with hT
  · rw [Fin.sum_univ_succ, hvNRMInstance_initDist_zero, zero_mul, zero_add]
    have h0ne : arrivalProb hv 0 ≠ 0 := arrivalProb_zero hv ▸ one_ne_zero
    simp_rw [hvNRMInstance_initDist_succ, hvADPTheta_succ, hvADPBeta_succ,
      ite_eq_right_iff.mpr fun h ↦ absurd h h0ne, arrivalProb_zero, div_one, mul_add,
      sum_add_distrib]
    have hθ := hvADPThetaAux_weighted_sum_le hv hy hμ 0 hT (arrivalProb_zero hv ▸ one_pos)
    rw [arrivalProb_zero, one_mul, sum_congr rfl fun u _ ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le u.1) h] at hθ
    have hβs : (∑ j : Fin hv.n, hv.lam 0 j * ∑ i : Fin (hvNRMInstance hv).m,
        (hvNRMInstance hv).C i * μ (Fin.cast (hvNRMInstance_m hv) i)) = ∑ i, hv.C i * μ i := by
      rw [← sum_mul, hv.hlam_sum 0, one_mul]; rfl
    rw [hβs]; linarith
  · have hz : ∑ t : Fin hv.T, ∑ j : Fin hv.n, hv.lam t.1 j * y t j = 0 :=
      sum_eq_zero fun t _ ↦ absurd (lt_of_le_of_lt (Nat.zero_le _) t.2) hT
    rw [hz, zero_add]; exact add_nonneg (sum_nonneg fun i _ ↦
      mul_nonneg (hv.hC i).le (hμ i)) (sum_nonneg fun i _ ↦ hμ i)

/-- **Repaired LP Comparison (`prop:tightUB`, `hm : 0 < hv.m`)**:
`adpLPVal (hvNRMInstance hv) ≤ (1 + 1 / minCap hv) * ufLPVal hv`. -/
theorem adpLPVal_le_one_add_inv_mul_ufLPVal (hv : HVModel) (hm : 0 < hv.m) :
    adpLPVal (hvNRMInstance hv) ≤ (1 + 1 / minCap hv) * ufLPVal hv := by
  obtain ⟨_, y, μ, -, hdual, -, hDualEq⟩ := exists_uf_primal_and_dual_optimal hv
  have hadp := (adpLPVal_le_adpObj (hvNRMInstance hv) (isADPFeasible_hvADP hv hdual)).trans
    (adpObj_hvADP_le hv hdual)
  have hμ_sum : minCap hv * ∑ i : Fin hv.m, μ i ≤ dualUFObj hv y μ := by
    rw [mul_sum, dualUFObj_def]
    exact (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (minCap_le hv i)
      (hdual.2.1 i)).trans (le_add_of_nonneg_left (sum_nonneg fun t _ ↦
        sum_nonneg fun j _ ↦ mul_nonneg (hv.hlam_nn t.1 j) (hdual.1 t j)))
  have hdiv : ∑ i, μ i ≤ dualUFObj hv y μ / minCap hv :=
    (le_div_iff₀ (minCap_pos hv hm)).mpr (by linarith)
  rw [hDualEq] at hadp hdiv
  linarith [show (1 + 1 / minCap hv) * ufLPVal hv = ufLPVal hv + ufLPVal hv / minCap hv by ring]

/-- Degenerate `hv.m = 0` LP comparison: `adpLPVal (hvNRMInstance hv) ≤ ufLPVal hv`. -/
theorem adpLPVal_le_ufLPVal_of_m_eq_zero (hv : HVModel) (hm : hv.m = 0) :
    adpLPVal (hvNRMInstance hv) ≤ ufLPVal hv := by
  obtain ⟨_, y, μ, -, hdual, -, hDualEq⟩ := exists_uf_primal_and_dual_optimal hv
  have hadp := (adpLPVal_le_adpObj (hvNRMInstance hv) (isADPFeasible_hvADP hv hdual)).trans
    (adpObj_hvADP_le hv hdual)
  have hμ0 : ∑ i : Fin hv.m, μ i = 0 := sum_eq_zero fun i _ ↦ absurd i.2 (by omega)
  linarith [hadp, hμ0, hDualEq]

end ADPLPComparison

attribute [nolint defsWithUnderscore]
  HVModel.T HVModel.m HVModel.n HVModel.C HVModel.r HVModel.a HVModel.D HVModel.lam minCap
  arrivalProb survivalRate hvInitDist hvTrans hvNRMInstance IsUFFeasible ufObj ufLPVal
  IsDualUFFeasible dualUFObj dualUFLPVal hvADPBeta hvADPThetaAux hvADPTheta

end Papers.arxiv_2305_05829
