module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangfeng Wang, Hongteng Xu, Moyi Yang,
   "Decentralized Entropic Optimal Transport for Distributed Distribution Comparison",
   arXiv:2301.12065, https://arxiv.org/abs/2301.12065. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.OnlineLearning.OnlineGradientDescent
public import Papers.arxiv_2301_12065.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MRBCD Algorithm, Assumption 3 Analysis, and Lemma 1 (`le:algorithm-error`)

This file formalizes Algorithm 2 (`Algo-MRBCD`, `main.tex:884-901`), the unconstrained
inconsistency analysis of Assumption 3 (`main.tex:946`), and Lemma 1 (`le:algorithm-error`,
`main.tex:949-962`) of Wang, Xu, and Yang (`arXiv:2301.12065`).

## Main definitions

* `Papers.arxiv_2301_12065.DualSpace`, `Papers.arxiv_2301_12065.dualObj`,
  `Papers.arxiv_2301_12065.fullGrad`: Euclidean joint dual variable space `ℝ^N × ℝ^M`, the
  sample-based dual objective `F_ε(u, v; K, E)`, and its exact gradient.
* `Papers.arxiv_2301_12065.MRBCDStep`, `Papers.arxiv_2301_12065.mrbcdStepWeight`,
  `Papers.arxiv_2301_12065.mrbcdTrajWeight`, `Papers.arxiv_2301_12065.mrbcdStochGrad`,
  `Papers.arxiv_2301_12065.mrbcdIter`, `Papers.arxiv_2301_12065.mrbcdAvg`: formalization of
  Algorithm 2 (`Algo-MRBCD`, `main.tex:884-901`) and its projected variant via
  `Cslib.MachineLearning.OnlineLearning.OCO.ogd`.

## Main results

* `Papers.arxiv_2301_12065.dualObj_first_order_concave`: exact first-order concavity inequality
  for `F_ε(·; K, E)`.
* `Papers.arxiv_2301_12065.assumption3_inconsistent_unconstrained`: global gradient boundedness
  (Assumption 3) and global optimality on unconstrained `ℝ^N × ℝ^M` are mutually inconsistent.
* `Papers.arxiv_2301_12065.mrbcdStochGrad_unbiased`: exact unbiasedness of Algorithm 2's
  mini-batch block gradient (`𝔼[g_MRBCD] = L · ∇ F_ε`) for every `IsCommProtocol E`.
* `Papers.arxiv_2301_12065.le_algorithm_error`: Lemma 1 (`le:algorithm-error`, `main.tex:958`)
  with explicit Wang–Banerjee step size on any closed convex domain `C` containing an optimum.
* `Papers.arxiv_2301_12065.le_algorithm_error_diminishing`: `O(1/√t)` convergence under
  Algorithm 2's diminishing step size `η_s = η / √(s + 1)` on bounded convex domains.
-/

namespace Papers.arxiv_2301_12065

open Cslib.MachineLearning.OnlineLearning.OCO Real
open scoped BigOperators RealInnerProductSpace

noncomputable section

public section

/-! ### Euclidean joint dual variable space and exact concavity -/

/-- Joint Euclidean space `ℝ^N × ℝ^M` of all source and target sample dual potentials. -/
abbrev DualSpace {I J : ℕ} (N : Fin I → ℕ) (M : Fin J → ℕ) : Type :=
  EuclideanSpace ℝ (SrcIdx N ⊕ TgtIdx M)

/-- Source dual potential component `u : SrcIdx N → ℝ` of `z ∈ DualSpace N M`. -/
def dualU {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (z : DualSpace N M) : SrcIdx N → ℝ :=
  fun a ↦ z (Sum.inl a)

/-- Target dual potential component `v : TgtIdx M → ℝ` of `z ∈ DualSpace N M`. -/
def dualV {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (z : DualSpace N M) : TgtIdx M → ℝ :=
  fun b ↦ z (Sum.inr b)

/-- Coordinate formula for `dualU`. -/
theorem dualU_apply {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (z : DualSpace N M)
    (a : SrcIdx N) : dualU z a = z (Sum.inl a) :=
  (rfl)

/-- Coordinate formula for `dualV`. -/
theorem dualV_apply {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (z : DualSpace N M)
    (b : TgtIdx M) : dualV z b = z (Sum.inr b) :=
  (rfl)

/-- Pack `(u, v)` into `DualSpace N M`. -/
def mkDual {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) : DualSpace N M :=
  WithLp.toLp 2 (Sum.elim u v)

@[simp]
theorem dualU_mkDual {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) : dualU (mkDual u v) = u :=
  (rfl)

@[simp]
theorem dualV_mkDual {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) : dualV (mkDual u v) = v :=
  (rfl)

@[simp]
theorem mkDual_dualU_dualV {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (z : DualSpace N M) :
    mkDual (dualU z) (dualV z) = z := by
  ext k
  cases k <;> rfl

/-- Coordinatewise evaluation of a finite sum in `DualSpace N M`. -/
theorem dualSpace_finset_sum_apply {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → DualSpace N M) (k : SrcIdx N ⊕ TgtIdx M) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Inner product formula on `DualSpace N M` split into source and target sums. -/
theorem inner_dualSpace {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (z₁ z₂ : DualSpace N M) :
    inner ℝ z₁ z₂ =
      ∑ a : SrcIdx N, dualU z₁ a * dualU z₂ a + ∑ b : TgtIdx M, dualV z₁ b * dualV z₂ b := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm, dualU, dualV]

/-- Squared Euclidean norm formula on `DualSpace N M`. -/
theorem norm_sq_dualSpace {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ} (z : DualSpace N M) :
    ‖z‖ ^ 2 = ∑ a : SrcIdx N, (dualU z a) ^ 2 + ∑ b : TgtIdx M, (dualV z b) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fintype.sum_sum_type]
  simp only [Real.norm_eq_abs, sq_abs, dualU, dualV]

/-- Sample dual objective `F_ε(z; K, E)` on `DualSpace N M` (`eq:sample-eot`, `main.tex:779`). -/
def dualObj {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (z : DualSpace N M) : ℝ :=
  sampleDualObj ε K E (dualU z) (dualV z)

/-- Evaluation formula for `dualObj`. -/
theorem dualObj_eq {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (z : DualSpace N M) :
    dualObj ε K E z = sampleDualObj ε K E (dualU z) (dualV z) :=
  (rfl)

/-- Full Euclidean gradient `∇_{u,v} F_ε(z; K, E)` in `DualSpace N M` (`eq:grads_f`). -/
def fullGrad {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (z : DualSpace N M) : DualSpace N M :=
  mkDual (sampleGradU ε K E (dualU z) (dualV z)) (sampleGradV ε K E (dualU z) (dualV z))

/-- Evaluation formula for `fullGrad`. -/
theorem fullGrad_eq {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (z : DualSpace N M) :
    fullGrad ε K E z =
      mkDual (sampleGradU ε K E (dualU z) (dualV z)) (sampleGradV ε K E (dualU z) (dualV z)) :=
  (rfl)

/-- Source coordinate formula for `fullGrad`. -/
theorem fullGrad_inl {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (z : DualSpace N M) (a : SrcIdx N) :
    fullGrad ε K E z (Sum.inl a) = sampleGradU ε K E (dualU z) (dualV z) a :=
  (rfl)

/-- Target coordinate formula for `fullGrad`. -/
theorem fullGrad_inr {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (z : DualSpace N M) (b : TgtIdx M) :
    fullGrad ε K E z (Sum.inr b) = sampleGradV ε K E (dualU z) (dualV z) b :=
  (rfl)

/-- Exact first-order concavity inequality for `dualObj ε K E`:
for `ε > 0`, `K ≥ 0`, and `E ≥ 0`,
`F_ε(z'; K, E) ≤ F_ε(z; K, E) + ⟪∇ F_ε(z; K, E), z' - z⟫`. -/
theorem dualObj_first_order_concave {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {E : Fin I → Fin J → ℝ} (hE : ∀ i j, 0 ≤ E i j) (z z' : DualSpace N M) :
    dualObj ε K E z' ≤ dualObj ε K E z + inner ℝ (fullGrad ε K E z) (z' - z) := by
  let u := dualU z
  let v := dualV z
  let u' := dualU z'
  let v' := dualV z'
  have hinner : inner ℝ (fullGrad ε K E z) (z' - z) =
      ∑ i : Fin I, ∑ j : Fin J, (E i j / ((N i : ℝ) * (M j : ℝ))) *
        ∑ n : Fin (N i), ∑ m : Fin (M j),
          (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩) *
            ((u' ⟨i, n⟩ - u ⟨i, n⟩) + (v' ⟨j, m⟩ - v ⟨j, m⟩)) := by
    rw [inner_dualSpace, fullGrad_eq, dualU_mkDual, dualV_mkDual]
    have hdu : ∀ a, dualU (z' - z) a = u' a - u a := fun _ ↦ rfl
    have hdv : ∀ b, dualV (z' - z) b = v' b - v b := fun _ ↦ rfl
    simp_rw [hdu, hdv, sampleGradU_eq_sum, sampleGradV_eq_sum, localGradU_eq_sum, localGradV_eq_sum]
    have hsumU : ∑ a : SrcIdx N,
        (∑ j : Fin J, (E a.1 j / ((N a.1 : ℝ) * (M j : ℝ))) *
          ∑ m : Fin (M j), (1 - Real.exp ((u a + v ⟨j, m⟩) / ε) * K a ⟨j, m⟩)) * (u' a - u a) =
        ∑ i : Fin I, ∑ j : Fin J, (E i j / ((N i : ℝ) * (M j : ℝ))) *
          ∑ n : Fin (N i), ∑ m : Fin (M j),
            (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩) *
              (u' ⟨i, n⟩ - u ⟨i, n⟩) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hsumV : ∑ b : TgtIdx M,
        (∑ i : Fin I, (E i b.1 / ((N i : ℝ) * (M b.1 : ℝ))) *
          ∑ n : Fin (N i), (1 - Real.exp ((u ⟨i, n⟩ + v b) / ε) * K ⟨i, n⟩ b)) * (v' b - v b) =
        ∑ i : Fin I, ∑ j : Fin J, (E i j / ((N i : ℝ) * (M j : ℝ))) *
          ∑ n : Fin (N i), ∑ m : Fin (M j),
            (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩) *
              (v' ⟨j, m⟩ - v ⟨j, m⟩) := by
      rw [Fintype.sum_sigma]
      have h1 : ∀ j : Fin J,
          ∑ m : Fin (M j),
            (∑ i : Fin I, (E i j / ((N i : ℝ) * (M j : ℝ))) *
              ∑ n : Fin (N i), (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩)) *
            (v' ⟨j, m⟩ - v ⟨j, m⟩) =
          ∑ i : Fin I, (E i j / ((N i : ℝ) * (M j : ℝ))) *
            ∑ n : Fin (N i), ∑ m : Fin (M j),
              (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩) *
                (v' ⟨j, m⟩ - v ⟨j, m⟩) := by
        intro j
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinnerV : ∀ m : Fin (M j),
            (E i j / ((N i : ℝ) * (M j : ℝ))) *
              (∑ n : Fin (N i), (1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩)) *
              (v' ⟨j, m⟩ - v ⟨j, m⟩) =
            ∑ n : Fin (N i), (E i j / ((N i : ℝ) * (M j : ℝ))) *
              ((1 - Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε) * K ⟨i, n⟩ ⟨j, m⟩) *
                (v' ⟨j, m⟩ - v ⟨j, m⟩)) := by
          intro m
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
        simp_rw [hinnerV]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.mul_sum]
      simp_rw [h1]
      rw [Finset.sum_comm]
    rw [hsumU, hsumV, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hdiff : dualObj ε K E z' - dualObj ε K E z =
      ∑ i : Fin I, ∑ j : Fin J, (E i j / ((N i : ℝ) * (M j : ℝ))) *
        ∑ n : Fin (N i), ∑ m : Fin (M j),
          (((u' ⟨i, n⟩ - u ⟨i, n⟩) + (v' ⟨j, m⟩ - v ⟨j, m⟩)) -
            ε * (Real.exp ((u' ⟨i, n⟩ + v' ⟨j, m⟩) / ε) -
              Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / ε)) * K ⟨i, n⟩ ⟨j, m⟩) := by
    simp only [dualObj_eq, sampleDualObj_eq_sum, localSampleObj_eq_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  suffices hle : dualObj ε K E z' - dualObj ε K E z ≤ inner ℝ (fullGrad ε K E z) (z' - z) by
    linarith
  rw [hdiff, hinner]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hw : 0 ≤ E i j / ((N i : ℝ) * (M j : ℝ)) :=
    div_nonneg (hE i j) (by positivity)
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ ?_) hw
  set a : SrcIdx N := ⟨i, n⟩
  set b : TgtIdx M := ⟨j, m⟩
  set d : ℝ := (u' a - u a) + (v' b - v b)
  have hexp_split : Real.exp ((u' a + v' b) / ε) =
      Real.exp ((u a + v b) / ε) * Real.exp (d / ε) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [d]
    ring
  have h1 : d / ε + 1 ≤ Real.exp (d / ε) := Real.add_one_le_exp (d / ε)
  have h2 : Real.exp ((u a + v b) / ε) * (d / ε) ≤
      Real.exp ((u' a + v' b) / ε) - Real.exp ((u a + v b) / ε) := by
    rw [hexp_split]
    have hpos : 0 < Real.exp ((u a + v b) / ε) := Real.exp_pos _
    nlinarith
  have h3 : Real.exp ((u a + v b) / ε) * d ≤
      ε * (Real.exp ((u' a + v' b) / ε) - Real.exp ((u a + v b) / ε)) := by
    have hmul := mul_le_mul_of_nonneg_left h2 hε.le
    have heq : ε * (Real.exp ((u a + v b) / ε) * (d / ε)) =
        Real.exp ((u a + v b) / ε) * d := by
      field_simp [hε.ne']
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (hK a b)
  linarith

/-- Any stationary point `∇ F_ε(z*; K, E) = 0` is a global maximizer of `F_ε(·; K, E)`. -/
theorem dualObj_le_of_fullGrad_eq_zero {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {E : Fin I → Fin J → ℝ} (hE : ∀ i j, 0 ≤ E i j) {zstar : DualSpace N M}
    (hgrad : fullGrad ε K E zstar = 0) (z : DualSpace N M) :
    dualObj ε K E z ≤ dualObj ε K E zstar := by
  have h := dualObj_first_order_concave hε hK hE zstar z
  rw [hgrad, inner_zero_left, add_zero] at h
  exact h

/-- `dualObj ε K E` is concave on `Set.univ` whenever `ε > 0`, `K ≥ 0`, and `E ≥ 0`. -/
theorem dualObj_concaveOn {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {E : Fin I → Fin J → ℝ} (hE : ∀ i j, 0 ≤ E i j) :
    ConcaveOn ℝ Set.univ (dualObj ε K E) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : DualSpace N M := a • x + b • y
  have hx := dualObj_first_order_concave hε hK hE z x
  have hy := dualObj_first_order_concave hε hK hE z y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact sub_self z
  have hinner0 : a * inner ℝ (fullGrad ε K E z) (x - z) +
      b * inner ℝ (fullGrad ε K E z) (y - z) = 0 := by
    calc a * inner ℝ (fullGrad ε K E z) (x - z) + b * inner ℝ (fullGrad ε K E z) (y - z)
        = inner ℝ (fullGrad ε K E z) (a • (x - z) + b • (y - z)) := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = 0 := by rw [hcomb, inner_zero_right]
  have ha' := mul_le_mul_of_nonneg_left hx ha
  have hb' := mul_le_mul_of_nonneg_left hy hb
  have hsum : a * dualObj ε K E z + b * dualObj ε K E z = dualObj ε K E z := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- Jensen's inequality for the ergodic average of `t > 0` points in `DualSpace N M`. -/
theorem sum_dualObj_le_dualObj_avg {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {E : Fin I → Fin J → ℝ} (hE : ∀ i j, 0 ≤ E i j)
    {t : ℕ} (ht : 0 < t) (zs : Fin t → DualSpace N M) :
    (∑ s : Fin t, dualObj ε K E (zs s)) / (t : ℝ) ≤
      dualObj ε K E (((t : ℝ)⁻¹) • ∑ s : Fin t, zs s) := by
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set zbar : DualSpace N M := ((t : ℝ)⁻¹) • ∑ s : Fin t, zs s
  have h1 : ∀ s : Fin t, dualObj ε K E (zs s) ≤
      dualObj ε K E zbar + inner ℝ (fullGrad ε K E zbar) (zs s - zbar) :=
    fun s ↦ dualObj_first_order_concave hε hK hE zbar (zs s)
  have hsum : ∑ s : Fin t, dualObj ε K E (zs s) ≤
      (t : ℝ) * dualObj ε K E zbar +
        inner ℝ (fullGrad ε K E zbar) (∑ s : Fin t, (zs s - zbar)) := by
    calc ∑ s : Fin t, dualObj ε K E (zs s)
        ≤ ∑ s : Fin t, (dualObj ε K E zbar +
            inner ℝ (fullGrad ε K E zbar) (zs s - zbar)) :=
          Finset.sum_le_sum fun s _ ↦ h1 s
      _ = (t : ℝ) * dualObj ε K E zbar +
          inner ℝ (fullGrad ε K E zbar) (∑ s : Fin t, (zs s - zbar)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, inner_sum]
  have hzero : ∑ s : Fin t, (zs s - zbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [zbar]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ htpos.ne', one_smul, sub_self]
  rw [hzero, inner_zero_right, add_zero] at hsum
  exact (div_le_iff₀ htpos).mpr (by linarith)

/-! ### Unconstrained inconsistency of Assumption 3 (`main.tex:946`) -/

/-- **Inconsistency of Assumption 3 on unconstrained `ℝ^N × ℝ^M` (`main.tex:946, 950`).**

For every `ε > 0`, valid communication protocol `E`, nonempty sample sets `N_i, M_j > 0`, and
nonnegative kernel `K ≥ 0`, global gradient boundedness (`∃ R, ∀ z, ‖∇ F_ε(z; K, E)‖ ≤ R`) and
existence of a global maximizer (`∃ z*, ∀ z, F_ε(z) ≤ F_ε(z*)`) are mutually inconsistent:
* if `E_{ij} K_{ab} > 0` at some entry, sending `u_a → +∞` makes `‖∇ F_ε‖ → ∞` exponentially;
* otherwise `F_ε` is a nonzero affine functional (`F_ε(u + 1, v) = F_ε(u, v) + 1`) with no
  global maximizer.

Consequently, Lemma 1 (`le:algorithm-error`) holds cleanly when MRBCD is projected onto a closed
convex domain `C` containing an optimum (such as the explicit compact box `dualBox B₀`). -/
theorem assumption3_inconsistent_unconstrained {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {ε : ℝ} (hε : 0 < ε) {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    (hAssump3 : ∃ R : ℝ, ∀ z : DualSpace N M, ‖fullGrad ε K E z‖ ≤ R)
    (hOpt : ∃ zstar : DualSpace N M, ∀ z : DualSpace N M,
      dualObj ε K E z ≤ dualObj ε K E zstar) : False := by
  by_cases hpos : ∃ (i₀ : Fin I) (j₀ : Fin J) (n₀ : Fin (N i₀)) (m₀ : Fin (M j₀)),
      0 < E i₀ j₀ ∧ 0 < K ⟨i₀, n₀⟩ ⟨j₀, m₀⟩
  · rcases hpos with ⟨i₀, j₀, n₀, m₀, hEpos, hKpos⟩
    rcases hAssump3 with ⟨R, hR⟩
    let a₀ : SrcIdx N := ⟨i₀, n₀⟩
    let b₀ : TgtIdx M := ⟨j₀, m₀⟩
    let c₀ : ℝ := (E i₀ j₀ / ((N i₀ : ℝ) * (M j₀ : ℝ))) * K a₀ b₀
    have hc₀ : 0 < c₀ := by
      have hNi : (0 : ℝ) < N i₀ := Nat.cast_pos.mpr (hN i₀)
      have hMj : (0 : ℝ) < M j₀ := Nat.cast_pos.mpr (hM j₀)
      positivity
    let A : ℝ := ∑ j : Fin J, E i₀ j / (N i₀ : ℝ)
    let target : ℝ := (A + |R| + 1) / c₀
    let t : ℝ := ε * max 0 target
    let u : SrcIdx N → ℝ := fun a ↦ if a = a₀ then t else 0
    let z : DualSpace N M := mkDual u 0
    have hgrad_le : sampleGradU ε K E u 0 a₀ ≤ A - c₀ * Real.exp (t / ε) := by
      rw [sampleGradU_eq_sum]
      have hsplit : ∑ j : Fin J, (E i₀ j / ((N i₀ : ℝ) * (M j : ℝ))) *
          localGradU ε K u 0 i₀ j n₀ =
          A - ∑ j : Fin J, (E i₀ j / ((N i₀ : ℝ) * (M j : ℝ))) *
            ∑ m : Fin (M j), Real.exp ((u a₀ + (0 : TgtIdx M → ℝ) ⟨j, m⟩) / ε) *
              K a₀ ⟨j, m⟩ := by
        have hloc : ∀ j : Fin J, (E i₀ j / ((N i₀ : ℝ) * (M j : ℝ))) *
            localGradU ε K u 0 i₀ j n₀ =
            E i₀ j / (N i₀ : ℝ) - (E i₀ j / ((N i₀ : ℝ) * (M j : ℝ))) *
              ∑ m : Fin (M j), Real.exp ((u a₀ + (0 : TgtIdx M → ℝ) ⟨j, m⟩) / ε) *
                K a₀ ⟨j, m⟩ := by
          intro j
          rw [localGradU_eq_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub]
          have hMj : (M j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM j).ne'
          congr 1
          field_simp [hMj]
        simp_rw [hloc, Finset.sum_sub_distrib]
        rfl
      have hnonneg : ∀ j : Fin J, 0 ≤ (E i₀ j / ((N i₀ : ℝ) * (M j : ℝ))) *
          ∑ m : Fin (M j), Real.exp ((u a₀ + (0 : TgtIdx M → ℝ) ⟨j, m⟩) / ε) * K a₀ ⟨j, m⟩ :=
        fun j ↦ mul_nonneg (div_nonneg (hE.nonneg i₀ j) (by positivity))
          (Finset.sum_nonneg fun m _ ↦ mul_nonneg (Real.exp_pos _).le (hK a₀ ⟨j, m⟩))
      have hge_j₀ : c₀ * Real.exp (t / ε) ≤
          ∑ j : Fin J, (E i₀ j / ((N i₀ : ℝ) * (M j : ℝ))) *
            ∑ m : Fin (M j), Real.exp ((u a₀ + (0 : TgtIdx M → ℝ) ⟨j, m⟩) / ε) *
              K a₀ ⟨j, m⟩ := by
        have hterm : c₀ * Real.exp (t / ε) ≤
            (E i₀ j₀ / ((N i₀ : ℝ) * (M j₀ : ℝ))) *
              ∑ m : Fin (M j₀),
                Real.exp ((u a₀ + (0 : TgtIdx M → ℝ) ⟨j₀, m⟩) / ε) * K a₀ ⟨j₀, m⟩ := by
          have hsingle : Real.exp (t / ε) * K a₀ b₀ ≤
              ∑ m : Fin (M j₀),
                Real.exp ((u a₀ + (0 : TgtIdx M → ℝ) ⟨j₀, m⟩) / ε) * K a₀ ⟨j₀, m⟩ := by
            have := Finset.single_le_sum
              (f := fun m : Fin (M j₀) ↦
                Real.exp ((u a₀ + (0 : TgtIdx M → ℝ) ⟨j₀, m⟩) / ε) * K a₀ ⟨j₀, m⟩)
              (fun m _ ↦ mul_nonneg (Real.exp_pos _).le (hK a₀ ⟨j₀, m⟩)) (Finset.mem_univ m₀)
            simpa [u, a₀, b₀] using this
          have hw : 0 ≤ E i₀ j₀ / ((N i₀ : ℝ) * (M j₀ : ℝ)) :=
            div_nonneg (hE.nonneg i₀ j₀) (by positivity)
          calc c₀ * Real.exp (t / ε)
              = (E i₀ j₀ / ((N i₀ : ℝ) * (M j₀ : ℝ))) * (Real.exp (t / ε) * K a₀ b₀) := by
                dsimp only [c₀]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hsingle hw
        exact hterm.trans (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ j₀))
      change ∑ j : Fin J, (E i₀ j / ((N i₀ : ℝ) * (M j : ℝ))) *
          localGradU ε K u 0 i₀ j n₀ ≤ A - c₀ * Real.exp (t / ε)
      linarith [hsplit, hge_j₀]
    have hexp_ge : target ≤ Real.exp (t / ε) := by
      have htdiv : t / ε = max 0 target := by
        dsimp only [t]
        field_simp [hε.ne']
      rw [htdiv]
      linarith [Real.add_one_le_exp (max 0 target), le_max_right (0 : ℝ) target]
    have hprod : A + |R| + 1 ≤ c₀ * Real.exp (t / ε) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_ge hc₀.le
      have h2 : c₀ * target = A + |R| + 1 := by
        dsimp only [target]
        field_simp [hc₀.ne']
      linarith
    have hlt : sampleGradU ε K E u 0 a₀ ≤ -(|R| + 1) := by linarith
    have hcoord_le : |sampleGradU ε K E u 0 a₀| ≤ ‖fullGrad ε K E z‖ := by
      have hsq : (sampleGradU ε K E u 0 a₀) ^ 2 ≤ ‖fullGrad ε K E z‖ ^ 2 := by
        simp only [norm_sq_dualSpace, fullGrad_eq, z, dualU_mkDual, dualV_mkDual]
        have h1 : (sampleGradU ε K E u 0 a₀) ^ 2 ≤
            ∑ a : SrcIdx N, (sampleGradU ε K E u 0 a) ^ 2 :=
          Finset.single_le_sum (fun a _ ↦ sq_nonneg _) (Finset.mem_univ a₀)
        have h2 : 0 ≤ ∑ b : TgtIdx M, (sampleGradV ε K E u 0 b) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith
      calc |sampleGradU ε K E u 0 a₀|
          = Real.sqrt ((sampleGradU ε K E u 0 a₀) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (‖fullGrad ε K E z‖ ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖fullGrad ε K E z‖ := Real.sqrt_sq (norm_nonneg _)
    have hRle := hR z
    have hneg : sampleGradU ε K E u 0 a₀ < 0 := by linarith [abs_nonneg R]
    have habs : |R| + 1 ≤ |sampleGradU ε K E u 0 a₀| := by
      rw [abs_of_neg hneg]
      linarith
    linarith [le_abs_self R]
  · push Not at hpos
    rcases hOpt with ⟨zstar, hzstar⟩
    have hzero : ∀ i j n m, E i j * K ⟨i, n⟩ ⟨j, m⟩ = 0 := by
      intro i j n m
      rcases (hE.nonneg i j).eq_or_lt with hE0 | hEpos
      · simp [← hE0]
      · have hK0 : K ⟨i, n⟩ ⟨j, m⟩ ≤ 0 := hpos i j n m hEpos
        simp [le_antisymm hK0 (hK ⟨i, n⟩ ⟨j, m⟩)]
    let z1 : DualSpace N M := mkDual (fun a ↦ dualU zstar a + 1) (dualV zstar)
    have hshift : dualObj ε K E z1 = dualObj ε K E zstar + 1 := by
      simp only [dualObj_eq, sampleDualObj_eq_sum, localSampleObj_eq_sum, z1, dualU_mkDual,
        dualV_mkDual]
      have hterm : ∀ i j,
          (E i j / ((N i : ℝ) * (M j : ℝ))) *
            ∑ n : Fin (N i), ∑ m : Fin (M j),
              (dualU zstar ⟨i, n⟩ + 1 + dualV zstar ⟨j, m⟩ -
                ε * Real.exp ((dualU zstar ⟨i, n⟩ + 1 + dualV zstar ⟨j, m⟩) / ε) *
                  K ⟨i, n⟩ ⟨j, m⟩) =
          (E i j / ((N i : ℝ) * (M j : ℝ))) *
            ∑ n : Fin (N i), ∑ m : Fin (M j),
              (dualU zstar ⟨i, n⟩ + dualV zstar ⟨j, m⟩ -
                ε * Real.exp ((dualU zstar ⟨i, n⟩ + dualV zstar ⟨j, m⟩) / ε) *
                  K ⟨i, n⟩ ⟨j, m⟩) + E i j := by
        intro i j
        have hkill : ∀ n m (c : ℝ),
            (E i j / ((N i : ℝ) * (M j : ℝ))) * (c * K ⟨i, n⟩ ⟨j, m⟩) = 0 := by
          intro n m c
          calc (E i j / ((N i : ℝ) * (M j : ℝ))) * (c * K ⟨i, n⟩ ⟨j, m⟩)
              = (c / ((N i : ℝ) * (M j : ℝ))) * (E i j * K ⟨i, n⟩ ⟨j, m⟩) := by ring
            _ = 0 := by rw [hzero i j n m, mul_zero]
        have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
        have hMj : (M j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM j).ne'
        simp_rw [Finset.mul_sum, mul_sub, mul_add]
        simp only [hkill, sub_zero]
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        have hEadd : (N i : ℝ) * ((M j : ℝ) * (E i j / ((N i : ℝ) * (M j : ℝ)))) = E i j := by
          field_simp [hNi, hMj]
        linarith [hEadd]
      calc ∑ i : Fin I, ∑ j : Fin J,
            (E i j / ((N i : ℝ) * (M j : ℝ))) *
              ∑ n : Fin (N i), ∑ m : Fin (M j),
                (dualU zstar ⟨i, n⟩ + 1 + dualV zstar ⟨j, m⟩ -
                  ε * Real.exp ((dualU zstar ⟨i, n⟩ + 1 + dualV zstar ⟨j, m⟩) / ε) *
                    K ⟨i, n⟩ ⟨j, m⟩)
          = ∑ i : Fin I, ∑ j : Fin J,
              ((E i j / ((N i : ℝ) * (M j : ℝ))) *
                ∑ n : Fin (N i), ∑ m : Fin (M j),
                  (dualU zstar ⟨i, n⟩ + dualV zstar ⟨j, m⟩ -
                    ε * Real.exp ((dualU zstar ⟨i, n⟩ + dualV zstar ⟨j, m⟩) / ε) *
                      K ⟨i, n⟩ ⟨j, m⟩) + E i j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
        _ = (∑ i : Fin I, ∑ j : Fin J,
              (E i j / ((N i : ℝ) * (M j : ℝ))) *
                ∑ n : Fin (N i), ∑ m : Fin (M j),
                  (dualU zstar ⟨i, n⟩ + dualV zstar ⟨j, m⟩ -
                    ε * Real.exp ((dualU zstar ⟨i, n⟩ + dualV zstar ⟨j, m⟩) / ε) *
                      K ⟨i, n⟩ ⟨j, m⟩)) + ∑ i : Fin I, ∑ j : Fin J, E i j := by
            simp_rw [Finset.sum_add_distrib]
        _ = _ := by rw [hE.sum_eq_one]
    linarith [hzstar z1, hshift]

/-! ### Algorithm 2 (`Algo-MRBCD`, `main.tex:884-901`) and exact unbiasedness -/

/-- Outcome of one random iteration of Algorithm 2 (`Algo-MRBCD`, `main.tex:891-895`):
an agent pair `(i, j) ~ E`, a mini-batch `J_L : Fin L → Fin J` of target agents, and a
mini-batch `I_L : Fin L → Fin I` of source agents. -/
abbrev MRBCDStep (I J L : ℕ) : Type :=
  Fin I × Fin J × (Fin L → Fin J) × (Fin L → Fin I)

/-- Row-conditional distribution `E[i, :] / ‖E[i, :]‖₁` (`Algo-MRBCD` line 6, `main.tex:892`),
defaulting to a Dirac atom at `0` on zero-mass rows. -/
def rowCond {I J : ℕ} (hJ : 0 < J) (E : Fin I → Fin J → ℝ) (i : Fin I) (j' : Fin J) : ℝ :=
  if commRowSum E i = 0 then (if j' = ⟨0, hJ⟩ then 1 else 0) else E i j' / commRowSum E i

/-- Column-conditional distribution `E[:, j] / ‖E[:, j]‖₁` (`Algo-MRBCD` line 8, `main.tex:894`),
defaulting to a Dirac atom at `0` on zero-mass columns. -/
def colCond {I J : ℕ} (hI : 0 < I) (E : Fin I → Fin J → ℝ) (j : Fin J) (i' : Fin I) : ℝ :=
  if commColSum E j = 0 then (if i' = ⟨0, hI⟩ then 1 else 0) else E i' j / commColSum E j

private theorem rowCond_nonneg {I J : ℕ} (hJ : 0 < J) {E : Fin I → Fin J → ℝ}
    (hE : IsCommProtocol E) (i : Fin I) (j' : Fin J) : 0 ≤ rowCond hJ E i j' := by
  unfold rowCond
  by_cases h0 : commRowSum E i = 0
  · simp only [h0, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [h0, ↓reduceIte]
    exact div_nonneg (hE.nonneg i j') (hE.isSimplex_rowSum.nonneg i)

private theorem sum_rowCond {I J : ℕ} (hJ : 0 < J) (E : Fin I → Fin J → ℝ) (i : Fin I) :
    ∑ j' : Fin J, rowCond hJ E i j' = 1 := by
  unfold rowCond
  by_cases h0 : commRowSum E i = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [← Finset.sum_div, ← commRowSum_eq, div_self h0]

private theorem commRowSum_mul_rowCond {I J : ℕ} (hJ : 0 < J) {E : Fin I → Fin J → ℝ}
    (hE : IsCommProtocol E) (i : Fin I) (j' : Fin J) :
    commRowSum E i * rowCond hJ E i j' = E i j' := by
  unfold rowCond
  by_cases h0 : commRowSum E i = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    have hle : E i j' ≤ ∑ k : Fin J, E i k :=
      Finset.single_le_sum (fun k _ ↦ hE.nonneg i k) (Finset.mem_univ j')
    rw [← commRowSum_eq, h0] at hle
    exact (le_antisymm hle (hE.nonneg i j')).symm
  · simp only [h0, ↓reduceIte]
    exact mul_div_cancel₀ _ h0

private theorem colCond_nonneg {I J : ℕ} (hI : 0 < I) {E : Fin I → Fin J → ℝ}
    (hE : IsCommProtocol E) (j : Fin J) (i' : Fin I) : 0 ≤ colCond hI E j i' := by
  unfold colCond
  by_cases h0 : commColSum E j = 0
  · simp only [h0, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [h0, ↓reduceIte]
    exact div_nonneg (hE.nonneg i' j) (hE.isSimplex_colSum.nonneg j)

private theorem sum_colCond {I J : ℕ} (hI : 0 < I) (E : Fin I → Fin J → ℝ) (j : Fin J) :
    ∑ i' : Fin I, colCond hI E j i' = 1 := by
  unfold colCond
  by_cases h0 : commColSum E j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [← Finset.sum_div, ← commColSum_eq, div_self h0]

private theorem commColSum_mul_colCond {I J : ℕ} (hI : 0 < I) {E : Fin I → Fin J → ℝ}
    (hE : IsCommProtocol E) (j : Fin J) (i' : Fin I) :
    commColSum E j * colCond hI E j i' = E i' j := by
  unfold colCond
  by_cases h0 : commColSum E j = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    have hle : E i' j ≤ ∑ k : Fin I, E k j :=
      Finset.single_le_sum (fun k _ ↦ hE.nonneg k j) (Finset.mem_univ i')
    rw [← commColSum_eq, h0] at hle
    exact (le_antisymm hle (hE.nonneg i' j)).symm
  · simp only [h0, ↓reduceIte]
    exact mul_div_cancel₀ _ h0

/-- Probability weight of a single MRBCD step `ξ = (i, j, J_L, I_L)` under Algorithm 2
(`main.tex:891-895`). -/
def mrbcdStepWeight {I J L : ℕ} (hI : 0 < I) (hJ : 0 < J) (E : Fin I → Fin J → ℝ)
    (ξ : MRBCDStep I J L) : ℝ :=
  E ξ.1 ξ.2.1 * (∏ ℓ : Fin L, rowCond hJ E ξ.1 (ξ.2.2.1 ℓ)) *
    (∏ ℓ : Fin L, colCond hI E ξ.2.1 (ξ.2.2.2 ℓ))

/-- Every MRBCD step weight is nonnegative. -/
theorem mrbcdStepWeight_nonneg {I J L : ℕ} (hI : 0 < I) (hJ : 0 < J)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E) (ξ : MRBCDStep I J L) :
    0 ≤ mrbcdStepWeight hI hJ E ξ := by
  unfold mrbcdStepWeight
  exact mul_nonneg (mul_nonneg (hE.nonneg _ _)
    (Finset.prod_nonneg fun _ _ ↦ rowCond_nonneg hJ hE _ _))
    (Finset.prod_nonneg fun _ _ ↦ colCond_nonneg hI hE _ _)

/-- The MRBCD step weights form a probability distribution (sum to `1`). -/
theorem sum_mrbcdStepWeight {I J L : ℕ} (hI : 0 < I) (hJ : 0 < J)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E) :
    ∑ ξ : MRBCDStep I J L, mrbcdStepWeight hI hJ E ξ = 1 := by
  simp only [mrbcdStepWeight, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin I, ∑ J_L : Fin L → Fin J, ∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ) = 1 := by
    intro i
    rw [← Fintype.prod_sum]
    simp [sum_rowCond hJ E i]
  have hcol : ∀ j : Fin J, ∑ I_L : Fin L → Fin I, ∏ ℓ : Fin L, colCond hI E j (I_L ℓ) = 1 := by
    intro j
    rw [← Fintype.prod_sum]
    simp [sum_colCond hI E j]
  calc ∑ i : Fin I, ∑ j : Fin J, ∑ J_L : Fin L → Fin J, ∑ I_L : Fin L → Fin I,
        E i j * (∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ)) *
          (∏ ℓ : Fin L, colCond hI E j (I_L ℓ))
      = ∑ i : Fin I, ∑ j : Fin J, E i j *
          ((∑ J_L : Fin L → Fin J, ∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ)) *
           (∑ I_L : Fin L → Fin I, ∏ ℓ : Fin L, colCond hI E j (I_L ℓ))) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I_L _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
    _ = ∑ i : Fin I, ∑ j : Fin J, E i j := by
        simp_rw [hrow, hcol, mul_one]
    _ = 1 := hE.sum_eq_one

/-- Product probability weight of an i.i.d. `t`-step MRBCD trajectory
`ξs : Fin t → MRBCDStep I J L`. -/
def mrbcdTrajWeight {I J L t : ℕ} (hI : 0 < I) (hJ : 0 < J) (E : Fin I → Fin J → ℝ)
    (ξs : Fin t → MRBCDStep I J L) : ℝ :=
  ∏ s : Fin t, mrbcdStepWeight hI hJ E (ξs s)

/-- Every trajectory weight is nonnegative. -/
theorem mrbcdTrajWeight_nonneg {I J L t : ℕ} (hI : 0 < I) (hJ : 0 < J)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E) (ξs : Fin t → MRBCDStep I J L) :
    0 ≤ mrbcdTrajWeight hI hJ E ξs :=
  Finset.prod_nonneg fun s _ ↦ mrbcdStepWeight_nonneg hI hJ hE (ξs s)

/-- The `t`-step trajectory weights sum to `1`. -/
theorem sum_mrbcdTrajWeight {I J L t : ℕ} (hI : 0 < I) (hJ : 0 < J)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E) :
    ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs = 1 := by
  unfold mrbcdTrajWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ ↦ sum_mrbcdStepWeight hI hJ hE

/-- Mini-batch stochastic block-coordinate ascent direction of Algorithm 2 (`Algo-MRBCD` lines 7
and 9, `main.tex:893, 895`): updates only source block `i = ξ.1` (using target batch `J_L`) and
target block `j = ξ.2.1` (using source batch `I_L`). -/
def mrbcdStochGrad {I J L : ℕ} (N : Fin I → ℕ) (M : Fin J → ℕ)
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (z : DualSpace N M) (ξ : MRBCDStep I J L) : DualSpace N M :=
  mkDual
    (fun a ↦ if a.1 = ξ.1 then
      ∑ ℓ : Fin L, (1 / ((N a.1 : ℝ) * (M (ξ.2.2.1 ℓ) : ℝ))) *
        localGradU ε K (dualU z) (dualV z) a.1 (ξ.2.2.1 ℓ) a.2
      else 0)
    (fun b ↦ if b.1 = ξ.2.1 then
      ∑ ℓ : Fin L, (1 / ((N (ξ.2.2.2 ℓ) : ℝ) * (M b.1 : ℝ))) *
        localGradV ε K (dualU z) (dualV z) (ξ.2.2.2 ℓ) b.1 b.2
      else 0)

/-- Source coordinate formula for `mrbcdStochGrad`. -/
theorem dualU_mrbcdStochGrad {I J L : ℕ} (N : Fin I → ℕ) (M : Fin J → ℕ)
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (z : DualSpace N M) (ξ : MRBCDStep I J L) (a : SrcIdx N) :
    dualU (mrbcdStochGrad N M ε K z ξ) a =
      if a.1 = ξ.1 then
        ∑ ℓ : Fin L, (1 / ((N a.1 : ℝ) * (M (ξ.2.2.1 ℓ) : ℝ))) *
          localGradU ε K (dualU z) (dualV z) a.1 (ξ.2.2.1 ℓ) a.2
      else 0 :=
  (rfl)

/-- Target coordinate formula for `mrbcdStochGrad`. -/
theorem dualV_mrbcdStochGrad {I J L : ℕ} (N : Fin I → ℕ) (M : Fin J → ℕ)
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (z : DualSpace N M) (ξ : MRBCDStep I J L) (b : TgtIdx M) :
    dualV (mrbcdStochGrad N M ε K z ξ) b =
      if b.1 = ξ.2.1 then
        ∑ ℓ : Fin L, (1 / ((N (ξ.2.2.2 ℓ) : ℝ) * (M b.1 : ℝ))) *
          localGradV ε K (dualU z) (dualV z) (ξ.2.2.2 ℓ) b.1 b.2
      else 0 :=
  (rfl)

/-- Marginal sum over a single coordinate `ℓ₀ : Fin L` of an i.i.d. product distribution. -/
private theorem sum_pi_prod_eval {L : ℕ} {α : Type*} [Fintype α]
    (w : α → ℝ) (hw : ∑ a : α, w a = 1) (ℓ₀ : Fin L) (g : α → ℝ) :
    ∑ f : Fin L → α, (∏ ℓ : Fin L, w (f ℓ)) * g (f ℓ₀) = ∑ a : α, w a * g a := by
  classical
  let F : Fin L → α → ℝ := fun ℓ a ↦ if ℓ = ℓ₀ then w a * g a else w a
  have hterm : ∀ f : Fin L → α,
      (∏ ℓ : Fin L, w (f ℓ)) * g (f ℓ₀) = ∏ ℓ : Fin L, F ℓ (f ℓ) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ w (f ℓ)) (Finset.mem_univ ℓ₀),
      ← Finset.mul_prod_erase Finset.univ (fun ℓ ↦ F ℓ (f ℓ)) (Finset.mem_univ ℓ₀)]
    simp only [F, ↓reduceIte, mul_right_comm]
    congr 1
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    simp [Finset.ne_of_mem_erase hℓ]
  simp_rw [hterm]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
  simp only [F, ↓reduceIte]
  have hrest : ∏ ℓ ∈ Finset.univ.erase ℓ₀, ∑ a : α, (if ℓ = ℓ₀ then w a * g a else w a) = 1 := by
    refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
    simp [Finset.ne_of_mem_erase hℓ, hw]
  rw [hrest, mul_one]

/-- **Exact unbiasedness of Algorithm 2's mini-batch block gradient**:
for every `IsCommProtocol E`, the expected stochastic ascent direction equals `L • ∇ F_ε(z; K, E)`,
with the row and column normalizations `‖E[i, :]‖₁` and `‖E[:, j]‖₁` cancelling identically. -/
theorem mrbcdStochGrad_unbiased {I J L : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hI : 0 < I) (hJ : 0 < J) {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (z : DualSpace N M) :
    ∑ ξ : MRBCDStep I J L, mrbcdStepWeight hI hJ E ξ • mrbcdStochGrad N M ε K z ξ =
      (L : ℝ) • fullGrad ε K E z := by
  have hrow : ∀ i : Fin I, ∑ J_L : Fin L → Fin J, ∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ) = 1 := by
    intro i
    rw [← Fintype.prod_sum]
    simp [sum_rowCond hJ E i]
  have hcol : ∀ j : Fin J, ∑ I_L : Fin L → Fin I, ∏ ℓ : Fin L, colCond hI E j (I_L ℓ) = 1 := by
    intro j
    rw [← Fintype.prod_sum]
    simp [sum_colCond hI E j]
  ext k
  rw [dualSpace_finset_sum_apply, PiLp.smul_apply, smul_eq_mul]
  simp_rw [PiLp.smul_apply, smul_eq_mul]
  cases k with
  | inl a =>
    rcases a with ⟨i₀, n₀⟩
    have hgrad_coord : fullGrad ε K E z (Sum.inl ⟨i₀, n₀⟩) =
        sampleGradU ε K E (dualU z) (dualV z) ⟨i₀, n₀⟩ := rfl
    rw [hgrad_coord, sampleGradU_eq_sum]
    simp only [mrbcdStepWeight, mrbcdStochGrad, mkDual, PiLp.toLp_apply, Sum.elim_inl,
      Fintype.sum_prod_type]
    let gU : Fin J → ℝ := fun j' ↦
      (1 / ((N i₀ : ℝ) * (M j' : ℝ))) * localGradU ε K (dualU z) (dualV z) i₀ j' n₀
    have hinner : ∀ i : Fin I,
        ∑ j : Fin J, ∑ J_L : Fin L → Fin J, ∑ I_L : Fin L → Fin I,
          E i j * (∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ)) *
            (∏ ℓ : Fin L, colCond hI E j (I_L ℓ)) *
            (if i₀ = i then ∑ ℓ : Fin L, gU (J_L ℓ) else 0) =
        if i₀ = i then
          (L : ℝ) * ∑ j' : Fin J, (E i₀ j' / ((N i₀ : ℝ) * (M j' : ℝ))) *
            localGradU ε K (dualU z) (dualV z) i₀ j' n₀
        else 0 := by
      intro i
      split_ifs with hi
      · subst hi
        have hstep1 : ∀ j : Fin J,
            ∑ J_L : Fin L → Fin J, ∑ I_L : Fin L → Fin I,
              E i₀ j * (∏ ℓ : Fin L, rowCond hJ E i₀ (J_L ℓ)) *
                (∏ ℓ : Fin L, colCond hI E j (I_L ℓ)) *
                ∑ ℓ : Fin L, gU (J_L ℓ) =
            E i₀ j * ∑ J_L : Fin L → Fin J, (∏ ℓ : Fin L, rowCond hJ E i₀ (J_L ℓ)) *
              ∑ ℓ : Fin L, gU (J_L ℓ) := by
          intro j
          calc _ = ∑ J_L : Fin L → Fin J,
                (E i₀ j * (∏ ℓ : Fin L, rowCond hJ E i₀ (J_L ℓ)) *
                  ∑ ℓ : Fin L, gU (J_L ℓ)) *
                (∑ I_L : Fin L → Fin I, ∏ ℓ : Fin L, colCond hI E j (I_L ℓ)) := by
                refine Finset.sum_congr rfl fun J_L _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun I_L _ ↦ by ring
            _ = _ := by
                simp_rw [hcol, mul_one, mul_assoc, ← Finset.mul_sum]
        simp_rw [hstep1, ← Finset.sum_mul, ← commRowSum_eq]
        have hswap : ∑ J_L : Fin L → Fin J, (∏ ℓ : Fin L, rowCond hJ E i₀ (J_L ℓ)) *
            ∑ ℓ : Fin L, gU (J_L ℓ) =
            (L : ℝ) * ∑ j' : Fin J, rowCond hJ E i₀ j' * gU j' := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hℓ : ∀ ℓ₀ : Fin L,
              ∑ J_L : Fin L → Fin J, (∏ ℓ : Fin L, rowCond hJ E i₀ (J_L ℓ)) * gU (J_L ℓ₀) =
              ∑ j' : Fin J, rowCond hJ E i₀ j' * gU j' :=
            fun ℓ₀ ↦ sum_pi_prod_eval (rowCond hJ E i₀) (sum_rowCond hJ E i₀) ℓ₀ gU
          simp_rw [hℓ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
        rw [hswap]
        calc commRowSum E i₀ * ((L : ℝ) * ∑ j' : Fin J, rowCond hJ E i₀ j' * gU j')
            = (L : ℝ) * ∑ j' : Fin J, (commRowSum E i₀ * rowCond hJ E i₀ j') * gU j' := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j' _ ↦ by ring
          _ = (L : ℝ) * ∑ j' : Fin J, (E i₀ j' / ((N i₀ : ℝ) * (M j' : ℝ))) *
                localGradU ε K (dualU z) (dualV z) i₀ j' n₀ := by
              congr 1
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              rw [commRowSum_mul_rowCond hJ hE i₀ j']
              dsimp only [gU]
              ring
      · simp
    change ∑ i : Fin I, ∑ j : Fin J, ∑ J_L : Fin L → Fin J, ∑ I_L : Fin L → Fin I,
      E i j * (∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ)) *
        (∏ ℓ : Fin L, colCond hI E j (I_L ℓ)) *
        (if i₀ = i then ∑ ℓ : Fin L, gU (J_L ℓ) else 0) = _
    simp_rw [hinner]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi.symm]) (by simp)]
    simp
  | inr b =>
    rcases b with ⟨j₀, m₀⟩
    have hgrad_coord : fullGrad ε K E z (Sum.inr ⟨j₀, m₀⟩) =
        sampleGradV ε K E (dualU z) (dualV z) ⟨j₀, m₀⟩ := rfl
    rw [hgrad_coord, sampleGradV_eq_sum]
    simp only [mrbcdStepWeight, mrbcdStochGrad, mkDual, PiLp.toLp_apply, Sum.elim_inr,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    let gV : Fin I → ℝ := fun i' ↦
      (1 / ((N i' : ℝ) * (M j₀ : ℝ))) * localGradV ε K (dualU z) (dualV z) i' j₀ m₀
    have hinner : ∀ j : Fin J,
        ∑ i : Fin I, ∑ J_L : Fin L → Fin J, ∑ I_L : Fin L → Fin I,
          E i j * (∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ)) *
            (∏ ℓ : Fin L, colCond hI E j (I_L ℓ)) *
            (if j₀ = j then ∑ ℓ : Fin L, gV (I_L ℓ) else 0) =
        if j₀ = j then
          (L : ℝ) * ∑ i' : Fin I, (E i' j₀ / ((N i' : ℝ) * (M j₀ : ℝ))) *
            localGradV ε K (dualU z) (dualV z) i' j₀ m₀
        else 0 := by
      intro j
      split_ifs with hj
      · subst hj
        have hstep1 : ∀ i : Fin I,
            ∑ J_L : Fin L → Fin J, ∑ I_L : Fin L → Fin I,
              E i j₀ * (∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ)) *
                (∏ ℓ : Fin L, colCond hI E j₀ (I_L ℓ)) *
                ∑ ℓ : Fin L, gV (I_L ℓ) =
            E i j₀ * ∑ I_L : Fin L → Fin I, (∏ ℓ : Fin L, colCond hI E j₀ (I_L ℓ)) *
              ∑ ℓ : Fin L, gV (I_L ℓ) := by
          intro i
          rw [Finset.sum_comm]
          calc _ = ∑ I_L : Fin L → Fin I,
                (E i j₀ * (∏ ℓ : Fin L, colCond hI E j₀ (I_L ℓ)) *
                  ∑ ℓ : Fin L, gV (I_L ℓ)) *
                (∑ J_L : Fin L → Fin J, ∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ)) := by
                refine Finset.sum_congr rfl fun I_L _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun J_L _ ↦ by ring
            _ = _ := by
                simp_rw [hrow, mul_one, mul_assoc, ← Finset.mul_sum]
        simp_rw [hstep1, ← Finset.sum_mul, ← commColSum_eq]
        have hswap : ∑ I_L : Fin L → Fin I, (∏ ℓ : Fin L, colCond hI E j₀ (I_L ℓ)) *
            ∑ ℓ : Fin L, gV (I_L ℓ) =
            (L : ℝ) * ∑ i' : Fin I, colCond hI E j₀ i' * gV i' := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          have hℓ : ∀ ℓ₀ : Fin L,
              ∑ I_L : Fin L → Fin I, (∏ ℓ : Fin L, colCond hI E j₀ (I_L ℓ)) * gV (I_L ℓ₀) =
              ∑ i' : Fin I, colCond hI E j₀ i' * gV i' :=
            fun ℓ₀ ↦ sum_pi_prod_eval (colCond hI E j₀) (sum_colCond hI E j₀) ℓ₀ gV
          simp_rw [hℓ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
        rw [hswap]
        calc commColSum E j₀ * ((L : ℝ) * ∑ i' : Fin I, colCond hI E j₀ i' * gV i')
            = (L : ℝ) * ∑ i' : Fin I, (commColSum E j₀ * colCond hI E j₀ i') * gV i' := by
              rw [mul_left_comm, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i' _ ↦ by ring
          _ = (L : ℝ) * ∑ i' : Fin I, (E i' j₀ / ((N i' : ℝ) * (M j₀ : ℝ))) *
                localGradV ε K (dualU z) (dualV z) i' j₀ m₀ := by
              congr 1
              refine Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [commColSum_mul_colCond hI hE j₀ i']
              dsimp only [gV]
              ring
      · simp
    change ∑ j : Fin J, ∑ i : Fin I, ∑ J_L : Fin L → Fin J, ∑ I_L : Fin L → Fin I,
      E i j * (∏ ℓ : Fin L, rowCond hJ E i (J_L ℓ)) *
        (∏ ℓ : Fin L, colCond hI E j (I_L ℓ)) *
        (if j₀ = j then ∑ ℓ : Fin L, gV (I_L ℓ) else 0) = _
    simp_rw [hinner]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    simp

/-- Projected MRBCD iterate sequence (`Algo-MRBCD`, `main.tex:889-897`) constructed via
`Cslib.MachineLearning.OnlineLearning.OCO.ogd` using negated stochastic ascent directions.
Taking `proj = id` recovers the unconstrained update `z^{s+1} = z^s + η_s g_s`. -/
def mrbcdIter {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (proj : DualSpace N M → DualSpace N M) (η : ℕ → ℝ)
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (z₀ : DualSpace N M)
    (ξs : Fin t → MRBCDStep I J L) : ℕ → DualSpace N M :=
  ogd proj η (fun s z ↦ if hs : s < t then -mrbcdStochGrad N M ε K z (ξs ⟨s, hs⟩) else 0) z₀

/-- Every projected MRBCD iterate stays in `C` when `z₀ ∈ C`. -/
theorem mrbcdIter_mem {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {C : Set (DualSpace N M)} {proj : DualSpace N M → DualSpace N M}
    (hP : IsPythagoreanProjection C proj) {z₀ : DualSpace N M} (hz₀ : z₀ ∈ C)
    (η : ℕ → ℝ) (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (ξs : Fin t → MRBCDStep I J L) (s : ℕ) :
    mrbcdIter proj η ε K z₀ ξs s ∈ C :=
  ogd_mem hP hz₀ s

/-- Ergodic average `z̄^t = (1 / t) ∑_{s = 0}^{t - 1} z^s` of the `t` MRBCD iterates
(`main.tex:951`, using 0-based iteration indexing matching Algorithm 2 line 3). -/
def mrbcdAvg {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (proj : DualSpace N M → DualSpace N M) (η : ℕ → ℝ)
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (z₀ : DualSpace N M)
    (ξs : Fin t → MRBCDStep I J L) : DualSpace N M :=
  ((t : ℝ)⁻¹) • ∑ s : Fin t, mrbcdIter proj η ε K z₀ ξs s.1

/-- The ergodic average stays in any convex set `C` containing all iterates. -/
theorem mrbcdAvg_mem {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {C : Set (DualSpace N M)} (hC : Convex ℝ C) {proj : DualSpace N M → DualSpace N M}
    (hP : IsPythagoreanProjection C proj) {z₀ : DualSpace N M} (hz₀ : z₀ ∈ C)
    (ht : 0 < t) (η : ℕ → ℝ) (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ)
    (ξs : Fin t → MRBCDStep I J L) :
    mrbcdAvg proj η ε K z₀ ξs ∈ C := by
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hmem := hC.sum_mem (t := Finset.univ) (w := fun _ : Fin t ↦ (t : ℝ)⁻¹)
    (z := fun s : Fin t ↦ mrbcdIter proj η ε K z₀ ξs s.1)
    (fun _ _ ↦ inv_nonneg.mpr htpos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ htpos.ne'])
    (fun s _ ↦ mrbcdIter_mem hP hz₀ η ε K ξs s.1)
  simpa only [mrbcdAvg, Finset.smul_sum] using hmem

/-! ### Adapted expectation identity and Lemma 1 (`le:algorithm-error`, `main.tex:949-962`) -/

/-- Prefix invariance of `mrbcdIter`: for `k ≤ t`, appending step `ξ` at index `t` does not
change iterate `k`. -/
private theorem mrbcdIter_snoc_eq {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (proj : DualSpace N M → DualSpace N M) (η : ℕ → ℝ)
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (z₀ : DualSpace N M)
    (p : Fin t → MRBCDStep I J L) (ξ : MRBCDStep I J L) :
    ∀ k ≤ t,
      mrbcdIter proj η ε K z₀ (Fin.snoc (α := fun _ ↦ MRBCDStep I J L) p ξ) k =
        mrbcdIter proj η ε K z₀ p k := by
  intro k hk
  induction k with
  | zero =>
    simp [mrbcdIter, ogd_zero]
  | succ k ih =>
    have hkt : k < t := hk
    have hkt1 : k < t + 1 := Nat.lt_succ_of_lt hkt
    simp only [mrbcdIter, ogd_succ, hkt, hkt1, ↓reduceDIte]
    have hih := ih (Nat.le_of_lt hkt)
    simp only [mrbcdIter] at hih
    have hsnoc : Fin.snoc (α := fun _ ↦ MRBCDStep I J L) p ξ ⟨k, hkt1⟩ = p ⟨k, hkt⟩ := by
      have hcast : (⟨k, hkt1⟩ : Fin (t + 1)) = (⟨k, hkt⟩ : Fin t).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    rw [hih, hsnoc]

/-- Tower expectation identity for adapted sums along an i.i.d. MRBCD trajectory:
replacing each step's stochastic term `ψ (z_s) (ξ_s)` by its conditional expectation
`Φ (z_s) = ∑ ξ, w ξ * ψ (z_s) ξ` preserves the trajectory expectation. -/
private theorem sum_trajWeight_adapted_eq {I J L : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hI : 0 < I) (hJ : 0 < J) {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    (proj : DualSpace N M → DualSpace N M) (η : ℕ → ℝ)
    (ε : ℝ) (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (z₀ : DualSpace N M)
    (ψ : DualSpace N M → MRBCDStep I J L → ℝ) :
    ∀ t : ℕ,
      ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
        (∑ s : Fin t, ψ (mrbcdIter proj η ε K z₀ ξs s.1) (ξs s)) =
      ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
        (∑ s : Fin t, ∑ ξ : MRBCDStep I J L,
          mrbcdStepWeight hI hJ E ξ * ψ (mrbcdIter proj η ε K z₀ ξs s.1) ξ) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    let w : MRBCDStep I J L → ℝ := mrbcdStepWeight hI hJ E
    have hw : ∑ ξ : MRBCDStep I J L, w ξ = 1 := sum_mrbcdStepWeight hI hJ hE
    let e := Fin.snocEquiv (fun _ : Fin (t + 1) ↦ MRBCDStep I J L)
    let snoc' : (Fin t → MRBCDStep I J L) → MRBCDStep I J L → Fin (t + 1) → MRBCDStep I J L :=
      fun p ξ ↦ Fin.snoc (α := fun _ ↦ MRBCDStep I J L) p ξ
    have hsplit : ∀ F : (Fin (t + 1) → MRBCDStep I J L) → ℝ,
        ∑ ξs : Fin (t + 1) → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs * F ξs =
        ∑ p : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E p *
          ∑ ξ : MRBCDStep I J L, w ξ * F (snoc' p ξ) := by
      intro F
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      have he : e (ξ, p) = snoc' p ξ := Fin.snocEquiv_apply _ _
      rw [he]
      have hprod : mrbcdTrajWeight hI hJ E (snoc' p ξ) =
          mrbcdTrajWeight hI hJ E p * w ξ := by
        unfold mrbcdTrajWeight
        rw [Fin.prod_univ_castSucc]
        simp [w, snoc']
      rw [hprod]
      ring
    rw [hsplit, hsplit]
    have hstep_lhs : ∀ p : Fin t → MRBCDStep I J L,
        ∑ ξ : MRBCDStep I J L, w ξ *
          (∑ s : Fin (t + 1), ψ (mrbcdIter proj η ε K z₀ (snoc' p ξ) s.1) (snoc' p ξ s)) =
        (∑ s : Fin t, ψ (mrbcdIter proj η ε K z₀ p s.1) (p s)) +
          ∑ ξ : MRBCDStep I J L, w ξ * ψ (mrbcdIter proj η ε K z₀ p t) ξ := by
      intro p
      have hinner : ∀ ξ : MRBCDStep I J L,
          ∑ s : Fin (t + 1), ψ (mrbcdIter proj η ε K z₀ (snoc' p ξ) s.1) (snoc' p ξ s) =
          (∑ s : Fin t, ψ (mrbcdIter proj η ε K z₀ p s.1) (p s)) +
            ψ (mrbcdIter proj η ε K z₀ p t) ξ := by
        intro ξ
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [snoc']
          rw [Fin.snoc_castSucc, Fin.val_castSucc,
            mrbcdIter_snoc_eq proj η ε K z₀ p ξ s.1 (Nat.le_of_lt s.2)]
        · dsimp only [snoc']
          rw [Fin.snoc_last, Fin.val_last, mrbcdIter_snoc_eq proj η ε K z₀ p ξ t le_rfl]
      simp_rw [hinner, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hw, one_mul]
    have hstep_rhs : ∀ p : Fin t → MRBCDStep I J L,
        ∑ ξ : MRBCDStep I J L, w ξ *
          (∑ s : Fin (t + 1), ∑ ξ' : MRBCDStep I J L,
            w ξ' * ψ (mrbcdIter proj η ε K z₀ (snoc' p ξ) s.1) ξ') =
        (∑ s : Fin t, ∑ ξ' : MRBCDStep I J L,
          w ξ' * ψ (mrbcdIter proj η ε K z₀ p s.1) ξ') +
          ∑ ξ' : MRBCDStep I J L, w ξ' * ψ (mrbcdIter proj η ε K z₀ p t) ξ' := by
      intro p
      have hinner : ∀ ξ : MRBCDStep I J L,
          ∑ s : Fin (t + 1), ∑ ξ' : MRBCDStep I J L,
            w ξ' * ψ (mrbcdIter proj η ε K z₀ (snoc' p ξ) s.1) ξ' =
          (∑ s : Fin t, ∑ ξ' : MRBCDStep I J L,
            w ξ' * ψ (mrbcdIter proj η ε K z₀ p s.1) ξ') +
            ∑ ξ' : MRBCDStep I J L, w ξ' * ψ (mrbcdIter proj η ε K z₀ p t) ξ' := by
        intro ξ
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ξ' _ ↦ ?_
          dsimp only [snoc']
          rw [Fin.val_castSucc, mrbcdIter_snoc_eq proj η ε K z₀ p ξ s.1 (Nat.le_of_lt s.2)]
        · refine Finset.sum_congr rfl fun ξ' _ ↦ ?_
          dsimp only [snoc']
          rw [Fin.val_last, mrbcdIter_snoc_eq proj η ε K z₀ p ξ t le_rfl]
      simp_rw [hinner]
      rw [← Finset.sum_mul, hw, one_mul]
    have hlhs_eq : ∑ p : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E p *
        ∑ ξ : MRBCDStep I J L, w ξ *
          (∑ s : Fin (t + 1), ψ (mrbcdIter proj η ε K z₀ (snoc' p ξ) s.1) (snoc' p ξ s)) =
        (∑ p : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E p *
          ∑ s : Fin t, ψ (mrbcdIter proj η ε K z₀ p s.1) (p s)) +
        ∑ p : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E p *
          ∑ ξ : MRBCDStep I J L, w ξ * ψ (mrbcdIter proj η ε K z₀ p t) ξ := by
      simp_rw [hstep_lhs, mul_add, Finset.sum_add_distrib]
    have hrhs_eq : ∑ p : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E p *
        ∑ ξ : MRBCDStep I J L, w ξ *
          (∑ s : Fin (t + 1), ∑ ξ' : MRBCDStep I J L,
            mrbcdStepWeight hI hJ E ξ' * ψ (mrbcdIter proj η ε K z₀ (snoc' p ξ) s.1) ξ') =
        (∑ p : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E p *
          ∑ s : Fin t, ∑ ξ' : MRBCDStep I J L,
            mrbcdStepWeight hI hJ E ξ' * ψ (mrbcdIter proj η ε K z₀ p s.1) ξ') +
        ∑ p : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E p *
          ∑ ξ' : MRBCDStep I J L, w ξ' * ψ (mrbcdIter proj η ε K z₀ p t) ξ' := by
      have hsr : ∀ p : Fin t → MRBCDStep I J L,
          ∑ ξ : MRBCDStep I J L, w ξ *
            (∑ s : Fin (t + 1), ∑ ξ' : MRBCDStep I J L,
              mrbcdStepWeight hI hJ E ξ' * ψ (mrbcdIter proj η ε K z₀ (snoc' p ξ) s.1) ξ') =
          (∑ s : Fin t, ∑ ξ' : MRBCDStep I J L,
            mrbcdStepWeight hI hJ E ξ' * ψ (mrbcdIter proj η ε K z₀ p s.1) ξ') +
            ∑ ξ' : MRBCDStep I J L, w ξ' * ψ (mrbcdIter proj η ε K z₀ p t) ξ' :=
        fun p ↦ hstep_rhs p
      simp_rw [hsr, mul_add, Finset.sum_add_distrib]
    rw [hlhs_eq, hrhs_eq, ih]

/-- Core stochastic ascent gap reduction: converts the expected linearized regret into the
expected optimality gap `𝔼 |F_ε(z̄^t) - F_ε(z*)|`. -/
private theorem mrbcd_expected_gap_le_of_sum_inner {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hI : 0 < I) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    {C : Set (DualSpace N M)} (hC : Convex ℝ C) {proj : DualSpace N M → DualSpace N M}
    (hP : IsPythagoreanProjection C proj) {z₀ zstar : DualSpace N M}
    (hz₀ : z₀ ∈ C) (hzstar_opt : ∀ z ∈ C, dualObj ε K E z ≤ dualObj ε K E zstar)
    (η : ℕ → ℝ) {B : ℝ}
    (hreg : ∀ ξs : Fin t → MRBCDStep I J L,
      ∑ s : Fin t, inner ℝ (-mrbcdStochGrad N M ε K (mrbcdIter proj η ε K z₀ ξs s.1) (ξs s))
        (mrbcdIter proj η ε K z₀ ξs s.1 - zstar) ≤ B) :
    ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
        |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - dualObj ε K E zstar| ≤
      B / ((L : ℝ) * (t : ℝ)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let ψ : DualSpace N M → MRBCDStep I J L → ℝ :=
    fun z ξ ↦ inner ℝ (-mrbcdStochGrad N M ε K z ξ) (z - zstar)
  have htower := sum_trajWeight_adapted_eq hI hJ hE proj η ε K z₀ ψ t
  have hexp_inner : ∀ z : DualSpace N M,
      ∑ ξ : MRBCDStep I J L, mrbcdStepWeight hI hJ E ξ * ψ z ξ =
      (L : ℝ) * inner ℝ (fullGrad ε K E z) (zstar - z) := by
    intro z
    dsimp only [ψ]
    have h1 : ∀ ξ : MRBCDStep I J L, mrbcdStepWeight hI hJ E ξ *
        inner ℝ (-mrbcdStochGrad N M ε K z ξ) (z - zstar) =
        inner ℝ (mrbcdStepWeight hI hJ E ξ • mrbcdStochGrad N M ε K z ξ) (zstar - z) := by
      intro ξ
      rw [inner_smul_left, conj_trivial, inner_neg_left, ← neg_sub zstar z, inner_neg_right,
        neg_neg]
    simp_rw [h1, ← sum_inner, mrbcdStochGrad_unbiased hI hJ hE ε K z, inner_smul_left,
      conj_trivial]
  have hgap_path : ∀ ξs : Fin t → MRBCDStep I J L,
      (L : ℝ) * (t : ℝ) *
        |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - dualObj ε K E zstar| ≤
      ∑ s : Fin t, ∑ ξ : MRBCDStep I J L,
        mrbcdStepWeight hI hJ E ξ * ψ (mrbcdIter proj η ε K z₀ ξs s.1) ξ := by
    intro ξs
    have havg_le : dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) ≤ dualObj ε K E zstar :=
      hzstar_opt _ (mrbcdAvg_mem hC hP hz₀ ht η ε K ξs)
    rw [abs_of_nonpos (sub_nonpos.mpr havg_le), neg_sub]
    have hjensen := sum_dualObj_le_dualObj_avg hε hK hE.nonneg ht
      (fun s : Fin t ↦ mrbcdIter proj η ε K z₀ ξs s.1)
    have hsum_gap : (t : ℝ) * (dualObj ε K E zstar -
        dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs)) ≤
        ∑ s : Fin t, (dualObj ε K E zstar -
          dualObj ε K E (mrbcdIter proj η ε K z₀ ξs s.1)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hmul := (div_le_iff₀ htpos).mp hjensen
      change ∑ s : Fin t, dualObj ε K E (mrbcdIter proj η ε K z₀ ξs s.1) ≤
        dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) * (t : ℝ) at hmul
      linarith
    have hconc : ∑ s : Fin t, (dualObj ε K E zstar -
        dualObj ε K E (mrbcdIter proj η ε K z₀ ξs s.1)) ≤
        ∑ s : Fin t, inner ℝ (fullGrad ε K E (mrbcdIter proj η ε K z₀ ξs s.1))
          (zstar - mrbcdIter proj η ε K z₀ ξs s.1) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hc := dualObj_first_order_concave hε hK hE.nonneg
        (mrbcdIter proj η ε K z₀ ξs s.1) zstar
      linarith
    simp_rw [hexp_inner, ← Finset.mul_sum]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsum_gap.trans hconc) hLpos.le
  have hmul_le : (L : ℝ) * (t : ℝ) *
      ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
        |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - dualObj ε K E zstar| ≤ B := by
    calc (L : ℝ) * (t : ℝ) *
          ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
            |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - dualObj ε K E zstar|
        = ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
            ((L : ℝ) * (t : ℝ) *
              |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - dualObj ε K E zstar|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξs _ ↦ by ring
      _ ≤ ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
            (∑ s : Fin t, ∑ ξ : MRBCDStep I J L,
              mrbcdStepWeight hI hJ E ξ * ψ (mrbcdIter proj η ε K z₀ ξs s.1) ξ) :=
          Finset.sum_le_sum fun ξs _ ↦
            mul_le_mul_of_nonneg_left (hgap_path ξs) (mrbcdTrajWeight_nonneg hI hJ hE ξs)
      _ = ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
            (∑ s : Fin t, ψ (mrbcdIter proj η ε K z₀ ξs s.1) (ξs s)) := htower.symm
      _ ≤ ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs * B :=
          Finset.sum_le_sum fun ξs _ ↦
            mul_le_mul_of_nonneg_left (hreg ξs) (mrbcdTrajWeight_nonneg hI hJ hE ξs)
      _ = B := by rw [← Finset.sum_mul, sum_mrbcdTrajWeight hI hJ hE, one_mul]
  exact (le_div_iff₀ (mul_pos hLpos htpos)).mpr (by linarith)

/-- Sharp constant-step convergence bound for projected MRBCD with step size
`η = 1 / (L (√t + L_F))`. -/
theorem le_algorithm_error_sharp {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hI : 0 < I) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    {C : Set (DualSpace N M)} (hC : Convex ℝ C) {proj : DualSpace N M → DualSpace N M}
    (hP : IsPythagoreanProjection C proj) {z₀ zstar : DualSpace N M}
    (hz₀ : z₀ ∈ C) (hzstar : zstar ∈ C)
    (hzstar_opt : ∀ z ∈ C, dualObj ε K E z ≤ dualObj ε K E zstar)
    {R₀ R L_F : ℝ} (hR₀ : ‖z₀ - zstar‖ ≤ R₀) (hL_F : 0 ≤ L_F)
    (hR : ∀ z ∈ C, ∀ ξ : MRBCDStep I J L, ‖mrbcdStochGrad N M ε K z ξ‖ ≤ (L : ℝ) * R) :
    let η : ℕ → ℝ := fun _ ↦ 1 / ((L : ℝ) * (Real.sqrt (t : ℝ) + L_F))
    ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
        |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - dualObj ε K E zstar| ≤
      ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (2 * (t : ℝ)) := by
  intro η
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsqt : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htpos
  have hcpos : 0 < 1 / ((L : ℝ) * (Real.sqrt (t : ℝ) + L_F)) := by positivity
  let c : ℝ := 1 / ((L : ℝ) * (Real.sqrt (t : ℝ) + L_F))
  let B : ℝ := R₀ ^ 2 / (2 * c) + c * ((t : ℝ) * ((L : ℝ) * R) ^ 2) / 2
  have hreg : ∀ ξs : Fin t → MRBCDStep I J L,
      ∑ s : Fin t, inner ℝ (-mrbcdStochGrad N M ε K (mrbcdIter proj η ε K z₀ ξs s.1) (ξs s))
        (mrbcdIter proj η ε K z₀ ξs s.1 - zstar) ≤ B := by
    intro ξs
    let grad : ℕ → DualSpace N M → DualSpace N M :=
      fun s z ↦ if hs : s < t then -mrbcdStochGrad N M ε K z (ξs ⟨s, hs⟩) else 0
    have hogd := ogd_sum_inner_le_of_const (K := C) (proj := proj) (grad := grad)
      (x₀ := z₀) hP (c := c) hcpos hzstar t
    have hlhs : ∑ s ∈ Finset.range t,
        inner ℝ (grad s (ogd proj (fun _ ↦ c) grad z₀ s))
          (ogd proj (fun _ ↦ c) grad z₀ s - zstar) =
        ∑ s : Fin t, inner ℝ (-mrbcdStochGrad N M ε K (mrbcdIter proj η ε K z₀ ξs s.1) (ξs s))
          (mrbcdIter proj η ε K z₀ ξs s.1 - zstar) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : s.1 < t := s.2
      simp only [grad, mrbcdIter, hs, ↓reduceDIte]
      rfl
    have hnorm0 : ‖z₀ - zstar‖ ^ 2 ≤ R₀ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hR₀ 2
    have hgrad_sq : ∑ s ∈ Finset.range t, ‖grad s (ogd proj (fun _ ↦ c) grad z₀ s)‖ ^ 2 ≤
        (t : ℝ) * ((L : ℝ) * R) ^ 2 := by
      calc ∑ s ∈ Finset.range t, ‖grad s (ogd proj (fun _ ↦ c) grad z₀ s)‖ ^ 2
          ≤ ∑ _s ∈ Finset.range t, ((L : ℝ) * R) ^ 2 := by
            refine Finset.sum_le_sum fun s hs ↦ ?_
            have hst : s < t := Finset.mem_range.mp hs
            have hmem : ogd proj (fun _ ↦ c) grad z₀ s ∈ C := ogd_mem hP hz₀ s
            have hgn : ‖grad s (ogd proj (fun _ ↦ c) grad z₀ s)‖ ≤ (L : ℝ) * R := by
              simp only [grad, hst, ↓reduceDIte, norm_neg]
              exact hR _ hmem (ξs ⟨s, hst⟩)
            exact pow_le_pow_left₀ (norm_nonneg _) hgn 2
        _ = (t : ℝ) * ((L : ℝ) * R) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [hlhs] at hogd
    have h1 : ‖z₀ - zstar‖ ^ 2 / (2 * c) ≤ R₀ ^ 2 / (2 * c) :=
      div_le_div_of_nonneg_right hnorm0 (by positivity)
    have h2 : c * (∑ s ∈ Finset.range t, ‖grad s (ogd proj (fun _ ↦ c) grad z₀ s)‖ ^ 2) / 2 ≤
        c * ((t : ℝ) * ((L : ℝ) * R) ^ 2) / 2 := by
      gcongr
    calc ∑ s : Fin t, inner ℝ (-mrbcdStochGrad N M ε K (mrbcdIter proj η ε K z₀ ξs s.1) (ξs s))
            (mrbcdIter proj η ε K z₀ ξs s.1 - zstar)
        ≤ ‖z₀ - zstar‖ ^ 2 / (2 * c) +
            c * (∑ s ∈ Finset.range t, ‖grad s (ogd proj (fun _ ↦ c) grad z₀ s)‖ ^ 2) / 2 := hogd
      _ ≤ R₀ ^ 2 / (2 * c) + c * ((t : ℝ) * ((L : ℝ) * R) ^ 2) / 2 := add_le_add h1 h2
  have hmain := mrbcd_expected_gap_le_of_sum_inner hI hJ hL ht hε hK hE hC hP hz₀ hzstar_opt η hreg
  refine hmain.trans ?_
  have hden : Real.sqrt (t : ℝ) + L_F ≠ 0 := by positivity
  have hterm1 : R₀ ^ 2 / (2 * c) / ((L : ℝ) * (t : ℝ)) =
      (Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 / (2 * (t : ℝ)) := by
    dsimp only [c]
    field_simp [hLpos.ne', htpos.ne', hden]
  have hterm2 : c * ((t : ℝ) * ((L : ℝ) * R) ^ 2) / 2 / ((L : ℝ) * (t : ℝ)) ≤
      Real.sqrt (t : ℝ) * R ^ 2 / (2 * (t : ℝ)) := by
    have heq : c * ((t : ℝ) * ((L : ℝ) * R) ^ 2) / 2 / ((L : ℝ) * (t : ℝ)) =
        R ^ 2 / (2 * (Real.sqrt (t : ℝ) + L_F)) := by
      dsimp only [c]
      field_simp [hLpos.ne', htpos.ne', hden]
    have hle : R ^ 2 / (2 * (Real.sqrt (t : ℝ) + L_F)) ≤ R ^ 2 / (2 * Real.sqrt (t : ℝ)) := by
      gcongr
      linarith
    have hsq : R ^ 2 / (2 * Real.sqrt (t : ℝ)) = Real.sqrt (t : ℝ) * R ^ 2 / (2 * (t : ℝ)) := by
      have hsqt2 : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt htpos.le
      field_simp [hsqt.ne', htpos.ne']
      nlinarith [hsqt2]
    linarith
  have hBdiv : B / ((L : ℝ) * (t : ℝ)) =
      R₀ ^ 2 / (2 * c) / ((L : ℝ) * (t : ℝ)) +
      c * ((t : ℝ) * ((L : ℝ) * R) ^ 2) / 2 / ((L : ℝ) * (t : ℝ)) := add_div _ _ _
  rw [hBdiv, hterm1, add_div]
  linarith

/-- **Lemma 1 (`le:algorithm-error`, `main.tex:949-962`).**

For projected MRBCD on any closed convex domain `C` containing `z₀` and an optimal potential
`z* ∈ C*` on which the stochastic block gradients satisfy `‖g_MRBCD(z, ξ)‖ ≤ L · R`, running `t`
iterations with constant step size `η = 1 / (L (√t + L_F))` achieves the exact bound of
`eq:convergence-theorem` (`main.tex:958`):
`𝔼 |F_ε(ū^t, v̄^t; K̂, E) - F_ε(u*, v*; K̂, E)| ≤ I J ((√t + L_F) R₀² + √t R²) / t`. -/
theorem le_algorithm_error {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hI : 0 < I) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    {C : Set (DualSpace N M)} (hC : Convex ℝ C) {proj : DualSpace N M → DualSpace N M}
    (hP : IsPythagoreanProjection C proj) {z₀ zstar : DualSpace N M}
    (hz₀ : z₀ ∈ C) (hzstar : zstar ∈ C)
    (hzstar_opt : ∀ z ∈ C, dualObj ε K E z ≤ dualObj ε K E zstar)
    {R₀ R L_F : ℝ} (hR₀ : ‖z₀ - zstar‖ ≤ R₀) (hL_F : 0 ≤ L_F)
    (hR : ∀ z ∈ C, ∀ ξ : MRBCDStep I J L, ‖mrbcdStochGrad N M ε K z ξ‖ ≤ (L : ℝ) * R) :
    let η : ℕ → ℝ := fun _ ↦ 1 / ((L : ℝ) * (Real.sqrt (t : ℝ) + L_F))
    ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
        |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - dualObj ε K E zstar| ≤
      ((I * J : ℕ) : ℝ) *
        ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) := by
  have hsharp := le_algorithm_error_sharp hI hJ hL ht hε hK hE hC hP hz₀ hzstar hzstar_opt
    hR₀ hL_F hR
  refine hsharp.trans ?_
  have hnum : 0 ≤ (Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2 := by positivity
  have hIJ : (1 : ℝ) ≤ ((I * J : ℕ) : ℝ) := by
    have : 1 ≤ I * J := Nat.mul_pos hI hJ
    exact_mod_cast this
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  calc ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (2 * (t : ℝ))
      ≤ ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) htpos]
        nlinarith
    _ = 1 * ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) := by ring
    _ ≤ ((I * J : ℕ) : ℝ) *
        ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) := by
        gcongr

/-- **Algorithm 2 diminishing step-size convergence (`η_s = η / √(s + 1)`, `main.tex:890`)**:
on a bounded convex domain `C` of diameter at most `D`, running `t > 0` steps of projected MRBCD
with `η_s = η / √(s + 1)` achieves expected optimality gap at most
`(D² / (2 L η) + η L R²) / √t`. -/
theorem le_algorithm_error_diminishing {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hI : 0 < I) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t)
    {ε : ℝ} (hε : 0 < ε) {K : Matrix (SrcIdx N) (TgtIdx M) ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {E : Fin I → Fin J → ℝ} (hE : IsCommProtocol E)
    {C : Set (DualSpace N M)} (hC : Convex ℝ C) {proj : DualSpace N M → DualSpace N M}
    (hP : IsPythagoreanProjection C proj) {z₀ zstar : DualSpace N M}
    (hz₀ : z₀ ∈ C) (hzstar : zstar ∈ C)
    (hzstar_opt : ∀ z ∈ C, dualObj ε K E z ≤ dualObj ε K E zstar)
    {D R η₀ : ℝ} (hη₀ : 0 < η₀) (hD : ∀ x ∈ C, ∀ y ∈ C, ‖x - y‖ ≤ D)
    (hR : ∀ z ∈ C, ∀ ξ : MRBCDStep I J L, ‖mrbcdStochGrad N M ε K z ξ‖ ≤ (L : ℝ) * R) :
    let η : ℕ → ℝ := fun s ↦ η₀ / Real.sqrt ((s : ℝ) + 1)
    ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
        |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - dualObj ε K E zstar| ≤
      (D ^ 2 / (2 * (L : ℝ) * η₀) + η₀ * (L : ℝ) * R ^ 2) / Real.sqrt (t : ℝ) := by
  intro η
  rcases Nat.exists_eq_succ_of_ne_zero ht.ne' with ⟨T, rfl⟩
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hsqT : 0 < Real.sqrt ((T : ℝ) + 1) := Real.sqrt_pos.mpr hTpos
  let ξ₀ : MRBCDStep I J L := (⟨0, hI⟩, ⟨0, hJ⟩, fun _ ↦ ⟨0, hJ⟩, fun _ ↦ ⟨0, hI⟩)
  have hR_nonneg : 0 ≤ R := by
    have h0 : 0 ≤ ‖mrbcdStochGrad N M ε K z₀ ξ₀‖ := norm_nonneg _
    have h1 := hR z₀ hz₀ ξ₀
    nlinarith
  let G : ℝ := (L : ℝ) * R
  have hG_nonneg : 0 ≤ G := mul_nonneg hLpos.le hR_nonneg
  let B : ℝ := D ^ 2 / (2 * η₀) * Real.sqrt ((T : ℝ) + 1) +
    η₀ * G ^ 2 * (Real.sqrt ((T : ℝ) + 1) - 1 / 2)
  have hreg : ∀ ξs : Fin (T + 1) → MRBCDStep I J L,
      ∑ s : Fin (T + 1),
        inner ℝ (-mrbcdStochGrad N M ε K (mrbcdIter proj η ε K z₀ ξs s.1) (ξs s))
          (mrbcdIter proj η ε K z₀ ξs s.1 - zstar) ≤ B := by
    intro ξs
    let grad : ℕ → DualSpace N M → DualSpace N M :=
      fun s z ↦ if hs : s < T + 1 then -mrbcdStochGrad N M ε K z (ξs ⟨s, hs⟩) else 0
    have hgrad_bd : ∀ s, ∀ z ∈ C, ‖grad s z‖ ≤ G := by
      intro s z hz
      dsimp only [grad]
      split_ifs with hs
      · rw [norm_neg]
        exact hR z hz (ξs ⟨s, hs⟩)
      · simpa using hG_nonneg
    have hogd := ogd_sum_inner_le_sqrt (K := C) (proj := proj) (grad := grad) (x₀ := z₀)
      hP hz₀ hD hgrad_bd hη₀ hzstar T
    have hlhs : ∑ s ∈ Finset.range (T + 1),
        inner ℝ (grad s (ogd proj η grad z₀ s)) (ogd proj η grad z₀ s - zstar) =
        ∑ s : Fin (T + 1),
          inner ℝ (-mrbcdStochGrad N M ε K (mrbcdIter proj η ε K z₀ ξs s.1) (ξs s))
            (mrbcdIter proj η ε K z₀ ξs s.1 - zstar) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hs : s.1 < T + 1 := s.2
      simp only [grad, mrbcdIter, hs, ↓reduceDIte]
    rw [← hlhs]
    exact hogd
  have hmain := mrbcd_expected_gap_le_of_sum_inner hI hJ hL (Nat.succ_pos T) hε hK hE hC hP
    hz₀ hzstar_opt η hreg
  refine hmain.trans ?_
  have hB_le : B ≤ (D ^ 2 / (2 * η₀) + η₀ * ((L : ℝ) * R) ^ 2) * Real.sqrt ((T : ℝ) + 1) := by
    dsimp only [B, G]
    have : 0 ≤ η₀ * ((L : ℝ) * R) ^ 2 * (1 / 2) := by positivity
    linarith
  have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  calc B / ((L : ℝ) * ((T : ℝ) + 1))
      ≤ ((D ^ 2 / (2 * η₀) + η₀ * ((L : ℝ) * R) ^ 2) * Real.sqrt ((T : ℝ) + 1)) /
          ((L : ℝ) * ((T : ℝ) + 1)) := by gcongr
    _ = (D ^ 2 / (2 * (L : ℝ) * η₀) + η₀ * (L : ℝ) * R ^ 2) / Real.sqrt ((T : ℝ) + 1) := by
        have hsq : Real.sqrt ((T : ℝ) + 1) ^ 2 = (T : ℝ) + 1 := Real.sq_sqrt hTpos.le
        field_simp [hLpos.ne', hη₀.ne', hTpos.ne', hsqT.ne']
        rw [hsq]

end

end

end Papers.arxiv_2301_12065
