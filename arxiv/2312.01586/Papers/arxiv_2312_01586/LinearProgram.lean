module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Xia, Zhihui Yu, Peter W. Glynn, "On the
   Maximization of Long-Run Reward CVaR for Markov Decision Processes", arXiv:2312.01586,
   https://arxiv.org/abs/2312.01586. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01586.StationaryOptimum
public import PaperLib.Geometry.Convex.MinkowskiCaratheodory

import PaperLib.Probability.MarkovChain.Unichain
import Mathlib.Analysis.Convex.Combination

/-!
# Linear Programming Reductions, Denardo Vertices, and Optimality Recovery

Algorithmic reductions for Xia–Yu–Glynn (*On the Maximization of Long-Run Reward CVaR for Markov
Decision Processes*, `arXiv:2312.01586v1`), proved under standard Lean axioms:

* **Denardo extreme-point characterization**: every extreme point of `occupancyPolytope M` is a
  deterministic-policy occupancy (`extremePoints_occupancyPolytope_eq`), yielding finiteness,
  Minkowski–Carathéodory convex-hull representation
  (`occupancyPolytope_eq_convexHull_extremePoints`,
  `exists_convexCombination_extremePoints_of_mem_occupancyPolytope`), upper and exact vertex counts
  (`card_extremePoints_occupancyPolytope_le`, `card_extremePoints_occupancyPolytope_eq_of_pos`),
  and a transient-state counterexample (`exists_ergodicMDP_card_extremePoints_lt_prod`).
* **Mathematical and linear program reductions**: primal/dual infinite-constraint saddle programs
  (`IsPrimalMPFeasible`, `IsDualMPFeasible`), reduced vertex/breakpoint programs
  (`IsPrimalLPFeasible`, `IsDualLPFeasible`), big-M mixed-integer LP (`IsPrimalMILPFeasible`), and
  linearized primal/dual LPs (`IsPrimalLP1Feasible`, `IsDualLP1Feasible`) with full feasibility,
  optimality, and existence equivalences.
* **Saddle-point and dual-only policy recovery**: saddle-point recovery
  (`isCVaRSaddlePoint_of_isPrimalLP1Optimal_of_isDualLP1Optimal`), dual-only policy recovery
  (`policyOfOccupancy_optimal_of_isDualLP1Optimal`), and constraint counts
  (`dualLP1ConstraintCount_eq`, `primalLP1ConstraintCount_le`).

## Main declarations

* `Papers.«arxiv-2312.01586».extremePoints_occupancyPolytope_eq`,
  `Papers.«arxiv-2312.01586».occupancyPolytope_eq_convexHull_extremePoints`,
  `Papers.«arxiv-2312.01586».card_extremePoints_occupancyPolytope_le`,
  `Papers.«arxiv-2312.01586».card_extremePoints_occupancyPolytope_eq_of_pos`,
  `Papers.«arxiv-2312.01586».exists_ergodicMDP_card_extremePoints_lt_prod`,
  `Papers.«arxiv-2312.01586».not_forall_ergodicMDP_card_extremePoints_eq_prod`.
* `Papers.«arxiv-2312.01586».IsPrimalMPFeasible`, `Papers.«arxiv-2312.01586».IsDualMPFeasible`,
  `Papers.«arxiv-2312.01586».IsPrimalLPFeasible`, `Papers.«arxiv-2312.01586».IsDualLPFeasible`,
  `Papers.«arxiv-2312.01586».IsPrimalMILPFeasible`,
  `Papers.«arxiv-2312.01586».IsPrimalLP1Feasible`, `Papers.«arxiv-2312.01586».IsDualLP1Feasible`,
  `Papers.«arxiv-2312.01586».isDualLP1Feasible_iff_isDualMPFeasible`,
  `Papers.«arxiv-2312.01586».isPrimalMPFeasible_iff_isPrimalLPFeasible`,
  `Papers.«arxiv-2312.01586».isPrimalMILPOptimal_iff`,
  `Papers.«arxiv-2312.01586».isPrimalLP1Optimal_iff_isPrimalMPOptimal`,
  `Papers.«arxiv-2312.01586».exists_isPrimalLP1Optimal`,
  `Papers.«arxiv-2312.01586».exists_isDualLP1Optimal`.
* `Papers.«arxiv-2312.01586».isCVaRSaddlePoint_of_isPrimalLP1Optimal_of_isDualLP1Optimal`,
  `Papers.«arxiv-2312.01586».policyOfOccupancy_optimal_of_isDualLP1Optimal`,
  `Papers.«arxiv-2312.01586».isCVaRSaddlePoint_and_policy_optimal_of_LP1Optimal`,
  `Papers.«arxiv-2312.01586».eq_policyOfOccupancy_of_pos_eq`,
  `Papers.«arxiv-2312.01586».dualLP1ConstraintCount_eq`,
  `Papers.«arxiv-2312.01586».primalLP1ConstraintCount_le`,
  `Papers.«arxiv-2312.01586».not_forall_ergodicMDP_primalLP1ConstraintCount_eq`.

## Source correspondence

* Section 4 (`\label{sec:alg}`): `\label{equ:primal MP}`, `\label{equ:dual MP}`,
  `\label{equ:dual LP}`, `\label{equ:primal LP}`, `\label{equ:primal LP11}`,
  `\label{equ:primal LP1}`, `\label{equ:dual LP1}`, `\label{thm:com}`, `\label{equ:optimal}`,
  constraint-count bounds, and dual-only optimality sufficiency remark.

## Formalization notes

* Section 4 asserts via Denardo (1970) that the number of basic feasible solutions of
  `occupancyPolytope M` equals `∏ i : S, (M.adm i).card`. Under `IsErgodicMDP M` alone, transient
  states can have zero stationary probability under every deterministic policy, so distinct
  deterministic policies may share the same `stationaryOccup`; equality holds when all states have
  positive stationary probability (`card_extremePoints_occupancyPolytope_eq_of_pos`), whereas in
  general only `≤` holds (`exists_ergodicMDP_card_extremePoints_lt_prod`).
-/

public section

namespace Papers.arxiv_2312_01586

open Filter Finset ProbabilityTheory Set
open scoped BigOperators Matrix Topology

variable {S A : Type*} [Fintype S] [Fintype A]

/-! ### Part 1: Denardo Extreme-Point Characterization and Convex Hull -/

private lemma card_admPairs_filter_eq (M : FiniteAdmMDP S A) (P : S × A → Prop) [DecidablePred P] :
    (M.admPairs.filter P).card = ∑ i : S, ((M.adm i).filter (fun a ↦ P (i, a))).card := by
  classical
  have hbi : M.admPairs.filter P =
      Finset.univ.biUnion (fun i : S ↦ ((M.adm i).filter (fun a ↦ P (i,
        a))).image (Prod.mk i)) := by
    ext ⟨i, a⟩
    simp only [Finset.mem_filter, M.mem_admPairs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨ha, hp⟩ ↦ ⟨i, a, ⟨ha, hp⟩, rfl, rfl⟩,
      by rintro ⟨_, _, ⟨ha, hp⟩, rfl, rfl⟩; exact ⟨ha, hp⟩⟩
  rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hij ?_
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩; exact (Prod.mk.inj heq).1.symm

private lemma policyOfOccupancy_eq_toStationary_of_off_zero (M : FiniteAdmMDP S A)
    (d : DeterministicPolicy M) {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M)
    (hzero : ∀ (i : S), ∀ a ∈ M.adm i, a ≠ d.act i → x (i, a) = 0) :
    policyOfOccupancy M d.toStationary x = d.toStationary := by
  classical
  have hx_nn := ((mem_occupancyPolytope_iff M).mp hx).2.1; ext i a
  by_cases hpos : 0 < ∑ b ∈ M.adm i, x (i, b)
  · by_cases ha : a ∈ M.adm i
    · have hsum_eq : ∑ b ∈ M.adm i, x (i, b) = x (i, d.act i) := Finset.sum_eq_single (d.act i)
        (fun b hb hne ↦ hzero i b hb hne) (fun hnot ↦ absurd (d.mem_adm i) hnot)
      rw [policyOfOccupancy_act_of_pos M d.toStationary hx hpos ha,
        DeterministicPolicy.toStationary_act, hsum_eq]
      by_cases hda : d.act i = a
      · subst hda; simp [show x (i, d.act i) ≠ 0 by linarith]
      · simp [hda, hzero i a ha (Ne.symm hda)]
    · rw [(policyOfOccupancy M d.toStationary x).zero_of_notMem i a ha,
        d.toStationary.zero_of_notMem i a ha]
  · exact policyOfOccupancy_act_of_zero M d.toStationary
      (le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun b _ ↦ hx_nn (i, b))) a
/-- **Denardo extreme-point characterization**: under `IsErgodicMDP M`, the extreme points of
`occupancyPolytope M` are precisely the steady-state occupancy vectors `stationaryOccup M hErg`
induced by stationary deterministic policies. -/
theorem extremePoints_occupancyPolytope_eq [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) :
    (occupancyPolytope M).extremePoints ℝ =
      Set.range (fun d : DeterministicPolicy M ↦ stationaryOccup M hErg d.toStationary) := by
  classical
  ext x; refine ⟨fun hx ↦ ?_, ?_⟩
  · set S_pos := Finset.univ.filter (fun i : S ↦ 0 < ∑ a ∈ M.adm i, x (i, a))
    set supp_i : S → Finset A := fun i ↦ (M.adm i).filter (fun a ↦ 0 < x (i, a))
    have hx_nn := ((mem_occupancyPolytope_iff M).mp hx.1).2.1
    have hcard_le : ∑ j ∈ S_pos, (supp_i j).card ≤ S_pos.card := by
      have h := card_posSupport_le_of_mem_extremePoints_occupancyPolytope M hx
      rw [card_admPairs_filter_eq M (fun p ↦ 0 < x p)] at h
      refine (Finset.sum_subset (Finset.subset_univ S_pos) fun i _ hi ↦ ?_).trans_le h
      have hsum0 : ∑ a ∈ M.adm i, x (i, a) = 0 :=
        le_antisymm (not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
          (Finset.sum_nonneg fun a _ ↦ hx_nn (i, a))
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha; rcases Finset.mem_filter.mp ha with ⟨ha_adm, ha_pos⟩
      linarith [(Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hx_nn (i, b)).mp hsum0 a ha_adm]
    have hge1 : ∀ i ∈ S_pos, 1 ≤ (supp_i i).card := fun i hi ↦ by
      rw [Finset.one_le_card]; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall0 : ∀ a ∈ M.adm i, x (i, a) = 0 := fun a ha ↦
        le_antisymm (not_lt.mp fun hpos ↦ Finset.eq_empty_iff_forall_notMem.mp hemp a
          (Finset.mem_filter.mpr ⟨ha, hpos⟩)) (hx_nn (i, a))
      linarith [Finset.sum_eq_zero hall0, (Finset.mem_filter.mp hi).2]
    have hcard1 : ∀ i ∈ S_pos, (supp_i i).card = 1 := fun i hi ↦ by
      by_contra hne
      have hsum_lt := Finset.sum_lt_sum (fun j hj ↦ hge1 j hj)
        ⟨i, hi, lt_of_le_of_ne (hge1 i hi) (Ne.symm hne)⟩
      rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum_lt; omega
    have hex : ∀ i ∈ S_pos, ∃ a : A, supp_i i = {a} :=
      fun i hi ↦ Finset.card_eq_one.mp (hcard1 i hi)
    let d : DeterministicPolicy M :=
      { act := fun i ↦ if hi : i ∈ S_pos then (hex i hi).choose else (M.adm_nonempty i).choose
        mem_adm := fun i ↦ by
          by_cases hi : i ∈ S_pos
          · simp only [hi, ↓reduceDIte]
            exact (Finset.mem_filter.mp ((hex i hi).choose_spec.symm ▸
              Finset.mem_singleton_self _)).1
          · simp only [hi, ↓reduceDIte]; exact (M.adm_nonempty i).choose_spec }
    refine ⟨d, ?_⟩; dsimp only
    have hpol := policyOfOccupancy_eq_toStationary_of_off_zero M d hx.1 fun i b hb hne ↦ by
      by_cases hi : i ∈ S_pos
      · have hspec : supp_i i = {d.act i} := by
          simpa only [d, hi, ↓reduceDIte] using (hex i hi).choose_spec
        exact le_antisymm (not_lt.mp fun hbp ↦ Finset.notMem_singleton.mpr hne
          (hspec ▸ Finset.mem_filter.mpr ⟨hb, hbp⟩)) (hx_nn (i, b))
      · have hsum0 : ∑ c ∈ M.adm i, x (i, c) = 0 :=
          le_antisymm (not_lt.mp fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
            (Finset.sum_nonneg fun c _ ↦ hx_nn (i, c))
        exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ hx_nn (i, c)).mp hsum0 b hb
    rw [← hpol, stationaryOccup_policyOfOccupancy M hErg d.toStationary hx.1]
  · rintro ⟨d, rfl⟩; rw [mem_extremePoints_iff_left]
    refine ⟨stationaryOccup_mem_occupancyPolytope M hErg d.toStationary,
      fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha_pos, hb_pos, _, hcomb⟩ ↦ ?_⟩
    have hx₁_nn := ((mem_occupancyPolytope_iff M).mp hx₁).2.1
    have hx₂_nn := ((mem_occupancyPolytope_iff M).mp hx₂).2.1
    have hpol := policyOfOccupancy_eq_toStationary_of_off_zero M d hx₁ fun i a' _ hne ↦ by
      have hpt := congr_fun hcomb (i, a')
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stationaryOccup_apply,
        DeterministicPolicy.toStationary_act, hne.symm, ↓reduceIte, mul_zero] at hpt
      nlinarith [hx₁_nn (i, a'), hx₂_nn (i, a')]
    rw [← stationaryOccup_policyOfOccupancy M hErg d.toStationary hx₁, hpol]

/-- Under `IsErgodicMDP M`, `occupancyPolytope M` has finitely many extreme points. -/
theorem finite_extremePoints_occupancyPolytope [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) :
    ((occupancyPolytope M).extremePoints ℝ).Finite := by
  have _ : Finite (DeterministicPolicy M) := DeterministicPolicy.finite_deterministicPolicy M
  rw [extremePoints_occupancyPolytope_eq M hErg]; exact Set.finite_range _

/-- **Minkowski–Carathéodory convex-hull identity** for `occupancyPolytope M`. -/
theorem occupancyPolytope_eq_convexHull_extremePoints (M : FiniteAdmMDP S A) :
    convexHull ℝ ((occupancyPolytope M).extremePoints ℝ) = occupancyPolytope M :=
  (isCompact_occupancyPolytope M).convexHull_extremePoints (convex_occupancyPolytope M)

/-- Every `x ∈ occupancyPolytope M` is a finite convex combination of extreme points of
`occupancyPolytope M`. -/
theorem exists_convexCombination_extremePoints_of_mem_occupancyPolytope
    (M : FiniteAdmMDP S A) {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) :
    ∃ (T : Finset (S × A → ℝ)) (w : (S × A → ℝ) → ℝ),
      (T : Set (S × A → ℝ)) ⊆ (occupancyPolytope M).extremePoints ℝ ∧
      (∀ v ∈ T, 0 ≤ w v) ∧ (∑ v ∈ T, w v = 1) ∧ T.centerMass w id = x := by
  obtain ⟨T, hT_sub, _, hxT⟩ :=
    (isCompact_occupancyPolytope M).exists_finset_subset_extremePoints_mem_convexHull
    (convex_occupancyPolytope M) hx
  obtain ⟨w, hw_nn, hw_sum, hcm⟩ :=
    Finset.mem_convexHull.mp hxT; exact ⟨T, w, hT_sub, hw_nn, hw_sum, hcm⟩

/-- Linearity reduction on `x`: bounding `saddleObj M α · y` on all extreme points bounds it on
the entire `occupancyPolytope M`. -/
theorem saddleObj_le_of_forall_extremePoints (M : FiniteAdmMDP S A) (α y z₁ : ℝ)
    (hv : ∀ v ∈ (occupancyPolytope M).extremePoints ℝ, saddleObj M α v y ≤ z₁)
    {x : S × A → ℝ} (hx : x ∈ occupancyPolytope M) : saddleObj M α x y ≤ z₁ := by
  have hconv : Convex ℝ {u : S × A → ℝ | saddleObj M α u y ≤ z₁} := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, saddleObj_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hu₁ hu₂ ⊢
    have hsplit : ∑ p ∈ M.admPairs, (a * u₁ p + b * u₂ p) *
        (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0) =
        a * ∑ p ∈ M.admPairs, u₁ p * (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0) +
        b * ∑ p ∈ M.admPairs, u₂ p * (y + (1 - α)⁻¹ * max (M.r p.1 p.2 - y) 0) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hsplit]; nlinarith [show a * z₁ + b * z₁ = z₁ by linear_combination z₁ * hab]
  rw [← occupancyPolytope_eq_convexHull_extremePoints M] at hx
  exact convexHull_min (fun v hv' ↦ hv v hv') hconv hx

/-- Upper bound on the number of extreme points of `occupancyPolytope M` by the number of
stationary deterministic policies `∏ i : S, (M.adm i).card`. -/
theorem card_extremePoints_occupancyPolytope_le [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) :
    Nat.card ((occupancyPolytope M).extremePoints ℝ) ≤ ∏ i : S, (M.adm i).card := by
  have _ : Finite (DeterministicPolicy M) := DeterministicPolicy.finite_deterministicPolicy M
  rw [extremePoints_occupancyPolytope_eq M hErg]
  let f : DeterministicPolicy M → S × A → ℝ := fun d ↦ stationaryOccup M hErg d.toStationary
  have hle : Nat.card (Set.range f) ≤ Nat.card (DeterministicPolicy M) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  have hdet : Nat.card (DeterministicPolicy M) = ∏ i : S, (M.adm i).card := by
    rw [Nat.card_congr (DeterministicPolicy.equivPiAdm M), Nat.card_eq_fintype_card,
      Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_coe (M.adm i)
  exact hle.trans_eq hdet

/-- Exact Denardo vertex count when every state has positive stationary probability under every
deterministic policy. -/
theorem card_extremePoints_occupancyPolytope_eq_of_pos [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (hpos : ∀ (d : DeterministicPolicy M) (i : S),
      0 < (hErg.isUnichain d.toStationary).stationary i) :
    Nat.card ((occupancyPolytope M).extremePoints ℝ) = ∏ i : S, (M.adm i).card := by
  classical
  have hinj : Function.Injective
      (fun d : DeterministicPolicy M ↦ stationaryOccup M hErg d.toStationary) := by
    intro d₁ d₂ h; ext i; have hpt := congr_fun h (i, d₁.act i)
    simp only [stationaryOccup_apply, DeterministicPolicy.toStationary_act, ↓reduceIte,
      mul_one] at hpt
    by_contra hne; rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hne, mul_zero] at hpt
    linarith [hpos d₁ i]
  rw [extremePoints_occupancyPolytope_eq M hErg, Nat.card_range_of_injective hinj,
    Nat.card_congr (DeterministicPolicy.equivPiAdm M), Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_coe (M.adm i)

/-- Transient-state witness: a 2-state ergodic MDP where transient state `0` has `2` actions and
absorbing state `1` has `1` action, so `occupancyPolytope M` has `1` extreme point while
`∏ i, (M.adm i).card = 2`. -/
theorem exists_ergodicMDP_card_extremePoints_lt_prod :
    ∃ M : FiniteAdmMDP (Fin 2) Bool, IsErgodicMDP M ∧
      Nat.card ((occupancyPolytope M).extremePoints ℝ) = 1 ∧
      (∏ i : Fin 2, (M.adm i).card) = 2 ∧
      Nat.card ((occupancyPolytope M).extremePoints ℝ) < ∏ i : Fin 2, (M.adm i).card := by
  let M : FiniteAdmMDP (Fin 2) Bool :=
    { adm := fun i ↦ if i = 0 then {false, true} else {false}
      adm_nonempty := fun i ↦ by fin_cases i <;> simp
      P := fun i _ j ↦ Matrix.absorbentUnichainFinTwo i j
      P_nonneg := fun i _ _ j ↦ Matrix.isStochasticMatrix_absorbentUnichainFinTwo.nonneg i j
      P_sum_eq_one := fun i _ _ ↦ Matrix.isStochasticMatrix_absorbentUnichainFinTwo.row_sum i
      r := fun _ _ ↦ 0 }
  have hd_mat (d : StationaryPolicy M) : d.transitionMatrix = Matrix.absorbentUnichainFinTwo := by
    ext i j; simp only [StationaryPolicy.transitionMatrix_def, mdpPolicyTransitionMatrix_apply,
      StationaryPolicy.toMatrix_apply, M]; rw [← Finset.mul_sum, d.sum_univ_eq_one i, mul_one]
  have hpow1 (k : ℕ) : (Matrix.absorbentUnichainFinTwo ^ k) 1 1 = 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, ih]; simp
  have hErg : IsErgodicMDP M := by
    rw [isErgodicMDP_def]; intro d; rw [hd_mat d]
    refine ⟨Matrix.isUnichain_absorbentUnichainFinTwo, fun hU x hx ↦ ?_⟩
    have hC : hU.uniqueClosedClass = ({1} : Set (Fin 2)) :=
      Matrix.uniqueClosedClass_absorbentUnichainFinTwo
    rw [hC, Set.mem_singleton_iff] at hx; subst hx
    exact ⟨0, fun k _ ↦ by rw [hpow1 k]; exact zero_lt_one⟩
  let v₀ : Fin 2 × Bool → ℝ := fun p ↦ if p = (1, false) then 1 else 0
  have hocc_eq (d : DeterministicPolicy M) : stationaryOccup M hErg d.toStationary = v₀ := by
    have hstat : (hErg.isUnichain d.toStationary).stationary =
        fun j : Fin 2 ↦ if j = 1 then 1 else 0 := by
      symm; refine (hErg.isUnichain d.toStationary).eq_stationary
        (isProbDist_iff.mpr ⟨fun j ↦ by fin_cases j <;> norm_num, by norm_num [Fin.sum_univ_two]⟩)
        (by rw [hd_mat d.toStationary]; ext j; fin_cases j <;>
          norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    have hd1 : d.act 1 = false := by simpa [M] using d.mem_adm 1
    ext ⟨i, a⟩; rw [stationaryOccup_apply, hstat, DeterministicPolicy.toStationary_act]
    fin_cases i <;> fin_cases a <;> simp [v₀, hd1]
  have hext_sing : (occupancyPolytope M).extremePoints ℝ = {v₀} := by
    rw [extremePoints_occupancyPolytope_eq M hErg]
    ext v; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨d, hd⟩ ↦ hd ▸ hocc_eq d, fun hv ↦ ⟨defaultDeterministicPolicy M, hv ▸ hocc_eq _⟩⟩
  have hprod : (∏ i : Fin 2, (M.adm i).card) = 2 := by rw [Fin.prod_univ_two]; norm_num [M]
  have hcard : Nat.card ((occupancyPolytope M).extremePoints ℝ) = 1 := by
    rw [hext_sing, Nat.card_eq_fintype_card, Fintype.card_unique]
  exact ⟨M, hErg, hcard, hprod, by omega⟩

/-! ### Part 2: Primal and Dual Mathematical Programs -/

/-- Primal infinite-constraint mathematical program. -/
def IsPrimalMPFeasible [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) : Prop :=
  y ∈ M.rewardInterval ∧ ∀ x ∈ occupancyPolytope M, saddleObj M α x y ≤ z₁
lemma isPrimalMPFeasible_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) : IsPrimalMPFeasible M α =
    fun y z₁ ↦ y ∈ M.rewardInterval ∧ ∀ x ∈ occupancyPolytope M, saddleObj M α x y ≤ z₁ := by rfl
@[simp, grind =] lemma isPrimalMPFeasible_iff [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) :
    IsPrimalMPFeasible M α y z₁ ↔
      y ∈ M.rewardInterval ∧ ∀ x ∈ occupancyPolytope M, saddleObj M α x y ≤ z₁ := by rfl

/-- Optimality for the primal mathematical program. -/
def IsPrimalMPOptimal [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) : Prop :=
  IsPrimalMPFeasible M α y z₁ ∧ ∀ y' z₁', IsPrimalMPFeasible M α y' z₁' → z₁ ≤ z₁'
lemma isPrimalMPOptimal_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) : IsPrimalMPOptimal M α =
    fun y z₁ ↦ IsPrimalMPFeasible M α y z₁ ∧
      ∀ y' z₁', IsPrimalMPFeasible M α y' z₁' → z₁ ≤ z₁' := by rfl
@[simp, grind =] lemma isPrimalMPOptimal_iff [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) :
    IsPrimalMPOptimal M α y z₁ ↔
      IsPrimalMPFeasible M α y z₁ ∧ ∀ y' z₁', IsPrimalMPFeasible M α y' z₁' → z₁ ≤ z₁' := by rfl

/-- Dual infinite-constraint mathematical program. -/
def IsDualMPFeasible [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  x ∈ occupancyPolytope M ∧ ∀ y ∈ M.rewardInterval, z₂ ≤ saddleObj M α x y
lemma isDualMPFeasible_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) : IsDualMPFeasible M α =
    fun x z₂ ↦ x ∈ occupancyPolytope M ∧ ∀ y ∈ M.rewardInterval, z₂ ≤ saddleObj M α x y := by rfl
@[simp, grind =] lemma isDualMPFeasible_iff [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsDualMPFeasible M α x z₂ ↔
      x ∈ occupancyPolytope M ∧ ∀ y ∈ M.rewardInterval, z₂ ≤ saddleObj M α x y := by rfl

/-- Optimality for the dual mathematical program. -/
def IsDualMPOptimal [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  IsDualMPFeasible M α x z₂ ∧ ∀ x' z₂', IsDualMPFeasible M α x' z₂' → z₂' ≤ z₂
lemma isDualMPOptimal_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) : IsDualMPOptimal M α =
    fun x z₂ ↦ IsDualMPFeasible M α x z₂ ∧
      ∀ x' z₂', IsDualMPFeasible M α x' z₂' → z₂' ≤ z₂ := by rfl
@[simp, grind =] lemma isDualMPOptimal_iff [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsDualMPOptimal M α x z₂ ↔
      IsDualMPFeasible M α x z₂ ∧ ∀ x' z₂', IsDualMPFeasible M α x' z₂' → z₂' ≤ z₂ := by rfl

/-! ### Part 3: Reduced LPs, MILP, and Linearized LPs -/

/-- Dual finite-breakpoint program. -/
def IsDualLPFeasible (M : FiniteAdmMDP S A) (α : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, z₂ ≤ saddleObj M α x (M.r p₀.1 p₀.2)
lemma isDualLPFeasible_def (M : FiniteAdmMDP S A) (α : ℝ) : IsDualLPFeasible M α = fun x z₂ ↦
    x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, z₂ ≤ saddleObj M α x (M.r p₀.1 p₀.2) := by rfl
@[simp, grind =] lemma isDualLPFeasible_iff (M : FiniteAdmMDP S A) (α : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsDualLPFeasible M α x z₂ ↔
      x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, z₂ ≤ saddleObj M α x (M.r p₀.1 p₀.2) := by rfl

/-- Optimality for the dual finite-breakpoint program. -/
def IsDualLPOptimal (M : FiniteAdmMDP S A) (α : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  IsDualLPFeasible M α x z₂ ∧ ∀ x' z₂', IsDualLPFeasible M α x' z₂' → z₂' ≤ z₂
lemma isDualLPOptimal_def (M : FiniteAdmMDP S A) (α : ℝ) : IsDualLPOptimal M α = fun x z₂ ↦
    IsDualLPFeasible M α x z₂ ∧ ∀ x' z₂', IsDualLPFeasible M α x' z₂' → z₂' ≤ z₂ := by rfl
@[simp, grind =] lemma isDualLPOptimal_iff (M : FiniteAdmMDP S A) (α : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsDualLPOptimal M α x z₂ ↔
      IsDualLPFeasible M α x z₂ ∧ ∀ x' z₂', IsDualLPFeasible M α x' z₂' → z₂' ≤ z₂ := by rfl

/-- Primal finite-vertex reduced program. -/
def IsPrimalLPFeasible [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) : Prop :=
  y ∈ M.rewardInterval ∧ ∀ v ∈ (occupancyPolytope M).extremePoints ℝ, saddleObj M α v y ≤ z₁
lemma isPrimalLPFeasible_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) :
    IsPrimalLPFeasible M α = fun y z₁ ↦ y ∈ M.rewardInterval ∧
      ∀ v ∈ (occupancyPolytope M).extremePoints ℝ, saddleObj M α v y ≤ z₁ := by rfl
@[simp, grind =] lemma isPrimalLPFeasible_iff [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) :
    IsPrimalLPFeasible M α y z₁ ↔ y ∈ M.rewardInterval ∧
      ∀ v ∈ (occupancyPolytope M).extremePoints ℝ, saddleObj M α v y ≤ z₁ := by rfl

/-- Optimality for the primal finite-vertex reduced program. -/
def IsPrimalLPOptimal [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) : Prop :=
  IsPrimalLPFeasible M α y z₁ ∧ ∀ y' z₁', IsPrimalLPFeasible M α y' z₁' → z₁ ≤ z₁'
lemma isPrimalLPOptimal_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) : IsPrimalLPOptimal M α =
    fun y z₁ ↦ IsPrimalLPFeasible M α y z₁ ∧
      ∀ y' z₁', IsPrimalLPFeasible M α y' z₁' → z₁ ≤ z₁' := by rfl
@[simp, grind =] lemma isPrimalLPOptimal_iff [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) :
    IsPrimalLPOptimal M α y z₁ ↔
      IsPrimalLPFeasible M α y z₁ ∧ ∀ y' z₁', IsPrimalLPFeasible M α y' z₁' → z₁ ≤ z₁' := by rfl

/-- Big-M mixed-integer linear program reformulation. -/
def IsPrimalMILPFeasible [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ)
    (w b : S × A → ℝ) : Prop :=
  y ∈ M.rewardInterval ∧ (∀ p ∈ M.admPairs, b p = 0 ∨ b p = 1) ∧
    (∀ p ∈ M.admPairs, 0 ≤ w p) ∧ (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧
    (∀ p ∈ M.admPairs, w p ≤ M.r p.1 p.2 - y + (1 - b p) * (M.maxReward - M.minReward)) ∧
    (∀ p ∈ M.admPairs, w p ≤ b p * (M.maxReward - M.minReward)) ∧
    (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
      ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p) ≤ z₁)
lemma isPrimalMILPFeasible_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) :
    IsPrimalMILPFeasible M α = fun y z₁ w b ↦
      y ∈ M.rewardInterval ∧ (∀ p ∈ M.admPairs, b p = 0 ∨ b p = 1) ∧
      (∀ p ∈ M.admPairs, 0 ≤ w p) ∧ (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧
      (∀ p ∈ M.admPairs, w p ≤ M.r p.1 p.2 - y + (1 - b p) * (M.maxReward - M.minReward)) ∧
      (∀ p ∈ M.admPairs, w p ≤ b p * (M.maxReward - M.minReward)) ∧
      (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
        ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p) ≤ z₁) := by rfl
@[simp, grind =] lemma isPrimalMILPFeasible_iff [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ)
    (w b : S × A → ℝ) : IsPrimalMILPFeasible M α y z₁ w b ↔
      y ∈ M.rewardInterval ∧ (∀ p ∈ M.admPairs, b p = 0 ∨ b p = 1) ∧
      (∀ p ∈ M.admPairs, 0 ≤ w p) ∧ (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧
      (∀ p ∈ M.admPairs, w p ≤ M.r p.1 p.2 - y + (1 - b p) * (M.maxReward - M.minReward)) ∧
      (∀ p ∈ M.admPairs, w p ≤ b p * (M.maxReward - M.minReward)) ∧
      (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
        ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p) ≤ z₁) := by rfl

/-- Optimality for the mixed-integer linear program reformulation. -/
def IsPrimalMILPOptimal [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) (w b : S × A → ℝ) : Prop :=
  IsPrimalMILPFeasible M α y z₁ w b ∧
    ∀ y' z₁' w' b', IsPrimalMILPFeasible M α y' z₁' w' b' → z₁ ≤ z₁'
lemma isPrimalMILPOptimal_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) :
    IsPrimalMILPOptimal M α = fun y z₁ w b ↦ IsPrimalMILPFeasible M α y z₁ w b ∧
      ∀ y' z₁' w' b', IsPrimalMILPFeasible M α y' z₁' w' b' → z₁ ≤ z₁' := by rfl
@[simp, grind =] lemma isPrimalMILPOptimal_iff_def [Nonempty S] (M : FiniteAdmMDP S A)
    (α y z₁ : ℝ) (w b : S × A → ℝ) : IsPrimalMILPOptimal M α y z₁ w b ↔
      IsPrimalMILPFeasible M α y z₁ w b ∧
        ∀ y' z₁' w' b', IsPrimalMILPFeasible M α y' z₁' w' b' → z₁ ≤ z₁' := by rfl

/-- Primal linearized program without binary variables. -/
def IsPrimalLP1Feasible [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) (w : S × A → ℝ) : Prop :=
  y ∈ M.rewardInterval ∧ (∀ p ∈ M.admPairs, 0 ≤ w p) ∧
    (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧
    (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
      ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p) ≤ z₁)
lemma isPrimalLP1Feasible_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) :
    IsPrimalLP1Feasible M α = fun y z₁ w ↦ y ∈ M.rewardInterval ∧
      (∀ p ∈ M.admPairs, 0 ≤ w p) ∧ (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧
      (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
        ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p) ≤ z₁) := by rfl
@[simp, grind =] lemma isPrimalLP1Feasible_iff [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ)
    (w : S × A → ℝ) : IsPrimalLP1Feasible M α y z₁ w ↔ y ∈ M.rewardInterval ∧
      (∀ p ∈ M.admPairs, 0 ≤ w p) ∧ (∀ p ∈ M.admPairs, M.r p.1 p.2 - y ≤ w p) ∧
      (∀ v ∈ (occupancyPolytope M).extremePoints ℝ,
        ∑ p ∈ M.admPairs, v p * (y + (1 - α)⁻¹ * w p) ≤ z₁) := by rfl

/-- Optimality for the primal linear program. -/
def IsPrimalLP1Optimal [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ) (w : S × A → ℝ) : Prop :=
  IsPrimalLP1Feasible M α y z₁ w ∧ ∀ y' z₁' w', IsPrimalLP1Feasible M α y' z₁' w' → z₁ ≤ z₁'
lemma isPrimalLP1Optimal_def [Nonempty S] (M : FiniteAdmMDP S A) (α : ℝ) :
    IsPrimalLP1Optimal M α = fun y z₁ w ↦ IsPrimalLP1Feasible M α y z₁ w ∧
      ∀ y' z₁' w', IsPrimalLP1Feasible M α y' z₁' w' → z₁ ≤ z₁' := by rfl
@[simp, grind =] lemma isPrimalLP1Optimal_iff [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ)
    (w : S × A → ℝ) : IsPrimalLP1Optimal M α y z₁ w ↔ IsPrimalLP1Feasible M α y z₁ w ∧
      ∀ y' z₁' w', IsPrimalLP1Feasible M α y' z₁' w' → z₁ ≤ z₁' := by rfl

/-- Dual explicit linear program. -/
def IsDualLP1Feasible (M : FiniteAdmMDP S A) (α : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, z₂ ≤ ∑ p ∈ M.admPairs,
    x p * (M.r p₀.1 p₀.2 + (1 - α)⁻¹ * max (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0)
lemma isDualLP1Feasible_def (M : FiniteAdmMDP S A) (α : ℝ) : IsDualLP1Feasible M α = fun x z₂ ↦
    x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, z₂ ≤ ∑ p ∈ M.admPairs,
      x p * (M.r p₀.1 p₀.2 + (1 - α)⁻¹ * max (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0) := by rfl
@[simp, grind =] lemma isDualLP1Feasible_iff (M : FiniteAdmMDP S A) (α : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsDualLP1Feasible M α x z₂ ↔
      x ∈ occupancyPolytope M ∧ ∀ p₀ ∈ M.admPairs, z₂ ≤ ∑ p ∈ M.admPairs,
        x p * (M.r p₀.1 p₀.2 + (1 - α)⁻¹ * max (M.r p.1 p.2 - M.r p₀.1 p₀.2) 0) := by rfl

/-- Optimality for the dual explicit linear program. -/
def IsDualLP1Optimal (M : FiniteAdmMDP S A) (α : ℝ) (x : S × A → ℝ) (z₂ : ℝ) : Prop :=
  IsDualLP1Feasible M α x z₂ ∧ ∀ x' z₂', IsDualLP1Feasible M α x' z₂' → z₂' ≤ z₂
lemma isDualLP1Optimal_def (M : FiniteAdmMDP S A) (α : ℝ) : IsDualLP1Optimal M α = fun x z₂ ↦
    IsDualLP1Feasible M α x z₂ ∧ ∀ x' z₂', IsDualLP1Feasible M α x' z₂' → z₂' ≤ z₂ := by rfl
@[simp, grind =] lemma isDualLP1Optimal_iff (M : FiniteAdmMDP S A) (α : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsDualLP1Optimal M α x z₂ ↔
      IsDualLP1Feasible M α x z₂ ∧ ∀ x' z₂', IsDualLP1Feasible M α x' z₂' → z₂' ≤ z₂ := by rfl

/-- Syntactic equivalence between `IsDualLP1Feasible` and `IsDualLPFeasible`. -/
theorem isDualLP1Feasible_iff_isDualLPFeasible (M : FiniteAdmMDP S A) (α : ℝ)
    (x : S × A → ℝ) (z₂ : ℝ) : IsDualLP1Feasible M α x z₂ ↔ IsDualLPFeasible M α x z₂ := by
  simp [IsDualLP1Feasible, IsDualLPFeasible, saddleObj_apply]

/-- Equivalence between `IsDualLP1Feasible` and `IsDualMPFeasible` for `α ∈ [0, 1)`. -/
theorem isDualLP1Feasible_iff_isDualMPFeasible [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (x : S × A → ℝ) (z₂ : ℝ) :
    IsDualLP1Feasible M α x z₂ ↔ IsDualMPFeasible M α x z₂ := by
  rw [isDualLP1Feasible_iff_isDualLPFeasible, isDualLPFeasible_iff, isDualMPFeasible_iff]
  refine and_congr_right fun hx ↦ ⟨fun h y hy ↦ ?_, fun h p₀ hp₀ ↦
    h (M.r p₀.1 p₀.2) (M.r_mem_rewardInterval ((M.mem_admPairs p₀).mp hp₀))⟩
  obtain ⟨p₀, hp₀, hmin, _⟩ := exists_mem_admPairs_isMinOn_saddleObj M hα hx
  exact (h p₀ hp₀).trans (hmin hy)
/-- Equivalence between `IsDualLP1Optimal` and `IsDualMPOptimal` for `α ∈ [0, 1)`. -/
theorem isDualLP1Optimal_iff_isDualMPOptimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) (x : S × A → ℝ) (z₂ : ℝ) :
    IsDualLP1Optimal M α x z₂ ↔ IsDualMPOptimal M α x z₂ := by
  rw [isDualLP1Optimal_iff, isDualMPOptimal_iff, isDualLP1Feasible_iff_isDualMPFeasible M hα]
  exact and_congr_right fun _ ↦ forall₂_congr fun x' z₂' ↦
    imp_congr_left (isDualLP1Feasible_iff_isDualMPFeasible M hα x' z₂')
/-- Equivalence between `IsPrimalMPFeasible` and `IsPrimalLPFeasible`. -/
theorem isPrimalMPFeasible_iff_isPrimalLPFeasible [Nonempty S] (M : FiniteAdmMDP S A)
    (α y z₁ : ℝ) : IsPrimalMPFeasible M α y z₁ ↔ IsPrimalLPFeasible M α y z₁ := by
  rw [isPrimalMPFeasible_iff, isPrimalLPFeasible_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h v hv ↦ h v hv.1, fun hv x hx ↦ saddleObj_le_of_forall_extremePoints M α y z₁ hv hx⟩
/-- Equivalence between `IsPrimalMPOptimal` and `IsPrimalLPOptimal`. -/
theorem isPrimalMPOptimal_iff_isPrimalLPOptimal [Nonempty S] (M : FiniteAdmMDP S A)
    (α y z₁ : ℝ) : IsPrimalMPOptimal M α y z₁ ↔ IsPrimalLPOptimal M α y z₁ := by
  rw [isPrimalMPOptimal_iff, isPrimalLPOptimal_iff, isPrimalMPFeasible_iff_isPrimalLPFeasible]
  exact and_congr_right fun _ ↦ forall₂_congr fun y' z₁' ↦
    imp_congr_left (isPrimalMPFeasible_iff_isPrimalLPFeasible M α y' z₁')
/-- Every feasible MILP tuple enforces `w p = max (M.r p.1 p.2 - y) 0` on `M.admPairs`. -/
theorem eq_max_of_isPrimalMILPFeasible [Nonempty S] (M : FiniteAdmMDP S A)
    {α y z₁ : ℝ} {w b : S × A → ℝ} (h : IsPrimalMILPFeasible M α y z₁ w b)
    {p : S × A} (hp : p ∈ M.admPairs) : w p = max (M.r p.1 p.2 - y) 0 := by
  rcases h with ⟨_, hb01, hw0, hwr, hwu1, hwu0, _⟩
  rcases hb01 p hp with hb | hb
  · have h0 : w p = 0 := le_antisymm (by simpa [hb] using hwu0 p hp) (hw0 p hp)
    rw [h0, max_eq_right (h0 ▸ hwr p hp)]
  · have heq : w p = M.r p.1 p.2 - y := le_antisymm (by simpa [hb] using hwu1 p hp) (hwr p hp)
    rw [heq, max_eq_left (heq ▸ hw0 p hp)]
/-- Lifting any `IsPrimalLPFeasible M α y z₁` point to `IsPrimalMILPFeasible` using
`w p = max (M.r p.1 p.2 - y) 0` and `b p = if y ≤ M.r p.1 p.2 then 1 else 0`. -/
theorem isPrimalMILPFeasible_of_isPrimalLPFeasible [Nonempty S] (M : FiniteAdmMDP S A)
    {α y z₁ : ℝ} (h : IsPrimalLPFeasible M α y z₁) :
    IsPrimalMILPFeasible M α y z₁ (fun p ↦ max (M.r p.1 p.2 - y) 0)
      (fun p ↦ if y ≤ M.r p.1 p.2 then 1 else 0) := by
  rcases h with ⟨hy, hv⟩
  have hy_icc : y ∈ Set.Icc M.minReward M.maxReward := M.rewardInterval_def ▸ hy
  refine ⟨hy, fun p _ ↦ by dsimp only; split_ifs <;> simp, fun _ _ ↦ le_max_right _ _,
    fun _ _ ↦ le_max_left _ _, fun p hp ↦ ?_, fun p hp ↦ ?_,
    fun v hv_ext ↦ by simpa [saddleObj_apply] using hv v hv_ext⟩
  · have hr : M.r p.1 p.2 ∈ Set.Icc M.minReward M.maxReward :=
      M.rewardInterval_def ▸ M.r_mem_rewardInterval ((M.mem_admPairs p).mp hp)
    dsimp only; by_cases hle : y ≤ M.r p.1 p.2
    · simp [hle]
    · simp only [hle, ↓reduceIte, sub_zero, one_mul,
        max_eq_right (sub_nonpos.mpr (not_le.mp hle).le)]; linarith [hr.1, hy_icc.2]
  · have hr : M.r p.1 p.2 ∈ Set.Icc M.minReward M.maxReward :=
      M.rewardInterval_def ▸ M.r_mem_rewardInterval ((M.mem_admPairs p).mp hp)
    dsimp only; by_cases hle : y ≤ M.r p.1 p.2
    · simp only [hle, ↓reduceIte, one_mul, max_le_iff, sub_le_sub_iff]
      exact ⟨by linarith [hr.2, hy_icc.1], sub_nonneg.mpr (hy_icc.1.trans hy_icc.2)⟩
    · simp [hle, max_eq_right (sub_nonpos.mpr (not_le.mp hle).le)]
/-- Equivalence between MILP optimality and `IsPrimalMPOptimal`. -/
theorem isPrimalMILPOptimal_iff [Nonempty S] (M : FiniteAdmMDP S A) (α y z₁ : ℝ)
    (w b : S × A → ℝ) : IsPrimalMILPOptimal M α y z₁ w b ↔
      IsPrimalMILPFeasible M α y z₁ w b ∧ IsPrimalMPOptimal M α y z₁ := by
  have hfeas_imp {y' z₁' : ℝ} {w' b' : S × A → ℝ} (hf : IsPrimalMILPFeasible M α y' z₁' w' b') :
      IsPrimalMPFeasible M α y' z₁' := by
    rw [isPrimalMPFeasible_iff_isPrimalLPFeasible]; refine ⟨hf.1, fun v hv ↦ ?_⟩
    rw [saddleObj_apply, show (∑ p ∈ M.admPairs, v p * (y' + (1 - α)⁻¹ * max (M.r p.1 p.2 - y') 0))
      = ∑ p ∈ M.admPairs, v p * (y' + (1 - α)⁻¹ * w' p) from
        Finset.sum_congr rfl fun p hp ↦ by rw [eq_max_of_isPrimalMILPFeasible M hf hp]]
    exact hf.2.2.2.2.2.2 v hv
  refine ⟨fun ⟨hf, hmin⟩ ↦ ⟨hf, hfeas_imp hf, fun y' z₁' hf' ↦ ?_⟩,
    fun ⟨hf, hmp⟩ ↦ ⟨hf, fun y' z₁' w' b' hf' ↦ hmp.2 y' z₁' (hfeas_imp hf')⟩⟩
  exact hmin y' z₁' _ _ (isPrimalMILPFeasible_of_isPrimalLPFeasible M
    ((isPrimalMPFeasible_iff_isPrimalLPFeasible M α y' z₁').mp hf'))
/-- Canonical lifting from `IsPrimalMPOptimal` to `IsPrimalMILPOptimal`. -/
theorem isPrimalMILPOptimal_of_isPrimalMPOptimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α y z₁ : ℝ} (h : IsPrimalMPOptimal M α y z₁) :
    IsPrimalMILPOptimal M α y z₁ (fun p ↦ max (M.r p.1 p.2 - y) 0)
      (fun p ↦ if y ≤ M.r p.1 p.2 then 1 else 0) :=
  (isPrimalMILPOptimal_iff M α y z₁ _ _).mpr ⟨isPrimalMILPFeasible_of_isPrimalLPFeasible M
    ((isPrimalMPFeasible_iff_isPrimalLPFeasible M α y z₁).mp h.1), h⟩

private lemma isPrimalLP1Feasible_of_isPrimalLPFeasible [Nonempty S] (M : FiniteAdmMDP S A)
    {α y z₁ : ℝ} (h : IsPrimalLPFeasible M α y z₁) :
    IsPrimalLP1Feasible M α y z₁ (fun p ↦ max (M.r p.1 p.2 - y) 0) :=
  ⟨h.1, fun _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_left _ _,
    fun v hv ↦ by simpa [saddleObj_apply] using h.2 v hv⟩
private lemma isPrimalLPFeasible_of_isPrimalLP1Feasible [Nonempty S] (M : FiniteAdmMDP S A)
    {α y z₁ : ℝ} (hα : α ≤ 1) {w : S × A → ℝ} (h : IsPrimalLP1Feasible M α y z₁ w) :
    IsPrimalLPFeasible M α y z₁ := by
  rcases h with ⟨hy, hw0, hwr, hv⟩
  refine ⟨hy, fun v hv_ext ↦ (?_ : saddleObj M α v y ≤ _).trans (hv v hv_ext)⟩
  rw [saddleObj_apply]
  refine Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le (hwr p hp) (hw0 p hp))
      (inv_nonneg.mpr (sub_nonneg.mpr hα)))) (((mem_occupancyPolytope_iff M).mp hv_ext.1).2.1 p)
/-- Equivalence between `IsPrimalLP1Optimal` and `IsPrimalMPOptimal` for `α ≤ 1`. -/
theorem isPrimalLP1Optimal_iff_isPrimalMPOptimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ≤ 1) (y z₁ : ℝ) (w : S × A → ℝ) :
    IsPrimalLP1Optimal M α y z₁ w ↔
      IsPrimalLP1Feasible M α y z₁ w ∧ IsPrimalMPOptimal M α y z₁ := by
  refine ⟨fun ⟨hf, hmin⟩ ↦ ⟨hf, (isPrimalMPFeasible_iff_isPrimalLPFeasible M α y z₁).mpr
      (isPrimalLPFeasible_of_isPrimalLP1Feasible M hα hf), fun y' z₁' hf' ↦ ?_⟩,
    fun ⟨hf, hmp⟩ ↦ ⟨hf, fun y' z₁' w' hf' ↦ hmp.2 y' z₁'
      ((isPrimalMPFeasible_iff_isPrimalLPFeasible M α y' z₁').mpr
        (isPrimalLPFeasible_of_isPrimalLP1Feasible M hα hf'))⟩⟩
  exact hmin y' z₁' _ (isPrimalLP1Feasible_of_isPrimalLPFeasible M
    ((isPrimalMPFeasible_iff_isPrimalLPFeasible M α y' z₁').mp hf'))
/-- Canonical lifting from `IsPrimalMPOptimal` to `IsPrimalLP1Optimal` for `α ≤ 1`. -/
theorem isPrimalLP1Optimal_of_isPrimalMPOptimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ≤ 1) {y z₁ : ℝ} (h : IsPrimalMPOptimal M α y z₁) :
    IsPrimalLP1Optimal M α y z₁ (fun p ↦ max (M.r p.1 p.2 - y) 0) :=
  (isPrimalLP1Optimal_iff_isPrimalMPOptimal M hα y z₁ _).mpr
    ⟨isPrimalLP1Feasible_of_isPrimalLPFeasible M
      ((isPrimalMPFeasible_iff_isPrimalLPFeasible M α y z₁).mp h.1), h⟩

private lemma isPrimalMPOptimal_of_saddle [Nonempty S] (M : FiniteAdmMDP S A) {α : ℝ}
    {x₀ : S × A → ℝ} {y₀ : ℝ} (hs : IsCVaRSaddlePoint M α x₀ y₀)
    (hval : saddleObj M α x₀ y₀ = saddleValue M α) :
    IsPrimalMPOptimal M α y₀ (saddleValue M α) := by
  rcases (isCVaRSaddlePoint_iff M α x₀ y₀).mp hs with ⟨hx₀, hy₀, hmax, hmin⟩
  exact ⟨⟨hy₀, fun x hx ↦ (hmax x hx).trans_eq hval⟩,
    fun y' _ ⟨hy', h'⟩ ↦ (hval.symm.trans_le (hmin y' hy')).trans (h' x₀ hx₀)⟩
private lemma isDualMPOptimal_of_saddle [Nonempty S] (M : FiniteAdmMDP S A) {α : ℝ}
    {x₀ : S × A → ℝ} {y₀ : ℝ} (hs : IsCVaRSaddlePoint M α x₀ y₀)
    (hval : saddleObj M α x₀ y₀ = saddleValue M α) :
    IsDualMPOptimal M α x₀ (saddleValue M α) := by
  rcases (isCVaRSaddlePoint_iff M α x₀ y₀).mp hs with ⟨hx₀, hy₀, hmax, hmin⟩
  exact ⟨⟨hx₀, fun y hy ↦ hval.symm.trans_le (hmin y hy)⟩,
    fun x' _ ⟨hx', h'⟩ ↦ (h' y₀ hy₀).trans ((hmax x' hx').trans_eq hval)⟩
/-- Existence of an optimal solution to the primal linear program. -/
theorem exists_isPrimalLP1Optimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (ystar z₁ : ℝ) (wstar : S × A → ℝ), IsPrimalLP1Optimal M α ystar z₁ wstar := by
  obtain ⟨x₀, y₀, hs, hval⟩ := exists_isCVaRSaddlePoint M hα
  exact ⟨y₀, saddleValue M α, fun p ↦ max (M.r p.1 p.2 - y₀) 0,
    isPrimalLP1Optimal_of_isPrimalMPOptimal M hα.2.le (isPrimalMPOptimal_of_saddle M hs hval)⟩
/-- Existence of an optimal solution to the dual linear program. -/
theorem exists_isDualLP1Optimal [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∃ (xstar : S × A → ℝ) (z₂ : ℝ), IsDualLP1Optimal M α xstar z₂ := by
  obtain ⟨x₀, y₀, hs, hval⟩ := exists_isCVaRSaddlePoint M hα
  exact ⟨x₀, saddleValue M α, (isDualLP1Optimal_iff_isDualMPOptimal M hα x₀ _).mpr
    (isDualMPOptimal_of_saddle M hs hval)⟩

/-! ### Part 4: Saddle-Point Recovery, Dual-Only Policy Recovery, and Constraint Counts -/

private lemma isPrimalMPOptimal_val_eq [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {ystar z₁ : ℝ}
    (hP : IsPrimalMPOptimal M α ystar z₁) : z₁ = saddleValue M α := by
  obtain ⟨x₀, y₀, hs, hval⟩ := exists_isCVaRSaddlePoint M hα
  exact le_antisymm (hP.2 y₀ (saddleValue M α) (isPrimalMPOptimal_of_saddle M hs hval).1)
    ((isPrimalMPOptimal_of_saddle M hs hval).2 ystar z₁ hP.1)
private lemma isDualMPOptimal_val_eq [Nonempty S] (M : FiniteAdmMDP S A)
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {xstar : S × A → ℝ} {z₂ : ℝ}
    (hD : IsDualMPOptimal M α xstar z₂) : z₂ = saddleValue M α := by
  obtain ⟨x₀, y₀, hs, hval⟩ := exists_isCVaRSaddlePoint M hα
  exact le_antisymm ((isDualMPOptimal_of_saddle M hs hval).2 xstar z₂ hD.1)
    (hD.2 x₀ (saddleValue M α) (isDualMPOptimal_of_saddle M hs hval).1)

/-- **Saddle-point recovery from primal and dual LP solutions**: combining optimal solutions
`(ystar, z₁, wstar)` of the primal LP and `(xstar, z₂)` of the dual LP yields a saddle point
`(xstar, ystar)` with common optimal value `z₁ = z₂ = saddleValue M α`. -/
theorem isCVaRSaddlePoint_of_isPrimalLP1Optimal_of_isDualLP1Optimal [Nonempty S]
    (M : FiniteAdmMDP S A) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {ystar z₁ : ℝ} {wstar xstar : S × A → ℝ} {z₂ : ℝ}
    (hP : IsPrimalLP1Optimal M α ystar z₁ wstar) (hD : IsDualLP1Optimal M α xstar z₂) :
    IsCVaRSaddlePoint M α xstar ystar ∧ saddleObj M α xstar ystar = saddleValue M α ∧
      z₁ = saddleValue M α ∧ z₂ = saddleValue M α := by
  have hPmp := ((isPrimalLP1Optimal_iff_isPrimalMPOptimal M hα.2.le ystar z₁ wstar).mp hP).2
  have hDmp := (isDualLP1Optimal_iff_isDualMPOptimal M hα xstar z₂).mp hD
  have hz₁ := isPrimalMPOptimal_val_eq M hα hPmp; have hz₂ := isDualMPOptimal_val_eq M hα hDmp
  have hsad : IsCVaRSaddlePoint M α xstar ystar ∧ saddleObj M α xstar ystar = saddleValue M α := by
    rw [isCVaRSaddlePoint_iff_eq_saddleValue M hDmp.1.1 hPmp.1.1]
    exact fun x hx y hy ↦ ⟨(hPmp.1.2 x hx).trans_eq hz₁, hz₂.symm.trans_le (hDmp.1.2 y hy)⟩
  exact ⟨hsad.1, hsad.2, hz₁, hz₂⟩

/-- Any stationary policy `d` agreeing with `xstar (i, a) / ∑ b ∈ M.adm i, xstar (i, b)` on
every state `i` with positive occupancy mass equals `policyOfOccupancy M d xstar`. -/
lemma eq_policyOfOccupancy_of_pos_eq (M : FiniteAdmMDP S A) (xstar : S × A → ℝ)
    (d : StationaryPolicy M)
    (hpos : ∀ i : S, 0 < ∑ b ∈ M.adm i, xstar (i, b) → ∀ a ∈ M.adm i,
      d.act i a = xstar (i, a) / ∑ b ∈ M.adm i, xstar (i, b)) :
    d = policyOfOccupancy M d xstar := by
  classical
  ext i a; rw [policyOfOccupancy_act]
  split_ifs with h ha
  · exact hpos i h.2 a ha
  · exact d.zero_of_notMem i a ha
  · rfl
/-- **Policy recovery & dual-only sufficiency**: solving the polynomial-size dual LP alone for
`(xstar, z₂)` suffices to recover an optimal stationary randomized policy
`dstar := policyOfOccupancy M d₀ xstar` for any fallback `d₀`, attaining `optCVaRUpper`,
`optCVaRLower`, `optCVaR`, and `z₂ = saddleValue M α`. -/
theorem policyOfOccupancy_optimal_of_isDualLP1Optimal [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {xstar : S × A → ℝ} {z₂ : ℝ} (hD : IsDualLP1Optimal M α xstar z₂)
    (d₀ : StationaryPolicy M) :
    let dstar := policyOfOccupancy M d₀ xstar
    IsMaxOn (stationaryCVaR M hErg α) Set.univ dstar ∧
      HasLongRunCVaR M α dstar.toHistoryPolicy ∧ z₂ = saddleValue M α ∧
      ∀ s : S, optCVaRUpper M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaRLower M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaR M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        longRunCVaR M α s dstar.toHistoryPolicy = stationaryCVaR M hErg α dstar := by
  dsimp only; set dstar := policyOfOccupancy M d₀ xstar
  have hDmp := (isDualLP1Optimal_iff_isDualMPOptimal M hα xstar z₂).mp hD
  have hz₂ := isDualMPOptimal_val_eq M hα hDmp
  have hocc := stationaryOccup_policyOfOccupancy M hErg d₀ hDmp.1.1
  have hdstar_ge : saddleValue M α ≤ stationaryCVaR M hErg α dstar := by
    rw [stationaryCVaR_eq_sInf_saddleObj M hErg hα dstar, hocc]
    refine le_csInf (M.rewardInterval_nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩; exact hz₂.symm.trans_le (hDmp.1.2 y hy)
  have hdstar_eq : stationaryCVaR M hErg α dstar = saddleValue M α :=
    le_antisymm ((isGreatest_stationaryCVaR_saddleValue M hErg hα).2
      ⟨dstar, Set.mem_univ dstar, rfl⟩) hdstar_ge
  rcases stationaryPolicy_optimal_of_eq_saddleValue M hErg hα hdstar_eq with ⟨hmax, hhas, hopt⟩
  exact ⟨hmax, hhas, hz₂, hopt⟩

/-- **Combined saddle-point and optimal policy recovery** from optimal primal and dual LP1
solutions. -/
theorem isCVaRSaddlePoint_and_policy_optimal_of_LP1Optimal [Nonempty S] [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1)
    {ystar z₁ : ℝ} {wstar xstar : S × A → ℝ} {z₂ : ℝ}
    (hP : IsPrimalLP1Optimal M α ystar z₁ wstar) (hD : IsDualLP1Optimal M α xstar z₂)
    (d₀ : StationaryPolicy M) :
    let dstar := policyOfOccupancy M d₀ xstar
    IsCVaRSaddlePoint M α xstar ystar ∧
      saddleObj M α xstar ystar = saddleValue M α ∧
      z₁ = saddleValue M α ∧ z₂ = saddleValue M α ∧
      IsMaxOn (stationaryCVaR M hErg α) Set.univ dstar ∧
      HasLongRunCVaR M α dstar.toHistoryPolicy ∧
      ∀ s : S,
        optCVaRUpper M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaRLower M α s = longRunCVaR M α s dstar.toHistoryPolicy ∧
        optCVaR M α s = longRunCVaR M α s dstar.toHistoryPolicy := by
  rcases isCVaRSaddlePoint_of_isPrimalLP1Optimal_of_isDualLP1Optimal M hα hP hD with
    ⟨hsad, hobj, hz₁, hz₂⟩
  rcases policyOfOccupancy_optimal_of_isDualLP1Optimal M hErg hα hD d₀ with ⟨hmax, hhas, _, hopt⟩
  exact ⟨hsad, hobj, hz₁, hz₂, hmax, hhas, fun s ↦ let ⟨h1, h2, h3, _⟩ := hopt s; ⟨h1, h2, h3⟩⟩

/-- Cardinality of `M.admPairs` equals `∑ i : S, (M.adm i).card`. -/
theorem card_admPairs_eq (M : FiniteAdmMDP S A) : M.admPairs.card = ∑ i : S, (M.adm i).card := by
  simpa using card_admPairs_filter_eq M (fun _ ↦ True)
/-- Total number of constraints in the dual linear program. -/
noncomputable def dualLP1ConstraintCount (M : FiniteAdmMDP S A) : ℕ :=
  M.admPairs.card + Fintype.card S + 1 + M.admPairs.card
lemma dualLP1ConstraintCount_def (M : FiniteAdmMDP S A) :
    dualLP1ConstraintCount M = M.admPairs.card + Fintype.card S + 1 + M.admPairs.card := by rfl
/-- Linear constraint count of the dual linear program. -/
theorem dualLP1ConstraintCount_eq (M : FiniteAdmMDP S A) :
    dualLP1ConstraintCount M = Fintype.card S + 2 * (∑ i : S, (M.adm i).card) + 1 := by
  rw [dualLP1ConstraintCount_def, card_admPairs_eq]; omega
/-- Total number of constraints in the primal linear program. -/
noncomputable def primalLP1ConstraintCount (M : FiniteAdmMDP S A) : ℕ :=
  Nat.card ((occupancyPolytope M).extremePoints ℝ) + M.admPairs.card + M.admPairs.card + 2
lemma primalLP1ConstraintCount_def (M : FiniteAdmMDP S A) : primalLP1ConstraintCount M =
    Nat.card ((occupancyPolytope M).extremePoints ℝ) + M.admPairs.card + M.admPairs.card + 2 := by
  rfl
/-- Upper bound on the constraint count of the primal linear program. -/
theorem primalLP1ConstraintCount_le [DecidableEq S] (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M) :
    primalLP1ConstraintCount M ≤
      (∏ i : S, (M.adm i).card) + 2 * (∑ i : S, (M.adm i).card) + 2 := by
  have hle := card_extremePoints_occupancyPolytope_le M hErg
  rw [primalLP1ConstraintCount_def, card_admPairs_eq]; omega
/-- Exact constraint count of the primal linear program when every state has positive stationary
probability under every deterministic policy. -/
theorem primalLP1ConstraintCount_eq_of_pos [DecidableEq S]
    (M : FiniteAdmMDP S A) (hErg : IsErgodicMDP M)
    (hpos : ∀ (d : DeterministicPolicy M) (i : S),
      0 < (hErg.isUnichain d.toStationary).stationary i) :
    primalLP1ConstraintCount M =
      (∏ i : S, (M.adm i).card) + 2 * (∑ i : S, (M.adm i).card) + 2 := by
  rw [primalLP1ConstraintCount_def, card_admPairs_eq,
    card_extremePoints_occupancyPolytope_eq_of_pos M hErg hpos]; omega
/-- Universal negation of the exact Denardo vertex count formula under `IsErgodicMDP` alone. -/
theorem not_forall_ergodicMDP_card_extremePoints_eq_prod :
    ¬ (∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
        (M : FiniteAdmMDP S A), IsErgodicMDP M →
        Nat.card ((occupancyPolytope M).extremePoints ℝ) = ∏ i : S, (M.adm i).card) := by
  intro h; obtain ⟨M, hErg, hcard, hprod, _⟩ := exists_ergodicMDP_card_extremePoints_lt_prod
  have := h (Fin 2) Bool M hErg; omega
/-- Universal negation of the exact primal LP1 constraint count formula under `IsErgodicMDP`. -/
theorem not_forall_ergodicMDP_primalLP1ConstraintCount_eq :
    ¬ (∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
        (M : FiniteAdmMDP S A), IsErgodicMDP M →
        primalLP1ConstraintCount M =
          (∏ i : S, (M.adm i).card) + 2 * (∑ i : S, (M.adm i).card) + 2) := by
  intro h; obtain ⟨M, hErg, hcard, hprod, _⟩ := exists_ergodicMDP_card_extremePoints_lt_prod
  have hcnt := h (Fin 2) Bool M hErg; rw [primalLP1ConstraintCount_def, card_admPairs_eq] at hcnt
  omega

end Papers.arxiv_2312_01586
