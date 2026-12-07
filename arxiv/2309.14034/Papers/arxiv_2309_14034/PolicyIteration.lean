module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann Disser, Nils Mosis, "A unified worst
   case for classical simplex and policy iteration pivot rules", arXiv:2309.14034 (v2),
   https://arxiv.org/abs/2309.14034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Papers.arxiv_2309_14034.MDPValue

/-!
# Single-Switch Policy Iteration and Classical Pivot Rules for MDPs

This module formalizes single-switch PolicyIteration (`MDP.IsPIStep`, `MDP.IsPIRun`), Theorem 2
(`MDP.policyIteration_visits_weakUnichain_and_optimal`), trace existence (`MDP.exists_isPIRun`), and
the Bland, Dantzig, Largest Increase, and Combined pivot rules (`MDP.IsBlandStep`,
`MDP.IsDantzigStep`, `MDP.IsLargestIncreaseStep`, `MDP.IsCombinedStep`) from Disser and Mosis
(`arXiv:2309.14034v2`, Section 2), under standard Lean axioms.

## Main declarations

* `MDP.isWeakUnichain_applySwitch_of_exists_optimal`, `MDP.IsPIStep`, `MDP.IsPIRun`,
  `MDP.isOptimalPolicy_of_not_exists_isImprovingSwitch`,
  `MDP.policyIteration_visits_weakUnichain_and_optimal`, `MDP.exists_isPIRun`.
* `MDP.IsBlandStep`, `MDP.IsBlandStep.unique`, `MDP.IsBlandStep.isPIStep`,
  `MDP.IsDantzigStep`, `MDP.IsDantzigStep.isPIStep`, `MDP.IsLargestIncreaseStep`,
  `MDP.IsLargestIncreaseStep.isPIStep`, `MDP.IsCombinedStep`, `MDP.IsCombinedStep.isPIStep`,
  `MDP.exists_isBlandStep`, `MDP.exists_isDantzigStep`, `MDP.exists_isLargestIncreaseStep`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2309_14034

/-! ### Part 5: Theorem 2 (Policy Iteration Preserves Weak Unichain and Terminates Optimally) -/

section PolicyIteration

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

private lemma submatrix_closed_pow {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {U : Set S} [DecidablePred (· ∈ U)]
    (hclosed : ∀ x ∈ U, ∀ y ∉ U, P x y = 0) (t : ℕ) (x y : {z : S // z ∈ U}) :
    ((P.submatrix (Subtype.val : {z : S // z ∈ U} → S) Subtype.val) ^ t) x y =
      (P ^ t) x.1 y.1 := by
  induction t generalizing x with
  | zero =>
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      simp [hxy, hne]
  | succ t ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.submatrix_apply, ih]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : S ↦ z ∈ U)]
    have hzero : ∑ z ∈ Finset.univ.filter (fun z : S ↦ z ∉ U), P x.1 z * (P ^ t) z y.1 = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [hclosed x.1 x.2 z (Finset.mem_filter.mp hz).2, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun (z : {z : S // z ∈ U}) _ ↦ z.1)
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

private lemma pow_pos_of_mul_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {m n : ℕ} {x y z : S}
    (hm : 0 < (P ^ m) x y) (hn : 0 < (P ^ n) y z) :
    0 < (P ^ (m + n)) x z := by
  rw [pow_add, Matrix.mul_apply]
  refine lt_of_lt_of_le (mul_pos hm hn) ?_
  exact Finset.single_le_sum
    (fun w _ ↦ mul_nonneg ((Matrix.isStochasticMatrix_pow hP m).nonneg x w)
      ((Matrix.isStochasticMatrix_pow hP n).nonneg w z))
    (Finset.mem_univ y)

private lemma pow_eq_zero_of_closed {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {C : Set S} (hclosed : ∀ x ∈ C, ∀ y ∉ C, P x y = 0)
    (t : ℕ) {x : S} (hx : x ∈ C) {y : S} (hy : y ∉ C) :
    (P ^ t) x y = 0 := by
  induction t generalizing x with
  | zero =>
    have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
    simp [hxy]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases hz : z ∈ C
    · rw [ih hz, mul_zero]
    · rw [hclosed x hx z hz, zero_mul]

/-- **Theorem 2, Part A (Single-switch weak unichain preservation).** If `π` is weak unichain,
`G` admits a weak unichain optimal policy, and `(u, v)` is an improving switch for `π`, then the
switched policy `G.applySwitch π u v himp.mem_agentEdges` is also weak unichain. -/
theorem MDP.isWeakUnichain_applySwitch_of_exists_optimal {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    {u : VA} {v : VA ⊕ VR} (himp : G.IsImprovingSwitch π u v) :
    G.IsWeakUnichain (G.applySwitch π u v himp.mem_agentEdges) := by
  classical
  obtain ⟨s, hs, hreach_π⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  obtain ⟨π_opt, hopt_wu, hopt⟩ := hopt_ex
  let π' := G.applySwitch π u v himp.mem_agentEdges
  let P' := G.policyMatrix π'
  have hP'_stoch : IsStochasticMatrix P' := G.isStochasticMatrix_policyMatrix π'
  by_contra hnot_wu
  have hnot_reach : ¬ ∀ x : VA ⊕ VR, ∃ t : ℕ, 0 < (P' ^ t) x (Sum.inl s) := fun hall ↦
    hnot_wu ((G.isWeakUnichain_iff_exists_sink_pow_pos π').mpr ⟨s, hs, hall⟩)
  let U : Set (VA ⊕ VR) := {x | ¬ ∃ t : ℕ, 0 < (P' ^ t) x (Sum.inl s)}
  have hU_nonempty : U.Nonempty := by
    push Not at hnot_reach
    obtain ⟨x₀, hx₀⟩ := hnot_reach
    exact ⟨x₀, fun ⟨t, ht⟩ ↦ not_le_of_gt ht (hx₀ t)⟩
  have hU_closed : ∀ x ∈ U, ∀ y ∉ U, P' x y = 0 := by
    intro x hx y hy
    by_contra hne
    have hpos : 0 < P' x y := lt_of_le_of_ne (hP'_stoch.nonneg x y) (Ne.symm hne)
    have hy' : ∃ t : ℕ, 0 < (P' ^ t) y (Sum.inl s) := by
      by_contra hno; exact hy hno
    obtain ⟨t, ht⟩ := hy'
    have h1 : 0 < (P' ^ 1) x y := by simpa using hpos
    exact hx ⟨1 + t, pow_pos_of_mul_pos hP'_stoch h1 ht⟩
  have hreach_u : ∀ x ∈ U, ∃ t : ℕ, 0 < (P' ^ t) x (Sum.inl u) := by
    intro x hx
    by_contra hno
    let C : Set (VA ⊕ VR) := {y | ∃ t : ℕ, 0 < (P' ^ t) x y}
    have hxC : x ∈ C := ⟨0, by simp⟩
    have hC_sub_U : C ⊆ U := by
      rintro y ⟨m, hm⟩ ⟨n, hn⟩
      exact hx ⟨m + n, pow_pos_of_mul_pos hP'_stoch hm hn⟩
    have hC_closed_P' : ∀ y ∈ C, ∀ z ∉ C, P' y z = 0 := by
      rintro y ⟨m, hm⟩ z hz
      by_contra hne
      have hpos : 0 < P' y z := lt_of_le_of_ne (hP'_stoch.nonneg y z) (Ne.symm hne)
      exact hz ⟨m + 1, pow_pos_of_mul_pos hP'_stoch hm (by simpa using hpos)⟩
    have hC_closed_P : ∀ y ∈ C, ∀ z ∉ C, G.policyMatrix π y z = 0 := by
      intro y hy z hz
      have hy_ne : y ≠ Sum.inl u := fun h ↦ hno (h ▸ hy)
      have hagree : G.policyMatrix π y z = P' y z := by
        rcases y with w | w
        · have hwu : w ≠ u := fun h ↦ hy_ne (congrArg Sum.inl h)
          simp [P', π', MDP.policyMatrix_inl, MDP.applySwitch_apply, hwu]
        · simp [P', MDP.policyMatrix_inr]
      rw [hagree]
      exact hC_closed_P' y hy z hz
    have hs_notC : Sum.inl s ∉ C := fun hsC ↦ hC_sub_U hsC ⟨0, by simp⟩
    obtain ⟨t, ht⟩ := hreach_π x
    have hzero := pow_eq_zero_of_closed hC_closed_P t hxC hs_notC
    linarith
  have huU : Sum.inl u ∈ U := by
    obtain ⟨x₀, hx₀⟩ := hU_nonempty
    obtain ⟨t, ht⟩ := hreach_u x₀ hx₀
    intro ⟨m, hm⟩
    exact hx₀ ⟨t + m, pow_pos_of_mul_pos hP'_stoch ht hm⟩
  let P_U : Matrix {x : VA ⊕ VR // x ∈ U} {x : VA ⊕ VR // x ∈ U} ℝ :=
    P'.submatrix Subtype.val Subtype.val
  have hPU_stoch : IsStochasticMatrix P_U := by
    refine ⟨fun x y ↦ hP'_stoch.nonneg x.1 y.1, fun x ↦ ?_⟩
    have hsum : ∑ y : VA ⊕ VR, P' x.1 y = 1 := hP'_stoch.row_sum x.1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : VA ⊕ VR ↦ z ∈ U)] at hsum
    have hz : ∑ z ∈ Finset.univ.filter (fun z : VA ⊕ VR ↦ z ∉ U), P' x.1 z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ hU_closed x.1 x.2 z (Finset.mem_filter.mp hz).2
    rw [hz, add_zero] at hsum
    rw [← hsum]
    exact Finset.sum_bij (fun (y : {z : VA ⊕ VR // z ∈ U}) _ ↦ y.1)
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hPU_unichain : P_U.IsUnichain := by
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hPU_stoch]
    refine ⟨⟨Sum.inl u, huU⟩, fun x ↦ ?_⟩
    obtain ⟨t, ht⟩ := hreach_u x.1 x.2
    exact ⟨t, by rwa [submatrix_closed_pow hU_closed]⟩
  have hu_closed :
      (⟨Sum.inl u, huU⟩ : {x : VA ⊕ VR // x ∈ U}) ∈ hPU_unichain.uniqueClosedClass := by
    obtain ⟨y, hy⟩ := hPU_unichain.uniqueClosedClass_spec.1
    have hclose := hPU_unichain.uniqueClosedClass_spec.2
    have hy_mem : y ∈ hPU_unichain.uniqueClosedClass := by
      rw [hy]; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    obtain ⟨t, ht⟩ := hreach_u y.1 y.2
    by_contra hu_not
    have h0 := pow_eq_zero_of_closed hclose t hy_mem hu_not
    rw [submatrix_closed_pow hU_closed] at h0
    linarith
  let μ := hPU_unichain.stationary
  have hμ_pos : 0 < μ ⟨Sum.inl u, huU⟩ :=
    (hPU_unichain.stationary_pos_iff_mem_uniqueClosedClass _).mpr hu_closed
  let r_U : {x : VA ⊕ VR // x ∈ U} → ℝ := fun x ↦ G.policyStepReward π' x.1
  let v_U : {x : VA ⊕ VR // x ∈ U} → ℝ := fun x ↦ G.policyValue π x.1
  let δ : ℝ := μ ⬝ᵥ r_U
  have hP_U_mulVec (f : VA ⊕ VR → ℝ) (x : {z : VA ⊕ VR // z ∈ U}) :
      (P_U *ᵥ (fun y ↦ f y.1)) x = (P' *ᵥ f) x.1 := by
    simp only [Matrix.mulVec, dotProduct, P_U, Matrix.submatrix_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : VA ⊕ VR ↦ z ∈ U)]
    have hz : ∑ z ∈ Finset.univ.filter (fun z : VA ⊕ VR ↦ z ∉ U), P' x.1 z * f z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [hU_closed x.1 x.2 z (Finset.mem_filter.mp hz).2, zero_mul]
    rw [hz, add_zero]
    exact Finset.sum_bij (fun (y : {z : VA ⊕ VR // z ∈ U}) _ ↦ y.1)
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hδ_eq : δ = μ ⟨Sum.inl u, huU⟩ * G.reducedCost π u v := by
    have hstat : μ ⬝ᵥ (P_U *ᵥ v_U - v_U) = 0 := by
      rw [dotProduct_sub, Matrix.dotProduct_mulVec]
      have hst : μ ᵥ* P_U = μ := hPU_unichain.isStationaryMeasure_stationary
      rw [hst, sub_self]
    have hsum_eq : δ = μ ⬝ᵥ (r_U + (P_U *ᵥ v_U - v_U)) := by
      rw [dotProduct_add, hstat, add_zero]
    rw [hsum_eq, dotProduct, Finset.sum_eq_single ⟨Sum.inl u, huU⟩]
    · have hres := G.applySwitch_residual hπ u v himp.mem_agentEdges (Sum.inl u)
      simp only [↓reduceIte] at hres
      change G.policyStepReward π' (Sum.inl u) + (P' *ᵥ G.policyValue π) (Sum.inl u) -
        G.policyValue π (Sum.inl u) = G.reducedCost π u v at hres
      have hmv := hP_U_mulVec (G.policyValue π) ⟨Sum.inl u, huU⟩
      dsimp only [r_U, v_U, Pi.add_apply, Pi.sub_apply]
      rw [hmv]
      change μ ⟨Sum.inl u, huU⟩ * (G.policyStepReward π' (Sum.inl u) +
        ((P' *ᵥ G.policyValue π) (Sum.inl u) - G.policyValue π (Sum.inl u))) =
        μ ⟨Sum.inl u, huU⟩ * G.reducedCost π u v
      congr 1
      linarith
    · intro x _ hxu
      have hx1 : x.1 ≠ Sum.inl u := fun h ↦ hxu (Subtype.ext h)
      have hres := G.applySwitch_residual hπ u v himp.mem_agentEdges x.1
      simp only [hx1, ↓reduceIte] at hres
      have hmv := hP_U_mulVec (G.policyValue π) x
      dsimp only [r_U, v_U, Pi.add_apply, Pi.sub_apply]
      rw [hmv]
      have h0 : G.policyStepReward π' x.1 + (P' *ᵥ G.policyValue π) x.1 -
          G.policyValue π x.1 = 0 := hres
      have h1 : G.policyStepReward π' x.1 +
          ((P' *ᵥ G.policyValue π) x.1 - G.policyValue π x.1) = 0 := by linarith
      rw [h1, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hδ_pos : 0 < δ := hδ_eq ▸ mul_pos hμ_pos himp.reducedCost_pos
  let h_bias : {x : VA ⊕ VR // x ∈ U} → ℝ := hPU_unichain.deviationMatrix *ᵥ r_U
  have hpoiss : (1 - P_U) *ᵥ h_bias = r_U - δ • (1 : {x : VA ⊕ VR // x ∈ U} → ℝ) :=
    hPU_unichain.one_sub_mulVec_deviationMatrix_mulVec r_U
  have hpow_mulVec (t : ℕ) (x : {z : VA ⊕ VR // z ∈ U}) :
      ((P_U ^ t) *ᵥ r_U) x = ((P' ^ t) *ᵥ G.policyStepReward π') x.1 := by
    simp only [Matrix.mulVec, dotProduct, r_U]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z : VA ⊕ VR ↦ z ∈ U)]
    have hz : ∑ z ∈ Finset.univ.filter (fun z : VA ⊕ VR ↦ z ∉ U),
        (P' ^ t) x.1 z * G.policyStepReward π' z = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        rw [pow_eq_zero_of_closed hU_closed t x.2 (Finset.mem_filter.mp hz).2, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun (y : {z : VA ⊕ VR // z ∈ U}) _ ↦ y.1)
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun y _ ↦ ?_)
    rw [submatrix_closed_pow hU_closed]
  have hhor_eq (N : ℕ) :
      G.policyHorizonReward π' N (Sum.inl u) =
        (N : ℝ) * δ + h_bias ⟨Sum.inl u, huU⟩ - ((P_U ^ N) *ᵥ h_bias) ⟨Sum.inl u, huU⟩ := by
    have htele :
        ∑ t ∈ Finset.range N,
          ((P_U ^ t) *ᵥ (r_U - δ • (1 : {x : VA ⊕ VR // x ∈ U} → ℝ))) ⟨Sum.inl u, huU⟩ =
            h_bias ⟨Sum.inl u, huU⟩ - ((P_U ^ N) *ᵥ h_bias) ⟨Sum.inl u, huU⟩ := by
      have hind : ∀ n : ℕ,
          ∑ t ∈ Finset.range n, (P_U ^ t) *ᵥ ((1 - P_U) *ᵥ h_bias) =
            h_bias - (P_U ^ n) *ᵥ h_bias := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, Matrix.sub_mulVec, Matrix.one_mulVec,
            Matrix.mulVec_sub, Matrix.mulVec_mulVec h_bias (P_U ^ n) P_U, ← pow_succ]
          ext y
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
      simpa [hpoiss] using congrFun (hind N) ⟨Sum.inl u, huU⟩
    have hsplit (t : ℕ) :
        ((P_U ^ t) *ᵥ (r_U - δ • (1 : {x : VA ⊕ VR // x ∈ U} → ℝ))) ⟨Sum.inl u, huU⟩ =
          ((P_U ^ t) *ᵥ r_U) ⟨Sum.inl u, huU⟩ - δ := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply]
      have h1 : ((P_U ^ t) *ᵥ (1 : {x : VA ⊕ VR // x ∈ U} → ℝ)) ⟨Sum.inl u, huU⟩ = 1 := by
        simpa [Matrix.mulVec, dotProduct] using
          (Matrix.isStochasticMatrix_pow hPU_stoch t).row_sum ⟨Sum.inl u, huU⟩
      rw [h1, smul_eq_mul, mul_one]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at htele
    rw [MDP.policyHorizonReward_apply]
    have hsum_eq : ∑ t ∈ Finset.range N, ((P' ^ t) *ᵥ G.policyStepReward π') (Sum.inl u) =
        ∑ t ∈ Finset.range N, ((P_U ^ t) *ᵥ r_U) ⟨Sum.inl u, huU⟩ :=
      Finset.sum_congr rfl fun t _ ↦ (hpow_mulVec t ⟨Sum.inl u, huU⟩).symm
    rw [hsum_eq]
    linarith
  let M : ℝ := ∑ y : {x : VA ⊕ VR // x ∈ U}, |h_bias y|
  have hbound (N : ℕ) :
      (N : ℝ) * δ + h_bias ⟨Sum.inl u, huU⟩ - M ≤ G.policyHorizonReward π' N (Sum.inl u) := by
    rw [hhor_eq N]
    have hle : ((P_U ^ N) *ᵥ h_bias) ⟨Sum.inl u, huU⟩ ≤ M := by
      simp only [Matrix.mulVec, dotProduct, M]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hnn := (Matrix.isStochasticMatrix_pow hPU_stoch N).nonneg ⟨Sum.inl u, huU⟩ y
      have hle1 : (P_U ^ N) ⟨Sum.inl u, huU⟩ y ≤ 1 := by
        have hrow := (Matrix.isStochasticMatrix_pow hPU_stoch N).row_sum ⟨Sum.inl u, huU⟩
        exact (Finset.single_le_sum
          (fun z _ ↦ (Matrix.isStochasticMatrix_pow hPU_stoch N).nonneg _ z)
          (Finset.mem_univ y)).trans_eq hrow
      calc (P_U ^ N) ⟨Sum.inl u, huU⟩ y * h_bias y
          ≤ (P_U ^ N) ⟨Sum.inl u, huU⟩ y * |h_bias y| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hnn
        _ ≤ 1 * |h_bias y| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
        _ = |h_bias y| := one_mul _
    linarith
  have htend_top : Tendsto (fun N : ℕ ↦ G.policyHorizonReward π' N (Sum.inl u)) atTop atTop := by
    refine tendsto_atTop_mono hbound ?_
    have hlin : Tendsto (fun N : ℕ ↦ (N : ℝ) * δ) atTop atTop :=
      Tendsto.atTop_mul_const hδ_pos tendsto_natCast_atTop_atTop
    simpa [sub_eq_add_neg, add_assoc] using hlin.atTop_add tendsto_const_nhds
  have hexp_top : G.expectedTotalReward π' (Sum.inl u) = ⊤ := by
    rw [MDP.expectedTotalReward_def]
    exact (EReal.tendsto_coe_nhds_top_iff.mpr htend_top).liminf_eq
  have hle_opt := (MDP.isOptimalPolicy_iff G π_opt).mp hopt π' u
  rw [hexp_top, G.expectedTotalReward_eq_policyValue hopt_wu] at hle_opt
  exact not_lt_of_ge hle_opt (EReal.coe_lt_top _)

/-- Single improving-switch step relation of PolicyIteration (Algorithm 1). -/
def MDP.IsPIStep (G : MDP VA VR) (π π' : Policy G) : Prop :=
  ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
    π' = G.applySwitch π u v h.mem_agentEdges

/-- Definitional equality for `MDP.IsPIStep`. -/
theorem MDP.isPIStep_def (G : MDP VA VR) (π π' : Policy G) :
    G.IsPIStep π π' =
      ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
        π' = G.applySwitch π u v h.mem_agentEdges := by
  rfl

/-- Unfolding equivalence for `MDP.IsPIStep`. -/
@[simp, grind =]
theorem MDP.isPIStep_iff (G : MDP VA VR) (π π' : Policy G) :
    G.IsPIStep π π' ↔
      ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
        π' = G.applySwitch π u v h.mem_agentEdges := by
  exact Iff.rfl

/-- A complete terminating execution trace of `PolicyIteration(G, π₀)` guided by a pivot rule
relation `step : Policy G → Policy G → Prop`. -/
def MDP.IsPIRun (G : MDP VA VR) (step : Policy G → Policy G → Prop)
    (π₀ : Policy G) (trace : List (Policy G)) : Prop :=
  ∃ hne : trace ≠ [],
    trace.head hne = π₀ ∧
      trace.IsChain (fun π π' ↦ G.IsPIStep π π' ∧ step π π') ∧
      ¬ ∃ u v, G.IsImprovingSwitch (trace.getLast hne) u v

/-- Definitional equality for `MDP.IsPIRun`. -/
theorem MDP.isPIRun_def (G : MDP VA VR) (step : Policy G → Policy G → Prop)
    (π₀ : Policy G) (trace : List (Policy G)) :
    G.IsPIRun step π₀ trace =
      ∃ hne : trace ≠ [],
        trace.head hne = π₀ ∧
          trace.IsChain (fun π π' ↦ G.IsPIStep π π' ∧ step π π') ∧
          ¬ ∃ u v, G.IsImprovingSwitch (trace.getLast hne) u v := by
  rfl

/-- Unfolding equivalence for `MDP.IsPIRun`. -/
@[simp, grind =]
theorem MDP.isPIRun_iff (G : MDP VA VR) (step : Policy G → Policy G → Prop)
    (π₀ : Policy G) (trace : List (Policy G)) :
    G.IsPIRun step π₀ trace ↔
      ∃ hne : trace ≠ [],
        trace.head hne = π₀ ∧
          trace.IsChain (fun π π' ↦ G.IsPIStep π π' ∧ step π π') ∧
          ¬ ∃ u v, G.IsImprovingSwitch (trace.getLast hne) u v := by
  exact Iff.rfl

/-- If a weak unichain policy `π` admits no improving switch and `G` admits a weak unichain
optimal policy, then `π` is itself optimal. -/
theorem MDP.isOptimalPolicy_of_not_exists_isImprovingSwitch {G : MDP VA VR} {π : Policy G}
    (hπ : G.IsWeakUnichain π)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (hno : ¬ ∃ u v, G.IsImprovingSwitch π u v) :
    G.IsOptimalPolicy π := by
  obtain ⟨π_opt, hopt_wu, hopt⟩ := hopt_ex
  obtain ⟨s, hs, _⟩ := (G.isWeakUnichain_iff_exists_sink_pow_pos π).mp hπ
  have hblock_opt := hopt_wu.isAbsorbingBlock hs
  have hbell_π := G.satisfiesBellman_policyValue hπ
  have hbell_opt := (G.satisfiesBellman_iff_mulVec π_opt (G.policyValue π_opt)).mp
    (G.satisfiesBellman_policyValue hopt_wu)
  let d : VA ⊕ VR → ℝ := G.policyValue π - G.policyValue π_opt
  have hd_zero : d (Sum.inl s) = 0 := by simp [d, G.policyValue_sink _ hs]
  let d_res : {x : VA ⊕ VR // x ≠ Sum.inl s} → ℝ := fun j ↦ d j.1
  have hnonneg_rhs : ∀ i : {x : VA ⊕ VR // x ≠ Sum.inl s},
      0 ≤ ((1 - G.transientMatrix π_opt s) *ᵥ d_res) i := by
    intro i
    have h1 := G.one_sub_transient_mulVec_restrict (π := π_opt) hs hd_zero i
    change ((1 - G.transientMatrix π_opt s) *ᵥ d_res) i =
      d i.1 - (G.policyMatrix π_opt *ᵥ d) i.1 at h1
    rw [h1]
    have hlin : (G.policyMatrix π_opt *ᵥ d) i.1 =
        (G.policyMatrix π_opt *ᵥ G.policyValue π) i.1 -
          (G.policyMatrix π_opt *ᵥ G.policyValue π_opt) i.1 := by
      simpa [d] using congrFun (Matrix.mulVec_sub (G.policyMatrix π_opt) (G.policyValue π)
        (G.policyValue π_opt)) i.1
    have hb_opt := congrFun hbell_opt.1 i.1
    rw [Pi.add_apply] at hb_opt
    have hd_app : d i.1 = G.policyValue π i.1 - G.policyValue π_opt i.1 := rfl
    rw [hd_app, hlin]
    rcases hi : i.1 with w | w
    · rw [hi] at hb_opt
      rw [MDP.policyStepReward_inl, G.policyMatrix_mulVec_inl] at hb_opt
      simp only [G.policyMatrix_mulVec_inl]
      have hrc : G.reducedCost π w (π_opt w) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hno ⟨w, π_opt w, (G.isImprovingSwitch_iff π w (π_opt w)).mpr
          ⟨π_opt.mem_agentEdges w, hpos⟩⟩
      rw [MDP.reducedCost_def] at hrc
      linarith
    · rw [hi] at hb_opt
      rw [MDP.policyStepReward_inr, zero_add, G.policyMatrix_mulVec_inr] at hb_opt
      simp only [G.policyMatrix_mulVec_inr]
      have hb_π := hbell_π.rand_eq w
      linarith
  have hd_nonneg : ∀ x : VA ⊕ VR, 0 ≤ d x := by
    intro x
    by_cases hx : x = Sum.inl s
    · subst hx; simp [hd_zero]
    · have hsol : d_res =
          (1 - G.transientMatrix π_opt s)⁻¹ *ᵥ ((1 - G.transientMatrix π_opt s) *ᵥ d_res) := by
        rw [Matrix.mulVec_mulVec, hblock_opt.inv_mul_one_sub, Matrix.one_mulVec]
      have hx_eq := congrFun hsol ⟨x, hx⟩
      rw [show d x = d_res ⟨x, hx⟩ from rfl, hx_eq, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hblock_opt.inv_one_sub_nonneg ⟨x, hx⟩ j) (hnonneg_rhs j)
  rw [MDP.isOptimalPolicy_iff]
  intro π' v
  refine ((MDP.isOptimalPolicy_iff G π_opt).mp hopt π' v).trans ?_
  rw [G.expectedTotalReward_eq_policyValue hopt_wu, G.expectedTotalReward_eq_policyValue hπ,
    EReal.coe_le_coe_iff]
  have hdv := hd_nonneg (Sum.inl v)
  change 0 ≤ G.policyValue π (Sum.inl v) - G.policyValue π_opt (Sum.inl v) at hdv
  linarith

/-- **Theorem 2 (`thm: PI visits only wu`).** Starting from a weak unichain policy `π₀` in an MDP
`G` admitting a weak unichain optimal policy, every terminating PolicyIteration execution `trace`
visits only weak unichain policies, visits each policy at most once (`trace.Nodup`, hence
`trace.length ≤ Fintype.card (Policy G)`), and terminates at an optimal policy. -/
theorem MDP.policyIteration_visits_weakUnichain_and_optimal {G : MDP VA VR}
    {step : Policy G → Policy G → Prop} {π₀ : Policy G} {trace : List (Policy G)}
    (hπ₀ : G.IsWeakUnichain π₀)
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (hrun : G.IsPIRun step π₀ trace) :
    (∀ π ∈ trace, G.IsWeakUnichain π) ∧
      trace.Nodup ∧
      trace.length ≤ Fintype.card (Policy G) ∧
      ∃ hne : trace ≠ [], G.IsOptimalPolicy (trace.getLast hne) := by
  obtain ⟨hne, hhead, hchain, hno⟩ := hrun
  have hwu : ∀ π ∈ trace, G.IsWeakUnichain π := by
    have haux : ∀ (l : List (Policy G)) (hl : l ≠ []),
        l.IsChain (fun π π' ↦ G.IsPIStep π π' ∧ step π π') →
          G.IsWeakUnichain (l.head hl) → ∀ π ∈ l, G.IsWeakUnichain π := by
      intro l
      induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons a tl ih =>
        intro _ hch ha π hmem
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact ha
        · cases tl with
          | nil => simp at htl
          | cons b tl' =>
            rw [List.isChain_cons_cons] at hch
            obtain ⟨⟨⟨u, v, himp, rfl⟩, _⟩, hch'⟩ := hch
            have hb : G.IsWeakUnichain (G.applySwitch a u v himp.mem_agentEdges) :=
              G.isWeakUnichain_applySwitch_of_exists_optimal ha hopt_ex himp
            exact ih (List.cons_ne_nil _ _) hch' hb π htl
    exact haux trace hne hchain (by rwa [hhead])
  have hstrict : trace.IsChain (fun π₁ π₂ ↦
      (∀ x : VA ⊕ VR, G.policyValue π₁ x ≤ G.policyValue π₂ x) ∧
        ∃ u : VA, G.policyValue π₁ (Sum.inl u) < G.policyValue π₂ (Sum.inl u)) := by
    refine hchain.imp_of_mem_imp fun π₁ π₂ h₁ h₂ hstep ↦ ?_
    obtain ⟨⟨u, v, himp, rfl⟩, _⟩ := hstep
    have h₁_wu := hwu π₁ h₁
    have h₂_wu := hwu _ h₂
    exact ⟨G.policyValue_le_applySwitch h₁_wu himp h₂_wu,
      u, G.policyValue_lt_applySwitch h₁_wu himp h₂_wu⟩
  let R : Policy G → Policy G → Prop := fun π₁ π₂ ↦
    (∀ x : VA ⊕ VR, G.policyValue π₁ x ≤ G.policyValue π₂ x) ∧
      ∃ u : VA, G.policyValue π₁ (Sum.inl u) < G.policyValue π₂ (Sum.inl u)
  have hR_trans : IsTrans (Policy G) R :=
    ⟨fun π₁ π₂ π₃ ⟨hle₁, u, hlt₁⟩ ⟨hle₂, _⟩ ↦
      ⟨fun x ↦ (hle₁ x).trans (hle₂ x), u, lt_of_lt_of_le hlt₁ (hle₂ (Sum.inl u))⟩⟩
  have hpair : trace.Pairwise R := (List.isChain_iff_pairwise).mp hstrict
  have hnodup : trace.Nodup :=
    hpair.imp fun {π₁ π₂} ⟨_, u, hlt⟩ heq ↦ by subst heq; exact lt_irrefl _ hlt
  have hlen : trace.length ≤ Fintype.card (Policy G) := hnodup.length_le_card
  have hlast_opt : G.IsOptimalPolicy (trace.getLast hne) :=
    G.isOptimalPolicy_of_not_exists_isImprovingSwitch
      (hwu _ (List.getLast_mem hne)) hopt_ex hno
  exact ⟨hwu, hnodup, hlen, hne, hlast_opt⟩

/-- Existence of a terminating PolicyIteration run for any pivot rule `step` that selects a
next policy whenever an improving switch exists. -/
theorem MDP.exists_isPIRun {G : MDP VA VR} {step : Policy G → Policy G → Prop}
    (htotal : ∀ π : Policy G, (∃ u v, G.IsImprovingSwitch π u v) →
      ∃ π' : Policy G, G.IsPIStep π π' ∧ step π π')
    (hopt_ex : ∃ π_opt : Policy G, G.IsWeakUnichain π_opt ∧ G.IsOptimalPolicy π_opt)
    (π₀ : Policy G) (hπ₀ : G.IsWeakUnichain π₀) :
    ∃ trace : List (Policy G), G.IsPIRun step π₀ trace := by
  classical
  let countAbove (π : Policy G) : ℕ :=
    (Finset.univ.filter fun π' : Policy G ↦
      (∀ x : VA ⊕ VR, G.policyValue π x ≤ G.policyValue π' x) ∧
        ∃ u : VA, G.policyValue π (Sum.inl u) < G.policyValue π' (Sum.inl u)).card
  have hrec : ∀ k : ℕ, ∀ π : Policy G, G.IsWeakUnichain π → countAbove π ≤ k →
      ∃ trace : List (Policy G), G.IsPIRun step π trace := by
    intro k
    induction k with
    | zero =>
      intro π hπ hk
      by_cases hex : ∃ u v, G.IsImprovingSwitch π u v
      · obtain ⟨π', ⟨u, v, himp, rfl⟩, _⟩ := htotal π hex
        have hπ' := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex himp
        have hmem : G.applySwitch π u v himp.mem_agentEdges ∈
            Finset.univ.filter (fun π'' : Policy G ↦
              (∀ x : VA ⊕ VR, G.policyValue π x ≤ G.policyValue π'' x) ∧
                ∃ w : VA, G.policyValue π (Sum.inl w) < G.policyValue π'' (Sum.inl w)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            G.policyValue_le_applySwitch hπ himp hπ',
            u, G.policyValue_lt_applySwitch hπ himp hπ'⟩
        have hpos : 0 < countAbove π := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      · exact ⟨[π], List.cons_ne_nil _ _, rfl, List.isChain_singleton _, hex⟩
    | succ k ih =>
      intro π hπ hk
      by_cases hex : ∃ u v, G.IsImprovingSwitch π u v
      · obtain ⟨π', hpi, hst⟩ := htotal π hex
        obtain ⟨u, v, himp, rfl⟩ := hpi
        have hπ' := G.isWeakUnichain_applySwitch_of_exists_optimal hπ hopt_ex himp
        have hss :
            (Finset.univ.filter fun π'' : Policy G ↦
              (∀ x : VA ⊕ VR, G.policyValue (G.applySwitch π u v himp.mem_agentEdges) x ≤
                  G.policyValue π'' x) ∧
                ∃ w : VA, G.policyValue (G.applySwitch π u v himp.mem_agentEdges) (Sum.inl w) <
                  G.policyValue π'' (Sum.inl w)) ⊂
            (Finset.univ.filter fun π'' : Policy G ↦
              (∀ x : VA ⊕ VR, G.policyValue π x ≤ G.policyValue π'' x) ∧
                ∃ w : VA, G.policyValue π (Sum.inl w) < G.policyValue π'' (Sum.inl w)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun π'' hmem ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨_, hle, w, hlt⟩ := Finset.mem_filter.mp hmem
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun x ↦ (G.policyValue_le_applySwitch hπ himp hπ' x).trans (hle x),
              w, lt_of_le_of_lt (G.policyValue_le_applySwitch hπ himp hπ' (Sum.inl w)) hlt⟩
          · have hmem_rhs : G.applySwitch π u v himp.mem_agentEdges ∈
                Finset.univ.filter (fun π'' : Policy G ↦
                  (∀ x : VA ⊕ VR, G.policyValue π x ≤ G.policyValue π'' x) ∧
                    ∃ w : VA, G.policyValue π (Sum.inl w) < G.policyValue π'' (Sum.inl w)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                G.policyValue_le_applySwitch hπ himp hπ',
                u, G.policyValue_lt_applySwitch hπ himp hπ'⟩
            rw [← heq] at hmem_rhs
            obtain ⟨_, _, w, hlt⟩ := Finset.mem_filter.mp hmem_rhs
            exact lt_irrefl _ hlt
        have hcard_lt : countAbove (G.applySwitch π u v himp.mem_agentEdges) < countAbove π :=
          Finset.card_lt_card hss
        obtain ⟨trace', hne', hhead', hchain', hno'⟩ := ih _ hπ' (by omega)
        refine ⟨π :: trace', List.cons_ne_nil _ _, rfl, ?_, ?_⟩
        · refine hchain'.cons fun y hy ↦ ?_
          have hy_eq : y = G.applySwitch π u v himp.mem_agentEdges := by
            rw [List.head?_eq_some_head hne'] at hy
            exact (Option.mem_some_iff.mp hy).symm.trans hhead'
          subst hy_eq
          exact ⟨⟨u, v, himp, rfl⟩, hst⟩
        · simpa [List.getLast_cons hne'] using hno'
      · exact ⟨[π], List.cons_ne_nil _ _, rfl, List.isChain_singleton _, hex⟩
  exact hrec (countAbove π₀) π₀ hπ₀ le_rfl

end PolicyIteration

/-! ### Part 6: Classical Pivot Rules (Bland, Dantzig, Largest Increase, and Combinations) -/

section PivotRules

variable {VA VR : Type*} [Fintype VA] [Fintype VR] [DecidableEq VA] [DecidableEq VR]

/-- **Bland's pivot rule** (Algorithm 2): given an edge numbering `order : G.AgentEdge → ℕ`,
select an improving switch minimizing `order`. -/
def MDP.IsBlandStep (G : MDP VA VR) (order : G.AgentEdge → ℕ) (π π' : Policy G) : Prop :=
  ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
    π' = G.applySwitch π u v h.mem_agentEdges ∧
      ∀ (u' : VA) (v' : VA ⊕ VR) (h' : G.IsImprovingSwitch π u' v'),
        order ⟨(u, v), h.mem_agentEdges⟩ ≤ order ⟨(u', v'), h'.mem_agentEdges⟩

/-- Definitional equality for `MDP.IsBlandStep`. -/
theorem MDP.isBlandStep_def (G : MDP VA VR) (order : G.AgentEdge → ℕ) (π π' : Policy G) :
    G.IsBlandStep order π π' =
      ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
        π' = G.applySwitch π u v h.mem_agentEdges ∧
          ∀ (u' : VA) (v' : VA ⊕ VR) (h' : G.IsImprovingSwitch π u' v'),
            order ⟨(u, v), h.mem_agentEdges⟩ ≤ order ⟨(u', v'), h'.mem_agentEdges⟩ := by
  rfl

/-- Unfolding equivalence for `MDP.IsBlandStep`. -/
@[simp, grind =]
theorem MDP.isBlandStep_iff (G : MDP VA VR) (order : G.AgentEdge → ℕ) (π π' : Policy G) :
    G.IsBlandStep order π π' ↔
      ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
        π' = G.applySwitch π u v h.mem_agentEdges ∧
          ∀ (u' : VA) (v' : VA ⊕ VR) (h' : G.IsImprovingSwitch π u' v'),
            order ⟨(u, v), h.mem_agentEdges⟩ ≤ order ⟨(u', v'), h'.mem_agentEdges⟩ := by
  exact Iff.rfl

/-- When `order` is injective, Bland's pivot rule determines the next policy uniquely. -/
theorem MDP.IsBlandStep.unique {G : MDP VA VR} {order : G.AgentEdge → ℕ}
    (hinj : Function.Injective order) {π π₁ π₂ : Policy G}
    (h₁ : G.IsBlandStep order π π₁) (h₂ : G.IsBlandStep order π π₂) : π₁ = π₂ := by
  obtain ⟨u₁, v₁, himp₁, rfl, hmin₁⟩ := h₁
  obtain ⟨u₂, v₂, himp₂, rfl, hmin₂⟩ := h₂
  have heq_ord : order ⟨(u₁, v₁), himp₁.mem_agentEdges⟩ =
      order ⟨(u₂, v₂), himp₂.mem_agentEdges⟩ :=
    le_antisymm (hmin₁ u₂ v₂ himp₂) (hmin₂ u₁ v₁ himp₁)
  have heq_edge : (⟨(u₁, v₁), himp₁.mem_agentEdges⟩ : G.AgentEdge) =
      ⟨(u₂, v₂), himp₂.mem_agentEdges⟩ := hinj heq_ord
  have hp : (u₁, v₁) = (u₂, v₂) := congrArg Subtype.val heq_edge
  rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
  rfl

/-- Every `IsBlandStep` is a valid `IsPIStep`. -/
theorem MDP.IsBlandStep.isPIStep {G : MDP VA VR} {order : G.AgentEdge → ℕ} {π π' : Policy G}
    (h : G.IsBlandStep order π π') : G.IsPIStep π π' := by
  obtain ⟨u, v, himp, heq, _⟩ := h
  exact ⟨u, v, himp, heq⟩

/-- **Dantzig's pivot rule** (Algorithm 3): select an improving switch maximizing reduced cost
`G.reducedCost π u v`. -/
def MDP.IsDantzigStep (G : MDP VA VR) (π π' : Policy G) : Prop :=
  ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
    π' = G.applySwitch π u v h.mem_agentEdges ∧
      ∀ (u' : VA) (v' : VA ⊕ VR),
        G.IsImprovingSwitch π u' v' → G.reducedCost π u' v' ≤ G.reducedCost π u v

/-- Definitional equality for `MDP.IsDantzigStep`. -/
theorem MDP.isDantzigStep_def (G : MDP VA VR) (π π' : Policy G) :
    G.IsDantzigStep π π' =
      ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
        π' = G.applySwitch π u v h.mem_agentEdges ∧
          ∀ (u' : VA) (v' : VA ⊕ VR),
            G.IsImprovingSwitch π u' v' → G.reducedCost π u' v' ≤ G.reducedCost π u v := by
  rfl

/-- Unfolding equivalence for `MDP.IsDantzigStep`. -/
@[simp, grind =]
theorem MDP.isDantzigStep_iff (G : MDP VA VR) (π π' : Policy G) :
    G.IsDantzigStep π π' ↔
      ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
        π' = G.applySwitch π u v h.mem_agentEdges ∧
          ∀ (u' : VA) (v' : VA ⊕ VR),
            G.IsImprovingSwitch π u' v' → G.reducedCost π u' v' ≤ G.reducedCost π u v := by
  exact Iff.rfl

/-- Every `IsDantzigStep` is a valid `IsPIStep`. -/
theorem MDP.IsDantzigStep.isPIStep {G : MDP VA VR} {π π' : Policy G}
    (h : G.IsDantzigStep π π') : G.IsPIStep π π' := by
  obtain ⟨u, v, himp, heq, _⟩ := h
  exact ⟨u, v, himp, heq⟩

/-- **Largest Increase pivot rule** (Algorithm 4): select an improving switch maximizing the sum
of agent vertex values `∑ w : VA, G.policyValue π' (Sum.inl w)`. -/
def MDP.IsLargestIncreaseStep (G : MDP VA VR) (π π' : Policy G) : Prop :=
  ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
    π' = G.applySwitch π u v h.mem_agentEdges ∧
      ∀ (u' : VA) (v' : VA ⊕ VR) (h' : G.IsImprovingSwitch π u' v'),
        (∑ w : VA, G.policyValue (G.applySwitch π u' v' h'.mem_agentEdges) (Sum.inl w)) ≤
          ∑ w : VA, G.policyValue π' (Sum.inl w)

/-- Definitional equality for `MDP.IsLargestIncreaseStep`. -/
theorem MDP.isLargestIncreaseStep_def (G : MDP VA VR) (π π' : Policy G) :
    G.IsLargestIncreaseStep π π' =
      ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
        π' = G.applySwitch π u v h.mem_agentEdges ∧
          ∀ (u' : VA) (v' : VA ⊕ VR) (h' : G.IsImprovingSwitch π u' v'),
            (∑ w : VA, G.policyValue (G.applySwitch π u' v' h'.mem_agentEdges) (Sum.inl w)) ≤
              ∑ w : VA, G.policyValue π' (Sum.inl w) := by
  rfl

/-- Unfolding equivalence for `MDP.IsLargestIncreaseStep`. -/
@[simp, grind =]
theorem MDP.isLargestIncreaseStep_iff (G : MDP VA VR) (π π' : Policy G) :
    G.IsLargestIncreaseStep π π' ↔
      ∃ (u : VA) (v : VA ⊕ VR) (h : G.IsImprovingSwitch π u v),
        π' = G.applySwitch π u v h.mem_agentEdges ∧
          ∀ (u' : VA) (v' : VA ⊕ VR) (h' : G.IsImprovingSwitch π u' v'),
            (∑ w : VA, G.policyValue (G.applySwitch π u' v' h'.mem_agentEdges) (Sum.inl w)) ≤
              ∑ w : VA, G.policyValue π' (Sum.inl w) := by
  exact Iff.rfl

/-- Every `IsLargestIncreaseStep` is a valid `IsPIStep`. -/
theorem MDP.IsLargestIncreaseStep.isPIStep {G : MDP VA VR} {π π' : Policy G}
    (h : G.IsLargestIncreaseStep π π') : G.IsPIStep π π' := by
  obtain ⟨u, v, himp, heq, _⟩ := h
  exact ⟨u, v, himp, heq⟩

/-- **Combined pivot rule**: in each step, select a switch according to Bland's rule, Dantzig's
rule, or the Largest Increase rule. -/
def MDP.IsCombinedStep (G : MDP VA VR) (order : G.AgentEdge → ℕ) (π π' : Policy G) : Prop :=
  G.IsBlandStep order π π' ∨ G.IsDantzigStep π π' ∨ G.IsLargestIncreaseStep π π'

/-- Definitional equality for `MDP.IsCombinedStep`. -/
theorem MDP.isCombinedStep_def (G : MDP VA VR) (order : G.AgentEdge → ℕ) (π π' : Policy G) :
    G.IsCombinedStep order π π' =
      (G.IsBlandStep order π π' ∨ G.IsDantzigStep π π' ∨ G.IsLargestIncreaseStep π π') := by
  rfl

/-- Unfolding equivalence for `MDP.IsCombinedStep`. -/
@[simp, grind =]
theorem MDP.isCombinedStep_iff (G : MDP VA VR) (order : G.AgentEdge → ℕ) (π π' : Policy G) :
    G.IsCombinedStep order π π' ↔
      G.IsBlandStep order π π' ∨ G.IsDantzigStep π π' ∨ G.IsLargestIncreaseStep π π' := by
  exact Iff.rfl

/-- Every `IsCombinedStep` is a valid `IsPIStep`. -/
theorem MDP.IsCombinedStep.isPIStep {G : MDP VA VR} {order : G.AgentEdge → ℕ} {π π' : Policy G}
    (h : G.IsCombinedStep order π π') : G.IsPIStep π π' := by
  rcases h with h | h | h
  · exact h.isPIStep
  · exact h.isPIStep
  · exact h.isPIStep

/-- Whenever an improving switch exists, Bland's rule admits a valid next policy. -/
theorem MDP.exists_isBlandStep {G : MDP VA VR} (order : G.AgentEdge → ℕ) {π : Policy G}
    (hex : ∃ u v, G.IsImprovingSwitch π u v) :
    ∃ π' : Policy G, G.IsPIStep π π' ∧ G.IsBlandStep order π π' := by
  classical
  let S : Finset G.AgentEdge := Finset.univ.filter fun e ↦ G.IsImprovingSwitch π e.1.1 e.1.2
  have hS : S.Nonempty := by
    obtain ⟨u, v, himp⟩ := hex
    exact ⟨⟨(u, v), himp.mem_agentEdges⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp⟩⟩
  obtain ⟨e, heS, hmin⟩ := Finset.exists_min_image S order hS
  have himp : G.IsImprovingSwitch π e.1.1 e.1.2 := (Finset.mem_filter.mp heS).2
  refine ⟨G.applySwitch π e.1.1 e.1.2 himp.mem_agentEdges,
    (G.isPIStep_iff _ _).mpr ⟨e.1.1, e.1.2, himp, rfl⟩,
    (G.isBlandStep_iff _ _ _).mpr ⟨e.1.1, e.1.2, himp, rfl, fun u' v' h' ↦ ?_⟩⟩
  exact hmin ⟨(u', v'), h'.mem_agentEdges⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

/-- Whenever an improving switch exists, Dantzig's rule admits a valid next policy. -/
theorem MDP.exists_isDantzigStep {G : MDP VA VR} {π : Policy G}
    (hex : ∃ u v, G.IsImprovingSwitch π u v) :
    ∃ π' : Policy G, G.IsPIStep π π' ∧ G.IsDantzigStep π π' := by
  classical
  let S : Finset G.AgentEdge := Finset.univ.filter fun e ↦ G.IsImprovingSwitch π e.1.1 e.1.2
  have hS : S.Nonempty := by
    obtain ⟨u, v, himp⟩ := hex
    exact ⟨⟨(u, v), himp.mem_agentEdges⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp⟩⟩
  obtain ⟨e, heS, hmax⟩ := Finset.exists_max_image S (fun e ↦ G.reducedCost π e.1.1 e.1.2) hS
  have himp : G.IsImprovingSwitch π e.1.1 e.1.2 := (Finset.mem_filter.mp heS).2
  refine ⟨G.applySwitch π e.1.1 e.1.2 himp.mem_agentEdges,
    (G.isPIStep_iff _ _).mpr ⟨e.1.1, e.1.2, himp, rfl⟩,
    (G.isDantzigStep_iff _ _).mpr ⟨e.1.1, e.1.2, himp, rfl, fun u' v' h' ↦ ?_⟩⟩
  exact hmax ⟨(u', v'), h'.mem_agentEdges⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

/-- Whenever an improving switch exists, the Largest Increase rule admits a valid next policy. -/
theorem MDP.exists_isLargestIncreaseStep {G : MDP VA VR} {π : Policy G}
    (hex : ∃ u v, G.IsImprovingSwitch π u v) :
    ∃ π' : Policy G, G.IsPIStep π π' ∧ G.IsLargestIncreaseStep π π' := by
  classical
  let S : Finset G.AgentEdge := Finset.univ.filter fun e ↦ G.IsImprovingSwitch π e.1.1 e.1.2
  have hS : S.Nonempty := by
    obtain ⟨u, v, himp⟩ := hex
    exact ⟨⟨(u, v), himp.mem_agentEdges⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp⟩⟩
  obtain ⟨e, heS, hmax⟩ := Finset.exists_max_image S
    (fun e ↦ ∑ w : VA, G.policyValue (G.applySwitch π e.1.1 e.1.2 e.2) (Sum.inl w)) hS
  have himp : G.IsImprovingSwitch π e.1.1 e.1.2 := (Finset.mem_filter.mp heS).2
  refine ⟨G.applySwitch π e.1.1 e.1.2 himp.mem_agentEdges,
    (G.isPIStep_iff _ _).mpr ⟨e.1.1, e.1.2, himp, rfl⟩,
    (G.isLargestIncreaseStep_iff _ _).mpr ⟨e.1.1, e.1.2, himp, rfl, fun u' v' h' ↦ ?_⟩⟩
  exact hmax ⟨(u', v'), h'.mem_agentEdges⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)

end PivotRules

end Papers.arxiv_2309_14034
