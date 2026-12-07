module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, "Constant Approximation for
   Network Revenue Management with Markovian-Correlated Customer Arrivals", arXiv:2305.05829
   (v3), https://arxiv.org/abs/2305.05829v3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05829.AssortmentDP
public import Papers.arxiv_2305_05829.BidPricePolicy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Choice-Based Assortment Bid Price Policy and Competitive Ratio Guarantee

Formalization of the repaired assortment bid price computation, margin-nonnegative assortment
selection, assortment bid price control policy, lower and upper bounds, and `1 / (1 + L)`
competitive ratio guarantee (Section 6 and Appendix D of `arXiv:2305.05829v3`, standard Lean
axioms):

1. **Repaired assortment bid prices (`eqn:052202`, `eqn:050701`)**: `assortBidThreshold`,
   `assortSetMargin`, `PosMarginAssort`, `optAssortSet`, pruning-optimality
   `sum_phi_posPart_le_optAssortSet`, `assortBidPrice`, and `assortBidPrice_sum_eq`.
2. **Assortment bid price policy (`alg:assortBMP`, `eqn:050702`)**: `assortCapFilter`,
   `assortBidPricePolicy`.
3. **Lower bound (`lem:assortlowerbound`, `eqn:052906`–`eqn:053004`)**:
   `expectedReward_assortBidPricePolicy_ge`.
4. **Upper bound (`lem:assortupperbound`), competitive ratio (`thm:assortCR`), and witness**:
   `assortHatBeta`, `assortHatTheta`, `isAssortADPFeasible_hat`, `assortAdpObj_hat_le`,
   `assortAdpLPVal_le_one_add_maxResources_mul_bidPriceSum`,
   `one_add_maxResources_mul_assortBidPricePolicy_ge_optReward`,
   `assortBidPricePolicy_ge_inv_one_add_maxResources_mul_optReward`, and
   `exists_nondegenerate_assort_cr_witness`.

## Formalization Notes

See `README.md#formalization-notes`: `eqn:052202` is repaired with the indicator
`1_{j ∈ \hat{A}_t(s)}`, and `eqn:050701` is repaired by pruning negative-margin products via
`PosMarginAssort` (`0 ≤ r_j - τ^t_j(s)`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_05829

/-! ### 1. Repaired Assortment Bid Prices (`eqn:052202`) and Optimal Assortment (`eqn:050701`) -/

section AssortBidPrices

variable {S : Type*} (inst : AssortInstance S)

private noncomputable def assortThreshOf [Fintype S] (t : ℕ)
    (nextν : Fin (inst.n + 1) → S → ℝ) (j : Fin (inst.n + 1)) (s : S) : ℝ :=
  ∑ s' : S, (inst.trans t s s').toReal *
    ∑ i ∈ assortReqSet inst j, (1 / inst.C i) * ∑ j' ∈ assortProdSet inst i, nextν j' s'

private lemma assortThreshOf_zero [Fintype S] (t : ℕ)
    (nextν : Fin (inst.n + 1) → S → ℝ) (s : S) :
    assortThreshOf inst t nextν 0 s = 0 := by
  have h0 : assortReqSet inst 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
    Bool.false_ne_true <| by rwa [mem_assortReqSet_iff, inst.ha0 i] at hi
  simp [assortThreshOf, h0]

private noncomputable def assortSetMarginOf (thresh : Fin (inst.n + 1) → S → ℝ)
    (s : S) (A : Finset (Fin (inst.n + 1))) : ℝ :=
  ∑ j ∈ A, inst.phi A s j * (inst.r j - thresh j s)

private def PosMarginAssortOf (thresh : Fin (inst.n + 1) → S → ℝ)
    (s : S) (A : Finset (Fin (inst.n + 1))) : Prop :=
  A ∈ inst.feasible ∧ ∀ j ∈ A, 0 ≤ inst.r j - thresh j s

private lemma posMarginAssortOf_null {thresh : Fin (inst.n + 1) → S → ℝ} {s : S}
    (h0 : thresh 0 s = 0) : PosMarginAssortOf inst thresh s {0} :=
  ⟨inst.feasible_null, fun j hj ↦ by rw [Finset.mem_singleton.mp hj, inst.hr0, h0, sub_zero]⟩

private noncomputable def optAssortSetOf (thresh : Fin (inst.n + 1) → S → ℝ) (s : S) :
    Finset (Fin (inst.n + 1)) := by
  classical
  let cands := Finset.univ.filter (PosMarginAssortOf inst thresh s)
  exact if hne : cands.Nonempty then
    Classical.choose (Finset.exists_max_image cands (assortSetMarginOf inst thresh s) hne)
  else {0}

private lemma optAssortSetOf_mem {thresh : Fin (inst.n + 1) → S → ℝ} {s : S}
    (h0 : thresh 0 s = 0) :
    PosMarginAssortOf inst thresh s (optAssortSetOf inst thresh s) := by
  classical
  let cands := Finset.univ.filter (PosMarginAssortOf inst thresh s)
  have hne : cands.Nonempty := ⟨{0}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, posMarginAssortOf_null inst h0⟩⟩
  rw [optAssortSetOf]; split_ifs with h
  · exact (Finset.mem_filter.mp (Classical.choose_spec
      (Finset.exists_max_image cands (assortSetMarginOf inst thresh s) hne)).1).2
  · exact False.elim (h hne)

private lemma optAssortSetOf_max {thresh : Fin (inst.n + 1) → S → ℝ} {s : S}
    {A : Finset (Fin (inst.n + 1))} (hA : PosMarginAssortOf inst thresh s A) :
    assortSetMarginOf inst thresh s A ≤
      assortSetMarginOf inst thresh s (optAssortSetOf inst thresh s) := by
  classical
  let cands := Finset.univ.filter (PosMarginAssortOf inst thresh s)
  have hne : cands.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩⟩
  rw [optAssortSetOf]; split_ifs with h
  · exact (Classical.choose_spec (Finset.exists_max_image cands
      (assortSetMarginOf inst thresh s) hne)).2 A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
  · exact False.elim (h hne)

private lemma sum_phi_posPart_le_optAssortSetOf {thresh : Fin (inst.n + 1) → S → ℝ} {s : S}
    (h0 : thresh 0 s = 0) {A : Finset (Fin (inst.n + 1))} (hA : A ∈ inst.feasible) :
    ∑ j ∈ A, inst.phi A s j * posPart (inst.r j - thresh j s) ≤
      assortSetMarginOf inst thresh s (optAssortSetOf inst thresh s) := by
  classical
  let B := A.filter fun j ↦ 0 ≤ inst.r j - thresh j s
  have hBA : B ⊆ A := Finset.filter_subset _ A
  have h0B : (0 : Fin (inst.n + 1)) ∈ B := Finset.mem_filter.mpr
    ⟨inst.mem_null_of_feasible A hA, by rw [inst.hr0, h0, sub_zero]⟩
  have hBpos : PosMarginAssortOf inst thresh s B :=
    ⟨inst.feasible_subset hA h0B hBA, fun _ hj ↦ (Finset.mem_filter.mp hj).2⟩
  have hsplit : (∑ j ∈ A, inst.phi A s j * posPart (inst.r j - thresh j s)) =
      ∑ j ∈ B, inst.phi A s j * (inst.r j - thresh j s) := by
    rw [← Finset.sum_subset hBA fun j hjA hjB ↦ ?_]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [posPart_apply, max_eq_left (Finset.mem_filter.mp hj).2]
    · have hneg : inst.r j - thresh j s ≤ 0 := le_of_not_ge fun h ↦
        hjB (Finset.mem_filter.mpr ⟨hjA, h⟩)
      rw [posPart_apply, max_eq_right hneg, mul_zero]
  have hmono : (∑ j ∈ B, inst.phi A s j * (inst.r j - thresh j s)) ≤
      assortSetMarginOf inst thresh s B := Finset.sum_le_sum fun j hjB ↦
    mul_le_mul_of_nonneg_right (phi_antitone_subset inst hA h0B hBA hjB)
      (Finset.mem_filter.mp hjB).2
  exact hsplit ▸ hmono.trans (optAssortSetOf_max inst hBpos)

variable [Fintype S]

/-- Repaired backward assortment bid prices `ν^t_j(s)` (`eqn:052202` with indicator
`1_{j ∈ \hat{A}_t(s)}` and repaired margin-nonnegative optimal assortment selection), vanishing
for `t ≥ T`. -/
noncomputable def assortBidPrice (k : ℕ) (j : Fin (inst.n + 1)) (s : S) : ℝ :=
  if k < inst.T then
    let nextν := fun j' s' ↦ assortBidPrice (k + 1) j' s'
    let thresh := assortThreshOf inst k nextν
    let Ahat := optAssortSetOf inst thresh s
    (∑ s' : S, (inst.trans k s s').toReal * nextν j s') +
      if j ∈ Ahat then inst.phi Ahat s j * posPart (inst.r j - thresh j s) else 0
  else 0
termination_by inst.T - k

/-- Assortment opportunity-cost threshold `τ^t_j(s)` at period `t`, product `j`, state `s`. -/
noncomputable def assortBidThreshold (t : ℕ) (j : Fin (inst.n + 1)) (s : S) : ℝ :=
  assortThreshOf inst t (assortBidPrice inst (t + 1)) j s

lemma assortBidThreshold_def (t : ℕ) (j : Fin (inst.n + 1)) (s : S) :
    assortBidThreshold inst t j s =
      ∑ s' : S, (inst.trans t s s').toReal *
        ∑ i ∈ assortReqSet inst j, (1 / inst.C i) *
          ∑ j' ∈ assortProdSet inst i, assortBidPrice inst (t + 1) j' s' := by rfl

@[simp, grind =] lemma assortBidThreshold_apply (t : ℕ) (j : Fin (inst.n + 1)) (s : S) :
    assortBidThreshold inst t j s =
      ∑ s' : S, (inst.trans t s s').toReal *
        ∑ i ∈ assortReqSet inst j, (inst.C i)⁻¹ *
          ∑ j' ∈ assortProdSet inst i, assortBidPrice inst (t + 1) j' s' := by
  simp only [assortBidThreshold_def, one_div]

lemma assortBidThreshold_zero_prod (t : ℕ) (s : S) :
    assortBidThreshold inst t 0 s = 0 :=
  assortThreshOf_zero inst t (assortBidPrice inst (t + 1)) s

/-- Expected margin `∑_{j ∈ A} φ_j(A, s) (r_j - τ^t_j(s))` of offering assortment `A`. -/
noncomputable def assortSetMargin (t : ℕ) (s : S) (A : Finset (Fin (inst.n + 1))) : ℝ :=
  assortSetMarginOf inst (assortBidThreshold inst t) s A

lemma assortSetMargin_def (t : ℕ) (s : S) (A : Finset (Fin (inst.n + 1))) :
    assortSetMargin inst t s A =
      ∑ j ∈ A, inst.phi A s j * (inst.r j - assortBidThreshold inst t j s) := by rfl

lemma assortSetMargin_zero (t : ℕ) (s : S) : assortSetMargin inst t s {0} = 0 := by
  rw [assortSetMargin_def, Finset.sum_singleton, inst.hr0,
    assortBidThreshold_zero_prod, sub_zero, mul_zero]

/-- Margin-nonnegative feasible assortments (`eqn:050701` repaired). -/
def PosMarginAssort (t : ℕ) (s : S) (A : Finset (Fin (inst.n + 1))) : Prop :=
  PosMarginAssortOf inst (assortBidThreshold inst t) s A

lemma posMarginAssort_iff {t : ℕ} {s : S} {A : Finset (Fin (inst.n + 1))} :
    PosMarginAssort inst t s A ↔
      A ∈ inst.feasible ∧ ∀ j ∈ A, 0 ≤ inst.r j - assortBidThreshold inst t j s := by rfl

lemma posMarginAssort_null (t : ℕ) (s : S) : PosMarginAssort inst t s {0} :=
  posMarginAssortOf_null inst (assortBidThreshold_zero_prod inst t s)

/-- Repaired optimal assortment `\hat{A}_t(s)` (`eqn:050701`), maximizing `assortSetMargin` over
`PosMarginAssort inst t s`. -/
noncomputable def optAssortSet (t : ℕ) (s : S) : Finset (Fin (inst.n + 1)) :=
  optAssortSetOf inst (assortBidThreshold inst t) s

lemma optAssortSet_posMargin (t : ℕ) (s : S) :
    PosMarginAssort inst t s (optAssortSet inst t s) :=
  optAssortSetOf_mem inst (assortBidThreshold_zero_prod inst t s)

lemma optAssortSet_feasible (t : ℕ) (s : S) : optAssortSet inst t s ∈ inst.feasible :=
  (posMarginAssort_iff inst).mp (optAssortSet_posMargin inst t s) |>.1

lemma optAssortSet_margin_nonneg (t : ℕ) (s : S) {j : Fin (inst.n + 1)}
    (hj : j ∈ optAssortSet inst t s) :
    0 ≤ inst.r j - assortBidThreshold inst t j s :=
  (posMarginAssort_iff inst).mp (optAssortSet_posMargin inst t s) |>.2 j hj

lemma optAssortSet_le {t : ℕ} {s : S} {A : Finset (Fin (inst.n + 1))}
    (hA : PosMarginAssort inst t s A) :
    assortSetMargin inst t s A ≤ assortSetMargin inst t s (optAssortSet inst t s) :=
  optAssortSetOf_max inst hA

/-- **Pruning-optimality theorem**: for every feasible assortment `A ∈ ℱ`, pruning negative-margin
products and applying substitutability (`phi_antitone_subset`) bounds the positive-part sum by
`assortSetMargin inst t s (optAssortSet inst t s)`. -/
theorem sum_phi_posPart_le_optAssortSet (t : ℕ) (s : S) {A : Finset (Fin (inst.n + 1))}
    (hA : A ∈ inst.feasible) :
    ∑ j ∈ A, inst.phi A s j * posPart (inst.r j - assortBidThreshold inst t j s) ≤
      assortSetMargin inst t s (optAssortSet inst t s) :=
  sum_phi_posPart_le_optAssortSetOf inst (assortBidThreshold_zero_prod inst t s) hA

lemma assortSetMargin_optAssortSet_eq_sum_posPart (t : ℕ) (s : S) :
    assortSetMargin inst t s (optAssortSet inst t s) =
      ∑ j ∈ optAssortSet inst t s,
        inst.phi (optAssortSet inst t s) s j *
          posPart (inst.r j - assortBidThreshold inst t j s) :=
  Finset.sum_congr rfl fun j hj ↦ by
    rw [posPart_apply, max_eq_left (optAssortSet_margin_nonneg inst t s hj)]

lemma assortBidPrice_of_le {k : ℕ} (hk : inst.T ≤ k) (j : Fin (inst.n + 1)) (s : S) :
    assortBidPrice inst k j s = 0 := by
  rw [assortBidPrice]; exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (not_le_of_gt hlt hk)

lemma assortBidPrice_step {k : ℕ} (hk : k < inst.T) (j : Fin (inst.n + 1)) (s : S) :
    assortBidPrice inst k j s =
      (∑ s' : S, (inst.trans k s s').toReal * assortBidPrice inst (k + 1) j s') +
        if j ∈ optAssortSet inst k s then
          inst.phi (optAssortSet inst k s) s j *
            posPart (inst.r j - assortBidThreshold inst k j s)
        else 0 := by
  conv_lhs => rw [assortBidPrice]
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hk)

lemma assortBidPrice_nonneg (k : ℕ) (j : Fin (inst.n + 1)) (s : S) :
    0 ≤ assortBidPrice inst k j s := by
  induction d : inst.T - k generalizing k j s with
  | zero => rw [assortBidPrice_of_le inst (Nat.sub_eq_zero_iff_le.mp d)]
  | succ m ih =>
    have hk : k < inst.T := by omega
    rw [assortBidPrice_step inst hk]
    refine add_nonneg (Finset.sum_nonneg fun s' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (ih (k + 1) j s' (by omega))) ?_
    split_ifs <;> [exact mul_nonneg (inst.phi_nonneg _ _ _) (posPart_nonneg _); exact le_rfl]

lemma assortBidPrice_zero_prod (k : ℕ) (s : S) : assortBidPrice inst k 0 s = 0 := by
  induction d : inst.T - k generalizing k s with
  | zero => rw [assortBidPrice_of_le inst (Nat.sub_eq_zero_iff_le.mp d)]
  | succ m ih =>
    have hk : k < inst.T := by omega
    rw [assortBidPrice_step inst hk,
      Finset.sum_eq_zero fun s' _ ↦ by rw [ih (k + 1) s' (by omega), mul_zero], zero_add]
    have hpp : posPart (inst.r 0 - assortBidThreshold inst k 0 s) = 0 := by
      rw [inst.hr0, assortBidThreshold_zero_prod, sub_zero, posPart_apply, max_self]
    split_ifs <;> [rw [hpp, mul_zero]; rfl]

lemma sum_trans_assortBidPrice_le (k : ℕ) (j : Fin (inst.n + 1)) (s : S) :
    ∑ s' : S, (inst.trans k s s').toReal * assortBidPrice inst (k + 1) j s' ≤
      assortBidPrice inst k j s := by
  by_cases hk : k < inst.T
  · rw [assortBidPrice_step inst hk]
    refine le_add_of_nonneg_right ?_
    split_ifs <;> [exact mul_nonneg (inst.phi_nonneg _ _ _) (posPart_nonneg _); exact le_rfl]
  · have hle : inst.T ≤ k := not_lt.mp hk
    rw [assortBidPrice_of_le inst hle]
    exact le_of_eq <| Finset.sum_eq_zero fun s' _ ↦ by
      rw [assortBidPrice_of_le inst (hle.trans (Nat.le_succ k)) j s', mul_zero]

private lemma assortBidPrice_sum_Ico_eq (k : ℕ) (hk : k ≤ inst.T) :
    ∑ s : S, marginalProb (toNRMInstance inst) k s *
        ∑ j : Fin (inst.n + 1), assortBidPrice inst k j s =
      ∑ t ∈ Finset.Ico k inst.T, ∑ s : S, marginalProb (toNRMInstance inst) t s *
        ∑ j ∈ optAssortSet inst t s,
          inst.phi (optAssortSet inst t s) s j *
            posPart (inst.r j - assortBidThreshold inst t j s) := by
  classical
  induction d : inst.T - k generalizing k with
  | zero =>
    obtain rfl : k = inst.T := le_antisymm hk (Nat.sub_eq_zero_iff_le.mp d)
    simp [assortBidPrice_of_le inst le_rfl]
  | succ m ih =>
    have hklt : k < inst.T := by omega
    have hsplit : ∀ s : S, (∑ j : Fin (inst.n + 1), assortBidPrice inst k j s) =
        (∑ j : Fin (inst.n + 1), ∑ s' : S,
          (inst.trans k s s').toReal * assortBidPrice inst (k + 1) j s') +
        ∑ j ∈ optAssortSet inst k s, inst.phi (optAssortSet inst k s) s j *
          posPart (inst.r j - assortBidThreshold inst k j s) := fun s ↦ by
      simp_rw [assortBidPrice_step inst hklt, Finset.sum_add_distrib]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hstep : (∑ s : S, marginalProb (toNRMInstance inst) k s *
          ∑ j : Fin (inst.n + 1), assortBidPrice inst k j s) =
        (∑ s' : S, marginalProb (toNRMInstance inst) (k + 1) s' *
          ∑ j : Fin (inst.n + 1), assortBidPrice inst (k + 1) j s') +
        ∑ s : S, marginalProb (toNRMInstance inst) k s *
          ∑ j ∈ optAssortSet inst k s, inst.phi (optAssortSet inst k s) s j *
            posPart (inst.r j - assortBidThreshold inst k j s) := by
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]; congr 1
      calc
        ∑ s : S, marginalProb (toNRMInstance inst) k s * ∑ j : Fin (inst.n + 1), ∑ s' : S,
            (inst.trans k s s').toReal * assortBidPrice inst (k + 1) j s'
          = ∑ s : S, ∑ s' : S, marginalProb (toNRMInstance inst) k s * (inst.trans k s s').toReal *
              ∑ j : Fin (inst.n + 1), assortBidPrice inst (k + 1) j s' :=
            Finset.sum_congr rfl fun s _ ↦ by
              rw [Finset.sum_comm, Finset.mul_sum]
              exact Finset.sum_congr rfl fun s' _ ↦ by rw [← Finset.mul_sum]; ring
        _ = ∑ s' : S, marginalProb (toNRMInstance inst) (k + 1) s' *
              ∑ j : Fin (inst.n + 1), assortBidPrice inst (k + 1) j s' := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
            have htr : inst.trans = (toNRMInstance inst).trans := rfl
            rw [← Finset.sum_mul, htr, ← marginalProb_succ]
    rw [hstep, ih (k + 1) hklt (by omega), Finset.sum_eq_sum_Ico_succ_bot hklt]; ring

/-- Marginal-probability identity (`eqn:053004`) relating period-`0` assortment bid prices to
total expected excess reward over `\hat{A}_t(s)`. -/
theorem assortBidPrice_sum_eq :
    ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin (inst.n + 1), assortBidPrice inst 0 j s =
      ∑ t : Fin inst.T, ∑ s : S, marginalProb (toNRMInstance inst) t.1 s *
        ∑ j ∈ optAssortSet inst t.1 s, inst.phi (optAssortSet inst t.1 s) s j *
          posPart (inst.r j - assortBidThreshold inst t.1 j s) := by
  have h0 := assortBidPrice_sum_Ico_eq inst 0 (Nat.zero_le inst.T)
  simp_rw [show ∀ s : S, marginalProb (toNRMInstance inst) 0 s = (inst.initDist s).toReal from
    fun s ↦ by rw [marginalProb_zero]; rfl] at h0
  rw [h0, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]

end AssortBidPrices

/-! ### 2. Assortment Bid Price Control Policy (`alg:assortBMP`, `eqn:050702`) -/

section AssortPolicyDef

variable {S : Type*} (inst : AssortInstance S)

/-- Capacity-filtered assortment `A_t(c) = {j ∈ A : c ≥ a_j}` (`eqn:050702`). -/
noncomputable def assortCapFilter (c : Fin inst.m → ℝ)
    (A : Finset (Fin (inst.n + 1))) : Finset (Fin (inst.n + 1)) := by
  classical exact A.filter fun j ↦ assortCanServe inst c j

lemma assortCapFilter_def (c : Fin inst.m → ℝ) (A : Finset (Fin (inst.n + 1))) :
    assortCapFilter inst c A =
      @Finset.filter _ (fun j ↦ assortCanServe inst c j) (Classical.decPred _) A := by
  classical rw [assortCapFilter]

@[simp, grind =] lemma mem_assortCapFilter_iff {c : Fin inst.m → ℝ}
    {A : Finset (Fin (inst.n + 1))} {j : Fin (inst.n + 1)} :
    j ∈ assortCapFilter inst c A ↔ j ∈ A ∧ assortCanServe inst c j := by
  classical simp [assortCapFilter_def]

lemma assortCapFilter_subset (c : Fin inst.m → ℝ) (A : Finset (Fin (inst.n + 1))) :
    assortCapFilter inst c A ⊆ A := by
  classical rw [assortCapFilter_def]; exact Finset.filter_subset _ A

lemma zero_mem_assortCapFilter {c : Fin inst.m → ℝ} {A : Finset (Fin (inst.n + 1))}
    (hA : A ∈ inst.feasible) (hc : ∀ i, 0 ≤ c i) :
    (0 : Fin (inst.n + 1)) ∈ assortCapFilter inst c A :=
  (mem_assortCapFilter_iff inst).mpr ⟨inst.mem_null_of_feasible A hA,
    (assortCanServe_zero inst).mpr hc⟩

lemma assortFeasibleCap_assortCapFilter {c : Fin inst.m → ℝ} {A : Finset (Fin (inst.n + 1))}
    (hA : A ∈ inst.feasible) (hc : ∀ i, 0 ≤ c i) :
    assortFeasibleCap inst c (assortCapFilter inst c A) :=
  (assortFeasibleCap_iff inst).mpr
    ⟨inst.feasible_subset hA (zero_mem_assortCapFilter inst hA hc)
      (assortCapFilter_subset inst c A),
     fun _ hj ↦ ((mem_assortCapFilter_iff inst).mp hj).2⟩

/-- Assortment bid price control policy (`alg:assortBMP`, `eqn:050702`): offers
`A_t(s_t, c_t) = {j ∈ \hat{A}_t(s_t) : c_t ≥ a_j}`. -/
noncomputable def assortBidPricePolicy [Fintype S] : AssortOnlinePolicy inst where
  assort t h d :=
    assortCapFilter inst (assortRemCap inst d) (optAssortSet inst t (h (Fin.last t)))
  assort_feasible t _ h _ hc :=
    assortFeasibleCap_assortCapFilter inst (optAssortSet_feasible inst t (h (Fin.last t))) hc

lemma assortBidPricePolicy_assort [Fintype S] (t : ℕ) (h : Fin (t + 1) → S)
    (d : Fin t → Fin (inst.n + 1)) :
    (assortBidPricePolicy inst).assort t h d =
      assortCapFilter inst (assortRemCap inst d) (optAssortSet inst t (h (Fin.last t))) := by
  rfl

end AssortPolicyDef

/-! ### 3. Lower Bound (`lem:assortlowerbound`, `eqn:052906`–`eqn:053004`) -/

section AssortLowerBound

variable {S : Type*} (inst : AssortInstance S)

private abbrev AssortTraj (S : Type*) (n k : ℕ) := (Fin k → S) × (Fin k → Fin (n + 1))

private noncomputable def pexp {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑ x : α, (μ x).toReal * f x

private lemma pexp_congr {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ x, f x = g x) : pexp μ f = pexp μ g :=
  Finset.sum_congr rfl fun x _ ↦ congr_arg _ (h x)

private lemma pexp_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    pexp (p.bind q) f = pexp p (fun a ↦ pexp (q a) f) := by
  simp only [pexp, PMF.bind_apply, tsum_fintype]
  simp_rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _), ENNReal.toReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma pexp_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) : pexp (p.map g) f = pexp p (fun a ↦ f (g a)) := by
  classical rw [← PMF.bind_pure_comp, pexp_bind]
  refine pexp_congr p fun a ↦ ?_
  simp only [pexp, Function.comp_apply, PMF.pure_apply]
  exact (Finset.sum_eq_single (g a) (fun x _ hx ↦ by simp [hx])
    fun hm ↦ False.elim (hm (Finset.mem_univ _))).trans (by simp)

private lemma pexp_add {α : Type*} [Fintype α] (μ : PMF α) (f g : α → ℝ) :
    pexp μ (fun x ↦ f x + g x) = pexp μ f + pexp μ g := by
  simp_rw [pexp, mul_add, Finset.sum_add_distrib]

private lemma pexp_const {α : Type*} [Fintype α] (μ : PMF α) (c : ℝ) :
    pexp μ (fun _ ↦ c) = c := by rw [pexp, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

private lemma pexp_eq_const {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ} {c : ℝ}
    (h : ∀ x, f x = c) : pexp μ f = c := (pexp_congr μ h).trans (pexp_const μ c)

private lemma pexp_le {α : Type*} [Fintype α] (μ : PMF α) {f g : α → ℝ}
    (h : ∀ x ∈ μ.support, f x ≤ g x) : pexp μ f ≤ pexp μ g :=
  Finset.sum_le_sum fun x _ ↦ if hx : μ x = 0 then by
    rw [hx, ENNReal.toReal_zero, zero_mul, zero_mul]
  else mul_le_mul_of_nonneg_left (h x ((PMF.mem_support_iff _ _).mpr hx)) ENNReal.toReal_nonneg

private lemma sum_choicePMF_mul {A : Finset (Fin (inst.n + 1))} (hA : A ∈ inst.feasible) (s : S)
    (f : Fin (inst.n + 1) → ℝ) :
    ∑ j : Fin (inst.n + 1), (choicePMF inst A hA s j).toReal * f j =
      ∑ j ∈ A, inst.phi A s j * f j := by
  simp_rw [choicePMF_apply]; symm
  exact Finset.sum_subset (Finset.subset_univ A) fun j _ hjA ↦ by
    rw [inst.phi_eq_zero_of_not_mem A s j hjA, zero_mul]

private noncomputable def indEq {α : Type*} (x y : α) : ℝ := by
  classical exact if x = y then 1 else 0

private lemma indEq_self {α : Type*} (x : α) : indEq x x = 1 := by classical simp [indEq]

private lemma indEq_of_ne {α : Type*} {x y : α} (h : x ≠ y) : indEq x y = 0 := by
  classical simp [indEq, h]

private lemma sum_indEq_mul_right {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ x : α, indEq a x * f x = f a :=
  (Finset.sum_eq_single a (fun x _ hx ↦ by rw [indEq_of_ne hx.symm, zero_mul])
    fun hm ↦ False.elim (hm (Finset.mem_univ _))).trans (by rw [indEq_self, one_mul])

private lemma sum_mul_indEq_left {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    ∑ x : α, f x * indEq x a = f a :=
  (Finset.sum_eq_single a (fun x _ hx ↦ by rw [indEq_of_ne hx, mul_zero])
    fun hm ↦ False.elim (hm (Finset.mem_univ _))).trans (by rw [indEq_self, mul_one])

private noncomputable def indCanServe (c : Fin inst.m → ℝ) (j : Fin (inst.n + 1)) : ℝ := by
  classical exact if assortCanServe inst c j then 1 else 0

private lemma indCanServe_of_pos {c : Fin inst.m → ℝ} {j : Fin (inst.n + 1)}
    (h : assortCanServe inst c j) : indCanServe inst c j = 1 := by
  classical rw [indCanServe, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]

private lemma indCanServe_of_neg {c : Fin inst.m → ℝ} {j : Fin (inst.n + 1)}
    (h : ¬ assortCanServe inst c j) : indCanServe inst c j = 0 := by
  classical rw [indCanServe, ite_eq_right_iff.mpr fun hy ↦ False.elim (h hy)]

private noncomputable def indCapExh (i : Fin inst.m) (b : ℝ) : ℝ := by
  classical exact if inst.C i ≤ b then 1 else 0

private lemma indCapExh_of_le {i : Fin inst.m} {b : ℝ} (h : inst.C i ≤ b) :
    indCapExh inst i b = 1 := by classical simp [indCapExh, h]

private lemma indCapExh_nonneg (i : Fin inst.m) (b : ℝ) : 0 ≤ indCapExh inst i b := by
  classical rw [indCapExh]; split_ifs <;> norm_num

private noncomputable def assortTermW [Fintype S] (t' : ℕ) (s'' : S) (j' : Fin (inst.n + 1)) : ℝ :=
  inst.phi (optAssortSet inst t' s'') s'' j' *
    posPart (inst.r j' - assortBidThreshold inst t' j' s'')

private lemma assortTermW_nonneg [Fintype S] (t' : ℕ) (s'' : S) (j' : Fin (inst.n + 1)) :
    0 ≤ assortTermW inst t' s'' j' :=
  mul_nonneg (inst.phi_nonneg _ _ _) (posPart_nonneg _)

private def prefixState {m k : ℕ} (hk : k ≤ m) (h : Fin m → S) : Fin k → S :=
  fun u ↦ h (Fin.castLE hk u)

private def prefixChoice {m k : ℕ} (hk : k ≤ m) (x : Fin m → Fin (inst.n + 1)) :
    Fin k → Fin (inst.n + 1) :=
  fun u ↦ x (Fin.castLE hk u)

private lemma prefixState_snoc {m k : ℕ} (hk : k ≤ m) (h : Fin m → S) (s' : S) :
    prefixState (Nat.le_succ_of_le hk) (Fin.snoc (α := fun _ ↦ S) h s') = prefixState hk h :=
  funext fun u ↦ @Fin.snoc_castSucc _ (fun _ ↦ S) s' h (Fin.castLE hk u)

private lemma prefixChoice_snoc {m k : ℕ} (hk : k ≤ m) (x : Fin m → Fin (inst.n + 1))
    (j' : Fin (inst.n + 1)) : prefixChoice inst (Nat.le_succ_of_le hk)
      (Fin.snoc (α := fun _ ↦ Fin (inst.n + 1)) x j') = prefixChoice inst hk x :=
  funext fun u ↦ @Fin.snoc_castSucc _ (fun _ ↦ Fin (inst.n + 1)) j' x (Fin.castLE hk u)

private lemma pexp_prefix_one [Fintype S] (π : AssortOnlinePolicy inst)
    (f : AssortTraj S inst.n 1 → ℝ) :
    pexp (assortPrefixPolicyJointPMF inst π 1) f =
      pexp inst.initDist fun s₀ ↦
        pexp (assortPolicyChoicePMF inst π 0 (fun _ ↦ s₀) Fin.elim0) fun j₀ ↦
          f ((fun _ ↦ s₀), (fun _ ↦ j₀)) := by
  rw [assortPrefixPolicyJointPMF_one, pexp_bind]; exact pexp_congr _ fun s₀ ↦ pexp_map _ _ _

private lemma pexp_prefix_succ_succ [Fintype S] (π : AssortOnlinePolicy inst) (k : ℕ)
    (f : AssortTraj S inst.n (k + 2) → ℝ) :
    pexp (assortPrefixPolicyJointPMF inst π (k + 2)) f =
      pexp (assortPrefixPolicyJointPMF inst π (k + 1)) fun p ↦
        pexp (inst.trans k (p.1 (Fin.last k))) fun s' ↦
          pexp (assortPolicyChoicePMF inst π (k + 1) (Fin.snoc p.1 s') p.2) fun j' ↦
            f (Fin.snoc p.1 s', Fin.snoc p.2 j') := by
  rw [assortPrefixPolicyJointPMF_succ_succ, pexp_bind]; refine pexp_congr _ ?_
  rintro ⟨h, d⟩; dsimp only; rw [pexp_bind]; exact pexp_congr _ fun s' ↦ pexp_map _ _ _

private lemma assortPrefixPolicyJointPMF_map_step (π : AssortOnlinePolicy inst) (m : ℕ) :
    (assortPrefixPolicyJointPMF inst π (m + 1)).map
        (fun p ↦ (prefixState (Nat.le_succ m) p.1, prefixChoice inst (Nat.le_succ m) p.2)) =
      assortPrefixPolicyJointPMF inst π m := by
  cases m with
  | zero =>
    rw [assortPrefixPolicyJointPMF_one, assortPrefixPolicyJointPMF_zero, PMF.map_bind]
    simp_rw [show ∀ s₀ : S, ((assortPolicyChoicePMF inst π 0 (fun _ ↦ s₀) Fin.elim0).map
          fun j₀ ↦ ((fun _ : Fin 1 ↦ s₀), (fun _ : Fin 1 ↦ j₀))).map
        (fun p ↦ (prefixState (Nat.le_succ 0) p.1, prefixChoice inst (Nat.le_succ 0) p.2)) =
        PMF.pure (Fin.elim0, Fin.elim0) from fun s₀ ↦ by
      rw [PMF.map_comp, show (fun p : AssortTraj S inst.n 1 ↦ (prefixState (Nat.le_succ 0) p.1,
          prefixChoice inst (Nat.le_succ 0) p.2)) ∘ (fun j₀ ↦ ((fun _ : Fin 1 ↦ s₀),
          (fun _ : Fin 1 ↦ j₀))) = Function.const _ (Fin.elim0, Fin.elim0) from funext fun _ ↦
        Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i), PMF.map_const],
      PMF.bind_const]
  | succ k =>
    rw [assortPrefixPolicyJointPMF_succ_succ, PMF.map_bind]
    simp_rw [show ∀ p : AssortTraj S inst.n (k + 1),
        ((inst.trans k (p.1 (Fin.last k))).bind fun s' ↦
          (assortPolicyChoicePMF inst π (k + 1) (Fin.snoc p.1 s') p.2).map
            fun j' ↦ (Fin.snoc p.1 s', Fin.snoc p.2 j')).map
          (fun q : AssortTraj S inst.n (k + 2) ↦ (prefixState (Nat.le_succ (k + 1)) q.1,
            prefixChoice inst (Nat.le_succ (k + 1)) q.2)) = PMF.pure p from fun ⟨h, d⟩ ↦ by
      rw [PMF.map_bind]
      simp_rw [show ∀ s' : S, ((assortPolicyChoicePMF inst π (k + 1) (Fin.snoc h s') d).map
              fun j' ↦ (Fin.snoc h s', Fin.snoc d j')).map
            (fun q : AssortTraj S inst.n (k + 2) ↦ (prefixState (Nat.le_succ (k + 1)) q.1,
              prefixChoice inst (Nat.le_succ (k + 1)) q.2)) = PMF.pure (h, d) from fun s' ↦ by
        rw [PMF.map_comp, show (fun q : AssortTraj S inst.n (k + 2) ↦
            (prefixState (Nat.le_succ (k + 1)) q.1, prefixChoice inst (Nat.le_succ (k + 1)) q.2)) ∘
            (fun j' ↦ (Fin.snoc h s', Fin.snoc d j')) = Function.const _ (h, d) from
          funext fun j' ↦ Prod.ext (prefixState_snoc (le_refl _) h s')
            (prefixChoice_snoc inst (le_refl _) d j'), PMF.map_const], PMF.bind_const],
      PMF.bind_pure]

private lemma assortPrefixPolicyJointPMF_map_prefix (π : AssortOnlinePolicy inst) :
    ∀ {m k : ℕ} (hk : k ≤ m),
      (assortPrefixPolicyJointPMF inst π m).map
          (fun p ↦ (prefixState hk p.1, prefixChoice inst hk p.2)) =
        assortPrefixPolicyJointPMF inst π k := by
  intro m; induction m with
  | zero =>
    intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk
    rw [show (fun p : AssortTraj S inst.n 0 ↦
        (prefixState (le_refl 0) p.1, prefixChoice inst (le_refl 0) p.2)) = id from funext fun _ ↦
      Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i), PMF.map_id]
  | succ m ih =>
    intro k hk; rcases Nat.eq_or_lt_of_le hk with rfl | hklt
    · exact PMF.map_id _
    · exact (PMF.map_comp _ _ _).symm.trans <|
        (congrArg _ (assortPrefixPolicyJointPMF_map_step inst π m)).trans
          (ih (Nat.lt_succ_iff.mp hklt))

private lemma assortPolicyJointPMF_map_prefix (π : AssortOnlinePolicy inst)
    {k : ℕ} (hk : k ≤ inst.T) :
    (assortPolicyJointPMF inst π).map
        (fun p ↦ (prefixState hk p.1, prefixChoice inst hk p.2)) =
      assortPrefixPolicyJointPMF inst π k := by
  rw [assortPolicyJointPMF_def]; exact assortPrefixPolicyJointPMF_map_prefix inst π hk

private lemma assortPrefixPolicyJointPMF_support_capacity (π : AssortOnlinePolicy inst)
    {k : ℕ} (hk : k ≤ inst.T) {q : AssortTraj S inst.n k}
    (hq : q ∈ (assortPrefixPolicyJointPMF inst π k).support) (i : Fin inst.m) :
    assortConsumedCap inst q.2 i ≤ inst.C i := by
  rw [← assortPolicyJointPMF_map_prefix inst π hk, PMF.mem_support_map_iff] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have hle :
      assortConsumedCap inst (prefixChoice inst hk p.2) i ≤ assortConsumedCap inst p.2 i := by
    rw [assortConsumedCap_def, assortConsumedCap_def]
    let emb : Fin k ↪ Fin inst.T := ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
    rw [show ∑ u : Fin k, assortReqVal inst (prefixChoice inst hk p.2 u) i =
        ∑ v ∈ Finset.univ.map emb, assortReqVal inst (p.2 v) i from by rw [Finset.sum_map]; rfl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ by
      rw [assortReqVal_apply]; split_ifs <;> norm_num
  exact hle.trans (assortPolicyJointPMF_support_capacity inst π hp i)

private lemma assortPrefixPolicyJointPMF_expected_state [Fintype S]
    (π : AssortOnlinePolicy inst) :
    ∀ (k : ℕ) (t : Fin k) (g : S → ℝ),
      pexp (assortPrefixPolicyJointPMF inst π k) (fun p ↦ g (p.1 t)) =
        ∑ s : S, marginalProb (toNRMInstance inst) t.1 s * g s := by
  intro k; induction k with
  | zero => intro t; exact Fin.elim0 t
  | succ k ih =>
    intro t g; cases k with
    | zero =>
      rw [Fin.fin_one_eq_zero t, pexp_prefix_one, Fin.val_zero]
      exact Finset.sum_congr rfl fun s₀ _ ↦ by dsimp only; rw [pexp_const, marginalProb_zero]; rfl
    | succ k =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) t
      · rw [pexp_prefix_succ_succ]
        trans pexp (assortPrefixPolicyJointPMF inst π (k + 1))
            (fun p ↦ pexp (inst.trans k (p.1 (Fin.last k))) fun s' ↦ g s')
        · refine pexp_congr _ fun p ↦ pexp_congr _ fun s' ↦ pexp_eq_const _ fun j' ↦ ?_
          dsimp only; rw [Fin.snoc_last]
        · rw [show pexp (assortPrefixPolicyJointPMF inst π (k + 1))
              (fun p ↦ pexp (inst.trans k (p.1 (Fin.last k))) fun s' ↦ g s') =
              ∑ s' : S, pexp (assortPrefixPolicyJointPMF inst π (k + 1))
                (fun p ↦ (inst.trans k (p.1 (Fin.last k)) s').toReal * g s') from by
            simp_rw [pexp, Finset.mul_sum]; exact Finset.sum_comm]
          have hs' : ∀ s' : S, pexp (assortPrefixPolicyJointPMF inst π (k + 1))
              (fun p ↦ (inst.trans k (p.1 (Fin.last k)) s').toReal * g s') =
              ∑ s : S, marginalProb (toNRMInstance inst) (Fin.last k).1 s *
                ((inst.trans k s s').toReal * g s') := fun s' ↦
            ih (Fin.last k) (fun s ↦ (inst.trans k s s').toReal * g s')
          simp_rw [hs']
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          have htr : (toNRMInstance inst).trans = inst.trans := rfl
          rw [Fin.val_last, Fin.val_last, marginalProb_succ, htr, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      · rw [pexp_prefix_succ_succ]
        trans pexp (assortPrefixPolicyJointPMF inst π (k + 1)) (fun p ↦ g (p.1 j))
        · refine pexp_congr _ fun p ↦ pexp_eq_const _ fun s' ↦ pexp_eq_const _ fun j' ↦ ?_
          dsimp only; rw [Fin.snoc_castSucc]
        · simpa [Fin.val_castSucc] using ih j g

private lemma assortPolicyJointPMF_expected_indEq_state [Fintype S]
    (π : AssortOnlinePolicy inst) (t : Fin inst.T) (s'' : S) :
    pexp (assortPolicyJointPMF inst π) (fun p ↦ indEq (p.1 t) s'') =
      marginalProb (toNRMInstance inst) t.1 s'' := by
  rw [assortPolicyJointPMF_def, assortPrefixPolicyJointPMF_expected_state inst π inst.T t
    (fun s ↦ indEq s s'')]
  exact sum_mul_indEq_left s'' _

private lemma assortPrefixPolicyJointPMF_expected_choice_ge [Fintype S] (k : ℕ) (hk : k < inst.T)
    (G : S → (Fin k → Fin (inst.n + 1)) → ℝ)
    (F : S → (Fin k → Fin (inst.n + 1)) → Fin (inst.n + 1) → ℝ)
    (hpt : ∀ s d, (∀ i, 0 ≤ assortRemCap inst d i) →
      G s d ≤ ∑ j ∈ assortCapFilter inst (assortRemCap inst d) (optAssortSet inst k s),
        inst.phi (assortCapFilter inst (assortRemCap inst d) (optAssortSet inst k s)) s j *
          F s d j) :
    pexp (assortPrefixPolicyJointPMF inst (assortBidPricePolicy inst) (k + 1))
        (fun q ↦ G (q.1 (Fin.last k)) (prefixChoice inst (Nat.le_succ k) q.2)) ≤
      pexp (assortPrefixPolicyJointPMF inst (assortBidPricePolicy inst) (k + 1))
        (fun q ↦ F (q.1 (Fin.last k)) (prefixChoice inst (Nat.le_succ k) q.2)
          (q.2 (Fin.last k))) := by
  let π := assortBidPricePolicy inst
  cases k with
  | zero =>
    rw [pexp_prefix_one, pexp_prefix_one]
    refine Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hrem0 : ∀ i, 0 ≤ assortRemCap inst Fin.elim0 i := fun i ↦ by
      rw [assortRemCap_zero]; exact inst.hC i
    have h0 : ∀ j₀ : Fin (inst.n + 1),
        prefixChoice inst (Nat.le_succ 0) (fun _ : Fin 1 ↦ j₀) = Fin.elim0 :=
      fun _ ↦ funext fun i ↦ Fin.elim0 i
    have hfeas := assortFeasibleCap_feasible inst
      (π.assort_feasible 0 hk (fun _ ↦ s₀) Fin.elim0 hrem0)
    dsimp only; rw [pexp_eq_const _ fun j₀ ↦ by rw [h0]]
    calc
      G s₀ Fin.elim0 ≤ ∑ j ∈ assortCapFilter inst (assortRemCap inst Fin.elim0)
          (optAssortSet inst 0 s₀), inst.phi (assortCapFilter inst (assortRemCap inst Fin.elim0)
            (optAssortSet inst 0 s₀)) s₀ j * F s₀ Fin.elim0 j := hpt s₀ Fin.elim0 hrem0
      _ = pexp (assortPolicyChoicePMF inst π 0 (fun _ ↦ s₀) Fin.elim0)
            (fun j₀ ↦ F s₀ Fin.elim0 j₀) := by
          rw [pexp, assortPolicyChoicePMF_eq inst π hk (fun _ ↦ s₀) hrem0,
            sum_choicePMF_mul inst hfeas s₀]; rfl
      _ = _ := pexp_congr _ fun j₀ ↦ by rw [h0]
  | succ k =>
    rw [pexp_prefix_succ_succ, pexp_prefix_succ_succ]
    refine Finset.sum_le_sum fun hd _ ↦ ?_
    by_cases hhd : assortPrefixPolicyJointPMF inst π (k + 1) hd = 0
    · rw [hhd, ENNReal.toReal_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      have hrem : ∀ i, 0 ≤ assortRemCap inst hd.2 i := fun i ↦ by
        rw [assortRemCap_def, sub_nonneg]
        exact assortPrefixPolicyJointPMF_support_capacity inst π (by omega)
          ((PMF.mem_support_iff _ _).mpr hhd) i
      have hfeas := assortFeasibleCap_feasible inst
        (π.assort_feasible (k + 1) hk (Fin.snoc hd.1 s') hd.2 hrem)
      have hs : Fin.snoc (α := fun _ ↦ S) hd.1 s' (Fin.last (k + 1)) = s' := Fin.snoc_last _ _
      dsimp only; rw [pexp_eq_const _ fun j' ↦ by
        rw [Fin.snoc_last, prefixChoice_snoc inst (le_refl _)]]
      calc
        G s' hd.2 ≤ ∑ j ∈ assortCapFilter inst (assortRemCap inst hd.2)
            (optAssortSet inst (k + 1) s'), inst.phi (assortCapFilter inst
              (assortRemCap inst hd.2) (optAssortSet inst (k + 1) s')) s' j * F s' hd.2 j :=
            hpt s' hd.2 hrem
        _ = pexp (assortPolicyChoicePMF inst π (k + 1) (Fin.snoc hd.1 s') hd.2)
              (fun j' ↦ F s' hd.2 j') := by
            rw [pexp, assortPolicyChoicePMF_eq inst π hk (Fin.snoc hd.1 s') hrem, hs,
              sum_choicePMF_mul inst hfeas s' (F s' hd.2)]
            simp only [π, assortBidPricePolicy_assort, hs]
        _ = _ := pexp_congr _ fun j' ↦ by
            simp only [Fin.snoc_last, prefixChoice_snoc inst (le_refl _)]; rfl

private lemma assortPolicyJointPMF_expected_choice_ge [Fintype S] (k : Fin inst.T)
    (G : S → (Fin k.1 → Fin (inst.n + 1)) → ℝ)
    (F : S → (Fin k.1 → Fin (inst.n + 1)) → Fin (inst.n + 1) → ℝ)
    (hpt : ∀ s d, (∀ i, 0 ≤ assortRemCap inst d i) →
      G s d ≤ ∑ j ∈ assortCapFilter inst (assortRemCap inst d) (optAssortSet inst k.1 s),
        inst.phi (assortCapFilter inst (assortRemCap inst d) (optAssortSet inst k.1 s)) s j *
          F s d j) :
    pexp (assortPolicyJointPMF inst (assortBidPricePolicy inst))
        (fun p ↦ G (p.1 k) (prefixChoice inst (Nat.le_of_lt k.2) p.2)) ≤
      pexp (assortPolicyJointPMF inst (assortBidPricePolicy inst))
        (fun p ↦ F (p.1 k) (prefixChoice inst (Nat.le_of_lt k.2) p.2) (p.2 k)) := by
  let π := assortBidPricePolicy inst
  have hk1 : k.1 + 1 ≤ inst.T := k.2
  have hs : ∀ p : AssortTraj S inst.n inst.T, (prefixState hk1 p.1) (Fin.last k.1) = p.1 k :=
    fun p ↦ congrArg p.1 (Fin.ext (by simp))
  have hc : ∀ p : AssortTraj S inst.n inst.T, (prefixChoice inst hk1 p.2) (Fin.last k.1) = p.2 k :=
    fun p ↦ congrArg p.2 (Fin.ext (by simp))
  have hL : pexp (assortPrefixPolicyJointPMF inst π (k.1 + 1))
        (fun q ↦ G (q.1 (Fin.last k.1)) (prefixChoice inst (Nat.le_succ k.1) q.2)) =
      pexp (assortPolicyJointPMF inst π)
        (fun p ↦ G (p.1 k) (prefixChoice inst (Nat.le_of_lt k.2) p.2)) := by
    rw [← assortPolicyJointPMF_map_prefix inst π hk1, pexp_map]
    exact pexp_congr _ fun p ↦ by dsimp only; rw [hs p]; rfl
  have hR : pexp (assortPrefixPolicyJointPMF inst π (k.1 + 1))
        (fun q ↦ F (q.1 (Fin.last k.1)) (prefixChoice inst (Nat.le_succ k.1) q.2)
          (q.2 (Fin.last k.1))) =
      pexp (assortPolicyJointPMF inst π)
        (fun p ↦ F (p.1 k) (prefixChoice inst (Nat.le_of_lt k.2) p.2) (p.2 k)) := by
    rw [← assortPolicyJointPMF_map_prefix inst π hk1, pexp_map]
    exact pexp_congr _ fun p ↦ by dsimp only; rw [hs p, hc p]; rfl
  exact hL ▸ hR ▸ assortPrefixPolicyJointPMF_expected_choice_ge inst k.1 k.2 G F hpt

private lemma condProb_succ_eq_sum_trans [Fintype S] (t : ℕ) (s : S) (d : ℕ) (s'' : S) :
    condProb (toNRMInstance inst) t s (d + 1) s'' =
      ∑ s' : S, (inst.trans t s s').toReal *
        condProb (toNRMInstance inst) (t + 1) s' d s'' := by
  simp only [condProb_def, condPMF_step_comm, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum fun s' _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun s' _ ↦ by rw [ENNReal.toReal_mul]; rfl

private lemma assortPrefixPolicyJointPMF_step_expect [Fintype S]
    (π : AssortOnlinePolicy inst) {k m : ℕ} (hkm : k ≤ m + 1)
    (f : AssortTraj S inst.n k → ℝ) (g : S → ℝ) :
    pexp (assortPrefixPolicyJointPMF inst π (m + 2))
        (fun p ↦ f (prefixState (Nat.le_succ_of_le hkm) p.1,
          prefixChoice inst (Nat.le_succ_of_le hkm) p.2) * g (p.1 (Fin.last (m + 1)))) =
      pexp (assortPrefixPolicyJointPMF inst π (m + 1))
        (fun q ↦ f (prefixState hkm q.1, prefixChoice inst hkm q.2) *
          ∑ s' : S, (inst.trans m (q.1 (Fin.last m)) s').toReal * g s') := by
  rw [pexp_prefix_succ_succ]
  trans pexp (assortPrefixPolicyJointPMF inst π (m + 1)) fun q ↦
      pexp (inst.trans m (q.1 (Fin.last m))) fun s' ↦
        f (prefixState hkm q.1, prefixChoice inst hkm q.2) * g s'
  · refine pexp_congr _ fun q ↦ pexp_congr _ fun s' ↦ pexp_eq_const _ fun j' ↦ ?_
    dsimp only; rw [prefixState_snoc hkm, prefixChoice_snoc inst hkm, Fin.snoc_last]
  · refine pexp_congr _ fun q ↦ ?_
    rw [pexp, Finset.mul_sum]; exact Finset.sum_congr rfl fun s' _ ↦ by ring

private lemma assortPrefixPolicyJointPMF_expected_future_state [Fintype S]
    (π : AssortOnlinePolicy inst) (u : ℕ) (f : AssortTraj S inst.n (u + 1) → ℝ) :
    ∀ (d : ℕ) (g : S → ℝ),
      pexp (assortPrefixPolicyJointPMF inst π (u + d + 2))
          (fun p ↦ f (prefixState (by omega) p.1, prefixChoice inst (by omega) p.2) *
            g (p.1 (Fin.last (u + d + 1)))) =
        pexp (assortPrefixPolicyJointPMF inst π (u + 1))
          (fun q ↦ f q * ∑ s'' : S,
            condProb (toNRMInstance inst) u (q.1 (Fin.last u)) (d + 1) s'' * g s'') := by
  intro d; induction d with
  | zero =>
    intro g; rw [assortPrefixPolicyJointPMF_step_expect inst π (le_refl (u + 1)) f g]
    refine pexp_congr _ fun q ↦ congr_arg _ ?_
    have hs : ∀ s' : S, (∑ s'' : S, condProb (toNRMInstance inst) (u + 1) s' 0 s'' * g s'') =
        g s' := fun s' ↦ (Finset.sum_eq_single s' (fun s'' _ hs'' ↦ by simp [condProb_zero, hs''])
      fun hm ↦ False.elim (hm (Finset.mem_univ _))).trans (by simp [condProb_zero])
    simp_rw [condProb_succ_eq_sum_trans, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [← hs s', Finset.mul_sum]; exact Finset.sum_congr rfl fun s'' _ ↦ by ring
  | succ d ih =>
    intro g; let g' : S → ℝ := fun s₁ ↦ ∑ s' : S, (inst.trans (u + d + 1) s₁ s').toReal * g s'
    refine (assortPrefixPolicyJointPMF_step_expect inst π
      (by omega : u + 1 ≤ (u + d + 1) + 1) f g).trans ((ih g').trans (pexp_congr _ fun q ↦
        congr_arg _ ?_))
    dsimp only [g']; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [condProb_succ, Finset.sum_mul, show u + (d + 1) = u + d + 1 by omega]
    exact Finset.sum_congr rfl fun s₁ _ ↦ by change _ = _ * (inst.trans _ _ _).toReal * _; ring

private lemma assortPolicyJointPMF_expected_future_state [Fintype S]
    (π : AssortOnlinePolicy inst) {u t' : Fin inst.T} (hut : u.1 < t'.1)
    (α : Fin (inst.n + 1) → ℝ) (g : S → ℝ) :
    pexp (assortPolicyJointPMF inst π) (fun p ↦ α (p.2 u) * g (p.1 t')) =
      pexp (assortPolicyJointPMF inst π)
        (fun p ↦ α (p.2 u) *
          ∑ s'' : S, condProb (toNRMInstance inst) u.1 (p.1 u) (t'.1 - u.1) s'' * g s'') := by
  let d := t'.1 - (u.1 + 1)
  have hlen : u.1 + d + 2 ≤ inst.T := by omega
  have hsub : d + 1 = t'.1 - u.1 := by omega
  let f : AssortTraj S inst.n (u.1 + 1) → ℝ := fun q ↦ α (q.2 (Fin.last u.1))
  calc
    _ = pexp (assortPrefixPolicyJointPMF inst π (u.1 + d + 2))
          (fun r ↦ f (prefixState (by omega) r.1, prefixChoice inst (by omega) r.2) *
            g (r.1 (Fin.last (u.1 + d + 1)))) := by
        rw [← assortPolicyJointPMF_map_prefix inst π hlen, pexp_map]
        exact pexp_congr _ fun p ↦ by
          dsimp only [f]; rw [show (prefixChoice inst (by omega : u.1 + 1 ≤ u.1 + d + 2)
              (prefixChoice inst hlen p.2)) (Fin.last u.1) = p.2 u from congrArg p.2
            (Fin.ext (by simp)), show (prefixState hlen p.1) (Fin.last (u.1 + d + 1)) = p.1 t'
            from congrArg p.1 (Fin.ext (by simp; omega))]
    _ = pexp (assortPrefixPolicyJointPMF inst π (u.1 + 1)) (fun q ↦ f q * ∑ s'' : S,
          condProb (toNRMInstance inst) u.1 (q.1 (Fin.last u.1)) (d + 1) s'' * g s'') :=
        assortPrefixPolicyJointPMF_expected_future_state inst π u.1 f d g
    _ = _ := by
        rw [← assortPolicyJointPMF_map_prefix inst π (by omega : u.1 + 1 ≤ inst.T), pexp_map]
        exact pexp_congr _ fun p ↦ by
          dsimp only [f]; rw [show (prefixState (by omega : u.1 + 1 ≤ inst.T) p.1) (Fin.last u.1)
              = p.1 u from congrArg p.1 (Fin.ext (by simp)), show (prefixChoice inst
              (by omega : u.1 + 1 ≤ inst.T) p.2) (Fin.last u.1) = p.2 u from congrArg p.2
              (Fin.ext (by simp)), hsub]

private lemma sum_trans_Ico_condProb [Fintype S] (u : ℕ) (s : S) (F : ℕ → S → ℝ) :
    (∑ s' : S, (inst.trans u s s').toReal *
      ∑ t' ∈ Finset.Ico (u + 1) inst.T, ∑ s'' : S,
        condProb (toNRMInstance inst) (u + 1) s' (t' - (u + 1)) s'' * F t' s'') =
    ∑ t' ∈ Finset.Ico (u + 1) inst.T, ∑ s'' : S,
      condProb (toNRMInstance inst) u s (t' - u) s'' * F t' s'' := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t' ht' ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s'' _ ↦ ?_
  have hut' : u + 1 ≤ t' := (Finset.mem_Ico.mp ht').1
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← condProb_succ_eq_sum_trans inst u s (t' - (u + 1)) s'',
    ← show t' - u = (t' - (u + 1)) + 1 by omega]

private lemma assortBidPrice_eq_sum_Ico_condProb [Fintype S] (k : ℕ) (hk : k ≤ inst.T)
    (j : Fin (inst.n + 1)) (s : S) :
    assortBidPrice inst k j s =
      ∑ t' ∈ Finset.Ico k inst.T, ∑ s'' : S,
        condProb (toNRMInstance inst) k s (t' - k) s'' *
          if j ∈ optAssortSet inst t' s'' then assortTermW inst t' s'' j else 0 := by
  classical
  induction d : inst.T - k generalizing k s with
  | zero =>
    obtain rfl : k = inst.T := le_antisymm hk (Nat.sub_eq_zero_iff_le.mp d)
    simp [assortBidPrice_of_le inst le_rfl]
  | succ m ih =>
    have hklt : k < inst.T := by omega
    rw [assortBidPrice_step inst hklt]; simp_rw [fun s' ↦ ih (k + 1) hklt s' (by omega)]
    change _ = ∑ t' ∈ Finset.Ico k inst.T, ∑ s'' : S,
      condProb (toNRMInstance inst) k s (t' - k) s'' *
        if j ∈ optAssortSet inst t' s'' then assortTermW inst t' s'' j else 0
    rw [sum_trans_Ico_condProb, Finset.sum_eq_sum_Ico_succ_bot hklt]
    have hbot : (∑ s'' : S, condProb (toNRMInstance inst) k s (k - k) s'' *
        if j ∈ optAssortSet inst k s'' then assortTermW inst k s'' j else 0) =
        if j ∈ optAssortSet inst k s then assortTermW inst k s j else 0 := by
      rw [Nat.sub_self]
      exact (Finset.sum_eq_single s (fun s'' _ hs'' ↦ by simp [condProb_zero, hs''])
        fun hm ↦ False.elim (hm (Finset.mem_univ s))).trans (by simp [condProb_zero])
    rw [hbot]; dsimp only [assortTermW]; ring

private lemma sum_assortReqSet (j : Fin (inst.n + 1)) (f : Fin inst.m → ℝ) :
    ∑ i ∈ assortReqSet inst j, f i = ∑ i : Fin inst.m, assortReqVal inst j i * f i := by
  classical
  simp_rw [show ∀ i : Fin inst.m, assortReqVal inst j i * f i =
      if i ∈ assortReqSet inst j then f i else 0 from fun i ↦ by
    simp only [assortReqVal_apply, mem_assortReqSet_iff]; split_ifs <;> ring,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma sum_assortProdSet (i : Fin inst.m) (f : Fin (inst.n + 1) → ℝ) :
    ∑ j' ∈ assortProdSet inst i, f j' =
      ∑ j' : Fin (inst.n + 1), assortReqVal inst j' i * f j' := by
  classical
  simp_rw [show ∀ j' : Fin (inst.n + 1), assortReqVal inst j' i * f j' =
      if j' ∈ assortProdSet inst i then f j' else 0 from fun j' ↦ by
    simp only [assortReqVal_apply, mem_assortProdSet_iff]; split_ifs <;> ring,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma sum_req_prod_swap (j : Fin (inst.n + 1)) (A : Finset (Fin (inst.n + 1)))
    (g : Fin (inst.n + 1) → ℝ) :
    (∑ i ∈ assortReqSet inst j, (1 / inst.C i) *
        ∑ j' ∈ assortProdSet inst i, if j' ∈ A then g j' else 0) =
      ∑ j' ∈ A, g j' * ∑ i ∈ assortReqSet inst j', assortReqVal inst j i / inst.C i := by
  classical
  have hL : (∑ i ∈ assortReqSet inst j, (1 / inst.C i) *
        ∑ j' ∈ assortProdSet inst i, if j' ∈ A then g j' else 0) =
      ∑ j' : Fin (inst.n + 1), ∑ i : Fin inst.m, assortReqVal inst j i *
        ((1 / inst.C i) * (assortReqVal inst j' i * (if j' ∈ A then g j' else 0))) := by
    rw [sum_assortReqSet]; simp_rw [sum_assortProdSet, Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ j' : Fin (inst.n + 1), (∑ i : Fin inst.m, assortReqVal inst j i *
      ((1 / inst.C i) * (assortReqVal inst j' i * (if j' ∈ A then g j' else 0)))) =
      if j' ∈ A then g j' * ∑ i ∈ assortReqSet inst j', assortReqVal inst j i / inst.C i else 0 :=
    fun j' ↦ by
      split_ifs with hj'
      · symm; rw [sum_assortReqSet, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact Finset.sum_eq_zero fun i _ ↦ by simp
  rw [hL]; simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma assortBidThreshold_eq_sum_future [Fintype S] {u : ℕ} (hu : u < inst.T)
    (j : Fin (inst.n + 1)) (s : S) :
    assortBidThreshold inst u j s =
      ∑ t' ∈ Finset.Ico (u + 1) inst.T, ∑ s'' : S,
        condProb (toNRMInstance inst) u s (t' - u) s'' *
          ∑ j' ∈ optAssortSet inst t' s'', assortTermW inst t' s'' j' *
            ∑ i ∈ assortReqSet inst j', assortReqVal inst j i / inst.C i := by
  classical
  have hexp : ∀ s' : S, (∑ i ∈ assortReqSet inst j, (1 / inst.C i) *
      ∑ j' ∈ assortProdSet inst i, assortBidPrice inst (u + 1) j' s') =
      ∑ t' ∈ Finset.Ico (u + 1) inst.T, ∑ s'' : S,
        condProb (toNRMInstance inst) (u + 1) s' (t' - (u + 1)) s'' *
          ∑ j' ∈ optAssortSet inst t' s'', assortTermW inst t' s'' j' *
            ∑ i ∈ assortReqSet inst j', assortReqVal inst j i / inst.C i := fun s' ↦ by
    simp_rw [fun j' ↦ assortBidPrice_eq_sum_Ico_condProb inst (u + 1) hu j' s']
    simp_rw [show ∀ i : Fin inst.m, (1 / inst.C i) *
        (∑ j' ∈ assortProdSet inst i, ∑ t' ∈ Finset.Ico (u + 1) inst.T, ∑ s'' : S,
          condProb (toNRMInstance inst) (u + 1) s' (t' - (u + 1)) s'' *
            if j' ∈ optAssortSet inst t' s'' then assortTermW inst t' s'' j' else 0) =
        ∑ t' ∈ Finset.Ico (u + 1) inst.T, ∑ s'' : S,
          condProb (toNRMInstance inst) (u + 1) s' (t' - (u + 1)) s'' *
            ((1 / inst.C i) * ∑ j' ∈ assortProdSet inst i,
              if j' ∈ optAssortSet inst t' s'' then assortTermW inst t' s'' j' else 0)
            from fun i ↦ by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun s'' _ ↦ ?_
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j' _ ↦ by ring]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s'' _ ↦ ?_
    rw [← Finset.mul_sum, sum_req_prod_swap]
  rw [assortBidThreshold_def]; simp_rw [hexp]; exact sum_trans_Ico_condProb inst u s _

private lemma indicator_cap_exhausted_le_div {i : Fin inst.m} {b : ℝ} (hb : 0 ≤ b)
    (hC : 0 < inst.C i) : indCapExh inst i b ≤ b / inst.C i := by
  classical rw [indCapExh]; split_ifs with h
  · exact (one_le_div hC).mpr h
  · exact div_nonneg hb hC.le

private lemma one_sub_indicator_canServe_le_sum_exhausted
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k)
    {t : ℕ} (d : Fin t → Fin (inst.n + 1)) (hc : ∀ i, 0 ≤ assortRemCap inst d i)
    (j' : Fin (inst.n + 1)) :
    1 - indCanServe inst (assortRemCap inst d) j' ≤
      ∑ i ∈ assortReqSet inst j', indCapExh inst i (assortConsumedCap inst d i) := by
  by_cases hcs : assortCanServe inst (assortRemCap inst d) j'
  · rw [indCanServe_of_pos inst hcs, sub_self]
    exact Finset.sum_nonneg fun i _ ↦ indCapExh_nonneg inst i _
  · rw [indCanServe_of_neg inst hcs, sub_zero]
    have hnot : ¬ ∀ i ∈ assortReqSet inst j', 1 ≤ assortRemCap inst d i := fun hall ↦ hcs <| by
      rw [assortCanServe_iff]; intro i; rw [assortReqVal_apply]
      split_ifs with ha
      · exact hall i ((mem_assortReqSet_iff inst).mpr ha)
      · exact hc i
    push Not at hnot; obtain ⟨i, hi, hlt⟩ := hnot; obtain ⟨k, _, hCk⟩ := hCint i
    let b : ℕ := ∑ u : Fin t, if inst.a (d u) i then 1 else 0
    have hb : assortConsumedCap inst d i = (b : ℝ) := by
      dsimp only [b]; rw [assortConsumedCap_def]; push_cast
      exact Finset.sum_congr rfl fun u _ ↦ by rw [assortReqVal_apply]
    have hbk : b ≤ k := by
      exact_mod_cast (by have h0 := hc i; rw [assortRemCap_def, hCk, hb] at h0; linarith :
        (b : ℝ) ≤ k)
    have hkb : k - b < 1 := by
      exact_mod_cast (by rw [Nat.cast_sub hbk]; rwa [assortRemCap_def, hCk, hb] at hlt :
        ((k - b : ℕ) : ℝ) < 1)
    exact (indCapExh_of_le inst (by rw [hCk, hb, show b = k by omega])).symm.trans_le
      (Finset.single_le_sum (fun i' _ ↦ indCapExh_nonneg inst i' _) hi)

private lemma expectedReward_assortBidPricePolicy_termI_ge [Fintype S] :
    ∑ t' : Fin inst.T, ∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'',
        assortTermW inst t'.1 s'' j' *
          pexp (assortPolicyJointPMF inst (assortBidPricePolicy inst))
            (fun p ↦ indEq (p.1 t') s'' *
              indCanServe inst (assortRemCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2)) j') ≤
      pexp (assortPolicyJointPMF inst (assortBidPricePolicy inst))
        (fun p ↦ ∑ t' : Fin inst.T,
          (inst.r (p.2 t') - assortBidThreshold inst t'.1 (p.2 t') (p.1 t'))) := by
  let π := assortBidPricePolicy inst
  have hterm : ∀ t' : Fin inst.T,
      (∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' *
        pexp (assortPolicyJointPMF inst π)
          (fun p ↦ indEq (p.1 t') s'' *
            indCanServe inst (assortRemCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2)) j')) ≤
      pexp (assortPolicyJointPMF inst π)
        (fun p ↦ inst.r (p.2 t') - assortBidThreshold inst t'.1 (p.2 t') (p.1 t')) := fun t' ↦ by
    let G : S → (Fin t'.1 → Fin (inst.n + 1)) → ℝ := fun s d ↦
      ∑ j' ∈ optAssortSet inst t'.1 s,
        assortTermW inst t'.1 s j' * indCanServe inst (assortRemCap inst d) j'
    let F : S → (Fin t'.1 → Fin (inst.n + 1)) → Fin (inst.n + 1) → ℝ := fun s _ j' ↦
      inst.r j' - assortBidThreshold inst t'.1 j' s
    have hG : (∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' *
          pexp (assortPolicyJointPMF inst π)
            (fun p ↦ indEq (p.1 t') s'' * indCanServe inst
              (assortRemCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2)) j')) =
        pexp (assortPolicyJointPMF inst π)
          (fun p ↦ G (p.1 t') (prefixChoice inst (Nat.le_of_lt t'.2) p.2)) := by
      simp_rw [pexp, Finset.mul_sum]
      calc
        _ = ∑ s'' : S, ∑ p : AssortTraj S inst.n inst.T, (assortPolicyJointPMF inst π p).toReal *
              (indEq (p.1 t') s'' * G s'' (prefixChoice inst (Nat.le_of_lt t'.2) p.2)) :=
            Finset.sum_congr rfl fun s'' _ ↦ by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
              dsimp only [G]; simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j' _ ↦ by ring
        _ = _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.mul_sum, sum_indEq_mul_right (p.1 t') (fun s'' ↦ G s'' _)]
    rw [hG]; refine assortPolicyJointPMF_expected_choice_ge inst t' G F fun s d hc ↦ ?_
    let At := assortCapFilter inst (assortRemCap inst d) (optAssortSet inst t'.1 s)
    have hsub := assortCapFilter_subset inst (assortRemCap inst d) (optAssortSet inst t'.1 s)
    have hGs : G s d = ∑ j' ∈ At, assortTermW inst t'.1 s j' := by
      dsimp only [G]; symm
      trans ∑ j' ∈ At, assortTermW inst t'.1 s j' * indCanServe inst (assortRemCap inst d) j'
      · exact Finset.sum_congr rfl fun j' hj ↦ by
          rw [indCanServe_of_pos inst ((mem_assortCapFilter_iff inst).mp hj).2, mul_one]
      · exact Finset.sum_subset hsub fun j' hjA hjAt ↦ by
          rw [indCanServe_of_neg inst fun h ↦ hjAt ((mem_assortCapFilter_iff inst).mpr ⟨hjA, h⟩),
            mul_zero]
    rw [hGs]; refine Finset.sum_le_sum fun j' hjAt ↦ ?_
    have hm := optAssortSet_margin_nonneg inst t'.1 s (hsub hjAt)
    have hpp : posPart (inst.r j' - assortBidThreshold inst t'.1 j' s) = F s d j' := by
      dsimp only [F]; rw [posPart_apply, max_eq_left hm]
    dsimp only [assortTermW]; rw [hpp]
    exact mul_le_mul_of_nonneg_right (phi_antitone_subset inst (optAssortSet_feasible inst t'.1 s)
      (zero_mem_assortCapFilter inst (optAssortSet_feasible inst t'.1 s) hc) hsub hjAt) hm
  calc
    _ ≤ ∑ t' : Fin inst.T, pexp (assortPolicyJointPMF inst π)
          (fun p ↦ inst.r (p.2 t') - assortBidThreshold inst t'.1 (p.2 t') (p.1 t')) :=
        Finset.sum_le_sum fun t' _ ↦ hterm t'
    _ = _ := by
        simp_rw [pexp]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm

private lemma expectedReward_assortBidPricePolicy_termII_eq [Fintype S] :
    pexp (assortPolicyJointPMF inst (assortBidPricePolicy inst))
        (fun p ↦ ∑ u : Fin inst.T, assortBidThreshold inst u.1 (p.2 u) (p.1 u)) =
      ∑ t' : Fin inst.T, ∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'',
        assortTermW inst t'.1 s'' j' *
          pexp (assortPolicyJointPMF inst (assortBidPricePolicy inst))
            (fun p ↦ indEq (p.1 t') s'' * ∑ i ∈ assortReqSet inst j',
              assortConsumedCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2) i / inst.C i) := by
  let π := assortBidPricePolicy inst
  have hexp_u : ∀ u : Fin inst.T,
      pexp (assortPolicyJointPMF inst π) (fun p ↦ assortBidThreshold inst u.1 (p.2 u) (p.1 u)) =
      ∑ t' ∈ Finset.univ.filter (fun t' : Fin inst.T ↦ u.1 < t'.1),
        ∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' *
          ∑ i ∈ assortReqSet inst j', (1 / inst.C i) *
            pexp (assortPolicyJointPMF inst π)
              (fun p ↦ indEq (p.1 t') s'' * assortReqVal inst (p.2 u) i) := fun u ↦ by
    have hIco : ∀ p : AssortTraj S inst.n inst.T, assortBidThreshold inst u.1 (p.2 u) (p.1 u) =
        ∑ t' ∈ Finset.univ.filter (fun t' : Fin inst.T ↦ u.1 < t'.1),
          ∑ s'' : S, condProb (toNRMInstance inst) u.1 (p.1 u) (t'.1 - u.1) s'' *
            ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' *
              ∑ i ∈ assortReqSet inst j', assortReqVal inst (p.2 u) i / inst.C i := fun p ↦ by
      rw [assortBidThreshold_eq_sum_future inst u.2,
        show Finset.Ico (u.1 + 1) inst.T = (Finset.range inst.T).filter (fun t' ↦ u.1 < t') by
          ext t'; simp; omega, Finset.sum_filter, ← Fin.sum_univ_eq_sum_range, Finset.sum_filter]
    rw [pexp]
    trans ∑ p : AssortTraj S inst.n inst.T,
        ∑ t' ∈ Finset.univ.filter (fun t' : Fin inst.T ↦ u.1 < t'.1),
          (assortPolicyJointPMF inst π p).toReal *
            ∑ s'' : S, condProb (toNRMInstance inst) u.1 (p.1 u) (t'.1 - u.1) s'' *
              ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' *
                ∑ i ∈ assortReqSet inst j', assortReqVal inst (p.2 u) i / inst.C i
    · exact Finset.sum_congr rfl fun p _ ↦ by rw [hIco p, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t' ht' ↦ ?_
    have hut : u.1 < t'.1 := (Finset.mem_filter.mp ht').2
    simp_rw [show ∀ p : AssortTraj S inst.n inst.T, (assortPolicyJointPMF inst π p).toReal *
        (∑ s'' : S, condProb (toNRMInstance inst) u.1 (p.1 u) (t'.1 - u.1) s'' *
          ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' *
            ∑ i ∈ assortReqSet inst j', assortReqVal inst (p.2 u) i / inst.C i) =
        ∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' *
          ∑ i ∈ assortReqSet inst j', (1 / inst.C i) * ((assortPolicyJointPMF inst π p).toReal *
            (assortReqVal inst (p.2 u) i *
              condProb (toNRMInstance inst) u.1 (p.1 u) (t'.1 - u.1) s'')) from fun p ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s'' _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s'' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
    calc
      pexp (assortPolicyJointPMF inst π) (fun p ↦ assortReqVal inst (p.2 u) i *
          condProb (toNRMInstance inst) u.1 (p.1 u) (t'.1 - u.1) s'')
        = pexp (assortPolicyJointPMF inst π) (fun p ↦ assortReqVal inst (p.2 u) i *
          ∑ s₂ : S, condProb (toNRMInstance inst) u.1 (p.1 u) (t'.1 - u.1) s₂ * indEq s₂ s'') :=
          pexp_congr _ fun p ↦ by rw [← sum_mul_indEq_left s''
            (fun s₂ ↦ condProb (toNRMInstance inst) u.1 (p.1 u) (t'.1 - u.1) s₂)]
      _ = pexp (assortPolicyJointPMF inst π)
          (fun p ↦ assortReqVal inst (p.2 u) i * indEq (p.1 t') s'') :=
          (assortPolicyJointPMF_expected_future_state inst π hut
            (fun j ↦ assortReqVal inst j i) (fun s ↦ indEq s s'')).symm
      _ = _ := pexp_congr _ fun p ↦ mul_comm _ _
  calc
    pexp (assortPolicyJointPMF inst π)
        (fun p ↦ ∑ u : Fin inst.T, assortBidThreshold inst u.1 (p.2 u) (p.1 u))
      = ∑ u : Fin inst.T, pexp (assortPolicyJointPMF inst π)
          (fun p ↦ assortBidThreshold inst u.1 (p.2 u) (p.1 u)) := by
        simp_rw [pexp, Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ t' : Fin inst.T, ∑ u ∈ Finset.univ.filter (fun u : Fin inst.T ↦ u.1 < t'.1),
          ∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' *
            ∑ i ∈ assortReqSet inst j', (1 / inst.C i) *
              pexp (assortPolicyJointPMF inst π)
                (fun p ↦ indEq (p.1 t') s'' * assortReqVal inst (p.2 u) i) := by
        simp_rw [hexp_u, Finset.sum_filter]; exact Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s'' _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        have hcons : ∀ (p : AssortTraj S inst.n inst.T) (i : Fin inst.m),
            (∑ u ∈ Finset.univ.filter (fun u : Fin inst.T ↦ u.1 < t'.1),
              assortReqVal inst (p.2 u) i) =
              assortConsumedCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2) i := fun p i ↦ by
          rw [assortConsumedCap_def]
          exact Finset.sum_bij (fun u hu ↦ ⟨u.1, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun v _ ↦ ⟨⟨v.1, lt_trans v.2 t'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩,
              Fin.ext rfl⟩) (fun _ _ ↦ rfl)
        rw [Finset.sum_comm]
        have hi : ∀ i : Fin inst.m,
            (∑ u ∈ Finset.univ.filter (fun u : Fin inst.T ↦ u.1 < t'.1), (1 / inst.C i) *
              pexp (assortPolicyJointPMF inst π)
                (fun p ↦ indEq (p.1 t') s'' * assortReqVal inst (p.2 u) i)) =
            pexp (assortPolicyJointPMF inst π) (fun p ↦ indEq (p.1 t') s'' *
              (assortConsumedCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2) i / inst.C i)) :=
          fun i ↦ by
            rw [← Finset.mul_sum]; simp_rw [pexp]; rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum, hcons p i]; ring
        simp_rw [hi, pexp]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- **Lemma (`lem:assortlowerbound`)**: under positive integer capacities, the expected reward of
`assortBidPricePolicy inst` is at least `∑_s p_1(s) ∑_j ν^1_j(s)`. -/
theorem expectedReward_assortBidPricePolicy_ge [Fintype S]
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin (inst.n + 1), assortBidPrice inst 0 j s ≤
      assortExpectedReward inst (assortBidPricePolicy inst) := by
  have hCpos : ∀ i : Fin inst.m, 0 < inst.C i := fun i ↦ by
    obtain ⟨k, hk, hCk⟩ := hCint i; rw [hCk]; exact_mod_cast hk
  let π := assortBidPricePolicy inst
  have hdecomp : assortExpectedReward inst π =
      pexp (assortPolicyJointPMF inst π) (fun p ↦ ∑ t' : Fin inst.T,
        (inst.r (p.2 t') - assortBidThreshold inst t'.1 (p.2 t') (p.1 t'))) +
      pexp (assortPolicyJointPMF inst π)
        (fun p ↦ ∑ u : Fin inst.T, assortBidThreshold inst u.1 (p.2 u) (p.1 u)) := by
    rw [assortExpectedReward_def, ← pexp_add]; refine pexp_congr _ fun p ↦ ?_
    rw [assortPathReward_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t' _ ↦ by ring
  have hpoint : ∀ (t' : Fin inst.T) (s'' : S) (j' : Fin (inst.n + 1)),
      marginalProb (toNRMInstance inst) t'.1 s'' * assortTermW inst t'.1 s'' j' ≤
        assortTermW inst t'.1 s'' j' * pexp (assortPolicyJointPMF inst π)
          (fun p ↦ indEq (p.1 t') s'' *
            (indCanServe inst (assortRemCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2)) j' +
              ∑ i ∈ assortReqSet inst j',
                assortConsumedCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2) i /
                  inst.C i)) := by
    intro t' s'' j'
    rw [mul_comm _ (assortTermW inst t'.1 s'' j'),
      ← assortPolicyJointPMF_expected_indEq_state inst π t' s'']
    refine mul_le_mul_of_nonneg_left (pexp_le (assortPolicyJointPMF inst π) fun p hp ↦ ?_)
      (assortTermW_nonneg inst t'.1 s'' j')
    by_cases hst : p.1 t' = s''
    · rw [hst, indEq_self, one_mul]
      let d := prefixChoice inst (Nat.le_of_lt t'.2) p.2
      have hq : (prefixState (Nat.le_of_lt t'.2) p.1, d) ∈
          (assortPrefixPolicyJointPMF inst π t'.1).support := by
        rw [← assortPolicyJointPMF_map_prefix inst π (Nat.le_of_lt t'.2),
          PMF.mem_support_map_iff]; exact ⟨p, hp, rfl⟩
      have hc : ∀ i, 0 ≤ assortRemCap inst d i := fun i ↦ by
        rw [assortRemCap_def, sub_nonneg]
        exact assortPrefixPolicyJointPMF_support_capacity inst π (Nat.le_of_lt t'.2) hq i
      have hcons_nn : ∀ i, 0 ≤ assortConsumedCap inst d i := fun i ↦ by
        rw [assortConsumedCap_def]; exact Finset.sum_nonneg fun u _ ↦ by
          rw [assortReqVal_apply]; split_ifs <;> norm_num
      have hmarkov : (∑ i ∈ assortReqSet inst j', indCapExh inst i (assortConsumedCap inst d i)) ≤
          ∑ i ∈ assortReqSet inst j', assortConsumedCap inst d i / inst.C i :=
        Finset.sum_le_sum fun i _ ↦ indicator_cap_exhausted_le_div inst (hcons_nn i) (hCpos i)
      linarith [one_sub_indicator_canServe_le_sum_exhausted inst hCint d hc j', hmarkov]
    · rw [indEq_of_ne hst, zero_mul]
  have hsum_terms :
      ∑ t' : Fin inst.T, ∑ s'' : S, marginalProb (toNRMInstance inst) t'.1 s'' *
          ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' ≤
      (∑ t' : Fin inst.T, ∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'',
        assortTermW inst t'.1 s'' j' * pexp (assortPolicyJointPMF inst π)
          (fun p ↦ indEq (p.1 t') s'' *
            indCanServe inst (assortRemCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2)) j')) +
      ∑ t' : Fin inst.T, ∑ s'' : S, ∑ j' ∈ optAssortSet inst t'.1 s'',
        assortTermW inst t'.1 s'' j' * pexp (assortPolicyJointPMF inst π)
          (fun p ↦ indEq (p.1 t') s'' * ∑ i ∈ assortReqSet inst j',
            assortConsumedCap inst (prefixChoice inst (Nat.le_of_lt t'.2) p.2) i / inst.C i) := by
    simp_rw [← Finset.sum_add_distrib, ← mul_add, ← pexp_add]
    refine Finset.sum_le_sum fun t' _ ↦ Finset.sum_le_sum fun s'' _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j' _ ↦
      (hpoint t' s'' j').trans_eq (congr_arg _ (pexp_congr _ fun p ↦ by ring))
  rw [assortBidPrice_sum_eq]
  change ∑ t' : Fin inst.T, ∑ s'' : S, marginalProb (toNRMInstance inst) t'.1 s'' *
      ∑ j' ∈ optAssortSet inst t'.1 s'', assortTermW inst t'.1 s'' j' ≤ _
  linarith [hdecomp, expectedReward_assortBidPricePolicy_termI_ge inst,
    expectedReward_assortBidPricePolicy_termII_eq inst, hsum_terms]

end AssortLowerBound

/-! ### 4. Upper Bound (`lem:assortupperbound`), Competitive Ratio (`thm:assortCR`), and Witness -/

section AssortUpperBoundAndCR

variable {S : Type*} [Fintype S] (inst : AssortInstance S)

/-- Assortment dual-slope parameters `β̂^t_i(s) = (1 / C_i) ∑_{j ∈ ℬ_i} ν^t_j(s)`. -/
noncomputable def assortHatBeta (t : Fin inst.T) (i : Fin inst.m) (s : S) : ℝ :=
  (1 / inst.C i) * ∑ j ∈ assortProdSet inst i, assortBidPrice inst t.1 j s

lemma assortHatBeta_def (t : Fin inst.T) (i : Fin inst.m) (s : S) :
    assortHatBeta inst t i s =
      (1 / inst.C i) * ∑ j ∈ assortProdSet inst i, assortBidPrice inst t.1 j s := by rfl

@[simp, grind =] lemma assortHatBeta_apply (t : Fin inst.T) (i : Fin inst.m) (s : S) :
    assortHatBeta inst t i s =
      (inst.C i)⁻¹ * ∑ j ∈ assortProdSet inst i, assortBidPrice inst t.1 j s := by
  simp only [assortHatBeta_def, one_div]

/-- Assortment value-intercept parameters `θ̂^t(s) = ∑_j ν^t_j(s)`. -/
noncomputable def assortHatTheta (t : Fin inst.T) (s : S) : ℝ :=
  ∑ j : Fin (inst.n + 1), assortBidPrice inst t.1 j s

lemma assortHatTheta_def (t : Fin inst.T) (s : S) :
    assortHatTheta inst t s = ∑ j : Fin (inst.n + 1), assortBidPrice inst t.1 j s := by rfl

@[simp, grind =] lemma assortHatTheta_apply (t : Fin inst.T) (s : S) :
    assortHatTheta inst t s = ∑ j : Fin (inst.n + 1), assortBidPrice inst t.1 j s := by rfl

/-- Objective upper bound for `lp:AssortADP` at `(θ̂, β̂)` (`lem:assortupperbound`). -/
theorem assortAdpObj_hat_le (hCpos : ∀ i : Fin inst.m, 0 < inst.C i) :
    assortAdpObj inst (assortHatTheta inst) (assortHatBeta inst) ≤
      (1 + (assortMaxResources inst : ℝ)) *
        ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin (inst.n + 1), assortBidPrice inst 0 j s := by
  rw [assortAdpObj_def]; split_ifs with hT
  · have hsum : ∀ s : S, assortHatTheta inst ⟨0, hT⟩ s +
        ∑ i : Fin inst.m, inst.C i * assortHatBeta inst ⟨0, hT⟩ i s ≤
          (1 + (assortMaxResources inst : ℝ)) *
            ∑ j : Fin (inst.n + 1), assortBidPrice inst 0 j s := fun s ↦ by
      have hbeta : (∑ i : Fin inst.m, inst.C i * assortHatBeta inst ⟨0, hT⟩ i s) =
          ∑ j : Fin (inst.n + 1),
            ((assortReqSet inst j).card : ℝ) * assortBidPrice inst 0 j s := by
        have hc : ∀ i, inst.C i * assortHatBeta inst ⟨0, hT⟩ i s =
            ∑ j ∈ assortProdSet inst i, assortBidPrice inst 0 j s := fun i ↦ by
          rw [assortHatBeta_apply, ← mul_assoc, mul_inv_cancel₀ (hCpos i).ne', one_mul]
        simp_rw [hc, sum_assortProdSet]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← sum_assortReqSet, Finset.sum_const, nsmul_eq_mul]
      rw [assortHatTheta_apply, hbeta, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcard : ((assortReqSet inst j).card : ℝ) ≤ (assortMaxResources inst : ℝ) := by
        exact_mod_cast card_assortReqSet_le_assortMaxResources inst j
      rw [show assortBidPrice inst 0 j s + ((assortReqSet inst j).card : ℝ) *
          assortBidPrice inst 0 j s =
          (1 + ((assortReqSet inst j).card : ℝ)) * assortBidPrice inst 0 j s by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (assortBidPrice_nonneg inst 0 j s)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hsum s) ENNReal.toReal_nonneg
  · simp [assortBidPrice_of_le inst (not_lt.mp hT)]

private lemma assortNextTheta_hat (t : Fin inst.T) (s' : S) :
    assortNextTheta inst (assortHatTheta inst) t s' =
      ∑ j : Fin (inst.n + 1), assortBidPrice inst (t.1 + 1) j s' := by
  by_cases ht : t.1 + 1 < inst.T
  · rw [assortNextTheta_of_lt inst _ ht, assortHatTheta_apply]
  · rw [assortNextTheta_of_le inst _ (not_lt.mp ht)]
    exact (Finset.sum_eq_zero fun j _ ↦ assortBidPrice_of_le inst (not_lt.mp ht) j s').symm

private lemma assortNextBeta_hat (t : Fin inst.T) (i : Fin inst.m) (s' : S) :
    assortNextBeta inst (assortHatBeta inst) t i s' =
      (1 / inst.C i) * ∑ j ∈ assortProdSet inst i, assortBidPrice inst (t.1 + 1) j s' := by
  by_cases ht : t.1 + 1 < inst.T
  · rw [assortNextBeta_of_lt inst _ ht, assortHatBeta_def]
  · rw [assortNextBeta_of_le inst _ (not_lt.mp ht),
      Finset.sum_eq_zero fun j _ ↦ assortBidPrice_of_le inst (not_lt.mp ht) j s', mul_zero]

/-- **Feasibility in `lem:assortupperbound`**: the assortment bid-price construction
`(assortHatTheta, assortHatBeta)` is feasible for `lp:AssortADP` by pruning-optimality
`sum_phi_posPart_le_optAssortSet`. -/
theorem isAssortADPFeasible_hat (hCpos : ∀ i : Fin inst.m, 0 < inst.C i) :
    IsAssortADPFeasible inst (assortHatTheta inst) (assortHatBeta inst) := by
  classical
  rw [isAssortADPFeasible_def]
  refine ⟨fun t s ↦ ?_, fun t i s ↦ ?_, fun t s A hA ↦ ?_⟩
  · rw [assortHatTheta_apply]; exact Finset.sum_nonneg fun j _ ↦ assortBidPrice_nonneg inst t.1 j s
  · rw [assortHatBeta_def]; exact mul_nonneg (one_div_nonneg.mpr (hCpos i).le)
      (Finset.sum_nonneg fun j _ ↦ assortBidPrice_nonneg inst t.1 j s)
  · have hpen : ∀ i : Fin inst.m, posPart ((∑ s' : S, (inst.trans t s s').toReal *
          assortNextBeta inst (assortHatBeta inst) t i s') - assortHatBeta inst t i s) = 0 := by
      intro i; simp_rw [assortNextBeta_hat, assortHatBeta_def]
      have hswap : (∑ s' : S, (inst.trans t s s').toReal * ((1 / inst.C i) *
          ∑ j ∈ assortProdSet inst i, assortBidPrice inst (t.1 + 1) j s')) =
          (1 / inst.C i) * ∑ j ∈ assortProdSet inst i,
            ∑ s' : S, (inst.trans t s s').toReal * assortBidPrice inst (t.1 + 1) j s' := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hswap, posPart_apply]
      exact max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ sum_trans_assortBidPrice_le inst t.1 j s)
        (one_div_nonneg.mpr (hCpos i).le)))
    have hpen_sum : ∑ i : Fin inst.m, inst.C i *
        posPart ((∑ s' : S, (inst.trans t s s').toReal *
          assortNextBeta inst (assortHatBeta inst) t i s') - assortHatBeta inst t i s) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hpen i, mul_zero]
    have hthresh : ∀ j : Fin (inst.n + 1), (∑ s' : S, (inst.trans t s s').toReal *
        ∑ i : Fin inst.m, assortReqVal inst j i * assortNextBeta inst (assortHatBeta inst) t i s') =
        assortBidThreshold inst t.1 j s := fun j ↦ by
      simp_rw [assortNextBeta_hat, ← sum_assortReqSet, assortBidThreshold_def]
    have hrhs : assortHatTheta inst t s - ∑ s' : S, (inst.trans t s s').toReal *
        assortNextTheta inst (assortHatTheta inst) t s' =
        assortSetMargin inst t.1 s (optAssortSet inst t.1 s) := by
      rw [assortHatTheta_apply]; simp_rw [assortNextTheta_hat, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin (inst.n + 1), assortBidPrice inst t.1 j s -
          ∑ s' : S, (inst.trans t s s').toReal * assortBidPrice inst (t.1 + 1) j s' =
          if j ∈ optAssortSet inst t.1 s then inst.phi (optAssortSet inst t.1 s) s j *
            posPart (inst.r j - assortBidThreshold inst t.1 j s) else 0 := fun j ↦ by
        rw [assortBidPrice_step inst t.2]; ring
      simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        assortSetMargin_optAssortSet_eq_sum_posPart]
    simp_rw [hthresh]; rw [hpen_sum, add_zero, hrhs]
    exact sum_phi_posPart_le_optAssortSet inst t.1 s hA

/-- **Lemma (`lem:assortupperbound`)**: under positive capacities, the optimal objective value of
`lp:AssortADP` is at most `(1 + L) ∑_s p_1(s) ∑_j ν^1_j(s)`. -/
theorem assortAdpLPVal_le_one_add_maxResources_mul_bidPriceSum
    (hCpos : ∀ i : Fin inst.m, 0 < inst.C i) :
    assortAdpLPVal inst ≤
      (1 + (assortMaxResources inst : ℝ)) *
        ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin (inst.n + 1), assortBidPrice inst 0 j s :=
  (assortAdpLPVal_le_adpObj inst (isAssortADPFeasible_hat inst hCpos)).trans
    (assortAdpObj_hat_le inst hCpos)

/-- **Theorem (`thm:assortCR`, multiplicative form)**: under positive integer capacities,
`OPT ≤ (1 + L) · 𝔼[V^π(I)]` for `π = assortBidPricePolicy inst`. -/
theorem one_add_maxResources_mul_assortBidPricePolicy_ge_optReward
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    assortOptReward inst ≤
      (1 + (assortMaxResources inst : ℝ)) *
        assortExpectedReward inst (assortBidPricePolicy inst) := by
  have hCpos : ∀ i : Fin inst.m, 0 < inst.C i := fun i ↦ by
    obtain ⟨k, hk, hCk⟩ := hCint i; rw [hCk]; exact_mod_cast hk
  have hL : (0 : ℝ) ≤ 1 + (assortMaxResources inst : ℝ) := by positivity
  calc
    assortOptReward inst ≤ assortAdpLPVal inst := assortOptReward_le_adpLPVal inst
    _ ≤ (1 + (assortMaxResources inst : ℝ)) *
          ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin (inst.n + 1), assortBidPrice inst 0 j s :=
        assortAdpLPVal_le_one_add_maxResources_mul_bidPriceSum inst hCpos
    _ ≤ (1 + (assortMaxResources inst : ℝ)) *
          assortExpectedReward inst (assortBidPricePolicy inst) :=
        mul_le_mul_of_nonneg_left (expectedReward_assortBidPricePolicy_ge inst hCint) hL

/-- **Theorem (`thm:assortCR`, ratio form)**: under positive integer capacities,
`assortBidPricePolicy inst` achieves at least `1 / (1 + L)` of `assortOptReward inst`. -/
theorem assortBidPricePolicy_ge_inv_one_add_maxResources_mul_optReward
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    (1 / (1 + (assortMaxResources inst : ℝ))) * assortOptReward inst ≤
      assortExpectedReward inst (assortBidPricePolicy inst) := by
  have hL : (0 : ℝ) < 1 + (assortMaxResources inst : ℝ) := by positivity
  rw [one_div, inv_mul_le_iff₀ hL]
  exact one_add_maxResources_mul_assortBidPricePolicy_ge_optReward inst hCint

/-- Non-vacuity witness for `thm:assortCR`: a genuine 2-period, 2-resource, 2-non-null-product MNL
assortment instance with positive integer capacities, `0 < assortMaxResources`, strict
substitutability `φ_j(A ∪ {j'}, s) < φ_j(A, s)`, strictly positive expected reward under
`assortBidPricePolicy`, and the `1 / (1 + L)` competitive ratio guarantee. -/
theorem exists_nondegenerate_assort_cr_witness :
    ∃ (inst : AssortInstance (Fin 2)),
      2 ≤ inst.T ∧ 2 ≤ inst.m ∧ 2 ≤ inst.n ∧
      (∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) ∧
      0 < assortMaxResources inst ∧
      (∃ (A : Finset (Fin (inst.n + 1))) (s : Fin 2) (j j' : Fin (inst.n + 1)),
        A ∈ inst.feasible ∧ insert j' A ∈ inst.feasible ∧ j ∈ A ∧ j' ∉ A ∧
        inst.phi (insert j' A) s j < inst.phi A s j) ∧
      0 < assortExpectedReward inst (assortBidPricePolicy inst) ∧
      assortOptReward inst ≤
        (1 + (assortMaxResources inst : ℝ)) *
          assortExpectedReward inst (assortBidPricePolicy inst) := by
  let w : Fin 3 → ℝ := fun j ↦ if j = 0 then 1 else if j = 1 then 1 else 2
  let phiFn : Finset (Fin 3) → Fin 2 → Fin 3 → ℝ := fun A _ j ↦
    if j ∈ A then w j / ∑ k ∈ A, w k else 0
  have hw_pos : ∀ j : Fin 3, 0 < w j := fun j ↦ by fin_cases j <;> simp [w]
  have hden_pos : ∀ {A : Finset (Fin 3)}, (0 : Fin 3) ∈ A → 0 < ∑ k ∈ A, w k := fun {A} h0 ↦
    lt_of_lt_of_le (hw_pos 0) (Finset.single_le_sum (fun k _ ↦ (hw_pos k).le) h0)
  let inst : AssortInstance (Fin 2) :=
    { T := 2, m := 2, n := 2, C := fun _ ↦ 1, hC := fun _ ↦ zero_le_one
      r := fun j ↦ if j = 0 then 0 else 2, hr0 := rfl
      a := fun j i ↦ (j == 1) || (j == 2 && i == 0), ha0 := fun i ↦ by fin_cases i <;> rfl
      feasible := {A | (0 : Fin 3) ∈ A}, feasible_null := Finset.mem_singleton_self 0
      mem_null_of_feasible := fun _ h ↦ h, feasible_subset := fun _ h0B _ ↦ h0B
      phi := phiFn
      phi_nonneg := fun A _ j ↦ by
        dsimp only [phiFn]; split_ifs
        · exact div_nonneg (hw_pos j).le (Finset.sum_nonneg fun k _ ↦ (hw_pos k).le)
        · exact le_rfl
      phi_eq_zero_of_not_mem := fun _ _ _ hj ↦ by dsimp only [phiFn]; simp [hj]
      phi_sum_one := fun A _ hA ↦ by
        dsimp only [phiFn]
        rw [show (∑ j ∈ A, if j ∈ A then w j / ∑ k ∈ A, w k else 0) =
            ∑ j ∈ A, w j / ∑ k ∈ A, w k from Finset.sum_congr rfl fun j hj ↦ by simp [hj],
          ← Finset.sum_div, div_self (hden_pos hA).ne']
      phi_substitutable := fun A _ j j' hA _ hj hj' ↦ by
        dsimp only [phiFn]
        rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (Finset.mem_insert_of_mem hj)),
          ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hj), Finset.sum_insert hj']
        exact div_le_div_of_nonneg_left (hw_pos j).le (hden_pos hA)
          (le_add_of_nonneg_left (hw_pos j').le)
      initDist := PMF.pure 0, trans := fun _ _ ↦ PMF.pure 1 }
  have hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k :=
    fun _ ↦ ⟨1, Nat.one_pos, Nat.cast_one.symm⟩
  have hmax : 0 < assortMaxResources inst :=
    (Finset.card_pos.mpr ⟨0, (mem_assortReqSet_iff inst).mpr rfl⟩).trans_le
      (card_assortReqSet_le_assortMaxResources inst 1)
  have hsubst : ∃ (A : Finset (Fin (inst.n + 1))) (s : Fin 2) (j j' : Fin (inst.n + 1)),
      A ∈ inst.feasible ∧ insert j' A ∈ inst.feasible ∧ j ∈ A ∧ j' ∉ A ∧
      inst.phi (insert j' A) s j < inst.phi A s j :=
    ⟨{0, 1}, 0, 1, 2, by change (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); simp,
      by change (0 : Fin 3) ∈ insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)); simp, by simp,
      by change (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)); simp [Fin.ext_iff], by
        change phiFn (insert 2 {0, 1}) 0 1 < phiFn {0, 1} 0 1
        dsimp only [phiFn, w]; simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num⟩
  have hbp2 : ∀ j s, assortBidPrice inst 2 j s = 0 :=
    fun j s ↦ assortBidPrice_of_le inst (k := 2) (le_rfl : inst.T ≤ 2) j s
  have hthr1 : ∀ j : Fin (inst.n + 1), assortBidThreshold inst 1 j 1 = 0 := fun j ↦ by simp [hbp2]
  have hposA : PosMarginAssort inst 1 1 ({0, 1} : Finset (Fin 3)) :=
    (posMarginAssort_iff inst).mpr ⟨by change (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)); simp,
      fun j _ ↦ by rw [hthr1 j, sub_zero]; fin_cases j <;> simp [inst]⟩
  have hmargin1 : 1 ≤ assortSetMargin inst 1 1 (optAssortSet inst 1 1) := by
    have hm01 : assortSetMargin inst 1 1 ({0, 1} : Finset (Fin 3)) = 1 := by
      rw [assortSetMargin_def, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), inst.hr0, hthr1 0,
        hthr1 1, sub_zero, mul_zero, zero_add]; change phiFn {0, 1} 1 1 * (2 - 0) = 1
      dsimp only [phiFn, w]; simp only [Finset.mem_insert, Finset.mem_singleton]; norm_num
    linarith [optAssortSet_le inst hposA]
  have hsum_bp1 : 1 ≤ ∑ j : Fin (inst.n + 1), assortBidPrice inst 1 j 1 := by
    classical
    have hterm : ∀ j : Fin (inst.n + 1), assortBidPrice inst 1 j 1 =
        if j ∈ optAssortSet inst 1 1 then inst.phi (optAssortSet inst 1 1) 1 j *
          posPart (inst.r j - assortBidThreshold inst 1 j 1) else 0 := fun j ↦ by
      rw [assortBidPrice_step inst Nat.one_lt_two j 1]
      simp [show (1 + 1 : ℕ) = 2 from rfl, hbp2]
    simp_rw [hterm, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← assortSetMargin_optAssortSet_eq_sum_posPart]; exact hmargin1
  have hsum_bp0 : 1 ≤ ∑ j : Fin (inst.n + 1), assortBidPrice inst 0 j 0 := by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
      sum_trans_assortBidPrice_le inst 0 j 0
    have hpure : (∑ j : Fin (inst.n + 1), ∑ s' : Fin 2, (inst.trans 0 0 s').toReal *
        assortBidPrice inst 1 j s') = ∑ j : Fin (inst.n + 1), assortBidPrice inst 1 j 1 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Fin.sum_univ_two]; simp [show inst.trans 0 0 = PMF.pure 1 from rfl]
    linarith
  have hrew : 0 < assortExpectedReward inst (assortBidPricePolicy inst) := by
    have heq : ∑ s : Fin 2, (inst.initDist s).toReal * ∑ j : Fin (inst.n + 1),
        assortBidPrice inst 0 j s = ∑ j : Fin (inst.n + 1), assortBidPrice inst 0 j 0 := by
      rw [Fin.sum_univ_two]; simp [show inst.initDist = PMF.pure 0 from rfl]
    linarith [expectedReward_assortBidPricePolicy_ge inst hCint]
  exact ⟨inst, le_rfl, le_rfl, le_rfl, hCint, hmax, hsubst, hrew,
    one_add_maxResources_mul_assortBidPricePolicy_ge_optReward inst hCint⟩

end AssortUpperBoundAndCR

attribute [nolint defsWithUnderscore]
  assortBidPrice assortBidThreshold assortSetMargin PosMarginAssort optAssortSet
  assortCapFilter assortBidPricePolicy assortHatBeta assortHatTheta

end Papers.arxiv_2305_05829
