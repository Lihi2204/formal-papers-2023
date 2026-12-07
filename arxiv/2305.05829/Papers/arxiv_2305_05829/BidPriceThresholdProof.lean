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

public import Papers.arxiv_2305_05829.BidPricePolicy

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Threshold Decomposition Proof of the Bid-Price Lower Bound

This module formalizes the main proof of Lemma 2 (`lem:lowerbound`) from Section 5.1 and Appendix
C (`eqn:042902`, `eqn:042906`–`eqn:043004`) of Jiashuo Jiang's *"Constant Approximation for Network
Revenue Management with Markovian-Correlated Customer Arrivals"* (`arXiv:2305.05829v3`).

In contrast to the basis-function DP proof in `Papers/arxiv_2305_05829/BidPricePolicy.lean`, this
module decomposes the path reward `V^π(I)` into excess reward above bid thresholds (`termIReward`)
and bid-threshold opportunity cost (`termIIReward`), then bounds `𝔼[termIIReward]` via multi-step
Markov smoothing, Markov's inequality, and the union bound.

## Main declarations

* `Papers.arxiv_2305_05829.termIReward`, `Papers.arxiv_2305_05829.termIIReward`,
  `Papers.arxiv_2305_05829.pathReward_eq_termI_add_termII`.
* `Papers.arxiv_2305_05829.consumedBefore`, `Papers.arxiv_2305_05829.remCapBefore`,
  `Papers.arxiv_2305_05829.expected_termIReward_eq`.
* `Papers.arxiv_2305_05829.prefixProj`, `Papers.arxiv_2305_05829.bidPrice_eq_sum_condProb`,
  `Papers.arxiv_2305_05829.markov_tower_condProb`,
  `Papers.arxiv_2305_05829.expected_termIIReward_eq`.
* `Papers.arxiv_2305_05829.markov_ineq_consumedBefore`,
  `Papers.arxiv_2305_05829.union_bound_not_canServe`,
  `Papers.arxiv_2305_05829.expectedReward_bidPricePolicy_ge_via_threshold`.

## Source correspondence

* Section 5.1 & Appendix C, `eqn:042902`, `eqn:042906`, `eqn:042907`, `eqn:043002`:
  `termIReward`, `termIIReward`, `pathReward_eq_termI_add_termII`, `expected_termIReward_eq`.
* Appendix C (`lem:lowerbound`, `eqn:043001`): `bidPrice_eq_sum_condProb`,
  `markov_tower_condProb`, `expected_termIIReward_eq`, `markov_ineq_consumedBefore`,
  `union_bound_not_canServe`.
* Appendix C (`eqn:043003`, `eqn:043004`, Main Proof of `lem:lowerbound`):
  `expectedReward_bidPricePolicy_ge_via_threshold`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_05829

/-! ### 1. Threshold Reward Decomposition (`eqn:042902`, `eqn:042906`, `eqn:042907`) -/

section ThresholdDecomposition

variable {S : Type*} (inst : NRMInstance S)

/-- Cumulative consumption `b_{i, t}` of resource `i` strictly before period `t` along sample
path `s` and decisions `x`. -/
noncomputable def consumedBefore (s : Fin inst.T → S) (x : Fin inst.T → Bool)
    (t : ℕ) (i : Fin inst.m) : ℝ :=
  ∑ u : Fin inst.T, if u.1 < t ∧ x u then reqVal inst (inst.typeOf (s u)) i else 0

lemma consumedBefore_def (s : Fin inst.T → S) (x : Fin inst.T → Bool)
    (t : ℕ) (i : Fin inst.m) :
    consumedBefore inst s x t i =
      ∑ u : Fin inst.T, if u.1 < t ∧ x u then reqVal inst (inst.typeOf (s u)) i else 0 := by
  rfl

lemma consumedBefore_nonneg (s : Fin inst.T → S) (x : Fin inst.T → Bool)
    (t : ℕ) (i : Fin inst.m) :
    0 ≤ consumedBefore inst s x t i := by
  rw [consumedBefore_def]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  split_ifs
  · exact reqVal_nonneg inst _ _
  · exact le_rfl

lemma consumedBefore_le_consumedCap (s : Fin inst.T → S) (x : Fin inst.T → Bool)
    (t : ℕ) (i : Fin inst.m) :
    consumedBefore inst s x t i ≤ consumedCap inst s x i := by
  rw [consumedBefore_def, consumedCap_def]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact False.elim (h2 h1.2)
  · exact reqVal_nonneg inst _ _
  · exact le_rfl

/-- Remaining capacity `c_{i, t} = C_i - b_{i, t}` at the beginning of period `t` along sample
path `s` and decisions `x`. -/
noncomputable def remCapBefore (s : Fin inst.T → S) (x : Fin inst.T → Bool)
    (t : ℕ) (i : Fin inst.m) : ℝ :=
  inst.C i - consumedBefore inst s x t i

lemma remCapBefore_def (s : Fin inst.T → S) (x : Fin inst.T → Bool)
    (t : ℕ) (i : Fin inst.m) :
    remCapBefore inst s x t i = inst.C i - consumedBefore inst s x t i := by
  rfl

lemma remCap_prefix_eq_remCapBefore (s : Fin inst.T → S) (x : Fin inst.T → Bool)
    {t : ℕ} (ht : t ≤ inst.T) :
    remCap inst (fun u : Fin t ↦ s ⟨u.1, lt_of_lt_of_le u.2 ht⟩)
      (fun u : Fin t ↦ x ⟨u.1, lt_of_lt_of_le u.2 ht⟩) = remCapBefore inst s x t := by
  ext i
  rw [remCap_def, remCapBefore_def, consumedCap_def, consumedBefore_def]
  congr 1
  have hfilter :
      (∑ u : Fin inst.T, if u.1 < t ∧ x u then reqVal inst (inst.typeOf (s u)) i else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin inst.T ↦ u.1 < t),
          if x u then reqVal inst (inst.typeOf (s u)) i else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u.1 < t <;> by_cases hx : x u = true <;> simp [hu, hx]
  rw [hfilter]
  refine Finset.sum_bij (fun u _ ↦ ⟨u.1, lt_of_lt_of_le u.2 ht⟩)
    (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
    (fun u₁ _ u₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun v hv ↦ ⟨⟨v.1, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

variable [Fintype S]

/-- Term I of the threshold reward decomposition (`eqn:042906`): excess reward above the bid
threshold on served customers. -/
noncomputable def termIReward (s : Fin inst.T → S) (x : Fin inst.T → Bool) : ℝ :=
  ∑ t : Fin inst.T,
    if x t then inst.r (inst.typeOf (s t)) - bidThreshold inst t.1 (inst.typeOf (s t)) (s t)
    else 0

lemma termIReward_def (s : Fin inst.T → S) (x : Fin inst.T → Bool) :
    termIReward inst s x =
      ∑ t : Fin inst.T,
        if x t then inst.r (inst.typeOf (s t)) - bidThreshold inst t.1 (inst.typeOf (s t)) (s t)
        else 0 := by
  rfl

/-- Term II of the threshold reward decomposition (`eqn:042906`): bid-threshold opportunity cost
summed over served customers. -/
noncomputable def termIIReward (s : Fin inst.T → S) (x : Fin inst.T → Bool) : ℝ :=
  ∑ t : Fin inst.T, if x t then bidThreshold inst t.1 (inst.typeOf (s t)) (s t) else 0

lemma termIIReward_def (s : Fin inst.T → S) (x : Fin inst.T → Bool) :
    termIIReward inst s x =
      ∑ t : Fin inst.T, if x t then bidThreshold inst t.1 (inst.typeOf (s t)) (s t) else 0 := by
  rfl

/-- Exact threshold decomposition of path reward (`eqn:042902`, `eqn:042906`). -/
theorem pathReward_eq_termI_add_termII (s : Fin inst.T → S) (x : Fin inst.T → Bool) :
    pathReward inst s x = termIReward inst s x + termIIReward inst s x := by
  rw [pathReward_def, termIReward_def, termIIReward_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

private lemma boolPMF_false_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    boolPMF q hq0 hq1 false ≠ 0 ↔ q ≠ 1 := by
  rw [boolPMF_apply, ne_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨fun h ↦ by linarith, fun h ↦ sub_pos.mpr (lt_of_le_of_ne hq1 h)⟩

omit [Fintype S] in
private lemma prefixPolicyJointPMF_support_prob (π : RandOnlinePolicy inst) :
    ∀ k : ℕ, ∀ q ∈ (prefixPolicyJointPMF inst π k).support, ∀ t : Fin k,
      (q.2 t = true →
        π.prob t.1
          (fun u : Fin (t.1 + 1) ↦ q.1 ⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) t.2⟩)
          (fun u : Fin t.1 ↦ q.2 ⟨u.1, u.2.trans t.2⟩) ≠ 0) ∧
      (q.2 t = false →
        π.prob t.1
          (fun u : Fin (t.1 + 1) ↦ q.1 ⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) t.2⟩)
          (fun u : Fin t.1 ↦ q.2 ⟨u.1, u.2.trans t.2⟩) ≠ 1) := by
  intro k
  induction k with
  | zero =>
    intro _ _ t
    exact Fin.elim0 t
  | succ k ih =>
    cases k with
    | zero =>
      intro ⟨h, d⟩ hq t
      rw [prefixPolicyJointPMF_one, PMF.mem_support_bind_iff] at hq
      obtain ⟨s₀, -, hb₀⟩ := hq
      rw [PMF.mem_support_map_iff] at hb₀
      obtain ⟨b₀, hb₀supp, heq⟩ := hb₀
      have hh : h = fun _ ↦ s₀ := (Prod.ext_iff.mp heq).1.symm
      have hd : d = fun _ ↦ b₀ := (Prod.ext_iff.mp heq).2.symm
      subst hh hd
      have ht0 : t = 0 := Fin.fin_one_eq_zero t
      subst ht0
      have hfn1 : (fun u : Fin (0 + 1) ↦ (fun _ : Fin 1 ↦ s₀)
          ⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) (0 : Fin 1).2⟩) = fun _ ↦ s₀ := rfl
      have hfn2 : (fun u : Fin 0 ↦ (fun _ : Fin 1 ↦ b₀)
          ⟨u.1, u.2.trans (0 : Fin 1).2⟩) = Fin.elim0 :=
        funext fun u ↦ Fin.elim0 u
      dsimp only [Fin.val_zero]
      rw [hfn1, hfn2]
      refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · subst hb
        exact (boolPMF_true_ne_zero (π.prob_nonneg _ _ _) (π.prob_le_one _ _ _)).mp
          ((PMF.mem_support_iff _ _).mp hb₀supp)
      · subst hb
        exact (boolPMF_false_ne_zero (π.prob_nonneg _ _ _) (π.prob_le_one _ _ _)).mp
          ((PMF.mem_support_iff _ _).mp hb₀supp)
    | succ k =>
      intro ⟨h', d'⟩ hq t
      rw [prefixPolicyJointPMF_succ_succ, PMF.mem_support_bind_iff] at hq
      obtain ⟨⟨h, d⟩, hhd, hs'⟩ := hq
      rw [PMF.mem_support_bind_iff] at hs'
      obtain ⟨s', -, hb'⟩ := hs'
      rw [PMF.mem_support_map_iff] at hb'
      obtain ⟨b', hb'supp, heq⟩ := hb'
      have hh : h' = Fin.snoc h s' := (Prod.ext_iff.mp heq).1.symm
      have hd : d' = Fin.snoc d b' := (Prod.ext_iff.mp heq).2.symm
      subst hh hd
      refine Fin.lastCases ?_ (fun j ↦ ?_) t
      · simp only [Fin.val_last, Fin.snoc_last]
        have hfn1 :
            (fun u : Fin (k + 1 + 1) ↦ (Fin.snoc h s' : Fin (k + 2) → S)
              ⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) (Fin.last (k + 1)).2⟩) =
              Fin.snoc h s' := by
          ext u
          rfl
        have hfn2 :
            (fun u : Fin (k + 1) ↦ (Fin.snoc d b' : Fin (k + 2) → Bool)
              ⟨u.1, u.2.trans (Fin.last (k + 1)).2⟩) = d := by
          ext u
          change (Fin.snoc d b' : Fin (k + 2) → Bool) u.castSucc = d u
          simp only [Fin.snoc_castSucc]
        rw [hfn1, hfn2]
        refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
        · subst hb
          exact (boolPMF_true_ne_zero (π.prob_nonneg _ _ _) (π.prob_le_one _ _ _)).mp
            ((PMF.mem_support_iff _ _).mp hb'supp)
        · subst hb
          exact (boolPMF_false_ne_zero (π.prob_nonneg _ _ _) (π.prob_le_one _ _ _)).mp
            ((PMF.mem_support_iff _ _).mp hb'supp)
      · have ihj := ih (h, d) hhd j
        simp only [Fin.val_castSucc, Fin.snoc_castSucc]
        have hfn1 :
            (fun u : Fin (j.1 + 1) ↦ (Fin.snoc h s' : Fin (k + 2) → S)
              ⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) j.castSucc.2⟩) =
              fun u : Fin (j.1 + 1) ↦
                h ⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) j.2⟩ := by
          ext u
          change (Fin.snoc h s' : Fin (k + 2) → S)
            (⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) j.2⟩ : Fin (k + 1)).castSucc =
            h ⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) j.2⟩
          simp only [Fin.snoc_castSucc]
        have hfn2 :
            (fun u : Fin j.1 ↦ (Fin.snoc d b' : Fin (k + 2) → Bool)
              ⟨u.1, u.2.trans j.castSucc.2⟩) =
              fun u : Fin j.1 ↦ d ⟨u.1, u.2.trans j.2⟩ := by
          ext u
          change (Fin.snoc d b' : Fin (k + 2) → Bool)
            (⟨u.1, u.2.trans j.2⟩ : Fin (k + 1)).castSucc = d ⟨u.1, u.2.trans j.2⟩
          simp only [Fin.snoc_castSucc]
        rw [hfn1, hfn2]
        exact ihj

lemma bidPricePolicy_mem_support_iff {p : (Fin inst.T → S) × (Fin inst.T → Bool)}
    (hp : p ∈ (policyJointPMF inst (bidPricePolicy inst)).support) (t : Fin inst.T) :
    p.2 t = true ↔
      canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf (p.1 t)) ∧
        bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t) ≤ inst.r (inst.typeOf (p.1 t)) := by
  rw [policyJointPMF_def] at hp
  have hprob := prefixPolicyJointPMF_support_prob inst (bidPricePolicy inst) inst.T p hp t
  let ht_path : Fin (t.1 + 1) → S :=
    fun u ↦ p.1 ⟨u.1, lt_of_le_of_lt (Nat.le_of_lt_succ u.2) t.2⟩
  let dt_dec : Fin t.1 → Bool := fun u ↦ p.2 ⟨u.1, u.2.trans t.2⟩
  have hlast : ht_path (Fin.last t.1) = p.1 t := rfl
  have hrem : remCap inst (fun u : Fin t.1 ↦ ht_path u.castSucc) dt_dec =
      remCapBefore inst p.1 p.2 t.1 :=
    remCap_prefix_eq_remCapBefore inst p.1 p.2 t.2.le
  refine ⟨fun htrue ↦ ?_, fun hcond ↦ ?_⟩
  · have hnz := hprob.1 htrue
    by_contra hnot
    have hzero := bidPricePolicy_prob_eq_zero_of_lt inst t.2 (h := ht_path) (d := dt_dec) ?_
    · exact hnz hzero
    · rwa [hlast, hrem]
  · have h1 := hcond.1
    have h2 := hcond.2
    rw [← hlast, ← hrem] at h1
    rw [← hlast] at h2
    have hone := bidPricePolicy_prob_eq_one inst t.2 (h := ht_path) (d := dt_dec) h1 h2
    by_contra hfalse
    have hbf : p.2 t = false := Bool.eq_false_iff.mpr hfalse
    exact hprob.2 hbf hone

/-- On the support of `policyJointPMF inst (bidPricePolicy inst)`, Term I equals the sum of
`posPart (r_{j(s_t)} - threshold)` gated by capacity feasibility `canServe` (`eqn:042907`). -/
theorem termIReward_eq_of_mem_support {p : (Fin inst.T → S) × (Fin inst.T → Bool)}
    (hp : p ∈ (policyJointPMF inst (bidPricePolicy inst)).support) :
    termIReward inst p.1 p.2 =
      ∑ t : Fin inst.T,
        (@ite ℝ (canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf (p.1 t)))
            (Classical.propDecidable _) 1 0) *
          posPart (inst.r (inst.typeOf (p.1 t)) -
            bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t)) := by
  classical
  rw [termIReward_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hiff := bidPricePolicy_mem_support_iff inst hp t
  by_cases hcs : canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf (p.1 t))
  · by_cases hthr :
        bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t) ≤ inst.r (inst.typeOf (p.1 t))
    · have hxt : p.2 t = true := hiff.mpr ⟨hcs, hthr⟩
      have hpos :
          posPart (inst.r (inst.typeOf (p.1 t)) -
              bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t)) =
            inst.r (inst.typeOf (p.1 t)) -
              bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t) := by
        rw [posPart_apply]
        exact max_eq_left (sub_nonneg.mpr hthr)
      simp only [hxt, hcs, ↓reduceIte, hpos, one_mul]
    · have hxf : p.2 t = false := Bool.eq_false_iff.mpr fun ht ↦ hthr (hiff.mp ht).2
      have hpos :
          posPart (inst.r (inst.typeOf (p.1 t)) -
              bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t)) = 0 := by
        rw [posPart_apply]
        exact max_eq_right (sub_nonpos.mpr (le_of_not_ge hthr))
      simp only [hxf, Bool.false_eq_true, ↓reduceIte, hcs, hpos, mul_zero]
  · have hxf : p.2 t = false := Bool.eq_false_iff.mpr fun ht ↦ hcs (hiff.mp ht).1
    simp only [hxf, Bool.false_eq_true, ↓reduceIte, hcs, zero_mul]

/-- Expected value of Term I (`eqn:043002`), stratified by `(t, s)` with joint probability
`P(s_t = s ∧ c_t ≥ a_{j(s)})`. -/
theorem expected_termIReward_eq :
    (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst (bidPricePolicy inst) p).toReal * termIReward inst p.1 p.2) =
      ∑ t : Fin inst.T, ∑ s : S,
        posPart (inst.r (inst.typeOf s) - bidThreshold inst t.1 (inst.typeOf s) s) *
          ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
            (policyJointPMF inst (bidPricePolicy inst) p).toReal *
              @ite ℝ (p.1 t = s ∧
                  canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf s))
                (Classical.propDecidable _) 1 0 := by
  classical
  have hsupp :
      (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst (bidPricePolicy inst) p).toReal * termIReward inst p.1 p.2) =
      ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst (bidPricePolicy inst) p).toReal *
          ∑ t : Fin inst.T,
            (if canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf (p.1 t)) then 1
             else 0) *
              posPart (inst.r (inst.typeOf (p.1 t)) -
                bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ (policyJointPMF inst (bidPricePolicy inst)).support
    · rw [termIReward_eq_of_mem_support inst hp]
    · have hp0 : policyJointPMF inst (bidPricePolicy inst) p = 0 := by
        simpa [PMF.mem_support_iff] using hp
      rw [hp0, ENNReal.toReal_zero, zero_mul, zero_mul]
  rw [hsupp]
  calc
    ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst (bidPricePolicy inst) p).toReal *
          ∑ t : Fin inst.T,
            (if canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf (p.1 t)) then 1
             else 0) *
              posPart (inst.r (inst.typeOf (p.1 t)) -
                bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t))
      = ∑ t : Fin inst.T, ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
          (policyJointPMF inst (bidPricePolicy inst) p).toReal *
            ((if canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf (p.1 t)) then 1
              else 0) *
              posPart (inst.r (inst.typeOf (p.1 t)) -
                bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t))) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
    _ = ∑ t : Fin inst.T, ∑ s : S,
          posPart (inst.r (inst.typeOf s) - bidThreshold inst t.1 (inst.typeOf s) s) *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst (bidPricePolicy inst) p).toReal *
                if p.1 t = s ∧ canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf s)
                then 1 else 0 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hfiber : ∀ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst (bidPricePolicy inst) p).toReal *
                ((if canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf (p.1 t)) then 1
                  else 0) *
                  posPart (inst.r (inst.typeOf (p.1 t)) -
                    bidThreshold inst t.1 (inst.typeOf (p.1 t)) (p.1 t))) =
              ∑ s : S, posPart (inst.r (inst.typeOf s) - bidThreshold inst t.1 (inst.typeOf s) s) *
                ((policyJointPMF inst (bidPricePolicy inst) p).toReal *
                  if p.1 t = s ∧ canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf s)
                  then 1 else 0) := by
            intro p
            rw [Finset.sum_eq_single (p.1 t)]
            · simp only [true_and]
              split_ifs <;> ring
            · intro s _ hs
              simp [hs.symm]
            · intro hm
              exact False.elim (hm (Finset.mem_univ _))
          simp_rw [hfiber]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ t : Fin inst.T, ∑ s : S,
          posPart (inst.r (inst.typeOf s) - bidThreshold inst t.1 (inst.typeOf s) s) *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst (bidPricePolicy inst) p).toReal *
                @ite ℝ (p.1 t = s ∧
                    canServe inst (remCapBefore inst p.1 p.2 t.1) (inst.typeOf s))
                  (Classical.propDecidable _) 1 0 := by
          refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦
            congrArg _ (Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_)
          congr 1

end ThresholdDecomposition

/-! ### 2. Multi-Step Bid-Price Expansion and Markov Tower Identity (`lem:lowerbound`) -/

section MarkovTowerAndTermII

variable {S : Type*} [Fintype S] (inst : NRMInstance S)

private lemma condProb_succ_eq_sum_trans (t : ℕ) (s : S) (d : ℕ) (s' : S) :
    condProb inst t s (d + 1) s' =
      ∑ s₁ : S, (inst.trans t s s₁).toReal * condProb inst (t + 1) s₁ d s' := by
  rw [condProb_def, condPMF_step_comm, PMF.bind_apply, tsum_fintype]
  have hne : ∀ s₁ : S, inst.trans t s s₁ * condPMF inst (t + 1) s₁ d s' ≠ ⊤ := fun s₁ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  rw [ENNReal.toReal_sum (fun s₁ _ ↦ hne s₁)]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  rw [ENNReal.toReal_mul, condProb_def]

/-- Multi-step conditional probability expansion (`lem:lowerbound`) of `bidPrice inst k j s`. -/
theorem bidPrice_eq_sum_condProb (k : ℕ) (j : Fin inst.n) (s : S) :
    bidPrice inst k j s =
      ∑ t' : Fin inst.T, if k ≤ t'.1 then
        ∑ s' : S, condProb inst k s (t'.1 - k) s' *
          (if j = inst.typeOf s' then
            posPart (inst.r j - bidThreshold inst t'.1 j s') else 0)
      else 0 := by
  classical
  induction d : inst.T - k generalizing k s with
  | zero =>
    have hk : inst.T ≤ k := Nat.sub_eq_zero_iff_le.mp d
    rw [bidPrice_of_le inst hk]
    symm
    refine Finset.sum_eq_zero fun t' _ ↦ ?_
    exact ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le_of_gt t'.2 (hk.trans hle))
  | succ m ih =>
    have hk : k < inst.T := by omega
    rw [bidPrice_step inst hk]
    have htail :
        (∑ s₁ : S, (inst.trans k s s₁).toReal * bidPrice inst (k + 1) j s₁) =
        ∑ t' : Fin inst.T, if k + 1 ≤ t'.1 then
          ∑ s' : S, condProb inst k s (t'.1 - k) s' *
            (if j = inst.typeOf s' then
              posPart (inst.r j - bidThreshold inst t'.1 j s') else 0)
        else 0 := by
      have hih : ∀ s₁ : S,
          bidPrice inst (k + 1) j s₁ =
            ∑ t' : Fin inst.T, if k + 1 ≤ t'.1 then
              ∑ s' : S, condProb inst (k + 1) s₁ (t'.1 - (k + 1)) s' *
                (if j = inst.typeOf s' then
                  posPart (inst.r j - bidThreshold inst t'.1 j s') else 0)
            else 0 := fun s₁ ↦ ih (k + 1) s₁ (by omega)
      simp_rw [hih, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      by_cases ht : k + 1 ≤ t'.1
      · simp only [ht, ↓reduceIte]
        have hsub : t'.1 - k = (t'.1 - (k + 1)) + 1 := by omega
        calc
          ∑ s₁ : S, (inst.trans k s s₁).toReal *
              ∑ s' : S, condProb inst (k + 1) s₁ (t'.1 - (k + 1)) s' *
                (if j = inst.typeOf s' then
                  posPart (inst.r j - bidThreshold inst t'.1 j s') else 0)
            = ∑ s' : S,
                (∑ s₁ : S, (inst.trans k s s₁).toReal *
                  condProb inst (k + 1) s₁ (t'.1 - (k + 1)) s') *
                  (if j = inst.typeOf s' then
                    posPart (inst.r j - bidThreshold inst t'.1 j s') else 0) := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s' _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun s₁ _ ↦ by ring
          _ = ∑ s' : S, condProb inst k s (t'.1 - k) s' *
                (if j = inst.typeOf s' then
                  posPart (inst.r j - bidThreshold inst t'.1 j s') else 0) := by
                refine Finset.sum_congr rfl fun s' _ ↦ ?_
                rw [hsub, condProb_succ_eq_sum_trans]
      · simp [ht]
    have hhead :
        (if j = inst.typeOf s then posPart (inst.r j - bidThreshold inst k j s) else 0) =
        ∑ s' : S, condProb inst k s (k - k) s' *
          (if j = inst.typeOf s' then
            posPart (inst.r j - bidThreshold inst (⟨k, hk⟩ : Fin inst.T).1 j s') else 0) := by
      rw [Nat.sub_self]
      simp_rw [condProb_zero]
      symm
      refine (Finset.sum_eq_single s ?_ ?_).trans ?_
      · intro s' _ hs'
        rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          fun h ↦ False.elim (hs' h), zero_mul]
      · intro hm
        exact False.elim (hm (Finset.mem_univ _))
      · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          fun h ↦ False.elim (h rfl), one_mul]
    rw [htail]
    have hsplit :
        (∑ t' : Fin inst.T, if k ≤ t'.1 then
          ∑ s' : S, condProb inst k s (t'.1 - k) s' *
            (if j = inst.typeOf s' then
              posPart (inst.r j - bidThreshold inst t'.1 j s') else 0)
          else 0) =
        (∑ t' : Fin inst.T, if k + 1 ≤ t'.1 then
          ∑ s' : S, condProb inst k s (t'.1 - k) s' *
            (if j = inst.typeOf s' then
              posPart (inst.r j - bidThreshold inst t'.1 j s') else 0)
          else 0) +
        ∑ s' : S, condProb inst k s (k - k) s' *
          (if j = inst.typeOf s' then
            posPart (inst.r j - bidThreshold inst (⟨k, hk⟩ : Fin inst.T).1 j s') else 0) := by
      rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin inst.T)) _ (Finset.mem_univ ⟨k, hk⟩)]
      simp only [le_refl, ↓reduceIte]
      congr 1
      have hnotk : ¬ k + 1 ≤ (⟨k, hk⟩ : Fin inst.T).1 := by simp
      rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin inst.T)) _ (Finset.mem_univ ⟨k, hk⟩)]
      simp only [hnotk, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun t' ht' ↦ ?_
      have hne : t' ≠ ⟨k, hk⟩ := (Finset.mem_erase.mp ht').1
      have hvalne : t'.1 ≠ k := fun h ↦ hne (Fin.ext h)
      by_cases h1 : k ≤ t'.1
      · have h2 : k + 1 ≤ t'.1 := Nat.lt_of_le_of_ne h1 hvalne.symm
        simp [h1, h2]
      · have h2 : ¬ k + 1 ≤ t'.1 := fun h ↦ h1 (Nat.le_of_succ_le h)
        simp [h1, h2]
    rw [hsplit, hhead]

private lemma bidThreshold_eq_sum_condProb (u : Fin inst.T) (s_u : S) :
    bidThreshold inst u.1 (inst.typeOf s_u) s_u =
      ∑ t' : Fin inst.T, if u.1 < t'.1 then
        ∑ i : Fin inst.m, (1 / inst.C i) *
          (if i ∈ reqSet inst (inst.typeOf s_u) then (1 : ℝ) else 0) *
            ∑ s' : S, condProb inst u.1 s_u (t'.1 - u.1) s' *
              ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
                posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s'))
      else 0 := by
  classical
  rw [bidThreshold_def]
  have h1 :
      (∑ s₁ : S, (inst.trans u.1 s_u s₁).toReal *
        ∑ i ∈ reqSet inst (inst.typeOf s_u), (1 / inst.C i) *
          ∑ j' ∈ prodSet inst i, bidPrice inst (u.1 + 1) j' s₁) =
      ∑ s₁ : S, (inst.trans u.1 s_u s₁).toReal *
        ∑ i : Fin inst.m, (1 / inst.C i) *
          (if i ∈ reqSet inst (inst.typeOf s_u) then (1 : ℝ) else 0) *
            ∑ t' : Fin inst.T, if u.1 + 1 ≤ t'.1 then
              ∑ s' : S, condProb inst (u.1 + 1) s₁ (t'.1 - (u.1 + 1)) s' *
                ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
                  posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s'))
            else 0 := by
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    congr 1
    have hreq :
        Finset.univ.filter (fun i : Fin inst.m ↦ i ∈ reqSet inst (inst.typeOf s_u)) =
          reqSet inst (inst.typeOf s_u) := by
      ext i
      simp
    have hfilt :
        (∑ i ∈ reqSet inst (inst.typeOf s_u),
          (1 / inst.C i) * ∑ j' ∈ prodSet inst i, bidPrice inst (u.1 + 1) j' s₁) =
        ∑ i : Fin inst.m, (1 / inst.C i) *
          (if i ∈ reqSet inst (inst.typeOf s_u) then (1 : ℝ) else 0) *
            ∑ j' ∈ prodSet inst i, bidPrice inst (u.1 + 1) j' s₁ := by
      conv_lhs => rw [← hreq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hbp :
        (∑ j' ∈ prodSet inst i, bidPrice inst (u.1 + 1) j' s₁) =
        ∑ t' : Fin inst.T, if u.1 + 1 ≤ t'.1 then
          ∑ s' : S, condProb inst (u.1 + 1) s₁ (t'.1 - (u.1 + 1)) s' *
            ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
              posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s'))
        else 0 := by
      simp_rw [bidPrice_eq_sum_condProb]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      by_cases ht : u.1 + 1 ≤ t'.1
      · simp only [ht, ↓reduceIte]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        have heq :
            (∑ j' ∈ prodSet inst i, if j' = inst.typeOf s' then
              posPart (inst.r j' - bidThreshold inst t'.1 j' s') else 0) =
            (if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
              posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') := by
          by_cases hm : inst.typeOf s' ∈ prodSet inst i
          · have hm_req : i ∈ reqSet inst (inst.typeOf s') := by
              rw [mem_reqSet_iff]
              exact (mem_prodSet_iff inst).mp hm
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hm_req)), one_mul]
            refine (Finset.sum_eq_single (inst.typeOf s') ?_ ?_).trans ?_
            · intro j' _ hne
              exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
            · intro hnot
              exact False.elim (hnot hm)
            · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
          · have hm_req : i ∉ reqSet inst (inst.typeOf s') := fun hr ↦
              hm ((mem_prodSet_iff inst).mpr ((mem_reqSet_iff inst).mp hr))
            rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hm_req h)), zero_mul]
            refine Finset.sum_eq_zero fun j' hj' ↦ ?_
            exact ite_eq_right_iff.mpr fun h ↦ False.elim (hm (h ▸ hj'))
        exact heq
      · simp [ht]
    exact hbp
  rw [h1]
  calc
    (∑ s₁ : S, (inst.trans u.1 s_u s₁).toReal *
        ∑ i : Fin inst.m, (1 / inst.C i) *
          (if i ∈ reqSet inst (inst.typeOf s_u) then (1 : ℝ) else 0) *
            ∑ t' : Fin inst.T, if u.1 + 1 ≤ t'.1 then
              ∑ s' : S, condProb inst (u.1 + 1) s₁ (t'.1 - (u.1 + 1)) s' *
                ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
                  posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s'))
            else 0)
      = ∑ t' : Fin inst.T, ∑ i : Fin inst.m, ∑ s₁ : S,
          if u.1 + 1 ≤ t'.1 then
            (1 / inst.C i) * (if i ∈ reqSet inst (inst.typeOf s_u) then (1 : ℝ) else 0) *
              ∑ s' : S, (inst.trans u.1 s_u s₁).toReal *
                condProb inst (u.1 + 1) s₁ (t'.1 - (u.1 + 1)) s' *
                  ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
                    posPart (inst.r (inst.typeOf s') -
                      bidThreshold inst t'.1 (inst.typeOf s') s'))
          else 0 := by
          simp_rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
          by_cases ht : u.1 + 1 ≤ t'.1
          · simp only [ht, ↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ by ring
          · simp only [ht, ↓reduceIte, mul_zero]
    _ = ∑ t' : Fin inst.T, if u.1 < t'.1 then
          ∑ i : Fin inst.m, (1 / inst.C i) *
            (if i ∈ reqSet inst (inst.typeOf s_u) then (1 : ℝ) else 0) *
              ∑ s' : S, condProb inst u.1 s_u (t'.1 - u.1) s' *
                ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
                  posPart (inst.r (inst.typeOf s') -
                    bidThreshold inst t'.1 (inst.typeOf s') s'))
        else 0 := by
          refine Finset.sum_congr rfl fun t' _ ↦ ?_
          by_cases ht : u.1 < t'.1
          · have ht1 : u.1 + 1 ≤ t'.1 := ht
            have hsub : t'.1 - u.1 = (t'.1 - (u.1 + 1)) + 1 := by omega
            simp only [ht, ht1, ↓reduceIte]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [hsub, condProb_succ_eq_sum_trans, Finset.sum_mul]
          · have ht1 : ¬ u.1 + 1 ≤ t'.1 := ht
            simp [ht, ht1]

private lemma sum_toReal_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (q : α → PMF β) (f : β → ℝ) :
    ∑ b : β, ((p.bind q) b).toReal * f b =
      ∑ a : α, (p a).toReal * ∑ b : β, (q a b).toReal * f b := by
  simp only [PMF.bind_apply, tsum_fintype]
  have hne : ∀ (a : α) (b : β), p a * q a b ≠ ⊤ := fun a b ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp_rw [ENNReal.toReal_sum (fun a _ ↦ hne a _), ENNReal.toReal_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma sum_toReal_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (g : α → β) (f : β → ℝ) :
    ∑ b : β, ((p.map g) b).toReal * f b = ∑ a : α, (p a).toReal * f (g a) := by
  rw [← PMF.bind_pure_comp, sum_toReal_bind]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  classical
  calc
    ∑ b : β, ((PMF.pure (g a)) b).toReal * f b
      = ∑ b : β, (if b = g a then (1 : ℝ) else 0) * f b := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [PMF.pure_apply]
        split_ifs <;> simp
    _ = f (g a) := by simp

/-- Restriction of a finite sequence of length `k` to its prefix of length `m ≤ k`. -/
def prefixProj {α : Type*} {k m : ℕ} (hm : m ≤ k) (h : Fin k → α) : Fin m → α :=
  fun i ↦ h ⟨i.1, lt_of_lt_of_le i.2 hm⟩

lemma prefixProj_def {α : Type*} {k m : ℕ} (hm : m ≤ k) (h : Fin k → α) :
    prefixProj hm h = fun i ↦ h ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by
  rfl

@[simp]
lemma prefixProj_apply {α : Type*} {k m : ℕ} (hm : m ≤ k) (h : Fin k → α) (i : Fin m) :
    prefixProj hm h i = h ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := by
  rfl

private lemma prefixProj_rfl {α : Type*} {k : ℕ} {hk : k ≤ k} (h : Fin k → α) :
    prefixProj hk h = h :=
  rfl

private lemma prefixProj_init {α : Type*} {k m : ℕ} (hm : m ≤ k + 1) (h : Fin (k + 2) → α) :
    prefixProj hm (Fin.init h) = prefixProj (hm.trans (Nat.le_succ (k + 1))) h :=
  rfl

private lemma prefixProj_prefixProj {α : Type*} {k m n : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (h : Fin k → α) :
    prefixProj hnm (prefixProj hmk h) = prefixProj (hnm.trans hmk) h :=
  rfl

private lemma sum_prefixPolicyJointPMF_step (π : RandOnlinePolicy inst) (m : ℕ)
    (A : (Fin (m + 1) → S) × (Fin (m + 1) → Bool) → ℝ) (G : S → ℝ) :
    (∑ p : (Fin (m + 2) → S) × (Fin (m + 2) → Bool),
      (prefixPolicyJointPMF inst π (m + 2) p).toReal *
        (A (Fin.init p.1, Fin.init p.2) * G (p.1 (Fin.last (m + 1))))) =
    ∑ p : (Fin (m + 1) → S) × (Fin (m + 1) → Bool),
      (prefixPolicyJointPMF inst π (m + 1) p).toReal *
        (A p * ∑ s' : S, (inst.trans m (p.1 (Fin.last m)) s').toReal * G s') := by
  rw [prefixPolicyJointPMF_succ_succ, sum_toReal_bind]
  refine Finset.sum_congr rfl fun ⟨h, d⟩ _ ↦ ?_
  congr 1
  rw [sum_toReal_bind]
  have hlhs : ∀ s' : S,
      (∑ q : (Fin (m + 2) → S) × (Fin (m + 2) → Bool),
        (((boolPMF (π.prob (m + 1) (Fin.snoc h s') d) (π.prob_nonneg _ _ _)
            (π.prob_le_one _ _ _)).map
            fun b' ↦ (Fin.snoc h s', Fin.snoc d b')) q).toReal *
          (A (Fin.init q.1, Fin.init q.2) * G (q.1 (Fin.last (m + 1))))) =
      A (h, d) * G s' := fun s' ↦ by
    let F : (Fin (m + 2) → S) × (Fin (m + 2) → Bool) → ℝ :=
      fun q ↦ A (Fin.init q.1, Fin.init q.2) * G (q.1 (Fin.last (m + 1)))
    change (∑ q : (Fin (m + 2) → S) × (Fin (m + 2) → Bool),
      (((boolPMF (π.prob (m + 1) (Fin.snoc h s') d) (π.prob_nonneg _ _ _)
          (π.prob_le_one _ _ _)).map
          fun b' ↦ (Fin.snoc h s', Fin.snoc d b')) q).toReal * F q) = A (h, d) * G s'
    rw [sum_toReal_map]
    have hconst : ∀ b' : Bool, F (Fin.snoc h s', Fin.snoc d b') = A (h, d) * G s' := fun b' ↦ by
      dsimp only [F]
      rw [Fin.init_snoc, Fin.init_snoc, Fin.snoc_last]
    simp_rw [hconst, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  simp_rw [hlhs]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ by ring

private lemma sum_prefixPolicyJointPMF_prefix (π : RandOnlinePolicy inst) :
    ∀ k m : ℕ, 1 ≤ m → ∀ (hmk : m ≤ k),
      ∀ F : (Fin m → S) × (Fin m → Bool) → ℝ,
        (∑ p : (Fin k → S) × (Fin k → Bool),
          (prefixPolicyJointPMF inst π k p).toReal *
            F (prefixProj hmk p.1, prefixProj hmk p.2)) =
        ∑ p : (Fin m → S) × (Fin m → Bool),
          (prefixPolicyJointPMF inst π m p).toReal * F p := by
  intro k m hm hmk F
  induction d : k - m generalizing k with
  | zero =>
    have hkm : k = m := le_antisymm (Nat.sub_eq_zero_iff_le.mp d) hmk
    subst hkm
    simp [prefixProj_rfl]
  | succ r ih =>
    have hkge2 : 2 ≤ k := by omega
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hkge2
    subst hn
    have hmk1 : m ≤ n + 1 := by omega
    have hstep := sum_prefixPolicyJointPMF_step inst π n
      (fun q ↦ F (prefixProj hmk1 q.1, prefixProj hmk1 q.2)) (fun _ ↦ 1)
    have h1 : ∀ q : (Fin (n + 1) → S) × (Fin (n + 1) → Bool),
        (∑ s' : S, (inst.trans n (q.1 (Fin.last n)) s').toReal * 1) = 1 := fun q ↦ by
      simp [PMF.sum_toReal_eq_one]
    simp_rw [h1, mul_one] at hstep
    have heq :
        (∑ p : (Fin (n + 2) → S) × (Fin (n + 2) → Bool),
          (prefixPolicyJointPMF inst π (n + 2) p).toReal *
            F (prefixProj hmk p.1, prefixProj hmk p.2)) =
        ∑ p : (Fin (n + 2) → S) × (Fin (n + 2) → Bool),
          (prefixPolicyJointPMF inst π (n + 2) p).toReal *
            F (prefixProj hmk1 (Fin.init p.1), prefixProj hmk1 (Fin.init p.2)) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [prefixProj_init, prefixProj_init]
    rw [heq, hstep, ih (n + 1) hmk1 (by omega)]

private lemma markov_tower_prefix (π : RandOnlinePolicy inst) (u t' : Fin inst.T)
    (f : (Fin (u.1 + 1) → S) × (Fin (u.1 + 1) → Bool) → ℝ) (g : S → ℝ) :
    ∀ m : ℕ, ∀ (hum : u.1 ≤ m) (hmt : m ≤ t'.1),
      (∑ p : (Fin (m + 1) → S) × (Fin (m + 1) → Bool),
        (prefixPolicyJointPMF inst π (m + 1) p).toReal *
          (f (prefixProj (Nat.succ_le_succ hum) p.1, prefixProj (Nat.succ_le_succ hum) p.2) *
            ∑ s'' : S, condProb inst m (p.1 (Fin.last m)) (t'.1 - m) s'' * g s'')) =
      ∑ p : (Fin (t'.1 + 1) → S) × (Fin (t'.1 + 1) → Bool),
        (prefixPolicyJointPMF inst π (t'.1 + 1) p).toReal *
          (f (prefixProj (Nat.succ_le_succ (hum.trans hmt)) p.1,
              prefixProj (Nat.succ_le_succ (hum.trans hmt)) p.2) * g (p.1 (Fin.last t'.1))) := by
  intro m hum hmt
  induction d : t'.1 - m generalizing m with
  | zero =>
    have hmeq : m = t'.1 := le_antisymm hmt (Nat.sub_eq_zero_iff_le.mp d)
    subst hmeq
    simp_rw [condProb_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    refine (Finset.sum_eq_single (p.1 (Fin.last t'.1)) ?_ ?_).trans ?_
    · intro s'' _ hs''
      rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        fun h ↦ False.elim (hs'' h), zero_mul]
    · intro hm
      exact False.elim (hm (Finset.mem_univ _))
    · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
        fun h ↦ False.elim (h rfl), one_mul]
  | succ r ih =>
    have hlt : m < t'.1 := by omega
    have hstep := sum_prefixPolicyJointPMF_step inst π m
      (fun q ↦ f (prefixProj (Nat.succ_le_succ hum) q.1, prefixProj (Nat.succ_le_succ hum) q.2))
      (fun s' ↦ ∑ s'' : S, condProb inst (m + 1) s' (t'.1 - (m + 1)) s'' * g s'')
    have hcond : ∀ q : (Fin (m + 1) → S) × (Fin (m + 1) → Bool),
        (∑ s' : S, (inst.trans m (q.1 (Fin.last m)) s').toReal *
          ∑ s'' : S, condProb inst (m + 1) s' (t'.1 - (m + 1)) s'' * g s'') =
        ∑ s'' : S, condProb inst m (q.1 (Fin.last m)) (t'.1 - m) s'' * g s'' := fun q ↦ by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s'' _ ↦ ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, (by omega : t'.1 - m = (t'.1 - (m + 1)) + 1),
        condProb_succ_eq_sum_trans]
    simp_rw [hcond] at hstep
    rw [← d, ← hstep]
    have hr : t'.1 - (m + 1) = r := by omega
    have ih_next := ih (m + 1) (hum.trans (Nat.le_succ m)) hlt hr
    rw [hr]
    simpa only [prefixProj_init] using ih_next

/-- **Markov tower identity**: for any `π : RandOnlinePolicy inst`, `u.1 < t'.1`, prefix function
`f`, and future-state function `g`, replacing `g (p.1 t')` by the multi-step conditional expectation
`∑ s', condProb inst u.1 (p.1 u) (t'.1 - u.1) s' * g s'` preserves the joint expectation. -/
theorem markov_tower_condProb (π : RandOnlinePolicy inst) {u t' : Fin inst.T} (hut : u.1 < t'.1)
    (f : (Fin (u.1 + 1) → S) × (Fin (u.1 + 1) → Bool) → ℝ) (g : S → ℝ) :
    (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (policyJointPMF inst π p).toReal *
        (f (prefixProj (Nat.succ_le_of_lt u.2) p.1, prefixProj (Nat.succ_le_of_lt u.2) p.2) *
          ∑ s' : S, condProb inst u.1 (p.1 u) (t'.1 - u.1) s' * g s')) =
    ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (policyJointPMF inst π p).toReal *
        (f (prefixProj (Nat.succ_le_of_lt u.2) p.1, prefixProj (Nat.succ_le_of_lt u.2) p.2) *
          g (p.1 t')) := by
  rw [policyJointPMF_def]
  have hl := sum_prefixPolicyJointPMF_prefix inst π inst.T (u.1 + 1) (Nat.succ_pos u.1)
    (Nat.succ_le_of_lt u.2)
    (fun q ↦ f q * ∑ s' : S, condProb inst u.1 (q.1 (Fin.last u.1)) (t'.1 - u.1) s' * g s')
  have hr := sum_prefixPolicyJointPMF_prefix inst π inst.T (t'.1 + 1) (Nat.succ_pos t'.1)
    (Nat.succ_le_of_lt t'.2)
    (fun q ↦ f (prefixProj (Nat.succ_le_succ hut.le) q.1,
        prefixProj (Nat.succ_le_succ hut.le) q.2) * g (q.1 (Fin.last t'.1)))
  have hmid := markov_tower_prefix inst π u t' f g u.1 le_rfl hut.le
  dsimp only at hl hr
  simp only [prefixProj_prefixProj] at hr
  have hlast_u : ∀ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (prefixProj (Nat.succ_le_of_lt u.2) p.1) (Fin.last u.1) = p.1 u := fun _ ↦ rfl
  have hlast_t' : ∀ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (prefixProj (Nat.succ_le_of_lt t'.2) p.1) (Fin.last t'.1) = p.1 t' := fun _ ↦ rfl
  simp_rw [hlast_u] at hl
  simp_rw [hlast_t'] at hr
  simp_rw [prefixProj_rfl] at hmid
  rw [← hl, ← hr] at hmid
  exact hmid

/-- Expected value of Term II (`eqn:043001`), obtained by expanding `bidThreshold`, applying
`markov_tower_condProb`, and switching sums into `(t', s', i)` coordinates. -/
theorem expected_termIIReward_eq (π : RandOnlinePolicy inst) :
    (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal * termIIReward inst p.1 p.2) =
      ∑ t' : Fin inst.T, ∑ s' : S,
        posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
          ∑ i ∈ reqSet inst (inst.typeOf s'), (1 / inst.C i) *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst π p).toReal *
                @ite ℝ (p.1 t' = s') (Classical.propDecidable _)
                  (consumedBefore inst p.1 p.2 t'.1 i) 0 := by
  classical
  rw [show (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (policyJointPMF inst π p).toReal * termIIReward inst p.1 p.2) =
      ∑ u : Fin inst.T, ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal *
          if p.2 u then bidThreshold inst u.1 (inst.typeOf (p.1 u)) (p.1 u) else 0 by
    simp_rw [termIIReward_def, Finset.mul_sum]
    exact Finset.sum_comm]
  have hexp_u : ∀ u : Fin inst.T,
      (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal *
          if p.2 u then bidThreshold inst u.1 (inst.typeOf (p.1 u)) (p.1 u) else 0) =
      ∑ t' : Fin inst.T, if u.1 < t'.1 then
        ∑ i : Fin inst.m, (1 / inst.C i) *
          ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
            (policyJointPMF inst π p).toReal *
              ((if p.2 u ∧ i ∈ reqSet inst (inst.typeOf (p.1 u)) then (1 : ℝ) else 0) *
                ((if i ∈ reqSet inst (inst.typeOf (p.1 t')) then (1 : ℝ) else 0) *
                  posPart (inst.r (inst.typeOf (p.1 t')) -
                    bidThreshold inst t'.1 (inst.typeOf (p.1 t')) (p.1 t'))))
      else 0 := by
    intro u
    have hsplit : ∀ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal *
          (if p.2 u then bidThreshold inst u.1 (inst.typeOf (p.1 u)) (p.1 u) else 0) =
        ∑ t' : Fin inst.T, if u.1 < t'.1 then
          ∑ i : Fin inst.m, (1 / inst.C i) *
            ((policyJointPMF inst π p).toReal *
              ((if p.2 u ∧ i ∈ reqSet inst (inst.typeOf (p.1 u)) then (1 : ℝ) else 0) *
                ∑ s' : S, condProb inst u.1 (p.1 u) (t'.1 - u.1) s' *
                  ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
                    posPart (inst.r (inst.typeOf s') -
                      bidThreshold inst t'.1 (inst.typeOf s') s'))))
        else 0 := by
      intro p
      rw [bidThreshold_eq_sum_condProb inst u (p.1 u)]
      by_cases hpu : p.2 u = true
      · simp only [hpu, ↓reduceIte, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ reqSet inst (inst.typeOf (p.1 u))
          · simp only [hi, ↓reduceIte, one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ by ring
          · simp only [hi, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
        · rw [mul_zero]
      · simp only [hpu, Bool.false_eq_true, ↓reduceIte, false_and, zero_mul, mul_zero,
          Finset.sum_const_zero, ite_self]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ ↦ ?_
    by_cases hut : u.1 < t'.1
    · simp only [hut, ↓reduceIte]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      have hmt := markov_tower_condProb inst π hut
        (fun q ↦
          if q.2 (Fin.last u.1) ∧ i ∈ reqSet inst (inst.typeOf (q.1 (Fin.last u.1))) then 1 else 0)
        (fun s' ↦
          (if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
            posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s'))
      dsimp only at hmt
      exact hmt
    · simp [hut]
  simp_rw [hexp_u]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  have hmove :
      (∑ u : Fin inst.T, if u.1 < t'.1 then
        ∑ i : Fin inst.m, (1 / inst.C i) *
          ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
            (policyJointPMF inst π p).toReal *
              ((if p.2 u ∧ i ∈ reqSet inst (inst.typeOf (p.1 u)) then (1 : ℝ) else 0) *
                ((if i ∈ reqSet inst (inst.typeOf (p.1 t')) then (1 : ℝ) else 0) *
                  posPart (inst.r (inst.typeOf (p.1 t')) -
                    bidThreshold inst t'.1 (inst.typeOf (p.1 t')) (p.1 t'))))
        else 0) =
      ∑ i : Fin inst.m, (1 / inst.C i) *
        ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
          (policyJointPMF inst π p).toReal *
            (consumedBefore inst p.1 p.2 t'.1 i *
              ((if i ∈ reqSet inst (inst.typeOf (p.1 t')) then (1 : ℝ) else 0) *
                posPart (inst.r (inst.typeOf (p.1 t')) -
                  bidThreshold inst t'.1 (inst.typeOf (p.1 t')) (p.1 t')))) := by
    calc
      (∑ u : Fin inst.T, if u.1 < t'.1 then
          ∑ i : Fin inst.m, (1 / inst.C i) *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst π p).toReal *
                ((if p.2 u ∧ i ∈ reqSet inst (inst.typeOf (p.1 u)) then (1 : ℝ) else 0) *
                  ((if i ∈ reqSet inst (inst.typeOf (p.1 t')) then (1 : ℝ) else 0) *
                    posPart (inst.r (inst.typeOf (p.1 t')) -
                      bidThreshold inst t'.1 (inst.typeOf (p.1 t')) (p.1 t'))))
          else 0)
        = ∑ u : Fin inst.T, ∑ i : Fin inst.m, (1 / inst.C i) *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              if u.1 < t'.1 then
                (policyJointPMF inst π p).toReal *
                  ((if p.2 u ∧ i ∈ reqSet inst (inst.typeOf (p.1 u)) then (1 : ℝ) else 0) *
                    ((if i ∈ reqSet inst (inst.typeOf (p.1 t')) then (1 : ℝ) else 0) *
                      posPart (inst.r (inst.typeOf (p.1 t')) -
                        bidThreshold inst t'.1 (inst.typeOf (p.1 t')) (p.1 t'))))
              else 0 := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            split_ifs <;> simp
      _ = ∑ i : Fin inst.m, (1 / inst.C i) *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst π p).toReal *
                ((∑ u : Fin inst.T, if u.1 < t'.1 ∧ p.2 u then
                    reqVal inst (inst.typeOf (p.1 u)) i else 0) *
                  ((if i ∈ reqSet inst (inst.typeOf (p.1 t')) then (1 : ℝ) else 0) *
                    posPart (inst.r (inst.typeOf (p.1 t')) -
                      bidThreshold inst t'.1 (inst.typeOf (p.1 t')) (p.1 t')))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases hu : u.1 < t'.1
            · by_cases hpu : p.2 u = true
              · simp only [hu, hpu, ↓reduceIte, true_and, reqVal_apply, mem_reqSet_iff]
              · simp [hu, hpu]
            · simp [hu]
      _ = ∑ i : Fin inst.m, (1 / inst.C i) *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst π p).toReal *
                (consumedBefore inst p.1 p.2 t'.1 i *
                  ((if i ∈ reqSet inst (inst.typeOf (p.1 t')) then (1 : ℝ) else 0) *
                    posPart (inst.r (inst.typeOf (p.1 t')) -
                      bidThreshold inst t'.1 (inst.typeOf (p.1 t')) (p.1 t')))) := by
            simp_rw [consumedBefore_def]
  rw [hmove]
  have hfib : ∀ i : Fin inst.m, ∀ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (policyJointPMF inst π p).toReal *
        (consumedBefore inst p.1 p.2 t'.1 i *
          ((if i ∈ reqSet inst (inst.typeOf (p.1 t')) then (1 : ℝ) else 0) *
            posPart (inst.r (inst.typeOf (p.1 t')) -
              bidThreshold inst t'.1 (inst.typeOf (p.1 t')) (p.1 t')))) =
      ∑ s' : S, posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
        ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
          ((policyJointPMF inst π p).toReal *
            if p.1 t' = s' then consumedBefore inst p.1 p.2 t'.1 i else 0)) := by
    intro i p
    rw [Finset.sum_eq_single (p.1 t')]
    · simp only [↓reduceIte]
      ring
    · intro s' _ hs'
      simp [hs'.symm]
    · intro hm
      exact False.elim (hm (Finset.mem_univ _))
  simp_rw [hfib]
  calc
    (∑ i : Fin inst.m, (1 / inst.C i) *
        ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool), ∑ s' : S,
          posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
            ((if i ∈ reqSet inst (inst.typeOf s') then (1 : ℝ) else 0) *
              ((policyJointPMF inst π p).toReal *
                if p.1 t' = s' then consumedBefore inst p.1 p.2 t'.1 i else 0)))
      = ∑ s' : S, posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
          ∑ i : Fin inst.m,
            if i ∈ reqSet inst (inst.typeOf s') then
              (1 / inst.C i) * ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
                (policyJointPMF inst π p).toReal *
                  if p.1 t' = s' then consumedBefore inst p.1 p.2 t'.1 i else 0
            else 0 := by
          simp_rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ reqSet inst (inst.typeOf s')
          · simp only [hi, ↓reduceIte, one_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ by ring
          · simp only [hi, ↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero]
    _ = ∑ s' : S, posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
          ∑ i ∈ reqSet inst (inst.typeOf s'), (1 / inst.C i) *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst π p).toReal *
                if p.1 t' = s' then consumedBefore inst p.1 p.2 t'.1 i else 0 := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i
          simp

end MarkovTowerAndTermII

/-! ### 3. Markov's Inequality, Union Bound, and Main Proof (`lem:lowerbound`) -/

section MainThresholdProof

variable {S : Type*} [Fintype S] (inst : NRMInstance S)

private lemma sum_policyJointPMF_eq_marginalProb (π : RandOnlinePolicy inst)
    (t : Fin inst.T) (s' : S) :
    (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (policyJointPMF inst π p).toReal *
        @ite ℝ (p.1 t = s') (Classical.propDecidable _) 1 0) =
      marginalProb inst t.1 s' := by
  classical
  have h1 :
      (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal * if p.1 t = s' then 1 else 0) =
      ∑ h : Fin inst.T → S,
        (((policyJointPMF inst π).map Prod.fst) h).toReal * if h t = s' then 1 else 0 :=
    (sum_toReal_map (policyJointPMF inst π) Prod.fst (fun h ↦ if h t = s' then 1 else 0)).symm
  rw [h1, policyJointPMF_map_fst]
  have h2 :
      (∑ h : Fin inst.T → S, (pathPMF inst h).toReal * if h t = s' then 1 else 0) =
      ∑ s : S, (((pathPMF inst).map (fun h ↦ h t)) s).toReal * if s = s' then 1 else 0 :=
    (sum_toReal_map (pathPMF inst) (fun h ↦ h t) (fun s ↦ if s = s' then 1 else 0)).symm
  rw [h2, pathPMF_eval]
  refine (Finset.sum_eq_single s' ?_ ?_).trans ?_
  · intro s _ hs
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hs h)), mul_zero]
  · intro hm
    exact False.elim (hm (Finset.mem_univ _))
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), mul_one, marginalProb_def]

omit [Fintype S] in
private lemma remCapBefore_nonneg_of_mem_support (π : RandOnlinePolicy inst)
    {p : (Fin inst.T → S) × (Fin inst.T → Bool)} (hp : p ∈ (policyJointPMF inst π).support)
    (t : ℕ) (i : Fin inst.m) :
    0 ≤ remCapBefore inst p.1 p.2 t i := by
  rw [remCapBefore_def, sub_nonneg]
  exact (consumedBefore_le_consumedCap inst p.1 p.2 t i).trans
    (policyJointPMF_support_capacity inst π hp i)

omit [Fintype S] in
private lemma isInt_remCapBefore (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k)
    (s : Fin inst.T → S) (x : Fin inst.T → Bool) (t : ℕ) (i : Fin inst.m) :
    ∃ z : ℤ, remCapBefore inst s x t i = z := by
  have hint : ∀ S' : Finset (Fin inst.T),
      ∃ z : ℤ, (∑ u ∈ S', if u.1 < t ∧ x u then reqVal inst (inst.typeOf (s u)) i else 0) = z := by
    intro S'
    induction S' using Finset.induction_on with
    | empty =>
      exact ⟨0, by simp⟩
    | @insert u S' hu ih =>
      obtain ⟨z, hz⟩ := ih
      rw [Finset.sum_insert hu, hz]
      split_ifs
      · rw [reqVal_apply]
        split_ifs
        · exact ⟨1 + z, by push_cast; ring⟩
        · exact ⟨z, by ring⟩
      · exact ⟨z, by ring⟩
  obtain ⟨k, -, hk⟩ := hCint i
  obtain ⟨z, hz⟩ := hint Finset.univ
  refine ⟨(k : ℤ) - z, ?_⟩
  rw [remCapBefore_def, consumedBefore_def, hk, hz]
  push_cast
  ring

/-- **Markov's inequality (`eqn:043001`)**: for each resource `i` with `C_i > 0`, the joint
probability `P(s_{t'} = s' ∧ c_{i, t'} ≤ 0)` is bounded by
`E[1_{s_{t'} = s'} · b_{i, t'}] / C_i`. -/
theorem markov_ineq_consumedBefore (π : RandOnlinePolicy inst)
    (hCpos : ∀ i : Fin inst.m, 0 < inst.C i)
    (t' : Fin inst.T) (s' : S) (i : Fin inst.m) :
    (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (policyJointPMF inst π p).toReal *
        @ite ℝ (p.1 t' = s' ∧ remCapBefore inst p.1 p.2 t'.1 i ≤ 0)
          (Classical.propDecidable _) 1 0) ≤
    (1 / inst.C i) *
      ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal *
          @ite ℝ (p.1 t' = s') (Classical.propDecidable _)
            (consumedBefore inst p.1 p.2 t'.1 i) 0 := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have h1 :
      (policyJointPMF inst π p).toReal *
        ((1 / inst.C i) * if p.1 t' = s' then consumedBefore inst p.1 p.2 t'.1 i else 0) =
      (1 / inst.C i) * ((policyJointPMF inst π p).toReal *
        if p.1 t' = s' then consumedBefore inst p.1 p.2 t'.1 i else 0) := by ring
  rw [← h1]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  by_cases hs : p.1 t' = s'
  · simp only [hs, true_and, ↓reduceIte]
    by_cases hc : remCapBefore inst p.1 p.2 t'.1 i ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)]
      rw [remCapBefore_def, sub_nonpos] at hc
      calc
        (1 : ℝ) = (1 / inst.C i) * inst.C i := by
          rw [one_div, inv_mul_cancel₀ (hCpos i).ne']
        _ ≤ (1 / inst.C i) * consumedBefore inst p.1 p.2 t'.1 i :=
          mul_le_mul_of_nonneg_left hc (one_div_nonneg.mpr (hCpos i).le)
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hc h)]
      exact mul_nonneg (one_div_nonneg.mpr (hCpos i).le) (consumedBefore_nonneg inst p.1 p.2 t'.1 i)
  · simp [hs]

/-- **Union bound (`eqn:043001`)**: under positive integer capacities,
`∑_{i ∈ 𝒜_{j(s')}} P(s_{t'} = s' ∧ c_{i, t'} ≤ 0) ≥ P(s_{t'} = s' ∧ ¬ canServe c_{t'} (j(s')))`.
-/
theorem union_bound_not_canServe (π : RandOnlinePolicy inst)
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k)
    (t' : Fin inst.T) (s' : S) :
    (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
      (policyJointPMF inst π p).toReal *
        @ite ℝ (p.1 t' = s' ∧ ¬ canServe inst (remCapBefore inst p.1 p.2 t'.1) (inst.typeOf s'))
          (Classical.propDecidable _) 1 0) ≤
    ∑ i ∈ reqSet inst (inst.typeOf s'),
      ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal *
          @ite ℝ (p.1 t' = s' ∧ remCapBefore inst p.1 p.2 t'.1 i ≤ 0)
            (Classical.propDecidable _) 1 0 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hp : p ∈ (policyJointPMF inst π).support
  · rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    by_cases hcond :
        p.1 t' = s' ∧ ¬ canServe inst (remCapBefore inst p.1 p.2 t'.1) (inst.typeOf s')
    · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ False.elim (h hcond)]
      have hnn := remCapBefore_nonneg_of_mem_support inst π hp t'.1
      have hnot : ¬ ∀ i ∈ reqSet inst (inst.typeOf s'),
          1 ≤ remCapBefore inst p.1 p.2 t'.1 i := by
        rw [← canServe_iff_reqSet inst hnn]
        exact hcond.2
      push Not at hnot
      obtain ⟨i, hi, hlt⟩ := hnot
      obtain ⟨z, hz⟩ := isInt_remCapBefore inst hCint p.1 p.2 t'.1 i
      have h0z : (0 : ℝ) ≤ z := hz ▸ hnn i
      have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h0z
      have hz1 : z < 1 := by
        rw [hz] at hlt
        exact_mod_cast hlt
      have hzeq : z = 0 := by omega
      have hle0 : remCapBefore inst p.1 p.2 t'.1 i ≤ 0 := by
        rw [hz, hzeq, Int.cast_zero]
      have hsingle :
          (1 : ℝ) ≤ @ite ℝ (p.1 t' = s' ∧ remCapBefore inst p.1 p.2 t'.1 i ≤ 0)
            (Classical.propDecidable _) 1 0 := by
        rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          fun h ↦ False.elim (h ⟨hcond.1, hle0⟩)]
      exact hsingle.trans (Finset.single_le_sum (f := fun i' ↦
          @ite ℝ (p.1 t' = s' ∧ remCapBefore inst p.1 p.2 t'.1 i' ≤ 0)
            (Classical.propDecidable _) 1 0)
        (fun i' _ ↦ by
          by_cases h1 : p.1 t' = s' ∧ remCapBefore inst p.1 p.2 t'.1 i' ≤ 0
          · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
              fun hn ↦ False.elim (hn h1)]
            norm_num
          · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
              fun hy ↦ False.elim (h1 hy)]) hi)
    · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr fun h ↦ False.elim (hcond h)]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      by_cases h1 : p.1 t' = s' ∧ remCapBefore inst p.1 p.2 t'.1 i ≤ 0
      · rw [@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          fun hn ↦ False.elim (hn h1)]
        norm_num
      · rw [@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _ |>.mpr
          fun hy ↦ False.elim (h1 hy)]
  · have hp0 : policyJointPMF inst π p = 0 := by
      simpa [PMF.mem_support_iff] using hp
    simp [hp0]

/-- **Main Proof of Lemma 2 (`lem:lowerbound`, `eqn:043003`–`eqn:043004`)**: under positive integer
capacities, the expected total reward collected by `bidPricePolicy inst` is at least
`∑ s, p_1(s) ∑ j, ν^1_j(s)`. -/
theorem expectedReward_bidPricePolicy_ge_via_threshold
    (hCint : ∀ i : Fin inst.m, ∃ k : ℕ, 0 < k ∧ inst.C i = k) :
    ∑ s : S, (inst.initDist s).toReal * ∑ j : Fin inst.n, bidPrice inst 0 j s ≤
      expectedReward inst (bidPricePolicy inst) := by
  classical
  have hCpos : ∀ i : Fin inst.m, 0 < inst.C i := fun i ↦ by
    obtain ⟨k, hk, hCk⟩ := hCint i
    rw [hCk]
    exact_mod_cast hk
  let π := bidPricePolicy inst
  have hdecomp :
      expectedReward inst π =
        (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
          (policyJointPMF inst π p).toReal * termIReward inst p.1 p.2) +
        (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
          (policyJointPMF inst π p).toReal * termIIReward inst p.1 p.2) := by
    rw [expectedReward_def]
    simp_rw [pathReward_eq_termI_add_termII, mul_add, Finset.sum_add_distrib]
  have hII_ge :
      (∑ t' : Fin inst.T, ∑ s' : S,
        posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
          ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
            (policyJointPMF inst π p).toReal *
              if p.1 t' = s' ∧ ¬ canServe inst (remCapBefore inst p.1 p.2 t'.1) (inst.typeOf s')
              then 1 else 0) ≤
      ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
        (policyJointPMF inst π p).toReal * termIIReward inst p.1 p.2 := by
    rw [expected_termIIReward_eq]
    refine Finset.sum_le_sum fun t' _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (posPart_nonneg _)
    have hmarkov :
        (∑ i ∈ reqSet inst (inst.typeOf s'),
          ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
            (policyJointPMF inst π p).toReal *
              if p.1 t' = s' ∧ remCapBefore inst p.1 p.2 t'.1 i ≤ 0 then 1 else 0) ≤
        ∑ i ∈ reqSet inst (inst.typeOf s'), (1 / inst.C i) *
          ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
            (policyJointPMF inst π p).toReal *
              if p.1 t' = s' then consumedBefore inst p.1 p.2 t'.1 i else 0 :=
      Finset.sum_le_sum fun i _ ↦ by convert markov_ineq_consumedBefore inst π hCpos t' s' i
    have hunion :
        (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
          (policyJointPMF inst π p).toReal *
            if p.1 t' = s' ∧ ¬ canServe inst (remCapBefore inst p.1 p.2 t'.1) (inst.typeOf s')
            then 1 else 0) ≤
        ∑ i ∈ reqSet inst (inst.typeOf s'),
          ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
            (policyJointPMF inst π p).toReal *
              if p.1 t' = s' ∧ remCapBefore inst p.1 p.2 t'.1 i ≤ 0 then 1 else 0 := by
      convert union_bound_not_canServe inst π hCint t' s'
    exact hunion.trans hmarkov
  have hcomb :
      (∑ t' : Fin inst.T, ∑ s' : S,
        marginalProb inst t'.1 s' *
          posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s')) ≤
      expectedReward inst π := by
    rw [hdecomp]
    have hI :
        (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
          (policyJointPMF inst π p).toReal * termIReward inst p.1 p.2) =
        ∑ t' : Fin inst.T, ∑ s' : S,
          posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
            ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
              (policyJointPMF inst π p).toReal *
                if p.1 t' = s' ∧ canServe inst (remCapBefore inst p.1 p.2 t'.1) (inst.typeOf s')
                then 1 else 0 := by
      convert expected_termIReward_eq inst
    have hsum_ge :
        (∑ t' : Fin inst.T, ∑ s' : S,
          posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
            marginalProb inst t'.1 s') ≤
        (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
          (policyJointPMF inst π p).toReal * termIReward inst p.1 p.2) +
        (∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
          (policyJointPMF inst π p).toReal * termIIReward inst p.1 p.2) := by
      have hid :
          (∑ t' : Fin inst.T, ∑ s' : S,
            posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
              marginalProb inst t'.1 s') =
          (∑ t' : Fin inst.T, ∑ s' : S,
            posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
              ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
                (policyJointPMF inst π p).toReal *
                  if p.1 t' = s' ∧ canServe inst (remCapBefore inst p.1 p.2 t'.1) (inst.typeOf s')
                  then 1 else 0) +
          (∑ t' : Fin inst.T, ∑ s' : S,
            posPart (inst.r (inst.typeOf s') - bidThreshold inst t'.1 (inst.typeOf s') s') *
              ∑ p : (Fin inst.T → S) × (Fin inst.T → Bool),
                (policyJointPMF inst π p).toReal *
                  if p.1 t' = s' ∧
                      ¬ canServe inst (remCapBefore inst p.1 p.2 t'.1) (inst.typeOf s')
                  then 1 else 0) := by
        simp_rw [← Finset.sum_add_distrib, ← mul_add, ← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl fun t' _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
        congr 1
        rw [← sum_policyJointPMF_eq_marginalProb inst π t' s']
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hs : p.1 t' = s'
        · by_cases hc : canServe inst (remCapBefore inst p.1 p.2 t'.1) (inst.typeOf s')
          · simp only [hs, hc, true_and, not_true_eq_false, ↓reduceIte, add_zero, mul_one]
          · simp only [hs, hc, true_and, not_false_eq_true, ↓reduceIte, zero_add, mul_one]
        · simp only [hs, false_and, ↓reduceIte, add_zero, mul_zero]
      rw [hid, ← hI]
      exact add_le_add le_rfl hII_ge
    refine le_trans ?_ hsum_ge
    refine Finset.sum_le_sum fun t' _ ↦ Finset.sum_le_sum fun s' _ ↦ ?_
    rw [mul_comm]
  rw [bidPrice_sum_eq_sum_posPart]
  exact hcomb

end MainThresholdProof

attribute [nolint defsWithUnderscore]
  consumedBefore remCapBefore prefixProj

end Papers.arxiv_2305_05829
