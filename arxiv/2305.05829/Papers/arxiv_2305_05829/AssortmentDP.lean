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

public import Papers.arxiv_2305_05829.LinearApproxLP

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Choice-Based Assortment Model, Dynamic Program, and Linear-Approximation LP

This module formalizes the choice-based assortment extension (Section 6, Assumption `assump:assort`,
backward DP `eqn:Assortbackward`, linear-approximation LP `lp:AssortADP`, and Lemma `lem:AssortUB`
with Appendix D `lp:AssortDP`) of Jiashuo Jiang's *"Constant Approximation for Network Revenue
Management with Markovian-Correlated Customer Arrivals"* (`arXiv:2305.05829v3`):

1. **Choice-based assortment instance (`AssortInstance`) and substitutability (`assump:assort`)**:
   null product `0` with zero reward and zero consumption, downward-closed feasible assortments
   containing `0`, unit-sum nonnegative choice probabilities `phi`, substitutability under insertion
   and general subset antitonicity `phi_antitone_subset`, and bridge `toNRMInstance`.
2. **Causal assortment policies (`AssortOnlinePolicy`) and joint trajectory PMF**:
   `choicePMF`, `assortPolicyJointPMF`, pathwise capacity support invariant
   `assortPolicyJointPMF_support_capacity`, and `assortExpectedReward`.
3. **Assortment backward DP (`eqn:Assortbackward`) and verification**:
   `assortPolicyValFrom`, `assortDpVal`, `assortExpectedReward_le_dpVal`, `assortDpGreedyPolicy`,
   `assortDpGreedy_expectedReward_eq_dpVal`, and `assortOptReward`.
4. **Assortment exact DP LP (`lp:AssortDP`), relaxed LP (`lp:AssortADP`), and `lem:AssortUB`**:
   `IsAssortDPFeasible`, `assortDpLPVal_eq_optReward`, `IsAssortADPFeasible`, `assortAdpObj`,
   `assortAdpLPVal`, `exists_isAssortADPFeasible`, and `assortOptReward_le_adpLPVal`.

## Source correspondence

* Section 6 (`sec:Choicemodel`), Assumption 1 (`assump:assort`): `AssortInstance`,
  `phi_antitone_subset`.
* Equation `eqn:Assortbackward`: `assortDpVal`, `assortDpVal_step`, `assortExpectedReward_le_dpVal`,
  `assortDpGreedy_expectedReward_eq_dpVal`.
* Appendix D (`lp:AssortDP`), Section 6 (`lp:AssortADP`, `Ob:AssortADP`, `const:AssortADP`), and
  Lemma `lem:AssortUB`: `IsAssortDPFeasible`, `assortDpLPVal_eq_optReward`, `IsAssortADPFeasible`,
  `assortOptReward_le_adpObj`, `assortOptReward_le_adpLPVal`.

## Formalization Notes

None for Assumption 1 (`assump:assort`), `eqn:Assortbackward`, `lp:AssortADP`, or `lem:AssortUB`
(with the physical capacity domain `0 ≤ c_i ≤ C_i` made explicit in `IsAssortDPFeasible`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2305_05829

/-! ### 1. Choice-Based Assortment Instance and Assumption 1 (`assump:assort`) -/

/-- A choice-based network revenue management assortment instance over a state space `S`.
Product `0` represents the null (no-purchase) option with `r 0 = 0` and `a 0 i = false`,
required to belong to every feasible assortment `A ∈ ℱ`. -/
@[ext]
structure AssortInstance (S : Type*) where
  /-- Number of discrete arrival periods `T`. -/
  T : ℕ
  /-- Number of resources `m`. -/
  m : ℕ
  /-- Number of non-null products `n` (total `n + 1` products including null product `0`). -/
  n : ℕ
  /-- Initial resource capacities `C : Fin m → ℝ`. -/
  C : Fin m → ℝ
  /-- Nonnegativity of initial capacities (`C_i ≥ 0`). -/
  hC : ∀ i, 0 ≤ C i
  /-- Product rewards `r : Fin (n + 1) → ℝ`. -/
  r : Fin (n + 1) → ℝ
  /-- Null product `0` yields zero reward. -/
  hr0 : r 0 = 0
  /-- Binary resource-consumption matrix: `a j i = true` iff product `j` uses one unit of `i`. -/
  a : Fin (n + 1) → Fin m → Bool
  /-- Null product `0` consumes no resources. -/
  ha0 : ∀ i, a 0 i = false
  /-- Collection `ℱ` of feasible assortments. -/
  feasible : Set (Finset (Fin (n + 1)))
  /-- The singleton null assortment `{0}` is feasible. -/
  feasible_null : {0} ∈ feasible
  /-- Every feasible assortment contains the null product `0`. -/
  mem_null_of_feasible : ∀ A ∈ feasible, (0 : Fin (n + 1)) ∈ A
  /-- Downward closure (`assump:assort`): subsets containing `0` of feasible sets are feasible. -/
  feasible_subset : ∀ {A B}, A ∈ feasible → (0 : Fin (n + 1)) ∈ B → B ⊆ A → B ∈ feasible
  /-- Choice probability `φ_j(A, s)` of purchasing `j` given assortment `A` and state `s`. -/
  phi : Finset (Fin (n + 1)) → S → Fin (n + 1) → ℝ
  /-- Nonnegativity of choice probabilities. -/
  phi_nonneg : ∀ A s j, 0 ≤ phi A s j
  /-- Products outside `A` have zero choice probability. -/
  phi_eq_zero_of_not_mem : ∀ A s j, j ∉ A → phi A s j = 0
  /-- Choice probabilities over a feasible assortment sum to `1`. -/
  phi_sum_one : ∀ A s, A ∈ feasible → ∑ j ∈ A, phi A s j = 1
  /-- Substitutability (`assump:assort`): adding `j'` does not increase `φ_j(A, s)` for `j ∈ A`. -/
  phi_substitutable : ∀ A s j j', A ∈ feasible → insert j' A ∈ feasible →
    j ∈ A → j' ∉ A → phi (insert j' A) s j ≤ phi A s j
  /-- Initial state distribution `p_1` over `S`. -/
  initDist : PMF S
  /-- Time-inhomogeneous transition distribution `p_t(s, ·)` at period `t`. -/
  trans : ℕ → S → PMF S

section AssortHelpers

variable {S : Type*} (inst : AssortInstance S)

/-- Canonical `NRMInstance` skeleton associated with an `AssortInstance`, preserving `T`, `m`,
`n + 1`, capacities `C`, rewards `r`, consumption matrix `a`, and Markov chain `(initDist, trans)`
with dummy `typeOf := fun _ ↦ 0`. -/
@[expose]
def toNRMInstance : NRMInstance S where
  T := inst.T
  m := inst.m
  n := inst.n + 1
  C := inst.C
  hC := inst.hC
  r := inst.r
  a := inst.a
  typeOf := fun _ ↦ 0
  initDist := inst.initDist
  trans := inst.trans

/-- Unit consumption indicator `a_{j,i} ∈ {0, 1}` as a real number. -/
noncomputable def assortReqVal (j : Fin (inst.n + 1)) (i : Fin inst.m) : ℝ :=
  reqVal (toNRMInstance inst) j i

lemma assortReqVal_def (j : Fin (inst.n + 1)) (i : Fin inst.m) :
    assortReqVal inst j i = reqVal (toNRMInstance inst) j i := by rfl

@[simp, grind =] lemma assortReqVal_apply (j : Fin (inst.n + 1)) (i : Fin inst.m) :
    assortReqVal inst j i = if inst.a j i then 1 else 0 :=
  reqVal_apply (toNRMInstance inst) j i

lemma assortReqVal_zero (i : Fin inst.m) : assortReqVal inst 0 i = 0 := by
  rw [assortReqVal_apply, inst.ha0 i]; rfl

/-- Resource set `𝒜_j` required by product `j`. -/
noncomputable def assortReqSet (j : Fin (inst.n + 1)) : Finset (Fin inst.m) :=
  reqSet (toNRMInstance inst) j

lemma assortReqSet_def (j : Fin (inst.n + 1)) :
    assortReqSet inst j = reqSet (toNRMInstance inst) j := by rfl

@[simp, grind =] lemma mem_assortReqSet_iff {j : Fin (inst.n + 1)} {i : Fin inst.m} :
    i ∈ assortReqSet inst j ↔ inst.a j i = true :=
  mem_reqSet_iff (toNRMInstance inst)

/-- Product set `ℬ_i` consuming resource `i`. -/
noncomputable def assortProdSet (i : Fin inst.m) : Finset (Fin (inst.n + 1)) :=
  prodSet (toNRMInstance inst) i

lemma assortProdSet_def (i : Fin inst.m) :
    assortProdSet inst i = prodSet (toNRMInstance inst) i := by rfl

@[simp, grind =] lemma mem_assortProdSet_iff {i : Fin inst.m} {j : Fin (inst.n + 1)} :
    j ∈ assortProdSet inst i ↔ inst.a j i = true :=
  mem_prodSet_iff (toNRMInstance inst)

/-- Maximum number of distinct resources `L = max_j |𝒜_j|` used by any product. -/
noncomputable def assortMaxResources : ℕ := maxResources (toNRMInstance inst)

lemma assortMaxResources_def : assortMaxResources inst = maxResources (toNRMInstance inst) := by rfl

lemma card_assortReqSet_le_assortMaxResources (j : Fin (inst.n + 1)) :
    (assortReqSet inst j).card ≤ assortMaxResources inst :=
  card_reqSet_le_maxResources (toNRMInstance inst) j

/-- Remaining capacity check `c ≥ a_j` for serving product `j`. -/
noncomputable def assortCanServe (c : Fin inst.m → ℝ) (j : Fin (inst.n + 1)) : Prop :=
  canServe (toNRMInstance inst) c j

lemma assortCanServe_def (c : Fin inst.m → ℝ) (j : Fin (inst.n + 1)) :
    assortCanServe inst c j = canServe (toNRMInstance inst) c j := by rfl

@[simp, grind =] lemma assortCanServe_iff {c : Fin inst.m → ℝ} {j : Fin (inst.n + 1)} :
    assortCanServe inst c j ↔ ∀ i : Fin inst.m, assortReqVal inst j i ≤ c i :=
  canServe_iff (toNRMInstance inst)

lemma assortCanServe_zero {c : Fin inst.m → ℝ} :
    assortCanServe inst c 0 ↔ ∀ i : Fin inst.m, 0 ≤ c i := by
  simp only [assortCanServe_iff, assortReqVal_zero]

/-- Remaining capacity vector `c - a_j` after serving product `j`. -/
noncomputable def assortConsumeCap (c : Fin inst.m → ℝ) (j : Fin (inst.n + 1)) :
    Fin inst.m → ℝ :=
  consumeCap (toNRMInstance inst) c j

lemma assortConsumeCap_def (c : Fin inst.m → ℝ) (j : Fin (inst.n + 1)) :
    assortConsumeCap inst c j = consumeCap (toNRMInstance inst) c j := by rfl

@[simp, grind =] lemma assortConsumeCap_apply (c : Fin inst.m → ℝ) (j : Fin (inst.n + 1))
    (i : Fin inst.m) :
    assortConsumeCap inst c j i = c i - assortReqVal inst j i :=
  consumeCap_apply (toNRMInstance inst) c j i

/-- Valid remaining capacity domain `0 ≤ c_i ≤ C_i`. -/
def assortInCapRange (c : Fin inst.m → ℝ) : Prop := InCapRange (toNRMInstance inst) c

lemma assortInCapRange_def (c : Fin inst.m → ℝ) :
    assortInCapRange inst c = InCapRange (toNRMInstance inst) c := by rfl

@[simp, grind =] lemma assortInCapRange_iff {c : Fin inst.m → ℝ} :
    assortInCapRange inst c ↔ ∀ i : Fin inst.m, 0 ≤ c i ∧ c i ≤ inst.C i :=
  inCapRange_iff (toNRMInstance inst)

lemma assortInCapRange_init : assortInCapRange inst inst.C := inCapRange_init (toNRMInstance inst)

lemma assortInCapRange_consumeCap {c : Fin inst.m → ℝ} {j : Fin (inst.n + 1)}
    (hc : assortInCapRange inst c) (hcs : assortCanServe inst c j) :
    assortInCapRange inst (assortConsumeCap inst c j) :=
  inCapRange_consumeCap (toNRMInstance inst) hc hcs

/-- Cumulative resource consumption along a prefix of purchased products `d`. -/
noncomputable def assortConsumedCap {t : ℕ} (d : Fin t → Fin (inst.n + 1)) (i : Fin inst.m) : ℝ :=
  ∑ u : Fin t, assortReqVal inst (d u) i

lemma assortConsumedCap_def {t : ℕ} (d : Fin t → Fin (inst.n + 1)) (i : Fin inst.m) :
    assortConsumedCap inst d i = ∑ u : Fin t, assortReqVal inst (d u) i := by rfl

lemma assortConsumedCap_zero (d : Fin 0 → Fin (inst.n + 1)) (i : Fin inst.m) :
    assortConsumedCap inst d i = 0 := by simp [assortConsumedCap_def]

lemma assortConsumedCap_snoc {t : ℕ} (d : Fin t → Fin (inst.n + 1))
    (j : Fin (inst.n + 1)) (i : Fin inst.m) :
    assortConsumedCap inst (Fin.snoc d j) i =
      assortConsumedCap inst d i + assortReqVal inst j i := by
  rw [assortConsumedCap_def, Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

/-- Remaining resource capacities `c_t = C - b_t` after prefix purchases `d`. -/
noncomputable def assortRemCap {t : ℕ} (d : Fin t → Fin (inst.n + 1)) (i : Fin inst.m) : ℝ :=
  inst.C i - assortConsumedCap inst d i

lemma assortRemCap_def {t : ℕ} (d : Fin t → Fin (inst.n + 1)) (i : Fin inst.m) :
    assortRemCap inst d i = inst.C i - assortConsumedCap inst d i := by rfl

@[simp, grind =] lemma assortRemCap_zero (d : Fin 0 → Fin (inst.n + 1)) :
    assortRemCap inst d = inst.C := by
  ext i; rw [assortRemCap_def, assortConsumedCap_zero, sub_zero]

lemma assortRemCap_snoc {t : ℕ} (d : Fin t → Fin (inst.n + 1)) (j : Fin (inst.n + 1)) :
    assortRemCap inst (Fin.snoc d j) = assortConsumeCap inst (assortRemCap inst d) j := by
  ext i; simp [assortRemCap_def, assortConsumedCap_snoc, assortConsumeCap_apply]; ring

/-- Capacity-constrained assortment family `ℱ(c) ⊆ ℱ` (`eqn:Assortbackward`): assortments in `ℱ`
whose products all satisfy remaining capacity constraints `c ≥ a_j`. -/
def assortFeasibleCap (c : Fin inst.m → ℝ) (A : Finset (Fin (inst.n + 1))) : Prop :=
  A ∈ inst.feasible ∧ ∀ j ∈ A, assortCanServe inst c j

lemma assortFeasibleCap_def (c : Fin inst.m → ℝ) (A : Finset (Fin (inst.n + 1))) :
    assortFeasibleCap inst c A = (A ∈ inst.feasible ∧ ∀ j ∈ A, assortCanServe inst c j) := by rfl

@[simp, grind =] lemma assortFeasibleCap_iff {c : Fin inst.m → ℝ}
    {A : Finset (Fin (inst.n + 1))} :
    assortFeasibleCap inst c A ↔ A ∈ inst.feasible ∧ ∀ j ∈ A, assortCanServe inst c j := by rfl

lemma assortFeasibleCap_null {c : Fin inst.m → ℝ} (hc : ∀ i, 0 ≤ c i) :
    assortFeasibleCap inst c {0} := by
  refine ⟨inst.feasible_null, fun j hj ↦ ?_⟩
  rw [Finset.mem_singleton.mp hj, assortCanServe_zero]; exact hc

lemma assortFeasibleCap_feasible {c : Fin inst.m → ℝ} {A : Finset (Fin (inst.n + 1))}
    (h : assortFeasibleCap inst c A) : A ∈ inst.feasible := (assortFeasibleCap_iff inst).mp h |>.1

lemma assortFeasibleCap_canServe {c : Fin inst.m → ℝ} {A : Finset (Fin (inst.n + 1))}
    (h : assortFeasibleCap inst c A) {j : Fin (inst.n + 1)} (hj : j ∈ A) :
    assortCanServe inst c j := (assortFeasibleCap_iff inst).mp h |>.2 j hj

/-- Finite collection of capacity-feasible assortments `ℱ(c)` as a `Finset`. -/
noncomputable def assortFeasSets (c : Fin inst.m → ℝ) : Finset (Finset (Fin (inst.n + 1))) := by
  classical exact Finset.univ.filter (assortFeasibleCap inst c)

lemma assortFeasSets_def (c : Fin inst.m → ℝ) :
    assortFeasSets inst c =
      @Finset.filter _ (assortFeasibleCap inst c) (Classical.decPred _) Finset.univ := by
  classical rw [assortFeasSets]

@[simp, grind =] lemma mem_assortFeasSets_iff {c : Fin inst.m → ℝ}
    {A : Finset (Fin (inst.n + 1))} :
    A ∈ assortFeasSets inst c ↔ assortFeasibleCap inst c A := by
  classical simp [assortFeasSets_def]

lemma assortFeasSets_nonempty {c : Fin inst.m → ℝ} (hc : ∀ i, 0 ≤ c i) :
    (assortFeasSets inst c).Nonempty :=
  ⟨{0}, (mem_assortFeasSets_iff inst).mpr (assortFeasibleCap_null inst hc)⟩

/-- General substitutability (`assump:assort`): if `B ∈ ℱ`, `0 ∈ A`, and `A ⊆ B`, then
`φ_j(B, s) ≤ φ_j(A, s)` for every `j ∈ A`. -/
theorem phi_antitone_subset {A B : Finset (Fin (inst.n + 1))} {s : S} {j : Fin (inst.n + 1)}
    (hB : B ∈ inst.feasible) (h0A : (0 : Fin (inst.n + 1)) ∈ A) (hAB : A ⊆ B) (hjA : j ∈ A) :
    inst.phi B s j ≤ inst.phi A s j := by
  induction hk : (B \ A).card generalizing A with
  | zero =>
    have hBA : B ⊆ A := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
    rw [Finset.Subset.antisymm hAB hBA]
  | succ k ih =>
    have hne : (B \ A).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j', hj'⟩ := hne
    obtain ⟨hj'B, hj'A⟩ := Finset.mem_sdiff.mp hj'
    let A' := insert j' A
    have h0A' : (0 : Fin (inst.n + 1)) ∈ A' := Finset.mem_insert_of_mem h0A
    have hA'B : A' ⊆ B := Finset.insert_subset hj'B hAB
    have hjA' : j ∈ A' := Finset.mem_insert_of_mem hjA
    have hdiff : B \ A' = (B \ A).erase j' := by
      ext x
      simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have hcard : (B \ A').card = k := by
      rw [hdiff, Finset.card_erase_of_mem hj', hk]
      omega
    have hA : A ∈ inst.feasible := inst.feasible_subset hB h0A hAB
    have hA' : A' ∈ inst.feasible := inst.feasible_subset hB h0A' hA'B
    exact (ih h0A' hA'B hjA' hcard).trans (inst.phi_substitutable A s j j' hA hA' hjA hj'A)

end AssortHelpers

/-! ### 2. Causal Assortment Policies and Joint Trajectory PMF -/

section AssortPolicies

variable {S : Type*} (inst : AssortInstance S)

/-- Customer choice distribution `j ~ φ_·(A, s)` on `Fin (inst.n + 1)` given a feasible
assortment `A` and state `s`. -/
noncomputable def choicePMF (A : Finset (Fin (inst.n + 1))) (hA : A ∈ inst.feasible) (s : S) :
    PMF (Fin (inst.n + 1)) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (inst.phi A s j)) <| by
    have hsub :
        (∑ j : Fin (inst.n + 1), ENNReal.ofReal (inst.phi A s j)) =
          ∑ j ∈ A, ENNReal.ofReal (inst.phi A s j) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ A) fun j _ hjA ↦ ?_
      rw [inst.phi_eq_zero_of_not_mem A s j hjA, ENNReal.ofReal_zero]
    rw [hsub, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ inst.phi_nonneg A s j),
      inst.phi_sum_one A s hA, ENNReal.ofReal_one]

@[simp, grind =]
lemma choicePMF_apply (A : Finset (Fin (inst.n + 1))) (hA : A ∈ inst.feasible) (s : S)
    (j : Fin (inst.n + 1)) :
    (choicePMF inst A hA s j).toReal = inst.phi A s j := by
  rw [choicePMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (inst.phi_nonneg A s j)]

lemma mem_of_mem_support_choicePMF {A : Finset (Fin (inst.n + 1))} {hA : A ∈ inst.feasible}
    {s : S} {j : Fin (inst.n + 1)} (hj : j ∈ (choicePMF inst A hA s).support) : j ∈ A := by
  by_contra hjA
  have h0 : choicePMF inst A hA s j = 0 := by
    rw [choicePMF, PMF.ofFintype_apply, inst.phi_eq_zero_of_not_mem A s j hjA, ENNReal.ofReal_zero]
  exact ((PMF.mem_support_iff _ _).mp hj) h0

/-- A causal online assortment policy: at period `t < T`, given state prefix
`h : Fin (t + 1) → S` and prior purchase choices `d : Fin t → Fin (inst.n + 1)`, offers an
assortment `assort t h d ∈ ℱ(c_t)` whenever remaining capacity `c_t = assortRemCap inst d ≥ 0`. -/
structure AssortOnlinePolicy where
  /-- Offered assortment `A_t(s_0..s_t, j_0..j_{t-1})`. -/
  assort : (t : ℕ) → (Fin (t + 1) → S) → (Fin t → Fin (inst.n + 1)) →
    Finset (Fin (inst.n + 1))
  /-- Capacity feasibility: whenever `t < T` and `c_t ≥ 0`, `assort t h d ∈ ℱ(c_t)`. -/
  assort_feasible : ∀ t < inst.T, ∀ h d,
    (∀ i, 0 ≤ assortRemCap inst d i) →
      assortFeasibleCap inst (assortRemCap inst d) (assort t h d)

/-- Conditional customer choice PMF induced by policy `π` at period `t`, defaulting to `PMF.pure 0`
outside the horizon or under negative remaining capacity. -/
noncomputable def assortPolicyChoicePMF (π : AssortOnlinePolicy inst)
    (t : ℕ) (h : Fin (t + 1) → S) (d : Fin t → Fin (inst.n + 1)) :
    PMF (Fin (inst.n + 1)) := by
  classical
  exact if hok : t < inst.T ∧ ∀ i, 0 ≤ assortRemCap inst d i then
    choicePMF inst (π.assort t h d)
      (assortFeasibleCap_feasible inst (π.assort_feasible t hok.1 h d hok.2))
      (h (Fin.last t))
  else PMF.pure 0

lemma assortPolicyChoicePMF_eq (π : AssortOnlinePolicy inst)
    {t : ℕ} (ht : t < inst.T) (h : Fin (t + 1) → S) {d : Fin t → Fin (inst.n + 1)}
    (hc : ∀ i, 0 ≤ assortRemCap inst d i) :
    assortPolicyChoicePMF inst π t h d =
      choicePMF inst (π.assort t h d)
        (assortFeasibleCap_feasible inst (π.assort_feasible t ht h d hc))
        (h (Fin.last t)) := by
  classical
  rw [assortPolicyChoicePMF]
  split_ifs with hok
  · rfl
  · exact False.elim (hok ⟨ht, hc⟩)

/-- Joint prefix distribution over state paths and realized customer purchases
`((Fin k → S) × (Fin k → Fin (inst.n + 1)))`. -/
noncomputable def assortPrefixPolicyJointPMF (π : AssortOnlinePolicy inst) :
    (k : ℕ) → PMF ((Fin k → S) × (Fin k → Fin (inst.n + 1)))
  | 0 => PMF.pure (Fin.elim0, Fin.elim0)
  | 1 =>
    inst.initDist.bind fun s₀ ↦
      (assortPolicyChoicePMF inst π 0 (fun _ ↦ s₀) Fin.elim0).map
        fun j₀ ↦ ((fun _ ↦ s₀), (fun _ ↦ j₀))
  | k + 2 =>
    (assortPrefixPolicyJointPMF π (k + 1)).bind fun ⟨h, d⟩ ↦
      (inst.trans k (h (Fin.last k))).bind fun s' ↦
        let h' := Fin.snoc h s'
        (assortPolicyChoicePMF inst π (k + 1) h' d).map fun j' ↦ (h', Fin.snoc d j')

lemma assortPrefixPolicyJointPMF_zero (π : AssortOnlinePolicy inst) :
    assortPrefixPolicyJointPMF inst π 0 = PMF.pure (Fin.elim0, Fin.elim0) := by
  rw [assortPrefixPolicyJointPMF.eq_def]

lemma assortPrefixPolicyJointPMF_one (π : AssortOnlinePolicy inst) :
    assortPrefixPolicyJointPMF inst π 1 =
      inst.initDist.bind fun s₀ ↦
        (assortPolicyChoicePMF inst π 0 (fun _ ↦ s₀) Fin.elim0).map
          fun j₀ ↦ ((fun _ ↦ s₀), (fun _ ↦ j₀)) := by
  rw [assortPrefixPolicyJointPMF.eq_def]

lemma assortPrefixPolicyJointPMF_succ_succ (π : AssortOnlinePolicy inst) (k : ℕ) :
    assortPrefixPolicyJointPMF inst π (k + 2) =
      (assortPrefixPolicyJointPMF inst π (k + 1)).bind fun ⟨h, d⟩ ↦
        (inst.trans k (h (Fin.last k))).bind fun s' ↦
          let h' := Fin.snoc h s'
          (assortPolicyChoicePMF inst π (k + 1) h' d).map fun j' ↦ (h', Fin.snoc d j') := by
  rw [assortPrefixPolicyJointPMF.eq_def]

/-- Joint trajectory-choice distribution `assortPolicyJointPMF inst π` on
`(Fin inst.T → S) × (Fin inst.T → Fin (inst.n + 1))`. -/
noncomputable def assortPolicyJointPMF (π : AssortOnlinePolicy inst) :
    PMF ((Fin inst.T → S) × (Fin inst.T → Fin (inst.n + 1))) :=
  assortPrefixPolicyJointPMF inst π inst.T

lemma assortPolicyJointPMF_def (π : AssortOnlinePolicy inst) :
    assortPolicyJointPMF inst π = assortPrefixPolicyJointPMF inst π inst.T := by
  rfl

private lemma assortPrefixPolicyJointPMF_support_capacity (π : AssortOnlinePolicy inst) :
    ∀ k ≤ inst.T, ∀ p ∈ (assortPrefixPolicyJointPMF inst π k).support,
      ∀ i : Fin inst.m, assortConsumedCap inst p.2 i ≤ inst.C i := by
  intro k
  induction k with
  | zero =>
    intro _ ⟨h, d⟩ _ i
    rw [assortConsumedCap_zero]
    exact inst.hC i
  | succ k ih =>
    cases k with
    | zero =>
      intro hkT ⟨h, d⟩ hp i
      rw [assortPrefixPolicyJointPMF_one, PMF.mem_support_bind_iff] at hp
      obtain ⟨s₀, -, hj⟩ := hp
      rw [PMF.mem_support_map_iff] at hj
      obtain ⟨j₀, hj₀, heq⟩ := hj
      have hd : d = fun _ ↦ j₀ := (Prod.ext_iff.mp heq).2.symm
      subst hd
      have hrc0 : ∀ i', 0 ≤ assortRemCap inst Fin.elim0 i' := fun i' ↦ by
        rw [assortRemCap_zero]
        exact inst.hC i'
      rw [assortPolicyChoicePMF_eq inst π hkT _ hrc0] at hj₀
      have hmem := mem_of_mem_support_choicePMF inst hj₀
      have hserve := assortFeasibleCap_canServe inst
        (π.assort_feasible 0 hkT (fun _ ↦ s₀) Fin.elim0 hrc0) hmem
      have hi := (assortCanServe_iff inst).mp hserve i
      rw [assortRemCap_zero] at hi
      simpa [assortConsumedCap_def, Fin.sum_univ_one] using hi
    | succ k =>
      intro hkT ⟨h', d'⟩ hp i
      rw [assortPrefixPolicyJointPMF_succ_succ, PMF.mem_support_bind_iff] at hp
      obtain ⟨⟨h, d⟩, hhd, hs'⟩ := hp
      rw [PMF.mem_support_bind_iff] at hs'
      obtain ⟨s', -, hj'⟩ := hs'
      rw [PMF.mem_support_map_iff] at hj'
      obtain ⟨j', hj'supp, heq⟩ := hj'
      have hd : d' = Fin.snoc d j' := (Prod.ext_iff.mp heq).2.symm
      subst hd
      have hprev : ∀ i', assortConsumedCap inst d i' ≤ inst.C i' :=
        ih (Nat.le_of_succ_le hkT) (h, d) hhd
      have hrc : ∀ i', 0 ≤ assortRemCap inst d i' := fun i' ↦
        sub_nonneg.mpr (hprev i')
      rw [assortPolicyChoicePMF_eq inst π hkT _ hrc] at hj'supp
      have hmem := mem_of_mem_support_choicePMF inst hj'supp
      have hserve := assortFeasibleCap_canServe inst
        (π.assort_feasible (k + 1) hkT (Fin.snoc h s') d hrc) hmem
      have hi := (assortCanServe_iff inst).mp hserve i
      rw [assortRemCap_def] at hi
      rw [assortConsumedCap_snoc]
      linarith

/-- Every sample path and purchase realization in the support of `assortPolicyJointPMF inst π`
satisfies the capacity constraints `∑_t a_{j_t, i} ≤ C_i`. -/
theorem assortPolicyJointPMF_support_capacity (π : AssortOnlinePolicy inst)
    {p : (Fin inst.T → S) × (Fin inst.T → Fin (inst.n + 1))}
    (hp : p ∈ (assortPolicyJointPMF inst π).support) (i : Fin inst.m) :
    assortConsumedCap inst p.2 i ≤ inst.C i :=
  assortPrefixPolicyJointPMF_support_capacity inst π inst.T le_rfl p hp i

/-- Total collected reward along realized customer purchases `x : Fin inst.T → Fin (inst.n + 1)`. -/
noncomputable def assortPathReward (x : Fin inst.T → Fin (inst.n + 1)) : ℝ :=
  ∑ t : Fin inst.T, inst.r (x t)

lemma assortPathReward_def (x : Fin inst.T → Fin (inst.n + 1)) :
    assortPathReward inst x = ∑ t : Fin inst.T, inst.r (x t) := by
  rfl

/-- Expected total reward collected by causal assortment policy `π`. -/
noncomputable def assortExpectedReward [Fintype S] (π : AssortOnlinePolicy inst) : ℝ :=
  ∑ p : (Fin inst.T → S) × (Fin inst.T → Fin (inst.n + 1)),
    (assortPolicyJointPMF inst π p).toReal * assortPathReward inst p.2

lemma assortExpectedReward_def [Fintype S] (π : AssortOnlinePolicy inst) :
    assortExpectedReward inst π =
      ∑ p : (Fin inst.T → S) × (Fin inst.T → Fin (inst.n + 1)),
        (assortPolicyJointPMF inst π p).toReal * assortPathReward inst p.2 := by
  rfl

private lemma sum_choicePMF_mul {A : Finset (Fin (inst.n + 1))} (hA : A ∈ inst.feasible) (s : S)
    (f : Fin (inst.n + 1) → ℝ) :
    ∑ j : Fin (inst.n + 1), (choicePMF inst A hA s j).toReal * f j =
      ∑ j ∈ A, inst.phi A s j * f j := by
  simp_rw [choicePMF_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ A) fun j _ hjA ↦ ?_
  rw [inst.phi_eq_zero_of_not_mem A s j hjA, zero_mul]

end AssortPolicies

/-! ### 3. Assortment Backward DP (`eqn:Assortbackward`) and Verification -/

section AssortDP

variable {S : Type*} (inst : AssortInstance S)

private noncomputable def assortPrefixReward {t : ℕ} (d : Fin t → Fin (inst.n + 1)) : ℝ :=
  ∑ u : Fin t, inst.r (d u)

private lemma assortPrefixReward_zero (d : Fin 0 → Fin (inst.n + 1)) :
    assortPrefixReward inst d = 0 := by
  simp [assortPrefixReward]

private lemma assortPrefixReward_snoc {t : ℕ} (d : Fin t → Fin (inst.n + 1))
    (j : Fin (inst.n + 1)) :
    assortPrefixReward inst (Fin.snoc d j) = assortPrefixReward inst d + inst.r j := by
  rw [assortPrefixReward, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rfl

/-- Conditional expected remaining reward of assortment policy `π` from period `k` onward,
given state prefix `h : Fin (k + 1) → S` and prior purchases `d : Fin k → Fin (inst.n + 1)`. -/
noncomputable def assortPolicyValFrom [Fintype S] (π : AssortOnlinePolicy inst)
    (k : ℕ) (h : Fin (k + 1) → S) (d : Fin k → Fin (inst.n + 1)) : ℝ := by
  classical
  exact if hk : k < inst.T then
    if hc : ∀ i, 0 ≤ assortRemCap inst d i then
      let A := π.assort k h d
      let s := h (Fin.last k)
      ∑ j ∈ A, inst.phi A s j * (inst.r j +
        ∑ s' : S, (inst.trans k s s').toReal *
          assortPolicyValFrom π (k + 1) (Fin.snoc h s') (Fin.snoc d j))
    else 0
  else 0
termination_by inst.T - k

lemma assortPolicyValFrom_of_le [Fintype S] (π : AssortOnlinePolicy inst)
    {k : ℕ} (hk : inst.T ≤ k) (h : Fin (k + 1) → S) (d : Fin k → Fin (inst.n + 1)) :
    assortPolicyValFrom inst π k h d = 0 := by
  rw [assortPolicyValFrom]
  exact dite_eq_right_iff.mpr fun hlt ↦ False.elim (not_le_of_gt hlt hk)

lemma assortPolicyValFrom_of_not_nonneg [Fintype S] (π : AssortOnlinePolicy inst)
    {k : ℕ} (h : Fin (k + 1) → S) {d : Fin k → Fin (inst.n + 1)}
    (hc : ¬ ∀ i, 0 ≤ assortRemCap inst d i) :
    assortPolicyValFrom inst π k h d = 0 := by
  classical
  rw [assortPolicyValFrom]
  by_cases hk : k < inst.T
  · rw [dite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hk)),
      dite_eq_right_iff.mpr (fun hy ↦ False.elim (hc hy))]
  · exact dite_eq_right_iff.mpr (fun hy ↦ False.elim (hk hy))

lemma assortPolicyValFrom_step [Fintype S] (π : AssortOnlinePolicy inst)
    {k : ℕ} (hk : k < inst.T) (h : Fin (k + 1) → S) {d : Fin k → Fin (inst.n + 1)}
    (hc : ∀ i, 0 ≤ assortRemCap inst d i) :
    assortPolicyValFrom inst π k h d =
      let A := π.assort k h d
      let s := h (Fin.last k)
      ∑ j ∈ A, inst.phi A s j * (inst.r j +
        ∑ s' : S, (inst.trans k s s').toReal *
          assortPolicyValFrom inst π (k + 1) (Fin.snoc h s') (Fin.snoc d j)) := by
  classical
  conv_lhs => rw [assortPolicyValFrom]
  rw [dite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hk)),
    dite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hc))]

private noncomputable def assortPreDecisionPMF (π : AssortOnlinePolicy inst) :
    (k : ℕ) → PMF ((Fin (k + 1) → S) × (Fin k → Fin (inst.n + 1)))
  | 0 => inst.initDist.map fun s₀ ↦ (fun _ ↦ s₀, Fin.elim0)
  | k + 1 =>
    (assortPrefixPolicyJointPMF inst π (k + 1)).bind fun ⟨h, d⟩ ↦
      (inst.trans k (h (Fin.last k))).map fun s' ↦ (Fin.snoc h s', d)

private lemma assortPrefixPolicyJointPMF_succ_eq_preDecisionPMF
    (π : AssortOnlinePolicy inst) (k : ℕ) :
    assortPrefixPolicyJointPMF inst π (k + 1) =
      (assortPreDecisionPMF inst π k).bind fun q ↦
        (assortPolicyChoicePMF inst π k q.1 q.2).map fun j ↦ (q.1, Fin.snoc q.2 j) := by
  cases k with
  | zero =>
    rw [assortPrefixPolicyJointPMF_one, assortPreDecisionPMF, PMF.bind_map]
    refine congr_arg _ (funext fun s₀ ↦ ?_)
    dsimp [Function.comp]
    refine congr_arg (fun g ↦ PMF.map g _) (funext fun j ↦ ?_)
    refine Prod.ext rfl (funext fun i ↦ ?_)
    rw [Subsingleton.elim i (Fin.last 0)]
    dsimp only []
    rw [Fin.snoc_last]
  | succ k =>
    rw [assortPrefixPolicyJointPMF_succ_succ, assortPreDecisionPMF, PMF.bind_bind]
    refine congr_arg _ (funext fun ⟨h, d⟩ ↦ ?_)
    rw [PMF.bind_map]
    rfl

private lemma assortPreDecisionPMF_support_capacity (π : AssortOnlinePolicy inst) :
    ∀ k ≤ inst.T, ∀ q ∈ (assortPreDecisionPMF inst π k).support,
      ∀ i : Fin inst.m, assortConsumedCap inst q.2 i ≤ inst.C i := by
  intro k hkT q hq i
  cases k with
  | zero =>
    rw [assortPreDecisionPMF, PMF.mem_support_map_iff] at hq
    obtain ⟨s₀, -, heq⟩ := hq
    have hq2 : q.2 = Fin.elim0 := (Prod.ext_iff.mp heq).2.symm
    rw [hq2, assortConsumedCap_zero]
    exact inst.hC i
  | succ k =>
    rw [assortPreDecisionPMF, PMF.mem_support_bind_iff] at hq
    obtain ⟨⟨h, d⟩, hhd, hs'⟩ := hq
    rw [PMF.mem_support_map_iff] at hs'
    obtain ⟨s', -, heq⟩ := hs'
    have hq2 : q.2 = d := (Prod.ext_iff.mp heq).2.symm
    rw [hq2]
    exact assortPrefixPolicyJointPMF_support_capacity inst π (k + 1) hkT (h, d) hhd i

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
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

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

private lemma assortPrefixReward_split [Fintype S] (π : AssortOnlinePolicy inst) :
    ∀ k ≤ inst.T,
      (if _ : k < inst.T then
        ∑ q : (Fin (k + 1) → S) × (Fin k → Fin (inst.n + 1)),
          (assortPreDecisionPMF inst π k q).toReal * assortPolicyValFrom inst π k q.1 q.2
      else 0) +
      ∑ p : (Fin k → S) × (Fin k → Fin (inst.n + 1)),
          (assortPrefixPolicyJointPMF inst π k p).toReal * assortPrefixReward inst p.2 =
        assortExpectedReward inst π := by
  classical
  intro k hk
  induction d : inst.T - k generalizing k with
  | zero =>
    have hkT : k = inst.T := le_antisymm hk (Nat.sub_eq_zero_iff_le.mp d)
    subst hkT
    simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
    rfl
  | succ m ih =>
    have hklt : k < inst.T := by omega
    have hkd : inst.T - (k + 1) = m := by omega
    have ih_next := ih (k + 1) hklt hkd
    have hexpand :
        ∑ p : (Fin (k + 1) → S) × (Fin (k + 1) → Fin (inst.n + 1)),
          (assortPrefixPolicyJointPMF inst π (k + 1) p).toReal *
            assortPrefixReward inst p.2 =
        ∑ p : (Fin k → S) × (Fin k → Fin (inst.n + 1)),
          (assortPrefixPolicyJointPMF inst π k p).toReal * assortPrefixReward inst p.2 +
        ∑ q : (Fin (k + 1) → S) × (Fin k → Fin (inst.n + 1)),
          (assortPreDecisionPMF inst π k q).toReal *
            ∑ j : Fin (inst.n + 1),
              (assortPolicyChoicePMF inst π k q.1 q.2 j).toReal * inst.r j := by
      rw [assortPrefixPolicyJointPMF_succ_eq_preDecisionPMF, sum_toReal_bind]
      have hmap_inner : ∀ q : (Fin (k + 1) → S) × (Fin k → Fin (inst.n + 1)),
          ∑ b' : (Fin (k + 1) → S) × (Fin (k + 1) → Fin (inst.n + 1)),
            (((assortPolicyChoicePMF inst π k q.1 q.2).map
              (fun j ↦ (q.1, Fin.snoc q.2 j))) b').toReal *
              assortPrefixReward inst b'.2 =
          assortPrefixReward inst q.2 +
            ∑ j : Fin (inst.n + 1),
              (assortPolicyChoicePMF inst π k q.1 q.2 j).toReal * inst.r j := by
        intro ⟨h, d⟩
        rw [sum_toReal_map]
        simp_rw [assortPrefixReward_snoc, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one, one_mul]
      simp_rw [hmap_inner, mul_add, Finset.sum_add_distrib]
      congr 1
      cases k with
      | zero =>
        rw [assortPrefixPolicyJointPMF_zero, assortPreDecisionPMF, sum_toReal_map]
        have hz1 : ∀ s₀ : S, (inst.initDist s₀).toReal *
            assortPrefixReward inst (Fin.elim0 : Fin 0 → Fin (inst.n + 1)) = 0 :=
          fun s₀ ↦ by rw [assortPrefixReward_zero, mul_zero]
        have hz2 : ∑ p : (Fin 0 → S) × (Fin 0 → Fin (inst.n + 1)),
            ((PMF.pure (Fin.elim0, Fin.elim0)) p).toReal *
              assortPrefixReward inst p.2 = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [assortPrefixReward_zero, mul_zero]
        rw [Finset.sum_eq_zero (fun s₀ _ ↦ hz1 s₀), hz2]
      | succ k' =>
        rw [assortPreDecisionPMF, sum_toReal_bind]
        refine Finset.sum_congr rfl fun ⟨h, d⟩ _ ↦ ?_
        rw [sum_toReal_map]
        simp_rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    rw [hexpand] at ih_next
    have hcont :
        (if hlt : k + 1 < inst.T then
          ∑ p : (Fin (k + 2) → S) × (Fin (k + 1) → Fin (inst.n + 1)),
            (assortPreDecisionPMF inst π (k + 1) p).toReal *
              assortPolicyValFrom inst π (k + 1) p.1 p.2
        else 0) +
        ∑ q : (Fin (k + 1) → S) × (Fin k → Fin (inst.n + 1)),
          (assortPreDecisionPMF inst π k q).toReal *
            ∑ j : Fin (inst.n + 1),
              (assortPolicyChoicePMF inst π k q.1 q.2 j).toReal * inst.r j =
        ∑ q : (Fin (k + 1) → S) × (Fin k → Fin (inst.n + 1)),
          (assortPreDecisionPMF inst π k q).toReal * assortPolicyValFrom inst π k q.1 q.2 := by
      have hterm1 :
          (if hlt : k + 1 < inst.T then
            ∑ p : (Fin (k + 2) → S) × (Fin (k + 1) → Fin (inst.n + 1)),
              (assortPreDecisionPMF inst π (k + 1) p).toReal *
                assortPolicyValFrom inst π (k + 1) p.1 p.2
          else 0) =
          ∑ q : (Fin (k + 1) → S) × (Fin k → Fin (inst.n + 1)),
            (assortPreDecisionPMF inst π k q).toReal *
              ∑ j : Fin (inst.n + 1), (assortPolicyChoicePMF inst π k q.1 q.2 j).toReal *
                ∑ s' : S, (inst.trans k (q.1 (Fin.last k)) s').toReal *
                  assortPolicyValFrom inst π (k + 1) (Fin.snoc q.1 s') (Fin.snoc q.2 j) := by
        by_cases hlt : k + 1 < inst.T
        · rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
          have hpre_rw : assortPreDecisionPMF inst π (k + 1) =
              (assortPreDecisionPMF inst π k).bind fun q ↦
                (assortPolicyChoicePMF inst π k q.1 q.2).bind fun j ↦
                  (inst.trans k (q.1 (Fin.last k))).map
                    fun s' ↦ (Fin.snoc q.1 s', Fin.snoc q.2 j) := by
            rw [assortPreDecisionPMF, assortPrefixPolicyJointPMF_succ_eq_preDecisionPMF,
              PMF.bind_bind]
            refine congr_arg _ (funext fun q ↦ ?_)
            rw [PMF.bind_map]
            rfl
          rw [hpre_rw, sum_toReal_bind]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          congr 1
          rw [sum_toReal_bind]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_toReal_map]
        · rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h))]
          have hTle : inst.T ≤ k + 1 := not_lt.mp hlt
          symm
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          have hz : ∀ j s', assortPolicyValFrom inst π (k + 1)
              (Fin.snoc q.1 s') (Fin.snoc q.2 j) = 0 :=
            fun j s' ↦ assortPolicyValFrom_of_le inst π hTle _ _
          simp [hz]
      rw [hterm1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq0 : assortPreDecisionPMF inst π k q = 0
      · rw [hq0, ENNReal.toReal_zero, zero_mul, zero_mul, zero_mul, zero_add]
      · have hqsupp : q ∈ (assortPreDecisionPMF inst π k).support :=
          (PMF.mem_support_iff _ _).mpr hq0
        have hc : ∀ i, 0 ≤ assortRemCap inst q.2 i := fun i ↦
          sub_nonneg.mpr (assortPreDecisionPMF_support_capacity inst π k hk q hqsupp i)
        rw [← mul_add, assortPolicyValFrom_step inst π hklt q.1 hc]
        congr 1
        rw [assortPolicyChoicePMF_eq inst π hklt q.1 hc,
          sum_choicePMF_mul inst (assortFeasibleCap_feasible inst
            (π.assort_feasible k hklt q.1 q.2 hc)) (q.1 (Fin.last k)) _,
          sum_choicePMF_mul inst (assortFeasibleCap_feasible inst
            (π.assort_feasible k hklt q.1 q.2 hc)) (q.1 (Fin.last k)) _]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hklt))]
    linarith [ih_next, hcont]

/-- Decomposition of `assortExpectedReward inst π` in terms of period-`0` conditional expected
value `assortPolicyValFrom inst π 0`. -/
theorem assortExpectedReward_eq_sum_policyValFrom_zero [Fintype S]
    (π : AssortOnlinePolicy inst) :
    assortExpectedReward inst π =
      ∑ s : S, (inst.initDist s).toReal *
        assortPolicyValFrom inst π 0 (fun _ ↦ s) Fin.elim0 := by
  have hsplit := assortPrefixReward_split inst π 0 (Nat.zero_le inst.T)
  by_cases hT : 0 < inst.T
  · rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hT))] at hsplit
    have hpref0 :
        ∑ p : (Fin 0 → S) × (Fin 0 → Fin (inst.n + 1)),
          (assortPrefixPolicyJointPMF inst π 0 p).toReal *
            assortPrefixReward inst p.2 = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [assortPrefixReward_zero, mul_zero]
    rw [hpref0, add_zero] at hsplit
    rw [← hsplit, assortPreDecisionPMF, sum_toReal_map]
  · have hT0 : inst.T = 0 := Nat.eq_zero_of_not_pos hT
    have hz : assortExpectedReward inst π = 0 := by
      rw [assortExpectedReward_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hpr : assortPathReward inst p.2 = 0 := by
        rw [assortPathReward_def]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        exfalso; exact Fin.elim0 (hT0 ▸ t)
      rw [hpr, mul_zero]
    rw [hz]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [assortPolicyValFrom_of_le inst π hT0.le, mul_zero]

/-- Assortment backward-induction DP value-to-go `V^*_t(c, s)` (`eqn:Assortbackward`), defined
via `Finset.sup'` over `assortFeasSets inst c` when `∀ i, 0 ≤ c i`, and `0` otherwise. -/
noncomputable def assortDpVal [Fintype S] (k : ℕ) (c : Fin inst.m → ℝ) (s : S) : ℝ :=
  if _hk : k < inst.T then
    if hc : ∀ i, 0 ≤ c i then
      (assortFeasSets inst c).sup' (assortFeasSets_nonempty inst hc) fun A ↦
        ∑ j ∈ A, inst.phi A s j * (inst.r j +
          ∑ s' : S, (inst.trans k s s').toReal *
            assortDpVal (k + 1) (assortConsumeCap inst c j) s')
    else 0
  else 0
termination_by inst.T - k

lemma assortDpVal_of_le [Fintype S] {k : ℕ} (hk : inst.T ≤ k) (c : Fin inst.m → ℝ) (s : S) :
    assortDpVal inst k c s = 0 := by
  rw [assortDpVal]
  exact dite_eq_right_iff.mpr fun hlt ↦ False.elim (not_le_of_gt hlt hk)

lemma assortDpVal_of_not_nonneg [Fintype S] (k : ℕ) {c : Fin inst.m → ℝ}
    (hc : ¬ ∀ i, 0 ≤ c i) (s : S) :
    assortDpVal inst k c s = 0 := by
  rw [assortDpVal]
  by_cases hk : k < inst.T
  · rw [dite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hk)),
      dite_eq_right_iff.mpr (fun hy ↦ False.elim (hc hy))]
  · exact dite_eq_right_iff.mpr (fun hy ↦ False.elim (hk hy))

lemma assortDpVal_step [Fintype S] {k : ℕ} (hk : k < inst.T) {c : Fin inst.m → ℝ}
    (hc : ∀ i, 0 ≤ c i) (s : S) :
    assortDpVal inst k c s =
      (assortFeasSets inst c).sup' (assortFeasSets_nonempty inst hc) fun A ↦
        ∑ j ∈ A, inst.phi A s j * (inst.r j +
          ∑ s' : S, (inst.trans k s s').toReal *
            assortDpVal inst (k + 1) (assortConsumeCap inst c j) s') := by
  conv_lhs => rw [assortDpVal]
  split_ifs
  rfl

/-- Assortment backward DP value-to-go is always nonnegative: `0 ≤ V^*_t(c, s)`. -/
lemma assortDpVal_nonneg [Fintype S] (k : ℕ) (c : Fin inst.m → ℝ) (s : S) :
    0 ≤ assortDpVal inst k c s := by
  induction d : inst.T - k generalizing k c s with
  | zero =>
    rw [assortDpVal_of_le inst (Nat.sub_eq_zero_iff_le.mp d)]
  | succ m ih =>
    have hk : k < inst.T := by omega
    by_cases hc : ∀ i, 0 ≤ c i
    · rw [assortDpVal_step inst hk hc]
      have h0mem : ({0} : Finset (Fin (inst.n + 1))) ∈ assortFeasSets inst c :=
        (mem_assortFeasSets_iff inst).mpr (assortFeasibleCap_null inst hc)
      have h0le := Finset.le_sup' (f := fun A ↦
        ∑ j ∈ A, inst.phi A s j * (inst.r j +
          ∑ s' : S, (inst.trans k s s').toReal *
            assortDpVal inst (k + 1) (assortConsumeCap inst c j) s')) h0mem
      refine le_trans ?_ h0le
      rw [Finset.sum_singleton, inst.hr0, zero_add]
      refine mul_nonneg (inst.phi_nonneg _ _ _) (Finset.sum_nonneg fun s' _ ↦
        mul_nonneg ENNReal.toReal_nonneg (ih (k + 1) _ s' (by omega)))
    · rw [assortDpVal_of_not_nonneg inst k hc]

private lemma assortPolicyValFrom_le_dpVal [Fintype S] (π : AssortOnlinePolicy inst) :
    ∀ k h d, assortPolicyValFrom inst π k h d ≤
      assortDpVal inst k (assortRemCap inst d) (h (Fin.last k)) := by
  intro k
  induction m : inst.T - k generalizing k with
  | zero =>
    intro h d
    have hk : inst.T ≤ k := Nat.sub_eq_zero_iff_le.mp m
    rw [assortPolicyValFrom_of_le inst π hk, assortDpVal_of_le inst hk]
  | succ r ih =>
    intro h d
    have hk : k < inst.T := by omega
    by_cases hc : ∀ i, 0 ≤ assortRemCap inst d i
    · rw [assortPolicyValFrom_step inst π hk h hc, assortDpVal_step inst hk hc]
      have hmem : π.assort k h d ∈ assortFeasSets inst (assortRemCap inst d) :=
        (mem_assortFeasSets_iff inst).mpr (π.assort_feasible k hk h d hc)
      have hsup := Finset.le_sup' (f := fun A ↦
        ∑ j ∈ A, inst.phi A (h (Fin.last k)) j * (inst.r j +
          ∑ s' : S, (inst.trans k (h (Fin.last k)) s').toReal *
            assortDpVal inst (k + 1)
              (assortConsumeCap inst (assortRemCap inst d) j) s')) hmem
      refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) hsup
      refine mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg) _) (inst.phi_nonneg _ _ _)
      have h1 := ih (k + 1) (by omega) (Fin.snoc h s') (Fin.snoc d j)
      rwa [Fin.snoc_last, assortRemCap_snoc] at h1
    · rw [assortPolicyValFrom_of_not_nonneg inst π h hc,
        assortDpVal_of_not_nonneg inst k hc]

/-- Verification inequality: every causal online assortment policy collects at most the expected
period-`0` DP value `∑_s p_1(s) V^*_1(C, s)`. -/
theorem assortExpectedReward_le_dpVal [Fintype S] (π : AssortOnlinePolicy inst) :
    assortExpectedReward inst π ≤
      ∑ s : S, (inst.initDist s).toReal * assortDpVal inst 0 inst.C s := by
  rw [assortExpectedReward_eq_sum_policyValFrom_zero]
  refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have h1 := assortPolicyValFrom_le_dpVal inst π 0 (fun _ ↦ s) Fin.elim0
  simpa [assortRemCap_zero] using h1

private noncomputable def assortDpGreedySet [Fintype S] (k : ℕ) (c : Fin inst.m → ℝ) (s : S) :
    Finset (Fin (inst.n + 1)) := by
  classical
  exact if hc : ∀ i, 0 ≤ c i then
    Classical.choose (Finset.exists_mem_eq_sup' (assortFeasSets_nonempty inst hc) fun A ↦
      ∑ j ∈ A, inst.phi A s j * (inst.r j +
        ∑ s' : S, (inst.trans k s s').toReal *
          assortDpVal inst (k + 1) (assortConsumeCap inst c j) s'))
  else {0}

private lemma assortDpGreedySet_mem [Fintype S] (k : ℕ) {c : Fin inst.m → ℝ}
    (hc : ∀ i, 0 ≤ c i) (s : S) :
    assortFeasibleCap inst c (assortDpGreedySet inst k c s) := by
  classical
  have hmem : assortDpGreedySet inst k c s ∈ assortFeasSets inst c := by
    rw [assortDpGreedySet]
    split_ifs
    exact (Classical.choose_spec (Finset.exists_mem_eq_sup'
      (assortFeasSets_nonempty inst hc) fun A ↦
        ∑ j ∈ A, inst.phi A s j * (inst.r j +
          ∑ s' : S, (inst.trans k s s').toReal *
            assortDpVal inst (k + 1) (assortConsumeCap inst c j) s'))).1
  exact (mem_assortFeasSets_iff inst).mp hmem

private lemma assortDpGreedySet_eq_dpVal [Fintype S] {k : ℕ} (hk : k < inst.T)
    {c : Fin inst.m → ℝ} (hc : ∀ i, 0 ≤ c i) (s : S) :
    (∑ j ∈ assortDpGreedySet inst k c s, inst.phi (assortDpGreedySet inst k c s) s j *
      (inst.r j + ∑ s' : S, (inst.trans k s s').toReal *
        assortDpVal inst (k + 1) (assortConsumeCap inst c j) s')) =
      assortDpVal inst k c s := by
  classical
  rw [assortDpVal_step inst hk hc]
  symm
  have hspec := (Classical.choose_spec (Finset.exists_mem_eq_sup'
    (assortFeasSets_nonempty inst hc) fun A ↦
      ∑ j ∈ A, inst.phi A s j * (inst.r j +
        ∑ s' : S, (inst.trans k s s').toReal *
          assortDpVal inst (k + 1) (assortConsumeCap inst c j) s'))).2
  convert hspec using 2 <;>
  · rw [assortDpGreedySet]
    split_ifs
    rfl

/-- An optimal deterministic greedy DP assortment policy achieving `assortDpVal inst 0 inst.C`. -/
noncomputable def assortDpGreedyPolicy [Fintype S] : AssortOnlinePolicy inst where
  assort k h d := assortDpGreedySet inst k (assortRemCap inst d) (h (Fin.last k))
  assort_feasible k _ h _ hc := assortDpGreedySet_mem inst k hc (h (Fin.last k))

private lemma assortDpGreedy_policyValFrom_eq [Fintype S] :
    ∀ k h d, assortPolicyValFrom inst (assortDpGreedyPolicy inst) k h d =
      assortDpVal inst k (assortRemCap inst d) (h (Fin.last k)) := by
  intro k
  induction m : inst.T - k generalizing k with
  | zero =>
    intro h d
    have hk : inst.T ≤ k := Nat.sub_eq_zero_iff_le.mp m
    rw [assortPolicyValFrom_of_le inst _ hk, assortDpVal_of_le inst hk]
  | succ r ih =>
    intro h d
    have hk : k < inst.T := by omega
    by_cases hc : ∀ i, 0 ≤ assortRemCap inst d i
    · rw [assortPolicyValFrom_step inst _ hk h hc]
      have hih : ∀ j s', assortPolicyValFrom inst (assortDpGreedyPolicy inst) (k + 1)
          (Fin.snoc h s') (Fin.snoc d j) =
          assortDpVal inst (k + 1) (assortConsumeCap inst (assortRemCap inst d) j) s' := by
        intro j s'
        have h1 := ih (k + 1) (by omega) (Fin.snoc h s') (Fin.snoc d j)
        rwa [Fin.snoc_last, assortRemCap_snoc] at h1
      simp_rw [hih]
      exact assortDpGreedySet_eq_dpVal inst hk hc (h (Fin.last k))
    · rw [assortPolicyValFrom_of_not_nonneg inst _ h hc, assortDpVal_of_not_nonneg inst k hc]

/-- Optimality of `assortDpGreedyPolicy inst`: its expected reward equals `∑_s p_1(s) V^*_1(C, s)`.
-/
theorem assortDpGreedy_expectedReward_eq_dpVal [Fintype S] :
    assortExpectedReward inst (assortDpGreedyPolicy inst) =
      ∑ s : S, (inst.initDist s).toReal * assortDpVal inst 0 inst.C s := by
  rw [assortExpectedReward_eq_sum_policyValFrom_zero]
  refine Finset.sum_congr rfl fun s _ ↦ congr_arg _ ?_
  have h1 := assortDpGreedy_policyValFrom_eq inst 0 (fun _ ↦ s) Fin.elim0
  simpa [assortRemCap_zero] using h1

/-- Expected total reward `OPT` of an optimal causal assortment policy (`eqn:Assortbackward`). -/
noncomputable def assortOptReward [Fintype S] : ℝ :=
  ∑ s : S, (inst.initDist s).toReal * assortDpVal inst 0 inst.C s

lemma assortOptReward_def [Fintype S] :
    assortOptReward inst = ∑ s : S, (inst.initDist s).toReal * assortDpVal inst 0 inst.C s := by
  rfl

lemma assortExpectedReward_le_optReward [Fintype S] (π : AssortOnlinePolicy inst) :
    assortExpectedReward inst π ≤ assortOptReward inst :=
  assortExpectedReward_le_dpVal inst π

lemma assortDpGreedy_expectedReward_eq_optReward [Fintype S] :
    assortExpectedReward inst (assortDpGreedyPolicy inst) = assortOptReward inst :=
  assortDpGreedy_expectedReward_eq_dpVal inst

end AssortDP

/-! ### 4. Assortment Exact DP LP (`lp:AssortDP`), ADP LP (`lp:AssortADP`), and `lem:AssortUB` -/

section AssortLP

variable {S : Type*} (inst : AssortInstance S)

/-- Linear value-function approximation `V_t(c, s) = θ^t(s) + ∑_i c_i β^t_i(s)` with zero
terminal boundary at `t ≥ T`. -/
noncomputable def assortLinApproxVal (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) (t : ℕ) (c : Fin inst.m → ℝ) (s : S) : ℝ :=
  linApproxVal (toNRMInstance inst) θ β t c s

lemma assortLinApproxVal_def (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) (t : ℕ) (c : Fin inst.m → ℝ) (s : S) :
    assortLinApproxVal inst θ β t c s = linApproxVal (toNRMInstance inst) θ β t c s := by
  rfl

lemma assortLinApproxVal_of_lt (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) {t : ℕ} (ht : t < inst.T)
    (c : Fin inst.m → ℝ) (s : S) :
    assortLinApproxVal inst θ β t c s =
      θ ⟨t, ht⟩ s + ∑ i : Fin inst.m, c i * β ⟨t, ht⟩ i s :=
  linApproxVal_of_lt (toNRMInstance inst) θ β ht c s

lemma assortLinApproxVal_of_le (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) {t : ℕ} (ht : inst.T ≤ t)
    (c : Fin inst.m → ℝ) (s : S) :
    assortLinApproxVal inst θ β t c s = 0 :=
  linApproxVal_of_le (toNRMInstance inst) θ β ht c s

/-- Next-period intercept `θ^{t+1}(s')` (vanishing when `t + 1 ≥ T`). -/
noncomputable def assortNextTheta (θ : Fin inst.T → S → ℝ) (t : Fin inst.T) (s' : S) : ℝ :=
  if ht : t.1 + 1 < inst.T then θ ⟨t.1 + 1, ht⟩ s' else 0

lemma assortNextTheta_def (θ : Fin inst.T → S → ℝ) (t : Fin inst.T) (s' : S) :
    assortNextTheta inst θ t s' =
      if ht : t.1 + 1 < inst.T then θ ⟨t.1 + 1, ht⟩ s' else 0 := by
  rfl

lemma assortNextTheta_of_lt (θ : Fin inst.T → S → ℝ) {t : Fin inst.T}
    (ht : t.1 + 1 < inst.T) (s' : S) :
    assortNextTheta inst θ t s' = θ ⟨t.1 + 1, ht⟩ s' := by
  simp [assortNextTheta, ht]

lemma assortNextTheta_of_le (θ : Fin inst.T → S → ℝ) {t : Fin inst.T}
    (ht : inst.T ≤ t.1 + 1) (s' : S) :
    assortNextTheta inst θ t s' = 0 := by
  simp [assortNextTheta, not_lt.mpr ht]

/-- Next-period slope `β^{t+1}_i(s')` (vanishing when `t + 1 ≥ T`). -/
noncomputable def assortNextBeta (β : Fin inst.T → Fin inst.m → S → ℝ)
    (t : Fin inst.T) (i : Fin inst.m) (s' : S) : ℝ :=
  if ht : t.1 + 1 < inst.T then β ⟨t.1 + 1, ht⟩ i s' else 0

lemma assortNextBeta_def (β : Fin inst.T → Fin inst.m → S → ℝ)
    (t : Fin inst.T) (i : Fin inst.m) (s' : S) :
    assortNextBeta inst β t i s' =
      if ht : t.1 + 1 < inst.T then β ⟨t.1 + 1, ht⟩ i s' else 0 := by
  rfl

lemma assortNextBeta_of_lt (β : Fin inst.T → Fin inst.m → S → ℝ) {t : Fin inst.T}
    (ht : t.1 + 1 < inst.T) (i : Fin inst.m) (s' : S) :
    assortNextBeta inst β t i s' = β ⟨t.1 + 1, ht⟩ i s' := by
  simp [assortNextBeta, ht]

lemma assortNextBeta_of_le (β : Fin inst.T → Fin inst.m → S → ℝ) {t : Fin inst.T}
    (ht : inst.T ≤ t.1 + 1) (i : Fin inst.m) (s' : S) :
    assortNextBeta inst β t i s' = 0 := by
  simp [assortNextBeta, not_lt.mpr ht]

variable [Fintype S]

/-- Feasibility in the assortment exact DP LP (`lp:AssortDP`) over reachable capacities
`0 ≤ c ≤ C`, with terminal boundary `V_t = 0` for `t ≥ T`. -/
def IsAssortDPFeasible (V : ℕ → (Fin inst.m → ℝ) → S → ℝ) : Prop :=
  (∀ t, inst.T ≤ t → ∀ c s, V t c s = 0) ∧
  (∀ t < inst.T, ∀ c, assortInCapRange inst c → ∀ s,
    0 ≤ V t c s ∧
    (∀ A, assortFeasibleCap inst c A →
      ∑ j ∈ A, inst.phi A s j * (inst.r j +
        ∑ s' : S, (inst.trans t s s').toReal *
          V (t + 1) (assortConsumeCap inst c j) s') ≤ V t c s))

lemma isAssortDPFeasible_def (V : ℕ → (Fin inst.m → ℝ) → S → ℝ) :
    IsAssortDPFeasible inst V =
      ((∀ t, inst.T ≤ t → ∀ c s, V t c s = 0) ∧
      (∀ t < inst.T, ∀ c, assortInCapRange inst c → ∀ s,
        0 ≤ V t c s ∧
        (∀ A, assortFeasibleCap inst c A →
          ∑ j ∈ A, inst.phi A s j * (inst.r j +
            ∑ s' : S, (inst.trans t s s').toReal *
              V (t + 1) (assortConsumeCap inst c j) s') ≤ V t c s))) := by
  rfl

/-- Objective value `∑_s p_1(s) V_1(C, s)` of `lp:AssortDP`. -/
noncomputable def assortDpObj (V : ℕ → (Fin inst.m → ℝ) → S → ℝ) : ℝ :=
  ∑ s : S, (inst.initDist s).toReal * V 0 inst.C s

lemma assortDpObj_def (V : ℕ → (Fin inst.m → ℝ) → S → ℝ) :
    assortDpObj inst V = ∑ s : S, (inst.initDist s).toReal * V 0 inst.C s := by
  rfl

/-- Optimal objective value of `lp:AssortDP`. -/
noncomputable def assortDpLPVal : ℝ :=
  sInf (assortDpObj inst '' {V | IsAssortDPFeasible inst V})

lemma assortDpLPVal_def :
    assortDpLPVal inst = sInf (assortDpObj inst '' {V | IsAssortDPFeasible inst V}) := by
  rfl

lemma isAssortDPFeasible_dpVal : IsAssortDPFeasible inst (assortDpVal inst) := by
  refine ⟨fun t ht c s ↦ assortDpVal_of_le inst ht c s, fun t ht c hc s ↦ ?_⟩
  refine ⟨assortDpVal_nonneg inst t c s, fun A hA ↦ ?_⟩
  have hcnn : ∀ i, 0 ≤ c i := fun i ↦ ((assortInCapRange_iff inst).mp hc i).1
  rw [assortDpVal_step inst ht hcnn]
  exact Finset.le_sup' (f := fun A' ↦
    ∑ j ∈ A', inst.phi A' s j * (inst.r j +
      ∑ s' : S, (inst.trans t s s').toReal *
        assortDpVal inst (t + 1) (assortConsumeCap inst c j) s'))
    ((mem_assortFeasSets_iff inst).mpr hA)

lemma assortDpVal_le_of_isAssortDPFeasible {V : ℕ → (Fin inst.m → ℝ) → S → ℝ}
    (hV : IsAssortDPFeasible inst V) :
    ∀ t, ∀ c, assortInCapRange inst c → ∀ s, assortDpVal inst t c s ≤ V t c s := by
  intro t
  induction d : inst.T - t generalizing t with
  | zero =>
    intro c _ s
    have ht : inst.T ≤ t := Nat.sub_eq_zero_iff_le.mp d
    rw [assortDpVal_of_le inst ht, hV.1 t ht c s]
  | succ r ih =>
    intro c hc s
    have ht : t < inst.T := by omega
    have hcnn : ∀ i, 0 ≤ c i := fun i ↦ ((assortInCapRange_iff inst).mp hc i).1
    obtain ⟨_, hbell⟩ := hV.2 t ht c hc s
    rw [assortDpVal_step inst ht hcnn]
    refine Finset.sup'_le _ _ fun A hA ↦ ?_
    have hA' := (mem_assortFeasSets_iff inst).mp hA
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_) (hbell A hA')
    refine mul_le_mul_of_nonneg_left (add_le_add_right (Finset.sum_le_sum fun s' _ ↦ ?_) _)
      (inst.phi_nonneg A s j)
    have hcs : assortCanServe inst c j := assortFeasibleCap_canServe inst hA' hj
    exact mul_le_mul_of_nonneg_left
      (ih (t + 1) (by omega) _ (assortInCapRange_consumeCap inst hc hcs) s')
      ENNReal.toReal_nonneg

/-- Exact equivalence between `lp:AssortDP` and `assortOptReward inst`. -/
theorem assortDpLPVal_eq_optReward : assortDpLPVal inst = assortOptReward inst := by
  have hleast : IsLeast (assortDpObj inst '' {V | IsAssortDPFeasible inst V})
      (assortOptReward inst) := by
    refine ⟨⟨assortDpVal inst, isAssortDPFeasible_dpVal inst, ?_⟩, ?_⟩
    · rw [assortDpObj_def, assortOptReward_def]
    rintro _ ⟨V, hV, rfl⟩
    rw [assortOptReward_def, assortDpObj_def]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (assortDpVal_le_of_isAssortDPFeasible inst hV 0 inst.C (assortInCapRange_init inst) s)
      ENNReal.toReal_nonneg
  exact hleast.csInf_eq

/-- Feasibility for the assortment approximate DP LP (`lp:AssortADP`, `const:AssortADP`). -/
def IsAssortADPFeasible (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) : Prop :=
  (∀ t s, 0 ≤ θ t s) ∧
  (∀ t i s, 0 ≤ β t i s) ∧
  (∀ (t : Fin inst.T) (s : S) (A : Finset (Fin (inst.n + 1))), A ∈ inst.feasible →
    (∑ j ∈ A, inst.phi A s j * posPart (inst.r j -
        ∑ s' : S, (inst.trans t s s').toReal *
          ∑ i : Fin inst.m, assortReqVal inst j i * assortNextBeta inst β t i s')) +
      ∑ i : Fin inst.m, inst.C i *
        posPart ((∑ s' : S, (inst.trans t s s').toReal * assortNextBeta inst β t i s') -
          β t i s) ≤
      θ t s - ∑ s' : S, (inst.trans t s s').toReal * assortNextTheta inst θ t s')

lemma isAssortADPFeasible_def (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) :
    IsAssortADPFeasible inst θ β =
      ((∀ t s, 0 ≤ θ t s) ∧
      (∀ t i s, 0 ≤ β t i s) ∧
      (∀ (t : Fin inst.T) (s : S) (A : Finset (Fin (inst.n + 1))), A ∈ inst.feasible →
        (∑ j ∈ A, inst.phi A s j * posPart (inst.r j -
            ∑ s' : S, (inst.trans t s s').toReal *
              ∑ i : Fin inst.m, assortReqVal inst j i * assortNextBeta inst β t i s')) +
          ∑ i : Fin inst.m, inst.C i *
            posPart ((∑ s' : S, (inst.trans t s s').toReal * assortNextBeta inst β t i s') -
              β t i s) ≤
          θ t s - ∑ s' : S, (inst.trans t s s').toReal * assortNextTheta inst θ t s')) := by
  rfl

/-- Objective function `Ob:AssortADP` of `lp:AssortADP`:
`∑_s p_1(s) (θ^1(s) + ∑_i C_i β^1_i(s))` (zero when `T = 0`). -/
noncomputable def assortAdpObj (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) : ℝ :=
  adpObj (toNRMInstance inst) θ β

lemma assortAdpObj_def (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ) :
    assortAdpObj inst θ β =
      if hT : 0 < inst.T then
        ∑ s : S, (inst.initDist s).toReal *
          (θ ⟨0, hT⟩ s + ∑ i : Fin inst.m, inst.C i * β ⟨0, hT⟩ i s)
      else 0 :=
  adpObj_def (toNRMInstance inst) θ β

lemma assortAdpObj_eq_dpObj_linApproxVal (θ : Fin inst.T → S → ℝ)
    (β : Fin inst.T → Fin inst.m → S → ℝ) :
    assortAdpObj inst θ β = assortDpObj inst (assortLinApproxVal inst θ β) := by
  rw [assortAdpObj_def, assortDpObj_def]
  split_ifs with hT
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [assortLinApproxVal_of_lt inst θ β hT]
  · have hle : inst.T ≤ 0 := not_lt.mp hT
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [assortLinApproxVal_of_le inst θ β hle, mul_zero]

lemma assortAdpObj_nonneg {θ : Fin inst.T → S → ℝ} {β : Fin inst.T → Fin inst.m → S → ℝ}
    (h : IsAssortADPFeasible inst θ β) : 0 ≤ assortAdpObj inst θ β := by
  rw [assortAdpObj_def]
  split_ifs with hT
  · refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
    exact add_nonneg (h.1 ⟨0, hT⟩ s) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (inst.hC i) (h.2.1 ⟨0, hT⟩ i s))
  · exact le_rfl

/-- Explicit feasible solution `(θ, β)` showing `lp:AssortADP` is always feasible. -/
theorem exists_isAssortADPFeasible :
    ∃ (θ : Fin inst.T → S → ℝ) (β : Fin inst.T → Fin inst.m → S → ℝ),
      IsAssortADPFeasible inst θ β := by
  let R : ℝ := ∑ j : Fin (inst.n + 1), posPart (inst.r j)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ posPart_nonneg _
  refine ⟨fun t _ ↦ ((inst.T - t.1 : ℕ) : ℝ) * R, fun _ _ _ ↦ 0,
    fun t _ ↦ mul_nonneg (Nat.cast_nonneg _) hR_nn, fun _ _ _ ↦ le_rfl, fun t s A hA ↦ ?_⟩
  have hnb : ∀ i s', assortNextBeta inst (fun _ _ _ ↦ (0 : ℝ)) t i s' = 0 := fun i s' ↦ by
    simp [assortNextBeta_def]
  have hpp0 : posPart 0 = 0 := by simp [posPart_apply]
  simp only [hnb, mul_zero, Finset.sum_const_zero, sub_zero, hpp0, add_zero]
  have hsum1 : ∑ j ∈ A, inst.phi A s j * posPart (inst.r j) ≤ R := by
    calc ∑ j ∈ A, inst.phi A s j * posPart (inst.r j)
        ≤ ∑ j ∈ A, inst.phi A s j * R := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j' _ ↦ posPart_nonneg _) (Finset.mem_univ j))
          (inst.phi_nonneg A s j)
      _ = (∑ j ∈ A, inst.phi A s j) * R := (Finset.sum_mul _ _ _).symm
      _ = R := by rw [inst.phi_sum_one A s hA, one_mul]
  refine hsum1.trans ?_
  by_cases hlt : t.1 + 1 < inst.T
  · have hnt : ∀ s', assortNextTheta inst (fun u _ ↦ ((inst.T - u.1 : ℕ) : ℝ) * R) t s' =
        ((inst.T - (t.1 + 1) : ℕ) : ℝ) * R := fun s' ↦ by simp [assortNextTheta_def, hlt]
    simp_rw [hnt, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hcast : ((inst.T - t.1 : ℕ) : ℝ) = ((inst.T - (t.1 + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : inst.T - t.1 = (inst.T - (t.1 + 1)) + 1)
    rw [hcast]; linarith
  · have hnt : ∀ s', assortNextTheta inst (fun u _ ↦ ((inst.T - u.1 : ℕ) : ℝ) * R) t s' =
        0 := fun s' ↦ by simp [assortNextTheta_def, hlt]
    simp_rw [hnt, mul_zero, Finset.sum_const_zero, sub_zero]
    have hge1 : (1 : ℝ) ≤ ((inst.T - t.1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.sub_pos_of_lt t.2)
    calc R = 1 * R := (one_mul R).symm
      _ ≤ ((inst.T - t.1 : ℕ) : ℝ) * R := mul_le_mul_of_nonneg_right hge1 hR_nn

/-- Optimal objective value of `lp:AssortADP`. -/
noncomputable def assortAdpLPVal : ℝ :=
  sInf {v : ℝ | ∃ θ β, IsAssortADPFeasible inst θ β ∧ v = assortAdpObj inst θ β}

lemma assortAdpLPVal_def :
    assortAdpLPVal inst =
      sInf {v : ℝ | ∃ θ β, IsAssortADPFeasible inst θ β ∧ v = assortAdpObj inst θ β} := by rfl

lemma assortAdpLPVal_le_adpObj {θ : Fin inst.T → S → ℝ} {β : Fin inst.T → Fin inst.m → S → ℝ}
    (h : IsAssortADPFeasible inst θ β) : assortAdpLPVal inst ≤ assortAdpObj inst θ β := by
  refine csInf_le ⟨0, ?_⟩ ⟨θ, β, h, rfl⟩
  rintro _ ⟨θ', β', h', rfl⟩
  exact assortAdpObj_nonneg inst h'

private lemma isAssortDPFeasible_linApproxVal_of_isAssortADPFeasible
    {θ : Fin inst.T → S → ℝ} {β : Fin inst.T → Fin inst.m → S → ℝ}
    (h : IsAssortADPFeasible inst θ β) :
    IsAssortDPFeasible inst (assortLinApproxVal inst θ β) := by
  refine ⟨fun t ht c s ↦ assortLinApproxVal_of_le inst θ β ht c s, fun t ht c hc s ↦ ?_⟩
  let tf : Fin inst.T := ⟨t, ht⟩
  have hc' := (assortInCapRange_iff inst).mp hc
  have hnn : 0 ≤ assortLinApproxVal inst θ β t c s := by
    rw [assortLinApproxVal_of_lt inst θ β ht]
    exact add_nonneg (h.1 tf s) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc' i).1 (h.2.1 tf i s))
  have hnext_eq : ∀ (c' : Fin inst.m → ℝ) (s' : S),
      assortLinApproxVal inst θ β (t + 1) c' s' =
        assortNextTheta inst θ tf s' + ∑ i : Fin inst.m, c' i * assortNextBeta inst β tf i s' := by
    intro c' s'
    by_cases hlt : t + 1 < inst.T
    · rw [assortLinApproxVal_of_lt inst θ β hlt]
      simp [assortNextTheta_def, assortNextBeta_def, tf, hlt]
    · rw [assortLinApproxVal_of_le inst θ β (not_lt.mp hlt)]
      simp [assortNextTheta_def, assortNextBeta_def, tf, hlt]
  refine ⟨hnn, fun A hA ↦ ?_⟩
  have hAfeas := assortFeasibleCap_feasible inst hA
  set nxtT := ∑ s' : S, (inst.trans t s s').toReal * assortNextTheta inst θ tf s'
  set nxtB : Fin inst.m → ℝ := fun i ↦
    ∑ s' : S, (inst.trans t s s').toReal * assortNextBeta inst β tf i s'
  set reqB : Fin (inst.n + 1) → ℝ := fun j ↦
    ∑ s' : S, (inst.trans t s s').toReal *
      ∑ i : Fin inst.m, assortReqVal inst j i * assortNextBeta inst β tf i s'
  have hsum_next : ∀ j : Fin (inst.n + 1),
      (∑ s' : S, (inst.trans t s s').toReal *
        assortLinApproxVal inst θ β (t + 1) (assortConsumeCap inst c j) s') =
      nxtT + (∑ i : Fin inst.m, c i * nxtB i) - reqB j := by
    intro j
    simp_rw [hnext_eq, assortConsumeCap_apply, sub_mul, Finset.sum_sub_distrib, mul_add,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    have hsw : ∑ s' : S, (inst.trans t s s').toReal *
        ∑ i : Fin inst.m, c i * assortNextBeta inst β tf i s' =
        ∑ i : Fin inst.m, c i * nxtB i := by
      dsimp only [nxtB]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
    rw [hsw]; change nxtT + (∑ i : Fin inst.m, c i * nxtB i - reqB j) = _; ring
  have hsum_lhs :
      ∑ j ∈ A, inst.phi A s j * (inst.r j +
        ∑ s' : S, (inst.trans t s s').toReal *
          assortLinApproxVal inst θ β (t + 1) (assortConsumeCap inst c j) s') =
      (∑ j ∈ A, inst.phi A s j * (inst.r j - reqB j)) +
        (nxtT + ∑ i : Fin inst.m, c i * nxtB i) := by
    have hrw : ∀ j ∈ A, inst.phi A s j * (inst.r j + ∑ s' : S, (inst.trans t s s').toReal *
          assortLinApproxVal inst θ β (t + 1) (assortConsumeCap inst c j) s') =
        inst.phi A s j * (inst.r j - reqB j) +
          inst.phi A s j * (nxtT + ∑ i : Fin inst.m, c i * nxtB i) := fun j _ ↦ by
      rw [hsum_next j]; ring
    rw [Finset.sum_congr rfl hrw, Finset.sum_add_distrib, ← Finset.sum_mul,
      inst.phi_sum_one A s hAfeas, one_mul]
  have h1 : ∑ j ∈ A, inst.phi A s j * (inst.r j - reqB j) ≤
      ∑ j ∈ A, inst.phi A s j * posPart (inst.r j - reqB j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_posPart _) (inst.phi_nonneg A s j)
  have h2 : ∑ i : Fin inst.m, c i * (nxtB i - β tf i s) ≤
      ∑ i : Fin inst.m, inst.C i * posPart (nxtB i - β tf i s) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (mul_le_mul_of_nonneg_left (le_posPart _) (hc' i).1).trans
      (mul_le_mul_of_nonneg_right (hc' i).2 (posPart_nonneg _))
  have hadp : (∑ j ∈ A, inst.phi A s j * posPart (inst.r j - reqB j)) +
      ∑ i : Fin inst.m, inst.C i * posPart (nxtB i - β tf i s) ≤ θ tf s - nxtT :=
    h.2.2 tf s A hAfeas
  have hdiff : ∑ i : Fin inst.m, c i * (nxtB i - β tf i s) =
      (∑ i : Fin inst.m, c i * nxtB i) - ∑ i : Fin inst.m, c i * β tf i s := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_lhs, assortLinApproxVal_of_lt inst θ β ht]
  linarith [h1, h2, hadp, hdiff]

/-- Pointwise DP upper bound: for any feasible `(θ, β)` of `lp:AssortADP` and `0 ≤ c ≤ C`,
`assortDpVal inst t c s ≤ assortLinApproxVal inst θ β t c s`. -/
theorem assortDpVal_le_linApproxVal {θ : Fin inst.T → S → ℝ}
    {β : Fin inst.T → Fin inst.m → S → ℝ} (h : IsAssortADPFeasible inst θ β)
    (t : ℕ) {c : Fin inst.m → ℝ} (hc : assortInCapRange inst c) (s : S) :
    assortDpVal inst t c s ≤ assortLinApproxVal inst θ β t c s :=
  assortDpVal_le_of_isAssortDPFeasible inst
    (isAssortDPFeasible_linApproxVal_of_isAssortADPFeasible inst h) t c hc s

/-- Every feasible solution `(θ, β)` of `lp:AssortADP` upper-bounds `assortOptReward inst`. -/
theorem assortOptReward_le_adpObj {θ : Fin inst.T → S → ℝ}
    {β : Fin inst.T → Fin inst.m → S → ℝ} (h : IsAssortADPFeasible inst θ β) :
    assortOptReward inst ≤ assortAdpObj inst θ β := by
  rw [assortAdpObj_eq_dpObj_linApproxVal, assortOptReward_def, assortDpObj_def]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (assortDpVal_le_linApproxVal inst h 0 (assortInCapRange_init inst) s) ENNReal.toReal_nonneg

/-- **Lemma `lem:AssortUB`**: the optimal objective value of `lp:AssortADP` upper-bounds the
optimal assortment DP value `∑_s p_1(s) V^*_1(C, s) = assortOptReward inst`. -/
theorem assortOptReward_le_adpLPVal : assortOptReward inst ≤ assortAdpLPVal inst := by
  obtain ⟨θ₀, β₀, h₀⟩ := exists_isAssortADPFeasible inst
  refine le_csInf ⟨assortAdpObj inst θ₀ β₀, θ₀, β₀, h₀, rfl⟩ ?_
  rintro _ ⟨θ, β, h, rfl⟩
  exact assortOptReward_le_adpObj inst h

/-- Corollary of `lem:AssortUB`: every causal assortment policy collects expected reward at most
`assortAdpLPVal inst`. -/
theorem assortExpectedReward_le_adpLPVal (π : AssortOnlinePolicy inst) :
    assortExpectedReward inst π ≤ assortAdpLPVal inst :=
  (assortExpectedReward_le_optReward inst π).trans (assortOptReward_le_adpLPVal inst)

end AssortLP

attribute [nolint defsWithUnderscore]
  AssortInstance.T AssortInstance.m AssortInstance.n AssortInstance.C AssortInstance.r
  AssortInstance.a AssortInstance.feasible AssortInstance.phi AssortInstance.initDist
  AssortInstance.trans toNRMInstance assortReqVal assortReqSet assortProdSet
  assortMaxResources assortCanServe assortConsumeCap assortInCapRange assortConsumedCap
  assortRemCap assortFeasibleCap assortFeasSets choicePMF AssortOnlinePolicy.assort
  assortPolicyChoicePMF assortPrefixPolicyJointPMF assortPolicyJointPMF assortPathReward
  assortExpectedReward assortPolicyValFrom assortDpVal assortDpGreedyPolicy assortOptReward
  assortLinApproxVal assortNextTheta assortNextBeta IsAssortDPFeasible assortDpObj
  assortDpLPVal IsAssortADPFeasible assortAdpObj assortAdpLPVal

end Papers.arxiv_2305_05829
