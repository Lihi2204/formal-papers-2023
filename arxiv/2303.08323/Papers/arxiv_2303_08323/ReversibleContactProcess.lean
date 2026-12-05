module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed A. Fatemi, June Zhang, "Estimating
   Parameters of Large CTMP from Single Trajectory with Application to Stochastic Network
   Epidemics Models", arXiv:2303.08323 (v1), https://arxiv.org/abs/2303.08323v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08323.ContactProcess
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.Data.Sym.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reversible Contact Process Generator, Holding-Class Bounds, and Error Metrics

Formalizes Section 5 and the Section 7 error metrics (,
lines 1102–1128) of Fatemi and Zhang (`arXiv:2303.08323v1`) under standard Lean axioms:
* The `2^N × 2^N` reversible contact process Markov generator (`revContactProcessGenerator`,
  , ), closed-form equilibrium weight and
  detailed-balance reversibility (`revContactEquilibriumWeight`,
  `revContactProcessGenerator_detailedBalance`), departure-rate formulas, degree-grouped
  expansion, and lifted linear holding-rate representation (`revContactFeatureMatrix`,
  `revContactLiftedParam`, ).
* Multiset holding-class invariance: sufficiency of `susceptibleNeighborMultiset G x` of
  infected-neighbor counts across susceptible vertices, together with explicit counterexamples
  showing that set equality of `{m_k : k ∈ S(x)}` is insufficient and that multiset equality is
  not necessary for degenerate parameters `(μ, β, δ) = (1, 1, 1)`.
* Exponential upper bound: stars-and-bars bound
  `K ≤ 2^N` on the number of holding classes.
* Degree-bounded refinement: stars-and-bars refinement and its
  split-factorial closed form when `dmax ≤ N`.
* Section 7 error metrics: mean absolute error via `ProbabilityTheory.sampleMAE`
  and symmetric mean absolute percentage error (`symmetricMeanAbsolutePercentageError`), together
  with nonnegativity, upper bound `≤ 100`, and `100%` value on identically zero estimates.

## Source correspondence

`Network_Process_Estimation_format.tex` (`arXiv:2303.08323v1`):
* , , :
  `revContactProcessGenerator`, `revContactProcessGenerator_isMarkovGenerator`,
  `revContactEquilibriumWeight`, `revContactProcessGenerator_detailedBalance`,
  `revContactProcessGenerator_departureRate`,
  `revContactProcessGenerator_departureRate_eq_sum_degree`.
* : `revContactFeatureMatrix`, `revContactLiftedParam`,
  `revContactProcess_hasLinearHoldingRates`.
* , , :
  `susceptibleNeighborMultiset`, `revContactProcess_sameHoldingClass_of_multiset_eq`,
  `revContactProcess_finset_eq_not_sufficient`,
  `revContactProcess_sameHoldingClass_not_iff_unconditional`.
* , : `revContactProcess_numHoldingClasses_le`.
* : `revContactProcess_numHoldingClasses_le_of_degree_le`,
  `revContactProcess_numHoldingClasses_le_split_factorial`.
*  (lines 1102–1128): `ProbabilityTheory.sampleMAE`,
  `symmetricMeanAbsolutePercentageError`, `symmetricMeanAbsolutePercentageError_nonneg`,
  `symmetricMeanAbsolutePercentageError_le_hundred`,
  `symmetricMeanAbsolutePercentageError_eq_hundred_of_zero_est`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2303_08323

/-! ### 1. Reversible Contact Process Generator and Lifted Linear System -/

section ReversibleGenerator

private noncomputable def revContactOffDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) (x y : Config V) : ℝ := by
  classical
  exact if ∃ j, x j = true ∧ y = healFlip x j then μ
    else if h : ∃ k, x k = false ∧ y = infectFlip x k then
      β * δ ^ (infectedNeighborCount G x h.choose)
    else 0

/-- Transition rate matrix `Q` of the reversible contact process on contact network `G` with
healing rate `μ`, exogenous infection rate `β`, and infection scaling factor `δ`. -/
noncomputable def revContactProcessGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) :
    Matrix (Config V) (Config V) ℝ :=
  Matrix.of fun x y ↦
    if x = y then -(∑ z ∈ Finset.univ.erase x, revContactOffDiag G μ β δ x z)
    else revContactOffDiag G μ β δ x y

theorem revContactProcessGenerator_apply_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) (x : Config V) :
    revContactProcessGenerator G μ β δ x x =
      -(∑ y ∈ Finset.univ.erase x, revContactProcessGenerator G μ β δ x y) := by
  have hsum : (∑ y ∈ Finset.univ.erase x, revContactProcessGenerator G μ β δ x y) =
      ∑ y ∈ Finset.univ.erase x, revContactOffDiag G μ β δ x y := by
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp [revContactProcessGenerator, hxy]
  rw [hsum]
  simp [revContactProcessGenerator]

/-- Single-node healing transition rate `q(x, T^-_j x) = μ` for `x j = true`. -/
theorem revContactProcessGenerator_apply_healFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) {x : Config V} {j : V}
    (hj : x j = true) :
    revContactProcessGenerator G μ β δ x (healFlip x j) = μ := by
  have hxy : x ≠ healFlip x j := (healFlip_ne_self hj).symm
  simp only [revContactProcessGenerator, Matrix.of_apply, ite_eq_right hxy]
  unfold revContactOffDiag
  classical
  have hex : ∃ j', x j' = true ∧ healFlip x j = healFlip x j' := ⟨j, hj, rfl⟩
  simp [hex]

/-- Single-node scaled infection transition rate `q(x, T^+_k x) = β δ^{m_k}` for `x k = false`. -/
theorem revContactProcessGenerator_apply_infectFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) {x : Config V} {k : V}
    (hk : x k = false) :
    revContactProcessGenerator G μ β δ x (infectFlip x k) =
      β * δ ^ (infectedNeighborCount G x k) := by
  have hxy : x ≠ infectFlip x k := (infectFlip_ne_self hk).symm
  simp only [revContactProcessGenerator, Matrix.of_apply, ite_eq_right hxy]
  unfold revContactOffDiag
  classical
  have hnoheal : ¬ ∃ j, x j = true ∧ infectFlip x k = healFlip x j := by
    rintro ⟨j, hj, heq⟩
    exact healFlip_ne_infectFlip hj hk heq.symm
  have hex : ∃ k', x k' = false ∧ infectFlip x k = infectFlip x k' := ⟨k, hk, rfl⟩
  rw [ite_eq_right hnoheal, dite_eq_left hex]
  have hchoose : hex.choose = k :=
    infectFlip_inj hex.choose_spec.1 hex.choose_spec.2.symm
  rw [hchoose]

theorem revContactProcessGenerator_apply_of_ne_flips {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) {x y : Config V} (hxy : x ≠ y)
    (hheal : ∀ j, x j = true → y ≠ healFlip x j)
    (hinfect : ∀ k, x k = false → y ≠ infectFlip x k) :
    revContactProcessGenerator G μ β δ x y = 0 := by
  simp only [revContactProcessGenerator, Matrix.of_apply, ite_eq_right hxy]
  unfold revContactOffDiag
  classical
  have h1 : ¬ ∃ j, x j = true ∧ y = healFlip x j := by
    rintro ⟨j, hj, hy⟩
    exact hheal j hj hy
  have h2 : ¬ ∃ k, x k = false ∧ y = infectFlip x k := by
    rintro ⟨k, hk, hy⟩
    exact hinfect k hk hy
  rw [ite_eq_right h1, dite_eq_right h2]

/-- For nonnegative parameters `μ, β, δ ≥ 0`, `revContactProcessGenerator G μ β δ` is a
continuous-time Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem revContactProcessGenerator_isMarkovGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    (revContactProcessGenerator G μ β δ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff_hasNonnegOffDiag]
  refine ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp only [revContactProcessGenerator, Matrix.of_apply, ite_eq_right hxy]
    unfold revContactOffDiag
    classical
    split_ifs with h1 h2
    · exact hμ
    · exact mul_nonneg hβ (pow_nonneg hδ _)
    · exact le_rfl
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      revContactProcessGenerator_apply_diag, neg_add_cancel]

/-- For strictly positive parameters `μ, β, δ > 0`, `revContactProcessGenerator G μ β δ` is a
continuous-time Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem revContactProcessGenerator_isMarkovGenerator_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hδ : 0 < δ) :
    (revContactProcessGenerator G μ β δ).IsMarkovGenerator :=
  revContactProcessGenerator_isMarkovGenerator G hμ.le hβ.le hδ.le

/-- Unnormalized closed-form equilibrium weight
`π(x) = (β / μ)^{|I(x)|} δ^{|E(I(x))|}` (where `|I(x)| = N - |S(x)|` is the number of infected
nodes and `2 |E(I(x))| = ∑_{i ∈ I(x)} m_i` is twice the number of edges with both endpoints
infected) for the reversible contact process. -/
noncomputable def revContactEquilibriumWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) (x : Config V) : ℝ :=
  (β / μ) ^ (Finset.univ.filter fun v ↦ x v = true).card *
    δ ^ ((∑ i ∈ Finset.univ.filter (fun v ↦ x v = true), infectedNeighborCount G x i) / 2)

private lemma sum_infectedNeighborCount_infectFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : Config V} {k : V} (hk : x k = false) :
    (∑ i ∈ Finset.univ.filter (fun v ↦ infectFlip x k v = true),
      infectedNeighborCount G (infectFlip x k) i) =
      (∑ i ∈ Finset.univ.filter (fun v ↦ x v = true), infectedNeighborCount G x i) +
        2 * infectedNeighborCount G x k := by
  let I : Finset V := Finset.univ.filter fun v ↦ x v = true
  have hk_not_mem : k ∉ I := by
    simp [I, hk]
  have hfilter : (Finset.univ.filter fun v ↦ infectFlip x k v = true) = insert k I := by
    ext v
    by_cases hvk : v = k
    · subst hvk
      simp [I]
    · simp [I, hvk]
  have hcount_k : infectedNeighborCount G (infectFlip x k) k = infectedNeighborCount G x k := by
    rw [infectedNeighborCount_def, infectedNeighborCount_def]
    congr 1
    ext i
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_congr_right_iff]
    intro hadj
    have hik : i ≠ k := G.ne_of_adj hadj |>.symm
    simp [hik]
  have hsum_I : ∑ i ∈ I, infectedNeighborCount G (infectFlip x k) i =
      (∑ i ∈ I, infectedNeighborCount G x i) + infectedNeighborCount G x k := by
    have hpoint : ∀ i ∈ I, infectedNeighborCount G (infectFlip x k) i =
        infectedNeighborCount G x i + if G.Adj k i then 1 else 0 := by
      intro i _
      rw [infectedNeighborCount_def, infectedNeighborCount_def]
      by_cases hadj : G.Adj i k
      · have hmem_k : k ∈ G.neighborFinset i := (G.mem_neighborFinset i k).mpr hadj
        have hadj_ki : G.Adj k i := G.adj_comm k i |>.mpr hadj
        have hk_not : k ∉ (G.neighborFinset i).filter (fun v ↦ x v = true) := by
          simp [hk]
        have hfilt_eq : ((G.neighborFinset i).filter fun v ↦ infectFlip x k v = true) =
            insert k ((G.neighborFinset i).filter fun v ↦ x v = true) := by
          ext v
          by_cases hvk : v = k
          · subst hvk
            simp [hmem_k]
          · simp [hvk]
        rw [hfilt_eq, Finset.card_insert_of_notMem hk_not, ite_eq_left hadj_ki]
      · have hnot_mem_k : k ∉ G.neighborFinset i := by
          simpa [SimpleGraph.mem_neighborFinset] using hadj
        have hadj_ki : ¬ G.Adj k i := by
          rw [G.adj_comm]
          exact hadj
        have hfilt_eq : ((G.neighborFinset i).filter fun v ↦ infectFlip x k v = true) =
            ((G.neighborFinset i).filter fun v ↦ x v = true) := by
          ext v
          by_cases hvk : v = k
          · subst hvk
            simp [hnot_mem_k]
          · simp [hvk]
        rw [hfilt_eq, ite_eq_right hadj_ki, add_zero]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_boole, Nat.cast_id, infectedNeighborCount_def]
    congr 1
    ext i
    simp [I, SimpleGraph.mem_neighborFinset, and_comm]
  rw [hfilter, Finset.sum_insert hk_not_mem, hcount_k, hsum_I]
  ring

private lemma even_sum_infectedNeighborCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) :
    2 ∣ ∑ i ∈ Finset.univ.filter (fun v ↦ x v = true), infectedNeighborCount G x i := by
  classical
  have hgen : ∀ y : Config V,
      2 ∣ ∑ i ∈ Finset.univ.filter (fun v ↦ y v = true), infectedNeighborCount G y i := by
    intro y
    suffices ∀ n, (Finset.univ.filter fun v ↦ y v = true).card = n →
        2 ∣ ∑ i ∈ Finset.univ.filter (fun v ↦ y v = true), infectedNeighborCount G y i from
      this _ rfl
    intro n
    induction n generalizing y with
    | zero =>
      intro h0
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      exact dvd_zero 2
    | succ n ih =>
      intro hcard
      have hne : (Finset.univ.filter fun v ↦ y v = true).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨k, hk_mem⟩
      have hyk : y k = true := (Finset.mem_filter.mp hk_mem).2
      let u : Config V := healFlip y k
      have huk : u k = false := healFlip_apply_self y k
      have hy_eq : y = infectFlip u k := by
        ext v
        by_cases hvk : v = k
        · subst hvk
          simp [hyk]
        · simp [u, hvk]
      have hu_card : (Finset.univ.filter fun v ↦ u v = true).card = n := by
        have hk_not : k ∉ Finset.univ.filter (fun v ↦ u v = true) := by simp [huk]
        have hfeq : (Finset.univ.filter fun v ↦ y v = true) =
            insert k (Finset.univ.filter fun v ↦ u v = true) := by
          rw [hy_eq]
          ext v
          by_cases hvk : v = k
          · subst hvk
            simp
          · simp [hvk]
        rw [hfeq, Finset.card_insert_of_notMem hk_not] at hcard
        omega
      rw [hy_eq, sum_infectedNeighborCount_infectFlip G huk]
      exact dvd_add (ih u hu_card) (dvd_mul_right 2 _)
  exact hgen x

/-- Detailed balance (reversibility) of `revContactProcessGenerator`: for
`μ > 0`, `revContactEquilibriumWeight G μ β δ` satisfies
`π(x) Q(x, y) = π(y) Q(y, x)` for all configurations `x, y : Config V` (and is strictly positive
whenever `μ, β, δ > 0`). -/
theorem revContactProcessGenerator_detailedBalance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ : ℝ} (hμ : 0 < μ) (β δ : ℝ)
    (x y : Config V) :
    revContactEquilibriumWeight G μ β δ x * revContactProcessGenerator G μ β δ x y =
      revContactEquilibriumWeight G μ β δ y * revContactProcessGenerator G μ β δ y x := by
  by_cases hxy : x = y
  · subst hxy
    rfl
  · have hμ_ne : μ ≠ 0 := hμ.ne'
    have hinfect_case : ∀ {u w : Config V} {k : V}, u k = false → w = infectFlip u k →
        revContactEquilibriumWeight G μ β δ u * revContactProcessGenerator G μ β δ u w =
          revContactEquilibriumWeight G μ β δ w * revContactProcessGenerator G μ β δ w u := by
      intro u w k huk hw
      subst hw
      have hwk : infectFlip u k k = true := infectFlip_apply_self u k
      have heal_back : healFlip (infectFlip u k) k = u := by
        ext v
        by_cases hvk : v = k
        · subst hvk
          rw [healFlip_apply_self, huk]
        · rw [healFlip_apply_of_ne _ hvk, infectFlip_apply_of_ne _ hvk]
      have hback_rate : revContactProcessGenerator G μ β δ (infectFlip u k) u = μ := by
        have hr := revContactProcessGenerator_apply_healFlip G μ β δ hwk
        rwa [heal_back] at hr
      rw [revContactProcessGenerator_apply_infectFlip G μ β δ huk, hback_rate]
      unfold revContactEquilibriumWeight
      have hcard_inf : (Finset.univ.filter fun v ↦ infectFlip u k v = true).card =
          (Finset.univ.filter fun v ↦ u v = true).card + 1 := by
        have hk_not : k ∉ Finset.univ.filter (fun v ↦ u v = true) := by simp [huk]
        have hfeq : (Finset.univ.filter fun v ↦ infectFlip u k v = true) =
            insert k (Finset.univ.filter fun v ↦ u v = true) := by
          ext v
          by_cases hvk : v = k
          · subst hvk
            simp
          · simp [hvk]
        rw [hfeq, Finset.card_insert_of_notMem hk_not]
      have hsum_deg := sum_infectedNeighborCount_infectFlip G huk
      rcases even_sum_infectedNeighborCount G u with ⟨e, he⟩
      have hdiv1 : (∑ i ∈ Finset.univ.filter (fun v ↦ u v = true),
          infectedNeighborCount G u i) / 2 = e := by
        rw [he]
        omega
      have hdiv2 : (∑ i ∈ Finset.univ.filter (fun v ↦ infectFlip u k v = true),
          infectedNeighborCount G (infectFlip u k) i) / 2 =
          e + infectedNeighborCount G u k := by
        rw [hsum_deg, he]
        omega
      rw [hcard_inf, hdiv1, hdiv2, pow_succ, pow_add]
      set c := (Finset.univ.filter fun v ↦ u v = true).card
      have hcancel : (β / μ) * μ = β := div_mul_cancel₀ β hμ_ne
      calc
        ((β / μ) ^ c * δ ^ e) * (β * δ ^ infectedNeighborCount G u k)
          = (β / μ) ^ c * β * (δ ^ e * δ ^ infectedNeighborCount G u k) := by ring
        _ = (β / μ) ^ c * ((β / μ) * μ) * (δ ^ e * δ ^ infectedNeighborCount G u k) := by
            rw [hcancel]
        _ = ((β / μ) ^ c * (β / μ) * (δ ^ e * δ ^ infectedNeighborCount G u k)) * μ := by ring
    by_cases hheal : ∃ j, x j = true ∧ y = healFlip x j
    · rcases hheal with ⟨j, hj, rfl⟩
      have hyj : healFlip x j j = false := healFlip_apply_self x j
      have hinfect : x = infectFlip (healFlip x j) j := by
        ext v
        by_cases hvj : v = j
        · subst hvj
          simp [hj]
        · simp [hvj]
      exact (hinfect_case hyj hinfect).symm
    · by_cases hinfect : ∃ k, x k = false ∧ y = infectFlip x k
      · rcases hinfect with ⟨k, hk, hy⟩
        exact hinfect_case hk hy
      · push Not at hheal hinfect
        have hxy0 : revContactProcessGenerator G μ β δ x y = 0 :=
          revContactProcessGenerator_apply_of_ne_flips G μ β δ hxy hheal hinfect
        have hyx0 : revContactProcessGenerator G μ β δ y x = 0 := by
          refine revContactProcessGenerator_apply_of_ne_flips G μ β δ (Ne.symm hxy)
            (fun j hyj hxeq ↦ ?_) (fun k hyk hxeq ↦ ?_)
          · have hxj : x j = false := by
              rw [hxeq, healFlip_apply_self]
            have hy_eq : y = infectFlip x j := by
              ext v
              by_cases hvj : v = j
              · subst hvj
                simp [hyj]
              · have hv : x v = healFlip y j v := congr_fun hxeq v
                rw [healFlip_apply_of_ne y hvj] at hv
                rw [infectFlip_apply_of_ne x hvj, hv]
            exact hinfect j hxj hy_eq
          · have hxk : x k = true := by
              rw [hxeq, infectFlip_apply_self]
            have hy_eq : y = healFlip x k := by
              ext v
              by_cases hvk : v = k
              · subst hvk
                simp [hyk]
              · have hv : x v = infectFlip y k v := congr_fun hxeq v
                rw [infectFlip_apply_of_ne y hvk] at hv
                rw [healFlip_apply_of_ne x hvk, hv]
            exact hheal k hxk hy_eq
        rw [hxy0, hyx0, mul_zero, mul_zero]

/-- Exact departure (holding-time) rate formula for the reversible contact process:
`departureRate Q x = (N - |S(x)|) μ + ∑_{k ∈ S(x)} β δ^{m_k}`. -/
theorem revContactProcessGenerator_departureRate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) (x : Config V) :
    Matrix.departureRate (revContactProcessGenerator G μ β δ) x =
      ((Fintype.card V - (susceptibleSet x).card : ℕ) : ℝ) * μ +
        ∑ k ∈ susceptibleSet x, β * δ ^ (infectedNeighborCount G x k) := by
  rw [Matrix.departureRate_def]
  let Q := revContactProcessGenerator G μ β δ
  let infNodes : Finset V := Finset.univ.filter fun j ↦ x j = true
  let healSet : Finset (Config V) := infNodes.image (healFlip x)
  let infectSet : Finset (Config V) := (susceptibleSet x).image (infectFlip x)
  have hsub : healSet ∪ infectSet ⊆ Finset.univ.erase x := by
    intro y hy
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ y⟩
    rcases Finset.mem_union.mp hy with hyH | hyI
    · rcases Finset.mem_image.mp hyH with ⟨j, hj, rfl⟩
      exact healFlip_ne_self (Finset.mem_filter.mp hj).2
    · rcases Finset.mem_image.mp hyI with ⟨k, hk, rfl⟩
      exact infectFlip_ne_self ((mem_susceptibleSet_iff x k).mp hk)
  have hzero : ∀ y ∈ Finset.univ.erase x, y ∉ healSet ∪ infectSet → Q x y = 0 := by
    intro y hy hnot
    rw [Finset.mem_union, not_or] at hnot
    refine revContactProcessGenerator_apply_of_ne_flips G μ β δ (Finset.ne_of_mem_erase hy).symm
      (fun j hj heq ↦ hnot.1 ?_) (fun k hk heq ↦ hnot.2 ?_)
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, heq.symm⟩
    · exact Finset.mem_image.mpr ⟨k, (mem_susceptibleSet_iff x k).mpr hk, heq.symm⟩
  have hdisj : Disjoint healSet infectSet := by
    rw [Finset.disjoint_left]
    intro y hyH hyI
    rcases Finset.mem_image.mp hyH with ⟨j, hj, rfl⟩
    rcases Finset.mem_image.mp hyI with ⟨k, hk, heq⟩
    exact healFlip_ne_infectFlip (Finset.mem_filter.mp hj).2
      ((mem_susceptibleSet_iff x k).mp hk) heq.symm
  have hsum_union : ∑ y ∈ Finset.univ.erase x, Q x y =
      (∑ y ∈ healSet, Q x y) + (∑ y ∈ infectSet, Q x y) := by
    rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
  have hsum_heal : ∑ y ∈ healSet, Q x y =
      ((Fintype.card V - (susceptibleSet x).card : ℕ) : ℝ) * μ := by
    have hinj : Set.InjOn (healFlip x) (infNodes : Set V) := by
      intro j₁ hj₁ j₂ _ heq
      exact healFlip_inj (Finset.mem_filter.mp hj₁).2 heq
    rw [Finset.sum_image hinj]
    have hterm : ∑ j ∈ infNodes, Q x (healFlip x j) = ∑ _j ∈ infNodes, μ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact revContactProcessGenerator_apply_healFlip G μ β δ (Finset.mem_filter.mp hj).2
    rw [hterm, Finset.sum_const, nsmul_eq_mul, card_infected_eq_sub]
  have hsum_infect : ∑ y ∈ infectSet, Q x y =
      ∑ k ∈ susceptibleSet x, β * δ ^ (infectedNeighborCount G x k) := by
    have hinj : Set.InjOn (infectFlip x) (susceptibleSet x : Set V) := by
      intro k₁ hk₁ k₂ _ heq
      exact infectFlip_inj ((mem_susceptibleSet_iff x k₁).mp hk₁) heq
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact revContactProcessGenerator_apply_infectFlip G μ β δ ((mem_susceptibleSet_iff x k).mp hk)
  change ∑ y ∈ Finset.univ.erase x, Q x y = _
  rw [hsum_union, hsum_heal, hsum_infect]

/-- Degree-grouped departure-rate expansion (`Network_Process_Estimation_format.tex:978-980`):
when every vertex of `G` has degree at most `dmax`, grouping susceptible vertices by their
infected neighbor count `d ∈ {0, ..., dmax}` expresses `departureRate Q x` linearly in
`μ, β, β δ, ..., β δ^{dmax}`. -/
theorem revContactProcessGenerator_departureRate_eq_sum_degree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {dmax : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ dmax) (μ β δ : ℝ) (x : Config V) :
    Matrix.departureRate (revContactProcessGenerator G μ β δ) x =
      ((Fintype.card V - (susceptibleSet x).card : ℕ) : ℝ) * μ +
        ∑ d ∈ Finset.range (dmax + 1),
          (((susceptibleSet x).filter fun k ↦ infectedNeighborCount G x k = d).card : ℝ) *
            (β * δ ^ d) := by
  rw [revContactProcessGenerator_departureRate]
  congr 1
  have hmaps : Set.MapsTo (infectedNeighborCount G x) (susceptibleSet x : Set V)
      (Finset.range (dmax + 1) : Set ℕ) := by
    intro k _
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le ((infectedNeighborCount_le_degree G x k).trans (hdeg k))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hterm : ∑ k ∈ (susceptibleSet x).filter (fun k ↦ infectedNeighborCount G x k = d),
      β * δ ^ (infectedNeighborCount G x k) =
      ∑ _k ∈ (susceptibleSet x).filter (fun k ↦ infectedNeighborCount G x k = d), β * δ ^ d := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [(Finset.mem_filter.mp hk).2]
  rw [hterm, Finset.sum_const, nsmul_eq_mul]

/-- Lifted feature matrix `F` of dimension `|holdingClasses Q| × (dmax + 2)` (indexed by
`Finset (Config V) × Fin (dmax + 2)`) for the reversible contact process. -/
noncomputable def revContactFeatureMatrix {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (dmax : ℕ) :
    Matrix (Finset (Config V)) (Fin (dmax + 2)) ℝ :=
  Matrix.of fun H idx ↦
    if hH : H.Nonempty then
      Fin.cases
        ((Fintype.card V - (susceptibleSet hH.choose).card : ℕ) : ℝ)
        (fun d : Fin (dmax + 1) ↦
          (((susceptibleSet hH.choose).filter fun k ↦
            infectedNeighborCount G hH.choose k = d.1).card : ℝ))
        idx
    else 0

/-- Lifted parameter vector `θ = [μ, β, β δ, ..., β δ^{dmax}]ᵀ` of length `dmax + 2` for the
reversible contact process. -/
def revContactLiftedParam (dmax : ℕ) (μ β δ : ℝ) : Fin (dmax + 2) → ℝ :=
  Fin.cases μ (fun d : Fin (dmax + 1) ↦ β * δ ^ d.1)

@[simp]
theorem revContactLiftedParam_zero (dmax : ℕ) (μ β δ : ℝ) :
    revContactLiftedParam dmax μ β δ 0 = μ := by
  simp [revContactLiftedParam]

@[simp]
theorem revContactLiftedParam_succ (dmax : ℕ) (μ β δ : ℝ) (d : Fin (dmax + 1)) :
    revContactLiftedParam dmax μ β δ d.succ = β * δ ^ d.1 := by
  simp [revContactLiftedParam]

/-- The reversible contact process generator satisfies `HasLinearHoldingRates` with respect to
`revContactFeatureMatrix G dmax` and `revContactLiftedParam dmax μ β δ` when every vertex of `G`
has degree at most `dmax`. -/
theorem revContactProcess_hasLinearHoldingRates {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {dmax : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ dmax) {μ β δ : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    HasLinearHoldingRates (revContactProcessGenerator G μ β δ)
      (revContactFeatureMatrix G dmax) (revContactLiftedParam dmax μ β δ) := by
  rw [hasLinearHoldingRates_iff]
  intro H hH
  let Q := revContactProcessGenerator G μ β δ
  have hQ : Q.IsMarkovGenerator := revContactProcessGenerator_isMarkovGenerator G hμ hβ hδ
  rcases (mem_holdingClasses_iff Q H).mp hH with ⟨x₀, rfl⟩
  have hne : (holdingClass Q x₀).Nonempty := holdingClass_nonempty Q x₀
  have hrate : holdingClassRate Q (holdingClass Q x₀) =
      Matrix.departureRate Q hne.choose := by
    refine holdingClassRate_eq_departureRate hQ (fun i hi j hj ↦ ?_) hne.choose_spec
    exact ((mem_holdingClass_iff Q x₀ i).mp hi).symm.trans ((mem_holdingClass_iff Q x₀ j).mp hj)
  rw [hrate, revContactProcessGenerator_departureRate_eq_sum_degree G hdeg]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, revContactFeatureMatrix,
    Matrix.of_apply, dite_eq_left hne, Fin.cases_zero, Fin.cases_succ,
    revContactLiftedParam_zero, revContactLiftedParam_succ]
  rw [← Fin.sum_univ_eq_sum_range (fun d ↦
      (((susceptibleSet hne.choose).filter fun k ↦
        infectedNeighborCount G hne.choose k = d).card : ℝ) * (β * δ ^ d)),
    Fin.sum_univ_succ]

end ReversibleGenerator

/-! ### 2. Holding-Class Invariance, Counterexamples, and Bounds -/

section ReversibleBounds

/-- Multiset `{m_k : k ∈ S(x)}` of infected-neighbor counts across all susceptible vertices in
configuration `x`. -/
def susceptibleNeighborMultiset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) : Multiset ℕ :=
  (susceptibleSet x).val.map (infectedNeighborCount G x)

@[simp]
theorem card_susceptibleNeighborMultiset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) :
    (susceptibleNeighborMultiset G x).card = (susceptibleSet x).card := by
  simp [susceptibleNeighborMultiset]

/-- Mapping `f : ℕ → ℝ` over `susceptibleNeighborMultiset G x` sums `f (m_k)` over `k ∈ S(x)`. -/
theorem sum_map_susceptibleNeighborMultiset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) (f : ℕ → ℝ) :
    ((susceptibleNeighborMultiset G x).map f).sum =
      ∑ k ∈ susceptibleSet x, f (infectedNeighborCount G x k) := by
  simp only [susceptibleNeighborMultiset, Multiset.map_map, Function.comp_def]
  rfl

/-- Sufficiency of the reversible-contact multiset invariant: if two configurations have the
same multiset
of infected-neighbor counts across susceptible vertices, then they belong to the same holding
class. -/
theorem revContactProcess_sameHoldingClass_of_multiset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (μ β δ : ℝ) {x x' : Config V}
    (hm : susceptibleNeighborMultiset G x = susceptibleNeighborMultiset G x') :
    (holdingSetoid (revContactProcessGenerator G μ β δ)).r x x' := by
  have hs : (susceptibleSet x).card = (susceptibleSet x').card := by
    rw [← card_susceptibleNeighborMultiset G x, ← card_susceptibleNeighborMultiset G x', hm]
  have hsum : ∑ k ∈ susceptibleSet x, β * δ ^ (infectedNeighborCount G x k) =
      ∑ k ∈ susceptibleSet x', β * δ ^ (infectedNeighborCount G x' k) := by
    rw [← sum_map_susceptibleNeighborMultiset G x (fun d ↦ β * δ ^ d),
      ← sum_map_susceptibleNeighborMultiset G x' (fun d ↦ β * δ ^ d), hm]
  rw [holdingSetoid_iff, revContactProcessGenerator_apply_diag,
    revContactProcessGenerator_apply_diag, ← Matrix.departureRate_def,
    ← Matrix.departureRate_def, revContactProcessGenerator_departureRate,
    revContactProcessGenerator_departureRate, hs, hsum]

private lemma infectedNeighborCount_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : Config V) (k : V) :
    infectedNeighborCount G x k =
      ∑ i : V, if x i = true ∧ G.Adj i k then 1 else 0 := by
  rw [infectedNeighborCount_eq_sum_adjMatrix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SimpleGraph.adjMatrix_apply]
  by_cases hx : x i = true <;> by_cases ha : G.Adj i k <;> simp [hx, ha]

/-- Erratum counterexample for the set-equality hypothesis: set equality of `{m_k : k ∈ S(x)}`
together with
`|S(x)| = |S(x')|` is NOT sufficient to place two configurations in the same holding class. On the
4-vertex path `0 — 1 — 2 — 3` with `(μ, β, δ) = (1, 1, 2)`, configurations
`![true, false, false, false]` and `![false, true, false, false]` both have `3` susceptible
vertices and image `{0, 1}`, yet their departure rates are `5 ≠ 6`. -/
theorem revContactProcess_finset_eq_not_sufficient :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (x x' : Config (Fin 4)),
      (susceptibleSet x).card = (susceptibleSet x').card ∧
      (susceptibleSet x).image (infectedNeighborCount G x) =
        (susceptibleSet x').image (infectedNeighborCount G x') ∧
      ¬ (holdingSetoid (revContactProcessGenerator G 1 1 2)).r x x' := by
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromEdgeSet
      {s((0 : Fin 4), (1 : Fin 4)), s((1 : Fin 4), (2 : Fin 4)), s((2 : Fin 4), (3 : Fin 4))}
  classical
  let x : Config (Fin 4) := ![true, false, false, false]
  let x' : Config (Fin 4) := ![false, true, false, false]
  have hfin1 : susceptibleSet x = {1, 2, 3} := by
    ext v
    fin_cases v <;> simp [x]
  have hfin2 : susceptibleSet x' = {0, 2, 3} := by
    ext v
    fin_cases v <;> simp [x']
  have hs1 : (susceptibleSet x).card = 3 := by
    rw [hfin1]
    decide
  have hs2 : (susceptibleSet x').card = 3 := by
    rw [hfin2]
    decide
  have hm1_1 : infectedNeighborCount G x 1 = 1 := by
    rw [infectedNeighborCount_eq_sum, Fin.sum_univ_four]
    decide
  have hm1_2 : infectedNeighborCount G x 2 = 0 := by
    rw [infectedNeighborCount_eq_sum, Fin.sum_univ_four]
    decide
  have hm1_3 : infectedNeighborCount G x 3 = 0 := by
    rw [infectedNeighborCount_eq_sum, Fin.sum_univ_four]
    decide
  have hm2_0 : infectedNeighborCount G x' 0 = 1 := by
    rw [infectedNeighborCount_eq_sum, Fin.sum_univ_four]
    decide
  have hm2_2 : infectedNeighborCount G x' 2 = 1 := by
    rw [infectedNeighborCount_eq_sum, Fin.sum_univ_four]
    decide
  have hm2_3 : infectedNeighborCount G x' 3 = 0 := by
    rw [infectedNeighborCount_eq_sum, Fin.sum_univ_four]
    decide
  refine ⟨G, inferInstance, x, x', hs1.trans hs2.symm, ?_, ?_⟩
  · rw [hfin1, hfin2]
    simp only [Finset.image_insert, Finset.image_singleton, hm1_1, hm1_2, hm1_3,
      hm2_0, hm2_2, hm2_3]
    decide
  · rw [holdingSetoid_iff, revContactProcessGenerator_apply_diag,
      revContactProcessGenerator_apply_diag, ← Matrix.departureRate_def,
      ← Matrix.departureRate_def, revContactProcessGenerator_departureRate,
      revContactProcessGenerator_departureRate]
    have hsum1 : ∑ k ∈ susceptibleSet x, (1 : ℝ) * (2 : ℝ) ^ (infectedNeighborCount G x k) = 4 := by
      rw [hfin1]
      simp [hm1_1, hm1_2, hm1_3]
      norm_num
    have hsum2 :
        ∑ k ∈ susceptibleSet x', (1 : ℝ) * (2 : ℝ) ^ (infectedNeighborCount G x' k) = 5 := by
      rw [hfin2]
      simp [hm2_0, hm2_2, hm2_3]
      norm_num
    rw [hs1, hs2, hsum1, hsum2]
    norm_num

/-- Erratum counterexample for the necessity direction: even for strictly
positive parameters `(μ, β, δ) = (1, 1, 1)`, two configurations on the 3-vertex path `0 — 1 — 2`
(`![false, false, false]` and `![true, false, false]`) can share the same departure rate `3`
(hence belong to the same holding class) while having distinct multisets (and even distinct
cardinalities) of susceptible infected-neighbor counts. -/
theorem revContactProcess_sameHoldingClass_not_iff_unconditional :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (μ β δ : ℝ) (x x' : Config (Fin 3)),
      0 < μ ∧ 0 < β ∧ 0 < δ ∧
      (holdingSetoid (revContactProcessGenerator G μ β δ)).r x x' ∧
      susceptibleNeighborMultiset G x ≠ susceptibleNeighborMultiset G x' := by
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromEdgeSet {s((0 : Fin 3), (1 : Fin 3)), s((1 : Fin 3), (2 : Fin 3))}
  classical
  let x : Config (Fin 3) := ![false, false, false]
  let x' : Config (Fin 3) := ![true, false, false]
  have hfin1 : susceptibleSet x = {0, 1, 2} := by
    ext v
    fin_cases v <;> simp [x]
  have hfin2 : susceptibleSet x' = {1, 2} := by
    ext v
    fin_cases v <;> simp [x']
  have hs1 : (susceptibleSet x).card = 3 := by
    rw [hfin1]
    decide
  have hs2 : (susceptibleSet x').card = 2 := by
    rw [hfin2]
    decide
  refine ⟨G, inferInstance, 1, 1, 1, x, x', by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [holdingSetoid_iff, revContactProcessGenerator_apply_diag,
      revContactProcessGenerator_apply_diag, ← Matrix.departureRate_def,
      ← Matrix.departureRate_def, revContactProcessGenerator_departureRate,
      revContactProcessGenerator_departureRate]
    have hsum1 :
        ∑ k ∈ susceptibleSet x, (1 : ℝ) * (1 : ℝ) ^ (infectedNeighborCount G x k) = 3 := by
      rw [hfin1]
      simp
    have hsum2 :
        ∑ k ∈ susceptibleSet x', (1 : ℝ) * (1 : ℝ) ^ (infectedNeighborCount G x' k) = 2 := by
      rw [hfin2]
      simp
    rw [hs1, hs2, hsum1, hsum2]
    norm_num
  · intro hmul
    have hcard := congr_arg Multiset.card hmul
    rw [card_susceptibleNeighborMultiset, card_susceptibleNeighborMultiset] at hcard
    omega

private lemma multiset_eq_of_sigma_sym_eq {N : ℕ} {bound : ℕ → ℕ}
    {s₁ s₂ : Fin (N + 1)} {m₁ : Sym (Fin (bound s₁.1 + 1)) s₁.1}
    {m₂ : Sym (Fin (bound s₂.1 + 1)) s₂.1}
    (h : (⟨s₁, m₁⟩ : Σ s : Fin (N + 1), Sym (Fin (bound s.1 + 1)) s.1) = ⟨s₂, m₂⟩) :
    m₁.1.map Fin.val = m₂.1.map Fin.val := by
  cases h
  rfl

private lemma revContactProcess_numHoldingClasses_le_sum_choose {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (bound : ℕ → ℕ)
    (hbound : ∀ x : Config V, ∀ k ∈ susceptibleSet x,
      infectedNeighborCount G x k ≤ bound (susceptibleSet x).card)
    {μ β δ : ℝ} (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) :
    numHoldingClasses (revContactProcessGenerator G μ β δ) ≤
      ∑ s ∈ Finset.range (Fintype.card V + 1), (bound s + s).choose s := by
  classical
  let N := Fintype.card V
  let Q := revContactProcessGenerator G μ β δ
  have hQ : Q.IsMarkovGenerator := revContactProcessGenerator_isMarkovGenerator G hμ hβ hδ
  let α := Σ s : Fin (N + 1), Sym (Fin (bound s.1 + 1)) s.1
  let liftSym : ∀ x : Config V, Sym (Fin (bound (susceptibleSet x).card + 1))
      (susceptibleSet x).card := fun x ↦
    ⟨(susceptibleNeighborMultiset G x).attach.map fun d ↦
        ⟨d.1, by
          rcases Multiset.mem_map.mp d.2 with ⟨k, hk, hdk⟩
          rw [← hdk]
          exact Nat.lt_succ_of_le (hbound x k hk)⟩,
      by simp⟩
  have hlift_val : ∀ x : Config V,
      ((liftSym x).1.map Fin.val) = susceptibleNeighborMultiset G x := by
    intro x
    simp only [liftSym, Multiset.map_map, Function.comp_def]
    exact Multiset.attach_map_val _
  let f : Config V → α := fun x ↦
    ⟨⟨(susceptibleSet x).card, Nat.lt_succ_of_le (card_susceptibleSet_le x)⟩, liftSym x⟩
  have hfac := numHoldingClasses_le_card_image_of_factor hQ f fun x x' hEq ↦ by
    have hmul_eq : susceptibleNeighborMultiset G x = susceptibleNeighborMultiset G x' := by
      rw [← hlift_val x, ← hlift_val x']
      exact multiset_eq_of_sigma_sym_eq hEq
    have hr := revContactProcess_sameHoldingClass_of_multiset_eq G μ β δ hmul_eq
    exact (holdingSetoid_iff_departureRate hQ x x').mp hr
  have hcard_le : (Finset.univ.image f).card ≤ Fintype.card α := Finset.card_le_univ _
  have hcard_alpha : Fintype.card α =
      ∑ s ∈ Finset.range (N + 1), (bound s + s).choose s := by
    simp only [α, Fintype.card_sigma, Sym.card_sym_eq_choose, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun s ↦ (bound s + 1 + s - 1).choose s)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    omega
  exact hfac.trans (hcard_le.trans_eq hcard_alpha)

/-- Exponential upper bound: on any interaction
network with `N = |V|` vertices, the number of holding classes of the reversible contact process
satisfies `K ≤ 2^N`. -/
theorem revContactProcess_numHoldingClasses_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {μ β δ : ℝ}
    (hμ : 0 < μ) (hβ : 0 < β) (hδ : 0 < δ) :
    numHoldingClasses (revContactProcessGenerator G μ β δ) ≤ 2 ^ Fintype.card V := by
  have hle := revContactProcess_numHoldingClasses_le_sum_choose G
    (fun s ↦ Fintype.card V - s)
    (fun x k _ ↦ infectedNeighborCount_le_infected_card G x k) hμ.le hβ.le hδ.le
  have hsum : ∑ s ∈ Finset.range (Fintype.card V + 1), ((Fintype.card V - s) + s).choose s =
      ∑ s ∈ Finset.range (Fintype.card V + 1), (Fintype.card V).choose s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [Nat.sub_add_cancel hs_le]
  rw [hsum, Nat.sum_range_choose] at hle
  exact hle

/-- General degree-bounded stars-and-bars bound: if every vertex of `G` has
degree at most `dmax`, then `K ≤ ∑_{s=0}^N choose(min(N - s, dmax) + s, s)`. -/
theorem revContactProcess_numHoldingClasses_le_of_degree_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {dmax : ℕ} (hdeg : ∀ v : V, G.degree v ≤ dmax)
    {μ β δ : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hδ : 0 < δ) :
    numHoldingClasses (revContactProcessGenerator G μ β δ) ≤
      ∑ s ∈ Finset.range (Fintype.card V + 1), (min (Fintype.card V - s) dmax + s).choose s :=
  revContactProcess_numHoldingClasses_le_sum_choose G
    (fun s ↦ min (Fintype.card V - s) dmax)
    (fun x k _ ↦ le_min (infectedNeighborCount_le_infected_card G x k)
      ((infectedNeighborCount_le_degree G x k).trans (hdeg k)))
    hμ.le hβ.le hδ.le

/-- Split-factorial degree-bounded upper bound: when `dmax ≤ N`, splitting
the sum at `s = N - dmax` yields
`K ≤ ∑_{s=0}^{N - dmax} (dmax + s)! / (s! dmax!) + ∑_{s=N - dmax + 1}^N N! / (s! (N - s)!)`. -/
theorem revContactProcess_numHoldingClasses_le_split_factorial {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {dmax : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ dmax) (hdmax : dmax ≤ Fintype.card V)
    {μ β δ : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hδ : 0 < δ) :
    numHoldingClasses (revContactProcessGenerator G μ β δ) ≤
      (∑ s ∈ Finset.Icc 0 (Fintype.card V - dmax),
        (dmax + s).factorial / (s.factorial * dmax.factorial)) +
      (∑ s ∈ Finset.Icc (Fintype.card V - dmax + 1) (Fintype.card V),
        (Fintype.card V).factorial / (s.factorial * (Fintype.card V - s).factorial)) := by
  let N := Fintype.card V
  have hle := revContactProcess_numHoldingClasses_le_of_degree_le G hdeg hμ hβ hδ
  have hrange : Finset.range (N + 1) = Finset.Icc 0 N := by
    ext s
    simp
  have hsplit : ∑ s ∈ Finset.Icc 0 N, (min (N - s) dmax + s).choose s =
      (∑ s ∈ Finset.Icc 0 (N - dmax), (min (N - s) dmax + s).choose s) +
      (∑ s ∈ Finset.Icc (N - dmax + 1) N, (min (N - s) dmax + s).choose s) := by
    symm
    exact Finset.sum_Ico_consecutive (fun s ↦ (min (N - s) dmax + s).choose s)
      (Nat.zero_le _) (Nat.succ_le_of_lt (by omega))
  have hpart1 : ∑ s ∈ Finset.Icc 0 (N - dmax), (min (N - s) dmax + s).choose s =
      ∑ s ∈ Finset.Icc 0 (N - dmax), (dmax + s).factorial / (s.factorial * dmax.factorial) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_le : s ≤ N - dmax := (Finset.mem_Icc.mp hs).2
    have hmin : min (N - s) dmax = dmax := Nat.min_eq_right (by omega)
    rw [hmin, Nat.choose_eq_factorial_div_factorial (Nat.le_add_left s dmax), Nat.add_sub_cancel]
  have hpart2 : ∑ s ∈ Finset.Icc (N - dmax + 1) N, (min (N - s) dmax + s).choose s =
      ∑ s ∈ Finset.Icc (N - dmax + 1) N, N.factorial / (s.factorial * (N - s).factorial) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hmem := Finset.mem_Icc.mp hs
    have hmin : min (N - s) dmax = N - s := Nat.min_eq_left (by omega)
    rw [hmin, Nat.sub_add_cancel hmem.2, Nat.choose_eq_factorial_div_factorial hmem.2]
  change numHoldingClasses (revContactProcessGenerator G μ β δ) ≤ _
  rw [hrange, hsplit, hpart1, hpart2] at hle
  exact hle

end ReversibleBounds

/-! ### 3. Section 7 Parameter Estimation Error Metrics (, lines 1102–1128) -/

section ErrorMetrics

/-- Symmetric mean absolute percentage error
`SMAPE = (100 / L) ∑_{i=1}^L |est_i - truth_i| / (|est_i| + |truth_i|)`. -/
@[expose] noncomputable def symmetricMeanAbsolutePercentageError {L : ℕ} (est truth : Fin L → ℝ) :
    ℝ :=
  (100 / (L : ℝ)) * ∑ i : Fin L, |est i - truth i| / (|est i| + |truth i|)

/-- Definitional unfolding of `symmetricMeanAbsolutePercentageError`. -/
theorem symmetricMeanAbsolutePercentageError_def {L : ℕ} (est truth : Fin L → ℝ) :
    symmetricMeanAbsolutePercentageError est truth =
      (100 / (L : ℝ)) * ∑ i : Fin L, |est i - truth i| / (|est i| + |truth i|) :=
  rfl

/-- SMAPE is always nonnegative (`0 ≤ SMAPE`). -/
theorem symmetricMeanAbsolutePercentageError_nonneg {L : ℕ} (est truth : Fin L → ℝ) :
    0 ≤ symmetricMeanAbsolutePercentageError est truth := by
  unfold symmetricMeanAbsolutePercentageError
  refine mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg L)) ?_
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact div_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

/-- SMAPE is bounded above by `100` (`SMAPE ≤ 100`, ). -/
theorem symmetricMeanAbsolutePercentageError_le_hundred {L : ℕ} (est truth : Fin L → ℝ) :
    symmetricMeanAbsolutePercentageError est truth ≤ 100 := by
  unfold symmetricMeanAbsolutePercentageError
  by_cases hL : L = 0
  · subst hL
    simp
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
    have hterm : ∀ i : Fin L,
        |est i - truth i| / (|est i| + |truth i|) ≤ 1 := by
      intro i
      refine div_le_one_of_le₀ ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
      exact abs_sub_le (est i) 0 (truth i) |> fun h ↦ by simpa using h
    have hsum : ∑ i : Fin L, |est i - truth i| / (|est i| + |truth i|) ≤ (L : ℝ) := by
      have h1 : ∑ i : Fin L, |est i - truth i| / (|est i| + |truth i|) ≤ ∑ _i : Fin L, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      simpa using h1
    calc
      (100 / (L : ℝ)) * ∑ i : Fin L, |est i - truth i| / (|est i| + |truth i|)
        ≤ (100 / (L : ℝ)) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) hL_pos.le)
      _ = 100 := div_mul_cancel₀ 100 hL_ne

/-- When `0 < L`, `est i = 0` for all `i`, and `truth i ≠ 0` for all `i`, SMAPE equals `100`
(`100%` error on identically zero estimates when the ground truth is nonzero, ). -/
theorem symmetricMeanAbsolutePercentageError_eq_hundred_of_zero_est {L : ℕ} (hL : 0 < L)
    {est truth : Fin L → ℝ} (hest : ∀ i, est i = 0) (htruth : ∀ i, truth i ≠ 0) :
    symmetricMeanAbsolutePercentageError est truth = 100 := by
  unfold symmetricMeanAbsolutePercentageError
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  have hterm : ∀ i : Fin L,
      |est i - truth i| / (|est i| + |truth i|) = 1 := by
    intro i
    rw [hest i, zero_sub, abs_neg, abs_zero, zero_add]
    exact div_self (abs_ne_zero.mpr (htruth i))
  simp [hterm, div_mul_cancel₀ 100 hL_ne]

end ErrorMetrics

end Papers.arxiv_2303_08323
