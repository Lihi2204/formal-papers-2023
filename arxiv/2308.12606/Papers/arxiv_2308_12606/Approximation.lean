module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Kanti Bhunre, Tanmay Sen, Arijit
   Sarkar, "A Greedy Approach for Offering to Telecom Subscribers", arXiv:2308.12606 (v1),
   https://arxiv.org/abs/2308.12606. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_12606.Algorithm

/-!
# Marginal-Gain Greedy Approximation Guarantee (`arXiv:2308.12606v1`, Section 3.3)

While `GreedyOffer` (which ranks pairs by total revenue $f_i(\delta_j)$) is not globally optimal
for arbitrary heterogeneous instances, ranking available pairs $(i, j)$ by positive marginal
revenue gain $\Delta_i(\delta_j) = (1 - e^{-\gamma_i \delta_j})(\alpha_i p_i - \delta_j) > 0$
yields a $\frac{1}{2}$-approximation to the maximum net revenue gain on every heterogeneous
instance of the Offer Optimization Problem (Eq. (2)).

## Main declarations

- `posMarginalPairs`: available pairs $(i, j)$ with $\Delta_i(\delta_j) > 0$.
- `marginalGreedyChoice`: greedy selection of $(i, j) \in$
  $\mathrm{posMarginalPairs}(S, \mathrm{rem})$ maximizing $\Delta_i(\delta_j)$.
- `marginalGreedyTraceAux` and `marginalGreedyTrace`: execution trace of the marginal-gain greedy
  algorithm.
- `marginalGreedyAssignment`: binary assignment matrix produced by the marginal-gain greedy
  algorithm.
- `marginalGreedyAssignment_isFeasible`: constraint feasibility of `marginalGreedyAssignment`.
- `marginalGreedy_half_approx`: proof that `marginalGreedyAssignment` achieves at least
  $\frac{1}{2}$ of the optimal marginal revenue gain on arbitrary heterogeneous instances.

## Source correspondence

- `main.tex` lines 206–214 (Eq. (2)) and lines 408–454 (Section 3.4).
-/

public section

namespace Papers.arxiv_2308_12606

open scoped BigOperators

section MarginalGreedyApproximation

variable {ι κ : Type*}

/-- Available `(subscriber, offerType)` pairs with strictly positive marginal revenue gain
$\Delta_i(\delta_j) > 0$. -/
noncomputable def posMarginalPairs [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ) : Finset (ι × κ) :=
  @Finset.filter _ (fun q => 0 < marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2))
    (Classical.decPred _) (availPairs S rem)

lemma mem_posMarginalPairs [Fintype κ]
    {α γ p : ι → ℝ} {δ : κ → ℝ} {S : Finset ι} {rem : κ → ℕ} {q : ι × κ} :
    q ∈ posMarginalPairs α γ p δ S rem ↔
      q.1 ∈ S ∧ 0 < rem q.2 ∧ 0 < marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) := by
  classical
  unfold posMarginalPairs
  simp [mem_availPairs, and_assoc]

/-- Marginal-gain greedy selection step: selects an available pair $(i, j)$ with
$\Delta_i(\delta_j) > 0$ maximizing $\Delta_i(\delta_j)$. -/
noncomputable def marginalGreedyChoice [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ)
    (h : (posMarginalPairs α γ p δ S rem).Nonempty) : ι × κ :=
  Classical.choose
    (Finset.exists_max_image (posMarginalPairs α γ p δ S rem)
      (fun q => marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) h)

lemma marginalGreedyChoice_mem [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ)
    (h : (posMarginalPairs α γ p δ S rem).Nonempty) :
    marginalGreedyChoice α γ p δ S rem h ∈ posMarginalPairs α γ p δ S rem :=
  (Classical.choose_spec
    (Finset.exists_max_image (posMarginalPairs α γ p δ S rem)
      (fun q => marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) h)).1

lemma marginalGreedyChoice_max [Fintype κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ)
    (h : (posMarginalPairs α γ p δ S rem).Nonempty)
    {q : ι × κ} (hq : q ∈ posMarginalPairs α γ p δ S rem) :
    marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) ≤
      marginalRevenue (α (marginalGreedyChoice α γ p δ S rem h).1)
        (γ (marginalGreedyChoice α γ p δ S rem h).1)
        (p (marginalGreedyChoice α γ p δ S rem h).1)
        (δ (marginalGreedyChoice α γ p δ S rem h).2) :=
  (Classical.choose_spec
    (Finset.exists_max_image (posMarginalPairs α γ p δ S rem)
      (fun r => marginalRevenue (α r.1) (γ r.1) (p r.1) (δ r.2)) h)).2 q hq

/-- Recursive trace of the marginal-gain greedy algorithm. -/
noncomputable def marginalGreedyTraceAux [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) : ℕ → Finset ι → (κ → ℕ) → List (ι × κ)
  | 0, _, _ => []
  | fuel + 1, S, rem =>
    if h : (posMarginalPairs α γ p δ S rem).Nonempty then
      let c := marginalGreedyChoice α γ p δ S rem h
      c :: marginalGreedyTraceAux α γ p δ fuel
        (S.erase c.1) (Function.update rem c.2 (rem c.2 - 1))
    else
      []

@[simp]
lemma marginalGreedyTraceAux_zero [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (S : Finset ι) (rem : κ → ℕ) :
    marginalGreedyTraceAux α γ p δ 0 S rem = [] := by
  unfold marginalGreedyTraceAux; rfl

lemma marginalGreedyTraceAux_succ [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ) :
    marginalGreedyTraceAux α γ p δ (fuel + 1) S rem =
      if h : (posMarginalPairs α γ p δ S rem).Nonempty then
        let c := marginalGreedyChoice α γ p δ S rem h
        c :: marginalGreedyTraceAux α γ p δ fuel
          (S.erase c.1) (Function.update rem c.2 (rem c.2 - 1))
      else
        [] := by
  conv_lhs => unfold marginalGreedyTraceAux

/-- Full trace of the marginal-gain greedy algorithm. -/
noncomputable def marginalGreedyTrace [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) : List (ι × κ) :=
  marginalGreedyTraceAux α γ p δ (Fintype.card ι) Finset.univ cap

lemma marginalGreedyTrace_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    marginalGreedyTrace α γ p δ cap =
      marginalGreedyTraceAux α γ p δ (Fintype.card ι) Finset.univ cap := by
  unfold marginalGreedyTrace; rfl

/-- Binary assignment matrix produced by the marginal-gain greedy algorithm. -/
noncomputable def marginalGreedyAssignment [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) : Matrix ι κ ℕ :=
  traceToMatrix (marginalGreedyTrace α γ p δ cap)

lemma marginalGreedyAssignment_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    marginalGreedyAssignment α γ p δ cap = traceToMatrix (marginalGreedyTrace α γ p δ cap) := by
  unfold marginalGreedyAssignment; rfl

lemma marginalGreedyTraceAux_nodup_and_cap [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) :
    ∀ (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ),
      (∀ q ∈ marginalGreedyTraceAux α γ p δ fuel S rem, q.1 ∈ S) ∧
      ((marginalGreedyTraceAux α γ p δ fuel S rem).map Prod.fst).Nodup ∧
      (∀ j, ((marginalGreedyTraceAux α γ p δ fuel S rem).filter
        (fun q => decide (q.2 = j))).length ≤ rem j)
  | 0, _, _ => by simp [marginalGreedyTraceAux]
  | fuel + 1, S, rem => by
    unfold marginalGreedyTraceAux
    split_ifs with h
    · set c := marginalGreedyChoice α γ p δ S rem h
      obtain ⟨hc1, hc2, _⟩ := mem_posMarginalPairs.mp (marginalGreedyChoice_mem α γ p δ S rem h)
      obtain ⟨hsub, hnodup, hcap⟩ :=
        marginalGreedyTraceAux_nodup_and_cap α γ p δ fuel (S.erase c.1)
          (Function.update rem c.2 (rem c.2 - 1))
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hc1
        · exact Finset.mem_of_mem_erase (hsub q hq)
      · simp only [List.map_cons, List.nodup_cons, List.mem_map]
        refine ⟨?_, hnodup⟩
        rintro ⟨q, hq, hqc⟩
        have hmem := hsub q hq
        rw [hqc] at hmem
        exact Finset.notMem_erase c.1 S hmem
      · intro j
        have ihj := hcap j
        simp only [List.filter_cons]
        by_cases hcj : c.2 = j
        · simp only [hcj, decide_true, ↓reduceIte, List.length_cons]
          rw [hcj, Function.update_self] at ihj
          have hpos : 0 < rem j := hcj ▸ hc2
          omega
        · simp only [hcj, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [Function.update_of_ne (Ne.symm hcj)] at ihj
          exact ihj
    · simp

/-- Constraint feasibility of the marginal-gain greedy assignment. -/
theorem marginalGreedyAssignment_isFeasible [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ) :
    IsFeasibleAssignment cap (marginalGreedyAssignment α γ p δ cap) := by
  obtain ⟨_, hnodup, hcap⟩ :=
    marginalGreedyTraceAux_nodup_and_cap α γ p δ (Fintype.card ι) Finset.univ cap
  exact traceToMatrix_isFeasible cap (marginalGreedyTrace α γ p δ cap) hnodup hcap

private lemma marginalGreedy_two_charging [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) :
    ∀ (fuel : ℕ) (S : Finset ι) (rem : κ → ℕ) (E : Finset (ι × κ)),
      S.card ≤ fuel →
      (∀ i, (E.filter (fun q => q.1 = i)).card ≤ 1) →
      (∀ j, (E.filter (fun q => q.2 = j)).card ≤ rem j) →
      (∀ q ∈ E, q ∈ posMarginalPairs α γ p δ S rem) →
      ∑ q ∈ E, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) ≤
        2 * ((marginalGreedyTraceAux α γ p δ fuel S rem).map
          (fun q => marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2))).sum
  | 0, S, _, E, hcard, _, _, hE => by
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hE0 : E = ∅ := by
      ext q
      simp only [Finset.notMem_empty, iff_false]
      intro hq
      have := (mem_posMarginalPairs.mp (hE q hq)).1
      rw [hS] at this
      exact Finset.notMem_empty q.1 this
    simp [marginalGreedyTraceAux, hE0]
  | fuel + 1, S, rem, E, hcard, hrowE, hcolE, hE => by
    unfold marginalGreedyTraceAux
    split_ifs with h
    · set c := marginalGreedyChoice α γ p δ S rem h
      obtain ⟨hc1, hc2, _⟩ := mem_posMarginalPairs.mp (marginalGreedyChoice_mem α γ p δ S rem h)
      let E1 : Finset (ι × κ) := E.filter (fun q => q.1 = c.1)
      let E' : Finset (ι × κ) := E \ E1
      let colSet := E'.filter (fun q => q.2 = c.2)
      let E2 : Finset (ι × κ) :=
        if hne : colSet.Nonempty then {Classical.choose hne} else ∅
      let Erem : Finset (ι × κ) := E' \ E2
      have hE1_sub : E1 ⊆ E := Finset.filter_subset _ _
      have hE'_sub : E' ⊆ E := Finset.sdiff_subset
      have hE2_sub : E2 ⊆ E' := by
        dsimp only [E2]
        split_ifs with hne
        · exact Finset.singleton_subset_iff.mpr
            (Finset.mem_filter.mp (Classical.choose_spec hne)).1
        · exact Finset.empty_subset _
      have hE1_card : E1.card ≤ 1 := hrowE c.1
      have hE2_card : E2.card ≤ 1 := by
        dsimp only [E2]
        split_ifs <;> simp
      have hc_pos : 0 ≤ marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) :=
        le_of_lt (mem_posMarginalPairs.mp (marginalGreedyChoice_mem α γ p δ S rem h)).2.2
      have hE1_sum :
          ∑ q ∈ E1, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) ≤
            marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) := by
        calc
          ∑ q ∈ E1, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)
              ≤ ∑ _q ∈ E1, marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) :=
            Finset.sum_le_sum fun q hq =>
              marginalGreedyChoice_max α γ p δ S rem h (hE q (hE1_sub hq))
          _ = (E1.card : ℝ) * marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) := by simp
          _ ≤ ((1 : ℕ) : ℝ) * marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hE1_card) hc_pos
          _ = marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) := by norm_num
      have hE2_sum :
          ∑ q ∈ E2, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) ≤
            marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) := by
        calc
          ∑ q ∈ E2, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)
              ≤ ∑ _q ∈ E2, marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) :=
            Finset.sum_le_sum fun q hq =>
              marginalGreedyChoice_max α γ p δ S rem h (hE q (hE'_sub (hE2_sub hq)))
          _ = (E2.card : ℝ) * marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) := by simp
          _ ≤ ((1 : ℕ) : ℝ) * marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hE2_card) hc_pos
          _ = marginalRevenue (α c.1) (γ c.1) (p c.1) (δ c.2) := by norm_num
      have hE_split :
          ∑ q ∈ E, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) =
            (∑ q ∈ E1, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) +
            (∑ q ∈ E2, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) +
            (∑ q ∈ Erem, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) := by
        have h1 :
            ∑ q ∈ E, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) =
              (∑ q ∈ E', marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) +
              (∑ q ∈ E1, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) :=
          (Finset.sum_sdiff hE1_sub).symm
        have h2 :
            ∑ q ∈ E', marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) =
              (∑ q ∈ Erem, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) +
              (∑ q ∈ E2, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)) :=
          (Finset.sum_sdiff hE2_sub).symm
        linarith
      have hcard' : (S.erase c.1).card ≤ fuel := by
        rw [Finset.card_erase_of_mem hc1]
        omega
      have hErem_E : Erem ⊆ E := Finset.Subset.trans Finset.sdiff_subset hE'_sub
      have hrowErem : ∀ i, (Erem.filter (fun q => q.1 = i)).card ≤ 1 := by
        intro i
        exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hErem_E)) (hrowE i)
      have hcolErem :
          ∀ j, (Erem.filter (fun q => q.2 = j)).card ≤
            Function.update rem c.2 (rem c.2 - 1) j := by
        intro j
        by_cases hjc : j = c.2
        · subst hjc
          rw [Function.update_self]
          have hsub_col : Erem.filter (fun q => q.2 = c.2) ⊆ colSet :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          by_cases hne : colSet.Nonempty
          · have hch_mem : Classical.choose hne ∈ colSet := Classical.choose_spec hne
            have hch_not : Classical.choose hne ∉ Erem.filter (fun q => q.2 = c.2) := by
              intro hm
              have hm' := (Finset.mem_filter.mp hm).1
              have hch_E2 : Classical.choose hne ∈ E2 := by
                dsimp only [E2]
                rw [dite_eq_left hne]
                exact Finset.mem_singleton_self _
              exact (Finset.mem_sdiff.mp hm').2 hch_E2
            have hlt : (Erem.filter (fun q => q.2 = c.2)).card < colSet.card :=
              Finset.card_lt_card ⟨hsub_col, fun hsub2 => hch_not (hsub2 hch_mem)⟩
            have hcol_le : colSet.card ≤ rem c.2 :=
              le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hE'_sub)) (hcolE c.2)
            omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            have hempty : Erem.filter (fun q => q.2 = c.2) = ∅ :=
              Finset.subset_empty.mp (hne ▸ hsub_col)
            simp [hempty]
        · rw [Function.update_of_ne hjc]
          exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hErem_E)) (hcolE j)
      have hErem_pos :
          ∀ q ∈ Erem, q ∈ posMarginalPairs α γ p δ (S.erase c.1)
            (Function.update rem c.2 (rem c.2 - 1)) := by
        intro q hq
        have hqE' : q ∈ E' := (Finset.mem_sdiff.mp hq).1
        have hqE : q ∈ E := hE'_sub hqE'
        have hq_not_E1 : q ∉ E1 := (Finset.mem_sdiff.mp hqE').2
        have hq1_ne : q.1 ≠ c.1 := by
          intro heq
          apply hq_not_E1
          exact Finset.mem_filter.mpr ⟨hqE, heq⟩
        obtain ⟨hqS, hqrem, hqmarg⟩ := mem_posMarginalPairs.mp (hE q hqE)
        refine mem_posMarginalPairs.mpr ⟨Finset.mem_erase.mpr ⟨hq1_ne, hqS⟩, ?_, hqmarg⟩
        by_cases hqc2 : q.2 = c.2
        · have hcol_ne : colSet.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hqE', hqc2⟩⟩
          have hcol_le : colSet.card ≤ rem c.2 :=
            le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hE'_sub)) (hcolE c.2)
          have hch_mem : Classical.choose hcol_ne ∈ colSet := Classical.choose_spec hcol_ne
          have hq_col : q ∈ colSet := Finset.mem_filter.mpr ⟨hqE', hqc2⟩
          have hne_ch : q ≠ Classical.choose hcol_ne := by
            intro heq
            have hqE2 : q ∈ E2 := by
              dsimp only [E2]
              rw [dite_eq_left hcol_ne, heq]
              exact Finset.mem_singleton_self _
            exact (Finset.mem_sdiff.mp hq).2 hqE2
          have htwo : 1 < colSet.card :=
            Finset.one_lt_card.mpr ⟨q, hq_col, Classical.choose hcol_ne, hch_mem, hne_ch⟩
          rw [hqc2] at hqrem ⊢
          rw [Function.update_self]
          exact Nat.sub_pos_of_lt (lt_of_lt_of_le htwo hcol_le)
        · rw [Function.update_of_ne hqc2]
          exact hqrem
      have ih :=
        marginalGreedy_two_charging α γ p δ fuel (S.erase c.1)
          (Function.update rem c.2 (rem c.2 - 1)) Erem hcard' hrowErem hcolErem hErem_pos
      simp only [List.map_cons, List.sum_cons]
      linarith
    · have hE0 : E = ∅ := by
        ext q
        simp only [Finset.notMem_empty, iff_false]
        intro hq
        exact h ⟨q, hE q hq⟩
      simp [hE0]

/-- $\frac{1}{2}$-approximation guarantee for the marginal-gain greedy algorithm on arbitrary
heterogeneous instances: for every feasible binary assignment $Y$,
$F(Y) - F(0) \le 2 (F(X^{\mathrm{marg\_greedy}}) - F(0))$. -/
theorem marginalGreedy_half_approx [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α γ p : ι → ℝ) (δ : κ → ℝ) (cap : κ → ℕ)
    {Y : Matrix ι κ ℕ} (hY : IsFeasibleAssignment cap Y) :
    totalExpectedRevenue α γ p δ Y - totalExpectedRevenue α γ p δ 0 ≤
      2 * (totalExpectedRevenue α γ p δ (marginalGreedyAssignment α γ p δ cap) -
        totalExpectedRevenue α γ p δ 0) := by
  classical
  obtain ⟨hY_row, hY_col, hY_bin⟩ := (isFeasibleAssignment_iff cap Y).mp hY
  have hY_lin := totalExpectedRevenue_eq_linear α γ p δ hY
  have hG_lin :=
    totalExpectedRevenue_eq_linear α γ p δ (marginalGreedyAssignment_isFeasible α γ p δ cap)
  have hzero := totalExpectedRevenue_zero α γ p δ
  rw [hzero]
  set EY : Finset (ι × κ) :=
    Finset.univ.filter fun q =>
      Y q.1 q.2 = 1 ∧ 0 < marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)
  have hY_ub :
      totalExpectedRevenue α γ p δ Y - ∑ i, (1 - α i) * p i ≤
        ∑ q ∈ EY, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) := by
    rw [hY_lin, add_sub_cancel_left, ← Finset.sum_product', Finset.univ_product_univ,
      Finset.sum_filter]
    refine Finset.sum_le_sum fun q _ => ?_
    rcases hY_bin q.1 q.2 with h0 | h1
    · simp [h0]
    · rw [h1, Nat.cast_one, mul_one]
      by_cases hpos : 0 < marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2)
      · simp [hpos]
      · simp only [hpos, and_false, ↓reduceIte]
        linarith
  have hG_eq :
      totalExpectedRevenue α γ p δ (marginalGreedyAssignment α γ p δ cap) -
        ∑ i, (1 - α i) * p i =
      ((marginalGreedyTrace α γ p δ cap).map
        (fun q => marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2))).sum := by
    rw [hG_lin, add_sub_cancel_left]
    set tr := marginalGreedyTrace α γ p δ cap
    have hnodup_tr : tr.Nodup := by
      have h1 :=
        (marginalGreedyTraceAux_nodup_and_cap α γ p δ (Fintype.card ι) Finset.univ cap).2.1
      exact List.Nodup.of_map Prod.fst h1
    have hsum_mat :
        ∑ i, ∑ j, marginalRevenue (α i) (γ i) (p i) (δ j) *
          (marginalGreedyAssignment α γ p δ cap i j : ℝ) =
        ∑ q ∈ tr.toFinset, marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) := by
      rw [← Finset.sum_product', Finset.univ_product_univ]
      have hterm : ∀ q : ι × κ,
          marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) *
            (marginalGreedyAssignment α γ p δ cap q.1 q.2 : ℝ) =
          if q ∈ tr.toFinset then marginalRevenue (α q.1) (γ q.1) (p q.1) (δ q.2) else 0 := by
        intro q
        unfold marginalGreedyAssignment
        rw [traceToMatrix_apply]
        simp only [List.mem_toFinset]
        split_ifs <;> simp
      simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hsum_mat, List.sum_toFinset _ hnodup_tr]
  have hrowEY : ∀ i, (EY.filter (fun q => q.1 = i)).card ≤ 1 := by
    intro i
    have hcard_eq : (EY.filter (fun q => q.1 = i)).card ≤ ∑ j, Y i j := by
      have hinj :
          (EY.filter (fun q => q.1 = i)).card ≤
            (Finset.univ.filter fun j => Y i j = 1).card := by
        refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
        · intro q hq
          obtain ⟨hqEY, hqi⟩ := Finset.mem_filter.mp hq
          have hY1 := (Finset.mem_filter.mp hqEY).2.1
          rw [hqi] at hY1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY1⟩
        · intro q1 hq1 q2 hq2 heq
          have hq1i := (Finset.mem_filter.mp hq1).2
          have hq2i := (Finset.mem_filter.mp hq2).2
          exact Prod.ext (hq1i.trans hq2i.symm) heq
      have hsum_ge : (Finset.univ.filter fun j => Y i j = 1).card ≤ ∑ j, Y i j := by
        have h1 :
            (Finset.univ.filter fun j => Y i j = 1).card =
              ∑ j ∈ Finset.univ.filter (fun j => Y i j = 1), Y i j := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_congr rfl fun j hj => ?_
          exact (Finset.mem_filter.mp hj).2.symm
        rw [h1]
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      exact le_trans hinj hsum_ge
    exact le_trans hcard_eq (hY_row i)
  have hcolEY : ∀ j, (EY.filter (fun q => q.2 = j)).card ≤ cap j := by
    intro j
    have hinj :
        (EY.filter (fun q => q.2 = j)).card ≤
          (Finset.univ.filter fun i => Y i j = 1).card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro q hq
        obtain ⟨hqEY, hqj⟩ := Finset.mem_filter.mp hq
        have hY1 := (Finset.mem_filter.mp hqEY).2.1
        rw [hqj] at hY1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY1⟩
      · intro q1 hq1 q2 hq2 heq
        have hq1j := (Finset.mem_filter.mp hq1).2
        have hq2j := (Finset.mem_filter.mp hq2).2
        exact Prod.ext heq (hq1j.trans hq2j.symm)
    have hsum_ge : (Finset.univ.filter fun i => Y i j = 1).card ≤ ∑ i, Y i j := by
      have h1 :
          (Finset.univ.filter fun i => Y i j = 1).card =
            ∑ i ∈ Finset.univ.filter (fun i => Y i j = 1), Y i j := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun i hi => ?_
        exact (Finset.mem_filter.mp hi).2.symm
      rw [h1]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact le_trans (le_trans hinj hsum_ge) (hY_col j)
  have hEY_pos : ∀ q ∈ EY, q ∈ posMarginalPairs α γ p δ Finset.univ cap := by
    intro q hq
    obtain ⟨_, hY1, hmarg⟩ := Finset.mem_filter.mp hq
    refine mem_posMarginalPairs.mpr ⟨Finset.mem_univ _, ?_, hmarg⟩
    have h1 : 1 ≤ ∑ i, Y i q.2 :=
      le_trans (by simp [hY1])
        (Finset.single_le_sum (fun i _ => Nat.zero_le (Y i q.2)) (Finset.mem_univ q.1))
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 (hY_col q.2))
  unfold marginalGreedyTrace at hG_eq
  have hcharge :=
    marginalGreedy_two_charging α γ p δ (Fintype.card ι) Finset.univ cap EY (by simp)
      hrowEY hcolEY hEY_pos
  linarith

end MarginalGreedyApproximation

end Papers.arxiv_2308_12606
