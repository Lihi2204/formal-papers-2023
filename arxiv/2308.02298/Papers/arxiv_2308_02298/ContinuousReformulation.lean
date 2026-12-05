module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhu, Yifeng Xiong, Junsheng Mu, Ronghui
   Zhang, Xiaojun Jing, "Efficient Spectrum Sharing Between Coexisting OFDM Radar and Downlink
   Multiuser Communication Systems", arXiv:2308.02298 (v1), https://arxiv.org/abs/2308.02298.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02298.TwoUserConcentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiuser Inductive Concentration and Equivalence of Continuous Reformulation

This module formalizes the three-user and general $K$-user inductive single-user concentration
inequalities (Equations (15)–(17)) and Proposition 1 (`\label{Proposition:equicvalence}`) from
Section III-A of the paper, establishing the equivalence between the original mixed-integer
optimization problem and its continuous penalty reformulation when $\eta \ge 1/2$.

## Main declarations

- `Papers.arxiv_2308_02298.threeUser_twoUserShareFn_le`: three-user rational concentration
  inequality.
- `Papers.arxiv_2308_02298.threeUser_logb_rate_le`: three-user logarithmic rate concentration
  inequality.
- `Papers.arxiv_2308_02298.threeUser_eta_bound_le_half`: three-user penalty threshold bound.
- `Papers.arxiv_2308_02298.finset_sum_logb_rate_le_single_user` and
  `Papers.arxiv_2308_02298.finset_sum_logb_rate_lt_single_user`: weak and strict inductive
  multiuser concentration inequalities over arbitrary finite user subsets.
- `Papers.arxiv_2308_02298.multiUser_logb_rate_le_single_user` and
  `Papers.arxiv_2308_02298.multiUser_logb_rate_lt_single_user`: weak and strict general $K$-user
  single-subcarrier concentration inequalities.
- `Papers.arxiv_2308_02298.optimalUser` and `Papers.arxiv_2308_02298.concentratedSharing`:
  single-user binary subcarrier assignment selecting a user with minimum $\zeta_{n,k}$ on each
  subcarrier.
- `Papers.arxiv_2308_02298.optimal_relaxed_at_most_one_pos` and
  `Papers.arxiv_2308_02298.optimal_relaxed_penalty_eq_zero`: exclusive single-user support and
  zero multiplexing penalty for every optimal solution of the repaired continuous relaxation.
- `Papers.arxiv_2308_02298.proposition_equivalence`,
  `Papers.arxiv_2308_02298.proposition_equivalence_of_pcMax_le_pc`, and
  `Papers.arxiv_2308_02298.sSup_relaxedSumRate_eq_sSup_origSumRate`: equivalence and optimal
  value (`sSup`) equality between the original mixed-integer optimization problem and the
  continuous penalty reformulation for $\eta \ge 1/2$.
- `Papers.arxiv_2308_02298.exists_relaxedFeasible_gt_origFeasible`: counterexample with strictly
  positive physical parameters demonstrating that without the per-subcarrier sum bound
  $\sum_{k=1}^K w_{n,k} \le P_c$, componentwise $0 \le w_{n,k} \le P_c$ can strictly exceed the
  mixed-integer optimum when $P_c < P_c^{\max}$.

## Source correspondence

- `threeUser_logb_rate_le`: `\label{20}` (Equation (15)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `threeUser_twoUserShareFn_le`: `\label{21}` (Equation (16)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `threeUser_eta_bound_le_half`: `\label{eta2}` (Equation (17)) in `Main-Sharing_V1.2.tex`
  (`arXiv:2308.02298v1`).
- `proposition_equivalence`, `proposition_equivalence_of_pcMax_le_pc`, and
  `sSup_relaxedSumRate_eq_sSup_origSumRate`: `\label{Proposition:equicvalence}` (Proposition 1) in
  `Main-Sharing_V1.2.tex` (`arXiv:2308.02298v1`).
-/

@[expose] public section

namespace Papers.arxiv_2308_02298

open Finset

section MultiUserConcentration

/-- Three-user rational concentration inequality (Equation (16), `\label{21}`): with effective
remaining power $\widetilde{W}_n = W_n - \delta_{n,1} \ge 0$ and effective noise-plus-interference
terms $0 < \widetilde{\zeta}_{n,1} \le \widetilde{\zeta}_{n,2}$, any split
$0 \le \delta_{n,2} \le \widetilde{W}_n$ with $\eta \ge 1/2$ satisfies
$f(\delta_{n,2}) \le \widetilde{W}_n / \widetilde{\zeta}_{n,1}$. -/
theorem threeUser_twoUserShareFn_le {W δ₁ ζ₁ ζ₂ c η δ₂ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hc : 0 ≤ c) (hδ₁ : 0 ≤ δ₁)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂W : δ₂ ≤ W - δ₁) (hη : 1 / 2 ≤ η) :
    twoUserShareFn (W - δ₁) (ζ₁ + c * δ₁) (ζ₂ + c * δ₁) η δ₂ ≤
      (W - δ₁) / (ζ₁ + c * δ₁) := by
  have hζtilde1 : 0 < ζ₁ + c * δ₁ := by positivity
  have hζtilde : ζ₁ + c * δ₁ ≤ ζ₂ + c * δ₁ := by linarith
  exact twoUserShareFn_le hζtilde1 hζtilde hδ₂0 hδ₂W hη

/-- Three-user logarithmic concentration inequality (Equation (15), `\label{20}`). -/
theorem threeUser_logb_rate_le {W δ₁ ζ₁ ζ₂ c η δ₂ : ℝ}
    (hζ₁ : 0 < ζ₁) (hζ : ζ₁ ≤ ζ₂) (hc : 0 ≤ c) (hδ₁ : 0 ≤ δ₁)
    (hδ₂0 : 0 ≤ δ₂) (hδ₂W : δ₂ ≤ W - δ₁) (hη : 1 / 2 ≤ η) :
    Real.logb 2 (1 + (W - δ₁ - δ₂) / ((ζ₁ + c * δ₁) + η * δ₂)) +
        Real.logb 2 (1 + δ₂ / ((ζ₂ + c * δ₁) + η * (W - δ₁ - δ₂))) ≤
      Real.logb 2 (1 + (W - δ₁) / (ζ₁ + c * δ₁)) := by
  have hζtilde1 : 0 < ζ₁ + c * δ₁ := by positivity
  have hζtilde : ζ₁ + c * δ₁ ≤ ζ₂ + c * δ₁ := by linarith
  exact twoUser_logb_rate_le hζtilde1 hζtilde hδ₂0 hδ₂W hη

/-- Three-user threshold inequality (Equation (17), `\label{eta2}`): when $\zeta_1 \le \zeta_2$
and $2\delta_2 < \widetilde{W}_n$, the threshold
$\frac{1}{2} +
  \frac{\widetilde{\zeta}_{n,1} - \widetilde{\zeta}_{n,2}}{\widetilde{W}_n - 2\delta_{n,2}}$
never exceeds $1/2$. -/
theorem threeUser_eta_bound_le_half {Wtilde ζtilde₁ ζtilde₂ δ₂ : ℝ}
    (hζ : ζtilde₁ ≤ ζtilde₂) (hδ₂ : 2 * δ₂ < Wtilde) :
    1 / 2 + (ζtilde₁ - ζtilde₂) / (Wtilde - 2 * δ₂) ≤ 1 / 2 := by
  have hdiv : (ζtilde₁ - ζtilde₂) / (Wtilde - 2 * δ₂) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Inductive multi-user concentration lemma over an arbitrary finite subset $S$ of users with
background interference power $I_0 \ge 0$: if $k^*$ satisfies $\zeta_{k^*} \le \zeta_k$ for all
$k \in S$, then concentrating the subset total power $W_S = \sum_{k \in S} w_k$ onto user $k^*$
achieves at least the sum of the shared rates over $k \in S$ whenever $\eta \ge 1/2$. -/
theorem finset_sum_logb_rate_le_single_user {α : Type*}
    (S : Finset α) (w ζ : α → ℝ) (kStar : α) (η I₀ : ℝ)
    (hη : 1 / 2 ≤ η) (hI₀ : 0 ≤ I₀) (hζStar : 0 < ζ kStar)
    (hmin : ∀ k ∈ S, ζ kStar ≤ ζ k) (hw : ∀ k ∈ S, 0 ≤ w k) :
    ∑ k ∈ S, Real.logb 2 (1 + w k / (ζ k + η * (I₀ + (∑ i ∈ S, w i) - w k))) ≤
      Real.logb 2 (1 + (∑ i ∈ S, w i) / (ζ kStar + η * I₀)) := by
  classical
  induction S using Finset.induction_on generalizing I₀ with
  | empty =>
    simp
  | @insert a S' ha ih =>
    have hη0 : 0 ≤ η := by linarith
    have hwa : 0 ≤ w a := hw a (mem_insert_self a S')
    have hwS' : ∀ k ∈ S', 0 ≤ w k := fun k hk ↦ hw k (mem_insert_of_mem hk)
    have hminS' : ∀ k ∈ S', ζ kStar ≤ ζ k := fun k hk ↦ hmin k (mem_insert_of_mem hk)
    have hζa : ζ kStar ≤ ζ a := hmin a (mem_insert_self a S')
    have hWS' : 0 ≤ ∑ i ∈ S', w i := sum_nonneg hwS'
    rw [sum_insert ha, sum_insert ha]
    have hrew_a :
        I₀ + (w a + ∑ i ∈ S', w i) - w a = I₀ + ∑ i ∈ S', w i := by
      ring
    have hrew_S' :
        ∑ k ∈ S', Real.logb 2 (1 + w k / (ζ k + η * (I₀ + (w a + ∑ i ∈ S', w i) - w k))) =
        ∑ k ∈ S', Real.logb 2 (1 + w k / (ζ k + η * ((I₀ + w a) + (∑ i ∈ S', w i) - w k))) := by
      refine sum_congr rfl fun k _ ↦ ?_
      congr 3
      ring
    rw [hrew_a, hrew_S']
    have hih := ih (I₀ + w a) (by linarith) hminS' hwS'
    have h2user := twoUser_logb_rate_le
      (W := (∑ i ∈ S', w i) + w a)
      (ζ₁ := ζ kStar + η * I₀)
      (ζ₂ := ζ a + η * I₀)
      (η := η)
      (δ := w a)
      (by positivity)
      (by linarith)
      hwa
      (by linarith)
      hη
    have h2user_rew :
        Real.logb 2 (1 + (∑ i ∈ S', w i) / (ζ kStar + η * (I₀ + w a))) +
          Real.logb 2 (1 + w a / (ζ a + η * (I₀ + ∑ i ∈ S', w i))) ≤
        Real.logb 2 (1 + (w a + ∑ i ∈ S', w i) / (ζ kStar + η * I₀)) := by
      have harg1 :
          ((∑ i ∈ S', w i) + w a - w a) / (ζ kStar + η * I₀ + η * w a) =
          (∑ i ∈ S', w i) / (ζ kStar + η * (I₀ + w a)) := by
        congr 1 <;> ring
      have harg2 :
          w a / (ζ a + η * I₀ + η * ((∑ i ∈ S', w i) + w a - w a)) =
          w a / (ζ a + η * (I₀ + ∑ i ∈ S', w i)) := by
        congr 1
        ring
      have harg3 :
          ((∑ i ∈ S', w i) + w a) / (ζ kStar + η * I₀) =
          (w a + ∑ i ∈ S', w i) / (ζ kStar + η * I₀) := by
        congr 1
        ring
      simpa only [harg1, harg2, harg3] using h2user
    linarith

/-- General $K$-user single-subcarrier concentration theorem: on any subcarrier $n$, if user
$k^*$ minimizes $\zeta_{n,k}$ among all $K$ users, then allocating the entire subcarrier power
$W_n = \sum_{k=1}^K w_{n,k}$ exclusively to user $k^*$ achieves at least the multiuser relaxed
sum rate on subcarrier $n$ whenever $\eta \ge 1/2$. -/
theorem multiUser_logb_rate_le_single_user {N K : ℕ}
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (kStar : Fin K)
    (hη : 1 / 2 ≤ η)
    (hh : ∀ k, h n k ≠ 0) (hσ : ∀ k, σc k ≠ 0)
    (hw : ∀ k, 0 ≤ w n k) (hpR : 0 ≤ pR n)
    (hmin : ∀ k, effectiveNoiseRatio h s σc pR n kStar ≤ effectiveNoiseRatio h s σc pR n k) :
    ∑ k : Fin K, relaxedSubcarrierRate h s σc η w pR n k ≤
      Real.logb 2 (1 + subcarrierTotalPower w n / effectiveNoiseRatio h s σc pR n kStar) := by
  have hrew :
      ∑ k : Fin K, relaxedSubcarrierRate h s σc η w pR n k =
      ∑ k ∈ (univ : Finset (Fin K)),
        Real.logb 2 (1 + w n k /
          (effectiveNoiseRatio h s σc pR n k +
            η * (0 + (∑ i ∈ (univ : Finset (Fin K)), w n i) - w n k))) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [relaxedSubcarrierRate_eq_logb_otherUsersPower h s σc η w pR n k (hh k)]
    rw [← alloc_eq_subcarrierTotalPower_sub_otherUsersPower]
    have hother :
        otherUsersPower w n k = 0 + (∑ i ∈ (univ : Finset (Fin K)), w n i) - w n k := by
      have := subcarrierTotalPower_eq_add_otherUsersPower w n k
      rw [subcarrierTotalPower_def] at this
      linarith
    rw [hother]
  rw [hrew]
  have hbound := finset_sum_logb_rate_le_single_user
    (univ : Finset (Fin K)) (fun k ↦ w n k) (fun k ↦ effectiveNoiseRatio h s σc pR n k)
    kStar η 0 hη le_rfl (effectiveNoiseRatio_pos n kStar (hh kStar) (hσ kStar) hpR)
    (fun k _ ↦ hmin k) (fun k _ ↦ hw k)
  simpa [subcarrierTotalPower_def] using hbound

/-- Strict inductive multi-user concentration lemma over an arbitrary finite subset $S$ of users
with background interference power $I_0 \ge 0$: if $k^*$ minimizes $\zeta_k$ on $S$ and two
distinct users $k_1 \ne k_2$ in $S$ both receive strictly positive power $w_{k_1}, w_{k_2} > 0$,
then concentrating the subset total power $W_S = \sum_{k \in S} w_k$ onto user $k^*$ achieves a
strictly higher rate than the sum of the shared rates over $k \in S$ whenever $\eta \ge 1/2$. -/
theorem finset_sum_logb_rate_lt_single_user {α : Type*}
    (S : Finset α) (w ζ : α → ℝ) (kStar k₁ k₂ : α) (η I₀ : ℝ)
    (hη : 1 / 2 ≤ η) (hI₀ : 0 ≤ I₀) (hζStar : 0 < ζ kStar)
    (hmin : ∀ k ∈ S, ζ kStar ≤ ζ k) (hw : ∀ k ∈ S, 0 ≤ w k)
    (hk₁ : k₁ ∈ S) (hk₂ : k₂ ∈ S) (hkne : k₁ ≠ k₂)
    (hw₁ : 0 < w k₁) (hw₂ : 0 < w k₂) :
    ∑ k ∈ S, Real.logb 2 (1 + w k / (ζ k + η * (I₀ + (∑ i ∈ S, w i) - w k))) <
      Real.logb 2 (1 + (∑ i ∈ S, w i) / (ζ kStar + η * I₀)) := by
  classical
  have hη0 : 0 ≤ η := by linarith
  set S₁ := S.erase k₁
  have hk₂_S₁ : k₂ ∈ S₁ := mem_erase.mpr ⟨hkne.symm, hk₂⟩
  set S₂ := S₁.erase k₂
  have hsumS : ∑ i ∈ S, w i = w k₁ + ∑ i ∈ S₁, w i :=
    (add_sum_erase S w hk₁).symm
  have hsumS₁ : ∑ i ∈ S₁, w i = w k₂ + ∑ i ∈ S₂, w i :=
    (add_sum_erase S₁ w hk₂_S₁).symm
  have hwS₁ : ∀ k ∈ S₁, 0 ≤ w k := fun k hk ↦ hw k (mem_of_mem_erase hk)
  have hwS₂ : ∀ k ∈ S₂, 0 ≤ w k := fun k hk ↦ hwS₁ k (mem_of_mem_erase hk)
  have hminS₁ : ∀ k ∈ S₁, ζ kStar ≤ ζ k := fun k hk ↦ hmin k (mem_of_mem_erase hk)
  have hminS₂ : ∀ k ∈ S₂, ζ kStar ≤ ζ k := fun k hk ↦ hminS₁ k (mem_of_mem_erase hk)
  have hWS₂_nonneg : 0 ≤ ∑ i ∈ S₂, w i := sum_nonneg hwS₂
  have hWS₁_pos : 0 < ∑ i ∈ S₁, w i := by
    have hle : w k₂ ≤ ∑ i ∈ S₁, w i := single_le_sum hwS₁ hk₂_S₁
    linarith
  have hS_split :
      ∑ k ∈ S, Real.logb 2 (1 + w k / (ζ k + η * (I₀ + (∑ i ∈ S, w i) - w k))) =
      Real.logb 2 (1 + w k₁ / (ζ k₁ + η * (I₀ + ∑ i ∈ S₁, w i))) +
        ∑ k ∈ S₁, Real.logb 2
          (1 + w k / (ζ k + η * ((I₀ + w k₁) + (∑ i ∈ S₁, w i) - w k))) := by
    rw [← add_sum_erase S _ hk₁]
    congr 1
    · congr 3
      rw [hsumS]
      ring
    · refine sum_congr rfl fun k _ ↦ ?_
      congr 3
      rw [hsumS]
      ring
  have hS₁_split :
      ∑ k ∈ S₁, Real.logb 2
        (1 + w k / (ζ k + η * ((I₀ + w k₁) + (∑ i ∈ S₁, w i) - w k))) =
      Real.logb 2 (1 + w k₂ / (ζ k₂ + η * ((I₀ + w k₁) + ∑ i ∈ S₂, w i))) +
        ∑ k ∈ S₂, Real.logb 2
          (1 + w k / (ζ k + η * ((I₀ + w k₁ + w k₂) + (∑ i ∈ S₂, w i) - w k))) := by
    rw [← add_sum_erase S₁ _ hk₂_S₁]
    congr 1
    · congr 3
      rw [hsumS₁]
      ring
    · refine sum_congr rfl fun k _ ↦ ?_
      congr 3
      rw [hsumS₁]
      ring
  have hihS₂ := finset_sum_logb_rate_le_single_user
    S₂ w ζ kStar η (I₀ + w k₁ + w k₂) hη (by linarith) hζStar hminS₂ hwS₂
  have h2user_le := twoUser_logb_rate_le
    (W := (∑ i ∈ S₂, w i) + w k₂)
    (ζ₁ := ζ kStar + η * (I₀ + w k₁))
    (ζ₂ := ζ k₂ + η * (I₀ + w k₁))
    (η := η)
    (δ := w k₂)
    (by positivity)
    (by linarith [hmin k₂ hk₂])
    hw₂.le
    (by linarith)
    hη
  have h2user_le_rew :
      Real.logb 2 (1 + w k₂ / (ζ k₂ + η * ((I₀ + w k₁) + ∑ i ∈ S₂, w i))) +
        Real.logb 2 (1 + (∑ i ∈ S₂, w i) / (ζ kStar + η * (I₀ + w k₁ + w k₂))) ≤
      Real.logb 2 (1 + (∑ i ∈ S₁, w i) / (ζ kStar + η * (I₀ + w k₁))) := by
    have ha1 :
        ((∑ i ∈ S₂, w i) + w k₂ - w k₂) / (ζ kStar + η * (I₀ + w k₁) + η * w k₂) =
        (∑ i ∈ S₂, w i) / (ζ kStar + η * (I₀ + w k₁ + w k₂)) := by
      congr 1 <;> ring
    have ha2 :
        w k₂ / (ζ k₂ + η * (I₀ + w k₁) + η * ((∑ i ∈ S₂, w i) + w k₂ - w k₂)) =
        w k₂ / (ζ k₂ + η * ((I₀ + w k₁) + ∑ i ∈ S₂, w i)) := by
      congr 1
      ring
    have ha3 :
        ((∑ i ∈ S₂, w i) + w k₂) / (ζ kStar + η * (I₀ + w k₁)) =
        (∑ i ∈ S₁, w i) / (ζ kStar + η * (I₀ + w k₁)) := by
      congr 1
      linarith
    rw [ha1, ha2, ha3] at h2user_le
    linarith
  have h2user_lt := twoUser_logb_rate_lt
    (W := (∑ i ∈ S₁, w i) + w k₁)
    (ζ₁ := ζ kStar + η * I₀)
    (ζ₂ := ζ k₁ + η * I₀)
    (η := η)
    (δ := w k₁)
    (by positivity)
    (by linarith [hmin k₁ hk₁])
    hw₁
    (by linarith)
    hη
  have h2user_lt_rew :
      Real.logb 2 (1 + w k₁ / (ζ k₁ + η * (I₀ + ∑ i ∈ S₁, w i))) +
        Real.logb 2 (1 + (∑ i ∈ S₁, w i) / (ζ kStar + η * (I₀ + w k₁))) <
      Real.logb 2 (1 + (∑ i ∈ S, w i) / (ζ kStar + η * I₀)) := by
    have hb1 :
        ((∑ i ∈ S₁, w i) + w k₁ - w k₁) / (ζ kStar + η * I₀ + η * w k₁) =
        (∑ i ∈ S₁, w i) / (ζ kStar + η * (I₀ + w k₁)) := by
      congr 1 <;> ring
    have hb2 :
        w k₁ / (ζ k₁ + η * I₀ + η * ((∑ i ∈ S₁, w i) + w k₁ - w k₁)) =
        w k₁ / (ζ k₁ + η * (I₀ + ∑ i ∈ S₁, w i)) := by
      congr 1
      ring
    have hb3 :
        ((∑ i ∈ S₁, w i) + w k₁) / (ζ kStar + η * I₀) =
        (∑ i ∈ S, w i) / (ζ kStar + η * I₀) := by
      congr 1
      linarith
    rw [hb1, hb2, hb3] at h2user_lt
    linarith
  linarith

/-- Strict general $K$-user single-subcarrier concentration theorem: on any subcarrier $n$, if user
$k^*$ minimizes $\zeta_{n,k}$ among all $K$ users and two distinct users $k_1 \ne k_2$ both
receive strictly positive power $w_{n,k_1}, w_{n,k_2} > 0$, then allocating the entire subcarrier
power $W_n = \sum_{k=1}^K w_{n,k}$ exclusively to user $k^*$ achieves a strictly higher rate than
the multiuser relaxed sum rate on subcarrier $n$ whenever $\eta \ge 1/2$. -/
theorem multiUser_logb_rate_lt_single_user {N K : ℕ}
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (kStar k₁ k₂ : Fin K)
    (hη : 1 / 2 ≤ η)
    (hh : ∀ k, h n k ≠ 0) (hσ : ∀ k, σc k ≠ 0)
    (hw : ∀ k, 0 ≤ w n k) (hpR : 0 ≤ pR n)
    (hmin : ∀ k, effectiveNoiseRatio h s σc pR n kStar ≤ effectiveNoiseRatio h s σc pR n k)
    (hkne : k₁ ≠ k₂) (hw₁ : 0 < w n k₁) (hw₂ : 0 < w n k₂) :
    ∑ k : Fin K, relaxedSubcarrierRate h s σc η w pR n k <
      Real.logb 2 (1 + subcarrierTotalPower w n / effectiveNoiseRatio h s σc pR n kStar) := by
  have hrew :
      ∑ k : Fin K, relaxedSubcarrierRate h s σc η w pR n k =
      ∑ k ∈ (univ : Finset (Fin K)),
        Real.logb 2 (1 + w n k /
          (effectiveNoiseRatio h s σc pR n k +
            η * (0 + (∑ i ∈ (univ : Finset (Fin K)), w n i) - w n k))) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [relaxedSubcarrierRate_eq_logb_otherUsersPower h s σc η w pR n k (hh k)]
    rw [← alloc_eq_subcarrierTotalPower_sub_otherUsersPower]
    have hother :
        otherUsersPower w n k = 0 + (∑ i ∈ (univ : Finset (Fin K)), w n i) - w n k := by
      have := subcarrierTotalPower_eq_add_otherUsersPower w n k
      rw [subcarrierTotalPower_def] at this
      linarith
    rw [hother]
  rw [hrew]
  have hbound := finset_sum_logb_rate_lt_single_user
    (univ : Finset (Fin K)) (fun k ↦ w n k) (fun k ↦ effectiveNoiseRatio h s σc pR n k)
    kStar k₁ k₂ η 0 hη le_rfl (effectiveNoiseRatio_pos n kStar (hh kStar) (hσ kStar) hpR)
    (fun k _ ↦ hmin k) (fun k _ ↦ hw k) (mem_univ k₁) (mem_univ k₂) hkne hw₁ hw₂
  simpa [subcarrierTotalPower_def] using hbound

end MultiUserConcentration

section EquivalenceProposition

variable {N K : ℕ}

/-- Existence of an optimal user minimizing $\zeta_{n,k}$ on subcarrier $n$ when $K \ge 1$. -/
theorem exists_min_effectiveNoiseRatio [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) :
    ∃ kStar : Fin K, ∀ k : Fin K,
      effectiveNoiseRatio h s σc pR n kStar ≤ effectiveNoiseRatio h s σc pR n k := by
  have hne : (univ : Finset (Fin K)).Nonempty := univ_nonempty
  obtain ⟨kStar, _, hkStar⟩ := exists_min_image univ (effectiveNoiseRatio h s σc pR n) hne
  exact ⟨kStar, fun k ↦ hkStar k (mem_univ k)⟩

/-- Chosen optimal user $k^*(n)$ minimizing $\zeta_{n,k}$ on subcarrier $n$. -/
noncomputable def optimalUser [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) : Fin K :=
  (exists_min_effectiveNoiseRatio h s σc pR n).choose

theorem optimalUser_def [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) :
    optimalUser h s σc pR n = (exists_min_effectiveNoiseRatio h s σc pR n).choose :=
  rfl

theorem effectiveNoiseRatio_optimalUser_le [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) (k : Fin K) :
    effectiveNoiseRatio h s σc pR n (optimalUser h s σc pR n) ≤
      effectiveNoiseRatio h s σc pR n k :=
  (exists_min_effectiveNoiseRatio h s σc pR n).choose_spec k

/-- Single-user binary subcarrier sharing indicator assigning subcarrier $n$ exclusively to
`optimalUser h s σc pR n`. -/
noncomputable def concentratedSharing [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ)
    (n : Fin N) (k : Fin K) : ℝ :=
  if k = optimalUser h s σc pR n then 1 else 0

theorem concentratedSharing_def [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ)
    (n : Fin N) (k : Fin K) :
    concentratedSharing h s σc pR n k = if k = optimalUser h s σc pR n then 1 else 0 :=
  rfl

theorem isBinarySharing_concentratedSharing [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ) :
    IsBinarySharing (concentratedSharing h s σc pR) := by
  intro n k
  rw [concentratedSharing_def]
  by_cases hk : k = optimalUser h s σc pR n <;> simp [hk]

@[simp]
theorem sum_concentratedSharing [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N) :
    ∑ k : Fin K, concentratedSharing h s σc pR n k = 1 := by
  simp [concentratedSharing_def]

theorem isExclusiveSharing_concentratedSharing [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (pR : Fin N → ℝ) :
    IsExclusiveSharing (concentratedSharing h s σc pR) := by
  intro n
  rw [sum_concentratedSharing]

/-- Concentrating a continuous allocation $w$ onto `concentratedSharing` with per-subcarrier
communication power `subcarrierTotalPower w` preserves the radar receiver SINR. -/
@[simp]
theorem radarSINR_concentrated_eq_relaxedRadarSINR [NeZero K]
    (g u : Fin N → ℝ) (σr : ℝ)
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) :
    radarSINR g u σr (concentratedSharing h s σc pR) (subcarrierTotalPower w) pR =
      relaxedRadarSINR g u σr w pR := by
  rw [radarSINR_def, relaxedRadarSINR_def]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1
  have h1 :
      ∑ k : Fin K, (u n) ^ 2 * concentratedSharing h s σc pR n k * subcarrierTotalPower w n =
      (u n) ^ 2 * (∑ k : Fin K, concentratedSharing h s σc pR n k) *
        subcarrierTotalPower w n := by
    rw [mul_sum, sum_mul]
  rw [h1, sum_concentratedSharing, mul_one, subcarrierTotalPower_def, mul_sum]

/-- Concentrating a continuous allocation $w$ onto `concentratedSharing` preserves total
communication transmit power across all users and subcarriers. -/
@[simp]
theorem sum_concentratedSharing_mul_subcarrierTotalPower [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) :
    (∑ k : Fin K, ∑ n : Fin N,
      concentratedSharing h s σc pR n k * subcarrierTotalPower w n) =
      ∑ k : Fin K, ∑ n : Fin N, w n k := by
  rw [sum_comm]
  calc ∑ n : Fin N, ∑ k : Fin K,
        concentratedSharing h s σc pR n k * subcarrierTotalPower w n
      = ∑ n : Fin N, (∑ k : Fin K, concentratedSharing h s σc pR n k) *
          subcarrierTotalPower w n := by
        refine sum_congr rfl fun n _ ↦ ?_
        rw [← sum_mul]
    _ = ∑ n : Fin N, subcarrierTotalPower w n := by
        simp [sum_concentratedSharing]
    _ = ∑ k : Fin K, ∑ n : Fin N, w n k := by
        simp_rw [subcarrierTotalPower_def]
        exact sum_comm

/-- If $(w, P^r)$ is feasible for the repaired continuous relaxation, then its single-user
concentration `(concentratedSharing h s σc pR, subcarrierTotalPower w, pR)` is feasible for the
original mixed-integer problem. -/
theorem isOrigFeasible_concentrated_of_isRelaxedSubcarrierSumFeasible [NeZero K]
    {g u : Fin N → ℝ} {σr μ PcMax PrMax Pc Pr : ℝ}
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    {w : Fin N → Fin K → ℝ} {pR : Fin N → ℝ}
    (hfeas : IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR) :
    IsOrigFeasible g u σr μ PcMax PrMax Pc Pr
      (concentratedSharing h s σc pR) (subcarrierTotalPower w) pR := by
  rcases hfeas with ⟨hsinr, hPcMax, hPrMax, hwnonneg, hwsum, hpR⟩
  refine ⟨isBinarySharing_concentratedSharing h s σc pR,
    isExclusiveSharing_concentratedSharing h s σc pR, ?_, ?_, hPrMax, ?_, hpR⟩
  · simpa using hsinr
  · simpa using hPcMax
  · intro n
    exact ⟨sum_nonneg fun k _ ↦ hwnonneg n k, hwsum n⟩

/-- On each subcarrier $n$, the original sum rate of the concentrated single-user binary
allocation equals $\log_2(1 + W_n / \zeta_{n, k^*(n)})$. -/
theorem sum_subcarrierRate_concentrated [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ) (n : Fin N)
    (hh : h n (optimalUser h s σc pR n) ≠ 0) :
    ∑ k : Fin K, subcarrierRate h s σc (concentratedSharing h s σc pR)
      (subcarrierTotalPower w) pR n k =
      Real.logb 2 (1 + subcarrierTotalPower w n /
        effectiveNoiseRatio h s σc pR n (optimalUser h s σc pR n)) := by
  simp_rw [subcarrierRate_def, concentratedSharing_def]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  congr 2
  rw [effectiveNoiseRatio_def]
  have hsq : (h n (optimalUser h s σc pR n)) ^ 2 ≠ 0 := pow_ne_zero 2 hh
  field_simp [hsq]

/-- For $\eta \ge 1/2$, the single-user concentrated binary allocation achieves an original
multiuser sum rate at least as large as the relaxed multiuser sum rate of $(w, P^r)$. -/
theorem relaxedSumRate_le_origSumRate_concentrated [NeZero K]
    (h s : Fin N → Fin K → ℝ) (σc : Fin K → ℝ) (η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ)
    (hη : 1 / 2 ≤ η)
    (hh : ∀ n k, h n k ≠ 0) (hσ : ∀ k, σc k ≠ 0)
    (hw : ∀ n k, 0 ≤ w n k) (hpR : ∀ n, 0 ≤ pR n) :
    relaxedSumRate h s σc η w pR ≤
      origSumRate h s σc (concentratedSharing h s σc pR) (subcarrierTotalPower w) pR := by
  rw [relaxedSumRate_def, origSumRate_def]
  rw [sum_comm (s := (univ : Finset (Fin K))),
      sum_comm (s := (univ : Finset (Fin K)))]
  refine sum_le_sum fun n _ ↦ ?_
  rw [sum_subcarrierRate_concentrated h s σc w pR n (hh n _)]
  exact multiUser_logb_rate_le_single_user h s σc η w pR n (optimalUser h s σc pR n)
    hη (hh n) hσ (hw n) (hpR n) (effectiveNoiseRatio_optimalUser_le h s σc pR n)

/-- Exclusive single-user support for optimal solutions of the repaired continuous relaxation:
when $\eta \ge 1/2$, any feasible $(w, P^r)$ maximizing `relaxedSumRate` assigns strictly positive
power to at most one user on each subcarrier $n$. -/
theorem optimal_relaxed_at_most_one_pos [NeZero K]
    (h s : Fin N → Fin K → ℝ) (g u : Fin N → ℝ) (σc : Fin K → ℝ)
    (σr μ PcMax PrMax Pc Pr η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ)
    (hη : 1 / 2 ≤ η) (hh : ∀ n k, h n k ≠ 0) (hσ : ∀ k, σc k ≠ 0)
    (hfeas : IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR)
    (hopt : ∀ w' pR', IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w' pR' →
      relaxedSumRate h s σc η w' pR' ≤ relaxedSumRate h s σc η w pR)
    (n : Fin N) (k₁ k₂ : Fin K) (hw₁ : 0 < w n k₁) (hw₂ : 0 < w n k₂) :
    k₁ = k₂ := by
  by_contra hkne
  set fStar := concentratedSharing h s σc pR
  set pCStar := subcarrierTotalPower w
  have horig : IsOrigFeasible g u σr μ PcMax PrMax Pc Pr fStar pCStar pR :=
    isOrigFeasible_concentrated_of_isRelaxedSubcarrierSumFeasible h s σc hfeas
  have hfeas' : IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr
      (fun m k ↦ fStar m k * pCStar m) pR :=
    isRelaxedSubcarrierSumFeasible_mul_of_isOrigFeasible horig
  have hrate_eq :
      relaxedSumRate h s σc η (fun m k ↦ fStar m k * pCStar m) pR =
        origSumRate h s σc fStar pCStar pR :=
    relaxedSumRate_mul_eq_origSumRate h s σc η horig.1 horig.2.1 pCStar pR
  have hstrict :
      relaxedSumRate h s σc η w pR < origSumRate h s σc fStar pCStar pR := by
    rw [relaxedSumRate_def, origSumRate_def]
    rw [sum_comm (s := (univ : Finset (Fin K))),
        sum_comm (s := (univ : Finset (Fin K)))]
    refine Finset.sum_lt_sum ?_ ⟨n, mem_univ n, ?_⟩
    · intro m _
      rw [sum_subcarrierRate_concentrated h s σc w pR m (hh m _)]
      exact multiUser_logb_rate_le_single_user h s σc η w pR m
        (optimalUser h s σc pR m) hη (hh m) hσ (hfeas.2.2.2.1 m)
        (hfeas.2.2.2.2.2 m).1 (effectiveNoiseRatio_optimalUser_le h s σc pR m)
    · rw [sum_subcarrierRate_concentrated h s σc w pR n (hh n _)]
      exact multiUser_logb_rate_lt_single_user h s σc η w pR n
        (optimalUser h s σc pR n) k₁ k₂ hη (hh n) hσ (hfeas.2.2.2.1 n)
        (hfeas.2.2.2.2.2 n).1 (effectiveNoiseRatio_optimalUser_le h s σc pR n)
        hkne hw₁ hw₂
  have hle := hopt (fun m k ↦ fStar m k * pCStar m) pR hfeas'
  linarith

/-- Vanishing of the multiplexing penalty term at optimality: when $\eta \ge 1/2$, for any optimal
solution $(w, P^r)$ of the repaired continuous relaxation and any user $k$ receiving strictly
positive power $w_{n,k} > 0$ on subcarrier $n$, the inter-user interference penalty
$\eta \sum_{i \ne k} h_{n,k}^2 w_{n,i}$ vanishes identically. -/
theorem optimal_relaxed_penalty_eq_zero [NeZero K]
    (h s : Fin N → Fin K → ℝ) (g u : Fin N → ℝ) (σc : Fin K → ℝ)
    (σr μ PcMax PrMax Pc Pr η : ℝ)
    (w : Fin N → Fin K → ℝ) (pR : Fin N → ℝ)
    (hη : 1 / 2 ≤ η) (hh : ∀ n k, h n k ≠ 0) (hσ : ∀ k, σc k ≠ 0)
    (hfeas : IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR)
    (hopt : ∀ w' pR', IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w' pR' →
      relaxedSumRate h s σc η w' pR' ≤ relaxedSumRate h s σc η w pR)
    (n : Fin N) (k : Fin K) (hwk : 0 < w n k) :
    η * (∑ i ∈ univ.erase k, (h n k) ^ 2 * w n i) = 0 := by
  have hsum_zero : ∑ i ∈ univ.erase k, (h n k) ^ 2 * w n i = 0 := by
    apply sum_eq_zero
    intro i hi
    have hne : i ≠ k := (mem_erase.mp hi).1
    have hnonneg : 0 ≤ w n i := hfeas.2.2.2.1 n i
    have hwi : w n i = 0 := by
      by_contra hne0
      have hpos : 0 < w n i := lt_of_le_of_ne hnonneg (Ne.symm hne0)
      exact hne (optimal_relaxed_at_most_one_pos h s g u σc σr μ PcMax PrMax Pc Pr η
        w pR hη hh hσ hfeas hopt n i k hpos hwk)
    rw [hwi, mul_zero]
  rw [hsum_zero, mul_zero]

/-- Proposition 1 (`\label{Proposition:equicvalence}`): when $\eta \ge 1/2$, the original
mixed-integer optimization problem and the continuous relaxed optimization problem (with
per-subcarrier sum bound $\sum_{k=1}^K w_{n,k} \le P_c$) are equivalent:
(1) every original feasible solution $(f, P^c, P^r)$ embeds via $w_{n,k} = f_{n,k} P_n^c$ as a
relaxed feasible solution with identical sum rate; and
(2) every relaxed feasible solution $(w, P^r)$ concentrates to an original binary feasible
solution $(f^*, P^{c*}, P^r)$ with at least as large a sum rate. -/
theorem proposition_equivalence [NeZero K]
    (h s : Fin N → Fin K → ℝ) (g u : Fin N → ℝ) (σc : Fin K → ℝ)
    (σr μ PcMax PrMax Pc Pr η : ℝ)
    (hη : 1 / 2 ≤ η)
    (hh : ∀ n k, h n k ≠ 0) (hσ : ∀ k, σc k ≠ 0) :
    (∀ f pC pR, IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR →
      IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr
        (fun n k ↦ f n k * pC n) pR ∧
      relaxedSumRate h s σc η (fun n k ↦ f n k * pC n) pR =
        origSumRate h s σc f pC pR) ∧
    (∀ w pR, IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR →
      ∃ f pC, IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR ∧
        relaxedSumRate h s σc η w pR ≤ origSumRate h s σc f pC pR) := by
  refine ⟨fun f pC pR horig ↦
    ⟨isRelaxedSubcarrierSumFeasible_mul_of_isOrigFeasible horig,
     relaxedSumRate_mul_eq_origSumRate h s σc η horig.1 horig.2.1 pC pR⟩,
    fun w pR hrel ↦ ⟨concentratedSharing h s σc pR, subcarrierTotalPower w,
      isOrigFeasible_concentrated_of_isRelaxedSubcarrierSumFeasible h s σc hrel,
      relaxedSumRate_le_origSumRate_concentrated h s σc η w pR hη hh hσ
        hrel.2.2.2.1 (fun n ↦ (hrel.2.2.2.2.2 n).1)⟩⟩

/-- When $P_c^{\max} \le P_c$, the verbatim continuous relaxation (`IsRelaxedFeasible`) and the
original mixed-integer problem (`IsOrigFeasible`) are directly equivalent for $\eta \ge 1/2$. -/
theorem proposition_equivalence_of_pcMax_le_pc [NeZero K]
    (h s : Fin N → Fin K → ℝ) (g u : Fin N → ℝ) (σc : Fin K → ℝ)
    (σr μ PcMax PrMax Pc Pr η : ℝ)
    (hPc : PcMax ≤ Pc) (hη : 1 / 2 ≤ η)
    (hh : ∀ n k, h n k ≠ 0) (hσ : ∀ k, σc k ≠ 0) :
    (∀ f pC pR, IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR →
      IsRelaxedFeasible g u σr μ PcMax PrMax Pc Pr
        (fun n k ↦ f n k * pC n) pR ∧
      relaxedSumRate h s σc η (fun n k ↦ f n k * pC n) pR =
        origSumRate h s σc f pC pR) ∧
    (∀ w pR, IsRelaxedFeasible g u σr μ PcMax PrMax Pc Pr w pR →
      ∃ f pC, IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR ∧
        relaxedSumRate h s σc η w pR ≤ origSumRate h s σc f pC pR) := by
  have heq := proposition_equivalence h s g u σc σr μ PcMax PrMax Pc Pr η hη hh hσ
  refine ⟨fun f pC pR horig ↦
    ⟨(heq.1 f pC pR horig).1.toIsRelaxedFeasible, (heq.1 f pC pR horig).2⟩,
    fun w pR hrel ↦ heq.2 w pR (hrel.toIsRelaxedSubcarrierSumFeasible_of_pcMax_le_pc hPc)⟩

/-- Optimal-value (`sSup`) equality for Proposition 1: when $\eta \ge 1/2$, the supremum
multiuser sum rate of the repaired continuous relaxation equals the supremum multiuser sum rate
of the original mixed-integer optimization problem. -/
theorem sSup_relaxedSumRate_eq_sSup_origSumRate [NeZero K]
    (h s : Fin N → Fin K → ℝ) (g u : Fin N → ℝ) (σc : Fin K → ℝ)
    (σr μ PcMax PrMax Pc Pr η : ℝ)
    (hη : 1 / 2 ≤ η) (hh : ∀ n k, h n k ≠ 0) (hσ : ∀ k, σc k ≠ 0) :
    sSup {r : ℝ | ∃ w pR, IsRelaxedSubcarrierSumFeasible g u σr μ PcMax PrMax Pc Pr w pR ∧
      r = relaxedSumRate h s σc η w pR} =
    sSup {r : ℝ | ∃ f pC pR, IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR ∧
      r = origSumRate h s σc f pC pR} := by
  have heq := proposition_equivalence h s g u σc σr μ PcMax PrMax Pc Pr η hη hh hσ
  refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
  · rintro r ⟨w, pR, hrel, rfl⟩
    obtain ⟨f, pC, horig, hle⟩ := heq.2 w pR hrel
    exact ⟨origSumRate h s σc f pC pR, ⟨f, pC, pR, horig, rfl⟩, hle⟩
  · rintro r ⟨f, pC, pR, horig, rfl⟩
    obtain ⟨hrel, hrate⟩ := heq.1 f pC pR horig
    exact ⟨relaxedSumRate h s σc η (fun n k ↦ f n k * pC n) pR,
      ⟨fun n k ↦ f n k * pC n, pR, hrel, rfl⟩, hrate.ge⟩

/-- Counterexample with strictly positive physical parameters to unguarded componentwise constraint
(8e) when $P_c < P_c^{\max}$: on a system with $N = 1$ subcarrier, $K = 2$ users, $h = 2$,
$s = 1$, $g = 1$, $u = 1$, $\sigma_c = 2$, $\sigma_r = 1$, $\mu = 1/4$, $P_c^{\max} = 2$,
$P_r^{\max} = 2$, $P_c = 1$, $P_r = 2$, and $\eta = 1/2$, every binary feasible solution of
Problem (6) has sum rate at most $1$, whereas the continuous allocation $w_{0,0} = w_{0,1} = 1$
with $P_0^r = 1$ satisfies the verbatim componentwise constraint $0 \le w_{n,k} \le P_c$ of
Problem (8) and achieves a strictly higher sum rate $2 \log_2(11/7) = \log_2(121/49) > 1$. -/
theorem exists_relaxedFeasible_gt_origFeasible :
    let h : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 2
    let s : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let g : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → ℝ := fun _ ↦ 1
    let σc : Fin 2 → ℝ := fun _ ↦ 2
    let σr : ℝ := 1
    let μ : ℝ := 1 / 4
    let PcMax : ℝ := 2
    let PrMax : ℝ := 2
    let Pc : ℝ := 1
    let Pr : ℝ := 2
    let η : ℝ := 1 / 2
    let w : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ 1
    let pR : Fin 1 → ℝ := fun _ ↦ 1
    IsRelaxedFeasible g u σr μ PcMax PrMax Pc Pr w pR ∧
    (∀ f pC pR', IsOrigFeasible g u σr μ PcMax PrMax Pc Pr f pC pR' →
      origSumRate h s σc f pC pR' ≤ 1) ∧
    1 < relaxedSumRate h s σc η w pR := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [isRelaxedFeasible_def]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [relaxedRadarSINR_def]
      norm_num [Fin.sum_univ_one, Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_one, Fin.sum_univ_two]
    · norm_num [Fin.sum_univ_one]
    · intro n k
      norm_num
    · intro n
      norm_num
  · intro f pC pR' horig
    rcases horig with ⟨hbin, hexcl, _, _, _, hpC, hpR⟩
    have hsumf : f 0 0 + f 0 1 ≤ 1 := by
      simpa [Fin.sum_univ_two] using hexcl 0
    have hf0 : 0 ≤ f 0 0 := hbin.nonneg 0 0
    have hf1 : 0 ≤ f 0 1 := hbin.nonneg 0 1
    have hpC0_nonneg : 0 ≤ pC 0 := (hpC 0).1
    have hpC0_le : pC 0 ≤ 1 := (hpC 0).2
    have hpR0_nonneg : 0 ≤ pR' 0 := (hpR 0).1
    have hfrac_le : 4 * pC 0 / (pR' 0 + 4) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hfrac_nonneg : 0 ≤ 4 * pC 0 / (pR' 0 + 4) := by positivity
    have hlog_le : Real.logb 2 (1 + 4 * pC 0 / (pR' 0 + 4)) ≤ 1 := by
      calc Real.logb 2 (1 + 4 * pC 0 / (pR' 0 + 4))
          ≤ Real.logb 2 2 :=
            (Real.strictMonoOn_logb (by norm_num)).monotoneOn
              (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by norm_num)) (by linarith)
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    have hlog_nonneg : 0 ≤ Real.logb 2 (1 + 4 * pC 0 / (pR' 0 + 4)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    simp only [origSumRate_def, subcarrierRate_def, Fin.sum_univ_one, Fin.sum_univ_two]
    norm_num
    nlinarith
  · simp only [relaxedSumRate_def, relaxedSubcarrierRate_def,
      Fin.sum_univ_one, Fin.sum_univ_two]
    have herase0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have herase1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [herase0, herase1]
    norm_num
    have hmul :
        Real.logb 2 (11 / 7) + Real.logb 2 (11 / 7) = Real.logb 2 (121 / 49) := by
      have := (Real.logb_mul (b := 2) (x := 11 / 7) (y := 11 / 7)
        (by norm_num) (by norm_num)).symm
      norm_num at this ⊢
      exact this
    rw [hmul, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.strictMonoOn_logb (by norm_num)
      (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)

end EquivalenceProposition

end Papers.arxiv_2308_02298
