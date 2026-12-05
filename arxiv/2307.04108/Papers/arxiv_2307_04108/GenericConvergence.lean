module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoav Kolumbus, Menahem Levy, Noam Nisan,
   "Asynchronous Proportional Response Dynamics in Markets with Adversarial Scheduling",
   arXiv:2307.04108 (v1), https://arxiv.org/abs/2307.04108. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04108.BestResponse
public import Papers.arxiv_2307_04108.Convergence
public import Papers.arxiv_2307_04108.GenericMarkets

/-!
# Generic-Market Convergence Corollaries and Full-Simplex Trajectory Extensions

Formalizes the generic-market convergence corollaries and general `bidProfileSet` trajectory
statements of Kolumbus, Levy, and Nisan (`arXiv:2307.04108v1`) under standard Lean axioms:

- **Generic PRD and BR point convergence**: Corollary 1 and the
  generic case of `\label{thm:brconvergence}`, showing that asynchronous $T$-live PRD and
  sequential $T$-live best-response trajectories converge to `uniqueEquilibriumBid M hGen`.
- **Full-simplex initializations (`bidProfileSet M`)**: removes the restriction
  `b₀ ∈ effectiveBidProfileSet M` from `\label{thm:convergence}`, Corollary 1, and
  `\label{thm:brconvergence}` by showing that after one `T`-live window all activated players lie
  permanently in `effectiveBidSet M i`.
- **Corollary 2 empirical-frequency, continuous-observable, and `bidSet` variants**: Markov
  concentration of `dist (b t) b^*`, convergence of Cesàro expectations of continuous
  observables under `HasNoSwapRegret`, and positive-valuation `bidSet` / `bidProfileSet` variants
  of correlated equilibrium uniqueness and no-swap regret convergence.

## Source correspondence

- `\label{sec:generic-markets}` (Corollary 1):
  `equilibriumPrice_eq_marketPrice_uniqueEquilibriumBid`,
  `tendsto_prdTrajectory_of_isGeneric`, `tendsto_euclidean_prdTrajectory_of_isGeneric`,
  `tendsto_prdTrajectory_of_isGeneric_of_pos_val`.
- `\label{thm:brconvergence}` (generic case): `tendsto_brTrajectory_of_isGeneric`,
  `tendsto_euclidean_brTrajectory_of_isGeneric`.
- `\label{thm:convergence}`, `\label{sec:model}` (`bidProfileSet`
  initializations): `prdTrajectory_mem_bidProfileSet`,
  `prdTrajectory_mem_effectiveBidProfileSet_of_le`,
  `tendsto_potentialPhi_prdTrajectory_bidProfileSet`, `tendsto_infDist_prdTrajectory_bidProfileSet`,
  `tendsto_euclidean_infDist_prdTrajectory_bidProfileSet`,
  `tendsto_marketPrice_prdTrajectory_bidProfileSet`,
  `tendsto_prdTrajectory_of_isGeneric_bidProfileSet`,
  `tendsto_euclidean_prdTrajectory_of_isGeneric_bidProfileSet`,
  `brTrajectory_mem_bidProfileSet`, `brTrajectory_mem_effectiveBidProfileSet_of_le`,
  `tendsto_infDist_brTrajectory_bidProfileSet`, `tendsto_marketPrice_brTrajectory_bidProfileSet`,
  `tendsto_brTrajectory_of_isGeneric_bidProfileSet`,
  `tendsto_euclidean_brTrajectory_of_isGeneric_bidProfileSet`.
- `\label{sec:generic-markets}` (Corollary 2 extensions):
  `tendsto_empiricalFreq_dist_ge_of_hasNoSwapRegret`,
  `tendsto_cesaro_continuousOn_of_hasNoSwapRegret`, `IsAssocCorrelatedEquilibriumBidSet`,
  `measure_isMarketEquilibriumBid_eq_one_of_isAssocCorrelatedEquilibriumBidSet_of_pos_val`,
  `existsUnique_isAssocCorrelatedEquilibriumBidSet_of_isGeneric_of_pos_val`,
  `HasNoSwapRegretBidSet`, `hasNoSwapRegretBidSet_iff_hasNoSwapRegret_of_pos_val`,
  `tendsto_cesaro_uniqueEquilibriumBid_of_hasNoSwapRegretBidSet_of_pos_val`,
  `tendsto_avg_dist_uniqueEquilibriumBid_of_hasNoSwapRegretBidSet_of_pos_val`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04108

open Finset Filter
open scoped Topology

/-! ### 1. Generic-Market Point Convergence (Corollary 1 and Generic Best-Response) -/

section GenericPointConvergence

variable {B G : Type*} [Fintype B] [Fintype G]

/-- In a generic market, `equilibriumPrice M` equals `marketPrice (uniqueEquilibriumBid M hGen)`.
-/
theorem equilibriumPrice_eq_marketPrice_uniqueEquilibriumBid {M : LinearFisherMarket B G}
    (hGen : IsGeneric M) :
    equilibriumPrice M = marketPrice (uniqueEquilibriumBid M hGen) :=
  (uniqueEquilibriumBid_isMarketEquilibriumBid hGen).marketPrice_eq_equilibriumPrice.symm

/-- In a generic linear Fisher market, every `T`-live asynchronous PRD trajectory
starting in `effectiveBidProfileSet M` with positive bids on all positively valued goods converges
to the unique market equilibrium bid profile `uniqueEquilibriumBid M hGen`. -/
theorem tendsto_prdTrajectory_of_isGeneric {M : LinearFisherMarket B G} [DecidableEq B]
    (hGen : IsGeneric M) {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (prdTrajectory M A b₀) atTop (𝓝 (uniqueEquilibriumBid M hGen)) :=
  tendsto_uniqueEquilibriumBid_of_tendsto_infDist hGen
    (tendsto_infDist_prdTrajectory M hlive hb₀ hb₀_pos)

/-- Euclidean (`ℓ_2`) bid convergence to `toEuclideanProfile (uniqueEquilibriumBid M hGen)` under
`T`-live asynchronous PRD in a generic market. -/
theorem tendsto_euclidean_prdTrajectory_of_isGeneric {M : LinearFisherMarket B G} [DecidableEq B]
    (hGen : IsGeneric M) {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ effectiveBidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ toEuclideanProfile (prdTrajectory M A b₀ t)) atTop
      (𝓝 (toEuclideanProfile (uniqueEquilibriumBid M hGen))) :=
  (continuous_toEuclideanProfile.tendsto _).comp
    (tendsto_prdTrajectory_of_isGeneric hGen hlive hb₀ hb₀_pos)

/-- Positive-valuation specialization of `tendsto_prdTrajectory_of_isGeneric` on `bidProfileSet M`.
-/
theorem tendsto_prdTrajectory_of_isGeneric_of_pos_val {M : LinearFisherMarket B G} [DecidableEq B]
    (hGen : IsGeneric M) (hpos : ∀ i j, 0 < M.val i j) {T : ℕ} {A : ℕ → Finset B}
    (hlive : IsTLive T A) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M)
    (hb₀_pos : ∀ i j, 0 < b₀ i j) :
    Tendsto (prdTrajectory M A b₀) atTop (𝓝 (uniqueEquilibriumBid M hGen)) :=
  tendsto_uniqueEquilibriumBid_of_tendsto_infDist hGen
    (tendsto_infDist_prdTrajectory_of_pos_val M hpos hlive hb₀ hb₀_pos)

/-- Generic best-response convergence: in a generic linear Fisher market, every sequential
`T`-live best-response trajectory starting in `effectiveBidProfileSet M` converges to the unique
market equilibrium bid profile `uniqueEquilibriumBid M hGen`. -/
theorem tendsto_brTrajectory_of_isGeneric {M : LinearFisherMarket B G} [DecidableEq B]
    (hGen : IsGeneric M) {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t}))
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) :
    Tendsto (brTrajectory M sched b₀) atTop (𝓝 (uniqueEquilibriumBid M hGen)) :=
  tendsto_uniqueEquilibriumBid_of_tendsto_infDist hGen
    (tendsto_infDist_brTrajectory M hlive hb₀)

/-- Euclidean (`ℓ_2`) point convergence of sequential `T`-live best-response dynamics in a generic
market. -/
theorem tendsto_euclidean_brTrajectory_of_isGeneric {M : LinearFisherMarket B G} [DecidableEq B]
    (hGen : IsGeneric M) {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t}))
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ effectiveBidProfileSet M) :
    Tendsto (fun t ↦ toEuclideanProfile (brTrajectory M sched b₀ t)) atTop
      (𝓝 (toEuclideanProfile (uniqueEquilibriumBid M hGen))) :=
  (continuous_toEuclideanProfile.tendsto _).comp
    (tendsto_brTrajectory_of_isGeneric hGen hlive hb₀)

end GenericPointConvergence

/-! ### 2. General `bidProfileSet` Trajectory Convergence Without Positive Valuations -/

section FullSimplexTrajectories

variable {B G : Type*} [Fintype B] [Fintype G]

private lemma isTLive_shift {B : Type*} {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A)
    (s : ℕ) : IsTLive T (fun k ↦ A (s + k)) := by
  refine ⟨hlive.1, fun i t ↦ ?_⟩
  obtain ⟨tStar, hle, hlt, hmem⟩ := hlive.2 i (s + t)
  refine ⟨tStar - s, by omega, by omega, ?_⟩
  dsimp only; rwa [Nat.add_sub_of_le (by omega)]

private lemma buyerUtility_pos_of_mem_bidProfileSet (M : LinearFisherMarket B G)
    {b : B → G → ℝ} (hb : b ∈ bidProfileSet M) (hb_pos : ∀ i j, 0 < M.val i j → 0 < b i j)
    (i : B) : 0 < buyerUtility M b i := by
  have hb_nn : ∀ k l, 0 ≤ b k l := fun k l ↦ (mem_bidSet_iff.mp (mem_bidProfileSet_iff.mp hb k)).1 l
  have hex : ∃ j, 0 < M.val i j := by
    by_contra hnone; push Not at hnone
    have h0 : ∑ j, M.val i j = 0 := Finset.sum_eq_zero fun j _ ↦
      le_antisymm (hnone j) (M.val_nonneg i j)
    linarith [M.val_sum_eq_one i]
  obtain ⟨j, haj⟩ := hex
  have hbij := hb_pos i j haj
  have hpj : 0 < marketPrice b j :=
    hbij.trans_le (Finset.single_le_sum (fun k _ ↦ hb_nn k j) (Finset.mem_univ i))
  have hxij : 0 < tradingPostAlloc b i j := by
    rw [tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hbij h)]
    exact div_pos hbij hpj
  exact (mul_pos haj hxij).trans_le (Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (M.val_nonneg i k) (tradingPostAlloc_nonneg hb_nn i k))
    (Finset.mem_univ j))

private lemma prdPlayerBid_mem_effectiveBidSet_of_bidProfileSet (M : LinearFisherMarket B G)
    {b : B → G → ℝ} (hb : b ∈ bidProfileSet M) (hb_pos : ∀ i j, 0 < M.val i j → 0 < b i j)
    (i : B) :
    prdPlayerBid M b i ∈ effectiveBidSet M i ∧
      ∀ j, 0 < M.val i j → 0 < prdPlayerBid M b i j := by
  have hb_nn : ∀ k l, 0 ≤ b k l := fun k l ↦ (mem_bidSet_iff.mp (mem_bidProfileSet_iff.mp hb k)).1 l
  have hu := buyerUtility_pos_of_mem_bidProfileSet M hb hb_pos i
  refine ⟨⟨fun j ↦ div_nonneg (mul_nonneg (M.budget_pos i).le
    (mul_nonneg (M.val_nonneg i j) (tradingPostAlloc_nonneg hb_nn i j))) hu.le, ?_,
    fun j hj ↦ by simp [prdPlayerBid_def, hj]⟩, fun j haj ↦ ?_⟩
  · simp_rw [prdPlayerBid_def, ← Finset.sum_div, ← Finset.mul_sum]
    change M.budget i * buyerUtility M b i / buyerUtility M b i = M.budget i
    exact mul_div_cancel_right₀ (M.budget i) hu.ne'
  · have hbij := hb_pos i j haj
    have hpj : 0 < marketPrice b j :=
      hbij.trans_le (Finset.single_le_sum (fun k _ ↦ hb_nn k j) (Finset.mem_univ i))
    rw [prdPlayerBid_def, tradingPostAlloc_def, ite_eq_left_iff.mpr (fun h ↦ absurd hbij h)]
    exact div_pos (mul_pos (M.budget_pos i) (mul_pos haj (div_pos hbij hpj))) hu

private lemma prdStep_mem_bidProfileSet_of_bidProfileSet (M : LinearFisherMarket B G)
    [DecidableEq B] (v : Finset B) {b : B → G → ℝ} (hb : b ∈ bidProfileSet M)
    (hb_pos : ∀ i j, 0 < M.val i j → 0 < b i j) :
    prdStep M v b ∈ bidProfileSet M ∧
      (∀ i j, 0 < M.val i j → 0 < prdStep M v b i j) ∧
      (∀ i ∈ v, prdStep M v b i ∈ effectiveBidSet M i) := by
  refine ⟨mem_bidProfileSet_iff.mpr fun i ↦ ?_, fun i j haj ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi : i ∈ v
    · rw [prdStep_apply_mem M hi]
      exact effectiveBidSet_subset_bidSet M i
        (prdPlayerBid_mem_effectiveBidSet_of_bidProfileSet M hb hb_pos i).1
    · rw [prdStep_apply_notMem M hi]; exact mem_bidProfileSet_iff.mp hb i
  · by_cases hi : i ∈ v
    · rw [prdStep_apply_mem M hi]
      exact (prdPlayerBid_mem_effectiveBidSet_of_bidProfileSet M hb hb_pos i).2 j haj
    · rw [prdStep_apply_notMem M hi]; exact hb_pos i j haj
  · rw [prdStep_apply_mem M hi]
    exact (prdPlayerBid_mem_effectiveBidSet_of_bidProfileSet M hb hb_pos i).1

private lemma prdTrajectory_bidProfileSet_props (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M)
    (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) (t : ℕ) :
    prdTrajectory M A b₀ t ∈ bidProfileSet M ∧
      (∀ i j, 0 < M.val i j → 0 < prdTrajectory M A b₀ t i j) := by
  induction t with
  | zero => exact ⟨hb₀, hb₀_pos⟩
  | succ t ih =>
    have hs := prdStep_mem_bidProfileSet_of_bidProfileSet M (A t) ih.1 ih.2
    exact ⟨hs.1, hs.2.1⟩

/-- Any asynchronous PRD trajectory starting in `bidProfileSet M` with positive bids on all
positively valued goods remains inside `bidProfileSet M` for all `t`. -/
theorem prdTrajectory_mem_bidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    (A : ℕ → Finset B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M)
    (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) (t : ℕ) :
    prdTrajectory M A b₀ t ∈ bidProfileSet M :=
  (prdTrajectory_bidProfileSet_props M A hb₀ hb₀_pos t).1

private lemma prdTrajectory_row_mem_effectiveBidSet_of_activated (M : LinearFisherMarket B G)
    [DecidableEq B] (A : ℕ → Finset B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M)
    (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) {i : B} {tStar : ℕ} (hact : i ∈ A tStar) :
    ∀ k, prdTrajectory M A b₀ (tStar + 1 + k) i ∈ effectiveBidSet M i := by
  intro k; induction k with
  | zero =>
    have hprops := prdTrajectory_bidProfileSet_props M A hb₀ hb₀_pos tStar
    rw [Nat.add_zero, prdTrajectory_succ]
    exact (prdStep_mem_bidProfileSet_of_bidProfileSet M (A tStar) hprops.1 hprops.2).2.2 i hact
  | succ k ih =>
    rw [← Nat.add_assoc, prdTrajectory_succ]
    by_cases hi : i ∈ A (tStar + 1 + k)
    · have hprops := prdTrajectory_bidProfileSet_props M A hb₀ hb₀_pos (tStar + 1 + k)
      exact (prdStep_mem_bidProfileSet_of_bidProfileSet M _ hprops.1 hprops.2).2.2 i hi
    · rw [prdStep_apply_notMem M hi]; exact ih

/-- Under a `T`-live schedule starting from `b₀ ∈ bidProfileSet M` with positive bids on all
positively valued goods, every iterate `t ≥ T` lies in `effectiveBidProfileSet M`. -/
theorem prdTrajectory_mem_effectiveBidProfileSet_of_le (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ bidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) {t : ℕ}
    (ht : T ≤ t) :
    prdTrajectory M A b₀ t ∈ effectiveBidProfileSet M := by
  rw [mem_effectiveBidProfileSet_iff]; intro i
  obtain ⟨tStar, _, htStar_lt, hact⟩ := hlive.2 i 0
  rw [zero_add] at htStar_lt
  have hle : tStar + 1 ≤ t := Nat.le_trans htStar_lt ht
  rw [← Nat.add_sub_of_le hle]
  exact prdTrajectory_row_mem_effectiveBidSet_of_activated M A hb₀ hb₀_pos hact (t - (tStar + 1))

private lemma prdTrajectory_add (M : LinearFisherMarket B G) [DecidableEq B] (A : ℕ → Finset B)
    (b₀ : B → G → ℝ) (s t : ℕ) :
    prdTrajectory M A b₀ (s + t) =
      prdTrajectory M (fun k ↦ A (s + k)) (prdTrajectory M A b₀ s) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc, prdTrajectory_succ, prdTrajectory_succ, ih]

private lemma tendsto_prdTrajectory_shift_iff {α : Type*} (M : LinearFisherMarket B G)
    [DecidableEq B] (A : ℕ → Finset B) (b₀ : B → G → ℝ) (T : ℕ) (f : (B → G → ℝ) → α)
    {l : Filter α} :
    Tendsto (fun t ↦ f (prdTrajectory M (fun k ↦ A (T + k)) (prdTrajectory M A b₀ T) t))
        atTop l ↔
      Tendsto (fun t ↦ f (prdTrajectory M A b₀ t)) atTop l := by
  have hrew : (fun t ↦ f (prdTrajectory M (fun k ↦ A (T + k)) (prdTrajectory M A b₀ T) t)) =
      fun t ↦ f (prdTrajectory M A b₀ (t + T)) := by
    funext t; rw [Nat.add_comm t T, ← prdTrajectory_add]
  rw [hrew]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun t ↦ f (prdTrajectory M A b₀ t)) T

/-- Potential convergence for general `b₀ ∈ bidProfileSet M` with positive bids on all positively
valued goods (`∀ i j, 0 < M.val i j → 0 < b₀ i j`). -/
theorem tendsto_potentialPhi_prdTrajectory_bidProfileSet (M : LinearFisherMarket B G)
    [DecidableEq B] {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ bidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ potentialPhi M (prdTrajectory M A b₀ t)) atTop (𝓝 (potentialPhiMax M)) :=
  (tendsto_prdTrajectory_shift_iff M A b₀ T (potentialPhi M)).mp
    (tendsto_potentialPhi_prdTrajectory M (isTLive_shift hlive T)
      (prdTrajectory_mem_effectiveBidProfileSet_of_le M hlive hb₀ hb₀_pos le_rfl)
      (prdTrajectory_bidProfileSet_props M A hb₀ hb₀_pos T).2)

/-- Bid-set convergence for general `b₀ ∈ bidProfileSet M` with
`∀ i j, 0 < M.val i j → 0 < b₀ i j`, without requiring `a_{ij} > 0` everywhere or
`a_{ij} = 0 → b₀ i j = 0`. -/
theorem tendsto_infDist_prdTrajectory_bidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ bidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ Metric.infDist (prdTrajectory M A b₀ t)
        {b_star | IsMarketEquilibriumBid M b_star}) atTop (𝓝 0) :=
  (tendsto_prdTrajectory_shift_iff M A b₀ T
    (fun b ↦ Metric.infDist b {b_star | IsMarketEquilibriumBid M b_star})).mp
    (tendsto_infDist_prdTrajectory M (isTLive_shift hlive T)
      (prdTrajectory_mem_effectiveBidProfileSet_of_le M hlive hb₀ hb₀_pos le_rfl)
      (prdTrajectory_bidProfileSet_props M A hb₀ hb₀_pos T).2)

/-- Euclidean (`ℓ_2`) bid-set convergence for general `b₀ ∈ bidProfileSet M` with
`∀ i j, 0 < M.val i j → 0 < b₀ i j`. -/
theorem tendsto_euclidean_infDist_prdTrajectory_bidProfileSet (M : LinearFisherMarket B G)
    [DecidableEq B] {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ bidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ Metric.infDist (toEuclideanProfile (prdTrajectory M A b₀ t))
        (toEuclideanProfile '' {b_star | IsMarketEquilibriumBid M b_star})) atTop (𝓝 0) :=
  (tendsto_prdTrajectory_shift_iff M A b₀ T
    (fun b ↦ Metric.infDist (toEuclideanProfile b)
      (toEuclideanProfile '' {b_star | IsMarketEquilibriumBid M b_star}))).mp
    (tendsto_euclidean_infDist_prdTrajectory M (isTLive_shift hlive T)
      (prdTrajectory_mem_effectiveBidProfileSet_of_le M hlive hb₀ hb₀_pos le_rfl)
      (prdTrajectory_bidProfileSet_props M A hb₀ hb₀_pos T).2)

/-- Price convergence for general `b₀ ∈ bidProfileSet M` with
`∀ i j, 0 < M.val i j → 0 < b₀ i j`. -/
theorem tendsto_marketPrice_prdTrajectory_bidProfileSet (M : LinearFisherMarket B G)
    [DecidableEq B] {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A) {b₀ : B → G → ℝ}
    (hb₀ : b₀ ∈ bidProfileSet M) (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ marketPrice (prdTrajectory M A b₀ t)) atTop (𝓝 (equilibriumPrice M)) :=
  (tendsto_prdTrajectory_shift_iff M A b₀ T marketPrice).mp
    (tendsto_marketPrice_prdTrajectory M (isTLive_shift hlive T)
      (prdTrajectory_mem_effectiveBidProfileSet_of_le M hlive hb₀ hb₀_pos le_rfl)
      (prdTrajectory_bidProfileSet_props M A hb₀ hb₀_pos T).2)

/-- Point convergence of asynchronous `T`-live PRD to `uniqueEquilibriumBid M hGen` for general
`b₀ ∈ bidProfileSet M` with `∀ i j, 0 < M.val i j → 0 < b₀ i j`. -/
theorem tendsto_prdTrajectory_of_isGeneric_bidProfileSet {M : LinearFisherMarket B G}
    [DecidableEq B] (hGen : IsGeneric M) {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A)
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M)
    (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (prdTrajectory M A b₀) atTop (𝓝 (uniqueEquilibriumBid M hGen)) :=
  tendsto_uniqueEquilibriumBid_of_tendsto_infDist hGen
    (tendsto_infDist_prdTrajectory_bidProfileSet M hlive hb₀ hb₀_pos)

/-- Euclidean (`ℓ_2`) point convergence of asynchronous `T`-live PRD in a generic market starting
from `b₀ ∈ bidProfileSet M` with `∀ i j, 0 < M.val i j → 0 < b₀ i j`. -/
theorem tendsto_euclidean_prdTrajectory_of_isGeneric_bidProfileSet {M : LinearFisherMarket B G}
    [DecidableEq B] (hGen : IsGeneric M) {T : ℕ} {A : ℕ → Finset B} (hlive : IsTLive T A)
    {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M)
    (hb₀_pos : ∀ i j, 0 < M.val i j → 0 < b₀ i j) :
    Tendsto (fun t ↦ toEuclideanProfile (prdTrajectory M A b₀ t)) atTop
      (𝓝 (toEuclideanProfile (uniqueEquilibriumBid M hGen))) :=
  (continuous_toEuclideanProfile.tendsto _).comp
    (tendsto_prdTrajectory_of_isGeneric_bidProfileSet hGen hlive hb₀ hb₀_pos)

/-- Every iterate of `brTrajectory` starting from any `b₀ ∈ bidProfileSet M` stays inside
`bidProfileSet M`. -/
theorem brTrajectory_mem_bidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    (sched : ℕ → B) {b₀ : B → G → ℝ} (hb₀ : b₀ ∈ bidProfileSet M) (t : ℕ) :
    brTrajectory M sched b₀ t ∈ bidProfileSet M := by
  induction t with
  | zero => rwa [brTrajectory_zero]
  | succ t ih =>
    rw [brTrajectory_succ, mem_bidProfileSet_iff]; intro i
    by_cases hi : i = sched t
    · rw [← hi, brStep_apply_self]
      exact effectiveBidSet_subset_bidSet M i (assocBestResponse_mem_effectiveBidSet M i _)
    · rw [brStep_apply_ne M hi]; exact mem_bidProfileSet_iff.mp ih i

private lemma brTrajectory_row_mem_effectiveBidSet_of_activated (M : LinearFisherMarket B G)
    [DecidableEq B] (sched : ℕ → B) (b₀ : B → G → ℝ) {i : B} {tStar : ℕ}
    (hact : sched tStar = i) :
    ∀ k, brTrajectory M sched b₀ (tStar + 1 + k) i ∈ effectiveBidSet M i := by
  intro k; induction k with
  | zero =>
    rw [Nat.add_zero, brTrajectory_succ, hact, brStep_apply_self]
    exact assocBestResponse_mem_effectiveBidSet M i _
  | succ k ih =>
    rw [← Nat.add_assoc, brTrajectory_succ]
    by_cases hi : i = sched (tStar + 1 + k)
    · rw [← hi, brStep_apply_self]; exact assocBestResponse_mem_effectiveBidSet M i _
    · rw [brStep_apply_ne M hi]; exact ih

/-- Under a sequential `T`-live schedule starting from any `b₀ ∈ bidProfileSet M`, every iterate
`t ≥ T` lies in `effectiveBidProfileSet M`. -/
theorem brTrajectory_mem_effectiveBidProfileSet_of_le (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t})) (b₀ : B → G → ℝ) {t : ℕ}
    (ht : T ≤ t) :
    brTrajectory M sched b₀ t ∈ effectiveBidProfileSet M := by
  rw [mem_effectiveBidProfileSet_iff]; intro i
  obtain ⟨tStar, _, htStar_lt, hact⟩ := hlive.2 i 0
  rw [zero_add] at htStar_lt
  have hle : tStar + 1 ≤ t := Nat.le_trans htStar_lt ht
  rw [← Nat.add_sub_of_le hle]
  exact brTrajectory_row_mem_effectiveBidSet_of_activated M sched b₀
    (Finset.mem_singleton.mp hact).symm (t - (tStar + 1))

private lemma brTrajectory_add (M : LinearFisherMarket B G) [DecidableEq B] (sched : ℕ → B)
    (b₀ : B → G → ℝ) (s t : ℕ) :
    brTrajectory M sched b₀ (s + t) =
      brTrajectory M (fun k ↦ sched (s + k)) (brTrajectory M sched b₀ s) t := by
  induction t with
  | zero => rw [Nat.add_zero, brTrajectory_zero]
  | succ t ih => rw [← Nat.add_assoc, brTrajectory_succ, brTrajectory_succ, ih]

private lemma tendsto_brTrajectory_shift_iff {α : Type*} (M : LinearFisherMarket B G)
    [DecidableEq B] (sched : ℕ → B) (b₀ : B → G → ℝ) (T : ℕ) (f : (B → G → ℝ) → α)
    {l : Filter α} :
    Tendsto (fun t ↦ f (brTrajectory M (fun k ↦ sched (T + k)) (brTrajectory M sched b₀ T) t))
        atTop l ↔
      Tendsto (fun t ↦ f (brTrajectory M sched b₀ t)) atTop l := by
  have hrew : (fun t ↦ f (brTrajectory M (fun k ↦ sched (T + k)) (brTrajectory M sched b₀ T) t)) =
      fun t ↦ f (brTrajectory M sched b₀ (t + T)) := by
    funext t; rw [Nat.add_comm t T, ← brTrajectory_add]
  rw [hrew]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun t ↦ f (brTrajectory M sched b₀ t)) T

/-- Sequential `T`-live best-response convergence to the market equilibrium set in
`Metric.infDist` for arbitrary `b₀ : B → G → ℝ` (including all `b₀ ∈ bidProfileSet M`), without
requiring strictly positive valuations. -/
theorem tendsto_infDist_brTrajectory_bidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t})) (b₀ : B → G → ℝ) :
    Tendsto (fun t ↦ Metric.infDist (brTrajectory M sched b₀ t)
        {b_star | IsMarketEquilibriumBid M b_star}) atTop (𝓝 0) :=
  (tendsto_brTrajectory_shift_iff M sched b₀ T
    (fun b ↦ Metric.infDist b {b_star | IsMarketEquilibriumBid M b_star})).mp
    (tendsto_infDist_brTrajectory M (isTLive_shift hlive T)
      (brTrajectory_mem_effectiveBidProfileSet_of_le M hlive b₀ le_rfl))

/-- Sequential `T`-live best-response price convergence to `equilibriumPrice M` for arbitrary
`b₀ : B → G → ℝ` (including all `b₀ ∈ bidProfileSet M`). -/
theorem tendsto_marketPrice_brTrajectory_bidProfileSet (M : LinearFisherMarket B G) [DecidableEq B]
    {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t})) (b₀ : B → G → ℝ) :
    Tendsto (fun t ↦ marketPrice (brTrajectory M sched b₀ t)) atTop (𝓝 (equilibriumPrice M)) :=
  (tendsto_brTrajectory_shift_iff M sched b₀ T marketPrice).mp
    (tendsto_marketPrice_brTrajectory M (isTLive_shift hlive T)
      (brTrajectory_mem_effectiveBidProfileSet_of_le M hlive b₀ le_rfl))

/-- Generic sequential `T`-live best-response point convergence to `uniqueEquilibriumBid M hGen`
for arbitrary `b₀ : B → G → ℝ` (including all `b₀ ∈ bidProfileSet M`). -/
theorem tendsto_brTrajectory_of_isGeneric_bidProfileSet {M : LinearFisherMarket B G} [DecidableEq B]
    (hGen : IsGeneric M) {T : ℕ} {sched : ℕ → B} (hlive : IsTLive T (fun t ↦ {sched t}))
    (b₀ : B → G → ℝ) :
    Tendsto (brTrajectory M sched b₀) atTop (𝓝 (uniqueEquilibriumBid M hGen)) :=
  tendsto_uniqueEquilibriumBid_of_tendsto_infDist hGen
    (tendsto_infDist_brTrajectory_bidProfileSet M hlive b₀)

/-- Generic sequential `T`-live best-response Euclidean (`ℓ_2`) point convergence for arbitrary
`b₀ : B → G → ℝ`. -/
theorem tendsto_euclidean_brTrajectory_of_isGeneric_bidProfileSet {M : LinearFisherMarket B G}
    [DecidableEq B] (hGen : IsGeneric M) {T : ℕ} {sched : ℕ → B}
    (hlive : IsTLive T (fun t ↦ {sched t})) (b₀ : B → G → ℝ) :
    Tendsto (fun t ↦ toEuclideanProfile (brTrajectory M sched b₀ t)) atTop
      (𝓝 (toEuclideanProfile (uniqueEquilibriumBid M hGen))) :=
  (continuous_toEuclideanProfile.tendsto _).comp
    (tendsto_brTrajectory_of_isGeneric_bidProfileSet hGen hlive b₀)

end FullSimplexTrajectories

/-! ### 3. Corollary 2 Extensions: Empirical Frequency, Observables, and `bidSet` Variants -/

section CorollaryTwoExtensions

variable {B G : Type*} [Fintype B] [Fintype G]

/-- Under `HasNoSwapRegret` in a generic market, the empirical fraction of rounds at distance
`≥ ε` from `uniqueEquilibriumBid M hGen` converges to `0` for every `ε > 0`. -/
theorem tendsto_empiricalFreq_dist_ge_of_hasNoSwapRegret {M : LinearFisherMarket B G}
    [DecidableEq B] (hGen : IsGeneric M) {b : ℕ → B → G → ℝ} (hNSR : HasNoSwapRegret M b)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        Set.indicator {x : B → G → ℝ | ε ≤ dist x (uniqueEquilibriumBid M hGen)}
          (fun _ ↦ (1 : ℝ)) (b t)) atTop (𝓝 0) := by
  let b_star := uniqueEquilibriumBid M hGen
  let S : Set (B → G → ℝ) := {x | ε ≤ dist x b_star}
  have havg :=
    (tendsto_avg_dist_uniqueEquilibriumBid_of_hasNoSwapRegret hGen hNSR).const_mul (1 / ε)
  rw [mul_zero] at havg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds havg
    (fun T ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    fun T ↦ ?_
  have hpt : ∀ t, S.indicator (fun _ ↦ (1 : ℝ)) (b t) ≤ (1 / ε) * dist (b t) b_star := fun t ↦ by
    by_cases ht : b t ∈ S
    · rw [Set.indicator_of_mem ht, one_div, ← div_eq_inv_mul, le_div_iff₀ hε, one_mul]
      exact ht
    · rw [Set.indicator_of_notMem ht]
      exact mul_nonneg (one_div_nonneg.mpr hε.le) dist_nonneg
  calc
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, S.indicator (fun _ ↦ (1 : ℝ)) (b t)
      ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / ε) * dist (b t) b_star :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hpt t) (by positivity)
    _ = (1 / ε) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, dist (b t) b_star) := by
        rw [← Finset.mul_sum]; ring

/-- Under `HasNoSwapRegret` in a generic market, the Cesàro average `(1 / T) ∑_{t < T} f (b t)`
converges to `f (uniqueEquilibriumBid M hGen)` for every continuous observable `f` on
`effectiveBidProfileSet M` (weak convergence of empirical distributions to Dirac mass at `b^*`).
-/
theorem tendsto_cesaro_continuousOn_of_hasNoSwapRegret {M : LinearFisherMarket B G} [DecidableEq B]
    (hGen : IsGeneric M) {b : ℕ → B → G → ℝ} (hNSR : HasNoSwapRegret M b)
    {f : (B → G → ℝ) → ℝ} (hf : ContinuousOn f (effectiveBidProfileSet M)) :
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f (b t)) atTop
      (𝓝 (f (uniqueEquilibriumBid M hGen))) := by
  let b_star := uniqueEquilibriumBid M hGen
  have hb_mem := (hasNoSwapRegret_iff.mp hNSR).1
  have hbs_eff : b_star ∈ effectiveBidProfileSet M :=
    (uniqueEquilibriumBid_isMarketEquilibriumBid hGen).mem_effectiveBidProfileSet.1
  obtain ⟨y₀, _, hy₀_max⟩ := (isCompact_effectiveBidProfileSet M).exists_isMaxOn
    (effectiveBidProfileSet_nonempty M)
    ((continuous_norm.comp_continuousOn (hf.sub continuousOn_const)))
  let C : ℝ := max |f y₀ - f b_star| 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_bound : ∀ x ∈ effectiveBidProfileSet M, |f x - f b_star| ≤ C := fun x hx ↦ by
    have hle := isMaxOn_iff.mp hy₀_max x hx
    dsimp only [Function.comp_def, Pi.sub_apply, Real.norm_eq_abs] at hle
    exact hle.trans (le_max_left _ _)
  have havg := tendsto_avg_dist_uniqueEquilibriumBid_of_hasNoSwapRegret hGen hNSR
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf b_star hbs_eff) (ε / 2)
    (half_pos hε)
  let K : ℝ := C / δ
  have hK_pos : 0 < K := div_pos hC_pos hδ_pos
  have hpt : ∀ x ∈ effectiveBidProfileSet M, |f x - f b_star| ≤ ε / 2 + K * dist x b_star :=
    fun x hx ↦ by
      by_cases hlt : dist x b_star < δ
      · have hfx := hδ hx hlt
        rw [Real.dist_eq] at hfx
        linarith [mul_nonneg hK_pos.le (dist_nonneg (x := x) (y := b_star))]
      · have hmul : C ≤ K * dist x b_star := by
          dsimp only [K]; rw [div_mul_comm]
          exact le_mul_of_one_le_left hC_pos.le ((one_le_div hδ_pos).mpr (not_lt.mp hlt))
        linarith [hC_bound x hx]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp havg ((ε / 2) / K) (div_pos (half_pos hε) hK_pos)
  refine ⟨max N₀ 1, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_right N₀ 1) hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, f (b t)) - f b_star =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (b t) - f b_star) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hT_pos.ne']
  have habs_le : |(1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (b t) - f b_star)| ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |f (b t) - f b_star| := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (T : ℝ))]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  have hsum_le : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |f (b t) - f b_star| ≤
      ε / 2 + K * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, dist (b t) b_star) := by
    calc
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |f (b t) - f b_star|
        ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (ε / 2 + K * dist (b t) b_star) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t _ ↦ hpt (b t) (hb_mem t)) (by positivity)
      _ = ε / 2 + K * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, dist (b t) b_star) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          field_simp [hT_pos.ne']
  have havg_lt := hN₀ T (le_trans (le_max_left N₀ 1) hT)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))] at havg_lt
  have hK_lt : K * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, dist (b t) b_star) < ε / 2 :=
    (mul_lt_mul_of_pos_left havg_lt hK_pos).trans_eq (mul_div_cancel₀ _ hK_pos.ne')
  rw [Real.dist_eq, hrew]; linarith

/-- Correlated equilibrium of the associated game $\tilde{G}$ on the full simplex
`bidProfileSet M`. -/
def IsAssocCorrelatedEquilibriumBidSet (M : LinearFisherMarket B G) [DecidableEq B]
    (μ : MeasureTheory.ProbabilityMeasure (bidProfileSet M)) : Prop :=
  ∀ (i : B) (φ : bidSet M i → bidSet M i), Measurable φ →
    ∫ b : bidProfileSet M, associatedUtility M
        (Function.update b.1 i (φ ⟨b.1 i, mem_bidProfileSet_iff.mp b.2 i⟩).1) i
        ∂(μ : MeasureTheory.Measure (bidProfileSet M)) ≤
      ∫ b : bidProfileSet M, associatedUtility M b.1 i
        ∂(μ : MeasureTheory.Measure (bidProfileSet M))

theorem isAssocCorrelatedEquilibriumBidSet_def (M : LinearFisherMarket B G) [DecidableEq B]
    (μ : MeasureTheory.ProbabilityMeasure (bidProfileSet M)) :
    IsAssocCorrelatedEquilibriumBidSet M μ =
      (∀ (i : B) (φ : bidSet M i → bidSet M i), Measurable φ →
        ∫ b : bidProfileSet M, associatedUtility M
            (Function.update b.1 i (φ ⟨b.1 i, mem_bidProfileSet_iff.mp b.2 i⟩).1) i
            ∂(μ : MeasureTheory.Measure (bidProfileSet M)) ≤
          ∫ b : bidProfileSet M, associatedUtility M b.1 i
            ∂(μ : MeasureTheory.Measure (bidProfileSet M))) := by rfl

@[grind =]
theorem isAssocCorrelatedEquilibriumBidSet_iff {M : LinearFisherMarket B G} [DecidableEq B]
    {μ : MeasureTheory.ProbabilityMeasure (bidProfileSet M)} :
    IsAssocCorrelatedEquilibriumBidSet M μ ↔
      ∀ (i : B) (φ : bidSet M i → bidSet M i), Measurable φ →
        ∫ b : bidProfileSet M, associatedUtility M
            (Function.update b.1 i (φ ⟨b.1 i, mem_bidProfileSet_iff.mp b.2 i⟩).1) i
            ∂(μ : MeasureTheory.Measure (bidProfileSet M)) ≤
          ∫ b : bidProfileSet M, associatedUtility M b.1 i
            ∂(μ : MeasureTheory.Measure (bidProfileSet M)) := by
  rw [isAssocCorrelatedEquilibriumBidSet_def]

private def bidProfileToEff (M : LinearFisherMarket B G) (hpos : ∀ i j, 0 < M.val i j)
    (b : bidProfileSet M) : effectiveBidProfileSet M :=
  ⟨b.1, mem_effectiveBidProfileSet_iff.mpr fun i ↦
    (effectiveBidSet_eq_bidSet_of_pos M hpos i).symm ▸ mem_bidProfileSet_iff.mp b.2 i⟩

private lemma isAssocCorrelatedEquilibrium_map_of_pos_val {M : LinearFisherMarket B G}
    [DecidableEq B] (hpos : ∀ i j, 0 < M.val i j)
    {μ : MeasureTheory.ProbabilityMeasure (bidProfileSet M)}
    (hCE : IsAssocCorrelatedEquilibriumBidSet M μ) :
    IsAssocCorrelatedEquilibrium M (μ.map (bidProfileToEff M hpos)) := by
  have hcont_map : Continuous (bidProfileToEff M hpos) := continuous_subtype_val.subtype_mk _
  rw [isAssocCorrelatedEquilibrium_iff]; intro i ψ hψ
  let toEff : bidSet M i → effectiveBidSet M i := fun x ↦
    ⟨x.1, (effectiveBidSet_eq_bidSet_of_pos M hpos i).symm ▸ x.2⟩
  let toBid : effectiveBidSet M i → bidSet M i := fun x ↦
    ⟨x.1, effectiveBidSet_subset_bidSet M i x.2⟩
  let φ : bidSet M i → bidSet M i := toBid ∘ ψ ∘ toEff
  have htoEff_meas : Measurable toEff := (continuous_subtype_val.subtype_mk _).measurable
  have htoBid_meas : Measurable toBid := (continuous_subtype_val.subtype_mk _).measurable
  have hφ_meas : Measurable φ := htoBid_meas.comp (hψ.comp htoEff_meas)
  have hle := (isAssocCorrelatedEquilibriumBidSet_iff.mp hCE) i φ hφ_meas
  have hcomp_eff : CompactSpace (effectiveBidProfileSet M) :=
    isCompact_iff_compactSpace.mp (isCompact_effectiveBidProfileSet M)
  let f₁ : effectiveBidProfileSet M → ℝ := fun b ↦ associatedUtility M
    (Function.update b.1 i (ψ ⟨b.1 i, mem_effectiveBidProfileSet_iff.mp b.2 i⟩).1) i
  let f₂ : effectiveBidProfileSet M → ℝ := fun b ↦ associatedUtility M b.1 i
  have hf₁_meas : Measurable f₁ := by
    have hupd : Measurable fun b : effectiveBidProfileSet M ↦
        Function.update b.1 i (ψ ⟨b.1 i, mem_effectiveBidProfileSet_iff.mp b.2 i⟩).1 := by
      rw [measurable_pi_iff]; intro k; simp_rw [Function.update_apply]; split_ifs
      · exact continuous_subtype_val.measurable.comp
          (hψ.comp (((continuous_apply i).comp continuous_subtype_val).subtype_mk _).measurable)
      · exact ((continuous_apply k).comp continuous_subtype_val).measurable
    exact (continuous_associatedUtility M i).measurable.comp hupd
  have hf₂_meas : Measurable f₂ :=
    (continuous_associatedUtility M i).measurable.comp continuous_subtype_val.measurable
  have hf₁_int : MeasureTheory.Integrable f₁ (μ.map (bidProfileToEff M hpos) :
      MeasureTheory.Measure (effectiveBidProfileSet M)) := by
    have hf₁_bdd : ∃ C : ℝ, ∀ b : effectiveBidProfileSet M, ‖f₁ b‖ ≤ C := by
      have hK_im := (isCompact_effectiveBidProfileSet M).image
        (continuous_associatedUtility M i)
      obtain ⟨C, hC⟩ := hK_im.isBounded.subset_closedBall 0
      refine ⟨C, fun b ↦ ?_⟩
      simpa [f₁, Real.norm_eq_abs] using Metric.mem_closedBall.mp (hC ⟨_,
        mem_effectiveBidProfileSet_iff.mpr fun k ↦ by
          by_cases hki : k = i
          · subst hki; rw [Function.update_self]; exact (ψ _).2
          · rw [Function.update_of_ne hki]; exact mem_effectiveBidProfileSet_iff.mp b.2 k, rfl⟩)
    obtain ⟨C, hC⟩ := hf₁_bdd
    exact MeasureTheory.Integrable.of_bound hf₁_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
  have hf₂_int : MeasureTheory.Integrable f₂ (μ.map (bidProfileToEff M hpos) :
      MeasureTheory.Measure (effectiveBidProfileSet M)) :=
    ((continuous_associatedUtility M i).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
    MeasureTheory.integral_map hcont_map.aemeasurable hf₁_int.aestronglyMeasurable,
    MeasureTheory.integral_map hcont_map.aemeasurable hf₂_int.aestronglyMeasurable]
  exact hle

/-- Full-simplex Neyman theorem under strictly positive valuations: every correlated equilibrium
`μ` of $\tilde{G}$ on `bidProfileSet M` gives probability `1` to market equilibrium bid profiles.
-/
theorem measure_isMarketEquilibriumBid_eq_one_of_isAssocCorrelatedEquilibriumBidSet_of_pos_val
    {M : LinearFisherMarket B G} [DecidableEq B] (hpos : ∀ i j, 0 < M.val i j)
    {μ : MeasureTheory.ProbabilityMeasure (bidProfileSet M)}
    (hCE : IsAssocCorrelatedEquilibriumBidSet M μ) :
    (μ : MeasureTheory.Measure (bidProfileSet M))
      {b : bidProfileSet M | IsMarketEquilibriumBid M b.1} = 1 := by
  let f := bidProfileToEff M hpos
  have hf_cont : Continuous f := continuous_subtype_val.subtype_mk _
  have h1 := measure_isMarketEquilibriumBid_eq_one_of_isAssocCorrelatedEquilibrium
    (isAssocCorrelatedEquilibrium_map_of_pos_val hpos hCE)
  have hmeas_set : MeasurableSet {b : effectiveBidProfileSet M | IsMarketEquilibriumBid M b.1} := by
    have hcl : IsClosed {b : effectiveBidProfileSet M | IsMarketEquilibriumBid M b.1} := by
      have heq : {b : effectiveBidProfileSet M | IsMarketEquilibriumBid M b.1} =
          Subtype.val ⁻¹' {b | IsMarketEquilibriumBid M b} := rfl
      exact heq ▸ (isCompact_setOf_isMarketEquilibriumBid M).isClosed.preimage
        continuous_subtype_val
    exact hcl.measurableSet
  rw [MeasureTheory.ProbabilityMeasure.toMeasure_map,
    MeasureTheory.Measure.map_apply hf_cont.measurable hmeas_set] at h1
  exact h1

/-- In a generic market with strictly positive valuations, the Dirac measure at
`uniqueEquilibriumBid M hGen` is the unique correlated equilibrium on `bidProfileSet M`. -/
theorem existsUnique_isAssocCorrelatedEquilibriumBidSet_of_isGeneric_of_pos_val
    {M : LinearFisherMarket B G} [DecidableEq B] (hGen : IsGeneric M)
    (hpos : ∀ i j, 0 < M.val i j) :
    ∃! μ : MeasureTheory.ProbabilityMeasure (bidProfileSet M),
      IsAssocCorrelatedEquilibriumBidSet M μ := by
  have hME := uniqueEquilibriumBid_isMarketEquilibriumBid hGen
  let x_star : bidProfileSet M := ⟨uniqueEquilibriumBid M hGen, hME.1⟩
  let δ_star := (MeasureTheory.Measure.dirac x_star).toProbabilityMeasure
  refine ⟨δ_star, ?_, fun μ hCE ↦ ?_⟩
  · change IsAssocCorrelatedEquilibriumBidSet M δ_star
    rw [isAssocCorrelatedEquilibriumBidSet_iff]; intro i φ _
    rw [MeasureTheory.Measure.coe_toProbabilityMeasure, MeasureTheory.integral_dirac,
      MeasureTheory.integral_dirac]
    have hne := (isNashEquilibriumOn_associatedGame_iff_isMarketEquilibriumBid M).mpr hME
    exact hne.2 i _ ((effectiveBidSet_eq_bidSet_of_pos M hpos i).symm ▸
      (φ ⟨x_star.1 i, mem_bidProfileSet_iff.mp hME.1 i⟩).2)
  · have hprob1 :=
      measure_isMarketEquilibriumBid_eq_one_of_isAssocCorrelatedEquilibriumBidSet_of_pos_val hpos
        hCE
    have hset_singleton : {b : bidProfileSet M | IsMarketEquilibriumBid M b.1} = {x_star} := by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_uniqueEquilibriumBid_iff hGen,
        Subtype.ext_iff, x_star]
    rw [hset_singleton] at hprob1
    have hcompl0 : (μ : MeasureTheory.Measure (bidProfileSet M)) {x_star}ᶜ = 0 :=
      (MeasureTheory.prob_compl_eq_zero_iff (measurableSet_singleton x_star)).mpr hprob1
    refine MeasureTheory.ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq μ δ_star fun s hs ↦ ?_
    rw [MeasureTheory.Measure.coe_toProbabilityMeasure,
      MeasureTheory.Measure.dirac_apply' x_star hs]
    by_cases hxs : x_star ∈ s
    · rw [Set.indicator_of_mem hxs, Pi.one_apply]
      exact le_antisymm MeasureTheory.prob_le_one
        (hprob1 ▸ MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr hxs))
    · rw [Set.indicator_of_notMem hxs]
      exact nonpos_iff_eq_zero.mp (hcompl0 ▸ MeasureTheory.measure_mono
        fun y hy hys ↦ hxs (Set.mem_singleton_iff.mp hys ▸ hy))

/-- Continuous-swap no-swap regret property on the full feasible simplex `bidProfileSet M`. -/
def HasNoSwapRegretBidSet (M : LinearFisherMarket B G) [DecidableEq B] (b : ℕ → B → G → ℝ) :
    Prop :=
  (∀ t, b t ∈ bidProfileSet M) ∧ ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)),
    ContinuousOn φ (bidSet M i) → Set.MapsTo φ (bidSet M i) (bidSet M i) →
    ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop,
      (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
        (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
          associatedUtility M (b t) i)) ≤ ε

theorem hasNoSwapRegretBidSet_def (M : LinearFisherMarket B G) [DecidableEq B]
    (b : ℕ → B → G → ℝ) :
    HasNoSwapRegretBidSet M b = ((∀ t, b t ∈ bidProfileSet M) ∧
      ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)), ContinuousOn φ (bidSet M i) →
        Set.MapsTo φ (bidSet M i) (bidSet M i) → ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop,
          (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
            (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
              associatedUtility M (b t) i)) ≤ ε) := by rfl

@[grind =]
theorem hasNoSwapRegretBidSet_iff {M : LinearFisherMarket B G} [DecidableEq B]
    {b : ℕ → B → G → ℝ} :
    HasNoSwapRegretBidSet M b ↔ (∀ t, b t ∈ bidProfileSet M) ∧
      ∀ (i : B) (φ : (G → ℝ) → (G → ℝ)), ContinuousOn φ (bidSet M i) →
        Set.MapsTo φ (bidSet M i) (bidSet M i) → ∀ ε > 0, ∀ᶠ T : ℕ in Filter.atTop,
          (1 / (T : ℝ)) * (∑ t ∈ Finset.range T,
            (associatedUtility M (Function.update (b t) i (φ (b t i))) i -
              associatedUtility M (b t) i)) ≤ ε := by rw [hasNoSwapRegretBidSet_def]

/-- Under strictly positive valuations `∀ i j, 0 < M.val i j`, `HasNoSwapRegretBidSet` is
equivalent to `HasNoSwapRegret`. -/
theorem hasNoSwapRegretBidSet_iff_hasNoSwapRegret_of_pos_val {M : LinearFisherMarket B G}
    [DecidableEq B] (hpos : ∀ i j, 0 < M.val i j) (b : ℕ → B → G → ℝ) :
    HasNoSwapRegretBidSet M b ↔ HasNoSwapRegret M b := by
  have heq : effectiveBidProfileSet M = bidProfileSet M := by
    ext x; simp [effectiveBidSet_eq_bidSet_of_pos M hpos]
  simp_rw [hasNoSwapRegretBidSet_iff, hasNoSwapRegret_iff, ← heq,
    effectiveBidSet_eq_bidSet_of_pos M hpos]

/-- Full-simplex Cesàro convergence under `HasNoSwapRegretBidSet` for generic markets with
strictly positive valuations. -/
theorem tendsto_cesaro_uniqueEquilibriumBid_of_hasNoSwapRegretBidSet_of_pos_val
    {M : LinearFisherMarket B G} [DecidableEq B] (hGen : IsGeneric M)
    (hpos : ∀ i j, 0 < M.val i j) {b : ℕ → B → G → ℝ} (hNSR : HasNoSwapRegretBidSet M b) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, b t) atTop
      (𝓝 (uniqueEquilibriumBid M hGen)) :=
  tendsto_cesaro_uniqueEquilibriumBid_of_hasNoSwapRegret hGen
    ((hasNoSwapRegretBidSet_iff_hasNoSwapRegret_of_pos_val hpos b).mp hNSR)

/-- Full-simplex empirical $L^1$ concentration under `HasNoSwapRegretBidSet` for generic markets
with strictly positive valuations. -/
theorem tendsto_avg_dist_uniqueEquilibriumBid_of_hasNoSwapRegretBidSet_of_pos_val
    {M : LinearFisherMarket B G} [DecidableEq B] (hGen : IsGeneric M)
    (hpos : ∀ i j, 0 < M.val i j) {b : ℕ → B → G → ℝ} (hNSR : HasNoSwapRegretBidSet M b) :
    Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, dist (b t) (uniqueEquilibriumBid M hGen))
      atTop (nhds 0) :=
  tendsto_avg_dist_uniqueEquilibriumBid_of_hasNoSwapRegret hGen
    ((hasNoSwapRegretBidSet_iff_hasNoSwapRegret_of_pos_val hpos b).mp hNSR)

end CorollaryTwoExtensions

end Papers.arxiv_2307_04108
