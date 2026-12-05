module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Siyao Li and Giuseppe Caire,
"On the State Estimation Error of \"Beam-Pointing\" Channels: The Binary Case",
arXiv:2305.00544 (v1), https://arxiv.org/abs/2305.00544.
Original paper copyright (c) 2023 Siyao Li and Giuseppe Caire, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2305_00544.Converse

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Randomized Uniform-Subset Adaptive Halving Strategy, State Symmetry, and Remark 1

Randomized uniform-subset adaptive halving strategy from Section III-B (Algorithm 1 of Li and
Caire, 2022), its peak-cost feasibility and exact minimum-distortion achievability, its
conditional output state-symmetry identity across all one-hot states, and causal strategy
realizability for the non-uniqueness interval in Remark 1 ($L = 1$).

## Main declarations

- `Papers.«arxiv-2305.00544».uniformSubsetPMF`,
  `Papers.«arxiv-2305.00544».uniformAdaptiveStep`: uniform distribution over `k`-subsets of a
  surviving candidate beam set and the induced single-step binary input distribution.
- `Papers.«arxiv-2305.00544».histCandidateBeams`,
  `Papers.«arxiv-2305.00544».uniformAdaptiveBeamStrategy`: causal feedback strategy selecting a
  uniform subset of size $\min(\lfloor |\mathcal{B}_{y^j}| / 2 \rfloor, K)$ from the surviving
  candidate set at each channel use `j`.
- `Papers.«arxiv-2305.00544».withinPeakCost_uniformAdaptiveBeamStrategy`,
  `Papers.«arxiv-2305.00544».withinRealPeakCost_uniformAdaptiveBeamStrategy`,
  `Papers.«arxiv-2305.00544».strategyDistortion_uniformAdaptiveBeamStrategy`: peak-cost
  feasibility and exact achievability of `peakDistortionFormula M L (K : ℝ)`.
- `Papers.«arxiv-2305.00544».condOutputProb_uniformAdaptiveBeamStrategy_eq`: Section III-B
  state-symmetry identity
  $P_{Y^L \mid \underline{S}}(y^L \mid \underline{s}) =
  P_{Y^L \mid \underline{S}}(y^L \mid \underline{s}')$.
- `Papers.«arxiv-2305.00544».remark1_realizable_optimal_strategy`: causal strategy realizability
  for every $c \in [1, \min(\lfloor B \rfloor, M - 1)]$ when $L = 1$, $M > 1$, and $B \ge 1$.

## Source correspondence

Corresponds to Section III-A (Remark 1, lines 502–505) and Section III-B (lines 521–527,
Algorithm 1 of `[Li2022OnTC]`, and the state-symmetry identity on line 527) of
`ITW2023SL_v3.tex` (`arXiv:2305.00544v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00544

open scoped BigOperators ENNReal

/-! ### Helper Sequence Combinators and Integer Halving Recurrence -/

private def vecCons {β : Type*} {n : ℕ} (head : β) (tail : Fin n → β) : Fin (n + 1) → β :=
  Fin.cons (α := fun _ ↦ β) head tail

@[simp]
private lemma vecCons_zero {β : Type*} {n : ℕ} (head : β) (tail : Fin n → β) :
    vecCons head tail 0 = head :=
  Fin.cons_zero (α := fun _ ↦ β) head tail

@[simp]
private lemma vecCons_succ {β : Type*} {n : ℕ} (head : β) (tail : Fin n → β) (i : Fin n) :
    vecCons head tail i.succ = tail i :=
  Fin.cons_succ (α := fun _ ↦ β) head tail i

private def finConsEquiv (β : Type*) (n : ℕ) : β × (Fin n → β) ≃ (Fin (n + 1) → β) where
  toFun p := vecCons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := Prod.ext (vecCons_zero p.1 p.2) (funext fun i ↦ vecCons_succ p.1 p.2 i)
  right_inv f := Fin.cons_self_tail (α := fun _ ↦ β) f

private lemma sum_fin_succ_eq_cons {β : Type*} [Fintype β] (n : ℕ)
    (g : (Fin (n + 1) → β) → ℝ) :
    (∑ f : Fin (n + 1) → β, g f) =
      ∑ xHead : β, ∑ xTail : Fin n → β, g (vecCons xHead xTail) := by
  rw [← (finConsEquiv β n).sum_comp, Fintype.sum_prod_type]
  rfl

private def capNat (K L : ℕ) : ℕ :=
  ∑ r ∈ Finset.range L, min K (2 ^ r)

private lemma capNat_succ (K L : ℕ) :
    capNat K (L + 1) = capNat K L + min K (2 ^ L) :=
  Finset.sum_range_succ _ L

private lemma capNat_cast (K L : ℕ) :
    (capNat K L : ℝ) = ∑ r ∈ Finset.range L, min (K : ℝ) ((2 : ℝ) ^ r) := by
  simp only [capNat, Nat.cast_sum, Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat]

private lemma capNat_add_one_eq_pow_of_le (K : ℕ) :
    ∀ L : ℕ, 2 ^ L ≤ K → capNat K L + 1 = 2 ^ L
  | 0, _ => by simp [capNat]
  | L + 1, hK => by
    have hK' : 2 ^ L ≤ K :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)) hK
    have ih := capNat_add_one_eq_pow_of_le K L hK'
    rw [capNat_succ, Nat.min_eq_right hK', pow_succ']
    omega

private lemma min_le_capNat_add_one (K : ℕ) :
    ∀ L : ℕ, min K (2 ^ L) ≤ capNat K L + 1
  | 0 => by
    simp only [pow_zero, capNat, Finset.range_zero, Finset.sum_empty, zero_add]
    exact Nat.min_le_right K 1
  | L + 1 => by
    by_cases hK : K ≤ 2 ^ L
    · have h1 : min K (2 ^ (L + 1)) ≤ K := Nat.min_le_left _ _
      have h2 : K ≤ capNat K L + 1 := by
        simpa [Nat.min_eq_left hK] using min_le_capNat_add_one K L
      have h3 : capNat K L ≤ capNat K (L + 1) := by
        rw [capNat_succ]
        exact Nat.le_add_right _ _
      omega
    · push Not at hK
      have hcap := capNat_add_one_eq_pow_of_le K L (le_of_lt hK)
      have hminL : min K (2 ^ L) = 2 ^ L := Nat.min_eq_right (le_of_lt hK)
      have h1 : min K (2 ^ (L + 1)) ≤ 2 ^ (L + 1) := Nat.min_le_right _ _
      rw [pow_succ'] at h1
      rw [capNat_succ]
      omega

private lemma nat_halving_excess_eq (m K L : ℕ) :
    (min K (m / 2) - 1 - capNat K L) + (m - min K (m / 2) - 1 - capNat K L) =
      m - 1 - capNat K (L + 1) := by
  rw [capNat_succ]
  set T := capNat K L
  set a := min K (m / 2)
  have ha1 : K ≤ m / 2 → a = K := Nat.min_eq_left
  have ha2 : m / 2 ≤ K → a = m / 2 := Nat.min_eq_right
  by_cases hK : K ≤ 2 ^ L
  · have huT : K ≤ T + 1 := by
      simpa [Nat.min_eq_left hK] using min_le_capNat_add_one K L
    rw [Nat.min_eq_left hK]
    omega
  · push Not at hK
    have hcap : T + 1 = 2 ^ L := capNat_add_one_eq_pow_of_le K L (le_of_lt hK)
    rw [Nat.min_eq_right (le_of_lt hK)]
    omega

private lemma max_zero_sub_one_sub_eq (n T : ℕ) :
    max (0 : ℝ) ((n : ℝ) - 1 - (T : ℝ)) = ((n - 1 - T : ℕ) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hle : ((0 : ℕ) : ℝ) - 1 - (T : ℝ) ≤ 0 := by
      simp only [CharP.cast_eq_zero, zero_sub]
      linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    rw [max_eq_left hle]
    simp
  · have hcast : (n : ℝ) - 1 - (T : ℝ) = ((n - 1 : ℕ) : ℝ) - (T : ℝ) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn), Nat.cast_one]
    rw [hcast]
    rcases le_total T (n - 1) with hTn | hnT
    · rw [Nat.cast_sub hTn, max_eq_right (sub_nonneg.mpr (by exact_mod_cast hTn))]
    · rw [Nat.sub_eq_zero_of_le hnT, Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (by exact_mod_cast hnT))]

private lemma real_halving_excess_eq (m K L : ℕ) :
    max 0 (((min K (m / 2) : ℕ) : ℝ) - 1 -
      ∑ r ∈ Finset.range L, min (K : ℝ) ((2 : ℝ) ^ r)) +
    max 0 (((m - min K (m / 2) : ℕ) : ℝ) - 1 -
      ∑ r ∈ Finset.range L, min (K : ℝ) ((2 : ℝ) ^ r)) =
    max 0 ((m : ℝ) - 1 -
      ∑ r ∈ Finset.range (L + 1), min (K : ℝ) ((2 : ℝ) ^ r)) := by
  simp_rw [← capNat_cast]
  rw [max_zero_sub_one_sub_eq (min K (m / 2)) (capNat K L),
    max_zero_sub_one_sub_eq (m - min K (m / 2)) (capNat K L),
    max_zero_sub_one_sub_eq m (capNat K (L + 1))]
  exact_mod_cast nat_halving_excess_eq m K L

/-! ### Uniform-Subset Adaptive Halving Strategy -/

/-- Uniform probability distribution over the `k`-element subsets `S.powersetCard k` of a
finite beam set `S : Finset (Fin M)` when `k ≤ S.card`. -/
@[expose] def uniformSubsetPMF {M : ℕ} (S : Finset (Fin M)) (k : ℕ) (hk : k ≤ S.card) :
    PMF (Finset (Fin M)) :=
  PMF.ofFintype
    (fun A : Finset (Fin M) ↦
      if A ∈ S.powersetCard k then ((S.card.choose k : ℝ≥0∞))⁻¹ else 0)
    (by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_powersetCard,
        nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
        (ENNReal.natCast_ne_top _))

/-- Pointwise evaluation of `uniformSubsetPMF`. -/
@[simp, grind =]
theorem uniformSubsetPMF_apply {M : ℕ} (S : Finset (Fin M)) (k : ℕ) (hk : k ≤ S.card)
    (A : Finset (Fin M)) :
    uniformSubsetPMF S k hk A =
      if A ∈ S.powersetCard k then ((S.card.choose k : ℝ≥0∞))⁻¹ else 0 := rfl

/-- Support characterization for `uniformSubsetPMF`: `A` lies in the support iff
`A ∈ S.powersetCard k`. -/
@[grind =]
theorem mem_support_uniformSubsetPMF {M : ℕ} (S : Finset (Fin M)) (k : ℕ) (hk : k ≤ S.card)
    (A : Finset (Fin M)) :
    A ∈ (uniformSubsetPMF S k hk).support ↔ A ∈ S.powersetCard k := by
  rw [PMF.mem_support_iff, uniformSubsetPMF_apply]
  split_ifs with hA
  · exact iff_of_true (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hA
  · exact iff_of_false (by simp) hA

/-- Single-step randomized input distribution selecting a uniform subset of size
`min K (S.card / 2)` from the surviving candidate set `S` and transmitting its indicator
vector. -/
@[expose] def uniformAdaptiveStep {M : ℕ} (K : ℕ) (S : Finset (Fin M)) : PMF (InputVec M) :=
  (uniformSubsetPMF S (min K (S.card / 2))
    (le_trans (Nat.min_le_right _ _) (Nat.div_le_self _ 2))).map indicatorInput

private lemma indicatorInput_injective {M : ℕ} : Function.Injective (@indicatorInput M) := by
  intro A B h
  rw [← activeBeams_indicatorInput A, ← activeBeams_indicatorInput B, h]

private lemma activeBeams_injective {M : ℕ} : Function.Injective (@activeBeams M) := by
  intro x y h
  funext m
  have hm : m ∈ activeBeams x ↔ m ∈ activeBeams y := by rw [h]
  rw [mem_activeBeams, mem_activeBeams] at hm
  rcases Fin.exists_fin_two.mp ⟨x m, rfl⟩ with hx | hx <;>
    rcases Fin.exists_fin_two.mp ⟨y m, rfl⟩ with hy | hy
  · rw [hx, hy]
  · exfalso; exact absurd (hm.mpr hy) (by simp [hx])
  · exfalso; exact absurd (hm.mp hx) (by simp [hy])
  · rw [hx, hy]

private lemma indicatorInput_activeBeams {M : ℕ} (x : InputVec M) :
    indicatorInput (activeBeams x) = x :=
  activeBeams_injective (activeBeams_indicatorInput (activeBeams x))

private lemma uniformAdaptiveStep_apply {M : ℕ} (K : ℕ) (S : Finset (Fin M))
    (x : InputVec M) :
    uniformAdaptiveStep K S x =
      uniformSubsetPMF S (min K (S.card / 2))
        (le_trans (Nat.min_le_right _ _) (Nat.div_le_self _ 2)) (activeBeams x) := by
  conv_lhs => rw [← indicatorInput_activeBeams x]
  rw [uniformAdaptiveStep, PMF.map_apply, tsum_eq_single (activeBeams x)]
  · simp only [↓reduceIte]
  · intro B hB
    have hne : indicatorInput (activeBeams x) ≠ indicatorInput B :=
      fun h ↦ hB (indicatorInput_injective h).symm
    simp only [hne, ↓reduceIte]

private lemma mem_support_uniformAdaptiveStep_iff {M : ℕ} (K : ℕ) (S : Finset (Fin M))
    (x : InputVec M) :
    x ∈ (uniformAdaptiveStep K S).support ↔
      activeBeams x ∈ S.powersetCard (min K (S.card / 2)) := by
  rw [PMF.mem_support_iff, uniformAdaptiveStep_apply, ← PMF.mem_support_iff,
    mem_support_uniformSubsetPMF]

/-- Surviving candidate beam set $\mathcal{B}_{y^j}(\underline{x}^j)$ reconstructed from
causal history `(xPrev, yPrev)` of length `j`. -/
@[expose] def histCandidateBeams {M j : ℕ} (xPrev : Fin j → InputVec M)
    (yPrev : Fin j → Fin 2) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ ∀ r : Fin j, (xPrev r) m = yPrev r

/-- Membership characterization for `histCandidateBeams`. -/
@[simp, grind =]
theorem mem_histCandidateBeams {M j : ℕ} (xPrev : Fin j → InputVec M)
    (yPrev : Fin j → Fin 2) (m : Fin M) :
    m ∈ histCandidateBeams xPrev yPrev ↔ ∀ r : Fin j, (xPrev r) m = yPrev r := by
  simp [histCandidateBeams]

/-- Randomized uniform-subset adaptive halving causal feedback strategy from Section III-B
(Algorithm 1 of Li and Caire, 2022), choosing a uniform subset of size
$\min(\lfloor |\mathcal{B}_{y^j}| / 2 \rfloor, K)$ from the surviving candidate set at each
channel use `j`. -/
@[expose] def uniformAdaptiveBeamStrategy (M L K : ℕ) : CausalStrategy M L :=
  fun _ xPrev yPrev ↦ uniformAdaptiveStep K (histCandidateBeams xPrev yPrev)

/-- `uniformAdaptiveBeamStrategy M L K` satisfies the integer peak cost constraint
`WithinPeakCost` with budget `K`. -/
theorem withinPeakCost_uniformAdaptiveBeamStrategy (M L K : ℕ) :
    WithinPeakCost (uniformAdaptiveBeamStrategy M L K) K := by
  rw [withinPeakCost_def]
  intro j xPrev yPrev x hx
  rw [uniformAdaptiveBeamStrategy, mem_support_uniformAdaptiveStep_iff,
    Finset.mem_powersetCard] at hx
  rw [← card_activeBeams, hx.2]
  exact Nat.min_le_left _ _

/-- `uniformAdaptiveBeamStrategy M L ⌊B⌋₊` satisfies the real peak cost constraint
`WithinRealPeakCost` for any `0 ≤ B`. -/
theorem withinRealPeakCost_uniformAdaptiveBeamStrategy (M L : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    WithinRealPeakCost (uniformAdaptiveBeamStrategy M L ⌊B⌋₊) B :=
  (withinRealPeakCost_iff_natFloor _ hB).mpr (withinPeakCost_uniformAdaptiveBeamStrategy M L ⌊B⌋₊)

private def uniformAdaptiveFrom (M K : ℕ) (S₀ : Finset (Fin M)) (L : ℕ) :
    CausalStrategy M L :=
  fun _ xPrev yPrev ↦
    uniformAdaptiveStep K (S₀.filter fun m ↦ ∀ r : Fin _, (xPrev r) m = yPrev r)

private lemma uniformAdaptiveFrom_univ_eq (M L K : ℕ) :
    uniformAdaptiveFrom M K Finset.univ L = uniformAdaptiveBeamStrategy M L K := by
  funext j xPrev yPrev
  simp [uniformAdaptiveFrom, uniformAdaptiveBeamStrategy, histCandidateBeams]

private def filterEq {M : ℕ} (S : Finset (Fin M)) (x : InputVec M) (y : Fin 2) :
    Finset (Fin M) :=
  S.filter fun m ↦ x m = y

private lemma causalCondProb_uniformAdaptiveFrom_cons {M K : ℕ} (S₀ : Finset (Fin M)) (L : ℕ)
    (x₀ : InputVec M) (xTail : Fin L → InputVec M)
    (y₀ : Fin 2) (yTail : Fin L → Fin 2) :
    causalCondProb (uniformAdaptiveFrom M K S₀ (L + 1))
        (vecCons x₀ xTail) (vecCons y₀ yTail) =
      (uniformAdaptiveStep K S₀ x₀).toReal *
        causalCondProb (uniformAdaptiveFrom M K (filterEq S₀ x₀ y₀) L) xTail yTail := by
  rw [causalCondProb_def, Fin.prod_univ_succ, causalCondProb_def]
  have hfilt0 :
      (S₀.filter fun m ↦
        ∀ r : Fin (0 : Fin (L + 1)).1,
          (vecCons x₀ xTail ⟨r.1, lt_trans r.2 (0 : Fin (L + 1)).2⟩) m =
            vecCons y₀ yTail ⟨r.1, lt_trans r.2 (0 : Fin (L + 1)).2⟩) = S₀ := by
    ext m
    simp
  dsimp only [uniformAdaptiveFrom]
  rw [hfilt0, vecCons_zero]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hfilt :
      (S₀.filter fun m ↦
        ∀ r : Fin j.succ.1,
          (vecCons x₀ xTail ⟨r.1, lt_trans r.2 j.succ.2⟩) m =
            vecCons y₀ yTail ⟨r.1, lt_trans r.2 j.succ.2⟩) =
      ((filterEq S₀ x₀ y₀).filter fun m ↦
        ∀ r : Fin j.1, (xTail ⟨r.1, lt_trans r.2 j.2⟩) m = yTail ⟨r.1, lt_trans r.2 j.2⟩) := by
    ext m
    simp only [filterEq, Finset.mem_filter]
    refine ⟨fun ⟨hmS, hall⟩ ↦ ⟨⟨hmS, hall ⟨0, Nat.zero_lt_succ j.1⟩⟩,
      fun r ↦ hall ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩⟩, ?_⟩
    rintro ⟨⟨hmS, h0⟩, htail⟩
    refine ⟨hmS, fun r ↦ ?_⟩
    rcases r with ⟨_ | r', hr'⟩
    · exact h0
    · exact htail ⟨r', Nat.lt_of_succ_lt_succ hr'⟩
  rw [hfilt, vecCons_succ]

private lemma filter_cons_eq {M L : ℕ} (S₀ : Finset (Fin M))
    (x₀ : InputVec M) (xTail : Fin L → InputVec M)
    (y₀ : Fin 2) (yTail : Fin L → Fin 2) :
    (S₀.filter fun m ↦ ∀ j : Fin (L + 1), (vecCons x₀ xTail j) m = vecCons y₀ yTail j) =
      ((filterEq S₀ x₀ y₀).filter fun m ↦ ∀ j : Fin L, (xTail j) m = yTail j) := by
  ext m
  simp only [filterEq, Finset.mem_filter]
  refine ⟨fun ⟨hmS, hall⟩ ↦ ⟨⟨hmS, by simpa using hall 0⟩, fun j ↦ by simpa using hall j.succ⟩, ?_⟩
  rintro ⟨⟨hmS, h0⟩, htail⟩
  exact ⟨hmS, Fin.cases (by simpa using h0) fun j ↦ by simpa using htail j⟩

private lemma sum_uniformAdaptiveFrom_excess (M K : ℕ) :
    ∀ (L : ℕ) (S₀ : Finset (Fin M)),
      (∑ xSeq : Fin L → InputVec M, ∑ ySeq : Fin L → Fin 2,
        causalCondProb (uniformAdaptiveFrom M K S₀ L) xSeq ySeq *
          max 0 (((S₀.filter fun m ↦ ∀ j : Fin L, (xSeq j) m = ySeq j).card : ℝ) - 1)) =
      max 0 ((S₀.card : ℝ) - 1 - ∑ r ∈ Finset.range L, min (K : ℝ) ((2 : ℝ) ^ r))
  | 0, S₀ => by
    rw [Fintype.sum_subsingleton _ Fin.elim0, Fintype.sum_subsingleton _ Fin.elim0]
    simp [causalCondProb_def]
  | L + 1, S₀ => by
    rw [sum_fin_succ_eq_cons L]
    simp_rw [sum_fin_succ_eq_cons L, causalCondProb_uniformAdaptiveFrom_cons, filter_cons_eq,
      mul_assoc, ← Finset.mul_sum]
    conv_lhs => enter [2, x₀]; rw [Finset.sum_comm]
    have hinner : ∀ (x₀ : InputVec M) (y₀ : Fin 2),
        (∑ xTail : Fin L → InputVec M, ∑ yTail : Fin L → Fin 2,
          causalCondProb (uniformAdaptiveFrom M K (filterEq S₀ x₀ y₀) L) xTail yTail *
            max 0 ((((filterEq S₀ x₀ y₀).filter fun m ↦
              ∀ j : Fin L, (xTail j) m = yTail j).card : ℝ) - 1)) =
        max 0 (((filterEq S₀ x₀ y₀).card : ℝ) - 1 -
          ∑ r ∈ Finset.range L, min (K : ℝ) ((2 : ℝ) ^ r)) :=
      fun x₀ y₀ ↦ sum_uniformAdaptiveFrom_excess M K L (filterEq S₀ x₀ y₀)
    simp_rw [hinner, Fin.sum_univ_two]
    have hfilt0 : ∀ x₀ : InputVec M, filterEq S₀ x₀ 0 = S₀ \ activeBeams x₀ := by
      intro x₀
      ext m
      simp only [filterEq, Finset.mem_filter, Finset.mem_sdiff, mem_activeBeams]
      rcases Fin.exists_fin_two.mp ⟨x₀ m, rfl⟩ with h0 | h1
      · simp [h0]
      · simp [h1]
    have hfilt1 : ∀ x₀ : InputVec M, filterEq S₀ x₀ 1 = S₀ ∩ activeBeams x₀ := by
      intro x₀
      ext m
      simp [filterEq, mem_activeBeams]
    simp_rw [hfilt0, hfilt1]
    have hterm : ∀ x₀ : InputVec M,
        (uniformAdaptiveStep K S₀ x₀).toReal *
          (max 0 (((S₀ \ activeBeams x₀).card : ℝ) - 1 -
              ∑ r ∈ Finset.range L, min (K : ℝ) ((2 : ℝ) ^ r)) +
           max 0 (((S₀ ∩ activeBeams x₀).card : ℝ) - 1 -
              ∑ r ∈ Finset.range L, min (K : ℝ) ((2 : ℝ) ^ r))) =
        (uniformAdaptiveStep K S₀ x₀).toReal *
          max 0 ((S₀.card : ℝ) - 1 -
            ∑ r ∈ Finset.range (L + 1), min (K : ℝ) ((2 : ℝ) ^ r)) := by
      intro x₀
      by_cases hx : x₀ ∈ (uniformAdaptiveStep K S₀).support
      · rw [mem_support_uniformAdaptiveStep_iff, Finset.mem_powersetCard] at hx
        obtain ⟨hsub, hcard⟩ := hx
        rw [Finset.card_sdiff_of_subset hsub, Finset.inter_eq_right.mpr hsub, hcard, add_comm,
          real_halving_excess_eq S₀.card K L]
      · rw [PMF.mem_support_iff, not_not] at hx
        simp [hx]
    simp_rw [hterm, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

/-- Exact single-block distortion achievability: for any `0 < M` and `L, K : ℕ`,
`strategyDistortion hM (uniformAdaptiveBeamStrategy M L K) = peakDistortionFormula M L (K : ℝ)`.
-/
theorem strategyDistortion_uniformAdaptiveBeamStrategy {M L K : ℕ} (hM : 0 < M) :
    strategyDistortion hM (uniformAdaptiveBeamStrategy M L K) =
      peakDistortionFormula M L (K : ℝ) := by
  rw [strategyDistortion_def, peakDistortionFormula_eq_closedForm M L (Nat.cast_nonneg K),
    ← uniformAdaptiveFrom_univ_eq]
  have hdiv :
      (∑ xSeq : Fin L → InputVec M, ∑ ySeq : Fin L → Fin 2,
        causalCondProb (uniformAdaptiveFrom M K Finset.univ L) xSeq ySeq *
          (2 * max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) / (M : ℝ))) =
      (2 / (M : ℝ)) *
        (∑ xSeq : Fin L → InputVec M, ∑ ySeq : Fin L → Fin 2,
          causalCondProb (uniformAdaptiveFrom M K Finset.univ L) xSeq ySeq *
            max 0 (((Finset.univ.filter fun m ↦ ∀ j : Fin L, (xSeq j) m = ySeq j).card : ℝ) -
              1)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun xSeq _ ↦ Finset.sum_congr rfl fun ySeq _ ↦ ?_
    change causalCondProb (uniformAdaptiveFrom M K Finset.univ L) xSeq ySeq *
        (2 * max 0 (((Finset.univ.filter fun m ↦ ∀ j : Fin L, (xSeq j) m = ySeq j).card : ℝ) -
          1) / (M : ℝ)) = _
    ring
  rw [hdiv, sum_uniformAdaptiveFrom_excess M K L Finset.univ, Finset.card_univ, Fintype.card_fin]

/-! ### Section III-B State-Symmetry Identity -/

private def permInput {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : InputVec M) : InputVec M :=
  fun m ↦ x (σ.symm m)

private def permInputEquiv {M : ℕ} (σ : Equiv.Perm (Fin M)) : InputVec M ≃ InputVec M where
  toFun := permInput σ
  invFun := permInput σ.symm
  left_inv x := by ext m; simp [permInput]
  right_inv x := by ext m; simp [permInput]

private def permInputSeqEquiv {M L : ℕ} (σ : Equiv.Perm (Fin M)) :
    (Fin L → InputVec M) ≃ (Fin L → InputVec M) :=
  Equiv.piCongrRight fun _ ↦ permInputEquiv σ

private lemma activeBeams_permInput {M : ℕ} (σ : Equiv.Perm (Fin M)) (x : InputVec M) :
    activeBeams (permInput σ x) = (activeBeams x).map σ.toEmbedding := by
  ext m
  simp only [mem_activeBeams, permInput, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun hx ↦ ⟨σ.symm m, hx, σ.apply_symm_apply m⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩
  simpa using ha

private lemma histCandidateBeams_permInput {M j : ℕ} (σ : Equiv.Perm (Fin M))
    (xPrev : Fin j → InputVec M) (yPrev : Fin j → Fin 2) :
    histCandidateBeams (fun r ↦ permInput σ (xPrev r)) yPrev =
      (histCandidateBeams xPrev yPrev).map σ.toEmbedding := by
  ext m
  simp only [mem_histCandidateBeams, permInput, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun h ↦ ⟨σ.symm m, h, σ.apply_symm_apply m⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩ r
  simpa using ha r

private lemma map_mem_powersetCard_map {M : ℕ} (σ : Equiv.Perm (Fin M))
    (S A : Finset (Fin M)) (k : ℕ) :
    A.map σ.toEmbedding ∈ (S.map σ.toEmbedding).powersetCard k ↔ A ∈ S.powersetCard k := by
  simp only [Finset.mem_powersetCard, Finset.card_map, and_congr_left_iff]
  intro _
  refine ⟨fun h a ha ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨a', ha', ha_eq⟩ := Finset.mem_map.mp (h (Finset.mem_map_of_mem _ ha))
    exact σ.injective ha_eq ▸ ha'
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hm
    exact Finset.mem_map_of_mem _ (h ha)

private lemma uniformAdaptiveStep_map_permInput {M : ℕ} (K : ℕ) (σ : Equiv.Perm (Fin M))
    (S : Finset (Fin M)) (x : InputVec M) :
    uniformAdaptiveStep K (S.map σ.toEmbedding) (permInput σ x) =
      uniformAdaptiveStep K S x := by
  rw [uniformAdaptiveStep_apply, uniformAdaptiveStep_apply, uniformSubsetPMF_apply,
    uniformSubsetPMF_apply]
  simp only [activeBeams_permInput, Finset.card_map, map_mem_powersetCard_map]

private lemma causalCondProb_uniformAdaptiveBeamStrategy_permInput {M L K : ℕ}
    (σ : Equiv.Perm (Fin M)) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    causalCondProb (uniformAdaptiveBeamStrategy M L K) (fun j ↦ permInput σ (xSeq j)) ySeq =
      causalCondProb (uniformAdaptiveBeamStrategy M L K) xSeq ySeq := by
  simp only [causalCondProb_def, uniformAdaptiveBeamStrategy]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [histCandidateBeams_permInput, uniformAdaptiveStep_map_permInput]

private lemma channelTransition_permInput {M : ℕ} (σ : Equiv.Perm (Fin M))
    (y : Fin 2) (x : InputVec M) (m : Fin M) :
    channelTransition y (permInput σ x) (oneHotStateEquivFin M (σ m)) =
      channelTransition y x (oneHotStateEquivFin M m) := by
  simp [channelTransition_def, permInput]

/-- **Section III-B State-Symmetry Identity** (line 527 of `ITW2023SL_v3.tex`): under the
randomized uniform-subset adaptive halving strategy `uniformAdaptiveBeamStrategy M L K`, the
conditional output distribution $P_{Y^L \mid \underline{S}}(y^L \mid \underline{s})$ is invariant
across all one-hot channel states $\underline{s}, \underline{s}' \in \mathcal{S}$. -/
theorem condOutputProb_uniformAdaptiveBeamStrategy_eq {M L K : ℕ}
    (s s' : OneHotState M) (ySeq : Fin L → Fin 2) :
    condOutputProb (uniformAdaptiveBeamStrategy M L K) s ySeq =
      condOutputProb (uniformAdaptiveBeamStrategy M L K) s' ySeq := by
  let m : Fin M := (oneHotStateEquivFin M).symm s
  let m' : Fin M := (oneHotStateEquivFin M).symm s'
  let σ : Equiv.Perm (Fin M) := Equiv.swap m m'
  have hs : oneHotStateEquivFin M m = s := (oneHotStateEquivFin M).right_inv s
  have hs' : oneHotStateEquivFin M (σ m) = s' := by
    rw [Equiv.swap_apply_left m m']
    exact (oneHotStateEquivFin M).right_inv s'
  rw [condOutputProb_def, condOutputProb_def]
  conv_lhs => rw [← hs]
  conv_rhs => rw [← hs', ← (permInputSeqEquiv σ).sum_comp]
  refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
  have happly : permInputSeqEquiv σ xSeq = fun j ↦ permInput σ (xSeq j) := rfl
  rw [happly, causalCondProb_uniformAdaptiveBeamStrategy_permInput]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (channelTransition_permInput σ (ySeq j) (xSeq j) m).symm

/-! ### Remark 1 Strategy Realizability ($L = 1$) -/

private def oneStepStrategy {M : ℕ} (p : PMF (InputVec M)) : CausalStrategy M 1 :=
  fun _ _ _ ↦ p

private lemma firstHitMass_oneStepStrategy {M : ℕ} (p : PMF (InputVec M)) :
    firstHitMass (oneStepStrategy p) 0 =
      ∑ x : InputVec M, (p x).toReal * (inputCost x : ℝ) := by
  rw [firstHitMass_def]
  have hseqs : firstHitSeqs 1 (0 : Fin 1) = {fun _ : Fin 1 ↦ 1} := by
    ext ySeq
    rw [mem_firstHitSeqs, Finset.mem_singleton]
    refine ⟨fun ⟨_, ho⟩ ↦ funext fun j ↦ (Subsingleton.elim j 0 : j = 0) ▸ ho, ?_⟩
    rintro rfl
    exact ⟨fun r hr ↦ by omega, rfl⟩
  rw [hseqs, Finset.sum_singleton, ← (Equiv.funUnique (Fin 1) (InputVec M)).sum_comp]
  refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
  have hcond : causalCondProb (oneStepStrategy p) xSeq (fun _ : Fin 1 ↦ 1) =
      (p (xSeq 0)).toReal := by
    simp [causalCondProb_def, oneStepStrategy]
  have hcand : candidateBeams xSeq (fun _ : Fin 1 ↦ 1) = activeBeams (xSeq 0) := by
    ext m
    simp [mem_candidateBeams, mem_activeBeams]
  rw [hcond, hcand, card_activeBeams]
  rfl

private lemma strategyDistortion_oneStepStrategy {M : ℕ} (hM : 0 < M)
    (p : PMF (InputVec M)) :
    strategyDistortion hM (oneStepStrategy p) =
      ∑ x : InputVec M, (p x).toReal *
        (2 * max 0 (((M - inputCost x : ℕ) : ℝ) - 1) / (M : ℝ) +
         2 * max 0 ((inputCost x : ℝ) - 1) / (M : ℝ)) := by
  rw [strategyDistortion_def, ← (Equiv.funUnique (Fin 1) (InputVec M)).sum_comp]
  refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _
    (fun y : Fin 2 ↦
      causalCondProb (oneStepStrategy p) xSeq ((Equiv.funUnique (Fin 1) (Fin 2)).symm y) *
        (2 * max 0 (((candidateBeams xSeq ((Equiv.funUnique (Fin 1) (Fin 2)).symm y)).card : ℝ) -
          1) / (M : ℝ)))
    (fun ySeq ↦ by simp only [Equiv.symm_apply_apply]), Fin.sum_univ_two]
  have hy0 : (Equiv.funUnique (Fin 1) (Fin 2)).symm 0 = fun _ : Fin 1 ↦ 0 := rfl
  have hy1 : (Equiv.funUnique (Fin 1) (Fin 2)).symm 1 = fun _ : Fin 1 ↦ 1 := rfl
  rw [hy0, hy1]
  have hcond0 : causalCondProb (oneStepStrategy p) xSeq (fun _ : Fin 1 ↦ 0) =
      (p (xSeq 0)).toReal := by
    simp [causalCondProb_def, oneStepStrategy]
  have hcond1 : causalCondProb (oneStepStrategy p) xSeq (fun _ : Fin 1 ↦ 1) =
      (p (xSeq 0)).toReal := by
    simp [causalCondProb_def, oneStepStrategy]
  have hcand0 : candidateBeams xSeq (fun _ : Fin 1 ↦ 0) =
      Finset.univ \ activeBeams (xSeq 0) := by
    ext m
    simp only [mem_candidateBeams, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_activeBeams]
    refine ⟨fun h ↦ by simp [h 0], fun hne j ↦ ?_⟩
    rw [Subsingleton.elim j 0]
    rcases Fin.exists_fin_two.mp ⟨(xSeq 0) m, rfl⟩ with h0 | h1
    · exact h0
    · exact False.elim (hne h1)
  have hcand1 : candidateBeams xSeq (fun _ : Fin 1 ↦ 1) = activeBeams (xSeq 0) := by
    ext m
    simp [mem_candidateBeams, mem_activeBeams]
  have hcard0 : (Finset.univ \ activeBeams (xSeq 0)).card = M - inputCost (xSeq 0) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_activeBeams]
  rw [hcond0, hcond1, hcand0, hcand1, hcard0, card_activeBeams]
  change (p (xSeq 0)).toReal * (2 * max 0 (((M - inputCost (xSeq 0) : ℕ) : ℝ) - 1) / (M : ℝ)) +
      (p (xSeq 0)).toReal * (2 * max 0 ((inputCost (xSeq 0) : ℝ) - 1) / (M : ℝ)) =
    (p (xSeq 0)).toReal *
      (2 * max 0 (((M - inputCost (xSeq 0) : ℕ) : ℝ) - 1) / (M : ℝ) +
       2 * max 0 ((inputCost (xSeq 0) : ℝ) - 1) / (M : ℝ))
  ring

private lemma strategyDistortion_oneStepStrategy_eq_opt {M : ℕ} (hM : 1 < M)
    (p : PMF (InputVec M))
    (hsupp : ∀ x ∈ p.support, 1 ≤ inputCost x ∧ inputCost x ≤ M - 1) :
    strategyDistortion (lt_trans Nat.zero_lt_one hM) (oneStepStrategy p) =
      2 * ((M : ℝ) - 2) / (M : ℝ) := by
  rw [strategyDistortion_oneStepStrategy]
  have hterm : ∀ x : InputVec M,
      (p x).toReal *
        (2 * max 0 (((M - inputCost x : ℕ) : ℝ) - 1) / (M : ℝ) +
         2 * max 0 ((inputCost x : ℝ) - 1) / (M : ℝ)) =
      (p x).toReal * (2 * ((M : ℝ) - 2) / (M : ℝ)) := by
    intro x
    by_cases hx : x ∈ p.support
    · obtain ⟨hlo, hhi⟩ := hsupp x hx
      have hleM : inputCost x ≤ M := le_trans hhi (Nat.sub_le M 1)
      have hrem_ge : (1 : ℝ) ≤ ((M - inputCost x : ℕ) : ℝ) := by
        have : 1 ≤ M - inputCost x := by omega
        exact_mod_cast this
      have hcost_ge : (1 : ℝ) ≤ (inputCost x : ℝ) := by exact_mod_cast hlo
      rw [max_eq_right (by linarith), max_eq_right (by linarith), Nat.cast_sub hleM]
      congr 1
      ring
    · rw [PMF.mem_support_iff, not_not] at hx
      simp [hx]
  simp_rw [hterm, ← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]

private def twoPointPMF {M : ℕ} (x₀ x₁ : InputVec M) (hne : x₀ ≠ x₁)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : PMF (InputVec M) :=
  PMF.ofFintype
    (fun x : InputVec M ↦
      if x = x₁ then ENNReal.ofReal θ else if x = x₀ then ENNReal.ofReal (1 - θ) else 0)
    (by
      have hsplit : ∀ x : InputVec M,
          (if x = x₁ then ENNReal.ofReal θ
           else if x = x₀ then ENNReal.ofReal (1 - θ) else 0) =
          (if x = x₁ then ENNReal.ofReal θ else 0) +
            (if x = x₀ then ENNReal.ofReal (1 - θ) else 0) := by
        intro x
        by_cases hx1 : x = x₁
        · subst hx1; simp [hne.symm]
        · simp [hx1]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one])

private lemma mem_support_twoPointPMF {M : ℕ} {x₀ x₁ : InputVec M} {hne : x₀ ≠ x₁}
    {θ : ℝ} {h0 : 0 ≤ θ} {h1 : θ ≤ 1} {x : InputVec M}
    (hx : x ∈ (twoPointPMF x₀ x₁ hne h0 h1).support) : x = x₀ ∨ x = x₁ := by
  rw [PMF.mem_support_iff] at hx
  change (if x = x₁ then ENNReal.ofReal θ else
    if x = x₀ then ENNReal.ofReal (1 - θ) else 0) ≠ 0 at hx
  split_ifs at hx with hx1 hx0
  · exact Or.inr hx1
  · exact Or.inl hx0
  · exact False.elim (hx rfl)

private lemma toReal_twoPointPMF {M : ℕ} (x₀ x₁ : InputVec M) (hne : x₀ ≠ x₁)
    {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (x : InputVec M) :
    (twoPointPMF x₀ x₁ hne h0 h1 x).toReal =
      (if x = x₁ then θ else 0) + (if x = x₀ then 1 - θ else 0) := by
  change (if x = x₁ then ENNReal.ofReal θ else
    if x = x₀ then ENNReal.ofReal (1 - θ) else 0).toReal = _
  by_cases hx1 : x = x₁
  · subst hx1; simp [hne.symm, ENNReal.toReal_ofReal h0]
  · by_cases hx0 : x = x₀
    · subst hx0; simp [hne, ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]
    · simp [hx1, hx0]

/-- **Remark 1 Strategy Realizability ($L = 1$, lines 502–505 of `ITW2023SL_v3.tex`)**:
When $L = 1$, $M > 1$, and $B \ge 1$, every first-hit mass value
$c \in [1, \min(\lfloor B \rfloor, M - 1)]$ is realized by a peak-budget-feasible single-block
causal strategy (`WithinRealPeakCost strat B` with `firstHitMass strat 0 = c`) achieving the
minimum distortion `peakDistortionFormula M 1 (⌊B⌋₊ : ℝ) = 2 * (M - 2) / M`. -/
theorem remark1_realizable_optimal_strategy {M : ℕ} (hM : 1 < M) {B : ℝ} (hB : 1 ≤ B)
    {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ min (⌊B⌋₊ : ℝ) ((M : ℝ) - 1)) :
    ∃ strat : CausalStrategy M 1,
      WithinRealPeakCost strat B ∧
      firstHitMass strat 0 = c ∧
      strategyDistortion (lt_trans Nat.zero_lt_one hM) strat =
        peakDistortionFormula M 1 (⌊B⌋₊ : ℝ) ∧
      peakDistortionFormula M 1 (⌊B⌋₊ : ℝ) = 2 * ((M : ℝ) - 2) / (M : ℝ) := by
  have hB_nonneg : 0 ≤ B := by linarith
  have hc_floorB : c ≤ (⌊B⌋₊ : ℝ) := le_trans hc2 (min_le_left _ _)
  have hc_M1 : c ≤ (M : ℝ) - 1 := le_trans hc2 (min_le_right _ _)
  have hclosed : peakDistortionFormula M 1 (⌊B⌋₊ : ℝ) = 2 * ((M : ℝ) - 2) / (M : ℝ) := by
    rw [peakDistortionFormula_eq_closedForm M 1 (Nat.cast_nonneg ⌊B⌋₊)]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero]
    have hfloorB_ge1 : (1 : ℝ) ≤ (⌊B⌋₊ : ℝ) := by
      exact_mod_cast (Nat.le_floor (by exact_mod_cast hB) : 1 ≤ ⌊B⌋₊)
    have hM2 : (0 : ℝ) ≤ (M : ℝ) - 1 - 1 := by
      have : (2 : ℝ) ≤ M := by exact_mod_cast hM
      linarith
    rw [min_eq_right hfloorB_ge1, max_eq_right hM2]
    ring
  let k : ℕ := ⌊c⌋₊
  have hk_ge1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hc1)
  have hk_le_c : (k : ℝ) ≤ c := Nat.floor_le (by linarith)
  have hM1_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (le_of_lt hM), Nat.cast_one]
  have hk_le_floorB : k ≤ ⌊B⌋₊ := by exact_mod_cast le_trans hk_le_c hc_floorB
  have hk_le_M1 : k ≤ M - 1 := by
    have : (k : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := hM1_cast ▸ le_trans hk_le_c hc_M1
    exact_mod_cast this
  let x₀ : InputVec M := indicatorInput (probeSubset Finset.univ k)
  have hcost_x₀ : inputCost x₀ = k := by
    rw [inputCost_indicatorInput,
      card_probeSubset_of_le Finset.univ (by simpa using le_trans hk_le_M1 (Nat.sub_le M 1))]
  by_cases hkc : (k : ℝ) = c
  · refine ⟨oneStepStrategy (PMF.pure x₀), ?_, ?_, ?_, hclosed⟩
    · rw [withinRealPeakCost_def]
      intro _ _ _ x hx
      rw [oneStepStrategy, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      rw [hcost_x₀]
      exact le_trans (by exact_mod_cast hk_le_floorB) (Nat.floor_le hB_nonneg)
    · rw [firstHitMass_oneStepStrategy, Fintype.sum_eq_single x₀]
      · simp [hcost_x₀, hkc]
      · intro x hx
        simp [hx]
    · rw [hclosed]
      refine strategyDistortion_oneStepStrategy_eq_opt hM (PMF.pure x₀) fun x hx ↦ ?_
      rw [PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      rw [hcost_x₀]
      exact ⟨hk_ge1, hk_le_M1⟩
  · have hk_lt_c : (k : ℝ) < c := lt_of_le_of_ne hk_le_c hkc
    have hk1_le_floorB : k + 1 ≤ ⌊B⌋₊ := by
      have : k < ⌊B⌋₊ := by exact_mod_cast lt_of_lt_of_le hk_lt_c hc_floorB
      omega
    have hk1_le_M1 : k + 1 ≤ M - 1 := by
      have : k < M - 1 := by
        have : (k : ℝ) < ((M - 1 : ℕ) : ℝ) := hM1_cast ▸ lt_of_lt_of_le hk_lt_c hc_M1
        exact_mod_cast this
      omega
    let x₁ : InputVec M := indicatorInput (probeSubset Finset.univ (k + 1))
    have hcost_x₁ : inputCost x₁ = k + 1 := by
      rw [inputCost_indicatorInput,
        card_probeSubset_of_le Finset.univ (by simpa using le_trans hk1_le_M1 (Nat.sub_le M 1))]
    have hx₀_ne_x₁ : x₀ ≠ x₁ := fun h ↦ by
      have := congrArg inputCost h
      rw [hcost_x₀, hcost_x₁] at this
      omega
    let θ : ℝ := c - (k : ℝ)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr hk_le_c
    have hθ1 : θ ≤ 1 := by
      have := Nat.lt_floor_add_one c
      linarith
    let p : PMF (InputVec M) := twoPointPMF x₀ x₁ hx₀_ne_x₁ hθ0 hθ1
    have hp_supp : ∀ x ∈ p.support, x = x₀ ∨ x = x₁ :=
      fun _ hx ↦ mem_support_twoPointPMF (hne := hx₀_ne_x₁) (h0 := hθ0) (h1 := hθ1) hx
    refine ⟨oneStepStrategy p, ?_, ?_, ?_, hclosed⟩
    · rw [withinRealPeakCost_def]
      intro _ _ _ x hx
      rcases hp_supp x hx with rfl | rfl
      · rw [hcost_x₀]
        exact le_trans (by exact_mod_cast hk_le_floorB) (Nat.floor_le hB_nonneg)
      · rw [hcost_x₁]
        exact le_trans (by exact_mod_cast hk1_le_floorB) (Nat.floor_le hB_nonneg)
    · rw [firstHitMass_oneStepStrategy]
      simp_rw [p, toReal_twoPointPMF, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hcost_x₁, hcost_x₀]
      push_cast
      dsimp only [θ]
      ring
    · rw [hclosed]
      refine strategyDistortion_oneStepStrategy_eq_opt hM p fun x hx ↦ ?_
      rcases hp_supp x hx with rfl | rfl
      · rw [hcost_x₀]; exact ⟨hk_ge1, hk_le_M1⟩
      · rw [hcost_x₁]; exact ⟨by omega, hk1_le_M1⟩

end Papers.arxiv_2305_00544
