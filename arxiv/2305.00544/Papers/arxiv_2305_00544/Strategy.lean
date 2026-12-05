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
# Constructive Adaptive Beam-Pointing Strategy and Theorem 1 Achievability

Deterministic integer-rounded adaptive halving strategy for the binary beam-pointing channel
with in-block memory and one-unit delayed feedback, achievability and full characterization
of the minimum distortion $D(B_{\mathrm{peak}})$ (Theorem 1), and divisible-schedule
identities.

## Main declarations

- `Papers.«arxiv-2305.00544».adaptiveInput`: deterministic subset selection of size
  $\min(\lfloor |S|/2 \rfloor, K)$ and corresponding binary input vector.
- `Papers.«arxiv-2305.00544».adaptiveCandFrom`, `Papers.«arxiv-2305.00544».adaptiveCand`,
  `Papers.«arxiv-2305.00544».adaptiveBeamStrategy`,
  `Papers.«arxiv-2305.00544».adaptiveMultiBlockEncoder`: constructive causal feedback strategy
  and multi-block encoder satisfying peak cost $K$.
- `Papers.«arxiv-2305.00544».strategyDistortion_adaptiveBeamStrategy`,
  `Papers.«arxiv-2305.00544».avgBlockDistortion_adaptiveMultiBlockEncoder`: exact achievability of
  `peakDistortionFormula M L (K : ℝ)` for all $M > 0$, $L \in \mathbb{N}$, and $K \in \mathbb{N}$.
- `Papers.«arxiv-2305.00544».theorem1_min_distortion`,
  `Papers.«arxiv-2305.00544».theorem1_min_distortion_real`,
  `Papers.«arxiv-2305.00544».theorem1_multiBlock_min_distortion`: complete Theorem 1
  characterization (converse, achievability, and constrained infimum) for single-block integer,
  single-block real, and multi-block real peak budgets.
- `Papers.«arxiv-2305.00544».intOptRem`, `Papers.«arxiv-2305.00544».intOptSeq`,
  `Papers.«arxiv-2305.00544».divisible_card_candidateBeams_firstHit`,
  `Papers.«arxiv-2305.00544».divisible_firstHitMass_eq`,
  `Papers.«arxiv-2305.00544».card_candidateBeams_adaptive_allZero`,
  `Papers.«arxiv-2305.00544».allZeroMass_adaptiveBeamStrategy`: exact Section III-B identities
  `\eqref{eq:betaj-i}`–`\eqref{eq:remaining-set}` under power-of-two schedule divisibility.

## Source correspondence

Corresponds to Section III-A (Theorem 1 `\label{thm:min-dis}`, equations
`\eqref{eq:peak-each-d}`–`\eqref{eq:b0s-peak}`) and Section III-B (equations
`\eqref{eq:betaj-i}`–`\eqref{eq:disortion-final}`) of
`ITW2023SL_v3.tex` (`arXiv:2305.00544v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00544

open scoped BigOperators ENNReal

/-! ### Helper Sequence Combinators -/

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

private lemma vecCons_self_tail {β : Type*} {n : ℕ} (f : Fin (n + 1) → β) :
    vecCons (f 0) (Fin.tail f) = f :=
  Fin.cons_self_tail (α := fun _ ↦ β) f

private def finConsEquiv (β : Type*) (n : ℕ) : β × (Fin n → β) ≃ (Fin (n + 1) → β) where
  toFun p := vecCons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv p := Prod.ext (vecCons_zero p.1 p.2)
    (funext fun i ↦ vecCons_succ p.1 p.2 i)
  right_inv f := vecCons_self_tail f

private lemma sum_fin_succ_eq_cons {β : Type*} [Fintype β] (n : ℕ)
    (g : (Fin (n + 1) → β) → ℝ) :
    (∑ f : Fin (n + 1) → β, g f) =
      ∑ xHead : β, ∑ xTail : Fin n → β, g (vecCons xHead xTail) := by
  rw [← (finConsEquiv β n).sum_comp, Fintype.sum_prod_type]
  rfl

/-! ### Integer Halving Recurrence -/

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
    have hpowL : 2 ^ L ≤ 2 ^ (L + 1) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)
    have hK' : 2 ^ L ≤ K := le_trans hpowL hK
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
      have h2 : K = min K (2 ^ L) := (Nat.min_eq_left hK).symm
      have h3 : min K (2 ^ L) ≤ capNat K L + 1 := min_le_capNat_add_one K L
      have h4 : capNat K L ≤ capNat K (L + 1) := by
        rw [capNat_succ]
        omega
      omega
    · push Not at hK
      have hK' : 2 ^ L ≤ K := le_of_lt hK
      have hcap : capNat K L + 1 = 2 ^ L := capNat_add_one_eq_pow_of_le K L hK'
      have hminL : min K (2 ^ L) = 2 ^ L := Nat.min_eq_right hK'
      have hcap_succ : capNat K (L + 1) = capNat K L + min K (2 ^ L) := capNat_succ K L
      have h1 : min K (2 ^ (L + 1)) ≤ 2 ^ (L + 1) := Nat.min_le_right _ _
      rw [pow_succ'] at h1
      omega

private lemma nat_halving_excess_eq (m K L : ℕ) :
    (min K (m / 2) - 1 - capNat K L) + (m - min K (m / 2) - 1 - capNat K L) =
      m - 1 - capNat K (L + 1) := by
  rw [capNat_succ]
  set T := capNat K L
  by_cases hK : K ≤ 2 ^ L
  · have hu : min K (2 ^ L) = K := Nat.min_eq_left hK
    have huT : K ≤ T + 1 := by
      have hle := min_le_capNat_add_one K L
      rwa [hu] at hle
    rw [hu]
    rcases le_total K (m / 2) with hKm | hmK
    · have ha : min K (m / 2) = K := Nat.min_eq_left hKm
      rw [ha]
      omega
    · have ha : min K (m / 2) = m / 2 := Nat.min_eq_right hmK
      rw [ha]
      omega
  · push Not at hK
    have hK' : 2 ^ L ≤ K := le_of_lt hK
    have hu : min K (2 ^ L) = 2 ^ L := Nat.min_eq_right hK'
    have hcap : T + 1 = 2 ^ L := capNat_add_one_eq_pow_of_le K L hK'
    rw [hu]
    rcases le_total K (m / 2) with hKm | hmK
    · have ha : min K (m / 2) = K := Nat.min_eq_left hKm
      rw [ha]
      omega
    · have ha : min K (m / 2) = m / 2 := Nat.min_eq_right hmK
      rw [ha]
      omega

private lemma max_zero_nat_sub_eq (a b : ℕ) :
    max (0 : ℝ) ((a : ℝ) - (b : ℝ)) = ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with hba | hab
  · have hsub : ((a - b : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := Nat.cast_sub hba
    rw [hsub, max_eq_right (sub_nonneg.mpr (by exact_mod_cast hba))]
  · have hzero : a - b = 0 := Nat.sub_eq_zero_of_le hab
    rw [hzero, Nat.cast_zero, max_eq_left (sub_nonpos.mpr (by exact_mod_cast hab))]

private lemma max_zero_sub_one_sub_eq (n T : ℕ) :
    max (0 : ℝ) ((n : ℝ) - 1 - (T : ℝ)) = ((n - 1 - T : ℕ) : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hle : ((0 : ℕ) : ℝ) - 1 - (T : ℝ) ≤ 0 := by
      simp only [CharP.cast_eq_zero, zero_sub]
      linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
    rw [max_eq_left hle]
    simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hcast : (n : ℝ) - 1 - (T : ℝ) = ((n - 1 : ℕ) : ℝ) - (T : ℝ) := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hcast, max_zero_nat_sub_eq (n - 1) T]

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

/-! ### Constructive Integer-Rounded Adaptive Halving Strategy -/

/-- Constructive single-step input vector probing `min K (S.card / 2)` beams from the
surviving candidate set `S`. -/
@[expose] def adaptiveInput (M K : ℕ) (S : Finset (Fin M)) : InputVec M :=
  indicatorInput (probeSubset S (min K (S.card / 2)))

/-- Active beams probed by `adaptiveInput M K S` are contained in `S`. -/
theorem activeBeams_adaptiveInput_subset {M K : ℕ} (S : Finset (Fin M)) :
    activeBeams (adaptiveInput M K S) ⊆ S := by
  rw [adaptiveInput, activeBeams_indicatorInput]
  exact probeSubset_subset S _

/-- Cardinality of `activeBeams (adaptiveInput M K S)` equals `min K (S.card / 2)`. -/
theorem card_activeBeams_adaptiveInput {M K : ℕ} (S : Finset (Fin M)) :
    (activeBeams (adaptiveInput M K S)).card = min K (S.card / 2) := by
  rw [adaptiveInput, activeBeams_indicatorInput]
  exact card_probeSubset_of_le S (le_trans (Nat.min_le_right _ _) (Nat.div_le_self S.card 2))

/-- The Hamming weight cost of `adaptiveInput M K S` equals `min K (S.card / 2)`. -/
@[simp, grind =]
theorem inputCost_adaptiveInput {M K : ℕ} (S : Finset (Fin M)) :
    inputCost (adaptiveInput M K S) = min K (S.card / 2) := by
  rw [← card_activeBeams, card_activeBeams_adaptiveInput]

/-- The Hamming weight cost of `adaptiveInput M K S` is at most `K`. -/
theorem inputCost_adaptiveInput_le {M K : ℕ} (S : Finset (Fin M)) :
    inputCost (adaptiveInput M K S) ≤ K := by
  rw [inputCost_adaptiveInput]
  exact Nat.min_le_left _ _

/-- Recursive surviving candidate set evolution starting from an arbitrary initial subset
`S₀ : Finset (Fin M)` under integer-rounded adaptive halving with peak budget `K`. -/
@[expose] def adaptiveCandFrom (M K : ℕ) :
    ∀ (j : ℕ), Finset (Fin M) → (Fin j → Fin 2) → Finset (Fin M)
  | 0, S, _ => S
  | j + 1, S, yPrev =>
    let x := adaptiveInput M K S
    let S' := if yPrev 0 = 1 then activeBeams x else S \ activeBeams x
    adaptiveCandFrom M K j S' (Fin.tail yPrev)

/-- Surviving candidate beam set $\mathcal{B}_{y^j}$ after `j` channel uses under the
constructive adaptive halving strategy starting from `[M]`. -/
@[expose] def adaptiveCand (M K j : ℕ) (yPrev : Fin j → Fin 2) : Finset (Fin M) :=
  adaptiveCandFrom M K j Finset.univ yPrev

private lemma adaptiveCandFrom_snoc (M K : ℕ) :
    ∀ (j : ℕ) (S : Finset (Fin M)) (yInit : Fin j → Fin 2) (yLast : Fin 2),
      adaptiveCandFrom M K (j + 1) S (vecSnoc yInit yLast) =
        let S_j := adaptiveCandFrom M K j S yInit
        let x_j := adaptiveInput M K S_j
        if yLast = 1 then activeBeams x_j else S_j \ activeBeams x_j
  | 0, S, yInit, yLast => by
    have hy0 : (vecSnoc yInit yLast) 0 = yLast := vecSnoc_last yInit yLast
    dsimp only [adaptiveCandFrom]
    rw [hy0]
  | j + 1, S, yInit, yLast => by
    have hy0 : (vecSnoc yInit yLast) 0 = yInit 0 := vecSnoc_castSucc yInit yLast 0
    have htail : Fin.tail (vecSnoc yInit yLast) = vecSnoc (Fin.tail yInit) yLast := by
      funext r
      change vecSnoc yInit yLast r.succ = vecSnoc (Fin.tail yInit) yLast r
      refine Fin.lastCases ?_ ?_ r
      · rw [Fin.succ_last, vecSnoc_last, vecSnoc_last]
      · intro r'
        rw [← Fin.castSucc_succ, vecSnoc_castSucc, vecSnoc_castSucc]
        rfl
    rw [adaptiveCandFrom, hy0, htail, adaptiveCandFrom_snoc M K j _ (Fin.tail yInit) yLast]
    rfl

/-- Constructive deterministic single-block causal feedback strategy probing
$\min(\lfloor |\mathcal{B}_{y^j}| / 2 \rfloor, K)$ beams at each step `j`. -/
@[expose] def adaptiveBeamStrategy (M L K : ℕ) : CausalStrategy M L :=
  fun j _ yPrev ↦ PMF.pure (adaptiveInput M K (adaptiveCand M K j.1 yPrev))

/-- `adaptiveBeamStrategy M L K` satisfies the integer peak cost constraint `WithinPeakCost` with
budget `K`. -/
theorem withinPeakCost_adaptiveBeamStrategy (M L K : ℕ) :
    WithinPeakCost (adaptiveBeamStrategy M L K) K := by
  rw [withinPeakCost_def]
  intro j _ yPrev x hx
  rw [adaptiveBeamStrategy, PMF.support_pure, Set.mem_singleton_iff] at hx
  subst hx
  exact inputCost_adaptiveInput_le _

/-- `adaptiveBeamStrategy M L ⌊B⌋₊` satisfies the real peak cost constraint `WithinRealPeakCost`
for any `0 ≤ B`. -/
theorem withinRealPeakCost_adaptiveBeamStrategy (M L : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    WithinRealPeakCost (adaptiveBeamStrategy M L ⌊B⌋₊) B :=
  (withinRealPeakCost_iff_natFloor _ hB).mpr (withinPeakCost_adaptiveBeamStrategy M L ⌊B⌋₊)

/-- Deterministic sequence of channel inputs generated by `adaptiveBeamStrategy M L K` on block
output sequence `ySeq`. -/
@[expose] def adaptiveBlockInputs (M L K : ℕ) (ySeq : Fin L → Fin 2) : Fin L → InputVec M :=
  fun j ↦ adaptiveInput M K (adaptiveCand M K j.1 (fun r : Fin j ↦ ySeq ⟨r.1, lt_trans r.2 j.2⟩))

private lemma prefixCandidateBeams_adaptiveBlockInputs (M L K : ℕ) (ySeq : Fin L → Fin 2) :
    ∀ (j : ℕ) (hj : j ≤ L),
      prefixCandidateBeams j (adaptiveBlockInputs M L K ySeq) ySeq =
        adaptiveCand M K j (fun r : Fin j ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 hj⟩)
  | 0, _ => by
    rw [prefixCandidateBeams_zero, adaptiveCand, adaptiveCandFrom]
  | j + 1, hj => by
    have hj_lt : j < L := Nat.lt_of_succ_le hj
    have ih := prefixCandidateBeams_adaptiveBlockInputs M L K ySeq j (Nat.le_of_lt hj_lt)
    have hy_snoc :
        (fun r : Fin (j + 1) ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 hj⟩) =
        vecSnoc (fun r : Fin j ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt hj_lt)⟩)
          (ySeq ⟨j, hj_lt⟩) := by
      funext r
      refine Fin.lastCases ?_ ?_ r
      · rw [vecSnoc_last]
        rfl
      · intro r'
        rw [vecSnoc_castSucc]
        rfl
    have hx_eq :
        adaptiveBlockInputs M L K ySeq ⟨j, hj_lt⟩ =
        adaptiveInput M K (adaptiveCand M K j
          (fun r : Fin j ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 (Nat.le_of_lt hj_lt)⟩)) :=
      rfl
    dsimp only [adaptiveCand] at ih hx_eq ⊢
    rcases Fin.exists_fin_two.mp ⟨ySeq ⟨j, hj_lt⟩, rfl⟩ with hy0 | hy1
    · rw [prefixCandidateBeams_succ_of_eq_zero hj_lt _ _ hy0, ih, hx_eq,
        hy_snoc, adaptiveCandFrom_snoc, hy0]
      simp
    · rw [prefixCandidateBeams_succ_of_eq_one hj_lt _ _ hy1, ih, hx_eq,
        hy_snoc, adaptiveCandFrom_snoc, hy1]
      simp only [↓reduceIte]
      exact Finset.inter_eq_right.mpr (activeBeams_adaptiveInput_subset _)

private lemma candidateBeams_adaptiveBlockInputs (M L K : ℕ) (ySeq : Fin L → Fin 2) :
    candidateBeams (adaptiveBlockInputs M L K ySeq) ySeq =
      adaptiveCandFrom M K L Finset.univ ySeq := by
  rw [← prefixCandidateBeams_self, prefixCandidateBeams_adaptiveBlockInputs M L K ySeq L le_rfl,
    adaptiveCand]

private lemma causalCondProb_adaptiveBeamStrategy (M L K : ℕ)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    causalCondProb (adaptiveBeamStrategy M L K) xSeq ySeq =
      if xSeq = adaptiveBlockInputs M L K ySeq then 1 else 0 := by
  rw [causalCondProb_def]
  have hfactor : ∀ j : Fin L,
      (adaptiveBeamStrategy M L K j
        (fun r : Fin j ↦ xSeq ⟨r.1, lt_trans r.2 j.2⟩)
        (fun r : Fin j ↦ ySeq ⟨r.1, lt_trans r.2 j.2⟩)
        (xSeq j)).toReal =
      if xSeq j = adaptiveBlockInputs M L K ySeq j then 1 else 0 := by
    intro j
    rw [adaptiveBeamStrategy, adaptiveBlockInputs, PMF.pure_apply]
    split_ifs
    · simp
    · simp
  simp_rw [hfactor]
  by_cases hx : xSeq = adaptiveBlockInputs M L K ySeq
  · simp only [hx, ↓reduceIte]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  · simp only [hx, ↓reduceIte]
    have hex : ∃ j : Fin L, xSeq j ≠ adaptiveBlockInputs M L K ySeq j := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private lemma sum_adaptiveCandFrom_excess (M K : ℕ) :
    ∀ (L : ℕ) (S₀ : Finset (Fin M)),
      (∑ ySeq : Fin L → Fin 2,
        max 0 (((adaptiveCandFrom M K L S₀ ySeq).card : ℝ) - 1)) =
      max 0 ((S₀.card : ℝ) - 1 - ∑ r ∈ Finset.range L, min (K : ℝ) ((2 : ℝ) ^ r))
  | 0, S₀ => by
    rw [Finset.univ_unique, Finset.sum_singleton]
    simp [adaptiveCandFrom]
  | L + 1, S₀ => by
    rw [sum_fin_succ_eq_cons L]
    have hstep : ∀ (y₀ : Fin 2) (yTail : Fin L → Fin 2),
        adaptiveCandFrom M K (L + 1) S₀ (vecCons y₀ yTail) =
          adaptiveCandFrom M K L
            (if y₀ = 1 then activeBeams (adaptiveInput M K S₀)
              else S₀ \ activeBeams (adaptiveInput M K S₀))
            yTail := by
      intro y₀ yTail
      rw [adaptiveCandFrom]
      rfl
    simp_rw [hstep]
    rw [Fin.sum_univ_two]
    have h0 : (if (0 : Fin 2) = 1 then activeBeams (adaptiveInput M K S₀)
        else S₀ \ activeBeams (adaptiveInput M K S₀)) =
        S₀ \ activeBeams (adaptiveInput M K S₀) := by simp
    have h1 : (if (1 : Fin 2) = 1 then activeBeams (adaptiveInput M K S₀)
        else S₀ \ activeBeams (adaptiveInput M K S₀)) =
        activeBeams (adaptiveInput M K S₀) := by simp
    rw [h0, h1, sum_adaptiveCandFrom_excess M K L (S₀ \ activeBeams (adaptiveInput M K S₀)),
      sum_adaptiveCandFrom_excess M K L (activeBeams (adaptiveInput M K S₀))]
    have hcard_sdiff :
        (S₀ \ activeBeams (adaptiveInput M K S₀)).card = S₀.card - min K (S₀.card / 2) := by
      rw [Finset.card_sdiff_of_subset (activeBeams_adaptiveInput_subset S₀),
        card_activeBeams_adaptiveInput]
    rw [hcard_sdiff, card_activeBeams_adaptiveInput, add_comm]
    exact real_halving_excess_eq S₀.card K L

/-- Exact single-block distortion achievability: for any `0 < M` and `L, K : ℕ`,
`strategyDistortion hM (adaptiveBeamStrategy M L K) = peakDistortionFormula M L (K : ℝ)`. -/
theorem strategyDistortion_adaptiveBeamStrategy {M L K : ℕ} (hM : 0 < M) :
    strategyDistortion hM (adaptiveBeamStrategy M L K) = peakDistortionFormula M L (K : ℝ) := by
  rw [strategyDistortion_def, peakDistortionFormula_eq_closedForm M L (Nat.cast_nonneg K)]
  simp_rw [causalCondProb_adaptiveBeamStrategy]
  have hinner : ∀ xSeq : Fin L → InputVec M,
      (∑ ySeq : Fin L → Fin 2,
        (if xSeq = adaptiveBlockInputs M L K ySeq then (1 : ℝ) else 0) *
          (2 * max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) / (M : ℝ))) =
      ∑ ySeq : Fin L → Fin 2,
        if adaptiveBlockInputs M L K ySeq = xSeq then
          2 * max 0 (((adaptiveCandFrom M K L Finset.univ ySeq).card : ℝ) - 1) / (M : ℝ)
        else 0 := by
    intro xSeq
    refine Finset.sum_congr rfl fun ySeq _ ↦ ?_
    split_ifs with h1 h2 h2
    · subst h1
      rw [candidateBeams_adaptiveBlockInputs, one_mul]
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · rw [zero_mul]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hcollapse : ∀ ySeq : Fin L → Fin 2,
      (∑ xSeq : Fin L → InputVec M,
        if adaptiveBlockInputs M L K ySeq = xSeq then
          2 * max 0 (((adaptiveCandFrom M K L Finset.univ ySeq).card : ℝ) - 1) / (M : ℝ)
        else 0) =
      2 * max 0 (((adaptiveCandFrom M K L Finset.univ ySeq).card : ℝ) - 1) / (M : ℝ) := by
    intro ySeq
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hcollapse]
  have hdiv :
      (∑ ySeq : Fin L → Fin 2,
        2 * max 0 (((adaptiveCandFrom M K L Finset.univ ySeq).card : ℝ) - 1) / (M : ℝ)) =
      (2 / (M : ℝ)) * ∑ ySeq : Fin L → Fin 2,
        max 0 (((adaptiveCandFrom M K L Finset.univ ySeq).card : ℝ) - 1) := by
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hdiv, sum_adaptiveCandFrom_excess M K L Finset.univ, Finset.card_univ, Fintype.card_fin]

/-! ### Multi-Block Adaptive Encoder and Theorem 1 Characterization -/

/-- Constructive multi-block within-block causal feedback encoder applying `adaptiveBeamStrategy`
independently in each block `i : Fin ℓ` with peak Hamming weight budget `K`. -/
@[expose] def adaptiveMultiBlockEncoder (W : Type*) (M L ℓ K : ℕ) :
    WithinBlockEncoder W M L ℓ where
  encode _ j _ yPrev := adaptiveBeamStrategy M L K j (fun _ _ ↦ 0) yPrev

/-- Every block of `adaptiveMultiBlockEncoder` satisfies the peak cost constraint `K`. -/
theorem adaptiveMultiBlockEncoder_withinPeakCost (W : Type*) (M L ℓ K : ℕ)
    (i : Fin ℓ) (j : Fin L) (w : W) (yPrev : Fin j → Fin 2) (x : InputVec M)
    (hx : x ∈ ((adaptiveMultiBlockEncoder W M L ℓ K).encode i j w yPrev).support) :
    inputCost x ≤ K :=
  (withinPeakCost_def (adaptiveBeamStrategy M L K) K).mp
    (withinPeakCost_adaptiveBeamStrategy M L K) j (fun _ _ ↦ 0) yPrev x hx

private lemma block_i_bayes_eq {W : Type*} [Fintype W] {M L : ℕ} (hM : 0 < M) [NeZero M] :
    ∀ (ℓ : ℕ) (pW : PMF W) (enc : GeneralCausalEncoder W M L ℓ) (i : Fin ℓ) {D : ℝ},
      (∀ w (past : Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)),
        strategyDistortion hM (enc.blockStrategy w i past) = D) →
      (∑ z, (generalJointSystemPMF hM pW enc z).toReal *
        hammingOneHotDist (z.2.2.1 i)
          (bayesBlockEstimator M L ℓ hammingOneHotDist z.2.1 z.2.2.2 i)) = D
  | 0, _, _, i, _, _ => i.elim0
  | ℓ + 1, pW, enc, i, D, hD => by
    simp_rw [Fintype.sum_prod_type, bayesBlockEstimator_apply]
    have hsplit :
        (∑ w : W, ∑ xAll : Fin (ℓ + 1) → Fin L → InputVec M,
          ∑ sAll : Fin (ℓ + 1) → OneHotState M, ∑ yAll : Fin (ℓ + 1) → Fin L → Fin 2,
            (generalJointSystemPMF hM pW enc (w, xAll, sAll, yAll)).toReal *
              hammingOneHotDist (sAll i)
                (bayesStepEstimator M L hammingOneHotDist (xAll i) (yAll i))) =
        ∑ w : W, ∑ xInit : Fin ℓ → Fin L → InputVec M, ∑ sInit : Fin ℓ → OneHotState M,
          ∑ yInit : Fin ℓ → Fin L → Fin 2,
            (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
              (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
                (singleBlockJointPMF hM
                  (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                  (xLast, sLast, yLast)).toReal *
                  hammingOneHotDist ((vecSnoc sInit sLast) i)
                    (bayesStepEstimator M L hammingOneHotDist
                      ((vecSnoc xInit xLast) i) ((vecSnoc yInit yLast) i))) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [sum_fin_succ_eq_snoc ℓ]
      refine Finset.sum_congr rfl fun xInit _ ↦ ?_
      rw [Finset.sum_comm, sum_fin_succ_eq_snoc ℓ]
      refine Finset.sum_congr rfl fun sInit _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext xLast; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext sLast; rw [Finset.sum_comm]
      simp_rw [sum_fin_succ_eq_snoc ℓ]
      refine Finset.sum_congr rfl fun yInit _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext xLast; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp_rw [toReal_generalJointSystemPMF_snoc, mul_assoc, ← Finset.mul_sum]
    rw [hsplit]
    refine Fin.lastCases
      (motive := fun i ↦
        (∀ w (past : Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)),
          strategyDistortion hM (enc.blockStrategy w i past) = D) →
        (∑ w : W, ∑ xInit : Fin ℓ → Fin L → InputVec M, ∑ sInit : Fin ℓ → OneHotState M,
          ∑ yInit : Fin ℓ → Fin L → Fin 2,
            (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
              (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
                (singleBlockJointPMF hM
                  (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                  (xLast, sLast, yLast)).toReal *
                  hammingOneHotDist ((vecSnoc sInit sLast) i)
                    (bayesStepEstimator M L hammingOneHotDist
                      ((vecSnoc xInit xLast) i) ((vecSnoc yInit yLast) i)))) = D)
      ?_ ?_ i hD
    · intro hD_last
      have hterm : ∀ w xInit sInit yInit,
          (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
            (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
              (singleBlockJointPMF hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                (xLast, sLast, yLast)).toReal *
                hammingOneHotDist ((vecSnoc sInit sLast) (Fin.last ℓ))
                  (bayesStepEstimator M L hammingOneHotDist
                    ((vecSnoc xInit xLast) (Fin.last ℓ))
                    ((vecSnoc yInit yLast) (Fin.last ℓ)))) =
          (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal * D := by
        intro w xInit sInit yInit
        congr 1
        simp_rw [vecSnoc_last]
        have hbayes :
            (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
              (singleBlockJointPMF hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                (xLast, sLast, yLast)).toReal *
                hammingOneHotDist sLast
                  (bayesStepEstimator M L hammingOneHotDist xLast yLast)) =
              strategyDistortion hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r))) := by
          simpa [Fintype.sum_prod_type] using
            sum_singleBlockJointPMF_bayes_eq_strategyDistortion hM
              (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
        rw [hbayes]
        exact hD_last w (fun r ↦ (xInit r, yInit r))
      simp_rw [hterm, ← Finset.sum_mul]
      have hp_one :
          (∑ w : W, ∑ xInit : Fin ℓ → Fin L → InputVec M, ∑ sInit : Fin ℓ → OneHotState M,
            ∑ yInit : Fin ℓ → Fin L → Fin 2,
              (generalJointSystemPMF hM pW
                enc.init (w, xInit, sInit, yInit)).toReal) = 1 := by
        simpa [Fintype.sum_prod_type] using
          pmf_sum_toReal_eq_one (generalJointSystemPMF hM pW enc.init)
      rw [hp_one, one_mul]
    · intro i' hD_cast
      have hinner : ∀ w xInit sInit yInit,
          (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
            (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
              (singleBlockJointPMF hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                (xLast, sLast, yLast)).toReal *
                hammingOneHotDist ((vecSnoc sInit sLast) i'.castSucc)
                  (bayesStepEstimator M L hammingOneHotDist
                    ((vecSnoc xInit xLast) i'.castSucc)
                    ((vecSnoc yInit yLast) i'.castSucc))) =
          (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
            hammingOneHotDist (sInit i')
              (bayesStepEstimator M L hammingOneHotDist (xInit i') (yInit i')) := by
        intro w xInit sInit yInit
        simp_rw [vecSnoc_castSucc, ← Finset.sum_mul]
        have hp_one :
            (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
              (singleBlockJointPMF hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                (xLast, sLast, yLast)).toReal) = 1 := by
          simpa [Fintype.sum_prod_type] using pmf_sum_toReal_eq_one
            (singleBlockJointPMF hM
              (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r))))
        rw [hp_one, one_mul]
      simp_rw [hinner]
      have hD' : ∀ w (past : Fin i' → (Fin L → InputVec M) × (Fin L → Fin 2)),
          strategyDistortion hM (enc.init.blockStrategy w i' past) = D := by
        intro w past
        exact hD_cast w past
      simpa [Fintype.sum_prod_type, bayesBlockEstimator_apply] using
        block_i_bayes_eq hM ℓ pW enc.init i' hD'

/-- Exact multi-block distortion achievability: for `0 < M`, `0 < ℓ`, and any message PMF `pW`,
`adaptiveMultiBlockEncoder W M L ℓ K` paired with `bayesBlockEstimator` achieves average
per-block distortion equal to `peakDistortionFormula M L (K : ℝ)`. -/
theorem avgBlockDistortion_adaptiveMultiBlockEncoder {W : Type*} [Fintype W]
    {M L ℓ : ℕ} (hM : 0 < M) (hℓ : 0 < ℓ) (pW : PMF W) (K : ℕ) :
    avgBlockDistortion hM pW (adaptiveMultiBlockEncoder W M L ℓ K)
      hammingOneHotDist
      (@bayesBlockEstimator M L ℓ (OneHotState M) _
        ⟨oneHotStateEquivFin M ⟨0, hM⟩⟩ hammingOneHotDist) =
      peakDistortionFormula M L (K : ℝ) := by
  have : NeZero M := ⟨hM.ne'⟩
  rw [avgBlockDistortion_def, generalAvgBlockDistortion_def]
  have hblock : ∀ i : Fin ℓ,
      (∑ z, (generalJointSystemPMF hM pW
        (adaptiveMultiBlockEncoder W M L ℓ K).toGeneral z).toReal *
        hammingOneHotDist (z.2.2.1 i)
          (bayesBlockEstimator M L ℓ hammingOneHotDist z.2.1 z.2.2.2 i)) =
        peakDistortionFormula M L (K : ℝ) := by
    intro i
    refine block_i_bayes_eq hM ℓ pW (adaptiveMultiBlockEncoder W M L ℓ K).toGeneral i ?_
    intro w past
    have hstrat : (adaptiveMultiBlockEncoder W M L ℓ K).toGeneral.blockStrategy w i past =
        adaptiveBeamStrategy M L K := by
      funext j xPrev yPrev
      rfl
    rw [hstrat, strategyDistortion_adaptiveBeamStrategy hM]
  simp_rw [hblock]
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  simp [nsmul_eq_mul, hℓ_ne]

/-- **Theorem 1 (Minimum Distortion under Integer Peak Cost Constraint)**:
For any `0 < M`, `L : ℕ`, and integer peak budget `B : ℕ`:
1. Every causal strategy `strat` with `WithinPeakCost strat B` has single-block distortion at
   least `peakDistortionFormula M L (B : ℝ)` (and for `0 < ℓ`, every peak-constrained
   `WithinBlockEncoder` and estimator has average per-block distortion at least
   `peakDistortionFormula M L (B : ℝ)`).
2. `adaptiveBeamStrategy M L B` satisfies `WithinPeakCost` and achieves exact equality
   `strategyDistortion hM (adaptiveBeamStrategy M L B) = peakDistortionFormula M L (B : ℝ)`.
3. The constrained infimum over all peak-constrained causal strategies equals
   `peakDistortionFormula M L (B : ℝ)`. -/
theorem theorem1_min_distortion {M L B : ℕ} (hM : 0 < M) :
    (∀ strat : CausalStrategy M L, WithinPeakCost strat B →
      peakDistortionFormula M L (B : ℝ) ≤ strategyDistortion hM strat) ∧
    (WithinPeakCost (adaptiveBeamStrategy M L B) B ∧
      strategyDistortion hM (adaptiveBeamStrategy M L B) = peakDistortionFormula M L (B : ℝ)) ∧
    sInf (strategyDistortion hM '' { strat : CausalStrategy M L | WithinPeakCost strat B }) =
      peakDistortionFormula M L (B : ℝ) := by
  have hconv : ∀ strat : CausalStrategy M L, WithinPeakCost strat B →
      peakDistortionFormula M L (B : ℝ) ≤ strategyDistortion hM strat :=
    fun strat hpeak ↦ converse_strategyDistortion_nat hM strat hpeak
  have hfeas : WithinPeakCost (adaptiveBeamStrategy M L B) B :=
    withinPeakCost_adaptiveBeamStrategy M L B
  have hach : strategyDistortion hM (adaptiveBeamStrategy M L B) =
      peakDistortionFormula M L (B : ℝ) :=
    strategyDistortion_adaptiveBeamStrategy hM
  refine ⟨hconv, ⟨hfeas, hach⟩, ?_⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨peakDistortionFormula M L (B : ℝ), ?_⟩
      ⟨adaptiveBeamStrategy M L B, hfeas, hach⟩
    rintro y ⟨strat, hpeak, rfl⟩
    exact hconv strat hpeak
  · refine le_csInf ⟨strategyDistortion hM (adaptiveBeamStrategy M L B),
      ⟨adaptiveBeamStrategy M L B, hfeas, rfl⟩⟩ ?_
    rintro y ⟨strat, hpeak, rfl⟩
    exact hconv strat hpeak

/-- **Theorem 1 (Minimum Distortion under Real Peak Cost Constraint)**:
For any `0 < M`, `L : ℕ`, and real peak budget `B ≥ 0`:
1. Every causal strategy `strat` with `WithinRealPeakCost strat B` has distortion at least
   `peakDistortionFormula M L (⌊B⌋₊ : ℝ)` (and for `0 < ℓ`, every peak-constrained
   `WithinBlockEncoder` and estimator has average per-block distortion at least
   `peakDistortionFormula M L (⌊B⌋₊ : ℝ)`).
2. `adaptiveBeamStrategy M L ⌊B⌋₊` satisfies `WithinRealPeakCost` and achieves exact equality
   `strategyDistortion hM (adaptiveBeamStrategy M L ⌊B⌋₊) = peakDistortionFormula M L (⌊B⌋₊ : ℝ)`.
3. The constrained infimum over all peak-constrained causal strategies equals
   `peakDistortionFormula M L (⌊B⌋₊ : ℝ)` (which equals `peakDistortionFormula M L B` whenever
   `B` is an integer). -/
theorem theorem1_min_distortion_real {M L : ℕ} (hM : 0 < M) {B : ℝ} (hB : 0 ≤ B) :
    (∀ strat : CausalStrategy M L, WithinRealPeakCost strat B →
      peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤ strategyDistortion hM strat) ∧
    (WithinRealPeakCost (adaptiveBeamStrategy M L ⌊B⌋₊) B ∧
      strategyDistortion hM (adaptiveBeamStrategy M L ⌊B⌋₊) =
        peakDistortionFormula M L (⌊B⌋₊ : ℝ)) ∧
    sInf (strategyDistortion hM '' { strat : CausalStrategy M L | WithinRealPeakCost strat B }) =
      peakDistortionFormula M L (⌊B⌋₊ : ℝ) := by
  have hconv : ∀ strat : CausalStrategy M L, WithinRealPeakCost strat B →
      peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤ strategyDistortion hM strat :=
    fun strat hpeak ↦ converse_strategyDistortion hM strat hB hpeak
  have hfeas : WithinRealPeakCost (adaptiveBeamStrategy M L ⌊B⌋₊) B :=
    withinRealPeakCost_adaptiveBeamStrategy M L hB
  have hach : strategyDistortion hM (adaptiveBeamStrategy M L ⌊B⌋₊) =
      peakDistortionFormula M L (⌊B⌋₊ : ℝ) :=
    strategyDistortion_adaptiveBeamStrategy hM
  refine ⟨hconv, ⟨hfeas, hach⟩, ?_⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨peakDistortionFormula M L (⌊B⌋₊ : ℝ), ?_⟩
      ⟨adaptiveBeamStrategy M L ⌊B⌋₊, hfeas, hach⟩
    rintro y ⟨strat, hpeak, rfl⟩
    exact hconv strat hpeak
  · refine le_csInf ⟨strategyDistortion hM (adaptiveBeamStrategy M L ⌊B⌋₊),
      ⟨adaptiveBeamStrategy M L ⌊B⌋₊, hfeas, rfl⟩⟩ ?_
    rintro y ⟨strat, hpeak, rfl⟩
    exact hconv strat hpeak

/-- **Theorem 1 (Multi-Block Minimum Distortion Characterization)**:
For any `0 < M`, `0 < ℓ`, `L : ℕ`, finite message alphabet `W` with distribution `pW`,
and real peak budget `B ≥ 0`:
1. Every peak-constrained `WithinBlockEncoder` `enc` and state estimator `q` satisfies
   `peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤ avgBlockDistortion hM pW enc hammingOneHotDist q`.
2. `adaptiveMultiBlockEncoder W M L ℓ ⌊B⌋₊` satisfies the real peak cost constraint `B`
   and paired with `bayesBlockEstimator` achieves exact average per-block distortion
   `peakDistortionFormula M L (⌊B⌋₊ : ℝ)`.
3. The constrained infimum of `avgBlockDistortion` over all peak-constrained
   `WithinBlockEncoder`s and estimators `q` equals `peakDistortionFormula M L (⌊B⌋₊ : ℝ)`. -/
theorem theorem1_multiBlock_min_distortion {W : Type*} [Fintype W] {M L ℓ : ℕ}
    (hM : 0 < M) (hℓ : 0 < ℓ) (pW : PMF W) {B : ℝ} (hB : 0 ≤ B) :
    (∀ (enc : WithinBlockEncoder W M L ℓ),
      (∀ i j w yPrev x, x ∈ (enc.encode i j w yPrev).support → (inputCost x : ℝ) ≤ B) →
      ∀ q, peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤
        avgBlockDistortion hM pW enc hammingOneHotDist q) ∧
    ((∀ i j w yPrev x,
        x ∈ ((adaptiveMultiBlockEncoder W M L ℓ ⌊B⌋₊).encode i j w yPrev).support →
          (inputCost x : ℝ) ≤ B) ∧
      avgBlockDistortion hM pW (adaptiveMultiBlockEncoder W M L ℓ ⌊B⌋₊)
        hammingOneHotDist
        (@bayesBlockEstimator M L ℓ (OneHotState M) _
          ⟨oneHotStateEquivFin M ⟨0, hM⟩⟩ hammingOneHotDist) =
        peakDistortionFormula M L (⌊B⌋₊ : ℝ)) ∧
    sInf { v : ℝ | ∃ (enc : WithinBlockEncoder W M L ℓ) (q : _),
        (∀ i j w yPrev x, x ∈ (enc.encode i j w yPrev).support → (inputCost x : ℝ) ≤ B) ∧
        avgBlockDistortion hM pW enc hammingOneHotDist q = v } =
      peakDistortionFormula M L (⌊B⌋₊ : ℝ) := by
  have hconv : ∀ (enc : WithinBlockEncoder W M L ℓ),
      (∀ i j w yPrev x, x ∈ (enc.encode i j w yPrev).support → (inputCost x : ℝ) ≤ B) →
      ∀ q, peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤
        avgBlockDistortion hM pW enc hammingOneHotDist q :=
    fun enc henc q ↦ converse_avgBlockDistortion hM hℓ pW enc hB henc q
  have hfeas : ∀ i j w yPrev x,
      x ∈ ((adaptiveMultiBlockEncoder W M L ℓ ⌊B⌋₊).encode i j w yPrev).support →
        (inputCost x : ℝ) ≤ B :=
    fun i j w yPrev x hx ↦ (Nat.le_floor_iff hB).mp
      (adaptiveMultiBlockEncoder_withinPeakCost W M L ℓ ⌊B⌋₊ i j w yPrev x hx)
  have hach :
      avgBlockDistortion hM pW (adaptiveMultiBlockEncoder W M L ℓ ⌊B⌋₊)
        hammingOneHotDist
        (@bayesBlockEstimator M L ℓ (OneHotState M) _
          ⟨oneHotStateEquivFin M ⟨0, hM⟩⟩ hammingOneHotDist) =
        peakDistortionFormula M L (⌊B⌋₊ : ℝ) :=
    avgBlockDistortion_adaptiveMultiBlockEncoder hM hℓ pW ⌊B⌋₊
  refine ⟨hconv, ⟨hfeas, hach⟩, ?_⟩
  let qStar := @bayesBlockEstimator M L ℓ (OneHotState M) _
    ⟨oneHotStateEquivFin M ⟨0, hM⟩⟩ hammingOneHotDist
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨peakDistortionFormula M L (⌊B⌋₊ : ℝ), ?_⟩
      ⟨adaptiveMultiBlockEncoder W M L ℓ ⌊B⌋₊, qStar, hfeas, hach⟩
    rintro v ⟨enc, q, henc, rfl⟩
    exact hconv enc henc q
  · refine le_csInf ⟨peakDistortionFormula M L (⌊B⌋₊ : ℝ),
      ⟨adaptiveMultiBlockEncoder W M L ℓ ⌊B⌋₊, qStar, hfeas, hach⟩⟩ ?_
    rintro v ⟨enc, q, henc, rfl⟩
    exact hconv enc henc q

/-! ### Divisible-Schedule Section III-B Identities -/

/-- Integer remaining candidate set cardinality along the all-zero feedback trajectory. -/
@[expose] def intOptRem (M B : ℕ) : ℕ → ℕ
  | 0 => M
  | j + 1 => intOptRem M B j - min B (intOptRem M B j / 2)

/-- Integer beam allocation sequence `c_j = min(B, intOptRem M B j / 2)` along the all-zero
feedback trajectory. -/
@[expose] def intOptSeq (M B j : ℕ) : ℕ :=
  min B (intOptRem M B j / 2)

/-- Evaluates `intOptRem` at `0`. -/
@[simp, grind =]
theorem intOptRem_zero (M B : ℕ) : intOptRem M B 0 = M := rfl

/-- Evaluates `intOptRem` at `j + 1`. -/
theorem intOptRem_succ (M B j : ℕ) :
    intOptRem M B (j + 1) = intOptRem M B j - intOptSeq M B j := rfl

/-- Evaluates `intOptSeq`. -/
lemma intOptSeq_def (M B j : ℕ) :
    intOptSeq M B j = min B (intOptRem M B j / 2) := rfl

/-- Conservation of integer candidate cardinality along the all-zero feedback path:
`(∑ k ∈ Finset.range j, intOptSeq M B k) + intOptRem M B j = M`. -/
theorem sum_intOptSeq_add_intOptRem (M B j : ℕ) :
    (∑ k ∈ Finset.range j, intOptSeq M B k) + intOptRem M B j = M := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle : intOptSeq M B j ≤ intOptRem M B j :=
      le_trans (Nat.min_le_right _ _) (Nat.div_le_self _ 2)
    rw [Finset.sum_range_succ, intOptRem_succ]
    omega

/-- Along the all-zero feedback prefix `allZeroSeq j`, `adaptiveCand M B j` has cardinality
`intOptRem M B j`. -/
theorem card_adaptiveCand_allZero (M B : ℕ) :
    ∀ j : ℕ, (adaptiveCand M B j (allZeroSeq j)).card = intOptRem M B j
  | 0 => by simp [adaptiveCand, adaptiveCandFrom]
  | j + 1 => by
    have ih := card_adaptiveCand_allZero M B j
    have hy : (allZeroSeq (j + 1)) = vecSnoc (allZeroSeq j) 0 := by
      funext r
      refine Fin.lastCases ?_ ?_ r
      · rw [vecSnoc_last, allZeroSeq_apply]
      · intro r'
        rw [vecSnoc_castSucc, allZeroSeq_apply, allZeroSeq_apply]
    rw [adaptiveCand, hy, adaptiveCandFrom_snoc]
    simp only [Fin.reduceEq, ↓reduceIte]
    have hsub :=
      activeBeams_adaptiveInput_subset (K := B) (adaptiveCandFrom M B j Finset.univ (allZeroSeq j))
    rw [Finset.card_sdiff_of_subset hsub, card_activeBeams_adaptiveInput]
    change (adaptiveCand M B j (allZeroSeq j)).card -
      min B ((adaptiveCand M B j (allZeroSeq j)).card / 2) = intOptRem M B (j + 1)
    rw [ih, intOptRem_succ, intOptSeq_def]

private lemma card_adaptiveCandFrom_tail {M B : ℕ} :
    ∀ (t : ℕ) (S : Finset (Fin M)) (yTail : Fin t → Fin 2),
      2 ^ t ∣ S.card →
      S.card ≤ B →
      (adaptiveCandFrom M B t S yTail).card = S.card / 2 ^ t
  | 0, S, _, _, _ => by simp [adaptiveCandFrom]
  | t + 1, S, yTail, hdvd, hSB => by
    have h2S : 2 ∣ S.card := dvd_trans ⟨2 ^ t, by rw [pow_succ']⟩ hdvd
    have hmin : min B (S.card / 2) = S.card / 2 :=
      Nat.min_eq_right (le_trans (Nat.div_le_self S.card 2) hSB)
    let S' : Finset (Fin M) :=
      if yTail 0 = 1 then activeBeams (adaptiveInput M B S)
      else S \ activeBeams (adaptiveInput M B S)
    have hS'_card : S'.card = S.card / 2 := by
      dsimp only [S']
      split_ifs
      · rw [card_activeBeams_adaptiveInput, hmin]
      · rw [Finset.card_sdiff_of_subset (activeBeams_adaptiveInput_subset S),
          card_activeBeams_adaptiveInput, hmin]
        omega
    have hSB' : S'.card ≤ B := by
      rw [hS'_card]
      exact le_trans (Nat.div_le_self S.card 2) hSB
    have hdvd' : 2 ^ t ∣ S'.card := by
      rw [hS'_card]
      have hpow : 2 * 2 ^ t ∣ S.card := by
        rw [← pow_succ']
        exact hdvd
      exact Nat.dvd_div_of_mul_dvd hpow
    have hstep : adaptiveCandFrom M B (t + 1) S yTail =
        adaptiveCandFrom M B t S' (Fin.tail yTail) := rfl
    rw [hstep, card_adaptiveCandFrom_tail t S' (Fin.tail yTail) hdvd' hSB', hS'_card,
      Nat.div_div_eq_div_mul, ← pow_succ']

/-- Divisible-schedule Section III-B first-hit candidate-set cardinality identity
\eqref{eq:betaj-i}: when `2 ^ (L - 1 - k.1) ∣ intOptSeq M B k.1`, for every first-hit output
sequence `ySeq ∈ firstHitSeqs L k`,
$|\mathcal{B}_{y^L}(\underline{x}^L)| = c_k / 2^{L - 1 - k}$. -/
theorem divisible_card_candidateBeams_firstHit {M L B : ℕ} (k : Fin L)
    (hdvd : 2 ^ (L - 1 - k.1) ∣ intOptSeq M B k.1)
    {ySeq : Fin L → Fin 2} (hy : ySeq ∈ firstHitSeqs L k) :
    ((candidateBeams (adaptiveBlockInputs M L B ySeq) ySeq).card : ℝ) =
      (intOptSeq M B k.1 : ℝ) / (2 : ℝ) ^ (L - 1 - k.1) := by
  obtain ⟨hzero, hone⟩ := (mem_firstHitSeqs k ySeq).mp hy
  rw [candidateBeams_adaptiveBlockInputs]
  have hprefix :
      adaptiveCandFrom M B (k.1 + 1) Finset.univ
        (fun r : Fin (k.1 + 1) ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_of_lt k.2)⟩) =
      activeBeams (adaptiveInput M B (adaptiveCand M B k.1 (allZeroSeq k.1))) := by
    have hsnoc :
        (fun r : Fin (k.1 + 1) ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_of_lt k.2)⟩) =
        vecSnoc (allZeroSeq k.1) 1 := by
      funext r
      refine Fin.lastCases ?_ ?_ r
      · rw [vecSnoc_last]
        exact hone
      · intro r'
        rw [vecSnoc_castSucc, allZeroSeq_apply]
        exact hzero ⟨r'.1, lt_trans r'.2 k.2⟩ r'.2
    rw [hsnoc, adaptiveCandFrom_snoc]
    simp [adaptiveCand]
  have hsplit_L : ∀ (t : ℕ) (ht : k.1 + 1 + t ≤ L) (S : Finset (Fin M)),
      (∀ (yInit : Fin (k.1 + 1) → Fin 2),
        (∀ r : Fin (k.1 + 1), yInit r = ySeq ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_of_lt k.2)⟩) →
        adaptiveCandFrom M B (k.1 + 1) Finset.univ yInit = S) →
      adaptiveCandFrom M B (k.1 + 1 + t) Finset.univ
        (fun r : Fin (k.1 + 1 + t) ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 ht⟩) =
      adaptiveCandFrom M B t S (fun r : Fin t ↦ ySeq ⟨k.1 + 1 + r.1, by omega⟩) := by
    intro t
    induction t with
    | zero =>
      intro ht S hS
      exact hS _ (fun _ ↦ rfl)
    | succ t ih =>
      intro ht S hS
      have ht' : k.1 + 1 + t ≤ L := Nat.le_of_lt ht
      have harg1 :
          (fun r : Fin ((k.1 + 1 + t) + 1) ↦
            ySeq ⟨r.1, lt_of_lt_of_le r.2 ((Nat.add_assoc (k.1 + 1) t 1).symm ▸ ht)⟩) =
          vecSnoc (fun r : Fin (k.1 + 1 + t) ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 ht'⟩)
            (ySeq ⟨k.1 + 1 + t, by omega⟩) := by
        funext r
        refine Fin.lastCases ?_ ?_ r
        · simp only [vecSnoc_last, Fin.val_last]
        · intro r'
          simp only [vecSnoc_castSucc]
          rfl
      have harg2 :
          (fun r : Fin (t + 1) ↦ ySeq ⟨k.1 + 1 + r.1, by omega⟩) =
          vecSnoc (fun r : Fin t ↦ ySeq ⟨k.1 + 1 + r.1, by omega⟩)
            (ySeq ⟨k.1 + 1 + t, by omega⟩) := by
        funext r
        refine Fin.lastCases ?_ ?_ r
        · simp only [vecSnoc_last, Fin.val_last]
        · intro r'
          simp only [vecSnoc_castSucc]
          rfl
      have hfun : ∀ (n1 n2 : ℕ) (hn : n1 = n2) (hle1 : n1 ≤ L) (hle2 : n2 ≤ L),
          adaptiveCandFrom M B n1 Finset.univ
            (fun r : Fin n1 ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 hle1⟩) =
          adaptiveCandFrom M B n2 Finset.univ
            (fun r : Fin n2 ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 hle2⟩) := by
        rintro n1 n2 rfl hle1 hle2
        rfl
      rw [hfun _ _ (Nat.add_assoc (k.1 + 1) t 1).symm ht
          ((Nat.add_assoc (k.1 + 1) t 1).symm ▸ ht),
        harg1, adaptiveCandFrom_snoc, ih ht' S hS, harg2, adaptiveCandFrom_snoc]
  have hS_eq :
      adaptiveCandFrom M B L Finset.univ ySeq =
      adaptiveCandFrom M B (L - 1 - k.1)
        (activeBeams (adaptiveInput M B (adaptiveCand M B k.1 (allZeroSeq k.1))))
        (fun r : Fin (L - 1 - k.1) ↦ ySeq ⟨k.1 + 1 + r.1, by omega⟩) := by
    have hL_eq : k.1 + 1 + (L - 1 - k.1) = L := by omega
    have hres := hsplit_L (L - 1 - k.1) (le_of_eq hL_eq)
      (activeBeams (adaptiveInput M B (adaptiveCand M B k.1 (allZeroSeq k.1))))
      (fun yInit hyInit ↦ by
        have hy_eq : yInit =
            fun r : Fin (k.1 + 1) ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 (Nat.succ_le_of_lt k.2)⟩ :=
          funext hyInit
        rw [hy_eq, hprefix])
    have hcast : ∀ (n : ℕ) (hn : n = L) (hle : n ≤ L),
        adaptiveCandFrom M B n Finset.univ (fun r : Fin n ↦ ySeq ⟨r.1, lt_of_lt_of_le r.2 hle⟩) =
        adaptiveCandFrom M B L Finset.univ ySeq := by
      rintro n rfl hle
      rfl
    rwa [hcast _ hL_eq (le_of_eq hL_eq)] at hres
  rw [hS_eq]
  set S₁ := activeBeams (adaptiveInput M B (adaptiveCand M B k.1 (allZeroSeq k.1)))
  have hS₁_card : S₁.card = intOptSeq M B k.1 := by
    rw [card_activeBeams_adaptiveInput, card_adaptiveCand_allZero, intOptSeq_def]
  have hS₁_B : S₁.card ≤ B := by
    rw [hS₁_card, intOptSeq_def]
    exact Nat.min_le_left _ _
  rw [card_adaptiveCandFrom_tail (L - 1 - k.1) S₁ _ (hS₁_card ▸ hdvd) hS₁_B, hS₁_card]
  have hcast_div :
      ((intOptSeq M B k.1 / 2 ^ (L - 1 - k.1) : ℕ) : ℝ) =
      (intOptSeq M B k.1 : ℝ) / (2 : ℝ) ^ (L - 1 - k.1) := by
    rw [Nat.cast_div hdvd (by positivity)]
    norm_num
  exact hcast_div

/-- Divisible-schedule Section III-B first-hit probability identity \eqref{eq:betaj-i}:
when `2 ^ (L - 1 - k.1) ∣ intOptSeq M B k.1`, `firstHitMass (adaptiveBeamStrategy M L B) k`
equals `intOptSeq M B k.1`. -/
theorem divisible_firstHitMass_eq {M L B : ℕ} (k : Fin L)
    (hdvd : 2 ^ (L - 1 - k.1) ∣ intOptSeq M B k.1) :
    firstHitMass (adaptiveBeamStrategy M L B) k = (intOptSeq M B k.1 : ℝ) := by
  rw [firstHitMass_def]
  have hterm : ∀ ySeq ∈ firstHitSeqs L k,
      (∑ xSeq : Fin L → InputVec M,
        causalCondProb (adaptiveBeamStrategy M L B) xSeq ySeq *
          ((candidateBeams xSeq ySeq).card : ℝ)) =
      (intOptSeq M B k.1 : ℝ) / (2 : ℝ) ^ (L - 1 - k.1) := by
    intro ySeq hy
    simp_rw [causalCondProb_adaptiveBeamStrategy]
    have hsum :
        (∑ xSeq : Fin L → InputVec M,
          (if xSeq = adaptiveBlockInputs M L B ySeq then (1 : ℝ) else 0) *
            ((candidateBeams xSeq ySeq).card : ℝ)) =
        ∑ xSeq : Fin L → InputVec M,
          if adaptiveBlockInputs M L B ySeq = xSeq then
            ((candidateBeams (adaptiveBlockInputs M L B ySeq) ySeq).card : ℝ)
          else 0 := by
      refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      split_ifs with h1 h2 h2
      · subst h1
        rw [one_mul]
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · rw [zero_mul]
    rw [hsum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact divisible_card_candidateBeams_firstHit k hdvd hy
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_firstHitSeqs, nsmul_eq_mul]
  have hpow_ne : (2 : ℝ) ^ (L - 1 - k.1) ≠ 0 := by positivity
  push_cast
  field_simp [hpow_ne]

/-- Section III-B all-zero surviving candidate cardinality identity \eqref{eq:remaining-set}:
`(candidateBeams (adaptiveBlockInputs M L B (allZeroSeq L)) (allZeroSeq L)).card =
M - ∑ k : Fin L, intOptSeq M B k.1`. -/
theorem card_candidateBeams_adaptive_allZero (M L B : ℕ) :
    (candidateBeams (adaptiveBlockInputs M L B (allZeroSeq L)) (allZeroSeq L)).card =
      M - ∑ k : Fin L, intOptSeq M B k.1 := by
  rw [candidateBeams_adaptiveBlockInputs, ← adaptiveCand, card_adaptiveCand_allZero]
  have hsum := sum_intOptSeq_add_intOptRem M B L
  rw [← Fin.sum_univ_eq_sum_range] at hsum
  omega

/-- Section III-B all-zero output probability identity \eqref{eq:remaining-set}:
$\sum_{\underline{x}^L} P_{\underline{X}^L, Y^L}(\underline{x}^L, 0^L) =
1 - \frac{\sum_{k=0}^{L-1} c_k^{\mathrm{int}}}{M}$ for `adaptiveBeamStrategy M L B`. -/
theorem allZeroMass_adaptiveBeamStrategy {M L B : ℕ} (hM : 0 < M) :
    (∑ xSeq : Fin L → InputVec M,
      (singleBlockXYPMF hM (adaptiveBeamStrategy M L B) (xSeq, allZeroSeq L)).toReal) =
      1 - (∑ k : Fin L, (intOptSeq M B k.1 : ℝ)) / (M : ℝ) := by
  simp_rw [toReal_singleBlockXYPMF_eq_card_mul, causalCondProb_adaptiveBeamStrategy]
  have hsum :
      (∑ xSeq : Fin L → InputVec M,
        ((candidateBeams xSeq (allZeroSeq L)).card : ℝ) / (M : ℝ) *
          if xSeq = adaptiveBlockInputs M L B (allZeroSeq L) then 1 else 0) =
      ∑ xSeq : Fin L → InputVec M,
        if adaptiveBlockInputs M L B (allZeroSeq L) = xSeq then
          ((candidateBeams (adaptiveBlockInputs M L B (allZeroSeq L)) (allZeroSeq L)).card : ℝ) /
            (M : ℝ)
        else 0 := by
    refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
    split_ifs with h1 h2 h2
    · subst h1
      rw [mul_one]
    · exact False.elim (h2 h1.symm)
    · exact False.elim (h1 h2.symm)
    · rw [mul_zero]
  rw [hsum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    card_candidateBeams_adaptive_allZero]
  have hsum_le : ∑ k : Fin L, intOptSeq M B k.1 ≤ M := by
    have hsum_eq := sum_intOptSeq_add_intOptRem M B L
    rw [← Fin.sum_univ_eq_sum_range] at hsum_eq
    omega
  rw [Nat.cast_sub hsum_le, Nat.cast_sum]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM_ne]

end Papers.arxiv_2305_00544
