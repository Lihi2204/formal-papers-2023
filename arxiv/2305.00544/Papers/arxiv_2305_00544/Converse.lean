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

public import Papers.arxiv_2305_00544.Distortion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# First-Hit Output Sequences and Information-Theoretic Converse

First-hit output sequences $\beta_k^L$, first-hit state mass $c_k$, peak budget bound
$c_k \le B_{\mathrm{peak}}$, and the information-theoretic converse lower bound on minimum state
estimation distortion under peak input cost constraints.

## Main declarations

- `Papers.«arxiv-2305.00544».allZeroSeq`, `Papers.«arxiv-2305.00544».firstHitSeqs`,
  `Papers.«arxiv-2305.00544».card_firstHitSeqs`: all-zero output sequence $0^L$ and first-hit
  output sets $\beta_k^L$ of cardinality $2^{L-1-k}$.
- `Papers.«arxiv-2305.00544».firstHitMass`,
  `Papers.«arxiv-2305.00544».firstHitMass_eq_card_mul_marginal`,
  `Papers.«arxiv-2305.00544».sum_allZero_candidateBeams_eq`: first-hit mass
  $c_k = M \sum_{y^L \in \beta_k^L} P_{Y^L}(y^L)$ and total state mass conservation.
- `Papers.«arxiv-2305.00544».firstHitMass_le_peak`,
  `Papers.«arxiv-2305.00544».firstHitMass_le_realPeak`: peak cost bound
  $c_k \le \lfloor B_{\mathrm{peak}} \rfloor \le B_{\mathrm{peak}}$ for any causal feedback
  strategy.
- `Papers.«arxiv-2305.00544».converse_strategyDistortion_nat`,
  `Papers.«arxiv-2305.00544».converse_strategyDistortion`,
  `Papers.«arxiv-2305.00544».converse_avgBlockDistortion`,
  `Papers.«arxiv-2305.00544».converse_generalAvgBlockDistortion`: converse lower bound
  $D(B_{\mathrm{peak}}) \le \Delta^{(\ell)}$ across all peak-constrained encoders and estimators.

## Source correspondence

Corresponds to Section III-A (`\label{sub:minimumdistortion}`, equations
`\eqref{def:ck}`–`\eqref{eq:peak-ck}` and `\eqref{eq:convex}`–`\eqref{eq:peak-D-result}`) of
`ITW2023SL_v3.tex` (`arXiv:2305.00544v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00544

open scoped BigOperators

/-! ### First-Hit Output Sequences and Mass Conservation -/

/-- All-zero block output sequence $0^L \in \{0,1\}^L$. -/
@[expose] def allZeroSeq (L : ℕ) : Fin L → Fin 2 := fun _ ↦ 0

/-- Evaluates `allZeroSeq` at index `j`. -/
@[simp, grind =]
theorem allZeroSeq_apply (L : ℕ) (j : Fin L) : allZeroSeq L j = 0 := rfl

/-- Set $\beta_k^L$ of length-`L` binary output sequences whose first `1` occurs at index
`k : Fin L` (0-indexed; corresponds to $k+1$ in 1-indexed notation). -/
@[expose] def firstHitSeqs (L : ℕ) (k : Fin L) : Finset (Fin L → Fin 2) :=
  Finset.univ.filter fun ySeq ↦ (∀ r : Fin L, r.1 < k.1 → ySeq r = 0) ∧ ySeq k = 1

/-- Membership characterization for `firstHitSeqs L k`. -/
@[simp, grind =]
theorem mem_firstHitSeqs {L : ℕ} (k : Fin L) (ySeq : Fin L → Fin 2) :
    ySeq ∈ firstHitSeqs L k ↔ (∀ r : Fin L, r.1 < k.1 → ySeq r = 0) ∧ ySeq k = 1 := by
  simp [firstHitSeqs]

private def mkFirstHit (L : ℕ) (k : Fin L) (tail : Fin (L - 1 - k.1) → Fin 2) :
    Fin L → Fin 2 :=
  fun j ↦
    if _ : j.1 < k.1 then 0
    else if _ : j.1 = k.1 then 1
    else tail ⟨j.1 - (k.1 + 1), by omega⟩

private def firstHitEquiv (L : ℕ) (k : Fin L) :
    (Fin (L - 1 - k.1) → Fin 2) ≃ ↥(firstHitSeqs L k) where
  toFun tail := ⟨mkFirstHit L k tail, (mem_firstHitSeqs k (mkFirstHit L k tail)).mpr
    ⟨fun r hr ↦ by simp [mkFirstHit, hr], by simp [mkFirstHit]⟩⟩
  invFun ySeq := fun r ↦ ySeq.1 ⟨k.1 + 1 + r.1, by omega⟩
  left_inv tail := by
    funext r
    simp only [mkFirstHit]
    split_ifs
    · omega
    · omega
    · exact congrArg tail (Fin.ext (by dsimp only; omega))
  right_inv ySeq := by
    refine Subtype.ext (funext fun j ↦ ?_)
    obtain ⟨hzero, hone⟩ := (mem_firstHitSeqs k ySeq.1).mp ySeq.2
    simp only [mkFirstHit]
    split_ifs
    · exact (hzero j ‹_›).symm
    · have hj : j = k := Fin.ext ‹_›
      rw [hj, hone]
    · exact congrArg ySeq.1 (Fin.ext (by dsimp only; omega))

/-- Cardinality of $\beta_k^L$: `(firstHitSeqs L k).card = 2 ^ (L - 1 - k.1)`. -/
@[simp]
theorem card_firstHitSeqs (L : ℕ) (k : Fin L) :
    (firstHitSeqs L k).card = 2 ^ (L - 1 - k.1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (firstHitEquiv L k).symm,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Partitions sums over `Fin L → Fin 2` into `firstHitSeqs L k` (`k : Fin L`) and
`allZeroSeq L`. -/
theorem sum_firstHitSeqs_add_allZero (L : ℕ) (f : (Fin L → Fin 2) → ℝ) :
    (∑ ySeq : Fin L → Fin 2, f ySeq) =
      (∑ k : Fin L, ∑ ySeq ∈ firstHitSeqs L k, f ySeq) + f (allZeroSeq L) := by
  classical
  let hitUnion : Finset (Fin L → Fin 2) := Finset.univ.biUnion (firstHitSeqs L)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) (firstHitSeqs L) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (firstHitSeqs L k₁) (firstHitSeqs L k₂)
    rw [Finset.disjoint_left]
    intro ySeq hy₁ hy₂
    obtain ⟨hz₁, ho₁⟩ := (mem_firstHitSeqs k₁ ySeq).mp hy₁
    obtain ⟨hz₂, ho₂⟩ := (mem_firstHitSeqs k₂ ySeq).mp hy₂
    rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
    · have h0 := hz₂ k₁ hlt
      rw [ho₁] at h0
      exact absurd h0 (by decide)
    · exact hne (Fin.ext heq)
    · have h0 := hz₁ k₂ hgt
      rw [ho₂] at h0
      exact absurd h0 (by decide)
  have hunion : (∑ ySeq ∈ hitUnion, f ySeq) = ∑ k : Fin L, ∑ ySeq ∈ firstHitSeqs L k, f ySeq :=
    Finset.sum_biUnion fun k₁ hk₁ k₂ hk₂ hne ↦ hdisj hk₁ hk₂ hne
  have hnmem : allZeroSeq L ∉ hitUnion := by
    rw [Finset.mem_biUnion]
    rintro ⟨k, _, hk⟩
    have ho := ((mem_firstHitSeqs k (allZeroSeq L)).mp hk).2
    simp at ho
  have huniv : (Finset.univ : Finset (Fin L → Fin 2)) = insert (allZeroSeq L) hitUnion := by
    ext ySeq
    simp only [Finset.mem_univ, Finset.mem_insert, hitUnion, Finset.mem_biUnion, true_and,
      true_iff]
    by_cases hall : ∀ j : Fin L, ySeq j = 0
    · left
      funext j
      exact hall j
    · right
      push Not at hall
      have hex : ∃ n : ℕ, ∃ hn : n < L, ySeq ⟨n, hn⟩ ≠ 0 := by
        obtain ⟨j, hj⟩ := hall
        exact ⟨j.1, j.2, hj⟩
      let k₀ : ℕ := Nat.find hex
      have hk₀_spec : ∃ hn : k₀ < L, ySeq ⟨k₀, hn⟩ ≠ 0 := Nat.find_spec hex
      obtain ⟨hk₀, hne₀⟩ := hk₀_spec
      let k : Fin L := ⟨k₀, hk₀⟩
      refine ⟨k, (mem_firstHitSeqs k ySeq).mpr ⟨?_, ?_⟩⟩
      · intro r hr
        by_contra hr0
        have hmin := Nat.find_min hex hr
        exact hmin ⟨r.2, hr0⟩
      · have hlt2 : (ySeq k).1 < 2 := (ySeq k).isLt
        have hval0 : (ySeq k).1 ≠ 0 := fun h0 ↦ hne₀ (Fin.ext h0)
        exact Fin.ext (by omega)
  rw [huniv, Finset.sum_insert hnmem, hunion, add_comm]

/-- First-hit mass $c_k = M \sum_{y^L \in \beta_k^L} P_{Y^L}(y^L)$ from \eqref{def:ck} and
\eqref{eq:cj-B}. -/
@[expose] def firstHitMass {M L : ℕ} (strat : CausalStrategy M L) (k : Fin L) : ℝ :=
  ∑ ySeq ∈ firstHitSeqs L k, ∑ xSeq : Fin L → InputVec M,
    causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ)

/-- Definitional unfolding of `firstHitMass`. -/
lemma firstHitMass_def {M L : ℕ} (strat : CausalStrategy M L) (k : Fin L) :
    firstHitMass strat k =
      ∑ ySeq ∈ firstHitSeqs L k, ∑ xSeq : Fin L → InputVec M,
        causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ) := rfl

/-- Non-negativity of `firstHitMass`. -/
@[simp]
theorem firstHitMass_nonneg {M L : ℕ} (strat : CausalStrategy M L) (k : Fin L) :
    0 ≤ firstHitMass strat k :=
  Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (causalCondProb_nonneg _ _ _) (Nat.cast_nonneg _)

/-- Exact marginal probability identity \eqref{def:ck} relating `firstHitMass` to
`singleBlockXYPMF`. -/
theorem firstHitMass_eq_card_mul_marginal {M L : ℕ} (hM : 0 < M)
    (strat : CausalStrategy M L) (k : Fin L) :
    firstHitMass strat k =
      (M : ℝ) * ∑ ySeq ∈ firstHitSeqs L k, ∑ xSeq : Fin L → InputVec M,
        (singleBlockXYPMF hM strat (xSeq, ySeq)).toReal := by
  rw [firstHitMass_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ySeq _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
  rw [toReal_singleBlockXYPMF_eq_card_mul]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hM_ne]

/-- Conservation of total state mass \eqref{def:ck-0}:
$$\sum_{\underline{x}^L} P_{\underline{X}^L \| Y^{L-1}}(\underline{x}^L \| 0^{L-1})
|\mathcal{B}_{0^L}(\underline{x}^L)| = M - \sum_{k=0}^{L-1} c_k.$$ -/
theorem sum_allZero_candidateBeams_eq {M L : ℕ} (hM : 0 < M) (strat : CausalStrategy M L) :
    (∑ xSeq : Fin L → InputVec M,
      causalCondProb strat xSeq (allZeroSeq L) *
        ((candidateBeams xSeq (allZeroSeq L)).card : ℝ)) =
      (M : ℝ) - ∑ k : Fin L, firstHitMass strat k := by
  have htotal :
      (∑ ySeq : Fin L → Fin 2, ∑ xSeq : Fin L → InputVec M,
        causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ)) = (M : ℝ) := by
    have hrew : ∀ ySeq xSeq,
        causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ) =
          (M : ℝ) * (singleBlockXYPMF hM strat (xSeq, ySeq)).toReal := by
      intro ySeq xSeq
      rw [toReal_singleBlockXYPMF_eq_card_mul]
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      field_simp [hM_ne]
    simp_rw [hrew, ← Finset.mul_sum]
    have hxy_one : (∑ ySeq : Fin L → Fin 2, ∑ xSeq : Fin L → InputVec M,
        (singleBlockXYPMF hM strat (xSeq, ySeq)).toReal) = 1 := by
      rw [Finset.sum_comm]
      simpa [Fintype.sum_prod_type] using pmf_sum_toReal_eq_one (singleBlockXYPMF hM strat)
    rw [hxy_one, mul_one]
  have hsplit := sum_firstHitSeqs_add_allZero L
    (fun ySeq ↦ ∑ xSeq : Fin L → InputVec M,
      causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ))
  simp_rw [← firstHitMass_def] at hsplit
  linarith

/-! ### Peak Cost Bound on First-Hit Masses -/

private lemma candidateBeams_snoc_eq_filter {M L : ℕ}
    (xInit : Fin L → InputVec M) (xLast : InputVec M)
    (yInit : Fin L → Fin 2) (yLast : Fin 2) :
    candidateBeams (vecSnoc xInit xLast) (vecSnoc yInit yLast) =
      (candidateBeams xInit yInit).filter fun m ↦ xLast m = yLast := by
  ext m
  simp only [mem_candidateBeams, Finset.mem_filter]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := h j.castSucc
      rwa [vecSnoc_castSucc, vecSnoc_castSucc] at hj
    · have hl := h (Fin.last L)
      rwa [vecSnoc_last, vecSnoc_last] at hl
  · rintro ⟨hinit, hlast⟩
    refine Fin.lastCases ?_ ?_
    · rwa [vecSnoc_last, vecSnoc_last]
    · intro j
      rw [vecSnoc_castSucc, vecSnoc_castSucc]
      exact hinit j

private lemma sum_fin_two_card_candidateBeams_snoc {M L : ℕ}
    (xInit : Fin L → InputVec M) (xLast : InputVec M) (yInit : Fin L → Fin 2) :
    (∑ yLast : Fin 2,
      ((candidateBeams (vecSnoc xInit xLast) (vecSnoc yInit yLast)).card : ℝ)) =
      ((candidateBeams xInit yInit).card : ℝ) := by
  rw [Fin.sum_univ_two, candidateBeams_snoc_eq_filter, candidateBeams_snoc_eq_filter]
  have hdisj :
      Disjoint ((candidateBeams xInit yInit).filter fun m ↦ xLast m = 0)
        ((candidateBeams xInit yInit).filter fun m ↦ xLast m = 1) := by
    rw [Finset.disjoint_filter]
    intro m _ h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion :
      ((candidateBeams xInit yInit).filter fun m ↦ xLast m = 0) ∪
        ((candidateBeams xInit yInit).filter fun m ↦ xLast m = 1) =
        candidateBeams xInit yInit := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      rcases Fin.exists_fin_two.mp ⟨xLast m, rfl⟩ with h0 | h1
      · exact Or.inl ⟨hm, h0⟩
      · exact Or.inr ⟨hm, h1⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  exact_mod_cast hcard.symm

private lemma mem_firstHitSeqs_snoc_castSucc {L : ℕ} (k : Fin L)
    (yInit : Fin L → Fin 2) (yLast : Fin 2) :
    vecSnoc yInit yLast ∈ firstHitSeqs (L + 1) k.castSucc ↔ yInit ∈ firstHitSeqs L k := by
  simp only [mem_firstHitSeqs, vecSnoc_castSucc, Fin.val_castSucc]
  constructor
  · rintro ⟨hz, ho⟩
    refine ⟨fun r hr ↦ ?_, ho⟩
    have hr' := hz r.castSucc hr
    rwa [vecSnoc_castSucc] at hr'
  · rintro ⟨hz, ho⟩
    refine ⟨?_, ho⟩
    refine Fin.lastCases ?_ ?_
    · intro hlt
      simp only [Fin.val_last] at hlt
      omega
    · intro r hr
      rw [vecSnoc_castSucc]
      exact hz r hr

private lemma firstHitSeqs_last_eq_singleton (L : ℕ) :
    firstHitSeqs (L + 1) (Fin.last L) = {vecSnoc (allZeroSeq L) 1} := by
  ext ySeq
  rw [mem_firstHitSeqs, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, ho⟩
    apply funext
    refine Fin.lastCases ?_ ?_
    · rw [vecSnoc_last]
      exact ho
    · intro r
      rw [vecSnoc_castSucc, allZeroSeq_apply]
      exact hz r.castSucc r.2
  · intro hy
    subst hy
    refine ⟨?_, vecSnoc_last _ _⟩
    refine Fin.lastCases ?_ ?_
    · intro hlt
      simp only [Fin.val_last] at hlt
      omega
    · intro r _
      rw [vecSnoc_castSucc, allZeroSeq_apply]

/-- Causal prefix invariance of first-hit masses: extending a causal strategy by one extra step
preserves `firstHitMass` at every earlier hit index `k : Fin L`. -/
theorem firstHitMass_castSucc {M L : ℕ} (strat : CausalStrategy M (L + 1)) (k : Fin L) :
    firstHitMass strat k.castSucc = firstHitMass strat.init k := by
  rw [firstHitMass_def, firstHitMass_def]
  have hlhs_eq :
      (∑ ySeq ∈ firstHitSeqs (L + 1) k.castSucc, ∑ xSeq : Fin (L + 1) → InputVec M,
        causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ)) =
      ∑ ySeq : Fin (L + 1) → Fin 2,
        if ySeq ∈ firstHitSeqs (L + 1) k.castSucc then
          ∑ xSeq : Fin (L + 1) → InputVec M,
            causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ)
        else 0 := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem]
  have hrhs_eq :
      (∑ yInit ∈ firstHitSeqs L k, ∑ yLast : Fin 2, ∑ xSeq : Fin (L + 1) → InputVec M,
        causalCondProb strat xSeq (vecSnoc yInit yLast) *
          ((candidateBeams xSeq (vecSnoc yInit yLast)).card : ℝ)) =
      ∑ yInit : Fin L → Fin 2, ∑ yLast : Fin 2,
        if vecSnoc yInit yLast ∈ firstHitSeqs (L + 1) k.castSucc then
          ∑ xSeq : Fin (L + 1) → InputVec M,
            causalCondProb strat xSeq (vecSnoc yInit yLast) *
              ((candidateBeams xSeq (vecSnoc yInit yLast)).card : ℝ)
        else 0 := by
    have hstep1 : ∀ yInit : Fin L → Fin 2,
        (∑ yLast : Fin 2,
          if vecSnoc yInit yLast ∈ firstHitSeqs (L + 1) k.castSucc then
            ∑ xSeq : Fin (L + 1) → InputVec M,
              causalCondProb strat xSeq (vecSnoc yInit yLast) *
                ((candidateBeams xSeq (vecSnoc yInit yLast)).card : ℝ)
          else 0) =
        if yInit ∈ firstHitSeqs L k then
          ∑ yLast : Fin 2, ∑ xSeq : Fin (L + 1) → InputVec M,
            causalCondProb strat xSeq (vecSnoc yInit yLast) *
              ((candidateBeams xSeq (vecSnoc yInit yLast)).card : ℝ)
        else 0 := by
      intro yInit
      simp_rw [mem_firstHitSeqs_snoc_castSucc]
      split_ifs <;> simp
    simp_rw [hstep1, ← Finset.sum_filter, Finset.filter_univ_mem]
  rw [hlhs_eq, sum_fin_succ_eq_snoc L, ← hrhs_eq]
  refine Finset.sum_congr rfl fun yInit _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [sum_fin_succ_eq_snoc L]
  refine Finset.sum_congr rfl fun xInit _ ↦ ?_
  have hinner :
      (∑ xLast : InputVec M, ∑ yLast : Fin 2,
        causalCondProb strat (vecSnoc xInit xLast) (vecSnoc yInit yLast) *
          ((candidateBeams (vecSnoc xInit xLast) (vecSnoc yInit yLast)).card : ℝ)) =
      ∑ xLast : InputVec M,
        causalCondProb strat.init xInit yInit *
          (strat (Fin.last L) xInit yInit xLast).toReal *
          ((candidateBeams xInit yInit).card : ℝ) := by
    refine Finset.sum_congr rfl fun xLast _ ↦ ?_
    have hcond : ∀ yLast : Fin 2,
        causalCondProb strat (vecSnoc xInit xLast) (vecSnoc yInit yLast) =
          causalCondProb strat.init xInit yInit *
            (strat (Fin.last L) xInit yInit xLast).toReal := by
      intro yLast
      have hsnoc := causalCondProb_snoc strat xInit xLast (vecSnoc yInit yLast)
      have hinit_y : Fin.init (vecSnoc yInit yLast) = yInit := by
        funext r
        exact vecSnoc_castSucc yInit yLast r
      rwa [hinit_y] at hsnoc
    simp_rw [hcond, ← Finset.mul_sum, sum_fin_two_card_candidateBeams_snoc]
  rw [hinner]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, pmf_sum_toReal_eq_one (strat (Fin.last L) xInit yInit), one_mul]

private lemma WithinPeakCost.init {M L K : ℕ} {strat : CausalStrategy M (L + 1)}
    (hpeak : WithinPeakCost strat K) : WithinPeakCost strat.init K := by
  rw [withinPeakCost_def] at hpeak ⊢
  intro j xPrev yPrev x hx
  exact hpeak j.castSucc xPrev yPrev x hx

/-- Peak cost upper bound `firstHitMass strat k ≤ K` (\eqref{eq:peak-ck}) for every integer peak
budget constraint `WithinPeakCost strat K`. -/
theorem firstHitMass_le_peak {M : ℕ} :
    ∀ {L K : ℕ} (strat : CausalStrategy M L),
      WithinPeakCost strat K → ∀ k : Fin L, firstHitMass strat k ≤ (K : ℝ)
  | 0, _, _, _, k => k.elim0
  | L + 1, K, strat, hpeak, k => by
    refine Fin.lastCases ?_ ?_ k
    · rw [firstHitMass_def, firstHitSeqs_last_eq_singleton, Finset.sum_singleton,
        sum_fin_succ_eq_snoc L]
      have hinit_y : Fin.init (vecSnoc (allZeroSeq L) (1 : Fin 2)) = allZeroSeq L := by
        funext r
        exact vecSnoc_castSucc (allZeroSeq L) (1 : Fin 2) r
      have hstep : ∀ xInit : Fin L → InputVec M,
          (∑ xLast : InputVec M,
            causalCondProb strat (vecSnoc xInit xLast) (vecSnoc (allZeroSeq L) 1) *
              ((candidateBeams (vecSnoc xInit xLast)
                (vecSnoc (allZeroSeq L) 1)).card : ℝ)) ≤
            causalCondProb strat.init xInit (allZeroSeq L) * (K : ℝ) := by
        intro xInit
        have hterm : ∀ xLast : InputVec M,
            causalCondProb strat (vecSnoc xInit xLast) (vecSnoc (allZeroSeq L) 1) *
              ((candidateBeams (vecSnoc xInit xLast)
                (vecSnoc (allZeroSeq L) 1)).card : ℝ) ≤
              causalCondProb strat.init xInit (allZeroSeq L) *
                (strat (Fin.last L) xInit (allZeroSeq L) xLast).toReal * (K : ℝ) := by
          intro xLast
          rw [causalCondProb_snoc, hinit_y]
          have hw_nonneg : 0 ≤ causalCondProb strat.init xInit (allZeroSeq L) *
              (strat (Fin.last L) xInit (allZeroSeq L) xLast).toReal :=
            mul_nonneg (causalCondProb_nonneg _ _ _) ENNReal.toReal_nonneg
          by_cases hp : strat (Fin.last L) xInit (allZeroSeq L) xLast = 0
          · simp [hp]
          · refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
            have hsub :
                candidateBeams (vecSnoc xInit xLast) (vecSnoc (allZeroSeq L) 1) ⊆
                  activeBeams xLast := by
              rw [candidateBeams_snoc_eq_filter]
              intro m hm
              rw [Finset.mem_filter] at hm
              rw [mem_activeBeams]
              exact hm.2
            have hcard_le :
                ((candidateBeams (vecSnoc xInit xLast)
                  (vecSnoc (allZeroSeq L) 1)).card : ℝ) ≤ (inputCost xLast : ℝ) := by
              rw [← card_activeBeams xLast]
              exact_mod_cast Finset.card_le_card hsub
            have hsupp : xLast ∈ (strat (Fin.last L) xInit (allZeroSeq L)).support :=
              (PMF.mem_support_iff _ _).mpr hp
            have hk_le : (inputCost xLast : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast (withinPeakCost_def strat K).mp hpeak
                (Fin.last L) xInit (allZeroSeq L) xLast hsupp
            exact le_trans hcard_le hk_le
        calc
          _ ≤ ∑ xLast : InputVec M,
              causalCondProb strat.init xInit (allZeroSeq L) *
                (strat (Fin.last L) xInit (allZeroSeq L) xLast).toReal * (K : ℝ) :=
            Finset.sum_le_sum fun xLast _ ↦ hterm xLast
          _ = causalCondProb strat.init xInit (allZeroSeq L) *
              (∑ xLast : InputVec M,
                (strat (Fin.last L) xInit (allZeroSeq L) xLast).toReal) * (K : ℝ) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = causalCondProb strat.init xInit (allZeroSeq L) * (K : ℝ) := by
            rw [pmf_sum_toReal_eq_one, mul_one]
      calc
        _ ≤ ∑ xInit : Fin L → InputVec M,
            causalCondProb strat.init xInit (allZeroSeq L) * (K : ℝ) :=
          Finset.sum_le_sum fun xInit _ ↦ hstep xInit
        _ = (∑ xInit : Fin L → InputVec M,
            causalCondProb strat.init xInit (allZeroSeq L)) * (K : ℝ) := (Finset.sum_mul _ _ _).symm
        _ = (K : ℝ) := by
          rw [sum_causalCondProb_eq_one, one_mul]
    · intro k'
      rw [firstHitMass_castSucc]
      exact firstHitMass_le_peak strat.init hpeak.init k'

/-- Peak cost upper bound `firstHitMass strat k ≤ ⌊B⌋₊` for a real peak budget constraint
`WithinRealPeakCost strat B` when `0 ≤ B`. -/
theorem firstHitMass_le_realPeak {M L : ℕ} (strat : CausalStrategy M L) {B : ℝ} (hB : 0 ≤ B)
    (hpeak : WithinRealPeakCost strat B) (k : Fin L) :
    firstHitMass strat k ≤ (⌊B⌋₊ : ℝ) :=
  firstHitMass_le_peak strat ((withinRealPeakCost_iff_natFloor strat hB).mp hpeak) k

/-! ### Converse Lower Bound -/

private lemma max_zero_sum_sub_card_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    max 0 ((∑ a ∈ s, f a) - (s.card : ℝ)) ≤ ∑ a ∈ s, max 0 (f a - 1) := by
  rw [max_le_iff]
  refine ⟨Finset.sum_nonneg fun a _ ↦ le_max_left 0 _, ?_⟩
  have hsub : (∑ a ∈ s, f a) - (s.card : ℝ) = ∑ a ∈ s, (f a - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsub]
  exact Finset.sum_le_sum fun a _ ↦ le_max_right 0 _

private lemma max_zero_weighted_sum_sub_one_le {α : Type*} (s : Finset α)
    (w f : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : (∑ a ∈ s, w a) = 1) :
    max 0 ((∑ a ∈ s, w a * f a) - 1) ≤ ∑ a ∈ s, w a * max 0 (f a - 1) := by
  rw [max_le_iff]
  refine ⟨Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha) (le_max_left 0 _), ?_⟩
  have hsub : (∑ a ∈ s, w a * f a) - 1 = ∑ a ∈ s, w a * (f a - 1) := by
    calc
      (∑ a ∈ s, w a * f a) - 1 = (∑ a ∈ s, w a * f a) - ∑ a ∈ s, w a := by rw [hsum]
      _ = ∑ a ∈ s, (w a * f a - w a) := (Finset.sum_sub_distrib _ _).symm
      _ = ∑ a ∈ s, w a * (f a - 1) := Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsub]
  exact Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hw a ha)

/-- Converse lower bound (Theorem 1 converse, integer peak budget `B : ℕ`): for any `0 < M` and
any single-block causal strategy `strat` satisfying `WithinPeakCost strat B`,
`peakDistortionFormula M L (B : ℝ) ≤ strategyDistortion hM strat`. -/
theorem converse_strategyDistortion_nat {M L B : ℕ} (hM : 0 < M)
    (strat : CausalStrategy M L) (hpeak : WithinPeakCost strat B) :
    peakDistortionFormula M L (B : ℝ) ≤ strategyDistortion hM strat := by
  let d : Fin L → ℝ := fun k ↦ firstHitMass strat k
  have hd : ∀ k : Fin L, d k ≤ (B : ℝ) := fun k ↦ firstHitMass_le_peak strat hpeak k
  refine le_trans (peakDistortionFormula_le_of_le M L (Nat.cast_nonneg B) d hd) ?_
  rw [strategyDistortion_def]
  have hpart :
      (∑ xSeq : Fin L → InputVec M, ∑ ySeq : Fin L → Fin 2,
        causalCondProb strat xSeq ySeq *
          (2 * max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) / (M : ℝ))) =
      (∑ k : Fin L, ∑ ySeq ∈ firstHitSeqs L k,
        (2 / (M : ℝ)) * ∑ xSeq : Fin L → InputVec M,
          causalCondProb strat xSeq ySeq *
            max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1)) +
      (2 / (M : ℝ)) * ∑ xSeq : Fin L → InputVec M,
        causalCondProb strat xSeq (allZeroSeq L) *
          max 0 (((candidateBeams xSeq (allZeroSeq L)).card : ℝ) - 1) := by
    rw [Finset.sum_comm, sum_firstHitSeqs_add_allZero]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ySeq _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
      ring
  rw [hpart]
  have hinner_jensen : ∀ ySeq : Fin L → Fin 2,
      max 0 ((∑ xSeq : Fin L → InputVec M,
        causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ)) - 1) ≤
      ∑ xSeq : Fin L → InputVec M,
        causalCondProb strat xSeq ySeq *
          max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) := by
    intro ySeq
    exact max_zero_weighted_sum_sub_one_le Finset.univ
      (fun xSeq ↦ causalCondProb strat xSeq ySeq)
      (fun xSeq ↦ ((candidateBeams xSeq ySeq).card : ℝ))
      (fun xSeq _ ↦ causalCondProb_nonneg strat xSeq ySeq)
      (sum_causalCondProb_eq_one strat ySeq)
  have hk_bound : ∀ k : Fin L,
      2 * max 0 (d k - (2 : ℝ) ^ (L - 1 - k.1)) / (M : ℝ) ≤
        ∑ ySeq ∈ firstHitSeqs L k,
          (2 / (M : ℝ)) * ∑ xSeq : Fin L → InputVec M,
            causalCondProb strat xSeq ySeq *
              max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) := by
    intro k
    have houter :
        max 0 (d k - (2 : ℝ) ^ (L - 1 - k.1)) ≤
          ∑ ySeq ∈ firstHitSeqs L k,
            max 0 ((∑ xSeq : Fin L → InputVec M,
              causalCondProb strat xSeq ySeq * ((candidateBeams xSeq ySeq).card : ℝ)) - 1) := by
      have hcard : ((firstHitSeqs L k).card : ℝ) = (2 : ℝ) ^ (L - 1 - k.1) := by
        exact_mod_cast card_firstHitSeqs L k
      rw [← hcard]
      exact max_zero_sum_sub_card_le (firstHitSeqs L k) _
    have hsum_y :
        max 0 (d k - (2 : ℝ) ^ (L - 1 - k.1)) ≤
          ∑ ySeq ∈ firstHitSeqs L k, ∑ xSeq : Fin L → InputVec M,
            causalCondProb strat xSeq ySeq *
              max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) :=
      le_trans houter (Finset.sum_le_sum fun ySeq _ ↦ hinner_jensen ySeq)
    rw [← Finset.mul_sum]
    have h2M_nonneg : 0 ≤ (2 / (M : ℝ)) := by positivity
    calc
      2 * max 0 (d k - (2 : ℝ) ^ (L - 1 - k.1)) / (M : ℝ)
        = (2 / (M : ℝ)) * max 0 (d k - (2 : ℝ) ^ (L - 1 - k.1)) := by ring
      _ ≤ (2 / (M : ℝ)) * ∑ ySeq ∈ firstHitSeqs L k, ∑ xSeq : Fin L → InputVec M,
            causalCondProb strat xSeq ySeq *
              max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hsum_y h2M_nonneg
  have hzero_bound :
      2 * max 0 ((M : ℝ) - (∑ k : Fin L, d k) - 1) / (M : ℝ) ≤
        (2 / (M : ℝ)) * ∑ xSeq : Fin L → InputVec M,
          causalCondProb strat xSeq (allZeroSeq L) *
            max 0 (((candidateBeams xSeq (allZeroSeq L)).card : ℝ) - 1) := by
    have hcons :
        (M : ℝ) - (∑ k : Fin L, d k) =
          ∑ xSeq : Fin L → InputVec M,
            causalCondProb strat xSeq (allZeroSeq L) *
              ((candidateBeams xSeq (allZeroSeq L)).card : ℝ) :=
      (sum_allZero_candidateBeams_eq hM strat).symm
    rw [hcons]
    have h2M_nonneg : 0 ≤ (2 / (M : ℝ)) := by positivity
    calc
      2 * max 0 ((∑ xSeq : Fin L → InputVec M,
            causalCondProb strat xSeq (allZeroSeq L) *
              ((candidateBeams xSeq (allZeroSeq L)).card : ℝ)) - 1) / (M : ℝ)
        = (2 / (M : ℝ)) * max 0 ((∑ xSeq : Fin L → InputVec M,
            causalCondProb strat xSeq (allZeroSeq L) *
              ((candidateBeams xSeq (allZeroSeq L)).card : ℝ)) - 1) := by ring
      _ ≤ (2 / (M : ℝ)) * ∑ xSeq : Fin L → InputVec M,
            causalCondProb strat xSeq (allZeroSeq L) *
              max 0 (((candidateBeams xSeq (allZeroSeq L)).card : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (hinner_jensen (allZeroSeq L)) h2M_nonneg
  exact add_le_add (Finset.sum_le_sum fun k _ ↦ hk_bound k) hzero_bound

/-- Converse lower bound (Theorem 1 converse, real peak budget `B : ℝ`): for any `0 < M`,
`0 ≤ B`, and single-block causal strategy `strat` satisfying `WithinRealPeakCost strat B`,
`peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤ strategyDistortion hM strat`. -/
theorem converse_strategyDistortion {M L : ℕ} (hM : 0 < M)
    (strat : CausalStrategy M L) {B : ℝ} (hB : 0 ≤ B) (hpeak : WithinRealPeakCost strat B) :
    peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤ strategyDistortion hM strat :=
  converse_strategyDistortion_nat hM strat ((withinRealPeakCost_iff_natFloor strat hB).mp hpeak)

/-- Multi-block converse lower bound (Theorem 1 converse across $\ell$ blocks): for any
`0 < M`, `0 < ℓ`, `0 ≤ B`, message distribution `pW`, peak-constrained `WithinBlockEncoder` `enc`,
and state estimator `q`, the average per-block distortion satisfies
`peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤ avgBlockDistortion hM pW enc hammingOneHotDist q`. -/
theorem converse_avgBlockDistortion {W : Type*} [Fintype W] {M L ℓ : ℕ}
    (hM : 0 < M) (hℓ : 0 < ℓ) (pW : PMF W) (enc : WithinBlockEncoder W M L ℓ) {B : ℝ}
    (hB : 0 ≤ B)
    (henc : ∀ i j w yPrev x, x ∈ (enc.encode i j w yPrev).support → (inputCost x : ℝ) ≤ B)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → OneHotState M)) :
    peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤ avgBlockDistortion hM pW enc hammingOneHotDist q :=
  strategyDistortion_le_avgBlockDistortion hM hℓ pW enc henc
    (fun strat hpeak ↦ converse_strategyDistortion hM strat hB hpeak) q

/-- Multi-block converse lower bound for general causal feedback encoders (`GeneralCausalEncoder`)
across $\ell$ blocks under a real peak cost constraint `B ≥ 0`. -/
theorem converse_generalAvgBlockDistortion {W S' : Type*} [Fintype W] {M L ℓ : ℕ}
    (hM : 0 < M) (hℓ : 0 < ℓ) (pW : PMF W) (enc : GeneralCausalEncoder W M L ℓ) {B : ℝ}
    (hB : 0 ≤ B) (henc : EncoderWithinRealPeakCost enc B)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S'))
    (d : OneHotState M → S' → ℝ)
    (hd_eq : ∃ e : S' ≃ OneHotState M, ∀ s s', d s s' = hammingOneHotDist s (e s')) :
    peakDistortionFormula M L (⌊B⌋₊ : ℝ) ≤ generalAvgBlockDistortion hM pW enc d q :=
  strategyDistortion_le_generalAvgBlockDistortion hM hℓ pW enc henc
    (fun strat hpeak ↦ converse_strategyDistortion hM strat hB hpeak) q d hd_eq

end Papers.arxiv_2305_00544
