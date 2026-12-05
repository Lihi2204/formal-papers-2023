module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yige Hong, Qiaomin Xie, Yudong Chen, Weina
   Wang, "Restless Bandits with Average Reward: Breaking the Uniform Global Attractor
   Assumption", arXiv:2306.00196 (v1), https://arxiv.org/abs/2306.00196v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00196.ContinuousSynchronization
public import Papers.arxiv_2306_00196.JointMarkovChain

/-!
# Continuous-Time `FTVA-CT` Coupled Generators and Virtual Marginal Balance

This module formalizes the rate-independent continuous-time coupled Markov generators for
Algorithm 2 (`FTVA-CT`) and generator-level virtual process
independence and stationarity (Lemma 6) from
Section 5 and Appendix F of `arXiv:2306.00196v1`:

1. **Single-arm coupled generator**: `ctCoupledArmGenerator`,
   `ctCoupledArmStep_eq_ite_add_inv_mul_ctCoupledArmGenerator`,
   `ctCoupledArmGenerator_nonneg_of_ne`, `neg_ctCoupledArmGenerator_diag_le`,
   `sum_real_ctCoupledArmGenerator_eq`, `sum_virtual_ctCoupledArmGenerator_eq`,
   `sum_ctCoupledArmGenerator_eq_zero`, and
   `sum_pi_mul_ctCoupledArmGenerator_eq_ctLeaderFollowerGenerator`.
2. **$N$-arm coupled state and `FTVA-CT` joint generators**: `ftvaCTCoupledArmGenerator`,
   `ftvaCTCoupledStateGenerator`, `sum_ftvaCTCoupledStateGenerator_coord`, `ftvaCTGenerator`,
   `isMarkovGenerator_ftvaCTGenerator`, `departureRate_ftvaCTGenerator_le`,
   `sum_real_ftvaCTGenerator_eq`, and `sum_real_vecMul_ftvaCTGenerator_eq_zero`.

## Main declarations

* `Papers.arxiv_2306_00196.ctCoupledArmGenerator`,
  `Papers.arxiv_2306_00196.ctCoupledArmStep_eq_ite_add_inv_mul_ctCoupledArmGenerator`,
  `Papers.arxiv_2306_00196.sum_real_ctCoupledArmGenerator_eq`,
  `Papers.arxiv_2306_00196.sum_virtual_ctCoupledArmGenerator_eq`,
  `Papers.arxiv_2306_00196.sum_ctCoupledArmGenerator_eq_zero`,
  `Papers.arxiv_2306_00196.sum_pi_mul_ctCoupledArmGenerator_eq_ctLeaderFollowerGenerator`
* `Papers.arxiv_2306_00196.ftvaCTCoupledArmGenerator`,
  `Papers.arxiv_2306_00196.ftvaCTCoupledStateGenerator`,
  `Papers.arxiv_2306_00196.sum_ftvaCTCoupledStateGenerator_coord`,
  `Papers.arxiv_2306_00196.ftvaCTGenerator`,
  `Papers.arxiv_2306_00196.isMarkovGenerator_ftvaCTGenerator`,
  `Papers.arxiv_2306_00196.departureRate_ftvaCTGenerator_le`,
  `Papers.arxiv_2306_00196.sum_real_ftvaCTGenerator_eq`,
  `Papers.arxiv_2306_00196.sum_real_vecMul_ftvaCTGenerator_eq_zero`

## Source correspondence

* `RB-Break-UGAP-neurips23f.tex`: `\label{alg:main-alg-cont}`.
* `CT-proof-neurips23f.tex`:
  `\label{lem:cont-markovian-and-virtual-process-distr}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2306_00196

/-! ### Part 1: Rate-Independent Coupled Generators for `FTVA-CT` -/

section CTCoupledArmGenerator
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Rate-independent single-arm coupled continuous-time transition generator on `S × S`: when
`(s, a) = (sHat, aHat)`, real and virtual states jump together at rate `G s a s'`; otherwise they
jump independently without simultaneous jumps at rates `G s a s'` and `G sHat aHat sHat'`. -/
def ctCoupledArmGenerator (G : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2)
    (sHat : S) (aHat : Fin 2) (s' sHat' : S) : ℝ :=
  if s = sHat ∧ a = aHat then if s' = sHat' then G s a s' else 0
  else if s' = s ∧ sHat' = sHat then -(ctExitRate G s a + ctExitRate G sHat aHat)
  else if s' ≠ s ∧ sHat' = sHat then G s a s'
  else if s' = s ∧ sHat' ≠ sHat then G sHat aHat sHat' else 0

lemma ctCoupledArmGenerator_def (G : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2)
    (sHat : S) (aHat : Fin 2) : ctCoupledArmGenerator G s a sHat aHat =
      fun s' sHat' ↦
        if s = sHat ∧ a = aHat then if s' = sHat' then G s a s' else 0
        else if s' = s ∧ sHat' = sHat then -(ctExitRate G s a + ctExitRate G sHat aHat)
        else if s' ≠ s ∧ sHat' = sHat then G s a s'
        else if s' = s ∧ sHat' ≠ sHat then G sHat aHat sHat' else 0 := rfl

@[simp, grind =]
lemma ctCoupledArmGenerator_apply (G : S → Fin 2 → S → ℝ) (s : S) (a : Fin 2)
    (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    ctCoupledArmGenerator G s a sHat aHat s' sHat' =
      if s = sHat ∧ a = aHat then if s' = sHat' then G s a s' else 0
      else if s' = s ∧ sHat' = sHat then -(ctExitRate G s a + ctExitRate G sHat aHat)
      else if s' ≠ s ∧ sHat' = sHat then G s a s'
      else if s' = s ∧ sHat' ≠ sHat then G sHat aHat sHat' else 0 := rfl

/-- Exact single-arm uniformization identity relating `ctCoupledArmStep G γ` to
`ctCoupledArmGenerator G`, valid for every `γ : ℝ`. -/
theorem ctCoupledArmStep_eq_ite_add_inv_mul_ctCoupledArmGenerator {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (γ : ℝ) (s : S) (a : Fin 2)
    (sHat : S) (aHat : Fin 2) (s' sHat' : S) :
    ctCoupledArmStep G γ s a sHat aHat s' sHat' =
      (if s' = s ∧ sHat' = sHat then 1 else 0) +
        γ⁻¹ * ctCoupledArmGenerator G s a sHat aHat s' sHat' := by
  rw [ctCoupledArmStep_apply, ctCoupledArmGenerator_apply]
  by_cases hsync : s = sHat ∧ a = aHat
  · rcases hsync with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    by_cases hdiag : s' = sHat'
    · subst hdiag
      simp only [↓reduceIte, and_self, hG.uniformizedKernel_eq_ite_add_div, div_eq_inv_mul]
    · have hnot : ¬(s' = s ∧ sHat' = s) := fun h ↦ hdiag (h.1.trans h.2.symm)
      simp [hdiag, hnot]
  · simp only [hsync, ↓reduceIte]
    by_cases h1 : s' = s <;> by_cases h2 : sHat' = sHat
    · simp only [h1, h2, and_self, ↓reduceIte, div_eq_inv_mul]; ring
    · simp only [h1, h2, and_false, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true,
        and_self, zero_add, div_eq_inv_mul]
    · simp only [h1, h2, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
        zero_add, div_eq_inv_mul]
    · simp [h1, h2]

/-- Off-diagonal nonnegativity of `ctCoupledArmGenerator G`. -/
theorem ctCoupledArmGenerator_nonneg_of_ne {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) {s' sHat' : S}
    (hne : (s', sHat') ≠ (s, sHat)) :
    0 ≤ ctCoupledArmGenerator G s a sHat aHat s' sHat' := by
  rw [ctCoupledArmGenerator_apply]
  by_cases hsync : s = sHat ∧ a = aHat
  · rcases hsync with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    split_ifs with hdiag
    · exact hG.nonneg_of_ne s a fun h1 ↦ hne (Prod.ext h1 (hdiag.symm.trans h1))
    · exact le_rfl
  · have hnot : ¬(s' = s ∧ sHat' = sHat) := fun h ↦ hne (Prod.ext h.1 h.2)
    simp only [hsync, hnot, ↓reduceIte]
    split_ifs with h1 h2
    · exact hG.nonneg_of_ne s a h1.1
    · exact hG.nonneg_of_ne sHat aHat h2.2
    · exact le_rfl

/-- Upper bound on the negated diagonal entry of `ctCoupledArmGenerator G`. -/
theorem neg_ctCoupledArmGenerator_diag_le {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    -ctCoupledArmGenerator G s a sHat aHat s sHat ≤ 2 * maxExitRate G := by
  rw [ctCoupledArmGenerator_apply]
  by_cases hsync : s = sHat ∧ a = aHat
  · rcases hsync with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, hG.diag_eq_neg_ctExitRate, neg_neg]
    linarith [ctExitRate_le_maxExitRate G s a, maxExitRate_nonneg G]
  · simp only [hsync, and_self, ↓reduceIte, neg_neg]
    linarith [ctExitRate_le_maxExitRate G s a, ctExitRate_le_maxExitRate G sHat aHat]

/-- Marginalizing `ctCoupledArmGenerator G` over the real next state `s'` yields the virtual rate
kernel `G sHat aHat sHat'`. -/
theorem sum_real_ctCoupledArmGenerator_eq {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (sHat' : S) :
    ∑ s' : S, ctCoupledArmGenerator G s a sHat aHat s' sHat' = G sHat aHat sHat' := by
  have h1 := sum_real_ctCoupledArmStep_eq G 1 s a sHat aHat sHat'
  simp_rw [ctCoupledArmStep_eq_ite_add_inv_mul_ctCoupledArmGenerator hG 1, inv_one, one_mul,
    Finset.sum_add_distrib, hG.uniformizedKernel_eq_ite_add_div, div_one] at h1
  have hite :
      (∑ s' : S, if s' = s ∧ sHat' = sHat then (1 : ℝ) else 0) =
        if sHat' = sHat then 1 else 0 := by
    by_cases hv : sHat' = sHat <;> simp [hv]
  rw [hite] at h1
  linarith

/-- Marginalizing `ctCoupledArmGenerator G` over the virtual next state `sHat'` yields the real
rate kernel `G s a s'`. -/
theorem sum_virtual_ctCoupledArmGenerator_eq {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) (s' : S) :
    ∑ sHat' : S, ctCoupledArmGenerator G s a sHat aHat s' sHat' = G s a s' := by
  have h1 := sum_virtual_ctCoupledArmStep_eq G 1 s a sHat aHat s'
  simp_rw [ctCoupledArmStep_eq_ite_add_inv_mul_ctCoupledArmGenerator hG 1, inv_one, one_mul,
    Finset.sum_add_distrib, hG.uniformizedKernel_eq_ite_add_div, div_one] at h1
  have hite :
      (∑ sHat' : S, if s' = s ∧ sHat' = sHat then (1 : ℝ) else 0) =
        if s' = s then 1 else 0 := by
    by_cases hu : s' = s <;> simp [hu]
  rw [hite] at h1
  linarith

/-- Total row sum of `ctCoupledArmGenerator G` over `S × S` vanishes. -/
theorem sum_ctCoupledArmGenerator_eq_zero {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    (s : S) (a : Fin 2) (sHat : S) (aHat : Fin 2) :
    ∑ s' : S, ∑ sHat' : S, ctCoupledArmGenerator G s a sHat aHat s' sHat' = 0 := by
  simp_rw [sum_virtual_ctCoupledArmGenerator_eq hG, hG.sum_eq_zero]

/-- Averaging `ctCoupledArmGenerator G s aHat sHat aHat` over `aHat ~ π(sHat, ·)` recovers the
leader-and-follower generator `ctLeaderFollowerGenerator G π`. -/
theorem sum_pi_mul_ctCoupledArmGenerator_eq_ctLeaderFollowerGenerator {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (π : Matrix S (Fin 2) ℝ) (s sHat s' sHat' : S) :
    ∑ aHat : Fin 2, π sHat aHat * ctCoupledArmGenerator G s aHat sHat aHat s' sHat' =
      ctLeaderFollowerGenerator G π (s, sHat) (s', sHat') := by
  rw [ctLeaderFollowerGenerator_apply]
  by_cases hs : s = sHat
  · subst hs
    simp only [↓reduceIte, ctCoupledArmGenerator_apply, and_self]
    by_cases hq : s' = sHat' <;> simp [hq]
  · simp only [hs, ↓reduceIte, ctCoupledArmGenerator_apply, false_and]
    refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    congr 1
    by_cases h1 : s' = s <;> by_cases h2 : sHat' = sHat
    · simp only [h1, h2, and_self, ↓reduceIte, hG.diag_eq_neg_ctExitRate]; ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
end CTCoupledArmGenerator

section FTVACTGenerator
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Single-arm component of the $N$-armed coupled continuous-time generator: arm `i` evolves under
`ctCoupledArmGenerator G` while all other arms `j ≠ i` remain unchanged. -/
def ftvaCTCoupledArmGenerator {N : ℕ} (G : S → Fin 2 → S → ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) : ℝ :=
  ∏ j : Fin N,
    if j = i then
      ctCoupledArmGenerator G (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
    else if s' j = s j ∧ sHat' j = sHat j then 1 else 0

lemma ftvaCTCoupledArmGenerator_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ftvaCTCoupledArmGenerator G i s a sHat aHat =
      fun s' sHat' ↦
        ∏ j : Fin N,
          if j = i then
            ctCoupledArmGenerator G (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
          else if s' j = s j ∧ sHat' j = sHat j then 1 else 0 := rfl

@[simp, grind =]
lemma ftvaCTCoupledArmGenerator_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' =
      ∏ j : Fin N,
        if j = i then
          ctCoupledArmGenerator G (s j) (a j) (sHat j) (aHat j) (s' j) (sHat' j)
        else if s' j = s j ∧ sHat' j = sHat j then 1 else 0 := rfl

omit [Fintype S] in
/-- Product of coordinatewise equality indicators equals the joint equality indicator. -/
theorem prod_ite_eq_pair {N : ℕ} (s sHat s' sHat' : Fin N → S) :
    (∏ j : Fin N, if s' j = s j ∧ sHat' j = sHat j then (1 : ℝ) else 0) =
      if s' = s ∧ sHat' = sHat then 1 else 0 := by
  by_cases h : s' = s ∧ sHat' = sHat
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : Fin N, ¬(s' j = s j ∧ sHat' j = sHat j) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Off-diagonal nonnegativity of `ftvaCTCoupledArmGenerator G i`. -/
theorem ftvaCTCoupledArmGenerator_nonneg_of_ne {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (i : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) {s' sHat' : Fin N → S}
    (hne : (s', sHat') ≠ (s, sHat)) :
    0 ≤ ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' := by
  rw [ftvaCTCoupledArmGenerator_apply]
  by_cases hrest : ∀ j : Fin N, j ≠ i → s' j = s j ∧ sHat' j = sHat j
  · have hi_ne : (s' i, sHat' i) ≠ (s i, sHat i) := by
      intro heq
      apply hne
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
      · by_cases hji : j = i
        · subst hji; exact (Prod.mk.inj heq).1
        · exact (hrest j hji).1
      · by_cases hji : j = i
        · subst hji; exact (Prod.mk.inj heq).2
        · exact (hrest j hji).2
    refine Finset.prod_nonneg fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      exact ctCoupledArmGenerator_nonneg_of_ne hG _ _ _ _ hi_ne
    · simp [hji, hrest j hji]
  · push Not at hrest
    obtain ⟨j, hji, hj⟩ := hrest
    have hnot : ¬(s' j = s j ∧ sHat' j = sHat j) := fun h ↦ hj h.1 h.2
    have h0 :
        (∏ k : Fin N,
          if k = i then
            ctCoupledArmGenerator G (s k) (a k) (sHat k) (aHat k) (s' k) (sHat' k)
          else if s' k = s k ∧ sHat' k = sHat k then 1 else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hnot])
    rw [h0]

/-- Diagonal evaluation of `ftvaCTCoupledArmGenerator G i`. -/
theorem ftvaCTCoupledArmGenerator_diag {N : ℕ} (G : S → Fin 2 → S → ℝ) (i : Fin N)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ftvaCTCoupledArmGenerator G i s a sHat aHat s sHat =
      ctCoupledArmGenerator G (s i) (a i) (sHat i) (aHat i) (s i) (sHat i) := by
  rw [ftvaCTCoupledArmGenerator_apply, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Marginalizing `ftvaCTCoupledArmGenerator G i` over the real next state vector `s'` yields the
virtual single-arm generator component on arm `i`. -/
theorem sum_real_ftvaCTCoupledArmGenerator_eq {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (i : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (sHat' : Fin N → S) :
    ∑ s' : Fin N → S, ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' =
      ∏ j : Fin N,
        if j = i then G (sHat j) (aHat j) (sHat' j)
        else if sHat' j = sHat j then 1 else 0 := by
  simp_rw [ftvaCTCoupledArmGenerator_apply]
  rw [← Fintype.prod_sum (fun j u ↦
    if j = i then ctCoupledArmGenerator G (s j) (a j) (sHat j) (aHat j) u (sHat' j)
    else if u = s j ∧ sHat' j = sHat j then 1 else 0)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    exact sum_real_ctCoupledArmGenerator_eq hG (s j) (a j) (sHat j) (aHat j) (sHat' j)
  · by_cases hv : sHat' j = sHat j <;> simp [hji, hv]

/-- Marginalizing `ftvaCTCoupledArmGenerator G i` over the virtual next state vector `sHat'` yields
the real single-arm generator component on arm `i`. -/
theorem sum_virtual_ftvaCTCoupledArmGenerator_eq {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (i : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (s' : Fin N → S) :
    ∑ sHat' : Fin N → S, ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' =
      ∏ j : Fin N,
        if j = i then G (s j) (a j) (s' j)
        else if s' j = s j then 1 else 0 := by
  simp_rw [ftvaCTCoupledArmGenerator_apply]
  rw [← Fintype.prod_sum (fun j v ↦
    if j = i then ctCoupledArmGenerator G (s j) (a j) (sHat j) (aHat j) (s' j) v
    else if s' j = s j ∧ v = sHat j then 1 else 0)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    exact sum_virtual_ctCoupledArmGenerator_eq hG (s j) (a j) (sHat j) (aHat j) (s' j)
  · by_cases hu : s' j = s j <;> simp [hji, hu]

/-- Action of `ftvaCTCoupledArmGenerator G i` on a single-coordinate test function
`f (s' k) (sHat' k)`. -/
theorem sum_ftvaCTCoupledArmGenerator_coord {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (i k : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (f : S → S → ℝ) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' * f (s' k) (sHat' k) =
      if i = k then
        ∑ u : S, ∑ v : S,
          ctCoupledArmGenerator G (s k) (a k) (sHat k) (aHat k) u v * f u v
      else 0 := by
  let g : Fin N → S → S → ℝ := fun j u v ↦
    (if j = i then ctCoupledArmGenerator G (s j) (a j) (sHat j) (aHat j) u v
     else if u = s j ∧ v = sHat j then 1 else 0) * (if j = k then f u v else 1)
  have hprod_g (s' sHat' : Fin N → S) :
      ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' * f (s' k) (sHat' k) =
        ∏ j : Fin N, g j (s' j) (sHat' j) := by
    dsimp only [g]; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp [ftvaCTCoupledArmGenerator_apply]
  simp_rw [hprod_g]
  have h1 (s' : Fin N → S) :
      ∑ sHat' : Fin N → S, ∏ j : Fin N, g j (s' j) (sHat' j) =
        ∏ j : Fin N, ∑ v : S, g j (s' j) v :=
    (Fintype.prod_sum (fun j v ↦ g j (s' j) v)).symm
  simp_rw [h1, ← Fintype.prod_sum (fun j u ↦ ∑ v : S, g j u v)]
  by_cases hik : i = k
  · subst hik
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp only [g, hji, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (s j)]
      · rw [Finset.sum_eq_single (sHat j)]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu; exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · simp only [hik, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [g, hik, ↓reduceIte, mul_one]
    exact sum_ctCoupledArmGenerator_eq_zero hG (s i) (a i) (sHat i) (aHat i)

/-- Total row sum of `ftvaCTCoupledArmGenerator G i` vanishes. -/
theorem sum_ftvaCTCoupledArmGenerator_eq_zero {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (i : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' = 0 := by
  have h := sum_ftvaCTCoupledArmGenerator_coord hG i i s a sHat aHat (fun _ _ ↦ 1)
  simp only [mul_one, ↓reduceIte, sum_ctCoupledArmGenerator_eq_zero hG] at h
  exact h

/-- Rate-independent $N$-armed coupled continuous-time state generator obtained by summing the
single-arm components `ftvaCTCoupledArmGenerator G i` over all arms `i : Fin N`. -/
def ftvaCTCoupledStateGenerator {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) : ℝ :=
  ∑ i : Fin N, ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat'

lemma ftvaCTCoupledStateGenerator_def {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ftvaCTCoupledStateGenerator G s a sHat aHat =
      fun s' sHat' ↦ ∑ i : Fin N, ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' := rfl

@[simp, grind =]
lemma ftvaCTCoupledStateGenerator_apply {N : ℕ} (G : S → Fin 2 → S → ℝ)
    (s : Fin N → S) (a : Fin N → Fin 2) (sHat : Fin N → S) (aHat : Fin N → Fin 2)
    (s' sHat' : Fin N → S) :
    ftvaCTCoupledStateGenerator G s a sHat aHat s' sHat' =
      ∑ i : Fin N, ftvaCTCoupledArmGenerator G i s a sHat aHat s' sHat' := rfl

/-- Off-diagonal nonnegativity of `ftvaCTCoupledStateGenerator G`. -/
theorem ftvaCTCoupledStateGenerator_nonneg_of_ne {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) {s' sHat' : Fin N → S}
    (hne : (s', sHat') ≠ (s, sHat)) :
    0 ≤ ftvaCTCoupledStateGenerator G s a sHat aHat s' sHat' := by
  rw [ftvaCTCoupledStateGenerator_apply]
  exact Finset.sum_nonneg fun i _ ↦
    ftvaCTCoupledArmGenerator_nonneg_of_ne hG i s a sHat aHat hne

/-- Action of `ftvaCTCoupledStateGenerator G` on a single-arm coordinate function
`f (s' k) (sHat' k)`. -/
theorem sum_ftvaCTCoupledStateGenerator_coord {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (k : Fin N) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) (f : S → S → ℝ) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTCoupledStateGenerator G s a sHat aHat s' sHat' * f (s' k) (sHat' k) =
      ∑ u : S, ∑ v : S,
        ctCoupledArmGenerator G (s k) (a k) (sHat k) (aHat k) u v * f u v := by
  simp_rw [ftvaCTCoupledStateGenerator_apply, Finset.sum_mul]
  rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  simp_rw [sum_ftvaCTCoupledArmGenerator_coord hG _ k s a sHat aHat f]
  simp

/-- Total row sum of `ftvaCTCoupledStateGenerator G` vanishes for every `N : ℕ`. -/
theorem sum_ftvaCTCoupledStateGenerator_eq_zero {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) (s : Fin N → S) (a : Fin N → Fin 2)
    (sHat : Fin N → S) (aHat : Fin N → Fin 2) :
    ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
        ftvaCTCoupledStateGenerator G s a sHat aHat s' sHat' = 0 := by
  simp_rw [ftvaCTCoupledStateGenerator_apply]
  rw [(Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ ↦ sum_ftvaCTCoupledArmGenerator_eq_zero hG i s a sHat aHat

/-- Rate-independent continuous-time Markov generator matrix of the joint real-and-virtual state
process $\{(\mathbf{S}(t), \widehat{\mathbf{S}}(t))\}_{t \ge 0}$ under Algorithm 2 (`FTVA-CT`,
Lemma 6(1)). -/
def ftvaCTGenerator {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    Matrix ((Fin N → S) × (Fin N → S)) ((Fin N → S) × (Fin N → S)) ℝ :=
  Matrix.of fun ssHat ssHat' ↦
    ∑ aHat : Fin N → Fin 2,
      virtualActionDist π ssHat.2 aHat *
        ftvaCTCoupledStateGenerator G ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
          ssHat'.1 ssHat'.2

lemma ftvaCTGenerator_def {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    ftvaCTGenerator G π sel =
      Matrix.of fun ssHat ssHat' ↦
        ∑ aHat : Fin N → Fin 2,
          virtualActionDist π ssHat.2 aHat *
            ftvaCTCoupledStateGenerator G ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
              ssHat'.1 ssHat'.2 := rfl

@[simp, grind =]
lemma ftvaCTGenerator_apply {N : ℕ} (G : S → Fin 2 → S → ℝ) (π : Matrix S (Fin 2) ℝ)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (ssHat ssHat' : (Fin N → S) × (Fin N → S)) :
    ftvaCTGenerator G π sel ssHat ssHat' =
      ∑ aHat : Fin N → Fin 2,
        virtualActionDist π ssHat.2 aHat *
          ftvaCTCoupledStateGenerator G ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
            ssHat'.1 ssHat'.2 := rfl

/-- **Lemma 6(1):**
`ftvaCTGenerator G π sel` is a continuous-time Markov generator for every `N : ℕ`. -/
theorem isMarkovGenerator_ftvaCTGenerator {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2)) :
    (ftvaCTGenerator G π sel).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  refine ⟨fun ssHat ssHat' hne ↦ ?_, fun ssHat ↦ ?_⟩
  · rw [ftvaCTGenerator_apply]
    exact Finset.sum_nonneg fun aHat _ ↦
      mul_nonneg ((isProbDist_virtualActionDist hπ ssHat.2).nonneg aHat)
        (ftvaCTCoupledStateGenerator_nonneg_of_ne hG _ _ _ _ hne.symm)
  · rw [Fintype.sum_prod_type]
    simp_rw [ftvaCTGenerator_apply]
    have hswap :
        ∑ s' : Fin N → S, ∑ sHat' : Fin N → S, ∑ aHat : Fin N → Fin 2,
            virtualActionDist π ssHat.2 aHat *
              ftvaCTCoupledStateGenerator G ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
                s' sHat' =
          ∑ aHat : Fin N → Fin 2,
            virtualActionDist π ssHat.2 aHat *
              ∑ s' : Fin N → S, ∑ sHat' : Fin N → S,
                ftvaCTCoupledStateGenerator G ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
                  s' sHat' := by
      simp_rw [Finset.mul_sum]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    rw [hswap]
    exact Finset.sum_eq_zero fun aHat _ ↦ by
      rw [sum_ftvaCTCoupledStateGenerator_eq_zero hG, mul_zero]

/-- At every joint state `ssHat`, the departure rate of `ftvaCTGenerator G π sel` is bounded above
by the Algorithm 2 uniformization rate $2 N g_{\max}$. -/
theorem departureRate_ftvaCTGenerator_le {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (ssHat : (Fin N → S) × (Fin N → S)) :
    Matrix.departureRate (ftvaCTGenerator G π sel) ssHat ≤ 2 * (N : ℝ) * maxExitRate G := by
  rw [(isMarkovGenerator_ftvaCTGenerator hG hπ sel).departureRate_eq_neg_diag ssHat,
    ftvaCTGenerator_apply, ← Finset.sum_neg_distrib]
  calc ∑ aHat : Fin N → Fin 2,
          -(virtualActionDist π ssHat.2 aHat *
            ftvaCTCoupledStateGenerator G ssHat.1 (sel ssHat.1 ssHat.2 aHat) ssHat.2 aHat
              ssHat.1 ssHat.2)
      = ∑ aHat : Fin N → Fin 2,
          virtualActionDist π ssHat.2 aHat *
            ∑ i : Fin N,
              -ctCoupledArmGenerator G (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i)
                (ssHat.2 i) (aHat i) (ssHat.1 i) (ssHat.2 i) := by
        refine Finset.sum_congr rfl fun aHat _ ↦ ?_
        rw [ftvaCTCoupledStateGenerator_apply, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ftvaCTCoupledArmGenerator_diag]
    _ ≤ ∑ aHat : Fin N → Fin 2,
          virtualActionDist π ssHat.2 aHat * (2 * (N : ℝ) * maxExitRate G) := by
        refine Finset.sum_le_sum fun aHat _ ↦ mul_le_mul_of_nonneg_left ?_
          ((isProbDist_virtualActionDist hπ ssHat.2).nonneg aHat)
        calc ∑ i : Fin N,
                -ctCoupledArmGenerator G (ssHat.1 i) (sel ssHat.1 ssHat.2 aHat i)
                  (ssHat.2 i) (aHat i) (ssHat.1 i) (ssHat.2 i)
            ≤ ∑ _i : Fin N, 2 * maxExitRate G :=
              Finset.sum_le_sum fun i _ ↦ neg_ctCoupledArmGenerator_diag_le hG _ _ _ _
          _ = 2 * (N : ℝ) * maxExitRate G := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = (∑ aHat : Fin N → Fin 2, virtualActionDist π ssHat.2 aHat) *
          (2 * (N : ℝ) * maxExitRate G) := (Finset.sum_mul _ _ _).symm
    _ = 2 * (N : ℝ) * maxExitRate G := by
        rw [(isProbDist_virtualActionDist hπ ssHat.2).sum_eq_one, one_mul]

/-- **Lemma 6(2) (`\label{lem:cont-markovian-and-virtual-process-distr}`, generator-level virtual
marginal):** summing `ftvaCTGenerator G π sel (s, sHat) (s', sHat')` over the real next state `s'`
yields the $N$-arm independent product generator of `ctPolicyGenerator G π`, independent of `s`
and `sel`. -/
theorem sum_real_ftvaCTGenerator_eq {N : ℕ} {G : S → Fin 2 → S → ℝ} (hG : IsCTMDPRateKernel G)
    {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    (s sHat sHat' : Fin N → S) :
    ∑ s' : Fin N → S, ftvaCTGenerator G π sel (s, sHat) (s', sHat') =
      ∑ i : Fin N,
        ∏ j : Fin N,
          if j = i then ctPolicyGenerator G π (sHat j) (sHat' j)
          else if sHat' j = sHat j then 1 else 0 := by
  simp_rw [ftvaCTGenerator_apply, ftvaCTCoupledStateGenerator_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := Fin N → S)),
    sum_real_ftvaCTCoupledArmGenerator_eq hG, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let g : Fin N → Fin 2 → ℝ := fun j b ↦
    π (sHat j) b *
      (if j = i then G (sHat j) b (sHat' j) else if sHat' j = sHat j then 1 else 0)
  have hprod_g (aHat : Fin N → Fin 2) :
      virtualActionDist π sHat aHat *
          (∏ j : Fin N,
            if j = i then G (sHat j) (aHat j) (sHat' j)
            else if sHat' j = sHat j then 1 else 0) =
        ∏ j : Fin N, g j (aHat j) := by
    dsimp only [g]; rw [Finset.prod_mul_distrib, virtualActionDist_apply]
  simp_rw [hprod_g, ← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [g]
  split_ifs with hji hv
  · rw [ctPolicyGenerator_apply]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  · simp_rw [mul_one, hπ.row_sum]
  · simp

/-- **Lemma 6(2) (generator-level virtual marginal stationarity):** if `ν` satisfies single-arm
generator balance `ν ᵥ* ctPolicyGenerator G π = 0` and `μ` has virtual marginal
`prodStateDist N ν`, then `μ ᵥ* ftvaCTGenerator G π sel` has vanishing virtual marginal. -/
theorem sum_real_vecMul_ftvaCTGenerator_eq_zero {N : ℕ} {G : S → Fin 2 → S → ℝ}
    (hG : IsCTMDPRateKernel G) {π : Matrix S (Fin 2) ℝ} (hπ : IsStochasticMatrix π)
    {ν : S → ℝ} (hstat : ν ᵥ* ctPolicyGenerator G π = 0)
    (sel : (Fin N → S) → (Fin N → S) → (Fin N → Fin 2) → (Fin N → Fin 2))
    {μ : (Fin N → S) × (Fin N → S) → ℝ}
    (hvirt : ∀ sHat : Fin N → S, (∑ s : Fin N → S, μ (s, sHat)) = prodStateDist N ν sHat)
    (sHat' : Fin N → S) :
    ∑ s' : Fin N → S, (μ ᵥ* ftvaCTGenerator G π sel) (s', sHat') = 0 := by
  simp_rw [Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  have h1 (ssHat : (Fin N → S) × (Fin N → S)) :
      ∑ s' : Fin N → S, μ ssHat * ftvaCTGenerator G π sel ssHat (s', sHat') =
        μ ssHat * ∑ i : Fin N,
          ∏ j : Fin N,
            if j = i then ctPolicyGenerator G π (ssHat.2 j) (sHat' j)
            else if sHat' j = ssHat.2 j then 1 else 0 := by
    rw [← Finset.mul_sum, sum_real_ftvaCTGenerator_eq hG hπ sel ssHat.1 ssHat.2 sHat']
  simp_rw [h1]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h2 (sHat : Fin N → S) :
      (∑ s : Fin N → S, μ (s, sHat) *
          ∑ i : Fin N, ∏ j : Fin N,
            (if j = i then ctPolicyGenerator G π (sHat j) (sHat' j)
            else if sHat' j = sHat j then 1 else 0)) =
        prodStateDist N ν sHat *
          ∑ i : Fin N, ∏ j : Fin N,
            (if j = i then ctPolicyGenerator G π (sHat j) (sHat' j)
            else if sHat' j = sHat j then 1 else 0) := by
    rw [← Finset.sum_mul, hvirt sHat]
  simp_rw [h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp_rw [prodStateDist_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j x ↦ ν x *
    (if j = i then ctPolicyGenerator G π x (sHat' j) else if sHat' j = x then 1 else 0))]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [↓reduceIte]
  simpa only [Matrix.vecMul, dotProduct, Pi.zero_apply] using congrFun hstat (sHat' i)
end FTVACTGenerator

end Papers.arxiv_2306_00196
