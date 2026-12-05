module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyao Meng, Mengqi Lou, Jianyu Lin, Vince
   Lyzinski, Donniell E. Fishkind, "On seeded subgraph-to-subgraph matching: The ssSGM Algorithm
   and matchability information theory", arXiv:2306.04016 (v2),
   https://arxiv.org/abs/2306.04016v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2306_04016.Defs
public import Papers.arxiv_2306_04016.ConsistencyBounds

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2306_04016.BernoulliConcentration
import Papers.arxiv_2306_04016.ConsistencyTailBound
import Papers.arxiv_2306_04016.ObjectiveEquivalences
import Papers.arxiv_2306_04016.PolytopeAndAssignment

/-!
# Consistency Theorem, Bilinear Key Lemma, and Correlated Erdős–Rényi Realization

This module completes the information-theoretic consistency proof from Sections 4, 6, and
Appendix A of Meng, Lou, Lin,
Lyzinski, and Fishkind (`arXiv:2306.04016v2`) under standard Lean axioms:

- **Counting bound**: the number of pairs `(P, Q) ∈ Π_{m,n,K}^2` with
  `t_{PQ} = t < K` common fixed core vertices is at most `𝔫^{5 (K - t)}` when `max m n = 𝔫`.
- **Union bound & asymptotic regime**: under `ConsistencyAssumptions θ`,
  for sufficiently large `𝔫`, the probability that any `(P, Q) ≠ (I₀, I₀)` meets or beats
  `(I₀, I₀)` is at most `1 / 𝔫^2`.
- **Key Lemma 3**: Borel–Cantelli (`MeasureTheory.ae_eventually_notMem`)
  implies that almost always `(I₀, I₀)` is the unique maximizer of `tr(A₀ P B₀ Qᵀ)` over
  `Π_{m,n,K} × Π_{m,n,K}`.
- **Main Theorem 1**: combining Lemma 3 with Lemma 1
  (`convexHull_partialPermMatrices`) and bilinearity yields almost-always unique recovery
  `arg max_{X ∈ Π_{m,n,K}} tr(A₀ X B₀ Xᵀ) = arg max_{X ∈ 𝒟_{m,n,K}} tr(A₀ X B₀ Xᵀ) = {I₀}`,
  together with the `-1`-diagonal discrete corollary for `signedAdjMatrix`.
- **Correlated Erdős–Rényi model & non-vacuity**: constructive product-measure realization
  `correlatedBernoulliSeqMeasure`, square and unequal-size Erdős–Rényi parameter helpers, and
  explicit sequences witnessing joint satisfiability of `ConsistencyAssumptions` and
  `IsCorrelatedBernoulliGraphs` (both for constant `q` and vanishing `q(𝔫) → 0`).

## Main declarations

- `Papers.arxiv_2306_04016.bilinear_unique_maximizer_almost_always`: **Lemma 3**.
- `Papers.arxiv_2306_04016.argmax_partialPerm_and_relaxed_eq_singleton_almost_always`:
  **Theorem 1**.
- `Papers.arxiv_2306_04016.argmax_signedAdjMatrix_partialPerm_eq_singleton_almost_always`:
  `-1`-diagonal discrete matching corollary of Theorem 1.
- `Papers.arxiv_2306_04016.erdosRenyiParams` and
  `Papers.arxiv_2306_04016.erdosRenyiRectParams`: Section 4 correlated Erdős–Rényi
  specializations (equal and unequal graph sizes).
- `Papers.arxiv_2306_04016.exists_consistencyAssumptions_and_realization` and
  `Papers.arxiv_2306_04016.exists_consistencyAssumptions_decaying_q`: joint non-vacuity
  witnesses for `ConsistencyAssumptions` and `IsCorrelatedBernoulliGraphs`.

## Source correspondence

- `ssSGM.tex`, Section 4 (`\label{sec:exp}`, lines 428–604),
  Section 6 (`\label{section:theo}`, diagonal shift lines 733–746, Theorem 1 `\label{thm:main}`
  lines 748–751, Lemma 3 `\label{lemma:main}` lines 757–760), and Appendix A (`\label{appendixA}`,
  Equations `(eqn:sixteen)`–`(eqn:nineteen)`, lines 1071–1102).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2306_04016

/-! ### 1. Counting Bound for Partial Permutation Pairs -/

section CountingBound

private abbrev BoolMat (m n : ℕ) := Fin m → Fin n → Bool

private def boolToRealMat {m n : ℕ} (M : BoolMat m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if M i j then 1 else 0

private noncomputable def boolPartialPerms (m n K : ℕ) : Finset (BoolMat m n) := by
  classical
  exact Finset.univ.filter fun M ↦ boolToRealMat M ∈ partialPermMatrices m n K

private lemma mem_boolPartialPerms_iff {m n K : ℕ} {M : BoolMat m n} :
    M ∈ boolPartialPerms m n K ↔ boolToRealMat M ∈ partialPermMatrices m n K := by
  classical
  change M ∈ Finset.univ.filter _ ↔ _
  simp

private lemma exists_boolPartialPerms_of_mem {m n K : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : P ∈ partialPermMatrices m n K) :
    ∃ M ∈ boolPartialPerms m n K, boolToRealMat M = P := by
  classical
  let M : BoolMat m n := fun i j ↦ decide (P i j = 1)
  have hmat : boolToRealMat M = P := by
    ext i j
    simp only [boolToRealMat, Matrix.of_apply, M]
    rcases (mem_partialPermMatrices_iff.mp hP).1 i j with h0 | h1
    · simp [h0]
    · simp [h1]
  exact ⟨M, mem_boolPartialPerms_iff.mpr (hmat ▸ hP), hmat⟩

private noncomputable def phiBool (θ : CorrelatedBernoulliParams) (t : ℕ) :
    Finset (BoolMat θ.m θ.n × BoolMat θ.m θ.n) := by
  classical
  exact (boolPartialPerms θ.m θ.n θ.K ×ˢ boolPartialPerms θ.m θ.n θ.K).filter fun pq ↦
    coreFixedCount θ (boolToRealMat pq.1) (boolToRealMat pq.2) = t

private lemma mem_phiBool_iff {θ : CorrelatedBernoulliParams} {t : ℕ}
    {pq : BoolMat θ.m θ.n × BoolMat θ.m θ.n} :
    pq ∈ phiBool θ t ↔
      pq.1 ∈ boolPartialPerms θ.m θ.n θ.K ∧
      pq.2 ∈ boolPartialPerms θ.m θ.n θ.K ∧
      coreFixedCount θ (boolToRealMat pq.1) (boolToRealMat pq.2) = t := by
  classical
  dsimp only [phiBool]
  rw [Finset.mem_filter, Finset.mem_product, and_assoc]

private lemma card_posEntries_boolPartialPerm {m n K : ℕ} {M : BoolMat m n}
    (hM : M ∈ boolPartialPerms m n K) :
    (Finset.univ.filter fun p : Fin m × Fin n ↦ M p.1 p.2 = true).card = K := by
  classical
  have hsum := (mem_partialPermMatrices_iff.mp (mem_boolPartialPerms_iff.mp hM)).2.2.2
  have hprod :
      (∑ p : Fin m × Fin n, if M p.1 p.2 = true then (1 : ℝ) else 0) = (K : ℝ) := by
    rw [Fintype.sum_prod_type]
    simpa [boolToRealMat, Matrix.of_apply] using hsum
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hprod
  exact Nat.cast_injective hprod

private lemma phiBool_card_le (θ : CorrelatedBernoulliParams) {t 𝔫 : ℕ}
    (ht : t < θ.K) (hm : θ.m ≤ 𝔫) (hn : θ.n ≤ 𝔫) :
    (phiBool θ t).card ≤ 𝔫 ^ (5 * (θ.K - t)) := by
  classical
  let TSet : Finset (Finset (Fin θ.K)) :=
    (Finset.univ : Finset (Fin θ.K)).powersetCard t
  let RemFn := Fin (θ.K - t) → Fin (θ.m * θ.n)
  let posEntries : BoolMat θ.m θ.n → Finset (Fin θ.m × Fin θ.n) := fun M ↦
    Finset.univ.filter fun p : Fin θ.m × Fin θ.n ↦ M p.1 p.2 = true
  let diagOf : Finset (Fin θ.K) → Finset (Fin θ.m × Fin θ.n) := fun T ↦
    T.image fun k : Fin θ.K ↦ (Fin.castLE θ.K_le_m k, Fin.castLE θ.K_le_n k)
  have hmn_pos : 0 < θ.m * θ.n :=
    mul_pos (lt_of_lt_of_le θ.K_pos θ.K_le_m) (lt_of_lt_of_le θ.K_pos θ.K_le_n)
  let remCode : Finset (Fin θ.K) → BoolMat θ.m θ.n → RemFn := fun T M ↦
    let S : Finset (Fin (θ.m * θ.n)) := (posEntries M \ diagOf T).image finProdFinEquiv
    if h : S.card = θ.K - t then fun i ↦ (S.orderIsoOfFin h i).1 else fun _ ↦ ⟨0, hmn_pos⟩
  let enc : BoolMat θ.m θ.n × BoolMat θ.m θ.n → Finset (Fin θ.K) × (RemFn × RemFn) :=
    fun pq ↦
      let T := coreFixedSet θ (boolToRealMat pq.1) (boolToRealMat pq.2)
      (T, (remCode T pq.1, remCode T pq.2))
  have hdiag_inj :
      Function.Injective fun k : Fin θ.K ↦ (Fin.castLE θ.K_le_m k, Fin.castLE θ.K_le_n k) := by
    intro k₁ k₂ hk
    exact Fin.ext (congrArg (fun p : Fin θ.m × Fin θ.n ↦ (p.1 : ℕ)) hk)
  have hdiag_sub : ∀ {T : Finset (Fin θ.K)} {M : BoolMat θ.m θ.n},
      (∀ k ∈ T, boolToRealMat M (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1) →
      diagOf T ⊆ posEntries M := by
    intro T M hMT p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    have h1 := hMT k hk
    simp only [boolToRealMat, Matrix.of_apply] at h1
    have htrue : M (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = true := by
      by_contra hfalse
      simp [hfalse] at h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
  have hrem_card : ∀ {T : Finset (Fin θ.K)} {M : BoolMat θ.m θ.n},
      T.card = t → M ∈ boolPartialPerms θ.m θ.n θ.K →
      (∀ k ∈ T, boolToRealMat M (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1) →
      ((posEntries M \ diagOf T).image finProdFinEquiv).card = θ.K - t := by
    intro T M hTc hM hMT
    rw [Finset.card_image_of_injective _ finProdFinEquiv.injective,
      Finset.card_sdiff_of_subset (hdiag_sub hMT), card_posEntries_boolPartialPerm hM,
      Finset.card_image_of_injective _ hdiag_inj, hTc]
  have hrem_image : ∀ {T : Finset (Fin θ.K)} {M : BoolMat θ.m θ.n}
      (hc : ((posEntries M \ diagOf T).image finProdFinEquiv).card = θ.K - t),
      Finset.univ.image (remCode T M) = (posEntries M \ diagOf T).image finProdFinEquiv := by
    intro T M hc
    let S := (posEntries M \ diagOf T).image finProdFinEquiv
    have hrc : remCode T M = fun i ↦ (S.orderIsoOfFin hc i).1 := by
      funext i
      dsimp only [remCode]
      rw [dite_eq_left_of_eq_true (eq_true hc)]
    rw [hrc]
    ext y
    change y ∈ Finset.univ.image (fun i ↦ (S.orderIsoOfFin hc i).1) ↔ y ∈ S
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (S.orderIsoOfFin hc i).2
    · intro hy
      exact ⟨(S.orderIsoOfFin hc).symm ⟨y, hy⟩, Finset.mem_univ _,
        congrArg Subtype.val ((S.orderIsoOfFin hc).apply_symm_apply ⟨y, hy⟩)⟩
  have hrecover : ∀ {T : Finset (Fin θ.K)} {M₁ M₂ : BoolMat θ.m θ.n},
      T.card = t → M₁ ∈ boolPartialPerms θ.m θ.n θ.K → M₂ ∈ boolPartialPerms θ.m θ.n θ.K →
      (∀ k ∈ T, boolToRealMat M₁ (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1) →
      (∀ k ∈ T, boolToRealMat M₂ (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1) →
      remCode T M₁ = remCode T M₂ → M₁ = M₂ := by
    intro T M₁ M₂ hTc hM1 hM2 h1 h2 hreq
    have hc1 := hrem_card hTc hM1 h1
    have hc2 := hrem_card hTc hM2 h2
    have himg : (posEntries M₁ \ diagOf T).image finProdFinEquiv =
        (posEntries M₂ \ diagOf T).image finProdFinEquiv := by
      rw [← hrem_image hc1, hreq, hrem_image hc2]
    have hsdiff : posEntries M₁ \ diagOf T = posEntries M₂ \ diagOf T :=
      Finset.image_injective finProdFinEquiv.injective himg
    have hpos : posEntries M₁ = posEntries M₂ := by
      rw [← Finset.union_sdiff_of_subset (hdiag_sub h1), hsdiff,
        Finset.union_sdiff_of_subset (hdiag_sub h2)]
    funext i j
    have hiff : M₁ i j = true ↔ M₂ i j = true := by
      have hmem : (i, j) ∈ posEntries M₁ ↔ (i, j) ∈ posEntries M₂ := by rw [hpos]
      simpa [posEntries] using hmem
    cases b1 : M₁ i j <;> cases b2 : M₂ i j <;> simp_all
  let target : Finset (Finset (Fin θ.K) × (RemFn × RemFn)) := TSet ×ˢ Finset.univ
  have hcard_le : (phiBool θ t).card ≤ target.card := by
    refine Finset.card_le_card_of_injOn enc ?_ ?_
    · intro pq hpq
      rw [Finset.mem_coe, mem_phiBool_iff] at hpq
      refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, Finset.mem_univ _⟩
      simpa [coreFixedCount_def] using hpq.2.2
    · intro pq₁ hpq₁ pq₂ hpq₂ henc
      rw [Finset.mem_coe, mem_phiBool_iff] at hpq₁ hpq₂
      have hT : coreFixedSet θ (boolToRealMat pq₁.1) (boolToRealMat pq₁.2) =
          coreFixedSet θ (boolToRealMat pq₂.1) (boolToRealMat pq₂.2) :=
        congrArg Prod.fst henc
      set T := coreFixedSet θ (boolToRealMat pq₁.1) (boolToRealMat pq₁.2)
      have hTc : T.card = t := hpq₁.2.2
      have hr1 : remCode T pq₁.1 = remCode T pq₂.1 := by
        have := congrArg (fun z ↦ z.2.1) henc
        simpa only [enc, T, ← hT] using this
      have hr2 : remCode T pq₁.2 = remCode T pq₂.2 := by
        have := congrArg (fun z ↦ z.2.2) henc
        simpa only [enc, T, ← hT] using this
      have hfix1 : ∀ k ∈ T,
          boolToRealMat pq₁.1 (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1 ∧
          boolToRealMat pq₁.2 (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1 :=
        fun k hk ↦ (mem_coreFixedSet_iff _ _ _ _).mp hk
      have hfix2 : ∀ k ∈ T,
          boolToRealMat pq₂.1 (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1 ∧
          boolToRealMat pq₂.2 (Fin.castLE θ.K_le_m k) (Fin.castLE θ.K_le_n k) = 1 :=
        fun k hk ↦ (mem_coreFixedSet_iff _ _ _ _).mp (hT ▸ hk)
      exact Prod.ext
        (hrecover hTc hpq₁.1 hpq₂.1 (fun k hk ↦ (hfix1 k hk).1)
          (fun k hk ↦ (hfix2 k hk).1) hr1)
        (hrecover hTc hpq₁.2.1 hpq₂.2.1 (fun k hk ↦ (hfix1 k hk).2)
          (fun k hk ↦ (hfix2 k hk).2) hr2)
  have ht_le : t ≤ θ.K := ht.le
  have hchoose : θ.K.choose t ≤ θ.K ^ (θ.K - t) := by
    rw [← Nat.choose_symm ht_le]
    exact Nat.choose_le_pow θ.K (θ.K - t)
  have hK_le : θ.K ≤ 𝔫 := θ.K_le_m.trans hm
  have htarget : target.card = θ.K.choose t * ((θ.m * θ.n) ^ (θ.K - t)) ^ 2 := by
    simp only [target, TSet, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, RemFn]
    ring
  have hpow_le : θ.K.choose t * ((θ.m * θ.n) ^ (θ.K - t)) ^ 2 ≤ 𝔫 ^ (5 * (θ.K - t)) := by
    calc
      θ.K.choose t * ((θ.m * θ.n) ^ (θ.K - t)) ^ 2
          ≤ θ.K ^ (θ.K - t) * ((θ.m * θ.n) ^ (θ.K - t)) ^ 2 :=
        Nat.mul_le_mul_right _ hchoose
      _ ≤ 𝔫 ^ (θ.K - t) * ((𝔫 * 𝔫) ^ (θ.K - t)) ^ 2 := by
        gcongr
      _ = 𝔫 ^ (5 * (θ.K - t)) := by ring
  exact hcard_le.trans (htarget ▸ hpow_le)

end CountingBound

/-! ### 2. Union Bound and Asymptotic Consistency Threshold -/

section UnionBound

private lemma excessCorrelation_pos_and_le_one (θ : CorrelatedBernoulliParams)
    {q : ℝ} (hρ : ∀ i j, i < j → j < θ.K → (1 - 2 * q) ^ 2 < θ.ρ i j) :
    0 < excessCorrelation θ q ∧ excessCorrelation θ q ≤ 1 := by
  rw [excessCorrelation_def]
  split_ifs with hK
  · let pairs := (Finset.range θ.K ×ˢ Finset.range θ.K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
    have hne : pairs.Nonempty := by
      refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, Nat.zero_lt_one⟩⟩
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    constructor
    · refine (Finset.lt_inf'_iff hne).mpr fun p hp ↦ ?_
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      linarith [hρ p.1 p.2 hp.2 hp.1.2]
    · have h01 : (0, 1) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, Nat.zero_lt_one⟩
      have hle := Finset.inf'_le (fun p : ℕ × ℕ ↦ θ.ρ p.1 p.2 - (1 - 2 * q) ^ 2) h01
      have hρ1 := (θ.ρ_mem_Icc 0 1 Nat.zero_lt_one (by omega)).2
      have hqsq : 0 ≤ (1 - 2 * q) ^ 2 := sq_nonneg _
      linarith
  · constructor <;> norm_num

private lemma excessCorrelation_le_rho_sub (θ : CorrelatedBernoulliParams) (q : ℝ) :
    ∀ i j, i < j → j < θ.K → (1 - 2 * q) ^ 2 + excessCorrelation θ q ≤ θ.ρ i j := by
  intro i j hij hjK
  have hK : 2 ≤ θ.K := by omega
  rw [excessCorrelation_def, dite_eq_left_of_eq_true (eq_true hK)]
  let pairs := (Finset.range θ.K ×ˢ Finset.range θ.K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  have hij_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (lt_trans hij hjK), Finset.mem_range.mpr hjK⟩, hij⟩
  have hle := Finset.inf'_le (fun p : ℕ × ℕ ↦ θ.ρ p.1 p.2 - (1 - 2 * q) ^ 2) hij_mem
  linarith

private noncomputable def badPairEvent {Ω : Type*}
    (θ : CorrelatedBernoulliParams)
    (G : Ω → SimpleGraph (Fin θ.m)) (H : Ω → SimpleGraph (Fin θ.n))
    (P Q : Matrix (Fin θ.m) (Fin θ.n) ℝ) : Set Ω :=
  {ω |
    bilinearMatchingTrace (zeroDiagSignedAdjMatrix (G ω)) (zeroDiagSignedAdjMatrix (H ω))
      (canonicalCoreMatrix θ.m θ.n θ.K) (canonicalCoreMatrix θ.m θ.n θ.K) -
    bilinearMatchingTrace (zeroDiagSignedAdjMatrix (G ω)) (zeroDiagSignedAdjMatrix (H ω))
      P Q ≤ 0}

private noncomputable def badConsistencyEvent {Ω : Type*}
    (θ : CorrelatedBernoulliParams)
    (G : Ω → SimpleGraph (Fin θ.m)) (H : Ω → SimpleGraph (Fin θ.n)) : Set Ω :=
  ⋃ t ∈ Finset.range θ.K, ⋃ pq ∈ phiBool θ t,
    badPairEvent θ G H (boolToRealMat pq.1) (boolToRealMat pq.2)

private lemma badConsistencyEvent_union_bound {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    (θ : CorrelatedBernoulliParams)
    {G : Ω → SimpleGraph (Fin θ.m)} {H : Ω → SimpleGraph (Fin θ.n)}
    (hGH : IsCorrelatedBernoulliGraphs P_meas θ G H)
    {𝔫 : ℕ} (h𝔫2 : 2 ≤ 𝔫) (hmax : max θ.m θ.n = 𝔫)
    {q ε : ℝ} (hq0 : 0 < q) (hqhalf : q < 1 / 2) (hε_pos : 0 < ε)
    (hp_bnd : ∀ i j, i < j → j < max θ.m θ.n → θ.p i j ∈ Set.Icc q (1 - q))
    (hρ : ∀ i j, i < j → j < θ.K → (1 - 2 * q) ^ 2 + ε ≤ θ.ρ i j)
    (hK : 8 ≤ θ.K) (hεK : 18 < ε * (θ.K : ℝ))
    (hsnr : 9 * Real.log (𝔫 : ℝ) ≤
      (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - 6)) :
    P_meas.real (badConsistencyEvent θ G H) ≤ 1 / (𝔫 : ℝ) ^ 2 := by
  have hm_le : θ.m ≤ 𝔫 := hmax ▸ le_max_left _ _
  have hn_le : θ.n ≤ 𝔫 := hmax ▸ le_max_right _ _
  have h𝔫_pos : (0 : ℝ) < (𝔫 : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (𝔫 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 𝔫))
  have hlevel : ∀ t ∈ Finset.range θ.K,
      P_meas.real (⋃ pq ∈ phiBool θ t,
        badPairEvent θ G H (boolToRealMat pq.1) (boolToRealMat pq.2)) ≤
        2 / (𝔫 : ℝ) ^ 4 := by
    intro t ht
    have ht_lt : t < θ.K := Finset.mem_range.mp ht
    have hsum_le : P_meas.real (⋃ pq ∈ phiBool θ t,
        badPairEvent θ G H (boolToRealMat pq.1) (boolToRealMat pq.2)) ≤
        ∑ pq ∈ phiBool θ t, P_meas.real
          (badPairEvent θ G H (boolToRealMat pq.1) (boolToRealMat pq.2)) :=
      measureReal_biUnion_finset_le (phiBool θ t) _
    have hpair_le : ∀ pq ∈ phiBool θ t,
        P_meas.real (badPairEvent θ G H (boolToRealMat pq.1) (boolToRealMat pq.2)) ≤
          2 * Real.exp
            (-(1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6)) := by
      intro pq hpq
      rw [mem_phiBool_iff] at hpq
      have hP : boolToRealMat pq.1 ∈ partialPermMatrices θ.m θ.n θ.K :=
        mem_boolPartialPerms_iff.mp hpq.1
      have hQ : boolToRealMat pq.2 ∈ partialPermMatrices θ.m θ.n θ.K :=
        mem_boolPartialPerms_iff.mp hpq.2.1
      have hne : (boolToRealMat pq.1, boolToRealMat pq.2) ≠
          (canonicalCoreMatrix θ.m θ.n θ.K, canonicalCoreMatrix θ.m θ.n θ.K) := by
        intro heq
        have h1 : boolToRealMat pq.1 = canonicalCoreMatrix θ.m θ.n θ.K := congrArg Prod.fst heq
        have h2 : boolToRealMat pq.2 = canonicalCoreMatrix θ.m θ.n θ.K := congrArg Prod.snd heq
        have hcard : coreFixedCount θ (canonicalCoreMatrix θ.m θ.n θ.K)
            (canonicalCoreMatrix θ.m θ.n θ.K) = θ.K := by
          rw [coreFixedCount_def]
          have huniv : coreFixedSet θ (canonicalCoreMatrix θ.m θ.n θ.K)
              (canonicalCoreMatrix θ.m θ.n θ.K) = Finset.univ := by
            ext k
            simp [canonicalCoreMatrix_apply, k.isLt]
          rw [huniv, Finset.card_univ, Fintype.card_fin]
        rw [h1, h2, hcard] at hpq
        omega
      have htail := discrepancyRV_tail_le θ hGH hq0 hqhalf hε_pos hp_bnd hρ hK hεK hP hQ hne
      simpa only [badPairEvent, hpq.2.2] using htail
    have hcnt : ((phiBool θ t).card : ℝ) ≤ (𝔫 : ℝ) ^ (5 * (θ.K - t)) := by
      exact_mod_cast phiBool_card_le θ ht_lt hm_le hn_le
    have hexp_cnt : (𝔫 : ℝ) ^ (5 * (θ.K - t)) =
        Real.exp (((θ.K : ℝ) - (t : ℝ)) * (5 * Real.log (𝔫 : ℝ))) := by
      have hsub : ((θ.K - t : ℕ) : ℝ) = (θ.K : ℝ) - (t : ℝ) := Nat.cast_sub ht_lt.le
      calc
        (𝔫 : ℝ) ^ (5 * (θ.K - t))
            = (Real.exp (Real.log (𝔫 : ℝ))) ^ (5 * (θ.K - t)) := by rw [Real.exp_log h𝔫_pos]
        _ = Real.exp (((5 * (θ.K - t) : ℕ) : ℝ) * Real.log (𝔫 : ℝ)) := by
          rw [← Real.exp_nat_mul]
        _ = Real.exp (((θ.K : ℝ) - (t : ℝ)) * (5 * Real.log (𝔫 : ℝ))) := by
          push_cast [hsub]
          ring_nf
    have hpow4 : 2 * Real.exp (-4 * Real.log (𝔫 : ℝ)) = 2 / (𝔫 : ℝ) ^ 4 := by
      have hlog4 : Real.exp (-4 * Real.log (𝔫 : ℝ)) = ((𝔫 : ℝ) ^ 4)⁻¹ := by
        have hneg : (-4 : ℝ) * Real.log (𝔫 : ℝ) = -(((4 : ℕ) : ℝ) * Real.log (𝔫 : ℝ)) := by
          norm_num
        rw [hneg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log h𝔫_pos]
      rw [hlog4, div_eq_mul_inv]
    have hKt_ge1 : (1 : ℝ) ≤ (θ.K : ℝ) - (t : ℝ) := by
      have : t + 1 ≤ θ.K := ht_lt
      have : (t : ℝ) + 1 ≤ (θ.K : ℝ) := by exact_mod_cast this
      linarith
    have hlog_cmp : ((θ.K : ℝ) - (t : ℝ)) * (5 * Real.log (𝔫 : ℝ)) -
        (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6) ≤
        -4 * Real.log (𝔫 : ℝ) := by
      have hfact : ((θ.K : ℝ) - (t : ℝ)) * (5 * Real.log (𝔫 : ℝ)) -
          (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6) =
          ((θ.K : ℝ) - (t : ℝ)) *
            (5 * Real.log (𝔫 : ℝ) - (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - 6)) := by ring
      rw [hfact]
      have hstep1 : 5 * Real.log (𝔫 : ℝ) - (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - 6) ≤
          -4 * Real.log (𝔫 : ℝ) := by linarith
      have hstep2 : ((θ.K : ℝ) - (t : ℝ)) *
          (5 * Real.log (𝔫 : ℝ) - (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - 6)) ≤
          ((θ.K : ℝ) - (t : ℝ)) * (-4 * Real.log (𝔫 : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep1 (by linarith)
      have hstep3 : ((θ.K : ℝ) - (t : ℝ)) * (-4 * Real.log (𝔫 : ℝ)) ≤
          1 * (-4 * Real.log (𝔫 : ℝ)) := by nlinarith
      linarith
    calc
      P_meas.real (⋃ pq ∈ phiBool θ t,
          badPairEvent θ G H (boolToRealMat pq.1) (boolToRealMat pq.2))
          ≤ ∑ _pq ∈ phiBool θ t, 2 * Real.exp
              (-(1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6)) :=
        hsum_le.trans (Finset.sum_le_sum hpair_le)
      _ = ((phiBool θ t).card : ℝ) * (2 * Real.exp
            (-(1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (𝔫 : ℝ) ^ (5 * (θ.K - t)) * (2 * Real.exp
            (-(1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6))) :=
          mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = 2 * Real.exp (((θ.K : ℝ) - (t : ℝ)) * (5 * Real.log (𝔫 : ℝ)) -
            (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6)) := by
          rw [hexp_cnt]
          have he : Real.exp (((θ.K : ℝ) - (t : ℝ)) * (5 * Real.log (𝔫 : ℝ))) *
              Real.exp (-(1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6)) =
              Real.exp (((θ.K : ℝ) - (t : ℝ)) * (5 * Real.log (𝔫 : ℝ)) -
                (1 / 6144 : ℝ) * ε ^ 2 * ((θ.K : ℝ) - (t : ℝ)) * ((θ.K : ℝ) - 6)) := by
            rw [← Real.exp_add]
            congr 1
            ring
          linarith
      _ ≤ 2 * Real.exp (-4 * Real.log (𝔫 : ℝ)) := by
          gcongr
      _ = 2 / (𝔫 : ℝ) ^ 4 := hpow4
  have houter : P_meas.real (badConsistencyEvent θ G H) ≤
      ∑ t ∈ Finset.range θ.K, P_meas.real
        (⋃ pq ∈ phiBool θ t, badPairEvent θ G H (boolToRealMat pq.1) (boolToRealMat pq.2)) :=
    measureReal_biUnion_finset_le (Finset.range θ.K) _
  have hK_le_n : (θ.K : ℝ) ≤ (𝔫 : ℝ) := by exact_mod_cast (θ.K_le_m.trans hm_le)
  have h2_le_n : (2 : ℝ) ≤ (𝔫 : ℝ) := by exact_mod_cast h𝔫2
  have hfinal : (θ.K : ℝ) * (2 / (𝔫 : ℝ) ^ 4) ≤ 1 / (𝔫 : ℝ) ^ 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (pow_pos h𝔫_pos 4) (pow_pos h𝔫_pos 2)]
    calc
      (θ.K : ℝ) * 2 * (𝔫 : ℝ) ^ 2 ≤ (𝔫 : ℝ) * (𝔫 : ℝ) * (𝔫 : ℝ) ^ 2 := by gcongr
      _ = 1 * (𝔫 : ℝ) ^ 4 := by ring
  calc
    P_meas.real (badConsistencyEvent θ G H)
        ≤ ∑ _t ∈ Finset.range θ.K, (2 / (𝔫 : ℝ) ^ 4) := houter.trans (Finset.sum_le_sum hlevel)
    _ = (θ.K : ℝ) * (2 / (𝔫 : ℝ) ^ 4) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 1 / (𝔫 : ℝ) ^ 2 := hfinal

private lemma eventually_threshold_of_assumptions {θ : ℕ → CorrelatedBernoulliParams}
    (hA : ConsistencyAssumptions θ) :
    ∀ᶠ 𝔫 : ℕ in atTop,
      2 ≤ 𝔫 ∧
      8 ≤ (θ 𝔫).K ∧
      18 < excessCorrelation (θ 𝔫) (hA.q 𝔫) * ((θ 𝔫).K : ℝ) ∧
      9 * Real.log (𝔫 : ℝ) ≤
        (1 / 6144 : ℝ) * (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * (((θ 𝔫).K : ℝ) - 6) := by
  have hlog_tendsto : Tendsto (fun 𝔫 : ℕ ↦ Real.log (𝔫 : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_ge2 : ∀ᶠ 𝔫 : ℕ in atTop, 2 ≤ 𝔫 := eventually_ge_atTop 2
  have hev_log_gt18 : ∀ᶠ 𝔫 : ℕ in atTop, 18 < Real.log (𝔫 : ℝ) :=
    hlog_tendsto.eventually (eventually_gt_atTop 18)
  have hev_snr1 : ∀ᶠ 𝔫 : ℕ in atTop,
      (1 : ℝ) ≤ (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * ((θ 𝔫).K : ℝ) / Real.log (𝔫 : ℝ) :=
    hA.snr_tendsto.eventually (eventually_ge_atTop 1)
  have hev_snrC : ∀ᶠ 𝔫 : ℕ in atTop,
      (110592 : ℝ) ≤
        (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * ((θ 𝔫).K : ℝ) / Real.log (𝔫 : ℝ) :=
    hA.snr_tendsto.eventually (eventually_ge_atTop 110592)
  filter_upwards [hev_ge2, hev_log_gt18, hev_snr1, hev_snrC] with 𝔫 h2 hlog18 hsnr1 hsnrC
  have h1 : 1 ≤ 𝔫 := by omega
  have hε := excessCorrelation_pos_and_le_one (θ 𝔫) (hA.ρ_gt 𝔫 h1)
  have hlog_pos : 0 < Real.log (𝔫 : ℝ) := by linarith
  have hε2K : Real.log (𝔫 : ℝ) ≤ (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * ((θ 𝔫).K : ℝ) := by
    have hle := (le_div_iff₀ hlog_pos).mp hsnr1
    linarith
  have hεK_ge : Real.log (𝔫 : ℝ) ≤ excessCorrelation (θ 𝔫) (hA.q 𝔫) * ((θ 𝔫).K : ℝ) := by
    have hsq : (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 ≤ excessCorrelation (θ 𝔫) (hA.q 𝔫) := by
      nlinarith
    have hK0 : (0 : ℝ) ≤ ((θ 𝔫).K : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hK_ge_log : Real.log (𝔫 : ℝ) ≤ ((θ 𝔫).K : ℝ) := by nlinarith [hε.1, hε.2]
  have hK_gt18 : (18 : ℝ) < ((θ 𝔫).K : ℝ) := lt_of_lt_of_le hlog18 hK_ge_log
  have hK12 : (12 : ℝ) ≤ ((θ 𝔫).K : ℝ) := by linarith
  have hK8 : 8 ≤ (θ 𝔫).K := by
    by_contra hlt
    have hK7 : ((θ 𝔫).K : ℝ) ≤ 7 := by exact_mod_cast (by omega : (θ 𝔫).K ≤ 7)
    linarith
  have hε2K_C : 110592 * Real.log (𝔫 : ℝ) ≤
      (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * ((θ 𝔫).K : ℝ) :=
    (le_div_iff₀ hlog_pos).mp hsnrC
  have hhalfK : ((θ 𝔫).K : ℝ) / 2 ≤ ((θ 𝔫).K : ℝ) - 6 := by linarith
  have h9log : 9 * Real.log (𝔫 : ℝ) ≤
      (1 / 6144 : ℝ) * (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * (((θ 𝔫).K : ℝ) - 6) := by
    have hmul : (1 / 12288 : ℝ) * (110592 * Real.log (𝔫 : ℝ)) ≤
        (1 / 12288 : ℝ) * ((excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * ((θ 𝔫).K : ℝ)) := by
      linarith
    have hε2_nn : 0 ≤ (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 := sq_nonneg _
    have hcmp : (1 / 12288 : ℝ) * ((excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * ((θ 𝔫).K : ℝ)) ≤
        (1 / 6144 : ℝ) * (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * (((θ 𝔫).K : ℝ) - 6) := by
      have hid : (1 / 12288 : ℝ) * ((excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * ((θ 𝔫).K : ℝ)) =
          (1 / 6144 : ℝ) * (excessCorrelation (θ 𝔫) (hA.q 𝔫)) ^ 2 * (((θ 𝔫).K : ℝ) / 2) := by
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hhalfK (by positivity)
    linarith
  exact ⟨h2, hK8, lt_of_lt_of_le hlog18 hεK_ge, h9log⟩

end UnionBound

/-! ### 3. Key Lemma 3 and Main Theorem 1 -/

section MainConsistency

/-- **Lemma 3**: under the standing assumptions of Section 6
(`ConsistencyAssumptions θ`) and any sequence of correlated Bernoulli random graphs `(G 𝔫, H 𝔫)`
on `(Ω, P_meas)`, it holds `P_meas`-almost surely that for all sufficiently large `𝔫`,
`(I₀, I₀)` is the strict unique maximizer of `(P, Q) ↦ tr(A₀ P B₀ Qᵀ)` over
`Π_{m,n,K} × Π_{m,n,K}` (for zero-diagonal `±1`-adjacency matrices `A₀, B₀`), i.e.,
`arg max_{P,Q ∈ Π_{m,n,K}} tr(A₀ P B₀ Qᵀ) = {(I₀, I₀)}`. -/
theorem bilinear_unique_maximizer_almost_always {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {θ : ℕ → CorrelatedBernoulliParams} (hA : ConsistencyAssumptions θ)
    (G : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).m))
    (H : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).n))
    (hGH : ∀ 𝔫, 1 ≤ 𝔫 → IsCorrelatedBernoulliGraphs P_meas (θ 𝔫) (G 𝔫) (H 𝔫)) :
    ∀ᵐ ω ∂P_meas, ∀ᶠ 𝔫 : ℕ in atTop,
      let I₀ := canonicalCoreMatrix (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K
      let A₀ := zeroDiagSignedAdjMatrix (G 𝔫 ω)
      let B₀ := zeroDiagSignedAdjMatrix (H 𝔫 ω)
      I₀ ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K ∧
        (∀ P ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K,
          ∀ Q ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K,
            (P, Q) ≠ (I₀, I₀) →
              bilinearMatchingTrace A₀ B₀ P Q < bilinearMatchingTrace A₀ B₀ I₀ I₀) ∧
        {pq : Matrix (Fin (θ 𝔫).m) (Fin (θ 𝔫).n) ℝ × Matrix (Fin (θ 𝔫).m) (Fin (θ 𝔫).n) ℝ |
          pq.1 ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K ∧
          pq.2 ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K ∧
          IsMaxOn (fun x ↦ bilinearMatchingTrace A₀ B₀ x.1 x.2)
            (partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K ×ˢ
              partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K) pq} = {(I₀, I₀)} := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_threshold_of_assumptions hA)
  let bad : ℕ → Set Ω := fun k ↦ badConsistencyEvent (θ (k + N₀)) (G (k + N₀)) (H (k + N₀))
  have hbad_bound : ∀ k : ℕ, P_meas.real (bad k) ≤ 1 / ((k + N₀ : ℕ) : ℝ) ^ 2 := by
    intro k
    have hkN : N₀ ≤ k + N₀ := Nat.le_add_left N₀ k
    obtain ⟨h2, hK8, hεK, h9log⟩ := hN₀ (k + N₀) hkN
    have h1 : 1 ≤ k + N₀ := by omega
    have hε := excessCorrelation_pos_and_le_one (θ (k + N₀)) (hA.ρ_gt (k + N₀) h1)
    have hp_bnd : ∀ i j, i < j → j < max (θ (k + N₀)).m (θ (k + N₀)).n →
        (θ (k + N₀)).p i j ∈ Set.Icc (hA.q (k + N₀)) (1 - hA.q (k + N₀)) := by
      intro i j hij hj
      rw [hA.max_eq (k + N₀) h1] at hj
      exact hA.p_bounds (k + N₀) h1 i j hij hj
    exact badConsistencyEvent_union_bound (θ (k + N₀)) (hGH (k + N₀) h1) h2
      (hA.max_eq (k + N₀) h1) (hA.q_pos (k + N₀) h1) (hA.q_lt_half (k + N₀) h1) hε.1 hp_bnd
      (excessCorrelation_le_rho_sub (θ (k + N₀)) (hA.q (k + N₀))) hK8 hεK h9log
  have hsumm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + N₀ : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff N₀).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hne_top : (∑' k : ℕ, P_meas (bad k)) ≠ ∞ := by
    have hle : ∀ k : ℕ, P_meas (bad k) ≤ ENNReal.ofReal (1 / ((k + N₀ : ℕ) : ℝ) ^ 2) := by
      intro k
      have hne : P_meas (bad k) ≠ ⊤ := measure_ne_top P_meas (bad k)
      rw [← ENNReal.ofReal_toReal hne, ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hbad_bound k)
    exact ne_top_of_le_ne_top hsumm.tsum_ofReal_ne_top (tsum_le_tsum hle)
  have hae := MeasureTheory.ae_eventually_notMem hne_top
  filter_upwards [hae] with ω hω
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨K₀ + N₀, fun 𝔫 h𝔫 ↦ ?_⟩
  have hnot_bad : ω ∉ badConsistencyEvent (θ 𝔫) (G 𝔫) (H 𝔫) := by
    have hkn : K₀ ≤ 𝔫 - N₀ := by omega
    have heq : 𝔫 - N₀ + N₀ = 𝔫 := by omega
    have h_not : ω ∉ bad (𝔫 - N₀) := hK₀ (𝔫 - N₀) hkn
    dsimp only [bad] at h_not
    rwa [heq] at h_not
  dsimp only
  set I₀ := canonicalCoreMatrix (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K
  set A₀ := zeroDiagSignedAdjMatrix (G 𝔫 ω)
  set B₀ := zeroDiagSignedAdjMatrix (H 𝔫 ω)
  have hI₀ : I₀ ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K :=
    canonicalCoreMatrix_mem_partialPermMatrices (θ 𝔫).K_le_m (θ 𝔫).K_le_n
  have hstrict : ∀ P ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K,
      ∀ Q ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K,
        (P, Q) ≠ (I₀, I₀) →
          bilinearMatchingTrace A₀ B₀ P Q < bilinearMatchingTrace A₀ B₀ I₀ I₀ := by
    intro P hP Q hQ hne
    obtain ⟨M₁, hM1, rfl⟩ := exists_boolPartialPerms_of_mem hP
    obtain ⟨M₂, hM2, rfl⟩ := exists_boolPartialPerms_of_mem hQ
    have ht_lt : coreFixedCount (θ 𝔫) (boolToRealMat M₁) (boolToRealMat M₂) < (θ 𝔫).K :=
      coreFixedCount_lt_K (θ 𝔫) hP hQ hne
    have hmem_phi : (M₁, M₂) ∈
        phiBool (θ 𝔫) (coreFixedCount (θ 𝔫) (boolToRealMat M₁) (boolToRealMat M₂)) :=
      mem_phiBool_iff.mpr ⟨hM1, hM2, rfl⟩
    have hnot_pair : ω ∉ badPairEvent (θ 𝔫) (G 𝔫) (H 𝔫) (boolToRealMat M₁) (boolToRealMat M₂) :=
      fun hbad ↦ hnot_bad (Set.mem_iUnion₂.mpr
        ⟨_, Finset.mem_range.mpr ht_lt, Set.mem_iUnion₂.mpr ⟨(M₁, M₂), hmem_phi, hbad⟩⟩)
    change ¬(bilinearMatchingTrace A₀ B₀ I₀ I₀ -
      bilinearMatchingTrace A₀ B₀ (boolToRealMat M₁) (boolToRealMat M₂) ≤ 0) at hnot_pair
    linarith
  refine ⟨hI₀, hstrict, ?_⟩
  ext ⟨P, Q⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hP, hQ, hmax⟩
    by_contra hne
    have hle := @hmax (I₀, I₀) (Set.mem_prod.mpr ⟨hI₀, hI₀⟩)
    dsimp only at hle
    exact not_lt.mpr hle (hstrict P hP Q hQ hne)
  · rintro heq
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
    refine ⟨hI₀, hI₀, fun pq ⟨hP, hQ⟩ ↦ ?_⟩
    rcases pq with ⟨P', Q'⟩
    dsimp only
    by_cases hpq : (P', Q') = (I₀, I₀)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpq
      exact le_rfl
    · exact (hstrict P' hP Q' hQ hpq).le

private lemma bilinearMatchingTrace_add_left {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (P₁ P₂ Q : Matrix α β ℝ) :
    bilinearMatchingTrace A B (P₁ + P₂) Q =
      bilinearMatchingTrace A B P₁ Q + bilinearMatchingTrace A B P₂ Q := by
  simp [bilinearMatchingTrace_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

private lemma bilinearMatchingTrace_smul_left {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (c : ℝ) (P Q : Matrix α β ℝ) :
    bilinearMatchingTrace A B (c • P) Q = c * bilinearMatchingTrace A B P Q := by
  simp [bilinearMatchingTrace_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma bilinearMatchingTrace_add_right {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (P Q₁ Q₂ : Matrix α β ℝ) :
    bilinearMatchingTrace A B P (Q₁ + Q₂) =
      bilinearMatchingTrace A B P Q₁ + bilinearMatchingTrace A B P Q₂ := by
  simp [bilinearMatchingTrace_def, Matrix.mul_add, Matrix.transpose_add, Matrix.trace_add]

private lemma bilinearMatchingTrace_smul_right {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ) (c : ℝ) (P Q : Matrix α β ℝ) :
    bilinearMatchingTrace A B P (c • Q) = c * bilinearMatchingTrace A B P Q := by
  simp [bilinearMatchingTrace_def, Matrix.mul_smul, Matrix.transpose_smul,
    Matrix.trace_smul, smul_eq_mul]

private lemma bilinearMatchingTrace_sum_left {α β ι : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (s : Finset ι) (w : ι → ℝ) (z : ι → Matrix α β ℝ) (Q : Matrix α β ℝ) :
    bilinearMatchingTrace A B (∑ i ∈ s, w i • z i) Q =
      ∑ i ∈ s, w i * bilinearMatchingTrace A B (z i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilinearMatchingTrace_def]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bilinearMatchingTrace_add_left,
      bilinearMatchingTrace_smul_left, ih]

private lemma bilinearMatchingTrace_sum_right {α β ι : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (P : Matrix α β ℝ) (s : Finset ι) (w : ι → ℝ) (z : ι → Matrix α β ℝ) :
    bilinearMatchingTrace A B P (∑ j ∈ s, w j • z j) =
      ∑ j ∈ s, w j * bilinearMatchingTrace A B P (z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilinearMatchingTrace_def]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bilinearMatchingTrace_add_right,
      bilinearMatchingTrace_smul_right, ih]

private lemma bilinearMatchingTrace_sum_smul {α β ι : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix β β ℝ)
    (s : Finset ι) (w : ι → ℝ) (z : ι → Matrix α β ℝ) :
    bilinearMatchingTrace A B (∑ i ∈ s, w i • z i) (∑ j ∈ s, w j • z j) =
      ∑ i ∈ s, ∑ j ∈ s, (w i * w j) * bilinearMatchingTrace A B (z i) (z j) := by
  rw [bilinearMatchingTrace_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bilinearMatchingTrace_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma strictly_maximizes_relaxed_of_bilinear_unique {m n K : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (hKm : K ≤ m) (hKn : K ≤ n)
    (huniq : ∀ P ∈ partialPermMatrices m n K, ∀ Q ∈ partialPermMatrices m n K,
      (P, Q) ≠ (canonicalCoreMatrix m n K, canonicalCoreMatrix m n K) →
        bilinearMatchingTrace A B P Q <
          bilinearMatchingTrace A B (canonicalCoreMatrix m n K) (canonicalCoreMatrix m n K)) :
    let I₀ := canonicalCoreMatrix m n K
    ∀ X ∈ doublySubstochasticFixedSum m n K, X ≠ I₀ →
      matchingTraceObj A B X < matchingTraceObj A B I₀ := by
  intro I₀ X hX hXne
  have hI₀ : I₀ ∈ partialPermMatrices m n K := canonicalCoreMatrix_mem_partialPermMatrices hKm hKn
  rw [← convexHull_partialPermMatrices] at hX
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hXeq⟩ := mem_convexHull_iff_exists_fintype.mp hX
  have hex : ∃ i₀ : ι, 0 < w i₀ ∧ z i₀ ≠ I₀ := by
    by_contra hno
    push Not at hno
    have hsum_eq : ∑ i : ι, w i • z i = I₀ := by
      have hterm : ∀ i : ι, w i • z i = w i • I₀ := fun i ↦ by
        rcases eq_or_lt_of_le (hw0 i) with hi0 | hipos
        · simp [← hi0]
        · rw [hno i hipos]
      simp_rw [hterm, ← Finset.sum_smul, hw1, one_smul]
    exact hXne (hXeq.symm.trans hsum_eq)
  obtain ⟨i₀, hi0_pos, hi0_ne⟩ := hex
  rw [← bilinearMatchingTrace_self, ← bilinearMatchingTrace_self, ← hXeq,
    bilinearMatchingTrace_sum_smul]
  have hsum_prod :
      (∑ i : ι, ∑ j : ι, (w i * w j) * bilinearMatchingTrace A B (z i) (z j)) =
        ∑ p : ι × ι, (w p.1 * w p.2) * bilinearMatchingTrace A B (z p.1) (z p.2) :=
    (Fintype.sum_prod_type
      (fun p : ι × ι ↦ (w p.1 * w p.2) * bilinearMatchingTrace A B (z p.1) (z p.2))).symm
  have hsum_w :
      ∑ p : ι × ι, (w p.1 * w p.2) * bilinearMatchingTrace A B I₀ I₀ =
        bilinearMatchingTrace A B I₀ I₀ := by
    rw [Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.sum_mul]
    have hinner : ∑ i : ι, ∑ j : ι, w i * w j = 1 := by
      calc
        ∑ i : ι, ∑ j : ι, w i * w j = ∑ i : ι, w i * ∑ j : ι, w j :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ i : ι, w i) * ∑ j : ι, w j := (Finset.sum_mul _ _ _).symm
        _ = 1 := by rw [hw1, mul_one]
    rw [hinner, one_mul]
  rw [hsum_prod, ← hsum_w]
  refine Finset.sum_lt_sum (fun p _ ↦ ?_) ⟨(i₀, i₀), Finset.mem_univ _, ?_⟩
  · have hw_nn : 0 ≤ w p.1 * w p.2 := mul_nonneg (hw0 p.1) (hw0 p.2)
    by_cases hp : (z p.1, z p.2) = (I₀, I₀)
    · have hp1 : z p.1 = I₀ := congrArg Prod.fst hp
      have hp2 : z p.2 = I₀ := congrArg Prod.snd hp
      rw [hp1, hp2]
    · exact mul_le_mul_of_nonneg_left (huniq (z p.1) (hz p.1) (z p.2) (hz p.2) hp).le hw_nn
  · have hw_pos : 0 < w i₀ * w i₀ := mul_pos hi0_pos hi0_pos
    have hne_pair : (z i₀, z i₀) ≠ (I₀, I₀) := fun h ↦ hi0_ne (congrArg Prod.fst h)
    exact mul_lt_mul_of_pos_left (huniq (z i₀) (hz i₀) (z i₀) (hz i₀) hne_pair) hw_pos

/-- **Main Theorem 1**: under the standing assumptions of Section 6
(`ConsistencyAssumptions θ`) and any sequence of correlated Bernoulli random graphs `(G 𝔫, H 𝔫)`
on `(Ω, P_meas)`, it holds `P_meas`-almost surely that for all sufficiently large `𝔫`,
`arg max_{X ∈ Π_{m,n,K}} tr(A₀ X B₀ Xᵀ) = arg max_{X ∈ 𝒟_{m,n,K}} tr(A₀ X B₀ Xᵀ) = {I₀}`
(for the Section 6 zero-diagonal `±1`-adjacency matrices `A₀, B₀`), i.e., `I₀` is the strict
unique maximizer over both `Π_{m,n,K}` and its convex relaxation `𝒟_{m,n,K}`. -/
theorem argmax_partialPerm_and_relaxed_eq_singleton_almost_always
    {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {θ : ℕ → CorrelatedBernoulliParams} (hA : ConsistencyAssumptions θ)
    (G : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).m))
    (H : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).n))
    (hGH : ∀ 𝔫, 1 ≤ 𝔫 → IsCorrelatedBernoulliGraphs P_meas (θ 𝔫) (G 𝔫) (H 𝔫)) :
    ∀ᵐ ω ∂P_meas, ∀ᶠ 𝔫 : ℕ in atTop,
      let I₀ := canonicalCoreMatrix (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K
      let A₀ := zeroDiagSignedAdjMatrix (G 𝔫 ω)
      let B₀ := zeroDiagSignedAdjMatrix (H 𝔫 ω)
      {X ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K |
          IsMaxOn (matchingTraceObj A₀ B₀) (partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K) X} =
        {I₀} ∧
      {X ∈ doublySubstochasticFixedSum (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K |
          IsMaxOn (matchingTraceObj A₀ B₀)
            (doublySubstochasticFixedSum (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K) X} = {I₀} := by
  have hlemma3 := bilinear_unique_maximizer_almost_always hA G H hGH
  filter_upwards [hlemma3] with ω hω
  filter_upwards [hω] with 𝔫 ⟨hI₀, hstrict, _⟩
  dsimp only at hI₀ hstrict ⊢
  set I₀ := canonicalCoreMatrix (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K
  set A₀ := zeroDiagSignedAdjMatrix (G 𝔫 ω)
  set B₀ := zeroDiagSignedAdjMatrix (H 𝔫 ω)
  have hI₀_rel : I₀ ∈ doublySubstochasticFixedSum (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K :=
    partialPermMatrices_subset_doublySubstochasticFixedSum _ _ _ hI₀
  have hstrict_rel :=
    strictly_maximizes_relaxed_of_bilinear_unique A₀ B₀ (θ 𝔫).K_le_m (θ 𝔫).K_le_n hstrict
  have hmax_rel :
      IsMaxOn (matchingTraceObj A₀ B₀)
        (doublySubstochasticFixedSum (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K) I₀ := by
    intro X hX
    change matchingTraceObj A₀ B₀ X ≤ matchingTraceObj A₀ B₀ I₀
    by_cases hXeq : X = I₀
    · rw [hXeq]
    · exact (hstrict_rel X hX hXeq).le
  have hmax_perm :
      IsMaxOn (matchingTraceObj A₀ B₀) (partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K) I₀ :=
    fun X hX ↦ hmax_rel (partialPermMatrices_subset_doublySubstochasticFixedSum _ _ _ hX)
  constructor
  · ext X
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hX, hXmax⟩ ↦ ?_, ?_⟩
    · by_contra hXne
      have hle : matchingTraceObj A₀ B₀ I₀ ≤ matchingTraceObj A₀ B₀ X := hXmax hI₀
      exact not_lt.mpr hle
        (hstrict_rel X (partialPermMatrices_subset_doublySubstochasticFixedSum _ _ _ hX) hXne)
    · rintro rfl
      exact ⟨hI₀, hmax_perm⟩
  · ext X
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hX, hXmax⟩ ↦ ?_, ?_⟩
    · by_contra hXne
      have hle : matchingTraceObj A₀ B₀ I₀ ≤ matchingTraceObj A₀ B₀ X := hXmax hI₀_rel
      exact not_lt.mpr hle (hstrict_rel X hX hXne)
    · rintro rfl
      exact ⟨hI₀_rel, hmax_rel⟩

/-- Corollary of Theorem 1 for the `-1`-diagonal `±1`-adjacency matrices
`signedAdjMatrix` on `Π_{m,n,K}` (by diagonal shift invariance, lines 733–746). -/
theorem argmax_signedAdjMatrix_partialPerm_eq_singleton_almost_always
    {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas]
    {θ : ℕ → CorrelatedBernoulliParams} (hA : ConsistencyAssumptions θ)
    (G : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).m))
    (H : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).n))
    (hGH : ∀ 𝔫, 1 ≤ 𝔫 → IsCorrelatedBernoulliGraphs P_meas (θ 𝔫) (G 𝔫) (H 𝔫)) :
    ∀ᵐ ω ∂P_meas, ∀ᶠ 𝔫 : ℕ in atTop,
      let I₀ := canonicalCoreMatrix (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K
      let A := signedAdjMatrix (G 𝔫 ω)
      let B := signedAdjMatrix (H 𝔫 ω)
      {X ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K |
          IsMaxOn (matchingTraceObj A B) (partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K) X} =
        {I₀} := by
  have hthm := argmax_partialPerm_and_relaxed_eq_singleton_almost_always hA G H hGH
  filter_upwards [hthm] with ω hω
  filter_upwards [hω] with 𝔫 h𝔫
  dsimp only at h𝔫 ⊢
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hX, hXmax⟩
    have hXmax₀ : IsMaxOn
        (matchingTraceObj (zeroDiagSignedAdjMatrix (G 𝔫 ω)) (zeroDiagSignedAdjMatrix (H 𝔫 ω)))
        (partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K) X :=
      (isMaxOn_matchingTraceObj_zeroDiag_iff (G 𝔫 ω) (H 𝔫 ω) hX).mp hXmax
    have hmem : X ∈ ({canonicalCoreMatrix (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K} :
        Set (Matrix (Fin (θ 𝔫).m) (Fin (θ 𝔫).n) ℝ)) := by
      rw [← h𝔫.1]
      exact ⟨hX, hXmax₀⟩
    exact Set.mem_singleton_iff.mp hmem
  · rintro rfl
    have hmem : canonicalCoreMatrix (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K ∈
        {X ∈ partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K |
          IsMaxOn (matchingTraceObj (zeroDiagSignedAdjMatrix (G 𝔫 ω))
            (zeroDiagSignedAdjMatrix (H 𝔫 ω)))
            (partialPermMatrices (θ 𝔫).m (θ 𝔫).n (θ 𝔫).K) X} := by
      rw [h𝔫.1]
      exact Set.mem_singleton _
    exact ⟨hmem.1, (isMaxOn_matchingTraceObj_zeroDiag_iff (G 𝔫 ω) (H 𝔫 ω) hmem.1).mpr hmem.2⟩

end MainConsistency

/-! ### 4. Correlated Erdős–Rényi Model (Section 4) and Joint Non-Vacuity -/

section ErdosRenyiAndNonVacuity

/-- Sample space for a countable sequence of coupled correlated Bernoulli random graph pairs
`(G 𝔫, H 𝔫)` indexed by `𝔫 : ℕ`. -/
abbrev CorrelatedBernoulliSeqOmega (θ : ℕ → CorrelatedBernoulliParams) : Type :=
  ∀ 𝔫 : ℕ, CouplingCoord (θ 𝔫) → Bool

/-- Canonical infinite product probability measure on `CorrelatedBernoulliSeqOmega θ`. -/
@[expose] noncomputable def correlatedBernoulliSeqMeasure
    (θ : ℕ → CorrelatedBernoulliParams) :
    Measure (CorrelatedBernoulliSeqOmega θ) :=
  Measure.infinitePi fun 𝔫 ↦ correlatedBernoulliSampleMeasure (θ 𝔫)

/-- Definitional equality for `correlatedBernoulliSeqMeasure`. -/
lemma correlatedBernoulliSeqMeasure_def (θ : ℕ → CorrelatedBernoulliParams) :
    correlatedBernoulliSeqMeasure θ =
      Measure.infinitePi fun 𝔫 ↦ correlatedBernoulliSampleMeasure (θ 𝔫) := rfl

/-- `correlatedBernoulliSeqMeasure θ` is a probability measure. -/
instance isProbabilityMeasure_correlatedBernoulliSeqMeasure
    (θ : ℕ → CorrelatedBernoulliParams) :
    IsProbabilityMeasure (correlatedBernoulliSeqMeasure θ) where
  measure_univ := by
    have hset : (Set.univ : Set (CorrelatedBernoulliSeqOmega θ)) =
        Set.pi (∅ : Finset ℕ) (fun _ ↦ Set.univ) := by simp
    rw [correlatedBernoulliSeqMeasure_def, hset,
      Measure.infinitePi_pi (fun 𝔫 ↦ correlatedBernoulliSampleMeasure (θ 𝔫))
        (fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)),
      Finset.prod_empty]

/-- First random graph `G_𝔫(ω)` in the sequence probability space. -/
@[expose] def seqGraphG (θ : ℕ → CorrelatedBernoulliParams) (𝔫 : ℕ)
    (ω : CorrelatedBernoulliSeqOmega θ) : SimpleGraph (Fin (θ 𝔫).m) :=
  couplingGraphG (θ 𝔫) (ω 𝔫)

/-- Second random graph `H_𝔫(ω)` in the sequence probability space. -/
@[expose] def seqGraphH (θ : ℕ → CorrelatedBernoulliParams) (𝔫 : ℕ)
    (ω : CorrelatedBernoulliSeqOmega θ) : SimpleGraph (Fin (θ 𝔫).n) :=
  couplingGraphH (θ 𝔫) (ω 𝔫)

/-- Definitional equality for `seqGraphG`. -/
lemma seqGraphG_def (θ : ℕ → CorrelatedBernoulliParams) (𝔫 : ℕ)
    (ω : CorrelatedBernoulliSeqOmega θ) :
    seqGraphG θ 𝔫 ω = couplingGraphG (θ 𝔫) (ω 𝔫) := rfl

/-- Definitional equality for `seqGraphH`. -/
lemma seqGraphH_def (θ : ℕ → CorrelatedBernoulliParams) (𝔫 : ℕ)
    (ω : CorrelatedBernoulliSeqOmega θ) :
    seqGraphH θ 𝔫 ω = couplingGraphH (θ 𝔫) (ω 𝔫) := rfl

/-- At every index `𝔫 : ℕ`, `(seqGraphG θ 𝔫, seqGraphH θ 𝔫)` under
`correlatedBernoulliSeqMeasure θ` realizes `IsCorrelatedBernoulliGraphs`. -/
theorem isCorrelatedBernoulliGraphs_seqGraph (θ : ℕ → CorrelatedBernoulliParams) (𝔫 : ℕ) :
    IsCorrelatedBernoulliGraphs (correlatedBernoulliSeqMeasure θ) (θ 𝔫)
      (seqGraphG θ 𝔫) (seqGraphH θ 𝔫) := by
  have hev : MeasurePreserving (fun ω : CorrelatedBernoulliSeqOmega θ ↦ ω 𝔫)
      (correlatedBernoulliSeqMeasure θ) (correlatedBernoulliSampleMeasure (θ 𝔫)) :=
    measurePreserving_eval_infinitePi (fun 𝔫 ↦ correlatedBernoulliSampleMeasure (θ 𝔫)) 𝔫
  have hc := isCorrelatedBernoulliGraphs_coupling (θ 𝔫)
  have hmeas_eval : Measurable (fun ω : CorrelatedBernoulliSeqOmega θ ↦ ω 𝔫) :=
    measurable_pi_apply 𝔫
  refine ⟨Measurable.comp hc.1 hmeas_eval, Measurable.comp hc.2.1 hmeas_eval,
    fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j a b hij ↦ ?_, fun i j a b hij hjK ↦ ?_, ?_⟩
  · have hpre : {ω : CorrelatedBernoulliSeqOmega θ | (seqGraphG θ 𝔫 ω).Adj i j} =
        (fun ω ↦ ω 𝔫) ⁻¹' {ω' | (couplingGraphG (θ 𝔫) ω').Adj i j} := rfl
    have hms : NullMeasurableSet {ω' | (couplingGraphG (θ 𝔫) ω').Adj i j}
        (correlatedBernoulliSampleMeasure (θ 𝔫)) :=
      ((SimpleGraph.measurable_iff_adj.mp hc.1 i j).setOf).nullMeasurableSet
    rw [hpre, hev.measureReal_preimage hms]
    exact hc.2.2.1 i j hij
  · have hpre : {ω : CorrelatedBernoulliSeqOmega θ | (seqGraphH θ 𝔫 ω).Adj i j} =
        (fun ω ↦ ω 𝔫) ⁻¹' {ω' | (couplingGraphH (θ 𝔫) ω').Adj i j} := rfl
    have hms : NullMeasurableSet {ω' | (couplingGraphH (θ 𝔫) ω').Adj i j}
        (correlatedBernoulliSampleMeasure (θ 𝔫)) :=
      ((SimpleGraph.measurable_iff_adj.mp hc.2.1 i j).setOf).nullMeasurableSet
    rw [hpre, hev.measureReal_preimage hms]
    exact hc.2.2.2.1 i j hij
  · have hpre : {ω : CorrelatedBernoulliSeqOmega θ |
        adjBool (seqGraphG θ 𝔫 ω) (Fin.castLE (θ 𝔫).K_le_m i) (Fin.castLE (θ 𝔫).K_le_m j) = a ∧
        adjBool (seqGraphH θ 𝔫 ω) (Fin.castLE (θ 𝔫).K_le_n i) (Fin.castLE (θ 𝔫).K_le_n j) = b} =
        (fun ω ↦ ω 𝔫) ⁻¹' {ω' |
          adjBool (couplingGraphG (θ 𝔫) ω') (Fin.castLE (θ 𝔫).K_le_m i)
            (Fin.castLE (θ 𝔫).K_le_m j) = a ∧
          adjBool (couplingGraphH (θ 𝔫) ω') (Fin.castLE (θ 𝔫).K_le_n i)
            (Fin.castLE (θ 𝔫).K_le_n j) = b} := rfl
    have hms : NullMeasurableSet {ω' : CouplingCoord (θ 𝔫) → Bool |
          adjBool (couplingGraphG (θ 𝔫) ω') (Fin.castLE (θ 𝔫).K_le_m i)
            (Fin.castLE (θ 𝔫).K_le_m j) = a ∧
          adjBool (couplingGraphH (θ 𝔫) ω') (Fin.castLE (θ 𝔫).K_le_n i)
            (Fin.castLE (θ 𝔫).K_le_n j) = b}
        (correlatedBernoulliSampleMeasure (θ 𝔫)) :=
      (Set.toFinite _).measurableSet.nullMeasurableSet
    rw [hpre, hev.measureReal_preimage hms]
    exact hc.2.2.2.2.1 i j a b hij
  · have hpre : {ω : CorrelatedBernoulliSeqOmega θ |
        adjBool (seqGraphG θ 𝔫 ω) (Fin.castLE (min_le_left _ _) i)
          (Fin.castLE (min_le_left _ _) j) = a ∧
        adjBool (seqGraphH θ 𝔫 ω) (Fin.castLE (min_le_right _ _) i)
          (Fin.castLE (min_le_right _ _) j) = b} =
        (fun ω ↦ ω 𝔫) ⁻¹' {ω' |
          adjBool (couplingGraphG (θ 𝔫) ω') (Fin.castLE (min_le_left _ _) i)
            (Fin.castLE (min_le_left _ _) j) = a ∧
          adjBool (couplingGraphH (θ 𝔫) ω') (Fin.castLE (min_le_right _ _) i)
            (Fin.castLE (min_le_right _ _) j) = b} := rfl
    have hms : NullMeasurableSet {ω' : CouplingCoord (θ 𝔫) → Bool |
          adjBool (couplingGraphG (θ 𝔫) ω') (Fin.castLE (min_le_left _ _) i)
            (Fin.castLE (min_le_left _ _) j) = a ∧
          adjBool (couplingGraphH (θ 𝔫) ω') (Fin.castLE (min_le_right _ _) i)
            (Fin.castLE (min_le_right _ _) j) = b}
        (correlatedBernoulliSampleMeasure (θ 𝔫)) :=
      (Set.toFinite _).measurableSet.nullMeasurableSet
    rw [hpre, hev.measureReal_preimage hms]
    exact hc.2.2.2.2.2.1 i j a b hij hjK
  · let F : CouplingEdge (θ 𝔫) → (CouplingCoord (θ 𝔫) → Bool) → Bool × Bool :=
      fun e ω' ↦
        ((if h1 : (e.1.1 : ℕ) < (θ 𝔫).m then
            if h2 : (e.1.2 : ℕ) < (θ 𝔫).m then
              adjBool (couplingGraphG (θ 𝔫) ω') ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
            else false
          else false),
         (if h1 : (e.1.1 : ℕ) < (θ 𝔫).n then
            if h2 : (e.1.2 : ℕ) < (θ 𝔫).n then
              adjBool (couplingGraphH (θ 𝔫) ω') ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
            else false
          else false))
    have hadjG : ∀ u v : Fin (θ 𝔫).m,
        Measurable fun ω' ↦ adjBool (couplingGraphG (θ 𝔫) ω') u v := fun u v ↦ by
      classical
      have hs : MeasurableSet {ω' | (couplingGraphG (θ 𝔫) ω').Adj u v} :=
        (SimpleGraph.measurable_iff_adj.mp hc.1 u v).setOf
      have hfun : (fun ω' ↦ adjBool (couplingGraphG (θ 𝔫) ω') u v) =
          fun ω' ↦ if (couplingGraphG (θ 𝔫) ω').Adj u v then true else false := by
        funext ω'
        by_cases h : (couplingGraphG (θ 𝔫) ω').Adj u v <;> simp [h]
      rw [hfun]
      exact Measurable.ite hs measurable_const measurable_const
    have hadjH : ∀ u v : Fin (θ 𝔫).n,
        Measurable fun ω' ↦ adjBool (couplingGraphH (θ 𝔫) ω') u v := fun u v ↦ by
      classical
      have hs : MeasurableSet {ω' | (couplingGraphH (θ 𝔫) ω').Adj u v} :=
        (SimpleGraph.measurable_iff_adj.mp hc.2.1 u v).setOf
      have hfun : (fun ω' ↦ adjBool (couplingGraphH (θ 𝔫) ω') u v) =
          fun ω' ↦ if (couplingGraphH (θ 𝔫) ω').Adj u v then true else false := by
        funext ω'
        by_cases h : (couplingGraphH (θ 𝔫) ω').Adj u v <;> simp [h]
      rw [hfun]
      exact Measurable.ite hs measurable_const measurable_const
    have hF_meas : ∀ e : CouplingEdge (θ 𝔫), Measurable (F e) := fun e ↦
      Measurable.prodMk
        (by
          split_ifs with h1 h2
          · exact hadjG ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
          · exact measurable_const
          · exact measurable_const)
        (by
          split_ifs with h1 h2
          · exact hadjH ⟨e.1.1, h1⟩ ⟨e.1.2, h2⟩
          · exact measurable_const
          · exact measurable_const)
    have hF_pi : (correlatedBernoulliSampleMeasure (θ 𝔫)).map (fun ω' e ↦ F e ω') =
        Measure.pi fun e ↦ (correlatedBernoulliSampleMeasure (θ 𝔫)).map (F e) :=
      (iIndepFun_iff_map_fun_eq_pi_map fun e ↦ (hF_meas e).aemeasurable).mp hc.2.2.2.2.2.2
    refine (iIndepFun_iff_map_fun_eq_pi_map fun e ↦
      ((hF_meas e).comp hmeas_eval).aemeasurable).mpr ?_
    have hall_meas : Measurable (fun ω' : CouplingCoord (θ 𝔫) → Bool ↦ fun e ↦ F e ω') :=
      measurable_pi_iff.mpr hF_meas
    have hcomp1 : (fun ω : CorrelatedBernoulliSeqOmega θ ↦ fun e ↦ F e (ω 𝔫)) =
        (fun ω' e ↦ F e ω') ∘ fun ω ↦ ω 𝔫 := rfl
    change (correlatedBernoulliSeqMeasure θ).map (fun ω e ↦ F e (ω 𝔫)) =
      Measure.pi fun e ↦ (correlatedBernoulliSeqMeasure θ).map (fun ω ↦ F e (ω 𝔫))
    rw [hcomp1, ← Measure.map_map hall_meas hmeas_eval, hev.map_eq, hF_pi]
    congr 1
    funext e
    have hcomp2 : (fun ω : CorrelatedBernoulliSeqOmega θ ↦ F e (ω 𝔫)) =
        F e ∘ fun ω ↦ ω 𝔫 := rfl
    rw [hcomp2, ← Measure.map_map (hF_meas e) hmeas_eval, hev.map_eq]

/-- Parameter specification of the correlated Erdős–Rényi random graph model (Section 4, lines
428–604) as a constant-probability, constant-core-correlation
specialization of `CorrelatedBernoulliParams`. -/
@[expose] def erdosRenyiParams (n K : ℕ) (hK : 1 ≤ K) (hKn : K ≤ n) (p ρ : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : CorrelatedBernoulliParams where
  m := n
  n := n
  K := K
  K_pos := hK
  K_le_m := hKn
  K_le_n := hKn
  p _ _ := p
  p_mem_Icc _ _ _ _ := hp
  ρ _ _ := ρ
  ρ_mem_Icc _ _ _ _ := hρ

/-- Parameter specification of the unequal-size (`m ≠ n` allowed) correlated Erdős–Rényi random
graph model (Section 4, lines 428–604) as a constant-probability,
constant-core-correlation specialization of `CorrelatedBernoulliParams`. -/
@[expose] def erdosRenyiRectParams (m n K : ℕ) (hK : 1 ≤ K) (hKm : K ≤ m) (hKn : K ≤ n)
    (p ρ : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    CorrelatedBernoulliParams where
  m := m
  n := n
  K := K
  K_pos := hK
  K_le_m := hKm
  K_le_n := hKn
  p _ _ := p
  p_mem_Icc _ _ _ _ := hp
  ρ _ _ := ρ
  ρ_mem_Icc _ _ _ _ := hρ

/-- **Standing-hypothesis non-vacuity**: the correlated Erdős–Rényi sequence with
`n(𝔫) = K(𝔫) = max 1 𝔫`, `p = 1/2`, `ρ = 1/2`, and `q(𝔫) = 1/4` satisfies `ConsistencyAssumptions`,
is realized by `(seqGraphG θ, seqGraphH θ)` under `correlatedBernoulliSeqMeasure θ`, and hence
satisfies the hypotheses of both Lemma 3 and Theorem 1 simultaneously. -/
theorem exists_consistencyAssumptions_and_realization :
    ∃ (θ : ℕ → CorrelatedBernoulliParams) (hA : ConsistencyAssumptions θ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P_meas : Measure Ω) (_ : IsProbabilityMeasure P_meas)
      (G : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).m))
      (H : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).n)),
      (∀ 𝔫, 1 ≤ 𝔫 → IsCorrelatedBernoulliGraphs P_meas (θ 𝔫) (G 𝔫) (H 𝔫)) ∧
      (∀ 𝔫, hA.q 𝔫 = 1 / 4) ∧
      (∀ 𝔫, 2 ≤ 𝔫 → (θ 𝔫).m = 𝔫 ∧ (θ 𝔫).n = 𝔫 ∧ (θ 𝔫).K = 𝔫) := by
  let θ : ℕ → CorrelatedBernoulliParams := fun 𝔫 ↦
    erdosRenyiParams (max 1 𝔫) (max 1 𝔫) (le_max_left 1 𝔫) le_rfl (1 / 2) (1 / 2)
      (by constructor <;> norm_num) (by constructor <;> norm_num)
  have heps_eq : ∀ 𝔫, 2 ≤ 𝔫 → excessCorrelation (θ 𝔫) (1 / 4) = 1 / 4 := by
    intro 𝔫 h𝔫
    have hK2 : 2 ≤ (θ 𝔫).K := by
      change 2 ≤ max 1 𝔫
      omega
    rw [excessCorrelation_def, dite_eq_left_of_eq_true (eq_true hK2)]
    let pairs := (Finset.range (θ 𝔫).K ×ˢ Finset.range (θ 𝔫).K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
    have hne : pairs.Nonempty := by
      refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, Nat.zero_lt_one⟩⟩
      exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    apply le_antisymm
    · have h01 : (0, 1) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, Nat.zero_lt_one⟩
      have hle :=
        Finset.inf'_le (fun p : ℕ × ℕ ↦ (θ 𝔫).ρ p.1 p.2 - (1 - 2 * (1 / 4 : ℝ)) ^ 2) h01
      refine hle.trans (le_of_eq ?_)
      norm_num [θ, erdosRenyiParams]
    · refine Finset.le_inf' hne _ fun p _ ↦ ?_
      norm_num [θ, erdosRenyiParams]
  have hsnr : Tendsto
      (fun 𝔫 : ℕ ↦ (excessCorrelation (θ 𝔫) (1 / 4)) ^ 2 * ((θ 𝔫).K : ℝ) / Real.log (𝔫 : ℝ))
      atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    set C : ℝ := max B 1
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    have hbound := Real.isLittleO_log_id_atTop.bound (c := 1 / (16 * C)) (by positivity)
    have hlog_nat : ∀ᶠ 𝔫 : ℕ in atTop,
        ‖Real.log (𝔫 : ℝ)‖ ≤ (1 / (16 * C)) * ‖(𝔫 : ℝ)‖ :=
      tendsto_natCast_atTop_atTop.eventually hbound
    have hev : ∀ᶠ 𝔫 : ℕ in atTop,
        2 ≤ 𝔫 ∧ ‖Real.log (𝔫 : ℝ)‖ ≤ (1 / (16 * C)) * ‖(𝔫 : ℝ)‖ :=
      (eventually_ge_atTop 2).and hlog_nat
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨N, fun 𝔫 h𝔫 ↦ ?_⟩
    obtain ⟨h2, hlog⟩ := hN 𝔫 h𝔫
    have hlog_pos : 0 < Real.log (𝔫 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < 𝔫))
    have h𝔫_nn : 0 ≤ (𝔫 : ℝ) := Nat.cast_nonneg 𝔫
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg h𝔫_nn] at hlog
    have hK_eq : ((θ 𝔫).K : ℝ) = (𝔫 : ℝ) := by
      have : max 1 𝔫 = 𝔫 := max_eq_right (by omega)
      simp [θ, erdosRenyiParams, this]
    rw [heps_eq 𝔫 h2, hK_eq]
    have hCB : B ≤ C := le_max_left B 1
    have hmul : 16 * C * Real.log (𝔫 : ℝ) ≤ (𝔫 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 16 * C by positivity)
      have hid : 16 * C * (1 / (16 * C) * (𝔫 : ℝ)) = (𝔫 : ℝ) := by
        field_simp [hC_pos.ne']
      linarith
    have hdiv : C ≤ (1 / 4 : ℝ) ^ 2 * (𝔫 : ℝ) / Real.log (𝔫 : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      linarith
    exact hCB.trans hdiv
  let hA : ConsistencyAssumptions θ :=
    { max_eq := fun 𝔫 h1 ↦ by simp [θ, erdosRenyiParams, max_eq_right h1]
      q := fun _ ↦ 1 / 4
      q_pos := fun _ _ ↦ by norm_num
      q_lt_half := fun _ _ ↦ by norm_num
      p_bounds := fun 𝔫 _ _ _ _ _ ↦ by constructor <;> norm_num [θ, erdosRenyiParams]
      ρ_gt := fun 𝔫 _ _ _ _ _ ↦ by norm_num [θ, erdosRenyiParams]
      snr_tendsto := hsnr }
  refine ⟨θ, hA, CorrelatedBernoulliSeqOmega θ, inferInstance, correlatedBernoulliSeqMeasure θ,
    inferInstance, seqGraphG θ, seqGraphH θ,
    fun 𝔫 _ ↦ isCorrelatedBernoulliGraphs_seqGraph θ 𝔫, fun _ ↦ rfl, fun 𝔫 h2 ↦ ?_⟩
  have hm : max 1 𝔫 = 𝔫 := max_eq_right (by omega)
  simp [θ, erdosRenyiParams, hm]

private noncomputable def decayingQSeq (𝔫 : ℕ) : ℝ :=
  1 / ((Nat.sqrt (Nat.sqrt 𝔫) + 4 : ℕ) : ℝ)

private lemma decayingQSeq_pos (𝔫 : ℕ) : 0 < decayingQSeq 𝔫 := by
  dsimp only [decayingQSeq]
  positivity

private lemma decayingQSeq_le_quarter (𝔫 : ℕ) : decayingQSeq 𝔫 ≤ 1 / 4 := by
  dsimp only [decayingQSeq]
  rw [one_div_le_one_div (by positivity) (by norm_num)]
  exact_mod_cast (by omega : 4 ≤ Nat.sqrt (Nat.sqrt 𝔫) + 4)

private lemma decayingQSeq_lt_half (𝔫 : ℕ) : decayingQSeq 𝔫 < 1 / 2 :=
  lt_of_le_of_lt (decayingQSeq_le_quarter 𝔫) (by norm_num)

private noncomputable def decayingRectParams (𝔫 : ℕ) : CorrelatedBernoulliParams :=
  erdosRenyiRectParams (max 1 (𝔫 - 1)) (max 1 𝔫) (max 1 (𝔫 - 1))
    (le_max_left 1 (𝔫 - 1)) le_rfl (max_le_max_left 1 (Nat.sub_le 𝔫 1))
    (decayingQSeq 𝔫) 1 ⟨(decayingQSeq_pos 𝔫).le, (decayingQSeq_le_quarter 𝔫).trans (by norm_num)⟩
    (by constructor <;> norm_num)

private lemma excessCorrelation_decayingRectParams {𝔫 : ℕ} (h𝔫 : 3 ≤ 𝔫) :
    excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫) =
      1 - (1 - 2 * decayingQSeq 𝔫) ^ 2 := by
  have hK2 : 2 ≤ (decayingRectParams 𝔫).K := by
    change 2 ≤ max 1 (𝔫 - 1)
    omega
  rw [excessCorrelation_def, dite_eq_left_of_eq_true (eq_true hK2)]
  let pairs := (Finset.range (decayingRectParams 𝔫).K ×ˢ
    Finset.range (decayingRectParams 𝔫).K).filter fun p : ℕ × ℕ ↦ p.1 < p.2
  have hne : pairs.Nonempty := by
    refine ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, Nat.zero_lt_one⟩⟩
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  apply le_antisymm
  · have h01 : (0, 1) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, Nat.zero_lt_one⟩
    exact Finset.inf'_le
      (fun p : ℕ × ℕ ↦ (decayingRectParams 𝔫).ρ p.1 p.2 - (1 - 2 * decayingQSeq 𝔫) ^ 2) h01
  · exact Finset.le_inf' hne _ fun p _ ↦ le_rfl

private lemma sqrt_sqrt_pow_four_le (𝔫 : ℕ) :
    (Nat.sqrt (Nat.sqrt 𝔫) : ℝ) ^ 4 ≤ (𝔫 : ℝ) := by
  set t := Nat.sqrt (Nat.sqrt 𝔫)
  have h1 : t * t ≤ Nat.sqrt 𝔫 := Nat.sqrt_le (Nat.sqrt 𝔫)
  have h2 : Nat.sqrt 𝔫 * Nat.sqrt 𝔫 ≤ 𝔫 := Nat.sqrt_le 𝔫
  have hnat : t ^ 4 ≤ 𝔫 := by
    calc
      t ^ 4 = (t * t) * (t * t) := by ring
      _ ≤ Nat.sqrt 𝔫 * Nat.sqrt 𝔫 := Nat.mul_le_mul h1 h1
      _ ≤ 𝔫 := h2
  exact_mod_cast hnat

private lemma log_le_four_mul_sqrt_sqrt {𝔫 : ℕ} (h1 : 1 ≤ 𝔫) :
    Real.log (𝔫 : ℝ) ≤ 4 * (Nat.sqrt (Nat.sqrt 𝔫) : ℝ) := by
  set s := Nat.sqrt 𝔫
  set t := Nat.sqrt s
  have h1s : s < (t + 1) * (t + 1) := Nat.lt_succ_sqrt s
  have h2n : 𝔫 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt 𝔫
  have hnat : 𝔫 ≤ (t + 1) ^ 4 := by
    calc
      𝔫 ≤ (s + 1) * (s + 1) := h2n.le
      _ ≤ ((t + 1) * (t + 1)) * ((t + 1) * (t + 1)) := Nat.mul_le_mul h1s h1s
      _ = (t + 1) ^ 4 := by ring
  have hr : (𝔫 : ℝ) ≤ ((t : ℝ) + 1) ^ 4 := by exact_mod_cast hnat
  have hle : Real.log (𝔫 : ℝ) ≤ Real.log (((t : ℝ) + 1) ^ 4) :=
    Real.log_le_log (by exact_mod_cast h1) hr
  have hpow : Real.log (((t : ℝ) + 1) ^ 4) = 4 * Real.log ((t : ℝ) + 1) := by
    rw [Real.log_pow]
    norm_num
  have hlog1 : Real.log ((t : ℝ) + 1) ≤ (t : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1)
    linarith
  linarith

private lemma decayingQSeq_tendsto : Tendsto decayingQSeq atTop (nhds 0) := by
  have hsqrt_tendsto :
      Tendsto (fun 𝔫 : ℕ ↦ ((Nat.sqrt (Nat.sqrt 𝔫) + 4 : ℕ) : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    refine ⟨(Nat.ceil B) ^ 4, fun 𝔫 h𝔫 ↦ ?_⟩
    set M := Nat.ceil B
    have h1 : M * M ≤ Nat.sqrt 𝔫 := Nat.le_sqrt.mpr (by
      calc
        (M * M) * (M * M) = M ^ 4 := by ring
        _ ≤ 𝔫 := h𝔫)
    have h2 : M ≤ Nat.sqrt (Nat.sqrt 𝔫) := Nat.le_sqrt.mpr h1
    have hB : B ≤ (M : ℝ) := Nat.le_ceil B
    have hM : (M : ℝ) ≤ ((Nat.sqrt (Nat.sqrt 𝔫) + 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ Nat.sqrt (Nat.sqrt 𝔫) + 4)
    exact hB.trans hM
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsqrt_tendsto

private lemma decayingRectParams_snr_tendsto :
    Tendsto
      (fun 𝔫 : ℕ ↦
        (excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫)) ^ 2 *
          ((decayingRectParams 𝔫).K : ℝ) / Real.log (𝔫 : ℝ))
      atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  set M : ℕ := max 2 (Nat.ceil (8 * B))
  refine ⟨M ^ 4, fun 𝔫 h𝔫 ↦ ?_⟩
  have hM2 : 2 ≤ M := le_max_left 2 _
  have h16 : 16 ≤ M ^ 4 := by
    calc
      16 = 2 ^ 4 := by norm_num
      _ ≤ M ^ 4 := Nat.pow_le_pow_left hM2 4
  have h𝔫16 : 16 ≤ 𝔫 := h16.trans h𝔫
  have h1 : M * M ≤ Nat.sqrt 𝔫 := Nat.le_sqrt.mpr (by
    calc
      (M * M) * (M * M) = M ^ 4 := by ring
      _ ≤ 𝔫 := h𝔫)
  have hMt : M ≤ Nat.sqrt (Nat.sqrt 𝔫) := Nat.le_sqrt.mpr h1
  set t : ℕ := Nat.sqrt (Nat.sqrt 𝔫)
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (hM2.trans hMt)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hMB : 8 * B ≤ (t : ℝ) :=
    (Nat.le_ceil (8 * B)).trans (by exact_mod_cast (le_trans (le_max_right 2 _) hMt))
  have hlog_pos : 0 < Real.log (𝔫 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < 𝔫))
  have hlog_ub : Real.log (𝔫 : ℝ) ≤ 4 * (t : ℝ) := log_le_four_mul_sqrt_sqrt (by omega)
  have heps_lb : 1 / (t : ℝ) ≤ excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫) := by
    rw [excessCorrelation_decayingRectParams (by omega)]
    have h4 : 1 - (1 - 2 * decayingQSeq 𝔫) ^ 2 = 4 * decayingQSeq 𝔫 * (1 - decayingQSeq 𝔫) := by
      ring
    have hq4 : 3 / 4 ≤ 1 - decayingQSeq 𝔫 := by linarith [decayingQSeq_le_quarter 𝔫]
    have h3q : 3 * decayingQSeq 𝔫 ≤ 1 - (1 - 2 * decayingQSeq 𝔫) ^ 2 := by
      rw [h4]
      nlinarith [decayingQSeq_pos 𝔫]
    have h1t : 1 / (t : ℝ) ≤ 3 * decayingQSeq 𝔫 := by
      change 1 / (t : ℝ) ≤ 3 * (1 / ((t + 4 : ℕ) : ℝ))
      rw [show 3 * (1 / ((t + 4 : ℕ) : ℝ)) = 3 / ((t : ℝ) + 4) by push_cast; ring]
      rw [div_le_div_iff₀ ht_pos (by positivity)]
      linarith
    exact h1t.trans h3q
  have heps2_lb :
      1 / (t : ℝ) ^ 2 ≤ (excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫)) ^ 2 := by
    have hsq :
        (1 / (t : ℝ)) ^ 2 ≤ (excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫)) ^ 2 :=
      sq_le_sq' (by linarith [show (0 : ℝ) < 1 / (t : ℝ) by positivity]) heps_lb
    simpa [div_pow] using hsq
  have hK_eq : ((decayingRectParams 𝔫).K : ℝ) = (𝔫 : ℝ) - 1 := by
    have hm : max 1 (𝔫 - 1) = 𝔫 - 1 := max_eq_right (by omega)
    change ((max 1 (𝔫 - 1) : ℕ) : ℝ) = (𝔫 : ℝ) - 1
    rw [hm, Nat.cast_sub (by omega : 1 ≤ 𝔫), Nat.cast_one]
  have hK_lb : (t : ℝ) ^ 4 / 2 ≤ ((decayingRectParams 𝔫).K : ℝ) := by
    rw [hK_eq]
    have h16r : (16 : ℝ) ≤ (𝔫 : ℝ) := by exact_mod_cast h𝔫16
    have ht4 := sqrt_sqrt_pow_four_le 𝔫
    linarith
  have hnum_lb : (t : ℝ) ^ 2 / 2 ≤
      (excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫)) ^ 2 *
        ((decayingRectParams 𝔫).K : ℝ) := by
    calc
      (t : ℝ) ^ 2 / 2 = (1 / (t : ℝ) ^ 2) * ((t : ℝ) ^ 4 / 2) := by
        field_simp [ht_pos.ne']
      _ ≤ (excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫)) ^ 2 *
            ((decayingRectParams 𝔫).K : ℝ) :=
        mul_le_mul heps2_lb hK_lb (by positivity) (sq_nonneg _)
  have hdiv_lb : (t : ℝ) / 8 ≤
      (excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫)) ^ 2 *
        ((decayingRectParams 𝔫).K : ℝ) / Real.log (𝔫 : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    calc
      (t : ℝ) / 8 * Real.log (𝔫 : ℝ) ≤ (t : ℝ) / 8 * (4 * (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ub (by positivity)
      _ = (t : ℝ) ^ 2 / 2 := by ring
      _ ≤ (excessCorrelation (decayingRectParams 𝔫) (decayingQSeq 𝔫)) ^ 2 *
            ((decayingRectParams 𝔫).K : ℝ) := hnum_lb
  linarith

/-- **Unequal-size vanishing-density non-vacuity**: the unequal-size correlated Erdős–Rényi
sequence with `m(𝔫) = max 1 (𝔫 - 1)`, `n(𝔫) = max 1 𝔫`, `K(𝔫) = max 1 (𝔫 - 1)`,
`p = q(𝔫) = 1 / (Nat.sqrt (Nat.sqrt 𝔫) + 4)`, and `ρ = 1` satisfies `ConsistencyAssumptions`,
is realized by `(seqGraphG θ, seqGraphH θ)` under `correlatedBernoulliSeqMeasure θ`, and has
vanishing density lower bound `q(𝔫) → 0`. -/
theorem exists_consistencyAssumptions_decaying_q :
    ∃ (θ : ℕ → CorrelatedBernoulliParams) (hA : ConsistencyAssumptions θ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P_meas : Measure Ω) (_ : IsProbabilityMeasure P_meas)
      (G : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).m))
      (H : ∀ 𝔫, Ω → SimpleGraph (Fin (θ 𝔫).n)),
      (∀ 𝔫, 1 ≤ 𝔫 → IsCorrelatedBernoulliGraphs P_meas (θ 𝔫) (G 𝔫) (H 𝔫)) ∧
      Tendsto hA.q atTop (nhds 0) ∧
      (∀ 𝔫, 2 ≤ 𝔫 → (θ 𝔫).m = 𝔫 - 1 ∧ (θ 𝔫).n = 𝔫 ∧ (θ 𝔫).K = 𝔫 - 1) := by
  let hA : ConsistencyAssumptions decayingRectParams :=
    { max_eq := fun 𝔫 h1 ↦ by
        change max (max 1 (𝔫 - 1)) (max 1 𝔫) = 𝔫
        omega
      q := decayingQSeq
      q_pos := fun 𝔫 _ ↦ decayingQSeq_pos 𝔫
      q_lt_half := fun 𝔫 _ ↦ decayingQSeq_lt_half 𝔫
      p_bounds := fun 𝔫 _ _ _ _ _ ↦ by
        change decayingQSeq 𝔫 ∈ Set.Icc (decayingQSeq 𝔫) (1 - decayingQSeq 𝔫)
        exact ⟨le_rfl, by linarith [decayingQSeq_lt_half 𝔫]⟩
      ρ_gt := fun 𝔫 _ _ _ _ _ ↦ by
        change (1 - 2 * decayingQSeq 𝔫) ^ 2 < (1 : ℝ)
        have hq0 := decayingQSeq_pos 𝔫
        have hqh := decayingQSeq_lt_half 𝔫
        nlinarith
      snr_tendsto := decayingRectParams_snr_tendsto }
  refine ⟨decayingRectParams, hA, CorrelatedBernoulliSeqOmega decayingRectParams, inferInstance,
    correlatedBernoulliSeqMeasure decayingRectParams, inferInstance,
    seqGraphG decayingRectParams, seqGraphH decayingRectParams,
    fun 𝔫 _ ↦ isCorrelatedBernoulliGraphs_seqGraph decayingRectParams 𝔫,
    decayingQSeq_tendsto, fun 𝔫 h2 ↦ ?_⟩
  change max 1 (𝔫 - 1) = 𝔫 - 1 ∧ max 1 𝔫 = 𝔫 ∧ max 1 (𝔫 - 1) = 𝔫 - 1
  omega

end ErdosRenyiAndNonVacuity

end Papers.arxiv_2306_04016
