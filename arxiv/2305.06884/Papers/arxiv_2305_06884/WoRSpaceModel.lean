module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar, Ziyu Xu, Zachary C. Lipton, Pierre J. Liang, and Aaditya Ramdas,
"Risk-limiting Financial Audits via Weighted Sampling without Replacement", arXiv:2305.06884 (v1),
https://arxiv.org/abs/2305.06884. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2305_06884.SequentialWoR

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FinCases

/-!
# Canonical Finite-Population Adaptive WoR Probability Space

This module constructs the canonical finite-population adaptive sampling-without-replacement (WoR)
probability space instantiating `IsSequentialWoRSampling` from `SequentialWoR` for arbitrary
adaptive remaining-set sampling rules and for `prop-M` sampling on `benchmarkAuditPop3`:

- `WoRSpace N`: injective orderings `{ω : Fin N → Fin N // Function.Injective ω}`.
- `worSpaceIndex`, `worSpacePrefix`, `worSpaceFiltration`: sampled transaction sequence,
  prefix vectors, and natural prefix filtration (`ℱ_0 = ⊥`, `ℱ_t = σ(I_1, ..., I_{min t N})`).
- `IsAdaptiveWoRRule`, `worSpaceWeight`, `worSpacePMF`, `worSpaceMeasure`: exact product law
  for any history-dependent sampling rule `nextDist`, proved to sum to `1` by backward
  induction (`sum_worSpaceWeight_eq_one`) and to satisfy `IsSequentialWoRSampling`
  (`isSequentialWoRSampling_worSpaceMeasure`).
- `propMAdaptiveRule`, `benchmarkPropMMeasure`: concrete adaptive `prop-M` instantiation on
  `benchmarkAuditPop3` (`N = 3`).

## Main declarations

- `Papers.arxiv_2305_06884.WoRSpace`, `Papers.arxiv_2305_06884.worSpaceIndex`,
  `Papers.arxiv_2305_06884.worSpaceFiltration`, `Papers.arxiv_2305_06884.IsAdaptiveWoRRule`,
  `Papers.arxiv_2305_06884.worSpaceStrategy`, `Papers.arxiv_2305_06884.worSpaceMeasure`,
  `Papers.arxiv_2305_06884.isSequentialWoRSampling_worSpaceMeasure`,
  `Papers.arxiv_2305_06884.remainingIndices_worSpaceIndex_succ_N_eq_empty`,
  `Papers.arxiv_2305_06884.propMAdaptiveRule`,
  `Papers.arxiv_2305_06884.benchmarkPropMMeasure`.

## Source correspondence

From `tex/main_arxiv.tex`:

- `\label{def:sampling-strategy}` (Section 2, lines 219–225) & `\propM` (Section 3,
  lines 333–339): concrete probability-space realization of adaptive WoR sampling.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_06884

noncomputable section

/-- The canonical finite outcome space of `N` transaction indices sampled without replacement,
modeled as injective maps `ω : Fin N → Fin N`. -/
abbrev WoRSpace (N : ℕ) :=
  {ω : Fin N → Fin N // Function.Injective ω}

/-- The `t`-th sampled transaction index (`1 ≤ t ≤ N`) on `WoRSpace N`. -/
def worSpaceIndex (N : ℕ) [NeZero N] (t : ℕ) (ω : WoRSpace N) : Fin N :=
  if h : 1 ≤ t ∧ t ≤ N then ω.1 ⟨t - 1, by omega⟩ else ⟨0, NeZero.pos N⟩

/-- Definitional equality for `worSpaceIndex`. -/
@[grind =]
lemma worSpaceIndex_def (N : ℕ) [NeZero N] (t : ℕ) (ω : WoRSpace N) :
    worSpaceIndex N t ω =
      if h : 1 ≤ t ∧ t ≤ N then ω.1 ⟨t - 1, by omega⟩ else ⟨0, NeZero.pos N⟩ :=
  rfl

@[simp, grind =]
lemma worSpaceIndex_of_mem {N : ℕ} [NeZero N] {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N)
    (ω : WoRSpace N) :
    worSpaceIndex N t ω = ω.1 ⟨t - 1, by omega⟩ := by
  simp [worSpaceIndex, ht1, htN]

/-- Prefix vector `(I_1(ω), ..., I_k(ω)) : Fin k → Fin N` of the first `k` sampled indices. -/
def worSpacePrefix (N : ℕ) [NeZero N] (k : ℕ) (ω : WoRSpace N) : Fin k → Fin N :=
  fun j ↦ worSpaceIndex N (j.1 + 1) ω

/-- Definitional equality for `worSpacePrefix`. -/
@[grind =]
lemma worSpacePrefix_def (N : ℕ) [NeZero N] (k : ℕ) (ω : WoRSpace N) :
    worSpacePrefix N k ω = fun j ↦ worSpaceIndex N (j.1 + 1) ω :=
  rfl

/-- All sampled indices `worSpaceIndex N t ω` (`1 ≤ t ≤ N`) on `WoRSpace N` are pairwise
distinct for every outcome `ω`. -/
theorem worSpaceIndex_pairwise_ne {N : ℕ} [NeZero N] (ω : WoRSpace N)
    {j₁ j₂ : ℕ} (hj₁ : j₁ ∈ Finset.Icc 1 N) (hj₂ : j₂ ∈ Finset.Icc 1 N) (hne : j₁ ≠ j₂) :
    worSpaceIndex N j₁ ω ≠ worSpaceIndex N j₂ ω := by
  have h1 := Finset.mem_Icc.mp hj₁
  have h2 := Finset.mem_Icc.mp hj₂
  rw [worSpaceIndex_of_mem h1.1 h1.2, worSpaceIndex_of_mem h2.1 h2.2]
  intro heq
  have hfin := ω.2 heq
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  omega

/-- At step `t = N + 1`, all `N` indices have been audited on `WoRSpace N`:
`remainingIndices (worSpaceIndex N) (N + 1) ω = ∅` for every `ω`. -/
theorem remainingIndices_worSpaceIndex_succ_N_eq_empty {N : ℕ} [NeZero N] (ω : WoRSpace N) :
    remainingIndices (worSpaceIndex N) (N + 1) ω = ∅ := by
  rw [remainingIndices_def, Finset.sdiff_eq_empty_iff_subset]
  intro i _
  have hsurj : Function.Surjective ω.1 := (Finite.injective_iff_bijective.mp ω.2).2
  obtain ⟨j, rfl⟩ := hsurj i
  refine Finset.mem_image.mpr ⟨j.1 + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [worSpaceIndex_of_mem (by omega) (by omega)]
  simp

/-- The natural prefix filtration `ℱ_t = σ(I_1, ..., I_{min t N})` on `WoRSpace N`. -/
def worSpaceFiltration (N : ℕ) [NeZero N] :
    Filtration ℕ (inferInstance : MeasurableSpace (WoRSpace N)) where
  seq t := MeasurableSpace.comap (fun ω ↦ worSpacePrefix N (min t N) ω) inferInstance
  mono' s t hst := by
    change MeasurableSpace.comap (fun ω ↦ worSpacePrefix N (min s N) ω) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ worSpacePrefix N (min t N) ω) inferInstance
    have hcomp : (fun ω ↦ worSpacePrefix N (min s N) ω) =
        (fun (p : Fin (min t N) → Fin N) (j : Fin (min s N)) ↦
          p ⟨j.1, Nat.lt_of_lt_of_le j.2 (min_le_min_right N hst)⟩) ∘
          (fun ω ↦ worSpacePrefix N (min t N) ω) := by
      ext ω j
      simp [worSpacePrefix_def]
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
  le' t := by
    refine (measurable_pi_iff.mpr fun j ↦ ?_).comap_le
    have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ N := ⟨Nat.succ_pos _, (j.2).trans_le (min_le_right t N)⟩
    have heq : (fun ω : WoRSpace N ↦ worSpacePrefix N (min t N) ω j) =
        fun ω ↦ ω.1 ⟨j.1, by omega⟩ := funext fun ω ↦ by
      simp [worSpacePrefix_def, worSpaceIndex_of_mem hj.1 hj.2]
    rw [heq]
    exact (measurable_pi_apply _).comp measurable_subtype_coe

/-- An adaptive remaining-set sampling rule on `Fin N`: for every `k < N` and every injective
prefix `p : Fin k → Fin N`, `nextDist k p` is a probability distribution supported on
`Finset.univ \ Finset.univ.image p`. -/
def IsAdaptiveWoRRule (N : ℕ) (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) : Prop :=
  ∀ k, k < N → ∀ p : Fin k → Fin N, Function.Injective p →
    IsRemainingDist (Finset.univ \ Finset.univ.image p) (nextDist k p)

/-- Step-`t` sampling strategy on `WoRSpace N` induced by an adaptive rule `nextDist`. -/
def worSpaceStrategy (N : ℕ) [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) (t : ℕ) (ω : WoRSpace N) : Fin N → ℝ :=
  nextDist (t - 1) (worSpacePrefix N (t - 1) ω)

/-- Product path probability weight on `WoRSpace N` induced by `nextDist`. -/
def worSpaceWeight {N : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) (ω : WoRSpace N) : ℝ :=
  ∏ k : Fin N, nextDist k.1 (worSpacePrefix N k.1 ω) (ω.1 k)

private def worPrefixProdVal {N : ℕ} (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ)
    (m : ℕ) (p : Fin m → Fin N) : ℝ :=
  ∏ j : Fin m, nextDist j.1 (fun l : Fin j.1 ↦ p ⟨l.1, l.2.trans j.2⟩) (p j)

private def worPrefixProd {N : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) (m : ℕ) (ω : WoRSpace N) : ℝ :=
  ∏ j ∈ Finset.Ico 0 m, nextDist j (worSpacePrefix N j ω) (worSpaceIndex N (j + 1) ω)

private def worTailProd {N : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) (m : ℕ) (ω : WoRSpace N) : ℝ :=
  ∏ k ∈ Finset.Ico m N, nextDist k (worSpacePrefix N k ω) (worSpaceIndex N (k + 1) ω)

private lemma worSpaceWeight_eq_prefix_mul_tail {N : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) {m : ℕ} (hm : m ≤ N) (ω : WoRSpace N) :
    worSpaceWeight nextDist ω = worPrefixProd nextDist m ω * worTailProd nextDist m ω := by
  have hIco : worPrefixProd nextDist m ω * worTailProd nextDist m ω =
      ∏ k ∈ Finset.Ico 0 N, nextDist k (worSpacePrefix N k ω) (worSpaceIndex N (k + 1) ω) :=
    Finset.prod_Ico_consecutive _ (Nat.zero_le m) hm
  rw [hIco, Nat.Ico_zero_eq_range, worSpaceWeight, ← Fin.prod_univ_eq_prod_range
    (fun k ↦ nextDist k (worSpacePrefix N k ω) (worSpaceIndex N (k + 1) ω)) N]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [worSpaceIndex_of_mem (Nat.succ_pos k.1) k.2]
  simp

private lemma worPrefixProd_eq_val {N m : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ)
    {p : Fin m → Fin N} {ω : WoRSpace N} (hp : worSpacePrefix N m ω = p) :
    worPrefixProd nextDist m ω = worPrefixProdVal nextDist m p := by
  rw [worPrefixProd, worPrefixProdVal, Nat.Ico_zero_eq_range,
    ← Fin.prod_univ_eq_prod_range
      (fun j ↦ nextDist j (worSpacePrefix N j ω) (worSpaceIndex N (j + 1) ω)) m]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : worSpacePrefix N j.1 ω = fun l : Fin j.1 ↦ p ⟨l.1, l.2.trans j.2⟩ := by
    ext l
    exact congrArg Fin.val (congrFun hp ⟨l.1, l.2.trans j.2⟩)
  have h2 : worSpaceIndex N (j.1 + 1) ω = p j := congrFun hp j
  rw [h1, h2]

private def extendPrefix {N m : ℕ} (p : Fin m → Fin N) (x : Fin N) : Fin (m + 1) → Fin N :=
  fun j ↦ if hj : j.1 < m then p ⟨j.1, hj⟩ else x

private lemma injective_extendPrefix {N m : ℕ} {p : Fin m → Fin N} (hp : Function.Injective p)
    {x : Fin N} (hx : x ∈ Finset.univ \ Finset.univ.image p) :
    Function.Injective (extendPrefix p x) := by
  intro j₁ j₂ heq
  rw [Finset.mem_sdiff, Finset.mem_image] at hx
  have hx_not : ∀ a, p a ≠ x := fun a h ↦ hx.2 ⟨a, Finset.mem_univ _, h⟩
  by_cases h1 : j₁.1 < m <;> by_cases h2 : j₂.1 < m
  · simp only [extendPrefix, h1, ↓reduceDIte, h2] at heq
    have hfin := hp heq
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    ext
    exact hval
  · simp only [extendPrefix, h1, ↓reduceDIte, h2] at heq
    exact absurd heq (hx_not ⟨j₁.1, h1⟩)
  · simp only [extendPrefix, h1, ↓reduceDIte, h2] at heq
    exact absurd heq.symm (hx_not ⟨j₂.1, h2⟩)
  · ext
    omega

private lemma worSpacePrefix_succ_eq_extendPrefix_iff {N m : ℕ} [NeZero N] (_hm : m < N)
    (p : Fin m → Fin N) (x : Fin N) (ω : WoRSpace N) :
    worSpacePrefix N (m + 1) ω = extendPrefix p x ↔
      worSpacePrefix N m ω = p ∧ worSpaceIndex N (m + 1) ω = x := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext j
      have hj := congrFun h ⟨j.1, j.2.trans (Nat.lt_succ_self m)⟩
      rw [worSpacePrefix_def] at hj ⊢
      simpa [extendPrefix, j.2] using hj
    · have hm_eq := congrFun h ⟨m, Nat.lt_succ_self m⟩
      rw [worSpacePrefix_def] at hm_eq
      simpa [extendPrefix] using hm_eq
  · rintro ⟨hp, hx⟩
    funext j
    by_cases hj : j.1 < m
    · have hjp := congrFun hp ⟨j.1, hj⟩
      rw [worSpacePrefix_def] at hjp ⊢
      simpa [extendPrefix, hj] using hjp
    · have hjm : j.1 = m := by omega
      have hidx : worSpaceIndex N (j.1 + 1) ω = worSpaceIndex N (m + 1) ω := by rw [hjm]
      rw [worSpacePrefix_def]
      simpa [extendPrefix, hj, hidx] using hx

private lemma worSpacePrefix_injective {N m : ℕ} [NeZero N] (hm : m ≤ N) (ω : WoRSpace N) :
    Function.Injective (worSpacePrefix N m ω) := by
  intro j₁ j₂ heq
  have heq' : worSpaceIndex N (j₁.1 + 1) ω = worSpaceIndex N (j₂.1 + 1) ω := heq
  rw [worSpaceIndex_of_mem (Nat.succ_pos _) (j₁.2.trans_le hm),
    worSpaceIndex_of_mem (Nat.succ_pos _) (j₂.2.trans_le hm)] at heq'
  have hfin := ω.2 heq'
  have hval := congrArg Fin.val hfin
  dsimp only at hval
  ext
  omega

private lemma sum_extensions_tailProd_eq_one {N : ℕ} [NeZero N]
    {nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ} (hrule : IsAdaptiveWoRRule N nextDist) :
    ∀ (d m : ℕ) (_hmd : m + d = N) (p : Fin m → Fin N), Function.Injective p →
      ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N m ω = p),
        worTailProd nextDist m ω = 1 := by
  intro d
  induction d with
  | zero =>
    intro m hmd p hp
    have hmN : m = N := by omega
    subst m
    have hfilt : Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N N ω = p) =
        {⟨p, hp⟩} := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hpre
        ext j
        have hj := congrFun hpre j
        rw [worSpacePrefix_def] at hj
        dsimp only at hj
        rw [worSpaceIndex_of_mem (Nat.succ_pos _) j.2] at hj
        have hfin : ω.1 j = p j := by simpa using hj
        exact congrArg Fin.val hfin
      · rintro rfl
        funext j
        simp [worSpacePrefix_def]
    rw [hfilt, Finset.sum_singleton, worTailProd]
    simp
  | succ d ih =>
    intro m hmd p hp
    have hm : m < N := by omega
    let rem : Finset (Fin N) := Finset.univ \ Finset.univ.image p
    have hfilt_eq : Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N m ω = p) =
        rem.biUnion (fun x ↦
          Finset.univ.filter
            (fun ω : WoRSpace N ↦ worSpacePrefix N (m + 1) ω = extendPrefix p x)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        worSpacePrefix_succ_eq_extendPrefix_iff hm p]
      constructor
      · intro hpre
        refine ⟨worSpaceIndex N (m + 1) ω, ?_, hpre, rfl⟩
        rw [Finset.mem_sdiff, Finset.mem_image]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨j, _, hj⟩
        have hjp : worSpaceIndex N (j.1 + 1) ω = p j := congrFun hpre j
        rw [worSpaceIndex_of_mem (Nat.succ_pos _) (j.2.trans hm)] at hjp
        rw [← hjp, worSpaceIndex_of_mem (Nat.succ_pos _) hm] at hj
        have hlt : j.1 < m := j.2
        have hfin := ω.2 hj
        have hval := congrArg Fin.val hfin
        dsimp only at hval
        omega
      · rintro ⟨_, _, hpre, _⟩
        exact hpre
    have hdisj : Set.PairwiseDisjoint (rem : Set (Fin N)) (fun x ↦
        Finset.univ.filter
          (fun ω : WoRSpace N ↦ worSpacePrefix N (m + 1) ω = extendPrefix p x)) := by
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω hx hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        worSpacePrefix_succ_eq_extendPrefix_iff hm p] at hx hy
      exact hxy (hx.2.symm.trans hy.2)
    rw [hfilt_eq, Finset.sum_biUnion hdisj]
    calc ∑ x ∈ rem, ∑ ω ∈ Finset.univ.filter
            (fun ω : WoRSpace N ↦ worSpacePrefix N (m + 1) ω = extendPrefix p x),
            worTailProd nextDist m ω
        = ∑ x ∈ rem, ∑ ω ∈ Finset.univ.filter
            (fun ω : WoRSpace N ↦ worSpacePrefix N (m + 1) ω = extendPrefix p x),
            nextDist m p x * worTailProd nextDist (m + 1) ω := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ω hω ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            worSpacePrefix_succ_eq_extendPrefix_iff hm p] at hω
          rw [worTailProd, ← Finset.insert_Ico_add_one_left_eq_Ico hm,
            Finset.prod_insert (by simp), hω.1, hω.2]
          rfl
      _ = ∑ x ∈ rem, nextDist m p x * 1 := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [← Finset.mul_sum, ih (m + 1) (by omega) (extendPrefix p x)
            (injective_extendPrefix hp hx)]
      _ = 1 := by
          simp only [mul_one]
          exact (hrule m hm p hp).sum_eq_one

/-- On `WoRSpace N`, the weights `worSpaceWeight nextDist ω` are nonnegative and sum to `1`. -/
theorem sum_worSpaceWeight_eq_one {N : ℕ} [NeZero N]
    {nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ} (hrule : IsAdaptiveWoRRule N nextDist) :
    (∀ ω : WoRSpace N, 0 ≤ worSpaceWeight nextDist ω) ∧
      ∑ ω : WoRSpace N, worSpaceWeight nextDist ω = 1 := by
  refine ⟨fun ω ↦ Finset.prod_nonneg fun k _ ↦ ?_, ?_⟩
  · exact (hrule k.1 k.2 (worSpacePrefix N k.1 ω)
      (worSpacePrefix_injective k.2.le ω)).nonneg (ω.1 k)
  · have heq : Finset.univ = Finset.univ.filter
        (fun ω : WoRSpace N ↦ worSpacePrefix N 0 ω = Fin.elim0) := by
      ext ω
      simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
      funext j
      exact j.elim0
    have hsum := sum_extensions_tailProd_eq_one hrule N 0 (Nat.zero_add N) Fin.elim0
      (fun j ↦ j.elim0)
    rw [← heq] at hsum
    simpa [worSpaceWeight_eq_prefix_mul_tail nextDist (Nat.zero_le N), worPrefixProd] using hsum

/-- The `PMF` on `WoRSpace N` induced by an adaptive rule `nextDist`. -/
def worSpacePMF {N : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) (hrule : IsAdaptiveWoRRule N nextDist) :
    PMF (WoRSpace N) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (worSpaceWeight nextDist ω)) (by
    obtain ⟨hnn, hsum⟩ := sum_worSpaceWeight_eq_one hrule
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hnn ω), hsum, ENNReal.ofReal_one])

/-- The probability measure on `WoRSpace N` induced by an adaptive rule `nextDist`. -/
def worSpaceMeasure {N : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) (hrule : IsAdaptiveWoRRule N nextDist) :
    Measure (WoRSpace N) :=
  (worSpacePMF nextDist hrule).toMeasure

instance instIsProbabilityMeasure_worSpaceMeasure {N : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) (hrule : IsAdaptiveWoRRule N nextDist) :
    IsProbabilityMeasure (worSpaceMeasure nextDist hrule) :=
  PMF.toMeasure.isProbabilityMeasure _

private lemma worPrefixProdVal_extendPrefix {N k : ℕ}
    (nextDist : (j : ℕ) → (Fin j → Fin N) → Fin N → ℝ)
    (p : Fin k → Fin N) (x : Fin N) :
    worPrefixProdVal nextDist (k + 1) (extendPrefix p x) =
      worPrefixProdVal nextDist k p * nextDist k p x := by
  rw [worPrefixProdVal, Fin.prod_univ_castSucc, worPrefixProdVal]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : (fun l : Fin j.1 ↦
        extendPrefix p x ⟨l.1, l.2.trans (Nat.lt_trans j.2 (Nat.lt_succ_self k))⟩) =
        fun l : Fin j.1 ↦ p ⟨l.1, l.2.trans j.2⟩ := by
      ext l
      simp [extendPrefix, l.2.trans j.2]
    have h2 : extendPrefix p x j.castSucc = p j := by simp [extendPrefix, j.2]
    dsimp only [Fin.val_castSucc]
    rw [h1, h2]
  · have hlast : (fun l : Fin k ↦ extendPrefix p x ⟨l.1, l.2.trans (Nat.lt_succ_self k)⟩) = p := by
      ext l
      simp [extendPrefix, l.2]
    have hlast_x : extendPrefix p x (Fin.last k) = x := by simp [extendPrefix]
    dsimp only [Fin.val_last]
    rw [hlast, hlast_x]

private lemma sum_fiber_prefix_eq {N k : ℕ} [NeZero N]
    {nextDist : (j : ℕ) → (Fin j → Fin N) → Fin N → ℝ} (hrule : IsAdaptiveWoRRule N nextDist)
    (hk : k ≤ N) (p : Fin k → Fin N) (hp : Function.Injective p) :
    ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N k ω = p),
        worSpaceWeight nextDist ω = worPrefixProdVal nextDist k p := by
  calc ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N k ω = p),
          worSpaceWeight nextDist ω
      = ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N k ω = p),
          worPrefixProdVal nextDist k p * worTailProd nextDist k ω := by
        refine Finset.sum_congr rfl fun ω hω ↦ ?_
        rw [worSpaceWeight_eq_prefix_mul_tail nextDist hk,
          worPrefixProd_eq_val nextDist (Finset.mem_filter.mp hω).2]
    _ = worPrefixProdVal nextDist k p := by
        rw [← Finset.mul_sum, sum_extensions_tailProd_eq_one hrule (N - k) k (by omega) p hp,
          mul_one]

private lemma sum_fiber_prefix_idx_weight {N k : ℕ} [NeZero N]
    {nextDist : (j : ℕ) → (Fin j → Fin N) → Fin N → ℝ} (hrule : IsAdaptiveWoRRule N nextDist)
    (hk : k < N) (p : Fin k → Fin N) (hp : Function.Injective p) (x : Fin N) :
    ∑ ω ∈ Finset.univ.filter
        (fun ω : WoRSpace N ↦ worSpacePrefix N k ω = p ∧ worSpaceIndex N (k + 1) ω = x),
        worSpaceWeight nextDist ω =
      (∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N k ω = p),
        worSpaceWeight nextDist ω) * nextDist k p x := by
  rw [sum_fiber_prefix_eq hrule hk.le p hp]
  by_cases hx : x ∈ Finset.univ \ Finset.univ.image p
  · have hfilt : Finset.univ.filter
        (fun ω : WoRSpace N ↦ worSpacePrefix N k ω = p ∧ worSpaceIndex N (k + 1) ω = x) =
        Finset.univ.filter
          (fun ω : WoRSpace N ↦ worSpacePrefix N (k + 1) ω = extendPrefix p x) := by
      ext ω
      simp [worSpacePrefix_succ_eq_extendPrefix_iff hk p x ω]
    rw [hfilt, sum_fiber_prefix_eq hrule (Nat.succ_le_of_lt hk) (extendPrefix p x)
      (injective_extendPrefix hp hx), worPrefixProdVal_extendPrefix]
  · have hzero : Finset.univ.filter
        (fun ω : WoRSpace N ↦ worSpacePrefix N k ω = p ∧ worSpaceIndex N (k + 1) ω = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro ω _ ⟨hpre, hidx⟩
      apply hx
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
      obtain ⟨j, _, hj⟩ := hmem
      have hjp : worSpaceIndex N (j.1 + 1) ω = p j := congrFun hpre j
      rw [worSpaceIndex_of_mem (Nat.succ_pos _) (j.2.trans hk)] at hjp
      rw [← hjp, ← hidx, worSpaceIndex_of_mem (Nat.succ_pos _) hk] at hj
      have hlt : j.1 < k := j.2
      have hfin := ω.2 hj
      have hval := congrArg Fin.val hfin
      dsimp only at hval
      omega
    have hq0 : nextDist k p x = 0 := (hrule k hk p hp).eq_zero_of_notMem hx
    simp [hzero, hq0]

/-- **Main instantiation theorem**: on `(WoRSpace N, worSpaceFiltration N, worSpaceMeasure)`,
the coordinate sequence `worSpaceIndex N` and adaptive strategy `worSpaceStrategy N nextDist`
satisfy `IsSequentialWoRSampling`. -/
theorem isSequentialWoRSampling_worSpaceMeasure {N : ℕ} [NeZero N]
    (nextDist : (k : ℕ) → (Fin k → Fin N) → Fin N → ℝ) (hrule : IsAdaptiveWoRRule N nextDist) :
    IsSequentialWoRSampling (worSpaceFiltration N) (worSpaceMeasure nextDist hrule)
      (worSpaceIndex N) (worSpaceStrategy N nextDist) := by
  classical
  intro t ht
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
  have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
  have hk_lt : t - 1 < N := by omega
  have hI_meas : Measurable[worSpaceFiltration N t] (worSpaceIndex N t) := by
    have heq : worSpaceIndex N t =
        (fun p : Fin (min t N) → Fin N ↦ p ⟨t - 1, by omega⟩) ∘
          (fun ω ↦ worSpacePrefix N (min t N) ω) := by
      ext ω
      simp [worSpacePrefix_def, show t - 1 + 1 = t by omega]
    rw [heq]
    exact (measurable_of_finite _).comp (Measurable.of_comap_le le_rfl)
  have hq_meas (i : Fin N) :
      StronglyMeasurable[worSpaceFiltration N (t - 1)]
        (fun ω ↦ worSpaceStrategy N nextDist t ω i) := by
    have hmin : min (t - 1) N = t - 1 := min_eq_left ((Nat.sub_le t 1).trans htN)
    have heq : (fun ω ↦ worSpaceStrategy N nextDist t ω i) =
        (fun p : Fin (min (t - 1) N) → Fin N ↦
          nextDist (t - 1) (fun j : Fin (t - 1) ↦ p ⟨j.1, lt_of_lt_of_eq j.2 hmin.symm⟩) i) ∘
          (fun ω ↦ worSpacePrefix N (min (t - 1) N) ω) := by
      funext ω
      simp only [Function.comp_apply, worSpaceStrategy]
      have hpre : worSpacePrefix N (t - 1) ω =
          fun j : Fin (t - 1) ↦
            worSpacePrefix N (min (t - 1) N) ω ⟨j.1, lt_of_lt_of_eq j.2 hmin.symm⟩ := by
        funext j
        simp [worSpacePrefix_def]
      rw [hpre]
    rw [heq]
    exact ((measurable_of_finite _).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hrem_dist (ω : WoRSpace N) :
      IsRemainingDist (remainingIndices (worSpaceIndex N) t ω)
        (worSpaceStrategy N nextDist t ω) := by
    have himg : remainingIndices (worSpaceIndex N) t ω =
        Finset.univ \ Finset.univ.image (worSpacePrefix N (t - 1) ω) := by
      rw [remainingIndices_def]
      congr 1
      ext x
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_univ, true_and, worSpacePrefix_def]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j - 1, by omega⟩, by simp [show j - 1 + 1 = j by omega]⟩
      · rintro ⟨j, rfl⟩
        exact ⟨j.1 + 1, ⟨Nat.succ_pos _, by omega⟩, rfl⟩
    rw [himg, worSpaceStrategy]
    exact hrule (t - 1) hk_lt _ (worSpacePrefix_injective ((Nat.sub_le t 1).trans htN) ω)
  refine ⟨hI_meas, hq_meas, hrem_dist, fun i ↦ ?_⟩
  let P := worSpaceMeasure nextDist hrule
  let indI : WoRSpace N → ℝ := {ω | worSpaceIndex N t ω = i}.indicator (fun _ ↦ 1)
  have hindI_int : Integrable indI P := Integrable.of_finite
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((worSpaceFiltration N).le (t - 1)) hindI_int
    (fun _ _ _ ↦ Integrable.of_finite.integrableOn) (fun s hs _ ↦ ?_)
    (hq_meas i).aestronglyMeasurable).symm
  have hmin : min (t - 1) N = t - 1 := min_eq_left ((Nat.sub_le t 1).trans htN)
  have hs_comap := hs
  obtain ⟨V, _, hV⟩ := hs_comap
  let U : Set (Fin (t - 1) → Fin N) :=
    {p | (fun j : Fin (min (t - 1) N) ↦ p ⟨j.1, by omega⟩) ∈ V}
  have hU : worSpacePrefix N (t - 1) ⁻¹' U = s := by
    rw [← hV]
    ext ω
    simp [U, worSpacePrefix_def]
  have hint_eval (φ : WoRSpace N → ℝ) :
      ∫ ω in s, φ ω ∂P =
        ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω ∈ U),
          worSpaceWeight nextDist ω * φ ω := by
    rw [← integral_indicator ((worSpaceFiltration N).le (t - 1) _ hs)]
    simp only [P, worSpaceMeasure, PMF.integral_eq_sum]
    have hnn := (sum_worSpaceWeight_eq_one hrule).1
    have hpmf (ω : WoRSpace N) :
        (worSpacePMF nextDist hrule ω).toReal = worSpaceWeight nextDist ω := by
      simp [worSpacePMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn ω)]
    simp_rw [hpmf, smul_eq_mul, ← hU]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : worSpacePrefix N (t - 1) ω ∈ U
    · simp [hω]
    · simp [hω]
  let P_set : Finset (Fin (t - 1) → Fin N) :=
    Finset.univ.filter (fun p ↦ p ∈ U ∧ Function.Injective p)
  have hfib_sum (φ : WoRSpace N → ℝ) :
      ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω ∈ U),
          worSpaceWeight nextDist ω * φ ω =
        ∑ p ∈ P_set, ∑ ω ∈ Finset.univ.filter
            (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω = p),
            worSpaceWeight nextDist ω * φ ω := by
    have hpart : Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω ∈ U) =
        P_set.biUnion (fun p ↦
          Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω = p)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, P_set]
      exact ⟨fun hω ↦ ⟨worSpacePrefix N (t - 1) ω, ⟨hω, worSpacePrefix_injective
        ((Nat.sub_le t 1).trans htN) ω⟩, rfl⟩, fun ⟨_, hpU, hpre⟩ ↦ hpre ▸ hpU.1⟩
    have hdisj : Set.PairwiseDisjoint (P_set : Set (Fin (t - 1) → Fin N)) (fun p ↦
        Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω = p)) := by
      intro p₁ _ p₂ _ hp
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hp (h1.symm.trans h2)
    rw [hpart, Finset.sum_biUnion hdisj]
  rw [hint_eval (fun ω ↦ worSpaceStrategy N nextDist t ω i), hint_eval indI, hfib_sum, hfib_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_inj : Function.Injective p := (Finset.mem_filter.mp hp).2.2
  have hlhs : ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω = p),
        worSpaceWeight nextDist ω * worSpaceStrategy N nextDist t ω i =
      (∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω = p),
        worSpaceWeight nextDist ω) * nextDist (t - 1) p i := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω hω ↦ ?_
    rw [worSpaceStrategy, (Finset.mem_filter.mp hω).2]
  have hrhs : ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦ worSpacePrefix N (t - 1) ω = p),
        worSpaceWeight nextDist ω * indI ω =
      ∑ ω ∈ Finset.univ.filter (fun ω : WoRSpace N ↦
          worSpacePrefix N (t - 1) ω = p ∧ worSpaceIndex N t ω = i),
        worSpaceWeight nextDist ω := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hω : worSpaceIndex N t ω = i <;> simp [indI, hω]
  have htsucc : t - 1 + 1 = t := by omega
  have hstep := sum_fiber_prefix_idx_weight hrule hk_lt p hp_inj i
  rw [htsucc] at hstep
  rw [hlhs, hrhs]
  exact hstep.symm

/-- Adaptive `prop-M` sampling rule on `Fin N`: at step `k` with history prefix `p`, draw from
the remaining set proportional to `pop.weight`. -/
def propMAdaptiveRule {N : ℕ} (pop : AuditPopulation N) (k : ℕ) (p : Fin k → Fin N) :
    Fin N → ℝ :=
  propMDist (Finset.univ \ Finset.univ.image p) pop.weight

/-- Whenever `1 ≤ N`, `propMAdaptiveRule pop` satisfies `IsAdaptiveWoRRule N`. -/
theorem isAdaptiveWoRRule_propMAdaptiveRule {N : ℕ} [NeZero N] (pop : AuditPopulation N) :
    IsAdaptiveWoRRule N (propMAdaptiveRule pop) := by
  intro k hk p _
  have hnonempty : (Finset.univ \ Finset.univ.image p).Nonempty := by
    have hcard : (Finset.univ.image p).card < (Finset.univ : Finset (Fin N)).card := by
      calc (Finset.univ.image p).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := Finset.card_fin k
        _ < N := hk
        _ = (Finset.univ : Finset (Fin N)).card := (Finset.card_fin N).symm
    obtain ⟨x, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨x, Finset.mem_sdiff.mpr hx⟩
  have hsum : 0 < ∑ j ∈ Finset.univ \ Finset.univ.image p, pop.weight j :=
    Finset.sum_pos (fun j _ ↦ txWeight_pos pop.m_pos j) hnonempty
  exact isRemainingDist_propMDist (txWeight_nonneg pop.m_pos) hsum

/-- Concrete `prop-M` probability measure on `WoRSpace 3` for the benchmark 3-transaction audit
population `benchmarkAuditPop3`. -/
def benchmarkPropMMeasure : Measure (WoRSpace 3) :=
  worSpaceMeasure (propMAdaptiveRule benchmarkAuditPop3)
    (isAdaptiveWoRRule_propMAdaptiveRule benchmarkAuditPop3)

/-- `benchmarkPropMMeasure` satisfies `IsSequentialWoRSampling` on `WoRSpace 3`. -/
theorem isSequentialWoRSampling_benchmarkPropMMeasure :
    IsSequentialWoRSampling (worSpaceFiltration 3) benchmarkPropMMeasure
      (worSpaceIndex 3) (worSpaceStrategy 3 (propMAdaptiveRule benchmarkAuditPop3)) :=
  isSequentialWoRSampling_worSpaceMeasure _ (isAdaptiveWoRRule_propMAdaptiveRule benchmarkAuditPop3)

end

end Papers.arxiv_2305_06884
