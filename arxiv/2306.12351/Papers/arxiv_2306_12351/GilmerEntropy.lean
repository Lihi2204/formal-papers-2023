module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Progress on the union-closed
   conjecture and offsprings in winter 2022-2023", arXiv:2306.12351v1,
   https://arxiv.org/abs/2306.12351. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Entropy
public import Papers.arxiv_2306_12351.UnionClosed
public import Papers.arxiv_2306_12351.BinaryEntropyBound

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Monad
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Gilmer's Entropy Theorem, the Chase–Lovett Constant-$\psi$ Bound, and Scandone's Perturbation

This module formalizes the core entropy inequalities and applications in Sections 2, 3, and 5 of
Stijn Cambie, *"Progress on the union-closed conjecture and offsprings in winter 2022-2023"*
(`arXiv:2306.12351v1`, `NAW.tex`, lines 114–270):

1. **Marginal element probabilities (`NAW.tex:135–140`)**:
   - `elementProb`, `elementProb_nonneg`, `elementProb_le_one`,
     `one_sub_elementProb_eq_sum_notMem`, and `elementProb_uniformOfFinset`.
2. **Prefix entropy chain rule and Chase–Lovett bivariate entropy bound
   (`NAW.tex:135–137, 201–204`)**:
   - `prefixSet`, `prefixFamily`, `prefixProb`, `prefixEntropy`, `prefixEntropy_zero`,
     `prefixEntropy_self`, `prefixEntropy_succ_sub`, `prefixProb_pmfUnion_eq_sum_filter`,
     `prefixEntropy_pmfUnion_succ_sub_ge`, `pmfEntropyBase_two_pmfUnion_ge_half_goldenRatio`, and
     `pmfEntropyBase_two_pmfUnion_self_ge_goldenRatio`.
3. **Theorem 2 (`\label{thm:Gilmer1}`, `NAW.tex:135–140`) and Section 3 Constant-$\psi$ Refinement
   (`NAW.tex:182–183, 201–204`)**:
   - `gilmer_entropy_bound` and `gilmer_entropy_bound_iid` ($H(A \cup B) \ge 1.26 H(A)$ when
     $\Pr[i \in A] \le 0.01$ for all $i \in [n]$).
   - `gilmer_card_pairwiseUnion_ge_rpow` ($|\mathcal{F} \cup \mathcal{F}| \ge |\mathcal{F}|^{1.26}$
     when every element has frequency at most $0.01 |\mathcal{F}|$).
   - `gilmer_exists_one_percent_abundant` (every union-closed family $\mathcal{F}$ on $[n]$ with
     $|\mathcal{F}| \ge 2$ has an element appearing in at least $0.01 |\mathcal{F}|$ sets).
   - `chase_lovett_entropy_bound`, `pmfEntropyBase_two_lt_pmfUnion_self_of_lt_gilmerThreshold`,
     and `exists_gilmerThreshold_abundant_of_isUnionClosed` (proving Conjecture 1 with $1/2$
     replaced by $\psi = \frac{3 - \sqrt{5}}{2}$).
4. **Section 5 Scandone perturbation $A^\delta$ (`NAW.tex:250–270`)**:
   - `scandonePMF`, `scandonePMF_apply_toReal`, `one_sub_mul_uniformOfFinset_le_scandonePMF`,
     `scandonePMF_apply_toReal_of_notMem`, `strict_concavity_pmfEntropyBase_two_scandonePMF`, and
     `exists_pos_scandonePMF_entropy_gt_of_not_isUnionClosed`
     ($H(A^\delta) > H(A) = \log_2 |\mathcal{F}|$ for all sufficiently small $\delta > 0$ whenever
     $\mathcal{F}$ is not union-closed).
-/

public section

namespace Papers.arxiv_2306_12351

open Finset InformationTheory PaperLib.Finset PaperLib.InformationTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Marginal Element Probabilities (`NAW.tex:135-140`) -/

section ElementProb

/-- Marginal probability $\Pr[i \in A] = \sum_{A \ni i} p(A)$ that a random subset $A \sim p$
of $\mathrm{Fin}\ n$ contains $i$ (`NAW.tex:136`). -/
noncomputable def elementProb {n : ℕ} (p : PMF (Finset (Fin n))) (i : Fin n) : ℝ :=
  ∑ A : Finset (Fin n) with i ∈ A, (p A).toReal

theorem elementProb_def {n : ℕ} (p : PMF (Finset (Fin n))) (i : Fin n) :
    elementProb p i = ∑ A : Finset (Fin n) with i ∈ A, (p A).toReal := by rfl

/-- Marginal element probability is nonnegative (`NAW.tex:136`). -/
theorem elementProb_nonneg {n : ℕ} (p : PMF (Finset (Fin n))) (i : Fin n) :
    0 ≤ elementProb p i :=
  sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Complementary probability $\Pr[i \notin A] = 1 - \Pr[i \in A] = \sum_{A \not\ni i} p(A)$
(`NAW.tex:136, 180`). -/
theorem one_sub_elementProb_eq_sum_notMem {n : ℕ} (p : PMF (Finset (Fin n))) (i : Fin n) :
    1 - elementProb p i = ∑ A : Finset (Fin n) with i ∉ A, (p A).toReal := by
  have hpart :=
    sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n))) (fun A ↦ i ∈ A)
      (fun A ↦ (p A).toReal)
  rw [p.sum_toReal_eq_one, ← elementProb_def] at hpart
  linarith

/-- Marginal element probability is at most $1$ (`NAW.tex:136`). -/
theorem elementProb_le_one {n : ℕ} (p : PMF (Finset (Fin n))) (i : Fin n) :
    elementProb p i ≤ 1 := by
  have hnn : 0 ≤ ∑ A : Finset (Fin n) with i ∉ A, (p A).toReal :=
    sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  linarith [one_sub_elementProb_eq_sum_notMem p i]

/-- Under uniform sampling from a nonempty family $\mathcal{F}$, $\Pr[i \in A]$ equals the relative
member frequency $\mathrm{memberFreq}(\mathcal{F}, i) / |\mathcal{F}|$ (`NAW.tex:139`). -/
theorem elementProb_uniformOfFinset {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.Nonempty) (i : Fin n) :
    elementProb (PaperLib.PMF.uniformOfFinset ℱ hℱ) i = (memberFreq ℱ i : ℝ) / (#ℱ : ℝ) := by
  rw [elementProb_def]
  have hsub : ℱ.filter (i ∈ ·) ⊆ univ.filter (i ∈ ·) :=
    filter_subset_filter (i ∈ ·) (subset_univ ℱ)
  rw [← sum_subset hsub]
  · have hcongr : ∀ A ∈ ℱ.filter (i ∈ ·),
        (PaperLib.PMF.uniformOfFinset ℱ hℱ A).toReal = (#ℱ : ℝ)⁻¹ := fun A hA ↦ by
      have hAℱ : A ∈ ℱ := (mem_filter.mp hA).1
      simp [hAℱ]
    rw [sum_congr rfl hcongr, sum_const, ← memberFreq_def, nsmul_eq_mul, div_eq_mul_inv]
  · intro A hAu hAnot
    have hAℱ : A ∉ ℱ := fun hAℱ ↦ hAnot (mem_filter.mpr ⟨hAℱ, (mem_filter.mp hAu).2⟩)
    simp [hAℱ]

end ElementProb

/-! ### 2. Prefix Entropy Chain Rule and Bivariate Entropy Bound (`NAW.tex:135-137, 201-204`) -/

section PrefixEntropy

/-- Prefix truncation $A_{< k} = \{i \in A \mid i < k\}$ of a subset
$A \subseteq \mathrm{Fin}\ n$. -/
def prefixSet {n : ℕ} (k : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  A.filter (fun i ↦ i.1 < k)

theorem prefixSet_def {n : ℕ} (k : ℕ) (A : Finset (Fin n)) :
    prefixSet k A = A.filter (fun i ↦ i.1 < k) := by rfl

@[simp]
theorem mem_prefixSet {n k : ℕ} {A : Finset (Fin n)} {i : Fin n} :
    i ∈ prefixSet k A ↔ i ∈ A ∧ i.1 < k := mem_filter

@[simp]
theorem prefixSet_zero {n : ℕ} (A : Finset (Fin n)) : prefixSet 0 A = ∅ := by
  ext i
  simp

@[simp]
theorem prefixSet_self {n : ℕ} (A : Finset (Fin n)) : prefixSet n A = A := by
  ext i
  simp [i.2]

@[simp]
theorem prefixSet_union {n k : ℕ} (A B : Finset (Fin n)) :
    prefixSet k (A ∪ B) = prefixSet k A ∪ prefixSet k B :=
  filter_union _ _ _

theorem prefixSet_subset_initInterval {n k : ℕ} (A : Finset (Fin n)) :
    prefixSet k A ⊆ initInterval n k := by
  intro i hi
  rw [mem_prefixSet] at hi
  exact mem_initInterval.mpr hi.2

/-- The family $2^{[k]}$ of all subsets of the initial interval $[k] \subseteq \mathrm{Fin}\ n$. -/
def prefixFamily (n k : ℕ) : Finset (Finset (Fin n)) :=
  (initInterval n k).powerset

theorem prefixFamily_def (n k : ℕ) :
    prefixFamily n k = (initInterval n k).powerset := by rfl

@[simp]
theorem mem_prefixFamily {n k : ℕ} {S : Finset (Fin n)} :
    S ∈ prefixFamily n k ↔ S ⊆ initInterval n k := mem_powerset

theorem prefixSet_mem_prefixFamily {n : ℕ} (k : ℕ) (A : Finset (Fin n)) :
    prefixSet k A ∈ prefixFamily n k :=
  mem_prefixFamily.mpr (prefixSet_subset_initInterval A)

@[simp]
theorem prefixFamily_zero (n : ℕ) : prefixFamily n 0 = {∅} := by
  have hinit : initInterval n 0 = ∅ := by ext i; simp
  rw [prefixFamily_def, hinit, powerset_empty]

@[simp]
theorem prefixFamily_self (n : ℕ) : prefixFamily n n = univ := by
  have hinit : initInterval n n = univ := by ext i; simp [i.2]
  rw [prefixFamily_def, hinit, powerset_univ]

theorem union_mem_prefixFamily {n k : ℕ} {S T : Finset (Fin n)}
    (hS : S ∈ prefixFamily n k) (hT : T ∈ prefixFamily n k) :
    S ∪ T ∈ prefixFamily n k :=
  mem_prefixFamily.mpr (union_subset (mem_prefixFamily.mp hS) (mem_prefixFamily.mp hT))

/-- Prefix marginal probability $\Pr[A_{< k} = S] = \sum_{A_{< k} = S} p(A)$. -/
noncomputable def prefixProb {n : ℕ} (p : PMF (Finset (Fin n))) (k : ℕ)
    (S : Finset (Fin n)) : ℝ :=
  ∑ A : Finset (Fin n) with prefixSet k A = S, (p A).toReal

theorem prefixProb_def {n : ℕ} (p : PMF (Finset (Fin n))) (k : ℕ) (S : Finset (Fin n)) :
    prefixProb p k S = ∑ A : Finset (Fin n) with prefixSet k A = S, (p A).toReal := by rfl

theorem prefixProb_nonneg {n : ℕ} (p : PMF (Finset (Fin n))) (k : ℕ) (S : Finset (Fin n)) :
    0 ≤ prefixProb p k S :=
  sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

@[simp]
theorem prefixProb_zero_empty {n : ℕ} (p : PMF (Finset (Fin n))) :
    prefixProb p 0 ∅ = 1 := by
  rw [prefixProb_def]
  have hfilter : (univ : Finset (Finset (Fin n))).filter (fun A ↦ prefixSet 0 A = ∅) = univ := by
    ext A; simp
  rw [hfilter, p.sum_toReal_eq_one]

@[simp]
theorem prefixProb_self {n : ℕ} (p : PMF (Finset (Fin n))) (S : Finset (Fin n)) :
    prefixProb p n S = (p S).toReal := by
  rw [prefixProb_def]
  have hfilter : (univ : Finset (Finset (Fin n))).filter (fun A ↦ prefixSet n A = S) = {S} := by
    ext A; simp
  rw [hfilter, sum_singleton]

/-- Natural-base Shannon entropy $H(A_{< k})$ of the prefix truncation $A_{< k}$ for $A \sim p$. -/
noncomputable def prefixEntropy {n : ℕ} (p : PMF (Finset (Fin n))) (k : ℕ) : ℝ :=
  ∑ S ∈ prefixFamily n k, Real.negMulLog (prefixProb p k S)

theorem prefixEntropy_def {n : ℕ} (p : PMF (Finset (Fin n))) (k : ℕ) :
    prefixEntropy p k = ∑ S ∈ prefixFamily n k, Real.negMulLog (prefixProb p k S) := by rfl

@[simp]
theorem prefixEntropy_zero {n : ℕ} (p : PMF (Finset (Fin n))) :
    prefixEntropy p 0 = 0 := by
  rw [prefixEntropy_def, prefixFamily_zero, sum_singleton, prefixProb_zero_empty,
    Real.negMulLog_one]

@[simp]
theorem prefixEntropy_self {n : ℕ} (p : PMF (Finset (Fin n))) :
    prefixEntropy p n = InformationTheory.pmfShannonEntropyReal p := by
  rw [prefixEntropy_def, prefixFamily_self, InformationTheory.pmfShannonEntropyReal_def]
  exact sum_congr rfl fun S _ ↦ by rw [prefixProb_self]

private lemma notMem_of_mem_prefixFamily {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S ∈ prefixFamily n i.1) : i ∉ S := by
  intro hiS
  have hi := mem_initInterval.mp (mem_prefixFamily.mp hS hiS)
  exact Nat.lt_irrefl i.1 hi

private lemma prefixSet_succ_eq_self_iff {n : ℕ} (i : Fin n) {S A : Finset (Fin n)}
    (hS : S ∈ prefixFamily n i.1) :
    prefixSet (i.1 + 1) A = S ↔ prefixSet i.1 A = S ∧ i ∉ A := by
  have hiS : i ∉ S := notMem_of_mem_prefixFamily i hS
  constructor
  · intro hEq
    refine ⟨?_, ?_⟩
    · ext j
      rw [← hEq, mem_prefixSet, mem_prefixSet]
      refine ⟨fun ⟨hjA, hji⟩ ↦ ⟨hjA, Nat.lt_succ_of_lt hji⟩, fun ⟨hjA, _⟩ ↦ ⟨hjA, ?_⟩⟩
      have hjS : j ∈ S := hEq ▸ mem_prefixSet.mpr ⟨hjA, ‹_›⟩
      exact mem_initInterval.mp (mem_prefixFamily.mp hS hjS)
    · intro hiA
      have : i ∈ prefixSet (i.1 + 1) A := mem_prefixSet.mpr ⟨hiA, Nat.lt_succ_self i.1⟩
      exact hiS (hEq ▸ this)
  · rintro ⟨hEq, hiA⟩
    ext j
    rw [← hEq, mem_prefixSet, mem_prefixSet]
    refine ⟨fun ⟨hjA, hjlt⟩ ↦ ⟨hjA, ?_⟩, fun ⟨hjA, hjlt⟩ ↦ ⟨hjA, Nat.lt_succ_of_lt hjlt⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hlt | heq
    · exact hlt
    · exfalso
      exact hiA (Fin.ext heq ▸ hjA)

private lemma prefixSet_succ_eq_insert_iff {n : ℕ} (i : Fin n) {S A : Finset (Fin n)}
    (hS : S ∈ prefixFamily n i.1) :
    prefixSet (i.1 + 1) A = insert i S ↔ prefixSet i.1 A = S ∧ i ∈ A := by
  have hiS : i ∉ S := notMem_of_mem_prefixFamily i hS
  constructor
  · intro hEq
    have hi_in : i ∈ prefixSet (i.1 + 1) A := hEq.symm ▸ mem_insert_self i S
    refine ⟨?_, (mem_prefixSet.mp hi_in).1⟩
    ext j
    rw [mem_prefixSet]
    constructor
    · rintro ⟨hjA, hji⟩
      have hj_ins : j ∈ insert i S := hEq ▸ mem_prefixSet.mpr ⟨hjA, Nat.lt_succ_of_lt hji⟩
      rcases mem_insert.mp hj_ins with rfl | hjS
      · exact (Nat.lt_irrefl j.1 hji).elim
      · exact hjS
    · intro hjS
      have hji : j.1 < i.1 := mem_initInterval.mp (mem_prefixFamily.mp hS hjS)
      have hj_pre : j ∈ prefixSet (i.1 + 1) A := hEq.symm ▸ mem_insert_of_mem hjS
      exact ⟨(mem_prefixSet.mp hj_pre).1, hji⟩
  · rintro ⟨hEq, hiA⟩
    ext j
    rw [mem_prefixSet, mem_insert, ← hEq, mem_prefixSet]
    constructor
    · rintro ⟨hjA, hjlt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hlt | heq
      · exact Or.inr ⟨hjA, hlt⟩
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | ⟨hjA, hlt⟩)
      · exact ⟨hiA, Nat.lt_succ_self j.1⟩
      · exact ⟨hjA, Nat.lt_succ_of_lt hlt⟩

/-- Partitioning `prefixProb p i.1 S` according to whether $i \in A$ or $i \notin A$. -/
theorem prefixProb_succ_add_insert {n : ℕ} (p : PMF (Finset (Fin n))) (i : Fin n)
    {S : Finset (Fin n)} (hS : S ∈ prefixFamily n i.1) :
    prefixProb p (i.1 + 1) S + prefixProb p (i.1 + 1) (insert i S) = prefixProb p i.1 S := by
  rw [prefixProb_def, prefixProb_def, prefixProb_def]
  have hf1 :
      univ.filter (fun A ↦ prefixSet (i.1 + 1) A = S) =
        (univ.filter (fun A ↦ prefixSet i.1 A = S)).filter (fun A ↦ i ∉ A) := by
    ext A
    simp [prefixSet_succ_eq_self_iff i hS]
  have hf2 :
      univ.filter (fun A ↦ prefixSet (i.1 + 1) A = insert i S) =
        (univ.filter (fun A ↦ prefixSet i.1 A = S)).filter (fun A ↦ i ∈ A) := by
    ext A
    simp [prefixSet_succ_eq_insert_iff i hS]
  rw [hf1, hf2, add_comm,
    sum_filter_add_sum_filter_not (univ.filter (fun A ↦ prefixSet i.1 A = S)) (fun A ↦ i ∈ A)]

/-- Summing $a^p_S = \Pr[A_{< i} = S \wedge i \notin A]$ over all $S \subseteq [i]$ gives
$1 - \Pr[i \in A]$. -/
theorem sum_prefixProb_succ_eq_one_sub_elementProb {n : ℕ} (p : PMF (Finset (Fin n)))
    (i : Fin n) :
    ∑ S ∈ prefixFamily n i.1, prefixProb p (i.1 + 1) S = 1 - elementProb p i := by
  rw [one_sub_elementProb_eq_sum_notMem]
  have hmaps : ∀ A ∈ (univ : Finset (Finset (Fin n))).filter (fun A ↦ i ∉ A),
      prefixSet i.1 A ∈ prefixFamily n i.1 :=
    fun A _ ↦ prefixSet_mem_prefixFamily i.1 A
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [prefixProb_def]
  congr 1
  ext A
  simp only [mem_filter, mem_univ, true_and, prefixSet_succ_eq_self_iff i hS, and_comm]

private lemma initInterval_succ_eq_insert {n : ℕ} (i : Fin n) :
    initInterval n (i.1 + 1) = insert i (initInterval n i.1) := by
  ext j
  simp only [mem_initInterval, mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff, or_comm]

private lemma sum_prefixFamily_succ {n : ℕ} (i : Fin n) (f : Finset (Fin n) → ℝ) :
    ∑ S' ∈ prefixFamily n (i.1 + 1), f S' =
      ∑ S ∈ prefixFamily n i.1, (f S + f (insert i S)) := by
  rw [prefixFamily_def, initInterval_succ_eq_insert i, powerset_insert]
  have hi_not : i ∉ initInterval n i.1 := by simp
  have hdisj : Disjoint (initInterval n i.1).powerset
      ((initInterval n i.1).powerset.image (insert i)) := by
    rw [disjoint_left]
    intro S hS himg
    obtain ⟨T, _, rfl⟩ := mem_image.mp himg
    exact hi_not (mem_powerset.mp hS (mem_insert_self i T))
  have hinj : Set.InjOn (insert i) ((initInterval n i.1).powerset : Set (Finset (Fin n))) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    rw [mem_coe] at hS₁ hS₂
    have hi₁ : i ∉ S₁ := notMem_of_mem_prefixFamily i hS₁
    have hi₂ : i ∉ S₂ := notMem_of_mem_prefixFamily i hS₂
    simpa [erase_insert hi₁, erase_insert hi₂] using congrArg (·.erase i) hEq
  rw [sum_union hdisj, sum_image hinj, ← sum_add_distrib, ← prefixFamily_def]

/-- **Prefix entropy chain rule**: the single-coordinate entropy increment
$H(A_{< i+1}) - H(A_{< i})$ equals the sum of binary entropy steps $\Delta(a^p_S, b^p_S)$ over
$S \in 2^{[i]}$. -/
theorem prefixEntropy_succ_sub {n : ℕ} (p : PMF (Finset (Fin n))) (i : Fin n) :
    prefixEntropy p (i.1 + 1) - prefixEntropy p i.1 =
      ∑ S ∈ prefixFamily n i.1,
        binEntropyStep (prefixProb p (i.1 + 1) S) (prefixProb p (i.1 + 1) (insert i S)) := by
  rw [prefixEntropy_def, prefixEntropy_def, sum_prefixFamily_succ i, ← sum_sub_distrib]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [binEntropyStep_def, prefixProb_succ_add_insert p i hS]

theorem prefixEntropy_le_succ {n : ℕ} (p : PMF (Finset (Fin n))) (i : Fin n) :
    prefixEntropy p i.1 ≤ prefixEntropy p (i.1 + 1) := by
  rw [← sub_nonneg, prefixEntropy_succ_sub]
  exact sum_nonneg fun S _ ↦
    binEntropyStep_nonneg (prefixProb_nonneg p _ _) (prefixProb_nonneg p _ _)

private lemma prefixProb_pmfUnion_eq_sum_univ {n : ℕ} (p q : PMF (Finset (Fin n))) (k : ℕ)
    (U : Finset (Fin n)) :
    prefixProb (pmfUnion p q) k U =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n),
        if prefixSet k A ∪ prefixSet k B = U then (p A).toReal * (q B).toReal else 0 := by
  rw [prefixProb_def]
  simp_rw [pmfUnion_apply]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ ?_
  by_cases hU : prefixSet k A ∪ prefixSet k B = U
  · have hmem : A ∪ B ∈ univ.filter (fun C ↦ prefixSet k C = U) := by
      simp [prefixSet_union, hU]
    rw [sum_eq_single (A ∪ B), ite_eq_left rfl, ite_eq_left hU]
    · intro C _ hne
      exact ite_eq_right (Ne.symm hne)
    · intro hnot
      exact (hnot hmem).elim
  · rw [ite_eq_right hU]
    refine sum_eq_zero fun C hC ↦ ?_
    rw [mem_filter] at hC
    refine ite_eq_right fun hAB ↦ hU ?_
    rw [← prefixSet_union, hAB, hC.2]

/-- **Prefix union convolution formula**: for $U \in 2^{[m]}$ and any truncation index $k$,
$\Pr[(A \cup B)_{< k} = U] = \sum_{S, T \in 2^{[m]},\, S \cup T = U}
\Pr[A_{< k} = S] \Pr[B_{< k} = T]$. -/
theorem prefixProb_pmfUnion_eq_sum_filter {n : ℕ} (p q : PMF (Finset (Fin n)))
    (k m : ℕ) {U : Finset (Fin n)} (hU : U ∈ prefixFamily n m) :
    prefixProb (pmfUnion p q) k U =
      ∑ st ∈ (prefixFamily n m ×ˢ prefixFamily n m).filter (fun st ↦ st.1 ∪ st.2 = U),
        prefixProb p k st.1 * prefixProb q k st.2 := by
  rw [prefixProb_pmfUnion_eq_sum_univ]
  have hsub :
      (prefixFamily n m ×ˢ prefixFamily n m).filter (fun st ↦ st.1 ∪ st.2 = U) =
        (univ ×ˢ univ).filter (fun st : Finset (Fin n) × Finset (Fin n) ↦ st.1 ∪ st.2 = U) := by
    ext ⟨S, T⟩
    simp only [mem_filter, mem_product, mem_prefixFamily, mem_univ, true_and]
    refine ⟨fun h ↦ h.2, fun hST ↦ ⟨⟨?_, ?_⟩, hST⟩⟩
    · exact subset_union_left.trans (hST.le.trans (mem_prefixFamily.mp hU))
    · exact subset_union_right.trans (hST.le.trans (mem_prefixFamily.mp hU))
  rw [hsub, sum_filter, sum_product]
  simp_rw [prefixProb_def, sum_filter]
  have hinner : ∀ A : Finset (Fin n),
      (∑ B : Finset (Fin n),
        if prefixSet k A ∪ prefixSet k B = U then (p A).toReal * (q B).toReal else 0) =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        if S ∪ T = U then
          (if prefixSet k A = S then (p A).toReal else 0) *
            (∑ B : Finset (Fin n), if prefixSet k B = T then (q B).toReal else 0)
        else 0 := fun A ↦ by
    symm
    rw [sum_eq_single (prefixSet k A)]
    · simp only [↓reduceIte]
      have hT : ∀ T : Finset (Fin n),
          (if prefixSet k A ∪ T = U then
            (p A).toReal * ∑ B : Finset (Fin n), if prefixSet k B = T then (q B).toReal else 0
          else 0) =
          ∑ B : Finset (Fin n),
            if prefixSet k B = T then
              (if prefixSet k A ∪ prefixSet k B = U then (p A).toReal * (q B).toReal else 0)
            else 0 := fun T ↦ by
        by_cases hAT : prefixSet k A ∪ T = U
        · rw [ite_eq_left hAT, mul_sum]
          refine sum_congr rfl fun B _ ↦ ?_
          by_cases hBT : prefixSet k B = T
          · simp [hBT, hAT]
          · simp [hBT]
        · rw [ite_eq_right hAT]
          refine (sum_eq_zero fun B _ ↦ ?_).symm
          by_cases hBT : prefixSet k B = T
          · simp [hBT, hAT]
          · simp [hBT]
      simp_rw [hT]
      rw [sum_comm]
      refine sum_congr rfl fun B _ ↦ ?_
      rw [sum_ite_eq univ (prefixSet k B)]
      simp
    · intro S _ hne
      refine sum_eq_zero fun T _ ↦ ?_
      simp [Ne.symm hne]
    · intro hnot
      exact (hnot (mem_univ _)).elim
  simp_rw [hinner]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  by_cases hST : S ∪ T = U
  · simp only [hST, ↓reduceIte, ← sum_mul]
  · simp [hST]

/-- **Single-coordinate bivariate entropy step inequality** (`NAW.tex:203-204`):
At coordinate $i \in \mathrm{Fin}\ n$, the prefix entropy increment of $r = \mathrm{pmfUnion}\ p\ q$
is at least $\frac{\phi}{2}\bigl((1 - \Pr[i \in B])(H(A_{< i+1}) - H(A_{< i})) +
(1 - \Pr[i \in A])(H(B_{< i+1}) - H(B_{< i}))\bigr)$. -/
theorem prefixEntropy_pmfUnion_succ_sub_ge {n : ℕ} (p q : PMF (Finset (Fin n))) (i : Fin n) :
    (Real.goldenRatio / 2) *
      ((1 - elementProb q i) * (prefixEntropy p (i.1 + 1) - prefixEntropy p i.1) +
        (1 - elementProb p i) * (prefixEntropy q (i.1 + 1) - prefixEntropy q i.1)) ≤
      prefixEntropy (pmfUnion p q) (i.1 + 1) - prefixEntropy (pmfUnion p q) i.1 := by
  let P := prefixFamily n i.1
  let ap : Finset (Fin n) → ℝ := fun S ↦ prefixProb p (i.1 + 1) S
  let bp : Finset (Fin n) → ℝ := fun S ↦ prefixProb p (i.1 + 1) (insert i S)
  let aq : Finset (Fin n) → ℝ := fun T ↦ prefixProb q (i.1 + 1) T
  let bq : Finset (Fin n) → ℝ := fun T ↦ prefixProb q (i.1 + 1) (insert i T)
  let ar : Finset (Fin n) → ℝ := fun U ↦ prefixProb (pmfUnion p q) (i.1 + 1) U
  let br : Finset (Fin n) → ℝ := fun U ↦ prefixProb (pmfUnion p q) (i.1 + 1) (insert i U)
  let α : Finset (Fin n) × Finset (Fin n) → ℝ := fun st ↦ ap st.1 * aq st.2
  let β : Finset (Fin n) × Finset (Fin n) → ℝ :=
    fun st ↦ (ap st.1 + bp st.1) * (aq st.2 + bq st.2) - ap st.1 * aq st.2
  have hap : ∀ S, 0 ≤ ap S := fun S ↦ prefixProb_nonneg p _ S
  have hbp : ∀ S, 0 ≤ bp S := fun S ↦ prefixProb_nonneg p _ (insert i S)
  have haq : ∀ T, 0 ≤ aq T := fun T ↦ prefixProb_nonneg q _ T
  have hbq : ∀ T, 0 ≤ bq T := fun T ↦ prefixProb_nonneg q _ (insert i T)
  have hα : ∀ st, 0 ≤ α st := fun st ↦ mul_nonneg (hap st.1) (haq st.2)
  have hβ : ∀ st, 0 ≤ β st := fun st ↦ by
    have : β st = ap st.1 * bq st.2 + bp st.1 * aq st.2 + bp st.1 * bq st.2 := by
      dsimp [β]; ring
    rw [this]
    positivity [hap st.1, hbp st.1, haq st.2, hbq st.2]
  have hstepU : ∀ U ∈ P,
      ∑ st ∈ (P ×ˢ P).filter (fun st ↦ st.1 ∪ st.2 = U),
        (Real.goldenRatio / 2) *
          (aq st.2 * binEntropyStep (ap st.1) (bp st.1) +
            ap st.1 * binEntropyStep (aq st.2) (bq st.2)) ≤
        binEntropyStep (ar U) (br U) := fun U hU ↦ by
    let FU := (P ×ˢ P).filter (fun st ↦ st.1 ∪ st.2 = U)
    have har_eq : ar U = ∑ st ∈ FU, α st :=
      prefixProb_pmfUnion_eq_sum_filter p q (i.1 + 1) i.1 hU
    have harbr_eq : ar U + br U = ∑ st ∈ FU, (α st + β st) := by
      have h1 : ar U + br U = prefixProb (pmfUnion p q) i.1 U :=
        prefixProb_succ_add_insert (pmfUnion p q) i hU
      rw [h1, prefixProb_pmfUnion_eq_sum_filter p q i.1 i.1 hU]
      refine sum_congr rfl fun st hst ↦ ?_
      have hst_mem := (mem_filter.mp hst).1
      rw [mem_product] at hst_mem
      dsimp [α, β, ap, bp, aq, bq]
      rw [prefixProb_succ_add_insert p i hst_mem.1, prefixProb_succ_add_insert q i hst_mem.2]
      ring
    have hbr_eq : br U = ∑ st ∈ FU, β st := by
      rw [sum_add_distrib, ← har_eq] at harbr_eq
      linarith
    calc ∑ st ∈ FU,
          (Real.goldenRatio / 2) *
            (aq st.2 * binEntropyStep (ap st.1) (bp st.1) +
              ap st.1 * binEntropyStep (aq st.2) (bq st.2))
      _ ≤ ∑ st ∈ FU, binEntropyStep (α st) (β st) :=
          sum_le_sum fun st _ ↦ binEntropyStep_mul_ge (hap st.1) (hbp st.1) (haq st.2) (hbq st.2)
      _ ≤ binEntropyStep (∑ st ∈ FU, α st) (∑ st ∈ FU, β st) :=
          sum_binEntropyStep_le FU (fun st _ ↦ hα st) (fun st _ ↦ hβ st)
      _ = binEntropyStep (ar U) (br U) := by rw [← har_eq, ← hbr_eq]
  rw [prefixEntropy_succ_sub (pmfUnion p q) i]
  have hsumU := sum_le_sum hstepU
  have hmaps : ∀ st ∈ P ×ˢ P, st.1 ∪ st.2 ∈ P := fun st hst ↦ by
    rw [mem_product] at hst
    exact union_mem_prefixFamily hst.1 hst.2
  rw [sum_fiberwise_of_maps_to hmaps, sum_product] at hsumU
  have hLHS :
      (∑ S ∈ P, ∑ T ∈ P,
        (Real.goldenRatio / 2) *
          (aq T * binEntropyStep (ap S) (bp S) + ap S * binEntropyStep (aq T) (bq T))) =
      (Real.goldenRatio / 2) *
        ((1 - elementProb q i) * (prefixEntropy p (i.1 + 1) - prefixEntropy p i.1) +
          (1 - elementProb p i) * (prefixEntropy q (i.1 + 1) - prefixEntropy q i.1)) := by
    simp_rw [← mul_sum, sum_add_distrib, ← sum_mul, ← mul_sum]
    rw [← sum_mul,
      sum_prefixProb_succ_eq_one_sub_elementProb p i,
      sum_prefixProb_succ_eq_one_sub_elementProb q i,
      prefixEntropy_succ_sub p i, prefixEntropy_succ_sub q i]
  rwa [hLHS] at hsumU

private lemma sum_prefixEntropy_succ_sub {n : ℕ} (p : PMF (Finset (Fin n))) :
    ∑ i : Fin n, (prefixEntropy p (i.1 + 1) - prefixEntropy p i.1) =
      pmfShannonEntropyReal p := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ prefixEntropy p (k + 1) - prefixEntropy p k) n,
    sum_range_sub (prefixEntropy p), prefixEntropy_self, prefixEntropy_zero, sub_zero]

/-- **Chase–Lovett Bivariate Entropy Theorem (`NAW.tex:203-204`)**:
If $A \sim p$ and $B \sim q$ are independent random subsets of $[n]$ with $\Pr[i \in A] \le u$ and
$\Pr[i \in B] \le v$ for all $i \in [n]$, then
$H(A \cup B) \ge \frac{\phi}{2}\bigl((1 - v) H(A) + (1 - u) H(B)\bigr)$. -/
theorem pmfEntropyBase_two_pmfUnion_ge_half_goldenRatio {n : ℕ} (p q : PMF (Finset (Fin n)))
    {u v : ℝ} (hu : ∀ i : Fin n, elementProb p i ≤ u)
    (hv : ∀ i : Fin n, elementProb q i ≤ v) :
    (Real.goldenRatio / 2) * ((1 - v) * pmfEntropyBase 2 p + (1 - u) * pmfEntropyBase 2 q) ≤
      pmfEntropyBase 2 (pmfUnion p q) := by
  have hstep : ∀ i : Fin n,
      (Real.goldenRatio / 2) *
        ((1 - v) * (prefixEntropy p (i.1 + 1) - prefixEntropy p i.1) +
          (1 - u) * (prefixEntropy q (i.1 + 1) - prefixEntropy q i.1)) ≤
        prefixEntropy (pmfUnion p q) (i.1 + 1) - prefixEntropy (pmfUnion p q) i.1 := fun i ↦ by
    have hdp : 0 ≤ prefixEntropy p (i.1 + 1) - prefixEntropy p i.1 :=
      sub_nonneg.mpr (prefixEntropy_le_succ p i)
    have hdq : 0 ≤ prefixEntropy q (i.1 + 1) - prefixEntropy q i.1 :=
      sub_nonneg.mpr (prefixEntropy_le_succ q i)
    have h1v : 1 - v ≤ 1 - elementProb q i := sub_le_sub_left (hv i) 1
    have h1u : 1 - u ≤ 1 - elementProb p i := sub_le_sub_left (hu i) 1
    have hmono :
        (Real.goldenRatio / 2) *
          ((1 - v) * (prefixEntropy p (i.1 + 1) - prefixEntropy p i.1) +
            (1 - u) * (prefixEntropy q (i.1 + 1) - prefixEntropy q i.1)) ≤
        (Real.goldenRatio / 2) *
          ((1 - elementProb q i) * (prefixEntropy p (i.1 + 1) - prefixEntropy p i.1) +
            (1 - elementProb p i) * (prefixEntropy q (i.1 + 1) - prefixEntropy q i.1)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity [Real.goldenRatio_pos])
      exact add_le_add (mul_le_mul_of_nonneg_right h1v hdp) (mul_le_mul_of_nonneg_right h1u hdq)
    exact hmono.trans (prefixEntropy_pmfUnion_succ_sub_ge p q i)
  have hsum := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ ↦ hstep i)
  rw [sum_prefixEntropy_succ_sub (pmfUnion p q), ← mul_sum, sum_add_distrib, ← mul_sum,
    ← mul_sum, sum_prefixEntropy_succ_sub p, sum_prefixEntropy_succ_sub q] at hsum
  simp only [pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log]
  have hrew :
      (Real.goldenRatio / 2) *
        ((1 - v) * (pmfShannonEntropyReal p / Real.log 2) +
          (1 - u) * (pmfShannonEntropyReal q / Real.log 2)) =
      ((Real.goldenRatio / 2) *
        ((1 - v) * pmfShannonEntropyReal p +
          (1 - u) * pmfShannonEntropyReal q)) / Real.log 2 := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right hsum (Real.log_nonneg (by norm_num))

/-- **I.i.d. Golden-Ratio Entropy Bound (`NAW.tex:136, 182-187, 201-204`)**:
If $A, B \sim p$ are i.i.d. random subsets of $[n]$ with $\Pr[i \in A] \le u$ for all $i \in [n]$,
then $H(A \cup B) \ge \phi (1 - u) H(A)$. -/
theorem pmfEntropyBase_two_pmfUnion_self_ge_goldenRatio {n : ℕ} (p : PMF (Finset (Fin n)))
    {u : ℝ} (hu : ∀ i : Fin n, elementProb p i ≤ u) :
    Real.goldenRatio * (1 - u) * pmfEntropyBase 2 p ≤ pmfEntropyBase 2 (pmfUnion p p) := by
  have hbiv := pmfEntropyBase_two_pmfUnion_ge_half_goldenRatio p p hu hu
  linarith

end PrefixEntropy

/-! ### 3. Theorem 2 and Section 3 Constant-$\psi$ Refinement -/

section GilmerAndChaseLovett

/-- **Theorem 2 (`\label{thm:Gilmer1}`, `NAW.tex:135-137`)**:
Let $A$ and $B$ be independent and identically distributed random subsets of $[n]$ with common
distribution $p$. If $\Pr[i \in A] \le 0.01$ for all $i \in [n]$, then
$H(A \cup B) \ge 1.26 H(A)$. -/
theorem gilmer_entropy_bound {n : ℕ} (p : PMF (Finset (Fin n)))
    (hp : ∀ i : Fin n, elementProb p i ≤ 1 / 100) :
    (126 / 100 : ℝ) * pmfEntropyBase 2 p ≤ pmfEntropyBase 2 (pmfUnion p p) := by
  have hφ := pmfEntropyBase_two_pmfUnion_self_ge_goldenRatio p hp
  have hnum := nine_nine_mul_goldenRatio_gt
  have hent := pmfEntropyBase_nonneg 2 p
  nlinarith

private lemma pmf_prod_eq_bind {α β : Type*} (p : PMF α) (q : PMF β) :
    p.prod q = p.bind (fun a ↦ q.map (a, ·)) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.prod_apply, PMF.bind_apply]
  have hinner : ∀ x : α, p x * (q.map (x, ·)) (a, b) = if x = a then p a * q b else 0 := by
    intro x
    rw [PMF.map_apply]
    by_cases hxa : x = a
    · subst hxa
      simp [Prod.mk.injEq]
    · simp [Prod.mk.injEq, hxa, Ne.symm hxa]
  simp_rw [hinner]
  rw [tsum_ite_eq]

/-- **Random-variable formulation of Theorem 2 (`\label{thm:Gilmer1}`, `NAW.tex:135-137`)**:
If $A, B : \Omega \to \mathrm{Finset}(\mathrm{Fin}\ n)$ are i.i.d. random variables under $\mu$
with common distribution $p$ (so $(\mu.\mathrm{map}\ (A, B)) = p \otimes p$) and
$\Pr[i \in A] \le 0.01$ for all $i \in [n]$, then $H(A \cup B) \ge 1.26 H(A)$. -/
theorem gilmer_entropy_bound_iid {Ω : Type*} {n : ℕ} (μ : PMF Ω)
    (A B : Ω → Finset (Fin n)) (p : PMF (Finset (Fin n)))
    (hiid : μ.map (fun ω ↦ (A ω, B ω)) = p.prod p)
    (hp : ∀ i : Fin n, elementProb (μ.map A) i ≤ 1 / 100) :
    (126 / 100 : ℝ) * pmfEntropyBase 2 (μ.map A) ≤
      pmfEntropyBase 2 (μ.map (fun ω ↦ A ω ∪ B ω)) := by
  have hprod : p.prod p = p.bind (fun a ↦ p.map (a, ·)) := pmf_prod_eq_bind p p
  have hA : μ.map A = p := by
    calc μ.map A = (μ.map (fun ω ↦ (A ω, B ω))).map Prod.fst := by
          rw [PMF.map_comp]; rfl
      _ = (p.prod p).map Prod.fst := by rw [hiid]
      _ = p := by
          rw [hprod, PMF.map_bind]
          simp [PMF.map_comp]
  have hAB : μ.map (fun ω ↦ A ω ∪ B ω) = pmfUnion p p := by
    calc μ.map (fun ω ↦ A ω ∪ B ω)
      _ = (μ.map (fun ω ↦ (A ω, B ω))).map (fun ab ↦ ab.1 ∪ ab.2) := by
          rw [PMF.map_comp]; rfl
      _ = (p.prod p).map (fun ab ↦ ab.1 ∪ ab.2) := by rw [hiid]
      _ = pmfUnion p p := by
          rw [hprod, pmfUnion_def, PMF.map_bind]
          simp [PMF.map_comp, Function.comp_def]
  rw [hA] at hp ⊢
  rw [hAB]
  exact gilmer_entropy_bound p hp

/-- **Corollary 1 of Theorem 2 (`NAW.tex:139`)**:
If $\mathcal{F} \subseteq 2^{[n]}$ is a nonempty family for which every element $i \in [n]$ is
contained in at most $1\%$ of the sets of $\mathcal{F}$, then
$|\mathcal{F} \cup \mathcal{F}| \ge |\mathcal{F}|^{1.26}$. -/
theorem gilmer_card_pairwiseUnion_ge_rpow {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.Nonempty)
    (hfreq : ∀ i : Fin n, (memberFreq ℱ i : ℝ) ≤ (1 / 100 : ℝ) * (#ℱ : ℝ)) :
    (#ℱ : ℝ) ^ (126 / 100 : ℝ) ≤ (#(pairwiseUnion ℱ) : ℝ) := by
  let p := PaperLib.PMF.uniformOfFinset ℱ hℱ
  have hcard_pos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr hℱ.card_pos
  have hpw_ne : (pairwiseUnion ℱ).Nonempty := hℱ.mono (subset_pairwiseUnion ℱ)
  have hpw_pos : (0 : ℝ) < (#(pairwiseUnion ℱ) : ℝ) := Nat.cast_pos.mpr hpw_ne.card_pos
  have hp : ∀ i : Fin n, elementProb p i ≤ 1 / 100 := fun i ↦ by
    dsimp [p]
    rw [elementProb_uniformOfFinset hℱ i, div_le_iff₀ hcard_pos]
    exact hfreq i
  have hgilmer := gilmer_entropy_bound p hp
  have hent_p : pmfEntropyBase 2 p = Real.logb 2 (#ℱ : ℝ) :=
    pmfEntropyBase_two_uniformOfFinset hℱ
  have hsupp : (pmfUnion p p).support ⊆ (pairwiseUnion ℱ : Set (Finset (Fin n))) :=
    support_pmfUnion_subset_pairwiseUnion
      (by rw [PaperLib.PMF.uniformOfFinset_support])
      (by rw [PaperLib.PMF.uniformOfFinset_support])
  have hent_union : pmfEntropyBase 2 (pmfUnion p p) ≤ Real.logb 2 (#(pairwiseUnion ℱ) : ℝ) :=
    pmfEntropyBase_two_le_logb_card_of_support_subset (pmfUnion p p) hpw_ne hsupp
  have hlogb : (126 / 100 : ℝ) * Real.logb 2 (#ℱ : ℝ) ≤ Real.logb 2 (#(pairwiseUnion ℱ) : ℝ) :=
    (hent_p ▸ hgilmer).trans hent_union
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, ← mul_div_assoc, div_le_div_iff_of_pos_right hlog2_pos,
    ← Real.log_rpow hcard_pos] at hlogb
  exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hcard_pos _) hpw_pos).mp hlogb

/-- **Corollary 2 of Theorem 2 (`NAW.tex:139`)**:
Every union-closed family $\mathcal{F} \subseteq 2^{[n]}$ with $|\mathcal{F}| \ge 2$ contains an
element $i \in [n]$ appearing in at least a $0.01$ fraction of the sets in $\mathcal{F}$. -/
theorem gilmer_exists_one_percent_abundant {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hcard : 2 ≤ #ℱ) (huc : IsUnionClosed ℱ) :
    ∃ i : Fin n, (1 / 100 : ℝ) * (#ℱ : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  have hℱ : ℱ.Nonempty := card_pos.mp (by omega)
  have hcard_pos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr hℱ.card_pos
  by_contra! hall
  let p := PaperLib.PMF.uniformOfFinset ℱ hℱ
  have hp : ∀ i : Fin n, elementProb p i ≤ 1 / 100 := fun i ↦ by
    dsimp [p]
    rw [elementProb_uniformOfFinset hℱ i, div_le_iff₀ hcard_pos]
    exact (hall i).le
  have hgilmer := gilmer_entropy_bound p hp
  rw [pmfEntropyBase_two_uniformOfFinset hℱ] at hgilmer
  have hlogb_pos : 0 < Real.logb 2 (#ℱ : ℝ) := by
    refine Real.logb_pos (by norm_num) ?_
    have : (2 : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast hcard
    linarith
  have hent_lt : Real.logb 2 (#ℱ : ℝ) < pmfEntropyBase 2 (pmfUnion p p) := by
    linarith
  have hsupp : (pmfUnion p p).support ⊆ (pairwiseUnion ℱ : Set (Finset (Fin n))) :=
    support_pmfUnion_subset_pairwiseUnion
      (by rw [PaperLib.PMF.uniformOfFinset_support])
      (by rw [PaperLib.PMF.uniformOfFinset_support])
  exact not_isUnionClosed_of_logb_lt_entropy hℱ (pmfUnion p p) hsupp hent_lt huc

/-- **Chase–Lovett / AHS / Sawin / Pebody Entropy Bound (`NAW.tex:182-183, 201-204`)**:
If $A, B \sim p$ are i.i.d. random subsets of $[n]$ with
$\Pr[i \in A] \le \psi = \frac{3-\sqrt{5}}{2}$ for all $i \in [n]$, then $H(A \cup B) \ge H(A)$. -/
theorem chase_lovett_entropy_bound {n : ℕ} (p : PMF (Finset (Fin n)))
    (hp : ∀ i : Fin n, elementProb p i ≤ gilmerThreshold) :
    pmfEntropyBase 2 p ≤ pmfEntropyBase 2 (pmfUnion p p) := by
  have hφ := pmfEntropyBase_two_pmfUnion_self_ge_goldenRatio p hp
  rw [one_sub_gilmerThreshold, mul_inv_cancel₀ Real.goldenRatio_pos.ne', one_mul] at hφ
  exact hφ

/-- **Strict Entropy Growth Below $\psi = \frac{3 - \sqrt{5}}{2}$ (`NAW.tex:182-183, 201-204`)**:
If $H(A) > 0$ and $\Pr[i \in A] < \psi$ for all $i \in [n]$, then $H(A \cup B) > H(A)$. -/
theorem pmfEntropyBase_two_lt_pmfUnion_self_of_lt_gilmerThreshold {n : ℕ}
    (p : PMF (Finset (Fin n))) (hp_pos : 0 < pmfEntropyBase 2 p)
    (hp : ∀ i : Fin n, elementProb p i < gilmerThreshold) :
    pmfEntropyBase 2 p < pmfEntropyBase 2 (pmfUnion p p) := by
  have hne : (univ : Finset (Fin n)).Nonempty := by
    rw [univ_nonempty_iff]
    by_contra hempty
    have hn0 : n = 0 := Fin.isEmpty_iff.mp (not_nonempty_iff.mp hempty)
    subst hn0
    have hle := pmfShannonEntropyReal_le_log_card p
    have hcard1 : Fintype.card (Finset (Fin 0)) = 1 := by decide
    rw [hcard1, Nat.cast_one, Real.log_one] at hle
    have hle2 : pmfEntropyBase 2 p ≤ 0 := by
      rw [pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log]
      exact div_nonpos_of_nonpos_of_nonneg hle (Real.log_nonneg (by norm_num))
    linarith
  let u := (univ : Finset (Fin n)).sup' hne (fun i ↦ elementProb p i)
  have hu_le : ∀ i : Fin n, elementProb p i ≤ u :=
    fun i ↦ le_sup' (fun j ↦ elementProb p j) (mem_univ i)
  have hu_lt : u < gilmerThreshold :=
    (sup'_lt_iff hne).mpr fun i _ ↦ hp i
  have hφ := pmfEntropyBase_two_pmfUnion_self_ge_goldenRatio p hu_le
  have h1 : 1 < Real.goldenRatio * (1 - u) := by
    have hinv : Real.goldenRatio⁻¹ < 1 - u := by
      rw [← one_sub_gilmerThreshold]
      linarith
    calc (1 : ℝ) = Real.goldenRatio * Real.goldenRatio⁻¹ :=
          (mul_inv_cancel₀ Real.goldenRatio_pos.ne').symm
      _ < Real.goldenRatio * (1 - u) := mul_lt_mul_of_pos_left hinv Real.goldenRatio_pos
  nlinarith

/-- **Union-Closed Conjecture for Constant $\psi = \frac{3 - \sqrt{5}}{2}$
(`NAW.tex:182-183, 201-204`)**:
Every union-closed family $\mathcal{F} \subseteq 2^{[n]}$ with $|\mathcal{F}| \ge 2$ contains an
element $i \in [n]$ appearing in at least a $\psi = \frac{3 - \sqrt{5}}{2}$ fraction of the sets
of $\mathcal{F}$. -/
theorem exists_gilmerThreshold_abundant_of_isUnionClosed {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hcard : 2 ≤ #ℱ) (huc : IsUnionClosed ℱ) :
    ∃ i : Fin n, gilmerThreshold * (#ℱ : ℝ) ≤ (memberFreq ℱ i : ℝ) := by
  have hℱ : ℱ.Nonempty := card_pos.mp (by omega)
  have hcard_pos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr hℱ.card_pos
  by_contra! hall
  let p := PaperLib.PMF.uniformOfFinset ℱ hℱ
  have hp : ∀ i : Fin n, elementProb p i < gilmerThreshold := fun i ↦ by
    dsimp [p]
    rw [elementProb_uniformOfFinset hℱ i, div_lt_iff₀ hcard_pos]
    exact hall i
  have hlogb_pos : 0 < Real.logb 2 (#ℱ : ℝ) := by
    refine Real.logb_pos (by norm_num) ?_
    have : (2 : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast hcard
    linarith
  have hp_pos : 0 < pmfEntropyBase 2 p := by
    dsimp [p]
    rwa [pmfEntropyBase_two_uniformOfFinset hℱ]
  have hent_lt : Real.logb 2 (#ℱ : ℝ) < pmfEntropyBase 2 (pmfUnion p p) := by
    rw [← pmfEntropyBase_two_uniformOfFinset hℱ]
    exact pmfEntropyBase_two_lt_pmfUnion_self_of_lt_gilmerThreshold p hp_pos hp
  have hsupp : (pmfUnion p p).support ⊆ (pairwiseUnion ℱ : Set (Finset (Fin n))) :=
    support_pmfUnion_subset_pairwiseUnion
      (by rw [PaperLib.PMF.uniformOfFinset_support])
      (by rw [PaperLib.PMF.uniformOfFinset_support])
  exact not_isUnionClosed_of_logb_lt_entropy hℱ (pmfUnion p p) hsupp hent_lt huc

end GilmerAndChaseLovett

/-! ### 4. Section 5 Scandone Perturbation $A^\delta$ (`NAW.tex:250-270`) -/

section ScandonePerturbation

lemma scandoneWeight_add_eq_one {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Real.toNNReal (1 - δ) + Real.toNNReal δ = 1 := by
  ext
  simp [Real.coe_toNNReal (1 - δ) (sub_nonneg.mpr hδ1), Real.coe_toNNReal δ hδ0]

/-- **Scandone's perturbed distribution $A^\delta$ (`NAW.tex:262-264`)**:
For a nonempty family $\mathcal{F} \subseteq 2^{[n]}$ and weight $\delta \in [0, 1]$, $A^\delta$
is the mixture $(1 - \delta) \mathrm{Unif}(\mathcal{F}) + \delta (\mathrm{Unif}(\mathcal{F}) \cup
\mathrm{Unif}(\mathcal{F}))$. -/
noncomputable def scandonePMF {n : ℕ} (ℱ : Finset (Finset (Fin n))) (hℱ : ℱ.Nonempty)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : PMF (Finset (Fin n)) :=
  (PaperLib.PMF.uniformOfFinset ℱ hℱ).mix (scandoneWeight_add_eq_one hδ0 hδ1)
    (pmfUnion (PaperLib.PMF.uniformOfFinset ℱ hℱ) (PaperLib.PMF.uniformOfFinset ℱ hℱ))

theorem scandonePMF_def {n : ℕ} (ℱ : Finset (Finset (Fin n))) (hℱ : ℱ.Nonempty)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    scandonePMF ℱ hℱ δ hδ0 hδ1 =
      (PaperLib.PMF.uniformOfFinset ℱ hℱ).mix (scandoneWeight_add_eq_one hδ0 hδ1)
        (pmfUnion (PaperLib.PMF.uniformOfFinset ℱ hℱ)
          (PaperLib.PMF.uniformOfFinset ℱ hℱ)) := by rfl

/-- Exact mixture formula (`NAW.tex:264`):
$\Pr[A^\delta = X] = (1 - \delta)\Pr[A = X] + \delta \Pr[A \cup B = X]$ for every
$X \subseteq [n]$. -/
theorem scandonePMF_apply_toReal {n : ℕ} (ℱ : Finset (Finset (Fin n))) (hℱ : ℱ.Nonempty)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (X : Finset (Fin n)) :
    (scandonePMF ℱ hℱ δ hδ0 hδ1 X).toReal =
      (1 - δ) * (PaperLib.PMF.uniformOfFinset ℱ hℱ X).toReal +
        δ * (pmfUnion (PaperLib.PMF.uniformOfFinset ℱ hℱ)
          (PaperLib.PMF.uniformOfFinset ℱ hℱ) X).toReal := by
  rw [scandonePMF_def, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    Real.coe_toNNReal (1 - δ) (sub_nonneg.mpr hδ1), Real.coe_toNNReal δ hδ0]

/-- Lower bound (`NAW.tex:265`):
$\Pr[A^\delta = X] \ge (1 - \delta)\Pr[A = X]$ for every $X \subseteq [n]$. -/
theorem one_sub_mul_uniformOfFinset_le_scandonePMF {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hℱ : ℱ.Nonempty) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (X : Finset (Fin n)) :
    (1 - δ) * (PaperLib.PMF.uniformOfFinset ℱ hℱ X).toReal ≤
      (scandonePMF ℱ hℱ δ hδ0 hδ1 X).toReal := by
  rw [scandonePMF_apply_toReal]
  exact le_add_of_nonneg_right (mul_nonneg hδ0 ENNReal.toReal_nonneg)

/-- On sets $X \notin \mathcal{F}$ (in particular for $X \in (\mathcal{F} \cup \mathcal{F})
\setminus \mathcal{F}$), $\Pr[A^\delta = X] = \delta \Pr[A \cup B = X]$ (`NAW.tex:267-268`). -/
theorem scandonePMF_apply_toReal_of_notMem {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hℱ : ℱ.Nonempty) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {X : Finset (Fin n)} (hX : X ∉ ℱ) :
    (scandonePMF ℱ hℱ δ hδ0 hδ1 X).toReal =
      δ * (pmfUnion (PaperLib.PMF.uniformOfFinset ℱ hℱ)
        (PaperLib.PMF.uniformOfFinset ℱ hℱ) X).toReal := by
  rw [scandonePMF_apply_toReal]
  simp [hX]

/-- Every Scandone mixture distribution $A^\delta$ is supported on
$\mathcal{F} \cup \mathcal{F}$ (`NAW.tex:263-264`). -/
theorem support_scandonePMF_subset_pairwiseUnion {n : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hℱ : ℱ.Nonempty) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (scandonePMF ℱ hℱ δ hδ0 hδ1).support ⊆ (pairwiseUnion ℱ : Set (Finset (Fin n))) := by
  intro X hX
  rw [scandonePMF_def, PMF.mem_support_iff, PMF.mix_apply] at hX
  have hunion :
      (pmfUnion (PaperLib.PMF.uniformOfFinset ℱ hℱ) (PaperLib.PMF.uniformOfFinset ℱ hℱ)).support ⊆
        (pairwiseUnion ℱ : Set (Finset (Fin n))) :=
    support_pmfUnion_subset_pairwiseUnion
      (by rw [PaperLib.PMF.uniformOfFinset_support])
      (by rw [PaperLib.PMF.uniformOfFinset_support])
  by_cases hXℱ : X ∈ ℱ
  · exact mem_coe.mpr (subset_pairwiseUnion ℱ hXℱ)
  · have hu0 : PaperLib.PMF.uniformOfFinset ℱ hℱ X = 0 :=
      (PMF.apply_eq_zero_iff _ X).mpr (by rwa [PaperLib.PMF.uniformOfFinset_support, mem_coe])
    rw [hu0, mul_zero, zero_add] at hX
    have hu2_ne :
        pmfUnion (PaperLib.PMF.uniformOfFinset ℱ hℱ) (PaperLib.PMF.uniformOfFinset ℱ hℱ) X ≠ 0 :=
      right_ne_zero_of_mul hX
    exact hunion ((PMF.mem_support_iff _ X).mpr hu2_ne)

/-- **Strict Concavity Entropy Increase of Scandone's Perturbation (`NAW.tex:250-270`)**:
For any nonempty family $\mathcal{F} \subseteq 2^{[n]}$ that is not union-closed and every
$\delta \in (0, 1)$, the Scandone mixture $A^\delta$ satisfies the strict Jensen inequality
$H(A^\delta) > (1 - \delta) H(A) + \delta H(A \cup B)$. -/
theorem strict_concavity_pmfEntropyBase_two_scandonePMF {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ℱ.Nonempty) (hnot : ¬ IsUnionClosed ℱ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) * pmfEntropyBase 2 (PaperLib.PMF.uniformOfFinset ℱ hℱ) +
      δ * pmfEntropyBase 2
        (pmfUnion (PaperLib.PMF.uniformOfFinset ℱ hℱ) (PaperLib.PMF.uniformOfFinset ℱ hℱ)) <
      pmfEntropyBase 2 (scandonePMF ℱ hℱ δ hδ0.le hδ1.le) := by
  let u := PaperLib.PMF.uniformOfFinset ℱ hℱ
  let u₂ := pmfUnion u u
  have hab : Real.toNNReal (1 - δ) + Real.toNNReal δ = 1 :=
    scandoneWeight_add_eq_one hδ0.le hδ1.le
  have ha_pos : 0 < Real.toNNReal (1 - δ) := Real.toNNReal_pos.mpr (sub_pos.mpr hδ1)
  have hb_pos : 0 < Real.toNNReal δ := Real.toNNReal_pos.mpr hδ0
  have hle := add_mul_pmfShannonEntropyReal_le_mix hab u u₂
  have hne : u ≠ u₂ := by
    intro hEq
    apply hnot
    rw [isUnionClosed_iff]
    intro A hA B hB
    have hAB_mem : A ∪ B ∈ u₂.support := by
      dsimp [u₂]
      rw [pmfUnion_def, PMF.mem_support_bind_iff]
      refine ⟨A, ?_, ?_⟩
      · rw [PaperLib.PMF.uniformOfFinset_support]; exact mem_coe.mpr hA
      · rw [PMF.mem_support_map_iff]
        refine ⟨B, ?_, rfl⟩
        rw [PaperLib.PMF.uniformOfFinset_support]; exact mem_coe.mpr hB
    rw [← hEq, PaperLib.PMF.uniformOfFinset_support] at hAB_mem
    exact mem_coe.mp hAB_mem
  have hne_ent :=
    mt (add_mul_pmfShannonEntropyReal_eq_mix_iff ha_pos hb_pos hab u u₂).mp hne
  have hlt := lt_of_le_of_ne hle hne_ent
  rw [Real.coe_toNNReal (1 - δ) (sub_nonneg.mpr hδ1.le), Real.coe_toNNReal δ hδ0.le] at hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log, scandonePMF_def]
  have hrew :
      (1 - δ) * (pmfShannonEntropyReal u / Real.log 2) +
        δ * (pmfShannonEntropyReal u₂ / Real.log 2) =
      ((1 - δ) * pmfShannonEntropyReal u +
        δ * pmfShannonEntropyReal u₂) / Real.log 2 := by ring
  rw [hrew]
  exact div_lt_div_of_pos_right hlt hlog2

/-- **Scandone's Small-$\delta$ Entropy Increase Theorem (`NAW.tex:250-270`)**:
If $\mathcal{F} \subseteq 2^{[n]}$ is a nonempty family that is not union-closed
($\mathcal{F} \cup \mathcal{F} \neq \mathcal{F}$), then there exists $\delta_0 \in (0, 1]$ such that
for every $\delta \in (0, \delta_0)$, the Scandone perturbation $A^\delta$ has base-2 Shannon
entropy strictly greater than $H(A) = \log_2 |\mathcal{F}|$:
$H(A^\delta) > H(A)$. -/
theorem exists_pos_scandonePMF_entropy_gt_of_not_isUnionClosed {n : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ.Nonempty) (hnot : ¬ IsUnionClosed ℱ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ : ℝ, ∀ (hδ0 : 0 < δ) (hδ1 : δ ≤ 1), δ < δ₀ →
        pmfEntropyBase 2 (PaperLib.PMF.uniformOfFinset ℱ hℱ) <
          pmfEntropyBase 2 (scandonePMF ℱ hℱ δ hδ0.le hδ1) := by
  let u := PaperLib.PMF.uniformOfFinset ℱ hℱ
  let u₂ := pmfUnion u u
  have hnot_sub : ¬ (pairwiseUnion ℱ ⊆ ℱ) := by
    intro hsub
    exact hnot ((isUnionClosed_iff_pairwiseUnion_eq ℱ).mpr
      (Subset.antisymm hsub (subset_pairwiseUnion ℱ)))
  obtain ⟨X₀, hX₀_pw, hX₀_not⟩ := not_subset.mp hnot_sub
  obtain ⟨A₀, hA₀, B₀, hB₀, hAB₀⟩ := mem_pairwiseUnion.mp hX₀_pw
  have hcard_pos : (0 : ℝ) < (#ℱ : ℝ) := Nat.cast_pos.mpr hℱ.card_pos
  have hp₀_pos : 0 < (u₂ X₀).toReal := by
    dsimp [u₂, u]
    rw [pmfUnion_uniformOfFinset_apply hℱ X₀]
    refine div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨(A₀, B₀), ?_⟩)) (sq_pos_of_pos hcard_pos)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hA₀, hB₀⟩, hAB₀⟩
  let p₀ := (u₂ X₀).toReal
  let L := Real.log (#ℱ : ℝ)
  let δ₀ := min (1 / 2 : ℝ) (p₀⁻¹ * Real.exp (-(L / p₀)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (mul_pos (inv_pos.mpr hp₀_pos) (Real.exp_pos _))
  have hδ₀_le : δ₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, fun δ hδ0 hδ1 hδ_lt ↦ ?_⟩
  let m := scandonePMF ℱ hℱ δ hδ0.le hδ1
  have hpoint_ℱ : ∀ X ∈ ℱ, (1 - δ) * Real.negMulLog (u X).toReal ≤ Real.negMulLog (m X).toReal := by
    intro X _
    have hmX : (m X).toReal = (1 - δ) * (u X).toReal + δ * (u₂ X).toReal :=
      scandonePMF_apply_toReal ℱ hℱ δ hδ0.le hδ1 X
    have hconc := Real.concaveOn_negMulLog.2
      (Set.mem_Ici.mpr (ENNReal.toReal_nonneg (a := u X)))
      (Set.mem_Ici.mpr (ENNReal.toReal_nonneg (a := u₂ X)))
      (sub_nonneg.mpr hδ1) hδ0.le (sub_add_cancel 1 δ)
    simp only [smul_eq_mul, ← hmX] at hconc
    have hnn₂ : 0 ≤ δ * Real.negMulLog (u₂ X).toReal :=
      mul_nonneg hδ0.le (Real.negMulLog_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (u₂.coe_le_one X)))
    linarith
  have hsum_ℱ : (1 - δ) * L ≤ ∑ X ∈ ℱ, Real.negMulLog (m X).toReal := by
    have hu_ent : ∑ X ∈ ℱ, Real.negMulLog (u X).toReal = L := by
      dsimp [L, u]
      rw [← pmfShannonEntropyReal_uniformOfFinset hℱ, pmfShannonEntropyReal_def]
      refine sum_subset (subset_univ ℱ) fun X _ hXnot ↦ ?_
      simp [hXnot]
    rw [← hu_ent, mul_sum]
    exact sum_le_sum hpoint_ℱ
  have hmX₀ : (m X₀).toReal = δ * p₀ :=
    scandonePMF_apply_toReal_of_notMem ℱ hℱ δ hδ0.le hδ1 hX₀_not
  have hδp₀_lt : δ * p₀ < Real.exp (-(L / p₀)) := by
    have hlt_inv : δ < p₀⁻¹ * Real.exp (-(L / p₀)) :=
      hδ_lt.trans_le (min_le_right _ _)
    calc δ * p₀ < (p₀⁻¹ * Real.exp (-(L / p₀))) * p₀ :=
          mul_lt_mul_of_pos_right hlt_inv hp₀_pos
      _ = Real.exp (-(L / p₀)) := by
          rw [mul_right_comm, inv_mul_cancel₀ hp₀_pos.ne', one_mul]
  have hlog_lt : Real.log (δ * p₀) < -(L / p₀) := by
    rw [← Real.log_exp (-(L / p₀))]
    exact Real.log_lt_log (mul_pos hδ0 hp₀_pos) hδp₀_lt
  have hX₀_term : δ * L < Real.negMulLog (m X₀).toReal := by
    rw [hmX₀, Real.negMulLog]
    have hlog_gt : L / p₀ < -Real.log (δ * p₀) := by linarith
    have hmul : (L / p₀) * p₀ < -Real.log (δ * p₀) * p₀ :=
      mul_lt_mul_of_pos_right hlog_gt hp₀_pos
    rw [div_mul_cancel₀ _ hp₀_pos.ne'] at hmul
    nlinarith
  have hsum_ins :
      ∑ X ∈ ℱ, Real.negMulLog (m X).toReal + Real.negMulLog (m X₀).toReal ≤
        pmfShannonEntropyReal m := by
    have hins :
        ∑ X ∈ ℱ, Real.negMulLog (m X).toReal + Real.negMulLog (m X₀).toReal =
          ∑ X ∈ insert X₀ ℱ, Real.negMulLog (m X).toReal := by
      rw [add_comm, sum_insert hX₀_not]
    rw [hins, pmfShannonEntropyReal_def]
    refine sum_le_univ_sum_of_nonneg fun X ↦
      Real.negMulLog_nonneg ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (m.coe_le_one X))
  have hent_lt : pmfShannonEntropyReal u < pmfShannonEntropyReal m := by
    have huL : pmfShannonEntropyReal u = L := pmfShannonEntropyReal_uniformOfFinset hℱ
    linarith
  rw [pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log,
    pmfEntropyBase_two_eq_pmfShannonEntropyReal_div_log]
  exact div_lt_div_of_pos_right hent_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2))

end ScandonePerturbation

end Papers.arxiv_2306_12351
