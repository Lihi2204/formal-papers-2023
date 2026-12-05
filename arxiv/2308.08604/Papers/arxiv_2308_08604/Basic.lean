module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prativa Biswas, Mousumi Mandal, "A study of
   $v$-number for some monomial ideals", arXiv:2308.08604 (v1),
   https://arxiv.org/abs/2308.08604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Transversal
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import PaperLib.RingTheory.StanleyReisner.HypergraphEdgeIdeal

import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Prime

/-!
# Basic Definitions and Preliminary Results on the $v$-Number

Core algebraic and combinatorial definitions for the $v$-number of graded and monomial ideals in a
standard-graded polynomial ring `MvPolynomial V K` over a field `K`, together with the
preliminary results from Section 2 of Biswas and Mandal (`arXiv:2308.08604v1`):

- the local $v$-number `vNumberAt I P` at an associated prime `P ∈ I.associatedPrimes`, the global
  $v$-number `vNumber I`, the initial degree `minGenDegree I` ($\alpha(I)$), and the predicate
  `IsMPrimaryMonomialIdeal I`;
- monomial colon characterizations of `vNumberAt`, `vNumber`, and `minGenDegree` for monomial ideals
  over finite variable sets;
- the initial-degree lower bound `minGenDegree_sub_one_le_vNumberAt` and the colon upper bound
  `vNumber_le_vNumber_colon_add_deg`.

## Main declarations

- `vNumberAt`, `vNumber`, `vNumber_le_vNumberAt`: local and global $v$-numbers of ideals in
  `MvPolynomial V K`.
- `minGenDegree`, `minGenDegree_pow`: initial degree $\alpha(I)$ of a graded ideal and its power law
  $\alpha(I^n) = n \alpha(I)$ for nonzero monomial ideals.
- `IsMPrimaryMonomialIdeal`, `isMPrimaryMonomialIdeal_iff_purePowers`,
  `IsMPrimaryMonomialIdeal.associatedPrimes_eq`, `IsMPrimaryMonomialIdeal.pow`: characterization
  and basic properties of $\mathfrak{m}$-primary monomial ideals.
- `vNumberAt_eq_sInf_monomial`, `vNumber_eq_sInf_monomial`,
  `exists_monomial_colon_eq_of_vNumber`: reduction of homogeneous polynomial colons to monomial
  colons for monomial ideals.
- `minGenDegree_sub_one_le_vNumberAt`, `vNumber_le_vNumber_colon_add_deg`: lower and upper bounds
  on the $v$-number via initial degree and colon ideals.

## Source correspondence

- `main.tex` Section 1 (lines 268–277): `vNumber`, `vNumberAt`,
  `vNumber_le_vNumberAt`.
- `main.tex` Definition 2.1 (lines 316–319):
  `colon_singleton_monomial_eq_span_minimal`.
- `main.tex` Proposition 2.10 (`\label{e}`, lines 405–408):
  `minGenDegree_sub_one_le_vNumberAt`.
- `main.tex` Proposition 2.11 (`\label{Saha}`, lines 410–413):
  `vNumber_le_vNumber_colon_add_deg`.
-/

@[expose] public section

open scoped Finset Pointwise Hypergraph

namespace Papers.arxiv_2308_08604

/-! ### 1. Monomial degree, $v$-number, and initial degree -/

section VNumberDefs

variable {V K : Type*} [CommSemiring K]

/-- Total degree of an exponent vector `α : V →₀ ℕ`. -/
def expDeg (α : V →₀ ℕ) : ℕ :=
  α.sum fun _ n ↦ n

/-- Definitional formula for `expDeg`. -/
lemma expDeg_def (α : V →₀ ℕ) : expDeg α = α.sum fun _ n ↦ n := rfl

@[simp]
lemma expDeg_zero : expDeg (0 : V →₀ ℕ) = 0 := by
  simp [expDeg_def]

@[simp]
lemma expDeg_single (v : V) (n : ℕ) : expDeg (Finsupp.single v n) = n := by
  simp [expDeg_def]

@[simp]
lemma expDeg_add (α β : V →₀ ℕ) : expDeg (α + β) = expDeg α + expDeg β := by
  classical
  simp only [expDeg_def]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

@[simp]
lemma expDeg_nsmul (n : ℕ) (α : V →₀ ℕ) : expDeg (n • α) = n * expDeg α := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, expDeg_add, ih]
    ring

lemma expDeg_le_expDeg_of_le {α β : V →₀ ℕ} (h : α ≤ β) : expDeg α ≤ expDeg β := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h
  rw [expDeg_add]
  exact Nat.le_add_right _ _

lemma expDeg_eq_zero_iff {α : V →₀ ℕ} : expDeg α = 0 ↔ α = 0 := by
  simp [expDeg_def, Finsupp.sum, Finsupp.ext_iff]

lemma expDeg_finset_sum_single_one (s : Finset V) :
    expDeg (∑ v ∈ s, Finsupp.single v 1) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, expDeg_add, expDeg_single, ih, Finset.card_insert_of_notMem ha]
    omega

lemma support_card_le_expDeg (α : V →₀ ℕ) : α.support.card ≤ expDeg α := by
  rw [expDeg_def, Finsupp.sum]
  calc α.support.card
      = ∑ _v ∈ α.support, 1 := by simp
    _ ≤ ∑ v ∈ α.support, α v :=
      Finset.sum_le_sum fun v hv ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)

lemma monomial_one_mem_homogeneousSubmodule (α : V →₀ ℕ) :
    MvPolynomial.monomial α (1 : K) ∈ MvPolynomial.homogeneousSubmodule V K (expDeg α) := by
  classical
  rw [MvPolynomial.mem_homogeneousSubmodule]
  intro d hd
  rw [MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with had
  · subst had
    simp [Finsupp.weight, Finsupp.linearCombination, expDeg_def, Finsupp.sum]
  · exact absurd rfl hd

lemma totalDegree_monomial_one [Nontrivial K] (α : V →₀ ℕ) :
    (MvPolynomial.monomial α (1 : K)).totalDegree = expDeg α := by
  rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, expDeg_def]

/-- The local $v$-number `v_P(I)` of a graded ideal `I` in `MvPolynomial V K` at a prime ideal
`P`, defined as the least degree `k` of a homogeneous polynomial `f ∈ S_k` with `(I : f) = P`. -/
noncomputable def vNumberAt (I P : Ideal (MvPolynomial V K)) : ℕ :=
  sInf {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
    I.colon ({f} : Set (MvPolynomial V K)) = P}

/-- Definitional formula for `vNumberAt`. -/
lemma vNumberAt_def (I P : Ideal (MvPolynomial V K)) :
    vNumberAt I P = sInf {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
      I.colon ({f} : Set (MvPolynomial V K)) = P} := rfl

/-- The $v$-number `v(I)` of a graded ideal `I` in `MvPolynomial V K`, defined as the least degree
`k` of a homogeneous polynomial `f ∈ S_k` such that `(I : f) = P` for some `P ∈ Ass(I)`. -/
noncomputable def vNumber (I : Ideal (MvPolynomial V K)) : ℕ :=
  sInf {k : ℕ | ∃ P ∈ I.associatedPrimes,
    ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
      I.colon ({f} : Set (MvPolynomial V K)) = P}

/-- Definitional formula for `vNumber`. -/
lemma vNumber_def (I : Ideal (MvPolynomial V K)) :
    vNumber I = sInf {k : ℕ | ∃ P ∈ I.associatedPrimes,
      ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
        I.colon ({f} : Set (MvPolynomial V K)) = P} := rfl

/-- The initial degree $\alpha(I)$ of an ideal `I` in `MvPolynomial V K`, defined as the minimum
degree of a nonzero homogeneous element of `I`. -/
noncomputable def minGenDegree (I : Ideal (MvPolynomial V K)) : ℕ :=
  sInf {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k, f ≠ 0 ∧ f ∈ I}

/-- Definitional formula for `minGenDegree`. -/
lemma minGenDegree_def (I : Ideal (MvPolynomial V K)) :
    minGenDegree I =
      sInf {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k, f ≠ 0 ∧ f ∈ I} := rfl

/-- An ideal `I` of `MvPolynomial V K` is an $\mathfrak{m}$-primary monomial ideal if it is a
primary monomial ideal whose radical is the homogeneous maximal ideal `idealOfVars V K`. -/
def IsMPrimaryMonomialIdeal (I : Ideal (MvPolynomial V K)) : Prop :=
  MvPolynomial.IsMonomialIdeal I ∧ I.IsPrimary ∧ I.radical = MvPolynomial.idealOfVars V K

/-- Definitional formula for `IsMPrimaryMonomialIdeal`. -/
lemma isMPrimaryMonomialIdeal_def (I : Ideal (MvPolynomial V K)) :
    IsMPrimaryMonomialIdeal I ↔
      MvPolynomial.IsMonomialIdeal I ∧ I.IsPrimary ∧ I.radical = MvPolynomial.idealOfVars V K :=
  Iff.rfl

/-- For every associated prime `P ∈ I.associatedPrimes` witnessed by a homogeneous polynomial,
`v(I) ≤ v_P(I)`. -/
theorem vNumber_le_vNumberAt {I P : Ideal (MvPolynomial V K)} (hP : P ∈ I.associatedPrimes)
    (hw : ∃ k, ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
      I.colon ({f} : Set (MvPolynomial V K)) = P) :
    vNumber I ≤ vNumberAt I P := by
  obtain ⟨k₀, f₀, hf₀, hcol₀⟩ := hw
  have hne : {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
      I.colon ({f} : Set (MvPolynomial V K)) = P}.Nonempty := ⟨k₀, f₀, hf₀, hcol₀⟩
  apply csInf_le_csInf (OrderBot.bddBelow _) hne
  intro k ⟨f, hf, hcol⟩
  exact ⟨P, hP, f, hf, hcol⟩

end VNumberDefs

/-! ### 2. Monomial colon and initial-degree characterizations -/

section MonomialColonAndInitialDegree

variable {V K : Type*} [Field K]

/-- Minimal-generator colon formula: for a monomial ideal `I` and exponent `γ`, `(I : X^γ)` is
spanned by `{X^(α - γ) | α ∈ G(I)}`. -/
theorem colon_singleton_monomial_eq_span_minimal
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (γ : V →₀ ℕ) :
    I.colon ({MvPolynomial.monomial γ (1 : K)} : Set (MvPolynomial V K)) =
      Ideal.span ((fun α : V →₀ ℕ ↦ MvPolynomial.monomial (α - γ) (1 : K)) ''
        MvPolynomial.minimalMonomialExponents I) := by
  rw [hI.colon_singleton_monomial γ]
  refine le_antisymm ?_ (Ideal.span_mono ?_)
  · rw [Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨α, hα_min, hα_le⟩ := MvPolynomial.exists_minimalMonomialExponents_le hβ
    have hsub : α - γ ≤ β - γ := tsub_le_tsub_right hα_le γ
    exact MvPolynomial.monomial_one_mem_of_le hsub
      (Ideal.subset_span (Set.mem_image_of_mem
        (fun x : V →₀ ℕ ↦ MvPolynomial.monomial (x - γ) (1 : K)) hα_min))
  · rintro _ ⟨α, hα, rfl⟩
    exact ⟨α, MvPolynomial.minimalMonomialExponents_subset_monomialUpperSet I hα, rfl⟩

/-- Colon of an ideal by a single monomial `X^α` is monotone in the exponent: if `α ≤ β`, then
`(I : X^α) ≤ (I : X^β)`. -/
theorem colon_singleton_monomial_mono (I : Ideal (MvPolynomial V K)) {α β : V →₀ ℕ}
    (h : α ≤ β) :
    I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) ≤
      I.colon ({MvPolynomial.monomial β (1 : K)} : Set (MvPolynomial V K)) := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le h
  intro r hr
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hr ⊢
  have hmul : MvPolynomial.monomial (α + γ) (1 : K) =
      MvPolynomial.monomial α (1 : K) * MvPolynomial.monomial γ (1 : K) := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmul, ← mul_assoc]
  exact I.mul_mem_right _ hr

/-- Iterated colon by two monomials equals colon by their product. -/
theorem colon_singleton_monomial_colon_singleton_monomial
    (I : Ideal (MvPolynomial V K)) (α β : V →₀ ℕ) :
    (I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K))).colon
        ({MvPolynomial.monomial β (1 : K)} : Set (MvPolynomial V K)) =
      I.colon ({MvPolynomial.monomial (α + β) (1 : K)} : Set (MvPolynomial V K)) := by
  ext r
  simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  have hmul : MvPolynomial.monomial (α + β) (1 : K) =
      MvPolynomial.monomial α (1 : K) * MvPolynomial.monomial β (1 : K) := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hmul, mul_comm (MvPolynomial.monomial α (1 : K)), ← mul_assoc]

private lemma iInf_colon_singleton_monomial_le_colon_singleton
    (I : Ideal (MvPolynomial V K)) (f : MvPolynomial V K) :
    (⨅ α ∈ f.support,
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K))) ≤
      I.colon ({f} : Set (MvPolynomial V K)) := by
  intro r hr
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  rw [MvPolynomial.as_sum f, Finset.mul_sum]
  refine I.sum_mem fun α hα ↦ ?_
  have hrα : r ∈ I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) := by
    have := Ideal.mem_iInf.mp hr α
    exact Ideal.mem_iInf.mp this hα
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hrα
  have heq : MvPolynomial.monomial α (f.coeff α) =
      MvPolynomial.monomial α (1 : K) * MvPolynomial.C (f.coeff α) := by
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]
  rw [heq, ← mul_assoc]
  exact I.mul_mem_right _ hrα

private lemma isPrime_inf_finset_le {ι : Type*} (s : Finset ι)
    {P : Ideal (MvPolynomial V K)} (hP : P.IsPrime)
    (J : ι → Ideal (MvPolynomial V K))
    (hle : (⨅ i ∈ s, J i) ≤ P) :
    ∃ i ∈ s, J i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    apply hP.ne_top
    rw [← top_le_iff]
    refine le_trans ?_ hle
    exact le_iInf fun i ↦ le_iInf fun hi ↦ False.elim (Finset.notMem_empty i hi)
  | @insert a s ha ih =>
    have hsplit : (⨅ i ∈ insert a s, J i) = J a ⊓ (⨅ i ∈ s, J i) := by
      simp [Finset.mem_insert, iInf_or, iInf_inf_eq]
    rw [hsplit] at hle
    rcases hP.inf_le.mp hle with hJa | hrest
    · exact ⟨a, Finset.mem_insert_self a s, hJa⟩
    · obtain ⟨i, hi, hJi⟩ := ih hrest
      exact ⟨i, Finset.mem_insert_of_mem hi, hJi⟩

private lemma weight_one_eq_expDeg (α : V →₀ ℕ) : (Finsupp.weight 1) α = expDeg α := by
  simp [Finsupp.weight, Finsupp.linearCombination, expDeg_def, Finsupp.sum]

/-- If `I` is a monomial ideal over `[Finite V]` and `I.colon {f} = P` for a prime ideal `P` and
homogeneous polynomial `f` of degree `k`, then `I.colon {X^α} = P` for some exponent `α` of degree
`k`. -/
theorem exists_monomial_colon_of_homogeneous_colon [Finite V]
    {I P : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hP : P.IsPrime)
    {k : ℕ} {f : MvPolynomial V K}
    (hf_hom : f ∈ MvPolynomial.homogeneousSubmodule V K k)
    (hcol : I.colon ({f} : Set (MvPolynomial V K)) = P) :
    ∃ α : V →₀ ℕ, expDeg α = k ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P := by
  have hP_ass : P ∈ associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I) := by
    rw [← Ideal.ideal_associatedPrimes_eq_quotient, Submodule.AssociatePrimes.mem_iff,
      Submodule.isAssociatedPrime_iff]
    exact ⟨hP, f, hcol.symm⟩
  have hP_eq : P = MvPolynomial.coordVarIdeal K {v : V | MvPolynomial.X v ∈ P} :=
    hI.eq_coordVarIdeal_of_isAssociatedPrime hP_ass
  have hle_all : ∀ α ∈ f.support,
      P ≤ I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) := by
    intro α hα
    rw [hP_eq, MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨v, hvP, rfl⟩
    have hv_col : MvPolynomial.X v ∈ I.colon ({f} : Set (MvPolynomial V K)) := hcol.symm ▸ hvP
    rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X] at hv_col
    have hsupp : Finsupp.single v 1 + α ∈
        (MvPolynomial.monomial (Finsupp.single v 1) (1 : K) * f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hα
    have hmonI := hI.mem_iff.mp hv_col _ hsupp
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
    exact hmonI
  have hinf_le : (⨅ α ∈ f.support,
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K))) ≤ P :=
    (iInf_colon_singleton_monomial_le_colon_singleton I f).trans (le_of_eq hcol)
  obtain ⟨α, hα_supp, hα_le⟩ := isPrime_inf_finset_le f.support hP _ hinf_le
  rw [MvPolynomial.mem_homogeneousSubmodule] at hf_hom
  have hdeg : expDeg α = k := by
    rw [← weight_one_eq_expDeg]
    exact hf_hom (MvPolynomial.mem_support_iff.mp hα_supp)
  exact ⟨α, hdeg, le_antisymm hα_le (hle_all α hα_supp)⟩

/-- Monomial colon characterization of `vNumberAt` for monomial ideals over finite variable sets. -/
theorem vNumberAt_eq_sInf_monomial [Finite V]
    {I P : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hP : P.IsPrime) :
    vNumberAt I P = sInf {k : ℕ | ∃ α : V →₀ ℕ, expDeg α = k ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P} := by
  by_cases hne : {k : ℕ | ∃ α : V →₀ ℕ, expDeg α = k ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P}.Nonempty
  · apply le_antisymm
    · apply csInf_le_csInf (OrderBot.bddBelow _) hne
      rintro k ⟨α, rfl, hcol⟩
      exact ⟨MvPolynomial.monomial α 1, monomial_one_mem_homogeneousSubmodule α, hcol⟩
    · have hne' : {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
          I.colon ({f} : Set (MvPolynomial V K)) = P}.Nonempty := by
        obtain ⟨k, α, rfl, hcol⟩ := hne
        exact ⟨expDeg α, MvPolynomial.monomial α 1, monomial_one_mem_homogeneousSubmodule α, hcol⟩
      apply csInf_le_csInf (OrderBot.bddBelow _) hne'
      rintro k ⟨f, hf_hom, hcol⟩
      exact exists_monomial_colon_of_homogeneous_colon hI hP hf_hom hcol
  · have hemp2 : {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
        I.colon ({f} : Set (MvPolynomial V K)) = P} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨f, hf_hom, hcol⟩
      exact hne ⟨k, exists_monomial_colon_of_homogeneous_colon hI hP hf_hom hcol⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [vNumberAt_def, hemp2, hne]

/-- Monomial colon characterization of `vNumber` for monomial ideals over finite variable sets. -/
theorem vNumber_eq_sInf_monomial [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    vNumber I = sInf {k : ℕ | ∃ P ∈ I.associatedPrimes, ∃ α : V →₀ ℕ, expDeg α = k ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P} := by
  by_cases hne : {k : ℕ | ∃ P ∈ I.associatedPrimes, ∃ α : V →₀ ℕ, expDeg α = k ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P}.Nonempty
  · apply le_antisymm
    · apply csInf_le_csInf (OrderBot.bddBelow _) hne
      rintro k ⟨P, hP, α, rfl, hcol⟩
      exact ⟨P, hP, MvPolynomial.monomial α 1, monomial_one_mem_homogeneousSubmodule α, hcol⟩
    · have hne' : {k : ℕ | ∃ P ∈ I.associatedPrimes,
          ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
            I.colon ({f} : Set (MvPolynomial V K)) = P}.Nonempty := by
        obtain ⟨k, P, hP, α, rfl, hcol⟩ := hne
        exact ⟨expDeg α, P, hP, MvPolynomial.monomial α 1,
          monomial_one_mem_homogeneousSubmodule α, hcol⟩
      apply csInf_le_csInf (OrderBot.bddBelow _) hne'
      rintro k ⟨P, hP, f, hf_hom, hcol⟩
      obtain ⟨α, hdeg, hα_col⟩ := exists_monomial_colon_of_homogeneous_colon hI hP.1 hf_hom hcol
      exact ⟨P, hP, α, hdeg, hα_col⟩
  · have hemp2 : {k : ℕ | ∃ P ∈ I.associatedPrimes,
        ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k,
          I.colon ({f} : Set (MvPolynomial V K)) = P} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨P, hP, f, hf_hom, hcol⟩
      obtain ⟨α, hdeg, hα_col⟩ := exists_monomial_colon_of_homogeneous_colon hI hP.1 hf_hom hcol
      exact hne ⟨k, P, hP, α, hdeg, hα_col⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [vNumber_def, hemp2, hne]

/-- Every proper monomial ideal `I` over `[Field K] [Finite V]` admits an associated prime `P` and
a monomial `X^α` of degree `v(I)` with `(I : X^α) = P`. -/
theorem exists_monomial_colon_eq_of_vNumber [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hItop : I ≠ ⊤) :
    ∃ P ∈ I.associatedPrimes, ∃ α : V →₀ ℕ, expDeg α = vNumber I ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P := by
  have hne : (I.associatedPrimes).Nonempty := by
    rw [Ideal.ideal_associatedPrimes_eq_quotient]
    have : IsNoetherian (MvPolynomial V K) (MvPolynomial V K ⧸ I) := isNoetherian_quotient I
    have : Nontrivial (MvPolynomial V K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
    exact associatedPrimes.nonempty (MvPolynomial V K) (MvPolynomial V K ⧸ I)
  obtain ⟨P₀, hP₀⟩ := hne
  obtain ⟨⟨T₀, rfl⟩, α₀, hα₀⟩ := hI.exists_monomial_colon_eq_of_mem_associatedPrimes hP₀
  have hset_ne : {k : ℕ | ∃ P ∈ I.associatedPrimes, ∃ α : V →₀ ℕ, expDeg α = k ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P}.Nonempty :=
    ⟨expDeg α₀, MvPolynomial.coordVarIdeal K T₀, hP₀, α₀, rfl, hα₀⟩
  rw [vNumber_eq_sInf_monomial hI]
  exact Nat.sInf_mem hset_ne

/-- If `P ∈ I.associatedPrimes` for a monomial ideal `I`, there exists a monomial `X^α` of degree
`v_P(I)` with `(I : X^α) = P`. -/
theorem exists_monomial_colon_eq_of_vNumberAt [Finite V]
    {I P : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hP : P ∈ I.associatedPrimes) :
    ∃ α : V →₀ ℕ, expDeg α = vNumberAt I P ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P := by
  obtain ⟨_, α₀, hα₀⟩ := hI.exists_monomial_colon_eq_of_mem_associatedPrimes hP
  have hset_ne : {k : ℕ | ∃ α : V →₀ ℕ, expDeg α = k ∧
      I.colon ({MvPolynomial.monomial α (1 : K)} : Set (MvPolynomial V K)) = P}.Nonempty :=
    ⟨expDeg α₀, α₀, rfl, hα₀⟩
  rw [vNumberAt_eq_sInf_monomial hI hP.1]
  exact Nat.sInf_mem hset_ne

/-- Monomial characterization of the initial degree `minGenDegree I` for monomial ideals. -/
theorem minGenDegree_eq_sInf_monomial
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    minGenDegree I =
      sInf {k : ℕ | ∃ α : V →₀ ℕ, expDeg α = k ∧ MvPolynomial.monomial α (1 : K) ∈ I} := by
  by_cases hne : {k : ℕ | ∃ α : V →₀ ℕ, expDeg α = k ∧ MvPolynomial.monomial α (1 : K) ∈ I}.Nonempty
  · apply le_antisymm
    · apply csInf_le_csInf (OrderBot.bddBelow _) hne
      rintro k ⟨α, rfl, hα⟩
      exact ⟨MvPolynomial.monomial α 1, monomial_one_mem_homogeneousSubmodule α,
        mt MvPolynomial.monomial_eq_zero.mp one_ne_zero, hα⟩
    · have hne' :
          {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k, f ≠ 0 ∧ f ∈ I}.Nonempty := by
        obtain ⟨k, α, rfl, hα⟩ := hne
        exact ⟨expDeg α, MvPolynomial.monomial α 1, monomial_one_mem_homogeneousSubmodule α,
          mt MvPolynomial.monomial_eq_zero.mp one_ne_zero, hα⟩
      apply csInf_le_csInf (OrderBot.bddBelow _) hne'
      rintro k ⟨f, hf_hom, hf_ne, hfI⟩
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hf_ne
      rw [MvPolynomial.mem_homogeneousSubmodule] at hf_hom
      refine ⟨α, ?_, hI.mem_iff.mp hfI α hα⟩
      rw [← weight_one_eq_expDeg]
      exact hf_hom (MvPolynomial.mem_support_iff.mp hα)
  · have hemp2 :
        {k : ℕ | ∃ f ∈ MvPolynomial.homogeneousSubmodule V K k, f ≠ 0 ∧ f ∈ I} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨f, hf_hom, hf_ne, hfI⟩
      obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hf_ne
      rw [MvPolynomial.mem_homogeneousSubmodule] at hf_hom
      have hdeg : expDeg α = k := by
        rw [← weight_one_eq_expDeg]
        exact hf_hom (MvPolynomial.mem_support_iff.mp hα)
      exact hne ⟨k, α, hdeg, hI.mem_iff.mp hfI α hα⟩
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [minGenDegree_def, hemp2, hne]

/-- Every nonzero monomial ideal `I` contains a monic monomial of degree `minGenDegree I`. -/
theorem exists_monomial_mem_of_minGenDegree
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hI0 : I ≠ ⊥) :
    ∃ α : V →₀ ℕ, expDeg α = minGenDegree I ∧ MvPolynomial.monomial α (1 : K) ∈ I := by
  have hex : ∃ f ∈ I, f ≠ 0 := by
    by_contra! hall
    exact hI0 ((Submodule.eq_bot_iff I).mpr hall)
  obtain ⟨f, hfI, hf_ne⟩ := hex
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hf_ne
  have hset_ne : {k : ℕ | ∃ α : V →₀ ℕ, expDeg α = k ∧
      MvPolynomial.monomial α (1 : K) ∈ I}.Nonempty :=
    ⟨expDeg α₀, α₀, rfl, hI.mem_iff.mp hfI α₀ hα₀⟩
  rw [minGenDegree_eq_sInf_monomial hI]
  exact Nat.sInf_mem hset_ne

/-- The initial degree `minGenDegree I` is at most the degree of any monic monomial in `I`. -/
theorem minGenDegree_le_of_monomial_mem
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) {α : V →₀ ℕ}
    (hα : MvPolynomial.monomial α (1 : K) ∈ I) :
    minGenDegree I ≤ expDeg α := by
  rw [minGenDegree_eq_sInf_monomial hI]
  exact Nat.sInf_le ⟨α, rfl, hα⟩

/-- For any nonzero monomial ideal `I`, `α(I^n) = n * α(I)`. -/
theorem minGenDegree_pow
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hI0 : I ≠ ⊥) (n : ℕ) :
    minGenDegree (I ^ n) = n * minGenDegree I := by
  have hIn_mon : MvPolynomial.IsMonomialIdeal (I ^ n) := hI.pow n
  have hIn0 : I ^ n ≠ ⊥ := pow_ne_zero n hI0
  apply le_antisymm
  · obtain ⟨α, hdeg, hα⟩ := exists_monomial_mem_of_minGenDegree hI hI0
    have hpow : MvPolynomial.monomial (n • α) (1 : K) ∈ I ^ n := by
      have heq : MvPolynomial.monomial (n • α) (1 : K) =
          (MvPolynomial.monomial α (1 : K)) ^ n := by
        rw [MvPolynomial.monomial_pow, one_pow]
      rw [heq]
      exact Ideal.pow_mem_pow hα n
    refine (minGenDegree_le_of_monomial_mem hIn_mon hpow).trans_eq ?_
    rw [expDeg_nsmul, hdeg]
  · obtain ⟨δ, hdeg, hδ⟩ := exists_monomial_mem_of_minGenDegree hIn_mon hIn0
    rw [← hdeg]
    have hδ_up : δ ∈ MvPolynomial.monomialUpperSet (I ^ n) :=
      MvPolynomial.mem_monomialUpperSet_iff.mpr hδ
    obtain ⟨f, hf_mem, hsum_le⟩ := (hI.mem_monomialUpperSet_pow_iff (t := n)).mp hδ_up
    have hle_sum : ∑ j : Fin n, expDeg (f j) ≤ expDeg δ := by
      calc ∑ j : Fin n, expDeg (f j)
          = expDeg (∑ j ∈ (Finset.univ : Finset (Fin n)), f j) := by
            induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
        _ ≤ expDeg δ := expDeg_le_expDeg_of_le hsum_le
    have heach : ∀ j : Fin n, minGenDegree I ≤ expDeg (f j) := fun j ↦
      minGenDegree_le_of_monomial_mem hI (MvPolynomial.mem_monomialUpperSet_iff.mp (hf_mem j))
    calc n * minGenDegree I
        = ∑ _j ∈ (Finset.univ : Finset (Fin n)), minGenDegree I := by simp
      _ ≤ ∑ j : Fin n, expDeg (f j) := Finset.sum_le_sum fun j _ ↦ heach j
      _ ≤ expDeg δ := hle_sum

end MonomialColonAndInitialDegree

/-! ### 3. Characterization of $\mathfrak{m}$-primary monomial ideals -/

private lemma ker_constantCoeff_eq_idealOfVars (V K : Type*) [Field K] :
    RingHom.ker (MvPolynomial.constantCoeff (σ := V) (R := K)) =
      MvPolynomial.idealOfVars V K := by
  classical
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · rw [RingHom.mem_ker] at hf
    change f.coeff 0 = 0 at hf
    rw [MvPolynomial.as_sum f]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.mp hm hf
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm0
    have hm_decomp : m = Finsupp.single v 1 + (m - Finsupp.single v 1) := by
      ext u
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases huv : u = v
      · subst huv
        have hpos : 1 ≤ m u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
        simp [hpos]
      · simp [huv]
    have hmul : MvPolynomial.monomial m (f.coeff m) =
        MvPolynomial.X v * MvPolynomial.monomial (m - Finsupp.single v 1) (f.coeff m) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, ← hm_decomp]
    rw [hmul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self v))
  · rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    simp [RingHom.mem_ker]

/-- Over `[Field K]`, the homogeneous maximal ideal `idealOfVars V K` is maximal. -/
theorem isMaximal_idealOfVars (V K : Type*) [Field K] :
    (MvPolynomial.idealOfVars V K).IsMaximal := by
  rw [← ker_constantCoeff_eq_idealOfVars]
  exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨MvPolynomial.C c, by simp⟩

section MPrimaryCharacterization

variable {V K : Type*} [Field K]

/-- Over `[Field K]`, a monomial ideal `I` is $\mathfrak{m}$-primary iff `I ≠ ⊤` and every
variable has a positive power in `I`. -/
theorem isMPrimaryMonomialIdeal_iff_purePowers
    {I : Ideal (MvPolynomial V K)} :
    IsMPrimaryMonomialIdeal I ↔
      MvPolynomial.IsMonomialIdeal I ∧ I ≠ ⊤ ∧
        ∀ v : V, ∃ a : ℕ, 0 < a ∧ (MvPolynomial.X v : MvPolynomial V K) ^ a ∈ I := by
  classical
  constructor
  · rintro ⟨hI, hprim, hrad⟩
    refine ⟨hI, hprim.1, fun v ↦ ?_⟩
    have hv_rad : (MvPolynomial.X v : MvPolynomial V K) ∈ I.radical := by
      rw [hrad]
      exact Ideal.subset_span (Set.mem_range_self v)
    obtain ⟨a, ha⟩ := Ideal.mem_radical_iff.mp hv_rad
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · simp only [pow_zero] at ha
      exact absurd (Ideal.eq_top_of_isUnit_mem I ha isUnit_one) hprim.1
    · exact ⟨a, ha_pos, ha⟩
  · rintro ⟨hI, hItop, hpure⟩
    have hrad : I.radical = MvPolynomial.idealOfVars V K := by
      refine le_antisymm ?_ ?_
      · intro f hf
        obtain ⟨n, hfn⟩ := Ideal.mem_radical_iff.mp hf
        have hprime : (MvPolynomial.idealOfVars V K).IsPrime :=
          (isMaximal_idealOfVars V K).isPrime
        refine hprime.mem_of_pow_mem n ?_
        rw [← ker_constantCoeff_eq_idealOfVars, RingHom.mem_ker]
        change (f ^ n).coeff 0 = 0
        by_contra hc
        have h0_supp : (0 : V →₀ ℕ) ∈ (f ^ n).support :=
          MvPolynomial.mem_support_iff.mpr hc
        have h1I : (1 : MvPolynomial V K) ∈ I := by
          simpa using hI.mem_iff.mp hfn 0 h0_supp
        exact hItop (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)
      · rw [MvPolynomial.idealOfVars, Ideal.span_le]
        rintro _ ⟨v, rfl⟩
        obtain ⟨a, _, ha⟩ := hpure v
        exact Ideal.mem_radical_iff.mpr ⟨a, ha⟩
    refine ⟨hI, Ideal.isPrimary_of_isMaximal_radical (hrad ▸ isMaximal_idealOfVars V K), hrad⟩

/-- An $\mathfrak{m}$-primary monomial ideal over `[Finite V] [Nonempty V]` is nonzero and
proper, and has `{idealOfVars V K}` as its sole associated prime. -/
theorem IsMPrimaryMonomialIdeal.ne_bot [Nonempty V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) : I ≠ ⊥ := by
  intro hbot
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : (MvPolynomial.X v : MvPolynomial V K) ∈ I.radical := by
    rw [hI.2.2]
    exact Ideal.subset_span (Set.mem_range_self v)
  obtain ⟨a, ha⟩ := Ideal.mem_radical_iff.mp hv
  rw [hbot, Submodule.mem_bot] at ha
  exact pow_ne_zero a (MvPolynomial.X_ne_zero v) ha

theorem IsMPrimaryMonomialIdeal.ne_top
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) : I ≠ ⊤ :=
  hI.2.1.1

theorem IsMPrimaryMonomialIdeal.associatedPrimes_eq [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) :
    I.associatedPrimes = {MvPolynomial.idealOfVars V K} := by
  rw [Ideal.ideal_associatedPrimes_eq_quotient,
    associatedPrimes.eq_singleton_of_isPrimary (I := I) hI.2.1, hI.2.2]

theorem IsMPrimaryMonomialIdeal.pow
    {I : Ideal (MvPolynomial V K)} (hI : IsMPrimaryMonomialIdeal I) {n : ℕ} (hn : 1 ≤ n) :
    IsMPrimaryMonomialIdeal (I ^ n) := by
  obtain ⟨hImon, _, hpure⟩ := isMPrimaryMonomialIdeal_iff_purePowers.mp hI
  rw [isMPrimaryMonomialIdeal_iff_purePowers]
  have hpow_ne_top : I ^ n ≠ ⊤ := by
    intro htop
    exact hI.ne_top (top_le_iff.mp (htop ▸ Ideal.pow_le_self (by omega)))
  refine ⟨hImon.pow n, hpow_ne_top, fun v ↦ ?_⟩
  obtain ⟨a, ha_pos, ha⟩ := hpure v
  refine ⟨a * n, Nat.mul_pos ha_pos (by omega), ?_⟩
  rw [pow_mul]
  exact Ideal.pow_mem_pow ha n

/-! ### 4. Lower and upper bounds on the $v$-number (Propositions 2.10 and 2.11) -/

/-- Local initial-degree lower bound: for any nonzero proper monomial ideal `I` and any
`P ∈ Ass(I)`, `v_P(I) ≥ α(I) - 1`. -/
theorem minGenDegree_sub_one_le_vNumberAt [Finite V]
    {I P : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hI0 : I ≠ ⊥)
    (hP : P ∈ I.associatedPrimes) :
    minGenDegree I - 1 ≤ vNumberAt I P := by
  obtain ⟨α, hdeg, hcol⟩ := exists_monomial_colon_eq_of_vNumberAt hI hP
  have hP_ne_bot : P ≠ ⊥ := by
    intro hP0
    have hle : I ≤ P := by
      intro x hx
      rw [← hcol, Submodule.mem_colon_singleton, smul_eq_mul]
      exact I.mul_mem_right _ hx
    exact hI0 (le_bot_iff.mp (hP0 ▸ hle))
  have hP_eq : P = MvPolynomial.coordVarIdeal K {v : V | MvPolynomial.X v ∈ P} :=
    hI.eq_coordVarIdeal_of_isAssociatedPrime (Ideal.ideal_associatedPrimes_eq_quotient I ▸ hP)
  have hex_v : ∃ v : V, MvPolynomial.X v ∈ P := by
    by_contra! hall
    apply hP_ne_bot
    rw [hP_eq]
    have hemp : {v : V | (MvPolynomial.X v : MvPolynomial V K) ∈ P} = ∅ :=
      Set.eq_empty_of_forall_notMem hall
    rw [hemp, MvPolynomial.coordVarIdeal_empty]
  obtain ⟨v, hvP⟩ := hex_v
  have hv_col : MvPolynomial.X v ∈ I.colon ({MvPolynomial.monomial α (1 : K)} : Set _) :=
    hcol.symm ▸ hvP
  rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul] at hv_col
  have hle := minGenDegree_le_of_monomial_mem hI hv_col
  rw [expDeg_add, expDeg_single, hdeg] at hle
  omega

/-- Global initial-degree lower bound: for any nonzero proper monomial ideal `I`,
`v(I) ≥ α(I) - 1`. -/
theorem minGenDegree_sub_one_le_vNumber [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hI0 : I ≠ ⊥)
    (hItop : I ≠ ⊤) :
    minGenDegree I - 1 ≤ vNumber I := by
  obtain ⟨P, hP, α, hdeg, hcol⟩ := exists_monomial_colon_eq_of_vNumber hI hItop
  have hle_at : vNumberAt I P ≤ vNumber I := by
    rw [vNumberAt_eq_sInf_monomial hI hP.1]
    exact Nat.sInf_le ⟨α, hdeg, hcol⟩
  exact (minGenDegree_sub_one_le_vNumberAt hI hI0 hP).trans hle_at

/-- Colon upper bound on the $v$-number: for any monomial ideal `I` and monomial `X^γ ∉ I`,
`v(I) ≤ v(I : X^γ) + deg(X^γ)`. -/
theorem vNumber_le_vNumber_colon_add_deg [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) {γ : V →₀ ℕ}
    (hγ : MvPolynomial.monomial γ (1 : K) ∉ I) :
    vNumber I ≤
      vNumber (I.colon ({MvPolynomial.monomial γ (1 : K)} : Set (MvPolynomial V K))) +
        expDeg γ := by
  set J := I.colon ({MvPolynomial.monomial γ (1 : K)} : Set (MvPolynomial V K))
  have hJ_mon : MvPolynomial.IsMonomialIdeal J := hI.isMonomialIdeal_colon_singleton_monomial γ
  have hJ_ne_top : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial V K) ∈ J := htop ▸ Submodule.mem_top
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
    exact hγ h1
  obtain ⟨P, hPJ, δ, hdeg, hδ_col⟩ := exists_monomial_colon_eq_of_vNumber hJ_mon hJ_ne_top
  rw [Ideal.ideal_associatedPrimes_eq_quotient] at hPJ
  have hP_prime : P.IsPrime := hPJ.1
  have hcol_prod : I.colon ({MvPolynomial.monomial (γ + δ) (1 : K)} : Set (MvPolynomial V K)) =
      P := by
    rw [← colon_singleton_monomial_colon_singleton_monomial I γ δ]
    exact hδ_col
  have hP_ass : P ∈ I.associatedPrimes := by
    rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    exact ⟨hP_prime, MvPolynomial.monomial (γ + δ) 1, hcol_prod.symm⟩
  rw [vNumber_eq_sInf_monomial hI]
  have hmem : vNumber J + expDeg γ ∈
      {k : ℕ | ∃ P ∈ I.associatedPrimes, ∃ α : V →₀ ℕ,
        expDeg α = k ∧ I.colon ({MvPolynomial.monomial α (1 : K)} : Set _) = P} := by
    refine ⟨P, hP_ass, γ + δ, ?_, hcol_prod⟩
    rw [expDeg_add, hdeg, Nat.add_comm]
  exact Nat.sInf_le hmem

end MPrimaryCharacterization


end Papers.arxiv_2308_08604
