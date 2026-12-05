module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keenan J. A. Down, Pedro A. M. Mediano, "A
   Logarithmic Decomposition for Information", arXiv:2305.07554 (v1),
   https://arxiv.org/abs/2305.07554v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Papers.arxiv_2305_07554.ComplexAndLoss

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Interior Entropy Loss, Möbius Inversion, Signed Measure Space, and Logarithmic Product Identity

Formalizes the interior loss $\Lint$ and its foundational algebraic, measure-theoretic, and
boundary-vanishing properties from Section III of *A Logarithmic Decomposition for Information*
(`arXiv:2305.07554v1`): recursive and inclusion-exclusion definitions of $\Lint$, Möbius inversion
between $L$ and $\Lint$, the finite signed measure space $(\Delta(\Omega), \Sigma, \Lint)$, the
alternating logarithm-of-product identity $\Lint(p_1, \dots, p_n) = \sum_{k=1}^n (-1)^{n-k}
\log(A_k)$ for $n \ge 2$, and vanishing of $\Lint$ as any argument approaches $0$.

## Main declarations

- `Papers.arxiv_2305_07554.interiorLoss`,
  `Papers.arxiv_2305_07554.interiorLoss_singleton`,
  `Papers.arxiv_2305_07554.interiorLoss_eq_totalLoss_sub_sum_ssubsets`,
  `Papers.arxiv_2305_07554.totalLoss_eq_sum_powerset_interiorLoss`:
  interior loss $\Lint$, vanishing on singletons, recursive definition, and Möbius inversion
  identities.
- `Papers.arxiv_2305_07554.interiorLossSet`,
  `Papers.arxiv_2305_07554.interiorLossSignedMeasure`,
  `Papers.arxiv_2305_07554.interiorLossSignedMeasure_apply`,
  `Papers.arxiv_2305_07554.totalLoss_partition_eq_interiorLossSet_sdiff`:
  the finite signed measure $\Lint$ on $\Delta(\Omega)$ constructed as a canonical
  `MeasureTheory.SignedMeasure` and the geometric form of the partition law.
- `Papers.arxiv_2305_07554.sigmaTerm`, `Papers.arxiv_2305_07554.prodSigmaCard`,
  `Papers.arxiv_2305_07554.tupleInteriorLoss`,
  `Papers.arxiv_2305_07554.interiorLoss_eq_sum_alternating_log_prodSigmaCard`,
  `Papers.arxiv_2305_07554.tupleInteriorLoss_eq_sum_alternating_log_prodSigmaCard`:
  $\sigma(T) = (\sum_{i \in T} p_i)^{\sum_{i \in T} p_i}$, $A_k = \prod_{|S|=k} \sigma(S)$, and
  the interior loss identity $\Lint(p_1, \dots, p_n) = \sum_{k=1}^n (-1)^{n-k} \log(A_k)$ for
  $n \ge 2$.
- `Papers.arxiv_2305_07554.interiorLoss_eq_zero_of_mem_eq_zero`,
  `Papers.arxiv_2305_07554.tupleInteriorLoss_snoc_zero`,
  `Papers.arxiv_2305_07554.tendsto_tupleInteriorLoss_snoc_zero`,
  `Papers.arxiv_2305_07554.tendsto_tupleInteriorLoss_snoc_zero_right`:
  exact vanishing when any argument is $0$ and the limit $\lim_{x \to 0} \Lint(p_1, \dots, p_n, x)
  = 0$.

## Source correspondence

In `main.tex` (`arXiv:2305.07554v1`):
- Remark 3 (lines 252–254): `interiorLoss_singleton`, `interiorLossSet_openSimplex_singleton`.
- Definition 5 (lines 304–312, eq. 7): `interiorLoss`, `interiorLoss_def`,
  `interiorLoss_singleton`, `interiorLoss_eq_totalLoss_sub_sum_ssubsets`.
- Remark 6 (`\label{InclusionExclusionIdentities}`, lines 316–331,
  eqs. 8–9): `totalLoss_eq_sum_powerset_interiorLoss`,
  `totalLoss_eq_sum_closedSimplex_interiorLoss`, `interiorLoss_def`.
- Theorem 7 (`\label{LintSignedMeasure}`, lines 337–344): `interiorLossSet`,
  `interiorLossSet_empty`, `interiorLossSet_union_disjoint`, `interiorLossSignedMeasure`,
  `interiorLossSignedMeasure_apply`, `interiorLossSignedMeasure_empty`,
  `interiorLossSignedMeasure_union`, `interiorLossSignedMeasure_m_iUnion`.
- Lemma 8 (`\label{LEMMA_InteriorLossIdentity}`, lines 348–369, proof lines 855–879, eqs. 10–12,
  22–23): `sigmaTerm`, `prodSigmaCard`, `interiorLoss_eq_sum_alternating_sum_mul_log`,
  `interiorLoss_eq_sum_alternating_log_prodSigmaCard`,
  `tupleInteriorLoss_eq_sum_alternating_log_prodSigmaCard`.
- Lemma 9 (`\label{InteriorLossAt0}`, lines 373–380, proof lines 882–911, eq. 13):
  `interiorLoss_eq_zero_of_mem_eq_zero`, `tupleInteriorLoss_snoc_zero`,
  `tupleInteriorLoss_cons_zero`, `continuous_tupleInteriorLoss_snoc`,
  `tendsto_tupleInteriorLoss_snoc_zero`, `tendsto_tupleInteriorLoss_snoc_zero_right`.
- Lemma 22 geometric consequence (line 1049): `totalLoss_partition_eq_interiorLossSet_sdiff`.

## Formalization notes

- In Lemma 8 (`\label{LEMMA_InteriorLossIdentity}`, eq. 12), the alternating binomial cancellation
  $\sum_{k=1}^n (-1)^{n-k} \binom{n-1}{k-1} = 0$ (eq. 23) used in the proof requires $n \ge 2$
  (matching the $n \ge 2$ simplex condition of Definition 1 and Theorem 11). For $n = 1$,
  $L^\circ(p_1) = 0$ by Definition 5 whereas $\sum_{k=1}^1 (-1)^{1-k} \log(A_k) = p_1 \log p_1$,
  which is nonzero whenever $p_1 \in (0, 1)$ (see `tupleInteriorLoss_one_ne_log_prodSigmaCard`
  at $p_1 = 1/2$ and `## Formalization Notes` in `Papers/arxiv_2305_07554/README.md`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_07554

open scoped BigOperators ENNReal NNReal Function
open MeasureTheory Filter Topology

/-! ### Interior Loss, Möbius Inversion, and Signed Measure Space -/

section InteriorLossAndSignedMeasure

variable {ι Ω α : Type*}

/-- The **interior loss** $\Lint(T; p) = \sum_{S \subseteq T} (-1)^{|T| - |S|} L(S; p)$, defined as
the Möbius inversion of the total loss $L$ on the boolean lattice of subsets of $T$. -/
def interiorLoss (p : ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * totalLoss p S

/-- Definitional unfolding of `interiorLoss` (inclusion-exclusion formula). -/
lemma interiorLoss_def (p : ι → ℝ) (T : Finset ι) :
    interiorLoss p T = ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * totalLoss p S := rfl

/-- The interior loss of the empty set is zero: $\Lint(\varnothing) = 0$. -/
@[simp, grind =]
theorem interiorLoss_empty (p : ι → ℝ) : interiorLoss p ∅ = 0 := by
  simp [interiorLoss_def]

/-- The interior loss of any singleton is zero: $\Lint(\{\omega\}) = 0$. -/
@[simp, grind =]
theorem interiorLoss_singleton (p : ι → ℝ) (a : ι) : interiorLoss p {a} = 0 := by
  rw [interiorLoss_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  rw [totalLoss_eq_zero_of_card_le_one ((Finset.card_le_card hS).trans (by simp)), mul_zero]

/-- The interior loss vanishes on any subset $T$ with $|T| \le 1$. -/
theorem interiorLoss_eq_zero_of_card_le_one {p : ι → ℝ} {T : Finset ι} (hT : T.card ≤ 1) :
    interiorLoss p T = 0 := by
  rw [interiorLoss_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  rw [totalLoss_eq_zero_of_card_le_one ((Finset.card_le_card hS).trans hT), mul_zero]

/-- On a 2-element set $\{a, b\}$ ($a \neq b$), the interior loss coincides with the total loss:
$\Lint(p_a, p_b) = L(p_a, p_b)$. -/
theorem interiorLoss_pair [DecidableEq ι] (p : ι → ℝ) {a b : ι} (hab : a ≠ b) :
    interiorLoss p {a, b} = totalLoss p {a, b} := by
  rw [interiorLoss_def, Finset.sum_eq_single {a, b}]
  · simp
  · intro S hS hne
    rw [Finset.mem_powerset] at hS
    have hlt : S.card < ({a, b} : Finset ι).card :=
      Finset.card_lt_card (lt_of_le_of_ne hS hne)
    rw [Finset.card_pair hab] at hlt
    rw [totalLoss_eq_zero_of_card_le_one (Nat.le_of_lt_succ hlt), mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_powerset_self _)).elim

/-- Congruence of `interiorLoss` when two weight functions agree on $T$. -/
lemma interiorLoss_congr {p q : ι → ℝ} {T : Finset ι} (h : ∀ i ∈ T, p i = q i) :
    interiorLoss p T = interiorLoss q T := by
  rw [interiorLoss_def, interiorLoss_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset] at hS
  rw [totalLoss_congr fun i hi ↦ h i (hS hi)]

private lemma sum_alternating_powerset [DecidableEq ι] (W : Finset ι) :
    ∑ D ∈ W.powerset, (-1 : ℝ) ^ D.card = if W = ∅ then 1 else 0 := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert a W ha ih =>
    rw [ite_eq_right (Finset.insert_ne_empty a W),
      Finset.powerset_insert, Finset.sum_union]
    · have himg : (∑ D ∈ W.powerset.image (insert a), (-1 : ℝ) ^ D.card) =
          -(∑ D ∈ W.powerset, (-1 : ℝ) ^ D.card) := by
        rw [Finset.sum_image (fun D₁ hD₁ D₂ hD₂ hEq ↦ by
          rw [Finset.mem_coe, Finset.mem_powerset] at hD₁ hD₂
          have ha₁ : a ∉ D₁ := fun h ↦ ha (hD₁ h)
          have ha₂ : a ∉ D₂ := fun h ↦ ha (hD₂ h)
          rw [← Finset.erase_insert ha₁, hEq, Finset.erase_insert ha₂])]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun D hD ↦ ?_
        rw [Finset.mem_powerset] at hD
        have haD : a ∉ D := fun h ↦ ha (hD h)
        rw [Finset.card_insert_of_notMem haD, pow_succ]
        ring
      rw [himg, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro D hD₁ hD₂
      rw [Finset.mem_powerset] at hD₁
      rw [Finset.mem_image] at hD₂
      rcases hD₂ with ⟨E, _, rfl⟩
      exact ha (hD₁ (Finset.mem_insert_self a E))

private lemma sum_alternating_powerset_interval [DecidableEq ι] {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, (-1 : ℝ) ^ (S.card - U.card) =
      if U = T then 1 else 0 := by
  have hbij : (∑ S ∈ T.powerset with U ⊆ S, (-1 : ℝ) ^ (S.card - U.card)) =
      ∑ D ∈ (T \ U).powerset, (-1 : ℝ) ^ D.card := by
    refine Finset.sum_bij (fun S _ ↦ S \ U) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.1 le_rfl)
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, hEq]
    · intro D hD
      rw [Finset.mem_powerset] at hD
      have hdisj : Disjoint D U :=
        Finset.disjoint_of_subset_left hD Finset.sdiff_disjoint
      refine ⟨D ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hD.trans Finset.sdiff_subset) hUT), Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right hdisj
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.card_sdiff_of_subset hS.2]
  rw [hbij, sum_alternating_powerset]
  have hiff : T \ U = ∅ ↔ U = T :=
    ⟨fun h ↦ Finset.Subset.antisymm hUT (Finset.sdiff_eq_empty_iff_subset.mp h),
     fun h ↦ by subst h; simp⟩
  by_cases hEq : U = T
  · simp [hEq]
  · simp [hEq, hiff.not.mpr hEq]

/-- **Möbius inversion sum identity**: the total loss $L(T)$ equals the sum of interior losses
$\sum_{S \subseteq T} \Lint(S)$ over all subsets $S \subseteq T$. -/
theorem totalLoss_eq_sum_powerset_interiorLoss (p : ι → ℝ) (T : Finset ι) :
    totalLoss p T = ∑ S ∈ T.powerset, interiorLoss p S := by
  classical
  simp only [interiorLoss_def]
  have hswap : (∑ S ∈ T.powerset, ∑ U ∈ S.powerset,
      (-1 : ℝ) ^ (S.card - U.card) * totalLoss p U) =
      ∑ U ∈ T.powerset, (∑ S ∈ T.powerset with U ⊆ S, (-1 : ℝ) ^ (S.card - U.card)) *
        totalLoss p U := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨S, U⟩ hSU
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hSU ⊢
      exact ⟨hSU.2.trans hSU.1, hSU.1, hSU.2⟩
    · rintro ⟨S₁, U₁⟩ _ ⟨S₂, U₂⟩ _ h
      obtain ⟨hU, hS⟩ := Sigma.mk.inj_iff.mp h
      dsimp at hU hS
      subst hU
      obtain rfl := heq_iff_eq.mp hS
      rfl
    · rintro ⟨U, S⟩ hUS
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hUS ⊢
      exact ⟨⟨S, U⟩, ⟨hUS.2.1, hUS.2.2⟩, rfl⟩
    · rintro ⟨S, U⟩ _
      rfl
  rw [hswap]
  have hsingle : (∑ U ∈ T.powerset,
      (∑ S ∈ T.powerset with U ⊆ S, (-1 : ℝ) ^ (S.card - U.card)) * totalLoss p U) =
      totalLoss p T := by
    rw [Finset.sum_eq_single T]
    · rw [sum_alternating_powerset_interval le_rfl]
      simp
    · intro U hU hUT
      rw [Finset.mem_powerset] at hU
      rw [sum_alternating_powerset_interval hU]
      simp [hUT]
    · intro hT
      exact (hT (Finset.mem_powerset_self T)).elim
  exact hsingle.symm

/-- The total loss $L(T)$ equals the sum of interior losses $\sum_{S \in B(T)} \Lint(S)$ over the
closed simplex $B(T) = \mathcal{P}(T) \setminus \{\varnothing\}$. -/
theorem totalLoss_eq_sum_closedSimplex_interiorLoss [DecidableEq ι] (p : ι → ℝ) (T : Finset ι) :
    totalLoss p T = ∑ S ∈ closedSimplex T, interiorLoss p S := by
  rw [totalLoss_eq_sum_powerset_interiorLoss p T, closedSimplex_def,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset T), interiorLoss_empty, zero_add]

/-- **Recursive characterization of interior loss**: for every finite set $T$,
$\Lint(T) = L(T) - \sum_{S \subsetneq T} \Lint(S)$. -/
theorem interiorLoss_eq_totalLoss_sub_sum_ssubsets [DecidableEq ι] (p : ι → ℝ) (T : Finset ι) :
    interiorLoss p T = totalLoss p T - ∑ S ∈ T.ssubsets, interiorLoss p S := by
  rw [totalLoss_eq_sum_powerset_interiorLoss p T, Finset.ssubsets,
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T), add_sub_cancel_right]

/-- The interior loss set function $\Lint(S) = \sum_{b \in S} \Lint(b)$ on subsets
$S \subseteq \Delta(\Omega)$ of simplices. -/
def interiorLossSet (p : Ω → ℝ) (S : Finset (Finset Ω)) : ℝ :=
  ∑ b ∈ S, interiorLoss p b

/-- Definitional unfolding of `interiorLossSet`. -/
lemma interiorLossSet_def (p : Ω → ℝ) (S : Finset (Finset Ω)) :
    interiorLossSet p S = ∑ b ∈ S, interiorLoss p b := rfl

/-- The interior loss measure of the empty collection of simplices is zero:
$\Lint(\varnothing) = 0$. -/
@[simp, grind =]
theorem interiorLossSet_empty (p : Ω → ℝ) : interiorLossSet p ∅ = 0 := by
  simp [interiorLossSet_def]

/-- The interior loss measure of a singleton open simplex $\Bint(\{\omega\})$ is zero. -/
@[simp]
theorem interiorLossSet_openSimplex_singleton (p : Ω → ℝ) (ω : Ω) :
    interiorLossSet p (openSimplex ({ω} : Finset Ω)) = 0 := by
  simp [openSimplex_of_nonempty (Finset.singleton_nonempty ω), interiorLossSet_def]

/-- Finite additivity of `interiorLossSet` across disjoint subsets of simplices. -/
theorem interiorLossSet_union_disjoint [DecidableEq Ω] (p : Ω → ℝ)
    {S₁ S₂ : Finset (Finset Ω)} (h : Disjoint S₁ S₂) :
    interiorLossSet p (S₁ ∪ S₂) = interiorLossSet p S₁ + interiorLossSet p S₂ :=
  Finset.sum_union h

/-- Inclusion-exclusion for `interiorLossSet` on two subsets of simplices:
$\Lint(S_1 \cup S_2) = \Lint(S_1) + \Lint(S_2) - \Lint(S_1 \cap S_2)$. -/
theorem interiorLossSet_union [DecidableEq Ω] (p : Ω → ℝ) (S₁ S₂ : Finset (Finset Ω)) :
    interiorLossSet p (S₁ ∪ S₂) =
      interiorLossSet p S₁ + interiorLossSet p S₂ - interiorLossSet p (S₁ ∩ S₂) := by
  simp only [interiorLossSet_def]
  linarith [Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := interiorLoss p)]

/-- For $S_2 \subseteq S_1$, $\Lint(S_1 \setminus S_2) = \Lint(S_1) - \Lint(S_2)$. -/
theorem interiorLossSet_sdiff [DecidableEq Ω] (p : Ω → ℝ) {S₁ S₂ : Finset (Finset Ω)}
    (h : S₂ ⊆ S₁) :
    interiorLossSet p (S₁ \ S₂) = interiorLossSet p S₁ - interiorLossSet p S₂ := by
  simp only [interiorLossSet_def, Finset.sum_sdiff_eq_sub h]

/-- The interior loss measure of a closed simplex $B(T)$ equals the total loss $L(T)$. -/
@[simp, grind =]
theorem interiorLossSet_closedSimplex [DecidableEq Ω] (p : Ω → ℝ) (T : Finset Ω) :
    interiorLossSet p (closedSimplex T) = totalLoss p T :=
  (totalLoss_eq_sum_closedSimplex_interiorLoss p T).symm

/-- The interior loss measure of the entire complex $\Delta(\Omega)$ equals $L(\Omega)$. -/
@[simp]
theorem interiorLossSet_outcomeComplex [Fintype Ω] [DecidableEq Ω] (p : Ω → ℝ) :
    interiorLossSet p (outcomeComplex Ω) = totalLoss p Finset.univ :=
  interiorLossSet_closedSimplex p Finset.univ

/-- **Geometric form of the partition law**: for pairwise disjoint subsets $P_i$ ($i \in I$)
partitioning $\Omega$, the total loss of the block probabilities equals the $\Lint$-measure of
$\Delta(\Omega) \setminus \bigcup_{i \in I} B(P_i)$. -/
theorem totalLoss_partition_eq_interiorLossSet_sdiff [Fintype Ω] [DecidableEq Ω]
    (p : Ω → ℝ) {I : Finset α} (P : α → Finset Ω)
    (hdisj : (I : Set α).PairwiseDisjoint P) (hcover : I.biUnion P = Finset.univ) :
    totalLoss (fun i ↦ ∑ ω ∈ P i, p ω) I =
      interiorLossSet p (outcomeComplex Ω \ I.biUnion fun i ↦ closedSimplex (P i)) := by
  have hdisj_closed : (I : Set α).PairwiseDisjoint (fun i ↦ closedSimplex (P i)) :=
    fun i hi j hj hij ↦ disjoint_closedSimplex (hdisj hi hj hij)
  have hsub : (I.biUnion fun i ↦ closedSimplex (P i)) ⊆ outcomeComplex Ω :=
    Finset.biUnion_subset.mpr fun i _ ↦ closedSimplex_subset_outcomeComplex (P i)
  rw [totalLoss_partition_law p P hdisj, hcover, interiorLossSet_sdiff p hsub,
    interiorLossSet_outcomeComplex]
  congr 1
  rw [interiorLossSet_def, Finset.sum_biUnion hdisj_closed]
  exact Finset.sum_congr rfl fun i _ ↦ (interiorLossSet_closedSimplex p (P i)).symm

/-- **Signed measure on $\Delta(\Omega)$**: the canonical `MeasureTheory.SignedMeasure` on
`Finset Ω` (supported on $\Delta(\Omega)$) assigning mass $\Lint(b)$ to each atom
$b \in \Delta(\Omega)$. -/
def interiorLossSignedMeasure [Fintype Ω] [DecidableEq Ω] [MeasurableSpace (Finset Ω)]
    (p : Ω → ℝ) : SignedMeasure (Finset Ω) :=
  ∑ b ∈ outcomeComplex Ω, VectorMeasure.dirac b (interiorLoss p b)

/-- Definitional unfolding of `interiorLossSignedMeasure`. -/
lemma interiorLossSignedMeasure_def [Fintype Ω] [DecidableEq Ω] [MeasurableSpace (Finset Ω)]
    (p : Ω → ℝ) :
    interiorLossSignedMeasure p =
      ∑ b ∈ outcomeComplex Ω, VectorMeasure.dirac b (interiorLoss p b) := rfl

private lemma vectorMeasure_sum_apply {β : Type*} [MeasurableSpace β] (U : Finset β)
    (f : β → SignedMeasure β) (A : Set β) :
    (∑ b ∈ U, f b) A = ∑ b ∈ U, f b A := by
  induction U using Finset.cons_induction with
  | empty => simp
  | cons b U hb ih => simp [Finset.sum_cons, ih]

/-- On any subset $S \subseteq \Delta(\Omega)$ in a discrete measurable space on `Finset Ω`, the
signed measure `interiorLossSignedMeasure p` evaluates to $\sum_{b \in S} \Lint(b)$. -/
theorem interiorLossSignedMeasure_apply [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace (Finset Ω)] [MeasurableSingletonClass (Finset Ω)]
    (p : Ω → ℝ) {S : Finset (Finset Ω)} (hS : S ⊆ outcomeComplex Ω) :
    interiorLossSignedMeasure p (S : Set (Finset Ω)) = interiorLossSet p S := by
  have hmeas : MeasurableSet (S : Set (Finset Ω)) := S.measurableSet
  rw [interiorLossSignedMeasure_def, vectorMeasure_sum_apply, interiorLossSet_def]
  rw [← Finset.sum_subset hS]
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    exact VectorMeasure.dirac_apply_of_mem hmeas (Finset.mem_coe.mpr hb)
  · intro b _ hbS
    exact VectorMeasure.dirac_apply_of_notMem (Finset.mem_coe.not.mpr hbS)

/-- The signed measure $\Lint$ assigns zero to the empty set: $\Lint(\varnothing) = 0$. -/
theorem interiorLossSignedMeasure_empty [Fintype Ω] [DecidableEq Ω] [MeasurableSpace (Finset Ω)]
    (p : Ω → ℝ) :
    interiorLossSignedMeasure p (∅ : Set (Finset Ω)) = 0 :=
  VectorMeasure.empty _

/-- Finite additivity of the signed measure $\Lint$ across disjoint measurable sets in $\Sigma$. -/
theorem interiorLossSignedMeasure_union [Fintype Ω] [DecidableEq Ω] [MeasurableSpace (Finset Ω)]
    (p : Ω → ℝ) {A B : Set (Finset Ω)} (h : Disjoint A B)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    interiorLossSignedMeasure p (A ∪ B) =
      interiorLossSignedMeasure p A + interiorLossSignedMeasure p B :=
  VectorMeasure.of_union h hA hB

/-- Countable additivity (`HasSum`) of the signed measure $\Lint$ across pairwise disjoint countable
families in $\Sigma$. -/
theorem interiorLossSignedMeasure_m_iUnion [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace (Finset Ω)] (p : Ω → ℝ) {f : ℕ → Set (Finset Ω)}
    (hf₁ : ∀ i, MeasurableSet (f i)) (hf₂ : Pairwise (Disjoint on f)) :
    HasSum (fun i ↦ interiorLossSignedMeasure p (f i))
      (interiorLossSignedMeasure p (⋃ i, f i)) :=
  VectorMeasure.m_iUnion (interiorLossSignedMeasure p) hf₁ hf₂

end InteriorLossAndSignedMeasure

/-! ### Interior Loss Product Identity (Lemma 8) and Limit at Zero (Lemma 9) -/

section ProductIdentityAndZeroLimit

variable {ι : Type*}

/-- The power term $\sigma(S; p) = \left(\sum_{i \in S} p_i\right)^{\sum_{i \in S} p_i}$. -/
def sigmaTerm (p : ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ i ∈ S, p i) ^ (∑ i ∈ S, p i)

/-- Definitional unfolding of `sigmaTerm`. -/
lemma sigmaTerm_def (p : ι → ℝ) (S : Finset ι) :
    sigmaTerm p S = (∑ i ∈ S, p i) ^ (∑ i ∈ S, p i) := rfl

/-- For a nonempty set $S$ with strictly positive weights $p_i > 0$, $\sigma(S; p) > 0$. -/
lemma sigmaTerm_pos {p : ι → ℝ} {S : Finset ι} (hS : S.Nonempty) (hp : ∀ i ∈ S, 0 < p i) :
    0 < sigmaTerm p S :=
  Real.rpow_pos_of_pos (Finset.sum_pos hp hS) _

/-- For a nonempty set $S$ with strictly positive weights $p_i > 0$,
$\log \sigma(S; p) = \left(\sum_{i \in S} p_i\right) \log\left(\sum_{i \in S} p_i\right)$. -/
lemma log_sigmaTerm {p : ι → ℝ} {S : Finset ι} (hS : S.Nonempty) (hp : ∀ i ∈ S, 0 < p i) :
    Real.log (sigmaTerm p S) = (∑ i ∈ S, p i) * Real.log (∑ i ∈ S, p i) :=
  Real.log_rpow (Finset.sum_pos hp hS) _

/-- The product $A_k(T; p) = \prod_{S \subseteq T, |S| = k} \sigma(S; p)$ over all $k$-element
subsets of $T$. -/
def prodSigmaCard (p : ι → ℝ) (T : Finset ι) (k : ℕ) : ℝ :=
  ∏ S ∈ T.powersetCard k, sigmaTerm p S

/-- Definitional unfolding of `prodSigmaCard`. -/
lemma prodSigmaCard_def (p : ι → ℝ) (T : Finset ι) (k : ℕ) :
    prodSigmaCard p T k = ∏ S ∈ T.powersetCard k, sigmaTerm p S := rfl

/-- Tuple-indexed interior loss $\Lint(p_1, \dots, p_n)$ on $p : \mathrm{Fin}\,n \to \mathbb{R}$. -/
def tupleInteriorLoss (n : ℕ) (p : Fin n → ℝ) : ℝ :=
  interiorLoss p Finset.univ

/-- Definitional unfolding of `tupleInteriorLoss`. -/
lemma tupleInteriorLoss_def (n : ℕ) (p : Fin n → ℝ) :
    tupleInteriorLoss n p = interiorLoss p Finset.univ := rfl

/-- For $n \le 1$, $\Lint(p_1, \dots, p_n) = 0$. -/
theorem tupleInteriorLoss_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (p : Fin n → ℝ) :
    tupleInteriorLoss n p = 0 := by
  rw [tupleInteriorLoss_def]
  exact interiorLoss_eq_zero_of_card_le_one (by simpa using hn)

/-- At $n = 0$, $\Lint() = 0$. -/
@[simp, grind =]
theorem tupleInteriorLoss_zero (p : Fin 0 → ℝ) : tupleInteriorLoss 0 p = 0 :=
  tupleInteriorLoss_eq_zero_of_le_one (by decide) p

/-- At $n = 1$, $\Lint(p_1) = 0$. -/
@[simp, grind =]
theorem tupleInteriorLoss_one (p : Fin 1 → ℝ) : tupleInteriorLoss 1 p = 0 :=
  tupleInteriorLoss_eq_zero_of_le_one le_rfl p

/-- When $|T| \ge 2$, the alternating sum of any additive function $\sum_{i \in S} g(i)$ over all
subsets $S \subseteq T$ vanishes:
$\sum_{S \subseteq T} (-1)^{|T| - |S|} \sum_{i \in S} g(i) = 0$. -/
theorem sum_alternating_powerset_sum_eq_zero {T : Finset ι} (hT : 2 ≤ T.card) (g : ι → ℝ) :
    ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * (∑ i ∈ S, g i) = 0 := by
  classical
  have hswap : (∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) * (∑ i ∈ S, g i)) =
      ∑ i ∈ T, (∑ S ∈ T.powerset with i ∈ S, (-1 : ℝ) ^ (T.card - S.card)) * g i := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨S, i⟩ hSi
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hSi ⊢
      exact ⟨hSi.1 hSi.2, hSi.1, hSi.2⟩
    · rintro ⟨S₁, i₁⟩ _ ⟨S₂, i₂⟩ _ h
      obtain ⟨hi, hS⟩ := Sigma.mk.inj_iff.mp h
      dsimp at hi hS
      subst hi
      obtain rfl := heq_iff_eq.mp hS
      rfl
    · rintro ⟨i, S⟩ hiS
      simp only [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_filter] at hiS ⊢
      exact ⟨⟨S, i⟩, ⟨hiS.2.1, hiS.2.2⟩, rfl⟩
    · rintro ⟨S, i⟩ _
      rfl
  rw [hswap]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hinner : (∑ S ∈ T.powerset with i ∈ S, (-1 : ℝ) ^ (T.card - S.card)) = 0 := by
    have hbij : (∑ S ∈ T.powerset with i ∈ S, (-1 : ℝ) ^ (T.card - S.card)) =
        (-1 : ℝ) ^ (T.card - 1) * ∑ D ∈ (T.erase i).powerset, (-1 : ℝ) ^ D.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        exact Finset.mem_powerset.mpr (Finset.erase_subset_erase i hS.1)
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, hEq]
      · intro D hD
        rw [Finset.mem_powerset] at hD
        have hiD : i ∉ D := fun h ↦ Finset.notMem_erase i T (hD h)
        refine ⟨insert i D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset_iff.mpr ⟨hi, hD.trans (Finset.erase_subset i T)⟩),
          Finset.mem_insert_self i D⟩, Finset.erase_insert hiD⟩
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨i, hS.2⟩
        have hST : S.card ≤ T.card := Finset.card_le_card hS.1
        rw [Finset.card_erase_of_mem hS.2]
        have hpow : (-1 : ℝ) ^ (T.card - S.card) =
            (-1 : ℝ) ^ (T.card - 1) * (-1 : ℝ) ^ (S.card - 1) := by
          have hexp : (T.card - 1) = (T.card - S.card) + (S.card - 1) := by omega
          rw [hexp, pow_add, mul_assoc, ← pow_add,
            show (S.card - 1) + (S.card - 1) = 2 * (S.card - 1) by omega,
            pow_mul, neg_one_sq, one_pow, mul_one]
        exact hpow
    rw [hbij, sum_alternating_powerset]
    have hne : T.erase i ≠ ∅ := by
      intro hempty
      have hcard : (T.erase i).card = 0 := by simp [hempty]
      rw [Finset.card_erase_of_mem hi] at hcard
      omega
    simp [hne]
  rw [hinner, zero_mul]

/-- For any finite set $T$ with $|T| \ge 2$, the single-element $\sum_{i \in S} p_i \log p_i$ terms
cancel in the alternating sum, leaving
$\Lint(T; p) = \sum_{S \subseteq T} (-1)^{|T| - |S|} \left(\sum_{i \in S} p_i\right)
\log\left(\sum_{i \in S} p_i\right)$. -/
theorem interiorLoss_eq_sum_alternating_sum_mul_log {T : Finset ι} (hT : 2 ≤ T.card)
    (p : ι → ℝ) :
    interiorLoss p T =
      ∑ S ∈ T.powerset, (-1 : ℝ) ^ (T.card - S.card) *
        ((∑ i ∈ S, p i) * Real.log (∑ i ∈ S, p i)) := by
  simp only [interiorLoss_def, totalLoss_def, mul_sub, Finset.sum_sub_distrib]
  rw [sum_alternating_powerset_sum_eq_zero hT (fun i ↦ p i * Real.log (p i)), sub_zero]

/-- **Interior loss logarithmic identity**: for any finite set $T$ with $|T| \ge 2$ and strictly
positive weights $p_i > 0$ ($i \in T$),
$\Lint(T; p) = \sum_{k=1}^{|T|} (-1)^{|T| - k} \log(A_k(T; p))$. -/
theorem interiorLoss_eq_sum_alternating_log_prodSigmaCard {T : Finset ι} (hT : 2 ≤ T.card)
    {p : ι → ℝ} (hp : ∀ i ∈ T, 0 < p i) :
    interiorLoss p T =
      ∑ k ∈ Finset.Icc 1 T.card, (-1 : ℝ) ^ (T.card - k) * Real.log (prodSigmaCard p T k) := by
  rw [interiorLoss_eq_sum_alternating_sum_mul_log hT p, Finset.sum_powerset]
  have hrange : Finset.range (T.card + 1) = insert 0 (Finset.Icc 1 T.card) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  have hzero : (∑ S ∈ T.powersetCard 0, (-1 : ℝ) ^ (T.card - S.card) *
      ((∑ i ∈ S, p i) * Real.log (∑ i ∈ S, p i))) = 0 := by
    simp
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hcard : ∀ S ∈ T.powersetCard k, (-1 : ℝ) ^ (T.card - S.card) *
      ((∑ i ∈ S, p i) * Real.log (∑ i ∈ S, p i)) =
      (-1 : ℝ) ^ (T.card - k) * Real.log (sigmaTerm p S) := fun S hS ↦ by
    rw [Finset.mem_powersetCard] at hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [hS.2, log_sigmaTerm hSne (fun i hi ↦ hp i (hS.1 hi))]
  rw [Finset.sum_congr rfl hcard, ← Finset.mul_sum, prodSigmaCard_def,
    Real.log_prod fun S hS ↦ by
      rw [Finset.mem_powersetCard] at hS
      exact (sigmaTerm_pos (Finset.card_pos.mp (by omega)) fun i hi ↦ hp i (hS.1 hi)).ne']

/-- **Tuple interior loss logarithmic identity**: for $n \ge 2$ and $p_1, \dots, p_n > 0$,
$\Lint(p_1, \dots, p_n) = \sum_{k=1}^n (-1)^{n-k} \log(A_k)$. -/
theorem tupleInteriorLoss_eq_sum_alternating_log_prodSigmaCard {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    tupleInteriorLoss n p =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (n - k) * Real.log (prodSigmaCard p Finset.univ k) := by
  simpa [tupleInteriorLoss_def] using
    interiorLoss_eq_sum_alternating_log_prodSigmaCard (T := (Finset.univ : Finset (Fin n)))
      (by simpa using hn) (fun i _ ↦ hp i)

/-- **Boundary counterexample for $n = 1$**: at $n = 1$ and $p_0 = 1/2 \in (0, 1)$,
$\Lint(p_0) = 0$ by Definition 5 whereas $\sum_{k=1}^1 (-1)^{1-k} \log(A_k) = -\frac{1}{2}\log 2
\neq 0$, confirming that the alternating logarithmic formula requires $n \ge 2$. -/
theorem tupleInteriorLoss_one_ne_log_prodSigmaCard :
    tupleInteriorLoss 1 (fun _ : Fin 1 ↦ (2⁻¹ : ℝ)) ≠
      ∑ k ∈ Finset.Icc 1 1, (-1 : ℝ) ^ (1 - k) *
        Real.log (prodSigmaCard (fun _ : Fin 1 ↦ (2⁻¹ : ℝ)) Finset.univ k) := by
  rw [tupleInteriorLoss_one, Finset.Icc_self, Finset.sum_singleton]
  simp only [Nat.sub_self, pow_zero, one_mul, prodSigmaCard_def,
    Finset.powersetCard_one, Finset.univ_unique, Fin.default_eq_zero, Finset.map_singleton,
    Function.Embedding.coeFn_mk, Finset.prod_singleton, sigmaTerm_def, Finset.sum_singleton]
  have hlog : Real.log ((2⁻¹ : ℝ) ^ (2⁻¹ : ℝ)) = (2⁻¹ : ℝ) * Real.log (2⁻¹ : ℝ) :=
    Real.log_rpow (by norm_num) (2⁻¹ : ℝ)
  rw [hlog, Real.log_inv]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  intro h
  exact hlog2 (by linarith)

/-- **Exact vanishing of interior loss at zero weight**: if any element $a \in T$ has weight
$p(a) = 0$, then $\Lint(T; p) = 0$. -/
theorem interiorLoss_eq_zero_of_mem_eq_zero {p : ι → ℝ} {T : Finset ι} {a : ι}
    (haT : a ∈ T) (ha0 : p a = 0) :
    interiorLoss p T = 0 := by
  classical
  set W := T.erase a
  have haW : a ∉ W := Finset.notMem_erase a T
  have hT_eq : T = insert a W := (Finset.insert_erase haT).symm
  have hcardT : T.card = W.card + 1 := by
    rw [hT_eq, Finset.card_insert_of_notMem haW]
  rw [interiorLoss_def, hT_eq, Finset.powerset_insert, Finset.sum_union]
  · have himg : (∑ S ∈ W.powerset.image (insert a),
        (-1 : ℝ) ^ ((insert a W).card - S.card) * totalLoss p S) =
        -(∑ D ∈ W.powerset, (-1 : ℝ) ^ ((insert a W).card - D.card) * totalLoss p D) := by
      rw [Finset.sum_image (fun D₁ hD₁ D₂ hD₂ hEq ↦ by
        rw [Finset.mem_coe, Finset.mem_powerset] at hD₁ hD₂
        have ha₁ : a ∉ D₁ := fun h ↦ haW (hD₁ h)
        have ha₂ : a ∉ D₂ := fun h ↦ haW (hD₂ h)
        rw [← Finset.erase_insert ha₁, hEq, Finset.erase_insert ha₂])]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun D hD ↦ ?_
      rw [Finset.mem_powerset] at hD
      have haD : a ∉ D := fun h ↦ haW (hD h)
      have hL : totalLoss p (insert a D) = totalLoss p D := by
        rw [totalLoss_def, totalLoss_def, Finset.sum_insert haD, Finset.sum_insert haD,
          ha0, zero_add, zero_mul, zero_add]
      have hDW : D.card ≤ W.card := Finset.card_le_card hD
      rw [hL, Finset.card_insert_of_notMem haW, Finset.card_insert_of_notMem haD]
      have hexp : W.card + 1 - D.card = (W.card + 1 - (D.card + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [himg, add_neg_cancel]
  · rw [Finset.disjoint_left]
    intro D hD₁ hD₂
    rw [Finset.mem_powerset] at hD₁
    rw [Finset.mem_image] at hD₂
    rcases hD₂ with ⟨E, _, rfl⟩
    exact haW (hD₁ (Finset.mem_insert_self a E))

/-- Appending $0$ to an $n$-tuple gives zero interior loss:
$\Lint(p_1, \dots, p_n, 0) = 0$. -/
@[simp, grind =]
theorem tupleInteriorLoss_snoc_zero (n : ℕ) (p : Fin n → ℝ) :
    tupleInteriorLoss (n + 1) (Fin.snoc p 0) = 0 :=
  interiorLoss_eq_zero_of_mem_eq_zero (a := Fin.last n) (Finset.mem_univ _) (by simp)

/-- Prepending $0$ to an $n$-tuple gives zero interior loss:
$\Lint(0, p_1, \dots, p_n) = 0$. -/
@[simp, grind =]
theorem tupleInteriorLoss_cons_zero (n : ℕ) (p : Fin n → ℝ) :
    tupleInteriorLoss (n + 1) (Fin.cons 0 p) = 0 :=
  interiorLoss_eq_zero_of_mem_eq_zero (a := 0) (Finset.mem_univ _) (by simp)

/-- If any coordinate $p_i = 0$, then $\Lint(p_1, \dots, p_n) = 0$. -/
theorem tupleInteriorLoss_eq_zero_of_exists_eq_zero {n : ℕ} {p : Fin n → ℝ}
    (h : ∃ i, p i = 0) :
    tupleInteriorLoss n p = 0 := by
  rcases h with ⟨i, hi⟩
  exact interiorLoss_eq_zero_of_mem_eq_zero (Finset.mem_univ i) hi

/-- The map $x \mapsto \Lint(p_1, \dots, p_n, x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_tupleInteriorLoss_snoc (n : ℕ) (p : Fin n → ℝ) :
    Continuous (fun x : ℝ ↦ tupleInteriorLoss (n + 1) (Fin.snoc p x)) := by
  have hcont_i : ∀ i : Fin (n + 1),
      Continuous (fun x : ℝ ↦ (Fin.snoc p x : Fin (n + 1) → ℝ) i) := fun i ↦ by
    by_cases hi : i = Fin.last n
    · subst hi
      simpa only [Fin.snoc_last] using continuous_id'
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
      simpa only [Fin.snoc_castSucc] using continuous_const
  simp only [tupleInteriorLoss_def, interiorLoss_def, totalLoss_def]
  fun_prop

/-- The map $x \mapsto \Lint(x, p_1, \dots, p_n)$ is continuous on $\mathbb{R}$. -/
theorem continuous_tupleInteriorLoss_cons (n : ℕ) (p : Fin n → ℝ) :
    Continuous (fun x : ℝ ↦ tupleInteriorLoss (n + 1) (Fin.cons x p)) := by
  have hcont_i : ∀ i : Fin (n + 1),
      Continuous (fun x : ℝ ↦ (Fin.cons x p : Fin (n + 1) → ℝ) i) := fun i ↦ by
    refine Fin.cases ?_ ?_ i
    · simpa only [Fin.cons_zero] using continuous_id'
    · intro j
      simpa only [Fin.cons_succ] using continuous_const
  simp only [tupleInteriorLoss_def, interiorLoss_def, totalLoss_def]
  fun_prop

/-- **Interior loss limit at $0$**: for any $n \ge 0$ and any $p_1, \dots, p_n \in \mathbb{R}$,
$\lim_{x \to 0} \Lint(p_1, \dots, p_n, x) = 0$. -/
theorem tendsto_tupleInteriorLoss_snoc_zero (n : ℕ) (p : Fin n → ℝ) :
    Tendsto (fun x : ℝ ↦ tupleInteriorLoss (n + 1) (Fin.snoc p x)) (𝓝 0) (𝓝 0) := by
  simpa [tupleInteriorLoss_snoc_zero] using
    (continuous_tupleInteriorLoss_snoc n p).tendsto 0

/-- **Right-hand interior loss limit at $0^+$**: for any $n \ge 0$ and any
$p_1, \dots, p_n \in \mathbb{R}$,
$\lim_{x \to 0^+} \Lint(p_1, \dots, p_n, x) = 0$. -/
theorem tendsto_tupleInteriorLoss_snoc_zero_right (n : ℕ) (p : Fin n → ℝ) :
    Tendsto (fun x : ℝ ↦ tupleInteriorLoss (n + 1) (Fin.snoc p x)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_tupleInteriorLoss_snoc_zero n p).mono_left nhdsWithin_le_nhds

end ProductIdentityAndZeroLimit

end Papers.arxiv_2305_07554
