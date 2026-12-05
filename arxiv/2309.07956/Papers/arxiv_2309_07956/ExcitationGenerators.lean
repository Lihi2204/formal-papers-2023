module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v1, https://arxiv.org/abs/2309.07956v1, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2309_07956.WickCumulantExpansion
import Mathlib.Data.Finset.Pairwise

/-!
# Commuting Nilpotent Excitation Generators and Sub-Partition Algebra

This module formalizes the particle-hole excitation generators $T_{k'}$, canonical connected
parameters $\theta_{P, Q} = v^{(c)}_{P, Q}\,\sigma(G \setminus P, P)$, operator monomials
$T_1^{m_1} \cdots T_k^{m_k}$, bounded excitation sub-partitions, and factorial-cancellation and
nilpotency identities from *Classifying fermionic states via many-body correlation measures*
(`arXiv:2309.07956v1`, main text Eq. (20) and Appendix I Eqs. (82), (84), (86)). All results
are proved under standard Lean axioms.

## Main declarations

* `pairExcitationOp`, `excitationGenerator`, `canonicalAnsatzParams`, `excitationMonomial`:
  elementary particle-hole excitations $\Psi^\dagger_Q \Psi_P$, order-$k'$ generators $T_{k'}$,
  canonical connected-amplitude parameters, and weighted operator monomials.
* `commute_pairExcitationOp`, `commute_excitationGenerator`, `pairExcitationOp_sq_eq_zero`,
  `pairExcitationOp_mem_nParticleSubspace`, `excitationGenerator_mem_nParticleSubspace`,
  `excitationMonomial_mem_nParticleSubspace`: sector preservation and mutual commutativity.
* `IsBoundedSubPartition`, `boundedSubPartitions`, `subPartitionOp`,
  `excitationMonomial_eq_factorial_smul_sum`, `excitationMonomial_eq_zero_of_gt`,
  `excitationGenerator_pow_eq_zero`, `isNilpotent_excitationGenerator`: sub-partition product
  expansion of $T_1^{m_1} \cdots T_k^{m_k}$ and nilpotency bounds.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators

/-! ### 1. Excitation generators, commutativity, sector preservation, and nilpotency -/

section ExcitationGenerators

/-- Elementary particle-hole excitation operator $\Psi^\dagger_Q \Psi_P$ for a mode-subset pair
`pq = (P, Q)`. -/
def pairExcitationOp {l : ℕ} (pq : Finset (Fin l) × Finset (Fin l)) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  createMonomial pq.2 ∘ₗ annihMonomial pq.1

theorem pairExcitationOp_def {l : ℕ} (pq : Finset (Fin l) × Finset (Fin l)) :
    pairExcitationOp pq = createMonomial pq.2 ∘ₗ annihMonomial pq.1 := by rfl

@[simp] theorem pairExcitationOp_apply {l : ℕ} (pq : Finset (Fin l) × Finset (Fin l))
    (v : FockSpace l) :
    pairExcitationOp pq v = createMonomial pq.2 (annihMonomial pq.1 v) := by rfl

@[simp] theorem pairExcitationOp_empty {l : ℕ} :
    pairExcitationOp ((∅, ∅) : Finset (Fin l) × Finset (Fin l)) = 1 := by
  rw [pairExcitationOp_def, createMonomial_empty, annihMonomial_empty]
  rfl

/-- Every nonempty disjoint particle-hole excitation $\Psi^\dagger_Q \Psi_P$ squares to zero
(Appendix I, line 928). -/
theorem pairExcitationOp_sq_eq_zero {l : ℕ} {P Q : Finset (Fin l)} (hPQ : Disjoint P Q)
    (hP : 0 < P.card) :
    (pairExcitationOp (P, Q)) ^ 2 = 0 := by
  have hnot : ¬ Disjoint P P := by
    rw [Finset.disjoint_self_iff_empty]
    exact (Finset.card_pos.mp hP).ne_empty
  rw [sq, Module.End.mul_eq_comp, pairExcitationOp_def]
  exact createMonomial_comp_annihMonomial_comp_of_not_disjoint hPQ (Or.inl hnot)

/-- Any balanced excitation operator $\Psi^\dagger_Q \Psi_P$ with $|P| = |Q|$ preserves the
$n$-particle sector $\mathcal{H}_n$. -/
theorem pairExcitationOp_mem_nParticleSubspace {l n : ℕ} {pq : Finset (Fin l) × Finset (Fin l)}
    (hcard : pq.1.card = pq.2.card) {v : FockSpace l} (hv : v ∈ nParticleSubspace l n) :
    pairExcitationOp pq v ∈ nParticleSubspace l n := by
  rw [mem_nParticleSubspace_iff, isNParticleState_iff] at hv ⊢
  intro S hS
  rw [pairExcitationOp_apply, createMonomial_apply] at hS
  split_ifs at hS with hQS
  · have ha := right_ne_zero_of_mul hS
    rw [annihMonomial_apply] at ha
    split_ifs at ha with hdisj
    · have hv_card := hv ((S \ pq.2) ∪ pq.1) (right_ne_zero_of_mul ha)
      have hc1 := Finset.card_union_of_disjoint hdisj
      have hc2 := Finset.card_sdiff_add_card_eq_card hQS
      omega
    · exact False.elim (ha rfl)
  · exact False.elim (hS rfl)

/-- Two particle-hole excitation operators with hole sets in `G`, particle sets in `univ \ G`,
and matched cardinalities commute unconditionally (Appendix I, line 926). -/
theorem commute_pairExcitationOp {l : ℕ} {G : Finset (Fin l)}
    {pq₁ pq₂ : Finset (Fin l) × Finset (Fin l)}
    (hP₁ : pq₁.1 ⊆ G) (hQ₁ : pq₁.2 ⊆ Finset.univ \ G) (hc₁ : pq₁.1.card = pq₁.2.card)
    (hP₂ : pq₂.1 ⊆ G) (hQ₂ : pq₂.2 ⊆ Finset.univ \ G) (hc₂ : pq₂.1.card = pq₂.2.card) :
    Commute (pairExcitationOp pq₁) (pairExcitationOp pq₂) :=
  createMonomial_comp_annihMonomial_comm
    (Disjoint.mono hP₁ hQ₂ Finset.disjoint_sdiff)
    (Disjoint.mono hP₂ hQ₁ Finset.disjoint_sdiff) hc₁ hc₂

/-- Order-$k'$ particle-hole excitation generator
$$T_{k'} = \sum_{P \subseteq G,\, Q \subseteq [l] \setminus G,\, |P| = |Q| = k'}
  \theta_{P, Q}\,\Psi^\dagger_Q \Psi_P$$
from main text Eq. (20) and Appendix I Eq. (82). -/
def excitationGenerator {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (k' : ℕ) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  ∑ P ∈ G.powersetCard k', ∑ Q ∈ (Finset.univ \ G).powersetCard k',
    θ P Q • (createMonomial Q ∘ₗ annihMonomial P)

theorem excitationGenerator_def {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (k' : ℕ) :
    excitationGenerator G θ k' =
      ∑ P ∈ G.powersetCard k', ∑ Q ∈ (Finset.univ \ G).powersetCard k',
        θ P Q • (createMonomial Q ∘ₗ annihMonomial P) := by rfl

theorem excitationGenerator_eq_sum_product {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (k' : ℕ) :
    excitationGenerator G θ k' =
      ∑ pq ∈ G.powersetCard k' ×ˢ (Finset.univ \ G).powersetCard k',
        θ pq.1 pq.2 • pairExcitationOp pq := by
  rw [excitationGenerator_def, Finset.sum_product]
  rfl

@[simp] theorem excitationGenerator_zero {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    excitationGenerator G θ 0 = θ ∅ ∅ • LinearMap.id := by
  simp [excitationGenerator_def, Finset.powersetCard_zero]

/-- Canonical coupled-cluster-like parameter choice $\theta_{P, Q} = v^{(c)}_{P, Q}\,
\sigma(G \setminus P, P)$ of Theorem 3 (Appendix I, line 906). -/
noncomputable def canonicalAnsatzParams {l : ℕ} (v : FockSpace l) (G P Q : Finset (Fin l)) : ℂ :=
  connectedAmplitude v G P Q * (shuffleSign (G \ P) P : ℂ)

theorem canonicalAnsatzParams_def {l : ℕ} (v : FockSpace l) (G : Finset (Fin l)) :
    canonicalAnsatzParams v G =
      fun P Q ↦ connectedAmplitude v G P Q * (shuffleSign (G \ P) P : ℂ) := by rfl

@[simp] theorem canonicalAnsatzParams_apply {l : ℕ} (v : FockSpace l)
    (G P Q : Finset (Fin l)) :
    canonicalAnsatzParams v G P Q =
      connectedAmplitude v G P Q * (shuffleSign (G \ P) P : ℂ) := by rfl

/-- Mutual commutativity $[T_{k_1}, T_{k_2}] = 0$ of all excitation generators relative to the
same reference occupation set `G` (main text line 311, Appendix I line 926). -/
theorem commute_excitationGenerator {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (k₁ k₂ : ℕ) :
    Commute (excitationGenerator G θ k₁) (excitationGenerator G θ k₂) := by
  rw [excitationGenerator_eq_sum_product, excitationGenerator_eq_sum_product]
  refine Commute.sum_left _ _ _ fun pq₁ hpq₁ ↦ Commute.sum_right _ _ _ fun pq₂ hpq₂ ↦ ?_
  rcases Finset.mem_product.mp hpq₁ with ⟨hP₁, hQ₁⟩
  rcases Finset.mem_product.mp hpq₂ with ⟨hP₂, hQ₂⟩
  rcases Finset.mem_powersetCard.mp hP₁ with ⟨hP₁G, hcP₁⟩
  rcases Finset.mem_powersetCard.mp hQ₁ with ⟨hQ₁G, hcQ₁⟩
  rcases Finset.mem_powersetCard.mp hP₂ with ⟨hP₂G, hcP₂⟩
  rcases Finset.mem_powersetCard.mp hQ₂ with ⟨hQ₂G, hcQ₂⟩
  exact (commute_pairExcitationOp hP₁G hQ₁G (hcP₁.trans hcQ₁.symm)
    hP₂G hQ₂G (hcP₂.trans hcQ₂.symm)).smul_left (θ pq₁.1 pq₁.2) |>.smul_right (θ pq₂.1 pq₂.2)

/-- Every excitation generator $T_{k'}$ preserves the $n$-particle sector $\mathcal{H}_n$. -/
theorem excitationGenerator_mem_nParticleSubspace {l n : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (k' : ℕ) {v : FockSpace l}
    (hv : v ∈ nParticleSubspace l n) :
    excitationGenerator G θ k' v ∈ nParticleSubspace l n := by
  rw [excitationGenerator_eq_sum_product, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun pq hpq ↦ ?_
  rcases Finset.mem_product.mp hpq with ⟨hP, hQ⟩
  have hcard : pq.1.card = pq.2.card :=
    (Finset.mem_powersetCard.mp hP).2.trans (Finset.mem_powersetCard.mp hQ).2.symm
  exact Submodule.smul_mem _ _ (pairExcitationOp_mem_nParticleSubspace hcard hv)

/-- Weighted operator monomial $T_1^{m_1} T_2^{m_2} \cdots T_k^{m_k}$ for a multiplicity vector
`m : Fin k → ℕ` (Appendix I, Eq. (84)). -/
def excitationMonomial {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {k : ℕ} (m : Fin k → ℕ) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  (List.ofFn (fun i : Fin k ↦ excitationGenerator G θ ((i : ℕ) + 1) ^ (m i))).prod

theorem excitationMonomial_def {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {k : ℕ} (m : Fin k → ℕ) :
    excitationMonomial G θ m =
      (List.ofFn (fun i : Fin k ↦ excitationGenerator G θ ((i : ℕ) + 1) ^ (m i))).prod := by rfl

@[simp] theorem excitationMonomial_zero {l k : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    excitationMonomial G θ (0 : Fin k → ℕ) = LinearMap.id := by
  rw [excitationMonomial_def]
  have hones :
      (List.ofFn fun i : Fin k ↦ excitationGenerator G θ ((i : ℕ) + 1) ^ (0 : Fin k → ℕ) i) =
        List.replicate k 1 := by
    apply List.ext_getElem (by simp)
    intro a _ _; simp
  rw [hones, List.prod_replicate, one_pow]
  rfl

@[simp] theorem excitationMonomial_fin_one {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (m : Fin 1 → ℕ) :
    excitationMonomial G θ m = excitationGenerator G θ 1 ^ (m 0) := by
  simp [excitationMonomial_def]

@[simp] theorem excitationMonomial_single {l k : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (i : Fin k) (r : ℕ) :
    excitationMonomial G θ (Pi.single i r) =
      excitationGenerator G θ ((i : ℕ) + 1) ^ r := by
  rw [excitationMonomial_def]
  have hsplit : ∀ (n : ℕ) (f : Fin n → FockSpace l →ₗ[ℂ] FockSpace l) (j : Fin n),
      (∀ a : Fin n, a ≠ j → f a = 1) → (List.ofFn f).prod = f j := by
    intro n; induction n with
    | zero => intro _ j; exact Fin.elim0 j
    | succ n ih =>
      intro f j
      rw [List.ofFn_succ, List.prod_cons]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro hj0
        have htail : List.ofFn (fun a : Fin n ↦ f a.succ) = List.replicate n 1 := by
          apply List.ext_getElem (by simp)
          intro a ha₁ _
          have ha_lt : a < n := by simpa using ha₁
          simpa using hj0 (⟨a, ha_lt⟩ : Fin n).succ (Fin.succ_ne_zero _)
        rw [htail, List.prod_replicate, one_pow, mul_one]
      · intro hj'
        rw [hj' 0 (Fin.succ_ne_zero j').symm, one_mul]
        exact ih (fun a ↦ f a.succ) j' fun a ha ↦ hj' a.succ (Fin.succ_inj.not.mpr ha)
  have hval := hsplit k (fun a ↦ excitationGenerator G θ ((a : ℕ) + 1) ^ Pi.single i r a) i
    fun a ha ↦ by rw [Pi.single_eq_of_ne ha, pow_zero]
  simpa using hval

/-- Every operator monomial $T_1^{m_1} \cdots T_k^{m_k}$ preserves the $n$-particle sector
$\mathcal{H}_n$. -/
theorem excitationMonomial_mem_nParticleSubspace {l k n : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (m : Fin k → ℕ) {v : FockSpace l}
    (hv : v ∈ nParticleSubspace l n) :
    excitationMonomial G θ m v ∈ nParticleSubspace l n := by
  have hpow : ∀ (k' r : ℕ) {w : FockSpace l}, w ∈ nParticleSubspace l n →
      (excitationGenerator G θ k' ^ r) w ∈ nParticleSubspace l n := by
    intro k' r
    induction r with
    | zero => intro w hw; exact hw
    | succ r ih =>
      intro w hw
      rw [pow_succ', mul_apply_eq_comp]
      exact excitationGenerator_mem_nParticleSubspace G θ k' (ih hw)
  have hlist : ∀ (L : List (FockSpace l →ₗ[ℂ] FockSpace l)),
      (∀ A ∈ L, ∀ {w : FockSpace l}, w ∈ nParticleSubspace l n → A w ∈ nParticleSubspace l n) →
      ∀ {w : FockSpace l}, w ∈ nParticleSubspace l n → L.prod w ∈ nParticleSubspace l n := by
    intro L; induction L with
    | nil => intro _ w hw; exact hw
    | cons A L ih =>
      intro hAL w hw
      rw [List.prod_cons, mul_apply_eq_comp]
      exact hAL A List.mem_cons_self (ih (fun B hB ↦ hAL B (List.mem_cons_of_mem A hB)) hw)
  rw [excitationMonomial_def]
  refine hlist _ (fun A hA w hw ↦ ?_) hv
  rcases List.mem_ofFn.mp hA with ⟨i, rfl⟩
  exact hpow _ _ hw

end ExcitationGenerators

/-! ### 2. Sub-partition operator products, factorial cancellation, and nilpotency -/

section SubPartitionExpansion

private lemma list_prod_perm_of_commute {M : Type*} [Monoid M] {L₁ L₂ : List M}
    (hperm : L₁.Perm L₂) (hcomm : ∀ a ∈ L₁, ∀ b ∈ L₁, Commute a b) :
    L₁.prod = L₂.prod := by
  induction hperm with
  | nil => rfl
  | @cons x l₁ l₂ h ih =>
    rw [List.prod_cons, List.prod_cons,
      ih fun a ha b hb ↦ hcomm a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)]
  | @swap x y l =>
    simp only [List.prod_cons, ← mul_assoc, (hcomm y (by simp) x (by simp)).eq]
  | @trans l₁ l₂ l₃ h₁₂ _ ih₁ ih₂ =>
    exact (ih₁ hcomm).trans (ih₂ fun a ha b hb ↦
      hcomm a (h₁₂.mem_iff.mpr ha) b (h₁₂.mem_iff.mpr hb))

/-- Predicate that a finite set `R` of mode-subset pairs `(P', Q')` consists of nonempty,
$k$-bounded, cardinality-matched, pairwise-disjoint excitations from `G` to `univ \ G`. -/
def IsBoundedSubPartition {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (R : Finset (Finset (Fin l) × Finset (Fin l))) : Prop :=
  (∀ p ∈ R, 0 < p.1.card) ∧
  (∀ p ∈ R, p.1.card ≤ k) ∧
  (∀ p ∈ R, p.1.card = p.2.card) ∧
  (∀ p ∈ R, p.1 ⊆ G) ∧
  (∀ p ∈ R, p.2 ⊆ Finset.univ \ G) ∧
  (R : Set (Finset (Fin l) × Finset (Fin l))).PairwiseDisjoint Prod.fst ∧
  (R : Set (Finset (Fin l) × Finset (Fin l))).PairwiseDisjoint Prod.snd

theorem isBoundedSubPartition_def {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (R : Finset (Finset (Fin l) × Finset (Fin l))) :
    IsBoundedSubPartition k G R ↔
      (∀ p ∈ R, 0 < p.1.card) ∧ (∀ p ∈ R, p.1.card ≤ k) ∧
      (∀ p ∈ R, p.1.card = p.2.card) ∧ (∀ p ∈ R, p.1 ⊆ G) ∧
      (∀ p ∈ R, p.2 ⊆ Finset.univ \ G) ∧
      (R : Set (Finset (Fin l) × Finset (Fin l))).PairwiseDisjoint Prod.fst ∧
      (R : Set (Finset (Fin l) × Finset (Fin l))).PairwiseDisjoint Prod.snd := Iff.rfl

/-- Finite set of all $k$-bounded disjoint excitation sub-partitions relative to `G`
(Appendix I, Eq. (86), line 935). -/
noncomputable def boundedSubPartitions {l : ℕ} (k : ℕ) (G : Finset (Fin l)) :
    Finset (Finset (Finset (Fin l) × Finset (Fin l))) := by
  classical
  exact (G.powerset ×ˢ (Finset.univ \ G).powerset).powerset.filter (IsBoundedSubPartition k G)

theorem boundedSubPartitions_def {l : ℕ} (k : ℕ) (G : Finset (Fin l)) :
    boundedSubPartitions k G =
      have := Classical.decPred (IsBoundedSubPartition k G)
      (G.powerset ×ˢ (Finset.univ \ G).powerset).powerset.filter (IsBoundedSubPartition k G) := by
  rw [boundedSubPartitions]

@[simp, grind =] theorem mem_boundedSubPartitions {l k : ℕ} {G : Finset (Fin l)}
    {R : Finset (Finset (Fin l) × Finset (Fin l))} :
    R ∈ boundedSubPartitions k G ↔ IsBoundedSubPartition k G R := by
  classical
  rw [boundedSubPartitions_def]
  simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro h p hp
  exact Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr (h.2.2.2.1 p hp), Finset.mem_powerset.mpr (h.2.2.2.2.1 p hp)⟩

/-- Equivalence between `boundedSubPartitions k G` and `boundedPairPartitions k P Q` with
`P = R.biUnion Prod.fst ⊆ G` and `Q = R.biUnion Prod.snd ⊆ univ \ G`. -/
theorem mem_boundedSubPartitions_iff_boundedPairPartitions {l k : ℕ} {G : Finset (Fin l)}
    {R : Finset (Finset (Fin l) × Finset (Fin l))} :
    R ∈ boundedSubPartitions k G ↔
      R.biUnion Prod.fst ⊆ G ∧ R.biUnion Prod.snd ⊆ Finset.univ \ G ∧
        R ∈ boundedPairPartitions k (R.biUnion Prod.fst) (R.biUnion Prod.snd) := by
  rw [mem_boundedSubPartitions, mem_boundedPairPartitions, isBoundedSubPartition_def,
    isPairPartition_def]
  refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨Finset.biUnion_subset.mpr h4,
    Finset.biUnion_subset.mpr h5, ⟨h1, h3, h6, h7, rfl, rfl⟩, h2⟩,
    fun ⟨hP, hQ, ⟨h1, h3, h6, h7, _, _⟩, h2⟩ ↦ ⟨h1, h2, h3,
      fun p hp ↦ (Finset.subset_biUnion_of_mem Prod.fst hp).trans hP,
      fun p hp ↦ (Finset.subset_biUnion_of_mem Prod.snd hp).trans hQ, h6, h7⟩⟩

/-- Weighted degree bound for any `R ∈ boundedSubPartitions k G`:
$\mathbf{k} \cdot \mathbf{m}(\mathcal{R}) = |P(\mathcal{R})| \le |G|$. -/
theorem multiplicityWeight_le_card_of_mem_boundedSubPartitions {l k : ℕ} {G : Finset (Fin l)}
    {R : Finset (Finset (Fin l) × Finset (Fin l))} (hR : R ∈ boundedSubPartitions k G) :
    multiplicityWeight (partitionMultiplicity k R) ≤ G.card := by
  rcases mem_boundedSubPartitions_iff_boundedPairPartitions.mp hR with ⟨hPG, _, hbp⟩
  rw [multiplicityWeight_partitionMultiplicity hbp]
  exact Finset.card_le_card hPG

/-- Commutative operator product $\prod_{(P', Q') \in \mathcal{R}} \theta_{P', Q'}
\Psi^\dagger_{Q'} \Psi_{P'}$ associated with a finite set `R` of excitation pairs. -/
noncomputable def subPartitionOp {l : ℕ} (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    (R : Finset (Finset (Fin l) × Finset (Fin l))) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  (R.toList.map (fun pq ↦ θ pq.1 pq.2 • pairExcitationOp pq)).prod

theorem subPartitionOp_def {l : ℕ} (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    (R : Finset (Finset (Fin l) × Finset (Fin l))) :
    subPartitionOp θ R =
      (R.toList.map (fun pq ↦ θ pq.1 pq.2 • pairExcitationOp pq)).prod := by rfl

@[simp] theorem subPartitionOp_empty {l : ℕ} (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    subPartitionOp θ ∅ = 1 := by
  simp [subPartitionOp_def]

private def ValidPairSet {l : ℕ} (G : Finset (Fin l))
    (R : Finset (Finset (Fin l) × Finset (Fin l))) : Prop :=
  ∀ p ∈ R, p.1 ⊆ G ∧ p.2 ⊆ Finset.univ \ G ∧ p.1.card = p.2.card

private lemma subPartitionOp_eq_of_nodup {l : ℕ} {G : Finset (Fin l)}
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    {R : Finset (Finset (Fin l) × Finset (Fin l))} (hR : ValidPairSet G R)
    {L : List (Finset (Fin l) × Finset (Fin l))} (hnodup : L.Nodup) (hset : L.toFinset = R) :
    subPartitionOp θ R = (L.map (fun pq ↦ θ pq.1 pq.2 • pairExcitationOp pq)).prod := by
  have hperm : R.toList.Perm L :=
    (List.perm_ext_iff_of_nodup R.nodup_toList hnodup).mpr fun p ↦ by
      rw [Finset.mem_toList, ← hset, List.mem_toFinset]
  refine list_prod_perm_of_commute (hperm.map _) fun A hA B hB ↦ ?_
  rcases List.mem_map.mp hA with ⟨p₁, hp₁, rfl⟩
  rcases List.mem_map.mp hB with ⟨p₂, hp₂, rfl⟩
  obtain ⟨hP₁, hQ₁, hc₁⟩ := hR p₁ (Finset.mem_toList.mp hp₁)
  obtain ⟨hP₂, hQ₂, hc₂⟩ := hR p₂ (Finset.mem_toList.mp hp₂)
  exact (commute_pairExcitationOp hP₁ hQ₁ hc₁ hP₂ hQ₂ hc₂).smul_left _ |>.smul_right _

private lemma subPartitionOp_insert {l : ℕ} {G : Finset (Fin l)}
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    {pq : Finset (Fin l) × Finset (Fin l)} {R : Finset (Finset (Fin l) × Finset (Fin l))}
    (hpqR : pq ∉ R) (hins : ValidPairSet G (insert pq R)) :
    subPartitionOp θ (insert pq R) =
      (θ pq.1 pq.2 • pairExcitationOp pq) * subPartitionOp θ R := by
  have hnodup : (pq :: R.toList).Nodup :=
    List.nodup_cons.mpr ⟨fun h ↦ hpqR (Finset.mem_toList.mp h), R.nodup_toList⟩
  rw [subPartitionOp_eq_of_nodup θ hins hnodup (by ext x; simp), List.map_cons, List.prod_cons,
    subPartitionOp_def]

private lemma commute_subPartitionOp_single {l : ℕ} {G : Finset (Fin l)}
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    {pq : Finset (Fin l) × Finset (Fin l)}
    (hpq : pq.1 ⊆ G ∧ pq.2 ⊆ Finset.univ \ G ∧ pq.1.card = pq.2.card)
    {R : Finset (Finset (Fin l) × Finset (Fin l))} (hR : ValidPairSet G R) :
    Commute (θ pq.1 pq.2 • pairExcitationOp pq) (subPartitionOp θ R) := by
  rw [subPartitionOp_def]
  refine Commute.list_prod_right _ _ fun A hA ↦ ?_
  rcases List.mem_map.mp hA with ⟨q, hq, rfl⟩
  obtain ⟨hP₂, hQ₂, hc₂⟩ := hR q (Finset.mem_toList.mp hq)
  exact (commute_pairExcitationOp hpq.1 hpq.2.1 hpq.2.2 hP₂ hQ₂ hc₂).smul_left _ |>.smul_right _

private lemma subPartitionOp_union {l : ℕ} {G : Finset (Fin l)}
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    {R₁ R₂ : Finset (Finset (Fin l) × Finset (Fin l))}
    (hd : Disjoint R₁ R₂) (hu : ValidPairSet G (R₁ ∪ R₂)) :
    subPartitionOp θ (R₁ ∪ R₂) = subPartitionOp θ R₁ * subPartitionOp θ R₂ := by
  have hnodup : (R₁.toList ++ R₂.toList).Nodup :=
    List.nodup_append.mpr ⟨R₁.nodup_toList, R₂.nodup_toList, fun p hp₁ q hp₂ hpq ↦
      Finset.disjoint_left.mp hd (Finset.mem_toList.mp hp₁) (hpq ▸ Finset.mem_toList.mp hp₂)⟩
  rw [subPartitionOp_eq_of_nodup θ hu hnodup (by ext x; simp), List.map_append, List.prod_append,
    subPartitionOp_def, subPartitionOp_def]

private lemma mul_subPartitionOp_eq_zero_of_overlap {l : ℕ} {G : Finset (Fin l)}
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    {pq : Finset (Fin l) × Finset (Fin l)}
    (hpq : pq.1 ⊆ G ∧ pq.2 ⊆ Finset.univ \ G ∧ pq.1.card = pq.2.card)
    {R : Finset (Finset (Fin l) × Finset (Fin l))} (hR : ValidPairSet G R)
    (hov : ∃ q ∈ R, ¬ Disjoint pq.1 q.1 ∨ ¬ Disjoint pq.2 q.2) :
    (θ pq.1 pq.2 • pairExcitationOp pq) * subPartitionOp θ R = 0 := by
  rcases hov with ⟨q, hqR, hnot⟩
  have hins : insert q (R.erase q) = R := Finset.insert_erase hqR
  rw [← hins, subPartitionOp_insert θ (Finset.notMem_erase q R) (hins.symm ▸ hR), ← mul_assoc]
  have hzero : (θ pq.1 pq.2 • pairExcitationOp pq) * (θ q.1 q.2 • pairExcitationOp q) = 0 := by
    have hPQ' : Disjoint pq.1 q.2 := Disjoint.mono hpq.1 (hR q hqR).2.1 Finset.disjoint_sdiff
    have hcomp : pairExcitationOp pq * pairExcitationOp q = 0 := by
      rw [Module.End.mul_eq_comp, pairExcitationOp_def, pairExcitationOp_def]
      exact createMonomial_comp_annihMonomial_comp_of_not_disjoint hPQ' hnot
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hcomp, smul_zero, smul_zero]
  rw [hzero, zero_mul]

private lemma subPartitionOp_mul_eq_zero_of_overlap {l : ℕ} {G : Finset (Fin l)}
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    {R₁ R₂ : Finset (Finset (Fin l) × Finset (Fin l))}
    (hR₁ : ValidPairSet G R₁) (hR₂ : ValidPairSet G R₂)
    (hov : ∃ p ∈ R₁, ∃ q ∈ R₂, ¬ Disjoint p.1 q.1 ∨ ¬ Disjoint p.2 q.2) :
    subPartitionOp θ R₁ * subPartitionOp θ R₂ = 0 := by
  rcases hov with ⟨p, hpR₁, q, hqR₂, hnot⟩
  have hins : insert p (R₁.erase p) = R₁ := Finset.insert_erase hpR₁
  have hp_val := hR₁ p hpR₁
  have herase_val : ValidPairSet G (R₁.erase p) := fun x hx ↦ hR₁ x (Finset.erase_subset p R₁ hx)
  rw [← hins, subPartitionOp_insert θ (Finset.notMem_erase p R₁) (hins.symm ▸ hR₁),
    (commute_subPartitionOp_single θ hp_val herase_val).eq, mul_assoc,
    mul_subPartitionOp_eq_zero_of_overlap θ hp_val hR₂ ⟨q, hqR₂, hnot⟩, mul_zero]

/-- Disjoint $r$-subsets of order-$k'$ excitation pairs relative to `G`. -/
private noncomputable def homogeneousSubPartitions {l : ℕ} (G : Finset (Fin l)) (k' r : ℕ) :
    Finset (Finset (Finset (Fin l) × Finset (Fin l))) := by
  classical
  exact ((G.powersetCard k' ×ˢ (Finset.univ \ G).powersetCard k').powersetCard r).filter
    (fun S ↦ (S : Set (Finset (Fin l) × Finset (Fin l))).PairwiseDisjoint Prod.fst ∧
      (S : Set (Finset (Fin l) × Finset (Fin l))).PairwiseDisjoint Prod.snd)

private lemma mem_homogeneousSubPartitions {l : ℕ} {G : Finset (Fin l)} {k' r : ℕ}
    {S : Finset (Finset (Fin l) × Finset (Fin l))} :
    S ∈ homogeneousSubPartitions G k' r ↔
      S ⊆ G.powersetCard k' ×ˢ (Finset.univ \ G).powersetCard k' ∧ S.card = r ∧
      (S : Set (Finset (Fin l) × Finset (Fin l))).PairwiseDisjoint Prod.fst ∧
      (S : Set (Finset (Fin l) × Finset (Fin l))).PairwiseDisjoint Prod.snd := by
  classical
  simp [homogeneousSubPartitions, Finset.mem_powersetCard, and_assoc]

private lemma validPairSet_of_mem_homogeneous {l : ℕ} {G : Finset (Fin l)} {k' r : ℕ}
    {S : Finset (Finset (Fin l) × Finset (Fin l))} (hS : S ∈ homogeneousSubPartitions G k' r) :
    ValidPairSet G S := by
  rcases mem_homogeneousSubPartitions.mp hS with ⟨hsub, _, _, _⟩
  intro p hp
  rcases Finset.mem_product.mp (hsub hp) with ⟨hP, hQ⟩
  exact ⟨(Finset.mem_powersetCard.mp hP).1, (Finset.mem_powersetCard.mp hQ).1,
    (Finset.mem_powersetCard.mp hP).2.trans (Finset.mem_powersetCard.mp hQ).2.symm⟩

/-- Exact factorial expansion of $T_{k'}^r$ ($k' \ge 1$) over disjoint $r$-element sets of
order-$k'$ excitations. -/
private lemma excitationGenerator_pow_eq_sum_homogeneous {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {k' : ℕ} (hk' : 1 ≤ k') (r : ℕ) :
    excitationGenerator G θ k' ^ r =
      (r.factorial : ℂ) • ∑ S ∈ homogeneousSubPartitions G k' r, subPartitionOp θ S := by
  classical
  let Pairs := G.powersetCard k' ×ˢ (Finset.univ \ G).powersetCard k'
  induction r with
  | zero =>
    have h0 : homogeneousSubPartitions G k' 0 = {∅} := by
      ext S
      simp only [mem_homogeneousSubPartitions, Finset.card_eq_zero, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.1, fun h ↦ by subst h; simp⟩
    rw [pow_zero, h0, Finset.sum_singleton, subPartitionOp_empty, Nat.factorial_zero,
      Nat.cast_one, one_smul]
  | succ r ih =>
    rw [pow_succ', ih, Algebra.mul_smul_comm, excitationGenerator_eq_sum_product,
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let Disj : (Finset (Fin l) × Finset (Fin l)) →
        Finset (Finset (Fin l) × Finset (Fin l)) → Prop :=
      fun pq S ↦ ∀ q ∈ S, Disjoint pq.1 q.1 ∧ Disjoint pq.2 q.2
    have hnotMem : ∀ {pq S}, pq ∈ Pairs → Disj pq S → pq ∉ S := fun {pq S} hpq hD hm ↦ by
      have hd : pq.1 = ∅ := by simpa using (hD pq hm).1
      have hc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpq).1).2
      rw [hd, Finset.card_empty] at hc; omega
    have hfilter :
        (∑ pq ∈ Pairs, ∑ S ∈ homogeneousSubPartitions G k' r,
            (θ pq.1 pq.2 • pairExcitationOp pq) * subPartitionOp θ S) =
          ∑ pq ∈ Pairs, ∑ S ∈ (homogeneousSubPartitions G k' r).filter (Disj pq),
            subPartitionOp θ (insert pq S) := by
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      rcases Finset.mem_product.mp hpq with ⟨hP, hQ⟩
      have hpq_val : pq.1 ⊆ G ∧ pq.2 ⊆ Finset.univ \ G ∧ pq.1.card = pq.2.card :=
        ⟨(Finset.mem_powersetCard.mp hP).1, (Finset.mem_powersetCard.mp hQ).1,
          (Finset.mem_powersetCard.mp hP).2.trans (Finset.mem_powersetCard.mp hQ).2.symm⟩
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hS_val := validPairSet_of_mem_homogeneous hS
      by_cases hD : Disj pq S
      · have hins_val : ValidPairSet G (insert pq S) := fun x hx ↦
          (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ hpq_val) (hS_val x)
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hD h,
          subPartitionOp_insert θ (hnotMem hpq hD) hins_val]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hD]
        exact mul_subPartitionOp_eq_zero_of_overlap θ hpq_val hS_val
          (by by_contra! hall; exact hD hall)
    rw [hfilter, ← Finset.sum_sigma Pairs
      (fun pq ↦ (homogeneousSubPartitions G k' r).filter (Disj pq))
      (fun x ↦ subPartitionOp θ (insert x.1 x.2))]
    have hbij :
        (∑ x ∈ Pairs.sigma (fun pq ↦ (homogeneousSubPartitions G k' r).filter (Disj pq)),
            subPartitionOp θ (insert x.1 x.2)) =
          ∑ y ∈ (homogeneousSubPartitions G k' (r + 1)).sigma (fun T ↦ T),
            subPartitionOp θ y.1 := by
      refine Finset.sum_bij (fun x _ ↦ ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ (fun ⟨_, _⟩ _ ↦ rfl)
      · rintro ⟨pq, S⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hpq, hSf⟩
        rcases Finset.mem_filter.mp hSf with ⟨hSm, hD⟩
        rcases mem_homogeneousSubPartitions.mp hSm with ⟨hsub, hcard, hd₁, hd₂⟩
        refine Finset.mem_sigma.mpr ⟨mem_homogeneousSubPartitions.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hpq, hsub⟩,
           by rw [Finset.card_insert_of_notMem (hnotMem hpq hD), hcard], ?_, ?_⟩,
          Finset.mem_insert_self pq S⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haS <;>
            rcases Finset.mem_insert.mp hb with rfl | hbS <;>
            [exact absurd rfl hab; exact (hD b hbS).1; exact (hD a haS).1.symm;
             exact hd₁ haS hbS hab]
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | haS <;>
            rcases Finset.mem_insert.mp hb with rfl | hbS <;>
            [exact absurd rfl hab; exact (hD b hbS).2; exact (hD a haS).2.symm;
             exact hd₂ haS hbS hab]
      · rintro ⟨pq₁, S₁⟩ hx₁ ⟨pq₂, S₂⟩ hx₂ heq
        rcases Finset.mem_sigma.mp hx₁ with ⟨hpq₁, hS₁f⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨hpq₂, hS₂f⟩
        simp only [Sigma.mk.injEq] at heq; rcases heq with ⟨hins, rfl⟩
        have hS := congrArg (·.erase pq₁) hins
        rw [Finset.erase_insert (hnotMem hpq₁ (Finset.mem_filter.mp hS₁f).2),
          Finset.erase_insert (hnotMem hpq₂ (Finset.mem_filter.mp hS₂f).2)] at hS
        exact Sigma.ext rfl (heq_of_eq hS)
      · rintro ⟨T, pq⟩ hy
        rcases Finset.mem_sigma.mp hy with ⟨hTm, hpqT⟩; dsimp only at hTm hpqT
        rcases mem_homogeneousSubPartitions.mp hTm with ⟨hsub, hcard, hd₁, hd₂⟩
        refine ⟨⟨pq, T.erase pq⟩, Finset.mem_sigma.mpr ⟨hsub hpqT, Finset.mem_filter.mpr
          ⟨mem_homogeneousSubPartitions.mpr ⟨(Finset.erase_subset pq T).trans hsub,
            by dsimp only; rw [Finset.card_erase_of_mem hpqT, hcard, Nat.add_sub_cancel],
            hd₁.subset (Finset.coe_subset.mpr (Finset.erase_subset pq T)),
            hd₂.subset (Finset.coe_subset.mpr (Finset.erase_subset pq T))⟩, fun q hq ↦
            ⟨hd₁ hpqT (Finset.erase_subset pq T hq) (Finset.mem_erase.mp hq).1.symm,
             hd₂ hpqT (Finset.erase_subset pq T hq) (Finset.mem_erase.mp hq).1.symm⟩⟩⟩,
          Sigma.ext (Finset.insert_erase hpqT) (HEq.refl pq)⟩
    rw [hbij, Finset.sum_sigma (homogeneousSubPartitions G k' (r + 1)) (fun T ↦ T)
      (fun y ↦ subPartitionOp θ y.1)]
    have hconst : ∀ T ∈ homogeneousSubPartitions G k' (r + 1),
        (∑ _x ∈ T, subPartitionOp θ T) = ((r + 1 : ℕ) : ℂ) • subPartitionOp θ T := fun T hT ↦ by
      rw [Finset.sum_const, (mem_homogeneousSubPartitions.mp hT).2.1, Nat.cast_smul_eq_nsmul]
    rw [Finset.sum_congr rfl hconst, ← Finset.smul_sum, smul_smul, Nat.factorial_succ,
      Nat.cast_mul, mul_comm]

private lemma ofFn_prod_castSucc {α : Type*} [Monoid α] (n : ℕ) (f : Fin (n + 1) → α) :
    (List.ofFn f).prod = (List.ofFn (fun a : Fin n ↦ f a.castSucc)).prod * f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun a ↦ f a.succ), List.ofFn_succ, List.prod_cons,
      mul_assoc]
    rfl

/-- Product expansion of `excitationMonomial G θ m` into `multiplicityFactorial m` times the sum
of `subPartitionOp θ R` over all `R ∈ boundedSubPartitions k G` with
`partitionMultiplicity k R = m` (Appendix I, Eq. (86), lines 931–935). -/
theorem excitationMonomial_eq_factorial_smul_sum {l k : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (m : Fin k → ℕ) :
    excitationMonomial G θ m =
      (multiplicityFactorial m : ℂ) •
        ∑ R ∈ (boundedSubPartitions k G).filter (fun R ↦ partitionMultiplicity k R = m),
          subPartitionOp θ R := by
  classical
  induction k with
  | zero =>
    have hb0 :
        (boundedSubPartitions 0 G).filter (fun R ↦ partitionMultiplicity 0 R = m) = {∅} := by
      ext R; simp only [Finset.mem_filter, mem_boundedSubPartitions, Finset.mem_singleton]
      refine ⟨fun ⟨hR, _⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
        by have := hR.1 p hp; have := hR.2.1 p hp; omega,
        fun h ↦ by subst h; exact ⟨by simp [IsBoundedSubPartition], Subsingleton.elim _ _⟩⟩
    rw [excitationMonomial_def, hb0, Finset.sum_singleton, subPartitionOp_empty,
      multiplicityFactorial_def]; simp
  | succ j ih =>
    let m' : Fin j → ℕ := fun a ↦ m a.castSucc
    have hsplit : excitationMonomial G θ m =
        excitationMonomial G θ m' * excitationGenerator G θ (j + 1) ^ (m (Fin.last j)) := by
      rw [excitationMonomial_def, excitationMonomial_def, ofFn_prod_castSucc j]; rfl
    have hfac : (multiplicityFactorial m : ℂ) =
        (multiplicityFactorial m' : ℂ) * ((m (Fin.last j)).factorial : ℂ) := by
      rw [multiplicityFactorial_def, multiplicityFactorial_def, Fin.prod_univ_castSucc,
        Nat.cast_mul]
    rw [hsplit, ih m',
      excitationGenerator_pow_eq_sum_homogeneous G θ (Nat.succ_pos j) (m (Fin.last j)),
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← hfac]
    congr 1
    let LeftSet := (boundedSubPartitions j G).filter (fun R₁ ↦ partitionMultiplicity j R₁ = m')
    let RightSet := homogeneousSubPartitions G (j + 1) (m (Fin.last j))
    let PairDisj : Finset (Finset (Fin l) × Finset (Fin l)) ×
        Finset (Finset (Fin l) × Finset (Fin l)) → Prop :=
      fun p ↦ ∀ x ∈ p.1, ∀ y ∈ p.2, Disjoint x.1 y.1 ∧ Disjoint x.2 y.2
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod_filt :
        (∑ p ∈ LeftSet ×ˢ RightSet, subPartitionOp θ p.1 * subPartitionOp θ p.2) =
          ∑ p ∈ (LeftSet ×ˢ RightSet).filter PairDisj, subPartitionOp θ (p.1 ∪ p.2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨R₁, R₂⟩ hp ↦ ?_
      rcases Finset.mem_product.mp hp with ⟨hR₁f, hR₂m⟩
      have hR₁b := mem_boundedSubPartitions.mp (Finset.mem_filter.mp hR₁f).1
      have hR₁_val : ValidPairSet G R₁ := fun x hx ↦
        ⟨hR₁b.2.2.2.1 x hx, hR₁b.2.2.2.2.1 x hx, hR₁b.2.2.1 x hx⟩
      have hR₂_val := validPairSet_of_mem_homogeneous hR₂m
      by_cases hD : PairDisj (R₁, R₂)
      · have hdR : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
          have := hR₁b.2.1 x hx₁
          have := (Finset.mem_powersetCard.mp
            (Finset.mem_product.mp ((mem_homogeneousSubPartitions.mp hR₂m).1 hx₂)).1).2
          omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hD h,
          subPartitionOp_union θ hdR (fun x hx ↦ (Finset.mem_union.mp hx).elim (hR₁_val x)
            (hR₂_val x))]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hD]
        exact subPartitionOp_mul_eq_zero_of_overlap θ hR₁_val hR₂_val
          (by by_contra! hall; exact hD hall)
    rw [hprod_filt]
    refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨R₁, R₂⟩ hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hD⟩
      rcases Finset.mem_product.mp hprod with ⟨hR₁f, hR₂m⟩
      rcases Finset.mem_filter.mp hR₁f with ⟨hR₁b_m, hm₁⟩
      have hR₁b := mem_boundedSubPartitions.mp hR₁b_m
      rcases mem_homogeneousSubPartitions.mp hR₂m with ⟨hR₂sub, hR₂card, hd₂1, hd₂2⟩
      have hR₂_props : ∀ y ∈ R₂, y.1 ⊆ G ∧ y.2 ⊆ Finset.univ \ G ∧ y.1.card = j + 1 ∧
          y.2.card = j + 1 := fun y hy ↦ by
        rcases Finset.mem_product.mp (hR₂sub hy) with ⟨hP, hQ⟩
        exact ⟨(Finset.mem_powersetCard.mp hP).1, (Finset.mem_powersetCard.mp hQ).1,
          (Finset.mem_powersetCard.mp hP).2, (Finset.mem_powersetCard.mp hQ).2⟩
      have hdR : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        have := hR₁b.2.1 x hx₁; have := (hR₂_props x hx₂).2.2.1; omega
      refine Finset.mem_filter.mpr ⟨mem_boundedSubPartitions.mpr
        ⟨fun x hx ↦ (Finset.mem_union.mp hx).elim (hR₁b.1 x)
           (fun h ↦ by rw [(hR₂_props x h).2.2.1]; omega),
         fun x hx ↦ (Finset.mem_union.mp hx).elim (fun h ↦ (hR₁b.2.1 x h).trans (Nat.le_succ j))
           (fun h ↦ (hR₂_props x h).2.2.1.le),
         fun x hx ↦ (Finset.mem_union.mp hx).elim (hR₁b.2.2.1 x)
           (fun h ↦ (hR₂_props x h).2.2.1.trans (hR₂_props x h).2.2.2.symm),
         fun x hx ↦ (Finset.mem_union.mp hx).elim (hR₁b.2.2.2.1 x) (fun h ↦ (hR₂_props x h).1),
         fun x hx ↦
           (Finset.mem_union.mp hx).elim (hR₁b.2.2.2.2.1 x) (fun h ↦ (hR₂_props x h).2.1),
         fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩, ?_⟩
      · rcases Finset.mem_union.mp hx with hx₁ | hx₂ <;>
          rcases Finset.mem_union.mp hy with hy₁ | hy₂ <;>
          [exact hR₁b.2.2.2.2.2.1 hx₁ hy₁ hxy; exact (hD x hx₁ y hy₂).1;
           exact (hD y hy₁ x hx₂).1.symm; exact hd₂1 hx₂ hy₂ hxy]
      · rcases Finset.mem_union.mp hx with hx₁ | hx₂ <;>
          rcases Finset.mem_union.mp hy with hy₁ | hy₂ <;>
          [exact hR₁b.2.2.2.2.2.2 hx₁ hy₁ hxy; exact (hD x hx₁ y hy₂).2;
           exact (hD y hy₁ x hx₂).2.symm; exact hd₂2 hx₂ hy₂ hxy]
      · ext a; rw [partitionMultiplicity_union (j + 1) hdR, Pi.add_apply]
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · have h1 : partitionMultiplicity (j + 1) R₁ (Fin.last j) = 0 := by
            rw [partitionMultiplicity_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx hcx; have := hR₁b.2.1 x hx; simp at hcx; omega
          have h2 : partitionMultiplicity (j + 1) R₂ (Fin.last j) = m (Fin.last j) := by
            rw [partitionMultiplicity_apply, ← hR₂card]; congr 1
            ext y; simp only [Finset.mem_filter, Fin.val_last, and_iff_left_iff_imp]
            exact fun hy ↦ (hR₂_props y hy).2.2.1
          rw [h1, zero_add, h2]
        · have h2 : partitionMultiplicity (j + 1) R₂ a'.castSucc = 0 := by
            rw [partitionMultiplicity_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro y hy hcy; have := (hR₂_props y hy).2.2.1; have := a'.2; simp at hcy; omega
          have h1 : partitionMultiplicity (j + 1) R₁ a'.castSucc = m a'.castSucc := by
            simpa [partitionMultiplicity_apply, m'] using congrFun hm₁ a'
          rw [h1, h2, add_zero]
    · rintro ⟨R₁, R₂⟩ hp₁ ⟨S₁, S₂⟩ hp₂ heq
      have hchar : ∀ {A B : Finset (Finset (Fin l) × Finset (Fin l))},
          (A, B) ∈ (LeftSet ×ˢ RightSet).filter PairDisj →
            A = (A ∪ B).filter (fun x ↦ x.1.card ≤ j) ∧
            B = (A ∪ B).filter (fun x ↦ x.1.card = j + 1) := by
        intro A B hp
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hAf, hBm⟩
        have hAb := mem_boundedSubPartitions.mp (Finset.mem_filter.mp hAf).1
        have hBsub := (mem_homogeneousSubPartitions.mp hBm).1
        refine ⟨by ext x; simp only [Finset.mem_filter, Finset.mem_union]; refine
          ⟨fun hx ↦ ⟨Or.inl hx, hAb.2.1 x hx⟩, fun ⟨hxu, hle⟩ ↦ hxu.elim id fun hxB ↦ ?_⟩
                   have hc := (Finset.mem_powersetCard.mp (Finset.mem_product.mp (hBsub hxB)).1).2
                   omega,
          by ext x; simp only [Finset.mem_filter, Finset.mem_union]; refine
            ⟨fun hx ↦ ⟨Or.inr hx,
              (Finset.mem_powersetCard.mp (Finset.mem_product.mp (hBsub hx)).1).2⟩,
              fun ⟨hxu, _⟩ ↦ hxu.elim (fun hxA ↦ by have := hAb.2.1 x hxA; omega) id⟩⟩
      obtain ⟨hR₁, hR₂⟩ := hchar hp₁
      obtain ⟨hS₁, hS₂⟩ := hchar hp₂
      exact Prod.ext (by rw [hR₁, hS₁, heq]) (by rw [hR₂, hS₂, heq])
    · intro R hRf
      rcases Finset.mem_filter.mp hRf with ⟨hRb_m, hmR⟩
      have hRb := mem_boundedSubPartitions.mp hRb_m
      let R₁ := R.filter (fun x ↦ x.1.card ≤ j)
      let R₂ := R.filter (fun x ↦ x.1.card = j + 1)
      have hsub₁ : R₁ ⊆ R := Finset.filter_subset _ R
      have hsub₂ : R₂ ⊆ R := Finset.filter_subset _ R
      have hu : R₁ ∪ R₂ = R := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, R₁, R₂]
        refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
        rcases Nat.of_le_succ (hRb.2.1 x hx) with hle | heq
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr ⟨hx, heq⟩
      refine ⟨(R₁, R₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, hu⟩
      · refine Finset.mem_filter.mpr ⟨mem_boundedSubPartitions.mpr
          ⟨fun x hx ↦ hRb.1 x (hsub₁ hx), fun x hx ↦ (Finset.mem_filter.mp hx).2,
           fun x hx ↦ hRb.2.2.1 x (hsub₁ hx), fun x hx ↦ hRb.2.2.2.1 x (hsub₁ hx),
           fun x hx ↦ hRb.2.2.2.2.1 x (hsub₁ hx),
           hRb.2.2.2.2.2.1.subset (Finset.coe_subset.mpr hsub₁),
           hRb.2.2.2.2.2.2.subset (Finset.coe_subset.mpr hsub₁)⟩, ?_⟩
        ext a
        rw [partitionMultiplicity_apply]
        have hma := congrFun hmR a.castSucc
        rw [partitionMultiplicity_apply] at hma
        dsimp [m']
        rw [← hma]; congr 1
        ext x; simp only [Finset.mem_filter, Fin.val_castSucc, R₁]
        have := a.2
        exact ⟨fun ⟨⟨hx, _⟩, hc⟩ ↦ ⟨hx, hc⟩, fun ⟨hx, hc⟩ ↦ ⟨⟨hx, by omega⟩, hc⟩⟩
      · refine mem_homogeneousSubPartitions.mpr ⟨fun x hx ↦ ?_, ?_,
          hRb.2.2.2.2.2.1.subset (Finset.coe_subset.mpr hsub₂),
          hRb.2.2.2.2.2.2.subset (Finset.coe_subset.mpr hsub₂)⟩
        · obtain ⟨hxR, hc⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_product.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hRb.2.2.2.1 x hxR, hc⟩,
             Finset.mem_powersetCard.mpr
               ⟨hRb.2.2.2.2.1 x hxR, (hRb.2.2.1 x hxR).symm.trans hc⟩⟩
        · have hm_last := congrFun hmR (Fin.last j)
          simpa [partitionMultiplicity_apply, R₂] using hm_last
      · intro x hx₁ y hy₂
        dsimp only [R₁] at hx₁
        dsimp only [R₂] at hy₂
        have hne : x ≠ y := fun h ↦ by
          have hc1 := (Finset.mem_filter.mp hx₁).2
          have hc2 := (Finset.mem_filter.mp hy₂).2
          subst h; omega
        exact ⟨hRb.2.2.2.2.2.1 (hsub₁ hx₁) (hsub₂ hy₂) hne,
          hRb.2.2.2.2.2.2 (hsub₁ hx₁) (hsub₂ hy₂) hne⟩

/-- Nilpotency of weighted operator monomials: $T_1^{m_1} \cdots T_k^{m_k} = 0$ whenever
$\mathbf{k} \cdot \mathbf{m} > |G|$ (Appendix I, lines 928–929). -/
theorem excitationMonomial_eq_zero_of_gt {l k : ℕ} {G : Finset (Fin l)}
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {m : Fin k → ℕ}
    (hgt : G.card < multiplicityWeight m) :
    excitationMonomial G θ m = 0 := by
  rw [excitationMonomial_eq_factorial_smul_sum]
  have hempty :
      (boundedSubPartitions k G).filter (fun R ↦ partitionMultiplicity k R = m) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun R hR ↦ ?_
    rcases Finset.mem_filter.mp hR with ⟨hRb, hmR⟩
    have hle := multiplicityWeight_le_card_of_mem_boundedSubPartitions hRb
    rw [hmR] at hle; omega
  rw [hempty, Finset.sum_empty, smul_zero]

/-- Explicit nilpotency bound $T_{k'}^{|G| + 1} = 0$ for every $k' \ge 1$ (Appendix I,
line 928). -/
theorem excitationGenerator_pow_eq_zero {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {k' : ℕ} (hk' : 1 ≤ k') :
    excitationGenerator G θ k' ^ (G.card + 1) = 0 := by
  let i₀ : Fin k' := ⟨k' - 1, by omega⟩
  have hi₀ : (i₀ : ℕ) + 1 = k' := by dsimp [i₀]; omega
  have hsingle := excitationMonomial_single (k := k') G θ i₀ (G.card + 1)
  rw [hi₀] at hsingle
  rw [← hsingle]
  refine excitationMonomial_eq_zero_of_gt θ ?_
  rw [multiplicityWeight_single, hi₀]
  calc G.card < 1 * (G.card + 1) := by omega
    _ ≤ k' * (G.card + 1) := Nat.mul_le_mul_right _ hk'

/-- Every excitation generator $T_{k'}$ of order $k' \ge 1$ is nilpotent in
`Module.End ℂ (FockSpace l)`. -/
theorem isNilpotent_excitationGenerator {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {k' : ℕ} (hk' : 1 ≤ k') :
    IsNilpotent (excitationGenerator G θ k') :=
  ⟨G.card + 1, excitationGenerator_pow_eq_zero G θ hk'⟩

end SubPartitionExpansion

end Papers.arxiv_2309_07956
