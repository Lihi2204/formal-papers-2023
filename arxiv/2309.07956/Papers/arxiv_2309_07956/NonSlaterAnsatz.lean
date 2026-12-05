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

public import Papers.arxiv_2309_07956.ExcitationGenerators
public import Papers.arxiv_2309_07956.GeneratingFunctionODE
public import Papers.arxiv_2309_07956.WickCumulantExpansion
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Finset.Pairwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Slater Ansatz for Correlated Fermionic States and Equivalences

This module formalizes the nilpotent functional-calculus non-Slater ansatz for $\mathcal{G}_k$,
converse parameter recovery and higher-cumulant vanishing, the Fig. 1(d) ansatz $\Leftrightarrow$
Wick equivalences, and the Fig. 1(c) separation witness from *Classifying fermionic states via
many-body correlation measures* (`arXiv:2309.07956v1`, Fig. 1(c)–(d), Eqs. (19)–(21), Appendix I
Theorem 3, Eqs. (81)–(91)). All results are proved under standard Lean axioms.

## Main declarations

* `coordIteratedDeriv`, `extractMonomialCoeff`, `ansatzFuncCoeff`,
  `ansatzFuncCoeff_eq_wickTaylorCoeff`, `ansatzOperatorSeries`, `evalAnsatzFuncOnGenerators`,
  `evalAnsatzFuncOnGenerators_eq_ansatzOperatorSeries`: functional calculus $F(T_1, \dots, T_k)$.
* `subPartitionOp_fockBasis`, `ansatzOperatorSeries_fockBasis`,
  `evalAnsatzFuncOnGenerators_fockBasis`, `non_slater_ansatz_series`, `non_slater_ansatz`,
  `non_slater_ansatz_initialModes`: Theorem 3.
* `evalAnsatzFuncOnGenerators_fin_one`, `ansatzParamPairs`, `card_ansatzParamPairs_le`,
  `fourTwoBellWitness`, `fourTwoBellWitness_ansatz_nonvacuous`: corollaries and witness.
* `connectedAmplitude_eq_of_ansatz`, `non_slater_ansatz_converse`,
  `non_slater_ansatz_iff_generalized_wick`, `non_slater_ansatz_iff_vanishing_higher_cumulants`,
  `non_slater_ansatz_iff_wick_recursion`, `fourTwoBellWitness_ansatz_not_inCorrelatedClass_two`:
  converse recovery, Fig. 1(d) equivalences, and Fig. 1(c) separation witness.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators

/-! ### 1. Partial-derivative Taylor extraction from `ansatzFunc` and functional calculus -/

section FunctionalCalculus

/-- Iterated partial derivative of order `r` along coordinate `i : Fin k`. -/
noncomputable def coordIteratedDeriv {k : ℕ} (i : Fin k) (r : ℕ)
    (g : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) : ℝ :=
  iteratedDeriv r (fun t ↦ g (Function.update x i t)) (x i)

theorem coordIteratedDeriv_def {k : ℕ} (i : Fin k) (r : ℕ) (g : (Fin k → ℝ) → ℝ) :
    coordIteratedDeriv i r g =
      fun x ↦ iteratedDeriv r (fun t ↦ g (Function.update x i t)) (x i) := by rfl

@[simp] theorem coordIteratedDeriv_apply {k : ℕ} (i : Fin k) (r : ℕ)
    (g : (Fin k → ℝ) → ℝ) (x : Fin k → ℝ) :
    coordIteratedDeriv i r g x =
      iteratedDeriv r (fun t ↦ g (Function.update x i t)) (x i) := by rfl

/-- Sequential multi-coordinate iterated partial derivative along a list of coordinates. -/
noncomputable def iteratedCoordDeriv {k : ℕ} (m : Fin k → ℕ) :
    List (Fin k) → ((Fin k → ℝ) → ℝ) → (Fin k → ℝ) → ℝ
  | [], g => g
  | i :: L, g => coordIteratedDeriv i (m i) (iteratedCoordDeriv m L g)

@[simp] theorem iteratedCoordDeriv_nil {k : ℕ} (m : Fin k → ℕ) (g : (Fin k → ℝ) → ℝ) :
    iteratedCoordDeriv m [] g = g := by rfl

@[simp] theorem iteratedCoordDeriv_cons {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (L : List (Fin k))
    (g : (Fin k → ℝ) → ℝ) :
    iteratedCoordDeriv m (i :: L) g =
      coordIteratedDeriv i (m i) (iteratedCoordDeriv m L g) := by rfl

private lemma iteratedCoordDeriv_sum_monomials {k : ℕ} (m : Fin k → ℕ)
    (S : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℝ) :
    ∀ {L : List (Fin k)}, L.Nodup →
      iteratedCoordDeriv m L (fun x ↦ ∑ m' ∈ S, c m' * ∏ a : Fin k, x a ^ (m' a)) =
        fun x ↦ ∑ m' ∈ S, c m' * ∏ a : Fin k,
          if a ∈ L then iteratedDeriv (m a) (fun t : ℝ ↦ t ^ (m' a)) (x a) else x a ^ (m' a)
  | [], _ => by ext x; simp
  | i :: L, hnodup => by
    obtain ⟨hiL, hnodupL⟩ := List.nodup_cons.mp hnodup
    ext x
    rw [iteratedCoordDeriv_cons, iteratedCoordDeriv_sum_monomials m S c hnodupL,
      coordIteratedDeriv_apply]
    let C : (Fin k → ℕ) → ℝ := fun m' ↦ c m' * ∏ a ∈ Finset.univ.erase i,
      if a ∈ L then iteratedDeriv (m a) (fun t : ℝ ↦ t ^ (m' a)) (x a) else x a ^ (m' a)
    have hfun : (fun t : ℝ ↦ ∑ m' ∈ S, c m' * ∏ a : Fin k,
          if a ∈ L then iteratedDeriv (m a) (fun u : ℝ ↦ u ^ (m' a)) (Function.update x i t a)
          else Function.update x i t a ^ (m' a)) =
        fun t : ℝ ↦ ∑ m' ∈ S, C m' * t ^ (m' i) := by
      ext t; refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [hiL, ↓reduceIte, Function.update_self]
      rw [Finset.prod_congr rfl fun a ha ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]]
      dsimp [C]; ring
    rw [hfun, iteratedDeriv_fun_sum fun m' _ ↦
      (contDiff_const.mul (contDiff_id.pow (m' i))).contDiffAt]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    have hprod : (∏ a ∈ Finset.univ.erase i,
          if a ∈ i :: L then iteratedDeriv (m a) (fun t : ℝ ↦ t ^ (m' a)) (x a)
          else x a ^ (m' a)) =
        ∏ a ∈ Finset.univ.erase i,
          if a ∈ L then iteratedDeriv (m a) (fun t : ℝ ↦ t ^ (m' a)) (x a) else x a ^ (m' a) :=
      Finset.prod_congr rfl fun a ha ↦
        if_congr (by simp [List.mem_cons, (Finset.mem_erase.mp ha).1]) rfl rfl
    rw [iteratedDeriv_const_mul_field]
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [List.mem_cons_self, ↓reduceIte]
    rw [hprod]; dsimp [C]; ring

/-- Extraction of the Taylor coefficient at multi-index `m` via iterated partial derivatives at
`0` divided by $m_1! \cdots m_k!$. -/
noncomputable def extractMonomialCoeff {k : ℕ} (m : Fin k → ℕ) (g : (Fin k → ℝ) → ℝ) : ℝ :=
  iteratedCoordDeriv m (List.finRange k) g 0 / (multiplicityFactorial m : ℝ)

theorem extractMonomialCoeff_def {k : ℕ} (m : Fin k → ℕ) (g : (Fin k → ℝ) → ℝ) :
    extractMonomialCoeff m g =
      iteratedCoordDeriv m (List.finRange k) g 0 / (multiplicityFactorial m : ℝ) := by rfl

/-- Applying `extractMonomialCoeff m` to `degreeTaylorCoeff k (multiplicityWeight m)` recovers
`wickTaylorCoeff m`. -/
theorem extractMonomialCoeff_degreeTaylorCoeff {k : ℕ} (m : Fin k → ℕ) :
    extractMonomialCoeff m (degreeTaylorCoeff k (multiplicityWeight m)) = wickTaylorCoeff m := by
  let N := multiplicityWeight m
  let S := (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic N).filter
    (fun m' ↦ multiplicityWeight m' = N)
  rw [extractMonomialCoeff_def, show degreeTaylorCoeff k N = (fun x ↦
        ∑ m' ∈ S, wickTaylorCoeff m' * ∏ a : Fin k, x a ^ (m' a)) from
      funext (degreeTaylorCoeff_def k N),
    iteratedCoordDeriv_sum_monomials m S wickTaylorCoeff (List.nodup_finRange k)]
  simp only [List.mem_finRange, ↓reduceIte, Pi.zero_apply, iteratedDeriv_fun_pow_zero,
    Nat.cast_ite, Nat.cast_zero]
  have hmS : m ∈ S := Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr (apply_le_multiplicityWeight m i), rfl⟩
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte]
    rw [show (∏ a : Fin k, ((m a).factorial : ℝ)) = (multiplicityFactorial m : ℝ) by
        rw [multiplicityFactorial_def, Nat.cast_prod],
      mul_div_cancel_right₀ _ (by exact_mod_cast multiplicityFactorial_ne_zero m)]
  · intro m' _ hne
    obtain ⟨a, ha⟩ : ∃ a : Fin k, m a ≠ m' a := by by_contra! hall; exact hne (funext hall).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha]), mul_zero]
  · exact fun hnot ↦ absurd hmS hnot

/-- Canonical Taylor coefficient of `ansatzFunc` at multi-index `m` extracted via univariate
rescaling $\lambda \mapsto F(x_1\lambda, \dots, x_k\lambda^k)$ at $\lambda = 0$. -/
noncomputable def ansatzFuncCoeff {k : ℕ} (m : Fin k → ℕ) : ℝ :=
  extractMonomialCoeff m (fun x ↦
    iteratedDeriv (multiplicityWeight m)
      (fun lam ↦ ansatzFunc (fun i ↦ x i * lam ^ ((i : ℕ) + 1))) 0 /
      ((multiplicityWeight m).factorial : ℝ))

theorem ansatzFuncCoeff_def {k : ℕ} (m : Fin k → ℕ) :
    ansatzFuncCoeff m =
      extractMonomialCoeff m (fun x ↦
        iteratedDeriv (multiplicityWeight m)
          (fun lam ↦ ansatzFunc (fun i ↦ x i * lam ^ ((i : ℕ) + 1))) 0 /
          ((multiplicityWeight m).factorial : ℝ)) := by rfl

/-- Exact equality `ansatzFuncCoeff m = wickTaylorCoeff m` (Eqs. (21), (83)). -/
theorem ansatzFuncCoeff_eq_wickTaylorCoeff {k : ℕ} (m : Fin k → ℕ) :
    ansatzFuncCoeff m = wickTaylorCoeff m := by
  rw [ansatzFuncCoeff_def,
    show (fun x : Fin k → ℝ ↦
        iteratedDeriv (multiplicityWeight m)
          (fun lam ↦ ansatzFunc (fun i ↦ x i * lam ^ ((i : ℕ) + 1))) 0 /
          ((multiplicityWeight m).factorial : ℝ)) = degreeTaylorCoeff k (multiplicityWeight m)
      from funext (iteratedDeriv_ansatzFunc_scaled_zero k (multiplicityWeight m)),
    extractMonomialCoeff_degreeTaylorCoeff]

/-- Operator power series $\sum_{\mathbf{k} \cdot \mathbf{m} \le |G|} \frac{\nu(\mathbf{m})}{m_1!
\cdots m_k!} T_1^{m_1} \cdots T_k^{m_k}$ on `FockSpace l` (Appendix I, Eq. (84)). -/
noncomputable def ansatzOperatorSeries {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) : FockSpace l →ₗ[ℂ] FockSpace l :=
  ∑ m ∈ multiplicitiesUpTo k G.card, (wickTaylorCoeff m : ℂ) • excitationMonomial G θ m

theorem ansatzOperatorSeries_def {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    ansatzOperatorSeries k G θ =
      ∑ m ∈ multiplicitiesUpTo k G.card, (wickTaylorCoeff m : ℂ) • excitationMonomial G θ m :=
  by rfl

/-- Cutoff independence of the nilpotent operator series for any truncation $N \ge |G|$. -/
theorem sum_multiplicitiesUpTo_excitationMonomial_eq {l k N : ℕ} {G : Finset (Fin l)}
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) (hN : G.card ≤ N) :
    (∑ m ∈ multiplicitiesUpTo k N, (wickTaylorCoeff m : ℂ) • excitationMonomial G θ m) =
      ansatzOperatorSeries k G θ := by
  rw [ansatzOperatorSeries_def]; symm
  refine Finset.sum_subset (multiplicitiesUpTo_mono hN) fun m _ hnot ↦ ?_
  have hgt : G.card < multiplicityWeight m := by
    by_contra! hle; exact hnot (mem_multiplicitiesUpTo.mpr hle)
  rw [excitationMonomial_eq_zero_of_gt θ hgt, smul_zero]

/-- Nilpotent operator functional-calculus evaluation $F(T_1, \dots, T_k)$ from `ansatzFunc`. -/
noncomputable def evalAnsatzFuncOnGenerators {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) : FockSpace l →ₗ[ℂ] FockSpace l :=
  ∑ m ∈ multiplicitiesUpTo k G.card, (ansatzFuncCoeff m : ℂ) • excitationMonomial G θ m

theorem evalAnsatzFuncOnGenerators_def {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    evalAnsatzFuncOnGenerators k G θ =
      ∑ m ∈ multiplicitiesUpTo k G.card, (ansatzFuncCoeff m : ℂ) • excitationMonomial G θ m :=
  by rfl

/-- Equivalence `evalAnsatzFuncOnGenerators k G θ = ansatzOperatorSeries k G θ`. -/
theorem evalAnsatzFuncOnGenerators_eq_ansatzOperatorSeries {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    evalAnsatzFuncOnGenerators k G θ = ansatzOperatorSeries k G θ := by
  rw [evalAnsatzFuncOnGenerators_def, ansatzOperatorSeries_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [ansatzFuncCoeff_eq_wickTaylorCoeff]

/-- Factorial-cancelled sub-partition expansion of `ansatzOperatorSeries` (Eq. (86)). -/
theorem ansatzOperatorSeries_eq_sum_boundedSubPartitions {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    ansatzOperatorSeries k G θ =
      ∑ R ∈ boundedSubPartitions k G,
        (wickCoeffNu (partitionMultiplicity k R) : ℂ) • subPartitionOp θ R := by
  classical
  rw [ansatzOperatorSeries_def]
  have hcancel : ∀ m ∈ multiplicitiesUpTo k G.card,
      (wickTaylorCoeff m : ℂ) • excitationMonomial G θ m =
        ∑ R ∈ (boundedSubPartitions k G).filter (fun R ↦ partitionMultiplicity k R = m),
          (wickCoeffNu (partitionMultiplicity k R) : ℂ) • subPartitionOp θ R := fun m _ ↦ by
    rw [excitationMonomial_eq_factorial_smul_sum, smul_smul, wickTaylorCoeff_def,
      Complex.ofReal_div, Complex.ofReal_natCast,
      div_mul_cancel₀ _ (by exact_mod_cast multiplicityFactorial_ne_zero m), Finset.smul_sum]
    exact Finset.sum_congr rfl fun R hR ↦ by rw [(Finset.mem_filter.mp hR).2]
  rw [Finset.sum_congr rfl hcancel]
  exact Finset.sum_fiberwise_of_maps_to
    (fun R hR ↦ mem_multiplicitiesUpTo.mpr
      (multiplicityWeight_le_card_of_mem_boundedSubPartitions hR))
    (fun R ↦ (wickCoeffNu (partitionMultiplicity k R) : ℂ) • subPartitionOp θ R)

end FunctionalCalculus

/-! ### 2. General-parameter operator sign algebra and Theorem 3 -/

section NonSlaterAnsatzTheorem

private lemma list_prod_smul {V : Type*} [AddCommMonoid V] [Module ℂ V] {α : Type*}
    (L : List α) (c : α → ℂ) (f : α → V →ₗ[ℂ] V) :
    (L.map (fun a ↦ c a • f a)).prod = (L.map c).prod • (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

/-- Multi-pair excitation product identity (Appendix I, Eq. (87), lines 937–942). -/
theorem list_prod_pairExcitationOp {l : ℕ} {G : Finset (Fin l)}
    {L : List (Finset (Fin l) × Finset (Fin l))}
    (hval : ∀ p ∈ L, p.1 ⊆ G ∧ p.2 ⊆ Finset.univ \ G ∧ p.1.card = p.2.card)
    (hd₁ : (L.map Prod.fst).Pairwise Disjoint) (hd₂ : (L.map Prod.snd).Pairwise Disjoint) :
    (L.map pairExcitationOp).prod =
      ((listShuffleSign (L.map Prod.snd).reverse *
          listShuffleSign (L.map Prod.fst).reverse : ℤ) : ℂ) •
        pairExcitationOp
          ((L.map Prod.fst).foldr (· ∪ ·) ∅, (L.map Prod.snd).foldr (· ∪ ·) ∅) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.pairwise_cons] at hd₁ hd₂
    have hp := hval p List.mem_cons_self
    have hvalL : ∀ q ∈ L, q.1 ⊆ G ∧ q.2 ⊆ Finset.univ \ G ∧ q.1.card = q.2.card :=
      fun q hq ↦ hval q (List.mem_cons_of_mem p hq)
    have hPQ' : Disjoint p.1 ((L.map Prod.snd).foldr (· ∪ ·) ∅) :=
      Disjoint.mono hp.1 (fun x hx ↦ by
        rcases mem_foldr_union.mp hx with ⟨B, hB, hxB⟩
        rcases List.mem_map.mp hB with ⟨q, hq, rfl⟩
        exact (hvalL q hq).2.1 hxB) Finset.disjoint_sdiff
    have hc_L : ((L.map Prod.fst).foldr (· ∪ ·) (∅ : Finset (Fin l))).card =
        ((L.map Prod.snd).foldr (· ∪ ·) (∅ : Finset (Fin l))).card := by
      rw [card_foldr_union_of_pairwise hd₁.2, card_foldr_union_of_pairwise hd₂.2,
        List.map_map, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun q hq ↦ (hvalL q hq).2.2)
    rw [List.map_cons, List.prod_cons, ih hvalL hd₁.2 hd₂.2, Algebra.mul_smul_comm,
      Module.End.mul_eq_comp, pairExcitationOp_def, pairExcitationOp_def,
      createMonomial_comp_annihMonomial_comp hPQ' hc_L (disjoint_foldr_union_right.mpr hd₁.1)
        (disjoint_foldr_union_right.mpr hd₂.1), smul_smul]
    simp only [List.map_cons, List.foldr_cons, listShuffleSign_reverse_cons hd₂.2,
      listShuffleSign_reverse_cons hd₁.2, pairExcitationOp_def]
    congr 1; push_cast; ring

private lemma subPartitionOp_fockBasis_raw {l k : ℕ} (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    {G : Finset (Fin l)} {R : Finset (Finset (Fin l) × Finset (Fin l))}
    (hR : R ∈ boundedSubPartitions k G) :
    subPartitionOp θ R (fockBasis G) =
      ((partitionSign R : ℂ) *
          (shuffleSign (G \ R.biUnion Prod.fst) (R.biUnion Prod.snd) : ℂ) *
          ∏ pq ∈ R, (θ pq.1 pq.2 * (shuffleSign (G \ pq.1) pq.1 : ℂ))) •
        fockBasis ((G ∪ R.biUnion Prod.snd) \ R.biUnion Prod.fst) := by
  rcases (isBoundedSubPartition_def k G R).mp (mem_boundedSubPartitions.mp hR) with
    ⟨_, _, hcard, hPG, hQG, hd₁, hd₂⟩
  let L := R.toList
  have hnodup : L.Nodup := R.nodup_toList
  have hset : L.toFinset = R := Finset.toList_toFinset R
  have hvalL : ∀ p ∈ L, p.1 ⊆ G ∧ p.2 ⊆ Finset.univ \ G ∧ p.1.card = p.2.card := fun p hp ↦
    have hpR := Finset.mem_toList.mp hp; ⟨hPG p hpR, hQG p hpR, hcard p hpR⟩
  have hdL₁ : (L.map Prod.fst).Pairwise Disjoint := List.pairwise_map.mpr <|
    (List.pairwise_iff_coe_toFinset_pairwise (r := fun p q : _ × _ ↦ Disjoint p.1 q.1)
      hnodup).mp (hset ▸ hd₁)
  have hdL₂ : (L.map Prod.snd).Pairwise Disjoint := List.pairwise_map.mpr <|
    (List.pairwise_iff_coe_toFinset_pairwise (r := fun p q : _ × _ ↦ Disjoint p.2 q.2)
      hnodup).mp (hset ▸ hd₂)
  have hP_eq : (L.map Prod.fst).foldr (· ∪ ·) ∅ = R.biUnion Prod.fst := by
    rw [foldr_union_eq_biUnion, hset]
  have hQ_eq : (L.map Prod.snd).foldr (· ∪ ·) ∅ = R.biUnion Prod.snd := by
    rw [foldr_union_eq_biUnion, hset]
  rw [subPartitionOp_def, list_prod_smul L (fun pq ↦ θ pq.1 pq.2) pairExcitationOp,
    list_prod_pairExcitationOp hvalL hdL₁ hdL₂, hP_eq, hQ_eq]
  have hPG_u : R.biUnion Prod.fst ⊆ G := Finset.biUnion_subset.mpr hPG
  have hQG_d : Disjoint (R.biUnion Prod.snd) G :=
    (Disjoint.mono_right (Finset.biUnion_subset.mpr hQG) Finset.disjoint_sdiff).symm
  simp only [LinearMap.smul_apply, pairExcitationOp_apply,
    createMonomial_comp_annihMonomial_fockBasis hPG_u hQG_d, smul_smul,
    ← excitation_eq_sdiff_union (Disjoint.mono_left hPG_u hQG_d.symm)]
  congr 1
  have hchain := listShuffleSign_union_chain
    (fun P' hP' ↦ by rcases List.mem_map.mp hP' with ⟨p, hp, rfl⟩; exact (hvalL p hp).1) hdL₁
  rw [hP_eq] at hchain
  have hsign_int :
      listShuffleSign (L.map Prod.snd).reverse * listShuffleSign (L.map Prod.fst).reverse *
          shuffleSign (G \ R.biUnion Prod.fst) (R.biUnion Prod.fst) =
        partitionSign R * ∏ pq ∈ R, shuffleSign (G \ pq.1) pq.1 := by
    rw [hchain, partitionSign_eq_reverse_swap hnodup hset hcard hd₁ hd₂, List.map_map,
      show (L.map ((fun P ↦ shuffleSign (G \ P) P) ∘ Prod.fst)).prod =
        ∏ pq ∈ R, shuffleSign (G \ pq.1) pq.1 from R.prod_map_toList _]
    calc _ = listShuffleSign (L.map Prod.snd).reverse * listShuffleSign (L.map Prod.fst) *
          (listShuffleSign (L.map Prod.fst).reverse * listShuffleSign (L.map Prod.fst).reverse) *
          ∏ pq ∈ R, shuffleSign (G \ pq.1) pq.1 := by ring
      _ = _ := by rw [listShuffleSign_mul_self, mul_one]
  have hsignC := congrArg (Int.cast (R := ℂ)) hsign_int
  simp only [Int.cast_mul, Int.cast_prod] at hsignC
  rw [R.prod_map_toList (fun pq ↦ θ pq.1 pq.2), Finset.prod_mul_distrib]
  calc _ = ((listShuffleSign (L.map Prod.snd).reverse : ℂ) *
            (listShuffleSign (L.map Prod.fst).reverse : ℂ) *
            (shuffleSign (G \ R.biUnion Prod.fst) (R.biUnion Prod.fst) : ℂ)) *
          (shuffleSign (G \ R.biUnion Prod.fst) (R.biUnion Prod.snd) : ℂ) *
          ∏ pq ∈ R, θ pq.1 pq.2 := by push_cast; ring
    _ = _ := by rw [hsignC]; ring

/-- Action of `subPartitionOp θ R` on $\ket{G}$ for arbitrary `θ` when $G < Q(\mathcal{R})$. -/
theorem subPartitionOp_fockBasis {l k : ℕ} (θ : Finset (Fin l) → Finset (Fin l) → ℂ)
    {G : Finset (Fin l)} {R : Finset (Finset (Fin l) × Finset (Fin l))}
    (hR : R ∈ boundedSubPartitions k G) (hlt : ∀ g ∈ G, ∀ q ∈ R.biUnion Prod.snd, g < q) :
    subPartitionOp θ R (fockBasis G) =
      ((partitionSign R : ℂ) *
          ∏ pq ∈ R, (θ pq.1 pq.2 * (shuffleSign (G \ pq.1) pq.1 : ℂ))) •
        fockBasis ((G ∪ R.biUnion Prod.snd) \ R.biUnion Prod.fst) := by
  rw [subPartitionOp_fockBasis_raw θ hR,
    shuffleSign_eq_one_of_lt fun g hg q hq ↦ hlt g (Finset.sdiff_subset hg) q hq,
    Int.cast_one, mul_one]

/-- Action of `subPartitionOp (canonicalAnsatzParams v G) R` on $\ket{G}$. -/
theorem subPartitionOp_canonicalAnsatzParams_fockBasis {l k : ℕ} (v : FockSpace l)
    {G : Finset (Fin l)} {R : Finset (Finset (Fin l) × Finset (Fin l))}
    (hR : R ∈ boundedSubPartitions k G) (hlt : ∀ g ∈ G, ∀ q ∈ R.biUnion Prod.snd, g < q) :
    subPartitionOp (canonicalAnsatzParams v G) R (fockBasis G) =
      ((partitionSign R : ℂ) * ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2) •
        fockBasis ((G ∪ R.biUnion Prod.snd) \ R.biUnion Prod.fst) := by
  rw [subPartitionOp_fockBasis (canonicalAnsatzParams v G) hR hlt]
  congr 2; exact Finset.prod_congr rfl fun pq _ ↦ by
    rw [canonicalAnsatzParams_apply, mul_assoc, shuffleSign_cast_mul_self, mul_one]

/-- Grouped occupation-basis expansion of `ansatzOperatorSeries k G θ |G⟩` for arbitrary `θ`. -/
theorem ansatzOperatorSeries_fockBasis {l : ℕ} (k : ℕ)
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {G : Finset (Fin l)}
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) :
    ansatzOperatorSeries k G θ (fockBasis G) =
      ∑ P ∈ G.powerset, ∑ Q ∈ (Finset.univ \ G).powerset,
        (∑ R ∈ boundedPairPartitions k P Q,
          (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, (θ pq.1 pq.2 * (shuffleSign (G \ pq.1) pq.1 : ℂ))) •
          fockBasis ((G ∪ Q) \ P) := by
  classical
  rw [ansatzOperatorSeries_eq_sum_boundedSubPartitions, LinearMap.sum_apply,
    Finset.sum_congr rfl (fun R hR ↦ by
      have hQsub := (mem_boundedSubPartitions_iff_boundedPairPartitions.mp hR).2.1
      rw [LinearMap.smul_apply,
        subPartitionOp_fockBasis θ hR (fun g hg q hq ↦ hG_ord g hg q (hQsub hq)),
        smul_smul, ← mul_assoc]),
    ← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (s := boundedSubPartitions k G)
      (t := G.powerset ×ˢ (Finset.univ \ G).powerset)
      (g := fun R ↦ (R.biUnion Prod.fst, R.biUnion Prod.snd))
      (fun R hR ↦ let ⟨hP, hQ, _⟩ := mem_boundedSubPartitions_iff_boundedPairPartitions.mp hR
        Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hP, Finset.mem_powerset.mpr hQ⟩)]
  refine Finset.sum_congr rfl fun ⟨P, Q⟩ hpq ↦ ?_
  rcases Finset.mem_product.mp hpq with ⟨hPG, hQG⟩
  rw [Finset.mem_powerset] at hPG hQG
  have hfib : (boundedSubPartitions k G).filter
      (fun R ↦ (R.biUnion Prod.fst, R.biUnion Prod.snd) = (P, Q)) =
      boundedPairPartitions k P Q := by
    ext R; simp only [Finset.mem_filter, Prod.mk.injEq,
      mem_boundedSubPartitions_iff_boundedPairPartitions]
    refine ⟨fun ⟨⟨_, _, hbp⟩, hP, hQ⟩ ↦ hP ▸ hQ ▸ hbp, fun hbp ↦ ?_⟩
    rcases (isPairPartition_def P Q R).mp (mem_boundedPairPartitions.mp hbp).1 with
      ⟨_, _, _, _, hP, hQ⟩
    exact ⟨⟨hP ▸ hPG, hQ ▸ hQG, by rwa [hP, hQ]⟩, hP, hQ⟩
  rw [hfib, Finset.sum_smul]
  exact Finset.sum_congr rfl fun R hR ↦ by
    rcases (isPairPartition_def P Q R).mp (mem_boundedPairPartitions.mp hR).1 with
      ⟨_, _, _, _, hP, hQ⟩
    rw [hP, hQ]

/-- Grouped occupation-basis expansion of `evalAnsatzFuncOnGenerators k G θ |G⟩`. -/
theorem evalAnsatzFuncOnGenerators_fockBasis {l : ℕ} (k : ℕ)
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {G : Finset (Fin l)}
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) :
    evalAnsatzFuncOnGenerators k G θ (fockBasis G) =
      ∑ P ∈ G.powerset, ∑ Q ∈ (Finset.univ \ G).powerset,
        (∑ R ∈ boundedPairPartitions k P Q,
          (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, (θ pq.1 pq.2 * (shuffleSign (G \ pq.1) pq.1 : ℂ))) •
          fockBasis ((G ∪ Q) \ P) := by
  rw [evalAnsatzFuncOnGenerators_eq_ansatzOperatorSeries,
    ansatzOperatorSeries_fockBasis k θ hG_ord]

/-- Grouped expansion of `ansatzOperatorSeries k G (canonicalAnsatzParams v G) |G⟩` (Eq. (91)).
-/
theorem ansatzOperatorSeries_canonicalAnsatzParams_fockBasis {l : ℕ} (k : ℕ) (v : FockSpace l)
    {G : Finset (Fin l)} (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) :
    ansatzOperatorSeries k G (canonicalAnsatzParams v G) (fockBasis G) =
      ∑ P ∈ G.powerset, ∑ Q ∈ (Finset.univ \ G).powerset,
        (∑ R ∈ boundedPairPartitions k P Q,
          (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2) •
          fockBasis ((G ∪ Q) \ P) := by
  rw [ansatzOperatorSeries_fockBasis k (canonicalAnsatzParams v G) hG_ord]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  congr 1; exact Finset.sum_congr rfl fun R _ ↦ by
    congr 1; exact Finset.prod_congr rfl fun pq _ ↦ by
      rw [canonicalAnsatzParams_apply, mul_assoc, shuffleSign_cast_mul_self, mul_one]

private lemma sdiff_excitation_eq {ι : Type*} [DecidableEq ι] [Fintype ι]
    {G P Q : Finset ι} (hP : P ⊆ G) (hQ : Q ⊆ Finset.univ \ G) :
    G \ ((G ∪ Q) \ P) = P ∧ ((G ∪ Q) \ P) \ G = Q :=
  ⟨by ext x; have := @hP x; have := @hQ x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at *; tauto,
   by ext x; have := @hP x; have := @hQ x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at *; tauto⟩

private lemma eq_smul_ansatzOperatorSeries_of_wick_cumulant {l k n : ℕ} {v : FockSpace l}
    {G : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hvG : v G ≠ 0)
    (hwick : ∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card →
      v ((G ∪ Q) \ P) / v G =
        ∑ R ∈ boundedPairPartitions k P Q,
          (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2) :
    v = v G • ansatzOperatorSeries k G (canonicalAnsatzParams v G) (fockBasis G) := by
  classical
  rw [ansatzOperatorSeries_canonicalAnsatzParams_fockBasis k v hG_ord]
  simp_rw [Finset.smul_sum, smul_smul]; conv_lhs => rw [fockExpand v]
  rw [← Finset.sum_product']; symm
  refine Finset.sum_bij (fun pq _ ↦ (G ∪ pq.2) \ pq.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · rintro ⟨P₁, Q₁⟩ hpq₁ ⟨P₂, Q₂⟩ hpq₂ heq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpq₁ hpq₂
    obtain ⟨h1P, h1Q⟩ := sdiff_excitation_eq hpq₁.1 hpq₁.2
    obtain ⟨h2P, h2Q⟩ := sdiff_excitation_eq hpq₂.1 hpq₂.2
    exact Prod.ext (by rw [← h1P, ← h2P, heq]) (by rw [← h1Q, ← h2Q, heq])
  · intro S _
    exact ⟨(G \ S, S \ G), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.mem_powerset.mpr fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩⟩,
      by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto⟩
  · rintro ⟨P, Q⟩ hpq
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpq
    dsimp only; congr 1
    by_cases hPQ : P.card = Q.card
    · rw [← hwick P hpq.1 Q hpq.2 hPQ, mul_div_cancel₀ _ hvG]
    · have hempty : boundedPairPartitions k P Q = ∅ := Finset.subset_empty.mp
        ((boundedPairPartitions_subset_pairPartitions k P Q).trans
          (pairPartitions_eq_empty_of_card_ne hPQ).le)
      rw [hempty, Finset.sum_empty, mul_zero, apply_excitation_eq_zero_of_card_ne hv hG hpq.1
        (Disjoint.mono_right hpq.2 Finset.disjoint_sdiff) hPQ]

/-- **Theorem 3 (Non-Slater Ansatz, series form)** (Appendix I, Eq. (84)). -/
theorem non_slater_ansatz_series {l k n : ℕ} {v : FockSpace l} {G : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hG : G.card = n)
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hvG : v G ≠ 0) :
    v = v G • ansatzOperatorSeries k G (canonicalAnsatzParams v G) (fockBasis G) :=
  eq_smul_ansatzOperatorSeries_of_wick_cumulant ((inCorrelatedClass_iff k n v).mp hv).1 hG
    hG_ord hvG fun _ hPG _ hQG hPQ ↦
      wick_cumulant_decomposition hv hG hPG (fun g hg q hq ↦ hG_ord g hg q (hQG hq)) hPQ hvG

/-- **Theorem 3 (Non-Slater Ansatz, functional-calculus form)** (`arXiv:2309.07956v1`, Eq. (19),
Theorem 3): $\ket{v} = v(G)\,F(T_1, \dots, T_k)\ket{G}$ for $\ket{v} \in \mathcal{G}_k$. -/
theorem non_slater_ansatz {l k n : ℕ} {v : FockSpace l} {G : Finset (Fin l)}
    (hv : InCorrelatedClass k n v) (hG : G.card = n)
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hvG : v G ≠ 0) :
    v = v G • evalAnsatzFuncOnGenerators k G (canonicalAnsatzParams v G) (fockBasis G) := by
  rw [evalAnsatzFuncOnGenerators_eq_ansatzOperatorSeries]
  exact non_slater_ansatz_series hv hG hG_ord hvG

/-- **Theorem 3 specialized to $G = \mathrm{initialModes}\,l\,n$**. -/
theorem non_slater_ansatz_initialModes {l k n : ℕ} {v : FockSpace l}
    (hv : InCorrelatedClass k n v) (hn : n ≤ l) (hvG : v (initialModes l n) ≠ 0) :
    v = v (initialModes l n) •
      evalAnsatzFuncOnGenerators k (initialModes l n)
        (canonicalAnsatzParams v (initialModes l n)) (fockBasis (initialModes l n)) :=
  non_slater_ansatz hv (card_initialModes hn) initialModes_lt_compl hvG

end NonSlaterAnsatzTheorem

/-! ### 3. $k = 1$ Slater exponential reduction, parameter counting, and non-Slater witness -/

section CorollariesAndWitness

/-- At $k = 1$, `evalAnsatzFuncOnGenerators 1 G θ` equals $\sum_{r=0}^{|G|} T_1^r / r!$. -/
theorem evalAnsatzFuncOnGenerators_fin_one {l : ℕ} (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    evalAnsatzFuncOnGenerators 1 G θ =
      ∑ r ∈ Finset.range (G.card + 1),
        ((1 / (r.factorial : ℝ) : ℝ) : ℂ) • (excitationGenerator G θ 1 ^ r) := by
  rw [evalAnsatzFuncOnGenerators_eq_ansatzOperatorSeries, ansatzOperatorSeries_def]
  refine Finset.sum_bij (fun m _ ↦ m 0)
    (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (by simpa [multiplicityWeight_fin_one] using mem_multiplicitiesUpTo.mp hm)))
    (fun m₁ _ m₂ _ heq ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; exact heq)
    (fun r hr ↦ ⟨fun _ ↦ r, mem_multiplicitiesUpTo.mpr
      (by simpa [multiplicityWeight_fin_one] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)),
      rfl⟩)
    (fun m _ ↦ by rw [wickTaylorCoeff_fin_one, excitationMonomial_fin_one])

/-- Index set of free order-$k$ ansatz parameters $\theta_{P, Q}$ (`1 ≤ |P| = |Q| ≤ k`). -/
def ansatzParamPairs (l : ℕ) (G : Finset (Fin l)) (k : ℕ) :
    Finset (Finset (Fin l) × Finset (Fin l)) :=
  (Finset.Icc 1 k).biUnion (fun k' ↦ G.powersetCard k' ×ˢ (Finset.univ \ G).powersetCard k')

theorem ansatzParamPairs_def (l : ℕ) (G : Finset (Fin l)) (k : ℕ) :
    ansatzParamPairs l G k = (Finset.Icc 1 k).biUnion
      (fun k' ↦ G.powersetCard k' ×ˢ (Finset.univ \ G).powersetCard k') := by rfl

@[simp, grind =] theorem mem_ansatzParamPairs {l k : ℕ} {G : Finset (Fin l)}
    {pq : Finset (Fin l) × Finset (Fin l)} :
    pq ∈ ansatzParamPairs l G k ↔
      pq.1 ⊆ G ∧ pq.2 ⊆ Finset.univ \ G ∧ 1 ≤ pq.1.card ∧
        pq.1.card ≤ k ∧ pq.1.card = pq.2.card := by
  rw [ansatzParamPairs_def, Finset.mem_biUnion]
  simp only [Finset.mem_Icc, Finset.mem_product, Finset.mem_powersetCard]
  exact ⟨fun ⟨_, ⟨hk1, hkk⟩, ⟨hP, hcP⟩, ⟨hQ, hcQ⟩⟩ ↦
      ⟨hP, hQ, hcP ▸ hk1, hcP ▸ hkk, hcP.trans hcQ.symm⟩,
    fun ⟨hP, hQ, hk1, hkk, hc⟩ ↦ ⟨pq.1.card, ⟨hk1, hkk⟩, ⟨hP, rfl⟩, ⟨hQ, hc.symm⟩⟩⟩

/-- Exact parameter count $|\mathrm{ansatzParamPairs}(l, G, k)|$. -/
theorem card_ansatzParamPairs (l : ℕ) (G : Finset (Fin l)) (k : ℕ) :
    (ansatzParamPairs l G k).card =
      ∑ k' ∈ Finset.Icc 1 k, G.card.choose k' * (l - G.card).choose k' := by
  rw [ansatzParamPairs_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k' _ ↦ ?_
    have hc : ((Finset.univ : Finset (Fin l)) \ G).card = l - G.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
      rw [Finset.card_univ, Fintype.card_fin] at h; omega
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hc]
  · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun pq hp₁ hp₂ ↦ hne ?_
    exact (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2.symm.trans
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2

/-- Polynomial $O(n^k (l - n)^k)$ upper bound on the number of ansatz parameters. -/
theorem card_ansatzParamPairs_le {l : ℕ} {G : Finset (Fin l)} (k : ℕ)
    (hG : 1 ≤ G.card) (hGc : 1 ≤ l - G.card) :
    (ansatzParamPairs l G k).card ≤ k * G.card ^ k * (l - G.card) ^ k := by
  rw [card_ansatzParamPairs]
  calc ∑ k' ∈ Finset.Icc 1 k, G.card.choose k' * (l - G.card).choose k'
      ≤ ∑ _k' ∈ Finset.Icc 1 k, G.card ^ k * (l - G.card) ^ k := Finset.sum_le_sum fun k' hk' ↦
        Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans
            (Nat.pow_le_pow_right hG (Finset.mem_Icc.mp hk').2))
          ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hGc (Finset.mem_Icc.mp hk').2))
    _ = k * G.card ^ k * (l - G.card) ^ k := by
        rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_assoc]

/-- Unit-normalized $(l, n) = (4, 2)$ Bell-like two-determinant correlated state
$\frac{1}{\sqrt{2}}(\ket{\{0, 1\}} + \ket{\{2, 3\}}) \in \mathcal{G}_3 \setminus \mathcal{G}_1$.
-/
noncomputable def fourTwoBellWitness : FockSpace 4 :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis {0, 1} + fockBasis {2, 3})

theorem fourTwoBellWitness_def : fourTwoBellWitness =
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • (fockBasis {0, 1} + fockBasis {2, 3}) := by rfl

@[simp] theorem fourTwoBellWitness_apply (S : Finset (Fin 4)) :
    fourTwoBellWitness S = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ((if S = {0, 1} then 1 else 0) + (if S = {2, 3} then 1 else 0)) := by
  rw [fourTwoBellWitness_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, fockBasis_apply,
    fockBasis_apply]

private lemma inv_sqrt_two_mul_self : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hne2]; linarith

private lemma isNParticleState_fourTwoBellWitness : IsNParticleState 2 fourTwoBellWitness :=
  (isNParticleState_iff 2 _).mpr fun S hS ↦ by
    rw [fourTwoBellWitness_apply] at hS
    have hmem : S = {0, 1} ∨ S = {2, 3} := by by_contra! h; simp [h] at hS
    rcases hmem with rfl | rfl <;> decide

private lemma fockNormSq_fourTwoBellWitness : fockNormSq fourTwoBellWitness = 1 := by
  rw [fockNormSq_def, ← Finset.sum_sdiff (Finset.subset_univ ({{0, 1}, {2, 3}} : Finset _))]
  have hrest : ∑ S ∈ Finset.univ \ {{0, 1}, {2, 3}}, Complex.normSq (fourTwoBellWitness S) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      have hnot := (Finset.mem_sdiff.mp hS).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [fourTwoBellWitness_apply, hnot.1, hnot.2]
  have hne01 : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
  rw [hrest, zero_add, Finset.sum_pair hne01]
  simp only [fourTwoBellWitness_apply, ↓reduceIte, hne01, hne01.symm, add_zero, zero_add,
    mul_one, Complex.normSq_ofReal, inv_sqrt_two_mul_self]
  norm_num

private lemma fourTwoBellWitness_apply_initialModes_ne_zero :
    fourTwoBellWitness (initialModes 4 2) ≠ 0 := by
  have hinit : initialModes 4 2 = ({0, 1} : Finset (Fin 4)) := by rw [initialModes_def]; decide
  have hne01 : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
  rw [hinit, fourTwoBellWitness_apply]; simp only [↓reduceIte, hne01, add_zero, mul_one]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- Joint intended-domain non-vacuity of Theorem 3 on `fourTwoBellWitness`. -/
theorem fourTwoBellWitness_ansatz_nonvacuous :
    let v := fourTwoBellWitness
    let G := initialModes 4 2
    fockNormSq v = 1 ∧ InCorrelatedClass 3 2 v ∧ ¬ InCorrelatedClass 1 2 v ∧ v G ≠ 0 ∧
      v = v G • evalAnsatzFuncOnGenerators 3 G (canonicalAnsatzParams v G) (fockBasis G) := by
  dsimp only
  have hn := isNParticleState_fourTwoBellWitness
  have hG3 : InCorrelatedClass 3 2 fourTwoBellWitness := inCorrelatedClass_of_gt (by decide) hn
  have hnotG1 : ¬ InCorrelatedClass 1 2 fourTwoBellWitness := by
    rw [inCorrelatedClass_one_four_two_iff hn]
    have hne : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} ∧ ({0, 2} : Finset (Fin 4)) ≠ {0, 1} ∧
        ({0, 2} : Finset (Fin 4)) ≠ {2, 3} ∧ ({1, 3} : Finset (Fin 4)) ≠ {0, 1} ∧
        ({1, 3} : Finset (Fin 4)) ≠ {2, 3} ∧ ({0, 3} : Finset (Fin 4)) ≠ {0, 1} ∧
        ({0, 3} : Finset (Fin 4)) ≠ {2, 3} ∧ ({1, 2} : Finset (Fin 4)) ≠ {0, 1} ∧
        ({1, 2} : Finset (Fin 4)) ≠ {2, 3} := by decide
    rcases hne with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    simp only [fourTwoBellWitness_apply, ↓reduceIte, h1, h1.symm, h2, h3, h4, h5, h6, h7, h8, h9,
      add_zero, zero_add, mul_one, mul_zero, sub_zero]
    intro heq
    have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 0 := by exact_mod_cast heq
    linarith [inv_sqrt_two_mul_self]
  have hvG := fourTwoBellWitness_apply_initialModes_ne_zero
  exact ⟨fockNormSq_fourTwoBellWitness, hG3, hnotG1, hvG,
    non_slater_ansatz_initialModes hG3 (by decide) hvG⟩

end CorollariesAndWitness

/-! ### 4. Converse (`Ansatz ⇒ Generalized Wick`), Fig. 1(d) `⇔`, and Fig. 1(c) separation -/

section ConverseAndEquivalence

/-- For every parameter table `θ`, `evalAnsatzFuncOnGenerators k G θ (fockBasis G)` lies in
$\mathcal{H}_{|G|}$. -/
theorem isNParticleState_evalAnsatzFuncOnGenerators {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    IsNParticleState G.card (evalAnsatzFuncOnGenerators k G θ (fockBasis G)) := by
  rw [← mem_nParticleSubspace_iff, evalAnsatzFuncOnGenerators_def, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
    (excitationMonomial_mem_nParticleSubspace G θ m
      (mem_nParticleSubspace_iff.mpr (isNParticleState_fockBasis G)))

/-- For every parameter table `θ`, `(F(T_1, …, T_k) |G⟩)(G) = 1`. -/
theorem evalAnsatzFuncOnGenerators_fockBasis_apply_ref {l : ℕ} (k : ℕ) (G : Finset (Fin l))
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) :
    evalAnsatzFuncOnGenerators k G θ (fockBasis G) G = 1 := by
  rw [evalAnsatzFuncOnGenerators_eq_ansatzOperatorSeries,
    ansatzOperatorSeries_eq_sum_boundedSubPartitions, LinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single ∅]
  · simp
  · intro R hR hne
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, subPartitionOp_fockBasis_raw θ hR,
      Pi.smul_apply, smul_eq_mul, fockBasis_apply]
    obtain ⟨pq, hpq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hRb := (isBoundedSubPartition_def k G R).mp (mem_boundedSubPartitions.mp hR)
    obtain ⟨g, hg⟩ := Finset.card_pos.mp (hRb.1 pq hpq)
    have hneq : G ≠ (G ∪ R.biUnion Prod.snd) \ R.biUnion Prod.fst := fun h ↦
      (Finset.mem_sdiff.mp (h ▸ hRb.2.2.2.1 pq hpq hg)).2 (Finset.mem_biUnion.mpr ⟨pq, hpq, hg⟩)
    simp [hneq]
  · exact fun h ↦ absurd (mem_boundedSubPartitions.mpr
      ((isBoundedSubPartition_def k G ∅).mpr (by simp))) h

/-- Scalar-multiple normalization: if `v = c • F(T_1, …, T_k) |G⟩`, then `v(G) = c`. -/
theorem apply_ref_eq_of_eq_smul_evalAnsatzFuncOnGenerators {l k : ℕ} {v : FockSpace l}
    {G : Finset (Fin l)} {c : ℂ} {θ : Finset (Fin l) → Finset (Fin l) → ℂ}
    (hv : v = c • evalAnsatzFuncOnGenerators k G θ (fockBasis G)) : v G = c := by
  rw [hv, Pi.smul_apply, smul_eq_mul, evalAnsatzFuncOnGenerators_fockBasis_apply_ref, mul_one]

/-- Exact excitation amplitude `(F(T_1, …, T_k) |G⟩)((G ∪ Q) \ P)` for arbitrary `θ`. -/
theorem evalAnsatzFuncOnGenerators_fockBasis_apply_excitation {l : ℕ} (k : ℕ)
    (θ : Finset (Fin l) → Finset (Fin l) → ℂ) {G P Q : Finset (Fin l)}
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q)
    (hPG : P ⊆ G) (hQG : Q ⊆ Finset.univ \ G) :
    evalAnsatzFuncOnGenerators k G θ (fockBasis G) ((G ∪ Q) \ P) =
      ∑ R ∈ boundedPairPartitions k P Q,
        (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
          ∏ pq ∈ R, (θ pq.1 pq.2 * (shuffleSign (G \ pq.1) pq.1 : ℂ)) := by
  rw [evalAnsatzFuncOnGenerators_fockBasis k θ hG_ord, Finset.sum_apply]
  obtain ⟨hPeq, hQeq⟩ := sdiff_excitation_eq hPG hQG
  rw [Finset.sum_eq_single P]
  · rw [Finset.sum_apply, Finset.sum_eq_single Q]
    · simp
    · intro Q' hQ' hne; simp [fockBasis_apply, show (G ∪ Q) \ P ≠ (G ∪ Q') \ P from fun h ↦
        hne (by rw [← hQeq, ← (sdiff_excitation_eq hPG (Finset.mem_powerset.mp hQ')).2, h])]
    · exact fun h ↦ absurd (Finset.mem_powerset.mpr hQG) h
  · intro P' hP' hne
    rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun Q' hQ' ↦ ?_
    simp [fockBasis_apply, show (G ∪ Q) \ P ≠ (G ∪ Q') \ P' from fun h ↦ hne (by
      rw [← hPeq, ← (sdiff_excitation_eq (Finset.mem_powerset.mp hP')
        (Finset.mem_powerset.mp hQ')).1, h])]
  · exact fun h ↦ absurd (Finset.mem_powerset.mpr hPG) h

private lemma card_fst_lt_of_mem_pairPartitions_erase {ι : Type*} [DecidableEq ι]
    {P Q : Finset ι} {R : Finset (Finset ι × Finset ι)}
    (hR : R ∈ (pairPartitions P Q).erase {(P, Q)}) {pq : Finset ι × Finset ι} (hpq : pq ∈ R) :
    pq.1.card < P.card := by
  rcases Finset.mem_erase.mp hR with ⟨hne, hRm⟩
  have hRp := mem_pairPartitions.mp hRm
  rcases (isPairPartition_def P Q R).mp hRp with ⟨hpos, hcard, hd₁, _, _, _⟩
  refine lt_of_le_of_ne (hRp.card_fst_le hpq) fun heq ↦ hne ?_
  have hp1 : pq.1 = P := Finset.eq_of_subset_of_card_le (hRp.subset_fst hpq) heq.ge
  have hpq_eq : pq = (P, Q) := Prod.ext hp1 (Finset.eq_of_subset_of_card_le
    (hRp.subset_snd hpq) (by rw [← hcard pq hpq, ← hRp.card_eq, heq]))
  ext x; simp only [Finset.mem_singleton]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hpq_eq ▸ hpq⟩
  by_contra hxne
  have hdisj : Disjoint x.1 pq.1 := hd₁ hx hpq (fun h ↦ hxne (h.trans hpq_eq))
  rw [hp1, Finset.disjoint_iff_inter_eq_empty, Finset.inter_eq_left.mpr (hRp.subset_fst hx)]
    at hdisj
  have hpx := hpos x hx; rw [hdisj, Finset.card_empty] at hpx; omega

/-- Converse connected-amplitude recovery (`|P| ≤ k`) and vanishing (`k < |P|`) from the
ansatz `v = c • F(T_1, …, T_k) |G⟩` when `c ≠ 0` and $G < [l] \setminus G$. -/
theorem connectedAmplitude_eq_of_ansatz {l k : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    {c : ℂ} {θ : Finset (Fin l) → Finset (Fin l) → ℂ}
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hc : c ≠ 0)
    (hv_eq : v = c • evalAnsatzFuncOnGenerators k G θ (fockBasis G))
    (hPG : P ⊆ G) (hQG : Q ⊆ Finset.univ \ G) (hP1 : 1 ≤ P.card) (hPQ : P.card = Q.card) :
    connectedAmplitude v G P Q =
      if P.card ≤ k then θ P Q * (shuffleSign (G \ P) P : ℂ) else 0 := by
  have hvN : IsNParticleState G.card v := mem_nParticleSubspace_iff.mp
    (hv_eq ▸ (nParticleSubspace l G.card).smul_mem c
      (mem_nParticleSubspace_iff.mpr (isNParticleState_evalAnsatzFuncOnGenerators k G θ)))
  have hvG_eq := apply_ref_eq_of_eq_smul_evalAnsatzFuncOnGenerators hv_eq
  have hvG : v G ≠ 0 := hvG_eq ▸ hc
  suffices h : ∀ m : ℕ, ∀ P Q : Finset (Fin l), P.card = m → P ⊆ G → Q ⊆ Finset.univ \ G →
      1 ≤ P.card → P.card = Q.card → connectedAmplitude v G P Q =
        if P.card ≤ k then θ P Q * (shuffleSign (G \ P) P : ℂ) else 0 from
    h P.card P Q rfl hPG hQG hP1 hPQ
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P Q hm hPG hQG hP1 hPQ
    let K := max k m
    have hPK : P.card ≤ K := hm ▸ le_max_right k m
    have hwick := general_wick_cumulant_expansion_of_le hvN rfl hPG
      (Disjoint.mono_right hQG Finset.disjoint_sdiff) hPQ hPK hvG
    have hans : v ((G ∪ Q) \ P) / v G =
        ∑ R ∈ boundedPairPartitions k P Q,
          (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, (θ pq.1 pq.2 * (shuffleSign (G \ pq.1) pq.1 : ℂ)) := by
      rw [hvG_eq, hv_eq, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hc,
        evalAnsatzFuncOnGenerators_fockBasis_apply_excitation k θ hG_ord hPG hQG]
    have hsing_mem := singleton_mem_pairPartitions hP1 hPQ
    have hsing_K : ({(P, Q)} : Finset _) ∈ boundedPairPartitions K P Q :=
      (pairPartitions_eq_boundedPairPartitions hPK).symm ▸ hsing_mem
    rw [← Finset.add_sum_erase _ _ hsing_mem,
      wickCoeffNu_of_norm_le_one (by rw [multiplicityNorm_partitionMultiplicity hsing_K]; simp)]
      at hwick
    simp only [Complex.ofReal_one, one_mul, partitionSign_singleton, Int.cast_one,
      Finset.prod_singleton] at hwick
    let f_ans : Finset (Finset (Fin l) × Finset (Fin l)) → ℂ := fun R ↦
      (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
        ∏ pq ∈ R, (θ pq.1 pq.2 * (shuffleSign (G \ pq.1) pq.1 : ℂ))
    have hsub_erase :=
      Finset.erase_subset_erase {(P, Q)} (boundedPairPartitions_subset_pairPartitions k P Q)
    have herase_eq :
        (∑ R ∈ (pairPartitions P Q).erase {(P, Q)},
          (wickCoeffNu (partitionMultiplicity K R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2) =
        ∑ R ∈ (boundedPairPartitions k P Q).erase {(P, Q)}, f_ans R := by
      rw [← Finset.sum_subset hsub_erase]
      · refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hRb := (Finset.mem_erase.mp hR).2
        obtain ⟨hRp, hb⟩ := mem_boundedPairPartitions.mp hRb
        rcases (isPairPartition_def P Q R).mp hRp with ⟨hpos, hcard, _, _, _, _⟩
        rw [wickCoeffNu_cast_invariance (le_max_left k m) hRb, Finset.prod_congr rfl fun pq hpq ↦
          by rw [ih pq.1.card (hm ▸ card_fst_lt_of_mem_pairPartitions_erase (hsub_erase hR) hpq)
            pq.1 pq.2 rfl ((hRp.subset_fst hpq).trans hPG) ((hRp.subset_snd hpq).trans hQG)
            (hpos pq hpq) (hcard pq hpq), ite_eq_left_iff.mpr fun h ↦ absurd (hb pq hpq) h]]
      · intro R hR hnot
        have hRp := mem_pairPartitions.mp (Finset.mem_erase.mp hR).2
        rcases (isPairPartition_def P Q R).mp hRp with ⟨hpos, hcard, _, _, _, _⟩
        obtain ⟨pq, hpq, hk_lt⟩ : ∃ pq ∈ R, k < pq.1.card := by
          by_contra hle; push Not at hle
          exact hnot (Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hR).1, mem_boundedPairPartitions.mpr ⟨hRp, hle⟩⟩)
        rw [Finset.prod_eq_zero hpq (by
          rw [ih pq.1.card (hm ▸ card_fst_lt_of_mem_pairPartitions_erase hR hpq) pq.1 pq.2 rfl
            ((hRp.subset_fst hpq).trans hPG) ((hRp.subset_snd hpq).trans hQG) (hpos pq hpq)
            (hcard pq hpq), ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr hk_lt)]),
          mul_zero]
    rw [herase_eq] at hwick
    by_cases hk : P.card ≤ k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      have hsing_k : ({(P, Q)} : Finset _) ∈ boundedPairPartitions k P Q :=
        mem_boundedPairPartitions.mpr ⟨mem_pairPartitions.mp hsing_mem,
          fun pq hpq ↦ by simp only [Finset.mem_singleton] at hpq; subst hpq; exact hk⟩
      rw [← Finset.add_sum_erase _ _ hsing_k] at hans
      change v ((G ∪ Q) \ P) / v G =
        f_ans {(P, Q)} + ∑ x ∈ (boundedPairPartitions k P Q).erase {(P, Q)}, f_ans x at hans
      have hsing_val : f_ans {(P, Q)} = θ P Q * (shuffleSign (G \ P) P : ℂ) := by
        dsimp only [f_ans]
        rw [wickCoeffNu_of_norm_le_one
            (by rw [multiplicityNorm_partitionMultiplicity hsing_k]; simp),
          Complex.ofReal_one, one_mul, partitionSign_singleton, Int.cast_one, one_mul,
          Finset.prod_singleton]
      rw [hsing_val, hwick] at hans; exact add_right_cancel hans
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      have hnot_k : ({(P, Q)} : Finset _) ∉ boundedPairPartitions k P Q := fun hmem ↦
        hk ((mem_boundedPairPartitions.mp hmem).2 (P, Q) (Finset.mem_singleton_self _))
      rw [Finset.erase_eq_of_notMem hnot_k] at hwick
      dsimp only [f_ans] at hwick; rw [← hans] at hwick; linear_combination -hwick

/-- Connected-amplitude recovery from the ansatz when `1 ≤ |P| = |Q| ≤ k`. -/
theorem connectedAmplitude_eq_of_ansatz_le {l k : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    {c : ℂ} {θ : Finset (Fin l) → Finset (Fin l) → ℂ}
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hc : c ≠ 0)
    (hv_eq : v = c • evalAnsatzFuncOnGenerators k G θ (fockBasis G))
    (hPG : P ⊆ G) (hQG : Q ⊆ Finset.univ \ G) (hP1 : 1 ≤ P.card) (hPQ : P.card = Q.card)
    (hk : P.card ≤ k) : connectedAmplitude v G P Q = θ P Q * (shuffleSign (G \ P) P : ℂ) := by
  rw [connectedAmplitude_eq_of_ansatz hG_ord hc hv_eq hPG hQG hP1 hPQ,
    ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- Parameter recovery from the ansatz: `θ P Q = canonicalAnsatzParams v G P Q`. -/
theorem canonicalAnsatzParams_eq_of_ansatz {l k : ℕ} {v : FockSpace l} {G P Q : Finset (Fin l)}
    {c : ℂ} {θ : Finset (Fin l) → Finset (Fin l) → ℂ}
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hc : c ≠ 0)
    (hv_eq : v = c • evalAnsatzFuncOnGenerators k G θ (fockBasis G))
    (hPG : P ⊆ G) (hQG : Q ⊆ Finset.univ \ G) (hP1 : 1 ≤ P.card) (hPQ : P.card = Q.card)
    (hk : P.card ≤ k) : θ P Q = canonicalAnsatzParams v G P Q := by
  rw [canonicalAnsatzParams_apply,
    connectedAmplitude_eq_of_ansatz_le hG_ord hc hv_eq hPG hQG hP1 hPQ hk,
    mul_assoc, shuffleSign_cast_mul_self, mul_one]

/-- Higher connected-amplitude vanishing from the ansatz when `k < |P| = |Q|`. -/
theorem connectedAmplitude_eq_zero_of_ansatz_lt {l k : ℕ} {v : FockSpace l}
    {G P Q : Finset (Fin l)} {c : ℂ} {θ : Finset (Fin l) → Finset (Fin l) → ℂ}
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hc : c ≠ 0)
    (hv_eq : v = c • evalAnsatzFuncOnGenerators k G θ (fockBasis G))
    (hPG : P ⊆ G) (hQG : Q ⊆ Finset.univ \ G) (hPQ : P.card = Q.card) (hk : k < P.card) :
    connectedAmplitude v G P Q = 0 := by
  rw [connectedAmplitude_eq_of_ansatz hG_ord hc hv_eq hPG hQG (by omega) hPQ,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_le.mpr hk)]

private lemma wick_cumulant_decomposition_of_vanishing_cumulants {l k n : ℕ} {v : FockSpace l}
    {G P Q : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hPG : P ⊆ G) (hQG : Q ⊆ Finset.univ \ G) (hPQ : P.card = Q.card) (hvG : v G ≠ 0)
    (hvan : ∀ P' ⊆ G, ∀ Q' ⊆ Finset.univ \ G, P'.card = Q'.card → k < P'.card →
      connectedAmplitude v G P' Q' = 0) :
    v ((G ∪ Q) \ P) / v G =
      ∑ R ∈ boundedPairPartitions k P Q,
        (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
          ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2 := by
  rw [general_wick_cumulant_expansion_of_le (K := max k l) hv hG hPG
      (Disjoint.mono_right hQG Finset.disjoint_sdiff) hPQ
      (((Finset.card_le_univ P).trans (by simp)).trans (Nat.le_max_right k l)) hvG,
    ← Finset.sum_subset (boundedPairPartitions_subset_pairPartitions k P Q)]
  · exact Finset.sum_congr rfl fun R hR ↦ by
      rw [wickCoeffNu_cast_invariance (Nat.le_max_left k l) hR]
  · intro R hRm hnot
    have hR := mem_pairPartitions.mp hRm
    obtain ⟨pq, hpq, hkpq⟩ : ∃ pq ∈ R, k < pq.1.card := by
      by_contra hle; push Not at hle; exact hnot (mem_boundedPairPartitions.mpr ⟨hR, hle⟩)
    rw [Finset.prod_eq_zero hpq (hvan pq.1 ((hR.subset_fst hpq).trans hPG) pq.2
      ((hR.subset_snd hpq).trans hQG) (((isPairPartition_def P Q R).mp hR).2.1 pq hpq) hkpq),
      mul_zero]

/-- **Converse of Theorem 3**: `v = c • F(T_1, …, T_k) |G⟩` (`c ≠ 0`) implies `IsNParticleState`,
`v G = c`, parameter recovery, vanishing higher cumulants (`k < |P|`), recursive extended Wick,
and the generalized Wick cumulant expansion. -/
theorem non_slater_ansatz_converse {l k n : ℕ} {v : FockSpace l} {G : Finset (Fin l)} {c : ℂ}
    {θ : Finset (Fin l) → Finset (Fin l) → ℂ} (hc : c ≠ 0)
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hG : G.card = n)
    (hv_eq : v = c • evalAnsatzFuncOnGenerators k G θ (fockBasis G)) :
    IsNParticleState n v ∧ v G = c ∧
      (∀ pq ∈ ansatzParamPairs l G k, θ pq.1 pq.2 = canonicalAnsatzParams v G pq.1 pq.2) ∧
      (∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card → k < P.card →
        connectedAmplitude v G P Q = 0) ∧
      (∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card → k < P.card →
        v ((G ∪ Q) \ P) / v G =
          ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
            ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
              (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
              (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G)) ∧
      (∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card →
        v ((G ∪ Q) \ P) / v G =
          ∑ R ∈ boundedPairPartitions k P Q,
            (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
              ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2) := by
  have hvN : IsNParticleState n v := hG ▸ mem_nParticleSubspace_iff.mp
    (hv_eq ▸ (nParticleSubspace l G.card).smul_mem c
      (mem_nParticleSubspace_iff.mpr (isNParticleState_evalAnsatzFuncOnGenerators k G θ)))
  have hvG_eq := apply_ref_eq_of_eq_smul_evalAnsatzFuncOnGenerators hv_eq
  have hvG : v G ≠ 0 := hvG_eq ▸ hc
  have hvan : ∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card → k < P.card →
      connectedAmplitude v G P Q = 0 := fun _ hPG _ hQG hPQ hk ↦
    connectedAmplitude_eq_zero_of_ansatz_lt hG_ord hc hv_eq hPG hQG hPQ hk
  refine ⟨hvN, hvG_eq, fun pq hpq ↦ ?_, hvan, fun P hPG Q hQG hPQ hk ↦ sub_eq_zero.mp
    (by rw [← connectedAmplitude_def]; exact hvan P hPG Q hQG hPQ hk), fun _ hPG _ hQG hPQ ↦
    wick_cumulant_decomposition_of_vanishing_cumulants hvN hG hPG hQG hPQ hvG hvan⟩
  obtain ⟨hPG, hQG, h1, hle, hPQ⟩ := mem_ansatzParamPairs.mp hpq
  exact canonicalAnsatzParams_eq_of_ansatz hG_ord hc hv_eq hPG hQG h1 hPQ hle

/-- Converse of Theorem 3 specialized to $G = \mathrm{initialModes}\,l\,n$. -/
theorem non_slater_ansatz_converse_initialModes {l k n : ℕ} {v : FockSpace l} {c : ℂ}
    {θ : Finset (Fin l) → Finset (Fin l) → ℂ} (hc : c ≠ 0) (hn : n ≤ l)
    (hv_eq : v =
      c • evalAnsatzFuncOnGenerators k (initialModes l n) θ (fockBasis (initialModes l n))) :
    IsNParticleState n v ∧ v (initialModes l n) = c ∧
      (∀ pq ∈ ansatzParamPairs l (initialModes l n) k,
        θ pq.1 pq.2 = canonicalAnsatzParams v (initialModes l n) pq.1 pq.2) ∧
      (∀ P ⊆ initialModes l n, ∀ Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n,
        P.card = Q.card → k < P.card → connectedAmplitude v (initialModes l n) P Q = 0) ∧
      (∀ P ⊆ initialModes l n, ∀ Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n,
        P.card = Q.card → k < P.card →
          v ((initialModes l n ∪ Q) \ P) / v (initialModes l n) =
            ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
              ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
                (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
                (v ((initialModes l n ∪ Q') \ P') / v (initialModes l n)) *
                (v ((initialModes l n ∪ (Q \ Q')) \ (P \ P')) / v (initialModes l n))) ∧
      (∀ P ⊆ initialModes l n, ∀ Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n,
        P.card = Q.card →
          v ((initialModes l n ∪ Q) \ P) / v (initialModes l n) =
            ∑ R ∈ boundedPairPartitions k P Q,
              (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
                ∏ pq ∈ R, connectedAmplitude v (initialModes l n) pq.1 pq.2) :=
  non_slater_ansatz_converse hc initialModes_lt_compl (card_initialModes hn) hv_eq

/-- **Fig. 1(d) (`Ansatz ⇔ Generalized Wick`)**: equivalence with the $k$-bounded Wick
cumulant expansion. -/
theorem non_slater_ansatz_iff_generalized_wick {l k n : ℕ} {v : FockSpace l}
    {G : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hvG : v G ≠ 0) :
    (∃ θ : Finset (Fin l) → Finset (Fin l) → ℂ,
      v = v G • evalAnsatzFuncOnGenerators k G θ (fockBasis G)) ↔
    (∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card →
      v ((G ∪ Q) \ P) / v G =
        ∑ R ∈ boundedPairPartitions k P Q,
          (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2) :=
  ⟨fun ⟨_, h⟩ ↦ (non_slater_ansatz_converse hvG hG_ord hG h).2.2.2.2.2,
   fun hwick ↦ ⟨canonicalAnsatzParams v G, by
     rw [evalAnsatzFuncOnGenerators_eq_ansatzOperatorSeries]
     exact eq_smul_ansatzOperatorSeries_of_wick_cumulant hv hG hG_ord hvG hwick⟩⟩

/-- **Fig. 1(d) (`Ansatz ⇔ Vanishing higher cumulants`)**: equivalence with vanishing higher
connected amplitudes for $|P| = |Q| > k$. -/
theorem non_slater_ansatz_iff_vanishing_higher_cumulants {l k n : ℕ} {v : FockSpace l}
    {G : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hvG : v G ≠ 0) :
    (∃ θ : Finset (Fin l) → Finset (Fin l) → ℂ,
      v = v G • evalAnsatzFuncOnGenerators k G θ (fockBasis G)) ↔
    (∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card → k < P.card →
      connectedAmplitude v G P Q = 0) :=
  ⟨fun ⟨_, h⟩ ↦ (non_slater_ansatz_converse hvG hG_ord hG h).2.2.2.1,
   fun hvan ↦ (non_slater_ansatz_iff_generalized_wick hv hG hG_ord hvG).mpr
     (fun _ hPG _ hQG hPQ ↦
       wick_cumulant_decomposition_of_vanishing_cumulants hv hG hPG hQG hPQ hvG hvan)⟩

/-- **Fig. 1(d) (`Ansatz ⇔ Recursive extended Wick`)**: equivalence with the recursive extended
Wick equation for $|P| = |Q| > k$. -/
theorem non_slater_ansatz_iff_wick_recursion {l k n : ℕ} {v : FockSpace l}
    {G : Finset (Fin l)} (hv : IsNParticleState n v) (hG : G.card = n)
    (hG_ord : ∀ g ∈ G, ∀ q ∈ Finset.univ \ G, g < q) (hvG : v G ≠ 0) :
    (∃ θ : Finset (Fin l) → Finset (Fin l) → ℂ,
      v = v G • evalAnsatzFuncOnGenerators k G θ (fockBasis G)) ↔
    (∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card → k < P.card →
      v ((G ∪ Q) \ P) / v G =
        ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
          ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
            (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
            (v ((G ∪ Q') \ P') / v G) * (v ((G ∪ (Q \ Q')) \ (P \ P')) / v G)) := by
  rw [non_slater_ansatz_iff_vanishing_higher_cumulants hv hG hG_ord hvG]
  exact forall₅_congr fun P _ Q _ _ ↦ forall_congr' fun _ ↦ by
    rw [connectedAmplitude_def, sub_eq_zero]

/-- Specialization of `non_slater_ansatz_iff_generalized_wick` to `initialModes`. -/
theorem non_slater_ansatz_iff_generalized_wick_initialModes {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) (hn : n ≤ l) (hvG : v (initialModes l n) ≠ 0) :
    (∃ θ : Finset (Fin l) → Finset (Fin l) → ℂ,
      v = v (initialModes l n) •
        evalAnsatzFuncOnGenerators k (initialModes l n) θ (fockBasis (initialModes l n))) ↔
    (∀ P ⊆ initialModes l n, ∀ Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n,
      P.card = Q.card → v ((initialModes l n ∪ Q) \ P) / v (initialModes l n) =
        ∑ R ∈ boundedPairPartitions k P Q,
          (wickCoeffNu (partitionMultiplicity k R) : ℂ) * (partitionSign R : ℂ) *
            ∏ pq ∈ R, connectedAmplitude v (initialModes l n) pq.1 pq.2) :=
  non_slater_ansatz_iff_generalized_wick hv (card_initialModes hn) initialModes_lt_compl hvG

/-- Specialization of `non_slater_ansatz_iff_vanishing_higher_cumulants` to `initialModes`. -/
theorem non_slater_ansatz_iff_vanishing_higher_cumulants_initialModes {l k n : ℕ}
    {v : FockSpace l} (hv : IsNParticleState n v) (hn : n ≤ l)
    (hvG : v (initialModes l n) ≠ 0) :
    (∃ θ : Finset (Fin l) → Finset (Fin l) → ℂ,
      v = v (initialModes l n) •
        evalAnsatzFuncOnGenerators k (initialModes l n) θ (fockBasis (initialModes l n))) ↔
    (∀ P ⊆ initialModes l n, ∀ Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n,
      P.card = Q.card → k < P.card → connectedAmplitude v (initialModes l n) P Q = 0) :=
  non_slater_ansatz_iff_vanishing_higher_cumulants hv (card_initialModes hn)
    initialModes_lt_compl hvG

/-- Specialization of `non_slater_ansatz_iff_wick_recursion` to `initialModes`. -/
theorem non_slater_ansatz_iff_wick_recursion_initialModes {l k n : ℕ} {v : FockSpace l}
    (hv : IsNParticleState n v) (hn : n ≤ l) (hvG : v (initialModes l n) ≠ 0) :
    (∃ θ : Finset (Fin l) → Finset (Fin l) → ℂ,
      v = v (initialModes l n) •
        evalAnsatzFuncOnGenerators k (initialModes l n) θ (fockBasis (initialModes l n))) ↔
    (∀ P ⊆ initialModes l n, ∀ Q ⊆ (Finset.univ : Finset (Fin l)) \ initialModes l n,
      P.card = Q.card → k < P.card →
        v ((initialModes l n ∪ Q) \ P) / v (initialModes l n) =
          ∑ P' ∈ P.ssubsets, ∑ Q' ∈ Q.ssubsets,
            ((-1 : ℤ) ^ ((P \ P').card + 1) : ℂ) * ((P'.card : ℂ) / (P.card : ℂ)) *
              (shuffleSign (P \ P') P' : ℂ) * (shuffleSign Q' (Q \ Q') : ℂ) *
              (v ((initialModes l n ∪ Q') \ P') / v (initialModes l n)) *
              (v ((initialModes l n ∪ (Q \ Q')) \ (P \ P')) / v (initialModes l n))) :=
  non_slater_ansatz_iff_wick_recursion hv (card_initialModes hn) initialModes_lt_compl hvG

/-- **Fig. 1(c) strict `⇒` separation witness**: for $(l, n, k) = (4, 2, 2)$, `fourTwoBellWitness`
lies outside $\mathcal{G}_2$ (`pluckerComponent 2 v ∅ univ ≠ 0`) while satisfying both the $k = 2$
non-Slater ansatz and the $k = 2$ generalized Wick cumulant expansion. -/
theorem fourTwoBellWitness_ansatz_not_inCorrelatedClass_two :
    let v := fourTwoBellWitness
    let G := initialModes 4 2
    fockNormSq v = 1 ∧ IsNParticleState 2 v ∧ v G ≠ 0 ∧
      pluckerComponent 2 v ∅ Finset.univ ≠ 0 ∧ ¬ InCorrelatedClass 2 2 v ∧
      v = v G • evalAnsatzFuncOnGenerators 2 G (canonicalAnsatzParams v G) (fockBasis G) ∧
      (∀ P ⊆ G, ∀ Q ⊆ Finset.univ \ G, P.card = Q.card →
        v ((G ∪ Q) \ P) / v G =
          ∑ R ∈ boundedPairPartitions 2 P Q,
            (wickCoeffNu (partitionMultiplicity 2 R) : ℂ) * (partitionSign R : ℂ) *
              ∏ pq ∈ R, connectedAmplitude v G pq.1 pq.2) := by
  dsimp only
  have hn := isNParticleState_fourTwoBellWitness
  have hvG := fourTwoBellWitness_apply_initialModes_ne_zero
  have hplucker : pluckerComponent 2 fourTwoBellWitness ∅ Finset.univ = 1 := by
    rw [pluckerComponent_def,
      ← Finset.sum_subset (s₁ := ({({0, 1} : Finset (Fin 4)), {2, 3}} : Finset _)) (by decide)]
    · have hne01 : ({0, 1} : Finset (Fin 4)) ≠ {2, 3} := by decide
      have hsets : (Finset.univ : Finset (Fin 4)) \ {0, 1} = {2, 3} ∧
          (Finset.univ : Finset (Fin 4)) \ {2, 3} = {0, 1} := by decide
      have hsigns : shuffleSign ({2, 3} : Finset (Fin 4)) {0, 1} = 1 ∧
          shuffleSign ({0, 1} : Finset (Fin 4)) {2, 3} = 1 := by
        simp only [shuffleSign_def, inversions_def]; decide
      rw [Finset.sum_pair hne01, hsets.1, hsets.2, shuffleSign_empty_left, shuffleSign_empty_left,
        hsigns.1, hsigns.2, Int.cast_one]
      simp only [Finset.empty_union, one_mul, fourTwoBellWitness_apply, ↓reduceIte, hne01,
        hne01.symm, add_zero, zero_add, mul_one]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, inv_sqrt_two_mul_self]; norm_num
    · intro R _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [fourTwoBellWitness_apply, hnot.1, hnot.2]
  have hplucker_ne : pluckerComponent 2 fourTwoBellWitness ∅ Finset.univ ≠ 0 :=
    hplucker ▸ one_ne_zero
  have hnotG2 : ¬ InCorrelatedClass 2 2 fourTwoBellWitness := fun hG2 ↦
    hplucker_ne (((inCorrelatedClass_iff_pluckerComponent 2 2 _).mp hG2).2 ∅ Finset.univ)
  have hvan : ∀ P ⊆ initialModes 4 2, ∀ Q ⊆ (Finset.univ : Finset (Fin 4)) \ initialModes 4 2,
      P.card = Q.card → 2 < P.card →
        connectedAmplitude fourTwoBellWitness (initialModes 4 2) P Q = 0 := fun P hPG _ _ _ hlt ↦
    by have hle := Finset.card_le_card hPG; rw [card_initialModes (by decide)] at hle; omega
  have hwick := fun P (hPG : P ⊆ initialModes 4 2) Q
      (hQG : Q ⊆ (Finset.univ : Finset (Fin 4)) \ initialModes 4 2) (hPQ : P.card = Q.card) ↦
    wick_cumulant_decomposition_of_vanishing_cumulants hn (card_initialModes (by decide))
      hPG hQG hPQ hvG hvan
  exact ⟨fockNormSq_fourTwoBellWitness, hn, hvG, hplucker_ne, hnotG2,
    by rw [evalAnsatzFuncOnGenerators_eq_ansatzOperatorSeries]
       exact eq_smul_ansatzOperatorSeries_of_wick_cumulant hn (card_initialModes (by decide))
         initialModes_lt_compl hvG hwick, hwick⟩

end ConverseAndEquivalence

end Papers.arxiv_2309_07956
