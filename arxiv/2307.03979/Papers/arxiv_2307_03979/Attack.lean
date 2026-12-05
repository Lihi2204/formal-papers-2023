module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Adamoudis, K. A. Draziotis, D. Poulakis,
   "Attacking (EC)DSA scheme with ephemeral keys sharing specific bits", arXiv:2307.03979,
   https://arxiv.org/abs/2307.03979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_03979.AttackLattice
public import Papers.arxiv_2307_03979.KannanEnumeration
public import Papers.arxiv_2307_03979.LatticeBallBound
public import Papers.arxiv_2307_03979.SignatureSchemes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Algorithm 4.1, Theorem 1.1, Remarks 1.2 & 4.2, and Joint Non-Vacuity Witnesses

This module formalizes Algorithm 4.1 (`ATTACK-DSA` / ECDSA variant, `main.tex:412-460`),
Theorem 1.1 (`main.tex:197-225`), and Remarks 1.2 and 4.2 (`main.tex:235-238, 465-470`) of
Adamoudis, Draziotis, and Poulakis (`arXiv:2307.03979`), together with unconditional concrete
joint-hypothesis non-vacuity witnesses for both DSA and ECDSA.

## Main definitions

* `Papers.arxiv_2307_03979.candKey`: extracts the candidate private key `-u_{n+1} mod q`.
* `Papers.arxiv_2307_03979.attackCandidates`, `attackAllCandidates`: LLL reduction followed by
  exact rational Kannan enumeration of `B_{v_i}(2^ℓ √(n+1)) ∩ L_i`.
* `Papers.arxiv_2307_03979.attackDSA`, `attackECDSA`: Algorithm 4.1 (`main.tex:412-460`, with
  the typos `r_i s_i⁻¹` on line 422 and `mod q` on line 455 repaired).
* `Papers.arxiv_2307_03979.attackCandidateChecks`, `attackEnumNodes`: exact work metrics for
  candidate public-key checks and Kannan enumeration nodes.

## Main results

* `Papers.arxiv_2307_03979.attackDSA_correct`, `attackECDSA_correct`: deterministic private-key
  recovery by Algorithm 4.1.
* `Papers.arxiv_2307_03979.attackLLL_swapCount_le`: polynomial `O(n² (ℓ + log n))` exchange-step
  bound for any `3/4`-LLL run on an attack lattice `L_i`.
* `Papers.arxiv_2307_03979.theorem_1_1_dsa`, `theorem_1_1_ecdsa`: combined Theorem 1.1
  (exact recovery, forced `δ * n ≤ ℓ`, exact candidate-check bound matching `main.tex:222-223`,
  unconditional `3/4`-LLL Kannan enumeration tree bound, and polynomial LLL exchange-step bound).
* `Papers.arxiv_2307_03979.remark_1_2_poly_in_bitLength`: when `ℓ ≤ δ * n`, Hypothesis (2)
  forces `δ * n = ℓ` and all work bounds are polynomial in `ℓ` for fixed `n`.
* `Papers.arxiv_2307_03979.theorem_1_1_dsa_nonvacuity`,
  `Papers.arxiv_2307_03979.theorem_1_1_ecdsa_nonvacuity`: unconditional joint-hypothesis
  witnesses for both DSA (`p = 149, q = 37`) and ECDSA (`p = 31, q = 37`).
-/

public section

namespace Papers.arxiv_2307_03979

open Cslib.Algorithms.LatticeReduction InnerProductSpace Metric

/-! ## Algorithm 4.1 and Exact Work Metrics -/

/-- Candidate private key `-u_{n+1} mod q` extracted from the last coordinate of a lattice vector
`u ∈ L_i` (`main.tex:390, 456`). -/
@[expose] def candKey {n : ℕ} (q : ℕ) (u : Fin (n + 1) → ℤ) : ℕ :=
  ((-u (Fin.last n)) % (q : ℤ)).toNat

theorem candKey_neg_nat {n q a : ℕ} (ha : a < q) {u : Fin (n + 1) → ℤ}
    (hu : u (Fin.last n) = -(a : ℤ)) :
    candKey q u = a := by
  unfold candKey
  rw [hu, neg_neg]
  have hmod : (a : ℤ) % (q : ℤ) = (a : ℤ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast ha)
  rw [hmod]
  exact Int.toNat_natCast a

/-- Candidate lattice vectors enumerated in iteration `i` of Algorithm 4.1 (`main.tex:428-454`):
computes `B_i := lll (attackBasis q δ C_i)` and runs exact rational Kannan enumeration on
`B_{v_i}(2^ℓ √(n+1)) ∩ L_i`. -/
def attackCandidates {n q : ℕ} (ℓ δ δL : ℕ)
    (A B : Fin (n + 1) → ZMod q) (i : Fin (n + 1)) : List (Fin (n + 1) → ℤ) :=
  let C : Fin n → ℕ := fun j => (diffCoeffC A δL i j).val
  let D : Fin n → ℕ := fun j => (diffCoeffD B δL i j).val
  let B_lll := lll (attackBasis q δ C)
  let t : Fin (n + 1) → ℚ := fun c => ((targetVectorInt ℓ δ D)[c] : ℚ)
  let Rsq : ℚ := (((2 ^ ℓ : ℕ) ^ 2 * (n + 1) : ℕ) : ℚ)
  kannanEnum B_lll t Rsq

/-- Concatenated list of all candidate lattice vectors across all `n + 1` iterations
`i = 0, …, n` of Algorithm 4.1 (`main.tex:425`). -/
def attackAllCandidates {n q : ℕ} (ℓ δ δL : ℕ)
    (A B : Fin (n + 1) → ZMod q) : List (Fin (n + 1) → ℤ) :=
  (List.finRange (n + 1)).flatMap (attackCandidates ℓ δ δL A B)

/-- Total number of candidate public-key checks across all `n + 1` iterations of Algorithm 4.1. -/
def attackCandidateChecks {n q : ℕ} (ℓ δ δL : ℕ)
    (A B : Fin (n + 1) → ZMod q) : ℕ :=
  (attackAllCandidates ℓ δ δL A B).length

/-- Total number of recursive tree nodes visited by Kannan enumeration across all `n + 1`
iterations of Algorithm 4.1. -/
def attackEnumNodes {n q : ℕ} (ℓ δ δL : ℕ)
    (A B : Fin (n + 1) → ZMod q) : ℕ :=
  ∑ i : Fin (n + 1),
    let C : Fin n → ℕ := fun j => (diffCoeffC A δL i j).val
    let D : Fin n → ℕ := fun j => (diffCoeffD B δL i j).val
    let B_lll := lll (attackBasis q δ C)
    let t : Fin (n + 1) → ℚ := fun c => ((targetVectorInt ℓ δ D)[c] : ℚ)
    let Rsq : ℚ := (((2 ^ ℓ : ℕ) ^ 2 * (n + 1) : ℕ) : ℚ)
    kannanEnumNodes B_lll t Rsq

/-- Algorithm 4.1 for DSA (`ATTACK-DSA`, `main.tex:412-460`, with the index typo `r_i s_i⁻¹` on
line 422 and modulus typo `mod q` on line 455 repaired to `r_j s_j⁻¹` and `mod p`). -/
def attackDSA {M : Type*} {n : ℕ} (D : DSAParams M) (ℓ δ δL : ℕ)
    (R : ZMod D.p) (m : Fin (n + 1) → M) (sigs : Fin (n + 1) → Signature D.q) :
    Option ℕ :=
  let A : Fin (n + 1) → ZMod D.q := fun j => sigCoeffA (sigs j)
  let B : Fin (n + 1) → ZMod D.q := fun j => sigCoeffB (D.h (m j)) (sigs j)
  ((attackAllCandidates ℓ δ δL A B).find? fun u =>
    let a := candKey D.q u
    decide (0 < a ∧ a < D.q ∧ D.publicKey a = R)).map (candKey D.q)

/-- Algorithm 4.1 for ECDSA (`main.tex:412-460`, checking `a • P = Q` for each candidate key). -/
noncomputable def attackECDSA {M : Type*} {n : ℕ} (E : ECDSAParams M) (ℓ δ δL : ℕ)
    (Q : E.E.toAffine.Point) (m : Fin (n + 1) → M) (sigs : Fin (n + 1) → Signature E.q) :
    Option ℕ :=
  let A : Fin (n + 1) → ZMod E.q := fun j => sigCoeffA (sigs j)
  let B : Fin (n + 1) → ZMod E.q := fun j => sigCoeffB (E.h (m j)) (sigs j)
  ((attackAllCandidates ℓ δ δL A B).find? fun u =>
    let a := candKey E.q u
    @decide (0 < a ∧ a < E.q ∧ E.publicKey a = Q) (Classical.propDecidable _)).map (candKey E.q)

/-! ## Deterministic Correctness of Algorithm 4.1 -/

private theorem mem_attackAllCandidates_secret {n ℓ δ δL q a : ℕ}
    (hq : q.Prime) (hq_ne_two : q ≠ 2) (hq_lt : q < 2 ^ ℓ)
    (hδL : δL ≤ δ) (hδ : δ ≤ ℓ) (ha_lt : a < q)
    {k : Fin (n + 1) → ℕ} (hk_lt : ∀ j, k j < q)
    (hbits : SharesEdgeBits ℓ δ δL k)
    {A B : Fin (n + 1) → ZMod q}
    (hcong : ∀ j, (k j : ZMod q) + A j * (a : ZMod q) + B j = 0) :
    ∃ uInt ∈ attackAllCandidates ℓ δ δL A B, candKey q uInt = a := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ k Finset.univ_nonempty
  have hmin : ∀ j : Fin (n + 1), k i₀ ≤ k j := fun j => hi₀ j (Finset.mem_univ j)
  obtain ⟨uInt, hu_span, hu_last, _, hu_norm⟩ :=
    exists_secret_lattice_vector hq hq_ne_two hq_lt hδL hδ ha_lt hk_lt hbits hcong hmin
  refine ⟨uInt, ?_, candKey_neg_nat ha_lt hu_last⟩
  unfold attackAllCandidates
  rw [List.mem_flatMap]
  refine ⟨i₀, List.mem_finRange i₀, ?_⟩
  unfold attackCandidates
  set C : Fin n → ℕ := fun j => (diffCoeffC A δL i₀ j).val
  set D : Fin n → ℕ := fun j => (diffCoeffD B δL i₀ j).val
  have hli0 := linearIndependent_realRows_attackBasis (δ := δ) hq.pos C
  have hli := (isReduced_lll (attackBasis q δ C) hli0).2
  rw [mem_kannanEnum_iff _ hli]
  refine ⟨?_, ?_⟩
  · rwa [span_lll]
  · have ht_eq :
        ratToEuclidean (fun c : Fin (n + 1) => ((targetVectorInt ℓ δ D)[c] : ℚ)) =
          targetVector ℓ δ D := (targetVector_eq_ratToEuclidean ℓ δ D).symm
    rw [ht_eq]
    have hsq : ‖intToEuclidean uInt - targetVector ℓ δ D‖ ^ 2 <
        ((2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ)) ^ 2 :=
      pow_lt_pow_left₀ hu_norm (norm_nonneg _) (by norm_num)
    have hrhs : ((2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ)) ^ 2 =
        ((((2 ^ ℓ : ℕ) ^ 2 * (n + 1) : ℕ) : ℚ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    linarith

/-- Deterministic correctness of `attackDSA` (Algorithm 4.1 for DSA, `main.tex:412-460`). -/
theorem attackDSA_correct {M : Type*} {n ℓ δ δL a : ℕ}
    (D : DSAParams M) (hq_ne_two : D.q ≠ 2) (hq_lt : D.q < 2 ^ ℓ)
    (hδL : δL ≤ δ) (hδ : δ ≤ ℓ)
    (m : Fin (n + 1) → M) (k : Fin (n + 1) → ℕ) (sigs : Fin (n + 1) → Signature D.q)
    (hsigs : ∀ j, D.IsSignedBy a (m j) (k j) (sigs j))
    (hbits : SharesEdgeBits ℓ δ δL k) :
    attackDSA D ℓ δ δL (D.publicKey a) m sigs = some a := by
  have ha_pos : 0 < a := (hsigs 0).ha_pos
  have ha_lt : a < D.q := (hsigs 0).ha_lt
  let A : Fin (n + 1) → ZMod D.q := fun j => sigCoeffA (sigs j)
  let B : Fin (n + 1) → ZMod D.q := fun j => sigCoeffB (D.h (m j)) (sigs j)
  have hcong : ∀ j, (k j : ZMod D.q) + A j * (a : ZMod D.q) + B j = 0 := fun j =>
    D.signing_congruence (hsigs j)
  obtain ⟨u₀, hu₀_mem, hu₀_key⟩ :=
    mem_attackAllCandidates_secret D.hq hq_ne_two hq_lt hδL hδ ha_lt
      (fun j => (hsigs j).hk_lt) hbits hcong
  unfold attackDSA
  set p : (Fin (n + 1) → ℤ) → Bool := fun u =>
    let a' := candKey D.q u
    decide (0 < a' ∧ a' < D.q ∧ D.publicKey a' = D.publicKey a)
  have hp0 : p u₀ = true := by
    simp only [p, hu₀_key, decide_eq_true_eq]
    exact ⟨ha_pos, ha_lt, trivial⟩
  cases hfind : (attackAllCandidates ℓ δ δL A B).find? p with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind u₀ hu₀_mem
    exact absurd hp0 hfalse
  | some u =>
    have hpu : p u = true := List.find?_some hfind
    simp only [p, decide_eq_true_eq] at hpu
    obtain ⟨_, hu_lt, hu_pk⟩ := hpu
    have heq : candKey D.q u = a := D.secretKey_unique hu_lt ha_lt hu_pk
    change Option.map (candKey D.q) ((attackAllCandidates ℓ δ δL A B).find? p) = some a
    rw [hfind, Option.map_some, heq]

/-- Deterministic correctness of `attackECDSA` (Algorithm 4.1 for ECDSA, `main.tex:412-460`). -/
theorem attackECDSA_correct {M : Type*} {n ℓ δ δL a : ℕ}
    (E : ECDSAParams M) (hq_ne_two : E.q ≠ 2) (hq_lt : E.q < 2 ^ ℓ)
    (hδL : δL ≤ δ) (hδ : δ ≤ ℓ)
    (m : Fin (n + 1) → M) (k : Fin (n + 1) → ℕ) (sigs : Fin (n + 1) → Signature E.q)
    (hsigs : ∀ j, E.IsSignedBy a (m j) (k j) (sigs j))
    (hbits : SharesEdgeBits ℓ δ δL k) :
    attackECDSA E ℓ δ δL (E.publicKey a) m sigs = some a := by
  have ha_pos : 0 < a := (hsigs 0).ha_pos
  have ha_lt : a < E.q := (hsigs 0).ha_lt
  let A : Fin (n + 1) → ZMod E.q := fun j => sigCoeffA (sigs j)
  let B : Fin (n + 1) → ZMod E.q := fun j => sigCoeffB (E.h (m j)) (sigs j)
  have hcong : ∀ j, (k j : ZMod E.q) + A j * (a : ZMod E.q) + B j = 0 := fun j =>
    E.signing_congruence (hsigs j)
  obtain ⟨u₀, hu₀_mem, hu₀_key⟩ :=
    mem_attackAllCandidates_secret E.hq hq_ne_two hq_lt hδL hδ ha_lt
      (fun j => (hsigs j).hk_lt) hbits hcong
  unfold attackECDSA
  set p : (Fin (n + 1) → ℤ) → Bool := fun u =>
    let a' := candKey E.q u
    @decide (0 < a' ∧ a' < E.q ∧ E.publicKey a' = E.publicKey a) (Classical.propDecidable _)
  have hp0 : p u₀ = true := by
    simp only [p, hu₀_key, decide_eq_true_eq]
    exact ⟨ha_pos, ha_lt, trivial⟩
  cases hfind : (attackAllCandidates ℓ δ δL A B).find? p with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind u₀ hu₀_mem
    exact absurd hp0 hfalse
  | some u =>
    have hpu : p u = true := List.find?_some hfind
    simp only [p, decide_eq_true_eq] at hpu
    obtain ⟨_, hu_lt, hu_pk⟩ := hpu
    have heq : candKey E.q u = a := E.secretKey_unique hu_lt ha_lt hu_pk
    change Option.map (candKey E.q) ((attackAllCandidates ℓ δ δL A B).find? p) = some a
    rw [hfind, Option.map_some, heq]

/-! ## Quantitative Complexity Bounds for Algorithm 4.1 -/

/-- Exact candidate-check count upper bound across all `n + 1` iterations, matching the second
term of Theorem 1.1 (`main.tex:222-223, 396-406`). -/
theorem attackCandidateChecks_lt {n ℓ δ δL q : ℕ} (hn : 1 ≤ n)
    (hq_ge : 2 ^ (ℓ - 1) ≤ q) (hq_lt : q < 2 ^ ℓ)
    (A B : Fin (n + 1) → ZMod q)
    (hmin : ∀ i : Fin (n + 1),
      (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
        ZLattice.minimum (attackLattice q δ fun j => (diffCoeffC A δL i j).val)) :
    (attackCandidateChecks ℓ δ δL A B : ℝ) <
      8 * (n + 1 : ℝ) * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) *
        ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  unfold attackCandidateChecks attackAllCandidates
  rw [List.length_flatMap]
  have hsum_eq :
      ((List.finRange (n + 1)).map (fun i => (attackCandidates ℓ δ δL A B i).length)).sum =
        ∑ i : Fin (n + 1), (attackCandidates ℓ δ δL A B i).length := by
    rw [← Fin.sum_univ_def]
  rw [hsum_eq, Nat.cast_sum]
  have hterm : ∀ i : Fin (n + 1),
      ((attackCandidates ℓ δ δL A B i).length : ℝ) <
        8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
    intro i
    unfold attackCandidates
    set C : Fin n → ℕ := fun j => (diffCoeffC A δL i j).val
    set D : Fin n → ℕ := fun j => (diffCoeffD B δL i j).val
    set B_lll := lll (attackBasis q δ C)
    set t : Fin (n + 1) → ℚ := fun c => ((targetVectorInt ℓ δ D)[c] : ℚ)
    set Rsq : ℚ := (((2 ^ ℓ : ℕ) ^ 2 * (n + 1) : ℕ) : ℚ)
    have hli0 := linearIndependent_realRows_attackBasis (δ := δ) hq_pos C
    have hli := (isReduced_lll (attackBasis q δ C) hli0).2
    have hspan : Submodule.span ℤ (Set.range (realRows B_lll)) = attackLattice q δ C := by
      rw [attackLattice_eq_span_realRows, span_realRows, span_realRows, span_lll]
    have ht_eq : ratToEuclidean t = targetVector ℓ δ D :=
      (targetVector_eq_ratToEuclidean ℓ δ D).symm
    have hsqrt_eq : Real.sqrt (Rsq : ℝ) = (2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ) := by
      have hcast : (Rsq : ℝ) = ((2 : ℝ) ^ ℓ) ^ 2 * (n + 1 : ℝ) := by
        simp only [Rsq]
        push_cast
        ring
      rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have : DiscreteTopology (attackLattice q δ C) := discreteTopology_attackLattice hq_pos C
    have hfin := closedBall_inter_lattice_finite (attackLattice q δ C) (targetVector ℓ δ D)
      ((2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ))
    have hfin' :
        (closedBall (ratToEuclidean t) (Real.sqrt (Rsq : ℝ)) ∩
          (Submodule.span ℤ (Set.range (realRows B_lll)) :
            Set (EuclideanSpace ℝ (Fin (n + 1))))).Finite := by
      rwa [ht_eq, hsqrt_eq, hspan]
    have hle_nat := length_kannanEnum_le_ncard B_lll hli t (by positivity : (0 : ℚ) ≤ Rsq) hfin'
    rw [ht_eq, hsqrt_eq, hspan] at hle_nat
    have hle_real : ((kannanEnum B_lll t Rsq).length : ℝ) ≤
        ((closedBall (targetVector ℓ δ D) ((2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ)) ∩
          (attackLattice q δ C : Set (EuclideanSpace ℝ (Fin (n + 1))))).ncard : ℝ) := by
      exact_mod_cast hle_nat
    exact lt_of_le_of_lt hle_real
      (attackLattice_ball_ncard_lt_simplified hn hq_ge hq_lt C (targetVector ℓ δ D) (hmin i))
  calc ∑ i : Fin (n + 1), ((attackCandidates ℓ δ δL A B i).length : ℝ)
      < ∑ _i : Fin (n + 1),
          8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i
    _ = 8 * (n + 1 : ℝ) * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) *
          ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring

/-- Unconditional `3/4`-LLL Kannan enumeration tree-size upper bound across all `n + 1`
iterations (reflecting the true `2^{j/2}` Gram–Schmidt decay of `3/4`-LLL rather than the
refuted uniform bound Eq. 3.4). -/
theorem attackEnumNodes_lt {n ℓ δ δL q : ℕ} (hn : 1 ≤ n)
    (hq_ge : 2 ^ (ℓ - 1) ≤ q) (hq_lt : q < 2 ^ ℓ)
    (A B : Fin (n + 1) → ZMod q)
    (hmin : ∀ i : Fin (n + 1),
      (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
        ZLattice.minimum (attackLattice q δ fun j => (diffCoeffC A δL i j).val)) :
    (attackEnumNodes ℓ δ δL A B : ℝ) <
      8 * (n + 1 : ℝ) * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
        (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
  have hℓ : 1 ≤ ℓ := by
    by_contra h
    have h0 : ℓ = 0 := by omega
    subst h0
    simp at hq_ge hq_lt
    omega
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  have hδn_le : δ * n ≤ ℓ := mul_le_of_shortestVector_hyp hq_pos hq_lt _ (hmin 0)
  set X : ℝ := (2 : ℝ) ^ (ℓ + 2) * Real.sqrt (n + 1 : ℝ) /
    ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))
  have hX_pos : 0 < X := by positivity
  have hdenom_pow :
      (((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ))) ^ (n + 1) =
        ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hexp : (n : ℝ) / (n + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) = (n : ℝ) := by
      push_cast
      field_simp
    rw [hexp, Real.rpow_natCast]
  have hsqrt_pow : Real.sqrt (n + 1 : ℝ) ^ (n + 1) =
      (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hX_pow : X ^ (n + 1) =
      (2 : ℝ) ^ ((ℓ + 2) * (n + 1)) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) /
        ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
    simp only [X, div_pow, mul_pow, ← pow_mul, hdenom_pow, hsqrt_pow]
  have hX_gt_one : 1 < X := by
    by_contra hle
    push Not at hle
    have hpow_le : X ^ (n + 1) ≤ 1 := pow_le_one₀ hX_pos.le hle
    have hq_real : (q : ℝ) < (2 : ℝ) ^ ℓ := by exact_mod_cast hq_lt
    have h1 : ((2 ^ (δ + 1) * q : ℕ) : ℝ) < (2 : ℝ) ^ (δ + 1 + ℓ) := by
      push_cast
      rw [pow_add (2 : ℝ) (δ + 1) ℓ]
      exact mul_lt_mul_of_pos_left hq_real (pow_pos (by norm_num : (0 : ℝ) < 2) (δ + 1))
    have hden_lt : ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n < (2 : ℝ) ^ ((δ + 1 + ℓ) * n) := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ h1 (by positivity) (by omega)
    have hnum_ge : (2 : ℝ) ^ ((δ + 1 + ℓ) * n) ≤
        (2 : ℝ) ^ ((ℓ + 2) * (n + 1)) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      have hexp : (δ + 1 + ℓ) * n ≤ (ℓ + 2) * (n + 1) := by nlinarith
      have h1' : (2 : ℝ) ^ ((δ + 1 + ℓ) * n) ≤ (2 : ℝ) ^ ((ℓ + 2) * (n + 1)) :=
        pow_le_pow_right₀ (by norm_num) hexp
      have h2 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) ((ℓ + 2) * (n + 1))]
    have hgt1 : 1 < X ^ (n + 1) := by
      rw [hX_pow, one_lt_div (by positivity)]
      exact lt_of_lt_of_le hden_lt hnum_ge
    linarith
  have h2X_le : (2 * X) ^ (n + 1) ≤
      8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
    have hq_ge_real : (2 : ℝ) ^ (ℓ - 1) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have hden_ge : (2 : ℝ) ^ ((δ + ℓ) * n) ≤ ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
      have h1 : (2 : ℝ) ^ (δ + ℓ) ≤ ((2 ^ (δ + 1) * q : ℕ) : ℝ) := by
        push_cast
        have hsplit : (2 : ℝ) ^ (δ + ℓ) = (2 : ℝ) ^ (δ + 1) * (2 : ℝ) ^ (ℓ - 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left hq_ge_real (by positivity)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) h1 n
    rw [mul_pow, hX_pow]
    have hnum_eq :
        (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ ((ℓ + 2) * (n + 1)) *
          (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n) =
        8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (2 : ℝ) ^ ((δ + ℓ) * n) *
          (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
      have hexp : n + 1 + (ℓ + 2) * (n + 1) = 3 + (ℓ - δ * n + 3 * n) + (δ + ℓ) * n := by
        have hsub : (ℓ - δ * n) + δ * n = ℓ := Nat.sub_add_cancel hδn_le
        linarith [Nat.mul_add ℓ n 1, Nat.add_mul δ ℓ n]
      have hpow : (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((ℓ + 2) * (n + 1)) =
          8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (2 : ℝ) ^ ((δ + ℓ) * n) := by
        rw [← pow_add, hexp, pow_add, pow_add]
        norm_num
      calc (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ ((ℓ + 2) * (n + 1)) *
              (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n)
          = ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((ℓ + 2) * (n + 1))) *
              (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
            ring
        _ = 8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (2 : ℝ) ^ ((δ + ℓ) * n) *
              (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) / ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n := by
            rw [hpow]
    rw [hnum_eq, div_le_iff₀ (by positivity)]
    have hcoeff_nonneg :
        0 ≤ 8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) := by
      positivity
    calc 8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (2 : ℝ) ^ ((δ + ℓ) * n) *
            (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)
        = (8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            (2 : ℝ) ^ ((δ + ℓ) * n) := by ring
      _ ≤ (8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * (n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) *
            ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hden_ge hcoeff_nonneg
  have hprod_sqrt :
      ∏ j : Fin (n + 1), Real.sqrt ((2 : ℝ) ^ (j : ℕ)) =
        Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) := by
    have hsq_eq :
        (∏ j : Fin (n + 1), Real.sqrt ((2 : ℝ) ^ (j : ℕ))) ^ 2 =
          (Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2))) ^ 2 := by
      rw [← Finset.prod_pow, Real.sq_sqrt (by positivity)]
      have hterm_sq : ∀ j : Fin (n + 1), Real.sqrt ((2 : ℝ) ^ (j : ℕ)) ^ 2 = (2 : ℝ) ^ (j : ℕ) :=
        fun j => Real.sq_sqrt (by positivity)
      simp only [hterm_sq]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum : ∑ j : Fin (n + 1), (j : ℕ) = ∑ j ∈ Finset.range (n + 1), j :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ => k) (n + 1)
      rw [hsum, Finset.sum_range_id]
      simp [mul_comm]
    have hnn1 : 0 ≤ ∏ j : Fin (n + 1), Real.sqrt ((2 : ℝ) ^ (j : ℕ)) :=
      Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hnn2 : 0 ≤ Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) := Real.sqrt_nonneg _
    nlinarith
  unfold attackEnumNodes
  rw [Nat.cast_sum]
  have hterm : ∀ i : Fin (n + 1),
      (kannanEnumNodes
        (lll (attackBasis q δ fun j => (diffCoeffC A δL i j).val))
        (fun c => ((targetVectorInt ℓ δ fun j => (diffCoeffD B δL i j).val)[c] : ℚ))
        (((2 ^ ℓ : ℕ) ^ 2 * (n + 1) : ℕ) : ℚ) : ℝ) <
      8 * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
        (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
    intro i
    set C : Fin n → ℕ := fun j => (diffCoeffC A δL i j).val
    set D : Fin n → ℕ := fun j => (diffCoeffD B δL i j).val
    set B_lll := lll (attackBasis q δ C)
    set t : Fin (n + 1) → ℚ := fun c => ((targetVectorInt ℓ δ D)[c] : ℚ)
    set Rsq : ℚ := (((2 ^ ℓ : ℕ) ^ 2 * (n + 1) : ℕ) : ℚ)
    have hli0 := linearIndependent_realRows_attackBasis (δ := δ) hq_pos C
    have hli := (isReduced_lll (attackBasis q δ C) hli0).2
    have hprod_le := kannanEnumNodes_le_prod B_lll hli t (by positivity : (0 : ℚ) ≤ Rsq)
    have hsqrt_eq : Real.sqrt (Rsq : ℝ) = (2 : ℝ) ^ ℓ * Real.sqrt (n + 1 : ℝ) := by
      have hcast : (Rsq : ℝ) = ((2 : ℝ) ^ ℓ) ^ 2 * (n + 1 : ℝ) := by
        simp only [Rsq]
        push_cast
        ring
      rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hfac_lt : ∀ j : Fin (n + 1),
        2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B_lll) j‖ + 1 <
          2 * X * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) := by
      intro j
      have hgs := lll_attackBasis_gso_lower_bound hq_pos C (hmin i) j
      have hlb_pos :
          (0 : ℝ) < (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) /
            Real.sqrt ((2 : ℝ) ^ (j : ℕ)) := by positivity
      have hdiv_lt : 2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B_lll) j‖ <
          2 * Real.sqrt (Rsq : ℝ) /
            ((1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) /
              Real.sqrt ((2 : ℝ) ^ (j : ℕ))) :=
        div_lt_div_of_pos_left (by rw [hsqrt_eq]; positivity) hlb_pos hgs
      have hsimp :
          2 * Real.sqrt (Rsq : ℝ) /
            ((1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) /
              Real.sqrt ((2 : ℝ) ^ (j : ℕ))) =
          X * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) := by
        rw [hsqrt_eq]
        simp only [X, pow_add]
        field_simp
      rw [hsimp] at hdiv_lt
      have hge1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (j : ℕ)) := by
        rw [Real.one_le_sqrt]
        exact one_le_pow₀ (by norm_num)
      have hXsqrt : 1 < X * Real.sqrt ((2 : ℝ) ^ (j : ℕ)) := by nlinarith
      linarith
    have hprod_lt :
        ∏ j : Fin (n + 1), (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B_lll) j‖ + 1) <
          ∏ j : Fin (n + 1), (2 * X * Real.sqrt ((2 : ℝ) ^ (j : ℕ))) := by
      have haux : ∀ s : Finset (Fin (n + 1)), s.Nonempty →
          ∏ j ∈ s, (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B_lll) j‖ + 1) <
            ∏ j ∈ s, (2 * X * Real.sqrt ((2 : ℝ) ^ (j : ℕ))) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => exact (Finset.not_nonempty_empty hs).elim
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons]
          by_cases hs' : s.Nonempty
          · exact mul_lt_mul'' (hfac_lt a) (ih hs') (by positivity)
              (Finset.prod_nonneg fun _ _ => by positivity)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hs']
            simpa using hfac_lt a
      exact haux Finset.univ Finset.univ_nonempty
    have hrhs_prod :
        ∏ j : Fin (n + 1), (2 * X * Real.sqrt ((2 : ℝ) ^ (j : ℕ))) =
          (2 * X) ^ (n + 1) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hprod_sqrt]
    have hn2_eq : ((n + 1 + 1 : ℕ) : ℝ) = (n + 2 : ℝ) := by push_cast; ring
    have h1 : (kannanEnumNodes B_lll t Rsq : ℝ) <
        (n + 2 : ℝ) * ((2 * X) ^ (n + 1) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2))) := by
      calc (kannanEnumNodes B_lll t Rsq : ℝ)
          ≤ ((n + 1 + 1 : ℕ) : ℝ) *
              ∏ j : Fin (n + 1),
                (2 * Real.sqrt (Rsq : ℝ) / ‖gramSchmidt ℝ (realRows B_lll) j‖ + 1) := hprod_le
        _ < (n + 2 : ℝ) *
              ∏ j : Fin (n + 1), (2 * X * Real.sqrt ((2 : ℝ) ^ (j : ℕ))) := by
            rw [hn2_eq]
            exact mul_lt_mul_of_pos_left hprod_lt (by positivity)
        _ = (n + 2 : ℝ) * ((2 * X) ^ (n + 1) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2))) := by
            rw [hrhs_prod]
    have h2 : (n + 2 : ℝ) * ((2 * X) ^ (n + 1) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2))) ≤
        8 * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
          (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
      have hfac_nn : 0 ≤ (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) := by positivity
      calc (n + 2 : ℝ) * ((2 * X) ^ (n + 1) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)))
          = ((n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2))) * (2 * X) ^ (n + 1) := by
            ring
        _ ≤ ((n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2))) *
              (8 * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) *
                ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left h2X_le hfac_nn
        _ = 8 * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
              (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
            ring
    exact lt_of_lt_of_le h1 h2
  calc ∑ i : Fin (n + 1),
          (kannanEnumNodes
            (lll (attackBasis q δ fun j => (diffCoeffC A δL i j).val))
            (fun c => ((targetVectorInt ℓ δ fun j => (diffCoeffD B δL i j).val)[c] : ℚ))
            (((2 ^ ℓ : ℕ) ^ 2 * (n + 1) : ℕ) : ℚ) : ℝ)
      < ∑ _i : Fin (n + 1),
          8 * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
            (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i
    _ = 8 * (n + 1 : ℝ) * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
          (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
        ring

/-- Upper bound on the squared Euclidean norm of every basis row of `attackBasis q δ C`. -/
theorem norm_sq_realRows_attackBasis_le {n ℓ δ q : ℕ} (hq_lt : q < 2 ^ ℓ)
    (hδ : δ ≤ ℓ) {C : Fin n → ℕ} (hC : ∀ j, C j < q) (r : Fin (n + 1)) :
    ‖realRows (attackBasis q δ C) r‖ ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℝ) ^ 2 := by
  have hM : (2 ^ (δ + 1) * q : ℕ) ≤ 2 ^ (2 * ℓ + 1) := by
    have h1 : 2 ^ (δ + 1) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 ^ (δ + 1) * q ≤ 2 ^ (ℓ + 1) * 2 ^ ℓ := Nat.mul_le_mul h1 (le_of_lt hq_lt)
      _ = 2 ^ (2 * ℓ + 1) := by rw [← pow_add]; congr 1; omega
  rw [norm_sq_realRows]
  have hint :
      dotProduct (rows (attackBasis q δ C) r) (rows (attackBasis q δ C) r) ≤
        ((n + 1 : ℕ) : ℤ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 := by
    refine Fin.lastCases ?_ (fun j => ?_) r
    · unfold dotProduct
      rw [Fin.sum_univ_castSucc]
      have hcast_le :
          ∑ i : Fin n,
              rows (attackBasis q δ C) (Fin.last n) i.castSucc *
                rows (attackBasis q δ C) (Fin.last n) i.castSucc ≤
            (n : ℤ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 := by
        calc ∑ i : Fin n,
                rows (attackBasis q δ C) (Fin.last n) i.castSucc *
                  rows (attackBasis q δ C) (Fin.last n) i.castSucc
            ≤ ∑ _i : Fin n, ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [rows_attackBasis_last]
              simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, ← sq]
              have hCi : 2 ^ (δ + 1) * C i ≤ 2 ^ (2 * ℓ + 1) :=
                le_trans (Nat.mul_le_mul_left _ (le_of_lt (hC i))) hM
              have hCz : ((2 ^ (δ + 1) * C i : ℕ) : ℤ) ≤ ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) := by
                exact_mod_cast hCi
              nlinarith
          _ = (n : ℤ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 := by
              simp [Finset.sum_const]
      have hlast_le :
          rows (attackBasis q δ C) (Fin.last n) (Fin.last n) *
            rows (attackBasis q δ C) (Fin.last n) (Fin.last n) ≤
          ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 := by
        rw [rows_attackBasis_last]
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, mul_one]
        have h1 : (1 : ℕ) ≤ 2 ^ (2 * ℓ + 1) := Nat.one_le_pow _ _ (by omega)
        have h1z : (1 : ℤ) ≤ ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) := by exact_mod_cast h1
        nlinarith
      have hsplit : ((n + 1 : ℕ) : ℤ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 =
          (n : ℤ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 + ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 := by
        push_cast
        ring
      linarith
    · unfold dotProduct
      rw [Finset.sum_eq_single j.castSucc]
      · rw [rows_attackBasis_castSucc]
        simp only [↓reduceIte, ← sq]
        have hMz : ((2 ^ (δ + 1) * q : ℕ) : ℤ) ≤ ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) := by
          exact_mod_cast hM
        have hsq : ((2 ^ (δ + 1) * q : ℕ) : ℤ) ^ 2 ≤ ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ) ^ 2 := by
          nlinarith
        have h1n : (1 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
        nlinarith [sq_nonneg ((2 ^ (2 * ℓ + 1) : ℕ) : ℤ)]
      · intro c _ hcj
        rw [rows_attackBasis_castSucc]
        simp [hcj]
      · intro hj
        exact (hj (Finset.mem_univ _)).elim
  exact_mod_cast hint

/-- Polynomial-in-`(n, ℓ)` exchange-step bound (`O(n² (ℓ + log n))` per lattice) for any
`3/4`-LLL execution sequence starting from an attack lattice basis `attackBasis q δ C`. -/
theorem attackLLL_swapCount_le {n ℓ δ q : ℕ} (hq_pos : 0 < q) (hq_lt : q < 2 ^ ℓ)
    (hδ : δ ≤ ℓ) {C : Fin n → ℕ} (hC : ∀ j, C j < q)
    {b : ℕ → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))}
    (hb0 : b 0 = realRows (attackBasis q δ C))
    (T : ℕ) (hstep : ∀ t < T, IsStep (3 / 4) (b t) (b (t + 1))) :
    (swapCount (3 / 4) b T : ℝ) ≤
      (((n + 1) * n / 2 : ℕ) : ℝ) *
        Real.log (((n + 1 : ℕ) : ℝ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℝ) ^ 2) /
        Real.log ((3 / 4 : ℝ)⁻¹) := by
  have hli : LinearIndependent ℝ (b 0) := hb0 ▸ linearIndependent_realRows_attackBasis hq_pos C
  have hint : HasIntegralGram (b 0) := hb0 ▸ hasIntegralGram_realRows (attackBasis q δ C)
  have hB : ∀ r : Fin (n + 1),
      ‖b 0 r‖ ^ 2 ≤ ((n + 1 : ℕ) : ℝ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℝ) ^ 2 := fun r =>
    hb0 ▸ norm_sq_realRows_attackBasis_le hq_lt hδ hC r
  have h := swapCount_le (δ := (3 / 4 : ℝ)) (by norm_num) (by norm_num) hli hint hB T hstep
  simpa using h

/-! ## Theorem 1.1 and Remarks 1.2 & 4.2 -/

/-- Theorem 1.1 for DSA (`main.tex:197-225`, with the repaired Hypothesis (1) `SharesEdgeBits` and
exact unconditional `3/4`-LLL enumeration tree bound): under the hypotheses of Theorem 1.1,
`attackDSA` deterministically recovers the private key `a`, Hypothesis (2) forces `δ * n ≤ ℓ`,
the total number of candidate key checks satisfies the exact bound of `main.tex:222-223`, the
Kannan enumeration tree size satisfies the unconditional `3/4`-LLL upper bound, and every
`3/4`-LLL run on each attack lattice takes `O(n² (ℓ + log n))` exchange steps. -/
theorem theorem_1_1_dsa {M : Type*} {n ℓ δ δL a : ℕ} (hn : 1 ≤ n)
    (D : DSAParams M) (hq_ge : 2 ^ (ℓ - 1) ≤ D.q) (hq_lt : D.q < 2 ^ ℓ)
    (hδL : δL ≤ δ)
    (m : Fin (n + 1) → M) (k : Fin (n + 1) → ℕ) (sigs : Fin (n + 1) → Signature D.q)
    (hsigs : ∀ j, D.IsSignedBy a (m j) (k j) (sigs j))
    (hbits : SharesEdgeBits ℓ δ δL k)
    (hmin : ∀ i : Fin (n + 1),
      (1 / 2 : ℝ) * ((2 ^ (δ + 1) * D.q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
        ZLattice.minimum
          (attackLattice D.q δ fun j =>
            (diffCoeffC (fun r => sigCoeffA (sigs r)) δL i j).val)) :
    let A : Fin (n + 1) → ZMod D.q := fun j => sigCoeffA (sigs j)
    let B : Fin (n + 1) → ZMod D.q := fun j => sigCoeffB (D.h (m j)) (sigs j)
    attackDSA D ℓ δ δL (D.publicKey a) m sigs = some a ∧
    δ * n ≤ ℓ ∧
    (attackCandidateChecks ℓ δ δL A B : ℝ) <
      8 * (n + 1 : ℝ) * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) *
        ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ∧
    (attackEnumNodes ℓ δ δL A B : ℝ) <
      8 * (n + 1 : ℝ) * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
        (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ∧
    (∀ (i : Fin (n + 1)) (b : ℕ → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) (T : ℕ),
      b 0 = realRows (attackBasis D.q δ fun j => (diffCoeffC A δL i j).val) →
      (∀ t < T, IsStep (3 / 4) (b t) (b (t + 1))) →
      (swapCount (3 / 4) b T : ℝ) ≤
        (((n + 1) * n / 2 : ℕ) : ℝ) *
          Real.log (((n + 1 : ℕ) : ℝ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℝ) ^ 2) /
          Real.log ((3 / 4 : ℝ)⁻¹)) := by
  have : NeZero D.q := ⟨D.hq.pos.ne'⟩
  have hq_ne_two : D.q ≠ 2 := q_ne_two_of_shortestVector_hyp hn sigs 0 (hmin 0)
  have hδn : δ * n ≤ ℓ := mul_le_of_shortestVector_hyp D.hq.pos hq_lt _ (hmin 0)
  have hδ : δ ≤ ℓ := le_trans (Nat.le_mul_of_pos_right δ (by omega)) hδn
  exact ⟨
    attackDSA_correct D hq_ne_two hq_lt hδL hδ m k sigs hsigs hbits,
    hδn,
    attackCandidateChecks_lt hn hq_ge hq_lt _ _ hmin,
    attackEnumNodes_lt hn hq_ge hq_lt _ _ hmin,
    fun i b T hb0 hstep =>
      attackLLL_swapCount_le D.hq.pos hq_lt hδ
        (fun j => ZMod.val_lt (diffCoeffC (fun r => sigCoeffA (sigs r)) δL i j))
        hb0 T hstep⟩

/-- Theorem 1.1 for ECDSA (`main.tex:197-225`, with the repaired Hypothesis (1) `SharesEdgeBits`
and exact unconditional `3/4`-LLL enumeration tree bound). -/
theorem theorem_1_1_ecdsa {M : Type*} {n ℓ δ δL a : ℕ} (hn : 1 ≤ n)
    (E : ECDSAParams M) (hq_ge : 2 ^ (ℓ - 1) ≤ E.q) (hq_lt : E.q < 2 ^ ℓ)
    (hδL : δL ≤ δ)
    (m : Fin (n + 1) → M) (k : Fin (n + 1) → ℕ) (sigs : Fin (n + 1) → Signature E.q)
    (hsigs : ∀ j, E.IsSignedBy a (m j) (k j) (sigs j))
    (hbits : SharesEdgeBits ℓ δ δL k)
    (hmin : ∀ i : Fin (n + 1),
      (1 / 2 : ℝ) * ((2 ^ (δ + 1) * E.q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
        ZLattice.minimum
          (attackLattice E.q δ fun j =>
            (diffCoeffC (fun r => sigCoeffA (sigs r)) δL i j).val)) :
    let A : Fin (n + 1) → ZMod E.q := fun j => sigCoeffA (sigs j)
    let B : Fin (n + 1) → ZMod E.q := fun j => sigCoeffB (E.h (m j)) (sigs j)
    attackECDSA E ℓ δ δL (E.publicKey a) m sigs = some a ∧
    δ * n ≤ ℓ ∧
    (attackCandidateChecks ℓ δ δL A B : ℝ) <
      8 * (n + 1 : ℝ) * (2 : ℝ) ^ (ℓ - δ * n + 3 * n) *
        ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ∧
    (attackEnumNodes ℓ δ δL A B : ℝ) <
      8 * (n + 1 : ℝ) * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
        (2 : ℝ) ^ (ℓ - δ * n + 3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ∧
    (∀ (i : Fin (n + 1)) (b : ℕ → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) (T : ℕ),
      b 0 = realRows (attackBasis E.q δ fun j => (diffCoeffC A δL i j).val) →
      (∀ t < T, IsStep (3 / 4) (b t) (b (t + 1))) →
      (swapCount (3 / 4) b T : ℝ) ≤
        (((n + 1) * n / 2 : ℕ) : ℝ) *
          Real.log (((n + 1 : ℕ) : ℝ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℝ) ^ 2) /
          Real.log ((3 / 4 : ℝ)⁻¹)) := by
  have : NeZero E.q := ⟨E.hq.pos.ne'⟩
  have hq_ne_two : E.q ≠ 2 := q_ne_two_of_shortestVector_hyp hn sigs 0 (hmin 0)
  have hδn : δ * n ≤ ℓ := mul_le_of_shortestVector_hyp E.hq.pos hq_lt _ (hmin 0)
  have hδ : δ ≤ ℓ := le_trans (Nat.le_mul_of_pos_right δ (by omega)) hδn
  exact ⟨
    attackECDSA_correct E hq_ne_two hq_lt hδL hδ m k sigs hsigs hbits,
    hδn,
    attackCandidateChecks_lt hn hq_ge hq_lt _ _ hmin,
    attackEnumNodes_lt hn hq_ge hq_lt _ _ hmin,
    fun i b T hb0 hstep =>
      attackLLL_swapCount_le E.hq.pos hq_lt hδ
        (fun j => ZMod.val_lt (diffCoeffC (fun r => sigCoeffA (sigs r)) δL i j))
        hb0 T hstep⟩

/-- Remarks 1.2 and 4.2 (`main.tex:235-238, 465-470`): when `ℓ ≤ δ * n`, Hypothesis (2) forces
the exact boundary `δ * n = ℓ`, so for fixed `n` both candidate checks and Kannan enumeration
nodes are bounded by constants independent of `ℓ`, while LLL exchange steps grow linearly in
`ℓ`. -/
theorem remark_1_2_poly_in_bitLength {n ℓ δ δL q : ℕ} (hn : 1 ≤ n)
    (hq_ge : 2 ^ (ℓ - 1) ≤ q) (hq_lt : q < 2 ^ ℓ) (hreg : ℓ ≤ δ * n)
    (A B : Fin (n + 1) → ZMod q)
    (hmin : ∀ i : Fin (n + 1),
      (1 / 2 : ℝ) * ((2 ^ (δ + 1) * q : ℕ) : ℝ) ^ ((n : ℝ) / (n + 1 : ℝ)) <
        ZLattice.minimum (attackLattice q δ fun j => (diffCoeffC A δL i j).val)) :
    δ * n = ℓ ∧
    (attackCandidateChecks ℓ δ δL A B : ℝ) <
      8 * (n + 1 : ℝ) * (2 : ℝ) ^ (3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ∧
    (attackEnumNodes ℓ δ δL A B : ℝ) <
      8 * (n + 1 : ℝ) * (n + 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ (n * (n + 1) / 2)) *
        (2 : ℝ) ^ (3 * n) * ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)) ∧
    (∀ (i : Fin (n + 1)) (b : ℕ → Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) (T : ℕ),
      b 0 = realRows (attackBasis q δ fun j => (diffCoeffC A δL i j).val) →
      (∀ t < T, IsStep (3 / 4) (b t) (b (t + 1))) →
      (swapCount (3 / 4) b T : ℝ) ≤
        (((n + 1) * n / 2 : ℕ) : ℝ) *
          Real.log (((n + 1 : ℕ) : ℝ) * ((2 ^ (2 * ℓ + 1) : ℕ) : ℝ) ^ 2) /
          Real.log ((3 / 4 : ℝ)⁻¹)) := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
  have : NeZero q := ⟨hq_pos.ne'⟩
  have hle : δ * n ≤ ℓ := mul_le_of_shortestVector_hyp hq_pos hq_lt _ (hmin 0)
  have hδ : δ ≤ ℓ := le_trans (Nat.le_mul_of_pos_right δ (by omega)) hle
  have heq : δ * n = ℓ := Nat.le_antisymm hle hreg
  have hsub : ℓ - δ * n + 3 * n = 3 * n := by omega
  have h1 := attackCandidateChecks_lt hn hq_ge hq_lt A B hmin
  have h2 := attackEnumNodes_lt hn hq_ge hq_lt A B hmin
  rw [hsub] at h1 h2
  exact ⟨heq, h1, h2, fun i b T hb0 hstep =>
    attackLLL_swapCount_le hq_pos hq_lt hδ (fun j => ZMod.val_lt (diffCoeffC A δL i j))
      hb0 T hstep⟩

/-! ## Unconditional Joint-Hypothesis Non-Vacuity Witnesses -/

private def distMod37 (m : ℕ) : ℕ :=
  min (m % 37) (37 - m % 37)

private theorem distMod37_le_abs (m : ℕ) (x : ℤ) :
    (distMod37 m : ℤ) ≤ |37 * x + (m : ℤ)| := by
  unfold distMod37
  have hdiv : (m : ℤ) = 37 * ((m / 37 : ℕ) : ℤ) + ((m % 37 : ℕ) : ℤ) := by
    have := (Nat.div_add_mod m 37).symm
    exact_mod_cast this
  have hmod_lt : m % 37 < 37 := Nat.mod_lt m (by omega)
  set k : ℤ := x + ((m / 37 : ℕ) : ℤ)
  have heq : 37 * x + (m : ℤ) = 37 * k + ((m % 37 : ℕ) : ℤ) := by
    rw [hdiv]; simp only [k]; ring
  rw [heq]
  by_cases hk : 0 ≤ k
  · have hnn : 0 ≤ 37 * k + ((m % 37 : ℕ) : ℤ) := by omega
    rw [abs_of_nonneg hnn]
    have hmin_le : min (m % 37) (37 - m % 37) ≤ m % 37 := Nat.min_le_left _ _
    omega
  · have hneg : 37 * k + ((m % 37 : ℕ) : ℤ) ≤ 0 := by omega
    rw [abs_of_nonpos hneg]
    have hmin_le : min (m % 37) (37 - m % 37) ≤ 37 - m % 37 := Nat.min_le_right _ _
    omega

private theorem sample_lattice_min_gt (c0 c1 : ℕ)
    (hchk : ∀ y : Fin 22,
      494 ≤ 64 * (distMod37 ((y.val + 1) * c0) ^ 2 + distMod37 ((y.val + 1) * c1) ^ 2) +
        (y.val + 1) ^ 2) :
    (1 / 2 : ℝ) * ((2 ^ (2 + 1) * 37 : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1 : ℝ)) <
      ZLattice.minimum (attackLattice 37 2 ![c0, c1]) := by
  have : DiscreteTopology (attackLattice 37 2 ![c0, c1]) :=
    discreteTopology_attackLattice (by omega) _
  have : IsZLattice ℝ (attackLattice 37 2 ![c0, c1]) :=
    isZLattice_attackLattice (by omega) _
  have hsqrt_le : Real.sqrt 494 ≤ ZLattice.minimum (attackLattice 37 2 ![c0, c1]) := by
    rw [ZLattice.le_minimum_iff (lattice_ne_bot_of_isZLattice _)]
    intro u hu hu0
    rw [mem_attackLattice_iff] at hu
    obtain ⟨x, y, hx, hy⟩ := hu
    have hnorm_sq : ‖u‖ ^ 2 =
        ((64 * ((37 * x 0 + y * (c0 : ℤ)) ^ 2 + (37 * x 1 + y * (c1 : ℤ)) ^ 2) + y ^ 2 : ℤ) :
          ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : u.ofLp 0 = 8 * (37 * (x 0 : ℝ) + (y : ℝ) * (c0 : ℝ)) := by
        simpa using hx 0
      have h1 : u.ofLp 1 = 8 * (37 * (x 1 : ℝ) + (y : ℝ) * (c1 : ℝ)) := by
        simpa using hx 1
      have h2 : u.ofLp 2 = (y : ℝ) := hy
      simp only [h0, h1, h2, Real.norm_eq_abs, sq_abs]
      push_cast
      ring
    have hge494 :
        (494 : ℤ) ≤
          64 * ((37 * x 0 + y * (c0 : ℤ)) ^ 2 + (37 * x 1 + y * (c1 : ℤ)) ^ 2) + y ^ 2 := by
      by_cases hy0 : y = 0
      · subst hy0
        have hnz : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          apply hu0
          ext k
          fin_cases k
          · simpa [hboth.1] using hx 0
          · simpa [hboth.2] using hx 1
          · simpa using hy
        rcases hnz with hx0 | hx1
        · have h1 : 1 ≤ (x 0) ^ 2 := by
            rcases (show x 0 ≤ -1 ∨ 1 ≤ x 0 by omega) with h | h <;> nlinarith
          nlinarith [sq_nonneg (x 1)]
        · have h1 : 1 ≤ (x 1) ^ 2 := by
            rcases (show x 1 ≤ -1 ∨ 1 ≤ x 1 by omega) with h | h <;> nlinarith
          nlinarith [sq_nonneg (x 0)]
      · by_cases hy_big : 23 ≤ |y|
        · have hysq : 529 ≤ y ^ 2 := by
            have := sq_abs y
            nlinarith
          nlinarith [sq_nonneg (37 * x 0 + y * (c0 : ℤ)), sq_nonneg (37 * x 1 + y * (c1 : ℤ))]
        · have hpos_bound : ∀ (y' : ℤ) (x0' x1' : ℤ), 1 ≤ y' → y' ≤ 22 →
              (494 : ℤ) ≤
                64 * ((37 * x0' + y' * (c0 : ℤ)) ^ 2 + (37 * x1' + y' * (c1 : ℤ)) ^ 2) +
                  y' ^ 2 := by
            intro y' x0' x1' hy1 hy22
            let yn : ℕ := y'.toNat
            have hyn_eq : (yn : ℤ) = y' := Int.toNat_of_nonneg (by omega)
            have hyn_lt : yn - 1 < 22 := by omega
            have hyn_succ : (yn - 1) + 1 = yn := by omega
            have hspec := hchk ⟨yn - 1, hyn_lt⟩
            dsimp only at hspec
            rw [hyn_succ] at hspec
            have hd0 : (distMod37 (yn * c0) : ℤ) ≤ |37 * x0' + y' * (c0 : ℤ)| := by
              have h := distMod37_le_abs (yn * c0) x0'
              push_cast [hyn_eq] at h
              exact h
            have hd1 : (distMod37 (yn * c1) : ℤ) ≤ |37 * x1' + y' * (c1 : ℤ)| := by
              have h := distMod37_le_abs (yn * c1) x1'
              push_cast [hyn_eq] at h
              exact h
            have hd0_sq : ((distMod37 (yn * c0) : ℤ)) ^ 2 ≤ (37 * x0' + y' * (c0 : ℤ)) ^ 2 := by
              rw [← sq_abs (37 * x0' + y' * (c0 : ℤ))]
              nlinarith [Nat.cast_nonneg (α := ℤ) (distMod37 (yn * c0))]
            have hd1_sq : ((distMod37 (yn * c1) : ℤ)) ^ 2 ≤ (37 * x1' + y' * (c1 : ℤ)) ^ 2 := by
              rw [← sq_abs (37 * x1' + y' * (c1 : ℤ))]
              nlinarith [Nat.cast_nonneg (α := ℤ) (distMod37 (yn * c1))]
            have hspec_z :
                (494 : ℤ) ≤
                  64 * ((distMod37 (yn * c0) : ℤ) ^ 2 + (distMod37 (yn * c1) : ℤ) ^ 2) +
                    y' ^ 2 := by
              rw [← hyn_eq]
              exact_mod_cast hspec
            linarith
          by_cases hy_pos : 0 < y
          · exact hpos_bound y (x 0) (x 1) (by omega) (by rw [abs_of_pos hy_pos] at hy_big; omega)
          · have hneg := hpos_bound (-y) (-(x 0)) (-(x 1)) (by omega)
              (by rw [abs_of_neg (by omega)] at hy_big; omega)
            have heq :
                64 * ((37 * (-(x 0)) + (-y) * (c0 : ℤ)) ^ 2 +
                  (37 * (-(x 1)) + (-y) * (c1 : ℤ)) ^ 2) + (-y) ^ 2 =
                64 * ((37 * x 0 + y * (c0 : ℤ)) ^ 2 + (37 * x 1 + y * (c1 : ℤ)) ^ 2) + y ^ 2 := by
              ring
            linarith
    have hge_real : (494 : ℝ) ≤ ‖u‖ ^ 2 := by
      rw [hnorm_sq]
      exact_mod_cast hge494
    have hsq : Real.sqrt 494 ^ 2 = 494 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 494, norm_nonneg u]
  have hlt_sqrt :
      (1 / 2 : ℝ) * ((2 ^ (2 + 1) * 37 : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1 : ℝ)) < Real.sqrt 494 := by
    have h6 :
        ((1 / 2 : ℝ) * ((2 ^ (2 + 1) * 37 : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1 : ℝ))) ^ 6 <
          (Real.sqrt 494) ^ 6 := by
      have hpow_l :
          (((2 ^ (2 + 1) * 37 : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1 : ℝ))) ^ 6 = (296 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hpow_r : (Real.sqrt 494) ^ 6 = (494 : ℝ) ^ 3 := by
        have : (6 : ℕ) = 2 * 3 := by norm_num
        rw [this, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [mul_pow, hpow_l, hpow_r]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 6 (Real.sqrt_nonneg 494) h6
  exact lt_of_lt_of_le hlt_sqrt hsqrt_le

private theorem dsa_sample_lat_check_0 :
    ∀ y : Fin 22,
      494 ≤ 64 * (distMod37 ((y.val + 1) * 27) ^ 2 + distMod37 ((y.val + 1) * 8) ^ 2) +
        (y.val + 1) ^ 2 := by decide

private theorem dsa_sample_lat_check_1 :
    ∀ y : Fin 22,
      494 ≤ 64 * (distMod37 ((y.val + 1) * 10) ^ 2 + distMod37 ((y.val + 1) * 18) ^ 2) +
        (y.val + 1) ^ 2 := by decide

private theorem dsa_sample_lat_check_2 :
    ∀ y : Fin 22,
      494 ≤ 64 * (distMod37 ((y.val + 1) * 29) ^ 2 + distMod37 ((y.val + 1) * 19) ^ 2) +
        (y.val + 1) ^ 2 := by decide

private theorem ecdsa_sample_lat_check_0 :
    ∀ y : Fin 22,
      494 ≤ 64 * (distMod37 ((y.val + 1) * 18) ^ 2 + distMod37 ((y.val + 1) * 14) ^ 2) +
        (y.val + 1) ^ 2 := by decide

private theorem ecdsa_sample_lat_check_1 :
    ∀ y : Fin 22,
      494 ≤ 64 * (distMod37 ((y.val + 1) * 19) ^ 2 + distMod37 ((y.val + 1) * 33) ^ 2) +
        (y.val + 1) ^ 2 := by decide

private theorem ecdsa_sample_lat_check_2 :
    ∀ y : Fin 22,
      494 ≤ 64 * (distMod37 ((y.val + 1) * 23) ^ 2 + distMod37 ((y.val + 1) * 4) ^ 2) +
        (y.val + 1) ^ 2 := by decide

private theorem sample_k_sharesEdgeBits : SharesEdgeBits 6 2 1 ![3, 5, 9] :=
  sharesEdgeBits_of_forall (by decide)

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 1.1 (DSA) on
`p = 149, q = 37, g = 5, n = 2, ℓ = 6, δ = 2, δL = 1, a = 5, k = ![3, 5, 9]`, simultaneously
satisfying all signing, shared-bit, and shortest-vector hypotheses (`L_0, L_1, L_2`) and
recovering `a = 5`. -/
theorem theorem_1_1_dsa_nonvacuity :
    ∃ (D : DSAParams (Fin 3)) (a : ℕ) (m : Fin 3 → Fin 3) (k : Fin 3 → ℕ)
      (sigs : Fin 3 → Signature D.q),
      2 ^ 5 ≤ D.q ∧ D.q < 2 ^ 6 ∧
      (∀ j, D.IsSignedBy a (m j) (k j) (sigs j)) ∧
      SharesEdgeBits 6 2 1 k ∧
      (∀ i : Fin 3,
        (1 / 2 : ℝ) * ((2 ^ (2 + 1) * D.q : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1 : ℝ)) <
          ZLattice.minimum
            (attackLattice D.q 2 fun j =>
              (diffCoeffC (fun r => sigCoeffA (sigs r)) 1 i j).val)) ∧
      attackDSA D 6 2 1 (D.publicKey a) m sigs = some a := by
  have hr0 : (14 : ZMod 37) = (((5 : ZMod 149) ^ 3).val : ZMod 37) := by decide
  have hr1 : (34 : ZMod 37) = (((5 : ZMod 149) ^ 5).val : ZMod 37) := by decide
  have hr2 : (33 : ZMod 37) = (((5 : ZMod 149) ^ 9).val : ZMod 37) := by decide
  have h1 : (1 : ZMod 37) ≠ 0 := by decide
  have h2 : (2 : ZMod 37) ≠ 0 := by decide
  have h3 : (3 : ZMod 37) ≠ 0 := by decide
  have h5 : (5 : ZMod 37) ≠ 0 := by decide
  have h9 : (9 : ZMod 37) ≠ 0 := by decide
  have h14 : (14 : ZMod 37) ≠ 0 := by decide
  have h33 : (33 : ZMod 37) ≠ 0 := by decide
  have h34 : (34 : ZMod 37) ≠ 0 := by decide
  have hm0 : (3 : ZMod 37) * 1 = 7 + 5 * 14 := by decide
  have hm1 : (5 : ZMod 37) * 1 = 20 + 5 * 34 := by decide
  have hm2 : (9 : ZMod 37) * 2 = 1 + 5 * 33 := by decide
  have hneg14 : -(14 : ZMod 37) = 23 := by decide
  have hneg34 : -(34 : ZMod 37) = 3 := by decide
  have hA2_mul : (2 : ZMod 37) * (2 : ZMod 37) = -(33 : ZMod 37) := by decide
  have h2_inv19 : (2 : ZMod 37) * 19 = 1 := by decide
  have hC00 : ((3 : ZMod 37) - 23) * 19 = 27 := by decide
  have hC01 : ((2 : ZMod 37) - 23) * 19 = 8 := by decide
  have hC10 : ((23 : ZMod 37) - 3) * 19 = 10 := by decide
  have hC11 : ((2 : ZMod 37) - 3) * 19 = 18 := by decide
  have hC20 : ((23 : ZMod 37) - 2) * 19 = 29 := by decide
  have hC21 : ((3 : ZMod 37) - 2) * 19 = 19 := by decide
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  have hs0 : (1 : ZMod 37) = (3 : ZMod 37)⁻¹ * (7 + 5 * 14) := by
    apply mul_left_cancel₀ h3; rw [mul_inv_cancel_left₀ h3]; exact hm0
  have hs1 : (1 : ZMod 37) = (5 : ZMod 37)⁻¹ * (20 + 5 * 34) := by
    apply mul_left_cancel₀ h5; rw [mul_inv_cancel_left₀ h5]; exact hm1
  have hs2 : (2 : ZMod 37) = (9 : ZMod 37)⁻¹ * (1 + 5 * 33) := by
    apply mul_left_cancel₀ h9; rw [mul_inv_cancel_left₀ h9]; exact hm2
  let sigs : Fin 3 → Signature 37 :=
    ![⟨14, 1, h14, h1⟩, ⟨34, 1, h34, h1⟩, ⟨33, 2, h33, h2⟩]
  let k : Fin 3 → ℕ := ![3, 5, 9]
  have hsigs : ∀ j : Fin 3, sampleDSAParams.IsSignedBy 5 j (k j) (sigs j) := by
    intro j
    fin_cases j
    · exact ⟨by decide, by decide, by decide, by decide, hr0, hs0⟩
    · exact ⟨by decide, by decide, by decide, by decide, hr1, hs1⟩
    · exact ⟨by decide, by decide, by decide, by decide, hr2, hs2⟩
  have hbits : SharesEdgeBits 6 2 1 k := sample_k_sharesEdgeBits
  have hinv2 : (2 : ZMod 37)⁻¹ = (19 : ZMod 37) := by
    apply mul_left_cancel₀ h2
    rw [mul_inv_cancel₀ h2, h2_inv19]
  have hA : (fun r => sigCoeffA (sigs r)) = (![23, 3, 2] : Fin 3 → ZMod 37) := by
    funext r
    fin_cases r
    · change -((14 : ZMod 37) * (1 : ZMod 37)⁻¹) = 23
      rw [inv_one, mul_one]
      exact hneg14
    · change -((34 : ZMod 37) * (1 : ZMod 37)⁻¹) = 3
      rw [inv_one, mul_one]
      exact hneg34
    · change -((33 : ZMod 37) * (2 : ZMod 37)⁻¹) = 2
      apply mul_left_cancel₀ h2
      calc (2 : ZMod 37) * -((33 : ZMod 37) * (2 : ZMod 37)⁻¹)
          = -((33 : ZMod 37) * ((2 : ZMod 37) * (2 : ZMod 37)⁻¹)) := by ring
        _ = -(33 : ZMod 37) := by rw [mul_inv_cancel₀ h2, mul_one]
        _ = (2 : ZMod 37) * (2 : ZMod 37) := hA2_mul.symm
  have hmin : ∀ i : Fin 3,
      (1 / 2 : ℝ) * ((2 ^ (2 + 1) * 37 : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1 : ℝ)) <
        ZLattice.minimum
          (attackLattice 37 2 fun j =>
            (diffCoeffC (fun r => sigCoeffA (sigs r)) 1 i j).val) := by
    intro i
    rw [hA]
    fin_cases i
    · have hC : (fun j : Fin 2 => (diffCoeffC (![23, 3, 2] : Fin 3 → ZMod 37) 1 0 j).val) =
          ![27, 8] := by
        funext j
        fin_cases j
        · change (((3 : ZMod 37) - 23) * ((2 : ZMod 37) ^ 1)⁻¹).val = 27
          rw [pow_one, hinv2, hC00]; rfl
        · change (((2 : ZMod 37) - 23) * ((2 : ZMod 37) ^ 1)⁻¹).val = 8
          rw [pow_one, hinv2, hC01]; rfl
      change _ < ZLattice.minimum
        (attackLattice 37 2 fun j => (diffCoeffC (![23, 3, 2] : Fin 3 → ZMod 37) 1 0 j).val)
      rw [hC]
      exact sample_lattice_min_gt 27 8 dsa_sample_lat_check_0
    · have hC : (fun j : Fin 2 => (diffCoeffC (![23, 3, 2] : Fin 3 → ZMod 37) 1 1 j).val) =
          ![10, 18] := by
        funext j
        fin_cases j
        · change (((23 : ZMod 37) - 3) * ((2 : ZMod 37) ^ 1)⁻¹).val = 10
          rw [pow_one, hinv2, hC10]; rfl
        · change (((2 : ZMod 37) - 3) * ((2 : ZMod 37) ^ 1)⁻¹).val = 18
          rw [pow_one, hinv2, hC11]; rfl
      change _ < ZLattice.minimum
        (attackLattice 37 2 fun j => (diffCoeffC (![23, 3, 2] : Fin 3 → ZMod 37) 1 1 j).val)
      rw [hC]
      exact sample_lattice_min_gt 10 18 dsa_sample_lat_check_1
    · have hC : (fun j : Fin 2 => (diffCoeffC (![23, 3, 2] : Fin 3 → ZMod 37) 1 2 j).val) =
          ![29, 19] := by
        funext j
        fin_cases j
        · change (((23 : ZMod 37) - 2) * ((2 : ZMod 37) ^ 1)⁻¹).val = 29
          rw [pow_one, hinv2, hC20]; rfl
        · change (((3 : ZMod 37) - 2) * ((2 : ZMod 37) ^ 1)⁻¹).val = 19
          rw [pow_one, hinv2, hC21]; rfl
      change _ < ZLattice.minimum
        (attackLattice 37 2 fun j => (diffCoeffC (![23, 3, 2] : Fin 3 → ZMod 37) 1 2 j).val)
      rw [hC]
      exact sample_lattice_min_gt 29 19 dsa_sample_lat_check_2
  have hthm := theorem_1_1_dsa (n := 2) (ℓ := 6) (δ := 2) (δL := 1) (a := 5)
    (by omega) sampleDSAParams (by decide) (by decide) (by omega)
    id k sigs hsigs hbits hmin
  exact ⟨sampleDSAParams, 5, id, k, sigs, by decide, by decide, hsigs, hbits, hmin, hthm.1⟩

/-- Unconditional joint-hypothesis non-vacuity witness for Theorem 1.1 (ECDSA) on
`p = 31, q = 37, E : y² = x³ + x + 19, P = (0, 9), n = 2, ℓ = 6, δ = 2, δL = 1, a = 5,
k = ![3, 5, 9]`, simultaneously satisfying all signing, shared-bit, and shortest-vector hypotheses
(`L_0, L_1, L_2`) and recovering `a = 5`. -/
theorem theorem_1_1_ecdsa_nonvacuity :
    ∃ (E : ECDSAParams (Fin 3)) (a : ℕ) (m : Fin 3 → Fin 3) (k : Fin 3 → ℕ)
      (sigs : Fin 3 → Signature E.q),
      2 ^ 5 ≤ E.q ∧ E.q < 2 ^ 6 ∧
      (∀ j, E.IsSignedBy a (m j) (k j) (sigs j)) ∧
      SharesEdgeBits 6 2 1 k ∧
      (∀ i : Fin 3,
        (1 / 2 : ℝ) * ((2 ^ (2 + 1) * E.q : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1 : ℝ)) <
          ZLattice.minimum
            (attackLattice E.q 2 fun j =>
              (diffCoeffC (fun r => sigCoeffA (sigs r)) 1 i j).val)) ∧
      attackECDSA E 6 2 1 (E.publicKey a) m sigs = some a := by
  have hr0 : (13 : ZMod 37) = ((13 : ZMod 31).val : ZMod 37) := by decide
  have hr1 : (14 : ZMod 37) = ((14 : ZMod 31).val : ZMod 37) := by decide
  have hr2 : (22 : ZMod 37) = ((22 : ZMod 31).val : ZMod 37) := by decide
  have h1 : (1 : ZMod 37) ≠ 0 := by decide
  have h2 : (2 : ZMod 37) ≠ 0 := by decide
  have h3 : (3 : ZMod 37) ≠ 0 := by decide
  have h5 : (5 : ZMod 37) ≠ 0 := by decide
  have h9 : (9 : ZMod 37) ≠ 0 := by decide
  have h13 : (13 : ZMod 37) ≠ 0 := by decide
  have h14 : (14 : ZMod 37) ≠ 0 := by decide
  have h22 : (22 : ZMod 37) ≠ 0 := by decide
  have hm0 : (3 : ZMod 37) * 1 = 12 + 5 * 13 := by decide
  have hm1 : (5 : ZMod 37) * 1 = 9 + 5 * 14 := by decide
  have hm2 : (9 : ZMod 37) * 1 = 10 + 5 * 22 := by decide
  have hneg13 : -(13 : ZMod 37) = 24 := by decide
  have hneg14 : -(14 : ZMod 37) = 23 := by decide
  have hneg22 : -(22 : ZMod 37) = 15 := by decide
  have h2_inv19 : (2 : ZMod 37) * 19 = 1 := by decide
  have hC00 : ((23 : ZMod 37) - 24) * 19 = 18 := by decide
  have hC01 : ((15 : ZMod 37) - 24) * 19 = 14 := by decide
  have hC10 : ((24 : ZMod 37) - 23) * 19 = 19 := by decide
  have hC11 : ((15 : ZMod 37) - 23) * 19 = 33 := by decide
  have hC20 : ((24 : ZMod 37) - 15) * 19 = 23 := by decide
  have hC21 : ((23 : ZMod 37) - 15) * 19 = 4 := by decide
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  obtain ⟨h3ns, h3P⟩ := sampleECPoint_smul_three
  obtain ⟨h5ns, h5P⟩ := sampleECPoint_smul_five
  obtain ⟨h9ns, h9P⟩ := sampleECPoint_smul_nine
  have hs0 : (1 : ZMod 37) = (3 : ZMod 37)⁻¹ * (12 + 5 * 13) := by
    apply mul_left_cancel₀ h3; rw [mul_inv_cancel_left₀ h3]; exact hm0
  have hs1 : (1 : ZMod 37) = (5 : ZMod 37)⁻¹ * (9 + 5 * 14) := by
    apply mul_left_cancel₀ h5; rw [mul_inv_cancel_left₀ h5]; exact hm1
  have hs2 : (1 : ZMod 37) = (9 : ZMod 37)⁻¹ * (10 + 5 * 22) := by
    apply mul_left_cancel₀ h9; rw [mul_inv_cancel_left₀ h9]; exact hm2
  let sigs : Fin 3 → Signature 37 :=
    ![⟨13, 1, h13, h1⟩, ⟨14, 1, h14, h1⟩, ⟨22, 1, h22, h1⟩]
  let k : Fin 3 → ℕ := ![3, 5, 9]
  have hsigs : ∀ j : Fin 3, sampleECDSAParams.IsSignedBy 5 j (k j) (sigs j) := by
    intro j
    fin_cases j
    · exact ⟨by decide, by decide, by decide, by decide, ⟨13, 11, h3ns, h3P, hr0⟩, hs0⟩
    · exact ⟨by decide, by decide, by decide, by decide, ⟨14, 24, h5ns, h5P, hr1⟩, hs1⟩
    · exact ⟨by decide, by decide, by decide, by decide, ⟨22, 26, h9ns, h9P, hr2⟩, hs2⟩
  have hbits : SharesEdgeBits 6 2 1 k := sample_k_sharesEdgeBits
  have hinv2 : (2 : ZMod 37)⁻¹ = (19 : ZMod 37) := by
    apply mul_left_cancel₀ h2
    rw [mul_inv_cancel₀ h2, h2_inv19]
  have hA : (fun r => sigCoeffA (sigs r)) = (![24, 23, 15] : Fin 3 → ZMod 37) := by
    funext r
    fin_cases r
    · change -((13 : ZMod 37) * (1 : ZMod 37)⁻¹) = 24
      rw [inv_one, mul_one]; exact hneg13
    · change -((14 : ZMod 37) * (1 : ZMod 37)⁻¹) = 23
      rw [inv_one, mul_one]; exact hneg14
    · change -((22 : ZMod 37) * (1 : ZMod 37)⁻¹) = 15
      rw [inv_one, mul_one]; exact hneg22
  have hmin : ∀ i : Fin 3,
      (1 / 2 : ℝ) * ((2 ^ (2 + 1) * 37 : ℕ) : ℝ) ^ ((2 : ℝ) / (2 + 1 : ℝ)) <
        ZLattice.minimum
          (attackLattice 37 2 fun j =>
            (diffCoeffC (fun r => sigCoeffA (sigs r)) 1 i j).val) := by
    intro i
    rw [hA]
    fin_cases i
    · have hC : (fun j : Fin 2 => (diffCoeffC (![24, 23, 15] : Fin 3 → ZMod 37) 1 0 j).val) =
          ![18, 14] := by
        funext j
        fin_cases j
        · change (((23 : ZMod 37) - 24) * ((2 : ZMod 37) ^ 1)⁻¹).val = 18
          rw [pow_one, hinv2, hC00]; rfl
        · change (((15 : ZMod 37) - 24) * ((2 : ZMod 37) ^ 1)⁻¹).val = 14
          rw [pow_one, hinv2, hC01]; rfl
      change _ < ZLattice.minimum
        (attackLattice 37 2 fun j => (diffCoeffC (![24, 23, 15] : Fin 3 → ZMod 37) 1 0 j).val)
      rw [hC]
      exact sample_lattice_min_gt 18 14 ecdsa_sample_lat_check_0
    · have hC : (fun j : Fin 2 => (diffCoeffC (![24, 23, 15] : Fin 3 → ZMod 37) 1 1 j).val) =
          ![19, 33] := by
        funext j
        fin_cases j
        · change (((24 : ZMod 37) - 23) * ((2 : ZMod 37) ^ 1)⁻¹).val = 19
          rw [pow_one, hinv2, hC10]; rfl
        · change (((15 : ZMod 37) - 23) * ((2 : ZMod 37) ^ 1)⁻¹).val = 33
          rw [pow_one, hinv2, hC11]; rfl
      change _ < ZLattice.minimum
        (attackLattice 37 2 fun j => (diffCoeffC (![24, 23, 15] : Fin 3 → ZMod 37) 1 1 j).val)
      rw [hC]
      exact sample_lattice_min_gt 19 33 ecdsa_sample_lat_check_1
    · have hC : (fun j : Fin 2 => (diffCoeffC (![24, 23, 15] : Fin 3 → ZMod 37) 1 2 j).val) =
          ![23, 4] := by
        funext j
        fin_cases j
        · change (((24 : ZMod 37) - 15) * ((2 : ZMod 37) ^ 1)⁻¹).val = 23
          rw [pow_one, hinv2, hC20]; rfl
        · change (((23 : ZMod 37) - 15) * ((2 : ZMod 37) ^ 1)⁻¹).val = 4
          rw [pow_one, hinv2, hC21]; rfl
      change _ < ZLattice.minimum
        (attackLattice 37 2 fun j => (diffCoeffC (![24, 23, 15] : Fin 3 → ZMod 37) 1 2 j).val)
      rw [hC]
      exact sample_lattice_min_gt 23 4 ecdsa_sample_lat_check_2
  have hthm := theorem_1_1_ecdsa (n := 2) (ℓ := 6) (δ := 2) (δL := 1) (a := 5)
    (by omega) sampleECDSAParams (by decide) (by decide) (by omega)
    id k sigs hsigs hbits hmin
  exact ⟨sampleECDSAParams, 5, id, k, sigs, by decide, by decide, hsigs, hbits, hmin, hthm.1⟩

end Papers.arxiv_2307_03979
