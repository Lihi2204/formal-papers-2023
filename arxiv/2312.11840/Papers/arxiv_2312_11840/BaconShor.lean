module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben DalFavero, Rahul Sarkar, Jeremiah
   Rowland, Daan Camps, Nicolas Sawaya, Ryan LaRose, "Measurement reduction for expectation
   values via fine-grained commutativity", arXiv:2312.11840, https://arxiv.org/abs/2312.11840.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11840.MeasurementReduction
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Ring

/-!
# Bacon-Shor Stabilizers, Theorem 5, and Section 4 Asymptotic Models

This module formalizes Section 4 (`sec:single-shot`, `main.tex:389-462`) and the Bacon-Shor
Hamiltonian (`eqn:bacon_shor_hamiltonian`, `main.tex:310-321`) of DalFavero et al., *Measurement
reduction for expectation values via fine-grained commutativity* (`arXiv:2312.11840`):

* The Bacon-Shor stabilizer group on an $M \times N$ lattice as a genuine
  `InformationTheory.Coding.StabilizerCode (Fin M × Fin N)` (`baconShorCode`), together with
  equivalence of the open and periodic generator sets (`baconShorStabilizer_eq_periodic`).
* **Lemma 1** (`thm:Bacon-Shor row-wise`, `main.tex:395-403`): `baconShor_colWise_kCommute`,
  showing that any pair of elements from the $M \times N$ Bacon-Shor stabilizer group $M$-commute
  under column-major qubit ordering.
* **Corollary 2** (`thm:Bacon-Shor column-wise`, `main.tex:407-410`):
  `baconShor_rowWise_kCommute`, showing that any pair of elements $N$-commute under row-major
  qubit ordering.
* **Theorem 5** (`main.tex:415-417`): `baconShorHamiltonian_kStar_eq`,
  `baconShorPeriodicHamiltonian_kStar_eq`, `baconShorHamiltonian_sortedInsertion_threshold`, and
  `baconShor_kStar_isBigO_sqrt`, proving $k^*(M^2) = M$ identically and hence $k^*(n) = O(\sqrt{n})$
  for the square-lattice Bacon-Shor Hamiltonian.
* **Section 4 constant-scaling models** (`main.tex:430-458`): the 1D transverse-field Ising model
  (`eq:transverse_ising`, proving `tfim_kStar_eq_one`, `tfim_kStar_isBigO_one`, and
  `tfim_minGroups_eq_two`) and the 1D hardcore Bose-Hubbard model (proving
  `hardcoreBoseHubbard_minGroups_eq_three` and `hardcoreBoseHubbard_kStarMinGroups_isBigO_one`).
-/

public section

namespace Papers.arxiv_2312_11840

open InformationTheory.Coding

/-! ### 1. Bacon-Shor Stabilizer Code, Lemma 1, Corollary 2, and Theorem 5 -/

section BaconShorCode

/-- Row-major linearization `Fin M × Fin N ≃ Fin (M * N)` mapping `(r, c) ↦ r * N + c`, so
each row `r` forms a contiguous block of `N` qubits. -/
def rowMajorEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) :=
  finProdFinEquiv

theorem rowMajorEquiv_val (M N : ℕ) (r : Fin M) (c : Fin N) :
    (rowMajorEquiv M N (r, c)).val = r.val * N + c.val := by
  simp [rowMajorEquiv, finProdFinEquiv]; ring

/-- Column-major linearization `Fin M × Fin N ≃ Fin (M * N)` mapping `(r, c) ↦ c * M + r`, so
each column `c` forms a contiguous block of `M` qubits. -/
def colMajorEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) :=
  (Equiv.prodComm (Fin M) (Fin N)).trans (finProdFinEquiv.trans (finCongr (mul_comm N M)))

theorem colMajorEquiv_val (M N : ℕ) (r : Fin M) (c : Fin N) :
    (colMajorEquiv M N (r, c)).val = c.val * M + r.val := by
  simp [colMajorEquiv, finProdFinEquiv]; ring

/-- Open `X`-type Bacon-Shor stabilizer generator `S^x_i = ⨂_c X_{i,c} X_{i+1,c}` on the
`M × N` lattice for `0 ≤ i < M - 1`. -/
def baconShorXGen (M N : ℕ) (i : Fin (M - 1)) : PauliOp (Fin M × Fin N) :=
  PauliOp.pauliX fun q ↦ if q.1.val = i.val ∨ q.1.val = i.val + 1 then 1 else 0

/-- Open `Z`-type Bacon-Shor stabilizer generator `S^z_j = ⨂_r Z_{r,j} Z_{r,j+1}` on the
`M × N` lattice for `0 ≤ j < N - 1`. -/
def baconShorZGen (M N : ℕ) (j : Fin (N - 1)) : PauliOp (Fin M × Fin N) :=
  PauliOp.pauliZ fun q ↦ if q.2.val = j.val ∨ q.2.val = j.val + 1 then 1 else 0

/-- Periodic `X`-type Bacon-Shor stabilizer generator `S^x_i = ⨂_c X_{i,c} X_{(i+1) mod M, c}`
for `i : Fin M` (matching the `M`-term sum in `eqn:bacon_shor_hamiltonian`, `main.tex:313`). -/
def baconShorXGenPeriodic (M N : ℕ) (i : Fin M) : PauliOp (Fin M × Fin N) :=
  PauliOp.pauliX fun q ↦ if q.1.val = i.val ∨ q.1.val = (i.val + 1) % M then 1 else 0

/-- Periodic `Z`-type Bacon-Shor stabilizer generator `S^z_j = ⨂_r Z_{r,j} Z_{r,(j+1) mod N}`
for `j : Fin N` (matching the `N`-term sum in `eqn:bacon_shor_hamiltonian`, `main.tex:313`). -/
def baconShorZGenPeriodic (M N : ℕ) (j : Fin N) : PauliOp (Fin M × Fin N) :=
  PauliOp.pauliZ fun q ↦ if q.2.val = j.val ∨ q.2.val = (j.val + 1) % N then 1 else 0

/-- The generating set of the `M × N` Bacon-Shor stabilizer group. -/
def baconShorGenSet (M N : ℕ) : Set (PauliOp (Fin M × Fin N)) :=
  Set.range (baconShorXGen M N) ∪ Set.range (baconShorZGen M N)

/-- The Bacon-Shor stabilizer group on `M × N` qubits. -/
def baconShorStabilizer (M N : ℕ) : Subgroup (PauliOp (Fin M × Fin N)) :=
  Subgroup.closure (baconShorGenSet M N)

theorem baconShorXGen_mem_stabilizer (M N : ℕ) (i : Fin (M - 1)) :
    baconShorXGen M N i ∈ baconShorStabilizer M N :=
  Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)

theorem baconShorZGen_mem_stabilizer (M N : ℕ) (j : Fin (N - 1)) :
    baconShorZGen M N j ∈ baconShorStabilizer M N :=
  Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)

private lemma pauliX_prefix_mem_stabilizer (M N : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ M - 1 →
      PauliOp.pauliX (fun q : Fin M × Fin N ↦ if q.1.val = 0 ∨ q.1.val = k then 1 else 0) ∈
        baconShorStabilizer M N := by
  intro k hk1 hkM
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact baconShorXGen_mem_stabilizer M N ⟨0, by omega⟩
    · have hm1 : 1 ≤ m := by omega
      have hprev := ih hm1 (by omega)
      have hgen := baconShorXGen_mem_stabilizer M N ⟨m, by omega⟩
      have hmul : PauliOp.pauliX
            (fun q : Fin M × Fin N ↦ if q.1.val = 0 ∨ q.1.val = m + 1 then 1 else 0) =
          PauliOp.pauliX
            (fun q : Fin M × Fin N ↦ if q.1.val = 0 ∨ q.1.val = m then 1 else 0) *
          baconShorXGen M N ⟨m, by omega⟩ := by
        rw [baconShorXGen, PauliOp.pauliX_mul_pauliX]
        congr 1
        funext q
        change (if q.1.val = 0 ∨ q.1.val = m + 1 then (1 : ZMod 2) else 0) =
          (if q.1.val = 0 ∨ q.1.val = m then 1 else 0) +
          (if q.1.val = m ∨ q.1.val = m + 1 then 1 else 0)
        by_cases h0 : q.1.val = 0
        · simp [h0, Ne.symm hm0]
        · by_cases h1 : q.1.val = m
          · have hnot0 : m ≠ 0 := hm0
            have hnot1 : m ≠ m + 1 := by omega
            simp only [h1, hnot0, hnot1, or_self, true_or, or_true, ↓reduceIte]
            decide
          · by_cases h2 : q.1.val = m + 1
            · simp [h2]
            · simp [h0, h1, h2]
      rw [hmul]
      exact Subgroup.mul_mem _ hprev hgen

private lemma pauliZ_prefix_mem_stabilizer (M N : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ N - 1 →
      PauliOp.pauliZ (fun q : Fin M × Fin N ↦ if q.2.val = 0 ∨ q.2.val = k then 1 else 0) ∈
        baconShorStabilizer M N := by
  intro k hk1 hkN
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact baconShorZGen_mem_stabilizer M N ⟨0, by omega⟩
    · have hm1 : 1 ≤ m := by omega
      have hprev := ih hm1 (by omega)
      have hgen := baconShorZGen_mem_stabilizer M N ⟨m, by omega⟩
      have hmul : PauliOp.pauliZ
            (fun q : Fin M × Fin N ↦ if q.2.val = 0 ∨ q.2.val = m + 1 then 1 else 0) =
          PauliOp.pauliZ
            (fun q : Fin M × Fin N ↦ if q.2.val = 0 ∨ q.2.val = m then 1 else 0) *
          baconShorZGen M N ⟨m, by omega⟩ := by
        rw [baconShorZGen, PauliOp.pauliZ_mul_pauliZ]
        congr 1
        funext q
        change (if q.2.val = 0 ∨ q.2.val = m + 1 then (1 : ZMod 2) else 0) =
          (if q.2.val = 0 ∨ q.2.val = m then 1 else 0) +
          (if q.2.val = m ∨ q.2.val = m + 1 then 1 else 0)
        by_cases h0 : q.2.val = 0
        · simp [h0, Ne.symm hm0]
        · by_cases h1 : q.2.val = m
          · have hnot0 : m ≠ 0 := hm0
            have hnot1 : m ≠ m + 1 := by omega
            simp only [h1, hnot0, hnot1, or_self, true_or, or_true, ↓reduceIte]
            decide
          · by_cases h2 : q.2.val = m + 1
            · simp [h2]
            · simp [h0, h1, h2]
      rw [hmul]
      exact Subgroup.mul_mem _ hprev hgen

theorem baconShorXGenPeriodic_mem_stabilizer {M N : ℕ} (hM : 2 ≤ M) (i : Fin M) :
    baconShorXGenPeriodic M N i ∈ baconShorStabilizer M N := by
  by_cases hi : i.val < M - 1
  · have hEq : baconShorXGenPeriodic M N i = baconShorXGen M N ⟨i.val, hi⟩ := by
      simp only [baconShorXGenPeriodic, baconShorXGen]
      congr 1; funext q
      rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < M)]
    rw [hEq]
    exact baconShorXGen_mem_stabilizer M N ⟨i.val, hi⟩
  · have hi_last : i.val = M - 1 := by omega
    have hEq : baconShorXGenPeriodic M N i =
        PauliOp.pauliX
          (fun q : Fin M × Fin N ↦ if q.1.val = 0 ∨ q.1.val = M - 1 then 1 else 0) := by
      simp only [baconShorXGenPeriodic]
      congr 1; funext q
      have hmod : (i.val + 1) % M = 0 := by
        rw [hi_last, Nat.sub_add_cancel (by omega : 1 ≤ M), Nat.mod_self]
      rw [hmod, hi_last]
      simp only [or_comm]
    rw [hEq]
    exact pauliX_prefix_mem_stabilizer M N (M - 1) (by omega) le_rfl

theorem baconShorZGenPeriodic_mem_stabilizer {M N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    baconShorZGenPeriodic M N j ∈ baconShorStabilizer M N := by
  by_cases hj : j.val < N - 1
  · have hEq : baconShorZGenPeriodic M N j = baconShorZGen M N ⟨j.val, hj⟩ := by
      simp only [baconShorZGenPeriodic, baconShorZGen]
      congr 1; funext q
      rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < N)]
    rw [hEq]
    exact baconShorZGen_mem_stabilizer M N ⟨j.val, hj⟩
  · have hj_last : j.val = N - 1 := by omega
    have hEq : baconShorZGenPeriodic M N j =
        PauliOp.pauliZ
          (fun q : Fin M × Fin N ↦ if q.2.val = 0 ∨ q.2.val = N - 1 then 1 else 0) := by
      simp only [baconShorZGenPeriodic]
      congr 1; funext q
      have hmod : (j.val + 1) % N = 0 := by
        rw [hj_last, Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.mod_self]
      rw [hmod, hj_last]
      simp only [or_comm]
    rw [hEq]
    exact pauliZ_prefix_mem_stabilizer M N (N - 1) (by omega) le_rfl

/-- For `M, N ≥ 2`, the periodic generating set (`M` `X`-stabilizers and `N` `Z`-stabilizers)
generates the exact same subgroup as the open generating set (`M - 1` and `N - 1` generators). -/
theorem baconShorStabilizer_eq_periodic {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    baconShorStabilizer M N =
      Subgroup.closure (Set.range (baconShorXGenPeriodic M N) ∪
        Set.range (baconShorZGenPeriodic M N)) := by
  apply le_antisymm
  · rw [baconShorStabilizer, Subgroup.closure_le]
    rintro P (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · have hEq : baconShorXGen M N i = baconShorXGenPeriodic M N ⟨i.val, by omega⟩ := by
        simp only [baconShorXGen, baconShorXGenPeriodic]
        congr 1; funext q
        rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < M)]
      rw [hEq]
      exact Subgroup.subset_closure (Or.inl ⟨⟨i.val, by omega⟩, rfl⟩)
    · have hEq : baconShorZGen M N j = baconShorZGenPeriodic M N ⟨j.val, by omega⟩ := by
        simp only [baconShorZGen, baconShorZGenPeriodic]
        congr 1; funext q
        rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < N)]
      rw [hEq]
      exact Subgroup.subset_closure (Or.inr ⟨⟨j.val, by omega⟩, rfl⟩)
  · rw [Subgroup.closure_le]
    rintro P (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact baconShorXGenPeriodic_mem_stabilizer hM i
    · exact baconShorZGenPeriodic_mem_stabilizer hN j

private lemma kCommute_mul_left {n : ℕ} {k : ℕ} {P₁ P₂ Q : PauliOp (Fin n)}
    (h₁ : KCommute k P₁ Q) (h₂ : KCommute k P₂ Q) : KCommute k (P₁ * P₂) Q := by
  rw [kCommute_iff] at h₁ h₂ ⊢
  intro b
  have h1b := (commute_restrictSlice_iff (b * k) ((b + 1) * k) P₁ Q).mp (h₁ b)
  have h2b := (commute_restrictSlice_iff (b * k) ((b + 1) * k) P₂ Q).mp (h₂ b)
  rw [commute_restrictSlice_iff]
  calc ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ b * k ≤ q.1 ∧ q.1 < (b + 1) * k),
        ((P₁ * P₂).xVec q * Q.zVec q + (P₁ * P₂).zVec q * Q.xVec q)
      = (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ b * k ≤ q.1 ∧ q.1 < (b + 1) * k),
          (P₁.xVec q * Q.zVec q + P₁.zVec q * Q.xVec q)) +
        (∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ b * k ≤ q.1 ∧ q.1 < (b + 1) * k),
          (P₂.xVec q * Q.zVec q + P₂.zVec q * Q.xVec q)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [PauliOp.xVec_mul, PauliOp.zVec_mul, Pi.add_apply]
        ring
    _ = 0 + 0 := by rw [h1b, h2b]
    _ = 0 := zero_add 0

private lemma kCommute_inv_left {n : ℕ} {k : ℕ} {P Q : PauliOp (Fin n)}
    (h : KCommute k P Q) : KCommute k P⁻¹ Q := by
  have hsame : SameModPhase P⁻¹ P := by
    rw [sameModPhase_iff, PauliOp.symplecticVec_inv]
  exact (kCommute_congr_sameModPhase k hsame (sameModPhase_refl Q)).mpr h

private lemma kCommute_one_left {n : ℕ} (k : ℕ) (Q : PauliOp (Fin n)) :
    KCommute k (1 : PauliOp (Fin n)) Q := by
  rw [kCommute_iff]
  intro b
  rw [commute_restrictSlice_iff]
  refine Finset.sum_eq_zero fun q _ ↦ by simp

private lemma reindexPauli_mul' {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (P Q : PauliOp ι) : reindexPauli e (P * Q) = reindexPauli e P * reindexPauli e Q := by
  ext k
  · simp only [phase_reindexPauli, PauliOp.phase_mul, xVec_reindexPauli, zVec_reindexPauli]
    have hsum : (∑ q : ι, P.zVec q * Q.xVec q) =
        ∑ k : κ, P.zVec (e.symm k) * Q.xVec (e.symm k) :=
      (Fintype.sum_equiv e.symm (fun k ↦ P.zVec (e.symm k) * Q.xVec (e.symm k))
        (fun q ↦ P.zVec q * Q.xVec q) fun _ ↦ rfl).symm
    rw [hsum]
  · simp [PauliOp.xVec_mul]
  · simp [PauliOp.zVec_mul]

private lemma reindexPauli_inv' {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (P : PauliOp ι) : reindexPauli e P⁻¹ = (reindexPauli e P)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← reindexPauli_mul', inv_mul_cancel, reindexPauli_one]

private lemma kCommute_baconShorGen_colMajor (M N : ℕ)
    {P Q : PauliOp (Fin M × Fin N)} (hP : P ∈ baconShorGenSet M N) (hQ : Q ∈ baconShorGenSet M N) :
    KCommute M (reindexPauli (colMajorEquiv M N) P) (reindexPauli (colMajorEquiv M N) Q) := by
  have hXZ : ∀ (i : Fin (M - 1)) (j : Fin (N - 1)),
      KCommute M (reindexPauli (colMajorEquiv M N) (baconShorXGen M N i))
        (reindexPauli (colMajorEquiv M N) (baconShorZGen M N j)) := by
    intro i j
    rw [kCommute_iff]
    intro b
    by_cases hb : b < N
    · rw [commute_restrictSlice_iff]
      have hbij : (∑ q ∈ Finset.univ.filter (fun q : Fin (M * N) ↦ b * M ≤ q.1 ∧ q.1 < (b + 1) * M),
            ((reindexPauli (colMajorEquiv M N) (baconShorXGen M N i)).xVec q *
                (reindexPauli (colMajorEquiv M N) (baconShorZGen M N j)).zVec q +
              (reindexPauli (colMajorEquiv M N) (baconShorXGen M N i)).zVec q *
                (reindexPauli (colMajorEquiv M N) (baconShorZGen M N j)).xVec q)) =
          ∑ r : Fin M,
            (if r.val = i.val ∨ r.val = i.val + 1 then (1 : ZMod 2) else 0) *
              (if b = j.val ∨ b = j.val + 1 then 1 else 0) := by
        symm
        refine Finset.sum_bij (fun r _ ↦ colMajorEquiv M N (r, ⟨b, hb⟩)) ?_ ?_ ?_ ?_
        · intro r _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, colMajorEquiv_val]
          exact ⟨Nat.le_add_right _ _, by nlinarith [r.isLt]⟩
        · intro r₁ _ r₂ _ hEq
          exact congrArg Prod.fst ((colMajorEquiv M N).injective hEq)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hmul : (b + 1) * M = b * M + M := by ring
          let r : Fin M := ⟨q.1 - b * M, by omega⟩
          refine ⟨r, Finset.mem_univ r, ?_⟩
          apply Fin.ext
          rw [colMajorEquiv_val]
          simp [r, Nat.add_sub_of_le hq.1]
        · intro r _
          simp only [xVec_reindexPauli, zVec_reindexPauli, Equiv.symm_apply_apply,
            baconShorXGen, baconShorZGen, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
            PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, mul_zero, add_zero]
      rw [hbij, ← Finset.sum_mul]
      have hpair : ∑ r : Fin M, (if r.val = i.val ∨ r.val = i.val + 1 then (1 : ZMod 2) else 0) =
          0 := by
        let r₀ : Fin M := ⟨i.val, by omega⟩
        let r₁ : Fin M := ⟨i.val + 1, by omega⟩
        have hne : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]
        have hsum : ∑ r : Fin M, (if r.val = i.val ∨ r.val = i.val + 1 then (1 : ZMod 2) else 0) =
            ∑ r ∈ ({r₀, r₁} : Finset (Fin M)),
              (if r.val = i.val ∨ r.val = i.val + 1 then (1 : ZMod 2) else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
          have hnot : ¬ (r.val = i.val ∨ r.val = i.val + 1) := by
            rintro (h | h)
            · exact hr (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
            · exact hr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
        rw [hsum, Finset.sum_pair hne]
        simp only [r₀, r₁, true_or, or_true, ↓reduceIte]
        decide
      rw [hpair, zero_mul]
    · exact commute_restrictSlice_of_le_left
        (by rw [mul_comm]; exact Nat.mul_le_mul_right M (by omega)) _ _
  rcases hP with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases hQ with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · rw [kCommute_iff]; intro b
    rw [commute_restrictSlice_iff]
    refine Finset.sum_eq_zero fun q _ ↦ by simp [baconShorXGen]
  · exact hXZ i j'
  · exact kCommute_symm (hXZ i' j)
  · rw [kCommute_iff]; intro b
    rw [commute_restrictSlice_iff]
    refine Finset.sum_eq_zero fun q _ ↦ by simp [baconShorZGen]

/-- **Lemma 1 (`thm:Bacon-Shor row-wise`, `main.tex:395-403`)**:
Any pair of elements `S` and `S'` from the Bacon-Shor stabilizer group on `M × N` qubits
`M`-commute under column-major qubit ordering (column-wise). -/
theorem baconShor_colWise_kCommute (M N : ℕ) {S S' : PauliOp (Fin M × Fin N)}
    (hS : S ∈ baconShorStabilizer M N) (hS' : S' ∈ baconShorStabilizer M N) :
    KCommute M (reindexPauli (colMajorEquiv M N) S) (reindexPauli (colMajorEquiv M N) S') := by
  have hgen : ∀ P ∈ baconShorGenSet M N, ∀ Q ∈ baconShorStabilizer M N,
      KCommute M (reindexPauli (colMajorEquiv M N) P) (reindexPauli (colMajorEquiv M N) Q) := by
    intro P hP Q hQ
    refine Subgroup.closure_induction
      (p := fun Q _ ↦ KCommute M (reindexPauli (colMajorEquiv M N) P)
        (reindexPauli (colMajorEquiv M N) Q)) ?_ ?_ ?_ ?_ hQ
    · intro g hg; exact kCommute_baconShorGen_colMajor M N hP hg
    · rw [reindexPauli_one]; exact kCommute_symm (kCommute_one_left M _)
    · intro x y _ _ hx hy
      rw [reindexPauli_mul']
      exact kCommute_symm (kCommute_mul_left (kCommute_symm hx) (kCommute_symm hy))
    · intro x _ hx
      rw [reindexPauli_inv']
      exact kCommute_symm (kCommute_inv_left (kCommute_symm hx))
  refine Subgroup.closure_induction
    (p := fun S _ ↦ KCommute M (reindexPauli (colMajorEquiv M N) S)
      (reindexPauli (colMajorEquiv M N) S')) ?_ ?_ ?_ ?_ hS
  · intro g hg; exact hgen g hg S' hS'
  · rw [reindexPauli_one]; exact kCommute_one_left M _
  · intro x y _ _ hx hy
    rw [reindexPauli_mul']
    exact kCommute_mul_left hx hy
  · intro x _ hx
    rw [reindexPauli_inv']
    exact kCommute_inv_left hx

private lemma kCommute_baconShorGen_rowMajor (M N : ℕ)
    {P Q : PauliOp (Fin M × Fin N)} (hP : P ∈ baconShorGenSet M N) (hQ : Q ∈ baconShorGenSet M N) :
    KCommute N (reindexPauli (rowMajorEquiv M N) P) (reindexPauli (rowMajorEquiv M N) Q) := by
  have hXZ : ∀ (i : Fin (M - 1)) (j : Fin (N - 1)),
      KCommute N (reindexPauli (rowMajorEquiv M N) (baconShorXGen M N i))
        (reindexPauli (rowMajorEquiv M N) (baconShorZGen M N j)) := by
    intro i j
    rw [kCommute_iff]
    intro b
    by_cases hb : b < M
    · rw [commute_restrictSlice_iff]
      have hbij : (∑ q ∈ Finset.univ.filter (fun q : Fin (M * N) ↦ b * N ≤ q.1 ∧ q.1 < (b + 1) * N),
            ((reindexPauli (rowMajorEquiv M N) (baconShorXGen M N i)).xVec q *
                (reindexPauli (rowMajorEquiv M N) (baconShorZGen M N j)).zVec q +
              (reindexPauli (rowMajorEquiv M N) (baconShorXGen M N i)).zVec q *
                (reindexPauli (rowMajorEquiv M N) (baconShorZGen M N j)).xVec q)) =
          ∑ c : Fin N,
            (if b = i.val ∨ b = i.val + 1 then (1 : ZMod 2) else 0) *
              (if c.val = j.val ∨ c.val = j.val + 1 then 1 else 0) := by
        symm
        refine Finset.sum_bij (fun c _ ↦ rowMajorEquiv M N (⟨b, hb⟩, c)) ?_ ?_ ?_ ?_
        · intro c _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowMajorEquiv_val]
          exact ⟨Nat.le_add_right _ _, by nlinarith [c.isLt]⟩
        · intro c₁ _ c₂ _ hEq
          exact congrArg Prod.snd ((rowMajorEquiv M N).injective hEq)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          have hmul : (b + 1) * N = b * N + N := by ring
          let c : Fin N := ⟨q.1 - b * N, by omega⟩
          refine ⟨c, Finset.mem_univ c, ?_⟩
          apply Fin.ext
          rw [rowMajorEquiv_val]
          simp [c, Nat.add_sub_of_le hq.1]
        · intro c _
          simp only [xVec_reindexPauli, zVec_reindexPauli, Equiv.symm_apply_apply,
            baconShorXGen, baconShorZGen, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
            PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, mul_zero, add_zero]
      rw [hbij, ← Finset.mul_sum]
      have hpair : ∑ c : Fin N, (if c.val = j.val ∨ c.val = j.val + 1 then (1 : ZMod 2) else 0) =
          0 := by
        let c₀ : Fin N := ⟨j.val, by omega⟩
        let c₁ : Fin N := ⟨j.val + 1, by omega⟩
        have hne : c₀ ≠ c₁ := by simp [c₀, c₁, Fin.ext_iff]
        have hsum : ∑ c : Fin N, (if c.val = j.val ∨ c.val = j.val + 1 then (1 : ZMod 2) else 0) =
            ∑ c ∈ ({c₀, c₁} : Finset (Fin N)),
              (if c.val = j.val ∨ c.val = j.val + 1 then (1 : ZMod 2) else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
          have hnot : ¬ (c.val = j.val ∨ c.val = j.val + 1) := by
            rintro (h | h)
            · exact hc (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
            · exact hc (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
          exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
        rw [hsum, Finset.sum_pair hne]
        simp only [c₀, c₁, true_or, or_true, ↓reduceIte]
        decide
      rw [hpair, mul_zero]
    · exact commute_restrictSlice_of_le_left (Nat.mul_le_mul_right N (by omega)) _ _
  rcases hP with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> rcases hQ with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · rw [kCommute_iff]; intro b
    rw [commute_restrictSlice_iff]
    refine Finset.sum_eq_zero fun q _ ↦ by simp [baconShorXGen]
  · exact hXZ i j'
  · exact kCommute_symm (hXZ i' j)
  · rw [kCommute_iff]; intro b
    rw [commute_restrictSlice_iff]
    refine Finset.sum_eq_zero fun q _ ↦ by simp [baconShorZGen]

/-- **Corollary 2 (`thm:Bacon-Shor column-wise`, `main.tex:407-410`)**:
Any pair of elements `S` and `S'` from the Bacon-Shor stabilizer group on `M × N` qubits
`N`-commute under row-major qubit ordering (row-wise). -/
theorem baconShor_rowWise_kCommute (M N : ℕ) {S S' : PauliOp (Fin M × Fin N)}
    (hS : S ∈ baconShorStabilizer M N) (hS' : S' ∈ baconShorStabilizer M N) :
    KCommute N (reindexPauli (rowMajorEquiv M N) S) (reindexPauli (rowMajorEquiv M N) S') := by
  have hgen : ∀ P ∈ baconShorGenSet M N, ∀ Q ∈ baconShorStabilizer M N,
      KCommute N (reindexPauli (rowMajorEquiv M N) P) (reindexPauli (rowMajorEquiv M N) Q) := by
    intro P hP Q hQ
    refine Subgroup.closure_induction
      (p := fun Q _ ↦ KCommute N (reindexPauli (rowMajorEquiv M N) P)
        (reindexPauli (rowMajorEquiv M N) Q)) ?_ ?_ ?_ ?_ hQ
    · intro g hg; exact kCommute_baconShorGen_rowMajor M N hP hg
    · rw [reindexPauli_one]; exact kCommute_symm (kCommute_one_left N _)
    · intro x y _ _ hx hy
      rw [reindexPauli_mul']
      exact kCommute_symm (kCommute_mul_left (kCommute_symm hx) (kCommute_symm hy))
    · intro x _ hx
      rw [reindexPauli_inv']
      exact kCommute_symm (kCommute_inv_left (kCommute_symm hx))
  refine Subgroup.closure_induction
    (p := fun S _ ↦ KCommute N (reindexPauli (rowMajorEquiv M N) S)
      (reindexPauli (rowMajorEquiv M N) S')) ?_ ?_ ?_ ?_ hS
  · intro g hg; exact hgen g hg S' hS'
  · rw [reindexPauli_one]; exact kCommute_one_left N _
  · intro x y _ _ hx hy
    rw [reindexPauli_mul']
    exact kCommute_mul_left hx hy
  · intro x _ hx
    rw [reindexPauli_inv']
    exact kCommute_inv_left hx

/-- Every element of `baconShorStabilizer M N` has phase `0`, even `X`-weight in every column,
and `Z`-support constant along every column. In particular `-I ∉ baconShorStabilizer M N`. -/
private lemma baconShorStabilizer_phase_zero (M N : ℕ) {P : PauliOp (Fin M × Fin N)}
    (hP : P ∈ baconShorStabilizer M N) :
    P.phase = 0 ∧
    (∀ c : Fin N, ∑ r : Fin M, P.xVec (r, c) = 0) ∧
    (∀ c : Fin N, ∀ r₁ r₂ : Fin M, P.zVec (r₁, c) = P.zVec (r₂, c)) := by
  refine Subgroup.closure_induction
    (p := fun P _ ↦ P.phase = 0 ∧
      (∀ c : Fin N, ∑ r : Fin M, P.xVec (r, c) = 0) ∧
      (∀ c : Fin N, ∀ r₁ r₂ : Fin M, P.zVec (r₁, c) = P.zVec (r₂, c)))
    ?_ ?_ ?_ ?_ hP
  · rintro P (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨PauliOp.phase_pauliX _, ?_, fun _ _ _ ↦ by simp [baconShorXGen]⟩
      intro c
      let r₀ : Fin M := ⟨i.val, by omega⟩
      let r₁ : Fin M := ⟨i.val + 1, by omega⟩
      have hne : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]
      simp only [baconShorXGen, PauliOp.xVec_pauliX]
      have hsub : ∑ r : Fin M, (if r.val = i.val ∨ r.val = i.val + 1 then (1 : ZMod 2) else 0) =
          ∑ r ∈ ({r₀, r₁} : Finset (Fin M)),
            (if r.val = i.val ∨ r.val = i.val + 1 then (1 : ZMod 2) else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
        have hnot : ¬ (r.val = i.val ∨ r.val = i.val + 1) := by
          rintro (h | h)
          · exact hr (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
          · exact hr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
        exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
      rw [hsub, Finset.sum_pair hne]
      simp only [r₀, r₁, true_or, or_true, ↓reduceIte]
      decide
    · refine ⟨PauliOp.phase_pauliZ _, fun c ↦ by simp [baconShorZGen], fun c r₁ r₂ ↦ ?_⟩
      simp [baconShorZGen]
  · exact ⟨PauliOp.phase_one, fun _ ↦ by simp, fun _ _ _ ↦ rfl⟩
  · intro P Q _ _ ⟨hPph, hPx, hPz⟩ ⟨hQph, hQx, hQz⟩
    have hcross_zmod2 : ∑ q : Fin M × Fin N, P.zVec q * Q.xVec q = 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hM : M = 0
      · subst hM; simp
      · let r₀ : Fin M := ⟨0, by omega⟩
        have hconst : ∀ r : Fin M, P.zVec (r, c) * Q.xVec (r, c) =
            P.zVec (r₀, c) * Q.xVec (r, c) := fun r ↦ by rw [hPz c r r₀]
        simp_rw [hconst, ← Finset.mul_sum, hQx c, mul_zero]
    refine ⟨?_, ?_, ?_⟩
    · rw [PauliOp.phase_mul, hPph, hQph, zero_add, zero_add, hcross_zmod2]
      simp
    · intro c
      simp only [PauliOp.xVec_mul, Pi.add_apply, Finset.sum_add_distrib, hPx c, hQx c, add_zero]
    · intro c r₁ r₂
      simp only [PauliOp.zVec_mul, Pi.add_apply, hPz c r₁ r₂, hQz c r₁ r₂]
  · intro P _ ⟨hPph, hPx, hPz⟩
    have hself_zmod2 : ∑ q : Fin M × Fin N, P.zVec q * P.xVec q = 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hM : M = 0
      · subst hM; simp
      · let r₀ : Fin M := ⟨0, by omega⟩
        have hconst : ∀ r : Fin M, P.zVec (r, c) * P.xVec (r, c) =
            P.zVec (r₀, c) * P.xVec (r, c) := fun r ↦ by rw [hPz c r r₀]
        simp_rw [hconst, ← Finset.mul_sum, hPx c, mul_zero]
    have hmul : P * P = 1 := by
      ext q
      · rw [PauliOp.phase_mul, hPph, zero_add, zero_add, PauliOp.phase_one, hself_zmod2]
        simp
      · simp only [PauliOp.xVec_mul, Pi.add_apply, PauliOp.xVec_one, Pi.zero_apply]
        generalize P.xVec q = a; revert a; decide
      · simp only [PauliOp.zVec_mul, Pi.add_apply, PauliOp.zVec_one, Pi.zero_apply]
        generalize P.zVec q = a; revert a; decide
    rw [inv_eq_of_mul_eq_one_right hmul]
    exact ⟨hPph, hPx, hPz⟩

/-- The Bacon-Shor stabilizer group forms a genuine `InformationTheory.Coding.StabilizerCode`
on `Fin M × Fin N`. -/
def baconShorCode (M N : ℕ) : StabilizerCode (Fin M × Fin N) where
  stabilizer := baconShorStabilizer M N
  comm_stabilizer := fun P Q hP hQ ↦ by
    by_cases hM : M = 0
    · subst hM
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
      simp
    · have hK := baconShor_colWise_kCommute M N hP hQ
      have hcomm := commute_of_kCommute (by omega) hK
      exact (commute_reindexPauli_iff (colMajorEquiv M N) P Q).mp hcomm
  negOne_notMem := fun hmem ↦ by
    have h0 := (baconShorStabilizer_phase_zero M N hmem).1
    rw [PauliOp.phase_negOne] at h0
    revert h0; decide

/-- The open Bacon-Shor Hamiltonian on the `M × M` square lattice (`n = M * M` qubits, row-major
ordering), with `M - 1` `X`-stabilizer terms and `M - 1` `Z`-stabilizer terms, all with
coefficient `1`. -/
def baconShorHamiltonian (M : ℕ) : PauliHamiltonian (M * M) where
  numTerms := (M - 1) + (M - 1)
  coeff := fun _ ↦ 1
  pauli := fun idx ↦
    if h : idx.val < M - 1 then
      reindexPauli (rowMajorEquiv M M) (baconShorXGen M M ⟨idx.val, h⟩)
    else
      reindexPauli (rowMajorEquiv M M) (baconShorZGen M M ⟨idx.val - (M - 1), by omega⟩)

/-- The periodic Bacon-Shor Hamiltonian on the `M × M` square lattice (`n = M * M` qubits,
row-major ordering), with `M` `X`-stabilizer terms and `M` `Z`-stabilizer terms matching
Eq. `eqn:bacon_shor_hamiltonian` (`main.tex:313`). -/
def baconShorPeriodicHamiltonian (M : ℕ) : PauliHamiltonian (M * M) where
  numTerms := M + M
  coeff := fun _ ↦ 1
  pauli := fun idx ↦
    if h : idx.val < M then
      reindexPauli (rowMajorEquiv M M) (baconShorXGenPeriodic M M ⟨idx.val, h⟩)
    else
      reindexPauli (rowMajorEquiv M M) (baconShorZGenPeriodic M M ⟨idx.val - M, by omega⟩)

/-- For `M ≥ 2` and any `1 ≤ k < M`, the `X`-stabilizer `S^x_0` and `Z`-stabilizer `S^z_{k-1}`
fail to `k`-commute under row-major ordering (they overlap at the single qubit `(0, k - 1)` inside
block `0`). -/
theorem baconShor_not_kCommute_lt {M k : ℕ} (hM : 2 ≤ M) (hk1 : 1 ≤ k) (hkM : k < M) :
    ¬ KCommute k
      (reindexPauli (rowMajorEquiv M M) (baconShorXGen M M ⟨0, by omega⟩))
      (reindexPauli (rowMajorEquiv M M) (baconShorZGen M M ⟨k - 1, by omega⟩)) := by
  rw [kCommute_iff]
  intro hall
  have hb0 := (commute_restrictSlice_iff (0 * k) ((0 + 1) * k) _ _).mp (hall 0)
  let q₀ : Fin (M * M) := rowMajorEquiv M M (⟨0, by omega⟩, ⟨k - 1, by omega⟩)
  have hq₀_val : q₀.val = k - 1 := by simp [q₀, rowMajorEquiv_val]
  have hq₀_mem : q₀ ∈
      Finset.univ.filter (fun q : Fin (M * M) ↦ 0 * k ≤ q.1 ∧ q.1 < (0 + 1) * k) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, zero_add, one_mul, hq₀_val]
    omega
  have hsum : (∑ q ∈ Finset.univ.filter (fun q : Fin (M * M) ↦ 0 * k ≤ q.1 ∧ q.1 < (0 + 1) * k),
      ((reindexPauli (rowMajorEquiv M M) (baconShorXGen M M ⟨0, by omega⟩)).xVec q *
          (reindexPauli (rowMajorEquiv M M) (baconShorZGen M M ⟨k - 1, by omega⟩)).zVec q +
        (reindexPauli (rowMajorEquiv M M) (baconShorXGen M M ⟨0, by omega⟩)).zVec q *
          (reindexPauli (rowMajorEquiv M M) (baconShorZGen M M ⟨k - 1, by omega⟩)).xVec q)) =
      1 := by
    rw [Finset.sum_eq_single q₀]
    · simp only [q₀, xVec_reindexPauli, zVec_reindexPauli, Equiv.symm_apply_apply,
        baconShorXGen, baconShorZGen, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
        PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, true_or, ↓reduceIte,
        mul_one, mul_zero, add_zero]
    · intro q hq hqne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, zero_add, one_mul] at hq
      have hinv : (rowMajorEquiv M M).symm q = (⟨0, by omega⟩, ⟨q.1, lt_trans hq.2 hkM⟩) := by
        apply (rowMajorEquiv M M).injective
        apply Fin.ext
        rw [Equiv.apply_symm_apply, rowMajorEquiv_val]
        simp
      have hq_lt : q.1 < k - 1 := by
        have h1 : q.1 ≠ k - 1 := fun h ↦ hqne (Fin.ext (h.trans hq₀_val.symm))
        omega
      have hnotz : ¬ (q.1 = k - 1 ∨ q.1 = k - 1 + 1) := by omega
      simp only [xVec_reindexPauli, zVec_reindexPauli, hinv, baconShorXGen, baconShorZGen,
        PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
        Pi.zero_apply, hnotz, ↓reduceIte, mul_zero, add_zero]
    · intro h; exact (h hq₀_mem).elim
  rw [hsum] at hb0
  revert hb0; decide

private lemma baconShorHamiltonian_all_kCommute {M : ℕ} :
    ∀ i j : Fin (baconShorHamiltonian M).numTerms,
      KCommute M ((baconShorHamiltonian M).pauli i) ((baconShorHamiltonian M).pauli j) := by
  intro i j
  have hiLt : i.val < (M - 1) + (M - 1) := i.isLt
  have hjLt : j.val < (M - 1) + (M - 1) := j.isLt
  have hi : (baconShorHamiltonian M).pauli i =
      reindexPauli (rowMajorEquiv M M)
        (if h : i.val < M - 1 then baconShorXGen M M ⟨i.val, h⟩
         else baconShorZGen M M ⟨i.val - (M - 1), by omega⟩) := by
    simp only [baconShorHamiltonian]; split_ifs <;> rfl
  have hj : (baconShorHamiltonian M).pauli j =
      reindexPauli (rowMajorEquiv M M)
        (if h : j.val < M - 1 then baconShorXGen M M ⟨j.val, h⟩
         else baconShorZGen M M ⟨j.val - (M - 1), by omega⟩) := by
    simp only [baconShorHamiltonian]; split_ifs <;> rfl
  rw [hi, hj]
  apply baconShor_rowWise_kCommute M M
  · split_ifs
    · exact baconShorXGen_mem_stabilizer M M _
    · exact baconShorZGen_mem_stabilizer M M _
  · split_ifs
    · exact baconShorXGen_mem_stabilizer M M _
    · exact baconShorZGen_mem_stabilizer M M _

private lemma baconShorHamiltonian_not_all_kCommute_lt {M k : ℕ} (hM : 2 ≤ M)
    (hk1 : 1 ≤ k) (hkM : k < M) :
    ¬ ∀ i j : Fin (baconShorHamiltonian M).numTerms,
      KCommute k ((baconShorHamiltonian M).pauli i) ((baconShorHamiltonian M).pauli j) := by
  intro h
  let i₀ : Fin (baconShorHamiltonian M).numTerms := ⟨0, by simp [baconShorHamiltonian]; omega⟩
  let j₀ : Fin (baconShorHamiltonian M).numTerms :=
    ⟨(M - 1) + (k - 1), by simp [baconShorHamiltonian]; omega⟩
  have hbad := h i₀ j₀
  have hi₀ : (baconShorHamiltonian M).pauli i₀ =
      reindexPauli (rowMajorEquiv M M) (baconShorXGen M M ⟨0, by omega⟩) := by
    simp [baconShorHamiltonian, i₀, show 0 < M - 1 by omega]
  have hj₀ : (baconShorHamiltonian M).pauli j₀ =
      reindexPauli (rowMajorEquiv M M) (baconShorZGen M M ⟨k - 1, by omega⟩) := by
    have hge : ¬ (M - 1) + (k - 1) < M - 1 := by omega
    simp only [baconShorHamiltonian, j₀, hge, ↓reduceDIte]
    congr 2; ext; simp
  rw [hi₀, hj₀] at hbad
  exact baconShor_not_kCommute_lt hM hk1 hkM hbad

/-- Exact threshold for the open Bacon-Shor Hamiltonian on the `M × M` square lattice:
`k*(H_M) = M` for every `M : ℕ`. -/
theorem baconShorHamiltonian_kStar_eq (M : ℕ) :
    kStar (baconShorHamiltonian M) = M := by
  by_cases hM0 : M = 0
  · subst hM0; exact kStar_zero _
  · by_cases hM1 : M = 1
    · subst hM1; exact kStar_one _
    · have hM2 : 2 ≤ M := by omega
      exact kStar_eq_of_singleGroup_threshold (by omega) (Nat.le_mul_self M)
        (by simp [baconShorHamiltonian]; omega) (fun _ ↦ one_ne_zero)
        baconShorHamiltonian_all_kCommute
        (fun k hk1 hkM ↦ baconShorHamiltonian_not_all_kCommute_lt hM2 hk1 hkM)

/-- Exact threshold for the periodic Bacon-Shor Hamiltonian (`eqn:bacon_shor_hamiltonian`,
`main.tex:313`) on the `M × M` square lattice: `k*(H_M^per) = M` for every `M : ℕ`. -/
theorem baconShorPeriodicHamiltonian_kStar_eq (M : ℕ) :
    kStar (baconShorPeriodicHamiltonian M) = M := by
  by_cases hM0 : M = 0
  · subst hM0; exact kStar_zero _
  · by_cases hM1 : M = 1
    · subst hM1; exact kStar_one _
    · have hM2 : 2 ≤ M := by omega
      refine kStar_eq_of_singleGroup_threshold (by omega) (Nat.le_mul_self M)
        (by simp [baconShorPeriodicHamiltonian]; omega) (fun _ ↦ one_ne_zero) ?_ ?_
      · intro i j
        have hiLt : i.val < M + M := i.isLt
        have hjLt : j.val < M + M := j.isLt
        have hi : (baconShorPeriodicHamiltonian M).pauli i =
            reindexPauli (rowMajorEquiv M M)
              (if h : i.val < M then baconShorXGenPeriodic M M ⟨i.val, h⟩
               else baconShorZGenPeriodic M M ⟨i.val - M, by omega⟩) := by
          simp only [baconShorPeriodicHamiltonian]; split_ifs <;> rfl
        have hj : (baconShorPeriodicHamiltonian M).pauli j =
            reindexPauli (rowMajorEquiv M M)
              (if h : j.val < M then baconShorXGenPeriodic M M ⟨j.val, h⟩
               else baconShorZGenPeriodic M M ⟨j.val - M, by omega⟩) := by
          simp only [baconShorPeriodicHamiltonian]; split_ifs <;> rfl
        rw [hi, hj]
        apply baconShor_rowWise_kCommute M M
        · split_ifs
          · exact baconShorXGenPeriodic_mem_stabilizer hM2 _
          · exact baconShorZGenPeriodic_mem_stabilizer hM2 _
        · split_ifs
          · exact baconShorXGenPeriodic_mem_stabilizer hM2 _
          · exact baconShorZGenPeriodic_mem_stabilizer hM2 _
      · intro k hk1 hkM h
        let i₀ : Fin (baconShorPeriodicHamiltonian M).numTerms :=
          ⟨0, by simp [baconShorPeriodicHamiltonian]; omega⟩
        let j₀ : Fin (baconShorPeriodicHamiltonian M).numTerms :=
          ⟨M + (k - 1), by simp [baconShorPeriodicHamiltonian]; omega⟩
        have hbad := h i₀ j₀
        have hi₀ : (baconShorPeriodicHamiltonian M).pauli i₀ =
            reindexPauli (rowMajorEquiv M M) (baconShorXGen M M ⟨0, by omega⟩) := by
          simp only [baconShorPeriodicHamiltonian, i₀, show 0 < M by omega, ↓reduceDIte]
          congr 1
          simp only [baconShorXGenPeriodic, baconShorXGen]
          congr 1; funext q
          rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < M)]
        have hj₀ : (baconShorPeriodicHamiltonian M).pauli j₀ =
            reindexPauli (rowMajorEquiv M M) (baconShorZGen M M ⟨k - 1, by omega⟩) := by
          have hge : ¬ M + (k - 1) < M := by omega
          simp only [baconShorPeriodicHamiltonian, j₀, hge, ↓reduceDIte,
            baconShorZGenPeriodic, baconShorZGen]
          congr 2; funext q
          have hsub : M + (k - 1) - M = k - 1 := by omega
          simp only [hsub, Nat.mod_eq_of_lt (by omega : k - 1 + 1 < M)]
        rw [hi₀, hj₀] at hbad
        exact baconShor_not_kCommute_lt hM2 hk1 hkM hbad

/-- Sorted insertion on the `M × M` Bacon-Shor Hamiltonian (`M ≥ 2`) attains the single-group
maximum `R̂` at `k = M`, and strictly less than the maximum for every `1 ≤ k < M`. -/
theorem baconShorHamiltonian_sortedInsertion_threshold {M : ℕ} (hM : 2 ≤ M) :
    rHat (baconShorHamiltonian M) (sortedInsertion M (baconShorHamiltonian M)) =
      globalMaxRHat (baconShorHamiltonian M) ∧
    ∀ k, 1 ≤ k → k < M →
      rHat (baconShorHamiltonian M) (sortedInsertion k (baconShorHamiltonian M)) <
        globalMaxRHat (baconShorHamiltonian M) := by
  have hMle : M ≤ M * M := Nat.le_mul_self M
  have hsingleM : ValidKGrouping M (baconShorHamiltonian M)
      (singleGroup (baconShorHamiltonian M)) :=
    singleGroup_valid_iff.mpr
      ⟨by simp [baconShorHamiltonian]; omega, baconShorHamiltonian_all_kCommute⟩
  have hglob : globalMaxRHat (baconShorHamiltonian M) =
      rHat (baconShorHamiltonian M) (singleGroup (baconShorHamiltonian M)) :=
    le_antisymm (globalMaxRHat_le_singleGroup _)
      ((rHat_le_maxRHat hsingleM).trans (maxRHat_le_globalMaxRHat _ (by omega) hMle))
  constructor
  · rw [sortedInsertion_eq_singleGroup (by simp [baconShorHamiltonian]; omega)
      baconShorHamiltonian_all_kCommute, hglob]
  · intro k hk1 hkM
    have hvalid := sortedInsertion_valid k (baconShorHamiltonian M)
    rw [hglob]
    exact rHat_lt_singleGroup_of_two_le_card hvalid (fun _ ↦ one_ne_zero)
      (two_le_card_of_not_forall_kCommute hvalid
        (baconShorHamiltonian_not_all_kCommute_lt hM hk1 hkM))

/-- **Theorem 5 (`main.tex:415-417`)**:
For the Bacon-Shor Hamiltonian on an `M × M` square lattice of `n = M ^ 2` qubits,
`k*(n) = O(√n)` (in fact `k*(M ^ 2) = M = √(M ^ 2)` identically, for both open and periodic
Bacon-Shor Hamiltonians). -/
theorem baconShor_kStar_isBigO_sqrt :
    Asymptotics.IsBigO Filter.atTop
      (fun M : ℕ ↦ (kStar (baconShorHamiltonian M) : ℝ))
      (fun M : ℕ ↦ Real.sqrt ((M * M : ℕ) : ℝ)) ∧
    Asymptotics.IsBigO Filter.atTop
      (fun M : ℕ ↦ (kStar (baconShorPeriodicHamiltonian M) : ℝ))
      (fun M : ℕ ↦ Real.sqrt ((M * M : ℕ) : ℝ)) := by
  have hsqrt : ∀ M : ℕ, Real.sqrt ((M * M : ℕ) : ℝ) = (M : ℝ) := fun M ↦ by
    have hmul : ((M * M : ℕ) : ℝ) = (M : ℝ) * (M : ℝ) := by push_cast; rfl
    rw [hmul, Real.sqrt_mul_self (Nat.cast_nonneg M)]
  constructor
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun M ↦ ?_)
    rw [baconShorHamiltonian_kStar_eq M, hsqrt M, one_mul]
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun M ↦ ?_)
    rw [baconShorPeriodicHamiltonian_kStar_eq M, hsqrt M, one_mul]

/-- Concrete ground witness for the `2 × 2` Bacon-Shor code and Theorem 5 (`M = 2`, `n = 4`). -/
theorem baconShor_twoByTwo_witness :
    (baconShorCode 2 2).stabilizer = baconShorStabilizer 2 2 ∧
      kStar (baconShorHamiltonian 2) = 2 ∧
      kStar (baconShorPeriodicHamiltonian 2) = 2 :=
  ⟨rfl, baconShorHamiltonian_kStar_eq 2, baconShorPeriodicHamiltonian_kStar_eq 2⟩

end BaconShorCode

/-! ### 2. Section 4 Models: 1D TFIM and 1D Hardcore Bose-Hubbard -/

section Section4Models

/-- The `n`-qubit 1D transverse-field Ising model (TFIM) Hamiltonian (`eq:transverse_ising`,
`main.tex:432-436`): `H_n = J ∑_{i=0}^{n-2} Z_i Z_{i+1} + g ∑_{i=0}^{n-1} X_i`. -/
def tfimHamiltonian (n : ℕ) (J g : ℝ) : PauliHamiltonian n where
  numTerms := (n - 1) + n
  coeff := fun idx ↦ if idx.val < n - 1 then J else g
  pauli := fun idx ↦
    if idx.val < n - 1 then
      PauliOp.pauliZ fun q ↦ if q.val = idx.val ∨ q.val = idx.val + 1 then 1 else 0
    else
      PauliOp.pauliX fun q ↦ if q.val = idx.val - (n - 1) then 1 else 0

/-- For the 1D TFIM Hamiltonian, any two terms `k`-commute for a given `k ≥ 1` if and only if
they `1`-commute (qubit-wise commute). -/
theorem tfim_kCommute_iff_one (n : ℕ) (J g : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (i j : Fin (tfimHamiltonian n J g).numTerms) :
    KCommute k ((tfimHamiltonian n J g).pauli i) ((tfimHamiltonian n J g).pauli j) ↔
      KCommute 1 ((tfimHamiltonian n J g).pauli i) ((tfimHamiltonian n J g).pauli j) := by
  constructor
  · intro hK
    have hcomm := commute_of_kCommute (by omega) hK
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def] at hcomm
    rw [kCommute_one_iff]
    intro q
    have hiLt : i.val < (n - 1) + n := i.isLt
    have hjLt : j.val < (n - 1) + n := j.isLt
    simp only [tfimHamiltonian] at hcomm ⊢
    by_cases hi : i.val < n - 1 <;> by_cases hj : j.val < n - 1
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
        PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply, zero_mul, zero_add,
        PauliOp.symplecticVec_apply] at hcomm ⊢
      let q₀ : Fin n := ⟨j.val - (n - 1), by omega⟩
      have hsingle : (∑ l : Fin n,
          (if l.val = i.val ∨ l.val = i.val + 1 then (1 : ZMod 2) else 0) *
            (if l.val = j.val - (n - 1) then 1 else 0)) =
          (if q₀.val = i.val ∨ q₀.val = i.val + 1 then (1 : ZMod 2) else 0) := by
        rw [Finset.sum_eq_single q₀]
        · simp [q₀]
        · intro l _ hlne
          have hne : l.val ≠ j.val - (n - 1) := fun h ↦ hlne (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ q₀)).elim
      rw [hsingle] at hcomm
      by_cases hqq₀ : q = q₀
      · subst hqq₀; simp [q₀, hcomm]
      · have hne : q.val ≠ j.val - (n - 1) := fun h ↦ hqq₀ (Fin.ext h)
        simp [hne]
    · simp only [hi, hj, ↓reduceIte, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ,
        PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply, zero_mul, add_zero,
        PauliOp.symplecticVec_apply] at hcomm ⊢
      let q₀ : Fin n := ⟨i.val - (n - 1), by omega⟩
      have hsingle : (∑ l : Fin n,
          (if l.val = i.val - (n - 1) then (1 : ZMod 2) else 0) *
            (if l.val = j.val ∨ l.val = j.val + 1 then 1 else 0)) =
          (if q₀.val = j.val ∨ q₀.val = j.val + 1 then (1 : ZMod 2) else 0) := by
        rw [Finset.sum_eq_single q₀]
        · simp [q₀]
        · intro l _ hlne
          have hne : l.val ≠ i.val - (n - 1) := fun h ↦ hlne (Fin.ext h)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ q₀)).elim
      rw [hsingle] at hcomm
      by_cases hqq₀ : q = q₀
      · subst hqq₀; simp [q₀, hcomm]
      · have hne : q.val ≠ i.val - (n - 1) := fun h ↦ hqq₀ (Fin.ext h)
        simp [hne]
    · simp [hi, hj]
  · intro h1
    simpa [one_mul] using kCommute_mul (c := k) (k := 1) h1

/-- For the 1D TFIM Hamiltonian (`n ≥ 1`), the set of valid `k`-commuting groupings is identical
for all `k ≥ 1`, so `k*(H_n) = 1` identically and `k*(n) = O(1)` (`main.tex:430-436`). -/
theorem tfim_kStar_eq_one {n : ℕ} (hn : 1 ≤ n) (J g : ℝ) :
    kStar (tfimHamiltonian n J g) = 1 := by
  refine kStar_eq_one_of_const hn fun k hk _ ↦ maxRHat_eq_of_validKGroupings_eq ?_
  ext G
  simp only [mem_validKGroupings_iff, validKGrouping_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall₂_congr fun grp _ ↦ forall₂_congr fun i _ ↦ forall₂_congr fun j _ ↦
    tfim_kCommute_iff_one n J g hk i j

/-- Asymptotic constant scaling `k*(H_n) = O(1)` for the 1D TFIM (`main.tex:430-436`). -/
theorem tfim_kStar_isBigO_one (J g : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (kStar (tfimHamiltonian n J g) : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [tfim_kStar_eq_one hn J g, Nat.cast_one, one_mul]

/-- For `n ≥ 2` and any `k ≥ 1`, the minimum number of `k`-commuting groups for the 1D TFIM
Hamiltonian is exactly `2` (the `Z`-group and the `X`-group, `main.tex:436`). -/
theorem tfim_minGroups_eq_two {n : ℕ} (hn : 2 ≤ n) (J g : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    minGroups (tfimHamiltonian n J g) k = 2 := by
  let gZ : Finset (Fin (tfimHamiltonian n J g).numTerms) :=
    Finset.univ.filter fun idx ↦ idx.val < n - 1
  let gX : Finset (Fin (tfimHamiltonian n J g).numTerms) :=
    Finset.univ.filter fun idx ↦ ¬ idx.val < n - 1
  have hgZ_ne : gZ.Nonempty := ⟨⟨0, by simp [tfimHamiltonian]; omega⟩, by simp [gZ]; omega⟩
  have hgX_ne : gX.Nonempty :=
    ⟨⟨n - 1, by simp [tfimHamiltonian]; omega⟩, by simp [gX]; omega⟩
  have hdisj_ZX : Disjoint gZ gX := by
    rw [Finset.disjoint_left]
    intro x hxZ hxX
    exact (Finset.mem_filter.mp hxX).2 (Finset.mem_filter.mp hxZ).2
  have hne_ZX : gZ ≠ gX := fun h ↦ by
    obtain ⟨x, hx⟩ := hgZ_ne
    exact Finset.disjoint_left.mp hdisj_ZX hx (h ▸ hx)
  have hvalid2 : ValidKGrouping k (tfimHamiltonian n J g) {gZ, gX} := by
    rw [validKGrouping_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro grp hgrp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgrp
      rcases hgrp with rfl | rfl
      · exact hgZ_ne
      · exact hgX_ne
    · ext idx
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq,
        Finset.mem_univ, iff_true]
      by_cases h : idx.val < n - 1
      · exact ⟨gZ, Or.inl rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · exact ⟨gX, Or.inr rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    · intro g₁ hg₁ g₂ hg₂ hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg₁ hg₂
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl
      · exact (hne rfl).elim
      · exact hdisj_ZX
      · exact hdisj_ZX.symm
      · exact (hne rfl).elim
    · intro grp hgrp i hi j hj
      rw [tfim_kCommute_iff_one n J g hk, kCommute_one_iff]
      intro q
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgrp
      rcases hgrp with rfl | rfl
      · have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        simp [tfimHamiltonian, hi', hj']
      · have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        simp [tfimHamiltonian, hi', hj']
  apply le_antisymm
  · calc minGroups (tfimHamiltonian n J g) k
        ≤ ({gZ, gX} : Finset _).card := minGroups_le_card hvalid2
      _ = 2 := Finset.card_pair hne_ZX
  · obtain ⟨G, hG, hEq⟩ := exists_validKGrouping_card_eq_minGroups (tfimHamiltonian n J g) k
    rw [← hEq]
    refine two_le_card_of_not_forall_kCommute hG ?_
    intro hall
    let i₀ : Fin (tfimHamiltonian n J g).numTerms := ⟨0, by simp [tfimHamiltonian]; omega⟩
    let j₀ : Fin (tfimHamiltonian n J g).numTerms := ⟨n - 1, by simp [tfimHamiltonian]; omega⟩
    have h1 := (tfim_kCommute_iff_one n J g hk i₀ j₀).mp (hall i₀ j₀)
    have hq0 := (kCommute_one_iff _ _).mp h1 ⟨0, by omega⟩
    simp [tfimHamiltonian, i₀, j₀, show 0 < n - 1 by omega] at hq0

/-- The `n`-qubit 1D hardcore Bose-Hubbard qubit Hamiltonian (`main.tex:454-458`):
`H = (t/2) ∑_{i=0}^{n-2} (X_i X_{i+1} + Y_i Y_{i+1}) + 2g ∑_{j=0}^{n-1} (I - Z_j)`. -/
noncomputable def hardcoreBoseHubbard (n : ℕ) (t g : ℝ) : PauliHamiltonian n where
  numTerms := (n - 1) + (n - 1) + n + 1
  coeff := fun idx ↦
    if idx.val < n - 1 then t / 2
    else if idx.val < 2 * (n - 1) then t / 2
    else if idx.val < 2 * (n - 1) + n then -2 * g
    else 2 * g * (n : ℝ)
  pauli := fun idx ↦
    if idx.val < n - 1 then
      PauliOp.pauliX fun q ↦ if q.val = idx.val ∨ q.val = idx.val + 1 then 1 else 0
    else if idx.val < 2 * (n - 1) then
      PauliOp.ofLocalFactors 0 fun q ↦
        if q.val = idx.val - (n - 1) ∨ q.val = idx.val - (n - 1) + 1 then (1, 1) else (0, 0)
    else if idx.val < 2 * (n - 1) + n then
      PauliOp.pauliZ fun q ↦ if q.val = idx.val - 2 * (n - 1) then 1 else 0
    else
      1

/-- For the 1D hardcore Bose-Hubbard Hamiltonian (`main.tex:458`), all `X_i X_{i+1}` terms
mutually `1`-commute, all `Y_i Y_{i+1}` terms mutually `1`-commute, and all `Z_j` and `I` terms
mutually `1`-commute, giving exactly `3` groups for all `n ≥ 3` and all `k ≥ 1`. -/
theorem hardcoreBoseHubbard_minGroups_eq_three {n : ℕ} (hn : 3 ≤ n) (t g : ℝ) {k : ℕ}
    (hk : 1 ≤ k) : minGroups (hardcoreBoseHubbard n t g) k = 3 := by
  let gX : Finset (Fin (hardcoreBoseHubbard n t g).numTerms) :=
    Finset.univ.filter fun idx ↦ idx.val < n - 1
  let gY : Finset (Fin (hardcoreBoseHubbard n t g).numTerms) :=
    Finset.univ.filter fun idx ↦ ¬ idx.val < n - 1 ∧ idx.val < 2 * (n - 1)
  let gZ : Finset (Fin (hardcoreBoseHubbard n t g).numTerms) :=
    Finset.univ.filter fun idx ↦ ¬ idx.val < 2 * (n - 1)
  have hgX_ne : gX.Nonempty := ⟨⟨0, by simp [hardcoreBoseHubbard]⟩, by simp [gX]; omega⟩
  have hgY_ne : gY.Nonempty :=
    ⟨⟨n - 1, by simp [hardcoreBoseHubbard]; omega⟩, by simp [gY]; omega⟩
  have hgZ_ne : gZ.Nonempty :=
    ⟨⟨2 * (n - 1), by simp [hardcoreBoseHubbard]; omega⟩, by simp [gZ]⟩
  have hdXY : Disjoint gX gY := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  have hdXZ : Disjoint gX gZ := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (by have := (Finset.mem_filter.mp h1).2; omega)
  have hdYZ : Disjoint gY gZ := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.2
  have hneXY : gX ≠ gY := fun h ↦ by
    obtain ⟨x, hx⟩ := hgX_ne; exact Finset.disjoint_left.mp hdXY hx (h ▸ hx)
  have hneXZ : gX ≠ gZ := fun h ↦ by
    obtain ⟨x, hx⟩ := hgX_ne; exact Finset.disjoint_left.mp hdXZ hx (h ▸ hx)
  have hneYZ : gY ≠ gZ := fun h ↦ by
    obtain ⟨x, hx⟩ := hgY_ne; exact Finset.disjoint_left.mp hdYZ hx (h ▸ hx)
  have hvalid3 : ValidKGrouping k (hardcoreBoseHubbard n t g) {gX, gY, gZ} := by
    rw [validKGrouping_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro grp hgrp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgrp
      rcases hgrp with rfl | rfl | rfl
      · exact hgX_ne
      · exact hgY_ne
      · exact hgZ_ne
    · ext idx
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq,
        Finset.mem_univ, iff_true]
      by_cases h1 : idx.val < n - 1
      · exact ⟨gX, Or.inl rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
      · by_cases h2 : idx.val < 2 * (n - 1)
        · exact ⟨gY, Or.inr (Or.inl rfl), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
        · exact ⟨gZ, Or.inr (Or.inr rfl), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
    · intro g₁ hg₁ g₂ hg₂ hne
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hg₁ hg₂
      rcases hg₁ with rfl | rfl | rfl <;> rcases hg₂ with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact hdXY
      · exact hdXZ
      · exact hdXY.symm
      · exact (hne rfl).elim
      · exact hdYZ
      · exact hdXZ.symm
      · exact hdYZ.symm
      · exact (hne rfl).elim
    · intro grp hgrp i hi j hj
      suffices h1 : KCommute 1 ((hardcoreBoseHubbard n t g).pauli i)
          ((hardcoreBoseHubbard n t g).pauli j) by
        simpa [one_mul] using kCommute_mul (c := k) (k := 1) h1
      rw [kCommute_one_iff]
      intro q
      simp only [Finset.mem_insert, Finset.mem_singleton] at hgrp
      rcases hgrp with rfl | rfl | rfl
      · have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        simp [hardcoreBoseHubbard, hi', hj']
      · obtain ⟨hi1, hi2⟩ := (Finset.mem_filter.mp hi).2
        obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
        simp only [hardcoreBoseHubbard, hi1, hi2, hj1, hj2, ↓reduceIte,
          xVec_ofLocalFactors, zVec_ofLocalFactors]
        split_ifs <;> decide
      · have hi2 := (Finset.mem_filter.mp hi).2
        have hj2 := (Finset.mem_filter.mp hj).2
        have hi1 : ¬ i.val < n - 1 := by omega
        have hj1 : ¬ j.val < n - 1 := by omega
        simp only [hardcoreBoseHubbard, hi1, hi2, hj1, hj2, ↓reduceIte]
        split_ifs <;> simp
  apply le_antisymm
  · have hcard3 : ({gX, gY, gZ} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hneXY, hneXZ]), Finset.card_pair hneYZ]
    exact (minGroups_le_card hvalid3).trans (le_of_eq hcard3)
  · obtain ⟨G, hG, hEq⟩ := exists_validKGrouping_card_eq_minGroups (hardcoreBoseHubbard n t g) k
    obtain ⟨_, hcovG, _, hcommG⟩ := validKGrouping_iff.mp hG
    rw [← hEq]
    let iX : Fin (hardcoreBoseHubbard n t g).numTerms := ⟨0, by simp [hardcoreBoseHubbard]⟩
    let iY : Fin (hardcoreBoseHubbard n t g).numTerms :=
      ⟨(n - 1) + 1, by simp [hardcoreBoseHubbard]; omega⟩
    let iZ : Fin (hardcoreBoseHubbard n t g).numTerms :=
      ⟨2 * (n - 1) + 1, by simp [hardcoreBoseHubbard]; omega⟩
    have hnot_XY : ¬ KCommute k ((hardcoreBoseHubbard n t g).pauli iX)
        ((hardcoreBoseHubbard n t g).pauli iY) := by
      intro hK
      have hcomm :=
        (PauliOp.commute_iff_symplecticInner_eq_zero _ _).mp (commute_of_kCommute (by omega) hK)
      rw [PauliOp.symplecticInner_def] at hcomm
      have h1 : (∑ q : Fin n,
          (((hardcoreBoseHubbard n t g).pauli iX).xVec q *
              ((hardcoreBoseHubbard n t g).pauli iY).zVec q +
            ((hardcoreBoseHubbard n t g).pauli iX).zVec q *
              ((hardcoreBoseHubbard n t g).pauli iY).xVec q)) = 1 := by
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
        · simp [hardcoreBoseHubbard, iX, iY, show 0 < n - 1 by omega,
            show ¬ (n - 1) + 1 < n - 1 by omega, show (n - 1) + 1 < 2 * (n - 1) by omega,
            xVec_ofLocalFactors, zVec_ofLocalFactors]
        · intro q _ hqne
          have hne1 : q.val ≠ 1 := fun h ↦ hqne (Fin.ext h)
          simp only [hardcoreBoseHubbard, iX, iY, show 0 < n - 1 by omega,
            show ¬ (n - 1) + 1 < n - 1 by omega, show (n - 1) + 1 < 2 * (n - 1) by omega,
            ↓reduceIte, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply, zero_mul,
            add_zero, zVec_ofLocalFactors]
          have hsub : (n - 1) + 1 - (n - 1) = 1 := by omega
          rw [hsub]
          by_cases h0 : q.val = 0
          · simp [h0]
          · simp [h0, hne1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [PauliOp.symplecticVec_apply] at hcomm
      rw [h1] at hcomm
      revert hcomm; decide
    have hnot_XZ : ¬ KCommute k ((hardcoreBoseHubbard n t g).pauli iX)
        ((hardcoreBoseHubbard n t g).pauli iZ) := by
      intro hK
      have hcomm :=
        (PauliOp.commute_iff_symplecticInner_eq_zero _ _).mp (commute_of_kCommute (by omega) hK)
      rw [PauliOp.symplecticInner_def] at hcomm
      have h1 : (∑ q : Fin n,
          (((hardcoreBoseHubbard n t g).pauli iX).xVec q *
              ((hardcoreBoseHubbard n t g).pauli iZ).zVec q +
            ((hardcoreBoseHubbard n t g).pauli iX).zVec q *
              ((hardcoreBoseHubbard n t g).pauli iZ).xVec q)) = 1 := by
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
        · simp [hardcoreBoseHubbard, iX, iZ, show 0 < n - 1 by omega,
            show ¬ 2 * (n - 1) + 1 < n - 1 by omega,
            show ¬ 2 * (n - 1) + 1 < 2 * (n - 1) by omega,
            show 2 * (n - 1) + 1 < 2 * (n - 1) + n by omega]
        · intro q _ hqne
          have hne1 : q.val ≠ 1 := fun h ↦ hqne (Fin.ext h)
          simp only [hardcoreBoseHubbard, iX, iZ, show 0 < n - 1 by omega,
            show ¬ 2 * (n - 1) + 1 < n - 1 by omega,
            show ¬ 2 * (n - 1) + 1 < 2 * (n - 1) by omega,
            show 2 * (n - 1) + 1 < 2 * (n - 1) + n by omega,
            ↓reduceIte, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
            PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, zero_mul, add_zero]
          have hsub : 2 * (n - 1) + 1 - 2 * (n - 1) = 1 := by omega
          rw [hsub]
          simp [hne1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [PauliOp.symplecticVec_apply] at hcomm
      rw [h1] at hcomm
      revert hcomm; decide
    have hnot_YZ : ¬ KCommute k ((hardcoreBoseHubbard n t g).pauli iY)
        ((hardcoreBoseHubbard n t g).pauli iZ) := by
      intro hK
      have hcomm :=
        (PauliOp.commute_iff_symplecticInner_eq_zero _ _).mp (commute_of_kCommute (by omega) hK)
      rw [PauliOp.symplecticInner_def] at hcomm
      have h1 : (∑ q : Fin n,
          (((hardcoreBoseHubbard n t g).pauli iY).xVec q *
              ((hardcoreBoseHubbard n t g).pauli iZ).zVec q +
            ((hardcoreBoseHubbard n t g).pauli iY).zVec q *
              ((hardcoreBoseHubbard n t g).pauli iZ).xVec q)) = 1 := by
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
        · simp [hardcoreBoseHubbard, iY, iZ,
            show ¬ (n - 1) + 1 < n - 1 by omega, show (n - 1) + 1 < 2 * (n - 1) by omega,
            show ¬ 2 * (n - 1) + 1 < n - 1 by omega,
            show ¬ 2 * (n - 1) + 1 < 2 * (n - 1) by omega,
            show 2 * (n - 1) + 1 < 2 * (n - 1) + n by omega,
            xVec_ofLocalFactors, zVec_ofLocalFactors]
        · intro q _ hqne
          have hne1 : q.val ≠ 1 := fun h ↦ hqne (Fin.ext h)
          simp only [hardcoreBoseHubbard, iY, iZ,
            show ¬ (n - 1) + 1 < n - 1 by omega, show (n - 1) + 1 < 2 * (n - 1) by omega,
            show ¬ 2 * (n - 1) + 1 < n - 1 by omega,
            show ¬ 2 * (n - 1) + 1 < 2 * (n - 1) by omega,
            show 2 * (n - 1) + 1 < 2 * (n - 1) + n by omega,
            ↓reduceIte, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, Pi.zero_apply, mul_zero,
            add_zero, xVec_ofLocalFactors]
          have hsub : 2 * (n - 1) + 1 - 2 * (n - 1) = 1 := by omega
          rw [hsub]
          simp [hne1]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [PauliOp.symplecticVec_apply] at hcomm
      rw [h1] at hcomm
      revert hcomm; decide
    have hmem : ∀ idx : Fin (hardcoreBoseHubbard n t g).numTerms, ∃ g ∈ G, idx ∈ g := by
      intro idx
      have hi : idx ∈ G.biUnion id := by rw [hcovG]; exact Finset.mem_univ idx
      exact Finset.mem_biUnion.mp hi
    obtain ⟨g₁, hg₁, hiX⟩ := hmem iX
    obtain ⟨g₂, hg₂, hiY⟩ := hmem iY
    obtain ⟨g₃, hg₃, hiZ⟩ := hmem iZ
    have hne12 : g₁ ≠ g₂ := fun h ↦ hnot_XY (hcommG g₁ hg₁ iX hiX iY (h ▸ hiY))
    have hne13 : g₁ ≠ g₃ := fun h ↦ hnot_XZ (hcommG g₁ hg₁ iX hiX iZ (h ▸ hiZ))
    have hne23 : g₂ ≠ g₃ := fun h ↦ hnot_YZ (hcommG g₂ hg₂ iY hiY iZ (h ▸ hiZ))
    have hsub : ({g₁, g₂, g₃} : Finset _) ⊆ G := by
      intro g hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> assumption
    calc 3 = ({g₁, g₂, g₃} : Finset _).card := by
          rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
      _ ≤ G.card := Finset.card_le_card hsub

/-- Consequently, for the 1D hardcore Bose-Hubbard Hamiltonian (`n ≥ 3`), the minimum-groups
threshold satisfies `kStarMinGroups = 1` identically and hence `O(1)` (`main.tex:454-458`). -/
theorem hardcoreBoseHubbard_kStarMinGroups_eq_one {n : ℕ} (hn : 3 ≤ n) (t g : ℝ) :
    kStarMinGroups (hardcoreBoseHubbard n t g) = 1 :=
  kStarMinGroups_eq_one_of_const (by omega) fun k hk _ ↦
    hardcoreBoseHubbard_minGroups_eq_three hn t g hk

theorem hardcoreBoseHubbard_kStarMinGroups_isBigO_one (t g : ℝ) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (kStarMinGroups (hardcoreBoseHubbard n t g) : ℝ)) (fun _ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  rw [hardcoreBoseHubbard_kStarMinGroups_eq_one hn t g, Nat.cast_one, one_mul]

end Section4Models

end Papers.arxiv_2312_11840

end
