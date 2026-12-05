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

public import Papers.arxiv_2312_11840.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Properties of $k$-Commutativity and Variable-Block $(k_1, \dots, k_m)$-Commutativity

This module formalizes Section 2 (`sec:k-commutativity`, `main.tex:212-289`) of DalFavero et al.,
*Measurement reduction for expectation values via fine-grained commutativity* (`arXiv:2312.11840`):

* Basic properties of $k$-commutativity (Definition 1, `main.tex:216-222`): qubit-wise ($k = 1$)
  and full ($k = n$) specializations, reflexivity, symmetry, non-transitivity, and implication to
  full commutativity.
* **Theorem 1** (`main.tex:226-234`): $[P, Q]_k = 0 \implies [P, Q]_{ck} = 0$, together with
  counterexamples for $k' < k$ and non-multiples $k' > k$.
* **Theorem 2** (`thm:largest-size`, `main.tex:239-259`): the largest size of a
  $(k_1, \dots, k_m)$-commuting set of $n$-qubit Pauli strings (pairwise distinct modulo phases)
  is $2^n$.
* **Corollary 1** (`main.tex:263-276`): for any maximum-size $(k_1, \dots, k_m)$-commuting set $S$,
  the phase closure $S'$ is a maximum-size commuting subgroup of $\mathcal{P}_n$ (size $2^{n+2}$),
  and each block restriction phase closure $S'_j$ is a maximum-size commuting subgroup of
  $\mathcal{P}_{k_j}$ (size $2^{k_j + 2}$).
* **Theorem 3** (`thm:number-k-commuting`, `main.tex:281-288`): exact general count
  $4^n / 2^{m_{\mathrm{nz}}(P)}$ where $m_{\mathrm{nz}}(P)$ is the number of blocks on which $P$
  acts nontrivially, the sharp repaired characterization ($4^n / 2^m$ iff $P$ acts nontrivially on
  every block), and a concrete counterexample ($P = X \otimes I$, $n = 2$, $k = (1, 1)$) showing
  that the unguarded literal statement fails whenever $P$ acts as identity on some block.
-/

public section

namespace Papers.arxiv_2312_11840

open InformationTheory.Coding

section BasicKCommutativity

/-- `$k$-commutativity` is reflexive. -/
theorem kCommute_refl {n : ℕ} (k : ℕ) (P : PauliOp (Fin n)) : KCommute k P P :=
  (kCommute_iff k P P).mpr fun _ ↦ Commute.refl _

/-- `$k$-commutativity` is symmetric. -/
theorem kCommute_symm {n : ℕ} {k : ℕ} {P Q : PauliOp (Fin n)} (h : KCommute k P Q) :
    KCommute k Q P :=
  (kCommute_iff k Q P).mpr fun i ↦ ((kCommute_iff k P Q).mp h i).symm

/-- `$k$-commutativity` depends only on the classes of `P` and `Q` modulo global phase factors. -/
theorem kCommute_congr_sameModPhase {n : ℕ} (k : ℕ) {P₁ P₂ Q₁ Q₂ : PauliOp (Fin n)}
    (hP : SameModPhase P₁ P₂) (hQ : SameModPhase Q₁ Q₂) :
    KCommute k P₁ Q₁ ↔ KCommute k P₂ Q₂ := by
  have hxP := xVec_eq_of_sameModPhase hP
  have hzP := zVec_eq_of_sameModPhase hP
  have hxQ := xVec_eq_of_sameModPhase hQ
  have hzQ := zVec_eq_of_sameModPhase hQ
  simp only [kCommute_iff, commute_restrictSlice_iff, hxP, hzP, hxQ, hzQ]

/-- For `0 < k`, `$k$-commutativity` only requires checking blocks `i < (n + k - 1) / k`. -/
theorem kCommute_iff_lt_ceil {n k : ℕ} (hk : 0 < k) (P Q : PauliOp (Fin n)) :
    KCommute k P Q ↔
      ∀ i < (n + k - 1) / k,
        Commute (restrictSlice (i * k) ((i + 1) * k) P)
          (restrictSlice (i * k) ((i + 1) * k) Q) := by
  rw [kCommute_iff]
  constructor
  · intro h i _; exact h i
  · intro h i
    by_cases hi : i < (n + k - 1) / k
    · exact h i hi
    · apply commute_restrictSlice_of_le_left
      have hge : (n + k - 1) / k ≤ i := le_of_not_gt hi
      have hmul : ((n + k - 1) / k) * k ≤ i * k := Nat.mul_le_mul_right k hge
      have hceil : n ≤ ((n + k - 1) / k) * k := by
        have hdiv := Nat.div_add_mod (n + k - 1) k
        have hmod := Nat.mod_lt (n + k - 1) hk
        rw [Nat.mul_comm] at hdiv
        omega
      exact le_trans hceil hmul

/-- When `k ∣ n` and `0 < k`, `$k$-commutativity` checks blocks `i = 0, ..., n / k - 1`, matching
Definition 1 (`main.tex:217`) verbatim. -/
theorem kCommute_iff_lt_div_of_dvd {n k : ℕ} (hk : 0 < k) (hdvd : k ∣ n)
    (P Q : PauliOp (Fin n)) :
    KCommute k P Q ↔
      ∀ i < n / k,
        Commute (restrictSlice (i * k) ((i + 1) * k) P)
          (restrictSlice (i * k) ((i + 1) * k) Q) := by
  rw [kCommute_iff_lt_ceil hk]
  rcases hdvd with ⟨q, rfl⟩
  have hq : (k * q + k - 1) / k = k * q / k := by
    rw [Nat.mul_div_cancel_left q hk]
    have h1 : k * q + k - 1 = (k - 1) + k * q := by omega
    rw [h1, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hq]

/-- `$1$-commutativity` coincides with qubit-wise commutativity (`main.tex:203,222`). -/
theorem kCommute_one_iff {n : ℕ} (P Q : PauliOp (Fin n)) :
    KCommute 1 P Q ↔ ∀ q : Fin n, P.xVec q * Q.zVec q + P.zVec q * Q.xVec q = 0 := by
  rw [kCommute_iff]
  constructor
  · intro h q
    have hq := (commute_restrictSlice_iff (q.1 * 1) ((q.1 + 1) * 1) P Q).mp (h q.1)
    have hfilt : Finset.univ.filter (fun r : Fin n ↦ q.1 * 1 ≤ r.1 ∧ r.1 < (q.1 + 1) * 1) =
        {q} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton] at hq
    exact hq
  · intro h i
    rw [commute_restrictSlice_iff]
    refine Finset.sum_eq_zero fun q _ ↦ h q

/-- `$n$-commutativity` on `n` qubits coincides with full commutativity (`main.tex:205,222`). -/
theorem kCommute_self_iff {n : ℕ} (P Q : PauliOp (Fin n)) :
    KCommute n P Q ↔ Commute P Q := by
  rw [kCommute_iff]
  constructor
  · intro h
    have h0 := h 0
    rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0
    exact (commute_restrictSlice_zero_of_le le_rfl P Q).mp h0
  · intro h i
    rcases i with _ | i
    · rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      exact (commute_restrictSlice_zero_of_le le_rfl P Q).mpr h
    · apply commute_restrictSlice_of_le_left
      exact Nat.le_mul_of_pos_left n (Nat.succ_pos i)

/-- **Theorem 1 (`main.tex:226-228`)**: If `[P, Q]_k = 0`, then `[P, Q]_{c * k} = 0` for every
`c : ℕ`. -/
theorem kCommute_mul {n : ℕ} {k : ℕ} (c : ℕ) {P Q : PauliOp (Fin n)} (h : KCommute k P Q) :
    KCommute (c * k) P Q := by
  rw [kCommute_iff] at h ⊢
  intro i
  have haux : ∀ m : ℕ, ∀ start : ℕ,
      Commute (restrictSlice (start * k) ((start + m) * k) P)
        (restrictSlice (start * k) ((start + m) * k) Q) := by
    intro m
    induction m with
    | zero =>
      intro start
      rw [add_zero, commute_restrictSlice_iff]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      omega
    | succ m ih =>
      intro start
      have h1 := ih start
      have h2 := h (start + m)
      have hle1 : start * k ≤ (start + m) * k := Nat.mul_le_mul_right k (Nat.le_add_right _ _)
      have hle2 : (start + m) * k ≤ (start + (m + 1)) * k :=
        Nat.mul_le_mul_right k (by omega)
      have heq : start + m + 1 = start + (m + 1) := by omega
      rw [heq] at h2
      exact commute_restrictSlice_split hle1 hle2 h1 h2
  have h1 : i * (c * k) = (i * c) * k := by ring
  have h2 : (i + 1) * (c * k) = (i * c + c) * k := by ring
  rw [h1, h2]
  exact haux c (i * c)

/-- For `0 < k`, `$k$-commutativity` implies full commutativity (`main.tex:234`). -/
theorem commute_of_kCommute {n k : ℕ} (hk : 0 < k) {P Q : PauliOp (Fin n)}
    (h : KCommute k P Q) : Commute P Q := by
  have hmul := (kCommute_iff (n * k) P Q).mp (kCommute_mul n h)
  have h0 := hmul 0
  rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0
  have hle : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  exact (commute_restrictSlice_zero_of_le hle P Q).mp h0

/-- Uniform block sizes `fun _ : Fin m ↦ k` with `m * k = n` recover `$k$-commutativity`. -/
theorem blockTupleCommute_const_iff {m k n : ℕ} (hk : 0 < k) (hmk : m * k = n)
    (P Q : PauliOp (Fin n)) :
    BlockTupleCommute (fun _ : Fin m ↦ k) P Q ↔ KCommute k P Q := by
  have hdvd : k ∣ n := ⟨m, by rw [Nat.mul_comm, hmk]⟩
  rw [blockTupleCommute_iff, kCommute_iff_lt_div_of_dvd hk hdvd]
  have hdiv : n / k = m := by rw [← hmk, Nat.mul_div_cancel m hk]
  rw [hdiv]
  have hend : ∀ j : Fin m, blockEnd (fun _ : Fin m ↦ k) j = (j.1 + 1) * k := by
    intro j
    rw [blockEnd_eq_sum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun l : Fin m ↦ l ≤ j)).card = j.1 + 1 := by
      have hbi : (Finset.univ.filter (fun l : Fin m ↦ l ≤ j)).card =
          (Finset.range (j.1 + 1)).card := by
        refine Finset.card_bij (fun l _ ↦ l.1) ?_ ?_ ?_
        · intro l hl
          rw [Finset.mem_range]
          have hle : l.1 ≤ j.1 := (Finset.mem_filter.mp hl).2
          omega
        · intro l₁ _ l₂ _ heq; exact Fin.ext heq
        · intro a ha
          rw [Finset.mem_range] at ha
          refine ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          change a ≤ j.1; omega
      rw [hbi, Finset.card_range]
    exact hcard
  have hstart : ∀ j : Fin m, blockStart (fun _ : Fin m ↦ k) j = j.1 * k := by
    intro j
    rw [blockStart_eq_sub, hend j]
    have : (j.1 + 1) * k = j.1 * k + k := by ring
    omega
  constructor
  · intro h i hi
    have hj := h ⟨i, hi⟩
    rwa [hstart ⟨i, hi⟩, hend ⟨i, hi⟩] at hj
  · intro h j
    rw [hstart j, hend j]
    exact h j.1 j.2

/-- Example from `main.tex:205`: `XXYY` and `ZZXX` `2`-commute on `4` qubits. -/
theorem example_XXYY_ZZXX_twoCommute :
    let P : PauliOp (Fin 4) := PauliOp.ofLocalFactors 0 ![(1, 0), (1, 0), (1, 1), (1, 1)]
    let Q : PauliOp (Fin 4) := PauliOp.ofLocalFactors 0 ![(0, 1), (0, 1), (1, 0), (1, 0)]
    KCommute 2 P Q := by
  intro P Q
  rw [kCommute_iff_lt_div_of_dvd (by decide) (by decide)]
  intro i hi
  rw [commute_restrictSlice_iff]
  have hi2 : i = 0 ∨ i = 1 := by omega
  rcases hi2 with rfl | rfl <;>
    · simp only [P, Q, xVec_ofLocalFactors, zVec_ofLocalFactors]
      decide

/-- Counterexample showing `$k$-commutativity` is not transitive (`main.tex:222`): on `2` qubits,
`X ⊗ I` and `I ⊗ X` `1`-commute, `I ⊗ X` and `Z ⊗ I` `1`-commute, yet `X ⊗ I` and `Z ⊗ I` do
not `1`-commute. -/
theorem not_transitive_kCommute :
    ∃ P Q R : PauliOp (Fin 2), KCommute 1 P Q ∧ KCommute 1 Q R ∧ ¬ KCommute 1 P R := by
  refine ⟨PauliOp.pauliX ![1, 0], PauliOp.pauliX ![0, 1], PauliOp.pauliZ ![1, 0], ?_, ?_, ?_⟩
  · rw [kCommute_one_iff]; intro q; fin_cases q <;> simp
  · rw [kCommute_one_iff]; intro q; fin_cases q <;> simp
  · rw [kCommute_one_iff]; intro h
    have h0 := h 0
    simp at h0

/-- Counterexamples to the converse and non-multiple extensions of Theorem 1 (`main.tex:234`):
(i) `XX` and `ZZ` `2`-commute on `2` qubits without `1`-commuting (`k' = 1 < 2`);
(ii) `XXZZ` and `ZZXX` `2`-commute on `4` qubits without `3`-commuting (`k' = 3 > 2`, `2 ∤ 3`). -/
theorem kCommute_converse_and_nonmultiple_counterexamples :
    (∃ P Q : PauliOp (Fin 2), KCommute 2 P Q ∧ ¬ KCommute 1 P Q) ∧
    (∃ P Q : PauliOp (Fin 4), KCommute 2 P Q ∧ ¬ KCommute 3 P Q) := by
  constructor
  · refine ⟨PauliOp.pauliX ![1, 1], PauliOp.pauliZ ![1, 1], ?_, ?_⟩
    · rw [kCommute_self_iff, PauliOp.commute_iff_symplecticInner_eq_zero,
        PauliOp.symplecticInner_def]
      simp only [PauliOp.symplecticVec_apply, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX,
        Pi.zero_apply, PauliOp.xVec_pauliZ, PauliOp.zVec_pauliZ, mul_zero, add_zero,
        Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, mul_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      decide
    · rw [kCommute_one_iff]; intro h
      have h0 := h 0
      simp at h0
  · refine ⟨PauliOp.ofLocalFactors 0 ![(1, 0), (1, 0), (0, 1), (0, 1)],
      PauliOp.ofLocalFactors 0 ![(0, 1), (0, 1), (1, 0), (1, 0)], ?_, ?_⟩
    · rw [kCommute_iff_lt_div_of_dvd (by decide) (by decide)]
      intro i hi
      rw [commute_restrictSlice_iff]
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl <;>
        · simp only [xVec_ofLocalFactors, zVec_ofLocalFactors]
          decide
    · intro h
      have h0 := (commute_restrictSlice_iff 0 3 _ _).mp ((kCommute_iff 3 _ _).mp h 0)
      simp only [xVec_ofLocalFactors, zVec_ofLocalFactors] at h0
      revert h0; decide

end BasicKCommutativity

section SymplecticLinearAlgebra

variable {ι : Type*}

/-- The binary symplectic vector space `ι → ZMod 2 × ZMod 2` has `ZMod 2`-dimension
`2 * Fintype.card ι`. -/
theorem finrank_symplecticSpace [Fintype ι] :
    Module.finrank (ZMod 2) (ι → ZMod 2 × ZMod 2) = 2 * Fintype.card ι := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Module.finrank_prod, Module.finrank_self]
  omega

/-- Any `ZMod 2`-subspace `W` of `ι → ZMod 2 × ZMod 2` has cardinality `2 ^ finrank W`. -/
theorem natCard_submodule_symplectic [Finite ι]
    (W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :
    Nat.card W = 2 ^ Module.finrank (ZMod 2) W := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_congr (Module.finBasis (ZMod 2) W).equivFun.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Any isotropic subspace `W ≤ W⊥` of the binary symplectic space has dimension at most
`Fintype.card ι`. -/
theorem finrank_le_card_of_isotropic [Fintype ι] {W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)}
    (hiso : W ≤ PauliOp.symplecticBilin.orthogonal W) :
    Module.finrank (ZMod 2) W ≤ Fintype.card ι := by
  have hle := Submodule.finrank_mono hiso
  rw [PauliOp.symplecticBilin.finrank_orthogonal PauliOp.nondegenerate_symplecticBilin,
    finrank_symplecticSpace] at hle
  omega

/-- The `ZMod 2`-span of the symplectic vectors of a pairwise commuting set of Paulis is
isotropic. -/
theorem span_symplecticVec_le_orthogonal [Fintype ι] (S : Set (PauliOp ι))
    (hcomm : ∀ P ∈ S, ∀ Q ∈ S, Commute P Q) :
    Submodule.span (ZMod 2) (PauliOp.symplecticVec '' S) ≤
      PauliOp.symplecticBilin.orthogonal
        (Submodule.span (ZMod 2) (PauliOp.symplecticVec '' S)) := by
  rw [Submodule.span_le]
  rintro _ ⟨Q, hQ, rfl⟩
  change Q.symplecticVec ∈ PauliOp.symplecticBilin.orthogonal _
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro u hu
  refine Submodule.span_induction (p := fun x _ ↦ PauliOp.symplecticBilin x Q.symplecticVec = 0)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨P, hP, rfl⟩
    rw [PauliOp.symplecticBilin_apply, ← PauliOp.commute_iff_symplecticInner_eq_zero]
    exact hcomm P hP Q hQ
  · simp
  · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  · intro c x _ hx; rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- Cardinality of a finite subspace `W` of `ι → ZMod 2 × ZMod 2` as a filtered `Finset`. -/
theorem card_filter_submodule_symplectic [Fintype ι] [DecidableEq ι]
    (W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter (fun v : ι → ZMod 2 × ZMod 2 ↦ v ∈ W)).card =
      2 ^ Module.finrank (ZMod 2) W := by
  have h1 : (Finset.univ.filter (fun v : ι → ZMod 2 × ZMod 2 ↦ v ∈ W)).card =
      Fintype.card W := by
    rw [Fintype.card_subtype]
  rw [h1, ← Nat.card_eq_fintype_card, natCard_submodule_symplectic]

/-- **Sarkar–van den Berg [Theorem 1]**: any pairwise commuting finite set of `ι`-qubit Paulis
with no two equal modulo phase has cardinality at most `2 ^ Fintype.card ι`. -/
theorem card_le_two_pow_of_commuting [Fintype ι] (S : Finset (PauliOp ι))
    (hinj : Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp ι)))
    (hcomm : ∀ P ∈ S, ∀ Q ∈ S, Commute P Q) :
    S.card ≤ 2 ^ Fintype.card ι := by
  classical
  let W := Submodule.span (ZMod 2) (PauliOp.symplecticVec '' (S : Set (PauliOp ι)))
  let Wfin := Finset.univ.filter (fun v : ι → ZMod 2 × ZMod 2 ↦ v ∈ W)
  have hsub : S.image PauliOp.symplecticVec ⊆ Wfin := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
    exact Submodule.subset_span ⟨P, hP, rfl⟩
  have hdim : Module.finrank (ZMod 2) W ≤ Fintype.card ι :=
    finrank_le_card_of_isotropic (span_symplecticVec_le_orthogonal _ hcomm)
  calc S.card = (S.image PauliOp.symplecticVec).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Wfin.card := Finset.card_le_card hsub
    _ = 2 ^ Module.finrank (ZMod 2) W := card_filter_submodule_symplectic W
    _ ≤ 2 ^ Fintype.card ι := Nat.pow_le_pow_right (by decide) hdim

/-- Any commuting subgroup `H` of `PauliOp ι` has cardinality at most `2 ^ (Fintype.card ι + 2)`. -/
theorem natCard_commuting_subgroup_le [Fintype ι] (H : Subgroup (PauliOp ι))
    (hcomm : ∀ P ∈ H, ∀ Q ∈ H, Commute P Q) :
    Nat.card H ≤ 2 ^ (Fintype.card ι + 2) := by
  classical
  let W := Submodule.span (ZMod 2) (PauliOp.symplecticVec '' (H : Set (PauliOp ι)))
  have hdim : Module.finrank (ZMod 2) W ≤ Fintype.card ι :=
    finrank_le_card_of_isotropic (span_symplecticVec_le_orthogonal _ hcomm)
  let f : H → ZMod 4 × W := fun P ↦
    (P.1.phase, ⟨P.1.symplecticVec, Submodule.subset_span ⟨P.1, P.2, rfl⟩⟩)
  have hfinj : Function.Injective f := by
    intro P Q hPQ
    have hph : P.1.phase = Q.1.phase := congrArg Prod.fst hPQ
    have hvec : P.1.symplecticVec = Q.1.symplecticVec :=
      congrArg (fun x ↦ x.2.1) hPQ
    exact Subtype.ext (PauliOp.ext hph
      (xVec_eq_of_symplecticVec_eq hvec) (zVec_eq_of_symplecticVec_eq hvec))
  have hle : Nat.card H ≤ Nat.card (ZMod 4 × W) :=
    Nat.card_le_card_of_injective f hfinj
  rw [Nat.card_prod, Nat.card_zmod, natCard_submodule_symplectic] at hle
  calc Nat.card H ≤ 4 * 2 ^ Module.finrank (ZMod 2) W := hle
    _ ≤ 4 * 2 ^ Fintype.card ι := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hdim)
    _ = 2 ^ (Fintype.card ι + 2) := by rw [pow_add]; ring

/-- Phase closure `S' = { ±P, ±iP : P ∈ S }` of a finite set `S` of Pauli operators. -/
def phaseClosure [Fintype ι] (S : Finset (PauliOp ι)) : Set (PauliOp ι) :=
  {P | ∃ α : ZMod 4, ∃ Q ∈ S, P = phaseShift α * Q}

/-- If a pairwise commuting set `S : Finset (PauliOp ι)` has size `2 ^ Fintype.card ι` with no two
elements equal modulo phase, then its symplectic vectors form a maximal isotropic subspace of size
`2 ^ Fintype.card ι`, and its phase closure `phaseClosure S` is a commuting subgroup of `PauliOp ι`
of maximum possible cardinality `2 ^ (Fintype.card ι + 2)`. -/
theorem exists_max_commuting_subgroup_of_card_eq_two_pow [Fintype ι]
    (S : Finset (PauliOp ι))
    (hinj : Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp ι)))
    (hcomm : ∀ P ∈ S, ∀ Q ∈ S, Commute P Q)
    (hcard : S.card = 2 ^ Fintype.card ι) :
    ∃ H : Subgroup (PauliOp ι),
      (H : Set (PauliOp ι)) = phaseClosure S ∧
      (∀ P ∈ H, ∀ Q ∈ H, Commute P Q) ∧
      Nat.card H = 2 ^ (Fintype.card ι + 2) ∧
      (∀ K : Subgroup (PauliOp ι), (∀ P ∈ K, ∀ Q ∈ K, Commute P Q) → Nat.card K ≤ Nat.card H) := by
  classical
  let W := Submodule.span (ZMod 2) (PauliOp.symplecticVec '' (S : Set (PauliOp ι)))
  let Wfin := Finset.univ.filter (fun v : ι → ZMod 2 × ZMod 2 ↦ v ∈ W)
  have hsub : S.image PauliOp.symplecticVec ⊆ Wfin := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hv
    exact Submodule.subset_span ⟨P, hP, rfl⟩
  have hdim_le : Module.finrank (ZMod 2) W ≤ Fintype.card ι :=
    finrank_le_card_of_isotropic (span_symplecticVec_le_orthogonal _ hcomm)
  have hWcard : Wfin.card = 2 ^ Module.finrank (ZMod 2) W := card_filter_submodule_symplectic W
  have himg_card : (S.image PauliOp.symplecticVec).card = 2 ^ Fintype.card ι := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have hWle : Wfin.card ≤ (S.image PauliOp.symplecticVec).card := by
    rw [hWcard, himg_card]
    exact Nat.pow_le_pow_right (by decide) hdim_le
  have himg_eq : S.image PauliOp.symplecticVec = Wfin := Finset.eq_of_subset_of_card_le hsub hWle
  have hmem_iff : ∀ v : ι → ZMod 2 × ZMod 2, v ∈ W ↔ ∃ Q ∈ S, Q.symplecticVec = v := by
    intro v
    have hv : v ∈ S.image PauliOp.symplecticVec ↔ v ∈ Wfin := by rw [himg_eq]
    simpa [Wfin] using hv.symm
  have hmem_closure : ∀ P : PauliOp ι, P ∈ phaseClosure S ↔ P.symplecticVec ∈ W := by
    intro P
    rw [hmem_iff]
    constructor
    · rintro ⟨α, Q, hQ, rfl⟩
      exact ⟨Q, hQ, by rw [PauliOp.symplecticVec_mul, symplecticVec_phaseShift, zero_add]⟩
    · rintro ⟨Q, hQ, hPQ⟩
      obtain ⟨α, hα⟩ := (sameModPhase_iff_exists_phase P Q).mp
        ((sameModPhase_iff P Q).mpr hPQ.symm)
      exact ⟨α, Q, hQ, hα⟩
  let H : Subgroup (PauliOp ι) :=
    { carrier := phaseClosure S
      one_mem' := by rw [hmem_closure, PauliOp.symplecticVec_one]; exact W.zero_mem
      mul_mem' := fun {P Q} hP hQ ↦ by
        rw [hmem_closure] at hP hQ ⊢
        rw [PauliOp.symplecticVec_mul]
        exact W.add_mem hP hQ
      inv_mem' := fun {P} hP ↦ by
        rw [hmem_closure] at hP ⊢
        rwa [PauliOp.symplecticVec_inv] }
  have hHcomm : ∀ P ∈ H, ∀ Q ∈ H, Commute P Q := by
    intro P hP Q hQ
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, ← PauliOp.symplecticBilin_apply]
    have hPW : P.symplecticVec ∈ W := (hmem_closure P).mp hP
    have hQW : Q.symplecticVec ∈ W := (hmem_closure Q).mp hQ
    exact span_symplecticVec_le_orthogonal (S : Set (PauliOp ι)) hcomm hQW P.symplecticVec hPW
  have hHcard : Nat.card H = 2 ^ (Fintype.card ι + 2) := by
    let e : ZMod 4 × S ≃ H :=
      { toFun := fun p ↦ ⟨phaseShift p.1 * p.2.1, ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
        invFun := fun P ↦
          let hQ := (hmem_iff P.1.symplecticVec).mp ((hmem_closure P.1).mp P.2)
          let Q := hQ.choose
          (P.1.phase - Q.phase, ⟨Q, hQ.choose_spec.1⟩)
        left_inv := by
          rintro ⟨α, ⟨Q, hQ⟩⟩
          set hwit := (hmem_iff (phaseShift α * Q).symplecticVec).mp
            ((hmem_closure (phaseShift α * Q)).mp ⟨α, Q, hQ, rfl⟩)
          have hspec := hwit.choose_spec
          have hQeq : hwit.choose = Q := by
            apply hinj hspec.1 hQ
            rw [hspec.2, PauliOp.symplecticVec_mul, symplecticVec_phaseShift, zero_add]
          apply Prod.ext
          · change (phaseShift α * Q).phase - hwit.choose.phase = α
            rw [hQeq, phaseShift_mul]
            exact add_sub_cancel_right α Q.phase
          · exact Subtype.ext hQeq
        right_inv := by
          rintro ⟨P, hP⟩
          set hwit := (hmem_iff P.symplecticVec).mp ((hmem_closure P).mp hP)
          have hspec := hwit.choose_spec
          apply Subtype.ext
          change phaseShift (P.phase - hwit.choose.phase) * hwit.choose = P
          ext q
          · simp [sub_add_cancel]
          · simp only [PauliOp.xVec_mul, xVec_phaseShift, Pi.add_apply, Pi.zero_apply, zero_add]
            exact congrFun (xVec_eq_of_symplecticVec_eq hspec.2) q
          · simp only [PauliOp.zVec_mul, zVec_phaseShift, Pi.add_apply, Pi.zero_apply, zero_add]
            exact congrFun (zVec_eq_of_symplecticVec_eq hspec.2) q }
    rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_coe, hcard, pow_add]
    ring
  refine ⟨H, rfl, hHcomm, hHcard, fun K hK ↦ ?_⟩
  rw [hHcard]
  exact natCard_commuting_subgroup_le K hK

end SymplecticLinearAlgebra

section Theorem2AndCorollary1

/-- **Theorem 2 (`thm:largest-size`, `main.tex:239-242`, upper bound)**:
Any set of pairwise `(k_1, ..., k_m)`-commuting `n`-qubit Pauli strings with no two equal modulo
phase factors has cardinality at most `2 ^ n`. -/
theorem card_le_two_pow_of_blockTupleCommute {m n : ℕ} {ks : Fin m → ℕ} (hsum : ∑ j, ks j = n)
    (S : Finset (PauliOp (Fin n)))
    (hinj : Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp (Fin n))))
    (hcomm : ∀ P ∈ S, ∀ Q ∈ S, BlockTupleCommute ks P Q) :
    S.card ≤ 2 ^ n := by
  have hglobal : ∀ P ∈ S, ∀ Q ∈ S, Commute P Q :=
    fun P hP Q hQ ↦ commute_of_blockTupleCommute hsum (hcomm P hP Q hQ)
  simpa using card_le_two_pow_of_commuting S hinj hglobal

/-- **Theorem 2 (`thm:largest-size`, `main.tex:239-242`, attainment)**:
There exists a set of `2 ^ n` pairwise `(k_1, ..., k_m)`-commuting `n`-qubit Pauli strings with no
two equal modulo phase factors (e.g., all pure `Z`-type Pauli strings). -/
theorem exists_blockTupleCommute_card_eq_two_pow {m n : ℕ} (ks : Fin m → ℕ) :
    ∃ S : Finset (PauliOp (Fin n)),
      Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp (Fin n))) ∧
      (∀ P ∈ S, ∀ Q ∈ S, BlockTupleCommute ks P Q) ∧
      S.card = 2 ^ n := by
  classical
  let S : Finset (PauliOp (Fin n)) := Finset.univ.image PauliOp.pauliZ
  have hinjZ : Function.Injective (PauliOp.pauliZ (ι := Fin n)) := fun z₁ z₂ h ↦ by
    simpa using congrArg PauliOp.zVec h
  refine ⟨S, ?_, ?_, ?_⟩
  · intro P hP Q hQ hPQ
    obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp hQ
    have hz := zVec_eq_of_symplecticVec_eq hPQ
    simp only [PauliOp.zVec_pauliZ] at hz
    rw [hz]
  · intro P hP Q hQ
    rw [blockTupleCommute_iff]
    intro j
    obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [commute_restrictSlice_iff]
    simp
  · rw [Finset.card_image_of_injective _ hinjZ, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]

/-- **Theorem 2 (`thm:largest-size`, `main.tex:239-242`)**:
The largest possible size of a `(k_1, ..., k_m)`-commuting set of `n`-qubit Pauli strings (no two
equal modulo phase factors) is `2 ^ n`. -/
theorem largest_size_blockTupleCommute {m n : ℕ} (ks : Fin m → ℕ) (hsum : ∑ j, ks j = n) :
    IsGreatest
      {N : ℕ | ∃ S : Finset (PauliOp (Fin n)),
        Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp (Fin n))) ∧
        (∀ P ∈ S, ∀ Q ∈ S, BlockTupleCommute ks P Q) ∧
        S.card = N}
      (2 ^ n) := by
  refine ⟨exists_blockTupleCommute_card_eq_two_pow ks, ?_⟩
  rintro N ⟨S, hinj, hcomm, rfl⟩
  exact card_le_two_pow_of_blockTupleCommute hsum S hinj hcomm

/-- Key structural lemma from the proof of Theorem 2 (`main.tex:252-258`) and Corollary 1:
if `S` is a maximum-size (`2 ^ n`) `(k_1, ..., k_m)`-commuting set of `n`-qubit Pauli strings
(pairwise distinct mod phase), then for every block `j : Fin m`, the restriction
`S_j = { P_{a_j : b_j} : P ∈ S }` has cardinality `2 ^ (ks j)` (and its elements are pairwise
distinct modulo phase factors). -/
theorem card_blockRestrict_image_eq_two_pow {m n : ℕ} {ks : Fin m → ℕ} (hsum : ∑ j, ks j = n)
    (S : Finset (PauliOp (Fin n)))
    (hinj : Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp (Fin n))))
    (hcomm : ∀ P ∈ S, ∀ Q ∈ S, BlockTupleCommute ks P Q)
    (hcard : S.card = 2 ^ n) (j : Fin m) :
    (S.image (blockRestrict ks j)).card = 2 ^ ks j := by
  classical
  let Sj : ∀ l : Fin m, Finset (PauliOp (Fin (ks l))) := fun l ↦ S.image (blockRestrict ks l)
  have hSj_inj : ∀ l : Fin m,
      Set.InjOn PauliOp.symplecticVec (Sj l : Set (PauliOp (Fin (ks l)))) := by
    intro l A hA B hB hAB
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hB
    exact blockRestrict_eq_of_symplecticVec_eq ks l hAB
  have hSj_comm : ∀ l : Fin m, ∀ A ∈ Sj l, ∀ B ∈ Sj l, Commute A B := by
    intro l A hA B hB
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hB
    exact (blockTupleCommute_iff_blockRestrict ks P Q).mp (hcomm P hP Q hQ) l
  have hSj_le : ∀ l : Fin m, (Sj l).card ≤ 2 ^ ks l := fun l ↦ by
    simpa using card_le_two_pow_of_commuting (Sj l) (hSj_inj l) (hSj_comm l)
  let φ : S → (∀ l : Fin m, Sj l) := fun P l ↦
    ⟨blockRestrict ks l P.1, Finset.mem_image_of_mem _ P.2⟩
  have hφ_inj : Function.Injective φ := by
    intro P Q hPQ
    apply Subtype.ext
    apply hinj P.2 Q.2
    funext q
    let p := (blockEquiv ks hsum).symm q
    have hq := congrFun (congrArg (fun f ↦ (f p.1).1.symplecticVec) hPQ) p.2
    have hidx : blockStart ks p.1 + p.2.1 = q.1 := by
      have := (blockEquiv ks hsum).apply_symm_apply q
      rw [← blockEquiv_apply_val ks hsum]
      exact congrArg Fin.val this
    simp only [φ, symplecticVec_blockRestrict] at hq
    have hlt : blockStart ks p.1 + p.2.1 < n := hidx.symm ▸ q.2
    simp only [hlt, ↓reduceDIte] at hq
    have hfin : (⟨blockStart ks p.1 + p.2.1, hlt⟩ : Fin n) = q := Fin.ext hidx
    rwa [hfin] at hq
  have hprod_ge : 2 ^ n ≤ ∏ l : Fin m, (Sj l).card := by
    have hle := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_coe, Fintype.card_pi, hcard] at hle
    exact hle
  have hpow_sum : (∏ l : Fin m, 2 ^ ks l) = 2 ^ n := by
    rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hprod_le : (∏ l : Fin m, (Sj l).card) ≤ ∏ l : Fin m, 2 ^ ks l :=
    Finset.prod_le_prod fun l _ ↦ hSj_le l
  by_contra hne
  have hlt : (Sj j).card < 2 ^ ks j := lt_of_le_of_ne (hSj_le j) hne
  have hpos_rest : 0 < ∏ l ∈ Finset.univ.erase j, 2 ^ ks l :=
    Finset.prod_pos fun _ _ ↦ pow_pos (by decide) _
  have hstrict : (∏ l : Fin m, (Sj l).card) < ∏ l : Fin m, 2 ^ ks l := by
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (Sj l).card) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun l ↦ 2 ^ ks l) (Finset.mem_univ j)]
    have hrest : (∏ l ∈ Finset.univ.erase j, (Sj l).card) ≤
        ∏ l ∈ Finset.univ.erase j, 2 ^ ks l :=
      Finset.prod_le_prod fun l _ ↦ hSj_le l
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hrest) (Nat.mul_lt_mul_of_pos_right hlt hpos_rest)
  omega

/-- **Corollary 1 (i) (`main.tex:263-267`)**:
If `S` is a maximum-size (`2 ^ n`) `(k_1, ..., k_m)`-commuting set of `n`-qubit Pauli strings
(no two equal modulo phases), then `S' = { ±P, ±iP : P ∈ S }` is a commuting subgroup of maximum
possible size `2 ^ (n + 2)` of the `n`-qubit Pauli group. -/
theorem corollary_1_global {m n : ℕ} {ks : Fin m → ℕ} (hsum : ∑ j, ks j = n)
    (S : Finset (PauliOp (Fin n)))
    (hinj : Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp (Fin n))))
    (hcomm : ∀ P ∈ S, ∀ Q ∈ S, BlockTupleCommute ks P Q)
    (hcard : S.card = 2 ^ n) :
    ∃ H : Subgroup (PauliOp (Fin n)),
      (H : Set (PauliOp (Fin n))) = phaseClosure S ∧
      (∀ P ∈ H, ∀ Q ∈ H, Commute P Q) ∧
      Nat.card H = 2 ^ (n + 2) ∧
      (∀ K : Subgroup (PauliOp (Fin n)),
        (∀ P ∈ K, ∀ Q ∈ K, Commute P Q) → Nat.card K ≤ Nat.card H) := by
  have hglobal : ∀ P ∈ S, ∀ Q ∈ S, Commute P Q :=
    fun P hP Q hQ ↦ commute_of_blockTupleCommute hsum (hcomm P hP Q hQ)
  simpa using exists_max_commuting_subgroup_of_card_eq_two_pow S hinj hglobal (by simpa using hcard)

/-- **Corollary 1 (ii) (`main.tex:263-270`)**:
Under the hypotheses of Corollary 1, for every block `j : Fin m`, the phase closure
`S'_j = { ±P, ±iP : P ∈ S_j }` of the block restriction `S_j = { P_{a_j:b_j} : P ∈ S }` is a
commuting subgroup of maximum possible size `2 ^ (ks j + 2)` of the `ks j`-qubit Pauli group. -/
theorem corollary_1_block {m n : ℕ} {ks : Fin m → ℕ} (hsum : ∑ j, ks j = n)
    (S : Finset (PauliOp (Fin n)))
    (hinj : Set.InjOn PauliOp.symplecticVec (S : Set (PauliOp (Fin n))))
    (hcomm : ∀ P ∈ S, ∀ Q ∈ S, BlockTupleCommute ks P Q)
    (hcard : S.card = 2 ^ n) (j : Fin m) :
    ∃ H : Subgroup (PauliOp (Fin (ks j))),
      (H : Set (PauliOp (Fin (ks j)))) = phaseClosure (S.image (blockRestrict ks j)) ∧
      (∀ P ∈ H, ∀ Q ∈ H, Commute P Q) ∧
      Nat.card H = 2 ^ (ks j + 2) ∧
      (∀ K : Subgroup (PauliOp (Fin (ks j))),
        (∀ P ∈ K, ∀ Q ∈ K, Commute P Q) → Nat.card K ≤ Nat.card H) := by
  have hSj_inj : Set.InjOn PauliOp.symplecticVec
      ((S.image (blockRestrict ks j) : Finset (PauliOp (Fin (ks j)))) :
        Set (PauliOp (Fin (ks j)))) := by
    intro A hA B hB hAB
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hB
    exact blockRestrict_eq_of_symplecticVec_eq ks j hAB
  have hSj_comm : ∀ A ∈ S.image (blockRestrict ks j),
      ∀ B ∈ S.image (blockRestrict ks j), Commute A B := by
    intro A hA B hB
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hB
    exact (blockTupleCommute_iff_blockRestrict ks P Q).mp (hcomm P hP Q hQ) j
  have hSj_card := card_blockRestrict_image_eq_two_pow hsum S hinj hcomm hcard j
  simpa using exists_max_commuting_subgroup_of_card_eq_two_pow
    (S.image (blockRestrict ks j)) hSj_inj hSj_comm (by simpa using hSj_card)

end Theorem2AndCorollary1

section Theorem3CountAndRepair

/-- Number of `t`-qubit Pauli strings (modulo phase factors) commuting with a fixed `t`-qubit
symplectic vector `u`: `4 ^ t` if `u = 0` (identity), and `4 ^ t / 2` if `u ≠ 0`
(Sarkar–van den Berg [Lemma 3]). -/
theorem card_symplecticInner_eq_zero (t : ℕ) (u : Fin t → ZMod 2 × ZMod 2) :
    Nat.card {v : Fin t → ZMod 2 × ZMod 2 // PauliOp.symplecticInner u v = 0} =
      if u = 0 then 4 ^ t else 4 ^ t / 2 := by
  classical
  let L : (Fin t → ZMod 2 × ZMod 2) →ₗ[ZMod 2] ZMod 2 := PauliOp.symplecticBilin u
  have heqv : {v : Fin t → ZMod 2 × ZMod 2 // PauliOp.symplecticInner u v = 0} ≃
      LinearMap.ker L :=
    Equiv.subtypeEquivRight fun v ↦ by
      simp [L, LinearMap.mem_ker]
  rw [Nat.card_congr heqv, natCard_submodule_symplectic]
  by_cases hu : u = 0
  · subst hu
    have hker : LinearMap.ker L = ⊤ := by
      ext v; simp [L]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hker, finrank_top,
      finrank_symplecticSpace, Fintype.card_fin, pow_mul]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim)]
    have hLne : L ≠ 0 := by
      intro h0
      apply hu
      exact PauliOp.nondegenerate_symplecticBilin.1 u fun v ↦ by
        have hv := LinearMap.congr_fun h0 v
        simpa [L] using hv
    have hrange : LinearMap.range L = ⊤ := by
      obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
        by_contra h
        push Not at h
        exact hLne (LinearMap.ext h)
      have hv1 : L v = 1 := by
        have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        exact (hcases (L v)).resolve_left hv
      rw [eq_top_iff]
      intro c _
      exact ⟨c • v, by rw [map_smul, hv1, smul_eq_mul, mul_one]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange, finrank_top, Module.finrank_self, finrank_symplecticSpace, Fintype.card_fin] at hrk
    have ht : 1 ≤ 2 * t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      exact hu (Subsingleton.elim u 0)
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker L) = 2 * t - 1 := by omega
    rw [hker_dim]
    have h4 : 4 ^ t = 2 * 2 ^ (2 * t - 1) := by
      calc 4 ^ t = (2 ^ 2) ^ t := by norm_num
        _ = 2 ^ (2 * t) := (pow_mul 2 2 t).symm
        _ = 2 ^ ((2 * t - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (2 * t - 1) := by rw [pow_succ, mul_comm]
    rw [h4, Nat.mul_div_right _ (by decide)]

/-- The number of blocks `j : Fin m` on which `P` acts nontrivially (i.e. not proportional to
the identity on block `j`). -/
noncomputable def activeBlockCount {m n : ℕ} (ks : Fin m → ℕ) (P : PauliOp (Fin n)) : ℕ :=
  Nat.card {j : Fin m // (blockRestrict ks j P).symplecticVec ≠ 0}

/-- The number of distinct `n`-qubit Pauli strings (modulo phase factors) that
`(k_1, ..., k_m)`-commute with `P`. -/
noncomputable def commutingModPhaseCount {m n : ℕ} (ks : Fin m → ℕ) (P : PauliOp (Fin n)) : ℕ :=
  Nat.card {v : Fin n → ZMod 2 × ZMod 2 // BlockTupleCommute ks P (PauliOp.ofLocalFactors 0 v)}

/-- **Exact general formula for Theorem 3 (`thm:number-k-commuting`, `main.tex:281-288`)**:
For any `n`-qubit Pauli string `P` and block sizes `ks : Fin m → ℕ` summing to `n`, the number of
distinct (modulo phase) `n`-qubit Pauli strings that `(k_1, ..., k_m)`-commute with `P` satisfies
`2 ^ (activeBlockCount ks P) * commutingModPhaseCount ks P = 4 ^ n`, equivalently
`commutingModPhaseCount ks P = 4 ^ n / 2 ^ (activeBlockCount ks P)`. -/
theorem two_pow_activeBlockCount_mul_commutingModPhaseCount {m n : ℕ} (ks : Fin m → ℕ)
    (hsum : ∑ j, ks j = n) (P : PauliOp (Fin n)) :
    2 ^ activeBlockCount ks P * commutingModPhaseCount ks P = 4 ^ n := by
  classical
  let e : (Fin n → ZMod 2 × ZMod 2) ≃ (∀ j : Fin m, Fin (ks j) → ZMod 2 × ZMod 2) :=
    { toFun := fun v j i ↦ v (blockEquiv ks hsum ⟨j, i⟩)
      invFun := fun f q ↦ f ((blockEquiv ks hsum).symm q).1 ((blockEquiv ks hsum).symm q).2
      left_inv := fun v ↦ by funext q; simp
      right_inv := fun f ↦ by
        funext j i
        change f ((blockEquiv ks hsum).symm (blockEquiv ks hsum ⟨j, i⟩)).1
          ((blockEquiv ks hsum).symm (blockEquiv ks hsum ⟨j, i⟩)).2 = f j i
        rw [Equiv.symm_apply_apply] }
  let blockSub : ∀ j : Fin m, Type := fun j ↦
    {w : Fin (ks j) → ZMod 2 × ZMod 2 //
      PauliOp.symplecticInner (blockRestrict ks j P).symplecticVec w = 0}
  have hmem : ∀ v : Fin n → ZMod 2 × ZMod 2,
      BlockTupleCommute ks P (PauliOp.ofLocalFactors 0 v) ↔
        ∀ j : Fin m, PauliOp.symplecticInner (blockRestrict ks j P).symplecticVec (e v j) = 0 := by
    intro v
    rw [blockTupleCommute_iff_blockRestrict]
    refine forall_congr' fun j ↦ ?_
    rw [PauliOp.commute_iff_symplecticInner_eq_zero]
    have hvec : (blockRestrict ks j (PauliOp.ofLocalFactors 0 v)).symplecticVec = e v j := by
      funext i
      simp only [symplecticVec_blockRestrict, PauliOp.symplecticVec_ofLocalFactors]
      have hlt : blockStart ks j + i.1 < n := by
        have := blockStart_add_eq_blockEnd ks j
        have := blockEnd_le_sum ks j
        have := i.2
        omega
      simp only [hlt, ↓reduceDIte]
      have hEq : blockEquiv ks hsum ⟨j, i⟩ = ⟨blockStart ks j + i.1, hlt⟩ :=
        Fin.ext (blockEquiv_apply_val ks hsum j i)
      change v ⟨blockStart ks j + i.1, hlt⟩ = v (blockEquiv ks hsum ⟨j, i⟩)
      rw [hEq]
    rw [hvec]
  let eSub : {v : Fin n → ZMod 2 × ZMod 2 //
        BlockTupleCommute ks P (PauliOp.ofLocalFactors 0 v)} ≃ (∀ j : Fin m, blockSub j) :=
    { toFun := fun v j ↦ ⟨e v.1 j, (hmem v.1).mp v.2 j⟩
      invFun := fun f ↦ ⟨e.symm (fun j ↦ (f j).1), (hmem _).mpr fun j ↦ by
        have hj : e (e.symm (fun l ↦ (f l).1)) j = (f j).1 := congrFun (e.apply_symm_apply _) j
        rw [hj]; exact (f j).2⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun f ↦ by
        funext j
        apply Subtype.ext
        exact congrFun (e.apply_symm_apply (fun l ↦ (f l).1)) j }
  have hcard_prod : commutingModPhaseCount ks P = ∏ j : Fin m, Nat.card (blockSub j) := by
    unfold commutingModPhaseCount
    rw [Nat.card_congr eSub, Nat.card_pi]
  rw [hcard_prod]
  have hfactor : ∀ j : Fin m,
      (if (blockRestrict ks j P).symplecticVec ≠ 0 then 2 else 1) * Nat.card (blockSub j) =
        4 ^ ks j := by
    intro j
    have hbj := card_symplecticInner_eq_zero (ks j) (blockRestrict ks j P).symplecticVec
    change Nat.card (blockSub j) = _ at hbj
    rw [hbj]
    by_cases h0 : (blockRestrict ks j P).symplecticVec = 0
    · simp [h0]
    · simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
      have hkj : 1 ≤ ks j := by
        by_contra hlt
        have hkz : ks j = 0 := by omega
        apply h0
        funext i
        exact (Fin.elim0 (hkz ▸ i))
      have hdvd : 2 ∣ 4 ^ ks j := by
        have hsplit : ks j = (ks j - 1) + 1 := by omega
        rw [hsplit, pow_succ]
        exact dvd_mul_of_dvd_right (by decide) _
      exact Nat.mul_div_cancel' hdvd
  have hact_eq : activeBlockCount ks P =
      (Finset.univ.filter fun j : Fin m ↦ (blockRestrict ks j P).symplecticVec ≠ 0).card := by
    unfold activeBlockCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpow : 2 ^ activeBlockCount ks P =
      ∏ j : Fin m, if (blockRestrict ks j P).symplecticVec ≠ 0 then 2 else 1 := by
    rw [hact_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hpow, ← Finset.prod_mul_distrib]
  calc ∏ j : Fin m, (if (blockRestrict ks j P).symplecticVec ≠ 0 then 2 else 1) *
          Nat.card (blockSub j)
      = ∏ j : Fin m, 4 ^ ks j := Finset.prod_congr rfl fun j _ ↦ hfactor j
    _ = 4 ^ ∑ j : Fin m, ks j := Finset.prod_pow_eq_pow_sum _ _ _
    _ = 4 ^ n := by rw [hsum]

/-- Exact division form of `two_pow_activeBlockCount_mul_commutingModPhaseCount`. -/
theorem commutingModPhaseCount_eq_div {m n : ℕ} (ks : Fin m → ℕ) (hsum : ∑ j, ks j = n)
    (P : PauliOp (Fin n)) :
    commutingModPhaseCount ks P = 4 ^ n / 2 ^ activeBlockCount ks P := by
  have h := two_pow_activeBlockCount_mul_commutingModPhaseCount ks hsum P
  rw [← h, Nat.mul_div_right _ (pow_pos (by decide) _)]

/-- **Repaired Theorem 3 (`thm:number-k-commuting`, `main.tex:281-288`)**:
When `P` acts nontrivially on every block `j : Fin m` (so `P_{a_j:b_j}` is not proportional to the
identity), the number of distinct (modulo phase) `n`-qubit Paulis that `(k_1, ..., k_m)`-commute
with `P` is `4 ^ n / 2 ^ m`. -/
theorem number_blockTupleCommuting_of_forall_ne_zero {m n : ℕ} (ks : Fin m → ℕ)
    (hsum : ∑ j, ks j = n) (P : PauliOp (Fin n))
    (hact : ∀ j : Fin m, (blockRestrict ks j P).symplecticVec ≠ 0) :
    commutingModPhaseCount ks P = 4 ^ n / 2 ^ m := by
  classical
  rw [commutingModPhaseCount_eq_div ks hsum P]
  have hcount : activeBlockCount ks P = m := by
    unfold activeBlockCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ (blockRestrict ks j P).symplecticVec ≠ 0) =
        Finset.univ := by
      ext j; simp [hact j]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  rw [hcount]

/-- **Sharpness of the Theorem 3 repair (`main.tex:281-288`)**:
Under `∀ j, 1 ≤ ks j` and `∑ j, ks j = n`, `commutingModPhaseCount ks P = 4 ^ n / 2 ^ m` holds
if and only if `P` acts nontrivially on every block `j : Fin m`. -/
theorem number_blockTupleCommuting_eq_iff {m n : ℕ} (ks : Fin m → ℕ)
    (hpos : ∀ j, 1 ≤ ks j) (hsum : ∑ j, ks j = n) (P : PauliOp (Fin n)) :
    commutingModPhaseCount ks P = 4 ^ n / 2 ^ m ↔
      ∀ j : Fin m, (blockRestrict ks j P).symplecticVec ≠ 0 := by
  classical
  constructor
  · intro heq
    have hmle : m ≤ n := by
      calc m = ∑ _ : Fin m, 1 := by simp
        _ ≤ ∑ j : Fin m, ks j := Finset.sum_le_sum fun j _ ↦ hpos j
        _ = n := hsum
    have hdvd_m : 2 ^ m ∣ 4 ^ n := by
      have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
      rw [h4]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hmul_m : 2 ^ m * commutingModPhaseCount ks P = 4 ^ n := by
      rw [heq, Nat.mul_div_cancel' hdvd_m]
    have hmul_act := two_pow_activeBlockCount_mul_commutingModPhaseCount ks hsum P
    have hpos_cnt : 0 < commutingModPhaseCount ks P := by
      by_contra h0
      have hz : commutingModPhaseCount ks P = 0 := by omega
      rw [hz, mul_zero] at hmul_act
      exact (pow_ne_zero n (by decide)) hmul_act.symm
    have hpow_eq : 2 ^ activeBlockCount ks P = 2 ^ m :=
      Nat.eq_of_mul_eq_mul_right hpos_cnt (hmul_act.trans hmul_m.symm)
    have hact_eq : activeBlockCount ks P = m := Nat.pow_right_injective (by decide) hpow_eq
    have hcard_filt : (Finset.univ.filter
        (fun j : Fin m ↦ (blockRestrict ks j P).symplecticVec ≠ 0)).card = m := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact hact_eq
    have hfilt : Finset.univ.filter (fun j : Fin m ↦ (blockRestrict ks j P).symplecticVec ≠ 0) =
        Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_fin]
      exact le_of_eq hcard_filt.symm
    intro j
    have hj : j ∈ Finset.univ.filter (fun j : Fin m ↦ (blockRestrict ks j P).symplecticVec ≠ 0) :=
      by rw [hfilt]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · exact number_blockTupleCommuting_of_forall_ne_zero ks hsum P

private lemma activeBlockCount_counterexample_eq_one :
    activeBlockCount (![1, 1] : Fin 2 → ℕ) (PauliOp.pauliX ![1, 0]) = 1 := by
  classical
  unfold activeBlockCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun j : Fin 2 ↦
      (blockRestrict (![1, 1] : Fin 2 → ℕ) j (PauliOp.pauliX ![1, 0])).symplecticVec ≠ 0) =
      {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases j
    · refine ⟨fun _ ↦ rfl, fun _ h0 ↦ ?_⟩
      have hv := congrArg Prod.fst (congrFun h0 ⟨0, by decide⟩)
      rw [symplecticVec_blockRestrict] at hv
      have hbs : blockStart (![1, 1] : Fin 2 → ℕ) 0 = 0 := by
        rw [blockStart_eq_sub, blockEnd_eq_sum]; decide
      change ((if h : blockStart (![1, 1] : Fin 2 → ℕ) 0 + 0 < 2 then
          (PauliOp.pauliX ![1, 0]).symplecticVec ⟨blockStart (![1, 1] : Fin 2 → ℕ) 0 + 0, h⟩
          else (0, 0)).1) = 0 at hv
      simp only [hbs, Nat.add_zero, Nat.reduceLT, ↓reduceDIte, PauliOp.symplecticVec_apply,
        PauliOp.xVec_pauliX] at hv
      have h10 : (![1, 0] : Fin 2 → ZMod 2) ⟨0, by decide⟩ = 1 := rfl
      rw [h10] at hv
      exact one_ne_zero hv
    · have hzero : (blockRestrict (![1, 1] : Fin 2 → ℕ) 1 (PauliOp.pauliX ![1, 0])).symplecticVec =
          0 := by
        funext i
        have hi0 : i.1 = 0 := by
          have hi1 : i.1 < 1 := i.2
          omega
        rw [symplecticVec_blockRestrict]
        have hbs : blockStart (![1, 1] : Fin 2 → ℕ) 1 = 1 := by
          rw [blockStart_eq_sub, blockEnd_eq_sum]; decide
        have hlt : blockStart (![1, 1] : Fin 2 → ℕ) 1 + i.1 < 2 := by omega
        simp only [hlt, ↓reduceDIte, PauliOp.symplecticVec_apply, PauliOp.xVec_pauliX,
          PauliOp.zVec_pauliX, Pi.zero_apply]
        have hfin : (⟨blockStart (![1, 1] : Fin 2 → ℕ) 1 + i.1, hlt⟩ : Fin 2) = 1 :=
          Fin.ext (by simp [hbs, hi0])
        rw [hfin]
        rfl
      constructor
      · intro hne; exact (hne hzero).elim
      · intro h10; revert h10; decide
  rw [hfilt, Finset.card_singleton]

/-- **Public counterexample to the literal unguarded Theorem 3 (`thm:number-k-commuting`,
`main.tex:281-288`, `arXiv:2312.11840`)**:
For `n = 2`, `m = 2`, `ks = ![1, 1]` (satisfying `∀ j, 1 ≤ ks j` and `∑ j, ks j = 2`), the
non-identity Pauli string `P = X ⊗ I` satisfies `P.symplecticVec ≠ 0`, yet `8` distinct (mod phase)
`2`-qubit Paulis `(1, 1)`-commute with `P`, strictly exceeding `4 ^ 2 / 2 ^ 2 = 4`. -/
theorem number_k_commuting_counterexample :
    ∃ (m n : ℕ) (ks : Fin m → ℕ) (P : PauliOp (Fin n)),
      (∀ j, 1 ≤ ks j) ∧ ∑ j, ks j = n ∧ P.symplecticVec ≠ 0 ∧
      commutingModPhaseCount ks P = 8 ∧
      commutingModPhaseCount ks P ≠ 4 ^ n / 2 ^ m := by
  have hsum : ∑ j : Fin 2, (![1, 1] : Fin 2 → ℕ) j = 2 := by decide
  have hcnt : commutingModPhaseCount (![1, 1] : Fin 2 → ℕ) (PauliOp.pauliX ![1, 0]) = 8 := by
    rw [commutingModPhaseCount_eq_div _ hsum, activeBlockCount_counterexample_eq_one]
    decide
  refine ⟨2, 2, ![1, 1], PauliOp.pauliX ![1, 0], ?_, hsum, ?_, hcnt, ?_⟩
  · intro j; fin_cases j <;> decide
  · intro h
    have h0 := congrArg Prod.fst (congrFun h 0)
    simp [PauliOp.symplecticVec_apply] at h0
  · rw [hcnt]; decide

end Theorem3CountAndRepair

end Papers.arxiv_2312_11840
