module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lisa Sauermann, Dmitrii Zakharov, "On the
   Erdős–Ginzburg–Ziv Problem in large dimension", arXiv:2302.14737,
   https://arxiv.org/abs/2302.14737. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős–Ginzburg–Ziv Constants, Lattice Centroids, and Prime Reduction

This module formalizes the Erdős–Ginzburg–Ziv constant $\mathfrak{s}(\mathbb{Z}_m^n)$ on sequences
in $(\mathbb{Z}/m\mathbb{Z})^n$, its equivalence with the integer-lattice centroid constant on
$\mathbb{Z}^n$, exact benchmark values ($n = 1$ and powers of $2$), pigeonhole upper bounds, the
prime zero-sum subset reduction, the Fox–Sauermann multiplicative prime-factor reduction, and the
uniform exponential-base open question, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_14737.HasEgzProperty`, `Papers.arxiv_2302_14737.egzConstant`: zero-sum
  subsequence property of length $m$ in `Fin n → ZMod m` and the Erdős–Ginzburg–Ziv constant
  $\mathfrak{s}(\mathbb{Z}_m^n)$.
- `Papers.arxiv_2302_14737.egzConstant_le_pigeonhole`,
  `Papers.arxiv_2302_14737.egzConstant_le_mul_pow`,
  `Papers.arxiv_2302_14737.egzConstant_one_right`,
  `Papers.arxiv_2302_14737.egzConstant_two`,
  `Papers.arxiv_2302_14737.egzConstant_two_pow`: pigeonhole upper bounds and exact values for
  $n = 1$, $m = 2$, and $m = 2^k$.
- `Papers.arxiv_2302_14737.IsLatticeCentroid`,
  `Papers.arxiv_2302_14737.HasLatticeCentroidProperty`,
  `Papers.arxiv_2302_14737.latticeEgzConstant`,
  `Papers.arxiv_2302_14737.latticeEgzConstant_eq_egzConstant`: integer-lattice centroid
  formulation on `Fin n → ℤ` and equality with `egzConstant` for $m \ge 1$, $n \ge 1$.
- `Papers.arxiv_2302_14737.egzConstant_le_of_zeroSum_subset_bound`: sequence-to-subset reduction
  bounding `egzConstant p n` in terms of subsets without $p$-element zero-sum subsets.
- `Papers.arxiv_2302_14737.egzConstant_mul_sub_one_le`,
  `Papers.arxiv_2302_14737.egzConstant_sub_one_div_mul_le`,
  `Papers.arxiv_2302_14737.egzConstant_pow_sub_one_div_le`,
  `Papers.arxiv_2302_14737.egzConstant_lt_mul_sum_primeFactors`: Fox–Sauermann multiplicative
  subadditivity and prime-factor reduction inequality.
- `Papers.arxiv_2302_14737.erdosGinzburgZivUniformBaseQuestion`: open question asking whether
  there exists an absolute base $c > 0$ such that $\mathfrak{s}(\mathbb{Z}_m^n) \le D_m c^n$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14737v1`):
- Section 1 (Introduction): definition of $\mathfrak{s}(\mathbb{Z}_m^n)$ on $\mathbb{Z}^n$ and
  $\mathbb{Z}_m^n$ (`egzConstant`, `latticeEgzConstant`, `latticeEgzConstant_eq_egzConstant`),
  exact values $\mathfrak{s}(\mathbb{Z}_m^1) = 2m - 1$ (`egzConstant_one_right`) and
  $\mathfrak{s}(\mathbb{Z}_{2^k}^n) = (2^k - 1) 2^n + 1$ (`egzConstant_two`,
  `egzConstant_two_pow`), Harborth's pigeonhole bound $\mathfrak{s}(\mathbb{Z}_m^n) \le m \cdot m^n$
  (`egzConstant_le_pigeonhole`, `egzConstant_le_mul_pow`), and the uniform exponential-base open
  question (`erdosGinzburgZivUniformBaseQuestion`).
- Section 2.1 (deduction of Theorem 1.1 from Theorem 1.2): prime-factor
  reduction inequality
  $\mathfrak{s}(\mathbb{Z}_m^n) < m \sum_{p \mid m} \mathfrak{s}(\mathbb{Z}_p^n) / (p - 1)$
  (`egzConstant_mul_sub_one_le`, `egzConstant_lt_mul_sum_primeFactors`) and sequence-to-subset
  bound (`egzConstant_le_of_zeroSum_subset_bound`).
-/

public section

open Finset

namespace Papers.arxiv_2302_14737

private lemma pi_sum_apply {ι κ α : Type*} [AddCommMonoid α] (s : Finset ι) (f : ι → κ → α)
    (j : κ) : (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, Pi.add_apply, ih, sum_insert ha]

/-! ### 1. Sequence Erdős–Ginzburg–Ziv constant on `Fin n → ZMod m` -/

/-- A sequence length `s` satisfies the Erdős–Ginzburg–Ziv property for modulus `m` and dimension
`n` if every sequence of `s` vectors in `Fin n → ZMod m` contains an `m`-element index subset whose
elements sum to zero. -/
def HasEgzProperty (m n s : ℕ) : Prop :=
  ∀ a : Fin s → (Fin n → ZMod m), ∃ I : Finset (Fin s), #I = m ∧ ∑ i ∈ I, a i = 0

/-- Definitional unfolding of `HasEgzProperty`. -/
theorem hasEgzProperty_def (m n s : ℕ) :
    HasEgzProperty m n s =
      (∀ a : Fin s → (Fin n → ZMod m), ∃ I : Finset (Fin s), #I = m ∧ ∑ i ∈ I, a i = 0) := by
  rfl

/-- Equivalence characterization of `HasEgzProperty`. -/
theorem hasEgzProperty_iff {m n s : ℕ} :
    HasEgzProperty m n s ↔
      ∀ a : Fin s → (Fin n → ZMod m), ∃ I : Finset (Fin s), #I = m ∧ ∑ i ∈ I, a i = 0 := by
  rfl

/-- Monotonicity of `HasEgzProperty` in the sequence length `s`. -/
theorem HasEgzProperty.mono {m n s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (h : HasEgzProperty m n s₁) :
    HasEgzProperty m n s₂ := by
  intro a
  rcases h (a ∘ Fin.castLE hs) with ⟨I, hIcard, hIsum⟩
  let emb : Fin s₁ ↪ Fin s₂ := ⟨Fin.castLE hs, Fin.castLE_injective hs⟩
  refine ⟨I.map emb, ?_, ?_⟩
  · rw [card_map, hIcard]
  · rw [sum_map]
    exact hIsum

private lemma nsmul_zmod_pi_eq_zero (m n : ℕ) (v : Fin n → ZMod m) : m • v = 0 := by
  ext j
  simp [Pi.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero]

private lemma hasEgzProperty_pigeonhole {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    HasEgzProperty m n ((m - 1) * m ^ n + 1) := by
  have : NeZero m := ⟨by omega⟩
  classical
  intro a
  have hcard : Fintype.card (Fin n → ZMod m) * (m - 1) <
      Fintype.card (Fin ((m - 1) * m ^ n + 1)) := by
    simp only [Fintype.card_pi, Fintype.card_fin, prod_const, card_univ, ZMod.card]
    rw [mul_comm]
    omega
  rcases Fintype.exists_lt_card_fiber_of_mul_lt_card a hcard with ⟨v, hv⟩
  have hmv : m ≤ #{i : Fin ((m - 1) * m ^ n + 1) | a i = v} := by omega
  rcases exists_subset_card_eq hmv with ⟨I, hIsub, hIcard⟩
  refine ⟨I, hIcard, ?_⟩
  have hconst : ∑ i ∈ I, a i = ∑ _i ∈ I, v :=
    sum_congr rfl fun i hi ↦ (mem_filter.mp (hIsub hi)).2
  rw [hconst, sum_const, hIcard, nsmul_zmod_pi_eq_zero]

private lemma nonempty_hasEgzProperty (m n : ℕ) : {s : ℕ | HasEgzProperty m n s}.Nonempty := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact ⟨0, fun _ ↦ ⟨∅, rfl, rfl⟩⟩
  · exact ⟨(m - 1) * m ^ n + 1, hasEgzProperty_pigeonhole (Nat.pos_of_ne_zero hm) n⟩

/-- The **Erdős–Ginzburg–Ziv constant** $\mathfrak{s}(\mathbb{Z}_m^n)$, defined as the smallest
sequence length `s` such that every sequence of `s` vectors in `Fin n → ZMod m` contains an
`m`-element zero-sum subsequence. -/
noncomputable def egzConstant (m n : ℕ) : ℕ :=
  sInf {s : ℕ | HasEgzProperty m n s}

/-- Definitional unfolding of `egzConstant`. -/
theorem egzConstant_def (m n : ℕ) :
    egzConstant m n = sInf {s : ℕ | HasEgzProperty m n s} := by
  rfl

/-- Every sequence of length `egzConstant m n` in `Fin n → ZMod m` contains an `m`-element
zero-sum subsequence. -/
theorem hasEgzProperty_egzConstant (m n : ℕ) : HasEgzProperty m n (egzConstant m n) :=
  Nat.sInf_mem (nonempty_hasEgzProperty m n)

@[simp, grind =]
theorem egzConstant_le_iff {m n s : ℕ} :
    egzConstant m n ≤ s ↔ HasEgzProperty m n s :=
  ⟨fun hs ↦ (hasEgzProperty_egzConstant m n).mono hs, fun hs ↦ Nat.sInf_le hs⟩

/-- A sequence length `s` is strictly smaller than `egzConstant m n` if and only if there exists a
sequence of length `s` in `Fin n → ZMod m` with no `m`-element zero-sum subsequence. -/
theorem lt_egzConstant_iff {m n s : ℕ} :
    s < egzConstant m n ↔ ¬ HasEgzProperty m n s :=
  not_le.symm.trans egzConstant_le_iff.not

/-- Every zero-sum subsequence of length `m` requires at least `m` terms, so
`m ≤ egzConstant m n`. -/
theorem le_egzConstant (m n : ℕ) : m ≤ egzConstant m n := by
  rcases hasEgzProperty_egzConstant m n 0 with ⟨I, hIcard, _⟩
  calc
    m = #I := hIcard.symm
    _ ≤ #(univ : Finset (Fin (egzConstant m n))) := card_le_univ I
    _ = egzConstant m n := by simp

@[simp]
theorem egzConstant_zero_left (n : ℕ) : egzConstant 0 n = 0 :=
  Nat.eq_zero_of_le_zero (egzConstant_le_iff.mpr fun _ ↦ ⟨∅, rfl, rfl⟩)

@[simp]
theorem egzConstant_one_left (n : ℕ) : egzConstant 1 n = 1 := by
  refine le_antisymm ?_ (le_egzConstant 1 n)
  rw [egzConstant_le_iff]
  intro a
  exact ⟨{0}, by simp, Subsingleton.elim _ _⟩

@[simp]
theorem egzConstant_zero_right (m : ℕ) : egzConstant m 0 = m := by
  refine le_antisymm ?_ (le_egzConstant m 0)
  rw [egzConstant_le_iff]
  intro a
  refine ⟨univ, by simp, ?_⟩
  ext j
  exact Fin.elim0 j

/-- **Pigeonhole upper bound**: for every `m ≥ 1` and dimension `n`,
`egzConstant m n ≤ (m - 1) * m ^ n + 1`. -/
theorem egzConstant_le_pigeonhole {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    egzConstant m n ≤ (m - 1) * m ^ n + 1 :=
  egzConstant_le_iff.mpr (hasEgzProperty_pigeonhole hm n)

/-- **Harborth's trivial upper bound**: for every `m ≥ 1` and dimension `n`,
`egzConstant m n ≤ m * m ^ n`. -/
theorem egzConstant_le_mul_pow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    egzConstant m n ≤ m * m ^ n := by
  have hpow : 1 ≤ m ^ n := Nat.one_le_pow n m hm
  calc
    egzConstant m n ≤ (m - 1) * m ^ n + 1 := egzConstant_le_pigeonhole hm n
    _ ≤ (m - 1) * m ^ n + m ^ n := Nat.add_le_add_left hpow _
    _ = (m - 1 + 1) * m ^ n := by ring
    _ = m * m ^ n := by rw [Nat.sub_add_cancel hm]

/-- **One-dimensional Erdős–Ginzburg–Ziv theorem**: for every `m ≥ 1`,
`egzConstant m 1 = 2 * m - 1`. -/
theorem egzConstant_one_right {m : ℕ} (hm : 1 ≤ m) : egzConstant m 1 = 2 * m - 1 := by
  refine le_antisymm ?_ ?_
  · rw [egzConstant_le_iff]
    intro a
    rcases ZMod.erdos_ginzburg_ziv (s := (univ : Finset (Fin (2 * m - 1)))) (fun i ↦ a i 0)
        (by simp) with ⟨I, _, hIcard, hIsum⟩
    refine ⟨I, hIcard, ?_⟩
    ext j
    rw [Fin.eq_zero j, pi_sum_apply, Pi.zero_apply]
    exact hIsum
  · rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · have hlt : 2 * m - 2 < egzConstant m 1 := by
        rw [lt_egzConstant_iff]
        intro h
        let e : Fin (2 * m - 2) ≃ Fin (m - 1) ⊕ Fin (m - 1) :=
          Fintype.equivOfCardEq (by simp; omega)
        let z : Fin (2 * m - 2) → ℕ := fun i ↦ Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (e i)
        let a : Fin (2 * m - 2) → (Fin 1 → ZMod m) := fun i _ ↦ (z i : ZMod m)
        rcases h a with ⟨I, hIcard, hIsum⟩
        have hsum0 : ((∑ i ∈ I, z i : ℕ) : ZMod m) = 0 := by
          have h0 := congrFun hIsum 0
          rw [pi_sum_apply, Pi.zero_apply] at h0
          simpa [a] using h0
        have hdvd : m ∣ ∑ i ∈ I, z i := (ZMod.natCast_eq_zero_iff _ _).mp hsum0
        have hones : ∑ i ∈ I, z i ≤ m - 1 := by
          calc
            ∑ i ∈ I, z i ≤ ∑ i : Fin (2 * m - 2), z i :=
              sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            _ = ∑ x : Fin (m - 1) ⊕ Fin (m - 1), Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x :=
              Equiv.sum_comp e (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
            _ = m - 1 := by simp
        have hsum_eq_zero : ∑ i ∈ I, z i = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        have hz_zero : ∀ i ∈ I, z i = 0 := fun i hi ↦
          Nat.eq_zero_of_le_zero
            ((single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hsum_eq_zero.le)
        let embL : Fin (m - 1) ↪ Fin (2 * m - 2) :=
          ⟨fun y ↦ e.symm (Sum.inl y), e.symm.injective.comp Sum.inl_injective⟩
        have hIsub : I ⊆ univ.map embL := by
          intro i hi
          have hzi := hz_zero i hi
          cases he : e i with
          | inl y =>
            rw [mem_map]
            exact ⟨y, mem_univ y, by simp [embL, ← he]⟩
          | inr y =>
            simp [z, he] at hzi
        have hIbound : #I ≤ m - 1 := by
          simpa using card_le_card hIsub
        omega
      omega

/-- **Harborth's exact value for `m = 2`**: in every dimension `n`,
`egzConstant 2 n = 2 ^ n + 1`. -/
theorem egzConstant_two (n : ℕ) : egzConstant 2 n = 2 ^ n + 1 := by
  refine le_antisymm ?_ ?_
  · simpa using egzConstant_le_pigeonhole (by decide : 1 ≤ 2) n
  · have hlt : 2 ^ n < egzConstant 2 n := by
      rw [lt_egzConstant_iff]
      intro h
      let e : Fin (2 ^ n) ≃ (Fin n → ZMod 2) :=
        Fintype.equivOfCardEq (by simp)
      rcases h e with ⟨I, hIcard, hIsum⟩
      rcases card_eq_two.mp hIcard with ⟨i, j, hij, rfl⟩
      rw [sum_pair hij] at hIsum
      have hz2 : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have heq : e i = e j := by
        ext k
        exact hz2 (e i k) (e j k) (congrFun hIsum k)
      exact hij (e.injective heq)
    omega

/-! ### 2. Integer-lattice centroid formulation on `Fin n → ℤ` -/

/-- A finite point set `T` in the integer lattice `Fin n → ℤ` has an integer lattice centroid for
size parameter `m` if `(∑ x ∈ T, x j) / m` lies in `ℤ` in every coordinate `j`. -/
def IsLatticeCentroid {n : ℕ} (m : ℕ) (T : Finset (Fin n → ℤ)) : Prop :=
  ∃ z : Fin n → ℤ, ∀ j : Fin n, (∑ x ∈ T, (x j : ℚ)) / (m : ℚ) = (z j : ℚ)

/-- Definitional unfolding of `IsLatticeCentroid`. -/
theorem isLatticeCentroid_def {n : ℕ} (m : ℕ) (T : Finset (Fin n → ℤ)) :
    IsLatticeCentroid m T =
      (∃ z : Fin n → ℤ, ∀ j : Fin n, (∑ x ∈ T, (x j : ℚ)) / (m : ℚ) = (z j : ℚ)) := by
  rfl

@[simp]
theorem isLatticeCentroid_iff_dvd {m n : ℕ} (hm : 1 ≤ m) {T : Finset (Fin n → ℤ)} :
    IsLatticeCentroid m T ↔ ∀ j : Fin n, (m : ℤ) ∣ ∑ x ∈ T, x j := by
  have hm_ne : (m : ℚ) ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz⟩ j
    refine ⟨z j, ?_⟩
    have hj := hz j
    rw [← Int.cast_sum, div_eq_iff hm_ne, mul_comm, ← Int.cast_natCast, ← Int.cast_mul] at hj
    exact Int.cast_injective hj
  · intro hdvd
    refine ⟨fun j ↦ (∑ x ∈ T, x j) / (m : ℤ), fun j ↦ ?_⟩
    have hmul : (m : ℤ) * ((∑ x ∈ T, x j) / (m : ℤ)) = ∑ x ∈ T, x j :=
      Int.mul_ediv_cancel' (hdvd j)
    rw [← Int.cast_sum, ← hmul, Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hm_ne]

/-- A cardinality `s` satisfies the lattice centroid property for `(m, n)` if every `s`-element
subset `S` of `Fin n → ℤ` contains an `m`-element subset `T ⊆ S` whose centroid lies in
`Fin n → ℤ`. -/
def HasLatticeCentroidProperty (m n s : ℕ) : Prop :=
  ∀ S : Finset (Fin n → ℤ), #S = s → ∃ T ⊆ S, #T = m ∧ IsLatticeCentroid m T

/-- Definitional unfolding of `HasLatticeCentroidProperty`. -/
theorem hasLatticeCentroidProperty_def (m n s : ℕ) :
    HasLatticeCentroidProperty m n s =
      (∀ S : Finset (Fin n → ℤ), #S = s → ∃ T ⊆ S, #T = m ∧ IsLatticeCentroid m T) := by
  rfl

/-- Equivalence between the `Fin n → ℤ` lattice centroid property and the `Fin n → ZMod m`
zero-sum sequence property for `m ≥ 1` and `n ≥ 1`. -/
theorem hasLatticeCentroidProperty_iff_hasEgzProperty {m n s : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    HasLatticeCentroidProperty m n s ↔ HasEgzProperty m n s := by
  have : NeZero m := ⟨by omega⟩
  classical
  constructor
  · intro hlat a
    let j₀ : Fin n := ⟨0, hn⟩
    let v : Fin s → (Fin n → ℤ) := fun i j ↦
      ((a i j).val : ℤ) + if j = j₀ then (m : ℤ) * (i.val : ℤ) else 0
    have hv_inj : Function.Injective v := by
      intro i₁ i₂ hv
      have h₀ := congrFun hv j₀
      simp only [v, ↓reduceIte] at h₀
      have hval₁ : (a i₁ j₀).val < m := ZMod.val_lt (a i₁ j₀)
      have hval₂ : (a i₂ j₀).val < m := ZMod.val_lt (a i₂ j₀)
      ext
      rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
      · exfalso
        have hmul : (m : ℤ) * (i₁.val + 1) ≤ (m : ℤ) * i₂.val :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      · exact heq
      · exfalso
        have hmul : (m : ℤ) * (i₂.val + 1) ≤ (m : ℤ) * i₁.val :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
    have hv_mod : ∀ (i : Fin s) (j : Fin n), (v i j : ZMod m) = a i j := by
      intro i j
      simp only [v, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      split_ifs
      · simp [CharP.cast_eq_zero]
      · simp
    let emb : Fin s ↪ (Fin n → ℤ) := ⟨v, hv_inj⟩
    let S : Finset (Fin n → ℤ) := univ.map emb
    have hScard : #S = s := by simp [S]
    rcases hlat S hScard with ⟨T, hTS, hTcard, hTcent⟩
    let I : Finset (Fin s) := {i : Fin s | emb i ∈ T}
    have hImap : I.map emb = T := by
      ext x
      simp only [I, mem_map, mem_filter, mem_univ, true_and]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · rcases mem_map.mp (hTS hx) with ⟨i, _, rfl⟩
        exact ⟨i, hx, rfl⟩
    refine ⟨I, ?_, ?_⟩
    · rw [← card_map emb, hImap, hTcard]
    · rw [isLatticeCentroid_iff_dvd hm] at hTcent
      ext j
      rw [pi_sum_apply, Pi.zero_apply]
      have hdvd : ((∑ x ∈ T, x j : ℤ) : ZMod m) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hTcent j)
      rw [← hImap, sum_map, Int.cast_sum] at hdvd
      simpa only [emb, Function.Embedding.coeFn_mk, hv_mod] using hdvd
  · intro hegz S hScard
    let e : Fin s ≃ S := Fintype.equivOfCardEq (by simp [hScard])
    let a : Fin s → (Fin n → ZMod m) := fun i j ↦ ((e i).1 j : ZMod m)
    rcases hegz a with ⟨I, hIcard, hIsum⟩
    let emb : Fin s ↪ (Fin n → ℤ) := ⟨fun i ↦ (e i).1, Subtype.val_injective.comp e.injective⟩
    let T : Finset (Fin n → ℤ) := I.map emb
    refine ⟨T, ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_map.mp hx with ⟨i, _, rfl⟩
      exact (e i).2
    · rw [card_map, hIcard]
    · rw [isLatticeCentroid_iff_dvd hm]
      intro j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hj := congrFun hIsum j
      rw [pi_sum_apply, Pi.zero_apply] at hj
      simpa [T, emb, a, sum_map, Int.cast_sum] using hj

/-- The **integer-lattice Erdős–Ginzburg–Ziv constant**, defined as the smallest `s` such that
every `s`-element subset of `Fin n → ℤ` contains `m` points whose centroid is a lattice point. -/
noncomputable def latticeEgzConstant (m n : ℕ) : ℕ :=
  sInf {s : ℕ | HasLatticeCentroidProperty m n s}

/-- Definitional unfolding of `latticeEgzConstant`. -/
theorem latticeEgzConstant_def (m n : ℕ) :
    latticeEgzConstant m n = sInf {s : ℕ | HasLatticeCentroidProperty m n s} := by
  rfl

/-- **Lattice-to-modular equivalence**: for all positive integers `m ≥ 1` and `n ≥ 1`, the
integer-lattice centroid constant `latticeEgzConstant m n` equals the modular sequence constant
`egzConstant m n`. -/
theorem latticeEgzConstant_eq_egzConstant {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    latticeEgzConstant m n = egzConstant m n := by
  simp only [latticeEgzConstant, egzConstant, hasLatticeCentroidProperty_iff_hasEgzProperty hm hn]

/-! ### 3. Sequence-to-subset zero-sum reduction -/

/-- **Sequence-to-subset zero-sum bound**: if `p ≥ 1` and every subset `A ⊆ (Fin n → ZMod p)`
containing no `p` distinct vectors summing to zero has cardinality `#A ≤ M`, then
`egzConstant p n ≤ (p - 1) * M + 1`. -/
theorem egzConstant_le_of_zeroSum_subset_bound {p n M : ℕ} (hp : 1 ≤ p)
    (hbound : ∀ A : Finset (Fin n → ZMod p),
      (∀ B ⊆ A, #B = p → ∑ v ∈ B, v ≠ 0) → #A ≤ M) :
    egzConstant p n ≤ (p - 1) * M + 1 := by
  classical
  rw [egzConstant_le_iff]
  intro a
  by_contra hno
  push Not at hno
  let s := (p - 1) * M + 1
  let A : Finset (Fin n → ZMod p) := univ.image a
  have hfiber : ∀ v ∈ A, #{i : Fin s | a i = v} ≤ p - 1 := by
    intro v _
    by_contra hgt
    have hp_le : p ≤ #{i : Fin s | a i = v} := by omega
    rcases exists_subset_card_eq hp_le with ⟨I, hIsub, hIcard⟩
    have hIsum : ∑ i ∈ I, a i = 0 := by
      have hconst : ∑ i ∈ I, a i = ∑ _i ∈ I, v :=
        sum_congr rfl fun i hi ↦ (mem_filter.mp (hIsub hi)).2
      rw [hconst, sum_const, hIcard, nsmul_zmod_pi_eq_zero]
    exact hno I hIcard hIsum
  have hAfree : ∀ B ⊆ A, #B = p → ∑ v ∈ B, v ≠ 0 := by
    intro B hBA hBcard
    let g : (Fin n → ZMod p) → Fin s := fun v ↦
      if hv : v ∈ A then (mem_image.mp hv).choose else ⟨0, by positivity⟩
    have hg_spec : ∀ v ∈ B, a (g v) = v := by
      intro v hvB
      have hvA : v ∈ A := hBA hvB
      simp only [g, hvA, ↓reduceDIte]
      exact (mem_image.mp hvA).choose_spec.2
    have hg_inj : Set.InjOn g B := by
      intro v₁ hv₁ v₂ hv₂ hg
      rw [← hg_spec v₁ hv₁, hg, hg_spec v₂ hv₂]
    let I : Finset (Fin s) := B.image g
    have hIcard : #I = p := by rw [card_image_of_injOn hg_inj, hBcard]
    have hIsum : ∑ i ∈ I, a i = ∑ v ∈ B, v := by
      rw [sum_image hg_inj]
      exact sum_congr rfl hg_spec
    rw [← hIsum]
    exact hno I hIcard
  have hAM : #A ≤ M := hbound A hAfree
  have htotal : s ≤ (p - 1) * M := by
    calc
      s = #(univ : Finset (Fin s)) := (card_fin s).symm
      _ = ∑ v ∈ A, #{i ∈ (univ : Finset (Fin s)) | a i = v} := card_eq_sum_card_image a univ
      _ ≤ ∑ _v ∈ A, (p - 1) := sum_le_sum fun v hv ↦ by simpa using hfiber v hv
      _ = #A * (p - 1) := by simp
      _ ≤ M * (p - 1) := Nat.mul_le_mul_right (p - 1) hAM
      _ = (p - 1) * M := mul_comm _ _
  omega

/-! ### 4. Fox–Sauermann multiplicative inequality and prime-factor reduction -/

/-- **Fox–Sauermann multiplicative inequality**: for all integers `a ≥ 1`, `b ≥ 1`, and dimension
`n`, `egzConstant (a * b) n - 1 ≤ (egzConstant b n - 1) * a + (egzConstant a n - 1)`. -/
theorem egzConstant_mul_sub_one_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    egzConstant (a * b) n - 1 ≤ (egzConstant b n - 1) * a + (egzConstant a n - 1) := by
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  have : NeZero (a * b) := ⟨by omega⟩
  have hea : 1 ≤ egzConstant a n := ha.trans (le_egzConstant a n)
  have heb : 1 ≤ egzConstant b n := hb.trans (le_egzConstant b n)
  let s : ℕ := (egzConstant b n - 1) * a + egzConstant a n
  suffices hle : egzConstant (a * b) n ≤ s by omega
  rw [egzConstant_le_iff]
  intro v
  classical
  let z : Fin s → Fin n → ℤ := fun i j ↦ ((v i j).val : ℤ)
  have hz_mod : ∀ (i : Fin s) (j : Fin n), (z i j : ZMod (a * b)) = v i j := by
    intro i j
    simp [z]
  let t : ℕ := egzConstant b n
  have hextract : ∀ r ≤ t, ∃ B : Fin r → Finset (Fin s),
      (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂)) ∧
        ∀ k : Fin r, #(B k) = a ∧ ∀ j : Fin n, (a : ℤ) ∣ ∑ i ∈ B k, z i j := by
    intro r hr
    induction r with
    | zero =>
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ r ih =>
      rcases ih (Nat.le_of_succ_le hr) with ⟨B, hBdisj, hBspec⟩
      let U : Finset (Fin s) := univ.biUnion B
      let R : Finset (Fin s) := univ \ U
      have hUcard : #U = r * a := by
        have hpdisj : ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint B :=
          fun i _ j _ hij ↦ hBdisj i j hij
        rw [card_biUnion hpdisj, sum_const_nat fun k _ ↦ (hBspec k).1, card_fin]
      have hRU : #R + #U = s := by
        simpa [R] using card_sdiff_add_card_eq_card (subset_univ U)
      have haR : egzConstant a n ≤ #R := by
        have hr_le : r ≤ egzConstant b n - 1 := by omega
        have hUle : r * a ≤ (egzConstant b n - 1) * a := Nat.mul_le_mul_right a hr_le
        omega
      let e : Fin #R ≃ R := Fintype.equivOfCardEq (by simp)
      rcases (hasEgzProperty_egzConstant a n).mono haR (fun u j ↦ (z (e u).1 j : ZMod a)) with
        ⟨I₀, hI₀card, hI₀sum⟩
      let emb : Fin #R ↪ Fin s := ⟨fun u ↦ (e u).1, Subtype.val_injective.comp e.injective⟩
      let I_new : Finset (Fin s) := I₀.map emb
      have hInew_sub : I_new ⊆ R := by
        intro i hi
        rcases mem_map.mp hi with ⟨u, _, rfl⟩
        exact (e u).2
      have hInew_disj : ∀ k : Fin r, Disjoint I_new (B k) := by
        intro k
        have hBkU : B k ⊆ U := subset_biUnion_of_mem B (mem_univ k)
        exact sdiff_disjoint.mono hInew_sub hBkU
      have hInew_card : #I_new = a := by rw [card_map, hI₀card]
      have hInew_dvd : ∀ j : Fin n, (a : ℤ) ∣ ∑ i ∈ I_new, z i j := by
        intro j
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hj := congrFun hI₀sum j
        rw [pi_sum_apply, Pi.zero_apply] at hj
        simpa [I_new, emb, sum_map, Int.cast_sum] using hj
      refine ⟨Fin.cases I_new B, ?_, ?_⟩
      · intro k₁ k₂ hk
        induction k₁ using Fin.cases with
        | zero =>
          induction k₂ using Fin.cases with
          | zero => exact (hk rfl).elim
          | succ k₂' => exact hInew_disj k₂'
        | succ k₁' =>
          induction k₂ using Fin.cases with
          | zero => exact (hInew_disj k₁').symm
          | succ k₂' => exact hBdisj k₁' k₂' fun heq ↦ hk (congrArg Fin.succ heq)
      · intro k
        refine Fin.cases ⟨hInew_card, hInew_dvd⟩ (fun k' ↦ hBspec k') k
  rcases hextract t le_rfl with ⟨B, hBdisj, hBspec⟩
  let q : Fin t → Fin n → ℤ := fun k j ↦ (∑ i ∈ B k, z i j) / (a : ℤ)
  have hq_mul : ∀ (k : Fin t) (j : Fin n), (a : ℤ) * q k j = ∑ i ∈ B k, z i j := fun k j ↦
    Int.mul_ediv_cancel' ((hBspec k).2 j)
  rcases hasEgzProperty_egzConstant b n (fun k j ↦ (q k j : ZMod b)) with ⟨J, hJcard, hJsum⟩
  have hJdvd : ∀ j : Fin n, (b : ℤ) ∣ ∑ k ∈ J, q k j := by
    intro j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hj := congrFun hJsum j
    rw [pi_sum_apply, Pi.zero_apply] at hj
    simpa [Int.cast_sum] using hj
  let I : Finset (Fin s) := J.biUnion B
  have hJdisj : (J : Set (Fin t)).PairwiseDisjoint B := fun k₁ _ k₂ _ hne ↦ hBdisj k₁ k₂ hne
  refine ⟨I, ?_, ?_⟩
  · rw [card_biUnion hJdisj, sum_const_nat fun k _ ↦ (hBspec k).1, hJcard, mul_comm]
  · ext j
    rw [pi_sum_apply, Pi.zero_apply]
    have hsum_dvd : ((a * b : ℕ) : ℤ) ∣ ∑ i ∈ I, z i j := by
      rw [sum_biUnion hJdisj]
      have hrewrite : ∑ k ∈ J, ∑ i ∈ B k, z i j = (a : ℤ) * ∑ k ∈ J, q k j := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ ↦ (hq_mul k j).symm
      rw [hrewrite, Int.natCast_mul]
      exact mul_dvd_mul_left (a : ℤ) (hJdvd j)
    have hmod0 : ((∑ i ∈ I, z i j : ℤ) : ZMod (a * b)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hsum_dvd
    simpa [Int.cast_sum, hz_mod] using hmod0

/-- **Harborth's exact value for powers of `2`**: for every `k` and dimension `n`,
`egzConstant (2 ^ k) n = (2 ^ k - 1) * 2 ^ n + 1`. -/
theorem egzConstant_two_pow (k n : ℕ) :
    egzConstant (2 ^ k) n = (2 ^ k - 1) * 2 ^ n + 1 := by
  refine le_antisymm ?_ ?_
  · induction k with
    | zero => simp
    | succ k ih =>
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have hmul := egzConstant_mul_sub_one_le h2k (by decide : 1 ≤ 2) n
      rw [egzConstant_two] at hmul
      have hge : 1 ≤ egzConstant (2 ^ k * 2) n :=
        (Nat.mul_pos h2k Nat.zero_lt_two).trans_le (le_egzConstant _ n)
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      rw [hpow]
      have hcalc : (2 ^ n + 1 - 1) * 2 ^ k + ((2 ^ k - 1) * 2 ^ n + 1 - 1) =
          (2 ^ k * 2 - 1) * 2 ^ n := by
        have hsub : 2 ^ k * 2 - 1 = 2 ^ k + (2 ^ k - 1) := by omega
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hsub, add_mul, mul_comm (2 ^ n) (2 ^ k)]
      have hih_sub : egzConstant (2 ^ k) n - 1 ≤ (2 ^ k - 1) * 2 ^ n := by omega
      have hbound : egzConstant (2 ^ k * 2) n - 1 ≤ (2 ^ k * 2 - 1) * 2 ^ n := by
        calc
          egzConstant (2 ^ k * 2) n - 1 ≤
              (2 ^ n + 1 - 1) * 2 ^ k + (egzConstant (2 ^ k) n - 1) := hmul
          _ ≤ (2 ^ n + 1 - 1) * 2 ^ k + ((2 ^ k - 1) * 2 ^ n + 1 - 1) := by
            simpa using Nat.add_le_add_left hih_sub ((2 ^ n + 1 - 1) * 2 ^ k)
          _ = (2 ^ k * 2 - 1) * 2 ^ n := hcalc
      omega
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h2k : 2 ≤ 2 ^ k := by
        calc
          2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.pos_of_ne_zero hk)
      have hlt : (2 ^ k - 1) * 2 ^ n < egzConstant (2 ^ k) n := by
        rw [lt_egzConstant_iff]
        intro h
        classical
        let e : Fin ((2 ^ k - 1) * 2 ^ n) ≃ Fin (2 ^ k - 1) × (Fin n → Bool) :=
          Fintype.equivOfCardEq (by simp)
        let z : Fin ((2 ^ k - 1) * 2 ^ n) → Fin n → ℕ :=
          fun i j ↦ if (e i).2 j then 1 else 0
        let a : Fin ((2 ^ k - 1) * 2 ^ n) → (Fin n → ZMod (2 ^ k)) :=
          fun i j ↦ (z i j : ZMod (2 ^ k))
        rcases h a with ⟨I, hIcard, hIsum⟩
        have hconst : ∀ i₁ ∈ I, ∀ i₂ ∈ I, (e i₁).2 = (e i₂).2 := by
          intro i₁ hi₁ i₂ hi₂
          ext j
          have hj := congrFun hIsum j
          rw [pi_sum_apply, Pi.zero_apply] at hj
          have hdvd : 2 ^ k ∣ ∑ i ∈ I, z i j := by
            rw [← ZMod.natCast_eq_zero_iff]
            simpa [a, Nat.cast_sum] using hj
          have hle : ∑ i ∈ I, z i j ≤ 2 ^ k := by
            calc
              ∑ i ∈ I, z i j ≤ ∑ _i ∈ I, 1 :=
                sum_le_sum fun i _ ↦ by simp only [z]; split_ifs <;> omega
              _ = #I := by simp
              _ = 2 ^ k := hIcard
          rcases eq_or_ne (∑ i ∈ I, z i j) 0 with h0 | hne0
          · have hz₁ : z i₁ j = 0 :=
              Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₁).trans h0.le)
            have hz₂ : z i₂ j = 0 :=
              Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₂).trans h0.le)
            cases h₁ : (e i₁).2 j <;> cases h₂ : (e i₂).2 j <;> simp_all [z]
          · have hge_pow : 2 ^ k ≤ ∑ i ∈ I, z i j :=
              Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hdvd
            have heq_pow : ∑ i ∈ I, z i j = 2 ^ k := le_antisymm hle hge_pow
            have hall_one : ∀ i ∈ I, z i j = 1 := by
              intro i hi
              by_contra hne1
              have hzi0 : z i j = 0 := by
                simp only [z] at hne1 ⊢
                split_ifs at hne1 ⊢ <;> omega
              have hlt_sum : ∑ u ∈ I, z u j < 2 ^ k := by
                rw [← sum_erase_add _ _ hi, hzi0, add_zero]
                calc
                  ∑ u ∈ I.erase i, z u j ≤ ∑ _u ∈ I.erase i, 1 :=
                    sum_le_sum fun u _ ↦ by simp only [z]; split_ifs <;> omega
                  _ = #(I.erase i) := by simp
                  _ < #I := card_erase_lt_of_mem hi
                  _ = 2 ^ k := hIcard
              omega
            have hz₁ := hall_one i₁ hi₁
            have hz₂ := hall_one i₂ hi₂
            cases h₁ : (e i₁).2 j <;> cases h₂ : (e i₂).2 j <;> simp_all [z]
        have hIpos : 0 < #I := by rw [hIcard]; positivity
        rcases card_pos.mp hIpos with ⟨i₀, hi₀⟩
        let f : {i // i ∈ I} → Fin (2 ^ k - 1) := fun x ↦ (e x.1).1
        have hf : Function.Injective f := by
          rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfx
          simp only [f] at hfx
          have h₂ : (e x₁).2 = (e x₂).2 := (hconst x₁ hx₁ i₀ hi₀).trans (hconst x₂ hx₂ i₀ hi₀).symm
          have hex : e x₁ = e x₂ := Prod.ext hfx h₂
          exact Subtype.ext (e.injective hex)
        have hcard_le : #I ≤ 2 ^ k - 1 := by
          simpa using Fintype.card_le_of_injective f hf
        omega
      omega

/-- **Normalized subadditivity of `(egzConstant m n - 1) / m`**: for `a ≥ 1` and `b ≥ 1`,
`((egzConstant (a * b) n - 1) : ℝ) / (a * b) ≤ ((egzConstant a n - 1) : ℝ) / a +
  ((egzConstant b n - 1) : ℝ) / b`. -/
theorem egzConstant_sub_one_div_mul_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) :
    ((egzConstant (a * b) n - 1 : ℕ) : ℝ) / ((a * b : ℕ) : ℝ) ≤
      ((egzConstant a n - 1 : ℕ) : ℝ) / (a : ℝ) +
        ((egzConstant b n - 1 : ℕ) : ℝ) / (b : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hmul : ((egzConstant (a * b) n - 1 : ℕ) : ℝ) ≤
      ((egzConstant b n - 1 : ℕ) : ℝ) * (a : ℝ) + ((egzConstant a n - 1 : ℕ) : ℝ) := by
    exact_mod_cast egzConstant_mul_sub_one_le ha hb n
  have hle_num : ((egzConstant (a * b) n - 1 : ℕ) : ℝ) ≤
      ((egzConstant a n - 1 : ℕ) : ℝ) * (b : ℝ) + (a : ℝ) * ((egzConstant b n - 1 : ℕ) : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ ((egzConstant a n - 1 : ℕ) : ℝ) := by positivity
    nlinarith
  rw [div_add_div _ _ ha_pos.ne' hb_pos.ne', Nat.cast_mul]
  exact div_le_div_of_nonneg_right hle_num (mul_pos ha_pos hb_pos).le

/-- **Prime-power bound**: for every prime `p`, exponent `k`, and dimension `n`,
`((egzConstant (p ^ k) n - 1) : ℝ) / (p ^ k) ≤ ((egzConstant p n - 1) : ℝ) / (p - 1)`. -/
theorem egzConstant_pow_sub_one_div_le {p : ℕ} (hp : p.Prime) (k n : ℕ) :
    ((egzConstant (p ^ k) n - 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) ≤
      ((egzConstant p n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1_pos : 0 < p - 1 := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_rpos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by positivity
  have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hp.one_le
  induction k with
  | zero =>
    simp only [pow_zero, egzConstant_one_left, le_refl, tsub_eq_zero_of_le, CharP.cast_eq_zero,
      Nat.cast_one, div_one]
    positivity
  | succ k ih =>
    have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by positivity
    have hmul : ((egzConstant (p ^ k * p) n - 1 : ℕ) : ℝ) ≤
        ((egzConstant p n - 1 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) +
          ((egzConstant (p ^ k) n - 1 : ℕ) : ℝ) := by
      exact_mod_cast egzConstant_mul_sub_one_le hpk1 hp.one_le n
    rw [pow_succ]
    calc
      ((egzConstant (p ^ k * p) n - 1 : ℕ) : ℝ) / ((p ^ k * p : ℕ) : ℝ) ≤
          (((egzConstant p n - 1 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) +
            ((egzConstant (p ^ k) n - 1 : ℕ) : ℝ)) / (((p ^ k : ℕ) : ℝ) * (p : ℝ)) := by
        rw [Nat.cast_mul]
        exact div_le_div_of_nonneg_right hmul (mul_pos hpk_pos hp_pos).le
      _ = ((egzConstant p n - 1 : ℕ) : ℝ) / (p : ℝ) +
            (((egzConstant (p ^ k) n - 1 : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ)) / (p : ℝ) := by
        field_simp
      _ ≤ ((egzConstant p n - 1 : ℕ) : ℝ) / (p : ℝ) +
            (((egzConstant p n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) / (p : ℝ) := by
        gcongr
      _ = ((egzConstant p n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [hp1_cast]
        have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := by rw [← hp1_cast]; exact hp1_rpos.ne'
        field_simp
        ring

private lemma egzConstant_prod_sub_one_div_le {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, 1 ≤ f i) (n : ℕ) :
    ((egzConstant (∏ i ∈ S, f i) n - 1 : ℕ) : ℝ) / ((∏ i ∈ S, f i : ℕ) : ℝ) ≤
      ∑ i ∈ S, ((egzConstant (f i) n - 1 : ℕ) : ℝ) / (f i : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hfa : 1 ≤ f a := hf a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 1 ≤ f i := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have hprod : 1 ≤ ∏ i ∈ s, f i := one_le_prod hfs
    linarith [egzConstant_sub_one_div_mul_le hfa hprod n, ih hfs]

/-- **Fox–Sauermann prime-factor reduction**: for every integer `m ≥ 2` and dimension `n`,
`(egzConstant m n : ℝ) < m * ∑ p ∈ m.primeFactors, (egzConstant p n : ℝ) / (p - 1)`. -/
theorem egzConstant_lt_mul_sum_primeFactors {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (egzConstant m n : ℝ) <
      (m : ℝ) * ∑ p ∈ m.primeFactors, (egzConstant p n : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  have hm_ne_zero : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_egz : 1 ≤ egzConstant m n := (by omega : 1 ≤ m).trans (le_egzConstant m n)
  have hprod_eq : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
    (Nat.prod_primeFactors_pow_factorization hm_ne_zero).symm
  have hf_one : ∀ p ∈ m.primeFactors, 1 ≤ p ^ (m.factorization p) := by
    intro p hp
    exact Nat.one_le_pow _ p (Nat.prime_of_mem_primeFactors hp).pos
  have hstep1 : ((egzConstant m n - 1 : ℕ) : ℝ) / (m : ℝ) ≤
      ∑ p ∈ m.primeFactors, ((egzConstant p n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    calc
      ((egzConstant m n - 1 : ℕ) : ℝ) / (m : ℝ) =
          ((egzConstant (∏ p ∈ m.primeFactors, p ^ (m.factorization p)) n - 1 : ℕ) : ℝ) /
            ((∏ p ∈ m.primeFactors, p ^ (m.factorization p) : ℕ) : ℝ) := by
        rw [hprod_eq]
      _ ≤ ∑ p ∈ m.primeFactors,
            ((egzConstant (p ^ (m.factorization p)) n - 1 : ℕ) : ℝ) /
              ((p ^ (m.factorization p) : ℕ) : ℝ) :=
        egzConstant_prod_sub_one_div_le m.primeFactors _ hf_one n
      _ ≤ ∑ p ∈ m.primeFactors, ((egzConstant p n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) :=
        sum_le_sum fun p hp ↦
          egzConstant_pow_sub_one_div_le (Nat.prime_of_mem_primeFactors hp) (m.factorization p) n
  have hstep2 : (egzConstant m n : ℝ) - 1 ≤
      (m : ℝ) * (∑ p ∈ m.primeFactors, (egzConstant p n : ℝ) / ((p - 1 : ℕ) : ℝ)) -
        (m : ℝ) * (∑ p ∈ m.primeFactors, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    have hmul := (div_le_iff₀ hm_pos).mp hstep1
    rw [Nat.cast_sub hm_egz, Nat.cast_one] at hmul
    have hsum_eq : ∑ p ∈ m.primeFactors, ((egzConstant p n - 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) =
        (∑ p ∈ m.primeFactors, (egzConstant p n : ℝ) / ((p - 1 : ℕ) : ℝ)) -
          ∑ p ∈ m.primeFactors, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun p hp ↦ ?_
      have hp_egz : 1 ≤ egzConstant p n :=
        (Nat.prime_of_mem_primeFactors hp).one_le.trans (le_egzConstant p n)
      rw [Nat.cast_sub hp_egz, Nat.cast_one, sub_div]
    linarith [hmul, congrArg ((m : ℝ) * ·) hsum_eq]
  let p₀ : ℕ := m.minFac
  have hp₀_prime : p₀.Prime := Nat.minFac_prime (by omega)
  have hp₀_mem : p₀ ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp₀_prime, Nat.minFac_dvd m, hm_ne_zero⟩
  have hp₀_le : p₀ ≤ m := Nat.minFac_le (by omega)
  have hp₀_two : 2 ≤ p₀ := hp₀_prime.two_le
  have hp₀_sub_pos : (0 : ℝ) < ((p₀ - 1 : ℕ) : ℝ) := by
    have : 0 < p₀ - 1 := by omega
    positivity
  have hp₀_sub_lt : ((p₀ - 1 : ℕ) : ℝ) < (m : ℝ) := by
    have : p₀ - 1 < m := by omega
    exact_mod_cast this
  have hgt_one : 1 < (m : ℝ) * ∑ p ∈ m.primeFactors, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    have hsingle : (1 : ℝ) / ((p₀ - 1 : ℕ) : ℝ) ≤
        ∑ p ∈ m.primeFactors, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) :=
      single_le_sum (f := fun p : ℕ ↦ (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
        (fun p _ ↦ by positivity) hp₀_mem
    calc
      (1 : ℝ) < (m : ℝ) / ((p₀ - 1 : ℕ) : ℝ) := (one_lt_div hp₀_sub_pos).mpr hp₀_sub_lt
      _ = (m : ℝ) * ((1 : ℝ) / ((p₀ - 1 : ℕ) : ℝ)) := (mul_one_div _ _).symm
      _ ≤ (m : ℝ) * ∑ p ∈ m.primeFactors, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hsingle hm_pos.le
  linarith

/-! ### 5. Uniform exponential-base open question -/

/-- **Uniform exponential-base question for Erdős–Ginzburg–Ziv constants**: asks whether there
exists an absolute constant `c > 0` such that for every integer `m ≥ 2` there exists `D > 0` with
`(egzConstant m n : ℝ) ≤ D * c ^ n` for all dimensions `n`. -/
def erdosGinzburgZivUniformBaseQuestion : Prop :=
  ∃ c > 0, ∀ m : ℕ, 2 ≤ m → ∃ D > 0, ∀ n : ℕ, (egzConstant m n : ℝ) ≤ D * c ^ n

/-- Definitional unfolding of `erdosGinzburgZivUniformBaseQuestion`. -/
theorem erdosGinzburgZivUniformBaseQuestion_def :
    erdosGinzburgZivUniformBaseQuestion =
      (∃ c > 0, ∀ m : ℕ, 2 ≤ m → ∃ D > 0, ∀ n : ℕ, (egzConstant m n : ℝ) ≤ D * c ^ n) := by
  rfl

end Papers.arxiv_2302_14737
