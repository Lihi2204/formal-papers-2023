module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permanent

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Papers.arxiv_2302_11476.Alexandrov

/-!
# The Egorychev–Falikman Theorem (van der Waerden Permanent Conjecture)

Complete unconditional proof of the Egorychev–Falikman theorem (`permanent_ge_factorial_div_pow`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): every `n × n` real
doubly stochastic matrix satisfies `n! / n^n ≤ A.permanent`.

The proof combines compactness of the Birkhoff polytope, full indecomposability of minimal-permanent
matrices (via strong induction and Hall's Marriage Theorem), London's lemma (via first-order
optimality and Farkas' lemma from `CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`),
and Frobenius column averaging powered by Alexandrov's permanent inequality (`Alexandrov.lean`).
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter Matrix
open scoped BigOperators

/-! ### Egorychev–Falikman Theorem (van der Waerden Conjecture) -/

section EgorychevFalikman

/-- Strict binomial inequality `n.choose k * k^k * (n - k)^(n - k) < n^n` for `1 ≤ k < n`. -/
private theorem choose_mul_pow_mul_pow_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) < (n : ℝ) ^ n := by
  have hnat : n.choose k * k ^ k * (n - k) ^ (n - k) < n ^ n := by
    have hbin : n ^ n = ∑ j ∈ Finset.range (n + 1), n.choose j * k ^ j * (n - k) ^ (n - j) := by
      have hn_eq : k + (n - k) = n := by omega
      calc n ^ n = (k + (n - k)) ^ n := by rw [hn_eq]
        _ = ∑ j ∈ Finset.range (n + 1), k ^ j * (n - k) ^ (n - j) * n.choose j := add_pow ..
        _ = ∑ j ∈ Finset.range (n + 1), n.choose j * k ^ j * (n - k) ^ (n - j) :=
            Finset.sum_congr rfl fun j _ => by ring
    rw [hbin]
    have h0mem : 0 ∈ Finset.range (n + 1) := mem_range.mpr (by omega)
    have hkmem : k ∈ Finset.range (n + 1) := mem_range.mpr (by omega)
    have hne : (0 : ℕ) ≠ k := by omega
    have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset hsub (f :=
      fun j => n.choose j * k ^ j * (n - k) ^ (n - j))
    rw [Finset.sum_pair hne] at hle
    have h0pos : 0 < n.choose 0 * k ^ 0 * (n - k) ^ (n - 0) := by
      simp only [Nat.choose_zero_right, pow_zero, mul_one, one_mul, Nat.sub_zero]
      exact Nat.pow_pos (by omega)
    omega
  exact_mod_cast hnat

/-- The uniform doubly stochastic matrix `J_n = (1 / n) • 1_all` and its permanent `n! / n^n`. -/
private noncomputable def uniformDS (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ => (n : ℝ)⁻¹

private theorem uniformDS_mem {n : ℕ} (hn : 1 ≤ n) :
    uniformDS n ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_sum]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine ⟨fun _ _ => by simp [uniformDS], fun _ => ?_, fun _ => ?_⟩ <;>
    simp [uniformDS, hn0]

private theorem permanent_uniformDS (n : ℕ) :
    (uniformDS n).permanent = (n.factorial : ℝ) / (n : ℝ) ^ n := by
  simp only [Matrix.permanent, uniformDS, Matrix.of_apply, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_const, Fintype.card_perm, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

/-- Compactness of `doublyStochastic ℝ (Fin n)`. -/
private theorem isCompact_doublyStochastic (n : ℕ) :
    IsCompact (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆ box := fun A hA => by
    intro i _ j _
    exact ⟨nonneg_of_mem_doublyStochastic hA, le_one_of_mem_doublyStochastic hA⟩
  have hclosed : IsClosed (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have hEq : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) =
        (⋂ i, ⋂ j, {A : Matrix (Fin n) (Fin n) ℝ | 0 ≤ A i j}) ∩
        (⋂ i, {A : Matrix (Fin n) (Fin n) ℝ | ∑ j, A i j = 1}) ∩
        (⋂ j, {A : Matrix (Fin n) (Fin n) ℝ | ∑ i, A i j = 1}) := by
      ext A
      simp [SetLike.mem_coe, mem_doublyStochastic_iff_sum, and_assoc]
    rw [hEq]
    have hEntry : ∀ i j : Fin n, Continuous fun A : Matrix (Fin n) (Fin n) ℝ => A i j := fun i j =>
      (continuous_apply j).comp (continuous_apply i)
    refine ((isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le continuous_const (hEntry i j)).inter
      (isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

/-- **Egorychev–Falikman theorem (van der Waerden's permanent conjecture, 1981)**:
Every `n × n` doubly stochastic real matrix has permanent at least `n! / n^n`. -/
theorem permanent_ge_factorial_div_pow :
    ∀ (n : ℕ) {A : Matrix (Fin n) (Fin n) ℝ},
      A ∈ doublyStochastic ℝ (Fin n) →
      (n.factorial : ℝ) / (n : ℝ) ^ n ≤ A.permanent := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A₀ hA₀
    rcases n with _ | _ | m
    · simp [Matrix.permanent]
    · simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_one, div_one]
      have h1 : A₀ 0 0 = 1 := by
        have := sum_row_of_mem_doublyStochastic hA₀ 0
        rwa [Fin.sum_univ_one] at this
      have hp : A₀.permanent = A₀ 0 0 := by rw [Matrix.permanent]; simp
      linarith
    -- Now `n = m + 2 ≥ 2`. Pick a doubly stochastic minimizer `A` of `permanent` that also
    -- minimizes `frobSq A = ∑ i, ∑ j, (A i j)^2`.
    let N := m + 2
    have hDS_ne : (doublyStochastic ℝ (Fin N) : Set (Matrix (Fin N) (Fin N) ℝ)).Nonempty :=
      ⟨A₀, hA₀⟩
    obtain ⟨A₁, hA₁_mem, hA₁_min⟩ :=
      (isCompact_doublyStochastic N).exists_isMinOn hDS_ne continuous_permanent.continuousOn
    let Mmin : Set (Matrix (Fin N) (Fin N) ℝ) :=
      {B | B ∈ doublyStochastic ℝ (Fin N) ∧ B.permanent = A₁.permanent}
    have hMmin_compact : IsCompact Mmin := by
      refine (isCompact_doublyStochastic N).of_isClosed_subset ?_ (fun _ h => h.1)
      exact (isCompact_doublyStochastic N).isClosed.inter
        (isClosed_eq continuous_permanent continuous_const)
    let frobSq (B : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ i, ∑ j, (B i j) ^ 2
    have hfrob_cont : Continuous frobSq := by
      unfold frobSq
      fun_prop
    obtain ⟨A, hA_Mmin, hA_frob⟩ :=
      hMmin_compact.exists_isMinOn ⟨A₁, hA₁_mem, rfl⟩ hfrob_cont.continuousOn
    have hA_mem : A ∈ doublyStochastic ℝ (Fin N) := hA_Mmin.1
    have hA_min : ∀ B ∈ doublyStochastic ℝ (Fin N), A.permanent ≤ B.permanent := fun B hB =>
      hA_Mmin.2.symm ▸ hA₁_min hB
    suffices hA_eq : (N.factorial : ℝ) / (N : ℝ) ^ N ≤ A.permanent from
      hA_eq.trans (hA_min A₀ hA₀)
    have hA_le_unif : A.permanent ≤ (N.factorial : ℝ) / (N : ℝ) ^ N := by
      rw [← permanent_uniformDS N]
      exact hA_min (uniformDS N) (uniformDS_mem (by omega))
    -- Step 1: Full indecomposability: no `k × (N - k)` zero block (`1 ≤ k < N`).
    have hfull_indec : ∀ (S T : Finset (Fin N)), 1 ≤ S.card → S.card < N →
        T.card = N - S.card → ∃ i ∈ S, ∃ j ∈ T, 0 < A i j := by
      intro S T hS1 hSN hTcard
      by_contra hzero
      push Not at hzero
      have hST0 : ∀ i ∈ S, ∀ j ∈ T, A i j = 0 := fun i hi j hj =>
        le_antisymm (hzero i hi j hj) (nonneg_of_mem_doublyStochastic hA_mem)
      have hTc_card : Tᶜ.card = S.card := by
        have := Finset.card_compl_add_card T; simp only [Fintype.card_fin] at this; omega
      have hSc_card : Sᶜ.card = T.card := by
        have := Finset.card_compl_add_card S; simp only [Fintype.card_fin] at this; omega
      -- Since `A = 0` on `S × T`, sum over `S × Tᶜ` is `|S| = |Tᶜ|`, forcing `A = 0` on `Sᶜ × Tᶜ`.
      have hsum_STc : ∑ i ∈ S, ∑ j ∈ Tᶜ, A i j = (S.card : ℝ) := by
        have h1 : ∀ i ∈ S, ∑ j ∈ Tᶜ, A i j = 1 := fun i hi => by
          have htot := sum_row_of_mem_doublyStochastic hA_mem i
          rw [← Finset.sum_compl_add_sum T (fun j => A i j),
            Finset.sum_eq_zero (fun j hj => hST0 i hi j hj), add_zero] at htot
          exact htot
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_ScTc : ∑ i ∈ Sᶜ, ∑ j ∈ Tᶜ, A i j = 0 := by
        have htot : ∑ j ∈ Tᶜ, ∑ i : Fin N, A i j = (Tᶜ.card : ℝ) := by
          simp [sum_col_of_mem_doublyStochastic hA_mem]
        have hsplit : ∑ j ∈ Tᶜ, ∑ i : Fin N, A i j =
            (∑ i ∈ Sᶜ, ∑ j ∈ Tᶜ, A i j) + (∑ i ∈ S, ∑ j ∈ Tᶜ, A i j) := by
          rw [Finset.sum_comm, ← Finset.sum_compl_add_sum S (fun i => ∑ j ∈ Tᶜ, A i j)]
        rw [hsplit, hsum_STc, hTc_card] at htot
        linarith
      have hScTc0 : ∀ i ∈ Sᶜ, ∀ j ∈ Tᶜ, A i j = 0 := by
        intro i hi j hj
        have hrow0 : ∑ j' ∈ Tᶜ, A i j' = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
            Finset.sum_nonneg fun j' _ => nonneg_of_mem_doublyStochastic hA_mem).mp
            hsum_ScTc i hi
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
          nonneg_of_mem_doublyStochastic hA_mem).mp hrow0 j hj
      -- Form the two diagonal doubly stochastic blocks `A₁` (`k × k`) and `A₂` (`(N - k) × (N -
      -- k)`).
      set k := S.card
      let eS : Fin k ≃ {i // i ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let eTc : Fin k ≃ {j // j ∈ Tᶜ} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTc_card])).symm
      let eSc : Fin (N - k) ≃ {i // i ∈ Sᶜ} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSc_card, hTcard])).symm
      let eT : Fin (N - k) ≃ {j // j ∈ T} :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
      let B₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r c => A (eS r).1 (eTc c).1
      let B₂ : Matrix (Fin (N - k)) (Fin (N - k)) ℝ := Matrix.of fun r c => A (eSc r).1 (eT c).1
      have hB₁_DS : B₁ ∈ doublyStochastic ℝ (Fin k) := by
        rw [mem_doublyStochastic_iff_sum]
        refine ⟨fun _ _ => nonneg_of_mem_doublyStochastic hA_mem, fun r => ?_, fun c => ?_⟩
        · simp only [B₁, Matrix.of_apply]
          rw [Fintype.sum_equiv eTc _ (fun j : {j // j ∈ Tᶜ} => A (eS r).1 j.1) (fun _ => rfl),
            Finset.sum_coe_sort Tᶜ]
          have htot := sum_row_of_mem_doublyStochastic hA_mem (eS r).1
          rw [← Finset.sum_compl_add_sum T, Finset.sum_eq_zero fun j hj => hST0 _ (eS r).2 j hj,
            add_zero] at htot
          exact htot
        · simp only [B₁, Matrix.of_apply]
          rw [Fintype.sum_equiv eS _ (fun i : {i // i ∈ S} => A i.1 (eTc c).1) (fun _ => rfl),
            Finset.sum_coe_sort (f := fun i : Fin N => A i (eTc c).1) S]
          have htot := sum_col_of_mem_doublyStochastic hA_mem (eTc c).1
          rw [← Finset.sum_compl_add_sum S,
            Finset.sum_eq_zero fun i hi => hScTc0 i hi _ (eTc c).2, zero_add] at htot
          exact htot
      have hB₂_DS : B₂ ∈ doublyStochastic ℝ (Fin (N - k)) := by
        rw [mem_doublyStochastic_iff_sum]
        refine ⟨fun _ _ => nonneg_of_mem_doublyStochastic hA_mem, fun r => ?_, fun c => ?_⟩
        · simp only [B₂, Matrix.of_apply]
          rw [Fintype.sum_equiv eT _ (fun j : {j // j ∈ T} => A (eSc r).1 j.1) (fun _ => rfl),
            Finset.sum_coe_sort (f := fun j : Fin N => A (eSc r).1 j) T]
          have htot := sum_row_of_mem_doublyStochastic hA_mem (eSc r).1
          rw [← Finset.sum_compl_add_sum T,
            Finset.sum_eq_zero fun j hj => hScTc0 _ (eSc r).2 j hj, zero_add] at htot
          exact htot
        · simp only [B₂, Matrix.of_apply]
          rw [Fintype.sum_equiv eSc _ (fun i : {i // i ∈ Sᶜ} => A i.1 (eT c).1) (fun _ => rfl),
            Finset.sum_coe_sort (f := fun i : Fin N => A i (eT c).1) Sᶜ]
          have htot := sum_col_of_mem_doublyStochastic hA_mem (eT c).1
          rw [← Finset.sum_compl_add_sum S,
            Finset.sum_eq_zero fun i hi => hST0 i hi _ (eT c).2, add_zero] at htot
          exact htot
      -- `B₁.permanent * B₂.permanent ≤ A.permanent` (injective embedding of block permutations).
      have hperm_prod_le : B₁.permanent * B₂.permanent ≤ A.permanent := by
        rw [Matrix.permanent, Matrix.permanent, Matrix.permanent, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        let eRow : Fin k ⊕ Fin (N - k) ≃ Fin N :=
          (Equiv.sumCongr eS eSc).trans
            { toFun := Sum.elim Subtype.val Subtype.val
              invFun := fun i => if h : i ∈ S then Sum.inl ⟨i, h⟩
                else Sum.inr ⟨i, Finset.mem_compl.mpr h⟩
              left_inv := fun x => by
                rcases x with ⟨i, hi⟩ | ⟨i, hi⟩
                · simp [hi]
                · simp [Finset.mem_compl.mp hi]
              right_inv := fun i => by by_cases h : i ∈ S <;> simp [h] }
        let eCol : Fin k ⊕ Fin (N - k) ≃ Fin N :=
          (Equiv.sumCongr eTc eT).trans
            { toFun := Sum.elim Subtype.val Subtype.val
              invFun := fun j => if h : j ∈ Tᶜ then Sum.inl ⟨j, h⟩
                else Sum.inr ⟨j, by simpa using h⟩
              left_inv := fun x => by
                rcases x with ⟨j, hj⟩ | ⟨j, hj⟩
                · simp [hj]
                · simp [show j ∉ Tᶜ by simpa using hj]
              right_inv := fun j => by by_cases h : j ∈ Tᶜ <;> simp [h] }
        let emb : Equiv.Perm (Fin k) × Equiv.Perm (Fin (N - k)) → Equiv.Perm (Fin N) :=
          fun p => (eCol.symm.trans (Equiv.sumCongr p.1 p.2)).trans eRow
        have hemb_inj : Function.Injective emb := by
          intro ⟨σ₁, τ₁⟩ ⟨σ₂, τ₂⟩ h
          have hsum : Equiv.sumCongr σ₁ τ₁ = Equiv.sumCongr σ₂ τ₂ := by
            ext x
            have hx := congrArg (fun f : Equiv.Perm (Fin N) => eRow.symm (f (eCol x))) h
            simpa [emb] using hx
          refine Prod.ext (Equiv.ext fun r => ?_) (Equiv.ext fun r => ?_)
          · have := congrArg (fun f => f (Sum.inl r)) hsum; simpa using this
          · have := congrArg (fun f => f (Sum.inr r)) hsum; simpa using this
        have hterm : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin (N - k)),
            (∏ r : Fin k, B₁ (p.1 r) r) * (∏ r : Fin (N - k), B₂ (p.2 r) r) =
              ∏ j : Fin N, A (emb p j) j := fun ⟨σ, τ⟩ => by
          rw [← eCol.prod_comp, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun r _ => ?_
            have hmem : (eTc r).1 ∉ T := Finset.mem_compl.mp (eTc r).2
            simp [B₁, emb, eRow, eCol, hmem]
          · refine Finset.prod_congr rfl fun r _ => ?_
            have hmem : (eT r).1 ∈ T := (eT r).2
            simp [B₂, emb, eRow, eCol, hmem]
        calc ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin (N - k)),
                (∏ r, B₁ (p.1 r) r) * (∏ r, B₂ (p.2 r) r)
            = ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin (N - k)),
                ∏ j : Fin N, A (emb p j) j := Finset.sum_congr rfl fun p _ => hterm p
          _ = ∑ σ ∈ Finset.univ.image emb, ∏ j : Fin N, A (σ j) j :=
                (Finset.sum_image (f := fun σ : Equiv.Perm (Fin N) => ∏ j : Fin N, A (σ j) j)
                  fun _ _ _ _ h => hemb_inj h).symm
          _ ≤ ∑ σ : Equiv.Perm (Fin N), ∏ j : Fin N, A (σ j) j :=
                Finset.sum_le_univ_sum_of_nonneg fun σ =>
                  Finset.prod_nonneg fun j _ => nonneg_of_mem_doublyStochastic hA_mem
      have hIH1 := ih k hSN hB₁_DS
      have hIH2 := ih (N - k) (by omega) hB₂_DS
      have hstrict : (N.factorial : ℝ) / (N : ℝ) ^ N <
          ((k.factorial : ℝ) / (k : ℝ) ^ k) *
            (((N - k).factorial : ℝ) / ((N - k : ℕ) : ℝ) ^ (N - k)) := by
        have hch := choose_mul_pow_mul_pow_lt hS1 hSN
        have hfac : (N.factorial : ℝ) =
            (N.choose k : ℝ) * (k.factorial : ℝ) * ((N - k).factorial : ℝ) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hSN.le).symm
        have hpos1 : (0 : ℝ) < (k : ℝ) ^ k := by positivity
        have hpos2 : (0 : ℝ) < ((N - k : ℕ) : ℝ) ^ (N - k) := by
          have : 0 < N - k := by omega
          positivity
        have hpos3 : (0 : ℝ) < (N : ℝ) ^ N := by positivity
        rw [div_mul_div_comm, div_lt_div_iff₀ hpos3 (mul_pos hpos1 hpos2), hfac]
        have hkf : (0 : ℝ) < (k.factorial : ℝ) * ((N - k).factorial : ℝ) := by positivity
        nlinarith
      have hB₁_nn : 0 ≤ B₁.permanent :=
        Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
          nonneg_of_mem_doublyStochastic hB₁_DS
      have hprod_ge : ((k.factorial : ℝ) / (k : ℝ) ^ k) *
          (((N - k).factorial : ℝ) / ((N - k : ℕ) : ℝ) ^ (N - k)) ≤ A.permanent :=
        (mul_le_mul hIH1 hIH2 (by positivity) hB₁_nn).trans hperm_prod_le
      linarith
    -- Corollary of full indecomposability: `A.permanent > 0` (via Hall's Marriage Theorem).
    have hA_perm_pos : 0 < A.permanent := by
      let nbr : Fin N → Finset (Fin N) := fun i => Finset.univ.filter fun j => 0 < A i j
      have hhall : ∀ S : Finset (Fin N), S.card ≤ (S.biUnion nbr).card := by
        intro S
        rcases Nat.eq_zero_or_pos S.card with h0 | hpos
        · omega
        · by_cases hSN : S.card = N
          · have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hSN)
            subst hSu
            have hbu : (Finset.univ.biUnion nbr) = Finset.univ := by
              ext j
              simp only [mem_biUnion, mem_univ, true_and, iff_true, nbr, mem_filter]
              by_contra hall; push Not at hall
              have h0 : ∑ i, A i j = 0 := Finset.sum_eq_zero fun i _ =>
                le_antisymm (hall i) (nonneg_of_mem_doublyStochastic hA_mem)
              linarith [sum_col_of_mem_doublyStochastic hA_mem j]
            rw [hbu]
          · have hlt : S.card < N := lt_of_le_of_ne (by simpa using S.card_le_univ) hSN
            by_contra hlt_nbr
            push Not at hlt_nbr
            have hcomp : N - S.card ≤ (S.biUnion nbr)ᶜ.card := by
              have := Finset.card_compl_add_card (S.biUnion nbr)
              simp only [Fintype.card_fin] at this; omega
            obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcomp
            obtain ⟨i, hiS, j, hjT, hij⟩ := hfull_indec S T hpos hlt hTcard
            have hjmem : j ∈ S.biUnion nbr :=
              mem_biUnion.mpr ⟨i, hiS, mem_filter.mpr ⟨mem_univ j, hij⟩⟩
            exact (mem_compl.mp (hTsub hjT)) hjmem
      obtain ⟨f, hfinj, hfmem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hhall
      let σ : Equiv.Perm (Fin N) :=
        (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)).symm
      have hterm_pos : 0 < ∏ j : Fin N, A (σ j) j := by
        refine Finset.prod_pos fun j _ => ?_
        have hmem := hfmem (σ j)
        simp only [nbr, mem_filter, mem_univ, true_and] at hmem
        have hfj : f (σ j) = j :=
          (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)).apply_symm_apply j
        rwa [hfj] at hmem
      rw [Matrix.permanent]
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin N) => ∏ j : Fin N, A (τ j) j)
          (fun τ _ => Finset.prod_nonneg fun j _ => nonneg_of_mem_doublyStochastic hA_mem)
          (mem_univ σ))
    -- Step 2: First-order optimality: `∀ B ∈ doublyStochastic, N * A.permanent ≤ ∑ i, ∑ j, B i j *
    -- M i j`.
    let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => perMinor A i j
    have hfirst_order : ∀ B ∈ doublyStochastic ℝ (Fin N),
        (N : ℝ) * A.permanent ≤ ∑ i, ∑ j, B i j * M i j := by
      intro B hB
      let g : ℝ → ℝ := fun t => (A + t • (B - A)).permanent
      have hderiv := hasDerivAt_permanent_add_smul A (B - A)
      have hmin_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, g 0 ≤ g t := by
        intro t ht
        have hmem : A + t • (B - A) ∈ doublyStochastic ℝ (Fin N) := by
          have hcomb : A + t • (B - A) = (1 - t) • A + t • B := by
            ext i j; simp; ring
          rw [hcomb]
          exact convex_doublyStochastic hA_mem hB (by linarith [ht.2]) ht.1 (by ring)
        simpa [g] using hA_min _ hmem
      have hd_nonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (B - A) i j * perMinor A i j := by
        by_contra hneg
        push Not at hneg
        have htend := hderiv.tendsto_slope_zero_right
        have hneg_ev := htend.eventually (gt_mem_nhds hneg)
        have hIoo : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 :=
          Ioo_mem_nhdsGT (by norm_num)
        obtain ⟨t, ht_neg, ht_oo⟩ := (hneg_ev.and hIoo).exists
        have hge := hmin_ge t ⟨ht_oo.1.le, ht_oo.2.le⟩
        simp only [zero_add, smul_eq_mul] at ht_neg
        have hnn : 0 ≤ t⁻¹ * (g t - g 0) :=
          mul_nonneg (inv_nonneg.mpr ht_oo.1.le) (sub_nonneg.mpr hge)
        simp only [g] at hnn
        linarith
      have hA_laplace : ∑ i : Fin N, ∑ j : Fin N, A i j * perMinor A i j =
          (N : ℝ) * A.permanent := by
        calc ∑ i : Fin N, ∑ j : Fin N, A i j * perMinor A i j
            = ∑ i : Fin N, A.permanent :=
              Finset.sum_congr rfl fun i _ => (permanent_eq_sum_row A i).symm
          _ = (N : ℝ) * A.permanent := by simp [nsmul_eq_mul]
      have hsplit : ∑ i : Fin N, ∑ j : Fin N, (B - A) i j * perMinor A i j =
          (∑ i, ∑ j, B i j * M i j) - (N : ℝ) * A.permanent := by
        rw [← hA_laplace]
        simp only [M, Matrix.of_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
      linarith
    -- Step 3: Farkas' lemma (`CslibFrontier`) gives `u, v` with `u i + v j ≤ M i j` and
    -- `∑ u + ∑ v ≥ N * A.permanent`.
    let L : Matrix ((Fin N × Fin N) ⊕ Unit) (Fin N ⊕ Fin N) ℝ :=
      Matrix.of fun row col =>
        match row, col with
        | Sum.inl (i, j), Sum.inl i' => if i = i' then 1 else 0
        | Sum.inl (i, j), Sum.inr j' => if j = j' then 1 else 0
        | Sum.inr (), _ => -1
    let rhsF : (Fin N × Fin N) ⊕ Unit → ℝ :=
      Sum.elim (fun p => M p.1 p.2) (fun _ => -((N : ℝ) * A.permanent))
    have hfarkas : ∃ x : Fin N ⊕ Fin N → ℝ, L *ᵥ x ≤ rhsF := by
      rw [Matrix.exists_mulVec_le_iff]
      intro y hy hyL
      let c := y (Sum.inr ())
      have hc : 0 ≤ c := hy (Sum.inr ())
      have hrowY : ∀ i : Fin N, ∑ j : Fin N, y (Sum.inl (i, j)) = c := by
        intro i
        have hi := congrFun hyL (Sum.inl i)
        simp only [Matrix.vecMul, dotProduct, L, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
          mul_neg, Pi.zero_apply] at hi
        have hcollapse : (∑ x : Fin N, ∑ x_1 : Fin N, if x = i then y (Sum.inl (x, x_1)) else 0) =
            ∑ j : Fin N, y (Sum.inl (i, j)) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hbi; simp [hbi]
          · intro h; exact absurd (mem_univ i) h
        rw [hcollapse] at hi
        linarith
      have hcolY : ∀ j : Fin N, ∑ i : Fin N, y (Sum.inl (i, j)) = c := by
        intro j
        have hj := congrFun hyL (Sum.inr j)
        simp only [Matrix.vecMul, dotProduct, L, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_prod_type, Fintype.sum_unique, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', mem_univ, ite_true, mul_neg, Pi.zero_apply] at hj
        linarith
      have hdot : y ⬝ᵥ rhsF =
          (∑ i : Fin N, ∑ j : Fin N, y (Sum.inl (i, j)) * M i j) - c * ((N : ℝ) * A.permanent) := by
        simp only [dotProduct, rhsF, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, c]
        ring
      rw [hdot]
      rcases eq_or_lt_of_le hc with hc0 | hcpos
      · have hY0 : ∀ i j : Fin N, y (Sum.inl (i, j)) = 0 := fun i j =>
          (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hy (Sum.inl (i, j'))).mp
            (by rw [hrowY i, ← hc0]) j (mem_univ j)
        simp [hY0, ← hc0]
      · let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => y (Sum.inl (i, j)) / c
        have hB_DS : B ∈ doublyStochastic ℝ (Fin N) := by
          rw [mem_doublyStochastic_iff_sum]
          refine ⟨fun i j => div_nonneg (hy (Sum.inl (i, j))) hcpos.le, fun i => ?_, fun j => ?_⟩
          · simp only [B, Matrix.of_apply, ← Finset.sum_div, hrowY i, div_self hcpos.ne']
          · simp only [B, Matrix.of_apply, ← Finset.sum_div, hcolY j, div_self hcpos.ne']
        have hfo := hfirst_order B hB_DS
        have hscale : ∑ i : Fin N, ∑ j : Fin N, y (Sum.inl (i, j)) * M i j =
            c * ∑ i : Fin N, ∑ j : Fin N, B i j * M i j := by
          simp only [B, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          field_simp [hcpos.ne']
        rw [hscale]
        nlinarith
    obtain ⟨xF, hxF⟩ := hfarkas
    let u : Fin N → ℝ := fun i => xF (Sum.inl i)
    let v : Fin N → ℝ := fun j => xF (Sum.inr j)
    have huv_le : ∀ i j : Fin N, u i + v j ≤ M i j := fun i j => by
      have h := hxF (Sum.inl (i, j))
      simpa [L, rhsF, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, u, v] using h
    have huv_sum_ge : (N : ℝ) * A.permanent ≤ ∑ i, u i + ∑ j, v j := by
      have h := hxF (Sum.inr ())
      simp only [L, rhsF, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
        neg_one_mul, Finset.sum_neg_distrib, Sum.elim_inr] at h
      linarith
    -- Step 4: Complementary slackness + extremal coordinate propagation -> London's Lemma!
    have hcomp_eq : ∑ i : Fin N, ∑ j : Fin N, A i j * (M i j - (u i + v j)) = 0 := by
      have hA_lap : ∑ i : Fin N, ∑ j : Fin N, A i j * M i j = (N : ℝ) * A.permanent := by
        calc ∑ i : Fin N, ∑ j : Fin N, A i j * M i j
            = ∑ i : Fin N, A.permanent :=
              Finset.sum_congr rfl fun i _ => (permanent_eq_sum_row A i).symm
          _ = (N : ℝ) * A.permanent := by simp [nsmul_eq_mul]
      have hA_uv : ∑ i : Fin N, ∑ j : Fin N, A i j * (u i + v j) = ∑ i, u i + ∑ j, v j := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hA_mem i, one_mul]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hA_mem j, one_mul]
      have hnonneg : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, A i j * (M i j - (u i + v j)) :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (nonneg_of_mem_doublyStochastic hA_mem) (sub_nonneg.mpr (huv_le i j))
      have hdiff : ∑ i : Fin N, ∑ j : Fin N, A i j * (M i j - (u i + v j)) =
          (N : ℝ) * A.permanent - (∑ i, u i + ∑ j, v j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hA_lap, hA_uv]
      linarith
    have htight : ∀ i j : Fin N, 0 < A i j → M i j = u i + v j := by
      intro i j hij
      have hrow0 : ∑ j' : Fin N, A i j' * (M i j' - (u i + v j')) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => Finset.sum_nonneg fun j' _ =>
          mul_nonneg (nonneg_of_mem_doublyStochastic hA_mem)
            (sub_nonneg.mpr (huv_le i' j'))).mp hcomp_eq i (mem_univ i)
      have h0 : A i j * (M i j - (u i + v j)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
          mul_nonneg (nonneg_of_mem_doublyStochastic hA_mem)
            (sub_nonneg.mpr (huv_le i j'))).mp hrow0 j (mem_univ j)
      linarith [(mul_eq_zero.mp h0).resolve_left hij.ne']
    let xs : Fin N → ℝ := fun i => u i - A.permanent / 2
    let ys : Fin N → ℝ := fun j => v j - A.permanent / 2
    have hxs_eq : ∀ i : Fin N, xs i = -∑ j : Fin N, A i j * ys j := by
      intro i
      have hlap := permanent_eq_sum_row A i
      have hsum : ∑ j : Fin N, A i j * (xs i + ys j) = 0 := by
        have h1 : ∑ j : Fin N, A i j * (xs i + ys j) =
            ∑ j : Fin N, A i j * (M i j - A.permanent) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic hA_mem (i := i) (j := j)) with
            h0 | hpos
          · rw [← h0]; ring
          · rw [htight i j hpos]; simp only [xs, ys]; ring
        rw [h1]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_row_of_mem_doublyStochastic hA_mem i, one_mul]
        have : ∑ j, A i j * M i j = A.permanent := hlap.symm
        linarith
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_row_of_mem_doublyStochastic hA_mem i, one_mul] at hsum
      linarith
    have hys_eq : ∀ j : Fin N, ys j = -∑ i : Fin N, A i j * xs i := by
      intro j
      have hlap := permanent_eq_sum_col A j
      have hsum : ∑ i : Fin N, A i j * (xs i + ys j) = 0 := by
        have h1 : ∑ i : Fin N, A i j * (xs i + ys j) =
            ∑ i : Fin N, A i j * (M i j - A.permanent) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic hA_mem (i := i) (j := j)) with
            h0 | hpos
          · rw [← h0]; ring
          · rw [htight i j hpos]; simp only [xs, ys]; ring
        rw [h1]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_col_of_mem_doublyStochastic hA_mem j, one_mul]
        have : ∑ i, A i j * M i j = A.permanent := hlap.symm
        linarith
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        sum_col_of_mem_doublyStochastic hA_mem j, one_mul] at hsum
      linarith
    -- Extremal coordinate propagation forces `xs` constant and `ys = -xs`.
    have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨iMax, -, hiMax⟩ := Finset.exists_max_image Finset.univ xs huniv_ne
    obtain ⟨jMin, -, hjMin⟩ := Finset.exists_min_image Finset.univ ys huniv_ne
    set Mx := xs iMax
    set my := ys jMin
    have hMx_le : Mx ≤ -my := by
      rw [show Mx = -∑ j, A iMax j * ys j from hxs_eq iMax]
      have hge : my ≤ ∑ j, A iMax j * ys j := by
        calc my = (∑ j, A iMax j) * my := by rw [sum_row_of_mem_doublyStochastic hA_mem, one_mul]
          _ = ∑ j, A iMax j * my := Finset.sum_mul ..
          _ ≤ ∑ j, A iMax j * ys j := Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hjMin j (mem_univ j))
                  (nonneg_of_mem_doublyStochastic hA_mem)
      linarith
    have hmy_ge : -Mx ≤ my := by
      rw [show my = -∑ i, A i jMin * xs i from hys_eq jMin]
      have hle : ∑ i, A i jMin * xs i ≤ Mx := by
        calc ∑ i, A i jMin * xs i
            ≤ ∑ i, A i jMin * Mx := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hiMax i (mem_univ i))
                  (nonneg_of_mem_doublyStochastic hA_mem)
          _ = (∑ i, A i jMin) * Mx := (Finset.sum_mul ..).symm
          _ = Mx := by rw [sum_col_of_mem_doublyStochastic hA_mem, one_mul]
      linarith
    have hMx_my : Mx + my = 0 := by linarith
    let Smax : Finset (Fin N) := Finset.univ.filter fun i => xs i = Mx
    let Tmin : Finset (Fin N) := Finset.univ.filter fun j => ys j = my
    have hSmax_ne : Smax.Nonempty := ⟨iMax, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hS_to_T : ∀ i ∈ Smax, ∀ j : Fin N, 0 < A i j → j ∈ Tmin := by
      intro i hi j hij
      have hxi : xs i = Mx := (mem_filter.mp hi).2
      have h0 : ∑ j' : Fin N, A i j' * (ys j' - my) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_row_of_mem_doublyStochastic hA_mem i, one_mul]
        have := hxs_eq i; linarith
      have hj0 : A i j * (ys j - my) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
          mul_nonneg (nonneg_of_mem_doublyStochastic hA_mem)
            (sub_nonneg.mpr (hjMin j' (mem_univ j')))).mp h0 j (mem_univ j)
      exact mem_filter.mpr ⟨mem_univ j, by linarith [(mul_eq_zero.mp hj0).resolve_left hij.ne']⟩
    have hT_to_S : ∀ j ∈ Tmin, ∀ i : Fin N, 0 < A i j → i ∈ Smax := by
      intro j hj i hij
      have hyj : ys j = my := (mem_filter.mp hj).2
      have h0 : ∑ i' : Fin N, A i' j * (Mx - xs i') = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          sum_col_of_mem_doublyStochastic hA_mem j, one_mul]
        have := hys_eq j; linarith
      have hi0 : A i j * (Mx - xs i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
          mul_nonneg (nonneg_of_mem_doublyStochastic hA_mem)
            (sub_nonneg.mpr (hiMax i' (mem_univ i')))).mp h0 i (mem_univ i)
      exact mem_filter.mpr ⟨mem_univ i, by linarith [(mul_eq_zero.mp hi0).resolve_left hij.ne']⟩
    have hcard_ST : Smax.card = Tmin.card := by
      have h1 : ∑ i ∈ Smax, ∑ j ∈ Tmin, A i j = (Smax.card : ℝ) := by
        have hrow : ∀ i ∈ Smax, ∑ j ∈ Tmin, A i j = 1 := fun i hi => by
          have htot := sum_row_of_mem_doublyStochastic hA_mem i
          rw [← Finset.sum_compl_add_sum Tmin] at htot
          have hc0 : ∑ j ∈ Tminᶜ, A i j = 0 := Finset.sum_eq_zero fun j hj => by
            rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic hA_mem (i := i) (j := j)) with
              h0 | hpos
            · exact h0.symm
            · exact absurd (hS_to_T i hi j hpos) (mem_compl.mp hj)
          linarith
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ i ∈ Smax, ∑ j ∈ Tmin, A i j = (Tmin.card : ℝ) := by
        rw [Finset.sum_comm (f := fun i j => A i j)]
        have hcol : ∀ j ∈ Tmin, ∑ i ∈ Smax, A i j = 1 := fun j hj => by
          have htot := sum_col_of_mem_doublyStochastic hA_mem j
          rw [← Finset.sum_compl_add_sum Smax] at htot
          have hc0 : ∑ i ∈ Smaxᶜ, A i j = 0 := Finset.sum_eq_zero fun i hi => by
            rcases eq_or_lt_of_le (nonneg_of_mem_doublyStochastic hA_mem (i := i) (j := j)) with
              h0 | hpos
            · exact h0.symm
            · exact absurd (hT_to_S j hj i hpos) (mem_compl.mp hi)
          linarith
        rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast h1.symm.trans h2
    have hSmax_univ : Smax = Finset.univ := by
      by_contra hne
      have hlt : Smax.card < N := by
        have hle : Smax.card ≤ N := by simpa using Smax.card_le_univ
        exact lt_of_le_of_ne hle fun heq => hne (Finset.eq_univ_of_card Smax (by simpa using heq))
      have hTc : Tminᶜ.card = N - Smax.card := by
        have := Finset.card_compl_add_card Tmin; simp only [Fintype.card_fin] at this; omega
      obtain ⟨i, hiS, j, hjTc, hij⟩ :=
        hfull_indec Smax Tminᶜ (Finset.card_pos.mpr hSmax_ne) hlt hTc
      exact (mem_compl.mp hjTc) (hS_to_T i hiS j hij)
    have hlondon : ∀ i j : Fin N, A.permanent ≤ perMinor A i j := by
      intro i j
      have hmem_Smax : ∀ i' : Fin N, xs i' = Mx := fun i' => by
        have hi' : i' ∈ Smax := by rw [hSmax_univ]; exact mem_univ i'
        exact (mem_filter.mp hi').2
      have hxi : xs i = Mx := hmem_Smax i
      have hyj : ys j = -Mx := by
        rw [hys_eq j]
        have hsum : ∑ i' : Fin N, A i' j * xs i' = Mx := by
          have h1 : ∀ i' ∈ (Finset.univ : Finset (Fin N)), A i' j * xs i' = A i' j * Mx :=
            fun i' _ => by rw [hmem_Smax i']
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul,
            sum_col_of_mem_doublyStochastic hA_mem j, one_mul]
        linarith
      have hle := huv_le i j
      simp only [M, Matrix.of_apply] at hle
      simp only [xs, ys] at hxi hyj
      linarith
    -- Step 5: Frobenius column averaging using Alexandrov's permanent inequality forces all
    -- columns of `A` to be equal, hence `A = uniformDS N`.
    have hcols_eq : ∀ j₁ j₂ : Fin N, ∀ i : Fin N, A i j₁ = A i j₂ := by
      intro j₁ j₂
      by_cases h12 : j₁ = j₂
      · subst h12; intro _; rfl
      -- Construct permutation `σ` placing `j₁` at `m` and `j₂` at `m + 1`.
      let jm : Fin N := ⟨m, by omega⟩
      let jm1 : Fin N := ⟨m + 1, by omega⟩
      have hjm_ne : jm ≠ jm1 := by simp [jm, jm1, Fin.ext_iff]
      let τ₁ := Equiv.swap j₁ jm
      let τ₂ := Equiv.swap (τ₁ j₂) jm1
      let σ : Equiv.Perm (Fin N) := (τ₁.trans τ₂).symm
      have hσ_m : σ jm = j₁ := by
        have hne : τ₁ j₂ ≠ jm :=
          fun h => h12 (τ₁.injective (h.trans (Equiv.swap_apply_left j₁ jm).symm)).symm
        have h1 : (τ₁.trans τ₂) j₁ = jm := by
          simp only [Equiv.trans_apply, τ₁, τ₂, Equiv.swap_apply_left]
          exact Equiv.swap_apply_of_ne_of_ne hne.symm hjm_ne
        exact (Equiv.symm_apply_eq _).mpr h1.symm
      have hσ_m1 : σ jm1 = j₂ := by
        have h1 : (τ₁.trans τ₂) j₂ = jm1 := by
          simp [Equiv.trans_apply, τ₂]
        exact (Equiv.symm_apply_eq _).mpr h1.symm
      let B := A.submatrix id σ
      let cols : Fin m → Fin N → ℝ := fun r i => B i ⟨r.val, by omega⟩
      let c₁ : Fin N → ℝ := fun i => A i j₁
      let c₂ : Fin N → ℝ := fun i => A i j₂
      have hB_eq : B = appendTwoCols cols c₁ c₂ := by
        ext i j
        have hjlt := j.isLt
        by_cases h1 : j.val < m
        · rw [appendTwoCols_apply_lt cols c₁ c₂ i h1]
        · by_cases h2 : j.val = m
          · have hj : j = jm := Fin.ext h2
            subst hj; rw [appendTwoCols_apply_eq cols c₁ c₂ i h2]; simp [B, c₁, hσ_m]
          · have h3 : j.val = m + 1 := by omega
            have hj : j = jm1 := Fin.ext h3
            subst hj; rw [appendTwoCols_apply_last cols c₁ c₂ i h3]; simp [B, c₂, hσ_m1]
      have hB_c1c1 : appendTwoCols cols c₁ c₁ = (A.updateCol j₂ c₁).submatrix id σ := by
        ext i j
        have hjlt := j.isLt
        by_cases h1 : j.val < m
        · have hne : σ j ≠ j₂ := fun h => by
            have := σ.injective (h.trans hσ_m1.symm)
            have : j.val = m + 1 := congrArg Fin.val this
            omega
          rw [appendTwoCols_apply_lt cols c₁ c₁ i h1]; simp [B, cols, Matrix.updateCol_ne hne]
        · by_cases h2 : j.val = m
          · have hj : j = jm := Fin.ext h2
            subst hj
            rw [appendTwoCols_apply_eq cols c₁ c₁ i h2]
            simp [c₁, hσ_m, Matrix.updateCol_ne h12]
          · have h3 : j.val = m + 1 := by omega
            have hj : j = jm1 := Fin.ext h3
            subst hj
            rw [appendTwoCols_apply_last cols c₁ c₁ i h3]
            simp [c₁, hσ_m1, Matrix.updateCol_self]
      have hB_c2c2 : appendTwoCols cols c₂ c₂ = (A.updateCol j₁ c₂).submatrix id σ := by
        ext i j
        have hjlt := j.isLt
        by_cases h1 : j.val < m
        · have hne : σ j ≠ j₁ := fun h => by
            have := σ.injective (h.trans hσ_m.symm)
            have : j.val = m := congrArg Fin.val this
            omega
          rw [appendTwoCols_apply_lt cols c₂ c₂ i h1]; simp [B, cols, Matrix.updateCol_ne hne]
        · by_cases h2 : j.val = m
          · have hj : j = jm := Fin.ext h2
            subst hj
            rw [appendTwoCols_apply_eq cols c₂ c₂ i h2]
            simp [c₂, hσ_m, Matrix.updateCol_self]
          · have h3 : j.val = m + 1 := by omega
            have hj : j = jm1 := Fin.ext h3
            subst hj
            rw [appendTwoCols_apply_last cols c₂ c₂ i h3]
            simp [c₂, hσ_m1, Matrix.updateCol_ne (Ne.symm h12)]
      have hAlex := alexandrov_permanent_ineq cols
        (fun r i => nonneg_of_mem_doublyStochastic hA_mem)
        c₁ (fun i => nonneg_of_mem_doublyStochastic hA_mem) c₂
      rw [← hB_eq, hB_c1c1, hB_c2c2, Matrix.permanent_permute_rows, Matrix.permanent_permute_rows,
        Matrix.permanent_permute_rows] at hAlex
      have hp1_ge : A.permanent ≤ (A.updateCol j₂ c₁).permanent := by
        rw [permanent_eq_sum_col (A.updateCol j₂ c₁) j₂]
        calc A.permanent = (∑ i, A i j₁) * A.permanent := by
                rw [sum_col_of_mem_doublyStochastic hA_mem j₁, one_mul]
          _ = ∑ i, A i j₁ * A.permanent := Finset.sum_mul ..
          _ ≤ ∑ i, A i j₁ * perMinor A i j₂ := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hlondon i j₂) (nonneg_of_mem_doublyStochastic hA_mem)
          _ = ∑ i, (A.updateCol j₂ c₁) i j₂ * perMinor (A.updateCol j₂ c₁) i j₂ := by
                refine Finset.sum_congr rfl fun i _ => by simp [c₁, perMinor_updateCol_self]
      have hp2_ge : A.permanent ≤ (A.updateCol j₁ c₂).permanent := by
        rw [permanent_eq_sum_col (A.updateCol j₁ c₂) j₁]
        calc A.permanent = (∑ i, A i j₂) * A.permanent := by
                rw [sum_col_of_mem_doublyStochastic hA_mem j₂, one_mul]
          _ = ∑ i, A i j₂ * A.permanent := Finset.sum_mul ..
          _ ≤ ∑ i, A i j₂ * perMinor A i j₁ := Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hlondon i j₁) (nonneg_of_mem_doublyStochastic hA_mem)
          _ = ∑ i, (A.updateCol j₁ c₂) i j₁ * perMinor (A.updateCol j₁ c₂) i j₁ := by
                refine Finset.sum_congr rfl fun i _ => by simp [c₂, perMinor_updateCol_self]
      have hp1_eq : (A.updateCol j₂ c₁).permanent = A.permanent := by nlinarith
      have hp2_eq : (A.updateCol j₁ c₂).permanent = A.permanent := by nlinarith
      -- Average columns `j₁` and `j₂`: `A'` is doubly stochastic with the same permanent!
      let avg : Fin N → ℝ := (1 / 2 : ℝ) • (c₁ + c₂)
      let A' : Matrix (Fin N) (Fin N) ℝ := (A.updateCol j₁ avg).updateCol j₂ avg
      have hA'_DS : A' ∈ doublyStochastic ℝ (Fin N) := by
        rw [mem_doublyStochastic_iff_sum]
        refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
        · by_cases h2 : j = j₂
          · subst h2; simp only [A', Matrix.updateCol_self, avg, Pi.smul_apply, Pi.add_apply,
              smul_eq_mul, c₁, c₂]
            linarith [nonneg_of_mem_doublyStochastic hA_mem (i := i) (j := j₁),
              nonneg_of_mem_doublyStochastic hA_mem (i := i) (j := j)]
          · dsimp only [A']
            rw [Matrix.updateCol_ne h2]
            by_cases h1 : j = j₁
            · subst h1; simp only [Matrix.updateCol_self, avg, Pi.smul_apply, Pi.add_apply,
                smul_eq_mul, c₁, c₂]
              linarith [nonneg_of_mem_doublyStochastic hA_mem (i := i) (j := j),
                nonneg_of_mem_doublyStochastic hA_mem (i := i) (j := j₂)]
            · rw [Matrix.updateCol_ne h1]; exact nonneg_of_mem_doublyStochastic hA_mem
        · have htot := sum_row_of_mem_doublyStochastic hA_mem i
          rw [← htot]
          have hpair : ({j₁, j₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_sdiff hpair, ← Finset.sum_sdiff hpair, Finset.sum_pair h12,
            Finset.sum_pair h12]
          have hrest : ∑ j ∈ Finset.univ \ {j₁, j₂}, A' i j =
              ∑ j ∈ Finset.univ \ {j₁, j₂}, A i j :=
            Finset.sum_congr rfl fun j hj => by
              simp only [Finset.mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
                not_or] at hj
              simp [A', Matrix.updateCol_ne hj.2, Matrix.updateCol_ne hj.1]
          rw [hrest]
          simp only [A', Matrix.updateCol_self, Matrix.updateCol_ne h12, avg, Pi.smul_apply,
            Pi.add_apply, smul_eq_mul, c₁, c₂]
          ring
        · by_cases h2 : j = j₂
          · subst h2
            simp only [A', Matrix.updateCol_self, avg, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
              c₁, c₂, ← Finset.mul_sum, Finset.sum_add_distrib,
              sum_col_of_mem_doublyStochastic hA_mem]
            ring
          · simp only [A', Matrix.updateCol_ne h2]
            by_cases h1 : j = j₁
            · subst h1
              simp only [Matrix.updateCol_self, avg, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
                c₁, c₂, ← Finset.mul_sum, Finset.sum_add_distrib,
                sum_col_of_mem_doublyStochastic hA_mem]
              ring
            · simp only [Matrix.updateCol_ne h1, sum_col_of_mem_doublyStochastic hA_mem]
      have hA'_perm : A'.permanent = A.permanent := by
        have hswap_upd : ∀ u v : Fin N → ℝ,
            ((A.updateCol j₁ u).updateCol j₂ v) = ((A.updateCol j₂ v).updateCol j₁ u) := by
          intro u v; ext i j
          by_cases h2 : j = j₂
          · subst h2; simp [Matrix.updateCol_ne (Ne.symm h12)]
          · rw [Matrix.updateCol_ne h2]
            by_cases h1 : j = j₁
            · subst h1; simp
            · rw [Matrix.updateCol_ne h1, Matrix.updateCol_ne h1, Matrix.updateCol_ne h2]
        have h11 : ((A.updateCol j₁ c₁).updateCol j₂ c₁) = A.updateCol j₂ c₁ := by
          ext i j
          by_cases h2 : j = j₂
          · subst h2; simp
          · rw [Matrix.updateCol_ne h2, Matrix.updateCol_ne h2]
            by_cases h1 : j = j₁
            · subst h1; simp [c₁]
            · rw [Matrix.updateCol_ne h1]
        have h12_eq : ((A.updateCol j₁ c₁).updateCol j₂ c₂) = A := by
          ext i j
          by_cases h2 : j = j₂
          · subst h2; simp [c₂]
          · rw [Matrix.updateCol_ne h2]
            by_cases h1 : j = j₁
            · subst h1; simp [c₁]
            · rw [Matrix.updateCol_ne h1]
        have h21_eq : ((A.updateCol j₁ c₂).updateCol j₂ c₁).permanent = A.permanent := by
          have hsub : (A.updateCol j₁ c₂).updateCol j₂ c₁ = A.submatrix id (Equiv.swap j₁ j₂) := by
            ext i j
            by_cases h2 : j = j₂
            · subst h2; simp [c₁]
            · rw [Matrix.updateCol_ne h2]
              by_cases h1 : j = j₁
              · subst h1; simp [c₂]
              · rw [Matrix.updateCol_ne h1]
                simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
          rw [hsub, Matrix.permanent_permute_rows]
        have h22 : ((A.updateCol j₁ c₂).updateCol j₂ c₂) = A.updateCol j₁ c₂ := by
          ext i j
          by_cases h2 : j = j₂
          · subst h2; simp [Matrix.updateCol_ne (Ne.symm h12), c₂]
          · rw [Matrix.updateCol_ne h2]
        calc A'.permanent
            = (1 / 2 : ℝ) * (((A.updateCol j₁ avg).updateCol j₂ c₁).permanent +
                ((A.updateCol j₁ avg).updateCol j₂ c₂).permanent) := by
              simp only [A', avg, Matrix.permanent_updateCol_smul, permanent_updateCol_add]
          _ = (1 / 2 : ℝ) *
                ((1 / 2 : ℝ) * (((A.updateCol j₁ c₁).updateCol j₂ c₁).permanent +
                  ((A.updateCol j₁ c₂).updateCol j₂ c₁).permanent) +
                (1 / 2 : ℝ) * (((A.updateCol j₁ c₁).updateCol j₂ c₂).permanent +
                  ((A.updateCol j₁ c₂).updateCol j₂ c₂).permanent)) := by
              rw [hswap_upd avg c₁, hswap_upd avg c₂]
              simp only [avg, Matrix.permanent_updateCol_smul, permanent_updateCol_add]
              rw [hswap_upd c₁ c₁, hswap_upd c₂ c₁, hswap_upd c₁ c₂, hswap_upd c₂ c₂]
          _ = A.permanent := by
              rw [h11, h12_eq, h21_eq, h22, hp1_eq, hp2_eq]; ring
      have hfrob_le : frobSq A ≤ frobSq A' := hA_frob ⟨hA'_DS, hA'_perm.trans hA_Mmin.2⟩
      have hfrob_diff : frobSq A - frobSq A' =
        (1 / 2 : ℝ) * ∑ i : Fin N, (A i j₁ - A i j₂) ^ 2 := by
        simp only [frobSq, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpair : ({j₁, j₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hpair, Finset.sum_pair h12]
        have hrest : ∑ j ∈ Finset.univ \ {j₁, j₂}, ((A i j) ^ 2 - (A' i j) ^ 2) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            simp only [Finset.mem_sdiff, mem_univ, mem_insert, mem_singleton, true_and,
              not_or] at hj
            simp [A', Matrix.updateCol_ne hj.2, Matrix.updateCol_ne hj.1]
        rw [hrest, zero_add]
        simp only [A', Matrix.updateCol_self, Matrix.updateCol_ne h12, avg, Pi.smul_apply,
          Pi.add_apply, smul_eq_mul, c₁, c₂]
        ring
      have hsq_zero : ∑ i : Fin N, (A i j₁ - A i j₂) ^ 2 = 0 := by
        have hnonneg : 0 ≤ ∑ i : Fin N, (A i j₁ - A i j₂) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      intro i
      have hi0 : (A i j₁ - A i j₂) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsq_zero i (mem_univ i)
      linarith [sq_eq_zero_iff.mp hi0]
    have hA_unif : A = uniformDS N := by
      ext i j
      have hsum := sum_row_of_mem_doublyStochastic hA_mem i
      have hall : ∑ k : Fin N, A i k = (N : ℝ) * A i j := by
        rw [Finset.sum_congr rfl fun k _ => hcols_eq k j i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      simp only [uniformDS, Matrix.of_apply]
      exact eq_inv_of_mul_eq_one_right (by linarith)
    rw [hA_unif, permanent_uniformDS N]

end EgorychevFalikman


end Papers.arxiv_2302_11476
