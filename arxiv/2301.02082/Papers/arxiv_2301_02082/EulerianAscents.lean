module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmin Aguillon, Eric Burkholder, Xingyu
   Cheng, Spencer Eddins, Emma Harrell, Kenji Kozai, Elijah Leake, Pedro Morales, "Linking
   number of monotonic cycles in random book embeddings of complete graphs", arXiv:2301.02082,
   https://arxiv.org/abs/2301.02082v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.Excedance
public import Papers.arxiv_2301_02082.BookEmbedding
public import Papers.arxiv_2301_02082.MeanSquaredLinking
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Eulerian Ascent Statistics, Eulerian Polynomials, and Cyclic Ascents

This module formalizes the Figure 2 monotonic and non-monotonic 4-cycle witnesses in $K_4$
(`rev4.tex` lines 236–273), the Section 3 Eulerian ascent definitions, Eulerian number identities,
and Eulerian polynomial recurrence (`rev4.tex` lines 278–334), together with the cyclic-ascent
rotation identity relating cyclic ascents on $S_{2i}$ to linear ascents on $S_{2i - 1}$
(`rev4.tex` lines 441–460).

## Main declarations

- `permAscentCount`, `permAscentCount_def`, `permAscentCount_succ`: number of ascents of a
  permutation `σ : Equiv.Perm (Fin n)`.
- `permAscentCount_add_descentCount`: ascent-descent complementation
  `permAscentCount σ + σ.descentCount = n - 1` for `1 ≤ n`.
- `card_filter_permAscentCount_eq_eulerianNumber`: bijection with descents proving
  `#{σ : Perm (Fin n) | permAscentCount σ = k} = n.eulerianNumber k`.
- `eulerianNumber_symm`, `sum_eulerianNumber_eq_factorial`, `eulerianNumber_three_zero`,
  `eulerianNumber_three_one`, `eulerianNumber_three_two`, `eulerianNumber_diag_zero`,
  `eulerianNumber_zero_eq_one`, `eulerianNumber_pred_eq_one`, `eulerianNumber_explicit_formula`:
  palindromic symmetry, factorial sum, small values, boundary values, and the alternating
  binomial explicit formula for $A(n, m)$.
- `eulerianPoly`, `eulerianPoly_zero`, `eulerianPoly_eq_sum`, `eulerianPoly_succ`: Eulerian
  polynomials $A_n(t) = \sum_{m=0}^n A(n, m) t^m$ and their differential recurrence.
- `monotonicFourCycle`, `isMonotonic_monotonicFourCycle`, `nonMonotonicFourCycle`,
  `not_isMonotonic_nonMonotonicFourCycle`: monotonic ($v_1 v_2 v_3 v_4$) and non-monotonic
  ($v_1 v_3 v_2 v_4$) 4-cycle witnesses in $K_4$.
- `cycAscentCount`, `card_filter_cycAscentCount_eq`: cyclic ascent count on `Equiv.Perm (Fin N)`
  and exact fiber count `(2 * i) * eulerianLinkingCount i l` on `Equiv.Perm (Fin (2 * i))`.

## Source correspondence

- Section 3, Figure 2 (, `rev4.tex` lines 236–273): monotonic
  4-cycle $v_1 v_2 v_3 v_4$ and non-monotonic 4-cycle $v_1 v_3 v_2 v_4$ in $K_4$.
- Section 3 (`rev4.tex` lines 278–334): ascent definition, Eulerian numbers $A(n, m)$, boundary
  and $n = 3$ values, Eulerian polynomials $A_n(t)$ and recurrence, explicit alternating sum,
  palindromic symmetry, and factorial sum.
- Section 4, Theorem 5 (, `rev4.tex` lines 441–460):
  cyclic rotation reduction from $S_{2i}$ to $S_{2i - 1}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02082

/-! ### Section 3: Eulerian ascent statistics and identities -/

section AscentStatistics

/-- Number of ascents of a permutation `σ : Equiv.Perm (Fin n)`, i.e., positions
`j : Fin (n - 1)` with `σ j < σ (j + 1)`. -/
def permAscentCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin (n - 1) ↦
    σ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩ <
      σ ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩).card

/-- Definitional formula for `permAscentCount`. -/
theorem permAscentCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permAscentCount σ =
      (Finset.univ.filter fun j : Fin (n - 1) ↦
        σ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le n 1)⟩ <
          σ ⟨j.val + 1, Nat.add_lt_of_lt_sub j.isLt⟩).card := rfl

/-- On `Fin (m + 1)`, `permAscentCount σ` is the cardinality of
`{j : Fin m | σ j.castSucc < σ j.succ}`. -/
theorem permAscentCount_succ {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    permAscentCount σ = (Finset.univ.filter fun j : Fin m ↦ σ j.castSucc < σ j.succ).card := rfl

/-- For `1 ≤ n`, every adjacent pair `(j, j + 1)` in `Fin n` is either an ascent or a descent of
`σ`, so `permAscentCount σ + σ.descentCount = n - 1`. -/
theorem permAscentCount_add_descentCount {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permAscentCount σ + σ.descentCount = n - 1 := by
  rcases n with _ | m
  · omega
  · rw [permAscentCount_succ, Equiv.Perm.descentCount_succ_eq_card_filter, Nat.add_sub_cancel]
    have hcompl : (Finset.univ.filter fun j : Fin m ↦ σ j.succ < σ j.castSucc) =
        (Finset.univ.filter fun j : Fin m ↦ σ j.castSucc < σ j.succ)ᶜ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_lt]
      have hne : σ j.castSucc ≠ σ j.succ := σ.injective.ne Fin.castSucc_lt_succ.ne
      exact ⟨fun h ↦ le_of_lt h, fun h ↦ lt_of_le_of_ne h hne.symm⟩
    rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]

/-- The number of permutations in `Equiv.Perm (Fin n)` with `k` ascents equals
`n.eulerianNumber k`. -/
theorem card_filter_permAscentCount_eq_eulerianNumber (n k : ℕ) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permAscentCount σ = k).card =
      n.eulerianNumber k := by
  rcases n with _ | m
  · rcases k with _ | k
    · decide
    · rw [Nat.eulerianNumber_zero_succ, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro σ _; simp [permAscentCount_def]
  · by_cases hkm : k ≤ m
    · have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
          permAscentCount σ = k) =
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
            σ.descentCount = m - k) := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum := permAscentCount_add_descentCount (by omega : 1 ≤ m + 1) σ
        have hle := σ.descentCount_le_pred; omega
      rw [hfilt, Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]
      simpa using Nat.eulerianNumber_sub (n := m + 1) (k := k) (by omega) (by omega)
    · have hzero : (Finset.univ.filter fun σ : Equiv.Perm (Fin (m + 1)) ↦
          permAscentCount σ = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro σ _
        have hsum := permAscentCount_add_descentCount (by omega : 1 ≤ m + 1) σ; omega
      rw [hzero, Finset.card_empty,
        Nat.eulerianNumber_eq_zero_of_le (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ k)]

/-- Palindromic symmetry $A(n, n - 1 - k) = A(n, k)$ for $1 \le n$ and $k < n$. -/
theorem eulerianNumber_symm {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    n.eulerianNumber (n - 1 - k) = n.eulerianNumber k :=
  Nat.eulerianNumber_sub hn hk

/-- Summing the Eulerian numbers $A(n, k)$ over $0 \le k \le n$ yields $n!$. -/
theorem sum_eulerianNumber_eq_factorial (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.eulerianNumber k = n.factorial := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      permAscentCount σ ∈ Finset.range (n + 1) := by
    intro σ _
    have hle : permAscentCount σ ≤ n - 1 := by
      rw [permAscentCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (n - 1))
    exact Finset.mem_range.mpr (by omega)
  have hfib := Finset.card_eq_sum_card_fiberwise (f := permAscentCount) hmaps
  simp_rw [card_filter_permAscentCount_eq_eulerianNumber] at hfib
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
  exact hfib.symm

/-- Small Eulerian number $A(3, 0) = 1$. -/
theorem eulerianNumber_three_zero : (3 : ℕ).eulerianNumber 0 = 1 := rfl

/-- Small Eulerian number $A(3, 1) = 4$. -/
theorem eulerianNumber_three_one : (3 : ℕ).eulerianNumber 1 = 4 := rfl

/-- Small Eulerian number $A(3, 2) = 1$. -/
theorem eulerianNumber_three_two : (3 : ℕ).eulerianNumber 2 = 1 := rfl

/-- Diagonal vanishing $A(n, n) = 0$ for $1 \le n$. -/
theorem eulerianNumber_diag_zero {n : ℕ} (hn : 1 ≤ n) : n.eulerianNumber n = 0 :=
  Nat.eulerianNumber_eq_zero_of_le hn le_rfl

/-- Boundary identity $A(n, 0) = 1$. -/
theorem eulerianNumber_zero_eq_one (n : ℕ) : n.eulerianNumber 0 = 1 :=
  Nat.eulerianNumber_zero_right n

/-- Boundary identity $A(n, n - 1) = 1$ for $1 \le n$. -/
theorem eulerianNumber_pred_eq_one {n : ℕ} (hn : 1 ≤ n) : n.eulerianNumber (n - 1) = 1 :=
  Nat.eulerianNumber_pred hn

/-- The $n$-th Eulerian polynomial $A_n(t) = \sum_{m=0}^n A(n, m) t^m$ over a commutative ring `R`,
with $A_0(t) = 1$. -/
noncomputable def eulerianPoly (R : Type*) [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | n + 1 => Polynomial.hirzebruchEulerianPoly R (n + 1)

/-- The zeroth Eulerian polynomial is $A_0(t) = 1$. -/
@[simp, grind =]
theorem eulerianPoly_zero (R : Type*) [CommRing R] : eulerianPoly R 0 = 1 := rfl

/-- Coefficient sum formula $A_n(t) = \sum_{m=0}^n A(n, m) t^m$. -/
theorem eulerianPoly_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    eulerianPoly R n =
      ∑ m ∈ Finset.range (n + 1), Polynomial.C (n.eulerianNumber m : R) * Polynomial.X ^ m := by
  cases n with
  | zero =>
    simp [eulerianPoly, Nat.eulerianNumber_zero_right]
  | succ n =>
    rw [eulerianPoly, Polynomial.hirzebruchEulerianPoly_def]
    conv_rhs => rw [Finset.sum_range_succ, eulerianNumber_diag_zero (Nat.succ_pos n)]
    simp

/-- Differential recurrence $A_{n+1}(t) = t(1 - t) A'_n(t) + A_n(t)(1 + n t)$ for all $n \ge 0$. -/
theorem eulerianPoly_succ (R : Type*) [CommRing R] (n : ℕ) :
    eulerianPoly R (n + 1) =
      Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative (eulerianPoly R n) +
        eulerianPoly R n * (1 + Polynomial.C (n : R) * Polynomial.X) := by
  cases n with
  | zero =>
    simp [eulerianPoly, Polynomial.hirzebruchEulerianPoly_one]
  | succ n =>
    simp only [eulerianPoly]
    rw [Polynomial.hirzebruchEulerianPoly_succ R (Nat.succ_pos n)]
    ring

/-- Explicit alternating binomial formula
$A(n, m) = \sum_{k=0}^{m+1} (-1)^k \binom{n+1}{k} (m + 1 - k)^n$ for $1 \le n$. -/
theorem eulerianNumber_explicit_formula {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (n.eulerianNumber m : ℤ) =
      ∑ k ∈ Finset.range (m + 2),
        (-1 : ℤ) ^ k * ((n + 1).choose k : ℤ) * ((m + 1 - k : ℕ) : ℤ) ^ n := by
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_pow (by omega : n ≠ 0),
    mul_zero, add_zero]
  exact Nat.cast_eulerianNumber_eq_sum hn m

end AscentStatistics

/-! ### Section 3, Figure 2: Monotonic and non-monotonic 4-cycles in $K_4$ -/

section MonotonicExamples

/-- The monotonic $4$-cycle $v_1 v_2 v_3 v_4$ (`0, 1, 2, 3`) in $K_4$ (Figure 2, left). -/
def monotonicFourCycle : OrientedCycle 4 4 where
  verts := id
  three_le := by decide
  injective := Function.injective_id

/-- `monotonicFourCycle` is monotonic (`rev4.tex` lines 236–238, Figure 2 left). -/
theorem isMonotonic_monotonicFourCycle : monotonicFourCycle.IsMonotonic := by
  left
  refine ⟨0, fun r ↦ ?_⟩
  fin_cases r <;> decide

/-- Vertex sequence `(0, 2, 1, 3)` of the non-monotonic $4$-cycle $v_1 v_3 v_2 v_4$ in $K_4$. -/
def nonMonotonicFourVerts : Fin 4 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3

/-- The non-monotonic $4$-cycle $v_1 v_3 v_2 v_4$ (`0, 2, 1, 3`) in $K_4$ (Figure 2, right). -/
def nonMonotonicFourCycle : OrientedCycle 4 4 where
  verts := nonMonotonicFourVerts
  three_le := by decide
  injective := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [nonMonotonicFourVerts]

/-- `nonMonotonicFourCycle` is not monotonic (`rev4.tex` lines 239–241, Figure 2 right). -/
theorem not_isMonotonic_nonMonotonicFourCycle : ¬ nonMonotonicFourCycle.IsMonotonic := by
  rintro (⟨s, hs⟩ | ⟨s, hs⟩)
  · fin_cases s
    · exact absurd (hs 1) (by decide)
    · exact absurd (hs 0) (by decide)
    · exact absurd (hs 1) (by decide)
    · exact absurd (hs 0) (by decide)
  · fin_cases s
    · exact absurd (hs 0) (by decide)
    · exact absurd (hs 1) (by decide)
    · exact absurd (hs 0) (by decide)
    · exact absurd (hs 1) (by decide)

end MonotonicExamples

/-! ### Cyclic ascent distribution -/

section CyclicAscents

/-- Number of cyclic ascents `j : Fin N` with `τ j < τ (cycNext N j)` of a permutation
`τ : Equiv.Perm (Fin N)`. -/
def cycAscentCount (N : ℕ) (τ : Equiv.Perm (Fin N)) : ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ τ j < τ (cycNext N j)).card

/-- Definitional formula for `cycAscentCount`. -/
theorem cycAscentCount_def (N : ℕ) (τ : Equiv.Perm (Fin N)) :
    cycAscentCount N τ =
      (Finset.univ.filter fun j : Fin N ↦ τ j < τ (cycNext N j)).card := rfl

private def cycNextPerm (N : ℕ) : Equiv.Perm (Fin N) where
  toFun := cycNext N
  invFun := cycPrev N
  left_inv := cycPrev_cycNext
  right_inv := cycNext_cycPrev

private lemma cycNextPerm_pow_apply {N : ℕ} (x : Fin N) (s : ℕ) :
    (cycNextPerm N ^ s) x = cycShift N x s := by
  induction s with
  | zero => simp [cycNextPerm]
  | succ s ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, cycShift_succ]; rfl

private lemma cycNextPerm_pow_last {m : ℕ} (p : Fin (m + 1)) :
    (cycNextPerm (m + 1) ^ (p.val + 1)) (Fin.last m) = p := by
  rw [cycNextPerm_pow_apply]; apply Fin.ext; rw [cycShift_def]; simp only [Fin.val_last]
  have hlt := p.isLt
  have hadd : m + (p.val + 1) = p.val + (m + 1) := by omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private lemma cycAscentCount_mul_cycNextPerm_pow (N : ℕ) (τ : Equiv.Perm (Fin N)) (s : ℕ) :
    cycAscentCount N (τ * (cycNextPerm N ^ s)) = cycAscentCount N τ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, ← ih]
    dsimp only [cycAscentCount]
    refine Finset.card_bij (fun (j : Fin N) _ ↦ cycNext N j)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ cycNext_injective N h)
      (fun k hk ↦ ⟨cycPrev N k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        cycNext_cycPrev k⟩)
    simpa [Equiv.Perm.mul_apply, cycNextPerm] using (Finset.mem_filter.mp hk).2

private noncomputable def liftLastPerm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  π.viaEmbedding Fin.castSuccEmb

private lemma liftLastPerm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (j : Fin m) :
    liftLastPerm π j.castSucc = (π j).castSucc :=
  Equiv.Perm.viaEmbedding_apply π Fin.castSuccEmb j

private lemma liftLastPerm_last {m : ℕ} (π : Equiv.Perm (Fin m)) :
    liftLastPerm π (Fin.last m) = Fin.last m :=
  Equiv.Perm.viaEmbedding_apply_of_notMem π Fin.castSuccEmb (Fin.last m) (by simp)

private lemma liftLastPerm_eq_last_iff {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin (m + 1)) :
    liftLastPerm π x = Fin.last m ↔ x = Fin.last m :=
  ⟨fun h ↦ (liftLastPerm π).injective (h.trans (liftLastPerm_last π).symm),
   fun h ↦ h ▸ liftLastPerm_last π⟩

private lemma cycAscentCount_liftLastPerm {m : ℕ} (hm : 1 ≤ m) (π : Equiv.Perm (Fin m)) :
    cycAscentCount (m + 1) (liftLastPerm π) = permAscentCount π + 1 := by
  dsimp only [cycAscentCount]
  rw [permAscentCount_def]
  let lastPred : Fin (m + 1) := ⟨m - 1, by omega⟩
  let emb : Fin (m - 1) ↪ Fin (m + 1) :=
    ⟨fun k ↦ ⟨k.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hpart : (Finset.univ.filter fun j : Fin (m + 1) ↦
      liftLastPerm π j < liftLastPerm π (cycNext (m + 1) j)) =
      insert lastPred
        ((Finset.univ.filter fun k : Fin (m - 1) ↦
            π ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ <
              π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).map emb) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
      emb]
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [liftLastPerm_last]
      simp only [not_lt_of_ge (Fin.le_last _), false_iff, not_or, not_exists, not_and]
      refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [lastPred] at this; omega,
        fun k _ h ↦ by
          have := k.isLt; have := congrArg Fin.val h
          have hkval : (emb k).val = k.val := rfl
          rw [hkval] at this; dsimp [lastPred] at this; omega⟩
    · by_cases him : i.val = m - 1
      · have hi_eq : i.castSucc = lastPred := Fin.ext (by simp [lastPred, him])
        have hnext_eq : cycNext (m + 1) i.castSucc = Fin.last m := by
          apply Fin.ext; rw [cycNext_def]; simp only [Fin.val_castSucc, Fin.val_last, him]
          have : m - 1 + 1 = m := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hnext_eq, hi_eq, liftLastPerm_last]
        have hlt : liftLastPerm π lastPred < Fin.last m := by
          have hc : lastPred = (⟨m - 1, by omega⟩ : Fin m).castSucc := rfl
          rw [hc, liftLastPerm_castSucc]; exact Fin.castSucc_lt_last _
        simp [hlt]
      · have hilt : i.val < m - 1 := by have := i.isLt; omega
        have hnext_eq : cycNext (m + 1) i.castSucc = (⟨i.val + 1, by omega⟩ : Fin m).castSucc := by
          apply Fin.ext; rw [cycNext_def]; simp only [Fin.val_castSucc]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hnext_eq, liftLastPerm_castSucc, liftLastPerm_castSucc, Fin.castSucc_lt_castSucc_iff]
        refine ⟨fun hlt ↦ Or.inr ⟨⟨i.val, hilt⟩, hlt, Fin.ext rfl⟩, ?_⟩
        rintro (h | ⟨k, hk, h⟩)
        · have := congrArg Fin.val h; dsimp [lastPred] at this; omega
        · have hkval : k.val = i.val := congrArg Fin.val h
          have hk1 : (⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ : Fin m) = i :=
            Fin.ext hkval
          have hk2 : (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin m) =
              ⟨i.val + 1, by omega⟩ := Fin.ext (by simp [hkval])
          rwa [hk1, hk2] at hk
  have hnotmem : lastPred ∉
      ((Finset.univ.filter fun k : Fin (m - 1) ↦
          π ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le m 1)⟩ <
            π ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩).map emb) := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro k _ h; have := k.isLt; have := congrArg Fin.val h
    have hkval : (emb k).val = k.val := rfl
    rw [hkval] at this; dsimp [lastPred] at this; omega
  rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_map]

private lemma card_filter_cycAscentCount_succ {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (l : ℤ) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
      (cycAscentCount (m + 1) τ : ℤ) - (i : ℤ) = l).card =
    (m + 1) *
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
        (permAscentCount π + 1 : ℤ) - (i : ℤ) = l).card := by
  let rot : Fin (m + 1) × Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) :=
    fun q ↦ liftLastPerm q.2 * (cycNextPerm (m + 1) ^ (q.1.val + 1))
  have hrot_inj : Function.Injective rot := by
    intro ⟨p₁, π₁⟩ ⟨p₂, π₂⟩ h
    dsimp only [rot] at h
    have hp : p₁ = p₂ := by
      have h1 := congrArg
        (fun σ : Equiv.Perm (Fin (m + 1)) ↦
          σ ((cycNextPerm (m + 1) ^ (p₁.val + 1)).symm (Fin.last m))) h
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.apply_symm_apply,
        liftLastPerm_last, eq_comm (a := Fin.last m), liftLastPerm_eq_last_iff] at h1
      have h2 := congrArg (fun x : Fin (m + 1) ↦ (cycNextPerm (m + 1) ^ (p₂.val + 1)).symm x) h1
      simp only [Equiv.symm_apply_apply] at h2
      calc p₁ = (cycNextPerm (m + 1) ^ (p₁.val + 1)) (Fin.last m) := (cycNextPerm_pow_last p₁).symm
        _ = (cycNextPerm (m + 1) ^ (p₁.val + 1))
              ((cycNextPerm (m + 1) ^ (p₂.val + 1))
                ((cycNextPerm (m + 1) ^ (p₂.val + 1)).symm (Fin.last m))) := by
              rw [Equiv.apply_symm_apply]
        _ = (cycNextPerm (m + 1) ^ (p₂.val + 1))
              ((cycNextPerm (m + 1) ^ (p₁.val + 1))
                ((cycNextPerm (m + 1) ^ (p₁.val + 1)).symm (Fin.last m))) := by
              rw [← h2, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm (p₁.val + 1),
                pow_add, Equiv.Perm.mul_apply]
        _ = p₂ := by rw [Equiv.apply_symm_apply, cycNextPerm_pow_last]
    subst hp
    refine Prod.ext rfl (Equiv.ext fun j ↦ ?_)
    have hj := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) ↦ σ j.castSucc) (mul_right_cancel h)
    rwa [liftLastPerm_castSucc, liftLastPerm_castSucc, Fin.castSucc_inj] at hj
  have hrot_bij : Function.Bijective rot := by
    rw [Nat.bijective_iff_injective_and_card]
    exact ⟨hrot_inj, by simp [Fintype.card_prod, Fintype.card_perm, Nat.factorial_succ]⟩
  have hrot_asc : ∀ q : Fin (m + 1) × Equiv.Perm (Fin m),
      cycAscentCount (m + 1) (rot q) = permAscentCount q.2 + 1 := fun q ↦ by
    dsimp only [rot]; rw [cycAscentCount_mul_cycNextPerm_pow, cycAscentCount_liftLastPerm hm]
  have hbij : (Finset.univ.filter fun τ : Equiv.Perm (Fin (m + 1)) ↦
      (cycAscentCount (m + 1) τ : ℤ) - (i : ℤ) = l).card =
      (Finset.univ.filter fun q : Fin (m + 1) × Equiv.Perm (Fin m) ↦
        (permAscentCount q.2 + 1 : ℤ) - (i : ℤ) = l).card := by
    refine Finset.card_bij (fun (q : Fin (m + 1) × Equiv.Perm (Fin m)) _ ↦ rot q)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hrot_asc]; exact (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ _ h ↦ hrot_inj h)
      (fun τ hτ ↦ by
        obtain ⟨q, rfl⟩ := hrot_bij.2 τ
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hmem := (Finset.mem_filter.mp hτ).2; rwa [hrot_asc] at hmem) |>.symm
  have hprod : (Finset.univ.filter fun q : Fin (m + 1) × Equiv.Perm (Fin m) ↦
      (permAscentCount q.2 + 1 : ℤ) - (i : ℤ) = l) =
      (Finset.univ : Finset (Fin (m + 1))) ×ˢ
        (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          (permAscentCount π + 1 : ℤ) - (i : ℤ) = l) := by
    ext ⟨p, π⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
  rw [hbij, hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Exact fiber count of cyclic ascents on `Equiv.Perm (Fin (2 * i))` for `2 ≤ i`. -/
theorem card_filter_cycAscentCount_eq {i : ℕ} (hi : 2 ≤ i) (l : ℤ) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin (2 * i)) ↦
      (cycAscentCount (2 * i) τ : ℤ) - (i : ℤ) = l).card =
    (2 * i) * eulerianLinkingCount i l := by
  have hm : 1 ≤ 2 * i - 1 := by omega
  have h2i : 2 * i = (2 * i - 1) + 1 := by omega
  rw [h2i, card_filter_cycAscentCount_succ hm i l]
  congr 1
  by_cases hl : 1 ≤ (i : ℤ) + l
  · rw [eulerianLinkingCount_of_one_le hl]
    set k := ((i : ℤ) + l - 1).toNat
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * i - 1)) ↦
        (permAscentCount π + 1 : ℤ) - (i : ℤ) = l) =
        (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * i - 1)) ↦ permAscentCount π = k) := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; dsimp only [k]; omega
    rw [hfilt, card_filter_permAscentCount_eq_eulerianNumber]
  · rw [eulerianLinkingCount_of_lt_one (not_le.mp hl),
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _; omega

end CyclicAscents

end Papers.arxiv_2301_02082
