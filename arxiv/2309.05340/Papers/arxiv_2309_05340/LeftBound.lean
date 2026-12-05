module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Commutator nilpotency for
   somewhere-to-below shuffles", arXiv:2309.05340v2, https://arxiv.org/abs/2309.05340v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05340/README.md.
-/

public import Papers.arxiv_2309_05340.Basic

import Papers.arxiv_2309_05340.QuadraticIdentities

/-!
# Left nilpotency bound for commutators of somewhere-to-below shuffles

This module formalizes Section 9 of Darij Grinberg's *Commutator nilpotency for
somewhere-to-below shuffles* (`arXiv:2309.05340v2`) under standard Lean axioms.

We introduce the elements `μ_{i,j} = (i ⟹ j - 1) * t_{j-1}` in `k[S_n]`, establish the
ideal-absorption step `[t_i, t_j] * μ_{m,j} ∈ μ_{ℓ,j} k[S_n]` (`ℓ ≥ m + 1`), and deduce the
left nilpotency theorem `[t_{k_1}, t_j] ⋯ [t_{k_m}, t_j] = 0` whenever `m ≥ j - k_m + 1` as
well as the power nilpotency identity `[t_i, t_j] ^ (j - i + 1) = 0` for `1 ≤ i ≤ j ≤ n`.

## Main declarations

* `muElem`: the element `μ_{i,j} = (i ⟹ j - 1) * t_{j-1}` for `1 ≤ i < j ≤ n` (and `0`
  otherwise).
* `lie_eq_muElem_mul`: the identity `[t_i, t_j] = μ_{i,j} * (t_j - t_{j-1} + 1)`.
* `commute_lie_of_commute`: an element commuting with `a` and `b` commutes with `[a, b]`.
* `lie_mul_muElem`, `lie_mul_muElem_eq_zero_or_mem`, `lie_mul_muElem_mem_ext`: index-shifting
  identities for `[t_i, t_j] * μ_{m,j}`.
* `list_prod_lie_mul_muElem_mem`, `list_rev_prod_lie_mul_muElem_mem`: multi-factor right-ideal
  absorption into `μ_{ℓ,j} k[S_n]`.
* `left_bound`, `list_prod_lie_eq_zero_of_ge_sub_getLast`, `lie_pow_sub_add_one_eq_zero`: the left
  nilpotency theorem and its power corollary `[t_i, t_j] ^ (j - i + 1) = 0`.

## Source correspondence

* Section 9.1 (`def.muij`, `lem.com-mu`, `lem.abc=cab`, `lem.move-mu`, `lem.increase-mu`):
  `muElem`, `lie_somewhereToBelow_eq_cycIcc_mul_lie` (in `QuadraticIdentities`),
  `lie_eq_muElem_mul`, `commute_lie_of_commute`, `lie_mul_muElem`,
  `lie_mul_muElem_eq_zero_or_mem`.
* Section 9.2 (`def.muij2`, `lem.increase-mu2`, `lem.left-bound-1`, `thm.left-bound`):
  `muElem_of_not_mem`, `lie_mul_muElem_mem_ext`, `list_rev_prod_lie_mul_muElem_mem`, `left_bound`,
  `list_prod_lie_eq_zero_of_ge_sub_getLast`.
* Section 9.3 (`cor.left-bound`): `lie_pow_sub_add_one_eq_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05340

section Helpers

private theorem list_ofFn_eq_append_last {α : Type*} {m : ℕ} (hm : 1 ≤ m) (f : Fin m → α) :
    List.ofFn f =
      List.ofFn (fun r : Fin (m - 1) ↦ f ⟨r.val, by omega⟩) ++ [f ⟨m - 1, by omega⟩] := by
  refine List.ext_getElem ?_ fun i hi1 _ ↦ ?_
  · simp only [List.length_append, List.length_ofFn, List.length_singleton]
    omega
  · simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hlt
    · rfl
    · have hi_eq : i - (m - 1) = 0 := by omega
      simp only [hi_eq, List.getElem_singleton]
      exact congrArg f (Fin.ext (by dsimp only; omega))

private theorem list_prod_eq_zero_of_mem {R : Type*} [Ring R] {l : List R} (h : (0 : R) ∈ l) :
    l.prod = 0 := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · simp
    · rw [List.prod_cons, ih hmem, mul_zero]

end Helpers

section Section9

/-- The element `μ_{i,j} = (i ⟹ j - 1) * t_{j-1}` in `k[S_n]` when `1 ≤ i < j ≤ n`, extended
by `0` outside that range. -/
noncomputable def muElem (k : Type*) [CommRing k] (n i j : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  if 1 ≤ i ∧ i < j ∧ j ≤ n then
    MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) * somewhereToBelow k n (j - 1)
  else 0

/-- Definitional unfolding of `muElem`. -/
theorem muElem_def (k : Type*) [CommRing k] (n i j : ℕ) :
    muElem k n i j =
      if 1 ≤ i ∧ i < j ∧ j ≤ n then
        MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) * somewhereToBelow k n (j - 1)
      else 0 := by
  rfl

/-- Explicit product formula for `muElem k n i j` in the range `1 ≤ i < j ≤ n`. -/
theorem muElem_of_mem (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    muElem k n i j =
      MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) * somewhereToBelow k n (j - 1) := by
  simp only [muElem_def, hi, hij, hj, and_self, ↓reduceIte]

/-- Vanishing of `muElem k n i j` outside `1 ≤ i < j ≤ n`. -/
theorem muElem_of_not_mem (k : Type*) [CommRing k] {n i j : ℕ}
    (h : ¬(1 ≤ i ∧ i < j ∧ j ≤ n)) : muElem k n i j = 0 := by
  simp only [muElem_def, h, ↓reduceIte]

/-- Evaluation `μ_{j-1, j} = t_{j-1}` for `2 ≤ j ≤ n`. -/
theorem muElem_pred_self (k : Type*) [CommRing k] {n j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    muElem k n (j - 1) j = somewhereToBelow k n (j - 1) := by
  rw [muElem_of_mem k (by omega) (by omega) hjn, cycIcc_self, ← MonoidAlgebra.one_def, one_mul]

/-- Factorization `[t_i, t_j] = μ_{i,j} * (t_j - t_{j-1} + 1)` for `1 ≤ i < j ≤ n`. -/
theorem lie_eq_muElem_mul (k : Type*) [CommRing k] {n i j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ n) (hi : 1 ≤ i) (hij : i < j) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ =
      muElem k n i j * (somewhereToBelow k n j - somewhereToBelow k n (j - 1) + 1) := by
  have h1 := lie_somewhereToBelow_eq_cycIcc_mul_lie k hi hij hj
  have h2 : ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ =
      somewhereToBelow k n (j - 1) *
        (somewhereToBelow k n j - (somewhereToBelow k n (j - 1) - 1)) := by
    have h := lie_somewhereToBelow_succ k (n := n) (i := j - 1) (by omega) (by omega)
    rwa [show j - 1 + 1 = j by omega] at h
  have hsub : somewhereToBelow k n j - (somewhereToBelow k n (j - 1) - 1) =
      somewhereToBelow k n j - somewhereToBelow k n (j - 1) + 1 := by
    abel
  rw [h1, h2, hsub, ← mul_assoc, muElem_of_mem k hi hij hj]

/-- An element commuting with both `a` and `b` commutes with `[a, b]`. -/
theorem commute_lie_of_commute {R : Type*} [Ring R] {a b c : R}
    (hca : c * a = a * c) (hcb : c * b = b * c) :
    c * ⁅a, b⁆ = ⁅a, b⁆ * c := by
  calc
    c * ⁅a, b⁆ = c * (a * b - b * a) := by rw [Ring.lie_def]
    _ = c * a * b - c * b * a := by rw [mul_sub, mul_assoc, mul_assoc]
    _ = a * c * b - b * c * a := by rw [hca, hcb]
    _ = a * (c * b) - b * (c * a) := by simp only [mul_assoc]
    _ = a * (b * c) - b * (a * c) := by rw [hcb, hca]
    _ = ⁅a, b⁆ * c := by rw [Ring.lie_def, sub_mul, mul_assoc, mul_assoc]

/-- Index-shifting identity `[t_i, t_j] * μ_{m,j} = μ_{m+1,j} * [t_i, t_{j-1}]` for
`1 ≤ i ≤ m < m + 1 < j ≤ n`. -/
theorem lie_mul_muElem (k : Type*) [CommRing k] {n i m j : ℕ}
    (hi : 1 ≤ i) (him : i ≤ m) (hmj : m + 1 < j) (hj : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ * muElem k n m j =
      muElem k n (m + 1) j * ⁅somewhereToBelow k n i, somewhereToBelow k n (j - 1)⁆ := by
  have hperm1 : cycIcc n (m + 1) (j - 1) * cycIcc n i (j - 1) =
      cycIcc n i (j - 1) * cycIcc n m (j - 2) := by
    have h := cycIcc_comm_lem1 (n := n) (i := i) (j := m) (v := j - 1) (w := j - 1)
      hi him (by omega) le_rfl (by omega)
    rwa [show j - 1 - 1 = j - 2 by omega] at h
  have hsing1 :
      MonoidAlgebra.single (cycIcc n (m + 1) (j - 1)) (1 : k) *
          MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) =
        MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
          MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k) := by
    simp only [MonoidAlgebra.single_mul_single, one_mul, hperm1]
  have hrec_m : MonoidAlgebra.single (cycIcc n m (j - 1)) (1 : k) =
      MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k) *
        MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) := by
    rw [MonoidAlgebra.single_mul_single, one_mul,
      ← show cycIcc n m (j - 1) = cycIcc n m (j - 2) * simpleTransposition n (j - 2) by
        have h := cycIcc_eq_mul_simpleTransposition (n := n) (v := m) (w := j - 1)
          (by omega) (by omega) (by omega)
        rwa [show j - 1 - 1 = j - 2 by omega] at h]
  have hrec_i : MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) =
      MonoidAlgebra.single (cycIcc n i (j - 2)) (1 : k) *
        MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) := by
    rw [MonoidAlgebra.single_mul_single, one_mul,
      ← show cycIcc n i (j - 1) = cycIcc n i (j - 2) * simpleTransposition n (j - 2) by
        have h := cycIcc_eq_mul_simpleTransposition (n := n) (v := i) (w := j - 1)
          hi (by omega) (by omega)
        rwa [show j - 1 - 1 = j - 2 by omega] at h]
  have hcomm_j :
      MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k) * somewhereToBelow k n j =
        somewhereToBelow k n j * MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k) :=
    cycIcc_mul_somewhereToBelow k (i := m) (m := j - 2) (j := j)
      (by omega) (by omega) (by omega) hj
  have hcomm_j1 :
      MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k) * somewhereToBelow k n (j - 1) =
        somewhereToBelow k n (j - 1) * MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k) :=
    cycIcc_mul_somewhereToBelow k (i := m) (m := j - 2) (j := j - 1)
      (by omega) (by omega) (by omega) (by omega)
  have hcomm_ij1 :
      MonoidAlgebra.single (cycIcc n i (j - 2)) (1 : k) * somewhereToBelow k n (j - 1) =
        somewhereToBelow k n (j - 1) * MonoidAlgebra.single (cycIcc n i (j - 2)) (1 : k) :=
    cycIcc_mul_somewhereToBelow k (i := i) (m := j - 2) (j := j - 1)
      hi (by omega) (by omega) (by omega)
  have hcomm_lie :
      ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ *
          MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k) =
        MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k) *
          ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ :=
    (commute_lie_of_commute hcomm_j1 hcomm_j).symm
  have hs_lie :
      MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
          ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ =
        ⁅somewhereToBelow k n (j - 2), somewhereToBelow k n j⁆ := by
    have h := lie_somewhereToBelow_eq_cycIcc_mul_lie k (n := n) (i := j - 2) (j := j)
      (by omega) (by omega) hj
    rw [show j - 1 = j - 2 + 1 by omega] at h ⊢
    rw [simpleTransposition_eq_cycIcc (by omega) (by omega),
      show j - 2 + 1 = j - 1 by omega]
    rw [show j - 2 + 1 = j - 1 by omega] at h
    exact h.symm
  have hs_t :
      MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
          somewhereToBelow k n (j - 1) =
        somewhereToBelow k n (j - 2) - 1 := by
    have h := somewhereToBelow_eq_one_add_mul k (n := n) (ℓ := j - 2) (by omega) (by omega)
    rw [show j - 2 + 1 = j - 1 by omega] at h
    rw [h, add_sub_cancel_left]
  have hmid :
      MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
          ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ *
          (MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
            somewhereToBelow k n (j - 1)) =
        somewhereToBelow k n (j - 1) *
          ⁅somewhereToBelow k n (j - 2), somewhereToBelow k n (j - 1)⁆ := by
    rw [hs_lie, hs_t]
    have h := lie_somewhereToBelow_add_two_mul_sub_one k (n := n) (i := j - 2)
      (by omega) (by omega)
    rwa [show j - 2 + 2 = j by omega, show j - 2 + 1 = j - 1 by omega] at h
  have hlie_lhs := lie_somewhereToBelow_eq_cycIcc_mul_lie k hi (by omega : i < j) hj
  have hlie_rhs :
      ⁅somewhereToBelow k n i, somewhereToBelow k n (j - 1)⁆ =
        MonoidAlgebra.single (cycIcc n i (j - 2)) (1 : k) *
          ⁅somewhereToBelow k n (j - 2), somewhereToBelow k n (j - 1)⁆ := by
    have h := lie_somewhereToBelow_eq_cycIcc_mul_lie k (n := n) (i := i) (j := j - 1)
      hi (by omega) (by omega)
    rwa [show j - 1 - 1 = j - 2 by omega] at h
  rw [hlie_lhs, muElem_of_mem k (by omega) (by omega) hj,
    muElem_of_mem k (by omega) (by omega) hj, hlie_rhs]
  calc
    MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
        ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ *
        (MonoidAlgebra.single (cycIcc n m (j - 1)) (1 : k) *
          somewhereToBelow k n (j - 1))
        = MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
            (⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ *
              MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k)) *
            (MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
              somewhereToBelow k n (j - 1)) := by
          rw [hrec_m]
          simp only [mul_assoc]
    _ = (MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
            MonoidAlgebra.single (cycIcc n m (j - 2)) (1 : k)) *
          ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ *
          (MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
            somewhereToBelow k n (j - 1)) := by
          rw [hcomm_lie]
          simp only [mul_assoc]
    _ = MonoidAlgebra.single (cycIcc n (m + 1) (j - 1)) (1 : k) *
          (MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
            ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ *
            (MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
              somewhereToBelow k n (j - 1))) := by
          rw [← hsing1]
          simp only [mul_assoc]
    _ = MonoidAlgebra.single (cycIcc n (m + 1) (j - 1)) (1 : k) *
          MonoidAlgebra.single (cycIcc n i (j - 2)) (1 : k) *
          (MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
            ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ *
            (MonoidAlgebra.single (simpleTransposition n (j - 2)) (1 : k) *
              somewhereToBelow k n (j - 1))) := by
          rw [hrec_i]
          simp only [mul_assoc]
    _ = MonoidAlgebra.single (cycIcc n (m + 1) (j - 1)) (1 : k) *
          (MonoidAlgebra.single (cycIcc n i (j - 2)) (1 : k) *
            somewhereToBelow k n (j - 1)) *
          ⁅somewhereToBelow k n (j - 2), somewhereToBelow k n (j - 1)⁆ := by
          rw [hmid]
          simp only [mul_assoc]
    _ = MonoidAlgebra.single (cycIcc n (m + 1) (j - 1)) (1 : k) *
          somewhereToBelow k n (j - 1) *
          (MonoidAlgebra.single (cycIcc n i (j - 2)) (1 : k) *
            ⁅somewhereToBelow k n (j - 2), somewhereToBelow k n (j - 1)⁆) := by
          rw [hcomm_ij1]
          simp only [mul_assoc]

/-- For `1 ≤ i ≤ j ≤ n` and `1 ≤ m < j`, either `[t_i, t_j] * μ_{m,j} = 0` or
`[t_i, t_j] * μ_{m,j} ∈ μ_{ℓ,j} k[S_n]` for some `ℓ` with `m + 1 ≤ ℓ < j`. -/
theorem lie_mul_muElem_eq_zero_or_mem (k : Type*) [CommRing k] {n i m j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hm1 : 1 ≤ m) (hmj : m < j) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ * muElem k n m j = 0 ∨
      ∃ ℓ, m + 1 ≤ ℓ ∧ ℓ < j ∧
        ∃ a : MonoidAlgebra k (Equiv.Perm (Fin n)),
          ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ * muElem k n m j =
            muElem k n ℓ j * a := by
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · left
    rw [Ring.lie_def, sub_self, zero_mul]
  · by_cases hmj1 : j - 1 ≤ m
    · left
      have hm_eq : m = j - 1 := by omega
      rw [hm_eq, muElem_pred_self k (by omega) hjn]
      exact lie_somewhereToBelow_mul_pred k hi1 hij (by omega) hjn
    · by_cases hmi : m < i
      · right
        refine ⟨i, by omega, hij_lt,
          (somewhereToBelow k n j - somewhereToBelow k n (j - 1) + 1) * muElem k n m j, ?_⟩
        rw [lie_eq_muElem_mul k hj1 hjn hi1 hij_lt, mul_assoc]
      · right
        have him : i ≤ m := by omega
        have hmj2 : m + 1 < j := by omega
        refine ⟨m + 1, le_rfl, hmj2, ⁅somewhereToBelow k n i, somewhereToBelow k n (j - 1)⁆,
          lie_mul_muElem k hi1 him hmj2 hjn⟩

/-- Extended absorption: for `1 ≤ i ≤ j ≤ n` and `1 ≤ m`, `[t_i, t_j] * μ_{m,j}` lies in
`μ_{ℓ,j} k[S_n]` for some `ℓ ≥ m + 1`. -/
theorem lie_mul_muElem_mem_ext (k : Type*) [CommRing k] {n i m j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hi1 : 1 ≤ i) (hij : i ≤ j) (hm1 : 1 ≤ m) :
    ∃ ℓ, m + 1 ≤ ℓ ∧
      ∃ a : MonoidAlgebra k (Equiv.Perm (Fin n)),
        ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ * muElem k n m j =
          muElem k n ℓ j * a := by
  by_cases hmj : m < j
  · rcases lie_mul_muElem_eq_zero_or_mem k hj1 hjn hi1 hij hm1 hmj with h0 | ⟨ℓ, hℓ1, _, a, ha⟩
    · refine ⟨m + 1, le_rfl, 0, ?_⟩
      rw [h0, mul_zero]
    · exact ⟨ℓ, hℓ1, a, ha⟩
  · refine ⟨m + 1, le_rfl, 0, ?_⟩
    rw [muElem_of_not_mem k (by omega), mul_zero, mul_zero]

/-- List-product right-ideal absorption: multiplying `μ_{p,j}` on the left by a product of
commutators `[t_i, t_j]` with `i ∈ [j]` yields an element of `μ_{ℓ,j} k[S_n]` for some
`ℓ ≥ p + l.length`. -/
theorem list_prod_lie_mul_muElem_mem (k : Type*) [CommRing k] {n j p : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hp : 1 ≤ p) (l : List ℕ)
    (hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ j) :
    ∃ ℓ, p + l.length ≤ ℓ ∧
      ∃ a : MonoidAlgebra k (Equiv.Perm (Fin n)),
        (l.map (fun i ↦ ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆)).prod *
            muElem k n p j =
          muElem k n ℓ j * a := by
  induction l with
  | nil =>
    exact ⟨p, by simp, 1, by simp⟩
  | cons i ls ih =>
    have hi := hl i (List.mem_cons_self)
    obtain ⟨w, hw, b, hb⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem i hx)
    obtain ⟨ℓ, hℓ, c, hc⟩ := lie_mul_muElem_mem_ext k hj1 hjn hi.1 hi.2 (by omega : 1 ≤ w)
    refine ⟨ℓ, by simp only [List.length_cons]; omega, c * b, ?_⟩
    rw [List.map_cons, List.prod_cons, mul_assoc, hb, ← mul_assoc, hc, mul_assoc]

/-- Reversed-indexed product absorption: for `idx : Fin m → [j]` and `1 ≤ p`,
`[t_{idx_{m-1}}, t_j] ⋯ [t_{idx_0}, t_j] * μ_{p,j} ∈ μ_{ℓ,j} k[S_n]` for some `ℓ ≥ p + m`. -/
theorem list_rev_prod_lie_mul_muElem_mem (k : Type*) [CommRing k] {n j p m : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hp : 1 ≤ p) (idx : Fin m → ℕ)
    (hidx : ∀ r : Fin m, 1 ≤ idx r ∧ idx r ≤ j) :
    ∃ ℓ, p + m ≤ ℓ ∧
      ∃ a : MonoidAlgebra k (Equiv.Perm (Fin n)),
        (List.ofFn (fun r : Fin m ↦
          ⁅somewhereToBelow k n (idx ⟨m - 1 - r.val, by omega⟩),
            somewhereToBelow k n j⁆)).prod *
          muElem k n p j =
          muElem k n ℓ j * a := by
  let l := List.ofFn (fun r : Fin m ↦ idx ⟨m - 1 - r.val, by omega⟩)
  have hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ j := by
    intro i hi
    rcases List.mem_ofFn.mp hi with ⟨r, rfl⟩
    exact hidx ⟨m - 1 - r.val, by omega⟩
  obtain ⟨ℓ, hℓ, a, ha⟩ := list_prod_lie_mul_muElem_mem k hj1 hjn hp l hl
  have hlen : l.length = m := List.length_ofFn
  rw [hlen] at hℓ
  refine ⟨ℓ, hℓ, a, ?_⟩
  simpa [l, List.map_ofFn, Function.comp_def] using ha

/-- Left nilpotency bound: for `1 ≤ j ≤ n`, `1 ≤ m`, and `idx : Fin m → [j]` satisfying
`j - idx ⟨m - 1, _⟩ + 1 ≤ m`, the product `[t_{idx_0}, t_j] ⋯ [t_{idx_{m-1}}, t_j]` vanishes. -/
theorem left_bound (k : Type*) [CommRing k] {n j m : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (hm : 1 ≤ m) (idx : Fin m → ℕ)
    (hidx : ∀ r : Fin m, 1 ≤ idx r ∧ idx r ≤ j)
    (hbound : j - idx ⟨m - 1, by omega⟩ + 1 ≤ m) :
    (List.ofFn (fun r : Fin m ↦
      ⁅somewhereToBelow k n (idx r), somewhereToBelow k n j⁆)).prod = 0 := by
  let lastIdx := idx ⟨m - 1, by omega⟩
  have hlast := hidx ⟨m - 1, by omega⟩
  by_cases hlast_eq : lastIdx = j
  · refine list_prod_eq_zero_of_mem (List.mem_ofFn.mpr ⟨⟨m - 1, by omega⟩, ?_⟩)
    change ⁅somewhereToBelow k n lastIdx, somewhereToBelow k n j⁆ = 0
    rw [hlast_eq, Ring.lie_def, sub_self]
  · have hlast_lt : lastIdx < j := lt_of_le_of_ne hlast.2 hlast_eq
    let l := List.ofFn (fun r : Fin (m - 1) ↦ idx ⟨r.val, by omega⟩)
    have hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ j := by
      intro i hi
      rcases List.mem_ofFn.mp hi with ⟨r, rfl⟩
      exact hidx ⟨r.val, by omega⟩
    obtain ⟨ℓ, hℓ, a, ha⟩ := list_prod_lie_mul_muElem_mem k hj1 hjn hlast.1 l hl
    have hlen : l.length = m - 1 := List.length_ofFn
    have hnot : ¬(1 ≤ ℓ ∧ ℓ < j ∧ j ≤ n) := by
      rw [hlen] at hℓ
      omega
    have hzero :
        (l.map (fun i ↦ ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆)).prod *
            muElem k n lastIdx j = 0 := by
      rw [ha, muElem_of_not_mem k hnot, zero_mul]
    have hsplit :
        List.ofFn (fun r : Fin m ↦ ⁅somewhereToBelow k n (idx r), somewhereToBelow k n j⁆) =
          l.map (fun i ↦ ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆) ++
            [⁅somewhereToBelow k n lastIdx, somewhereToBelow k n j⁆] := by
      rw [list_ofFn_eq_append_last hm]
      simp [l, List.map_ofFn, lastIdx, Function.comp_def]
    have hfact := lie_eq_muElem_mul k hj1 hjn hlast.1 hlast_lt
    rw [hsplit, List.prod_append, List.prod_singleton, hfact, ← mul_assoc, hzero, zero_mul]

/-- List-form left nilpotency bound: a nonempty product of `[t_i, t_j]` with `i ∈ [j]` vanishes
whenever `j - l.getLast _ + 1 ≤ l.length`. -/
theorem list_prod_lie_eq_zero_of_ge_sub_getLast (k : Type*) [CommRing k] {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) (l : List ℕ) (hne : l ≠ [])
    (hl : ∀ i ∈ l, 1 ≤ i ∧ i ≤ j) (hbound : j - l.getLast hne + 1 ≤ l.length) :
    (l.map (fun i ↦ ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆)).prod = 0 := by
  have hm : 1 ≤ l.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)
  let idx : Fin l.length → ℕ := fun r ↦ l[r.val]
  have hidx : ∀ r : Fin l.length, 1 ≤ idx r ∧ idx r ≤ j := fun r ↦ hl _ (List.getElem_mem r.isLt)
  have hlast : idx ⟨l.length - 1, by omega⟩ = l.getLast hne := by
    simp [idx, List.getLast_eq_getElem]
  have h := left_bound k hj1 hjn hm idx hidx (by rwa [hlast])
  have hl_eq : l = List.ofFn idx := List.ofFn_getElem.symm
  rwa [hl_eq, List.map_ofFn]

/-- Power nilpotency `[t_i, t_j] ^ (j - i + 1) = 0` for `1 ≤ i ≤ j ≤ n`. -/
theorem lie_pow_sub_add_one_eq_zero (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ ^ (j - i + 1) = 0 := by
  have h := left_bound k (n := n) (j := j) (m := j - i + 1)
    (by omega) hj (by omega) (fun _ ↦ i) (fun _ ↦ ⟨hi, hij⟩) le_rfl
  rw [List.ofFn_const, List.prod_replicate] at h
  exact h

end Section9

end Papers.arxiv_2309_05340
