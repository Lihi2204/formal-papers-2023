module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v1),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.Nodup
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cycle-Cover Determinant Expansion and Spin Multiplicities

Formalizes Section II.A, Eq.,
and the spin-multiplicity factors (`main.tex:78`, `\label{fig:graphs}`b) for the
`2 * n × 2 * n` fermionic propagator determinant under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_13774.spinColorings_selfLoop_eq_zero`, `spinColorings_k3`,
  `spinMultiplicity_k3`, `spinColorings_doubleEdgePath`, `spinMultiplicity_doubleEdgePath`:
  Exact `SU(N)` loop spin-multiplicity evaluations and `SU(2)` specializations.
- `Papers.arxiv_2309_13774.CycleCover.permOfCover`, `permToCycleCover`,
  `permEquivCycleCover`, `CycleCover.coverWeight`, `det_eq_sum_cycleCover`:
  Bijection between permutations of `Fin (2 * n)` and canonical cycle covers, sign/weight
  compatibility, and the cycle-cover determinant expansion.
- `Papers.arxiv_2309_13774.exampleCycleCover4`, `exampleCycleCover4_sign`,
  `exampleCycleCover4_weight`: Concrete order-4 cycle cover example (`main.tex:68`).

## Source correspondence

- `main.tex` (`\label{eq:cycle_decomposition}`, lines 64-70, 78-80)
- `Fig_graphs.pdf` (panel b)

## Formalization Notes

- In `Fig_graphs.pdf` panel b, both 3-loop diagrams carry 3 interaction lines (giving denominator
  `2^3 = 8` in `M = \sum \prod (1 - \delta_{\sigma_i,\sigma_j})/2` from `main.tex:78`), whereas the
  figure labels display `/ 2` instead of `/ 8`; see `spinMultiplicity_k3_ne_fig1b` and
  `spinMultiplicity_doubleEdgePath_ne_fig1b`.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Spin- and topology-dependent multiplicity factors (`main.tex:78`, `fig:graphs`b) -/

/-- If an interaction multigraph contains a self-loop `(i, i)` on some fermionic loop `i`, no
proper `SU(N)` spin coloring exists (`spinColorings N m edges = 0`). -/
theorem spinColorings_selfLoop_eq_zero {N m : ℕ} (edges : List (Fin m × Fin m)) (i : Fin m)
    (hi : (i, i) ∈ edges) : spinColorings N m edges = 0 := by
  rw [spinColorings_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [Finset.mem_filter] at hσ
  exact hσ.2 (i, i) hi rfl

private def fin3ColorEquiv (N : ℕ) : (Fin 3 → Fin N) ≃ Fin N × Fin N × Fin N where
  toFun σ := (σ 0, σ 1, σ 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv σ := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma card_fin_ne {N : ℕ} (a : Fin N) :
    Fintype.card {x : Fin N // x ≠ a} = N - 1 := by
  classical
  rw [Fintype.card_subtype,
    show Finset.univ.filter (fun x : Fin N ↦ x ≠ a) = Finset.univ.erase a by ext x; simp,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

private lemma card_distinct_triples (N : ℕ) :
    (Finset.univ.filter (fun t : Fin N × Fin N × Fin N ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)).card = N * (N - 1) * (N - 2) := by
  classical
  let S := Σ a : Fin N, Σ b : {b : Fin N // b ≠ a}, {c : Fin N // c ≠ a ∧ c ≠ b.1}
  have hbij : (Finset.univ.filter (fun t : Fin N × Fin N × Fin N ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)).card = Fintype.card S := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun t ↦ ⟨t.1.1, ⟨t.1.2.1, (Finset.mem_filter.mp t.2).2.1.symm⟩,
          ⟨t.1.2.2, (Finset.mem_filter.mp t.2).2.2.2.symm, (Finset.mem_filter.mp t.2).2.2.1.symm⟩⟩
        invFun := fun s ↦ ⟨(s.1, s.2.1.1, s.2.2.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2.1.2.symm, s.2.2.2.2.symm, s.2.2.2.1.symm⟩⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  rw [hbij, Fintype.card_sigma]
  have hinner (a : Fin N) :
      Fintype.card (Σ b : {b : Fin N // b ≠ a}, {c : Fin N // c ≠ a ∧ c ≠ b.1}) =
        (N - 1) * (N - 2) := by
    rw [Fintype.card_sigma]
    have hfib (b : {b : Fin N // b ≠ a}) :
        Fintype.card {c : Fin N // c ≠ a ∧ c ≠ b.1} = N - 2 := by
      rw [Fintype.card_subtype, show Finset.univ.filter (fun c : Fin N ↦ c ≠ a ∧ c ≠ b.1) =
        (Finset.univ.erase a).erase b.1 by ext c; simp [and_comm]]
      have hbmem : b.1 ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_fin_ne]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private lemma card_path_triples (N : ℕ) :
    (Finset.univ.filter (fun t : Fin N × Fin N × Fin N ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2)).card = N * (N - 1) ^ 2 := by
  classical
  let S := Σ b : Fin N, {a : Fin N // a ≠ b} × {c : Fin N // c ≠ b}
  have hbij : (Finset.univ.filter (fun t : Fin N × Fin N × Fin N ↦
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2)).card = Fintype.card S := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun t ↦ ⟨t.1.2.1, ⟨t.1.1, (Finset.mem_filter.mp t.2).2.1⟩,
          ⟨t.1.2.2, (Finset.mem_filter.mp t.2).2.2.symm⟩⟩
        invFun := fun s ↦ ⟨(s.2.1.1, s.1, s.2.2.1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2.1.2, s.2.2.2.symm⟩⟩
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [hbij, Fintype.card_sigma]
  have hfib (b : Fin N) :
      Fintype.card ({a : Fin N // a ≠ b} × {c : Fin N // c ≠ b}) = (N - 1) ^ 2 := by
    rw [Fintype.card_prod, card_fin_ne, sq]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Number of valid `SU(N)` spin assignments on the 3-loop triangle graph (`fig:graphs`b left):
`N * (N - 1) * (N - 2)`. -/
theorem spinColorings_k3 (N : ℕ) :
    spinColorings N 3 [(0, 1), (1, 2), (0, 2)] = N * (N - 1) * (N - 2) := by
  rw [spinColorings_def, ← card_distinct_triples N]
  refine Finset.card_bij (fun σ _ ↦ fin3ColorEquiv N σ) ?_
    (fun _ _ _ _ h ↦ (fin3ColorEquiv N).injective h) ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.1, hσ.2.1, hσ.2.2⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨(fin3ColorEquiv N).symm t, ?_, (fin3ColorEquiv N).apply_symm_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, fin3ColorEquiv]
    exact ⟨ht.1, ht.2.1, ht.2.2⟩

/-- Exact spin multiplicity `M = N * (N - 1) * (N - 2) / 8` for the 3-loop triangle diagram
(`main.tex:78`, `fig:graphs`b left). -/
theorem spinMultiplicity_k3 (N : ℕ) :
    spinMultiplicity N 3 [(0, 1), (1, 2), (0, 2)] = (N * (N - 1) * (N - 2) : ℚ) / 8 := by
  rw [spinMultiplicity_def, spinColorings_k3]
  simp only [List.length_cons, List.length_nil]
  rcases N with _ | _ | _ | N
  · norm_num
  · norm_num
  · norm_num
  · simp only [Nat.reduceAdd, Nat.add_sub_cancel_right]; push_cast; ring

/-- For `SU(2)` (`N = 2`), the 3-loop triangle diagram has spin multiplicity `0` (`main.tex:80`). -/
theorem spinMultiplicity_k3_su2 :
    spinMultiplicity 2 3 [(0, 1), (1, 2), (0, 2)] = 0 := by
  rw [spinMultiplicity_k3]; norm_num

/-- For `N ≥ 3`, the exact 3-interaction triangle multiplicity `N(N-1)(N-2)/8` differs from the
`/ 2` denominator printed in `Fig_graphs.pdf` panel b. -/
theorem spinMultiplicity_k3_ne_fig1b (N : ℕ) (hN : 3 ≤ N) :
    spinMultiplicity N 3 [(0, 1), (1, 2), (0, 2)] ≠ (N * (N - 1) * (N - 2) : ℚ) / 2 := by
  rw [spinMultiplicity_k3]
  have h1 : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 : (0 : ℚ) < N - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have h3 : (0 : ℚ) < N - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < N))
  have hpos : 0 < (N : ℚ) * (N - 1) * (N - 2) := mul_pos (mul_pos h1 h2) h3
  linarith

/-- Number of valid `SU(N)` spin assignments on the 3-loop double-edge path (`fig:graphs`b right):
`N * (N - 1) ^ 2`. -/
theorem spinColorings_doubleEdgePath (N : ℕ) :
    spinColorings N 3 [(0, 1), (1, 2), (1, 2)] = N * (N - 1) ^ 2 := by
  rw [spinColorings_def, ← card_path_triples N]
  refine Finset.card_bij (fun σ _ ↦ fin3ColorEquiv N σ) ?_
    (fun _ _ _ _ h ↦ (fin3ColorEquiv N).injective h) ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ.1, hσ.2.1⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨(fin3ColorEquiv N).symm t, ?_, (fin3ColorEquiv N).apply_symm_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, fin3ColorEquiv]
    exact ⟨ht.1, ht.2, ht.2⟩

/-- Exact spin multiplicity `M = N * (N - 1) ^ 2 / 8` for the 3-loop double-edge path diagram
(`main.tex:78`, `fig:graphs`b right). -/
theorem spinMultiplicity_doubleEdgePath (N : ℕ) :
    spinMultiplicity N 3 [(0, 1), (1, 2), (1, 2)] = (N * (N - 1) ^ 2 : ℚ) / 8 := by
  rw [spinMultiplicity_def, spinColorings_doubleEdgePath]
  simp only [List.length_cons, List.length_nil]
  rcases N with _ | N
  · norm_num
  · simp only [Nat.add_sub_cancel_right]; push_cast; ring

/-- For `SU(2)` (`N = 2`), the 3-loop double-edge path diagram has spin multiplicity `1 / 4`. -/
theorem spinMultiplicity_doubleEdgePath_su2 :
    spinMultiplicity 2 3 [(0, 1), (1, 2), (1, 2)] = 1 / 4 := by
  rw [spinMultiplicity_doubleEdgePath]; norm_num

/-- For `N ≥ 2`, the exact 3-interaction double-edge path multiplicity `N(N-1)^2/8` differs from
the `/ 2` denominator printed in `Fig_graphs.pdf` panel b. -/
theorem spinMultiplicity_doubleEdgePath_ne_fig1b (N : ℕ) (hN : 2 ≤ N) :
    spinMultiplicity N 3 [(0, 1), (1, 2), (1, 2)] ≠ (N * (N - 1) ^ 2 : ℚ) / 2 := by
  rw [spinMultiplicity_doubleEdgePath]
  have h1 : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2 : (0 : ℚ) < N - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < N))
  have hpos : 0 < (N : ℚ) * (N - 1) ^ 2 := mul_pos h1 (sq_pos_of_pos h2)
  linarith

/-! ### Cycle-cover bijection and determinant expansion -/

/-- Cyclic permutation `(a₀ a₁ ... a_{k-1})` induced by a list of vertices. -/
def cyclePermOfList {α : Type*} [DecidableEq α] : List α → Equiv.Perm α
  | [] => 1
  | [_] => 1
  | a :: b :: rest => Equiv.swap a b * cyclePermOfList (b :: rest)

@[simp] theorem cyclePermOfList_nil {α : Type*} [DecidableEq α] :
    cyclePermOfList ([] : List α) = 1 := by rfl

@[simp] theorem cyclePermOfList_singleton {α : Type*} [DecidableEq α] (a : α) :
    cyclePermOfList [a] = 1 := by rfl

@[simp] theorem cyclePermOfList_cons_cons {α : Type*} [DecidableEq α] (a b : α) (rest : List α) :
    cyclePermOfList (a :: b :: rest) = Equiv.swap a b * cyclePermOfList (b :: rest) := by rfl

/-- Permutation of `Fin (2 * n)` represented by a canonical cycle cover. -/
def CycleCover.permOfCover {n : ℕ} (C : CycleCover n) : Equiv.Perm (Fin (2 * n)) :=
  (C.cycles.map cyclePermOfList).prod

theorem CycleCover.permOfCover_def {n : ℕ} (C : CycleCover n) :
    C.permOfCover = (C.cycles.map cyclePermOfList).prod := by rfl

/-- Product of matrix entries `g prev b` along a cycle tail closing back to `head`. -/
def loopWeightGo {n : ℕ} {R : Type*} [Mul R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev : Fin (2 * n)) :
    List (Fin (2 * n)) → R
  | [] => g prev head
  | b :: bs => g prev b * loopWeightGo g head b bs

@[simp] theorem loopWeightGo_nil {n : ℕ} {R : Type*} [Mul R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev : Fin (2 * n)) :
    loopWeightGo g head prev [] = g prev head := by rfl

@[simp] theorem loopWeightGo_cons {n : ℕ} {R : Type*} [Mul R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head prev b : Fin (2 * n))
    (bs : List (Fin (2 * n))) :
    loopWeightGo g head prev (b :: bs) = g prev b * loopWeightGo g head b bs := by rfl

/-- Product of propagator entries along a single fermionic loop. -/
def loopWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : List (Fin (2 * n)) → R
  | [] => 1
  | a :: rest => loopWeightGo g a a rest

@[simp] theorem loopWeight_nil {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    loopWeight g [] = 1 := by rfl

@[simp] theorem loopWeight_cons {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (a : Fin (2 * n)) (rest : List (Fin (2 * n))) :
    loopWeight g (a :: rest) = loopWeightGo g a a rest := by rfl

/-- Total propagator weight of a `CycleCover`. -/
def CycleCover.coverWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (C : CycleCover n) : R :=
  (C.cycles.map (loopWeight g)).prod

theorem CycleCover.coverWeight_def {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (C : CycleCover n) :
    C.coverWeight g = (C.cycles.map (loopWeight g)).prod := by rfl

private lemma cyclePermOfList_eq_formPerm {α : Type*} [DecidableEq α] :
    ∀ c : List α, cyclePermOfList c = c.formPerm
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    rw [cyclePermOfList_cons_cons, List.formPerm_cons_cons, cyclePermOfList_eq_formPerm (b :: rest)]

private lemma prod_cyclePermOfList_notMem {α : Type*} [DecidableEq α] :
    ∀ {cs : List (List α)} {x : α}, (∀ c ∈ cs, x ∉ c) → (cs.map cyclePermOfList).prod x = x
  | [], _, _ => rfl
  | c :: cs, x, hnot => by
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [prod_cyclePermOfList_notMem (fun r hr ↦ hnot r (List.mem_cons_of_mem _ hr)),
      cyclePermOfList_eq_formPerm, List.formPerm_apply_of_notMem (hnot c List.mem_cons_self)]

private lemma prod_cyclePermOfList_mem {α : Type*} [DecidableEq α] :
    ∀ {cs : List (List α)} {r : List α} {x : α}, r ∈ cs → x ∈ r →
      ∃ r' ∈ cs, (cs.map cyclePermOfList).prod x ∈ r' := by
  intro cs
  induction cs with
  | nil => intro _ _ hr _; cases hr
  | cons s ss ih =>
    intro r x hr hx
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, cyclePermOfList_eq_formPerm]
    rcases List.mem_cons.mp hr with hsr | hr_ss
    · rw [hsr] at hx
      by_cases hx_ss : ∃ s' ∈ ss, x ∈ s'
      · obtain ⟨s', hs', hxs'⟩ := hx_ss
        obtain ⟨r', hr', hmem'⟩ := ih hs' hxs'
        by_cases hin : (ss.map cyclePermOfList).prod x ∈ s
        · exact ⟨s, List.mem_cons_self, List.formPerm_apply_mem_of_mem hin⟩
        · rw [List.formPerm_apply_of_notMem hin]
          exact ⟨r', List.mem_cons_of_mem _ hr', hmem'⟩
      · push Not at hx_ss
        rw [prod_cyclePermOfList_notMem hx_ss]
        exact ⟨s, List.mem_cons_self, List.formPerm_apply_mem_of_mem hx⟩
    · obtain ⟨r', hr', hmem'⟩ := ih hr_ss hx
      by_cases hin : (ss.map cyclePermOfList).prod x ∈ s
      · exact ⟨s, List.mem_cons_self, List.formPerm_apply_mem_of_mem hin⟩
      · rw [List.formPerm_apply_of_notMem hin]
        exact ⟨r', List.mem_cons_of_mem _ hr', hmem'⟩

private lemma cyclePermOfList_sign {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {c : List α}, c ≠ [] → c.Nodup →
      Equiv.Perm.sign (cyclePermOfList c) = (-1 : ℤˣ) ^ (c.length - 1)
  | [], hc, _ => absurd rfl hc
  | [_], _, _ => by simp
  | a :: b :: rest, _, hnd => by
    have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
    have hab : a ≠ b := fun h ↦ ha_not (h ▸ List.mem_cons_self)
    rw [cyclePermOfList_cons_cons, map_mul, Equiv.Perm.sign_swap hab,
      cyclePermOfList_sign (List.cons_ne_nil b rest) (List.nodup_cons.mp hnd).2]
    simp only [List.length_cons, Nat.add_sub_cancel_right, pow_succ']

private lemma prod_formPerm_suffix {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (c : List (Fin (2 * n))) (hc : c.Nodup)
    (a : Fin (2 * n)) (hc_ne : c ≠ []) (ha : c.head hc_ne = a) :
    ∀ (pre : List (Fin (2 * n))) (prev : Fin (2 * n)) (rest : List (Fin (2 * n))),
      c = pre ++ prev :: rest →
      ((prev :: rest).map (fun x ↦ g x (c.formPerm x))).prod = loopWeightGo g a prev rest
  | pre, prev, [], heq => by
    simp only [List.map_singleton, List.prod_singleton, loopWeightGo_nil]
    rcases c with _ | ⟨x, xs⟩
    · exact absurd rfl hc_ne
    · simp only [List.head_cons] at ha
      subst ha
      rcases pre with _ | ⟨w, ws⟩
      · simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        simp
      · simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        rw [List.formPerm_cons_concat_apply_last]
  | pre, prev, b :: bs, heq => by
    have hlt2 : pre.length + 1 < c.length := by rw [heq]; simp
    have hget1 : GetElem.getElem c pre.length (by omega) = prev := by simp [heq]
    have hget2 : GetElem.getElem c (pre.length + 1) hlt2 = b := by simp [heq]
    have hstep : c.formPerm prev = b := by
      have h := List.formPerm_apply_lt_getElem c hc pre.length hlt2
      rw [hget1, hget2] at h
      exact h
    rw [List.map_cons, List.prod_cons, hstep, loopWeightGo_cons,
      prod_formPerm_suffix g c hc a hc_ne ha (pre ++ [prev]) b bs (by simp [heq])]

private lemma list_prod_pow_const {M : Type*} [CommMonoid M] (a : M) :
    ∀ l : List ℕ, (l.map (fun k ↦ a ^ k)).prod = a ^ l.sum
  | [] => by simp
  | k :: ks => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    rw [list_prod_pow_const a ks]

/-- The permutation sign of `C.permOfCover` equals `C.sign = (-1)^(2n + m)`. -/
theorem CycleCover.permOfCover_sign {n : ℕ} (C : CycleCover n) :
    (Equiv.Perm.sign C.permOfCover : ℤ) = C.sign := by
  rw [CycleCover.permOfCover_def, CycleCover.sign_def, map_list_prod]
  have hmap :
      C.cycles.map (fun c ↦ Equiv.Perm.sign (cyclePermOfList c)) =
        C.cycles.map (fun c ↦ (-1 : ℤˣ) ^ (c.length - 1)) :=
    List.map_congr_left fun c hc ↦
      cyclePermOfList_sign (C.cycles_nonempty c hc) ((List.nodup_flatten.mp C.nodup_flatten).1 c hc)
  rw [List.map_map]
  change ((C.cycles.map (fun c ↦ Equiv.Perm.sign (cyclePermOfList c))).prod : ℤ) = _
  have hcomp :
      C.cycles.map (fun c ↦ (-1 : ℤˣ) ^ (c.length - 1)) =
        (C.cycles.map (fun c ↦ c.length - 1)).map (fun k ↦ (-1 : ℤˣ) ^ k) := by
    simp [List.map_map]
  rw [hmap, hcomp, list_prod_pow_const]
  push_cast
  have hsum_add :
      (C.cycles.map (fun c ↦ c.length - 1)).sum + C.cycles.length =
        (C.cycles.map List.length).sum := by
    have hne := C.cycles_nonempty
    generalize C.cycles = cs at hne ⊢
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hc_pos : 1 ≤ c.length := List.length_pos_of_ne_nil (hne c List.mem_cons_self)
      have ih' := ih (fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hflat : (C.cycles.map List.length).sum = 2 * n := by
    rw [← List.length_flatten, C.length_flatten]
  have heven :
      (2 * n + C.cycles.length) =
        (C.cycles.map (fun c ↦ c.length - 1)).sum + 2 * C.cycles.length := by omega
  rw [heven, pow_add, pow_mul]
  norm_num

/-- For any `CycleCover`, the product `∏ x, g x (C.permOfCover x)` equals `C.coverWeight g`. -/
theorem CycleCover.prod_weight_eq {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (C : CycleCover n) :
    ∏ x : Fin (2 * n), g x (C.permOfCover x) = C.coverWeight g := by
  have hprod_flat :
      (∏ x : Fin (2 * n), g x (C.permOfCover x)) =
        (C.cycles.flatten.map (fun x ↦ g x (C.permOfCover x))).prod := by
    rw [← List.prod_toFinset _ C.nodup_flatten]
    refine Finset.prod_bij (fun (x : Fin (2 * n)) _ ↦ x)
      (fun x _ ↦ List.mem_toFinset.mpr (C.mem_flatten x))
      (fun _ _ _ _ h ↦ h) (fun x _ ↦ ⟨x, Finset.mem_univ x, rfl⟩) (fun _ _ ↦ rfl)
  rw [hprod_flat, List.map_flatten, List.prod_flatten, CycleCover.coverWeight_def,
    CycleCover.permOfCover_def]
  congr 1
  suffices hgen :
      ∀ (cs : List (List (Fin (2 * n)))),
        (∀ c ∈ cs, c ≠ []) → (∀ c ∈ cs, c.Nodup) → cs.Pairwise List.Disjoint →
          (cs.map (List.map (fun x ↦ g x ((cs.map cyclePermOfList).prod x)))).map List.prod =
            cs.map (loopWeight g) from
    hgen C.cycles C.cycles_nonempty (List.nodup_flatten.mp C.nodup_flatten).1
      (List.nodup_flatten.mp C.nodup_flatten).2
  intro cs
  induction cs with
  | nil => intro _ _ _; rfl
  | cons c rest ih =>
    intro hne hnd hp
    rw [List.pairwise_cons] at hp
    simp only [List.map_cons, List.prod_cons]
    congr 1
    · have hc_ne := hne c List.mem_cons_self
      have hc_nd := hnd c List.mem_cons_self
      have hmap_c :
          c.map (fun x ↦ g x ((cyclePermOfList c * (rest.map cyclePermOfList).prod) x)) =
            c.map (fun x ↦ g x (c.formPerm x)) := by
        refine List.map_congr_left fun x hx ↦ ?_
        rw [Equiv.Perm.mul_apply,
          prod_cyclePermOfList_notMem (fun r hr hxr ↦ hp.1 r hr hx hxr),
          cyclePermOfList_eq_formPerm]
      rw [hmap_c]
      rcases c with _ | ⟨a, as⟩
      · exact absurd rfl hc_ne
      · rw [loopWeight_cons]
        exact prod_formPerm_suffix g (a :: as) hc_nd a (List.cons_ne_nil a as) rfl [] a as rfl
    · have hmap_rest :
          (rest.map (List.map (fun x ↦
            g x ((cyclePermOfList c * (rest.map cyclePermOfList).prod) x)))).map List.prod =
            (rest.map (List.map (fun x ↦ g x ((rest.map cyclePermOfList).prod x)))).map
              List.prod := by
        congr 1
        refine List.map_congr_left fun r hr ↦ List.map_congr_left fun x hx ↦ ?_
        obtain ⟨r', hr', hmem'⟩ := prod_cyclePermOfList_mem hr hx
        have hnot_c : (rest.map cyclePermOfList).prod x ∉ c := fun hxc ↦ hp.1 r' hr' hxc hmem'
        rw [Equiv.Perm.mul_apply, cyclePermOfList_eq_formPerm,
          List.formPerm_apply_of_notMem hnot_c]
      rw [hmap_rest]
      exact ih (fun r hr ↦ hne r (List.mem_cons_of_mem _ hr))
        (fun r hr ↦ hnd r (List.mem_cons_of_mem _ hr)) hp.2

/-! #### Canonical cycle extraction from permutations -/

private def extractCycle {m : ℕ} (σ : Equiv.Perm (Fin m)) (h0 : Fin m) : List (Fin m) :=
  if σ h0 = h0 then [h0] else σ.toList h0

private lemma extractCycle_ne_nil {m : ℕ} (σ : Equiv.Perm (Fin m)) (h0 : Fin m) :
    extractCycle σ h0 ≠ [] := by
  dsimp [extractCycle]
  split_ifs with h
  · simp
  · rw [Equiv.Perm.toList_eq_nil_iff, Equiv.Perm.mem_support, not_not]; exact h

private lemma extractCycle_nodup {m : ℕ} (σ : Equiv.Perm (Fin m)) (h0 : Fin m) :
    (extractCycle σ h0).Nodup := by
  dsimp [extractCycle]
  split_ifs
  · exact List.nodup_singleton h0
  · exact Equiv.Perm.nodup_toList σ h0

private lemma extractCycle_head {m : ℕ} (σ : Equiv.Perm (Fin m)) (h0 : Fin m) :
    (extractCycle σ h0).head (extractCycle_ne_nil σ h0) = h0 := by
  rw [List.head_eq_getElem_zero]
  dsimp [extractCycle]
  split_ifs with h
  · rfl
  · exact Equiv.Perm.toList_getElem_zero σ h0 (Equiv.Perm.mem_support.mpr h)

private lemma extractCycle_mem_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (h0 x : Fin m) :
    x ∈ extractCycle σ h0 ↔ σ.SameCycle h0 x := by
  dsimp [extractCycle]
  split_ifs with h
  · rw [List.mem_singleton]
    refine ⟨fun hx ↦ hx ▸ Equiv.Perm.SameCycle.rfl, fun ⟨k, hk⟩ ↦ ?_⟩
    have hpow : ∀ n : ℕ, (σ ^ n) h0 = h0 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h]
    cases k with
    | ofNat n => simpa using hk.symm.trans (hpow n)
    | negSucc n =>
      subst hk
      apply (σ ^ (n + 1)).injective
      simpa [zpow_negSucc] using (hpow (n + 1)).symm
  · rw [Equiv.Perm.mem_toList_iff]
    exact and_iff_left (Equiv.Perm.mem_support.mpr h)

private lemma extractCycle_perm_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (h0 x : Fin m) :
    cyclePermOfList (extractCycle σ h0) x = if x ∈ extractCycle σ h0 then σ x else x := by
  rw [cyclePermOfList_eq_formPerm]
  dsimp [extractCycle]
  split_ifs with h1 h2 h2
  · rw [List.mem_singleton.mp h2, h1]; simp
  · simp
  · rw [Equiv.Perm.formPerm_toList, Equiv.Perm.cycleOf_apply]
    rw [Equiv.Perm.mem_toList_iff] at h2
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2.1 hn)]
  · rw [Equiv.Perm.formPerm_toList, Equiv.Perm.cycleOf_apply]
    rw [Equiv.Perm.mem_toList_iff] at h2
    rw [ite_eq_right_iff]
    intro hsc
    exact absurd ⟨hsc, Equiv.Perm.mem_support.mpr h1⟩ h2

private def extractCyclesAux {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ℕ → Finset (Fin m) → List (List (Fin m))
  | 0, _ => []
  | fuel + 1, U =>
    if hU : U.Nonempty then
      let h0 := U.min' hU
      let c := extractCycle σ h0
      c :: extractCyclesAux σ fuel (U \ c.toFinset)
    else []

private def IsExtractSpec {m : ℕ} (σ : Equiv.Perm (Fin m))
    (U : Finset (Fin m)) (cs : List (List (Fin m))) : Prop :=
  (∀ c ∈ cs, c ≠ []) ∧
  (∀ c ∈ cs, ∀ x ∈ c, ∀ h : c ≠ [], c.head h ≤ x) ∧
  (∀ i j (hi : i < cs.length) (hj : j < cs.length), i < j →
    ∀ (hci : cs[i] ≠ []) (hcj : cs[j] ≠ []), cs[i].head hci < cs[j].head hcj) ∧
  cs.flatten.Nodup ∧
  cs.flatten.toFinset = U ∧
  (∀ x ∈ U, (cs.map cyclePermOfList).prod x = σ x)

private lemma extractCyclesAux_spec {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∀ (fuel : ℕ) (U : Finset (Fin m)),
      U.card ≤ fuel → (∀ x, σ x ∈ U ↔ x ∈ U) →
        IsExtractSpec σ U (extractCyclesAux σ fuel U) := by
  intro fuel
  induction fuel with
  | zero =>
    intro U hcard _
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)]
    simp [IsExtractSpec, extractCyclesAux]
  | succ fuel ih_fuel =>
    intro U hcard hinv
    dsimp [extractCyclesAux]
    split_ifs with hU
    · set h0 := U.min' hU
      set c := extractCycle σ h0
      have hh0_mem : h0 ∈ U := Finset.min'_mem U hU
      have hc_sub : c.toFinset ⊆ U := by
        intro x hx
        rw [List.mem_toFinset, extractCycle_mem_iff] at hx
        obtain ⟨k, rfl⟩ := hx
        have hpow_pos : ∀ n : ℕ, (σ ^ n) h0 ∈ U := fun n ↦ by
          induction n with
          | zero => exact hh0_mem
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (hinv _).mpr ih
        have hpow_neg : ∀ n : ℕ, (σ ^ n)⁻¹ h0 ∈ U := fun n ↦ by
          induction n with
          | zero => exact hh0_mem
          | succ n ih =>
            rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply]
            exact (hinv _).mp (by simpa using ih)
        cases k with
        | ofNat n => exact hpow_pos n
        | negSucc n => simpa [zpow_negSucc] using hpow_neg (n + 1)
      have hc_inv : ∀ x, σ x ∈ c.toFinset ↔ x ∈ c.toFinset := by
        intro x
        rw [List.mem_toFinset, List.mem_toFinset, extractCycle_mem_iff, extractCycle_mem_iff]
        exact Equiv.Perm.sameCycle_apply_right
      have hh0_in_c : h0 ∈ c.toFinset := by
        rw [List.mem_toFinset, extractCycle_mem_iff]
      have hcard' : (U \ c.toFinset).card ≤ fuel := by
        rw [Finset.card_sdiff_of_subset hc_sub]
        have hpos : 1 ≤ c.toFinset.card := Finset.card_pos.mpr ⟨h0, hh0_in_c⟩
        omega
      have hinv' : ∀ x, σ x ∈ U \ c.toFinset ↔ x ∈ U \ c.toFinset := fun x ↦ by
        simp only [Finset.mem_sdiff, hinv x, hc_inv x]
      obtain ⟨ih_ne, ih_min, ih_sort, ih_nd, ih_fin, ih_act⟩ :=
        ih_fuel (U \ c.toFinset) hcard' hinv'
      have hc_ne : c ≠ [] := extractCycle_ne_nil σ h0
      have hc_nd : c.Nodup := extractCycle_nodup σ h0
      have hflat_fin : (c :: extractCyclesAux σ fuel (U \ c.toFinset)).flatten.toFinset = U := by
        rw [List.flatten_cons, List.toFinset_append, ih_fin, Finset.union_sdiff_of_subset hc_sub]
      have hdisj :
          ∀ a ∈ c, ∀ b ∈ (extractCyclesAux σ fuel (U \ c.toFinset)).flatten, a ≠ b := by
        intro a hac b hbr hab
        subst hab
        have hx2 : a ∈ U \ c.toFinset := by rw [← ih_fin, List.mem_toFinset]; exact hbr
        exact (Finset.mem_sdiff.mp hx2).2 (List.mem_toFinset.mpr hac)
      refine ⟨fun d hd ↦ (List.mem_cons.mp hd).elim (fun h ↦ h ▸ hc_ne) (ih_ne d),
        fun d hd x hxd hne_d ↦ ?_, fun i j hi hj hij hci hcj ↦ ?_,
        List.nodup_append.mpr ⟨hc_nd, ih_nd, hdisj⟩, hflat_fin, fun x hxU ↦ ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hd'
        · dsimp only [c]; rw [extractCycle_head]
          exact Finset.min'_le U x (hc_sub (List.mem_toFinset.mpr hxd))
        · exact ih_min d hd' x hxd hne_d
      · cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have hj' : j' < (extractCyclesAux σ fuel (U \ c.toFinset)).length :=
              Nat.lt_of_succ_lt_succ hj
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            dsimp only [c]; rw [extractCycle_head]
            set y := (extractCyclesAux σ fuel (U \ c.toFinset))[j'].head
              (ih_ne _ (List.getElem_mem hj'))
            have hy_sdiff : y ∈ U \ c.toFinset := by
              rw [← ih_fin, List.mem_toFinset]
              exact List.mem_flatten.mpr
                ⟨(extractCyclesAux σ fuel (U \ c.toFinset))[j'], List.getElem_mem hj',
                  List.head_mem _⟩
            exact lt_of_le_of_ne (Finset.min'_le U y (Finset.mem_sdiff.mp hy_sdiff).1)
              (fun heq ↦ (Finset.mem_sdiff.mp hy_sdiff).2 (heq.symm ▸ hh0_in_c))
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact ih_sort i' j' (Nat.lt_of_succ_lt_succ hi)
              (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij) _ _
      · simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        by_cases hxc : x ∈ c
        · rw [prod_cyclePermOfList_notMem (fun r hr hxr ↦
              hdisj x hxc x (List.mem_flatten.mpr ⟨r, hr, hxr⟩) rfl),
            extractCycle_perm_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hxc h)]
        · have hx_sdiff : x ∈ U \ c.toFinset :=
            Finset.mem_sdiff.mpr ⟨hxU, fun h ↦ hxc (List.mem_toFinset.mp h)⟩
          rw [ih_act x hx_sdiff, extractCycle_perm_apply, ite_eq_right_iff]
          intro hσxc
          exact absurd (List.mem_toFinset.mp ((hc_inv x).mp (List.mem_toFinset.mpr hσxc))) hxc
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
      simp [IsExtractSpec]

private lemma isExtractSpec_head_eq_min' {m : ℕ} {σ : Equiv.Perm (Fin m)} {U : Finset (Fin m)}
    {c : List (Fin m)} {rest : List (List (Fin m))} (h : IsExtractSpec σ U (c :: rest))
    (hU : U.Nonempty) :
    c.head (h.1 c List.mem_cons_self) = U.min' hU := by
  have hc_ne := h.1 c List.mem_cons_self
  have hmin := h.2.1
  have hsort := h.2.2.1
  have hfin := h.2.2.2.2.1
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' U _ _ fun x hxU ↦ ?_
    obtain ⟨d, hd, hxd⟩ := List.mem_flatten.mp
      (List.mem_toFinset.mp ((Finset.ext_iff.mp hfin x).mpr hxU))
    rcases List.mem_cons.mp hd with hcd | hd_rest
    · rw [hcd] at hxd; exact hmin c List.mem_cons_self x hxd hc_ne
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd_rest
      have hlt :=
        hsort 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_lt_succ _)
          hc_ne (h.1 _ (List.mem_cons_of_mem _ (List.getElem_mem hj)))
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt
      exact le_of_lt (lt_of_lt_of_le hlt
        (hmin _ (List.mem_cons_of_mem _ (List.getElem_mem hj)) x hxd _))
  · exact Finset.min'_le U _ ((Finset.ext_iff.mp hfin _).mp (List.mem_toFinset.mpr
      (List.mem_flatten.mpr ⟨c, List.mem_cons_self, List.head_mem hc_ne⟩)))

private lemma nodup_eq_of_isRotated_of_getElem_zero {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hrot : l₁ ~r l₂) (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length)
    (hhead : l₁[0] = l₂[0]) : l₁ = l₂ := by
  obtain ⟨n, rfl⟩ := hrot
  rw [List.getElem_rotate] at hhead
  simp only [Nat.zero_add] at hhead
  have hmod : n % l₁.length = 0 := by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨0, h₁⟩) (a₂ := ⟨n % l₁.length, Nat.mod_lt n h₁⟩) hhead
    exact (Fin.mk.inj hinj).symm
  rw [← List.rotate_mod, hmod, List.rotate_zero]

private lemma isExtractSpec_head_cycle {m : ℕ} {σ : Equiv.Perm (Fin m)} {U : Finset (Fin m)}
    {c : List (Fin m)} {rest : List (List (Fin m))} (h : IsExtractSpec σ U (c :: rest)) :
    c = extractCycle σ (c.head (h.1 c List.mem_cons_self)) := by
  have hc_ne := h.1 c List.mem_cons_self
  have hnd := h.2.2.2.1
  have hfin := h.2.2.2.2.1
  have hact := h.2.2.2.2.2
  have hdisj : ∀ a ∈ c, ∀ b ∈ rest.flatten, a ≠ b :=
    (List.nodup_append.mp (List.flatten_cons ▸ hnd)).2.2
  have hc_nd : c.Nodup := (List.nodup_append.mp (List.flatten_cons ▸ hnd)).1
  have hσ_on_c : ∀ x ∈ c, σ x = c.formPerm x := by
    intro x hxc
    have hxU : x ∈ U := (Finset.ext_iff.mp hfin x).mp (List.mem_toFinset.mpr
      (List.mem_flatten.mpr ⟨c, List.mem_cons_self, hxc⟩))
    rw [← hact x hxU]
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, cyclePermOfList_eq_formPerm]
    rw [prod_cyclePermOfList_notMem (fun r hr hxr ↦
      hdisj x hxc x (List.mem_flatten.mpr ⟨r, hr, hxr⟩) rfl)]
  have hpow : ∀ (j : ℕ) (hj : j < c.length), (σ ^ j) (c.head hc_ne) = GetElem.getElem c j hj := by
    intro j
    induction j with
    | zero => intro hj; exact List.head_eq_getElem_zero hc_ne
    | succ j ihj =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ihj (by omega), hσ_on_c _ (List.getElem_mem _),
        List.formPerm_apply_lt_getElem c hc_nd j hj]
  rcases c with _ | ⟨a, _ | ⟨b, bs⟩⟩
  · exact absurd rfl hc_ne
  · dsimp [extractCycle]
    have hfix : σ a = a := by simpa using hσ_on_c a List.mem_cons_self
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hfix hn)]
  · dsimp [extractCycle]
    have hab : a ≠ b := fun heq ↦ (List.nodup_cons.mp hc_nd).1 (heq ▸ List.mem_cons_self)
    have hσa : σ a = b := by
      rw [hσ_on_c a List.mem_cons_self, List.formPerm_apply_head a b bs hc_nd]
    have hne_a : σ a ≠ a := by rw [hσa]; exact hab.symm
    rw [ite_eq_right_iff.mpr (fun hh ↦ absurd hh hne_a)]
    have hmaps : (a :: b :: bs).toFinset.image σ ⊆ (a :: b :: bs).toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rw [List.mem_toFinset] at hx ⊢
      rw [hσ_on_c x hx]
      exact List.formPerm_apply_mem_of_mem hx
    have himage_eq : (a :: b :: bs).toFinset.image σ = (a :: b :: bs).toFinset :=
      Finset.eq_of_subset_of_card_le hmaps
        (le_of_eq (Finset.card_image_of_injective _ σ.injective).symm)
    have hinv_c : ∀ z ∈ a :: b :: bs, σ⁻¹ z ∈ a :: b :: bs := by
      intro z hz
      have hz' : z ∈ (a :: b :: bs).toFinset.image σ :=
        himage_eq.symm ▸ List.mem_toFinset.mpr hz
      obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hz'
      simp [← hyz, List.mem_toFinset.mp hy]
    have hzpow_c : ∀ k : ℤ, (σ ^ k) a ∈ a :: b :: bs := by
      have hpos : ∀ n : ℕ, (σ ^ n) a ∈ a :: b :: bs := fun n ↦ by
        induction n with
        | zero => exact List.mem_cons_self
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, hσ_on_c _ ih]
          exact List.formPerm_apply_mem_of_mem ih
      have hneg : ∀ n : ℕ, (σ ^ n)⁻¹ a ∈ a :: b :: bs := fun n ↦ by
        induction n with
        | zero => exact List.mem_cons_self
        | succ n ih =>
          rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply]
          exact hinv_c _ ih
      intro k
      cases k with
      | ofNat n => simpa using hpos n
      | negSucc n => simpa [zpow_negSucc] using hneg (n + 1)
    have hcyc : σ.cycleOf a = (a :: b :: bs).formPerm := by
      ext x
      by_cases hxc : x ∈ a :: b :: bs
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxc
        have hsc : σ.SameCycle a (GetElem.getElem (a :: b :: bs) j hj) := ⟨j, hpow j hj⟩
        rw [Equiv.Perm.cycleOf_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hsc hn),
          hσ_on_c _ hxc]
      · rw [List.formPerm_apply_of_notMem hxc, Equiv.Perm.cycleOf_apply]
        congr 1
        rw [ite_eq_right_iff]
        rintro ⟨k, rfl⟩
        exact absurd (hzpow_c k) hxc
    have htl_ne : σ.toList a ≠ [] := by
      rw [ne_eq, Equiv.Perm.toList_eq_nil_iff, Equiv.Perm.mem_support, not_not]
      exact hne_a
    have htl_nd : (σ.toList a).Nodup := Equiv.Perm.nodup_toList σ a
    have htl_head : GetElem.getElem (σ.toList a) 0 (List.length_pos_of_ne_nil htl_ne) = a :=
      Equiv.Perm.toList_getElem_zero σ a (Equiv.Perm.mem_support.mpr hne_a)
    rcases htl_eq : σ.toList a with _ | ⟨x', _ | ⟨y', ys'⟩⟩
    · exact absurd htl_eq htl_ne
    · exfalso
      have h1 : (σ.toList a).formPerm = 1 := by rw [htl_eq]; simp
      have h2 := congrFun (congrArg DFunLike.coe (Equiv.Perm.formPerm_toList σ a)) a
      rw [h1, hcyc, List.formPerm_apply_head a b bs hc_nd] at h2
      simp only [Equiv.Perm.coe_one, id_eq] at h2
      exact hab h2
    · have hform_eq : (a :: b :: bs).formPerm = (x' :: y' :: ys').formPerm := by
        rw [← htl_eq, Equiv.Perm.formPerm_toList, hcyc]
      have hrot : (a :: b :: bs) ~r (x' :: y' :: ys') :=
        (List.formPerm_ext_iff hc_nd (htl_eq ▸ htl_nd)).mp hform_eq
      have hhead_eq : (a :: b :: bs)[0] = (x' :: y' :: ys')[0] := by
        have h0 := htl_head
        simp only [htl_eq, List.getElem_cons_zero] at h0 ⊢
        exact h0.symm
      exact nodup_eq_of_isRotated_of_getElem_zero hc_nd hrot (by simp) (by simp) hhead_eq

private lemma isExtractSpec_tail {m : ℕ} {σ : Equiv.Perm (Fin m)} {U : Finset (Fin m)}
    {c : List (Fin m)} {rest : List (List (Fin m))} (h : IsExtractSpec σ U (c :: rest)) :
    IsExtractSpec σ (U \ c.toFinset) rest := by
  obtain ⟨hne, hmin, hsort, hnd, hfin, hact⟩ := h
  have hdisj : ∀ a ∈ c, ∀ b ∈ rest.flatten, a ≠ b :=
    (List.nodup_append.mp (List.flatten_cons ▸ hnd)).2.2
  have hfin_rest : rest.flatten.toFinset = U \ c.toFinset := by
    rw [← hfin, List.flatten_cons, List.toFinset_append]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · intro hx; exact ⟨Or.inr hx, fun hxc ↦ hdisj x hxc x hx rfl⟩
    · rintro ⟨hx | hx, hnot⟩
      · exact absurd hx hnot
      · exact hx
  refine ⟨fun r hr ↦ hne r (List.mem_cons_of_mem _ hr),
    fun r hr ↦ hmin r (List.mem_cons_of_mem _ hr),
    fun i j hi hj hij hci hcj ↦
      hsort (i + 1) (j + 1) (Nat.succ_lt_succ hi)
        (Nat.succ_lt_succ hj) (Nat.succ_lt_succ hij) hci hcj,
    (List.nodup_append.mp (List.flatten_cons ▸ hnd)).2.1, hfin_rest, fun x hx ↦ ?_⟩
  have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
  have hnot_c : x ∉ c := fun hxc ↦ (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr hxc)
  have hnot_rest_c : (rest.map cyclePermOfList).prod x ∉ c := by
    by_cases hex_x : ∃ s ∈ rest, x ∈ s
    · obtain ⟨s, hs, hxs⟩ := hex_x
      obtain ⟨r', hr', hmem'⟩ := prod_cyclePermOfList_mem hs hxs
      exact fun hmem_c ↦ hdisj _ hmem_c _ (List.mem_flatten.mpr ⟨r', hr', hmem'⟩) rfl
    · push Not at hex_x
      rw [prod_cyclePermOfList_notMem hex_x]
      exact hnot_c
  have hact_x := hact x hxU
  simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply,
    cyclePermOfList_eq_formPerm] at hact_x
  rw [List.formPerm_apply_of_notMem hnot_rest_c] at hact_x
  exact hact_x

private lemma isExtractSpec_not_cons_empty {m : ℕ} {σ : Equiv.Perm (Fin m)} {U : Finset (Fin m)}
    {c : List (Fin m)} {rest : List (List (Fin m))}
    (h : IsExtractSpec σ U (c :: rest)) (hemp : U = ∅) : False := by
  have hc_ne := h.1 c List.mem_cons_self
  have hx : c.head hc_ne ∈ U := by
    rw [← h.2.2.2.2.1, List.mem_toFinset]
    exact List.mem_flatten.mpr ⟨c, List.mem_cons_self, List.head_mem hc_ne⟩
  rw [hemp] at hx
  exact Finset.notMem_empty _ hx

private lemma isExtractSpec_unique {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ∀ (k : ℕ) (U : Finset (Fin m)) (cs₁ cs₂ : List (List (Fin m))),
      U.card ≤ k → IsExtractSpec σ U cs₁ → IsExtractSpec σ U cs₂ → cs₁ = cs₂ := by
  intro k
  induction k with
  | zero =>
    intro U cs₁ cs₂ hcard h₁ h₂
    have hemp : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    rcases cs₁ with _ | ⟨c₁, r₁⟩ <;> rcases cs₂ with _ | ⟨c₂, r₂⟩
    · rfl
    · exact False.elim (isExtractSpec_not_cons_empty h₂ hemp)
    · exact False.elim (isExtractSpec_not_cons_empty h₁ hemp)
    · exact False.elim (isExtractSpec_not_cons_empty h₁ hemp)
  | succ k ihk =>
    intro U cs₁ cs₂ hcard h₁ h₂
    rcases cs₁ with _ | ⟨c₁, r₁⟩ <;> rcases cs₂ with _ | ⟨c₂, r₂⟩
    · rfl
    · exact False.elim (isExtractSpec_not_cons_empty h₂ (by rw [← h₁.2.2.2.2.1]; simp))
    · exact False.elim (isExtractSpec_not_cons_empty h₁ (by rw [← h₂.2.2.2.2.1]; simp))
    · have hc₁ := h₁.1 c₁ List.mem_cons_self
      have hU : U.Nonempty := ⟨c₁.head hc₁, by
        rw [← h₁.2.2.2.2.1, List.mem_toFinset]
        exact List.mem_flatten.mpr ⟨c₁, List.mem_cons_self, List.head_mem hc₁⟩⟩
      have hc_eq : c₁ = c₂ := by
        rw [isExtractSpec_head_cycle h₁, isExtractSpec_head_eq_min' h₁ hU,
          isExtractSpec_head_cycle h₂, isExtractSpec_head_eq_min' h₂ hU]
      subst hc_eq
      congr 1
      have hc_sub : c₁.toFinset ⊆ U := by
        rw [← h₁.2.2.2.2.1, List.flatten_cons, List.toFinset_append]
        exact Finset.subset_union_left
      have hcard' : (U \ c₁.toFinset).card ≤ k := by
        rw [Finset.card_sdiff_of_subset hc_sub]
        have hpos : 1 ≤ c₁.toFinset.card := Finset.card_pos.mpr ⟨c₁.head hc₁,
          List.mem_toFinset.mpr (List.head_mem hc₁)⟩
        omega
      exact ihk (U \ c₁.toFinset) r₁ r₂ hcard' (isExtractSpec_tail h₁) (isExtractSpec_tail h₂)

/-- Canonical cycle cover extracted from a permutation `σ : Equiv.Perm (Fin (2 * n))`. -/
def permToCycleCover {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) : CycleCover n :=
  have hspec := extractCyclesAux_spec σ (2 * n) Finset.univ (by simp) (fun _ ↦ by simp)
  { cycles := extractCyclesAux σ (2 * n) Finset.univ
    cycles_nonempty := hspec.1
    head_min := hspec.2.1
    heads_sorted := fun i j hi hj hij ↦ hspec.2.2.1 i j hi hj hij _ _
    nodup_flatten := hspec.2.2.2.1
    length_flatten := by rw [← List.toFinset_card_of_nodup hspec.2.2.2.1, hspec.2.2.2.2.1]; simp }

/-- Explicit equivalence between permutations of `Fin (2 * n)` and canonical cycle covers
(`main.tex:64-68`). -/
def permEquivCycleCover (n : ℕ) : Equiv.Perm (Fin (2 * n)) ≃ CycleCover n where
  toFun := permToCycleCover
  invFun := CycleCover.permOfCover
  left_inv σ := by
    ext x
    have hspec := extractCyclesAux_spec σ (2 * n) Finset.univ (by simp) (fun _ ↦ by simp)
    rw [CycleCover.permOfCover_def]
    dsimp only [permToCycleCover]
    congr 1
    exact hspec.2.2.2.2.2 x (Finset.mem_univ x)
  right_inv C := by
    ext : 1
    refine isExtractSpec_unique C.permOfCover (2 * n) Finset.univ _ C.cycles
      (by simp) (extractCyclesAux_spec _ _ _ (by simp) (fun _ ↦ by simp)) ?_
    exact ⟨C.cycles_nonempty, C.head_min,
      fun i j hi hj hij _ _ ↦ C.heads_sorted i j hi hj hij,
      C.nodup_flatten, by ext x; simp [C.mem_flatten x], fun _ _ ↦ rfl⟩

noncomputable instance instFintypeCycleCover (n : ℕ) : Fintype (CycleCover n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin (2 * n))) (permEquivCycleCover n)

/-- Cycle-cover expansion of the `2 * n × 2 * n` determinant. -/
theorem det_eq_sum_cycleCover {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    g.det = ∑ C : CycleCover n, (C.sign : R) * C.coverWeight g := by
  rw [← Matrix.det_transpose g, Matrix.det_apply]
  refine Equiv.sum_comp (permEquivCycleCover n).symm
    (fun σ ↦ Equiv.Perm.sign σ • ∏ i : Fin (2 * n), g.transpose (σ i) i) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  dsimp [permEquivCycleCover, Matrix.transpose_apply]
  rw [CycleCover.prod_weight_eq, Units.smul_def, zsmul_eq_mul, C.permOfCover_sign]

/-- Concrete cycle cover `C = (1 2 5 3)(4 8 7)(6)` (in 0-indexed `Fin 8`) from `main.tex:68`. -/
def exampleCycleCover4 : CycleCover 4 where
  cycles := [[0, 1, 4, 2], [3, 7, 6], [5]]
  cycles_nonempty := by decide
  head_min := by decide
  heads_sorted := by
    intro i j hi hj hij
    simp only [List.length_cons, List.length_nil] at hi hj
    rcases i with _ | _ | _ | _ <;> rcases j with _ | _ | _ | _ <;> first | omega | simp
  nodup_flatten := by decide
  length_flatten := rfl

theorem exampleCycleCover4_cycles :
    exampleCycleCover4.cycles = [[0, 1, 4, 2], [3, 7, 6], [5]] := by rfl

/-- Sign `(-1)^3` of the concrete cycle cover `(1 2 5 3)(4 8 7)(6)` (`main.tex:68`). -/
theorem exampleCycleCover4_sign : exampleCycleCover4.sign = (-1 : ℤ) ^ 3 := by
  rw [CycleCover.sign_def]; rfl

/-- Propagator weight `(g 0 1 * g 1 4 * g 4 2 * g 2 0) * (g 3 7 * g 7 6 * g 6 3) * g 5 5` of the
concrete cycle cover `(1 2 5 3)(4 8 7)(6)` (`main.tex:68`). -/
theorem exampleCycleCover4_weight {R : Type*} [CommRing R]
    (g : Matrix (Fin 8) (Fin 8) R) :
    exampleCycleCover4.coverWeight g =
      (g 0 1 * g 1 4 * g 4 2 * g 2 0) * (g 3 7 * g 7 6 * g 6 3) * g 5 5 := by
  rw [CycleCover.coverWeight_def]
  dsimp only [exampleCycleCover4]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    loopWeight_cons, loopWeightGo_cons, loopWeightGo_nil, mul_assoc]

private lemma listToCyclePerm_eq_cyclePermOfList {α : Type*} [DecidableEq α] :
    ∀ c : List α, listToCyclePerm c = cyclePermOfList c
  | [] => listToCyclePerm_nil
  | [a] => listToCyclePerm_singleton a
  | a :: b :: rest => by
    rw [listToCyclePerm_cons_cons, cyclePermOfList_cons_cons,
      listToCyclePerm_eq_cyclePermOfList (b :: rest)]

private lemma cycleWeightGo_eq_loopWeightGo {n : ℕ} {R : Type*} [Mul R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (head : Fin (2 * n)) :
    ∀ (prev : Fin (2 * n)) (bs : List (Fin (2 * n))),
      cycleWeightGo g head prev bs = loopWeightGo g head prev bs
  | _, [] => cycleWeightGo_nil g _ _
  | _, b :: bs => by
    rw [cycleWeightGo_cons, loopWeightGo_cons, cycleWeightGo_eq_loopWeightGo g head b bs]

private lemma cycleWeight_eq_loopWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    ∀ c : List (Fin (2 * n)), cycleWeight g c = loopWeight g c
  | [] => cycleWeight_nil g
  | a :: rest => by rw [cycleWeight_cons, loopWeight_cons, cycleWeightGo_eq_loopWeightGo]

/-- `CycleCover.toPerm` agrees with `CycleCover.permOfCover`. -/
theorem CycleCover.toPerm_eq_permOfCover {n : ℕ} (C : CycleCover n) :
    C.toPerm = C.permOfCover := by
  rw [CycleCover.toPerm_def, CycleCover.permOfCover_def]
  congr 1; exact List.map_congr_left fun c _ ↦ listToCyclePerm_eq_cyclePermOfList c

/-- `CycleCover.weight` agrees with `CycleCover.coverWeight`. -/
theorem CycleCover.weight_eq_coverWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (C : CycleCover n) :
    C.weight g = C.coverWeight g := by
  rw [CycleCover.weight_def, CycleCover.coverWeight_def]
  congr 1; exact List.map_congr_left fun c _ ↦ cycleWeight_eq_loopWeight g c

end

end Papers.arxiv_2309_13774

