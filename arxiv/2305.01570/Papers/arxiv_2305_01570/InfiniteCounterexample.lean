module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.FlexImpliesAP
public import Papers.arxiv_2305_01570.MainTheorem

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Countably Infinite Counterexample to Continuous Flexibility Implying Two AP-Classes

This file constructs an explicit, countably infinite, connected, walk-independent framework
`(infCounterGraph, infCounterPlacement)` in $\mathbb{R}^2$ such that:

* `infCounterGraph` is connected on the countably infinite vertex set `ℕ × Fin 4`;
* `infCounterPlacement` is injective;
* every induced 4-cycle forms a non-degenerate parallelogram and every 3-cycle forms a
  non-degenerate triangle;
* `infCounterGraph` has exactly one angle-preserving class (`Subsingleton (APClass _)`);
* `(infCounterGraph, infCounterPlacement)` is walk-independent and infinitesimally rigid;
* `(infCounterGraph, infCounterPlacement)` is continuously flexible (`IsFlexible`), via an
  explicit continuous flex on $[0, 1)$ in which the $n$-th parallelogram flips to an
  antiparallelogram at time $t_n = 2^{-(n+1)}$.

This demonstrates that finiteness (or a uniform non-degeneracy hypothesis, as in
`prop_flexImpliesTwoAPclasses_of_uniform_nondeg`) is essential for continuous flexibility to imply
at least two angle-preserving classes.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

/-! ### Vertex Type, Graph Structure, and Cycle Classification -/

section CounterGraph

/-- Spine vertex $A_n$ of the countably infinite counterexample graph on `ℕ × Fin 4`. -/
@[nolint defsWithUnderscore]
abbrev vA (n : ℕ) : ℕ × Fin 4 := (n, 0)

/-- Parallel spine vertex $F_n$ of the countably infinite counterexample graph. -/
@[nolint defsWithUnderscore]
abbrev vF (n : ℕ) : ℕ × Fin 4 := (n, 1)

/-- Parallelogram vertex $B_n$ adjacent to $A_{n+1}, F_{n+1}, C_n$. -/
@[nolint defsWithUnderscore]
abbrev vB (n : ℕ) : ℕ × Fin 4 := (n, 2)

/-- Parallelogram vertex $C_n$ adjacent to $A_n, B_n$, and (for $n \ge 1$) $A_{n-1}$. -/
@[nolint defsWithUnderscore]
abbrev vC (n : ℕ) : ℕ × Fin 4 := (n, 3)

/-- Directed adjacency relation before symmetrization. The edges at level $n \in \mathbb{N}$ are:
* spine edge $A_n A_{n+1}$,
* parallel spine edges $A_n F_n$ and $F_n F_{n+1}$,
* parallelogram $Q_n = (A_{n+1}, B_n, C_n, A_n)$ edges $A_{n+1} B_n$, $B_n C_n$, $A_n C_n$,
* right-triangle brace $B_n F_{n+1}$ (closing 3-cycle $(A_{n+1}, B_n, F_{n+1})$),
* triangle brace $A_n C_{n+1}$ (closing 3-cycle $(A_n, A_{n+1}, C_{n+1})$). -/
private def infCounterDir (u v : ℕ × Fin 4) : Prop :=
  (∃ n : ℕ, u = vA n ∧ v = vA (n + 1)) ∨
  (∃ n : ℕ, u = vF n ∧ v = vF (n + 1)) ∨
  (∃ n : ℕ, u = vA n ∧ v = vF n) ∨
  (∃ n : ℕ, u = vA (n + 1) ∧ v = vB n) ∨
  (∃ n : ℕ, u = vB n ∧ v = vC n) ∨
  (∃ n : ℕ, u = vA n ∧ v = vC n) ∨
  (∃ n : ℕ, u = vB n ∧ v = vF (n + 1)) ∨
  (∃ n : ℕ, u = vA n ∧ v = vC (n + 1))

private theorem infCounterDir_irrefl (u : ℕ × Fin 4) : ¬infCounterDir u u := by
  rintro (⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ |
    ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩ | ⟨n, h1, h2⟩) <;>
    (have h := h1.symm.trans h2; simp [vA, vF, vB, vC] at h)

/-- The countably infinite connected simple graph on `ℕ × Fin 4`. -/
@[nolint defsWithUnderscore]
def infCounterGraph : SimpleGraph (ℕ × Fin 4) where
  Adj u v := infCounterDir u v ∨ infCounterDir v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ h.elim (infCounterDir_irrefl u) (infCounterDir_irrefl u)⟩

theorem infCounterGraph_adj_AA (n : ℕ) : infCounterGraph.Adj (vA n) (vA (n + 1)) :=
  Or.inl (Or.inl ⟨n, rfl, rfl⟩)

theorem infCounterGraph_adj_FF (n : ℕ) : infCounterGraph.Adj (vF n) (vF (n + 1)) :=
  Or.inl (Or.inr (Or.inl ⟨n, rfl, rfl⟩))

theorem infCounterGraph_adj_AF (n : ℕ) : infCounterGraph.Adj (vA n) (vF n) :=
  Or.inl (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩)))

theorem infCounterGraph_adj_AB (n : ℕ) : infCounterGraph.Adj (vA (n + 1)) (vB n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))))

theorem infCounterGraph_adj_BC (n : ℕ) : infCounterGraph.Adj (vB n) (vC n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩)))))

theorem infCounterGraph_adj_AC (n : ℕ) : infCounterGraph.Adj (vA n) (vC n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩))))))

theorem infCounterGraph_adj_BF (n : ℕ) : infCounterGraph.Adj (vB n) (vF (n + 1)) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, rfl, rfl⟩)))))))

theorem infCounterGraph_adj_AC_next (n : ℕ) : infCounterGraph.Adj (vA n) (vC (n + 1)) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, rfl, rfl⟩)))))))

/-- Explicit neighbor characterization for `vA n`. -/
theorem adj_vA_iff (n : ℕ) (x : ℕ × Fin 4) :
    infCounterGraph.Adj (vA n) x ↔
      x = vA (n + 1) ∨ (0 < n ∧ x = vA (n - 1)) ∨ x = vF n ∨
      (0 < n ∧ x = vB (n - 1)) ∨ x = vC n ∨ x = vC (n + 1) := by
  constructor
  · rintro ((⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ |
        ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩) |
      (⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ |
        ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩)) <;>
      simp only [vA, vF, vB, vC, Prod.mk.injEq, Fin.reduceEq, and_false, and_true] at h1 h2
    · subst h1; exact Or.inl h2
    · subst h1; exact Or.inr (Or.inr (Or.inl h2))
    · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.succ_pos k, by simpa using h2⟩)))
    · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
    · subst h1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
    · subst h2; exact Or.inr (Or.inl ⟨Nat.succ_pos k, by simpa using h1⟩)
  · rintro (rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩ | rfl | rfl)
    · exact infCounterGraph_adj_AA n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using (infCounterGraph_adj_AA k).symm
    · exact infCounterGraph_adj_AF n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using infCounterGraph_adj_AB k
    · exact infCounterGraph_adj_AC n
    · exact infCounterGraph_adj_AC_next n

/-- Explicit neighbor characterization for `vF n`. -/
theorem adj_vF_iff (n : ℕ) (x : ℕ × Fin 4) :
    infCounterGraph.Adj (vF n) x ↔
      x = vF (n + 1) ∨ (0 < n ∧ x = vF (n - 1)) ∨ x = vA n ∨
      (0 < n ∧ x = vB (n - 1)) := by
  constructor
  · rintro ((⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ |
        ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩) |
      (⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ |
        ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩)) <;>
      simp only [vA, vF, vB, vC, Prod.mk.injEq, Fin.reduceEq, and_false, and_true] at h1 h2
    · subst h1; exact Or.inl h2
    · subst h2; exact Or.inr (Or.inl ⟨Nat.succ_pos k, by simpa using h1⟩)
    · subst h2; exact Or.inr (Or.inr (Or.inl h1))
    · subst h2; exact Or.inr (Or.inr (Or.inr ⟨Nat.succ_pos k, by simpa using h1⟩))
  · rintro (rfl | ⟨hn, rfl⟩ | rfl | ⟨hn, rfl⟩)
    · exact infCounterGraph_adj_FF n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using (infCounterGraph_adj_FF k).symm
    · exact (infCounterGraph_adj_AF n).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using (infCounterGraph_adj_BF k).symm

/-- Explicit neighbor characterization for `vB n`. -/
theorem adj_vB_iff (n : ℕ) (x : ℕ × Fin 4) :
    infCounterGraph.Adj (vB n) x ↔
      x = vA (n + 1) ∨ x = vF (n + 1) ∨ x = vC n := by
  constructor
  · rintro ((⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ |
        ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩) |
      (⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ |
        ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩)) <;>
      simp only [vA, vF, vB, vC, Prod.mk.injEq, Fin.reduceEq, and_false, and_true] at h1 h2
    · subst h1; exact Or.inr (Or.inr h2)
    · subst h1; exact Or.inr (Or.inl h2)
    · subst h2; exact Or.inl h1
  · rintro (rfl | rfl | rfl)
    · exact (infCounterGraph_adj_AB n).symm
    · exact infCounterGraph_adj_BF n
    · exact infCounterGraph_adj_BC n

/-- Explicit neighbor characterization for `vC n`. -/
theorem adj_vC_iff (n : ℕ) (x : ℕ × Fin 4) :
    infCounterGraph.Adj (vC n) x ↔
      x = vB n ∨ x = vA n ∨ (0 < n ∧ x = vA (n - 1)) := by
  constructor
  · rintro ((⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ |
        ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩) |
      (⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ |
        ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩ | ⟨k, h1, h2⟩)) <;>
      simp only [vA, vF, vB, vC, Prod.mk.injEq, Fin.reduceEq, and_false, and_true] at h1 h2
    · subst h2; exact Or.inl h1
    · subst h2; exact Or.inr (Or.inl h1)
    · subst h2; exact Or.inr (Or.inr ⟨Nat.succ_pos k, by simpa using h1⟩)
  · rintro (rfl | rfl | ⟨hn, rfl⟩)
    · exact (infCounterGraph_adj_BC n).symm
    · exact (infCounterGraph_adj_AC n).symm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa using (infCounterGraph_adj_AC_next k).symm

/-- `infCounterGraph` is connected. -/
theorem infCounterGraph_connected : infCounterGraph.Connected := by
  have hA0 : ∀ n : ℕ, infCounterGraph.Reachable (vA 0) (vA n) := by
    intro n
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih => exact ih.trans (infCounterGraph_adj_AA k).reachable
  have hreach0 : ∀ x : ℕ × Fin 4, infCounterGraph.Reachable (vA 0) x := by
    rintro ⟨n, i⟩
    fin_cases i
    · exact hA0 n
    · exact (hA0 n).trans (infCounterGraph_adj_AF n).reachable
    · exact (hA0 (n + 1)).trans (infCounterGraph_adj_AB n).reachable
    · exact (hA0 n).trans (infCounterGraph_adj_AC n).reachable
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- `infCounterGraph` has exactly one angle-preserving class. -/
theorem subsingleton_apClass_infCounterGraph : Subsingleton (APClass infCounterGraph) := by
  let eAF : ℕ → infCounterGraph.edgeSet :=
    fun n ↦ ⟨s(vA n, vF n), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_AF n)⟩
  let eAA : ℕ → infCounterGraph.edgeSet :=
    fun n ↦ ⟨s(vA n, vA (n + 1)), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_AA n)⟩
  let eFF : ℕ → infCounterGraph.edgeSet :=
    fun n ↦ ⟨s(vF n, vF (n + 1)), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_FF n)⟩
  let eAB : ℕ → infCounterGraph.edgeSet :=
    fun n ↦ ⟨s(vA (n + 1), vB n), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_AB n)⟩
  let eBC : ℕ → infCounterGraph.edgeSet :=
    fun n ↦ ⟨s(vB n, vC n), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_BC n)⟩
  let eAC : ℕ → infCounterGraph.edgeSet :=
    fun n ↦ ⟨s(vA n, vC n), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_AC n)⟩
  let eBF : ℕ → infCounterGraph.edgeSet :=
    fun n ↦ ⟨s(vB n, vF (n + 1)), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_BF n)⟩
  let eACn : ℕ → infCounterGraph.edgeSet :=
    fun n ↦ ⟨s(vA n, vC (n + 1)), infCounterGraph.mem_edgeSet.mpr (infCounterGraph_adj_AC_next n)⟩
  let r₀ : APClass infCounterGraph := apClassOf infCounterGraph (eAF 0)
  have hP4 : ∀ n : ℕ, IsFourCycle infCounterGraph (vA (n + 1)) (vF (n + 1)) (vF n) (vA n) := by
    intro n; rw [isFourCycle_def]
    exact ⟨by simp [vA, vF], by simp [vA, vF], infCounterGraph_adj_AF (n + 1),
      (infCounterGraph_adj_FF n).symm, (infCounterGraph_adj_AF n).symm,
      infCounterGraph_adj_AA n⟩
  have hQ4 : ∀ n : ℕ, IsFourCycle infCounterGraph (vA (n + 1)) (vB n) (vC n) (vA n) := by
    intro n; rw [isFourCycle_def]
    exact ⟨by simp [vA, vC], by simp [vB, vA], infCounterGraph_adj_AB n,
      infCounterGraph_adj_BC n, (infCounterGraph_adj_AC n).symm, infCounterGraph_adj_AA n⟩
  have hR3 : ∀ n : ℕ, IsThreeCycle infCounterGraph (vA (n + 1)) (vB n) (vF (n + 1)) := by
    intro n; rw [isThreeCycle_def]
    exact ⟨infCounterGraph_adj_AB n, infCounterGraph_adj_BF n,
      (infCounterGraph_adj_AF (n + 1)).symm⟩
  have hT3 : ∀ n : ℕ, IsThreeCycle infCounterGraph (vA n) (vA (n + 1)) (vC (n + 1)) := by
    intro n; rw [isThreeCycle_def]
    exact ⟨infCounterGraph_adj_AA n, infCounterGraph_adj_AC (n + 1),
      (infCounterGraph_adj_AC_next n).symm⟩
  have hAF : ∀ n : ℕ, apClassOf infCounterGraph (eAF n) = r₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [← ih, apClassOf_eq_iff]
      exact APRel.of_par (parRel_def _ _ _ ▸
        ⟨vA (k + 1), vF (k + 1), vF k, vA k, hP4 k, rfl, by simp [eAF, Sym2.eq_swap]⟩)
  have hAB : ∀ n : ℕ, apClassOf infCounterGraph (eAB n) = r₀ := by
    intro n
    rw [← hAF (n + 1), apClassOf_eq_iff]
    exact APRel.of_tri (triRel_def _ _ _ ▸
      ⟨vA (n + 1), vB n, vF (n + 1), hR3 n, Or.inl rfl,
        Or.inr (Or.inr (by simp [eAF, Sym2.eq_swap]))⟩)
  have hBF : ∀ n : ℕ, apClassOf infCounterGraph (eBF n) = r₀ := by
    intro n
    rw [← hAF (n + 1), apClassOf_eq_iff]
    exact APRel.of_tri (triRel_def _ _ _ ▸
      ⟨vA (n + 1), vB n, vF (n + 1), hR3 n, Or.inr (Or.inl rfl),
        Or.inr (Or.inr (by simp [eAF, Sym2.eq_swap]))⟩)
  have hAC : ∀ n : ℕ, apClassOf infCounterGraph (eAC n) = r₀ := by
    intro n
    rw [← hAB n, apClassOf_eq_iff]
    exact APRel.of_par (parRel_def _ _ _ ▸
      ⟨vC n, vA n, vA (n + 1), vB n, (hQ4 n).rot.rot, by simp [eAC, Sym2.eq_swap], rfl⟩)
  have hAA : ∀ n : ℕ, apClassOf infCounterGraph (eAA n) = r₀ := by
    intro n
    rw [← hAC (n + 1), apClassOf_eq_iff]
    exact APRel.of_tri (triRel_def _ _ _ ▸
      ⟨vA n, vA (n + 1), vC (n + 1), hT3 n, Or.inl rfl, Or.inr (Or.inl rfl)⟩)
  have hACn : ∀ n : ℕ, apClassOf infCounterGraph (eACn n) = r₀ := by
    intro n
    rw [← hAC (n + 1), apClassOf_eq_iff]
    exact APRel.of_tri (triRel_def _ _ _ ▸
      ⟨vA n, vA (n + 1), vC (n + 1), hT3 n,
        Or.inr (Or.inr (by simp [eACn, Sym2.eq_swap])), Or.inr (Or.inl rfl)⟩)
  have hBC : ∀ n : ℕ, apClassOf infCounterGraph (eBC n) = r₀ := by
    intro n
    rw [← hAA n, apClassOf_eq_iff]
    exact APRel.of_par (parRel_def _ _ _ ▸
      ⟨vB n, vC n, vA n, vA (n + 1), (hQ4 n).rot, rfl, rfl⟩)
  have hFF : ∀ n : ℕ, apClassOf infCounterGraph (eFF n) = r₀ := by
    intro n
    rw [← hAA n, apClassOf_eq_iff]
    exact APRel.of_par (parRel_def _ _ _ ▸
      ⟨vF (n + 1), vF n, vA n, vA (n + 1), (hP4 n).rot, by simp [eFF, Sym2.eq_swap], rfl⟩)
  have hall : ∀ e : infCounterGraph.edgeSet, apClassOf infCounterGraph e = r₀ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hdir : ∀ a b : ℕ × Fin 4, (h : infCounterDir a b) →
          apClassOf infCounterGraph ⟨s(a, b), infCounterGraph.mem_edgeSet.mpr (Or.inl h)⟩ =
            r₀ := by
        intro a b h
        rcases h with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
          ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
        · exact hAA n
        · exact hFF n
        · exact hAF n
        · exact hAB n
        · exact hBC n
        · exact hAC n
        · exact hBF n
        · exact hACn n
      rcases infCounterGraph.mem_edgeSet.mp he with h | h
      · exact hdir u v h
      · have hswap : (⟨s(u, v), he⟩ : infCounterGraph.edgeSet) =
            ⟨s(v, u), infCounterGraph.mem_edgeSet.mpr (Or.inl h)⟩ := Subtype.ext Sym2.eq_swap
        rw [hswap]; exact hdir v u h
  refine ⟨fun r₁ r₂ ↦ ?_⟩
  obtain ⟨e₁, rfl⟩ := apClassOf_surjective infCounterGraph r₁
  obtain ⟨e₂, rfl⟩ := apClassOf_surjective infCounterGraph r₂
  rw [hall e₁, hall e₂]

/-- Every 3-cycle of `infCounterGraph` is a permutation of either $R_n = (A_{n+1}, B_n, F_{n+1})$
or $T_n = (A_n, A_{n+1}, C_{n+1})$. -/
private theorem infCounterGraph_threeCycle_cases {u v w : ℕ × Fin 4}
    (h3 : IsThreeCycle infCounterGraph u v w) :
    ∃ n : ℕ,
      ({u, v, w} : Finset (ℕ × Fin 4)) = {vA (n + 1), vB n, vF (n + 1)} ∨
      ({u, v, w} : Finset (ℕ × Fin 4)) = {vA n, vA (n + 1), vC (n + 1)} := by
  rw [isThreeCycle_def] at h3
  rcases h3 with ⟨huv, hvw, hwu⟩
  have hAF_bipartite : ∀ (a b c : ℕ × Fin 4),
      a.2 ≠ 2 → a.2 ≠ 3 → b.2 ≠ 2 → b.2 ≠ 3 → c.2 ≠ 2 → c.2 ≠ 3 →
      infCounterGraph.Adj a b → infCounterGraph.Adj b c → infCounterGraph.Adj c a → False := by
    intro a b c ha2 ha3 hb2 hb3 hc2 hc3 hab hbc hca
    have hpar : ∀ x y : ℕ × Fin 4, x.2 ≠ 2 → x.2 ≠ 3 → y.2 ≠ 2 → y.2 ≠ 3 →
        infCounterGraph.Adj x y → (x.1 + x.2.val) % 2 ≠ (y.1 + y.2.val) % 2 := by
      rintro ⟨nx, ix⟩ ⟨ny, iy⟩ hx2 hx3 hy2 hy3 hxy
      match ix with
      | ⟨0, _⟩ =>
        change infCounterGraph.Adj (vA nx) (ny, iy) at hxy
        rw [adj_vA_iff] at hxy
        rcases hxy with h | ⟨hn, h⟩ | h | ⟨_, h⟩ | h | h <;>
          simp only [vA, vF, vB, vC, Prod.mk.injEq] at h hy2 hy3 <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp at hy2 hy3 ⊢ <;> omega
      | ⟨1, _⟩ =>
        change infCounterGraph.Adj (vF nx) (ny, iy) at hxy
        rw [adj_vF_iff] at hxy
        rcases hxy with h | ⟨hn, h⟩ | h | ⟨_, h⟩ <;>
          simp only [vA, vF, vB, Prod.mk.injEq] at h hy2 hy3 <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp at hy2 hy3 ⊢ <;> omega
      | ⟨2, _⟩ => exact (hx2 rfl).elim
      | ⟨3, _⟩ => exact (hx3 rfl).elim
    have h1 := hpar a b ha2 ha3 hb2 hb3 hab
    have h2 := hpar b c hb2 hb3 hc2 hc3 hbc
    have h3' := hpar c a hc2 hc3 ha2 ha3 hca
    omega
  have hFromB : ∀ (n : ℕ) (x y : ℕ × Fin 4),
      infCounterGraph.Adj (vB n) x → infCounterGraph.Adj (vB n) y →
      infCounterGraph.Adj x y →
      ({vB n, x, y} : Finset (ℕ × Fin 4)) = {vA (n + 1), vB n, vF (n + 1)} := by
    intro n x y hbx hby hxy
    rw [adj_vB_iff] at hbx hby
    rcases hbx with rfl | rfl | rfl <;> rcases hby with rfl | rfl | rfl
    · exact (infCounterGraph.loopless.irrefl _ hxy).elim
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [adj_vA_iff] at hxy
      rcases hxy with h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h <;>
        simp [vA, vF, vB, vC] at h; omega
    · ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · exact (infCounterGraph.loopless.irrefl _ hxy).elim
    · rw [adj_vF_iff] at hxy
      rcases hxy with h | ⟨_, h⟩ | h | ⟨_, h⟩ <;> simp [vA, vF, vB, vC] at h
    · rw [adj_vC_iff] at hxy
      rcases hxy with h | h | ⟨_, h⟩ <;> simp [vA, vB] at h; omega
    · rw [adj_vC_iff] at hxy
      rcases hxy with h | h | ⟨_, h⟩ <;> simp [vA, vF, vB] at h
    · exact (infCounterGraph.loopless.irrefl _ hxy).elim
  have hFromC : ∀ (n : ℕ) (x y : ℕ × Fin 4),
      infCounterGraph.Adj (vC n) x → infCounterGraph.Adj (vC n) y →
      infCounterGraph.Adj x y →
      ∃ m : ℕ, ({vC n, x, y} : Finset (ℕ × Fin 4)) = {vA m, vA (m + 1), vC (m + 1)} := by
    intro n x y hcx hcy hxy
    rw [adj_vC_iff] at hcx hcy
    rcases hcx with rfl | rfl | ⟨hn, rfl⟩ <;> rcases hcy with rfl | rfl | ⟨hn', rfl⟩
    · exact (infCounterGraph.loopless.irrefl _ hxy).elim
    · rw [adj_vB_iff] at hxy
      rcases hxy with h | h | h <;> simp [vA, vF, vC] at h
    · rw [adj_vB_iff] at hxy
      rcases hxy with h | h | h <;> simp [vA, vF, vC] at h
    · rw [adj_vA_iff] at hxy
      rcases hxy with h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h <;> simp [vA, vF, vB, vC] at h; omega
    · exact (infCounterGraph.loopless.irrefl _ hxy).elim
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
      exact ⟨m, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · rw [adj_vA_iff] at hxy
      rcases hxy with h | ⟨_, h⟩ | h | ⟨_, h⟩ | h | h <;> simp [vA, vF, vB, vC] at h; omega
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact ⟨m, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto⟩
    · exact (infCounterGraph.loopless.irrefl _ hxy).elim
  by_cases hu2 : u.2 = 2
  · rcases u with ⟨n, i⟩; dsimp only at hu2; subst hu2
    exact ⟨n, Or.inl (hFromB n v w huv hwu.symm hvw)⟩
  · by_cases hu3 : u.2 = 3
    · rcases u with ⟨n, i⟩; dsimp only at hu3; subst hu3
      rcases hFromC n v w huv hwu.symm hvw with ⟨m, hm⟩; exact ⟨m, Or.inr hm⟩
    · by_cases hv2 : v.2 = 2
      · rcases v with ⟨n, i⟩; dsimp only at hv2; subst hv2
        rw [show ({u, vB n, w} : Finset (ℕ × Fin 4)) = {vB n, u, w} by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
        exact ⟨n, Or.inl (hFromB n u w huv.symm hvw hwu.symm)⟩
      · by_cases hv3 : v.2 = 3
        · rcases v with ⟨n, i⟩; dsimp only at hv3; subst hv3
          rcases hFromC n u w huv.symm hvw hwu.symm with ⟨m, hm⟩
          rw [show ({u, vC n, w} : Finset (ℕ × Fin 4)) = {vC n, u, w} by
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
          exact ⟨m, Or.inr hm⟩
        · by_cases hw2 : w.2 = 2
          · rcases w with ⟨n, i⟩; dsimp only at hw2; subst hw2
            rw [show ({u, v, vB n} : Finset (ℕ × Fin 4)) = {vB n, u, v} by
              ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
            exact ⟨n, Or.inl (hFromB n u v hwu hvw.symm huv)⟩
          · by_cases hw3 : w.2 = 3
            · rcases w with ⟨n, i⟩; dsimp only at hw3; subst hw3
              rcases hFromC n u v hwu hvw.symm huv with ⟨m, hm⟩
              rw [show ({u, v, vC n} : Finset (ℕ × Fin 4)) = {vC n, u, v} by
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto]
              exact ⟨m, Or.inr hm⟩
            · exact (hAF_bipartite u v w hu2 hu3 hv2 hv3 hw2 hw3 huv hvw hwu).elim

/-- Any induced 4-cycle starting at `vB n` is $Q_n = (A_{n+1}, B_n, C_n, A_n)$ up to reversal. -/
private theorem inducedFourCycle_from_vB {n : ℕ} {x y z : ℕ × Fin 4}
    (h : IsInducedFourCycle infCounterGraph (vB n) x y z) :
    (x = vA (n + 1) ∧ y = vA n ∧ z = vC n) ∨ (x = vC n ∧ y = vA n ∧ z = vA (n + 1)) := by
  have hCommon : ∀ a b : ℕ × Fin 4,
      infCounterGraph.Adj (vB n) a → infCounterGraph.Adj (vB n) b →
      a ≠ b → ¬infCounterGraph.Adj a b →
      infCounterGraph.Adj a y → infCounterGraph.Adj y b → vB n ≠ y →
      (a = vA (n + 1) ∧ y = vA n ∧ b = vC n) ∨ (a = vC n ∧ y = vA n ∧ b = vA (n + 1)) := by
    intro a b hba hbb hab hno hay hyb hby
    have hAux : ∀ p q : ℕ × Fin 4,
        (p = vA (n + 1) ∨ p = vF (n + 1)) → q = vC n →
        infCounterGraph.Adj p y → infCounterGraph.Adj q y →
        p = vA (n + 1) ∧ y = vA n := by
      rintro p _ (rfl | rfl) rfl hpy hqy
      · rw [adj_vC_iff] at hqy
        rcases hqy with rfl | rfl | ⟨_, rfl⟩
        · exact (hby rfl).elim
        · exact ⟨rfl, rfl⟩
        · rw [adj_vA_iff] at hpy
          rcases hpy with h' | ⟨_, h'⟩ | h' | ⟨_, h'⟩ | h' | h' <;>
            simp [vA, vF, vB, vC] at h' <;> omega
      · rw [adj_vC_iff] at hqy
        rcases hqy with rfl | rfl | ⟨_, rfl⟩
        · exact (hby rfl).elim
        · rw [adj_vF_iff] at hpy
          rcases hpy with h' | ⟨_, h'⟩ | h' | ⟨_, h'⟩ <;> simp [vA, vF, vB] at h'
        · rw [adj_vF_iff] at hpy
          rcases hpy with h' | ⟨_, h'⟩ | h' | ⟨_, h'⟩ <;> simp [vA, vF, vB] at h'
    rw [adj_vB_iff] at hba hbb
    rcases hba with rfl | rfl | rfl <;> rcases hbb with rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact (hno (infCounterGraph_adj_AF (n + 1))).elim
    · obtain ⟨hp, hy⟩ := hAux _ _ (Or.inl rfl) rfl hay hyb.symm
      exact Or.inl ⟨hp, hy, rfl⟩
    · exact (hno (infCounterGraph_adj_AF (n + 1)).symm).elim
    · exact (hab rfl).elim
    · obtain ⟨hp, _⟩ := hAux _ _ (Or.inr rfl) rfl hay hyb.symm
      simp [vA, vF] at hp
    · obtain ⟨hp, hy⟩ := hAux _ _ (Or.inl rfl) rfl hyb.symm hay
      exact Or.inr ⟨rfl, hy, hp⟩
    · obtain ⟨hp, _⟩ := hAux _ _ (Or.inr rfl) rfl hyb.symm hay
      simp [vA, vF] at hp
    · exact (hab rfl).elim
  rw [isInducedFourCycle_def, isFourCycle_def] at h
  rcases h with ⟨⟨hby, hxz, hbx, hxy, hyz, hzb⟩, _, hno_xz⟩
  exact hCommon x z hbx hzb.symm hxz hno_xz hxy hyz hby

/-- Any induced 4-cycle starting at `vC n` is $Q_n = (A_{n+1}, B_n, C_n, A_n)$ up to reversal. -/
private theorem inducedFourCycle_from_vC {n : ℕ} {x y z : ℕ × Fin 4}
    (h : IsInducedFourCycle infCounterGraph (vC n) x y z) :
    (x = vB n ∧ y = vA (n + 1) ∧ z = vA n) ∨ (x = vA n ∧ y = vA (n + 1) ∧ z = vB n) := by
  rw [isInducedFourCycle_def, isFourCycle_def] at h
  rcases h with ⟨⟨hcy, hxz, hcx, hxy, hyz, hzc⟩, _, hno_xz⟩
  have hAux : ∀ p : ℕ × Fin 4, (p = vA n ∨ (0 < n ∧ p = vA (n - 1))) →
      infCounterGraph.Adj (vB n) y → infCounterGraph.Adj y p →
      y = vA (n + 1) ∧ p = vA n := by
    intro p hp hby hyp
    rw [adj_vB_iff] at hby
    rcases hby with rfl | rfl | rfl
    · rcases hp with rfl | ⟨_, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [adj_vA_iff] at hyp
        rcases hyp with h' | ⟨_, h'⟩ | h' | ⟨_, h'⟩ | h' | h' <;>
          simp [vA, vF, vB, vC] at h' <;> omega
    · rcases hp with rfl | ⟨_, rfl⟩ <;>
        (rw [adj_vF_iff] at hyp
         rcases hyp with h' | ⟨_, h'⟩ | h' | ⟨_, h'⟩ <;> simp [vA, vF, vB] at h')
    · exact (hcy rfl).elim
  have hcz : infCounterGraph.Adj (vC n) z := hzc.symm
  rw [adj_vC_iff] at hcx hcz
  rcases hcx with rfl | rfl | ⟨hn, rfl⟩ <;> rcases hcz with rfl | rfl | ⟨hn', rfl⟩
  · exact (hxz rfl).elim
  · obtain ⟨hy, _⟩ := hAux _ (Or.inl rfl) hxy hyz; exact Or.inl ⟨rfl, hy, rfl⟩
  · obtain ⟨_, hp⟩ := hAux _ (Or.inr ⟨hn', rfl⟩) hxy hyz
    simp [vA] at hp; omega
  · obtain ⟨hy, _⟩ := hAux _ (Or.inl rfl) hyz.symm hxy.symm; exact Or.inr ⟨rfl, hy, rfl⟩
  · exact (hxz rfl).elim
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
    exact (hno_xz (by simpa using (infCounterGraph_adj_AA m).symm)).elim
  · obtain ⟨_, hp⟩ := hAux _ (Or.inr ⟨hn, rfl⟩) hyz.symm hxy.symm
    simp [vA] at hp; omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (hno_xz (by simpa using infCounterGraph_adj_AA m)).elim
  · exact (hxz rfl).elim

end CounterGraph

/-! ### Antiparallelogram Trigonometry and Recursive Angle Schedule -/

section AntiparallelogramFlex

/-- Period-3 short side lengths $r_n \in \{1, 4/5, 7/10\}$ of the $n$-th parallelogram $Q_n$
(period-3 alternation separates $B_{n-1}$, $C_n$, and braced-parallelogram vertices at $t = 0$). -/
@[nolint defsWithUnderscore]
noncomputable def sideLen (n : ℕ) : ℝ :=
  if n % 3 = 0 then 1 else if n % 3 = 1 then 4 / 5 else 7 / 10

theorem sideLen_pos (n : ℕ) : 0 < sideLen n := by
  simp only [sideLen]; split_ifs <;> norm_num

theorem sideLen_ge (n : ℕ) : (7 : ℝ) / 10 ≤ sideLen n := by
  simp only [sideLen]; split_ifs <;> norm_num

theorem sideLen_le (n : ℕ) : sideLen n ≤ 1 := by
  simp only [sideLen]; split_ifs <;> norm_num

theorem sideLen_ne_succ (n : ℕ) : sideLen n ≠ sideLen (n + 1) := by
  simp only [sideLen]
  split_ifs <;> first | omega | norm_num

theorem sideLen_ne_add_two (n : ℕ) : sideLen n ≠ sideLen (n + 2) := by
  simp only [sideLen]
  split_ifs <;> first | omega | norm_num

/-- Base tilt angle $c_0 = 1/20$ of the initial placement. -/
@[nolint defsWithUnderscore]
noncomputable def baseAngle : ℝ := 1 / 20

theorem baseAngle_pos : 0 < baseAngle := by norm_num [baseAngle]

theorem sin_baseAngle_pos : 0 < Real.sin baseAngle :=
  Real.sin_pos_of_pos_of_le_one baseAngle_pos (by norm_num [baseAngle])

theorem sin_baseAngle_le : Real.sin baseAngle ≤ 1 / 20 := by
  have := Real.sin_le baseAngle_pos.le
  simpa [baseAngle] using this

theorem cos_baseAngle_gt : (9 : ℝ) / 10 < Real.cos baseAngle := by
  have h := Real.one_sub_sq_div_two_le_cos (x := baseAngle)
  have hval : (9 : ℝ) / 10 < 1 - baseAngle ^ 2 / 2 := by norm_num [baseAngle]
  linarith

/-- Unit vector $u(\phi) = (\cos \phi, \sin \phi) \in \mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
noncomputable def unitVec (φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos φ, Real.sin φ]

@[simp] theorem unitVec_zero (φ : ℝ) : unitVec φ 0 = Real.cos φ := by rfl
@[simp] theorem unitVec_one (φ : ℝ) : unitVec φ 1 = Real.sin φ := by rfl

theorem norm_unitVec (φ : ℝ) : ‖unitVec φ‖ = 1 := by
  have hsq : ‖unitVec φ‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_fin2, unitVec_zero, unitVec_one, Real.cos_sq_add_sin_sq]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private theorem continuous_unitVec : Continuous unitVec := by
  have h : unitVec = fun φ : ℝ ↦ rot2D φ !₂[(1 : ℝ), 0] := by
    funext φ
    apply fin2_ext <;> simp [rot2D_apply_zero, rot2D_apply_one]
  rw [h]
  exact continuous_rot2D_apply !₂[(1 : ℝ), 0]

private theorem rot2D_unitVec (θ φ : ℝ) : rot2D θ (unitVec φ) = unitVec (θ + φ) := by
  apply fin2_ext
  · simp only [rot2D_apply_zero, unitVec_zero, unitVec_one, Real.cos_add]
  · simp only [rot2D_apply_one, unitVec_zero, unitVec_one, Real.sin_add]

private theorem det2_unitVec (φ ψ : ℝ) : det2 (unitVec φ) (unitVec ψ) = Real.sin (ψ - φ) := by
  rw [det2_def, unitVec_zero, unitVec_one, unitVec_zero, unitVec_one, Real.sin_sub]; ring

private theorem inner_unitVec (φ ψ : ℝ) : ⟪unitVec φ, unitVec ψ⟫_ℝ = Real.cos (φ - ψ) := by
  rw [inner_fin2, unitVec_zero, unitVec_one, unitVec_zero, unitVec_one, Real.cos_sub]

/-- Explicit closed-form antiparallelogram angle map
$\psi_r(\beta) = \beta / 2 - \arcsin((r/2)\sin(\beta/2))$. -/
@[nolint defsWithUnderscore]
noncomputable def antiParAngle (r β : ℝ) : ℝ :=
  β / 2 - Real.arcsin (r / 2 * Real.sin (β / 2))

private theorem continuous_antiParAngle (r : ℝ) : Continuous (antiParAngle r) :=
  (continuous_id.div_const 2).sub
    (Real.continuous_arcsin.comp
      (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))))

private theorem antiParAngle_zero (r : ℝ) : antiParAngle r 0 = 0 := by
  simp [antiParAngle]

private theorem antiParAngle_bounds {r β : ℝ} (hr0 : 7 / 10 ≤ r) (hr1 : r ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4) :
    0 ≤ antiParAngle r β ∧ antiParAngle r β ≤ β / 2 := by
  have hpi := Real.pi_gt_three
  have hsin_nn : 0 ≤ Real.sin (β / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (β / 2) ≤ β / 2 := Real.sin_le (by linarith)
  have harg_nn : 0 ≤ r / 2 * Real.sin (β / 2) := by positivity
  have harg_le_sin : r / 2 * Real.sin (β / 2) ≤ Real.sin (β / 2) := by nlinarith
  have harg_le1 : r / 2 * Real.sin (β / 2) ≤ 1 := by linarith
  have harcsin_nn : 0 ≤ Real.arcsin (r / 2 * Real.sin (β / 2)) :=
    Real.arcsin_nonneg.mpr harg_nn
  have harcsin_le : Real.arcsin (r / 2 * Real.sin (β / 2)) ≤ β / 2 := by
    rw [Real.arcsin_le_iff_le_sin ⟨by linarith, harg_le1⟩ ⟨by linarith, by linarith⟩]
    exact harg_le_sin
  simp only [antiParAngle]
  exact ⟨by linarith, by linarith⟩

/-- Exact antiparallelogram length preservation identity: for $r \in [7/10, 1]$ and
$\beta \in [0, 1/4]$, setting $\psi = \mathrm{antiParAngle}\,r\,\beta$ gives
$\|2\,u(-\psi) + r\,u(-\beta) - r\,u(0)\| = 2$. -/
private theorem antiParAngle_norm_eq {r β : ℝ} (hr0 : 7 / 10 ≤ r) (hr1 : r ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 4) :
    ‖(2 : ℝ) • unitVec (-antiParAngle r β) + r • unitVec (-β) - r • unitVec 0‖ = 2 := by
  have hpi := Real.pi_gt_three
  have hsin_nn : 0 ≤ Real.sin (β / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_le : Real.sin (β / 2) ≤ β / 2 := Real.sin_le (by linarith)
  have harg_nn : 0 ≤ r / 2 * Real.sin (β / 2) := by positivity
  have harg_le1 : r / 2 * Real.sin (β / 2) ≤ 1 := by nlinarith
  set ψ := antiParAngle r β
  have hsin_eq : Real.sin (β / 2 - ψ) = r / 2 * Real.sin (β / 2) := by
    have hsub : β / 2 - ψ = Real.arcsin (r / 2 * Real.sin (β / 2)) := by
      simp only [ψ, antiParAngle]; ring
    rw [hsub]
    exact Real.sin_arcsin (by linarith) harg_le1
  have hsq : ‖(2 : ℝ) • unitVec (-ψ) + r • unitVec (-β) - r • unitVec 0‖ ^ 2 = (2 : ℝ) ^ 2 := by
    rw [norm_sq_fin2]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero, Real.cos_neg, Real.sin_neg]
    have h1 := Real.cos_sq_add_sin_sq ψ
    have h2 := Real.cos_sq_add_sin_sq β
    have hcos_b : Real.cos β = 1 - 2 * Real.sin (β / 2) ^ 2 := by
      have := Real.cos_two_mul (β / 2)
      have hc := Real.cos_sq_add_sin_sq (β / 2)
      have h2b : 2 * (β / 2) = β := by ring
      rw [h2b] at this; linarith
    have hcos_diff : (Real.cos ψ * Real.cos β + Real.sin ψ * Real.sin β) - Real.cos ψ =
        -2 * Real.sin (β / 2) * Real.sin (β / 2 - ψ) := by
      have hA := Real.cos_sub (β / 2) (β / 2 - ψ)
      have hB := Real.cos_add (β / 2) (β / 2 - ψ)
      have ha : β / 2 - (β / 2 - ψ) = ψ := by ring
      have hb : β / 2 + (β / 2 - ψ) = β - ψ := by ring
      rw [ha] at hA; rw [hb, Real.cos_sub] at hB; linarith
    have hexpand :
        (2 * Real.cos ψ + r * Real.cos β - r * 1) ^ 2 +
          (2 * -Real.sin ψ + r * -Real.sin β - r * 0) ^ 2 =
        4 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) +
          r ^ 2 * (Real.cos β ^ 2 + Real.sin β ^ 2) + r ^ 2 - 2 * r ^ 2 * Real.cos β +
          4 * r * ((Real.cos ψ * Real.cos β + Real.sin ψ * Real.sin β) - Real.cos ψ) := by
      ring
    rw [hexpand, h1, h2, hcos_diff, hcos_b, hsin_eq]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Flip time $t_n = 2^{-(n+1)}$ at which parallelogram $Q_n$ passes through its flat position
and flips to an antiparallelogram. -/
@[nolint defsWithUnderscore]
noncomputable def flipTime (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1)

private theorem flipTime_pos (n : ℕ) : 0 < flipTime n := by simp only [flipTime]; positivity

private theorem flipTime_succ (n : ℕ) : flipTime (n + 1) = flipTime n / 2 := by
  simp only [flipTime, pow_succ]; ring

private theorem flipTime_succ_lt (n : ℕ) : flipTime (n + 1) < flipTime n := by
  rw [flipTime_succ]; linarith [flipTime_pos n]

/-- Continuous ramp from $0$ at $t_{n+1}$ to $c_0$ at $t_n$. -/
@[nolint defsWithUnderscore]
noncomputable def rampAngle (n : ℕ) (t : ℝ) : ℝ :=
  baseAngle * min 1 (max 0 ((t - flipTime (n + 1)) / (flipTime n - flipTime (n + 1))))

private theorem continuous_rampAngle (n : ℕ) : Continuous (rampAngle n) :=
  continuous_const.mul
    (continuous_const.min
      (continuous_const.max ((continuous_id.sub continuous_const).div_const _)))

private theorem rampAngle_eq_zero_of_le {n : ℕ} {t : ℝ} (ht : t ≤ flipTime (n + 1)) :
    rampAngle n t = 0 := by
  have hden : 0 < flipTime n - flipTime (n + 1) := sub_pos.mpr (flipTime_succ_lt n)
  have hdiv : (t - flipTime (n + 1)) / (flipTime n - flipTime (n + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le
  simp only [rampAngle, max_eq_left hdiv, min_eq_right zero_le_one, mul_zero]

private theorem rampAngle_eq_baseAngle_of_ge {n : ℕ} {t : ℝ} (ht : flipTime n ≤ t) :
    rampAngle n t = baseAngle := by
  have hden : 0 < flipTime n - flipTime (n + 1) := sub_pos.mpr (flipTime_succ_lt n)
  have hdiv : 1 ≤ (t - flipTime (n + 1)) / (flipTime n - flipTime (n + 1)) := by
    rw [one_le_div hden]; linarith
  simp only [rampAngle, max_eq_right (le_trans zero_le_one hdiv), min_eq_left hdiv, mul_one]

private theorem rampAngle_bounds (n : ℕ) (t : ℝ) :
    0 ≤ rampAngle n t ∧ rampAngle n t ≤ baseAngle := by
  have h1 : 0 ≤ min (1 : ℝ) (max 0 ((t - flipTime (n + 1)) / (flipTime n - flipTime (n + 1)))) :=
    le_min zero_le_one (le_max_left _ _)
  have h2 : min (1 : ℝ) (max 0 ((t - flipTime (n + 1)) / (flipTime n - flipTime (n + 1)))) ≤ 1 :=
    min_le_left _ _
  have hb := baseAngle_pos.le
  simp only [rampAngle]
  exact ⟨mul_nonneg hb h1, by nlinarith⟩

private theorem rampAngle_pos_of_gt {n : ℕ} {t : ℝ} (ht : flipTime (n + 1) < t) :
    0 < rampAngle n t := by
  have hden : 0 < flipTime n - flipTime (n + 1) := sub_pos.mpr (flipTime_succ_lt n)
  have hdiv : 0 < (t - flipTime (n + 1)) / (flipTime n - flipTime (n + 1)) :=
    div_pos (sub_pos.mpr ht) hden
  have hmin : 0 < min (1 : ℝ)
      (max 0 ((t - flipTime (n + 1)) / (flipTime n - flipTime (n + 1)))) :=
    lt_min zero_lt_one (lt_max_of_lt_right hdiv)
  exact mul_pos baseAngle_pos hmin

/-- Recursively defined rotation angle $\beta_n(t)$ of the edge $A_n C_n$. -/
@[nolint defsWithUnderscore]
noncomputable def betaAngle : ℕ → ℝ → ℝ
  | 0, t => max 0 ((t - flipTime 0) / 4)
  | n + 1, t => rampAngle n t + antiParAngle (sideLen n) (betaAngle n t)

private theorem continuous_betaAngle (n : ℕ) : Continuous (betaAngle n) := by
  induction n with
  | zero => exact continuous_const.max ((continuous_id.sub continuous_const).div_const 4)
  | succ k ih => exact (continuous_rampAngle k).add ((continuous_antiParAngle (sideLen k)).comp ih)

private theorem betaAngle_eq_zero_of_le (n : ℕ) {t : ℝ} (ht : t ≤ flipTime n) :
    betaAngle n t = 0 := by
  induction n with
  | zero => simp only [betaAngle]; exact max_eq_left (by linarith)
  | succ k ih =>
    simp only [betaAngle]
    rw [rampAngle_eq_zero_of_le ht, ih (le_trans ht (flipTime_succ_lt k).le),
      antiParAngle_zero, add_zero]

theorem betaAngle_zero (n : ℕ) : betaAngle n 0 = 0 :=
  betaAngle_eq_zero_of_le n (flipTime_pos n).le

private theorem betaAngle_bounds (n : ℕ) {t : ℝ} (ht1 : t < 1) :
    0 ≤ betaAngle n t ∧ betaAngle n t ≤ 1 / 8 := by
  induction n with
  | zero =>
    simp only [betaAngle, flipTime]
    exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  | succ k ih =>
    simp only [betaAngle]
    have hr := rampAngle_bounds k t
    have ha := antiParAngle_bounds (sideLen_ge k) (sideLen_le k) ih.1 (by linarith [ih.2])
    have hb : baseAngle = 1 / 20 := rfl
    exact ⟨by linarith, by linarith [hr.2, ha.2, ih.2]⟩

private theorem betaAngle_succ_pos_of_gt (n : ℕ) {t : ℝ} (ht1 : t < 1)
    (ht : flipTime (n + 1) < t) : 0 < betaAngle (n + 1) t := by
  simp only [betaAngle]
  have hr := rampAngle_pos_of_gt ht
  have hb := betaAngle_bounds n ht1
  have ha := antiParAngle_bounds (sideLen_ge n) (sideLen_le n) hb.1 (by linarith [hb.2])
  linarith

/-- Spine edge angle $\theta_n(t) = c_0 - \beta_{n+1}(t)$. -/
@[nolint defsWithUnderscore]
noncomputable def spineAngle (n : ℕ) (t : ℝ) : ℝ :=
  baseAngle - betaAngle (n + 1) t

private theorem continuous_spineAngle (n : ℕ) : Continuous (spineAngle n) :=
  continuous_const.sub (continuous_betaAngle (n + 1))

private theorem spineAngle_zero (n : ℕ) : spineAngle n 0 = baseAngle := by
  simp [spineAngle, betaAngle_zero]

/-- Recursive spine vertex position $A_n(t)$ with $A_0(t) = 0$ and
$A_{n+1}(t) = A_n(t) - 2\,u(\theta_n(t))$. -/
@[nolint defsWithUnderscore]
noncomputable def spinePos : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | n + 1, t => spinePos n t - (2 : ℝ) • unitVec (spineAngle n t)

theorem spinePos_zero_index (t : ℝ) : spinePos 0 t = 0 := by rfl

private theorem continuous_spinePos (n : ℕ) : Continuous (spinePos n) := by
  induction n with
  | zero => exact continuous_const
  | succ k ih =>
    have h2 : Continuous (fun t : ℝ ↦ (2 : ℝ) • unitVec (spineAngle k t)) :=
      (continuous_const_smul (2 : ℝ)).comp (continuous_unitVec.comp (continuous_spineAngle k))
    exact ih.sub h2

theorem spinePos_zero (n : ℕ) :
    spinePos n 0 = (-((2 * n : ℝ))) • unitVec baseAngle := by
  induction n with
  | zero => simp [spinePos]
  | succ k ih =>
    simp only [spinePos, ih, spineAngle_zero]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast; ring

/-- Vertical strut offset $e_F = (0, -3)$ from $A_n$ to $F_n$. -/
@[nolint defsWithUnderscore]
def strutVec : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, -3]

@[simp] theorem strutVec_zero : strutVec 0 = 0 := by rfl
@[simp] theorem strutVec_one : strutVec 1 = -3 := by rfl

/-- Explicit continuous 1-parameter family of placements
$\rho_t : \mathbb{N} \times \mathrm{Fin}\,4 \to \mathbb{R}^2$ for $t \in [0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def infCounterPath (t : ℝ) : ℕ × Fin 4 → EuclideanSpace ℝ (Fin 2)
  | (n, ⟨0, _⟩) => spinePos n t
  | (n, ⟨1, _⟩) => spinePos n t + strutVec
  | (n, ⟨2, _⟩) => spinePos (n + 1) t + sideLen n • unitVec 0
  | (n, ⟨3, _⟩) => spinePos n t + sideLen n • unitVec (-betaAngle n t)

/-- The initial placement $\rho = \rho_0$ of the countably infinite counterexample framework. -/
@[nolint defsWithUnderscore]
noncomputable def infCounterPlacement : ℕ × Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  infCounterPath 0

theorem infCounterPlacement_def : infCounterPlacement = infCounterPath 0 := by rfl

theorem infCounterPath_vA (t : ℝ) (n : ℕ) :
    infCounterPath t (vA n) = spinePos n t := by rfl

theorem infCounterPath_vF (t : ℝ) (n : ℕ) :
    infCounterPath t (vF n) = spinePos n t + strutVec := by rfl

theorem infCounterPath_vB (t : ℝ) (n : ℕ) :
    infCounterPath t (vB n) = spinePos (n + 1) t + sideLen n • unitVec 0 := by rfl

theorem infCounterPath_vC (t : ℝ) (n : ℕ) :
    infCounterPath t (vC n) = spinePos n t + sideLen n • unitVec (-betaAngle n t) := by rfl

theorem continuous_infCounterPath : Continuous infCounterPath := by
  rw [continuous_pi_iff]
  rintro ⟨n, i⟩
  match i with
  | ⟨0, _⟩ => exact continuous_spinePos n
  | ⟨1, _⟩ => exact (continuous_spinePos n).add continuous_const
  | ⟨2, _⟩ => exact (continuous_spinePos (n + 1)).add continuous_const
  | ⟨3, _⟩ =>
    have hterm : Continuous (fun t : ℝ ↦ sideLen n • unitVec (-betaAngle n t)) :=
      (continuous_const_smul (sideLen n)).comp
        (continuous_unitVec.comp (continuous_betaAngle n).neg)
    exact (continuous_spinePos n).add hterm

/-- Edge length preservation along `infCounterPath t` for all $t \in [0, 1)$. -/
theorem infCounterPath_equivalent {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    EuclideanGeometry.AreFrameworkEquivalent infCounterGraph infCounterPlacement
      (infCounterPath t) := by
  have hdir : ∀ u v : ℕ × Fin 4, infCounterDir u v →
      ‖infCounterPlacement u - infCounterPlacement v‖ =
        ‖infCounterPath t u - infCounterPath t v‖ := by
    intro u v h
    rcases h with ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
      ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ | ⟨n, rfl, rfl⟩
    · have hv : ∀ s : ℝ, infCounterPath s (vA n) - infCounterPath s (vA (n + 1)) =
          (2 : ℝ) • unitVec (spineAngle n s) := by
        intro s; simp only [infCounterPath_vA, spinePos]; abel
      rw [infCounterPlacement, hv 0, hv t, norm_smul, norm_smul, norm_unitVec, norm_unitVec]
    · have hv : ∀ s : ℝ, infCounterPath s (vF n) - infCounterPath s (vF (n + 1)) =
          (2 : ℝ) • unitVec (spineAngle n s) := by
        intro s; simp only [infCounterPath_vF, spinePos]; abel
      rw [infCounterPlacement, hv 0, hv t, norm_smul, norm_smul, norm_unitVec, norm_unitVec]
    · have hv : ∀ s : ℝ, infCounterPath s (vA n) - infCounterPath s (vF n) = -strutVec := by
        intro s; simp only [infCounterPath_vA, infCounterPath_vF]; abel
      rw [infCounterPlacement, hv 0, hv t]
    · have hv : ∀ s : ℝ, infCounterPath s (vA (n + 1)) - infCounterPath s (vB n) =
          -(sideLen n • unitVec 0) := by
        intro s; simp only [infCounterPath_vA, infCounterPath_vB]; abel
      rw [infCounterPlacement, hv 0, hv t]
    · have hv : ∀ s : ℝ, infCounterPath s (vC n) - infCounterPath s (vB n) =
          (2 : ℝ) • unitVec (spineAngle n s) +
            sideLen n • unitVec (-betaAngle n s) - sideLen n • unitVec 0 := by
        intro s; simp only [infCounterPath_vB, infCounterPath_vC, spinePos]; abel
      have h0 : ‖infCounterPlacement (vB n) - infCounterPlacement (vC n)‖ = 2 := by
        rw [norm_sub_rev, infCounterPlacement, hv 0, betaAngle_zero, neg_zero, add_sub_cancel_right,
          norm_smul, norm_unitVec, Real.norm_of_nonneg (by norm_num), mul_one]
      have ht_norm : ‖infCounterPath t (vB n) - infCounterPath t (vC n)‖ = 2 := by
        rw [norm_sub_rev, hv t]
        rcases le_or_gt t (flipTime n) with hle | hgt
        · rw [betaAngle_eq_zero_of_le n hle, neg_zero, add_sub_cancel_right,
            norm_smul, norm_unitVec, Real.norm_of_nonneg (by norm_num), mul_one]
        · have hsp : spineAngle n t = -antiParAngle (sideLen n) (betaAngle n t) := by
            simp only [spineAngle, betaAngle, rampAngle_eq_baseAngle_of_ge hgt.le]; ring
          rw [hsp]
          have hb := betaAngle_bounds n ht.2
          exact antiParAngle_norm_eq (sideLen_ge n) (sideLen_le n) hb.1 (by linarith [hb.2])
      rw [h0, ht_norm]
    · have hv : ∀ s : ℝ, infCounterPath s (vC n) - infCounterPath s (vA n) =
          sideLen n • unitVec (-betaAngle n s) := by
        intro s; simp only [infCounterPath_vA, infCounterPath_vC]; abel
      rw [norm_sub_rev, norm_sub_rev (infCounterPath t (vA n)), infCounterPlacement,
        hv 0, hv t, norm_smul, norm_smul, norm_unitVec, norm_unitVec]
    · have hv : ∀ s : ℝ, infCounterPath s (vB n) - infCounterPath s (vF (n + 1)) =
          sideLen n • unitVec 0 - strutVec := by
        intro s; simp only [infCounterPath_vB, infCounterPath_vF]; abel
      rw [infCounterPlacement, hv 0, hv t]
    · have hv : ∀ s : ℝ, infCounterPath s (vC (n + 1)) - infCounterPath s (vA n) =
          rot2D (-betaAngle (n + 1) s)
            (sideLen (n + 1) • unitVec 0 - (2 : ℝ) • unitVec baseAngle) := by
        intro s
        simp only [infCounterPath_vA, infCounterPath_vC, spinePos, map_sub, map_smul,
          rot2D_unitVec, add_zero, spineAngle]
        have harg : -betaAngle (n + 1) s + baseAngle = baseAngle - betaAngle (n + 1) s := by ring
        rw [harg]; abel
      rw [norm_sub_rev, norm_sub_rev (infCounterPath t (vA n)), infCounterPlacement,
        hv 0, hv t, (rot2D _).norm_map, (rot2D _).norm_map]
  intro u v huv
  rcases huv with h | h
  · exact hdir u v h
  · rw [norm_sub_rev, norm_sub_rev (infCounterPath t u)]
    exact hdir v u h

end AntiparallelogramFlex

/-! ### Injectivity, Parallelogram Placement, Walk-Independence, and Flexibility -/

section CounterexampleProperties

/-- Linear separating functional $L(p) = p_0 \sin c_0 - p_1 \cos c_0$. -/
private noncomputable def sepFunc (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * Real.sin baseAngle - p 1 * Real.cos baseAngle

private theorem sepFunc_vA (n : ℕ) : sepFunc (infCounterPlacement (vA n)) = 0 := by
  simp only [sepFunc, infCounterPlacement, infCounterPath_vA, spinePos_zero, PiLp.smul_apply,
    smul_eq_mul, unitVec_zero, unitVec_one]; ring

private theorem sepFunc_vF (n : ℕ) :
    sepFunc (infCounterPlacement (vF n)) = 3 * Real.cos baseAngle := by
  simp only [sepFunc, infCounterPlacement, infCounterPath_vF, spinePos_zero, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, unitVec_zero, unitVec_one, strutVec_zero, strutVec_one]; ring

private theorem sepFunc_vB (n : ℕ) :
    sepFunc (infCounterPlacement (vB n)) = sideLen n * Real.sin baseAngle := by
  simp only [sepFunc, infCounterPlacement, infCounterPath_vB, spinePos_zero, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero]; ring

private theorem sepFunc_vC (n : ℕ) :
    sepFunc (infCounterPlacement (vC n)) = sideLen n * Real.sin baseAngle := by
  simp only [sepFunc, infCounterPlacement, infCounterPath_vC, spinePos_zero, betaAngle_zero,
    neg_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero, unitVec_one,
    Real.cos_zero, Real.sin_zero]; ring

/-- `infCounterPlacement` is injective. -/
theorem infCounterPlacement_injective : Function.Injective infCounterPlacement := by
  have hsin := sin_baseAngle_pos
  have hsin_le := sin_baseAngle_le
  have hcos := cos_baseAngle_gt
  have hBC_pos : ∀ k, 0 < sideLen k * Real.sin baseAngle := fun k ↦ mul_pos (sideLen_pos k) hsin
  have hBC_lt_F : ∀ k, sideLen k * Real.sin baseAngle < 3 * Real.cos baseAngle := by
    intro k
    have hle : sideLen k * Real.sin baseAngle ≤ 1 * (1 / 20) :=
      mul_le_mul (sideLen_le k) hsin_le hsin.le zero_le_one
    linarith
  have hBC_ne : ∀ n m, infCounterPlacement (vB n) ≠ infCounterPlacement (vC m) := by
    intro n m hEq
    have hx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hEq
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
    simp only [infCounterPlacement, infCounterPath_vB, infCounterPath_vC, spinePos_zero,
      betaAngle_zero, neg_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero] at hx hy
    have hnm : ((n + 1 : ℕ) : ℝ) = m := by nlinarith
    have hm : m = n + 1 := (Nat.cast_injective hnm).symm
    subst hm
    exact sideLen_ne_succ n (by linarith)
  have hAux : ∀ (n m : ℕ) (i j : Fin 4), i ≤ j →
      infCounterPlacement (n, i) = infCounterPlacement (m, j) → (n, i) = (m, j) := by
    intro n m i j hij hEq
    have hsep := congrArg sepFunc hEq
    have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hEq
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      simp only [infCounterPlacement, infCounterPath, spinePos_zero, PiLp.smul_apply,
        smul_eq_mul, unitVec_one] at hy
      exact Prod.ext (Nat.cast_injective (by nlinarith : (n : ℝ) = m)) rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change sepFunc (infCounterPlacement (vA n)) = sepFunc (infCounterPlacement (vF m)) at hsep
      rw [sepFunc_vA, sepFunc_vF] at hsep; linarith
    | ⟨0, _⟩, ⟨2, _⟩ =>
      change sepFunc (infCounterPlacement (vA n)) = sepFunc (infCounterPlacement (vB m)) at hsep
      rw [sepFunc_vA, sepFunc_vB] at hsep; linarith [hBC_pos m]
    | ⟨0, _⟩, ⟨3, _⟩ =>
      change sepFunc (infCounterPlacement (vA n)) = sepFunc (infCounterPlacement (vC m)) at hsep
      rw [sepFunc_vA, sepFunc_vC] at hsep; linarith [hBC_pos m]
    | ⟨1, _⟩, ⟨1, _⟩ =>
      simp only [infCounterPlacement, infCounterPath, spinePos_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, unitVec_one, strutVec_one] at hy
      exact Prod.ext (Nat.cast_injective (by nlinarith : (n : ℝ) = m)) rfl
    | ⟨1, _⟩, ⟨2, _⟩ =>
      change sepFunc (infCounterPlacement (vF n)) = sepFunc (infCounterPlacement (vB m)) at hsep
      rw [sepFunc_vF, sepFunc_vB] at hsep; linarith [hBC_lt_F m]
    | ⟨1, _⟩, ⟨3, _⟩ =>
      change sepFunc (infCounterPlacement (vF n)) = sepFunc (infCounterPlacement (vC m)) at hsep
      rw [sepFunc_vF, sepFunc_vC] at hsep; linarith [hBC_lt_F m]
    | ⟨2, _⟩, ⟨2, _⟩ =>
      simp only [infCounterPlacement, infCounterPath, spinePos_zero, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, unitVec_one, Real.sin_zero] at hy
      have hnm : ((n + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by nlinarith
      exact Prod.ext (Nat.succ.inj (Nat.cast_injective hnm)) rfl
    | ⟨2, _⟩, ⟨3, _⟩ => exact (hBC_ne n m hEq).elim
    | ⟨3, _⟩, ⟨3, _⟩ =>
      simp only [infCounterPlacement, infCounterPath, spinePos_zero, betaAngle_zero, neg_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_one, Real.sin_zero] at hy
      exact Prod.ext (Nat.cast_injective (by nlinarith : (n : ℝ) = m)) rfl
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ |
      ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ => simp at hij
  rintro ⟨n, i⟩ ⟨m, j⟩ hEq
  rcases le_total i j with hij | hji
  · exact hAux n m i j hij hEq
  · exact (hAux m n j i hji hEq.symm).symm

private theorem isNonDegenerateParallelogram_rev {V : Type*} {ρ : V → EuclideanSpace ℝ (Fin 2)}
    {u v w z : V} (h : IsNonDegenerateParallelogram ρ u v w z) :
    IsNonDegenerateParallelogram ρ u z w v := by
  have hother := h.other_sides
  rw [isNonDegenerateParallelogram_def] at h ⊢
  refine ⟨hother.symm, ?_⟩
  rw [det2_swap]
  exact neg_ne_zero.mpr h.2

private theorem isInducedFourCycle_rot {V : Type*} {G : SimpleGraph V} {u v w z : V}
    (h : IsInducedFourCycle G u v w z) : IsInducedFourCycle G v w z u := by
  rw [isInducedFourCycle_def, isFourCycle_def] at h ⊢
  exact ⟨⟨h.1.2.1, h.1.1.symm, h.1.2.2.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2, h.1.2.2.1⟩,
    h.2.2, fun hadj ↦ h.2.1 hadj.symm⟩

/-- Every induced 4-cycle of `infCounterGraph` forms a non-degenerate parallelogram under
`infCounterPlacement`. -/
theorem infCounterPlacement_parallelograms {u v w z : ℕ × Fin 4}
    (h : IsInducedFourCycle infCounterGraph u v w z) :
    IsNonDegenerateParallelogram infCounterPlacement u v w z := by
  have hQ : ∀ n : ℕ, IsNonDegenerateParallelogram infCounterPlacement
      (vA (n + 1)) (vB n) (vC n) (vA n) := by
    intro n
    rw [isNonDegenerateParallelogram_def]
    have h1 : infCounterPlacement (vB n) - infCounterPlacement (vA (n + 1)) =
        sideLen n • unitVec 0 := by
      simp only [infCounterPlacement, infCounterPath_vA, infCounterPath_vB]; abel
    have h2 : infCounterPlacement (vC n) - infCounterPlacement (vA n) =
        sideLen n • unitVec 0 := by
      simp only [infCounterPlacement, infCounterPath_vA, infCounterPath_vC, betaAngle_zero,
        neg_zero]; abel
    have h3 : infCounterPlacement (vA n) - infCounterPlacement (vA (n + 1)) =
        (2 : ℝ) • unitVec baseAngle := by
      simp only [infCounterPlacement, infCounterPath_vA, spinePos, spineAngle_zero]; abel
    refine ⟨h1.trans h2.symm, ?_⟩
    rw [h1, h3, det2_smul_left, det2_smul_right, det2_unitVec, sub_zero]
    exact mul_ne_zero (sideLen_pos n).ne' (mul_ne_zero two_ne_zero sin_baseAngle_pos.ne')
  have hFromB : ∀ n a b c, IsInducedFourCycle infCounterGraph (vB n) a b c →
      IsNonDegenerateParallelogram infCounterPlacement (vB n) a b c := by
    intro n a b c hB
    rcases inducedFourCycle_from_vB hB with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact isNonDegenerateParallelogram_rev (hQ n).rot
    · exact (hQ n).rot
  have hFromC : ∀ n a b c, IsInducedFourCycle infCounterGraph (vC n) a b c →
      IsNonDegenerateParallelogram infCounterPlacement (vC n) a b c := by
    intro n a b c hC
    rcases inducedFourCycle_from_vC hC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact isNonDegenerateParallelogram_rev (hQ n).rot.rot
    · exact (hQ n).rot.rot
  by_cases hu2 : u.2 = 2
  · rcases u with ⟨n, i⟩; dsimp only at hu2; subst hu2; exact hFromB n v w z h
  · by_cases hv2 : v.2 = 2
    · rcases v with ⟨n, i⟩; dsimp only at hv2; subst hv2
      exact (hFromB n w z u (isInducedFourCycle_rot h)).rot.rot.rot
    · by_cases hw2 : w.2 = 2
      · rcases w with ⟨n, i⟩; dsimp only at hw2; subst hw2
        exact (hFromB n z u v (isInducedFourCycle_rot (isInducedFourCycle_rot h))).rot.rot
      · by_cases hz2 : z.2 = 2
        · rcases z with ⟨n, i⟩; dsimp only at hz2; subst hz2
          exact (hFromB n u v w
            (isInducedFourCycle_rot (isInducedFourCycle_rot (isInducedFourCycle_rot h)))).rot
        · by_cases hu3 : u.2 = 3
          · rcases u with ⟨n, i⟩; dsimp only at hu3; subst hu3; exact hFromC n v w z h
          · by_cases hv3 : v.2 = 3
            · rcases v with ⟨n, i⟩; dsimp only at hv3; subst hv3
              exact (hFromC n w z u (isInducedFourCycle_rot h)).rot.rot.rot
            · by_cases hw3 : w.2 = 3
              · rcases w with ⟨n, i⟩; dsimp only at hw3; subst hw3
                exact (hFromC n z u v
                  (isInducedFourCycle_rot (isInducedFourCycle_rot h))).rot.rot
              · by_cases hz3 : z.2 = 3
                · rcases z with ⟨n, i⟩; dsimp only at hz3; subst hz3
                  exact (hFromC n u v w
                    (isInducedFourCycle_rot
                      (isInducedFourCycle_rot (isInducedFourCycle_rot h)))).rot
                · rw [isInducedFourCycle_def, isFourCycle_def] at h
                  rcases h with ⟨⟨huw, hvz, huv, hvw, hwz, hzu⟩, _, _⟩
                  have hAdj : ∀ a b : ℕ × Fin 4, a.2 ≠ 2 → a.2 ≠ 3 → b.2 ≠ 2 → b.2 ≠ 3 →
                      infCounterGraph.Adj a b →
                      ((b.2.val : ℤ) - a.2.val = 0 ∧
                        ((b.1 : ℤ) - a.1 = 1 ∨ (b.1 : ℤ) - a.1 = -1)) ∨
                      ((b.1 : ℤ) - a.1 = 0 ∧
                        ((b.2.val : ℤ) - a.2.val = 1 ∨ (b.2.val : ℤ) - a.2.val = -1)) := by
                    rintro ⟨na, ia⟩ ⟨nb, ib⟩ ha2 ha3 hb2 hb3 hadj
                    match ia with
                    | ⟨0, _⟩ =>
                      change infCounterGraph.Adj (vA na) (nb, ib) at hadj
                      rw [adj_vA_iff] at hadj
                      rcases hadj with h' | ⟨hn, h'⟩ | h' | ⟨_, h'⟩ | h' | h' <;>
                        simp only [vA, vF, vB, vC, Prod.mk.injEq] at h' <;>
                        rcases h' with ⟨rfl, rfl⟩
                      · exact Or.inl ⟨by simp, Or.inl (by omega)⟩
                      · exact Or.inl ⟨by simp, Or.inr (by omega)⟩
                      · exact Or.inr ⟨by simp, Or.inl (by simp)⟩
                      · exact (hb2 rfl).elim
                      · exact (hb3 rfl).elim
                      · exact (hb3 rfl).elim
                    | ⟨1, _⟩ =>
                      change infCounterGraph.Adj (vF na) (nb, ib) at hadj
                      rw [adj_vF_iff] at hadj
                      rcases hadj with h' | ⟨hn, h'⟩ | h' | ⟨_, h'⟩ <;>
                        simp only [vA, vF, vB, Prod.mk.injEq] at h' <;>
                        rcases h' with ⟨rfl, rfl⟩
                      · exact Or.inl ⟨by simp, Or.inl (by omega)⟩
                      · exact Or.inl ⟨by simp, Or.inr (by omega)⟩
                      · exact Or.inr ⟨by simp, Or.inr (by simp)⟩
                      · exact (hb2 rfl).elim
                    | ⟨2, _⟩ => exact (ha2 rfl).elim
                    | ⟨3, _⟩ => exact (ha3 rfl).elim
                  have hne_uw : (u.1 : ℤ) ≠ w.1 ∨ (u.2.val : ℤ) ≠ w.2.val := by
                    by_contra hc; push Not at hc
                    exact huw (Prod.ext (by omega) (Fin.ext (by omega)))
                  have hne_vz : (v.1 : ℤ) ≠ z.1 ∨ (v.2.val : ℤ) ≠ z.2.val := by
                    by_contra hc; push Not at hc
                    exact hvz (Prod.ext (by omega) (Fin.ext (by omega)))
                  have hrect : ∀ (dx1 dy1 dx2 dy2 dx3 dy3 dx4 dy4 : ℤ),
                      ((dy1 = 0 ∧ (dx1 = 1 ∨ dx1 = -1)) ∨ (dx1 = 0 ∧ (dy1 = 1 ∨ dy1 = -1))) →
                      ((dy2 = 0 ∧ (dx2 = 1 ∨ dx2 = -1)) ∨ (dx2 = 0 ∧ (dy2 = 1 ∨ dy2 = -1))) →
                      ((dy3 = 0 ∧ (dx3 = 1 ∨ dx3 = -1)) ∨ (dx3 = 0 ∧ (dy3 = 1 ∨ dy3 = -1))) →
                      ((dy4 = 0 ∧ (dx4 = 1 ∨ dx4 = -1)) ∨ (dx4 = 0 ∧ (dy4 = 1 ∨ dy4 = -1))) →
                      dx1 + dx2 + dx3 + dx4 = 0 → dy1 + dy2 + dy3 + dy4 = 0 →
                      (dx1 + dx2 ≠ 0 ∨ dy1 + dy2 ≠ 0) → (dx2 + dx3 ≠ 0 ∨ dy2 + dy3 ≠ 0) →
                      dx1 = -dx3 ∧ dy1 = -dy3 ∧ dx1 * (-dy4) - dy1 * (-dx4) ≠ 0 := by
                    intro dx1 dy1 dx2 dy2 dx3 dy3 dx4 dy4 s1 s2 s3 s4
                    rcases s1 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
                      rcases s2 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
                      rcases s3 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
                      rcases s4 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;>
                      decide
                  have hr := hrect ((v.1 : ℤ) - u.1) ((v.2.val : ℤ) - u.2.val)
                    ((w.1 : ℤ) - v.1) ((w.2.val : ℤ) - v.2.val)
                    ((z.1 : ℤ) - w.1) ((z.2.val : ℤ) - w.2.val)
                    ((u.1 : ℤ) - z.1) ((u.2.val : ℤ) - z.2.val)
                    (hAdj u v hu2 hu3 hv2 hv3 huv) (hAdj v w hv2 hv3 hw2 hw3 hvw)
                    (hAdj w z hw2 hw3 hz2 hz3 hwz) (hAdj z u hz2 hz3 hu2 hu3 hzu)
                    (by omega) (by omega) (by omega) (by omega)
                  have hAF_pos : ∀ a : ℕ × Fin 4, a.2 ≠ 2 → a.2 ≠ 3 →
                      infCounterPlacement a =
                        (-((2 * a.1 : ℝ))) • unitVec baseAngle + (a.2.val : ℝ) • strutVec := by
                    rintro ⟨na, ia⟩ ha2 ha3
                    match ia with
                    | ⟨0, _⟩ | ⟨1, _⟩ => simp [infCounterPlacement, infCounterPath, spinePos_zero]
                    | ⟨2, _⟩ => exact (ha2 rfl).elim
                    | ⟨3, _⟩ => exact (ha3 rfl).elim
                  have hsub : ∀ a b : ℕ × Fin 4, a.2 ≠ 2 → a.2 ≠ 3 → b.2 ≠ 2 → b.2 ≠ 3 →
                      infCounterPlacement b - infCounterPlacement a =
                        (-2 * (((b.1 : ℤ) - a.1 : ℤ) : ℝ)) • unitVec baseAngle +
                          ((((b.2.val : ℤ) - a.2.val : ℤ) : ℝ)) • strutVec := by
                    intro a b ha2 ha3 hb2 hb3
                    rw [hAF_pos b hb2 hb3, hAF_pos a ha2 ha3]
                    apply fin2_ext <;>
                      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                        Int.cast_sub, Int.cast_natCast] <;> ring
                  rw [isNonDegenerateParallelogram_def, hsub u v hu2 hu3 hv2 hv3,
                    hsub z w hz2 hz3 hw2 hw3, hsub u z hu2 hu3 hz2 hz3]
                  refine ⟨by rw [show (v.1 : ℤ) - u.1 = w.1 - z.1 by omega,
                    show (v.2.val : ℤ) - u.2.val = w.2.val - z.2.val by omega], ?_⟩
                  have hdet_eq :
                      det2 ((-2 * (((v.1 : ℤ) - u.1 : ℤ) : ℝ)) • unitVec baseAngle +
                          ((((v.2.val : ℤ) - u.2.val : ℤ) : ℝ)) • strutVec)
                        ((-2 * (((z.1 : ℤ) - u.1 : ℤ) : ℝ)) • unitVec baseAngle +
                          ((((z.2.val : ℤ) - u.2.val : ℤ) : ℝ)) • strutVec) =
                      6 * Real.cos baseAngle *
                        (((((v.1 : ℤ) - u.1) * -((u.2.val : ℤ) - z.2.val) -
                          ((v.2.val : ℤ) - u.2.val) * -((u.1 : ℤ) - z.1) : ℤ) : ℝ)) := by
                    rw [det2_def]
                    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                      unitVec_zero, unitVec_one, strutVec_zero, strutVec_one,
                      Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
                    ring
                  rw [hdet_eq]
                  exact mul_ne_zero (by linarith [cos_baseAngle_gt]) (Int.cast_ne_zero.mpr hr.2.2)

/-- Helper: non-degeneracy of a triangle depends only on the unordered 3-element set `{u, v, w}`. -/
private theorem isNonDegenerateTriangle_of_finset_eq {V : Type*} [DecidableEq V]
    {ρ : V → EuclideanSpace ℝ (Fin 2)} {u v w a b c : V}
    (hnd : IsNonDegenerateTriangle ρ a b c)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hset : ({u, v, w} : Finset V) = {a, b, c}) :
    IsNonDegenerateTriangle ρ u v w := by
  have hmem : ∀ x ∈ ({u, v, w} : Finset V), x = a ∨ x = b ∨ x = c := by
    intro x hx; rw [hset] at hx; simpa using hx
  have hu := hmem u (by simp)
  have hv := hmem v (by simp)
  have hw := hmem w (by simp)
  rw [isNonDegenerateTriangle_def] at hnd ⊢
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl
  all_goals try exact (huv rfl).elim
  all_goals try exact (hvw rfl).elim
  all_goals try exact (hwu rfl).elim
  · exact hnd
  · rw [det2_swap]; exact neg_ne_zero.mpr hnd
  · have hEq : det2 (ρ v - ρ u) (ρ w - ρ u) = -det2 (ρ u - ρ v) (ρ w - ρ v) := by
      simp only [det2_def, PiLp.sub_apply]; ring
    rw [hEq]; exact neg_ne_zero.mpr hnd
  · have hEq : det2 (ρ v - ρ u) (ρ w - ρ u) = det2 (ρ u - ρ w) (ρ v - ρ w) := by
      simp only [det2_def, PiLp.sub_apply]; ring
    rw [hEq]; exact hnd
  · have hEq : det2 (ρ v - ρ u) (ρ w - ρ u) = det2 (ρ w - ρ v) (ρ u - ρ v) := by
      simp only [det2_def, PiLp.sub_apply]; ring
    rw [hEq]; exact hnd
  · have hEq : det2 (ρ v - ρ u) (ρ w - ρ u) = -det2 (ρ v - ρ w) (ρ u - ρ w) := by
      simp only [det2_def, PiLp.sub_apply]; ring
    rw [hEq]; exact neg_ne_zero.mpr hnd

/-- Every 3-cycle of `infCounterGraph` forms a non-degenerate triangle under
`infCounterPlacement`. -/
theorem infCounterPlacement_triangles {u v w : ℕ × Fin 4}
    (h3 : IsThreeCycle infCounterGraph u v w) :
    IsNonDegenerateTriangle infCounterPlacement u v w := by
  have h3' := isThreeCycle_def infCounterGraph u v w ▸ h3
  have huv : u ≠ v := infCounterGraph.ne_of_adj h3'.1
  have hvw : v ≠ w := infCounterGraph.ne_of_adj h3'.2.1
  have hwu : w ≠ u := infCounterGraph.ne_of_adj h3'.2.2
  rcases infCounterGraph_threeCycle_cases h3 with ⟨n, hR | hT⟩
  · refine isNonDegenerateTriangle_of_finset_eq ?_ huv hvw hwu hR
    rw [isNonDegenerateTriangle_def]
    have h1 : infCounterPlacement (vB n) - infCounterPlacement (vA (n + 1)) =
        sideLen n • unitVec 0 := by
      simp only [infCounterPlacement, infCounterPath_vA, infCounterPath_vB]; abel
    have h2 : infCounterPlacement (vF (n + 1)) - infCounterPlacement (vA (n + 1)) = strutVec := by
      simp only [infCounterPlacement, infCounterPath_vA, infCounterPath_vF]; abel
    rw [h1, h2, det2_smul_left, det2_def, unitVec_zero, unitVec_one, Real.cos_zero, Real.sin_zero,
      strutVec_zero, strutVec_one]
    have hr := sideLen_pos n; nlinarith
  · refine isNonDegenerateTriangle_of_finset_eq ?_ huv hvw hwu hT
    rw [isNonDegenerateTriangle_def]
    have h1 : infCounterPlacement (vA (n + 1)) - infCounterPlacement (vA n) =
        -((2 : ℝ) • unitVec baseAngle) := by
      simp only [infCounterPlacement, infCounterPath_vA, spinePos, spineAngle_zero]; abel
    have h2 : infCounterPlacement (vC (n + 1)) - infCounterPlacement (vA n) =
        -((2 : ℝ) • unitVec baseAngle) + sideLen (n + 1) • unitVec 0 := by
      simp only [infCounterPlacement, infCounterPath_vA, infCounterPath_vC, spinePos,
        spineAngle_zero, betaAngle_zero, neg_zero]; abel
    rw [h1, h2, det2_add_right, det2_self, zero_add, det2_neg_left, det2_smul_left,
      det2_smul_right, det2_unitVec, zero_sub, Real.sin_neg]
    have hsin := sin_baseAngle_pos; have hr := sideLen_pos (n + 1); nlinarith

/-- The counterexample framework `(infCounterGraph, infCounterPlacement)` is walk-independent. -/
theorem infCounterPlacement_walkIndependent :
    IsWalkIndependent infCounterGraph infCounterPlacement := by
  rw [isWalkIndependent_def, isParallelogramPlacement_def, hasZeroAPWalkSum_def]
  refine ⟨⟨infCounterPlacement_injective, fun _ _ _ _ h ↦ infCounterPlacement_parallelograms h⟩,
    ?_⟩
  have hsub := subsingleton_apClass_infCounterGraph
  have hwalk : ∀ (r : APClass infCounterGraph) {u v : ℕ × Fin 4}
      (W : infCounterGraph.Walk u v),
      walkClassSum infCounterGraph infCounterPlacement r W =
        infCounterPlacement v - infCounterPlacement u := by
    intro r u v W
    induction W with
    | nil => simp
    | @cons a b c hab W ih =>
      rw [walkClassSum_cons_of_eq _ _ hab (Subsingleton.elim _ _), ih]; abel
  intro r u W
  rw [hwalk r W, sub_self]

/-- The counterexample framework `(infCounterGraph, infCounterPlacement)` is infinitesimally
rigid (not infinitesimally flexible). -/
theorem infCounterPlacement_not_infinitesimallyFlexible :
    ¬IsInfinitesimallyFlexible infCounterGraph infCounterPlacement := by
  intro hinf
  have hnt := prop_infFlexImpliesTwoAPclasses infCounterGraph_connected
    (isPlacement_of_injective infCounterGraph infCounterPlacement_injective) hinf
    (fun _ _ _ _ h ↦ infCounterPlacement_parallelograms h)
    (fun _ _ _ h ↦ infCounterPlacement_triangles h)
  exact (not_nontrivial_iff_subsingleton.mpr subsingleton_apClass_infCounterGraph) hnt

/-- For every $t \in (0, 1)$, `infCounterPath t` is not congruent to `infCounterPlacement`. -/
theorem infCounterPath_not_congruent {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ¬EuclideanGeometry.AreFrameworkCongruent infCounterPlacement (infCounterPath t) := by
  intro hcong
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht.1 (by norm_num : (1 / 2 : ℝ) < 1)
  have hflip : flipTime (n + 1) < t := by
    have hle : flipTime (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
      simp only [flipTime]
      have h1 : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ n * (1 / 4) := by
        rw [pow_add]; norm_num
      have hpos : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    exact lt_of_le_of_lt hle hn
  have hβ_pos : 0 < betaAngle (n + 1) t := betaAngle_succ_pos_of_gt n ht.2 hflip
  have hβ_le : betaAngle (n + 1) t ≤ 1 / 8 := (betaAngle_bounds (n + 1) ht.2).2
  have hpol := (EuclideanGeometry.areFrameworkCongruent_iff_inner_sub_eq (vA (n + 2))).mp hcong
  have hsplit1 : infCounterPlacement (vC (n + 1)) - infCounterPlacement (vA (n + 1)) =
      (infCounterPlacement (vC (n + 1)) - infCounterPlacement (vA (n + 2))) -
      (infCounterPlacement (vA (n + 1)) - infCounterPlacement (vA (n + 2))) := by abel
  have hsplit2 : infCounterPath t (vC (n + 1)) - infCounterPath t (vA (n + 1)) =
      (infCounterPath t (vC (n + 1)) - infCounterPath t (vA (n + 2))) -
      (infCounterPath t (vA (n + 1)) - infCounterPath t (vA (n + 2))) := by abel
  have hin :
      ⟪infCounterPlacement (vB (n + 1)) - infCounterPlacement (vA (n + 2)),
        infCounterPlacement (vC (n + 1)) - infCounterPlacement (vA (n + 1))⟫_ℝ =
      ⟪infCounterPath t (vB (n + 1)) - infCounterPath t (vA (n + 2)),
        infCounterPath t (vC (n + 1)) - infCounterPath t (vA (n + 1))⟫_ℝ := by
    rw [hsplit1, hsplit2,
      inner_sub_right (infCounterPlacement (vB (n + 1)) - infCounterPlacement (vA (n + 2))),
      inner_sub_right (infCounterPath t (vB (n + 1)) - infCounterPath t (vA (n + 2))),
      hpol (vB (n + 1)) (vC (n + 1)), hpol (vB (n + 1)) (vA (n + 1))]
  have hBvec : ∀ s : ℝ, infCounterPath s (vB (n + 1)) - infCounterPath s (vA (n + 2)) =
      sideLen (n + 1) • unitVec 0 := by
    intro s; simp only [infCounterPath_vA, infCounterPath_vB]; abel
  have hCvec : ∀ s : ℝ, infCounterPath s (vC (n + 1)) - infCounterPath s (vA (n + 1)) =
      sideLen (n + 1) • unitVec (-betaAngle (n + 1) s) := by
    intro s; simp only [infCounterPath_vA, infCounterPath_vC]; abel
  rw [infCounterPlacement, hBvec 0, hCvec 0, hBvec t, hCvec t,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    inner_unitVec, inner_unitVec, betaAngle_zero, neg_zero, sub_self, Real.cos_zero,
    zero_sub, neg_neg] at hin
  have hr_ne : sideLen (n + 1) ≠ 0 := (sideLen_pos (n + 1)).ne'
  have hcos1 : Real.cos (betaAngle (n + 1) t) = 1 := by
    have hmul : sideLen (n + 1) * (sideLen (n + 1) * (1 - Real.cos (betaAngle (n + 1) t))) = 0 := by
      linarith
    have h1 := (mul_eq_zero.mp hmul).resolve_left hr_ne
    have h2 := (mul_eq_zero.mp h1).resolve_left hr_ne
    linarith
  have hcos_lt : Real.cos (betaAngle (n + 1) t) < 1 := by
    have hpi := Real.pi_gt_three
    have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨hβ_pos.le, by linarith⟩ hβ_pos
    simpa [Real.cos_zero] using h
  linarith

/-- The counterexample framework `(infCounterGraph, infCounterPlacement)` is continuously
flexible on $[0, 1)$. -/
theorem infCounterPlacement_flexible :
    IsFlexible infCounterGraph infCounterPlacement := by
  let f : ContinuousFlex infCounterGraph infCounterPlacement :=
    { ε := 1
      ε_pos := zero_lt_one
      path := infCounterPath
      continuousOn_path := continuous_infCounterPath.continuousOn
      path_zero := rfl
      isPlacement := fun t ht ↦ by
        rw [isPlacement_def]
        intro u v huv hEq
        have heq := infCounterPath_equivalent ht huv
        rw [hEq, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at heq
        exact infCounterGraph.ne_of_adj huv (infCounterPlacement_injective heq)
      equivalent := fun _ ht ↦ infCounterPath_equivalent ht }
  rw [isFlexible_def]
  exact ⟨f, ContinuousFlex.isNontrivial_def f ▸ fun _ ht ↦ infCounterPath_not_congruent ht⟩

/-- There exists a countably infinite, connected, walk-independent framework $(G, \rho)$ in
$\mathbb{R}^2$ whose 3-cycles all form non-degenerate triangles, which has only one
angle-preserving class (`Subsingleton (APClass G)`) and is infinitesimally rigid
(`¬ IsInfinitesimallyFlexible G ρ`), yet is continuously flexible (`IsFlexible G ρ`). -/
theorem exists_infinite_counterexample_prop_1_2_and_thm_1_8 :
    ∃ (V : Type) (_ : Infinite V) (_ : Countable V) (G : SimpleGraph V)
      (ρ : V → EuclideanSpace ℝ (Fin 2)),
      G.Connected ∧
      IsWalkIndependent G ρ ∧
      (∀ u v w : V, IsThreeCycle G u v w → IsNonDegenerateTriangle ρ u v w) ∧
      Subsingleton (APClass G) ∧
      ¬Nontrivial (APClass G) ∧
      IsFlexible G ρ ∧
      ¬IsInfinitesimallyFlexible G ρ :=
  ⟨ℕ × Fin 4, inferInstance, inferInstance, infCounterGraph, infCounterPlacement,
    infCounterGraph_connected, infCounterPlacement_walkIndependent,
    fun _ _ _ h ↦ infCounterPlacement_triangles h,
    subsingleton_apClass_infCounterGraph,
    not_nontrivial_iff_subsingleton.mpr subsingleton_apClass_infCounterGraph,
    infCounterPlacement_flexible,
    infCounterPlacement_not_infinitesimallyFlexible⟩

end CounterexampleProperties

end Papers.arxiv_2305_01570
