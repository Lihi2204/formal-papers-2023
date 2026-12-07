module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxuan Yang, "Weak degeneracy of regular
   graphs", arXiv:2309.12670v1, https://arxiv.org/abs/2309.12670v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12670.DegreeLift
public import Papers.arxiv_2309_12670.LowerBound
public import Papers.arxiv_2309_12670.OddRegularConstruction

import Mathlib.Tactic.FinCases

/-!
# Tight Weak Degeneracy of Regular Graphs and Refutation of the Bernshteyn–Lee Conjecture

This module completes the formalization under standard Lean axioms of Yuxuan Yang, *Weak degeneracy
of regular graphs* (`arXiv:2309.12670v2`), synthesizing the tight regular lower bound from
`LowerBound`, the odd-regular construction from `OddRegularConstruction`, and the degree-lifting
construction from `DegreeLift`:

1. Classical degeneracy of nonempty finite `d`-regular simple graphs equals `d`
   (`degeneracy_eq_of_isRegularOfDegree`).
2. Exact weak degeneracy `k + 1` of `yangOddGraph k` for `1 ≤ k`
   (`yangOddGraph_weakDegeneracy_eq`), the `1`-regular base witness `completeGraph (Fin 2)`
   (`completeGraph_fin_two_isRegularOfDegree_one`, `completeGraph_fin_two_weakDegeneracy`), and
   existence of a nonempty finite `(2 * k + 1)`-regular graph of weak degeneracy `k + 1` for every
   `k : ℕ` (`exists_odd_regular_weakDegeneracy_eq`).
3. Explicit tight `d`-regular graph family (`YangTightVertex`, `yangTightRegularGraph`) built from
   `completeGraph (Fin 2)`, `yangOddGraph`, and `yangLiftGraph`, attaining weak degeneracy
   `d / 2 + 1` for all `1 ≤ d` (`yangTightRegularGraph_isRegularOfDegree`,
   `yangTightRegularGraph_weakDegeneracy_eq`, `exists_regular_weakDegeneracy_eq`), together with
   exact extremal `IsLeast` characterizations (`isLeast_weakDegeneracy_of_isRegularOfDegree`,
   `isLeast_weakDegeneracy_of_isRegularOfDegree_all`); see `README.md` (`## Formalization Notes`)
   for the `d = 0` boundary characterization.
4. Formal statement and unconditional refutation of the Bernshteyn–Lee conjecture that every
   nonempty finite `d`-regular graph satisfies $\mathrm{wd}(G) \ge d - O(\sqrt{d})$
   (`BernshteynLeeConjecture`, `not_bernshteynLeeConjecture`,
   `not_exists_const_regular_weakDegeneracy_sqrt_bound`).
5. Concrete regular-graph witnesses (`yangOddGraph_one_witness` on `48` vertices for `d = 3` and
   `yangLiftOddOne_witness` on `240` vertices for `d = 4`) exhibiting strict separation
   $\mathrm{wd}(G) < \mathrm{d}(G)$ and improved DP-paintability bounds.

## Main declarations

- `Papers.arxiv_2309_12670.degeneracy_eq_of_isRegularOfDegree`
- `Papers.arxiv_2309_12670.yangOddGraph_weakDegeneracy_eq`,
  `Papers.arxiv_2309_12670.completeGraph_fin_two_isRegularOfDegree_one`,
  `Papers.arxiv_2309_12670.completeGraph_fin_two_weakDegeneracy`,
  `Papers.arxiv_2309_12670.exists_odd_regular_weakDegeneracy_eq`
- `Papers.arxiv_2309_12670.YangOddTightVertex`, `Papers.arxiv_2309_12670.yangOddTightGraph`,
  `Papers.arxiv_2309_12670.YangTightParityVertex`, `Papers.arxiv_2309_12670.yangTightParityGraph`,
  `Papers.arxiv_2309_12670.YangTightVertex`, `Papers.arxiv_2309_12670.yangTightRegularGraph`,
  `Papers.arxiv_2309_12670.yangTightRegularGraph_nonempty`,
  `Papers.arxiv_2309_12670.yangTightRegularGraph_isRegularOfDegree`,
  `Papers.arxiv_2309_12670.yangTightRegularGraph_weakDegeneracy_eq`,
  `Papers.arxiv_2309_12670.yangTightRegularGraph_degeneracy_eq`,
  `Papers.arxiv_2309_12670.yangTightRegularGraph_dpPaintNumber_le`,
  `Papers.arxiv_2309_12670.yangTightRegularGraph_weakDegeneracy_lt_degeneracy`
- `Papers.arxiv_2309_12670.exists_regular_weakDegeneracy_eq`,
  `Papers.arxiv_2309_12670.isLeast_weakDegeneracy_of_isRegularOfDegree`,
  `Papers.arxiv_2309_12670.isLeast_weakDegeneracy_of_isRegularOfDegree_all`
- `Papers.arxiv_2309_12670.BernshteynLeeConjecture`,
  `Papers.arxiv_2309_12670.bernshteynLeeConjecture_def`,
  `Papers.arxiv_2309_12670.bernshteynLeeConjecture_iff`,
  `Papers.arxiv_2309_12670.not_bernshteynLeeConjecture`,
  `Papers.arxiv_2309_12670.not_exists_const_regular_weakDegeneracy_sqrt_bound`
- `Papers.arxiv_2309_12670.yangOddGraph_one_witness`,
  `Papers.arxiv_2309_12670.instDecidableAdjYangLiftOddGraph`,
  `Papers.arxiv_2309_12670.yangLiftOddOne_witness`

## Source correspondence

Anchored to `arXiv:2309.12670v2`:

- Classical degeneracy of `d`-regular graphs (Section 1):
  `degeneracy_eq_of_isRegularOfDegree`, `yangTightRegularGraph_degeneracy_eq`.
- Theorem 3 (Section 3): `yangOddGraph_weakDegeneracy_eq`,
  `completeGraph_fin_two_isRegularOfDegree_one`, `completeGraph_fin_two_weakDegeneracy`,
  `YangOddTightVertex`, `yangOddTightGraph`, `yangOddTightGraph_zero`, `yangOddTightGraph_succ`,
  `yangOddTightGraph_nonempty`, `yangOddTightGraph_isRegularOfDegree`,
  `yangOddTightGraph_weakDegeneracy_eq`, `exists_odd_regular_weakDegeneracy_eq`.
- Theorem 1 and extremal tightness (Abstract; Sections 1 and 3):
  `YangTightParityVertex`, `yangTightParityGraph`, `yangTightParityGraph_true`,
  `yangTightParityGraph_false`, `YangTightVertex`, `yangTightRegularGraph`,
  `instFintypeYangTightVertex`, `instDecidableEqYangTightVertex`,
  `instDecidableAdjYangTightRegularGraph`, `yangTightRegularGraph_zero`,
  `yangTightRegularGraph_succ`, `yangTightRegularGraph_one`, `yangTightRegularGraph_two`,
  `yangTightRegularGraph_three`, `yangTightRegularGraph_four`, `yangTightRegularGraph_nonempty`,
  `yangTightRegularGraph_isRegularOfDegree`, `yangTightRegularGraph_weakDegeneracy_eq`,
  `exists_regular_weakDegeneracy_eq`, `isLeast_weakDegeneracy_of_isRegularOfDegree`,
  `isLeast_weakDegeneracy_of_isRegularOfDegree_all`.
- Conjecture 1 and its refutation (Abstract; Section 1):
  `BernshteynLeeConjecture`, `bernshteynLeeConjecture_def`, `bernshteynLeeConjecture_iff`,
  `not_bernshteynLeeConjecture`, `not_exists_const_regular_weakDegeneracy_sqrt_bound`.
- Strict gap between weak degeneracy and degeneracy for coloring parameters (Section 1):
  `yangTightRegularGraph_dpPaintNumber_le`, `yangTightRegularGraph_weakDegeneracy_lt_degeneracy`,
  `yangOddGraph_one_witness`, `instDecidableAdjYangLiftOddGraph`, `yangLiftOddOne_witness`.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2309_12670

/-! ### 1. Classical Degeneracy of Regular Graphs -/

section RegularDegeneracy

/-- Every nonempty finite `d`-regular simple graph has classical degeneracy equal to `d`. -/
theorem degeneracy_eq_of_isRegularOfDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.degeneracy = d :=
  le_antisymm (G.degeneracy_le_maxDegree.trans hreg.maxDegree_eq.le)
    (hreg.minDegree_eq.symm.le.trans G.minDegree_le_degeneracy)

end RegularDegeneracy

/-! ### 2. Exact Odd-Regular Weak Degeneracy -/

section OddRegularTight

/-- For `1 ≤ k`, the `(2 * k + 1)`-regular graph `yangOddGraph k` has weak degeneracy `k + 1`. -/
theorem yangOddGraph_weakDegeneracy_eq {k : ℕ} (hk : 1 ≤ k) :
    (yangOddGraph k).weakDegeneracy = k + 1 := by
  have hne : Nonempty (YangOddVertex k) := yangOddGraph_nonempty hk
  refine le_antisymm (yangOddGraph_weakDegeneracy_le hk) ?_
  have hge := weakDegeneracy_ge_of_isRegularOfDegree (yangOddGraph k)
    (show 1 ≤ 2 * k + 1 by omega) (yangOddGraph_isRegularOfDegree hk)
  omega

/-- The two-vertex complete graph `completeGraph (Fin 2)` is `1`-regular. -/
theorem completeGraph_fin_two_isRegularOfDegree_one :
    (completeGraph (Fin 2)).IsRegularOfDegree 1 := by
  intro v
  fin_cases v <;> decide

/-- The two-vertex complete graph `completeGraph (Fin 2)` has weak degeneracy `1`. -/
theorem completeGraph_fin_two_weakDegeneracy :
    (completeGraph (Fin 2)).weakDegeneracy = 1 := by
  rw [completeGraph_eq_top, weakDegeneracy_top_of_finite]
  simp

/-- Vertex type of the tight `(2 * k + 1)`-regular graph family across all `k : ℕ`: `Fin 2` at
`k = 0` and `YangOddVertex k` for `1 ≤ k`. -/
def YangOddTightVertex : ℕ → Type
  | 0 => Fin 2
  | k + 1 => YangOddVertex (k + 1)

/-- Fintype instance on `YangOddTightVertex`. -/
instance instFintypeYangOddTightVertex : (k : ℕ) → Fintype (YangOddTightVertex k)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | k + 1 => inferInstanceAs (Fintype (YangOddVertex (k + 1)))

/-- Decidable equality instance on `YangOddTightVertex`. -/
instance instDecidableEqYangOddTightVertex : (k : ℕ) → DecidableEq (YangOddTightVertex k)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | k + 1 => inferInstanceAs (DecidableEq (YangOddVertex (k + 1)))

/-- Explicit tight `(2 * k + 1)`-regular simple graph across all `k : ℕ`: `completeGraph (Fin 2)`
at `k = 0` and `yangOddGraph k` for `1 ≤ k`. -/
def yangOddTightGraph : (k : ℕ) → SimpleGraph (YangOddTightVertex k)
  | 0 => completeGraph (Fin 2)
  | k + 1 => yangOddGraph (k + 1)

/-- Decidable adjacency instance on `yangOddTightGraph`. -/
noncomputable instance instDecidableAdjYangOddTightGraph :
    (k : ℕ) → DecidableRel (yangOddTightGraph k).Adj
  | 0 => inferInstanceAs (DecidableRel (completeGraph (Fin 2)).Adj)
  | k + 1 => inferInstanceAs (DecidableRel (yangOddGraph (k + 1)).Adj)

/-- Definitional expansion of `yangOddTightGraph` at `0`. -/
theorem yangOddTightGraph_zero : yangOddTightGraph 0 = completeGraph (Fin 2) := rfl

/-- Definitional expansion of `yangOddTightGraph` at `k + 1`. -/
theorem yangOddTightGraph_succ (k : ℕ) : yangOddTightGraph (k + 1) = yangOddGraph (k + 1) := rfl

/-- For every `k : ℕ`, `YangOddTightVertex k` is nonempty. -/
theorem yangOddTightGraph_nonempty (k : ℕ) : Nonempty (YangOddTightVertex k) := by
  cases k with
  | zero => exact inferInstanceAs (Nonempty (Fin 2))
  | succ k' => exact yangOddGraph_nonempty (Nat.succ_le_succ (Nat.zero_le k'))

/-- For every `k : ℕ`, `yangOddTightGraph k` is `(2 * k + 1)`-regular. -/
theorem yangOddTightGraph_isRegularOfDegree (k : ℕ) :
    (yangOddTightGraph k).IsRegularOfDegree (2 * k + 1) := by
  cases k with
  | zero => exact completeGraph_fin_two_isRegularOfDegree_one
  | succ k' => exact yangOddGraph_isRegularOfDegree (Nat.succ_le_succ (Nat.zero_le k'))

/-- For every `k : ℕ`, `yangOddTightGraph k` has weak degeneracy `k + 1`. -/
theorem yangOddTightGraph_weakDegeneracy_eq (k : ℕ) :
    (yangOddTightGraph k).weakDegeneracy = k + 1 := by
  cases k with
  | zero => exact completeGraph_fin_two_weakDegeneracy
  | succ k' => exact yangOddGraph_weakDegeneracy_eq (Nat.succ_le_succ (Nat.zero_le k'))

/-- For every `k : ℕ`, there exists a nonempty finite `(2 * k + 1)`-regular simple graph with weak
degeneracy equal to `k + 1`. -/
theorem exists_odd_regular_weakDegeneracy_eq (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      Nonempty V ∧ G.IsRegularOfDegree (2 * k + 1) ∧ G.weakDegeneracy = k + 1 :=
  ⟨YangOddTightVertex k, inferInstance, inferInstance, yangOddTightGraph k, inferInstance,
    yangOddTightGraph_nonempty k, yangOddTightGraph_isRegularOfDegree k,
    yangOddTightGraph_weakDegeneracy_eq k⟩

end OddRegularTight

/-! ### 3. Tight `d`-Regular Graph Family and Extremal `IsLeast` Characterizations -/

section TightRegularFamily

/-- Parity-dispatched vertex carrier for positive degree `d = d' + 1`: `YangOddTightVertex (d / 2)`
when `b = true` (odd `d`) and `YangOddTightVertex (d / 2 - 1) × Fin (d' + 2)` when `b = false`
(even `d`). -/
def YangTightParityVertex : Bool → ℕ → Type
  | true, d' => YangOddTightVertex ((d' + 1) / 2)
  | false, d' => YangOddTightVertex ((d' + 1) / 2 - 1) × Fin (d' + 2)

/-- Fintype instance on `YangTightParityVertex`. -/
instance instFintypeYangTightParityVertex :
    (b : Bool) → (d' : ℕ) → Fintype (YangTightParityVertex b d')
  | true, d' => inferInstanceAs (Fintype (YangOddTightVertex ((d' + 1) / 2)))
  | false, d' =>
      inferInstanceAs (Fintype (YangOddTightVertex ((d' + 1) / 2 - 1) × Fin (d' + 2)))

/-- Decidable equality instance on `YangTightParityVertex`. -/
instance instDecidableEqYangTightParityVertex :
    (b : Bool) → (d' : ℕ) → DecidableEq (YangTightParityVertex b d')
  | true, d' => inferInstanceAs (DecidableEq (YangOddTightVertex ((d' + 1) / 2)))
  | false, d' =>
      inferInstanceAs (DecidableEq (YangOddTightVertex ((d' + 1) / 2 - 1) × Fin (d' + 2)))

/-- Parity-dispatched tight regular graph for positive degree `d = d' + 1`:
`yangOddTightGraph (d / 2)` when `b = true` and
`yangLiftGraph (yangOddTightGraph (d / 2 - 1)) d'` when `b = false`. -/
def yangTightParityGraph :
    (b : Bool) → (d' : ℕ) → SimpleGraph (YangTightParityVertex b d')
  | true, d' => yangOddTightGraph ((d' + 1) / 2)
  | false, d' => yangLiftGraph (yangOddTightGraph ((d' + 1) / 2 - 1)) d'

/-- Decidable adjacency instance on `yangTightParityGraph`. -/
noncomputable instance instDecidableAdjYangTightParityGraph :
    (b : Bool) → (d' : ℕ) → DecidableRel (yangTightParityGraph b d').Adj
  | true, d' => inferInstanceAs (DecidableRel (yangOddTightGraph ((d' + 1) / 2)).Adj)
  | false, d' =>
      inferInstanceAs
        (DecidableRel (yangLiftGraph (yangOddTightGraph ((d' + 1) / 2 - 1)) d').Adj)

/-- Definitional odd-branch expansion of `yangTightParityGraph`. -/
theorem yangTightParityGraph_true (d' : ℕ) :
    yangTightParityGraph true d' = yangOddTightGraph ((d' + 1) / 2) := rfl

/-- Definitional even-branch expansion of `yangTightParityGraph`. -/
theorem yangTightParityGraph_false (d' : ℕ) :
    yangTightParityGraph false d' =
      yangLiftGraph (yangOddTightGraph ((d' + 1) / 2 - 1)) d' := rfl

/-- Vertex type of the tight `d`-regular graph family: `Fin 2` at `d = 0, 1`,
`YangOddVertex (d / 2)` for odd `d ≥ 3`, `Fin 2 × Fin 3` at `d = 2`, and
`YangOddVertex (d / 2 - 1) × Fin ((d - 1) + 2)` for even `d ≥ 4`. -/
def YangTightVertex : ℕ → Type
  | 0 => Fin 2
  | d' + 1 => YangTightParityVertex ((d' + 1) % 2 == 1) d'

/-- Fintype instance on `YangTightVertex`. -/
instance instFintypeYangTightVertex : (d : ℕ) → Fintype (YangTightVertex d)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | d' + 1 => instFintypeYangTightParityVertex ((d' + 1) % 2 == 1) d'

/-- Decidable equality instance on `YangTightVertex`. -/
instance instDecidableEqYangTightVertex : (d : ℕ) → DecidableEq (YangTightVertex d)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | d' + 1 => instDecidableEqYangTightParityVertex ((d' + 1) % 2 == 1) d'

/-- Explicit tight `d`-regular simple graph family attaining weak degeneracy `d / 2 + 1` for every
`1 ≤ d`: `completeGraph (Fin 2)` at `d = 1`, `yangOddGraph (d / 2)` for odd `d ≥ 3`,
`yangLiftGraph (completeGraph (Fin 2)) 1` at `d = 2`, and
`yangLiftGraph (yangOddGraph (d / 2 - 1)) (d - 1)` for even `d ≥ 4` (with `⊥` on `Fin 2` at
`d = 0`). -/
def yangTightRegularGraph : (d : ℕ) → SimpleGraph (YangTightVertex d)
  | 0 => ⊥
  | d' + 1 => yangTightParityGraph ((d' + 1) % 2 == 1) d'

/-- Decidable adjacency instance on `yangTightRegularGraph`. -/
noncomputable instance instDecidableAdjYangTightRegularGraph :
    (d : ℕ) → DecidableRel (yangTightRegularGraph d).Adj
  | 0 => inferInstanceAs (DecidableRel (⊥ : SimpleGraph (Fin 2)).Adj)
  | d' + 1 => instDecidableAdjYangTightParityGraph ((d' + 1) % 2 == 1) d'

/-- Definitional expansion of `yangTightRegularGraph` at `0`. -/
theorem yangTightRegularGraph_zero : yangTightRegularGraph 0 = ⊥ := rfl

/-- Definitional expansion of `yangTightRegularGraph` at `d' + 1`. -/
theorem yangTightRegularGraph_succ (d' : ℕ) :
    yangTightRegularGraph (d' + 1) = yangTightParityGraph ((d' + 1) % 2 == 1) d' := rfl

/-- At `d = 1`, `yangTightRegularGraph 1` is definitionally `completeGraph (Fin 2)`. -/
theorem yangTightRegularGraph_one : yangTightRegularGraph 1 = completeGraph (Fin 2) := rfl

/-- At `d = 2`, `yangTightRegularGraph 2` is definitionally
`yangLiftGraph (completeGraph (Fin 2)) 1`. -/
theorem yangTightRegularGraph_two :
    yangTightRegularGraph 2 = yangLiftGraph (completeGraph (Fin 2)) 1 := rfl

/-- At `d = 3`, `yangTightRegularGraph 3` is definitionally `yangOddGraph 1`. -/
theorem yangTightRegularGraph_three : yangTightRegularGraph 3 = yangOddGraph 1 := rfl

/-- At `d = 4`, `yangTightRegularGraph 4` is definitionally
`yangLiftGraph (yangOddGraph 1) 3`. -/
theorem yangTightRegularGraph_four :
    yangTightRegularGraph 4 = yangLiftGraph (yangOddGraph 1) 3 := rfl

private lemma yangTightParityVertex_nonempty (b : Bool) (d' : ℕ) :
    Nonempty (YangTightParityVertex b d') := by
  cases b with
  | true => exact yangOddTightGraph_nonempty ((d' + 1) / 2)
  | false =>
      obtain ⟨v⟩ := yangOddTightGraph_nonempty ((d' + 1) / 2 - 1)
      exact ⟨(v, 0)⟩

private lemma yangTightParityGraph_isRegularOfDegree (b : Bool) (d' : ℕ)
    (hb : ((d' + 1) % 2 == 1) = b) :
    (yangTightParityGraph b d').IsRegularOfDegree (d' + 1) := by
  cases b with
  | true =>
      have hmod : (d' + 1) % 2 = 1 := beq_iff_eq.mp hb
      have hdeg : 2 * ((d' + 1) / 2) + 1 = d' + 1 := by omega
      exact fun v ↦ (yangOddTightGraph_isRegularOfDegree ((d' + 1) / 2) v).trans hdeg
  | false =>
      have hmod : (d' + 1) % 2 ≠ 1 := fun h ↦ by simp [h] at hb
      have hdeg : 2 * ((d' + 1) / 2 - 1) + 1 = d' := by omega
      have hbase : (yangOddTightGraph ((d' + 1) / 2 - 1)).IsRegularOfDegree d' :=
        fun v ↦ (yangOddTightGraph_isRegularOfDegree ((d' + 1) / 2 - 1) v).trans hdeg
      exact yangLiftGraph_isRegularOfDegree_succ hbase

private lemma yangTightParityGraph_weakDegeneracy_eq (b : Bool) (d' : ℕ)
    (hb : ((d' + 1) % 2 == 1) = b) :
    (yangTightParityGraph b d').weakDegeneracy = (d' + 1) / 2 + 1 := by
  have hne : Nonempty (YangTightParityVertex b d') := yangTightParityVertex_nonempty b d'
  have hreg := yangTightParityGraph_isRegularOfDegree b d' hb
  refine le_antisymm ?_
    (weakDegeneracy_ge_of_isRegularOfDegree (yangTightParityGraph b d')
      (Nat.succ_le_succ (Nat.zero_le d')) hreg)
  cases b with
  | true =>
      exact (yangOddTightGraph_weakDegeneracy_eq ((d' + 1) / 2)).le
  | false =>
      have hmod : (d' + 1) % 2 ≠ 1 := fun h ↦ by simp [h] at hb
      have hle := yangLiftGraph_weakDegeneracy_le_succ
        (yangOddTightGraph ((d' + 1) / 2 - 1)) d'
      rw [yangOddTightGraph_weakDegeneracy_eq] at hle
      change (yangLiftGraph (yangOddTightGraph ((d' + 1) / 2 - 1)) d').weakDegeneracy ≤
        (d' + 1) / 2 + 1
      omega

/-- For `1 ≤ d`, the tight regular vertex type `YangTightVertex d` is nonempty. -/
theorem yangTightRegularGraph_nonempty {d : ℕ} (hd : 1 ≤ d) :
    Nonempty (YangTightVertex d) := by
  cases d with
  | zero => omega
  | succ d' => exact yangTightParityVertex_nonempty ((d' + 1) % 2 == 1) d'

/-- For `1 ≤ d`, `yangTightRegularGraph d` is `d`-regular. -/
theorem yangTightRegularGraph_isRegularOfDegree {d : ℕ} (hd : 1 ≤ d) :
    (yangTightRegularGraph d).IsRegularOfDegree d := by
  cases d with
  | zero => omega
  | succ d' => exact yangTightParityGraph_isRegularOfDegree _ d' rfl

/-- For `1 ≤ d`, `yangTightRegularGraph d` has weak degeneracy `d / 2 + 1`. -/
theorem yangTightRegularGraph_weakDegeneracy_eq {d : ℕ} (hd : 1 ≤ d) :
    (yangTightRegularGraph d).weakDegeneracy = d / 2 + 1 := by
  cases d with
  | zero => omega
  | succ d' => exact yangTightParityGraph_weakDegeneracy_eq _ d' rfl

/-- For `1 ≤ d`, `yangTightRegularGraph d` has classical degeneracy `d`. -/
theorem yangTightRegularGraph_degeneracy_eq {d : ℕ} (hd : 1 ≤ d) :
    (yangTightRegularGraph d).degeneracy = d := by
  have hne : Nonempty (YangTightVertex d) := yangTightRegularGraph_nonempty hd
  exact degeneracy_eq_of_isRegularOfDegree (yangTightRegularGraph d)
    (yangTightRegularGraph_isRegularOfDegree hd)

/-- For `1 ≤ d`, `yangTightRegularGraph d` has DP-paint number at most `d / 2 + 2`. -/
theorem yangTightRegularGraph_dpPaintNumber_le {d : ℕ} (hd : 1 ≤ d) :
    (yangTightRegularGraph d).dpPaintNumber ≤ d / 2 + 2 := by
  have hle := dpPaintNumber_le_weakDegeneracy_add_one (yangTightRegularGraph d)
  rw [yangTightRegularGraph_weakDegeneracy_eq hd] at hle
  exact hle

/-- For every `3 ≤ d`, `yangTightRegularGraph d` has weak degeneracy strictly smaller than its
classical degeneracy. -/
theorem yangTightRegularGraph_weakDegeneracy_lt_degeneracy {d : ℕ} (hd : 3 ≤ d) :
    (yangTightRegularGraph d).weakDegeneracy < (yangTightRegularGraph d).degeneracy := by
  have hd1 : 1 ≤ d := by omega
  rw [yangTightRegularGraph_weakDegeneracy_eq hd1, yangTightRegularGraph_degeneracy_eq hd1]
  omega

/-- For every `1 ≤ d`, there exists a nonempty finite `d`-regular simple graph with weak degeneracy
equal to `d / 2 + 1`. -/
theorem exists_regular_weakDegeneracy_eq {d : ℕ} (hd : 1 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj),
      Nonempty V ∧ G.IsRegularOfDegree d ∧ G.weakDegeneracy = d / 2 + 1 :=
  ⟨YangTightVertex d, inferInstance, inferInstance, yangTightRegularGraph d, inferInstance,
    yangTightRegularGraph_nonempty hd, yangTightRegularGraph_isRegularOfDegree hd,
    yangTightRegularGraph_weakDegeneracy_eq hd⟩

/-- For `1 ≤ d`, `d / 2 + 1` is the least weak degeneracy attained by nonempty finite `d`-regular
simple graphs. -/
theorem isLeast_weakDegeneracy_of_isRegularOfDegree {d : ℕ} (hd : 1 ≤ d) :
    IsLeast {w : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), G.IsRegularOfDegree d ∧ G.weakDegeneracy = w}
      (d / 2 + 1) := by
  refine ⟨⟨YangTightVertex d, inferInstance, yangTightRegularGraph_nonempty hd,
    yangTightRegularGraph d, inferInstance, yangTightRegularGraph_isRegularOfDegree hd,
    yangTightRegularGraph_weakDegeneracy_eq hd⟩, ?_⟩
  rintro w ⟨V, instFV, instNe, G, instDec, hreg, rfl⟩
  exact @weakDegeneracy_ge_of_isRegularOfDegree V instFV instNe G instDec d hd hreg

/-- Across all `d : ℕ`, the least weak degeneracy attained by nonempty finite `d`-regular simple
graphs equals `if d = 0 then 0 else d / 2 + 1`. -/
theorem isLeast_weakDegeneracy_of_isRegularOfDegree_all (d : ℕ) :
    IsLeast {w : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), G.IsRegularOfDegree d ∧ G.weakDegeneracy = w}
      (if d = 0 then 0 else d / 2 + 1) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte]
    exact ⟨⟨Fin 2, inferInstance, inferInstance, ⊥, inferInstance, bot_degree, weakDegeneracy_bot⟩,
      fun _ _ ↦ Nat.zero_le _⟩
  · simp only [hd0, ↓reduceIte]
    exact isLeast_weakDegeneracy_of_isRegularOfDegree (Nat.pos_of_ne_zero hd0)

end TightRegularFamily

/-! ### 4. Refutation of the Bernshteyn–Lee Conjecture -/

section BernshteynLeeConjecture

/-- The Bernshteyn–Lee conjecture asserting that every nonempty finite `d`-regular simple graph `G`
satisfies $\mathrm{wd}(G) \ge d - O(\sqrt{d})$, i.e., there exist `C : ℝ` and `D₀ : ℕ` such that
`(d : ℝ) - C * Real.sqrt (d : ℝ) ≤ (G.weakDegeneracy : ℝ)` for all `d ≥ D₀`. -/
def BernshteynLeeConjecture : Prop :=
  ∃ (C : ℝ) (D₀ : ℕ), ∀ ⦃d : ℕ⦄, D₀ ≤ d →
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree d →
        (d : ℝ) - C * Real.sqrt (d : ℝ) ≤ (G.weakDegeneracy : ℝ)

/-- Definitional expansion of `BernshteynLeeConjecture`. -/
theorem bernshteynLeeConjecture_def :
    BernshteynLeeConjecture =
      ∃ (C : ℝ) (D₀ : ℕ), ∀ ⦃d : ℕ⦄, D₀ ≤ d →
        ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.IsRegularOfDegree d →
            (d : ℝ) - C * Real.sqrt (d : ℝ) ≤ (G.weakDegeneracy : ℝ) := rfl

@[simp, grind =]
theorem bernshteynLeeConjecture_iff :
    BernshteynLeeConjecture ↔
      ∃ (C : ℝ) (D₀ : ℕ), ∀ ⦃d : ℕ⦄, D₀ ≤ d →
        ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.IsRegularOfDegree d →
            (d : ℝ) - C * Real.sqrt (d : ℝ) ≤ (G.weakDegeneracy : ℝ) := Iff.rfl

/-- Refutation of `BernshteynLeeConjecture`: the tight `d`-regular family
`yangTightRegularGraph d` has weak degeneracy `d / 2 + 1`, violating any lower bound of the form
$d - C\sqrt{d}$ for sufficiently large `d`. -/
theorem not_bernshteynLeeConjecture : ¬ BernshteynLeeConjecture := by
  rw [bernshteynLeeConjecture_iff]
  rintro ⟨C, D₀, hC⟩
  let C' : ℝ := max C 0
  let m : ℕ := max D₀ (Nat.ceil C' + 3)
  let d : ℕ := 4 * m ^ 2 + 1
  have hm3 : 3 ≤ m := le_trans (Nat.le_add_left 3 (Nat.ceil C')) (le_max_right _ _)
  have hd1 : 1 ≤ d := by omega
  have hD₀ : D₀ ≤ d := by
    have hDm : D₀ ≤ m := le_max_left _ _
    dsimp [d]
    nlinarith
  have hne : Nonempty (YangTightVertex d) := yangTightRegularGraph_nonempty hd1
  have hbound := hC hD₀ (YangTightVertex d) (yangTightRegularGraph d)
    (yangTightRegularGraph_isRegularOfDegree hd1)
  have hwd_nat : (yangTightRegularGraph d).weakDegeneracy = 2 * m ^ 2 + 1 := by
    rw [yangTightRegularGraph_weakDegeneracy_eq hd1]
    dsimp [d]
    omega
  rw [hwd_nat] at hbound
  have hd_real : (d : ℝ) = 4 * (m : ℝ) ^ 2 + 1 := by dsimp [d]; push_cast; ring
  have hw_real : ((2 * m ^ 2 + 1 : ℕ) : ℝ) = 2 * (m : ℝ) ^ 2 + 1 := by push_cast; ring
  rw [hd_real, hw_real] at hbound
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsqrt : Real.sqrt (4 * (m : ℝ) ^ 2 + 1) ≤ 2 * (m : ℝ) + 1 := by
    calc Real.sqrt (4 * (m : ℝ) ^ 2 + 1)
        ≤ Real.sqrt ((2 * (m : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 2 * (m : ℝ) + 1 := Real.sqrt_sq (by linarith)
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hC_le : C * Real.sqrt (4 * (m : ℝ) ^ 2 + 1) ≤ C' * (2 * (m : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsqrt hC'_nonneg)
  have hC'_bound : C' + 3 ≤ (m : ℝ) := by
    have hceil : C' ≤ (Nat.ceil C' : ℝ) := Nat.le_ceil C'
    have hm_ceil : ((Nat.ceil C' + 3 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    push_cast at hm_ceil
    linarith
  have hm3_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
  nlinarith

/-- Uniform `D₀ = 1` corollary of `not_bernshteynLeeConjecture`: no constant `C : ℝ` satisfies
`(d : ℝ) - C * Real.sqrt (d : ℝ) ≤ (G.weakDegeneracy : ℝ)` for every `1 ≤ d` and every nonempty
finite `d`-regular simple graph `G`. -/
theorem not_exists_const_regular_weakDegeneracy_sqrt_bound :
    ¬ ∃ C : ℝ, ∀ ⦃d : ℕ⦄, 1 ≤ d →
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d →
          (d : ℝ) - C * Real.sqrt (d : ℝ) ≤ (G.weakDegeneracy : ℝ) :=
  fun ⟨C, hC⟩ ↦ not_bernshteynLeeConjecture (bernshteynLeeConjecture_iff.mpr ⟨C, 1, hC⟩)

end BernshteynLeeConjecture

/-! ### 5. Concrete Regular-Graph Witnesses -/

section ConcreteWitnesses

/-- Concrete `3`-regular witness `yangOddGraph 1` on `48` vertices: `yangOddGraph 1` has classical
degeneracy `3`, weak degeneracy `2`, DP-paint number at most `3`, and strict gap
`weakDegeneracy < degeneracy`. -/
theorem yangOddGraph_one_witness :
    Fintype.card (YangOddVertex 1) = 48 ∧
      (yangOddGraph 1).IsRegularOfDegree 3 ∧
      (yangOddGraph 1).degeneracy = 3 ∧
      (yangOddGraph 1).weakDegeneracy = 2 ∧
      (yangOddGraph 1).dpPaintNumber ≤ 3 ∧
      (yangOddGraph 1).weakDegeneracy < (yangOddGraph 1).degeneracy := by
  have hcard : Fintype.card (YangOddVertex 1) = 48 := by
    rw [Fintype.card_congr (yangDeletionOrder 1).symm, Fintype.card_fin,
      yangParamS_def, yangV2Card_def]
  have hne : Nonempty (YangOddVertex 1) := yangOddGraph_nonempty (le_refl 1)
  have hreg : (yangOddGraph 1).IsRegularOfDegree 3 := yangOddGraph_isRegularOfDegree (le_refl 1)
  have hdeg : (yangOddGraph 1).degeneracy = 3 :=
    degeneracy_eq_of_isRegularOfDegree (yangOddGraph 1) hreg
  have hwd : (yangOddGraph 1).weakDegeneracy = 2 := yangOddGraph_weakDegeneracy_eq (le_refl 1)
  have hdpp : (yangOddGraph 1).dpPaintNumber ≤ 3 := by
    have hle := dpPaintNumber_le_weakDegeneracy_add_one (yangOddGraph 1)
    omega
  exact ⟨hcard, hreg, hdeg, hwd, hdpp, by omega⟩

/-- Decidable adjacency instance on `yangLiftGraph (yangOddGraph k) d`. -/
noncomputable instance instDecidableAdjYangLiftOddGraph (k d : ℕ) :
    DecidableRel (yangLiftGraph (yangOddGraph k) d).Adj :=
  instDecidableRelYangLiftGraphAdj (yangOddGraph k) d

/-- Concrete `4`-regular lifted witness `yangLiftGraph (yangOddGraph 1) 3` on `48 * 5 = 240`
vertices: `yangLiftGraph (yangOddGraph 1) 3` has classical degeneracy `4`, weak degeneracy `3`,
DP-paint number at most `4`, and strict gap `weakDegeneracy < degeneracy`. -/
theorem yangLiftOddOne_witness :
    Fintype.card (YangOddVertex 1 × Fin 5) = 240 ∧
      (yangLiftGraph (yangOddGraph 1) 3).IsRegularOfDegree 4 ∧
      (yangLiftGraph (yangOddGraph 1) 3).degeneracy = 4 ∧
      (yangLiftGraph (yangOddGraph 1) 3).weakDegeneracy = 3 ∧
      (yangLiftGraph (yangOddGraph 1) 3).dpPaintNumber ≤ 4 ∧
      (yangLiftGraph (yangOddGraph 1) 3).weakDegeneracy <
        (yangLiftGraph (yangOddGraph 1) 3).degeneracy := by
  have hcard : Fintype.card (YangOddVertex 1 × Fin 5) = 240 := by
    rw [Fintype.card_prod, yangOddGraph_one_witness.1, Fintype.card_fin]
  have hd1 : 1 ≤ (4 : ℕ) := by omega
  have hd3 : 3 ≤ (4 : ℕ) := by omega
  exact ⟨hcard, yangTightRegularGraph_isRegularOfDegree hd1,
    yangTightRegularGraph_degeneracy_eq hd1, yangTightRegularGraph_weakDegeneracy_eq hd1,
    yangTightRegularGraph_dpPaintNumber_le hd1,
    yangTightRegularGraph_weakDegeneracy_lt_degeneracy hd3⟩

end ConcreteWitnesses

end Papers.arxiv_2309_12670
