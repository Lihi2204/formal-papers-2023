module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ramin Fakhimi, Hamidreza Validi,
Illya V. Hicks, Tamás Terlaky, Luis F. Zuluaga,
"On relaxations of the max k-cut problem formulations", arXiv:2308.01361 (v1),
https://arxiv.org/abs/2308.01361v1. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Integer Optimization Formulations and Continuous Relaxations of Max $k$-Cut

Formalization of the combinatorial max $k$-cut objective, the four mixed integer optimization
formulations from Section 2 of Fakhimi, Validi, Hicks, Terlaky, and Zuluaga (`arXiv:2308.01361v1`),
their exact equivalences as integer programs, and the continuous and lifted relaxations studied in
Section 3, proved under standard Lean axioms.

## Main declarations

- **Edge helpers**: `OffDiagSym2`, `offDiagMk`, `edgeToOffDiag`, `edgeInner`, `symmEdgeEntry`.
- **$\mathrm{BQO}$**: `partitionCutInd`, `maxKCutWeight`, `bqoFeasible`, `bqoObj`,
  `partitionToBQO`, `partitionToBQO_mem_bqoFeasible`, `bqoObj_partitionToBQO_eq_maxKCutWeight`,
  `exists_partitionToBQO_eq_of_mem_bqoFeasible`.
- **$\mathrm{V\text{-}MILO}$, $\mathrm{E\text{-}MILO}$, $\mathrm{MISDO\text{-}I}$, and
  $\mathrm{MISDO\text{-}II}$**: `vmiloFeasible`, `vmiloObj`, `mem_vmiloFeasible_iff_bqoFeasible`,
  `vmiloObj_eq_bqoObj_of_mem_vmiloFeasible`, `bqoZPairVec`, `emiloFeasible`, `emiloObj`,
  `bqoZPairVec_mem_emiloFeasible_of_mem_bqoFeasible`, `emiloObj_bqoZPairVec`,
  `exists_mem_bqoFeasible_bqoZPairVec_eq_of_mem_emiloFeasible`, `allOnesMatrix`, `bqoDiagMatrix`,
  `bqoZMatrix`, `misdoIFeasible`, `misdoIObj`, `isSymm_of_posSemidef_smul_sub_allOnesMatrix`,
  `bqoZMatrix_mem_misdoIFeasible_of_mem_bqoFeasible`, `misdoIObj_bqoZMatrix`,
  `exists_mem_bqoFeasible_bqoZMatrix_eq_of_mem_misdoIFeasible`, `misdoIToII`, `misdoIIToI`,
  `misdoEquiv`, `misdoIIFeasible`, `misdoIIObj`, `mem_misdoIIFeasible_misdoIToII_iff`,
  `mem_misdoIFeasible_misdoIIToI_iff`, `misdoIIObj_misdoIToII`, `misdoIObj_misdoIIToI`.
- **Relaxations**: `bqoRelaxation`, `bqoYRelaxation`, `vmiloRelaxation`, `bqoZPairRelaxation`,
  `emiloRelaxation`, `bqoZLift`, `misdoIRelaxation`, `bqoZBarMatrix`, `bqoZBarLift`,
  `misdoIIRelaxation`, `bqoZBarMatrix_eq_misdoIToII`, `mem_misdoIIRelaxation_misdoIToII_iff`,
  `snd_mem_Icc_of_mem_bqoYRelaxation`.

## Source correspondence

- Section 2 (`article.tex`, lines 289–458):
  $\mathrm{BQO}$ (`\label{eq: maxKcut_qp}`), $\mathrm{V\text{-}MILO}$ (`\label{eq:maxKcut}`),
  $\mathrm{E\text{-}MILO}$ (`\label{eq:E-MILO}`), $\mathrm{MISDO\text{-}I}$ (`\label{eq:MI-SDO}`),
  and Remark 1 (`\label{remark: misdo2}`, `\label{eq:MI-SDO2}`).
- Section 3 (`\label{section: theoretical comparison}`, lines 465–934):
  $\mathcal{R}^y_{\mathrm{BQO}}$ and Remark 2 (lines 469–515),
  $\mathcal{R}_{\mathrm{V\text{-}MILO}}$ (lines 576–581), $\mathcal{R}^z_{\mathrm{BQO}}$
  (`\label{eq:z variable definition}`) and $\mathcal{R}_{\mathrm{E\text{-}MILO}}$ (lines 671–686),
  $\mathcal{R}^Z_{\mathrm{BQO}}$ (`\label{eq:Zdef}`), $\mathcal{R}_{\mathrm{MISDO\text{-}I}}$,
  $\mathcal{R}^{\bar{Z}}_{\mathrm{BQO}}$, and $\mathcal{R}_{\mathrm{MISDO\text{-}II}}$
  (lines 839–933).
-/

@[expose] public section

namespace Papers.«arxiv_2308_01361»

namespace SimpleGraph.MaxKCut

/-! ### 1. Unordered distinct vertex pairs and edge helpers -/

/-- Unordered pairs of distinct vertices in `V`, representing $\binom{V}{2}$. -/
abbrev OffDiagSym2 (V : Type*) : Type _ := {e : Sym2 V // ¬ e.IsDiag}

section EdgeHelpers
variable {V : Type*}

/-- Constructs an unordered pair of distinct vertices from `h : u ≠ v`. -/
def offDiagMk {u v : V} (h : u ≠ v) : OffDiagSym2 V := ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩
lemma offDiagMk_def {u v : V} (h : u ≠ v) :
    offDiagMk h = ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ := rfl
@[simp, grind =] lemma offDiagMk_val {u v : V} (h : u ≠ v) : (offDiagMk h).1 = s(u, v) := rfl
/-- Constructing an off-diagonal pair is symmetric in its two distinct endpoints. -/
lemma offDiagMk_swap {u v : V} (h : u ≠ v) : offDiagMk h.symm = offDiagMk h :=
  Subtype.ext Sym2.eq_swap

/-- Maps an edge of a simple graph `G` to its underlying unordered pair of distinct vertices. -/
def edgeToOffDiag {G : SimpleGraph V} (e : G.edgeSet) : OffDiagSym2 V :=
  ⟨e.1, G.not_isDiag_of_mem_edgeSet e.2⟩
lemma edgeToOffDiag_def {G : SimpleGraph V} (e : G.edgeSet) :
    edgeToOffDiag e = ⟨e.1, G.not_isDiag_of_mem_edgeSet e.2⟩ := rfl
@[simp, grind =] lemma edgeToOffDiag_coe {G : SimpleGraph V} (e : G.edgeSet) :
    (edgeToOffDiag e : Sym2 V) = e.1 := rfl

/-- Inner product $\sum_{j=1}^k x_{uj} x_{vj}$ across the endpoints of an unordered pair. -/
noncomputable def edgeInner {k : ℕ} (x : V → Fin k → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ ∑ j : Fin k, x u j * x v j,
    fun u v ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm (x u j) (x v j)⟩
lemma edgeInner_def {k : ℕ} (x : V → Fin k → ℝ) :
    edgeInner x = Sym2.lift ⟨fun u v ↦ ∑ j : Fin k, x u j * x v j,
      fun u v ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm (x u j) (x v j)⟩ := rfl
@[simp, grind =] lemma edgeInner_mk {k : ℕ} (x : V → Fin k → ℝ) (u v : V) :
    edgeInner x s(u, v) = ∑ j : Fin k, x u j * x v j := rfl

/-- Symmetrized matrix entry $(Z_{uv} + Z_{vu}) / 2$ on an unordered pair in `Sym2 V`. -/
noncomputable def symmEdgeEntry (Z : Matrix V V ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (Z u v + Z v u) / 2, fun u v ↦ by ring⟩
lemma symmEdgeEntry_def (Z : Matrix V V ℝ) :
    symmEdgeEntry Z = Sym2.lift ⟨fun u v ↦ (Z u v + Z v u) / 2, fun u v ↦ by ring⟩ := rfl
@[simp, grind =] lemma symmEdgeEntry_mk (Z : Matrix V V ℝ) (u v : V) :
    symmEdgeEntry Z s(u, v) = (Z u v + Z v u) / 2 := rfl
/-- On a symmetric matrix `Z`, `symmEdgeEntry Z s(u, v)` coincides with `Z u v`. -/
lemma symmEdgeEntry_mk_of_isSymm {Z : Matrix V V ℝ} (hZ : Z.IsSymm) (u v : V) :
    symmEdgeEntry Z s(u, v) = Z u v := by rw [symmEdgeEntry_mk, hZ.apply v u]; ring
end EdgeHelpers

/-! ### 2. Combinatorial Max $k$-Cut and the $\mathrm{BQO}$ Formulation -/

/-- Feasible set of the $\mathrm{BQO}$ formulation of max $k$-cut. -/
def bqoFeasible (V : Type*) (k : ℕ) : Set (V → Fin k → ℝ) :=
  {x | (∀ v j, x v j = 0 ∨ x v j = 1) ∧ ∀ v, ∑ j : Fin k, x v j = 1}
lemma bqoFeasible_def (V : Type*) (k : ℕ) :
    bqoFeasible V k = {x | (∀ v j, x v j = 0 ∨ x v j = 1) ∧ ∀ v, ∑ j : Fin k, x v j = 1} := rfl

section BQO
variable {V : Type*} {k : ℕ}

@[simp, grind =] lemma mem_bqoFeasible_iff {x : V → Fin k → ℝ} :
    x ∈ bqoFeasible V k ↔ (∀ v j, x v j = 0 ∨ x v j = 1) ∧ ∀ v, ∑ j : Fin k, x v j = 1 := Iff.rfl

/-- Cut-edge indicator of `c : V → Fin k` on `Sym2 V` (`1` on distinct parts, `0` otherwise). -/
noncomputable def partitionCutInd (c : V → Fin k) : Sym2 V → ℝ := by
  classical exact Sym2.lift ⟨fun u v ↦ if c u ≠ c v then 1 else 0, fun u v ↦ by simp [ne_comm]⟩
lemma partitionCutInd_def (c : V → Fin k) : partitionCutInd c =
    Sym2.lift ⟨fun u v ↦ if c u ≠ c v then 1 else 0, fun u v ↦ by simp [ne_comm]⟩ := by
  classical ext e; induction e using Sym2.ind; simp [partitionCutInd]
lemma partitionCutInd_mk (c : V → Fin k) (u v : V) :
    partitionCutInd c s(u, v) = if c u ≠ c v then 1 else 0 := by
  rw [partitionCutInd_def, Sym2.lift_mk]
@[simp] lemma partitionCutInd_mk_of_ne {c : V → Fin k} {u v : V} (h : c u ≠ c v) :
    partitionCutInd c s(u, v) = 1 := by rw [partitionCutInd_mk, ite_eq_left h]
@[simp] lemma partitionCutInd_mk_of_eq {c : V → Fin k} {u v : V} (h : c u = c v) :
    partitionCutInd c s(u, v) = 0 := by rw [partitionCutInd_mk, ite_eq_right (not_not.mpr h)]

/-- One-hot encoding of a vertex assignment `c : V → Fin k` as a $\mathrm{BQO}$ decision table. -/
noncomputable def partitionToBQO (c : V → Fin k) : V → Fin k → ℝ := by
  classical exact fun v j ↦ if c v = j then 1 else 0
lemma partitionToBQO_def (c : V → Fin k) :
    partitionToBQO c = fun v j ↦ if c v = j then 1 else 0 := by
  classical ext v j; simp [partitionToBQO]
@[simp, grind =] lemma partitionToBQO_apply (c : V → Fin k) (v : V) (j : Fin k) :
    partitionToBQO c v j = if c v = j then 1 else 0 := by rw [partitionToBQO_def]

/-- Inner product of one-hot partition rows equals `1` if `c u = c v` and `0` otherwise. -/
lemma edgeInner_partitionToBQO_mk (c : V → Fin k) (u v : V) :
    edgeInner (partitionToBQO c) s(u, v) = if c u = c v then 1 else 0 := by
  rw [edgeInner_mk]; by_cases h : c u = c v
  · rw [ite_eq_left h, Finset.sum_eq_single (c u)]
    · simp [h]
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · rw [ite_eq_right h]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases huj : c u = j
    · subst huj; simp [Ne.symm h]
    · simp [huj]
/-- For any `e : Sym2 V`, `1 - edgeInner (partitionToBQO c) e` equals `partitionCutInd c e`. -/
lemma one_sub_edgeInner_partitionToBQO (c : V → Fin k) (e : Sym2 V) :
    1 - edgeInner (partitionToBQO c) e = partitionCutInd c e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeInner_partitionToBQO_mk, partitionCutInd_mk]; by_cases h : c u = c v <;> simp [h]
/-- Every vertex assignment `c : V → Fin k` induces a feasible $\mathrm{BQO}$ solution. -/
theorem partitionToBQO_mem_bqoFeasible (c : V → Fin k) : partitionToBQO c ∈ bqoFeasible V k :=
  ⟨fun v j ↦ by by_cases h : c v = j <;> simp [h], fun _ ↦ by simp⟩
/-- Every feasible $\mathrm{BQO}$ solution arises as `partitionToBQO c` for some `c : V → Fin k`. -/
theorem exists_partitionToBQO_eq_of_mem_bqoFeasible {x : V → Fin k → ℝ}
    (hx : x ∈ bqoFeasible V k) : ∃ c : V → Fin k, partitionToBQO c = x := by
  obtain ⟨hbin, hsum⟩ := hx
  have hex : ∀ v : V, ∃ j : Fin k, x v j = 1 := fun v ↦ by
    by_contra! hne
    linarith [hsum v, show ∑ j : Fin k, x v j = 0 from
      Finset.sum_eq_zero fun j _ ↦ (hbin v j).resolve_right (hne j)]
  refine ⟨fun v ↦ (hex v).choose, funext₂ fun v j ↦ ?_⟩
  have hv1 : x v (hex v).choose = 1 := (hex v).choose_spec
  by_cases hj : (hex v).choose = j
  · subst hj; simp [hv1]
  · rw [partitionToBQO_apply, ite_eq_right hj]
    have hnonneg : ∀ i ∈ Finset.univ.erase (hex v).choose, 0 ≤ x v i := fun i _ ↦ by
      rcases hbin v i with h0 | h1 <;> linarith
    have herase : ∑ i ∈ Finset.univ.erase (hex v).choose, x v i = 0 := by
      linarith [hsum v, hv1, Finset.add_sum_erase Finset.univ (fun i ↦ x v i)
        (Finset.mem_univ (hex v).choose)]
    exact ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp herase j
      (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j⟩)).symm
end BQO

/-- Total weight of edges cut by a vertex partition `c : V → Fin k`. -/
noncomputable def maxKCutWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (c : V → Fin k) : ℝ :=
  ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * partitionCutInd c e.1
lemma maxKCutWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (c : V → Fin k) : maxKCutWeight G w c =
      ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * partitionCutInd c e.1 := rfl

/-- Objective $\sum_{\{u,v\} \in E} w_{uv}(1 - \sum_{j=1}^k x_{uj} x_{vj})$ of $\mathrm{BQO}$. -/
noncomputable def bqoObj {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (x : V → Fin k → ℝ) : ℝ :=
  ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * (1 - edgeInner x e.1)
lemma bqoObj_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (x : V → Fin k → ℝ) : bqoObj G w x =
      ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * (1 - edgeInner x e.1) := rfl
/-- Evaluating the $\mathrm{BQO}$ objective on `partitionToBQO c` recovers `maxKCutWeight G w c`. -/
theorem bqoObj_partitionToBQO_eq_maxKCutWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : G.edgeSet → ℝ) {k : ℕ} (c : V → Fin k) :
    bqoObj G w (partitionToBQO c) = maxKCutWeight G w c := by
  simp only [bqoObj_def, maxKCutWeight_def, one_sub_edgeInner_partitionToBQO]

/-! ### 3. $\mathrm{V\text{-}MILO}$, $\mathrm{E\text{-}MILO}$, $\mathrm{MISDO\text{-}I}$, and
$\mathrm{MISDO\text{-}II}$ -/

/-- Feasible set of the vertex-based $\mathrm{V\text{-}MILO}$ formulation of max $k$-cut on `G`. -/
def vmiloFeasible {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Set ((V → Fin k → ℝ) × (G.edgeSet → ℝ)) :=
  {p | (∀ v j, p.1 v j = 0 ∨ p.1 v j = 1) ∧ (∀ e : G.edgeSet, p.2 e = 0 ∨ p.2 e = 1) ∧
    (∀ v, ∑ j : Fin k, p.1 v j = 1) ∧
    (∀ (u v : V) (h : G.Adj u v) (j : Fin k),
      p.1 u j - p.1 v j ≤ p.2 ⟨s(u, v), h⟩ ∧ p.1 v j - p.1 u j ≤ p.2 ⟨s(u, v), h⟩) ∧
    ∀ (u v : V) (h : G.Adj u v) (j : Fin k), p.1 u j + p.1 v j + p.2 ⟨s(u, v), h⟩ ≤ 2}
lemma vmiloFeasible_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    vmiloFeasible G k = {p | (∀ v j, p.1 v j = 0 ∨ p.1 v j = 1) ∧
      (∀ e : G.edgeSet, p.2 e = 0 ∨ p.2 e = 1) ∧ (∀ v, ∑ j : Fin k, p.1 v j = 1) ∧
      (∀ (u v : V) (h : G.Adj u v) (j : Fin k),
        p.1 u j - p.1 v j ≤ p.2 ⟨s(u, v), h⟩ ∧ p.1 v j - p.1 u j ≤ p.2 ⟨s(u, v), h⟩) ∧
      ∀ (u v : V) (h : G.Adj u v) (j : Fin k), p.1 u j + p.1 v j + p.2 ⟨s(u, v), h⟩ ≤ 2} := rfl
@[simp, grind =] lemma mem_vmiloFeasible_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)} :
    p ∈ vmiloFeasible G k ↔ (∀ v j, p.1 v j = 0 ∨ p.1 v j = 1) ∧
      (∀ e : G.edgeSet, p.2 e = 0 ∨ p.2 e = 1) ∧ (∀ v, ∑ j : Fin k, p.1 v j = 1) ∧
      (∀ (u v : V) (h : G.Adj u v) (j : Fin k),
        p.1 u j - p.1 v j ≤ p.2 ⟨s(u, v), h⟩ ∧ p.1 v j - p.1 u j ≤ p.2 ⟨s(u, v), h⟩) ∧
      ∀ (u v : V) (h : G.Adj u v) (j : Fin k), p.1 u j + p.1 v j + p.2 ⟨s(u, v), h⟩ ≤ 2 := Iff.rfl

/-- Objective function $\sum_{\{u,v\} \in E} w_{uv} y_{uv}$ of $\mathrm{V\text{-}MILO}$. -/
noncomputable def vmiloObj {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)) : ℝ :=
  ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * p.2 e
lemma vmiloObj_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)) : vmiloObj G w p =
      ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * p.2 e := rfl

/-- Exact equivalence between $\mathrm{V\text{-}MILO}$ feasibility and $\mathrm{BQO}$ feasibility
with $y_{uv} = 1 - \sum_{j=1}^k x_{uj} x_{vj}$. -/
theorem mem_vmiloFeasible_iff_bqoFeasible {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)} :
    p ∈ vmiloFeasible G k ↔
      p.1 ∈ bqoFeasible V k ∧ ∀ e : G.edgeSet, p.2 e = 1 - edgeInner p.1 e.1 := by
  rcases p with ⟨x, y⟩; rw [mem_vmiloFeasible_iff]; dsimp only; constructor
  · rintro ⟨hxbin, hybin, hxsum, hdiff, hsum2⟩
    obtain ⟨c, rfl⟩ := exists_partitionToBQO_eq_of_mem_bqoFeasible ⟨hxbin, hxsum⟩
    refine ⟨⟨hxbin, hxsum⟩, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := he
      rw [one_sub_edgeInner_partitionToBQO, partitionCutInd_mk]
      by_cases huv : c u = c v
      · have hub := hsum2 u v hadj (c u)
        simp only [partitionToBQO_apply, ↓reduceIte, huv.symm] at hub
        rw [ite_eq_right (not_not.mpr huv)]; rcases hybin ⟨s(u, v), hadj⟩ with h0 | h1 <;> linarith
      · have hlb := (hdiff u v hadj (c u)).1
        simp only [partitionToBQO_apply, ↓reduceIte, ite_eq_right (Ne.symm huv)] at hlb
        rw [ite_eq_left huv]; rcases hybin ⟨s(u, v), hadj⟩ with h0 | h1 <;> linarith
  · rintro ⟨hbqo, hy⟩
    obtain ⟨c, rfl⟩ := exists_partitionToBQO_eq_of_mem_bqoFeasible hbqo
    refine ⟨hbqo.1, fun ⟨e, he⟩ ↦ ?_, hbqo.2, fun u v h j ↦ ?_, fun u v h j ↦ ?_⟩
    · rw [hy ⟨e, he⟩, one_sub_edgeInner_partitionToBQO]
      induction e using Sym2.ind with
      | _ u v => rw [partitionCutInd_mk]; by_cases huv : c u = c v <;> simp [huv]
    · rw [hy ⟨s(u, v), h⟩, one_sub_edgeInner_partitionToBQO, partitionCutInd_mk,
        partitionToBQO_apply, partitionToBQO_apply]
      by_cases huv : c u = c v <;> by_cases huj : c u = j <;> by_cases hvj : c v = j <;> simp_all
    · rw [hy ⟨s(u, v), h⟩, one_sub_edgeInner_partitionToBQO, partitionCutInd_mk,
        partitionToBQO_apply, partitionToBQO_apply]
      by_cases huv : c u = c v <;> by_cases huj : c u = j <;> by_cases hvj : c v = j <;>
        simp_all <;> norm_num

/-- On any feasible $\mathrm{V\text{-}MILO}$ point, `vmiloObj G w p = bqoObj G w p.1`. -/
theorem vmiloObj_eq_bqoObj_of_mem_vmiloFeasible {V : Type*} [Fintype V] {G : SimpleGraph V}
    (w : G.edgeSet → ℝ) {k : ℕ} {p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)}
    (hp : p ∈ vmiloFeasible G k) : vmiloObj G w p = bqoObj G w p.1 := by
  rw [vmiloObj_def, bqoObj_def]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [(mem_vmiloFeasible_iff_bqoFeasible.mp hp).2 e]

/-- Pairwise inner-product vector $z_{uv} = \sum_{j=1}^k x_{uj} x_{vj}$ on `OffDiagSym2 V`. -/
noncomputable def bqoZPairVec {V : Type*} {k : ℕ} (x : V → Fin k → ℝ) : OffDiagSym2 V → ℝ :=
  fun e ↦ edgeInner x e.1
lemma bqoZPairVec_def {V : Type*} {k : ℕ} (x : V → Fin k → ℝ) :
    bqoZPairVec x = fun e ↦ edgeInner x e.1 := rfl
@[simp, grind =] lemma bqoZPairVec_apply {V : Type*} {k : ℕ} (x : V → Fin k → ℝ)
    (e : OffDiagSym2 V) : bqoZPairVec x e = edgeInner x e.1 := rfl

/-- Feasible set of the edge-based $\mathrm{E\text{-}MILO}$ formulation of max $k$-cut on `V`. -/
def emiloFeasible (V : Type*) (k : ℕ) : Set (OffDiagSym2 V → ℝ) :=
  {z | (∀ e : OffDiagSym2 V, z e = 0 ∨ z e = 1) ∧
    (∀ (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
      z (offDiagMk huv) + z (offDiagMk hvw) ≤ 1 + z (offDiagMk huw) ∧
      z (offDiagMk huw) + z (offDiagMk huv) ≤ 1 + z (offDiagMk hvw) ∧
      z (offDiagMk hvw) + z (offDiagMk huw) ≤ 1 + z (offDiagMk huv)) ∧
    ∀ Q : Finset V, Q.card = k + 1 → 1 ≤ ∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, z e.1}
lemma emiloFeasible_def (V : Type*) (k : ℕ) :
    emiloFeasible V k = {z | (∀ e : OffDiagSym2 V, z e = 0 ∨ z e = 1) ∧
      (∀ (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
        z (offDiagMk huv) + z (offDiagMk hvw) ≤ 1 + z (offDiagMk huw) ∧
        z (offDiagMk huw) + z (offDiagMk huv) ≤ 1 + z (offDiagMk hvw) ∧
        z (offDiagMk hvw) + z (offDiagMk huw) ≤ 1 + z (offDiagMk huv)) ∧
      ∀ Q : Finset V, Q.card = k + 1 →
        1 ≤ ∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, z e.1} := rfl
@[simp, grind =] lemma mem_emiloFeasible_iff {V : Type*} {k : ℕ} {z : OffDiagSym2 V → ℝ} :
    z ∈ emiloFeasible V k ↔ (∀ e : OffDiagSym2 V, z e = 0 ∨ z e = 1) ∧
      (∀ (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
        z (offDiagMk huv) + z (offDiagMk hvw) ≤ 1 + z (offDiagMk huw) ∧
        z (offDiagMk huw) + z (offDiagMk huv) ≤ 1 + z (offDiagMk hvw) ∧
        z (offDiagMk hvw) + z (offDiagMk huw) ≤ 1 + z (offDiagMk huv)) ∧
      ∀ Q : Finset V, Q.card = k + 1 →
        1 ≤ ∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, z e.1 := Iff.rfl

/-- Objective function $\sum_{\{u,v\} \in E} w_{uv}(1 - z_{uv})$ of $\mathrm{E\text{-}MILO}$. -/
noncomputable def emiloObj {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (z : OffDiagSym2 V → ℝ) : ℝ :=
  ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * (1 - z (edgeToOffDiag e))
lemma emiloObj_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (z : OffDiagSym2 V → ℝ) : emiloObj G w z =
      ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset,
        w e * (1 - z (edgeToOffDiag e)) := rfl
/-- Evaluating the $\mathrm{E\text{-}MILO}$ objective on `bqoZPairVec x` recovers `bqoObj G w x`. -/
theorem emiloObj_bqoZPairVec {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (x : V → Fin k → ℝ) : emiloObj G w (bqoZPairVec x) = bqoObj G w x := by
  simp only [emiloObj_def, bqoObj_def, bqoZPairVec_apply, edgeToOffDiag_coe]
private lemma offDiagInFinset_univ_finite {V : Type*} (Q : Finset V) :
    (Set.univ : Set {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}).Finite := by
  classical
  let g : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q} → Sym2 V := fun p ↦ p.1.1
  have hg : Set.InjOn g Set.univ := fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)
  have himg : g '' Set.univ ⊆ (Q.sym2 : Set (Sym2 V)) := by
    rintro _ ⟨p, -, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_sym2_iff.mpr p.2)
  exact (Q.sym2.finite_toSet.subset himg).of_finite_image hg
private lemma one_le_finsum_of_univ_finite {α : Type*} (hfin : (Set.univ : Set α).Finite)
    {f : α → ℝ} (h0 : ∀ i, 0 ≤ f i) (i₀ : α) (hi₀ : f i₀ = 1) : 1 ≤ ∑ᶠ i, f i := by
  have hf : f.HasFiniteSupport := hfin.subset (Set.subset_univ _)
  rw [finsum_eq_sum f hf, ← hi₀]
  exact Finset.single_le_sum (fun i _ ↦ h0 i) (hf.mem_toFinset.mpr (by simp [hi₀]))
private lemma mem_sym2_mk_subset {V : Type*} {Q : Finset V} {u v : V} (hu : u ∈ Q) (hv : v ∈ Q) :
    ∀ x ∈ s(u, v), x ∈ Q := fun _ hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

/-- Every feasible $\mathrm{BQO}$ assignment maps via `bqoZPairVec` into `emiloFeasible V k`. -/
theorem bqoZPairVec_mem_emiloFeasible_of_mem_bqoFeasible {V : Type*} {k : ℕ}
    {x : V → Fin k → ℝ} (hx : x ∈ bqoFeasible V k) : bqoZPairVec x ∈ emiloFeasible V k := by
  obtain ⟨c, rfl⟩ := exists_partitionToBQO_eq_of_mem_bqoFeasible hx
  refine ⟨fun ⟨e, _⟩ ↦ ?_, fun u v w huv hvw huw ↦ ?_, fun Q hQ ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ u v =>
      rw [bqoZPairVec_apply, edgeInner_partitionToBQO_mk]; by_cases h : c u = c v <;> simp [h]
  · simp only [bqoZPairVec_apply, offDiagMk_val, edgeInner_partitionToBQO_mk]
    by_cases h1 : c u = c v <;> by_cases h2 : c v = c w <;> by_cases h3 : c u = c w <;> simp_all
  · have hcard : Fintype.card (Fin k) < Fintype.card Q := by
      rw [Fintype.card_fin, Fintype.card_coe, hQ]; omega
    obtain ⟨a, b, hab, hcab⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun q : Q ↦ c q.1) hcard
    refine one_le_finsum_of_univ_finite (offDiagInFinset_univ_finite Q) (fun ⟨⟨e, _⟩, _⟩ ↦ ?_)
      ⟨offDiagMk (fun h ↦ hab (Subtype.ext h)), mem_sym2_mk_subset a.2 b.2⟩ (by simp [hcab])
    induction e using Sym2.ind with
    | _ u v =>
      rw [bqoZPairVec_apply, edgeInner_partitionToBQO_mk]; by_cases h : c u = c v <;> simp [h]
/-- On a finite vertex set `V`, every feasible $\mathrm{E\text{-}MILO}$ vector arises as
`bqoZPairVec x` for some feasible $\mathrm{BQO}$ solution `x`. -/
theorem exists_mem_bqoFeasible_bqoZPairVec_eq_of_mem_emiloFeasible {V : Type*} [Finite V]
    {k : ℕ} {z : OffDiagSym2 V → ℝ} (hz : z ∈ emiloFeasible V k) :
    ∃ x ∈ bqoFeasible V k, bqoZPairVec x = z := by
  classical
  obtain ⟨hbin, htri, hcliq⟩ := hz
  let r : V → V → Prop := fun u v ↦ if h : u = v then True else z (offDiagMk h) = 1
  have hr_refl : ∀ u, r u u := fun u ↦ by simp [r]
  have hr_symm : ∀ {u v}, r u v → r v u := fun {u v} huv ↦ by
    by_cases h : u = v; · subst h; exact hr_refl u
    · simpa [r, Ne.symm h, offDiagMk_swap h] using (by simpa [r, h] using huv : z (offDiagMk h) = 1)
  have hr_trans : ∀ {u v w}, r u v → r v w → r u w := fun {u v w} huv hvw ↦ by
    by_cases huv_eq : u = v; · subst huv_eq; exact hvw
    by_cases hvw_eq : v = w; · subst hvw_eq; exact huv
    by_cases huw_eq : u = w; · subst huw_eq; exact hr_refl u
    have hz_uv : z (offDiagMk huv_eq) = 1 := by simpa [r, huv_eq] using huv
    have hz_vw : z (offDiagMk hvw_eq) = 1 := by simpa [r, hvw_eq] using hvw
    have hz_uw : z (offDiagMk huw_eq) = 1 := by
      have h1 := (htri u v w huv_eq hvw_eq huw_eq).1
      rcases hbin (offDiagMk huw_eq) with h0 | h1' <;> linarith
    simpa [r, huw_eq] using hz_uw
  let s : Setoid V := ⟨r, ⟨hr_refl, hr_symm, hr_trans⟩⟩
  obtain ⟨m, ⟨equivFinS⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  have hcard : m ≤ k := by
    by_contra! hlt
    let embQ : Fin (k + 1) ↪ Quotient s := (Fin.castLEEmb hlt).trans equivFinS.symm.toEmbedding
    let embV : Fin (k + 1) ↪ V := embQ.trans ⟨Quotient.out, Quotient.out_injective⟩
    let Q : Finset V := Finset.univ.map embV
    have hzero : ∀ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, z e.1 = 0 := by
      rintro ⟨⟨e, hdiag⟩, heQ⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hdiag
        obtain ⟨i, -, hi⟩ := Finset.mem_map.mp (heQ u (Sym2.mem_mk_left u v))
        obtain ⟨j, -, hj⟩ := Finset.mem_map.mp (heQ v (Sym2.mem_mk_right u v))
        subst hi hj
        have hq_ne : (⟦embV i⟧ : Quotient s) ≠ ⟦embV j⟧ := by
          simpa [embV] using embQ.injective.ne (fun h ↦ huv (congrArg embV h))
        have hnot_r : ¬ r (embV i) (embV j) := fun hr ↦ hq_ne (Quotient.sound hr)
        exact (hbin (offDiagMk huv)).resolve_right (by simpa [r, huv] using hnot_r)
    linarith [hcliq Q (by simp [Q]),
      (by simp [hzero] : (∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, z e.1) = 0)]
  let c : V → Fin k := fun v ↦ Fin.castLE hcard (equivFinS ⟦v⟧)
  refine ⟨partitionToBQO c, partitionToBQO_mem_bqoFeasible c, funext fun ⟨e, hdiag⟩ ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hdiag
    change bqoZPairVec (partitionToBQO c) (offDiagMk huv) = z (offDiagMk huv)
    rw [bqoZPairVec_apply, offDiagMk_val, edgeInner_partitionToBQO_mk]
    have hc_iff : c u = c v ↔ z (offDiagMk huv) = 1 := by
      have hinj : Function.Injective (fun q : Quotient s ↦ Fin.castLE hcard (equivFinS q)) :=
        (Fin.castLE_injective hcard).comp equivFinS.injective
      change (fun q ↦ Fin.castLE hcard (equivFinS q)) ⟦u⟧ =
        (fun q ↦ Fin.castLE hcard (equivFinS q)) ⟦v⟧ ↔ _
      rw [hinj.eq_iff, Quotient.eq]; change r u v ↔ _; simp [r, huv]
    by_cases hc_eq : c u = c v
    · rw [ite_eq_left hc_eq, hc_iff.mp hc_eq]
    · rw [ite_eq_right hc_eq, (hbin (offDiagMk huv)).resolve_right (mt hc_iff.mpr hc_eq)]

/-- The all-ones matrix $e e^T \in \mathbb{R}^{V \times V}$. -/
noncomputable def allOnesMatrix (V : Type*) : Matrix V V ℝ :=
  Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
lemma allOnesMatrix_def (V : Type*) :
    allOnesMatrix V = Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) := rfl

section MISDOI
variable {V : Type*} {k : ℕ}

@[simp, grind =] lemma allOnesMatrix_apply (u v : V) : allOnesMatrix V u v = 1 := by
  simp [allOnesMatrix, Matrix.vecMulVec_apply]
/-- The all-ones matrix is symmetric. -/
lemma isSymm_allOnesMatrix : (allOnesMatrix V).IsSymm := by ext u v; simp
/-- The all-ones matrix over `ℝ` is Hermitian. -/
lemma isHermitian_allOnesMatrix : (allOnesMatrix V).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr isSymm_allOnesMatrix

/-- Diagonal matrix $D^x$ with diagonal entries $D^x_{vv} = 1 - \sum_{j=1}^k x_{vj}^2$. -/
noncomputable def bqoDiagMatrix (x : V → Fin k → ℝ) : Matrix V V ℝ := by
  classical exact Matrix.diagonal fun v ↦ 1 - ∑ j : Fin k, (x v j) ^ 2
@[simp, grind =] lemma bqoDiagMatrix_apply_same (x : V → Fin k → ℝ) (v : V) :
    bqoDiagMatrix x v v = 1 - ∑ j : Fin k, (x v j) ^ 2 := by classical simp [bqoDiagMatrix]
/-- Off-diagonal entries of `bqoDiagMatrix x` vanish. -/
lemma bqoDiagMatrix_apply_of_ne (x : V → Fin k → ℝ) {u v : V} (h : u ≠ v) :
    bqoDiagMatrix x u v = 0 := by classical simp [bqoDiagMatrix, Matrix.diagonal_apply_ne _ h]
/-- `bqoDiagMatrix x` is symmetric. -/
lemma isSymm_bqoDiagMatrix (x : V → Fin k → ℝ) : (bqoDiagMatrix x).IsSymm := by
  ext u v; by_cases h : u = v
  · subst h; rfl
  · simp [bqoDiagMatrix_apply_of_ne x h, bqoDiagMatrix_apply_of_ne x (Ne.symm h)]

/-- Lifted symmetric matrix $Z = D^x + \sum_{j=1}^k \mathbf{x}_j \mathbf{x}_j^T$ for `x`. -/
noncomputable def bqoZMatrix (x : V → Fin k → ℝ) : Matrix V V ℝ :=
  bqoDiagMatrix x + ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j)
lemma bqoZMatrix_def (x : V → Fin k → ℝ) : bqoZMatrix x =
    bqoDiagMatrix x + ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j) := rfl
@[simp, grind =] lemma bqoZMatrix_apply_same (x : V → Fin k → ℝ) (v : V) : bqoZMatrix x v v = 1 :=
  by simp [bqoZMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply, sq]
/-- For distinct vertices `u ≠ v`, `(bqoZMatrix x) u v` equals $\sum_{j=1}^k x_{uj} x_{vj}$. -/
lemma bqoZMatrix_apply_of_ne (x : V → Fin k → ℝ) {u v : V} (h : u ≠ v) :
    bqoZMatrix x u v = ∑ j : Fin k, x u j * x v j := by
  simp [bqoZMatrix, bqoDiagMatrix_apply_of_ne x h, Matrix.sum_apply, Matrix.vecMulVec_apply]
/-- `bqoZMatrix x` is symmetric. -/
lemma isSymm_bqoZMatrix (x : V → Fin k → ℝ) : (bqoZMatrix x).IsSymm := by
  ext u v; by_cases h : u = v
  · subst h; rfl
  · simp [Matrix.transpose_apply, bqoZMatrix_apply_of_ne x h,
      bqoZMatrix_apply_of_ne x (Ne.symm h), mul_comm]
end MISDOI

/-- Feasible set of the $\mathrm{MISDO\text{-}I}$ formulation of max $k$-cut. -/
def misdoIFeasible (V : Type*) (k : ℕ) : Set (Matrix V V ℝ) :=
  {Z | (∀ u v, Z u v = 0 ∨ Z u v = 1) ∧ (∀ v, Z v v = 1) ∧
    ((k : ℝ) • Z - allOnesMatrix V).PosSemidef}
lemma misdoIFeasible_def (V : Type*) (k : ℕ) :
    misdoIFeasible V k = {Z | (∀ u v, Z u v = 0 ∨ Z u v = 1) ∧ (∀ v, Z v v = 1) ∧
      ((k : ℝ) • Z - allOnesMatrix V).PosSemidef} := rfl
@[simp, grind =] lemma mem_misdoIFeasible_iff {V : Type*} {k : ℕ} {Z : Matrix V V ℝ} :
    Z ∈ misdoIFeasible V k ↔ (∀ u v, Z u v = 0 ∨ Z u v = 1) ∧ (∀ v, Z v v = 1) ∧
      ((k : ℝ) • Z - allOnesMatrix V).PosSemidef := Iff.rfl

/-- Objective function $\sum_{\{u,v\} \in E} w_{uv}(1 - Z_{uv})$ of $\mathrm{MISDO\text{-}I}$. -/
noncomputable def misdoIObj {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (Z : Matrix V V ℝ) : ℝ :=
  ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * (1 - symmEdgeEntry Z e.1)
lemma misdoIObj_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (Z : Matrix V V ℝ) : misdoIObj G w Z =
      ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset,
        w e * (1 - symmEdgeEntry Z e.1) := rfl

/-- Any real matrix `Z` satisfying $k Z - e e^T \succeq 0$ with $k \ge 1$ is symmetric. -/
lemma isSymm_of_posSemidef_smul_sub_allOnesMatrix {V : Type*} {k : ℕ} (hk : 1 ≤ k)
    {Z : Matrix V V ℝ} (hpsd : ((k : ℝ) • Z - allOnesMatrix V).PosSemidef) : Z.IsSymm := by
  have hsymm := Matrix.isHermitian_iff_isSymm.mp hpsd.isHermitian
  ext u v; rw [Matrix.transpose_apply]
  have huv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hsymm
  simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply] at huv
  exact mul_left_cancel₀ (by positivity : (k : ℝ) ≠ 0) (by linarith)

/-- Evaluating the $\mathrm{MISDO\text{-}I}$ objective on `bqoZMatrix x` recovers `bqoObj G w x`. -/
theorem misdoIObj_bqoZMatrix {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (x : V → Fin k → ℝ) : misdoIObj G w (bqoZMatrix x) = bqoObj G w x := by
  rw [misdoIObj_def, bqoObj_def]; refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [symmEdgeEntry_mk_of_isSymm (isSymm_bqoZMatrix x),
      bqoZMatrix_apply_of_ne x (G.ne_of_adj he), edgeInner_mk]

private lemma sum_sq_sub_ge_zero {k : ℕ} (β : Fin k → ℝ) :
    0 ≤ (k : ℝ) * ∑ j : Fin k, (β j) ^ 2 - (∑ j : Fin k, β j) ^ 2 := by
  have hident : 2 * ((k : ℝ) * ∑ j : Fin k, (β j) ^ 2 - (∑ j : Fin k, β j) ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k, (β i - β j) ^ 2 := by
    rw [show (∑ i : Fin k, ∑ j : Fin k, (β i - β j) ^ 2) =
      ∑ i : Fin k, ∑ j : Fin k, ((β i) ^ 2 - 2 * (β i * β j) + (β j) ^ 2) from
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith [show 0 ≤ ∑ i : Fin k, ∑ j : Fin k, (β i - β j) ^ 2 from
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]

private lemma posSemidef_smul_sum_vecMulVec_sub_allOnesMatrix {V : Type*} {k : ℕ}
    {x : V → Fin k → ℝ} (hxsum : ∀ v, ∑ j : Fin k, x v j = 1) :
    ((k : ℝ) • ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j) -
      allOnesMatrix V).PosSemidef := by
  let M : Matrix V V ℝ :=
    (k : ℝ) • ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j) - allOnesMatrix V
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext u v; dsimp [M]; simp [Matrix.sum_apply,
    Matrix.vecMulVec_apply, mul_comm]), fun y ↦ ?_⟩
  let β : Fin k → ℝ := fun j ↦ ∑ u ∈ y.support, y u * x u j
  let α : ℝ := ∑ u ∈ y.support, y u
  have hα : ∑ j : Fin k, β j = α := by
    dsimp [β, α]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum, hxsum u, mul_one]
  have hquad : (y.sum fun u yu ↦ y.sum fun v yv ↦ star yu * M u v * yv) =
      (k : ℝ) * ∑ j : Fin k, (β j) ^ 2 - α ^ 2 := by
    dsimp [Finsupp.sum]
    rw [show (∑ u ∈ y.support, ∑ v ∈ y.support, star (y u) * M u v * y v) =
      ∑ u ∈ y.support, ∑ v ∈ y.support,
        ((k : ℝ) * (∑ j : Fin k, (y u * x u j) * (y v * x v j)) - y u * y v) from
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        simp only [star_trivial, M, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
          Matrix.vecMulVec_apply, allOnesMatrix_apply, smul_eq_mul, sub_mul, mul_sub,
          Finset.mul_sum, Finset.sum_mul]
        congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · ring]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; congr 1
    · congr 1
      calc (∑ u ∈ y.support, ∑ v ∈ y.support, ∑ j : Fin k, (y u * x u j) * (y v * x v j))
        _ = ∑ u ∈ y.support, ∑ j : Fin k, ∑ v ∈ y.support, (y u * x u j) * (y v * x v j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ j : Fin k, ∑ u ∈ y.support, ∑ v ∈ y.support, (y u * x u j) * (y v * x v j) :=
            Finset.sum_comm
        _ = ∑ j : Fin k, (β j) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
            dsimp [β]; rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    · dsimp [α]; rw [sq, Finset.sum_mul]
  rw [hquad, ← hα]; exact sum_sq_sub_ge_zero β

/-- Every feasible $\mathrm{BQO}$ assignment maps via `bqoZMatrix` into `misdoIFeasible V k`. -/
theorem bqoZMatrix_mem_misdoIFeasible_of_mem_bqoFeasible {V : Type*} {k : ℕ}
    {x : V → Fin k → ℝ} (hx : x ∈ bqoFeasible V k) : bqoZMatrix x ∈ misdoIFeasible V k := by
  have hdiag_zero : bqoDiagMatrix x = 0 := by
    ext u v; by_cases huv : u = v
    · subst huv; rw [bqoDiagMatrix_apply_same, Matrix.zero_apply]
      have hsq : ∀ j : Fin k, (x u j) ^ 2 = x u j := fun j ↦ by
        obtain h0 | h1 := hx.1 u j <;> simp [*]
      simp [hsq, hx.2 u]
    · simp [bqoDiagMatrix_apply_of_ne x huv]
  refine ⟨fun u v ↦ ?_, fun v ↦ bqoZMatrix_apply_same x v, ?_⟩
  · by_cases huv : u = v
    · subst huv; exact Or.inr (bqoZMatrix_apply_same x u)
    · obtain ⟨c, rfl⟩ := exists_partitionToBQO_eq_of_mem_bqoFeasible hx
      rw [bqoZMatrix_apply_of_ne _ huv, ← edgeInner_mk, edgeInner_partitionToBQO_mk]
      by_cases hc : c u = c v <;> simp [hc]
  · rw [bqoZMatrix_def, hdiag_zero, zero_add]
    exact posSemidef_smul_sum_vecMulVec_sub_allOnesMatrix hx.2
private lemma triangle_of_posSemidef_misdoI {V : Type*} {k : ℕ} {Z : Matrix V V ℝ}
    (hbin : ∀ u v, Z u v = 0 ∨ Z u v = 1) (hdiag : ∀ v, Z v v = 1) (hsymm : Z.IsSymm)
    (hpsd : ((k : ℝ) • Z - allOnesMatrix V).PosSemidef) (u v w : V) :
    Z u v + Z v w ≤ 1 + Z u w := by
  let f : Fin 3 → V := fun i ↦ if i = 0 then u else if i = 1 then v else w
  let b : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 1
  have hsub := (hpsd.submatrix f).dotProduct_mulVec_nonneg b
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
    Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    allOnesMatrix_apply, f, b, ↓reduceIte, (by decide : (1 : Fin 3) ≠ 0),
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
    hdiag u, hdiag v, hdiag w, hsymm.apply u v, hsymm.apply u w, hsymm.apply v w] at hsub
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases hbin u v with huv | huv <;> rcases hbin v w with hvw | hvw <;>
    rcases hbin u w with huw | huw <;> simp only [huv, hvw, huw] at hsub ⊢ <;> linarith

/-- On a finite vertex set `V` with `1 ≤ k`, every feasible $\mathrm{MISDO\text{-}I}$ matrix
arises as `bqoZMatrix x` for some feasible $\mathrm{BQO}$ solution `x`. -/
theorem exists_mem_bqoFeasible_bqoZMatrix_eq_of_mem_misdoIFeasible {V : Type*} [Finite V]
    {k : ℕ} (hk : 1 ≤ k) {Z : Matrix V V ℝ} (hZ : Z ∈ misdoIFeasible V k) :
    ∃ x ∈ bqoFeasible V k, bqoZMatrix x = Z := by
  obtain ⟨hbin, hdiag, hpsd⟩ := hZ
  have hsymm : Z.IsSymm := isSymm_of_posSemidef_smul_sub_allOnesMatrix hk hpsd
  let z : OffDiagSym2 V → ℝ := fun e ↦ symmEdgeEntry Z e.1
  have hz_mk : ∀ {u v : V} (h : u ≠ v), z (offDiagMk h) = Z u v := fun _ ↦
    symmEdgeEntry_mk_of_isSymm hsymm _ _
  have hz_mem : z ∈ emiloFeasible V k := by
    refine ⟨fun ⟨e, _⟩ ↦ ?_, fun u v w huv hvw huw ↦ ?_, fun Q hQ ↦ ?_⟩
    · induction e using Sym2.ind with
      | _ u v => simpa [z, symmEdgeEntry_mk_of_isSymm hsymm u v] using hbin u v
    · simp only [hz_mk]
      refine ⟨triangle_of_posSemidef_misdoI hbin hdiag hsymm hpsd u v w,
        by simpa only [hsymm.apply u w, hsymm.apply v w] using
          triangle_of_posSemidef_misdoI hbin hdiag hsymm hpsd w u v,
        by simpa only [hsymm.apply v w, hsymm.apply u w, hsymm.apply u v] using
          triangle_of_posSemidef_misdoI hbin hdiag hsymm hpsd v w u⟩
    · have hex : ∃ a : Q, ∃ b : Q, a.1 ≠ b.1 ∧ Z a.1 b.1 = 1 := by
        by_contra! hall0
        have hsub := (hpsd.submatrix (Subtype.val : Q → V)).dotProduct_mulVec_nonneg fun _ ↦ 1
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, one_mul,
          mul_one] at hsub
        have hrow : ∀ a : Q, (∑ b : Q, ((k : ℝ) * Z a.1 b.1 - 1)) = -1 := fun a ↦ by
          classical
          have hZrow : ∀ b : Q, Z a.1 b.1 = if b = a then 1 else 0 := fun b ↦ by
            by_cases hba : b = a
            · subst hba; simp [hdiag b.1]
            · rw [ite_eq_right hba]
              exact (hbin a.1 b.1).resolve_right (hall0 a b fun h ↦ hba (Subtype.ext h.symm))
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hZrow, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_coe, hQ, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
        linarith [show (0 : ℝ) < (k : ℝ) + 1 by positivity,
          show (∑ a : Q, ∑ b : Q, ((k : ℝ) * Z a.1 b.1 - 1)) = -((k : ℝ) + 1) by
            simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hQ,
              nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring]
      obtain ⟨a, b, hab, hZab⟩ := hex
      refine one_le_finsum_of_univ_finite (offDiagInFinset_univ_finite Q)
        (fun ⟨⟨e, _⟩, _⟩ ↦ ?_) ⟨offDiagMk hab, mem_sym2_mk_subset a.2 b.2⟩
        (by change symmEdgeEntry Z s(a.1, b.1) = 1; rw [symmEdgeEntry_mk_of_isSymm hsymm, hZab])
      induction e using Sym2.ind with
      | _ u v =>
        change 0 ≤ symmEdgeEntry Z s(u, v); rw [symmEdgeEntry_mk_of_isSymm hsymm u v]
        rcases hbin u v with h0 | h1 <;> linarith
  obtain ⟨x, hx, hxz⟩ := exists_mem_bqoFeasible_bqoZPairVec_eq_of_mem_emiloFeasible hz_mem
  refine ⟨x, hx, Matrix.ext fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; rw [bqoZMatrix_apply_same, hdiag u]
  · rw [bqoZMatrix_apply_of_ne x huv]
    simpa [bqoZPairVec_apply, offDiagMk_val, edgeInner_mk, hz_mk huv] using
      congrFun hxz (offDiagMk huv)

/-! #### $\mathrm{MISDO\text{-}II}$ reformulation -/

section MISDOII
variable {V : Type*}

/-- Affine map $\bar{Z} = \frac{k}{k - 1} Z - \frac{1}{k - 1} e e^T$ from $\mathrm{MISDO\text{-}I}$
to $\mathrm{MISDO\text{-}II}$. -/
noncomputable def misdoIToII (k : ℕ) (Z : Matrix V V ℝ) : Matrix V V ℝ :=
  ((k : ℝ) / ((k : ℝ) - 1)) • Z - (1 / ((k : ℝ) - 1)) • allOnesMatrix V
lemma misdoIToII_def (k : ℕ) (Z : Matrix V V ℝ) :
    misdoIToII k Z = ((k : ℝ) / ((k : ℝ) - 1)) • Z - (1 / ((k : ℝ) - 1)) • allOnesMatrix V := rfl
@[simp, grind =] lemma misdoIToII_apply (k : ℕ) (Z : Matrix V V ℝ) (u v : V) :
    misdoIToII k Z u v = ((k : ℝ) / ((k : ℝ) - 1)) * Z u v - 1 / ((k : ℝ) - 1) := by
  simp [misdoIToII]
/-- Inverse affine map $Z = \frac{k - 1}{k} \bar{Z} + \frac{1}{k} e e^T$ from
$\mathrm{MISDO\text{-}II}$ to $\mathrm{MISDO\text{-}I}$. -/
noncomputable def misdoIIToI (k : ℕ) (ZBar : Matrix V V ℝ) : Matrix V V ℝ :=
  (((k : ℝ) - 1) / (k : ℝ)) • ZBar + (1 / (k : ℝ)) • allOnesMatrix V
lemma misdoIIToI_def (k : ℕ) (ZBar : Matrix V V ℝ) :
    misdoIIToI k ZBar = (((k : ℝ) - 1) / (k : ℝ)) • ZBar + (1 / (k : ℝ)) • allOnesMatrix V := rfl
@[simp, grind =] lemma misdoIIToI_apply (k : ℕ) (ZBar : Matrix V V ℝ) (u v : V) :
    misdoIIToI k ZBar u v = (((k : ℝ) - 1) / (k : ℝ)) * ZBar u v + 1 / (k : ℝ) := by
  simp [misdoIIToI]
/-- For `2 ≤ k`, `misdoIToII k` and `misdoIIToI k` form a bijection on `Matrix V V ℝ`. -/
noncomputable def misdoEquiv {k : ℕ} (hk : 2 ≤ k) : Matrix V V ℝ ≃ Matrix V V ℝ where
  toFun := misdoIToII k
  invFun := misdoIIToI k
  left_inv Z := by
    have hk0 : (k : ℝ) ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
    ext u v; simp only [misdoIIToI_apply, misdoIToII_apply]; field_simp; ring
  right_inv ZBar := by
    have hk0 : (k : ℝ) ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
    ext u v; simp only [misdoIToII_apply, misdoIIToI_apply]; field_simp; ring
@[simp, grind =] lemma misdoEquiv_apply {k : ℕ} (hk : 2 ≤ k) (Z : Matrix V V ℝ) :
    misdoEquiv hk Z = misdoIToII k Z := rfl
@[simp, grind =] lemma misdoEquiv_symm_apply {k : ℕ} (hk : 2 ≤ k) (ZBar : Matrix V V ℝ) :
    (misdoEquiv hk).symm ZBar = misdoIIToI k ZBar := rfl
end MISDOII

/-- Feasible set of $\mathrm{MISDO\text{-}II}$ with entries in $\{-1/(k - 1), 1\}$. -/
def misdoIIFeasible (V : Type*) (k : ℕ) : Set (Matrix V V ℝ) :=
  {ZBar | (∀ u v, ZBar u v = -1 / ((k : ℝ) - 1) ∨ ZBar u v = 1) ∧
    (∀ v, ZBar v v = 1) ∧ ZBar.PosSemidef}
lemma misdoIIFeasible_def (V : Type*) (k : ℕ) :
    misdoIIFeasible V k = {ZBar | (∀ u v, ZBar u v = -1 / ((k : ℝ) - 1) ∨ ZBar u v = 1) ∧
      (∀ v, ZBar v v = 1) ∧ ZBar.PosSemidef} := rfl
@[simp, grind =] lemma mem_misdoIIFeasible_iff {V : Type*} {k : ℕ} {ZBar : Matrix V V ℝ} :
    ZBar ∈ misdoIIFeasible V k ↔ (∀ u v, ZBar u v = -1 / ((k : ℝ) - 1) ∨ ZBar u v = 1) ∧
      (∀ v, ZBar v v = 1) ∧ ZBar.PosSemidef := Iff.rfl
/-- Objective $\frac{k - 1}{k} \sum_{\{u,v\} \in E} w_{uv}(1 - \bar{Z}_{uv})$ of
$\mathrm{MISDO\text{-}II}$. -/
noncomputable def misdoIIObj {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (k : ℕ) (ZBar : Matrix V V ℝ) : ℝ :=
  (((k : ℝ) - 1) / (k : ℝ)) *
    ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset, w e * (1 - symmEdgeEntry ZBar e.1)
lemma misdoIIObj_def {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    (k : ℕ) (ZBar : Matrix V V ℝ) : misdoIIObj G w k ZBar = (((k : ℝ) - 1) / (k : ℝ)) *
      ∑ e ∈ (Set.toFinite (Set.univ : Set G.edgeSet)).toFinset,
        w e * (1 - symmEdgeEntry ZBar e.1) := rfl
private lemma misdoIToII_eq_smul {V : Type*} (k : ℕ) (Z : Matrix V V ℝ) :
    misdoIToII k Z = (1 / ((k : ℝ) - 1)) • ((k : ℝ) • Z - allOnesMatrix V) := by
  ext u v; simp only [misdoIToII_apply, Matrix.smul_apply, Matrix.sub_apply,
    allOnesMatrix_apply, smul_eq_mul]; ring
private lemma posSemidef_misdoIToII_iff {V : Type*} {k : ℕ} (hk : 2 ≤ k) (Z : Matrix V V ℝ) :
    (misdoIToII k Z).PosSemidef ↔ ((k : ℝ) • Z - allOnesMatrix V).PosSemidef := by
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  refine ⟨fun hpsd ↦ ?_, fun hpsd ↦ by rw [misdoIToII_eq_smul]; exact hpsd.smul (by positivity)⟩
  have hsmul : ((k : ℝ) - 1) • misdoIToII k Z = (k : ℝ) • Z - allOnesMatrix V := by
    rw [misdoIToII_eq_smul, smul_smul, mul_one_div_cancel hk1_pos.ne', one_smul]
  exact hsmul ▸ hpsd.smul hk1_pos.le
private lemma misdoIToII_apply_eq_one_iff {V : Type*} {k : ℕ} (hk : 2 ≤ k)
    (Z : Matrix V V ℝ) (u v : V) : misdoIToII k Z u v = 1 ↔ Z u v = 1 := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  rw [misdoIToII_apply]; refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp⟩
  have hmul : (k : ℝ) * (Z u v - 1) = 0 := by field_simp at h; linarith
  linarith [(mul_eq_zero.mp hmul).resolve_left hk0]
/-- For `2 ≤ k`, `misdoIToII k Z ∈ misdoIIFeasible V k` iff `Z ∈ misdoIFeasible V k`. -/
theorem mem_misdoIIFeasible_misdoIToII_iff {V : Type*} {k : ℕ} (hk : 2 ≤ k) {Z : Matrix V V ℝ} :
    misdoIToII k Z ∈ misdoIIFeasible V k ↔ Z ∈ misdoIFeasible V k := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  simp only [mem_misdoIIFeasible_iff, mem_misdoIFeasible_iff]
  refine and_congr (forall₂_congr fun u v ↦ ?_)
    (and_congr (forall_congr' fun v ↦ misdoIToII_apply_eq_one_iff hk Z v v)
      (posSemidef_misdoIToII_iff hk Z))
  rw [or_congr_right (misdoIToII_apply_eq_one_iff hk Z u v), misdoIToII_apply]
  refine or_congr_left ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0]; ring⟩
  have hmul : ((k : ℝ) / ((k : ℝ) - 1)) * Z u v = 0 := by
    linarith [show -1 / ((k : ℝ) - 1) = -(1 / ((k : ℝ) - 1)) by ring]
  exact (mul_eq_zero.mp hmul).resolve_left (div_ne_zero (by linarith) (by linarith))
/-- For `2 ≤ k`, `misdoIIToI k ZBar ∈ misdoIFeasible V k` iff `ZBar ∈ misdoIIFeasible V k`. -/
theorem mem_misdoIFeasible_misdoIIToI_iff {V : Type*} {k : ℕ} (hk : 2 ≤ k) {ZBar : Matrix V V ℝ} :
    misdoIIToI k ZBar ∈ misdoIFeasible V k ↔ ZBar ∈ misdoIIFeasible V k := by
  rw [← mem_misdoIIFeasible_misdoIToII_iff hk]
  have hinv : misdoIToII k (misdoIIToI k ZBar) = ZBar := (misdoEquiv hk).right_inv ZBar; rw [hinv]
/-- For `2 ≤ k`, `misdoIToII k` preserves objective values from $\mathrm{MISDO\text{-}I}$ to
$\mathrm{MISDO\text{-}II}$. -/
theorem misdoIIObj_misdoIToII {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (hk : 2 ≤ k) (Z : Matrix V V ℝ) :
    misdoIIObj G w k (misdoIToII k Z) = misdoIObj G w Z := by
  have hk0 : (k : ℝ) ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ k from Nat.ofNat_le_cast.mpr hk]
  rw [misdoIIObj_def, misdoIObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨e, _⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp only [symmEdgeEntry_mk, misdoIToII_apply]; field_simp; ring
/-- For `2 ≤ k`, `misdoIIToI k` preserves objective values from $\mathrm{MISDO\text{-}II}$ to
$\mathrm{MISDO\text{-}I}$. -/
theorem misdoIObj_misdoIIToI {V : Type*} [Fintype V] (G : SimpleGraph V) (w : G.edgeSet → ℝ)
    {k : ℕ} (hk : 2 ≤ k) (ZBar : Matrix V V ℝ) :
    misdoIObj G w (misdoIIToI k ZBar) = misdoIIObj G w k ZBar := by
  rw [← misdoIIObj_misdoIToII G w hk (misdoIIToI k ZBar)]
  have hinv : misdoIToII k (misdoIIToI k ZBar) = ZBar := (misdoEquiv hk).right_inv ZBar; rw [hinv]

/-! ### 4. Continuous and Lifted Relaxations -/

/-- Continuous relaxation $\mathcal{R}_{\mathrm{BQO}}$ of the $\mathrm{BQO}$ formulation. -/
def bqoRelaxation (V : Type*) (k : ℕ) : Set (V → Fin k → ℝ) :=
  {x | (∀ v j, x v j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, ∑ j : Fin k, x v j = 1}
lemma bqoRelaxation_def (V : Type*) (k : ℕ) :
    bqoRelaxation V k = {x | (∀ v j, x v j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, ∑ j : Fin k, x v j = 1} :=
  rfl
/-- Every feasible binary $\mathrm{BQO}$ assignment belongs to `bqoRelaxation V k`. -/
lemma bqoFeasible_subset_bqoRelaxation (V : Type*) (k : ℕ) :
    bqoFeasible V k ⊆ bqoRelaxation V k := fun _ ⟨hbin, hsum⟩ ↦
  ⟨fun v j ↦ by obtain h0 | h1 := hbin v j <;> simp [*], hsum⟩
/-- Lifted continuous relaxation $\mathcal{R}^y_{\mathrm{BQO}}$ in $(x, y)$-space. -/
def bqoYRelaxation {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Set ((V → Fin k → ℝ) × (G.edgeSet → ℝ)) :=
  {p | p.1 ∈ bqoRelaxation V k ∧ ∀ e : G.edgeSet, p.2 e = 1 - edgeInner p.1 e.1}
lemma bqoYRelaxation_def {V : Type*} (G : SimpleGraph V) (k : ℕ) : bqoYRelaxation G k =
    {p | p.1 ∈ bqoRelaxation V k ∧ ∀ e : G.edgeSet, p.2 e = 1 - edgeInner p.1 e.1} := rfl
/-- Continuous relaxation polytope $\mathcal{R}_{\mathrm{V\text{-}MILO}}$. -/
def vmiloRelaxation {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Set ((V → Fin k → ℝ) × (G.edgeSet → ℝ)) :=
  {p | (∀ v j, p.1 v j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ e : G.edgeSet, p.2 e ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ v, ∑ j : Fin k, p.1 v j = 1) ∧
    (∀ (u v : V) (h : G.Adj u v) (j : Fin k),
      p.1 u j - p.1 v j ≤ p.2 ⟨s(u, v), h⟩ ∧ p.1 v j - p.1 u j ≤ p.2 ⟨s(u, v), h⟩) ∧
    ∀ (u v : V) (h : G.Adj u v) (j : Fin k), p.1 u j + p.1 v j + p.2 ⟨s(u, v), h⟩ ≤ 2}
lemma vmiloRelaxation_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    vmiloRelaxation G k = {p | (∀ v j, p.1 v j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e : G.edgeSet, p.2 e ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ v, ∑ j : Fin k, p.1 v j = 1) ∧
      (∀ (u v : V) (h : G.Adj u v) (j : Fin k),
        p.1 u j - p.1 v j ≤ p.2 ⟨s(u, v), h⟩ ∧ p.1 v j - p.1 u j ≤ p.2 ⟨s(u, v), h⟩) ∧
      ∀ (u v : V) (h : G.Adj u v) (j : Fin k), p.1 u j + p.1 v j + p.2 ⟨s(u, v), h⟩ ≤ 2} := rfl
/-- Lifted continuous relaxation $\mathcal{R}^z_{\mathrm{BQO}}$ in $(x, z)$-space. -/
def bqoZPairRelaxation (V : Type*) (k : ℕ) : Set ((V → Fin k → ℝ) × (OffDiagSym2 V → ℝ)) :=
  {p | p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZPairVec p.1}
lemma bqoZPairRelaxation_def (V : Type*) (k : ℕ) :
    bqoZPairRelaxation V k = {p | p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZPairVec p.1} := rfl
/-- Continuous relaxation polytope $\mathcal{R}_{\mathrm{E\text{-}MILO}}$. -/
def emiloRelaxation (V : Type*) (k : ℕ) : Set (OffDiagSym2 V → ℝ) :=
  {z | (∀ e : OffDiagSym2 V, z e ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
      z (offDiagMk huv) + z (offDiagMk hvw) ≤ 1 + z (offDiagMk huw) ∧
      z (offDiagMk huw) + z (offDiagMk huv) ≤ 1 + z (offDiagMk hvw) ∧
      z (offDiagMk hvw) + z (offDiagMk huw) ≤ 1 + z (offDiagMk huv)) ∧
    ∀ Q : Finset V, Q.card = k + 1 → 1 ≤ ∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, z e.1}
lemma emiloRelaxation_def (V : Type*) (k : ℕ) :
    emiloRelaxation V k = {z | (∀ e : OffDiagSym2 V, z e ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
        z (offDiagMk huv) + z (offDiagMk hvw) ≤ 1 + z (offDiagMk huw) ∧
        z (offDiagMk huw) + z (offDiagMk huv) ≤ 1 + z (offDiagMk hvw) ∧
        z (offDiagMk hvw) + z (offDiagMk huw) ≤ 1 + z (offDiagMk huv)) ∧
      ∀ Q : Finset V, Q.card = k + 1 →
        1 ≤ ∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, z e.1} := rfl
/-- Lifted continuous relaxation $\mathcal{R}^Z_{\mathrm{BQO}}$ in $(x, Z)$-space. -/
def bqoZLift (V : Type*) (k : ℕ) : Set ((V → Fin k → ℝ) × Matrix V V ℝ) :=
  {p | p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZMatrix p.1}
lemma bqoZLift_def (V : Type*) (k : ℕ) :
    bqoZLift V k = {p | p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZMatrix p.1} := rfl
/-- Continuous relaxation $\mathcal{R}_{\mathrm{MISDO\text{-}I}}$. -/
def misdoIRelaxation (V : Type*) (k : ℕ) : Set (Matrix V V ℝ) :=
  {Z | (∀ u v, Z u v ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ v, Z v v = 1) ∧
    ((k : ℝ) • Z - allOnesMatrix V).PosSemidef}
lemma misdoIRelaxation_def (V : Type*) (k : ℕ) :
    misdoIRelaxation V k = {Z | (∀ u v, Z u v ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ v, Z v v = 1) ∧
      ((k : ℝ) • Z - allOnesMatrix V).PosSemidef} := rfl

section Relaxations
variable {V : Type*} {k : ℕ}

@[simp, grind =] lemma mem_bqoRelaxation_iff {x : V → Fin k → ℝ} :
    x ∈ bqoRelaxation V k ↔
      (∀ v j, x v j ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v, ∑ j : Fin k, x v j = 1 := Iff.rfl
@[simp, grind =] lemma mem_bqoYRelaxation_iff {G : SimpleGraph V}
    {p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)} :
    p ∈ bqoYRelaxation G k ↔
      p.1 ∈ bqoRelaxation V k ∧ ∀ e : G.edgeSet, p.2 e = 1 - edgeInner p.1 e.1 := Iff.rfl
@[simp, grind =] lemma mem_vmiloRelaxation_iff {G : SimpleGraph V}
    {p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)} :
    p ∈ vmiloRelaxation G k ↔ (∀ v j, p.1 v j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e : G.edgeSet, p.2 e ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ v, ∑ j : Fin k, p.1 v j = 1) ∧
      (∀ (u v : V) (h : G.Adj u v) (j : Fin k),
        p.1 u j - p.1 v j ≤ p.2 ⟨s(u, v), h⟩ ∧ p.1 v j - p.1 u j ≤ p.2 ⟨s(u, v), h⟩) ∧
      ∀ (u v : V) (h : G.Adj u v) (j : Fin k), p.1 u j + p.1 v j + p.2 ⟨s(u, v), h⟩ ≤ 2 := Iff.rfl
@[simp, grind =] lemma mem_bqoZPairRelaxation_iff {p : (V → Fin k → ℝ) × (OffDiagSym2 V → ℝ)} :
    p ∈ bqoZPairRelaxation V k ↔ p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZPairVec p.1 := Iff.rfl
@[simp, grind =] lemma mem_emiloRelaxation_iff {z : OffDiagSym2 V → ℝ} :
    z ∈ emiloRelaxation V k ↔ (∀ e : OffDiagSym2 V, z e ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ (u v w : V) (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w),
        z (offDiagMk huv) + z (offDiagMk hvw) ≤ 1 + z (offDiagMk huw) ∧
        z (offDiagMk huw) + z (offDiagMk huv) ≤ 1 + z (offDiagMk hvw) ∧
        z (offDiagMk hvw) + z (offDiagMk huw) ≤ 1 + z (offDiagMk huv)) ∧
      ∀ Q : Finset V, Q.card = k + 1 →
        1 ≤ ∑ᶠ e : {p : OffDiagSym2 V // ∀ v ∈ p.1, v ∈ Q}, z e.1 := Iff.rfl
@[simp, grind =] lemma mem_bqoZLift_iff {p : (V → Fin k → ℝ) × Matrix V V ℝ} :
    p ∈ bqoZLift V k ↔ p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZMatrix p.1 := Iff.rfl
@[simp, grind =] lemma mem_misdoIRelaxation_iff {Z : Matrix V V ℝ} :
    Z ∈ misdoIRelaxation V k ↔ (∀ u v, Z u v ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ v, Z v v = 1) ∧
      ((k : ℝ) • Z - allOnesMatrix V).PosSemidef := Iff.rfl
/-- For any `p ∈ bqoYRelaxation G k`, `p.2 e ∈ [0, 1]` holds automatically for every edge `e`. -/
theorem snd_mem_Icc_of_mem_bqoYRelaxation {G : SimpleGraph V}
    {p : (V → Fin k → ℝ) × (G.edgeSet → ℝ)} (hp : p ∈ bqoYRelaxation G k) (e : G.edgeSet) :
    p.2 e ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨⟨hIcc, hsum⟩, hy⟩ := hp; rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [hy ⟨s(u, v), he⟩, edgeInner_mk]
    exact ⟨by linarith [hsum u, show ∑ j : Fin k, p.1 u j * p.1 v j ≤ ∑ j : Fin k, p.1 u j from
      Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hIcc u j).1 (hIcc v j).2],
      by linarith [show 0 ≤ ∑ j : Fin k, p.1 u j * p.1 v j from
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hIcc u j).1 (hIcc v j).1]⟩
/-- Lifted matrix
$\bar{Z} = \frac{1}{k - 1}(k D^x - e e^T + k \sum_{j=1}^k \mathbf{x}_j \mathbf{x}_j^T)$. -/
noncomputable def bqoZBarMatrix (x : V → Fin k → ℝ) : Matrix V V ℝ :=
  (1 / ((k : ℝ) - 1)) • ((k : ℝ) • bqoDiagMatrix x - allOnesMatrix V +
    (k : ℝ) • ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j))
lemma bqoZBarMatrix_def (x : V → Fin k → ℝ) :
    bqoZBarMatrix x = (1 / ((k : ℝ) - 1)) • ((k : ℝ) • bqoDiagMatrix x - allOnesMatrix V +
      (k : ℝ) • ∑ j : Fin k, Matrix.vecMulVec (fun v ↦ x v j) (fun v ↦ x v j)) := rfl
/-- `bqoZBarMatrix x` coincides with `misdoIToII k (bqoZMatrix x)`. -/
lemma bqoZBarMatrix_eq_misdoIToII (x : V → Fin k → ℝ) :
    bqoZBarMatrix x = misdoIToII k (bqoZMatrix x) := by
  ext u v; simp only [bqoZBarMatrix_def, misdoIToII_apply, bqoZMatrix_def, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, allOnesMatrix_apply, smul_eq_mul]; ring
end Relaxations

@[simp] lemma image_snd_bqoZPairRelaxation (V : Type*) (k : ℕ) :
    Prod.snd '' bqoZPairRelaxation V k = bqoZPairVec '' bqoRelaxation V k := by ext; simp [eq_comm]
@[simp] lemma image_snd_bqoZLift (V : Type*) (k : ℕ) :
    Prod.snd '' bqoZLift V k = bqoZMatrix '' bqoRelaxation V k := by ext; simp [eq_comm]
/-- Lifted continuous relaxation $\mathcal{R}^{\bar{Z}}_{\mathrm{BQO}}$ in $(x, \bar{Z})$-space. -/
def bqoZBarLift (V : Type*) (k : ℕ) : Set ((V → Fin k → ℝ) × Matrix V V ℝ) :=
  {p | p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZBarMatrix p.1}
lemma bqoZBarLift_def (V : Type*) (k : ℕ) :
    bqoZBarLift V k = {p | p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZBarMatrix p.1} := rfl
@[simp, grind =] lemma mem_bqoZBarLift_iff {V : Type*} {k : ℕ}
    {p : (V → Fin k → ℝ) × Matrix V V ℝ} :
    p ∈ bqoZBarLift V k ↔ p.1 ∈ bqoRelaxation V k ∧ p.2 = bqoZBarMatrix p.1 := Iff.rfl
@[simp] lemma image_snd_bqoZBarLift (V : Type*) (k : ℕ) :
    Prod.snd '' bqoZBarLift V k = bqoZBarMatrix '' bqoRelaxation V k := by ext; simp [eq_comm]
/-- Continuous relaxation $\mathcal{R}_{\mathrm{MISDO\text{-}II}}$. -/
def misdoIIRelaxation (V : Type*) (k : ℕ) : Set (Matrix V V ℝ) :=
  {ZBar | (∀ u v, ZBar u v ∈ Set.Icc (-1 / ((k : ℝ) - 1)) 1) ∧
    (∀ v, ZBar v v = 1) ∧ ZBar.PosSemidef}
lemma misdoIIRelaxation_def (V : Type*) (k : ℕ) :
    misdoIIRelaxation V k = {ZBar | (∀ u v, ZBar u v ∈ Set.Icc (-1 / ((k : ℝ) - 1)) 1) ∧
      (∀ v, ZBar v v = 1) ∧ ZBar.PosSemidef} := rfl
@[simp, grind =] lemma mem_misdoIIRelaxation_iff {V : Type*} {k : ℕ} {ZBar : Matrix V V ℝ} :
    ZBar ∈ misdoIIRelaxation V k ↔ (∀ u v, ZBar u v ∈ Set.Icc (-1 / ((k : ℝ) - 1)) 1) ∧
      (∀ v, ZBar v v = 1) ∧ ZBar.PosSemidef := Iff.rfl
/-- For `2 ≤ k`, `misdoIToII k Z ∈ misdoIIRelaxation V k` iff `Z ∈ misdoIRelaxation V k`. -/
theorem mem_misdoIIRelaxation_misdoIToII_iff {V : Type*} {k : ℕ} (hk : 2 ≤ k) {Z : Matrix V V ℝ} :
    misdoIToII k Z ∈ misdoIIRelaxation V k ↔ Z ∈ misdoIRelaxation V k := by
  have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hdiv_pos : 0 < (k : ℝ) / ((k : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have h1 : ((k : ℝ) / ((k : ℝ) - 1)) * 1 - 1 / ((k : ℝ) - 1) = 1 := by
    have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  simp only [mem_misdoIIRelaxation_iff, mem_misdoIRelaxation_iff]
  refine and_congr (forall₂_congr fun u v ↦ ?_)
    (and_congr (forall_congr' fun v ↦ misdoIToII_apply_eq_one_iff hk Z v v)
      (posSemidef_misdoIToII_iff hk Z))
  simp only [Set.mem_Icc, misdoIToII_apply]
  refine ⟨fun ⟨hlb, hub⟩ ↦ ⟨?_, ?_⟩, fun ⟨hlb, hub⟩ ↦ ⟨?_, ?_⟩⟩
  · exact nonneg_of_mul_nonneg_right
      (by linarith [show -1 / ((k : ℝ) - 1) = -(1 / ((k : ℝ) - 1)) by ring]) hdiv_pos
  · linarith [nonpos_of_mul_nonpos_right
      (by linarith : ((k : ℝ) / ((k : ℝ) - 1)) * (Z u v - 1) ≤ 0) hdiv_pos]
  · linarith [mul_nonneg hdiv_pos.le hlb, show -1 / ((k : ℝ) - 1) = -(1 / ((k : ℝ) - 1)) by ring]
  · linarith [mul_le_mul_of_nonneg_left hub hdiv_pos.le]

end SimpleGraph.MaxKCut

end Papers.«arxiv_2308_01361»
