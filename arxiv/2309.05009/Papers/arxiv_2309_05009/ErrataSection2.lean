module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Mai, "Dual of the Hopf Algebra
   Consisting of the Adjacency Matrices", arXiv:2309.05009 (v1),
   https://arxiv.org/abs/2309.05009. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05009/README.md.
-/

public import Papers.arxiv_2309_05009.DualHopf
public import Papers.arxiv_2309_05009.InsertionDuality

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Source Discrepancies in Section 2.1 (`arXiv:2309.05009v1`, Proposition 2.1, Def. 2.2 & Eq. (2.2))

Formalizes canonical concrete adjacency matrices (`adjK2`, `adjP3`, `adjP4`, `adjK4`, `adjK5`) and
standard-Lean-axioms-only counterexamples for the compiled Section 2.1 discrepancies of Zhou Mai
(`arXiv:2309.05009v1`):

1. **Proposition 2.1** (`main.tex`:286–292): `i ≤ j` includes `i = j`, yielding diagonal entry
   `1 ≠ 0` and violating zero-diagonality (`erratum_prop_2_1_diag_nonzero`,
   `erratum_prop_2_1_fin_two`).
2. **Definition 2.2 & Equation (2.2)** (`main.tex`:394–397, 539–558): omitting non-isolation
   creates infinitely many degree-`1` orbits `{K_2 ⊕ 0_r}` (`r : ℕ`) and breaks Definition 2.2
   connectivity on `3` vertices (`K_2 ⊕ 0_1`) and `4` vertices (`K_2 ⊕ 0_2`)
   (`erratum_eq_2_2_infinite_degree_one`, `erratum_def_2_2_k2_zero1`, `erratum_def_2_2_k2_zero2`).
-/

public section

namespace Papers.arxiv_2309_05009

open scoped BigOperators

/-! ### Canonical concrete matrices (`K₂`, `P₃`, `P₄`, `K₄`, `K₅`) -/

/-- Complete graph `K₂` (`P₂`) on `Fin 2`. -/
def adjK2 : AdjMatrix 2 where
  mat := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  isSymm := by ext i j; simp [eq_comm]
  diag_zero i := by simp

@[simp]
lemma adjK2_mat (i j : Fin 2) : adjK2.mat i j = if i ≠ j then 1 else 0 := by rfl

lemma adjK2_ne_zero : adjK2 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : AdjMatrix 2 ↦ M.mat 0 1) h
  simp at h01

/-- `adjK2` is connected (`IsConn`). -/
lemma adjK2_isConn : adjK2.IsConn :=
  (isConn_adjMatrix_two_iff adjK2).mpr adjK2_ne_zero

lemma adjK2_degree : adjK2.degree = 1 := by
  have h := SymMat.two_mul_degree adjK2
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, adjK2.mat i j) = 2 := by decide
  omega

/-- Isomorphism class `{K₂}` in `AdjClass`. -/
noncomputable def classK2 : AdjClass :=
  AdjClass.ofSymMat adjK2 adjK2_isConn.noIsolated

lemma classK2_def : classK2 = AdjClass.ofSymMat adjK2 adjK2_isConn.noIsolated := by rfl

/-- Connected class `{K₂}` in `ConnClass`. -/
noncomputable def connK2 : ConnClass :=
  ⟨classK2, (AdjClass.isConn_ofSymMat adjK2 adjK2_isConn.noIsolated).mpr adjK2_isConn⟩

lemma classK2_isConn : classK2.IsConn := connK2.2
lemma classK2_ne_one : classK2 ≠ 1 := classK2_isConn.ne_one
lemma classK2_degree : classK2.degree = 1 := by simp [classK2, adjK2_degree]
lemma classK2_order : classK2.order = 2 := by simp [classK2]

lemma classK2_sq_ne_one : classK2 * classK2 ≠ 1 := by
  intro h
  have ho := congrArg AdjClass.order h
  rw [AdjClass.order_mul, AdjClass.order_one, classK2_order] at ho
  omega

lemma classK2_sq_ne_classK2 : classK2 * classK2 ≠ classK2 := by
  intro h
  have ho := congrArg AdjClass.order h
  rw [AdjClass.order_mul, classK2_order] at ho
  omega

lemma classK2_cube_ne_one : classK2 * classK2 * classK2 ≠ 1 := by
  intro h
  have ho := congrArg AdjClass.order h
  rw [AdjClass.order_mul, AdjClass.order_mul, AdjClass.order_one, classK2_order] at ho
  omega

lemma classK2_cube_ne_classK2 : classK2 * classK2 * classK2 ≠ classK2 := by
  intro h
  have ho := congrArg AdjClass.order h
  rw [AdjClass.order_mul, AdjClass.order_mul, classK2_order] at ho
  omega

lemma classK2_cube_ne_classK2_sq : classK2 * classK2 * classK2 ≠ classK2 * classK2 := by
  intro h
  have ho := congrArg AdjClass.order h
  rw [AdjClass.order_mul, AdjClass.order_mul, classK2_order] at ho
  omega

/-- Path graph `P₃` (`0 - 1 - 2`) on `Fin 3`. -/
def adjP3 : AdjMatrix 3 where
  mat := Matrix.of fun i j ↦ if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  isSymm := by ext i j; simp [or_comm]
  diag_zero i := by simp

@[simp]
lemma adjP3_mat (i j : Fin 3) :
    adjP3.mat i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by rfl

/-- `adjP3` is connected (`IsConn`). -/
lemma adjP3_isConn : adjP3.IsConn := by
  rw [SymMat.isConn_iff]
  have h01 : adjP3.supportGraph.Adj 0 1 := (SymMat.supportGraph_adj adjP3 0 1).mpr (by decide)
  have h12 : adjP3.supportGraph.Adj 1 2 := (SymMat.supportGraph_adj adjP3 1 2).mpr (by decide)
  have h0 : ∀ x : Fin 3, adjP3.supportGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact ⟨inferInstance, ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩⟩

lemma adjP3_degree : adjP3.degree = 2 := by
  have h := SymMat.two_mul_degree adjP3
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, adjP3.mat i j) = 4 := by decide
  omega

/-- Isomorphism class `{P₃}` in `AdjClass`. -/
noncomputable def classP3 : AdjClass :=
  AdjClass.ofSymMat adjP3 adjP3_isConn.noIsolated

lemma classP3_def : classP3 = AdjClass.ofSymMat adjP3 adjP3_isConn.noIsolated := by rfl

lemma classP3_isConn : classP3.IsConn :=
  (AdjClass.isConn_ofSymMat adjP3 adjP3_isConn.noIsolated).mpr adjP3_isConn
lemma classP3_degree : classP3.degree = 2 := by simp [classP3, adjP3_degree]
lemma classP3_order : classP3.order = 3 := by simp [classP3]
lemma classP3_ne_one : classP3 ≠ 1 := classP3_isConn.ne_one

lemma classP3_ne_classK2 : classP3 ≠ classK2 := by
  intro h
  have hd := congrArg AdjClass.degree h
  rw [classP3_degree, classK2_degree] at hd
  omega

lemma classP3_ne_classK2_sq : classP3 ≠ classK2 * classK2 := by
  intro h
  have ho := congrArg AdjClass.order h
  rw [classP3_order, AdjClass.order_mul, classK2_order] at ho
  omega

/-- Path graph `P₄` (`0 - 1 - 2 - 3`) on `Fin 4`. -/
def adjP4 : AdjMatrix 4 where
  mat := Matrix.of fun i j ↦ if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0
  isSymm := by ext i j; simp [or_comm]
  diag_zero i := by simp

@[simp]
lemma adjP4_mat (i j : Fin 4) :
    adjP4.mat i j = if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by rfl

/-- `adjP4` is connected (`IsConn`). -/
lemma adjP4_isConn : adjP4.IsConn := by
  rw [SymMat.isConn_iff]
  have h01 : adjP4.supportGraph.Adj 0 1 := (SymMat.supportGraph_adj adjP4 0 1).mpr (by decide)
  have h12 : adjP4.supportGraph.Adj 1 2 := (SymMat.supportGraph_adj adjP4 1 2).mpr (by decide)
  have h23 : adjP4.supportGraph.Adj 2 3 := (SymMat.supportGraph_adj adjP4 2 3).mpr (by decide)
  have h0 : ∀ x : Fin 4, adjP4.supportGraph.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact .rfl
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
  exact ⟨inferInstance, ⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩⟩

lemma adjP4_degree : adjP4.degree = 3 := by
  have h := SymMat.two_mul_degree adjP4
  have hsum : (∑ i : Fin 4, ∑ j : Fin 4, adjP4.mat i j) = 6 := by decide
  omega

/-- Isomorphism class `{P₄}` in `AdjClass`. -/
noncomputable def classP4 : AdjClass :=
  AdjClass.ofSymMat adjP4 adjP4_isConn.noIsolated

lemma classP4_def : classP4 = AdjClass.ofSymMat adjP4 adjP4_isConn.noIsolated := by rfl

lemma classP4_isConn : classP4.IsConn :=
  (AdjClass.isConn_ofSymMat adjP4 adjP4_isConn.noIsolated).mpr adjP4_isConn
lemma classP4_degree : classP4.degree = 3 := by simp [classP4, adjP4_degree]
lemma classP4_order : classP4.order = 4 := by simp [classP4]
lemma classP4_ne_one : classP4 ≠ 1 := classP4_isConn.ne_one

lemma classP4_ne_classK2 : classP4 ≠ classK2 := by
  intro h
  have ho := congrArg AdjClass.order h
  rw [classP4_order, classK2_order] at ho
  omega

lemma classP4_ne_classP3 : classP4 ≠ classP3 := by
  intro h
  have ho := congrArg AdjClass.order h
  rw [classP4_order, classP3_order] at ho
  omega

/-- Complete graph `K₄` on `Fin 4`. -/
def adjK4 : AdjMatrix 4 where
  mat := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  isSymm := by ext i j; simp [eq_comm]
  diag_zero i := by simp

@[simp]
lemma adjK4_mat (i j : Fin 4) : adjK4.mat i j = if i ≠ j then 1 else 0 := by rfl

/-- `adjK4` is connected (`IsConn`). -/
lemma adjK4_isConn : adjK4.IsConn := by
  rw [SymMat.isConn_iff]
  refine ⟨inferInstance, ⟨fun u v ↦ ?_⟩⟩
  by_cases h : u = v
  · subst h; exact .rfl
  · exact ((SymMat.supportGraph_adj adjK4 u v).mpr (by simp [h])).reachable

lemma adjK4_degree : adjK4.degree = 6 := by
  have h := SymMat.two_mul_degree adjK4
  have hsum : (∑ i : Fin 4, ∑ j : Fin 4, adjK4.mat i j) = 12 := by decide
  omega

/-- Complete graph `K₅` on `Fin 5`. -/
def adjK5 : AdjMatrix 5 where
  mat := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  isSymm := by ext i j; simp [eq_comm]
  diag_zero i := by simp

@[simp]
lemma adjK5_mat (i j : Fin 5) : adjK5.mat i j = if i ≠ j then 1 else 0 := by rfl

/-- `adjK5` is connected (`IsConn`). -/
lemma adjK5_isConn : adjK5.IsConn := by
  rw [SymMat.isConn_iff]
  refine ⟨inferInstance, ⟨fun u v ↦ ?_⟩⟩
  by_cases h : u = v
  · subst h; exact .rfl
  · exact ((SymMat.supportGraph_adj adjK5 u v).mpr (by simp [h])).reachable

/-! ### 1. Proposition 2.1 (`main.tex`:286–292): diagonal entry `1 ≠ 0` when `i = j` -/

/-- Literal generator matrix `M(i, j)` of Proposition 2.1 (`main.tex` lines 286–292), defined
for `i ≤ j` by `m_{kl} = m_{lk} = δ_{ik} δ_{jl}` for `k ≤ l`. -/
def prop21LitGen (m : ℕ) (i j : Fin m) : Matrix (Fin m) (Fin m) ℕ :=
  Matrix.of fun k l ↦
    if k ≤ l then (if i = k ∧ j = l then 1 else 0)
    else (if i = l ∧ j = k then 1 else 0)

lemma prop21LitGen_isSymm (m : ℕ) (i j : Fin m) : (prop21LitGen m i j).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, prop21LitGen, Matrix.of_apply]
  rcases lt_trichotomy k l with hkl | rfl | hlk
  · have hnlk : ¬ (l ≤ k) := not_le_of_gt hkl
    simp [hkl.le, hnlk]
  · simp
  · have hnkl : ¬ (k ≤ l) := not_le_of_gt hlk
    simp [hlk.le, hnkl]

lemma prop21LitGen_spec {m : ℕ} (i j k l : Fin m) (hkl : k ≤ l) :
    prop21LitGen m i j k l = (if i = k ∧ j = l then 1 else 0) ∧
    prop21LitGen m i j l k = (if i = k ∧ j = l then 1 else 0) := by
  simp only [prop21LitGen, Matrix.of_apply, hkl, ↓reduceIte, true_and]
  by_cases hlk : l ≤ k
  · have heq : k = l := le_antisymm hkl hlk
    subst heq; simp
  · simp [hlk]

/-- Erratum 1 (Proposition 2.1, `main.tex`:286–292): permitting `i ≤ j` includes `i = j`, where
the literal generator matrix is symmetric and satisfies `m_{kl} = m_{lk} = δ_{ik} δ_{jl}`
(`k ≤ l`), yet has diagonal entry `(i, i)` equal to `1 ≠ 0` and therefore does not belong to
`AdjMatrix m`. -/
theorem erratum_prop_2_1_diag_nonzero {m : ℕ} (hm : 1 ≤ m) :
    let i : Fin m := ⟨0, hm⟩
    i ≤ i ∧ (prop21LitGen m i i).IsSymm ∧
      (∀ k l : Fin m, k ≤ l →
        prop21LitGen m i i k l = (if i = k ∧ i = l then 1 else 0) ∧
        prop21LitGen m i i l k = (if i = k ∧ i = l then 1 else 0)) ∧
      prop21LitGen m i i i i = 1 ∧
      ¬ ∃ M : AdjMatrix m, M.mat = prop21LitGen m i i := by
  intro i
  refine ⟨le_rfl, prop21LitGen_isSymm m i i, fun k l hkl ↦ prop21LitGen_spec i i k l hkl,
    by simp [prop21LitGen], ?_⟩
  rintro ⟨M, hM⟩
  have hdiag := M.diag_zero i
  rw [hM] at hdiag
  simp [prop21LitGen] at hdiag

/-- Concrete `2 × 2` specialization of Erratum 1 (`main.tex`:286–292). -/
theorem erratum_prop_2_1_fin_two :
    let i : Fin 2 := 0
    i ≤ i ∧ (prop21LitGen 2 i i).IsSymm ∧ prop21LitGen 2 i i i i = 1 ∧
      ¬ ∃ M : AdjMatrix 2, M.mat = prop21LitGen 2 i i :=
  let h := erratum_prop_2_1_diag_nonzero (m := 2) (by omega)
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### 2. Definition 2.2 & Equation (2.2) (`main.tex`:394–397, 539–558): isolated vertices -/

/-- Literal representative carrier of Equation (2.2) (`main.tex`:394–397) allowing isolated
vertices: all nonzero `m × m` adjacency matrices with `m ≥ 2`. -/
abbrev NaiveNonzeroAdj : Type :=
  {p : Σ m : ℕ, AdjMatrix m // 2 ≤ p.1 ∧ p.2 ≠ 0}

/-- Permutation-isomorphism equivalence relation on `NaiveNonzeroAdj`. -/
def naiveAdjSetoid : Setoid NaiveNonzeroAdj where
  r p q := Nonempty (MatrixIso p.1.2 q.1.2)
  iseqv :=
    { refl := fun p ↦ ⟨MatrixIso.refl p.1.2⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Naive orbit space `(⋃_{m ≥ 2} (M_adj(m, ℕ) / ~)) \ {0}` from Eq. (2.2) without
excluding isolated vertices. -/
abbrev NaiveAdjOrbit : Type :=
  Quotient naiveAdjSetoid

/-- Edge degree on `NaiveAdjOrbit`. -/
def NaiveAdjOrbit.degree : NaiveAdjOrbit → ℕ :=
  Quotient.lift (fun p ↦ p.1.2.degree) fun _ _ ⟨e⟩ ↦ e.degree_eq

private def k2Pad (r : ℕ) : NaiveNonzeroAdj :=
  ⟨⟨2 + r, adjK2.directSum (0 : AdjMatrix r)⟩, by simp, fun h ↦ by
    have h01 := congrArg (fun M : AdjMatrix (2 + r) ↦
      M.mat (Fin.castAdd r 0) (Fin.castAdd r 1)) h
    simp at h01⟩

private lemma k2Pad_degree (r : ℕ) : (k2Pad r).1.2.degree = 1 := by
  change (adjK2.directSum (0 : AdjMatrix r)).degree = 1
  rw [SymMat.degree_directSum, adjK2_degree, SymMat.degree_zero, add_zero]

/-- Erratum 2a (Equation (2.2) vs `main.tex`:3139): without excluding isolated vertices, the
degree-`1` slice of `NaiveAdjOrbit` is infinite (inhabited by the pairwise non-isomorphic orbits
`{K₂ ⊕ 0_r}` for `r : ℕ`), contradicting finite-dimensionality of `ℋ_{adj, 1}`. -/
theorem erratum_eq_2_2_infinite_degree_one :
    Infinite {x : NaiveAdjOrbit // x.degree = 1} := by
  refine Infinite.of_injective
    (fun r : ℕ ↦ (⟨Quotient.mk naiveAdjSetoid (k2Pad r), k2Pad_degree r⟩ :
      {x : NaiveAdjOrbit // x.degree = 1}))
    fun r₁ r₂ h ↦ ?_
  have hq : Quotient.mk naiveAdjSetoid (k2Pad r₁) = Quotient.mk naiveAdjSetoid (k2Pad r₂) :=
    congrArg Subtype.val h
  obtain ⟨e⟩ := Quotient.exact hq
  have hcard : 2 + r₁ = 2 + r₂ :=
    (Fintype.card_fin (2 + r₁)).symm.trans
      ((Fintype.card_congr e.toEquiv).trans (Fintype.card_fin (2 + r₂)))
  omega

/-- Literal Definition 2.2 connectedness (`main.tex`:539–558, plus Remark 2.2 for `m = 0`),
defined transparently here so counterexamples on isolated-vertex matrices evaluate directly. -/
def def22LitConnected {m : ℕ} (M : AdjMatrix m) : Prop :=
  if 4 ≤ m then
    ¬ ∃ (k : ℕ) (_ : 2 ≤ k) (_ : 2 ≤ m - k) (M₁ : AdjMatrix k) (M₂ : AdjMatrix (m - k)),
        M₁ ≠ 0 ∧ M₂ ≠ 0 ∧ Nonempty (MatrixIso M (M₁.directSum M₂))
  else if 2 ≤ m then
    M.NoIsolated
  else
    m = 0

private lemma directSum_zero_mat_natAdd {m r : ℕ} (M : AdjMatrix m)
    (i : Fin r) (j : Fin (m + r)) :
    (M.directSum (0 : AdjMatrix r)).mat (Fin.natAdd m i) j = 0 := by
  induction j using Fin.addCases with
  | left k => simp
  | right k => simp

private lemma adjMatrix_one_eq_zero (M : AdjMatrix 1) : M = 0 := by
  ext i j
  have hi : i = 0 := Fin.eq_zero i
  have hj : j = 0 := Fin.eq_zero j
  subst hi hj
  exact M.diag_zero 0

/-- Erratum 2b (`K₂ ⊕ 0₁` on `3` vertices): `M = adjK2.directSum (0 : AdjMatrix 1)` is nonzero
and has a zero row (`¬ def22LitConnected M`), yet admits no `Finpartition` of `Fin 3` into
`k ≥ 2` nontrivial Def-2.2-connected nonzero blocks (since any `≥ 2`-part partition of `3`
vertices has a block of size `1`), violating Corollary 2.1 (`main.tex`:600–607). -/
theorem erratum_def_2_2_k2_zero1 :
    let M : AdjMatrix 3 := adjK2.directSum (0 : AdjMatrix 1)
    M ≠ 0 ∧ ¬ def22LitConnected M ∧ ¬ M.IsConn ∧
      ¬ ∃ P : Finpartition (Finset.univ : Finset (Fin 3)),
          2 ≤ P.parts.card ∧
          ∀ B ∈ P.parts, ∃ (k : ℕ) (M_B : AdjMatrix k),
            Nonempty (MatrixIso (M.submat B) M_B) ∧ def22LitConnected M_B ∧ M_B ≠ 0 := by
  intro M
  refine ⟨fun h ↦ by
      have h01 := congrArg (fun N : AdjMatrix 3 ↦ N.mat 0 1) h
      have hval : M.mat 0 1 = 1 := by decide
      rw [h01] at hval; simp at hval,
    fun hdef ↦ ?_, fun hconn ↦ ?_, ?_⟩
  · have hno : M.NoIsolated := by
      rw [def22LitConnected] at hdef
      simpa using hdef
    obtain ⟨j, hj⟩ := (SymMat.noIsolated_iff M).mp hno (Fin.natAdd 2 (0 : Fin 1))
    dsimp only [M] at hj
    rw [directSum_zero_mat_natAdd] at hj
    simp at hj
  · obtain ⟨j, hj⟩ := (SymMat.noIsolated_iff M).mp hconn.noIsolated (Fin.natAdd 2 (0 : Fin 1))
    dsimp only [M] at hj
    rw [directSum_zero_mat_natAdd] at hj
    simp at hj
  · rintro ⟨P, hcard, hblocks⟩
    have hsum : ∑ B ∈ P.parts, B.card = 3 := by
      simpa using P.sum_card_parts
    have hsmall : ∃ B ∈ P.parts, B.card ≤ 1 := by
      by_contra hall
      push Not at hall
      have hle : 2 * P.parts.card ≤ ∑ B ∈ P.parts, B.card := by
        calc 2 * P.parts.card = ∑ _B ∈ P.parts, 2 := by simp [Nat.mul_comm]
          _ ≤ ∑ B ∈ P.parts, B.card := Finset.sum_le_sum fun B hB ↦ hall B hB
      omega
    obtain ⟨B, hBP, hBcard⟩ := hsmall
    obtain ⟨k, M_B, ⟨e⟩, _, hne⟩ := hblocks B hBP
    have hk : k ≤ 1 := by
      have hc := e.card_eq
      simp only [Fintype.card_coe, Fintype.card_fin] at hc
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · apply hne; ext i; exact Fin.elim0 i
    · exact hne (adjMatrix_one_eq_zero M_B)

/-- Erratum 2c (`K₂ ⊕ 0₂` on `4` vertices): `M = adjK2.directSum (0 : AdjMatrix 2)` is nonzero
and literally satisfies Definition 2.2 connectivity (`def22LitConnected M`, since no split into
`k ≥ 2`, `4 - k ≥ 2` has both summands nonzero), yet its support graph is disconnected
(`¬ M.IsConn`), contradicting Remark 2.2(1) (`main.tex`:570–572). -/
theorem erratum_def_2_2_k2_zero2 :
    let M : AdjMatrix 4 := adjK2.directSum (0 : AdjMatrix 2)
    M ≠ 0 ∧ def22LitConnected M ∧ ¬ M.IsConn := by
  intro M
  refine ⟨fun h ↦ by
      have h01 := congrArg (fun N : AdjMatrix 4 ↦ N.mat 0 1) h
      have hval : M.mat 0 1 = 1 := by decide
      rw [h01] at hval; simp at hval,
    ?_, fun hconn ↦ ?_⟩
  · rw [def22LitConnected]
    simp only [show 4 ≤ 4 by omega, ↓reduceIte]
    rintro ⟨k, hk1, hk2, M₁, M₂, hM₁, hM₂, ⟨e⟩⟩
    have hdeg : M.degree = (M₁.directSum M₂).degree := e.degree_eq
    have hdegM : M.degree = 1 := by
      dsimp only [M]
      rw [SymMat.degree_directSum, adjK2_degree, SymMat.degree_zero, add_zero]
    rw [hdegM, SymMat.degree_directSum] at hdeg
    have hzero : M₁.degree = 0 ∨ M₂.degree = 0 := by omega
    rcases hzero with h1 | h2
    · exact hM₁ ((SymMat.degree_eq_zero_iff M₁).mp h1)
    · exact hM₂ ((SymMat.degree_eq_zero_iff M₂).mp h2)
  · obtain ⟨j, hj⟩ := (SymMat.noIsolated_iff M).mp hconn.noIsolated (Fin.natAdd 2 (0 : Fin 2))
    dsimp only [M] at hj
    rw [directSum_zero_mat_natAdd] at hj
    simp at hj

end Papers.arxiv_2309_05009
