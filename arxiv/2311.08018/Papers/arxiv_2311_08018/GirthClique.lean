module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The unitary Cayley graph of
   a semiring", arXiv:2311.08018v1, https://arxiv.org/abs/2311.08018v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.AntiringMatrix
public import PaperLib.Combinatorics.SimpleGraph.UnitaryCayley

/-!
# Girth and Clique Number of Unitary Cayley Graphs of Matrix Semirings

This module formalizes the girth classification, Boolean matrix girth dichotomy, and clique-number
comparison and invariance theorems for unitary Cayley graphs of matrix semirings from Section 3
(lines 315–396) of David Dolžan, *The unitary Cayley graph of a semiring*
(`arXiv:2311.08018v1`):

1. **Subsingleton disproof of unrepaired girth bound (`ZMod 1`)**: when `S = ZMod 1` is trivial,
   `ZMod 1` satisfies `CommSemiring`, `NoZeroDivisors`, `IsCancelAdd`, `IsZeroSumFree`, and has no
   units `u, v` with `u + v` a unit distinct from `u` and `v`, yet
   `unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1)) = ⊥` has `egirth = ⊤` (`¬ egirth ≤ 4`,
   `egirth ≠ 4`) and `girth = 0 ≠ 4` for every `k`.
2. **Sharp repaired girth classification**: for every nontrivial semiring `S` and `2 ≤ k`,
   `(unitaryCayley (Matrix (Fin k) (Fin k) S)).egirth ≤ 4` via the universal `4`-cycle
   `P ~ 0 ~ 1 ~ 1 + P ~ P` for a transposition matrix `P`. Moreover, if `S` has units `u, v` whose
   sum `u + v` is a unit distinct from `u` and `v` (`Nontrivial S` automatic), then `egirth = 3`
   (`girth = 3`); otherwise, if `S` is a nontrivial entire additively cancellative zero-sum-free
   semiring, then `egirth = 4` (`girth = 4`).
3. **Boolean semifield matrix girth dichotomy**: explicit `3 × 3` matrices `Matrix.boolGirthThreeA`
   and `Matrix.boolGirthThreeU` over `BoolSemifield` exhibiting the `3`-cycle
   `A ~ A + 1 ~ A + U ~ A`, generalization to `egirth = 3` (`girth = 3`) for all `3 ≤ k`, and
   exact verification that `unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)` has `egirth = 4`
   (`girth = 4`).
4. **Clique number monotonicity, invariance, and strict-inequality witness**: for `2 ≤ k`,
   `(unitaryCayley S).ecliqueNum ≤ (unitaryCayley (Matrix (Fin k) (Fin k) S)).ecliqueNum`, with
   exact equality of both `ecliqueNum` and `cliqueNum` whenever `S` is an entire additively
   cancellative zero-sum-free semiring (without assuming commutativity, finiteness, or
   nontriviality), contrasted with `BoolSemifield` where `3 ≤ k` gives `3 ≤ ecliqueNum` while
   `(unitaryCayley BoolSemifield).ecliqueNum = 2`, and joint intended-domain witnesses on `ℕ`
   (`egirth = 4`, `ecliqueNum = 2`) and `ℚ≥0` (`egirth = 3`, `ecliqueNum = ⊤`).

## Main declarations

* `SimpleGraph.egirth_unitaryCayley_matrix_zmod_one`,
  `SimpleGraph.girth_unitaryCayley_matrix_zmod_one`,
  `SimpleGraph.not_egirth_unitaryCayley_matrix_zmod_one_le_four`
* `SimpleGraph.egirth_unitaryCayley_matrix_le_four`,
  `SimpleGraph.girth_unitaryCayley_matrix_le_four`,
  `SimpleGraph.egirth_unitaryCayley_matrix_eq_three_of_exists_units_add`,
  `SimpleGraph.girth_unitaryCayley_matrix_eq_three_of_exists_units_add`,
  `SimpleGraph.egirth_unitaryCayley_matrix_eq_four_of_isCancelAdd`,
  `SimpleGraph.girth_unitaryCayley_matrix_eq_four_of_isCancelAdd`
* `Matrix.boolGirthThreeA`, `Matrix.boolGirthThreeU`,
  `SimpleGraph.is3Clique_boolGirthThree`, `SimpleGraph.exists_cycle_boolGirthThree`,
  `SimpleGraph.egirth_unitaryCayley_matrix_boolSemifield_eq_three`,
  `SimpleGraph.girth_unitaryCayley_matrix_boolSemifield_eq_three`,
  `SimpleGraph.egirth_unitaryCayley_matrix_fin_two_boolSemifield`,
  `SimpleGraph.girth_unitaryCayley_matrix_fin_two_boolSemifield`
* `SimpleGraph.ecliqueNum_unitaryCayley_le_matrix_fin`,
  `SimpleGraph.ecliqueNum_unitaryCayley_matrix_eq`,
  `SimpleGraph.cliqueNum_unitaryCayley_matrix_eq`,
  `SimpleGraph.three_le_ecliqueNum_unitaryCayley_matrix_boolSemifield`,
  `SimpleGraph.three_le_cliqueNum_unitaryCayley_matrix_boolSemifield`
* `SimpleGraph.egirth_and_ecliqueNum_unitaryCayley_matrix_nat`,
  `SimpleGraph.ecliqueNum_unitaryCayley_nnrat`,
  `SimpleGraph.egirth_and_ecliqueNum_unitaryCayley_matrix_nnrat`

## Source correspondence

* `arXiv:2311.08018v1`:
  * Theorem 3.9 (lines 319–334):
    `SimpleGraph.egirth_unitaryCayley_matrix_zmod_one`,
    `SimpleGraph.not_egirth_unitaryCayley_matrix_zmod_one_le_four`,
    `SimpleGraph.egirth_unitaryCayley_matrix_le_four`,
    `SimpleGraph.girth_unitaryCayley_matrix_le_four`,
    `SimpleGraph.egirth_unitaryCayley_matrix_eq_three_of_exists_units_add`,
    `SimpleGraph.girth_unitaryCayley_matrix_eq_three_of_exists_units_add`,
    `SimpleGraph.egirth_unitaryCayley_matrix_eq_four_of_isCancelAdd`,
    `SimpleGraph.girth_unitaryCayley_matrix_eq_four_of_isCancelAdd`.
  * Example 3.10 (lines 341–357):
    `Matrix.boolGirthThreeA`, `Matrix.boolGirthThreeA_def`,
    `Matrix.boolGirthThreeU`, `Matrix.boolGirthThreeU_def`,
    `Matrix.isUnit_boolGirthThreeU`, `Matrix.boolGirthThreeA_add_one_add_U`,
    `SimpleGraph.is3Clique_boolGirthThree`, `SimpleGraph.exists_cycle_boolGirthThree`,
    `SimpleGraph.egirth_unitaryCayley_matrix_boolSemifield_eq_three`,
    `SimpleGraph.girth_unitaryCayley_matrix_boolSemifield_eq_three`,
    `SimpleGraph.egirth_unitaryCayley_matrix_fin_two_boolSemifield`,
    `SimpleGraph.girth_unitaryCayley_matrix_fin_two_boolSemifield`.
  * Theorem 3.11 (lines 366–387):
    `SimpleGraph.ecliqueNum_unitaryCayley_le_matrix_fin`,
    `SimpleGraph.ecliqueNum_unitaryCayley_matrix_eq`,
    `SimpleGraph.cliqueNum_unitaryCayley_matrix_eq`.
  * Remark 3.12 (lines 391–393):
    `SimpleGraph.three_le_ecliqueNum_unitaryCayley_matrix_boolSemifield`,
    `SimpleGraph.three_le_cliqueNum_unitaryCayley_matrix_boolSemifield`,
    `SimpleGraph.ecliqueNum_unitaryCayley_boolSemifield_lt_matrix`.

## Formalization notes

* **Note #3 — Missing nontriviality hypothesis in Theorem 3.9 (lines 319–334)**:
  Theorem 3.9 states that for every semiring $S$ and $k \ge 2$,
  $\mathrm{girth}(\Gamma(M_k(S))) \le 4$, and in case (2) that
  $\mathrm{girth}(\Gamma(M_k(S))) = 4$ whenever $S$ is an entire additively cancellative antiring
  without units $u, v \in S^*$ satisfying $u + v \in S^* \setminus \{u, v\}$. On the trivial
  semiring $S = \mathbb{Z}/1\mathbb{Z}$ (`ZMod 1`, where $0 = 1$), all hypotheses of Theorem 3.9 and
  case (2) hold, yet every permutation matrix $P \in M_k(S)$ equals $I = 0$, so $M_k(S)$ has a
  single vertex, $\Gamma(M_k(S))$ is edgeless, and its extended girth is $\infty$ (`⊤`,
  `girth = 0`), refuting $\mathrm{girth}(\Gamma(M_k(S))) \le 4$ and
  $\mathrm{girth}(\Gamma(M_k(S))) = 4$
  (`SimpleGraph.egirth_unitaryCayley_matrix_zmod_one`,
  `SimpleGraph.not_egirth_unitaryCayley_matrix_zmod_one_le_four`). Adding `[Nontrivial S]` repairs
  the upper bound and case (2) sharply (`SimpleGraph.egirth_unitaryCayley_matrix_le_four`,
  `SimpleGraph.egirth_unitaryCayley_matrix_eq_four_of_isCancelAdd`), while case (1) needs no extra
  hypothesis because $u + v \ne u$ already forces $S$ to be nontrivial
  (`SimpleGraph.egirth_unitaryCayley_matrix_eq_three_of_exists_units_add`).
-/

@[expose] public section

namespace Papers.arxiv_2311_08018

open scoped NNRat

/-! ### Explicit `3 × 3` Boolean Matrix Girth-`3` Witnesses -/

namespace Matrix

/-- The `3 × 3` matrix `![![0, 1, 1], ![1, 1, 0], ![1, 1, 1]]` over `BoolSemifield` whose
translates `A`, `A + 1`, and `A + U` form a `3`-cycle in the unitary Cayley graph of
`Matrix (Fin 3) (Fin 3) BoolSemifield`. -/
def boolGirthThreeA : Matrix (Fin 3) (Fin 3) BoolSemifield :=
  Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 1, 1]]

/-- Definitional expansion of `Matrix.boolGirthThreeA`. -/
theorem boolGirthThreeA_def :
    boolGirthThreeA = Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 1, 1]] := rfl

/-- The `3 × 3` permutation matrix `(Equiv.swap 1 2).permMatrix BoolSemifield` swapping indices
`1` and `2` over `BoolSemifield`. -/
def boolGirthThreeU : Matrix (Fin 3) (Fin 3) BoolSemifield :=
  (Equiv.swap 1 2).permMatrix BoolSemifield

/-- Definitional expansion of `Matrix.boolGirthThreeU`. -/
theorem boolGirthThreeU_def :
    boolGirthThreeU = (Equiv.swap 1 2).permMatrix BoolSemifield := rfl

/-- `Matrix.boolGirthThreeU` is a unit in `Matrix (Fin 3) (Fin 3) BoolSemifield`. -/
@[simp]
theorem isUnit_boolGirthThreeU : IsUnit boolGirthThreeU := by
  have hmon :
      Matrix.diagonal (fun _ : Fin 3 ↦ ((1 : BoolSemifieldˣ) : BoolSemifield)) *
        (Equiv.swap (1 : Fin 3) 2).permMatrix BoolSemifield = boolGirthThreeU := by
    simp [boolGirthThreeU_def]
  exact hmon ▸ Matrix.isUnit_diagonal_mul_permMatrix (fun _ ↦ 1) (Equiv.swap 1 2)

/-- Over `BoolSemifield`, `(boolGirthThreeA + 1) + boolGirthThreeU` collapses to
`boolGirthThreeA + boolGirthThreeU`. -/
@[simp, grind =]
theorem boolGirthThreeA_add_one_add_U :
    (boolGirthThreeA + 1) + boolGirthThreeU = boolGirthThreeA + boolGirthThreeU := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end Matrix

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### Cycle and Monomial Matrix Helper Lemmas -/

section Helpers

private lemma egirth_eq_three_of_triangle {α : Type*} {G : SimpleGraph α}
    {a b c : α} (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
    G.egirth = 3 := by
  classical
  have hcl : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩
  obtain ⟨u, w, hw, hlen⟩ := is3Clique_iff_exists_cycle_length_three.mp ⟨{a, b, c}, hcl⟩
  have hle : G.egirth ≤ 3 := by simpa [hlen] using hw.egirth_le_length
  exact le_antisymm hle three_le_egirth

private lemma four_le_egirth_of_forall_not_triangle {α : Type*} {G : SimpleGraph α}
    (htri : ∀ a b c : α, G.Adj a b → G.Adj a c → ¬ G.Adj b c) :
    4 ≤ G.egirth := by
  rw [le_egirth]
  intro u w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  by_cases hlen : w.length = 3
  · classical
    obtain ⟨s, hs⟩ := is3Clique_iff_exists_cycle_length_three.mpr ⟨u, w, hw, hlen⟩
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    exact absurd hbc (htri a b c hab hac)
  · exact_mod_cast (by omega : 4 ≤ w.length)

private lemma egirth_le_four_of_four_cycle {α : Type*} {G : SimpleGraph α}
    {v₀ v₁ v₂ v₃ : α} (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂)
    (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀) (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃) :
    G.egirth ≤ 4 := by
  let p : G.Walk v₁ v₀ := .cons h12 (.cons h23 (.cons h30 .nil))
  let w : G.Walk v₀ v₀ := .cons h01 p
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, h12.ne, h13, h01.ne.symm, h23.ne, h02.symm, h30.ne]
  have hedge : s(v₀, v₁) ∉ p.edges := by
    simp [p, h01.ne, h02, h13, h30.ne.symm]
  have hcyc : w.IsCycle := (Walk.cons_isCycle_iff p h01).mpr ⟨hp, hedge⟩
  simpa [w, p] using hcyc.egirth_le_length

private lemma matrix_add_left_cancel {m n S : Type*} [Add S] [IsLeftCancelAdd S]
    {A B C : Matrix m n S} (h : A + B = A + C) : B = C :=
  Matrix.ext fun i j ↦ add_left_cancel (congr_fun₂ h i j)

private lemma matrix_nontrivial (n S : Type*) [Nonempty n]
    [Semiring S] [Nontrivial S] : Nontrivial (Matrix n n S) := by
  classical
  let i₀ : n := Classical.arbitrary n
  refine ⟨⟨0, 1, fun hEq ↦ zero_ne_one (α := S) ?_⟩⟩
  simpa using congr_fun₂ hEq i₀ i₀

private lemma perm_eq_left_of_monomial_add_eq {n S : Type*} [Fintype n] [DecidableEq n]
    [Semiring S] [Nontrivial S] [IsZeroSumFree S]
    {d₁ d₂ d₃ : n → Sˣ} {σ₁ σ₂ σ₃ : Equiv.Perm n}
    (h : Matrix.diagonal (fun i ↦ (d₁ i : S)) * σ₁.permMatrix S +
         Matrix.diagonal (fun i ↦ (d₂ i : S)) * σ₂.permMatrix S =
         Matrix.diagonal (fun i ↦ (d₃ i : S)) * σ₃.permMatrix S) :
    σ₁ = σ₃ := by
  ext i
  have hentry := congr_fun₂ h i (σ₁ i)
  simp only [Matrix.add_apply, Matrix.diagonal_mul_permMatrix_apply, ↓reduceIte] at hentry
  by_contra hne
  simp [Ne.symm hne] at hentry

private lemma perm_eq_of_monomial_add_eq {n S : Type*} [Fintype n] [DecidableEq n]
    [Semiring S] [Nontrivial S] [IsZeroSumFree S]
    {d₁ d₂ d₃ : n → Sˣ} {σ₁ σ₂ σ₃ : Equiv.Perm n}
    (h : Matrix.diagonal (fun i ↦ (d₁ i : S)) * σ₁.permMatrix S +
         Matrix.diagonal (fun i ↦ (d₂ i : S)) * σ₂.permMatrix S =
         Matrix.diagonal (fun i ↦ (d₃ i : S)) * σ₃.permMatrix S) :
    σ₁ = σ₃ ∧ σ₂ = σ₃ ∧ ∀ i : n, (d₁ i : S) + (d₂ i : S) = (d₃ i : S) := by
  have hσ₁ : σ₁ = σ₃ := perm_eq_left_of_monomial_add_eq h
  have hσ₂ : σ₂ = σ₃ := perm_eq_left_of_monomial_add_eq ((add_comm _ _).trans h)
  refine ⟨hσ₁, hσ₂, fun i ↦ ?_⟩
  have hentry := congr_fun₂ h i (σ₃ i)
  simpa [hσ₁, hσ₂, Matrix.diagonal_mul_permMatrix_apply] using hentry

end Helpers

/-! ### 1. Subsingleton Counterexample on `ZMod 1` (Erratum Disproof) -/

section SubsingletonErratum

/-- Over the trivial semiring `ZMod 1`, `unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))` is
edgeless and hence has extended girth `⊤` for every `k : ℕ`. -/
theorem egirth_unitaryCayley_matrix_zmod_one {k : ℕ} :
    (unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))).egirth = ⊤ := by
  simp

/-- Over `ZMod 1`, `unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))` has `ℕ`-valued girth `0`
for every `k : ℕ`. -/
theorem girth_unitaryCayley_matrix_zmod_one {k : ℕ} :
    (unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))).girth = 0 := by
  simp

/-- Complete counterexample on `ZMod 1`: `ZMod 1` is an entire, additively cancellative,
zero-sum-free commutative semiring with no units `u, v` whose sum is a unit distinct from `u` and
`v`, yet for every `k : ℕ`, `unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))` fails `egirth ≤ 4`,
`egirth = 4`, and `girth = 4`. -/
theorem not_egirth_unitaryCayley_matrix_zmod_one_le_four :
    NoZeroDivisors (ZMod 1) ∧ IsCancelAdd (ZMod 1) ∧ IsZeroSumFree (ZMod 1) ∧
      (¬ ∃ u v : (ZMod 1)ˣ,
        IsUnit ((u : ZMod 1) + v) ∧ (u : ZMod 1) + v ≠ u ∧ (u : ZMod 1) + v ≠ v) ∧
      ∀ k : ℕ, ¬ (unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))).egirth ≤ 4 ∧
        (unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))).egirth ≠ 4 ∧
        (unitaryCayley (Matrix (Fin k) (Fin k) (ZMod 1))).girth ≠ 4 := by
  have hzsf : IsZeroSumFree (ZMod 1) :=
    (isZeroSumFree_iff (ZMod 1)).mpr fun _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine ⟨inferInstance, inferInstance, hzsf, ?_, fun k ↦ ?_⟩
  · rintro ⟨u, v, -, hne, -⟩
    exact hne (Subsingleton.elim _ _)
  · rw [egirth_unitaryCayley_matrix_zmod_one, girth_unitaryCayley_matrix_zmod_one]
    exact ⟨by simp, by simp, by decide⟩

end SubsingletonErratum

/-! ### 2. Sharp Girth Classification for Matrix Semirings -/

section MatrixGirth

/-- Over any nontrivial semiring `S` and `2 ≤ k`, the unitary Cayley graph of
`Matrix (Fin k) (Fin k) S` has extended girth at most `4`, witnessed by the `4`-cycle
`P ~ 0 ~ 1 ~ 1 + P ~ P` where `P` is the permutation matrix of `Equiv.swap 0 1`. -/
theorem egirth_unitaryCayley_matrix_le_four {S : Type*} [Semiring S] [Nontrivial S] {k : ℕ}
    (hk : 2 ≤ k) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).egirth ≤ 4 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let σ : Equiv.Perm (Fin k) := Equiv.swap i₀ i₁
  let P : Matrix (Fin k) (Fin k) S := σ.permMatrix S
  have hP_diag : P = Matrix.diagonal (fun _ : Fin k ↦ (1 : S)) * σ.permMatrix S := by
    simp [P]
  have hP_unit : IsUnit P := by
    have hmon :
        Matrix.diagonal (fun _ : Fin k ↦ ((1 : Sˣ) : S)) * σ.permMatrix S = P := by
      simp [P]
    exact hmon ▸ Matrix.isUnit_diagonal_mul_permMatrix (fun _ ↦ 1) σ
  have hP00 : P i₀ i₀ = 0 := by
    rw [hP_diag, Matrix.diagonal_mul_permMatrix_apply]
    simp [σ, hi01.symm]
  have hP01 : P i₀ i₁ = 1 := by
    rw [hP_diag, Matrix.diagonal_mul_permMatrix_apply]
    simp [σ]
  have hP_ne_zero : P ≠ 0 := fun h ↦
    one_ne_zero (hP01.symm.trans (congr_fun₂ h i₀ i₁))
  have hP_ne_one : P ≠ 1 := fun h ↦ by
    have heq := hP00.symm.trans (congr_fun₂ h i₀ i₀)
    simp only [Matrix.one_apply_eq] at heq
    exact zero_ne_one heq
  have h0_ne_one : (0 : Matrix (Fin k) (Fin k) S) ≠ 1 := fun h ↦ by
    have heq := congr_fun₂ h i₀ i₀
    simp only [Matrix.zero_apply, Matrix.one_apply_eq] at heq
    exact zero_ne_one heq
  have h1_ne_one_add_P : (1 : Matrix (Fin k) (Fin k) S) ≠ 1 + P := fun h ↦ by
    have heq := congr_fun₂ h i₀ i₁
    simp only [Matrix.add_apply, Matrix.one_apply_ne hi01, zero_add, hP01] at heq
    exact zero_ne_one heq
  have hone_add_P_ne_P : (1 : Matrix (Fin k) (Fin k) S) + P ≠ P := fun h ↦ by
    have heq := congr_fun₂ h i₀ i₀
    simp only [Matrix.add_apply, Matrix.one_apply_eq, hP00, add_zero] at heq
    exact one_ne_zero heq
  have h0_ne_one_add_P : (0 : Matrix (Fin k) (Fin k) S) ≠ 1 + P := fun h ↦ by
    have heq := congr_fun₂ h i₀ i₀
    simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.one_apply_eq, hP00, add_zero] at heq
    exact zero_ne_one heq
  have hadj01 : (unitaryCayley (Matrix (Fin k) (Fin k) S)).Adj P 0 :=
    unitaryCayley_adj.mpr ⟨hP_ne_zero, P, hP_unit, Or.inr (zero_add P)⟩
  have hadj12 : (unitaryCayley (Matrix (Fin k) (Fin k) S)).Adj 0 1 :=
    unitaryCayley_adj.mpr ⟨h0_ne_one, 1, isUnit_one, Or.inl (zero_add 1)⟩
  have hadj23 : (unitaryCayley (Matrix (Fin k) (Fin k) S)).Adj 1 (1 + P) :=
    unitaryCayley_adj.mpr ⟨h1_ne_one_add_P, P, hP_unit, Or.inl rfl⟩
  have hadj30 : (unitaryCayley (Matrix (Fin k) (Fin k) S)).Adj (1 + P) P :=
    unitaryCayley_adj.mpr ⟨hone_add_P_ne_P, 1, isUnit_one, Or.inr (add_comm P 1)⟩
  exact egirth_le_four_of_four_cycle hadj01 hadj12 hadj23 hadj30 hP_ne_one h0_ne_one_add_P

/-- Over any nontrivial semiring `S` and `2 ≤ k`, the `ℕ`-valued girth of
`unitaryCayley (Matrix (Fin k) (Fin k) S)` is at most `4`. -/
theorem girth_unitaryCayley_matrix_le_four {S : Type*} [Semiring S] [Nontrivial S] {k : ℕ}
    (hk : 2 ≤ k) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).girth ≤ 4 := by
  exact_mod_cast natCast_girth_le_egirth.trans (egirth_unitaryCayley_matrix_le_four hk)

/-- If a semiring `S` contains units `u, v : Sˣ` such that `(u : S) + v` is a unit distinct from
both `u` and `v`, then for every `2 ≤ k` the unitary Cayley graph of `Matrix (Fin k) (Fin k) S`
has extended girth `3` (`Nontrivial S` follows automatically from `(u : S) + v ≠ u`). -/
theorem egirth_unitaryCayley_matrix_eq_three_of_exists_units_add {S : Type*} [Semiring S]
    {k : ℕ} (hk : 2 ≤ k)
    (h : ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).egirth = 3 := by
  obtain ⟨u, v, hw, hwu, -⟩ := h
  have hnt : Nontrivial S := ⟨⟨(u : S) + v, u, hwu⟩⟩
  have hne_k : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hadj0u : (unitaryCayley S).Adj 0 (u : S) :=
    unitaryCayley_adj.mpr ⟨(Units.ne_zero u).symm, u, u.isUnit, Or.inl (zero_add _)⟩
  have hadj0w : (unitaryCayley S).Adj 0 ((u : S) + v) :=
    unitaryCayley_adj.mpr ⟨hw.ne_zero.symm, (u : S) + v, hw, Or.inl (zero_add _)⟩
  have hadjuw : (unitaryCayley S).Adj (u : S) ((u : S) + v) :=
    unitaryCayley_adj.mpr ⟨hwu.symm, v, v.isUnit, Or.inl rfl⟩
  have heg_S : (unitaryCayley S).egirth = 3 :=
    egirth_eq_three_of_triangle hadj0u hadj0w hadjuw
  exact le_antisymm
    ((egirth_unitaryCayley_matrix_le (Fin k) S).trans_eq heg_S)
    three_le_egirth

/-- `ℕ`-valued girth counterpart of
`SimpleGraph.egirth_unitaryCayley_matrix_eq_three_of_exists_units_add`. -/
theorem girth_unitaryCayley_matrix_eq_three_of_exists_units_add {S : Type*} [Semiring S]
    {k : ℕ} (hk : 2 ≤ k)
    (h : ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).girth = 3 := by
  simp [girth, egirth_unitaryCayley_matrix_eq_three_of_exists_units_add hk h]

private lemma not_exists_unit_add_eq_unit {n S : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    [Semiring S] [Nontrivial S] [NoZeroDivisors S] [IsCancelAdd S] [IsZeroSumFree S]
    (h : ¬ ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v)
    {U V W : Matrix n n S} (hU : IsUnit U) (hV : IsUnit V) (hW : IsUnit W) :
    U + V ≠ W := by
  intro hsum
  obtain ⟨d₁, σ₁, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
  obtain ⟨d₂, σ₂, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix V).mp hV
  obtain ⟨d₃, σ₃, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix W).mp hW
  obtain ⟨-, -, hdiag⟩ := perm_eq_of_monomial_add_eq hsum
  let i₀ : n := Classical.arbitrary n
  have huv_unit : IsUnit ((d₁ i₀ : S) + d₂ i₀) := (hdiag i₀).symm ▸ (d₃ i₀).isUnit
  have hne_u : (d₁ i₀ : S) + d₂ i₀ ≠ d₁ i₀ := fun heq ↦
    Units.ne_zero (d₂ i₀) (add_left_cancel (heq.trans (add_zero _).symm))
  have hne_v : (d₁ i₀ : S) + d₂ i₀ ≠ d₂ i₀ := fun heq ↦
    Units.ne_zero (d₁ i₀) (add_right_cancel (heq.trans (zero_add _).symm))
  exact h ⟨d₁ i₀, d₂ i₀, huv_unit, hne_u, hne_v⟩

/-- Over a nontrivial entire additively cancellative zero-sum-free semiring `S` with `2 ≤ k`, if
no two units `u, v : Sˣ` have sum `(u : S) + v` a unit distinct from `u` and `v`, then the unitary
Cayley graph of `Matrix (Fin k) (Fin k) S` has extended girth `4`. -/
theorem egirth_unitaryCayley_matrix_eq_four_of_isCancelAdd {S : Type*} [Semiring S]
    [Nontrivial S] [NoZeroDivisors S] [IsCancelAdd S] [IsZeroSumFree S] {k : ℕ} (hk : 2 ≤ k)
    (h : ¬ ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).egirth = 4 := by
  have hne_k : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm (egirth_unitaryCayley_matrix_le_four hk) ?_
  refine four_le_egirth_of_forall_not_triangle fun A B C hAB hAC hBC ↦ ?_
  obtain ⟨-, U, hU, hAB_eq⟩ := unitaryCayley_adj.mp hAB
  obtain ⟨-, W, hW, hAC_eq⟩ := unitaryCayley_adj.mp hAC
  obtain ⟨-, V, hV, hBC_eq⟩ := unitaryCayley_adj.mp hBC
  have hno := fun {X Y Z : Matrix (Fin k) (Fin k) S}
      (hX : IsUnit X) (hY : IsUnit Y) (hZ : IsUnit Z) ↦
    not_exists_unit_add_eq_unit h hX hY hZ
  have hnt_mat : Nontrivial (Matrix (Fin k) (Fin k) S) := matrix_nontrivial (Fin k) S
  rcases hAB_eq with hAB1 | hAB2 <;> rcases hBC_eq with hBC1 | hBC2 <;>
    rcases hAC_eq with hAC1 | hAC2
  · exact hno hU hV hW (matrix_add_left_cancel (A := A)
      (by rw [← add_assoc, hAB1, hBC1, hAC1]))
  · have hzero : (U + V) + W = 0 := matrix_add_left_cancel (A := A)
      (by calc
        A + ((U + V) + W) = ((A + U) + V) + W := by ac_rfl
        _ = A + 0 := by rw [hAB1, hBC1, hAC2, add_zero])
    exact hW.ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_right hzero)
  · exact hno hW hV hU (matrix_add_left_cancel (A := A)
      (by rw [← add_assoc, hAC1, hBC2, hAB1]))
  · exact hno hW hU hV (matrix_add_left_cancel (A := C)
      (by rw [← add_assoc, hAC2, hAB1, hBC2]))
  · exact hno hU hW hV (matrix_add_left_cancel (A := B)
      (by rw [← add_assoc, hAB2, hAC1, hBC1]))
  · exact hno hV hW hU (matrix_add_left_cancel (A := B)
      (by rw [← add_assoc, hBC1, hAC2, hAB2]))
  · have hzero : (V + U) + W = 0 := matrix_add_left_cancel (A := C)
      (by calc
        C + ((V + U) + W) = ((C + V) + U) + W := by ac_rfl
        _ = C + 0 := by rw [hBC2, hAB2, hAC1, add_zero])
    exact hW.ne_zero (IsZeroSumFree.eq_zero_of_add_eq_zero_right hzero)
  · exact hno hV hU hW (matrix_add_left_cancel (A := C)
      (by rw [← add_assoc, hBC2, hAB2, hAC2]))

/-- `ℕ`-valued girth counterpart of
`SimpleGraph.egirth_unitaryCayley_matrix_eq_four_of_isCancelAdd`. -/
theorem girth_unitaryCayley_matrix_eq_four_of_isCancelAdd {S : Type*} [Semiring S]
    [Nontrivial S] [NoZeroDivisors S] [IsCancelAdd S] [IsZeroSumFree S] {k : ℕ} (hk : 2 ≤ k)
    (h : ¬ ∃ u v : Sˣ, IsUnit ((u : S) + v) ∧ (u : S) + v ≠ u ∧ (u : S) + v ≠ v) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).girth = 4 := by
  simp [girth, egirth_unitaryCayley_matrix_eq_four_of_isCancelAdd hk h]

end MatrixGirth

/-! ### 3. Boolean Semifield Matrix Girth Dichotomy (`k ≥ 3` vs `k = 2`) -/

section BoolSemifieldGirth

open Papers.arxiv_2311_08018.Matrix

/-- Over `BoolSemifield`, the explicit `3 × 3` matrices `boolGirthThreeA`,
`boolGirthThreeA + 1`, and `boolGirthThreeA + boolGirthThreeU` satisfy the pairwise adjacencies
`A ~ A + 1 ~ A + U ~ A` in `unitaryCayley (Matrix (Fin 3) (Fin 3) BoolSemifield)`. -/
theorem is3Clique_boolGirthThree :
    (unitaryCayley (Matrix (Fin 3) (Fin 3) BoolSemifield)).Adj
        boolGirthThreeA (boolGirthThreeA + 1) ∧
      (unitaryCayley (Matrix (Fin 3) (Fin 3) BoolSemifield)).Adj
        (boolGirthThreeA + 1) (boolGirthThreeA + boolGirthThreeU) ∧
      (unitaryCayley (Matrix (Fin 3) (Fin 3) BoolSemifield)).Adj
        (boolGirthThreeA + boolGirthThreeU) boolGirthThreeA := by
  have hne1 : boolGirthThreeA ≠ boolGirthThreeA + 1 :=
    fun h ↦ absurd (congr_fun₂ h 0 0) (by decide)
  have hne2 : boolGirthThreeA + 1 ≠ boolGirthThreeA + boolGirthThreeU :=
    fun h ↦ absurd (congr_fun₂ h 1 2) (by decide)
  have hne3 : boolGirthThreeA + boolGirthThreeU ≠ boolGirthThreeA :=
    fun h ↦ absurd (congr_fun₂ h 0 0) (by decide)
  exact ⟨unitaryCayley_adj.mpr ⟨hne1, 1, isUnit_one, Or.inl rfl⟩,
    unitaryCayley_adj.mpr
      ⟨hne2, boolGirthThreeU, isUnit_boolGirthThreeU, Or.inl boolGirthThreeA_add_one_add_U⟩,
    unitaryCayley_adj.mpr ⟨hne3, boolGirthThreeU, isUnit_boolGirthThreeU, Or.inr rfl⟩⟩

/-- The explicit closed walk `A ~ A + 1 ~ A + U ~ A` in
`unitaryCayley (Matrix (Fin 3) (Fin 3) BoolSemifield)` is a `3`-cycle. -/
theorem exists_cycle_boolGirthThree :
    ∃ w : (unitaryCayley (Matrix (Fin 3) (Fin 3) BoolSemifield)).Walk
        boolGirthThreeA boolGirthThreeA,
      w.IsCycle ∧ w.length = 3 := by
  obtain ⟨h1, h2, h3⟩ := is3Clique_boolGirthThree
  let p : (unitaryCayley (Matrix (Fin 3) (Fin 3) BoolSemifield)).Walk
      (boolGirthThreeA + 1) boolGirthThreeA :=
    .cons h2 (.cons h3 .nil)
  refine ⟨.cons h1 p, ?_, rfl⟩
  rw [Walk.cons_isCycle_iff]
  refine ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    simp [p, h2.ne, h1.ne.symm, h3.ne]
  · simp [p, h1.ne, h2.ne, h3.ne.symm]

private lemma exists_three_clique_matrix_boolSemifield {k : ℕ} (hk : 3 ≤ k) :
    ∃ A B C : Matrix (Fin k) (Fin k) BoolSemifield,
      (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).Adj A B ∧
        (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).Adj A C ∧
        (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).Adj B C := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂]
  let σ : Equiv.Perm (Fin k) := Equiv.swap i₁ i₂
  let U : Matrix (Fin k) (Fin k) BoolSemifield := σ.permMatrix BoolSemifield
  let A : Matrix (Fin k) (Fin k) BoolSemifield :=
    fun i j ↦ if (i = i₀ ∧ j = i₀) ∨ (i = i₁ ∧ j = i₂) then 0 else 1
  have hU_diag :
      U = Matrix.diagonal (fun _ : Fin k ↦ (1 : BoolSemifield)) *
        σ.permMatrix BoolSemifield := by
    simp [U]
  have hU_unit : IsUnit U := by
    have hmon :
        Matrix.diagonal (fun _ : Fin k ↦ ((1 : BoolSemifieldˣ) : BoolSemifield)) *
          σ.permMatrix BoolSemifield = U := by
      simp [U]
    exact hmon ▸ Matrix.isUnit_diagonal_mul_permMatrix (fun _ ↦ 1) σ
  have h_one_add : ∀ x : BoolSemifield, 1 + x = 1 := fun x ↦ by
    rcases BoolSemifield.eq_zero_or_eq_one x with rfl | rfl
    · exact add_zero 1
    · exact BoolSemifield.one_add_one
  have hU00 : U i₀ i₀ = 1 := by
    rw [hU_diag, Matrix.diagonal_mul_permMatrix_apply]
    simp [σ, Equiv.swap_apply_of_ne_of_ne h01 h02]
  have hU12 : U i₁ i₂ = 1 := by
    rw [hU_diag, Matrix.diagonal_mul_permMatrix_apply]
    simp [σ]
  have hAU_all_one : ∀ i j : Fin k, (A + U) i j = 1 := fun i j ↦ by
    change (if (i = i₀ ∧ j = i₀) ∨ (i = i₁ ∧ j = i₂) then (0 : BoolSemifield) else 1) +
      U i j = 1
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hU00]
      · simp [hU12]
    · exact h_one_add (U i j)
  have hcollapse : (A + 1) + U = A + U := by
    refine Matrix.ext fun i j ↦ ?_
    rw [hAU_all_one i j]
    change ((if (i = i₀ ∧ j = i₀) ∨ (i = i₁ ∧ j = i₂) then (0 : BoolSemifield) else 1) +
      (1 : Matrix (Fin k) (Fin k) BoolSemifield) i j) + U i j = 1
    split_ifs with hcond
    · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [h_one_add (U i₀ i₀)]
      · simp [Matrix.one_apply_ne h12, hU12]
    · rw [h_one_add ((1 : Matrix (Fin k) (Fin k) BoolSemifield) i j), h_one_add (U i j)]
  have hAB_ne : A ≠ A + 1 := fun h ↦ by
    have h00 : A i₀ i₀ = A i₀ i₀ + (1 : Matrix (Fin k) (Fin k) BoolSemifield) i₀ i₀ :=
      congr_fun₂ h i₀ i₀
    have hA00 : A i₀ i₀ = 0 := by simp [A]
    rw [hA00, Matrix.one_apply_eq, zero_add] at h00
    exact zero_ne_one h00
  have hAC_ne : A ≠ A + U := fun h ↦ by
    have h00 := congr_fun₂ h i₀ i₀
    rw [hAU_all_one i₀ i₀] at h00
    have hA00 : A i₀ i₀ = 0 := by simp [A]
    exact zero_ne_one (hA00.symm.trans h00)
  have hBC_ne : A + 1 ≠ A + U := fun h ↦ by
    have heq := congr_fun₂ h i₁ i₂
    rw [hAU_all_one i₁ i₂] at heq
    have hA12 : (A + 1) i₁ i₂ = 0 := by
      change A i₁ i₂ + (1 : Matrix (Fin k) (Fin k) BoolSemifield) i₁ i₂ = 0
      simp [A, Matrix.one_apply_ne h12]
    exact zero_ne_one (hA12.symm.trans heq)
  exact ⟨A, A + 1, A + U,
    unitaryCayley_adj.mpr ⟨hAB_ne, 1, isUnit_one, Or.inl rfl⟩,
    unitaryCayley_adj.mpr ⟨hAC_ne, U, hU_unit, Or.inl rfl⟩,
    unitaryCayley_adj.mpr ⟨hBC_ne, U, hU_unit, Or.inl hcollapse⟩⟩

/-- For every `k ≥ 3`, the unitary Cayley graph of `Matrix (Fin k) (Fin k) BoolSemifield` has
extended girth `3` (even though `BoolSemifieldˣ` has only one element). -/
theorem egirth_unitaryCayley_matrix_boolSemifield_eq_three {k : ℕ} (hk : 3 ≤ k) :
    (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).egirth = 3 := by
  obtain ⟨A, B, C, hAB, hAC, hBC⟩ := exists_three_clique_matrix_boolSemifield hk
  exact egirth_eq_three_of_triangle hAB hAC hBC

/-- For every `k ≥ 3`, the `ℕ`-valued girth of
`unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)` is `3`. -/
theorem girth_unitaryCayley_matrix_boolSemifield_eq_three {k : ℕ} (hk : 3 ≤ k) :
    (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).girth = 3 := by
  simp [girth, egirth_unitaryCayley_matrix_boolSemifield_eq_three hk]

private lemma isUnit_fin_two_boolSemifield_eq {U : Matrix (Fin 2) (Fin 2) BoolSemifield}
    (hU : IsUnit U) :
    U = 1 ∨ U = (Equiv.swap 0 1).permMatrix BoolSemifield := by
  obtain ⟨d, σ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
  have hd : Matrix.diagonal (fun i : Fin 2 ↦ (d i : BoolSemifield)) = 1 :=
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp [BoolSemifield.isUnit_iff_eq_one.mp (d i).isUnit]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hd, Matrix.one_mul]
  rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0
  · left
    have hσ : σ = 1 := Equiv.ext fun x ↦ by
      fin_cases x
      · simpa using h0
      · rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
        · exact absurd (h1.trans h0.symm) (σ.injective.ne (by decide))
        · simpa using h1
    simp [hσ]
  · right
    have hσ : σ = Equiv.swap 0 1 := Equiv.ext fun x ↦ by
      fin_cases x
      · simpa using h0
      · rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
        · simpa using h1
        · exact absurd (h1.trans h0.symm) (σ.injective.ne (by decide))
    rw [hσ]

private lemma eq_of_add_idem_cycle {M : Type*} [AddCommMonoid M]
    (hidem : ∀ x : M, x + x = x) {x y u v : M} (hxy : x + u = y) (hyx : y + v = x) :
    x = y := by
  calc
    x = y + v := hyx.symm
    _ = (x + u) + v := by rw [hxy]
    _ = (x + (u + u)) + v := by rw [hidem u]
    _ = (y + v) + u := by rw [← hxy]; ac_rfl
    _ = x + u := by rw [hyx]
    _ = y := hxy

private lemma false_of_fin_two_boolSemifield_chain
    {X Y Z U₁ U₂ U₃ : Matrix (Fin 2) (Fin 2) BoolSemifield}
    (hXY : X ≠ Y) (hYZ : Y ≠ Z)
    (hU₁ : IsUnit U₁) (hU₂ : IsUnit U₂) (hU₃ : IsUnit U₃)
    (h1 : X + U₁ = Y) (h2 : Y + U₂ = Z) (h3 : X + U₃ = Z) : False := by
  have hidem : ∀ M : Matrix (Fin 2) (Fin 2) BoolSemifield, M + M = M :=
    fun M ↦ Matrix.ext fun i j ↦ BoolSemifield.add_idem (M i j)
  have hU12_ne : U₁ ≠ U₂ := fun hEq ↦ by
    apply hYZ
    calc
      Y = X + U₁ := h1.symm
      _ = X + (U₁ + U₁) := by rw [hidem U₁]
      _ = (X + U₁) + U₂ := by rw [← hEq, add_assoc]
      _ = Z := by rw [h1, h2]
  let J : Matrix (Fin 2) (Fin 2) BoolSemifield := (Equiv.swap 0 1).permMatrix BoolSemifield
  have hdisj_one_J : ∀ i j : Fin 2,
      (1 : Matrix (Fin 2) (Fin 2) BoolSemifield) i j = 0 ∨ J i j = 0 := by
    intro i j
    have hJ_diag :
        J = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : BoolSemifield)) *
          (Equiv.swap (0 : Fin 2) 1).permMatrix BoolSemifield := by
      simp [J]
    by_cases hij : i = j
    · subst hij
      right
      rw [hJ_diag, Matrix.diagonal_mul_permMatrix_apply]
      fin_cases i <;> decide
    · left
      exact Matrix.one_apply_ne hij
  have hdisj : ∀ i j : Fin 2, U₁ i j = 0 ∨ U₂ i j = 0 := by
    rcases isUnit_fin_two_boolSemifield_eq hU₁ with rfl | rfl <;>
      rcases isUnit_fin_two_boolSemifield_eq hU₂ with rfl | rfl
    · exact absurd rfl hU12_ne
    · exact hdisj_one_J
    · intro i j
      exact (hdisj_one_J i j).symm
    · exact absurd rfl hU12_ne
  have hU3_cases : U₃ = U₁ ∨ U₃ = U₂ := by
    rcases isUnit_fin_two_boolSemifield_eq hU₁ with rfl | rfl <;>
      rcases isUnit_fin_two_boolSemifield_eq hU₂ with rfl | rfl <;>
      rcases isUnit_fin_two_boolSemifield_eq hU₃ with rfl | rfl <;> tauto
  rcases hU3_cases with rfl | rfl
  · exact hYZ (h1.symm.trans h3)
  · apply hXY
    refine Matrix.ext fun i j ↦ ?_
    rcases hdisj i j with h0 | h0
    · calc
        X i j = X i j + 0 := (add_zero _).symm
        _ = (X + U₁) i j := by rw [Matrix.add_apply, h0]
        _ = Y i j := by rw [h1]
    · have hz : (X + U₃) i j = (Y + U₃) i j := by rw [h3, h2]
      simpa [Matrix.add_apply, h0] using hz

/-- In contrast to `k ≥ 3`, the unitary Cayley graph of `Matrix (Fin 2) (Fin 2) BoolSemifield` is
triangle-free and has extended girth `4`. -/
theorem egirth_unitaryCayley_matrix_fin_two_boolSemifield :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).egirth = 4 := by
  refine le_antisymm (egirth_unitaryCayley_matrix_le_four (by omega)) ?_
  refine four_le_egirth_of_forall_not_triangle fun A B C hAB hAC hBC ↦ ?_
  have hidem : ∀ M : Matrix (Fin 2) (Fin 2) BoolSemifield, M + M = M :=
    fun M ↦ Matrix.ext fun i j ↦ BoolSemifield.add_idem (M i j)
  obtain ⟨hAB_ne, U, hU, hAB_eq⟩ := unitaryCayley_adj.mp hAB
  obtain ⟨hAC_ne, W, hW, hAC_eq⟩ := unitaryCayley_adj.mp hAC
  obtain ⟨hBC_ne, V, hV, hBC_eq⟩ := unitaryCayley_adj.mp hBC
  rcases hAB_eq with hAB1 | hAB2 <;> rcases hBC_eq with hBC1 | hBC2 <;>
    rcases hAC_eq with hAC1 | hAC2
  · exact false_of_fin_two_boolSemifield_chain hAB_ne hBC_ne hU hV hW hAB1 hBC1 hAC1
  · exact hAB_ne (eq_of_add_idem_cycle hidem hAB1 (u := U) (v := V + W)
      (by rw [← add_assoc, hBC1, hAC2]))
  · exact false_of_fin_two_boolSemifield_chain hAC_ne hBC_ne.symm hW hV hU hAC1 hBC2 hAB1
  · exact false_of_fin_two_boolSemifield_chain hAC_ne.symm hAB_ne hW hU hV hAC2 hAB1 hBC2
  · exact false_of_fin_two_boolSemifield_chain hAB_ne.symm hAC_ne hU hW hV hAB2 hAC1 hBC1
  · exact false_of_fin_two_boolSemifield_chain hBC_ne hAC_ne.symm hV hW hU hBC1 hAC2 hAB2
  · exact hBC_ne.symm (eq_of_add_idem_cycle hidem hBC2 (u := V) (v := U + W)
      (by rw [← add_assoc, hAB2, hAC1]))
  · exact false_of_fin_two_boolSemifield_chain hBC_ne.symm hAB_ne.symm hV hU hW hBC2 hAB2 hAC2

/-- The `ℕ`-valued girth of `unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)` is `4`. -/
theorem girth_unitaryCayley_matrix_fin_two_boolSemifield :
    (unitaryCayley (Matrix (Fin 2) (Fin 2) BoolSemifield)).girth = 4 := by
  simp [girth, egirth_unitaryCayley_matrix_fin_two_boolSemifield]

end BoolSemifieldGirth

/-! ### 4. Clique Number Monotonicity, Invariance, and Boolean Strict-Inequality Witness -/

section CliqueNumber

/-- For every semiring `S` and `2 ≤ k`, the extended clique number of `unitaryCayley S` is at most
that of `unitaryCayley (Matrix (Fin k) (Fin k) S)`. -/
theorem ecliqueNum_unitaryCayley_le_matrix_fin {S : Type*} [Semiring S] {k : ℕ} (hk : 2 ≤ k) :
    (unitaryCayley S).ecliqueNum ≤ (unitaryCayley (Matrix (Fin k) (Fin k) S)).ecliqueNum := by
  have hne_k : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact ecliqueNum_unitaryCayley_le_matrix (Fin k) S

private lemma exists_source_of_isClique_matrix {n S : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] [Semiring S] [Nontrivial S] [IsCancelAdd S] [IsZeroSumFree S]
    {W : Finset (Matrix n n S)} (hne : W.Nonempty)
    (hW : (unitaryCayley (Matrix n n S)).IsClique W) :
    ∃ A₀ ∈ W, ∀ B ∈ W, B ≠ A₀ → ∃ U : Matrix n n S, IsUnit U ∧ A₀ + U = B := by
  have hnt_mat : Nontrivial (Matrix n n S) := matrix_nontrivial n S
  classical
  induction W using Finset.induction_on with
  | empty => exact absurd rfl hne.ne_empty
  | @insert X T hXT ih =>
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · refine ⟨X, Finset.mem_insert_self X ∅, fun B hB hBX ↦ ?_⟩
      rcases Finset.mem_insert.mp hB with rfl | hBempty
      · exact absurd rfl hBX
      · exact absurd hBempty (Finset.notMem_empty B)
    · have hTcl : (unitaryCayley (Matrix n n S)).IsClique T :=
        hW.subset (Finset.subset_insert X T)
      obtain ⟨M, hMT, hM_src⟩ := ih hTne hTcl
      have hXM_ne : X ≠ M := fun hEq ↦ hXT (hEq ▸ hMT)
      have hadjXM : (unitaryCayley (Matrix n n S)).Adj X M :=
        hW (Finset.mem_insert_self X T) (Finset.mem_insert_of_mem hMT) hXM_ne
      obtain ⟨-, U₀, hU₀, hXM | hMX⟩ := unitaryCayley_adj.mp hadjXM
      · refine ⟨X, Finset.mem_insert_self X T, fun B hB hBX ↦ ?_⟩
        rcases Finset.mem_insert.mp hB with rfl | hBT
        · exact absurd rfl hBX
        · rcases eq_or_ne B M with rfl | hBM
          · exact ⟨U₀, hU₀, hXM⟩
          · obtain ⟨V, hV, hMB⟩ := hM_src B hBT hBM
            have hadjXB : (unitaryCayley (Matrix n n S)).Adj X B :=
              hW (Finset.mem_insert_self X T) (Finset.mem_insert_of_mem hBT)
                (fun hEq ↦ hXT (hEq ▸ hBT))
            obtain ⟨-, W₀, hW₀, hXB | hBX_eq⟩ := unitaryCayley_adj.mp hadjXB
            · exact ⟨W₀, hW₀, hXB⟩
            · have hzero : (U₀ + V) + W₀ = 0 := matrix_add_left_cancel (A := X)
                (by calc
                  X + ((U₀ + V) + W₀) = ((X + U₀) + V) + W₀ := by ac_rfl
                  _ = X + 0 := by rw [hXM, hMB, hBX_eq, add_zero])
              exact absurd (IsZeroSumFree.eq_zero_of_add_eq_zero_right hzero) hW₀.ne_zero
      · refine ⟨M, Finset.mem_insert_of_mem hMT, fun B hB hBM ↦ ?_⟩
        rcases Finset.mem_insert.mp hB with rfl | hBT
        · exact ⟨U₀, hU₀, hMX⟩
        · exact hM_src B hBT hBM

private lemma ecliqueNum_unitaryCayley_matrix_le_of_isCancelAdd
    {n S : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    [Semiring S] [NoZeroDivisors S] [IsCancelAdd S] [IsZeroSumFree S] :
    (unitaryCayley (Matrix n n S)).ecliqueNum ≤ (unitaryCayley S).ecliqueNum := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · have hsub_mat : Subsingleton (Matrix n n S) :=
      ⟨fun A B ↦ Matrix.ext fun i j ↦ Subsingleton.elim _ _⟩
    have hne_S : Nonempty S := ⟨0⟩
    have hne_mat : Nonempty (Matrix n n S) := ⟨0⟩
    rw [unitaryCayley_of_subsingleton (Matrix n n S), unitaryCayley_of_subsingleton S,
      ecliqueNum_bot, ecliqueNum_bot]
  have hnt_mat : Nontrivial (Matrix n n S) := matrix_nontrivial n S
  classical
  refine ecliqueNum_le_iff.mpr fun W hW ↦ ?_
  rcases Nat.lt_or_ge W.card 2 with hsmall | hcard2
  · interval_cases hcard : W.card
    · simp
    · have h1 : (unitaryCayley S).IsNClique 1 ({0} : Finset S) := isNClique_singleton.mpr rfl
      exact_mod_cast h1.le_ecliqueNum
  · have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨A₀, hA₀W, hA₀_src⟩ := exists_source_of_isClique_matrix hWne hW
    have hex_other : ∃ B₁ ∈ W, B₁ ≠ A₀ := by
      obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
      rcases eq_or_ne X A₀ with rfl | hXA
      · exact ⟨Y, hY, hXY.symm⟩
      · exact ⟨X, hX, hXA⟩
    obtain ⟨B₁, hB₁W, hB₁_ne⟩ := hex_other
    obtain ⟨U₁, hU₁, hA₀B₁⟩ := hA₀_src B₁ hB₁W hB₁_ne
    obtain ⟨d₁, σ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U₁).mp hU₁
    have hperm_all : ∀ B ∈ W, B ≠ A₀ →
        ∃ d : n → Sˣ, A₀ + Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S = B := by
      intro B hBW hB_ne
      obtain ⟨U, hU, hA₀B⟩ := hA₀_src B hBW hB_ne
      obtain ⟨d, τ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
      rcases eq_or_ne B B₁ with rfl | hBB₁
      · have hEq := matrix_add_left_cancel (hA₀B.trans hA₀B₁.symm)
        obtain ⟨-, rfl⟩ := Matrix.diagonal_mul_permMatrix_inj.mp hEq
        exact ⟨d, hA₀B⟩
      · have hadj : (unitaryCayley (Matrix n n S)).Adj B B₁ := hW hBW hB₁W hBB₁
        obtain ⟨-, V, hV, hBB₁_eq | hB₁B_eq⟩ := unitaryCayley_adj.mp hadj
        · obtain ⟨e, ρ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix V).mp hV
          have hsum := matrix_add_left_cancel (A := A₀)
            (by calc
              A₀ + (Matrix.diagonal (fun i ↦ (d i : S)) * τ.permMatrix S +
                  Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S)
                = B + Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S := by
                  rw [← add_assoc, hA₀B]
              _ = A₀ + Matrix.diagonal (fun i ↦ (d₁ i : S)) * σ.permMatrix S := by
                  rw [hBB₁_eq, hA₀B₁])
          obtain ⟨hτσ, -, -⟩ := perm_eq_of_monomial_add_eq hsum
          rw [hτσ] at hA₀B
          exact ⟨d, hA₀B⟩
        · obtain ⟨e, ρ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix V).mp hV
          have hsum := matrix_add_left_cancel (A := A₀)
            (by calc
              A₀ + (Matrix.diagonal (fun i ↦ (d₁ i : S)) * σ.permMatrix S +
                  Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S)
                = B₁ + Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S := by
                  rw [← add_assoc, hA₀B₁]
              _ = A₀ + Matrix.diagonal (fun i ↦ (d i : S)) * τ.permMatrix S := by
                  rw [hB₁B_eq, hA₀B])
          obtain ⟨hστ, -, -⟩ := perm_eq_of_monomial_add_eq hsum
          rw [← hστ] at hA₀B
          exact ⟨d, hA₀B⟩
    let i₀ : n := Classical.arbitrary n
    let φ : Matrix n n S → S := fun M ↦ M i₀ (σ i₀)
    have hstep_adj : ∀ X ∈ W, ∀ Y ∈ W, ∀ U : Matrix n n S,
        IsUnit U → X + U = Y → φ X ≠ φ Y ∧ (unitaryCayley S).Adj (φ X) (φ Y) := by
      intro X hXW Y hYW U hU hXY_sum
      obtain ⟨e, ρ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
      have hYA₀ : Y ≠ A₀ := by
        intro hY_eq
        rcases eq_or_ne X A₀ with hX_eq | hXA₀
        · have hsum0 :
              A₀ + Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S = A₀ + 0 := by
            calc
              A₀ + Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S
                = X + Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S := by rw [hX_eq]
              _ = Y := hXY_sum
              _ = A₀ + 0 := by rw [hY_eq, add_zero]
          exact hU.ne_zero (matrix_add_left_cancel hsum0)
        · obtain ⟨dX, hA₀X⟩ := hperm_all X hXW hXA₀
          have hsum0 :
              A₀ + (Matrix.diagonal (fun i ↦ (dX i : S)) * σ.permMatrix S +
                  Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S) =
                A₀ + 0 := by
            rw [← add_assoc, hA₀X, hXY_sum, hY_eq, add_zero]
          exact hU.ne_zero
            (IsZeroSumFree.eq_zero_of_add_eq_zero_right (matrix_add_left_cancel hsum0))
      have hρ : ρ = σ := by
        rcases eq_or_ne X A₀ with hX_eq | hXA₀
        · obtain ⟨dY, hA₀Y⟩ := hperm_all Y hYW hYA₀
          have hEq_add :
              A₀ + Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S =
                A₀ + Matrix.diagonal (fun i ↦ (dY i : S)) * σ.permMatrix S := by
            rw [hA₀Y, ← hXY_sum, hX_eq]
          exact (Matrix.diagonal_mul_permMatrix_inj.mp (matrix_add_left_cancel hEq_add)).2
        · obtain ⟨dX, hA₀X⟩ := hperm_all X hXW hXA₀
          obtain ⟨dY, hA₀Y⟩ := hperm_all Y hYW hYA₀
          have hsum := matrix_add_left_cancel (A := A₀)
            (by calc
              A₀ + (Matrix.diagonal (fun i ↦ (dX i : S)) * σ.permMatrix S +
                  Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S)
                = X + Matrix.diagonal (fun i ↦ (e i : S)) * ρ.permMatrix S := by
                  rw [← add_assoc, hA₀X]
              _ = A₀ + Matrix.diagonal (fun i ↦ (dY i : S)) * σ.permMatrix S := by
                  rw [hXY_sum, hA₀Y])
          exact (perm_eq_of_monomial_add_eq hsum).2.1
      have hφ_eq : φ X + (e i₀ : S) = φ Y := by
        have hentry := congr_fun₂ hXY_sum i₀ (σ i₀)
        simpa [φ, hρ, Matrix.diagonal_mul_permMatrix_apply] using hentry
      have hφ_ne : φ X ≠ φ Y := fun hEq ↦
        Units.ne_zero (e i₀) (add_left_cancel (hφ_eq.trans (hEq.symm.trans (add_zero _).symm)))
      exact ⟨hφ_ne, unitaryCayley_adj.mpr ⟨hφ_ne, e i₀, (e i₀).isUnit, Or.inl hφ_eq⟩⟩
    have hφ_inj : Set.InjOn φ W := by
      intro X hXW Y hYW hEq
      by_contra hne
      obtain ⟨-, U, hU, hXY | hYX⟩ := unitaryCayley_adj.mp (hW hXW hYW hne)
      · exact (hstep_adj X hXW Y hYW U hU hXY).1 hEq
      · exact (hstep_adj Y hYW X hXW U hU hYX).1 hEq.symm
    have hcl_img : (unitaryCayley S).IsClique (W.image φ) := by
      intro a ha b hb hab
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨X, hXW, rfl⟩ := ha
      obtain ⟨Y, hYW, rfl⟩ := hb
      have hXY_ne : X ≠ Y := fun hEq ↦ hab (congrArg φ hEq)
      obtain ⟨-, U, hU, hXY | hYX⟩ := unitaryCayley_adj.mp (hW hXW hYW hXY_ne)
      · exact (hstep_adj X hXW Y hYW U hU hXY).2
      · exact (hstep_adj Y hYW X hXW U hU hYX).2.symm
    rw [← Finset.card_image_of_injOn hφ_inj]
    exact hcl_img.card_le_ecliqueNum

/-- Over any entire additively cancellative zero-sum-free semiring `S` and `2 ≤ k`, the extended
clique number of `unitaryCayley (Matrix (Fin k) (Fin k) S)` equals
`(unitaryCayley S).ecliqueNum`. -/
theorem ecliqueNum_unitaryCayley_matrix_eq {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsCancelAdd S] [IsZeroSumFree S] {k : ℕ} (hk : 2 ≤ k) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).ecliqueNum = (unitaryCayley S).ecliqueNum := by
  have hne_k : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact le_antisymm
    ecliqueNum_unitaryCayley_matrix_le_of_isCancelAdd
    (ecliqueNum_unitaryCayley_le_matrix_fin hk)

/-- Over any entire additively cancellative zero-sum-free semiring `S` and `2 ≤ k`, the `ℕ`-valued
clique number of `unitaryCayley (Matrix (Fin k) (Fin k) S)` equals `(unitaryCayley S).cliqueNum`. -/
theorem cliqueNum_unitaryCayley_matrix_eq {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsCancelAdd S] [IsZeroSumFree S] {k : ℕ} (hk : 2 ≤ k) :
    (unitaryCayley (Matrix (Fin k) (Fin k) S)).cliqueNum = (unitaryCayley S).cliqueNum := by
  rw [← toNat_ecliqueNum, ← toNat_ecliqueNum, ecliqueNum_unitaryCayley_matrix_eq hk]

/-- Without `IsCancelAdd`, the matrix clique number can strictly exceed the base clique number:
for every `k ≥ 3`, `3 ≤ (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).ecliqueNum`. -/
theorem three_le_ecliqueNum_unitaryCayley_matrix_boolSemifield {k : ℕ} (hk : 3 ≤ k) :
    3 ≤ (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).ecliqueNum := by
  classical
  obtain ⟨A, B, C, hAB, hAC, hBC⟩ := exists_three_clique_matrix_boolSemifield hk
  exact (is3Clique_triple_iff.mpr ⟨hAB, hAC, hBC⟩).le_ecliqueNum

/-- `ℕ`-valued clique number lower bound for `Matrix (Fin k) (Fin k) BoolSemifield` when `3 ≤ k`. -/
theorem three_le_cliqueNum_unitaryCayley_matrix_boolSemifield {k : ℕ} (hk : 3 ≤ k) :
    3 ≤ (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).cliqueNum := by
  have h3 := three_le_ecliqueNum_unitaryCayley_matrix_boolSemifield hk
  rw [ecliqueNum_eq_natCast_cliqueNum] at h3
  exact_mod_cast h3

/-- Strict clique-number separation over `BoolSemifield` for `3 ≤ k`:
`(unitaryCayley BoolSemifield).ecliqueNum = 2 < 3 ≤
(unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).ecliqueNum`. -/
theorem ecliqueNum_unitaryCayley_boolSemifield_lt_matrix {k : ℕ} (hk : 3 ≤ k) :
    (unitaryCayley BoolSemifield).ecliqueNum <
      (unitaryCayley (Matrix (Fin k) (Fin k) BoolSemifield)).ecliqueNum := by
  rw [ecliqueNum_unitaryCayley_boolSemifield]
  exact lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3)
    (three_le_ecliqueNum_unitaryCayley_matrix_boolSemifield hk)

end CliqueNumber

/-! ### 5. Intended-Domain Joint Non-Vacuity Witnesses (`ℕ` and `ℚ≥0`) -/

section NonVacuityWitnesses

/-- Joint intended-domain witness on `ℕ` (an infinite entire additively cancellative zero-sum-free
semiring in the girth-`4` / finite-clique regime): for every `2 ≤ k`,
`unitaryCayley (Matrix (Fin k) (Fin k) ℕ)` has `egirth = 4` and `ecliqueNum = 2`. -/
theorem egirth_and_ecliqueNum_unitaryCayley_matrix_nat {k : ℕ} (hk : 2 ≤ k) :
    (unitaryCayley (Matrix (Fin k) (Fin k) ℕ)).egirth = 4 ∧
      (unitaryCayley (Matrix (Fin k) (Fin k) ℕ)).ecliqueNum = 2 := by
  refine ⟨egirth_unitaryCayley_matrix_eq_four_of_isCancelAdd hk ?_, ?_⟩
  · rintro ⟨u, v, huv, -, -⟩
    have hu : (u : ℕ) = 1 := Nat.isUnit_iff.mp u.isUnit
    have hv : (v : ℕ) = 1 := Nat.isUnit_iff.mp v.isUnit
    have hw : (u : ℕ) + v = 1 := Nat.isUnit_iff.mp huv
    omega
  · rw [ecliqueNum_unitaryCayley_matrix_eq hk, ecliqueNum_unitaryCayley_nat]

/-- `SimpleGraph.unitaryCayley ℚ≥0` has infinite extended clique number `⊤`. -/
theorem ecliqueNum_unitaryCayley_nnrat : (unitaryCayley ℚ≥0).ecliqueNum = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun b hb ↦ ?_
  cases b with
  | top => simp at hb
  | coe m =>
    let s : Finset ℚ≥0 := (Finset.range (m + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
    have hs_cl : (unitaryCayley ℚ≥0).IsClique s := by
      intro x hx y hy hxy
      simp only [s, Finset.coe_map, Finset.coe_range, Function.Embedding.coeFn_mk, Set.mem_image,
        Set.mem_Iio] at hx hy
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨j, -, rfl⟩ := hy
      have hij : i ≠ j := fun hEq ↦ hxy (congrArg Nat.cast hEq)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hd_ne : ((j - i : ℕ) : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsum : (i : ℚ≥0) + ((j - i : ℕ) : ℚ≥0) = (j : ℚ≥0) := by
          exact_mod_cast Nat.add_sub_of_le hlt.le
        exact unitaryCayley_adj.mpr ⟨hxy, (j - i : ℕ), isUnit_iff_ne_zero.mpr hd_ne, Or.inl hsum⟩
      · have hd_ne : ((i - j : ℕ) : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsum : (j : ℚ≥0) + ((i - j : ℕ) : ℚ≥0) = (i : ℚ≥0) := by
          exact_mod_cast Nat.add_sub_of_le hgt.le
        exact unitaryCayley_adj.mpr ⟨hxy, (i - j : ℕ), isUnit_iff_ne_zero.mpr hd_ne, Or.inr hsum⟩
    have hcard : s.card = m + 1 := by simp [s]
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (unitaryCayley ℚ≥0).ecliqueNum :=
      hcard ▸ hs_cl.card_le_ecliqueNum
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self m)) hle

/-- Joint intended-domain witness on `ℚ≥0` (an infinite entire additively cancellative
zero-sum-free semifield in the girth-`3` / infinite-clique regime): for every `2 ≤ k`,
`unitaryCayley (Matrix (Fin k) (Fin k) ℚ≥0)` has `egirth = 3` and `ecliqueNum = ⊤`. -/
theorem egirth_and_ecliqueNum_unitaryCayley_matrix_nnrat {k : ℕ} (hk : 2 ≤ k) :
    (unitaryCayley (Matrix (Fin k) (Fin k) ℚ≥0)).egirth = 3 ∧
      (unitaryCayley (Matrix (Fin k) (Fin k) ℚ≥0)).ecliqueNum = ⊤ := by
  refine ⟨egirth_unitaryCayley_matrix_eq_three_of_exists_units_add hk ?_, ?_⟩
  · refine ⟨1, 1, ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (by norm_num : ((1 : ℚ≥0) + 1) ≠ 0)
    · norm_num
    · norm_num
  · rw [ecliqueNum_unitaryCayley_matrix_eq hk, ecliqueNum_unitaryCayley_nnrat]

end NonVacuityWitnesses

end SimpleGraph

end Papers.arxiv_2311_08018
