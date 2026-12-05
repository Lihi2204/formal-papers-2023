module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Kolesnikov, Anna I. Polovinkina,
   "The Table of the Structure Constants for the Complex Simple Lie Algebra of Type F_4 and its
   Application to the Calculation of Commutators in the Chevalley Group of Type F_4 over Fields
   and Rings", arXiv:2312.03439 (v1), https://arxiv.org/abs/2312.03439. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Order.PiLex
public import TauCeti.LinearAlgebra.RootSystem.ExtraspecialPair
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.RootString

/-!
# Root System of Type $F_4$ and Positive-Root Enumeration

This module formalizes the Euclidean model of the reduced indecomposable root system of type $F_4$,
its Bourbaki fundamental system, the lexicographic order $\prec$ on $\mathbb{R}^4$, the complete
enumeration of positive roots, heights, and squared lengths, and the exact isomorphism with the
pinned simply connected root datum `TauCeti.DynkinType.f4SimplyConnectedRootDatum` under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.03439».e`: the standard orthonormal basis $e_1, e_2, e_3, e_4$ of
  `EuclideanSpace ℝ (Fin 4)`.
* `Papers.«arxiv-2312.03439».f4FundA`, `f4FundB`, `f4FundC`, `f4FundD`, and `f4FundBasis`:
  the Bourbaki fundamental roots $a = e_2 - e_3$, $b = e_3 - e_4$, $c = e_4$, and
  $d = (e_1 - e_2 - e_3 - e_4)/2$ bundled as a linear basis of `EuclideanSpace ℝ (Fin 4)`.
* `Papers.«arxiv-2312.03439».f4EuclideanRoots` and `f4EuclideanPosRoots`: the 48-element set of
  Euclidean $F_4$ roots and its 24-element subset of positive roots.
* `Papers.«arxiv-2312.03439».not_f4Base_printedLine129` and
  `two_smul_e_notMem_f4EuclideanRoots`: formal counterexamples for the two typographical omissions
  in §1.1.
* `Papers.«arxiv-2312.03439».f4Quadruple` and `f4LexLt`: the quadruple coordinate map
  $r \mapsto (\alpha, \beta, \gamma, \delta)$ in the fundamental-root basis and the strict
  lexicographic order $\prec$ on `EuclideanSpace ℝ (Fin 4)`.
* `Papers.«arxiv-2312.03439».table1Quadruple`, `table1PosRoot`, `table1Height`, and `table1Length`:
  the 24 ordered positive roots of $F_4$ together with verification of every column (quadruple,
  orthonormal coordinates, height, and squared norm) and strict monotonicity under $\prec$.
* `Papers.«arxiv-2312.03439».table1ToTauCetiPos`, `paperRootToTauCeti`, `f4SimpleCoeff`,
  `f4WeightToEuclidean`, `f4TauCetiEuclideanRoot`, `f4LexLinearOrder`, and
  `isAdditiveRootOrder_f4LexLinearOrder`: the bijection between the ordered positive-root list and
  `TauCeti.DynkinType.f4SimplyConnectedRootDatum`, Euclidean Cartan-pairing, length, and height
  compatibility, and the additive root-order property of $\prec$.

## Source correspondence

* §1.1 (lines 115–165): Euclidean root system of type $F_4$, fundamental roots $\Pi(F_4)$,
  positive roots $F_4^+$, quadruple coordinates $\alpha\beta\gamma\delta$, root height
  $\mathrm{ht}(r)$, and lexicographic order $\prec$.
* Table 1 (lines 167–203): complete 24-row table of positive roots in increasing $\prec$-order.

## Formalization notes

* In §1.1 line 129 of `arXiv:2312.03439v1`, the display for $\Pi(F_4)$ prints
  $a = e_2 - e_1$ and $b = e_3 - e_2$ instead of the Bourbaki fundamental roots
  $a = e_2 - e_3$ and $b = e_3 - e_4$ actually used in Table 1 (rows 10 and 4) and throughout the
  paper (`not_f4Base_printedLine129`).
* In §1.1 lines 121 and 135 of `arXiv:2312.03439v1`, the index condition on $\pm e_i \pm e_j$ and
  $e_i \pm e_j$ is written $(1 \leqslant i \leqslant 4)$ without $i < j$; for $i = j$, the vector
  $e_1 + e_1 = 2 e_1$ has squared norm $4$ and is not a root of $F_4$
  (`two_smul_e_notMem_f4EuclideanRoots`).
-/

public section

namespace Papers.arxiv_2312_03439

open scoped RealInnerProductSpace
open TauCeti TauCeti.DynkinType

/-! ### 1. Orthonormal Basis and Bourbaki Fundamental Roots in $\mathbb{R}^4$ -/

/-- The standard orthonormal basis vectors $e_1, e_2, e_3, e_4$ (0-indexed by `Fin 4`) in the
four-dimensional real Euclidean space `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def e (i : Fin 4) : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single i 1

/-- Unfolding identity for the standard Euclidean basis vector `e i`. -/
theorem e_def (i : Fin 4) : e i = EuclideanSpace.single i 1 := by rfl

/-- Coordinate evaluation of `e i` at `j`. -/
@[simp, grind =]
theorem e_apply (i j : Fin 4) : e i j = if j = i then 1 else 0 := by
  simp [e, PiLp.single_apply, eq_comm]

/-- The vectors `e 0, e 1, e 2, e 3` form an orthonormal family in `EuclideanSpace ℝ (Fin 4)`. -/
theorem orthonormal_e : Orthonormal ℝ e :=
  EuclideanSpace.orthonormal_single

/-- Euclidean inner product of two standard basis vectors `e i` and `e j`. -/
@[simp, grind =]
theorem inner_e (i j : Fin 4) : ⟪e i, e j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp orthonormal_e i j

/-- Each standard basis vector `e i` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_e (i : Fin 4) : ‖e i‖ = 1 :=
  orthonormal_e.1 i

/-- Euclidean inner product on `EuclideanSpace ℝ (Fin 4)` expanded in coordinates. -/
private theorem inner_eq_sum_four (u v : EuclideanSpace ℝ (Fin 4)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp
  ring

/-- The first Bourbaki fundamental root $a = e_2 - e_3$ (`e 1 - e 2` in 0-indexed coordinates). -/
noncomputable def f4FundA : EuclideanSpace ℝ (Fin 4) := e 1 - e 2

/-- The second Bourbaki fundamental root $b = e_3 - e_4$ (`e 2 - e 3` in 0-indexed coordinates). -/
noncomputable def f4FundB : EuclideanSpace ℝ (Fin 4) := e 2 - e 3

/-- The third Bourbaki fundamental root $c = e_4$ (`e 3` in 0-indexed coordinates). -/
noncomputable def f4FundC : EuclideanSpace ℝ (Fin 4) := e 3

/-- The fourth Bourbaki fundamental root $d = (e_1 - e_2 - e_3 - e_4)/2$
(`(2 : ℝ)⁻¹ • (e 0 - e 1 - e 2 - e 3)` in 0-indexed coordinates). -/
noncomputable def f4FundD : EuclideanSpace ℝ (Fin 4) :=
  (2 : ℝ)⁻¹ • (e 0 - e 1 - e 2 - e 3)

/-- Unfolding identity for the first Bourbaki fundamental root `f4FundA`. -/
theorem f4FundA_def : f4FundA = e 1 - e 2 := by rfl

/-- Unfolding identity for the second Bourbaki fundamental root `f4FundB`. -/
theorem f4FundB_def : f4FundB = e 2 - e 3 := by rfl

/-- Unfolding identity for the third Bourbaki fundamental root `f4FundC`. -/
theorem f4FundC_def : f4FundC = e 3 := by rfl

/-- Unfolding identity for the fourth Bourbaki fundamental root `f4FundD`. -/
theorem f4FundD_def : f4FundD = (2 : ℝ)⁻¹ • (e 0 - e 1 - e 2 - e 3) := by rfl

/-- The four Bourbaki fundamental roots indexed in order $0 \mapsto a$, $1 \mapsto b$,
$2 \mapsto c$, $3 \mapsto d$. -/
noncomputable def f4FundVec : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  ![f4FundA, f4FundB, f4FundC, f4FundD]

/-- Evaluation of `f4FundVec` at index `0`. -/
@[simp, grind =] theorem f4FundVec_zero : f4FundVec 0 = f4FundA := by rfl

/-- Evaluation of `f4FundVec` at index `1`. -/
@[simp, grind =] theorem f4FundVec_one : f4FundVec 1 = f4FundB := by rfl

/-- Evaluation of `f4FundVec` at index `2`. -/
@[simp, grind =] theorem f4FundVec_two : f4FundVec 2 = f4FundC := by rfl

/-- Evaluation of `f4FundVec` at index `3`. -/
@[simp, grind =] theorem f4FundVec_three : f4FundVec 3 = f4FundD := by rfl

/-- Linear equivalence between `EuclideanSpace ℝ (Fin 4)` and quadruple coordinate functions
`Fin 4 → ℝ` with respect to the Bourbaki fundamental roots $(a, b, c, d)$. -/
noncomputable def f4FundCoordEquiv : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := ![v 0 + v 1, 2 * v 0 + v 1 + v 2, 3 * v 0 + v 1 + v 2 + v 3, 2 * v 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [Pi.add_apply] <;> ring
  map_smul' r v := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply] <;> ring
  invFun c := c 0 • f4FundA + c 1 • f4FundB + c 2 • f4FundC + c 3 • f4FundD
  left_inv v := by
    ext j
    fin_cases j <;> simp [f4FundA, f4FundB, f4FundC, f4FundD] <;> ring
  right_inv c := by
    ext i
    fin_cases i <;> simp [f4FundA, f4FundB, f4FundC, f4FundD] <;> ring

/-- The Bourbaki fundamental roots $(a, b, c, d)$ bundled as a linear basis of
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def f4FundBasis : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Module.Basis.ofRepr
    (f4FundCoordEquiv.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)).symm)

/-- Unfolding identity for `f4FundBasis`. -/
theorem f4FundBasis_def :
    f4FundBasis =
      Module.Basis.ofRepr
        (f4FundCoordEquiv.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 4)).symm) := by
  rfl

/-- Evaluation of `f4FundBasis` at `i : Fin 4` yields `f4FundVec i`. -/
@[simp, grind =]
theorem f4FundBasis_apply (i : Fin 4) : f4FundBasis i = f4FundVec i := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [f4FundBasis, f4FundCoordEquiv, f4FundVec, f4FundA, f4FundB, f4FundC, f4FundD]

/-- Coordinate evaluation of `f4FundBasis.repr` agrees with `f4FundCoordEquiv`. -/
@[simp, grind =]
theorem f4FundBasis_repr_apply (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    f4FundBasis.repr v i = f4FundCoordEquiv v i := by
  simp [f4FundBasis]

/-! ### 2. Euclidean $F_4$ Root Set, Positive Roots, and Typographical Errata -/

/-- The 48-element set of Euclidean roots of type $F_4$ in `EuclideanSpace ℝ (Fin 4)`:
$\{\pm e_i\} \cup \{\pm e_i \pm e_j \mid i < j\} \cup \{(\pm e_1 \pm e_2 \pm e_3 \pm e_4)/2\}$. -/
def f4EuclideanRoots : Set (EuclideanSpace ℝ (Fin 4)) :=
  {v | ∃ i : Fin 4, v = e i ∨ v = -e i} ∪
  {v | ∃ i j : Fin 4, i < j ∧
    (v = e i + e j ∨ v = e i - e j ∨ v = -e i + e j ∨ v = -e i - e j)} ∪
  {v | ∃ s : Fin 4 → Bool,
    v = (2 : ℝ)⁻¹ • ∑ i : Fin 4, (if s i then (1 : ℝ) else -1) • e i}

/-- Unfolding identity for `f4EuclideanRoots`. -/
theorem f4EuclideanRoots_def :
    f4EuclideanRoots =
      {v | ∃ i : Fin 4, v = e i ∨ v = -e i} ∪
      {v | ∃ i j : Fin 4, i < j ∧
        (v = e i + e j ∨ v = e i - e j ∨ v = -e i + e j ∨ v = -e i - e j)} ∪
      {v | ∃ s : Fin 4 → Bool,
        v = (2 : ℝ)⁻¹ • ∑ i : Fin 4, (if s i then (1 : ℝ) else -1) • e i} := by
  rfl

/-- The 24-element set of positive Euclidean roots of type $F_4$ in `EuclideanSpace ℝ (Fin 4)`:
$\{e_i\} \cup \{e_i \pm e_j \mid i < j\} \cup \{(e_1 \pm e_2 \pm e_3 \pm e_4)/2\}$. -/
def f4EuclideanPosRoots : Set (EuclideanSpace ℝ (Fin 4)) :=
  {v | ∃ i : Fin 4, v = e i} ∪
  {v | ∃ i j : Fin 4, i < j ∧ (v = e i + e j ∨ v = e i - e j)} ∪
  {v | ∃ s₁ s₂ s₃ : Bool,
    v = (2 : ℝ)⁻¹ • (e 0 + (if s₁ then (1 : ℝ) else -1) • e 1 +
      (if s₂ then (1 : ℝ) else -1) • e 2 + (if s₃ then (1 : ℝ) else -1) • e 3)}

/-- Unfolding identity for `f4EuclideanPosRoots`. -/
theorem f4EuclideanPosRoots_def :
    f4EuclideanPosRoots =
      {v | ∃ i : Fin 4, v = e i} ∪
      {v | ∃ i j : Fin 4, i < j ∧ (v = e i + e j ∨ v = e i - e j)} ∪
      {v | ∃ s₁ s₂ s₃ : Bool,
        v = (2 : ℝ)⁻¹ • (e 0 + (if s₁ then (1 : ℝ) else -1) • e 1 +
          (if s₂ then (1 : ℝ) else -1) • e 2 + (if s₃ then (1 : ℝ) else -1) • e 3)} := by
  rfl

/-- Every positive Euclidean $F_4$ root belongs to `f4EuclideanRoots`. -/
theorem f4EuclideanPosRoots_subset : f4EuclideanPosRoots ⊆ f4EuclideanRoots := by
  intro v hv
  rcases hv with (⟨i, rfl⟩ | ⟨i, j, hij, rfl | rfl⟩) | ⟨s₁, s₂, s₃, rfl⟩
  · exact Or.inl (Or.inl ⟨i, Or.inl rfl⟩)
  · exact Or.inl (Or.inr ⟨i, j, hij, Or.inl rfl⟩)
  · exact Or.inl (Or.inr ⟨i, j, hij, Or.inr (Or.inl rfl)⟩)
  · refine Or.inr ⟨![true, s₁, s₂, s₃], ?_⟩
    rw [Fin.sum_univ_four]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_smul]
    abel

/-- Negation maps `f4EuclideanPosRoots` into `f4EuclideanRoots`. -/
theorem neg_mem_f4EuclideanRoots_of_mem_pos {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ f4EuclideanPosRoots) : -v ∈ f4EuclideanRoots := by
  rcases hv with (⟨i, rfl⟩ | ⟨i, j, hij, rfl | rfl⟩) | ⟨s₁, s₂, s₃, rfl⟩
  · exact Or.inl (Or.inl ⟨i, Or.inr rfl⟩)
  · refine Or.inl (Or.inr ⟨i, j, hij, Or.inr (Or.inr (Or.inr ?_))⟩)
    abel
  · refine Or.inl (Or.inr ⟨i, j, hij, Or.inr (Or.inr (Or.inl ?_))⟩)
    abel
  · refine Or.inr ⟨![false, !s₁, !s₂, !s₃], ?_⟩
    rw [Fin.sum_univ_four, ← smul_neg]
    congr 1
    ext k
    fin_cases k <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> simp

/-- Every Euclidean $F_4$ root has squared norm `1` or `2`. -/
theorem inner_self_eq_one_or_two_of_mem_f4EuclideanRoots {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ f4EuclideanRoots) : ⟪v, v⟫ = 1 ∨ ⟪v, v⟫ = 2 := by
  rcases hv with (⟨i, rfl | rfl⟩ | ⟨i, j, hij, hform⟩) | ⟨s, rfl⟩
  · left
    simp
  · left
    simp
  · right
    rcases hform with rfl | rfl | rfl | rfl <;>
      · rw [inner_eq_sum_four]
        fin_cases i <;> fin_cases j <;> simp at hij <;> simp <;> norm_num
  · left
    rw [inner_eq_sum_four]
    simp only [Fin.sum_univ_four]
    cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> simp <;> norm_num

/-- For any $i \in \{0, 1, 2, 3\}$, the vector $e_i + e_i = 2 e_i$ has squared norm $4$ and hence
is not a root of $F_4$ (demonstrating the omitted $i < j$ condition on $\pm e_i \pm e_j$). -/
theorem two_smul_e_notMem_f4EuclideanRoots (i : Fin 4) :
    (2 : ℝ) • e i ∉ f4EuclideanRoots := by
  have hnorm : ⟪(2 : ℝ) • e i, (2 : ℝ) • e i⟫ = 4 := by
    rw [inner_smul_left, inner_smul_right, inner_e]
    simp
    norm_num
  intro hmem
  rcases inner_self_eq_one_or_two_of_mem_f4EuclideanRoots hmem with h1 | h2 <;> linarith

/-- The literal four-element set $\{e_2 - e_1, e_3 - e_2, e_4, (e_1 - e_2 - e_3 - e_4)/2\}$
printed in the first display for $\Pi(F_4)$ before the positive-root table. -/
noncomputable def f4PrintedLine129Set : Set (EuclideanSpace ℝ (Fin 4)) :=
  {e 1 - e 0, e 2 - e 1, e 3, (2 : ℝ)⁻¹ • (e 0 - e 1 - e 2 - e 3)}

/-- Unfolding identity for `f4PrintedLine129Set`. -/
theorem f4PrintedLine129Set_def :
    f4PrintedLine129Set =
      {e 1 - e 0, e 2 - e 1, e 3, (2 : ℝ)⁻¹ • (e 0 - e 1 - e 2 - e 3)} := by
  rfl

/-- Counterexample showing that the literal quadruple
$(e_2 - e_1, e_3 - e_2, e_4, (e_1 - e_2 - e_3 - e_4)/2)$ is not the Bourbaki base of $F_4^+$:
(1) its first and fourth vectors have inner product $-1$ while its second and third are orthogonal,
contradicting the $F_4$ Dynkin diagram $a - b \Rightarrow c - d$; and
(2) the positive root $e_1$ (`e 0`) has unique expansion
$-(e_2 - e_1) - 2(e_3 - e_2) + 3 e_4 + 2 d$ with negative coefficients, so it is not a
non-negative integer combination of those four vectors. -/
theorem not_f4Base_printedLine129 :
    ⟪e 1 - e 0, (2 : ℝ)⁻¹ • (e 0 - e 1 - e 2 - e 3)⟫ = -1 ∧
    ⟪e 2 - e 1, e 3⟫ = 0 ∧
    e 0 ∈ f4EuclideanPosRoots ∧
    ¬ ∃ n₀ n₁ n₂ n₃ : ℕ,
      e 0 = n₀ • (e 1 - e 0) + n₁ • (e 2 - e 1) + n₂ • e 3 +
        n₃ • ((2 : ℝ)⁻¹ • (e 0 - e 1 - e 2 - e 3)) := by
  refine ⟨?_, ?_, Or.inl (Or.inl ⟨0, rfl⟩), ?_⟩
  · rw [inner_eq_sum_four]
    simp
    norm_num
  · rw [inner_eq_sum_four]
    simp
  · rintro ⟨n₀, n₁, n₂, n₃, h⟩
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    simp only [e_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      nsmul_eq_mul, smul_eq_mul] at h0 h1 h2
    norm_num at h0 h1 h2
    have hn1 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
    linarith

/-! ### 3. Quadruple Coordinates and Lexicographic Order $\prec$ on $\mathbb{R}^4$ -/

/-- The quadruple coordinate map $v \mapsto (\alpha, \beta, \gamma, \delta)$ expressing a vector
$v \in \mathbb{R}^4$ in the Bourbaki fundamental-root basis $(a, b, c, d)$. -/
noncomputable def f4Quadruple (v : EuclideanSpace ℝ (Fin 4)) : Fin 4 → ℝ :=
  f4FundBasis.repr v

/-- Unfolding identity for `f4Quadruple`. -/
theorem f4Quadruple_def (v : EuclideanSpace ℝ (Fin 4)) :
    f4Quadruple v = f4FundBasis.repr v := by
  rfl

/-- `f4Quadruple` is linear: addition of vectors adds their quadruples. -/
@[simp, grind =]
theorem f4Quadruple_add (x y : EuclideanSpace ℝ (Fin 4)) :
    f4Quadruple (x + y) = f4Quadruple x + f4Quadruple y := by
  ext i
  simp [f4Quadruple]

/-- `f4Quadruple` respects subtraction of vectors. -/
@[simp, grind =]
theorem f4Quadruple_sub (x y : EuclideanSpace ℝ (Fin 4)) :
    f4Quadruple (x - y) = f4Quadruple x - f4Quadruple y := by
  ext i
  simp [f4Quadruple]

/-- `f4Quadruple` respects negation of vectors. -/
@[simp, grind =]
theorem f4Quadruple_neg (x : EuclideanSpace ℝ (Fin 4)) :
    f4Quadruple (-x) = -f4Quadruple x := by
  ext i
  simp [f4Quadruple]

/-- `f4Quadruple` maps `0` to `0`. -/
@[simp, grind =]
theorem f4Quadruple_zero : f4Quadruple 0 = 0 := by
  ext i
  simp [f4Quadruple]

/-- `f4Quadruple` respects scalar multiplication. -/
@[simp, grind =]
theorem f4Quadruple_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    f4Quadruple (c • x) = c • f4Quadruple x := by
  ext i
  simp [f4Quadruple]

/-- Every vector $v \in \mathbb{R}^4$ expands as $\sum_{i=0}^3 \text{f4Quadruple}(v)_i \cdot b_i$
in the Bourbaki fundamental-root basis. -/
theorem sum_f4Quadruple_smul_f4FundBasis (v : EuclideanSpace ℝ (Fin 4)) :
    ∑ i : Fin 4, f4Quadruple v i • f4FundBasis i = v :=
  f4FundBasis.sum_repr v

/-- Two vectors in `EuclideanSpace ℝ (Fin 4)` are equal if and only if their quadruple coordinates
agree. -/
theorem f4Quadruple_injective : Function.Injective f4Quadruple := by
  intro x y h
  rw [← sum_f4Quadruple_smul_f4FundBasis x, ← sum_f4Quadruple_smul_f4FundBasis y, h]

/-- Coordinates of a linear combination $\sum_i c_i b_i$ in `f4Quadruple` recover `c`. -/
theorem f4Quadruple_sum_smul (c : Fin 4 → ℝ) :
    f4Quadruple (∑ i : Fin 4, c i • f4FundBasis i) = c := by
  ext j
  rw [f4Quadruple_def, f4FundBasis.repr_sum_self]

/-- Coordinate evaluation of `f4Quadruple` on a linear combination of `f4FundBasis`. -/
theorem f4Quadruple_sum_smul_apply (c : Fin 4 → ℝ) (j : Fin 4) :
    f4Quadruple (∑ i : Fin 4, c i • f4FundBasis i) j = c j := by
  rw [f4Quadruple_sum_smul]

/-- The strict lexicographic order $x \prec y$ on `EuclideanSpace ℝ (Fin 4)` consistent with the
Bourbaki fundamental-root system $(a, b, c, d)$: the first nonzero entry of `f4Quadruple (y - x)`
in `Fin 4` order `0, 1, 2, 3` is positive. -/
def f4LexLt (x y : EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ i : Fin 4, (∀ j : Fin 4, j < i → f4Quadruple (y - x) j = 0) ∧ 0 < f4Quadruple (y - x) i

/-- Unfolding identity for `f4LexLt`. -/
theorem f4LexLt_def (x y : EuclideanSpace ℝ (Fin 4)) :
    f4LexLt x y ↔
      ∃ i : Fin 4,
        (∀ j : Fin 4, j < i → f4Quadruple (y - x) j = 0) ∧ 0 < f4Quadruple (y - x) i :=
  Iff.rfl

/-- Equivalence between the first-nonzero-difference definition of $x \prec y$ and `Pi.Lex` strict
inequality `toLex (f4Quadruple x) < toLex (f4Quadruple y)`. -/
@[simp, grind =]
theorem f4LexLt_iff_toLex_lt (x y : EuclideanSpace ℝ (Fin 4)) :
    f4LexLt x y ↔ toLex (f4Quadruple x) < toLex (f4Quadruple y) := by
  change (∃ i : Fin 4, (∀ j, j < i → f4Quadruple (y - x) j = 0) ∧ 0 < f4Quadruple (y - x) i) ↔
    Pi.Lex (· < ·) (· < ·) (f4Quadruple x) (f4Quadruple y)
  simp only [Pi.Lex, f4Quadruple_sub, Pi.sub_apply, sub_eq_zero, sub_pos]
  exact exists_congr fun i => and_congr (forall_congr' fun j => imp_congr_right fun _ => eq_comm)
    Iff.rfl

/-- `f4LexLt` is irreflexive. -/
theorem f4LexLt_irrefl (x : EuclideanSpace ℝ (Fin 4)) : ¬ f4LexLt x x := by
  rw [f4LexLt_iff_toLex_lt]
  exact lt_irrefl _

/-- `f4LexLt` is transitive. -/
theorem f4LexLt_trans {x y z : EuclideanSpace ℝ (Fin 4)}
    (hxy : f4LexLt x y) (hyz : f4LexLt y z) : f4LexLt x z := by
  rw [f4LexLt_iff_toLex_lt] at hxy hyz ⊢
  exact lt_trans hxy hyz

/-- `f4LexLt` is trichotomous on `EuclideanSpace ℝ (Fin 4)`, hence defines a strict total order. -/
theorem f4LexLt_trichotomous (x y : EuclideanSpace ℝ (Fin 4)) :
    f4LexLt x y ∨ x = y ∨ f4LexLt y x := by
  rcases lt_trichotomy (toLex (f4Quadruple x)) (toLex (f4Quadruple y)) with hlt | heq | hgt
  · exact Or.inl ((f4LexLt_iff_toLex_lt x y).mpr hlt)
  · exact Or.inr (Or.inl (f4Quadruple_injective (toLex.injective heq)))
  · exact Or.inr (Or.inr ((f4LexLt_iff_toLex_lt y x).mpr hgt))

/-- Bundled `IsStrictTotalOrder` structure for `f4LexLt`. -/
theorem isStrictTotalOrder_f4LexLt :
    IsStrictTotalOrder (EuclideanSpace ℝ (Fin 4)) f4LexLt where
  irrefl := f4LexLt_irrefl
  trans := @f4LexLt_trans
  trichotomous x y hxy hyx := by
    rcases f4LexLt_trichotomous x y with h | rfl | h
    · exact (hxy h).elim
    · rfl
    · exact (hyx h).elim

/-- Translation invariance of `f4LexLt` under vector addition on the right. -/
theorem f4LexLt_add_right {x y : EuclideanSpace ℝ (Fin 4)} (z : EuclideanSpace ℝ (Fin 4))
    (h : f4LexLt x y) : f4LexLt (x + z) (y + z) := by
  rcases h with ⟨i, hzero, hpos⟩
  exact ⟨i, by simpa [add_sub_add_right_eq_sub] using hzero,
    by simpa [add_sub_add_right_eq_sub] using hpos⟩

/-- Translation invariance of `f4LexLt` under vector addition on the left. -/
theorem f4LexLt_add_left {x y : EuclideanSpace ℝ (Fin 4)} (z : EuclideanSpace ℝ (Fin 4))
    (h : f4LexLt x y) : f4LexLt (z + x) (z + y) := by
  simpa [add_comm z] using f4LexLt_add_right z h

/-- Compatibility of `f4LexLt` with scaling by a positive real scalar. -/
theorem f4LexLt_smul_pos {x y : EuclideanSpace ℝ (Fin 4)} {c : ℝ} (hc : 0 < c)
    (h : f4LexLt x y) : f4LexLt (c • x) (c • y) := by
  rcases h with ⟨i, hzero, hpos⟩
  refine ⟨i, fun j hj => ?_, ?_⟩
  · rw [← smul_sub, f4Quadruple_smul, Pi.smul_apply, hzero j hj, smul_zero]
  · rw [← smul_sub, f4Quadruple_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc hpos

/-! ### 4. Table 1: The 24 Ordered Positive Roots of $F_4$ -/

/-- The 24 quadruples $\alpha\beta\gamma\delta$ of the positive roots of $F_4$ in the increasing
$\prec$-order of Table 1 (`0` through `23` corresponding to rows `1` through `24`). -/
def table1Quadruple : Fin 24 → Fin 4 → ℕ := ![
  ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 0, 0],
  ![0, 1, 1, 0], ![0, 1, 1, 1], ![0, 1, 2, 0], ![0, 1, 2, 1],
  ![0, 1, 2, 2], ![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 0],
  ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 1, 2, 1], ![1, 1, 2, 2],
  ![1, 2, 2, 0], ![1, 2, 2, 1], ![1, 2, 2, 2], ![1, 2, 3, 1],
  ![1, 2, 3, 2], ![1, 2, 4, 2], ![1, 3, 4, 2], ![2, 3, 4, 2]]

/-- Unfolding identity for `table1Quadruple`. -/
theorem table1Quadruple_def :
    table1Quadruple = ![
      ![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 0, 1, 1], ![0, 1, 0, 0],
      ![0, 1, 1, 0], ![0, 1, 1, 1], ![0, 1, 2, 0], ![0, 1, 2, 1],
      ![0, 1, 2, 2], ![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 1, 1, 0],
      ![1, 1, 1, 1], ![1, 1, 2, 0], ![1, 1, 2, 1], ![1, 1, 2, 2],
      ![1, 2, 2, 0], ![1, 2, 2, 1], ![1, 2, 2, 2], ![1, 2, 3, 1],
      ![1, 2, 3, 2], ![1, 2, 4, 2], ![1, 3, 4, 2], ![2, 3, 4, 2]] := by
  rfl

/-- Twice the orthonormal-basis coordinates $2(\theta, \rho, \nu, \mu)$ from column 4 of Table 1
for each of the 24 positive roots. -/
def table1TwiceEuclideanCoord : Fin 24 → Fin 4 → ℤ := ![
  ![1, -1, -1, -1], ![0, 0, 0, 2], ![1, -1, -1, 1], ![0, 0, 2, -2],
  ![0, 0, 2, 0], ![1, -1, 1, -1], ![0, 0, 2, 2], ![1, -1, 1, 1],
  ![2, -2, 0, 0], ![0, 2, -2, 0], ![0, 2, 0, -2], ![0, 2, 0, 0],
  ![1, 1, -1, -1], ![0, 2, 0, 2], ![1, 1, -1, 1], ![2, 0, -2, 0],
  ![0, 2, 2, 0], ![1, 1, 1, -1], ![2, 0, 0, -2], ![1, 1, 1, 1],
  ![2, 0, 0, 0], ![2, 0, 0, 2], ![2, 0, 2, 0], ![2, 2, 0, 0]]

/-- Unfolding identity for `table1TwiceEuclideanCoord`. -/
theorem table1TwiceEuclideanCoord_def :
    table1TwiceEuclideanCoord = ![
      ![1, -1, -1, -1], ![0, 0, 0, 2], ![1, -1, -1, 1], ![0, 0, 2, -2],
      ![0, 0, 2, 0], ![1, -1, 1, -1], ![0, 0, 2, 2], ![1, -1, 1, 1],
      ![2, -2, 0, 0], ![0, 2, -2, 0], ![0, 2, 0, -2], ![0, 2, 0, 0],
      ![1, 1, -1, -1], ![0, 2, 0, 2], ![1, 1, -1, 1], ![2, 0, -2, 0],
      ![0, 2, 2, 0], ![1, 1, 1, -1], ![2, 0, 0, -2], ![1, 1, 1, 1],
      ![2, 0, 0, 0], ![2, 0, 0, 2], ![2, 0, 2, 0], ![2, 2, 0, 0]] := by
  rfl

/-- Column 5 of Table 1: the root heights $\mathrm{ht}(r)$ of the 24 ordered positive roots. -/
def table1Height : Fin 24 → ℕ := ![
  1, 1, 2, 1, 2, 3, 3, 4, 5, 1, 2, 3, 4, 4, 5, 6, 5, 6, 7, 7, 8, 9, 10, 11]

/-- Unfolding identity for `table1Height`. -/
theorem table1Height_def :
    table1Height = ![
      1, 1, 2, 1, 2, 3, 3, 4, 5, 1, 2, 3, 4, 4, 5, 6, 5, 6, 7, 7, 8, 9, 10, 11] := by
  rfl

/-- Column 6 of Table 1: the squared Euclidean lengths $(r, r)$ of the 24 ordered positive roots. -/
def table1Length : Fin 24 → ℕ := ![
  1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2]

/-- Unfolding identity for `table1Length`. -/
theorem table1Length_def :
    table1Length = ![
      1, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2] := by
  rfl

/-- The $k$-th positive root $r_k = \alpha a + \beta b + \gamma c + \delta d$ in Table 1
(`k : Fin 24`). -/
noncomputable def table1PosRoot (k : Fin 24) : EuclideanSpace ℝ (Fin 4) :=
  ∑ i : Fin 4, (table1Quadruple k i : ℝ) • f4FundBasis i

/-- Unfolding identity for `table1PosRoot`. -/
theorem table1PosRoot_def (k : Fin 24) :
    table1PosRoot k = ∑ i : Fin 4, (table1Quadruple k i : ℝ) • f4FundBasis i := by
  rfl

/-- Quadruple coordinates of `table1PosRoot k` match `table1Quadruple k` (Column 3 of Table 1). -/
@[simp, grind =]
theorem f4Quadruple_table1PosRoot (k : Fin 24) (i : Fin 4) :
    f4Quadruple (table1PosRoot k) i = (table1Quadruple k i : ℝ) := by
  rw [table1PosRoot, f4Quadruple_sum_smul_apply]

/-- Orthonormal-basis expansion of `table1PosRoot k` matches Column 4 of Table 1. -/
theorem table1PosRoot_eq_euclideanSum (k : Fin 24) :
    table1PosRoot k =
      (2 : ℝ)⁻¹ • ∑ j : Fin 4, (table1TwiceEuclideanCoord k j : ℝ) • e j := by
  have hint : ∀ (k : Fin 24) (j : Fin 4),
      table1TwiceEuclideanCoord k j =
        ![(table1Quadruple k 3 : ℤ),
          2 * (table1Quadruple k 0 : ℤ) - (table1Quadruple k 3 : ℤ),
          -2 * (table1Quadruple k 0 : ℤ) + 2 * (table1Quadruple k 1 : ℤ) -
            (table1Quadruple k 3 : ℤ),
          -2 * (table1Quadruple k 1 : ℤ) + 2 * (table1Quadruple k 2 : ℤ) -
            (table1Quadruple k 3 : ℤ)] j := by
    decide
  ext j
  have hj := congr_arg (Int.cast (R := ℝ)) (hint k j)
  rw [table1PosRoot, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases j <;>
    · simp only [f4FundBasis_apply, f4FundVec_zero, f4FundVec_one, f4FundVec_two, f4FundVec_three,
        f4FundA, f4FundB, f4FundC, f4FundD, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        e_apply, smul_eq_mul]
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hj
      rw [hj]
      push_cast
      ring

/-- Coordinate value of `table1PosRoot k` at `j : Fin 4` is half of
`table1TwiceEuclideanCoord k j`. -/
@[simp, grind =]
theorem table1PosRoot_apply (k : Fin 24) (j : Fin 4) :
    table1PosRoot k j = (table1TwiceEuclideanCoord k j : ℝ) / 2 := by
  rw [table1PosRoot_eq_euclideanSum, Fin.sum_univ_four]
  fin_cases j <;> simp <;> ring

/-- Column 5 verification: `table1Height k` equals $\alpha + \beta + \gamma + \delta$ for every
row of Table 1. -/
theorem table1Height_eq_sum (k : Fin 24) :
    table1Height k = ∑ i : Fin 4, table1Quadruple k i := by
  revert k
  decide

/-- Real-valued height identity for `table1PosRoot k` (Column 5 of Table 1). -/
theorem sum_f4Quadruple_table1PosRoot (k : Fin 24) :
    ∑ i : Fin 4, f4Quadruple (table1PosRoot k) i = (table1Height k : ℝ) := by
  simp [table1Height_eq_sum]

/-- Column 6 verification: the Euclidean squared norm $\langle r, r \rangle = \|r\|^2$ of
`table1PosRoot k` equals `table1Length k` (`1` or `2`) for every row of Table 1. -/
@[grind =]
theorem inner_table1PosRoot_self (k : Fin 24) :
    ⟪table1PosRoot k, table1PosRoot k⟫ = (table1Length k : ℝ) := by
  have hsq : ∀ k : Fin 24,
      ∑ j : Fin 4, (table1TwiceEuclideanCoord k j) ^ 2 = 4 * (table1Length k : ℤ) := by
    decide
  have hk := congr_arg (Int.cast (R := ℝ)) (hsq k)
  rw [Fin.sum_univ_four] at hk
  push_cast at hk
  rw [inner_eq_sum_four]
  simp only [table1PosRoot_apply]
  linarith

/-- Squared Euclidean norm `‖table1PosRoot k‖ ^ 2` equals `table1Length k`. -/
@[simp, grind =]
theorem norm_sq_table1PosRoot (k : Fin 24) :
    ‖table1PosRoot k‖ ^ 2 = (table1Length k : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_table1PosRoot_self]

/-- The 24 quadruples in `table1Quadruple` are strictly increasing in lexicographic order. -/
theorem table1Quadruple_strictMono :
    StrictMono (fun k : Fin 24 => toLex (table1Quadruple k)) := by
  have hstep : ∀ k : Fin 23,
      ∃ i : Fin 4,
        (∀ j : Fin 4, j < i →
          table1Quadruple (Fin.castSucc k) j = table1Quadruple k.succ j) ∧
        table1Quadruple (Fin.castSucc k) i < table1Quadruple k.succ i := by
    decide
  exact Fin.strictMono_iff_lt_succ.mpr fun k => hstep k

/-- The 24 positive roots `table1PosRoot` are strictly increasing with respect to the paper's
lexicographic order $\prec$ (`0001 ≺ 0010 ≺ ⋯ ≺ 2342`). -/
theorem table1PosRoot_strictMono_f4LexLt :
    ∀ ⦃k₁ k₂ : Fin 24⦄, k₁ < k₂ → f4LexLt (table1PosRoot k₁) (table1PosRoot k₂) := by
  intro k₁ k₂ hk
  rw [f4LexLt_iff_toLex_lt]
  rcases table1Quadruple_strictMono hk with ⟨i, hzero, hlt⟩
  refine ⟨i, fun j hj => ?_, ?_⟩
  · have hj' : table1Quadruple k₁ j = table1Quadruple k₂ j := hzero j hj
    simp only [Pi.toLex_apply, f4Quadruple_table1PosRoot, hj']
  · simp only [Pi.toLex_apply, f4Quadruple_table1PosRoot]
    exact Nat.cast_lt.mpr hlt

/-- `table1PosRoot` is injective on `Fin 24`. -/
theorem table1PosRoot_injective : Function.Injective table1PosRoot := by
  intro k₁ k₂ h
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd (h ▸ table1PosRoot_strictMono_f4LexLt hlt) (f4LexLt_irrefl _)
  · rfl
  · exact absurd (h ▸ table1PosRoot_strictMono_f4LexLt hgt) (f4LexLt_irrefl _)

/-- Every vector in `table1PosRoot` belongs to `f4EuclideanPosRoots`, and `table1PosRoot`
enumerates `f4EuclideanPosRoots` exhaustively: `Set.range table1PosRoot = f4EuclideanPosRoots`. -/
theorem range_table1PosRoot_eq_f4EuclideanPosRoots :
    Set.range table1PosRoot = f4EuclideanPosRoots := by
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    have hmem : ∀ (k : Fin 24),
        (∃ i : Fin 4, ∀ j : Fin 4,
          table1TwiceEuclideanCoord k j = if j = i then 2 else 0) ∨
        (∃ i i' : Fin 4, i < i' ∧
          ((∀ j : Fin 4, table1TwiceEuclideanCoord k j =
              (if j = i then 2 else 0) + (if j = i' then 2 else 0)) ∨
           (∀ j : Fin 4, table1TwiceEuclideanCoord k j =
              (if j = i then 2 else 0) - (if j = i' then 2 else 0)))) ∨
        (∃ s₁ s₂ s₃ : Bool,
          table1TwiceEuclideanCoord k =
            ![1, if s₁ then 1 else -1, if s₂ then 1 else -1, if s₃ then 1 else -1]) := by
      decide
    rcases hmem k with ⟨i, hi⟩ | ⟨i, i', hii', hplus | hminus⟩ | ⟨s₁, s₂, s₃, hs⟩
    · refine Or.inl (Or.inl ⟨i, ?_⟩)
      ext j
      rw [table1PosRoot_apply, hi j, e_apply]
      split_ifs <;> norm_num
    · refine Or.inl (Or.inr ⟨i, i', hii', Or.inl ?_⟩)
      ext j
      rw [table1PosRoot_apply, hplus j, PiLp.add_apply, e_apply, e_apply]
      split_ifs <;> push_cast <;> ring
    · refine Or.inl (Or.inr ⟨i, i', hii', Or.inr ?_⟩)
      ext j
      rw [table1PosRoot_apply, hminus j, PiLp.sub_apply, e_apply, e_apply]
      split_ifs <;> push_cast <;> ring
    · refine Or.inr ⟨s₁, s₂, s₃, ?_⟩
      ext j
      rw [table1PosRoot_apply, hs]
      fin_cases j <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> simp <;> ring
  · intro hv
    have hrev :
        (∀ i : Fin 4, ∃ k : Fin 24, ∀ j : Fin 4,
          table1TwiceEuclideanCoord k j = if j = i then 2 else 0) ∧
        (∀ i i' : Fin 4, i < i' →
          (∃ k : Fin 24, ∀ j : Fin 4, table1TwiceEuclideanCoord k j =
            (if j = i then 2 else 0) + (if j = i' then 2 else 0)) ∧
          (∃ k : Fin 24, ∀ j : Fin 4, table1TwiceEuclideanCoord k j =
            (if j = i then 2 else 0) - (if j = i' then 2 else 0))) ∧
        (∀ s₁ s₂ s₃ : Bool, ∃ k : Fin 24,
          table1TwiceEuclideanCoord k =
            ![1, if s₁ then 1 else -1, if s₂ then 1 else -1, if s₃ then 1 else -1]) := by
      decide
    rcases hv with (⟨i, rfl⟩ | ⟨i, i', hii', rfl | rfl⟩) | ⟨s₁, s₂, s₃, rfl⟩
    · obtain ⟨k, hk⟩ := hrev.1 i
      refine ⟨k, ?_⟩
      ext j
      rw [table1PosRoot_apply, hk j, e_apply]
      split_ifs <;> norm_num
    · obtain ⟨k, hk⟩ := (hrev.2.1 i i' hii').1
      refine ⟨k, ?_⟩
      ext j
      rw [table1PosRoot_apply, hk j, PiLp.add_apply, e_apply, e_apply]
      split_ifs <;> push_cast <;> ring
    · obtain ⟨k, hk⟩ := (hrev.2.1 i i' hii').2
      refine ⟨k, ?_⟩
      ext j
      rw [table1PosRoot_apply, hk j, PiLp.sub_apply, e_apply, e_apply]
      split_ifs <;> push_cast <;> ring
    · obtain ⟨k, hk⟩ := hrev.2.2 s₁ s₂ s₃
      refine ⟨k, ?_⟩
      ext j
      rw [table1PosRoot_apply, hk]
      fin_cases j <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> simp <;> ring

/-! ### 5. Bridge to `TauCeti.DynkinType.f4SimplyConnectedRootDatum` and Additive Root Order -/

/-- Forward index map from Table 1 (`Fin 24`, ordered by $\prec$) to `TauCeti`'s positive root
indices (`Fin 24`, with Bourbaki simple roots $a, b, c, d$ at `0, 1, 2, 3` followed by the 20
non-simple positive roots in $\prec$-order at `4..23`). -/
def table1ToTauCetiPosFun : Fin 24 → Fin 24 := ![
  3, 2, 4, 1, 5, 6, 7, 8, 9, 0, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

/-- Inverse index map from `TauCeti`'s positive root indices (`Fin 24`) to Table 1 (`Fin 24`). -/
def tauCetiPosToTable1Fun : Fin 24 → Fin 24 := ![
  9, 3, 1, 0, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]

/-- Explicit permutation `Fin 24 ≃ Fin 24` identifying Table 1's 24 positive-root indices with
the first-half positive-root indices of `TauCeti.DynkinType.f4SimplyConnectedRootDatum`. -/
def table1ToTauCetiPos : Fin 24 ≃ Fin 24 where
  toFun := table1ToTauCetiPosFun
  invFun := tauCetiPosToTable1Fun
  left_inv := by decide
  right_inv := by decide

/-- Unfolding identity for `table1ToTauCetiPos`. -/
theorem table1ToTauCetiPos_def (k : Fin 24) :
    table1ToTauCetiPos k = table1ToTauCetiPosFun k := by
  rfl

/-- Evaluation of `table1ToTauCetiPos` on simple root $d$ (Table 1 index `0`). -/
@[simp, grind =]
theorem table1ToTauCetiPos_zero : table1ToTauCetiPos 0 = 3 := by decide

/-- Evaluation of `table1ToTauCetiPos` on simple root $c$ (Table 1 index `1`). -/
@[simp, grind =]
theorem table1ToTauCetiPos_one : table1ToTauCetiPos 1 = 2 := by decide

/-- Evaluation of `table1ToTauCetiPos` on simple root $b$ (Table 1 index `3`). -/
@[simp, grind =]
theorem table1ToTauCetiPos_three : table1ToTauCetiPos 3 = 1 := by decide

/-- Evaluation of `table1ToTauCetiPos` on simple root $a$ (Table 1 index `9`). -/
@[simp, grind =]
theorem table1ToTauCetiPos_nine : table1ToTauCetiPos 9 = 0 := by decide

/-- Combined evaluation of `table1ToTauCetiPos` on the four simple roots:
Table 1 indices `0` ($d$), `1` ($c$), `3` ($b$), `9` ($a$) map to `3, 2, 1, 0`. -/
theorem table1ToTauCetiPos_simple :
    table1ToTauCetiPos 0 = 3 ∧
    table1ToTauCetiPos 1 = 2 ∧
    table1ToTauCetiPos 3 = 1 ∧
    table1ToTauCetiPos 9 = 0 := by
  decide

/-- Bijection `(Bool × Fin 24) ≃ Fin 48` sending `(true, k)` to the positive `TauCeti` root index
for Table 1 entry `k` and `(false, k)` to its negative root index `+ 24`. -/
def paperRootToTauCeti : (Bool × Fin 24) ≃ Fin 48 where
  toFun p :=
    if p.1 then Fin.castAdd 24 (table1ToTauCetiPos p.2)
    else Fin.addNat (table1ToTauCetiPos p.2) 24
  invFun i :=
    if h : i.val < 24 then (true, table1ToTauCetiPos.symm ⟨i.val, h⟩)
    else (false, table1ToTauCetiPos.symm ⟨i.val - 24, by omega⟩)
  left_inv := by decide
  right_inv := by decide

/-- Positive branch of `paperRootToTauCeti`. -/
@[simp, grind =]
theorem paperRootToTauCeti_true (k : Fin 24) :
    paperRootToTauCeti (true, k) = Fin.castAdd 24 (table1ToTauCetiPos k) := by
  rfl

/-- Negative branch of `paperRootToTauCeti`. -/
@[simp, grind =]
theorem paperRootToTauCeti_false (k : Fin 24) :
    paperRootToTauCeti (false, k) = Fin.addNat (table1ToTauCetiPos k) 24 := by
  rfl

/-- Explicit computable mapping from a fundamental-weight vector `Fin 4 → ℤ` of
`f4SimplyConnectedRootDatum` to simple-root quadruple coordinates `Fin 4 → ℤ`. -/
def f4WeightToSimpleCoeffFun (w : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![2 * w 0 + 3 * w 1 + 2 * w 2 + w 3,
    3 * w 0 + 6 * w 1 + 4 * w 2 + 2 * w 3,
    4 * w 0 + 8 * w 1 + 6 * w 2 + 3 * w 3,
    2 * w 0 + 4 * w 1 + 3 * w 2 + 2 * w 3]

/-- Explicit $\mathbb{Z}$-linear isomorphism from the fundamental-weight character lattice
`Fin 4 → ℤ` of `f4SimplyConnectedRootDatum` to simple-root quadruple coordinates `Fin 4 → ℤ`
(given by the inverse of the $F_4$ Cartan matrix, which is unimodular over $\mathbb{Z}$). -/
def f4WeightToSimpleCoeff : (Fin 4 → ℤ) ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun := f4WeightToSimpleCoeffFun
  map_add' u v := by
    ext j
    fin_cases j <;> simp [f4WeightToSimpleCoeffFun, Pi.add_apply] <;> ring
  map_smul' r v := by
    ext j
    fin_cases j <;> simp [f4WeightToSimpleCoeffFun, Pi.smul_apply] <;> ring
  invFun c := ![
    2 * c 0 - c 1,
    -c 0 + 2 * c 1 - c 2,
    -2 * c 1 + 2 * c 2 - c 3,
    -c 2 + 2 * c 3]
  left_inv w := by
    ext j
    fin_cases j <;> simp [f4WeightToSimpleCoeffFun] <;> ring
  right_inv c := by
    ext j
    fin_cases j <;> simp [f4WeightToSimpleCoeffFun] <;> ring

/-- Simple-root quadruple coordinates $(\alpha, \beta, \gamma, \delta) \in \mathbb{Z}^4$ of the
`i`-th root of `f4SimplyConnectedRootDatum` with respect to `f4SimplyConnectedBase`. -/
def f4SimpleCoeff (i : Fin 48) : Fin 4 → ℤ :=
  f4WeightToSimpleCoeffFun (f4Root i)

/-- Unfolding identity for `f4SimpleCoeff` in terms of `f4SimplyConnectedRootDatum.root`. -/
theorem f4SimpleCoeff_def (i : Fin 48) :
    f4SimpleCoeff i = f4WeightToSimpleCoeff (f4SimplyConnectedRootDatum.root i) := by
  rw [f4SimplyConnectedRootDatum_root]
  rfl

/-- Every root of `f4SimplyConnectedRootDatum` expands in the simple roots `0, 1, 2, 3` with
integer coefficients `f4SimpleCoeff i`. -/
theorem f4Root_eq_sum_f4SimpleCoeff (i : Fin 48) :
    f4SimplyConnectedRootDatum.root i =
      ∑ j : Fin 4, f4SimpleCoeff i j • f4SimplyConnectedRootDatum.root (Fin.castAdd 44 j) := by
  simp only [f4SimplyConnectedRootDatum_root]
  revert i
  decide

/-- On the Table 1 positive roots, `f4SimpleCoeff` agrees with `table1Quadruple`. -/
@[simp, grind =]
theorem f4SimpleCoeff_table1ToTauCetiPos (k : Fin 24) (j : Fin 4) :
    f4SimpleCoeff (Fin.castAdd 24 (table1ToTauCetiPos k)) j = (table1Quadruple k j : ℤ) := by
  revert k j
  decide

/-- Exact formula for `f4SimplyConnectedBase.height i` as the sum of `f4SimpleCoeff i`. -/
theorem f4SimplyConnectedBase_height_eq_sum (i : Fin 48) :
    f4SimplyConnectedBase.height i = ∑ j : Fin 4, f4SimpleCoeff i j := by
  let f : Fin 48 → ℤ := fun j =>
    if h : j.val < 4 then f4SimpleCoeff i ⟨j.val, h⟩ else 0
  have hmem (j : Fin 48) : j ∈ f4SimplyConnectedBase.support ↔ j.val < 4 := by
    rw [f4SimplyConnectedBase_support, mem_f4Support]
  have hsum : f4SimplyConnectedRootDatum.root i =
      ∑ j ∈ f4SimplyConnectedBase.support, f j • f4SimplyConnectedRootDatum.root j := by
    rw [f4Root_eq_sum_f4SimpleCoeff i]
    refine Finset.sum_nbij (Fin.castAdd 44)
      (fun m _ => (hmem _).mpr m.isLt)
      (fun _ _ _ _ h => Fin.castAdd_injective 4 44 h)
      (fun j hj => by
        rw [Finset.mem_coe, hmem] at hj
        exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩)
      (fun m _ => by simp [f, m.isLt])
  rw [f4SimplyConnectedBase.height_eq_sum hsum]
  exact (Finset.sum_nbij (Fin.castAdd 44)
    (fun m _ => (hmem _).mpr m.isLt)
    (fun _ _ _ _ h => Fin.castAdd_injective 4 44 h)
    (fun j hj => by
      rw [Finset.mem_coe, hmem] at hj
      exact ⟨⟨j.val, hj⟩, Finset.mem_univ _, rfl⟩)
    (fun m _ => by simp [f, m.isLt])).symm

/-- A root index `i : Fin 48` of `f4SimplyConnectedRootDatum` is positive with respect to
`f4SimplyConnectedBase` if and only if `i.val < 24`. -/
theorem f4SimplyConnectedBase_isPos_iff_lt (i : Fin 48) :
    f4SimplyConnectedBase.IsPos i ↔ i.val < 24 := by
  rw [RootPairing.Base.isPos_iff, f4SimplyConnectedBase_height_eq_sum]
  revert i
  decide

/-- Explicit $\mathbb{Z}$-linear embedding of the character lattice `Fin 4 → ℤ` of
`f4SimplyConnectedRootDatum` into `EuclideanSpace ℝ (Fin 4)` mapping the simple roots to the
Bourbaki fundamental roots `f4FundBasis`. -/
noncomputable def f4WeightToEuclidean : (Fin 4 → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin 4) where
  toFun w := ∑ j : Fin 4, (f4WeightToSimpleCoeff w j : ℝ) • f4FundBasis j
  map_add' u v := by
    simp only [map_add, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, RingHom.id_apply, mul_smul]
    rw [← Finset.smul_sum, ← Int.cast_smul_eq_zsmul ℝ]

/-- Unfolding identity for `f4WeightToEuclidean`. -/
theorem f4WeightToEuclidean_apply (w : Fin 4 → ℤ) :
    f4WeightToEuclidean w = ∑ j : Fin 4, (f4WeightToSimpleCoeff w j : ℝ) • f4FundBasis j := by
  rfl

/-- `f4WeightToEuclidean` is injective on the character lattice `Fin 4 → ℤ`. -/
theorem f4WeightToEuclidean_injective : Function.Injective f4WeightToEuclidean := by
  intro u v h
  have hq := congr_arg f4Quadruple h
  simp only [f4WeightToEuclidean_apply, f4Quadruple_sum_smul] at hq
  apply f4WeightToSimpleCoeff.injective
  ext j
  exact Int.cast_injective (congr_fun hq j)

/-- Euclidean realization `Fin 48 → EuclideanSpace ℝ (Fin 4)` of the 48 roots of
`TauCeti.DynkinType.f4SimplyConnectedRootDatum`. -/
noncomputable def f4TauCetiEuclideanRoot (i : Fin 48) : EuclideanSpace ℝ (Fin 4) :=
  ∑ j : Fin 4, (f4SimpleCoeff i j : ℝ) • f4FundBasis j

/-- Unfolding identity for `f4TauCetiEuclideanRoot`. -/
theorem f4TauCetiEuclideanRoot_def (i : Fin 48) :
    f4TauCetiEuclideanRoot i = ∑ j : Fin 4, (f4SimpleCoeff i j : ℝ) • f4FundBasis j := by
  rfl

/-- `f4TauCetiEuclideanRoot` factors through `f4WeightToEuclidean` applied to
`f4SimplyConnectedRootDatum.root`. -/
theorem f4TauCetiEuclideanRoot_eq_weightToEuclidean (i : Fin 48) :
    f4TauCetiEuclideanRoot i = f4WeightToEuclidean (f4SimplyConnectedRootDatum.root i) := by
  rw [f4TauCetiEuclideanRoot_def, f4WeightToEuclidean_apply, ← f4SimpleCoeff_def]

/-- `f4TauCetiEuclideanRoot` is injective on `Fin 48`. -/
theorem f4TauCetiEuclideanRoot_injective : Function.Injective f4TauCetiEuclideanRoot := by
  intro i j h
  rw [f4TauCetiEuclideanRoot_eq_weightToEuclidean,
    f4TauCetiEuclideanRoot_eq_weightToEuclidean] at h
  exact f4SimplyConnectedRootDatum.root.injective (f4WeightToEuclidean_injective h)

/-- Quadruple coordinates of `f4TauCetiEuclideanRoot i` equal `(f4SimpleCoeff i : Fin 4 → ℝ)`. -/
@[simp, grind =]
theorem f4Quadruple_f4TauCetiEuclideanRoot (i : Fin 48) (j : Fin 4) :
    f4Quadruple (f4TauCetiEuclideanRoot i) j = (f4SimpleCoeff i j : ℝ) := by
  rw [f4TauCetiEuclideanRoot, f4Quadruple_sum_smul_apply]

/-- Integral root-addition relations in `f4SimplyConnectedRootDatum` are equivalent to Euclidean
vector addition of `f4TauCetiEuclideanRoot`. -/
theorem f4TauCetiEuclideanRoot_eq_add_iff (i j k : Fin 48) :
    f4TauCetiEuclideanRoot k = f4TauCetiEuclideanRoot i + f4TauCetiEuclideanRoot j ↔
      f4SimplyConnectedRootDatum.root k =
        f4SimplyConnectedRootDatum.root i + f4SimplyConnectedRootDatum.root j := by
  simp only [f4TauCetiEuclideanRoot_eq_weightToEuclidean, ← map_add]
  exact f4WeightToEuclidean_injective.eq_iff

/-- On the 24 positive roots of Table 1, `f4TauCetiEuclideanRoot` via `table1ToTauCetiPos` agrees
with `table1PosRoot`. -/
@[simp, grind =]
theorem f4TauCetiEuclideanRoot_table1ToTauCetiPos (k : Fin 24) :
    f4TauCetiEuclideanRoot (Fin.castAdd 24 (table1ToTauCetiPos k)) = table1PosRoot k := by
  apply f4Quadruple_injective
  ext j
  rw [f4Quadruple_f4TauCetiEuclideanRoot, f4SimpleCoeff_table1ToTauCetiPos,
    f4Quadruple_table1PosRoot]
  exact Int.cast_natCast _

/-- Passing to the second half `+ 24` negates `f4TauCetiEuclideanRoot`. -/
@[simp, grind =]
theorem f4TauCetiEuclideanRoot_addNat (i : Fin 24) :
    f4TauCetiEuclideanRoot (Fin.addNat i 24) = -f4TauCetiEuclideanRoot (Fin.castAdd 24 i) := by
  simp only [f4TauCetiEuclideanRoot_eq_weightToEuclidean, f4SimplyConnectedRootDatum_root,
    f4Root_addNat, map_neg]

/-- Passing to the opposite root index `f4OppositeRootIndex i` negates
`f4TauCetiEuclideanRoot i`. -/
@[simp, grind =]
theorem f4TauCetiEuclideanRoot_opposite (i : Fin 48) :
    f4TauCetiEuclideanRoot (f4OppositeRootIndex i) = -f4TauCetiEuclideanRoot i := by
  have hopp : f4SimplyConnectedRootDatum.root (f4OppositeRootIndex i) =
      -f4SimplyConnectedRootDatum.root i := by
    rw [f4OppositeRootIndex_eq_reflectionPerm, f4SimplyConnectedRootDatum.root_reflectionPerm,
      f4SimplyConnectedRootDatum.reflection_apply_self]
  rw [f4TauCetiEuclideanRoot_eq_weightToEuclidean, hopp, map_neg,
    ← f4TauCetiEuclideanRoot_eq_weightToEuclidean]

/-- `f4TauCetiEuclideanRoot` maps `Fin 48` bijectively onto `f4EuclideanRoots`. -/
theorem range_f4TauCetiEuclideanRoot_eq_f4EuclideanRoots :
    Set.range f4TauCetiEuclideanRoot = f4EuclideanRoots := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases (m := 24) (n := 24) with
    | left i₀ =>
      obtain ⟨k, rfl⟩ := table1ToTauCetiPos.surjective i₀
      rw [f4TauCetiEuclideanRoot_table1ToTauCetiPos]
      exact f4EuclideanPosRoots_subset
        (range_table1PosRoot_eq_f4EuclideanPosRoots ▸ Set.mem_range_self k)
    | right i₀ =>
      obtain ⟨k, rfl⟩ := table1ToTauCetiPos.surjective i₀
      rw [Fin.natAdd_eq_addNat, f4TauCetiEuclideanRoot_addNat,
        f4TauCetiEuclideanRoot_table1ToTauCetiPos]
      exact neg_mem_f4EuclideanRoots_of_mem_pos
        (range_table1PosRoot_eq_f4EuclideanPosRoots ▸ Set.mem_range_self k)
  · intro hv
    have hsplit : v ∈ f4EuclideanPosRoots ∨ -v ∈ f4EuclideanPosRoots := by
      rcases hv with (⟨i, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl | rfl | rfl⟩) | ⟨s, rfl⟩
      · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
      · refine Or.inr (Or.inl (Or.inl ⟨i, ?_⟩))
        abel
      · exact Or.inl (Or.inl (Or.inr ⟨i, j, hij, Or.inl rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨i, j, hij, Or.inr rfl⟩))
      · refine Or.inr (Or.inl (Or.inr ⟨i, j, hij, Or.inr ?_⟩))
        abel
      · refine Or.inr (Or.inl (Or.inr ⟨i, j, hij, Or.inl ?_⟩))
        abel
      · cases hs0 : s 0
        · refine Or.inr (Or.inr ⟨!s 1, !s 2, !s 3, ?_⟩)
          rw [Fin.sum_univ_four, hs0, ← smul_neg]
          congr 1
          ext m
          fin_cases m <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> simp
        · refine Or.inl (Or.inr ⟨s 1, s 2, s 3, ?_⟩)
          rw [Fin.sum_univ_four, hs0]
          congr 1
          simp only [ite_true, one_smul, add_assoc]
    rcases hsplit with hpos | hneg
    · rw [← range_table1PosRoot_eq_f4EuclideanPosRoots] at hpos
      obtain ⟨k, rfl⟩ := hpos
      exact ⟨Fin.castAdd 24 (table1ToTauCetiPos k), f4TauCetiEuclideanRoot_table1ToTauCetiPos k⟩
    · rw [← range_table1PosRoot_eq_f4EuclideanPosRoots] at hneg
      obtain ⟨k, hk⟩ := hneg
      refine ⟨Fin.addNat (table1ToTauCetiPos k) 24, ?_⟩
      rw [f4TauCetiEuclideanRoot_addNat, f4TauCetiEuclideanRoot_table1ToTauCetiPos, hk, neg_neg]

/-- Twice the orthonormal-basis coordinates of `f4TauCetiEuclideanRoot i` for `i : Fin 48`. -/
private def f4TauCetiTwiceCoord (i : Fin 48) : Fin 4 → ℤ :=
  ![f4SimpleCoeff i 3,
    2 * f4SimpleCoeff i 0 - f4SimpleCoeff i 3,
    -2 * f4SimpleCoeff i 0 + 2 * f4SimpleCoeff i 1 - f4SimpleCoeff i 3,
    -2 * f4SimpleCoeff i 1 + 2 * f4SimpleCoeff i 2 - f4SimpleCoeff i 3]

private theorem f4TauCetiEuclideanRoot_apply (i : Fin 48) (m : Fin 4) :
    f4TauCetiEuclideanRoot i m = (f4TauCetiTwiceCoord i m : ℝ) / 2 := by
  rw [f4TauCetiEuclideanRoot, Fin.sum_univ_four]
  fin_cases m <;>
    · simp only [f4FundBasis_apply, f4FundVec_zero, f4FundVec_one, f4FundVec_two, f4FundVec_three,
        f4FundA, f4FundB, f4FundC, f4FundD, f4TauCetiTwiceCoord, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, e_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      ring

/-- Euclidean squared length compatibility: $\langle r_i, r_i \rangle = \ell(i)$ agrees with
`TauCeti.DynkinType.f4Length i` (`1` on short roots, `2` on long roots) for all 48 roots. -/
@[grind =]
theorem inner_f4TauCetiEuclideanRoot_self (i : Fin 48) :
    ⟪f4TauCetiEuclideanRoot i, f4TauCetiEuclideanRoot i⟫ = (f4Length i : ℝ) := by
  have hlen : ∀ k : Fin 48,
      ∑ m : Fin 4, (f4TauCetiTwiceCoord k m) ^ 2 = 4 * f4Length k := by
    intro k
    rw [f4Length_def]
    revert k
    decide
  have hi := congr_arg (Int.cast (R := ℝ)) (hlen i)
  rw [Fin.sum_univ_four] at hi
  push_cast at hi
  rw [inner_eq_sum_four]
  simp only [f4TauCetiEuclideanRoot_apply]
  linarith

/-- Squared Euclidean norm `‖f4TauCetiEuclideanRoot i‖ ^ 2` equals `f4Length i`. -/
@[simp, grind =]
theorem norm_sq_f4TauCetiEuclideanRoot (i : Fin 48) :
    ‖f4TauCetiEuclideanRoot i‖ ^ 2 = (f4Length i : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_f4TauCetiEuclideanRoot_self]

/-- Symmetric invariant-form identity:
$2 \langle r_i, r_j \rangle = \langle r_i, r_j^\vee \rangle \langle r_j, r_j \rangle$. -/
theorem two_mul_inner_f4TauCetiEuclideanRoot (i j : Fin 48) :
    2 * ⟪f4TauCetiEuclideanRoot i, f4TauCetiEuclideanRoot j⟫ =
      (f4SimplyConnectedRootDatum.pairing i j : ℝ) *
        ⟪f4TauCetiEuclideanRoot j, f4TauCetiEuclideanRoot j⟫ := by
  have hdot : ∀ a b : Fin 48,
      ∑ m : Fin 4, f4TauCetiTwiceCoord a m * f4TauCetiTwiceCoord b m =
        2 * (f4Root a ⬝ᵥ f4Coroot b) * f4Length b := by
    intro a b
    rw [f4Length_def]
    revert a b
    decide
  have hij := congr_arg (Int.cast (R := ℝ)) (hdot i j)
  rw [Fin.sum_univ_four] at hij
  push_cast at hij
  rw [inner_eq_sum_four, inner_f4TauCetiEuclideanRoot_self, f4SimplyConnectedRootDatum_pairing]
  simp only [f4TauCetiEuclideanRoot_apply]
  linarith

/-- Crystallographic Cartan-pairing compatibility between the Euclidean inner product on
`f4TauCetiEuclideanRoot` and `f4SimplyConnectedRootDatum.pairing`:
$\frac{2 \langle r_i, r_j \rangle}{\langle r_j, r_j \rangle} = \langle r_i, r_j^\vee \rangle$. -/
theorem pairing_f4TauCetiEuclideanRoot (i j : Fin 48) :
    2 * ⟪f4TauCetiEuclideanRoot i, f4TauCetiEuclideanRoot j⟫ /
        ⟪f4TauCetiEuclideanRoot j, f4TauCetiEuclideanRoot j⟫ =
      (f4SimplyConnectedRootDatum.pairing i j : ℝ) := by
  have hjpos : (0 : ℝ) < ⟪f4TauCetiEuclideanRoot j, f4TauCetiEuclideanRoot j⟫ := by
    rw [inner_f4TauCetiEuclideanRoot_self]
    exact Int.cast_pos.mpr (f4Length_pos j)
  rw [div_eq_iff hjpos.ne', two_mul_inner_f4TauCetiEuclideanRoot]

/-- Height compatibility: `(f4SimplyConnectedBase.height i : ℝ)` equals the sum of the quadruple
coordinates `∑ j, f4Quadruple (f4TauCetiEuclideanRoot i) j` for every root `i : Fin 48`. -/
theorem height_f4TauCetiEuclideanRoot (i : Fin 48) :
    (f4SimplyConnectedBase.height i : ℝ) =
      ∑ j : Fin 4, f4Quadruple (f4TauCetiEuclideanRoot i) j := by
  rw [f4SimplyConnectedBase_height_eq_sum]
  simp only [f4Quadruple_f4TauCetiEuclideanRoot, Int.cast_sum]

/-- The linear order on `Fin 48` induced by the paper's lexicographic order `f4LexLt` on
`f4TauCetiEuclideanRoot`. -/
@[instance_reducible]
noncomputable def f4LexLinearOrder : LinearOrder (Fin 48) :=
  LinearOrder.lift'
    (fun i : Fin 48 => toLex (f4Quadruple (f4TauCetiEuclideanRoot i)))
    (fun _ _ h => f4TauCetiEuclideanRoot_injective (f4Quadruple_injective (toLex.injective h)))

/-- Characterization of strict inequality in `f4LexLinearOrder` via `f4LexLt`. -/
theorem f4LexLinearOrder_lt_iff (i j : Fin 48) :
    @LT.lt (Fin 48) f4LexLinearOrder.toLT i j ↔
      f4LexLt (f4TauCetiEuclideanRoot i) (f4TauCetiEuclideanRoot j) :=
  (f4LexLt_iff_toLex_lt _ _).symm

/-- Decidable integer characterization of strict inequality in `f4LexLinearOrder` via
`f4SimpleCoeff`. -/
theorem f4LexLinearOrder_lt_iff_simpleCoeff (i j : Fin 48) :
    @LT.lt (Fin 48) f4LexLinearOrder.toLT i j ↔
      toLex (f4SimpleCoeff i) < toLex (f4SimpleCoeff j) := by
  change (∃ m : Fin 4,
      (∀ n < m, f4Quadruple (f4TauCetiEuclideanRoot i) n =
        f4Quadruple (f4TauCetiEuclideanRoot j) n) ∧
      f4Quadruple (f4TauCetiEuclideanRoot i) m <
        f4Quadruple (f4TauCetiEuclideanRoot j) m) ↔
    ∃ m : Fin 4,
      (∀ n < m, f4SimpleCoeff i n = f4SimpleCoeff j n) ∧
      f4SimpleCoeff i m < f4SimpleCoeff j m
  simp only [f4Quadruple_f4TauCetiEuclideanRoot, Int.cast_inj, Int.cast_lt]

/-- On the 24 positive roots of Table 1, `f4LexLinearOrder` matches the natural index order
`k₁ < k₂` on `Fin 24`. -/
@[simp, grind =]
theorem f4LexLinearOrder_table1ToTauCetiPos_lt_iff (k₁ k₂ : Fin 24) :
    @LT.lt (Fin 48) f4LexLinearOrder.toLT
      (Fin.castAdd 24 (table1ToTauCetiPos k₁))
      (Fin.castAdd 24 (table1ToTauCetiPos k₂)) ↔ k₁ < k₂ := by
  rw [f4LexLinearOrder_lt_iff, f4TauCetiEuclideanRoot_table1ToTauCetiPos,
    f4TauCetiEuclideanRoot_table1ToTauCetiPos]
  refine ⟨fun h => ?_, fun h => table1PosRoot_strictMono_f4LexLt h⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact hlt
  · exact (f4LexLt_irrefl _ h).elim
  · exact (f4LexLt_irrefl _ (f4LexLt_trans h (table1PosRoot_strictMono_f4LexLt hgt))).elim

/-- A root `i : Fin 48` is positive with respect to `f4SimplyConnectedBase` if and only if
$0 \prec r_i$ in the Euclidean lexicographic order. -/
theorem f4SimplyConnectedBase_isPos_iff_f4LexLt_zero (i : Fin 48) :
    f4SimplyConnectedBase.IsPos i ↔ f4LexLt 0 (f4TauCetiEuclideanRoot i) := by
  rw [f4SimplyConnectedBase_isPos_iff_lt, f4LexLt_iff_toLex_lt, f4Quadruple_zero]
  change i.val < 24 ↔
    ∃ m : Fin 4,
      (∀ n < m, (0 : ℝ) = f4Quadruple (f4TauCetiEuclideanRoot i) n) ∧
      (0 : ℝ) < f4Quadruple (f4TauCetiEuclideanRoot i) m
  simp only [f4Quadruple_f4TauCetiEuclideanRoot, eq_comm (a := (0 : ℝ)), Int.cast_eq_zero,
    Int.cast_pos]
  revert i
  decide

/-- Type synonym of `Fin 48` equipped with the `LinearOrder` instance `f4LexLinearOrder` induced
by the paper's lexicographic root order $\prec$. -/
@[expose] def F4LexIndex : Type := Fin 48

/-- `LinearOrder` instance on `F4LexIndex` given by `f4LexLinearOrder`. -/
noncomputable instance instLinearOrderF4LexIndex : LinearOrder F4LexIndex :=
  f4LexLinearOrder

/-- `Fintype` instance on `F4LexIndex`. -/
instance instFintypeF4LexIndex : Fintype F4LexIndex :=
  inferInstanceAs (Fintype (Fin 48))

/-- The paper's lexicographic order `f4LexLinearOrder` on `Fin 48` is an additive root order
(`TauCeti.IsAdditiveRootOrder`) for `f4SimplyConnectedRootDatum` and `f4SimplyConnectedBase`. -/
theorem isAdditiveRootOrder_f4LexLinearOrder :
    @IsAdditiveRootOrder (Fin 48) ℤ (Fin 4 → ℤ) (Fin 4 → ℤ) _ _ _ _ _ _
      f4SimplyConnectedRootDatum f4LexLinearOrder f4SimplyConnectedBase := by
  let _ : LinearOrder (Fin 48) := f4LexLinearOrder
  exact
    { lt_of_root_eq_add := fun {i j k} _hi hj hk => by
        rw [f4LexLinearOrder_lt_iff]
        have hj0 : f4LexLt 0 (f4TauCetiEuclideanRoot j) :=
          (f4SimplyConnectedBase_isPos_iff_f4LexLt_zero j).mp hj
        have hadd : f4TauCetiEuclideanRoot k =
            f4TauCetiEuclideanRoot i + f4TauCetiEuclideanRoot j :=
          (f4TauCetiEuclideanRoot_eq_add_iff i j k).mpr hk
        simpa [hadd] using f4LexLt_add_left (f4TauCetiEuclideanRoot i) hj0 }

end Papers.arxiv_2312_03439
