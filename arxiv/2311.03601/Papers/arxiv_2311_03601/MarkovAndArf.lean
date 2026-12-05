module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, "A binary invariant of matrix
   mutation", arXiv:2311.03601, https://arxiv.org/abs/2311.03601v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ClusterAlgebra.Pentagon
public import PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion
public import PaperLib.KnotTheory.SeifertMatrix.ArfInvariant
public import Papers.arxiv_2311_03601.Invariance

import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Comparison of $\delta$ with the Markov Constant and Arf Invariant

Formalization of Sections 3.3 and 3.4 (`main.tex:841–886`) of Roger Casals, *A binary invariant
of matrix mutation* (`arXiv:2311.03601v1`):

1. **Section 3.3**: `rankThreeMatrix`, companion determinant,
   literal `paperMarkovInvariant` (disproved by
   `not_paperMarkovInvariant_mutate_markovExchangeMatrix` and
   `not_paperMarkovInvariant_perm_rankThree`), and repaired `markovConstant` (mod-`4` congruence,
   mutation and permutation invariance).
2. **Section 3.4**: `HasArfQuadraticRefinement`, rank-`4` restrictions of `arfExB`/`arfExB'`,
   symplectic bases `arfBasisB`/`arfBasisB'`, lifted $\mathbb{Z}$-identities, and
   $\mathrm{Arf}(B) = \mathrm{Arf}(B') = 1$ with $\delta(B) = 2 \neq 0 = \delta(B')$.

## Main declarations

- `Papers.arxiv_2311_03601.rankThreeMatrix`,
  `Papers.arxiv_2311_03601.eq_rankThreeMatrix_of_skew`,
  `Papers.arxiv_2311_03601.det_quasiCartanCompanion_rankThreeMatrix`: general $3 \times 3$
  skew-symmetric parametrization and determinant of its quasi-Cartan companion.
- `Papers.arxiv_2311_03601.markovTripleConst`,
  `Papers.arxiv_2311_03601.paperMarkovInvariant`,
  `Papers.arxiv_2311_03601.deltaInvariant_eq_two_mul_paperMarkovInvariant`,
  `Papers.arxiv_2311_03601.not_paperMarkovInvariant_mutate_markovExchangeMatrix`,
  `Papers.arxiv_2311_03601.not_paperMarkovInvariant_perm_rankThree`: literal formula `C(B)` from
  `main.tex:847` and counterexamples showing failure of mutation and permutation invariance.
- `Papers.arxiv_2311_03601.markovConstant`,
  `Papers.arxiv_2311_03601.deltaInvariant_eq_two_mul_markovConstant`,
  `Papers.arxiv_2311_03601.markovConstant_permCongr`,
  `Papers.arxiv_2311_03601.markovConstant_matrixMutate`,
  `Papers.arxiv_2311_03601.markovConstant_eq_of_mutationEquiv`: repaired mutation- and
  permutation-invariant rank-$3$ Markov constant.
- `Papers.arxiv_2311_03601.arfExB`, `Papers.arxiv_2311_03601.arfExB'`,
  `Papers.arxiv_2311_03601.HasArfQuadraticRefinement`,
  `Papers.arxiv_2311_03601.seifertModTwoQuad_unipotentCompanion_hasArfQuadraticRefinement`,
  `Papers.arxiv_2311_03601.unique_hasArfQuadraticRefinement`,
  `Papers.arxiv_2311_03601.seifertModTwoQuad_unipotentCompanion_submatrix`,
  `Papers.arxiv_2311_03601.arfBasisB`, `Papers.arxiv_2311_03601.arfBasisB'`,
  `Papers.arxiv_2311_03601.arfVecB_symplectic`, `Papers.arxiv_2311_03601.arfVecB'_symplectic`,
  `Papers.arxiv_2311_03601.seifertArfInvariant_arfExB`,
  `Papers.arxiv_2311_03601.seifertArfInvariant_arfExB'`,
  `Papers.arxiv_2311_03601.arfExB_arfExB'_arf_eq_one_delta_ne`: Section 3.4 Arf invariant
  formalization and comparison separating `arfExB` and `arfExB'`.

## Source correspondence

- `arXiv:2311.03601v1`, Section 3.3 (`\label{sssec:compare_Markov}`, `main.tex:841–849`):
  `rankThreeMatrix`, `det_quasiCartanCompanion_rankThreeMatrix`, `markovTripleConst`,
  `paperMarkovInvariant`, `deltaInvariant_eq_two_mul_paperMarkovInvariant`, `markovConstant`,
  `deltaInvariant_eq_two_mul_markovConstant`, `markovConstant_permCongr`,
  `markovConstant_matrixMutate`, `markovConstant_eq_of_mutationEquiv`.
- `arXiv:2311.03601v1`, Section 3.4 (`main.tex:851–886`): `arfExB`, `arfExB'`,
  `HasArfQuadraticRefinement`, `seifertModTwoQuad_unipotentCompanion_hasArfQuadraticRefinement`,
  `unique_hasArfQuadraticRefinement`, `seifertModTwoQuad_unipotentCompanion_submatrix`,
  `arfEmbB`, `arfEmbB'`, `arfExB_ratRank_eq_four`, `arfExB'_ratRank_eq_four`,
  `arfBasisB`, `arfBasisB'`, `toMatrix_arfBasisB`, `toMatrix_arfBasisB'`,
  `arfVecB_symplectic`, `arfVecB'_symplectic`, `seifertArfInvariant_arfExB`,
  `seifertArfInvariant_arfExB'`, `arfExB_arfExB'_arf_eq_one_delta_ne`.

## Formalization Notes

- Section 3.3 (`main.tex:847`): raw signed `(B_{01}, B_{02}, -B_{12})` vs `(B_{01}, B_{02}, B_{12})`
  in `paperMarkovInvariant` fails mutation/permutation invariance
  (`not_paperMarkovInvariant_mutate_markovExchangeMatrix`,
  `not_paperMarkovInvariant_perm_rankThree`);
  `markovConstant` restores both via `|B_{01} B_{02} B_{12}|`.
-/

public section
namespace Papers.arxiv_2311_03601
open Matrix

/-! ### 1. Section 3.3: Comparison to the Markov Constant in Rank 3 -/
section MarkovConstant

/-- Rank-$3$ skew-symmetric integer matrix parametrized by $(p, q, r) \in \mathbb{Z}^3$. -/
def rankThreeMatrix (p q r : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, p, q], ![-p, 0, r], ![-q, -r, 0]]
theorem rankThreeMatrix_def (p q r : ℤ) :
    rankThreeMatrix p q r = Matrix.of ![![0, p, q], ![-p, 0, r], ![-q, -r, 0]] := (rfl)
@[simp, grind =] theorem rankThreeMatrix_apply (p q r : ℤ) (i j : Fin 3) :
    rankThreeMatrix p q r i j = ![![0, p, q], ![-p, 0, r], ![-q, -r, 0]] i j := (rfl)

/-- Every `rankThreeMatrix p q r` is skew-symmetric. -/
theorem rankThreeMatrix_transpose_eq_neg (p q r : ℤ) :
    (rankThreeMatrix p q r)ᵀ = -rankThreeMatrix p q r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma skew_diag_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) (i : Fin n) :
    B i i = 0 := by
  have h := congrFun (congrFun hB i) i; simp only [transpose_apply, Matrix.neg_apply] at h; omega

private lemma skew_entry {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) (i j : Fin n) :
    B j i = -B i j := by simpa using congrFun (congrFun hB i) j

/-- Every $3 \times 3$ skew-symmetric integer matrix equals
`rankThreeMatrix (B 0 1) (B 0 2) (B 1 2)`. -/
theorem eq_rankThreeMatrix_of_skew {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : Bᵀ = -B) :
    B = rankThreeMatrix (B 0 1) (B 0 2) (B 1 2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [skew_diag_zero hB, skew_entry hB 0 1, skew_entry hB 0 2, skew_entry hB 1 2]

/-- Direct computation (`main.tex:848`):
$\det(\mathfrak{S}(B)) = 2pqr - 2p^2 - 2q^2 - 2r^2 + 8$. -/
theorem det_quasiCartanCompanion_rankThreeMatrix (p q r : ℤ) :
    (quasiCartanCompanion (rankThreeMatrix p q r)).det =
      2 * p * q * r - 2 * p ^ 2 - 2 * q ^ 2 - 2 * r ^ 2 + 8 := by
  rw [Matrix.det_fin_three]; simp [quasiCartanCompanion_apply, rankThreeMatrix_apply]; ring

/-- The Markov cubic polynomial $C(p, q, r) = p^2 + q^2 + r^2 - pqr$ (`main.tex:847`). -/
def markovTripleConst (p q r : ℤ) : ℤ := p ^ 2 + q ^ 2 + r ^ 2 - p * q * r
theorem markovTripleConst_def (p q r : ℤ) :
    markovTripleConst p q r = p ^ 2 + q ^ 2 + r ^ 2 - p * q * r := (rfl)

/-- Literal signed rank-$3$ formula `C(B)` printed in `main.tex:847`. -/
noncomputable def paperMarkovInvariant (B : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  @ite _ (TauCeti.IsAcyclicDiagram B) (Classical.propDecidable _)
    (markovTripleConst (B 0 1) (B 0 2) (-B 1 2)) (markovTripleConst (B 0 1) (B 0 2) (B 1 2))
theorem paperMarkovInvariant_def (B : Matrix (Fin 3) (Fin 3) ℤ) :
    paperMarkovInvariant B = @ite _ (TauCeti.IsAcyclicDiagram B) (Classical.propDecidable _)
      (markovTripleConst (B 0 1) (B 0 2) (-B 1 2))
      (markovTripleConst (B 0 1) (B 0 2) (B 1 2)) := (rfl)

/-- Evaluation of `paperMarkovInvariant B` when the quiver of `B` is acyclic. -/
theorem paperMarkovInvariant_of_isAcyclic {B : Matrix (Fin 3) (Fin 3) ℤ}
    (h : TauCeti.IsAcyclicDiagram B) :
    paperMarkovInvariant B = markovTripleConst (B 0 1) (B 0 2) (-B 1 2) := by
  classical
  rw [paperMarkovInvariant_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Evaluation of `paperMarkovInvariant B` when the quiver of `B` has a directed cycle. -/
theorem paperMarkovInvariant_of_not_isAcyclic {B : Matrix (Fin 3) (Fin 3) ℤ}
    (h : ¬ TauCeti.IsAcyclicDiagram B) :
    paperMarkovInvariant B = markovTripleConst (B 0 1) (B 0 2) (B 1 2) := by
  classical
  rw [paperMarkovInvariant_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy h]

private lemma zmod_four_two_mul_eq_of_even {a b : ℤ} (h : (2 : ℤ) ∣ a - b) :
    (2 * a : ZMod 4) = (2 * b : ZMod 4) := by
  obtain ⟨k, hk⟩ := h
  rw [show a = b + 2 * k by omega]; push_cast
  rw [show (2 : ZMod 4) * (b + 2 * k) = 2 * b + 4 * k by ring,
    show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero]

/-- Modulo-`4` congruence `δ(rankThreeMatrix p q r) = 2 * markovTripleConst p q r`. -/
theorem deltaInvariant_rankThree (p q r : ℤ) :
    deltaInvariant (rankThreeMatrix p q r) = (2 * markovTripleConst p q r : ZMod 4) := by
  have h : (2 * p * q * r - 2 * p ^ 2 - 2 * q ^ 2 - 2 * r ^ 2 + 8 : ℤ) =
      2 * (p ^ 2 + q ^ 2 + r ^ 2 - p * q * r) +
        4 * (p * q * r - p ^ 2 - q ^ 2 - r ^ 2 + 2) := by ring
  rw [deltaInvariant_def, det_quasiCartanCompanion_rankThreeMatrix, markovTripleConst_def, h]
  push_cast; rw [show (4 : ZMod 4) = 0 by decide, zero_mul, add_zero]

/-- Congruence $\delta(B) \equiv 2 \cdot C_{\mathrm{paper}}(B) \pmod 4$ (`main.tex:849`). -/
theorem deltaInvariant_eq_two_mul_paperMarkovInvariant {B : Matrix (Fin 3) (Fin 3) ℤ}
    (hB : Bᵀ = -B) : deltaInvariant B = (2 * paperMarkovInvariant B : ZMod 4) := by
  have hrank : deltaInvariant B = (2 * markovTripleConst (B 0 1) (B 0 2) (B 1 2) : ZMod 4) := by
    conv_lhs => rw [eq_rankThreeMatrix_of_skew hB]
    exact deltaInvariant_rankThree (B 0 1) (B 0 2) (B 1 2)
  rw [hrank]; by_cases ha : TauCeti.IsAcyclicDiagram B
  · rw [paperMarkovInvariant_of_isAcyclic ha]
    exact zmod_four_two_mul_eq_of_even
      ⟨-(B 0 1 * B 0 2 * B 1 2), by rw [markovTripleConst_def, markovTripleConst_def]; ring⟩
  · rw [paperMarkovInvariant_of_not_isAcyclic ha]

private lemma isAcyclicDiagram_fin3_iff {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : Bᵀ = -B) :
    TauCeti.IsAcyclicDiagram B ↔
      ¬ ((0 < B 0 1 ∧ 0 < B 1 2 ∧ B 0 2 < 0) ∨ (0 < B 0 2 ∧ B 1 2 < 0 ∧ B 0 1 < 0)) := by
  have hdiag := skew_diag_zero hB; have hskew := skew_entry hB; constructor
  · intro ha hcyc; rw [TauCeti.isAcyclicDiagram_iff] at ha
    rcases hcyc with ⟨h01, h12, h02⟩ | ⟨h02, h12, h01⟩
    · exact ha 0 (.tail (.tail (.single h01) h12) (by change 0 < B 2 0; rw [hskew 0 2]; omega))
    · exact ha 0 (.tail (.tail (.single h02) (by change 0 < B 2 1; rw [hskew 1 2]; omega))
        (by change 0 < B 1 0; rw [hskew 0 1]; omega))
  · intro hnocyc; rw [TauCeti.isAcyclicDiagram_iff]
    have hno3 : ¬ ∃ u w v x : Fin 3, TauCeti.HasDiagramArrow B u w ∧
        TauCeti.HasDiagramArrow B w v ∧ TauCeti.HasDiagramArrow B v x := by
      rintro ⟨u, w, v, x, huw, hwv, hvx⟩; simp only [TauCeti.hasDiagramArrow_iff] at huw hwv hvx
      have h0 := hdiag 0; have h1 := hdiag 1; have h2 := hdiag 2
      have h10 := hskew 0 1; have h20 := hskew 0 2; have h21 := hskew 1 2
      have hfin3 : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
      rcases hfin3 u with rfl | rfl | rfl <;> rcases hfin3 w with rfl | rfl | rfl <;>
        rcases hfin3 v with rfl | rfl | rfl <;> rcases hfin3 x with rfl | rfl | rfl <;>
        exact hnocyc (by omega)
    have hreach : ∀ u v : Fin 3, Relation.TransGen (TauCeti.HasDiagramArrow B) u v →
        u ≠ v ∧ (TauCeti.HasDiagramArrow B u v ∨
          ∃ w : Fin 3, TauCeti.HasDiagramArrow B u w ∧ TauCeti.HasDiagramArrow B w v) :=
      fun u v htr ↦ by
        induction htr with
        | @single b huv =>
          exact ⟨fun h ↦ by rw [h, TauCeti.hasDiagramArrow_iff, hdiag] at huv; omega, Or.inl huv⟩
        | @tail b c _ hbc ih =>
          rcases ih.2 with hab | ⟨w, huw, hwb⟩
          · exact ⟨fun h ↦ by
              subst h; simp only [TauCeti.hasDiagramArrow_iff] at hab hbc
              rw [hskew u b] at hbc; omega, Or.inr ⟨b, hab, hbc⟩⟩
          · exact absurd ⟨u, w, b, c, huw, hwb, hbc⟩ hno3
    exact fun i hi ↦ (hreach i i hi).1 rfl

/-- Repaired mutation- and permutation-invariant rank-$3$ Markov constant:
$C(B) = B_{01}^2 + B_{02}^2 + B_{12}^2 \pm |B_{01} B_{02} B_{12}|$. -/
noncomputable def markovConstant (B : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2 +
    @ite _ (TauCeti.IsAcyclicDiagram B) (Classical.propDecidable _)
      (|B 0 1 * B 0 2 * B 1 2|) (-|B 0 1 * B 0 2 * B 1 2|)
theorem markovConstant_def (B : Matrix (Fin 3) (Fin 3) ℤ) :
    markovConstant B = B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2 +
      @ite _ (TauCeti.IsAcyclicDiagram B) (Classical.propDecidable _)
        (|B 0 1 * B 0 2 * B 1 2|) (-|B 0 1 * B 0 2 * B 1 2|) := (rfl)

/-- Evaluation of `markovConstant B` when the quiver of `B` is acyclic. -/
theorem markovConstant_of_isAcyclic {B : Matrix (Fin 3) (Fin 3) ℤ}
    (h : TauCeti.IsAcyclicDiagram B) :
    markovConstant B = B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2 + |B 0 1 * B 0 2 * B 1 2| := by
  classical
  rw [markovConstant_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- Evaluation of `markovConstant B` when the quiver of `B` has a directed cycle. -/
theorem markovConstant_of_not_isAcyclic {B : Matrix (Fin 3) (Fin 3) ℤ}
    (h : ¬ TauCeti.IsAcyclicDiagram B) :
    markovConstant B = B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2 - |B 0 1 * B 0 2 * B 1 2| := by
  classical
  rw [markovConstant_def, ite_eq_right_iff.mpr fun hy ↦ absurd hy h, sub_eq_add_neg]

/-- Congruence $\delta(B) \equiv 2 \cdot \mathrm{markovConstant}(B) \pmod 4$. -/
theorem deltaInvariant_eq_two_mul_markovConstant {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : Bᵀ = -B) :
    deltaInvariant B = (2 * markovConstant B : ZMod 4) := by
  classical
  rw [deltaInvariant_eq_two_mul_paperMarkovInvariant hB]
  rcases abs_cases (B 0 1 * B 0 2 * B 1 2) with ⟨habs, _⟩ | ⟨habs, _⟩
  · by_cases ha : TauCeti.IsAcyclicDiagram B
    · rw [paperMarkovInvariant_of_isAcyclic ha, markovConstant_of_isAcyclic ha]
      exact zmod_four_two_mul_eq_of_even ⟨0, by rw [markovTripleConst_def, habs]; ring⟩
    · rw [paperMarkovInvariant_of_not_isAcyclic ha, markovConstant_of_not_isAcyclic ha]
      exact zmod_four_two_mul_eq_of_even ⟨0, by rw [markovTripleConst_def, habs]; ring⟩
  · by_cases ha : TauCeti.IsAcyclicDiagram B
    · rw [paperMarkovInvariant_of_isAcyclic ha, markovConstant_of_isAcyclic ha]
      exact zmod_four_two_mul_eq_of_even
        ⟨B 0 1 * B 0 2 * B 1 2, by rw [markovTripleConst_def, habs]; ring⟩
    · rw [paperMarkovInvariant_of_not_isAcyclic ha, markovConstant_of_not_isAcyclic ha]
      exact zmod_four_two_mul_eq_of_even
        ⟨-(B 0 1 * B 0 2 * B 1 2), by rw [markovTripleConst_def, habs]; ring⟩

private lemma permMatrix_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    (Equiv.Perm.permMatrix ℤ σ * A * (Equiv.Perm.permMatrix ℤ σ)ᵀ) i j = A (σ i) (σ j) := by
  rw [Matrix.transpose_permMatrix, Matrix.mul_apply, Finset.sum_eq_single (σ j)
    (fun x _ h ↦ by
      have hx : σ.symm x ≠ j := fun e ↦ h (by simpa using congrArg σ e)
      simp [PEquiv.toMatrix_apply, hx])
    (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.mul_apply, Finset.sum_eq_single (σ i)
    (fun x _ h ↦ by simp [PEquiv.toMatrix_apply, h.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [PEquiv.toMatrix_apply]

private lemma isAcyclicDiagram_permCongr (σ : Equiv.Perm (Fin 3)) (B : Matrix (Fin 3) (Fin 3) ℤ) :
    TauCeti.IsAcyclicDiagram (Equiv.Perm.permMatrix ℤ σ * B * (Equiv.Perm.permMatrix ℤ σ)ᵀ) ↔
      TauCeti.IsAcyclicDiagram B := by
  let B' := Equiv.Perm.permMatrix ℤ σ * B * (Equiv.Perm.permMatrix ℤ σ)ᵀ
  have hmap : ∀ {A₁ A₂ : Matrix (Fin 3) (Fin 3) ℤ} (f : Fin 3 → Fin 3),
      (∀ x y, TauCeti.HasDiagramArrow A₁ x y → TauCeti.HasDiagramArrow A₂ (f x) (f y)) →
      ∀ {x y}, Relation.TransGen (TauCeti.HasDiagramArrow A₁) x y →
        Relation.TransGen (TauCeti.HasDiagramArrow A₂) (f x) (f y) := by
    intro A₁ A₂ f hf x y h
    induction h with
    | single hab => exact .single (hf _ _ hab)
    | tail _ hbc ih => exact .tail ih (hf _ _ hbc)
  have harr : ∀ i j : Fin 3,
      TauCeti.HasDiagramArrow B' i j ↔ TauCeti.HasDiagramArrow B (σ i) (σ j) := fun i j ↦ by
    simp only [B', TauCeti.hasDiagramArrow_iff, permMatrix_conj_apply]
  simp only [TauCeti.isAcyclicDiagram_iff]
  exact ⟨fun h k hk ↦ h (σ.symm k)
      (hmap σ.symm (fun _ _ hxy ↦ (harr _ _).mpr (by simpa using hxy)) hk),
    fun h i hi ↦ h (σ i) (hmap σ (fun x y hxy ↦ (harr x y).mp hxy) hi)⟩

private lemma permCongr_skew {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.permMatrix ℤ σ * B * (Equiv.Perm.permMatrix ℤ σ)ᵀ)ᵀ =
      -(Equiv.Perm.permMatrix ℤ σ * B * (Equiv.Perm.permMatrix ℤ σ)ᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]

/-- Simultaneous permutation congruence preserves `markovConstant`. -/
theorem markovConstant_permCongr {B P : Matrix (Fin 3) (Fin 3) ℤ} (hB : Bᵀ = -B)
    (hP : IsPermMatrix P) : markovConstant (P * B * Pᵀ) = markovConstant B := by
  obtain ⟨σ, rfl⟩ := hP
  let B' := Equiv.Perm.permMatrix ℤ σ * B * (Equiv.Perm.permMatrix ℤ σ)ᵀ
  have hB' : B'ᵀ = -B' := permCongr_skew hB σ
  have hsq : B' 0 1 ^ 2 + B' 0 2 ^ 2 + B' 1 2 ^ 2 = B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2 := by
    have hs : ∀ {A : Matrix (Fin 3) (Fin 3) ℤ}, Aᵀ = -A →
        ∑ i : Fin 3, ∑ j : Fin 3, A i j ^ 2 =
          2 * (A 0 1 ^ 2 + A 0 2 ^ 2 + A 1 2 ^ 2) := fun hA ↦ by
      simp only [Fin.sum_univ_three, skew_diag_zero hA, skew_entry hA 0 1,
        skew_entry hA 0 2, skew_entry hA 1 2]; ring
    have h2 : 2 * (B' 0 1 ^ 2 + B' 0 2 ^ 2 + B' 1 2 ^ 2) =
        2 * (B 0 1 ^ 2 + B 0 2 ^ 2 + B 1 2 ^ 2) := by
      rw [← hs hB', ← hs hB]
      dsimp only [B']; simp_rw [permMatrix_conj_apply]
      exact Fintype.sum_equiv σ _ _ fun _ ↦ Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    omega
  have habs : |B' 0 1 * B' 0 2 * B' 1 2| = |B 0 1 * B 0 2 * B 1 2| := by
    have hp : ∀ {A : Matrix (Fin 3) (Fin 3) ℤ}, Aᵀ = -A →
        (∏ i : Fin 3, ∏ j : Fin 3, if i = j then (1 : ℤ) else |A i j|) =
          |A 0 1 * A 0 2 * A 1 2| ^ 2 := fun hA ↦ by
      have hne : (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 0 ∧
          (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
      simp only [Fin.prod_univ_three, ite_true, one_mul, mul_one, hne, ite_false,
        skew_entry hA 0 1, skew_entry hA 0 2, skew_entry hA 1 2, abs_neg, abs_mul]; ring
    have hsqabs : |B' 0 1 * B' 0 2 * B' 1 2| ^ 2 = |B 0 1 * B 0 2 * B 1 2| ^ 2 := by
      rw [← hp hB', ← hp hB]
      dsimp only [B']
      have hterm : ∀ i j : Fin 3,
          (if i = j then (1 : ℤ) else
            |(Equiv.Perm.permMatrix ℤ σ * B * (Equiv.Perm.permMatrix ℤ σ)ᵀ) i j|) =
          if σ i = σ j then 1 else |B (σ i) (σ j)| := fun i j ↦ by
        simp only [permMatrix_conj_apply, σ.injective.eq_iff]
      simp_rw [hterm]
      exact Fintype.prod_equiv σ _ _ fun _ ↦ Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    nlinarith [abs_nonneg (B' 0 1 * B' 0 2 * B' 1 2), abs_nonneg (B 0 1 * B 0 2 * B 1 2)]
  change markovConstant B' = markovConstant B
  by_cases ha : TauCeti.IsAcyclicDiagram B
  · rw [markovConstant_of_isAcyclic ((isAcyclicDiagram_permCongr σ B).mpr ha),
      markovConstant_of_isAcyclic ha, hsq, habs]
  · rw [markovConstant_of_not_isAcyclic (fun h ↦ ha ((isAcyclicDiagram_permCongr σ B).mp h)),
      markovConstant_of_not_isAcyclic ha, hsq, habs]

private lemma markovConstant_rankThree (p q r : ℤ) :
    markovConstant (rankThreeMatrix p q r) = p ^ 2 + q ^ 2 + r ^ 2 +
      if ¬ ((0 < p ∧ 0 < r ∧ q < 0) ∨ (0 < q ∧ r < 0 ∧ p < 0)) then |p * q * r|
      else -|p * q * r| := by
  have hiff := isAcyclicDiagram_fin3_iff (rankThreeMatrix_transpose_eq_neg p q r)
  simp only [rankThreeMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hiff
  by_cases h : ¬ ((0 < p ∧ 0 < r ∧ q < 0) ∨ (0 < q ∧ r < 0 ∧ p < 0))
  · rw [markovConstant_of_isAcyclic (hiff.mpr h), ite_eq_left_iff.mpr fun hn ↦ absurd h hn]; simp
  · rw [markovConstant_of_not_isAcyclic (mt hiff.mp h),
      ite_eq_right_iff.mpr fun hy ↦ absurd hy h, sub_eq_add_neg]; simp

private lemma markov_mut_pos_neg {a b c : ℤ} (ha : 0 < a) (hb : b < 0) :
    (c + a * b) ^ 2 + (if ¬ (c + a * b < 0) then |(-a) * (-b) * (c + a * b)|
        else -|(-a) * (-b) * (c + a * b)|) =
      c ^ 2 + (if ¬ (0 < c) then |a * b * c| else -|a * b * c|) := by
  have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
  have hL : (if ¬ (c + a * b < 0) then |(-a) * (-b) * (c + a * b)|
      else -|(-a) * (-b) * (c + a * b)|) = -(a * b * (c + a * b)) := by
    rw [show (-a) * (-b) * (c + a * b) = a * b * (c + a * b) by ring]
    rcases le_or_gt 0 (c + a * b) with hc' | hc'
    · rw [ite_eq_left (not_lt.mpr hc'), abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hab.le hc')]
    · rw [ite_eq_right (not_not.mpr hc'), abs_of_pos (mul_pos_of_neg_of_neg hab hc')]
  have hR : (if ¬ (0 < c) then |a * b * c| else -|a * b * c|) = a * b * c := by
    rcases le_or_gt c 0 with hc | hc
    · rw [ite_eq_left (not_lt.mpr hc),
        abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hab.le hc)]
    · rw [ite_eq_right (not_not.mpr hc), abs_of_neg (mul_neg_of_neg_of_pos hab hc), neg_neg]
  rw [hL, hR]; ring

private lemma markov_mut_neg_pos {a b c : ℤ} (ha : a < 0) (hb : 0 < b) :
    (c - a * b) ^ 2 +
        (if ¬ ((0 < -a ∧ 0 < c - a * b ∧ -b < 0) ∨ (0 < -b ∧ c - a * b < 0 ∧ -a < 0))
          then |(-a) * (-b) * (c - a * b)| else -|(-a) * (-b) * (c - a * b)|) =
      c ^ 2 + (if ¬ ((0 < a ∧ 0 < c ∧ b < 0) ∨ (0 < b ∧ c < 0 ∧ a < 0))
        then |a * b * c| else -|a * b * c|) := by
  have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
  have hL : (if ¬ ((0 < -a ∧ 0 < c - a * b ∧ -b < 0) ∨
        (0 < -b ∧ c - a * b < 0 ∧ -a < 0))
      then |(-a) * (-b) * (c - a * b)| else -|(-a) * (-b) * (c - a * b)|) =
        a * b * (c - a * b) := by
    rw [show (-a) * (-b) * (c - a * b) = a * b * (c - a * b) by ring]
    rcases le_or_gt (c - a * b) 0 with hc' | hc'
    · rw [ite_eq_left (by omega), abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos hab.le hc')]
    · rw [ite_eq_right (by omega), abs_of_neg (mul_neg_of_neg_of_pos hab hc'), neg_neg]
  have hR : (if ¬ ((0 < a ∧ 0 < c ∧ b < 0) ∨ (0 < b ∧ c < 0 ∧ a < 0))
      then |a * b * c| else -|a * b * c|) = -(a * b * c) := by
    rcases le_or_gt 0 c with hc | hc
    · rw [ite_eq_left (by omega), abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hab.le hc)]
    · rw [ite_eq_right (by omega), abs_of_pos (mul_pos_of_neg_of_neg hab hc)]
  rw [hL, hR]; ring

private lemma markov_mut_step_helper (a b c : ℤ) :
    let c' := c + max (-a) 0 * max b 0 - max a 0 * max (-b) 0
    a ^ 2 + b ^ 2 + c' ^ 2 +
        (if ¬ ((0 < -a ∧ 0 < c' ∧ -b < 0) ∨ (0 < -b ∧ c' < 0 ∧ -a < 0))
          then |(-a) * (-b) * c'| else -|(-a) * (-b) * c'|) =
      a ^ 2 + b ^ 2 + c ^ 2 +
        (if ¬ ((0 < a ∧ 0 < c ∧ b < 0) ∨ (0 < b ∧ c < 0 ∧ a < 0))
          then |a * b * c| else -|a * b * c|) := by
  intro c'
  by_cases ha0 : a = 0; · subst ha0; simp [c']
  by_cases hb0 : b = 0; · subst hb0; simp [c']
  rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
  · have hc' : c' = c := by dsimp only [c']; rw [max_eq_right hb.le, max_eq_right ha.le]; ring
    rw [hc', ite_eq_left (by omega), ite_eq_left (by omega), neg_mul_neg]
  · have hc' : c' = c - a * b := by
      dsimp only [c']; rw [max_eq_left (neg_nonneg.mpr ha.le), max_eq_left hb.le,
        max_eq_right ha.le, max_eq_right (neg_nonpos.mpr hb.le)]; ring
    rw [hc']
    linear_combination markov_mut_neg_pos ha hb (c := c)
  · have hc' : c' = c + a * b := by
      dsimp only [c']; rw [max_eq_right (neg_nonpos.mpr ha.le), max_eq_right hb.le,
        max_eq_left ha.le, max_eq_left (neg_nonneg.mpr hb.le)]; ring
    have hcond1 :
        (¬ ((0 < -a ∧ 0 < c' ∧ -b < 0) ∨ (0 < -b ∧ c' < 0 ∧ -a < 0))) ↔ ¬ (c' < 0) :=
      not_congr ⟨fun h ↦ by rcases h with ⟨h1, _⟩ | ⟨_, h2, _⟩ <;> omega,
        fun h ↦ Or.inr ⟨by omega, h, by omega⟩⟩
    have hcond2 :
        (¬ ((0 < a ∧ 0 < c ∧ b < 0) ∨ (0 < b ∧ c < 0 ∧ a < 0))) ↔ ¬ (0 < c) :=
      not_congr ⟨fun h ↦ by rcases h with ⟨_, h1, _⟩ | ⟨h2, _⟩ <;> omega,
        fun h ↦ Or.inl ⟨ha, h, hb⟩⟩
    simp_rw [hcond1, hcond2, hc']
    linear_combination markov_mut_pos_neg ha hb (c := c)
  · have hc' : c' = c := by
      dsimp only [c']; rw [max_eq_right (neg_nonpos.mpr ha.le),
        max_eq_right (neg_nonpos.mpr hb.le)]; ring
    rw [hc', ite_eq_left (by omega), ite_eq_left (by omega), neg_mul_neg]

/-- One-step mutation invariance of `markovConstant` on $3 \times 3$ skew-symmetric matrices. -/
theorem markovConstant_matrixMutate {B : Matrix (Fin 3) (Fin 3) ℤ} (hB : Bᵀ = -B) (k : Fin 3) :
    markovConstant (matrixMutate B k) = markovConstant B := by
  have hzero : ∀ {A : Matrix (Fin 3) (Fin 3) ℤ}, Aᵀ = -A →
      markovConstant (matrixMutate A 0) = markovConstant A := fun {A} hA ↦ by
    set p := A 0 1; set q := A 0 2; set r := A 1 2
    rw [eq_rankThreeMatrix_of_skew (matrixMutate_transpose_eq_neg hA 0),
      matrixMutate_eq_matrixMutation hA 0]
    conv_rhs => rw [eq_rankThreeMatrix_of_skew hA]
    have h01 : TauCeti.matrixMutation (Function.Embedding.refl (Fin 3)) A 0 0 1 = -p := by
      rw [TauCeti.matrixMutation_apply]; simp [p]
    have h02 : TauCeti.matrixMutation (Function.Embedding.refl (Fin 3)) A 0 0 2 = -q := by
      rw [TauCeti.matrixMutation_apply]; simp [q]
    have h12 : TauCeti.matrixMutation (Function.Embedding.refl (Fin 3)) A 0 1 2 =
        r + max (-p) 0 * max q 0 - max p 0 * max (-q) 0 := by
      rw [TauCeti.matrixMutation_apply_of_ne (by decide) (by decide)]
      simp only [Function.Embedding.refl_apply, skew_entry hA 0 1, p, q, r, posPart_def,
        negPart_def, neg_neg]
    rw [h01, h02, h12, markovConstant_rankThree, markovConstant_rankThree]
    simpa [neg_sq] using markov_mut_step_helper p q r
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 k
  let P : Matrix (Fin 3) (Fin 3) ℤ := Equiv.Perm.permMatrix ℤ σ
  have hmut_eq : P * matrixMutate B k * Pᵀ = matrixMutate (P * B * Pᵀ) 0 := by
    rw [matrixMutate_eq_matrixMutation hB k,
      matrixMutate_eq_matrixMutation (permCongr_skew hB σ) 0]
    ext i j; have h0 : σ 0 = k := Equiv.swap_apply_left 0 k
    simp only [P, permMatrix_conj_apply, TauCeti.matrixMutation_apply,
      Function.Embedding.refl_apply, show ∀ x, (σ x = k) ↔ (x = 0) from
        fun x ↦ by rw [← h0, σ.injective.eq_iff], h0]
  rw [← markovConstant_permCongr (matrixMutate_transpose_eq_neg hB k) ⟨σ, rfl⟩, hmut_eq,
    hzero (permCongr_skew hB σ), markovConstant_permCongr hB ⟨σ, rfl⟩]

/-- Full mutation-equivalence invariance of `markovConstant`. -/
theorem markovConstant_eq_of_mutationEquiv {B B' : Matrix (Fin 3) (Fin 3) ℤ} (hB : Bᵀ = -B)
    (hmut : MutationEquiv B B') : markovConstant B' = markovConstant B := by
  obtain ⟨B₀, hsteps, P, hP, rfl⟩ := hmut
  have hchain : ∀ {A : Matrix (Fin 3) (Fin 3) ℤ}, Relation.ReflTransGen MutationEquivStep B A →
      Aᵀ = -A ∧ markovConstant A = markovConstant B := fun hrt ↦ by
    induction hrt with
    | refl => exact ⟨hB, rfl⟩
    | @tail A C _ hstep ih => cases hstep with
      | mutate k => exact ⟨matrixMutate_transpose_eq_neg ih.1 k,
          (markovConstant_matrixMutate ih.1 k).trans ih.2⟩
  obtain ⟨hB0_skew, hC0⟩ := hchain hsteps
  rw [markovConstant_permCongr hB0_skew hP, hC0]

/-- Erratum counterexample (`main.tex:847`): mutating `TauCeti.markovExchangeMatrix` at vertex `0`
changes `paperMarkovInvariant` from `20` to `4`. -/
theorem not_paperMarkovInvariant_mutate_markovExchangeMatrix :
    paperMarkovInvariant TauCeti.markovExchangeMatrix = 20 ∧
      paperMarkovInvariant (matrixMutate TauCeti.markovExchangeMatrix 0) = 4 ∧
      paperMarkovInvariant (matrixMutate TauCeti.markovExchangeMatrix 0) ≠
        paperMarkovInvariant TauCeti.markovExchangeMatrix := by
  have hskew := TauCeti.transpose_markovExchangeMatrix
  have hmut : matrixMutate TauCeti.markovExchangeMatrix 0 = -TauCeti.markovExchangeMatrix := by
    rw [matrixMutate_eq_matrixMutation hskew 0, TauCeti.matrixMutation_markovExchangeMatrix 0]
  have hnot1 : ¬ TauCeti.IsAcyclicDiagram TauCeti.markovExchangeMatrix := by
    rw [isAcyclicDiagram_fin3_iff hskew]; simp [TauCeti.markovExchangeMatrix_apply]
  have hnot2 : ¬ TauCeti.IsAcyclicDiagram (-TauCeti.markovExchangeMatrix) := by
    rw [isAcyclicDiagram_fin3_iff (by simp [hskew])]; simp [TauCeti.markovExchangeMatrix_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp [paperMarkovInvariant_of_not_isAcyclic, hnot1, hmut, hnot2,
    markovTripleConst_def, TauCeti.markovExchangeMatrix_apply]

/-- Erratum counterexample (`main.tex:847`): swapping indices `0` and `2` on
`rankThreeMatrix 2 2 2` changes `paperMarkovInvariant` from `20` to `4`. -/
theorem not_paperMarkovInvariant_perm_rankThree :
    let B := rankThreeMatrix 2 2 2
    let P := Equiv.Perm.permMatrix ℤ (Equiv.swap (0 : Fin 3) 2)
    Bᵀ = -B ∧ IsPermMatrix P ∧ paperMarkovInvariant B = 20 ∧
      paperMarkovInvariant (P * B * Pᵀ) = 4 ∧
      paperMarkovInvariant (P * B * Pᵀ) ≠ paperMarkovInvariant B := by
  intro B P
  have hB : Bᵀ = -B := rankThreeMatrix_transpose_eq_neg 2 2 2
  have ha1 : TauCeti.IsAcyclicDiagram B := by rw [isAcyclicDiagram_fin3_iff hB]; simp [B]
  have ha2 := (isAcyclicDiagram_permCongr (Equiv.swap (0 : Fin 3) 2) B).mpr ha1
  have h1 : paperMarkovInvariant B = 20 := by
    rw [paperMarkovInvariant_of_isAcyclic ha1, markovTripleConst_def]; simp [B]
  have h2 : paperMarkovInvariant (P * B * Pᵀ) = 4 := by
    have hent : (P * B * Pᵀ) 0 1 = -2 ∧ (P * B * Pᵀ) 0 2 = -2 ∧ (P * B * Pᵀ) 1 2 = -2 := by
      simp only [P, permMatrix_conj_apply, B, rankThreeMatrix_apply]; decide
    rw [paperMarkovInvariant_of_isAcyclic ha2, markovTripleConst_def, hent.1, hent.2.1, hent.2.2]
    norm_num
  exact ⟨hB, ⟨Equiv.swap (0 : Fin 3) 2, rfl⟩, h1, h2, by omega⟩

end MarkovConstant

/-! ### 2. Section 3.4: Comparison to the Arf Invariant -/
section ArfComparison

/-- First $5 \times 5$ skew-symmetric example matrix `B` in Section 3.4 (`main.tex:856–862`). -/
def arfExB : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![0, 0, 1, 1, 0], ![0, 0, -1, 0, 0],
  ![-1, 1, 0, -1, 0], ![-1, 0, 1, 0, 1], ![0, 0, 0, -1, 0]]
theorem arfExB_def : arfExB = Matrix.of ![![0, 0, 1, 1, 0], ![0, 0, -1, 0, 0],
    ![-1, 1, 0, -1, 0], ![-1, 0, 1, 0, 1], ![0, 0, 0, -1, 0]] := (rfl)
@[simp, grind =] theorem arfExB_apply (i j : Fin 5) : arfExB i j = ![![0, 0, 1, 1, 0],
    ![0, 0, -1, 0, 0], ![-1, 1, 0, -1, 0], ![-1, 0, 1, 0, 1], ![0, 0, 0, -1, 0]] i j := (rfl)

/-- Second $5 \times 5$ skew-symmetric example matrix `B'` in Section 3.4 (`main.tex:862–868`). -/
def arfExB' : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of ![![0, 1, 1, 1, 0], ![-1, 0, -1, 0, 0],
  ![-1, 1, 0, -1, 0], ![-1, 0, 1, 0, 1], ![0, 0, 0, -1, 0]]
theorem arfExB'_def : arfExB' = Matrix.of ![![0, 1, 1, 1, 0], ![-1, 0, -1, 0, 0],
    ![-1, 1, 0, -1, 0], ![-1, 0, 1, 0, 1], ![0, 0, 0, -1, 0]] := (rfl)
@[simp, grind =] theorem arfExB'_apply (i j : Fin 5) : arfExB' i j = ![![0, 1, 1, 1, 0],
    ![-1, 0, -1, 0, 0], ![-1, 1, 0, -1, 0], ![-1, 0, 1, 0, 1], ![0, 0, 0, -1, 0]] i j := (rfl)

/-- `arfExB` is skew-symmetric. -/
theorem arfExB_transpose_eq_neg : arfExBᵀ = -arfExB := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `arfExB'` is skew-symmetric. -/
theorem arfExB'_transpose_eq_neg : arfExB'ᵀ = -arfExB' := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private lemma det_fin5_of_row4 (M : Matrix (Fin 5) (Fin 5) ℤ)
    (h0 : M 4 0 = 0) (h1 : M 4 1 = 0) (h2 : M 4 2 = 0) (h3 : M 4 3 = 1) (h4 : M 4 4 = 2) :
    M.det = -(M.submatrix (Fin.succAbove 4) (Fin.succAbove 3)).det +
      2 * (M.submatrix (Fin.succAbove 4) (Fin.succAbove 4)).det := by
  rw [Matrix.det_succ_row M 4, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]; rw [h0, h1, h2, h3, h4]; norm_num

/-- Determinant of the quasi-Cartan companion of `arfExB` is `-10`. -/
theorem det_quasiCartanCompanion_arfExB : (quasiCartanCompanion arfExB).det = -10 := by
  have hq : quasiCartanCompanion arfExB = Matrix.of ![![2, 0, 1, 1, 0], ![0, 2, -1, 0, 0],
      ![1, -1, 2, -1, 0], ![1, 0, -1, 2, 1], ![0, 0, 0, 1, 2]] := by
    ext i j; rw [quasiCartanCompanion_apply, arfExB_def]; fin_cases i <;> fin_cases j <;> decide
  rw [hq, det_fin5_of_row4 _ rfl rfl rfl rfl rfl]; decide

/-- `deltaInvariant arfExB = 2`. -/
theorem deltaInvariant_arfExB : deltaInvariant arfExB = 2 := by
  rw [deltaInvariant_def, det_quasiCartanCompanion_arfExB]; decide

/-- Determinant of the quasi-Cartan companion of `arfExB'` is `-24`. -/
theorem det_quasiCartanCompanion_arfExB' : (quasiCartanCompanion arfExB').det = -24 := by
  have hq : quasiCartanCompanion arfExB' = Matrix.of ![![2, 1, 1, 1, 0], ![1, 2, -1, 0, 0],
      ![1, -1, 2, -1, 0], ![1, 0, -1, 2, 1], ![0, 0, 0, 1, 2]] := by
    ext i j; rw [quasiCartanCompanion_apply, arfExB'_def]; fin_cases i <;> fin_cases j <;> decide
  rw [hq, det_fin5_of_row4 _ rfl rfl rfl rfl rfl]; decide

/-- `deltaInvariant arfExB' = 0`. -/
theorem deltaInvariant_arfExB' : deltaInvariant arfExB' = 0 := by
  rw [deltaInvariant_def, det_quasiCartanCompanion_arfExB']; decide

/-- Predicate characterizing the unique quadratic refinement $q_B : \mathbb{Z}_2^n \to
\mathbb{Z}_2$ of a skew-symmetric integer matrix $B$ (`main.tex:853`). -/
def HasArfQuadraticRefinement {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (q : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  (∀ i : Fin n, q (Pi.single i 1) = 1) ∧
    ∀ v w : Fin n → ZMod 2, q (v + w) = q v + q w + v ⬝ᵥ B.map (Int.castRingHom (ZMod 2)) *ᵥ w
theorem hasArfQuadraticRefinement_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (q : (Fin n → ZMod 2) → ZMod 2) :
    HasArfQuadraticRefinement B q = ((∀ i : Fin n, q (Pi.single i 1) = 1) ∧
      ∀ v w : Fin n → ZMod 2,
        q (v + w) = q v + q w + v ⬝ᵥ B.map (Int.castRingHom (ZMod 2)) *ᵥ w) := (rfl)
@[simp, grind =] theorem hasArfQuadraticRefinement_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (q : (Fin n → ZMod 2) → ZMod 2) :
    HasArfQuadraticRefinement B q ↔ (∀ i : Fin n, q (Pi.single i 1) = 1) ∧
      ∀ v w : Fin n → ZMod 2,
        q (v + w) = q v + q w + v ⬝ᵥ B.map (Int.castRingHom (ZMod 2)) *ᵥ w := (Iff.rfl)

private lemma unipotentCompanion_sub_mod_two {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : Bᵀ = -B) (i j : Fin n) :
    ((unipotentCompanion B i j : ZMod 2) - (unipotentCompanion B j i : ZMod 2)) =
      (B i j : ZMod 2) := by
  have hij := congrFun (congrFun (sub_transpose_unipotentCompanion hB) i) j
  simp only [Matrix.sub_apply, transpose_apply] at hij; rw [← hij, Int.cast_sub]

/-- `seifertModTwoQuad (unipotentCompanion B)` satisfies `HasArfQuadraticRefinement B`. -/
theorem seifertModTwoQuad_unipotentCompanion_hasArfQuadraticRefinement {n : ℕ}
    {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B) :
    HasArfQuadraticRefinement B
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion B)) := by
  rw [hasArfQuadraticRefinement_iff]; refine ⟨fun i ↦ ?_, fun v w ↦ ?_⟩
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_def,
      Finset.sum_eq_single i (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_add]; congr 1
    rw [TauCeti.KnotTheory.seifertModTwoBilin_apply, dotProduct]
    simp_rw [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [unipotentCompanion_sub_mod_two hB i j]; ring

/-- The quadratic refinement satisfying `HasArfQuadraticRefinement B` is unique. -/
theorem unique_hasArfQuadraticRefinement {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {q₁ q₂ : (Fin n → ZMod 2) → ZMod 2}
    (hq₁ : HasArfQuadraticRefinement B q₁) (hq₂ : HasArfQuadraticRefinement B q₂) :
    q₁ = q₂ := by
  rw [hasArfQuadraticRefinement_iff] at hq₁ hq₂
  have hz : ∀ {q : (Fin n → ZMod 2) → ZMod 2},
      (∀ v w, q (v + w) = q v + q w + v ⬝ᵥ B.map (Int.castRingHom (ZMod 2)) *ᵥ w) →
      q 0 = 0 := fun ha ↦ by
    have h0 := ha 0 0; simp only [add_zero, zero_dotProduct] at h0
    simpa [add_sub_cancel_left] using sub_eq_zero.mpr h0.symm
  have h1z := hz hq₁.2; have h2z := hz hq₂.2
  have hv01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hsum : ∀ (s : Finset (Fin n)) (v : Fin n → ZMod 2),
      q₁ (∑ i ∈ s, v i • Pi.single i 1) = q₂ (∑ i ∈ s, v i • Pi.single i 1) := fun s v ↦ by
    induction s using Finset.induction_on with
    | empty => simp [h1z, h2z]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, hq₁.2, hq₂.2, ih]
      rcases hv01 (v a) with hv | hv <;> simp [hv, h1z, h2z, hq₁.1 a, hq₂.1 a]
  ext v
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  exact hsum Finset.univ v

/-- Restriction of `seifertModTwoQuad (unipotentCompanion B)` along a strictly monotone embedding
`S : Fin r ↪ Fin n`. -/
theorem seifertModTwoQuad_unipotentCompanion_submatrix {n r : ℕ}
    (B : Matrix (Fin n) (Fin n) ℤ) (S : Fin r ↪ Fin n) (hS : StrictMono S)
    (x : Fin r → ZMod 2) :
    TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion (B.submatrix S S)) x =
      TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion B)
        (∑ i : Fin r, x i • Pi.single (S i) (1 : ZMod 2)) := by
  have hsub : ∀ i j : Fin r,
      unipotentCompanion (B.submatrix S S) i j = unipotentCompanion B (S i) (S j) := fun i j ↦ by
    simp only [unipotentCompanion_apply, Matrix.submatrix_apply, hS.lt_iff_lt,
      hS.injective.eq_iff]
  have heval : ∀ (f : Fin n → ZMod 2),
      (∑ a : Fin n, (∑ i : Fin r, x i • Pi.single (S i) (1 : ZMod 2)) a * f a) =
        ∑ i : Fin r, x i * f (S i) := fun f ↦ by
    simp_rw [Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single (S i) (fun a _ ha ↦ by simp [ha])
      (fun ha ↦ absurd (Finset.mem_univ (S i)) ha)]; simp
  rw [TauCeti.KnotTheory.seifertModTwoQuad_def, TauCeti.KnotTheory.seifertModTwoQuad_def]
  simp_rw [hsub]; symm
  calc ∑ a : Fin n, ∑ b : Fin n, (∑ i : Fin r, x i • Pi.single (S i) (1 : ZMod 2)) a *
          (unipotentCompanion B a b : ZMod 2) *
          (∑ j : Fin r, x j • Pi.single (S j) (1 : ZMod 2)) b
      = ∑ a : Fin n, (∑ i : Fin r, x i • Pi.single (S i) (1 : ZMod 2)) a *
          (∑ j : Fin r, x j * (unipotentCompanion B a (S j) : ZMod 2)) :=
          Finset.sum_congr rfl fun a _ ↦ by
            rw [← heval (fun b ↦ (unipotentCompanion B a b : ZMod 2)), Finset.mul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ i : Fin r, x i * ∑ j : Fin r, x j * (unipotentCompanion B (S i) (S j) : ZMod 2) :=
          heval _
    _ = ∑ i : Fin r, ∑ j : Fin r, x i * (unipotentCompanion B (S i) (S j) : ZMod 2) * x j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coordinate embedding `{0, 1, 2, 3} ↪ Fin 5` selecting a rank-`4` non-degenerate subspace for
`arfExB`. -/
def arfEmbB : Fin 4 ↪ Fin 5 := Fin.castSuccEmb
theorem arfEmbB_def : arfEmbB = Fin.castSuccEmb := (rfl)
@[simp, grind =] theorem arfEmbB_apply (i : Fin 4) : arfEmbB i = i.castSucc := (rfl)
/-- `arfEmbB` is strictly monotone. -/
theorem strictMono_arfEmbB : StrictMono arfEmbB := fun _ _ h ↦ h

/-- Coordinate embedding `{0, 1, 3, 4} ↪ Fin 5` selecting a rank-`4` non-degenerate subspace for
`arfExB'`. -/
def arfEmbB' : Fin 4 ↪ Fin 5 := ⟨![0, 1, 3, 4], by decide⟩
theorem arfEmbB'_def : arfEmbB' = ⟨![0, 1, 3, 4], by decide⟩ := (rfl)
@[simp, grind =] theorem arfEmbB'_apply (i : Fin 4) : arfEmbB' i = ![0, 1, 3, 4] i := (rfl)
/-- `arfEmbB'` is strictly monotone. -/
theorem strictMono_arfEmbB' : StrictMono arfEmbB' := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Determinant of the $4 \times 4$ principal submatrix of `arfExB` along `arfEmbB` equals `1`. -/
theorem det_arfExB_sub : (arfExB.submatrix arfEmbB arfEmbB).det = 1 := by
  have h : arfExB.submatrix arfEmbB arfEmbB =
      Matrix.of ![![0, 0, 1, 1], ![0, 0, -1, 0], ![-1, 1, 0, -1], ![-1, 0, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [arfEmbB_apply]
  rw [h]; decide

/-- Determinant of the $4 \times 4$ principal submatrix of `arfExB'` along `arfEmbB'` equals `1`. -/
theorem det_arfExB'_sub : (arfExB'.submatrix arfEmbB' arfEmbB').det = 1 := by
  have h : arfExB'.submatrix arfEmbB' arfEmbB' =
      Matrix.of ![![0, 1, 1, 0], ![-1, 0, 0, 0], ![-1, 0, 0, 1], ![0, 0, -1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [arfEmbB'_apply]
  rw [h]; decide

private lemma ratRank_eq_four_of_sub {B : Matrix (Fin 5) (Fin 5) ℤ} (hB : Bᵀ = -B)
    (S : Fin 4 ↪ Fin 5) (hdet : (B.submatrix S S).det = 1) :
    (B.map (Int.castRingHom ℚ)).rank = 4 := by
  refine Nat.le_antisymm ?_ (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨S, S, by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]; simp⟩)
  have hBdet : B.det = 0 := by
    have h := Matrix.det_transpose B
    rw [hB, Matrix.det_neg, Fintype.card_fin, (by decide : Odd 5).neg_one_pow, neg_one_mul] at h
    omega
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]; intro r c
  let er := Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.2, rfl⟩)
  let ec := Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.2, rfl⟩)
  have hdetQ : (B.map (Int.castRingHom ℚ)).det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix B).det = 0; rw [← RingHom.map_det, hBdet, map_zero]
  change (((B.map (Int.castRingHom ℚ)).submatrix id ec).submatrix er id).det = 0
  rw [Matrix.det_permute, Matrix.det_permute', hdetQ, mul_zero, mul_zero]

/-- Rational rank of `arfExB` equals `4`. -/
theorem arfExB_ratRank_eq_four : (arfExB.map (Int.castRingHom ℚ)).rank = 4 :=
  ratRank_eq_four_of_sub arfExB_transpose_eq_neg arfEmbB det_arfExB_sub

/-- Rational rank of `arfExB'` equals `4`. -/
theorem arfExB'_ratRank_eq_four : (arfExB'.map (Int.castRingHom ℚ)).rank = 4 :=
  ratRank_eq_four_of_sub arfExB'_transpose_eq_neg arfEmbB' det_arfExB'_sub

private lemma submatrix_skew {n r : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (hB : Bᵀ = -B)
    (S : Fin r ↪ Fin n) : (B.submatrix S S)ᵀ = -(B.submatrix S S) := by
  ext i j; simpa [Matrix.transpose_apply] using congrFun (congrFun hB (S i)) (S j)

/-- The mod-`2` bilinear form restricted to `arfEmbB` on `arfExB` is nondegenerate. -/
theorem nondegenerate_arfExB_sub :
    (TauCeti.KnotTheory.seifertModTwoBilin
      (unipotentCompanion (arfExB.submatrix arfEmbB arfEmbB))).Nondegenerate := by
  rw [TauCeti.KnotTheory.nondegenerate_seifertModTwoBilin_iff,
    sub_transpose_unipotentCompanion (submatrix_skew arfExB_transpose_eq_neg arfEmbB),
    det_arfExB_sub]; decide

/-- The mod-`2` bilinear form restricted to `arfEmbB'` on `arfExB'` is nondegenerate. -/
theorem nondegenerate_arfExB'_sub :
    (TauCeti.KnotTheory.seifertModTwoBilin
      (unipotentCompanion (arfExB'.submatrix arfEmbB' arfEmbB'))).Nondegenerate := by
  rw [TauCeti.KnotTheory.nondegenerate_seifertModTwoBilin_iff,
    sub_transpose_unipotentCompanion (submatrix_skew arfExB'_transpose_eq_neg arfEmbB'),
    det_arfExB'_sub]; decide

/-- Explicit symplectic basis `{e₁, e₂, f₁, f₂}` of `Fin 4 → ZMod 2` for `arfExB`. -/
noncomputable def arfBasisB : Module.Basis (Fin 2 ⊕ Fin 2) (ZMod 2) (Fin 4 → ZMod 2) :=
  Module.Basis.ofEquivFun <| Matrix.toLin'OfInv
    (M := Matrix.of fun i k ↦
      Sum.elim ![![0, 0, 1, 0], ![1, 1, 0, 0]] ![![0, 1, 0, 0], ![0, 1, 0, 1]] k i)
    (M' := Matrix.of fun k i ↦
      Sum.elim ![![0, 0, 1, 0], ![1, 0, 0, 0]] ![![1, 1, 0, 1], ![0, 0, 0, 1]] k i)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext k l; rcases k with k | k <;> rcases l with l | l <;> fin_cases k <;> fin_cases l <;>
      decide)
@[simp, grind =] theorem arfBasisB_apply (k : Fin 2 ⊕ Fin 2) :
    arfBasisB k = Sum.elim ![![0, 0, 1, 0], ![1, 1, 0, 0]] ![![0, 1, 0, 0], ![0, 1, 0, 1]] k := by
  rw [arfBasisB, Module.Basis.coe_ofEquivFun]; change _ *ᵥ Pi.single k 1 = _
  ext i
  rcases k with k | k <;> fin_cases k <;> fin_cases i <;> decide
theorem arfBasisB_def :
    ⇑arfBasisB = Sum.elim ![![0, 0, 1, 0], ![1, 1, 0, 0]] ![![0, 1, 0, 0], ![0, 1, 0, 1]] := by
  ext k i; exact congrFun (arfBasisB_apply k) i

/-- Explicit symplectic basis `{e'₁, e'₂, f'₁, f'₂}` of `Fin 4 → ZMod 2` for `arfExB'`. -/
noncomputable def arfBasisB' : Module.Basis (Fin 2 ⊕ Fin 2) (ZMod 2) (Fin 4 → ZMod 2) :=
  Module.Basis.ofEquivFun <| Matrix.toLin'OfInv
    (M := Matrix.of fun i k ↦
      Sum.elim ![![1, 0, 0, 0], ![0, 1, 1, 0]] ![![0, 1, 0, 0], ![0, 0, 0, 1]] k i)
    (M' := Matrix.of fun k i ↦
      Sum.elim ![![1, 0, 0, 0], ![0, 0, 1, 0]] ![![0, 1, 1, 0], ![0, 0, 0, 1]] k i)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    (by ext k l; rcases k with k | k <;> rcases l with l | l <;> fin_cases k <;> fin_cases l <;>
      decide)
@[simp, grind =] theorem arfBasisB'_apply (k : Fin 2 ⊕ Fin 2) :
    arfBasisB' k =
      Sum.elim ![![1, 0, 0, 0], ![0, 1, 1, 0]] ![![0, 1, 0, 0], ![0, 0, 0, 1]] k := by
  rw [arfBasisB', Module.Basis.coe_ofEquivFun]; change _ *ᵥ Pi.single k 1 = _
  ext i
  rcases k with k | k <;> fin_cases k <;> fin_cases i <;> decide
theorem arfBasisB'_def :
    ⇑arfBasisB' = Sum.elim ![![1, 0, 0, 0], ![0, 1, 1, 0]] ![![0, 1, 0, 0], ![0, 0, 0, 1]] := by
  ext k i; exact congrFun (arfBasisB'_apply k) i

private lemma toMatrix_submatrix_eq {B : Matrix (Fin 5) (Fin 5) ℤ} (hB : Bᵀ = -B)
    (S : Fin 4 ↪ Fin 5) (b : Module.Basis (Fin 2 ⊕ Fin 2) (ZMod 2) (Fin 4 → ZMod 2))
    (h : ∀ p q, (∑ i : Fin 4, ∑ j : Fin 4, b p i * (B (S i) (S j) : ZMod 2) * b q j) =
      Matrix.J (Fin 2) (ZMod 2) p q) :
    LinearMap.BilinForm.toMatrix b
      (TauCeti.KnotTheory.seifertModTwoBilin (unipotentCompanion (B.submatrix S S))) =
      Matrix.J (Fin 2) (ZMod 2) := by
  ext p q; rw [LinearMap.BilinForm.toMatrix_apply, TauCeti.KnotTheory.seifertModTwoBilin_apply]
  simp_rw [unipotentCompanion_sub_mod_two (submatrix_skew hB S)]; exact h p q

/-- `arfBasisB` is symplectic with respect to `seifertModTwoBilin` on `arfExB` restricted via
`arfEmbB`. -/
theorem toMatrix_arfBasisB :
    LinearMap.BilinForm.toMatrix arfBasisB (TauCeti.KnotTheory.seifertModTwoBilin
      (unipotentCompanion (arfExB.submatrix arfEmbB arfEmbB))) = Matrix.J (Fin 2) (ZMod 2) :=
  toMatrix_submatrix_eq arfExB_transpose_eq_neg arfEmbB arfBasisB fun p q ↦ by
    simp_rw [arfBasisB_apply]
    rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;> decide

/-- `arfBasisB'` is symplectic with respect to `seifertModTwoBilin` on `arfExB'` restricted via
`arfEmbB'`. -/
theorem toMatrix_arfBasisB' :
    LinearMap.BilinForm.toMatrix arfBasisB' (TauCeti.KnotTheory.seifertModTwoBilin
      (unipotentCompanion (arfExB'.submatrix arfEmbB' arfEmbB'))) = Matrix.J (Fin 2) (ZMod 2) :=
  toMatrix_submatrix_eq arfExB'_transpose_eq_neg arfEmbB' arfBasisB' fun p q ↦ by
    simp_rw [arfBasisB'_apply]
    rcases p with p | p <;> rcases q with q | q <;> fin_cases p <;> fin_cases q <;> decide

/-- Integral symplectic basis vectors `e₁, e₂ ∈ ℤ⁵` for `arfExB` (`main.tex:873–874`). -/
def arfEVecB : Fin 2 → Fin 5 → ℤ := ![![0, 0, 1, 0, 0], ![1, 1, 0, 0, 0]]
theorem arfEVecB_def : arfEVecB = ![![0, 0, 1, 0, 0], ![1, 1, 0, 0, 0]] := (rfl)
@[simp, grind =] theorem arfEVecB_apply (i : Fin 2) (k : Fin 5) :
    arfEVecB i k = ![![0, 0, 1, 0, 0], ![1, 1, 0, 0, 0]] i k := (rfl)

/-- Integral symplectic basis vectors `f₁, f₂ ∈ ℤ⁵` for `arfExB` (`main.tex:875–876`). -/
def arfFVecB : Fin 2 → Fin 5 → ℤ := ![![0, 1, 0, 0, 0], ![0, 1, 0, 1, 0]]
theorem arfFVecB_def : arfFVecB = ![![0, 1, 0, 0, 0], ![0, 1, 0, 1, 0]] := (rfl)
@[simp, grind =] theorem arfFVecB_apply (i : Fin 2) (k : Fin 5) :
    arfFVecB i k = ![![0, 1, 0, 0, 0], ![0, 1, 0, 1, 0]] i k := (rfl)

/-- Integral symplectic basis vectors `e'₁, e'₂ ∈ ℤ⁵` for `arfExB'` (`main.tex:881–882`). -/
def arfEVecB' : Fin 2 → Fin 5 → ℤ := ![![1, 0, 0, 0, 0], ![0, -1, 0, 1, 0]]
theorem arfEVecB'_def : arfEVecB' = ![![1, 0, 0, 0, 0], ![0, -1, 0, 1, 0]] := (rfl)
@[simp, grind =] theorem arfEVecB'_apply (i : Fin 2) (k : Fin 5) :
    arfEVecB' i k = ![![1, 0, 0, 0, 0], ![0, -1, 0, 1, 0]] i k := (rfl)

/-- Integral symplectic basis vectors `f'₁, f'₂ ∈ ℤ⁵` for `arfExB'` (`main.tex:883–884`). -/
def arfFVecB' : Fin 2 → Fin 5 → ℤ := ![![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1]]
theorem arfFVecB'_def : arfFVecB' = ![![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1]] := (rfl)
@[simp, grind =] theorem arfFVecB'_apply (i : Fin 2) (k : Fin 5) :
    arfFVecB' i k = ![![0, 1, 0, 0, 0], ![0, 0, 0, 0, 1]] i k := (rfl)

/-- The vectors `arfEVecB, arfFVecB` satisfy exact integral symplectic pairing relations with
`arfExB` and quadratic-refinement values `(1, 1, 0, 0)` (`main.tex:877–878`). -/
theorem arfVecB_symplectic :
    (∀ i j : Fin 2, arfEVecB i ⬝ᵥ arfExB *ᵥ arfEVecB j = 0) ∧
      (∀ i j : Fin 2, arfFVecB i ⬝ᵥ arfExB *ᵥ arfFVecB j = 0) ∧
      (∀ i j : Fin 2, arfEVecB i ⬝ᵥ arfExB *ᵥ arfFVecB j = if i = j then 1 else 0) ∧
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion arfExB)
        (fun k ↦ (arfEVecB 0 k : ZMod 2)) = 1) ∧
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion arfExB)
        (fun k ↦ (arfFVecB 0 k : ZMod 2)) = 1) ∧
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion arfExB)
        (fun k ↦ (arfEVecB 1 k : ZMod 2)) = 0) ∧
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion arfExB)
        (fun k ↦ (arfFVecB 1 k : ZMod 2)) = 0) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_intCast]; decide
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_intCast]; decide
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_intCast]; decide
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_intCast]; decide

/-- The vectors `arfEVecB', arfFVecB'` satisfy exact integral symplectic pairing relations with
`arfExB'` and quadratic-refinement values `(1, 1, 0, 1)` (`main.tex:885`). -/
theorem arfVecB'_symplectic :
    (∀ i j : Fin 2, arfEVecB' i ⬝ᵥ arfExB' *ᵥ arfEVecB' j = 0) ∧
      (∀ i j : Fin 2, arfFVecB' i ⬝ᵥ arfExB' *ᵥ arfFVecB' j = 0) ∧
      (∀ i j : Fin 2, arfEVecB' i ⬝ᵥ arfExB' *ᵥ arfFVecB' j = if i = j then 1 else 0) ∧
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion arfExB')
        (fun k ↦ (arfEVecB' 0 k : ZMod 2)) = 1) ∧
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion arfExB')
        (fun k ↦ (arfFVecB' 0 k : ZMod 2)) = 1) ∧
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion arfExB')
        (fun k ↦ (arfEVecB' 1 k : ZMod 2)) = 0) ∧
      (TauCeti.KnotTheory.seifertModTwoQuad (unipotentCompanion arfExB')
        (fun k ↦ (arfFVecB' 1 k : ZMod 2)) = 1) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · fin_cases i <;> fin_cases j <;> decide
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_intCast]; decide
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_intCast]; decide
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_intCast]; decide
  · rw [TauCeti.KnotTheory.seifertModTwoQuad_intCast]; decide

/-- The restricted Arf invariant of `arfExB` equals `1`. -/
theorem seifertArfInvariant_arfExB :
    TauCeti.KnotTheory.seifertArfInvariant
      (unipotentCompanion (arfExB.submatrix arfEmbB arfEmbB)) = 1 := by
  rw [TauCeti.KnotTheory.seifertArfInvariant_eq_sum_symplecticBasis
    _ arfBasisB toMatrix_arfBasisB, Fin.sum_univ_two]
  simp only [arfBasisB_apply, Sum.elim_inl, Sum.elim_inr,
    TauCeti.KnotTheory.seifertModTwoQuad_def]; decide

/-- The restricted Arf invariant of `arfExB'` equals `1`. -/
theorem seifertArfInvariant_arfExB' :
    TauCeti.KnotTheory.seifertArfInvariant
      (unipotentCompanion (arfExB'.submatrix arfEmbB' arfEmbB')) = 1 := by
  rw [TauCeti.KnotTheory.seifertArfInvariant_eq_sum_symplecticBasis
    _ arfBasisB' toMatrix_arfBasisB', Fin.sum_univ_two]
  simp only [arfBasisB'_apply, Sum.elim_inl, Sum.elim_inr,
    TauCeti.KnotTheory.seifertModTwoQuad_def]; decide

/-- Conclusion of Section 3.4 (`main.tex:870–886`): `arfExB` and `arfExB'` have equal rank `4`
and restricted Arf invariant `1`, yet `deltaInvariant arfExB = 2 ≠ 0 = deltaInvariant arfExB'`. -/
theorem arfExB_arfExB'_arf_eq_one_delta_ne :
    arfExBᵀ = -arfExB ∧ arfExB'ᵀ = -arfExB' ∧
      (arfExB.map (Int.castRingHom ℚ)).rank = 4 ∧
      (arfExB'.map (Int.castRingHom ℚ)).rank = 4 ∧
      TauCeti.KnotTheory.seifertArfInvariant
        (unipotentCompanion (arfExB.submatrix arfEmbB arfEmbB)) = 1 ∧
      TauCeti.KnotTheory.seifertArfInvariant
        (unipotentCompanion (arfExB'.submatrix arfEmbB' arfEmbB')) = 1 ∧
      deltaInvariant arfExB = 2 ∧ deltaInvariant arfExB' = 0 ∧
      deltaInvariant arfExB ≠ deltaInvariant arfExB' :=
  ⟨arfExB_transpose_eq_neg, arfExB'_transpose_eq_neg, arfExB_ratRank_eq_four,
    arfExB'_ratRank_eq_four, seifertArfInvariant_arfExB, seifertArfInvariant_arfExB',
    deltaInvariant_arfExB, deltaInvariant_arfExB',
    by rw [deltaInvariant_arfExB, deltaInvariant_arfExB']; decide⟩

end ArfComparison
end Papers.arxiv_2311_03601
