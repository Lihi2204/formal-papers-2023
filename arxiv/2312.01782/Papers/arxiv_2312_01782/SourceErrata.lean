module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hafemann, Boris Vertman, "Extremals of
   determinants for Laplacians on discrete surfaces", arXiv:2312.01782,
   https://arxiv.org/abs/2312.01782. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01782.CayleyMengerRealizability
public import Papers.arxiv_2312_01782.StronglySymmetricGraph
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Formalized Compiled-Source Discrepancy Counterexamples

Concrete counterexamples witnessing the three statement-level discrepancies in Paul Hafemann and
Boris Vertman, *Extremals of determinants for Laplacians on discrete surfaces* (`arXiv:2312.01782`):

1. **Section 2, Definition 2.2** (`erratum_def2_2_gaussBonnet_counterexample`): omitting the factor
   `2` in $K_i = 2\pi - \sum_{t \in T_i} \alpha_i(t)$ violates discrete Gauss--Bonnet on the unit
   regular tetrahedron ($\sum_i (\pi - \sum_t \alpha_i(t)) = 0 \ne 4\pi = 2\pi \chi(S^2)$).
2. **Section 4, Lemma `\ref{incomplete-lemma2}`** (`erratum_lemma4_3_complex_counterexample`):
   allowing complex scalars $x, y \in \mathbb{C}$ in $B = x I + y A$ on $K_2$ can produce
   non-real diagonal resolvent entries ($(B^{-1})_{00} = -i / 2 \notin \mathbb{R}$ for $x = i$,
   $y = 1$).
3. **Section 7, Cayley--Menger matrix display**
   (`erratum_sec7_cayleyMenger_unsquared_counterexample`): omitting the squares on edge lengths
   $l_{ij}$ in the $5 \times 5$ Cayley--Menger matrix yields a positive determinant ($71 / 50 > 0$)
   on a non-realizable tetrahedral metric with base `1` and apex edges `57 / 100`, whereas the
   true squared Cayley--Menger determinant is $-253 / 5000 < 0$.

## Main declarations

* `erratum_def2_2_gaussBonnet_counterexample`
* `erratum_lemma4_3_complex_counterexample`
* `erratum_sec7_cayleyMenger_unsquared_counterexample`

## Source correspondence (`HafVer-final.tex`)

* Section 2, Definition 2.2 (lines 500–505): `erratum_def2_2_gaussBonnet_counterexample`.
* Section 4, Lemma `\ref{incomplete-lemma2}` (lines 788–792):
  `erratum_lemma4_3_complex_counterexample`.
* Section 7, Cayley--Menger matrix display (lines 1156–1162):
  `erratum_sec7_cayleyMenger_unsquared_counterexample`.

## Formalization Notes

All three declarations in this module formalize compiled-source discrepancy counterexamples; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_01782

/-! ### Formalized Compiled-Source Discrepancy Counterexamples -/

section SourceErrata

private lemma tetra_faceAngleAt_one {f : Finset (Fin 4)}
    (hf : f ∈ DiscreteConformal.tetrahedronSurface.faces) {i : Fin 4} (hi : i ∈ f) :
    faceAngleAt DiscreteConformal.tetrahedronSurface (fun _ ↦ 1) f i = Real.pi / 3 := by
  obtain ⟨j, k, hjk, herase⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_erase_of_mem hi, DiscreteConformal.tetrahedronSurface.face_card f hf])
  have hj : j ∈ f := Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_self j {k})
  have hk : k ∈ f :=
    Finset.mem_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
  have hij : i ≠ j := (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_self j {k})).symm
  have hik : i ≠ k :=
    (Finset.ne_of_mem_erase (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))).symm
  have hfeq := triple_eq_of_mem DiscreteConformal.tetrahedronSurface hf hi hj hk hij hik hjk
  rw [hfeq, faceAngleAt_triple DiscreteConformal.tetrahedronSurface (fun _ ↦ 1)
    (hfeq ▸ hf) hij hik hjk, triAngle_const zero_lt_one]

/-- Counterexample showing that replacing $2\pi$ by $\pi$ in the interior vertex angle defect
$K_i = 2\pi - \sum_{t \in T_i} \alpha_i(t)$ violates discrete Gauss--Bonnet: on
`DiscreteConformal.tetrahedronSurface` with unit metric `l := fun _ ↦ 1`,
$\sum_i (\pi - \sum_{t \in T_i} \alpha_i(t)) = 0$, whereas $\sum_i K_i = 4\pi = 2\pi \chi(S^2)$. -/
theorem erratum_def2_2_gaussBonnet_counterexample :
    let T := DiscreteConformal.tetrahedronSurface
    let l : Sym2 (Fin 4) → ℝ := fun _ ↦ 1
    IsDiscreteMetric T l ∧
      (∑ i : Fin 4, (Real.pi - ∑ f ∈ T.facesAt i, faceAngleAt T l f i)) = 0 ∧
      (∑ i : Fin 4, discreteGaussianCurvature T l i) = 4 * Real.pi := by
  dsimp only
  have hl : IsDiscreteMetric DiscreteConformal.tetrahedronSurface (fun _ ↦ 1) :=
    isDiscreteMetric_const DiscreteConformal.tetrahedronSurface zero_lt_one
  refine ⟨hl, ?_, ?_⟩
  · have hdeg : ∀ i : Fin 4, DiscreteConformal.tetrahedronSurface.graph.degree i = 3 := by
      intro i; revert i; decide
    have hvertex : ∀ i : Fin 4,
        (Real.pi - ∑ f ∈ DiscreteConformal.tetrahedronSurface.facesAt i,
          faceAngleAt DiscreteConformal.tetrahedronSurface (fun _ ↦ 1) f i) = 0 := fun i ↦ by
      rw [Finset.sum_congr rfl fun f hf ↦ tetra_faceAngleAt_one
          ((DiscreteConformal.tetrahedronSurface.mem_facesAt_iff i f).mp hf).1
          ((DiscreteConformal.tetrahedronSurface.mem_facesAt_iff i f).mp hf).2,
        Finset.sum_const, DiscreteConformal.tetrahedronSurface.facesAt_card_eq_degree i, hdeg i,
        nsmul_eq_mul]
      ring
    simp [hvertex]
  · rw [sum_discreteGaussianCurvature_eq_two_pi_eulerChar DiscreteConformal.tetrahedronSurface
      (fun _ ↦ 1) hl, DiscreteConformal.tetrahedronSurface_eulerChar]
    norm_num; ring

/-- Counterexample showing that for complex scalars $x, y \in \mathbb{C}$, the diagonal resolvent
entry of $B = x I + y A$ on a strongly symmetric graph need not be real-valued: on $K_2$ (`Fin 2`)
with $x = i$ and $y = 1$, $B$ is invertible (`IsUnit B.det`), while $(B^{-1})_{00} = -i / 2 \notin
\mathbb{R}$. -/
theorem erratum_lemma4_3_complex_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • G.adjMatrix ℂ
    IsStronglySymmetric G ∧ IsUnit B.det ∧ ¬ ∃ x₀ : ℝ, B⁻¹ 0 0 = (x₀ : ℂ) := by
  dsimp only
  have hG : IsStronglySymmetric (⊤ : SimpleGraph (Fin 2)) :=
    completeGraph_isStronglySymmetric (by decide)
  let G : SimpleGraph (Fin 2) := ⊤
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 : ℂ) • G.adjMatrix ℂ
  let C : Matrix (Fin 2) (Fin 2) ℂ :=
    -(Complex.I / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (1 / 2 : ℂ) • G.adjMatrix ℂ
  have hmul : B * C = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simp [B, C, G]; ring_nf; simp; ring
    · simp [B, C, G]; ring_nf
    · simp [B, C, G]; ring_nf
    · simp [B, C, G]; ring_nf; simp; ring
  have hdet : IsUnit B.det := Matrix.isUnit_det_of_right_inverse hmul
  have hinv : B⁻¹ = C := Matrix.inv_eq_right_inv hmul
  refine ⟨hG, hdet, ?_⟩
  rintro ⟨x₀, hx₀⟩
  have h00 : B⁻¹ 0 0 = -(Complex.I / 2) := by
    rw [hinv]; simp [C, G]
  rw [h00] at hx₀
  have him := congrArg Complex.im hx₀
  simp at him

/-- Counterexample showing that omitting the squares on edge lengths $l_{ij}$ in the $5 \times 5$
Cayley--Menger matrix fails to detect Euclidean non-realizability: on
`DiscreteConformal.tetrahedronSurface` with base edges `1` and apex edges `57 / 100`, all face
strict triangle inequalities hold (`IsDiscreteMetric`), the unsquared bordered matrix has positive
determinant `71 / 50 > 0`, whereas `tetraCayleyMengerMatrix l` has negative determinant
`-253 / 5000 < 0` so no Euclidean 3-simplex realizes `l` in any affine inner product space. -/
theorem erratum_sec7_cayleyMenger_unsquared_counterexample :
    let l : Sym2 (Fin 4) → ℝ := fun e ↦ if (3 : Fin 4) ∈ e then 57 / 100 else 1
    let unsquaredCM : Matrix (Fin 5) (Fin 5) ℝ :=
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
          (fun i' ↦ Fin.cases 1 (fun j' ↦ if i' = j' then 0 else l s(i', j')) j) i
    IsDiscreteMetric DiscreteConformal.tetrahedronSurface l ∧
      unsquaredCM.det = 71 / 50 ∧
      (tetraCayleyMengerMatrix l).det = -253 / 5000 ∧
      ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [MetricSpace P] [NormedAddTorsor V P] (s : Affine.Simplex ℝ P 3),
        ¬ (∀ i j : Fin 4, i ≠ j → l s(i, j) = dist (s.points i) (s.points j)) := by
  dsimp only
  let l : Sym2 (Fin 4) → ℝ := fun e ↦ if (3 : Fin 4) ∈ e then 57 / 100 else 1
  have hl_pos : ∀ e ∈ DiscreteConformal.tetrahedronSurface.edges, 0 < l e := fun e _ ↦ by
    dsimp [l]; split_ifs <;> norm_num
  have hl_tri : ∀ f ∈ DiscreteConformal.tetrahedronSurface.faces,
      ∀ i ∈ f, ∀ j ∈ f, ∀ k ∈ f, i ≠ j → j ≠ k → i ≠ k →
        l s(i, j) < l s(j, k) + l s(k, i) := by
    intro f hf i hi j hj k hk hij hjk hik
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hij | exact absurd rfl hjk | exact absurd rfl hik |
        (dsimp [l]; norm_num)
  have hus : (Matrix.of fun i j : Fin 5 ↦
      Fin.cases (Fin.cases 0 (fun _ ↦ 1) j)
        (fun i' ↦ Fin.cases 1 (fun j' ↦ if i' = j' then 0 else l s(i', j')) j) i) =
      borderMatrix5ConstBase (57 / 100) := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
      simp only [borderMatrix5ConstBase_def, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
    · simp
    · simp
    · simp
    · fin_cases i' <;> fin_cases j' <;> simp [l]
  have hdet_sq : (tetraCayleyMengerMatrix l).det = -253 / 5000 := by
    change (tetraCayleyMengerMatrix (fun e ↦ if (3 : Fin 4) ∈ e then (57 / 100 : ℝ) else 1)).det =
      -253 / 5000
    rw [det_tetraCayleyMenger_constBase (57 / 100)]
    norm_num
  refine ⟨isDiscreteMetric_iff.mpr ⟨hl_pos, hl_tri⟩, ?_, hdet_sq, ?_⟩
  · rw [hus, det_borderMatrix5ConstBase]; norm_num
  · intro V P _ _ _ _ s hs
    have h1 := tetraCayleyMengerMatrix_det_eq_simplex s l hs
    have h2 := Affine.Simplex.cayleyMengerDet_three_pos s
    linarith

end SourceErrata

end Papers.arxiv_2312_01782
