module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nijara Konch, A. Bharali, S. Pirzada, "On
   the eigenvalues and energy of the $A_\alpha$-matrix of graphs", arXiv:2304.00554,
   https://arxiv.org/abs/2304.00554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00554.SpectralPrelims

/-!
# On $A_\alpha$-Eigenvalues of Graphs

Formalizes Section 3 (`main.tex:128-237`) of Konch–Bharali–Pirzada (`arXiv:2304.00554`) on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

* `srgConvexAdjDiscriminant`, `srgConvexAdjEigPos`, `srgConvexAdjEigNeg`: $A_\alpha$-eigenvalue
  discriminant and non-principal roots for a strongly regular graph.
* `srg_convexAdjMatrix_quadratic_eq`, `srg_convexAdjSpectrum_eq`: quadratic matrix identity and
  repaired $A_\alpha$-spectrum and multiplicities of a strongly regular graph (`0 < c`,
  `r + 1 < n`, `α < 1`; see `README.md#formalization-notes` for the paper's missing square in `d`
  and swapped `±`
  signs on `m₁, m₂`).
* `cycleGraph_five_srg_convexAdjSpectrum`: explicit $A_\alpha$-spectrum of the $5$-cycle $C_5$.
* `minDegree_le_convexAdjSpectralRadius`, `convexAdjSpectralRadius_le_maxDegree`,
  `connected_convexAdjSpectralRadius_eq_minDegree_iff_isRegular`,
  `connected_convexAdjSpectralRadius_eq_maxDegree_iff_isRegular`: degree bounds
  $\delta \le p_1 \le \Delta$ and regularity characterizations for connected graphs.
* `thm_1_regular_three_eigenvalues_iso_complete`: connected $r$-regular graphs with
  $A_\alpha$-spectrum $\{r, [r\alpha + (1 - \alpha)]^a, [r\alpha - (1 - \alpha)]^b\}$ for
  $\alpha \in [0, 1)$ must have $a = 0$, $b = r = n - 1$, and $G \cong K_{r+1}$.
* `thm_2_two_distinct_convexAdjEigenvalues_iff_complete`,
  `thm_2_two_distinct_convexAdjEigenvalues_iff_iso_complete`: a connected graph of order $n \ge 2$
  with $\alpha \in [0, 1)$ has exactly two distinct $A_\alpha$-eigenvalues iff it is complete.

## Source correspondence (`main.tex`, `arXiv:2304.00554`)

* Unnumbered SRG Theorem (`L131-169`): `srgConvexAdjDiscriminant`, `srgConvexAdjEigPos`,
  `srgConvexAdjEigNeg`, `srg_convexAdjMatrix_quadratic_eq`, `srg_convexAdjSpectrum_eq`
  (repaired `d` and multiplicity signs, with explicit `0 < c`, `r + 1 < n`, `α < 1`).
* $C_5$ example (`L170`): `cycleGraph_five_srg_convexAdjSpectrum`.
* Unnumbered degree bounds (`L172-190`): `minDegree_le_convexAdjSpectralRadius`,
  `convexAdjSpectralRadius_le_maxDegree`,
  `connected_convexAdjSpectralRadius_eq_minDegree_iff_isRegular`,
  `connected_convexAdjSpectralRadius_eq_maxDegree_iff_isRegular`.
* `\label{theorem 1}` (`L193-203`): `thm_1_regular_three_eigenvalues_iso_complete`.
* `\label{theorem 2}` (`L205-237`): `thm_2_two_distinct_convexAdjEigenvalues_iff_complete`,
  `thm_2_two_distinct_convexAdjEigenvalues_iff_iso_complete`.
-/

public section

open scoped Matrix Polynomial Finset
open SimpleGraph

namespace Papers.arxiv_2304_00554

/-! ### 1. Strongly Regular Graphs and the $5$-Cycle -/

section SRGDefs

/-- Repaired discriminant $d = (2r\alpha + (1 - \alpha)(a - c))^2 +
4((r - c)(1 - \alpha)^2 - r\alpha(1 - \alpha)(a - c) - r^2\alpha^2)$ of the non-principal
$A_\alpha$-eigenvalue quadratic of an SRG with parameters `(n, r, a, c)`. -/
def srgConvexAdjDiscriminant (r a c : ℕ) (α : ℝ) : ℝ :=
  (2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ))) ^ 2 +
    4 * (((r : ℝ) - (c : ℝ)) * (1 - α) ^ 2 -
      (r : ℝ) * α * (1 - α) * ((a : ℝ) - (c : ℝ)) - (r : ℝ) ^ 2 * α ^ 2)

/-- Definitional expansion of `srgConvexAdjDiscriminant`. -/
theorem srgConvexAdjDiscriminant_def (r a c : ℕ) (α : ℝ) :
    srgConvexAdjDiscriminant r a c α =
      (2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ))) ^ 2 +
        4 * (((r : ℝ) - (c : ℝ)) * (1 - α) ^ 2 -
          (r : ℝ) * α * (1 - α) * ((a : ℝ) - (c : ℝ)) - (r : ℝ) ^ 2 * α ^ 2) := by
  rfl

/-- Factorization `srgConvexAdjDiscriminant r a c α = (1 - α)^2 * srgDiscriminant r a c`. -/
theorem srgConvexAdjDiscriminant_eq (r a c : ℕ) (α : ℝ) :
    srgConvexAdjDiscriminant r a c α = (1 - α) ^ 2 * SimpleGraph.srgDiscriminant r a c := by
  rw [srgConvexAdjDiscriminant_def, SimpleGraph.srgDiscriminant_def]
  ring

/-- Larger non-principal $A_\alpha$-eigenvalue root
$\frac{1}{2}\left(2r\alpha + (1 - \alpha)(a - c) + \sqrt{d}\right)$ of an SRG `(n, r, a, c)`. -/
noncomputable def srgConvexAdjEigPos (r a c : ℕ) (α : ℝ) : ℝ :=
  (2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ)) +
    Real.sqrt (srgConvexAdjDiscriminant r a c α)) / 2

/-- Definitional expansion of `srgConvexAdjEigPos`. -/
theorem srgConvexAdjEigPos_def (r a c : ℕ) (α : ℝ) :
    srgConvexAdjEigPos r a c α =
      (2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ)) +
        Real.sqrt (srgConvexAdjDiscriminant r a c α)) / 2 := by
  rfl

/-- Smaller non-principal $A_\alpha$-eigenvalue root
$\frac{1}{2}\left(2r\alpha + (1 - \alpha)(a - c) - \sqrt{d}\right)$ of an SRG `(n, r, a, c)`. -/
noncomputable def srgConvexAdjEigNeg (r a c : ℕ) (α : ℝ) : ℝ :=
  (2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ)) -
    Real.sqrt (srgConvexAdjDiscriminant r a c α)) / 2

/-- Definitional expansion of `srgConvexAdjEigNeg`. -/
theorem srgConvexAdjEigNeg_def (r a c : ℕ) (α : ℝ) :
    srgConvexAdjEigNeg r a c α =
      (2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ)) -
        Real.sqrt (srgConvexAdjDiscriminant r a c α)) / 2 := by
  rfl

/-- For `α ≤ 1`, `srgConvexAdjEigPos r a c α = α * r + (1 - α) * srgEigPos r a c`. -/
theorem srgConvexAdjEigPos_eq_of_le_one {r a c : ℕ} {α : ℝ} (hα : α ≤ 1) :
    srgConvexAdjEigPos r a c α = α * (r : ℝ) + (1 - α) * SimpleGraph.srgEigPos r a c := by
  rw [srgConvexAdjEigPos_def, srgConvexAdjDiscriminant_eq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sub_nonneg.mpr hα), SimpleGraph.srgEigPos_def]
  ring

/-- For `α ≤ 1`, `srgConvexAdjEigNeg r a c α = α * r + (1 - α) * srgEigNeg r a c`. -/
theorem srgConvexAdjEigNeg_eq_of_le_one {r a c : ℕ} {α : ℝ} (hα : α ≤ 1) :
    srgConvexAdjEigNeg r a c α = α * (r : ℝ) + (1 - α) * SimpleGraph.srgEigNeg r a c := by
  rw [srgConvexAdjEigNeg_def, srgConvexAdjDiscriminant_eq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sub_nonneg.mpr hα), SimpleGraph.srgEigNeg_def]
  ring

end SRGDefs

section SRGSpectrum

private lemma isRegularOfDegree_convexAdjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    G.convexAdjMatrix α = (α * (r : ℝ)) • (1 : Matrix V V ℝ) + (1 - α) • G.adjMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [hreg u]
  · simp [huv]

private lemma charpoly_affine_of_isHermitian {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (a b : ℝ) :
    (a • (1 : Matrix V V ℝ) + b • A).charpoly =
      ∏ i : V, (Polynomial.X - Polynomial.C (a + b * hA.eigenvalues i)) := by
  let U := hA.eigenvectorUnitary
  have hdiag : a • (1 : Matrix V V ℝ) + b • A =
      Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ a + b * hA.eigenvalues i) := by
    have h1 : (1 : Matrix V V ℝ) = Unitary.conjStarAlgAut ℝ _ U (1 : Matrix V V ℝ) := by simp
    conv_lhs => rw [hA.spectral_theorem, h1]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc]
  simp [Matrix.charpoly_diagonal]

private lemma isRegularOfDegree_convexAdjSpectrum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hreg : G.IsRegularOfDegree r) (α : ℝ) :
    G.convexAdjSpectrum α =
      ((G.adjMatrix ℝ).charpoly.roots).map (fun μ ↦ α * (r : ℝ) + (1 - α) * μ) := by
  have hA := G.isHermitian_adjMatrix_real
  have hcp : G.convexAdjCharpoly α =
      ∏ i : V, (Polynomial.X - Polynomial.C (α * (r : ℝ) + (1 - α) * hA.eigenvalues i)) := by
    rw [convexAdjCharpoly_def, isRegularOfDegree_convexAdjMatrix_eq hreg α]
    exact charpoly_affine_of_isHermitian hA (α * (r : ℝ)) (1 - α)
  have hroots :
      ((G.adjMatrix ℝ).charpoly).roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa [RCLike.ofReal_real_eq_id] using hA.roots_charpoly_eq_eigenvalues
  rw [convexAdjSpectrum_def, hcp, hroots, Multiset.map_map,
    show (∏ i : V, (Polynomial.X - Polynomial.C (α * (r : ℝ) + (1 - α) * hA.eigenvalues i))) =
      ((Finset.univ.val.map fun i : V ↦ α * (r : ℝ) + (1 - α) * hA.eigenvalues i).map fun x ↦
        Polynomial.X - Polynomial.C x).prod by rw [Multiset.map_map]; rfl,
    Polynomial.roots_multiset_prod_X_sub_C]
  rfl

/-- Quadratic matrix identity for $A_\alpha(G)$ of a strongly regular graph `G` with parameters
`(n, r, a, c)`:
$A_\alpha^2 - \{2r\alpha + (1 - \alpha)(a - c)\} A_\alpha -
\{(r - c)(1 - \alpha)^2 - r\alpha(1 - \alpha)(a - c) - r^2\alpha^2\} I = c(1 - \alpha)^2 J$. -/
theorem srg_convexAdjMatrix_quadratic_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n r a c : ℕ}
    (hG : G.IsSRGWith n r a c) (α : ℝ) :
    G.convexAdjMatrix α ^ 2 -
        (2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ))) • G.convexAdjMatrix α -
        (((r : ℝ) - (c : ℝ)) * (1 - α) ^ 2 -
          (r : ℝ) * α * (1 - α) * ((a : ℝ) - (c : ℝ)) - (r : ℝ) ^ 2 * α ^ 2) •
          (1 : Matrix V V ℝ) =
      ((c : ℝ) * (1 - α) ^ 2) • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  have hA : G.convexAdjMatrix α =
      (α * (r : ℝ)) • (1 : Matrix V V ℝ) + (1 - α) • G.adjMatrix ℝ :=
    isRegularOfDegree_convexAdjMatrix_eq hG.regular α
  have hsq : G.convexAdjMatrix α ^ 2 =
      ((α * (r : ℝ)) ^ 2) • (1 : Matrix V V ℝ) +
        (2 * (α * (r : ℝ)) * (1 - α)) • G.adjMatrix ℝ +
        ((1 - α) ^ 2) • (G.adjMatrix ℝ ^ 2) := by
    rw [hA, sq]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    rw [← sq (G.adjMatrix ℝ)]
    ext u v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hbapat := lemma_bapat_srg_matrix_sq ℝ hG
  ext u v
  have hbv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hbapat
  have hAv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hA
  have hsqv := congrArg (fun M : Matrix V V ℝ ↦ M u v) hsq
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul] at hbv hAv hsqv ⊢
  rw [hsqv, hAv, hbv]
  ring

/-- $A_\alpha$-spectrum and repaired closed-form multiplicities of a strongly regular graph `G` with
parameters `(n, r, a, c)`, `0 < c`, `r + 1 < n`, and `α < 1`. -/
theorem srg_convexAdjSpectrum_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n r a c : ℕ}
    (hG : G.IsSRGWith n r a c) (hc : 0 < c) (hrn : r + 1 < n) {α : ℝ} (hα : α < 1) :
    G.convexAdjSpectrum α =
        {(r : ℝ)} +
          Multiset.replicate (convexAdjMultiplicity G α (srgConvexAdjEigPos r a c α))
            (srgConvexAdjEigPos r a c α) +
          Multiset.replicate (convexAdjMultiplicity G α (srgConvexAdjEigNeg r a c α))
            (srgConvexAdjEigNeg r a c α) ∧
      convexAdjMultiplicity G α (r : ℝ) = 1 ∧
      (convexAdjMultiplicity G α (srgConvexAdjEigPos r a c α) : ℝ) =
        1 / 2 * (((n : ℝ) - 1) -
          ((2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ))) * ((n : ℝ) - 1) +
            2 * ((r : ℝ) - 2 * α * (#G.edgeFinset : ℝ))) /
              Real.sqrt (srgConvexAdjDiscriminant r a c α)) ∧
      (convexAdjMultiplicity G α (srgConvexAdjEigNeg r a c α) : ℝ) =
        1 / 2 * (((n : ℝ) - 1) +
          ((2 * (r : ℝ) * α + (1 - α) * ((a : ℝ) - (c : ℝ))) * ((n : ℝ) - 1) +
            2 * ((r : ℝ) - 2 * α * (#G.edgeFinset : ℝ))) /
              Real.sqrt (srgConvexAdjDiscriminant r a c α)) := by
  have hthree := hG.hasThreeEigenvalues hc hrn
  let mPos := G.eigenvalueMultiplicity (srgEigPos r a c)
  let mNeg := G.eigenvalueMultiplicity (srgEigNeg r a c)
  have hadj_roots : ((G.adjMatrix ℝ).charpoly).roots =
      {(r : ℝ)} + Multiset.replicate mPos (srgEigPos r a c) +
        Multiset.replicate mNeg (srgEigNeg r a c) := by
    have h1 := Polynomial.X_sub_C_ne_zero (r : ℝ)
    have h2 : (Polynomial.X - Polynomial.C (srgEigPos r a c)) ^ mPos ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have h3 : (Polynomial.X - Polynomial.C (srgEigNeg r a c)) ^ mNeg ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [hthree.charpoly_eq, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  have hspec_base : G.convexAdjSpectrum α =
      {(r : ℝ)} + Multiset.replicate mPos (srgConvexAdjEigPos r a c α) +
        Multiset.replicate mNeg (srgConvexAdjEigNeg r a c α) := by
    rw [isRegularOfDegree_convexAdjSpectrum_eq hG.regular α, hadj_roots,
      Multiset.map_add, Multiset.map_add, Multiset.map_singleton,
      Multiset.map_replicate, Multiset.map_replicate,
      show α * (r : ℝ) + (1 - α) * (r : ℝ) = (r : ℝ) by ring,
      srgConvexAdjEigPos_eq_of_le_one hα.le, srgConvexAdjEigNeg_eq_of_le_one hα.le]
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hlt1 : srgConvexAdjEigNeg r a c α < srgConvexAdjEigPos r a c α := by
    rw [srgConvexAdjEigNeg_eq_of_le_one hα.le, srgConvexAdjEigPos_eq_of_le_one hα.le]
    nlinarith [hthree.lt_left]
  have hlt2 : srgConvexAdjEigPos r a c α < (r : ℝ) := by
    rw [srgConvexAdjEigPos_eq_of_le_one hα.le]
    nlinarith [hthree.lt_right]
  have hm_r : convexAdjMultiplicity G α (r : ℝ) = 1 := by
    rw [convexAdjMultiplicity_def, hspec_base, Multiset.count_add, Multiset.count_add,
      Multiset.count_singleton_self, Multiset.count_replicate, Multiset.count_replicate]
    simp [hlt2.ne, (hlt1.trans hlt2).ne]
  have hm_pos : convexAdjMultiplicity G α (srgConvexAdjEigPos r a c α) = mPos := by
    rw [convexAdjMultiplicity_def, hspec_base, Multiset.count_add, Multiset.count_add,
      Multiset.count_singleton, Multiset.count_replicate, Multiset.count_replicate]
    simp [hlt2.ne, hlt1.ne]
  have hm_neg : convexAdjMultiplicity G α (srgConvexAdjEigNeg r a c α) = mNeg := by
    rw [convexAdjMultiplicity_def, hspec_base, Multiset.count_add, Multiset.count_add,
      Multiset.count_singleton, Multiset.count_replicate, Multiset.count_replicate]
    simp [(hlt1.trans hlt2).ne, hlt1.ne']
  have hedges : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) * (r : ℝ) := by
    have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      simpa using congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
    have hreg_sum : ∑ _v : V, (r : ℝ) = (n : ℝ) * (r : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, hG.card, nsmul_eq_mul]
    rw [← hsum, ← hreg_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hG.regular v]
  have hsqrt_pos : 0 < Real.sqrt (SimpleGraph.srgDiscriminant r a c) :=
    Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hc hrn)
  have hsqrt_d :
      Real.sqrt (srgConvexAdjDiscriminant r a c α) =
        (1 - α) * Real.sqrt (SimpleGraph.srgDiscriminant r a c) := by
    rw [srgConvexAdjDiscriminant_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1α.le]
  refine ⟨?_, hm_r, ?_, ?_⟩
  · rwa [hm_pos, hm_neg]
  · rw [hm_pos, hG.eigenvalueMultiplicity_srgEigPos_eq hc hrn, hsqrt_d,
      show 2 * α * (#G.edgeFinset : ℝ) = α * (2 * (#G.edgeFinset : ℝ)) by ring, hedges]
    field_simp [h1α.ne', hsqrt_pos.ne']
    ring
  · rw [hm_neg, hG.eigenvalueMultiplicity_srgEigNeg_eq hc hrn, hsqrt_d,
      show 2 * α * (#G.edgeFinset : ℝ) = α * (2 * (#G.edgeFinset : ℝ)) by ring, hedges]
    field_simp [h1α.ne', hsqrt_pos.ne']
    ring

/-- Discriminant of the non-principal $A_\alpha$-eigenvalues for $C_5$
(`(n, r, a, c) = (5, 2, 0, 1)`). -/
theorem srgConvexAdjDiscriminant_two_zero_one (α : ℝ) :
    srgConvexAdjDiscriminant 2 0 1 α = 5 * (1 - 2 * α + α ^ 2) := by
  rw [srgConvexAdjDiscriminant_eq, SimpleGraph.srgDiscriminant_def]
  norm_num
  ring

/-- Larger non-principal $A_\alpha$-eigenvalue of $C_5$ for `α ≤ 1`. -/
theorem srgConvexAdjEigPos_two_zero_one {α : ℝ} (hα : α ≤ 1) :
    srgConvexAdjEigPos 2 0 1 α = (5 * α - 1 + Real.sqrt 5 * (1 - α)) / 2 := by
  rw [srgConvexAdjEigPos_eq_of_le_one hα, SimpleGraph.srgEigPos_def,
    SimpleGraph.srgDiscriminant_def]
  norm_num
  ring

/-- Smaller non-principal $A_\alpha$-eigenvalue of $C_5$ for `α ≤ 1`. -/
theorem srgConvexAdjEigNeg_two_zero_one {α : ℝ} (hα : α ≤ 1) :
    srgConvexAdjEigNeg 2 0 1 α = (5 * α - 1 - Real.sqrt 5 * (1 - α)) / 2 := by
  rw [srgConvexAdjEigNeg_eq_of_le_one hα, SimpleGraph.srgEigNeg_def,
    SimpleGraph.srgDiscriminant_def]
  norm_num
  ring

/-- Exact $A_\alpha$-spectrum of the $5$-cycle `cycleGraph 5` (`(5, 2, 0, 1)`-SRG). -/
theorem cycleGraph_five_srg_convexAdjSpectrum (α : ℝ) :
    (cycleGraph 5).convexAdjSpectrum α =
      {(2 : ℝ)} +
        Multiset.replicate 2 ((5 * α - 1 - Real.sqrt 5 * (1 - α)) / 2) +
        Multiset.replicate 2 ((5 * α - 1 + Real.sqrt 5 * (1 - α)) / 2) := by
  have hthree := SimpleGraph.hasThreeEigenvalues_cycleGraph_five
  have hm1 := SimpleGraph.eigenvalueMultiplicity_cycleGraph_five_pos
  have hm2 := SimpleGraph.eigenvalueMultiplicity_cycleGraph_five_neg
  have hadj_roots : ((cycleGraph 5).adjMatrix ℝ).charpoly.roots =
      {(2 : ℝ)} + Multiset.replicate 2 ((Real.sqrt 5 - 1) / 2) +
        Multiset.replicate 2 ((-1 - Real.sqrt 5) / 2) := by
    have h1 := Polynomial.X_sub_C_ne_zero (2 : ℝ)
    have h2 : (Polynomial.X - Polynomial.C ((Real.sqrt 5 - 1) / 2)) ^ 2 ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have h3 : (Polynomial.X - Polynomial.C ((-1 - Real.sqrt 5) / 2)) ^ 2 ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have hcp := hthree.charpoly_eq
    rw [hm1, hm2] at hcp
    rw [hcp, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  rw [isRegularOfDegree_convexAdjSpectrum_eq SimpleGraph.isSRGWith_cycleGraph_five.regular α,
    hadj_roots, Multiset.map_add, Multiset.map_add, Multiset.map_singleton,
    Multiset.map_replicate, Multiset.map_replicate]
  simp only [Nat.cast_ofNat]
  rw [show α * 2 + (1 - α) * 2 = (2 : ℝ) by ring,
    show α * 2 + (1 - α) * ((Real.sqrt 5 - 1) / 2) =
      (5 * α - 1 + Real.sqrt 5 * (1 - α)) / 2 by ring,
    show α * 2 + (1 - α) * ((-1 - Real.sqrt 5) / 2) =
      (5 * α - 1 - Real.sqrt 5 * (1 - α)) / 2 by ring,
    add_assoc, add_comm (Multiset.replicate 2 ((5 * α - 1 + Real.sqrt 5 * (1 - α)) / 2)),
    ← add_assoc]

end SRGSpectrum

/-! ### 2. Degree Bounds for the $A_\alpha$-Spectral Radius -/

section SpectralRadiusBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma convexAdjMatrix_mulVec_ones (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (u : V) :
    (G.convexAdjMatrix α *ᵥ Function.const V 1) u = (G.degree u : ℝ) := by
  rw [convexAdjMatrix_mulVec_apply]
  simp only [Function.const_apply, mul_one, Finset.sum_const,
    G.card_neighborFinset_eq_degree, nsmul_eq_mul]
  ring

private lemma sum_degree_mul_eq_spectralRadius_mul_sum {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {v : V → ℝ}
    (heig : G.convexAdjMatrix α *ᵥ v = (G.isSymm_convexAdjMatrix α).maxEigenvalue • v) :
    G.convexAdjSpectralRadius α * ∑ u : V, v u = ∑ u : V, (G.degree u : ℝ) * v u := by
  let ones : V → ℝ := Function.const V 1
  have h1 : ones ⬝ᵥ (G.convexAdjMatrix α *ᵥ v) = G.convexAdjSpectralRadius α * ∑ u : V, v u := by
    rw [heig, dotProduct_smul, smul_eq_mul, G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1]
    simp [ones, dotProduct]
  have h2 : ones ⬝ᵥ (G.convexAdjMatrix α *ᵥ v) = ∑ u : V, (G.degree u : ℝ) * v u := by
    rw [(G.isSymm_convexAdjMatrix α).dotProduct_mulVec_comm, dotProduct_comm v _]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [ones]
    rw [convexAdjMatrix_mulVec_ones]
  exact h1.symm.trans h2

/-- Lower bound $\delta(G) \le \rho(A_\alpha(G))$ for $\alpha \in [0, 1]$ on any nonempty finite
graph. -/
theorem minDegree_le_convexAdjSpectralRadius [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (G.minDegree : ℝ) ≤ G.convexAdjSpectralRadius α := by
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
  have hsum_pos : 0 < ∑ u : V, v u :=
    Finset.sum_pos' (fun u _ ↦ hv_nn u) ⟨u₀, Finset.mem_univ u₀, (hv_nn u₀).lt_of_ne' hu₀⟩
  have hid := sum_degree_mul_eq_spectralRadius_mul_sum hα0 hα1 heig
  have hle : (G.minDegree : ℝ) * ∑ u : V, v u ≤ G.convexAdjSpectralRadius α * ∑ u : V, v u := by
    rw [hid, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (hv_nn u)
    exact_mod_cast G.minDegree_le_degree u
  exact le_of_mul_le_mul_right hle hsum_pos

/-- Upper bound $\rho(A_\alpha(G)) \le \Delta(G)$ for $\alpha \in [0, 1]$ on any nonempty finite
graph. -/
theorem convexAdjSpectralRadius_le_maxDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.convexAdjSpectralRadius α ≤ (G.maxDegree : ℝ) := by
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
  have hsum_pos : 0 < ∑ u : V, v u :=
    Finset.sum_pos' (fun u _ ↦ hv_nn u) ⟨u₀, Finset.mem_univ u₀, (hv_nn u₀).lt_of_ne' hu₀⟩
  have hid := sum_degree_mul_eq_spectralRadius_mul_sum hα0 hα1 heig
  have hle : G.convexAdjSpectralRadius α * ∑ u : V, v u ≤ (G.maxDegree : ℝ) * ∑ u : V, v u := by
    rw [hid, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (hv_nn u)
    exact_mod_cast G.degree_le_maxDegree u
  exact le_of_mul_le_mul_right hle hsum_pos

/-- For a connected graph and $\alpha \in [0, 1)$, $\rho(A_\alpha(G)) = \delta(G)$ iff `G` is
regular. -/
theorem connected_convexAdjSpectralRadius_eq_minDegree_iff_isRegular {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.convexAdjSpectralRadius α = (G.minDegree : ℝ) ↔ G.IsRegular := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro heq
    obtain ⟨v, hv_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_convexAdjMatrix hα0 hα1
    have hid := sum_degree_mul_eq_spectralRadius_mul_sum hα0 hα1.le heig
    rw [heq, Finset.mul_sum] at hid
    have hdiff : ∑ u : V, ((G.degree u : ℝ) - (G.minDegree : ℝ)) * v u = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hid, sub_self]
    have hzero : ∀ u ∈ Finset.univ, ((G.degree u : ℝ) - (G.minDegree : ℝ)) * v u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast G.minDegree_le_degree u))
          (hv_pos u).le).mp hdiff
    refine (G.isRegular_iff).mpr ⟨G.minDegree, fun u ↦ ?_⟩
    rcases mul_eq_zero.mp (hzero u (Finset.mem_univ u)) with hu | hv0
    · exact Nat.cast_injective (sub_eq_zero.mp hu)
    · exact absurd hv0 (hv_pos u).ne'
  · intro hreg
    obtain ⟨r, hr⟩ := (G.isRegular_iff).mp hreg
    have hmin : G.minDegree = r := hr.minDegree_eq
    have hmax : G.maxDegree = r := hr.maxDegree_eq
    have hlo := minDegree_le_convexAdjSpectralRadius G hα0 hα1.le
    have hhi := convexAdjSpectralRadius_le_maxDegree G hα0 hα1.le
    rw [hmin] at hlo
    rw [hmax] at hhi
    rw [hmin]
    exact le_antisymm hhi hlo

/-- For a connected graph and $\alpha \in [0, 1)$, $\rho(A_\alpha(G)) = \Delta(G)$ iff `G` is
regular. -/
theorem connected_convexAdjSpectralRadius_eq_maxDegree_iff_isRegular {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    G.convexAdjSpectralRadius α = (G.maxDegree : ℝ) ↔ G.IsRegular := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro heq
    obtain ⟨v, hv_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_convexAdjMatrix hα0 hα1
    have hid := sum_degree_mul_eq_spectralRadius_mul_sum hα0 hα1.le heig
    rw [heq, Finset.mul_sum] at hid
    have hdiff : ∑ u : V, ((G.maxDegree : ℝ) - (G.degree u : ℝ)) * v u = 0 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← hid, sub_self]
    have hzero : ∀ u ∈ Finset.univ, ((G.maxDegree : ℝ) - (G.degree u : ℝ)) * v u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        mul_nonneg (sub_nonneg.mpr (by exact_mod_cast G.degree_le_maxDegree u))
          (hv_pos u).le).mp hdiff
    refine (G.isRegular_iff).mpr ⟨G.maxDegree, fun u ↦ ?_⟩
    rcases mul_eq_zero.mp (hzero u (Finset.mem_univ u)) with hu | hv0
    · exact Nat.cast_injective (sub_eq_zero.mp hu).symm
    · exact absurd hv0 (hv_pos u).ne'
  · intro hreg
    obtain ⟨r, hr⟩ := (G.isRegular_iff).mp hreg
    have hmin : G.minDegree = r := hr.minDegree_eq
    have hmax : G.maxDegree = r := hr.maxDegree_eq
    have hlo := minDegree_le_convexAdjSpectralRadius G hα0 hα1.le
    have hhi := convexAdjSpectralRadius_le_maxDegree G hα0 hα1.le
    rw [hmin] at hlo
    rw [hmax] at hhi
    rw [hmax]
    exact le_antisymm hhi hlo

end SpectralRadiusBounds

/-! ### 3. Theorem 1: Regular Graphs with Spectrum $\{r, [r\alpha + (1-\alpha)]^a,
[r\alpha - (1-\alpha)]^b\}$ -/

section Theorem1

private lemma connected_isRegularOfDegree_one_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hreg : G.IsRegularOfDegree 1) :
    Fintype.card V = 2 := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  have hdeg0 : (G.neighborFinset v₀).card = 1 := by
    rw [G.card_neighborFinset_eq_degree, hreg v₀]
  obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hdeg0
  have hadj0 : G.Adj v₀ w₀ :=
    (G.mem_neighborFinset v₀ w₀).mp (hw₀ ▸ Finset.mem_singleton_self w₀)
  have hne0 : v₀ ≠ w₀ := hadj0.ne
  have hw_nbr : G.neighborFinset w₀ = {v₀} := by
    have hdegw : (G.neighborFinset w₀).card = 1 := by
      rw [G.card_neighborFinset_eq_degree, hreg w₀]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdegw
    have hv_mem : v₀ ∈ G.neighborFinset w₀ := (G.mem_neighborFinset w₀ v₀).mpr hadj0.symm
    rw [hz, Finset.mem_singleton] at hv_mem
    rwa [← hv_mem] at hz
  have hwalk : ∀ {u x : V} (p : G.Walk u x), u = v₀ ∨ u = w₀ → x = v₀ ∨ x = w₀ := by
    intro u x p hu
    induction p with
    | nil => exact hu
    | @cons a b c hab _ ih =>
      apply ih
      rcases hu with ha | ha
      · rw [ha] at hab
        have hb : b ∈ ({w₀} : Finset V) := hw₀ ▸ (G.mem_neighborFinset v₀ b).mpr hab
        exact Or.inr (Finset.mem_singleton.mp hb)
      · rw [ha] at hab
        have hb : b ∈ ({v₀} : Finset V) := hw_nbr ▸ (G.mem_neighborFinset w₀ b).mpr hab
        exact Or.inl (Finset.mem_singleton.mp hb)
  have huniv : Finset.univ = ({v₀, w₀} : Finset V) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨p⟩ := hG v₀ x
    exact hwalk p (Or.inl rfl)
  rw [← Finset.card_univ, huniv, Finset.card_pair hne0]

private lemma isRegularOfDegree_card_sub_one_eq_top {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree (Fintype.card V - 1)) :
    G = ⊤ := by
  classical
  ext u v
  constructor
  · exact fun h ↦ h.ne
  · intro huv
    by_contra hna
    have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := by
      intro w hw
      have hwu : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      exact Finset.mem_erase.mpr ⟨fun h ↦ hna (h ▸ hwu),
        Finset.mem_erase.mpr ⟨hwu.ne.symm, Finset.mem_univ w⟩⟩
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hreg u,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
    omega

/-- For a connected $r$-regular finite simple graph `G` on `V` and $\alpha < 1$, if
$\mathrm{Spec}(A_\alpha(G)) = \{r, [r\alpha + (1 - \alpha)]^a, [r\alpha - (1 - \alpha)]^b\}$,
then $a = 0$, $b = r = |V| - 1$, $G = \top$, and $G \cong K_{r+1}$. -/
theorem thm_1_regular_three_eigenvalues_iso_complete {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {r : ℕ}
    (hreg : G.IsRegularOfDegree r) {α : ℝ} (hα1 : α < 1) {a b : ℕ}
    (hspec : G.convexAdjSpectrum α =
      {(r : ℝ)} + Multiset.replicate a ((r : ℝ) * α + (1 - α)) +
        Multiset.replicate b ((r : ℝ) * α - (1 - α))) :
    a = 0 ∧ b = r ∧ r = Fintype.card V - 1 ∧ G = ⊤ ∧
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (r + 1)))) := by
  have : Nonempty V := hG.nonempty
  let n : ℕ := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  have hcard : 1 + a + b = n := by
    have h1 := G.card_convexAdjSpectrum α
    rw [hspec] at h1
    simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_replicate] at h1
    exact h1
  have hedges : 2 * (#G.edgeFinset : ℝ) = (n : ℝ) * (r : ℝ) := by
    have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      simpa using congrArg (Nat.cast (R := ℝ)) G.sum_degrees_eq_twice_card_edges
    have hreg_sum : ∑ _v : V, (r : ℝ) = (n : ℝ) * (r : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hsum, ← hreg_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hreg v]
  have hzag : G.firstZagrebIndex = (n : ℝ) * (r : ℝ) ^ 2 := by
    rw [G.firstZagrebIndex_eq_sum_degree_sq]
    have hreg_sq : ∑ _v : V, (r : ℝ) ^ 2 = (n : ℝ) * (r : ℝ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← hreg_sq]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hreg v]
  have htr : (r : ℝ) + (a : ℝ) * ((r : ℝ) * α + (1 - α)) +
      (b : ℝ) * ((r : ℝ) * α - (1 - α)) = α * (n : ℝ) * (r : ℝ) := by
    have hsum1 := lemma_2_sum_eigenvalues G α
    have hspec_sum : (G.convexAdjSpectrum α).sum =
        ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i := by
      rw [convexAdjSpectrum_eq_map_univ_sorted, ← Finset.sum_eq_multiset_sum]
    rw [← hspec_sum, hspec] at hsum1
    simp only [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul]
      at hsum1
    rw [show 2 * α * (#G.edgeFinset : ℝ) = α * (2 * (#G.edgeFinset : ℝ)) by ring, hedges] at hsum1
    linarith
  have hsq : (r : ℝ) ^ 2 + (a : ℝ) * ((r : ℝ) * α + (1 - α)) ^ 2 +
      (b : ℝ) * ((r : ℝ) * α - (1 - α)) ^ 2 =
      α ^ 2 * ((n : ℝ) * (r : ℝ) ^ 2) + (1 - α) ^ 2 * ((n : ℝ) * (r : ℝ)) := by
    have hsum2 := lemma_2_sum_sq_eigenvalues G α
    have hspec_sq : ((G.convexAdjSpectrum α).map (· ^ 2)).sum =
        ∑ i : Fin (Fintype.card V), G.sortedConvexAdjEigenvalue α i ^ 2 := by
      rw [convexAdjSpectrum_eq_map_univ_sorted, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
      rfl
    rw [← hspec_sq, hspec] at hsum2
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
      Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate, nsmul_eq_mul] at hsum2
    rw [hzag, hedges] at hsum2
    exact hsum2
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hcardR : (1 : ℝ) + (a : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hcard
  have hdiff_ab : (b : ℝ) - (a : ℝ) = (r : ℝ) := by
    have hfac : ((r : ℝ) + (a : ℝ) - (b : ℝ)) * (1 - α) = 0 := by
      linear_combination htr - (r : ℝ) * α * hcardR
    have := (mul_eq_zero.mp hfac).resolve_right h1α
    linarith
  have hr_factor : ((r : ℝ) - 1) * ((r : ℝ) - ((n : ℝ) - 1)) = 0 := by
    have hfac : (1 - α) ^ 2 * (((r : ℝ) - 1) * ((r : ℝ) - ((n : ℝ) - 1))) = 0 := by
      linear_combination hsq - ((r : ℝ) * α) ^ 2 * hcardR +
        2 * (r : ℝ) * α * (1 - α) * hdiff_ab - (1 - α) ^ 2 * hcardR
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 h1α)
  have hr_eq : r = n - 1 := by
    rcases mul_eq_zero.mp hr_factor with hr1 | hrn
    · have hr_nat : r = 1 := by exact_mod_cast sub_eq_zero.mp hr1
      subst hr_nat
      have hn2 := connected_isRegularOfDegree_one_card hG hreg
      dsimp only [n] at hn2 ⊢
      omega
    · have hrR : (r : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn_pos, Nat.cast_one]
        exact sub_eq_zero.mp hrn
      exact Nat.cast_injective hrR
  have ha0 : a = 0 := by
    have hb_nat : b = a + r := by
      have : (b : ℝ) = ((a + r : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.cast_injective this
    omega
  have hbr : b = r := by omega
  have htop : G = ⊤ := isRegularOfDegree_card_sub_one_eq_top (hr_eq ▸ hreg)
  have hiso : Nonempty (G ≃g (⊤ : SimpleGraph (Fin (r + 1)))) := by
    have hcard_fin : Fintype.card V = Fintype.card (Fin (r + 1)) := by
      rw [Fintype.card_fin]
      change n = r + 1
      omega
    let e := Fintype.equivOfCardEq hcard_fin
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }⟩
    subst htop
    simp [e.injective.eq_iff]
  exact ⟨ha0, hbr, hr_eq, htop, hiso⟩

end Theorem1

/-! ### 4. Theorem 2: Graphs with Exactly Two Distinct $A_\alpha$-Eigenvalues -/

section Theorem2

private lemma exists_nonadj_degree_le {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hne : G ≠ ⊤) :
    ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧ G.degree v ≤ G.degree u := by
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra h
    push Not at h
    exact hne (by ext u v; exact ⟨fun hadj ↦ hadj.ne, h u v⟩)
  obtain ⟨u, v, huv, hna⟩ := hex
  by_cases hdeg : G.degree v ≤ G.degree u
  · exact ⟨u, v, huv, hna, hdeg⟩
  · exact ⟨v, u, huv.symm, fun h ↦ hna h.symm, le_of_not_ge hdeg⟩

private lemma exists_adj_of_connected_of_two_le_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    ∃ u' : V, G.Adj v u' := by
  have hex_ne : ∃ w : V, w ≠ v := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    by_cases ha : a = v
    · exact ⟨b, fun hb ↦ hab (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  obtain ⟨w, hw⟩ := hex_ne
  obtain ⟨p⟩ := hG v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma charpoly_isHermitian_fin_two {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsHermitian) :
    B.charpoly =
      (Polynomial.X - Polynomial.C (hB.eigenvalues₀ 0)) *
        (Polynomial.X - Polynomial.C (hB.eigenvalues₀ 1)) := by
  rw [hB.charpoly_eq]
  refine (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin 2)).symm _
    (fun i ↦ Polynomial.X - Polynomial.C (hB.eigenvalues₀ i)) fun i ↦ ?_).trans
    (Fin.prod_univ_two _)
  simp [Matrix.IsHermitian.eigenvalues]

private lemma eigenvalues₀_fin_two_one_eq_of_charpoly {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.IsHermitian) {a b : ℝ} (hab : b ≤ a)
    (hcp : B.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
    hB.eigenvalues₀ 1 = b := by
  let g : Fin 2 → ℝ := ![a, b]
  have hg : Antitone g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hab
    · exact absurd hij (by decide)
    · exact le_rfl
  have hroots : B.charpoly.roots = Multiset.map g Finset.univ.val := by
    have h1 := Polynomial.X_sub_C_ne_zero a
    have h2 := Polynomial.X_sub_C_ne_zero b
    rw [hcp, Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Fin.univ_val_map, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  have hsort := hB.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ g = g from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hg.sortedGE_ofFn)] at hsort
  exact congrFun (List.ofFn_injective hsort.symm) 1

/-- For $0 \le \alpha < 1$, a connected finite simple graph `G` of order $n \ge 2$ has exactly
two distinct $A_\alpha$-eigenvalues iff `G = ⊤`. -/
theorem thm_2_two_distinct_convexAdjEigenvalues_iff_complete {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (G.convexAdjSpectrum α).toFinset.card = 2 ↔ G = ⊤ := by
  constructor
  · intro hcard
    by_contra hntop
    have hpos : 0 < Fintype.card V := by omega
    let z0 : Fin (Fintype.card V) := ⟨0, hpos⟩
    let z1 : Fin (Fintype.card V) := ⟨1, by omega⟩
    let zlast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
    let β : ℝ := G.sortedConvexAdjEigenvalue α z0
    let γ : ℝ := G.sortedConvexAdjEigenvalue α z1
    have hlt : γ < β :=
      proposition_1_sortedConvexAdjEigenvalue_lt_zero hG hα0 hα1 (i := z1) (by dsimp [z1]; omega)
    have hmem0 : β ∈ (G.convexAdjSpectrum α).toFinset := by
      rw [Multiset.mem_toFinset, convexAdjSpectrum_eq_map_univ_sorted]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ z0)
    have hmem1 : γ ∈ (G.convexAdjSpectrum α).toFinset := by
      rw [Multiset.mem_toFinset, convexAdjSpectrum_eq_map_univ_sorted]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ z1)
    have hsub : ({β, γ} : Finset ℝ) ⊆ (G.convexAdjSpectrum α).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hfinset : (G.convexAdjSpectrum α).toFinset = {β, γ} :=
      (Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard, Finset.card_pair hlt.ne'])).symm
    have htail : ∀ i : Fin (Fintype.card V), 0 < i.1 → G.sortedConvexAdjEigenvalue α i = γ := by
      intro i hi
      have hmem : G.sortedConvexAdjEigenvalue α i ∈ ({β, γ} : Finset ℝ) := by
        rw [← hfinset, Multiset.mem_toFinset, convexAdjSpectrum_eq_map_univ_sorted]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
      have hlti := proposition_1_sortedConvexAdjEigenvalue_lt_zero hG hα0 hα1 hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hlti.ne
    have hγ_last : (G.isHermitian_convexAdjMatrix α).eigenvalues₀ zlast = γ := by
      simpa [sortedConvexAdjEigenvalue_def] using htail zlast (by dsimp [zlast]; omega)
    have hγ_one : (G.isHermitian_convexAdjMatrix α).eigenvalues₀ z1 = γ := rfl
    obtain ⟨u, v, huv, hna, hdeg⟩ := exists_nonadj_degree_le hntop
    let f : Fin 2 ↪ V := ⟨![u, v], fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (hij : u = v) huv
      · exact absurd (hij : v = u) huv.symm
      · rfl⟩
    have hf0 : f 0 = u := rfl
    have hf1 : f 1 = v := rfl
    let M : Matrix (Fin 2) (Fin 2) ℝ := (G.convexAdjMatrix α).submatrix f f
    have hM_diag : M = Matrix.diagonal ![α * (G.degree u : ℝ), α * (G.degree v : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [M, hf0]
      · simp [M, hf0, hf1, convexAdjMatrix_apply_of_ne_not_adj α huv hna]
      · simp [M, hf0, hf1, convexAdjMatrix_apply_of_ne_not_adj α huv.symm fun h ↦ hna h.symm]
      · simp [M, hf1]
    have hM_eig1 : ((G.isHermitian_convexAdjMatrix α).submatrix f).eigenvalues₀ 1 =
        α * (G.degree v : ℝ) := by
      refine eigenvalues₀_fin_two_one_eq_of_charpoly _
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) hα0) ?_
      change M.charpoly = _
      rw [hM_diag, Matrix.charpoly_diagonal, Fin.prod_univ_two]
      rfl
    have hle_γ : α * (G.degree v : ℝ) ≤ γ := by
      have hi := theorem_1_1_cauchy_interlacing_le (G.isHermitian_convexAdjMatrix α) f 1
      rw [hM_eig1] at hi
      exact hi.trans_eq hγ_one
    have hγ_le : γ ≤ α * (G.degree v : ℝ) := by
      have hi := theorem_1_1_cauchy_interlacing_ge (G.isHermitian_convexAdjMatrix α) f 1
      rw [hM_eig1] at hi
      refine le_trans (le_of_eq (hγ_last.symm.trans (congrArg _ (Fin.ext ?_)))) hi
      simp only [Fin.val_cast, Fin.val_addNat, Fin.val_one', Fintype.card_fin, zlast]
      omega
    have hγ_eq : γ = α * (G.degree v : ℝ) := le_antisymm hγ_le hle_γ
    obtain ⟨u', hadj⟩ := exists_adj_of_connected_of_two_le_card hG hn v
    let f' : Fin 2 ↪ V := ⟨![v, u'], fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (hij : v = u') hadj.ne
      · exact absurd (hij : u' = v) hadj.ne.symm
      · rfl⟩
    have hf'0 : f' 0 = v := rfl
    have hf'1 : f' 1 = u' := rfl
    let M' : Matrix (Fin 2) (Fin 2) ℝ := (G.convexAdjMatrix α).submatrix f' f'
    let hM' : M'.IsHermitian := (G.isHermitian_convexAdjMatrix α).submatrix f'
    have hγ_le_M'1 : γ ≤ hM'.eigenvalues₀ 1 := by
      have hi := theorem_1_1_cauchy_interlacing_ge (G.isHermitian_convexAdjMatrix α) f' 1
      refine le_trans (le_of_eq (hγ_last.symm.trans (congrArg _ (Fin.ext ?_)))) hi
      simp only [Fin.val_cast, Fin.val_addNat, Fin.val_one', Fintype.card_fin, zlast]
      omega
    have hγ_le_M'0 : γ ≤ hM'.eigenvalues₀ 0 :=
      hγ_le_M'1.trans (hM'.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1))
    have heval_nonneg : 0 ≤ M'.charpoly.eval γ := by
      rw [charpoly_isHermitian_fin_two hM', Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hγ_le_M'0) (sub_nonpos.mpr hγ_le_M'1)
    have heval_neg : M'.charpoly.eval γ < 0 := by
      rw [Matrix.eval_charpoly, Matrix.det_fin_two]
      have h00 : M' 0 0 = γ := by simp [M', hf'0, hγ_eq]
      have h01 : M' 0 1 = 1 - α := by
        simp [M', hf'0, hf'1, convexAdjMatrix_apply_of_adj α hadj]
      have h10 : M' 1 0 = 1 - α := by
        simp [M', hf'0, hf'1, convexAdjMatrix_apply_of_adj α hadj.symm]
      simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), h00, h01, h10]
      rw [show (γ - γ) * (γ - M' 1 1) - (0 - (1 - α)) * (0 - (1 - α)) = -(1 - α) ^ 2 by ring]
      exact neg_lt_zero.mpr (sq_pos_of_pos (sub_pos.mpr hα1))
    exact not_lt_of_ge heval_nonneg heval_neg
  · rintro rfl
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hspec : (⊤ : SimpleGraph V).convexAdjSpectrum α =
        {(Fintype.card V : ℝ) - 1} +
          Multiset.replicate (Fintype.card V - 1) (α * (Fintype.card V : ℝ) - 1) := by
      convert lemma_1_convexAdjSpectrum_top (V := V) α
    have hn1 : Fintype.card V - 1 ≠ 0 := by omega
    have hne : (Fintype.card V : ℝ) - 1 ≠ α * (Fintype.card V : ℝ) - 1 := by
      have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      nlinarith
    have htofin : ((⊤ : SimpleGraph V).convexAdjSpectrum α).toFinset =
        {(Fintype.card V : ℝ) - 1, α * (Fintype.card V : ℝ) - 1} := by
      ext x
      rw [Multiset.mem_toFinset, hspec, Multiset.mem_add, Multiset.mem_singleton,
        Multiset.mem_replicate, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx ↦ hx.imp id fun h ↦ h.2, fun hx ↦ hx.imp id fun h ↦ ⟨hn1, h⟩⟩
    rw [htofin, Finset.card_pair hne]

/-- For $0 \le \alpha < 1$, a connected finite simple graph `G` of order $n \ge 2$ has exactly
two distinct $A_\alpha$-eigenvalues iff it is isomorphic to the complete graph on `Fin n`. -/
theorem thm_2_two_distinct_convexAdjEigenvalues_iff_iso_complete {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (G.convexAdjSpectrum α).toFinset.card = 2 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  rw [thm_2_two_distinct_convexAdjEigenvalues_iff_complete hG hn hα0 hα1]
  constructor
  · rintro rfl
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)).symm
    exact ⟨{ toEquiv := e, map_rel_iff' := by simp [e.injective.eq_iff] }⟩
  · rintro ⟨e⟩
    ext u v
    exact ⟨fun h ↦ h.ne, fun huv ↦ e.map_rel_iff.mp (e.injective.ne huv)⟩

end Theorem2

end Papers.arxiv_2304_00554
