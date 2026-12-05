module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Defs
public import PaperLib.Optimization.Conic.ProperCone
public import Papers.arxiv_2301_11054.CircularConeGeometry

import PaperLib.Analysis.OperatorSystem.FreeDuality
import PaperLib.Optimization.Conic.HermitianSemidefinite
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2301_11054.CircularConeDilation

/-!
# Smallest Operator System and LMI Classification for the Circular Cone

This module formalizes the characterization of $\mathcal{C}(D)^{\mathrm{sml}}$ and the LMI
classification results of Section 3.4 of Berger, Drescher, and Netzer,
*Classifying linear matrix inequalities via abstract operator systems* (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».HasCircularPQDecomp`: circular-cone factorization predicate
  $N_0 = P^* P + Q^* Q$, $N_1 = P^* Q + Q^* P$, $N_2 = i(Q^* P - P^* Q)$.
- `Papers.«arxiv-2301.11054».smallestOver_circularCone_eq_freeSpectrahedron`:
  $\mathcal{C}(D)^{\mathrm{sml}} = \mathcal{S}(I_2, M_1, M_2)$.
- `Papers.«arxiv-2301.11054».circularCone_subset_spectrahedralCone_iff_exists_PQ`:
  characterization of $D \subseteq \mathcal{S}_1(N_0, N_1, N_2)$ via `HasCircularPQDecomp`.
- `Papers.«arxiv-2301.11054».not_thm_circcone_ii_converse_literal`,
  `Papers.«arxiv-2301.11054».not_thm_circcone_ii_rays_literal`:
  disproofs of the literal unguarded converse and boundary-ray claims.
- `Papers.«arxiv-2301.11054».exists_PQ_sub_one_of_boundary_rays`,
  `Papers.«arxiv-2301.11054».exists_PQ_sub_one_of_circularCone_eq`:
  trace-maximality rank reduction to inner dimension $n - 1$.
- `Papers.«arxiv-2301.11054».circularCone_eq_spectrahedralCone_iff_exists_PQ_of_posDef`,
  `Papers.«arxiv-2301.11054».circularCone_eq_spectrahedralCone_of_subset_and_boundary_rays`,
  `Papers.«arxiv-2301.11054».nonvacuity_circularCone_posDef`:
  sharp equality characterizations and non-vacuity witness.

## Source correspondence

- `OSaNRfinal.tex:216-218`: smallest operator system $\mathcal{C}(D)^{\mathrm{sml}} =
  \mathcal{S}(I_2, M_1, M_2)$ via `mem_largestOver_circularCone_iff_exists_pauliM3` and free
  duality.
- `OSaNRfinal.tex:220-236` (`\label{thm:circcone}`): inclusion and equality characterizations for
  LMIs of the circular cone.

## Formalization notes

- `OSaNRfinal.tex:220-226` (`\label{thm:circcone}` (ii), `arXiv:2301.11054v1`):
  `not_thm_circcone_ii_converse_literal` refutes the unguarded `HasCircularPQDecomp (n - 1)`
  converse when `N₀` is singular, and `not_thm_circcone_ii_rays_literal` refutes the unguarded
  $(n + 1)$-boundary-ray criterion when $D \subseteq \mathcal{S}_1(N_0, N_1, N_2)$ is omitted;
  `circularCone_eq_spectrahedralCone_iff_exists_PQ_of_posDef` (requiring $N_0 \succ 0$, `n ≥ 1`)
  and `circularCone_eq_spectrahedralCone_of_subset_and_boundary_rays` (requiring $D \subseteq
  \mathcal{S}_1(N_0, N_1, N_2)$) provide the sharp repaired criteria.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology

open OperatorSystemOrder

/-! ### Circular-Cone Factorization Predicate -/

/-- A triple of `n × n` complex matrices `(N₀, N₁, N₂)` admits a circular-cone factorization of
inner dimension `r` if there exist `P, Q : Matrix (Fin r) (Fin n) ℂ` with
$N_0 = P^* P + Q^* Q$, $N_1 = P^* Q + Q^* P$, and $N_2 = i(Q^* P - P^* Q)$. -/
def HasCircularPQDecomp {n : ℕ} (r : ℕ) (N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ P Q : Matrix (Fin r) (Fin n) ℂ,
    N₀ = Pᴴ * P + Qᴴ * Q ∧
    N₁ = Pᴴ * Q + Qᴴ * P ∧
    N₂ = Complex.I • (Qᴴ * P - Pᴴ * Q)

lemma hasCircularPQDecomp_def {n : ℕ} (r : ℕ) (N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ) :
    HasCircularPQDecomp r N₀ N₁ N₂ =
      (∃ P Q : Matrix (Fin r) (Fin n) ℂ,
        N₀ = Pᴴ * P + Qᴴ * Q ∧
        N₁ = Pᴴ * Q + Qᴴ * P ∧
        N₂ = Complex.I • (Qᴴ * P - Pᴴ * Q)) := by
  rw [HasCircularPQDecomp]

@[simp, grind =] lemma hasCircularPQDecomp_iff {n : ℕ} {r : ℕ}
    {N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ} :
    HasCircularPQDecomp r N₀ N₁ N₂ ↔
      ∃ P Q : Matrix (Fin r) (Fin n) ℂ,
        N₀ = Pᴴ * P + Qᴴ * Q ∧
        N₁ = Pᴴ * Q + Qᴴ * P ∧
        N₂ = Complex.I • (Qᴴ * P - Pᴴ * Q) := by
  rw [hasCircularPQDecomp_def]

private lemma re_conj_mul_self (z : ℂ) : (conj z * z).re = Complex.normSq z := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-! ### Smallest Operator System over the Circular Cone -/

private lemma exists_PQ_of_pauliShadow_posSemidef {n : ℕ}
    {N₀ N₁ N₂ N₃ : Matrix (Fin n) (Fin n) ℂ}
    (hL : (N₀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + N₁ ⊗ₖ pauliM1 + N₂ ⊗ₖ pauliM2 +
      N₃ ⊗ₖ pauliM3).PosSemidef) :
    HasCircularPQDecomp (n * 2) N₀ N₁ N₂ := by
  let L := N₀ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) + N₁ ⊗ₖ pauliM1 + N₂ ⊗ₖ pauliM2 +
    N₃ ⊗ₖ pauliM3
  let B : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ := CFC.sqrt L
  have hB_ct : Bᴴ * B = L := by
    rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg L)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self L hL.nonneg]
  let blk (a : Fin 2) : Matrix (Fin (n * 2)) (Fin n) ℂ :=
    Matrix.of fun k j ↦ B (finProdFinEquiv.symm k) (j, a)
  have hblk (a b : Fin 2) (p q : Fin n) : ((blk a)ᴴ * blk b) p q = L (p, a) (q, b) := by
    rw [← hB_ct, Matrix.mul_apply, Matrix.mul_apply]
    simpa [blk, Matrix.conjTranspose_apply] using
      Equiv.sum_comp finProdFinEquiv.symm fun x ↦ star (B x (p, a)) * B x (q, b)
  let U := blk 0; let V := blk 1
  have hUU : Uᴴ * U = N₀ + N₁ := by ext p q; rw [hblk 0 0 p q]; simp [L]
  have hVV : Vᴴ * V = N₀ - N₁ := by ext p q; rw [hblk 1 1 p q]; simp [L, sub_eq_add_neg]
  have hUV : Uᴴ * V = N₂ + Complex.I • N₃ := by ext p q; rw [hblk 0 1 p q]; simp [L]; ring
  have hVU : Vᴴ * U = N₂ - Complex.I • N₃ := by
    ext p q; rw [hblk 1 0 p q]; simp [L, sub_eq_add_neg]; ring
  let P : Matrix (Fin (n * 2)) (Fin n) ℂ := ((1 / 2 : ℂ)) • (U - Complex.I • V)
  let Q : Matrix (Fin (n * 2)) (Fin n) ℂ := ((1 / 2 : ℂ)) • (U + Complex.I • V)
  have hP_ct : Pᴴ = ((1 / 2 : ℂ)) • (Uᴴ + Complex.I • Vᴴ) := by
    simp [P, Matrix.conjTranspose_smul, sub_eq_add_neg]
  have hQ_ct : Qᴴ = ((1 / 2 : ℂ)) • (Uᴴ - Complex.I • Vᴴ) := by
    simp [Q, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, sub_eq_add_neg]
  refine hasCircularPQDecomp_iff.mpr ⟨P, Q, ?_, ?_, ?_⟩
  · ext p q
    simp only [hP_ct, hQ_ct, P, Q, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hUU, hVV]
    linear_combination (N₀ p q - N₁ p q) * (1 / 2) * Complex.I_sq
  · ext p q
    simp only [hP_ct, hQ_ct, P, Q, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hUU, hVV]
    linear_combination -(N₀ p q - N₁ p q) * (1 / 2) * Complex.I_sq
  · ext p q
    simp only [hP_ct, hQ_ct, P, Q, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, hUV, hVU]
    linear_combination N₂ p q * Complex.I_sq

private lemma mem_freeNumericalRange_of_PQ {n r : ℕ}
    {A : selfAdjoint (Matrix (Fin n) (Fin n) (EuclideanSpace ℂ (Fin 3)))}
    (hPQ : HasCircularPQDecomp r
      (coordHermMatrixEquiv 3 n A 0 : Matrix (Fin n) (Fin n) ℂ)
      (coordHermMatrixEquiv 3 n A 1 : Matrix (Fin n) (Fin n) ℂ)
      (coordHermMatrixEquiv 3 n A 2 : Matrix (Fin n) (Fin n) ℂ)) :
    A ∈ (OperatorSystemOrder.freeNumericalRange circularPauliTuple
      isHermitian_circularPauliTuple isRegular_spectrahedralCone_circularPauliTuple).cone n := by
  rcases hasCircularPQDecomp_iff.mp hPQ with ⟨P, Q, h0, h1, h2⟩
  rw [OperatorSystemOrder.mem_freeNumericalRange_cone_iff, Matrix.mem_congruenceConeSet_iff]
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc_conj : conj c = c := by simp [c]
  have hc_sq : c * c = (1 / 2 : ℂ) := by
    have hsq : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹ = 1 / 2 := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
    dsimp only [c]; rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, hsq]; push_cast; rfl
  let W : Fin r → Matrix (Fin 2) (Fin n) ℂ := fun k ↦
    Matrix.of fun a j ↦ if a = 0 then c * (P k j + Q k j) else Complex.I * c * (P k j - Q k j)
  refine ⟨r, W, fun i ↦ ?_⟩
  fin_cases i
  · change (coordHermMatrixEquiv 3 n A 0 : Matrix (Fin n) (Fin n) ℂ) =
      ∑ j, (W j)ᴴ * circularPauliTuple 0 * W j
    rw [h0]; ext p q
    simp only [circularPauliTuple_zero, Matrix.mul_one, Matrix.sum_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, W, Matrix.of_apply,
      ↓reduceIte, (by decide : ¬((1 : Fin 2) = 0)), RCLike.star_def, map_mul, map_add, map_sub,
      hc_conj, Complex.conj_I]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination
      -(conj (P k p) * P k q + conj (Q k p) * Q k q) * (2 * hc_sq) +
      (c * c * (conj (P k p) - conj (Q k p)) * (P k q - Q k q)) * Complex.I_sq
  · change (coordHermMatrixEquiv 3 n A 1 : Matrix (Fin n) (Fin n) ℂ) =
      ∑ j, (W j)ᴴ * circularPauliTuple 1 * W j
    rw [h1]; ext p q
    simp only [circularPauliTuple_one, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, W, Matrix.of_apply, ↓reduceIte,
      (by decide : ¬((1 : Fin 2) = 0)), pauliM1_zero_zero, pauliM1_zero_one, pauliM1_one_zero,
      pauliM1_one_one, mul_one, mul_zero, add_zero, zero_add, mul_neg, RCLike.star_def, map_mul,
      map_add, map_sub, hc_conj, Complex.conj_I]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination
      -(conj (P k p) * Q k q + conj (Q k p) * P k q) * (2 * hc_sq) -
      (c * c * (conj (P k p) - conj (Q k p)) * (P k q - Q k q)) * Complex.I_sq
  · change (coordHermMatrixEquiv 3 n A 2 : Matrix (Fin n) (Fin n) ℂ) =
      ∑ j, (W j)ᴴ * circularPauliTuple 2 * W j
    rw [h2]; ext p q
    simp only [circularPauliTuple_two, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, W, Matrix.of_apply,
      ↓reduceIte, (by decide : ¬((1 : Fin 2) = 0)), pauliM2_zero_zero, pauliM2_zero_one,
      pauliM2_one_zero, pauliM2_one_one, mul_one, mul_zero, add_zero, zero_add, smul_eq_mul,
      RCLike.star_def, map_mul, map_add, map_sub, hc_conj, Complex.conj_I]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination
      -Complex.I * (conj (Q k p) * P k q - conj (P k p) * Q k q) * (2 * hc_sq)

/-- **Smallest operator system over the circular cone**: $\mathcal{C}(D)^{\mathrm{sml}}$ coincides
with the Pauli free spectrahedron $\mathcal{S}(I_2, M_1, M_2)$. -/
theorem smallestOver_circularCone_eq_freeSpectrahedron :
    OperatorSystemOrder.smallestOver circularCone isRegular_circularCone =
      OperatorSystemOrder.freeSpectrahedron circularPauliTuple
        isHermitian_circularPauliTuple
        isRegular_spectrahedralCone_circularPauliTuple := by
  apply le_antisymm
  · rw [OperatorSystemOrder.smallestOver_le_iff, OperatorSystemOrder.levelOne_freeSpectrahedron,
      spectrahedralCone_circularPauliTuple]
  · rw [← OperatorSystemOrder.freeDual_le_freeDual_iff,
      OperatorSystemOrder.freeDual_smallestOver,
      OperatorSystemOrder.freeDual_freeSpectrahedron,
      OperatorSystemOrder.le_iff]
    intro n A hA
    rw [OperatorSystemOrder.mem_largestOver_cone_iff, innerDual_circularCone] at hA
    have hA' : A ∈ (OperatorSystemOrder.largestOver circularCone isRegular_circularCone).cone n :=
      OperatorSystemOrder.mem_largestOver_cone_iff.mpr hA
    obtain ⟨N₃, _, hL⟩ := (mem_largestOver_circularCone_iff_exists_pauliM3 A).mp hA'
    exact mem_freeNumericalRange_of_PQ (exists_PQ_of_pauliShadow_posSemidef hL)

/-! ### Inclusion Characterization (Theorem 3.5(i)) -/

private lemma linearComb_eq_gram_of_PQ {n r : ℕ}
    {N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ} {P Q : Matrix (Fin r) (Fin n) ℂ}
    (h0 : N₀ = Pᴴ * P + Qᴴ * Q) (h1 : N₁ = Pᴴ * Q + Qᴴ * P)
    (h2 : N₂ = Complex.I • (Qᴴ * P - Pᴴ * Q)) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    N₀ + (a : ℂ) • N₁ + (b : ℂ) • N₂ =
      (((a : ℂ) + Complex.I * (b : ℂ)) • P + Q)ᴴ * (((a : ℂ) + Complex.I * (b : ℂ)) • P + Q) := by
  have hab_c : ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) = 1 := by exact_mod_cast hab
  rw [h0, h1, h2]; ext p q
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  linear_combination -(Pᴴ * P) p q * hab_c + (Pᴴ * P) p q * (b : ℂ) ^ 2 * Complex.I_sq

/-- **Circular-cone spectrahedral containment**: for Hermitian matrices $N_0, N_1, N_2 \in
\mathrm{Her}_n(\mathbb{C})$, $D \subseteq \mathcal{S}_1(N_0, N_1, N_2)$ holds if and only if
$(N_0, N_1, N_2)$ admits a circular-cone factorization for some inner dimension `r`. -/
theorem circularCone_subset_spectrahedralCone_iff_exists_PQ {n : ℕ}
    {N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ}
    (hN₀ : N₀.IsHermitian) (hN₁ : N₁.IsHermitian) (hN₂ : N₂.IsHermitian) :
    (circularCone : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        ProperCone.spectrahedralCone ![N₀, N₁, N₂]
          (fun i ↦ by fin_cases i <;> assumption) ↔
      ∃ (r : ℕ) (P Q : Matrix (Fin r) (Fin n) ℂ),
        N₀ = Pᴴ * P + Qᴴ * Q ∧
        N₁ = Pᴴ * Q + Qᴴ * P ∧
        N₂ = Complex.I • (Qᴴ * P - Pᴴ * Q) := by
  let hN : ∀ i : Fin 3, (![N₀, N₁, N₂] i).IsHermitian := fun i ↦ by
    fin_cases i <;> assumption
  constructor
  · intro hsub
    let A := OperatorSystemOrder.canonicalTupleGen ![N₀, N₁, N₂] hN
    have hcoord (i : Fin 3) :
        (coordHermMatrixEquiv 3 n A i : Matrix (Fin n) (Fin n) ℂ) = ![N₀, N₁, N₂] i :=
      OperatorSystemOrder.coordHermMatrixEquiv_canonicalTupleGen ![N₀, N₁, N₂] hN i
    have hA_lrg := (circularCone_subset_spectrahedralCone_iff_mem_largestOver A).mp <| by
      simpa only [hcoord, ProperCone.coe_spectrahedralCone] using hsub
    obtain ⟨N₃, _, hL⟩ := (mem_largestOver_circularCone_iff_exists_pauliM3 A).mp hA_lrg
    simp only [hcoord] at hL
    exact ⟨n * 2, hasCircularPQDecomp_iff.mp (exists_PQ_of_pauliShadow_posSemidef hL)⟩
  · rintro ⟨r, P, Q, h0, h1, h2⟩ x hx
    rcases mem_circularCone_iff.mp hx with ⟨hx₀, hxsq⟩
    change x ∈ ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN
    rw [ProperCone.mem_spectrahedralCone_iff, Fin.sum_univ_three]
    change ((x.ofLp 0 : ℂ) • N₀ + (x.ofLp 1 : ℂ) • N₁ + (x.ofLp 2 : ℂ) • N₂).PosSemidef
    rcases eq_or_lt_of_le hx₀ with hx0_eq | hx0_pos
    · have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
      have hx2 : x.ofLp 2 = 0 := by nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
      simp [← hx0_eq, hx1, hx2, Matrix.PosSemidef.zero]
    · let ρ : ℝ := Real.sqrt (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2)
      have hρ_sq : ρ ^ 2 = x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := Real.sq_sqrt (by positivity)
      have hρ_le : ρ ≤ x.ofLp 0 := by
        nlinarith [hρ_sq, Real.sqrt_nonneg (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2)]
      rcases eq_or_lt_of_le (Real.sqrt_nonneg (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2)) with hρ0 | hρ_pos
      · have hx12 : x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = 0 := by
          have : ρ = 0 := hρ0.symm; rw [this] at hρ_sq; linarith
        have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
        have hx2 : x.ofLp 2 = 0 := by nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
        have hN0_psd : N₀.PosSemidef :=
          h0 ▸ (Matrix.posSemidef_conjTranspose_mul_self P).add
            (Matrix.posSemidef_conjTranspose_mul_self Q)
        simpa [hx1, hx2, Complex.real_smul] using hN0_psd.smul hx0_pos.le
      · let a : ℝ := x.ofLp 1 / ρ; let b : ℝ := x.ofLp 2 / ρ
        have hab : a ^ 2 + b ^ 2 = 1 := by
          have h1 : a ^ 2 + b ^ 2 = (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) / ρ ^ 2 := by
            dsimp only [a, b]; ring
          rw [h1, ← hρ_sq, div_self (by positivity)]
        have hpos_p : (N₀ + (a : ℂ) • N₁ + (b : ℂ) • N₂).PosSemidef := by
          rw [linearComb_eq_gram_of_PQ h0 h1 h2 hab]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        have hpos_m : (N₀ + ((-a : ℝ) : ℂ) • N₁ + ((-b : ℝ) : ℂ) • N₂).PosSemidef := by
          rw [linearComb_eq_gram_of_PQ h0 h1 h2 (by simpa using hab)]
          exact Matrix.posSemidef_conjTranspose_mul_self _
        let c₁ : ℝ := (x.ofLp 0 + ρ) / 2; let c₂ : ℝ := (x.ofLp 0 - ρ) / 2
        have hdecomp : (x.ofLp 0 : ℂ) • N₀ + (x.ofLp 1 : ℂ) • N₁ + (x.ofLp 2 : ℂ) • N₂ =
            c₁ • (N₀ + (a : ℂ) • N₁ + (b : ℂ) • N₂) +
              c₂ • (N₀ + ((-a : ℝ) : ℂ) • N₁ + ((-b : ℝ) : ℂ) • N₂) := by
          have hx1_eq : x.ofLp 1 = ρ * a := by
            dsimp only [a]; rw [mul_div_cancel₀ _ hρ_pos.ne']
          have hx2_eq : x.ofLp 2 = ρ * b := by
            dsimp only [b]; rw [mul_div_cancel₀ _ hρ_pos.ne']
          ext p q
          simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
            c₁, c₂, hx1_eq, hx2_eq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
            Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_ofNat]
          ring
        rw [hdecomp]
        exact (hpos_p.smul (by dsimp only [c₁]; linarith)).add
          (hpos_m.smul (by dsimp only [c₂]; linarith))

/-! ### Disproofs of Unguarded Equality Claims and Non-Vacuity Witness -/

private lemma mem_interior_spectrahedralCone_of_posDef {n : ℕ}
    {M : Fin 3 → Matrix (Fin n) (Fin n) ℂ} (hM : ∀ i, (M i).IsHermitian)
    {a : EuclideanSpace ℝ (Fin 3)} (hpd : (∑ i : Fin 3, (a.ofLp i : ℂ) • M i).PosDef) :
    a ∈ interior (ProperCone.spectrahedralCone M hM : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hmem : Matrix.lmiHermCLM M hM a ∈
      interior (ProperCone.hermPsdCone (Fin n) : Set (Matrix.HermFrobenius (Fin n))) := by
    rw [ProperCone.mem_interior_hermPsdCone_iff, Matrix.toMatrix_lmiHermCLM]; exact hpd
  have hpre : (Matrix.lmiHermCLM M hM) ⁻¹'
      interior (ProperCone.hermPsdCone (Fin n) : Set (Matrix.HermFrobenius (Fin n))) ⊆
      (ProperCone.spectrahedralCone M hM : Set (EuclideanSpace ℝ (Fin 3))) := fun x hx ↦
    ProperCone.mem_spectrahedralCone_iff.mpr <| by
      rw [← Matrix.toMatrix_lmiHermCLM M hM]
      exact ProperCone.mem_hermPsdCone_iff.mp (interior_subset hx)
  exact interior_maximal hpre (isOpen_interior.preimage (Matrix.lmiHermCLM M hM).continuous) hmem

/-- **Disproof of the literal unguarded converse of the equality characterization**:
existence of a rank-$(n - 1)$ circular-cone factorization `HasCircularPQDecomp (n - 1) N₀ N₁ N₂`
does not imply $\mathcal{S}_1(N_0, N_1, N_2) = D$ when $N_0$ is allowed to be singular. -/
theorem not_thm_circcone_ii_converse_literal :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n) (N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ)
        (hN : ∀ i : Fin 3, (![N₀, N₁, N₂] i).IsHermitian),
        HasCircularPQDecomp (n - 1) N₀ N₁ N₂ →
        ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN = circularCone := by
  intro hall
  let N₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
  have hN : ∀ i : Fin 3, (![N₀, (0 : Matrix (Fin 2) (Fin 2) ℂ), 0] i).IsHermitian := by
    intro i; fin_cases i
    · ext p q; fin_cases p <;> fin_cases q <;> simp [N₀]
    · exact Matrix.isHermitian_zero
    · exact Matrix.isHermitian_zero
  have hfac : N₀ = (!![(1 : ℂ), 0])ᴴ * !![(1 : ℂ), 0] := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [N₀, Matrix.mul_apply]
  have hdecomp : HasCircularPQDecomp (2 - 1) N₀ 0 0 :=
    hasCircularPQDecomp_iff.mpr ⟨!![(1 : ℂ), 0], 0, by simp [hfac], by simp, by simp⟩
  have heq := hall 2 (by omega) N₀ 0 0 hN hdecomp
  have hx_mem : WithLp.toLp 2 ![(1 : ℝ), 2, 0] ∈ ProperCone.spectrahedralCone ![N₀, 0, 0] hN := by
    rw [ProperCone.mem_spectrahedralCone_iff, Fin.sum_univ_three]
    simpa [hfac] using Matrix.posSemidef_conjTranspose_mul_self (!![(1 : ℂ), 0])
  rw [heq, mem_circularCone_iff] at hx_mem
  norm_num at hx_mem

/-- **Disproof of the literal unguarded $(n+1)$-rays criterion**:
without assuming $D \subseteq \mathcal{S}_1(N_0, N_1, N_2)$, having $n + 1$ distinct unit-circle
rays of $D$ in $\partial \mathcal{S}_1(N_0, N_1, N_2)$ (even with $N_0 \succ 0$) does not imply
$\mathcal{S}_1(N_0, N_1, N_2) = D$. -/
theorem not_thm_circcone_ii_rays_literal :
    ¬ ∀ (n : ℕ) (_ : 1 ≤ n) (N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ)
        (hN : ∀ i : Fin 3, (![N₀, N₁, N₂] i).IsHermitian),
        N₀.PosDef →
        (∃ S : Finset (ℝ × ℝ), n + 1 ≤ S.card ∧
          (∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = 1 ∧
            WithLp.toLp 2 ![1, p.1, p.2] ∈
              frontier (ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN :
                Set (EuclideanSpace ℝ (Fin 3))))) →
        ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN = circularCone := by
  intro hall
  let N₀ : Matrix (Fin 2) (Fin 2) ℂ := 1
  let N₁ : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • pauliM1
  let N₂ : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hN : ∀ i : Fin 3, (![N₀, N₁, N₂] i).IsHermitian := by
    intro i; fin_cases i
    · exact Matrix.isHermitian_one
    · change N₁.IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, isHermitian_pauliM1.eq]; simp [N₁]
    · exact Matrix.isHermitian_zero
  have hmem_iff (x : EuclideanSpace ℝ (Fin 3)) :
      x ∈ ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN ↔
        0 ≤ x.ofLp 0 + 2 * x.ofLp 1 ∧ 0 ≤ x.ofLp 0 - 2 * x.ofLp 1 := by
    rw [ProperCone.mem_spectrahedralCone_iff]
    let M : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : Fin 3, (x.ofLp i : ℂ) • ![N₀, N₁, N₂] i
    have hM_eq : M = (x.ofLp 0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((2 * x.ofLp 1 : ℝ) : ℂ) • pauliM1 := by
      dsimp only [M]; rw [Fin.sum_univ_three]
      change (x.ofLp 0 : ℂ) • N₀ + (x.ofLp 1 : ℂ) • N₁ + (x.ofLp 2 : ℂ) • (0 : Matrix _ _ ℂ) = _
      simp [N₀, N₁, smul_smul, mul_comm]
    have hM_herm : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, (hN i).eq]
    have hM_quad (v : Fin 2 → ℂ) :
        (star v ⬝ᵥ (M *ᵥ v)).re =
          (x.ofLp 0 + 2 * x.ofLp 1) * Complex.normSq (v 0) +
            (x.ofLp 0 - 2 * x.ofLp 1) * Complex.normSq (v 1) := by
      rw [hM_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, (by decide : ¬((0 : Fin 2) = 1)),
        (by decide : ¬((1 : Fin 2) = 0)), pauliM1_zero_zero, pauliM1_zero_one, pauliM1_one_zero,
        pauliM1_one_one, smul_eq_mul, Pi.star_apply, RCLike.star_def, Complex.normSq_apply,
        Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.mul_re, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im]
      ring
    change M.PosSemidef ↔ _
    rw [isHermitian_posSemidef_iff_re_nonneg hM_herm]
    constructor
    · intro h
      have h0 := h ![1, 0]; have h1 := h ![0, 1]
      rw [hM_quad] at h0 h1; norm_num at h0 h1
      exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h1⟩ v
      rw [hM_quad]
      exact add_nonneg (mul_nonneg h0 (Complex.normSq_nonneg _))
        (mul_nonneg h1 (Complex.normSq_nonneg _))
  let s : ℝ := Real.sqrt 3 / 2
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 3 / 4 := by
    dsimp only [s]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let pts : Bool × Bool → ℝ × ℝ := fun b ↦
    (if b.1 then 1 / 2 else -1 / 2, if b.2 then s else -s)
  have hpts_inj : Function.Injective pts := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [pts] at h1 h2 <;>
      first | rfl | linarith
  let S : Finset (ℝ × ℝ) := Finset.univ.image pts
  have hS_card : 2 + 1 ≤ S.card := by
    rw [Finset.card_image_of_injective _ hpts_inj]; decide
  have hS_mem : ∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = 1 ∧
      WithLp.toLp 2 ![1, p.1, p.2] ∈
        frontier (ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN :
          Set (EuclideanSpace ℝ (Fin 3))) := by
    intro p hp
    obtain ⟨⟨b₁, b₂⟩, _, rfl⟩ := Finset.mem_image.mp hp
    refine ⟨?_, ?_⟩
    · cases b₁ <;> cases b₂ <;> simp [pts] <;> nlinarith [hs_sq]
    · rw [(ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN).isClosed.frontier_eq]
      refine ⟨?_, ?_⟩
      · change WithLp.toLp 2 ![1, (pts (b₁, b₂)).1, (pts (b₁, b₂)).2] ∈
          ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN
        rw [hmem_iff]; cases b₁ <;> (simp only [pts, ↓reduceIte, Bool.false_eq_true]; norm_num)
      · intro hint
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
        let δ : ℝ := ε / 2
        have hδ : 0 < δ := half_pos hε
        let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, (pts (b₁, b₂)).1, (pts (b₁, b₂)).2]
        let sgn : ℝ := if b₁ then 1 else -1
        let y : EuclideanSpace ℝ (Fin 3) := x + (sgn * δ) • EuclideanSpace.single 1 1
        have hy_ball : y ∈ Metric.ball x ε := by
          rw [Metric.mem_ball, dist_eq_norm, show y - x = (sgn * δ) • EuclideanSpace.single 1 1 by
            simp [y], norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
            abs_of_pos hδ]
          have hsgn : |sgn| = 1 := by cases b₁ <;> simp [sgn]
          rw [hsgn, one_mul]; exact half_lt_self hε
        have hy_cone : y ∈ ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN := hball hy_ball
        rw [hmem_iff] at hy_cone
        cases b₁ <;> simp [y, x, sgn, pts] at hy_cone <;> linarith
  have heq := hall 2 (by omega) N₀ N₁ N₂ hN Matrix.PosDef.one ⟨S, hS_card, hS_mem⟩
  have h110 : WithLp.toLp 2 ![(1 : ℝ), 1, 0] ∈ circularCone := by
    rw [mem_circularCone_iff]; norm_num
  rw [← heq, hmem_iff] at h110
  norm_num at h110

/-- Non-vacuity witness for the positive-definite equality characterization:
`circularPauliTuple 0 = I₂` is positive definite and `circularPauliTuple` realizes `circularCone`.
-/
theorem nonvacuity_circularCone_posDef :
    (circularPauliTuple 0).PosDef ∧
      ProperCone.spectrahedralCone circularPauliTuple isHermitian_circularPauliTuple =
        circularCone :=
  ⟨by rw [circularPauliTuple_zero]; exact Matrix.PosDef.one,
    spectrahedralCone_circularPauliTuple⟩

/-! ### Trace-Maximality Rank Reduction (Theorem 3.5(ii), Forward Direction) -/

private lemma pad_conjTranspose_mul {r m n : ℕ} (hrm : r ≤ m) (A B : Matrix (Fin r) (Fin n) ℂ) :
    (Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if h : i.val < r then A ⟨i.val, h⟩ j else 0)ᴴ *
      (Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if h : i.val < r then B ⟨i.val, h⟩ j else 0) = Aᴴ * B := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hrm)))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hrm h)]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [Fin.castLE, k.isLt]
  · intro k _ hk
    have hge : ¬ k.val < r := fun hlt ↦
      hk (Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]

private lemma det_linear_pencil_natDegree_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.of fun i j ↦
      Polynomial.C (A i j) * Polynomial.X + Polynomial.C (B i j)).det.natDegree ≤ n := by
  rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun τ _ ↦ ?_
  simp only [Matrix.of_apply]
  have hsmul : (Equiv.Perm.sign τ • ∏ i : Fin n,
      (Polynomial.C (A (τ i) i) * Polynomial.X + Polynomial.C (B (τ i) i))).natDegree ≤
      (∏ i : Fin n,
        (Polynomial.C (A (τ i) i) * Polynomial.X + Polynomial.C (B (τ i) i))).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  refine hsmul.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hsum : ∑ i : Fin n,
      (Polynomial.C (A (τ i) i) * Polynomial.X + Polynomial.C (B (τ i) i)).natDegree ≤
      ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ ↦
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
  simpa using hsum

private lemma det_submatrix_eq_zero_of_pencil_roots {r n : ℕ}
    (P Q : Matrix (Fin r) (Fin n) ℂ) {S : Finset (ℝ × ℝ)} (hScard : n + 1 ≤ S.card)
    (hS : ∀ p ∈ S, ∃ v : Fin n → ℂ, v ≠ 0 ∧
      (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) • P + Q) *ᵥ v = 0)
    (σ : Fin n → Fin r) : (Q.submatrix σ id).det = 0 := by
  let f : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  have hf_inj : Function.Injective f := fun p q h ↦ by
    have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    simp only [f, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul,
      mul_zero, zero_add] at hre him
    exact Prod.ext hre him
  let Z : Finset ℂ := S.image f
  have hZ_card : n + 1 ≤ Z.card := by
    rw [Finset.card_image_of_injective S hf_inj]; exact hScard
  let poly : Polynomial ℂ :=
    (Matrix.of fun i j ↦ Polynomial.C (P (σ i) j) * Polynomial.X + Polynomial.C (Q (σ i) j)).det
  have heval (z : ℂ) : poly.eval z = ((z • P + Q).submatrix σ id).det := by
    change Polynomial.evalRingHom z poly = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.add_apply, Matrix.smul_apply, id_eq, Polynomial.coe_evalRingHom, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]
    ring
  have hpoly0 : poly = 0 := by
    by_contra hne
    have hsub : Z ⊆ poly.roots.toFinset := fun z hz ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨v, hv, hMv⟩ := hS p hp
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, heval]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, funext fun i ↦ congrFun hMv (σ i)⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Multiset.toFinset_card_le poly.roots
    have h3 := Polynomial.card_roots' poly
    have h4 : poly.natDegree ≤ n :=
      det_linear_pencil_natDegree_le (P.submatrix σ id) (Q.submatrix σ id)
    omega
  have h0 := heval 0
  rw [hpoly0, Polynomial.eval_zero, zero_smul, zero_add] at h0
  exact h0.symm

private lemma finrank_range_le_sub_one_of_all_det_zero {r n : ℕ} (hn : 1 ≤ n)
    (Q : Matrix (Fin r) (Fin n) ℂ)
    (hdet : ∀ σ : Fin n → Fin r, (Q.submatrix σ id).det = 0) :
    Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin Q)) ≤ n - 1 := by
  have hker_ne : LinearMap.ker (Matrix.toEuclideanLin Q) ≠ ⊥ := by
    intro hker_bot
    let rowVec : Fin r → EuclideanSpace ℂ (Fin n) := fun i ↦ WithLp.toLp 2 (star (Q i))
    let R : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range rowVec)
    have hR_top : R = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff]
      ext v
      simp only [Submodule.mem_orthogonal, Submodule.mem_bot]
      refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
      have hQv : Q *ᵥ v.ofLp = 0 := by
        ext i
        have hi := hv (rowVec i) (Submodule.subset_span ⟨i, rfl⟩)
        rw [PiLp.inner_apply] at hi
        simpa [rowVec, Matrix.mulVec, dotProduct, RCLike.inner_apply, mul_comm] using hi
      have hmem : v ∈ LinearMap.ker (Matrix.toEuclideanLin Q) := by
        rw [LinearMap.mem_ker]
        exact WithLp.ofLp_injective _ hQv
      rw [hker_bot] at hmem; simpa using hmem
    obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℂ (Set.range rowVec)
    have hs_top : Submodule.span ℂ (Set.range ((↑) : s → EuclideanSpace ℂ (Fin n))) = ⊤ := by
      simpa [Subtype.range_coe_subtype] using hs_span.trans hR_top
    let b : Module.Basis s ℂ (EuclideanSpace ℂ (Fin n)) := Module.Basis.mk hs_ind hs_top.ge
    have hs_fin : Finite s := Set.Finite.to_subtype ((Set.finite_range rowVec).subset hs_sub)
    let _ : Fintype s := Fintype.ofFinite s
    have hcard : Fintype.card s = n := by
      have h := Module.finrank_eq_card_basis b; rw [finrank_euclideanSpace_fin] at h; exact h.symm
    let e : Fin n ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    choose σ hσ using fun k : Fin n ↦ hs_sub (e k).prop
    have hrows_ind : LinearIndependent ℂ (fun k : Fin n ↦ rowVec (σ k)) := by
      have heq : (fun k : Fin n ↦ rowVec (σ k)) = ((↑) : s → EuclideanSpace ℂ (Fin n)) ∘ e :=
        funext hσ
      rw [heq]; exact hs_ind.comp e e.injective
    have hdetT : ((Q.submatrix σ id)ᵀ).det = 0 := by
      rw [Matrix.det_transpose]; exact hdet σ
    obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    have hlin : ∑ k : Fin n, star (c k) • rowVec (σ k) = 0 := by
      ext j
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply, rowVec, Pi.star_apply]
      have hj := congrArg star (congrFun hc_mul j)
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum, star_mul, mul_comm]
        using hj
    exact hc_ne (funext fun k ↦
      star_eq_zero.mp ((Fintype.linearIndependent_iff.mp hrows_ind) (fun k ↦ star (c k)) hlin k))
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin Q)) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hker_ne)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toEuclideanLin Q)
  rw [finrank_euclideanSpace_fin] at hrn
  omega

private lemma exists_unitary_zero_tail {r m n : ℕ} (_hm : m ≤ r)
    (Q : Matrix (Fin r) (Fin n) ℂ)
    (hrank : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin Q)) ≤ m) :
    ∃ U : Matrix (Fin r) (Fin r) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ (k : Fin r) (j : Fin n), m ≤ k.val → (Uᴴ * Q) k j = 0 := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := LinearMap.range (Matrix.toEuclideanLin Q)
  let d₁ : ℕ := Module.finrank ℂ W
  let d₂ : ℕ := Module.finrank ℂ Wᗮ
  have hd₁ : d₁ ≤ m := hrank
  have hd : d₁ + d₂ = r := by
    have h := Submodule.finrank_add_finrank_orthogonal W; rwa [finrank_euclideanSpace_fin] at h
  let bW : OrthonormalBasis (Fin d₁) ℂ W := stdOrthonormalBasis ℂ W
  let bO : OrthonormalBasis (Fin d₂) ℂ Wᗮ := stdOrthonormalBasis ℂ Wᗮ
  let u : Fin r → EuclideanSpace ℂ (Fin r) := fun k ↦
    if hk : k.val < d₁ then (bW ⟨k.val, hk⟩ : EuclideanSpace ℂ (Fin r))
    else (bO ⟨k.val - d₁, by omega⟩ : EuclideanSpace ℂ (Fin r))
  have hu_ortho : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    by_cases h1 : k₁.val < d₁ <;> by_cases h2 : k₂.val < d₁
    · simp only [u, h1, h2, ↓reduceDIte]
      have h := orthonormal_iff_ite.mp bW.orthonormal ⟨k₁.val, h1⟩ ⟨k₂.val, h2⟩
      simpa [Fin.ext_iff] using h
    · have hne : k₁ ≠ k₂ := fun h ↦ h2 (h ▸ h1)
      simp only [u, h1, h2, ↓reduceDIte, hne, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (bW ⟨k₁.val, h1⟩).prop
        (bO ⟨k₂.val - d₁, by omega⟩).prop
    · have hne : k₁ ≠ k₂ := fun h ↦ h1 (h ▸ h2)
      simp only [u, h1, h2, ↓reduceDIte, hne, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (bW ⟨k₂.val, h2⟩).prop
        (bO ⟨k₁.val - d₁, by omega⟩).prop
    · simp only [u, h1, h2, ↓reduceDIte]
      have h := orthonormal_iff_ite.mp bO.orthonormal
        ⟨k₁.val - d₁, by omega⟩ ⟨k₂.val - d₁, by omega⟩
      have heq : (⟨k₁.val - d₁, by omega⟩ : Fin d₂) = ⟨k₂.val - d₁, by omega⟩ ↔ k₁ = k₂ := by
        simp only [Fin.ext_iff]; omega
      simpa [heq] using h
  let U : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ (u k).ofLp i
  have hU_ct : Uᴴ * U = 1 := by
    ext k₁ k₂
    have hi := orthonormal_iff_ite.mp hu_ortho k₁ k₂
    rw [PiLp.inner_apply] at hi
    simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      RCLike.inner_apply, mul_comm] using hi
  have hU_mul : U * Uᴴ = 1 := by
    have hdet_u : IsUnit U.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have h1 : Uᴴ.det * U.det = 1 := by rw [← Matrix.det_mul, hU_ct, Matrix.det_one]
      rw [h0, mul_zero] at h1; exact zero_ne_one h1
    rw [← Matrix.inv_eq_left_inv hU_ct, Matrix.mul_nonsing_inv U hdet_u]
  refine ⟨U, hU_ct, hU_mul, fun k j hk ↦ ?_⟩
  have hge : ¬ k.val < d₁ := by omega
  have huk_mem : u k ∈ Wᗮ := by
    simp only [u, hge, ↓reduceDIte]; exact (bO ⟨k.val - d₁, by omega⟩).prop
  let colj : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun i ↦ Q i j)
  have hcolj_mem : colj ∈ W := ⟨EuclideanSpace.single j 1, by
    ext i; change (Q *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) i = Q i j
    simp [Matrix.mulVec, dotProduct]⟩
  have hinner := Submodule.inner_left_of_mem_orthogonal hcolj_mem huk_mem
  rw [PiLp.inner_apply] at hinner
  simpa [U, colj, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.inner_apply,
    mul_comm] using hinner

private lemma continuous_mat_conjTranspose {r n : ℕ} :
    Continuous (Matrix.conjTranspose : Matrix (Fin r) (Fin n) ℂ → Matrix (Fin n) (Fin r) ℂ) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))

private lemma continuous_mat_mul {m k n : ℕ} :
    Continuous (fun pq : Matrix (Fin m) (Fin k) ℂ × Matrix (Fin k) (Fin n) ℂ ↦ pq.1 * pq.2) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ by
    change Continuous fun pq : Matrix (Fin m) (Fin k) ℂ × Matrix (Fin k) (Fin n) ℂ ↦
      ∑ t : Fin k, pq.1 i t * pq.2 t j
    fun_prop

/-- **Key boundary-ray rank reduction**: if $D \subseteq \mathcal{S}_1(N_0, N_1, N_2)$ and
$\partial \mathcal{S}_1(N_0, N_1, N_2)$ contains at least $n + 1$ distinct unit-circle rays
$(1, a, b)$ ($a^2 + b^2 = 1$), then $n \ge 1$ and $(N_0, N_1, N_2)$ admits a circular-cone
factorization of inner dimension $n - 1$. -/
theorem exists_PQ_sub_one_of_boundary_rays {n : ℕ}
    {N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ}
    (hN : ∀ i : Fin 3, (![N₀, N₁, N₂] i).IsHermitian)
    (hsub : (circularCone : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN)
    {S : Finset (ℝ × ℝ)} (hScard : n + 1 ≤ S.card)
    (hS : ∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = 1 ∧
      WithLp.toLp 2 ![1, p.1, p.2] ∈
        frontier (ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN :
          Set (EuclideanSpace ℝ (Fin 3)))) :
    1 ≤ n ∧ HasCircularPQDecomp (n - 1) N₀ N₁ N₂ := by
  have hn : 1 ≤ n := by
    by_contra hlt
    have hn0 : n = 0 := by omega
    subst hn0
    have huniv : (ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN :
        Set (EuclideanSpace ℝ (Fin 3))) = Set.univ := by
      ext x
      simp only [SetLike.mem_coe, ProperCone.mem_spectrahedralCone_iff, Set.mem_univ, iff_true]
      exact ⟨by ext i; exact i.elim0, fun v ↦ by rw [Subsingleton.elim v 0]; simp⟩
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hfr := (hS p hp).2
    rw [huniv, frontier_univ] at hfr; exact hfr
  refine ⟨hn, ?_⟩
  obtain ⟨r, P₀, Q₀, h0, h1, h2⟩ :=
    (circularCone_subset_spectrahedralCone_iff_exists_PQ (hN 0) (hN 1) (hN 2)).mp hsub
  by_cases hr : r ≤ n - 1
  · let P : Matrix (Fin (n - 1)) (Fin n) ℂ :=
      Matrix.of fun i j ↦ if h : i.val < r then P₀ ⟨i.val, h⟩ j else 0
    let Q : Matrix (Fin (n - 1)) (Fin n) ℂ :=
      Matrix.of fun i j ↦ if h : i.val < r then Q₀ ⟨i.val, h⟩ j else 0
    refine hasCircularPQDecomp_iff.mpr ⟨P, Q, ?_, ?_, ?_⟩
    · rw [pad_conjTranspose_mul hr P₀ P₀, pad_conjTranspose_mul hr Q₀ Q₀]; exact h0
    · rw [pad_conjTranspose_mul hr P₀ Q₀, pad_conjTranspose_mul hr Q₀ P₀]; exact h1
    · rw [pad_conjTranspose_mul hr Q₀ P₀, pad_conjTranspose_mul hr P₀ Q₀]; exact h2
  · have hnr : n - 1 ≤ r := by omega
    let K : Set (Matrix (Fin r) (Fin n) ℂ × Matrix (Fin r) (Fin n) ℂ) :=
      {pq | N₀ = pq.1ᴴ * pq.1 + pq.2ᴴ * pq.2 ∧
        N₁ = pq.1ᴴ * pq.2 + pq.2ᴴ * pq.1 ∧
        N₂ = Complex.I • (pq.2ᴴ * pq.1 - pq.1ᴴ * pq.2)}
    have hK_closed : IsClosed K := by
      have hc1 : Continuous (fun pq : Matrix (Fin r) (Fin n) ℂ × Matrix (Fin r) (Fin n) ℂ ↦
          pq.1ᴴ * pq.1 + pq.2ᴴ * pq.2) :=
        (continuous_mat_mul.comp
          ((continuous_mat_conjTranspose.comp continuous_fst).prodMk continuous_fst)).add
          (continuous_mat_mul.comp
            ((continuous_mat_conjTranspose.comp continuous_snd).prodMk continuous_snd))
      have hc2 : Continuous (fun pq : Matrix (Fin r) (Fin n) ℂ × Matrix (Fin r) (Fin n) ℂ ↦
          pq.1ᴴ * pq.2 + pq.2ᴴ * pq.1) :=
        (continuous_mat_mul.comp
          ((continuous_mat_conjTranspose.comp continuous_fst).prodMk continuous_snd)).add
          (continuous_mat_mul.comp
            ((continuous_mat_conjTranspose.comp continuous_snd).prodMk continuous_fst))
      have hc3 : Continuous (fun pq : Matrix (Fin r) (Fin n) ℂ × Matrix (Fin r) (Fin n) ℂ ↦
          Complex.I • (pq.2ᴴ * pq.1 - pq.1ᴴ * pq.2)) :=
        ((continuous_mat_mul.comp
          ((continuous_mat_conjTranspose.comp continuous_snd).prodMk continuous_fst)).sub
          (continuous_mat_mul.comp
            ((continuous_mat_conjTranspose.comp continuous_fst).prodMk continuous_snd))).const_smul
          Complex.I
      exact (isClosed_eq continuous_const hc1).inter
        ((isClosed_eq continuous_const hc2).inter (isClosed_eq continuous_const hc3))
    let R : ℝ := (∑ j : Fin n, |(N₀ j j).re|) + 1
    have hR_nonneg : 0 ≤ R :=
      add_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg _) zero_le_one
    let box : Set (Matrix (Fin r) (Fin n) ℂ) :=
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) R
    have hbox_comp : IsCompact box :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 R
    have hK_sub : K ⊆ box ×ˢ box := by
      rintro ⟨P, Q⟩ ⟨hP0, _, _⟩
      have hdiag (j : Fin n) :
          ∑ i : Fin r, (Complex.normSq (P i j) + Complex.normSq (Q i j)) = (N₀ j j).re := by
        have hjj := congrArg Complex.re (congrFun (congrFun hP0.symm j) j)
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.add_re,
          Complex.re_sum, RCLike.star_def, re_conj_mul_self, ← Finset.sum_add_distrib] at hjj
        exact hjj
      have hbound (j : Fin n) : (N₀ j j).re ≤ R ^ 2 := by
        have h1 : (N₀ j j).re ≤ |(N₀ j j).re| := le_abs_self _
        have h2 : |(N₀ j j).re| ≤ ∑ k : Fin n, |(N₀ k k).re| :=
          Finset.single_le_sum (f := fun k ↦ |(N₀ k k).re|)
            (fun k _ ↦ abs_nonneg _) (Finset.mem_univ j)
        have hS0 : 0 ≤ ∑ k : Fin n, |(N₀ k k).re| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
        dsimp only [R]; nlinarith
      refine ⟨fun i _ j _ ↦ ?_, fun i _ j _ ↦ ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hle : Complex.normSq (P i j) ≤ (N₀ j j).re := by
          rw [← hdiag j]
          exact le_trans (le_add_of_nonneg_right (Complex.normSq_nonneg _))
            (Finset.single_le_sum
              (f := fun k ↦ Complex.normSq (P k j) + Complex.normSq (Q k j))
              (fun k _ ↦ add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
              (Finset.mem_univ i))
        rw [Complex.normSq_eq_norm_sq] at hle
        nlinarith [norm_nonneg (P i j), hbound j]
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hle : Complex.normSq (Q i j) ≤ (N₀ j j).re := by
          rw [← hdiag j]
          exact le_trans (le_add_of_nonneg_left (Complex.normSq_nonneg _))
            (Finset.single_le_sum
              (f := fun k ↦ Complex.normSq (P k j) + Complex.normSq (Q k j))
              (fun k _ ↦ add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
              (Finset.mem_univ i))
        rw [Complex.normSq_eq_norm_sq] at hle
        nlinarith [norm_nonneg (Q i j), hbound j]
    have hK_comp : IsCompact K := (hbox_comp.prod hbox_comp).of_isClosed_subset hK_closed hK_sub
    let obj : Matrix (Fin r) (Fin n) ℂ × Matrix (Fin r) (Fin n) ℂ → ℝ :=
      fun pq ↦ ((pq.2ᴴ * pq.2).trace).re
    have hobj_cont : Continuous obj := by
      refine Complex.continuous_re.comp ?_
      change Continuous fun pq : Matrix (Fin r) (Fin n) ℂ × Matrix (Fin r) (Fin n) ℂ ↦
        ∑ j : Fin n, ∑ k : Fin r, conj (pq.2 k j) * pq.2 k j
      fun_prop
    obtain ⟨⟨Pbar, Qbar⟩, ⟨hPbar0, hPbar1, hPbar2⟩, hmax⟩ :=
      hK_comp.exists_isMaxOn ⟨(P₀, Q₀), h0, h1, h2⟩ hobj_cont.continuousOn
    have hS_pencil : ∀ p ∈ S, ∃ v : Fin n → ℂ, v ≠ 0 ∧
        (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) • Pbar + Qbar) *ᵥ v = 0 := by
      intro p hp
      rcases hS p hp with ⟨hp_circ, hp_fr⟩
      let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, p.1, p.2]
      have hx_not_int :
          x ∉ interior (ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [(ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN).isClosed.frontier_eq] at hp_fr
        exact hp_fr.2
      have hnot_pd : ¬ (∑ i : Fin 3, (x.ofLp i : ℂ) • ![N₀, N₁, N₂] i).PosDef :=
        fun hpd ↦ hx_not_int (mem_interior_spectrahedralCone_of_posDef hN hpd)
      let M : Matrix (Fin r) (Fin n) ℂ := ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) • Pbar + Qbar
      have hsum_eq : ∑ i : Fin 3, (x.ofLp i : ℂ) • ![N₀, N₁, N₂] i = Mᴴ * M := by
        rw [Fin.sum_univ_three]
        change (1 : ℂ) • N₀ + (p.1 : ℂ) • N₁ + (p.2 : ℂ) • N₂ = Mᴴ * M
        rw [one_smul]; exact linearComb_eq_gram_of_PQ hPbar0 hPbar1 hPbar2 hp_circ
      rw [hsum_eq] at hnot_pd
      have hnot_inj : ¬ Function.Injective (Mᴴ * M).mulVec := fun hinj ↦
        hnot_pd ((Matrix.posSemidef_conjTranspose_mul_self M).posDef_iff_mulVec_injective.mpr hinj)
      obtain ⟨v, hv_ne, hMMv⟩ : ∃ v : Fin n → ℂ, v ≠ 0 ∧ (Mᴴ * M) *ᵥ v = 0 := by
        by_contra hnone; push Not at hnone; apply hnot_inj
        intro v₁ v₂ hEq; by_contra hne
        exact hnone (v₁ - v₂) (sub_ne_zero.mpr hne) (by rw [Matrix.mulVec_sub, hEq, sub_self])
      refine ⟨v, hv_ne, ?_⟩
      have hzero_dot : (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re = 0 := by
        have h1 : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
        rw [h1, hMMv, dotProduct_zero, Complex.zero_re]
      have hsum_ns : ∑ k : Fin r, Complex.normSq ((M *ᵥ v) k) = 0 := by
        simpa only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
          re_conj_mul_self] using hzero_dot
      ext k
      exact Complex.normSq_eq_zero.mp (le_antisymm
        (hsum_ns ▸ Finset.single_le_sum (f := fun i ↦ Complex.normSq ((M *ᵥ v) i))
          (fun i _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ k))
        (Complex.normSq_nonneg _))
    have hrank : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin Qbar)) ≤ n - 1 :=
      finrank_range_le_sub_one_of_all_det_zero hn Qbar
        (det_submatrix_eq_zero_of_pencil_roots Pbar Qbar hScard hS_pencil)
    obtain ⟨U, _, hUU_ct, hQ_tail⟩ := exists_unitary_zero_tail hnr Qbar hrank
    let Ptil : Matrix (Fin r) (Fin n) ℂ := Uᴴ * Pbar
    let Qtil : Matrix (Fin r) (Fin n) ℂ := Uᴴ * Qbar
    have hQtil_tail (k : Fin r) (j : Fin n) (hk : n - 1 ≤ k.val) : Qtil k j = 0 :=
      hQ_tail k j hk
    have htil_mul (A B : Matrix (Fin r) (Fin n) ℂ) : (Uᴴ * A)ᴴ * (Uᴴ * B) = Aᴴ * B := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U, hUU_ct, Matrix.one_mul]
    have hPP_til : Ptilᴴ * Ptil = Pbarᴴ * Pbar := htil_mul Pbar Pbar
    have hQQ_til : Qtilᴴ * Qtil = Qbarᴴ * Qbar := htil_mul Qbar Qbar
    have hPQ_til : Ptilᴴ * Qtil = Pbarᴴ * Qbar := htil_mul Pbar Qbar
    have hQP_til : Qtilᴴ * Ptil = Qbarᴴ * Pbar := htil_mul Qbar Pbar
    let Phat : Matrix (Fin r) (Fin n) ℂ :=
      Matrix.of fun k j ↦ if k.val < n - 1 then Ptil k j else 0
    let Qhat : Matrix (Fin r) (Fin n) ℂ :=
      Matrix.of fun k j ↦ if k.val < n - 1 then Qtil k j else Ptil k j
    have hPQ_hat : Phatᴴ * Qhat = Ptilᴴ * Qtil := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Phat, Qhat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.val < n - 1
      · simp [hk]
      · simp [hk, hQtil_tail k q (by omega)]
    have hQP_hat : Qhatᴴ * Phat = Qtilᴴ * Ptil := by
      simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hPQ_hat
    have hhat_mem : (Phat, Qhat) ∈ K := by
      refine ⟨?_, by rw [hPQ_hat, hQP_hat, hPQ_til, hQP_til]; exact hPbar1,
        by rw [hPQ_hat, hQP_hat, hPQ_til, hQP_til]; exact hPbar2⟩
      rw [hPbar0, ← hPP_til, ← hQQ_til]
      ext p q
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Phat, Qhat,
        Matrix.of_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.val < n - 1
      · simp [hk]
      · simp [hk, hQtil_tail k p (by omega), hQtil_tail k q (by omega)]
    have htr_le : obj (Phat, Qhat) ≤ obj (Pbar, Qbar) := hmax hhat_mem
    have htr_diff :
        obj (Phat, Qhat) - obj (Pbar, Qbar) =
          ∑ j : Fin n, ∑ k : Fin r,
            if k.val < n - 1 then (0 : ℝ) else Complex.normSq (Ptil k j) := by
      dsimp only [obj]
      rw [← hQQ_til]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum, ← Finset.sum_sub_distrib, Qhat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : k.val < n - 1
      · simp [hk]
      · simp only [hk, ↓reduceIte, hQtil_tail k j (by omega), star_zero, mul_zero, Complex.zero_re,
          sub_zero, RCLike.star_def, re_conj_mul_self]
    have hP_tail (k : Fin r) (j : Fin n) (hk : n - 1 ≤ k.val) : Ptil k j = 0 := by
      have hsum_le : ∑ j' : Fin n, ∑ k' : Fin r,
          (if k'.val < n - 1 then (0 : ℝ) else Complex.normSq (Ptil k' j')) ≤ 0 := by
        linarith [htr_diff, htr_le]
      have htnn (j' : Fin n) (k' : Fin r) :
          0 ≤ (if k'.val < n - 1 then (0 : ℝ) else Complex.normSq (Ptil k' j')) := by
        split_ifs
        · exact le_rfl
        · exact Complex.normSq_nonneg _
      have hle_j := le_trans (Finset.single_le_sum
        (f := fun j' ↦ ∑ k' : Fin r,
          if k'.val < n - 1 then (0 : ℝ) else Complex.normSq (Ptil k' j'))
        (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ htnn j' k') (Finset.mem_univ j)) hsum_le
      have hle_k := le_trans (Finset.single_le_sum
        (f := fun k' ↦ if k'.val < n - 1 then (0 : ℝ) else Complex.normSq (Ptil k' j))
        (fun k' _ ↦ htnn j k') (Finset.mem_univ k)) hle_j
      have hnot : ¬ k.val < n - 1 := by omega
      simp only [hnot, ↓reduceIte] at hle_k
      exact Complex.normSq_eq_zero.mp (le_antisymm hle_k (Complex.normSq_nonneg _))
    let Pfin : Matrix (Fin (n - 1)) (Fin n) ℂ :=
      Matrix.of fun k j ↦ Ptil ⟨k.val, lt_of_lt_of_le k.isLt hnr⟩ j
    let Qfin : Matrix (Fin (n - 1)) (Fin n) ℂ :=
      Matrix.of fun k j ↦ Qtil ⟨k.val, lt_of_lt_of_le k.isLt hnr⟩ j
    have htrunc (A B : Matrix (Fin r) (Fin n) ℂ)
        (hA : ∀ k j, n - 1 ≤ k.val → A k j = 0) (hB : ∀ k j, n - 1 ≤ k.val → B k j = 0) :
        (Matrix.of fun (k : Fin (n - 1)) j ↦ A ⟨k.val, lt_of_lt_of_le k.isLt hnr⟩ j)ᴴ *
          (Matrix.of fun (k : Fin (n - 1)) j ↦ B ⟨k.val, lt_of_lt_of_le k.isLt hnr⟩ j) =
          Aᴴ * B := by
      ext p q; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]; symm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hnr)))]
      · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hnr h)]; rfl
      · intro k _ hk
        have hge : n - 1 ≤ k.val := by
          by_contra hlt
          exact hk (Finset.mem_image.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hA k p hge, hB k q hge]
    refine hasCircularPQDecomp_iff.mpr ⟨Pfin, Qfin, ?_, ?_, ?_⟩
    · rw [htrunc Ptil Ptil hP_tail hP_tail, htrunc Qtil Qtil hQtil_tail hQtil_tail,
        hPP_til, hQQ_til]; exact hPbar0
    · rw [htrunc Ptil Qtil hP_tail hQtil_tail, htrunc Qtil Ptil hQtil_tail hP_tail,
        hPQ_til, hQP_til]; exact hPbar1
    · rw [htrunc Qtil Ptil hQtil_tail hP_tail, htrunc Ptil Qtil hP_tail hQtil_tail,
        hQP_til, hPQ_til]; exact hPbar2

/-- **Forward direction of the equality characterization (unconditional)**:
if $\mathcal{S}_1(N_0, N_1, N_2) = D$, then $n \ge 1$ and $(N_0, N_1, N_2)$ admits a circular-cone
factorization of inner dimension $n - 1$. -/
theorem exists_PQ_sub_one_of_circularCone_eq {n : ℕ}
    {N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ}
    (hN : ∀ i : Fin 3, (![N₀, N₁, N₂] i).IsHermitian)
    (heq : ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN = circularCone) :
    1 ≤ n ∧ HasCircularPQDecomp (n - 1) N₀ N₁ N₂ := by
  let g : Fin (n + 1) → ℝ × ℝ := fun k ↦
    ((k.val : ℝ) / (n + 1 : ℝ), Real.sqrt (1 - ((k.val : ℝ) / (n + 1 : ℝ)) ^ 2))
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have h1 := congrArg Prod.fst h
    dsimp only [g] at h1
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ (by positivity : (n + 1 : ℝ) ≠ 0)).mp h1))
  let S : Finset (ℝ × ℝ) := Finset.univ.image g
  have hScard : n + 1 ≤ S.card := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hS : ∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = 1 ∧
      WithLp.toLp 2 ![1, p.1, p.2] ∈
        frontier (ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN :
          Set (EuclideanSpace ℝ (Fin 3))) := by
    intro p hp; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    have ht_nonneg : 0 ≤ (k.val : ℝ) / (n + 1 : ℝ) := by positivity
    have ht_lt : (k.val : ℝ) / (n + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity : (0 : ℝ) < n + 1)]; exact_mod_cast k.isLt
    have hcirc : (g k).1 ^ 2 + (g k).2 ^ 2 = 1 := by
      dsimp only [g]; rw [Real.sq_sqrt (by nlinarith)]; ring
    refine ⟨hcirc, ?_⟩
    rw [heq, frontier_circularCone]
    exact ⟨by norm_num, by simpa using hcirc⟩
  exact exists_PQ_sub_one_of_boundary_rays hN (by rw [heq]) hScard hS

/-! ### Sharp Repaired Equality Characterizations (Theorem 3.5(ii)) -/

/-- **Sharp equality characterization under $N_0 \succ 0$**:
for $n \ge 1$ and Hermitian $N_0, N_1, N_2 \in \mathrm{Her}_n(\mathbb{C})$ with $N_0 \succ 0$,
$\mathcal{S}_1(N_0, N_1, N_2) = D$ holds if and only if $(N_0, N_1, N_2)$ admits a circular-cone
factorization `HasCircularPQDecomp (n - 1) N₀ N₁ N₂`. -/
theorem circularCone_eq_spectrahedralCone_iff_exists_PQ_of_posDef {n : ℕ} (hn : 1 ≤ n)
    {N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ}
    (hN : ∀ i : Fin 3, (![N₀, N₁, N₂] i).IsHermitian)
    (hN₀_pd : N₀.PosDef) :
    ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN = circularCone ↔
      HasCircularPQDecomp (n - 1) N₀ N₁ N₂ := by
  refine ⟨fun heq ↦ (exists_PQ_sub_one_of_circularCone_eq hN heq).2, fun hdecomp ↦ ?_⟩
  have hD_sub : (circularCone : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN :=
    (circularCone_subset_spectrahedralCone_iff_exists_PQ (hN 0) (hN 1) (hN 2)).mpr
      ⟨n - 1, hasCircularPQDecomp_iff.mp hdecomp⟩
  rcases hasCircularPQDecomp_iff.mp hdecomp with ⟨P, Q, h0, h1, h2⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hD_sub hx⟩
  by_contra hx_not
  rw [ProperCone.mem_spectrahedralCone_iff, Fin.sum_univ_three] at hx
  change ((x.ofLp 0 : ℂ) • N₀ + (x.ofLp 1 : ℂ) • N₁ + (x.ofLp 2 : ℂ) • N₂).PosSemidef at hx
  rw [mem_circularCone_iff] at hx_not
  let r : ℝ := Real.sqrt (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2)
  have hr_sq : r ^ 2 = x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2)) with hr0 | hr_pos
  · have hx12 : x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 = 0 := by
      have : r = 0 := hr0.symm; rw [this] at hr_sq; linarith
    have hx1 : x.ofLp 1 = 0 := by nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
    have hx2 : x.ofLp 2 = 0 := by nlinarith [sq_nonneg (x.ofLp 1), sq_nonneg (x.ofLp 2)]
    have hx0_neg : x.ofLp 0 < 0 := by
      by_contra hge; push Not at hge; exact hx_not ⟨hge, by rw [hx1, hx2]; nlinarith⟩
    let v : Fin n → ℂ := Pi.single ⟨0, hn⟩ 1
    have hv_ne : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h ⟨0, hn⟩
    have hpos : 0 < (star v ⬝ᵥ (N₀ *ᵥ v)).re := by
      simpa only [RCLike.re_to_complex] using hN₀_pd.re_dotProduct_pos hv_ne
    have hnonneg : 0 ≤ (star v ⬝ᵥ (((x.ofLp 0 : ℂ) • N₀ + (x.ofLp 1 : ℂ) • N₁ +
        (x.ofLp 2 : ℂ) • N₂) *ᵥ v)).re := by
      simpa only [RCLike.re_to_complex] using hx.re_dotProduct_nonneg v
    simp only [hx1, hx2, Complex.ofReal_zero, zero_smul, add_zero, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hnonneg
    nlinarith
  · have hx0_lt_r : x.ofLp 0 < r := by
      by_contra hge; push Not at hge; exact hx_not ⟨le_trans hr_pos.le hge, by nlinarith [hr_sq]⟩
    let d : ℝ := 1 + r - x.ofLp 0
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    let t : ℝ := (r - x.ofLp 0) / d
    have ht_pos : 0 < t := div_pos (by linarith) hd_pos
    have h1mt_pos : 0 < 1 - t := by
      have : 1 - t = 1 / d := by
        dsimp only [t, d]; have hd0 : 1 + r - x.ofLp 0 ≠ 0 := hd_pos.ne'
        field_simp [hd0]; ring
      rw [this]; positivity
    let a : ℝ := x.ofLp 1 / r; let b : ℝ := x.ofLp 2 / r
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have h1 : a ^ 2 + b ^ 2 = (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2) / r ^ 2 := by
        dsimp only [a, b]; ring
      rw [h1, ← hr_sq, div_self (by positivity)]
    let L := t • N₀ + (1 - t) • ((x.ofLp 0 : ℂ) • N₀ + (x.ofLp 1 : ℂ) • N₁ +
      (x.ofLp 2 : ℂ) • N₂)
    have hL_pd : L.PosDef := (hN₀_pd.smul ht_pos).add_posSemidef (hx.smul h1mt_pos.le)
    let M : Matrix (Fin (n - 1)) (Fin n) ℂ := ((a : ℂ) + Complex.I * (b : ℂ)) • P + Q
    have hL_eq : L = (r / d) • (Mᴴ * M) := by
      rw [← linearComb_eq_gram_of_PQ h0 h1 h2 hab]; ext p q
      simp only [L, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
        t, a, b, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
      have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_pos.ne'
      have hd_def : (d : ℂ) = 1 + (r : ℂ) - (x.ofLp 0 : ℂ) := by
        dsimp only [d]; push_cast; ring
      field_simp [hd_ne, hr_ne]; rw [hd_def]; ring
    have hker_ne : LinearMap.ker M.mulVecLin ≠ ⊥ := by
      intro hbot
      have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
      rw [hbot, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrn
      have hle := Submodule.finrank_le (LinearMap.range M.mulVecLin)
      rw [Module.finrank_pi, Fintype.card_fin] at hle; omega
    obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hMv : M *ᵥ v = 0 := LinearMap.mem_ker.mp hv_ker
    have hLv : L *ᵥ v = 0 := by
      rw [hL_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_zero, smul_zero]
    have hpos : 0 < (star v ⬝ᵥ (L *ᵥ v)).re := by
      simpa only [RCLike.re_to_complex] using hL_pd.re_dotProduct_pos hv_ne
    rw [hLv, dotProduct_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos

private lemma posSemidef_mulVec_eq_zero_of_re_quad_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) {v : Fin n → ℂ}
    (hv : (star v ⬝ᵥ (M *ᵥ v)).re = 0) : M *ᵥ v = 0 := by
  let R : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt M
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hR_ct : Rᴴ * R = M := by
    rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq, hRR]
  have hzero : (star (R *ᵥ v) ⬝ᵥ (R *ᵥ v)).re = 0 := by
    have h1 : star (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = star v ⬝ᵥ (M *ᵥ v) := by
      rw [← hR_ct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hv]
  have hsum : ∑ i : Fin n, Complex.normSq ((R *ᵥ v) i) = 0 := by
    simpa only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum,
      re_conj_mul_self] using hzero
  have hRv : R *ᵥ v = 0 := by
    ext i
    exact Complex.normSq_eq_zero.mp (le_antisymm
      (hsum ▸ Finset.single_le_sum (f := fun j ↦ Complex.normSq ((R *ᵥ v) j))
        (fun j _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ i))
      (Complex.normSq_nonneg _))
  rw [← hRR, ← Matrix.mulVec_mulVec, hRv, Matrix.mulVec_zero]

/-- **Repaired $(n+1)$-rays criterion (general Hermitian triple)**:
if $D \subseteq \mathcal{S}_1(N_0, N_1, N_2)$ and $\partial \mathcal{S}_1(N_0, N_1, N_2)$ contains
at least $n + 1$ distinct unit-circle rays $(1, a, b)$ ($a^2 + b^2 = 1$), then
$\mathcal{S}_1(N_0, N_1, N_2) = D$ (without requiring $N_0 \succ 0$) and
`HasCircularPQDecomp (n - 1) N₀ N₁ N₂`. -/
theorem circularCone_eq_spectrahedralCone_of_subset_and_boundary_rays {n : ℕ}
    {N₀ N₁ N₂ : Matrix (Fin n) (Fin n) ℂ}
    (hN : ∀ i : Fin 3, (![N₀, N₁, N₂] i).IsHermitian)
    (hsub : (circularCone : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN)
    {S : Finset (ℝ × ℝ)} (hScard : n + 1 ≤ S.card)
    (hS : ∀ p ∈ S, p.1 ^ 2 + p.2 ^ 2 = 1 ∧
      WithLp.toLp 2 ![1, p.1, p.2] ∈
        frontier (ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN :
          Set (EuclideanSpace ℝ (Fin 3)))) :
    ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN = circularCone ∧
      HasCircularPQDecomp (n - 1) N₀ N₁ N₂ := by
  refine ⟨?_, (exists_PQ_sub_one_of_boundary_rays hN hsub hScard hS).2⟩
  have hN₀ : N₀.IsHermitian := hN 0
  have hN₁ : N₁.IsHermitian := hN 1
  have hN₂ : N₂.IsHermitian := hN 2
  have hpsd_pt (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≤ 1) :
      (N₀ + (a : ℂ) • N₁ + (b : ℂ) • N₂).PosSemidef := by
    have hxD : WithLp.toLp 2 ![(1 : ℝ), a, b] ∈ circularCone :=
      mem_circularCone_iff.mpr ⟨by norm_num, by simpa using hab⟩
    have hx := hsub hxD
    rw [SetLike.mem_coe, ProperCone.mem_spectrahedralCone_iff, Fin.sum_univ_three] at hx
    simpa [one_smul] using hx
  have hN0_psd : N₀.PosSemidef := by simpa using hpsd_pt 0 0 (by norm_num)
  have hN01p : (N₀ + N₁).PosSemidef := by simpa using hpsd_pt 1 0 (by norm_num)
  have hN01m : (N₀ - N₁).PosSemidef := by
    simpa [sub_eq_add_neg] using hpsd_pt (-1) 0 (by norm_num)
  have hN02p : (N₀ + N₂).PosSemidef := by simpa using hpsd_pt 0 1 (by norm_num)
  have hN02m : (N₀ - N₂).PosSemidef := by
    simpa [sub_eq_add_neg] using hpsd_pt 0 (-1) (by norm_num)
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := LinearMap.ker (Matrix.toEuclideanLin N₀)
  have hker_sub (v : EuclideanSpace ℂ (Fin n)) (hv : v ∈ K) :
      N₀ *ᵥ v.ofLp = 0 ∧ N₁ *ᵥ v.ofLp = 0 ∧ N₂ *ᵥ v.ofLp = 0 := by
    have h0 : N₀ *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)
    have haux {M : Matrix (Fin n) (Fin n) ℂ}
        (hp : (N₀ + M).PosSemidef) (hm : (N₀ - M).PosSemidef) : M *ᵥ v.ofLp = 0 := by
      have h1 : 0 ≤ (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re := by
        simpa only [RCLike.re_to_complex, Matrix.add_mulVec, h0, zero_add] using
          hp.re_dotProduct_nonneg v.ofLp
      have h2 : 0 ≤ -(star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re := by
        simpa only [RCLike.re_to_complex, Matrix.sub_mulVec, h0, zero_sub, dotProduct_neg,
          Complex.neg_re] using hm.re_dotProduct_nonneg v.ofLp
      have hq0 : (star v.ofLp ⬝ᵥ ((N₀ + M) *ᵥ v.ofLp)).re = 0 := by
        rw [Matrix.add_mulVec, h0, zero_add]; linarith
      simpa [Matrix.add_mulVec, h0] using posSemidef_mulVec_eq_zero_of_re_quad_eq_zero hp hq0
    exact ⟨h0, haux hN01p hN01m, haux hN02p hN02m⟩
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Kᗮ
  let m : ℕ := Module.finrank ℂ W
  have hm_le : m ≤ n := by simpa [m, finrank_euclideanSpace_fin] using Submodule.finrank_le W
  let bW : OrthonormalBasis (Fin m) ℂ W := stdOrthonormalBasis ℂ W
  let V : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j ↦ (bW j : EuclideanSpace ℂ (Fin n)).ofLp i
  have hVV : Vᴴ * V = 1 := by
    ext j₁ j₂
    have hi : inner ℂ (bW j₁ : EuclideanSpace ℂ (Fin n)) (bW j₂ : EuclideanSpace ℂ (Fin n)) =
        if j₁ = j₂ then 1 else 0 := orthonormal_iff_ite.mp bW.orthonormal j₁ j₂
    rw [PiLp.inner_apply] at hi
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      RCLike.inner_apply, mul_comm] using hi
  let N₀' : Matrix (Fin m) (Fin m) ℂ := Vᴴ * N₀ * V
  let N₁' : Matrix (Fin m) (Fin m) ℂ := Vᴴ * N₁ * V
  let N₂' : Matrix (Fin m) (Fin m) ℂ := Vᴴ * N₂ * V
  have hN' : ∀ i : Fin 3, (![N₀', N₁', N₂'] i).IsHermitian := by
    intro i; fin_cases i
    · simp [N₀', Matrix.IsHermitian, Matrix.conjTranspose_mul, hN₀.eq, Matrix.mul_assoc]
    · simp [N₁', Matrix.IsHermitian, Matrix.conjTranspose_mul, hN₁.eq, Matrix.mul_assoc]
    · simp [N₂', Matrix.IsHermitian, Matrix.conjTranspose_mul, hN₂.eq, Matrix.mul_assoc]
  have hN₀'_pd : N₀'.PosDef := by
    rw [(hN0_psd.conjTranspose_mul_mul_same V).posDef_iff_mulVec_injective]
    intro u₁ u₂ hEq; by_contra hne
    let u := u₁ - u₂; let w : Fin n → ℂ := V *ᵥ u
    have hqw : (star w ⬝ᵥ (N₀ *ᵥ w)).re = 0 := by
      have h1 : star w ⬝ᵥ (N₀ *ᵥ w) = star u ⬝ᵥ (N₀' *ᵥ u) := by
        dsimp only [w, N₀']
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, show N₀' *ᵥ u = 0 by rw [Matrix.mulVec_sub, hEq, sub_self], dotProduct_zero,
        Complex.zero_re]
    have hwK : WithLp.toLp 2 w ∈ K :=
      LinearMap.mem_ker.mpr (WithLp.ofLp_injective _
        (posSemidef_mulVec_eq_zero_of_re_quad_eq_zero hN0_psd hqw))
    have hwW : WithLp.toLp 2 w ∈ W := by
      have hlin : WithLp.toLp 2 w = ∑ j : Fin m, u j • (bW j : EuclideanSpace ℂ (Fin n)) := by
        ext i
        simp only [w, V, Matrix.mulVec, dotProduct, Matrix.of_apply,
          WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hlin]; exact Submodule.sum_mem W fun j _ ↦ Submodule.smul_mem W _ (bW j).prop
    have hw0_lp : WithLp.toLp 2 w = 0 := by
      have hbot : WithLp.toLp 2 w ∈ K ⊓ W := ⟨hwK, hwW⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
      exact hbot
    have hw0 : w = 0 := congrArg WithLp.ofLp hw0_lp
    have hu0 : u = 0 := by
      calc u = (Vᴴ * V) *ᵥ u := by rw [hVV, Matrix.one_mulVec]
        _ = Vᴴ *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    exact sub_ne_zero.mpr hne hu0
  have hcone_eq :
      ProperCone.spectrahedralCone ![N₀, N₁, N₂] hN =
        ProperCone.spectrahedralCone ![N₀', N₁', N₂'] hN' := by
    ext x
    rw [ProperCone.mem_spectrahedralCone_iff, ProperCone.mem_spectrahedralCone_iff]
    let M : Matrix (Fin n) (Fin n) ℂ := ∑ i : Fin 3, (x.ofLp i : ℂ) • ![N₀, N₁, N₂] i
    have hM_herm : M.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, (hN i).eq]
    have hM'_eq : ∑ i : Fin 3, (x.ofLp i : ℂ) • ![N₀', N₁', N₂'] i = Vᴴ * M * V := by
      rw [Fin.sum_univ_three]
      change (x.ofLp 0 : ℂ) • N₀' + (x.ofLp 1 : ℂ) • N₁' + (x.ofLp 2 : ℂ) • N₂' = Vᴴ * M * V
      simp only [M, Fin.sum_univ_three, N₀', N₁', N₂', Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      rfl
    rw [hM'_eq]; change M.PosSemidef ↔ (Vᴴ * M * V).PosSemidef
    refine ⟨fun hM ↦ hM.conjTranspose_mul_mul_same V, fun hM' ↦ ?_⟩
    rw [isHermitian_posSemidef_iff_re_nonneg hM_herm]
    intro w
    let wK : EuclideanSpace ℂ (Fin n) := K.starProjection (WithLp.toLp 2 w)
    let wW : EuclideanSpace ℂ (Fin n) := Kᗮ.starProjection (WithLp.toLp 2 w)
    have hwK : wK ∈ K := Submodule.starProjection_apply_mem K _
    have hwW : wW ∈ W := Submodule.starProjection_apply_mem Kᗮ _
    have hadd : wK + wW = WithLp.toLp 2 w :=
      Submodule.starProjection_add_starProjection_orthogonal (WithLp.toLp 2 w)
    have hMwK : M *ᵥ wK.ofLp = 0 := by
      rcases hker_sub wK hwK with ⟨h0, h1, h2⟩
      simp only [M, Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec]
      change (x.ofLp 0 : ℂ) • (N₀ *ᵥ wK.ofLp) + (x.ofLp 1 : ℂ) • (N₁ *ᵥ wK.ofLp) +
        (x.ofLp 2 : ℂ) • (N₂ *ᵥ wK.ofLp) = 0
      rw [h0, h1, h2]; simp
    have hw_eq : w = wK.ofLp + wW.ofLp := (congrArg WithLp.ofLp hadd).symm
    have hquad_eq : star w ⬝ᵥ (M *ᵥ w) = star wW.ofLp ⬝ᵥ (M *ᵥ wW.ofLp) := by
      rw [hw_eq, star_add, Matrix.mulVec_add, hMwK, zero_add, add_dotProduct]
      have hcross : star wK.ofLp ⬝ᵥ (M *ᵥ wW.ofLp) = 0 := by
        rw [show star wK.ofLp ⬝ᵥ (M *ᵥ wW.ofLp) = star (M *ᵥ wK.ofLp) ⬝ᵥ wW.ofLp by
          rw [Matrix.star_mulVec, hM_herm.eq, ← Matrix.dotProduct_mulVec],
          hMwK, star_zero, zero_dotProduct]
      rw [hcross, zero_add]
    let u : Fin m → ℂ := fun j ↦ bW.repr ⟨wW, hwW⟩ j
    have hwW_eq : wW.ofLp = V *ᵥ u := by
      have hrepr : wW = ∑ j : Fin m, u j • (bW j : EuclideanSpace ℂ (Fin n)) := by
        simpa [u] using (congrArg Subtype.val (bW.sum_repr ⟨wW, hwW⟩)).symm
      ext i
      rw [hrepr]
      simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hquad_eq, hwW_eq]
    have hq' : star (V *ᵥ u) ⬝ᵥ (M *ᵥ (V *ᵥ u)) = star u ⬝ᵥ ((Vᴴ * M * V) *ᵥ u) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hq']
    simpa only [RCLike.re_to_complex] using hM'.re_dotProduct_nonneg u
  obtain ⟨hm_pos, hdecomp'⟩ := exists_PQ_sub_one_of_boundary_rays hN'
    (by rw [← hcone_eq]; exact hsub) (by omega : m + 1 ≤ S.card) (by rw [← hcone_eq]; exact hS)
  rw [hcone_eq]
  exact (circularCone_eq_spectrahedralCone_iff_exists_PQ_of_posDef hm_pos hN' hN₀'_pd).mpr hdecomp'

end Papers.arxiv_2301_11054

end
