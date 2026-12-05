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
public import PaperLib.Analysis.OperatorSystem.FreeDuality
public import PaperLib.Analysis.OperatorSystem.MatrixIsometry
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.OperatorSystem.SmallMatrixIsometry
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Operator Systems over the Cone of Positive Semidefinite Matrices

This module formalizes the results on the cone $P_d$ of positive semidefinite complex matrices
(`arXiv:2301.11054v1`, Section 3.5, `OSaNRfinal.tex:304-335`; Example 3.12 is in
`PsdConeExample.lean`):
- an explicit Frobenius-orthonormal Hermitian basis `hermBasis d` of $\mathrm{Her}_d(\mathbb{C})$
  identifying `EuclideanSpace ℝ (Fin (d * d))` isometrically with `Matrix.HermFrobenius (Fin d)`
  and realizing $P_d$ as the self-dual, regular proper cone `psdCone d`;
- the positive operator system `psdSystem d` ($\mathrm{Psd}_d$), the positive-partial-transpose
  operator system `pptSystem d` ($\mathrm{Psd}_d^\Gamma$), and the free spectrahedron
  `freeSpectrahedronOfMap` associated with a unital Hermitian order isomorphism;
- mutual free duality `(psdSystem d).freeDual = pptSystem d` and
  `(pptSystem d).freeDual = psdSystem d`;
- for `d ≥ 1`, any free spectrahedron over `psdCone d` of LMI size `r ≤ 2 * d - 2`
  is contained in `psdSystem d` or `pptSystem d`, and dually for free numerical ranges;
- four-way `List.TFAE` characterization of easy matrix isometries via free
  spectrahedron containment in `psdSystem d` or `pptSystem d`.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology

open OperatorSystemOrder

/-! ### Orthonormal Hermitian Basis of $\mathrm{Her}_d(\mathbb{C})$ -/

/-- Explicit Frobenius-orthonormal Hermitian basis of $\mathrm{Her}_d(\mathbb{C})$ indexed by
`Fin (d * d)` via `finProdFinEquiv`. -/
def hermBasis (d : ℕ) (k : Fin (d * d)) : Matrix (Fin d) (Fin d) ℂ :=
  let p := finProdFinEquiv.symm k
  if p.1 = p.2 then Matrix.single p.1 p.1 1
  else if p.1 < p.2 then
    ((Real.sqrt 2 : ℂ)⁻¹) • (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)
  else
    (Complex.I / (Real.sqrt 2 : ℂ)) • (Matrix.single p.2 p.1 1 - Matrix.single p.1 p.2 1)

lemma hermBasis_def (d : ℕ) (k : Fin (d * d)) :
    hermBasis d k =
      let p := finProdFinEquiv.symm k
      if p.1 = p.2 then Matrix.single p.1 p.1 1
      else if p.1 < p.2 then
        ((Real.sqrt 2 : ℂ)⁻¹) • (Matrix.single p.1 p.2 1 + Matrix.single p.2 p.1 1)
      else
        (Complex.I / (Real.sqrt 2 : ℂ)) • (Matrix.single p.2 p.1 1 - Matrix.single p.1 p.2 1) :=
  by rfl

@[simp] lemma hermBasis_diag (d : ℕ) (i : Fin d) :
    hermBasis d (finProdFinEquiv (i, i)) = Matrix.single i i 1 := by
  simp [hermBasis_def]

lemma hermBasis_lt (d : ℕ) {i j : Fin d} (hij : i < j) :
    hermBasis d (finProdFinEquiv (i, j)) =
      ((Real.sqrt 2 : ℂ)⁻¹) • (Matrix.single i j 1 + Matrix.single j i 1) := by
  simp [hermBasis_def, hij.ne, hij]

lemma hermBasis_gt (d : ℕ) {i j : Fin d} (hij : j < i) :
    hermBasis d (finProdFinEquiv (i, j)) =
      (Complex.I / (Real.sqrt 2 : ℂ)) • (Matrix.single j i 1 - Matrix.single i j 1) := by
  simp [hermBasis_def, hij.ne', hij.not_gt]

/-- Every basis matrix `hermBasis d k` is Hermitian. -/
theorem isHermitian_hermBasis (d : ℕ) (k : Fin (d * d)) : (hermBasis d k).IsHermitian := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hermBasis_lt d hij, Matrix.IsHermitian, Matrix.conjTranspose_smul]
    have hsqrt : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
    rw [hsqrt]; congr 1
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.single_apply, add_comm, and_comm]
  · rw [hermBasis_diag]
    ext a b; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  · rw [hermBasis_gt d hij, Matrix.IsHermitian, Matrix.conjTranspose_smul]
    have hsc : star (Complex.I / (Real.sqrt 2 : ℂ)) = -(Complex.I / (Real.sqrt 2 : ℂ)) := by
      simp [neg_div]
    have hmat : (Matrix.single j i (1 : ℂ) - Matrix.single i j 1)ᴴ =
        -(Matrix.single j i 1 - Matrix.single i j 1) := by
      ext a b; simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    rw [hsc, hmat, neg_smul_neg]

/-- Transposing a diagonal basis matrix leaves it unchanged. -/
theorem hermBasis_transpose_diag (d : ℕ) (i : Fin d) :
    (hermBasis d (finProdFinEquiv (i, i)))ᵀ = hermBasis d (finProdFinEquiv (i, i)) := by
  rw [hermBasis_diag]; ext a b; simp [Matrix.single_apply, and_comm]

/-- Transposing an upper-triangular symmetric basis matrix leaves it unchanged. -/
theorem hermBasis_transpose_lt (d : ℕ) {i j : Fin d} (hij : i < j) :
    (hermBasis d (finProdFinEquiv (i, j)))ᵀ = hermBasis d (finProdFinEquiv (i, j)) := by
  rw [hermBasis_lt d hij, Matrix.transpose_smul]
  congr 1; ext a b; simp [Matrix.single_apply, add_comm, and_comm]

/-- Transposing a lower-triangular skew-symmetric basis matrix negates it. -/
theorem hermBasis_transpose_gt (d : ℕ) {i j : Fin d} (hij : j < i) :
    (hermBasis d (finProdFinEquiv (i, j)))ᵀ = -hermBasis d (finProdFinEquiv (i, j)) := by
  rw [hermBasis_gt d hij, Matrix.transpose_smul, ← smul_neg]
  congr 1; ext a b; simp [Matrix.single_apply, and_comm]

/-- Every transposed basis matrix `(hermBasis d k)ᵀ` is Hermitian. -/
theorem isHermitian_transpose_hermBasis (d : ℕ) (k : Fin (d * d)) :
    (hermBasis d k)ᵀ.IsHermitian :=
  (isHermitian_hermBasis d k).transpose

private lemma hermBasis_apply_eq_zero_of_ne {d : ℕ} {k : Fin (d * d)} {a b : Fin d}
    (h1 : k ≠ finProdFinEquiv (a, b)) (h2 : k ≠ finProdFinEquiv (b, a)) :
    hermBasis d k a b = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hab1 : (i, j) ≠ (a, b) := fun h ↦ h1 (congrArg finProdFinEquiv h)
  have hab2 : (i, j) ≠ (b, a) := fun h ↦ h2 (congrArg finProdFinEquiv h)
  have hs1 : Matrix.single i j (1 : ℂ) a b = 0 := by
    simp only [Matrix.single_apply]; split_ifs with h
    · exact absurd (Prod.ext h.1 h.2) hab1
    · rfl
  have hs2 : Matrix.single j i (1 : ℂ) a b = 0 := by
    simp only [Matrix.single_apply]; split_ifs with h
    · exact absurd (Prod.ext h.2 h.1) hab2
    · rfl
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [hermBasis_lt d hij]; simp [hs1, hs2]
  · rw [hermBasis_diag]; exact hs1
  · rw [hermBasis_gt d hij]; simp [hs2, hs1]

private lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
  have hsqrt : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, ← Complex.ofReal_mul, hsqrt, Complex.ofReal_ofNat]

private lemma div_sqrt_two_I_sq :
    (Complex.I / (Real.sqrt 2 : ℂ)) * (Complex.I / (Real.sqrt 2 : ℂ)) = -(2⁻¹ : ℂ) := by
  rw [div_mul_div_comm, Complex.I_mul_I, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
  ring

private lemma sum_hermBasis_entry_mul_lt {d : ℕ} {a b : Fin d} (hab : a < b) (c e : Fin d) :
    (∑ k : Fin (d * d), hermBasis d k a b * hermBasis d k e c) =
      if a = c ∧ b = e then 1 else 0 := by
  have hsq := inv_sqrt_two_sq
  have hsqI := div_sqrt_two_I_sq
  let k₁ := finProdFinEquiv (a, b)
  let k₂ := finProdFinEquiv (b, a)
  have hne : k₁ ≠ k₂ := fun h ↦ hab.ne (congrArg Prod.fst (finProdFinEquiv.injective h))
  have hsub : (∑ k : Fin (d * d), hermBasis d k a b * hermBasis d k e c) =
      hermBasis d k₁ a b * hermBasis d k₁ e c + hermBasis d k₂ a b * hermBasis d k₂ e c := by
    have hsubset : ∑ k : Fin (d * d), hermBasis d k a b * hermBasis d k e c =
        ∑ k ∈ ({k₁, k₂} : Finset (Fin (d * d))), hermBasis d k a b * hermBasis d k e c := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hermBasis_apply_eq_zero_of_ne hk.1 hk.2, zero_mul]
    rw [hsubset, Finset.sum_pair hne]
  rw [hsub, hermBasis_lt d hab, hermBasis_gt d hab]
  by_cases hce1 : a = c ∧ b = e
  · rcases hce1 with ⟨rfl, rfl⟩; simp [hab.ne, hab.ne', hsq, hsqI]; ring
  · by_cases hce2 : b = c ∧ a = e
    · rcases hce2 with ⟨rfl, rfl⟩; simp [hab.ne, hab.ne', hsq, hsqI]
    · have hec1 : ¬(a = e ∧ b = c) := fun h ↦ hce2 ⟨h.2, h.1⟩
      have hec2 : ¬(b = e ∧ a = c) := fun h ↦ hce1 ⟨h.2, h.1⟩
      simp [hce1, hec1, hec2]

private lemma sum_hermBasis_entry_mul {d : ℕ} (a b c e : Fin d) :
    (∑ k : Fin (d * d), hermBasis d k a b * hermBasis d k e c) =
      if a = c ∧ b = e then 1 else 0 := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact sum_hermBasis_entry_mul_lt hab c e
  · rw [Finset.sum_eq_single (finProdFinEquiv (a, a))]
    · rw [hermBasis_diag]; simp [Matrix.single_apply, and_comm]
    · intro k _ hk; rw [hermBasis_apply_eq_zero_of_ne hk hk, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · have h := congrArg (starRingEnd ℂ) (sum_hermBasis_entry_mul_lt hab e c)
    rw [map_sum] at h
    have hconj : ∑ k : Fin (d * d), (starRingEnd ℂ) (hermBasis d k b a * hermBasis d k c e) =
        ∑ k : Fin (d * d), hermBasis d k a b * hermBasis d k e c := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, starRingEnd_apply, starRingEnd_apply,
        (isHermitian_hermBasis d k).apply a b, (isHermitian_hermBasis d k).apply e c]
    rw [hconj] at h
    rw [h]
    by_cases h1 : a = c ∧ b = e
    · rcases h1 with ⟨rfl, rfl⟩; simp
    · have h2 : ¬(b = e ∧ a = c) := fun h' ↦ h1 ⟨h'.2, h'.1⟩
      simp [h1, h2]

private lemma trace_single_mul_single {d : ℕ} (a b c e : Fin d) :
    (Matrix.single a b (1 : ℂ) * Matrix.single c e 1).trace =
      if b = c ∧ a = e then 1 else 0 := by
  have htr : (Matrix.single a b (1 : ℂ) * Matrix.single c e 1).trace =
      ∑ x : Fin d, ∑ y : Fin d, Matrix.single a b (1 : ℂ) x y * Matrix.single c e 1 y x := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [htr, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [Matrix.single_apply, eq_comm, and_comm]
    · intro x _ hx; simp [Matrix.single_apply, hx.symm]
    · intro hb; exact False.elim (hb (Finset.mem_univ _))
  · intro x _ hx; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.single_apply, hx.symm]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

private lemma trace_hermBasis_lt_diag {d : ℕ} {i₁ j₁ i₂ : Fin d} (h1 : i₁ < j₁) :
    (hermBasis d (finProdFinEquiv (i₁, j₁)) * hermBasis d (finProdFinEquiv (i₂, i₂))).trace =
      0 := by
  rw [hermBasis_lt d h1, hermBasis_diag, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.add_mul, Matrix.trace_add, trace_single_mul_single, trace_single_mul_single]
  have ha : ¬(j₁ = i₂ ∧ i₁ = i₂) := fun h ↦ h1.ne (h.2.trans h.1.symm)
  have hb : ¬(i₁ = i₂ ∧ j₁ = i₂) := fun h ↦ h1.ne (h.1.trans h.2.symm)
  simp [ha, hb]

private lemma trace_hermBasis_gt_diag {d : ℕ} {i₁ j₁ i₂ : Fin d} (h1 : j₁ < i₁) :
    (hermBasis d (finProdFinEquiv (i₁, j₁)) * hermBasis d (finProdFinEquiv (i₂, i₂))).trace =
      0 := by
  rw [hermBasis_gt d h1, hermBasis_diag, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.sub_mul, Matrix.trace_sub, trace_single_mul_single, trace_single_mul_single]
  have ha : ¬(i₁ = i₂ ∧ j₁ = i₂) := fun h ↦ h1.ne' (h.1.trans h.2.symm)
  have hb : ¬(j₁ = i₂ ∧ i₁ = i₂) := fun h ↦ h1.ne' (h.2.trans h.1.symm)
  simp [ha, hb]

private lemma trace_hermBasis_lt_gt {d : ℕ} {i₁ j₁ i₂ j₂ : Fin d}
    (h1 : i₁ < j₁) (h2 : j₂ < i₂) :
    (hermBasis d (finProdFinEquiv (i₁, j₁)) * hermBasis d (finProdFinEquiv (i₂, j₂))).trace =
      0 := by
  rw [hermBasis_lt d h1, hermBasis_gt d h2, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Matrix.trace_smul, smul_smul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    trace_single_mul_single, trace_single_mul_single, trace_single_mul_single,
    trace_single_mul_single]
  have h11 : ¬(j₁ = j₂ ∧ i₁ = i₂) := fun h ↦ by omega
  have h22 : ¬(i₁ = i₂ ∧ j₁ = j₂) := fun h ↦ by omega
  by_cases heq : i₁ = j₂ ∧ j₁ = i₂
  · rcases heq with ⟨rfl, rfl⟩; simp [h1.ne, h1.ne']
  · have h12 : ¬(j₁ = i₂ ∧ i₁ = j₂) := fun h ↦ heq ⟨h.2, h.1⟩
    simp [heq, h11, h12, h22]

/-- Frobenius orthonormality of `hermBasis d`: `tr(E_k E_l) = δ_{k, l}`. -/
theorem trace_hermBasis_mul_hermBasis (d : ℕ) (k l : Fin (d * d)) :
    (hermBasis d k * hermBasis d l).trace = if k = l then 1 else 0 := by
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective l
  simp only [finProdFinEquiv.injective.eq_iff]
  have hsq := inv_sqrt_two_sq
  have hsqI := div_sqrt_two_I_sq
  rcases lt_trichotomy i₁ j₁ with h1 | rfl | h1 <;>
    rcases lt_trichotomy i₂ j₂ with h2 | rfl | h2
  · rw [hermBasis_lt d h1, hermBasis_lt d h2, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      trace_single_mul_single, trace_single_mul_single, trace_single_mul_single,
      trace_single_mul_single]
    by_cases heq : (i₁, j₁) = (i₂, j₂)
    · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; simp [h1.ne, h1.ne', hsq]; norm_num
    · have h12 : ¬(j₁ = i₂ ∧ i₁ = j₂) := fun h ↦ by omega
      have h21 : ¬(i₁ = j₂ ∧ j₁ = i₂) := fun h ↦ by omega
      have h11 : ¬(j₁ = j₂ ∧ i₁ = i₂) := fun h ↦ heq (Prod.ext h.2 h.1)
      have h22 : ¬(i₁ = i₂ ∧ j₁ = j₂) := fun h ↦ heq (Prod.ext h.1 h.2)
      simp [heq, h12, h21, h11, h22]
  · have hne : (i₁, j₁) ≠ (i₂, i₂) :=
      fun h ↦ h1.ne ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    rw [trace_hermBasis_lt_diag h1]; simp [hne]
  · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ by
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact h1.asymm h2
    rw [trace_hermBasis_lt_gt h1 h2]; simp [hne]
  · have hne : (i₁, i₁) ≠ (i₂, j₂) :=
      fun h ↦ h2.ne ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
    rw [Matrix.trace_mul_comm, trace_hermBasis_lt_diag h2]; simp [hne]
  · rw [hermBasis_diag, hermBasis_diag, trace_single_mul_single]
    by_cases heq : i₁ = i₂
    · subst heq; simp
    · simp [heq]
  · have hne : (i₁, i₁) ≠ (i₂, j₂) :=
      fun h ↦ h2.ne' ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
    rw [Matrix.trace_mul_comm, trace_hermBasis_gt_diag h2]; simp [hne]
  · have hne : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ by
      rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩; exact h2.asymm h1
    rw [Matrix.trace_mul_comm, trace_hermBasis_lt_gt h2 h1]; simp [hne]
  · have hne : (i₁, j₁) ≠ (i₂, i₂) :=
      fun h ↦ h1.ne' ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    rw [trace_hermBasis_gt_diag h1]; simp [hne]
  · rw [hermBasis_gt d h1, hermBasis_gt d h2, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      trace_single_mul_single, trace_single_mul_single, trace_single_mul_single,
      trace_single_mul_single]
    by_cases heq : (i₁, j₁) = (i₂, j₂)
    · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩; simp [h1.ne, h1.ne', hsqI]; norm_num
    · have h11 : ¬(i₁ = i₂ ∧ j₁ = j₂) := fun h ↦ heq (Prod.ext h.1 h.2)
      have h12 : ¬(i₁ = j₂ ∧ j₁ = i₂) := fun h ↦ by omega
      have h21 : ¬(j₁ = i₂ ∧ i₁ = j₂) := fun h ↦ by omega
      have h22 : ¬(j₁ = j₂ ∧ i₁ = i₂) := fun h ↦ heq (Prod.ext h.2 h.1)
      simp [heq, h11, h12, h21, h22]

/-- Coordinate expansion of any complex matrix $A \in \mathrm{Mat}_d(\mathbb{C})$ in
`hermBasis d`. -/
theorem eq_sum_trace_hermBasis_mul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    A = ∑ k : Fin (d * d), (hermBasis d k * A).trace • hermBasis d k := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  calc
    A i j = ∑ c : Fin d, ∑ e : Fin d, A c e * (if i = c ∧ j = e then (1 : ℂ) else 0) := by
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro e _ he; simp [he.symm]
            · intro hj; exact False.elim (hj (Finset.mem_univ _))
          · intro c _ hc; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hc.symm]
          · intro hi; exact False.elim (hi (Finset.mem_univ _))
    _ = ∑ c : Fin d, ∑ e : Fin d,
          A c e * ∑ k : Fin (d * d), hermBasis d k i j * hermBasis d k e c := by
        simp_rw [sum_hermBasis_entry_mul]
    _ = ∑ c : Fin d, ∑ k : Fin (d * d), ∑ e : Fin d,
          A c e * (hermBasis d k i j * hermBasis d k e c) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ = ∑ k : Fin (d * d), ∑ c : Fin d, ∑ e : Fin d,
          A c e * (hermBasis d k i j * hermBasis d k e c) := Finset.sum_comm
    _ = ∑ k : Fin (d * d), (∑ e : Fin d, ∑ c : Fin d, hermBasis d k e c * A c e) *
          hermBasis d k i j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma re_trace_hermBasis_mul_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (k : Fin (d * d)) :
    (((hermBasis d k * A).trace).re : ℂ) = (hermBasis d k * A).trace := by
  refine Complex.ext rfl (Complex.conj_eq_iff_im.mp ?_).symm
  change star ((hermBasis d k * A).trace) = (hermBasis d k * A).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq,
    (isHermitian_hermBasis d k).eq, Matrix.trace_mul_comm]

/-- Maximally entangled partial-transpose identity:
$\sum_k E_k \otimes E_k^{\mathsf{T}} = \sum_{i,j} E_{ij} \otimes E_{ij}$. -/
theorem sum_kronecker_hermBasis_transpose (d : ℕ) :
    (∑ k : Fin (d * d), hermBasis d k ⊗ₖ (hermBasis d k)ᵀ) =
      ∑ i : Fin d, ∑ j : Fin d,
        Matrix.single i j (1 : ℂ) ⊗ₖ Matrix.single i j (1 : ℂ) := by
  ext ⟨a, c⟩ ⟨b, e⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.transpose_apply, Matrix.single_apply]
  rw [sum_hermBasis_entry_mul, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases hac : a = c <;> by_cases hbe : b = e <;> simp [hac, hbe]
    · intro j _ hj; by_cases hac : a = c <;> simp [hac, hj]
    · intro hb; exact False.elim (hb (Finset.mem_univ _))
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro ha; exact False.elim (ha (Finset.mem_univ _))

private lemma posSemidef_sum_kronecker_hermBasis_transpose (d : ℕ) :
    (∑ k : Fin (d * d), hermBasis d k ⊗ₖ (hermBasis d k)ᵀ).PosSemidef := by
  let Ω : Matrix (Fin d × Fin d) (Fin 1) ℂ := Matrix.of fun p _ ↦ if p.1 = p.2 then 1 else 0
  have heq : (∑ k : Fin (d * d), hermBasis d k ⊗ₖ (hermBasis d k)ᵀ) = Ω * Ωᴴ := by
    ext ⟨a, c⟩ ⟨b, e⟩
    simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
      sum_hermBasis_entry_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Ω, Matrix.of_apply,
      Fin.sum_univ_one]
    by_cases hac : a = c <;> by_cases hbe : b = e <;> simp [hac, hbe]
  rw [heq]
  have h : (Ω * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Ωᴴ).PosSemidef :=
    Matrix.PosSemidef.mul_mul_conjTranspose_same Matrix.PosSemidef.one Ω
  rwa [Matrix.mul_one] at h

/-! ### Coordinate Equivalence, $P_d$, $\mathrm{Psd}_d$, and $\mathrm{Psd}_d^\Gamma$ -/

private def hermBasisFrob (d : ℕ) (k : Fin (d * d)) : Matrix.HermFrobenius (Fin d) :=
  Matrix.HermFrobenius.ofIsHermitian (hermBasis d k) (isHermitian_hermBasis d k)

/-- Isometric `ℝ`-linear equivalence identifying `EuclideanSpace ℝ (Fin (d * d))` with
`Matrix.HermFrobenius (Fin d)` via `hermBasis d`. -/
def hermBasisEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d * d)) ≃ₗᵢ[ℝ] Matrix.HermFrobenius (Fin d) where
  toFun a := ∑ k : Fin (d * d), a.ofLp k • hermBasisFrob d k
  invFun X := WithLp.toLp 2 fun k ↦ ((hermBasis d k * X.toMatrix).trace).re
  map_add' a b := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
      smul_smul]
  left_inv a := by
    apply (WithLp.ext_iff 2).mpr; ext k
    simp only [map_sum, map_smul, hermBasisFrob,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_sum, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, trace_hermBasis_mul_hermBasis, Complex.real_smul]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))
  right_inv X := by
    apply Matrix.HermFrobenius.toMatrix_injective
    simp only [map_sum, map_smul, hermBasisFrob, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    conv_rhs => rw [eq_sum_trace_hermBasis_mul X.toMatrix]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext p q
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
      re_trace_hermBasis_mul_of_isHermitian X.isHermitian_toMatrix]
  norm_map' a := by
    have hsq : ‖∑ k : Fin (d * d), a.ofLp k • hermBasisFrob d k‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        Matrix.HermFrobenius.inner_eq_re_trace_mul, hermBasisFrob,
        Matrix.HermFrobenius.toMatrix_ofIsHermitian, trace_hermBasis_mul_hermBasis]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp; ring
      · intro l _ hl; simp [Ne.symm hl]
      · intro hk; exact False.elim (hk (Finset.mem_univ _))
    change ‖∑ k : Fin (d * d), a.ofLp k • hermBasisFrob d k‖ = ‖a‖
    nlinarith [norm_nonneg (∑ k : Fin (d * d), a.ofLp k • hermBasisFrob d k), norm_nonneg a]

lemma hermBasisEquiv_def (d : ℕ) (a : EuclideanSpace ℝ (Fin (d * d))) :
    hermBasisEquiv d a =
      ∑ k : Fin (d * d),
        a.ofLp k • Matrix.HermFrobenius.ofIsHermitian (hermBasis d k) (isHermitian_hermBasis d k) :=
  by rfl

@[simp] lemma toMatrix_hermBasisEquiv (d : ℕ) (a : EuclideanSpace ℝ (Fin (d * d))) :
    (hermBasisEquiv d a).toMatrix = ∑ k : Fin (d * d), (a.ofLp k : ℂ) • hermBasis d k := by
  rw [hermBasisEquiv_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
  ext p q; simp [Complex.real_smul]

@[simp] lemma hermBasisEquiv_symm_apply (d : ℕ) (X : Matrix.HermFrobenius (Fin d))
    (k : Fin (d * d)) :
    ((hermBasisEquiv d).symm X).ofLp k = ((hermBasis d k * X.toMatrix).trace).re := by rfl

/-- The proper cone $P_d$ of positive semidefinite matrices in $\mathrm{Her}_d(\mathbb{C})$
represented in coordinates `EuclideanSpace ℝ (Fin (d * d))`. -/
def psdCone (d : ℕ) : ProperCone ℝ (EuclideanSpace ℝ (Fin (d * d))) :=
  ProperCone.spectrahedralCone (hermBasis d) (isHermitian_hermBasis d)

lemma psdCone_def (d : ℕ) :
    psdCone d = ProperCone.spectrahedralCone (hermBasis d) (isHermitian_hermBasis d) := by rfl

@[simp, grind =] lemma mem_psdCone_iff {d : ℕ} {a : EuclideanSpace ℝ (Fin (d * d))} :
    a ∈ psdCone d ↔ (∑ k : Fin (d * d), (a.ofLp k : ℂ) • hermBasis d k).PosSemidef := by
  rw [psdCone_def, ProperCone.mem_spectrahedralCone_iff]

lemma mem_psdCone_iff_hermBasisEquiv {d : ℕ} {a : EuclideanSpace ℝ (Fin (d * d))} :
    a ∈ psdCone d ↔ hermBasisEquiv d a ∈ ProperCone.hermPsdCone (Fin d) := by
  rw [mem_psdCone_iff, ProperCone.mem_hermPsdCone_iff, toMatrix_hermBasisEquiv]

/-- The PSD cone `psdCone d` is self-dual under the Euclidean inner product. -/
theorem isSelfDual_psdCone (d : ℕ) : (psdCone d).IsSelfDual := by
  rw [ProperCone.isSelfDual_iff]
  ext a
  rw [ProperCone.mem_innerDual, mem_psdCone_iff_hermBasisEquiv,
    ← ProperCone.innerDual_hermPsdCone (Fin d), ProperCone.mem_innerDual]
  simp only [SetLike.mem_coe]
  refine ⟨fun h Y hY ↦ ?_, fun h b hb ↦ ?_⟩
  · have hmem : (hermBasisEquiv d).symm Y ∈ psdCone d := by
      rwa [mem_psdCone_iff_hermBasisEquiv, (hermBasisEquiv d).apply_symm_apply]
    have h0 := h hmem
    rwa [← (hermBasisEquiv d).inner_map_map, (hermBasisEquiv d).apply_symm_apply] at h0
  · rw [← (hermBasisEquiv d).inner_map_map]
    exact h (mem_psdCone_iff_hermBasisEquiv.mp hb)

/-- The PSD cone `psdCone d` is regular (salient and solid). -/
theorem isRegular_psdCone (d : ℕ) : (psdCone d).IsRegular :=
  (isSelfDual_psdCone d).isRegular

/-- Transposing the Hermitian basis leaves the classical spectrahedral cone equal to `psdCone d`. -/
theorem spectrahedralCone_transpose_hermBasis_eq_psdCone (d : ℕ) :
    ProperCone.spectrahedralCone (fun k ↦ (hermBasis d k)ᵀ)
      (isHermitian_transpose_hermBasis d) = psdCone d := by
  ext a
  rw [ProperCone.mem_spectrahedralCone_iff, mem_psdCone_iff]
  have htr : (∑ k : Fin (d * d), (a.ofLp k : ℂ) • (hermBasis d k)ᵀ) =
      (∑ k : Fin (d * d), (a.ofLp k : ℂ) • hermBasis d k)ᵀ := by
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (Matrix.transpose_smul _ _).symm
  rw [htr, Matrix.posSemidef_transpose_iff]

/-- The positive semidefinite operator system $\mathrm{Psd}_d$. -/
def psdSystem (d : ℕ) : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d))) :=
  OperatorSystemOrder.freeSpectrahedron (hermBasis d) (isHermitian_hermBasis d)
    (psdCone_def d ▸ isRegular_psdCone d)

lemma psdSystem_def (d : ℕ) :
    psdSystem d = OperatorSystemOrder.freeSpectrahedron (hermBasis d) (isHermitian_hermBasis d)
      (psdCone_def d ▸ isRegular_psdCone d) := by rfl

@[simp, grind =] lemma mem_psdSystem_cone_iff {d s : ℕ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin (d * d))))} :
    A ∈ (psdSystem d).cone s ↔
      (∑ k : Fin (d * d),
        (coordHermMatrixEquiv (d * d) s A k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ
          hermBasis d k).PosSemidef := by
  rw [psdSystem_def, mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff]

/-- The positive partial transpose operator system $\mathrm{Psd}_d^\Gamma$. -/
def pptSystem (d : ℕ) : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d))) :=
  OperatorSystemOrder.freeSpectrahedron (fun k ↦ (hermBasis d k)ᵀ)
    (isHermitian_transpose_hermBasis d)
    (spectrahedralCone_transpose_hermBasis_eq_psdCone d ▸ isRegular_psdCone d)

lemma pptSystem_def (d : ℕ) :
    pptSystem d = OperatorSystemOrder.freeSpectrahedron (fun k ↦ (hermBasis d k)ᵀ)
      (isHermitian_transpose_hermBasis d)
      (spectrahedralCone_transpose_hermBasis_eq_psdCone d ▸ isRegular_psdCone d) := by rfl

@[simp, grind =] lemma mem_pptSystem_cone_iff {d s : ℕ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin (d * d))))} :
    A ∈ (pptSystem d).cone s ↔
      (∑ k : Fin (d * d),
        (coordHermMatrixEquiv (d * d) s A k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ
          (hermBasis d k)ᵀ).PosSemidef := by
  rw [pptSystem_def, mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff]

/-- Mapping `hermBasis d` by a unital Hermitian order isomorphism preserves `psdCone d`. -/
theorem spectrahedralCone_map_hermBasis_eq_psdCone {d r : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (hφ : Matrix.IsHermitianOrderIso φ) :
    ProperCone.spectrahedralCone (fun k ↦ φ (hermBasis d k))
      (fun k ↦ hφ.isHermitian_map (isHermitian_hermBasis d k)) = psdCone d := by
  ext a
  rw [ProperCone.mem_spectrahedralCone_iff, mem_psdCone_iff]
  have hmap : (∑ k : Fin (d * d), (a.ofLp k : ℂ) • φ (hermBasis d k)) =
      φ (∑ k : Fin (d * d), (a.ofLp k : ℂ) • hermBasis d k) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ (map_smul φ _ _).symm
  rw [hmap, ← hφ.posSemidef_iff_of_all]

/-- The free spectrahedron over `psdCone d` defined by a unital Hermitian order isomorphism
$\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$. -/
def freeSpectrahedronOfMap {d r : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (hφ : Matrix.IsHermitianOrderIso φ) :
    OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d))) :=
  OperatorSystemOrder.freeSpectrahedron (fun k ↦ φ (hermBasis d k))
    (fun k ↦ hφ.isHermitian_map (isHermitian_hermBasis d k))
    (spectrahedralCone_map_hermBasis_eq_psdCone φ hφ ▸ isRegular_psdCone d)

lemma freeSpectrahedronOfMap_def {d r : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (hφ : Matrix.IsHermitianOrderIso φ) :
    freeSpectrahedronOfMap φ hφ =
      OperatorSystemOrder.freeSpectrahedron (fun k ↦ φ (hermBasis d k))
        (fun k ↦ hφ.isHermitian_map (isHermitian_hermBasis d k))
        (spectrahedralCone_map_hermBasis_eq_psdCone φ hφ ▸ isRegular_psdCone d) := by rfl

@[simp, grind =] lemma mem_freeSpectrahedronOfMap_cone_iff {d r s : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : Matrix.IsHermitianOrderIso φ)
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin (d * d))))} :
    A ∈ (freeSpectrahedronOfMap φ hφ).cone s ↔
      (∑ k : Fin (d * d),
        (coordHermMatrixEquiv (d * d) s A k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ
          φ (hermBasis d k)).PosSemidef := by
  rw [freeSpectrahedronOfMap_def, mem_freeSpectrahedron_cone_iff,
    Matrix.mem_freeSpectrahedralSet_iff]

@[simp] theorem levelOne_psdSystem (d : ℕ) :
    (psdSystem d).levelOneCone.comap
        (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap = psdCone d := by
  rw [psdSystem_def, levelOne_freeSpectrahedron, ← psdCone_def]

@[simp] theorem levelOne_pptSystem (d : ℕ) :
    (pptSystem d).levelOneCone.comap
        (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap = psdCone d := by
  rw [pptSystem_def, levelOne_freeSpectrahedron, spectrahedralCone_transpose_hermBasis_eq_psdCone]

@[simp] theorem levelOne_freeSpectrahedronOfMap {d r : ℕ}
    (φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ)
    (hφ : Matrix.IsHermitianOrderIso φ) :
    (freeSpectrahedronOfMap φ hφ).levelOneCone.comap
        (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap = psdCone d := by
  rw [freeSpectrahedronOfMap_def, levelOne_freeSpectrahedron,
    spectrahedralCone_map_hermBasis_eq_psdCone φ hφ]

/-! ### Mutual Free Duality of $\mathrm{Psd}_d$ and $\mathrm{Psd}_d^\Gamma$ -/

private lemma posSemidef_finsetSum {ι n : Type*} (s : Finset ι)
    {f : ι → Matrix n n ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Mutual free duality: $\mathrm{Psd}_d^\vee = \mathrm{Psd}_d^\Gamma$. -/
theorem freeDual_psdSystem_eq_pptSystem (d : ℕ) : (psdSystem d).freeDual = pptSystem d := by
  rw [psdSystem_def, freeDual_freeSpectrahedron]
  refine ext_of_one_le fun s _ ↦ ProperCone.ext fun A ↦ ?_
  rw [mem_freeNumericalRange_cone_iff, Matrix.mem_congruenceConeSet_iff, mem_pptSystem_cone_iff]
  let A' : Fin (d * d) → Matrix (Fin s) (Fin s) ℂ :=
    fun k ↦ (coordHermMatrixEquiv (d * d) s A k : Matrix (Fin s) (Fin s) ℂ)
  constructor
  · rintro ⟨m, V, hV⟩
    have hsum : (∑ k : Fin (d * d), A' k ⊗ₖ (hermBasis d k)ᵀ) =
        ∑ j : Fin m, (V j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ *
          (∑ k : Fin (d * d), hermBasis d k ⊗ₖ (hermBasis d k)ᵀ) *
          (V j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      simp only [Matrix.rect_mul_sum, Matrix.rect_sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [A']; rw [hV k]
      have hct (j : Fin m) : (V j ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ =
          (V j)ᴴ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext ⟨p, a⟩ ⟨q, b⟩
        simp [Matrix.conjTranspose_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ), eq_comm]
      have hsum_k : (∑ j : Fin m, (V j)ᴴ * hermBasis d k * V j) ⊗ₖ (hermBasis d k)ᵀ =
          ∑ j : Fin m, ((V j)ᴴ * hermBasis d k * V j) ⊗ₖ (hermBasis d k)ᵀ := by
        ext ⟨p, a⟩ ⟨q, b⟩; simp [Matrix.sum_apply, Finset.sum_mul]
      rw [hsum_k]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hct, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    rw [hsum]
    exact posSemidef_finsetSum Finset.univ fun j _ ↦
      (posSemidef_sum_kronecker_hermBasis_transpose d).conjTranspose_mul_mul_same _
  · intro hX
    let X : Matrix (Fin s × Fin d) (Fin s × Fin d) ℂ :=
      ∑ k : Fin (d * d), A' k ⊗ₖ (hermBasis d k)ᵀ
    let B : Matrix (Fin s × Fin d) (Fin s × Fin d) ℂ := CFC.sqrt X
    have hB_herm : B.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).isHermitian
    have hBB : Bᴴ * B = X := by rw [hB_herm.eq]; exact CFC.sqrt_mul_sqrt_self X hX.nonneg
    let e : Fin (s * d) ≃ Fin s × Fin d := finProdFinEquiv.symm
    let V' : Fin s × Fin d → Matrix (Fin d) (Fin s) ℂ := fun m ↦ Matrix.of fun a p ↦ B m (p, a)
    refine ⟨s * d, fun m ↦ V' (e m), fun k ↦ ?_⟩
    ext p q
    rw [Matrix.sum_apply]
    have hV_eq : ∑ m : Fin (s * d), ((V' (e m))ᴴ * hermBasis d k * V' (e m)) p q =
        ∑ a : Fin d, ∑ c : Fin d, hermBasis d k a c * X (p, a) (q, c) := by
      rw [Fintype.sum_equiv e _ (fun m ↦ ((V' m)ᴴ * hermBasis d k * V' m) p q) (fun _ ↦ rfl)]
      dsimp only [V']
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      calc (∑ c : Fin d, ∑ m : Fin s × Fin d, ∑ a : Fin d,
              star (B m (p, a)) * hermBasis d k a c * B m (q, c))
          = ∑ c : Fin d, ∑ a : Fin d, ∑ m : Fin s × Fin d,
              hermBasis d k a c * (Bᴴ (p, a) m * B m (q, c)) := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            simp [Matrix.conjTranspose_apply]; ring
        _ = ∑ a : Fin d, ∑ c : Fin d, ∑ m : Fin s × Fin d,
              hermBasis d k a c * (Bᴴ (p, a) m * B m (q, c)) := Finset.sum_comm
        _ = ∑ a : Fin d, ∑ c : Fin d, hermBasis d k a c * X (p, a) (q, c) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            rw [← Finset.mul_sum, ← hBB]; simp [Matrix.mul_apply]
    change A' k p q = ∑ m : Fin (s * d), ((V' (e m))ᴴ * hermBasis d k * V' (e m)) p q
    rw [hV_eq]
    have hX_expand : (∑ a : Fin d, ∑ c : Fin d, hermBasis d k a c * X (p, a) (q, c)) =
        ∑ l : Fin (d * d), A' l p q * (hermBasis d k * hermBasis d l).trace := by
      simp only [X, Matrix.sum_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
        Finset.mul_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hX_expand]
    simp_rw [trace_hermBasis_mul_hermBasis]
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro hk; exact False.elim (hk (Finset.mem_univ _))

/-- Mutual free duality: $(\mathrm{Psd}_d^\Gamma)^\vee = \mathrm{Psd}_d$. -/
theorem freeDual_pptSystem_eq_psdSystem (d : ℕ) : (pptSystem d).freeDual = psdSystem d := by
  rw [← freeDual_psdSystem_eq_pptSystem d, freeDual_freeDual]

/-! ### Case $d = 1$: Uniqueness of Operator Systems over $P_1$ -/

/-- For $d = 1$, $\mathrm{Psd}_1^\Gamma = \mathrm{Psd}_1$. -/
theorem pptSystem_one_eq_psdSystem : pptSystem 1 = psdSystem 1 := by
  refine ext_of_one_le fun s _ ↦ ProperCone.ext fun A ↦ ?_
  rw [mem_pptSystem_cone_iff, mem_psdSystem_cone_iff]
  have htr : (hermBasis 1 0)ᵀ = hermBasis 1 0 := by
    change (hermBasis 1 (finProdFinEquiv (0, 0)))ᵀ = hermBasis 1 (finProdFinEquiv (0, 0))
    exact hermBasis_transpose_diag 1 0
  simp [htr]

/-- For $d = 1$, $\mathrm{Psd}_1$ coincides with $\mathcal{C}(P_1)^{\mathrm{lrg}}$. -/
theorem largestOver_psdCone_one_eq_psdSystem :
    largestOver (psdCone 1) (isRegular_psdCone 1) = psdSystem 1 := by
  refine ext_of_one_le fun s _ ↦ ProperCone.ext fun A ↦ ?_
  rw [mem_largestOver_cone_iff, mem_psdSystem_cone_iff]
  let A₀ : Matrix (Fin s) (Fin s) ℂ :=
    (coordHermMatrixEquiv 1 s A 0 : Matrix (Fin s) (Fin s) ℂ)
  have hA₀_herm : A₀.IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv 1 s A 0).prop
  have hbasis0 : hermBasis 1 0 = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    change hermBasis 1 (finProdFinEquiv (0, 0)) = 1
    rw [hermBasis_diag]; ext a b; fin_cases a; fin_cases b; rfl
  let eqv : Fin s ≃ Fin s × Fin 1 :=
    { toFun := fun p ↦ (p, 0), invFun := Prod.fst
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, q⟩ ↦ by fin_cases q; rfl }
  have hkron : (∑ k : Fin (1 * 1),
      (coordHermMatrixEquiv (1 * 1) s A k : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ
        hermBasis 1 k).submatrix eqv eqv = A₀ := by
    ext p q; simp [eqv, A₀, hbasis0]
  rw [← Matrix.posSemidef_submatrix_equiv eqv, hkron, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h ↦ ⟨hA₀_herm, fun v ↦ ?_⟩, fun ⟨_, h⟩ v ↦ ?_⟩
  · have hv := mem_psdCone_iff.mp (h v)
    have h1 : (∑ k : Fin (1 * 1), (((WithLp.toLp 2 fun i : Fin (1 * 1) ↦
        (star v ⬝ᵥ ((coordHermMatrixEquiv (1 * 1) s A i :
          Matrix (Fin s) (Fin s) ℂ) *ᵥ v)).re) k : ℂ) • hermBasis 1 k)) =
        (((star v ⬝ᵥ (A₀ *ᵥ v)).re : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [hbasis0, A₀]
    rw [h1] at hv
    have hq := (Complex.le_def.mp (hv.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ 1))).1
    have hv_re : 0 ≤ (star v ⬝ᵥ (A₀ *ᵥ v)).re := by
      simpa [dotProduct, Matrix.mulVec] using hq
    have hv_im : (star v ⬝ᵥ (A₀ *ᵥ v)).im = 0 :=
      (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr (hA₀_herm.star_dotProduct_mulVec_comm v v)
    exact Complex.le_def.mpr ⟨hv_re, hv_im.symm⟩
  · rw [mem_psdCone_iff]
    have h1 : (∑ k : Fin (1 * 1), (((WithLp.toLp 2 fun i : Fin (1 * 1) ↦
        (star v ⬝ᵥ ((coordHermMatrixEquiv (1 * 1) s A i :
          Matrix (Fin s) (Fin s) ℂ) *ᵥ v)).re) k : ℂ) • hermBasis 1 k)) =
        (((star v ⬝ᵥ (A₀ *ᵥ v)).re : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [hbasis0, A₀]
    rw [h1]
    have hre : 0 ≤ (star v ⬝ᵥ (A₀ *ᵥ v)).re := by simpa using (Complex.le_def.mp (h v)).1
    exact Matrix.PosSemidef.smul .one (Complex.le_def.mpr ⟨hre, rfl⟩)

/-- For $d = 1$, $\mathrm{Psd}_1$ coincides with $\mathcal{C}(P_1)^{\mathrm{sml}}$. -/
theorem smallestOver_psdCone_one_eq_psdSystem :
    smallestOver (psdCone 1) (isRegular_psdCone 1) = psdSystem 1 := by
  have h1 := freeDual_largestOver (psdCone 1) (isRegular_psdCone 1)
  rw [largestOver_psdCone_one_eq_psdSystem, freeDual_psdSystem_eq_pptSystem,
    pptSystem_one_eq_psdSystem] at h1
  have h2 : smallestOver (ProperCone.innerDual (psdCone 1 : Set _))
      (ProperCone.isRegular_innerDual_iff.mpr (isRegular_psdCone 1)) =
      smallestOver (psdCone 1) (isRegular_psdCone 1) := by
    congr 1; exact (isSelfDual_psdCone 1).innerDual_eq
  exact (h1.trans h2).symm

/-- For $d = 1$, every abstract operator system over $P_1$ is equal to $\mathrm{Psd}_1$. -/
theorem eq_psdSystem_one_of_levelOne_eq (C : OperatorSystemOrder (EuclideanSpace ℂ (Fin (1 * 1))))
    (hC : C.levelOneCone.comap (euclideanSelfAdjointEquiv (1 * 1)).symm.toContinuousLinearMap =
      psdCone 1) :
    C = psdSystem 1 := by
  have hle : C ≤ psdSystem 1 := by
    rw [← largestOver_psdCone_one_eq_psdSystem, le_largestOver_iff, hC]
  have hge : psdSystem 1 ≤ C := by
    rw [← smallestOver_psdCone_one_eq_psdSystem, smallestOver_le_iff, hC]
  exact le_antisymm hle hge

/-! ### Small-Size Rigidity of LMI and FNR Descriptions of $P_d$ -/

/-- Every free spectrahedron over $P_d$ ($d \ge 1$) defined by a linear matrix inequality of size
$r \le 2d - 2$ is contained in $\mathrm{Psd}_d$ or $\mathrm{Psd}_d^\Gamma$. -/
theorem freeSpectrahedron_over_psdCone_le_psd_or_ppt {d : ℕ} (hd : 1 ≤ d)
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d)))}
    (hC : C.levelOneCone.comap (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap =
      psdCone d)
    (hLMI : ∃ (r : ℕ) (_ : r ≤ 2 * d - 2) (M : Fin (d * d) → Matrix (Fin r) (Fin r) ℂ)
      (hM : ∀ k, (M k).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular),
      C = freeSpectrahedron M hM hReg) :
    C ≤ psdSystem d ∨ C ≤ pptSystem d := by
  by_cases hd1 : d = 1
  · subst hd1; exact Or.inl (le_of_eq (eq_psdSystem_one_of_levelOne_eq C hC))
  · have hd2 : 2 ≤ d := by omega
    rcases hLMI with ⟨r, hr, M, hM, hReg, rfl⟩
    have hspec : ProperCone.spectrahedralCone M hM = psdCone d := by
      rw [← levelOne_freeSpectrahedron M hM hReg, hC]
    let uF : Matrix.HermFrobenius (Fin d) :=
      Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one
    have huF : uF ∈ interior (ProperCone.hermPsdCone (Fin d) : Set _) := by
      rw [ProperCone.mem_interior_hermPsdCone_iff]; exact Matrix.PosDef.one
    let u : EuclideanSpace ℝ (Fin (d * d)) := (hermBasisEquiv d).symm uF
    have hu : u ∈ interior (ProperCone.spectrahedralCone M hM : Set _) := by
      rw [hspec]
      let e := (hermBasisEquiv d).symm.toHomeomorph
      have hpre : (psdCone d : Set _) = e.symm ⁻¹' (ProperCone.hermPsdCone (Fin d) : Set _) := by
        ext a; simp only [Set.mem_preimage, SetLike.mem_coe, mem_psdCone_iff_hermBasisEquiv]; rfl
      rw [hpre, ← e.symm.preimage_interior, Set.mem_preimage]
      simpa [e, u] using huF
    obtain ⟨r', M', C₁, _, hM'_herm, hM'_unital, hM'_eq, _, hspec_eq, hfree_eq, _⟩ :=
      Matrix.exists_unital_reduction_of_mem_interior_spectrahedralCone hM hu
    have hr' : r' ≤ r := by
      let P₀ : Matrix (Fin r) (Fin r) ℂ := ∑ k : Fin (d * d), (u k : ℂ) • M k
      have hleft_inv : (C₁ᴴ * P₀) * C₁ = 1 := by
        rw [← hM'_unital]
        dsimp only [P₀]
        rw [Matrix.rect_mul_sum, Matrix.rect_sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← hM'_eq k]
      have hinj : Function.Injective (Matrix.mulVec C₁) := fun x y hxy ↦ by
        have h := congrArg (Matrix.mulVec (C₁ᴴ * P₀)) hxy
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hleft_inv,
          Matrix.one_mulVec, Matrix.one_mulVec] at h
      have hfin := LinearMap.finrank_le_finrank_of_injective (f := Matrix.mulVecLin C₁) hinj
      simpa using hfin
    let ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ :=
      { toFun := fun A ↦ ∑ k : Fin (d * d), (hermBasis d k * A).trace • M' k
        map_add' := fun A B ↦ by
          simp_rw [Matrix.mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by
          simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
          rfl }
    have hψ_basis (k : Fin (d * d)) : ψ (hermBasis d k) = M' k := by
      change ∑ l : Fin (d * d), (hermBasis d l * hermBasis d k).trace • M' l = M' k
      simp_rw [trace_hermBasis_mul_hermBasis]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [hl]
      · intro hk; exact False.elim (hk (Finset.mem_univ _))
    have hψ_iso : Matrix.IsHermitianOrderIso ψ := by
      refine ⟨?_, fun A ↦ ?_, fun A hA ↦ ?_⟩
      · change ∑ k : Fin (d * d), (hermBasis d k * 1).trace • M' k = 1
        rw [← hM'_unital]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hu_k : (u.ofLp k : ℂ) = (hermBasis d k * 1).trace := by
          simp only [u, hermBasisEquiv_symm_apply, uF,
            Matrix.HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_one]
          simpa [Matrix.mul_one] using
            re_trace_hermBasis_mul_of_isHermitian (Matrix.isHermitian_one (n := Fin d)) k
        rw [hu_k]
      · change ∑ k : Fin (d * d), (hermBasis d k * Aᴴ).trace • M' k =
            (∑ k : Fin (d * d), (hermBasis d k * A).trace • M' k)ᴴ
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.conjTranspose_smul, (hM'_herm k).eq]
        congr 1
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          (isHermitian_hermBasis d k).eq, Matrix.trace_mul_comm]
      · let a : EuclideanSpace ℝ (Fin (d * d)) :=
          (hermBasisEquiv d).symm (Matrix.HermFrobenius.ofIsHermitian A hA)
        have ha_eq (k : Fin (d * d)) : (a.ofLp k : ℂ) = (hermBasis d k * A).trace := by
          simp only [a, hermBasisEquiv_symm_apply, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
          exact re_trace_hermBasis_mul_of_isHermitian hA k
        have hA_eq : A = ∑ k : Fin (d * d), (a.ofLp k : ℂ) • hermBasis d k := by
          conv_lhs => rw [eq_sum_trace_hermBasis_mul A]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [ha_eq k]
        have hψA_eq : ψ A = ∑ k : Fin (d * d), (a.ofLp k : ℂ) • M' k := by
          change ∑ k : Fin (d * d), (hermBasis d k * A).trace • M' k = _
          exact Finset.sum_congr rfl fun k _ ↦ by rw [ha_eq k]
        have ha_iff : a ∈ ProperCone.spectrahedralCone M' hM'_herm ↔
            a ∈ ProperCone.spectrahedralCone M hM := by
          rw [← SetLike.mem_coe, ← SetLike.mem_coe, ProperCone.coe_spectrahedralCone,
            ProperCone.coe_spectrahedralCone, hspec_eq]
        rw [hψA_eq, ← ProperCone.mem_spectrahedralCone_iff (M := M') (hM := hM'_herm), ha_iff,
          hspec, mem_psdCone_iff, ← hA_eq]
    have hfree_eq' : freeSpectrahedron M hM hReg = freeSpectrahedronOfMap ψ hψ_iso := by
      refine ext_of_one_le fun s _ ↦ ProperCone.ext fun A ↦ ?_
      rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedronOfMap_cone_iff, ← hfree_eq s,
        Matrix.mem_freeSpectrahedralSet_iff]
      simp_rw [hψ_basis]
    have hψ_easy := hψ_iso.isEasyMatrixIsometry_of_le_two_mul_sub_two hd2 (hr'.trans hr)
    obtain ⟨V, hV | hV⟩ := (hψ_iso.isEasyMatrixIsometry_iff_exists_compression).mp hψ_easy
    · left; rw [hfree_eq', freeSpectrahedronOfMap_def, psdSystem_def,
        freeSpectrahedron_le_iff_exists_kraus]
      exact ⟨1, fun _ ↦ V, fun k ↦ by simpa using hV (hermBasis d k)⟩
    · right; rw [hfree_eq', freeSpectrahedronOfMap_def, pptSystem_def,
        freeSpectrahedron_le_iff_exists_kraus]
      exact ⟨1, fun _ ↦ V, fun k ↦ by simpa using hV (hermBasis d k)⟩

/-- Coordinate free numerical range version: for $d \ge 1$, every free numerical range over $P_d$
generated at level $r \le 2d - 2$ contains $\mathrm{Psd}_d$ or $\mathrm{Psd}_d^\Gamma$. -/
theorem psd_or_ppt_le_freeNumericalRange_over_psdCone {d : ℕ} (hd : 1 ≤ d)
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d)))}
    (hC : C.levelOneCone.comap (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap =
      psdCone d)
    (hFNR : ∃ (r : ℕ) (_ : r ≤ 2 * d - 2) (M : Fin (d * d) → Matrix (Fin r) (Fin r) ℂ)
      (hM : ∀ k, (M k).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular),
      C = freeNumericalRange M hM hReg) :
    psdSystem d ≤ C ∨ pptSystem d ≤ C := by
  rcases hFNR with ⟨r, hr, M, hM, hReg, rfl⟩
  have hCdual : (freeNumericalRange M hM hReg).freeDual.levelOneCone.comap
      (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap = psdCone d := by
    rw [levelOne_freeDual, hC, (isSelfDual_psdCone d).innerDual_eq]
  have hdual_le : (freeNumericalRange M hM hReg).freeDual ≤ psdSystem d ∨
      (freeNumericalRange M hM hReg).freeDual ≤ pptSystem d :=
    freeSpectrahedron_over_psdCone_le_psd_or_ppt hd hCdual
      ⟨r, hr, M, hM, hReg, freeDual_freeNumericalRange M hM hReg⟩
  rcases hdual_le with h1 | h2
  · right
    rw [← freeDual_psdSystem_eq_pptSystem, ← freeDual_freeDual (freeNumericalRange M hM hReg),
      freeDual_le_freeDual_iff]
    exact h1
  · left
    rw [← freeDual_pptSystem_eq_psdSystem, ← freeDual_freeDual (freeNumericalRange M hM hReg),
      freeDual_le_freeDual_iff]
    exact h2

/-- Explicit level $2d - 2$ ($d \ge 2$) coordinate free numerical range specialization over
$P_d$. -/
theorem psd_or_ppt_le_freeNumericalRange_two_mul_sub_two {d : ℕ} (hd : 2 ≤ d)
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d)))}
    (hC : C.levelOneCone.comap (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap =
      psdCone d)
    (hFNR : ∃ (M : Fin (d * d) → Matrix (Fin (2 * d - 2)) (Fin (2 * d - 2)) ℂ)
      (hM : ∀ k, (M k).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular),
      C = freeNumericalRange M hM hReg) :
    psdSystem d ≤ C ∨ pptSystem d ≤ C := by
  rcases hFNR with ⟨M, hM, hReg, rfl⟩
  exact psd_or_ppt_le_freeNumericalRange_over_psdCone (by omega) hC
    ⟨2 * d - 2, le_rfl, M, hM, hReg, rfl⟩

private lemma eq_top_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} (h0 : (0 : E) ∈ interior (K : Set E)) : K = ⊤ := by
  ext x
  simp only [ClosedSubmodule.mem_top, iff_true]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  by_cases hx : x = 0
  · subst hx; exact K.zero_mem
  · have hpos : 0 < 2 * ‖x‖ / ε := div_pos (by positivity) hε
    let y : E := (ε / (2 * ‖x‖)) • x
    have hy : y ∈ K := hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hlt : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp [norm_ne_zero_iff.mpr hx]
      rw [hlt]
      exact half_lt_self hε)
    have hxy : x = (2 * ‖x‖ / ε) • y := by
      dsimp [y]; rw [smul_smul]
      field_simp [hε.ne', norm_ne_zero_iff.mpr hx]
      simp
    rw [hxy]; exact K.smul_mem hy hpos.le

private lemma innerDual_levelOne_le_spectrahedralCone_of_mem {n r : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin n))}
    {G : selfAdjoint (Matrix (Fin r) (Fin r) (EuclideanSpace ℂ (Fin n)))}
    (hGC : G ∈ C.cone r)
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    (hK₁_eq : K₁ = C.levelOneCone.comap (euclideanSelfAdjointEquiv n).symm.toContinuousLinearMap)
    (hK₁_reg : K₁.IsRegular)
    (M : Fin n → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ k, (M k).IsHermitian)
    (hM_eq : ∀ k, M k = (coordHermMatrixEquiv n r G k : Matrix (Fin r) (Fin r) ℂ)) :
    ProperCone.innerDual (K₁ : Set _) ≤ ProperCone.spectrahedralCone M hM := by
  intro c hc
  rw [ProperCone.mem_spectrahedralCone_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (∑ k : Fin n, (c.ofLp k : ℂ) • M k).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.conjTranspose_smul, (hM k).eq]; simp
  refine ⟨hherm, fun v ↦ ?_⟩
  have hC_lrg : C ≤ largestOver K₁ hK₁_reg := (le_largestOver_iff K₁ hK₁_reg C).mpr hK₁_eq.symm.le
  let qv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ (star v ⬝ᵥ (M k *ᵥ v)).re
  have hqv : qv ∈ K₁ := by
    have hv := (mem_largestOver_cone_iff.mp (hC_lrg r hGC)) v
    convert hv using 2; ext k; simp [hM_eq k]
  have hc_nonneg : 0 ≤ inner ℝ c qv := by
    rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp hc hqv
  have hsum_eq : star v ⬝ᵥ ((∑ k : Fin n, (c.ofLp k : ℂ) • M k) *ᵥ v) =
      ((inner ℝ c qv : ℝ) : ℂ) := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
      Complex.ofReal_mul, qv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have him : (star v ⬝ᵥ (M k *ᵥ v)).im = 0 :=
      (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr ((hM k).star_dotProduct_mulVec_comm v v)
    have hre : ((star v ⬝ᵥ (M k *ᵥ v)).re : ℂ) = star v ⬝ᵥ (M k *ᵥ v) :=
      Complex.ext rfl him.symm
    rw [hre, mul_comm]
  rw [hsum_eq]
  exact Complex.le_def.mpr ⟨hc_nonneg, rfl⟩

private lemma not_zero_generator_of_pos_dim {n r : ℕ} (hn_pos : 0 < n)
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin n))}
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    (hK₁_eq : K₁ = C.levelOneCone.comap (euclideanSelfAdjointEquiv n).symm.toContinuousLinearMap)
    (hK₁_reg : K₁.IsRegular)
    (hgen0 : ∀ D : OperatorSystemOrder (EuclideanSpace ℂ (Fin n)), (0 : _) ∈ D.cone r → C ≤ D) :
    False := by
  obtain ⟨x₀, hx₀⟩ := hK₁_reg.isSolid
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0; subst h0
    let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, 0,
      fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⟨0, hn_pos⟩) h⟩⟩
    exact ProperCone.not_isSalient_top (eq_top_of_zero_mem_interior hx₀ ▸ hK₁_reg.isSalient)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x₀.ofLp i₀ ≠ 0 := by
    by_contra! hall; exact hx₀_ne ((WithLp.ext_iff 2).mpr (funext hall))
  let σ : ℝ := if 0 < x₀.ofLp i₀ then -1 else 1
  let N : Fin n → Matrix (Fin n) (Fin n) ℂ :=
    fun k ↦ Matrix.single k k ((if k = i₀ then σ else 1 : ℝ) : ℂ)
  have hN : ∀ k, (N k).IsHermitian := fun k ↦ by
    ext a b
    simp only [N, Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
    split_ifs <;> simp [Complex.conj_ofReal]
  have hN_psd_iff (a : EuclideanSpace ℝ (Fin n)) :
      a ∈ ProperCone.spectrahedralCone N hN ↔
        ∀ k : Fin n, 0 ≤ if k = i₀ then σ * a.ofLp k else a.ofLp k := by
    rw [ProperCone.mem_spectrahedralCone_iff]
    have hdiag : (∑ j : Fin n, (a.ofLp j : ℂ) • N j) =
        Matrix.diagonal fun k ↦ ((if k = i₀ then σ * a.ofLp k else a.ofLp k : ℝ) : ℂ) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        rw [Matrix.sum_apply, Matrix.diagonal_apply_eq, Finset.sum_eq_single p]
        · by_cases hp : p = i₀ <;> simp [N, hp, mul_comm]
        · intro j _ hj; simp [N, hj]
        · intro hp; exact False.elim (hp (Finset.mem_univ _))
      · rw [Matrix.diagonal_apply_ne _ hpq, Matrix.sum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp only [N, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
        by_cases h1 : j = p ∧ j = q
        · exact absurd (h1.1.symm.trans h1.2) hpq
        · simp [h1]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    refine forall_congr' fun k ↦ ?_; rw [Complex.le_def]; simp
  have hN_reg : (ProperCone.spectrahedralCone N hN).IsRegular := by
    refine ⟨fun a ha hna ↦ ?_, ?_⟩
    · rw [hN_psd_iff] at ha hna
      apply (WithLp.ext_iff 2).mpr; ext k
      have h1 := ha k; have h2 := hna k
      by_cases hk : k = i₀
      · simp only [hk, ↓reduceIte, Pi.neg_apply, WithLp.ofLp_neg] at h1 h2
        have hσ_sq : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
        have hmul0 : σ * a.ofLp i₀ = 0 := by linarith
        simpa [hk, ← mul_assoc, hσ_sq] using congrArg (σ * ·) hmul0
      · simp only [hk, ↓reduceIte, Pi.neg_apply, WithLp.ofLp_neg] at h1 h2
        change a.ofLp k = 0; linarith
    · let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k ↦ if k = i₀ then σ else 1
      have hy_open : ∀ a ∈ Metric.ball y (1 / 2), a ∈ ProperCone.spectrahedralCone N hN :=
          fun a ha ↦ by
        rw [hN_psd_iff]; intro k
        rw [Metric.mem_ball, dist_eq_norm] at ha
        have hk_lt : |a.ofLp k - y.ofLp k| < 1 / 2 := by
          have hk_le := PiLp.norm_apply_le (a - y) k
          simp only [PiLp.sub_apply] at hk_le
          exact hk_le.trans_lt ha
        by_cases hk : k = i₀
        · have hyk : y.ofLp k = σ := by simp [y, hk]
          have hσ1 : σ * y.ofLp k = 1 := by rw [hyk]; dsimp [σ]; split_ifs <;> norm_num
          have hσ_abs : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
          have hdiff : |σ * a.ofLp k - 1| < 1 / 2 := by
            rw [show σ * a.ofLp k - 1 = σ * (a.ofLp k - y.ofLp k) by rw [mul_sub, hσ1],
              abs_mul, hσ_abs, one_mul]
            exact hk_lt
          rw [hk] at hdiff
          simp only [hk, ↓reduceIte]; linarith [(abs_lt.mp hdiff).1]
        · have hyk : y.ofLp k = 1 := by simp [y, hk]
          rw [hyk] at hk_lt
          simp only [hk, ↓reduceIte]; linarith [(abs_lt.mp hk_lt).1]
      exact ⟨y, mem_interior.mpr ⟨Metric.ball y (1 / 2), hy_open, Metric.isOpen_ball,
        Metric.mem_ball_self (by norm_num)⟩⟩
  let D := freeSpectrahedron N hN hN_reg
  have hCD : C ≤ D := hgen0 D (D.cone r).zero_mem
  have hx_D : x₀ ∈ ProperCone.spectrahedralCone N hN := by
    have h1 : K₁ ≤ D.levelOneCone.comap
        (euclideanSelfAdjointEquiv n).symm.toContinuousLinearMap := by
      rw [hK₁_eq]; exact fun a ha ↦ hCD 1 ha
    rw [levelOne_freeSpectrahedron] at h1
    exact h1 (interior_subset hx₀)
  have hx_neg := (hN_psd_iff x₀).mp hx_D i₀
  simp only [↓reduceIte] at hx_neg; dsimp [σ] at hx_neg
  split_ifs at hx_neg with hpos
  · linarith
  · have hlt : x₀.ofLp i₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hi₀
    linarith

private lemma sum_kronecker_diagonal_dotProduct {n r : ℕ}
    (M : Fin n → Matrix (Fin r) (Fin r) ℂ) (w : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (N : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (hN : ∀ k j₁ j₂, N k j₁ j₂ = if j₁ = j₂ then ((w j₁).ofLp k : ℂ) else 0)
    (v : Fin r × Fin (n + 2) → ℂ) :
    star v ⬝ᵥ ((∑ k : Fin n, M k ⊗ₖ N k) *ᵥ v) =
      ∑ j : Fin (n + 2),
        star (fun p ↦ v (p, j)) ⬝ᵥ
          ((∑ k : Fin n, ((w j).ofLp k : ℂ) • M k) *ᵥ fun p ↦ v (p, j)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦
    Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp only [hN, ↓reduceIte]; ring
  · intro j' _ hj'; simp [hN, hj'.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ _))

private lemma spectrahedralCone_salient_of_indep_null_combination {n r : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin n))}
    {G : selfAdjoint (Matrix (Fin r) (Fin r) (EuclideanSpace ℂ (Fin n)))}
    (hgen : ∀ D : OperatorSystemOrder (EuclideanSpace ℂ (Fin n)), G ∈ D.cone r → C ≤ D)
    (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n)))
    (hK₁_eq : K₁ = C.levelOneCone.comap (euclideanSelfAdjointEquiv n).symm.toContinuousLinearMap)
    (hK₁_reg : K₁.IsRegular)
    (M : Fin n → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ k, (M k).IsHermitian)
    (hM_eq : ∀ k, M k = (coordHermMatrixEquiv n r G k : Matrix (Fin r) (Fin r) ℂ))
    (hdual_le : ProperCone.innerDual (K₁ : Set _) ≤ ProperCone.spectrahedralCone M hM)
    {c₁ : EuclideanSpace ℝ (Fin n)}
    (hc₁_int : c₁ ∈ interior ((ProperCone.innerDual (K₁ : Set _) :
      ProperCone ℝ (EuclideanSpace ℝ (Fin n))) : Set _))
    (hc₁_ne : c₁ ≠ 0) {b : EuclideanSpace ℝ (Fin n)} (hb0 : b ≠ 0)
    (hsum_b : ∑ k : Fin n, (b.ofLp k : ℂ) • M k = 0)
    (hdep : ¬ ∃ α : ℝ, b = α • c₁) :
    False := by
  obtain ⟨x, hxK₁, hbx⟩ : ∃ x ∈ K₁, inner ℝ b x ≠ 0 := by
    by_contra! hall
    have hsp : ∀ y ∈ Submodule.span ℝ (K₁ : Set (EuclideanSpace ℝ (Fin n))),
        inner ℝ b y = 0 := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem z hz => exact hall z hz
      | zero => exact inner_zero_right b
      | add _ _ _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
      | smul _ _ _ h1 => rw [real_inner_smul_right, h1, mul_zero]
    exact hb0 (inner_self_eq_zero.mp (hsp b (hK₁_reg.isSolid.span_eq_top.symm ▸ Submodule.mem_top)))
  let b' : EuclideanSpace ℝ (Fin n) := if 0 < inner ℝ b x then -b else b
  have hbx_neg : inner ℝ b' x < 0 := by
    dsimp [b']; split_ifs with h
    · rw [inner_neg_left]; linarith
    · exact lt_of_le_of_ne (not_lt.mp h) hbx
  have hsum_b' : ∑ k : Fin n, (b'.ofLp k : ℂ) • M k = 0 := by
    by_cases h : 0 < inner ℝ b x
    · simp only [b', h, ↓reduceIte, WithLp.ofLp_neg, Pi.neg_apply, Complex.ofReal_neg, neg_smul,
        Finset.sum_neg_distrib, hsum_b, neg_zero]
    · simp only [b', h, ↓reduceIte, hsum_b]
  have hb'_indep : ∀ α : ℝ, b' ≠ α • c₁ := fun α hα ↦ by
    dsimp [b'] at hα; split_ifs at hα
    · exact hdep ⟨-α, by rw [← neg_neg b, hα, neg_smul]⟩
    · exact hdep ⟨α, hα⟩
  let z : EuclideanSpace ℝ (Fin n) := b' - (inner ℝ c₁ b' / ‖c₁‖ ^ 2) • c₁
  have hz_ne : z ≠ 0 := fun hz0 ↦ hb'_indep _ (sub_eq_zero.mp hz0)
  have hcz : inner ℝ c₁ z = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hc₁_ne)]; ring
  have hbz : inner ℝ b' z = ‖z‖ ^ 2 := by
    conv_lhs => rw [show b' = z + (inner ℝ c₁ b' / ‖c₁‖ ^ 2) • c₁ by simp [z]]
    rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left, hcz, mul_zero, add_zero]
  have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  let R : ℝ := (|inner ℝ b' c₁| + 1) / ‖z‖ ^ 2
  let y₀ : EuclideanSpace ℝ (Fin n) := c₁ + R • z
  have hcy₀ : inner ℝ c₁ y₀ = ‖c₁‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, hcz, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  have hby₀ : 1 ≤ inner ℝ b' y₀ := by
    rw [inner_add_right, real_inner_smul_right, hbz,
      show R * ‖z‖ ^ 2 = |inner ℝ b' c₁| + 1 by dsimp [R]; field_simp [hz_pos.ne']]
    linarith [neg_le_abs (inner ℝ b' c₁)]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc₁_int)
  have hc1_pos : 0 < ‖c₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc₁_ne)
  let δ : ℝ := min (ε / 2) (‖c₁‖ ^ 2 / (2 * (‖y₀‖ + 1)))
  have hδ : 0 < δ := lt_min (half_pos hε) (div_pos hc1_pos (by positivity))
  let eVec : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ c₁ + δ • EuclideanSpace.single j 1
  have heVec_dual : ∀ j : Fin n, eVec j ∈ ProperCone.innerDual (K₁ : Set _) := fun j ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, show eVec j - c₁ = δ • EuclideanSpace.single j 1 by
      simp [eVec], norm_smul, Real.norm_of_nonneg hδ.le, PiLp.norm_single, norm_one, mul_one]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have heVec_y₀ : ∀ j : Fin n, 0 < inner ℝ (eVec j) y₀ := fun j ↦ by
    rw [inner_add_left, real_inner_smul_left, hcy₀]
    have hcs : |inner ℝ (EuclideanSpace.single j (1 : ℝ)) y₀| ≤ ‖y₀‖ := by
      simpa [PiLp.norm_single] using abs_real_inner_le_norm (EuclideanSpace.single j (1 : ℝ)) y₀
    have hδy : δ * ‖y₀‖ < ‖c₁‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans_lt
        (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg y₀])
    nlinarith [(abs_le.mp hcs).1]
  let t : ℝ := (|inner ℝ c₁ x| + 1) / (-inner ℝ b' x)
  have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hbx_neg)
  have htx : inner ℝ (c₁ + t • b') x ≤ -1 := by
    rw [inner_add_left, real_inner_smul_left,
      show t * inner ℝ b' x = -(|inner ℝ c₁ x| + 1) by dsimp [t]; field_simp [hbx_neg.ne]]
    linarith [le_abs_self (inner ℝ c₁ x)]
  have hty₀ : 0 < inner ℝ (c₁ + t • b') y₀ := by
    rw [inner_add_left, real_inner_smul_left, hcy₀]; nlinarith [hby₀, ht, hc1_pos]
  let w : Fin (n + 2) → EuclideanSpace ℝ (Fin n) := fun j ↦
    if hj : j.1 < n then eVec ⟨j.1, hj⟩ else if j.1 = n then c₁ else c₁ + t • b'
  let N : Fin n → Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    fun k ↦ Matrix.diagonal fun j ↦ ((w j).ofLp k : ℂ)
  have hN : ∀ k, (N k).IsHermitian := fun k ↦ by
    ext p q; by_cases hpq : p = q
    · subst hpq; simp [N, Matrix.conjTranspose_apply]
    · simp [N, Matrix.conjTranspose_apply, hpq, Ne.symm hpq]
  have hN_iff (a : EuclideanSpace ℝ (Fin n)) :
      a ∈ ProperCone.spectrahedralCone N hN ↔ ∀ j : Fin (n + 2), 0 ≤ inner ℝ (w j) a := by
    rw [ProperCone.mem_spectrahedralCone_iff]
    have hdiag : (∑ k : Fin n, (a.ofLp k : ℂ) • N k) =
        Matrix.diagonal fun j : Fin (n + 2) ↦ ((inner ℝ (w j) a : ℝ) : ℂ) := by
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp only [N, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
          Complex.ofReal_mul]
      · rw [Matrix.diagonal_apply_ne _ hpq, Matrix.sum_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by simp [N, Matrix.diagonal_apply_ne _ hpq]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    refine forall_congr' fun j ↦ ?_; rw [Complex.le_def]; simp
  have hN_reg : (ProperCone.spectrahedralCone N hN).IsRegular := by
    refine ⟨fun a ha hna ↦ ?_, ?_⟩
    · rw [hN_iff] at ha hna
      have hzero (j : Fin (n + 2)) : inner ℝ (w j) a = 0 := by
        have h1 := ha j; have h2 := hna j; rw [inner_neg_right] at h2; linarith
      apply (WithLp.ext_iff 2).mpr; ext j
      have hsub : inner ℝ (eVec j - c₁) a = 0 := by
        rw [inner_sub_left, show eVec j = w ⟨j.1, by omega⟩ by simp [w, j.2],
          show c₁ = w ⟨n, by omega⟩ by simp [w], hzero ⟨j.1, by omega⟩, hzero ⟨n, by omega⟩,
          sub_zero]
      rw [show eVec j - c₁ = δ • EuclideanSpace.single j 1 by simp [eVec],
        real_inner_smul_left, PiLp.inner_apply] at hsub
      have hj_sum : (∑ i : Fin n, inner ℝ ((EuclideanSpace.single j (1 : ℝ)).ofLp i) (a.ofLp i)) =
          a.ofLp j := by
        simp only [PiLp.ofLp_single, RCLike.inner_apply, conj_trivial]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      change δ * _ = 0 at hsub; rw [hj_sum] at hsub
      exact (mul_eq_zero.mp hsub).resolve_left hδ.ne'
    · have hy_pos : ∀ j : Fin (n + 2), 0 < inner ℝ (w j) y₀ := fun j ↦ by
        dsimp [w]; split_ifs with h1 h2
        · exact heVec_y₀ ⟨j.1, h1⟩
        · exact hcy₀ ▸ hc1_pos
        · exact hty₀
      let m₀ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin (n + 2) ↦ inner ℝ (w j) y₀
      have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hy_pos j
      let Mnorm := Finset.univ.sup' Finset.univ_nonempty fun j : Fin (n + 2) ↦ ‖w j‖ + 1
      have hMnorm : 0 < Mnorm := lt_of_lt_of_le (by positivity)
        (Finset.le_sup' (f := fun j : Fin (n + 2) ↦ ‖w j‖ + 1) (Finset.mem_univ 0))
      refine ⟨y₀, mem_interior.mpr ⟨Metric.ball y₀ (m₀ / Mnorm), fun a ha ↦ ?_,
        Metric.isOpen_ball, Metric.mem_ball_self (div_pos hm₀ hMnorm)⟩⟩
      rw [SetLike.mem_coe, hN_iff]; intro j
      rw [Metric.mem_ball, dist_eq_norm] at ha
      have hcs : |inner ℝ (w j) (a - y₀)| ≤ ‖w j‖ * ‖a - y₀‖ := abs_real_inner_le_norm _ _
      have hlt : ‖w j‖ * ‖a - y₀‖ < m₀ := by
        have h1 : ‖w j‖ < Mnorm := lt_of_lt_of_le (lt_add_one _)
          (Finset.le_sup' (f := fun j' : Fin (n + 2) ↦ ‖w j'‖ + 1) (Finset.mem_univ j))
        calc ‖w j‖ * ‖a - y₀‖ ≤ Mnorm * ‖a - y₀‖ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
          _ < Mnorm * (m₀ / Mnorm) := mul_lt_mul_of_pos_left ha hMnorm
          _ = m₀ := mul_div_cancel₀ _ hMnorm.ne'
      have hm_le : m₀ ≤ inner ℝ (w j) y₀ :=
        Finset.inf'_le (f := fun j' : Fin (n + 2) ↦ inner ℝ (w j') y₀) (Finset.mem_univ j)
      rw [inner_sub_right] at hcs; linarith [(abs_le.mp hcs).1, hm_le, hlt]
  let D := freeSpectrahedron N hN hN_reg
  have hGD : G ∈ D.cone r := by
    rw [mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff]
    have hKmat : (∑ k : Fin n,
        (coordHermMatrixEquiv n r G k : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ N k) =
        ∑ k : Fin n, M k ⊗ₖ N k := Finset.sum_congr rfl fun k _ ↦ by rw [hM_eq k]
    rw [hKmat, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        ext ⟨p₁, j₁⟩ ⟨p₂, j₂⟩
        simp only [Matrix.conjTranspose_apply, Matrix.kronecker_apply, star_mul]
        rw [show star (M k p₂ p₁) = M k p₁ p₂ from congrFun (congrFun (hM k) p₁) p₂,
          show star (N k j₂ j₁) = N k j₁ j₂ from congrFun (congrFun (hN k) j₁) j₂, mul_comm]
    · rw [sum_kronecker_diagonal_dotProduct M w N (fun _ _ _ ↦ rfl) v]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      have hj_psd : (∑ k : Fin n, ((w j).ofLp k : ℂ) • M k).PosSemidef := by
        by_cases h1 : j.1 < n
        · rw [show w j = eVec ⟨j.1, h1⟩ by simp [w, h1]]
          exact ProperCone.mem_spectrahedralCone_iff.mp (hdual_le (heVec_dual ⟨j.1, h1⟩))
        · by_cases h2 : j.1 = n
          · rw [show w j = c₁ by simp [w, h2]]
            exact ProperCone.mem_spectrahedralCone_iff.mp (hdual_le (interior_subset hc₁_int))
          · rw [show w j = c₁ + t • b' by simp [w, h1, h2]]
            have hexp : (∑ k : Fin n, ((c₁ + t • b').ofLp k : ℂ) • M k) =
                (∑ k : Fin n, (c₁.ofLp k : ℂ) • M k) +
                  (t : ℂ) • (∑ k : Fin n, (b'.ofLp k : ℂ) • M k) := by
              simp_rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
                smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul, add_smul,
                Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
            rw [hexp, hsum_b', smul_zero, add_zero]
            exact ProperCone.mem_spectrahedralCone_iff.mp (hdual_le (interior_subset hc₁_int))
      exact hj_psd.dotProduct_mulVec_nonneg _
  have hx_D : x ∈ ProperCone.spectrahedralCone N hN := by
    have h1 : K₁ ≤ D.levelOneCone.comap
        (euclideanSelfAdjointEquiv n).symm.toContinuousLinearMap := by
      rw [hK₁_eq]; exact fun a ha ↦ hgen D hGD 1 ha
    rw [levelOne_freeSpectrahedron] at h1; exact h1 hxK₁
  have hx_pos := (hN_iff x).mp hx_D ⟨n + 1, by omega⟩
  rw [show w ⟨n + 1, by omega⟩ = c₁ + t • b' by
    simp [w, show ¬(n + 1 < n) by omega]] at hx_pos
  linarith

/-- Any abstract operator system on $\mathbb{C}^n$ generated by a single element `G ∈ C.cone r`
coincides with `freeNumericalRange M hM hReg` for the coordinate matrix tuple of `G`. -/
theorem exists_eq_freeNumericalRange_of_single_generator {n r : ℕ}
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin n))}
    {G : selfAdjoint (Matrix (Fin r) (Fin r) (EuclideanSpace ℂ (Fin n)))}
    (hGC : G ∈ C.cone r) (hgen : ∀ D : OperatorSystemOrder (EuclideanSpace ℂ (Fin n)),
      G ∈ D.cone r → C ≤ D) :
    ∃ (M : Fin n → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ k, (M k).IsHermitian)
      (hReg : (ProperCone.spectrahedralCone M hM).IsRegular),
      C = freeNumericalRange M hM hReg := by
  let M : Fin n → Matrix (Fin r) (Fin r) ℂ :=
    fun k ↦ (coordHermMatrixEquiv n r G k : Matrix (Fin r) (Fin r) ℂ)
  have hM : ∀ k, (M k).IsHermitian :=
    fun k ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv n r G k).prop
  have hG_canon : G = canonicalTupleGen M hM := by
    apply (coordHermMatrixEquiv n r).injective; ext k : 1; apply Subtype.ext
    exact (coordHermMatrixEquiv_canonicalTupleGen M hM k).symm
  let K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n)) :=
    C.levelOneCone.comap (euclideanSelfAdjointEquiv n).symm.toContinuousLinearMap
  have hK₁_reg : K₁.IsRegular := by
    refine ⟨C.isRegular_levelOneCone.isSalient.comap_of_injective
      (euclideanSelfAdjointEquiv n).symm.injective, ?_⟩
    obtain ⟨u, hu⟩ := C.isRegular_levelOneCone.isSolid
    let e := (euclideanSelfAdjointEquiv n).symm.toHomeomorph
    refine ⟨euclideanSelfAdjointEquiv n u, ?_⟩
    have hpre : (K₁ : Set _) = e ⁻¹' (C.levelOneCone : Set _) := rfl
    rw [hpre, ← e.preimage_interior, Set.mem_preimage]
    simpa [e] using hu
  have hdual_le :=
    innerDual_levelOne_le_spectrahedralCone_of_mem hGC K₁ rfl hK₁_reg M hM fun _ ↦ rfl
  have hReg : (ProperCone.spectrahedralCone M hM).IsRegular := by
    refine ⟨?_, (ProperCone.isRegular_innerDual_iff.mpr hK₁_reg).isSolid.mono hdual_le⟩
    intro b hb hnb
    by_contra hb0
    have hn_pos : 0 < n := by
      by_contra hn0; have hn : n = 0 := by omega
      subst hn; exact hb0 (Subsingleton.elim b 0)
    have hsum_b : ∑ k : Fin n, (b.ofLp k : ℂ) • M k = 0 := by
      have h1 := ProperCone.mem_spectrahedralCone_iff.mp hb
      have h2 : (-(∑ k : Fin n, (b.ofLp k : ℂ) • M k)).PosSemidef := by
        convert ProperCone.mem_spectrahedralCone_iff.mp hnb using 1
        simp [neg_smul, Finset.sum_neg_distrib]
      exact le_antisymm (by simpa [Matrix.le_iff] using h2) h1.nonneg
    obtain ⟨c₁, hc₁_int⟩ := (ProperCone.isRegular_innerDual_iff.mpr hK₁_reg).isSolid
    have hc₁_ne : c₁ ≠ 0 := by
      intro h0; subst h0
      let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, 0,
        fun h ↦ by simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⟨0, hn_pos⟩) h⟩⟩
      exact ProperCone.not_isSalient_top (eq_top_of_zero_mem_interior hc₁_int ▸
        (ProperCone.isRegular_innerDual_iff.mpr hK₁_reg).isSalient)
    by_cases hdep : ∃ α : ℝ, b = α • c₁
    · rcases hdep with ⟨α, rfl⟩
      have hα0 : α ≠ 0 := fun h0 ↦ hb0 (by simp [h0])
      have hsum_c₁ : ∑ k : Fin n, (c₁.ofLp k : ℂ) • M k = 0 := by
        have hsc : ((α : ℂ)) • ∑ k : Fin n, (c₁.ofLp k : ℂ) • M k = 0 := by
          rw [Finset.smul_sum]
          convert hsum_b using 2 with k _
          rw [smul_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        exact (smul_eq_zero.mp hsc).resolve_left (Complex.ofReal_ne_zero.mpr hα0)
      have hM0 : ∀ k, M k = 0 := fun k ↦ by
        refine eq_zero_of_forall_hermitian_quad_re_zero (hM k) fun v ↦ ?_
        let qv : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (star v ⬝ᵥ (M j *ᵥ v)).re
        have hC_lrg : C ≤ largestOver K₁ hK₁_reg := (le_largestOver_iff K₁ hK₁_reg C).mpr rfl.le
        have hqv : qv ∈ K₁ := by
          have hv := (mem_largestOver_cone_iff.mp (hC_lrg r hGC)) v
          convert hv using 2
        have hc_qv : inner ℝ c₁ qv = 0 := by
          have h0 := congrArg (fun X : Matrix (Fin r) (Fin r) ℂ ↦
              (star v ⬝ᵥ (X *ᵥ v)).re) hsum_c₁
          simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
            smul_eq_mul, Complex.re_sum] at h0
          have hzero : (star v ⬝ᵥ ((0 : Matrix (Fin r) (Fin r) ℂ) *ᵥ v)).re = 0 := by simp
          rw [hzero] at h0; rw [PiLp.inner_apply, ← h0]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Complex.re_ofReal_mul, mul_comm]; rfl
        have hqv0 : qv = 0 := by
          by_contra hqv_ne
          have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual
            (K := ProperCone.innerDual (K₁ : Set _)) hc₁_int
            (K₁.innerDual_innerDual.symm ▸ hqv) hqv_ne
          linarith
        exact congrFun (congrArg WithLp.ofLp hqv0) k
      have hG0 : G = 0 := by
        apply (coordHermMatrixEquiv n r).injective; ext k : 1
        simp only [map_zero, Pi.zero_apply]
        ext p q; change M k p q = 0; rw [hM0 k]; rfl
      exact not_zero_generator_of_pos_dim hn_pos K₁ rfl hK₁_reg fun D hD ↦ hgen D (hG0 ▸ hD)
    · exact spectrahedralCone_salient_of_indep_null_combination hgen K₁ rfl hK₁_reg M hM
        (fun _ ↦ rfl) hdual_le hc₁_int hc₁_ne hb0 hsum_b hdep
  exact ⟨M, hM, hReg, le_antisymm (hgen _ (hG_canon ▸ (freeNumericalRange_le_iff M hM hReg _).mp
    le_rfl)) ((freeNumericalRange_le_iff M hM hReg C).mpr (hG_canon ▸ hGC))⟩

/-- Abstract single-generator form: if an abstract operator system `C` over $P_d$ ($d \ge 1$) is
generated by a single element `G ∈ C.cone r` at level $r \le 2d - 2$, then
$\mathrm{Psd}_d \subseteq \mathcal{C}$ or $\mathrm{Psd}_d^\Gamma \subseteq \mathcal{C}$. -/
theorem psd_or_ppt_le_of_generated_at_level {d : ℕ} (hd : 1 ≤ d)
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d)))}
    (hC : C.levelOneCone.comap (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap =
      psdCone d)
    {r : ℕ} (hr : r ≤ 2 * d - 2)
    {G : selfAdjoint (Matrix (Fin r) (Fin r) (EuclideanSpace ℂ (Fin (d * d))))}
    (hGC : G ∈ C.cone r)
    (hgen : ∀ D : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d))), G ∈ D.cone r → C ≤ D) :
    psdSystem d ≤ C ∨ pptSystem d ≤ C := by
  obtain ⟨M, hM, hReg, hCeq⟩ := exists_eq_freeNumericalRange_of_single_generator hGC hgen
  exact psd_or_ppt_le_freeNumericalRange_over_psdCone hd hC ⟨r, hr, M, hM, hReg, hCeq⟩

/-- Explicit level $2d - 2$ ($d \ge 2$) single-generator corollary for operator systems over
$P_d$. -/
theorem psd_or_ppt_le_of_generated_two_mul_sub_two {d : ℕ} (hd : 2 ≤ d)
    {C : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d)))}
    (hC : C.levelOneCone.comap (euclideanSelfAdjointEquiv (d * d)).symm.toContinuousLinearMap =
      psdCone d)
    {G : selfAdjoint (Matrix (Fin (2 * d - 2)) (Fin (2 * d - 2))
      (EuclideanSpace ℂ (Fin (d * d))))}
    (hGC : G ∈ C.cone (2 * d - 2))
    (hgen : ∀ D : OperatorSystemOrder (EuclideanSpace ℂ (Fin (d * d))),
      G ∈ D.cone (2 * d - 2) → C ≤ D) :
    psdSystem d ≤ C ∨ pptSystem d ≤ C :=
  psd_or_ppt_le_of_generated_at_level (by omega) hC le_rfl hGC hgen

/-! ### Operator-System Characterization of Easy Matrix Isometries -/

/-- Four-way `List.TFAE` characterization of easy matrix isometries for unital Hermitian order
isomorphisms $\varphi : \mathrm{Mat}_d(\mathbb{C}) \to \mathrm{Mat}_r(\mathbb{C})$:
1. the free spectrahedron defined by $\varphi$ is contained in $\mathrm{Psd}_d$ or
   $\mathrm{Psd}_d^\Gamma$;
2. there exists an isometric compression $V \in \mathrm{Mat}_{r, d}(\mathbb{C})$ realizing
   $A$ or $A^{\mathsf{T}}$;
3. $\varphi$ is an easy matrix isometry;
4. there exist unit vectors $h_1, \dots, h_d \in \mathbb{C}^r$ satisfying the matrix-unit action
   equations. -/
theorem easyMatrixIsometry_tfae_operatorSystem {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (hφ : Matrix.IsHermitianOrderIso φ) :
    List.TFAE [
      freeSpectrahedronOfMap φ hφ ≤ psdSystem d ∨ freeSpectrahedronOfMap φ hφ ≤ pptSystem d,
      ∃ V : Matrix (Fin r) (Fin d) ℂ, (∀ A, Vᴴ * φ A * V = A) ∨ (∀ A, Vᴴ * φ A * V = Aᵀ),
      Matrix.IsEasyMatrixIsometry φ,
      ∃ h : Fin d → (Fin r → ℂ), (∀ s, ∑ k, ‖h s k‖ ^ 2 = 1) ∧
        ((∀ i j s, (φ (Matrix.single i j 1)).mulVec (h s) = if j = s then h i else 0) ∨
          (∀ i j s, (φ (Matrix.single i j 1)).mulVec (h s) = if i = s then h j else 0))] := by
  have ht := hφ.easyMatrixIsometry_tfae
  have hkraus : (freeSpectrahedronOfMap φ hφ ≤ psdSystem d ∨
      freeSpectrahedronOfMap φ hφ ≤ pptSystem d) ↔
      ((∃ (m : ℕ) (V : Fin m → Matrix (Fin r) (Fin d) ℂ), ∀ A, ∑ j, (V j)ᴴ * φ A * V j = A) ∨
        (∃ (m : ℕ) (V : Fin m → Matrix (Fin r) (Fin d) ℂ),
          ∀ A, ∑ j, (V j)ᴴ * φ A * V j = Aᵀ)) := by
    refine or_congr ?_ ?_
    · rw [freeSpectrahedronOfMap_def, psdSystem_def, freeSpectrahedron_le_iff_exists_kraus]
      refine ⟨fun ⟨m, V, hV⟩ ↦ ⟨m, V, fun A ↦ ?_⟩,
        fun ⟨m, V, hV⟩ ↦ ⟨m, V, fun k ↦ hV (hermBasis d k)⟩⟩
      conv_lhs => rw [eq_sum_trace_hermBasis_mul A]
      conv_rhs => rw [eq_sum_trace_hermBasis_mul A]
      simp only [map_sum, map_smul, Matrix.rect_mul_sum, Matrix.rect_sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.smul_sum, hV k]
    · rw [freeSpectrahedronOfMap_def, pptSystem_def, freeSpectrahedron_le_iff_exists_kraus]
      refine ⟨fun ⟨m, V, hV⟩ ↦ ⟨m, V, fun A ↦ ?_⟩,
        fun ⟨m, V, hV⟩ ↦ ⟨m, V, fun k ↦ hV (hermBasis d k)⟩⟩
      conv_lhs => rw [eq_sum_trace_hermBasis_mul A]
      conv_rhs => rw [eq_sum_trace_hermBasis_mul A]
      simp only [map_sum, map_smul, Matrix.transpose_sum, Matrix.transpose_smul,
        Matrix.rect_mul_sum, Matrix.rect_sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.smul_sum, hV k]
  tfae_have 1 ↔ 2 := hkraus.trans (ht.out 1 2)
  tfae_have 1 ↔ 3 := hkraus.trans (ht.out 1 3)
  tfae_have 1 ↔ 4 := hkraus.trans (ht.out 1 4)
  tfae_finish

/-- Unital C⋆-operator-norm `*`-isometry form of the characterization of easy matrix
isometries. -/
theorem easyMatrixIsometry_of_cstarNorm_eq_tfae {d r : ℕ}
    {φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ}
    (h1 : φ 1 = 1) (hstar : ∀ A, φ Aᴴ = (φ A)ᴴ)
    (hnorm : ∀ A : Matrix (Fin d) (Fin d) ℂ,
      ‖CStarMatrix.ofMatrix (φ A)‖ = ‖CStarMatrix.ofMatrix A‖) :
    List.TFAE [
      freeSpectrahedronOfMap φ (Matrix.isHermitianOrderIso_of_cstarNorm_eq h1 hstar hnorm) ≤
          psdSystem d ∨
        freeSpectrahedronOfMap φ (Matrix.isHermitianOrderIso_of_cstarNorm_eq h1 hstar hnorm) ≤
          pptSystem d,
      ∃ V : Matrix (Fin r) (Fin d) ℂ, (∀ A, Vᴴ * φ A * V = A) ∨ (∀ A, Vᴴ * φ A * V = Aᵀ),
      Matrix.IsEasyMatrixIsometry φ,
      ∃ h : Fin d → (Fin r → ℂ), (∀ s, ∑ k, ‖h s k‖ ^ 2 = 1) ∧
        ((∀ i j s, (φ (Matrix.single i j 1)).mulVec (h s) = if j = s then h i else 0) ∨
          (∀ i j s, (φ (Matrix.single i j 1)).mulVec (h s) = if i = s then h j else 0))] :=
  easyMatrixIsometry_tfae_operatorSystem (Matrix.isHermitianOrderIso_of_cstarNorm_eq h1 hstar hnorm)

end Papers.arxiv_2301_11054

end
