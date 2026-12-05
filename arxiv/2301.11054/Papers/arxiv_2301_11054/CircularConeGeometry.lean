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

import PaperLib.Optimization.Conic.Duality
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Geometry and Pauli Realization of the Standard Circular Cone

This module formalizes the geometric setup of Section 3.4 of Berger, Drescher, and Netzer,
*Classifying linear matrix inequalities via abstract operator systems* (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».circularCone`, `Papers.«arxiv-2301.11054».isRegular_circularCone`,
  `Papers.«arxiv-2301.11054».innerDual_circularCone`,
  `Papers.«arxiv-2301.11054».interior_circularCone`,
  `Papers.«arxiv-2301.11054».frontier_circularCone`.
- `Papers.«arxiv-2301.11054».pauliM1`, `Papers.«arxiv-2301.11054».pauliM2`,
  `Papers.«arxiv-2301.11054».pauliM3`,
  `Papers.«arxiv-2301.11054».circularPauliTuple`,
  `Papers.«arxiv-2301.11054».spectrahedralCone_circularPauliTuple`.

## Source correspondence

- `OSaNRfinal.tex:215-218`: standard 3D circular cone $D \subseteq \mathbb{R}^3$, its self-duality
  and regularity, and the Pauli spectrahedral realization $D = \mathcal{S}_1(I_2, M_1, M_2)$.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexConjugate ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  OperatorSystemOrder Topology

open OperatorSystemOrder

/-! ### Standard Circular Cone in `ℝ³` -/

/-- Underlying set of the standard circular cone
$D = \{(a_0, a_1, a_2) \in \mathbb{R}^3 : 0 \le a_0 \land a_1^2 + a_2^2 \le a_0^2\}$. -/
def circularConeSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {a | 0 ≤ a.ofLp 0 ∧ a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 ≤ a.ofLp 0 ^ 2}

lemma circularConeSet_def :
    circularConeSet =
      {a : EuclideanSpace ℝ (Fin 3) | 0 ≤ a.ofLp 0 ∧ a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 ≤ a.ofLp 0 ^ 2} :=
  by rw [circularConeSet]

@[simp, grind =] lemma mem_circularConeSet_iff {a : EuclideanSpace ℝ (Fin 3)} :
    a ∈ circularConeSet ↔ 0 ≤ a.ofLp 0 ∧ a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 ≤ a.ofLp 0 ^ 2 := by
  rw [circularConeSet_def]; rfl

private lemma cauchy_two_le {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha : a₁ ^ 2 + a₂ ^ 2 ≤ a₀ ^ 2)
    (hb₀ : 0 ≤ b₀) (hb : b₁ ^ 2 + b₂ ^ 2 ≤ b₀ ^ 2) :
    a₁ * b₁ + a₂ * b₂ ≤ a₀ * b₀ := by
  by_cases hpos : a₁ * b₁ + a₂ * b₂ ≤ 0
  · exact hpos.trans (mul_nonneg ha₀ hb₀)
  · push Not at hpos
    have hcs : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₀ * b₀) ^ 2 := by
      have h1 : (a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by
        nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
      have h2 : (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) ≤ a₀ ^ 2 * b₀ ^ 2 :=
        mul_le_mul ha hb (by positivity) (by positivity)
      linarith
    nlinarith [mul_nonneg ha₀ hb₀]

/-- The standard circular cone $D \subseteq \mathbb{R}^3$ as a `ProperCone`. -/
def circularCone : ProperCone ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := circularConeSet
  zero_mem' := by simp [circularConeSet]
  add_mem' {a b} ha hb := by
    rcases mem_circularConeSet_iff.mp ha with ⟨ha₀, ha⟩
    rcases mem_circularConeSet_iff.mp hb with ⟨hb₀, hb⟩
    refine mem_circularConeSet_iff.mpr ⟨add_nonneg ha₀ hb₀, ?_⟩
    simp only [WithLp.ofLp_add, Pi.add_apply]
    nlinarith [cauchy_two_le ha₀ ha hb₀ hb]
  smul_mem' c {a} ha := by
    rcases mem_circularConeSet_iff.mp ha with ⟨ha₀, ha⟩
    have hc : 0 ≤ (c : ℝ) := c.2
    refine mem_circularConeSet_iff.mpr ⟨mul_nonneg hc ha₀, ?_⟩
    have h0 : (c • a).ofLp 0 = (c : ℝ) * a.ofLp 0 := rfl
    have h1 : (c • a).ofLp 1 = (c : ℝ) * a.ofLp 1 := rfl
    have h2 : (c • a).ofLp 2 = (c : ℝ) * a.ofLp 2 := rfl
    rw [h0, h1, h2]
    nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg (c : ℝ))]
  isClosed' := by
    have hc0 : Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦ a.ofLp 0 :=
      PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦ a.ofLp 1 :=
      PiLp.continuous_apply 2 _ 1
    have hc2 : Continuous fun a : EuclideanSpace ℝ (Fin 3) ↦ a.ofLp 2 :=
      PiLp.continuous_apply 2 _ 2
    rw [circularConeSet_def]
    exact (isClosed_le continuous_const hc0).inter
      (isClosed_le ((hc1.pow 2).add (hc2.pow 2)) (hc0.pow 2))

@[simp] theorem coe_circularCone :
    (circularCone : Set (EuclideanSpace ℝ (Fin 3))) = circularConeSet := by
  ext a; rfl

@[simp, grind =] lemma mem_circularCone_iff {a : EuclideanSpace ℝ (Fin 3)} :
    a ∈ circularCone ↔ 0 ≤ a.ofLp 0 ∧ a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 ≤ a.ofLp 0 ^ 2 := by
  rw [← SetLike.mem_coe, coe_circularCone, mem_circularConeSet_iff]

/-- Explicit description of the topological interior of the circular cone. -/
theorem interior_circularCone :
    interior (circularCone : Set (EuclideanSpace ℝ (Fin 3))) =
      {a | 0 < a.ofLp 0 ∧ a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 < a.ofLp 0 ^ 2} := by
  ext a
  constructor
  · intro ha
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hnorm : ‖-(δ • e₀)‖ < ε := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hδ.le, PiLp.norm_single, norm_one, mul_one]
      exact half_lt_self hε
    have hmem : a - δ • e₀ ∈ circularConeSet :=
      hball (by simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using hnorm)
    rcases mem_circularConeSet_iff.mp hmem with ⟨h0, hsq⟩
    have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
    have he1 : e₀.ofLp 1 = 0 := by simp [e₀]
    have he2 : e₀.ofLp 2 = 0 := by simp [e₀]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      he0, he1, he2] at h0 hsq
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg δ]
  · rintro ⟨ha₀, hsq⟩
    have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0 :=
      PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1 :=
      PiLp.continuous_apply 2 _ 1
    have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2 :=
      PiLp.continuous_apply 2 _ 2
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) |
        0 < x.ofLp 0 ∧ x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 < x.ofLp 0 ^ 2} :=
      (isOpen_lt continuous_const hc0).inter
        (isOpen_lt ((hc1.pow 2).add (hc2.pow 2)) (hc0.pow 2))
    exact interior_maximal (fun x hx ↦ by
      rw [coe_circularCone, mem_circularConeSet_iff]
      exact ⟨hx.1.le, hx.2.le⟩) hopen ⟨ha₀, hsq⟩

/-- Explicit description of the topological frontier (boundary) of the circular cone. -/
theorem frontier_circularCone :
    frontier (circularCone : Set (EuclideanSpace ℝ (Fin 3))) =
      {a | 0 ≤ a.ofLp 0 ∧ a.ofLp 1 ^ 2 + a.ofLp 2 ^ 2 = a.ofLp 0 ^ 2} := by
  rw [circularCone.isClosed.frontier_eq, interior_circularCone, coe_circularCone]
  ext a
  simp only [Set.mem_sdiff, mem_circularConeSet_iff, Set.mem_ofPred_eq, not_and_or, not_lt]
  constructor
  · rintro ⟨⟨ha₀, hle⟩, h0 | hge⟩
    · have ha0 : a.ofLp 0 = 0 := le_antisymm h0 ha₀
      exact ⟨ha₀, by nlinarith [sq_nonneg (a.ofLp 1), sq_nonneg (a.ofLp 2)]⟩
    · exact ⟨ha₀, le_antisymm hle hge⟩
  · rintro ⟨ha₀, heq⟩
    exact ⟨⟨ha₀, heq.le⟩, Or.inr heq.ge⟩

/-- Self-duality of the standard circular cone under the Euclidean inner product on `ℝ³`. -/
theorem innerDual_circularCone :
    ProperCone.innerDual (circularCone : Set (EuclideanSpace ℝ (Fin 3))) = circularCone := by
  ext y
  rw [ProperCone.mem_innerDual]
  constructor
  · intro hy
    have h0 : 0 ≤ y.ofLp 0 := by
      let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
      have hu : u ∈ circularCone := by simp [u]
      have h := hy hu
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h
      simpa [u] using h
    let r : ℝ := Real.sqrt (y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = y.ofLp 1 ^ 2 + y.ofLp 2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![r, -y.ofLp 1, -y.ofLp 2]
    have hx : x ∈ circularCone := by
      rw [mem_circularCone_iff]
      refine ⟨hr_nonneg, ?_⟩
      simp [x, hr_sq]
    have hxy := hy hx
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hxy
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      RCLike.inner_apply, RCLike.conj_to_real] at hxy
    change 0 ≤ y.ofLp 0 * r + y.ofLp 1 * (-y.ofLp 1) + y.ofLp 2 * (-y.ofLp 2) at hxy
    rw [mem_circularCone_iff]
    refine ⟨h0, ?_⟩
    rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
    · have hr2 : r ^ 2 = 0 := by rw [← hr0]; ring
      nlinarith [sq_nonneg (y.ofLp 0)]
    · have hry : r ≤ y.ofLp 0 := by nlinarith
      nlinarith
  · intro hy x hx
    change x ∈ circularCone at hx
    rw [mem_circularCone_iff] at hy hx
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, RCLike.conj_to_real]
    have hneg : (-x.ofLp 1) ^ 2 + (-x.ofLp 2) ^ 2 ≤ x.ofLp 0 ^ 2 := by
      simpa using hx.2
    have hcs := cauchy_two_le hx.1 hneg hy.1 hy.2
    linarith

/-- `circularCone` is self-dual. -/
theorem isSelfDual_circularCone : circularCone.IsSelfDual :=
  ProperCone.isSelfDual_iff.mpr innerDual_circularCone

/-- `circularCone` is regular (salient and solid). -/
theorem isRegular_circularCone : circularCone.IsRegular :=
  isSelfDual_circularCone.isRegular

/-! ### Pauli Matrices and Level-1 LMI Realization -/

/-- First Pauli matrix $M_1 = \mathrm{diag}(1, -1)$. -/
def pauliM1 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

lemma pauliM1_def :
    pauliM1 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (1 : ℂ) else if i = 1 ∧ j = 1 then -1 else 0 := by
  rw [pauliM1]

@[simp, grind =] lemma pauliM1_apply (i j : Fin 2) :
    pauliM1 i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := by
  rw [pauliM1_def, Matrix.of_apply]

@[grind =] lemma pauliM1_zero_zero : pauliM1 0 0 = 1 := by simp [pauliM1_apply]
@[grind =] lemma pauliM1_zero_one : pauliM1 0 1 = 0 := by simp [pauliM1_apply]
@[grind =] lemma pauliM1_one_zero : pauliM1 1 0 = 0 := by simp [pauliM1_apply]
@[grind =] lemma pauliM1_one_one : pauliM1 1 1 = -1 := by simp [pauliM1_apply]

/-- Second Pauli matrix $M_2 = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliM2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

lemma pauliM2_def :
    pauliM2 = Matrix.of fun i j ↦ if i ≠ j then (1 : ℂ) else 0 := by
  rw [pauliM2]

@[simp, grind =] lemma pauliM2_apply (i j : Fin 2) :
    pauliM2 i j = if i ≠ j then 1 else 0 := by
  rw [pauliM2_def, Matrix.of_apply]

@[grind =] lemma pauliM2_zero_zero : pauliM2 0 0 = 0 := by simp [pauliM2_apply]
@[grind =] lemma pauliM2_zero_one : pauliM2 0 1 = 1 := by simp [pauliM2_apply]
@[grind =] lemma pauliM2_one_zero : pauliM2 1 0 = 1 := by simp [pauliM2_apply]
@[grind =] lemma pauliM2_one_one : pauliM2 1 1 = 0 := by simp [pauliM2_apply]

/-- Third Pauli matrix $M_3 = \begin{pmatrix} 0 & i \\ -i & 0 \end{pmatrix}$. -/
def pauliM3 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then Complex.I else if i = 1 ∧ j = 0 then -Complex.I else 0

lemma pauliM3_def :
    pauliM3 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then Complex.I else if i = 1 ∧ j = 0 then -Complex.I else 0 := by
  rw [pauliM3]

@[simp, grind =] lemma pauliM3_apply (i j : Fin 2) :
    pauliM3 i j =
      if i = 0 ∧ j = 1 then Complex.I else if i = 1 ∧ j = 0 then -Complex.I else 0 := by
  rw [pauliM3_def, Matrix.of_apply]

@[grind =] lemma pauliM3_zero_zero : pauliM3 0 0 = 0 := by simp [pauliM3_apply]
@[grind =] lemma pauliM3_zero_one : pauliM3 0 1 = Complex.I := by simp [pauliM3_apply]
@[grind =] lemma pauliM3_one_zero : pauliM3 1 0 = -Complex.I := by simp [pauliM3_apply]
@[grind =] lemma pauliM3_one_one : pauliM3 1 1 = 0 := by simp [pauliM3_apply]

/-- `pauliM1` is Hermitian. -/
theorem isHermitian_pauliM1 : pauliM1.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `pauliM2` is Hermitian. -/
theorem isHermitian_pauliM2 : pauliM2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `pauliM3` is Hermitian. -/
theorem isHermitian_pauliM3 : pauliM3.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The canonical Pauli triple $(I_2, M_1, M_2)$ defining the circular cone at level $1$. -/
def circularPauliTuple : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, pauliM1, pauliM2]

lemma circularPauliTuple_def : circularPauliTuple = ![1, pauliM1, pauliM2] := by
  rw [circularPauliTuple]

@[simp, grind =] lemma circularPauliTuple_zero : circularPauliTuple 0 = 1 := by
  rw [circularPauliTuple_def]; rfl
@[simp, grind =] lemma circularPauliTuple_one : circularPauliTuple 1 = pauliM1 := by
  rw [circularPauliTuple_def]; rfl
@[simp, grind =] lemma circularPauliTuple_two : circularPauliTuple 2 = pauliM2 := by
  rw [circularPauliTuple_def]; rfl

/-- Each matrix in `circularPauliTuple` is Hermitian. -/
theorem isHermitian_circularPauliTuple : ∀ i : Fin 3, (circularPauliTuple i).IsHermitian := by
  intro i
  fin_cases i
  · exact Matrix.isHermitian_one
  · exact isHermitian_pauliM1
  · exact isHermitian_pauliM2

/-- Quadratic forms of Hermitian matrices have zero imaginary part. -/
lemma herm_quad_im_eq_zero {m : Type*} [Fintype m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) (v : m → ℂ) :
    (star v ⬝ᵥ (H *ᵥ v)).im = 0 := by
  have hconj : star (star v ⬝ᵥ (H *ᵥ v)) = star v ⬝ᵥ (H *ᵥ v) := by
    calc star (star v ⬝ᵥ (H *ᵥ v)) = star (H *ᵥ v) ⬝ᵥ v := by
          rw [Matrix.star_dotProduct, star_star]
      _ = (star v ᵥ* Hᴴ) ⬝ᵥ v := by
          rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Hᴴ *ᵥ v) := by rw [← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ (H *ᵥ v) := by rw [hH.eq]
  have him := congrArg Complex.im hconj
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- A Hermitian matrix is positive semidefinite iff the real part of its quadratic form
is nonnegative. -/
theorem isHermitian_posSemidef_iff_re_nonneg {m : Type*} [Fintype m]
    {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    H.PosSemidef ↔ ∀ v : m → ℂ, 0 ≤ (star v ⬝ᵥ (H *ᵥ v)).re := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h v ↦ (RCLike.nonneg_iff.mp (h.2 v)).1, fun h ↦ ⟨hH, fun v ↦ ?_⟩⟩
  exact RCLike.nonneg_iff.mpr ⟨h v, herm_quad_im_eq_zero hH v⟩

/-- The classical spectrahedral cone of $(I_2, M_1, M_2)$ is the standard circular cone $D$. -/
theorem spectrahedralCone_circularPauliTuple :
    ProperCone.spectrahedralCone circularPauliTuple isHermitian_circularPauliTuple =
      circularCone := by
  ext a
  rw [ProperCone.mem_spectrahedralCone_iff, mem_circularCone_iff]
  let M : Matrix (Fin 2) (Fin 2) ℂ := ∑ i : Fin 3, (a.ofLp i : ℂ) • circularPauliTuple i
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      (isHermitian_circularPauliTuple i).eq]
  change M.PosSemidef ↔ _
  rw [isHermitian_posSemidef_iff_re_nonneg hM]
  constructor
  · intro hpos
    have hv0 := hpos ![1, 0]
    have hv1 := hpos ![0, 1]
    simp only [M, Fin.sum_univ_three, circularPauliTuple_zero, circularPauliTuple_one,
      circularPauliTuple_two, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.star_apply, star_one, star_zero, zero_mul, one_mul, mul_one,
      mul_zero, add_zero, zero_add, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      pauliM1_zero_zero, pauliM1_one_one, pauliM2_zero_zero, pauliM2_one_one, smul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, Complex.neg_re, Complex.neg_im] at hv0 hv1
    have ha0 : 0 ≤ a.ofLp 0 := by linarith
    refine ⟨ha0, ?_⟩
    rcases eq_or_lt_of_le hv0 with h_eq | h_gt
    · have ha1 : a.ofLp 1 = -a.ofLp 0 := by linarith
      have ha2 : a.ofLp 2 = 0 := by
        by_contra hne
        let t : ℝ := -(a.ofLp 0 + 1) / a.ofLp 2
        have hvt := hpos ![(t : ℂ), 1]
        have hre : (star ![(t : ℂ), 1] ⬝ᵥ (M *ᵥ ![(t : ℂ), 1])).re =
            (a.ofLp 0 + a.ofLp 1) * t ^ 2 + 2 * a.ofLp 2 * t + (a.ofLp 0 - a.ofLp 1) := by
          simp only [M, Fin.sum_univ_three, circularPauliTuple_zero, circularPauliTuple_one,
            circularPauliTuple_two, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def,
            Complex.conj_ofReal, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
            (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
            pauliM1_zero_zero, pauliM1_zero_one, pauliM1_one_zero, pauliM1_one_one,
            pauliM2_zero_zero, pauliM2_zero_one, pauliM2_one_zero, pauliM2_one_one, smul_eq_mul]
          norm_num [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hre, ← h_eq, zero_mul, zero_add] at hvt
        have hmul : t * a.ofLp 2 = -(a.ofLp 0 + 1) := div_mul_cancel₀ _ hne
        nlinarith
      rw [ha1, ha2]; ring_nf; rfl
    · have hw := hpos ![(a.ofLp 2 : ℂ), -((a.ofLp 0 + a.ofLp 1 : ℝ) : ℂ)]
      have hre : (star ![(a.ofLp 2 : ℂ), -((a.ofLp 0 + a.ofLp 1 : ℝ) : ℂ)] ⬝ᵥ
          (M *ᵥ ![(a.ofLp 2 : ℂ), -((a.ofLp 0 + a.ofLp 1 : ℝ) : ℂ)])).re =
          (a.ofLp 0 + a.ofLp 1) * (a.ofLp 0 ^ 2 - a.ofLp 1 ^ 2 - a.ofLp 2 ^ 2) := by
        simp only [M, Fin.sum_univ_three, circularPauliTuple_zero, circularPauliTuple_one,
          circularPauliTuple_two, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def,
          Complex.conj_ofReal, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
          pauliM1_zero_zero, pauliM1_zero_one, pauliM1_one_zero, pauliM1_one_one,
          pauliM2_zero_zero, pauliM2_zero_one, pauliM2_one_zero, pauliM2_one_one, smul_eq_mul]
        norm_num [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hre] at hw
      nlinarith
  · rintro ⟨ha0, hsq⟩ v
    let u₀ : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)
    let u₁ : ℝ := Complex.normSq (v 0) - Complex.normSq (v 1)
    let u₂ : ℝ := 2 * (conj (v 0) * v 1).re
    let u₃ : ℝ := 2 * (conj (v 0) * v 1).im
    have hu0 : 0 ≤ u₀ := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have hulag : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = u₀ ^ 2 := by
      dsimp only [u₀, u₁, u₂, u₃]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have husq : (-u₁) ^ 2 + (-u₂) ^ 2 ≤ u₀ ^ 2 := by nlinarith [sq_nonneg u₃]
    have hcs := cauchy_two_le hu0 husq ha0 hsq
    have hval : (star v ⬝ᵥ (M *ᵥ v)).re = a.ofLp 0 * u₀ + a.ofLp 1 * u₁ + a.ofLp 2 * u₂ := by
      dsimp only [M, u₀, u₁, u₂]
      simp only [Fin.sum_univ_three, circularPauliTuple_zero, circularPauliTuple_one,
        circularPauliTuple_two, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        RCLike.star_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
        (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0)),
        pauliM1_zero_zero, pauliM1_zero_one, pauliM1_one_zero, pauliM1_one_one,
        pauliM2_zero_zero, pauliM2_zero_one, pauliM2_one_zero, pauliM2_one_one,
        smul_eq_mul, Complex.normSq_apply, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
      ring
    linarith

/-- Set-level equality `Matrix.spectrahedralCone circularPauliTuple = circularConeSet`. -/
theorem coe_spectrahedralCone_circularPauliTuple :
    Matrix.spectrahedralCone circularPauliTuple = circularConeSet := by
  rw [← ProperCone.coe_spectrahedralCone circularPauliTuple isHermitian_circularPauliTuple,
    spectrahedralCone_circularPauliTuple, coe_circularCone]

/-- Regularity of `ProperCone.spectrahedralCone circularPauliTuple`. -/
theorem isRegular_spectrahedralCone_circularPauliTuple :
    (ProperCone.spectrahedralCone circularPauliTuple isHermitian_circularPauliTuple).IsRegular := by
  rw [spectrahedralCone_circularPauliTuple]
  exact isRegular_circularCone

/-! ### Ando Dilation, Largest Operator System Shadow, and Factorization -/

/-- Classical spectrahedral containment of `circularCone` is equivalent to membership in the
largest operator system over `circularCone`. -/
theorem circularCone_subset_spectrahedralCone_iff_mem_largestOver {n : ℕ}
    (A : selfAdjoint (Matrix (Fin n) (Fin n) (EuclideanSpace ℂ (Fin 3)))) :
    (circularCone : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        Matrix.spectrahedralCone
          (fun i ↦ (coordHermMatrixEquiv 3 n A i : Matrix (Fin n) (Fin n) ℂ)) ↔
      A ∈ (OperatorSystemOrder.largestOver circularCone isRegular_circularCone).cone n := by
  let N : Fin 3 → Matrix (Fin n) (Fin n) ℂ :=
    fun i ↦ (coordHermMatrixEquiv 3 n A i : Matrix (Fin n) (Fin n) ℂ)
  have hN (i : Fin 3) : (N i).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv 3 n A i).prop
  rw [OperatorSystemOrder.mem_largestOver_cone_iff]
  have hquad (a : EuclideanSpace ℝ (Fin 3)) (v : Fin n → ℂ) :
      (star v ⬝ᵥ ((∑ i : Fin 3, (a.ofLp i : ℂ) • N i) *ᵥ v)).re =
        inner ℝ a (WithLp.toLp 2 fun i : Fin 3 ↦ (star v ⬝ᵥ (N i *ᵥ v)).re) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  constructor
  · intro hsub v
    rw [isSelfDual_circularCone.mem_iff_forall_inner_nonneg]
    intro a ha
    rw [real_inner_comm, ← hquad a v]
    have hpsd : (∑ i : Fin 3, (a.ofLp i : ℂ) • N i).PosSemidef :=
      Matrix.mem_spectrahedralCone_iff.mp (hsub ha)
    exact hpsd.re_dotProduct_nonneg v
  · intro hA a ha
    rw [Matrix.mem_spectrahedralCone_iff]
    have hsum_herm : (∑ i : Fin 3, (a.ofLp i : ℂ) • N i).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal, (hN i).eq]
    rw [isHermitian_posSemidef_iff_re_nonneg hsum_herm]
    intro v
    rw [hquad a v]
    exact isSelfDual_circularCone.mem_iff_forall_inner_nonneg.mp ha _ (hA v)

end Papers.arxiv_2301_11054

end
