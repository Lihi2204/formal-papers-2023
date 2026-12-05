module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Rubinstein, "On Cayley algorithm for
   double partition", arXiv:2310.00538, https://arxiv.org/abs/2310.00538. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Denumerant.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Star.Int

/-!
# Definitions and Core Operators for Cayley and Generalized Double Partition Reduction

This module establishes the foundational definitions and basic algebraic properties for the
scalar, signed scalar, vector, and double restricted partition functions and the Cayley and
generalized column-reduction operators from Boris Rubinstein,
*On Cayley algorithm for double partition* (`arXiv:2310.00538`).

## Main declarations

- `Papers.arxiv_2310_00538.scalarPartition`, `Papers.arxiv_2310_00538.signedScalarPartition`:
  scalar restricted partition function $W(s, \mathbf{d})$ on canonical `Nat.linearDenumerant` and
  its signed extension for nonzero integer generators via reflection
  (`signedScalarPartition_reflection`).
- `Papers.arxiv_2310_00538.vectorPartitionSet`, `Papers.arxiv_2310_00538.vectorPartition`,
  `Papers.arxiv_2310_00538.doublePartition`: vector and double partition functions counting
  nonnegative integer solutions to $\mathbf{D}\mathbf{x} = \mathbf{s}$ via
  `Matrix.IsNonnegInhomogSystemSol`.
- `Papers.arxiv_2310_00538.cayleyDet2x2`, `Papers.arxiv_2310_00538.cayleyTarget`,
  `Papers.arxiv_2310_00538.cayleyGenVec`, `Papers.arxiv_2310_00538.cayleyTerm`,
  `Papers.arxiv_2310_00538.IsPairwiseNoncollinear`,
  `Papers.arxiv_2310_00538.IsCayleyApplicable`: $2 \times 2$ submatrix determinants, Cayley
  reduced arguments $L_i = r\beta_i - b_i\rho$ and generator vectors $d_{ij} = b_j\beta_i -
  b_i\beta_j$, and Cayley terms $W^2_i(\mathbf{s}) = W(L_i, \mathbf{d}_i)$.
- `Papers.arxiv_2310_00538.coeffShiftX`, `Papers.arxiv_2310_00538.coeffShiftY`,
  `Papers.arxiv_2310_00538.coeffMin`, `Papers.arxiv_2310_00538.coeffMax`,
  `Papers.arxiv_2310_00538.expansionCoeff`, `Papers.arxiv_2310_00538.generalColumnArg`,
  `Papers.arxiv_2310_00538.generalTerm`: generalized partial-fraction expansion coefficients
  $a_{i, j_x, j_y}$, support bounds $N_i^-, N_i^+$, and shifted column contributions
  $\bar{W}^2_i(\mathbf{s})$.

## Source correspondence

Cites `main.tex` (`arXiv:2310.00538`):
- , , : `scalarPartition`,
  `signedScalarPartition`, `signedScalarPartition_of_nonneg`, `signedScalarPartition_reflection`,
  `signedScalarPartition_scale`.
- , , : `vectorPartitionSet`,
  `finite_vectorPartitionSet`, `vectorPartition`, `doublePartition`.
- , , , :
  `cayleyDet2x2`, `cayleyTarget`, `cayleyGenVec`, `cayleyTerm`, `IsPairwiseNoncollinear`,
  `IsCayleyApplicable`.
- , –, ,
  –: `coeffShiftX`, `coeffShiftY`, `coeffMin`,
  `coeffMax`, `expansionCoeff`, `sum_expansionCoeff_eq_pow`, `generalColumnArg`, `generalTerm`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for typographical extraneous
summation signs in Appendix A (–).
-/

@[expose] public section

namespace Papers.arxiv_2310_00538

open scoped Matrix

/-! ### Section 1.1: Scalar and Signed Scalar Partition Functions -/

section ScalarPartition

/-- Scalar restricted partition function $W(s, \mathbf{d})$ counting nonnegative integer solutions
$\mathbf{x} \in \mathbb{N}^m$ to $\sum_{i=1}^m x_i d_i = s$. -/
noncomputable def scalarPartition {m : ℕ} (d : Fin m → ℕ) (s : ℤ) : ℕ :=
  Nat.linearDenumerant d s

/-- Definitional expansion of `scalarPartition`. -/
theorem scalarPartition_def {m : ℕ} (d : Fin m → ℕ) (s : ℤ) :
    scalarPartition d s = Nat.linearDenumerant d s := rfl

/-- For negative target `s < 0`, `scalarPartition d s = 0`. -/
@[simp]
theorem scalarPartition_of_neg {m : ℕ} (d : Fin m → ℕ) {s : ℤ} (hs : s < 0) :
    scalarPartition d s = 0 :=
  Nat.linearDenumerant_of_neg d hs

/-- When all parts `d i` are positive, `scalarPartition d 0 = 1`. -/
theorem scalarPartition_zero {m : ℕ} {d : Fin m → ℕ} (hd : ∀ i, 0 < d i) :
    scalarPartition d 0 = 1 :=
  Nat.linearDenumerant_zero hd

/-- Reindexing parts by an equivalence leaves `Nat.linearDenumerant` unchanged. -/
theorem linearDenumerant_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (d : Fin n → ℕ) (s : ℤ) :
    Nat.linearDenumerant (d ∘ e) s = Nat.linearDenumerant d s := by
  rw [Nat.linearDenumerant_def, Nat.linearDenumerant_def]
  refine Set.ncard_congr (fun x _ ↦ x ∘ e.symm) (fun x hx ↦ ?_) (fun x y _ _ hxy ↦ ?_)
    (fun y hy ↦ ⟨y ∘ e, ?_, by ext i; simp⟩)
  · rw [Nat.mem_linearDenumerantSet_iff] at hx ⊢
    rw [← hx]
    refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
    simp
  · ext i
    simpa using congrFun hxy (e i)
  · rw [Nat.mem_linearDenumerantSet_iff] at hy ⊢
    rw [← hy]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    simp

/-- Scaling all positive parts and the target by a positive factor `c > 0` preserves
`Nat.linearDenumerant`. -/
theorem linearDenumerant_scale {m : ℕ} {c : ℕ} (hc : 0 < c) (d : Fin m → ℕ) (s : ℤ) :
    Nat.linearDenumerant (fun i ↦ c * d i) ((c : ℤ) * s) = Nat.linearDenumerant d s := by
  rw [Nat.linearDenumerant_def, Nat.linearDenumerant_def]
  congr 1
  ext x
  simp only [Nat.mem_linearDenumerantSet_iff, Nat.cast_mul]
  have hsum : ∑ i, (c : ℤ) * (d i : ℤ) * (x i : ℤ) =
      (c : ℤ) * ∑ i, (d i : ℤ) * (x i : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  have hc0 : (c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  exact mul_eq_mul_left_iff.trans (or_iff_left hc0)

/-- Signed scalar partition function on `Fin m → ℤ` for nonzero integer generators, defined by
reflecting negative generators via
$W(s, \mathbf{d}) = (-1)^K W(s + \sum_{d_i < 0} d_i, |\mathbf{d}|)$. -/
noncomputable def signedScalarPartitionFin {m : ℕ} (d : Fin m → ℤ) (s : ℤ) : ℤ :=
  let negIdx := Finset.univ.filter fun i ↦ d i < 0
  (-1 : ℤ) ^ negIdx.card *
    (Nat.linearDenumerant (fun k ↦ (d k).natAbs) (s + ∑ i ∈ negIdx, d i) : ℤ)

/-- Signed scalar partition function $W(s, \mathbf{d})$ on an arbitrary finite index type `ι`. -/
noncomputable def signedScalarPartition {ι : Type*} [Fintype ι] (d : ι → ℤ) (s : ℤ) : ℤ :=
  signedScalarPartitionFin (d ∘ (Fintype.equivFin ι).symm) s

private theorem signedScalarPartitionFin_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n)
    (d : Fin n → ℤ) (s : ℤ) :
    signedScalarPartitionFin (d ∘ e) s = signedScalarPartitionFin d s := by
  dsimp only [signedScalarPartitionFin]
  have hcard : (Finset.univ.filter fun i' : Fin m ↦ (d ∘ e) i' < 0).card =
      (Finset.univ.filter fun i : Fin n ↦ d i < 0).card := by
    refine Finset.card_bij (fun i' _ ↦ e i') ?_ ?_ ?_
    · intro i' hi'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply] at hi' ⊢; exact hi'
    · intro a _ b _ hab; exact e.injective hab
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨e.symm i, by simp [hi], e.apply_symm_apply i⟩
  have hsum : ∑ i' ∈ Finset.univ.filter (fun i' : Fin m ↦ (d ∘ e) i' < 0), (d ∘ e) i' =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ d i < 0), d i := by
    refine Finset.sum_bij (fun i' _ ↦ e i') ?_ ?_ ?_ ?_
    · intro i' hi'; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply] at hi' ⊢; exact hi'
    · intro a _ b _ hab; exact e.injective hab
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨e.symm i, by simp [hi], e.apply_symm_apply i⟩
    · intro _ _; rfl
  have hcomp : (fun k : Fin m ↦ ((d ∘ e) k).natAbs) = (fun k : Fin n ↦ (d k).natAbs) ∘ e := rfl
  rw [hcard, hsum, hcomp, linearDenumerant_comp_equiv]

/-- Invariance of `signedScalarPartition` under reindexing by an equivalence `ι' ≃ ι`. -/
theorem signedScalarPartition_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (d : ι → ℤ) (s : ℤ) :
    signedScalarPartition (d ∘ e) s = signedScalarPartition d s := by
  dsimp only [signedScalarPartition]
  let σ : Fin (Fintype.card ι') ≃ Fin (Fintype.card ι) :=
    (Fintype.equivFin ι').symm.trans (e.trans (Fintype.equivFin ι))
  have hcomp : (d ∘ e) ∘ (Fintype.equivFin ι').symm =
      (d ∘ (Fintype.equivFin ι).symm) ∘ σ := by
    ext k; simp [σ]
  rw [hcomp, signedScalarPartitionFin_comp_equiv]

/-- On `Fin m → ℤ`, `signedScalarPartition` coincides with `signedScalarPartitionFin`. -/
theorem signedScalarPartition_eq_fin {m : ℕ} (d : Fin m → ℤ) (s : ℤ) :
    signedScalarPartition d s = signedScalarPartitionFin d s := by
  dsimp only [signedScalarPartition]
  exact signedScalarPartitionFin_comp_equiv (Fintype.equivFin (Fin m)).symm d s

/-- When all generators `d i` are nonnegative, `signedScalarPartition d s` coincides with the
standard scalar partition function `scalarPartition (fun i ↦ (d i).toNat) s`. -/
theorem signedScalarPartition_of_nonneg {m : ℕ} {d : Fin m → ℤ} (hd : ∀ i, 0 ≤ d i) (s : ℤ) :
    signedScalarPartition d s = (scalarPartition (fun i ↦ (d i).toNat) s : ℤ) := by
  rw [signedScalarPartition_eq_fin]
  dsimp only [signedScalarPartitionFin]
  rw [scalarPartition_def]
  have hemp : (Finset.univ.filter fun i : Fin m ↦ d i < 0) = ∅ := by
    ext i; simp [not_lt.mpr (hd i)]
  rw [hemp, Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero]
  have hfun : (fun k : Fin m ↦ (d k).natAbs) = fun i ↦ (d i).toNat := by
    ext k; have := hd k; omega
  rw [hfun]

/-- **Reflection identity for negative generators**: if `K` generators are
negative with sum `S_neg = ∑_{d_i < 0} d_i`, then
$W(s, \mathbf{d}) = (-1)^K W(s + S_{\mathrm{neg}}, |\mathbf{d}|)$. -/
theorem signedScalarPartition_reflection {m : ℕ} (d : Fin m → ℤ) (s : ℤ) :
    signedScalarPartition d s =
      (-1 : ℤ) ^ (Finset.univ.filter fun i ↦ d i < 0).card *
        (scalarPartition (fun i ↦ (d i).natAbs)
          (s + ∑ i ∈ Finset.univ.filter (fun i ↦ d i < 0), d i) : ℤ) := by
  rw [signedScalarPartition_eq_fin]
  dsimp only [signedScalarPartitionFin, scalarPartition]

/-- Scaling all generators and the target of `signedScalarPartition` by a positive integer `c > 0`
leaves its value unchanged. -/
theorem signedScalarPartition_scale {m : ℕ} {c : ℕ} (hc : 0 < c) (d : Fin m → ℤ) (s : ℤ) :
    signedScalarPartition (fun i ↦ (c : ℤ) * d i) ((c : ℤ) * s) = signedScalarPartition d s := by
  rw [signedScalarPartition_reflection, signedScalarPartition_reflection]
  have hc_pos : (0 : ℤ) < c := Nat.cast_pos.mpr hc
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (c : ℤ) * d i < 0) =
      Finset.univ.filter fun i : Fin m ↦ d i < 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ neg_of_mul_neg_right h (le_of_lt hc_pos), fun h ↦ mul_neg_of_pos_of_neg hc_pos h⟩
  rw [hfilt]
  have hsum : (c : ℤ) * s +
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ d i < 0), (c : ℤ) * d i =
      (c : ℤ) * (s + ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ d i < 0), d i) := by
    rw [← Finset.mul_sum, mul_add]
  have hfun : (fun i : Fin m ↦ ((c : ℤ) * d i).natAbs) = fun i ↦ c * (d i).natAbs := by
    ext i; rw [Int.natAbs_mul, Int.natAbs_natCast]
  rw [hsum, hfun, scalarPartition_def, scalarPartition_def, linearDenumerant_scale hc]

/-- When all generators `d i` are positive and `s < 0`, `signedScalarPartition d s = 0`. -/
theorem signedScalarPartition_of_neg_of_pos {m : ℕ} {d : Fin m → ℤ} (hd : ∀ i, 0 < d i)
    {s : ℤ} (hs : s < 0) :
    signedScalarPartition d s = 0 := by
  rw [signedScalarPartition_of_nonneg fun i ↦ le_of_lt (hd i)]
  simp [hs]

end ScalarPartition

/-! ### Section 1.2: Vector and Double Partition Functions -/

section VectorPartition

/-- Solution set $\{ \mathbf{x} \in \mathbb{N}^m : \mathbf{D}\mathbf{x} = \mathbf{s} \}$ of the
vector partition problem. -/
def vectorPartitionSet {l m : ℕ} (D : Matrix (Fin l) (Fin m) ℕ) (s : Fin l → ℤ) :
    Set (Fin m → ℕ) :=
  {x | (D.map Nat.cast).IsNonnegInhomogSystemSol s x}

/-- Membership characterization for `vectorPartitionSet`. -/
@[simp, grind =]
theorem mem_vectorPartitionSet_iff {l m : ℕ} {D : Matrix (Fin l) (Fin m) ℕ} {s : Fin l → ℤ}
    {x : Fin m → ℕ} :
    x ∈ vectorPartitionSet D s ↔ ∀ k, ∑ i, (D k i : ℤ) * (x i : ℤ) = s k := by
  rw [vectorPartitionSet, Set.mem_ofPred_eq, Matrix.isNonnegInhomogSystemSol_iff]
  simp only [Matrix.map_apply]

/-- If any target coordinate `s k` is negative, `vectorPartitionSet D s` is empty. -/
theorem vectorPartitionSet_eq_empty_of_neg {l m : ℕ} (D : Matrix (Fin l) (Fin m) ℕ)
    {s : Fin l → ℤ} {k : Fin l} (hk : s k < 0) :
    vectorPartitionSet D s = ∅ := by
  ext x
  simp only [mem_vectorPartitionSet_iff, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hnn : 0 ≤ ∑ i, (D k i : ℤ) * (x i : ℤ) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have := hx k
  omega

/-- When every column `i` of `D` has at least one strictly positive entry, `vectorPartitionSet D s`
is finite for every target `s : Fin l → ℤ`. -/
theorem finite_vectorPartitionSet {l m : ℕ} {D : Matrix (Fin l) (Fin m) ℕ}
    (hcol : ∀ i : Fin m, ∃ k : Fin l, 0 < D k i) (s : Fin l → ℤ) :
    (vectorPartitionSet D s).Finite := by
  by_cases hneg : ∃ k, s k < 0
  · obtain ⟨k, hk⟩ := hneg
    rw [vectorPartitionSet_eq_empty_of_neg D hk]
    exact Set.finite_empty
  · push Not at hneg
    let B : Fin m → ℕ := fun i ↦
      let k := (hcol i).choose
      (s k).toNat / D k i + 1
    refine Set.Finite.subset (Finset.finite_toSet (Fintype.piFinset fun i ↦ Finset.range (B i))) ?_
    intro x hx
    rw [mem_vectorPartitionSet_iff] at hx
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    let k := (hcol i).choose
    have hk_pos : 0 < D k i := (hcol i).choose_spec
    have hle : (D k i : ℤ) * (x i : ℤ) ≤ s k := hx k ▸ Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ i)
    have hle_nat : D k i * x i ≤ (s k).toNat := by
      rw [← Int.toNat_of_nonneg (hneg k)] at hle
      exact_mod_cast hle
    have hdiv : x i ≤ (s k).toNat / D k i :=
      (Nat.le_div_iff_mul_le hk_pos).mpr (by rwa [Nat.mul_comm])
    exact Nat.lt_succ_of_le hdiv

/-- Vector partition function $W(\mathbf{s}, \mathbf{D})$ counting nonnegative integer solutions
$\mathbf{x} \in \mathbb{N}^m$ to $\mathbf{D}\mathbf{x} = \mathbf{s}$. -/
noncomputable def vectorPartition {l m : ℕ} (D : Matrix (Fin l) (Fin m) ℕ) (s : Fin l → ℤ) : ℕ :=
  (vectorPartitionSet D s).ncard

/-- Definitional expansion of `vectorPartition`. -/
theorem vectorPartition_def {l m : ℕ} (D : Matrix (Fin l) (Fin m) ℕ) (s : Fin l → ℤ) :
    vectorPartition D s = (vectorPartitionSet D s).ncard := rfl

/-- If any target coordinate `s k` is negative, `vectorPartition D s = 0`. -/
theorem vectorPartition_of_neg {l m : ℕ} (D : Matrix (Fin l) (Fin m) ℕ)
    {s : Fin l → ℤ} {k : Fin l} (hk : s k < 0) :
    vectorPartition D s = 0 := by
  rw [vectorPartition_def, vectorPartitionSet_eq_empty_of_neg D hk, Set.ncard_empty]

/-- For a single-row matrix ($l = 1$), `vectorPartition` reduces to `scalarPartition`. -/
theorem vectorPartition_fin_one {m : ℕ} (d : Fin m → ℕ) (s : ℤ) :
    vectorPartition (Matrix.of fun (_ : Fin 1) ↦ d) (fun _ ↦ s) = scalarPartition d s := by
  rw [vectorPartition_def, scalarPartition_def, Nat.linearDenumerant_def]
  congr 1
  ext x
  simp [mem_vectorPartitionSet_iff, Nat.mem_linearDenumerantSet_iff]

/-- Double partition function $W(\mathbf{s}, \mathbf{D})$ for a $2 \times m$ nonnegative integer
generator matrix $\mathbf{D}$ and target $\mathbf{s} = (r, \rho)^T \in \mathbb{Z}^2$. -/
noncomputable def doublePartition {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) : ℕ :=
  vectorPartition D s

/-- Definitional expansion of `doublePartition`. -/
theorem doublePartition_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) :
    doublePartition D s = vectorPartition D s := rfl

end VectorPartition

/-! ### Section 2 & 3: Cayley and Generalized Column-Reduction Operators -/

section CayleyAndGeneral

/-- $2 \times 2$ column determinant $\det \begin{pmatrix} u_0 & v_0 \\ u_1 & v_1 \end{pmatrix} =
u_0 v_1 - u_1 v_0$. -/
def cayleyDet2x2 (u v : Fin 2 → ℤ) : ℤ :=
  u 0 * v 1 - u 1 * v 0

/-- `cayleyDet2x2` equals the matrix determinant of the $2 \times 2$ matrix with columns `u, v`. -/
theorem cayleyDet2x2_eq_det (u v : Fin 2 → ℤ) :
    cayleyDet2x2 u v = (Matrix.of fun k (j : Fin 2) ↦ if j = 0 then u k else v k).det := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, ↓reduceIte, one_ne_zero, cayleyDet2x2]
  ring

/-- Skew-symmetry of `cayleyDet2x2`. -/
theorem cayleyDet2x2_swap (u v : Fin 2 → ℤ) :
    cayleyDet2x2 v u = -cayleyDet2x2 u v := by
  simp only [cayleyDet2x2]; ring

/-- Cayley reduced scalar target $L_i = r\beta_i - b_i\rho = \mathcal{D}_{i0}$. -/
def cayleyTarget {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) (i : Fin m) : ℤ :=
  cayleyDet2x2 s (fun k ↦ (D k i : ℤ))

/-- Explicit coordinate formula $L_i = s_0 D_{1,i} - D_{0,i} s_1$ for `cayleyTarget`. -/
theorem cayleyTarget_eq {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) (i : Fin m) :
    cayleyTarget D s i = s 0 * (D 1 i : ℤ) - (D 0 i : ℤ) * s 1 := by
  simp only [cayleyTarget, cayleyDet2x2]; ring

/-- Cayley reduced generator vector $\mathbf{d}_i = (d_{ij})_{j \ne i}$ with
$d_{ij} = b_j\beta_i - b_i\beta_j = \mathcal{D}_{ij}$. -/
def cayleyGenVec {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    {j : Fin m // j ≠ i} → ℤ :=
  fun j ↦ cayleyDet2x2 (fun k ↦ (D k j.1 : ℤ)) (fun k ↦ (D k i : ℤ))

/-- Explicit coordinate formula $d_{ij} = D_{0,j} D_{1,i} - D_{0,i} D_{1,j}$ for
`cayleyGenVec`. -/
theorem cayleyGenVec_apply {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (j : {j : Fin m // j ≠ i}) :
    cayleyGenVec D i j = (D 0 j.1 : ℤ) * (D 1 i : ℤ) - (D 0 i : ℤ) * (D 1 j.1 : ℤ) := by
  simp only [cayleyGenVec, cayleyDet2x2]; ring

/-- Compact Cayley column contribution $W^2_i(\mathbf{s}) = W(L_i, \mathbf{d}_i)$. -/
noncomputable def cayleyTerm {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) (i : Fin m) :
    ℤ :=
  signedScalarPartition (cayleyGenVec D i) (cayleyTarget D s i)

/-- Pairwise linear independence (noncollinearity) of columns of `D`: $d_{ij} \ne 0$ for all
$j \ne i$. -/
def IsPairwiseNoncollinear {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) : Prop :=
  ∀ (i : Fin m) (j : {j : Fin m // j ≠ i}), cayleyGenVec D i j ≠ 0

/-- Classical Cayley applicability conditions (, lines 326–334):
pairwise noncollinear columns, $b_i > 0$, $\beta_i > 0$, $\gcd(b_i, \beta_i) = 1$, and
$\beta_i < \rho + 2$ for every column $i$. -/
def IsCayleyApplicable {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) : Prop :=
  IsPairwiseNoncollinear D ∧
    ∀ i : Fin m,
      0 < D 0 i ∧ 0 < D 1 i ∧ Nat.Coprime (D 0 i) (D 1 i) ∧ (D 1 i : ℤ) < s 1 + 2

/-- Horizontal exponent shift $j_x(\mathbf{K}') = \mathbf{K}' \cdot \mathbf{b}'_i -
b_i \lfloor (\mathbf{K}' \cdot \boldsymbol{\beta}'_i) / \beta_i \rfloor$. -/
def coeffShiftX {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (K : {j : Fin m // j ≠ i} → ℕ) : ℤ :=
  (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ)) -
    (D 0 i : ℤ) * (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ)

/-- Vertical residue shift $j_y(\mathbf{K}') = (\mathbf{K}' \cdot \boldsymbol{\beta}'_i)
\bmod \beta_i$. -/
def coeffShiftY {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (K : {j : Fin m // j ≠ i} → ℕ) : ℤ :=
  (((∑ j, K j * D 1 j.1) % D 1 i : ℕ) : ℤ)

/-- Lower summation bound $N_i^- \le \min_{\mathbf{K}'} j_x(\mathbf{K}')$. -/
def coeffMin {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) : ℤ :=
  -((D 0 i : ℤ) * ((((D 1 i - 1) * ∑ j : {j : Fin m // j ≠ i}, D 1 j.1) / D 1 i : ℕ) : ℤ))

/-- Upper summation bound $N_i^+ = (\beta_i - 1) |\mathbf{b}'_i|$. -/
def coeffMax {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) : ℤ :=
  ((D 1 i - 1 : ℕ) : ℤ) * ∑ j : {j : Fin m // j ≠ i}, (D 0 j.1 : ℤ)

/-- Every box vector `K` (`∀ j, K j < D 1 i`) satisfies `coeffMin D i ≤ coeffShiftX D i K` and
`coeffShiftX D i K ≤ coeffMax D i`. -/
theorem coeffShiftX_mem_Icc {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    {K : {j : Fin m // j ≠ i} → ℕ} (hK : ∀ j, K j ≤ D 1 i - 1) :
    coeffShiftX D i K ∈ Finset.Icc (coeffMin D i) (coeffMax D i) := by
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hsum_beta : ∑ j, K j * D 1 j.1 ≤ (D 1 i - 1) * ∑ j : {j : Fin m // j ≠ i}, D 1 j.1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (hK j)
    have hdiv : (∑ j, K j * D 1 j.1) / D 1 i ≤
        ((D 1 i - 1) * ∑ j : {j : Fin m // j ≠ i}, D 1 j.1) / D 1 i :=
      Nat.div_le_div_right hsum_beta
    have hnn : (0 : ℤ) ≤ ∑ j, (K j : ℤ) * (D 0 j.1 : ℤ) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hdiv_z : (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ) ≤
        ((((D 1 i - 1) * ∑ j : {j : Fin m // j ≠ i}, D 1 j.1) / D 1 i : ℕ) : ℤ) := by
      exact_mod_cast hdiv
    have hmul : (D 0 i : ℤ) * (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ) ≤
        (D 0 i : ℤ) *
          ((((D 1 i - 1) * ∑ j : {j : Fin m // j ≠ i}, D 1 j.1) / D 1 i : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hdiv_z (Nat.cast_nonneg _)
    dsimp only [coeffMin, coeffShiftX]
    linarith
  · have hsum_b : ∑ j, (K j : ℤ) * (D 0 j.1 : ℤ) ≤
        ((D 1 i - 1 : ℕ) : ℤ) * ∑ j : {j : Fin m // j ≠ i}, (D 0 j.1 : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK j) (Nat.cast_nonneg _)
    have hnonneg : (0 : ℤ) ≤ (D 0 i : ℤ) * (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    dsimp only [coeffMax, coeffShiftX]
    linarith

/-- When `0 < D 1 i`, `coeffShiftY D i K` lies in `[0, D 1 i)`. -/
theorem coeffShiftY_nonneg_and_lt {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m}
    (hβ : 0 < D 1 i) (K : {j : Fin m // j ≠ i} → ℕ) :
    0 ≤ coeffShiftY D i K ∧ coeffShiftY D i K < (D 1 i : ℤ) :=
  ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _ hβ)⟩

/-- Integer expansion coefficient $a_{i, j_x, j_y}$ counting box vectors
$\mathbf{K}' \in \{0, \dots, \beta_i - 1\}^{\{j \ne i\}}$ with $j_x(\mathbf{K}') = j_x$ and
$j_y(\mathbf{K}') = j_y$. -/
def expansionCoeff {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) (jx jy : ℤ) : ℕ :=
  ((Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)).filter
    fun K ↦ coeffShiftX D i K = jx ∧ coeffShiftY D i K = jy).card

/-- Sum of `expansionCoeff D i jx jy` over `(jx, jy) ∈ [coeffMin D i, coeffMax D i] × [0, β_i)`
equals $\beta_i^{m-1}$. -/
theorem sum_expansionCoeff_eq_pow {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) {i : Fin m}
    (hβ : 0 < D 1 i) :
    ∑ jx ∈ Finset.Icc (coeffMin D i) (coeffMax D i),
      ∑ jy ∈ Finset.range (D 1 i), expansionCoeff D i jx jy = (D 1 i) ^ (m - 1) := by
  let box := Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)
  let target : Finset (ℤ × ℕ) :=
    Finset.Icc (coeffMin D i) (coeffMax D i) ×ˢ Finset.range (D 1 i)
  have hmaps : ∀ K ∈ box, (coeffShiftX D i K, (∑ j, K j * D 1 j.1) % D 1 i) ∈ target := by
    intro K hK
    rw [Finset.mem_product]
    have hK_le : ∀ j, K j ≤ D 1 i - 1 := fun j ↦
      Nat.le_sub_one_of_lt (Finset.mem_range.mp (Fintype.mem_piFinset.mp hK j))
    exact ⟨coeffShiftX_mem_Icc D i hK_le, Finset.mem_range.mpr (Nat.mod_lt _ hβ)⟩
  have hcard : box.card = ∑ p ∈ target,
      (box.filter fun K ↦ (coeffShiftX D i K, (∑ j, K j * D 1 j.1) % D 1 i) = p).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.sum_product] at hcard
  have hbox_card : box.card = (D 1 i) ^ (m - 1) := by
    simp [box, Fintype.card_piFinset, Fintype.card_subtype_compl]
  rw [← hbox_card, hcard]
  refine Finset.sum_congr rfl fun jx _ ↦ Finset.sum_congr rfl fun jy _ ↦ ?_
  dsimp only [expansionCoeff]
  congr 2
  ext K
  simp only [Prod.mk.injEq, coeffShiftY, Nat.cast_inj]

/-- Shifted integer scalar target $r - j_x - b_i (\rho - j_y) / \beta_i =
\det \{ (\mathbf{s} - \mathbf{j}) / \beta_i, \mathbf{c}_i \}$ for $j_y \equiv \rho
\pmod{\beta_i}$. -/
def generalColumnArg (b β r ρ jx jy : ℤ) : ℤ :=
  r - jx - b * ((ρ - jy) / β)

/-- Generalized column contribution $\bar{W}^2_i(\mathbf{s})$ for column `i`. -/
noncomputable def generalTerm {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ) (i : Fin m) :
    ℤ :=
  let jy := s 1 % (D 1 i : ℤ)
  ∑ jx ∈ Finset.Icc (coeffMin D i) (coeffMax D i),
    (expansionCoeff D i jx jy : ℤ) *
      signedScalarPartition (cayleyGenVec D i)
        (generalColumnArg (D 0 i) (D 1 i) (s 0) (s 1) jx jy)

/-- Kronecker-delta double-sum formulation of `generalTerm`. -/
theorem generalTerm_eq_sum_delta {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ)
    {i : Fin m} (hβ : 0 < D 1 i) :
    generalTerm D s i =
      ∑ jx ∈ Finset.Icc (coeffMin D i) (coeffMax D i),
        ∑ jy ∈ Finset.range (D 1 i),
          (if (jy : ℤ) = s 1 % (D 1 i : ℤ) then
            (expansionCoeff D i jx jy : ℤ) *
              signedScalarPartition (cayleyGenVec D i)
                (generalColumnArg (D 0 i) (D 1 i) (s 0) (s 1) jx jy)
          else 0) := by
  dsimp only [generalTerm]
  refine Finset.sum_congr rfl fun jx _ ↦ ?_
  have hβ_pos : (0 : ℤ) < D 1 i := Nat.cast_pos.mpr hβ
  have hmod_lt : (s 1 % (D 1 i : ℤ)).toNat < D 1 i := by
    have hlt := Int.emod_lt_of_pos (s 1) hβ_pos
    have hnn := Int.emod_nonneg (s 1) (ne_of_gt hβ_pos)
    omega
  have hmod_eq : ((s 1 % (D 1 i : ℤ)).toNat : ℤ) = s 1 % (D 1 i : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hβ_pos))
  rw [Finset.sum_eq_single ((s 1 % (D 1 i : ℤ)).toNat)]
  · simp [hmod_eq]
  · intro jy _ hne
    have hne' : (jy : ℤ) ≠ s 1 % (D 1 i : ℤ) := fun h ↦ hne (by omega)
    simp [hne']
  · intro hnotmem
    exact absurd (Finset.mem_range.mpr hmod_lt) hnotmem

end CayleyAndGeneral

end Papers.arxiv_2310_00538
