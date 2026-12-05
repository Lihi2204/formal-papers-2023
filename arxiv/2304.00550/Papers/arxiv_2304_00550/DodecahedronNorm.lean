module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil A. Ilyukhin,
   "The Fermat-Torricelli problem in normed spaces", arXiv:2304.00550 (v1),
   https://arxiv.org/abs/2304.00550. Original paper copyright (c) 2023 Daniil A. Ilyukhin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2304_00550.Faces

/-!
# Regular Dodecahedron Normed Space and Three-Point Non-Uniqueness

Formalization of the regular dodecahedron normed space and the existence of a non-unique
three-point Fermat--Torricelli locus from Section 4 of Daniil A. Ilyukhin,
"The Fermat--Torricelli problem in normed spaces" (`arXiv:2304.00550v1`), under standard Lean
axioms:

* **Regular dodecahedron normed space (`DodecahedronSpace`)**: `ℝ³` endowed with the polyhedral
  norm whose closed unit ball is the intersection of the twelve half-spaces
  `{x | |dodecahedronNormal k x| ≤ 1}` (`k : Fin 6`), using Mathlib's `Real.goldenRatio`.
* **Geometric facet-normal certifications (`norm_dodecahedronNormalDual_eq_one`,
  `dodecahedronNormal_euclidSq_eq`)**: each of the six opposite facet-normal pairs attains dual
  operator norm `1` and has identical Euclidean squared norm `1 + Real.goldenRatio ^ 2`.
* **Non-uniqueness for three points (`exists_not_subsingleton_fermatTorricelli_dodecahedron_three`,
  `exists_injective_not_subsingleton_fermatTorricelli_dodecahedron_three`,
  `exists_not_subsingleton_fermatTorricelliFinset_dodecahedron_three`)**: explicit three-point
  configuration supported on three mutually orthogonal edges of the regular dodecahedron whose
  Fermat--Torricelli locus contains a non-degenerate segment.
-/

public section

namespace Papers.arxiv_2304_00550

open NormedSpace

/-! ### 1. Regular Dodecahedron Normed Space -/

section DodecahedronNorm

private lemma inv_goldenRatio_sq :
    Real.goldenRatio⁻¹ ^ 2 = 1 - Real.goldenRatio⁻¹ := by
  rw [Real.inv_goldenRatio, neg_sq, Real.goldenConj_sq]
  ring

private lemma inv_goldenRatio_pos : 0 < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

private lemma inv_goldenRatio_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma goldenRatio_mul_inv : Real.goldenRatio * Real.goldenRatio⁻¹ = 1 :=
  mul_inv_cancel₀ Real.goldenRatio_ne_zero

/-- Three-dimensional real vector space equipped with the regular dodecahedron norm. -/
@[ext]
structure DodecahedronSpace where
  /-- Coordinate vector in `Fin 3 → ℝ`. -/
  toVec : Fin 3 → ℝ

/-- Coordinate formula for the `k`-th facet normal of `DodecahedronSpace`. -/
@[expose] noncomputable def dodecahedronNormalFun (k : Fin 6) (x : DodecahedronSpace) : ℝ :=
  match k with
  | 0 => x.toVec 1 + Real.goldenRatio * x.toVec 2
  | 1 => -x.toVec 1 + Real.goldenRatio * x.toVec 2
  | 2 => x.toVec 0 + Real.goldenRatio * x.toVec 1
  | 3 => -x.toVec 0 + Real.goldenRatio * x.toVec 1
  | 4 => Real.goldenRatio * x.toVec 0 + x.toVec 2
  | 5 => Real.goldenRatio * x.toVec 0 - x.toVec 2

/-- Polyhedral norm function on `DodecahedronSpace`. -/
@[expose] noncomputable def dodecahedronNormFun (x : DodecahedronSpace) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun k : Fin 6 ↦ |dodecahedronNormalFun k x|

lemma abs_dodecahedronNormalFun_le (k : Fin 6) (x : DodecahedronSpace) :
    |dodecahedronNormalFun k x| ≤ dodecahedronNormFun x :=
  Finset.le_sup' (fun j : Fin 6 ↦ |dodecahedronNormalFun j x|) (Finset.mem_univ k)

lemma dodecahedronNormFun_eq_zero_iff (x : DodecahedronSpace) :
    dodecahedronNormFun x = 0 ↔ x = ⟨0⟩ := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hk0 : ∀ k : Fin 6, dodecahedronNormalFun k x = 0 := fun k ↦
      abs_eq_zero.mp (le_antisymm (h0 ▸ abs_dodecahedronNormalFun_le k x) (abs_nonneg _))
    ext c; fin_cases c
    · have h2 := hk0 2; have h3 := hk0 3; dsimp [dodecahedronNormalFun] at h2 h3 ⊢; linarith
    · have h0' := hk0 0; have h1 := hk0 1; dsimp [dodecahedronNormalFun] at h0' h1 ⊢; linarith
    · have h4 := hk0 4; have h5 := hk0 5; dsimp [dodecahedronNormalFun] at h4 h5 ⊢; linarith
  · subst h0
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by
      fin_cases k <;> simp [dodecahedronNormalFun]) ?_
    have h0 := abs_dodecahedronNormalFun_le 0 ⟨0⟩
    simpa [dodecahedronNormalFun] using h0

lemma dodecahedronNormFun_add_le (x y : DodecahedronSpace) :
    dodecahedronNormFun ⟨x.toVec + y.toVec⟩ ≤ dodecahedronNormFun x + dodecahedronNormFun y := by
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hlin : dodecahedronNormalFun k ⟨x.toVec + y.toVec⟩ =
      dodecahedronNormalFun k x + dodecahedronNormalFun k y := by
    fin_cases k <;> dsimp [dodecahedronNormalFun] <;> ring
  rw [hlin]
  exact (abs_add_le _ _).trans
    (add_le_add (abs_dodecahedronNormalFun_le k x) (abs_dodecahedronNormalFun_le k y))

lemma dodecahedronNormFun_neg (x : DodecahedronSpace) :
    dodecahedronNormFun ⟨-x.toVec⟩ = dodecahedronNormFun x := by
  have heq : (fun k : Fin 6 ↦ |dodecahedronNormalFun k ⟨-x.toVec⟩|) =
      (fun k : Fin 6 ↦ |dodecahedronNormalFun k x|) := by
    funext k
    have hlin : dodecahedronNormalFun k ⟨-x.toVec⟩ = -dodecahedronNormalFun k x := by
      fin_cases k <;> dsimp [dodecahedronNormalFun] <;> ring
    rw [hlin, abs_neg]
  simp [dodecahedronNormFun, heq]

instance : AddCommGroup DodecahedronSpace where
  zero := ⟨0⟩
  add x y := ⟨x.toVec + y.toVec⟩
  neg x := ⟨-x.toVec⟩
  sub x y := ⟨x.toVec - y.toVec⟩
  nsmul n x := ⟨n • x.toVec⟩
  zsmul z x := ⟨z • x.toVec⟩
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  nsmul_zero x := by ext i; exact zero_smul ℕ (x.toVec i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.toVec i) n
  zsmul_zero' x := by ext i; exact zero_smul ℤ (x.toVec i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.toVec i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.toVec i)
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  add_comm a b := by ext i; exact add_comm _ _
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg _ _

noncomputable instance : SeminormedAddCommGroup DodecahedronSpace :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := dodecahedronNormFun
      map_zero' := (dodecahedronNormFun_eq_zero_iff 0).mpr rfl
      add_le' := fun x y ↦ dodecahedronNormFun_add_le x y
      neg' := fun x ↦ dodecahedronNormFun_neg x }

noncomputable instance : NormedAddCommGroup DodecahedronSpace :=
  NormedAddCommGroup.ofSeparation fun x hx ↦ (dodecahedronNormFun_eq_zero_iff x).mp hx

noncomputable instance : NormedSpace ℝ DodecahedronSpace where
  smul r x := ⟨r • x.toVec⟩
  one_smul a := by ext i; exact one_smul ℝ (a.toVec i)
  mul_smul r s a := by ext i; exact mul_smul r s (a.toVec i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r a b := by ext i; exact smul_add r (a.toVec i) (b.toVec i)
  add_smul r s a := by ext i; exact add_smul r s (a.toVec i)
  zero_smul a := by ext i; exact zero_smul ℝ (a.toVec i)
  norm_smul_le r x := by
    change dodecahedronNormFun ⟨r • x.toVec⟩ ≤ ‖r‖ * dodecahedronNormFun x
    rw [Real.norm_eq_abs]
    refine Finset.sup'_le _ _ fun k _ ↦ ?_
    have hlin : dodecahedronNormalFun k ⟨r • x.toVec⟩ = r * dodecahedronNormalFun k x := by
      fin_cases k <;> dsimp [dodecahedronNormalFun] <;> ring
    rw [hlin, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_dodecahedronNormalFun_le k x) (abs_nonneg r)

@[simp] theorem zero_toVec : (0 : DodecahedronSpace).toVec = 0 := rfl
@[simp] theorem add_toVec (x y : DodecahedronSpace) : (x + y).toVec = x.toVec + y.toVec := rfl
@[simp] theorem neg_toVec (x : DodecahedronSpace) : (-x).toVec = -x.toVec := rfl
@[simp] theorem sub_toVec (x y : DodecahedronSpace) : (x - y).toVec = x.toVec - y.toVec := rfl
@[simp] theorem smul_toVec (r : ℝ) (x : DodecahedronSpace) : (r • x).toVec = r • x.toVec := rfl

/-- The six pairs of opposite facet normal functionals defining the regular dodecahedron norm. -/
@[expose] noncomputable def dodecahedronNormal (k : Fin 6) : DodecahedronSpace →ₗ[ℝ] ℝ where
  toFun := dodecahedronNormalFun k
  map_add' x y := by
    fin_cases k <;>
      simp only [dodecahedronNormalFun, add_toVec, Pi.add_apply] <;>
      ring
  map_smul' r x := by
    fin_cases k <;>
      simp only [dodecahedronNormalFun, smul_toVec, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;>
      ring

@[simp] theorem dodecahedronNormal_zero (x : DodecahedronSpace) :
    dodecahedronNormal 0 x = x.toVec 1 + Real.goldenRatio * x.toVec 2 := rfl
@[simp] theorem dodecahedronNormal_one (x : DodecahedronSpace) :
    dodecahedronNormal 1 x = -x.toVec 1 + Real.goldenRatio * x.toVec 2 := rfl
@[simp] theorem dodecahedronNormal_two (x : DodecahedronSpace) :
    dodecahedronNormal 2 x = x.toVec 0 + Real.goldenRatio * x.toVec 1 := rfl
@[simp] theorem dodecahedronNormal_three (x : DodecahedronSpace) :
    dodecahedronNormal 3 x = -x.toVec 0 + Real.goldenRatio * x.toVec 1 := rfl
@[simp] theorem dodecahedronNormal_four (x : DodecahedronSpace) :
    dodecahedronNormal 4 x = Real.goldenRatio * x.toVec 0 + x.toVec 2 := rfl
@[simp] theorem dodecahedronNormal_five (x : DodecahedronSpace) :
    dodecahedronNormal 5 x = Real.goldenRatio * x.toVec 0 - x.toVec 2 := rfl

/-- Explicit supremum formula for the norm on `DodecahedronSpace`. -/
theorem norm_dodecahedronSpace_def (x : DodecahedronSpace) :
    ‖x‖ = Finset.sup' Finset.univ Finset.univ_nonempty fun k : Fin 6 ↦ |dodecahedronNormal k x| :=
  rfl

/-- Each facet normal is bounded in absolute value by the norm on `DodecahedronSpace`. -/
theorem abs_dodecahedronNormal_le_norm (k : Fin 6) (x : DodecahedronSpace) :
    |dodecahedronNormal k x| ≤ ‖x‖ :=
  abs_dodecahedronNormalFun_le k x

/-- Coordinate linear equivalence between `DodecahedronSpace` and `Fin 3 → ℝ`. -/
@[expose] def dodecahedronLinearEquiv : DodecahedronSpace ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := DodecahedronSpace.toVec
  invFun := DodecahedronSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ DodecahedronSpace :=
  dodecahedronLinearEquiv.symm.finiteDimensional

/-- `DodecahedronSpace` has `ℝ`-dimension `3`. -/
theorem finrank_dodecahedronSpace : Module.finrank ℝ DodecahedronSpace = 3 :=
  dodecahedronLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℝ)

/-- A point `x : DodecahedronSpace` lies in the closed unit ball if and only if
`|dodecahedronNormal k x| ≤ 1` for every `k : Fin 6`. -/
theorem norm_dodecahedronSpace_le_one_iff {x : DodecahedronSpace} :
    ‖x‖ ≤ 1 ↔ ∀ k : Fin 6, |dodecahedronNormal k x| ≤ 1 := by
  rw [norm_dodecahedronSpace_def, Finset.sup'_le_iff]
  exact ⟨fun h k ↦ h k (Finset.mem_univ k), fun h k _ ↦ h k⟩

/-- Continuous dual functional corresponding to the `k`-th facet normal of `DodecahedronSpace`. -/
@[expose] noncomputable def dodecahedronNormalDual (k : Fin 6) : StrongDual ℝ DodecahedronSpace :=
  (dodecahedronNormal k).mkContinuous 1 fun x ↦ by
    rw [Real.norm_eq_abs, one_mul]
    exact abs_dodecahedronNormal_le_norm k x

@[simp] theorem dodecahedronNormalDual_apply (k : Fin 6) (x : DodecahedronSpace) :
    dodecahedronNormalDual k x = dodecahedronNormal k x := rfl

theorem norm_dodecahedronNormalDual_le_one (k : Fin 6) :
    ‖dodecahedronNormalDual k‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Every facet normal functional of `DodecahedronSpace` attains dual operator norm `1`. -/
theorem norm_dodecahedronNormalDual_eq_one (k : Fin 6) :
    ‖dodecahedronNormalDual k‖ = 1 := by
  refine le_antisymm (norm_dodecahedronNormalDual_le_one k) ?_
  have hle1 : Real.goldenRatio⁻¹ ≤ 1 := inv_goldenRatio_lt_one.le
  have hstep : ∀ x : DodecahedronSpace, ‖x‖ ≤ 1 → dodecahedronNormal k x = 1 →
      1 ≤ ‖dodecahedronNormalDual k‖ := fun x hx hkx ↦ by
    calc (1 : ℝ) = |dodecahedronNormalDual k x| := by
          rw [dodecahedronNormalDual_apply, hkx, abs_one]
      _ ≤ ‖dodecahedronNormalDual k‖ * ‖x‖ := (dodecahedronNormalDual k).le_opNorm x
      _ ≤ ‖dodecahedronNormalDual k‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖dodecahedronNormalDual k‖ := mul_one _
  let e0 : DodecahedronSpace := ⟨fun | 0 => Real.goldenRatio⁻¹ | 1 => 0 | 2 => 0⟩
  let e1 : DodecahedronSpace := ⟨fun | 0 => 0 | 1 => Real.goldenRatio⁻¹ | 2 => 0⟩
  let e2 : DodecahedronSpace := ⟨fun | 0 => 0 | 1 => 0 | 2 => Real.goldenRatio⁻¹⟩
  have he0 : ‖e0‖ ≤ 1 := norm_dodecahedronSpace_le_one_iff.mpr fun j ↦ by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dodecahedronNormal_zero,
        dodecahedronNormal_one, dodecahedronNormal_two, dodecahedronNormal_three,
        dodecahedronNormal_four, dodecahedronNormal_five, e0, mul_zero, add_zero,
        sub_zero, neg_zero, goldenRatio_mul_inv, abs_zero, abs_neg, abs_one,
        abs_of_pos inv_goldenRatio_pos, hle1, zero_le_one, le_rfl]
  have he1 : ‖e1‖ ≤ 1 := norm_dodecahedronSpace_le_one_iff.mpr fun j ↦ by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dodecahedronNormal_zero,
        dodecahedronNormal_one, dodecahedronNormal_two, dodecahedronNormal_three,
        dodecahedronNormal_four, dodecahedronNormal_five, e1, mul_zero, add_zero, zero_add,
        sub_zero, neg_zero, goldenRatio_mul_inv, abs_zero, abs_neg, abs_one,
        abs_of_pos inv_goldenRatio_pos, hle1, zero_le_one, le_rfl]
  have he2 : ‖e2‖ ≤ 1 := norm_dodecahedronSpace_le_one_iff.mpr fun j ↦ by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dodecahedronNormal_zero,
        dodecahedronNormal_one, dodecahedronNormal_two, dodecahedronNormal_three,
        dodecahedronNormal_four, dodecahedronNormal_five, e2, mul_zero, add_zero, zero_add,
        zero_sub, neg_zero, goldenRatio_mul_inv, abs_zero, abs_neg, abs_one,
        abs_of_pos inv_goldenRatio_pos, hle1, zero_le_one, le_rfl]
  fin_cases k
  · exact hstep e2 he2 (by
      change 0 + Real.goldenRatio * Real.goldenRatio⁻¹ = 1; rw [zero_add, goldenRatio_mul_inv])
  · exact hstep e2 he2 (by
      change -0 + Real.goldenRatio * Real.goldenRatio⁻¹ = 1
      rw [neg_zero, zero_add, goldenRatio_mul_inv])
  · exact hstep e1 he1 (by
      change 0 + Real.goldenRatio * Real.goldenRatio⁻¹ = 1; rw [zero_add, goldenRatio_mul_inv])
  · exact hstep e1 he1 (by
      change -0 + Real.goldenRatio * Real.goldenRatio⁻¹ = 1
      rw [neg_zero, zero_add, goldenRatio_mul_inv])
  · exact hstep e0 he0 (by
      change Real.goldenRatio * Real.goldenRatio⁻¹ + 0 = 1; rw [add_zero, goldenRatio_mul_inv])
  · exact hstep e0 he0 (by
      change Real.goldenRatio * Real.goldenRatio⁻¹ - 0 = 1; rw [sub_zero, goldenRatio_mul_inv])

/-- Every facet normal vector of `DodecahedronSpace` has Euclidean squared norm equal to
`1 + Real.goldenRatio ^ 2`, witnessing Euclidean regularity of the twelve icosahedral normals. -/
theorem dodecahedronNormal_euclidSq_eq (k : Fin 6) :
    ∑ c : Fin 3, (dodecahedronNormal k ⟨(Pi.single c (1 : ℝ) : Fin 3 → ℝ)⟩) ^ 2 =
      1 + Real.goldenRatio ^ 2 := by
  fin_cases k <;> simp [Fin.sum_univ_three] <;> ring

end DodecahedronNorm

/-! ### 2. Non-Uniqueness of the Fermat--Torricelli Locus for Three Points -/

section NonUniquenessThree

private noncomputable def dodecPt0 : DodecahedronSpace :=
  ⟨fun | 0 => Real.goldenRatio⁻¹ | 1 => 0 | 2 => 0⟩
private noncomputable def dodecPt1 : DodecahedronSpace :=
  ⟨fun | 0 => -Real.goldenRatio⁻¹ | 1 => 0 | 2 => 0⟩
private noncomputable def dodecPt2 : DodecahedronSpace :=
  ⟨fun | 0 => 0 | 1 => 0 | 2 => Real.goldenRatio⁻¹⟩

private noncomputable def dodecTriple : Fin 3 → DodecahedronSpace
  | 0 => dodecPt0
  | 1 => dodecPt1
  | 2 => dodecPt2

private noncomputable def dodecSegPt (t : ℝ) : DodecahedronSpace :=
  ⟨fun | 0 => t | 1 => 0 | 2 => 0⟩

private lemma dodecTriple_injective : Function.Injective dodecTriple := by
  intro i j hij
  have h0 := congrArg (fun x : DodecahedronSpace ↦ x.toVec 0) hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (simp only [dodecTriple, dodecPt0, dodecPt1, dodecPt2] at h0;
       linarith [inv_goldenRatio_pos])

private noncomputable def dodecDual0 : StrongDual ℝ DodecahedronSpace :=
  ((2 - Real.goldenRatio) / 4) • dodecahedronNormalDual 4 +
    ((2 + Real.goldenRatio) / 4) • dodecahedronNormalDual 5

private noncomputable def dodecDual1 : StrongDual ℝ DodecahedronSpace :=
  -(((2 + Real.goldenRatio) / 4) • dodecahedronNormalDual 4 +
    ((2 - Real.goldenRatio) / 4) • dodecahedronNormalDual 5)

private noncomputable def dodecDual2 : StrongDual ℝ DodecahedronSpace :=
  (1 / 2 : ℝ) • dodecahedronNormalDual 0 + (1 / 2 : ℝ) • dodecahedronNormalDual 1

private lemma dodecDual0_apply (x : DodecahedronSpace) :
    dodecDual0 x = Real.goldenRatio * x.toVec 0 - (Real.goldenRatio / 2) * x.toVec 2 := by
  simp [dodecDual0]; ring

private lemma dodecDual1_apply (x : DodecahedronSpace) :
    dodecDual1 x = -Real.goldenRatio * x.toVec 0 - (Real.goldenRatio / 2) * x.toVec 2 := by
  simp [dodecDual1]; ring

private lemma dodecDual2_apply (x : DodecahedronSpace) :
    dodecDual2 x = Real.goldenRatio * x.toVec 2 := by
  simp [dodecDual2]; ring

private lemma dodecDual_sum_eq_zero : dodecDual0 + dodecDual1 + dodecDual2 = 0 := by
  ext x
  simp only [add_apply, zero_apply, dodecDual0_apply, dodecDual1_apply, dodecDual2_apply]
  ring

private lemma norm_dodecDual0_le_one : ‖dodecDual0‖ ≤ 1 := by
  have h1 : 0 ≤ (2 - Real.goldenRatio) / 4 := by linarith [Real.goldenRatio_lt_two]
  have h2 : 0 ≤ (2 + Real.goldenRatio) / 4 := by linarith [Real.one_lt_goldenRatio]
  calc ‖dodecDual0‖
      ≤ ‖((2 - Real.goldenRatio) / 4) • dodecahedronNormalDual 4‖ +
          ‖((2 + Real.goldenRatio) / 4) • dodecahedronNormalDual 5‖ := norm_add_le _ _
    _ = ((2 - Real.goldenRatio) / 4) * ‖dodecahedronNormalDual 4‖ +
          ((2 + Real.goldenRatio) / 4) * ‖dodecahedronNormalDual 5‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    _ ≤ ((2 - Real.goldenRatio) / 4) * 1 + ((2 + Real.goldenRatio) / 4) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_dodecahedronNormalDual_le_one 4) h1)
          (mul_le_mul_of_nonneg_left (norm_dodecahedronNormalDual_le_one 5) h2)
    _ = 1 := by ring

private lemma norm_dodecDual1_le_one : ‖dodecDual1‖ ≤ 1 := by
  have h1 : 0 ≤ (2 + Real.goldenRatio) / 4 := by linarith [Real.one_lt_goldenRatio]
  have h2 : 0 ≤ (2 - Real.goldenRatio) / 4 := by linarith [Real.goldenRatio_lt_two]
  calc ‖dodecDual1‖
      = ‖((2 + Real.goldenRatio) / 4) • dodecahedronNormalDual 4 +
          ((2 - Real.goldenRatio) / 4) • dodecahedronNormalDual 5‖ := norm_neg _
    _ ≤ ‖((2 + Real.goldenRatio) / 4) • dodecahedronNormalDual 4‖ +
          ‖((2 - Real.goldenRatio) / 4) • dodecahedronNormalDual 5‖ := norm_add_le _ _
    _ = ((2 + Real.goldenRatio) / 4) * ‖dodecahedronNormalDual 4‖ +
          ((2 - Real.goldenRatio) / 4) * ‖dodecahedronNormalDual 5‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    _ ≤ ((2 + Real.goldenRatio) / 4) * 1 + ((2 - Real.goldenRatio) / 4) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_dodecahedronNormalDual_le_one 4) h1)
          (mul_le_mul_of_nonneg_left (norm_dodecahedronNormalDual_le_one 5) h2)
    _ = 1 := by ring

private lemma norm_dodecDual2_le_one : ‖dodecDual2‖ ≤ 1 := by
  calc ‖dodecDual2‖
      ≤ ‖(1 / 2 : ℝ) • dodecahedronNormalDual 0‖ +
          ‖(1 / 2 : ℝ) • dodecahedronNormalDual 1‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖dodecahedronNormalDual 0‖ +
          (1 / 2 : ℝ) * ‖dodecahedronNormalDual 1‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_dodecahedronNormalDual_le_one 0) (by norm_num))
          (mul_le_mul_of_nonneg_left (norm_dodecahedronNormalDual_le_one 1) (by norm_num))
    _ = 1 := by ring

private lemma goldenRatio_mul_inv_cube :
    Real.goldenRatio * Real.goldenRatio⁻¹ ^ 3 = 1 - Real.goldenRatio⁻¹ := by
  calc Real.goldenRatio * Real.goldenRatio⁻¹ ^ 3
      = (Real.goldenRatio * Real.goldenRatio⁻¹) * Real.goldenRatio⁻¹ ^ 2 := by ring
    _ = 1 - Real.goldenRatio⁻¹ := by rw [goldenRatio_mul_inv, one_mul, inv_goldenRatio_sq]

private lemma inv_goldenRatio_cube_le_self : Real.goldenRatio⁻¹ ^ 3 ≤ Real.goldenRatio⁻¹ := by
  have hsq : Real.goldenRatio⁻¹ ^ 2 ≤ 1 := by
    nlinarith [inv_goldenRatio_pos, inv_goldenRatio_lt_one]
  nlinarith [inv_goldenRatio_pos]

private lemma norm_dodecahedronSpace_eq_of_le (x : DodecahedronSpace) (r : ℝ)
    (hbound : ∀ k : Fin 6, -r ≤ dodecahedronNormal k x ∧ dodecahedronNormal k x ≤ r)
    {k₀ : Fin 6} (hwit : |dodecahedronNormal k₀ x| = r) : ‖x‖ = r := by
  refine le_antisymm ?_ ?_
  · rw [norm_dodecahedronSpace_def]
    exact Finset.sup'_le _ _ fun k _ ↦ abs_le.mpr (hbound k)
  · exact hwit ▸ abs_dodecahedronNormal_le_norm k₀ x

private lemma dodec_seg_norming_zero {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.goldenRatio⁻¹ ^ 3) :
    dodecDual0 (dodecPt0 - dodecSegPt t) = ‖dodecPt0 - dodecSegPt t‖ := by
  have ht_le : t ≤ Real.goldenRatio⁻¹ := ht.trans inv_goldenRatio_cube_le_self
  have hpos : 0 ≤ 1 - Real.goldenRatio * t := by
    have h1 : Real.goldenRatio * t ≤ Real.goldenRatio * Real.goldenRatio⁻¹ ^ 3 :=
      mul_le_mul_of_nonneg_left ht Real.goldenRatio_pos.le
    linarith [goldenRatio_mul_inv_cube, inv_goldenRatio_pos]
  have hval : dodecDual0 (dodecPt0 - dodecSegPt t) = 1 - Real.goldenRatio * t := by
    calc dodecDual0 (dodecPt0 - dodecSegPt t)
        = Real.goldenRatio * Real.goldenRatio⁻¹ - Real.goldenRatio * t := by
          simp [dodecDual0_apply, dodecPt0, dodecSegPt]; ring
      _ = 1 - Real.goldenRatio * t := by rw [goldenRatio_mul_inv]
  have h4eq : Real.goldenRatio * (Real.goldenRatio⁻¹ - t) = 1 - Real.goldenRatio * t := by
    calc Real.goldenRatio * (Real.goldenRatio⁻¹ - t)
        = Real.goldenRatio * Real.goldenRatio⁻¹ - Real.goldenRatio * t := by ring
      _ = 1 - Real.goldenRatio * t := by rw [goldenRatio_mul_inv]
  have hnorm : ‖dodecPt0 - dodecSegPt t‖ = 1 - Real.goldenRatio * t := by
    refine norm_dodecahedronSpace_eq_of_le _ _ (fun k ↦ ?_) (k₀ := 4) ?_
    · fin_cases k <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          dodecahedronNormal_zero, dodecahedronNormal_one, dodecahedronNormal_two,
          dodecahedronNormal_three, dodecahedronNormal_four, dodecahedronNormal_five,
          sub_toVec, dodecPt0, dodecSegPt, Pi.sub_apply, sub_zero, mul_zero, add_zero];
         constructor <;>
           nlinarith [inv_goldenRatio_pos, inv_goldenRatio_lt_one, Real.one_lt_goldenRatio])
    · have heq : dodecahedronNormal 4 (dodecPt0 - dodecSegPt t) = 1 - Real.goldenRatio * t := by
        simpa [dodecPt0, dodecSegPt] using h4eq
      rw [heq, abs_of_nonneg hpos]
  rw [hval, hnorm]

private lemma dodec_seg_norming_one {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.goldenRatio⁻¹ ^ 3) :
    dodecDual1 (dodecPt1 - dodecSegPt t) = ‖dodecPt1 - dodecSegPt t‖ := by
  have ht_le : t ≤ Real.goldenRatio⁻¹ := ht.trans inv_goldenRatio_cube_le_self
  have hpos : 0 ≤ 1 + Real.goldenRatio * t := by
    have : 0 ≤ Real.goldenRatio * t := mul_nonneg Real.goldenRatio_pos.le ht0
    linarith
  have hval : dodecDual1 (dodecPt1 - dodecSegPt t) = 1 + Real.goldenRatio * t := by
    calc dodecDual1 (dodecPt1 - dodecSegPt t)
        = Real.goldenRatio * Real.goldenRatio⁻¹ + Real.goldenRatio * t := by
          simp [dodecDual1_apply, dodecPt1, dodecSegPt]; ring
      _ = 1 + Real.goldenRatio * t := by rw [goldenRatio_mul_inv]
  have h4eq : Real.goldenRatio * (-Real.goldenRatio⁻¹ - t) = -(1 + Real.goldenRatio * t) := by
    calc Real.goldenRatio * (-Real.goldenRatio⁻¹ - t) =
          -(Real.goldenRatio * Real.goldenRatio⁻¹) - Real.goldenRatio * t := by ring
      _ = -(1 + Real.goldenRatio * t) := by rw [goldenRatio_mul_inv]; ring
  have hnorm : ‖dodecPt1 - dodecSegPt t‖ = 1 + Real.goldenRatio * t := by
    refine norm_dodecahedronSpace_eq_of_le _ _ (fun k ↦ ?_) (k₀ := 4) ?_
    · fin_cases k <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          dodecahedronNormal_zero, dodecahedronNormal_one, dodecahedronNormal_two,
          dodecahedronNormal_three, dodecahedronNormal_four, dodecahedronNormal_five,
          sub_toVec, dodecPt1, dodecSegPt, Pi.sub_apply, sub_zero, mul_zero, add_zero];
         constructor <;>
           nlinarith [inv_goldenRatio_pos, inv_goldenRatio_lt_one, Real.one_lt_goldenRatio])
    · have heq : dodecahedronNormal 4 (dodecPt1 - dodecSegPt t) = -(1 + Real.goldenRatio * t) := by
        simpa [dodecPt1, dodecSegPt] using h4eq
      rw [heq, abs_neg, abs_of_nonneg hpos]
  rw [hval, hnorm]

private lemma dodec_seg_norming_two {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.goldenRatio⁻¹ ^ 3) :
    dodecDual2 (dodecPt2 - dodecSegPt t) = ‖dodecPt2 - dodecSegPt t‖ := by
  have hval : dodecDual2 (dodecPt2 - dodecSegPt t) = 1 := by
    calc dodecDual2 (dodecPt2 - dodecSegPt t) = Real.goldenRatio * Real.goldenRatio⁻¹ := by
          simp [dodecDual2_apply, dodecPt2, dodecSegPt]
      _ = 1 := goldenRatio_mul_inv
  have hgt : Real.goldenRatio * t + Real.goldenRatio⁻¹ ≤ 1 := by
    have h1 : Real.goldenRatio * t ≤ Real.goldenRatio * Real.goldenRatio⁻¹ ^ 3 :=
      mul_le_mul_of_nonneg_left ht Real.goldenRatio_pos.le
    linarith [goldenRatio_mul_inv_cube]
  have ht1 : t ≤ 1 := ht.trans (pow_le_one₀ inv_goldenRatio_pos.le inv_goldenRatio_lt_one.le)
  have hnorm : ‖dodecPt2 - dodecSegPt t‖ = 1 := by
    refine norm_dodecahedronSpace_eq_of_le _ _ (fun k ↦ ?_) (k₀ := 0) ?_
    · fin_cases k <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          dodecahedronNormal_zero, dodecahedronNormal_one, dodecahedronNormal_two,
          dodecahedronNormal_three, dodecahedronNormal_four, dodecahedronNormal_five,
          sub_toVec, dodecPt2, dodecSegPt, Pi.sub_apply, sub_zero, zero_sub,
          mul_zero, add_zero, neg_zero];
         constructor <;>
           nlinarith [Real.one_lt_goldenRatio, inv_goldenRatio_pos, goldenRatio_mul_inv])
    · have heq : dodecahedronNormal 0 (dodecPt2 - dodecSegPt t) = 1 := by
        simp only [dodecahedronNormal_zero, sub_toVec, Pi.sub_apply, dodecPt2, dodecSegPt,
          sub_zero, zero_add, goldenRatio_mul_inv]
      rw [heq, abs_one]
  rw [hval, hnorm]

private lemma dodecSegPt_mem_fermatTorricelliSet {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.goldenRatio⁻¹ ^ 3) :
    dodecSegPt t ∈ fermatTorricelliSet dodecTriple := by
  let ψ : Fin 3 → StrongDual ℝ DodecahedronSpace := ![dodecDual0, dodecDual1, dodecDual2]
  refine mem_fermatTorricelliSet_of_norming (φ := ψ) ?_ ?_ ?_
  · intro i; fin_cases i
    · exact norm_dodecDual0_le_one
    · exact norm_dodecDual1_le_one
    · exact norm_dodecDual2_le_one
  · intro i; fin_cases i
    · exact dodec_seg_norming_zero ht0 ht
    · exact dodec_seg_norming_one ht0 ht
    · exact dodec_seg_norming_two ht0 ht
  · simp [Fin.sum_univ_three, ψ, dodecDual_sum_eq_zero]

/-- In `DodecahedronSpace`, there exists an injective three-point family whose Fermat--Torricelli
locus is not a subsingleton. -/
theorem exists_injective_not_subsingleton_fermatTorricelli_dodecahedron_three :
    ∃ p : Fin 3 → DodecahedronSpace,
      Function.Injective p ∧ ¬ (fermatTorricelliSet p).Subsingleton := by
  refine ⟨dodecTriple, dodecTriple_injective, fun hsub ↦ ?_⟩
  have h0 : dodecSegPt 0 ∈ fermatTorricelliSet dodecTriple :=
    dodecSegPt_mem_fermatTorricelliSet le_rfl (pow_nonneg inv_goldenRatio_pos.le 3)
  have h1 : dodecSegPt (Real.goldenRatio⁻¹ ^ 3) ∈ fermatTorricelliSet dodecTriple :=
    dodecSegPt_mem_fermatTorricelliSet (pow_nonneg inv_goldenRatio_pos.le 3) le_rfl
  have heq := congrArg (fun x : DodecahedronSpace ↦ x.toVec 0) (hsub h0 h1)
  simp only [dodecSegPt] at heq
  exact (pow_pos inv_goldenRatio_pos 3).ne heq

/-- In `DodecahedronSpace`, there exists a three-point family whose Fermat--Torricelli locus is not
a subsingleton. -/
theorem exists_not_subsingleton_fermatTorricelli_dodecahedron_three :
    ∃ p : Fin 3 → DodecahedronSpace, ¬ (fermatTorricelliSet p).Subsingleton := by
  obtain ⟨p, -, hp⟩ := exists_injective_not_subsingleton_fermatTorricelli_dodecahedron_three
  exact ⟨p, hp⟩

/-- In `DodecahedronSpace`, there exists a three-element `Finset` whose Fermat--Torricelli locus is
not a subsingleton. -/
theorem exists_not_subsingleton_fermatTorricelliFinset_dodecahedron_three :
    ∃ A : Finset DodecahedronSpace, A.card = 3 ∧ ¬ (fermatTorricelliFinset A).Subsingleton := by
  obtain ⟨p, hinj, hp⟩ := exists_injective_not_subsingleton_fermatTorricelli_dodecahedron_three
  let emb : Fin 3 ↪ DodecahedronSpace := ⟨p, hinj⟩
  exact ⟨Finset.univ.map emb, by simp, (fermatTorricelliFinset_map_eq emb).symm ▸ hp⟩

end NonUniquenessThree

end Papers.arxiv_2304_00550
