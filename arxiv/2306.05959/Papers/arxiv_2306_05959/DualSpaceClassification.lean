module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Laplagne,
   "On the Pythagoras number for polynomials of degree 4 in 5 variables",
   arXiv:2306.05959 (v1), https://arxiv.org/abs/2306.05959v1. Original paper copyright (c) 2023
   Santiago Laplagne, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2306_05959.FiveVarForm

/-!
# Classification of the Supporting Dual Annihilator Space and Kernel Dimensions

This module formalizes the supporting dual-space classification and kernel dimension claims from
the first half of Proposition 2.5 of `arXiv:2306.05959v1`:

1. **Four-variable dual annihilator space (1-dimensional)**: `laplagneDualAnnihilator4` consists
   precisely of the scalar multiples of `laplagneDualForm4`, and has dimension 1.
2. **Five-variable dual annihilator space (2-dimensional) and matrix space $E$**:
   `laplagneDualAnnihilator5` consists precisely of the 2-parameter family
   `laplagneDualForm5 t₁ t₂`, its image `laplagneMatrixSpaceE` under `basis52` consists precisely
   of the matrices `laplagneMatrixQ t₁ t₂`, and both spaces have dimension 2.
3. **Kernel dimensions**: `finrank_ker_laplagneMatrixA` establishes $\dim \ker A = 4$ and
   `finrank_ker_laplagneMatrixQ_one_one` establishes $\dim \ker Q(1, 1) = 8$.

## Main declarations

* `Papers.arxiv_2306_05959.laplagneDualAnnihilator4`,
  `Papers.arxiv_2306_05959.mem_laplagneDualAnnihilator4_iff`,
  `Papers.arxiv_2306_05959.mem_laplagneDualAnnihilator4_iff_exists_smul`,
  `Papers.arxiv_2306_05959.laplagneDualAnnihilator4_eq_span`,
  `Papers.arxiv_2306_05959.finrank_laplagneDualAnnihilator4`.
* `Papers.arxiv_2306_05959.laplagneDualAnnihilator5`,
  `Papers.arxiv_2306_05959.mem_laplagneDualAnnihilator5_iff`,
  `Papers.arxiv_2306_05959.mem_laplagneDualAnnihilator5_iff_exists`,
  `Papers.arxiv_2306_05959.laplagneDualAnnihilator5_eq_span`,
  `Papers.arxiv_2306_05959.finrank_laplagneDualAnnihilator5`.
* `Papers.arxiv_2306_05959.laplagneMatrixSpaceE`,
  `Papers.arxiv_2306_05959.mem_laplagneMatrixSpaceE_iff`,
  `Papers.arxiv_2306_05959.finrank_laplagneMatrixSpaceE`.
* `Papers.arxiv_2306_05959.finrank_ker_laplagneMatrixA`,
  `Papers.arxiv_2306_05959.finrank_ker_laplagneMatrixQ_one_one`.

## Source correspondence

Corresponds to `arXiv:2306.05959v1` (`pitagorasNumber-arXiv.tex`):
* Section 2.1, Proposition 2.5 (lines 292–294):
  `laplagneDualAnnihilator4`, `mem_laplagneDualAnnihilator4_iff`,
  `mem_laplagneDualAnnihilator4_iff_exists_smul`, `laplagneDualAnnihilator4_eq_span`,
  `finrank_laplagneDualAnnihilator4`, `laplagneDualAnnihilator5`,
  `mem_laplagneDualAnnihilator5_iff`, `mem_laplagneDualAnnihilator5_iff_exists`,
  `laplagneDualAnnihilator5_eq_span`, `finrank_laplagneDualAnnihilator5`,
  `laplagneMatrixSpaceE`, `mem_laplagneMatrixSpaceE_iff`, `finrank_laplagneMatrixSpaceE`.
* Section 2.1, Proposition 2.5 (line 345):
  `finrank_ker_laplagneMatrixA`, `finrank_ker_laplagneMatrixQ_one_one`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2306_05959

open MvPolynomial

private lemma monom42Exp_eq (j : Fin 10) :
    monom42Exp j =
      match j with
      | 0 => Finsupp.single 0 2
      | 1 => Finsupp.single 0 1 + Finsupp.single 1 1
      | 2 => Finsupp.single 0 1 + Finsupp.single 2 1
      | 3 => Finsupp.single 0 1 + Finsupp.single 3 1
      | 4 => Finsupp.single 1 2
      | 5 => Finsupp.single 1 1 + Finsupp.single 2 1
      | 6 => Finsupp.single 1 1 + Finsupp.single 3 1
      | 7 => Finsupp.single 2 2
      | 8 => Finsupp.single 2 1 + Finsupp.single 3 1
      | 9 => Finsupp.single 3 2 := by
  fin_cases j <;> rfl

private lemma coe_laplagneP4Hom_eq (i : Fin 4) :
    (laplagneP4Hom i : MvPolynomial (Fin 4) ℝ) = laplagneP4 i := rfl

private lemma coe_laplagneP5Hom_eq (i : Fin 8) :
    (laplagneP5Hom i : MvPolynomial (Fin 5) ℝ) = laplagneP5 i := rfl

private lemma laplagneMatrixQ_apply_eq (t₁ t₂ : ℝ) (i j : Fin 15) :
    laplagneMatrixQ t₁ t₂ i j =
      if hi : i.1 < 10 then
        if hj : j.1 < 10 then t₁ * laplagneMatrixA ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if i.1 = 14 ∧ j.1 = 14 then t₂
      else 0 := rfl

private lemma laplagneDualWeight5_apply_eq (t₁ t₂ : ℝ) (α : (Fin 5) →₀ ℕ) :
    laplagneDualWeight5 t₁ t₂ α =
      if α 4 = 0 then
        t₁ * laplagneDualWeight4 (Finsupp.equivFunOnFinite.symm fun k : Fin 4 ↦ α k.castSucc)
      else if α 4 = 4 then t₂
      else 0 := rfl

/-! ### 1. Four-variable dual annihilator space -/

section FourVarAnnihilator

/-- The subspace of linear functionals $\ell \in H_{4,4}^*$ whose associated bilinear form
$Q_\ell(p, q) = \ell(pq)$ vanishes on `laplagneP4Hom i` against all $q \in H_{4,2}$. -/
noncomputable def laplagneDualAnnihilator4 :
    Submodule ℝ (Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4)) where
  carrier := {ℓ | ∀ (i : Fin 4) (q : homogeneousSubmodule (Fin 4) ℝ 2),
    sosDualBilinForm ℓ (laplagneP4Hom i) q = 0}
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ i q := by
    simp only [sosDualBilinForm_apply, LinearMap.add_apply]
    rw [show ℓ₁ _ = 0 from h₁ i q, show ℓ₂ _ = 0 from h₂ i q, add_zero]
  zero_mem' i q := by
    simp [sosDualBilinForm_apply]
  smul_mem' c {ℓ} hℓ i q := by
    simp only [sosDualBilinForm_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [show ℓ _ = 0 from hℓ i q, mul_zero]

/-- Membership characterization for `laplagneDualAnnihilator4`. -/
@[simp]
theorem mem_laplagneDualAnnihilator4_iff
    {ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4)} :
    ℓ ∈ laplagneDualAnnihilator4 ↔
      ∀ (i : Fin 4) (q : homogeneousSubmodule (Fin 4) ℝ 2),
        sosDualBilinForm ℓ (laplagneP4Hom i) q = 0 :=
  Iff.rfl

private lemma laplagneDualForm4_mem_annihilator4 :
    laplagneDualForm4 ∈ laplagneDualAnnihilator4 := by
  intro i q
  have hsymm := (isSymm_sosDualBilinForm laplagneDualForm4).eq (laplagneP4Hom i) q
  rw [hsymm, LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec basis42,
    toMatrix_sosDualBilinForm_laplagneDualForm4,
    ← Module.Basis.equivFun_apply, ← Module.Basis.equivFun_apply]
  have hker : laplagneMatrixA.mulVec (basis42.equivFun (laplagneP4Hom i)) = 0 :=
    (laplagneMatrixA_mulVec_eq_zero_iff _).mpr <| by
      rw [basis42.equivFun.symm_apply_apply]
      exact Submodule.subset_span ⟨i, rfl⟩
  rw [hker, dotProduct_zero]

private noncomputable def monVal4 (ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4))
    (α : (Fin 4) →₀ ℕ) : ℝ :=
  if h : α.degree = 4 then
    ℓ ⟨monomial α 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 h)⟩
  else 0

private lemma monVal4_eq (ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4))
    {α : (Fin 4) →₀ ℕ} (hα : α.degree = 4) :
    monVal4 ℓ α =
      ℓ ⟨monomial α 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hα)⟩ := by
  simp [monVal4, hα]

private lemma single_two_add_degree {σ : Type*} (i : σ) {β : σ →₀ ℕ} (hβ : β.degree = 2) :
    (Finsupp.single i 2 + β).degree = 4 := by
  rw [map_add, Finsupp.degree_single, hβ]

private lemma single_add_single_add_degree {σ : Type*} (i j : σ) {β : σ →₀ ℕ}
    (hβ : β.degree = 2) :
    (Finsupp.single i 1 + Finsupp.single j 1 + β).degree = 4 := by
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single, hβ]

private lemma monVal4_add_single_two
    {ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4)}
    (hℓ : ℓ ∈ laplagneDualAnnihilator4) (i : Fin 4) {β : (Fin 4) →₀ ℕ} (hβ : β.degree = 2) :
    monVal4 ℓ (Finsupp.single i 2 + β) = monVal4 ℓ (Finsupp.single 3 2 + β) := by
  by_cases hi : i = 3
  · subst hi; rfl
  have hpi : laplagneP4 i = X i ^ 2 - X 3 ^ 2 := by
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hi
  let q : homogeneousSubmodule (Fin 4) ℝ 2 :=
    ⟨monomial β 1, (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_monomial 1 hβ)⟩
  have h0 := hℓ i q
  rw [sosDualBilinForm_apply] at h0
  have hprod :
      (⟨(laplagneP4Hom i : MvPolynomial (Fin 4) ℝ) * (q : MvPolynomial (Fin 4) ℝ),
        mul_mem_homogeneousSubmodule_two_mul (laplagneP4Hom i) q⟩ :
        homogeneousSubmodule (Fin 4) ℝ 4) =
      ⟨monomial (Finsupp.single i 2 + β) 1,
        (mem_homogeneousSubmodule 4 _).mpr
          (isHomogeneous_monomial 1 (single_two_add_degree i hβ))⟩ -
      ⟨monomial (Finsupp.single 3 2 + β) 1,
        (mem_homogeneousSubmodule 4 _).mpr
          (isHomogeneous_monomial 1 (single_two_add_degree 3 hβ))⟩ := by
    apply Subtype.ext
    change laplagneP4 i * monomial β 1 = _
    rw [hpi, sub_mul, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial,
      monomial_mul_monomial, one_mul]
    rfl
  rw [hprod, map_sub, sub_eq_zero] at h0
  rw [monVal4_eq ℓ (single_two_add_degree i hβ), monVal4_eq ℓ (single_two_add_degree 3 hβ)]
  exact h0

private lemma monVal4_single_two_add_single_two
    {ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4)}
    (hℓ : ℓ ∈ laplagneDualAnnihilator4) (i j : Fin 4) :
    monVal4 ℓ (Finsupp.single i 2 + Finsupp.single j 2) = monVal4 ℓ (Finsupp.single 3 4) := by
  have hj : (Finsupp.single j 2 : (Fin 4) →₀ ℕ).degree = 2 := by simp
  have h3 : (Finsupp.single (3 : Fin 4) 2 : (Fin 4) →₀ ℕ).degree = 2 := by simp
  rw [monVal4_add_single_two hℓ i hj, add_comm, monVal4_add_single_two hℓ j h3]
  congr 1
  ext k
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> rfl

private lemma monVal4_p4_eq
    {ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4)}
    (hℓ : ℓ ∈ laplagneDualAnnihilator4) {β : (Fin 4) →₀ ℕ} (hβ : β.degree = 2) :
    -monVal4 ℓ (Finsupp.single 0 2 + β)
      - monVal4 ℓ (Finsupp.single 0 1 + Finsupp.single 1 1 + β)
      - monVal4 ℓ (Finsupp.single 0 1 + Finsupp.single 2 1 + β)
      + monVal4 ℓ (Finsupp.single 0 1 + Finsupp.single 3 1 + β)
      - monVal4 ℓ (Finsupp.single 1 1 + Finsupp.single 2 1 + β)
      + monVal4 ℓ (Finsupp.single 1 1 + Finsupp.single 3 1 + β)
      + monVal4 ℓ (Finsupp.single 2 1 + Finsupp.single 3 1 + β) = 0 := by
  let q : homogeneousSubmodule (Fin 4) ℝ 2 :=
    ⟨monomial β 1, (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_monomial 1 hβ)⟩
  have h0 := hℓ 3 q
  rw [sosDualBilinForm_apply] at h0
  let m00 : homogeneousSubmodule (Fin 4) ℝ 4 :=
    ⟨monomial (Finsupp.single 0 2 + β) 1,
      (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 (single_two_add_degree 0 hβ))⟩
  let m01 : homogeneousSubmodule (Fin 4) ℝ 4 :=
    ⟨monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + β) 1,
      (mem_homogeneousSubmodule 4 _).mpr
        (isHomogeneous_monomial 1 (single_add_single_add_degree 0 1 hβ))⟩
  let m02 : homogeneousSubmodule (Fin 4) ℝ 4 :=
    ⟨monomial (Finsupp.single 0 1 + Finsupp.single 2 1 + β) 1,
      (mem_homogeneousSubmodule 4 _).mpr
        (isHomogeneous_monomial 1 (single_add_single_add_degree 0 2 hβ))⟩
  let m03 : homogeneousSubmodule (Fin 4) ℝ 4 :=
    ⟨monomial (Finsupp.single 0 1 + Finsupp.single 3 1 + β) 1,
      (mem_homogeneousSubmodule 4 _).mpr
        (isHomogeneous_monomial 1 (single_add_single_add_degree 0 3 hβ))⟩
  let m12 : homogeneousSubmodule (Fin 4) ℝ 4 :=
    ⟨monomial (Finsupp.single 1 1 + Finsupp.single 2 1 + β) 1,
      (mem_homogeneousSubmodule 4 _).mpr
        (isHomogeneous_monomial 1 (single_add_single_add_degree 1 2 hβ))⟩
  let m13 : homogeneousSubmodule (Fin 4) ℝ 4 :=
    ⟨monomial (Finsupp.single 1 1 + Finsupp.single 3 1 + β) 1,
      (mem_homogeneousSubmodule 4 _).mpr
        (isHomogeneous_monomial 1 (single_add_single_add_degree 1 3 hβ))⟩
  let m23 : homogeneousSubmodule (Fin 4) ℝ 4 :=
    ⟨monomial (Finsupp.single 2 1 + Finsupp.single 3 1 + β) 1,
      (mem_homogeneousSubmodule 4 _).mpr
        (isHomogeneous_monomial 1 (single_add_single_add_degree 2 3 hβ))⟩
  have hprod :
      (⟨(laplagneP4Hom 3 : MvPolynomial (Fin 4) ℝ) * (q : MvPolynomial (Fin 4) ℝ),
        mul_mem_homogeneousSubmodule_two_mul (laplagneP4Hom 3) q⟩ :
        homogeneousSubmodule (Fin 4) ℝ 4) =
      -m00 - m01 - m02 + m03 - m12 + m13 + m23 := by
    apply Subtype.ext
    change laplagneP4 3 * monomial β 1 = _
    have hmul1 : ∀ a b : Fin 4,
        (X a * X b : MvPolynomial (Fin 4) ℝ) * monomial β 1 =
          monomial (Finsupp.single a 1 + Finsupp.single b 1 + β) 1 := fun a b ↦ by
      rw [← pow_one (X a), ← pow_one (X b), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul]
    have hmul0 : (X (0 : Fin 4) ^ 2 : MvPolynomial (Fin 4) ℝ) * monomial β 1 =
        monomial (Finsupp.single 0 2 + β) 1 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    simp only [laplagneP4_def, m00, m01, m02, m03, m12, m13, m23,
      Submodule.coe_add, Submodule.coe_sub, NegMemClass.coe_neg,
      add_mul, sub_mul, neg_mul, hmul0, hmul1]
  rw [hprod] at h0
  simp only [map_add, map_sub, map_neg] at h0
  rw [monVal4_eq ℓ (single_two_add_degree 0 hβ),
    monVal4_eq ℓ (single_add_single_add_degree 0 1 hβ),
    monVal4_eq ℓ (single_add_single_add_degree 0 2 hβ),
    monVal4_eq ℓ (single_add_single_add_degree 0 3 hβ),
    monVal4_eq ℓ (single_add_single_add_degree 1 2 hβ),
    monVal4_eq ℓ (single_add_single_add_degree 1 3 hβ),
    monVal4_eq ℓ (single_add_single_add_degree 2 3 hβ)]
  exact h0

private lemma monVal4_eq_smul_weight4
    {ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4)}
    (hℓ : ℓ ∈ laplagneDualAnnihilator4) {α : (Fin 4) →₀ ℕ} (hα : α.degree = 4) :
    monVal4 ℓ α = (monVal4 ℓ (Finsupp.single 3 4) / 6) * laplagneDualWeight4 α := by
  set a : ℝ := monVal4 ℓ (Finsupp.single 3 4)
  let e : Fin 4 → (Fin 4) →₀ ℕ := fun i ↦ Finsupp.single i 1
  set c01 : ℝ := monVal4 ℓ (Finsupp.single 3 2 + (e 0 + e 1))
  set c02 : ℝ := monVal4 ℓ (Finsupp.single 3 2 + (e 0 + e 2))
  set c03 : ℝ := monVal4 ℓ (Finsupp.single 3 2 + (e 0 + e 3))
  set c12 : ℝ := monVal4 ℓ (Finsupp.single 3 2 + (e 1 + e 2))
  set c13 : ℝ := monVal4 ℓ (Finsupp.single 3 2 + (e 1 + e 3))
  set c23 : ℝ := monVal4 ℓ (Finsupp.single 3 2 + (e 2 + e 3))
  set d : ℝ := monVal4 ℓ (e 0 + e 1 + e 2 + e 3)
  have hsq : ∀ i j : Fin 4, monVal4 ℓ (Finsupp.single i 2 + Finsupp.single j 2) = a :=
    monVal4_single_two_add_single_two hℓ
  have hpair : ∀ k i j : Fin 4,
      monVal4 ℓ (Finsupp.single k 2 + (e i + e j)) =
        monVal4 ℓ (Finsupp.single 3 2 + (e i + e j)) := fun k i j ↦
    monVal4_add_single_two hℓ k (by simp [e])
  have heq_comm : ∀ x y : (Fin 4) →₀ ℕ, x = y → monVal4 ℓ x = monVal4 ℓ y := fun _ _ h ↦ by rw [h]
  have hdeg2 : ∀ i j : Fin 4, (e i + e j).degree = 2 := fun i j ↦ by simp [e]
  -- Extract the 7 linear equations from ℓ(p₄ * q) = 0
  have eq0 : -a - c01 - c02 + c03 - c12 + c13 + c23 = 0 := by
    have h := monVal4_p4_eq hℓ (β := Finsupp.single 3 2) (by simp)
    have hr0 : Finsupp.single (0 : Fin 4) 2 + Finsupp.single 3 2 =
        Finsupp.single 0 2 + Finsupp.single 3 2 := rfl
    have hcomm : ∀ i j : Fin 4, e i + e j + Finsupp.single 3 2 =
        Finsupp.single 3 2 + (e i + e j) := fun i j ↦ add_comm _ _
    simp only [hsq 0 3, show ∀ i j, Finsupp.single i 1 + Finsupp.single j 1 = e i + e j from
      fun _ _ ↦ rfl, hcomm] at h
    exact h
  have eq1 : -c01 - a - c12 + c13 - c02 + c03 + d = 0 := by
    have h := monVal4_p4_eq hℓ (hdeg2 0 1)
    have t0 : monVal4 ℓ (Finsupp.single 0 2 + (e 0 + e 1)) = c01 := hpair 0 0 1
    have t1 : monVal4 ℓ (e 0 + e 1 + (e 0 + e 1)) = a := by
      rw [heq_comm _ (Finsupp.single 0 2 + Finsupp.single 1 2)
        (by ext k; fin_cases k <;> simp [e]), hsq 0 1]
    have t2 : monVal4 ℓ (e 0 + e 2 + (e 0 + e 1)) = c12 := by
      rw [heq_comm _ (Finsupp.single 0 2 + (e 1 + e 2))
        (by ext k; fin_cases k <;> simp [e]), hpair 0 1 2]
    have t3 : monVal4 ℓ (e 0 + e 3 + (e 0 + e 1)) = c13 := by
      rw [heq_comm _ (Finsupp.single 0 2 + (e 1 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 0 1 3]
    have t4 : monVal4 ℓ (e 1 + e 2 + (e 0 + e 1)) = c02 := by
      rw [heq_comm _ (Finsupp.single 1 2 + (e 0 + e 2))
        (by ext k; fin_cases k <;> simp [e]), hpair 1 0 2]
    have t5 : monVal4 ℓ (e 1 + e 3 + (e 0 + e 1)) = c03 := by
      rw [heq_comm _ (Finsupp.single 1 2 + (e 0 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 1 0 3]
    have t6 : monVal4 ℓ (e 2 + e 3 + (e 0 + e 1)) = d :=
      heq_comm _ (e 0 + e 1 + e 2 + e 3) (by ext k; fin_cases k <;> simp [e])
    change -monVal4 ℓ (Finsupp.single 0 2 + (e 0 + e 1)) - _ - _ + _ - _ + _ + _ = 0 at h
    rw [t0, t1, t2, t3, t4, t5, t6] at h
    exact h
  have eq2 : -c02 - c12 - a + c23 - c01 + d + c03 = 0 := by
    have h := monVal4_p4_eq hℓ (hdeg2 0 2)
    have t0 : monVal4 ℓ (Finsupp.single 0 2 + (e 0 + e 2)) = c02 := hpair 0 0 2
    have t1 : monVal4 ℓ (e 0 + e 1 + (e 0 + e 2)) = c12 := by
      rw [heq_comm _ (Finsupp.single 0 2 + (e 1 + e 2))
        (by ext k; fin_cases k <;> simp [e]), hpair 0 1 2]
    have t2 : monVal4 ℓ (e 0 + e 2 + (e 0 + e 2)) = a := by
      rw [heq_comm _ (Finsupp.single 0 2 + Finsupp.single 2 2)
        (by ext k; fin_cases k <;> simp [e]), hsq 0 2]
    have t3 : monVal4 ℓ (e 0 + e 3 + (e 0 + e 2)) = c23 := by
      rw [heq_comm _ (Finsupp.single 0 2 + (e 2 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 0 2 3]
    have t4 : monVal4 ℓ (e 1 + e 2 + (e 0 + e 2)) = c01 := by
      rw [heq_comm _ (Finsupp.single 2 2 + (e 0 + e 1))
        (by ext k; fin_cases k <;> simp [e]), hpair 2 0 1]
    have t5 : monVal4 ℓ (e 1 + e 3 + (e 0 + e 2)) = d :=
      heq_comm _ (e 0 + e 1 + e 2 + e 3) (by ext k; fin_cases k <;> simp [e])
    have t6 : monVal4 ℓ (e 2 + e 3 + (e 0 + e 2)) = c03 := by
      rw [heq_comm _ (Finsupp.single 2 2 + (e 0 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 2 0 3]
    change -monVal4 ℓ (Finsupp.single 0 2 + (e 0 + e 2)) - _ - _ + _ - _ + _ + _ = 0 at h
    rw [t0, t1, t2, t3, t4, t5, t6] at h
    exact h
  have eq3 : -c03 - c13 - c23 + a - d + c01 + c02 = 0 := by
    have h := monVal4_p4_eq hℓ (hdeg2 0 3)
    have t0 : monVal4 ℓ (Finsupp.single 0 2 + (e 0 + e 3)) = c03 := hpair 0 0 3
    have t1 : monVal4 ℓ (e 0 + e 1 + (e 0 + e 3)) = c13 := by
      rw [heq_comm _ (Finsupp.single 0 2 + (e 1 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 0 1 3]
    have t2 : monVal4 ℓ (e 0 + e 2 + (e 0 + e 3)) = c23 := by
      rw [heq_comm _ (Finsupp.single 0 2 + (e 2 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 0 2 3]
    have t3 : monVal4 ℓ (e 0 + e 3 + (e 0 + e 3)) = a := by
      rw [heq_comm _ (Finsupp.single 0 2 + Finsupp.single 3 2)
        (by ext k; fin_cases k <;> simp [e]), hsq 0 3]
    have t4 : monVal4 ℓ (e 1 + e 2 + (e 0 + e 3)) = d :=
      heq_comm _ (e 0 + e 1 + e 2 + e 3) (by ext k; fin_cases k <;> simp [e])
    have t5 : monVal4 ℓ (e 1 + e 3 + (e 0 + e 3)) = c01 := by
      rw [heq_comm _ (Finsupp.single 3 2 + (e 0 + e 1))
        (by ext k; fin_cases k <;> simp [e])]
    have t6 : monVal4 ℓ (e 2 + e 3 + (e 0 + e 3)) = c02 := by
      rw [heq_comm _ (Finsupp.single 3 2 + (e 0 + e 2))
        (by ext k; fin_cases k <;> simp [e])]
    change -monVal4 ℓ (Finsupp.single 0 2 + (e 0 + e 3)) - _ - _ + _ - _ + _ + _ = 0 at h
    rw [t0, t1, t2, t3, t4, t5, t6] at h
    exact h
  have eq4 : -c12 - c02 - c01 + d - a + c23 + c13 = 0 := by
    have h := monVal4_p4_eq hℓ (hdeg2 1 2)
    have t0 : monVal4 ℓ (Finsupp.single 0 2 + (e 1 + e 2)) = c12 := hpair 0 1 2
    have t1 : monVal4 ℓ (e 0 + e 1 + (e 1 + e 2)) = c02 := by
      rw [heq_comm _ (Finsupp.single 1 2 + (e 0 + e 2))
        (by ext k; fin_cases k <;> simp [e]), hpair 1 0 2]
    have t2 : monVal4 ℓ (e 0 + e 2 + (e 1 + e 2)) = c01 := by
      rw [heq_comm _ (Finsupp.single 2 2 + (e 0 + e 1))
        (by ext k; fin_cases k <;> simp [e]), hpair 2 0 1]
    have t3 : monVal4 ℓ (e 0 + e 3 + (e 1 + e 2)) = d :=
      heq_comm _ (e 0 + e 1 + e 2 + e 3) (by ext k; fin_cases k <;> simp [e])
    have t4 : monVal4 ℓ (e 1 + e 2 + (e 1 + e 2)) = a := by
      rw [heq_comm _ (Finsupp.single 1 2 + Finsupp.single 2 2)
        (by ext k; fin_cases k <;> simp [e]), hsq 1 2]
    have t5 : monVal4 ℓ (e 1 + e 3 + (e 1 + e 2)) = c23 := by
      rw [heq_comm _ (Finsupp.single 1 2 + (e 2 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 1 2 3]
    have t6 : monVal4 ℓ (e 2 + e 3 + (e 1 + e 2)) = c13 := by
      rw [heq_comm _ (Finsupp.single 2 2 + (e 1 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 2 1 3]
    change -monVal4 ℓ (Finsupp.single 0 2 + (e 1 + e 2)) - _ - _ + _ - _ + _ + _ = 0 at h
    rw [t0, t1, t2, t3, t4, t5, t6] at h
    exact h
  have eq5 : -c13 - c03 - d + c01 - c23 + a + c12 = 0 := by
    have h := monVal4_p4_eq hℓ (hdeg2 1 3)
    have t0 : monVal4 ℓ (Finsupp.single 0 2 + (e 1 + e 3)) = c13 := hpair 0 1 3
    have t1 : monVal4 ℓ (e 0 + e 1 + (e 1 + e 3)) = c03 := by
      rw [heq_comm _ (Finsupp.single 1 2 + (e 0 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 1 0 3]
    have t2 : monVal4 ℓ (e 0 + e 2 + (e 1 + e 3)) = d :=
      heq_comm _ (e 0 + e 1 + e 2 + e 3) (by ext k; fin_cases k <;> simp [e])
    have t3 : monVal4 ℓ (e 0 + e 3 + (e 1 + e 3)) = c01 := by
      rw [heq_comm _ (Finsupp.single 3 2 + (e 0 + e 1))
        (by ext k; fin_cases k <;> simp [e])]
    have t4 : monVal4 ℓ (e 1 + e 2 + (e 1 + e 3)) = c23 := by
      rw [heq_comm _ (Finsupp.single 1 2 + (e 2 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 1 2 3]
    have t5 : monVal4 ℓ (e 1 + e 3 + (e 1 + e 3)) = a := by
      rw [heq_comm _ (Finsupp.single 1 2 + Finsupp.single 3 2)
        (by ext k; fin_cases k <;> simp [e]), hsq 1 3]
    have t6 : monVal4 ℓ (e 2 + e 3 + (e 1 + e 3)) = c12 := by
      rw [heq_comm _ (Finsupp.single 3 2 + (e 1 + e 2))
        (by ext k; fin_cases k <;> simp [e])]
    change -monVal4 ℓ (Finsupp.single 0 2 + (e 1 + e 3)) - _ - _ + _ - _ + _ + _ = 0 at h
    rw [t0, t1, t2, t3, t4, t5, t6] at h
    exact h
  have eq6 : -c23 - d - c03 + c02 - c13 + c12 + a = 0 := by
    have h := monVal4_p4_eq hℓ (hdeg2 2 3)
    have t0 : monVal4 ℓ (Finsupp.single 0 2 + (e 2 + e 3)) = c23 := hpair 0 2 3
    have t1 : monVal4 ℓ (e 0 + e 1 + (e 2 + e 3)) = d :=
      heq_comm _ (e 0 + e 1 + e 2 + e 3) (by ext k; fin_cases k <;> simp [e])
    have t2 : monVal4 ℓ (e 0 + e 2 + (e 2 + e 3)) = c03 := by
      rw [heq_comm _ (Finsupp.single 2 2 + (e 0 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 2 0 3]
    have t3 : monVal4 ℓ (e 0 + e 3 + (e 2 + e 3)) = c02 := by
      rw [heq_comm _ (Finsupp.single 3 2 + (e 0 + e 2))
        (by ext k; fin_cases k <;> simp [e])]
    have t4 : monVal4 ℓ (e 1 + e 2 + (e 2 + e 3)) = c13 := by
      rw [heq_comm _ (Finsupp.single 2 2 + (e 1 + e 3))
        (by ext k; fin_cases k <;> simp [e]), hpair 2 1 3]
    have t5 : monVal4 ℓ (e 1 + e 3 + (e 2 + e 3)) = c12 := by
      rw [heq_comm _ (Finsupp.single 3 2 + (e 1 + e 2))
        (by ext k; fin_cases k <;> simp [e])]
    have t6 : monVal4 ℓ (e 2 + e 3 + (e 2 + e 3)) = a := by
      rw [heq_comm _ (Finsupp.single 2 2 + Finsupp.single 3 2)
        (by ext k; fin_cases k <;> simp [e]), hsq 2 3]
    change -monVal4 ℓ (Finsupp.single 0 2 + (e 2 + e 3)) - _ - _ + _ - _ + _ + _ = 0 at h
    rw [t0, t1, t2, t3, t4, t5, t6] at h
    exact h
  -- Solve the 7×7 linear system for (c01, c02, c03, c12, c13, c23, d) in terms of a
  have hd : d = a / 6 := by linarith
  have hc03 : c03 = a / 6 := by linarith
  have hc13 : c13 = a / 6 := by linarith
  have hc23 : c23 = a / 6 := by linarith
  have hc01 : c01 = -a / 6 := by linarith
  have hc02 : c02 = -a / 6 := by linarith
  have hc12 : c12 = -a / 6 := by linarith
  -- Now evaluate on arbitrary degree-4 exponent α
  have hsum : α 0 + α 1 + α 2 + α 3 = 4 := by
    have hd4 : α.sum (fun _ n ↦ n) = 4 := hα
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd4
    simpa [Fin.sum_univ_four, add_assoc] using hd4
  by_cases hge : ∃ k : Fin 4, 2 ≤ α k
  · obtain ⟨k, hk⟩ := hge
    let β : (Fin 4) →₀ ℕ := α - Finsupp.single k 2
    have hα_eq : α = Finsupp.single k 2 + β := by
      ext m
      simp only [β, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hm
      · subst hm; omega
      · omega
    have hβ_deg : β.degree = 2 := by
      have := congrArg Finsupp.degree hα_eq
      rw [hα, map_add, Finsupp.degree_single] at this
      omega
    have hw_eq : laplagneDualWeight4 (Finsupp.single k 2 + β) =
        laplagneDualWeight4 (Finsupp.single 3 2 + β) := by
      simp only [laplagneDualWeight4_def, Finsupp.add_apply]
      have hmod : ∀ m i : Fin 4, (Finsupp.single i 2 m + β m) % 2 = β m % 2 := fun m i ↦ by
        simp only [Finsupp.single_apply]
        split_ifs <;> omega
      simp only [hmod]
    rw [hα_eq, monVal4_add_single_two hℓ k hβ_deg, hw_eq]
    obtain ⟨j, hj⟩ : ∃ j : Fin 10, β = monom42Exp j :=
      ⟨invMonom42Exp ⟨β, hβ_deg⟩,
        (congrArg Subtype.val (monom42Exp_invMonom42Exp ⟨β, hβ_deg⟩)).symm⟩
    rw [hj]
    fin_cases j <;> (rw [monom42Exp_eq]; dsimp only)
    · rw [hsq 3 0]; simp [laplagneDualWeight4_def]
    · change c01 = _; simp [laplagneDualWeight4_def, hc01]; ring
    · change c02 = _; simp [laplagneDualWeight4_def, hc02]; ring
    · change c03 = _; simp [laplagneDualWeight4_def, hc03]
    · rw [hsq 3 1]; simp [laplagneDualWeight4_def]
    · change c12 = _; simp [laplagneDualWeight4_def, hc12]; ring
    · change c13 = _; simp [laplagneDualWeight4_def, hc13]
    · rw [hsq 3 2]; simp [laplagneDualWeight4_def]
    · change c23 = _; simp [laplagneDualWeight4_def, hc23]
    · rw [hsq 3 3]; simp [laplagneDualWeight4_def]
  · push Not at hge
    have h0 := hge 0; have h1 := hge 1; have h2 := hge 2; have h3 := hge 3
    have hα_eq : α = e 0 + e 1 + e 2 + e 3 := by
      ext m; fin_cases m <;> simp [e] <;> omega
    rw [hα_eq]
    change d = _
    simp [laplagneDualWeight4_def, e, hd]

/-- A linear functional `ℓ ∈ H_{4,4}^*` lies in `laplagneDualAnnihilator4` if and only if it is a
scalar multiple of `laplagneDualForm4`. -/
theorem mem_laplagneDualAnnihilator4_iff_exists_smul
    {ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4)} :
    ℓ ∈ laplagneDualAnnihilator4 ↔ ∃ t : ℝ, ℓ = t • laplagneDualForm4 := by
  refine ⟨fun hℓ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · refine ⟨monVal4 ℓ (Finsupp.single 3 4) / 6, ?_⟩
    apply (TauCeti.homogeneousMonomialBasis (σ := Fin 4) (R := ℝ) 4).ext
    intro s
    have hs_eq : TauCeti.homogeneousMonomialBasis (σ := Fin 4) (R := ℝ) 4 s =
        ⟨monomial s.1 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 s.2)⟩ :=
      Subtype.ext (TauCeti.coe_homogeneousMonomialBasis 4 s)
    rw [hs_eq, LinearMap.smul_apply, smul_eq_mul, laplagneDualForm4_monomial s.2,
      ← monVal4_eq ℓ s.2]
    exact monVal4_eq_smul_weight4 hℓ s.2
  · rw [ht]
    exact laplagneDualAnnihilator4.smul_mem t laplagneDualForm4_mem_annihilator4

/-- `laplagneDualAnnihilator4` is the one-dimensional span of `laplagneDualForm4`. -/
theorem laplagneDualAnnihilator4_eq_span :
    laplagneDualAnnihilator4 = Submodule.span ℝ {laplagneDualForm4} := by
  ext ℓ
  rw [mem_laplagneDualAnnihilator4_iff_exists_smul, Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩, fun ⟨t, ht⟩ ↦ ⟨t, ht.symm⟩⟩

/-- `laplagneDualAnnihilator4` has dimension 1 over `ℝ`. -/
theorem finrank_laplagneDualAnnihilator4 :
    Module.finrank ℝ laplagneDualAnnihilator4 = 1 := by
  rw [laplagneDualAnnihilator4_eq_span, finrank_span_singleton laplagneDualForm4_ne_zero]

end FourVarAnnihilator

/-! ### 2. Five-variable dual annihilator space and matrix space $E$ -/

section FiveVarAnnihilator

/-- The subspace of linear functionals $\ell \in H_{5,4}^*$ whose associated bilinear form
$Q_\ell(p, q) = \ell(pq)$ vanishes on `laplagneP5Hom i` against all $q \in H_{5,2}$. -/
noncomputable def laplagneDualAnnihilator5 :
    Submodule ℝ (Module.Dual ℝ (homogeneousSubmodule (Fin 5) ℝ 4)) where
  carrier := {ℓ | ∀ (i : Fin 8) (q : homogeneousSubmodule (Fin 5) ℝ 2),
    sosDualBilinForm ℓ (laplagneP5Hom i) q = 0}
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ i q := by
    simp only [sosDualBilinForm_apply, LinearMap.add_apply]
    rw [show ℓ₁ _ = 0 from h₁ i q, show ℓ₂ _ = 0 from h₂ i q, add_zero]
  zero_mem' i q := by
    simp [sosDualBilinForm_apply]
  smul_mem' c {ℓ} hℓ i q := by
    simp only [sosDualBilinForm_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [show ℓ _ = 0 from hℓ i q, mul_zero]

/-- Membership characterization for `laplagneDualAnnihilator5`. -/
@[simp]
theorem mem_laplagneDualAnnihilator5_iff
    {ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 5) ℝ 4)} :
    ℓ ∈ laplagneDualAnnihilator5 ↔
      ∀ (i : Fin 8) (q : homogeneousSubmodule (Fin 5) ℝ 2),
        sosDualBilinForm ℓ (laplagneP5Hom i) q = 0 :=
  Iff.rfl

private lemma laplagneMatrixQ_mulVec_eq_zero_of_one_one {v : Fin 15 → ℝ}
    (hv : (laplagneMatrixQ 1 1).mulVec v = 0) (t₁ t₂ : ℝ) :
    (laplagneMatrixQ t₁ t₂).mulVec v = 0 := by
  ext r
  have hr : ((laplagneMatrixQ 1 1).mulVec v) r = 0 := congrFun hv r
  simp only [Matrix.mulVec, dotProduct, laplagneMatrixQ_apply_eq, Pi.zero_apply] at hr ⊢
  by_cases h10 : r.1 < 10
  · simp only [h10, ↓reduceDIte] at hr ⊢
    have hfactor :
        ∑ j : Fin 15, (if hj : j.1 < 10 then t₁ * laplagneMatrixA ⟨r.1, h10⟩ ⟨j.1, hj⟩ else 0) *
          v j =
        t₁ * ∑ j : Fin 15,
          (if hj : j.1 < 10 then 1 * laplagneMatrixA ⟨r.1, h10⟩ ⟨j.1, hj⟩ else 0) * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor, hr, mul_zero]
  · simp only [h10, ↓reduceDIte] at hr ⊢
    by_cases h14 : r.1 = 14
    · have hfactor :
          ∑ j : Fin 15, (if r.1 = 14 ∧ j.1 = 14 then t₂ else 0) * v j =
          t₂ * ∑ j : Fin 15, (if r.1 = 14 ∧ j.1 = 14 then (1 : ℝ) else 0) * v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hfactor, hr, mul_zero]
    · simp [h14]

private lemma laplagneDualForm5_mem_annihilator5 (t₁ t₂ : ℝ) :
    laplagneDualForm5 t₁ t₂ ∈ laplagneDualAnnihilator5 := by
  intro i q
  have hsymm := (isSymm_sosDualBilinForm (laplagneDualForm5 t₁ t₂)).eq (laplagneP5Hom i) q
  rw [hsymm, LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec basis52,
    toMatrix_sosDualBilinForm_laplagneDualForm5,
    ← Module.Basis.equivFun_apply, ← Module.Basis.equivFun_apply]
  have hker11 : (laplagneMatrixQ 1 1).mulVec (basis52.equivFun (laplagneP5Hom i)) = 0 :=
    (laplagneMatrixQ_one_one_mulVec_eq_zero_iff _).mpr <| by
      rw [basis52.equivFun.symm_apply_apply]
      exact Submodule.subset_span ⟨i, rfl⟩
  rw [laplagneMatrixQ_mulVec_eq_zero_of_one_one hker11 t₁ t₂, dotProduct_zero]

private lemma isHomogeneous_rename_aux {σ τ : Type*} {d : ℕ} (f : σ → τ)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous d) :
    (MvPolynomial.rename f p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [rename_monomial]
  have hdeg : (Finsupp.mapDomain f s).degree = d := by
    change (Finsupp.mapDomain f s).sum (fun _ n ↦ n) = d
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simpa [Finsupp.weight_apply] using hp (mem_support_iff.mp hs)
  exact isHomogeneous_monomial _ hdeg

private noncomputable def embedHom45 (d : ℕ) :
    homogeneousSubmodule (Fin 4) ℝ d →ₗ[ℝ] homogeneousSubmodule (Fin 5) ℝ d where
  toFun p :=
    ⟨MvPolynomial.rename Fin.castSucc (p : MvPolynomial (Fin 4) ℝ),
      (mem_homogeneousSubmodule d _).mpr <|
        isHomogeneous_rename_aux Fin.castSucc ((mem_homogeneousSubmodule d _).mp p.2)⟩
  map_add' p q := Subtype.ext (map_add _ _ _)
  map_smul' c p := Subtype.ext (by simp [Algebra.smul_def])

private lemma embedHom45_laplagneP4Hom (i : Fin 4) :
    embedHom45 2 (laplagneP4Hom i) = laplagneP5Hom ⟨i.1, by omega⟩ := by
  apply Subtype.ext
  fin_cases i <;>
    simp [embedHom45, coe_laplagneP4Hom_eq, coe_laplagneP5Hom_eq, laplagneP4_def, laplagneP5_def]

private lemma embedHom45_mul (p q : homogeneousSubmodule (Fin 4) ℝ 2) :
    embedHom45 4
      ⟨(p : MvPolynomial (Fin 4) ℝ) * (q : MvPolynomial (Fin 4) ℝ),
        mul_mem_homogeneousSubmodule_two_mul p q⟩ =
    ⟨(embedHom45 2 p : MvPolynomial (Fin 5) ℝ) * (embedHom45 2 q : MvPolynomial (Fin 5) ℝ),
      mul_mem_homogeneousSubmodule_two_mul (embedHom45 2 p) (embedHom45 2 q)⟩ := by
  apply Subtype.ext
  exact map_mul (MvPolynomial.rename Fin.castSucc) _ _

/-- A linear functional `ℓ ∈ H_{5,4}^*` lies in `laplagneDualAnnihilator5` if and only if
`ℓ = laplagneDualForm5 t₁ t₂` for some `t₁, t₂ : ℝ`. -/
theorem mem_laplagneDualAnnihilator5_iff_exists
    {ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 5) ℝ 4)} :
    ℓ ∈ laplagneDualAnnihilator5 ↔ ∃ t₁ t₂ : ℝ, ℓ = laplagneDualForm5 t₁ t₂ := by
  refine ⟨fun hℓ ↦ ?_, fun ⟨t₁, t₂, ht⟩ ↦ ht ▸ laplagneDualForm5_mem_annihilator5 t₁ t₂⟩
  -- Restrict ℓ to H_{4,4} via Fin.castSucc
  let ℓ₄ : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4) := ℓ.comp (embedHom45 4)
  have hℓ₄ : ℓ₄ ∈ laplagneDualAnnihilator4 := by
    intro i q
    rw [sosDualBilinForm_apply]
    change ℓ (embedHom45 4 _) = 0
    rw [embedHom45_mul, embedHom45_laplagneP4Hom]
    exact hℓ ⟨i.1, by omega⟩ (embedHom45 2 q)
  obtain ⟨t₁, ht₁⟩ := mem_laplagneDualAnnihilator4_iff_exists_smul.mp hℓ₄
  have hdeg44 : (Finsupp.single (4 : Fin 5) 4).degree = 4 := by simp
  set t₂ : ℝ := ℓ ⟨monomial (Finsupp.single 4 4) 1,
    (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hdeg44)⟩
  refine ⟨t₁, t₂, ?_⟩
  apply (TauCeti.homogeneousMonomialBasis (σ := Fin 5) (R := ℝ) 4).ext
  intro s
  rcases s with ⟨α, hα⟩
  have hs_eq : TauCeti.homogeneousMonomialBasis (σ := Fin 5) (R := ℝ) 4 ⟨α, hα⟩ =
      ⟨monomial α 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hα)⟩ :=
    Subtype.ext (TauCeti.coe_homogeneousMonomialBasis 4 ⟨α, hα⟩)
  rw [hs_eq, laplagneDualForm5_monomial t₁ t₂ hα]
  have hsum : α 0 + α 1 + α 2 + α 3 + α 4 = 4 := by
    have hd : α.sum (fun _ n ↦ n) = 4 := hα
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
    simpa [Fin.sum_univ_succ, add_assoc] using hd
  by_cases h40 : α 4 = 0
  · let β : (Fin 4) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k : Fin 4 ↦ α k.castSucc
    have hβ_deg : β.degree = 4 := by
      change β.sum (fun _ n ↦ n) = 4
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simp only [Fin.sum_univ_four, β, Finsupp.equivFunOnFinite_symm_apply_apply]
      change α 0 + α 1 + α 2 + α 3 = 4
      omega
    have hren :
        embedHom45 4
          ⟨monomial β 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hβ_deg)⟩ =
        ⟨monomial α 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hα)⟩ := by
      apply Subtype.ext
      change MvPolynomial.rename Fin.castSucc (monomial β 1) = monomial α 1
      rw [rename_monomial]
      apply congrArg (fun e ↦ monomial e (1 : ℝ))
      ext m
      refine Fin.lastCases ?_ (fun k ↦ ?_) m
      · rw [show Fin.last 4 = (4 : Fin 5) from rfl, h40]
        exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      · rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4)]
        simp [β]
    have hval := congrArg (fun f : Module.Dual ℝ (homogeneousSubmodule (Fin 4) ℝ 4) ↦
      f ⟨monomial β 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hβ_deg)⟩) ht₁
    change ℓ (embedHom45 4 _) = _ at hval
    rw [hren, LinearMap.smul_apply, smul_eq_mul, laplagneDualForm4_monomial hβ_deg] at hval
    rw [hval]
    simp [laplagneDualWeight5_apply_eq, h40, β]
  · by_cases h44 : α 4 = 4
    · have hα_eq : α = Finsupp.single 4 4 := by
        ext m; fin_cases m <;> simp <;> omega
      subst hα_eq
      simp [laplagneDualWeight5_apply_eq, t₂]
    · -- 1 ≤ α 4 ≤ 3, so some coordinate k ∈ {0, 1, 2, 3} has α k ≥ 1
      have hα4_ge : 1 ≤ α 4 := by omega
      have hex : ∃ k : Fin 4, 1 ≤ α k.castSucc := by
        by_contra! hlt
        have h0 : α 0 < 1 := hlt 0
        have h1 : α 1 < 1 := hlt 1
        have h2 : α 2 < 1 := hlt 2
        have h3 : α 3 < 1 := hlt 3
        omega
      obtain ⟨k, hk⟩ := hex
      let γ : (Fin 5) →₀ ℕ := α - (Finsupp.single k.castSucc 1 + Finsupp.single 4 1)
      have hα_split : Finsupp.single k.castSucc 1 + Finsupp.single 4 1 + γ = α := by
        ext m
        simp only [γ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hmk : k.castSucc = m
        · subst hmk
          have hne : (4 : Fin 5) ≠ k.castSucc := (Fin.castSucc_lt_last k).ne'
          simp only [↓reduceIte, hne]
          omega
        · by_cases hm4 : (4 : Fin 5) = m
          · subst hm4
            simp only [hmk, ↓reduceIte]
            omega
          · simp [hmk, hm4]
      have hγ_deg : γ.degree = 2 := by
        have := congrArg Finsupp.degree hα_split
        rw [hα, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single] at this
        omega
      let idx : Fin 8 := ⟨4 + k.1, by omega⟩
      have hp_idx : laplagneP5 idx = X k.castSucc * X 4 := by
        fin_cases k <;> rfl
      let q : homogeneousSubmodule (Fin 5) ℝ 2 :=
        ⟨monomial γ 1, (mem_homogeneousSubmodule 2 _).mpr (isHomogeneous_monomial 1 hγ_deg)⟩
      have hmul :
          (⟨monomial α 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hα)⟩ :
            homogeneousSubmodule (Fin 5) ℝ 4) =
          ⟨(laplagneP5Hom idx : MvPolynomial (Fin 5) ℝ) * (q : MvPolynomial (Fin 5) ℝ),
            mul_mem_homogeneousSubmodule_two_mul (laplagneP5Hom idx) q⟩ := by
        apply Subtype.ext
        change monomial α 1 = laplagneP5 idx * monomial γ 1
        rw [hp_idx, ← pow_one (X k.castSucc), ← pow_one (X (4 : Fin 5)),
          X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial,
          one_mul, one_mul, hα_split]
      rw [hmul]
      have hzero : ℓ ⟨(laplagneP5Hom idx : MvPolynomial (Fin 5) ℝ) * (q : MvPolynomial (Fin 5) ℝ),
          mul_mem_homogeneousSubmodule_two_mul (laplagneP5Hom idx) q⟩ = 0 := hℓ idx q
      rw [hzero]
      simp [laplagneDualWeight5_apply_eq, h40, h44]

private lemma laplagneDualForm5_eq_linComb (t₁ t₂ : ℝ) :
    laplagneDualForm5 t₁ t₂ =
      t₁ • laplagneDualForm5 1 0 + t₂ • laplagneDualForm5 0 1 := by
  apply (TauCeti.homogeneousMonomialBasis (σ := Fin 5) (R := ℝ) 4).ext
  intro s
  have hs_eq : TauCeti.homogeneousMonomialBasis (σ := Fin 5) (R := ℝ) 4 s =
      ⟨monomial s.1 1, (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 s.2)⟩ :=
    Subtype.ext (TauCeti.coe_homogeneousMonomialBasis 4 s)
  rw [hs_eq, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul,
    laplagneDualForm5_monomial t₁ t₂ s.2,
    laplagneDualForm5_monomial 1 0 s.2,
    laplagneDualForm5_monomial 0 1 s.2]
  simp only [laplagneDualWeight5_apply_eq]
  split_ifs <;> ring

/-- `laplagneDualAnnihilator5` is spanned by `laplagneDualForm5 1 0` and
`laplagneDualForm5 0 1`. -/
theorem laplagneDualAnnihilator5_eq_span :
    laplagneDualAnnihilator5 =
      Submodule.span ℝ {laplagneDualForm5 1 0, laplagneDualForm5 0 1} := by
  ext ℓ
  rw [mem_laplagneDualAnnihilator5_iff_exists, Submodule.mem_span_pair]
  refine ⟨fun ⟨t₁, t₂, ht⟩ ↦ ⟨t₁, t₂, (ht.trans (laplagneDualForm5_eq_linComb t₁ t₂)).symm⟩,
    fun ⟨t₁, t₂, ht⟩ ↦ ⟨t₁, t₂, ht.symm.trans (laplagneDualForm5_eq_linComb t₁ t₂).symm⟩⟩

private lemma linearIndependent_laplagneMatrixQ_basis :
    LinearIndependent ℝ ![laplagneMatrixQ 1 0, laplagneMatrixQ 0 1] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h00 := congrArg (fun M : Matrix (Fin 15) (Fin 15) ℝ ↦ M 0 0) hc
  have h14 := congrArg (fun M : Matrix (Fin 15) (Fin 15) ℝ ↦ M 14 14) hc
  simp [Fin.sum_univ_two, laplagneMatrixQ_apply_eq, laplagneMatrixA_def,
    isPureSqIdx42_def] at h00 h14
  intro i
  fin_cases i
  · simpa using h00
  · simpa using h14

private lemma linearIndependent_laplagneDualForm5_basis :
    LinearIndependent ℝ ![laplagneDualForm5 1 0, laplagneDualForm5 0 1] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hd0 : (Finsupp.single (0 : Fin 5) 4).degree = 4 := by simp
  have hd4 : (Finsupp.single (4 : Fin 5) 4).degree = 4 := by simp
  let m0 : homogeneousSubmodule (Fin 5) ℝ 4 :=
    ⟨monomial (Finsupp.single 0 4) 1,
      (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hd0)⟩
  let m4 : homogeneousSubmodule (Fin 5) ℝ 4 :=
    ⟨monomial (Finsupp.single 4 4) 1,
      (mem_homogeneousSubmodule 4 _).mpr (isHomogeneous_monomial 1 hd4)⟩
  have h0 := congrArg (fun ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 5) ℝ 4) ↦ ℓ m0) hc
  have h4 := congrArg (fun ℓ : Module.Dual ℝ (homogeneousSubmodule (Fin 5) ℝ 4) ↦ ℓ m4) hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, m0, m4,
    laplagneDualForm5_monomial _ _ hd0, laplagneDualForm5_monomial _ _ hd4,
    laplagneDualWeight5_apply_eq, laplagneDualWeight4_def] at h0 h4
  norm_num at h0 h4
  intro i
  fin_cases i
  · simpa using h0
  · simpa using h4

/-- `laplagneDualAnnihilator5` has dimension 2 over `ℝ`. -/
theorem finrank_laplagneDualAnnihilator5 :
    Module.finrank ℝ laplagneDualAnnihilator5 = 2 := by
  have hrange : Set.range ![laplagneDualForm5 1 0, laplagneDualForm5 0 1] =
      {laplagneDualForm5 1 0, laplagneDualForm5 0 1} := by
    ext x
    simp [or_comm]
  rw [laplagneDualAnnihilator5_eq_span, ← hrange,
    finrank_span_eq_card linearIndependent_laplagneDualForm5_basis]
  simp

private noncomputable def sosDualToMatrix52 :
    Module.Dual ℝ (homogeneousSubmodule (Fin 5) ℝ 4) →ₗ[ℝ] Matrix (Fin 15) (Fin 15) ℝ where
  toFun ℓ := LinearMap.BilinForm.toMatrix basis52 (sosDualBilinForm ℓ)
  map_add' ℓ₁ ℓ₂ := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]
  map_smul' c ℓ := by
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]

/-- The matrix space $E = \{Q(t_1, t_2) : t_1, t_2 \in \mathbb{R}\}$ obtained as the image of
`laplagneDualAnnihilator5` under the Gram-matrix representation in `basis52`. -/
noncomputable def laplagneMatrixSpaceE : Submodule ℝ (Matrix (Fin 15) (Fin 15) ℝ) :=
  laplagneDualAnnihilator5.map sosDualToMatrix52

/-- Definitional formula for `laplagneMatrixSpaceE`. -/
theorem laplagneMatrixSpaceE_def :
    laplagneMatrixSpaceE =
      laplagneDualAnnihilator5.map
        ({ toFun := fun ℓ ↦ LinearMap.BilinForm.toMatrix basis52 (sosDualBilinForm ℓ)
           map_add' := fun ℓ₁ ℓ₂ ↦ by ext i j; simp [LinearMap.BilinForm.toMatrix_apply]
           map_smul' := fun c ℓ ↦ by ext i j; simp [LinearMap.BilinForm.toMatrix_apply] } :
          Module.Dual ℝ (homogeneousSubmodule (Fin 5) ℝ 4) →ₗ[ℝ]
            Matrix (Fin 15) (Fin 15) ℝ) := by
  ext M
  simp [laplagneMatrixSpaceE, sosDualToMatrix52]

/-- A matrix `M : Matrix (Fin 15) (Fin 15) ℝ` belongs to `laplagneMatrixSpaceE` if and only if
`M = laplagneMatrixQ t₁ t₂` for some `t₁, t₂ : ℝ`. -/
theorem mem_laplagneMatrixSpaceE_iff {M : Matrix (Fin 15) (Fin 15) ℝ} :
    M ∈ laplagneMatrixSpaceE ↔ ∃ t₁ t₂ : ℝ, M = laplagneMatrixQ t₁ t₂ := by
  simp only [laplagneMatrixSpaceE, Submodule.mem_map, mem_laplagneDualAnnihilator5_iff_exists]
  refine ⟨fun ⟨ℓ, ⟨t₁, t₂, hℓ⟩, hM⟩ ↦ ⟨t₁, t₂, ?_⟩, fun ⟨t₁, t₂, hM⟩ ↦
    ⟨laplagneDualForm5 t₁ t₂, ⟨t₁, t₂, rfl⟩, ?_⟩⟩
  · rw [← hM, hℓ]
    exact toMatrix_sosDualBilinForm_laplagneDualForm5 t₁ t₂
  · rw [hM]
    exact toMatrix_sosDualBilinForm_laplagneDualForm5 t₁ t₂

private lemma laplagneMatrixQ_eq_linComb_mat (t₁ t₂ : ℝ) :
    laplagneMatrixQ t₁ t₂ = t₁ • laplagneMatrixQ 1 0 + t₂ • laplagneMatrixQ 0 1 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, laplagneMatrixQ_apply_eq]
  split_ifs <;> ring

/-- `laplagneMatrixSpaceE` has dimension 2 over `ℝ`. -/
theorem finrank_laplagneMatrixSpaceE :
    Module.finrank ℝ laplagneMatrixSpaceE = 2 := by
  have hspan : laplagneMatrixSpaceE =
      Submodule.span ℝ (Set.range ![laplagneMatrixQ 1 0, laplagneMatrixQ 0 1]) := by
    have hrange : Set.range ![laplagneMatrixQ 1 0, laplagneMatrixQ 0 1] =
        {laplagneMatrixQ 1 0, laplagneMatrixQ 0 1} := by
      ext M
      simp [or_comm]
    rw [hrange]
    ext M
    rw [mem_laplagneMatrixSpaceE_iff, Submodule.mem_span_pair]
    refine ⟨fun ⟨t₁, t₂, hM⟩ ↦ ⟨t₁, t₂, (hM.trans (laplagneMatrixQ_eq_linComb_mat t₁ t₂)).symm⟩,
      fun ⟨t₁, t₂, hM⟩ ↦ ⟨t₁, t₂, hM.symm.trans (laplagneMatrixQ_eq_linComb_mat t₁ t₂).symm⟩⟩
  rw [hspan, finrank_span_eq_card linearIndependent_laplagneMatrixQ_basis]
  simp

end FiveVarAnnihilator

/-! ### 3. Kernel dimensions of $A$ and $Q(1, 1)$ -/

section KernelDimensions

/-- The kernel of `laplagneMatrixA` has dimension 4 over `ℝ`. -/
theorem finrank_ker_laplagneMatrixA :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin laplagneMatrixA)) = 4 := by
  have hker : LinearMap.ker (Matrix.mulVecLin laplagneMatrixA) =
      Submodule.map basis42.equivFun.toLinearMap
        (Submodule.span ℝ (Set.range laplagneP4Hom)) := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map,
      LinearEquiv.coe_toLinearMap, laplagneMatrixA_mulVec_eq_zero_iff]
    refine ⟨fun hv ↦ ⟨basis42.equivFun.symm v, hv, basis42.equivFun.apply_symm_apply v⟩,
      fun ⟨p, hp, hpv⟩ ↦ ?_⟩
    rw [← hpv, basis42.equivFun.symm_apply_apply]
    exact hp
  have hli : LinearIndependent ℝ laplagneP4Hom :=
    linearIndependent_laplagneP4.of_comp (homogeneousSubmodule (Fin 4) ℝ 2).subtype
  rw [hker, LinearEquiv.finrank_map_eq, finrank_span_eq_card hli]
  simp

/-- The kernel of `laplagneMatrixQ 1 1` has dimension 8 over `ℝ`. -/
theorem finrank_ker_laplagneMatrixQ_one_one :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (laplagneMatrixQ 1 1))) = 8 := by
  have hker : LinearMap.ker (Matrix.mulVecLin (laplagneMatrixQ 1 1)) =
      Submodule.map basis52.equivFun.toLinearMap
        (Submodule.span ℝ (Set.range laplagneP5Hom)) := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map,
      LinearEquiv.coe_toLinearMap, laplagneMatrixQ_one_one_mulVec_eq_zero_iff]
    refine ⟨fun hv ↦ ⟨basis52.equivFun.symm v, hv, basis52.equivFun.apply_symm_apply v⟩,
      fun ⟨p, hp, hpv⟩ ↦ ?_⟩
    rw [← hpv, basis52.equivFun.symm_apply_apply]
    exact hp
  have hli : LinearIndependent ℝ laplagneP5Hom :=
    linearIndependent_laplagneP5.of_comp (homogeneousSubmodule (Fin 5) ℝ 2).subtype
  rw [hker, LinearEquiv.finrank_map_eq, finrank_span_eq_card hli]
  simp

end KernelDimensions

end Papers.arxiv_2306_05959
