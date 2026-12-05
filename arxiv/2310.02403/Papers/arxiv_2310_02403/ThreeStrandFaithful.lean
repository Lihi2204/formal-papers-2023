module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, Oded
   Yacobi, "4-Strand Burau is Unfaithful Modulo 5", arXiv:2310.02403,
   https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joel Gibson, Geordie Williamson, and Oded
Yacobi, "4-strand Burau is unfaithful modulo 5", arXiv:2310.02403 (v1),
https://arxiv.org/abs/2310.02403v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2310_02403/README.md.
-/

public import Papers.arxiv_2310_02403.BurauProjlen

/-!
# Faithfulness of the $3$-Strand Burau Representation and $4$-Strand Counterexample

Formalization of Proposition 3.4 and the $4$-strand counterexample
$\sigma = \widetilde{s_1 s_2 s_1 s_3}$ from Section 3 of Joel Gibson, Geordie Williamson, and Oded
Yacobi, *4-strand Burau is unfaithful modulo 5* (`arXiv:2310.02403v1`), in Lean with standard
axioms.

## Main declarations

- **Column degree and valuation**: `colDeg`, `colVal`, `colDeg_unit_T_mul`, `colVal_unit_T_mul`,
  `colDeg_add_eq_left`, `colDeg_add_eq_right`, `colVal_add_eq_left`, `colVal_add_eq_right`.
- **Three-strand trichotomy and faithfulness**:
  `burauLaurentMat_three_trichotomy`, `projlen_burauLaurentMat_three`,
  `burauLaurentRep_three_injective`, `burauModRep_three_injective`.
- **Four-strand counterexample**: `fourStrandExamplePerm`, `fourStrandExample`,
  `burauLaurentMat_fourStrandExample`, `projlen_burauLaurentMat_fourStrandExample`,
  `not_even_projlen_burauLaurentMat_fourStrandExample`, `rightDescents_fourStrandExamplePerm`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.02403v1`):

- **Section 3, Proposition 3.4** (`main.tex`, lines 654–677):
  `burauLaurentMat_three_trichotomy`, `projlen_burauLaurentMat_three`,
  `burauLaurentRep_three_injective`, `burauModRep_three_injective`.
- **Section 3, $4$-strand counterexample $\sigma = \widetilde{s_1 s_2 s_1 s_3}$** (`main.tex`,
  lines 681–691): `fourStrandExamplePerm`, `fourStrandExample`,
  `burauLaurentMat_fourStrandExample`, `projlen_burauLaurentMat_fourStrandExample`,
  `not_even_projlen_burauLaurentMat_fourStrandExample`, `rightDescents_fourStrandExamplePerm`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Equiv.Perm TauCeti TauCeti.BraidGroup TauCeti.KnotTheory LaurentPolynomial

namespace Papers.arxiv_2310_02403

section ThreeStrandProp

variable {R : Type*} [CommRing R]

lemma degree_add_eq_left {f g : LaurentPolynomial R} (h : g.degree < f.degree) :
    (f + g).degree = f.degree := by
  apply le_antisymm
  · rw [LaurentPolynomial.degree, Finset.max_le_iff]
    intro m hm
    by_cases hfm : m ∈ f.coeff.support
    · exact Finset.le_max hfm
    · have hgm : m ∈ g.coeff.support := by
        simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
          Pi.add_apply] at hm hfm ⊢
        rw [not_not.mp hfm, zero_add] at hm
        exact hm
      exact (Finset.le_max hgm).trans h.le
  · cases hd : f.degree with
    | bot =>
      rw [hd] at h
      exact absurd h (not_lt_of_ge bot_le)
    | coe d =>
      have hne : f.coeff.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : f.degree = ⊥ := by rw [LaurentPolynomial.degree, hemp]; rfl
        rw [this] at hd
        exact absurd hd (by simp)
      have hd_mem : d ∈ f.coeff.support := by
        rcases Finset.exists_max_image f.coeff.support id hne with ⟨m, hm, hmax⟩
        have hsup : f.coeff.support.max = (m : WithBot ℤ) := by
          apply le_antisymm
          · exact Finset.max_le fun x hx ↦ WithBot.coe_le_coe.mpr (hmax x hx)
          · exact Finset.le_max hm
        rw [LaurentPolynomial.degree, hsup] at hd
        injection hd with hmd
        rwa [← hmd]
      have hnot_g : d ∉ g.coeff.support := by
        intro hgd
        have hle : (d : WithBot ℤ) ≤ g.degree := Finset.le_max hgd
        rw [hd] at h
        exact not_lt_of_ge hle h
      have hfg_mem : d ∈ (f + g).coeff.support := by
        simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
          Pi.add_apply, not_not] at hd_mem hnot_g ⊢
        rw [hnot_g, add_zero]
        exact hd_mem
      exact Finset.le_max hfg_mem

lemma degree_add_eq_right {f g : LaurentPolynomial R} (h : f.degree < g.degree) :
    (f + g).degree = g.degree := by
  rw [add_comm]
  exact degree_add_eq_left h

lemma laurentVal_add_eq_left {f g : LaurentPolynomial R} (h : laurentVal f < laurentVal g) :
    laurentVal (f + g) = laurentVal f := by
  apply le_antisymm
  · cases hv : laurentVal f with
    | top =>
      rw [hv] at h
      exact absurd h (not_lt_of_ge le_top)
    | coe v =>
      have hne : f.coeff.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have : laurentVal f = ⊤ := by rw [laurentVal_def, hemp]; rfl
        rw [this] at hv
        exact absurd hv (by simp)
      have hv_mem : v ∈ f.coeff.support := by
        rcases Finset.exists_min_image f.coeff.support id hne with ⟨m, hm, hmin⟩
        have hinf : f.coeff.support.min = (m : WithTop ℤ) := by
          apply le_antisymm
          · exact Finset.min_le hm
          · exact Finset.le_min fun x hx ↦ WithTop.coe_le_coe.mpr (hmin x hx)
        rw [laurentVal_def, hinf] at hv
        injection hv with hmv
        rwa [← hmv]
      have hnot_g : v ∉ g.coeff.support := by
        intro hgv
        have hle : laurentVal g ≤ (v : WithTop ℤ) := Finset.min_le hgv
        rw [hv] at h
        exact not_lt_of_ge hle h
      have hfg_mem : v ∈ (f + g).coeff.support := by
        simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
          Pi.add_apply, not_not] at hv_mem hnot_g ⊢
        rw [hnot_g, add_zero]
        exact hv_mem
      exact Finset.min_le hfg_mem
  · cases hv : laurentVal f with
    | top =>
      rw [hv] at h
      exact absurd h (not_lt_of_ge le_top)
    | coe v =>
      rw [laurentVal_def]; refine Finset.le_inf fun m hm ↦ ?_
      by_cases hfm : m ∈ f.coeff.support
      · rw [← hv]
        exact Finset.min_le hfm
      · have hgm : m ∈ g.coeff.support := by
          simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
            Pi.add_apply] at hm hfm ⊢
          rw [not_not.mp hfm, zero_add] at hm
          exact hm
        rw [← hv]
        exact h.le.trans (Finset.min_le hgm)

lemma laurentVal_add_eq_right {f g : LaurentPolynomial R} (h : laurentVal g < laurentVal f) :
    laurentVal (f + g) = laurentVal g := by
  rw [add_comm]
  exact laurentVal_add_eq_left h

@[simp]
lemma degree_neg (f : LaurentPolynomial R) : (-f).degree = f.degree := by
  have hsupp : (-f).coeff.support = f.coeff.support := by
    ext m; simp
  rw [LaurentPolynomial.degree, LaurentPolynomial.degree, hsupp]

@[simp]
lemma laurentVal_neg (f : LaurentPolynomial R) : laurentVal (-f) = laurentVal f := by
  have hsupp : (-f).coeff.support = f.coeff.support := by
    ext m; simp
  rw [laurentVal_def, laurentVal_def, hsupp]

/-- Column degree of a $2$-vector over `LaurentPolynomial R` in `WithBot ℤ`. -/
def colDeg (c : Fin 2 → LaurentPolynomial R) : WithBot ℤ :=
  (c 0).degree ⊔ (c 1).degree

/-- Column valuation of a $2$-vector over `LaurentPolynomial R` in `WithTop ℤ`. -/
def colVal (c : Fin 2 → LaurentPolynomial R) : WithTop ℤ :=
  laurentVal (c 0) ⊓ laurentVal (c 1)

private lemma matrixDegWithBot_fin2 (A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) :
    matrixDegWithBot A = colDeg (A.col 0) ⊔ colDeg (A.col 1) := by
  simp only [matrixDegWithBot_def, colDeg, Matrix.col_apply]
  have huniv : (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
    decide
  rw [huniv]
  simp [sup_assoc, sup_left_comm]

private lemma matrixValWithTop_fin2 (A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) :
    matrixValWithTop A = colVal (A.col 0) ⊓ colVal (A.col 1) := by
  simp only [matrixValWithTop_def, colVal, Matrix.col_apply]
  have huniv : (Finset.univ : Finset (Fin 2 × Fin 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
    decide
  rw [huniv]
  simp [inf_assoc, inf_left_comm]

lemma colDeg_unit_T_mul (u : Rˣ) (k : ℤ) (c : Fin 2 → LaurentPolynomial R) :
    colDeg (fun r ↦ C (u : R) * T k * c r) = colDeg c + (k : WithBot ℤ) := by
  have hterm (r : Fin 2) : (C (u : R) * T k * c r).degree = (c r).degree + (k : WithBot ℤ) := by
    have hstep : C (u : R) * T k * c r = C (u : R) * (c r * T k) := by rw [mul_assoc, T_mul]
    rw [hstep, degree_C_unit_mul, degree_mul_T]
  simp only [colDeg, hterm]
  cases hd0 : (c 0).degree <;> cases hd1 : (c 1).degree
  · rfl
  · rfl
  · rfl
  · rename_i a b
    change (((a + k : ℤ) ⊔ (b + k : ℤ) : ℤ) : WithBot ℤ) = (((a ⊔ b : ℤ) + k : ℤ) : WithBot ℤ)
    rw [sup_add]

lemma colVal_unit_T_mul (u : Rˣ) (k : ℤ) (c : Fin 2 → LaurentPolynomial R) :
    colVal (fun r ↦ C (u : R) * T k * c r) = colVal c + (k : WithTop ℤ) := by
  have hterm (r : Fin 2) :
      laurentVal (C (u : R) * T k * c r) = laurentVal (c r) + (k : WithTop ℤ) := by
    have hstep : C (u : R) * T k * c r = C (u : R) * (c r * T k) := by rw [mul_assoc, T_mul]
    rw [hstep, laurentVal_C_unit_mul, laurentVal_mul_T]
  simp only [colVal, hterm]
  cases hv0 : laurentVal (c 0) <;> cases hv1 : laurentVal (c 1)
  · rfl
  · rfl
  · rfl
  · rename_i a b
    change (((a + k : ℤ) ⊓ (b + k : ℤ) : ℤ) : WithTop ℤ) = (((a ⊓ b : ℤ) + k : ℤ) : WithTop ℤ)
    rw [inf_add]

lemma colDeg_add_eq_left {c₁ c₂ : Fin 2 → LaurentPolynomial R} {d₁ : ℤ}
    (h₁ : colDeg c₁ = (d₁ : WithBot ℤ)) (h₂ : colDeg c₂ < (d₁ : WithBot ℤ)) :
    colDeg (fun r ↦ c₁ r + c₂ r) = (d₁ : WithBot ℤ) := by
  have hle_all (r : Fin 2) : (c₁ r + c₂ r).degree ≤ (d₁ : WithBot ℤ) := by
    have hc1 : (c₁ r).degree ≤ (d₁ : WithBot ℤ) := by
      fin_cases r
      · exact le_sup_left.trans h₁.le
      · exact le_sup_right.trans h₁.le
    have hc2 : (c₂ r).degree ≤ (d₁ : WithBot ℤ) := by
      fin_cases r
      · exact le_sup_left.trans h₂.le
      · exact le_sup_right.trans h₂.le
    rw [LaurentPolynomial.degree, Finset.max_le_iff]
    intro m hm
    by_cases hfm : m ∈ (c₁ r).coeff.support
    · exact (Finset.le_max hfm).trans hc1
    · have hgm : m ∈ (c₂ r).coeff.support := by
        simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
          Pi.add_apply] at hm hfm ⊢
        rw [not_not.mp hfm, zero_add] at hm
        exact hm
      exact (Finset.le_max hgm).trans hc2
  apply le_antisymm
  · exact sup_le (hle_all 0) (hle_all 1)
  · have hex : (c₁ 0).degree = (d₁ : WithBot ℤ) ∨ (c₁ 1).degree = (d₁ : WithBot ℤ) := by
      cases hd0 : (c₁ 0).degree <;> cases hd1 : (c₁ 1).degree
      · simp [colDeg, hd0, hd1] at h₁
      · simp only [colDeg, hd0, hd1, bot_sup_eq] at h₁
        exact Or.inr h₁
      · simp only [colDeg, hd0, hd1, sup_bot_eq] at h₁
        exact Or.inl h₁
      · rename_i a b
        have hab : max a b = d₁ := by
          rw [colDeg, hd0, hd1, ← WithBot.coe_sup, WithBot.coe_inj] at h₁
          exact h₁
        rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl (congrArg WithBot.some (h.symm.trans hab))
        · exact Or.inr (congrArg WithBot.some (h.symm.trans hab))
    rcases hex with hr0 | hr1
    · have hlt0 : (c₂ 0).degree < (c₁ 0).degree := by
        rw [hr0]; exact lt_of_le_of_lt le_sup_left h₂
      have heq0 := degree_add_eq_left hlt0
      rw [hr0] at heq0
      exact heq0 ▸ le_sup_left
    · have hlt1 : (c₂ 1).degree < (c₁ 1).degree := by
        rw [hr1]; exact lt_of_le_of_lt le_sup_right h₂
      have heq1 := degree_add_eq_left hlt1
      rw [hr1] at heq1
      exact heq1 ▸ le_sup_right

lemma colDeg_add_eq_right {c₁ c₂ : Fin 2 → LaurentPolynomial R} {d₂ : ℤ}
    (h₁ : colDeg c₁ < (d₂ : WithBot ℤ)) (h₂ : colDeg c₂ = (d₂ : WithBot ℤ)) :
    colDeg (fun r ↦ c₁ r + c₂ r) = (d₂ : WithBot ℤ) := by
  simpa only [add_comm] using colDeg_add_eq_left h₂ h₁

lemma colVal_add_eq_left {c₁ c₂ : Fin 2 → LaurentPolynomial R} {v₁ : ℤ}
    (h₁ : colVal c₁ = (v₁ : WithTop ℤ)) (h₂ : (v₁ : WithTop ℤ) < colVal c₂) :
    colVal (fun r ↦ c₁ r + c₂ r) = (v₁ : WithTop ℤ) := by
  have hge_all (r : Fin 2) : (v₁ : WithTop ℤ) ≤ laurentVal (c₁ r + c₂ r) := by
    have hc1 : (v₁ : WithTop ℤ) ≤ laurentVal (c₁ r) := by
      fin_cases r
      · exact h₁.ge.trans inf_le_left
      · exact h₁.ge.trans inf_le_right
    have hc2 : (v₁ : WithTop ℤ) ≤ laurentVal (c₂ r) := by
      fin_cases r
      · exact h₂.le.trans inf_le_left
      · exact h₂.le.trans inf_le_right
    rw [laurentVal_def]; refine Finset.le_inf fun m hm ↦ ?_
    by_cases hfm : m ∈ (c₁ r).coeff.support
    · exact hc1.trans (Finset.min_le hfm)
    · have hgm : m ∈ (c₂ r).coeff.support := by
        simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
          Pi.add_apply] at hm hfm ⊢
        rw [not_not.mp hfm, zero_add] at hm
        exact hm
      exact hc2.trans (Finset.min_le hgm)
  apply le_antisymm
  · have hex : laurentVal (c₁ 0) = (v₁ : WithTop ℤ) ∨ laurentVal (c₁ 1) = (v₁ : WithTop ℤ) := by
      cases hv0 : laurentVal (c₁ 0) <;> cases hv1 : laurentVal (c₁ 1)
      · simp [colVal, hv0, hv1] at h₁
      · simp only [colVal, hv0, hv1, top_inf_eq] at h₁
        exact Or.inr h₁
      · simp only [colVal, hv0, hv1, inf_top_eq] at h₁
        exact Or.inl h₁
      · rename_i a b
        have hab : min a b = v₁ := by
          rw [colVal, hv0, hv1, ← WithTop.coe_inf, WithTop.coe_inj] at h₁
          exact h₁
        rcases min_cases a b with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl (congrArg WithTop.some (h.symm.trans hab))
        · exact Or.inr (congrArg WithTop.some (h.symm.trans hab))
    rcases hex with hr0 | hr1
    · have hlt0 : laurentVal (c₁ 0) < laurentVal (c₂ 0) := by
        rw [hr0]; exact lt_of_lt_of_le h₂ inf_le_left
      have heq0 := laurentVal_add_eq_left hlt0
      rw [hr0] at heq0
      exact inf_le_left.trans heq0.le
    · have hlt1 : laurentVal (c₁ 1) < laurentVal (c₂ 1) := by
        rw [hr1]; exact lt_of_lt_of_le h₂ inf_le_right
      have heq1 := laurentVal_add_eq_left hlt1
      rw [hr1] at heq1
      exact inf_le_right.trans heq1.le
  · exact le_inf (hge_all 0) (hge_all 1)

lemma colVal_add_eq_right {c₁ c₂ : Fin 2 → LaurentPolynomial R} {v₂ : ℤ}
    (h₁ : (v₂ : WithTop ℤ) < colVal c₁) (h₂ : colVal c₂ = (v₂ : WithTop ℤ)) :
    colVal (fun r ↦ c₁ r + c₂ r) = (v₂ : WithTop ℤ) := by
  simpa only [add_comm] using colVal_add_eq_left h₂ h₁

private lemma permCoxeterSystem_length_transposition {n : ℕ} (i : Fin (n - 1)) :
    (permCoxeterSystem n).length (transposition i) = 1 := by
  rw [← permCoxeterSystem_simple i, (permCoxeterSystem n).length_simple]

private lemma positiveLift_mul_of_length_add {n : ℕ} {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    positiveLift (u * v) = positiveLift u * positiveLift v := by
  rw [positiveLift_def, ArtinGroup.simpleLift_def,
    ArtinMonoid.simpleLift_mul_of_length_add h, map_mul,
    ← ArtinGroup.simpleLift_def, ← ArtinGroup.simpleLift_def,
    ← positiveLift_def, ← positiveLift_def]

private lemma strand_val {n : ℕ} (i : Fin (n - 1)) :
    strand i = ⟨(i : ℕ), by omega⟩ := Fin.ext (by simp)

private lemma strandSucc_val {n : ℕ} (i : Fin (n - 1)) :
    strandSucc i = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by simp)

private lemma burauLaurentMat_three_s0 :
    burauLaurentMat R 3 (positiveLift (transposition (n := 3) 0)) =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then -(T (2 : ℤ)) else -(T (1 : ℤ)))
        else (if c = 0 then 0 else 1) := by
  rw [positiveLift_transposition, burauLaurentMat_sigma]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [burauGenMat_apply, T_pow]

private lemma burauLaurentMat_three_s1 :
    burauLaurentMat R 3 (positiveLift (transposition (n := 3) 1)) =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 1 else 0)
        else (if c = 0 then -(T (1 : ℤ)) else -(T (2 : ℤ))) := by
  rw [positiveLift_transposition, burauLaurentMat_sigma]
  ext r c
  fin_cases r <;> fin_cases c <;> simp [burauGenMat_apply, T_pow]

private lemma burauLaurentMat_three_s01 :
    burauLaurentMat R 3 (positiveLift (transposition (n := 3) 0 * transposition 1)) =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then 0 else T (3 : ℤ))
        else (if c = 0 then -(T (1 : ℤ)) else -(T (2 : ℤ))) := by
  have hlen : (permCoxeterSystem 3).length (transposition (n := 3) 0 * transposition 1) =
      (permCoxeterSystem 3).length (transposition (n := 3) 0) +
        (permCoxeterSystem 3).length (transposition (n := 3) 1) := by
    rw [permCoxeterSystem_length_transposition, permCoxeterSystem_length_transposition]
    have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 :=
      transposition_eq_swap_castSucc_succ (m := 2) 0
    have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 :=
      transposition_eq_swap_castSucc_succ (m := 2) 1
    rw [h0, h1, permCoxeterSystem_length_eq_card_inversion]
    decide
  have hmul2 (A B : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) (r c : Fin 2) :
      (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [positiveLift_mul_of_length_add hlen, burauLaurentMat_mul, burauLaurentMat_three_s0,
    burauLaurentMat_three_s1]
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c
  · rw [hmul2]; change (-T (2 : ℤ) : LaurentPolynomial R) * 1 + -T 1 * -T 1 = 0
    rw [mul_one, neg_mul_neg, ← T_add, show T ((1 : ℤ) + 1) = T (2 : ℤ) by rfl, neg_add_cancel]
  · rw [hmul2]; change (-T (2 : ℤ) : LaurentPolynomial R) * 0 + -T 1 * -T 2 = T 3
    rw [mul_zero, zero_add, neg_mul_neg, ← T_add]; rfl
  · rw [hmul2]; change (0 : LaurentPolynomial R) * 1 + 1 * -T 1 = -T 1
    rw [zero_mul, zero_add, one_mul]
  · rw [hmul2]; change (0 : LaurentPolynomial R) * 0 + 1 * -T 2 = -T 2
    rw [zero_mul, zero_add, one_mul]

private lemma burauLaurentMat_three_s10 :
    burauLaurentMat R 3 (positiveLift (transposition (n := 3) 1 * transposition 0)) =
      Matrix.of fun r c : Fin 2 ↦
        if r = 0 then (if c = 0 then -(T (2 : ℤ)) else -(T (1 : ℤ)))
        else (if c = 0 then T (3 : ℤ) else 0) := by
  have hlen : (permCoxeterSystem 3).length (transposition (n := 3) 1 * transposition 0) =
      (permCoxeterSystem 3).length (transposition (n := 3) 1) +
        (permCoxeterSystem 3).length (transposition (n := 3) 0) := by
    rw [permCoxeterSystem_length_transposition, permCoxeterSystem_length_transposition]
    have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 :=
      transposition_eq_swap_castSucc_succ (m := 2) 0
    have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 :=
      transposition_eq_swap_castSucc_succ (m := 2) 1
    rw [h0, h1, permCoxeterSystem_length_eq_card_inversion]
    decide
  have hmul2 (A B : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)) (r c : Fin 2) :
      (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [positiveLift_mul_of_length_add hlen, burauLaurentMat_mul, burauLaurentMat_three_s1,
    burauLaurentMat_three_s0]
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c
  · rw [hmul2]; change (1 : LaurentPolynomial R) * -T 2 + 0 * 0 = -T 2
    rw [one_mul, mul_zero, add_zero]
  · rw [hmul2]; change (1 : LaurentPolynomial R) * -T 1 + 0 * 1 = -T 1
    rw [one_mul, mul_one, add_zero]
  · rw [hmul2]; change (-T (1 : ℤ) : LaurentPolynomial R) * -T 2 + -T 2 * 0 = T 3
    rw [mul_zero, add_zero, neg_mul_neg, ← T_add]; rfl
  · rw [hmul2]; change (-T (1 : ℤ) : LaurentPolynomial R) * -T 1 + -T 2 * 1 = 0
    rw [mul_one, neg_mul_neg, ← T_add, show T ((1 : ℤ) + 1) = T (2 : ℤ) by rfl, add_neg_cancel]

private lemma perm3_cases (w : Equiv.Perm (Fin 3)) (hw1 : w ≠ 1) (hw0 : w ≠ Fin.revPerm) :
    w = transposition (n := 3) 0 ∨ w = transposition (n := 3) 1 ∨
      w = transposition (n := 3) 0 * transposition 1 ∨
      w = transposition (n := 3) 1 * transposition 0 := by
  have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 :=
    transposition_eq_swap_castSucc_succ (m := 2) 0
  have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 :=
    transposition_eq_swap_castSucc_succ (m := 2) 1
  rw [h0, h1]
  revert w hw1 hw0
  decide

private lemma perm3_rightDescents_s0 :
    ∀ i : Fin 2, (permCoxeterSystem 3).IsRightDescent (transposition (n := 3) 0) i ↔ i = 0 := by
  have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 :=
    transposition_eq_swap_castSucc_succ (m := 2) 0
  intro i
  rw [isRightDescent_permCoxeterSystem_iff, strand_val, strandSucc_val, h0]
  fin_cases i <;> decide

private lemma perm3_rightDescents_s1 :
    ∀ i : Fin 2, (permCoxeterSystem 3).IsRightDescent (transposition (n := 3) 1) i ↔ i = 1 := by
  have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 :=
    transposition_eq_swap_castSucc_succ (m := 2) 1
  intro i
  rw [isRightDescent_permCoxeterSystem_iff, strand_val, strandSucc_val, h1]
  fin_cases i <;> decide

private lemma perm3_rightDescents_s01 :
    ∀ i : Fin 2, (permCoxeterSystem 3).IsRightDescent
      (transposition (n := 3) 0 * transposition 1) i ↔ i = 1 := by
  have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 :=
    transposition_eq_swap_castSucc_succ (m := 2) 0
  have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 :=
    transposition_eq_swap_castSucc_succ (m := 2) 1
  intro i
  rw [isRightDescent_permCoxeterSystem_iff, strand_val, strandSucc_val, h0, h1]
  fin_cases i <;> decide

private lemma perm3_rightDescents_s10 :
    ∀ i : Fin 2, (permCoxeterSystem 3).IsRightDescent
      (transposition (n := 3) 1 * transposition 0) i ↔ i = 0 := by
  have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 :=
    transposition_eq_swap_castSucc_succ (m := 2) 0
  have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 :=
    transposition_eq_swap_castSucc_succ (m := 2) 1
  intro i
  rw [isRightDescent_permCoxeterSystem_iff, strand_val, strandSucc_val, h0, h1]
  fin_cases i <;> decide

private lemma perm3_of_leftDescent_sub_zero (w : Equiv.Perm (Fin 3))
    (hr : ∀ i : Fin 2, (permCoxeterSystem 3).IsLeftDescent w i → i = 0)
    (hw1 : w ≠ 1) (hw0 : w ≠ Fin.revPerm) :
    w = transposition (n := 3) 0 ∨ w = transposition (n := 3) 0 * transposition 1 := by
  have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 :=
    transposition_eq_swap_castSucc_succ (m := 2) 0
  have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 :=
    transposition_eq_swap_castSucc_succ (m := 2) 1
  rcases perm3_cases w hw1 hw0 with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exfalso
    have hL : (permCoxeterSystem 3).IsLeftDescent (transposition (n := 3) 1) 1 := by
      rw [isLeftDescent_permCoxeterSystem_iff, strand_val, strandSucc_val,
        inv_eq_of_mul_eq_one_right (transposition_mul_self (n := 3) 1), h1]
      decide
    exact absurd (hr 1 hL) (by decide)
  · exact Or.inr rfl
  · exfalso
    have hL : (permCoxeterSystem 3).IsLeftDescent
        (transposition (n := 3) 1 * transposition 0) 1 := by
      rw [isLeftDescent_permCoxeterSystem_iff, strand_val, strandSucc_val, h0, h1]
      decide
    exact absurd (hr 1 hL) (by decide)

private lemma perm3_of_leftDescent_sub_one (w : Equiv.Perm (Fin 3))
    (hr : ∀ i : Fin 2, (permCoxeterSystem 3).IsLeftDescent w i → i = 1)
    (hw1 : w ≠ 1) (hw0 : w ≠ Fin.revPerm) :
    w = transposition (n := 3) 1 ∨ w = transposition (n := 3) 1 * transposition 0 := by
  have h0 : transposition (n := 3) 0 = Equiv.swap 0 1 :=
    transposition_eq_swap_castSucc_succ (m := 2) 0
  have h1 : transposition (n := 3) 1 = Equiv.swap 1 2 :=
    transposition_eq_swap_castSucc_succ (m := 2) 1
  rcases perm3_cases w hw1 hw0 with rfl | rfl | rfl | rfl
  · exfalso
    have hL : (permCoxeterSystem 3).IsLeftDescent (transposition (n := 3) 0) 0 := by
      rw [isLeftDescent_permCoxeterSystem_iff, strand_val, strandSucc_val,
        inv_eq_of_mul_eq_one_right (transposition_mul_self (n := 3) 0), h0]
      decide
    exact absurd (hr 0 hL) (by decide)
  · exact Or.inl rfl
  · exfalso
    have hL : (permCoxeterSystem 3).IsLeftDescent
        (transposition (n := 3) 0 * transposition 1) 0 := by
      rw [isLeftDescent_permCoxeterSystem_iff, strand_val, strandSucc_val, h0, h1]
      decide
    exact absurd (hr 0 hL) (by decide)
  · exact Or.inr rfl

private lemma step_s0 {A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)}
    {d0 d1 v0 v1 : ℤ}
    (hd0 : colDeg (A.col 0) = (d0 : WithBot ℤ)) (hd1 : colDeg (A.col 1) = (d1 : WithBot ℤ))
    (hv0 : colVal (A.col 0) = (v0 : WithTop ℤ)) (hv1 : colVal (A.col 1) = (v1 : WithTop ℤ))
    (hdle : d1 ≤ d0) (hvle : v1 ≤ v0) :
    let B := A * burauLaurentMat R 3 (positiveLift (transposition (n := 3) 0))
    colDeg (B.col 0) = ((d0 + 2 : ℤ) : WithBot ℤ) ∧
      colDeg (B.col 1) = ((d0 + 1 : ℤ) : WithBot ℤ) ∧
      colVal (B.col 0) = ((v0 + 2 : ℤ) : WithTop ℤ) ∧
      colVal (B.col 1) = (v1 : WithTop ℤ) := by
  intro B
  have hB0 : B.col 0 = fun r ↦ C ((-1 : Rˣ) : R) * T (2 : ℤ) * A.col 0 r := by
    ext r
    dsimp only [B]
    rw [burauLaurentMat_three_s0]
    simp [Matrix.mul_apply]
  have hB1 : B.col 1 = fun r ↦ (C ((-1 : Rˣ) : R) * T (1 : ℤ) * A.col 0 r) + A.col 1 r := by
    ext r
    dsimp only [B]
    rw [burauLaurentMat_three_s0]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB0, colDeg_unit_T_mul, hd0]; rfl
  · rw [hB1]
    refine colDeg_add_eq_left (by rw [colDeg_unit_T_mul, hd0]; rfl) ?_
    rw [hd1]
    exact WithBot.coe_lt_coe.mpr (Int.lt_add_one_of_le hdle)
  · rw [hB0, colVal_unit_T_mul, hv0]; rfl
  · rw [hB1]
    refine colVal_add_eq_right ?_ hv1
    rw [colVal_unit_T_mul, hv0]
    exact WithTop.coe_lt_coe.mpr (Int.lt_add_one_of_le hvle)

private lemma step_s1 {A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)}
    {d0 d1 v0 v1 : ℤ}
    (hd0 : colDeg (A.col 0) = (d0 : WithBot ℤ)) (hd1 : colDeg (A.col 1) = (d1 : WithBot ℤ))
    (hv0 : colVal (A.col 0) = (v0 : WithTop ℤ)) (hv1 : colVal (A.col 1) = (v1 : WithTop ℤ))
    (hdle : d0 ≤ d1) (hvle : v0 ≤ v1) :
    let B := A * burauLaurentMat R 3 (positiveLift (transposition (n := 3) 1))
    colDeg (B.col 0) = ((d1 + 1 : ℤ) : WithBot ℤ) ∧
      colDeg (B.col 1) = ((d1 + 2 : ℤ) : WithBot ℤ) ∧
      colVal (B.col 0) = (v0 : WithTop ℤ) ∧
      colVal (B.col 1) = ((v1 + 2 : ℤ) : WithTop ℤ) := by
  intro B
  have hB0 : B.col 0 = fun r ↦ A.col 0 r + (C ((-1 : Rˣ) : R) * T (1 : ℤ) * A.col 1 r) := by
    ext r
    dsimp only [B]
    rw [burauLaurentMat_three_s1]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hB1 : B.col 1 = fun r ↦ C ((-1 : Rˣ) : R) * T (2 : ℤ) * A.col 1 r := by
    ext r
    dsimp only [B]
    rw [burauLaurentMat_three_s1]
    simp [Matrix.mul_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB0]
    refine colDeg_add_eq_right ?_ (by rw [colDeg_unit_T_mul, hd1]; rfl)
    rw [hd0]
    exact WithBot.coe_lt_coe.mpr (Int.lt_add_one_of_le hdle)
  · rw [hB1, colDeg_unit_T_mul, hd1]; rfl
  · rw [hB0]
    refine colVal_add_eq_left hv0 ?_
    rw [colVal_unit_T_mul, hv1]
    exact WithTop.coe_lt_coe.mpr (Int.lt_add_one_of_le hvle)
  · rw [hB1, colVal_unit_T_mul, hv1]; rfl

private lemma step_s01 {A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)}
    {d0 d1 v0 v1 : ℤ}
    (hd0 : colDeg (A.col 0) = (d0 : WithBot ℤ)) (hd1 : colDeg (A.col 1) = (d1 : WithBot ℤ))
    (hv0 : colVal (A.col 0) = (v0 : WithTop ℤ)) (hv1 : colVal (A.col 1) = (v1 : WithTop ℤ))
    (hdle : d1 ≤ d0) (hvle : v1 ≤ v0) :
    let B := A * burauLaurentMat R 3 (positiveLift (transposition (n := 3) 0 * transposition 1))
    colDeg (B.col 0) = ((d1 + 1 : ℤ) : WithBot ℤ) ∧
      colDeg (B.col 1) = ((d0 + 3 : ℤ) : WithBot ℤ) ∧
      colVal (B.col 0) = ((v1 + 1 : ℤ) : WithTop ℤ) ∧
      colVal (B.col 1) = ((v1 + 2 : ℤ) : WithTop ℤ) := by
  intro B
  have hB0 : B.col 0 = fun r ↦ C ((-1 : Rˣ) : R) * T (1 : ℤ) * A.col 1 r := by
    ext r
    dsimp only [B]
    rw [burauLaurentMat_three_s01]
    simp [Matrix.mul_apply]
  have hB1 : B.col 1 = fun r ↦ (C ((1 : Rˣ) : R) * T (3 : ℤ) * A.col 0 r) +
      (C ((-1 : Rˣ) : R) * T (2 : ℤ) * A.col 1 r) := by
    ext r
    dsimp only [B]
    rw [burauLaurentMat_three_s01]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB0, colDeg_unit_T_mul, hd1]; rfl
  · rw [hB1]
    refine colDeg_add_eq_left (by rw [colDeg_unit_T_mul, hd0]; rfl) ?_
    rw [colDeg_unit_T_mul, hd1, ← WithBot.coe_add]
    exact WithBot.coe_lt_coe.mpr (by omega)
  · rw [hB0, colVal_unit_T_mul, hv1]; rfl
  · rw [hB1]
    refine colVal_add_eq_right ?_ (by rw [colVal_unit_T_mul, hv1]; rfl)
    rw [colVal_unit_T_mul, hv0, ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)

private lemma step_s10 {A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)}
    {d0 d1 v0 v1 : ℤ}
    (hd0 : colDeg (A.col 0) = (d0 : WithBot ℤ)) (hd1 : colDeg (A.col 1) = (d1 : WithBot ℤ))
    (hv0 : colVal (A.col 0) = (v0 : WithTop ℤ)) (hv1 : colVal (A.col 1) = (v1 : WithTop ℤ))
    (hdle : d0 ≤ d1) (hvle : v0 ≤ v1) :
    let B := A * burauLaurentMat R 3 (positiveLift (transposition (n := 3) 1 * transposition 0))
    colDeg (B.col 0) = ((d1 + 3 : ℤ) : WithBot ℤ) ∧
      colDeg (B.col 1) = ((d0 + 1 : ℤ) : WithBot ℤ) ∧
      colVal (B.col 0) = ((v0 + 2 : ℤ) : WithTop ℤ) ∧
      colVal (B.col 1) = ((v0 + 1 : ℤ) : WithTop ℤ) := by
  intro B
  have hB0 : B.col 0 = fun r ↦ (C ((-1 : Rˣ) : R) * T (2 : ℤ) * A.col 0 r) +
      (C ((1 : Rˣ) : R) * T (3 : ℤ) * A.col 1 r) := by
    ext r
    dsimp only [B]
    rw [burauLaurentMat_three_s10]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hB1 : B.col 1 = fun r ↦ C ((-1 : Rˣ) : R) * T (1 : ℤ) * A.col 0 r := by
    ext r
    dsimp only [B]
    rw [burauLaurentMat_three_s10]
    simp [Matrix.mul_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB0]
    refine colDeg_add_eq_right ?_ (by rw [colDeg_unit_T_mul, hd1]; rfl)
    rw [colDeg_unit_T_mul, hd0, ← WithBot.coe_add]
    exact WithBot.coe_lt_coe.mpr (by omega)
  · rw [hB1, colDeg_unit_T_mul, hd0]; rfl
  · rw [hB0]
    refine colVal_add_eq_left (by rw [colVal_unit_T_mul, hv0]; rfl) ?_
    rw [colVal_unit_T_mul, hv1, ← WithTop.coe_add]
    exact WithTop.coe_lt_coe.mpr (by omega)
  · rw [hB1, colVal_unit_T_mul, hv0]; rfl

private lemma projlen_of_colDeg_colVal
    {A : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R)} {d v : ℤ}
    (hd : matrixDegWithBot A = (d : WithBot ℤ)) (hv : matrixValWithTop A = (v : WithTop ℤ)) :
    projlen A = (d - v).toNat := by
  simp [projlen_def, matrixDeg_def, matrixVal_def, hd, hv]

private theorem burauLaurentMat_three_inductive [Nontrivial R] :
    ∀ (l : ℕ) (σ : BraidGroup 3) (hσl : garsideLength σ = l),
      ∃ (d0 d1 v0 v1 : ℤ),
        colDeg ((burauLaurentMat R 3 σ).col 0) = (d0 : WithBot ℤ) ∧
        colDeg ((burauLaurentMat R 3 σ).col 1) = (d1 : WithBot ℤ) ∧
        colVal ((burauLaurentMat R 3 σ).col 0) = (v0 : WithTop ℤ) ∧
        colVal ((burauLaurentMat R 3 σ).col 1) = (v1 : WithTop ℤ) ∧
        projlen (burauLaurentMat R 3 σ) = 2 * l ∧
        ((l = 0 ∧ d0 = d1 ∧ v0 = v1) ∨
         (0 < l ∧ d1 < d0 ∧ v1 < v0 ∧ ∀ (hl0 : 0 < l) (i : Fin 2),
           (permCoxeterSystem 3).IsRightDescent
             ((garsideFactors σ).getLast
               (by intro h; rw [garsideLength_def, h] at hσl; simp at hσl; omega)) i ↔ i = 0) ∨
         (0 < l ∧ d0 < d1 ∧ v0 < v1 ∧ ∀ (hl0 : 0 < l) (i : Fin 2),
           (permCoxeterSystem 3).IsRightDescent
             ((garsideFactors σ).getLast
               (by intro h; rw [garsideLength_def, h] at hσl; simp at hσl; omega)) i ↔ i = 1))
  | 0, σ, hl => by
    rcases (garsideLength_eq_zero_iff σ).mp hl with ⟨k, rfl⟩
    refine ⟨3 * k, 3 * k, 3 * k, 3 * k, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h3 : 2 * ((3 : ℕ) : ℤ) * m = 3 * (2 * m) := by norm_num; ring
        rw [← two_mul, burauLaurentMat_halfTwist_two_mul, h3]
        simp [colDeg, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul, degree_T]
      · have h1 : (-1 : R) ^ (3 + 1) = 1 := by norm_num
        rw [burauLaurentMat_halfTwist_two_mul_add_one, h1, map_one, one_mul]
        simp [colDeg, Matrix.col_apply, antiDiagMat_apply, degree_T]
    · rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h3 : 2 * ((3 : ℕ) : ℤ) * m = 3 * (2 * m) := by norm_num; ring
        rw [← two_mul, burauLaurentMat_halfTwist_two_mul, h3]
        simp [colDeg, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul, degree_T]
      · have h1 : (-1 : R) ^ (3 + 1) = 1 := by norm_num
        rw [burauLaurentMat_halfTwist_two_mul_add_one, h1, map_one, one_mul]
        simp [colDeg, Matrix.col_apply, antiDiagMat_apply, degree_T]
    · rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h3 : 2 * ((3 : ℕ) : ℤ) * m = 3 * (2 * m) := by norm_num; ring
        rw [← two_mul, burauLaurentMat_halfTwist_two_mul, h3]
        simp [colVal, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul, laurentVal_T]
      · have h1 : (-1 : R) ^ (3 + 1) = 1 := by norm_num
        rw [burauLaurentMat_halfTwist_two_mul_add_one, h1, map_one, one_mul]
        simp [colVal, Matrix.col_apply, antiDiagMat_apply, laurentVal_T]
    · rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h3 : 2 * ((3 : ℕ) : ℤ) * m = 3 * (2 * m) := by norm_num; ring
        rw [← two_mul, burauLaurentMat_halfTwist_two_mul, h3]
        simp [colVal, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul, laurentVal_T]
      · have h1 : (-1 : R) ^ (3 + 1) = 1 := by norm_num
        rw [burauLaurentMat_halfTwist_two_mul_add_one, h1, map_one, one_mul]
        simp [colVal, Matrix.col_apply, antiDiagMat_apply, laurentVal_T]
    · rw [← mul_one (halfTwist 3 ^ k), projlen_burauLaurentMat_halfTwist_zpow_mul,
        burauLaurentMat_one, projlen_one_eq_zero]
  | l + 1, σ, hl => by
    have hnf := isGarsideNormalForm_garsideNormalForm σ
    rw [isGarsideNormalForm_iff_forall] at hnf
    rcases hnf with ⟨hσ_eq, hbounds, hchain⟩
    have hlen_pos : 0 < (garsideFactors σ).length := by rw [← garsideLength_def]; omega
    have hne_nil : garsideFactors σ ≠ [] := List.length_pos_iff.mp hlen_pos
    let p := (garsideFactors σ).dropLast
    let w := (garsideFactors σ).getLast hne_nil
    have hsplit : garsideFactors σ = p ++ [w] := (List.dropLast_append_getLast hne_nil).symm
    let σ' := halfTwist 3 ^ garsideDeg σ * (p.map positiveLift).prod
    have hnf' : IsGarsideNormalForm σ' (garsideDeg σ) p := by
      rw [isGarsideNormalForm_iff_forall]
      refine ⟨rfl, fun u hu ↦ hbounds u (hsplit ▸ List.mem_append_left [w] hu), ?_⟩
      rw [hsplit] at hchain
      exact hchain.left_of_append
    have hgnf' : (garsideDeg σ, p) = garsideNormalForm σ' :=
      hnf'.eq_garsideNormalForm (by decide)
    have hfac' : garsideFactors σ' = p := by
      rw [garsideFactors_def, ← hgnf']
    have hlen' : garsideLength σ' = l := by
      rw [garsideLength_def, hfac']
      have hlen_split := congrArg List.length hsplit
      simp only [List.length_append, List.length_singleton, ← garsideLength_def, hl] at hlen_split
      omega
    have hw_bounds : w ≠ 1 ∧ w ≠ Fin.revPerm :=
      hbounds w (hsplit ▸ List.mem_append_right p (by simp))
    have hσ_mul : σ = σ' * positiveLift w := by
      rw [hσ_eq, hsplit, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ← mul_assoc]
    rcases burauLaurentMat_three_inductive l σ' hlen' with
      ⟨d0', d1', v0', v1', hd0', hd1', hv0', hv1', hpl', hcase'⟩
    have hmat_mul : burauLaurentMat R 3 σ =
        burauLaurentMat R 3 σ' * burauLaurentMat R 3 (positiveLift w) := by
      rw [hσ_mul, burauLaurentMat_mul]
    have hlast_eq : (garsideFactors σ).getLast hne_nil = w := rfl
    rcases hcase' with ⟨rfl, rfl, rfl⟩ | ⟨hlpos, hdlt, hvlt, hlast'⟩ | ⟨hlpos, hdlt, hvlt, hlast'⟩
    · have hpl'_eq : d0' = v0' := by
        have hne0' : burauLaurentMat R 3 σ' ≠ 0 := by
          intro h0
          have hdeg_bot : colDeg ((burauLaurentMat R 3 σ').col 0) = ⊥ := by
            simp [colDeg, h0, Matrix.col_apply]
          rw [hd0'] at hdeg_bot
          exact absurd hdeg_bot (by simp)
        have hcoe' := coe_projlen hne0'
        rw [hpl'] at hcoe'
        have hdeg' : matrixDeg (burauLaurentMat R 3 σ') = d0' := by
          have hm : matrixDegWithBot (burauLaurentMat R 3 σ') = (d0' : WithBot ℤ) := by
            rw [matrixDegWithBot_fin2, hd0', hd1', ← WithBot.coe_max]; simp
          simp [matrixDeg_def, hm]
        have hval' : matrixVal (burauLaurentMat R 3 σ') = v0' := by
          have hm : matrixValWithTop (burauLaurentMat R 3 σ') = (v0' : WithTop ℤ) := by
            rw [matrixValWithTop_fin2, hv0', hv1', ← WithTop.coe_min]; simp
          simp [matrixVal_def, hm]
        rw [hdeg', hval'] at hcoe'
        omega
      rcases perm3_cases w hw_bounds.1 hw_bounds.2 with hw_eq | hw_eq | hw_eq | hw_eq
      · rw [hw_eq] at hmat_mul
        rcases step_s0 hd0' hd1' hv0' hv1' le_rfl le_rfl with ⟨hd0, hd1, hv0, hv1⟩
        rw [hmat_mul]
        refine ⟨d0' + 2, d0' + 1, v0' + 2, v0', hd0, hd1, hv0, hv1, ?_,
          Or.inr (Or.inl ⟨Nat.succ_pos 0, by omega, by omega,
            fun _ i ↦ by rw [hlast_eq, hw_eq]; exact perm3_rightDescents_s0 i⟩)⟩
        rw [projlen_of_colDeg_colVal
          (by rw [matrixDegWithBot_fin2, hd0, hd1, ← WithBot.coe_max])
          (by rw [matrixValWithTop_fin2, hv0, hv1, ← WithTop.coe_min])]
        omega
      · rw [hw_eq] at hmat_mul
        rcases step_s1 hd0' hd1' hv0' hv1' le_rfl le_rfl with ⟨hd0, hd1, hv0, hv1⟩
        rw [hmat_mul]
        refine ⟨d0' + 1, d0' + 2, v0', v0' + 2, hd0, hd1, hv0, hv1, ?_,
          Or.inr (Or.inr ⟨Nat.succ_pos 0, by omega, by omega,
            fun _ i ↦ by rw [hlast_eq, hw_eq]; exact perm3_rightDescents_s1 i⟩)⟩
        rw [projlen_of_colDeg_colVal
          (by rw [matrixDegWithBot_fin2, hd0, hd1, ← WithBot.coe_max])
          (by rw [matrixValWithTop_fin2, hv0, hv1, ← WithTop.coe_min])]
        omega
      · rw [hw_eq] at hmat_mul
        rcases step_s01 hd0' hd1' hv0' hv1' le_rfl le_rfl with ⟨hd0, hd1, hv0, hv1⟩
        rw [hmat_mul]
        refine ⟨d0' + 1, d0' + 3, v0' + 1, v0' + 2, hd0, hd1, hv0, hv1, ?_,
          Or.inr (Or.inr ⟨Nat.succ_pos 0, by omega, by omega,
            fun _ i ↦ by rw [hlast_eq, hw_eq]; exact perm3_rightDescents_s01 i⟩)⟩
        rw [projlen_of_colDeg_colVal
          (by rw [matrixDegWithBot_fin2, hd0, hd1, ← WithBot.coe_max])
          (by rw [matrixValWithTop_fin2, hv0, hv1, ← WithTop.coe_min])]
        omega
      · rw [hw_eq] at hmat_mul
        rcases step_s10 hd0' hd1' hv0' hv1' le_rfl le_rfl with ⟨hd0, hd1, hv0, hv1⟩
        rw [hmat_mul]
        refine ⟨d0' + 3, d0' + 1, v0' + 2, v0' + 1, hd0, hd1, hv0, hv1, ?_,
          Or.inr (Or.inl ⟨Nat.succ_pos 0, by omega, by omega,
            fun _ i ↦ by rw [hlast_eq, hw_eq]; exact perm3_rightDescents_s10 i⟩)⟩
        rw [projlen_of_colDeg_colVal
          (by rw [matrixDegWithBot_fin2, hd0, hd1, ← WithBot.coe_max])
          (by rw [matrixValWithTop_fin2, hv0, hv1, ← WithTop.coe_min])]
        omega
    · have hp_ne : p ≠ [] := by
        intro hp0
        rw [garsideLength_def, hfac', hp0, List.length_nil] at hlen'
        omega
      have hchain_pair : ∀ i : Fin 2, (permCoxeterSystem 3).IsLeftDescent w i →
          (permCoxeterSystem 3).IsRightDescent (p.getLast hp_ne) i := by
        rw [hsplit] at hchain
        have hdrop : (p ++ [w]).drop (p.length - 1) = [p.getLast hp_ne, w] := by
          have hp_split : p = p.dropLast ++ [p.getLast hp_ne] :=
            (List.dropLast_append_getLast hp_ne).symm
          have hlen_p : (p.dropLast).length = p.length - 1 := List.length_dropLast
          calc (p ++ [w]).drop (p.length - 1)
              = (p.dropLast ++ ([p.getLast hp_ne] ++ [w])).drop (p.dropLast).length := by
                rw [← hlen_p]
                conv_lhs => rw [hp_split, List.append_assoc]
                rw [List.dropLast_concat]
            _ = [p.getLast hp_ne, w] := List.drop_left
        exact List.isChain_pair.mp (hdrop ▸ hchain.drop (p.length - 1))
      have hlast_p_eq : p.getLast hp_ne = (garsideFactors σ').getLast
          (by intro h; simp [garsideLength_def, h] at hlen'; omega) := by
        simp [hfac']
      have hw_cases := perm3_of_leftDescent_sub_zero w
        (fun i hi ↦ (hlast' hlpos i).mp (hlast_p_eq ▸ hchain_pair i hi)) hw_bounds.1 hw_bounds.2
      have hpl'_eq : d0' - v1' = 2 * (l : ℤ) := by
        have h0' : burauLaurentMat R 3 σ' ≠ 0 := by
          intro h0
          rw [h0, projlen_zero] at hpl'
          omega
        have hcoe := coe_projlen h0'
        rw [hpl'] at hcoe
        have hdeg_eq : matrixDeg (burauLaurentMat R 3 σ') = d0' := by
          have hm : matrixDegWithBot (burauLaurentMat R 3 σ') = (d0' : WithBot ℤ) := by
            rw [matrixDegWithBot_fin2, hd0', hd1', ← WithBot.coe_max]
            congr 1; omega
          simp [matrixDeg_def, hm]
        have hval_eq : matrixVal (burauLaurentMat R 3 σ') = v1' := by
          have hm : matrixValWithTop (burauLaurentMat R 3 σ') = (v1' : WithTop ℤ) := by
            rw [matrixValWithTop_fin2, hv0', hv1', ← WithTop.coe_min]
            congr 1; omega
          simp [matrixVal_def, hm]
        rw [hdeg_eq, hval_eq] at hcoe
        omega
      rcases hw_cases with hw_eq | hw_eq
      · rw [hw_eq] at hmat_mul
        rcases step_s0 hd0' hd1' hv0' hv1' (by omega) (by omega) with ⟨hd0, hd1, hv0, hv1⟩
        rw [hmat_mul]
        refine ⟨d0' + 2, d0' + 1, v0' + 2, v1', hd0, hd1, hv0, hv1, ?_,
          Or.inr (Or.inl ⟨Nat.succ_pos l, by omega, by omega,
            fun _ i ↦ by rw [hlast_eq, hw_eq]; exact perm3_rightDescents_s0 i⟩)⟩
        rw [projlen_of_colDeg_colVal
          (by rw [matrixDegWithBot_fin2, hd0, hd1, ← WithBot.coe_max])
          (by rw [matrixValWithTop_fin2, hv0, hv1, ← WithTop.coe_min])]
        omega
      · rw [hw_eq] at hmat_mul
        rcases step_s01 hd0' hd1' hv0' hv1' (by omega) (by omega) with ⟨hd0, hd1, hv0, hv1⟩
        rw [hmat_mul]
        refine ⟨d1' + 1, d0' + 3, v1' + 1, v1' + 2, hd0, hd1, hv0, hv1, ?_,
          Or.inr (Or.inr ⟨Nat.succ_pos l, by omega, by omega,
            fun _ i ↦ by rw [hlast_eq, hw_eq]; exact perm3_rightDescents_s01 i⟩)⟩
        rw [projlen_of_colDeg_colVal
          (by rw [matrixDegWithBot_fin2, hd0, hd1, ← WithBot.coe_max])
          (by rw [matrixValWithTop_fin2, hv0, hv1, ← WithTop.coe_min])]
        omega
    · have hp_ne : p ≠ [] := by
        intro hp0
        rw [garsideLength_def, hfac', hp0, List.length_nil] at hlen'
        omega
      have hchain_pair : ∀ i : Fin 2, (permCoxeterSystem 3).IsLeftDescent w i →
          (permCoxeterSystem 3).IsRightDescent (p.getLast hp_ne) i := by
        rw [hsplit] at hchain
        have hdrop : (p ++ [w]).drop (p.length - 1) = [p.getLast hp_ne, w] := by
          have hp_split : p = p.dropLast ++ [p.getLast hp_ne] :=
            (List.dropLast_append_getLast hp_ne).symm
          have hlen_p : (p.dropLast).length = p.length - 1 := List.length_dropLast
          calc (p ++ [w]).drop (p.length - 1)
              = (p.dropLast ++ ([p.getLast hp_ne] ++ [w])).drop (p.dropLast).length := by
                rw [← hlen_p]
                conv_lhs => rw [hp_split, List.append_assoc]
                rw [List.dropLast_concat]
            _ = [p.getLast hp_ne, w] := List.drop_left
        exact List.isChain_pair.mp (hdrop ▸ hchain.drop (p.length - 1))
      have hlast_p_eq : p.getLast hp_ne = (garsideFactors σ').getLast
          (by intro h; simp [garsideLength_def, h] at hlen'; omega) := by
        simp [hfac']
      have hw_cases := perm3_of_leftDescent_sub_one w
        (fun i hi ↦ (hlast' hlpos i).mp (hlast_p_eq ▸ hchain_pair i hi)) hw_bounds.1 hw_bounds.2
      have hpl'_eq : d1' - v0' = 2 * (l : ℤ) := by
        have h0' : burauLaurentMat R 3 σ' ≠ 0 := by
          intro h0
          rw [h0, projlen_zero] at hpl'
          omega
        have hcoe := coe_projlen h0'
        rw [hpl'] at hcoe
        have hdeg_eq : matrixDeg (burauLaurentMat R 3 σ') = d1' := by
          have hm : matrixDegWithBot (burauLaurentMat R 3 σ') = (d1' : WithBot ℤ) := by
            rw [matrixDegWithBot_fin2, hd0', hd1', ← WithBot.coe_max]
            congr 1; omega
          simp [matrixDeg_def, hm]
        have hval_eq : matrixVal (burauLaurentMat R 3 σ') = v0' := by
          have hm : matrixValWithTop (burauLaurentMat R 3 σ') = (v0' : WithTop ℤ) := by
            rw [matrixValWithTop_fin2, hv0', hv1', ← WithTop.coe_min]
            congr 1; omega
          simp [matrixVal_def, hm]
        rw [hdeg_eq, hval_eq] at hcoe
        omega
      rcases hw_cases with hw_eq | hw_eq
      · rw [hw_eq] at hmat_mul
        rcases step_s1 hd0' hd1' hv0' hv1' (by omega) (by omega) with ⟨hd0, hd1, hv0, hv1⟩
        rw [hmat_mul]
        refine ⟨d1' + 1, d1' + 2, v0', v1' + 2, hd0, hd1, hv0, hv1, ?_,
          Or.inr (Or.inr ⟨Nat.succ_pos l, by omega, by omega,
            fun _ i ↦ by rw [hlast_eq, hw_eq]; exact perm3_rightDescents_s1 i⟩)⟩
        rw [projlen_of_colDeg_colVal
          (by rw [matrixDegWithBot_fin2, hd0, hd1, ← WithBot.coe_max])
          (by rw [matrixValWithTop_fin2, hv0, hv1, ← WithTop.coe_min])]
        omega
      · rw [hw_eq] at hmat_mul
        rcases step_s10 hd0' hd1' hv0' hv1' (by omega) (by omega) with ⟨hd0, hd1, hv0, hv1⟩
        rw [hmat_mul]
        refine ⟨d1' + 3, d0' + 1, v0' + 2, v0' + 1, hd0, hd1, hv0, hv1, ?_,
          Or.inr (Or.inl ⟨Nat.succ_pos l, by omega, by omega,
            fun _ i ↦ by rw [hlast_eq, hw_eq]; exact perm3_rightDescents_s10 i⟩)⟩
        rw [projlen_of_colDeg_colVal
          (by rw [matrixDegWithBot_fin2, hd0, hd1, ← WithBot.coe_max])
          (by rw [matrixValWithTop_fin2, hv0, hv1, ← WithTop.coe_min])]
        omega

end ThreeStrandProp

/-- Column-degree and column-valuation trichotomy for the $3$-strand reduced Burau representation
(proof of Proposition 3.4). -/
theorem burauLaurentMat_three_trichotomy (R : Type*) [CommRing R] [Nontrivial R]
    (σ : BraidGroup 3) :
    let c₀ := (burauLaurentMat R 3 σ).col 0
    let c₁ := (burauLaurentMat R 3 σ).col 1
    (colDeg c₀ = colDeg c₁ ∧ colVal c₀ = colVal c₁ ∧ ∃ d : ℤ, σ = halfTwist 3 ^ d) ∨
      (colDeg c₁ < colDeg c₀ ∧ colVal c₁ < colVal c₀ ∧
        ∃ hl : garsideFactors σ ≠ [], ∀ i : Fin 2,
          (permCoxeterSystem 3).IsRightDescent ((garsideFactors σ).getLast hl) i ↔ i = 0) ∨
      (colDeg c₀ < colDeg c₁ ∧ colVal c₀ < colVal c₁ ∧
        ∃ hl : garsideFactors σ ≠ [], ∀ i : Fin 2,
          (permCoxeterSystem 3).IsRightDescent ((garsideFactors σ).getLast hl) i ↔ i = 1) := by
  rcases burauLaurentMat_three_inductive (R := R) (garsideLength σ) σ rfl with
    ⟨d0, d1, v0, v1, hd0, hd1, hv0, hv1, _, hcase⟩
  dsimp only
  rcases hcase with ⟨hl0, rfl, rfl⟩ | ⟨hlpos, hdlt, hvlt, hdesc⟩ | ⟨hlpos, hdlt, hvlt, hdesc⟩
  · exact Or.inl ⟨hd0.trans hd1.symm, hv0.trans hv1.symm, (garsideLength_eq_zero_iff σ).mp hl0⟩
  · have hl : garsideFactors σ ≠ [] := by
      intro h; simp [garsideLength_def, h] at hlpos
    refine Or.inr (Or.inl ⟨?_, ?_, hl, fun i ↦ hdesc hlpos i⟩)
    · rw [hd1, hd0]; exact WithBot.coe_lt_coe.mpr hdlt
    · rw [hv1, hv0]; exact WithTop.coe_lt_coe.mpr hvlt
  · have hl : garsideFactors σ ≠ [] := by
      intro h; simp [garsideLength_def, h] at hlpos
    refine Or.inr (Or.inr ⟨?_, ?_, hl, fun i ↦ hdesc hlpos i⟩)
    · rw [hd0, hd1]; exact WithBot.coe_lt_coe.mpr hdlt
    · rw [hv0, hv1]; exact WithTop.coe_lt_coe.mpr hvlt

/-- Proposition 3.4, projective-length formula: for every $\sigma \in B_3$,
$\mathsf{projlen}(\pi_3(\sigma)) = 2 \ell_G(\sigma)$. -/
theorem projlen_burauLaurentMat_three (R : Type*) [CommRing R] [Nontrivial R]
    (σ : BraidGroup 3) :
    projlen (burauLaurentMat R 3 σ) = 2 * garsideLength σ := by
  rcases burauLaurentMat_three_inductive (R := R) (garsideLength σ) σ rfl with
    ⟨_, _, _, _, _, _, _, _, hpl, _⟩
  exact hpl

/-- Proposition 3.4, faithfulness: the $3$-strand reduced Burau
representation $\pi_3 : B_3 \to \mathrm{GL}_2(R[v, v^{-1}])$ is injective over every nontrivial
commutative ring $R$ (in particular over $\mathbb{Z}$ and $\mathbb{F}_p$). -/
theorem burauLaurentRep_three_injective (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Injective (burauLaurentRep R 3) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hmat : burauLaurentMat R 3 σ = 1 := congrArg Units.val hσ
  have hpl : projlen (burauLaurentMat R 3 σ) = 0 := by
    rw [hmat, projlen_one_eq_zero]
  rw [projlen_burauLaurentMat_three] at hpl
  have hl0 : garsideLength σ = 0 := by omega
  rcases (garsideLength_eq_zero_iff σ).mp hl0 with ⟨d, rfl⟩
  have hd0 : d = 0 := (burauLaurentMat_halfTwist_zpow_eq_one_iff R (by decide) d).mp hmat
  subst hd0
  exact zpow_zero _

/-- Modulo-$p$ specialization of Proposition 3.4: $\pi_3 \otimes \mathbb{F}_p$ is faithful for
every prime $p$. -/
theorem burauModRep_three_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (burauModRep p 3) :=
  burauLaurentRep_three_injective (ZMod p)

section FourStrandCounterexample

/-- Permutation $u = s_1 s_2 s_1 s_3 \in S_4$ (`transposition 0 * transposition 1 * transposition 0
* transposition 2`) used in Section 3 to show that Proposition 3.4 fails on $4$ strands. -/
def fourStrandExamplePerm : Equiv.Perm (Fin 4) :=
  transposition (n := 4) 0 * transposition 1 * transposition 0 * transposition 2

/-- Positive lift $\sigma = \widetilde{s_1 s_2 s_1 s_3} \in B_4$. -/
noncomputable def fourStrandExample : BraidGroup 4 :=
  positiveLift fourStrandExamplePerm

private lemma fourStrandExample_eq_prod :
    fourStrandExample = sigma (0 : Fin 3) * sigma 1 * sigma 0 * sigma 2 := by
  have h0 : transposition (n := 4) 0 = Equiv.swap 0 1 :=
    transposition_eq_swap_castSucc_succ (m := 3) 0
  have h1 : transposition (n := 4) 1 = Equiv.swap 1 2 :=
    transposition_eq_swap_castSucc_succ (m := 3) 1
  have h2 : transposition (n := 4) 2 = Equiv.swap 2 3 :=
    transposition_eq_swap_castSucc_succ (m := 3) 2
  have hlen1 : (permCoxeterSystem 4).length (transposition (n := 4) 0 * transposition 1) =
      (permCoxeterSystem 4).length (transposition (n := 4) 0) +
        (permCoxeterSystem 4).length (transposition (n := 4) 1) := by
    rw [permCoxeterSystem_length_transposition, permCoxeterSystem_length_transposition, h0, h1,
      permCoxeterSystem_length_eq_card_inversion]
    decide
  have hlen2 : (permCoxeterSystem 4).length
      (transposition (n := 4) 0 * transposition 1 * transposition 0) =
      (permCoxeterSystem 4).length (transposition (n := 4) 0 * transposition 1) +
        (permCoxeterSystem 4).length (transposition (n := 4) 0) := by
    rw [hlen1, permCoxeterSystem_length_transposition, permCoxeterSystem_length_transposition,
      h0, h1, permCoxeterSystem_length_eq_card_inversion]
    decide
  have hlen3 : (permCoxeterSystem 4).length
      (transposition (n := 4) 0 * transposition 1 * transposition 0 * transposition 2) =
      (permCoxeterSystem 4).length
        (transposition (n := 4) 0 * transposition 1 * transposition 0) +
        (permCoxeterSystem 4).length (transposition (n := 4) 2) := by
    rw [hlen2, hlen1, permCoxeterSystem_length_transposition,
      permCoxeterSystem_length_transposition, permCoxeterSystem_length_transposition, h0, h1, h2,
      permCoxeterSystem_length_eq_card_inversion]
    decide
  rw [fourStrandExample, fourStrandExamplePerm, positiveLift_mul_of_length_add hlen3,
    positiveLift_mul_of_length_add hlen2, positiveLift_mul_of_length_add hlen1,
    positiveLift_transposition, positiveLift_transposition, positiveLift_transposition]

/-- Explicit $3 \times 3$ Burau matrix of $\sigma = \widetilde{s_1 s_2 s_1 s_3} \in B_4$
(`main.tex`, lines 684–688). -/
theorem burauLaurentMat_fourStrandExample (R : Type*) [CommRing R] :
    burauLaurentMat R 4 fourStrandExample =
      Matrix.of fun r c : Fin 3 ↦
        if r = 0 then (if c = 2 then -(T (4 : ℤ)) else 0)
        else if r = 1 then (if c = 1 then T (2 : ℤ) else T (3 : ℤ))
        else (if c = 0 then 0 else if c = 1 then -(T (1 : ℤ)) else -(T (2 : ℤ))) := by
  let M0 : Matrix (Fin 3) (Fin 3) (LaurentPolynomial R) := Matrix.of fun r c : Fin 3 ↦
    if r = 0 then (if c = 0 then -(T (2 : ℤ)) else if c = 1 then -(T (1 : ℤ)) else 0)
    else if r = c then 1 else 0
  let M1 : Matrix (Fin 3) (Fin 3) (LaurentPolynomial R) := Matrix.of fun r c : Fin 3 ↦
    if r = 1 then (if c = 1 then -(T (2 : ℤ)) else -(T (1 : ℤ)))
    else if r = c then 1 else 0
  let M2 : Matrix (Fin 3) (Fin 3) (LaurentPolynomial R) := Matrix.of fun r c : Fin 3 ↦
    if r = 2 then (if c = 1 then -(T (1 : ℤ)) else if c = 2 then -(T (2 : ℤ)) else 0)
    else if r = c then 1 else 0
  have hM0 : burauGenMat (n := 4) (T (1 : ℤ) : LaurentPolynomial R) 0 = M0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [M0, burauGenMat_apply, T_pow]
  have hM1 : burauGenMat (n := 4) (T (1 : ℤ) : LaurentPolynomial R) 1 = M1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [M1, burauGenMat_apply, T_pow]
  have hM2 : burauGenMat (n := 4) (T (1 : ℤ) : LaurentPolynomial R) 2 = M2 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [M2, burauGenMat_apply, T_pow]
  have hmul (A B : Matrix (Fin 3) (Fin 3) (LaurentPolynomial R)) (r c : Fin 3) :
      (A * B) r c = A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]
  have h11 : (T (1 : ℤ) : LaurentPolynomial R) * T 1 = T 2 := by
    rw [← T_add]; rfl
  have h12 : (T (1 : ℤ) : LaurentPolynomial R) * T 2 = T 3 := by
    rw [← T_add]; rfl
  have h21 : (T (2 : ℤ) : LaurentPolynomial R) * T 1 = T 3 := by
    rw [← T_add]; rfl
  have h22 : (T (2 : ℤ) : LaurentPolynomial R) * T 2 = T 4 := by
    rw [← T_add]; rfl
  let M01 : Matrix (Fin 3) (Fin 3) (LaurentPolynomial R) := Matrix.of fun r c : Fin 3 ↦
    if r = 0 then (if c = 0 then 0 else if c = 1 then T (3 : ℤ) else T (2 : ℤ))
    else if r = 1 then
      (if c = 0 then -(T (1 : ℤ)) else if c = 1 then -(T (2 : ℤ)) else -(T (1 : ℤ)))
    else (if c = 2 then 1 else 0)
  have hM01 : M0 * M1 = M01 := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;>
      simp [hmul, M0, M1, M01, h11, h12]
  let M010 : Matrix (Fin 3) (Fin 3) (LaurentPolynomial R) := Matrix.of fun r c : Fin 3 ↦
    if r = 0 then (if c = 0 then 0 else if c = 1 then T (3 : ℤ) else T (2 : ℤ))
    else if r = 1 then (if c = 0 then T (3 : ℤ) else if c = 1 then 0 else -(T (1 : ℤ)))
    else (if c = 2 then 1 else 0)
  have hM010 : M01 * M0 = M010 := by
    refine Matrix.ext fun r c ↦ ?_
    fin_cases r <;> fin_cases c <;>
      simp [hmul, M01, M0, M010, h11, h12]
  rw [fourStrandExample_eq_prod, burauLaurentMat_mul, burauLaurentMat_mul, burauLaurentMat_mul,
    burauLaurentMat_sigma, burauLaurentMat_sigma, burauLaurentMat_sigma,
    hM0, hM1, hM2, hM01, hM010]
  refine Matrix.ext fun r c ↦ ?_
  fin_cases r <;> fin_cases c <;>
    simp [hmul, M010, M2, h11, h12, h21, h22]

/-- $\mathsf{projlen}(\pi_4(\widetilde{s_1 s_2 s_1 s_3})) = 3$ (not even), demonstrating that
Proposition 3.4 does not extend directly to $B_4$. -/
theorem projlen_burauLaurentMat_fourStrandExample (R : Type*) [CommRing R] [Nontrivial R] :
    projlen (burauLaurentMat R 4 fourStrandExample) = 3 := by
  have huniv : (Finset.univ : Finset (Fin 3 × Fin 3)) =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} := by decide
  have hd : matrixDegWithBot (burauLaurentMat R 4 fourStrandExample) = (4 : ℤ) := by
    rw [burauLaurentMat_fourStrandExample, matrixDegWithBot_def, huniv]
    simp only [Finset.sup_insert, Finset.sup_singleton, Matrix.of_apply, ↓reduceIte,
      Fin.reduceEq, degree_neg, degree_zero, degree_T]
    decide
  have hv : matrixValWithTop (burauLaurentMat R 4 fourStrandExample) = (1 : ℤ) := by
    rw [burauLaurentMat_fourStrandExample, matrixValWithTop_def, huniv]
    simp only [Finset.inf_insert, Finset.inf_singleton, Matrix.of_apply, ↓reduceIte,
      Fin.reduceEq, laurentVal_neg, laurentVal_zero, laurentVal_T]
    decide
  simp [projlen_def, matrixDeg_def, matrixVal_def, hd, hv]

/-- $\mathsf{projlen}(\pi_4(\widetilde{s_1 s_2 s_1 s_3})) = 3$ is odd (`¬ Even`). -/
theorem not_even_projlen_burauLaurentMat_fourStrandExample (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Even (projlen (burauLaurentMat R 4 fourStrandExample)) := by
  rw [projlen_burauLaurentMat_fourStrandExample]
  decide

/-- The right descent set of $u = s_1 s_2 s_1 s_3 \in S_4$ is $\{s_1, s_3\}$ (`{0, 2}` in
$0$-indexed coordinates). -/
theorem rightDescents_fourStrandExamplePerm :
    ∀ i : Fin 3, (permCoxeterSystem 4).IsRightDescent fourStrandExamplePerm i ↔ i = 0 ∨ i = 2 := by
  have h0 : transposition (n := 4) 0 = Equiv.swap 0 1 :=
    transposition_eq_swap_castSucc_succ (m := 3) 0
  have h1 : transposition (n := 4) 1 = Equiv.swap 1 2 :=
    transposition_eq_swap_castSucc_succ (m := 3) 1
  have h2 : transposition (n := 4) 2 = Equiv.swap 2 3 :=
    transposition_eq_swap_castSucc_succ (m := 3) 2
  intro i
  rw [isRightDescent_permCoxeterSystem_iff, strand_val, strandSucc_val, fourStrandExamplePerm,
    h0, h1, h2]
  fin_cases i <;> decide

end FourStrandCounterexample

end Papers.arxiv_2310_02403

end
