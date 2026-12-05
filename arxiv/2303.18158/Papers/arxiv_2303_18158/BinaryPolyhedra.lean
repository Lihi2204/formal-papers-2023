/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soroosh Shafiee, Fatma Kılınç-Karzan,
   "Constrained Optimization of Rank-One Functions with Indicator Variables", arXiv:2303.18158
   (v1), https://arxiv.org/abs/2303.18158. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import Mathlib.Analysis.Convex.Join

/-!
# Binary Polyhedra and Lifted Convex-Hull Characterizations (`arxiv-2303.18158`)

This module formalizes the binary convex-hull and total-unimodularity characterizations for the
single-variable lifted binary set $\Delta_1(\mathcal{Z})$ from Soroosh Shafiee and Fatma
Kılınç-Karzan (`sections/application.tex` and
`sections/appendix.tex`), together with reusable total
unimodularity and polyhedral homogenization theorems, compiling counterexamples, and the repaired
Fourier–Motzkin theorem for `\label{lem:conv:Delta:1}`.

## Main declarations

- `Papers.arxiv_2303_18158.isTotallyUnimodular_of_row_signed`,
  `Papers.arxiv_2303_18158.convexHull_binary_le_eq_of_isTotallyUnimodular`,
  `Papers.arxiv_2303_18158.eq_zero_of_homog_sdiff_zero_repr`,
  `Papers.arxiv_2303_18158.exists_mem_Icc_le_iff`: reusable row-signed total unimodularity,
  Hoffman–Kruskal binary convex-hull equality, and homogenization / Fourier–Motzkin elimination
  lemmas.
- `Papers.arxiv_2303_18158.deltaOne`, `Papers.arxiv_2303_18158.cardinalityBinarySet`,
  `Papers.arxiv_2303_18158.weakHierarchyBinarySet`,
  `Papers.arxiv_2303_18158.strongHierarchyBinarySet`:
  single-variable lifted binary set $\Delta_1$ and combinatorial constraint families.
- `Papers.arxiv_2303_18158.exists_isTotallyUnimodular_diagonalBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_diagonalBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_diagonalBinarySet`,
  `Papers.arxiv_2303_18158.diagonalBinarySet_relaxation_strict`: total unimodularity and
  strictness of the naive continuous relaxation of $\Delta_1$ on
  $\{z \in \{0, 1\}^2 : z_0 = z_1\}$.
- `Papers.arxiv_2303_18158.convexHull_deltaOne_cardinalityBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_weakHierarchyBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_lifted`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_of_sdiff_zero_repr`,
  `Papers.arxiv_2303_18158.convexHull_strongHierarchyBinarySet_sdiff_zero`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_strongHierarchyBinarySet`: convex-hull
  descriptions of $\Delta_1$ under cardinality, weak-hierarchy, general polyhedral
  $\mathcal{Z} \setminus \{0\}$, and strong-hierarchy constraints.
- `Papers.arxiv_2303_18158.erratum_lemma8_unbounded_w`,
  `Papers.arxiv_2303_18158.erratum_lemma8_zero_notMem`: compiling counterexamples witnessing
  the Fourier–Motzkin omission and missing $0 \in \mathcal{Z}$ hypothesis in Lemma 8.

## Source correspondence

- `sections/application.tex` `\label{thm:connected}` (l. 122):
  `Papers.arxiv_2303_18158.deltaOne`, `Papers.arxiv_2303_18158.deltaOne_def`,
  `Papers.arxiv_2303_18158.mem_deltaOne_iff`.
- `sections/application.tex` Example (ll. 281–285):
  `Papers.arxiv_2303_18158.exists_isTotallyUnimodular_diagonalBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_diagonalBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_diagonalBinarySet`,
  `Papers.arxiv_2303_18158.diagonalBinarySet_relaxation_strict`.
- `sections/application.tex` `\label{lem:conv:Z:cardinality}` (ll. 290–296) and
  `sections/appendix.tex` (ll. 44–56): `Papers.arxiv_2303_18158.cardinalityBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_cardinalityBinarySet`.
- `sections/application.tex` `\label{lem:conv:Z:weak:hierarchy}` (ll. 299–306) and
  `sections/appendix.tex` (ll. 58–74): `Papers.arxiv_2303_18158.weakHierarchyBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_weakHierarchyBinarySet`.
- `sections/application.tex` `\label{lem:conv:Delta:1}` (ll. 308–321) and
  `sections/appendix.tex` (ll. 76–90): `Papers.arxiv_2303_18158.erratum_lemma8_unbounded_w`,
  `Papers.arxiv_2303_18158.erratum_lemma8_zero_notMem`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_lifted`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_of_sdiff_zero_repr`.
- `sections/application.tex` `\label{lem:conv:Z:strong:hierarchy}` (ll. 324–334) and
  `sections/appendix.tex` `\eqref{eq:strong:hierarchy}` (ll. 93–105):
  `Papers.arxiv_2303_18158.strongHierarchyBinarySet`,
  `Papers.arxiv_2303_18158.convexHull_strongHierarchyBinarySet_sdiff_zero`,
  `Papers.arxiv_2303_18158.convexHull_deltaOne_strongHierarchyBinarySet`.

## Formalization Notes

1. `sections/application.tex` Lemma 8 (`\label{lem:conv:Delta:1}`, l. 318) and
   `sections/appendix.tex` (ll. 79–88): Fourier–Motzkin elimination of $\lambda \in [0, 1]$ from
   $0 \le w \le \lambda \le 1$ drops the box bounds $0 \le w \le 1$, and the decomposition
   $\Delta_1 = (\{0\} \times \{0\}) \cup (\{0, 1\} \times (\mathcal{Z} \setminus \{0\}))$ requires
   $0 \in \mathcal{Z}$ and $\mathcal{Z} \setminus \{0\} \neq \emptyset$
   (`erratum_lemma8_unbounded_w`, `erratum_lemma8_zero_notMem`; repaired in
   `convexHull_deltaOne_of_sdiff_zero_repr`).
-/

public section

namespace Papers.arxiv_2303_18158

open scoped Matrix Pointwise

/-! ### Reusable Totally Unimodular and Homogenization Tools -/

section Helpers

private lemma zero_or_one_iff_mem_Icc_and_exists_int {x : ℝ} :
    (x = 0 ∨ x = 1) ↔ (0 ≤ x ∧ x ≤ 1) ∧ ∃ z : ℤ, (z : ℝ) = x := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, 0, Int.cast_zero⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, 1, Int.cast_one⟩
  · rintro ⟨⟨h0, h1⟩, z, rfl⟩
    have hz0 : 0 ≤ z := by exact_mod_cast h0
    have hz1 : z ≤ 1 := by exact_mod_cast h1
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · exact .inl Int.cast_zero
    · exact .inr Int.cast_one

private lemma pi_zero_or_one_iff_box_and_intPoints {n : Type*} {x : n → ℝ} :
    (∀ j, x j = 0 ∨ x j = 1) ↔ (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ x ∈ intPoints n := by
  rw [mem_intPoints_iff, ← forall_and]
  exact forall_congr' fun _ ↦ zero_or_one_iff_mem_Icc_and_exists_int

/-- A matrix whose entries lie in `{-1, 0, 1}` with at most one `+1` and at most one `-1` in each
row is totally unimodular. -/
theorem isTotallyUnimodular_of_row_signed {m n : Type*} {A : Matrix m n ℤ}
    (hsign : ∀ i j, A i j ∈ Set.range SignType.cast)
    (hpos : ∀ i j₁ j₂, A i j₁ = 1 → A i j₂ = 1 → j₁ = j₂)
    (hneg : ∀ i j₁ j₂, A i j₁ = -1 → A i j₂ = -1 → j₁ = j₂) :
    A.IsTotallyUnimodular := by
  rw [← Matrix.transpose_isTotallyUnimodular_iff]
  exact Matrix.isTotallyUnimodular_of_col_signed
    (fun j i ↦ hsign i j) (fun i j₁ j₂ h1 h2 ↦ hpos i j₁ j₂ h1 h2)
    (fun i j₁ j₂ h1 h2 ↦ hneg i j₁ j₂ h1 h2)

/-- For a totally unimodular integer matrix $A$ and integer right-hand side $b$, the convex hull
of binary solutions $\{x \in \{0, 1\}^n : A x \le b\}$ equals its continuous relaxation
$\{x \in [0, 1]^n : A x \le b\}$. -/
theorem convexHull_binary_le_eq_of_isTotallyUnimodular
    {m n : Type*} [Finite m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (b : m → ℤ) :
    convexHull ℝ {x : n → ℝ | (∀ j, x j = 0 ∨ x j = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun i ↦ (b i : ℝ)} =
    {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun i ↦ (b i : ℝ)} := by
  classical
  let B : Matrix ((m ⊕ n) ⊕ n) n ℤ :=
    Matrix.fromRows (Matrix.fromRows A (1 : Matrix n n ℤ)) (-(1 : Matrix n n ℤ))
  let rhs : (m ⊕ n) ⊕ n → ℤ := Sum.elim (Sum.elim b (fun _ ↦ 1)) (fun _ ↦ 0)
  have hB : B.IsTotallyUnimodular := hA.fromRows_one.fromRows_neg_one
  let P : Set (n → ℝ) :=
    (B.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (rhs k : ℝ))
  have hP_eq : P = {x : n → ℝ | (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun i ↦ (b i : ℝ)} := by
    ext x
    rw [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq, Pi.le_def, Pi.le_def]
    simp only [Sum.forall]
    have hmul_l (i : m) : ((B.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inl (Sum.inl i)) =
        (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i := rfl
    have hmul_u (j : n) : ((B.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inl (Sum.inr j)) = x j := by
      simp [B, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
    have hmul_n (j : n) : ((B.map (Int.cast : ℤ → ℝ)) *ᵥ x) (Sum.inr j) = -x j := by
      simp [B, Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
    simp only [hmul_l, hmul_u, hmul_n, rhs, Sum.elim_inl, Sum.elim_inr, Int.cast_one,
      Int.cast_zero, neg_nonpos]
    exact ⟨fun ⟨⟨hAb, hx1⟩, hx0⟩ ↦ ⟨fun j ↦ ⟨hx0 j, hx1 j⟩, hAb⟩,
      fun ⟨hx01, hAb⟩ ↦ ⟨⟨hAb, fun j ↦ (hx01 j).2⟩, fun j ↦ (hx01 j).1⟩⟩
  have hbin_eq : {x : n → ℝ | (∀ j, x j = 0 ∨ x j = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun i ↦ (b i : ℝ)} = P ∩ intPoints n := by
    ext x
    simp only [Set.mem_inter_iff, hP_eq, Set.mem_ofPred_eq, pi_zero_or_one_iff_box_and_intPoints]
    tauto
  have hsub : P ⊆ Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) 1 := by
    rw [hP_eq]; exact fun x hx j _ ↦ hx.1 j
  have hbdd : Bornology.IsBounded P :=
    (isCompact_univ_pi fun _ : n ↦ isCompact_Icc).isBounded.subset hsub
  rw [hbin_eq, ← integerHull_def]
  exact (hB.integerHull_halfspacePolyhedron_eq rhs hbdd).trans hP_eq

private lemma convexHull_unitProd_binary_le_eq {m ι : Type*} [Finite m] [Fintype ι]
    {A : Matrix m (Unit ⊕ ι) ℤ} (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (S : Set (ℝ × (ι → ℝ))) (Q : ℝ → (ι → ℝ) → Prop)
    (hS : ∀ w z, (w, z) ∈ S ↔ (w = 0 ∨ w = 1) ∧ (∀ i, z i = 0 ∨ z i = 1) ∧ Q w z)
    (hmul : ∀ w z,
      A.map (Int.cast : ℤ → ℝ) *ᵥ Sum.elim (fun _ : Unit ↦ w) z ≤ (fun r ↦ (b r : ℝ)) ↔ Q w z) :
    convexHull ℝ S =
      {p : ℝ × (ι → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1) ∧ Q p.1 p.2} := by
  let f : ℝ × (ι → ℝ) →ₗ[ℝ] (Unit ⊕ ι → ℝ) :=
    { toFun := fun p ↦ Sum.elim (fun _ ↦ p.1) p.2
      map_add' := fun _ _ ↦ by ext (_ | _) <;> rfl
      map_smul' := fun _ _ ↦ by ext (_ | _) <;> rfl }
  have hinj : Function.Injective f := fun p q hpq ↦
    Prod.ext (congrFun hpq (Sum.inl ())) (funext fun i ↦ congrFun hpq (Sum.inr i))
  apply Set.image_injective.mpr hinj
  rw [f.image_convexHull]
  have himg : f '' S = {x : Unit ⊕ ι → ℝ | (∀ j, x j = 0 ∨ x j = 1) ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ fun r ↦ (b r : ℝ)} := by
    ext x
    have hx : Sum.elim (fun _ : Unit ↦ x (Sum.inl ())) (fun i ↦ x (Sum.inr i)) = x := by
      ext ((_ | _) | i) <;> rfl
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.forall, Unique.forall_iff]
    refine ⟨?_, fun ⟨⟨h0, hi⟩, hAx⟩ ↦
      ⟨(x (Sum.inl ()), fun i ↦ x (Sum.inr i)),
        (hS _ _).mpr ⟨h0, hi, (hmul _ _).mp (hx.symm ▸ hAx)⟩, hx⟩⟩
    rintro ⟨⟨w, z⟩, hwz, rfl⟩
    obtain ⟨hw, hz, hQ⟩ := (hS w z).mp hwz
    exact ⟨⟨hw, hz⟩, (hmul w z).mpr hQ⟩
  rw [himg, convexHull_binary_le_eq_of_isTotallyUnimodular hA b]
  ext x
  have hx : Sum.elim (fun _ : Unit ↦ x (Sum.inl ())) (fun i ↦ x (Sum.inr i)) = x := by
    ext ((_ | _) | i) <;> rfl
  simp only [Set.mem_ofPred_eq, Set.mem_image, Sum.forall, Unique.forall_iff]
  refine ⟨fun ⟨⟨h0, hi⟩, hAx⟩ ↦
    ⟨(x (Sum.inl ()), fun i ↦ x (Sum.inr i)),
      ⟨h0.1, h0.2, hi, (hmul _ _).mp (hx.symm ▸ hAx)⟩, hx⟩, ?_⟩
  rintro ⟨⟨w, z⟩, ⟨hw0, hw1, hz, hQ⟩, rfl⟩
  exact ⟨⟨⟨hw0, hw1⟩, hz⟩, (hmul w z).mpr hQ⟩

private lemma convexHull_binary_sum_ge_one (m : ℕ) :
    convexHull ℝ {u : Fin m → ℝ | (∀ j, u j = 0 ∨ u j = 1) ∧ 1 ≤ ∑ j, u j} =
      {u : Fin m → ℝ | (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧ 1 ≤ ∑ j, u j} := by
  let A : Matrix Unit (Fin m) ℤ := Matrix.of fun _ _ ↦ -1
  have hA : A.IsTotallyUnimodular :=
    Matrix.isTotallyUnimodular_of_col_signed (fun _ _ ↦ ⟨-1, rfl⟩)
      (fun _ r₁ r₂ _ _ ↦ Subsingleton.elim r₁ r₂)
      (fun _ r₁ r₂ _ _ ↦ Subsingleton.elim r₁ r₂)
  have hset : {u : Fin m → ℝ | (∀ j, u j = 0 ∨ u j = 1) ∧ 1 ≤ ∑ j, u j} =
      {u : Fin m → ℝ | (∀ j, u j = 0 ∨ u j = 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ u ≤ fun _ ↦ ((-1 : ℤ) : ℝ)} := by
    ext u
    simp only [Set.mem_ofPred_eq, Pi.le_def, Unique.forall_iff, A, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.of_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Finset.sum_neg_distrib, neg_le_neg_iff]
  rw [hset, convexHull_binary_le_eq_of_isTotallyUnimodular hA (fun _ ↦ -1)]
  ext u
  simp only [Set.mem_ofPred_eq, Pi.le_def, Unique.forall_iff, A, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Matrix.of_apply, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    Finset.sum_neg_distrib, neg_le_neg_iff]

/-- If $\mathcal{Z} \subseteq \{0, 1\}^\iota$ has nonempty $\mathcal{Z} \setminus \{0\}$ with
convex hull cut out by $0 \le F_0 z$, $1 \le z \cdot f^+_k$, and $z \cdot f^-_l \le 1$, then any
point satisfying the homogenized system with right-hand side $0$ must equal $0$. -/
theorem eq_zero_of_homog_sdiff_zero_repr {ι M_idx K_idx L_idx : Type*} [Fintype ι]
    {Z : Set (ι → ℝ)} (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1}) (hne : (Z \ {0}).Nonempty)
    {F0 : Matrix M_idx ι ℝ} {fPos : K_idx → ι → ℝ} {fNeg : L_idx → ι → ℝ}
    (hrepr : convexHull ℝ (Z \ {0}) =
      {z | 0 ≤ F0 *ᵥ z ∧ (∀ k, 1 ≤ z ⬝ᵥ fPos k) ∧ ∀ l, z ⬝ᵥ fNeg l ≤ 1})
    {z : ι → ℝ} (hF0 : 0 ≤ F0 *ᵥ z) (hfPos : ∀ k, 0 ≤ z ⬝ᵥ fPos k)
    (hfNeg : ∀ l, z ⬝ᵥ fNeg l ≤ 0) :
    z = 0 := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hbox : convexHull ℝ (Z \ {0}) ⊆ Set.Icc (0 : ι → ℝ) 1 := by
    refine convexHull_min (fun u hu ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩) (convex_Icc 0 1)
    · rcases hZ hu.1 i with h | h <;> simp [h]
    · rcases hZ hu.1 i with h | h <;> simp [h]
  have hz₀_conv : z₀ ∈ convexHull ℝ (Z \ {0}) := subset_convexHull ℝ _ hz₀
  have hz₀_box := hbox hz₀_conv
  rw [hrepr] at hz₀_conv
  obtain ⟨hF0_0, hfPos_0, hfNeg_0⟩ := hz₀_conv
  have hray {t : ℝ} (ht : 0 ≤ t) : z₀ + t • z ∈ Set.Icc (0 : ι → ℝ) 1 := by
    refine hbox ?_
    rw [hrepr]
    refine ⟨?_, fun k ↦ ?_, fun l ↦ ?_⟩
    · intro m
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply]
      exact add_nonneg (hF0_0 m) (mul_nonneg ht (hF0 m))
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      linarith [hfPos_0 k, mul_nonneg ht (hfPos k)]
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      linarith [hfNeg_0 l, mul_nonpos_of_nonneg_of_nonpos ht (hfNeg l)]
  ext i
  rw [Pi.zero_apply]
  have hz0_lo : 0 ≤ z₀ i := hz₀_box.1 i
  have hz0_hi : z₀ i ≤ 1 := hz₀_box.2 i
  by_contra hzi
  rcases lt_trichotomy (z i) 0 with hlt | h0 | hgt
  · have hneg : 0 < -z i := neg_pos.mpr hlt
    have hmem : 0 ≤ (z₀ + (2 / (-z i)) • z) i := (hray (by positivity)).1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmem
    have hmul : 2 / (-z i) * z i = -2 := by field_simp
    linarith
  · exact hzi h0
  · have hmem : (z₀ + (2 / z i) • z) i ≤ 1 := (hray (by positivity)).2 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmem
    have hmul : 2 / z i * z i = 2 := by field_simp
    linarith

/-- One-variable Fourier–Motzkin elimination of a multiplier $\lambda \in [0, 1]$ satisfying
$\mathrm{lb} \le \lambda \le u_k$ and $v_l \le \lambda$ for a finite index type `L_idx`. -/
theorem exists_mem_Icc_le_iff {K_idx L_idx : Type*} [Finite L_idx]
    (lb : ℝ) (hlb0 : 0 ≤ lb) (u : K_idx → ℝ) (v : L_idx → ℝ) :
    (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ lb ≤ lam ∧ (∀ k, lam ≤ u k) ∧ ∀ l, v l ≤ lam) ↔
      lb ≤ 1 ∧ (∀ k, lb ≤ u k) ∧ (∀ l, v l ≤ 1) ∧ ∀ k l, v l ≤ u k := by
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, -, hlam1, hlb, hu, hv⟩
    exact ⟨hlb.trans hlam1, fun k ↦ hlb.trans (hu k), fun l ↦ (hv l).trans hlam1,
      fun k l ↦ (hv l).trans (hu k)⟩
  · rintro ⟨hlb1, hlbu, hv1, hvu⟩
    classical
    cases nonempty_fintype L_idx
    let S : Finset ℝ := insert lb (Finset.univ.image v)
    have hS : S.Nonempty := Finset.insert_nonempty _ _
    let lam : ℝ := S.max' hS
    have hlb_lam : lb ≤ lam := Finset.le_max' S lb (Finset.mem_insert_self _ _)
    refine ⟨lam, hlb0.trans hlb_lam, Finset.max'_le S hS 1 ?_, hlb_lam,
      fun k ↦ Finset.max'_le S hS (u k) ?_, fun l ↦ Finset.le_max' S (v l) ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hlb1
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx'
        exact hv1 l
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hlbu k
      · obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx'
        exact hvu k l
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ l))

end Helpers

/-! ### Lifted Binary Set $\Delta_1$ and Combinatorial Families -/

/-- The single-variable lifted binary set
$\Delta_1(\mathcal{Z}) = \{(w, z) \in \{0, 1\} \times \mathcal{Z} : w \le \sum_i z_i\}$. -/
def deltaOne {ι : Type*} [Fintype ι] (Z : Set (ι → ℝ)) : Set (ℝ × (ι → ℝ)) :=
  {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Z ∧ p.1 ≤ ∑ i, p.2 i}

/-- Definitional equality for `deltaOne`. -/
lemma deltaOne_def {ι : Type*} [Fintype ι] (Z : Set (ι → ℝ)) :
    deltaOne Z = {p | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Z ∧ p.1 ≤ ∑ i, p.2 i} := by
  rfl

/-- Membership characterization for `deltaOne`. -/
@[simp, grind =]
lemma mem_deltaOne_iff {ι : Type*} [Fintype ι] {Z : Set (ι → ℝ)} {p : ℝ × (ι → ℝ)} :
    p ∈ deltaOne Z ↔ (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Z ∧ p.1 ≤ ∑ i, p.2 i := by
  exact Iff.rfl

/-- The cardinality-constrained binary set
$\{z \in \{0, 1\}^\iota : \sum_i z_i \le \kappa\}$. -/
def cardinalityBinarySet (ι : Type*) [Fintype ι] (κ : ℝ) : Set (ι → ℝ) :=
  {z | (∀ i, z i = 0 ∨ z i = 1) ∧ ∑ i, z i ≤ κ}

/-- Definitional equality for `cardinalityBinarySet`. -/
lemma cardinalityBinarySet_def (ι : Type*) [Fintype ι] (κ : ℝ) :
    cardinalityBinarySet ι κ = {z | (∀ i, z i = 0 ∨ z i = 1) ∧ ∑ i, z i ≤ κ} := by
  rfl

/-- Membership characterization for `cardinalityBinarySet`. -/
@[simp, grind =]
lemma mem_cardinalityBinarySet_iff {ι : Type*} [Fintype ι] {κ : ℝ} {z : ι → ℝ} :
    z ∈ cardinalityBinarySet ι κ ↔ (∀ i, z i = 0 ∨ z i = 1) ∧ ∑ i, z i ≤ κ := by
  exact Iff.rfl

/-- The weak-hierarchy binary set
$\{z \in \{0, 1\}^{m + 1} : z_m \le \sum_{j < m} z_j\}$. -/
def weakHierarchyBinarySet (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {z | (∀ i, z i = 0 ∨ z i = 1) ∧ z (Fin.last m) ≤ ∑ j : Fin m, z j.castSucc}

/-- Definitional equality for `weakHierarchyBinarySet`. -/
lemma weakHierarchyBinarySet_def (m : ℕ) :
    weakHierarchyBinarySet m =
      {z | (∀ i, z i = 0 ∨ z i = 1) ∧ z (Fin.last m) ≤ ∑ j : Fin m, z j.castSucc} := by
  rfl

/-- Membership characterization for `weakHierarchyBinarySet`. -/
@[simp, grind =]
lemma mem_weakHierarchyBinarySet_iff {m : ℕ} {z : Fin (m + 1) → ℝ} :
    z ∈ weakHierarchyBinarySet m ↔
      (∀ i, z i = 0 ∨ z i = 1) ∧ z (Fin.last m) ≤ ∑ j : Fin m, z j.castSucc := by
  exact Iff.rfl

/-- The strong-hierarchy binary set
$\{z \in \{0, 1\}^{m + 1} : \forall j < m,\, z_m \le z_j\}$. -/
def strongHierarchyBinarySet (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {z | (∀ i, z i = 0 ∨ z i = 1) ∧ ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc}

/-- Definitional equality for `strongHierarchyBinarySet`. -/
lemma strongHierarchyBinarySet_def (m : ℕ) :
    strongHierarchyBinarySet m =
      {z | (∀ i, z i = 0 ∨ z i = 1) ∧ ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc} := by
  rfl

/-- Membership characterization for `strongHierarchyBinarySet`. -/
@[simp, grind =]
lemma mem_strongHierarchyBinarySet_iff {m : ℕ} {z : Fin (m + 1) → ℝ} :
    z ∈ strongHierarchyBinarySet m ↔
      (∀ i, z i = 0 ∨ z i = 1) ∧ ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc := by
  exact Iff.rfl

/-! ### Diagonal Binary Example: Total Unimodularity vs Naive Continuous Relaxation -/

private lemma diagonalBinaryMatrix_spec :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.IsTotallyUnimodular ∧
      ∀ z : Fin 2 → ℝ, A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun _ ↦ ((0 : ℤ) : ℝ)) ↔ z 0 = z 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun r c ↦ if r = c then 1 else -1
  refine ⟨A, isTotallyUnimodular_of_row_signed (fun r c ↦ ?_) (fun r c₁ c₂ h1 h2 ↦ ?_)
    (fun r c₁ c₂ h1 h2 ↦ ?_), fun z ↦ ?_⟩
  · by_cases hrc : r = c
    · exact ⟨1, by simp [A, hrc]⟩
    · exact ⟨-1, by simp [A, hrc]⟩
  · by_contra hne
    fin_cases r <;> fin_cases c₁ <;> fin_cases c₂ <;> simp [A] at h1 h2 hne
  · by_contra hne
    fin_cases r <;> fin_cases c₁ <;> fin_cases c₂ <;> simp [A] at h1 h2 hne
  · simp only [Pi.le_def, Fin.forall_fin_two, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, Int.cast_one,
      Int.cast_neg, one_mul, neg_mul, Int.cast_zero]
    exact ⟨fun ⟨h01, h10⟩ ↦ by linarith, fun heq ↦ ⟨by linarith, by linarith⟩⟩

/-- The binary diagonal set $\{z \in \{0, 1\}^2 : z_0 = z_1\}$ admits an explicit totally
unimodular integer inequality presentation on `{0, 1}^2`. -/
theorem exists_isTotallyUnimodular_diagonalBinarySet :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.IsTotallyUnimodular ∧
      {z : Fin 2 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧ z 0 = z 1} =
        {z : Fin 2 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧
          A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ 0} := by
  obtain ⟨A, hA, hiff⟩ := diagonalBinaryMatrix_spec
  refine ⟨A, hA, ?_⟩
  ext z
  have h0 : (0 : Fin 2 → ℝ) = fun _ ↦ ((0 : ℤ) : ℝ) := by ext; simp
  rw [h0]
  simp only [Set.mem_ofPred_eq, hiff z]

/-- The convex hull of the diagonal binary set $\{z \in \{0, 1\}^2 : z_0 = z_1\}$ equals its
continuous relaxation $\{z \in [0, 1]^2 : z_0 = z_1\}$. -/
theorem convexHull_diagonalBinarySet :
    convexHull ℝ {z : Fin 2 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧ z 0 = z 1} =
      {z : Fin 2 → ℝ | (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ z 0 = z 1} := by
  obtain ⟨A, hA, hiff⟩ := diagonalBinaryMatrix_spec
  have hset : {z : Fin 2 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧ z 0 = z 1} =
      {z : Fin 2 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ z ≤ fun _ ↦ ((0 : ℤ) : ℝ)} := by
    ext z; simp only [Set.mem_ofPred_eq, hiff z]
  rw [hset, convexHull_binary_le_eq_of_isTotallyUnimodular hA (fun _ ↦ 0)]
  ext z; simp only [Set.mem_ofPred_eq, hiff z]

/-- For $\mathcal{Z} = \{z \in \{0, 1\}^2 : z_0 = z_1\}$, the lifted convex hull
$\mathrm{conv}(\Delta_1(\mathcal{Z}))$ is cut out on $[0, 1]^3$ by the strengthened inequality
$w \le z_0$ together with $z_0 = z_1$. -/
theorem convexHull_deltaOne_diagonalBinarySet :
    convexHull ℝ (deltaOne {z : Fin 2 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧ z 0 = z 1}) =
      {p : ℝ × (Fin 2 → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1) ∧
        p.1 ≤ p.2 0 ∧ p.2 0 = p.2 1} := by
  let As : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) SignType := Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (), Sum.inl () => 1
    | Sum.inl (), Sum.inr 0 => -1
    | Sum.inl (), Sum.inr 1 => 0
    | Sum.inr 0, Sum.inl () => 0
    | Sum.inr 0, Sum.inr 0 => 1
    | Sum.inr 0, Sum.inr 1 => -1
    | Sum.inr 1, Sum.inl () => 0
    | Sum.inr 1, Sum.inr 0 => -1
    | Sum.inr 1, Sum.inr 1 => 1
  let A : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℤ := As.map SignType.cast
  have hA : A.IsTotallyUnimodular := by
    refine isTotallyUnimodular_of_row_signed (fun r c ↦ ⟨As r c, rfl⟩)
      (fun r c₁ c₂ h1 h2 ↦ ?_) (fun r c₁ c₂ h1 h2 ↦ ?_)
    · rcases r with ⟨⟨⟩⟩ | r
      · rcases c₁ with ⟨⟨⟩⟩ | c₁ <;> rcases c₂ with ⟨⟨⟩⟩ | c₂ <;>
          (try fin_cases c₁) <;> (try fin_cases c₂) <;>
          simp [A, As, SignType.coe_one, SignType.coe_neg] at h1 h2 ⊢
      · fin_cases r <;> rcases c₁ with ⟨⟨⟩⟩ | c₁ <;> rcases c₂ with ⟨⟨⟩⟩ | c₂ <;>
          (try fin_cases c₁) <;> (try fin_cases c₂) <;>
          simp [A, As, SignType.coe_one, SignType.coe_neg] at h1 h2 ⊢
    · rcases r with ⟨⟨⟩⟩ | r
      · rcases c₁ with ⟨⟨⟩⟩ | c₁ <;> rcases c₂ with ⟨⟨⟩⟩ | c₂ <;>
          (try fin_cases c₁) <;> (try fin_cases c₂) <;>
          simp [A, As, SignType.coe_one, SignType.coe_neg] at h1 h2 ⊢
      · fin_cases r <;> rcases c₁ with ⟨⟨⟩⟩ | c₁ <;> rcases c₂ with ⟨⟨⟩⟩ | c₂ <;>
          (try fin_cases c₁) <;> (try fin_cases c₂) <;>
          simp [A, As, SignType.coe_one, SignType.coe_neg] at h1 h2 ⊢
  refine convexHull_unitProd_binary_le_eq hA 0 _ (fun w z ↦ w ≤ z 0 ∧ z 0 = z 1)
    (fun w z ↦ ?_) (fun w z ↦ ?_)
  · simp only [mem_deltaOne_iff, Set.mem_ofPred_eq, Fin.sum_univ_two]
    refine ⟨fun ⟨hw, ⟨hz, heq⟩, hwz⟩ ↦ ⟨hw, hz, ?_, heq⟩,
      fun ⟨hw, hz, hwz, heq⟩ ↦ ⟨hw, ⟨hz, heq⟩, ?_⟩⟩
    · rcases hw with rfl | rfl <;> rcases hz 0 with h0 | h0 <;> linarith
    · rcases hz 0 with h0 | h0 <;> linarith
  · simp only [Pi.le_def, Sum.forall, Unique.forall_iff, Fin.forall_fin_two, A, As, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Fin.isValue, Pi.zero_apply, SignType.coe_zero, SignType.coe_one,
      SignType.coe_neg, Int.cast_zero, Int.cast_one, Int.cast_neg, Sum.elim_inl, Sum.elim_inr,
      one_mul, neg_mul, zero_mul, add_zero]
    exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hwz, heq⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

/-- The point $(1, (1/2, 1/2))$ belongs to the naive continuous relaxation of
$\Delta_1(\{z \in \{0, 1\}^2 : z_0 = z_1\})$ but lies strictly outside its convex hull. -/
theorem diagonalBinarySet_relaxation_strict :
    ((1 : ℝ), (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) ∈
      {p : ℝ × (Fin 2 → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1) ∧
        p.1 ≤ p.2 0 + p.2 1 ∧ p.2 0 = p.2 1} ∧
    ((1 : ℝ), (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) ∉
      convexHull ℝ (deltaOne {z : Fin 2 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧ z 0 = z 1}) := by
  rw [convexHull_deltaOne_diagonalBinarySet]
  refine ⟨⟨by norm_num, by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, rfl⟩, ?_⟩
  rintro ⟨-, -, -, hle, -⟩
  norm_num at hle

/-! ### Cardinality and Weak-Hierarchy Characterizations of $\mathrm{conv}(\Delta_1)$ -/

/-- For any finite index type $\iota$ and integer cardinality bound $\kappa \in \mathbb{Z}$,
the convex hull of $\Delta_1(\{z \in \{0, 1\}^\iota : \sum_i z_i \le \kappa\})$ coincides with
its continuous relaxation on $[0, 1] \times [0, 1]^\iota$. -/
theorem convexHull_deltaOne_cardinalityBinarySet (ι : Type*) [Fintype ι] (κ : ℤ) :
    convexHull ℝ (deltaOne (cardinalityBinarySet ι (κ : ℝ))) =
      {p : ℝ × (ι → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1) ∧
        p.1 ≤ ∑ i, p.2 i ∧ ∑ i, p.2 i ≤ (κ : ℝ)} := by
  let As : Matrix (Fin 2) (Unit ⊕ ι) SignType := Matrix.of fun r c ↦
    match r, c with
    | 0, Sum.inl () => 1
    | 0, Sum.inr _ => -1
    | 1, Sum.inl () => 0
    | 1, Sum.inr _ => 1
  let A : Matrix (Fin 2) (Unit ⊕ ι) ℤ := As.map SignType.cast
  have hA : A.IsTotallyUnimodular := by
    refine Matrix.isTotallyUnimodular_of_col_signed (fun r c ↦ ⟨As r c, rfl⟩)
      (fun c r₁ r₂ h1 h2 ↦ ?_) (fun c r₁ r₂ h1 h2 ↦ ?_)
    · fin_cases r₁ <;> fin_cases r₂ <;> cases c <;> simp [A, As] at h1 h2 ⊢
    · fin_cases r₁ <;> fin_cases r₂ <;> cases c <;> simp [A, As] at h1 h2 ⊢
  refine convexHull_unitProd_binary_le_eq hA ![0, κ] _
    (fun w z ↦ w ≤ ∑ i, z i ∧ ∑ i, z i ≤ (κ : ℝ)) (fun w z ↦ ?_) (fun w z ↦ ?_)
  · simp only [mem_deltaOne_iff, mem_cardinalityBinarySet_iff]; tauto
  · simp only [Pi.le_def, Fin.forall_fin_two, A, As, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_unique, Matrix.map_apply, Matrix.of_apply, Fin.isValue,
      SignType.coe_one, SignType.coe_neg, SignType.coe_zero, Int.cast_one, Int.cast_neg,
      Int.cast_zero, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul, zero_mul, zero_add,
      Finset.sum_neg_distrib, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩⟩

/-- For every $m \in \mathbb{N}$, the convex hull of $\Delta_1$ over the weak-hierarchy binary set
$\{z \in \{0, 1\}^{m + 1} : z_m \le \sum_{j < m} z_j\}$ is cut out on $[0, 1]^{1 + (m + 1)}$ by
$w \le \sum_{j < m} z_j$ and $z_m \le \sum_{j < m} z_j$. -/
theorem convexHull_deltaOne_weakHierarchyBinarySet (m : ℕ) :
    convexHull ℝ (deltaOne (weakHierarchyBinarySet m)) =
      {p : ℝ × (Fin (m + 1) → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1) ∧
        p.1 ≤ ∑ j : Fin m, p.2 j.castSucc ∧
        p.2 (Fin.last m) ≤ ∑ j : Fin m, p.2 j.castSucc} := by
  let As : Matrix (Fin 2) (Unit ⊕ Fin (m + 1)) SignType := Matrix.of fun r c ↦
    match r, c with
    | 0, Sum.inl () => 1
    | 0, Sum.inr i => if i = Fin.last m then 0 else -1
    | 1, Sum.inl () => 0
    | 1, Sum.inr i => if i = Fin.last m then 1 else -1
  let A : Matrix (Fin 2) (Unit ⊕ Fin (m + 1)) ℤ := As.map SignType.cast
  have hA : A.IsTotallyUnimodular := by
    refine Matrix.isTotallyUnimodular_of_row_bipartition (fun r c ↦ ⟨As r c, rfl⟩)
      (fun _ r₁ r₂ r₃ _ _ _ ↦ ?_) ({0} : Set (Fin 2)) (fun _ r₁ r₂ hne _ _ ↦ ?_)
      (fun c r₁ r₂ hne hnz hopp ↦ ?_)
    · fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;> simp
    · fin_cases r₁ <;> fin_cases r₂
      exacts [False.elim (hne rfl), by simp, by simp, False.elim (hne rfl)]
    · exfalso
      fin_cases r₁ <;> fin_cases r₂
      · exact hne rfl
      · cases c with
        | inl _ => simp [A, As] at hopp
        | inr i => by_cases hi : i = Fin.last m <;> simp [A, As, hi] at hnz hopp
      · cases c with
        | inl _ => simp [A, As] at hnz
        | inr i => by_cases hi : i = Fin.last m <;> simp [A, As, hi] at hnz hopp
      · exact hne rfl
  refine convexHull_unitProd_binary_le_eq hA 0 _
    (fun w z ↦ w ≤ ∑ j : Fin m, z j.castSucc ∧ z (Fin.last m) ≤ ∑ j : Fin m, z j.castSucc)
    (fun w z ↦ ?_) (fun w z ↦ ?_)
  · simp only [mem_deltaOne_iff, mem_weakHierarchyBinarySet_iff, Fin.sum_univ_castSucc]
    refine ⟨fun ⟨hw, ⟨hz, hzlast⟩, hwz⟩ ↦ ⟨hw, hz, ?_, hzlast⟩,
      fun ⟨hw, hz, hwz, hzlast⟩ ↦ ⟨hw, ⟨hz, hzlast⟩, ?_⟩⟩
    · have hz0 (i : Fin (m + 1)) : 0 ≤ z i := by rcases hz i with h | h <;> linarith
      by_cases hex : ∃ j : Fin m, z j.castSucc = 1
      · obtain ⟨j₀, hj₀⟩ := hex
        have h1 : 1 ≤ ∑ j : Fin m, z j.castSucc := by
          rw [← hj₀]
          exact Finset.single_le_sum (f := fun j : Fin m ↦ z j.castSucc)
            (fun j _ ↦ hz0 j.castSucc) (Finset.mem_univ j₀)
        rcases hw with rfl | rfl <;> linarith
      · push Not at hex
        have hsum0 : ∑ j : Fin m, z j.castSucc = 0 :=
          Finset.sum_eq_zero fun j _ ↦ (hz j.castSucc).resolve_right (hex j)
        have hlast0 : z (Fin.last m) = 0 := le_antisymm (hzlast.trans_eq hsum0) (hz0 (Fin.last m))
        linarith
    · rcases hz (Fin.last m) with h | h <;> linarith
  · simp only [Pi.le_def, Fin.forall_fin_two, A, As, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fintype.sum_unique, Fin.sum_univ_castSucc, Fin.castSucc_ne_last,
      ↓reduceIte, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply, SignType.coe_zero,
      SignType.coe_one, SignType.coe_neg, Int.cast_zero, Int.cast_one, Int.cast_neg, Sum.elim_inl,
      Sum.elim_inr, one_mul, neg_mul, zero_mul, zero_add, add_zero, Finset.sum_neg_distrib]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-! ### General $\mathrm{conv}(\Delta_1)$ via $\mathrm{conv}(\mathcal{Z} \setminus \{0\})$,
Erratum Counterexamples, and Strong Hierarchy -/

/-- Counterexample on $\mathcal{Z} = \{0, 1\}^2$ showing that omitting the box bounds
$0 \le w \le 1$ from the Fourier–Motzkin projection of $\mathrm{conv}(\Delta_1(\mathcal{Z}))$
admits both $(-1, 0)$ and $(2, (1, 1))$ outside $\mathrm{conv}(\Delta_1(\mathcal{Z}))$. -/
theorem erratum_lemma8_unbounded_w :
    let Z : Set (Fin 2 → ℝ) := {z | ∀ i, z i = 0 ∨ z i = 1}
    let F0 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let fPos : Unit → Fin 2 → ℝ := fun _ ↦ 1
    let fNeg : Fin 2 → Fin 2 → ℝ := fun l ↦ Pi.single l 1
    Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1} ∧ Z ≠ {0} ∧
      (∀ i j : Fin 2, ∃ z ∈ Z, z i = 1 ∧ z j = 1) ∧
      (0 : Fin 2 → ℝ) ∈ Z ∧ (Z \ {0}).Nonempty ∧
      convexHull ℝ (Z \ {0}) =
        {z : Fin 2 → ℝ | 0 ≤ F0 *ᵥ z ∧ (∀ k : Unit, 1 ≤ z ⬝ᵥ fPos k) ∧
          ∀ l : Fin 2, z ⬝ᵥ fNeg l ≤ 1} ∧
      (∀ p ∈ ({((-1 : ℝ), (0 : Fin 2 → ℝ)), ((2 : ℝ), (1 : Fin 2 → ℝ))} :
          Set (ℝ × (Fin 2 → ℝ))),
        0 ≤ F0 *ᵥ p.2 ∧ (∀ k : Unit, p.1 ≤ p.2 ⬝ᵥ fPos k) ∧
          (∀ l : Fin 2, p.2 ⬝ᵥ fNeg l ≤ 1) ∧
          (∀ k : Unit, ∀ l : Fin 2, p.2 ⬝ᵥ fNeg l ≤ p.2 ⬝ᵥ fPos k) ∧
          p ∉ convexHull ℝ (deltaOne Z)) := by
  intro Z F0 fPos fNeg
  refine ⟨Set.Subset.rfl, fun h ↦ ?_, fun _ _ ↦ ⟨1, fun _ ↦ .inr rfl, rfl, rfl⟩,
    fun _ ↦ .inl rfl, ⟨1, fun _ ↦ .inr rfl, by simp⟩, ?_, ?_⟩
  · have h1 : (1 : Fin 2 → ℝ) ∈ Z := fun _ ↦ .inr rfl
    rw [h] at h1
    exact one_ne_zero (congrFun h1 0)
  · have hZ0 : Z \ {0} = {z : Fin 2 → ℝ | (∀ i, z i = 0 ∨ z i = 1) ∧ 1 ≤ ∑ i, z i} := by
      ext z
      simp only [Z, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_two]
      refine ⟨fun ⟨hz, hne⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hle⟩ ↦ ⟨hz, ?_⟩⟩
      · rcases hz 0 with h0 | h0 <;> rcases hz 1 with h1 | h1
        · exfalso; apply hne; ext i; fin_cases i <;> assumption
        · linarith
        · linarith
        · linarith
      · intro h0; subst h0; norm_num at hle
    rw [hZ0, convexHull_binary_sum_ge_one 2]
    ext z
    simp only [Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two, Unique.forall_iff, F0, fPos, fNeg,
      Matrix.one_mulVec, Pi.zero_apply, dotProduct, Fin.sum_univ_two, Pi.one_apply, mul_one,
      Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, zero_add]
    tauto
  · have hw_bounds : convexHull ℝ (deltaOne Z) ⊆ {p : ℝ × (Fin 2 → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ 1} := by
      refine convexHull_min (fun p hp ↦ ?_) ?_
      · rcases hp.1 with h | h <;> simp [h]
      · rintro ⟨w₁, z₁⟩ ⟨hw₁0, hw₁1⟩ ⟨w₂, z₂⟩ ⟨hw₂0, hw₂1⟩ a b ha hb hab
        change 0 ≤ a * w₁ + b * w₂ ∧ a * w₁ + b * w₂ ≤ 1
        exact ⟨by positivity, by nlinarith⟩
    rintro p (rfl | rfl)
    · refine ⟨by simp [F0], fun _ ↦ by simp [fPos], fun l ↦ ?_, fun _ l ↦ ?_, fun hmem ↦ ?_⟩
      · fin_cases l <;> simp [fNeg]
      · fin_cases l <;> simp [fNeg, fPos]
      · have h0 := (hw_bounds hmem).1; norm_num at h0
    · refine ⟨fun _ ↦ by simp [F0], fun _ ↦ ?_, fun l ↦ ?_, fun _ l ↦ ?_, fun hmem ↦ ?_⟩
      · simp only [fPos, dotProduct, Fin.sum_univ_two, Pi.one_apply, mul_one]; norm_num
      · fin_cases l <;> simp [fNeg, dotProduct]
      · fin_cases l <;> simp [fNeg, fPos, dotProduct]
      · have h1 := (hw_bounds hmem).2; norm_num at h1

/-- Counterexample on $\mathcal{Z} = \{(1, 1)\} \subseteq \{0, 1\}^2$ (where $0 \notin \mathcal{Z}$
while $G_{\mathcal{Z}}$ is connected and $\mathcal{Z} \neq \{0\}$) showing that $(0, 0)$ satisfies
$0 \le w \le 1$ and all projected inequalities for $\mathrm{conv}(\mathcal{Z} \setminus \{0\})$
yet $(0, 0) \notin \mathrm{conv}(\Delta_1(\mathcal{Z}))$. -/
theorem erratum_lemma8_zero_notMem :
    let Z : Set (Fin 2 → ℝ) := {1}
    let F0 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let fPos : Fin 2 → Fin 2 → ℝ := fun k ↦ Pi.single k 1
    let fNeg : Fin 2 → Fin 2 → ℝ := fun l ↦ Pi.single l 1
    Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1} ∧ Z ≠ {0} ∧
      (∀ i j : Fin 2, ∃ z ∈ Z, z i = 1 ∧ z j = 1) ∧
      (Z \ {0}).Nonempty ∧
      convexHull ℝ (Z \ {0}) =
        {z : Fin 2 → ℝ | 0 ≤ F0 *ᵥ z ∧ (∀ k : Fin 2, 1 ≤ z ⬝ᵥ fPos k) ∧
          ∀ l : Fin 2, z ⬝ᵥ fNeg l ≤ 1} ∧
      (let p : ℝ × (Fin 2 → ℝ) := (0, 0)
       0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ F0 *ᵥ p.2 ∧ (∀ k : Fin 2, p.1 ≤ p.2 ⬝ᵥ fPos k) ∧
         (∀ l : Fin 2, p.2 ⬝ᵥ fNeg l ≤ 1) ∧
         (∀ k l : Fin 2, p.2 ⬝ᵥ fNeg l ≤ p.2 ⬝ᵥ fPos k) ∧
         p ∉ convexHull ℝ (deltaOne Z)) := by
  intro Z F0 fPos fNeg
  have hZdiff : Z \ {0} = {(1 : Fin 2 → ℝ)} := by
    ext z; simp only [Z, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rw [h]; simp⟩⟩
  refine ⟨fun z hz i ↦ .inr (by rw [hz]; rfl), fun h ↦ ?_,
    fun _ _ ↦ ⟨1, rfl, rfl, rfl⟩, ⟨1, by rw [hZdiff]; rfl⟩, ?_, le_rfl, zero_le_one,
    by simp [F0], fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, ?_⟩
  · have h1 : (1 : Fin 2 → ℝ) ∈ Z := rfl
    rw [h] at h1
    exact one_ne_zero (congrFun h1 0)
  · rw [hZdiff, convexHull_singleton]
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, F0, Matrix.one_mulVec, Pi.le_def,
      Fin.forall_fin_two, Pi.zero_apply, fPos, fNeg, dotProduct, Fin.sum_univ_two,
      Pi.single_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero,
      zero_add]
    refine ⟨fun h ↦ by subst h; norm_num, fun ⟨_, ⟨h10, h11⟩, ⟨h20, h21⟩⟩ ↦ ?_⟩
    ext i; fin_cases i <;> [exact le_antisymm h20 h10; exact le_antisymm h21 h11]
  · intro hmem
    have hsub : convexHull ℝ (deltaOne Z) ⊆ {q : ℝ × (Fin 2 → ℝ) | q.2 0 = 1} := by
      refine convexHull_min (fun q hq ↦ ?_) ?_
      · have hq2 : q.2 = 1 := hq.2.1; simp [hq2]
      · rintro q₁ hq₁ q₂ hq₂ a b _ _ hab
        change a * q₁.2 0 + b * q₂.2 0 = 1
        rw [hq₁, hq₂]; linarith
    have h01 : (0 : ℝ) = 1 := hsub hmem
    norm_num at h01

/-- Lifted representation of $\mathrm{conv}(\Delta_1(\mathcal{Z}))$ via a homogenization scalar
$\lambda \in [0, 1]$ when $\mathcal{Z} \subseteq \{0, 1\}^\iota$, $0 \in \mathcal{Z}$, and
$\mathcal{Z} \setminus \{0\}$ is nonempty with given linear inequality description of
$\mathrm{conv}(\mathcal{Z} \setminus \{0\})$. -/
theorem convexHull_deltaOne_lifted {ι M_idx K_idx L_idx : Type*} [Fintype ι]
    {Z : Set (ι → ℝ)} (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1})
    (h0 : (0 : ι → ℝ) ∈ Z) (hne : (Z \ {0}).Nonempty)
    {F0 : Matrix M_idx ι ℝ} {fPos : K_idx → ι → ℝ} {fNeg : L_idx → ι → ℝ}
    (hrepr : convexHull ℝ (Z \ {0}) =
      {z | 0 ≤ F0 *ᵥ z ∧ (∀ k, 1 ≤ z ⬝ᵥ fPos k) ∧ ∀ l, z ⬝ᵥ fNeg l ≤ 1}) :
    convexHull ℝ (deltaOne Z) =
      {p : ℝ × (ι → ℝ) | ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ F0 *ᵥ p.2 ∧
        0 ≤ p.1 ∧ p.1 ≤ lam ∧ (∀ k, lam ≤ p.2 ⬝ᵥ fPos k) ∧
        ∀ l, p.2 ⬝ᵥ fNeg l ≤ lam} := by
  have hdecomp : deltaOne Z = {((0 : ℝ), (0 : ι → ℝ))} ∪ (({0, 1} : Set ℝ) ×ˢ (Z \ {0})) := by
    ext ⟨w, z⟩
    simp only [mem_deltaOne_iff, Set.mem_union, Set.mem_singleton_iff, Prod.mk.injEq,
      Set.mem_prod, Set.mem_insert_iff, Set.mem_sdiff]
    refine ⟨fun ⟨hw, hz, hwsum⟩ ↦ ?_, ?_⟩
    · by_cases hz0 : z = 0
      · subst hz0; simp only [Pi.zero_apply, Finset.sum_const_zero] at hwsum
        rcases hw with rfl | rfl <;> [exact .inl ⟨rfl, rfl⟩; linarith]
      · exact .inr ⟨hw, hz, hz0⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hw, hz, hz0⟩)
      · exact ⟨.inl rfl, h0, by simp⟩
      · refine ⟨hw, hz, ?_⟩
        have hex : ∃ i, z i = 1 := by
          by_contra hall
          push Not at hall
          exact hz0 (funext fun i ↦ (hZ hz i).resolve_right (hall i))
        obtain ⟨i₀, hi₀⟩ := hex
        have h1 : 1 ≤ ∑ i, z i := by
          rw [← hi₀]
          exact Finset.single_le_sum (f := z)
            (fun i _ ↦ by rcases hZ hz i with h | h <;> linarith) (Finset.mem_univ i₀)
        rcases hw with rfl | rfl <;> linarith
  have hne_prod : (({0, 1} : Set ℝ) ×ˢ (Z \ {0})).Nonempty :=
    (Set.insert_nonempty 0 {1}).prod hne
  rw [hdecomp, convexHull_union (Set.singleton_nonempty _) hne_prod, convexHull_singleton,
    convexHull_prod, convexHull_pair, segment_eq_Icc zero_le_one]
  ext ⟨w, z⟩
  rw [mem_convexJoin, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨p₀, hp₀, ⟨w', z'⟩, ⟨⟨hw'0, hw'1⟩, hz'⟩, hseg⟩
    rw [Set.mem_singleton_iff] at hp₀; subst hp₀
    simp only [segment, Set.mem_ofPred_eq] at hseg
    obtain ⟨a, lam, ha0, hlam0, hsum1, heq⟩ := hseg
    have hw_eq : lam * w' = w := by simpa using congrArg Prod.fst heq
    have hz_eq : lam • z' = z := by simpa using congrArg Prod.snd heq
    rw [hrepr] at hz'
    obtain ⟨hF0', hfPos', hfNeg'⟩ := hz'
    refine ⟨lam, hlam0, by linarith, ?_, ?_, ?_, fun k ↦ ?_, fun l ↦ ?_⟩
    · rw [← hz_eq, Matrix.mulVec_smul]
      exact fun m ↦ mul_nonneg hlam0 (hF0' m)
    · rw [← hw_eq]; exact mul_nonneg hlam0 hw'0
    · rw [← hw_eq]; nlinarith
    · rw [← hz_eq, smul_dotProduct, smul_eq_mul]; nlinarith [hfPos' k]
    · rw [← hz_eq, smul_dotProduct, smul_eq_mul]; nlinarith [hfNeg' l]
  · rintro ⟨lam, hlam0, hlam1, hF0, hw0, hwlam, hfPos, hfNeg⟩
    refine ⟨(0, 0), rfl, ?_⟩
    rcases eq_or_lt_of_le hlam0 with rfl | hlam_pos
    · have hw_zero : w = 0 := le_antisymm hwlam hw0
      have hz_zero : z = 0 :=
        eq_zero_of_homog_sdiff_zero_repr hZ hne hrepr hF0 hfPos hfNeg
      obtain ⟨z₀, hz₀⟩ := hne
      refine ⟨(0, z₀), ⟨⟨le_rfl, zero_le_one⟩, subset_convexHull ℝ _ hz₀⟩, ?_⟩
      simp only [segment, Set.mem_ofPred_eq]
      exact ⟨1, 0, zero_le_one, le_rfl, add_zero 1, by simp [hw_zero, hz_zero]⟩
    · refine ⟨(w / lam, lam⁻¹ • z), ⟨⟨by positivity, (div_le_one hlam_pos).mpr hwlam⟩, ?_⟩, ?_⟩
      · rw [hrepr]
        refine ⟨?_, fun k ↦ ?_, fun l ↦ ?_⟩
        · rw [Matrix.mulVec_smul]
          exact fun m ↦ mul_nonneg (inv_nonneg.mpr hlam0) (hF0 m)
        · rw [smul_dotProduct, smul_eq_mul]
          exact (le_inv_mul_iff₀ hlam_pos).mpr (by simpa [mul_comm] using hfPos k)
        · rw [smul_dotProduct, smul_eq_mul]
          exact (inv_mul_le_iff₀ hlam_pos).mpr (by simpa [mul_comm] using hfNeg l)
      · simp only [segment, Set.mem_ofPred_eq]
        refine ⟨1 - lam, lam, sub_nonneg.mpr hlam1, hlam0, sub_add_cancel 1 lam, ?_⟩
        ext
        · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
          field_simp
        · simp [smul_smul, ne_of_gt hlam_pos]

/-- Exact Fourier–Motzkin projected characterization of $\mathrm{conv}(\Delta_1(\mathcal{Z}))$
from a finite linear inequality description of $\mathrm{conv}(\mathcal{Z} \setminus \{0\})$ when
$\mathcal{Z} \subseteq \{0, 1\}^\iota$, $0 \in \mathcal{Z}$, and
$\mathcal{Z} \setminus \{0\}$ is nonempty. -/
theorem convexHull_deltaOne_of_sdiff_zero_repr {ι M_idx K_idx L_idx : Type*}
    [Fintype ι] [Finite L_idx]
    {Z : Set (ι → ℝ)} (hZ : Z ⊆ {z | ∀ i, z i = 0 ∨ z i = 1})
    (h0 : (0 : ι → ℝ) ∈ Z) (hne : (Z \ {0}).Nonempty)
    {F0 : Matrix M_idx ι ℝ} {fPos : K_idx → ι → ℝ} {fNeg : L_idx → ι → ℝ}
    (hrepr : convexHull ℝ (Z \ {0}) =
      {z | 0 ≤ F0 *ᵥ z ∧ (∀ k, 1 ≤ z ⬝ᵥ fPos k) ∧ ∀ l, z ⬝ᵥ fNeg l ≤ 1}) :
    convexHull ℝ (deltaOne Z) =
      {p : ℝ × (ι → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ F0 *ᵥ p.2 ∧
        (∀ k, p.1 ≤ p.2 ⬝ᵥ fPos k) ∧ (∀ l, p.2 ⬝ᵥ fNeg l ≤ 1) ∧
        ∀ k l, p.2 ⬝ᵥ fNeg l ≤ p.2 ⬝ᵥ fPos k} := by
  rw [convexHull_deltaOne_lifted hZ h0 hne hrepr]
  ext p
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hp0, hp1, hF0, hfPos, hfNeg, hcross⟩ ↦ ?_⟩
  · rintro ⟨lam, hlam0, hlam1, hF0, hp0, hplam, hfPos, hfNeg⟩
    have hfm := (exists_mem_Icc_le_iff p.1 hp0 (fun k ↦ p.2 ⬝ᵥ fPos k)
      (fun l ↦ p.2 ⬝ᵥ fNeg l)).mp ⟨lam, hlam0, hlam1, hplam, hfPos, hfNeg⟩
    exact ⟨hp0, hfm.1, hF0, hfm.2.1, hfm.2.2.1, hfm.2.2.2⟩
  · obtain ⟨lam, hlam0, hlam1, hplam, hfPos', hfNeg'⟩ :=
      (exists_mem_Icc_le_iff p.1 hp0 (fun k ↦ p.2 ⬝ᵥ fPos k) (fun l ↦ p.2 ⬝ᵥ fNeg l)).mpr
        ⟨hp1, hfPos, hfNeg, hcross⟩
    exact ⟨lam, hlam0, hlam1, hF0, hp0, hplam, hfPos', hfNeg'⟩

/-- For every $m \in \mathbb{N}$, the convex hull of the nonzero strong-hierarchy binary set
$\mathrm{strongHierarchyBinarySet}\;m \setminus \{0\}$ is cut out on $[0, 1]^{m + 1}$ by
$1 \le \sum_{j < m} z_j - (m - 1) z_m$ and $\forall j < m,\, z_m \le z_j$. -/
theorem convexHull_strongHierarchyBinarySet_sdiff_zero (m : ℕ) :
    convexHull ℝ (strongHierarchyBinarySet m \ {0}) =
      {z : Fin (m + 1) → ℝ | (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
        1 ≤ (∑ j : Fin m, z j.castSucc) - ((m : ℝ) - 1) * z (Fin.last m) ∧
        ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc} := by
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min (fun z ⟨hzS, hzne⟩ ↦ ?_) ?_
    · rw [mem_strongHierarchyBinarySet_iff] at hzS
      obtain ⟨hz01, hzle⟩ := hzS
      refine ⟨fun i ↦ ?_, ?_, hzle⟩
      · rcases hz01 i with h | h <;> simp [h]
      · rcases hz01 (Fin.last m) with hlast | hlast
        · have hex : ∃ j : Fin m, z j.castSucc = 1 := by
            by_contra hall
            push Not at hall
            refine hzne (funext fun i ↦ ?_)
            cases i using Fin.lastCases with
            | last => exact hlast
            | cast j => exact (hz01 j.castSucc).resolve_right (hall j)
          obtain ⟨j₀, hj₀⟩ := hex
          have h1 : 1 ≤ ∑ j : Fin m, z j.castSucc := by
            rw [← hj₀]
            exact Finset.single_le_sum (f := fun j : Fin m ↦ z j.castSucc)
              (fun j _ ↦ by rcases hz01 j.castSucc with h | h <;> linarith) (Finset.mem_univ j₀)
          rw [hlast]; linarith
        · have hall1 (j : Fin m) : z j.castSucc = 1 := by
            rcases hz01 j.castSucc with h | h
            · linarith [hzle j]
            · exact h
          simp [hall1, hlast]
    · rintro z₁ ⟨hz₁, hsum₁, hle₁⟩ z₂ ⟨hz₂, hsum₂, hle₂⟩ a b ha hb hab
      refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_, fun j ↦ ?_⟩
      · exact add_nonneg (mul_nonneg ha (hz₁ i).1) (mul_nonneg hb (hz₂ i).1)
      · dsimp; nlinarith [(hz₁ i).2, (hz₂ i).2]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        nlinarith
      · dsimp; nlinarith [hle₁ j, hle₂ j]
  · rintro z ⟨hz01, hsum, hzle⟩
    have hone_mem : (1 : Fin (m + 1) → ℝ) ∈
        convexHull ℝ (strongHierarchyBinarySet m \ {0}) :=
      subset_convexHull ℝ _ ⟨⟨fun _ ↦ .inr rfl, fun _ ↦ le_rfl⟩, by simp⟩
    rcases eq_or_lt_of_le (hz01 (Fin.last m)).2 with hlast1 | hlast_lt
    · have hz_eq : z = 1 := by
        ext i
        cases i using Fin.lastCases with
        | last => exact hlast1
        | cast j =>
          have hj := hzle j
          rw [hlast1] at hj
          exact le_antisymm (hz01 j.castSucc).2 hj
      rwa [hz_eq]
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · exfalso
        simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_sub] at hsum
        linarith
      · let Sm : Set (Fin m → ℝ) := {u | (∀ j, u j = 0 ∨ u j = 1) ∧ 1 ≤ ∑ j, u j}
        let t : ℝ := z (Fin.last m)
        have ht0 : 0 ≤ t := (hz01 (Fin.last m)).1
        have h1t_pos : 0 < 1 - t := sub_pos.mpr hlast_lt
        let u : Fin m → ℝ := fun j ↦ (z j.castSucc - t) / (1 - t)
        have hu_mem : u ∈ convexHull ℝ Sm := by
          rw [convexHull_binary_sum_ge_one m]
          refine ⟨fun j ↦ ⟨div_nonneg (sub_nonneg.mpr (hzle j)) h1t_pos.le,
            (div_le_one h1t_pos).mpr (by linarith [(hz01 j.castSucc).2])⟩, ?_⟩
          simp only [u, ← Finset.sum_div]
          rw [le_div_iff₀ h1t_pos]
          have hsum_sub : ∑ j : Fin m, (z j.castSucc - t) =
              (∑ j : Fin m, z j.castSucc) - (m : ℝ) * t := by
            simp [Finset.sum_sub_distrib]
          linarith
        let lift0 : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
          { toFun := fun v ↦ Fin.snoc v 0
            map_add' := fun v₁ v₂ ↦ by ext i; cases i using Fin.lastCases <;> simp
            map_smul' := fun c v ↦ by ext i; cases i using Fin.lastCases <;> simp }
        have hlift_sub : lift0 '' Sm ⊆ strongHierarchyBinarySet m \ {0} := by
          rintro _ ⟨v, ⟨hv01, hvle⟩, rfl⟩
          refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
          · cases i using Fin.lastCases <;>
              [exact .inl (by simp [lift0]); simpa [lift0] using hv01 _]
          · simp only [lift0, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Fin.snoc_castSucc]
            rcases hv01 j with h | h <;> linarith
          · intro h0
            have hv_sum0 : ∑ j : Fin m, v j = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by simpa [lift0] using congrFun h0 j.castSucc
            linarith
        have hsnoc_mem : Fin.snoc u 0 ∈ convexHull ℝ (strongHierarchyBinarySet m \ {0}) := by
          refine convexHull_mono hlift_sub ?_
          rw [← lift0.image_convexHull]
          exact ⟨u, hu_mem, rfl⟩
        have hz_comb : z = t • (1 : Fin (m + 1) → ℝ) + (1 - t) • Fin.snoc u 0 := by
          ext i
          cases i using Fin.lastCases with
          | last => simp [t]
          | cast j =>
            simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
              Fin.snoc_castSucc, u]
            have hmul : (1 - t) * ((z j.castSucc - t) / (1 - t)) = z j.castSucc - t := by
              field_simp
            linarith
        rw [hz_comb]
        exact (convex_convexHull ℝ _) hone_mem hsnoc_mem ht0 h1t_pos.le (by ring)

/-- For every $m \in \mathbb{N}$, the convex hull of $\Delta_1$ over the strong-hierarchy binary set
$\mathrm{strongHierarchyBinarySet}\;m$ is cut out on $[0, 1]^{1 + (m + 1)}$ by
$w \le \sum_{j < m} z_j - (m - 1) z_m$ and $\forall j < m,\, z_m \le z_j$. -/
theorem convexHull_deltaOne_strongHierarchyBinarySet (m : ℕ) :
    convexHull ℝ (deltaOne (strongHierarchyBinarySet m)) =
      {p : ℝ × (Fin (m + 1) → ℝ) | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (∀ i, 0 ≤ p.2 i ∧ p.2 i ≤ 1) ∧
        p.1 ≤ (∑ j : Fin m, p.2 j.castSucc) - ((m : ℝ) - 1) * p.2 (Fin.last m) ∧
        ∀ j : Fin m, p.2 (Fin.last m) ≤ p.2 j.castSucc} := by
  let F0 : Matrix (Fin (m + 1) ⊕ Fin m) (Fin (m + 1)) ℝ := Matrix.of fun r c ↦
    match r with
    | Sum.inl i => if c = i then 1 else 0
    | Sum.inr j => if c = j.castSucc then 1 else if c = Fin.last m then -1 else 0
  let fPos : Unit → Fin (m + 1) → ℝ := fun _ ↦
    Fin.snoc (fun _ : Fin m ↦ (1 : ℝ)) (-((m : ℝ) - 1))
  let fNeg : Fin (m + 1) → Fin (m + 1) → ℝ := fun l ↦ Pi.single l 1
  have hF0_iff (z : Fin (m + 1) → ℝ) :
      0 ≤ F0 *ᵥ z ↔ (∀ i, 0 ≤ z i) ∧ ∀ j : Fin m, z (Fin.last m) ≤ z j.castSucc := by
    simp only [Pi.le_def, Sum.forall, Pi.zero_apply, F0, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
    · simp
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last j).symm,
        ↓reduceIte, ite_mul, one_mul, zero_mul, neg_mul]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hfPos_eq (z : Fin (m + 1) → ℝ) :
      z ⬝ᵥ fPos () = (∑ j : Fin m, z j.castSucc) - ((m : ℝ) - 1) * z (Fin.last m) := by
    simp only [fPos, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      mul_one, mul_neg]
    ring
  have hfNeg_eq (z : Fin (m + 1) → ℝ) (l : Fin (m + 1)) : z ⬝ᵥ fNeg l = z l := by
    simp [fNeg]
  have hrepr : convexHull ℝ (strongHierarchyBinarySet m \ {0}) =
      {z | 0 ≤ F0 *ᵥ z ∧ (∀ k : Unit, 1 ≤ z ⬝ᵥ fPos k) ∧ ∀ l : Fin (m + 1), z ⬝ᵥ fNeg l ≤ 1} := by
    rw [convexHull_strongHierarchyBinarySet_sdiff_zero m]
    ext z
    simp only [Set.mem_ofPred_eq, hF0_iff z, Unique.forall_iff, hfPos_eq z, hfNeg_eq z]
    exact ⟨fun ⟨hz, hsum, hle⟩ ↦ ⟨⟨fun i ↦ (hz i).1, hle⟩, hsum, fun i ↦ (hz i).2⟩,
      fun ⟨⟨hz0, hle⟩, hsum, hz1⟩ ↦ ⟨fun i ↦ ⟨hz0 i, hz1 i⟩, hsum, hle⟩⟩
  have hZ : strongHierarchyBinarySet m ⊆ {z | ∀ i, z i = 0 ∨ z i = 1} := fun _ hz ↦ hz.1
  have h0 : (0 : Fin (m + 1) → ℝ) ∈ strongHierarchyBinarySet m :=
    ⟨fun _ ↦ .inl rfl, fun _ ↦ le_rfl⟩
  have hne : (strongHierarchyBinarySet m \ {0}).Nonempty :=
    ⟨1, ⟨fun _ ↦ .inr rfl, fun _ ↦ le_rfl⟩, by simp⟩
  rw [convexHull_deltaOne_of_sdiff_zero_repr hZ h0 hne hrepr]
  ext p
  simp only [Set.mem_ofPred_eq, hF0_iff p.2, Unique.forall_iff, hfPos_eq p.2, hfNeg_eq p.2]
  refine ⟨fun ⟨hw0, hw1, ⟨hz0, hle⟩, hwsum, hz1, _⟩ ↦
    ⟨hw0, hw1, fun i ↦ ⟨hz0 i, hz1 i⟩, hwsum, hle⟩,
    fun ⟨hw0, hw1, hz01, hwsum, hle⟩ ↦
      ⟨hw0, hw1, ⟨fun i ↦ (hz01 i).1, hle⟩, hwsum, fun i ↦ (hz01 i).2, fun l ↦ ?_⟩⟩
  have hdom_cast (j₀ : Fin m) :
      p.2 j₀.castSucc ≤
        (∑ j : Fin m, p.2 j.castSucc) - ((m : ℝ) - 1) * p.2 (Fin.last m) := by
    have hm1 : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hcard : ((Finset.univ.erase j₀ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, Nat.cast_sub hm1,
        Nat.cast_one]
    have hsum_erase :
        ((m : ℝ) - 1) * p.2 (Fin.last m) ≤
          ∑ j ∈ Finset.univ.erase j₀, p.2 j.castSucc := by
      rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j _ ↦ hle j
    linarith
  cases l using Fin.lastCases with
  | cast j₀ => exact hdom_cast j₀
  | last =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · exact (hle ⟨0, hm_pos⟩).trans (hdom_cast ⟨0, hm_pos⟩)

end Papers.arxiv_2303_18158
