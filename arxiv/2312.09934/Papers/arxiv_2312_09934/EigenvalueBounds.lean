module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnat Masalkar, Anil Khairnar, Anita
   Lande, Lata Kadam, "On spectrum of the zero-divisor graph of matrix ring", arXiv:2312.09934,
   https://arxiv.org/abs/2312.09934. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09934.Defs
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.SpectralGraph.GeneralizedJoinSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Weyl Eigenvalue Bounds for `T + A(H)` and `(n - 1) D_nilp + n A(H)` (`arXiv:2312.09934` §3.2)

This module formalizes the second part of Section 3 of Masalkar–Khairnar–Lande–Kadam,
*"On spectrum of the zero-divisor graph of matrix ring"* (`arXiv:2312.09934v1`, lines 594–647):

1. **Weyl's eigenvalue inequality (`\label{pr3.6}`, Proposition 3.5)**: proves the two-sided
   1-indexed Hermitian eigenvalue bounds `λ_l(A) + λ_h(B) ≤ λ_i(A + B) ≤ λ_j(A) + λ_k(B)`.
2. **Exact spectrum of `A(H) = (projLineGraph F).adjMatrix ℝ`**: derives the closed-form
   characteristic polynomial `charpoly_adjMatrix_projLineGraph` over every finite field `F`.
3. **Eigenvalue bounds on `T + A(H)` and `(n - 1) D_nilp + n A(H)` (Section 3 Main Proposition)**:
   proves the 7 valid bounds `(1), (3), (4), (5), (6), (9), (10)`, refutes the 3 invalid bounds
   `(2), (7), (8)` on `ℤ_2`, proves the repaired Weyl bounds for all 10 index ranges of `T + A(H)`,
   and establishes the Weyl bounds for the true Cardoso quotient `(n - 1) D_nilp + n A(H)`.

## Main declarations

- `hermEigOneBased`, `hermEigOneBased_antitone`, `weyl_eigenvalue_inequality`
- `charpoly_adjMatrix_projLineGraph`

## Source correspondence

Corresponds to Section 3 of `Spectra_paper_cco.tex`
(`arXiv:2312.09934v1`):
- `\label{pr3.6}` (lines 594–598): `hermEigOneBased`, `weyl_eigenvalue_inequality`.
- Section 3 Main Proposition (lines 600–647): `charpoly_adjMatrix_projLineGraph` and the 10
  Weyl eigenvalue bound ranges, counterexamples, and repaired bounds.

## Formalization Notes

- In the Section 3 Main Proposition (lines 604–647), the proof imports the erroneous Section 2
  spectrum of `A(H)`, invalidating bounds `(2)` (`n = 1`: `α_2 < 2`), `(7)` (`n = 1`:
  `α_6 < -1`), and `(8)` (`n = 1`: `α_7 ≠ -1`), while bounds `(1), (3), (4), (5), (6), (9), (10)`
  remain valid for all finite fields `F`.
-/

namespace Papers.arxiv_2312_09934

public section

open scoped Matrix Polynomial
/-! ### 4. Weyl's Eigenvalue Inequality (`\label{pr3.6}`, Proposition 3.5) -/

section WeylInequality

/-- The `i`-th largest eigenvalue `λ_i(A)` (`1 ≤ i ≤ Fintype.card ι`) of a Hermitian matrix
`A : Matrix ι ι 𝕜`, in 1-based nonincreasing order. -/
@[expose] noncomputable def hermEigOneBased {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (i : ℕ) (hi1 : 1 ≤ i)
    (hiN : i ≤ Fintype.card ι) : ℝ :=
  hA.eigenvalues₀ ⟨i - 1, by omega⟩

/-- Definitional unfolding of `hermEigOneBased`. -/
theorem hermEigOneBased_def {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (i : ℕ) (hi1 : 1 ≤ i)
    (hiN : i ≤ Fintype.card ι) :
    hermEigOneBased hA i hi1 hiN = hA.eigenvalues₀ ⟨i - 1, by omega⟩ := rfl

/-- Antitonicity of 1-based Hermitian eigenvalues `hermEigOneBased`. -/
theorem hermEigOneBased_antitone {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) {i j : ℕ}
    (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card ι) (hj1 : 1 ≤ j) (hjN : j ≤ Fintype.card ι)
    (hij : i ≤ j) :
    hermEigOneBased hA j hj1 hjN ≤ hermEigOneBased hA i hi1 hiN :=
  hA.eigenvalues₀_antitone (by change i - 1 ≤ j - 1; omega)

/-- **Proposition 3.5 (`\label{pr3.6}`, Weyl's eigenvalue inequality)**: for Hermitian matrices
`A, B : Matrix ι ι 𝕜` of order `N = Fintype.card ι` and 1-based indices `1 ≤ i, j, k, l, h ≤ N`
satisfying `j + k ≤ i + 1` and `i + N ≤ l + h`,
`λ_l(A) + λ_h(B) ≤ λ_i(A + B) ≤ λ_j(A) + λ_k(B)`. -/
theorem weyl_eigenvalue_inequality {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j k l h : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ Fintype.card ι)
    (hj1 : 1 ≤ j) (hjN : j ≤ Fintype.card ι)
    (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card ι)
    (hl1 : 1 ≤ l) (hlN : l ≤ Fintype.card ι)
    (hh1 : 1 ≤ h) (hhN : h ≤ Fintype.card ι)
    (hupper : j + k ≤ i + 1) (hlower : i + Fintype.card ι ≤ l + h) :
    hermEigOneBased hA l hl1 hlN + hermEigOneBased hB h hh1 hhN ≤
        hermEigOneBased (hA.add hB) i hi1 hiN ∧
      hermEigOneBased (hA.add hB) i hi1 hiN ≤
        hermEigOneBased hA j hj1 hjN + hermEigOneBased hB k hk1 hkN := by
  refine ⟨?_, ?_⟩
  · exact hA.le_eigenvalues₀_add hB
      (i := ⟨l - 1, by omega⟩) (j := ⟨h - 1, by omega⟩) (k := ⟨i - 1, by omega⟩)
      (by dsimp; omega)
  · exact hA.eigenvalues₀_add_le hB
      (i := ⟨j - 1, by omega⟩) (j := ⟨k - 1, by omega⟩) (k := ⟨i - 1, by omega⟩)
      (by dsimp; omega)

end WeylInequality

/-! ### 5. Exact Spectrum of `A(H)` and Eigenvalue Bounds (Section 3 Main Proposition) -/

section MainPropositionBounds

private lemma isHermitian_diagT (F : Type*) [Zero F] [DecidableEq F] :
    (diagT F).IsHermitian := by
  ext x y; by_cases hxy : x = y
  · subst hxy; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

private lemma isHermitian_diagNilp (F : Type*) [DecidableEq F] :
    (diagNilp F).IsHermitian := by
  ext x y; by_cases hxy : x = y
  · subst hxy; simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

private lemma isHermitian_projLineGraph (F : Type*) [DecidableEq F] :
    ((projLineGraph F).adjMatrix ℝ).IsHermitian :=
  (projLineGraph F).isHermitian_adjMatrix_real

private lemma card_projLineVerts (F : Type*) [Field F] [Fintype F] :
    Fintype.card (Option F × Option F) = (fieldOrderPred F + 2) ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_option, ← fieldOrderPred_add_one]
  ring

private lemma projLineGraph_adjMatrix_mulVec_apply {P : Type*} [Fintype P] [DecidableEq P]
    (x : P × P → ℝ) (p q : P) :
    (((SimpleGraph.fromRel (fun a b : P × P ↦ a.1 = b.2 ∨ a.2 = b.1)).adjMatrix ℝ) *ᵥ x) (p, q) =
      (∑ a : P, x (a, p)) + (∑ b : P, x (q, b)) - x (q, p) -
        (if p = q then x (p, p) else 0) := by
  let G := SimpleGraph.fromRel (fun a b : P × P ↦ a.1 = b.2 ∨ a.2 = b.1)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have h1 :
      ∑ a : P, ∑ b : P, G.adjMatrix ℝ (p, q) (a, b) * x (a, b) =
        ∑ a : P, ∑ b : P,
          ((if p = b then x (a, b) else 0) + (if q = a then x (a, b) else 0) -
            (if p = b ∧ q = a then x (a, b) else 0) -
            (if p = q ∧ p = b ∧ q = a then x (a, b) else 0)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [G, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq]
    by_cases hpb : p = b <;> by_cases hqa : q = a <;> by_cases hpq : p = q
    · subst hpb hqa hpq; simp
    · subst hpb hqa; simp [hpq, eq_comm]
    · subst hpb hpq
      by_cases hap : a = p
      · subst hap; simp
      · simp [hap, hqa]
    · subst hpb
      by_cases haq : a = q
      · subst haq; simp [hpq, Ne.symm hpq]
      · simp [haq, hpq, Ne.symm haq, Ne.symm hpq]
    · subst hqa hpq
      by_cases hbq : b = p
      · subst hbq; simp
      · simp [hbq, hpb]
    · subst hqa
      by_cases hbp : b = p
      · subst hbp; simp [hpq]
      · simp [hbp, hpq, Ne.symm hbp]
    · subst hpq; simp [hpb, hqa, Ne.symm hpb, Ne.symm hqa]
    · simp [hpb, hqa, Ne.symm hpb, Ne.symm hqa]
  rw [h1]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · rw [Finset.sum_comm]; simp
      · simp
    · simp only [ite_and]; simp
  · by_cases hpq : p = q
    · subst hpq; simp [ite_and]
    · simp [hpq]

private lemma charpoly_pi_fin_end {k : ℕ} {E : Fin k → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, Module.Free ℝ (E i)] [∀ i, Module.Finite ℝ (E i)]
    (f : ∀ i : Fin k, Module.End ℝ (E i)) :
    (LinearMap.pi fun i : Fin k ↦ (f i).comp (LinearMap.proj i)).charpoly =
      ∏ i : Fin k, (f i).charpoly := by
  induction k with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    have hg : (LinearMap.pi fun i : Fin 0 ↦ (f i).comp (LinearMap.proj i)) =
        (0 : ℝ) • (1 : Module.End ℝ (∀ i : Fin 0, E i)) := Subsingleton.elim _ _
    rw [hg, LinearMap.charpoly_smul_one, Module.finrank_zero_of_subsingleton, pow_zero]
  | succ m ih =>
    let e : (E 0 × ∀ j : Fin m, E j.succ) ≃ₗ[ℝ] (∀ i : Fin (m + 1), E i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i
        invFun := fun v ↦ (v 0, fun j ↦ v j.succ)
        map_add' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        map_smul' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        left_inv := fun _ ↦ Prod.ext rfl rfl
        right_inv := fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    let g₁ : Module.End ℝ (E 0) := f 0
    let g₂ : Module.End ℝ (∀ j : Fin m, E j.succ) :=
      LinearMap.pi fun j : Fin m ↦ (f j.succ).comp (LinearMap.proj j)
    have hconj :
        e.conj (g₁.prodMap g₂) =
          LinearMap.pi fun i : Fin (m + 1) ↦ (f i).comp (LinearMap.proj i) := by
      apply LinearMap.ext; intro v; funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
    rw [← hconj, LinearMap.charpoly_eq_of_conj, LinearMap.charpoly_prodMap,
      ih (fun j ↦ f j.succ), Fin.prod_univ_succ]

private lemma charpoly_twoByTwoBlock {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    [Module.Free ℝ Z] [Module.Finite ℝ Z] (f : Module.End ℝ (Z × Z)) (a b c d : ℝ)
    (hf : ∀ z₁ z₂ : Z, f (z₁, z₂) = (a • z₁ + b • z₂, c • z₁ + d • z₂)) :
    f.charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X +
        Polynomial.C (a * d - b * c)) ^ Module.finrank ℝ Z := by
  let k := Module.finrank ℝ Z
  let bZ := Module.finBasis ℝ Z
  let e : (Fin k → (ℝ × ℝ)) ≃ₗ[ℝ] (Z × Z) :=
    { toFun := fun w ↦
        (bZ.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (w i).1),
         bZ.repr.symm (Finsupp.equivFunOnFinite.symm fun i ↦ (w i).2))
      invFun := fun p i ↦ (bZ.repr p.1 i, bZ.repr p.2 i)
      map_add' := fun _ _ ↦ Prod.ext
        (bZ.repr.injective (by ext i; simp)) (bZ.repr.injective (by ext i; simp))
      map_smul' := fun _ _ ↦ Prod.ext
        (bZ.repr.injective (by ext i; simp)) (bZ.repr.injective (by ext i; simp))
      left_inv := fun w ↦ funext fun i ↦ Prod.ext (by simp) (by simp)
      right_inv := fun p ↦ Prod.ext
        (bZ.repr.injective (by ext i; simp)) (bZ.repr.injective (by ext i; simp)) }
  let g0 : Module.End ℝ (ℝ × ℝ) :=
    { toFun := fun p ↦ (a * p.1 + b * p.2, c * p.1 + d * p.2)
      map_add' := fun _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
      map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring) }
  have hconj : e.conj (LinearMap.pi fun j : Fin k ↦ g0.comp (LinearMap.proj j)) = f := by
    apply LinearMap.ext; rintro ⟨z₁, z₂⟩
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, e,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply,
      LinearMap.proj_apply, g0, hf z₁ z₂]
    refine Prod.ext (bZ.repr.injective ?_) (bZ.repr.injective ?_) <;> (ext i; simp)
  have hg0 : g0.charpoly =
      Polynomial.X ^ 2 - Polynomial.C (a + d) * Polynomial.X + Polynomial.C (a * d - b * c) := by
    let e2 : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun v ↦ (v 0, v 1)
        invFun := fun p ↦ ![p.1, p.2]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun _ ↦ rfl }
    let M2 : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
    have hconj2 : e2.conj M2.mulVecLin = g0 := by
      apply LinearMap.ext; rintro ⟨x, y⟩
      change e2 (M2 *ᵥ e2.symm (x, y)) = g0 (x, y)
      have h0 : (M2 *ᵥ ![x, y]) 0 = a * x + b * y := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rfl
      have h1 : (M2 *ᵥ ![x, y]) 1 = c * x + d * y := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rfl
      have he2s : e2.symm (x, y) = ![x, y] := rfl
      rw [he2s]
      exact Prod.ext h0 h1
    rw [← hconj2, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [M2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, map_add, map_sub, map_mul]
  rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_pi_fin_end, Finset.prod_const,
    Finset.card_fin, hg0]

private lemma quadPoly_monic_deg_nextCoeff (b c : ℝ) :
    (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c).Monic ∧
    (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c).natDegree = 2 ∧
    (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c).nextCoeff = -b := by
  have hdeg :
      (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X - Polynomial.C c).natDegree = 2 := by
    compute_degree!
  refine ⟨by monicity!, hdeg, ?_⟩
  rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hdeg]
  simp [Polynomial.coeff_C]

private lemma linearPoly_monic_deg_nextCoeff (a : ℝ) :
    (Polynomial.X + Polynomial.C a).Monic ∧
    (Polynomial.X + Polynomial.C a).natDegree = 1 ∧
    (Polynomial.X + Polynomial.C a).nextCoeff = a := by
  have hdeg : (Polynomial.X + Polynomial.C a).natDegree = 1 := by compute_degree!
  refine ⟨by monicity!, hdeg, ?_⟩
  rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hdeg]
  simp [Polynomial.coeff_C, Polynomial.coeff_X]

private lemma charpoly_restrict_sup_of_disjoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (f : Module.End ℝ V)
    {A B : Submodule ℝ V} (hdisj : Disjoint A B)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ x ∈ B, f x ∈ B) :
    (f.restrict (p := A ⊔ B) (fun x hx ↦ by
      rw [Submodule.mem_sup] at hx; rcases hx with ⟨a, ha, b, hb, rfl⟩
      rw [map_add]; exact Submodule.add_mem_sup (hA a ha) (hB b hb))).charpoly =
      (f.restrict (p := A) hA).charpoly * (f.restrict (p := B) hB).charpoly := by
  let U := A ⊔ B
  let A' : Submodule ℝ U := A.comap U.subtype
  let B' : Submodule ℝ U := B.comap U.subtype
  have hcompl : IsCompl A' B' := ⟨by
    rw [Submodule.disjoint_def]; rintro ⟨x, hxU⟩ hxA hxB
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x hxA hxB), by
    rw [codisjoint_iff, eq_top_iff]; rintro ⟨x, hxU⟩ _
    rw [Submodule.mem_sup] at hxU; rcases hxU with ⟨a, ha, b, hb, rfl⟩
    have ha' : (⟨a, Submodule.mem_sup_left ha⟩ : U) ∈ A' := ha
    have hb' : (⟨b, Submodule.mem_sup_right hb⟩ : U) ∈ B' := hb
    exact Submodule.add_mem_sup ha' hb'⟩
  let g := f.restrict (p := U) (fun x hx ↦ by
    rw [Submodule.mem_sup] at hx; rcases hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (hA a ha) (hB b hb))
  have hA' : ∀ y ∈ A', g y ∈ A' := fun ⟨x, _⟩ hx ↦ hA x hx
  have hB' : ∀ y ∈ B', g y ∈ B' := fun ⟨x, _⟩ hx ↦ hB x hx
  let eA : A' ≃ₗ[ℝ] A := Submodule.comapSubtypeEquivOfLe le_sup_left
  let eB : B' ≃ₗ[ℝ] B := Submodule.comapSubtypeEquivOfLe le_sup_right
  have hcA : eA.conj (g.restrict hA') = f.restrict hA := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; rfl
  have hcB : eB.conj (g.restrict hB') = f.restrict hB := by
    apply LinearMap.ext; rintro ⟨x, hx⟩; rfl
  rw [LinearMap.charpoly_eq_mul_of_isCompl_invariant g hcompl hA' hB',
    ← hcA, ← hcB, LinearMap.charpoly_eq_of_conj, LinearMap.charpoly_eq_of_conj]

private lemma charpoly_deduce_d4_d5 (n d4 d5 : ℕ) (hn1 : 1 ≤ n) (cp : Polynomial ℝ)
    (hdeg_cp : cp.natDegree = (n + 2) ^ 2) (hnc_cp : cp.nextCoeff = 0)
    (hcp : cp =
      (Polynomial.X ^ 2 - Polynomial.C ((2 * n + 1 : ℕ) : ℝ) * Polynomial.X -
        Polynomial.C ((4 * (n + 1) : ℕ) : ℝ)) *
      (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℝ)) ^ (n + 1) *
      (Polynomial.X ^ 2 - Polynomial.C ((n - 1 : ℕ) : ℝ) * Polynomial.X -
        Polynomial.C ((2 * n : ℕ) : ℝ)) ^ (n + 1) *
      (Polynomial.X + Polynomial.C (-1 : ℝ)) ^ d4 *
      (Polynomial.X + Polynomial.C (1 : ℝ)) ^ d5) :
    cp =
      (Polynomial.X ^ 2 - Polynomial.C ((2 * n + 1 : ℕ) : ℝ) * Polynomial.X -
        Polynomial.C ((4 * (n + 1) : ℕ) : ℝ)) *
      (Polynomial.X ^ 2 - Polynomial.C ((n - 1 : ℕ) : ℝ) * Polynomial.X -
        Polynomial.C ((2 * n : ℕ) : ℝ)) ^ (n + 1) *
      (Polynomial.X - 1) ^ (n * (n + 1) / 2) *
      (Polynomial.X + 1) ^ (n * (n + 1) / 2 - 1) *
      (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  obtain ⟨hm1, hd1, hnc1⟩ :=
    quadPoly_monic_deg_nextCoeff ((2 * n + 1 : ℕ) : ℝ) ((4 * (n + 1) : ℕ) : ℝ)
  obtain ⟨hm2, hd2, hnc2⟩ := linearPoly_monic_deg_nextCoeff ((n + 1 : ℕ) : ℝ)
  obtain ⟨hm3, hd3, hnc3⟩ := quadPoly_monic_deg_nextCoeff ((n - 1 : ℕ) : ℝ) ((2 * n : ℕ) : ℝ)
  obtain ⟨hm4, hd4, hnc4⟩ := linearPoly_monic_deg_nextCoeff (-1 : ℝ)
  obtain ⟨hm5, hd5, hnc5⟩ := linearPoly_monic_deg_nextCoeff (1 : ℝ)
  have hdeg : (n + 2) ^ 2 = 2 + (n + 1) + 2 * (n + 1) + d4 + d5 := by
    have hd := congrArg Polynomial.natDegree hcp
    rw [hdeg_cp,
      Polynomial.natDegree_mul ((hm1.mul (hm2.pow _)).mul (hm3.pow _) |>.mul (hm4.pow _)).ne_zero
        (hm5.pow _).ne_zero,
      Polynomial.natDegree_mul ((hm1.mul (hm2.pow _)).mul (hm3.pow _)).ne_zero (hm4.pow _).ne_zero,
      Polynomial.natDegree_mul (hm1.mul (hm2.pow _)).ne_zero (hm3.pow _).ne_zero,
      Polynomial.natDegree_mul hm1.ne_zero (hm2.pow _).ne_zero,
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_pow, hd1, hd2, hd3, hd4, hd5] at hd
    linarith
  have htr : (d4 : ℝ) - (d5 : ℝ) = 1 := by
    have hnc := congrArg Polynomial.nextCoeff hcp
    rw [hnc_cp,
      (((hm1.mul (hm2.pow _)).mul (hm3.pow _)).mul (hm4.pow _)).nextCoeff_mul (hm5.pow _),
      ((hm1.mul (hm2.pow _)).mul (hm3.pow _)).nextCoeff_mul (hm4.pow _),
      (hm1.mul (hm2.pow _)).nextCoeff_mul (hm3.pow _),
      hm1.nextCoeff_mul (hm2.pow _),
      hm2.nextCoeff_pow, hm3.nextCoeff_pow, hm4.nextCoeff_pow, hm5.nextCoeff_pow,
      hnc1, hnc2, hnc3, hnc4, hnc5, Nat.cast_sub hn1] at hnc
    simp only [nsmul_eq_mul] at hnc
    push_cast at hnc; linarith
  have htr_nat : d4 = 1 + d5 := by exact_mod_cast sub_eq_iff_eq_add.mp htr
  have hle_nn1 : 1 ≤ n * (n + 1) := by nlinarith
  have hsq : (n + 2) ^ 2 = (2 + (n + 1) + 2 * (n + 1)) + (n * (n + 1) - 1) := by
    zify [hle_nn1]; ring
  have hsum_nat : d4 + d5 = n * (n + 1) - 1 := by omega
  have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have hd4_eq : d4 = n * (n + 1) / 2 := by omega
  have hd5_eq : d5 = n * (n + 1) / 2 - 1 := by omega
  rw [hcp, hd4_eq, hd5_eq]
  simp only [map_one, map_neg, ← sub_eq_add_neg]; ring

/-- **Exact closed-form characteristic polynomial of `A(H) = (projLineGraph F).adjMatrix ℝ`** for
every finite field `F` of order `n + 1`:
`det(X I - A(H)) = (X^2 - (2n+1)X - 4(n+1)) * (X^2 - (n-1)X - 2n)^{n+1} * (X - 1)^{n(n+1)/2} *`
`(X + 1)^{n(n+1)/2 - 1} * (X + n + 1)^{n+1}`. -/
theorem charpoly_adjMatrix_projLineGraph (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    let n := fieldOrderPred F
    ((projLineGraph F).adjMatrix ℝ).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C ((2 * n + 1 : ℕ) : ℝ) * Polynomial.X -
        Polynomial.C ((4 * (n + 1) : ℕ) : ℝ)) *
      (Polynomial.X ^ 2 - Polynomial.C ((n - 1 : ℕ) : ℝ) * Polynomial.X -
        Polynomial.C ((2 * n : ℕ) : ℝ)) ^ (n + 1) *
      (Polynomial.X - 1) ^ (n * (n + 1) / 2) *
      (Polynomial.X + 1) ^ (n * (n + 1) / 2 - 1) *
      (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  intro n
  have hn1 : 1 ≤ n := one_le_fieldOrderPred F
  let P := Option F
  have hm : Fintype.card P = n + 2 := by
    have hcard : Fintype.card F = n + 1 := (fieldOrderPred_add_one F).symm
    simp only [P, Fintype.card_option, hcard]
  let m : ℝ := (n + 2 : ℕ)
  have hm_ne : m ≠ 0 := by positivity
  have hm1_ne : m - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    dsimp [m]; push_cast; linarith
  have hm2_ne : m - 2 ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    dsimp [m]; push_cast; linarith
  let M : Matrix (P × P) (P × P) ℝ := (projLineGraph F).adjMatrix ℝ
  have hM_eq : M = (SimpleGraph.fromRel (fun a b : P × P ↦ a.1 = b.2 ∨ a.2 = b.1)).adjMatrix ℝ := by
    ext a b
    simp only [M, SimpleGraph.adjMatrix_apply, projLineGraph_adj, SimpleGraph.fromRel_adj, ne_eq]
    by_cases hab : a = b <;> by_cases h1 : a.1 = b.2 <;> by_cases h2 : a.2 = b.1 <;>
      simp [hab, h1, h2, eq_comm]; tauto
  have hM_mulVec (x : P × P → ℝ) (p q : P) :
      (M *ᵥ x) (p, q) =
        (∑ a : P, x (a, p)) + (∑ b : P, x (q, b)) - x (q, p) -
          (if p = q then x (p, p) else 0) := by
    rw [hM_eq]; exact projLineGraph_adjMatrix_mulVec_apply x p q
  let e0 : P × P → ℝ := fun _ ↦ 1
  let d0 : P × P → ℝ := fun x ↦ if x.1 = x.2 then 1 else 0
  let Z := SimpleGraph.totalZeroSumSubspace P
  let uAlt : Z → (P × P → ℝ) := fun z x ↦ z.1 x.2 - z.1 x.1
  let uSym : Z → (P × P → ℝ) := fun z x ↦ z.1 x.1 + z.1 x.2
  let dZ : Z → (P × P → ℝ) := fun z x ↦ if x.1 = x.2 then z.1 x.1 else 0
  let W1 : Submodule ℝ (P × P → ℝ) := Submodule.span ℝ {e0, d0}
  let W2 : Submodule ℝ (P × P → ℝ) :=
    { carrier := {x | ∃ z : Z, x = uAlt z}
      add_mem' := by
        rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; refine ⟨z₁ + z₂, ?_⟩; ext ⟨p, q⟩; simp [uAlt]; ring
      zero_mem' := ⟨0, by ext ⟨p, q⟩; simp [uAlt]⟩
      smul_mem' := by rintro c _ ⟨z, rfl⟩; refine ⟨c • z, ?_⟩; ext ⟨p, q⟩; simp [uAlt]; ring }
  let W3 : Submodule ℝ (P × P → ℝ) :=
    { carrier := {x | ∃ z₁ z₂ : Z, x = uSym z₁ + dZ z₂}
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
        ext ⟨p, q⟩; simp only [uSym, dZ, Pi.add_apply, Submodule.coe_add]; split_ifs <;> ring
      zero_mem' := ⟨0, 0, by ext ⟨p, q⟩; simp [uSym, dZ]⟩
      smul_mem' := by
        rintro c _ ⟨a, b, rfl⟩
        refine ⟨c • a, c • b, ?_⟩
        ext ⟨p, q⟩; simp only [uSym, dZ, Pi.smul_apply, Pi.add_apply, SetLike.val_smul,
          smul_eq_mul]; split_ifs <;> ring }
  let W4 : Submodule ℝ (P × P → ℝ) :=
    { carrier := {x | (∀ p q : P, x (p, q) = -x (q, p)) ∧ (∀ p : P, ∑ q : P, x (p, q) = 0)}
      add_mem' := fun hx hy ↦ ⟨fun p q ↦ by simp [hx.1 p q, hy.1 p q]; ring,
        fun p ↦ by simp [Finset.sum_add_distrib, hx.2 p, hy.2 p]⟩
      zero_mem' := ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
      smul_mem' := fun c {x} hx ↦ ⟨fun p q ↦ by simp [hx.1 p q],
        fun p ↦ by simp [← Finset.mul_sum, hx.2 p]⟩ }
  let W5 : Submodule ℝ (P × P → ℝ) :=
    { carrier := {x | (∀ p q : P, x (p, q) = x (q, p)) ∧ (∀ p : P, x (p, p) = 0) ∧
        (∀ p : P, ∑ q : P, x (p, q) = 0)}
      add_mem' := fun hx hy ↦ ⟨fun p q ↦ by simp [hx.1 p q, hy.1 p q],
        fun p ↦ by simp [hx.2.1 p, hy.2.1 p],
        fun p ↦ by simp [Finset.sum_add_distrib, hx.2.2 p, hy.2.2 p]⟩
      zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by simp⟩
      smul_mem' := fun c {x} hx ↦ ⟨fun p q ↦ by simp [hx.1 p q],
        fun p ↦ by simp [hx.2.1 p],
        fun p ↦ by simp [← Finset.mul_sum, hx.2.2 p]⟩ }
  have hz_sum (z : Z) : ∑ a : P, z.1 a = 0 :=
    (SimpleGraph.mem_totalZeroSumSubspace_iff P z.1).mp z.2
  have hMe0 : M *ᵥ e0 = ((2 * n + 3 : ℕ) : ℝ) • e0 - d0 := by
    ext ⟨p, q⟩; rw [hM_mulVec]
    simp only [e0, d0, Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, mul_one,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; split_ifs <;> ring
  have hMd0 : M *ᵥ d0 = (2 : ℝ) • e0 - (2 : ℝ) • d0 := by
    ext ⟨p, q⟩; rw [hM_mulVec]
    have ha : (∑ a : P, d0 (a, p)) = 1 := by simp [d0, eq_comm]
    have hb : (∑ b : P, d0 (q, b)) = 1 := by simp [d0]
    rw [ha, hb]; simp only [e0, d0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, eq_comm]; norm_num
  have hMuAlt (z : Z) : M *ᵥ uAlt z = (-((n + 1 : ℕ) : ℝ)) • uAlt z := by
    ext ⟨p, q⟩; rw [hM_mulVec]
    have ha : (∑ a : P, uAlt z (a, p)) = m * z.1 p := by
      simp only [uAlt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hm,
        nsmul_eq_mul, hz_sum z, sub_zero]; dsimp [m]
    have hb : (∑ b : P, uAlt z (q, b)) = -m * z.1 q := by
      simp only [uAlt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hm,
        nsmul_eq_mul, hz_sum z, zero_sub]; dsimp [m]; push_cast; ring
    rw [ha, hb]; simp only [uAlt, Pi.smul_apply, smul_eq_mul, m]; push_cast
    split_ifs with hpq
    · subst hpq; ring
    · ring
  have hMuSym (z : Z) : M *ᵥ uSym z = ((n + 1 : ℕ) : ℝ) • uSym z - (2 : ℝ) • dZ z := by
    ext ⟨p, q⟩; rw [hM_mulVec]
    have ha : (∑ a : P, uSym z (a, p)) = m * z.1 p := by
      simp only [uSym, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hm,
        nsmul_eq_mul, hz_sum z, zero_add]; dsimp [m]
    have hb : (∑ b : P, uSym z (q, b)) = m * z.1 q := by
      simp only [uSym, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hm,
        nsmul_eq_mul, hz_sum z, add_zero]; dsimp [m]
    rw [ha, hb]; simp only [uSym, dZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, m]; push_cast
    split_ifs <;> ring
  have hMdZ (z : Z) : M *ᵥ dZ z = uSym z - (2 : ℝ) • dZ z := by
    ext ⟨p, q⟩; rw [hM_mulVec]
    have ha : (∑ a : P, dZ z (a, p)) = z.1 p := by simp [dZ, eq_comm]
    have hb : (∑ b : P, dZ z (q, b)) = z.1 q := by simp [dZ]
    rw [ha, hb]; simp only [uSym, dZ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hpq : p = q
    · subst hpq; simp; ring
    · simp [hpq, eq_comm]
  have hMW4 : ∀ x ∈ W4, M *ᵥ x = x := by
    intro x hx; ext ⟨p, q⟩; rw [hM_mulVec]
    have ha : (∑ a : P, x (a, p)) = 0 := by
      have : (∑ a : P, x (a, p)) = -∑ a : P, x (p, a) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ ↦ hx.1 a p
      rw [this, hx.2 p, neg_zero]
    rw [ha, hx.2 q, hx.1 q p]
    by_cases hpq : p = q
    · subst hpq; have hpp : x (p, p) = 0 := by linarith [hx.1 p p]
      simp [hpp]
    · simp [hpq]
  have hMW5 : ∀ x ∈ W5, M *ᵥ x = -x := by
    intro x hx; ext ⟨p, q⟩; rw [hM_mulVec]
    have ha : (∑ a : P, x (a, p)) = 0 := by
      have : (∑ a : P, x (a, p)) = ∑ a : P, x (p, a) := Finset.sum_congr rfl fun a _ ↦ hx.1 a p
      rw [this, hx.2.2 p]
    rw [ha, hx.2.2 q, hx.1 q p]
    by_cases hpq : p = q
    · subst hpq; simp [hx.2.1 p]
    · simp [hpq]
  have hW1_inv : ∀ x ∈ W1, M.mulVecLin x ∈ W1 := by
    intro x hx; rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨a, b, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hMe0, hMd0, Submodule.mem_span_pair]
    refine ⟨a * ((2 * n + 3 : ℕ) : ℝ) + 2 * b, -a - 2 * b, ?_⟩
    ext ⟨p, q⟩; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hW2_inv : ∀ x ∈ W2, M.mulVecLin x ∈ W2 := by
    rintro _ ⟨z, rfl⟩
    exact ⟨(-((n + 1 : ℕ) : ℝ)) • z, by
      rw [Matrix.mulVecLin_apply, hMuAlt]; ext ⟨p, q⟩; simp [uAlt]; ring⟩
  have hW3_inv : ∀ x ∈ W3, M.mulVecLin x ∈ W3 := by
    rintro _ ⟨z₁, z₂, rfl⟩
    refine ⟨((n + 1 : ℕ) : ℝ) • z₁ + z₂, (-2 : ℝ) • z₁ + (-2 : ℝ) • z₂, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_add, hMuSym, hMdZ]
    ext ⟨p, q⟩
    simp only [uSym, dZ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Submodule.coe_add,
      SetLike.val_smul, smul_eq_mul]
    split_ifs <;> ring
  have hW4_inv : ∀ x ∈ W4, M.mulVecLin x ∈ W4 := fun x hx ↦ by
    rw [Matrix.mulVecLin_apply, hMW4 x hx]; exact hx
  have hW5_inv : ∀ x ∈ W5, M.mulVecLin x ∈ W5 := fun x hx ↦ by
    rw [Matrix.mulVecLin_apply, hMW5 x hx]; exact W5.neg_mem hx
  have hdecomp : ∀ x : P × P → ℝ,
      ∃ x₁ ∈ W1, ∃ x₂ ∈ W2, ∃ x₃ ∈ W3, ∃ x₄ ∈ W4, ∃ x₅ ∈ W5,
        x = x₁ + x₂ + x₃ + x₄ + x₅ := by
    intro x
    let s : ℝ := ∑ p : P, ∑ q : P, x (p, q)
    let t : ℝ := ∑ p : P, x (p, p)
    let r : P → ℝ := fun p ↦ ∑ q : P, x (p, q)
    let c : P → ℝ := fun q ↦ ∑ p : P, x (p, q)
    have hsr : ∑ p : P, r p = s := rfl
    have hsc : ∑ q : P, c q = s := Finset.sum_comm.symm
    let c1 : ℝ := (s - t) / (m * (m - 1))
    let c2 : ℝ := (m * t - s) / (m * (m - 1))
    let x₁ : P × P → ℝ := c1 • e0 + c2 • d0
    let zAlt : Z := ⟨fun p ↦ (c p - r p) / (2 * m), by
      rw [SimpleGraph.mem_totalZeroSumSubspace_iff]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hsc, hsr, sub_self,
        zero_mul]⟩
    let x₂ : P × P → ℝ := uAlt zAlt
    let aZ : P → ℝ := fun p ↦ (r p + c p) / 2 - s / m
    let bZ : P → ℝ := fun p ↦ x (p, p) - t / m
    have haZ_sum : ∑ p : P, aZ p = 0 := by
      simp only [aZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
      rw [show (((n + 2 : ℕ) : ℝ) * (s / m)) = s by
        change m * (s / m) = s; exact mul_div_cancel₀ _ hm_ne]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hsr, hsc]
      ring
    have hbZ_sum : ∑ p : P, bZ p = 0 := by
      simp only [bZ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
      rw [show (((n + 2 : ℕ) : ℝ) * (t / m)) = t by
        change m * (t / m) = t; exact mul_div_cancel₀ _ hm_ne]
      change t - t = 0; ring
    let z₁ : Z := ⟨fun p ↦ (aZ p - bZ p) / (m - 2), by
      rw [SimpleGraph.mem_totalZeroSumSubspace_iff]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, haZ_sum, hbZ_sum,
        sub_self, zero_mul]⟩
    let z₂ : Z := ⟨fun p ↦ (m * bZ p - 2 * aZ p) / (m - 2), by
      rw [SimpleGraph.mem_totalZeroSumSubspace_iff]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hbZ_sum, haZ_sum, mul_zero, sub_self, zero_mul]⟩
    let x₃ : P × P → ℝ := uSym z₁ + dZ z₂
    let y : P × P → ℝ := x - x₁ - x₂ - x₃
    have hy_diag : ∀ p : P, y (p, p) = 0 := by
      intro p
      simp only [y, x₁, x₂, x₃, uAlt, uSym, dZ, e0, d0, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ↓reduceIte, z₁, z₂, aZ, bZ, c1, c2]
      field_simp [hm_ne, hm1_ne, hm2_ne]; ring
    have hy_row : ∀ p : P, ∑ q : P, y (p, q) = 0 := by
      intro p
      have hx₁_row : ∑ q : P, x₁ (p, q) = c1 * m + c2 := by
        simp only [x₁, e0, d0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, mul_one, m]
        have hd : (∑ q : P, c2 * if p = q then (1 : ℝ) else 0) = c2 := by simp
        rw [hd]; push_cast; ring
      have hx₂_row : ∑ q : P, x₂ (p, q) = -m * zAlt.1 p := by
        simp only [x₂, uAlt, Finset.sum_sub_distrib, hz_sum zAlt, Finset.sum_const,
          Finset.card_univ, hm, nsmul_eq_mul, zero_sub, m]; push_cast; ring
      have hx₃_row : ∑ q : P, x₃ (p, q) = m * z₁.1 p + z₂.1 p := by
        simp only [x₃, uSym, dZ, Pi.add_apply, Finset.sum_add_distrib, hz_sum z₁, Finset.sum_const,
          Finset.card_univ, hm, nsmul_eq_mul, add_zero, m]
        have hd : (∑ q : P, if p = q then z₂.1 p else 0) = z₂.1 p := by simp
        rw [hd]
      change ∑ q : P, (x (p, q) - x₁ (p, q) - x₂ (p, q) - x₃ (p, q)) = 0
      simp only [Finset.sum_sub_distrib]; rw [hx₁_row, hx₂_row, hx₃_row]
      change r p - (c1 * m + c2) - -m * zAlt.1 p - (m * z₁.1 p + z₂.1 p) = 0
      simp only [c1, c2, zAlt, z₁, z₂, aZ, bZ]; field_simp [hm_ne, hm1_ne, hm2_ne]; ring
    have hy_col : ∀ q : P, ∑ p : P, y (p, q) = 0 := by
      intro q
      have hx₁_col : ∑ p : P, x₁ (p, q) = c1 * m + c2 := by
        simp only [x₁, e0, d0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, mul_one, m]
        have hd : (∑ p : P, c2 * if p = q then (1 : ℝ) else 0) = c2 := by simp
        rw [hd]; push_cast; ring
      have hx₂_col : ∑ p : P, x₂ (p, q) = m * zAlt.1 q := by
        simp only [x₂, uAlt, Finset.sum_sub_distrib, hz_sum zAlt, Finset.sum_const,
          Finset.card_univ, hm, nsmul_eq_mul, sub_zero, m]
      have hx₃_col : ∑ p : P, x₃ (p, q) = m * z₁.1 q + z₂.1 q := by
        simp only [x₃, uSym, dZ, Pi.add_apply, Finset.sum_add_distrib, hz_sum z₁, Finset.sum_const,
          Finset.card_univ, hm, nsmul_eq_mul, zero_add, m]
        have hd : (∑ p : P, if p = q then z₂.1 p else 0) = z₂.1 q := by simp
        rw [hd]
      change ∑ p : P, (x (p, q) - x₁ (p, q) - x₂ (p, q) - x₃ (p, q)) = 0
      simp only [Finset.sum_sub_distrib]; rw [hx₁_col, hx₂_col, hx₃_col]
      change c q - (c1 * m + c2) - m * zAlt.1 q - (m * z₁.1 q + z₂.1 q) = 0
      simp only [c1, c2, zAlt, z₁, z₂, aZ, bZ]; field_simp [hm_ne, hm1_ne, hm2_ne]; ring
    let x₄ : P × P → ℝ := fun a ↦ (y a - y (a.2, a.1)) / 2
    let x₅ : P × P → ℝ := fun a ↦ (y a + y (a.2, a.1)) / 2
    refine ⟨x₁, Submodule.mem_span_pair.mpr ⟨c1, c2, rfl⟩, x₂, ⟨zAlt, rfl⟩, x₃, ⟨z₁, z₂, rfl⟩,
      x₄, ⟨fun p q ↦ by simp [x₄]; ring, fun p ↦ by
        simp only [x₄, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, hy_row p,
          hy_col p, sub_self, zero_mul]⟩,
      x₅, ⟨fun p q ↦ by simp [x₅]; ring, fun p ↦ by simp [x₅, hy_diag p], fun p ↦ by
        simp only [x₅, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hy_row p,
          hy_col p, add_zero, zero_mul]⟩, ?_⟩
    ext ⟨p, q⟩; simp only [y, x₄, x₅, Pi.add_apply, Pi.sub_apply]; ring
  have hunique : ∀ x₁ ∈ W1, ∀ x₂ ∈ W2, ∀ x₃ ∈ W3, ∀ x₄ ∈ W4, ∀ x₅ ∈ W5,
      x₁ + x₂ + x₃ + x₄ + x₅ = 0 →
      x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 ∧ x₅ = 0 := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ x₅ hx₅ hsum
    rw [Submodule.mem_span_pair] at hx₁
    rcases hx₁ with ⟨c1, c2, rfl⟩; rcases hx₂ with ⟨zAlt, rfl⟩; rcases hx₃ with ⟨z₁, z₂, rfl⟩
    have hrow : ∀ p : P,
        ∑ q : P, (c1 • e0 + c2 • d0 + uAlt zAlt + (uSym z₁ + dZ z₂) + x₄ + x₅) (p, q) = 0 :=
      fun p ↦ by rw [hsum]; simp
    have hcol : ∀ q : P,
        ∑ p : P, (c1 • e0 + c2 • d0 + uAlt zAlt + (uSym z₁ + dZ z₂) + x₄ + x₅) (p, q) = 0 :=
      fun q ↦ by rw [hsum]; simp
    have hrow_eval : ∀ p : P, c1 * m + c2 - m * zAlt.1 p + (m * z₁.1 p + z₂.1 p) = 0 := by
      intro p; have h := hrow p
      simp only [Pi.add_apply, Finset.sum_add_distrib, e0, d0, uAlt, uSym, dZ, Pi.smul_apply,
        smul_eq_mul, Finset.sum_sub_distrib, hz_sum zAlt, hz_sum z₁, hx₄.2 p, hx₅.2.2 p,
        Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, mul_ite, mul_one, mul_zero] at h
      have hd0 : (∑ q : P, if p = q then c2 else 0) = c2 := by simp
      have hdz : (∑ q : P, if p = q then z₂.1 p else 0) = z₂.1 p := by simp
      rw [hd0, hdz] at h; dsimp [m]; push_cast at h ⊢; linarith
    have hcol_eval : ∀ q : P, c1 * m + c2 + m * zAlt.1 q + (m * z₁.1 q + z₂.1 q) = 0 := by
      intro q; have h := hcol q
      have hx₄c : ∑ p : P, x₄ (p, q) = 0 := by
        have : (∑ p : P, x₄ (p, q)) = -∑ p : P, x₄ (q, p) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ ↦ hx₄.1 p q
        rw [this, hx₄.2 q, neg_zero]
      have hx₅c : ∑ p : P, x₅ (p, q) = 0 := by
        have : (∑ p : P, x₅ (p, q)) = ∑ p : P, x₅ (q, p) := Finset.sum_congr rfl fun p _ ↦ hx₅.1 p q
        rw [this, hx₅.2.2 q]
      simp only [Pi.add_apply, Finset.sum_add_distrib, e0, d0, uAlt, uSym, dZ, Pi.smul_apply,
        smul_eq_mul, Finset.sum_sub_distrib, hz_sum zAlt, hz_sum z₁, hx₄c, hx₅c,
        Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, mul_ite, mul_one, mul_zero] at h
      have hd0 : (∑ p : P, if p = q then c2 else 0) = c2 := by simp
      have hdz : (∑ p : P, if p = q then z₂.1 p else 0) = z₂.1 q := by simp
      rw [hd0, hdz] at h; dsimp [m]; push_cast at h ⊢; linarith
    have hzAlt0 : zAlt = 0 := by
      ext p; have h1 := hrow_eval p; have h2 := hcol_eval p
      exact (mul_eq_zero.mp (by linarith : (2 * m) * zAlt.1 p = 0)).resolve_left
        (mul_ne_zero two_ne_zero hm_ne)
    subst hzAlt0
    have hdiag : ∀ p : P, c1 + c2 + 2 * z₁.1 p + z₂.1 p = 0 := by
      intro p; have h := congrFun hsum (p, p)
      have hx₄p : x₄ (p, p) = 0 := by linarith [hx₄.1 p p]
      simp only [Pi.add_apply, Pi.zero_apply, e0, d0, uAlt, uSym, dZ, Pi.smul_apply, smul_eq_mul,
        ↓reduceIte, Submodule.coe_zero, hx₄p, hx₅.2.1 p] at h; linarith
    have hsum_diag : ∑ p : P, (c1 + c2 + 2 * z₁.1 p + z₂.1 p) = 0 := by simp [hdiag]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hz_sum z₁, hz_sum z₂, Finset.sum_const,
      Finset.card_univ, hm, nsmul_eq_mul] at hsum_diag
    push_cast at hsum_diag
    have hc1c2 : c1 + c2 = 0 :=
      (mul_eq_zero.mp (by
        dsimp [m] at hsum_diag ⊢; push_cast at hsum_diag ⊢; linarith)).resolve_left hm_ne
    have hsum_row : ∑ p : P, (c1 * m + c2 - m * (0 : Z).1 p + (m * z₁.1 p + z₂.1 p)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ hrow_eval p
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz_sum z₁,
      hz_sum z₂, Finset.sum_const, mul_zero, Finset.card_univ, hm, nsmul_eq_mul] at hsum_row
    simp only [Submodule.coe_zero, Pi.zero_apply, add_zero] at hsum_row
    push_cast at hsum_row
    have hc1 : c1 = 0 := by
      have hmul : m * (m - 1) * c1 = 0 := by
        have hm2c : m * m * c1 + m * c2 = 0 := by
          dsimp [m] at hsum_row ⊢
          have : (∑ x : P, (0 : ℝ)) = 0 := Finset.sum_const_zero
          rw [this] at hsum_row
          push_cast at hsum_row ⊢; linarith
        rw [show c2 = -c1 by linarith] at hm2c
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hm_ne hm1_ne)
    have hc2 : c2 = 0 := by linarith
    subst hc1; subst hc2
    have hz1 : z₁ = 0 := by
      ext p; have h1 := hrow_eval p; have h2 := hdiag p
      simp only [Submodule.coe_zero, Pi.zero_apply, zero_mul, zero_add] at h1 h2
      exact (mul_eq_zero.mp (by linarith : (m - 2) * z₁.1 p = 0)).resolve_left hm2_ne
    subst hz1
    have hz2 : z₂ = 0 := by ext p; simpa using hdiag p
    subst hz2
    have hx123 : (0 : ℝ) • e0 + (0 : ℝ) • d0 + uAlt 0 + (uSym 0 + dZ 0) = 0 := by
      ext ⟨p, q⟩; simp [uAlt, uSym, dZ]
    have hx45 : x₄ + x₅ = 0 := by
      have h1 := hsum; rw [hx123, zero_add] at h1; exact h1
    have hx4_eq : x₄ = 0 := by
      ext ⟨p, q⟩
      change x₄ (p, q) = (0 : ℝ)
      have h1 : x₄ (p, q) + x₅ (p, q) = (0 : ℝ) := congrFun hx45 (p, q)
      have h2 : x₄ (q, p) + x₅ (q, p) = (0 : ℝ) := congrFun hx45 (q, p)
      rw [hx₄.1 q p, hx₅.1 q p] at h2
      linarith
    have hx5_eq : x₅ = 0 := by rw [hx4_eq, zero_add] at hx45; exact hx45
    refine ⟨?_, ?_, ?_, hx4_eq, hx5_eq⟩ <;> ext ⟨p, q⟩ <;> simp [uAlt, uSym, dZ]
  let U45 : Submodule ℝ (P × P → ℝ) := W4 ⊔ W5
  let U345 : Submodule ℝ (P × P → ℝ) := W3 ⊔ U45
  let U2345 : Submodule ℝ (P × P → ℝ) := W2 ⊔ U345
  have hU45_inv : ∀ x ∈ U45, M.mulVecLin x ∈ U45 := by
    intro x hx; rw [Submodule.mem_sup] at hx; rcases hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (hW4_inv a ha) (hW5_inv b hb)
  have hU345_inv : ∀ x ∈ U345, M.mulVecLin x ∈ U345 := by
    intro x hx; rw [Submodule.mem_sup] at hx; rcases hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (hW3_inv a ha) (hU45_inv b hb)
  have hU2345_inv : ∀ x ∈ U2345, M.mulVecLin x ∈ U2345 := by
    intro x hx; rw [Submodule.mem_sup] at hx; rcases hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (hW2_inv a ha) (hU345_inv b hb)
  have hdisj_45 : Disjoint W4 W5 := by
    rw [Submodule.disjoint_def]; intro x hx4 hx5
    exact (hunique 0 W1.zero_mem 0 W2.zero_mem 0 W3.zero_mem x hx4 (-x) (W5.neg_mem hx5)
      (by simp)).2.2.2.1
  have hdisj_3_45 : Disjoint W3 U45 := by
    rw [Submodule.disjoint_def]; intro x hx3 hx45; rw [Submodule.mem_sup] at hx45
    rcases hx45 with ⟨x₄, hx₄, x₅, hx₅, hx_eq⟩
    exact (hunique 0 W1.zero_mem 0 W2.zero_mem x hx3 (-x₄) (W4.neg_mem hx₄)
      (-x₅) (W5.neg_mem hx₅)
      (by subst hx_eq; abel : (0 : P × P → ℝ) + 0 + x + -x₄ + -x₅ = 0)).2.2.1
  have hdisj_2_345 : Disjoint W2 U345 := by
    rw [Submodule.disjoint_def]; intro x hx2 hx345; rw [Submodule.mem_sup] at hx345
    rcases hx345 with ⟨x₃, hx₃, y, hy, hx_eq1⟩; rw [Submodule.mem_sup] at hy
    rcases hy with ⟨x₄, hx₄, x₅, hx₅, hx_eq2⟩
    exact (hunique 0 W1.zero_mem x hx2 (-x₃) (W3.neg_mem hx₃) (-x₄) (W4.neg_mem hx₄)
      (-x₅) (W5.neg_mem hx₅)
      (by subst hx_eq2 hx_eq1; abel : (0 : P × P → ℝ) + x + -x₃ + -x₄ + -x₅ = 0)).2.1
  have hcompl_1_2345 : IsCompl W1 U2345 := ⟨by
    rw [Submodule.disjoint_def]; intro x hx1 hx2345; rw [Submodule.mem_sup] at hx2345
    rcases hx2345 with ⟨x₂, hx₂, y1, hy1, hx_eq1⟩; rw [Submodule.mem_sup] at hy1
    rcases hy1 with ⟨x₃, hx₃, y2, hy2, hx_eq2⟩; rw [Submodule.mem_sup] at hy2
    rcases hy2 with ⟨x₄, hx₄, x₅, hx₅, hx_eq3⟩
    exact (hunique x hx1 (-x₂) (W2.neg_mem hx₂) (-x₃) (W3.neg_mem hx₃) (-x₄) (W4.neg_mem hx₄)
      (-x₅) (W5.neg_mem hx₅)
      (by subst hx_eq3 hx_eq2 hx_eq1; abel : x + -x₂ + -x₃ + -x₄ + -x₅ = 0)).1, by
    rw [codisjoint_iff, eq_top_iff]; intro x _
    obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, x₄, hx₄, x₅, hx₅, rfl⟩ := hdecomp x
    rw [show x₁ + x₂ + x₃ + x₄ + x₅ = x₁ + (x₂ + (x₃ + (x₄ + x₅))) by abel]
    exact Submodule.add_mem_sup hx₁
      (Submodule.add_mem_sup hx₂ (Submodule.add_mem_sup hx₃ (Submodule.add_mem_sup hx₄ hx₅)))⟩
  have hdimZ : Module.finrank ℝ Z = n + 1 := by
    have hc : IsCompl (SimpleGraph.constSubspace P) Z := ⟨by
      rw [Submodule.disjoint_def]; intro y hyC hyZ; ext p
      have hyC' := (SimpleGraph.mem_constSubspace_iff P y).mp hyC
      have hs : ∑ q : P, y q = m * y p := by
        have hc' : ∑ q : P, y q = ∑ _q : P, y p := Finset.sum_congr rfl fun q _ ↦ hyC' q p
        rw [hc', Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
      have hz' : ∑ q : P, y q = 0 := (SimpleGraph.mem_totalZeroSumSubspace_iff P y).mp hyZ
      exact (mul_eq_zero.mp (by rw [← hs, hz'])).resolve_left hm_ne, by
      rw [codisjoint_iff, eq_top_iff]; intro x _
      let y : P → ℝ := fun _ ↦ (∑ q : P, x q) / m
      have hz : x - y ∈ Z := by
        rw [SimpleGraph.mem_totalZeroSumSubspace_iff]
        simp only [y, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          hm, nsmul_eq_mul, m]; push_cast
        rw [mul_div_cancel₀ _ (show ((n : ℝ) + 2) ≠ 0 by positivity), sub_self]
      rw [show x = y + (x - y) by simp]
      exact Submodule.add_mem_sup ((SimpleGraph.mem_constSubspace_iff P y).mpr fun _ _ ↦ rfl) hz⟩
    let eC : ℝ ≃ₗ[ℝ] SimpleGraph.constSubspace P :=
      { toFun := fun c ↦ ⟨fun _ ↦ c, (SimpleGraph.mem_constSubspace_iff P _).mpr fun _ _ ↦ rfl⟩
        invFun := fun y ↦ y.1 (Classical.arbitrary P)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun y ↦ Subtype.ext <| funext fun q ↦
          (SimpleGraph.mem_constSubspace_iff P y.1).mp y.2 (Classical.arbitrary P) q }
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (SimpleGraph.constSubspace P) Z
    rw [hc.codisjoint.eq_top, hc.disjoint.eq_bot, finrank_top, finrank_bot, Module.finrank_pi,
      hm, ← eC.finrank_eq, Module.finrank_self] at hsum
    omega
  let eW1 : (ℝ × ℝ) ≃ₗ[ℝ] W1 :=
    { toFun := fun p ↦ ⟨p.1 • e0 + p.2 • d0, Submodule.mem_span_pair.mpr ⟨p.1, p.2, rfl⟩⟩
      invFun := fun x ↦ (x.1 (Classical.arbitrary P, Classical.arbitrary P) -
          (x.1 (Classical.arbitrary P, Classical.arbitrary P) -
            (∑ q : P, x.1 (Classical.arbitrary P, q)) / m) * m / (m - 1),
        (x.1 (Classical.arbitrary P, Classical.arbitrary P) -
          (∑ q : P, x.1 (Classical.arbitrary P, q)) / m) * m / (m - 1))
      map_add' := fun _ _ ↦ Subtype.ext (by ext ⟨p, q⟩; simp; ring)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext ⟨p, q⟩; simp; ring)
      left_inv := fun ⟨a, b⟩ ↦ by
        have hs : (∑ q : P, (a • e0 + b • d0) (Classical.arbitrary P, q)) = a * m + b := by
          simp only [e0, d0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, mul_ite, mul_one, mul_zero, m]
          have hd : (∑ q : P, if Classical.arbitrary P = q then b else 0) = b := by simp
          rw [hd]; push_cast; ring
        ext <;> dsimp only <;> rw [hs] <;>
          simp only [e0, d0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, mul_one] <;>
          (field_simp [hm_ne, hm1_ne]; ring)
      right_inv := fun ⟨x, hx⟩ ↦ by
        rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨a, b, rfl⟩; apply Subtype.ext
        have hs : (∑ q : P, (a • e0 + b • d0) (Classical.arbitrary P, q)) = a * m + b := by
          simp only [e0, d0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, mul_ite, mul_one, mul_zero, m]
          have hd : (∑ q : P, if Classical.arbitrary P = q then b else 0) = b := by simp
          rw [hd]; push_cast; ring
        ext ⟨p, q⟩; dsimp only; rw [hs]
        simp only [e0, d0, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, mul_one]
        split_ifs <;> (field_simp [hm_ne, hm1_ne]; ring) }
  have hW1_cp :
      (M.mulVecLin.restrict (p := W1) hW1_inv).charpoly =
        Polynomial.X ^ 2 - Polynomial.C ((2 * n + 1 : ℕ) : ℝ) * Polynomial.X -
          Polynomial.C ((4 * (n + 1) : ℕ) : ℝ) := by
    let g1 : Module.End ℝ (ℝ × ℝ) :=
      { toFun := fun p ↦ (((2 * n + 3 : ℕ) : ℝ) * p.1 + 2 * p.2, -p.1 - 2 * p.2)
        map_add' := fun _ _ ↦ Prod.ext (by dsimp; ring) (by dsimp; ring)
        map_smul' := fun _ _ ↦ Prod.ext (by simp; ring) (by simp; ring) }
    have hconj1 : eW1.conj g1 = M.mulVecLin.restrict (p := W1) hW1_inv := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      obtain ⟨⟨a, b⟩, rfl⟩ := eW1.surjective x
      change (eW1 (g1 (eW1.symm (eW1 (a, b))))).1 = M *ᵥ (eW1 (a, b)).1
      rw [eW1.symm_apply_apply]
      simp only [eW1, g1, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_add,
        Matrix.mulVec_smul, hMe0, hMd0]
      ext ⟨p, q⟩; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hg1 := charpoly_twoByTwoBlock g1 ((2 * n + 3 : ℕ) : ℝ) 2 (-1) (-2)
      (fun a b ↦ Prod.ext rfl (by dsimp [g1]; ring))
    rw [← hconj1, LinearMap.charpoly_eq_of_conj, hg1]
    have hC1 : ((2 * n + 3 : ℕ) : ℝ) + -2 = ((2 * n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hC2 : ((2 * n + 3 : ℕ) : ℝ) * -2 - 2 * -1 = -((4 * (n + 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hC1, hC2, map_neg, ← sub_eq_add_neg, Module.finrank_self, pow_one]
  let eW2 : Z ≃ₗ[ℝ] W2 :=
    { toFun := fun z ↦ ⟨uAlt z, ⟨z, rfl⟩⟩
      invFun := fun x ↦
        ⟨fun p ↦ -(∑ q : P, x.1 (p, q)) / m, by
          rcases x with ⟨_, ⟨z, rfl⟩⟩; rw [SimpleGraph.mem_totalZeroSumSubspace_iff]
          simp only [uAlt, Finset.sum_sub_distrib, hz_sum z, Finset.sum_const, Finset.card_univ, hm,
            nsmul_eq_mul, zero_sub, neg_neg, m]; push_cast
          simp_rw [mul_div_cancel_left₀ _ (show ((n : ℝ) + 2) ≠ 0 by positivity)]
          exact hz_sum z⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext ⟨p, q⟩; simp [uAlt]; ring)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext ⟨p, q⟩; simp [uAlt]; ring)
      left_inv := fun z ↦ by
        ext p; dsimp only
        have hs : ∑ q : P, uAlt z (p, q) = -m * z.1 p := by
          simp only [uAlt, Finset.sum_sub_distrib, hz_sum z, Finset.sum_const, Finset.card_univ, hm,
            nsmul_eq_mul, zero_sub, m]; push_cast; ring
        rw [hs]; field_simp [hm_ne]
      right_inv := fun ⟨_, ⟨z, rfl⟩⟩ ↦ by
        apply Subtype.ext; ext ⟨p, q⟩; dsimp only
        have hs (a : P) : ∑ b : P, uAlt z (a, b) = -m * z.1 a := by
          simp only [uAlt, Finset.sum_sub_distrib, hz_sum z, Finset.sum_const, Finset.card_univ, hm,
            nsmul_eq_mul, zero_sub, m]; push_cast; ring
        simp only [uAlt]; rw [hs p, hs q]; field_simp [hm_ne] }
  have hW2_cp :
      (M.mulVecLin.restrict (p := W2) hW2_inv).charpoly =
        (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
    have hconj : eW2.conj ((-((n + 1 : ℕ) : ℝ)) • (1 : Module.End ℝ Z)) =
        M.mulVecLin.restrict (p := W2) hW2_inv := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      obtain ⟨z, rfl⟩ := eW2.surjective x
      change (eW2 (((-((n + 1 : ℕ) : ℝ)) • (1 : Module.End ℝ Z)) (eW2.symm (eW2 z)))).1 =
        M *ᵥ (eW2 z).1
      rw [eW2.symm_apply_apply]
      change uAlt (-((n + 1 : ℕ) : ℝ) • z) = M *ᵥ uAlt z
      rw [hMuAlt]
      ext ⟨p, q⟩
      simp only [uAlt, Pi.smul_apply, SetLike.val_smul, smul_eq_mul]
      ring
    rw [← hconj, LinearMap.charpoly_eq_of_conj, LinearMap.charpoly_smul_one, hdimZ, map_neg,
      sub_neg_eq_add]
  let eW3 : (Z × Z) ≃ₗ[ℝ] W3 :=
    { toFun := fun p ↦ ⟨uSym p.1 + dZ p.2, ⟨p.1, p.2, rfl⟩⟩
      invFun := fun x ↦
        (⟨fun p ↦ ((∑ q : P, x.1 (p, q)) - x.1 (p, p)) / (m - 2), by
            rcases x with ⟨_, ⟨z₁, z₂, rfl⟩⟩
            have hsum (p : P) : (∑ q : P, (uSym z₁ + dZ z₂) (p, q)) -
                (uSym z₁ + dZ z₂) (p, p) = (m - 2) * z₁.1 p := by
              simp only [uSym, dZ, Pi.add_apply, Finset.sum_add_distrib, hz_sum z₁,
                Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, add_zero, ↓reduceIte, m]
              have hd : (∑ q : P, if p = q then z₂.1 p else 0) = z₂.1 p := by simp
              rw [hd]; push_cast; ring
            rw [SimpleGraph.mem_totalZeroSumSubspace_iff]
            simp_rw [hsum, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hz_sum z₁, mul_zero,
              zero_mul]⟩,
         ⟨fun p ↦ (m * x.1 (p, p) - 2 * ∑ q : P, x.1 (p, q)) / (m - 2), by
            rcases x with ⟨_, ⟨z₁, z₂, rfl⟩⟩
            have hsum (p : P) : m * (uSym z₁ + dZ z₂) (p, p) -
                2 * ∑ q : P, (uSym z₁ + dZ z₂) (p, q) = (m - 2) * z₂.1 p := by
              simp only [uSym, dZ, Pi.add_apply, Finset.sum_add_distrib, hz_sum z₁,
                Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul, add_zero, ↓reduceIte, m]
              have hd : (∑ q : P, if p = q then z₂.1 p else 0) = z₂.1 p := by simp
              rw [hd]; push_cast; ring
            rw [SimpleGraph.mem_totalZeroSumSubspace_iff]
            simp_rw [hsum, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hz_sum z₂, mul_zero,
              zero_mul]⟩)
      map_add' := fun _ _ ↦ Subtype.ext (by ext ⟨p, q⟩; simp [uSym, dZ]; split_ifs <;> ring)
      map_smul' := fun _ _ ↦ Subtype.ext (by ext ⟨p, q⟩; simp [uSym, dZ]; split_ifs <;> ring)
      left_inv := fun ⟨z₁, z₂⟩ ↦ by
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        ext p <;> dsimp only <;>
        (simp only [uSym, dZ, Pi.add_apply, Finset.sum_add_distrib, hz_sum z₁, Finset.sum_const,
          Finset.card_univ, hm, nsmul_eq_mul, add_zero, ↓reduceIte, m];
         have hd : (∑ q : P, if p = q then z₂.1 p else 0) = z₂.1 p := by simp;
         rw [hd]; push_cast; field_simp [hn_ne]; ring)
      right_inv := fun ⟨_, ⟨z₁, z₂, rfl⟩⟩ ↦ by
        apply Subtype.ext; ext ⟨p, q⟩; dsimp only
        have hs (a : P) : ∑ b : P, (uSym z₁ + dZ z₂) (a, b) = m * z₁.1 a + z₂.1 a := by
          simp only [uSym, dZ, Pi.add_apply, Finset.sum_add_distrib, hz_sum z₁, Finset.sum_const,
            Finset.card_univ, hm, nsmul_eq_mul, add_zero, m]
          have hd : (∑ b : P, if a = b then z₂.1 a else 0) = z₂.1 a := by simp
          rw [hd]
        simp only [uSym, dZ, Pi.add_apply] at hs
        simp only [uSym, dZ, Pi.add_apply, ↓reduceIte]; rw [hs p, hs q]
        split_ifs <;> (field_simp [hm2_ne]; ring) }
  have hW3_cp :
      (M.mulVecLin.restrict (p := W3) hW3_inv).charpoly =
        (Polynomial.X ^ 2 - Polynomial.C ((n - 1 : ℕ) : ℝ) * Polynomial.X -
          Polynomial.C ((2 * n : ℕ) : ℝ)) ^ (n + 1) := by
    let g3 : Module.End ℝ (Z × Z) :=
      { toFun := fun p ↦ (((n + 1 : ℕ) : ℝ) • p.1 + (1 : ℝ) • p.2, (-2 : ℝ) • p.1 + (-2 : ℝ) • p.2)
        map_add' := fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ↦ Prod.ext
          (by simp only [Prod.mk_add_mk, smul_add]; abel)
          (by simp only [Prod.mk_add_mk, smul_add]; abel)
        map_smul' := fun r ⟨a₁, a₂⟩ ↦ Prod.ext
          (by simp only [RingHom.id_apply, Prod.smul_mk, smul_add, smul_comm r])
          (by simp only [RingHom.id_apply, Prod.smul_mk, smul_add, smul_comm r]) }
    have hconj3 : eW3.conj g3 = M.mulVecLin.restrict (p := W3) hW3_inv := by
      apply LinearMap.ext; intro x; apply Subtype.ext
      obtain ⟨⟨z₁, z₂⟩, rfl⟩ := eW3.surjective x
      change (eW3 (g3 (eW3.symm (eW3 (z₁, z₂))))).1 = M *ᵥ (eW3 (z₁, z₂)).1
      rw [eW3.symm_apply_apply]
      simp only [eW3, g3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_add,
        hMuSym, hMdZ]
      ext ⟨p, q⟩; simp [uSym, dZ]; split_ifs <;> ring
    have hg3 := charpoly_twoByTwoBlock g3 ((n + 1 : ℕ) : ℝ) 1 (-2) (-2)
      (fun z₁ z₂ ↦ Prod.ext rfl rfl)
    rw [← hconj3, LinearMap.charpoly_eq_of_conj, hg3, hdimZ]
    have hC1 : ((n + 1 : ℕ) : ℝ) + -2 = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn1]; push_cast; ring
    have hC2 : ((n + 1 : ℕ) : ℝ) * -2 - 1 * -2 = -((2 * n : ℕ) : ℝ) := by
      push_cast; ring
    rw [hC1, hC2, map_neg, ← sub_eq_add_neg]
  let d4 := Module.finrank ℝ W4
  let d5 := Module.finrank ℝ W5
  have hW4_res : M.mulVecLin.restrict (p := W4) hW4_inv = (1 : ℝ) • (1 : Module.End ℝ W4) := by
    ext ⟨x, hx⟩ a
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, hMW4 x hx, one_apply_eq_self,
      one_smul]
  have hW5_res : M.mulVecLin.restrict (p := W5) hW5_inv = (-1 : ℝ) • (1 : Module.End ℝ W5) := by
    ext ⟨x, hx⟩ a
    simp only [LinearMap.restrict_apply, Matrix.mulVecLin_apply, hMW5 x hx, LinearMap.smul_apply,
      one_apply_eq_self, SetLike.val_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  have hM_cp_raw :
      M.charpoly =
        (Polynomial.X ^ 2 - Polynomial.C ((2 * n + 1 : ℕ) : ℝ) * Polynomial.X -
          Polynomial.C ((4 * (n + 1) : ℕ) : ℝ)) *
        (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℝ)) ^ (n + 1) *
        (Polynomial.X ^ 2 - Polynomial.C ((n - 1 : ℕ) : ℝ) * Polynomial.X -
          Polynomial.C ((2 * n : ℕ) : ℝ)) ^ (n + 1) *
        (Polynomial.X + Polynomial.C (-1 : ℝ)) ^ d4 *
        (Polynomial.X + Polynomial.C (1 : ℝ)) ^ d5 := by
    have h45 := charpoly_restrict_sup_of_disjoint M.mulVecLin hdisj_45 hW4_inv hW5_inv
    have h345 := charpoly_restrict_sup_of_disjoint M.mulVecLin hdisj_3_45 hW3_inv hU45_inv
    have h2345 := charpoly_restrict_sup_of_disjoint M.mulVecLin hdisj_2_345 hW2_inv hU345_inv
    have h12345 :=
      LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin hcompl_1_2345 hW1_inv hU2345_inv
    rw [← Matrix.charpoly_mulVecLin M, h12345, h2345, h345, h45,
      hW1_cp, hW2_cp, hW3_cp, hW4_res, hW5_res,
      LinearMap.charpoly_smul_one, LinearMap.charpoly_smul_one]
    change _ * (_ * (_ * ((Polynomial.X - Polynomial.C 1) ^ d4 *
      (Polynomial.X - Polynomial.C (-1)) ^ d5))) = _
    rw [show (Polynomial.X - Polynomial.C (1 : ℝ)) = Polynomial.X + Polynomial.C (-1 : ℝ) by
      rw [map_neg, sub_eq_add_neg]]
    rw [show (Polynomial.X - Polynomial.C (-1 : ℝ)) = Polynomial.X + Polynomial.C (1 : ℝ) by
      rw [map_neg, sub_neg_eq_add]]
    ring
  have hM_deg : M.charpoly.natDegree = (n + 2) ^ 2 := by
    rw [Matrix.charpoly_natDegree_eq_dim, card_projLineVerts]
  have hM_nc : M.charpoly.nextCoeff = 0 := by
    have h := Matrix.trace_eq_neg_charpoly_nextCoeff M
    rw [SimpleGraph.trace_adjMatrix] at h
    linarith
  exact charpoly_deduce_d4_d5 n d4 d5 hn1 M.charpoly hM_deg hM_nc hM_cp_raw

end MainPropositionBounds

end

end Papers.arxiv_2312_09934
