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

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Papers.arxiv_2312_09934.Defs
public import Papers.arxiv_2312_09934.SubspaceCharpoly

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Adjacency Spectra of `A(H)` and Example `M_2(ℤ_2)` (`arXiv:2312.09934`)

Formalizes the reduced graph matrix `A(H)` spectrum and Example 2.13 (`R = M_2(ℤ_2)`) from
Section 2 of Masalkar–Khairnar–Lande–Kadam,
*"On spectrum of the zero-divisor graph of matrix ring"* (`arXiv:2312.09934v1`, lines 438–501):
- The characteristic polynomial and real eigenvalue multiset of the paper's reduced matrix
  `A(H) = (projLineGraph F).adjMatrix ℝ + diagNilp F` (`fullReducedAdjMatrix F`) over every
  finite field `F` (`n ≥ 1`), as well as graph-isomorphism transport via `SimpleGraph.Iso`.
- The concrete `9 × 9` matrix `exampleMatZMod2` of Example 2.13 (`R = M_2(ℤ_2)`), its factored
  characteristic polynomial `(X - 1) * (X ^ 2 - 3 * X - 8) * (X + 2) ^ 2 * (X ^ 2 - 2) ^ 2`, its
  explicit vertex correspondence `exampleMatZMod2Equiv` (`reindex_exampleMatZMod2`), the resulting
  characteristic polynomial `charpoly_adjMatrix_projLineGraph_zmod_two`, and comparison with
  `((projLineGraph (ZMod 2)).adjMatrix ℝ + diagNilp (ZMod 2)).charpoly`.

## Main declarations

- **Full reduced graph matrix `A(H)` spectrum (`1 ≤ fieldOrderPred F`)**:
  `fullReducedAdjMatrix`, `fullReducedAdjMatrix_def`, `fullReducedAdjMatrix_apply`,
  `isSymm_fullReducedAdjMatrix`, `isHermitian_fullReducedAdjMatrix`,
  `charpoly_adjMatrix_add_diagNilp`, `roots_charpoly_adjMatrix_add_diagNilp`,
  `charpoly_reindex_add_diagNilp_of_iso`.
- **Example `M_2(ℤ_2)`**:
  `exampleMatZMod2IntRow`, `exampleMatZMod2`, `exampleMatZMod2_apply`,
  `isSymm_exampleMatZMod2`, `isHermitian_exampleMatZMod2`, `charpoly_exampleMatZMod2`,
  `exampleMatZMod2Equiv`, `reindex_exampleMatZMod2`, `charpoly_adjMatrix_projLineGraph_zmod_two`,
  `charpoly_adjMatrix_add_diagNilp_zmod_two`.

## Source correspondence

Corresponds to `Spectra_paper_cco.tex` (lines 438–501):
- Lines 438–481 (`A(H)` spectrum lemma): `fullReducedAdjMatrix`,
  `charpoly_adjMatrix_add_diagNilp`, `roots_charpoly_adjMatrix_add_diagNilp`,
  `charpoly_reindex_add_diagNilp_of_iso`.
- Lines 483–501 (Example `R = M_2(ℤ_2)`): `exampleMatZMod2`, `charpoly_exampleMatZMod2`,
  `exampleMatZMod2Equiv`, `reindex_exampleMatZMod2`, `charpoly_adjMatrix_projLineGraph_zmod_two`,
  `charpoly_adjMatrix_add_diagNilp_zmod_two`.
-/

namespace Papers.arxiv_2312_09934

public section

open scoped Polynomial Matrix

section FullReducedGraphSpectrum

/-- The paper's reduced matrix `A(H) = (projLineGraph F).adjMatrix ℝ + diagNilp F` on
`ℙ¹(F) × ℙ¹(F)`, carrying `1` on the `n + 2` nilpotent classes `(p, p)` (`diagNilp F`) and `0` on
the `(n + 2)(n + 1)` idempotent classes `(p, q)` (`p ≠ q`). -/
@[expose] noncomputable def fullReducedAdjMatrix (F : Type*) [DecidableEq F] :
    Matrix (Option F × Option F) (Option F × Option F) ℝ :=
  (projLineGraph F).adjMatrix ℝ + diagNilp F

/-- Definitional unfolding of `fullReducedAdjMatrix`. -/
theorem fullReducedAdjMatrix_def (F : Type*) [DecidableEq F] :
    fullReducedAdjMatrix F = (projLineGraph F).adjMatrix ℝ + diagNilp F := rfl

/-- Entrywise characterization of `fullReducedAdjMatrix F`: `A(H) (p₁, q₁) (p₂, q₂)` equals `1` if
`p₁ = q₂ ∨ q₁ = p₂` and `0` otherwise. -/
@[simp, grind =]
theorem fullReducedAdjMatrix_apply (F : Type*) [DecidableEq F] (x y : Option F × Option F) :
    fullReducedAdjMatrix F x y = if x.1 = y.2 ∨ x.2 = y.1 then 1 else 0 := by
  simp only [fullReducedAdjMatrix_def, Matrix.add_apply, SimpleGraph.adjMatrix_apply,
    projLineGraph_adj, diagNilp_apply]
  by_cases hxy : x = y
  · subst hxy; simp [eq_comm]
  · simp [hxy]

/-- `fullReducedAdjMatrix F` is symmetric. -/
theorem isSymm_fullReducedAdjMatrix (F : Type*) [DecidableEq F] :
    (fullReducedAdjMatrix F).IsSymm := by
  ext x y; simp only [Matrix.transpose_apply, fullReducedAdjMatrix_apply]
  by_cases h : x.1 = y.2 ∨ x.2 = y.1
  · have h' : y.1 = x.2 ∨ y.2 = x.1 := (h.imp Eq.symm Eq.symm).symm; simp [h, h']
  · have h' : ¬ (y.1 = x.2 ∨ y.2 = x.1) := fun h' ↦ h (h'.imp Eq.symm Eq.symm).symm; simp [h, h']

/-- `fullReducedAdjMatrix F` is Hermitian. -/
theorem isHermitian_fullReducedAdjMatrix (F : Type*) [DecidableEq F] :
    (fullReducedAdjMatrix F).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_fullReducedAdjMatrix F)

private lemma fullReducedAdjMatrix_mulVec_apply {F : Type*} [Fintype F] [DecidableEq F]
    (X : Option F × Option F → ℝ) (p q : Option F) :
    (fullReducedAdjMatrix F *ᵥ X) (p, q) =
      (∑ w : Option F, X (q, w)) + (∑ w : Option F, X (w, p)) - X (q, p) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow_q : ∑ w : Option F, fullReducedAdjMatrix F (p, q) (q, w) * X (q, w) =
      ∑ w : Option F, X (q, w) :=
    Finset.sum_congr rfl fun w _ ↦ by simp [fullReducedAdjMatrix_apply]
  have hcol_p : ∑ w : Option F, fullReducedAdjMatrix F (p, q) (w, p) * X (w, p) =
      ∑ w : Option F, X (w, p) :=
    Finset.sum_congr rfl fun w _ ↦ by simp [fullReducedAdjMatrix_apply]
  have hother : ∀ a ∈ Finset.univ.erase q,
      ∑ b : Option F, fullReducedAdjMatrix F (p, q) (a, b) * X (a, b) = X (a, p) := by
    intro a ha; have haq : a ≠ q := (Finset.mem_erase.mp ha).1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hbp : fullReducedAdjMatrix F (p, q) (a, p) * X (a, p) = X (a, p) := by
      simp [fullReducedAdjMatrix_apply]
    have hrest :
        ∑ b ∈ Finset.univ.erase p, fullReducedAdjMatrix F (p, q) (a, b) * X (a, b) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by
        have hbp' : b ≠ p := (Finset.mem_erase.mp hb).1
        simp [fullReducedAdjMatrix_apply, hbp'.symm, haq.symm]
    rw [hbp, hrest, add_zero]
  nth_rw 1 [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  rw [hrow_q, Finset.sum_congr rfl hother]
  have hcol_split : X (q, p) + ∑ a ∈ Finset.univ.erase q, X (a, p) = ∑ a : Option F, X (a, p) :=
    Finset.add_sum_erase Finset.univ (fun a ↦ X (a, p)) (Finset.mem_univ q)
  linarith

/-- **Spectrum of `A(H)` (`Spectra_paper_cco.tex`, lines 438–481)**: for every finite field `F`
(`n = fieldOrderPred F ≥ 1`), the characteristic polynomial of
`A(H) = (projLineGraph F).adjMatrix ℝ + diagNilp F` factors as
`(X - (2n + 3)) * (X - (n + 1))^(n + 1) * (X + (n + 1))^(n + 1) * (X - 1)^(n(n + 1)/2) *`
`(X + 1)^((n + 1)(n + 2)/2)`. -/
theorem charpoly_adjMatrix_add_diagNilp (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ((projLineGraph F).adjMatrix ℝ + diagNilp F).charpoly =
      (Polynomial.X - Polynomial.C (2 * (fieldOrderPred F : ℝ) + 3)) *
        (Polynomial.X - Polynomial.C ((fieldOrderPred F : ℝ) + 1)) ^ (fieldOrderPred F + 1) *
        (Polynomial.X + Polynomial.C ((fieldOrderPred F : ℝ) + 1)) ^ (fieldOrderPred F + 1) *
        (Polynomial.X - 1) ^ (fieldOrderPred F * (fieldOrderPred F + 1) / 2) *
        (Polynomial.X + 1) ^ ((fieldOrderPred F + 1) * (fieldOrderPred F + 2) / 2) := by
  let ι := Option F
  let n := fieldOrderPred F
  let m := Fintype.card ι
  have hn1 : 1 ≤ n := one_le_fieldOrderPred F
  have hm_eq : m = n + 2 := by
    simp only [m, ι, Fintype.card_option, n, ← fieldOrderPred_add_one F]
  have hm_real : (m : ℝ) = (n : ℝ) + 2 := by exact_mod_cast hm_eq
  let V := ι × ι → ℝ
  -- 1. All-ones eigenspace (eigenvalue `2m - 1 = 2n + 3`, dim 1)
  let W0 : Submodule ℝ V := Submodule.span ℝ {(1 : V)}
  have hW0_fin : Module.finrank ℝ W0 = 1 := finrank_span_one_pi (ι × ι)
  have hW0_eig : ∀ X ∈ W0, (fullReducedAdjMatrix F).mulVecLin X = (2 * (n : ℝ) + 3) • X := by
    intro X hX; rw [Submodule.mem_span_singleton] at hX; obtain ⟨c, rfl⟩ := hX
    rw [map_smul, smul_comm]; congr 1; funext ⟨p, q⟩
    simp only [Matrix.mulVecLin_apply]
    rw [fullReducedAdjMatrix_mulVec_apply (1 : V) p q]
    change (∑ _ : ι, (1 : ℝ)) + (∑ _ : ι, (1 : ℝ)) - 1 = (2 * (n : ℝ) + 3) * 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; rw [hm_real]; ring
  -- 2. Symmetric zero-sum-vector lift `f(p) + f(q)` (eigenvalue `m - 1 = n + 1`, dim `n + 1`)
  let plusLin := symVecLift ι
  have hplus_inj : Function.Injective plusLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f h0; rw [LinearMap.mem_ker] at h0; apply Subtype.ext; funext p
    have hdiag : f.1 p + f.1 p = 0 := congrFun h0 (p, p); change f.1 p = 0; linarith
  let W1 : Submodule ℝ V := LinearMap.range plusLin
  have hW1_fin : Module.finrank ℝ W1 = n + 1 := by
    rw [(LinearEquiv.ofInjective plusLin hplus_inj).symm.finrank_eq]
    have hz := finrank_zeroSumVecSubspace ι; omega
  have hW1_eig : ∀ X ∈ W1, (fullReducedAdjMatrix F).mulVecLin X = ((n : ℝ) + 1) • X := by
    rintro _ ⟨⟨f, hf⟩, rfl⟩; funext ⟨p, q⟩
    simp only [Matrix.mulVecLin_apply, plusLin]
    rw [fullReducedAdjMatrix_mulVec_apply _ p q]
    have hsum_f : ∀ a : ι, (∑ w : ι, (f a + f w)) = (m : ℝ) * f a := fun a ↦ by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (m : ℝ) * f a + ∑ w : ι, f w = (m : ℝ) * f a; rw [hf, add_zero]
    have hcol : (∑ w : ι, (f w + f p)) = (m : ℝ) * f p := by simpa [add_comm] using hsum_f p
    change (∑ w : ι, (f q + f w)) + (∑ w : ι, (f w + f p)) - (f q + f p) =
      ((n : ℝ) + 1) * (f p + f q)
    rw [hsum_f q, hcol, hm_real]; ring
  -- 3. Skew-symmetric zero-sum-vector lift `g(p) - g(q)` (eigenvalue `-(n + 1)`, dim `n + 1`)
  let minusLin := skewVecLift ι
  have hminus_inj : Function.Injective minusLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro g h0; rw [LinearMap.mem_ker] at h0; apply Subtype.ext; funext p
    have hconst : ∀ q : ι, g.1 q = g.1 p := fun q ↦ by
      have hdiff : g.1 q - g.1 p = 0 := congrFun h0 (q, p); linarith
    have hsum : ∑ q : ι, g.1 q = (m : ℝ) * g.1 p := by
      rw [Finset.sum_congr rfl fun q _ ↦ hconst q, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := by rw [hm_real]; linarith [Nat.cast_nonneg (α := ℝ) n]
    change g.1 p = 0; exact (mul_eq_zero.mp (by rw [← hsum, g.2])).resolve_left hm_ne
  let W2 : Submodule ℝ V := LinearMap.range minusLin
  have hW2_fin : Module.finrank ℝ W2 = n + 1 := by
    rw [(LinearEquiv.ofInjective minusLin hminus_inj).symm.finrank_eq]
    have hz := finrank_zeroSumVecSubspace ι; omega
  have hW2_eig : ∀ X ∈ W2, (fullReducedAdjMatrix F).mulVecLin X = (-((n : ℝ) + 1)) • X := by
    rintro _ ⟨⟨g, hg⟩, rfl⟩; funext ⟨p, q⟩
    simp only [Matrix.mulVecLin_apply, minusLin]
    rw [fullReducedAdjMatrix_mulVec_apply _ p q]
    have hsum_g : ∀ a : ι, (∑ w : ι, (g a - g w)) = (m : ℝ) * g a := fun a ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (m : ℝ) * g a - ∑ w : ι, g w = (m : ℝ) * g a; rw [hg, sub_zero]
    have hcol : (∑ w : ι, (g w - g p)) = -(m : ℝ) * g p := by
      have hneg : (∑ w : ι, (g w - g p)) = -(∑ w : ι, (g p - g w)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hneg, hsum_g p]; ring
    change (∑ w : ι, (g q - g w)) + (∑ w : ι, (g w - g p)) - (g q - g p) =
      (-((n : ℝ) + 1)) * (g p - g q)
    rw [hsum_g q, hcol, hm_real]; ring
  -- 4. Skew-symmetric zero-row-sum subspace (eigenvalue `1`, dim `n(n + 1)/2`)
  let W3 : Submodule ℝ V := skewZeroRowSumSubspace ι
  have hW3_fin : Module.finrank ℝ W3 = n * (n + 1) / 2 := by
    have hsk := finrank_skewZeroRowSumSubspace ι
    change 2 * Module.finrank ℝ W3 = (m - 1) * (m - 2) at hsk
    rw [hm_eq, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at hsk
    have : (n + 1) * n = n * (n + 1) := by ring
    omega
  have hW3_eig : ∀ X ∈ W3, (fullReducedAdjMatrix F).mulVecLin X = (1 : ℝ) • X := by
    intro X hX; funext ⟨p, q⟩
    simp only [Matrix.mulVecLin_apply]; rw [fullReducedAdjMatrix_mulVec_apply X p q]
    have hcol : (∑ w : ι, X (w, p)) = 0 := by
      have hneg : (∑ w : ι, X (w, p)) = -(∑ w : ι, X (p, w)) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        have := hX.1 w p; linarith
      rw [hneg, hX.2 p, neg_zero]
    change (∑ w : ι, X (q, w)) + (∑ w : ι, X (w, p)) - X (q, p) = 1 * X (p, q)
    rw [hX.2 q, hcol]; have hqp := hX.1 q p; linarith
  -- 5. Symmetric zero-row-sum subspace (eigenvalue `-1`, dim `(n + 1)(n + 2)/2`)
  let W4 : Submodule ℝ V := symZeroRowSumSubspace ι
  have hW4_fin : Module.finrank ℝ W4 = (n + 1) * (n + 2) / 2 := by
    have hsym := finrank_symZeroRowSumSubspace ι
    change 2 * Module.finrank ℝ W4 = m * (m - 1) at hsym
    rw [hm_eq, show n + 2 - 1 = n + 1 by omega] at hsym
    have : (n + 2) * (n + 1) = (n + 1) * (n + 2) := by ring
    omega
  have hW4_eig : ∀ X ∈ W4, (fullReducedAdjMatrix F).mulVecLin X = (-1 : ℝ) • X := by
    intro X hX; funext ⟨p, q⟩
    simp only [Matrix.mulVecLin_apply]; rw [fullReducedAdjMatrix_mulVec_apply X p q]
    have hcol : (∑ w : ι, X (w, p)) = 0 := by
      rw [Finset.sum_congr rfl fun w _ ↦ hX.1 w p, hX.2 p]
    change (∑ w : ι, X (q, w)) + (∑ w : ι, X (w, p)) - X (q, p) = (-1 : ℝ) * X (p, q)
    rw [hX.2 q, hcol, hX.1 q p]; ring
  -- 6. Pairwise distinctness of the 5 eigenvalues (`n ≥ 1`)
  let W : Fin 5 → Submodule ℝ V := fun i ↦ match i with
    | 0 => W0 | 1 => W1 | 2 => W2 | 3 => W3 | 4 => W4
  let μ : Fin 5 → ℝ := fun i ↦ match i with
    | 0 => 2 * (n : ℝ) + 3 | 1 => (n : ℝ) + 1 | 2 => -((n : ℝ) + 1) | 3 => 1 | 4 => -1
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hdisj : ∀ i : Fin 5, Disjoint (W i) (⨆ j : Fin 5, ⨆ (_ : j ≠ i), W j) :=
    disjoint_eigenspaces_of_ne (fullReducedAdjMatrix F).mulVecLin W μ
      (fun i ↦ by fin_cases i <;> assumption)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢ <;> linarith)
  have heven_succ : ∀ k : ℕ, 2 ∣ k * (k + 1) := fun k ↦ by
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [hr]; exact ⟨r * (r + r + 1), by ring⟩
    · rw [hr]; exact ⟨(2 * r + 1) * (r + 1), by ring⟩
  have hsum : ∑ i : Fin 5, Module.finrank ℝ (W i) = Module.finrank ℝ V := by
    rw [Fin.sum_univ_five]; dsimp only [W, V]; rw [Module.finrank_pi]
    rw [hW0_fin, hW1_fin, hW2_fin, hW3_fin, hW4_fin, Fintype.card_prod]
    have hd1 : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' (heven_succ n)
    have hd2 : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
      Nat.mul_div_cancel' (heven_succ (n + 1))
    change 1 + (n + 1) + (n + 1) + n * (n + 1) / 2 + (n + 1) * (n + 2) / 2 = m * m
    rw [hm_eq]
    have hsq : 2 * ((n + 2) * (n + 2)) =
        2 * (1 + (n + 1) + (n + 1)) + n * (n + 1) + (n + 1) * (n + 2) := by ring
    omega
  rw [← fullReducedAdjMatrix_def, ← Matrix.charpoly_mulVecLin,
    charpoly_eq_prod_of_disjoint_eigenspaces (fullReducedAdjMatrix F).mulVecLin W μ
      hdisj hsum (by intro i; fin_cases i <;> assumption),
    Fin.prod_univ_five]
  dsimp only [W, μ]; rw [hW0_fin, hW1_fin, hW2_fin, hW3_fin, hW4_fin]
  simp only [pow_one, map_neg, sub_neg_eq_add, map_one]; rfl

/-- **Eigenvalue multiset of `A(H)` (`Spectra_paper_cco.tex`, lines 438–481)**: for every finite
field `F` (`n = fieldOrderPred F ≥ 1`), the real eigenvalue multiset of
`A(H) = (projLineGraph F).adjMatrix ℝ + diagNilp F` is
`{(2n + 3)¹, (n + 1)^{n + 1}, (-(n + 1))^{n + 1}, 1^{n(n + 1)/2}, (-1)^{(n + 1)(n + 2)/2}}`. -/
theorem roots_charpoly_adjMatrix_add_diagNilp (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (((projLineGraph F).adjMatrix ℝ + diagNilp F).charpoly).roots =
      Multiset.replicate 1 (2 * (fieldOrderPred F : ℝ) + 3) +
        Multiset.replicate (fieldOrderPred F + 1) ((fieldOrderPred F : ℝ) + 1) +
        Multiset.replicate (fieldOrderPred F + 1) (-((fieldOrderPred F : ℝ) + 1)) +
        Multiset.replicate (fieldOrderPred F * (fieldOrderPred F + 1) / 2) 1 +
        Multiset.replicate ((fieldOrderPred F + 1) * (fieldOrderPred F + 2) / 2) (-1) := by
  rw [charpoly_adjMatrix_add_diagNilp F, show
    (Polynomial.X - Polynomial.C (2 * (fieldOrderPred F : ℝ) + 3)) *
      (Polynomial.X - Polynomial.C ((fieldOrderPred F : ℝ) + 1)) ^ (fieldOrderPred F + 1) *
      (Polynomial.X + Polynomial.C ((fieldOrderPred F : ℝ) + 1)) ^ (fieldOrderPred F + 1) *
      (Polynomial.X - (1 : ℝ[X])) ^ (fieldOrderPred F * (fieldOrderPred F + 1) / 2) *
      (Polynomial.X + (1 : ℝ[X])) ^ ((fieldOrderPred F + 1) * (fieldOrderPred F + 2) / 2) =
    (Polynomial.X - Polynomial.C (2 * (fieldOrderPred F : ℝ) + 3)) ^ 1 *
      (Polynomial.X - Polynomial.C ((fieldOrderPred F : ℝ) + 1)) ^ (fieldOrderPred F + 1) *
      (Polynomial.X - Polynomial.C (-((fieldOrderPred F : ℝ) + 1))) ^ (fieldOrderPred F + 1) *
      (Polynomial.X - Polynomial.C 1) ^ (fieldOrderPred F * (fieldOrderPred F + 1) / 2) *
      (Polynomial.X - Polynomial.C (-1)) ^ ((fieldOrderPred F + 1) * (fieldOrderPred F + 2) / 2)
    by simp [sub_eq_add_neg]]
  exact roots_five_factor_poly _ _ _ _ _ _ _ _ _ _

/-- Transport of the `A(H)` characteristic polynomial along any graph isomorphism
`e : G ≃g projLineGraph F`. -/
theorem charpoly_reindex_add_diagNilp_of_iso {V : Type*} [Fintype V] [DecidableEq V]
    {F : Type*} [Fintype F] [DecidableEq F]
    {G : SimpleGraph V} [DecidableRel G.Adj] (e : G ≃g projLineGraph F) :
    (G.adjMatrix ℝ + Matrix.reindex e.symm e.symm (diagNilp F)).charpoly =
      ((projLineGraph F).adjMatrix ℝ + diagNilp F).charpoly := by
  have hre : Matrix.reindex (e : V ≃ Option F × Option F) e
      (G.adjMatrix ℝ + Matrix.reindex (e.symm : Option F × Option F ≃ V) e.symm (diagNilp F)) =
      (projLineGraph F).adjMatrix ℝ + diagNilp F := by
    ext x y
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
    have hxy_l : ((e : V ≃ Option F × Option F).symm x) = e.symm x := rfl
    have hinv (z : Option F × Option F) :
        (e.symm : Option F × Option F ≃ V).symm ((e : V ≃ Option F × Option F).symm z) = z := by
      change e (e.symm z) = z; exact e.apply_symm_apply z
    congr 1
    · simp only [SimpleGraph.adjMatrix_apply]
      by_cases hadj : G.Adj ((e : V ≃ Option F × Option F).symm x)
          ((e : V ≃ Option F × Option F).symm y)
      · have hadj' : (projLineGraph F).Adj x y := by
          have h1 := e.map_rel_iff.mpr hadj
          simpa [hxy_l, e.apply_symm_apply] using h1
        simp only [hadj, ↓reduceIte, hadj']
      · have hadj' : ¬ (projLineGraph F).Adj x y := fun h ↦
          hadj (by
            have h1 := (e.map_rel_iff (a := e.symm x) (b := e.symm y)).mp
              (by simpa [e.apply_symm_apply] using h)
            exact h1)
        simp only [hadj, ↓reduceIte, hadj']
    · simp only [hinv, diagNilp_apply]
  rw [← hre, Matrix.charpoly_reindex]

end FullReducedGraphSpectrum

section ExampleZMod2

/-- Row `i` of the explicit `9 × 9` integer matrix for `R = M_2(ℤ_2)` in Example 2.13. -/
@[expose] def exampleMatZMod2IntRow : Fin 9 → Fin 9 → ℤ :=
  ![![0, 1, 1, 1, 0, 0, 1, 1, 0], ![1, 0, 1, 1, 0, 1, 0, 0, 1], ![1, 1, 0, 0, 0, 0, 1, 0, 1],
    ![1, 1, 0, 0, 0, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 1, 1, 1], ![0, 1, 0, 1, 1, 0, 0, 1, 1],
    ![1, 0, 1, 0, 1, 0, 0, 1, 1], ![1, 0, 0, 1, 1, 1, 1, 0, 0], ![0, 1, 1, 0, 1, 1, 1, 0, 0]]

private def exampleMatZMod2Int : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of exampleMatZMod2IntRow

/-- The explicit `9 × 9` matrix written for `R = M_2(ℤ_2)` in Example 2.13
(`Spectra_paper_cco.tex`, lines 492–497). -/
@[expose] def exampleMatZMod2 : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j ↦ (exampleMatZMod2IntRow i j : ℝ)

/-- Entrywise evaluation of `exampleMatZMod2`. -/
@[simp, grind =]
theorem exampleMatZMod2_apply (i j : Fin 9) :
    exampleMatZMod2 i j = (exampleMatZMod2IntRow i j : ℝ) := rfl

/-- `exampleMatZMod2` is symmetric. -/
theorem isSymm_exampleMatZMod2 : exampleMatZMod2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `exampleMatZMod2` is Hermitian. -/
theorem isHermitian_exampleMatZMod2 : exampleMatZMod2.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr isSymm_exampleMatZMod2

private def basisMatZMod2Int : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![![-1, -1, 1, 0, 0, 0, -1, 0, 2], ![1, 1, -1, 0, 0, 0, -1, 0, 2],
      ![0, 0, 0, -1, 0, -1, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1, 0, 1, 0], ![1, -1, 0, 0, 1, 0, 1, 0, 2],
      ![-1, 0, -1, 0, -1, 0, 0, 0, 2], ![-1, 1, 0, 0, 1, 0, 1, 0, 2],
      ![1, 0, 1, 0, -1, 0, 0, 0, 2]]

private def invBasisMatZMod2Int : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![![-2, 2, 0, 0, 0, 2, -2, -2, 2], ![-2, 2, 0, 0, 0, -4, -2, 4, 2],
      ![2, -2, 0, 0, 0, -2, -4, 2, 4], ![0, 0, -4, 8, -4, 0, 0, 0, 0],
      ![2, 2, 0, 0, 0, 2, -4, 2, -4], ![0, 0, -4, -4, 8, 0, 0, 0, 0],
      ![-4, -4, 0, 0, 0, 2, 2, 2, 2], ![0, 0, 4, 4, 4, 0, 0, 0, 0],
      ![1, 1, 0, 0, 0, 1, 1, 1, 1]]

private def blockNFMatZMod2Int : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, -2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 2, 0, 0],
      ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 8],
      ![0, 0, 0, 0, 0, 0, 0, 1, 3]]

private lemma mul_invBasis_basis_int :
    invBasisMatZMod2Int * basisMatZMod2Int = (12 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide

private lemma mul_basis_invBasis_int :
    basisMatZMod2Int * invBasisMatZMod2Int = (12 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) := by decide

private lemma conj_exampleMatZMod2Int :
    invBasisMatZMod2Int * exampleMatZMod2Int * basisMatZMod2Int =
      (12 : ℤ) • blockNFMatZMod2Int := by decide

private def splitBlock9 :
    (Fin 9 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) × ((Fin 2 → ℝ) × ((Fin 2 → ℝ) × (Fin 2 → ℝ))) where
  toFun v := (fun i ↦ v ⟨i.1, by omega⟩,
    (fun i ↦ v ⟨i.1 + 3, by omega⟩, (fun i ↦ v ⟨i.1 + 5, by omega⟩, fun i ↦ v ⟨i.1 + 7, by omega⟩)))
  invFun p k := if h1 : k.1 < 3 then p.1 ⟨k.1, h1⟩
    else if h2 : k.1 < 5 then p.2.1 ⟨k.1 - 3, by omega⟩
    else if h3 : k.1 < 7 then p.2.2.1 ⟨k.1 - 5, by omega⟩
    else p.2.2.2 ⟨k.1 - 7, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun ⟨k, hk⟩ ↦ by interval_cases k <;> rfl
  right_inv p := by rcases p with ⟨v0, v1, v2, v3⟩; ext i <;> fin_cases i <;> rfl

private lemma charpoly_blockNFMatZMod2 :
    (blockNFMatZMod2Int.map (Int.castRingHom ℝ)).charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X - 8) *
        (Polynomial.X + 2) ^ 2 * (Polynomial.X ^ 2 - 2) ^ 2 := by
  let B : Matrix (Fin 9) (Fin 9) ℝ := blockNFMatZMod2Int.map (Int.castRingHom ℝ)
  let B1 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -2, -2]
  let sub2 (k : ℕ) (hk : k + 1 < 9) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ B ⟨i.1 + k, by omega⟩ ⟨j.1 + k, by omega⟩
  let C1 := sub2 3 (by omega); let C2 := sub2 5 (by omega); let C3 := sub2 7 (by omega)
  have hsum9 : ∀ f : Fin 9 → ℝ,
      ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := fun f ↦ by
    simp [Fin.sum_univ_succ]; ring
  have hconj : splitBlock9.symm.conj
      (B1.mulVecLin.prodMap (C1.mulVecLin.prodMap (C2.mulVecLin.prodMap C3.mulVecLin))) =
      B.mulVecLin := by
    apply LinearMap.ext; intro v; ext k
    fin_cases k <;>
      simp [splitBlock9, B1, C1, C2, C3, sub2, B, blockNFMatZMod2Int,
        Matrix.mulVec, dotProduct, hsum9, Fin.sum_univ_two, Fin.sum_univ_three]
  have hB1 : B1.charpoly = (Polynomial.X - 1) * (Polynomial.X + 2) ^ 2 := by
    simp only [B1, Matrix.charpoly_diagonal, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      ← Polynomial.C_ofNat]
    norm_num; ring
  have hC : ∀ (k : ℕ) (hk : k + 1 < 9) (p : ℝ[X]),
      (sub2 k hk).charmatrix 0 0 * (sub2 k hk).charmatrix 1 1 -
        (sub2 k hk).charmatrix 0 1 * (sub2 k hk).charmatrix 1 0 = p →
      (sub2 k hk).charpoly = p := fun k hk p hp ↦ by
    rw [Matrix.charpoly, Matrix.det_fin_two]; exact hp
  have hC1 : C1.charpoly = Polynomial.X ^ 2 - 2 := hC 3 (by omega) _ (by
    simp [sub2, B, blockNFMatZMod2Int, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne, ← Polynomial.C_ofNat]; ring)
  have hC2 : C2.charpoly = Polynomial.X ^ 2 - 2 := hC 5 (by omega) _ (by
    simp [sub2, B, blockNFMatZMod2Int, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne, ← Polynomial.C_ofNat]; ring)
  have hC3 : C3.charpoly = Polynomial.X ^ 2 - 3 * Polynomial.X - 8 := hC 7 (by omega) _ (by
    simp [sub2, B, blockNFMatZMod2Int, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne, ← Polynomial.C_ofNat]; ring)
  change B.charpoly = _
  rw [← Matrix.charpoly_mulVecLin B, ← hconj, LinearMap.charpoly_eq_of_conj,
    LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap,
    Matrix.charpoly_mulVecLin B1, Matrix.charpoly_mulVecLin C1,
    Matrix.charpoly_mulVecLin C2, Matrix.charpoly_mulVecLin C3, hB1, hC1, hC2, hC3]
  ring

/-- **Characteristic polynomial of Example 2.13 (`R = M_2(ℤ_2)`, lines 498–500)**:
`exampleMatZMod2.charpoly = (X - 1) * (X ^ 2 - 3 * X - 8) * (X + 2) ^ 2 * (X ^ 2 - 2) ^ 2`. -/
theorem charpoly_exampleMatZMod2 :
    exampleMatZMod2.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X - 8) *
        (Polynomial.X + 2) ^ 2 * (Polynomial.X ^ 2 - 2) ^ 2 := by
  let P : Matrix (Fin 9) (Fin 9) ℝ := basisMatZMod2Int.map (Int.castRingHom ℝ)
  let Q : Matrix (Fin 9) (Fin 9) ℝ := ((12 : ℝ)⁻¹) • invBasisMatZMod2Int.map (Int.castRingHom ℝ)
  have hmap12 : ∀ M : Matrix (Fin 9) (Fin 9) ℤ,
      ((12 : ℤ) • M).map (Int.castRingHom ℝ) = (12 : ℝ) • M.map (Int.castRingHom ℝ) :=
    fun M ↦ by
      ext i j
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
      norm_num
  have hQP : Q * P = 1 := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) mul_invBasis_basis_int
    rw [Matrix.map_mul, hmap12] at h
    ext i j; simp only [Q, P, Matrix.smul_mul, h, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hPQ : P * Q = 1 := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) mul_basis_invBasis_int
    rw [Matrix.map_mul, hmap12] at h
    ext i j; simp only [Q, P, Matrix.mul_smul, h, Matrix.smul_apply, Matrix.map_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hQAP : Q * exampleMatZMod2 * P = blockNFMatZMod2Int.map (Int.castRingHom ℝ) := by
    have h := congrArg (Matrix.map · (Int.castRingHom ℝ)) conj_exampleMatZMod2Int
    rw [Matrix.map_mul, Matrix.map_mul, hmap12] at h
    change Q * (exampleMatZMod2Int.map (Int.castRingHom ℝ)) * P = _
    ext i j
    simp only [Q, P, Matrix.smul_mul, h, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    ring
  let e : (Fin 9 → ℝ) ≃ₗ[ℝ] (Fin 9 → ℝ) :=
    LinearEquiv.ofLinearMap P.mulVecLin Q.mulVecLin
      (by apply LinearMap.ext; intro x; simp [Matrix.mulVec_mulVec, hPQ])
      (by apply LinearMap.ext; intro x; simp [Matrix.mulVec_mulVec, hQP])
  have hconj : e.symm.conj exampleMatZMod2.mulVecLin =
      (blockNFMatZMod2Int.map (Int.castRingHom ℝ)).mulVecLin := by
    apply LinearMap.ext; intro x
    simp [e, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hQAP]
  rw [← Matrix.charpoly_mulVecLin exampleMatZMod2,
    ← LinearMap.charpoly_eq_of_conj e.symm exampleMatZMod2.mulVecLin, hconj,
    Matrix.charpoly_mulVecLin, charpoly_blockNFMatZMod2]

/-- **Specialization `n = 1` (`F = ZMod 2`) of the `A(H)` spectrum theorem**:
`((projLineGraph (ZMod 2)).adjMatrix ℝ + diagNilp (ZMod 2)).charpoly =`
`(X - 5) * (X - 2) ^ 2 * (X + 2) ^ 2 * (X - 1) * (X + 1) ^ 3`. -/
theorem charpoly_adjMatrix_add_diagNilp_zmod_two :
    ((projLineGraph (ZMod 2)).adjMatrix ℝ + diagNilp (ZMod 2)).charpoly =
      (Polynomial.X - 5) * (Polynomial.X - 2) ^ 2 * (Polynomial.X + 2) ^ 2 *
        (Polynomial.X - 1) * (Polynomial.X + 1) ^ 3 := by
  have hn : fieldOrderPred (ZMod 2) = 1 := by simp [fieldOrderPred_def]
  rw [charpoly_adjMatrix_add_diagNilp (ZMod 2), hn]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.cast_one, map_add, map_mul,
    map_ofNat, map_one]
  ring

/-- Vertex bijection `Fin 9 ≃ Option (ZMod 2) × Option (ZMod 2)` identifying the row/column
ordering of `exampleMatZMod2` (Example 2.13) with `ℙ¹(ZMod 2) × ℙ¹(ZMod 2)`. -/
def exampleMatZMod2Equiv : Fin 9 ≃ Option (ZMod 2) × Option (ZMod 2) where
  toFun
    | 0 => (some 1, some 0)
    | 1 => (some 0, some 1)
    | 2 => (some 1, some 1)
    | 3 => (some 0, some 0)
    | 4 => (none, none)
    | 5 => (none, some 0)
    | 6 => (none, some 1)
    | 7 => (some 0, none)
    | 8 => (some 1, none)
  invFun x :=
    if x = (some 1, some 0) then 0
    else if x = (some 0, some 1) then 1
    else if x = (some 1, some 1) then 2
    else if x = (some 0, some 0) then 3
    else if x = (none, none) then 4
    else if x = (none, some 0) then 5
    else if x = (none, some 1) then 6
    else if x = (some 0, none) then 7
    else 8
  left_inv i := by fin_cases i <;> decide
  right_inv x := by
    rcases x with ⟨a, b⟩
    rcases a with _ | a <;> rcases b with _ | b
    · decide
    · fin_cases b <;> decide
    · fin_cases a <;> decide
    · fin_cases a <;> fin_cases b <;> decide

/-- Reindexing `exampleMatZMod2` along `exampleMatZMod2Equiv` yields the loopless adjacency
matrix `(projLineGraph (ZMod 2)).adjMatrix ℝ`. -/
theorem reindex_exampleMatZMod2 :
    Matrix.reindex exampleMatZMod2Equiv exampleMatZMod2Equiv exampleMatZMod2 =
      (projLineGraph (ZMod 2)).adjMatrix ℝ := by
  have hAdj : ∀ i j : Fin 9,
      exampleMatZMod2IntRow i j =
        if exampleMatZMod2Equiv i ≠ exampleMatZMod2Equiv j ∧
            ((exampleMatZMod2Equiv i).1 = (exampleMatZMod2Equiv j).2 ∨
             (exampleMatZMod2Equiv i).2 = (exampleMatZMod2Equiv j).1)
        then 1 else 0 := by decide
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, exampleMatZMod2_apply,
    SimpleGraph.adjMatrix_apply, projLineGraph_adj]
  have h := hAdj (exampleMatZMod2Equiv.symm x) (exampleMatZMod2Equiv.symm y)
  rw [exampleMatZMod2Equiv.apply_symm_apply, exampleMatZMod2Equiv.apply_symm_apply] at h
  rw [h]
  split_ifs <;> norm_num

/-- **Adjacency characteristic polynomial of `projLineGraph (ZMod 2)` (Example 2.13)**:
transporting `charpoly_exampleMatZMod2` along `exampleMatZMod2Equiv` gives
`(X - 1) * (X ^ 2 - 3 * X - 8) * (X + 2) ^ 2 * (X ^ 2 - 2) ^ 2`. -/
theorem charpoly_adjMatrix_projLineGraph_zmod_two :
    ((projLineGraph (ZMod 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - 3 * Polynomial.X - 8) *
        (Polynomial.X + 2) ^ 2 * (Polynomial.X ^ 2 - 2) ^ 2 := by
  rw [← reindex_exampleMatZMod2, Matrix.charpoly_reindex, charpoly_exampleMatZMod2]

/-- The self-looped matrix `(projLineGraph (ZMod 2)).adjMatrix ℝ + diagNilp (ZMod 2)` (lines
438–481) and the loopless matrix `(projLineGraph (ZMod 2)).adjMatrix ℝ` of Example 2.13 (lines
483–501) have distinct characteristic polynomials (traces `3` vs. `0`). -/
theorem charpoly_adjMatrix_add_diagNilp_zmod_two_ne :
    ((projLineGraph (ZMod 2)).adjMatrix ℝ + diagNilp (ZMod 2)).charpoly ≠
      ((projLineGraph (ZMod 2)).adjMatrix ℝ).charpoly := by
  rw [charpoly_adjMatrix_add_diagNilp_zmod_two, charpoly_adjMatrix_projLineGraph_zmod_two]
  intro h
  have h5 := congrArg (Polynomial.eval 5) h
  norm_num at h5

end ExampleZMod2

end

end Papers.arxiv_2312_09934
