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

public import Papers.arxiv_2310_00538.Defs

import Mathlib.Tactic

/-!
# Zero-Column and Collinear-Column Reductions for Double Partitions

This module formalizes the zero-column reductions (Section 4) and collinear-column convolution
identities (Section 3.5 and Section 4.4) from Boris Rubinstein,
*On Cayley algorithm for double partition* (`arXiv:2310.00538`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2310_00538.skipColEquiv`, `Papers.arxiv_2310_00538.scalarPartition_comp_equiv`:
  order-preserving index equivalence between `Fin (m - 1)` and `{j : Fin m // j ≠ i}` and
  reindexing invariance of `scalarPartition`.
- `Papers.arxiv_2310_00538.cayleyTerm_of_beta_zero_eq_reflection`,
  `Papers.arxiv_2310_00538.cayleyTerm_eq_zero_of_beta_zero`: reflection, scaling, and vanishing of
  the Cayley contribution $W^2_i(\mathbf{s})$ when $b_i > 0$ and $\beta_i = 0$.
- `Papers.arxiv_2310_00538.generalTerm_eq_cayleyTerm_of_beta_one`,
  `Papers.arxiv_2310_00538.generalTerm_eq_cayleyTerm_of_b_zero_beta_one`,
  `Papers.arxiv_2310_00538.generalTerm_of_b_zero_beta_one`: collapse of $\bar{W}^2_i(\mathbf{s})$
  to $W^2_i(\mathbf{s}) = W(r, \mathbf{b}'_i)$ when $b_i = 0$ and $\beta_i = 1$.
- `Papers.arxiv_2310_00538.generalTerm_of_b_zero`,
  `Papers.arxiv_2310_00538.generalTerm_of_b_zero_filter_dvd`: expansion of
  $\bar{W}^2_i(\mathbf{s})$ when $b_i = 0$ and $\beta_i > 0$, together with its
  divisibility-filtered form.
- `Papers.arxiv_2310_00538.doublePartition_collinear_conv`,
  `Papers.arxiv_2310_00538.doublePartition_collinear_conv_min`: convolution reduction for double
  partitions with $n$ parallel columns $\mathbf{c}_i = u_i \mathbf{c}$
  (, –).
- `Papers.arxiv_2310_00538.doublePartition_mult_zero_cols`: specialization to multiple
  zero-first-row columns $(0, \beta_i)^T$.

## Source correspondence

Cites `main.tex` (`arXiv:2310.00538`):
- Section 3.5 (, –):
  `doublePartition_collinear_conv`, `doublePartition_collinear_conv_min`.
- Section 4.1:
  `cayleyTerm_of_beta_zero_eq_reflection`, `cayleyTerm_eq_zero_of_beta_zero`.
- Section 4.2:
  `generalTerm_eq_cayleyTerm_of_b_zero_beta_one`, `generalTerm_of_b_zero_beta_one`.
- Section 4.3:
  `generalTerm_of_b_zero`, `generalTerm_of_b_zero_filter_dvd`.
- Section 4.4:
  `doublePartition_mult_zero_cols`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_00538

open scoped Matrix

private theorem cayleyTerm_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ)
    (i : Fin m) :
    cayleyTerm D s i = signedScalarPartition (cayleyGenVec D i) (cayleyTarget D s i) := rfl

private theorem coeffShiftX_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (K : {j : Fin m // j ≠ i} → ℕ) :
    coeffShiftX D i K =
      (∑ j, (K j : ℤ) * (D 0 j.1 : ℤ)) -
        (D 0 i : ℤ) * (((∑ j, K j * D 1 j.1) / D 1 i : ℕ) : ℤ) := rfl

private theorem coeffShiftY_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (K : {j : Fin m // j ≠ i} → ℕ) :
    coeffShiftY D i K = (((∑ j, K j * D 1 j.1) % D 1 i : ℕ) : ℤ) := rfl

private theorem coeffMin_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    coeffMin D i =
      -((D 0 i : ℤ) *
        ((((D 1 i - 1) * ∑ j : {j : Fin m // j ≠ i}, D 1 j.1) / D 1 i : ℕ) : ℤ)) := rfl

private theorem coeffMax_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m) :
    coeffMax D i = ((D 1 i - 1 : ℕ) : ℤ) * ∑ j : {j : Fin m // j ≠ i}, (D 0 j.1 : ℤ) := rfl

private theorem expansionCoeff_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (i : Fin m)
    (jx jy : ℤ) :
    expansionCoeff D i jx jy =
      ((Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)).filter
        fun K ↦ coeffShiftX D i K = jx ∧ coeffShiftY D i K = jy).card := rfl

private theorem generalColumnArg_def (b β r ρ jx jy : ℤ) :
    generalColumnArg b β r ρ jx jy = r - jx - b * ((ρ - jy) / β) := rfl

private theorem generalTerm_def {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ)
    (i : Fin m) :
    generalTerm D s i =
      ∑ jx ∈ Finset.Icc (coeffMin D i) (coeffMax D i),
        (expansionCoeff D i jx (s 1 % (D 1 i : ℤ)) : ℤ) *
          signedScalarPartition (cayleyGenVec D i)
            (generalColumnArg (D 0 i) (D 1 i) (s 0) (s 1) jx (s 1 % (D 1 i : ℤ))) := rfl

/-! ### Section 4.1: Column with $b_i > 0$ and $\beta_i = 0$ -/

section ZeroBetaColumn

/-- Order-preserving equivalence between `Fin (m - 1)` and `{j : Fin m // j ≠ i}`. -/
def skipColEquiv {m : ℕ} (i : Fin m) : Fin (m - 1) ≃ {j : Fin m // j ≠ i} where
  toFun r :=
    if h : r.val < i.val then ⟨⟨r.val, by omega⟩, by simp [Fin.ext_iff]; omega⟩
    else ⟨⟨r.val + 1, by have := i.isLt; omega⟩, by simp [Fin.ext_iff]; omega⟩
  invFun j :=
    if h : j.1.val < i.val then ⟨j.1.val, by omega⟩
    else ⟨j.1.val - 1, by have hne := j.2; simp [Fin.ext_iff] at hne; omega⟩
  left_inv r := by
    dsimp only
    split_ifs with h1 h2
    · ext; rfl
    · dsimp only at h2; omega
    · ext; dsimp only; omega
  right_inv j := by
    obtain ⟨⟨v, hv⟩, hne⟩ := j
    have hv_ne : v ≠ i.val := fun h ↦ hne (Fin.ext h)
    dsimp only
    split_ifs with h1 h2
    · ext; rfl
    · dsimp only at h2; omega
    · ext; dsimp only; omega

/-- Reindexing parts by an equivalence `Fin m ≃ Fin n` preserves `scalarPartition`. -/
theorem scalarPartition_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (d : Fin n → ℕ) (s : ℤ) :
    scalarPartition (d ∘ e) s = scalarPartition d s :=
  linearDenumerant_comp_equiv e d s

/-- **Reflection and scaling identity for $\beta_i = 0$**: when
`D 1 i = 0`, `0 < D 0 i`, and `∀ j : {j // j ≠ i}, 0 < D 1 j.1`, reflecting all negative Cayley
generators and cancelling the common factor `D 0 i` yields
$$W^2_i(\mathbf{s}) = (-1)^{m-1} W\Big(-\rho - \sum_{j \ne i} \beta_j,\,
\boldsymbol{\beta}'_i\Big).$$ -/
theorem cayleyTerm_of_beta_zero_eq_reflection {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ)
    (s : Fin 2 → ℤ) {i : Fin m} (hβ : D 1 i = 0) (hb : 0 < D 0 i)
    (hβ_other : ∀ j : {j : Fin m // j ≠ i}, 0 < D 1 j.1) :
    cayleyTerm D s i =
      (-1 : ℤ) ^ (m - 1) *
        (scalarPartition (fun k : Fin (m - 1) ↦ D 1 (skipColEquiv i k).1)
          (-s 1 - ∑ j : {j : Fin m // j ≠ i}, (D 1 j.1 : ℤ)) : ℤ) := by
  let e := skipColEquiv i
  let d' : Fin (m - 1) → ℤ := cayleyGenVec D i ∘ e
  have hd'_eq : ∀ k : Fin (m - 1), d' k = -((D 0 i : ℤ) * (D 1 (e k).1 : ℤ)) := by
    intro k
    dsimp only [d', Function.comp_apply]
    rw [cayleyGenVec_apply, hβ]
    ring
  have hd'_neg : ∀ k : Fin (m - 1), d' k < 0 := by
    intro k
    rw [hd'_eq k]
    have hb_pos : (0 : ℤ) < D 0 i := Nat.cast_pos.mpr hb
    have hβk_pos : (0 : ℤ) < D 1 (e k).1 := Nat.cast_pos.mpr (hβ_other (e k))
    linarith [mul_pos hb_pos hβk_pos]
  have hfilt : (Finset.univ.filter fun k : Fin (m - 1) ↦ d' k < 0) = Finset.univ := by
    ext k; simp [hd'_neg k]
  have htarget : cayleyTarget D s i = -((D 0 i : ℤ) * s 1) := by
    rw [cayleyTarget_eq, hβ]; ring
  have hsum : ∑ k : Fin (m - 1), d' k =
      -((D 0 i : ℤ) * ∑ j : {j : Fin m // j ≠ i}, (D 1 j.1 : ℤ)) := by
    simp_rw [hd'_eq, Finset.sum_neg_distrib, ← Finset.mul_sum]
    congr 2
    exact Fintype.sum_equiv e (fun k ↦ (D 1 (e k).1 : ℤ)) (fun j ↦ (D 1 j.1 : ℤ)) fun _ ↦ rfl
  have habs : (fun k : Fin (m - 1) ↦ (d' k).natAbs) =
      fun k : Fin (m - 1) ↦ D 0 i * D 1 (e k).1 := by
    ext k
    rw [hd'_eq k, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have harg : cayleyTarget D s i + ∑ k : Fin (m - 1), d' k =
      (D 0 i : ℤ) * (-s 1 - ∑ j : {j : Fin m // j ≠ i}, (D 1 j.1 : ℤ)) := by
    rw [htarget, hsum]; ring
  rw [cayleyTerm_def, ← signedScalarPartition_comp_equiv e]
  change signedScalarPartition d' (cayleyTarget D s i) = _
  rw [signedScalarPartition_reflection, hfilt, Finset.card_univ, Fintype.card_fin, harg, habs,
    scalarPartition_def, scalarPartition_def, linearDenumerant_scale hb]

/-- **Cayley drop for $\beta_i = 0$**: for $m \ge 2$,
when `D 1 i = 0`, `0 < D 0 i`, `0 ≤ s 1`, and `∀ j : {j // j ≠ i}, 0 < D 1 j.1`, the Cayley
contribution of column `i` vanishes: `cayleyTerm D s i = 0`. -/
theorem cayleyTerm_eq_zero_of_beta_zero {m : ℕ} (hm : 2 ≤ m) (D : Matrix (Fin 2) (Fin m) ℕ)
    (s : Fin 2 → ℤ) {i : Fin m} (hβ : D 1 i = 0) (hb : 0 < D 0 i) (hs1 : 0 ≤ s 1)
    (hβ_other : ∀ j : {j : Fin m // j ≠ i}, 0 < D 1 j.1) :
    cayleyTerm D s i = 0 := by
  rw [cayleyTerm_of_beta_zero_eq_reflection D s hβ hb hβ_other]
  let e := skipColEquiv i
  have hsum_pos : (0 : ℤ) < ∑ j : {j : Fin m // j ≠ i}, (D 1 j.1 : ℤ) := by
    rw [← Fintype.sum_equiv e (fun k ↦ (D 1 (e k).1 : ℤ)) (fun j ↦ (D 1 j.1 : ℤ)) fun _ ↦ rfl]
    have hm1 : 0 < m - 1 := by omega
    let k0 : Fin (m - 1) := ⟨0, hm1⟩
    have hk0_pos : (0 : ℤ) < D 1 (e k0).1 := Nat.cast_pos.mpr (hβ_other (e k0))
    have hle : (D 1 (e k0).1 : ℤ) ≤ ∑ k : Fin (m - 1), (D 1 (e k).1 : ℤ) :=
      Finset.single_le_sum (f := fun k : Fin (m - 1) ↦ (D 1 (e k).1 : ℤ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ k0)
    linarith
  have hneg : -s 1 - ∑ j : {j : Fin m // j ≠ i}, (D 1 j.1 : ℤ) < 0 := by linarith
  rw [scalarPartition_of_neg _ hneg]
  simp

end ZeroBetaColumn

/-! ### Sections 4.2 & 4.3: Columns with $b_i = 0$ and $\beta_i \ge 1$ -/

section ZeroBColumn

/-- When `D 1 i = 1`, the generalized column contribution `generalTerm D s i` collapses to the
classical Cayley term `cayleyTerm D s i`. -/
theorem generalTerm_eq_cayleyTerm_of_beta_one {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ)
    (s : Fin 2 → ℤ) {i : Fin m} (hβ : D 1 i = 1) :
    generalTerm D s i = cayleyTerm D s i := by
  have hmin : coeffMin D i = 0 := by rw [coeffMin_def, hβ]; simp
  have hmax : coeffMax D i = 0 := by rw [coeffMax_def, hβ]; simp
  have hmod : s 1 % (D 1 i : ℤ) = 0 := by simp [hβ]
  have hcoeff : expansionCoeff D i 0 0 = 1 := by
    rw [expansionCoeff_def]
    have hbox : (Fintype.piFinset fun (_ : {j : Fin m // j ≠ i}) ↦ Finset.range (D 1 i)) =
        {fun _ ↦ 0} := by
      ext K
      simp only [Fintype.mem_piFinset, Finset.mem_range, hβ, Nat.lt_one_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h j ↦ by simp [h]⟩
    rw [hbox, Finset.filter_singleton, ite_eq_left_iff.mpr]
    · simp
    · intro hne
      exfalso
      apply hne
      rw [coeffShiftX_def, coeffShiftY_def, hβ]
      simp
  rw [generalTerm_def, hmin, hmax, hmod, Finset.Icc_self, Finset.sum_singleton, hcoeff,
    Nat.cast_one, one_mul, cayleyTerm_def]
  congr 1
  rw [generalColumnArg_def, cayleyTarget_eq, hβ]
  simp only [Nat.cast_one, Int.ediv_one]
  ring

/-- **Collapse to Cayley term for $b_i = 0, \beta_i = 1$**: when `D 0 i = 0` and `D 1 i = 1`,
`generalTerm D s i = cayleyTerm D s i`. -/
theorem generalTerm_eq_cayleyTerm_of_b_zero_beta_one {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ)
    (s : Fin 2 → ℤ) {i : Fin m} (_hb : D 0 i = 0) (hβ : D 1 i = 1) :
    generalTerm D s i = cayleyTerm D s i :=
  generalTerm_eq_cayleyTerm_of_beta_one D s hβ

/-- **Reduction for $b_i = 0, \beta_i = 1$**: when `D 0 i = 0` and `D 1 i = 1`,
$$\bar{W}^2_i(\mathbf{s}) = W^2_i(\mathbf{s}) = W(r, \mathbf{b}'_i).$$ -/
theorem generalTerm_of_b_zero_beta_one {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ)
    (s : Fin 2 → ℤ) {i : Fin m} (hb : D 0 i = 0) (hβ : D 1 i = 1) :
    generalTerm D s i =
      (scalarPartition (fun k : Fin (m - 1) ↦ D 0 (skipColEquiv i k).1) (s 0) : ℤ) := by
  rw [generalTerm_eq_cayleyTerm_of_b_zero_beta_one D s hb hβ, cayleyTerm_def]
  let e := skipColEquiv i
  rw [← signedScalarPartition_comp_equiv e]
  have hgen : (cayleyGenVec D i ∘ e) = fun k : Fin (m - 1) ↦ (D 0 (e k).1 : ℤ) := by
    ext k
    dsimp only [Function.comp_apply]
    rw [cayleyGenVec_apply, hb, hβ]
    ring
  have htarget : cayleyTarget D s i = s 0 := by
    rw [cayleyTarget_eq, hb, hβ]; ring
  rw [hgen, htarget, signedScalarPartition_of_nonneg fun _ ↦ Nat.cast_nonneg _]
  simp [e]

/-- **Reduction for a single zero column $b_i = 0, \beta_i > 0$**: when `D 0 i = 0` and `0 < D 1 i`,
$$\bar{W}^2_i(\mathbf{s}) = \sum_{j_x = 0}^{N_i^+} a_{i, j_x, j_y}
W(r - j_x, \beta_i \mathbf{b}'_i), \quad j_y = \rho \bmod \beta_i.$$ -/
theorem generalTerm_of_b_zero {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ)
    {i : Fin m} (hb : D 0 i = 0) (_hβ : 0 < D 1 i) :
    generalTerm D s i =
      ∑ jx ∈ Finset.Icc 0 (coeffMax D i),
        (expansionCoeff D i jx (s 1 % (D 1 i : ℤ)) : ℤ) *
          (scalarPartition (fun k : Fin (m - 1) ↦ D 1 i * D 0 (skipColEquiv i k).1)
            (s 0 - jx) : ℤ) := by
  have hmin : coeffMin D i = 0 := by rw [coeffMin_def, hb]; simp
  let e := skipColEquiv i
  have hgen : (cayleyGenVec D i ∘ e) =
      fun k : Fin (m - 1) ↦ ((D 1 i * D 0 (e k).1 : ℕ) : ℤ) := by
    ext k
    dsimp only [Function.comp_apply]
    rw [cayleyGenVec_apply, hb, Nat.cast_mul]
    ring
  rw [generalTerm_def, hmin]
  refine Finset.sum_congr rfl fun jx _ ↦ ?_
  congr 1
  rw [← signedScalarPartition_comp_equiv e, hgen,
    signedScalarPartition_of_nonneg fun _ ↦ Nat.cast_nonneg _]
  have harg : generalColumnArg (D 0 i) (D 1 i) (s 0) (s 1) jx (s 1 % (D 1 i : ℤ)) =
      s 0 - jx := by
    rw [generalColumnArg_def, hb]; simp
  rw [harg]
  congr 1

/-- **Divisibility-filtered form for $b_i = 0, \beta_i > 0$**: since $W(r - j_x, \beta_i
\mathbf{b}'_i)$ vanishes unless
$\beta_i \mid (r - j_x)$, only indices with $(r - j_x) \bmod \beta_i = 0$ contribute:
$$\bar{W}^2_i(\mathbf{s}) = \sum_{\substack{0 \le j_x \le N_i^+ \\ (r - j_x) \bmod \beta_i = 0}}
a_{i, j_x, j_y} W((r - j_x) / \beta_i, \mathbf{b}'_i).$$ -/
theorem generalTerm_of_b_zero_filter_dvd {m : ℕ} (D : Matrix (Fin 2) (Fin m) ℕ) (s : Fin 2 → ℤ)
    {i : Fin m} (hb : D 0 i = 0) (hβ : 0 < D 1 i) :
    generalTerm D s i =
      ∑ jx ∈ (Finset.Icc 0 (coeffMax D i)).filter
          (fun jx ↦ (s 0 - jx) % (D 1 i : ℤ) = 0),
        (expansionCoeff D i jx (s 1 % (D 1 i : ℤ)) : ℤ) *
          (scalarPartition (fun k : Fin (m - 1) ↦ D 0 (skipColEquiv i k).1)
            ((s 0 - jx) / (D 1 i : ℤ)) : ℤ) := by
  rw [generalTerm_of_b_zero D s hb hβ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun jx _ ↦ ?_
  by_cases hmod : (s 0 - jx) % (D 1 i : ℤ) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
    congr 2
    have hmul : s 0 - jx = (D 1 i : ℤ) * ((s 0 - jx) / (D 1 i : ℤ)) :=
      (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hmod)).symm
    conv_lhs => rw [hmul]
    rw [scalarPartition_def, scalarPartition_def, linearDenumerant_scale hβ]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
    have hzero : scalarPartition (fun k : Fin (m - 1) ↦ D 1 i * D 0 (skipColEquiv i k).1)
        (s 0 - jx) = 0 := by
      rw [scalarPartition_def, Nat.linearDenumerant_def]
      have hemp : Nat.linearDenumerantSet
          (fun k : Fin (m - 1) ↦ D 1 i * D 0 (skipColEquiv i k).1) (s 0 - jx) = ∅ := by
        ext x
        simp only [Nat.mem_linearDenumerantSet_iff, Set.mem_empty_iff_false, iff_false]
        intro hx
        have hdvd : (D 1 i : ℤ) ∣ (s 0 - jx) := by
          refine ⟨∑ k : Fin (m - 1), (D 0 (skipColEquiv i k).1 : ℤ) * (x k : ℤ), ?_⟩
          rw [← hx, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Nat.cast_mul]
          ring
        exact hmod (Int.emod_eq_zero_of_dvd hdvd)
      rw [hemp, Set.ncard_empty]
    simp [hzero]

end ZeroBColumn

/-! ### Sections 3.5 & 4.4: Collinear Columns and Multiple Zero Columns -/

section CollinearAndMultipleZeroColumns

private theorem ncard_biUnion_finset_of_disjoint {α β : Type*}
    (s : Finset β) (f : β → Set α)
    (hdisj : ∀ b1 ∈ s, ∀ b2 ∈ s, b1 ≠ b2 → Disjoint (f b1) (f b2))
    (hfin : ∀ b ∈ s, (f b).Finite) :
    (⋃ b ∈ s, f b).ncard = ∑ b ∈ s, (f b).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion_right]
      intro b
      rw [Set.disjoint_iUnion_right]
      intro hb
      exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h ↦ ha (h ▸ hb))
    have hfin_u : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hfin_u,
      ih (fun b1 hb1 b2 hb2 hne ↦ hdisj b1 (Finset.mem_insert_of_mem hb1)
        b2 (Finset.mem_insert_of_mem hb2) hne)
        (fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb))]

/-- Tail $2 \times k$ submatrix $\mathbf{D}_{n+1} = \{\mathbf{c}_{n+1}, \dots, \mathbf{c}_{n+k}\}$
obtained by dropping the first $n$ columns of a $2 \times (n + k)$ generator matrix. -/
def tailColMatrix {n k : ℕ} (D : Matrix (Fin 2) (Fin (n + k)) ℕ) : Matrix (Fin 2) (Fin k) ℕ :=
  fun r j ↦ D r (Fin.natAdd n j)

/-- Entrywise evaluation of `tailColMatrix`. -/
@[simp]
theorem tailColMatrix_apply {n k : ℕ} (D : Matrix (Fin 2) (Fin (n + k)) ℕ) (r : Fin 2)
    (j : Fin k) :
    tailColMatrix D r j = D r (Fin.natAdd n j) := rfl

/-- **Collinear-column convolution reduction** (, –
): when the first `n` columns of `D` are scalar multiples `u i • c` of a
nonzero direction `c : Fin 2 → ℕ` (`u i > 0`) and each remaining column of `tailColMatrix D` has
at least one positive entry, `doublePartition D s` decomposes as a convolution over `0 ≤ l ≤ L`
for any upper bound `L` beyond which `s - l • c` has a negative coordinate:
$$W(\mathbf{s}, \mathbf{D}) = \sum_{l=0}^{L} W(l, \mathbf{u})\, W(\mathbf{s} - l\mathbf{c},
\mathbf{D}_{n+1}).$$ -/
theorem doublePartition_collinear_conv {n k : ℕ} (D : Matrix (Fin 2) (Fin (n + k)) ℕ)
    (c : Fin 2 → ℕ) (_hc : 0 < c 0 ∨ 0 < c 1) (u : Fin n → ℕ) (hu : ∀ i, 0 < u i)
    (hcol : ∀ (r : Fin 2) (i : Fin n), D r (Fin.castAdd k i) = u i * c r)
    (hD_rest : ∀ j : Fin k, 0 < tailColMatrix D 0 j ∨ 0 < tailColMatrix D 1 j)
    (s : Fin 2 → ℤ) (L : ℕ)
    (hL : ∀ l : ℕ, L < l → (s 0 < (l : ℤ) * (c 0 : ℤ) ∨ s 1 < (l : ℤ) * (c 1 : ℤ))) :
    doublePartition D s =
      ∑ l ∈ Finset.range (L + 1),
        scalarPartition u l *
          doublePartition (tailColMatrix D) (fun r ↦ s r - (l : ℤ) * (c r : ℤ)) := by
  let split : (Fin (n + k) → ℕ) ≃ (Fin n → ℕ) × (Fin k → ℕ) :=
    { toFun := fun x ↦ (fun i ↦ x (Fin.castAdd k i), fun j ↦ x (Fin.natAdd n j))
      invFun := fun p ↦ Fin.addCases p.1 p.2
      left_inv := fun x ↦ by
        ext m
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
        · simp
        · simp
      right_inv := fun p ↦ by
        ext <;> simp }
  let fiber : ℕ → Set (Fin (n + k) → ℕ) := fun l ↦
    split ⁻¹' (Nat.linearDenumerantSet u (l : ℤ) ×ˢ
      vectorPartitionSet (tailColMatrix D) (fun r ↦ s r - (l : ℤ) * (c r : ℤ)))
  have hmem_fiber : ∀ (l : ℕ) (x : Fin (n + k) → ℕ),
      x ∈ fiber l ↔
        (∑ i : Fin n, (u i : ℤ) * (x (Fin.castAdd k i) : ℤ) = (l : ℤ)) ∧
        (∀ r : Fin 2, ∑ j : Fin k, (tailColMatrix D r j : ℤ) * (x (Fin.natAdd n j) : ℤ) =
          s r - (l : ℤ) * (c r : ℤ)) := by
    intro l x
    simp only [fiber, split, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_prod,
      Nat.mem_linearDenumerantSet_iff, mem_vectorPartitionSet_iff]
  have hunion : vectorPartitionSet D s = ⋃ l ∈ Finset.range (L + 1), fiber l := by
    ext x
    simp only [mem_vectorPartitionSet_iff, Set.mem_iUnion, Finset.mem_range, exists_prop,
      hmem_fiber]
    constructor
    · intro hx
      let l : ℕ := ∑ i : Fin n, u i * x (Fin.castAdd k i)
      have hl_cast : (l : ℤ) = ∑ i : Fin n, (u i : ℤ) * (x (Fin.castAdd k i) : ℤ) := by
        simp [l]
      have hrest : ∀ r : Fin 2,
          ∑ j : Fin k, (tailColMatrix D r j : ℤ) * (x (Fin.natAdd n j) : ℤ) =
            s r - (l : ℤ) * (c r : ℤ) := by
        intro r
        have hxr := hx r
        rw [Fin.sum_univ_add] at hxr
        have hleft : ∑ i : Fin n, (D r (Fin.castAdd k i) : ℤ) * (x (Fin.castAdd k i) : ℤ) =
            (l : ℤ) * (c r : ℤ) := by
          simp_rw [hcol r, Nat.cast_mul]
          rw [hl_cast, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        simp only [tailColMatrix_apply]
        linarith
      have hl_le : l < L + 1 := by
        by_contra hnot
        have hlt : L < l := by omega
        have hnn0 : 0 ≤ ∑ j : Fin k, (tailColMatrix D 0 j : ℤ) * (x (Fin.natAdd n j) : ℤ) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hnn1 : 0 ≤ ∑ j : Fin k, (tailColMatrix D 1 j : ℤ) * (x (Fin.natAdd n j) : ℤ) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hr0 := hrest 0
        have hr1 := hrest 1
        rcases hL l hlt with h0 | h1 <;> linarith
      exact ⟨l, hl_le, hl_cast.symm, hrest⟩
    · rintro ⟨l, _, hl, hrest⟩ r
      rw [Fin.sum_univ_add]
      have hleft : ∑ i : Fin n, (D r (Fin.castAdd k i) : ℤ) * (x (Fin.castAdd k i) : ℤ) =
          (l : ℤ) * (c r : ℤ) := by
        simp_rw [hcol r, Nat.cast_mul]
        rw [← hl, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hr := hrest r
      simp only [tailColMatrix_apply] at hr
      linarith
  have hfin_rest : ∀ l : ℕ,
      (vectorPartitionSet (tailColMatrix D) (fun r ↦ s r - (l : ℤ) * (c r : ℤ))).Finite := by
    intro l
    refine finite_vectorPartitionSet (fun j ↦ ?_) _
    rcases hD_rest j with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  have hfin_fiber : ∀ l ∈ Finset.range (L + 1), (fiber l).Finite := by
    intro l _
    exact (Set.Finite.prod (Nat.finite_linearDenumerantSet hu (l : ℤ))
      (hfin_rest l)).preimage split.injective.injOn
  have hdisj : ∀ l1 ∈ Finset.range (L + 1), ∀ l2 ∈ Finset.range (L + 1),
      l1 ≠ l2 → Disjoint (fiber l1) (fiber l2) := by
    intro l1 _ l2 _ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [hmem_fiber] at hx1 hx2
    have heq : (l1 : ℤ) = (l2 : ℤ) := hx1.1.symm.trans hx2.1
    exact hne (Nat.cast_injective heq)
  rw [doublePartition_def, vectorPartition_def, hunion,
    ncard_biUnion_finset_of_disjoint (Finset.range (L + 1)) fiber hdisj hfin_fiber]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  dsimp only [fiber]
  rw [Set.ncard_preimage_of_injective_subset_range split.injective
      (by simp [split.surjective.range_eq]),
    Set.ncard_prod, scalarPartition_def, Nat.linearDenumerant_def, doublePartition_def,
    vectorPartition_def]

/-- **Collinear-column convolution with explicit minimum upper bound**: when `0 < c 0`, `0 < c
1`, `0 ≤ s 0`, and `0 ≤ s 1`,
`doublePartition_collinear_conv` applies with $L = \min(\lfloor s_0 / c_0 \rfloor,
\lfloor s_1 / c_1 \rfloor)$. -/
theorem doublePartition_collinear_conv_min {n k : ℕ} (D : Matrix (Fin 2) (Fin (n + k)) ℕ)
    (c : Fin 2 → ℕ) (hc0 : 0 < c 0) (hc1 : 0 < c 1) (u : Fin n → ℕ) (hu : ∀ i, 0 < u i)
    (hcol : ∀ (r : Fin 2) (i : Fin n), D r (Fin.castAdd k i) = u i * c r)
    (hD_rest : ∀ j : Fin k, 0 < tailColMatrix D 0 j ∨ 0 < tailColMatrix D 1 j)
    (s : Fin 2 → ℤ) (hs0 : 0 ≤ s 0) (hs1 : 0 ≤ s 1) :
    doublePartition D s =
      ∑ l ∈ Finset.range (min ((s 0).toNat / c 0) ((s 1).toNat / c 1) + 1),
        scalarPartition u l *
          doublePartition (tailColMatrix D) (fun r ↦ s r - (l : ℤ) * (c r : ℤ)) := by
  refine doublePartition_collinear_conv D c (Or.inl hc0) u hu hcol hD_rest s _ ?_
  intro l hl
  rcases min_lt_iff.mp hl with hl0 | hl1
  · left
    have hlt : (s 0).toNat < l * c 0 := (Nat.div_lt_iff_lt_mul hc0).mp hl0
    have hs0_cast : ((s 0).toNat : ℤ) = s 0 := Int.toNat_of_nonneg hs0
    have hlt_z : ((s 0).toNat : ℤ) < ((l * c 0 : ℕ) : ℤ) := Nat.cast_lt.mpr hlt
    rw [hs0_cast, Nat.cast_mul] at hlt_z
    exact hlt_z
  · right
    have hlt : (s 1).toNat < l * c 1 := (Nat.div_lt_iff_lt_mul hc1).mp hl1
    have hs1_cast : ((s 1).toNat : ℤ) = s 1 := Int.toNat_of_nonneg hs1
    have hlt_z : ((s 1).toNat : ℤ) < ((l * c 1 : ℕ) : ℤ) := Nat.cast_lt.mpr hlt
    rw [hs1_cast, Nat.cast_mul] at hlt_z
    exact hlt_z

/-- **Multiple zero-first-row columns reduction**: when the
first `n` columns have first entry `0` and positive second entry `u i = D 1 (Fin.castAdd k i) > 0`,
and `0 ≤ s 1`,
$$W(\mathbf{s}, \mathbf{D}) = \sum_{l=0}^{\rho} W(l, \mathbf{u})\,
W((r, \rho - l)^T, \mathbf{D}_{n+1}).$$ -/
theorem doublePartition_mult_zero_cols {n k : ℕ} (D : Matrix (Fin 2) (Fin (n + k)) ℕ)
    (hb_zero : ∀ i : Fin n, D 0 (Fin.castAdd k i) = 0)
    (hβ_pos : ∀ i : Fin n, 0 < D 1 (Fin.castAdd k i))
    (hD_rest : ∀ j : Fin k, 0 < tailColMatrix D 0 j ∨ 0 < tailColMatrix D 1 j)
    (s : Fin 2 → ℤ) (hs1 : 0 ≤ s 1) :
    doublePartition D s =
      ∑ l ∈ Finset.range ((s 1).toNat + 1),
        scalarPartition (fun i : Fin n ↦ D 1 (Fin.castAdd k i)) l *
          doublePartition (tailColMatrix D) ![s 0, s 1 - (l : ℤ)] := by
  let c : Fin 2 → ℕ := ![0, 1]
  let u : Fin n → ℕ := fun i ↦ D 1 (Fin.castAdd k i)
  have hcol : ∀ (r : Fin 2) (i : Fin n), D r (Fin.castAdd k i) = u i * c r := by
    intro r i
    fin_cases r
    · simp [c, hb_zero i]
    · simp [c, u]
  have hconv := doublePartition_collinear_conv D c (Or.inr Nat.zero_lt_one) u hβ_pos hcol
    hD_rest s (s 1).toNat (fun l hl ↦ by
      right
      have hs1_cast : ((s 1).toNat : ℤ) = s 1 := Int.toNat_of_nonneg hs1
      simp only [c, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, mul_one]
      omega)
  rw [hconv]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  congr 2
  ext r
  fin_cases r <;> simp [c]

end CollinearAndMultipleZeroColumns

end Papers.arxiv_2310_00538
