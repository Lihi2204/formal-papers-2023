module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v1), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02715.SaturatingCodes

import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# The $q^m$-Concatenating Lift Construction ($QM_1$) for Covering Codes

This module formalizes the $q^m$-concatenating lift construction ($QM_1$, Proposition 4.1) and its
length-function consequences from Section 4 of Davydov, Marcugini, and Pambianco
(`arXiv:2310.02715v1`) under standard Lean axioms:

1. **Homogeneous Vandermonde vectors over $\mathrm{PG}(1, F)$**: `homogVandermonde R p` on
   `PG F 1`, proving that any injective family of at most `R` points in $\mathrm{PG}(1, F)$ yields
   linearly independent homogeneous Vandermonde vectors over `F`
   (`linearIndependent_homogVandermonde`).
2. **Coordinate-padding length extension**: `exists_isCoveringCode_of_le`, extending any
   `[n₀, n₀ - r]_F R` linear covering code to an `[n, n - r]_F R` linear covering code whenever
   `n₀ ≤ n` by appending zero columns to a full-row-rank parity-check matrix.
3. **Construction $QM_1$ (sharp and literal lengths)**:
   * `exists_isCoveringCode_qm1_sharp`: given an `[n₀, n₀ - r₀]_F R` linear covering code with
     `n₀ ≤ q + 1` (`q = Fintype.card F`) and `1 ≤ m`, constructs an `[n', n' - (r₀ + R * m)]_F R`
     linear covering code of sharp length `n' = n₀ * q ^ m + R * theta (m - 1) q`.
   * `exists_isCoveringCode_qm1`: deduces the Proposition 4.1 family of `[n, n - (r₀ + R * m)]_F R`
     covering codes of length `n = n₀ * q ^ m + R * theta m q`.
   * `exists_isCoveringCode_qm1_nat`: uniform version valid for all `m : ℕ` (both `m = 0` and
     `1 ≤ m`) of length `n₀ * q ^ m + R * ((q ^ m - 1) / (q - 1))`.
4. **Length-function upper bounds and concrete witnesses**:
   `lengthFun_add_mul_le_of_isCoveringCode`, `lengthFun_add_mul_le`,
   `lengthFun_add_mul_le_theta_sub_one`, `lengthFun_add_mul_le_theta`, their prime-power
   `qLengthFun` counterparts, and concrete nontrivial covering-code witnesses over `ZMod 2`
   (`R = 1`) and `ZMod 3` (`R = 2`, `r₀ = 3`, `n₀ = 4 = q + 1`).

## Main declarations

* `Papers.arxiv_2310_02715.homogVandermonde`,
  `Papers.arxiv_2310_02715.linearIndependent_homogVandermonde`.
* `Papers.arxiv_2310_02715.exists_isCoveringCode_of_le`.
* `Papers.arxiv_2310_02715.exists_isCoveringCode_qm1_sharp`,
  `Papers.arxiv_2310_02715.exists_isCoveringCode_qm1`,
  `Papers.arxiv_2310_02715.exists_isCoveringCode_qm1_nat`.
* `Papers.arxiv_2310_02715.lengthFun_add_mul_le_of_isCoveringCode`,
  `Papers.arxiv_2310_02715.lengthFun_add_mul_le`,
  `Papers.arxiv_2310_02715.lengthFun_add_mul_le_theta_sub_one`,
  `Papers.arxiv_2310_02715.lengthFun_add_mul_le_theta`,
  `Papers.arxiv_2310_02715.qLengthFun_add_mul_le`,
  `Papers.arxiv_2310_02715.qLengthFun_add_mul_le_theta_sub_one`,
  `Papers.arxiv_2310_02715.qLengthFun_add_mul_le_theta`.
* `Papers.arxiv_2310_02715.exists_nontrivial_coveringCode_zmod_three_four`,
  `Papers.arxiv_2310_02715.exists_nontrivial_qm1_lifted_zmod_three`,
  `Papers.arxiv_2310_02715.qLengthFun_two_four_one_le`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v1`):
  * Lines 838–845 (`\label{prop5_lift_r=Rt+1}`, Construction $QM_1$):
    `homogVandermonde`, `linearIndependent_homogVandermonde`, `exists_isCoveringCode_of_le`,
    `exists_isCoveringCode_qm1_sharp`, `exists_isCoveringCode_qm1`,
    `exists_isCoveringCode_qm1_nat`.
  * Lines 847–865 (`\label{eq42:bound}`, lift step from codimension `r₀` to `r₀ + R * m`):
    `lengthFun_add_mul_le_of_isCoveringCode`, `lengthFun_add_mul_le`,
    `lengthFun_add_mul_le_theta_sub_one`, `lengthFun_add_mul_le_theta`,
    `qLengthFun_add_mul_le`, `qLengthFun_add_mul_le_theta_sub_one`,
    `qLengthFun_add_mul_le_theta`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Matrix Set

/-! ### 1. Homogeneous Vandermonde vectors over `PG F 1` -/

/-- The homogeneous Vandermonde vector $(x_0^{R - 1 - u} x_1^u)_{0 \le u < R} \in F^R$ attached to
the representative `(x_0, x_1) = p.rep` of a point `p : PG F 1`. -/
noncomputable def homogVandermonde {F : Type*} [Field F] (R : ℕ) (p : PG F 1) : Fin R → F :=
  fun u ↦ p.rep 0 ^ (R - 1 - u.1) * p.rep 1 ^ u.1

/-- Definitional expansion of `homogVandermonde`. -/
theorem homogVandermonde_def {F : Type*} [Field F] (R : ℕ) (p : PG F 1) :
    homogVandermonde R p = fun u ↦ p.rep 0 ^ (R - 1 - u.1) * p.rep 1 ^ u.1 := by
  rfl

/-- Coordinate evaluation of `homogVandermonde`. -/
@[simp, grind =]
theorem homogVandermonde_apply {F : Type*} [Field F] (R : ℕ) (p : PG F 1) (u : Fin R) :
    homogVandermonde R p u = p.rep 0 ^ (R - 1 - u.1) * p.rep 1 ^ u.1 := by
  rfl

private lemma eq_of_rep_cross_eq {F : Type*} [Field F] {p q : PG F 1}
    (h : q.rep 1 * p.rep 0 = p.rep 1 * q.rep 0) : p = q := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp p.rep_ne_zero
  fin_cases a
  · change p.rep 0 ≠ 0 at ha
    have hq0 : q.rep 0 ≠ 0 := fun h0 ↦ by
      have hq1 : q.rep 1 = 0 := by
        have hmul : q.rep 1 * p.rep 0 = 0 := by rw [h, h0, mul_zero]
        exact (mul_eq_zero.mp hmul).resolve_right ha
      refine q.rep_ne_zero (funext fun j ↦ ?_)
      fin_cases j <;> assumption
    let c : F := q.rep 0 / p.rep 0
    have hc : c ≠ 0 := div_ne_zero hq0 ha
    have hrep : (Units.mk0 c hc) • p.rep = q.rep := by
      ext j
      fin_cases j
      · change c * p.rep 0 = q.rep 0
        exact div_mul_cancel₀ (q.rep 0) ha
      · change c * p.rep 1 = q.rep 1
        dsimp [c]
        rw [div_mul_eq_mul_div, mul_comm (q.rep 0) (p.rep 1), ← h, mul_div_cancel_right₀ _ ha]
    rw [← p.mk_rep, ← q.mk_rep]
    exact ((Projectivization.mk_eq_mk_iff F _ _ q.rep_ne_zero p.rep_ne_zero).mpr
      ⟨Units.mk0 c hc, hrep⟩).symm
  · change p.rep 1 ≠ 0 at ha
    have hq1 : q.rep 1 ≠ 0 := fun h1 ↦ by
      have hq0 : q.rep 0 = 0 := by
        have hmul : p.rep 1 * q.rep 0 = 0 := by rw [← h, h1, zero_mul]
        exact (mul_eq_zero.mp hmul).resolve_left ha
      refine q.rep_ne_zero (funext fun j ↦ ?_)
      fin_cases j <;> assumption
    let c : F := q.rep 1 / p.rep 1
    have hc : c ≠ 0 := div_ne_zero hq1 ha
    have hrep : (Units.mk0 c hc) • p.rep = q.rep := by
      ext j
      fin_cases j
      · change c * p.rep 0 = q.rep 0
        dsimp [c]
        rw [div_mul_eq_mul_div, h, mul_comm (p.rep 1) (q.rep 0), mul_div_cancel_right₀ _ ha]
      · change c * p.rep 1 = q.rep 1
        exact div_mul_cancel₀ (q.rep 1) ha
    rw [← p.mk_rep, ← q.mk_rep]
    exact ((Projectivization.mk_eq_mk_iff F _ _ q.rep_ne_zero p.rep_ne_zero).mpr
      ⟨Units.mk0 c hc, hrep⟩).symm

private lemma linearIndependent_homogVandermonde_fin_eq {F : Type*} [Field F] (k : ℕ)
    {pts : Fin k → PG F 1} (hinj : Function.Injective pts) :
    LinearIndependent F (fun i : Fin k ↦ homogVandermonde k (pts i)) := by
  let M : Matrix (Fin k) (Fin k) F :=
    Matrix.projVandermonde (fun i ↦ (pts i).rep 1) (fun i ↦ (pts i).rep 0)
  have hM : M.row = fun i : Fin k ↦ homogVandermonde k (pts i) := by
    ext i u
    change (pts i).rep 1 ^ u.1 * (pts i).rep 0 ^ u.rev.1 =
      (pts i).rep 0 ^ (k - 1 - u.1) * (pts i).rep 1 ^ u.1
    have hrev : u.rev.1 = k - 1 - u.1 := by rw [Fin.val_rev]; omega
    rw [hrev, mul_comm]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_projVandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj hsub ↦ ?_
    have heq := eq_of_rep_cross_eq (sub_eq_zero.mp hsub)
    exact (Finset.mem_Ioi.mp hj).ne (hinj heq)
  rw [← hM, Fintype.linearIndependent_iff]
  intro c hc
  have hvec : c ᵥ* M = 0 := by
    ext u
    have hu := congrFun hc u
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply] using hu
  have hc0 : c = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdet hvec
  exact fun i ↦ congrFun hc0 i

private lemma linearIndependent_homogVandermonde_fin {F : Type*} [Field F] {k R : ℕ}
    (hkR : k ≤ R) {pts : Fin k → PG F 1} (hinj : Function.Injective pts) :
    LinearIndependent F (fun i : Fin k ↦ homogVandermonde R (pts i)) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · exact linearIndependent_empty_type
  · refine Nat.le_induction (linearIndependent_homogVandermonde_fin_eq k hinj) ?_ R hkR
    intro m hm ih
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 : ∑ j : Fin k, (c j * (pts j).rep 0) • homogVandermonde m (pts j) = 0 := by
      ext u
      have hu := congrFun hc u.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, homogVandermonde_apply,
        Fin.val_castSucc, Pi.zero_apply] at hu ⊢
      have hexp : m + 1 - 1 - u.1 = (m - 1 - u.1) + 1 := by omega
      simp only [hexp, pow_succ] at hu
      rw [← hu]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hc1 : ∑ j : Fin k, (c j * (pts j).rep 1) • homogVandermonde m (pts j) = 0 := by
      ext u
      have hu := congrFun hc u.succ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, homogVandermonde_apply,
        Fin.val_succ, Pi.zero_apply] at hu ⊢
      have hexp : m + 1 - 1 - (u.1 + 1) = m - 1 - u.1 := by omega
      simp only [hexp, pow_succ] at hu
      rw [← hu]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h0 : c i * (pts i).rep 0 = 0 := Fintype.linearIndependent_iff.mp ih _ hc0 i
    have h1 : c i * (pts i).rep 1 = 0 := Fintype.linearIndependent_iff.mp ih _ hc1 i
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (pts i).rep_ne_zero
    fin_cases a
    · exact (mul_eq_zero.mp h0).resolve_right ha
    · exact (mul_eq_zero.mp h1).resolve_right ha

/-- **General-position property of homogeneous Vandermonde vectors**: for any field `F` and any
injective family `pts : ι → PG F 1` of cardinality at most `R`, the vectors
`homogVandermonde R (pts i)` (`i : ι`) are linearly independent over `F`. -/
theorem linearIndependent_homogVandermonde {F ι : Type*} [Field F] [Fintype ι] {R : ℕ}
    {pts : ι → PG F 1} (hinj : Function.Injective pts) (hcard : Fintype.card ι ≤ R) :
    LinearIndependent F (fun i : ι ↦ homogVandermonde R (pts i)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hfin := linearIndependent_homogVandermonde_fin hcard (hinj.comp e.symm.injective)
  have hcomp := hfin.comp e e.injective
  convert hcomp using 1
  ext i u
  simp [Function.comp]

/-! ### 2. Parity-check helpers and coordinate-padding length extension -/

private lemma mulVec_eq_sum_col {F ρ ι : Type*} [Field F] [Fintype ι]
    (H : Matrix ρ ι F) (x : ι → F) :
    H *ᵥ x = ∑ j, x j • H.col j := by
  ext i; simp [Matrix.mulVec_apply, dotProduct, Finset.sum_apply, mul_comm]

private lemma exists_surjective_isParityCheckMatrix {F : Type*} [Field F] [Fintype F]
    {n r R : ℕ} {C : TauCeti.LinearCode F (Fin n)}
    (hC : IsCoveringCode C r R) :
    ∃ H : Matrix (Fin r) (Fin n) F,
      C.IsParityCheckMatrix H ∧ Function.Surjective H.mulVecLin := by
  obtain ⟨H₀, hH₀, hli₀⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
  have hrow_eq : r = Fintype.card (Fin n) - Module.finrank F C := by
    rw [Fintype.card_fin]; have := (isCoveringCode_iff.mp hC).2.1; omega
  let reidx : Fin r ≃ Fin (Fintype.card (Fin n) - Module.finrank F C) := finCongr hrow_eq
  let H : Matrix (Fin r) (Fin n) F := H₀.submatrix reidx id
  refine ⟨H, ?_, ?_⟩
  · rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem] at hH₀ ⊢
    intro x; rw [hH₀ x]
    exact ⟨fun hx ↦ funext fun i ↦ congrFun hx (reidx i),
      fun hx ↦ funext fun i ↦ by
        simpa [H, Matrix.mulVec, dotProduct] using congrFun hx (reidx.symm i)⟩
  · exact (surjective_mulVecLin_iff_linearIndependent_row H).mpr
      (hli₀.comp reidx reidx.injective)

private lemma rank_and_codim_of_surjective {F : Type*} [Field F] {r n : ℕ}
    {H : Matrix (Fin r) (Fin n) F} (hsurj : Function.Surjective H.mulVecLin) :
    r ≤ n ∧ Module.finrank F H.checkedBy + r = n := by
  have hrank : H.rank = r := (surjective_mulVecLin_iff_rank_eq H).mp hsurj
  have hrn : r ≤ n := by
    have h := Matrix.rank_le_card_width H
    rwa [hrank, Fintype.card_fin] at h
  refine ⟨hrn, ?_⟩
  rw [Matrix.finrank_checkedBy, Fintype.card_fin, hrank]; omega

/-- **Padding / length-extension for linear covering codes**: any `[n₀, n₀ - r]_F R` linear
covering code can be extended to an `[n, n - r]_F R` linear covering code whenever `n₀ ≤ n`. -/
theorem exists_isCoveringCode_of_le {F : Type*} [Field F] [Fintype F]
    {n₀ n r R : ℕ} {C₀ : TauCeti.LinearCode F (Fin n₀)}
    (hC₀ : IsCoveringCode C₀ r R) (hle : n₀ ≤ n) :
    ∃ C : TauCeti.LinearCode F (Fin n), IsCoveringCode C r R := by
  classical
  obtain ⟨H₀, hH₀, hsurj₀⟩ := exists_surjective_isParityCheckMatrix hC₀
  let emb : Fin n₀ ↪ Fin n := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  let H : Matrix (Fin r) (Fin n) F :=
    Matrix.of fun i j ↦ if h : j.1 < n₀ then H₀ i ⟨j.1, h⟩ else 0
  have hcol_emb : ∀ j : Fin n₀, H.col (emb j) = H₀.col j := fun j ↦ by
    ext i
    change (if h : j.1 < n₀ then H₀ i ⟨j.1, h⟩ else 0) = H₀ i j
    simp [j.2]
  have hcol_ge : ∀ (j : Fin n), ¬ j.1 < n₀ → H.col j = 0 := fun j hj ↦ by
    ext i; simp [H, hj]
  have hsurj : Function.Surjective H.mulVecLin := fun y ↦ by
    obtain ⟨x₀, hx₀⟩ := hsurj₀ y
    let x : Fin n → F := fun j ↦ if h : j.1 < n₀ then x₀ ⟨j.1, h⟩ else 0
    have hx_emb : ∀ j : Fin n₀, x (emb j) = x₀ j := fun j ↦ by
      change (if h : j.1 < n₀ then x₀ ⟨j.1, h⟩ else 0) = x₀ j
      simp [j.2]
    refine ⟨x, ?_⟩
    rw [Matrix.mulVecLin_apply] at hx₀ ⊢
    rw [mulVec_eq_sum_col] at hx₀ ⊢
    rw [← hx₀]
    have hsub : (Finset.univ.map emb) ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hx_emb j, hcol_emb j]
    · intro j _ hj
      have hge : ¬ j.1 < n₀ := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [x, hge]
  obtain ⟨hrn, hdim⟩ := rank_and_codim_of_surjective hsurj
  have hcov_iff : ∀ k : ℕ,
      TauCeti.coveringRadius (H.checkedBy : Set (Fin n → F)) ≤ k ↔
        TauCeti.coveringRadius (C₀ : Set (Fin n₀ → F)) ≤ k := fun k ↦ by
    rw [isParityCheckMatrix_coveringRadius_le_iff (Matrix.isParityCheckMatrix_checkedBy H) hsurj,
      isParityCheckMatrix_coveringRadius_le_iff hH₀ hsurj₀]
    constructor
    · intro h y
      obtain ⟨s, hs_card, c, hc_out, hsum⟩ := h y
      let s₀ : Finset (Fin n₀) := Finset.univ.filter fun j ↦ emb j ∈ s
      have hs₀_card : s₀.card ≤ k := by
        have hmap : s₀.map emb ⊆ s := fun l hl ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hl
          exact (Finset.mem_filter.mp hj).2
        exact (Finset.card_map emb).symm.trans_le ((Finset.card_le_card hmap).trans hs_card)
      let c₀ : Fin n₀ → F := fun j ↦ c (emb j)
      have hc₀_out : ∀ j ∉ s₀, c₀ j = 0 := fun j hj ↦
        hc_out (emb j) fun hmem ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
      refine ⟨s₀, hs₀_card, c₀, hc₀_out, ?_⟩
      rw [← hsum]
      have hmap_sub : s₀.map emb ⊆ s := fun l hl ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hl
        exact (Finset.mem_filter.mp hj).2
      rw [← Finset.sum_subset hmap_sub]
      · rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hcol_emb j]
      · intro l hl hls₀
        have hge : ¬ l.1 < n₀ := fun hlt ↦ by
          have hemb_l : emb ⟨l.1, hlt⟩ = l := Fin.ext rfl
          exact hls₀ (Finset.mem_map.mpr
            ⟨⟨l.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hemb_l.symm ▸ hl⟩, hemb_l⟩)
        simp [hcol_ge l hge]
    · intro h y
      obtain ⟨s₀, hs₀_card, c₀, hc₀_out, hsum⟩ := h y
      let s : Finset (Fin n) := s₀.map emb
      let c : Fin n → F := fun l ↦ if hl : l.1 < n₀ then c₀ ⟨l.1, hl⟩ else 0
      have hc_emb : ∀ j : Fin n₀, c (emb j) = c₀ j := fun j ↦ by
        change (if hl : j.1 < n₀ then c₀ ⟨j.1, hl⟩ else 0) = c₀ j
        simp [j.2]
      have hc_out : ∀ l ∉ s, c l = 0 := fun l hl ↦ by
        by_cases hlt : l.1 < n₀
        · simp only [c, hlt, ↓reduceDIte]
          exact hc₀_out ⟨l.1, hlt⟩ fun hmem ↦
            hl (Finset.mem_map.mpr ⟨⟨l.1, hlt⟩, hmem, Fin.ext rfl⟩)
        · simp [c, hlt]
      refine ⟨s, (Finset.card_map emb).trans_le hs₀_card, c, hc_out, ?_⟩
      rw [← hsum, Finset.sum_map]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hc_emb j, hcol_emb j]
  have hcov₀_eq : TauCeti.coveringRadius (C₀ : Set (Fin n₀ → F)) = R :=
    (isCoveringCode_iff.mp hC₀).2.2
  refine ⟨H.checkedBy, isCoveringCode_iff.mpr ⟨hrn, hdim, ?_⟩⟩
  have h1 : TauCeti.coveringRadius (H.checkedBy : Set (Fin n → F)) ≤ R :=
    (hcov_iff R).mpr hcov₀_eq.le
  have h2 : R ≤ TauCeti.coveringRadius (H.checkedBy : Set (Fin n → F)) := by
    rw [← hcov₀_eq]
    exact (hcov_iff _).mp le_rfl
  exact le_antisymm h1 h2

/-! ### 3. Construction $QM_1$: $q^m$-concatenating lift of covering codes -/

private def syndromeSplitEquiv (F : Type*) [Field F] {r₀ R m : ℕ}
    (rowEquiv : Fin (r₀ + R * m) ≃ Fin r₀ ⊕ (Fin R × Fin m)) :
    (Fin (r₀ + R * m) → F) ≃ₗ[F] (Fin r₀ → F) × (Fin R → Fin m → F) where
  toFun y := (fun i₀ ↦ y (rowEquiv.symm (Sum.inl i₀)),
    fun u k ↦ y (rowEquiv.symm (Sum.inr (u, k))))
  invFun yz i :=
    match rowEquiv i with
    | Sum.inl i₀ => yz.1 i₀
    | Sum.inr (u, k) => yz.2 u k
  left_inv y := by
    ext i; dsimp
    cases h : rowEquiv i with
    | inl i₀ => simpa using congrArg y (rowEquiv.symm_apply_eq.mpr h.symm)
    | inr uk =>
      rcases uk with ⟨u, k⟩
      simpa using congrArg y (rowEquiv.symm_apply_eq.mpr h.symm)
  right_inv yz := by
    rcases yz with ⟨y₀, z⟩
    ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma span_range_single_eq_top (F : Type*) [Field F] (R : ℕ) :
    Submodule.span F (Set.range fun u : Fin R ↦ (Pi.single u (1 : F) : Fin R → F)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  have hf : f = ∑ u : Fin R, f u • Pi.single u (1 : F) := by
    ext u; simp [Finset.sum_apply, Pi.single_apply]
  rw [hf]
  exact sum_mem fun u _ ↦ Submodule.smul_mem _ (f u) (Submodule.subset_span ⟨u, rfl⟩)

private lemma exists_basis_extension_vandermonde {F : Type*} [Field F]
    {R n₀ : ℕ} {pts : Fin n₀ ↪ PG F 1} {s : Finset (Fin n₀)} (hs : s.card ≤ R)
    {c₀ : Fin n₀ → F} (hc₀ : ∀ j ∈ s, c₀ j ≠ 0) :
    ∃ (I : Finset (Fin R)),
      s.card + I.card = R ∧
      ∀ z : Fin R → F, ∃ (a : s → F) (b : I → F),
        z = (∑ j : s, a j • (c₀ j.1 • homogVandermonde R (pts j.1))) +
          ∑ u : I, b u • Pi.single u.1 (1 : F) := by
  classical
  let v : s → (Fin R → F) := fun j ↦ c₀ j.1 • homogVandermonde R (pts j.1)
  let std : Fin R → (Fin R → F) := fun u ↦ Pi.single u (1 : F)
  let f : s ⊕ Fin R → (Fin R → F) := Sum.elim v std
  have hv_li : LinearIndependent F v := by
    have hinj : Function.Injective (fun j : s ↦ pts j.1) :=
      pts.injective.comp Subtype.val_injective
    have hli₀ := linearIndependent_homogVandermonde hinj (by simpa using hs)
    rw [Fintype.linearIndependent_iff] at hli₀ ⊢
    intro g hg j
    have hg' : ∑ i : s, (g i * c₀ i.1) • homogVandermonde R (pts i.1) = 0 := by
      simpa [v, mul_smul] using hg
    exact (mul_eq_zero.mp (hli₀ _ hg' j)).resolve_right (hc₀ j.1 j.2)
  let A : Set (s ⊕ Fin R) := Set.range Sum.inl
  have hA_li : LinearIndepOn F f A := by
    rw [LinearIndepOn]
    let eqA : s ≃ A := Equiv.ofInjective Sum.inl Sum.inl_injective
    have hcomp : (fun x : A ↦ f x.1) ∘ eqA = v := by ext j; rfl
    exact (linearIndependent_equiv eqA).mp (by rwa [hcomp])
  obtain ⟨B, -, hAB, hspan, hB_li⟩ :=
    exists_linearIndepOn_extension hA_li (Set.subset_univ A)
  have hB_top : Submodule.span F (Set.range fun x : B ↦ f x.1) = ⊤ := by
    have himg : f '' B = Set.range fun x : B ↦ f x.1 := by ext y; simp
    rw [← himg, eq_top_iff, ← span_range_single_eq_top F R, Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    exact hspan ⟨Sum.inr u, Set.mem_univ _, rfl⟩
  let basisB : Module.Basis B F (Fin R → F) := Module.Basis.mk hB_li hB_top.ge
  let B_fin : Finset (s ⊕ Fin R) := B.toFinset
  have hB_card : B_fin.card = R := by
    have h1 : Fintype.card B = Module.finrank F (Fin R → F) :=
      (Module.finrank_eq_card_basis basisB).symm
    rw [Module.finrank_fin_fun] at h1
    simpa [B_fin] using h1
  let I : Finset (Fin R) := Finset.univ.filter fun u ↦ Sum.inr u ∈ B_fin
  have hcard_eq : s.card + I.card = R := by
    let inlEmb : s ↪ s ⊕ Fin R := ⟨Sum.inl, Sum.inl_injective⟩
    let inrEmb : Fin R ↪ s ⊕ Fin R := ⟨Sum.inr, Sum.inr_injective⟩
    have hpart : B_fin = Finset.univ.map inlEmb ∪ I.map inrEmb := by
      ext x; cases x with
      | inl j =>
        have hjB : Sum.inl j ∈ B_fin := Set.mem_toFinset.mpr (hAB ⟨j, rfl⟩)
        simp [hjB, inlEmb]
      | inr u =>
        simp [I, inlEmb, inrEmb]
    have hdisj : Disjoint (Finset.univ.map inlEmb) (I.map inrEmb) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨u, _, hju⟩ := Finset.mem_map.mp hx₂
      exact Sum.inr_ne_inl hju
    have hsum_B : B_fin.card = s.card + I.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_univ, Fintype.card_coe]
    exact hsum_B.symm.trans hB_card
  refine ⟨I, hcard_eq, fun z ↦ ?_⟩
  let a : s → F := fun j ↦ basisB.repr z ⟨Sum.inl j, hAB ⟨j, rfl⟩⟩
  let b : I → F := fun u ↦
    basisB.repr z ⟨Sum.inr u.1, Set.mem_toFinset.mp (Finset.mem_filter.mp u.2).2⟩
  refine ⟨a, b, ?_⟩
  have hrepr := (basisB.sum_repr z).symm
  rw [hrepr]
  let inlB : s ↪ B := ⟨fun j ↦ ⟨Sum.inl j, hAB ⟨j, rfl⟩⟩,
    fun j₁ j₂ h ↦ Sum.inl_injective (congrArg Subtype.val h)⟩
  let inrB : I ↪ B :=
    ⟨fun u ↦ ⟨Sum.inr u.1, Set.mem_toFinset.mp (Finset.mem_filter.mp u.2).2⟩,
      fun u₁ u₂ h ↦ Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))⟩
  have huniv : (Finset.univ : Finset B) = Finset.univ.map inlB ∪ Finset.univ.map inrB := by
    symm
    refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
    rcases x with ⟨j | u, hx⟩
    · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    · have huI : u ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Set.mem_toFinset.mpr hx⟩
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨u, huI⟩, Finset.mem_univ _, rfl⟩)
  have hdisj : Disjoint (Finset.univ.map inlB) (Finset.univ.map inrB) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨u, _, hju⟩ := Finset.mem_map.mp hx₂
    exact Sum.inr_ne_inl (congrArg Subtype.val hju)
  rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : basisB ⟨Sum.inl j, hAB ⟨j, rfl⟩⟩ = v j :=
      Module.Basis.mk_apply hB_li hB_top.ge _
    exact congrArg _ hbj
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hbu :
        basisB ⟨Sum.inr u.1, Set.mem_toFinset.mp (Finset.mem_filter.mp u.2).2⟩ = std u.1 :=
      Module.Basis.mk_apply hB_li hB_top.ge _
    exact congrArg _ hbu

private lemma prod_sum_mk {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α) (g : ι → β) :
    (∑ i ∈ s, (f i, g i)) = (∑ i ∈ s, f i, ∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma fst_sum_apply {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    (s : Finset ι) (f : ι → α × β) :
    (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := by
  simpa using congrArg Prod.fst (prod_sum_mk s (fun i ↦ (f i).1) (fun i ↦ (f i).2))

/-- **Sharp $q^m$-concatenating lift ($QM_1$)**: given an `[n₀, n₀ - r₀]_F R` linear covering code
over a finite field `F` (`q := Fintype.card F`) with `n₀ ≤ q + 1` and `1 ≤ m`, there exists an
`[n', n' - (r₀ + R * m)]_F R` linear covering code of length
`n' = n₀ * q ^ m + R * theta (m - 1) q`. -/
theorem exists_isCoveringCode_qm1_sharp {F : Type*} [Field F] [Fintype F]
    {n₀ r₀ R m : ℕ} (hm : 1 ≤ m) (hn₀ : n₀ ≤ Fintype.card F + 1)
    {C₀ : TauCeti.LinearCode F (Fin n₀)} (hC₀ : IsCoveringCode C₀ r₀ R) :
    ∃ C : TauCeti.LinearCode F
        (Fin (n₀ * Fintype.card F ^ m + R * theta (m - 1) (Fintype.card F))),
      IsCoveringCode C (r₀ + R * m) R := by
  classical
  rcases eq_or_lt_of_le (Nat.zero_le R) with rfl | hR
  · have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hpow : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m (Fintype.card F) hq1
    have hle : n₀ ≤ n₀ * Fintype.card F ^ m + 0 * theta (m - 1) (Fintype.card F) := by
      simpa using Nat.mul_le_mul_left n₀ hpow
    simpa only [zero_mul, add_zero] using exists_isCoveringCode_of_le hC₀ hle
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    change ∃ C : TauCeti.LinearCode F
        (Fin (n₀ * Fintype.card F ^ (m' + 1) + R * theta m' (Fintype.card F))),
      IsCoveringCode C (r₀ + R * (m' + 1)) R
    have hcov₀_eq : TauCeti.coveringRadius (C₀ : Set (Fin n₀ → F)) = R :=
      (isCoveringCode_iff.mp hC₀).2.2
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hcard_pg1 : Fintype.card (PG F 1) = Fintype.card F + 1 := by
      rw [card_PG_eq_theta F 1, theta_one hq2]
    have hpts_ne : Nonempty (Fin n₀ ↪ PG F 1) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, hcard_pg1]; exact hn₀)
    obtain ⟨pts⟩ := hpts_ne
    obtain ⟨H₀, hH₀, hsurj₀⟩ := exists_surjective_isParityCheckMatrix hC₀
    let W := Fin (m' + 1) → F
    let ColIdx := (Fin n₀ × W) ⊕ (Fin R × PG F m')
    let n := n₀ * Fintype.card F ^ (m' + 1) + R * theta m' (Fintype.card F)
    let r := r₀ + R * (m' + 1)
    have hcol_card : Fintype.card (Fin n) = Fintype.card ColIdx := by
      simp [ColIdx, W, n, card_PG_eq_theta]
    have hrow_card : Fintype.card (Fin r) = Fintype.card (Fin r₀ ⊕ (Fin R × Fin (m' + 1))) := by
      simp [r]
    let colEquiv : Fin n ≃ ColIdx := Fintype.equivOfCardEq hcol_card
    let rowEquiv : Fin r ≃ Fin r₀ ⊕ (Fin R × Fin (m' + 1)) := Fintype.equivOfCardEq hrow_card
    let synEquiv := syndromeSplitEquiv F rowEquiv
    let synCol : ColIdx → (Fin r₀ → F) × (Fin R → W)
      | Sum.inl (j, w) => (H₀.col j, fun u ↦ homogVandermonde R (pts j) u • w)
      | Sum.inr (u, Q) => (0, Pi.single u Q.rep)
    let H : Matrix (Fin r) (Fin n) F :=
      Matrix.of fun i l ↦ synEquiv.symm (synCol (colEquiv l)) i
    have hH_col : ∀ l : Fin n, H.col l = synEquiv.symm (synCol (colEquiv l)) := fun _ ↦ rfl
    have hcomb_R : ∀ y : Fin r → F, ∃ s : Finset (Fin n), s.card ≤ R ∧
        ∃ c : Fin n → F, (∀ l ∉ s, c l = 0) ∧ ∑ l ∈ s, c l • H.col l = y := by
      intro y
      let y₀ : Fin r₀ → F := (synEquiv y).1
      let z : Fin R → W := (synEquiv y).2
      have hcov₀ : TauCeti.coveringRadius (C₀ : Set (Fin n₀ → F)) ≤ R := hcov₀_eq.le
      obtain ⟨s₀, hs₀_card, c₀, _, hy₀_sum⟩ :=
        (isParityCheckMatrix_coveringRadius_le_iff hH₀ hsurj₀).mp hcov₀ y₀
      let s₁ : Finset (Fin n₀) := s₀.filter fun j ↦ c₀ j ≠ 0
      have hs₁_card : s₁.card ≤ R := (Finset.card_filter_le _ _).trans hs₀_card
      have hc₀_ne : ∀ j ∈ s₁, c₀ j ≠ 0 := fun j hj ↦ (Finset.mem_filter.mp hj).2
      have hy₀ : ∑ j ∈ s₁, c₀ j • H₀.col j = y₀ := by
        rw [← hy₀_sum]
        exact Finset.sum_subset (Finset.filter_subset _ s₀) fun j hjs₀ hjs₁ ↦ by
          have hj0 : c₀ j = 0 := by simpa [s₁, hjs₀] using hjs₁
          simp [hj0]
      obtain ⟨I, hcard_sI, hspan_z⟩ :=
        exists_basis_extension_vandermonde (pts := pts) hs₁_card hc₀_ne
      have hcoord : ∀ k : Fin (m' + 1), ∃ (a : s₁ → F) (b : I → F),
          (fun u : Fin R ↦ z u k) =
            (∑ j : s₁, a j • (c₀ j.1 • homogVandermonde R (pts j.1))) +
              ∑ u : I, b u • Pi.single u.1 (1 : F) :=
        fun k ↦ hspan_z (fun u ↦ z u k)
      choose aCoeff bCoeff hCoeff using hcoord
      let w : s₁ → W := fun j k ↦ aCoeff k j
      let w' : I → W := fun u k ↦ bCoeff k u
      have hz_eq : z = (∑ j : s₁, c₀ j.1 • fun u ↦ homogVandermonde R (pts j.1) u • w j) +
          ∑ u : I, Pi.single u.1 (w' u) := by
        ext u₀ k
        have hk := congrFun (hCoeff k) u₀
        simp only [W, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply] at hk ⊢
        rw [hk]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases heq : u₀ = u.1 <;> simp [W, heq, w']
      let inlCol : s₁ ↪ ColIdx :=
        ⟨fun j ↦ Sum.inl (j.1, w j), fun j₁ j₂ h ↦
          Subtype.ext (Prod.ext_iff.mp (Sum.inl.inj h)).1⟩
      let I' : Finset I := Finset.univ.filter fun u : I ↦ w' u ≠ 0
      have hw'_ne : ∀ u ∈ I', w' u ≠ 0 := fun u hu ↦ (Finset.mem_filter.mp hu).2
      let Qpt : (u : I) → u ∈ I' → PG F m' := fun u hu ↦
        Projectivization.mk F (w' u) (hw'_ne u hu)
      have hQ_scalar : ∀ u : I', ∃ d : F, d • (Qpt u.1 u.2).rep = w' u.1 := fun u ↦ by
        obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (w' u.1) (hw'_ne u.1 u.2)
        refine ⟨((a⁻¹ : Fˣ) : F), ?_⟩
        change a⁻¹ • (Qpt u.1 u.2).rep = w' u.1
        rw [show (Qpt u.1 u.2).rep = a • w' u.1 from ha.symm, inv_smul_smul]
      choose dCoeff hdCoeff using hQ_scalar
      let inrCol : I' ↪ ColIdx :=
        ⟨fun u ↦ Sum.inr (u.1.1, Qpt u.1 u.2), fun u₁ u₂ h ↦
          Subtype.ext (Subtype.ext (Prod.ext_iff.mp (Sum.inr.inj h)).1)⟩
      let S₁ : Finset ColIdx := Finset.univ.map inlCol
      let S₂ : Finset ColIdx := Finset.univ.map inrCol
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx₁
        obtain ⟨u, _, hju⟩ := Finset.mem_map.mp hx₂
        exact Sum.inr_ne_inl hju
      let S : Finset ColIdx := S₁ ∪ S₂
      have hS_card : S.card ≤ R := by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
          Finset.card_univ, Fintype.card_coe, Finset.card_univ, Fintype.card_coe]
        have hI'_le : I'.card ≤ I.card :=
          (Finset.card_le_univ I').trans_eq (Fintype.card_coe I)
        omega
      let coeffCol : ColIdx → F := fun x ↦
        if hx₁ : x ∈ S₁ then c₀ (Finset.mem_map.mp hx₁).choose.1
        else if hx₂ : x ∈ S₂ then dCoeff (Finset.mem_map.mp hx₂).choose
        else 0
      have hS₁_sum : ∑ x ∈ S₁, coeffCol x • synCol x =
          (y₀, ∑ j : s₁, c₀ j.1 • fun u ↦ homogVandermonde R (pts j.1) u • w j) := by
        rw [Finset.sum_map]
        have hterm : ∀ j : s₁, coeffCol (inlCol j) • synCol (inlCol j) =
            (c₀ j.1 • H₀.col j.1,
              c₀ j.1 • fun u ↦ homogVandermonde R (pts j.1) u • w j) := fun j ↦ by
          have hjmem : inlCol j ∈ S₁ := Finset.mem_map_of_mem inlCol (Finset.mem_univ j)
          have hchoose : (Finset.mem_map.mp hjmem).choose = j :=
            inlCol.injective (Finset.mem_map.mp hjmem).choose_spec.2
          have hc_eq : coeffCol (inlCol j) = c₀ j.1 := by
            simp only [coeffCol, hjmem, ↓reduceDIte, hchoose]
          rw [hc_eq]; rfl
        simp_rw [hterm, prod_sum_mk]
        congr 1
        rw [← hy₀, ← Finset.sum_coe_sort s₁]
      have hS₂_sum : ∑ x ∈ S₂, coeffCol x • synCol x =
          (0, ∑ u : I, Pi.single u.1 (w' u)) := by
        rw [Finset.sum_map]
        have hterm : ∀ u : I', coeffCol (inrCol u) • synCol (inrCol u) =
            ((0 : Fin r₀ → F), Pi.single u.1.1 (w' u.1)) := fun u ↦ by
          have humem : inrCol u ∈ S₂ := Finset.mem_map_of_mem inrCol (Finset.mem_univ u)
          have hnot₁ : inrCol u ∉ S₁ := Finset.disjoint_right.mp hdisj humem
          have hchoose : (Finset.mem_map.mp humem).choose = u :=
            inrCol.injective (Finset.mem_map.mp humem).choose_spec.2
          have hc_eq : coeffCol (inrCol u) = dCoeff u := by
            simp only [coeffCol, hnot₁, humem, ↓reduceDIte, hchoose]
          have hsyn_eq : synCol (inrCol u) = (0, Pi.single u.1.1 (Qpt u.1 u.2).rep) := rfl
          rw [hc_eq, hsyn_eq, Prod.smul_mk, smul_zero]
          congr 1
          ext u₀ k
          by_cases heq : u₀ = u.1.1
          · subst heq
            have hd := congrFun (hdCoeff u) k
            simpa [W] using hd
          · simp [W, Pi.single_eq_of_ne heq]
        simp_rw [hterm, prod_sum_mk]
        congr 1
        · simp
        · have hcoe : (∑ i : I', (Pi.single i.1.1 (w' i.1) : Fin R → W)) =
              ∑ u ∈ I', (Pi.single u.1 (w' u) : Fin R → W) :=
            Finset.sum_coe_sort I' (fun u : I ↦ (Pi.single u.1 (w' u) : Fin R → W))
          rw [hcoe]
          exact Finset.sum_subset (Finset.subset_univ I') fun u _ hu ↦ by
            have hw0 : w' u = 0 := by simpa [I'] using hu
            simp [hw0]
      have hS_sum : ∑ x ∈ S, coeffCol x • synCol x = synEquiv y := by
        rw [Finset.sum_union hdisj, hS₁_sum, hS₂_sum, Prod.mk_add_mk, add_zero, ← hz_eq]
      let s : Finset (Fin n) := S.map colEquiv.symm.toEmbedding
      let c : Fin n → F := fun l ↦ if colEquiv l ∈ S then coeffCol (colEquiv l) else 0
      have hc_out : ∀ l ∉ s, c l = 0 := fun l hl ↦ by
        have hnotS : colEquiv l ∉ S := fun hmem ↦
          hl (Finset.mem_map.mpr ⟨colEquiv l, hmem, colEquiv.symm_apply_apply l⟩)
        simp [c, hnotS]
      refine ⟨s, (Finset.card_map _).trans_le hS_card, c, hc_out, ?_⟩
      apply synEquiv.injective
      rw [map_sum]
      have hsum_eq : ∑ l ∈ s, synEquiv (c l • H.col l) = ∑ x ∈ S, coeffCol x • synCol x := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun x hx ↦ by
          simp [c, hx, hH_col]
      rw [hsum_eq, hS_sum]
    have hsurj : Function.Surjective H.mulVecLin := fun y ↦ by
      obtain ⟨s, _, c, hc_out, hsum⟩ := hcomb_R y
      refine ⟨c, ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_eq_sum_col, ← hsum]
      exact (Finset.sum_subset (Finset.subset_univ s) fun l _ hl ↦ by simp [hc_out l hl]).symm
    obtain ⟨hrn, hdim⟩ := rank_and_codim_of_surjective hsurj
    have hcov_le : TauCeti.coveringRadius (H.checkedBy : Set (Fin n → F)) ≤ R :=
      (isParityCheckMatrix_coveringRadius_le_iff
        (Matrix.isParityCheckMatrix_checkedBy H) hsurj).mpr hcomb_R
    refine ⟨H.checkedBy, isCoveringCode_iff.mpr ⟨hrn, hdim, le_antisymm hcov_le ?_⟩⟩
    by_contra hlt; push Not at hlt
    have hle_sub : TauCeti.coveringRadius (H.checkedBy : Set (Fin n → F)) ≤ R - 1 := by omega
    rw [isParityCheckMatrix_coveringRadius_le_iff
      (Matrix.isParityCheckMatrix_checkedBy H) hsurj] at hle_sub
    have hC₀_sub : TauCeti.coveringRadius (C₀ : Set (Fin n₀ → F)) ≤ R - 1 := by
      rw [isParityCheckMatrix_coveringRadius_le_iff hH₀ hsurj₀]
      intro y₀
      obtain ⟨s, hs_card, c, _, hsum⟩ := hle_sub (synEquiv.symm (y₀, 0))
      have hfst : ∑ l ∈ s, c l • (synCol (colEquiv l)).1 = y₀ := by
        have h1 : (∑ l ∈ s, c l • synCol (colEquiv l)).1 = y₀ := by
          simpa [map_sum, hH_col] using congrArg (fun v ↦ (synEquiv v).1) hsum
        rwa [fst_sum_apply] at h1
      let partSet : Fin n → Finset (Fin n₀) := fun l ↦
        match colEquiv l with
        | Sum.inl (j, _) => {j}
        | Sum.inr _ => ∅
      let s₀ : Finset (Fin n₀) := s.biUnion partSet
      have hs₀_card : s₀.card ≤ R - 1 := by
        refine Finset.card_biUnion_le.trans ?_
        have h1 : ∑ l ∈ s, (partSet l).card ≤ ∑ _l ∈ s, 1 := Finset.sum_le_sum fun l _ ↦ by
          dsimp [partSet]; cases colEquiv l <;> simp
        exact (h1.trans_eq (by simp)).trans hs_card
      let c₀ : Fin n₀ → F := fun j ↦
        ∑ l ∈ s, match colEquiv l with
          | Sum.inl (j', _) => if j' = j then c l else 0
          | Sum.inr _ => 0
      have hc₀_out : ∀ j ∉ s₀, c₀ j = 0 := fun j hj ↦ by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        cases hcol : colEquiv l with
        | inl jw =>
          rcases jw with ⟨j', w⟩
          have hj's₀ : j' ∈ s₀ := Finset.mem_biUnion.mpr
            ⟨l, hl, by simp [partSet, hcol]⟩
          have hne : j' ≠ j := fun heq ↦ hj (heq ▸ hj's₀)
          simp [hne]
        | inr _ => rfl
      refine ⟨s₀, hs₀_card, c₀, hc₀_out, ?_⟩
      have htot : ∑ j ∈ s₀, c₀ j • H₀.col j = ∑ j : Fin n₀, c₀ j • H₀.col j :=
        Finset.sum_subset (Finset.subset_univ s₀) fun j _ hj ↦ by simp [hc₀_out j hj]
      rw [htot, ← hfst]
      simp only [c₀, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      cases hcol : colEquiv l with
      | inl jw =>
        rcases jw with ⟨j', w⟩
        simp [synCol, ite_smul]
      | inr uQ =>
        rcases uQ with ⟨u, Q⟩
        simp [synCol]
    omega

/-- **$q^m$-concatenating lift ($QM_1$)** at projective length `n₀ * q ^ m + R * theta m q`: given
an `[n₀, n₀ - r₀]_F R` linear covering code over a finite field `F` (`q := Fintype.card F`) with
`n₀ ≤ q + 1` and `1 ≤ m`, there exists an `[n, n - (r₀ + R * m)]_F R` linear covering code of
length `n = n₀ * q ^ m + R * theta m q`. -/
theorem exists_isCoveringCode_qm1 {F : Type*} [Field F] [Fintype F]
    {n₀ r₀ R m : ℕ} (hm : 1 ≤ m) (hn₀ : n₀ ≤ Fintype.card F + 1)
    {C₀ : TauCeti.LinearCode F (Fin n₀)} (hC₀ : IsCoveringCode C₀ r₀ R) :
    ∃ C : TauCeti.LinearCode F
        (Fin (n₀ * Fintype.card F ^ m + R * theta m (Fintype.card F))),
      IsCoveringCode C (r₀ + R * m) R := by
  obtain ⟨C', hC'⟩ := exists_isCoveringCode_qm1_sharp hm hn₀ hC₀
  have htheta : theta (m - 1) (Fintype.card F) ≤ theta m (Fintype.card F) :=
    theta_mono_left Fintype.one_lt_card (Nat.sub_le m 1)
  exact exists_isCoveringCode_of_le hC' (by gcongr)

/-- Uniform `m : ℕ` form of Construction $QM_1$: for any `[n₀, n₀ - r₀]_F R` linear covering code
with `n₀ ≤ q + 1` (`q := Fintype.card F`) and any `m : ℕ` (including `m = 0`), there exists an
`[n, n - (r₀ + R * m)]_F R` linear covering code of length
`n = n₀ * q ^ m + R * ((q ^ m - 1) / (q - 1))`. -/
theorem exists_isCoveringCode_qm1_nat {F : Type*} [Field F] [Fintype F]
    {n₀ r₀ R : ℕ} (hn₀ : n₀ ≤ Fintype.card F + 1)
    {C₀ : TauCeti.LinearCode F (Fin n₀)} (hC₀ : IsCoveringCode C₀ r₀ R) (m : ℕ) :
    ∃ C : TauCeti.LinearCode F
        (Fin (n₀ * Fintype.card F ^ m +
          R * ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)))),
      IsCoveringCode C (r₀ + R * m) R := by
  rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
  · have hle :
        n₀ ≤ n₀ * Fintype.card F ^ 0 + R * ((Fintype.card F ^ 0 - 1) / (Fintype.card F - 1)) := by
      simp
    simpa only [mul_zero, add_zero] using exists_isCoveringCode_of_le hC₀ hle
  · obtain ⟨C, hC⟩ := exists_isCoveringCode_qm1_sharp hm hn₀ hC₀
    have htheta : theta (m - 1) (Fintype.card F) =
        (Fintype.card F ^ m - 1) / (Fintype.card F - 1) := by
      rw [theta_def, Nat.sub_add_cancel hm]
    exact exists_isCoveringCode_of_le hC (by rw [htheta])

/-! ### 4. Upper bounds on `lengthFun` and `qLengthFun` -/

/-- Any `[n₀, n₀ - r₀]_F R` linear covering code with `n₀ ≤ q + 1` (`q := Fintype.card F`) yields
the upper bound `lengthFun F (r₀ + R * m) R ≤ n₀ * q ^ m + R * ((q ^ m - 1) / (q - 1))` for all
`m : ℕ`. -/
theorem lengthFun_add_mul_le_of_isCoveringCode {F : Type*} [Field F] [Fintype F]
    {n₀ r₀ R : ℕ} (hn₀ : n₀ ≤ Fintype.card F + 1)
    {C₀ : TauCeti.LinearCode F (Fin n₀)} (hC₀ : IsCoveringCode C₀ r₀ R) (m : ℕ) :
    lengthFun F (r₀ + R * m) R ≤
      n₀ * Fintype.card F ^ m + R * ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)) := by
  obtain ⟨C, hC⟩ := exists_isCoveringCode_qm1_nat hn₀ hC₀ m
  exact lengthFun_le hC

/-- **Length-function $QM_1$ inequality**: over any finite field `F` (`q := Fintype.card F`), if
`1 ≤ R ≤ r₀` and `lengthFun F r₀ R ≤ q + 1`, then for every `m : ℕ`,
`lengthFun F (r₀ + R * m) R ≤ lengthFun F r₀ R * q ^ m + R * ((q ^ m - 1) / (q - 1))`. -/
theorem lengthFun_add_mul_le {F : Type*} [Field F] [Fintype F]
    {r₀ R : ℕ} (hR : 1 ≤ R) (hr₀ : R ≤ r₀)
    (hlen : lengthFun F r₀ R ≤ Fintype.card F + 1) (m : ℕ) :
    lengthFun F (r₀ + R * m) R ≤
      lengthFun F r₀ R * Fintype.card F ^ m +
        R * ((Fintype.card F ^ m - 1) / (Fintype.card F - 1)) := by
  obtain ⟨C₀, hC₀⟩ := exists_isCoveringCode_lengthFun F hR hr₀
  exact lengthFun_add_mul_le_of_isCoveringCode hlen hC₀ m

/-- Sharp `theta (m - 1)` form of the $QM_1$ length-function bound for `1 ≤ m`. -/
theorem lengthFun_add_mul_le_theta_sub_one {F : Type*} [Field F] [Fintype F]
    {r₀ R m : ℕ} (hR : 1 ≤ R) (hr₀ : R ≤ r₀) (hm : 1 ≤ m)
    (hlen : lengthFun F r₀ R ≤ Fintype.card F + 1) :
    lengthFun F (r₀ + R * m) R ≤
      lengthFun F r₀ R * Fintype.card F ^ m + R * theta (m - 1) (Fintype.card F) := by
  rw [theta_def, Nat.sub_add_cancel hm]
  exact lengthFun_add_mul_le hR hr₀ hlen m

/-- Projective `theta m` form of the $QM_1$ length-function bound for `1 ≤ m`. -/
theorem lengthFun_add_mul_le_theta {F : Type*} [Field F] [Fintype F]
    {r₀ R m : ℕ} (hR : 1 ≤ R) (hr₀ : R ≤ r₀) (hm : 1 ≤ m)
    (hlen : lengthFun F r₀ R ≤ Fintype.card F + 1) :
    lengthFun F (r₀ + R * m) R ≤
      lengthFun F r₀ R * Fintype.card F ^ m + R * theta m (Fintype.card F) := by
  refine (lengthFun_add_mul_le_theta_sub_one hR hr₀ hm hlen).trans ?_
  have htheta : theta (m - 1) (Fintype.card F) ≤ theta m (Fintype.card F) :=
    theta_mono_left Fintype.one_lt_card (Nat.sub_le m 1)
  gcongr

/-- Prime-power indexed $QM_1$ inequality for `qLengthFun` across all `m : ℕ`. -/
theorem qLengthFun_add_mul_le {q r₀ R : ℕ} (hq : IsPrimePow q)
    (hR : 1 ≤ R) (hr₀ : R ≤ r₀) (hlen : qLengthFun q r₀ R ≤ q + 1) (m : ℕ) :
    qLengthFun q (r₀ + R * m) R ≤
      qLengthFun q r₀ R * q ^ m + R * ((q ^ m - 1) / (q - 1)) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcard : p ^ k = Fintype.card (GaloisField p k) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  rw [hcard, qLengthFun_eq_lengthFun] at hlen ⊢
  rw [qLengthFun_eq_lengthFun]
  exact lengthFun_add_mul_le hR hr₀ hlen m

/-- Prime-power indexed sharp `theta (m - 1)` $QM_1$ bound for `qLengthFun` when `1 ≤ m`. -/
theorem qLengthFun_add_mul_le_theta_sub_one {q r₀ R m : ℕ} (hq : IsPrimePow q)
    (hR : 1 ≤ R) (hr₀ : R ≤ r₀) (hm : 1 ≤ m) (hlen : qLengthFun q r₀ R ≤ q + 1) :
    qLengthFun q (r₀ + R * m) R ≤
      qLengthFun q r₀ R * q ^ m + R * theta (m - 1) q := by
  rw [theta_def, Nat.sub_add_cancel hm]
  exact qLengthFun_add_mul_le hq hR hr₀ hlen m

/-- Prime-power indexed `theta m` $QM_1$ bound for `qLengthFun` when `1 ≤ m`. -/
theorem qLengthFun_add_mul_le_theta {q r₀ R m : ℕ} (hq : IsPrimePow q)
    (hR : 1 ≤ R) (hr₀ : R ≤ r₀) (hm : 1 ≤ m) (hlen : qLengthFun q r₀ R ≤ q + 1) :
    qLengthFun q (r₀ + R * m) R ≤
      qLengthFun q r₀ R * q ^ m + R * theta m q := by
  refine (qLengthFun_add_mul_le_theta_sub_one hq hR hr₀ hm hlen).trans ?_
  have htheta : theta (m - 1) q ≤ theta m q :=
    theta_mono_left hq.two_le (Nat.sub_le m 1)
  gcongr

/-! ### 5. Concrete non-vacuity witnesses (`ZMod 2` and `ZMod 3`) -/

private lemma zmod_three_eq_pair {a b c : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a = b ∨ a = c ∨ b = c := by
  revert a b c; decide

/-- Concrete `[4, 1]_3 2` linear covering code over `ZMod 3`: satisfies the boundary hypothesis
`n₀ = 4 = Fintype.card (ZMod 3) + 1` at `R = 2` and `r₀ = R + 1 = 3` and is nontrivial as a
module. -/
theorem exists_nontrivial_coveringCode_zmod_three_four :
    ∃ C₀ : TauCeti.LinearCode (ZMod 3) (Fin 4),
      Nontrivial C₀ ∧ IsCoveringCode C₀ 3 2 := by
  let H₀ : Matrix (Fin 3) (Fin 4) (ZMod 3) :=
    Matrix.of fun i j ↦ if j.1 < 3 then (if i.1 = j.1 then 1 else 0) else 1
  have hcol0 : H₀.col 0 = ![1, 0, 0] := by ext i; fin_cases i <;> rfl
  have hcol1 : H₀.col 1 = ![0, 1, 0] := by ext i; fin_cases i <;> rfl
  have hcol2 : H₀.col 2 = ![0, 0, 1] := by ext i; fin_cases i <;> rfl
  have hcol3 : H₀.col 3 = ![1, 1, 1] := by ext i; fin_cases i <;> rfl
  have hsurj : Function.Surjective H₀.mulVecLin := fun y ↦ by
    refine ⟨![y 0, y 1, y 2, 0], ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, H₀,
      Matrix.of_apply]
    fin_cases i <;> simp
  obtain ⟨hrn, hdim⟩ := rank_and_codim_of_surjective hsurj
  have hdec : ZMod.decidableEq 3 = Classical.decEq (ZMod 3) := Subsingleton.elim _ _
  have hcov_le : TauCeti.coveringRadius (H₀.checkedBy : Set (Fin 4 → ZMod 3)) ≤ 2 := by
    rw [hdec, isParityCheckMatrix_coveringRadius_le_iff
      (Matrix.isParityCheckMatrix_checkedBy H₀) hsurj]
    intro y
    by_cases hy0 : y 0 = 0
    · refine ⟨{1, 2}, by decide, ![0, y 1, y 2, 0], ?_, ?_⟩
      · intro j hj; fin_cases j <;> simp at hj ⊢
      · rw [Finset.sum_pair (by decide)]
        ext i; fin_cases i <;> simp [hy0, hcol1, hcol2]
    · by_cases hy1 : y 1 = 0
      · refine ⟨{0, 2}, by decide, ![y 0, 0, y 2, 0], ?_, ?_⟩
        · intro j hj; fin_cases j <;> simp at hj ⊢
        · rw [Finset.sum_pair (by decide)]
          ext i; fin_cases i <;> simp [hy1, hcol0, hcol2]
      · by_cases hy2 : y 2 = 0
        · refine ⟨{0, 1}, by decide, ![y 0, y 1, 0, 0], ?_, ?_⟩
          · intro j hj; fin_cases j <;> simp at hj ⊢
          · rw [Finset.sum_pair (by decide)]
            ext i; fin_cases i <;> simp [hy2, hcol0, hcol1]
        · rcases zmod_three_eq_pair hy0 hy1 hy2 with h01 | h02 | h12
          · refine ⟨{2, 3}, by decide, ![0, 0, y 2 - y 0, y 0], ?_, ?_⟩
            · intro j hj; fin_cases j <;> simp at hj ⊢
            · rw [Finset.sum_pair (by decide)]
              ext i; fin_cases i <;> simp [h01, hcol2, hcol3]
          · refine ⟨{1, 3}, by decide, ![0, y 1 - y 0, 0, y 0], ?_, ?_⟩
            · intro j hj; fin_cases j <;> simp at hj ⊢
            · rw [Finset.sum_pair (by decide)]
              ext i; fin_cases i <;> simp [h02, hcol1, hcol3]
          · refine ⟨{0, 3}, by decide, ![y 0 - y 1, 0, 0, y 1], ?_, ?_⟩
            · intro j hj; fin_cases j <;> simp at hj ⊢
            · rw [Finset.sum_pair (by decide)]
              ext i; fin_cases i <;> simp [h12, hcol0, hcol3]
  have hcov_not_one : ¬ TauCeti.coveringRadius (H₀.checkedBy : Set (Fin 4 → ZMod 3)) ≤ 1 := by
    rw [hdec, isParityCheckMatrix_coveringRadius_le_iff
      (Matrix.isParityCheckMatrix_checkedBy H₀) hsurj]
    intro h
    obtain ⟨s, hs, c, _, hsum⟩ := h ![1, 1, 2]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with hs0 | hs1
    · rw [Finset.card_eq_zero.mp hs0, Finset.sum_empty] at hsum
      have h0 := congrFun hsum 0
      simp at h0
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs1
      rw [Finset.sum_singleton] at hsum
      fin_cases j
      · have h1 := congrFun hsum 1; simp [hcol0] at h1
      · have h0 := congrFun hsum 0; simp [hcol1] at h0
      · have h0 := congrFun hsum 0; simp [hcol2] at h0
      · have h0 : c 3 = 1 := by simpa [hcol3] using congrFun hsum 0
        have h2 : c 3 = 2 := by simpa [hcol3] using congrFun hsum 2
        exact absurd (h0.symm.trans h2) (by decide)
  have hcov_eq : TauCeti.coveringRadius (H₀.checkedBy : Set (Fin 4 → ZMod 3)) = 2 := by omega
  have hfinrank : Module.finrank (ZMod 3) H₀.checkedBy = 1 := by omega
  have hnt : Nontrivial H₀.checkedBy :=
    Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hfinrank]; omega)
  rw [hdec] at hcov_eq
  exact ⟨H₀.checkedBy, hnt, isCoveringCode_iff.mpr ⟨hrn, hdim, hcov_eq⟩⟩

/-- Concrete instantiation of `exists_isCoveringCode_qm1_sharp` and `exists_isCoveringCode_qm1` on
the `[4, 1]_3 2` starting code at `m = 2`: produces nontrivial `[44, 37]_3 2` and `[62, 55]_3 2`
ternary covering codes of codimension `7` and covering radius `2`. -/
theorem exists_nontrivial_qm1_lifted_zmod_three :
    (∃ C : TauCeti.LinearCode (ZMod 3) (Fin 44), Nontrivial C ∧ IsCoveringCode C 7 2) ∧
      (∃ C : TauCeti.LinearCode (ZMod 3) (Fin 62), Nontrivial C ∧ IsCoveringCode C 7 2) := by
  obtain ⟨C₀, _, hC₀⟩ := exists_nontrivial_coveringCode_zmod_three_four
  have hn₀ : (4 : ℕ) ≤ Fintype.card (ZMod 3) + 1 := by decide
  obtain ⟨C₁', hC₁'⟩ := exists_isCoveringCode_qm1_sharp (m := 2) (by omega) hn₀ hC₀
  obtain ⟨C₂', hC₂'⟩ := exists_isCoveringCode_qm1 (m := 2) (by omega) hn₀ hC₀
  have hlen1 : 4 * Fintype.card (ZMod 3) ^ 2 + 2 * theta (2 - 1) (Fintype.card (ZMod 3)) ≤ 44 := by
    rw [ZMod.card, theta_def]; decide
  have hlen2 : 4 * Fintype.card (ZMod 3) ^ 2 + 2 * theta 2 (Fintype.card (ZMod 3)) ≤ 62 := by
    rw [ZMod.card, theta_def]; decide
  obtain ⟨C₁, hC₁⟩ := exists_isCoveringCode_of_le hC₁' hlen1
  obtain ⟨C₂, hC₂⟩ := exists_isCoveringCode_of_le hC₂' hlen2
  have hdim₁ : Module.finrank (ZMod 3) C₁ = 37 := by have := hC₁.finrank_eq; omega
  have hdim₂ : Module.finrank (ZMod 3) C₂ = 55 := by have := hC₂.finrank_eq; omega
  have hnt₁ : Nontrivial C₁ :=
    Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hdim₁]; omega)
  have hnt₂ : Nontrivial C₂ :=
    Module.nontrivial_of_finrank_pos (R := ZMod 3) (by rw [hdim₂]; omega)
  exact ⟨⟨C₁, hnt₁, hC₁⟩, ⟨C₂, hnt₂, hC₂⟩⟩

/-- Concrete instantiation of `qLengthFun_add_mul_le_theta_sub_one` at `q = 2`, `r₀ = 2`, `R = 1`,
`m = 2`: yields the sharp binary Hamming upper bound `qLengthFun 2 4 1 ≤ 15` (attained with
equality). -/
theorem qLengthFun_two_four_one_le :
    qLengthFun 2 4 1 ≤ 15 := by
  have h2 : (2 : ℕ) = Fintype.card (ZMod 2) := (ZMod.card 2).symm
  have hlen₀ : qLengthFun 2 2 1 ≤ 2 + 1 := by
    rw [h2, qLengthFun_eq_lengthFun, lengthFun_one (ZMod 2) (by omega), ZMod.card, theta_def]
    decide
  have hup := qLengthFun_add_mul_le_theta_sub_one (q := 2) (r₀ := 2) (R := 1) (m := 2)
    Nat.prime_two.isPrimePow le_rfl (by omega) (by omega) hlen₀
  refine hup.trans_eq ?_
  rw [h2, qLengthFun_eq_lengthFun, lengthFun_one (ZMod 2) (by omega), ZMod.card, theta_def]
  decide

end Papers.arxiv_2310_02715
