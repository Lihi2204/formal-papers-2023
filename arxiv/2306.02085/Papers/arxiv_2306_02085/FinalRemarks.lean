module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Conner, Mateusz Michalek, Michael
   Schindler, Balazs Szendroi, "Polynomial systems admitting a simultaneous solution",
   arXiv:2306.02085, https://arxiv.org/abs/2306.02085, DOI:
   https://doi.org/10.1016/j.jalgebra.2024.12.015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.Localization.Away.Basic
public import Papers.arxiv_2306_02085.GroebnerBasis

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

/-!
# Final Remarks: Kakié's Set-Theoretic Locus, Stevens' Saturation Theorem, and `d = 2, n = 3`

This module formalizes Section 4 (`\label{sect_conc}`) of Conner, Michałek, Schindler, and
Szendrői (`arXiv:2306.02085v3`):

1. The rank-drop lemma across consecutive cascading matrices (`Lemma 14`, lines 377–382): if
   $\mathrm{rank}(M_k) < d + k$, then $\mathrm{rank}(M_{k-1}) < d + k - 1$.
2. Kakié's set-theoretic zero locus theorem (`Corollary 15`, `\label{cor_kakie}`, lines 384–385):
   the common projective root locus $X_{d,n} = V(I_{d,n})$ coincides set-theoretically with the
   vanishing locus of all $2d \times 2d$ maximal minors of $M_d$.
3. Stevens' irrelevant-ideal saturation theorem (`Proposition 16`, `\label{prop:sat}`,
   lines 388–400): saturating the ideal $J_{d,n}$ of $2d \times 2d$ maximal minors of $M_d$ with
   respect to the irrelevant ideal $m_{d,n} = \langle a_{i,j} \rangle$ yields the resultant ideal
   $I_{d,n}$, so $J_{d,n}$ and $I_{d,n}$ define the same projective scheme.
4. Concrete specialization to the first non-trivial case $d = 2, n = 3$ (`Example 17`,
   lines 404–435) and necessity/cardinality witnesses for `Lemma 11` and `Proposition 12`.

## Main declarations

- `Papers.arxiv_2306_02085.rank_cascadingMatrix_pred_lt`,
  `Papers.arxiv_2306_02085.rank_cascadingMatrix_lt_of_rank_top_lt`: downward rank-drop across
  cascading matrices (`Lemma 14`, Section 4).
- `Papers.arxiv_2306_02085.topMaximalMinorSet`, `Papers.arxiv_2306_02085.topMaximalMinorIdeal`,
  `Papers.arxiv_2306_02085.zeroLocus_topMaximalMinorSet_eq_zeroLocus_resultantIdeal`,
  `Papers.arxiv_2306_02085.exists_commonHomogRoot_iff_forall_topMaximalMinor_eval_eq_zero`:
  Kakié's set-theoretic description of $X_{d,n}$ (`Corollary 15`, `\label{cor_kakie}`).
- `Papers.arxiv_2306_02085.irrelevantIdeal`,
  `Papers.arxiv_2306_02085.idealSaturation_topMaximalMinorIdeal_eq_resultantIdeal`,
  `Papers.arxiv_2306_02085.map_topMaximalMinorIdeal_localizationAway_eq`,
  `Papers.arxiv_2306_02085.localizationAwayQuotientEquiv_topMaximalMinorIdeal`,
  `Papers.arxiv_2306_02085.isHomogeneous_topMaximalMinorIdeal`,
  `Papers.arxiv_2306_02085.zeroLocus_topMaximalMinorIdeal_projectiveSpectrum_eq`:
  Stevens' saturation identity $(J_{d,n} : m_{d,n}^\infty) = I_{d,n}$ and projective scheme
  equivalence (`Proposition 16`, `\label{prop:sat}`).
- `Papers.arxiv_2306_02085.hasHilbertDimDeg_resultantIdeal_two_three`,
  `Papers.arxiv_2306_02085.isGroebnerBasis_reducedMinorSet_two_three`,
  `Papers.arxiv_2306_02085.idealSaturation_topMaximalMinorIdeal_two_three`:
  specialization to $d = 2, n = 3$ (`Example 17`; see `ExampleTwoThree.lean` for `degrevlex`).
- `Papers.arxiv_2306_02085.lemma7_counterexample_not_reduced`,
  `Papers.arxiv_2306_02085.prop8_counterexample_hittingSet_card`: necessity and cardinality
  witnesses for `Lemma 11` (`\label{lem:reduced}`) and `Proposition 12` (`\label{prop:V(ltG)}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.02085v3`, Section 4,
`\label{sect_conc}`, lines 373–435):
- Rank-drop lemma (`Lemma 14`, lines 377–382): `rank_cascadingMatrix_pred_lt`.
- Kakié's corollary (`Corollary 15`, `\label{cor_kakie}`, lines 384–385):
  `zeroLocus_topMaximalMinorSet_eq_zeroLocus_resultantIdeal`,
  `exists_commonHomogRoot_iff_forall_topMaximalMinor_eval_eq_zero`.
- Stevens' saturation proposition (`Proposition 16`, `\label{prop:sat}`, lines 388–400):
  `idealSaturation_topMaximalMinorIdeal_eq_resultantIdeal`,
  `map_topMaximalMinorIdeal_localizationAway_eq`,
  `localizationAwayQuotientEquiv_topMaximalMinorIdeal`,
  `zeroLocus_topMaximalMinorIdeal_projectiveSpectrum_eq`.
- Example $d = 2, n = 3$ (`Example 17`, lines 404–435):
  `hasHilbertDimDeg_resultantIdeal_two_three`, `isGroebnerBasis_reducedMinorSet_two_three`,
  `idealSaturation_topMaximalMinorIdeal_two_three`.
-/

@[expose] public section

namespace Papers.arxiv_2306_02085

open MvPolynomial
open scoped Matrix MonomialOrder

/-! ### 1. Rank-drop lemma and Kakié's set-theoretic zero locus (`Corollary 15`) -/

section RankDropAndKakie

/-- **Rank-drop lemma (`Section 4`, lines 377–382)**: if the cascading matrix `M_k` has rank
strictly smaller than `d + k`, then `M_{k-1}` has rank strictly smaller than `d + (k - 1)`. -/
theorem rank_cascadingMatrix_pred_lt
    (K : Type*) [Field K] {k n d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (a : CoeffVar n d → K)
    (hrank : (cascadingMatrix K k n d a).rank < d + k) :
    (cascadingMatrix K (k - 1) n d a).rank < d + (k - 1) := by
  by_cases hkn : k = 1 ∨ n = 0
  · have hemp : IsEmpty (Fin (k - 1) × Fin n) := by
      rcases hkn with rfl | rfl
      · exact ⟨fun p ↦ Fin.elim0 p.1⟩
      · exact ⟨fun p ↦ Fin.elim0 p.2⟩
    have hrange : LinearMap.range (cascadingMatrix K (k - 1) n d a).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_bot]
      ext p
      exact hemp.elim p
    rw [Matrix.rank, hrange, finrank_bot]
    omega
  · push Not at hkn
    rcases hkn with ⟨hk_ne1, hn_ne0⟩
    have hk2 : 2 ≤ k := by omega
    have hn1 : 1 ≤ n := by omega
    by_contra hnot
    have hle : (cascadingMatrix K (k - 1) n d a).rank ≤ d + (k - 1) :=
      (cascadingMatrix K (k - 1) n d a).rank_le_card_width.trans_eq (Fintype.card_fin _)
    have hfull : (cascadingMatrix K (k - 1) n d a).rank = d + (k - 1) := by omega
    have hinj_pred : Function.Injective (cascadingMatrix K (k - 1) n d a).mulVecLin := by
      rw [← LinearMap.ker_eq_bot]
      have hdim := (cascadingMatrix K (k - 1) n d a).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
      change (cascadingMatrix K (k - 1) n d a).rank +
        Module.finrank K (LinearMap.ker (cascadingMatrix K (k - 1) n d a).mulVecLin) =
        d + (k - 1) at hdim
      have hker0 : Module.finrank K
          (LinearMap.ker (cascadingMatrix K (k - 1) n d a).mulVecLin) = 0 := by omega
      exact Submodule.finrank_eq_zero.mp hker0
    have hnot_inj : ¬ Function.Injective (cascadingMatrix K k n d a).mulVecLin := by
      intro hinj
      have hcard : (cascadingMatrix K k n d a).rank = d + k := by
        rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
    rw [← LinearMap.ker_eq_bot] at hnot_inj
    change (cascadingMatrix K k n d a).mulVecLin.ker ≠ ⊥ at hnot_inj
    rw [Submodule.ne_bot_iff] at hnot_inj
    obtain ⟨v, hv_ker, hv_ne⟩ := hnot_inj
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_ker
    let v' : Fin (d + (k - 1)) → K := fun c ↦ v ⟨c.1, by omega⟩
    let cLastCol : Fin (d + k) := ⟨d + (k - 1), by omega⟩
    have hv'_mul : cascadingMatrix K (k - 1) n d a *ᵥ v' = 0 := by
      ext ⟨r, i⟩
      have hrow := congrFun hv_ker (⟨r.1, by omega⟩, i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow ⊢
      have hlast0 : cascadingMatrix K k n d a (⟨r.1, by omega⟩, i)
          cLastCol * v cLastCol = 0 := by
        have hgt : d < cLastCol.1 - (⟨r.1, by omega⟩ : Fin k).1 := by
          dsimp only [cLastCol]
          omega
        rw [cascadingMatrix_apply_of_gt a i hgt, zero_mul]
      have hsplit : ∑ c : Fin (d + k),
          cascadingMatrix K k n d a (⟨r.1, by omega⟩, i) c * v c =
          (∑ c : Fin (d + (k - 1)),
            cascadingMatrix K k n d a (⟨r.1, by omega⟩, i) ⟨c.1, by omega⟩ *
              v ⟨c.1, by omega⟩) +
          cascadingMatrix K k n d a (⟨r.1, by omega⟩, i) cLastCol * v cLastCol := by
        let sInit : Finset (Fin (d + k)) :=
          Finset.univ.image (fun c : Fin (d + (k - 1)) ↦ (⟨c.1, by omega⟩ : Fin (d + k)))
        rw [← Finset.sum_subset (s₁ := sInit) (Finset.subset_univ _)]
        · dsimp only [sInit]
          rw [Finset.sum_image (g := fun c : Fin (d + (k - 1)) ↦ (⟨c.1, by omega⟩ : Fin (d + k)))
            (fun c₁ _ c₂ _ heq ↦ Fin.ext (Fin.mk.inj heq)), hlast0, add_zero]
        · intro c _ hc_not_mem
          have hc_eq : c = cLastCol := by
            by_contra hne
            apply hc_not_mem
            rw [Finset.mem_image]
            have hlt : c.1 < d + (k - 1) := by
              have : c.1 ≠ d + (k - 1) := fun h ↦ hne (Fin.ext h)
              omega
            exact ⟨⟨c.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          rw [hc_eq]
          exact hlast0
      rw [← hrow, hsplit, hlast0, add_zero]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      congr 1
    have hv'_zero : v' = 0 := hinj_pred (by simpa [LinearMap.ker_eq_bot] using hv'_mul)
    have hv_init : ∀ c : Fin (d + k), c.1 < d + (k - 1) → v c = 0 := by
      intro c hc
      have h := congrFun hv'_zero ⟨c.1, hc⟩
      simpa [v'] using h
    let cLast : Fin (d + k) := ⟨d + k - 1, by omega⟩
    have hv_last_ne : v cLast ≠ 0 := by
      intro h0
      apply hv_ne
      ext c
      by_cases hlt : c.1 < d + (k - 1)
      · exact hv_init c hlt
      · have hc_eq : c = cLast := by ext; dsimp only [cLast]; omega
        simp [hc_eq, h0]
    have ha_last_zero : ∀ i : Fin n, a (i, Fin.last d) = 0 := by
      intro i
      have hrow := congrFun hv_ker (⟨k - 1, by omega⟩, i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [Finset.sum_eq_single cLast] at hrow
      · have hmem : cascadingMatrix K k n d a (⟨k - 1, by omega⟩, i) cLast =
            a (i, Fin.last d) := by
          rw [cascadingMatrix_apply_of_mem a i (by dsimp only [cLast]; omega)
            (by dsimp only [cLast]; omega)]
          congr 2
          ext
          change (d + k - 1) - (k - 1) = d
          omega
        rw [hmem] at hrow
        exact (mul_eq_zero.mp hrow).resolve_right hv_last_ne
      · intro c _ hc
        have hlt : c.1 < d + (k - 1) := by
          have : c.1 ≠ cLast.1 := fun h ↦ hc (Fin.ext h)
          dsimp only [cLast] at this
          omega
        rw [hv_init c hlt, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    let cLastPred : Fin (d + (k - 1)) := ⟨d + (k - 1) - 1, by omega⟩
    let w : Fin (d + (k - 1)) → K := Pi.single cLastPred 1
    have hw_mul : cascadingMatrix K (k - 1) n d a *ᵥ w = 0 := by
      ext ⟨r, i⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, w]
      rw [Finset.sum_eq_single cLastPred]
      · rw [Pi.single_eq_same, mul_one]
        by_cases hr_last : r.1 = k - 2
        · rw [cascadingMatrix_apply_of_mem a i (by dsimp only [cLastPred]; omega)
            (by dsimp only [cLastPred]; omega)]
          have hfin : (⟨cLastPred.1 - r.1, Nat.lt_succ_of_le (by dsimp only [cLastPred]; omega)⟩ :
              Fin (d + 1)) = Fin.last d := by
            ext; dsimp only [cLastPred, Fin.val_last]; omega
          rw [hfin, ha_last_zero i]
        · exact cascadingMatrix_apply_of_gt a i (by dsimp only [cLastPred]; omega)
      · intro c _ hc
        rw [Pi.single_eq_of_ne hc, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hw_zero : w = 0 := hinj_pred (by simpa using hw_mul)
    have h10 : (1 : K) = 0 := by simpa [w] using congrFun hw_zero cLastPred
    exact one_ne_zero h10

/-- Iterated downward rank-drop: if `M_d` has rank strictly smaller than `2 * d`, then `M_k` has
rank strictly smaller than `d + k` for every `1 ≤ k ≤ d`. -/
theorem rank_cascadingMatrix_lt_of_rank_top_lt
    (K : Type*) [Field K] {n d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (a : CoeffVar n d → K)
    (hrank : (cascadingMatrix K d n d a).rank < d + d) :
    (cascadingMatrix K k n d a).rank < d + k := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd_eq : k = d := by omega
    subst hkd_eq
    exact hrank
  | succ m ih =>
    have hnext := ih (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ d) (by omega)
    have hstep := rank_cascadingMatrix_pred_lt K (by omega : 1 ≤ k + 1) (by omega : 1 ≤ d) a hnext
    simpa [Nat.add_sub_cancel] using hstep

/-- If `M_k(a)` has rank strictly smaller than `d + k`, every `(d + k) × (d + k)` maximal minor
of `M_k(a)` vanishes. -/
theorem det_submatrix_cascadingMatrix_eq_zero_of_rank_lt
    (K : Type*) [Field K] {k n d : ℕ} (a : CoeffVar n d → K)
    (hrank : (cascadingMatrix K k n d a).rank < d + k)
    (row : Fin (d + k) → Fin k × Fin n) :
    ((cascadingMatrix K k n d a).submatrix row id).det = 0 := by
  by_contra hdet
  have hsub_rank : ((cascadingMatrix K k n d a).submatrix row id).rank = d + k := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle : ((cascadingMatrix K k n d a).submatrix row id).rank ≤
      (cascadingMatrix K k n d a).rank :=
    (cascadingMatrix K k n d a).rank_submatrix_le row id
  omega

/-- Conversely, if every `(d + k) × (d + k)` maximal minor of `M_k(a)` vanishes, then
`M_k(a)` has rank strictly smaller than `d + k`. -/
theorem rank_cascadingMatrix_lt_of_forall_det_eq_zero
    (K : Type*) [Field K] {k n d : ℕ} (a : CoeffVar n d → K)
    (hdet : ∀ row : Fin (d + k) → Fin k × Fin n,
      ((cascadingMatrix K k n d a).submatrix row id).det = 0) :
    (cascadingMatrix K k n d a).rank < d + k := by
  by_contra hnot
  have hle : (cascadingMatrix K k n d a).rank ≤ d + k :=
    (cascadingMatrix K k n d a).rank_le_card_width.trans_eq (Fintype.card_fin _)
  have hfull : (cascadingMatrix K k n d a).rank = d + k := by omega
  have htr_rank : (cascadingMatrix K k n d a)ᵀ.rank = d + k := by
    rw [Matrix.rank_transpose, hfull]
  rw [Matrix.rank_eq_finrank_span_cols] at htr_rank
  have hspan_top : Submodule.span K (Set.range (cascadingMatrix K k n d a)ᵀ.col) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [htr_rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let tCols : Set (Fin (d + k) → K) := Set.range (cascadingMatrix K k n d a)ᵀ.col
  have hli0 : LinearIndepOn K id (∅ : Set (Fin (d + k) → K)) := linearIndepOn_empty K _
  have hsub_empty : (∅ : Set (Fin (d + k) → K)) ⊆ tCols := Set.empty_subset tCols
  have hspan_le : (⊤ : Submodule K (Fin (d + k) → K)) ≤ Submodule.span K tCols := hspan_top.ge
  let b := Module.Basis.extendLe hli0 hsub_empty hspan_le
  have hcard_b : Fintype.card (hli0.extend hsub_empty) = d + k := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let e : Fin (d + k) ≃ hli0.extend hsub_empty :=
    (Fintype.equivFinOfCardEq hcard_b).symm
  have hb_mem : ∀ s : Fin (d + k), b (e s) ∈ tCols :=
    fun s ↦ Module.Basis.extendLe_subset hli0 hsub_empty hspan_le ⟨e s, rfl⟩
  choose row hrow using hb_mem
  let Msub : Matrix (Fin (d + k)) (Fin (d + k)) K :=
    (cascadingMatrix K k n d a).submatrix row id
  have hlin_rows : LinearIndependent K (fun s : Fin (d + k) ↦ Msub s) := by
    have hcomp : (fun s : Fin (d + k) ↦ Msub s) = b ∘ e := by
      ext s c
      have h := congrFun (hrow s) c
      simpa [Msub, Matrix.col_apply] using h
    rw [hcomp]
    exact b.linearIndependent.comp e e.injective
  have hinj_tr : Function.Injective Msubᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    rw [Submodule.mem_bot]
    rw [Fintype.linearIndependent_iff] at hlin_rows
    ext c
    refine hlin_rows v ?_ c
    ext j
    have h := congrFun hv j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h
  have hdet_ne : Msub.det ≠ 0 := by
    rw [← Matrix.det_transpose]
    intro h0
    rw [← Matrix.exists_mulVec_eq_zero_iff] at h0
    obtain ⟨v, hv_ne, hv_mul⟩ := h0
    have hv0 : v = 0 := hinj_tr (by rw [Matrix.mulVecLin_apply, hv_mul, map_zero])
    exact hv_ne hv0
  exact hdet_ne (hdet row)

/-- The set of all `(2 * d) × (2 * d)` maximal minors of the top cascading matrix `M_d`. -/
def topMaximalMinorSet (K : Type*) [CommRing K] (n d : ℕ) : Set (CoeffRing K n d) :=
  { f | ∃ row : Fin (d + d) → Fin d × Fin n, f = maximalMinorPoly K n d d row }

/-- The ideal `J_{d,n}` generated by all `(2 * d) × (2 * d)` maximal minors of `M_d`. -/
noncomputable def topMaximalMinorIdeal (K : Type*) [CommRing K] (n d : ℕ) :
    Ideal (CoeffRing K n d) :=
  Ideal.span (topMaximalMinorSet K n d)

/-- `topMaximalMinorSet K n d` is contained in `maximalMinorSet K n d` when `1 ≤ d`. -/
theorem topMaximalMinorSet_subset_maximalMinorSet
    (K : Type*) [CommRing K] (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    topMaximalMinorSet K n d ⊆ maximalMinorSet K n d := by
  rintro f ⟨row, rfl⟩
  exact ⟨d, hd, le_rfl, row, rfl⟩

/-- `topMaximalMinorIdeal K n d` is contained in `resultantIdeal K n d` for any field `K` and
`1 ≤ n`, `1 ≤ d`. -/
theorem topMaximalMinorIdeal_le_resultantIdeal
    (K : Type*) [Field K] {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    topMaximalMinorIdeal K n d ≤ resultantIdeal K n d :=
  le_trans (Ideal.span_mono (topMaximalMinorSet_subset_maximalMinorSet K n hd))
    (maximalMinorIdeal_le_resultantIdeal K hn hd)

private lemma map_cascadingMatrix_apply {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (k n d : ℕ) (v : CoeffVar n d → R) (p : Fin k × Fin n) (c : Fin (d + k)) :
    φ (cascadingMatrix R k n d v p c) = cascadingMatrix S k n d (φ ∘ v) p c := by
  rcases p with ⟨r, i⟩
  simp only [cascadingMatrix_apply]
  split_ifs with h
  · rfl
  · exact map_zero φ

/-- **Set-theoretic zero-locus equivalence (`Corollary 15`, `\label{cor_kakie}`)**: over any
field `K` and for `2 ≤ n`, `1 ≤ d`, a coefficient tuple `a` lies in `V(I_{d,n})` if and only if
every `(2 * d) × (2 * d)` maximal minor of `M_d(a)` vanishes. -/
theorem zeroLocus_topMaximalMinorSet_eq_zeroLocus_resultantIdeal
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (a : CoeffVar n d → K) :
    (∀ f ∈ topMaximalMinorSet K n d, MvPolynomial.eval a f = 0) ↔
      ∀ P ∈ resultantIdeal K n d, MvPolynomial.eval a P = 0 := by
  have hevalX : (⇑(MvPolynomial.eval a) ∘
      (MvPolynomial.X : CoeffVar n d → CoeffRing K n d)) = a :=
    funext fun x ↦ MvPolynomial.eval_X x
  constructor
  · intro htop
    have hrank_top : (cascadingMatrix K d n d a).rank < d + d := by
      refine rank_cascadingMatrix_lt_of_forall_det_eq_zero K a fun row ↦ ?_
      have heval := htop (maximalMinorPoly K n d d row) ⟨row, rfl⟩
      rw [maximalMinorPoly_def, RingHom.map_det] at heval
      convert heval using 2
      refine Matrix.ext fun r c ↦ ?_
      change cascadingMatrix K d n d a (row r) c =
        MvPolynomial.eval a (cascadingMatrix (CoeffRing K n d) d n d MvPolynomial.X (row r) c)
      rw [map_cascadingMatrix_apply, hevalX]
    rw [← span_maximalMinorSet_eq_resultantIdeal K hn hd, maximalMinorIdeal_def]
    intro P hP
    induction hP using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨k, hk1, hkd, row, rfl⟩
      have hrank_k := rank_cascadingMatrix_lt_of_rank_top_lt K hk1 hkd a hrank_top
      have hdet0 := det_submatrix_cascadingMatrix_eq_zero_of_rank_lt K a hrank_k row
      rw [maximalMinorPoly_def, RingHom.map_det]
      convert hdet0 using 2
      refine Matrix.ext fun r c ↦ ?_
      change MvPolynomial.eval a
        (cascadingMatrix (CoeffRing K n d) k n d MvPolynomial.X (row r) c) =
        cascadingMatrix K k n d a (row r) c
      rw [map_cascadingMatrix_apply, hevalX]
    | zero => simp
    | add f g _ _ hf hg => simp [hf, hg]
    | smul c f _ hf => simp [hf]
  · intro hres f hf
    exact hres f (topMaximalMinorIdeal_le_resultantIdeal K (by omega) hd (Ideal.subset_span hf))

/-- **Kakié's common-root criterion (`Corollary 15`, `\label{cor_kakie}`)**: over an algebraically
closed field `K` (with `2 ≤ n` and `1 ≤ d`), the binary forms `g_i(x, y)` have a common root
`[x : y] ∈ ℙ¹(K)` if and only if all `(2 * d) × (2 * d)` maximal minors of `M_d(a)` vanish. -/
theorem exists_commonHomogRoot_iff_forall_topMaximalMinor_eval_eq_zero
    (K : Type*) [Field K] [IsAlgClosed K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (a : CoeffVar n d → K) :
    (∃ x y : K, (x ≠ 0 ∨ y ≠ 0) ∧
      ∀ i : Fin n, ∑ j : Fin (d + 1), a (i, j) * x ^ (d - j.1) * y ^ j.1 = 0) ↔
      ∀ f ∈ topMaximalMinorSet K n d, MvPolynomial.eval a f = 0 :=
  (exists_commonHomogRoot_iff_mem_zeroLocus_resultantIdeal K (by omega) hd a).trans
    (zeroLocus_topMaximalMinorSet_eq_zeroLocus_resultantIdeal K hn hd a).symm

end RankDropAndKakie

/-! ### 2. Stevens' irrelevant-ideal saturation theorem (`Proposition 16`) -/

section Saturation

/-- The homogeneous irrelevant ideal `m_{d,n} = ⟨a_{i,j}⟩` in `CoeffRing K n d`. -/
noncomputable def irrelevantIdeal (K : Type*) [CommRing K] (n d : ℕ) :
    Ideal (CoeffRing K n d) :=
  Ideal.span (Set.range (MvPolynomial.X : CoeffVar n d → CoeffRing K n d))

/-- Row-augmentation map embedding a `(d + k)`-row selection in `M_k` into a `(d + d)`-row
selection in `M_d` by prepending the `d - k` shifted rows of polynomial `i₀`. -/
def augmentTopMinorRow {n d k : ℕ} (_hk1 : 1 ≤ k) (hkd : k ≤ d)
    (i₀ : Fin n) (row : Fin (d + k) → Fin k × Fin n) :
    Fin (d + d) → Fin d × Fin n :=
  fun idx ↦
    if h : idx.1 < d - k then
      (⟨idx.1, by omega⟩, i₀)
    else
      let s : Fin (d + k) := ⟨idx.1 - (d - k), by omega⟩
      (⟨(row s).1.1 + (d - k), by omega⟩, (row s).2)

/-- Block-triangular determinant identity for `augmentTopMinorRow`: over any commutative ring `R`,
the `(d + d) × (d + d)` minor of `M_d(a)` selected by `augmentTopMinorRow` equals
`a_{i₀, 0} ^ (d - k)` times the `(d + k) × (d + k)` minor of `M_k(a)` selected by `row`. -/
theorem det_submatrix_cascadingMatrix_augmentTopMinorRow
    {R : Type*} [CommRing R] {n d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (a : CoeffVar n d → R) (i₀ : Fin n) (row : Fin (d + k) → Fin k × Fin n) :
    ((cascadingMatrix R d n d a).submatrix (augmentTopMinorRow hk1 hkd i₀ row) id).det =
      a (i₀, ⟨0, Nat.zero_lt_succ d⟩) ^ (d - k) *
        ((cascadingMatrix R k n d a).submatrix row id).det := by
  let e : Fin (d - k) ⊕ Fin (d + k) ≃ Fin (d + d) :=
    finSumFinEquiv.trans (finCongr (by omega : (d - k) + (d + k) = d + d))
  let M : Matrix (Fin (d + d)) (Fin (d + d)) R :=
    (cascadingMatrix R d n d a).submatrix (augmentTopMinorRow hk1 hkd i₀ row) id
  let Mblk : Matrix (Fin (d - k) ⊕ Fin (d + k)) (Fin (d - k) ⊕ Fin (d + k)) R :=
    M.submatrix e e
  have hdet_e : M.det = Mblk.det := (Matrix.det_reindex_self e.symm M).symm
  let A : Matrix (Fin (d - k)) (Fin (d - k)) R :=
    Matrix.of fun r c ↦ Mblk (Sum.inl r) (Sum.inl c)
  let B : Matrix (Fin (d - k)) (Fin (d + k)) R :=
    Matrix.of fun r c ↦ Mblk (Sum.inl r) (Sum.inr c)
  let D : Matrix (Fin (d + k)) (Fin (d + k)) R :=
    Matrix.of fun r c ↦ Mblk (Sum.inr r) (Sum.inr c)
  have hMblk_eq : Mblk = Matrix.fromBlocks A B 0 D := by
    refine Matrix.ext fun r c ↦ ?_
    rcases r with r | r <;> rcases c with c | c
    · rfl
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Mblk, M, Matrix.submatrix_apply,
        id_eq, augmentTopMinorRow, e, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd]
      split_ifs with hlt
      · exfalso; omega
      · apply cascadingMatrix_apply_of_lt
        change (c.1 : ℕ) < (row ⟨((d - k) + r.1) - (d - k), _⟩).1.1 + (d - k)
        omega
    · rfl
  have hA_ut : A.IsUpperTriangular := by
    intro r c hcr
    simp only [A, Matrix.of_apply, Mblk, M, Matrix.submatrix_apply, id_eq, augmentTopMinorRow, e,
      Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    split_ifs with hlt
    · exact cascadingMatrix_apply_of_lt a i₀ (by exact hcr)
    · exfalso; exact hlt r.2
  have hA_det : A.det = a (i₀, ⟨0, Nat.zero_lt_succ d⟩) ^ (d - k) := by
    rw [Matrix.det_of_isUpperTriangular hA_ut]
    have hdiag : ∀ r : Fin (d - k), A r r = a (i₀, ⟨0, Nat.zero_lt_succ d⟩) := by
      intro r
      simp only [A, Matrix.of_apply, Mblk, M, Matrix.submatrix_apply, id_eq, augmentTopMinorRow, e,
        Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      split_ifs with hlt
      · rw [cascadingMatrix_apply_of_mem a i₀ (by exact le_rfl) (by change r.1 - r.1 ≤ d; omega)]
        congr 2
        ext
        change r.1 - r.1 = 0
        omega
      · exfalso; exact hlt r.2
    simp_rw [hdiag]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hD_eq : D = (cascadingMatrix R k n d a).submatrix row id := by
    refine Matrix.ext fun s c ↦ ?_
    simp only [D, Matrix.of_apply, Mblk, M, Matrix.submatrix_apply, id_eq, augmentTopMinorRow, e,
      Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    split_ifs with hlt
    · exfalso; omega
    · rw [← Prod.mk.eta (p := row s)]
      simp only [cascadingMatrix_apply]
      dsimp only [Fin.cast, Fin.natAdd]
      have hs_eq : (⟨((d - k) + s.1) - (d - k), by omega⟩ : Fin (d + k)) = s := by
        ext; change ((d - k) + s.1) - (d - k) = s.1; omega
      by_cases h2 : (row s).1.1 ≤ c.1 ∧ c.1 - (row s).1.1 ≤ d
      · have h1 : (row ⟨((d - k) + s.1) - (d - k), by omega⟩).1.1 + (d - k) ≤ (d - k) + c.1 ∧
            ((d - k) + c.1) - ((row ⟨((d - k) + s.1) - (d - k), by omega⟩).1.1 + (d - k)) ≤ d := by
          rw [hs_eq]
          omega
        rw [dite_eq_left h1, dite_eq_left h2]
        simp only [hs_eq]
        congr 3
        omega
      · have h1 : ¬ ((row ⟨((d - k) + s.1) - (d - k), by omega⟩).1.1 + (d - k) ≤ (d - k) + c.1 ∧
            ((d - k) + c.1) - ((row ⟨((d - k) + s.1) - (d - k), by omega⟩).1.1 + (d - k)) ≤ d) := by
          rw [hs_eq]
          omega
        rw [dite_eq_right h1, dite_eq_right h2]
  rw [hdet_e, hMblk_eq, Matrix.det_fromBlocks_zero₂₁, hA_det, hD_eq]

/-- For every `1 ≤ k ≤ d`, every `i₀ : Fin n`, and every `(d + k)`-row selection `row`,
`a_{i₀, 0} ^ (d - k) * maximalMinorPoly K n d k row` lies in `topMaximalMinorIdeal K n d`. -/
theorem X_zero_pow_mul_maximalMinorPoly_mem_topMaximalMinorIdeal
    (K : Type*) [CommRing K] {n d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (i₀ : Fin n) (row : Fin (d + k) → Fin k × Fin n) :
    (MvPolynomial.X (i₀, ⟨0, Nat.zero_lt_succ d⟩) : CoeffRing K n d) ^ (d - k) *
      maximalMinorPoly K n d k row ∈ topMaximalMinorIdeal K n d := by
  have hdet :
      ((genericCascadingMatrix K d n d).submatrix (augmentTopMinorRow hk1 hkd i₀ row) id).det =
        (MvPolynomial.X (i₀, ⟨0, Nat.zero_lt_succ d⟩) : CoeffRing K n d) ^ (d - k) *
          maximalMinorPoly K n d k row :=
    det_submatrix_cascadingMatrix_augmentTopMinorRow hk1 hkd
      (MvPolynomial.X : CoeffVar n d → CoeffRing K n d) i₀ row
  have hmem : ((genericCascadingMatrix K d n d).submatrix
      (augmentTopMinorRow hk1 hkd i₀ row) id).det ∈ topMaximalMinorIdeal K n d := by
    refine Ideal.subset_span ?_
    refine ⟨augmentTopMinorRow hk1 hkd i₀ row, ?_⟩
    rw [maximalMinorPoly_def]
  rwa [hdet] at hmem

private lemma finset_sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ m ∈ s, f m).coeff k = ∑ m ∈ s, (f m).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Coefficients `ã_{i,j}(t)` of the sheared binary forms `g_i(x, y + t x)` in
`Polynomial (CoeffRing K n d)`. -/
noncomputable def shearCoeff (K : Type*) [CommRing K] (n d : ℕ) :
    CoeffVar n d → Polynomial (CoeffRing K n d) :=
  fun (i, j) ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin (d + 1) ↦ j.1 ≤ m.1),
      Polynomial.C ((Nat.choose m.1 j.1 : CoeffRing K n d) * MvPolynomial.X (i, m)) *
        Polynomial.X ^ (m.1 - j.1)

/-- The `j₀`-th polynomial coefficient of `shearCoeff K n d (i₀, 0)` is
`MvPolynomial.X (i₀, j₀)`. -/
theorem coeff_shearCoeff_zero
    (K : Type*) [CommRing K] (n d : ℕ) (i₀ : Fin n) (j₀ : Fin (d + 1)) :
    (shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)).coeff j₀.1 =
      MvPolynomial.X (i₀, j₀) := by
  simp only [shearCoeff, Nat.zero_le, Finset.filter_true, Nat.choose_zero_right, Nat.cast_one,
    one_mul, Nat.sub_zero, finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j₀]
  · simp
  · intro m _ hm
    rw [ite_eq_right]
    intro heq
    exact absurd (Fin.ext (by omega)) hm
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Left unipotent shear matrix `L_k(t)` implementing `y^r = ((y + t x) - t x)^r` on rows of
`M_k`. -/
noncomputable def shearLeft (R : Type*) [CommRing R] (k n : ℕ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) (Polynomial R) :=
  Matrix.of fun (r, i) (m, i') ↦
    if i = i' ∧ m.1 ≤ r.1 then
      Polynomial.C (Nat.choose r.1 m.1 : R) * (-Polynomial.X) ^ (r.1 - m.1)
    else 0

/-- Right unipotent shear matrix `U_m(t)` expanding `(y + t x)^c'` in the basis
`x^{m - 1 - c} y^c`. -/
noncomputable def shearRight (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin m) (Fin m) (Polynomial R) :=
  Matrix.of fun c' c ↦
    if c.1 ≤ c'.1 then
      Polynomial.C (Nat.choose c'.1 c.1 : R) * Polynomial.X ^ (c'.1 - c.1)
    else 0

/-- `shearLeft R k n` is block lower-triangular with `1`s on the diagonal, hence `det = 1`. -/
theorem det_shearLeft (R : Type*) [CommRing R] (k n : ℕ) :
    (shearLeft R k n).det = 1 := by
  rw [← Matrix.det_transpose]
  have hbt : (shearLeft R k n)ᵀ.BlockTriangular (fun p : Fin k × Fin n ↦ p.1) := by
    intro ⟨r, i⟩ ⟨m, i'⟩ hmr
    simp only [Matrix.transpose_apply, shearLeft, Matrix.of_apply]
    rw [ite_eq_right]
    intro ⟨_, hle⟩
    dsimp only at hmr hle
    rw [Fin.lt_def] at hmr
    omega
  rw [Matrix.BlockTriangular.det_fintype hbt, Finset.prod_eq_one]
  intro r _
  have hdiag : (shearLeft R k n)ᵀ.toSquareBlock (fun p : Fin k × Fin n ↦ p.1) r = 1 := by
    ext ⟨⟨r₁, i₁⟩, hr₁⟩ ⟨⟨r₂, i₂⟩, hr₂⟩
    dsimp only at hr₁ hr₂
    subst hr₁ hr₂
    simp only [Matrix.toSquareBlock_def, Matrix.transpose_apply, shearLeft, Matrix.of_apply,
      le_rfl, and_true, Nat.sub_self, pow_zero, mul_one, Matrix.one_apply, Subtype.mk.injEq,
      Prod.mk.injEq, true_and]
    split_ifs with hi1 hi2 hi2
    · simp
    · exact absurd hi1.symm hi2
    · exact absurd hi2.symm hi1
    · rfl
  rw [hdiag, Matrix.det_one]

/-- `shearRight R m` is lower triangular with `1`s on the diagonal, hence `det = 1`. -/
theorem det_shearRight (R : Type*) [CommRing R] (m : ℕ) :
    (shearRight R m).det = 1 := by
  have hlt : (shearRight R m).IsLowerTriangular := by
    intro r c hrc
    simp only [shearRight, Matrix.of_apply]
    rw [ite_eq_right]
    exact fun hle ↦ absurd hle (not_le.2 hrc)
  rw [Matrix.det_of_isLowerTriangular _ hlt, Finset.prod_eq_one]
  intro c _
  simp [shearRight]

private lemma binom_sheared_poly_eval {R : Type*} [CommRing R] {k d : ℕ}
    (r : Fin k) (m : Fin (d + 1)) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j.1 ≤ m.1),
      Polynomial.C ((Nat.choose m.1 j.1 : Polynomial R) * Polynomial.X ^ (m.1 - j.1)) *
        Polynomial.monomial (r.1 + j.1) (1 : Polynomial R)) =
    ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
      Polynomial.C ((Nat.choose r.1 p.1 : Polynomial R) * (-Polynomial.X) ^ (r.1 - p.1)) *
        (∑ c ∈ Finset.univ.filter (fun c : Fin (d + k) ↦ c.1 ≤ p.1 + m.1),
          Polynomial.C ((Nat.choose (p.1 + m.1) c.1 : Polynomial R) *
            Polynomial.X ^ (p.1 + m.1 - c.1)) *
            Polynomial.monomial c.1 (1 : Polynomial R)) := by
  let t : Polynomial R := Polynomial.X
  let y : Polynomial (Polynomial R) := Polynomial.X
  have hlhs :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j.1 ≤ m.1),
        Polynomial.C ((Nat.choose m.1 j.1 : Polynomial R) * t ^ (m.1 - j.1)) *
          Polynomial.monomial (r.1 + j.1) (1 : Polynomial R)) =
      y ^ r.1 * (y + Polynomial.C t) ^ m.1 := by
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_range]
      omega
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro s hs
      rw [Finset.mem_range] at hs
      refine ⟨⟨s, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro j _
      simp only [map_mul, map_natCast, map_pow, ← Polynomial.X_pow_eq_monomial]
      change (Nat.choose m.1 j.1 : Polynomial (Polynomial R)) *
          (Polynomial.C t) ^ (m.1 - j.1) * y ^ (r.1 + j.1) =
        y ^ r.1 * (y ^ j.1 * (Polynomial.C t) ^ (m.1 - j.1) *
          (Nat.choose m.1 j.1 : Polynomial (Polynomial R)))
      rw [pow_add]
      ring
  have hsum_inner : ∀ p : Fin k, p.1 ≤ r.1 →
      (∑ c ∈ Finset.univ.filter (fun c : Fin (d + k) ↦ c.1 ≤ p.1 + m.1),
        Polynomial.C ((Nat.choose (p.1 + m.1) c.1 : Polynomial R) *
          t ^ (p.1 + m.1 - c.1)) *
          Polynomial.monomial c.1 (1 : Polynomial R)) =
      (y + Polynomial.C t) ^ (p.1 + m.1) := by
    intro p hp
    rw [add_pow]
    refine Finset.sum_bij (fun c _ ↦ c.1) ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_range]
      omega
    · intro c₁ _ c₂ _ heq
      exact Fin.ext heq
    · intro s hs
      rw [Finset.mem_range] at hs
      refine ⟨⟨s, by omega⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
    · intro c _
      simp only [map_mul, map_natCast, map_pow, ← Polynomial.X_pow_eq_monomial]
      change (Nat.choose (p.1 + m.1) c.1 : Polynomial (Polynomial R)) *
          (Polynomial.C t) ^ (p.1 + m.1 - c.1) * y ^ c.1 =
        y ^ c.1 * (Polynomial.C t) ^ (p.1 + m.1 - c.1) *
          (Nat.choose (p.1 + m.1) c.1 : Polynomial (Polynomial R))
      ring
  have hrhs :
      (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
        Polynomial.C ((Nat.choose r.1 p.1 : Polynomial R) * (-t) ^ (r.1 - p.1)) *
          (∑ c ∈ Finset.univ.filter (fun c : Fin (d + k) ↦ c.1 ≤ p.1 + m.1),
            Polynomial.C ((Nat.choose (p.1 + m.1) c.1 : Polynomial R) *
              t ^ (p.1 + m.1 - c.1)) *
              Polynomial.monomial c.1 (1 : Polynomial R))) =
      y ^ r.1 * (y + Polynomial.C t) ^ m.1 := by
    have h1 : ∀ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
        Polynomial.C ((Nat.choose r.1 p.1 : Polynomial R) * (-t) ^ (r.1 - p.1)) *
          (∑ c ∈ Finset.univ.filter (fun c : Fin (d + k) ↦ c.1 ≤ p.1 + m.1),
            Polynomial.C ((Nat.choose (p.1 + m.1) c.1 : Polynomial R) *
              t ^ (p.1 + m.1 - c.1)) *
              Polynomial.monomial c.1 (1 : Polynomial R)) =
        ((y + Polynomial.C t) ^ p.1 * (-Polynomial.C t) ^ (r.1 - p.1) *
          (Nat.choose r.1 p.1 : Polynomial (Polynomial R))) * (y + Polynomial.C t) ^ m.1 := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [hsum_inner p hp.2, pow_add]
      simp only [map_mul, map_natCast, map_pow, map_neg]
      ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    have hbinom_r :
        (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
          (y + Polynomial.C t) ^ p.1 * (-Polynomial.C t) ^ (r.1 - p.1) *
            (Nat.choose r.1 p.1 : Polynomial (Polynomial R))) =
        ((y + Polynomial.C t) + (-Polynomial.C t)) ^ r.1 := by
      rw [add_pow]
      refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_range]
        omega
      · intro p₁ _ p₂ _ heq
        exact Fin.ext heq
      · intro s hs
        rw [Finset.mem_range] at hs
        refine ⟨⟨s, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · intro p _
        rfl
    rw [hbinom_r, add_assoc, add_neg_cancel, add_zero]
  exact hlhs.trans hrhs.symm

/-- Conjugation identity `M_k(ã(t)) = L_k(t) * M_k(a) * U_{d+k}(t)` over `(CoeffRing K n d)[X]`. -/
theorem cascadingMatrix_shearCoeff_eq_mul
    (K : Type*) [CommRing K] (k n d : ℕ) :
    cascadingMatrix (Polynomial (CoeffRing K n d)) k n d (shearCoeff K n d) =
      shearLeft (CoeffRing K n d) k n *
        (genericCascadingMatrix K k n d).map Polynomial.C *
        shearRight (CoeffRing K n d) (d + k) := by
  refine Matrix.ext fun ⟨r, i⟩ c ↦ ?_
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hbinom : ∀ m : Fin (d + 1),
      (∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j.1 ≤ m.1),
        if r.1 + j.1 = c.1 then
          (Nat.choose m.1 j.1 : Polynomial (CoeffRing K n d)) *
            Polynomial.X ^ (m.1 - j.1)
        else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
        (Nat.choose r.1 p.1 : Polynomial (CoeffRing K n d)) *
          (-Polynomial.X) ^ (r.1 - p.1) *
          (if c.1 ≤ p.1 + m.1 then
            (Nat.choose (p.1 + m.1) c.1 : Polynomial (CoeffRing K n d)) *
              Polynomial.X ^ (p.1 + m.1 - c.1)
          else 0) := by
    intro m
    have hcoeff := congr_arg (fun P : Polynomial (Polynomial (CoeffRing K n d)) ↦ P.coeff c.1)
      (binom_sheared_poly_eval (R := CoeffRing K n d) r m)
    simp only [finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_monomial,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero] at hcoeff
    have hrhs_m :
        (∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
          (Nat.choose r.1 p.1 : Polynomial (CoeffRing K n d)) * (-Polynomial.X) ^ (r.1 - p.1) *
            ∑ c' ∈ Finset.univ.filter (fun c' : Fin (d + k) ↦ c'.1 ≤ p.1 + m.1),
              if c'.1 = c.1 then
                (Nat.choose (p.1 + m.1) c'.1 : Polynomial (CoeffRing K n d)) *
                  Polynomial.X ^ (p.1 + m.1 - c'.1)
              else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
          (Nat.choose r.1 p.1 : Polynomial (CoeffRing K n d)) * (-Polynomial.X) ^ (r.1 - p.1) *
            (if c.1 ≤ p.1 + m.1 then
              (Nat.choose (p.1 + m.1) c.1 : Polynomial (CoeffRing K n d)) *
                Polynomial.X ^ (p.1 + m.1 - c.1)
            else 0) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      rw [Finset.sum_filter, Finset.sum_eq_single c]
      · simp
      · intro c' _ hc'
        split_ifs with hle heq
        · exact absurd (Fin.ext heq) hc'
        · rfl
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact hcoeff.trans hrhs_m
  have hlhs :
      cascadingMatrix (Polynomial (CoeffRing K n d)) k n d (shearCoeff K n d) (r, i) c =
      ∑ m : Fin (d + 1),
        Polynomial.C (MvPolynomial.X (i, m) : CoeffRing K n d) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (d + 1) ↦ j.1 ≤ m.1),
            if r.1 + j.1 = c.1 then
              (Nat.choose m.1 j.1 : Polynomial (CoeffRing K n d)) *
                Polynomial.X ^ (m.1 - j.1)
            else 0 := by
    simp only [cascadingMatrix_apply, shearCoeff]
    by_cases hrc : r.1 ≤ c.1 ∧ c.1 - r.1 ≤ d
    · rw [dite_eq_left hrc, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_eq_single ⟨c.1 - r.1, Nat.lt_succ_of_le hrc.2⟩]
      · dsimp only
        split_ifs with h1
        · rw [map_mul, map_natCast]
          ring
        · exfalso; omega
        · rw [mul_zero]
      · intro j _ hj
        split_ifs with hle heq
        · exact absurd (Fin.ext (by dsimp only; omega)) hj
        · rfl
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [dite_eq_right hrc]
      symm
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [Finset.sum_eq_zero]
      · simp
      · intro j _
        rw [ite_eq_right]
        intro heq
        omega
  have hrhs :
      (∑ c' : Fin (d + k),
        (∑ p : Fin k, ∑ i' : Fin n,
          shearLeft (CoeffRing K n d) k n (r, i) (p, i') *
            ((genericCascadingMatrix K k n d).map Polynomial.C) (p, i') c') *
          shearRight (CoeffRing K n d) (d + k) c' c) =
      ∑ m : Fin (d + 1),
        Polynomial.C (MvPolynomial.X (i, m) : CoeffRing K n d) *
          ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
            (Nat.choose r.1 p.1 : Polynomial (CoeffRing K n d)) *
              (-Polynomial.X) ^ (r.1 - p.1) *
              (if c.1 ≤ p.1 + m.1 then
                (Nat.choose (p.1 + m.1) c.1 : Polynomial (CoeffRing K n d)) *
                  Polynomial.X ^ (p.1 + m.1 - c.1)
              else 0) := by
    have hinner1 : ∀ c' : Fin (d + k),
        (∑ p : Fin k, ∑ i' : Fin n,
          shearLeft (CoeffRing K n d) k n (r, i) (p, i') *
            ((genericCascadingMatrix K k n d).map Polynomial.C) (p, i') c') =
        ∑ p ∈ Finset.univ.filter (fun p : Fin k ↦ p.1 ≤ r.1),
          (Nat.choose r.1 p.1 : Polynomial (CoeffRing K n d)) *
            (-Polynomial.X) ^ (r.1 - p.1) *
            ((genericCascadingMatrix K k n d).map Polynomial.C) (p, i) c' := by
      intro c'
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · simp only [shearLeft, Matrix.of_apply, true_and, map_natCast, ite_zero_mul]
        rw [← Finset.sum_filter]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        simp [shearLeft, Ne.symm hi']
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hMd_entry : ∀ (p : Fin k) (c' : Fin (d + k)),
        ((genericCascadingMatrix K k n d).map Polynomial.C) (p, i) c' =
        ∑ m : Fin (d + 1),
          Polynomial.C (MvPolynomial.X (i, m) : CoeffRing K n d) *
            if h : p.1 ≤ c'.1 ∧ c'.1 - p.1 ≤ d then
              if (⟨c'.1 - p.1, Nat.lt_succ_of_le h.2⟩ : Fin (d + 1)) = m then 1 else 0
            else 0 := by
      intro p c'
      simp only [Matrix.map_apply, genericCascadingMatrix_def, cascadingMatrix_apply]
      split_ifs with h
      · symm
        rw [Finset.sum_eq_single ⟨c'.1 - p.1, Nat.lt_succ_of_le h.2⟩]
        · simp
        · intro m _ hm
          simp [Ne.symm hm]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · simp
    simp_rw [hinner1, hMd_entry, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
    conv_lhs =>
      arg 2
      ext p
      rw [Finset.sum_comm]
    symm
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hterm : ∀ c' : Fin (d + k),
        (Nat.choose r.1 p.1 : Polynomial (CoeffRing K n d)) * (-Polynomial.X) ^ (r.1 - p.1) *
          (Polynomial.C (MvPolynomial.X (i, m) : CoeffRing K n d) *
            if h : p.1 ≤ c'.1 ∧ c'.1 - p.1 ≤ d then
              if (⟨c'.1 - p.1, Nat.lt_succ_of_le h.2⟩ : Fin (d + 1)) = m then 1 else 0
            else 0) * shearRight (CoeffRing K n d) (d + k) c' c =
        Polynomial.C (MvPolynomial.X (i, m) : CoeffRing K n d) *
          ((Nat.choose r.1 p.1 : Polynomial (CoeffRing K n d)) * (-Polynomial.X) ^ (r.1 - p.1) *
            ((if h : p.1 ≤ c'.1 ∧ c'.1 - p.1 ≤ d then
              if (⟨c'.1 - p.1, Nat.lt_succ_of_le h.2⟩ : Fin (d + 1)) = m then 1 else 0
            else 0) * shearRight (CoeffRing K n d) (d + k) c' c)) := fun _ ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 2
    by_cases hpm : p.1 + m.1 < d + k
    · rw [Finset.sum_eq_single ⟨p.1 + m.1, hpm⟩]
      · simp only [shearRight, Matrix.of_apply]
        have hband : p.1 ≤ (⟨p.1 + m.1, hpm⟩ : Fin (d + k)).1 ∧
            (⟨p.1 + m.1, hpm⟩ : Fin (d + k)).1 - p.1 ≤ d := by
          dsimp only; omega
        rw [dite_eq_left hband]
        have hm_eq : (⟨(⟨p.1 + m.1, hpm⟩ : Fin (d + k)).1 - p.1,
            Nat.lt_succ_of_le hband.2⟩ : Fin (d + 1)) = m := by
          ext; dsimp only; omega
        rw [hm_eq, ite_eq_left rfl, one_mul]
        by_cases hc_le : c.1 ≤ (⟨p.1 + m.1, hpm⟩ : Fin (d + k)).1
        · have hc_le' : c.1 ≤ p.1 + m.1 := hc_le
          rw [ite_eq_left hc_le, ite_eq_left hc_le']
          rw [map_natCast]
        · have hc_le' : ¬ c.1 ≤ p.1 + m.1 := hc_le
          rw [ite_eq_right hc_le, ite_eq_right hc_le']
      · intro c' _ hc'
        split_ifs with hband heq
        · exfalso
          apply hc'
          ext
          have hval := congrArg Fin.val heq
          dsimp only at hval ⊢
          omega
        · exact zero_mul _
        · exact zero_mul _
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have hnot_le : ¬ c.1 ≤ p.1 + m.1 := by omega
      rw [ite_eq_right (fun h ↦ absurd h hnot_le)]
      refine Finset.sum_eq_zero fun c' _ ↦ ?_
      split_ifs with hband heq
      · exfalso
        have hval := congrArg Fin.val heq
        dsimp only at hval ⊢
        omega
      · exact zero_mul _
      · exact zero_mul _
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hbinom m]

private lemma det_mul_submatrix_mem_map_ideal
    {R α β : Type*} [CommRing R] [Fintype β]
    {m : ℕ} (J : Ideal R) (A : Matrix α β (Polynomial R))
    (B : Matrix β (Fin m) (Polynomial R)) (σ : Fin m → α)
    (hB : ∀ φ : Fin m → β, (B.submatrix φ id).det ∈ J.map Polynomial.C) :
    ((A * B).submatrix σ id).det ∈ J.map Polynomial.C := by
  let Jpoly := J.map Polynomial.C
  have hprod_sum : ∀ τ : Equiv.Perm (Fin m),
      (∏ s : Fin m, ((A * B).submatrix σ id) (τ s) s) =
        ∑ ψ : Fin m → β,
          (∏ s : Fin m, A (σ s) (ψ s)) * (∏ s : Fin m, B (ψ (τ s)) s) := by
    intro τ
    simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine (Equiv.arrowCongr τ.symm (Equiv.refl β)).sum_comp _ |>.symm.trans ?_
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv τ (fun s ↦ A (σ (τ s)) (ψ (τ s))) (fun s ↦ A (σ s) (ψ s))
      (fun _ ↦ rfl)
  rw [Matrix.det_apply]
  simp_rw [hprod_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine sum_mem fun ψ _ ↦ ?_
  have hfactor : (∑ τ : Equiv.Perm (Fin m), Equiv.Perm.sign τ •
      ((∏ s : Fin m, A (σ s) (ψ s)) * (∏ s : Fin m, B (ψ (τ s)) s))) =
      (∏ s : Fin m, A (σ s) (ψ s)) * (B.submatrix ψ id).det := by
    rw [Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    exact (mul_smul_comm (Equiv.Perm.sign τ) (∏ s : Fin m, A (σ s) (ψ s))
      (∏ s : Fin m, B (ψ (τ s)) s)).symm
  rw [hfactor]
  exact Jpoly.mul_mem_left _ (hB ψ)

/-- For every `1 ≤ k ≤ d`, every `(i₀, j₀) : CoeffVar n d`, and every `(d + k)`-row selection
`row`, some power `(MvPolynomial.X (i₀, j₀)) ^ N` multiplies `maximalMinorPoly K n d k row`
into `topMaximalMinorIdeal K n d`. -/
theorem X_pow_mul_maximalMinorPoly_mem_topMaximalMinorIdeal
    (K : Type*) [Field K] {n d k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (i₀ : Fin n) (j₀ : Fin (d + 1)) (row : Fin (d + k) → Fin k × Fin n) :
    ∃ N : ℕ, (MvPolynomial.X (i₀, j₀) : CoeffRing K n d) ^ N *
      maximalMinorPoly K n d k row ∈ topMaximalMinorIdeal K n d := by
  let R := CoeffRing K n d
  let J := topMaximalMinorIdeal K n d
  let Jpoly : Ideal (Polynomial R) := J.map Polynomial.C
  have htop_sheared : ∀ σ : Fin (d + d) → Fin d × Fin n,
      ((cascadingMatrix (Polynomial R) d n d (shearCoeff K n d)).submatrix σ id).det ∈ Jpoly := by
    intro σ
    rw [cascadingMatrix_shearCoeff_eq_mul K d n d]
    let Ld := shearLeft R d n
    let Md := (genericCascadingMatrix K d n d).map Polynomial.C
    let Ud := shearRight R (d + d)
    have hsub_mul : ((Ld * Md * Ud).submatrix σ id) = ((Ld * Md).submatrix σ id) * Ud := by
      ext s c
      simp [Matrix.mul_apply]
    rw [hsub_mul, Matrix.det_mul, det_shearRight, mul_one]
    refine det_mul_submatrix_mem_map_ideal J Ld Md σ fun φ ↦ ?_
    have hMd_det : (Md.submatrix φ id).det = Polynomial.C (maximalMinorPoly K n d d φ) := by
      rw [maximalMinorPoly_def, RingHom.map_det]
      congr 1
    rw [hMd_det]
    exact Ideal.mem_map_of_mem Polynomial.C (Ideal.subset_span ⟨φ, rfl⟩)
  have hminor_sheared : ∀ φ : Fin (d + k) → Fin k × Fin n,
      (shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)) ^ (d - k) *
        ((cascadingMatrix (Polynomial R) k n d (shearCoeff K n d)).submatrix φ id).det ∈
        Jpoly := by
    intro φ
    have haug := det_submatrix_cascadingMatrix_augmentTopMinorRow (R := Polynomial R)
      hk1 hkd (shearCoeff K n d) i₀ φ
    rw [← haug]
    exact htop_sheared (augmentTopMinorRow hk1 hkd i₀ φ)
  have hminor_orig :
      (shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)) ^ (d - k) *
        Polynomial.C (maximalMinorPoly K n d k row) ∈ Jpoly := by
    have hconj := cascadingMatrix_shearCoeff_eq_mul K k n d
    let Lk := shearLeft R k n
    let Mk := (genericCascadingMatrix K k n d).map Polynomial.C
    let Uk := shearRight R (d + k)
    have hLk_inv : Lk⁻¹ * Lk = 1 := Matrix.nonsing_inv_mul Lk (by simp [Lk, det_shearLeft])
    have hUk_inv : Uk * Uk⁻¹ = 1 := Matrix.mul_nonsing_inv Uk (by simp [Uk, det_shearRight])
    have hMk_eq : Mk = Lk⁻¹ * cascadingMatrix (Polynomial R) k n d (shearCoeff K n d) * Uk⁻¹ := by
      rw [hconj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLk_inv, Matrix.one_mul,
        Matrix.mul_assoc, hUk_inv, Matrix.mul_one]
    have hMk_det : Polynomial.C (maximalMinorPoly K n d k row) = (Mk.submatrix row id).det := by
      rw [maximalMinorPoly_def, RingHom.map_det]
      congr 1
    rw [hMk_det, hMk_eq]
    let Ms := cascadingMatrix (Polynomial R) k n d (shearCoeff K n d)
    have hsub_mul : ((Lk⁻¹ * Ms * Uk⁻¹).submatrix row id) =
        ((Lk⁻¹ * Ms).submatrix row id) * Uk⁻¹ := by
      ext s c
      simp [Matrix.mul_apply]
    rw [hsub_mul, Matrix.det_mul, mul_comm _ Uk⁻¹.det, mul_left_comm]
    refine Jpoly.mul_mem_left _ ?_
    have hprod_sum : ∀ τ : Equiv.Perm (Fin (d + k)),
        (∏ s : Fin (d + k), ((Lk⁻¹ * Ms).submatrix row id) (τ s) s) =
          ∑ ψ : Fin (d + k) → Fin k × Fin n,
            (∏ s : Fin (d + k), Lk⁻¹ (row s) (ψ s)) * (∏ s : Fin (d + k), Ms (ψ (τ s)) s) := by
      intro τ
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      rw [Fintype.prod_sum]
      refine (Equiv.arrowCongr τ.symm (Equiv.refl (Fin k × Fin n))).sum_comp _ |>.symm.trans ?_
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      exact Fintype.prod_equiv τ (fun s ↦ Lk⁻¹ (row (τ s)) (ψ (τ s))) (fun s ↦ Lk⁻¹ (row s) (ψ s))
        (fun _ ↦ rfl)
    rw [Matrix.det_apply]
    simp_rw [hprod_sum, Finset.smul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_mem fun ψ _ ↦ ?_
    have hfactor : (∑ τ : Equiv.Perm (Fin (d + k)),
        (shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)) ^ (d - k) *
          (Equiv.Perm.sign τ •
            ((∏ s : Fin (d + k), Lk⁻¹ (row s) (ψ s)) * (∏ s : Fin (d + k), Ms (ψ (τ s)) s)))) =
        (∏ s : Fin (d + k), Lk⁻¹ (row s) (ψ s)) *
          ((shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)) ^ (d - k) *
            (Ms.submatrix ψ id).det) := by
      rw [Matrix.det_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← mul_smul_comm, mul_left_comm]
      rfl
    rw [hfactor]
    exact Jpoly.mul_mem_left _ (hminor_sheared ψ)
  let Rq := R ⧸ J
  let mk : R →+* Rq := Ideal.Quotient.mk J
  let mapQ : Polynomial R →+* Polynomial Rq := Polynomial.mapRingHom mk
  have hmapQ_zero : mapQ ((shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)) ^ (d - k) *
      Polynomial.C (maximalMinorPoly K n d k row)) = 0 := by
    have hle : Jpoly ≤ RingHom.ker mapQ := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf
      rw [Ideal.mem_comap, RingHom.mem_ker]
      ext idx
      simp [mapQ, mk, Ideal.Quotient.eq_zero_iff_mem.mpr hf]
    exact RingHom.mem_ker.mp (hle hminor_orig)
  let u : Rq := mk (MvPolynomial.X (i₀, j₀))
  let locMap : Rq →+* Localization.Away u := algebraMap Rq (Localization.Away u)
  let mapLoc : Polynomial Rq →+* Polynomial (Localization.Away u) :=
    Polynomial.mapRingHom locMap
  have hmapLoc_zero : mapLoc (mapQ ((shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)) ^ (d - k) *
      Polynomial.C (maximalMinorPoly K n d k row))) = 0 := by
    rw [hmapQ_zero, map_zero]
  simp only [map_mul, map_pow, mapQ, mapLoc, Polynomial.coe_mapRingHom,
    Polynomial.map_C] at hmapLoc_zero
  let Qloc : Polynomial (Localization.Away u) :=
    ((shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)).map mk).map locMap
  have hQloc_coeff : Qloc.coeff j₀.1 = locMap u := by
    change (((shearCoeff K n d (i₀, ⟨0, Nat.zero_lt_succ d⟩)).map mk).map locMap).coeff j₀.1 =
      locMap u
    rw [Polynomial.coeff_map, Polynomial.coeff_map, coeff_shearCoeff_zero]
  have hQloc_nzd : Qloc ∈ nonZeroDivisors (Polynomial (Localization.Away u)) := by
    rw [Polynomial.mem_nonZeroDivisors_iff]
    intro a ha
    have ha_coeff := congr_arg (fun P : Polynomial (Localization.Away u) ↦ P.coeff j₀.1) ha
    rw [← Polynomial.C_mul', Polynomial.coeff_C_mul, hQloc_coeff, Polynomial.coeff_zero]
      at ha_coeff
    exact (IsLocalization.Away.algebraMap_isUnit u).mul_left_eq_zero.mp ha_coeff
  have hQloc_pow_nzd : Qloc ^ (d - k) ∈ nonZeroDivisors (Polynomial (Localization.Away u)) :=
    pow_mem hQloc_nzd (d - k)
  have hC_zero : Polynomial.C (locMap (mk (maximalMinorPoly K n d k row))) = 0 :=
    (mem_nonZeroDivisors_iff_left.mp hQloc_pow_nzd) _ hmapLoc_zero
  have hloc_zero : locMap (mk (maximalMinorPoly K n d k row)) = 0 := by
    simpa using congr_arg (fun P : Polynomial (Localization.Away u) ↦ P.coeff 0) hC_zero
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers u)] at hloc_zero
  obtain ⟨⟨_, ⟨N, rfl⟩⟩, hN_zero⟩ := hloc_zero
  refine ⟨N, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
  exact hN_zero

private lemma pow_irrelevantIdeal_mul_mem_aux
    {K : Type*} [CommRing K] {n d : ℕ} :
    ∀ (m : ℕ) (J : Ideal (CoeffRing K n d)) (N : CoeffVar n d → ℕ) (g : CoeffRing K n d),
      (∀ v : CoeffVar n d, (MvPolynomial.X v : CoeffRing K n d) ^ (N v) * g ∈ J) →
      (∑ v : CoeffVar n d, N v) < m →
      (irrelevantIdeal K n d) ^ m * Ideal.span {g} ≤ J
  | 0, _, _, _, _, hlt => by omega
  | m + 1, J, N, g, hN, hlt => by
    rw [pow_succ', Ideal.mul_assoc, Ideal.mul_le]
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem _ hv =>
      rcases hv with ⟨v₀, rfl⟩
      by_cases hNv₀ : N v₀ = 0
      · have hgJ : g ∈ J := by simpa [hNv₀] using hN v₀
        have hy_span : y ∈ Ideal.span {g} :=
          (Ideal.mul_le_right : (irrelevantIdeal K n d) ^ m * Ideal.span {g} ≤ Ideal.span {g}) hy
        have hyJ : y ∈ J := (Ideal.span_singleton_le_iff_mem J).mpr hgJ hy_span
        exact J.mul_mem_left _ hyJ
      · let J' : Ideal (CoeffRing K n d) := J.colon {MvPolynomial.X v₀}
        let N' : CoeffVar n d → ℕ := Function.update N v₀ (N v₀ - 1)
        have hN' : ∀ v : CoeffVar n d,
            (MvPolynomial.X v : CoeffRing K n d) ^ (N' v) * g ∈ J' := by
          intro v
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          by_cases hv : v = v₀
          · subst hv
            simp only [N', Function.update_self]
            have hpow_eq : ((MvPolynomial.X v : CoeffRing K n d) ^ (N v - 1) * g) *
                MvPolynomial.X v = (MvPolynomial.X v) ^ (N v) * g := by
              rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
            rw [hpow_eq]
            exact hN v
          · simp only [N', Function.update_of_ne hv]
            rw [mul_comm]
            exact J.mul_mem_left _ (hN v)
        have hsum_eq : (∑ v : CoeffVar n d, N' v) + 1 = ∑ v : CoeffVar n d, N v := by
          have h1 := Finset.sum_update_of_mem (Finset.mem_univ v₀) (f := N) (b := N v₀ - 1)
          have h2 := Finset.add_sum_erase Finset.univ N (Finset.mem_univ v₀)
          rw [Finset.sdiff_singleton_eq_erase] at h1
          dsimp only [N']
          omega
        have hlt' : (∑ v : CoeffVar n d, N' v) < m := by omega
        have hyJ' : y ∈ J' := pow_irrelevantIdeal_mul_mem_aux m J' N' g hN' hlt' hy
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hyJ'
        rwa [mul_comm]
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact J.add_mem ha hb
    | smul c a _ ha => rw [smul_mul_assoc]; exact J.smul_mem c ha

private lemma pow_irrelevantIdeal_mul_mem_of_forall_X_pow_mul_mem
    {K : Type*} [CommRing K] {n d : ℕ} {J : Ideal (CoeffRing K n d)} {g : CoeffRing K n d}
    (hpow : ∀ v : CoeffVar n d, ∃ N : ℕ, (MvPolynomial.X v : CoeffRing K n d) ^ N * g ∈ J) :
    ∃ M : ℕ, (irrelevantIdeal K n d) ^ M * Ideal.span {g} ≤ J := by
  choose N hN using hpow
  exact ⟨(∑ v : CoeffVar n d, N v) + 1,
    pow_irrelevantIdeal_mul_mem_aux ((∑ v : CoeffVar n d, N v) + 1) J N g hN (Nat.lt_succ_self _)⟩

/-- **Stevens' irrelevant-ideal saturation theorem (`Proposition 16`, `\label{prop:sat}`)**:
over any field `K` and for `2 ≤ n`, `1 ≤ d`, the saturation of the ideal `J_{d,n}` of
`(2 * d) × (2 * d)` maximal minors of `M_d` with respect to the irrelevant ideal
`m_{d,n} = ⟨a_{i,j}⟩` equals the resultant ideal `I_{d,n}`. -/
theorem idealSaturation_topMaximalMinorIdeal_eq_resultantIdeal
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    (topMaximalMinorIdeal K n d).idealSaturation (irrelevantIdeal K n d) =
      resultantIdeal K n d := by
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_idealSaturation_iff] at hf
    obtain ⟨N, hN⟩ := hf
    let v₀ : CoeffVar n d := (⟨0, by omega⟩, ⟨0, Nat.zero_lt_succ d⟩)
    have hv₀_mem : (MvPolynomial.X v₀ : CoeffRing K n d) ^ N ∈ (irrelevantIdeal K n d) ^ N :=
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self v₀)) N
    have hmul : f * (MvPolynomial.X v₀) ^ N ∈ resultantIdeal K n d :=
      topMaximalMinorIdeal_le_resultantIdeal K (by omega) hd
        (Ideal.mem_colon_set_iff.mp hN _ hv₀_mem)
    have hprime := isPrime_resultantIdeal K n d
    rcases hprime.mem_or_mem hmul with hf_res | hv₀_pow_res
    · exact hf_res
    · exfalso
      have hv₀_res : (MvPolynomial.X v₀ : CoeffRing K n d) ∈ resultantIdeal K n d :=
        hprime.mem_of_pow_mem N hv₀_pow_res
      rw [resultantIdeal_eq_ker_coeff K n d, RingHom.mem_ker] at hv₀_res
      change elimParamCoeffAlgHom K n d
        (MvPolynomial.X (⟨0, by omega⟩, ⟨0, Nat.zero_lt_succ d⟩)) = 0 at hv₀_res
      have h0_lt : (0 : Fin (d + 1)).1 < d := hd
      have heq := elimParamCoeffAlgHom_X_of_lt K n d ⟨0, by omega⟩ ⟨0, Nat.zero_lt_succ d⟩ h0_lt
      rw [heq] at hv₀_res
      exact MvPolynomial.X_ne_zero _ hv₀_res
  · rw [← span_maximalMinorSet_eq_resultantIdeal K hn hd, maximalMinorIdeal_def, Ideal.span_le]
    rintro g ⟨k, hk1, hkd, row, rfl⟩
    obtain ⟨M, hM⟩ := pow_irrelevantIdeal_mul_mem_of_forall_X_pow_mul_mem
      (fun ⟨i₀, j₀⟩ ↦ X_pow_mul_maximalMinorPoly_mem_topMaximalMinorIdeal K hk1 hkd i₀ j₀ row)
    change maximalMinorPoly K n d k row ∈
      (topMaximalMinorIdeal K n d).idealSaturation (irrelevantIdeal K n d)
    rw [Ideal.mem_idealSaturation_iff]
    refine ⟨M, Ideal.mem_colon_set_iff.mpr fun p hp ↦ ?_⟩
    rw [mul_comm]
    exact hM (Ideal.mul_mem_mul hp (Ideal.subset_span (Set.mem_singleton _)))

private lemma exists_X_pow_mul_mem_topMaximalMinorIdeal
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (v : CoeffVar n d)
    {f : CoeffRing K n d} (hf : f ∈ resultantIdeal K n d) :
    ∃ N : ℕ, (MvPolynomial.X v : CoeffRing K n d) ^ N * f ∈ topMaximalMinorIdeal K n d := by
  rw [← idealSaturation_topMaximalMinorIdeal_eq_resultantIdeal K hn hd,
    Ideal.mem_idealSaturation_iff] at hf
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, mul_comm f _ ▸ Ideal.mem_colon_set_iff.mp hN _
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self v)) N)⟩

/-- **Affine-chart ideal equality (`Proposition 16`, `\label{prop:sat}`)**: on every standard
distinguished open `D_+(a_{i,j})`, `J_{d,n}` and `I_{d,n}` generate the same ideal in
`K[a_{i,j}][a_{i_0,j_0}⁻¹]`. -/
theorem map_topMaximalMinorIdeal_localizationAway_eq
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (v : CoeffVar n d) :
    (topMaximalMinorIdeal K n d).map
        (algebraMap (CoeffRing K n d)
          (Localization.Away (MvPolynomial.X v : CoeffRing K n d))) =
      (resultantIdeal K n d).map
        (algebraMap (CoeffRing K n d)
          (Localization.Away (MvPolynomial.X v : CoeffRing K n d))) := by
  let S := Localization.Away (MvPolynomial.X v : CoeffRing K n d)
  let φ : CoeffRing K n d →+* S := algebraMap (CoeffRing K n d) S
  apply le_antisymm (Ideal.map_mono (topMaximalMinorIdeal_le_resultantIdeal K (by omega) hd))
  rw [Ideal.map_le_iff_le_comap]; intro f hf
  obtain ⟨N, hN⟩ := exists_X_pow_mul_mem_topMaximalMinorIdeal K hn hd v hf
  obtain ⟨u, hu⟩ := (IsLocalization.Away.algebraMap_isUnit (MvPolynomial.X v) :
    IsUnit (φ (MvPolynomial.X v)))
  have hmul : φ (MvPolynomial.X v ^ N * f) ∈ (topMaximalMinorIdeal K n d).map φ :=
    Ideal.mem_map_of_mem φ hN
  rw [map_mul, map_pow, ← hu] at hmul
  simpa [← mul_assoc, ← mul_pow] using Ideal.mul_mem_left _ (((u⁻¹ : Sˣ) : S) ^ N) hmul

/-- **Localized quotient isomorphism (`Proposition 16`)**: on every standard distinguished open
`D_+(a_{i,j})`, `K[a]/J_{d,n} → K[a]/I_{d,n}` induces a ring isomorphism on localizations. -/
noncomputable def localizationAwayQuotientEquiv_topMaximalMinorIdeal
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (v : CoeffVar n d) :
    Localization.Away (Ideal.Quotient.mk (topMaximalMinorIdeal K n d) (MvPolynomial.X v)) ≃+*
      Localization.Away (Ideal.Quotient.mk (resultantIdeal K n d) (MvPolynomial.X v)) := by
  let J := topMaximalMinorIdeal K n d; let I := resultantIdeal K n d
  let qJ := Ideal.Quotient.mk J; let qI := Ideal.Quotient.mk I
  let π : CoeffRing K n d ⧸ J →+* CoeffRing K n d ⧸ I :=
    Ideal.Quotient.factor (topMaximalMinorIdeal_le_resultantIdeal K (by omega) hd)
  let locJ := algebraMap (CoeffRing K n d ⧸ J) (Localization.Away (qJ (MvPolynomial.X v)))
  let locI := algebraMap (CoeffRing K n d ⧸ I) (Localization.Away (qI (MvPolynomial.X v)))
  let fwd : Localization.Away (qJ (MvPolynomial.X v)) →+*
      Localization.Away (qI (MvPolynomial.X v)) :=
    IsLocalization.Away.lift (qJ (MvPolynomial.X v)) (g := locI.comp π)
      (by simpa [π, qJ, qI] using IsLocalization.Away.algebraMap_isUnit (qI (MvPolynomial.X v)))
  let ψ : CoeffRing K n d ⧸ I →+* Localization.Away (qJ (MvPolynomial.X v)) :=
    Ideal.Quotient.lift I (locJ.comp qJ) fun f hf ↦ by
      obtain ⟨N, hN⟩ := exists_X_pow_mul_mem_topMaximalMinorIdeal K hn hd v hf
      rw [RingHom.comp_apply,
        IsLocalization.map_eq_zero_iff (Submonoid.powers (qJ (MvPolynomial.X v)))]
      exact ⟨⟨qJ (MvPolynomial.X v) ^ N, ⟨N, rfl⟩⟩, by
        change qJ (MvPolynomial.X v) ^ N * qJ f = 0
        rwa [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]⟩
  let bwd : Localization.Away (qI (MvPolynomial.X v)) →+*
      Localization.Away (qJ (MvPolynomial.X v)) :=
    IsLocalization.Away.lift (qI (MvPolynomial.X v)) (g := ψ)
      (by simpa [ψ, qI, qJ] using IsLocalization.Away.algebraMap_isUnit (qJ (MvPolynomial.X v)))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (qI (MvPolynomial.X v)))
    apply Ideal.Quotient.ringHom_ext; refine RingHom.ext fun f ↦ ?_
    change fwd (bwd (locI (qI f))) = locI (qI f)
    simp only [fwd, bwd, locI, locJ, IsLocalization.Away.lift_eq, ψ, qI, qJ,
      Ideal.Quotient.lift_mk, RingHom.comp_apply, π, Ideal.Quotient.factor_mk]
  · apply IsLocalization.ringHom_ext (Submonoid.powers (qJ (MvPolynomial.X v)))
    apply Ideal.Quotient.ringHom_ext; refine RingHom.ext fun f ↦ ?_
    change bwd (fwd (locJ (qJ f))) = locJ (qJ f)
    simp only [fwd, bwd, locI, locJ, IsLocalization.Away.lift_eq, ψ, qI, qJ,
      Ideal.Quotient.lift_mk, RingHom.comp_apply, π, Ideal.Quotient.factor_mk]

section ProjectiveSchemeEquiv
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The top maximal minor ideal `J_{d,n}` is homogeneous with respect to total degree. -/
theorem isHomogeneous_topMaximalMinorIdeal (K : Type*) [CommRing K] (n d : ℕ) :
    (topMaximalMinorIdeal K n d).IsHomogeneous (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K)
      := by
  have hgen : ∀ f ∈ topMaximalMinorSet K n d,
      SetLike.IsHomogeneousElem (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K) f := by
    rintro _ ⟨row, rfl⟩
    refine ⟨d + d, (MvPolynomial.mem_homogeneousSubmodule (d + d) _).2 ?_⟩
    rw [maximalMinorPoly_def, Matrix.det_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
    have hprod : (∏ c : Fin (d + d),
        ((genericCascadingMatrix K d n d).submatrix row id) (σ c) c).IsHomogeneous (d + d) := by
      simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun c : Fin (d + d) ↦ ((genericCascadingMatrix K d n d).submatrix row id) (σ c) c)
        (fun _ ↦ 1) fun c _ ↦ by
          simp only [Matrix.submatrix_apply, id_eq]; rcases hrow : row (σ c) with ⟨r, i⟩
          rw [genericCascadingMatrix_apply]; split_ifs
          · exact MvPolynomial.isHomogeneous_X K _
          · exact MvPolynomial.isHomogeneous_zero (CoeffVar n d) K 1
    have hmul : Equiv.Perm.sign σ •
        (∏ c : Fin (d + d), ((genericCascadingMatrix K d n d).submatrix row id) (σ c) c) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : K) *
          (∏ c : Fin (d + d), ((genericCascadingMatrix K d n d).submatrix row id) (σ c) c) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    exact hmul ▸ MvPolynomial.IsHomogeneous.C_mul hprod _
  change (Submodule.span (CoeffRing K n d) (topMaximalMinorSet K n d)).IsHomogeneous _
  rw [Submodule.span_eq_iSup_of_singleton_spans]
  exact Ideal.IsHomogeneous.iSup fun f ↦ Ideal.IsHomogeneous.iSup fun hf ↦
    Ideal.isHomogeneous_span_singleton _ (hgen f hf)

/-- **Projective zero-locus equality (`Proposition 16`, `\label{prop:sat}`)**: `J_{d,n}` and
`I_{d,n}` cut out the same closed subset of `Proj K[a_{i,j}]`. -/
theorem zeroLocus_topMaximalMinorIdeal_projectiveSpectrum_eq
    (K : Type*) [Field K] {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) :
    ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K)
        (topMaximalMinorIdeal K n d : Set (CoeffRing K n d)) =
      ProjectiveSpectrum.zeroLocus (MvPolynomial.homogeneousSubmodule (CoeffVar n d) K)
        (resultantIdeal K n d : Set (CoeffRing K n d)) := by
  refine Set.Subset.antisymm (fun p hp ↦ ?_)
    (ProjectiveSpectrum.zeroLocus_anti_mono_ideal _
      (topMaximalMinorIdeal_le_resultantIdeal K (by omega) hd))
  have hex : ∃ v : CoeffVar n d, (MvPolynomial.X v : CoeffRing K n d) ∉ p.asHomogeneousIdeal := by
    by_contra hall; push Not at hall; apply p.not_irrelevant_le; intro f hf
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hf
    have hf0 : ((DirectSum.Decomposition.decompose' f 0 :
        MvPolynomial.homogeneousSubmodule (CoeffVar n d) K 0) : CoeffRing K n d) = 0 := hf
    rw [MvPolynomial.decomposition.decompose'_apply (σ := CoeffVar n d) (R := K),
      MvPolynomial.homogeneousComponent_zero] at hf0
    have hle : irrelevantIdeal K n d ≤ p.asHomogeneousIdeal.toIdeal :=
      Ideal.span_le.2 (by rintro _ ⟨v, rfl⟩; exact hall v)
    refine hle ?_
    rw [MvPolynomial.as_sum f]; refine Ideal.sum_mem _ fun e he ↦ ?_
    have he_ne : e ≠ 0 := by
      intro h0; subst h0
      have h0c := congrArg (fun q : CoeffRing K n d ↦ q.coeff 0) hf0
      simp only [MvPolynomial.coeff_C, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at h0c
      exact (MvPolynomial.mem_support_iff.1 he) h0c
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 he_ne
    obtain ⟨u, hu⟩ := exists_add_of_le (Finsupp.single_le_iff.2
      (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv))))
    have hmon : MvPolynomial.monomial e (f.coeff e) =
        MvPolynomial.monomial u (f.coeff e) * MvPolynomial.X v := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, add_comm, ← hu]
    exact hmon ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
  obtain ⟨v, hv⟩ := hex; intro f hf
  obtain ⟨N, hN⟩ := exists_X_pow_mul_mem_topMaximalMinorIdeal K hn hd v hf
  exact (p.isPrime.mem_or_mem (hp hN)).resolve_left fun hvpow ↦
    hv (p.isPrime.mem_of_pow_mem N hvpow)

end ProjectiveSchemeEquiv

end Saturation

/-! ### 3. Specialization to `d = 2, n = 3` (`Example 17`) -/

section ExampleTwoThree

/-- For `d = 2` and `n = 3`, the resultant ideal `I_{2,3}` has projective Hilbert dimension `6`
and degree `6` (`Example 17`). -/
theorem hasHilbertDimDeg_resultantIdeal_two_three (K : Type*) [Field K] :
    MvPolynomial.HasHilbertDimDeg (resultantIdeal K 3 2) 6 6 :=
  hasHilbertDimDeg_resultantIdeal K (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)

/-- For `d = 2` and `n = 3`, the `7` reduced minor walk determinants form a Gröbner basis of
`I_{2,3}` under `cascadingMonomialOrder 3 2` (`Example 17`). -/
theorem isGroebnerBasis_reducedMinorSet_two_three (K : Type*) [Field K] :
    (cascadingMonomialOrder 3 2).IsGroebnerBasis (reducedMinorSet K 3 2) (resultantIdeal K 3 2) :=
  isGroebnerBasis_reducedMinorSet K (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)

/-- For `d = 2` and `n = 3`, the saturation of the ideal `J_{2,3}` of `4 × 4` maximal minors of
`M_2` with respect to the irrelevant ideal `m_{2,3}` equals `I_{2,3}` (`Example 17`). -/
theorem idealSaturation_topMaximalMinorIdeal_two_three (K : Type*) [Field K] :
    (topMaximalMinorIdeal K 3 2).idealSaturation (irrelevantIdeal K 3 2) =
      resultantIdeal K 3 2 :=
  idealSaturation_topMaximalMinorIdeal_eq_resultantIdeal K (by decide : 2 ≤ 3) (by decide : 1 ≤ 2)

end ExampleTwoThree

/-! ### 4. Necessity and Cardinality Witnesses (`Lemma 11` and `Proposition 12`) -/

section NecessityAndCardinalityWitnesses

/-- Necessity witness for the symmetric inequality `u_{s+1} ≤ u_{s-1}` in Lemma 11
(`\label{lem:reduced}`) of `arXiv:2306.02085v3`: for `n = 3, d = 2`, the walk
`((0, 0), (2, 1), (1, 1), (2, 2))` (in 0-based coordinates) satisfies all other conditions of
Lemma 11 (including `u_{s+2} ≤ u_s`) universally over `s`, yet violates `u_{s+1} ≤ u_{s-1}` and
is not reduced because deleting `(2, 1)` leaves the valid minor walk
`((0, 0), (1, 1), (2, 2))`. -/
theorem lemma7_counterexample_not_reduced :
    let w : Fin 4 → Fin 3 × Fin 3 := ![(0, 0), (2, 1), (1, 1), (2, 2)]
    let wSub : Fin 3 → Fin 3 × Fin 3 := ![(0, 0), (1, 1), (2, 2)]
    IsMinorWalk 3 2 4 w ∧
      (∀ s : Fin 4, ∀ hs : s.1 + 1 < 4, (w s).2.1 ≤ (w ⟨s.1 + 1, hs⟩).2.1) ∧
      ((w 1).2.1 = 1 ∧ (w 2).2.1 = 2 - 1) ∧
      (∀ s : Fin 4, ∀ hs1 : s.1 + 1 < 4, (w ⟨s.1 + 1, hs1⟩).2.1 = (w s).2.1 →
        1 ≤ s.1 ∧ s.1 + 2 < 4 ∧
          (∀ hs0 : s.1 - 1 < 4, (w s).2.1 = (w ⟨s.1 - 1, hs0⟩).2.1 + 1) ∧
          (∀ hs2 : s.1 + 2 < 4, (w ⟨s.1 + 2, hs2⟩).2.1 = (w ⟨s.1 + 1, hs1⟩).2.1 + 1) ∧
          (∀ hs2 : s.1 + 2 < 4, (w ⟨s.1 + 2, hs2⟩).1.1 ≤ (w s).1.1) ∧
          (w ⟨s.1 + 1, hs1⟩).1.1 < (w s).1.1) ∧
      ¬ IsReducedMinorWalk 3 2 4 w ∧
      IsMinorWalk 3 2 3 wSub ∧
      Set.range wSub ⊆ Set.range w := by
  dsimp only
  refine ⟨⟨by decide, fun s hs ↦ by revert hs; fin_cases s <;> decide, by decide, by decide⟩,
    fun s hs ↦ by revert hs; fin_cases s <;> decide, by decide,
    fun s hs1 hplat ↦ by revert hs1 hplat; fin_cases s <;> decide, ?_,
    ⟨by decide, fun s hs ↦ by revert hs; fin_cases s <;> decide, by decide, by decide⟩, ?_⟩
  · intro hred
    have h2 := ((isReducedMinorWalk_iff.1 hred).2.2.2 ⟨1, by decide⟩ (by decide)
      (by decide)).2.2.2.2.2.1 (by decide)
    revert h2; decide
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Concrete cardinality witness for `S_{s,t}` in Proposition 12 (`\label{prop:V(ltG)}`) of
`arXiv:2306.02085v3`: for `n = 3, d = 2` and `(s, t) = (0, 0)` (0-based), `hittingSet 3 2 0 0`
has cardinality `2 = n - 1` (distinct from `d - 1 = 1` when `n ≠ d`). -/
theorem prop8_counterexample_hittingSet_card :
    (hittingSet 3 2 ⟨0, by decide⟩ ⟨0, by decide⟩).card = 2 ∧ 2 ≠ 2 - 1 := by
  refine ⟨?_, by decide⟩
  exact card_hittingSet (by decide : 1 ≤ 3) ⟨0, by decide⟩ ⟨0, by decide⟩

end NecessityAndCardinalityWitnesses

end Papers.arxiv_2306_02085
