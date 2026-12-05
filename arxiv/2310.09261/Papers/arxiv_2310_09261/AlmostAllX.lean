module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Gregor Kemper, "Global
   Positioning: the Uniqueness Question and a New Solution Method", arXiv:2310.09261 (v1),
   https://arxiv.org/abs/2310.09261v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09261.Defs
public import Papers.arxiv_2310_09261.SolutionMethod
public import Papers.arxiv_2310_09261.Elimination

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Section 5: Uniqueness for Almost All Positions

This module formalizes Section 5 of Mireille Boutin and Gregor Kemper,
*Global Positioning: the Uniqueness Question and a New Solution Method* (`arXiv:2310.09261v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `Papers.arxiv_2310_09261.posMonomialEvalMatrix_rank_eq`: rank of `M^+(b_1, ..., b_m)` for
  nonzero affinely independent points (Claim in ).
* `Papers.arxiv_2310_09261.monomialEvalMatrix_rank_eq`: full row rank `n + 2` of the degree-`≤ 2`
  monomial evaluation matrix `M(a_1, ..., a_{n+2})`.
* `Papers.arxiv_2310_09261.proposition_pM5`: existence of a nonzero real polynomial `f` whose
  nonvanishing locus ensures nonsingularity of all `2^{n+2}` signed-distance matrices.
* `Papers.arxiv_2310_09261.theorem_tM5`: uniqueness of solutions to  and
   on a dense open subset of `ℝ^n` when `m ≥ n + 2`.
* `Papers.arxiv_2310_09261.tildeF`, `Papers.arxiv_2310_09261.evalPoint_tildeF`,
  `Papers.arxiv_2310_09261.remark_rM5`: explicit polynomial `\tilde f`.

## Source correspondence

* `unknown_emission.tex`, Section 5 (`sAlmost`, lines 1990–2525): , ,
  , , , , ,
  , , , , ,
  , .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_09261

open scoped RealInnerProductSpace Cardinal Topology Matrix
open Matrix Finset

noncomputable section

/-! ### Monomial evaluation matrices -/

private lemma posMonomial_single_deg {n : ℕ} (k : Fin n) {d : Fin 3} (hd : 1 ≤ d.val) :
    1 ≤ (∑ l : Fin n, ((if l = k then d else 0 : Fin 3) : ℕ)) ∧
      (∑ l : Fin n, ((if l = k then d else 0 : Fin 3) : ℕ)) ≤ 2 := by
  have ht (l : Fin n) : ((if l = k then d else 0 : Fin 3) : ℕ) = if l = k then d.val else 0 := by
    split_ifs <;> rfl
  simp_rw [ht, Finset.sum_ite_eq']
  simp [hd, Nat.le_of_lt_succ d.isLt]

private lemma posMonomial_pair_deg {n : ℕ} {k₁ k₂ : Fin n} (hne : k₁ ≠ k₂) :
    1 ≤ (∑ l : Fin n, ((if l = k₁ then (1 : Fin 3)
        else if l = k₂ then (1 : Fin 3) else 0 : Fin 3) : ℕ)) ∧
      (∑ l : Fin n, ((if l = k₁ then (1 : Fin 3)
        else if l = k₂ then (1 : Fin 3) else 0 : Fin 3) : ℕ)) ≤ 2 := by
  have ht (l : Fin n) :
      ((if l = k₁ then (1 : Fin 3) else if l = k₂ then (1 : Fin 3) else 0 : Fin 3) : ℕ) =
        (if l = k₁ then 1 else 0) + (if l = k₂ then 1 else 0) := by
    by_cases h1 : l = k₁ <;> [ (subst h1; simp [hne]);
      by_cases h2 : l = k₂ <;> [ (subst h2; simp [hne.symm]); simp [h1, h2] ] ]
  simp_rw [ht, Finset.sum_add_distrib]; simp

private lemma linearIndependent_posMonomialEvalMatrix_row :
    ∀ {n m : ℕ} {b : Fin m → EuclideanSpace ℝ (Fin n)},
      AffineIndependent ℝ b → (∀ i : Fin m, b i ≠ 0) →
      LinearIndependent ℝ (posMonomialEvalMatrix b).row
  | 0, _, _, _, hnz => by
    rw [Fintype.linearIndependent_iff]; intro c _ i
    exact (hnz i (by ext j; exact j.elim0)).elim
  | n + 1, m, b, haff, hnz => by
    classical
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcol (e : PosDegLeTwoMonomial (n + 1)) :
        ∑ i : Fin m, c i * posMonomialEvalMatrix b i e = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using congr_fun hc e
    let e0 : PosDegLeTwoMonomial (n + 1) :=
      ⟨fun l ↦ if l = 0 then 1 else 0, posMonomial_single_deg 0 (by decide)⟩
    let e0sq : PosDegLeTwoMonomial (n + 1) :=
      ⟨fun l ↦ if l = 0 then 2 else 0, posMonomial_single_deg 0 (by decide)⟩
    have he0 (i : Fin m) : posMonomialEvalMatrix b i e0 = b i 0 := by
      simp only [posMonomialEvalMatrix_apply, e0]
      rw [Finset.prod_eq_single 0 (fun l _ hl ↦ by simp [hl])
        (fun h ↦ (h (Finset.mem_univ 0)).elim)]
      simp
    have he0sq (i : Fin m) : posMonomialEvalMatrix b i e0sq = b i 0 * b i 0 := by
      simp only [posMonomialEvalMatrix_apply, e0sq]
      rw [Finset.prod_eq_single 0 (fun l _ hl ↦ by simp [hl])
        (fun h ↦ (h (Finset.mem_univ 0)).elim)]
      simp [sq]
    let w : Fin m → ℝ := fun i ↦ c i * b i 0
    have hw_sum : ∑ i : Fin m, w i = 0 := by
      have h1 := hcol e0; simp_rw [he0] at h1; exact h1
    have hw_coord : ∀ k : Fin (n + 1), ∑ i : Fin m, w i * b i k = 0 := by
      refine Fin.cases ?_ (fun j ↦ ?_)
      · have h1 := hcol e0sq; simp_rw [he0sq] at h1; simpa [w, mul_assoc] using h1
      · let ek : PosDegLeTwoMonomial (n + 1) :=
          ⟨fun l ↦ if l = 0 then 1 else if l = j.succ then 1 else 0,
            posMonomial_pair_deg (Fin.succ_ne_zero j).symm⟩
        have hek (i : Fin m) : posMonomialEvalMatrix b i ek = b i 0 * b i j.succ := by
          simp only [posMonomialEvalMatrix_apply, ek]
          have ht (l : Fin (n + 1)) :
              b i l ^ ((if l = 0 then (1 : Fin 3)
                else if l = j.succ then (1 : Fin 3) else 0 : Fin 3) : ℕ) =
                (if l = 0 then b i 0 else 1) * (if l = j.succ then b i j.succ else 1) := by
            by_cases h0 : l = 0 <;> [ (subst h0; simp [(Fin.succ_ne_zero j).symm]);
              by_cases hs : l = j.succ <;> [ (subst hs; simp [Fin.succ_ne_zero j]);
                simp [h0, hs] ] ]
          simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
        have h1 := hcol ek; simp_rw [hek] at h1; simpa [w, mul_assoc] using h1
    have hw_vsub : Finset.univ.weightedVSub b w = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum
        (0 : EuclideanSpace ℝ (Fin (n + 1))), Finset.weightedVSubOfPoint_apply]
      ext k; simp [smul_eq_mul, hw_coord k]
    have hc_nz : ∀ i : Fin m, b i 0 ≠ 0 → c i = 0 := fun i hbi0 ↦
      (mul_eq_zero.mp ((affineIndependent_iff_of_fintype ℝ b).mp
        haff w hw_sum hw_vsub i)).resolve_right hbi0
    let I := {i : Fin m // b i 0 = 0}
    let m' := Fintype.card I
    let eI : I ≃ Fin m' := Fintype.equivFin I
    let b' : Fin m' → EuclideanSpace ℝ (Fin n) :=
      fun k ↦ WithLp.toLp 2 (fun j : Fin n ↦ b (eI.symm k).1 j.succ)
    have haff' : AffineIndependent ℝ b' := by
      rw [affineIndependent_iff_of_fintype]; intro w' hw'sum hw'vsub k
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw'sum
        (0 : EuclideanSpace ℝ (Fin n)), Finset.weightedVSubOfPoint_apply] at hw'vsub
      have hsub : AffineIndependent ℝ (fun q : Fin m' ↦ b (eI.symm q).1) :=
        haff.comp_embedding ⟨fun q ↦ (eI.symm q).1, fun _ _ h ↦ eI.symm.injective (Subtype.ext h)⟩
      have hvsub : Finset.univ.weightedVSub (fun q : Fin m' ↦ b (eI.symm q).1) w' = 0 := by
        rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw'sum
          (0 : EuclideanSpace ℝ (Fin (n + 1))), Finset.weightedVSubOfPoint_apply]
        ext l; simp only [vsub_eq_sub, sub_zero, PiLp.zero_apply]
        have hsum_l : (∑ q : Fin m', w' q • b (eI.symm q).1) l =
            ∑ q : Fin m', w' q * b (eI.symm q).1 l := by simp [smul_eq_mul]
        rw [hsum_l]
        refine Fin.cases (Finset.sum_eq_zero fun q _ ↦ by rw [(eI.symm q).2, mul_zero])
          (fun j ↦ ?_) l
        simpa [b', vsub_eq_sub, sub_zero, smul_eq_mul] using
          congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hw'vsub
      exact (affineIndependent_iff_of_fintype ℝ _).mp hsub w' hw'sum hvsub k
    have hnz' : ∀ k : Fin m', b' k ≠ 0 := fun k hk ↦ by
      apply hnz (eI.symm k).1; ext l
      refine Fin.cases (eI.symm k).2 (fun j ↦ ?_) l
      simpa [b'] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hk
    have hIH := linearIndependent_posMonomialEvalMatrix_row (n := n) (m := m') haff' hnz'
    let c' : Fin m' → ℝ := fun k ↦ c (eI.symm k).1
    have hc' : ∑ k : Fin m', c' k • (posMonomialEvalMatrix b').row k = 0 := by
      ext e'
      let e : PosDegLeTwoMonomial (n + 1) :=
        ⟨Fin.cons 0 e'.1, by
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, zero_add]
          exact e'.2⟩
      have he_apply (i : Fin m) (hi0 : b i 0 = 0) :
          posMonomialEvalMatrix b i e = posMonomialEvalMatrix b' (eI ⟨i, hi0⟩) e' := by
        simp only [posMonomialEvalMatrix_apply, e, Fin.prod_univ_succ, Fin.cons_zero,
          Fin.cons_succ, Fin.val_zero, pow_zero, one_mul, b']
        exact Finset.prod_congr rfl fun j _ ↦ by simp
      have hsum_eq :
          (∑ i : Fin m, c i * posMonomialEvalMatrix b i e) =
            ∑ k : Fin m', c' k * posMonomialEvalMatrix b' k e' := by
        calc ∑ i : Fin m, c i * posMonomialEvalMatrix b i e
            = ∑ i : Fin m, if b i 0 = 0 then c i * posMonomialEvalMatrix b i e else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by
                by_cases h : b i 0 = 0 <;> [simp [h]; simp [h, hc_nz i h]]
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ b i 0 = 0),
                c i * posMonomialEvalMatrix b i e := (Finset.sum_filter _ _).symm
          _ = ∑ i : I, c i.1 * posMonomialEvalMatrix b i.1 e := by
              rw [← Finset.sum_coe_sort]
              exact Fintype.sum_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun _ ↦ rfl
          _ = ∑ k : Fin m', c' k * posMonomialEvalMatrix b' k e' :=
              Fintype.sum_equiv eI _ _ fun i ↦ by
                simp only [c', Equiv.symm_apply_apply]; rw [he_apply i.1 i.2]
      have h1 := hcol e; rw [hsum_eq] at h1
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using h1
    have hc'_zero := (Fintype.linearIndependent_iff.mp hIH) c' hc'
    intro i; by_cases hi0 : b i 0 = 0
    · simpa [c'] using hc'_zero (eI ⟨i, hi0⟩)
    · exact hc_nz i hi0

/-- Rank of `posMonomialEvalMatrix b` equals `m` whenever `b_1, ..., b_m ∈ ℝ^n \ {0}` are
affinely independent (Claim in ). -/
theorem posMonomialEvalMatrix_rank_eq {m n : ℕ}
    {b : Fin m → EuclideanSpace ℝ (Fin n)} (haff : AffineIndependent ℝ b)
    (hnz : ∀ i : Fin m, b i ≠ 0) :
    (posMonomialEvalMatrix b).rank = m := by
  rw [Matrix.rank_eq_finrank_span_row,
    finrank_span_eq_card (linearIndependent_posMonomialEvalMatrix_row haff hnz), Fintype.card_fin]

private lemma exists_affineSpan_top_finset {m n : ℕ} (hn : 1 ≤ n)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (hinj : Function.Injective a)
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) :
    ∃ S : Finset (Fin m),
      S.card = n + 1 ∧
      AffineIndependent ℝ (fun i : S ↦ a i.1) ∧
      affineSpan ℝ (a '' (S : Set (Fin m))) = ⊤ := by
  classical
  have hspan_top := (not_mem_affineHyperplane_iff_affineSpan_eq_top hn a).mp hnh
  obtain ⟨t, ht_sub, ht_span, ht_aff⟩ :=
    exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin n)) (Set.range a)
  rw [hspan_top] at ht_span
  have ht_ne := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ _ _ ht_span
  obtain ⟨S, hS_img⟩ : ∃ S : Finset (Fin m), a '' (S : Set (Fin m)) = t := by
    refine ⟨Finset.univ.filter fun i ↦ a i ∈ t, ?_⟩
    ext y; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hi, h⟩ ↦ h ▸ hi, fun hy ↦ by obtain ⟨i, rfl⟩ := ht_sub hy; exact ⟨i, hy, rfl⟩⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy⟩ := ht_ne; rw [← hS_img] at hy; obtain ⟨i, hi, _⟩ := hy; exact ⟨i, hi⟩
  let emb : S ↪ t :=
    ⟨fun i ↦ ⟨a i.1, hS_img ▸ ⟨i.1, i.2, rfl⟩⟩,
      fun _ _ hij ↦ Subtype.ext (hinj (Subtype.mk.inj hij))⟩
  have hS_aff : AffineIndependent ℝ (fun i : S ↦ a i.1) := by
    convert ht_aff.comp_embedding emb; rfl
  have hS_span : affineSpan ℝ (a '' (S : Set (Fin m))) = ⊤ := by rw [hS_img, ht_span]
  have hdir_top : vectorSpan ℝ (Set.range fun i : S ↦ a i.1) = ⊤ := by
    have hr : Set.range (fun i : S ↦ a i.1) = a '' (S : Set (Fin m)) := by ext y; simp
    rw [hr, ← direction_affineSpan, hS_span, AffineSubspace.direction_top]
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  have hfin := hS_aff.finrank_vectorSpan (n := S.card - 1) (by rw [Fintype.card_coe]; omega)
  rw [hdir_top, finrank_top, finrank_euclideanSpace_fin] at hfin
  exact ⟨S, by omega, hS_aff, hS_span⟩

/-- For `n ≥ 1` and `n + 2` distinct points `a_0, ..., a_{n+1} ∈ ℝ^n` not lying on a common affine
hyperplane, the degree-`≤ 2` monomial evaluation matrix `monomialEvalMatrix a` has rank `n + 2`. -/
theorem monomialEvalMatrix_rank_eq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin (n + 2) → EuclideanSpace ℝ (Fin n)} (hinj : Function.Injective a)
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) :
    (monomialEvalMatrix a).rank = n + 2 := by
  classical
  obtain ⟨S, hS_card, hS_aff, _⟩ := exists_affineSpan_top_finset hn hinj hnh
  have hcompl : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hS_card]
    omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcompl
  have hS_eq : S = Finset.univ.erase i₀ := by
    ext i
    have hmem : i ∉ S ↔ i = i₀ := by
      simpa using show i ∈ Finset.univ \ S ↔ i ∈ ({i₀} : Finset (Fin (n + 2))) by rw [hi₀_eq]
    rw [← not_iff_not, Finset.mem_erase]; simp [hmem]
  let e : S ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simpa using hS_card)
  let b : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := fun k ↦ a (e.symm k).1 - a i₀
  have haff_b : AffineIndependent ℝ b := by
    have hadd := (hS_aff.comp_embedding e.symm.toEmbedding).vadd (v := -a i₀)
    convert hadd using 1; ext k j; simp [b, vadd_eq_add, sub_eq_neg_add]
  have hnz_b : ∀ k : Fin (n + 1), b k ≠ 0 := fun k hk ↦
    (Finset.mem_erase.mp (by rw [← hS_eq]; exact (e.symm k).2)).1 (hinj (sub_eq_zero.mp hk))
  have hli : LinearIndependent ℝ (monomialEvalMatrix a).row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hcol (d : DegLeTwoMonomial n) :
        ∑ i : Fin (n + 2), c i * monomialEvalMatrix a i d = 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using congr_fun hc d
    have hc_sum : ∑ i : Fin (n + 2), c i = 0 := by
      simpa [evalDegLeTwoMonomial_def] using hcol ⟨0, by simp⟩
    have hc_rest : ∀ k : Fin (n + 1), c (e.symm k).1 = 0 := by
      refine Fintype.linearIndependent_iff.mp
        (linearIndependent_posMonomialEvalMatrix_row haff_b hnz_b) (fun k ↦ c (e.symm k).1) ?_
      ext ed
      let p : MvPolynomial (Fin n) ℝ :=
        ∏ j : Fin n, (MvPolynomial.X j - MvPolynomial.C (a i₀ j)) ^ (ed.1 j : ℕ)
      have hp_eval (x : EuclideanSpace ℝ (Fin n)) :
          evalPoint x p = ∏ j : Fin n, (x j - a i₀ j) ^ (ed.1 j : ℕ) := by
        simp [p, evalPoint_def, map_prod]
      have hp_i0 : evalPoint (a i₀) p = 0 := by
        rw [hp_eval]
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < (ed.1 j₀ : ℕ) := by
          by_contra hnone; push Not at hnone
          have h0 : ∑ j : Fin n, (ed.1 j : ℕ) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnone j)
          linarith [ed.2.1]
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Nat.ne_of_gt hj₀])
      have hp_deg : p.totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_finsetProd _ _).trans <| (Finset.sum_le_sum fun j _ ↦
          (MvPolynomial.totalDegree_pow _ _).trans <| Nat.mul_le_mul_left _ <|
            (MvPolynomial.totalDegree_sub _ _).trans
              (max_le (MvPolynomial.totalDegree_X _).le (by simp))).trans (by simpa using ed.2.2)
      have heval_lin (x : EuclideanSpace ℝ (Fin n)) :
          evalPoint x p = ∑ d ∈ p.support, p.coeff d * ∏ j : Fin n, x j ^ d j := by
        conv_lhs => rw [MvPolynomial.as_sum p]
        simp only [evalPoint_def, map_sum, MvPolynomial.eval_monomial]
        refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 1
        exact Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
      have hterm0 : ∀ d ∈ p.support,
          ∑ i : Fin (n + 2), c i * ∏ j : Fin n, a i j ^ d j = 0 := fun d hd ↦ by
        have hd_deg : ∑ j : Fin n, d j ≤ 2 := by
          have := MvPolynomial.le_totalDegree hd
          have hs : d.sum (fun _ k ↦ k) = ∑ j : Fin n, d j := Finsupp.sum_fintype _ _ fun _ ↦ rfl
          omega
        exact hcol ⟨fun j ↦ ⟨d j, by
          have := Finset.single_le_sum (f := fun l : Fin n ↦ d l)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          omega⟩, hd_deg⟩
      have hp_sum : ∑ i : Fin (n + 2), c i * evalPoint (a i) p = 0 := by
        calc ∑ i : Fin (n + 2), c i * evalPoint (a i) p
            = ∑ i : Fin (n + 2), ∑ d ∈ p.support, c i * (p.coeff d * ∏ j : Fin n, a i j ^ d j) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [heval_lin, Finset.mul_sum]
          _ = ∑ d ∈ p.support, p.coeff d * ∑ i : Fin (n + 2), c i * ∏ j : Fin n, a i j ^ d j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun d _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 0 := Finset.sum_eq_zero fun d hd ↦ by rw [hterm0 d hd, mul_zero]
      have hsplit :
          (∑ i : Fin (n + 2), c i * evalPoint (a i) p) =
            ∑ k : Fin (n + 1), c (e.symm k).1 * posMonomialEvalMatrix b k ed := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i * evalPoint (a i) p)
          (Finset.mem_univ i₀), hp_i0, mul_zero, zero_add, ← hS_eq, ← Finset.sum_coe_sort S]
        exact Fintype.sum_equiv e _ _ fun i ↦ by
          simp only [Equiv.symm_apply_apply, hp_eval, posMonomialEvalMatrix_apply, b,
            PiLp.sub_apply]
      rw [hsplit] at hp_sum
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using hp_sum
    intro i; by_cases hi : i = i₀
    · subst hi
      have hsplit : (∑ j : Fin (n + 2), c j) = c i + ∑ j : S, c j.1 := by
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i), ← hS_eq,
          ← Finset.sum_coe_sort S]
      have hrest0 : ∑ j : S, c j.1 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simpa using hc_rest (e j)
      linarith [hc_sum, hsplit, hrest0]
    · exact by
        simpa using hc_rest (e ⟨i, by rw [hS_eq, Finset.mem_erase]; exact ⟨hi, Finset.mem_univ i⟩⟩)
  rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli, Fintype.card_fin]

/-! ### Nonvanishing polynomial for signed-distance determinants -/

private def deg0 (n : ℕ) : DegLeTwoMonomial n := ⟨0, by simp⟩

private def deg1 {n : ℕ} (j : Fin n) : DegLeTwoMonomial n :=
  ⟨fun l ↦ if l = j then 1 else 0, (posMonomial_single_deg j (by decide)).2⟩

private def deg2Diag {n : ℕ} (j : Fin n) : DegLeTwoMonomial n :=
  ⟨fun l ↦ if l = j then 2 else 0, (posMonomial_single_deg j (by decide)).2⟩

private def deg2Off {n : ℕ} (j k : Fin n) (hjk : j < k) : DegLeTwoMonomial n :=
  ⟨fun l ↦ if l = j then 1 else if l = k then 1 else 0, (posMonomial_pair_deg hjk.ne).2⟩

private def degSum {n : ℕ} (e : DegLeTwoMonomial n) : ℕ := ∑ l : Fin n, (e.1 l : ℕ)

private lemma degSum_deg0 (n : ℕ) : degSum (deg0 n) = 0 := by simp [degSum, deg0]

private lemma degSum_deg1 {n : ℕ} (j : Fin n) : degSum (deg1 j) = 1 := by
  have ht (l : Fin n) : ((deg1 j).1 l : ℕ) = if l = j then 1 else 0 := by
    dsimp [deg1]; split_ifs <;> rfl
  simp [degSum, ht]

private lemma degSum_deg2Diag {n : ℕ} (j : Fin n) : degSum (deg2Diag j) = 2 := by
  have ht (l : Fin n) : ((deg2Diag j).1 l : ℕ) = if l = j then 2 else 0 := by
    dsimp [deg2Diag]; split_ifs <;> rfl
  simp [degSum, ht]

private lemma degSum_deg2Off {n : ℕ} {j k : Fin n} (hjk : j < k) :
    degSum (deg2Off j k hjk) = 2 := by
  have ht (l : Fin n) :
      ((deg2Off j k hjk).1 l : ℕ) = (if l = j then 1 else 0) + (if l = k then 1 else 0) := by
    dsimp [deg2Off]
    by_cases h1 : l = j <;> [ (subst h1; simp [hjk.ne]);
      by_cases h2 : l = k <;> [ (subst h2; simp [hjk.ne']); simp [h1, h2] ] ]
  simp [degSum, ht, Finset.sum_add_distrib]

private lemma deg2Off_le_one {n : ℕ} {j k : Fin n} (hjk : j < k) (l : Fin n) :
    ((deg2Off j k hjk).1 l : ℕ) ≤ 1 := by
  dsimp [deg2Off]; split_ifs <;> decide

private lemma degLeTwoMonomial_cases {n : ℕ} (e : DegLeTwoMonomial n) :
    e = deg0 n ∨ (∃ j : Fin n, e = deg1 j) ∨ (∃ j : Fin n, e = deg2Diag j) ∨
      ∃ j k : Fin n, ∃ h : j < k, e = deg2Off j k h := by
  have hle : ∑ l : Fin n, (e.1 l : ℕ) ≤ 2 := e.2
  have hex0 (s : Finset (Fin n)) (hs : 0 < ∑ l ∈ s, (e.1 l : ℕ)) :
      ∃ j ∈ s, 0 < (e.1 j : ℕ) := by
    by_contra h; push Not at h
    have hz : ∑ l ∈ s, (e.1 l : ℕ) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ Nat.eq_zero_of_le_zero (h l hl)
    omega
  have hzero_compl (s : Finset (Fin n)) (hs : ∑ l ∈ s, (e.1 l : ℕ) = ∑ l : Fin n, (e.1 l : ℕ))
      {l : Fin n} (hl : l ∉ s) : (e.1 l : ℕ) = 0 := by
    have hsplit : ∑ x : Fin n, (e.1 x : ℕ) =
        (∑ x ∈ s, (e.1 x : ℕ)) + ∑ x ∈ Finset.univ \ s, (e.1 x : ℕ) :=
      (Finset.sum_sdiff (Finset.subset_univ s)).symm.trans (add_comm _ _)
    have hdiff : ∑ x ∈ Finset.univ \ s, (e.1 x : ℕ) = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hdiff l (Finset.mem_sdiff.mpr ⟨Finset.mem_univ l, hl⟩)
  by_cases h0 : ∑ l : Fin n, (e.1 l : ℕ) = 0
  · left; ext l; simpa [deg0] using Finset.sum_eq_zero_iff.mp h0 l (Finset.mem_univ l)
  · by_cases h1 : ∑ l : Fin n, (e.1 l : ℕ) = 1
    · right; left; obtain ⟨j, _, hj⟩ := hex0 Finset.univ (by omega)
      have hlj : (e.1 j : ℕ) ≤ ∑ l : Fin n, (e.1 l : ℕ) :=
        Finset.single_le_sum (f := fun l : Fin n ↦ (e.1 l : ℕ)) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j)
      refine ⟨j, ?_⟩; ext l; dsimp [deg1]
      by_cases h : l = j
      · subst h; simp only [↓reduceIte, Fin.val_one]; omega
      · simp only [h, ↓reduceIte, Fin.val_zero]
        exact hzero_compl {j} (by simp; omega) (by simpa using h)
    · by_cases h2 : ∃ j : Fin n, (e.1 j : ℕ) = 2
      · right; right; left; obtain ⟨j, hj⟩ := h2
        refine ⟨j, ?_⟩; ext l; dsimp [deg2Diag]
        by_cases h : l = j
        · subst h; simpa using hj
        · simp only [h, ↓reduceIte, Fin.val_zero]
          exact hzero_compl {j} (by simp [hj]; omega) (by simpa using h)
      · right; right; right; push Not at h2
        have hlt2 : ∀ l : Fin n, (e.1 l : ℕ) ≤ 1 := fun l ↦ by
          have := (e.1 l).isLt; have := h2 l; omega
        obtain ⟨j, _, hj⟩ := hex0 Finset.univ (by omega)
        have hj1 : (e.1 j : ℕ) = 1 := by have := hlt2 j; omega
        have herase : 0 < ∑ l ∈ Finset.univ.erase j, (e.1 l : ℕ) := by
          have := Finset.add_sum_erase Finset.univ (fun l ↦ (e.1 l : ℕ)) (Finset.mem_univ j)
          omega
        obtain ⟨k, hk_mem, hk⟩ := hex0 (Finset.univ.erase j) herase
        have hk_ne : k ≠ j := (Finset.mem_erase.mp hk_mem).1
        have hk1 : (e.1 k : ℕ) = 1 := by have := hlt2 k; omega
        have mk_off (a b : Fin n) (hab : a < b) (ha : (e.1 a : ℕ) = 1) (hb : (e.1 b : ℕ) = 1) :
            e = deg2Off a b hab := by
          ext l; dsimp [deg2Off]
          by_cases ha' : l = a
          · subst ha'; simpa using ha
          · by_cases hb' : l = b
            · subst hb'; simpa [ha'] using hb
            · have hnot : l ∉ ({a, b} : Finset (Fin n)) := by simp [ha', hb']
              have hz := hzero_compl {a, b} (by rw [Finset.sum_pair hab.ne, ha, hb]; omega) hnot
              simpa [ha', hb'] using hz
        rcases lt_or_gt_of_ne hk_ne with hkj | hjk
        · exact ⟨k, j, hkj, mk_off k j hkj hk1 hj1⟩
        · exact ⟨j, k, hjk, mk_off j k hjk hj1 hk1⟩

private abbrev DegIndex (n : ℕ) : Type :=
  Unit ⊕ Fin n ⊕ Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}

private def degEnumMap {n : ℕ} : DegIndex n → DegLeTwoMonomial n
  | .inl () => deg0 n
  | .inr (.inl j) => deg1 j
  | .inr (.inr (.inl j)) => deg2Diag j
  | .inr (.inr (.inr p)) => deg2Off p.1.1 p.1.2 p.2

private lemma degEnumMap_bijective (n : ℕ) : Function.Bijective (degEnumMap (n := n)) := by
  refine ⟨fun x y h ↦ ?_, fun e ↦ ?_⟩
  · have hsum : degSum (degEnumMap x) = degSum (degEnumMap y) := congrArg degSum h
    rcases x with ⟨⟩ | j | j | ⟨⟨j, k⟩, hjk⟩ <;> rcases y with ⟨⟩ | j' | j' | ⟨⟨j', k'⟩, hjk'⟩
    · rfl
    all_goals try
      (simp only [degEnumMap, degSum_deg0, degSum_deg1, degSum_deg2Diag, degSum_deg2Off] at hsum;
        omega)
    · have hj := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j : ℕ)) h
      by_cases heq : j = j'
      · simp [heq]
      · simp [degEnumMap, deg1, heq] at hj
    · have hj := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j : ℕ)) h
      by_cases heq : j = j'
      · simp [heq]
      · simp [degEnumMap, deg2Diag, heq] at hj
    · have hj := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j : ℕ)) h
      have hle : ((deg2Off j' k' hjk').1 j : ℕ) ≤ 1 := deg2Off_le_one hjk' j
      have h2 : ((deg2Diag j).1 j : ℕ) = 2 := by simp [deg2Diag]
      change ((deg2Diag j).1 j : ℕ) = ((deg2Off j' k' hjk').1 j : ℕ) at hj; omega
    · have hj := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j' : ℕ)) h
      have hle : ((deg2Off j k hjk).1 j' : ℕ) ≤ 1 := deg2Off_le_one hjk j'
      have h2 : ((deg2Diag j').1 j' : ℕ) = 2 := by simp [deg2Diag]
      change ((deg2Off j k hjk).1 j' : ℕ) = ((deg2Diag j').1 j' : ℕ) at hj; omega
    · have hmem (a b : Fin n) (hab : a < b) (l : Fin n) :
          ((deg2Off a b hab).1 l : ℕ) = 1 ↔ l = a ∨ l = b := by
        dsimp [deg2Off]
        by_cases h1 : l = a <;> [ (subst h1; simp);
          by_cases h2 : l = b <;> [ (subst h2; simp [hab.ne']); simp [h1, h2] ] ]
      have hj := (hmem j' k' hjk' j).mp (by
        have := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 j : ℕ)) h
        change ((deg2Off j k hjk).1 j : ℕ) = ((deg2Off j' k' hjk').1 j : ℕ) at this
        exact this ▸ (hmem j k hjk j).mpr (Or.inl rfl))
      have hk := (hmem j' k' hjk' k).mp (by
        have := congrArg (fun e : DegLeTwoMonomial n ↦ (e.1 k : ℕ)) h
        change ((deg2Off j k hjk).1 k : ℕ) = ((deg2Off j' k' hjk').1 k : ℕ) at this
        exact this ▸ (hmem j k hjk k).mpr (Or.inr rfl))
      rcases hj with rfl | rfl <;> rcases hk with rfl | rfl
      · exact absurd rfl hjk.ne
      · rfl
      · exact absurd (hjk.trans hjk') (lt_irrefl _)
      · exact absurd rfl hjk.ne
  · rcases degLeTwoMonomial_cases e with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr (.inl j), rfl⟩
    · exact ⟨.inr (.inr (.inl j)), rfl⟩
    · exact ⟨.inr (.inr (.inr ⟨(j, k), hjk⟩)), rfl⟩

private def degEquiv (n : ℕ) : DegIndex n ≃ DegLeTwoMonomial n :=
  Equiv.ofBijective degEnumMap (degEnumMap_bijective n)

private lemma sum_degLeTwoMonomial {n : ℕ} (f : DegLeTwoMonomial n → ℝ) :
    ∑ e : DegLeTwoMonomial n, f e =
      f (deg0 n) + (∑ j : Fin n, f (deg1 j)) + (∑ j : Fin n, f (deg2Diag j)) +
        ∑ j : Fin n, ∑ k : Fin n, if h : j < k then f (deg2Off j k h) else 0 := by
  classical
  rw [← Fintype.sum_equiv (degEquiv n) (fun x ↦ f (degEquiv n x)) f (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, degEquiv, Equiv.ofBijective_apply,
    degEnumMap]
  have hsub :
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, f (deg2Off p.1.1 p.1.2 p.2)) =
        ∑ j : Fin n, ∑ k : Fin n, if h : j < k then f (deg2Off j k h) else 0 := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin n × Fin n ↦
      if h : p.1 < p.2 then f (deg2Off p.1 p.2 h) else 0)]
    have hfilt := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin n × Fin n ↦ p.1 < p.2)
      (fun p ↦ if h : p.1 < p.2 then f (deg2Off p.1 p.2 h) else 0)).symm
    have hzero : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 < p.2),
        if h : p.1 < p.2 then f (deg2Off p.1 p.2 h) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ dite_eq_right_iff.mpr fun hlt ↦
        ((Finset.mem_filter.mp hp).2 hlt).elim
    let sP : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
    rw [hfilt, hzero, add_zero, ← Finset.sum_coe_sort sP]
    let eP : {p : Fin n × Fin n // p.1 < p.2} ≃ sP :=
      Equiv.subtypeEquivRight fun _ ↦ by simp [sP]
    exact Fintype.sum_equiv eP
      (fun p ↦ f (deg2Off p.1.1 p.1.2 p.2))
      (fun p ↦ if h : p.1.1 < p.1.2 then f (deg2Off p.1.1 p.1.2 h) else 0)
      fun p ↦ by simp [eP, p.2]
  rw [hsub]; ring

private lemma evalDegLeTwoMonomial_deg0 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    evalDegLeTwoMonomial (deg0 n) x = 1 := by simp [evalDegLeTwoMonomial_def, deg0]

private lemma evalDegLeTwoMonomial_deg1 {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    evalDegLeTwoMonomial (deg1 j) x = x j := by
  simp only [evalDegLeTwoMonomial_def, deg1]
  rw [Finset.prod_eq_single j (fun l _ hl ↦ by simp [hl]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp

private lemma evalDegLeTwoMonomial_deg2Diag {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    evalDegLeTwoMonomial (deg2Diag j) x = x j ^ 2 := by
  simp only [evalDegLeTwoMonomial_def, deg2Diag]
  rw [Finset.prod_eq_single j (fun l _ hl ↦ by simp [hl]) (fun h ↦ (h (Finset.mem_univ j)).elim)]
  simp

private lemma evalDegLeTwoMonomial_deg2Off {n : ℕ} {j k : Fin n} (hjk : j < k)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalDegLeTwoMonomial (deg2Off j k hjk) x = x j * x k := by
  simp only [evalDegLeTwoMonomial_def, deg2Off]
  have hterm (l : Fin n) :
      x l ^ ((if l = j then (1 : Fin 3) else if l = k then (1 : Fin 3) else 0 : Fin 3) : ℕ) =
        (if l = j then x j else 1) * (if l = k then x k else 1) := by
    by_cases h1 : l = j <;> [ (subst h1; simp [hjk.ne]);
      by_cases h2 : l = k <;> [ (subst h2; simp [hjk.ne']); simp [h1, h2] ] ]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp

private def quadRowPoly {n : ℕ} (row : DegLeTwoMonomial n → ℝ) : MvPolynomial (Fin n) ℝ :=
  (∑ j : Fin n, MvPolynomial.C (row (deg2Diag j)) * (MvPolynomial.X j ^ 2 - 1)) +
    ∑ j : Fin n, ∑ k : Fin n,
      if h : j < k then
        MvPolynomial.C (2 * row (deg2Off j k h)) * MvPolynomial.X j * MvPolynomial.X k
      else 0

private lemma eval_quadRowPoly {n : ℕ} (row : DegLeTwoMonomial n → ℝ) (u : Fin n → ℝ) :
    MvPolynomial.eval u (quadRowPoly row) =
      (∑ j : Fin n, row (deg2Diag j) * (u j ^ 2 - 1)) +
        ∑ j : Fin n, ∑ k : Fin n,
          if h : j < k then row (deg2Off j k h) * (2 * u j * u k) else 0 := by
  simp only [quadRowPoly, map_add, map_sum, map_mul, map_sub, map_pow, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> [ (simp; ring); simp ]

private lemma quadRowPoly_diag_eq_zero {n : ℕ} {row : DegLeTwoMonomial n → ℝ}
    (h0 : quadRowPoly row = 0) (j : Fin n) : row (deg2Diag j) = 0 := by
  let u : Fin n → ℝ := fun l ↦ if l = j then 2 else 0
  have he0 : MvPolynomial.eval (0 : Fin n → ℝ) (quadRowPoly row) = 0 := by rw [h0, map_zero]
  have heu : MvPolynomial.eval u (quadRowPoly row) = 0 := by rw [h0, map_zero]
  have hsub : MvPolynomial.eval u (quadRowPoly row) -
      MvPolynomial.eval (0 : Fin n → ℝ) (quadRowPoly row) = 0 := by rw [heu, he0, sub_self]
  rw [eval_quadRowPoly, eval_quadRowPoly] at hsub
  have hoff : (∑ a : Fin n, ∑ b : Fin n,
      if h : a < b then row (deg2Off a b h) * (2 * u a * u b) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with hab
    · dsimp [u]
      by_cases ha : a = j
      · subst ha; simp [hab.ne']
      · simp [ha]
    · rfl
  have hoff0 : (∑ a : Fin n, ∑ b : Fin n,
      if h : a < b then row (deg2Off a b h) * (2 * (0 : Fin n → ℝ) a * (0 : Fin n → ℝ) b)
      else 0) = 0 := by simp
  rw [hoff, hoff0, add_zero, add_zero, ← Finset.sum_sub_distrib] at hsub
  have hterm (l : Fin n) :
      row (deg2Diag l) * (u l ^ 2 - 1) - row (deg2Diag l) * ((0 : Fin n → ℝ) l ^ 2 - 1) =
        if l = j then 4 * row (deg2Diag j) else 0 := by
    by_cases hlj : l = j <;> simp [u, hlj]; ring
  simp_rw [hterm] at hsub; simp at hsub; linarith

private lemma quadRowPoly_off_eq_zero {n : ℕ} {row : DegLeTwoMonomial n → ℝ}
    (h0 : quadRowPoly row = 0) {j k : Fin n} (hjk : j < k) : row (deg2Off j k hjk) = 0 := by
  let u₁ : Fin n → ℝ := fun l ↦ if l = j ∨ l = k then 1 else 0
  let u₂ : Fin n → ℝ := fun l ↦ if l = j then 1 else if l = k then -1 else 0
  have he1 : MvPolynomial.eval u₁ (quadRowPoly row) = 0 := by rw [h0, map_zero]
  have he2 : MvPolynomial.eval u₂ (quadRowPoly row) = 0 := by rw [h0, map_zero]
  have hsub : MvPolynomial.eval u₁ (quadRowPoly row) -
      MvPolynomial.eval u₂ (quadRowPoly row) = 0 := by rw [he1, he2, sub_self]
  rw [eval_quadRowPoly, eval_quadRowPoly] at hsub
  have hdiag : (∑ l : Fin n, row (deg2Diag l) * (u₁ l ^ 2 - 1)) =
      ∑ l : Fin n, row (deg2Diag l) * (u₂ l ^ 2 - 1) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlj : l = j <;> by_cases hlk : l = k <;> simp [u₁, u₂, hlj, hlk]
  have hoff (a b : Fin n) :
      (if h : a < b then row (deg2Off a b h) * (2 * u₁ a * u₁ b) else 0) -
        (if h : a < b then row (deg2Off a b h) * (2 * u₂ a * u₂ b) else 0) =
        if a = j ∧ b = k then 4 * row (deg2Off j k hjk) else 0 := by
    split_ifs with hab hpair hpair
    · rcases hpair with ⟨rfl, rfl⟩; simp [u₁, u₂, hjk.ne']; ring
    · have hz : u₁ a * u₁ b = 0 ∧ u₂ a * u₂ b = 0 := by
        by_cases haj : a = j
        · have hbk : b ≠ k := fun h ↦ hpair ⟨haj, h⟩
          have hbj : b ≠ j := (haj ▸ hab).ne'
          simp [u₁, u₂, hbj, hbk]
        · by_cases hak : a = k
          · have hbj : b ≠ j := (hjk.trans (hak ▸ hab)).ne'
            have hbk : b ≠ k := (hak ▸ hab).ne'
            simp [u₁, u₂, hbj, hbk]
          · simp [u₁, u₂, haj, hak]
      rw [mul_assoc, hz.1, mul_assoc, hz.2]; ring
    · exact (hab (hpair.1 ▸ hpair.2 ▸ hjk)).elim
    · simp
  rw [hdiag, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
  have hsum2 : (∑ a : Fin n, ((∑ b : Fin n,
      if h : a < b then row (deg2Off a b h) * (2 * u₁ a * u₁ b) else 0) -
      ∑ b : Fin n, if h : a < b then row (deg2Off a b h) * (2 * u₂ a * u₂ b) else 0)) =
      4 * row (deg2Off j k hjk) := by
    have hinner (a : Fin n) :
        ((∑ b : Fin n, if h : a < b then row (deg2Off a b h) * (2 * u₁ a * u₁ b) else 0) -
          ∑ b : Fin n, if h : a < b then row (deg2Off a b h) * (2 * u₂ a * u₂ b) else 0) =
          if a = j then 4 * row (deg2Off j k hjk) else 0 := by
      rw [← Finset.sum_sub_distrib]; simp_rw [hoff]
      by_cases haj : a = j <;> simp [haj]
    simp_rw [hinner]; simp
  rw [hsum2] at hsub; linarith

private lemma sum_mul_sq_eq_diag_add_off {n : ℕ} (v w : Fin n → ℝ) :
    (∑ j : Fin n, v j * w j) ^ 2 =
      (∑ j : Fin n, v j ^ 2 * w j ^ 2) +
        ∑ j : Fin n, ∑ k : Fin n, if j < k then v j * v k * (2 * w j * w k) else 0 := by
  have hsplit (j k : Fin n) :
      (v j * w j) * (v k * w k) =
        (if j = k then v j ^ 2 * w j ^ 2 else 0) +
        (if j < k then v j * v k * (w j * w k) else 0) +
        (if k < j then v k * v j * (w k * w j) else 0) := by
    rcases lt_trichotomy j k with h | rfl | h
    · simp [h, h.ne, h.not_gt]; ring
    · simp; ring
    · simp [h, h.ne', h.not_gt]; ring
  rw [sq, Finset.sum_mul_sum]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin n, ∑ k : Fin n, if j = k then v j ^ 2 * w j ^ 2 else 0) =
      ∑ j : Fin n, v j ^ 2 * w j ^ 2 := by simp
  have h2 : (∑ j : Fin n, ∑ k : Fin n, if k < j then v k * v j * (w k * w j) else 0) =
      ∑ j : Fin n, ∑ k : Fin n, if j < k then v j * v k * (w j * w k) else 0 := Finset.sum_comm
  rw [h1, h2, add_assoc, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring

private lemma rank_add_finrank_ker {ι : Type*} {k : ℕ} (A : Matrix ι (Fin k) ℝ) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k := by
  simpa [Matrix.rank, Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_range_add_finrank_ker A.mulVecLin

private lemma ker_mulVecLin_eq_bot_of_rank {ι : Type*} {k : ℕ}
    {A : Matrix ι (Fin k) ℝ} (hrk : A.rank = k) : LinearMap.ker A.mulVecLin = ⊥ := by
  have h := rank_add_finrank_ker A
  rw [← Submodule.finrank_eq_zero]; omega

private lemma minimalPrimes_trdeg_lt_of_quad {n : ℕ} (hn : 2 ≤ n)
    (g h : MvPolynomial (Fin n) ℝ) (h_poly : Fin n → MvPolynomial (Fin n) ℝ)
    (hg_ne : g ≠ 0) (hndvd : ¬ unitSpherePoly n ∣ g) :
    let cast : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
      MvPolynomial.rename Fin.castSucc
    let V : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.X (Fin.last n)
    let g₂ : MvPolynomial (Fin n) ℝ := 2 * ∑ l : Fin n, MvPolynomial.X l * h_poly l
    let g₃ : MvPolynomial (Fin n) ℝ := (∑ l : Fin n, h_poly l ^ 2) - h
    let I : Ideal (MvPolynomial (Fin (n + 1)) ℝ) :=
      Ideal.span {cast g, cast (unitSpherePoly n) * V ^ 2 + cast g₂ * V + cast g₃}
    ∀ P₀ ∈ I.minimalPrimes,
      Algebra.trdeg ℝ (MvPolynomial (Fin (n + 1)) ℝ ⧸ P₀) < (n : Cardinal) := by
  intro cast V g₂ g₃ I P₀ hP₀
  have : P₀.IsPrime := hP₀.isPrime
  let D := MvPolynomial (Fin (n + 1)) ℝ ⧸ P₀
  let uD : Fin n → D := fun l ↦ Ideal.Quotient.mk P₀ (MvPolynomial.X l.castSucc)
  let vD : D := Ideal.Quotient.mk P₀ V
  let S : Subalgebra ℝ D := Algebra.adjoin ℝ (Set.range uD)
  have hcomp_eval (p : MvPolynomial (Fin n) ℝ) :
      Ideal.Quotient.mk P₀ (cast p) = MvPolynomial.aeval uD p := by
    change (Ideal.Quotient.mkₐ ℝ P₀) (cast p) = _
    rw [← AlgHom.comp_apply]; congr 1
    exact MvPolynomial.algHom_ext fun l ↦ by simp [cast, uD, Ideal.Quotient.mkₐ_eq_mk]
  have hg_mem : cast g ∈ P₀ := hP₀.1.2 (Ideal.subset_span (Set.mem_insert (cast g) _))
  have hq_mem : cast (unitSpherePoly n) * V ^ 2 + cast g₂ * V + cast g₃ ∈ P₀ :=
    hP₀.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hg_zero : MvPolynomial.aeval uD g = 0 := by
    rw [← hcomp_eval, Ideal.Quotient.eq_zero_iff_mem]; exact hg_mem
  have hq_zero :
      MvPolynomial.aeval uD (unitSpherePoly n) * vD ^ 2 + MvPolynomial.aeval uD g₂ * vD +
        MvPolynomial.aeval uD g₃ = 0 := by
    have h0 : Ideal.Quotient.mk P₀
        (cast (unitSpherePoly n) * V ^ 2 + cast g₂ * V + cast g₃) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hq_mem
    simpa [hcomp_eval, vD] using h0
  let φ₀ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] D := MvPolynomial.aeval uD
  have hrange_eq : φ₀.range = S := by
    refine le_antisymm ?_ (Algebra.adjoin_le fun _ ⟨l, hl⟩ ↦ ⟨MvPolynomial.X l, by simp [φ₀, hl]⟩)
    rintro _ ⟨p, rfl⟩; induction p using MvPolynomial.induction_on with
    | C c =>
      change φ₀ (algebraMap ℝ _ c) ∈ S; rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem S c
    | add _ _ hp₁ hp₂ => rw [map_add]; exact Subalgebra.add_mem S hp₁ hp₂
    | mul_X _ l hp₁ =>
      rw [map_mul]; exact Subalgebra.mul_mem S hp₁ (Algebra.subset_adjoin ⟨l, by simp [φ₀]⟩)
  have haeval_mem (p : MvPolynomial (Fin n) ℝ) : MvPolynomial.aeval uD p ∈ S :=
    hrange_eq ▸ ⟨p, rfl⟩
  have hSv_top : Algebra.adjoin ℝ ((S : Set D) ∪ ({vD} : Set D)) = ⊤ := by
    rw [eq_top_iff, ← adjoin_quotientMk_X_eq_top (K := ℝ) P₀, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Fin.lastCases (Algebra.subset_adjoin (Or.inr rfl))
      (fun l ↦ Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin ⟨l, rfl⟩))) i
  have hD_tr : Algebra.trdeg ℝ D =
      Algebra.trdeg ℝ (Algebra.adjoin ℝ ((S : Set D) ∪ ({vD} : Set D))) := by
    rw [hSv_top, Subalgebra.topEquiv.trdeg_eq]
  by_cases hg₁_0 : MvPolynomial.aeval uD (unitSpherePoly n) = 0
  · let Q₀ : Ideal (MvPolynomial (Fin n) ℝ) := Ideal.comap cast.toRingHom P₀
    have hsph_mem : unitSpherePoly n ∈ Q₀ := by
      rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← Ideal.Quotient.eq_zero_iff_mem, hcomp_eval]; exact hg₁_0
    have hQ₀_tr := trdeg_quotient_le_sub_two_of_unitSpherePoly hn
      (hP₀.isPrime.comap cast.toRingHom) hsph_mem hg_mem hndvd
    have hker_eq : RingHom.ker φ₀.rangeRestrict.toRingHom = Q₀ := by
      ext p
      rw [RingHom.mem_ker, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        ← Ideal.Quotient.eq_zero_iff_mem]
      change φ₀.rangeRestrict p = 0 ↔ Ideal.Quotient.mk P₀ (cast p) = 0
      rw [hcomp_eval]; exact ⟨fun hp ↦ congrArg Subtype.val hp, fun hp ↦ Subtype.ext hp⟩
    have heQ : (MvPolynomial (Fin n) ℝ ⧸ Q₀) ≃ₐ[ℝ] S :=
      ((Ideal.quotientEquivAlgOfEq ℝ hker_eq.symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective φ₀.rangeRestrict_surjective)).trans
        (Subalgebra.equivOfEq φ₀.range S hrange_eq)
    have hS_tr : Algebra.trdeg ℝ S ≤ ((n - 2 : ℕ) : Cardinal) := heQ.trdeg_eq ▸ hQ₀_tr
    have hD_le := trdeg_adjoin_union_range_le_card S (fun _ : Fin 1 ↦ vD)
    rw [Set.range_const] at hD_le
    exact lt_of_le_of_lt ((hD_tr ▸ hD_le).trans (add_le_add_left hS_tr _))
      (by rw [← Nat.cast_add, Nat.cast_lt]; omega)
  · have hu_dep : ¬ AlgebraicIndependent ℝ uD := fun hind ↦
      hg_ne (hind.eq_zero_of_aeval_eq_zero g hg_zero)
    have hS_le : Algebra.trdeg ℝ S ≤ ((n - 1 : ℕ) : Cardinal) := by
      have h1 := trdeg_adjoin_union_range_le_card_sub_one_of_not_algebraicIndependent
        (⊥ : Subalgebra ℝ D) uD (fun hind ↦ hu_dep
          (hind.restrictScalars (RingHom.injective (algebraMap ℝ (⊥ : Subalgebra ℝ D)))))
      have hbot : Algebra.adjoin ℝ (((⊥ : Subalgebra ℝ D) : Set D) ∪ Set.range uD) = S :=
        le_antisymm (Algebra.adjoin_le (Set.union_subset
          (fun _ ⟨k, hk⟩ ↦ hk ▸ Subalgebra.algebraMap_mem S k) Algebra.subset_adjoin))
          (Algebra.adjoin_mono Set.subset_union_right)
      rwa [hbot, trdeg_bot, zero_add] at h1
    have hv_alg : IsAlgebraic S vD := isAlgebraic_of_quadratic S
      (a₂ := ⟨MvPolynomial.aeval uD (unitSpherePoly n), haeval_mem (unitSpherePoly n)⟩)
      (a₁ := ⟨MvPolynomial.aeval uD g₂, haeval_mem g₂⟩)
      (a₀ := ⟨MvPolynomial.aeval uD g₃, haeval_mem g₃⟩)
      (fun h0 ↦ hg₁_0 (congrArg Subtype.val h0)) hq_zero
    have hD_eq : Algebra.trdeg ℝ D = Algebra.trdeg ℝ S := by
      rw [hD_tr, trdeg_adjoin_union_singleton_eq_of_isAlgebraic S hv_alg]
    exact lt_of_le_of_lt (hD_eq ▸ hS_le) (by rw [Nat.cast_lt]; omega)

/-- Proposition 5.2: for `n ≥ 2` and `n + 2` distinct points
`a_0, ..., a_{n+1} ∈ ℝ^n` not lying on a common affine hyperplane, there exists a nonzero real
polynomial `f` in `n` variables such that whenever `f(x) ≠ 0`, every signed-distance matrix
`signedDistMatrix a x ε` (`ε_i = ±1`) is nonsingular. -/
theorem proposition_pM5 {n : ℕ} (hn : 2 ≤ n)
    {a : Fin (n + 2) → EuclideanSpace ℝ (Fin n)} (hinj : Function.Injective a)
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) :
    ∃ f : MvPolynomial (Fin n) ℝ, f ≠ 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin n), evalPoint x f ≠ 0 →
        ∀ ε : Fin (n + 2) → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
          (signedDistMatrix a x ε).det ≠ 0 := by
  classical
  have hB : (matrixB a).rank = n + 1 :=
    (not_mem_affineHyperplane_iff_matrixB_rank (by omega) a).mp hnh
  let L : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i : Fin (n + 2) ↦ Fin.cons (1 : ℝ) (fun j : Fin n ↦ a i j)
  have hL_ker : LinearMap.ker L.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    let wB : Fin (n + 1) → ℝ := Fin.snoc (fun j : Fin n ↦ w j.succ) (-2 * w 0)
    have hBmul : (matrixB a).mulVecLin wB = 0 := by
      ext i; have hi := congr_fun hw i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L, Matrix.of_apply,
        Fin.cons_zero, Fin.cons_succ, one_mul, Pi.zero_apply] at hi
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        matrixB_apply_castSucc, matrixB_apply_last, wB, Fin.snoc_castSucc, Fin.snoc_last,
        Pi.zero_apply]
      have hsum : (∑ j : Fin n, 2 * a i j * w j.succ) = 2 * ∑ j : Fin n, a i j * w j.succ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; linarith
    have hwB0 : wB = 0 := by
      rw [← LinearMap.mem_ker, ker_mulVecLin_eq_bot_of_rank hB, Submodule.mem_bot] at hBmul
      exact hBmul
    ext k; simp only [Pi.zero_apply]
    refine Fin.cases ?_ (fun j ↦ by simpa [wB] using congr_fun hwB0 j.castSucc) k
    have h0 : wB (Fin.last n) = 0 := congr_fun hwB0 (Fin.last n)
    simp only [wB, Fin.snoc_last] at h0; linarith
  have hrange_lt : LinearMap.range L.mulVecLin < ⊤ := by
    have hrk := rank_add_finrank_ker L
    rw [hL_ker, finrank_bot, add_zero] at hrk
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hfin := congrArg (fun S : Submodule ℝ (Fin (n + 2) → ℝ) ↦ Module.finrank ℝ S) htop
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at hfin
    change L.rank = n + 2 at hfin; omega
  obtain ⟨v, hv_not⟩ : ∃ v : Fin (n + 2) → ℝ, v ∉ LinearMap.range L.mulVecLin := by
    by_contra hnone; push Not at hnone; exact hrange_lt.ne (eq_top_iff.mpr fun y _ ↦ hnone y)
  let Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun i : Fin (n + 2) ↦ Fin.snoc (fun k : Fin (n + 1) ↦ L i k) (v i)
  have hQ_inj : Function.Injective Q.mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    let wL : Fin (n + 1) → ℝ := fun k ↦ w k.castSucc
    have hw_split : L.mulVec wL + w (Fin.last (n + 1)) • v = 0 := by
      ext i; simpa [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, wL, mul_comm] using
        congr_fun hw i
    have hlast0 : w (Fin.last (n + 1)) = 0 := by
      by_contra hne; apply hv_not; refine ⟨-(w (Fin.last (n + 1)))⁻¹ • wL, ?_⟩
      change L.mulVec (-(w (Fin.last (n + 1)))⁻¹ • wL) = v; rw [Matrix.mulVec_smul]
      have h1 : w (Fin.last (n + 1)) • v = -L.mulVec wL := eq_neg_of_add_eq_zero_right hw_split
      rw [← inv_smul_smul₀ hne v, h1, smul_neg, neg_smul]
    have hwL0 : wL = 0 := by
      have hwL_mul : L.mulVecLin wL = 0 := by simpa [hlast0] using hw_split
      rw [← LinearMap.mem_ker, hL_ker, Submodule.mem_bot] at hwL_mul; exact hwL_mul
    ext k; exact Fin.lastCases hlast0 (fun j ↦ congr_fun hwL0 j) k
  let P : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := Q⁻¹
  have hPQ : P * Q = 1 := Matrix.nonsing_inv_mul Q ((Matrix.isUnit_iff_isUnit_det Q).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hQ_inj))
  let M := monomialEvalMatrix a
  let PM : Matrix (Fin (n + 2)) (DegLeTwoMonomial n) ℝ := P * M
  have hPL_eq (r : Fin (n + 2)) (k : Fin (n + 1)) :
      (P * L) r k = if r = k.castSucc then 1 else 0 := by
    have h1 := congrFun (congrFun hPQ r) k.castSucc
    have hmul : (P * Q) r k.castSucc = (P * L) r k := by
      simp only [Matrix.mul_apply, Q, Matrix.of_apply, Fin.snoc_castSucc]
    rw [hmul, Matrix.one_apply] at h1; exact h1
  have hPM_deg0 (r : Fin (n + 2)) : PM r (deg0 n) = (P * L) r 0 := by
    simp [PM, Matrix.mul_apply, M, L, evalDegLeTwoMonomial_deg0]
  have hPM_deg1 (r : Fin (n + 2)) (j : Fin n) : PM r (deg1 j) = (P * L) r j.succ := by
    simp [PM, Matrix.mul_apply, M, L, evalDegLeTwoMonomial_deg1]
  have hMT_ker : LinearMap.ker Mᵀ.mulVecLin = ⊥ := ker_mulVecLin_eq_bot_of_rank
    (by rw [Matrix.rank_transpose, monomialEvalMatrix_rank_eq (by omega) hinj hnh])
  have hP_last_ne : P.row (Fin.last (n + 1)) ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun hPQ (Fin.last (n + 1))) (Fin.last (n + 1))
    have hdot : (P * Q) (Fin.last (n + 1)) (Fin.last (n + 1)) = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hi : P (Fin.last (n + 1)) i = 0 := congr_fun h0 i
        rw [hi, zero_mul]
    rw [hdot, Matrix.one_apply_eq] at h1; exact zero_ne_one h1
  have hPM_last_ne : ∃ e : DegLeTwoMonomial n, PM (Fin.last (n + 1)) e ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hmul0 : Mᵀ.mulVecLin (P.row (Fin.last (n + 1))) = 0 := by
      ext e; rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Pi.zero_apply]
      simpa [PM, Matrix.mul_apply, Matrix.vecMul, dotProduct, mul_comm] using hnone e
    rw [← LinearMap.mem_ker, hMT_ker, Submodule.mem_bot] at hmul0; exact hP_last_ne hmul0
  let g : MvPolynomial (Fin n) ℝ := quadRowPoly (PM (Fin.last (n + 1)))
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    obtain ⟨e, he⟩ := hPM_last_ne
    rcases degLeTwoMonomial_cases e with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩
    · rw [hPM_deg0, hPL_eq] at he; simp [Fin.ext_iff] at he
    · rw [hPM_deg1, hPL_eq] at he; simp [Fin.ext_iff] at he; omega
    · exact he (quadRowPoly_diag_eq_zero hg0 j)
    · exact he (quadRowPoly_off_eq_zero hg0 hjk)
  have hndvd : ¬ unitSpherePoly n ∣ g := by
    let γdiag : Fin n → ℝ := fun j ↦ PM (Fin.last (n + 1)) (deg2Diag j)
    let γoff : Fin n → Fin n → ℝ :=
      fun j k ↦ if h : j < k then 2 * PM (Fin.last (n + 1)) (deg2Off j k h) else 0
    have hg_eq : g =
        (∑ i : Fin n, MvPolynomial.C (γdiag i) * (MvPolynomial.X i ^ 2 - 1)) +
          ∑ i : Fin n, ∑ j : Fin n,
            if i < j then MvPolynomial.C (γoff i j) * MvPolynomial.X i * MvPolynomial.X j
            else 0 := by
      simp only [g, quadRowPoly, γdiag, γoff]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hg_eq]; exact not_unitSpherePoly_dvd_quadForm hn γdiag γoff (hg_eq ▸ hg_ne)
  let h : MvPolynomial (Fin n) ℝ := quadRowPoly (PM 0)
  let h_poly : Fin n → MvPolynomial (Fin n) ℝ :=
    fun l ↦ MvPolynomial.C (1 / 2 : ℝ) * quadRowPoly (PM l.succ.castSucc)
  let cast : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin (n + 1)) ℝ :=
    MvPolynomial.rename Fin.castSucc
  let V : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.X (Fin.last n)
  let g₂ : MvPolynomial (Fin n) ℝ := 2 * ∑ l : Fin n, MvPolynomial.X l * h_poly l
  let g₃ : MvPolynomial (Fin n) ℝ := (∑ l : Fin n, h_poly l ^ 2) - h
  let I : Ideal (MvPolynomial (Fin (n + 1)) ℝ) :=
    Ideal.span {cast g, cast (unitSpherePoly n) * V ^ 2 + cast g₂ * V + cast g₃}
  let Φ : Fin n → MvPolynomial (Fin (n + 1)) ℝ :=
    fun l ↦ -cast (h_poly l) - V * MvPolynomial.X l.castSucc
  obtain ⟨f, hf_ne, hf_van⟩ := exists_nonzero_mvPolynomial_vanishing_of_minimalPrimes_trdeg_lt
    I Φ (minimalPrimes_trdeg_lt_of_quad hn g h h_poly hg_ne hndvd)
  refine ⟨f, hf_ne, fun x hfx ε hε hdet0 ↦ ?_⟩
  have hker_ne : LinearMap.ker (signedDistMatrix a x ε).mulVecLin ≠ ⊥ := fun hbot ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp
      (by rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot]; exact hbot))).ne_zero hdet0
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw_ker
  have hw0_ne : w 0 ≠ 0 := fun hw0 ↦ by
    let wL : Fin (n + 1) → ℝ := Fin.cons (w (Fin.last (n + 1))) (fun j : Fin n ↦ w j.castSucc.succ)
    have hLmul : L.mulVecLin wL = 0 := by
      ext i; have hi := congr_fun hw_ker i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hw0, signedDistMatrix_apply_zero,
        mul_zero, zero_add, Fin.sum_univ_castSucc] at hi
      simp only [signedDistMatrix_apply_succ_castSucc, Fin.succ_last,
        signedDistMatrix_apply_last, Pi.zero_apply] at hi
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, L,
        Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, wL, Pi.zero_apply]
      linarith
    have hwL0 : wL = 0 := by
      rw [← LinearMap.mem_ker, hL_ker, Submodule.mem_bot] at hLmul; exact hLmul
    apply hw_ne; ext idx
    refine Fin.cases hw0 (Fin.lastCases (by rw [Fin.succ_last]; simpa [wL] using congr_fun hwL0 0)
      (fun l ↦ by simpa [wL] using congr_fun hwL0 l.succ)) idx
  let z0 : Fin (n + 2) → ℝ := (-(w 0)⁻¹) • w
  have hz0_0 : z0 0 = -1 := by simp [z0, hw0_ne]
  have hz0_mul : (signedDistMatrix a x ε).mulVec z0 = 0 := by
    dsimp only [z0]; rw [Matrix.mulVec_smul, hw_ker, smul_zero]
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ z0 j.castSucc.succ)
  let α : ℝ := z0 (Fin.last (n + 1))
  have hsigned (i : Fin (n + 2)) : ε i * ‖a i - x‖ = ⟪u, a i⟫ + α := by
    have hi := congr_fun hz0_mul i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hi
    simp only [signedDistMatrix_apply_zero, hz0_0, signedDistMatrix_apply_succ_castSucc,
      Fin.succ_last, signedDistMatrix_apply_last, Pi.zero_apply] at hi
    have hinner : ⟪u, a i⟫ = ∑ j : Fin n, a i j * z0 j.castSucc.succ := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [u, RCLike.inner_apply]
    rw [← hinner] at hi; dsimp only [α]; linarith
  have hsq (i : Fin (n + 2)) : ‖a i - x‖ ^ 2 = (⟪u, a i⟫ + α) ^ 2 := by
    have hε2 : ε i ^ 2 = 1 := by rcases hε i with h1 | h1 <;> rw [h1] <;> norm_num
    calc ‖a i - x‖ ^ 2 = ε i ^ 2 * ‖a i - x‖ ^ 2 := by rw [hε2, one_mul]
      _ = (ε i * ‖a i - x‖) ^ 2 := by ring
      _ = (⟪u, a i⟫ + α) ^ 2 := by rw [hsigned i]
  let zFun : DegIndex n → ℝ
    | .inl () => α ^ 2 - ‖x‖ ^ 2
    | .inr (.inl j) => 2 * (x j + α * u j)
    | .inr (.inr (.inl j)) => u j ^ 2 - 1
    | .inr (.inr (.inr p)) => 2 * u p.1.1 * u p.1.2
  let zMon : DegLeTwoMonomial n → ℝ := fun e ↦ zFun ((degEquiv n).symm e)
  have hz0 : zMon (deg0 n) = α ^ 2 - ‖x‖ ^ 2 := by
    change zFun ((degEquiv n).symm (degEquiv n (.inl ()))) = _; rw [(degEquiv n).symm_apply_apply]
  have hz1 (j : Fin n) : zMon (deg1 j) = 2 * (x j + α * u j) := by
    change zFun ((degEquiv n).symm (degEquiv n (.inr (.inl j)))) = _
    rw [(degEquiv n).symm_apply_apply]
  have hz2D (j : Fin n) : zMon (deg2Diag j) = u j ^ 2 - 1 := by
    change zFun ((degEquiv n).symm (degEquiv n (.inr (.inr (.inl j))))) = _
    rw [(degEquiv n).symm_apply_apply]
  have hz2O (j k : Fin n) (hjk : j < k) : zMon (deg2Off j k hjk) = 2 * u j * u k := by
    change zFun ((degEquiv n).symm (degEquiv n (.inr (.inr (.inr ⟨(j, k), hjk⟩))))) = _
    rw [(degEquiv n).symm_apply_apply]
  have hM_mul : M.mulVec zMon = 0 := by
    ext i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply, sum_degLeTwoMonomial]
    simp only [M, monomialEvalMatrix_apply, evalDegLeTwoMonomial_deg0, evalDegLeTwoMonomial_deg1,
      evalDegLeTwoMonomial_deg2Diag, evalDegLeTwoMonomial_deg2Off, hz0, hz1, hz2D, hz2O]
    have hnorm_a : ‖a i‖ ^ 2 = ∑ j : Fin n, a i j ^ 2 := EuclideanSpace.real_norm_sq_eq (a i)
    have hinner_ax : ⟪a i, x⟫ = ∑ j : Fin n, a i j * x j := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]
    have hinner_au : ⟪u, a i⟫ = ∑ j : Fin n, a i j * u j := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]
    have hsq_exp := hsq i
    rw [norm_sub_sq_real, hnorm_a, hinner_ax, hinner_au, add_sq,
      sum_mul_sq_eq_diag_add_off (fun j ↦ a i j) (fun j ↦ u j)] at hsq_exp
    have h1 : (∑ j : Fin n, a i j ^ 2 * (u j ^ 2 - 1)) =
        (∑ j : Fin n, a i j ^ 2 * u j ^ 2) - ∑ j : Fin n, a i j ^ 2 := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    have h2 : (∑ j : Fin n, a i j * (2 * (x j + α * u j))) =
        2 * (∑ j : Fin n, a i j * x j) + 2 * (∑ j : Fin n, a i j * u j) * α := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
    have h3 : (∑ j : Fin n, ∑ k : Fin n, if _ : j < k then a i j * a i k * (2 * u j * u k) else 0) =
        ∑ j : Fin n, ∑ k : Fin n, if j < k then a i j * a i k * (2 * u j * u k) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
    rw [h1, h2, h3]; linarith
  have hrow_eq (r : Fin (n + 2)) :
      PM r (deg0 n) * (α ^ 2 - ‖x‖ ^ 2) +
        (∑ j : Fin n, PM r (deg1 j) * (2 * (x j + α * u j))) +
        MvPolynomial.eval (fun j : Fin n ↦ u j) (quadRowPoly (PM r)) = 0 := by
    have hPM_mul : PM.mulVec zMon = 0 := by
      rw [show PM = P * M from rfl, ← Matrix.mulVec_mulVec, hM_mul, Matrix.mulVec_zero]
    have hr := congr_fun hPM_mul r
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, sum_degLeTwoMonomial] at hr
    simp only [hz0, hz1, hz2D, hz2O] at hr; rw [eval_quadRowPoly]; linarith
  have heqAX : α ^ 2 - ‖x‖ ^ 2 + MvPolynomial.eval (fun j ↦ u j) h = 0 := by
    have h0 := hrow_eq 0
    have hdeg0 : PM 0 (deg0 n) = 1 := by rw [hPM_deg0, hPL_eq]; simp
    have hdeg1 (j : Fin n) : PM 0 (deg1 j) = 0 := by rw [hPM_deg1, hPL_eq]; simp [Fin.ext_iff]
    simpa [hdeg0, hdeg1] using h0
  have heqXU (l : Fin n) : x l + α * u l + MvPolynomial.eval (fun j ↦ u j) (h_poly l) = 0 := by
    have hl := hrow_eq l.succ.castSucc
    have hdeg0 : PM l.succ.castSucc (deg0 n) = 0 := by rw [hPM_deg0, hPL_eq]; simp [Fin.ext_iff]
    have hdeg1 (j : Fin n) : PM l.succ.castSucc (deg1 j) = if l = j then 1 else 0 := by
      rw [hPM_deg1, hPL_eq]; simp [Fin.ext_iff]
    simp only [hdeg0, zero_mul, zero_add, hdeg1, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hl
    have hp : MvPolynomial.eval (fun j ↦ u j) (h_poly l) =
        (1 / 2 : ℝ) * MvPolynomial.eval (fun j ↦ u j) (quadRowPoly (PM l.succ.castSucc)) := by
      simp [h_poly]
    rw [hp]; linarith
  have heqG : MvPolynomial.eval (fun j ↦ u j) g = 0 := by
    have hlast := hrow_eq (Fin.last (n + 1))
    have hdeg0 : PM (Fin.last (n + 1)) (deg0 n) = 0 := by
      rw [hPM_deg0, hPL_eq]; simp [Fin.ext_iff]
    have hdeg1 (j : Fin n) : PM (Fin.last (n + 1)) (deg1 j) = 0 := by
      rw [hPM_deg1, hPL_eq]; simp [Fin.ext_iff]; omega
    simpa [hdeg0, hdeg1] using hlast
  have heqGUA :
      MvPolynomial.eval (fun j ↦ u j) (unitSpherePoly n) * α ^ 2 +
        MvPolynomial.eval (fun j ↦ u j) g₂ * α + MvPolynomial.eval (fun j ↦ u j) g₃ = 0 := by
    have hterm (l : Fin n) : x l ^ 2 = MvPolynomial.eval (fun j ↦ u j) (h_poly l) ^ 2 +
        (2 * α) * (u l * MvPolynomial.eval (fun j ↦ u j) (h_poly l)) + u l ^ 2 * α ^ 2 := by
      rw [show x l = -MvPolynomial.eval (fun j ↦ u j) (h_poly l) - α * u l by linarith [heqXU l]]
      ring
    have hsum_sq : (∑ l : Fin n, x l ^ 2) =
        (∑ l : Fin n, MvPolynomial.eval (fun j ↦ u j) (h_poly l) ^ 2) +
          (2 * α) * (∑ l : Fin n, u l * MvPolynomial.eval (fun j ↦ u j) (h_poly l)) +
          (∑ l : Fin n, u l ^ 2) * α ^ 2 := by
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [eval_unitSpherePoly, g₂, g₃, map_mul, map_ofNat, map_sum, map_sub, map_pow,
      MvPolynomial.eval_X]
    rw [EuclideanSpace.real_norm_sq_eq x, hsum_sq] at heqAX; linarith
  let w0 : Fin (n + 1) → ℝ := Fin.snoc (fun j : Fin n ↦ u j) α
  have hw0_cast (p : MvPolynomial (Fin n) ℝ) :
      MvPolynomial.eval w0 (cast p) = MvPolynomial.eval (fun j ↦ u j) p := by
    simp [cast, MvPolynomial.eval_rename, Function.comp_def, w0]
  have hw0_I : ∀ q ∈ I, MvPolynomial.eval w0 q = 0 := fun q hq ↦ by
    rw [Ideal.mem_span_pair] at hq; rcases hq with ⟨_, _, rfl⟩
    simp only [map_add, map_mul, hw0_cast, map_pow, V, MvPolynomial.eval_X, w0, Fin.snoc_last]
    rw [heqG, heqGUA, mul_zero, mul_zero, add_zero]
  have heval_Φ (l : Fin n) : MvPolynomial.eval w0 (Φ l) = x l := by
    simp only [Φ, map_sub, map_neg, map_mul, hw0_cast, V, MvPolynomial.eval_X, w0,
      Fin.snoc_castSucc, Fin.snoc_last]
    linarith [heqXU l]
  exact hfx (by simpa [evalPoint_def, heval_Φ] using hf_van w0 hw0_I)

/-! ### Main theorem -/

/-- Theorem 5.1: if `n ≥ 2`, `m ≥ n + 2`, and `a_0, ..., a_{m-1} ∈ ℝ^n` are
pairwise distinct and not contained in a common affine hyperplane, then there exists a nonzero real
polynomial `f` whose nonvanishing locus is dense and open in `ℝ^n`, and on which `matrixA` has
full rank `n + 2` and both  and  have the unique solution
`(t, x)` for all `t ∈ ℝ`. -/
theorem theorem_tM5 {m n : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    {a : Fin m → EuclideanSpace ℝ (Fin n)} (hinj : Function.Injective a)
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) :
    ∃ f : MvPolynomial (Fin n) ℝ,
      f ≠ 0 ∧
      Dense {x : EuclideanSpace ℝ (Fin n) | evalPoint x f ≠ 0} ∧
      IsOpen {x : EuclideanSpace ℝ (Fin n) | evalPoint x f ≠ 0} ∧
      ∀ x : EuclideanSpace ℝ (Fin n), evalPoint x f ≠ 0 → ∀ t : ℝ,
        (matrixA a (setupTimes a x t)).rank = n + 2 ∧
        fullRankSolution a (setupTimes a x t) = (t, x) ∧
        {sol | IsAbsoluteSolution a (setupTimes a x t) sol} = {(t, x)} ∧
        {sol | IsBasicSolution a (setupTimes a x t) sol} = {(t, x)} := by
  classical
  obtain ⟨S, hS_card, _, hS_span⟩ := exists_affineSpan_top_finset (by omega) hinj hnh
  have hcompl_ne : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hS_card]; omega
  obtain ⟨i₀, hi₀⟩ := hcompl_ne
  let S' : Finset (Fin m) := insert i₀ S
  have hS'_card : S'.card = n + 2 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hi₀).2, hS_card]
  let e : S' ≃ Fin (n + 2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS'_card])
  let emb : Fin (n + 2) ↪ Fin m :=
    ⟨fun k ↦ (e.symm k).1, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
  let aSub : Fin (n + 2) → EuclideanSpace ℝ (Fin n) := a ∘ emb
  have hnhSub : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ k, aSub k ∈ H := by
    rw [not_mem_affineHyperplane_iff_affineSpan_eq_top (by omega), eq_top_iff, ← hS_span]
    refine affineSpan_mono ℝ ?_; rintro _ ⟨i, hiS, rfl⟩
    refine ⟨e ⟨i, Finset.mem_insert_of_mem hiS⟩, ?_⟩
    change a (e.symm (e ⟨i, Finset.mem_insert_of_mem hiS⟩)).1 = a i
    rw [e.symm_apply_apply]
  obtain ⟨f, hf_ne, hf_det⟩ := proposition_pM5 hn (hinj.comp emb.injective) hnhSub
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ evalPoint x f) :=
    (MvPolynomial.continuous_eval (p := f)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))
  refine ⟨f, hf_ne, dense_evalPoint_ne_zero hf_ne, isOpen_ne.preimage hcont, fun x hfx t ↦ ?_⟩
  have hdet1 : (signedDistMatrix aSub x (fun _ ↦ (1 : ℝ))).det ≠ 0 :=
    hf_det x hfx (fun _ ↦ 1) (fun _ ↦ Or.inl rfl)
  have hrank0 : (matrixA a (setupTimes a x 0)).rank = n + 2 := by
    have hker : LinearMap.ker (matrixA a (setupTimes a x 0)).mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro w hw
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
      let w' : Fin (n + 2) → ℝ := Fin.cons (-2 * w 0)
        (Fin.snoc (fun j : Fin n ↦ 2 * w j.castSucc.succ) (-w (Fin.last (n + 1))))
      have hmul' : (signedDistMatrix aSub x (fun _ ↦ (1 : ℝ))).mulVec w' = 0 := by
        ext k; have hk := congr_fun hw (emb k)
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hk
        simp only [matrixA_apply_zero, matrixA_apply_succ, matrixB_apply_castSucc, Fin.succ_last,
          matrixA_apply_last, setupTimes_apply, add_zero, Pi.zero_apply] at hk
        have hlast' : w' (Fin.last n).succ = -w (Fin.last n).succ := by simp [w', Fin.succ_last]
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_castSucc, hlast']
        simp only [signedDistMatrix_apply_zero, one_mul, signedDistMatrix_apply_succ_castSucc,
          Fin.succ_last, signedDistMatrix_apply_last, w', Fin.cons_zero, Fin.cons_succ,
          Fin.snoc_castSucc, Pi.zero_apply, aSub, Function.comp_apply]
        have hsum : (∑ j : Fin n, a (emb k) j * (2 * w j.castSucc.succ)) =
            ∑ j : Fin n, 2 * a (emb k) j * w j.castSucc.succ :=
          Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum]; linarith
      have hw'0 : w' = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet1 hmul'
      ext idx; simp only [Pi.zero_apply]; refine Fin.cases ?_ (fun j ↦ ?_) idx
      · have h0 : w' 0 = 0 := congr_fun hw'0 0; simp only [w', Fin.cons_zero] at h0; linarith
      · refine Fin.lastCases ?_ (fun l ↦ ?_) j
        · have hl : w' (Fin.last n).succ = 0 := congr_fun hw'0 (Fin.last n).succ
          simp only [w', Fin.cons_succ, Fin.snoc_last] at hl; rw [Fin.succ_last]; linarith
        · have hl : w' l.castSucc.succ = 0 := congr_fun hw'0 l.castSucc.succ
          simp only [w', Fin.cons_succ, Fin.snoc_castSucc] at hl; linarith
    have hrk := rank_add_finrank_ker (matrixA a (setupTimes a x 0))
    rw [hker, finrank_bot, add_zero] at hrk; exact hrk
  have hrankt : (matrixA a (setupTimes a x t)).rank = n + 2 := by
    have hteq : setupTimes a x t = fun i ↦ setupTimes a x 0 i - (-t) := by
      ext i; simp [setupTimes_apply]
    rw [hteq, rank_matrixA_shift, hrank0]
  exact ⟨hrankt, theorem_tLateration_partA x t hrankt⟩

/-! ### Constructive polynomial `\tilde f` -/

private def signTuple {n : ℕ} (s : Fin (n + 1) → Bool) : Fin (n + 2) → ℝ :=
  Fin.cons 1 (fun k : Fin (n + 1) ↦ if s k then 1 else -1)

private def tildeDetMat {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (s : Fin (n + 1) → Bool) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) (MvPolynomial (Fin (n + 2)) (MvPolynomial (Fin n) ℝ)) :=
  Matrix.of fun i : Fin (n + 2) ↦
    Fin.cons (MvPolynomial.C (MvPolynomial.C (signTuple s i)) * MvPolynomial.X i)
      (Fin.snoc (fun j : Fin n ↦ MvPolynomial.C (MvPolynomial.C (a i j))) 1)

private def tildeG {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) :
    MvPolynomial (Fin (n + 2)) (MvPolynomial (Fin n) ℝ) :=
  ∏ s : Fin (n + 1) → Bool, (tildeDetMat a s).det

private def sqDistPoly {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 2)) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin n, (MvPolynomial.C (a i j) - MvPolynomial.X j) ^ 2

private lemma evalPoint_sqDistPoly {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 2)) (x : EuclideanSpace ℝ (Fin n)) :
    evalPoint x (sqDistPoly a i) = ‖a i - x‖ ^ 2 := by
  rw [sqDistPoly, evalPoint_def, map_sum, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private def flipVar {n : ℕ} (i : Fin (n + 2)) :
    MvPolynomial (Fin (n + 2)) (MvPolynomial (Fin n) ℝ) →ₐ[MvPolynomial (Fin n) ℝ]
      MvPolynomial (Fin (n + 2)) (MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.aeval fun m : Fin (n + 2) ↦ if m = i then -MvPolynomial.X m else MvPolynomial.X m

private lemma flipVar_coeff {n : ℕ} (i : Fin (n + 2))
    (p : MvPolynomial (Fin (n + 2)) (MvPolynomial (Fin n) ℝ)) (e : Fin (n + 2) →₀ ℕ) :
    (flipVar i p).coeff e = (-1 : MvPolynomial (Fin n) ℝ) ^ (e i) * p.coeff e := by
  classical
  have hmon (d : Fin (n + 2) →₀ ℕ) (c : MvPolynomial (Fin n) ℝ) :
      flipVar i (MvPolynomial.monomial d c) =
        MvPolynomial.monomial d ((-1 : MvPolynomial (Fin n) ℝ) ^ (d i) * c) := by
    rw [flipVar, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hprod :
        (d.prod fun m k ↦ (if m = i then -MvPolynomial.X m else MvPolynomial.X m) ^ k) =
          MvPolynomial.C ((-1 : MvPolynomial (Fin n) ℝ) ^ (d i)) *
            d.prod fun m k ↦ MvPolynomial.X m ^ k := by
      rw [Finsupp.prod, Finsupp.prod]
      have hterm (m : Fin (n + 2)) :
          (if m = i then -MvPolynomial.X m else MvPolynomial.X m) ^ d m =
            (if m = i then MvPolynomial.C ((-1 : MvPolynomial (Fin n) ℝ) ^ (d i)) else 1) *
              MvPolynomial.X m ^ d m := by
        by_cases hmi : m = i
        · subst hmi
          rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), neg_pow, map_pow, map_neg, map_one]
        · simp [hmi]
      simp_rw [hterm, Finset.prod_mul_distrib]; congr 1
      by_cases hi : i ∈ d.support
      · rw [Finset.prod_ite_eq', ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)]
      · rw [Finset.prod_ite_eq', ite_eq_right_iff.mpr (fun h ↦ (hi h).elim),
          Finsupp.notMem_support_iff.mp hi, pow_zero, map_one]
    have hX : (d.prod fun m k ↦ (MvPolynomial.X m :
        MvPolynomial (Fin (n + 2)) (MvPolynomial (Fin n) ℝ)) ^ k) =
        MvPolynomial.monomial d 1 := by rw [MvPolynomial.monomial_eq, map_one, one_mul]
    change MvPolynomial.C c * _ = _
    rw [hprod, hX, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one, mul_comm c]
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  simp_rw [hmon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases he : e ∈ p.support
  · rw [Finset.sum_eq_single e (fun d _ hde ↦ by simp [hde]) (fun h ↦ (h he).elim)]; simp
  · rw [Finsupp.notMem_support_iff.mp he, mul_zero]
    exact Finset.sum_eq_zero fun d hd ↦ by simp [show d ≠ e from fun h ↦ he (h ▸ hd)]

private lemma flipVar_tildeG {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (i : Fin (n + 2)) :
    flipVar i (tildeG a) = tildeG a := by
  refine Fin.cases ?_ (fun k₀ ↦ ?_) i
  · let flipAll : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun s k ↦ !s k, invFun := fun s k ↦ !s k,
        left_inv := fun s ↦ by ext k; simp, right_inv := fun s ↦ by ext k; simp }
    have hdet (s : Fin (n + 1) → Bool) :
        flipVar 0 (tildeDetMat a s).det = -(tildeDetMat a (flipAll s)).det := by
      change (flipVar 0).toRingHom (tildeDetMat a s).det = _
      rw [RingHom.map_det]
      let diag : Matrix (Fin (n + 2)) (Fin (n + 2))
          (MvPolynomial (Fin (n + 2)) (MvPolynomial (Fin n) ℝ)) :=
        Matrix.diagonal (Fin.cons (-1) (fun _ ↦ 1))
      have hmat : (flipVar 0).toRingHom.mapMatrix (tildeDetMat a s) =
          tildeDetMat a (flipAll s) * diag := by
        ext r c
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, diag,
          Matrix.diagonal_apply]
        rw [Finset.sum_eq_single c (fun m _ hmc ↦ by simp [hmc])
          (fun h ↦ (h (Finset.mem_univ c)).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
        refine Fin.cases ?_ (fun j ↦ ?_) c
        · simp only [tildeDetMat, Matrix.of_apply, Fin.cons_zero, map_mul, flipVar, signTuple,
            flipAll]
          refine Fin.cases (by simp) (fun r' ↦ ?_) r
          by_cases hsr : s r' <;> simp [hsr]
        · refine Fin.lastCases (by rw [Fin.succ_last]; simp [tildeDetMat])
            (fun l ↦ by simp [tildeDetMat, flipVar]) j
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
    rw [tildeG, map_prod]; simp_rw [hdet, Finset.prod_neg]
    have heven : Even (Finset.univ (α := Fin (n + 1) → Bool)).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact even_two.pow_of_ne_zero (Nat.succ_ne_zero n)
    rw [heven.neg_one_pow, one_mul]; exact Fintype.prod_equiv flipAll _ _ fun _ ↦ rfl
  · let flipBit : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun s ↦ Function.update s k₀ (!s k₀),
        invFun := fun s ↦ Function.update s k₀ (!s k₀),
        left_inv := fun s ↦ by ext k; by_cases hk : k = k₀ <;> simp [Function.update, hk],
        right_inv := fun s ↦ by ext k; by_cases hk : k = k₀ <;> simp [Function.update, hk] }
    have hdet (s : Fin (n + 1) → Bool) :
        flipVar k₀.succ (tildeDetMat a s).det = (tildeDetMat a (flipBit s)).det := by
      change (flipVar k₀.succ).toRingHom (tildeDetMat a s).det = _
      rw [RingHom.map_det]; congr 1; ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) c
      · simp only [tildeDetMat, Matrix.of_apply, Fin.cons_zero, map_mul, flipVar, signTuple,
          flipBit]
        refine Fin.cases (by simp [(Fin.succ_ne_zero k₀).symm]) (fun r' ↦ ?_) r
        by_cases hr : r' = k₀
        · subst hr; by_cases hsr : s r' <;> simp [Function.update, hsr]
        · simp [Function.update, hr, Fin.succ_inj.ne.mpr hr]
      · refine Fin.lastCases (by rw [Fin.succ_last]; simp [tildeDetMat])
          (fun l ↦ by simp [tildeDetMat, flipVar]) j
    rw [tildeG, map_prod]; simp_rw [hdet]; exact Fintype.prod_equiv flipBit _ _ fun _ ↦ rfl

private lemma even_tildeG_support {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    {e : Fin (n + 2) →₀ ℕ} (he : e ∈ (tildeG a).support) (i : Fin (n + 2)) :
    Even (e i) := by
  by_contra hodd
  have hflip := congrArg (fun p : MvPolynomial (Fin (n + 2)) (MvPolynomial (Fin n) ℝ) ↦ p.coeff e)
    (flipVar_tildeG a i)
  rw [flipVar_coeff, (Nat.not_even_iff_odd.mp hodd).neg_one_pow, neg_one_mul] at hflip
  have h2 : (2 : MvPolynomial (Fin n) ℝ) * (tildeG a).coeff e = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hflip.symm
  have hc0 : (tildeG a).coeff e = 0 := by
    have hhalf := congrArg (MvPolynomial.C (1 / 2 : ℝ) * ·) h2
    have hc2 : (2 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C (2 : ℝ) := (map_ofNat _ 2).symm
    rw [mul_zero, hc2, ← mul_assoc, ← map_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, map_one, one_mul] at hhalf
    exact hhalf
  exact (MvPolynomial.mem_support_iff.mp he) hc0

/-- Constructive polynomial `\tilde f ∈ ℝ[X_0, ..., X_{n-1}]` from Remark 5.4. -/
def tildeF {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ e ∈ (tildeG a).support,
    (tildeG a).coeff e * ∏ i : Fin (n + 2), sqDistPoly a i ^ (e i / 2)

/-- Evaluation identity for `tildeF a`. -/
theorem evalPoint_tildeF {n : ℕ} (a : Fin (n + 2) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    evalPoint x (tildeF a) =
      ∏ s : Fin (n + 1) → Bool,
        (signedDistMatrix a x
          (Fin.cons 1 (fun k : Fin (n + 1) ↦ if s k then 1 else -1))).det := by
  let evalX : MvPolynomial (Fin n) ℝ →+* ℝ := MvPolynomial.eval (fun j : Fin n ↦ x j)
  let y : Fin (n + 2) → ℝ := fun i ↦ ‖a i - x‖
  have heval_lhs : evalPoint x (tildeF a) = MvPolynomial.eval₂ evalX y (tildeG a) := by
    rw [tildeF, evalPoint_def]; change evalX _ = _; rw [map_sum]
    conv_rhs => rw [MvPolynomial.as_sum (tildeG a), MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [map_mul, map_prod, MvPolynomial.eval₂_monomial]; congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow]; change evalPoint x (sqDistPoly a i) ^ (e i / 2) = y i ^ e i
    rw [evalPoint_sqDistPoly]
    obtain ⟨k, hk⟩ := even_tildeG_support a he i
    have hdiv : e i / 2 = k := by omega
    rw [hdiv, hk, ← two_mul, pow_mul]
  have heval_rhs :
      MvPolynomial.eval₂ evalX y (tildeG a) =
        ∏ s : Fin (n + 1) → Bool,
          (signedDistMatrix a x
            (Fin.cons 1 (fun k : Fin (n + 1) ↦ if s k then 1 else -1))).det := by
    rw [tildeG, MvPolynomial.eval₂_prod]; refine Finset.prod_congr rfl fun s _ ↦ ?_
    change (MvPolynomial.eval₂Hom evalX y) (tildeDetMat a s).det = _
    rw [RingHom.map_det]; congr 1; ext i c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, MvPolynomial.coe_eval₂Hom]
    refine Fin.cases ?_ (fun j ↦ ?_) c
    · simp only [tildeDetMat, Matrix.of_apply, Fin.cons_zero, signedDistMatrix_apply_zero,
        signTuple, y, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
      simp only [evalX, MvPolynomial.eval_C]
    · refine Fin.lastCases (by rw [Fin.succ_last, signedDistMatrix_apply_last]; simp [tildeDetMat])
        (fun l ↦ by
          simp only [tildeDetMat, Matrix.of_apply, Fin.cons_succ, Fin.snoc_castSucc,
            MvPolynomial.eval₂_C, signedDistMatrix_apply_succ_castSucc]
          simp [evalX]) j
  exact heval_lhs.trans heval_rhs

/-- Remark 5.4: for `n ≥ 2` and distinct `a_0, ..., a_{n+1} ∈ ℝ^n` not lying on an
affine hyperplane, the explicit polynomial `tildeF a` is nonzero, evaluates to ,
and its nonvanishing locus guarantees nonsingularity of all `signedDistMatrix a x ε` for
`ε_i ∈ {±1}`. -/
theorem remark_rM5 {n : ℕ} (hn : 2 ≤ n)
    {a : Fin (n + 2) → EuclideanSpace ℝ (Fin n)} (hinj : Function.Injective a)
    (hnh : ¬ ∃ H, IsAffineHyperplane H ∧ ∀ i, a i ∈ H) :
    tildeF a ≠ 0 ∧
    (∀ x : EuclideanSpace ℝ (Fin n),
      evalPoint x (tildeF a) =
        ∏ s : Fin (n + 1) → Bool,
          (signedDistMatrix a x
            (Fin.cons 1 (fun k : Fin (n + 1) ↦ if s k then 1 else -1))).det) ∧
    ∀ x : EuclideanSpace ℝ (Fin n), evalPoint x (tildeF a) ≠ 0 →
      ∀ ε : Fin (n + 2) → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
        (signedDistMatrix a x ε).det ≠ 0 := by
  have heval_eq := evalPoint_tildeF a
  have hne : tildeF a ≠ 0 := by
    obtain ⟨f₀, hf₀_ne, hf₀_det⟩ := proposition_pM5 hn hinj hnh
    obtain ⟨w, hw⟩ := exists_eval_ne_zero_of_ne_zero hf₀_ne
    let x₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 w
    have hprod_ne : evalPoint x₀ (tildeF a) ≠ 0 := by
      rw [heval_eq x₀, Finset.prod_ne_zero_iff]; intro s _
      refine hf₀_det x₀ (by simpa [evalPoint_def] using hw) _
        fun i ↦ Fin.cases (Or.inl rfl) (fun k ↦ by by_cases hs : s k <;> simp [hs]) i
    intro h0; rw [h0, evalPoint_def, map_zero] at hprod_ne; exact hprod_ne rfl
  refine ⟨hne, heval_eq, fun x hx ε hε ↦ ?_⟩
  rw [heval_eq x, Finset.prod_ne_zero_iff] at hx
  rcases hε 0 with h0 | h0
  · let s : Fin (n + 1) → Bool := fun k ↦ decide (ε k.succ = 1)
    have hs_eq : Fin.cons (1 : ℝ) (fun k : Fin (n + 1) ↦ if s k then (1 : ℝ) else -1) = ε := by
      ext i; refine Fin.cases h0.symm (fun k ↦ ?_) i
      simp only [Fin.cons_succ, s, decide_eq_true_eq]
      rcases hε k.succ with hk | hk <;> [simp [hk]; (rw [hk]; norm_num)]
    rw [← hs_eq]; exact hx s (Finset.mem_univ s)
  · let s : Fin (n + 1) → Bool := fun k ↦ decide ((-ε k.succ) = 1)
    have hmat_eq :
        signedDistMatrix a x ε =
          signedDistMatrix a x (Fin.cons 1 (fun k : Fin (n + 1) ↦ if s k then 1 else -1)) *
            Matrix.diagonal (Fin.cons (-1) (fun _ ↦ 1)) := by
      ext i c
      rw [Matrix.mul_apply, Finset.sum_eq_single c (fun _ _ hmc ↦ by simp [hmc])
        (fun h ↦ (h (Finset.mem_univ c)).elim), Matrix.diagonal_apply_eq]
      refine Fin.cases ?_ (fun j ↦ Fin.lastCases (by rw [Fin.succ_last]; simp)
        (fun l ↦ by simp) j) c
      simp only [signedDistMatrix_apply_zero, Fin.cons_zero]
      refine Fin.cases (by simp [h0]) (fun k ↦ ?_) i
      simp only [Fin.cons_succ, s, decide_eq_true_eq]
      rcases hε k.succ with hk | hk <;> [ (rw [hk]; norm_num); simp [hk] ]
    rw [hmat_eq, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_const_one, mul_one, mul_neg, neg_ne_zero]
    exact hx s (Finset.mem_univ s)

end

end Papers.arxiv_2310_09261
